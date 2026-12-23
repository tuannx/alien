#ifndef ALIEN_ML_RT_CUDA_AWQ_GPTQ_H
#define ALIEN_ML_RT_CUDA_AWQ_GPTQ_H

/* -------------------------------------------------------------------------
 * Native Industry-Standard AWQ & GPTQ W4A16 Engine (Wave 5 Stream 11):
 *   - Direct on-GPU AWQ GEMM (qweight [K, N/8], qzeros [K/g, N/8], scales [K/g, N],
 *     4-bit interleave [0,2,4,6,1,3,5,7]) and GPTQ (qweight [K/8, N], qzeros [K/g, N/8]
 *     with +1 bias, scales [K/g, N], optional g_idx permutation) repacking into coalesced
 *     W4T L3 tensor-core layout + [G, N] f32 scales & u8 zeros with zero CPU dequantization.
 *   - Asymmetric W4A16 Tensor-Core GEMV (M=1, mma.sync.m16n8k16, precomputed x_gsum,
 *     0 SMEM/bar.sync in K-loop) and Batched GEMM (M=2..64 + M>64 grid.z, split-K) via
 *     (q - z) * s = (q - 8) * s + (8 - z) * s with 0 spills on sm_80/sm_90 and FP32 accum.
 *   - Fused Qwen3 QK-Norm + RoPE + OCP FP8-E4M3FN Paged KV-Write and pipelined safetensors loaders.
 *   - Pure-Alien PTX overlay (rt_cuda_awq_gptq_ptx.h) emitted from ext/ml/kernels/emit_awq_gptq.aln
 *     (PTX 7.0, sm_80+; 0 .local, 0 spills, 0 B stack on sm_80/sm_89/sm_90a/sm_100a/sm_103a).
 * ------------------------------------------------------------------------- */

#include "rt_common.h"

/* Pure-Alien PTX emitted into build-time overlay rt_cuda_awq_gptq_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_awq_gptq.aln;
 * 13 .visible .entry kernels, PTX 7.0 sm_80, 0 .local, 0 spills, 0 B stack). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_awq_gptq_ptx.h"
#endif

enum {
    RT_AWQ_FN_REPACK_AWQ_QW = 0,
    RT_AWQ_FN_REPACK_AWQ_SZ = 1,
    RT_AWQ_FN_REPACK_GPTQ_QW = 2,
    RT_AWQ_FN_REPACK_GPTQ_SZ = 3,
    RT_AWQ_FN_PERMUTE_X = 4,
    RT_AWQ_FN_DEQUANT = 5,
    RT_AWQ_FN_X_GSUM = 6,
    RT_AWQ_FN_GEMV_M1 = 7,
    RT_AWQ_FN_GEMM_M16 = 8,
    RT_AWQ_FN_GEMM_M32 = 9,
    RT_AWQ_FN_GEMM_M64 = 10,
    RT_AWQ_FN_GEMM_F32 = 11,
    RT_AWQ_FN_QKNORM_ROPE_FP8 = 12,
    RT_AWQ_NFNS = 13
};

static const char *const RT_AWQ_NAMES[RT_AWQ_NFNS] = {
    "awq_repack_qweight",
    "awq_repack_scales_zeros",
    "gptq_repack_qweight",
    "gptq_repack_scales_zeros",
    "awq_permute_x",
    "awq_w4_dequant",
    "awq_x_gsum_bf16",
    "awq_w4_gemv_m1",
    "awq_w4_gemm_m16",
    "awq_w4_gemm_m32",
    "awq_w4_gemm_m64",
    "awq_w4_gemm_f32",
    "awq_qknorm_rope_kv_write_fp8",
};

#define RT_AWQ_ERR(code, ...) do { strcpy(errcode, (code)); snprintf(errbuf, errsz, __VA_ARGS__); } while (0)

/* Pinned C-ABI structs matching ext/ml/kernels/rt_w2g_awq_leaves.aln (w2ga_as_*). */
typedef struct { uint64_t ptr; int64_t numel; uint64_t nbytes, off_elems, meta; } W2gAwqSlot;
typedef struct { int64_t p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11; } W2gAwqIn;
typedef struct { int64_t v0, v1, v2, v3, v4, v5, v6, v7; } W2gAwqOut;
typedef struct { int64_t sliced; uint64_t r0, nr, c0, nc; int64_t pfx_len; } W2gAwqTokOut;
typedef struct {
    int64_t w_rank; uint64_t w_s0, w_s1; int64_t w_dt;
    int64_t z_rank; uint64_t z_s0, z_s1; int64_t z_dt;
    int64_t s_rank; uint64_t s_s0, s_s1; int64_t s_dt;
} W2gAwqStMeta;
_Static_assert(sizeof(W2gAwqSlot) == 40 && offsetof(W2gAwqSlot, ptr) == 0 && offsetof(W2gAwqSlot, numel) == 8 &&
                   offsetof(W2gAwqSlot, nbytes) == 16 && offsetof(W2gAwqSlot, off_elems) == 24 &&
                   offsetof(W2gAwqSlot, meta) == 32 &&
                   sizeof(W2gAwqIn) == 96 && offsetof(W2gAwqIn, p11) == 88 &&
                   sizeof(W2gAwqOut) == 64 && offsetof(W2gAwqOut, v0) == 0 && offsetof(W2gAwqOut, v1) == 8 &&
                   offsetof(W2gAwqOut, v2) == 16 && offsetof(W2gAwqOut, v3) == 24 && offsetof(W2gAwqOut, v4) == 32 &&
                   offsetof(W2gAwqOut, v5) == 40 && offsetof(W2gAwqOut, v6) == 48 && offsetof(W2gAwqOut, v7) == 56 &&
                   sizeof(W2gAwqTokOut) == 48 && offsetof(W2gAwqTokOut, pfx_len) == 40 &&
                   sizeof(W2gAwqStMeta) == 96 && offsetof(W2gAwqStMeta, s_dt) == 88,
               "W2gAwq ABI layout mismatch");

typedef struct { uint64_t dst_off, file_off, slice_len; } W8fAwqPreadSlice;
typedef struct { uint64_t nr, nc, qw_bytes, qz_bytes, sc_bytes; int64_t sdt; } W8fAwqProjIn;
typedef struct { uint64_t row_off, gx1, gx2, u_n; } W8fAwqProjOut;
_Static_assert(sizeof(W8fAwqPreadSlice) == 24 && offsetof(W8fAwqPreadSlice, dst_off) == 0 &&
                   offsetof(W8fAwqPreadSlice, file_off) == 8 && offsetof(W8fAwqPreadSlice, slice_len) == 16 &&
                   sizeof(W8fAwqProjIn) == 48 && offsetof(W8fAwqProjIn, nr) == 0 && offsetof(W8fAwqProjIn, nc) == 8 &&
                   offsetof(W8fAwqProjIn, qw_bytes) == 16 && offsetof(W8fAwqProjIn, qz_bytes) == 24 &&
                   offsetof(W8fAwqProjIn, sc_bytes) == 32 && offsetof(W8fAwqProjIn, sdt) == 40 &&
                   sizeof(W8fAwqProjOut) == 32 && offsetof(W8fAwqProjOut, row_off) == 0 &&
                   offsetof(W8fAwqProjOut, gx1) == 8 && offsetof(W8fAwqProjOut, gx2) == 16 &&
                   offsetof(W8fAwqProjOut, u_n) == 24 &&
                   DT_F32 == 0 && DT_I32 == 2 && DT_U32 == 3 && DT_F16 == 7 && DT_BF16 == 8 && DT_U8 == 9,
               "W8fAwq ABI layout mismatch");

#ifndef ALIEN_ML_HAVE_W8F_SHAMPOO_PRETRAIN_LEAVES
#error "rt_cuda_awq_gptq.h requires -DALIEN_ML_HAVE_W8F_SHAMPOO_PRETRAIN_LEAVES and rt_w8f_shampoo_pretrain_leaves_c.o"
#endif
#if defined(ALIEN_ML_HAVE_GENERATED_PTX) && !defined(ALIEN_ML_HAVE_W2G_LEAVES)
#error "rt_cuda_awq_gptq.h requires -DALIEN_ML_HAVE_W2G_LEAVES and rt_w2g_awq_leaves.o when built with generated PTX"
#endif

#ifdef ALIEN_ML_HAVE_W2G_LEAVES
extern int64_t w2ga_as_f16_to_f32_bits(int64_t h);
extern int64_t w2ga_as_bf16_to_f32_bits(int64_t b);
extern int64_t w2ga_as_scale_dt_code(int64_t dt);
extern int64_t w2ga_as_w4t_packed_words(int64_t n, int64_t k);
extern int64_t w2ga_as_range_overlap(int64_t a0, int64_t an, int64_t b0, int64_t bn);
extern int64_t w2ga_as_build_perm(const uint8_t *g_idx, int64_t glen, uint8_t *counts, int64_t clen, uint8_t *perm_out, int64_t plen);
extern int64_t w2ga_as_parse_sym_tok(const uint8_t *tok, int64_t tlen, uint8_t *out_pfx, int64_t plen, uint8_t *out_tok, int64_t olen);
extern int64_t w2ga_as_check_sym_qzeros(const uint8_t *zrow, int64_t zlen, int64_t nzcol);
extern int64_t w2ga_as_check_sym_gidx(const uint8_t *gi, int64_t glen, int64_t c0, int64_t nc);
extern int64_t w2ga_as_transpose_scales_row(const uint8_t *rowbuf, int64_t rlen, uint8_t *dst_f32, int64_t dlen, const uint8_t *in, int64_t ilen);
extern int64_t w2ga_as_plan(int64_t M, int64_t N, int64_t K, int64_t sp, uint8_t *out, int64_t olen);
extern int64_t w2ga_as_repack_validate(const uint8_t *slots, int64_t slen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2ga_as_w4_gemm_validate(const uint8_t *slots, int64_t slen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2ga_as_w4_dequant_validate(const uint8_t *slots, int64_t slen, int64_t N, int64_t K, uint8_t *out, int64_t olen);
extern int64_t w2ga_as_qknorm_rope_fp8_validate(const uint8_t *slots, int64_t slen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2ga_as_symgptq_moe_plan(const uint8_t *slots, int64_t slen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2ga_as_st_proj_check(const uint8_t *meta, int64_t mlen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2ga_as_strided_off_plan(const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);

extern int64_t w8f_awq_classify_verb(const uint8_t *verb, int64_t vlen, int64_t nargs);
extern int64_t w8f_awq_pread_partition(int64_t total_len, int64_t off, uint8_t *out_jobs, int64_t olen);
extern int64_t w8f_awq_pipe_chunk_plan(int64_t map_len, int64_t off, int64_t nbytes, int64_t done, int64_t chunk_max, uint8_t *out, int64_t olen);
extern int64_t w8f_awq_parse_slot_off(const uint8_t *tok, int64_t tlen, uint8_t *out, int64_t olen);
extern int64_t w8f_awq_fill_ident_perm(uint8_t *dst, int64_t dlen, int64_t k);
extern int64_t w8f_awq_st_batch_plan(const uint8_t *projs, int64_t plen, int64_t np, int64_t mode, int64_t gsz,
                                     int64_t zbias, const uint8_t *dst_slots, int64_t dlen, uint8_t *out_plan,
                                     int64_t oplen, uint8_t *out_projs, int64_t oproj_len);
extern int64_t w8f_awq_sym_row_off(int64_t base_off, int64_t g, int64_t row_bytes, int64_t col0_bytes,
                                   int64_t read_bytes, int64_t map_len, uint8_t *out_off, int64_t olen);
extern int64_t w8f_awq_gemm_launch_plan(const uint8_t *in, int64_t ilen, int64_t mg, uint8_t *out, int64_t olen);
extern int64_t w8f_awq_repack_slice_plan(int64_t nr, int64_t nc, int64_t copy_b, uint8_t *out, int64_t olen);
extern int64_t w8f_awq_moe_expert_offs(const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);

static inline W2gAwqSlot w2ga_pack_slot(const RtSlot *s, uint64_t off_elems) {
    W2gAwqSlot o = {0, 0, 0, off_elems, 0};
    if (s) {
        o.ptr = (uint64_t)s->dev_ptr;
        o.numel = (int64_t)s->numel;
        o.nbytes = (uint64_t)s->nbytes;
        o.meta = ((uint64_t)(unsigned)s->dtype & 255ULL) | 256ULL;
    }
    return o;
}
static inline W2gAwqStMeta w2ga_pack_st_meta(const RtStTensor *tw, const RtStTensor *tz, const RtStTensor *ts) {
    W2gAwqStMeta m = {tw->rank, tw->shape[0], tw->shape[1], rt_st_dtypes[tw->dtype].rt,
                      tz->rank, tz->shape[0], tz->shape[1], rt_st_dtypes[tz->dtype].rt,
                      ts->rank, ts->shape[0], ts->shape[1], rt_st_dtypes[ts->dtype].rt};
    return m;
}
static inline int64_t w2ga_f64_bits(double v) { uint64_t u = 0; memcpy(&u, &v, sizeof(u)); return (int64_t)u; }
static inline bool w2ga_strided_plan(uint64_t s1, uint64_t nr, uint64_t r0, uint64_t c0r, uint64_t es,
                                     uint64_t doff, uint64_t beg, W2gAwqOut *out) {
    W2gAwqIn in = {(int64_t)s1, (int64_t)nr, (int64_t)r0, (int64_t)c0r, (int64_t)es, (int64_t)doff, (int64_t)beg,
                   0, 0, 0, 0, 0};
    return w2ga_as_strided_off_plan((const uint8_t *)&in, (int64_t)sizeof(in), (uint8_t *)out, (int64_t)sizeof(*out)) == 0;
}

static void rt_awq_trim_scratch(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_capturing || st->cu.capture_stuck) return;
    CUdeviceptr *ps[4] = {&st->cu.awq_qw_buf, &st->cu.awq_qz_buf, &st->cu.awq_sc_buf, &st->cu.awq_xperm_buf};
    size_t *as[4] = {&st->cu.awq_qw_alloc, &st->cu.awq_qz_alloc, &st->cu.awq_sc_alloc, &st->cu.awq_xperm_alloc};
    if ((*ps[0] || *ps[1] || *ps[2] || *ps[3]) && !st->poisoned) (void)rt_cuda_sync(st);
    for (int i = 0; i < 4; ++i) {
        if (!*ps[i]) continue;
        rt_cuda_free_dev(st, *ps[i], *as[i]);
        *ps[i] = 0;
        *as[i] = 0;
    }
}

static bool rt_awq_ensure_buf(RtState *st, CUdeviceptr *ptr, size_t *alloc, size_t need) {
    if (*ptr && *alloc >= need) return true;
    if (*ptr) {
        if (!st->poisoned) (void)rt_cuda_sync(st);
        rt_cuda_free_dev(st, *ptr, *alloc);
        *ptr = 0;
        *alloc = 0;
    }
    return rt_cuda_alloc_dev(st, need, ptr, alloc);
}

typedef struct {
    int fd;
    uint8_t *dst;
    uint64_t off;
    size_t len;
    bool ok;
} RtAwqPreadJob;

static void *rt_awq_pread_worker(void *arg) {
    RtAwqPreadJob *j = (RtAwqPreadJob *)arg;
    size_t got = 0;
    while (got < j->len) {
        ssize_t n = pread(j->fd, j->dst + got, j->len - got, (off_t)(j->off + got));
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) { j->ok = false; return NULL; }
        got += (size_t)n;
    }
    j->ok = true;
    return NULL;
}

static bool rt_awq_pread_parallel(int fd, uint8_t *dst, uint64_t off, size_t len) {
    W8fAwqPreadSlice sl[4];
    int64_t njobs = w8f_awq_pread_partition((int64_t)len, (int64_t)off, (uint8_t *)sl, (int64_t)sizeof(sl));
    if (njobs <= 0) return false;
    pthread_t th[4];
    bool started[4] = {false, false, false, false};
    RtAwqPreadJob jobs[4];
    for (int i = 0; i < (int)njobs; ++i) {
        jobs[i] = (RtAwqPreadJob){fd, dst + sl[i].dst_off, sl[i].file_off, (size_t)sl[i].slice_len, false};
        if (i > 0) {
            if (pthread_create(&th[i], NULL, rt_awq_pread_worker, &jobs[i]) == 0) started[i] = true;
            else rt_awq_pread_worker(&jobs[i]);
        }
    }
    rt_awq_pread_worker(&jobs[0]);
    bool ok = jobs[0].ok;
    for (int i = 1; i < (int)njobs; ++i) {
        if (started[i]) pthread_join(th[i], NULL);
        ok = ok && jobs[i].ok;
    }
    return ok;
}

static bool rt_awq_pipe_upload(RtState *st, RtStState *s, const RtStShard *sh, uint64_t off, uint64_t nbytes,
                               CUdeviceptr dst, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_st_check_size(sh, errcode, errbuf, errsz)) return false;
    uint64_t done = 0;
    for (;;) {
        W2gAwqOut ck = {0};
        int64_t prc = w8f_awq_pipe_chunk_plan((int64_t)sh->map_len, (int64_t)off, (int64_t)nbytes, (int64_t)done,
                                              (int64_t)RT_ST_CHUNK, (uint8_t *)&ck, (int64_t)sizeof(ck));
        if (prc < 0) {
            RT_AWQ_ERR("ERR_INVALID_ARG", "tensor range outside safetensors mapping");
            return false;
        }
        if (prc == 0) break;
        if (done == 0) {
            rt_st_pinned_init(st, s);
            if (!s->pinned[0]) return rt_st_upload(st, s, sh, off, nbytes, dst, NULL, errcode, errbuf, errsz);
        }
        int b = st->cu.awq_pbuf;
        size_t len = (size_t)ck.v1;
        if (!rt_st_wait_buf(st, s, b)) {
            RT_AWQ_ERR("ERR_SESSION_POISONED", "staged upload event sync failed");
            return false;
        }
        bool copied = (sh->fd >= 0) ? rt_awq_pread_parallel(sh->fd, (uint8_t *)s->pinned[b], (uint64_t)ck.v0, len)
                                    : rt_st_guarded_copy(s->pinned[b], sh->map + (uint64_t)ck.v0, len);
        if (!copied) {
            RT_AWQ_ERR("ERR_IO", "safetensors file read failed during load");
            return false;
        }
        CUresult r = st->cu.cuMemcpyHtoDAsync_v2(dst + done, s->pinned[b], len, st->cu.stream);
        if (r == CUDA_SUCCESS) r = st->cu.cuEventRecord(s->ev[b], st->cu.stream);
        if (r != CUDA_SUCCESS) {
            st->poisoned = true;
            RT_AWQ_ERR("ERR_CUDA", "pipelined upload failed: %d", (int)r);
            return false;
        }
        s->ev_pending[b] = true;
        st->cu.awq_pbuf = b ^ 1;
        done = (uint64_t)ck.v2;
    }
    s->bytes_loaded += nbytes;
    return true;
}

static bool rt_awq_ensure_module(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.awq_mod) return true;
    if (st->cu.is_capturing) {
        RT_AWQ_ERR("ERR_CAPTURE", "AWQ kernels must be loaded before CUDA Graph capture (call AWQ_PREPARE)");
        return false;
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    RT_AWQ_ERR("ERR_NO_CUDA", "AWQ built without generated PTX overlay");
    return false;
#else
    CUmodule mod = NULL;
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_AWQ_PTX, 0, NULL, NULL);
    if (r != CUDA_SUCCESS) {
        RT_AWQ_ERR("ERR_CUDA", "AWQ module load failed (cuModuleLoadDataEx=%d)", (int)r);
        return false;
    }
    for (int i = 0; i < RT_AWQ_NFNS; ++i) {
        r = st->cu.cuModuleGetFunction(&st->cu.awq_fn[i], mod, RT_AWQ_NAMES[i]);
        if (r != CUDA_SUCCESS) {
            st->cu.cuModuleUnload(mod);
            memset(st->cu.awq_fn, 0, sizeof(st->cu.awq_fn));
            RT_AWQ_ERR("ERR_CUDA", "AWQ kernel %s lookup failed (%d)", RT_AWQ_NAMES[i], (int)r);
            return false;
        }
    }
    st->cu.awq_mod = mod;
    return true;
#endif
}

static int rt_awq_launch3(RtState *st, int fn, unsigned gx, unsigned gy, unsigned gz, unsigned bx,
                          void **params, char *errcode, char *errbuf, size_t errsz) {
    CUresult r = st->cu.cuLaunchKernel(st->cu.awq_fn[fn], gx, gy, gz, bx, 1, 1, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        RT_AWQ_ERR("ERR_CUDA", "%s launch failed (CUresult=%d)", RT_AWQ_NAMES[fn], (int)r);
        return -1;
    }
    st->cuda_launches++;
    return 1;
}

static bool rt_awq_build_perm(const int32_t *g_idx, uint32_t K, uint32_t G,
                              int32_t *perm_out, bool *is_identity,
                              char *errcode, char *errbuf, size_t errsz) {
    uint32_t *counts = (uint32_t *)calloc((size_t)G, sizeof(uint32_t));
    if (!counts) {
        RT_AWQ_ERR("ERR_OOM", "GPTQ g_idx histogram allocation failed");
        return false;
    }
    int64_t rc = w2ga_as_build_perm((const uint8_t *)g_idx, (int64_t)K * 4,
                                    (uint8_t *)counts, (int64_t)G * 4,
                                    (uint8_t *)perm_out, (int64_t)K * 4);
    free(counts);
    if (rc < 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "GPTQ g_idx invalid (%d)", (int)rc);
        return false;
    }
    *is_identity = (rc != 0);
    return true;
}

/* AWQ_PLAN M N K -> "splits ws_elems sem_elems xgsum_elems" */
static int rt_awq_plan(RtState *st, char **a, char *payload, size_t psz,
                       char *errcode, char *errbuf, size_t errsz) {
    int M = 0, N = 0, K = 0;
    if (!rt_parse_int(a[0], &M) || !rt_parse_int(a[1], &N) || !rt_parse_int(a[2], &K) ||
        M < 1 || M > (1 << 20) || N < 8 || (N & 7) || K < 128 || (K & 127)) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_PLAN expects M>=1 N(%%8) K(%%128)");
        return -1;
    }
    uint32_t sp = (M == 1 || M > 64) ? 1u : rt_l3_default_splits(st, (uint32_t)M, (uint32_t)N, (uint32_t)K);
    if (sp == 0u) {
        RT_AWQ_ERR("ERR_NO_CUDA", "AWQ_PLAN split-K requires -DALIEN_ML_HAVE_W4B_LEAVES");
        return -1;
    }
    W2gAwqOut wo = {0};
    if (w2ga_as_plan(M, N, K, (int64_t)sp, (uint8_t *)&wo, (int64_t)sizeof(wo)) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_PLAN workspace overflow");
        return -1;
    }
    snprintf(payload, psz, "%u %" PRIu64 " %" PRIu64 " %" PRIu64, sp, (uint64_t)wo.v0, (uint64_t)wo.v1, (uint64_t)wo.v2);
    return 1;
}

/* Batch resolves n CUDA slots via rt_l3_slot, packing W2gAwqSlot and optional CUdeviceptr arrays. */
static bool rt_awq_resolve_pack(RtState *st, char **a, unsigned n, uint32_t opt_mask,
                                RtSlot **sl, W2gAwqSlot *wsl, CUdeviceptr *ptrs) {
    for (unsigned i = 0; i < n; ++i) {
        if (!rt_l3_slot(st, a[i], (opt_mask & (1u << i)) != 0u, &sl[i])) return false;
        wsl[i] = w2ga_pack_slot(sl[i], 0);
        if (ptrs) ptrs[i] = sl[i] ? sl[i]->dev_ptr : 0;
    }
    return true;
}

/* Uploads host i32[uK] permutation to dst_dev and synchronizes stream. */
static bool rt_awq_upload_perm_sync(RtState *st, CUdeviceptr dst_dev, const int32_t *h_perm, uint32_t uK,
                                    char *errcode, char *errbuf, size_t errsz) {
    CUresult cr = st->cu.cuMemcpyHtoDAsync_v2(dst_dev, h_perm, (size_t)uK * 4u, st->cu.stream);
    if (cr == CUDA_SUCCESS) cr = rt_cuda_sync(st);
    if (cr != CUDA_SUCCESS) {
        RT_AWQ_ERR("ERR_CUDA", "GPTQ perm upload failed");
        return false;
    }
    return true;
}

/* Resolves PREFIX.{qweight,qzeros,scales[,g_idx]} in safetensors file f. */
static bool rt_awq_st_lookup_triplet(const RtStFile *f, const char *pfx, bool want_gidx,
                                     int *iw, int *iz, int *isc, int *igi,
                                     char *errcode, char *errbuf, size_t errsz) {
    static const char *const sf[4] = {"qweight", "qzeros", "scales", "g_idx"};
    int *dst[4] = {iw, iz, isc, igi};
    char tname[560];
    *igi = -1;
    for (int k = 0; k < (want_gidx ? 4 : 3); ++k) {
        int n = snprintf(tname, sizeof(tname), "%s.%s", pfx, sf[k]);
        if (n < 0 || (size_t)n >= sizeof(tname)) {
            RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD: tensor prefix too long");
            return false;
        }
        *dst[k] = rt_st_lookup(f, tname);
    }
    if (*iw < 0 || *iz < 0 || *isc < 0) {
        RT_AWQ_ERR("ERR_NOT_FOUND", "AWQ_LOAD: missing qweight/qzeros/scales for %.200s", pfx);
        return false;
    }
    return true;
}

/* Parses a symmetric GPTQ / sliced AWQ token "PREFIX" or "PREFIX@r0:nr:c0:nc" (percent-decoded prefix). */
static bool rt_awq_parse_sym_tok(const char *tok, char *pfx, size_t pfx_sz, bool *sliced,
                                 uint64_t *r0, uint64_t *nr, uint64_t *c0, uint64_t *nc) {
    W2gAwqTokOut to = {0};
    bool ok = w2ga_as_parse_sym_tok((const uint8_t *)tok, (int64_t)strlen(tok), (uint8_t *)pfx, (int64_t)pfx_sz,
                                    (uint8_t *)&to, (int64_t)sizeof(to)) != 0;
    *sliced = ok && (to.sliced != 0);
    *r0 = ok ? to.r0 : 0;
    *nr = ok ? to.nr : 0;
    *c0 = ok ? to.c0 : 0;
    *nc = ok ? to.nc : 0;
    return ok;
}

/* Builds and uploads GPTQ g_idx permutation (from device gidx, host st_gidx, or identity when neither). */
static bool rt_awq_gptq_perm_prep(RtState *st, RtStState *s, const RtStFile *f, int igi, const RtSlot *gidx,
                                  const RtSlot *pout, uint32_t uK, uint32_t uG, bool allow_tmp,
                                  CUdeviceptr *perm_dev, CUdeviceptr *tmp_perm, size_t *tmp_alloc,
                                  char *errcode, char *errbuf, size_t errsz) {
    *perm_dev = 0;
    if (tmp_perm) *tmp_perm = 0;
    if (tmp_alloc) *tmp_alloc = 0;
    bool has_g = (gidx != NULL || igi >= 0);
    if (!has_g && (!pout || !allow_tmp)) return true;
    int32_t *h_perm = (int32_t *)malloc((size_t)uK * 4u);
    int32_t *h_gidx = has_g ? (int32_t *)malloc((size_t)uK * 4u) : NULL;
    if (!h_perm || (has_g && !h_gidx)) {
        free(h_gidx);
        free(h_perm);
        RT_AWQ_ERR("ERR_OOM", "GPTQ perm alloc");
        return false;
    }
    bool is_ident = true, ok = true;
    if (gidx) {
        CUresult cr = st->cu.cuMemcpyDtoHAsync_v2(h_gidx, gidx->dev_ptr, (size_t)uK * 4u, st->cu.stream);
        if (cr == CUDA_SUCCESS) cr = rt_cuda_sync(st);
        if (cr != CUDA_SUCCESS) {
            RT_AWQ_ERR("ERR_CUDA", "GPTQ g_idx readback failed");
            ok = false;
        } else {
            ok = rt_awq_build_perm(h_gidx, uK, uG, h_perm, &is_ident, errcode, errbuf, errsz);
        }
    } else if (igi >= 0) {
        const RtStTensor *tg = &f->tensors[igi];
        const RtStShard *shg = &f->shards[tg->shard];
        ok = rt_st_upload(st, s, shg, shg->data_off + tg->begin, tg->end - tg->begin, 0, h_gidx, errcode, errbuf, errsz) &&
             rt_awq_build_perm(h_gidx, uK, uG, h_perm, &is_ident, errcode, errbuf, errsz);
    } else if (w8f_awq_fill_ident_perm((uint8_t *)h_perm, (int64_t)((size_t)uK * 4u), uK) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "GPTQ identity perm bounds error");
        ok = false;
    }
    free(h_gidx);
    if (ok && !is_ident && !pout && !allow_tmp) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD_SAFETENSORS_GPTQ: non-identity g_idx requires perm_out slot");
        ok = false;
    } else if (ok && pout) {
        ok = rt_awq_upload_perm_sync(st, pout->dev_ptr, h_perm, uK, errcode, errbuf, errsz);
        if (ok && has_g && !is_ident) *perm_dev = pout->dev_ptr;
    } else if (ok && !is_ident && allow_tmp) {
        if (!rt_cuda_alloc_dev(st, (size_t)uK * 4u, tmp_perm, tmp_alloc)) {
            RT_AWQ_ERR("ERR_OOM", "GPTQ temp perm alloc failed");
            ok = false;
        } else if (rt_awq_upload_perm_sync(st, *tmp_perm, h_perm, uK, errcode, errbuf, errsz)) {
            *perm_dev = *tmp_perm;
        } else {
            rt_cuda_free_dev(st, *tmp_perm, *tmp_alloc);
            *tmp_perm = 0;
            ok = false;
        }
    }
    free(h_perm);
    return ok;
}

/* AWQ_REPACK_AWQ (is_gptq=0: qw qz sc pk so zo N K g roff) and
 * AWQ_REPACK_GPTQ (is_gptq=1: qw qz sc g_idx|0 pk so zo perm|0 N K g zbias roff). */
static int rt_awq_repack(RtState *st, bool is_gptq, char **a, char *errcode, char *errbuf, size_t errsz) {
    const char *verb = is_gptq ? "AWQ_REPACK_GPTQ" : "AWQ_REPACK_AWQ";
    if (st->cu.is_capturing) {
        RT_AWQ_ERR("ERR_CAPTURE", "%s is not allowed during CUDA Graph capture", verb);
        return -1;
    }
    RtSlot *sl[8] = {0};
    W2gAwqSlot ws[8];
    CUdeviceptr p[8] = {0};
    int N = 0, K = 0, gsz = 0, zbias = 0, roff = 0;
    unsigned ns = is_gptq ? 8u : 6u;
    bool args_ok = rt_parse_int(a[ns], &N) && rt_parse_int(a[ns + 1], &K) && rt_parse_int(a[ns + 2], &gsz) &&
                   (is_gptq ? (rt_parse_int(a[11], &zbias) && rt_parse_int(a[12], &roff)) : rt_parse_int(a[9], &roff)) &&
                   rt_awq_resolve_pack(st, a, ns, is_gptq ? ((1u << 3) | (1u << 7)) : 0u, sl, ws, p);
    if (!args_ok) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "%s",
                   is_gptq ? "AWQ_REPACK_GPTQ expects qw qz sc g_idx|0 packed sc_out z_out perm_out|0 N(%8) K(%128) g(128) zbias(0|1) row_off(%8)"
                           : "AWQ_REPACK_AWQ expects qw qz sc packed sc_out z_out N(%8) K(%128) g(128) row_off(%8)");
        return -1;
    }
    W2gAwqIn wi = {is_gptq ? 1 : 0, N, K, gsz, zbias, roff, 0, 0, 0, 0, 0, 0};
    W2gAwqOut wo = {0};
    if (w2ga_as_repack_validate((const uint8_t *)ws, (int64_t)(ns * sizeof(ws[0])), (const uint8_t *)&wi,
                                (int64_t)sizeof(wi), (uint8_t *)&wo, (int64_t)sizeof(wo)) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "%s: invalid shape/dtype/alignment/aliasing", verb);
        return -1;
    }
    if (!rt_awq_ensure_module(st, errcode, errbuf, errsz)) return -1;
    uint32_t uN = (uint32_t)N, uK = (uint32_t)K, uG = (uint32_t)wo.v1, uRoff = (uint32_t)roff;
    uint32_t usdt = (uint32_t)wo.v0, uNtot = (uint32_t)wo.v2, uZb = (uint32_t)zbias;
    if (!is_gptq) {
        void *p1[] = {&p[0], &p[3], &uN, &uK, &uRoff};
        if (rt_awq_launch3(st, RT_AWQ_FN_REPACK_AWQ_QW, (unsigned)wo.v3, uG, 1u, 256u, p1, errcode, errbuf, errsz) < 0)
            return -1;
        void *p2[] = {&p[1], &p[2], &usdt, &p[4], &p[5], &uN, &uG, &uNtot, &uRoff};
        return rt_awq_launch3(st, RT_AWQ_FN_REPACK_AWQ_SZ, (unsigned)wo.v4, 1u, 1u, 256u, p2, errcode, errbuf, errsz);
    }
    CUdeviceptr perm_dev = 0, tmp_perm = 0;
    size_t tmp_alloc = 0;
    if (!rt_awq_gptq_perm_prep(st, NULL, NULL, -1, sl[3], sl[7], uK, uG, true, &perm_dev, &tmp_perm, &tmp_alloc,
                               errcode, errbuf, errsz))
        return -1;
    void *p1[] = {&p[0], &perm_dev, &p[4], &uN, &uK, &uRoff};
    int rc = rt_awq_launch3(st, RT_AWQ_FN_REPACK_GPTQ_QW, (unsigned)wo.v3, 1u, 1u, 256u, p1, errcode, errbuf, errsz);
    if (rc > 0) {
        void *p2[] = {&p[1], &p[2], &usdt, &p[5], &p[6], &uN, &uG, &uZb, &uNtot, &uRoff};
        rc = rt_awq_launch3(st, RT_AWQ_FN_REPACK_GPTQ_SZ, (unsigned)wo.v4, 1u, 1u, 256u, p2, errcode, errbuf, errsz);
    }
    if (tmp_perm) {
        (void)rt_cuda_sync(st);
        rt_cuda_free_dev(st, tmp_perm, tmp_alloc);
    }
    return rc;
}

static const char *rt_awq_st_usage(int mode) {
    if (mode == 3) return "AWQ_LOAD_SAFETENSORS_AWQ_SLICED expects fid pk so zo 128 tok1 [..tok8]";
    return mode == 1 ? "AWQ_LOAD_SAFETENSORS_GPTQ expects fid pk so zo perm|0 128 zbias(0|1) prefix..."
                     : "AWQ_LOAD_SAFETENSORS_AWQ expects fid pk so zo 128 prefix...";
}

/* Shared multi-projection safetensors token/triplet lookup + W8F batch planner.
 * mode: 0=AWQ unsliced, 1=GPTQ unsliced, 2=SYMGPTQ W4 sliced, 3=AWQ sliced. */
static bool rt_awq_st_prepare_projs(RtState *st, int mode, const RtStFile *f, char **toks, int np,
                                    int gsz, int zbias, const RtSlot *pk, const RtSlot *so, const RtSlot *zo,
                                    const RtSlot *pout, int *iw, int *iz, int *isc, int *igi,
                                    uint64_t *r0, uint64_t *nr, uint64_t *c0, uint64_t *nc,
                                    W2gAwqOut *bp, W8fAwqProjOut *pout_p,
                                    char *errcode, char *errbuf, size_t errsz) {
    /* Cheap argument, overlap, and alignment checks run before module load or safetensors lookup. */
    if ((mode != 2 && gsz != 128) || (mode == 1 && zbias != 0 && zbias != 1)) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "%s", rt_awq_st_usage(mode));
        return false;
    }
    if (rt_l3_overlap(pk, so) || (zo && (rt_l3_overlap(pk, zo) || rt_l3_overlap(so, zo))) ||
        (pout && (rt_l3_overlap(pout, pk) || rt_l3_overlap(pout, so) || (zo && rt_l3_overlap(pout, zo)))) ||
        (((uint64_t)pk->dev_ptr & 15ULL) != 0ULL) || (mode == 3 && (((uint64_t)so->dev_ptr & 3ULL) != 0ULL))) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD: overlapping or misaligned destination slots");
        return false;
    }
    if (!rt_awq_ensure_module(st, errcode, errbuf, errsz)) return false;
    W8fAwqProjIn pin[8];
    for (int i = 0; i < np; ++i) {
        char pfx[512];
        bool sliced = false;
        const char *pfx_p = toks[i];
        r0[i] = nr[i] = c0[i] = nc[i] = 0;
        if (mode == 2 || mode == 3) {
            if (!rt_awq_parse_sym_tok(pfx_p, pfx, sizeof(pfx), &sliced, &r0[i], &nr[i], &c0[i], &nc[i])) {
                RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD: invalid projection token");
                return false;
            }
            pfx_p = pfx;
        }
        if (!rt_awq_st_lookup_triplet(f, pfx_p, mode == 1 || mode == 2, &iw[i], &iz[i], &isc[i], &igi[i], errcode,
                                      errbuf, errsz))
            return false;
        const RtStTensor *tw = &f->tensors[iw[i]], *tz = &f->tensors[iz[i]], *ts = &f->tensors[isc[i]];
        W2gAwqStMeta stm = w2ga_pack_st_meta(tw, tz, ts);
        W2gAwqIn stin = {(mode == 1 || mode == 2) ? 1 : 0, sliced ? 1 : 0, (int64_t)r0[i], (int64_t)nr[i],
                         (int64_t)c0[i], (int64_t)nc[i], 0, 0, mode == 3 ? (int64_t)rt_st_dtypes[ts->dtype].size : 0,
                         0, 0, 0};
        W2gAwqOut sto = {0};
        if (w2ga_as_st_proj_check((const uint8_t *)&stm, (int64_t)sizeof(stm), (const uint8_t *)&stin,
                                  (int64_t)sizeof(stin), (uint8_t *)&sto, (int64_t)sizeof(sto)) != 0) {
            RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD: bad rank/dtype/shape/slice for %.160s", pfx_p);
            return false;
        }
        if (!sliced) {
            r0[i] = 0;
            nr[i] = (uint64_t)sto.v0;
            c0[i] = 0;
            nc[i] = (uint64_t)sto.v1;
        }
        pin[i] = (W8fAwqProjIn){nr[i], nc[i],
                                mode == 3 ? (uint64_t)sto.v2 : (mode == 2 ? 0u : (tw->end - tw->begin)),
                                mode == 3 ? (uint64_t)sto.v3 : (mode == 2 ? 0u : (tz->end - tz->begin)),
                                mode == 3 ? (uint64_t)sto.v4 : (mode == 2 ? 0u : (ts->end - ts->begin)), sto.v5};
    }
    W2gAwqSlot dsts[4] = {w2ga_pack_slot(pk, 0), w2ga_pack_slot(so, 0), w2ga_pack_slot(zo, 0), w2ga_pack_slot(pout, 0)};
    int64_t brc = w8f_awq_st_batch_plan((const uint8_t *)pin, (int64_t)sizeof(pin), np, mode, gsz, zbias,
                                        (const uint8_t *)dsts, (int64_t)sizeof(dsts), (uint8_t *)bp, (int64_t)sizeof(*bp),
                                        (uint8_t *)pout_p, (int64_t)(8 * sizeof(*pout_p)));
    if (brc != 0) {
        const char *msg = brc == -1 ? "AWQ_LOAD: invalid args, overlapping, or misaligned destination slots"
                        : brc == -2 ? "AWQ_LOAD: mismatched K or invalid projection dimensions"
                        : brc == -3 ? "AWQ_LOAD: output geometry or launch grid overflow"
                                    : "AWQ_LOAD: destination buffer too small or wrong dtype";
        RT_AWQ_ERR("ERR_INVALID_ARG", "%s", msg);
        return false;
    }
    return true;
}

/* Common entry guard for safetensors-backed AWQ/GPTQ loaders: rejects capture, checks sm_80+, resolves fid. */
static bool rt_awq_st_enter(RtState *st, const char *verb, bool short_msg, const char *fid_tok,
                            RtStState **out_s, RtStFile **out_f, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.is_capturing) {
        RT_AWQ_ERR("ERR_CAPTURE", "%s %s", verb,
                   short_msg ? "outside capture" : "is not allowed during CUDA Graph capture");
        return false;
    }
    if (!rt_st_cuda_ok(st) || !rt_w4t_supported(st)) {
        RT_AWQ_ERR("ERR_UNSUPPORTED", "%s %s", verb,
                   short_msg ? "requires sm_80+ CUDA" : "requires an sm_80+ CUDA device");
        return false;
    }
    *out_s = rt_st_state(st);
    *out_f = (*out_s && fid_tok) ? rt_st_file(*out_s, fid_tok) : NULL;
    return true;
}

/* Unified streaming multi-projection AWQ/GPTQ loader from open safetensors fid (zero CPU dequant!).
 * mode: 0=AWQ unsliced, 1=GPTQ unsliced, 3=AWQ TP-sliced ("PREFIX[@r0:nr:c0:nc]"). */
static int rt_awq_load_safetensors(RtState *st, int mode, char **a, int nargs,
                                   char *errcode, char *errbuf, size_t errsz) {
    RtStState *s = NULL;
    RtStFile *f = NULL;
    int pfx_start = (mode == 1) ? 7 : 5, min_args = pfx_start + 1;
    const char *verb = (mode == 3) ? "AWQ_LOAD_SAFETENSORS_AWQ_SLICED" : "AWQ_LOAD_SAFETENSORS";
    if (!rt_awq_st_enter(st, verb, mode == 3, (nargs >= min_args) ? a[0] : NULL, &s, &f, errcode, errbuf, errsz))
        return -1;
    RtSlot *pk = NULL, *so = NULL, *zo = NULL, *pout = NULL;
    int gsz = 0, zbias = 0, np = nargs - pfx_start;
    if (nargs < min_args || !f || np < 1 || np > 8 ||
        !rt_l3_slot(st, a[1], false, &pk) || !rt_l3_slot(st, a[2], false, &so) || !rt_l3_slot(st, a[3], false, &zo)) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "%s",
                   mode == 3 ? rt_awq_st_usage(mode) : "AWQ_LOAD_SAFETENSORS: invalid fid/destinations/prefix count");
        return -1;
    }
    if (mode == 1 ? (!rt_l3_slot(st, a[4], true, &pout) || !rt_parse_int(a[5], &gsz) || !rt_parse_int(a[6], &zbias))
                  : !rt_parse_int(a[4], &gsz)) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "%s", rt_awq_st_usage(mode));
        return -1;
    }
    int iw[8], iz[8], isc[8], igi[8];
    uint64_t r0[8] = {0}, nr[8] = {0}, c0[8] = {0}, nc[8] = {0};
    W2gAwqOut bp = {0}, sl_pl[8][3];
    W8fAwqProjOut pout_p[8];
    if (!rt_awq_st_prepare_projs(st, mode, f, a + pfx_start, np, gsz, zbias, pk, so, zo, pout, iw, iz, isc, igi,
                                 r0, nr, c0, nc, &bp, pout_p, errcode, errbuf, errsz))
        return -1;
    if (mode == 3) {
        for (int i = 0; i < np; ++i) {
            const RtStTensor *ts3[3] = {&f->tensors[iw[i]], &f->tensors[iz[i]], &f->tensors[isc[i]]};
            uint64_t nrs[3] = {nr[i] >> 3, nr[i] >> 3, nr[i]};
            uint64_t r0s[3] = {r0[i] >> 3, r0[i] >> 3, r0[i]}, c0s[3] = {c0[i], c0[i] >> 7, c0[i] >> 7};
            uint64_t ess[3] = {4u, 4u, (uint64_t)rt_st_dtypes[ts3[2]->dtype].size};
            for (int k = 0; k < 3; ++k) {
                const RtStShard *shk = &f->shards[ts3[k]->shard];
                if (!w2ga_strided_plan(ts3[k]->shape[1], nrs[k], r0s[k], c0s[k], ess[k], shk->data_off,
                                       ts3[k]->begin, &sl_pl[i][k])) {
                    RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD_SAFETENSORS_AWQ_SLICED: shard offset overflow");
                    return -1;
                }
            }
        }
    }
    if (!rt_awq_ensure_buf(st, &st->cu.awq_qw_buf, &st->cu.awq_qw_alloc, (size_t)bp.v3) ||
        !rt_awq_ensure_buf(st, &st->cu.awq_qz_buf, &st->cu.awq_qz_alloc, (size_t)bp.v4) ||
        !rt_awq_ensure_buf(st, &st->cu.awq_sc_buf, &st->cu.awq_sc_alloc, (size_t)bp.v5)) {
        RT_AWQ_ERR("ERR_OOM", "AWQ_LOAD_SAFETENSORS: scratch device buffer allocation failed");
        return -1;
    }

    uint32_t uNtot = (uint32_t)bp.v0, K = (uint32_t)bp.v1, G = (uint32_t)bp.v2;
    CUdeviceptr ppk = pk->dev_ptr, pso = so->dev_ptr, pzo = zo->dev_ptr;
    for (int i = 0; i < np; ++i) {
        const RtStTensor *tw = &f->tensors[iw[i]], *tz = &f->tensors[iz[i]], *ts = &f->tensors[isc[i]];
        const RtStTensor *ts3[3] = {tw, tz, ts};
        const CUdeviceptr bufs3[3] = {st->cu.awq_qw_buf, st->cu.awq_qz_buf, st->cu.awq_sc_buf};
        if (mode == 3) {
            uint64_t rws[3] = {nc[i], nc[i] >> 7, nc[i] >> 7};
            for (int k = 0; k < 3; ++k) {
                const W2gAwqOut *pkp = &sl_pl[i][k];
                if (!rt_st_upload_strided_rows(st, s, &f->shards[ts3[k]->shard], (uint64_t)pkp->v3, rws[k],
                                               (uint64_t)pkp->v0, (uint64_t)pkp->v2, (uint64_t)pkp->v1,
                                               (uint64_t)pkp->v1, bufs3[k], errcode, errbuf, errsz))
                    return -1;
            }
        } else {
            for (int k = 0; k < 3; ++k) {
                const RtStShard *shk = &f->shards[ts3[k]->shard];
                if (!rt_awq_pipe_upload(st, s, shk, shk->data_off + ts3[k]->begin, ts3[k]->end - ts3[k]->begin,
                                        bufs3[k], errcode, errbuf, errsz))
                    return -1;
            }
        }
        uint32_t uN = (uint32_t)pout_p[i].u_n, row_off = (uint32_t)pout_p[i].row_off;
        uint32_t usdt = (uint32_t)w2ga_as_scale_dt_code((int64_t)rt_st_dtypes[ts->dtype].rt), uZb = (uint32_t)zbias;
        CUdeviceptr perm_dev = 0;
        if (mode == 1 && igi[i] >= 0) {
            const RtStTensor *tg = &f->tensors[igi[i]];
            if (tg->rank != 1 || tg->shape[0] != K || rt_st_dtypes[tg->dtype].rt != DT_I32) {
                RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD_SAFETENSORS_GPTQ: bad g_idx shape/dtype");
                return -1;
            }
            if (!rt_awq_gptq_perm_prep(st, s, f, igi[i], NULL, pout, K, G, false, &perm_dev, NULL, NULL, errcode,
                                       errbuf, errsz))
                return -1;
        }
        void *awq_p1[] = {&st->cu.awq_qw_buf, &ppk, &uN, &K, &row_off};
        void *awq_p2[] = {&st->cu.awq_qz_buf, &st->cu.awq_sc_buf, &usdt, &pso, &pzo, &uN, &G, &uNtot, &row_off};
        void *gpt_p1[] = {&st->cu.awq_qw_buf, &perm_dev, &ppk, &uN, &K, &row_off};
        void *gpt_p2[] = {&st->cu.awq_qz_buf, &st->cu.awq_sc_buf, &usdt, &pso, &pzo, &uN, &G, &uZb, &uNtot, &row_off};
        if (rt_awq_launch3(st, mode == 1 ? RT_AWQ_FN_REPACK_GPTQ_QW : RT_AWQ_FN_REPACK_AWQ_QW,
                           (unsigned)pout_p[i].gx1, mode == 1 ? 1u : G, 1u, 256u, mode == 1 ? gpt_p1 : awq_p1,
                           errcode, errbuf, errsz) < 0 ||
            rt_awq_launch3(st, mode == 1 ? RT_AWQ_FN_REPACK_GPTQ_SZ : RT_AWQ_FN_REPACK_AWQ_SZ,
                           (unsigned)pout_p[i].gx2, 1u, 1u, 256u, mode == 1 ? gpt_p2 : awq_p2,
                           errcode, errbuf, errsz) < 0)
            return -1;
        if (mode != 3) s->tensors_loaded += 3u;
    }
    if (mode == 3) {
        if (rt_cuda_sync(st) != CUDA_SUCCESS) {
            st->poisoned = true;
            RT_AWQ_ERR("ERR_CUDA", "AWQ_LOAD_SAFETENSORS_AWQ_SLICED: sync failed");
            return -1;
        }
        s->tensors_loaded += (uint64_t)np * 3u;
    }
    return 1;
}

/* AWQ_W4_GEMM x packed scales zeros perm|0 residual|0 out ws|0 sem|0 xgsum M N K splits */
/* Parses "handle" or "handle+elem_off" for row-sliced AWQ_W4_GEMM calls (zero-copy micro-batching). */
static bool rt_awq_slot_off(RtState *st, const char *tok, bool optional, RtSlot **out, uint64_t *off_elems) {
    *out = NULL;
    *off_elems = 0;
    W2gAwqOut po = {0};
    if (!w8f_awq_parse_slot_off((const uint8_t *)tok, (int64_t)strlen(tok), (uint8_t *)&po, (int64_t)sizeof(po)))
        return false;
    if (po.v0 == 0) return rt_l3_slot(st, tok, optional, out);
    RtSlot *s = rt_lookup_handle(st, (uint64_t)po.v1);
    if (!s || !s->is_cuda || !s->dev_ptr || (uint64_t)po.v2 > (uint64_t)s->numel) return false;
    *out = s;
    *off_elems = (uint64_t)po.v2;
    return true;
}

static int rt_awq_w4_gemm(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    int M = 0, N = 0, K = 0, sp = 0;
    if (!rt_parse_int(a[10], &M) || !rt_parse_int(a[11], &N) ||
        !rt_parse_int(a[12], &K) || !rt_parse_int(a[13], &sp) ||
        M < 1 || M > (1 << 20) || N < 8 || (N & 7) || K < 128 || (K & 127) || sp < 0 || sp > (K / 128) || sp > 65535) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_W4_GEMM expects x pk sc zr perm|0 res|0 out ws|0 sem|0 xgsum|0 M N(%%8) K(%%128) splits");
        return -1;
    }
    bool sem_dirty0 = g_rt_l3_sem_dirty;
    RtSlot *sl[10] = {0};
    uint64_t off[10] = {0};
    W2gAwqSlot wsl[10];
    const unsigned opt_m = (1u << 4) | (1u << 5) | (1u << 7) | (1u << 8) | (1u << 9);
    const unsigned off_m = (1u << 0) | (1u << 5) | (1u << 6);
    for (unsigned i = 0; i < 10u; ++i) {
        bool opt = (opt_m & (1u << i)) != 0u;
        bool ok = (off_m & (1u << i)) ? rt_awq_slot_off(st, a[i], opt, &sl[i], &off[i]) : rt_l3_slot(st, a[i], opt, &sl[i]);
        if (!ok) {
            RT_AWQ_ERR("ERR_STALE_HANDLE", "AWQ_W4_GEMM: invalid handle");
            return -1;
        }
        wsl[i] = w2ga_pack_slot(sl[i], off[i]);
    }
    RtSlot *x = sl[0], *pk = sl[1], *sc = sl[2], *zr = sl[3], *perm = sl[4];
    RtSlot *res = sl[5], *out = sl[6], *ws = sl[7], *sem = sl[8], *xgsum = sl[9];
    uint64_t x_off = off[0], res_off = off[5], out_off = off[6];
    if (sem && sem == g_rt_l3_sem_slot) {
        bool aliased = false;
        for (int i = 0; i < 10; ++i)
            if (i != 8 && sl[i] == sem) aliased = true;
        if (!aliased) g_rt_l3_sem_dirty = sem_dirty0;
    }
    uint32_t m = (uint32_t)M, n = (uint32_t)N, k = (uint32_t)K;
    uint32_t def_sp = (x->dtype == DT_F32 || m == 1u || m > 64u) ? 1u : rt_l3_default_splits(st, m, n, k);
    if (sp == 0 && def_sp == 0u) {
        RT_AWQ_ERR("ERR_NO_CUDA", "AWQ_W4_GEMM split-K requires -DALIEN_ML_HAVE_W4B_LEAVES");
        return -1;
    }
    W2gAwqIn wi = {M, N, K, sp, (int64_t)def_sp, 0, 0, 0, 0, 0, 0, 0};
    W2gAwqOut wo = {0};
    if (w2ga_as_w4_gemm_validate((const uint8_t *)wsl, (int64_t)sizeof(wsl), (const uint8_t *)&wi, (int64_t)sizeof(wi),
                                 (uint8_t *)&wo, (int64_t)sizeof(wo)) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_W4_GEMM: invalid shape/dtype/alignment/aliasing");
        return -1;
    }
    if (!rt_awq_ensure_module(st, errcode, errbuf, errsz)) return -1;
    bool in_f32 = (wo.v7 & 1) != 0, out_f32 = (wo.v7 & 2) != 0;
    uint32_t splits = (uint32_t)wo.v0;
    uint64_t ctas = (uint64_t)wo.v1, ztiles = (uint64_t)wo.v2, sem_need = (uint64_t)wo.v3;
    W2gAwqOut gl_in = {wo.v7 | (res ? 4 : 0), (int64_t)x->dev_ptr, (int64_t)x_off,
                       res ? (int64_t)res->dev_ptr : 0, (int64_t)res_off, (int64_t)out->dev_ptr, (int64_t)out_off, wo.v6};
    W2gAwqOut gl = {0};
    if (w8f_awq_gemm_launch_plan((const uint8_t *)&gl_in, (int64_t)sizeof(gl_in), wo.v5,
                                 (uint8_t *)&gl, (int64_t)sizeof(gl)) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_W4_GEMM: pointer/grid overflow");
        return -1;
    }
    CUdeviceptr px = (CUdeviceptr)gl.v0, pr = (CUdeviceptr)gl.v1, po = (CUdeviceptr)gl.v2;
    if (perm) {
        size_t need_bytes = (size_t)gl.v3;
        if (st->cu.is_capturing && (!st->cu.awq_xperm_buf || st->cu.awq_xperm_alloc < need_bytes)) {
            RT_AWQ_ERR("ERR_CAPTURE", "AWQ_W4_GEMM with perm requires warm-up before CUDA Graph capture");
            return -1;
        }
        if (!rt_awq_ensure_buf(st, &st->cu.awq_xperm_buf, &st->cu.awq_xperm_alloc, need_bytes)) {
            RT_AWQ_ERR("ERR_OOM", "AWQ_W4_GEMM: xperm scratch alloc failed");
            return -1;
        }
        CUdeviceptr psrc = px, pdst = st->cu.awq_xperm_buf, pprm = perm->dev_ptr;
        uint32_t uf32 = in_f32 ? 1u : 0u;
        void *pp[] = {&psrc, &pdst, &pprm, &m, &k, &uf32};
        if (rt_awq_launch3(st, RT_AWQ_FN_PERMUTE_X, (unsigned)gl.v4, 1u, 1u, 256u, pp, errcode, errbuf, errsz) < 0)
            return -1;
        px = st->cu.awq_xperm_buf;
    }

    CUdeviceptr pp = pk->dev_ptr, ps = sc->dev_ptr, pz = zr->dev_ptr;
    uint32_t uout = out_f32 ? 1u : 0u;
    if (in_f32) {
        void *params[] = {&px, &pp, &ps, &pz, &pr, &po, &m, &n, &k, &uout};
        return rt_awq_launch3(st, RT_AWQ_FN_GEMM_F32, (unsigned)(n >> 3), (unsigned)m, 1u, 128u, params, errcode, errbuf, errsz);
    }
    if (m == 1u) {
        void *params[] = {&px, &pp, &ps, &pz, &pr, &po, &n, &k, &uout};
        return rt_awq_launch3(st, RT_AWQ_FN_GEMV_M1, (unsigned)(n >> 3), 1u, 1u, 128u, params, errcode, errbuf, errsz);
    }

    /* Precompute coalesced x_gsum[G, M] on stream (~1.5 us) */
    CUdeviceptr pxg = xgsum->dev_ptr;
    void *gp[] = {&px, &pxg, &m, &k};
    if (rt_awq_launch3(st, RT_AWQ_FN_X_GSUM, (unsigned)gl.v5, 1u, 1u, 256u, gp, errcode, errbuf, errsz) < 0) return -1;

    if (splits > 1u && !rt_l3_sem_zero(st, sem->dev_ptr, (size_t)sem_need)) {
        RT_AWQ_ERR("ERR_CUDA", "AWQ_W4_GEMM: zeroing split-K semaphore failed");
        return -1;
    }
    CUdeviceptr pw = splits > 1u ? ws->dev_ptr : 0, pm = splits > 1u ? sem->dev_ptr : 0;
    void *params[] = {&px, &pp, &ps, &pz, &pxg, &pr, &po, &pw, &pm, &m, &n, &k, &uout, &splits};
    return rt_awq_launch3(st, (int)wo.v4, (unsigned)ctas, (unsigned)splits, (unsigned)ztiles, 256u, params, errcode, errbuf, errsz);
}

/* AWQ_W4_DEQUANT packed scales zeros perm|0 out N K */
static int rt_awq_w4_dequant(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    RtSlot *sl[5] = {0};
    W2gAwqSlot wsl[5];
    CUdeviceptr p[5] = {0};
    int N = 0, K = 0;
    if (!rt_parse_int(a[5], &N) || !rt_parse_int(a[6], &K) || !rt_awq_resolve_pack(st, a, 5u, 1u << 3, sl, wsl, p)) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_W4_DEQUANT expects pk sc zr perm|0 out N(%%8) K(%%128)");
        return -1;
    }
    W2gAwqOut wo = {0};
    if (w2ga_as_w4_dequant_validate((const uint8_t *)wsl, (int64_t)sizeof(wsl), N, K,
                                    (uint8_t *)&wo, (int64_t)sizeof(wo)) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_W4_DEQUANT: buffer shape/dtype/alignment/aliasing error");
        return -1;
    }
    if (!rt_awq_ensure_module(st, errcode, errbuf, errsz)) return -1;
    uint32_t n = (uint32_t)N, k = (uint32_t)K, uout = (uint32_t)wo.v0;
    void *params[] = {&p[0], &p[1], &p[2], &p[3], &p[4], &n, &k, &uout};
    return rt_awq_launch3(st, RT_AWQ_FN_DEQUANT, (unsigned)wo.v1, 1u, 1u, 256u, params, errcode, errbuf, errsz);
}

/* AWQ_QKNORM_ROPE_KV_WRITE_FP8 qkv qnw knw cos sin slots q_out kc vc ks vs B Hq Hkv D bs eps */
static int rt_awq_qknorm_rope_kv_fp8(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    RtSlot *sl[11] = {0};
    W2gAwqSlot wsl[11];
    CUdeviceptr p[11] = {0};
    int B = 0, Hq = 0, Hkv = 0, D = 0, bs = 0;
    char *end = NULL;
    double eps = strtod(a[16], &end);
    if (!rt_parse_int(a[11], &B) || !rt_parse_int(a[12], &Hq) || !rt_parse_int(a[13], &Hkv) ||
        !rt_parse_int(a[14], &D) || !rt_parse_int(a[15], &bs) || !end || *end ||
        !rt_awq_resolve_pack(st, a, 11u, 0u, sl, wsl, p)) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_QKNORM_ROPE_KV_WRITE_FP8: bad args");
        return -1;
    }
    W2gAwqIn wi = {B, Hq, Hkv, D, bs, w2ga_f64_bits(eps), 0, 0, 0, 0, 0, 0};
    W2gAwqOut wo = {0};
    if (w2ga_as_qknorm_rope_fp8_validate((const uint8_t *)wsl, (int64_t)sizeof(wsl),
                                         (const uint8_t *)&wi, (int64_t)sizeof(wi),
                                         (uint8_t *)&wo, (int64_t)sizeof(wo)) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_QKNORM_ROPE_KV_WRITE_FP8: dtype/shape/aliasing mismatch");
        return -1;
    }
    if (!rt_awq_ensure_module(st, errcode, errbuf, errsz)) return -1;
    uint32_t ub = (uint32_t)B, uhq = (uint32_t)Hq, uhkv = (uint32_t)Hkv, ud = (uint32_t)D;
    uint32_t ubs = (uint32_t)bs, unslots = (uint32_t)wo.v0, sc_f16 = (uint32_t)wo.v1;
    float feps = (float)eps;
    void *params[] = {&p[0], &p[1], &p[2], &p[3], &p[4], &p[5], &p[6], &p[7], &p[8], &p[9], &p[10],
                      &ub, &uhq, &uhkv, &ud, &ubs, &unslots, &sc_f16, &feps};
    return rt_awq_launch3(st, RT_AWQ_FN_QKNORM_ROPE_FP8, (unsigned)wo.v2, 1u, 1u, 128u, params, errcode, errbuf, errsz);
}

static bool rt_awq_sym_read_row(const RtStShard *sh, int64_t base_off, int64_t g, int64_t row_b, int64_t col0_b,
                                int64_t read_b, void *dst, const char *what, char *errcode, char *errbuf, size_t errsz) {
    uint64_t off = 0;
    if (!w8f_awq_sym_row_off(base_off, g, row_b, col0_b, read_b, (int64_t)sh->map_len, (uint8_t *)&off,
                             (int64_t)sizeof(off)) ||
        !rt_st_guarded_copy(dst, sh->map + off, (size_t)read_b)) {
        RT_AWQ_ERR("ERR_IO", "SYMGPTQ: %s read failed", what);
        return false;
    }
    return true;
}

/* Validates symmetric GPTQ qzeros == 0x77777777 (z = 7 + 1 = 8) and identity g_idx on [r0..r0+nr, c0..c0+nc). */
static bool rt_awq_symgptq_check_sym(const RtStFile *f, int iz, int igi,
                                     uint64_t r0, uint64_t nr, uint64_t c0, uint64_t nc,
                                     char *errcode, char *errbuf, size_t errsz) {
    const RtStTensor *tz = &f->tensors[iz];
    const RtStShard *shz = &f->shards[tz->shard];
    if (!rt_st_check_size(shz, errcode, errbuf, errsz)) return false;
    uint64_t g0 = c0 >> 7, ng = nc >> 7, nzcol = nr >> 3;
    W2gAwqOut zp = {0};
    if (!w2ga_strided_plan(tz->shape[1], nzcol, r0 >> 3, g0, 4u, shz->data_off, tz->begin, &zp) ||
        (uint64_t)zp.v1 > (uint64_t)SIZE_MAX) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "SYMGPTQ: qzeros size overflow");
        return false;
    }
    uint32_t *zrow = (uint32_t *)malloc((size_t)zp.v1);
    if (!zrow) { RT_AWQ_ERR("ERR_OOM", "SYMGPTQ: qzeros host scratch OOM"); return false; }
    bool ok = true;
    for (uint64_t g = 0; ok && g < ng; ++g) {
        if (!rt_awq_sym_read_row(shz, zp.v3, (int64_t)g, zp.v0, zp.v2, zp.v1, zrow, "qzeros", errcode, errbuf, errsz)) {
            ok = false;
            break;
        }
        int64_t bad_j = w2ga_as_check_sym_qzeros((const uint8_t *)zrow, zp.v1, (int64_t)nzcol);
        if (bad_j >= 0) {
            RT_AWQ_ERR("ERR_INVALID_ARG", "SYMGPTQ: non-symmetric qzeros 0x%08x (expected 0x77777777)", zrow[bad_j]);
            ok = false;
            break;
        }
    }
    free(zrow);
    if (!ok || igi < 0) return ok;
    const RtStTensor *tg = &f->tensors[igi];
    const RtStShard *shg = &f->shards[tg->shard];
    if (!rt_st_check_size(shg, errcode, errbuf, errsz)) return false;
    uint64_t c_end = 0;
    W2gAwqOut gp = {0};
    if (tg->rank != 1 || rt_st_dtypes[tg->dtype].rt != DT_I32 ||
        __builtin_add_overflow(c0, nc, &c_end) || c_end > tg->shape[0] ||
        !w2ga_strided_plan(1u, nc, 0u, c0, 4u, shg->data_off, tg->begin, &gp) ||
        (uint64_t)gp.v1 > (uint64_t)SIZE_MAX) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "SYMGPTQ: invalid g_idx tensor");
        return false;
    }
    int32_t *gi = (int32_t *)malloc((size_t)gp.v1);
    if (!gi) { RT_AWQ_ERR("ERR_OOM", "SYMGPTQ: g_idx host scratch OOM"); return false; }
    ok = rt_awq_sym_read_row(shg, gp.v3, 0, 0, 0, gp.v1, gi, "g_idx", errcode, errbuf, errsz);
    if (ok && w2ga_as_check_sym_gidx((const uint8_t *)gi, gp.v1, (int64_t)c0, (int64_t)nc) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "SYMGPTQ: desc_act / non-identity g_idx not supported");
        ok = false;
    }
    free(gi);
    return ok;
}

/* Reads GPTQ scales [c0/128..+G, r0..+nr] and transposes to W4T [nr, G] f32 in dst_f32. */
static bool rt_awq_symgptq_scales_host(const RtStFile *f, int isc,
                                       uint64_t r0, uint64_t nr, uint64_t c0, uint64_t nc,
                                       float *dst_f32, char *errcode, char *errbuf, size_t errsz) {
    const RtStTensor *ts = &f->tensors[isc];
    const RtStShard *shs = &f->shards[ts->shard];
    if (!rt_st_check_size(shs, errcode, errbuf, errsz)) return false;
    int rts = rt_st_dtypes[ts->dtype].rt;
    uint64_t es = (uint64_t)rt_st_dtypes[ts->dtype].size, g0 = c0 >> 7, ng = nc >> 7;
    W2gAwqOut sp = {0};
    if (!w2ga_strided_plan(ts->shape[1], nr, r0, g0, es, shs->data_off, ts->begin, &sp) ||
        (uint64_t)sp.v1 > (uint64_t)SIZE_MAX) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "SYMGPTQ: scales size overflow");
        return false;
    }
    uint8_t *rowbuf = (uint8_t *)malloc((size_t)sp.v1);
    if (!rowbuf) { RT_AWQ_ERR("ERR_OOM", "SYMGPTQ: scale row OOM"); return false; }
    int64_t dst_bytes = (int64_t)(nr * ng * 4u);
    bool ok = true;
    for (uint64_t g = 0; ok && g < ng; ++g) {
        W2gAwqIn ti = {(int64_t)nr, (int64_t)ng, (int64_t)g, (int64_t)rts, 0, 0, 0, 0, 0, 0, 0, 0};
        if (!rt_awq_sym_read_row(shs, sp.v3, (int64_t)g, sp.v0, sp.v2, sp.v1, rowbuf, "scales", errcode, errbuf, errsz))
            ok = false;
        else if (w2ga_as_transpose_scales_row(rowbuf, sp.v1, (uint8_t *)dst_f32, dst_bytes,
                                              (const uint8_t *)&ti, (int64_t)sizeof(ti)) != 0) {
            RT_AWQ_ERR("ERR_INVALID_ARG", "SYMGPTQ: non-finite scale");
            ok = false;
        }
    }
    free(rowbuf);
    return ok;
}

/* Uploads qweight slice [c0/8..+nc/8, r0..+nr] and repacks into W4T L3 packed at (dst_pk, row_off). */
static bool rt_awq_symgptq_repack_slice(RtState *st, RtStState *s, const RtStFile *f, int iw,
                                        uint64_t r0, uint64_t nr, uint64_t c0, uint64_t nc,
                                        CUdeviceptr dst_pk, uint32_t row_off,
                                        char *errcode, char *errbuf, size_t errsz) {
    const RtStTensor *tw = &f->tensors[iw];
    const RtStShard *shw = &f->shards[tw->shard];
    W2gAwqOut wp = {0}, rp = {0};
    if (!w2ga_strided_plan(tw->shape[1], nr, r0, c0 >> 3, 4u, shw->data_off, tw->begin, &wp) ||
        !w8f_awq_repack_slice_plan((int64_t)nr, (int64_t)nc, wp.v1, (uint8_t *)&rp, (int64_t)sizeof(rp))) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "SYMGPTQ: qweight slice size/grid overflow");
        return false;
    }
    if (!rt_awq_ensure_buf(st, &st->cu.awq_qw_buf, &st->cu.awq_qw_alloc, (size_t)rp.v1)) {
        RT_AWQ_ERR("ERR_OOM", "SYMGPTQ: scratch GPU buffer OOM");
        return false;
    }
    bool uok = (r0 == 0 && nr == tw->shape[1])
                   ? rt_st_upload(st, s, shw, (uint64_t)wp.v3, (uint64_t)rp.v1, st->cu.awq_qw_buf, NULL, errcode, errbuf, errsz)
                   : rt_st_upload_strided_rows(st, s, shw, (uint64_t)wp.v3, (uint64_t)rp.v0, (uint64_t)wp.v0,
                                               (uint64_t)wp.v2, (uint64_t)wp.v1, (uint64_t)wp.v1, st->cu.awq_qw_buf,
                                               errcode, errbuf, errsz);
    if (!uok) return false;
    CUdeviceptr perm_dev = 0;
    uint32_t uN = (uint32_t)nr, uK = (uint32_t)nc;
    void *p1[] = {&st->cu.awq_qw_buf, &perm_dev, &dst_pk, &uN, &uK, &row_off};
    return rt_awq_launch3(st, RT_AWQ_FN_REPACK_GPTQ_QW, (unsigned)rp.v2, 1u, 1u, 256u, p1, errcode, errbuf, errsz) > 0;
}

/* Resolves & validates PREFIX.{qweight,qzeros,scales,g_idx?} for symmetric GPTQ W4. */
static bool rt_awq_symgptq_lookup(const RtStFile *f, const char *pfx, uint64_t exp_n, uint64_t exp_k,
                                  int *iw, int *iz, int *isc, int *igi,
                                  uint64_t *out_n, uint64_t *out_k, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_awq_st_lookup_triplet(f, pfx, true, iw, iz, isc, igi, errcode, errbuf, errsz)) return false;
    W2gAwqStMeta stm = w2ga_pack_st_meta(&f->tensors[*iw], &f->tensors[*iz], &f->tensors[*isc]);
    W2gAwqIn stin = {1, 0, 0, 0, 0, 0, (int64_t)exp_n, (int64_t)exp_k, 0, 0, 0, 0};
    W2gAwqOut sto = {0};
    if (w2ga_as_st_proj_check((const uint8_t *)&stm, (int64_t)sizeof(stm), (const uint8_t *)&stin, (int64_t)sizeof(stin),
                              (uint8_t *)&sto, (int64_t)sizeof(sto)) != 0) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "SYMGPTQ: bad rank/dtype/shape for %.200s", pfx);
        return false;
    }
    *out_n = (uint64_t)sto.v0;
    *out_k = (uint64_t)sto.v1;
    return true;
}

/* Shared stream sync + poison + tensors_loaded tail for symmetric GPTQ W4/MoE loaders. */
static int rt_awq_sym_finish(RtState *st, RtStState *s, bool ok, uint64_t add_tensors, const char *verb,
                             char *errcode, char *errbuf, size_t errsz) {
    CUresult sr = rt_cuda_sync(st);
    if (ok && sr != CUDA_SUCCESS) {
        st->poisoned = true;
        RT_AWQ_ERR("ERR_CUDA", "%s: sync failed", verb);
        return -1;
    }
    if (ok) s->tensors_loaded += add_tensors;
    return ok ? 1 : -1;
}

/* AWQ_LOAD_SYMGPTQ_W4 fid packed scales tok1 [tok2 ...]:
 * Repacks 1..8 sliced symmetric GPTQ projections ("PREFIX[@r0:nr:c0:nc]") into W4T L3 packed + [N_tot, K/128] f32. */
static int rt_awq_load_symgptq_w4(RtState *st, char **a, int nargs, char *errcode, char *errbuf, size_t errsz) {
    RtStState *s = NULL;
    RtStFile *f = NULL;
    if (!rt_awq_st_enter(st, "AWQ_LOAD_SYMGPTQ_W4", true, (nargs >= 4) ? a[0] : NULL, &s, &f, errcode, errbuf, errsz))
        return -1;
    RtSlot *pk = NULL, *sc = NULL;
    int np = nargs - 3;
    if (nargs < 4 || !f || np < 1 || np > 8 || !rt_l3_slot(st, a[1], false, &pk) || !rt_l3_slot(st, a[2], false, &sc)) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD_SYMGPTQ_W4 expects fid packed scales tok1 [..tok8]");
        return -1;
    }
    int iw[8], iz[8], isc[8], igi[8];
    uint64_t r0[8] = {0}, nr[8] = {0}, c0[8] = {0}, nc[8] = {0};
    W2gAwqOut bp = {0};
    W8fAwqProjOut pout_p[8];
    if (!rt_awq_st_prepare_projs(st, 2, f, a + 3, np, 128, 0, pk, sc, NULL, NULL, iw, iz, isc, igi,
                                 r0, nr, c0, nc, &bp, pout_p, errcode, errbuf, errsz))
        return -1;
    if (w2ga_as_w4t_packed_words(bp.v0, bp.v1) != bp.v7) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD_SYMGPTQ_W4: packed word count mismatch");
        return -1;
    }
    uint64_t G = (uint64_t)bp.v2, sc_bytes = (uint64_t)bp.v6;
    float *h_sc = (float *)malloc((size_t)sc_bytes);
    if (!h_sc) { RT_AWQ_ERR("ERR_OOM", "AWQ_LOAD_SYMGPTQ_W4: host scale buffer OOM"); return -1; }
    bool ok = true;
    for (int i = 0; ok && i < np; ++i) {
        uint32_t row_off = (uint32_t)pout_p[i].row_off;
        ok = rt_awq_symgptq_check_sym(f, iz[i], igi[i], r0[i], nr[i], c0[i], nc[i], errcode, errbuf, errsz) &&
             rt_awq_symgptq_scales_host(f, isc[i], r0[i], nr[i], c0[i], nc[i], h_sc + (uint64_t)row_off * G,
                                        errcode, errbuf, errsz) &&
             rt_awq_symgptq_repack_slice(st, s, f, iw[i], r0[i], nr[i], c0[i], nc[i], pk->dev_ptr, row_off,
                                         errcode, errbuf, errsz);
    }
    if (ok && st->cu.cuMemcpyHtoDAsync_v2(sc->dev_ptr, h_sc, (size_t)sc_bytes, st->cu.stream) != CUDA_SUCCESS) {
        RT_AWQ_ERR("ERR_CUDA", "AWQ_LOAD_SYMGPTQ_W4: scale upload failed");
        ok = false;
    }
    int rc = rt_awq_sym_finish(st, s, ok, (uint64_t)np * 3u, "AWQ_LOAD_SYMGPTQ_W4", errcode, errbuf, errsz);
    free(h_sc);
    return rc;
}

/* Looks up, verifies symmetry, transposes scales, and repacks one symmetric GPTQ projection slice. */
static bool rt_awq_sym_load_proj(RtState *st, RtStState *s, const RtStFile *f, const char *pfx,
                                 uint64_t exp_n, uint64_t exp_k, uint64_t r0, uint64_t nr, uint64_t c0, uint64_t nc,
                                 float *dst_sc, CUdeviceptr dst_pk, uint32_t row_off,
                                 char *errcode, char *errbuf, size_t errsz) {
    int iw, iz, isc, igi;
    uint64_t nf, kf;
    return rt_awq_symgptq_lookup(f, pfx, exp_n, exp_k, &iw, &iz, &isc, &igi, &nf, &kf, errcode, errbuf, errsz) &&
           rt_awq_symgptq_check_sym(f, iz, igi, r0, nr, c0, nc, errcode, errbuf, errsz) &&
           rt_awq_symgptq_scales_host(f, isc, r0, nr, c0, nc, dst_sc, errcode, errbuf, errsz) &&
           rt_awq_symgptq_repack_slice(st, s, f, iw, r0, nr, c0, nc, dst_pk, row_off, errcode, errbuf, errsz);
}

/* AWQ_LOAD_SYMGPTQ_MOE_W4 fid layer E e0 I i0 I_full D gu_p gu_s dn_p dn_s:
 * Repacks E symmetric GPTQ experts e0..e0+E-1 of one Qwen3-MoE layer into Q3 W4T layout. */
static int rt_awq_load_symgptq_moe_w4(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    RtStState *s = NULL;
    RtStFile *f = NULL;
    if (!rt_awq_st_enter(st, "AWQ_LOAD_SYMGPTQ_MOE_W4", true, a[0], &s, &f, errcode, errbuf, errsz)) return -1;
    int layer = 0, E = 0, e0 = 0, I = 0, i0 = 0, If = 0, D = 0;
    RtSlot *sl[4] = {0};
    W2gAwqSlot wsl[4];
    CUdeviceptr dp[4] = {0};
    if (!f || !rt_parse_int(a[1], &layer) || !rt_parse_int(a[2], &E) || !rt_parse_int(a[3], &e0) ||
        !rt_parse_int(a[4], &I) || !rt_parse_int(a[5], &i0) || !rt_parse_int(a[6], &If) || !rt_parse_int(a[7], &D) ||
        !rt_awq_resolve_pack(st, a + 8, 4u, 0u, sl, wsl, dp)) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD_SYMGPTQ_MOE_W4 expects fid layer E e0 I i0 If D pgu sgu pdn sdn");
        return -1;
    }
    RtSlot *pgu = sl[0], *sgu = sl[1], *pdn = sl[2], *sdn = sl[3];
    W2gAwqIn wi = {layer, E, e0, I, i0, If, D, 0, 0, 0, 0, 0};
    W2gAwqOut wo = {0};
    if (w2ga_as_symgptq_moe_plan((const uint8_t *)wsl, (int64_t)sizeof(wsl), (const uint8_t *)&wi, (int64_t)sizeof(wi),
                                 (uint8_t *)&wo, (int64_t)sizeof(wo)) != 0 ||
        (uint64_t)wo.v4 > (uint64_t)SIZE_MAX || (uint64_t)wo.v5 > (uint64_t)SIZE_MAX) {
        RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD_SYMGPTQ_MOE_W4: geometry/buffer/alignment mismatch");
        return -1;
    }
    if (!rt_awq_ensure_module(st, errcode, errbuf, errsz)) return -1;
    uint32_t uI = (uint32_t)I, uD = (uint32_t)D, uIf = (uint32_t)If, ui0 = (uint32_t)i0;
    uint64_t uE = (uint64_t)(uint32_t)E, gus_b = (uint64_t)wo.v4, dns_b = (uint64_t)wo.v5;
    float *h_gus = (float *)malloc((size_t)gus_b), *h_dns = (float *)malloc((size_t)dns_b);
    if (!h_gus || !h_dns) {
        free(h_gus); free(h_dns);
        RT_AWQ_ERR("ERR_OOM", "AWQ_LOAD_SYMGPTQ_MOE_W4: host scale buffer OOM");
        return -1;
    }
    bool ok = true;
    for (uint64_t e = 0; ok && e < uE; ++e) {
        W2gAwqOut mi = {(int64_t)e, wo.v0, wo.v1, wo.v2, wo.v3, (int64_t)uI, (int64_t)uD, 0}, mo = {0};
        if (w8f_awq_moe_expert_offs((const uint8_t *)&mi, (int64_t)sizeof(mi), (uint8_t *)&mo, (int64_t)sizeof(mo)) != 0) {
            RT_AWQ_ERR("ERR_INVALID_ARG", "AWQ_LOAD_SYMGPTQ_MOE_W4: expert offset overflow");
            ok = false;
            break;
        }
        char pfx[192];
        int ge = e0 + (int)e;
        CUdeviceptr d_pgu = pgu->dev_ptr + (uint64_t)mo.v0, d_pdn = pdn->dev_ptr + (uint64_t)mo.v1;
        float *e_gus = h_gus + (uint64_t)mo.v2, *e_dns = h_dns + (uint64_t)mo.v3;
        static const char *const gu_names[2] = {"gate_proj", "up_proj"};
        for (int k = 0; ok && k < 2; ++k) {
            snprintf(pfx, sizeof(pfx), "model.layers.%d.mlp.experts.%d.%s", layer, ge, gu_names[k]);
            ok = rt_awq_sym_load_proj(st, s, f, pfx, uIf, uD, ui0, uI, 0, uD, e_gus + (uint64_t)k * (uint64_t)mo.v4,
                                      d_pgu, (uint32_t)(k * (int)uI), errcode, errbuf, errsz);
        }
        if (ok) {
            snprintf(pfx, sizeof(pfx), "model.layers.%d.mlp.experts.%d.down_proj", layer, ge);
            ok = rt_awq_sym_load_proj(st, s, f, pfx, uD, uIf, 0, uD, ui0, uI, e_dns, d_pdn, 0u, errcode, errbuf, errsz);
        }
    }
    if (ok &&
        (st->cu.cuMemcpyHtoDAsync_v2(sgu->dev_ptr, h_gus, (size_t)gus_b, st->cu.stream) != CUDA_SUCCESS ||
         st->cu.cuMemcpyHtoDAsync_v2(sdn->dev_ptr, h_dns, (size_t)dns_b, st->cu.stream) != CUDA_SUCCESS)) {
        RT_AWQ_ERR("ERR_CUDA", "AWQ_LOAD_SYMGPTQ_MOE_W4: scale upload failed");
        ok = false;
    }
    int rc = rt_awq_sym_finish(st, s, ok, uE * 9u, "AWQ_LOAD_SYMGPTQ_MOE_W4", errcode, errbuf, errsz);
    free(h_gus);
    free(h_dns);
    return rc;
}

/* Returns 1 handled OK, -1 handled error, 0 not an AWQ_ verb. */
static int rt_cuda_awq_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                    char *payload, size_t psz, char *errcode, char *errbuf, size_t errsz) {
    if (verb[0] != 'A' || verb[1] != 'W' || verb[2] != 'Q' || verb[3] != '_') return 0;
    int nargs = ntoks - 3;
    int64_t vid = w8f_awq_classify_verb((const uint8_t *)verb, (int64_t)strlen(verb), nargs);
    if (vid == 0) return 0;
    payload[0] = '\0';
    if (!rt_l3_supported(st)) {
        RT_AWQ_ERR("ERR_UNSUPPORTED", "AWQ/GPTQ kernels require an sm_80+ NVIDIA CUDA device");
        return -1;
    }
    if (vid == -1) {
        static const struct { const char *v; int n; } exp_a[9] = {
            {"AWQ_PREPARE", 0}, {"AWQ_PLAN", 3}, {"AWQ_REPACK_AWQ", 10}, {"AWQ_REPACK_GPTQ", 13},
            {"AWQ_LOAD_SYMGPTQ_MOE_W4", 12}, {"AWQ_W4_GEMM", 14}, {"AWQ_W4_DEQUANT", 7},
            {"AWQ_QKNORM_ROPE_KV_WRITE_FP8", 17}, {"AWQ_TRIM_SCRATCH", 0},
        };
        for (int i = 0; i < 9; ++i)
            if (strcmp(verb, exp_a[i].v) == 0) {
                RT_AWQ_ERR("ERR_PARSE", "%s expects %d args", verb, exp_a[i].n);
                return -1;
            }
        RT_AWQ_ERR("ERR_PARSE", "%s: wrong argument count (%d)", verb, nargs);
        return -1;
    }
    if (vid < 0) {
        RT_AWQ_ERR("ERR_PARSE", "unknown AWQ verb");
        return -1;
    }
    char **a = toks + 3;
    typedef int (*RtAwqStdFn)(RtState *, char **, char *, char *, size_t);
    static const RtAwqStdFn std_tbl[14] = {
        [9] = rt_awq_load_symgptq_moe_w4, [10] = rt_awq_w4_gemm,
        [11] = rt_awq_w4_dequant,         [12] = rt_awq_qknorm_rope_kv_fp8,
    };
    if (vid > 0 && vid < 14 && std_tbl[vid]) return std_tbl[vid](st, a, errcode, errbuf, errsz);
    switch (vid) {
        case 1:
            return rt_awq_ensure_module(st, errcode, errbuf, errsz) &&
                   rt_l3_ensure_module(st, errcode, errbuf, errsz) &&
#ifdef ALIEN_ML_RT_CUDA_QWEN3_MOE_H
                   rt_q3_ensure_module(st, errcode, errbuf, errsz) &&
#endif
                   rt_w4t_ensure_module(st, errcode, errbuf, errsz) ? 1 : -1;
        case 2:
            return rt_awq_plan(st, a, payload, psz, errcode, errbuf, errsz);
        case 3:
        case 4:
            return rt_awq_repack(st, vid == 4, a, errcode, errbuf, errsz);
        case 5:
        case 6:
        case 7:
            return rt_awq_load_safetensors(st, vid == 5 ? 0 : (vid == 6 ? 3 : 1), a, nargs, errcode, errbuf, errsz);
        case 8:
            return rt_awq_load_symgptq_w4(st, a, nargs, errcode, errbuf, errsz);
        case 13:
            if (st->cu.is_capturing) {
                RT_AWQ_ERR("ERR_CAPTURE", "AWQ_TRIM_SCRATCH not allowed during capture");
                return -1;
            }
            rt_awq_trim_scratch(st);
            return 1;
        default:
            RT_AWQ_ERR("ERR_PARSE", "unknown AWQ verb");
            return -1;
    }
}

#else /* Non-PTX CPU-only build: fail closed with ERR_NO_CUDA on all AWQ_* verbs (zero helper stubs). */
static inline bool rt_awq_ensure_buf(RtState *st, CUdeviceptr *ptr, size_t *alloc, size_t need) {
    (void)st; (void)ptr; (void)alloc; (void)need;
    return false;
}
static inline int rt_cuda_awq_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                           char *payload, size_t psz, char *errcode, char *errbuf, size_t errsz) {
    (void)st; (void)toks; (void)ntoks;
    if (!verb || strncmp(verb, "AWQ_", 4) != 0) return 0;
    if (payload && psz > 0) payload[0] = '\0';
    strcpy(errcode, "ERR_NO_CUDA");
    snprintf(errbuf, errsz, "%s requires generated PTX and W2G leaves", verb);
    return -1;
}
#endif /* ALIEN_ML_HAVE_W2G_LEAVES */

#endif /* ALIEN_ML_RT_CUDA_AWQ_GPTQ_H */
