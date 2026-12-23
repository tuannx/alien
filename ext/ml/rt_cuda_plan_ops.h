#ifndef ALIEN_ML_RT_CUDA_PLAN_OPS_H
#define ALIEN_ML_RT_CUDA_PLAN_OPS_H

#include <stddef.h>

#include "rt_common.h"
#include "rt_fp8.h"
/* CR5-W3: fast TBE PTX body (appended to RT_CUDA_PLAN_RECSYS_PTX) and its per-session binding. */
#include "rt_cuda_tbe_fast.h"
#include "rt_cuda_hstu_fast.h" /* CR6-W2 */
#include "rt_cuda_topk_fast.h" /* CR7-W2 */

/* Built-in PTX 7.0 GPU plan op kernels (sm_80+, 0 spills, stream-ordered & CUDA-Graph-safe):
 * Single-table and batched multi-table ops.
 * Emitted into rt_cuda_plan_ops_ptx.h from ext/ml/kernels/emit_plan_ops*.aln. */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_plan_ops_ptx.h"
#endif

typedef struct {
    CUfunction *fn;
    const char *name;
} RtPoModSym;

/* Shared symbol binder (callers invoke cuModuleLoadDataEx directly on PTX symbols so pack_ptx compresses them). */
__attribute__((unused))
static bool rt_po_bind_mod(RtState *st, CUmodule mod, CUresult load_r, CUmodule *dst_mod,
                           const RtPoModSym *tab, size_t n, const char *tag,
                           char *errcode, char *errbuf, size_t errsz) {
    if (load_r != CUDA_SUCCESS || !mod) {
        if (errcode) strcpy(errcode, "ERR_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuModuleLoadDataEx(%s) failed: %d", tag, load_r);
        return false;
    }
    for (size_t i = 0; i < n; ++i) {
        if (st->cu.cuModuleGetFunction(tab[i].fn, mod, tab[i].name) != CUDA_SUCCESS) {
            st->cu.cuModuleUnload(mod);
            if (errcode) strcpy(errcode, "ERR_CUDA");
            if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuModuleGetFunction(%s) failed", tab[i].name);
            return false;
        }
    }
    *dst_mod = mod;
    return true;
}

__attribute__((unused))
static bool rt_cuda_ensure_plan_ops_mod(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.plan_ops_mod) return true;
    if (!st->is_cuda || !st->cu.loaded) {
        if (errcode) strcpy(errcode, "ERR_NO_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "CUDA not initialized");
        return false;
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    if (errcode) strcpy(errcode, "ERR_NO_CUDA");
    if (errbuf && errsz > 0) snprintf(errbuf, errsz, "plan_ops: built without generated PTX overlay");
    return false;
#else
    RtPoModSym tab[9] = {
        { &st->cu.fn_plan_emb_bag,     "alien_plan_embedding_bag_f32" },
        { &st->cu.fn_plan_emb_bag_bwd, "alien_plan_embedding_bag_bwd_f32" },
        { &st->cu.fn_plan_rwad_state,  "alien_plan_rowwise_adagrad_state_f32" },
        { &st->cu.fn_plan_rwad_param,  "alien_plan_rowwise_adagrad_param_f32" },
        { &st->cu.fn_plan_j2p,         "alien_plan_jagged_to_padded_f32" },
        { &st->cu.fn_plan_p2j,         "alien_plan_padded_to_jagged_f32" },
        { &st->cu.fn_plan_bucketize,   "alien_plan_bucketize_f32_i64" },
        { &st->cu.fn_plan_argsort,     "alien_plan_argsort_i64_rank" },
        { &st->cu.fn_plan_unique_cons, "alien_plan_unique_consecutive_i64" }
    };
    memset(st->fn_plan_muon, 0, sizeof(st->fn_plan_muon));
    CUmodule mod = NULL;
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_CUDA_PLAN_OPS_PTX, 0, NULL, NULL);
    return rt_po_bind_mod(st, mod, r, &st->cu.plan_ops_mod, tab, 9, "plan_ops", errcode, errbuf, errsz);
#endif
}

/* CR2-W3 / CR3-W1: built-in PTX 7.0 GPU RecSys plan kernels (TBE, interaction, GEMM epilogue,
 * P2J, HSTU, TOPK_F32, replay batch copy, plus fast TBE/HSTU/TOPK bodies). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
static const char RT_CUDA_PLAN_RECSYS_PTX[] =
    RT_CUDA_PLAN_RECSYS_CORE_PTX
    RT_CUDA_TOPK_F32_PTX_SRC RT_CUDA_BCOPY_PTX_SRC RT_CUDA_TBE_FAST_PTX_SRC RT_CUDA_HSTU_FAST_PTX_SRC
    RT_CUDA_TOPK_FAST_PTX_SRC; /* CR7-W2 */
#endif

__attribute__((unused))
static bool rt_cuda_ensure_plan_recsys_mod(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.plan_recsys_mod) return true;
    if (!st->is_cuda || !st->cu.loaded) {
        if (errcode) strcpy(errcode, "ERR_NO_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "CUDA not initialized");
        return false;
    }
    if (st->cu.is_capturing) {
        if (errcode) strcpy(errcode, "ERR_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "plan_recsys module must load before stream capture");
        return false;
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    if (errcode) strcpy(errcode, "ERR_NO_CUDA");
    if (errbuf && errsz > 0) snprintf(errbuf, errsz, "plan_recsys: built without generated PTX overlay");
    return false;
#else
    CUfunction topk_fn = NULL, bcopy_fn = NULL;
    RtPoModSym tab[17] = {
        { &st->cu.fn_pr_tbe_fwd, "alien_pr_tbe_fwd" },
        { &st->cu.fn_pr_tbe_insert, "alien_pr_tbe_insert" },
        { &st->cu.fn_pr_tbe_assign, "alien_pr_tbe_assign" },
        { &st->cu.fn_pr_tbe_accum, "alien_pr_tbe_accum" },
        { &st->cu.fn_pr_tbe_adagrad, "alien_pr_tbe_adagrad" },
        { &st->cu.fn_pr_tbe_qfwd, "alien_pr_tbe_quant_fwd" },
        { &st->cu.fn_pr_interact_fwd, "alien_pr_interact_fwd" },
        { &st->cu.fn_pr_interact_bwd, "alien_pr_interact_bwd" },
        { &st->cu.fn_pr_interact_fwd_smem, "alien_pr_interact_fwd_smem" },
        { &st->cu.fn_pr_interact_bwd_smem, "alien_pr_interact_bwd_smem" },
        { &st->cu.fn_pr_gemm_epi, "alien_pr_gemm_epi" },
        { &st->cu.fn_pr_p2j, "alien_pr_p2j_bsearch" },
        { &st->cu.fn_pr_hstu_fwd, "alien_pr_hstu_fwd" },
        { &st->cu.fn_pr_hstu_dq, "alien_pr_hstu_dq" },
        { &st->cu.fn_pr_hstu_dkv, "alien_pr_hstu_dkv" },
        { &topk_fn, "alien_topk_f32_radix" },
        { &bcopy_fn, "alien_plan_batch_copy" }
    };
    CUmodule mod = NULL;
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_CUDA_PLAN_RECSYS_PTX, 0, NULL, NULL);
    if (!rt_po_bind_mod(st, mod, r, &st->cu.plan_recsys_mod, tab, 17, "plan_recsys", errcode, errbuf, errsz))
        return false;
    st->cu.fn_pr_topk = topk_fn;
    st->cu.fn_pr_bcopy = bcopy_fn;
    st->cu.bcopy_probe_state = 0;
    (void)rt_tbe_fast_bind(st, st->cu.plan_recsys_mod, NULL);
    (void)rt_hstu_fast_bind(st, st->cu.plan_recsys_mod, NULL);
    (void)rt_topk_fast_bind(st, st->cu.plan_recsys_mod, NULL);
    return true;
#endif
}

#ifndef RT_CUDA_PLAN_OPS_PTX_ONLY

#ifndef ALIEN_ML_HAVE_W7_CUDA_OPS_LEAVES
#error "ext/ml/rt_cuda_plan_ops.h requires -DALIEN_ML_HAVE_W7_CUDA_OPS_LEAVES + rt_w7_planops_leaves.o"
#endif

/* Forward declarations shared with rt_cuda_kernels.h / alien_ml_rt.c. */
static bool rt_cuda_alloc_dev(RtState *st, size_t nbytes, CUdeviceptr *out_ptr, size_t *out_alloc);
static void rt_cuda_free_dev(RtState *st, CUdeviceptr ptr, size_t alloc_bytes);

/* Flat slot metadata IPC record pinned to ext/ml/kernels/rt_w7_planops_leaves.aln (48 B). */
typedef struct {
    uint64_t flags;   /* bit0=present, bit1=is_cuda, bit2=readonly, bit3=is_kv_pool */
    uint64_t dtype;   /* RtDtype enum value */
    int64_t numel;    /* element count of the slot */
    uint64_t addr;    /* device pointer (CUDA) or host pointer (CPU) as u64 */
    uint64_t nbytes;  /* byte size of the slot payload */
    uint64_t ptr_id;  /* unique RtSlot* identity for exact same-slot alias checks */
} RtPoSlotMeta;

/* Launch geometry of the HSTU kernels (64 B, pinned to w7_po_hstu_check + rt_cuda_hstu_fast.h):
 * G lanes of 16 columns per row (power of 2), QB rows per block (32, or 16 at G = 16) so a block
 * never exceeds 256 threads. */
typedef struct {
    int32_t lgG;
    unsigned int G, QB, KS, threads, smem_tiles, smem_red, gx;
    int32_t bmode, biasH, dBb, dHb;
    int64_t bias_numel, n_qkv;
} RtPrHstuGeo;

/* Batched multi-table EmbeddingBag fwd/bwd + RowwiseAdagrad descriptors (128 B / 64 B). */
typedef struct {
    uint64_t p0, p_vals, p_offs, p_w, p_out; /* p0: table(fwd)/dout(bwd); p_out: out(fwd)/dtable(bwd) */
    int64_t V, D, L, B;                      /* V: vocab rows, D: dim, L: indices len, B: bags */
    uint64_t flags, rsv[6];                  /* flags: bit0=mean, bit1=has_w, bit2=idx_i64, bit3=off_i64 */
} RtPlanEmbMultiDesc;

typedef struct {
    uint64_t p_w, p_g, p_acc;                /* weight, grad, rowwise sum-of-squares accumulator */
    int64_t V, D;                            /* V: vocab rows, D: embedding dim */
    uint64_t flags, sr_seed, rsv0;           /* flags: bit0=lr_from_state, bit1=w_is_f16_sr */
} RtPlanRwadMultiDesc;

#define RT_PLAN_EMB_F_MEAN      1ULL
#define RT_PLAN_EMB_F_HAS_W     2ULL
#define RT_PLAN_EMB_F_IDX_I64   4ULL
#define RT_PLAN_EMB_F_OFF_I64   8ULL
/* flags bits 4..5 / 6..7 / 8..9: p0 / out / w dtype code (0 f32, 1 f16, 2 bf16); bwd out must be f32. */
#define RT_PLAN_RWAD_F_LR_STATE 1ULL
#define RT_PLAN_RWAD_F_F16_SR   2ULL
#define RT_CUDA_PLAN_EMB_MAX_D  (65535LL * 256LL)
#define RT_PR_INTERACT_SMEM_MAX (48u * 1024u)
#define RT_TOPK_CUDA_MAX_K      1024
#define RT_CUDA_BCOPY_MAX       128
#define RT_CUDA_BCOPY_BIG       ((uint64_t)1 << 20)

_Static_assert(sizeof(RtPoSlotMeta) == 48 && offsetof(RtPoSlotMeta, flags) == 0 &&
               offsetof(RtPoSlotMeta, dtype) == 8 && offsetof(RtPoSlotMeta, numel) == 16 &&
               offsetof(RtPoSlotMeta, addr) == 24 && offsetof(RtPoSlotMeta, nbytes) == 32 &&
               offsetof(RtPoSlotMeta, ptr_id) == 40,
               "RtPoSlotMeta ABI pin");
_Static_assert(sizeof(RtPrHstuGeo) == 64 && offsetof(RtPrHstuGeo, lgG) == 0 && offsetof(RtPrHstuGeo, G) == 4 &&
               offsetof(RtPrHstuGeo, QB) == 8 && offsetof(RtPrHstuGeo, KS) == 12 &&
               offsetof(RtPrHstuGeo, threads) == 16 && offsetof(RtPrHstuGeo, smem_tiles) == 20 &&
               offsetof(RtPrHstuGeo, smem_red) == 24 && offsetof(RtPrHstuGeo, gx) == 28 &&
               offsetof(RtPrHstuGeo, bmode) == 32 && offsetof(RtPrHstuGeo, biasH) == 36 &&
               offsetof(RtPrHstuGeo, dBb) == 40 && offsetof(RtPrHstuGeo, dHb) == 44 &&
               offsetof(RtPrHstuGeo, bias_numel) == 48 && offsetof(RtPrHstuGeo, n_qkv) == 56,
               "RtPrHstuGeo ABI pin");
_Static_assert(sizeof(RtPlanEmbMultiDesc) == 128 && offsetof(RtPlanEmbMultiDesc, p0) == 0 &&
               offsetof(RtPlanEmbMultiDesc, p_vals) == 8 && offsetof(RtPlanEmbMultiDesc, p_offs) == 16 &&
               offsetof(RtPlanEmbMultiDesc, p_w) == 24 && offsetof(RtPlanEmbMultiDesc, p_out) == 32 &&
               offsetof(RtPlanEmbMultiDesc, V) == 40 && offsetof(RtPlanEmbMultiDesc, D) == 48 &&
               offsetof(RtPlanEmbMultiDesc, L) == 56 && offsetof(RtPlanEmbMultiDesc, B) == 64 &&
               offsetof(RtPlanEmbMultiDesc, flags) == 72,
               "RtPlanEmbMultiDesc ABI pin");
_Static_assert(sizeof(RtPlanRwadMultiDesc) == 64 && offsetof(RtPlanRwadMultiDesc, p_w) == 0 &&
               offsetof(RtPlanRwadMultiDesc, p_g) == 8 && offsetof(RtPlanRwadMultiDesc, p_acc) == 16 &&
               offsetof(RtPlanRwadMultiDesc, V) == 24 && offsetof(RtPlanRwadMultiDesc, D) == 32 &&
               offsetof(RtPlanRwadMultiDesc, flags) == 40 && offsetof(RtPlanRwadMultiDesc, sr_seed) == 48 &&
               offsetof(RtPlanRwadMultiDesc, rsv0) == 56,
               "RtPlanRwadMultiDesc ABI pin");
_Static_assert(RT_CUDA_BCOPY_MAX == 128 && RT_CUDA_BCOPY_BIG == 1048576ULL &&
               RT_CUDA_PLAN_EMB_MAX_D == 16776960LL && RT_PR_INTERACT_SMEM_MAX == 49152u &&
               RT_TOPK_CUDA_MAX_K == 1024 &&
               DT_F32 == 0 && DT_F64 == 1 && DT_I32 == 2 && DT_I64 == 4 && DT_F16 == 7 && DT_BF16 == 8 && DT_U8 == 9 &&
               RT_TBE_FP8 == 9 && RT_MAX_SLOT_BYTES == 68719476736ULL &&
               RT_EPI_NONE == 0 && RT_EPI_RELU == 1 && RT_EPI_SILU == 2 && RT_EPI_GELU_TANH == 4 && RT_EPI_RELU_BWD == 6 &&
               RT_LT_NONE == 1 && RT_LT_RELU == 2 && RT_LT_BIAS == 4 && RT_LT_RELU_BIAS == 6 &&
               RT_LT_GELU == 32 && RT_LT_GELU_BIAS == 36 && RT_LT_DRELU_BGRAD == 152 && RT_LT_BGRADB == 256 &&
               RT_LT_SILU == 65537 && RT_LT_SILU_BIAS == 65540,
               "plan_ops enum/constant ABI pin");

extern int64_t w7_po_plan_emb_bag(const uint8_t *sl, int64_t slen, int64_t v, int64_t b, int64_t d, int64_t mode,
                                  int64_t is_bwd, uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_rwad(const uint8_t *sl, int64_t slen, int64_t v, int64_t d, int64_t is_param,
                               uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_j2p(const uint8_t *sl, int64_t slen, int64_t pad_dt, int64_t b, int64_t max_len, int64_t d,
                              uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_p2j(const uint8_t *sl, int64_t slen, int64_t b, int64_t max_len, int64_t d, int64_t l,
                              uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_argsort(const uint8_t *sl, int64_t slen, int64_t outer, int64_t alen, int64_t inner,
                                  uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_tbe_fwd(const uint8_t *sl, int64_t slen, int64_t b, int64_t nt, int64_t d, int64_t mode,
                                  uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_tbe_qfwd(const uint8_t *sl, int64_t slen, int64_t b, int64_t nt, int64_t d, int64_t bits,
                                   int64_t mode, uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_tbe_qpack(const uint8_t *sl, int64_t slen, int64_t rows, int64_t d, int64_t bits,
                                    uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_tbe_bwd(const uint8_t *sl, int64_t slen, const uint8_t *args, int64_t alen,
                                  uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_interact(const uint8_t *sl, int64_t slen, int64_t b, int64_t nt, int64_t d, int64_t is_bwd,
                                   uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_gemm_epi(const uint8_t *sl, int64_t slen, int64_t act, int64_t m, int64_t n, int64_t k,
                                   uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_lt_gemm(const uint8_t *sl, int64_t slen, int64_t ep, int64_t odt, int64_t m, int64_t n,
                                  int64_t k, uint8_t *out, int64_t olen);
extern int64_t w7_po_plan_bmm_ex(const uint8_t *sl, int64_t slen, int64_t odt, int64_t alpha_u32, int64_t b, int64_t m,
                                 int64_t n, int64_t k, uint8_t *out, int64_t olen);
extern int64_t w7_po_hstu_check(const uint8_t *sl, int64_t slen, const uint8_t *args, int64_t alen,
                                uint8_t *geo, int64_t glen);
extern int64_t w7_po_hstu_bwd_plan(const uint8_t *geo, int64_t glen, int64_t max_s, uint8_t *out, int64_t olen);
extern int64_t w7_po_topk_check(const uint8_t *sl, int64_t slen, int64_t is_cuda, int64_t b, int64_t n, int64_t k,
                                uint8_t *out, int64_t olen);
extern int64_t w7_po_topk_row(const uint8_t *x, int64_t xlen, int64_t n, int64_t k,
                              uint8_t *heap, int64_t hlen, uint8_t *vals, int64_t vlen, uint8_t *idx, int64_t ilen);
extern int64_t w7_po_rwad_multi_build_blk(const uint8_t *descs, int64_t dlen, int64_t k,
                                          uint8_t *blk, int64_t blen, uint8_t *out, int64_t olen);
extern int64_t w7_po_bcopy_step(const uint8_t *copies, int64_t clen, int64_t n, int64_t batch_ok,
                                uint8_t *tab, int64_t tlen, uint8_t *st, int64_t slen);

static inline RtPoSlotMeta rt_po_meta(const RtSlot *s) {
    if (!s) return (RtPoSlotMeta){ 0, 0, 0, 0, 0, 0 };
    uint64_t fl = 1u | (s->is_cuda ? 2u : 0u) | (rt_slot_is_readonly(s) ? 4u : 0u) | (s->is_kv_pool ? 8u : 0u);
    uint64_t addr = s->is_cuda ? (uint64_t)s->dev_ptr : (uint64_t)(uintptr_t)s->host_ptr;
    return (RtPoSlotMeta){ fl, (uint64_t)s->dtype, s->numel, addr, (uint64_t)s->nbytes, (uint64_t)(uintptr_t)s };
}

static inline int64_t rt_po_f64b(double v) {
    int64_t b = 0;
    memcpy(&b, &v, 8);
    return b;
}

static inline int64_t rt_po_f32b(float v) {
    uint32_t u = 0;
    memcpy(&u, &v, 4);
    return (int64_t)u;
}

static inline bool rt_cuda_plan_err(char *errcode, char *errbuf, size_t errsz, const char *code, const char *msg) {
    if (errcode) strcpy(errcode, code);
    if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s", msg);
    return false;
}
#define CP_E errcode, errbuf, errsz
#define CP_ERR(c, m) rt_cuda_plan_err(errcode, errbuf, errsz, (c), (m))
#define CP_OOM() rt_cuda_plan_err(errcode, NULL, 0, "ERR_OOM", "")

/* Stream-ordered fill of a device f32 buffer via cuMemsetD32Async (CUDA-Graph-capturable). */
static bool rt_cuda_plan_fill_f32(RtState *st, CUdeviceptr dst, int64_t n, float v,
                                  char *errcode, char *errbuf, size_t errsz) {
    if (n <= 0) return true;
    uint32_t bits = 0;
    memcpy(&bits, &v, 4);
    if (st->cu.cuMemsetD32Async(dst, bits, (size_t)n, st->cu.stream) != CUDA_SUCCESS)
        return CP_ERR("ERR_CUDA", "cuMemsetD32Async(plan fill) failed");
    return true;
}


static bool rt_pr_launch(RtState *st, CUfunction fn, unsigned int gx, unsigned int gy, unsigned int gz,
                         unsigned int bx, unsigned int by, unsigned int smem, void **params,
                         const char *what, char *errcode, char *errbuf, size_t errsz) {
    if (gx == 0 || gy == 0 || gz == 0) return true;
    CUresult r = st->cu.cuLaunchKernel(fn, gx, gy, gz, bx, by, 1u, smem, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        if (errcode) strcpy(errcode, "ERR_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s launch failed: %d", what, r);
        return false;
    }
    st->cuda_launches++;
    return true;
}

static bool rt_po_launch_or_free(RtState *st, int slot, uint64_t *out_h, CUfunction fn,
                                 unsigned int gx, unsigned int gy, unsigned int bx, unsigned int by,
                                 unsigned int smem, void **params, const char *what,
                                 char *errcode, char *errbuf, size_t errsz) {
    if (!rt_pr_launch(st, fn, gx, gy, 1u, bx, by, smem, params, what, CP_E)) {
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return false;
    }
    return true;
}

/* 1 & 2. EmbeddingBag forward / backward on CUDA. */
static bool rt_cuda_op_emb_bag_common(RtState *st, const RtSlot *first, const RtSlot *values,
                                      const RtSlot *offsets, const RtSlot *weights,
                                      int64_t V, int64_t B, int64_t D, int mode, bool is_bwd,
                                      uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[4] = { rt_po_meta(first), rt_po_meta(values), rt_po_meta(offsets), rt_po_meta(weights) };
    uint64_t po[5] = { 0 };
    if (w7_po_plan_emb_bag((const uint8_t *)ms, (int64_t)sizeof(ms), V, B, D, mode, is_bwd ? 1 : 0,
                           (uint8_t *)po, (int64_t)sizeof(po)) != 0)
        return CP_ERR("ERR_INVALID_ARG", is_bwd ? "invalid CUDA embedding_bag_bwd args" : "invalid CUDA embedding_bag args");
    if (!rt_cuda_ensure_plan_ops_mod(st, CP_E)) return false;
    int64_t out_n = (int64_t)po[0], L = (int64_t)po[4];
    int slot = rt_alloc_slot(st, DT_F32, out_n, out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (out_n == 0) return true;
    CUdeviceptr p_out = st->slots[slot].dev_ptr;
    if (is_bwd && !rt_cuda_plan_fill_f32(st, p_out, out_n, 0.0f, CP_E)) {
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return false;
    }
    if (is_bwd && (B == 0 || L == 0)) return true;
    int32_t Bi = (int32_t)B, mi = mode, hw = (int32_t)(po[3] & 1u);
    int32_t ii64 = (int32_t)((po[3] >> 1) & 1u), oi64 = (int32_t)((po[3] >> 2) & 1u);
    CUdeviceptr p0 = first->dev_ptr, p_val = values->dev_ptr, p_off = offsets->dev_ptr;
    CUdeviceptr p_w = weights ? weights->dev_ptr : (CUdeviceptr)0;
    void *params[13] = { &p0, &p_val, &p_off, &p_w, &p_out, &V, &D, &L, &Bi, &mi, &hw, &ii64, &oi64 };
    CUfunction fn = is_bwd ? st->cu.fn_plan_emb_bag_bwd : st->cu.fn_plan_emb_bag;
    return rt_po_launch_or_free(st, slot, out_h, fn, (unsigned int)B, (unsigned int)po[2],
                                (unsigned int)po[1], 1u, 0u, params,
                                is_bwd ? "embedding_bag_bwd" : "embedding_bag", CP_E);
}

static bool rt_cuda_op_embedding_bag(RtState *st, const RtSlot *table, const RtSlot *values,
                                     const RtSlot *offsets, const RtSlot *weights,
                                     int64_t V, int64_t B, int64_t D, int mode,
                                     uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return rt_cuda_op_emb_bag_common(st, table, values, offsets, weights, V, B, D, mode, false, out_h, CP_E);
}

static bool rt_cuda_op_embedding_bag_bwd(RtState *st, const RtSlot *grad_out, const RtSlot *values,
                                         const RtSlot *offsets, const RtSlot *weights,
                                         int64_t V, int64_t B, int64_t D, int mode,
                                         uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return rt_cuda_op_emb_bag_common(st, grad_out, values, offsets, weights, V, B, D, mode, true, out_h, CP_E);
}

/* 3. RowWiseAdagrad state update. */
static bool rt_cuda_op_rowwise_adagrad_state(RtState *st, const RtSlot *weight, const RtSlot *grad,
                                             const RtSlot *sum_sq, int64_t V, int64_t D, double wd,
                                             uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[3] = { rt_po_meta(weight), rt_po_meta(grad), rt_po_meta(sum_sq) };
    uint64_t po[2] = { 0 };
    if (w7_po_plan_rwad((const uint8_t *)ms, (int64_t)sizeof(ms), V, D, 0, (uint8_t *)po, (int64_t)sizeof(po)) != 0)
        return CP_ERR("ERR_INVALID_ARG", "invalid CUDA rowwise_adagrad_state args");
    if (!rt_cuda_ensure_plan_ops_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot(st, DT_F32, (int64_t)po[0], out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (po[0] == 0) return true;
    float wdf = (float)wd;
    CUdeviceptr p_acc = sum_sq->dev_ptr, p_g = grad->dev_ptr, p_na = st->slots[slot].dev_ptr, p_w = weight->dev_ptr;
    void *params[7] = { &p_acc, &p_g, &p_na, &V, &D, &p_w, &wdf };
    return rt_po_launch_or_free(st, slot, out_h, st->cu.fn_plan_rwad_state, (unsigned int)po[1], 1u, 256u, 1u, 0u,
                                params, "rwad_state", CP_E);
}

/* 4. RowWiseAdagrad param update. */
static bool rt_cuda_op_rowwise_adagrad_param(RtState *st, const RtSlot *weight, const RtSlot *grad,
                                             const RtSlot *new_sum_sq, int64_t V, int64_t D,
                                             double lr, double wd, double eps,
                                             uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[3] = { rt_po_meta(weight), rt_po_meta(grad), rt_po_meta(new_sum_sq) };
    uint64_t po[2] = { 0 };
    if (w7_po_plan_rwad((const uint8_t *)ms, (int64_t)sizeof(ms), V, D, 1, (uint8_t *)po, (int64_t)sizeof(po)) != 0)
        return CP_ERR("ERR_INVALID_ARG", "invalid CUDA rowwise_adagrad_param args");
    if (!rt_cuda_ensure_plan_ops_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot(st, DT_F32, (int64_t)po[0], out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (po[0] == 0) return true;
    float lrf = (float)lr, epsf = (float)eps, wdf = (float)wd;
    CUdeviceptr p_w = weight->dev_ptr, p_g = grad->dev_ptr, p_na = new_sum_sq->dev_ptr, p_out = st->slots[slot].dev_ptr;
    void *params[9] = { &p_w, &p_g, &p_na, &p_out, &V, &D, &lrf, &epsf, &wdf };
    return rt_po_launch_or_free(st, slot, out_h, st->cu.fn_plan_rwad_param, (unsigned int)po[1], 1u, 256u, 1u, 0u,
                                params, "rwad_param", CP_E);
}

/* 5. Jagged -> Padded (f32). */
static bool rt_cuda_op_jagged_to_padded(RtState *st, const RtSlot *values, const RtSlot *offsets,
                                        int64_t B, int64_t max_len, int64_t D, const AlienArg *pad_val,
                                        uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[2] = { rt_po_meta(values), rt_po_meta(offsets) };
    uint64_t po[4] = { 0 };
    if (!pad_val || w7_po_plan_j2p((const uint8_t *)ms, (int64_t)sizeof(ms), pad_val->dtype, B, max_len, D,
                                   (uint8_t *)po, (int64_t)sizeof(po)) != 0)
        return CP_ERR("ERR_INVALID_ARG", "invalid CUDA jagged_to_padded args");
    if (!rt_cuda_ensure_plan_ops_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot(st, DT_F32, (int64_t)po[0], out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (po[0] == 0) return true;
    int64_t L = (int64_t)po[1];
    int32_t Bi = (int32_t)B, mli = (int32_t)max_len, oi64 = (int32_t)po[3];
    float pv = pad_val->val.f32;
    CUdeviceptr p_val = values->dev_ptr, p_off = offsets->dev_ptr, p_out = st->slots[slot].dev_ptr;
    void *params[9] = { &p_val, &p_off, &p_out, &D, &L, &Bi, &mli, &oi64, &pv };
    return rt_po_launch_or_free(st, slot, out_h, st->cu.fn_plan_j2p, (unsigned int)po[2], 1u, 256u, 1u, 0u,
                                params, "jagged_to_padded", CP_E);
}

/* 6. Padded -> Jagged (device binary-search via alien_pr_p2j_bsearch, CUDA-Graph-safe). */
static bool rt_cuda_op_p2j_bsearch(RtState *st, const RtSlot *dense, const RtSlot *offsets,
                                   int64_t B, int64_t max_len, int64_t D, int64_t L,
                                   uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[2] = { rt_po_meta(dense), rt_po_meta(offsets) };
    uint64_t po[4] = { 0 };
    if (w7_po_plan_p2j((const uint8_t *)ms, (int64_t)sizeof(ms), B, max_len, D, L,
                       (uint8_t *)po, (int64_t)sizeof(po)) != 0)
        return CP_ERR("ERR_INVALID_ARG", "invalid CUDA padded_to_jagged args");
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot_ex(st, dense->dtype, (int64_t)po[0], false, out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (po[0] == 0) return true;
    int32_t o64 = (int32_t)po[1], e8 = (int32_t)po[2];
    CUdeviceptr pd = dense->dev_ptr, p_off = offsets->dev_ptr, pout = st->slots[slot].dev_ptr;
    void *params[9] = { &pd, &p_off, &pout, &D, &L, &B, &max_len, &o64, &e8 };
    return rt_po_launch_or_free(st, slot, out_h, st->cu.fn_pr_p2j, (unsigned int)po[3], 1u, 256u, 1u, 0u,
                                params, "padded_to_jagged", CP_E);
}

static bool rt_cuda_op_padded_to_jagged(RtState *st, const RtSlot *dense, const RtSlot *offsets,
                                        int64_t B, int64_t max_len, int64_t D, int64_t L,
                                        uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return rt_cuda_op_p2j_bsearch(st, dense, offsets, B, max_len, D, L, out_h, CP_E);
}

/* 7. Bucketize f32 inputs against sorted f32 boundaries -> i64 indices. */
static bool rt_cuda_op_bucketize(RtState *st, const RtSlot *in, const RtSlot *boundaries,
                                 bool right, uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!in || !boundaries || in->dtype != DT_F32 || boundaries->dtype != DT_F32)
        return CP_ERR("ERR_INVALID_ARG", "CUDA bucketize requires f32 input + f32 boundaries");
    if (!rt_cuda_ensure_plan_ops_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot(st, DT_I64, in->numel, out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (in->numel == 0) return true;
    int64_t N = in->numel, M = boundaries->numel;
    int32_t ri = right ? 1 : 0;
    CUdeviceptr p_x = in->dev_ptr, p_b = boundaries->dev_ptr, p_out = st->slots[slot].dev_ptr;
    void *params[6] = { &p_x, &p_b, &p_out, &N, &M, &ri };
    return rt_po_launch_or_free(st, slot, out_h, st->cu.fn_plan_bucketize, (unsigned int)((N + 255) / 256), 1u,
                                256u, 1u, 0u, params, "bucketize", CP_E);
}

/* 8. Argsort i64 along axis_len for outer rows (inner=1; 1 rank thread/element). */
static bool rt_cuda_op_argsort(RtState *st, const RtSlot *in, int64_t outer, int64_t axis_len,
                               int64_t inner, bool descending, uint64_t *out_h,
                               char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[1] = { rt_po_meta(in) };
    uint64_t po[2] = { 0 };
    if (w7_po_plan_argsort((const uint8_t *)ms, (int64_t)sizeof(ms), outer, axis_len, inner,
                           (uint8_t *)po, (int64_t)sizeof(po)) != 0)
        return CP_ERR("ERR_INVALID_ARG", "CUDA argsort requires i64 input and inner=1");
    if (!rt_cuda_ensure_plan_ops_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot(st, DT_I64, (int64_t)po[0], out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (po[0] == 0) return true;
    int32_t desc = descending ? 1 : 0;
    CUdeviceptr p_x = in->dev_ptr, p_out = st->slots[slot].dev_ptr;
    void *params[5] = { &p_x, &p_out, &axis_len, &desc, &outer };
    return rt_po_launch_or_free(st, slot, out_h, st->cu.fn_plan_argsort, (unsigned int)po[1], 1u, 256u, 1u, 0u,
                                params, "argsort", CP_E);
}

/* Stream-ordered DtoD copy for eager paths (with legacy-stream / host-bounce fallbacks). */
static CUresult rt_cuda_plan_copy_d2d(RtState *st, CUdeviceptr dst, CUdeviceptr src, size_t nbytes) {
    if (nbytes == 0) return CUDA_SUCCESS;
    if (st->cu.cuMemcpyDtoDAsync_v2) return st->cu.cuMemcpyDtoDAsync_v2(dst, src, nbytes, st->cu.stream);
    if (st->cu.is_capturing) return CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED;
    CUresult r = rt_cuda_sync(st);
    if (r != CUDA_SUCCESS) return r;
    void *bounce = NULL;
    if (st->cu.cuMemcpyDtoD_v2) {
        r = st->cu.cuMemcpyDtoD_v2(dst, src, nbytes);
    } else {
        bounce = malloc(nbytes);
        if (!bounce) return 2;
        r = st->cu.cuMemcpyDtoH_v2(bounce, src, nbytes);
        if (r == CUDA_SUCCESS) r = st->cu.cuMemcpyHtoD_v2(dst, bounce, nbytes);
    }
    if (r == CUDA_SUCCESS) {
        r = st->cu.cuStreamSynchronize(NULL);
        if (r != CUDA_SUCCESS) st->poisoned = true;
    }
    free(bounce);
    return r;
}

/* 9. UniqueConsecutive i64 (cgraph-unsafe due to DtoH of n_unique). */
static bool rt_cuda_op_unique_consecutive(RtState *st, const RtSlot *in, uint64_t *out_h,
                                          char *errcode, char *errbuf, size_t errsz) {
    if (!in || in->dtype != DT_I64)
        return CP_ERR("ERR_INVALID_ARG", "CUDA unique_consecutive requires i64 input");
    if (st->cu.is_capturing)
        return CP_ERR("ERR_UNSUPPORTED", "unique_consecutive not cgraph-safe");
    if (!rt_cuda_ensure_plan_ops_mod(st, CP_E)) return false;
    int64_t N = in->numel;
    if (N == 0) {
        if (rt_alloc_slot(st, DT_I64, 0, out_h, errbuf, errsz) < 0) return CP_OOM();
        return true;
    }
    CUdeviceptr dev[4] = { 0 };
    size_t alc[4] = { 0 }, szs[4] = { (size_t)N * 8, (size_t)N * 8, (size_t)N * 8, 8 };
    bool alloc_ok = true;
    for (int i = 0; i < 4 && alloc_ok; ++i) alloc_ok = rt_cuda_alloc_dev(st, szs[i], &dev[i], &alc[i]);
    if (!alloc_ok) {
        for (int i = 0; i < 4; ++i) if (dev[i]) rt_cuda_free_dev(st, dev[i], alc[i]);
        return CP_ERR("ERR_OOM", "unique_consecutive scratch OOM");
    }
    CUdeviceptr p_in = in->dev_ptr;
    void *params[6] = { &p_in, &dev[0], &dev[1], &dev[2], &dev[3], &N };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_plan_unique_cons, 1u, 1u, 1u, 1u, 1u, 1u,
                                       0, st->cu.stream, params, NULL);
    int64_t n_unique = 0;
    if (r == CUDA_SUCCESS) r = rt_cuda_sync(st);
    if (r == CUDA_SUCCESS) r = st->cu.cuMemcpyDtoH_v2(&n_unique, dev[3], 8);
    int slot = -1;
    bool ok = (r == CUDA_SUCCESS && n_unique >= 0 && n_unique <= N);
    if (ok) {
        st->cuda_launches++;
        slot = rt_alloc_slot(st, DT_I64, n_unique, out_h, errbuf, errsz);
        if (slot < 0) {
            for (int i = 0; i < 4; ++i) rt_cuda_free_dev(st, dev[i], alc[i]);
            return CP_OOM();
        }
        if (n_unique > 0 && rt_cuda_plan_copy_d2d(st, st->slots[slot].dev_ptr, dev[0], (size_t)n_unique * 8) != CUDA_SUCCESS)
            ok = false;
        if (ok && rt_cuda_sync(st) != CUDA_SUCCESS) ok = false;
    }
    for (int i = 0; i < 4; ++i) rt_cuda_free_dev(st, dev[i], alc[i]);
    if (!ok) {
        if (slot >= 0) { rt_free_slot_idx(st, slot); *out_h = 0; }
        return CP_ERR("ERR_CUDA", "unique_consecutive scan/copy failed");
    }
    return true;
}

/* Plan-owned persistent device scratch (allocated outside capture, freed with the plan). */
typedef struct RtCudaScratch {
    CUdeviceptr ptr;
    size_t bytes;
    bool dirty;
    size_t zoff, zbytes; /* last zeroed gradient window */
} RtCudaScratch;

static void rt_cuda_scratch_release(RtState *st, RtCudaScratch *sc) {
    if (!sc) return;
    if (sc->ptr && st && st->is_cuda && st->cu.loaded &&
        !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.cuMemFree_v2) {
        (void)st->cu.cuMemFree_v2(sc->ptr);
    }
    memset(sc, 0, sizeof(*sc));
}

static bool rt_cuda_scratch_ensure(RtState *st, RtCudaScratch *sc, size_t need, bool *fresh,
                                   char *errcode, char *errbuf, size_t errsz) {
    *fresh = false;
    if (sc->ptr && sc->bytes >= need) return true;
    if (st->cu.is_capturing) {
        rt_cgraph_mark_failed(st);
        return CP_ERR("ERR_CUDA", "plan scratch must be reserved before capture");
    }
    if (sc->ptr) {
        if (rt_cuda_sync(st) != CUDA_SUCCESS) return CP_ERR("ERR_CUDA", "plan scratch sync failed");
        rt_cuda_scratch_release(st, sc);
    }
    CUdeviceptr p = 0;
    if (st->cu.cuMemAlloc_v2(&p, need ? need : 1) != CUDA_SUCCESS || !p)
        return CP_ERR("ERR_OOM", "plan scratch allocation failed");
    sc->ptr = p;
    sc->bytes = need ? need : 1;
    sc->dirty = false;
    sc->zoff = 0;
    sc->zbytes = 0;
    *fresh = true;
    return true;
}

static bool rt_pr_memset32(RtState *st, CUdeviceptr p, uint32_t v, size_t n,
                           char *errcode, char *errbuf, size_t errsz) {
    if (n == 0) return true;
    if (st->cu.cuMemsetD32Async(p, v, n, st->cu.stream) != CUDA_SUCCESS)
        return CP_ERR("ERR_CUDA", "cuMemsetD32Async(plan recsys) failed");
    return true;
}

static bool rt_pr_zero_bytes(RtState *st, CUdeviceptr p, size_t nbytes,
                             char *errcode, char *errbuf, size_t errsz) {
    if (nbytes == 0) return true;
    if ((nbytes & 3u) == 0) return rt_pr_memset32(st, p, 0u, nbytes / 4u, CP_E);
    if (st->cu.cuMemsetD8Async && st->cu.cuMemsetD8Async(p, 0, nbytes, st->cu.stream) == CUDA_SUCCESS) return true;
    return CP_ERR("ERR_CUDA", "cuMemsetD8Async(plan recsys) failed");
}

static bool rt_pr_tbe_csr_err(const char *op, int64_t code, char *errcode, char *errbuf, size_t errsz) {
    char msg[160];
    if (code == -1) {
        snprintf(msg, sizeof(msg), "stale %s CSR handle", op);
        return CP_ERR("ERR_STALE_HANDLE", msg);
    }
    if (code == -2) {
        snprintf(msg, sizeof(msg), "%s index/offset tensors must be CUDA i64 or i32", op);
        return CP_ERR("ERR_INVALID_ARG", msg);
    }
    if (code == -3) {
        snprintf(msg, sizeof(msg), "%s per_sample_weights must be f32 with numel >= indices.numel", op);
        return CP_ERR("ERR_INVALID_ARG", msg);
    }
    snprintf(msg, sizeof(msg), "%s invalid B/T or short table_row_offsets / bag_offsets", op);
    return CP_ERR("ERR_RANGE", msg);
}

/* CR5-W3: fast TBE dispatch (warp-per-bag forward, sort-based deterministic backward). */
#define RT_TBE_FAST_HOST 1
#include "rt_cuda_tbe_fast.h"

/* TBE_FWD on CUDA: out [B, T, D] f32 from f32 / bf16 / f16 weights. */
static bool rt_cuda_op_tbe_fwd(RtState *st, const RtSlot *w, const RtSlot *ro, const RtSlot *idx,
                               const RtSlot *bo, const RtSlot *psw, int64_t B, int64_t T, int64_t D, int mode,
                               uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[5] = { rt_po_meta(w), rt_po_meta(ro), rt_po_meta(idx), rt_po_meta(bo), rt_po_meta(psw) };
    uint64_t po[7] = { 0 };
    int64_t rc = w7_po_plan_tbe_fwd((const uint8_t *)ms, (int64_t)sizeof(ms), B, T, D, mode,
                                    (uint8_t *)po, (int64_t)sizeof(po));
    if (rc < 0) {
        if (rc >= -5 && rc <= -2) return rt_pr_tbe_csr_err("TBE_FWD", rc + 1, CP_E);
        if (rc == -6) return CP_ERR("ERR_RANGE", "CUDA TBE_FWD output shape overflow");
        return CP_ERR("ERR_INVALID_ARG", rc == -7 ? "CUDA TBE_FWD grid too large" : "invalid CUDA TBE_FWD args");
    }
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot_ex(st, DT_F32, (int64_t)po[0], false, out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (po[0] == 0) return true;
    int fr = rt_tbe_fast_fwd(st, w, ro, idx, bo, psw, B, T, D, mode, st->slots[slot].dev_ptr, CP_E);
    if (fr != 0) {
        if (fr > 0) return true;
        rt_free_slot_idx(st, slot); *out_h = 0;
        return false;
    }
    int64_t L = idx->numel, R = (int64_t)po[5];
    int32_t mi = mode, wdt = (int32_t)po[6], i64 = idx->dtype == DT_I64, ro64 = ro->dtype == DT_I64, bo64 = bo->dtype == DT_I64;
    CUdeviceptr pw = w->dev_ptr, pro = ro->dev_ptr, pidx = idx->dev_ptr, pbo = bo->dev_ptr;
    CUdeviceptr ppsw = psw ? psw->dev_ptr : (CUdeviceptr)0, pout = st->slots[slot].dev_ptr;
    void *params[16] = { &pw, &pro, &pidx, &pbo, &ppsw, &pout, &B, &T, &D, &L, &R, &mi, &wdt, &i64, &ro64, &bo64 };
    if (!rt_pr_launch(st, st->cu.fn_pr_tbe_fwd, (unsigned int)po[3], (unsigned int)po[4], 1u,
                      (unsigned int)po[1], (unsigned int)po[2], 0u, params, "TBE_FWD", CP_E)) {
        rt_free_slot_idx(st, slot); *out_h = 0;
        return false;
    }
    return true;
}

/* TBE_QUANT_FWD on CUDA: fused INT8 / INT4 / FP8 row-wise dequant + bag pooling. */
static bool rt_cuda_op_tbe_quant_fwd(RtState *st, const RtSlot *q, const RtSlot *qp, const RtSlot *ro,
                                     const RtSlot *idx, const RtSlot *bo, const RtSlot *psw,
                                     int64_t B, int64_t T, int64_t D, int bits, int mode,
                                     uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[6] = { rt_po_meta(q), rt_po_meta(qp), rt_po_meta(ro), rt_po_meta(idx), rt_po_meta(bo), rt_po_meta(psw) };
    uint64_t po[7] = { 0 };
    int64_t rc = w7_po_plan_tbe_qfwd((const uint8_t *)ms, (int64_t)sizeof(ms), B, T, D, bits, mode,
                                     (uint8_t *)po, (int64_t)sizeof(po));
    if (rc < 0) {
        if (rc == -8) return CP_ERR("ERR_RANGE", "FP8 TBE expects W[R,D] and scale[R]");
        if (rc >= -5 && rc <= -2) return rt_pr_tbe_csr_err("TBE_QUANT_FWD", rc + 1, CP_E);
        if (rc == -6) return CP_ERR("ERR_RANGE", "CUDA TBE_QUANT_FWD output shape overflow");
        return CP_ERR("ERR_INVALID_ARG", rc == -7 ? "CUDA TBE_QUANT_FWD grid too large" : "invalid CUDA TBE_QUANT_FWD args");
    }
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot_ex(st, DT_F32, (int64_t)po[0], false, out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (po[0] == 0) return true;
    int64_t qstride = (int64_t)po[5], R = (int64_t)po[6], L = idx->numel;
    int32_t bi = bits, mi = mode, i64 = idx->dtype == DT_I64, ro64 = ro->dtype == DT_I64, bo64 = bo->dtype == DT_I64;
    CUdeviceptr pq = q->dev_ptr, pqp = qp->dev_ptr, pro = ro->dev_ptr, pidx = idx->dev_ptr, pbo = bo->dev_ptr;
    CUdeviceptr ppsw = psw ? psw->dev_ptr : (CUdeviceptr)0, pout = st->slots[slot].dev_ptr;
    void *params[18] = { &pq, &pqp, &pro, &pidx, &pbo, &ppsw, &pout, &B, &T, &D, &L, &R, &qstride,
                         &bi, &mi, &i64, &ro64, &bo64 };
    if (!rt_pr_launch(st, st->cu.fn_pr_tbe_qfwd, (unsigned int)po[3], (unsigned int)po[4], 1u,
                      (unsigned int)po[1], (unsigned int)po[2], 0u, params, "TBE_QUANT_FWD", CP_E)) {
        rt_free_slot_idx(st, slot); *out_h = 0;
        return false;
    }
    return true;
}

/* TBE_QUANT_PACK on CUDA: host pack (bit-identical to CPU) + upload. Never captured. */
static bool rt_cuda_op_tbe_quant_pack(RtState *st, const RtSlot *w, int64_t rows, int64_t D, int bits,
                                      uint64_t *out_q_h, uint64_t *out_p_h,
                                      char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[1] = { rt_po_meta(w) };
    uint64_t po[4] = { 0 };
    int64_t rc = w7_po_plan_tbe_qpack((const uint8_t *)ms, (int64_t)sizeof(ms), rows, D, bits,
                                      (uint8_t *)po, (int64_t)sizeof(po));
    if (rc == -1) return CP_ERR("ERR_INVALID_ARG", "invalid CUDA TBE_QUANT_PACK args");
    if (st->cu.is_capturing) return CP_ERR("ERR_UNSUPPORTED", "TBE_QUANT_PACK cannot run during capture");
    if (rc == -2) return CP_ERR("ERR_RANGE", "TBE_QUANT_PACK shape overflow or weights too small");
    int64_t w_n = (int64_t)po[1], q_n = (int64_t)po[2], p_n = (int64_t)po[3];
    float *hw = (float *)malloc((size_t)(w_n > 0 ? w_n : 1) * sizeof(float));
    uint8_t *hq = (uint8_t *)malloc((size_t)(q_n > 0 ? q_n : 1));
    float *hp = (float *)malloc((size_t)(p_n > 0 ? p_n : 1) * sizeof(float));
    if (!hw || !hq || !hp) {
        free(hw); free(hq); free(hp);
        return CP_ERR("ERR_OOM", "TBE_QUANT_PACK host staging OOM");
    }
    bool ok = rt_cuda_sync(st) == CUDA_SUCCESS &&
              (w_n == 0 || st->cu.cuMemcpyDtoH_v2(hw, w->dev_ptr, (size_t)w_n * sizeof(float)) == CUDA_SUCCESS);
    if (!ok) {
        free(hw); free(hq); free(hp);
        return CP_ERR("ERR_CUDA", "TBE_QUANT_PACK weights download failed");
    }
    for (int64_t i = 0; bits != RT_TBE_FP8 && i < w_n; ++i) {
        if (!isfinite(hw[i])) {
            free(hw); free(hq); free(hp);
            return CP_ERR("ERR_INVALID_ARG", "TBE_QUANT_PACK non-finite weight");
        }
    }
    rt_tbe_quant_pack_rows(hw, rows, D, bits, hq, hp);
    free(hw);
    int qs = rt_alloc_slot_ex(st, DT_U8, q_n, false, out_q_h, errbuf, errsz);
    int ps = qs >= 0 ? rt_alloc_slot_ex(st, DT_F32, p_n, false, out_p_h, errbuf, errsz) : -1;
    if (qs < 0 || ps < 0) {
        if (qs >= 0) { rt_free_slot_idx(st, qs); *out_q_h = 0; }
        free(hq); free(hp);
        return CP_OOM();
    }
    ok = (q_n == 0 || st->cu.cuMemcpyHtoD_v2(st->slots[qs].dev_ptr, hq, (size_t)q_n) == CUDA_SUCCESS) &&
         (p_n == 0 || st->cu.cuMemcpyHtoD_v2(st->slots[ps].dev_ptr, hp, (size_t)p_n * sizeof(float)) == CUDA_SUCCESS);
    free(hq); free(hp);
    if (!ok) {
        rt_free_slot_idx(st, qs); rt_free_slot_idx(st, ps); *out_q_h = 0; *out_p_h = 0;
        return CP_ERR("ERR_CUDA", "TBE_QUANT_PACK upload failed");
    }
    return true;
}

/* Sparse TBE backward + RowWiseAdagrad on CUDA (in-place weights/acc; persistent scratch in plan mode). */
static bool rt_cuda_op_tbe_bwd_adagrad(RtState *st, RtSlot *w, RtSlot *acc, const RtSlot *dout,
                                       const RtSlot *ro, const RtSlot *idx, const RtSlot *bo, const RtSlot *psw,
                                       int64_t B, int64_t T, int64_t D, double lr, double eps, double wd,
                                       int mode, int sr_mode, RtCudaScratch *ps, uint64_t *cnt_h, bool *mutated,
                                       char *errcode, char *errbuf, size_t errsz) {
    float lrf = (float)lr, epsf = (float)eps, wdf = (float)wd, inv_d = D > 0 ? (1.0f / (float)D) : 0.0f;
    RtPoSlotMeta ms[7] = { rt_po_meta(w), rt_po_meta(acc), rt_po_meta(dout),
                           rt_po_meta(ro), rt_po_meta(idx), rt_po_meta(bo), rt_po_meta(psw) };
    int64_t args[10] = { B, T, D, mode, sr_mode, rt_po_f64b(lr), rt_po_f64b(eps), rt_po_f64b(wd),
                         (int64_t)((uint64_t)(uint32_t)rt_po_f32b(lrf) | ((uint64_t)(uint32_t)rt_po_f32b(epsf) << 32)),
                         rt_po_f32b(wdf) };
    uint64_t po[14] = { 0 };
    int64_t rc = w7_po_plan_tbe_bwd((const uint8_t *)ms, (int64_t)sizeof(ms),
                                    (const uint8_t *)args, (int64_t)sizeof(args),
                                    (uint8_t *)po, (int64_t)sizeof(po));
    if (rc < 0 && !(rc <= -10 && rc >= -12)) {
        if (rc == -2) return CP_ERR("ERR_UNSUPPORTED", "CUDA TBE_BWD_ADAGRAD supports round-to-nearest (sr_mode 0) only");
        if (rc == -3) return CP_ERR("ERR_INVALID_ARG", "invalid narrowed TBE_BWD_ADAGRAD args");
        if (rc == -4) return CP_ERR("ERR_INVALID_ARG", "TBE_BWD_ADAGRAD in_place handles must not alias");
        if (rc >= -8 && rc <= -5) return rt_pr_tbe_csr_err("TBE_BWD_ADAGRAD", rc + 4, CP_E);
        if (rc == -9) return CP_ERR("ERR_RANGE", "TBE_BWD_ADAGRAD dout shape mismatch");
        if (rc == -13) return CP_ERR("ERR_INVALID_ARG", "TBE_BWD_ADAGRAD psw must not alias updated state");
        return CP_ERR("ERR_INVALID_ARG", "invalid CUDA TBE_BWD_ADAGRAD args");
    }
    int64_t R = (int64_t)po[4];
    RtTbeFastBwdArgs fa = { w, acc, dout, ro, idx, bo, psw, B, T, D, R, lrf, epsf, wdf, inv_d, mode };
    int fr = rt_tbe_fast_bwd(st, &fa, ps, cnt_h, mutated, CP_E);
    if (fr != 0) return fr > 0;
    if (rc == -10) return CP_ERR("ERR_INVALID_ARG", "CUDA TBE_BWD_ADAGRAD grid too large");
    if (rc == -11) return CP_ERR("ERR_RANGE", "TBE hash capacity overflow");
    if (rc == -12) return CP_ERR("ERR_RANGE", "TBE scratch size overflow");
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int64_t rows_cap = (int64_t)po[5], cap = (int64_t)po[6], tb = (int64_t)po[13];
    size_t a_vals = (size_t)po[7], a_rows = (size_t)po[8], a_grads = (size_t)po[9];
    size_t a_cnt = (size_t)po[10], total = (size_t)po[11], gbytes = (size_t)po[12];
    int cnt_slot = -1, tmp_slot = -1;
    uint64_t tmp_h = 0;
    CUdeviceptr base = 0, p_cnt = 0;
    bool need_zero = false;
    if (ps) {
        bool fresh = false;
        if (!rt_cuda_scratch_ensure(st, ps, total, &fresh, CP_E)) return false;
        base = ps->ptr;
        need_zero = fresh || ps->dirty || ps->zoff != a_grads || ps->zbytes != gbytes;
    } else {
        tmp_slot = rt_alloc_slot_ex(st, DT_U8, (int64_t)total, false, &tmp_h, errbuf, errsz);
        if (tmp_slot < 0) return CP_OOM();
        base = st->slots[tmp_slot].dev_ptr;
        need_zero = true;
    }
    if (cnt_h) {
        cnt_slot = rt_alloc_slot_ex(st, DT_I64, 1, false, cnt_h, errbuf, errsz);
        if (cnt_slot < 0) {
            if (tmp_slot >= 0) rt_free_slot_idx(st, tmp_slot);
            return CP_OOM();
        }
        p_cnt = st->slots[cnt_slot].dev_ptr;
    } else {
        p_cnt = base + a_cnt;
    }
    CUdeviceptr p_keys = base, p_vals = base + a_vals, p_rows = base + a_rows;
    CUdeviceptr p_grads = base + a_grads, p_claim = base + a_cnt + 8u;
    bool ok = rt_pr_memset32(st, base + a_cnt, 0u, 4u, CP_E) &&
              (p_cnt == base + a_cnt || rt_pr_memset32(st, p_cnt, 0u, 2u, CP_E));
    if (ok && need_zero) ok = rt_pr_memset32(st, p_grads, 0u, gbytes / 4u, CP_E);
    /* Only an executed clear proves the window zero; inside a capture mark dirty if moved/zeroed. */
    if (ok && ps) {
        if (!st->cu.is_capturing) {
            if (need_zero) ps->dirty = false;
            ps->zoff = a_grads;
            ps->zbytes = gbytes;
        } else if (need_zero || ps->zoff != a_grads || ps->zbytes != gbytes) {
            ps->dirty = true;
        }
    }
    /* The plan's pre-capture warm-up only reserves buffers: the first graph launch applies the update. */
    if (ok && !st->plan_warmup_dry && tb > 0 && rows_cap > 0) {
        int64_t mask = cap - 1, L = idx->numel;
        int32_t mi = mode, i64 = idx->dtype == DT_I64, ro64 = ro->dtype == DT_I64, bo64 = bo->dtype == DT_I64;
        int32_t wdt = w->dtype == DT_F32 ? 0 : (w->dtype == DT_BF16 ? 1 : 2);
        CUdeviceptr pw = w->dev_ptr, pacc = acc->dev_ptr, pdout = dout->dev_ptr, pro = ro->dev_ptr;
        CUdeviceptr pidx = idx->dev_ptr, pbo = bo->dev_ptr, ppsw = psw ? psw->dev_ptr : (CUdeviceptr)0;
        void *p_ins[12] = { &pro, &pidx, &pbo, &p_keys, &B, &T, &L, &R, &mask, &i64, &ro64, &bo64 };
        void *p_asg[7] = { &p_keys, &p_vals, &p_rows, &p_cnt, &cap, &rows_cap, &p_claim };
        void *p_acc[18] = { &pro, &pidx, &pbo, &ppsw, &pdout, &p_keys, &p_vals, &p_grads,
                            &B, &T, &D, &L, &R, &mask, &mi, &i64, &ro64, &bo64 };
        void *p_upd[13] = { &pw, &pacc, &p_rows, &p_grads, &p_cnt, &D, &rows_cap, &R, &lrf, &epsf, &wdf, &inv_d, &wdt };
        ok = rt_pr_memset32(st, p_keys, 0xFFFFFFFFu, (size_t)cap * 2u, CP_E) &&
             rt_pr_launch(st, st->cu.fn_pr_tbe_insert, rt_cuda_grid_1d((uint64_t)tb, 128u), 1u, 1u, 128u, 1u, 0u,
                          p_ins, "TBE_BWD insert", CP_E) &&
             rt_pr_launch(st, st->cu.fn_pr_tbe_assign, rt_cuda_grid_1d((uint64_t)cap, 256u), 1u, 1u, 256u, 1u, 0u,
                          p_asg, "TBE_BWD assign", CP_E) &&
             rt_pr_launch(st, st->cu.fn_pr_tbe_accum, (unsigned int)po[2], (unsigned int)po[3], 1u,
                          (unsigned int)po[0], (unsigned int)po[1], 0u, p_acc, "TBE_BWD accum", CP_E) &&
             rt_pr_launch(st, st->cu.fn_pr_tbe_adagrad, (unsigned int)((rows_cap + 3) / 4), 1u, 1u, 128u, 1u, 0u,
                          p_upd, "TBE_BWD adagrad", CP_E);
        if (ok && mutated) *mutated = true;
        if (!ok && ps) ps->dirty = true;
    }
    if (tmp_slot >= 0) {
        if (!st->cu.is_capturing) (void)rt_cuda_sync(st);
        rt_free_slot_idx(st, tmp_slot);
    }
    if (!ok) {
        if (cnt_slot >= 0) { rt_free_slot_idx(st, cnt_slot); *cnt_h = 0; }
        return false;
    }
    return true;
}

/* Direct TBE_BWD_ADAGRAD[_SR] verbs on CUDA (in_place or fresh device copies). */
static bool rt_cuda_tbe_bwd_direct(RtState *st, RtSlot *w, RtSlot *acc, const RtSlot *dout,
                                   const RtSlot *ro, const RtSlot *idx, const RtSlot *bo, const RtSlot *psw,
                                   int64_t B, int64_t T, int64_t D, double lr, double eps, double wd,
                                   int mode, bool in_place, int sr_mode,
                                   uint64_t *out_w_h, uint64_t *out_acc_h,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (!w || !acc || !dout || !w->is_cuda || !acc->is_cuda || acc->dtype != DT_F32 ||
        (w->dtype != DT_F32 && w->dtype != DT_BF16 && w->dtype != DT_F16))
        return CP_ERR("ERR_INVALID_ARG", "invalid CUDA TBE_BWD_ADAGRAD args");
    if (in_place)
        return rt_cuda_op_tbe_bwd_adagrad(st, w, acc, dout, ro, idx, bo, psw, B, T, D, lr, eps, wd,
                                          mode, sr_mode, NULL, NULL, NULL, CP_E);
    uint64_t wh = 0, ah = 0;
    int ws = rt_alloc_slot_ex(st, w->dtype, w->numel, false, &wh, errbuf, errsz);
    int as = ws >= 0 ? rt_alloc_slot_ex(st, DT_F32, acc->numel, false, &ah, errbuf, errsz) : -1;
    if (ws < 0 || as < 0) {
        if (ws >= 0) rt_free_slot_idx(st, ws);
        return CP_OOM();
    }
    RtSlot *cw = &st->slots[ws], *ca = &st->slots[as];
    bool ok = rt_cuda_plan_copy_d2d(st, cw->dev_ptr, w->dev_ptr, w->nbytes) == CUDA_SUCCESS &&
              rt_cuda_plan_copy_d2d(st, ca->dev_ptr, acc->dev_ptr, acc->nbytes) == CUDA_SUCCESS;
    if (!ok) {
        if (!st->cu.is_capturing) (void)rt_cuda_sync(st);
        rt_free_slot_idx(st, ws); rt_free_slot_idx(st, as);
        return CP_ERR("ERR_CUDA", "TBE_BWD_ADAGRAD state copy failed");
    }
    if (!rt_cuda_op_tbe_bwd_adagrad(st, cw, ca, dout, ro, idx, bo, psw, B, T, D, lr, eps, wd,
                                    mode, sr_mode, NULL, NULL, NULL, CP_E)) {
        if (!st->cu.is_capturing) (void)rt_cuda_sync(st);
        rt_free_slot_idx(st, ws); rt_free_slot_idx(st, as);
        return false;
    }
    *out_w_h = wh; *out_acc_h = ah;
    return true;
}

/* INTERACT_DOT_FWD / BWD on CUDA. */
static bool rt_cuda_op_interact_common(RtState *st, const RtSlot *dout, const RtSlot *dense, const RtSlot *sparse,
                                       int64_t B, int64_t T, int64_t D, bool is_bwd,
                                       uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[3] = { rt_po_meta(dense), rt_po_meta(sparse), rt_po_meta(dout) };
    uint64_t po[8] = { 0 };
    int64_t rc = w7_po_plan_interact((const uint8_t *)ms, (int64_t)sizeof(ms), B, T, D, is_bwd ? 1 : 0,
                                     (uint8_t *)po, (int64_t)sizeof(po));
    const char *what = is_bwd ? "INTERACT_DOT_BWD" : "INTERACT_DOT_FWD";
    if (rc < 0) {
        if (rc == -1) return CP_ERR("ERR_STALE_HANDLE", is_bwd ? "stale INTERACT_DOT_BWD handle" : "stale INTERACT_DOT_FWD handle");
        if (rc == -2) return CP_ERR("ERR_INVALID_ARG", is_bwd ? "INTERACT_DOT_BWD requires f32 CUDA inputs" : "INTERACT_DOT_FWD requires f32 CUDA inputs");
        if (rc == -3) return CP_ERR("ERR_INVALID_ARG", is_bwd ? "INTERACT_DOT_BWD invalid or overflowing dims" : "INTERACT_DOT_FWD invalid or overflowing dims");
        return CP_ERR("ERR_RANGE", is_bwd ? "INTERACT_DOT_BWD input tensor too small" : "INTERACT_DOT_FWD input tensor too small");
    }
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot_ex(st, DT_F32, (int64_t)po[4], false, out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    if (po[4] == 0) return true;
    CUdeviceptr pdo = dout ? dout->dev_ptr : 0, pd = dense->dev_ptr, ps_ = sparse->dev_ptr, pout = st->slots[slot].dev_ptr;
    void *pfwd[6] = { &pd, &ps_, &pout, &B, &T, &D };
    void *pbwd[7] = { &pdo, &pd, &ps_, &pout, &B, &T, &D };
    bool sm = po[6] != 0;
    CUfunction fn = is_bwd ? (sm ? st->cu.fn_pr_interact_bwd_smem : st->cu.fn_pr_interact_bwd)
                           : (sm ? st->cu.fn_pr_interact_fwd_smem : st->cu.fn_pr_interact_fwd);
    if (!rt_pr_launch(st, fn, (unsigned int)po[7], 1u, 1u, 256u, 1u, (unsigned int)po[5],
                      is_bwd ? pbwd : pfwd, what, CP_E)) {
        rt_free_slot_idx(st, slot); *out_h = 0;
        return false;
    }
    return true;
}

static bool rt_cuda_op_interact_fwd(RtState *st, const RtSlot *dense, const RtSlot *sparse,
                                    int64_t B, int64_t T, int64_t D,
                                    uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return rt_cuda_op_interact_common(st, NULL, dense, sparse, B, T, D, false, out_h, CP_E);
}

static bool rt_cuda_op_interact_bwd(RtState *st, const RtSlot *dout, const RtSlot *dense, const RtSlot *sparse,
                                    int64_t B, int64_t T, int64_t D,
                                    uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return rt_cuda_op_interact_common(st, dout, dense, sparse, B, T, D, true, out_h, CP_E);
}

/* GEMM_EPI cuBLASLt fused bias/relu+bias fast path (1=ran, 0=fallback, -1=error). */
static int rt_pr_lt_gemm_epi(RtState *st, RtGemmEpiAct act, const RtSlot *a, const RtSlot *b,
                             const RtSlot *bias, const RtSlot *res, RtSlot *out,
                             int64_t M, int64_t N, int64_t K, bool ta, bool tb,
                             char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.is_mock || !bias || res || (act != RT_EPI_NONE && act != RT_EPI_RELU) ||
        M <= 0 || N <= 0 || K <= 0 || M > INT_MAX || N > INT_MAX || K > INT_MAX ||
        out == a || out == b || out == bias || getenv("ALIEN_ML_GEMM_EPI_NO_LT"))
        return 0;
    RtLtKey key;
    memset(&key, 0, sizeof(key));
    key.m = (int)M; key.n = (int)N; key.k = (int)K; key.ta = ta ? 1 : 0; key.tb = tb ? 1 : 0;
    key.dtype = DT_F32; key.ep = act == RT_EPI_RELU ? RT_LT_RELU_BIAS : RT_LT_BIAS;
    if (!rt_lt_slot_fits(a, DT_F32, M * K) || !rt_lt_slot_fits(b, DT_F32, K * N) ||
        !rt_lt_slot_fits(out, DT_F32, M * N) || !rt_lt_slot_fits(bias, DT_F32, N))
        return 0;
    if (!st->cublaslt) {
        char eb[256];
        if (st->cu.is_capturing || !rt_cublaslt_init(st, eb, sizeof(eb))) return 0;
    }
    struct RtCublasLt *lt = st->cublaslt;
    if (lt && lt->reap_pending) rt_cublaslt_reap_retired(st);
    key = rt_lt_packed_defaults(key);
    RtSymMode sm = rt_sym_gemm_mode(); bool ns = rt_sym_gemm_no_stall_cache(st);
    if (__builtin_expect(sm != RT_SYM_MODE_OFF || ns, 0)) {
        int sym = rt_lt_sym_route(st, sm, ns, key, false, (RtSlot *)a, (RtSlot *)b, out, (RtSlot *)bias, NULL, CP_E);
        if (sym != 0) return sym;
    }
    char bufs_eb[256] = { 0 };
    RtLtStreamBufs *bufs = rt_lt_stream_bufs(st, bufs_eb, sizeof(bufs_eb));
    if (!bufs) return 0;
    RtLtEntry *hit = NULL, *oldest = &lt->entries[0];
    for (int i = 0; i < RT_LT_CACHE_SIZE; ++i) {
        RtLtEntry *e = &lt->entries[i];
        if (e->used && rt_lt_key_equal(e->key, key)) { hit = e; break; }
        if (e->used < oldest->used) oldest = e;
    }
    if (!hit) {
        if (st->cu.is_capturing) return 0;
        char ec[64] = { 0 }, eb[256] = { 0 };
        uint64_t t0 = rt_sym_now_ns();
        lt->sym.lt_cache_misses++;
        const RtSlot *heur_only = rt_lt_should_tune_now(st, false) ? NULL : out;
        bool prepared = rt_lt_entry_prepare_ex(st, bufs, oldest, key, a, b, heur_only, (RtSlot *)bias, NULL, 0,
                                               ec, eb, sizeof(eb));
        rt_sym_gemm_note_stall(&lt->sym, t0);
        if (!prepared) {
            if (st->poisoned) {
                if (errcode) strcpy(errcode, "ERR_SESSION_POISONED");
                if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s", eb);
                return -1;
            }
            return 0;
        }
        hit = oldest;
        if (!hit->tune_done) hit->hot_calls = 1;
    } else if (!rt_lt_maybe_tune_hot(st, bufs, hit, false, a, b, NULL, (RtSlot *)bias, NULL, CP_E)) {
        return -1;
    }
    hit->used = ++lt->clock;
    cublasStatus_t status = rt_lt_bind_aux(lt, hit->op, (RtSlot *)bias, NULL);
    if (status == CUBLAS_STATUS_SUCCESS)
        status = rt_lt_matmul(st, bufs, hit, (const void *)(uintptr_t)b->dev_ptr, a, (void *)(uintptr_t)out->dev_ptr,
                              &hit->algo, hit->workspace_size);
    if (status != CUBLAS_STATUS_SUCCESS) {
        if (errcode) strcpy(errcode, "ERR_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "GEMM_EPI cublasLtMatmul failed: status=%d", status);
        return -1;
    }
    st->cublas_calls++;
    return 1;
}

/* GEMM_EPI on CUDA: cuBLASLt fused bias/relu+bias, else cuBLAS GEMM + PTX epilogue. */
static bool rt_cuda_op_gemm_epi(RtState *st, const char *act_str, const RtSlot *a, const RtSlot *b,
                                const RtSlot *bias, const RtSlot *res, int64_t M, int64_t N, int64_t K,
                                bool trans_a, bool trans_b,
                                uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtGemmEpiAct act = RT_EPI_NONE;
    if (!rt_parse_gemm_epi_act(act_str, &act)) return CP_ERR("BAD_OP", "unknown GEMM_EPI activation");
    RtPoSlotMeta ms[4] = { rt_po_meta(a), rt_po_meta(b), rt_po_meta(bias), rt_po_meta(res) };
    uint64_t po[2] = { 0 };
    int64_t rc = w7_po_plan_gemm_epi((const uint8_t *)ms, (int64_t)sizeof(ms), (int64_t)act, M, N, K,
                                     (uint8_t *)po, (int64_t)sizeof(po));
    if (rc == -1) return CP_ERR("BAD_DTYPE", "GEMM_EPI requires f32 tensors");
    if (rc == -2) return CP_ERR("ERR_INVALID_ARG", "GEMM_EPI relu_bwd requires res and no bias");
    if (rc == -3) return CP_ERR("SHAPE_MISMATCH", "GEMM_EPI shape mismatch");
    if (!st->cublas.loaded) return CP_ERR("ERR_CUDA", "GEMM_EPI on CUDA requires cuBLAS");
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot_ex(st, DT_F32, (int64_t)po[0], false, out_h, errbuf, errsz);
    if (slot < 0) return rt_cuda_plan_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    if (po[0] == 0) return true;
    RtSlot *out = &st->slots[slot];
    bool k1 = (K == 1);
    int lt_rc = k1 ? 0 : rt_pr_lt_gemm_epi(st, act, a, b, bias, res, out, M, N, K, trans_a, trans_b, CP_E);
    if (lt_rc < 0) {
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return false;
    }
    if (lt_rc > 0) return true;
    if (!k1 && !rt_cublas_gemm(st, (RtSlot *)a, (RtSlot *)b, out, M, N, K, trans_a, trans_b, errbuf, errsz)) {
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        if (errcode) strcpy(errcode, "ERR_CUDA");
        return false;
    }
    if (!k1 && act == RT_EPI_NONE && !bias && !res) return true;
    int32_t ai = (int32_t)act;
    CUdeviceptr pc = out->dev_ptr, pb = bias ? bias->dev_ptr : (CUdeviceptr)0, pr = res ? res->dev_ptr : (CUdeviceptr)0;
    CUdeviceptr pa = k1 ? a->dev_ptr : (CUdeviceptr)0, pbb = k1 ? b->dev_ptr : (CUdeviceptr)0;
    void *params[8] = { &pc, &pb, &pr, &M, &N, &ai, &pa, &pbb };
    if (!rt_pr_launch(st, st->cu.fn_pr_gemm_epi, (unsigned int)po[1], 1u, 1u, 256u, 1u, 0u,
                      params, "GEMM_EPI epilogue", CP_E)) {
        rt_free_slot_idx(st, slot); *out_h = 0;
        return false;
    }
    return true;
}

static inline RtGemmEpiAct rt_pr_lt_epi_act(RtLtEpilogue ep) {
    if (ep == RT_LT_RELU || ep == RT_LT_RELU_BIAS) return RT_EPI_RELU;
    if (ep == RT_LT_GELU || ep == RT_LT_GELU_BIAS) return RT_EPI_GELU_TANH;
    if (ep == RT_LT_SILU || ep == RT_LT_SILU_BIAS) return RT_EPI_SILU;
    return RT_EPI_NONE;
}

/* Device temporaries for POP_LT_GEMM / BMM_EX (plan-owned scratch or pooled slots). */
typedef struct {
    RtState *st;        /* owning runtime session */
    RtCudaScratch *sc;  /* optional plan-owned scratch buffer */
    bool pooled;        /* true => allocate temporary RtSlots instead of slicing sc */
    size_t off;         /* current 256B-aligned bump offset inside sc */
    int n;              /* number of live temporaries in hs[]/views[] */
    uint64_t hs[4];     /* pooled temporary handles (0 for scratch views) */
    RtSlot views[4];    /* synthetic slot views backed by sc */
} RtPrLtTmp;

static size_t rt_pr_lt_tmp_bytes(RtDtype dt, int64_t n) {
    return ((size_t)n * rt_dtype_size(dt) + 255u) & ~(size_t)255u;
}

static bool rt_pr_lt_tmp_begin(RtPrLtTmp *t, RtState *st, RtCudaScratch *sc, size_t need,
                               char *errcode, char *errbuf, size_t errsz) {
    memset(t, 0, sizeof(*t));
    t->st = st;
    t->sc = sc;
    t->pooled = !sc || (st->cu.is_capturing && !st->plan_own_capture);
    if (t->pooled || need == 0) return true;
    bool fresh = false;
    return rt_cuda_scratch_ensure(st, sc, need, &fresh, CP_E);
}

static RtSlot *rt_pr_tmp_get_ctx(RtPrLtTmp *t, RtDtype dt, int64_t n, const char *what,
                                 char *errcode, char *errbuf, size_t errsz) {
    if (t->n >= 4) {
        if (errcode) strcpy(errcode, "ERR_INVALID_ARG");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s temporary overflow", what);
        return NULL;
    }
    if (t->pooled) {
        int s = rt_alloc_slot(t->st, dt, n, &t->hs[t->n], errbuf, errsz);
        if (s < 0) {
            rt_cuda_plan_err(errcode, NULL, 0, t->st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", "");
            return NULL;
        }
        t->n++;
        return &t->st->slots[s];
    }
    size_t bytes = rt_pr_lt_tmp_bytes(dt, n);
    if (!t->sc->ptr || bytes > t->sc->bytes || t->off > t->sc->bytes - bytes) {
        if (t->st->cu.is_capturing) rt_cgraph_mark_failed(t->st);
        if (errcode) strcpy(errcode, "ERR_CAPTURE");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s scratch is cold; run the plan eagerly first", what);
        return NULL;
    }
    RtSlot *v = &t->views[t->n++];
    memset(v, 0, sizeof(*v));
    v->in_use = true;
    v->dtype = dt;
    v->numel = n;
    v->nbytes = (size_t)n * rt_dtype_size(dt);
    v->alloc_bytes = bytes;
    v->is_cuda = true;
    v->dev_ptr = t->sc->ptr + t->off;
    t->off += bytes;
    return v;
}

static void rt_pr_lt_tmp_end(RtPrLtTmp *t) {
    for (int i = 0; i < t->n; ++i)
        if (t->hs[i]) rt_free_slot_idx(t->st, rt_handle_slot(t->hs[i]));
}

static bool rt_pr_cast_into_ctx(RtState *st, const RtSlot *src, RtSlot *dst, const char *what,
                                char *errcode, char *errbuf, size_t errsz) {
    if (src->numel < dst->numel) {
        if (errcode) strcpy(errcode, "SHAPE_MISMATCH");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s: cast source too small", what);
        return false;
    }
    int rc = rt_cuda_cast_launch(st, src->dtype, dst->dtype, src->dev_ptr, dst->dev_ptr, (uint64_t)dst->numel, CP_E);
    if (rc == 0) {
        if (((src->dev_ptr | dst->dev_ptr) & (CUdeviceptr)15) != 0) {
            if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
            if (errcode) strcpy(errcode, "ERR_UNSUPPORTED");
            if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s: unaligned legacy cast", what);
            return false;
        }
        rc = rt_cuda_half_legacy_launch(st, src->dtype, dst->dtype, src->dev_ptr, dst->dev_ptr, (uint64_t)dst->numel,
                                        CP_E) ? 1 : -1;
    }
    if (rc < 0) rt_cgraph_mark_failed(st);
    return rc > 0;
}

typedef struct {
    RtLtEpilogue ep;
    int tf32;
    RtSlot *a, *b, *bias, *c_in, *aux, *out;
    int64_t M, N, K;
    bool ta, tb;
    RtCudaScratch *sc;
    uint64_t plan[5];
} RtPrLtReq;

static int rt_pr_lt_gemm_lt(RtState *st, const RtPrLtReq *q, char *errcode, char *errbuf, size_t errsz) {
    const char *no_lt = getenv("ALIEN_ML_PLAN_LT_GEMM_NO_LT");
    if (st->cu.is_mock || (no_lt && no_lt[0] && strcmp(no_lt, "0") != 0)) return 0;
    RtDtype dt = q->a->dtype;
    if (q->c_in && q->c_in->dtype != dt) return 0;
    bool is_bgrad = q->ep == RT_LT_BGRADB || q->ep == RT_LT_DRELU_BGRAD;
    bool dry_bgrad = is_bgrad && st->plan_warmup_dry;
    bool cast_bias = q->bias && (q->bias->dtype != dt || dry_bgrad);
    bool cast_out = q->out->dtype != dt;
    size_t need = (cast_bias ? rt_pr_lt_tmp_bytes(dt, q->N) : 0) +
                  (cast_out ? rt_pr_lt_tmp_bytes(dt, (int64_t)q->plan[0]) : 0);
    RtPrLtTmp t;
    if (!rt_pr_lt_tmp_begin(&t, st, q->sc, need, CP_E)) return -1;
    RtSlot *lb = cast_bias ? rt_pr_tmp_get_ctx(&t, dt, q->N, "LT_GEMM", CP_E) : q->bias;
    RtSlot *d = cast_out ? rt_pr_tmp_get_ctx(&t, dt, (int64_t)q->plan[0], "LT_GEMM", CP_E) : q->out;
    if ((cast_bias && !lb) || !d ||
        (cast_bias && !is_bgrad && !rt_pr_cast_into_ctx(st, q->bias, lb, "LT_GEMM", CP_E))) {
        rt_pr_lt_tmp_end(&t);
        return -1;
    }
    RtLtKey key = { .m = (int)q->M, .n = (int)q->N, .k = (int)q->K, .ta = q->ta ? 1 : 0, .tb = q->tb ? 1 : 0,
                    .ep = q->ep, .tf32 = dt == DT_F32 ? ((q->tf32 || st->tf32) ? 1 : 0) : 0 };
    bool launched = false;
    char ec[64] = { 0 }, eb[256] = { 0 };
    int rc = q->c_in
        ? rt_cublaslt_gemm_acc(st, key, false, q->a, q->b, q->c_in, d, lb, lb != NULL, &launched, ec, eb, sizeof(eb))
        : rt_cublaslt_exec(st, key, false, q->a, q->b, d, lb, q->aux, lb != NULL, q->aux != NULL,
                           &launched, ec, eb, sizeof(eb));
    if (rc > 0) {
        bool ok = (!cast_out || rt_pr_cast_into_ctx(st, d, q->out, "LT_GEMM", CP_E)) &&
                  (!(cast_bias && is_bgrad && !dry_bgrad) || rt_pr_cast_into_ctx(st, lb, q->bias, "LT_GEMM", CP_E));
        rt_pr_lt_tmp_end(&t);
        return ok ? 1 : -1;
    }
    rt_pr_lt_tmp_end(&t);
    if (launched || st->poisoned || st->cu.is_capturing) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : (ec[0] ? ec : "ERR_CUDA"));
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "LT_GEMM: %s", eb);
        return -1;
    }
    return 0;
}

static bool rt_pr_lt_gemm_classic(RtState *st, const RtPrLtReq *q, char *errcode, char *errbuf, size_t errsz) {
    if (q->ep == RT_LT_BGRADB || q->ep == RT_LT_DRELU_BGRAD)
        return CP_ERR("ERR_UNSUPPORTED", "LT_GEMM bgradb/drelu_bgrad requires cuBLASLt");
    RtDtype dt = q->a->dtype, odt = q->out->dtype;
    int64_t mn = (int64_t)q->plan[0];
    uint64_t fl = q->plan[2];
    if ((fl & 32u) != 0)
        return CP_ERR("SHAPE_MISMATCH", "LT_GEMM classic scratch size overflow");
    bool epi = (fl & 1u) != 0, g_tmp = (fl & 2u) != 0;
    bool b_tmp = (fl & 8u) != 0, c_tmp = (fl & 16u) != 0;
    if (epi && !st->cu.fn_pr_gemm_epi) return CP_ERR("ERR_CAPTURE", "LT_GEMM epilogue module is not loaded");
    RtPrLtTmp t;
    if (!rt_pr_lt_tmp_begin(&t, st, q->sc, (size_t)q->plan[3], CP_E)) return false;
    RtSlot *g = g_tmp ? rt_pr_tmp_get_ctx(&t, dt, mn, "LT_GEMM", CP_E) : q->out;
    RtSlot *w = !epi ? NULL : dt == DT_F32 ? g : odt == DT_F32 ? q->out : rt_pr_tmp_get_ctx(&t, DT_F32, mn, "LT_GEMM", CP_E);
    RtSlot *bf = b_tmp ? rt_pr_tmp_get_ctx(&t, DT_F32, q->N, "LT_GEMM", CP_E) : q->bias;
    RtSlot *cf = c_tmp ? rt_pr_tmp_get_ctx(&t, DT_F32, mn, "LT_GEMM", CP_E) : q->c_in;
    bool ok = g && (!epi || w) && (!b_tmp || bf) && (!c_tmp || cf);
    if (ok && !rt_cublas_gemm(st, q->a, q->b, g, q->M, q->N, q->K, q->ta, q->tb, errbuf, errsz)) {
        if (errcode) strcpy(errcode, "ERR_CUDA");
        ok = false;
    }
    if (ok && epi && w != g) ok = rt_pr_cast_into_ctx(st, g, w, "LT_GEMM", CP_E);
    if (ok && b_tmp) ok = rt_pr_cast_into_ctx(st, q->bias, bf, "LT_GEMM", CP_E);
    if (ok && c_tmp) ok = rt_pr_cast_into_ctx(st, q->c_in, cf, "LT_GEMM", CP_E);
    if (ok && epi) {
        CUdeviceptr pc = w->dev_ptr, pb = bf ? bf->dev_ptr : (CUdeviceptr)0;
        CUdeviceptr pr = cf ? cf->dev_ptr : (CUdeviceptr)0, pa = 0, pbb = 0;
        int64_t M = q->M, N = q->N;
        int32_t ai = (int32_t)q->plan[1];
        void *params[8] = { &pc, &pb, &pr, &M, &N, &ai, &pa, &pbb };
        ok = rt_pr_launch(st, st->cu.fn_pr_gemm_epi, (unsigned int)q->plan[4], 1u, 1u, 256u, 1u,
                          0u, params, "LT_GEMM epilogue", CP_E);
    }
    RtSlot *res = epi ? w : g;
    if (ok && res != q->out) ok = rt_pr_cast_into_ctx(st, res, q->out, "LT_GEMM", CP_E);
    rt_pr_lt_tmp_end(&t);
    return ok;
}

static bool rt_cuda_op_lt_gemm(RtState *st, RtLtEpilogue ep, int tf32, RtDtype odt, RtSlot *a, RtSlot *b,
                               RtSlot *bias, RtSlot *c_in, RtSlot *aux, bool has_odt, int64_t M, int64_t N,
                               int64_t K, bool ta, bool tb, int *route, RtCudaScratch *sc, uint64_t *out_h,
                               char *errcode, char *errbuf, size_t errsz) {
    if (!has_odt) odt = a ? a->dtype : DT_F32;
    RtPoSlotMeta ms[5] = { rt_po_meta(a), rt_po_meta(b), rt_po_meta(bias), rt_po_meta(c_in), rt_po_meta(aux) };
    RtPrLtReq q = { .ep = ep, .tf32 = tf32, .a = a, .b = b, .bias = bias, .c_in = c_in, .aux = aux,
                    .out = NULL, .M = M, .N = N, .K = K, .ta = ta, .tb = tb, .sc = sc };
    int64_t vrc = w7_po_plan_lt_gemm((const uint8_t *)ms, (int64_t)sizeof(ms), (int64_t)ep, (int64_t)odt, M, N, K,
                                     (uint8_t *)q.plan, (int64_t)sizeof(q.plan));
    if (vrc == -1) return CP_ERR("BAD_DTYPE", "LT_GEMM needs matching f32 / bf16 / f16 CUDA A and B");
    if (vrc == -2) return CP_ERR("ERR_INVALID_ARG", "LT_GEMM operand mismatch or alias");
    if (vrc == -3) return CP_ERR("SHAPE_MISMATCH", "LT_GEMM shape mismatch");
    if (vrc == -4) return CP_ERR("SHAPE_MISMATCH", "LT_GEMM drelu_bgrad aux mask mismatch");
    if (!st->cublas.loaded) return CP_ERR("ERR_CUDA", "LT_GEMM on CUDA requires cuBLAS");
    if (!st->cu.is_capturing && !rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot(st, odt, (int64_t)q.plan[0], out_h, errbuf, errsz);
    if (slot < 0) return rt_cuda_plan_err(errcode, NULL, 0, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", "");
    q.out = &st->slots[slot];
    int rc = *route == 2 ? 0 : rt_pr_lt_gemm_lt(st, &q, CP_E);
    if (rc == 0 && st->cu.is_capturing && *route == 1) {
        CP_ERR("ERR_CAPTURE", "LT_GEMM cuBLASLt route changed inside capture");
        rc = -1;
    }
    if (rc == 0) rc = rt_pr_lt_gemm_classic(st, &q, CP_E) ? 2 : -1;
    if (rc < 0) { rt_free_slot_idx(st, slot); *out_h = 0; return false; }
    if (!st->cu.is_capturing) *route = rc;
    return true;
}

/* Generic CUDA BMM_EX via cublasGemmStridedBatchedEx: C[B,M,N] = alpha * op(A) @ op(B). */
static bool rt_cuda_op_bmm_ex(RtState *st, RtSlot *a, RtSlot *b,
                              int64_t B, int64_t M, int64_t N, int64_t K,
                              bool ta, bool tb, RtDtype out_dt, float alpha,
                              RtCudaScratch *sc, uint64_t *out_h,
                              char *errcode, char *errbuf, size_t errsz) {
    if (!st || !st->is_cuda || !st->cu.loaded || !st->cublas.loaded || !st->cublas.cublasGemmStridedBatchedEx)
        return CP_ERR("ERR_NO_CUDA", "cublasGemmStridedBatchedEx not initialized for CUDA BMM_EX");
    RtPoSlotMeta ms[2] = { rt_po_meta(a), rt_po_meta(b) };
    uint64_t po[7] = { 0 };
    int64_t rc = w7_po_plan_bmm_ex((const uint8_t *)ms, (int64_t)sizeof(ms), (int64_t)out_dt, rt_po_f32b(alpha),
                                   B, M, N, K, (uint8_t *)po, (int64_t)sizeof(po));
    if (rc == -1) return CP_ERR("ERR_INVALID_ARG", "CUDA BMM_EX requires CUDA input slots");
    if (rc == -2) return CP_ERR("BAD_DTYPE", "BMM_EX requires bf16 or f16 input tensors");
    if (rc == -3) return CP_ERR("BAD_DTYPE", "BMM_EX output dtype must be f32, bf16, or f16");
    if (rc == -4) return CP_ERR("ERR_INVALID_ARG", "BMM_EX alpha must be finite");
    if (rc == -5) return CP_ERR("SHAPE_MISMATCH", "CUDA BMM_EX shape mismatch");
    if (rc == -6) return CP_ERR("SHAPE_MISMATCH", "CUDA BMM_EX conversion scratch size overflow");
    int64_t bmk = (int64_t)po[0], bkn = (int64_t)po[1], bmn = (int64_t)po[2];
    bool need_f32_ab = po[3] != 0, need_f32_out = po[4] != 0, zero_out = po[5] != 0;
    if (bmn > 0 && !zero_out && (need_f32_ab || need_f32_out) && !st->cu.is_capturing) (void)rt_cuda_cast_ensure(st);
    int out_slot = rt_alloc_slot_ex(st, out_dt, bmn, false, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
        return rt_cuda_plan_err(errcode, NULL, 0, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", "");
    }
    RtSlot *out = &st->slots[out_slot];
    if (bmn == 0) return true;
    if (rt_cublas_slots_overlap(out, a) || rt_cublas_slots_overlap(out, b)) {
        if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        return CP_ERR("ERR_INVALID_ARG", "CUDA BMM_EX output aliases input");
    }
    /* BLAS rule: empty K or alpha == 0 yields exact zero without reading A/B (no 0 * NaN). */
    if (zero_out) {
        if (!rt_cublas_zero_slot(st, out, out->nbytes, errbuf, errsz)) {
            rt_free_slot_idx(st, out_slot); *out_h = 0;
            return rt_cuda_plan_err(errcode, NULL, 0, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA", "");
        }
        return true;
    }
    if (!need_f32_ab && !need_f32_out) {
        if (!rt_cublas_bmm_ex_raw(st, a, b, out, B, M, N, K, ta, tb, alpha, errbuf, errsz)) {
            rt_free_slot_idx(st, out_slot); *out_h = 0;
            return rt_cuda_plan_err(errcode, NULL, 0, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA", "");
        }
        return true;
    }
    if (errcode) errcode[0] = '\0';
    RtPrLtTmp t;
    if (!rt_pr_lt_tmp_begin(&t, st, sc, (size_t)po[6], CP_E)) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        if (errcode && !errcode[0]) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    RtSlot *ga = need_f32_ab ? rt_pr_tmp_get_ctx(&t, DT_F32, bmk, "BMM_EX", CP_E) : a;
    RtSlot *gb = (ga && need_f32_ab) ? rt_pr_tmp_get_ctx(&t, DT_F32, bkn, "BMM_EX", CP_E) : b;
    RtSlot *gc = (ga && gb && need_f32_out) ? rt_pr_tmp_get_ctx(&t, DT_F32, bmn, "BMM_EX", CP_E) : out;
    bool ok = ga != NULL && gb != NULL && gc != NULL;
    if (ok && need_f32_ab) ok = rt_pr_cast_into_ctx(st, a, ga, "BMM_EX", CP_E) && rt_pr_cast_into_ctx(st, b, gb, "BMM_EX", CP_E);
    if (ok && !rt_cublas_bmm_ex_raw(st, ga, gb, gc, B, M, N, K, ta, tb, alpha, errbuf, errsz)) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA");
        ok = false;
    }
    if (ok && need_f32_out) ok = rt_pr_cast_into_ctx(st, gc, out, "BMM_EX", CP_E);
    rt_pr_lt_tmp_end(&t);
    if (!ok) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        if (errcode && (!errcode[0] || st->poisoned))
            strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA");
        return false;
    }
    return true;
}

/* Host-only HSTU_ATTN validation + geometry computation via w7_po_hstu_check. */
static bool rt_pr_hstu_check(const RtSlot *dO, const RtSlot *Q, const RtSlot *K, const RtSlot *V,
                             const RtSlot *offs, const RtSlot *bias, int64_t B, int64_t total_L,
                             int64_t H, int64_t D, int64_t max_S, int64_t bias_H, double scale,
                             int64_t norm_mode, int64_t causal, RtPrHstuGeo *g,
                             char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[6] = { rt_po_meta(dO), rt_po_meta(Q), rt_po_meta(K),
                           rt_po_meta(V), rt_po_meta(offs), rt_po_meta(bias) };
    int64_t args[9] = { B, total_L, H, D, max_S, bias_H, rt_po_f64b(scale), norm_mode, causal };
    int64_t rc = w7_po_hstu_check((const uint8_t *)ms, (int64_t)sizeof(ms),
                                  (const uint8_t *)args, (int64_t)sizeof(args),
                                  (uint8_t *)g, (int64_t)sizeof(*g));
    if (rc == 0) return true;
    static const struct { const char *c; const char *m; } k_err[17] = {
        { "BAD_ARG", "null HSTU_ATTN input slot" },
        { "ERR_INVALID_ARG", "CUDA HSTU_ATTN requires CUDA slots" },
        { "BAD_DTYPE", "HSTU_ATTN Q/K/V/dO must have matching f32 or bf16 dtype" },
        { "BAD_DTYPE", "HSTU_ATTN seq_offsets must be i64 or i32" },
        { "BAD_DTYPE", "HSTU_ATTN rel_bias must be f32" },
        { "BAD_ARG", "invalid HSTU_ATTN dimensions or flags" },
        { "BAD_ARG", "HSTU_ATTN norm_mode=0 requires max_S >= 1" },
        { "ERR_UNSUPPORTED", "CUDA HSTU_ATTN requires D <= 256, H <= 65535, B <= 65535" },
        { "BAD_ARG", "HSTU_ATTN shape overflow" },
        { "BAD_SHAPE", "HSTU_ATTN Q/K/V/dO numel mismatch" },
        { "BAD_SHAPE", "HSTU_ATTN seq_offsets length must be B+1" },
        { "BAD_ARG", "HSTU_ATTN dense bias requires bias code in [-4, -1], B >= 1 and max_S >= 1" },
        { "BAD_DTYPE", "HSTU_ATTN dense bias requires f32 Q/K/V" },
        { "BAD_SHAPE", "HSTU_ATTN dense bias numel must be Bb * Hb * max_S * max_S" },
        { "BAD_ARG", "HSTU_ATTN rel_bias requires bias_H in {1, H} and max_S >= 1" },
        { "BAD_SHAPE", "HSTU_ATTN rel_bias numel mismatch" },
        { "BAD_ARG", "HSTU_ATTN bias_H must be 0 when rel_bias is none" }
    };
    int64_t idx = (-rc >= 1 && -rc <= 17) ? (-rc - 1) : 0;
    return CP_ERR(k_err[idx].c, k_err[idx].m);
}

/* CR6-W2: shared-memory tiled fast kernels (rt_cuda_hstu_fast.h Part 3). */
#define RT_HSTU_FAST_HOST 1
#include "rt_cuda_hstu_fast.h"

/* Shared reference HSTU launch (fwd or bwd dq+dkv) after output slot allocation and zeroing. */
static bool rt_pr_hstu_launch_ref(RtState *st, const RtHstuFastArgs *fa, RtSlot *out, int64_t three,
                                  int32_t smdb, unsigned int smem_dq, bool is_bwd,
                                  char *errcode, char *errbuf, size_t errsz) {
    if (!rt_pr_zero_bytes(st, out->dev_ptr, out->nbytes, CP_E)) return false;
    if (fa->B == 0 || fa->g->n_qkv == 0) return true;
    const RtPrHstuGeo *g = fa->g;
    int64_t total_L = fa->total_L;
    int32_t Hi = (int32_t)fa->H, Di = (int32_t)fa->D, mS = (int32_t)fa->max_S;
    int32_t nm = (int32_t)fa->norm_mode, ca = (int32_t)fa->causal;
    int32_t bf = fa->Q->dtype == DT_BF16, o64 = fa->offs->dtype == DT_I64;
    int32_t bmode = g->bmode, biasH = g->biasH, dBb = g->dBb, dHb = g->dHb, lgG = g->lgG;
    float fs = (float)fa->scale;
    CUdeviceptr pq = fa->Q->dev_ptr, pk = fa->K->dev_ptr, pv = fa->V->dev_ptr, po = fa->offs->dev_ptr;
    CUdeviceptr pb = fa->bias ? fa->bias->dev_ptr : (CUdeviceptr)0, pout = out->dev_ptr;
    CUdeviceptr pdo = fa->dO ? fa->dO->dev_ptr : (CUdeviceptr)0;
    CUdeviceptr pdb = (is_bwd && fa->bias) ? out->dev_ptr + (CUdeviceptr)((size_t)three * 4u) : (CUdeviceptr)0;
    void *params[23] = { &pq, &pk, &pv, &po, &pb, &pout, &pdo, &pdb, &total_L, &Hi, &Di, &mS, &bmode,
                         &biasH, &dBb, &dHb, &nm, &ca, &bf, &o64, &lgG, &smdb, &fs };
    if (!is_bwd)
        return rt_pr_launch(st, st->cu.fn_pr_hstu_fwd, g->gx, (unsigned int)fa->H, (unsigned int)fa->B, g->threads, 1u,
                            g->smem_tiles + g->smem_red, params, "HSTU_ATTN_FWD", CP_E);
    return rt_pr_launch(st, st->cu.fn_pr_hstu_dq, g->gx, (unsigned int)fa->H, (unsigned int)fa->B, g->threads, 1u,
                        smem_dq, params, "HSTU_ATTN_BWD dq", CP_E) &&
           rt_pr_launch(st, st->cu.fn_pr_hstu_dkv, g->gx, (unsigned int)fa->H, (unsigned int)fa->B, g->threads, 1u,
                        g->smem_tiles + 2u * g->smem_red, params, "HSTU_ATTN_BWD dkv", CP_E);
}

/* HSTU_ATTN_FWD on CUDA. */
static bool rt_cuda_op_hstu_fwd(RtState *st, const RtSlot *Q, const RtSlot *K, const RtSlot *V,
                                const RtSlot *offs, const RtSlot *bias, int64_t B, int64_t total_L,
                                int64_t H, int64_t D, int64_t max_S, int64_t bias_H, double scale,
                                int64_t norm_mode, int64_t causal,
                                uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtPrHstuGeo g;
    if (!rt_pr_hstu_check(NULL, Q, K, V, offs, bias, B, total_L, H, D, max_S, bias_H, scale, norm_mode, causal,
                          &g, CP_E)) return false;
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int slot = rt_alloc_slot_ex(st, Q->dtype, g.n_qkv, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_cuda_plan_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    if (g.n_qkv == 0) return true;
    RtSlot *out = &st->slots[slot];
    RtHstuFastArgs fa = { NULL, Q, K, V, offs, bias, &g, B, total_L, H, D, max_S, scale, norm_mode, causal };
    int fr = rt_hstu_fast_fwd(st, &fa, out->dev_ptr, CP_E);
    if (fr != 0) {
        if (fr < 0) {
            rt_free_slot_idx(st, slot);
            *out_h = 0;
        }
        return fr > 0;
    }
    if (!rt_pr_hstu_launch_ref(st, &fa, out, 0, 0, 0, false, CP_E)) {
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return false;
    }
    return true;
}

/* HSTU_ATTN_BWD on CUDA: packed f32 [dQ | dK | dV | d_bias]. */
static bool rt_cuda_op_hstu_bwd(RtState *st, const RtSlot *dO, const RtSlot *Q, const RtSlot *K, const RtSlot *V,
                                const RtSlot *offs, const RtSlot *bias, int64_t B, int64_t total_L,
                                int64_t H, int64_t D, int64_t max_S, int64_t bias_H, double scale,
                                int64_t norm_mode, int64_t causal,
                                uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!dO) return CP_ERR("BAD_ARG", "null HSTU_ATTN_BWD dO slot");
    RtPrHstuGeo g;
    if (!rt_pr_hstu_check(dO, Q, K, V, offs, bias, B, total_L, H, D, max_S, bias_H, scale, norm_mode, causal,
                          &g, CP_E)) return false;
    uint64_t bp[4] = { 0 };
    if (w7_po_hstu_bwd_plan((const uint8_t *)&g, (int64_t)sizeof(g), max_S, (uint8_t *)bp, (int64_t)sizeof(bp)) != 0)
        return CP_ERR("BAD_ARG", "HSTU_ATTN_BWD output size overflow");
    int64_t three = (int64_t)bp[0], total = (int64_t)bp[1];
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    RtHstuFastArgs fa = { dO, Q, K, V, offs, bias, &g, B, total_L, H, D, max_S, scale, norm_mode, causal };
    int fr = total > 0 ? rt_hstu_fast_bwd(st, &fa, total, out_h, CP_E) : 0;
    if (fr != 0) return fr > 0;
    int slot = rt_alloc_slot_ex(st, DT_F32, total, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_cuda_plan_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    if (total == 0) return true;
    if (!rt_pr_hstu_launch_ref(st, &fa, &st->slots[slot], three, (int32_t)bp[2], (unsigned int)bp[3], true, CP_E)) {
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return false;
    }
    return true;
}

/* TOPK_F32 validation + CPU min-heap worker (delegated to w7_po_topk_check / w7_po_topk_row). */
static bool rt_topk_check_ex(const RtState *st, const RtSlot *x, int64_t B, int64_t N, int64_t K,
                             const RtSlot *idx, uint32_t *out_s32, char *errcode, char *errbuf, size_t errsz) {
    RtPoSlotMeta ms[2] = { rt_po_meta(x), rt_po_meta(idx) };
    uint64_t po[3] = { 0 };
    int64_t rc = w7_po_topk_check((const uint8_t *)ms, (int64_t)sizeof(ms), st->is_cuda ? 1 : 0, B, N, K,
                                  (uint8_t *)po, (int64_t)sizeof(po));
    if (rc == 0) {
        if (out_s32) *out_s32 = (uint32_t)po[2];
        return true;
    }
    static const struct { const char *c; const char *m; } k_err[6] = {
        { "ERR_STALE_HANDLE", "TOPK_F32 stale handle" },
        { "BAD_DTYPE", "TOPK_F32 needs f32 scores and an i64 index tensor" },
        { "ERR_INVALID_ARG", "TOPK_F32 needs 0 <= K <= N < 2^31, scores[B*N] and indices[B*K]" },
        { "ERR_INVALID_ARG", "TOPK_F32 tensors are on another backend" },
        { "ERR_INVALID_ARG", "CUDA TOPK_F32 supports K <= 1024" },
        { "ERR_INVALID_ARG", "TOPK_F32 indices overlap the scores" }
    };
    int64_t ei = (-rc >= 1 && -rc <= 6) ? (-rc - 1) : 2;
    return CP_ERR(k_err[ei].c, k_err[ei].m);
}

/* Backwards-compatible 9-arg TOPK_F32 validator (used by rt_op_topk_f32 and tests/ml/m13_gpu_plan_perf_test.aln). */
static bool rt_topk_check(const RtState *st, const RtSlot *x, int64_t B, int64_t N, int64_t K,
                          const RtSlot *idx, char *errcode, char *errbuf, size_t errsz) {
    return rt_topk_check_ex(st, x, B, N, K, idx, NULL, errcode, errbuf, errsz);
}

typedef struct { const float *x; float *vals; int64_t *idx; uint64_t *heaps; int64_t B, N, K; } RtTopkTask;

static void rt_topk_worker(void *ctx, int tid, int nt) {
    const RtTopkTask *t = (const RtTopkTask *)ctx;
    int64_t r0 = t->B * tid / nt, r1 = t->B * (tid + 1) / nt;
    for (int64_t r = r0; r < r1; ++r) {
        (void)w7_po_topk_row((const uint8_t *)(t->x + r * t->N), t->N * 4, t->N, t->K,
                             (uint8_t *)(t->heaps + (size_t)tid * (size_t)t->K), t->K * 8,
                             (uint8_t *)(t->vals + r * t->K), t->K * 4,
                             (uint8_t *)(t->idx + r * t->K), t->K * 8);
    }
}

static bool rt_op_topk_f32(RtState *st, const RtSlot *x, int64_t B, int64_t N, int64_t K, RtSlot *idx,
                           uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_topk_check(st, x, B, N, K, idx, CP_E)) return false;
    int nt = (B >= 2 && B * N >= 65536) ? (int)(B < RT_POOL_MAX_THREADS ? B : RT_POOL_MAX_THREADS) : 1;
    size_t hbytes = 0;
    if (__builtin_mul_overflow((size_t)nt * (size_t)(K > 0 ? K : 1), sizeof(uint64_t), &hbytes))
        return CP_ERR("ERR_INVALID_ARG", "TOPK_F32 scratch overflow");
    uint64_t *heaps = (uint64_t *)malloc(hbytes);
    if (!heaps) return CP_ERR("ALLOC_FAIL", "TOPK_F32 scratch OOM");
    int slot = rt_alloc_slot_ex(st, DT_F32, B * K, false, out_h, errbuf, errsz);
    if (slot < 0) { free(heaps); return rt_cuda_plan_err(errcode, NULL, 0, "ALLOC_FAIL", ""); }
    if (B * K > 0) {
        RtTopkTask t = { (const float *)x->host_ptr, (float *)st->slots[slot].host_ptr,
                         (int64_t *)idx->host_ptr, heaps, B, N, K };
        if (nt > 1) rt_pool_run(&st->pool, nt, rt_topk_worker, &t);
        else rt_topk_worker(&t, 0, 1);
    }
    free(heaps);
    return true;
}

#define RT_TOPK_FAST_HOST 1
#include "rt_cuda_topk_fast.h"

static bool rt_cuda_topk_f32(RtState *st, const RtSlot *x, int64_t B, int64_t N, int64_t K, RtSlot *idx,
                             uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    uint32_t s32 = 2;
    if (!rt_topk_check_ex(st, x, B, N, K, idx, &s32, CP_E)) return false;
    if (B * K == 0) {
        if (rt_alloc_slot_ex(st, DT_F32, 0, false, out_h, errbuf, errsz) < 0) return CP_OOM();
        return true;
    }
    if (!rt_cuda_ensure_plan_recsys_mod(st, CP_E)) return false;
    int fr = rt_topk_fast_run(st, x, B, N, K, 1, idx, out_h, CP_E);
    if (fr != 0) return fr > 0;
    if (!st->cu.fn_pr_topk) {
        CUfunction fn = NULL;
        if (st->cu.cuModuleGetFunction(&fn, st->cu.plan_recsys_mod, "alien_topk_f32_radix") != CUDA_SUCCESS || !fn)
            return CP_ERR("ERR_CUDA", "cuModuleGetFunction(alien_topk_f32_radix) failed");
        st->cu.fn_pr_topk = fn;
    }
    int slot = rt_alloc_slot_ex(st, DT_F32, B * K, false, out_h, errbuf, errsz);
    if (slot < 0) return CP_OOM();
    uint32_t n32 = (uint32_t)N, k32 = (uint32_t)K;
    CUdeviceptr px = x->dev_ptr, pv = st->slots[slot].dev_ptr, pi = idx->dev_ptr;
    void *params[6] = { &px, &pv, &pi, &n32, &k32, &s32 };
    if (!rt_pr_launch(st, st->cu.fn_pr_topk, (unsigned int)B, 1u, 1u, 1024u, 1u, 0u, params, "TOPK_F32", CP_E)) {
        rt_free_slot_idx(st, slot); *out_h = 0;
        return false;
    }
    return true;
}

/* Batched DtoD copies for PLAN_RUN replays (up to 128 copies/launch via alien_plan_batch_copy). */
typedef struct {
    CUdeviceptr dst;  /* destination device address */
    CUdeviceptr src;  /* source device address */
    uint64_t nbytes;  /* byte count of copy */
} RtCudaCopy;
_Static_assert(sizeof(RtCudaCopy) == 24 && offsetof(RtCudaCopy, dst) == 0 &&
               offsetof(RtCudaCopy, src) == 8 && offsetof(RtCudaCopy, nbytes) == 16,
               "batch-copy parameter table entry must be 24 bytes");

static int rt_cuda_bcopy_probe(RtState *st) {
    uint8_t pat[37], got[37];
    for (int i = 0; i < 37; ++i) pat[i] = (uint8_t)(i * 7 + 3);
    CUdeviceptr src = 0, dst = 0;
    size_t sa = 0, da = 0;
    bool ok = rt_cuda_alloc_dev(st, 64, &src, &sa) && rt_cuda_alloc_dev(st, 64, &dst, &da);
    ok = ok && st->cu.cuMemcpyHtoD_v2(src, pat, sizeof(pat)) == CUDA_SUCCESS &&
         st->cu.cuMemsetD8Async(dst, 0, 64, st->cu.stream) == CUDA_SUCCESS;
    RtCudaCopy tab[RT_CUDA_BCOPY_MAX];
    memset(tab, 0, sizeof(tab));
    tab[0] = (RtCudaCopy){ dst, src, sizeof(pat) };
    uint32_t n = 1;
    void *params[2] = { tab, &n };
    ok = ok && st->cu.cuLaunchKernel(st->cu.fn_pr_bcopy, 1u, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL) == CUDA_SUCCESS;
    ok = ok && rt_cuda_sync(st) == CUDA_SUCCESS && st->cu.cuMemcpyDtoH_v2(got, dst, sizeof(got)) == CUDA_SUCCESS &&
         memcmp(got, pat, sizeof(pat)) == 0;
    if (src) rt_cuda_free_dev(st, src, sa);
    if (dst) rt_cuda_free_dev(st, dst, da);
    if (st->poisoned) return -1;
    return ok ? 1 : 0;
}

static int rt_cuda_bcopy_ready(RtState *st) {
    char ec[64], eb[256];
    if (st->poisoned) return -1;
    if (st->cu.is_capturing || !rt_cuda_ensure_plan_recsys_mod(st, ec, eb, sizeof(eb))) return st->poisoned ? -1 : 0;
    if (!st->cu.fn_pr_bcopy) {
        CUfunction fn = NULL;
        if (st->cu.cuModuleGetFunction(&fn, st->cu.plan_recsys_mod, "alien_plan_batch_copy") != CUDA_SUCCESS || !fn)
            return 0;
        st->cu.fn_pr_bcopy = fn;
        st->cu.bcopy_probe_state = 0;
    }
    if (st->cu.bcopy_probe_state == 0) {
        int pr = rt_cuda_bcopy_probe(st);
        if (pr < 0) return -1;
        st->cu.bcopy_probe_state = pr ? 1 : -1;
    }
    return st->cu.bcopy_probe_state == 1 ? 1 : 0;
}

static bool rt_cuda_copy_many(RtState *st, const RtCudaCopy *c, int n, bool allow_batch, uint64_t *batches) {
    RtCudaCopy tab[RT_CUDA_BCOPY_MAX];
    if (st->poisoned) return false;
    int ready = (allow_batch && n >= 2) ? rt_cuda_bcopy_ready(st) : 0;
    if (ready < 0) return false;
    int64_t clen = n > 0 ? (int64_t)n * (int64_t)sizeof(*c) : 0;
    uint64_t bst[7] = { 0 };
    for (;;) {
        if (w7_po_bcopy_step((const uint8_t *)c, clen, n, ready == 1 ? 1 : 0,
                             (uint8_t *)tab, (int64_t)sizeof(tab), (uint8_t *)bst, (int64_t)sizeof(bst)) != 0)
            return false;
        if (bst[3] == 0) break;
        if (bst[3] == 1) {
            if (st->cu.cuMemcpyDtoDAsync_v2((CUdeviceptr)bst[4], (CUdeviceptr)bst[5],
                                            (size_t)bst[6], st->cu.stream) != CUDA_SUCCESS)
                return false;
        } else {
            uint32_t m = (uint32_t)bst[4];
            void *params[2] = { tab, &m };
            if (st->cu.cuLaunchKernel(st->cu.fn_pr_bcopy, m, (unsigned int)bst[5], 1u, 256u, 1u, 1u,
                                      0, st->cu.stream, params, NULL) != CUDA_SUCCESS)
                return false;
            if (batches) (*batches)++;
        }
    }
    return true;
}

extern int64_t w5a_cp_emb_atom_mode(const uint8_t *d, int64_t dl, int64_t k, int64_t det);
extern int64_t w5a_cp_emb_blk(const uint8_t *d, int64_t dl, int64_t k, int64_t mode, uint8_t *b, int64_t bl);

/* Resolves the 4 multi-table and 4 Muon RT_CUDA_PLAN_OPS_PTX entries once (lazy-loading the module before capture). */
static inline bool rt_cuda_plan_ops_ready(RtState *st, char *ec, char *eb, size_t esz) {
    static const char *const nm[8] = { "alien_plan_emb_bag_multi_f32", "alien_plan_emb_bag_bwd_multi_f32",
        "alien_plan_emb_bag_bwd_atom_f32", "alien_plan_rwad_multi_f32", "alien_plan_muon_pre_sum_bf16",
        "alien_plan_muon_pre_norm_bf16", "alien_plan_muon_gns_gemm_bf16", "alien_plan_muon_post_bf16" };
    CUfunction *mu = st->fn_plan_muon, *fn[8] = { &st->cu.fn_plan_emb_bag_multi, &st->cu.fn_plan_emb_bag_bwd_multi,
        &st->cu.fn_plan_emb_bag_bwd_atom, &st->cu.fn_plan_rwad_multi, mu, mu + 1, mu + 2, mu + 3 };
    if (!rt_cuda_ensure_plan_ops_mod(st, ec, eb, esz)) return false;
    for (int i = 0; i < 8; ++i)
        if (!*fn[i] && st->cu.cuModuleGetFunction(fn[i], st->cu.plan_ops_mod, nm[i]) != CUDA_SUCCESS)
            return rt_cuda_plan_err(ec, eb, esz, "ERR_CUDA", "cuModuleGetFunction(plan multi-op) failed");
    return true;
}

/* Takes the one-shot CUDA Graph arena binding when (dt, nbytes) match; any allocation clears it. */
static inline bool rt_cuda_arena_take(RtState *st, RtDtype dt, size_t nb, CUdeviceptr *p) {
    bool hit = st->cuda_arena_bind_ptr && nb && dt == st->cuda_arena_bind_dtype && nb == st->cuda_arena_bind_nbytes;
    if (hit) { *p = st->cuda_arena_bind_ptr; st->arena_slot_reuses++; }
    st->cuda_arena_bind_ptr = 0; st->cuda_arena_bind_nbytes = 0;
    return hit;
}

__attribute__((unused))
static bool rt_plan_rwad_multi_build_blk(const RtPlanRwadMultiDesc *d, int K, uint64_t *blk, uint32_t *out_nblk) {
    if (!out_nblk || K < 0) return false;
    uint64_t info[1] = { 0 };
    int64_t dlen = K > 0 ? (int64_t)K * (int64_t)sizeof(*d) : 0;
    if (w7_po_rwad_multi_build_blk((const uint8_t *)d, dlen, K, NULL, 0,
                                   (uint8_t *)info, (int64_t)sizeof(info)) != 1)
        return false;
    if (blk && info[0] > 0 &&
        w7_po_rwad_multi_build_blk((const uint8_t *)d, dlen, K,
                                   (uint8_t *)blk, (int64_t)(info[0] * sizeof(uint64_t)),
                                   (uint8_t *)info, (int64_t)sizeof(info)) != 1)
        return false;
    *out_nblk = (uint32_t)info[0];
    return true;
}

__attribute__((unused))
static bool rt_cuda_launch_emb_bag_multi_dev(RtState *st, CUfunction fn, CUdeviceptr d_desc, CUdeviceptr d_blk,
                                             uint32_t nblk, uint32_t p2, char *ec, char *eb, size_t esz) {
    if (nblk == 0) return true;
    void *params[3] = { &d_desc, &d_blk, &p2 };
    return rt_pr_launch(st, fn, nblk, 1u, 1u, 64u, 1u, 0u, params, "emb_bag_multi", ec, eb, esz);
}

__attribute__((unused))
static bool rt_cuda_launch_rwad_multi_dev(RtState *st, CUfunction fn, CUdeviceptr d_desc, CUdeviceptr d_blk,
                                          CUdeviceptr d_state, uint32_t nblk, float lr, float eps, float wd,
                                          char *ec, char *eb, size_t esz) {
    if (nblk == 0) return true;
    void *params[7] = { &d_desc, &d_blk, &d_state, &nblk, &lr, &eps, &wd };
    return rt_pr_launch(st, fn, nblk, 1u, 1u, 128u, 1u, 0u, params, "rwad_multi", ec, eb, esz);
}

extern int64_t pml_emb_cpu(const void *d, int64_t dn, const void *p0, int64_t n0, const void *v, int64_t nv,
                           const void *o, int64_t no, const void *w, int64_t nw, void *out, int64_t nout, int64_t bwd)
    __attribute__((visibility("hidden")));
/* CPU EMB_BAG_MULTI / EMB_BAG_BWD_MULTI reference: the bit-exact Alien-S leaf (rt_plan_multi_leaves.aln) per table,
 * bounded by the p0 / vals / offs / w / out slot byte sizes the validation loop records in rsv[0..4]. */
static inline bool rt_cpu_emb_multi(const RtPlanEmbMultiDesc *d, int k, bool bwd) {
    for (int t = 0; t < k; ++t, ++d) {
        const int64_t *n = (const int64_t *)d->rsv;
        if (pml_emb_cpu(d, (int64_t)sizeof(*d), (const void *)(uintptr_t)d->p0, n[0],
                        (const void *)(uintptr_t)d->p_vals, n[1], (const void *)(uintptr_t)d->p_offs, n[2],
                        (const void *)(uintptr_t)d->p_w, n[3], (void *)(uintptr_t)d->p_out, n[4], bwd) != 1)
            return false;
    }
    return true;
}

#endif /* !RT_CUDA_PLAN_OPS_PTX_ONLY */

#undef CP_ERR
#undef CP_OOM
#undef CP_E
#endif /* ALIEN_ML_RT_CUDA_PLAN_OPS_H */
