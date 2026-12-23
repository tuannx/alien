#ifndef ALIEN_ML_RT_CUDA_PRETRAIN_H
#define ALIEN_ML_RT_CUDA_PRETRAIN_H

/* -------------------------------------------------------------------------
 * 4-GPU LLM pretraining support verbs (Wave 3 stream B2, lib/ml/llm_pretrain_4gpu.aln)
 *
 * Every verb is stream ordered and CUDA-Graph capturable once warmed up eagerly:
 *
 *   PT_PREPARE                         load the PTX module below (before any capture)
 *   PT_LT_GEMM ep A B D M N K ta tb alpha beta bias aux
 *                                      cuBLASLt D[M,N] = epilogue(alpha * op(A) @ op(B) + beta * D)
 *                                      on row-major operands addressed by xform tensor tokens
 *                                      ("<handle>+<element offset>"), so weights can live inside one
 *                                      flat per-layer slot. Reuses the S6 cuBLASLt handle, heuristic
 *                                      cache and autotuner (rt_cublaslt.h). A, B, D (and bias/aux) share
 *                                      one f32 or bf16 dtype; every pointer must be 256-byte aligned.
 *                                      ep: none bias gelu gelu_aux dgelu gelu_bias gelu_aux_bias
 *                                      dgelu_bgrad (GELU is cuBLASLt's tanh approximation).
 *   PT_LN_BWD dy x w dres dx dx2 dw M D eps accum_dw
 *                                      weight-only LayerNorm backward over [M, D] rows with the mean and
 *                                      rstd recomputed from the f32 pre-norm input x: dx (f32) = dres +
 *                                      rstd * (g - mean(g) - xhat * mean(g * xhat)), g = dy * w, plus an
 *                                      optional bf16 copy dx2 and dw (f32, accumulated when accum_dw = 1,
 *                                      zeroed first otherwise). dy and w may be f32 or bf16.
 *   PT_NORM_BWD mode dy x w inv dres dx dx2 dw M D eps accum_dw
 *                                      register-cached LayerNorm (mode ln) / RMSNorm (mode rms) backward for
 *                                      D <= 2048 (warp per row, x row in registers; dw is reduced in a fixed
 *                                      order, per CTA then across CTAs, so it is bit-deterministic);
 *                                      inv = saved f32 inv_rms (rms only, optional: recomputed when 0).
 *                                      The per-CTA dw partial buffer is per CUDA stream (the default
 *                                      stream's is allocated by PT_PREPARE; another stream's by its first
 *                                      eager PT_NORM_BWD, so run one there before capturing on it); replay
 *                                      a captured graph on its capture stream, not concurrently with eager
 *                                      PT_NORM_BWD calls on that stream.
 *   PT_XENT logits tgt dlogits nll loss N V scale
 *                                      two-pass fused cross-entropy (one CTA per row): online max/sum-exp,
 *                                      then dlogits = scale * (softmax - onehot) / N (in place allowed) and
 *                                      nll[row]; loss[0] = mean(nll) reduced in a fixed order
 *   PT_NORM_EXPORT state out           moves a registered S9 optimizer state's pending NO_FINALIZE grad-norm partials
 *                                      (f64 acc_sq, u32 acc_inf) into f64 out[0..1] and re-arms them
 *   PT_NORM_DUMMY in sub z             z[0] = f32(sqrt(in[0] - sub[0])) (NaN when in[1] or sub[1] flags
 *                                      inf/NaN); in/sub are f64[2] (sub may be 0), z is f32[1]
 *   PT_SUMSQ x n buf                   buf[0] += sum(x^2) in f64 and buf[1] = 1 on inf/NaN (x f32|bf16)
 *   PT_ROPE_TABLE cos sin P half theta  NeoX RoPE tables [P, half] in f32 exactly like PyTorch:
 *                                      cos/sin(p * (1 / theta^(j / half)))
 *   PT_COPY dst src n                  stream-ordered copy of n elements between same-dtype token views
 *   PT_AR_RANGE pg token n op stream [wait_eid [done_eid]]
 *                                      in-place NCCL all-reduce of a token range on group pg's comm lane,
 *                                      stream-ordered with the compute stream (0) or queued on the lane after
 *                                      wait_eid (1); done_eid is recorded on the lane after it; not capturable
 *   PT_RESOURCES                       live slots / graphs / events / optimizer lists / process groups /
 *                                      epoch depth (leak checks)
 *   PT_INIT dst R C ld row_off col_off gcols seed scale bias
 *                                      deterministic on-device init of an [R, C] (row stride ld) view:
 *                                      bias + scale * u, u in [-1, 1) hashed from (seed, global index
 *                                      (row_off + r) * gcols + col_off + c), so shards match the full tensor
 *
 * Together NORM_EXPORT / NCCL all-reduce / NORM_DUMMY turn a sharded (ZeRO-1 or tensor-parallel)
 * gradient set into one global clip_grad_norm_: GRAD_NORM(NO_FINALIZE) over the local shard,
 * export, all-reduce(sum) the f64 pair, then a finalizing GRAD_NORM over a one-element list holding
 * z publishes total_norm = |z|, found_inf and clip_coef exactly like a local GRAD_NORM would, and
 * keeps the S9 host step-order bookkeeping intact.
 * ------------------------------------------------------------------------- */

/* Pure-Alien PTX overlay (rt_cuda_pretrain_ptx.h) is emitted at build time by
 * ext/ml/kernels/emit_ml_ptx.aln from ext/ml/kernels/emit_pretrain*.aln
 * (PTX 7.0, sm_80+; 0 .local, 0 spills, 0 bytes stack frame on sm_80..sm_103a). */
#include "rt_common.h"

#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_pretrain_ptx.h"
#endif

#define PT_ERR(code, ...)                                                   \
    do {                                                                    \
        if (errcode) snprintf(errcode, 64, "%s", (code));                   \
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, __VA_ARGS__);      \
    } while (0)

/* Pinned C-ABI structs matching ext/ml/kernels/rt_w2g_pretrain_leaves.aln (w2gp_as_*). */
typedef struct { uint64_t ptr; int64_t avail, dt, present; } W2gPtArg;
typedef struct { int64_t p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11; } W2gPtIn;
typedef struct { int64_t v0, v1, v2, v3, v4, v5, v6, v7; } W2gPtOut;
_Static_assert(sizeof(W2gPtArg) == 32 && offsetof(W2gPtArg, present) == 24 &&
                   sizeof(W2gPtIn) == 96 && offsetof(W2gPtIn, p11) == 88 &&
                   sizeof(W2gPtOut) == 64 && offsetof(W2gPtOut, v0) == 0 && offsetof(W2gPtOut, v1) == 8 &&
                   offsetof(W2gPtOut, v2) == 16 && offsetof(W2gPtOut, v3) == 24 && offsetof(W2gPtOut, v4) == 32 &&
                   offsetof(W2gPtOut, v5) == 40 && offsetof(W2gPtOut, v6) == 48 && offsetof(W2gPtOut, v7) == 56,
               "W2gPt ABI layout mismatch");

#ifndef ALIEN_ML_HAVE_W8F_SHAMPOO_PRETRAIN_LEAVES
#error "rt_cuda_pretrain.h requires -DALIEN_ML_HAVE_W8F_SHAMPOO_PRETRAIN_LEAVES and rt_w8f_shampoo_pretrain_leaves_b.o"
#endif
#if defined(ALIEN_ML_HAVE_GENERATED_PTX) && !defined(ALIEN_ML_HAVE_W2G_LEAVES)
#error "rt_cuda_pretrain.h requires -DALIEN_ML_HAVE_W2G_LEAVES and rt_w2g_pretrain_leaves.o when built with generated PTX"
#endif

#ifdef ALIEN_ML_HAVE_W2G_LEAVES
extern int64_t w2gp_as_f32_ok(int64_t bits);
extern int64_t w2gp_as_bytes_overlap(int64_t a0, int64_t ab, int64_t b0, int64_t bb);
extern int64_t w2gp_as_part_bytes(int64_t part_rows, int64_t sumsq_cap);
extern int64_t w2gp_as_epilogue(const uint8_t *name, int64_t nlen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_lt_gemm_validate(const uint8_t *args, int64_t alen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_ln_bwd_validate(const uint8_t *args, int64_t alen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_norm_bwd_validate(const uint8_t *args, int64_t alen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_xent_validate(const uint8_t *args, int64_t alen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_sumsq_validate(const uint8_t *xarg, int64_t xlen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_init_validate(const uint8_t *darg, int64_t dlen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_rope_table_validate(const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_copy_validate(const uint8_t *args, int64_t alen, int64_t n);
extern int64_t w2gp_as_norm_validate(int64_t dummy, int64_t p0, int64_t p1, int64_t p2);
extern int64_t w2gp_as_rope_gqa_validate(const uint8_t *args, int64_t alen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t w2gp_as_emb_hist_bounds(int64_t cur_u32, int64_t ebase, int64_t max_hist, int64_t need_pos);
extern int64_t w2gp_as_emb_validate(const uint8_t *args, int64_t alen, const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);

extern int64_t w8f_pt_classify_verb(const uint8_t *verb, int64_t vlen, int64_t ntoks, uint8_t *out, int64_t olen);
extern int64_t w8f_pt_part_manage(uint8_t *part, int64_t plen, uint8_t *gret, int64_t grlen, uint8_t *gret_uses,
                                  int64_t gulen, const uint8_t *cgraphs, int64_t cgl, const uint8_t *slive, int64_t sll,
                                  uint8_t *out_free, int64_t flen, uint8_t *io, int64_t iol);
extern int64_t w8f_pt_lt_cache_find(const uint8_t *ent, int64_t el, int64_t ne, int64_t st, const uint8_t *k, int64_t kl, uint8_t *o, int64_t ol);
extern int64_t w8f_pt_lt_tune_plan(const uint8_t *in, int64_t ilen);
extern int64_t w8f_pt_lt_best_score(const uint8_t *scores, int64_t slen, int64_t cnt);
extern int64_t w8f_pt_find_optim_state(const uint8_t *st, int64_t sl, int64_t n, int64_t strd, int64_t hoff, int64_t tgt);
extern int64_t w8f_pt_emb_hist_push_plan(const uint8_t *in, int64_t ilen, int64_t max_hist, int64_t rel_steps);
extern int64_t w8f_pt_launch_grid_plan(int64_t kind, int64_t a, int64_t b, int64_t cap, uint8_t *out, int64_t olen);

static inline int64_t w2gp_f64_bits(double v) {
    uint64_t u = 0;
    memcpy(&u, &v, sizeof(u));
    return (int64_t)u;
}
static bool rt_pt_parse_xf(RtState *st, char **toks, int n, XfArg *A, W2gPtArg *wargs, CUdeviceptr *ptrs,
                           char *errcode, char *errbuf, size_t errsz) {
    memset(A, 0, (size_t)n * sizeof(*A));
    for (int i = 0; i < n; ++i) {
        if (!rt_xf_arg(st, toks[i], &A[i], errcode, errbuf, errsz)) return false;
        if (ptrs) ptrs[i] = rt_xf_p(&A[i]);
        if (wargs) wargs[i] = (W2gPtArg){(uint64_t)A[i].ptr, A[i].avail, (int64_t)A[i].dt, A[i].present ? 1 : 0};
    }
    return true;
}
static bool w2gp_fail(int64_t rc, const char *verb, char *errcode, char *errbuf, size_t errsz) {
    const char *code = (rc == -1) ? "ERR_PARSE" : ((rc == -3) ? "ERR_DTYPE" : "ERR_INVALID_ARG");
    PT_ERR(code, "%s: validation failed (%d)", verb, (int)rc);
    return false;
}

#define RT_PT_F32_OK(v) (w2gp_as_f32_ok(w2gp_f64_bits(v)) != 0)
#define RT_PT_MAX_PART 32 /* > 15 user + default + comm streams, with STREAM_FREE churn reclaimed */
#define RT_PT_PART_COLS 8192u /* dw partial row width: max D of PT_NORM_BWD / deterministic PT_LN_BWD */

typedef struct {
    CUstream stream;
    CUdeviceptr ptr;   /* eager partials of this stream, never baked into a graph */
    CUdeviceptr gptr;  /* partials of every graph captured on this stream */
    RtGraphUses guses; /* captures that baked gptr in (C4 X-1) */
} RtPtPartEntry;

#define PT_LT_OFF(F, O) (offsetof(RtLtKey, F) == (O))
_Static_assert(sizeof(RtPtPartEntry) == 40 && offsetof(RtPtPartEntry, stream) == 0 &&
                   offsetof(RtPtPartEntry, ptr) == 8 && offsetof(RtPtPartEntry, gptr) == 16 &&
                   offsetof(RtPtPartEntry, guses) == 24 &&
                   sizeof(RtGraphUses) == 16 && offsetof(RtGraphUses, first) == 0 &&
                   offsetof(RtGraphUses, last) == 8 &&
                   sizeof(RtLtKey) == 48 && PT_LT_OFF(m, 0) && PT_LT_OFF(n, 4) && PT_LT_OFF(k, 8) &&
                   PT_LT_OFF(ta, 12) && PT_LT_OFF(tb, 16) && PT_LT_OFF(lda, 20) && PT_LT_OFF(ldb, 24) &&
                   PT_LT_OFF(ldc, 28) && PT_LT_OFF(dtype, 32) && PT_LT_OFF(ep, 36) && PT_LT_OFF(tf32, 40) &&
                   PT_LT_OFF(acc, 44) &&
                   sizeof(RtLtEntry) >= 56 && offsetof(RtLtEntry, used) == 0 && offsetof(RtLtEntry, key) == 8 &&
                   RT_MAX_CGRAPHS == 258 && sizeof(RtCudaGraph) <= 65535 &&
                   sizeof(((RtCudaGraph *)0)->in_use) == 1 && sizeof(((RtCudaGraph *)0)->cap_seq) == 8 &&
                   sizeof(CUdeviceptr) == 8 && sizeof(CUstream) == 8 &&
                   RT_PT_MAX_PART == 32 && RT_PT_PART_COLS == 8192u,
               "RtPretrain W8F ABI layout/constants mismatch");
#undef PT_LT_OFF

typedef struct {
    CUmodule mod;
    CUfunction fn_ln_bwd, fn_norm_export, fn_norm_dummy, fn_sumsq, fn_sumsq_part, fn_sumsq_fin, fn_init, fn_rope;
    CUfunction fn_norm_k[6], fn_rms_vec4_k24, fn_xent, fn_xent_smem, fn_xent_reduce, fn_dw_reduce;
    CUfunction fn_rope_gqa_fwd, fn_rope_gqa_bwd;
    CUfunction fn_emb_hist_push, fn_emb_hist_rebase, fn_emb_dedup_clear, fn_emb_dedup_mark;
    CUfunction fn_emb_lazy_catchup, fn_emb_lazy_step, fn_emb_lazy_flush;
    bool xent_smem_ok;
    /* Per-CTA dw partial rows of PT_NORM_BWD (part_rows x 2048 f32), one buffer per CUDA stream: a single
     * shared buffer let PT_NORM_BWD calls on two streams overwrite each other's partials (silently wrong dw).
     * Eager calls and captured graphs never share a buffer (C4 X-6): the driver can hand a destroyed stream's
     * CUstream to the next STREAM_CREATE, so a fresh stream found the dead stream's entry and its eager calls
     * raced replays of graphs captured there. ptr is eager-only; a capture promotes it to gptr. */
    RtPtPartEntry part[RT_PT_MAX_PART];
    int n_part;
    int part_rows;
    CUdeviceptr gretired[RT_PT_MAX_PART]; /* graph partials of entries handed to another stream */
    RtGraphUses gretired_uses[RT_PT_MAX_PART];
    int n_gretired;
    int sumsq_cap; /* per-stream deterministic PT_SUMSQ scratch: sumsq_cap f64 sums + sumsq_cap u32 flags */
} RtPretrainCtx;

/* Bytes of one stream's partial buffer: part_rows x RT_PT_PART_COLS f32 dw partials, then the deterministic
 * PT_SUMSQ scratch (sumsq_cap f64 partial sums + sumsq_cap u32 non-finite flags). Every user runs in stream
 * order on the buffer's own stream, so the regions never race (persist-asan C4 X-6 per-stream rule). */
static size_t rt_pt_part_bytes(const RtPretrainCtx *cx) {
    return (size_t)w2gp_as_part_bytes(cx->part_rows, cx->sumsq_cap);
}

static void rt_cuda_pretrain_teardown(void *vst) {
    RtState *st = (RtState *)vst;
    RtPretrainCtx *cx = (RtPretrainCtx *)st->cu.pretrain;
    if (!cx) return;
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    bool cu_ok = st->cu.loaded && !st->poisoned && !cap_blocked;
    for (int i = 0; i < cx->n_part; ++i) {
        if (cu_ok && cx->part[i].ptr && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(cx->part[i].ptr);
        if (cu_ok && cx->part[i].gptr && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(cx->part[i].gptr);
    }
    for (int i = 0; i < cx->n_gretired; ++i)
        if (cu_ok && cx->gretired[i] && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(cx->gretired[i]);
    if (cx->mod) {
        if (cu_ok && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(cx->mod);
        else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)cx->mod);
    }
    free(cx);
    st->cu.pretrain = NULL;
    st->cu.pretrain_teardown = NULL;
}

/* True while s can still queue work: the current, default or comm stream, or a STREAM_CREATE stream that
 * STREAM_FREE (which synchronizes before destroying) has not destroyed. */
static bool rt_pt_stream_live(const RtState *st, CUstream s) {
    const RtCudaStreamsState *ss = (const RtCudaStreamsState *)st->streams_state;
    if (!ss || s == st->cu.stream || s == ss->default_stream || rt_streams_is_comm(ss, s))
        return true;
    for (int i = 1; i < RT_MAX_STREAMS; ++i)
        if (ss->stream_used[i] && ss->streams[i] == s) return true;
    return false;
}

/* Outside capture: frees retired graph partials no live graph can replay into, and demotes an unreferenced
 * graph buffer back to eager use (or frees it when the stream already has an eager buffer). cuMemFree waits
 * for queued work; CGRAPH_FREE / LRU eviction synchronized every replay of a graph that is gone.
 *
 * The current stream's PT_NORM_BWD partial buffer. Eager calls get the stream's eager buffer, allocated on first
 * use (never during capture). A capture uses the stream's graph buffer, promoted from the eager buffer that
 * CGRAPH_BEGIN synchronized, so a stream must run one eager PT_NORM_BWD before capturing it there. Entries of
 * destroyed streams are handed to new streams; a graph buffer still referenced by a live graph is retired first
 * (C4 X-1: any live graph used to block reuse, so 31 stream cycles under one unrelated long-lived graph ended in
 * ERR_OOM for the rest of the session). */
static CUdeviceptr rt_pt_part(RtState *st, RtPretrainCtx *cx, char *errcode, char *errbuf, size_t errsz) {
    uint8_t slive[RT_PT_MAX_PART] = {0};
    if (!st->cu.is_capturing) {
        for (int i = 0; i < cx->n_part; ++i) slive[i] = rt_pt_stream_live(st, cx->part[i].stream) ? 1u : 0u;
    }
    int64_t cgm = (int64_t)((uint64_t)sizeof(RtCudaGraph) | ((uint64_t)offsetof(RtCudaGraph, in_use) << 16) |
                            ((uint64_t)offsetof(RtCudaGraph, cap_seq) << 32));
    CUdeviceptr to_free[RT_PT_MAX_PART * 2];
    W2gPtOut io = {cx->n_part, cx->n_gretired, (int64_t)(uintptr_t)st->cu.stream, st->cu.is_capturing ? 1 : 0, cgm, 0, 0, 0};
    int64_t act = w8f_pt_part_manage((uint8_t *)cx->part, (int64_t)sizeof(cx->part), (uint8_t *)cx->gretired,
                                     (int64_t)sizeof(cx->gretired), (uint8_t *)cx->gretired_uses,
                                     (int64_t)sizeof(cx->gretired_uses), (const uint8_t *)st->cgraphs,
                                     (int64_t)sizeof(st->cgraphs), slive, (int64_t)sizeof(slive),
                                     (uint8_t *)to_free, (int64_t)sizeof(to_free), (uint8_t *)&io, (int64_t)sizeof(io));
    if (act != -1 && act != -3) {
        cx->n_gretired = (int)io.v3;
        for (int64_t i = 0; i < io.v4; ++i) rt_cuda_free_quiesced(st, to_free[i]);
    }
    if (act == -1) {
        PT_ERR("ERR_CAPTURE", "PT_NORM_BWD/PT_LN_BWD/PT_SUMSQ: run one eagerly on this stream before CUDA Graph capture");
        return 0;
    }
    if (act < 0) {
        PT_ERR("ERR_OOM", "PT_NORM_BWD used on too many streams (max %d)", RT_PT_MAX_PART);
        return 0;
    }
    cx->n_part = (int)io.v2;
    int e = (int)io.v0;
    if (act == 1) {
        rt_cgraph_note_use(st, &cx->part[e].guses);
        return (CUdeviceptr)io.v1;
    }
    if (act == 2) return (CUdeviceptr)io.v1;
    CUdeviceptr p = 0;
    if (st->cu.cuMemAlloc_v2(&p, rt_pt_part_bytes(cx)) != CUDA_SUCCESS || !p) {
        PT_ERR("ERR_OOM", "pretrain dw partial buffer allocation failed");
        return 0;
    }
    cx->part[e].ptr = p;
    return p;
}

/* Loads the module once (never during capture: module loads are not capturable). */
static RtPretrainCtx *rt_pt_ctx(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.pretrain) return (RtPretrainCtx *)st->cu.pretrain;
    if (!st->is_cuda || !st->cu.loaded) {
        PT_ERR("ERR_NO_CUDA", "pretrain verbs require a CUDA session");
        return NULL;
    }
    if (st->cu.is_capturing) {
        PT_ERR("ERR_CAPTURE", "run PT_PREPARE (or one eager pretrain verb) before CUDA Graph capture");
        return NULL;
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    (void)rt_cuda_pretrain_teardown;
    PT_ERR("ERR_NO_CUDA", "pretrain built without generated PTX overlay");
    return NULL;
#else
    RtPretrainCtx *cx = (RtPretrainCtx *)calloc(1, sizeof(*cx));
    if (!cx) {
        PT_ERR("ERR_OOM", "pretrain ctx alloc failed");
        return NULL;
    }
    CUresult r = st->cu.cuModuleLoadDataEx(&cx->mod, RT_CUDA_PRETRAIN_PTX, 0, NULL, NULL);
    if (r != CUDA_SUCCESS || !cx->mod) {
        free(cx);
        PT_ERR("ERR_CUDA", "cuModuleLoadDataEx(pretrain) failed: %d", (int)r);
        return NULL;
    }
    static const char *const k_names[28] = {
        "alien_pt_ln_bwd",          "alien_pt_norm_export",      "alien_pt_norm_dummy",     "alien_pt_sumsq",
        "alien_pt_sumsq_part",      "alien_pt_sumsq_fin",        "alien_pt_init",           "alien_pt_rope_table",
        "alien_pt_norm_bwd_k4",     "alien_pt_norm_bwd_k8",      "alien_pt_norm_bwd_k16",   "alien_pt_norm_bwd_k24",
        "alien_pt_norm_bwd_k32",    "alien_pt_norm_bwd_k64",     "alien_pt_xent",           "alien_pt_xent_reduce",
        "alien_pt_dw_reduce",       "alien_pt_rms_bwd_vec4_k24", "alien_pt_xent_smem",      "alien_pt_rope_gqa_fwd_v4",
        "alien_pt_rope_gqa_bwd_v4", "alien_pt_emb_hist_push",    "alien_pt_emb_hist_rebase","alien_pt_emb_dedup_clear",
        "alien_pt_emb_dedup_mark",  "alien_pt_emb_lazy_catchup", "alien_pt_emb_lazy_step",  "alien_pt_emb_lazy_flush"};
    CUfunction *fns[28] = {
        &cx->fn_ln_bwd,         &cx->fn_norm_export,      &cx->fn_norm_dummy,      &cx->fn_sumsq,
        &cx->fn_sumsq_part,     &cx->fn_sumsq_fin,        &cx->fn_init,            &cx->fn_rope,
        &cx->fn_norm_k[0],      &cx->fn_norm_k[1],        &cx->fn_norm_k[2],       &cx->fn_norm_k[3],
        &cx->fn_norm_k[4],      &cx->fn_norm_k[5],        &cx->fn_xent,            &cx->fn_xent_reduce,
        &cx->fn_dw_reduce,      &cx->fn_rms_vec4_k24,     &cx->fn_xent_smem,       &cx->fn_rope_gqa_fwd,
        &cx->fn_rope_gqa_bwd,   &cx->fn_emb_hist_push,    &cx->fn_emb_hist_rebase, &cx->fn_emb_dedup_clear,
        &cx->fn_emb_dedup_mark, &cx->fn_emb_lazy_catchup, &cx->fn_emb_lazy_step,   &cx->fn_emb_lazy_flush};
    for (int i = 0; i < 28; ++i) {
        if (st->cu.cuModuleGetFunction(fns[i], cx->mod, k_names[i]) != CUDA_SUCCESS) {
            PT_ERR("ERR_CUDA", "cuModuleGetFunction(%s) failed", k_names[i]);
            goto ctx_fail;
        }
    }
    if (st->cu.cuFuncSetAttribute &&
        st->cu.cuFuncSetAttribute(cx->fn_xent_smem, 8 /* MAX_DYNAMIC_SHARED_SIZE_BYTES */, 131072) == CUDA_SUCCESS) {
        (void)st->cu.cuFuncSetAttribute(cx->fn_xent_smem, 9 /* PREFERRED_SHARED_MEMORY_CARVEOUT */, 100);
        cx->xent_smem_ok = true;
    }
    int sms = st->cu.xform_sm_count > 0 ? st->cu.xform_sm_count : 108;
    cx->part_rows = 2 * sms;
    cx->sumsq_cap = 4 * sms;
    /* The default stream's partial buffer is allocated up front, so PT_PREPARE keeps warming it for capture. */
    const RtCudaStreamsState *ss = (const RtCudaStreamsState *)st->streams_state;
    cx->part[0].stream = ss ? ss->default_stream : st->cu.stream;
    if (st->cu.cuMemAlloc_v2(&cx->part[0].ptr, rt_pt_part_bytes(cx)) != CUDA_SUCCESS) {
        PT_ERR("ERR_OOM", "pretrain partial buffer allocation failed");
        goto ctx_fail;
    }
    cx->n_part = 1;
    st->cu.pretrain = cx;
    st->cu.pretrain_teardown = rt_cuda_pretrain_teardown;
    /* Pre-create aux_stream + its cuBLASLt workspace on physical CUDA so PT_STREAM_FORK is graph-ready. */
    if (!st->cu.is_mock) {
        char aec[64] = {0}, aeb[160] = {0};
        if (rt_cu_aux_ensure(st, aec, aeb, sizeof(aeb))) {
            if (!st->cublaslt) (void)rt_cublaslt_init(st, aeb, sizeof(aeb));
            if (st->cublaslt) {
                CUstream saved = st->cu.stream;
                st->cu.stream = st->cu.aux_stream;
                (void)rt_lt_stream_ws(st, aec, aeb, sizeof(aeb));
                st->cu.stream = saved;
            }
        }
    }
    return cx;
ctx_fail:
    st->cu.cuModuleUnload(cx->mod);
    free(cx);
    return NULL;
#endif
}

static bool rt_pt_launch(RtState *st, CUfunction fn, unsigned gx, unsigned bx, unsigned smem, void **params,
                         const char *what, char *errcode, char *errbuf, size_t errsz) {
    CUresult r = st->cu.cuLaunchKernel(fn, gx, 1u, 1u, bx, 1u, 1u, smem, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
        PT_ERR("ERR_CUDA", "%s launch failed: %d", what, (int)r);
        return false;
    }
    st->cuda_launches++;
    return true;
}

/* Parses the PT_LT_GEMM epilogue name into the cuBLASLt epilogue value and its operand needs. */
static bool rt_pt_epilogue(const char *name, RtLtEpilogue *ep, bool *bias_in, bool *bias_out, bool *aux_in,
                           bool *aux_out) {
    W2gPtOut o = {0};
    if (!w2gp_as_epilogue((const uint8_t *)name, (int64_t)strlen(name), (uint8_t *)&o, (int64_t)sizeof(o)))
        return false;
    *ep = (RtLtEpilogue)(unsigned)o.v0;
    *bias_in = (o.v1 != 0);
    *bias_out = (o.v2 != 0);
    *aux_in = (o.v3 != 0);
    *aux_out = (o.v4 != 0);
    return true;
}

static inline RtSlot rt_pt_slot_view(RtDtype dt, size_t esz, bool present, CUdeviceptr ptr, int64_t n) {
    return (RtSlot){.in_use = present, .is_cuda = true, .dtype = dt, .dev_ptr = ptr,
                    .numel = n, .nbytes = (size_t)n * esz, .alloc_bytes = (size_t)n * esz};
}

static RtPretrainCtx *rt_pt_emb_validate_ctx(RtState *st, const W2gPtArg *wargs, size_t wbytes, const W2gPtIn *win,
                                             W2gPtOut *wout, const char *verb, char *errcode, char *errbuf,
                                             size_t errsz) {
    int64_t vrc = w2gp_as_emb_validate((const uint8_t *)wargs, (int64_t)wbytes, (const uint8_t *)win,
                                       (int64_t)sizeof(*win), (uint8_t *)wout, (int64_t)sizeof(*wout));
    if (vrc != 0) {
        (void)w2gp_fail(vrc, verb, errcode, errbuf, errsz);
        return NULL;
    }
    return rt_pt_ctx(st, errcode, errbuf, errsz);
}

/* Shared cuBLASLt matmul call for PT_LT_GEMM tuning & dispatch. */
static inline cublasStatus_t rt_pt_lt_mm(struct RtCublasLt *lt, const RtLtEntry *hit, float fa, float fb,
                                         const XfArg *ops, const RtLtStreamWs *sw, const RtLtAlgo *algo, size_t ws,
                                         CUstream stream) {
    void *out = (void *)(uintptr_t)ops[2].ptr;
    return lt->matmul(lt->handle, hit->op, &fa, (const void *)(uintptr_t)ops[1].ptr, hit->first,
                      (const void *)(uintptr_t)ops[0].ptr, hit->second, &fb, out, hit->out, out, hit->out,
                      algo, (void *)(uintptr_t)sw->workspace, ws, stream);
}

static cublasStatus_t rt_pt_lt_mm_rep(struct RtCublasLt *lt, const RtLtEntry *hit, float fa, const XfArg *ops,
                                      const RtLtStreamWs *sw, const RtLtHeuristic *c, int n, CUstream stream) {
    cublasStatus_t ts = CUBLAS_STATUS_SUCCESS;
    for (int i = 0; i < n && ts == CUBLAS_STATUS_SUCCESS; ++i)
        ts = rt_pt_lt_mm(lt, hit, fa, 0.0f, ops, sw, &c->algo, c->workspace_size, stream);
    return ts;
}

/* PT_LT_GEMM ep A B D M N K ta tb alpha beta bias aux */
static bool rt_pt_lt_gemm(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    RtLtKey key;
    memset(&key, 0, sizeof(key));
    bool bias_in = false, bias_out = false, aux_in = false, aux_out = false;
    if (!rt_pt_epilogue(toks[3], &key.ep, &bias_in, &bias_out, &aux_in, &aux_out)) {
        PT_ERR("ERR_PARSE", "PT_LT_GEMM: unknown epilogue '%s'", toks[3]);
        return false;
    }
    char *xf_toks[5] = {toks[4], toks[5], toks[6], toks[14], toks[15]};
    XfArg ops[5];
    W2gPtArg wargs[5];
    if (!rt_pt_parse_xf(st, xf_toks, 5, ops, wargs, NULL, errcode, errbuf, errsz)) return false;
    double alpha = 0.0, beta = 0.0;
    if (!rt_xf_int(toks[7], 1, XF_MAX_DIM, &key.m) || !rt_xf_int(toks[8], 1, XF_MAX_DIM, &key.n) ||
        !rt_xf_int(toks[9], 1, XF_MAX_DIM, &key.k) || !rt_xf_int(toks[10], 0, 1, &key.ta) ||
        !rt_xf_int(toks[11], 0, 1, &key.tb) || !rt_xf_f64(toks[12], &alpha) || !rt_xf_f64(toks[13], &beta) ||
        !RT_PT_F32_OK(alpha) || !RT_PT_F32_OK(beta)) {
        PT_ERR("ERR_PARSE", "PT_LT_GEMM: bad M/N/K/ta/tb/alpha/beta");
        return false;
    }
    if (!st->is_cuda || !st->cu.loaded || st->cu.is_mock) {
        PT_ERR("ERR_UNSUPPORTED", "PT_LT_GEMM requires a physical CUDA backend");
        return false;
    }
    W2gPtIn win = {key.m, key.n, key.k, key.ta, key.tb, w2gp_f64_bits(alpha), w2gp_f64_bits(beta),
                   (int64_t)(unsigned)key.ep, bias_in ? 1 : 0, bias_out ? 1 : 0, aux_in ? 1 : 0, aux_out ? 1 : 0};
    W2gPtOut wout = {0};
    int64_t vrc = w2gp_as_lt_gemm_validate((const uint8_t *)wargs, (int64_t)sizeof(wargs),
                                           (const uint8_t *)&win, (int64_t)sizeof(win),
                                           (uint8_t *)&wout, (int64_t)sizeof(wout));
    if (vrc != 0) return w2gp_fail(vrc, "PT_LT_GEMM", errcode, errbuf, errsz);
    key.dtype = (RtDtype)wout.v0;
    int64_t mk = wout.v1, kn = wout.v2, aux_ld = wout.v4, aux_len = wout.v5;
    if (!st->cublaslt && !st->cu.is_capturing && !rt_cublaslt_init(st, errbuf, errsz)) {
        if (errcode) strcpy(errcode, "ERR_CUDA");
        return false;
    }
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt) {
        PT_ERR("ERR_CAPTURE", "cuBLASLt is not initialized; run PT_LT_GEMM once before CUDA Graph capture");
        return false;
    }
    /* Slot views of the token pointers for the S6 helpers (with full dtype/numel metadata). */
    size_t esz = rt_dtype_size(key.dtype);
    RtSlot va = rt_pt_slot_view(key.dtype, esz, true, ops[0].ptr, mk);
    RtSlot vb = rt_pt_slot_view(key.dtype, esz, true, ops[1].ptr, kn);
    RtSlot vbias = rt_pt_slot_view(key.dtype, esz, ops[3].present, ops[3].ptr, key.n);
    RtSlot vaux = rt_pt_slot_view(key.dtype, esz, ops[4].present, ops[4].ptr, aux_len);
    RtSlot *pbias = ops[3].present ? &vbias : NULL, *paux = ops[4].present ? &vaux : NULL;
    key = rt_lt_packed_defaults(key);
    W2gPtOut co = {-1, -1, 0, 0, 0, 0, 0, 0};
    if (w8f_pt_lt_cache_find((const uint8_t *)lt->entries, (int64_t)sizeof(lt->entries), RT_LT_CACHE_SIZE,
                             (int64_t)sizeof(lt->entries[0]), (const uint8_t *)&key, (int64_t)sizeof(key),
                             (uint8_t *)&co, (int64_t)sizeof(co)) != 0 ||
        co.v1 < 0 || co.v1 >= RT_LT_CACHE_SIZE) {
        PT_ERR("ERR_INTERNAL", "PT_LT_GEMM: cuBLASLt cache lookup failed");
        return false;
    }
    RtLtEntry *hit = (co.v0 >= 0 && co.v0 < RT_LT_CACHE_SIZE) ? &lt->entries[co.v0] : NULL;
    RtLtEntry *oldest = &lt->entries[co.v1];
    if (!hit && st->cu.is_capturing) {
        PT_ERR("ERR_CAPTURE", "PT_LT_GEMM shape is cold; run it once before CUDA Graph capture");
        return false;
    }
    /* Split-K partials and the autotuner's trial outputs live in the current stream's cuBLASLt workspace
     * (persist-asan C2 per-stream RtLtStreamWs): one workspace shared by every stream let PT_LT_GEMMs on two
     * S11 streams (or one racing an LT_GEMM) add up each other's partial sums. */
    RtLtStreamWs *sw = rt_lt_stream_ws(st, errcode, errbuf, errsz);
    if (!sw) return false;
    if (!hit) {
        const RtSlot *heur_only = rt_lt_should_tune_now(st, false) ? NULL : &va;
        if (!rt_lt_entry_prepare_ex(st, sw, oldest, key, &va, &vb, heur_only, pbias, paux, aux_ld,
                                    errcode, errbuf, errsz))
            return false;
        hit = oldest;
        if (!hit->tune_done) hit->hot_calls = 1;
    } else if (!rt_lt_maybe_tune_hot(st, sw, hit, false, &va, &vb, NULL, pbias, paux, errcode, errbuf, errsz)) {
        return false;
    }
    /* Zero-extra-VRAM in-place autotuning for beta == 0 forward shapes (covers > 128 MiB outputs like lm_head). */
    int64_t tfl = (hit->tune_done ? 1 : 0) | (st->cu.is_capturing ? 2 : 0) | (rt_lt_ep_forward(key.ep) ? 4 : 0) |
                  (st->cu.has_batch_events ? 8 : 0) | (rt_sym_gemm_no_stall_cache(st) ? 16 : 0);
    W2gPtOut tin = {tfl, w2gp_f64_bits(beta), key.m, key.n, key.k, 0, 0, 0};
    int64_t nreps64 = w8f_pt_lt_tune_plan((const uint8_t *)&tin, (int64_t)sizeof(tin));
    if (nreps64 > 0) {
        hit->tune_done = true;
        if (st->cu.aux_forked && st->cu.cuStreamSynchronize) {
            if (st->cu.aux_saved_stream) (void)st->cu.cuStreamSynchronize(st->cu.aux_saved_stream);
            if (st->cu.aux_stream) (void)st->cu.cuStreamSynchronize(st->cu.aux_stream);
        }
        if (rt_lt_bind_aux(lt, hit->op, pbias, paux) == CUBLAS_STATUS_SUCCESS) {
            RtLtHeuristic cands[RT_LT_PREPARE_CANDIDATES];
            int cnt = 0;
            if (rt_lt_heuristics(lt, hit, cands, RT_LT_PREPARE_CANDIDATES, &cnt) == CUBLAS_STATUS_SUCCESS && cnt > 1) {
                float score[RT_LT_PREPARE_CANDIDATES];
                const float fa_t = (float)alpha;
                for (int ci = 0; ci < cnt; ++ci) score[ci] = INFINITY;
                for (int ci = 0; ci < cnt; ++ci) {
                    if (cands[ci].state != CUBLAS_STATUS_SUCCESS || cands[ci].workspace_size > RT_LT_WORKSPACE_BYTES)
                        continue;
                    (void)rt_pt_lt_mm_rep(lt, hit, fa_t, ops, sw, &cands[ci], 6, st->cu.stream);
                    (void)st->cu.cuStreamSynchronize(st->cu.stream);
                    break;
                }
                const int nreps = (int)nreps64;
                for (int pass = 0; pass < 2; ++pass) {
                    for (int k = 0; k < cnt; ++k) {
                        int ci = pass == 0 ? k : (cnt - 1 - k);
                        if (cands[ci].state != CUBLAS_STATUS_SUCCESS || cands[ci].workspace_size > RT_LT_WORKSPACE_BYTES)
                            continue;
                        if (pass == 1 && !isfinite(score[ci])) continue;
                        cublasStatus_t ts = rt_pt_lt_mm_rep(lt, hit, fa_t, ops, sw, &cands[ci], 3, st->cu.stream);
                        float ms = INFINITY;
                        if (ts == CUBLAS_STATUS_SUCCESS &&
                            st->cu.cuEventRecord(st->cu.ev_start, st->cu.stream) == CUDA_SUCCESS &&
                            rt_pt_lt_mm_rep(lt, hit, fa_t, ops, sw, &cands[ci], nreps, st->cu.stream) == CUBLAS_STATUS_SUCCESS &&
                            st->cu.cuEventRecord(st->cu.ev_stop, st->cu.stream) == CUDA_SUCCESS &&
                            st->cu.cuEventSynchronize(st->cu.ev_stop) == CUDA_SUCCESS) {
                            (void)st->cu.cuEventElapsedTime(&ms, st->cu.ev_start, st->cu.ev_stop);
                        }
                        score[ci] = isfinite(ms) ? (pass == 0 ? ms : score[ci] + ms) : INFINITY;
                    }
                }
                int64_t best = w8f_pt_lt_best_score((const uint8_t *)score, (int64_t)sizeof(score), cnt);
                if (best >= 0) {
                    hit->algo = cands[best].algo;
                    hit->workspace_size = cands[best].workspace_size;
                    rt_lt_cache_no_workspace(lt, hit, cands, 0, cnt);
                }
            }
        }
    }
    hit->used = ++lt->clock;
    cublasStatus_t status = rt_lt_bind_aux(lt, hit->op, pbias, paux);
    if (status == CUBLAS_STATUS_SUCCESS) {
        status = rt_pt_lt_mm(lt, hit, (float)alpha, (float)beta, ops, sw, &hit->algo, hit->workspace_size, st->cu.stream);
    }
    if (status != CUBLAS_STATUS_SUCCESS) {
        PT_ERR("ERR_CUDA", "PT_LT_GEMM cublasLtMatmul failed: status=%d", (int)status);
        return false;
    }
    st->cublas_calls++;
    return true;
}

static bool rt_pt_need_toks(int ntoks, int want, const char *verb, char *errcode, char *errbuf, size_t errsz) {
    if (ntoks >= want) return true;
    PT_ERR("ERR_PARSE", "%s expects %d tokens", verb, want);
    return false;
}

/* PT_LN_BWD dy x w dres dx dx2 dw M D eps accum_dw */
static bool rt_pt_ln_bwd(RtState *st, char **toks, int ntoks, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_pt_need_toks(ntoks, 14, "PT_LN_BWD", errcode, errbuf, errsz)) return false;
    XfArg A[7];
    W2gPtArg wargs[7];
    CUdeviceptr p[7];
    if (!rt_pt_parse_xf(st, toks + 3, 7, A, wargs, p, errcode, errbuf, errsz)) return false;
    int M = 0, D = 0, accum = 0;
    double eps = 0.0;
    if (!rt_xf_int(toks[10], 1, XF_MAX_DIM, &M) || !rt_xf_int(toks[11], 1, 8192, &D) ||
        !rt_xf_f64(toks[12], &eps) || !rt_xf_int(toks[13], 0, 1, &accum)) {
        PT_ERR("ERR_PARSE", "PT_LN_BWD: bad M/D (D <= 8192)/eps/accum");
        return false;
    }
    const RtPretrainCtx *cx0 = (const RtPretrainCtx *)st->cu.pretrain;
    int part_cap = cx0 ? cx0->part_rows : 2 * (st->cu.xform_sm_count > 0 ? st->cu.xform_sm_count : 108);
    W2gPtIn win = {M, D, w2gp_f64_bits(eps), accum, st->deterministic ? 1 : 0, part_cap, 0, 0, 0, 0, 0, 0};
    W2gPtOut wout = {0}, go = {0};
    int64_t vrc = w2gp_as_ln_bwd_validate((const uint8_t *)wargs, (int64_t)sizeof(wargs),
                                          (const uint8_t *)&win, (int64_t)sizeof(win),
                                          (uint8_t *)&wout, (int64_t)sizeof(wout));
    if (vrc != 0) return w2gp_fail(vrc, "PT_LN_BWD", errcode, errbuf, errsz);
    RtPretrainCtx *cx = rt_pt_ctx(st, errcode, errbuf, errsz);
    if (!cx) return false;
    const bool det_dw = (wout.v3 != 0);
    CUdeviceptr det_part = 0;
    if (det_dw && !(det_part = rt_pt_part(st, cx, errcode, errbuf, errsz))) return false;
    if (A[6].present && !accum && !rt_xf_memset0(st, &A[6], D, errcode, errbuf, errsz)) return false;
    if (w8f_pt_launch_grid_plan(0, wout.v1, D, cx->part_rows, (uint8_t *)&go, (int64_t)sizeof(go)) != 0) {
        PT_ERR("ERR_INVALID_ARG", "PT_LN_BWD: launch grid overflow");
        return false;
    }
    int flags = (int)wout.v0, gx_i = (int)go.v0;
    float feps = (float)eps;
    CUdeviceptr dw_arg = det_dw ? det_part : p[6];
    void *params[11] = {&p[0], &p[1], &p[2], &p[3], &p[4], &p[5], &dw_arg, &M, &D, &feps, &flags};
    if (!rt_pt_launch(st, cx->fn_ln_bwd, (unsigned)gx_i, 256u, (unsigned)wout.v2, params, "PT_LN_BWD", errcode, errbuf, errsz))
        return false;
    if (!det_dw) return true;
    void *rparams[4] = {&dw_arg, &gx_i, &D, &p[6]};
    return rt_pt_launch(st, cx->fn_dw_reduce, (unsigned)go.v1, 256u, 0u, rparams, "PT_LN_BWD dw reduce", errcode,
                        errbuf, errsz);
}

/* Resolves a raw slot handle that must be a CUDA slot of dtype dt with at least n elements. */
static RtSlot *rt_pt_slot(RtState *st, const char *tok, RtDtype dt, int64_t n, const char *name,
                          char *errcode, char *errbuf, size_t errsz) {
    uint64_t h = 0;
    if (!rt_parse_u64(tok, &h)) {
        PT_ERR("ERR_PARSE", "%s: bad handle '%s'", name, tok);
        return NULL;
    }
    RtSlot *s = rt_lookup_handle(st, h);
    if (!s || !s->is_cuda || !s->dev_ptr || s->dtype != dt || s->numel < n) {
        PT_ERR("ERR_INVALID_ARG", "%s: needs a live CUDA slot of dtype %d with >= %" PRId64 " elements", name, (int)dt, n);
        return NULL;
    }
    return s;
}

/* PT_NORM_EXPORT state out | PT_NORM_DUMMY in sub z */
static bool rt_pt_norm(RtState *st, bool dummy, char **toks, char *errcode, char *errbuf, size_t errsz) {
    RtPretrainCtx *cx = rt_pt_ctx(st, errcode, errbuf, errsz);
    if (!cx) return false;
    if (!dummy) {
        uint64_t sh = 0;
        RtSlot *state = (rt_parse_u64(toks[3], &sh) ? rt_lookup_any(st, sh) : NULL);
        if (!state || !state->is_cuda || !state->dev_ptr || state->dtype != DT_F32 || state->numel < 64) {
            PT_ERR("ERR_INVALID_ARG", "state: needs a live CUDA f32[>=64] slot");
            return false;
        }
        RtSlot *out = rt_pt_slot(st, toks[4], DT_F64, 2, "out", errcode, errbuf, errsz);
        if (!out) return false;
        if (w2gp_as_norm_validate(0, (int64_t)state->dev_ptr, (int64_t)out->dev_ptr, 0) != 0) {
            PT_ERR("ERR_INVALID_ARG", "PT_NORM_EXPORT: state misaligned or aliases out");
            return false;
        }
        /* Only a registered S9 state with NO_FINALIZE partials pending may be exported; the finalizing
         * GRAD_NORM over the one-element z list then closes the norm round. */
        RtOptimCtx *ocx = (RtOptimCtx *)st->cu.optim_ctx;
        int64_t ri = ocx ? w8f_pt_find_optim_state((const uint8_t *)ocx->states, (int64_t)sizeof(ocx->states),
                                                   RT_OPTIM_MAX_STATES, (int64_t)sizeof(ocx->states[0]),
                                                   (int64_t)offsetof(RtOptimStateReg, h), (int64_t)sh)
                         : -1;
        RtOptimStateReg *reg = ri >= 0 ? &ocx->states[ri] : NULL;
        if (!rt_optim_cgraph_norm_pending(st, reg, false, errcode, errbuf, errsz)) return false;
        CUdeviceptr ps = state->dev_ptr, po = out->dev_ptr;
        void *params[2] = {&ps, &po};
        if (!rt_pt_launch(st, cx->fn_norm_export, 1u, 32u, 0u, params, "PT_NORM_EXPORT", errcode, errbuf, errsz))
            return false;
        return rt_optim_cgraph_norm_pending(st, reg, true, errcode, errbuf, errsz);
    }
    RtSlot *in = rt_pt_slot(st, toks[3], DT_F64, 2, "in", errcode, errbuf, errsz);
    if (!in) return false;
    RtSlot *sub = NULL;
    if (strcmp(toks[4], "0") != 0 && !(sub = rt_pt_slot(st, toks[4], DT_F64, 2, "sub", errcode, errbuf, errsz)))
        return false;
    RtSlot *z = rt_pt_slot(st, toks[5], DT_F32, 1, "z", errcode, errbuf, errsz);
    if (!z) return false;
    if (w2gp_as_norm_validate(1, (int64_t)in->dev_ptr, sub ? (int64_t)sub->dev_ptr : 0, (int64_t)z->dev_ptr) != 0) {
        PT_ERR("ERR_INVALID_ARG", "PT_NORM_DUMMY: z overlaps input");
        return false;
    }
    CUdeviceptr pi = in->dev_ptr, psub = sub ? sub->dev_ptr : (CUdeviceptr)0, pz = z->dev_ptr;
    void *params[3] = {&pi, &psub, &pz};
    return rt_pt_launch(st, cx->fn_norm_dummy, 1u, 32u, 0u, params, "PT_NORM_DUMMY", errcode, errbuf, errsz);
}

/* PT_SUMSQ x n buf */
static bool rt_pt_sumsq(RtState *st, char **toks, int ntoks, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_pt_need_toks(ntoks, 6, "PT_SUMSQ", errcode, errbuf, errsz)) return false;
    XfArg x;
    W2gPtArg wx;
    int64_t n = 0;
    if (!rt_pt_parse_xf(st, toks + 3, 1, &x, &wx, NULL, errcode, errbuf, errsz)) return false;
    if (!rt_parse_i64(toks[4], &n) || n < 0) {
        PT_ERR("ERR_PARSE", "PT_SUMSQ: bad n");
        return false;
    }
    RtSlot *buf = rt_pt_slot(st, toks[5], DT_F64, 2, "buf", errcode, errbuf, errsz);
    if (!buf) return false;
    const RtPretrainCtx *cx0 = (const RtPretrainCtx *)st->cu.pretrain;
    int sq_cap = cx0 ? cx0->sumsq_cap : 4 * (st->cu.xform_sm_count > 0 ? st->cu.xform_sm_count : 108);
    W2gPtIn win = {n, (int64_t)buf->dev_ptr, sq_cap, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    W2gPtOut wout = {0}, go = {0};
    int64_t vrc = w2gp_as_sumsq_validate((const uint8_t *)&wx, (int64_t)sizeof(wx),
                                         (const uint8_t *)&win, (int64_t)sizeof(win),
                                         (uint8_t *)&wout, (int64_t)sizeof(wout));
    if (vrc != 0) return w2gp_fail(vrc, "PT_SUMSQ", errcode, errbuf, errsz);
    RtPretrainCtx *cx = rt_pt_ctx(st, errcode, errbuf, errsz);
    if (!cx) return false;
    if (n == 0) return true;
    if (w8f_pt_launch_grid_plan(1, wout.v1, cx->part_rows, cx->sumsq_cap, (uint8_t *)&go, (int64_t)sizeof(go)) != 0) {
        PT_ERR("ERR_INVALID_ARG", "PT_SUMSQ: launch grid/scratch overflow");
        return false;
    }
    CUdeviceptr px = x.ptr, pb = buf->dev_ptr;
    int bf = (int)wout.v0, gx_i = (int)go.v0;
    long long nn = (long long)n;
    if (st->deterministic) {
        CUdeviceptr part = rt_pt_part(st, cx, errcode, errbuf, errsz);
        if (!part) return false;
        CUdeviceptr psum = part + (CUdeviceptr)go.v1, pbad = part + (CUdeviceptr)go.v2;
        void *pparams[5] = {&px, &nn, &bf, &psum, &pbad};
        if (!rt_pt_launch(st, cx->fn_sumsq_part, (unsigned)gx_i, 256u, 0u, pparams, "PT_SUMSQ part", errcode, errbuf, errsz))
            return false;
        void *fparams[4] = {&psum, &pbad, &gx_i, &pb};
        return rt_pt_launch(st, cx->fn_sumsq_fin, 1u, 32u, 0u, fparams, "PT_SUMSQ fin", errcode, errbuf, errsz);
    }
    void *params[4] = {&px, &nn, &bf, &pb};
    return rt_pt_launch(st, cx->fn_sumsq, (unsigned)gx_i, 256u, 0u, params, "PT_SUMSQ", errcode, errbuf, errsz);
}

/* PT_INIT dst R C ld row_off col_off gcols seed scale bias */
static bool rt_pt_init(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    XfArg d;
    W2gPtArg wd;
    if (!rt_pt_parse_xf(st, toks + 3, 1, &d, &wd, NULL, errcode, errbuf, errsz)) return false;
    int64_t R = 0, C = 0, ld = 0, ro = 0, co = 0, gc = 0;
    uint64_t seed = 0;
    double scale = 0.0, bias = 0.0;
    if (!rt_parse_i64(toks[4], &R) || !rt_parse_i64(toks[5], &C) || !rt_parse_i64(toks[6], &ld) ||
        !rt_parse_i64(toks[7], &ro) || !rt_parse_i64(toks[8], &co) || !rt_parse_i64(toks[9], &gc) ||
        !rt_parse_u64(toks[10], &seed) || !rt_xf_f64(toks[11], &scale) || !rt_xf_f64(toks[12], &bias)) {
        PT_ERR("ERR_PARSE", "PT_INIT: bad R/C/ld/row_off/col_off/gcols/seed/scale/bias");
        return false;
    }
    W2gPtIn win = {R, C, ld, ro, co, gc, w2gp_f64_bits(scale), w2gp_f64_bits(bias), st->cu.xform_sm_count, 0, 0, 0};
    W2gPtOut wout = {0};
    int64_t vrc = w2gp_as_init_validate((const uint8_t *)&wd, (int64_t)sizeof(wd),
                                        (const uint8_t *)&win, (int64_t)sizeof(win),
                                        (uint8_t *)&wout, (int64_t)sizeof(wout));
    if (vrc != 0) return w2gp_fail(vrc, "PT_INIT", errcode, errbuf, errsz);
    RtPretrainCtx *cx = rt_pt_ctx(st, errcode, errbuf, errsz);
    if (!cx) return false;
    if (wout.v0 == 0) return true;
    CUdeviceptr pd = d.ptr;
    long long r_ = (long long)R, c_ = (long long)C, ld_ = (long long)ld, ro_ = (long long)ro, co_ = (long long)co,
              gc_ = (long long)gc;
    unsigned long long seed_ = (unsigned long long)seed;
    float fs = (float)scale, fb = (float)bias;
    int flags = (int)wout.v2;
    void *params[11] = {&pd, &r_, &c_, &ld_, &ro_, &co_, &gc_, &seed_, &fs, &fb, &flags};
    return rt_pt_launch(st, cx->fn_init, (unsigned)wout.v1, 256u, 0u, params, "PT_INIT", errcode, errbuf, errsz);
}

/* PT_ROPE_TABLE cos sin P half theta (cos/sin: f32 slots of >= P*half elements) */
static bool rt_pt_rope_table(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    int P = 0, half = 0;
    double theta = 0.0;
    if (!rt_xf_int(toks[5], 1, 1 << 20, &P) || !rt_xf_int(toks[6], 1, 4096, &half) || !rt_xf_f64(toks[7], &theta)) {
        PT_ERR("ERR_PARSE", "PT_ROPE_TABLE: bad P/half/theta");
        return false;
    }
    W2gPtIn win = {P, half, w2gp_f64_bits(theta), 0, 0, 0, 0, 0, 0, 0, 0, 0};
    W2gPtOut wout = {0};
    int64_t vrc = w2gp_as_rope_table_validate((const uint8_t *)&win, (int64_t)sizeof(win),
                                              (uint8_t *)&wout, (int64_t)sizeof(wout));
    if (vrc != 0) return w2gp_fail(vrc, "PT_ROPE_TABLE", errcode, errbuf, errsz);
    RtSlot *c = rt_pt_slot(st, toks[3], DT_F32, wout.v0, "cos", errcode, errbuf, errsz);
    RtSlot *sn = c ? rt_pt_slot(st, toks[4], DT_F32, wout.v0, "sin", errcode, errbuf, errsz) : NULL;
    if (!sn) return false;
    win.p3 = (int64_t)c->dev_ptr;
    win.p4 = (int64_t)sn->dev_ptr;
    if (c == sn || w2gp_as_rope_table_validate((const uint8_t *)&win, (int64_t)sizeof(win),
                                               (uint8_t *)&wout, (int64_t)sizeof(wout)) != 0) {
        PT_ERR("ERR_INVALID_ARG", "PT_ROPE_TABLE: cos and sin alias");
        return false;
    }
    RtPretrainCtx *cx = rt_pt_ctx(st, errcode, errbuf, errsz);
    if (!cx) return false;
    CUdeviceptr pc = c->dev_ptr, ps = sn->dev_ptr;
    float ft = (float)theta;
    void *params[5] = {&pc, &ps, &P, &half, &ft};
    return rt_pt_launch(st, cx->fn_rope, (unsigned)wout.v1, 256u, 0u, params, "PT_ROPE_TABLE", errcode, errbuf, errsz);
}

/* PT_COPY dst src n: stream-ordered copy of n elements between token views of one dtype. */
static bool rt_pt_copy(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    XfArg ops[2];
    W2gPtArg wargs[2];
    int64_t n = 0;
    if (!rt_pt_parse_xf(st, toks + 3, 2, ops, wargs, NULL, errcode, errbuf, errsz)) return false;
    if (!rt_parse_i64(toks[5], &n) || n < 0) {
        PT_ERR("ERR_PARSE", "PT_COPY: bad n");
        return false;
    }
    int64_t vrc = w2gp_as_copy_validate((const uint8_t *)wargs, (int64_t)sizeof(wargs), n);
    if (vrc != 0) return w2gp_fail(vrc, "PT_COPY", errcode, errbuf, errsz);
    if (n == 0) return true;
    CUresult r = st->cu.cuMemcpyDtoDAsync_v2(ops[0].ptr, ops[1].ptr, (size_t)n * rt_dtype_size(ops[0].dt), st->cu.stream);
    if (r != CUDA_SUCCESS) {
        PT_ERR("ERR_CUDA", "PT_COPY cuMemcpyDtoDAsync failed: %d", (int)r);
        return false;
    }
    return true;
}

/* PT_NORM_BWD mode dy x w inv dres dx dx2 dw M D eps accum_dw  (mode ln | rms; D <= 2048; inv optional f32 [M]) */
static bool rt_pt_norm_bwd(RtState *st, char **toks, int ntoks, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_pt_need_toks(ntoks, 16, "PT_NORM_BWD", errcode, errbuf, errsz)) return false;
    int rms = 0;
    if (strcmp(toks[3], "rms") == 0) rms = 1;
    else if (strcmp(toks[3], "ln") != 0) {
        PT_ERR("ERR_PARSE", "PT_NORM_BWD: mode must be ln or rms");
        return false;
    }
    XfArg A[8];
    W2gPtArg wargs[8];
    CUdeviceptr p[8];
    if (!rt_pt_parse_xf(st, toks + 4, 8, A, wargs, p, errcode, errbuf, errsz)) return false;
    int M = 0, D = 0, accum = 0;
    double eps = 0.0;
    if (!rt_xf_int(toks[12], 1, XF_MAX_DIM, &M) || !rt_xf_int(toks[13], 1, 2048, &D) ||
        !rt_xf_f64(toks[14], &eps) || !rt_xf_int(toks[15], 0, 1, &accum)) {
        PT_ERR("ERR_PARSE", "PT_NORM_BWD: bad M/D (D <= 2048)/eps/accum");
        return false;
    }
    const RtPretrainCtx *cx0 = (const RtPretrainCtx *)st->cu.pretrain;
    int part_cap = cx0 ? cx0->part_rows : 2 * (st->cu.xform_sm_count > 0 ? st->cu.xform_sm_count : 108);
    W2gPtIn win = {rms, M, D, w2gp_f64_bits(eps), accum, part_cap, 0, 0, 0, 0, 0, 0};
    W2gPtOut wout = {0}, go = {0};
    int64_t vrc = w2gp_as_norm_bwd_validate((const uint8_t *)wargs, (int64_t)sizeof(wargs),
                                            (const uint8_t *)&win, (int64_t)sizeof(win),
                                            (uint8_t *)&wout, (int64_t)sizeof(wout));
    if (vrc != 0) return w2gp_fail(vrc, "PT_NORM_BWD", errcode, errbuf, errsz);
    RtPretrainCtx *cx = rt_pt_ctx(st, errcode, errbuf, errsz);
    if (!cx) return false;
    CUdeviceptr part = rt_pt_part(st, cx, errcode, errbuf, errsz);
    if (!part) return false;
    if (A[7].present && !accum && !rt_xf_memset0(st, &A[7], D, errcode, errbuf, errsz)) return false;
    if (w8f_pt_launch_grid_plan(0, wout.v1, D, cx->part_rows, (uint8_t *)&go, (int64_t)sizeof(go)) != 0) {
        PT_ERR("ERR_INVALID_ARG", "PT_NORM_BWD: launch grid overflow");
        return false;
    }
    int flags = (int)wout.v0, gx = (int)go.v0;
    float feps = (float)eps;
    void *params[12] = {&p[0], &p[1], &p[2], &p[3], &p[4], &p[5], &p[6], &part, &M, &D, &feps, &flags};
    CUfunction nfn = (wout.v3 != 0) ? cx->fn_rms_vec4_k24 : cx->fn_norm_k[wout.v2];
    if (!rt_pt_launch(st, nfn, (unsigned)gx, 256u, (unsigned)wout.v4, params, "PT_NORM_BWD", errcode, errbuf, errsz))
        return false;
    if (!A[7].present) return true;
    void *rparams[4] = {&part, &gx, &D, &p[7]};
    return rt_pt_launch(st, cx->fn_dw_reduce, (unsigned)go.v1, 256u, 0u, rparams, "PT_NORM_BWD dw reduce", errcode,
                        errbuf, errsz);
}

/* PT_XENT logits tgt dlogits nll loss N V scale  (dlogits optional, may alias logits exactly) */
static bool rt_pt_xent(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    XfArg A[5];
    W2gPtArg wargs[5];
    CUdeviceptr p[5];
    if (!rt_pt_parse_xf(st, toks + 3, 5, A, wargs, p, errcode, errbuf, errsz)) return false;
    int N = 0, V = 0;
    double scale = 0.0;
    if (!rt_xf_int(toks[8], 1, XF_MAX_DIM, &N) || !rt_xf_int(toks[9], 1, XF_MAX_DIM, &V) || !rt_xf_f64(toks[10], &scale)) {
        PT_ERR("ERR_PARSE", "PT_XENT: bad N/V/scale");
        return false;
    }
    W2gPtIn win = {N, V, w2gp_f64_bits(scale), 1, 0, 0, 0, 0, 0, 0, 0, 0};
    W2gPtOut wout = {0};
    int64_t vrc = w2gp_as_xent_validate((const uint8_t *)wargs, (int64_t)sizeof(wargs),
                                        (const uint8_t *)&win, (int64_t)sizeof(win),
                                        (uint8_t *)&wout, (int64_t)sizeof(wout));
    if (vrc != 0) return w2gp_fail(vrc, "PT_XENT", errcode, errbuf, errsz);
    RtPretrainCtx *cx = rt_pt_ctx(st, errcode, errbuf, errsz);
    if (!cx) return false;
    int flags = (int)wout.v0;
    float fs = (float)scale;
    void *params[8] = {&p[0], &p[1], &p[2], &p[3], &N, &V, &fs, &flags};
    bool use_smem = cx->xent_smem_ok && (wout.v1 != 0);
    if (!rt_pt_launch(st, use_smem ? cx->fn_xent_smem : cx->fn_xent, (unsigned)N, 512u,
                      use_smem ? (unsigned)wout.v2 : 0u, params, "PT_XENT", errcode, errbuf, errsz))
        return false;
    void *rparams[3] = {&p[3], &p[4], &N};
    return rt_pt_launch(st, cx->fn_xent_reduce, 1u, 256u, 0u, rparams, "PT_XENT reduce", errcode, errbuf, errsz);
}

/* PT_AR_RANGE pg token n op stream [wait_eid [done_eid]]: in-place NCCL all-reduce of n elements of a token
 * view, stream-ordered with the active compute stream (stream 0: no events needed) or queued on group pg's comm
 * lane (stream 1). Since persist-dist C2 every group has its own lane, so stream 1 is NOT ordered after the
 * compute stream or other groups' async collectives: pass wait_eid (an event recorded on the compute stream,
 * another lane's done event, or sid -1, which covers every queued async collective) to order it after them.
 * done_eid (C5) is recorded on the lane right after the all-reduce, so another group's async collective on the
 * same buffer can wait for exactly this one (like the NCCL_*_ASYNC done_eid). Not capturable (S7 policy). */
static bool rt_pt_ar_range(RtState *st, char **toks, int ntoks, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.is_capturing) {
        PT_ERR("ERR_CAPTURE", "PT_AR_RANGE is not allowed during CUDA Graph capture");
        return false;
    }
    int pg_id = 0, sid = 0, wait_eid = 0, done_eid = 0;
    int64_t n = 0;
    if (!rt_parse_int(toks[3], &pg_id) || !rt_parse_i64(toks[5], &n) || n < 0 || !rt_parse_int(toks[7], &sid) ||
        (sid != 0 && sid != 1) || (ntoks >= 9 && (!rt_parse_int(toks[8], &wait_eid) || wait_eid < 0)) ||
        (ntoks >= 10 && (!rt_parse_int(toks[9], &done_eid) || done_eid < 0))) {
        PT_ERR("ERR_PARSE", "PT_AR_RANGE: bad pg/n/stream/wait_eid/done_eid");
        return false;
    }
    XfArg x;
    if (!rt_xf_arg(st, toks[4], &x, errcode, errbuf, errsz) ||
        !rt_xf_need(&x, true, XF_FLOAT, n, "buf", errcode, errbuf, errsz))
        return false;
    ncclRedOp_t nop = ncclSum;
    ncclDataType_t ndt = ncclFloat32;
    if (!rt_streams_parse_nccl_op(toks[6], &nop, errcode, errbuf, errsz)) return false;
    if (!rt_dtype_to_nccl(x.dt, &ndt)) {
        PT_ERR("ERR_INVALID_ARG", "PT_AR_RANGE: unsupported dtype");
        return false;
    }
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return false;
    if (!pg->is_nccl || !pg->nccl_comm || !g_nccl.loaded) {
        PT_ERR("ERR_INVALID_ARG", "PT_AR_RANGE requires an active nccl process group");
        return false;
    }
    if (n == 0 && wait_eid == 0 && done_eid == 0) return true;
    /* persist-dist C5: both forms run as a tracked async submission on the group's own comm lane (C2), so
     * every later host wait that depends on it is comm-aware and bounded (C3 H3). Stream 0 joins the lane
     * to the compute stream both ways (stream-ordered with the surrounding kernels); stream 1 queues on
     * the lane only after the optional wait event. n == 0 with events keeps the event ordering (no NCCL op). */
    return rt_streams_lane_allreduce_range(st, pg_id, x.ptr, (size_t)n, x.dt, ndt, nop, wait_eid, done_eid, sid == 0,
                                           errcode, errbuf, errsz);
}

/* PT_RESOURCES: payload "slots=N graphs=N events=N lists=N groups=N epoch=N" (leak checks). */
static bool rt_pt_resources(RtState *st, char *payload, size_t psz) {
    int graphs = 0, events = 0, lists = 0, groups = 0;
    for (int i = 1; i < RT_MAX_CGRAPHS; ++i) graphs += st->cgraphs[i].in_use ? 1 : 0;
    if (st->streams_state) {
        RtCudaStreamsState *ss = (RtCudaStreamsState *)st->streams_state;
        for (int i = 1; i < RT_MAX_EVENTS; ++i) events += ss->event_used[i] ? 1 : 0;
    }
    if (st->cu.optim_ctx) {
        RtOptimCtx *ocx = (RtOptimCtx *)st->cu.optim_ctx;
        for (int i = 1; i < RT_OPTIM_MAX_LISTS; ++i) lists += ocx->lists[i].in_use ? 1 : 0;
    }
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) groups += rt_dist_group_live(i) ? 1 : 0;
    snprintf(payload, psz, "slots=%d graphs=%d events=%d lists=%d groups=%d epoch=%d", st->active_handles, graphs,
             events, lists, groups, st->epoch_depth);
    return true;
}

/* PT_ROPE_GQA_FWD qkv cos sin Q K V M S Hq Hkv D  and  PT_ROPE_GQA_BWD dQ dK dV cos sin dqkv M S Hq Hkv D */
static bool rt_pt_rope_gqa(RtState *st, bool bwd, char **toks, char *errcode, char *errbuf, size_t errsz) {
    XfArg A[6];
    W2gPtArg wargs[6];
    CUdeviceptr p[6];
    if (!rt_pt_parse_xf(st, toks + 3, 6, A, wargs, p, errcode, errbuf, errsz)) return false;
    int M = 0, S = 0, Hq = 0, Hkv = 0, D = 0;
    if (!rt_xf_int(toks[9], 1, XF_MAX_DIM, &M) || !rt_xf_int(toks[10], 1, XF_MAX_DIM, &S) ||
        !rt_xf_int(toks[11], 1, 256, &Hq) || !rt_xf_int(toks[12], 1, Hq, &Hkv) || !rt_xf_int(toks[13], 8, 256, &D)) {
        PT_ERR("ERR_PARSE", "PT_ROPE_GQA: bad M/S/Hq/Hkv/D (requires D >= 8 and D %% 8 == 0)");
        return false;
    }
    W2gPtIn win = {bwd ? 1 : 0, M, S, Hq, Hkv, D, 0, 0, 0, 0, 0, 0};
    W2gPtOut wout = {0};
    int64_t vrc = w2gp_as_rope_gqa_validate((const uint8_t *)wargs, (int64_t)sizeof(wargs),
                                            (const uint8_t *)&win, (int64_t)sizeof(win),
                                            (uint8_t *)&wout, (int64_t)sizeof(wout));
    if (vrc != 0) return w2gp_fail(vrc, bwd ? "PT_ROPE_GQA_BWD" : "PT_ROPE_GQA_FWD", errcode, errbuf, errsz);
    RtPretrainCtx *cx = rt_pt_ctx(st, errcode, errbuf, errsz);
    if (!cx) return false;
    void *params[11] = {&p[0], &p[1], &p[2], &p[3], &p[4], &p[5], &M, &S, &Hq, &Hkv, &D};
    return rt_pt_launch(st, bwd ? cx->fn_rope_gqa_bwd : cx->fn_rope_gqa_fwd, (unsigned)wout.v0, 256u, 0u, params,
                        bwd ? "PT_ROPE_GQA_BWD" : "PT_ROPE_GQA_FWD", errcode, errbuf, errsz);
}

/* Checks eager step/base bounds so history overflow fails closed instead of silently skipping. */
static bool rt_pt_emb_check_hist_eager(RtState *st, CUdeviceptr p_state, CUdeviceptr p_hist,
                                       int max_hist, bool need_pos, const char *verb,
                                       char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.is_capturing || st->cu.is_mock || !st->cu.cuStreamSynchronize || !st->cu.cuMemcpyDtoH_v2) return true;
    if (st->cu.cuStreamSynchronize(st->cu.stream) != CUDA_SUCCESS) {
        PT_ERR("ERR_CUDA", "%s: stream sync failed before history bounds check", verb);
        return false;
    }
    uint32_t cur_u32 = 0;
    int ebase = 0;
    if (st->cu.cuMemcpyDtoH_v2(&cur_u32, p_state, sizeof(cur_u32)) != CUDA_SUCCESS ||
        st->cu.cuMemcpyDtoH_v2(&ebase, p_hist, sizeof(ebase)) != CUDA_SUCCESS) {
        PT_ERR("ERR_CUDA", "%s: failed reading history bounds", verb);
        return false;
    }
    if (!w2gp_as_emb_hist_bounds((int64_t)cur_u32, (int64_t)ebase, (int64_t)max_hist, need_pos ? 1 : 0)) {
        PT_ERR("ERR_INVALID_ARG", "%s: embedding history overflow (base=%d max_hist=%d); call PT_EMB_LAZY_FLUSH",
               verb, ebase, max_hist);
        return false;
    }
    return true;
}

/* PT_EMB_HIST_PUSH state hist lr wd max_hist */
static bool rt_pt_emb_hist_push(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    XfArg A[2];
    W2gPtArg wargs[2];
    CUdeviceptr p[2];
    if (!rt_pt_parse_xf(st, toks + 3, 2, A, wargs, p, errcode, errbuf, errsz)) return false;
    double lr = 0.0, wd = 0.0;
    int max_hist = 0;
    if (!rt_xf_f64(toks[5], &lr) || !rt_xf_f64(toks[6], &wd) || !rt_xf_int(toks[7], 2, 1 << 20, &max_hist)) {
        PT_ERR("ERR_PARSE", "PT_EMB_HIST_PUSH: bad lr/wd/max_hist");
        return false;
    }
    W2gPtIn win = {0, w2gp_f64_bits(lr), w2gp_f64_bits(wd), w2gp_f64_bits(1.0 - lr * wd), max_hist, 0, 0, 0, 0, 0, 0, 0};
    W2gPtOut wout = {0};
    RtPretrainCtx *cx = rt_pt_emb_validate_ctx(st, wargs, sizeof(wargs), &win, &wout, "PT_EMB_HIST_PUSH", errcode, errbuf, errsz);
    if (!cx) return false;
    uint64_t hist_h = rt_slot_handle(st, A[1].slot), tstate_h = rt_slot_handle(st, A[0].slot);
    RtEmbHistSlot *es = NULL;
    RtCudaGraph *cap_cg = st->cu.is_capturing ? &st->cgraphs[st->cu.capturing_gid] : NULL;
    if (!cap_cg) {
        es = rt_emb_hist_find(st, hist_h, true);
        if (!es) {
            PT_ERR("ERR_OOM", "PT_EMB_HIST_PUSH: lazy embedding history tracker table full");
            return false;
        }
        if (!rt_pt_emb_check_hist_eager(st, p[0], p[1], max_hist, true, "PT_EMB_HIST_PUSH", errcode, errbuf, errsz))
            return false;
    }
    W2gPtOut pin = {cap_cg ? 1 : 0, cap_cg ? cap_cg->emb_hist_pushes : 0, cap_cg ? (int64_t)cap_cg->emb_hist_handle : 0,
                    cap_cg ? (int64_t)cap_cg->emb_tstate_handle : 0, cap_cg ? cap_cg->emb_hist_cap : 0,
                    (int64_t)hist_h, (int64_t)tstate_h, 0};
    int64_t prc = w8f_pt_emb_hist_push_plan((const uint8_t *)&pin, (int64_t)sizeof(pin), max_hist, es ? es->rel_steps : 0);
    if (prc != 0) {
        PT_ERR("ERR_INVALID_ARG", "%s",
               prc == -1 ? "PT_EMB_HIST_PUSH: mismatched embedding history handle/cap within CUDA Graph"
                         : (prc == -2 ? "PT_EMB_HIST_PUSH: CUDA Graph captures >= max_hist pushes without flush (EMB_HIST_FULL)"
                                      : "PT_EMB_HIST_PUSH: lazy embedding history full (EMB_HIST_FULL); call PT_EMB_LAZY_FLUSH"));
        return false;
    }
    float decay = (float)(1.0 - lr * wd);
    void *params[4] = {&p[0], &p[1], &decay, &max_hist};
    if (!rt_pt_launch(st, cx->fn_emb_hist_push, 1u, 32u, 0u, params, "PT_EMB_HIST_PUSH", errcode, errbuf, errsz))
        return false;
    if (cap_cg) {
        cap_cg->emb_hist_handle = hist_h;
        cap_cg->emb_tstate_handle = tstate_h;
        cap_cg->emb_hist_cap = max_hist;
        cap_cg->emb_hist_pushes++;
    } else if (es) {
        es->tstate_handle = tstate_h;
        es->max_hist = max_hist;
        es->rel_steps++;
    }
    return true;
}

/* PT_EMB_LAZY_CATCHUP p m v sh ids fmask uniq last_step state hist M D V b1 b2 eps max_hist */
static bool rt_pt_emb_lazy_catchup(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    XfArg A[10];
    W2gPtArg wargs[10];
    CUdeviceptr p[10];
    if (!rt_pt_parse_xf(st, toks + 3, 10, A, wargs, p, errcode, errbuf, errsz)) return false;
    int M = 0, D = 0, V = 0, max_hist = 0;
    double b1 = 0.0, b2 = 0.0, eps = 0.0;
    if (!rt_xf_int(toks[13], 1, XF_MAX_DIM, &M) || !rt_xf_int(toks[14], 1, XF_MAX_DIM, &D) ||
        !rt_xf_int(toks[15], 1, XF_MAX_DIM, &V) || !rt_xf_f64(toks[16], &b1) || !rt_xf_f64(toks[17], &b2) ||
        !rt_xf_f64(toks[18], &eps) || !rt_xf_int(toks[19], 2, 1 << 20, &max_hist)) {
        PT_ERR("ERR_PARSE", "PT_EMB_LAZY_CATCHUP: bad M/D/V/b1/b2/eps/max_hist");
        return false;
    }
    W2gPtIn win = {1, M, D, V, w2gp_f64_bits(b1), w2gp_f64_bits(b2), w2gp_f64_bits(eps), max_hist, 0, 0, 0, 0};
    W2gPtOut wout = {0};
    RtPretrainCtx *cx = rt_pt_emb_validate_ctx(st, wargs, sizeof(wargs), &win, &wout, "PT_EMB_LAZY_CATCHUP", errcode, errbuf, errsz);
    if (!cx || !rt_pt_emb_check_hist_eager(st, p[8], p[9], max_hist, false, "PT_EMB_LAZY_CATCHUP", errcode, errbuf, errsz))
        return false;
    unsigned g_clr = (unsigned)wout.v1;
    void *pc[4] = {&p[5], &p[6], &M, &V};
    if (!rt_pt_launch(st, cx->fn_emb_dedup_clear, g_clr, 256u, 0u, pc, "PT_EMB_DEDUP_CLEAR", errcode, errbuf, errsz))
        return false;
    if (!st->cu.cuMemsetD32Async || st->cu.cuMemsetD32Async(p[6], 0u, 1u, st->cu.stream) != CUDA_SUCCESS) {
        PT_ERR("ERR_CUDA", "PT_EMB_LAZY_CATCHUP: cuMemsetD32Async(uniq[0]) failed");
        return false;
    }
    void *pm[5] = {&p[4], &p[5], &p[6], &M, &V};
    if (!rt_pt_launch(st, cx->fn_emb_dedup_mark, g_clr, 256u, 0u, pm, "PT_EMB_DEDUP_MARK", errcode, errbuf, errsz))
        return false;
    float omb1 = (float)(1.0 - b1), fb2 = (float)b2, feps = (float)eps;
    void *params[15] = {&p[0], &p[1], &p[2], &p[3], &p[6], &p[7], &p[8], &p[9],
                        &M, &D, &V, &omb1, &fb2, &feps, &max_hist};
    return rt_pt_launch(st, cx->fn_emb_lazy_catchup, (unsigned)wout.v0, 256u, 0u, params, "PT_EMB_LAZY_CATCHUP",
                        errcode, errbuf, errsz);
}

/* PT_EMB_LAZY_STEP p g m v sh uniq last_step state M D V lr wd b1 b2 eps max_norm */
static bool rt_pt_emb_lazy_step(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    XfArg A[8];
    W2gPtArg wargs[8];
    CUdeviceptr p[8];
    if (!rt_pt_parse_xf(st, toks + 3, 8, A, wargs, p, errcode, errbuf, errsz)) return false;
    int M = 0, D = 0, V = 0;
    double lr = 0.0, wd = 0.0, b1 = 0.0, b2 = 0.0, eps = 0.0, max_norm = 0.0;
    if (!rt_xf_int(toks[11], 1, XF_MAX_DIM, &M) || !rt_xf_int(toks[12], 1, XF_MAX_DIM, &D) ||
        !rt_xf_int(toks[13], 1, XF_MAX_DIM, &V) || !rt_xf_f64(toks[14], &lr) || !rt_xf_f64(toks[15], &wd) ||
        !rt_xf_f64(toks[16], &b1) || !rt_xf_f64(toks[17], &b2) || !rt_xf_f64(toks[18], &eps) ||
        !rt_xf_f64(toks[19], &max_norm)) {
        PT_ERR("ERR_PARSE", "PT_EMB_LAZY_STEP: bad hyperparams");
        return false;
    }
    W2gPtIn win = {2, M, D, V, w2gp_f64_bits(lr), w2gp_f64_bits(wd), w2gp_f64_bits(1.0 - lr * wd),
                   w2gp_f64_bits(b1), w2gp_f64_bits(b2), w2gp_f64_bits(eps), w2gp_f64_bits(max_norm), 0};
    W2gPtOut wout = {0};
    RtPretrainCtx *cx = rt_pt_emb_validate_ctx(st, wargs, sizeof(wargs), &win, &wout, "PT_EMB_LAZY_STEP", errcode, errbuf, errsz);
    if (!cx) return false;
    float decay = (float)(1.0 - lr * wd), omb1 = (float)(1.0 - b1), fb2 = (float)b2;
    float omb2 = (float)(1.0 - b2), feps = (float)eps, fmn = (float)max_norm;
    void *params[17] = {&p[0], &p[1], &p[2], &p[3], &p[4], &p[5], &p[6], &p[7],
                        &M, &D, &V, &decay, &omb1, &fb2, &omb2, &feps, &fmn};
    return rt_pt_launch(st, cx->fn_emb_lazy_step, (unsigned)wout.v0, 256u, 0u, params, "PT_EMB_LAZY_STEP",
                        errcode, errbuf, errsz);
}

/* PT_EMB_LAZY_FLUSH p m v sh last_step state hist D V b1 b2 eps max_hist */
static bool rt_pt_emb_lazy_flush(RtState *st, char **toks, char *errcode, char *errbuf, size_t errsz) {
    XfArg A[7];
    W2gPtArg wargs[7];
    CUdeviceptr p[7];
    if (!rt_pt_parse_xf(st, toks + 3, 7, A, wargs, p, errcode, errbuf, errsz)) return false;
    int D = 0, V = 0, max_hist = 0;
    double b1 = 0.0, b2 = 0.0, eps = 0.0;
    if (!rt_xf_int(toks[10], 1, XF_MAX_DIM, &D) || !rt_xf_int(toks[11], 1, XF_MAX_DIM, &V) ||
        !rt_xf_f64(toks[12], &b1) || !rt_xf_f64(toks[13], &b2) || !rt_xf_f64(toks[14], &eps) ||
        !rt_xf_int(toks[15], 2, 1 << 20, &max_hist)) {
        PT_ERR("ERR_PARSE", "PT_EMB_LAZY_FLUSH: bad D/V/b1/b2/eps/max_hist");
        return false;
    }
    W2gPtIn win = {3, D, V, w2gp_f64_bits(b1), w2gp_f64_bits(b2), w2gp_f64_bits(eps), max_hist, 0, 0, 0, 0, 0};
    W2gPtOut wout = {0};
    RtPretrainCtx *cx = rt_pt_emb_validate_ctx(st, wargs, sizeof(wargs), &win, &wout, "PT_EMB_LAZY_FLUSH", errcode, errbuf, errsz);
    if (!cx || !rt_pt_emb_check_hist_eager(st, p[5], p[6], max_hist, false, "PT_EMB_LAZY_FLUSH", errcode, errbuf, errsz))
        return false;
    float omb1 = (float)(1.0 - b1), fb2 = (float)b2, feps = (float)eps;
    void *params[13] = {&p[0], &p[1], &p[2], &p[3], &p[4], &p[5], &p[6], &D, &V, &omb1, &fb2, &feps, &max_hist};
    void *rp[3] = {&p[5], &p[6], &max_hist};
    if (!rt_pt_launch(st, cx->fn_emb_lazy_flush, (unsigned)wout.v0, 256u, 0u, params, "PT_EMB_LAZY_FLUSH", errcode,
                      errbuf, errsz) ||
        !rt_pt_launch(st, cx->fn_emb_hist_rebase, 1u, 32u, 0u, rp, "PT_EMB_HIST_REBASE", errcode, errbuf, errsz))
        return false;
    uint64_t hist_h = rt_slot_handle(st, A[6].slot);
    if (st->cu.is_capturing) {
        RtCudaGraph *cap_cg = &st->cgraphs[st->cu.capturing_gid];
        if (cap_cg->emb_hist_handle == hist_h) cap_cg->emb_hist_pushes = 0;
    } else {
        rt_emb_hist_reset_handle(st, hist_h, false);
    }
    return true;
}

/* PT_EMB_HIST_STEPS hist -> returns tracked rel_steps since last flush/reset (O(1), no GPU sync). */
static bool rt_pt_emb_hist_steps(RtState *st, char **toks, char *payload, size_t psz,
                                 char *errcode, char *errbuf, size_t errsz) {
    XfArg a_hist;
    if (!rt_xf_arg(st, toks[3], &a_hist, errcode, errbuf, errsz) || !a_hist.present || !a_hist.slot) {
        PT_ERR("ERR_INVALID_ARG", "PT_EMB_HIST_STEPS: invalid hist handle");
        return false;
    }
    RtEmbHistSlot *es = rt_emb_hist_find(st, rt_slot_handle(st, a_hist.slot), false);
    snprintf(payload, psz, "%d", es ? es->rel_steps : 0);
    return true;
}

/* Returns 1 on success, -1 for a rejected request, and 0 for another verb. */
static int rt_cuda_pretrain_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks, char *payload,
                                         size_t psz, char *errcode, char *errbuf, size_t errsz) {
    if (verb[0] != 'P' || verb[1] != 'T' || verb[2] != '_') return 0;
    W2gPtOut vo = {0};
    int64_t vid = w8f_pt_classify_verb((const uint8_t *)verb, (int64_t)strlen(verb), ntoks, (uint8_t *)&vo,
                                       (int64_t)sizeof(vo));
    if (vid == 0 || vid == -1) return 0;
    if (vid == -2) {
        PT_ERR("ERR_PARSE", "%s expects %d..%d tokens (got %d)", verb, (int)vo.v1, (int)vo.v2, ntoks);
        return -1;
    }
    typedef bool (*RtPtStdFn)(RtState *, char **, char *, char *, size_t);
    static const RtPtStdFn std_tbl[24] = {
        [1] = rt_pt_lt_gemm,         [6] = rt_pt_init,            [7] = rt_pt_rope_table,
        [8] = rt_pt_copy,            [10] = rt_pt_xent,           [19] = rt_pt_emb_hist_push,
        [20] = rt_pt_emb_lazy_catchup, [21] = rt_pt_emb_lazy_step, [22] = rt_pt_emb_lazy_flush,
    };
    if (vid > 0 && vid < 24 && std_tbl[vid]) return std_tbl[vid](st, toks, errcode, errbuf, errsz) ? 1 : -1;
    typedef bool (*RtPtNtoksFn)(RtState *, char **, int, char *, char *, size_t);
    static const RtPtNtoksFn nt_tbl[12] = {
        [2] = rt_pt_ln_bwd, [5] = rt_pt_sumsq, [9] = rt_pt_norm_bwd, [11] = rt_pt_ar_range,
    };
    if (vid > 0 && vid < 12 && nt_tbl[vid]) return nt_tbl[vid](st, toks, ntoks, errcode, errbuf, errsz) ? 1 : -1;
    bool ok = false;
    int w = -1;
    switch (vid) {
        case 3:
        case 4:
            ok = rt_pt_norm(st, vid == 4, toks, errcode, errbuf, errsz);
            break;
        case 12:
            ok = rt_pt_resources(st, payload, psz);
            break;
        case 13:
            ok = rt_pt_ctx(st, errcode, errbuf, errsz) != NULL;
            break;
        case 14:
            ok = rt_cu_aux_fork(st, errcode, errbuf, errsz);
            break;
        case 15:
            if (!rt_xf_int(toks[3], 0, 1, &w)) {
                PT_ERR("ERR_PARSE", "PT_STREAM_USE expects 0 or 1");
                return -1;
            }
            ok = rt_cu_aux_use(st, w, errcode, errbuf, errsz);
            break;
        case 16:
            ok = rt_cu_aux_join(st, errcode, errbuf, errsz);
            break;
        case 17:
        case 18:
            ok = rt_pt_rope_gqa(st, vid == 18, toks, errcode, errbuf, errsz);
            break;
        case 23:
            ok = rt_pt_emb_hist_steps(st, toks, payload, psz, errcode, errbuf, errsz);
            break;
        default:
            return 0;
    }
    return ok ? 1 : -1;
}

#undef PT_ERR

#else /* Non-PTX CPU-only build: fail closed with ERR_NO_CUDA on all PT_* verbs (zero helper stubs). */
static inline int rt_cuda_pretrain_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks, char *payload,
                                                size_t psz, char *errcode, char *errbuf, size_t errsz) {
    (void)rt_streams_lane_allreduce_range;
    (void)rt_fp4_rmsnorm_wide_bf16;
    (void)rt_optim_cgraph_norm_pending;
    (void)st;
    (void)toks;
    (void)ntoks;
    (void)payload;
    (void)psz;
    if (!verb || strncmp(verb, "PT_", 3) != 0) return 0;
    strcpy(errcode, "ERR_NO_CUDA");
    snprintf(errbuf, errsz, "%s requires generated PTX and W2G leaves", verb);
    return -1;
}
#endif /* ALIEN_ML_HAVE_W2G_LEAVES */

#endif /* ALIEN_ML_RT_CUDA_PRETRAIN_H */
