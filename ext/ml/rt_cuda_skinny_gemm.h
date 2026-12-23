#ifndef ALIEN_ML_RT_CUDA_SKINNY_GEMM_H
#define ALIEN_ML_RT_CUDA_SKINNY_GEMM_H

#include "rt_common.h"
#include <stddef.h>

/* -------------------------------------------------------------------------
 * Skinny-M GEMM, two-pass argmax and FP32 prefill plan cache for the XFORM verbs
 * (rt_cuda_xform_ops.h routes into this header; sm_80 / sm_90, 0 spills, 0 stack).
 *
 *   rt_sk_argmax       XFORM_ARGMAX over [N, V]: pass 1 reduces C chunks of each row on C blocks,
 *                      pass 2 folds the C (value, index) pairs per row. NaN-first / larger value /
 *                      lowest index is a strict total order, so the ids are bit-identical to the
 *                      one-block kernel for every input (ties and NaNs included).
 *   rt_sk_gemm         XFORM_GEMM / CUDA_BF16_GEMV for 2 <= M <= 8 (packed rows, alpha 1, beta 0):
 *                      BF16 inputs on mma.sync m16n8k16 with FP32 accumulation (BF16 or F32 output),
 *                      FP32 inputs on strict IEEE fma.rn.f32 (never TF32). Each weight byte is read
 *                      once for all M rows with 16-byte loads; narrow outputs split K over CTAs and
 *                      fold the partials in a fixed order (deterministic, run-to-run identical).
 *   rt_sk_gemm_f32     Strict IEEE FP32 skinny-M GEMM for 1 <= M <= 64 (NT and NN, arbitrary
 *                      alpha/beta/lda/ldb/ldc), routed from both rt_cublas_gemm (GEMM/GEMM_INTO/
 *                      MATMUL and non-cuBLASLt GEMM_EPI fallback; fused bias/ReLU GEMM_EPI tries
 *                      cuBLASLt first) and rt_xf_gemm (XFORM_GEMM). Uses
 *                      in-CTA warp split-K (zero scratch buffers, 100% CUDA Graph capture-safe,
 *                      eagerly pre-loaded at cuBLAS init). Controlled by ALIEN_ML_SKINNY_GEMM
 *                      (0 = off, 1 = auto winning-envelope heuristic [default], 2 = force on).
 *   rt_sk_prefill      FP32 / BF16 XFORM_GEMM with M > 8 (prefill): a hot eager call of a shape times
 *                      classic cuBLAS and every cuBLASLt CUBLAS_COMPUTE_32F heuristic candidate of the
 *                      column-major TN and row-major NT formulations from a cold L2, then pins the
 *                      fastest (captures only replay a cached plan; FP32 compute, never TF32).
 *                      Opt-in ALIEN_ML_STATIC_WEIGHTS=1 (weights never written in place after first use)
 *                      also times an NN GEMM on a K-major copy of each FP32 weight, kept per slot
 *                      generation and released once the slot is freed and no graph is live.
 *
 * Every launch is stream-ordered and allocation-free under CUDA Graph capture. Scratch (argmax
 * partials, split-K partials and self-resetting arrival counters) is owned by one stream (eager)
 * or by one captured graph (a spare buffer claimed at capture and recycled after CGRAPH_FREE), so
 * concurrent graphs and streams never share it. Without scratch the kernels run unsplit or the
 * caller keeps its previous kernel, so every path stays correct.
 *
 * Pure-Alien PTX overlay (rt_cuda_skinny_gemm_ptx.h) is emitted at build time by
 * ext/ml/kernels/emit_ml_ptx.aln from ext/ml/kernels/emit_skinny_gemm.aln (PTX 7.4, sm_80+;
 * defines RT_CUDA_SKINNY_PTX[], RT_CUDA_SKINNY_F32_PTX[], and RT_CUDA_BF16_GEMM_SWIGLU_PTX[];
 * 0 .local, 0 spills, 0 bytes stack frame across sm_80..sm_103a).
 * ------------------------------------------------------------------------- */

#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_skinny_gemm_ptx.h"
#endif

enum { SK_FN_AM1 = 0, SK_FN_AM2, SK_FN_BF16_W4, SK_FN_BF16_W8, SK_FN_F32, SK_FN_COUNT };
enum {
    SK_F32_FN_GEMV_NT = 0,
    SK_F32_FN_GEMV_NN,
    SK_F32_FN_NT_16X16,
    SK_F32_FN_NN_16X16,
    SK_F32_FN_NT_16X32,
    SK_F32_FN_NN_16X32,
    SK_F32_FN_COUNT
};
enum {
    SK_PLAN_DEFER = 0,
    SK_PLAN_LT_COL = 1,
    SK_PLAN_LT_ROW = 2,
    SK_PLAN_KMAJOR = 3,
    SK_PLAN_CLASSIC = 4,
    SK_PLAN_KM_COL = 5,
    SK_PLAN_KM_ROW = 6
};

#define SK_SCRATCH_BYTES ((size_t)2 << 20)
#define SK_CNT_BYTES ((size_t)64 << 10)
#define SK_DATA_BYTES (SK_SCRATCH_BYTES - SK_CNT_BYTES)
#define SK_MAX_TILES ((int)(SK_CNT_BYTES / 4))
#define SK_STREAM_SLOTS 16
#define SK_GRAPH_SLOTS 128
#define SK_SPARES 4
#define SK_SPARE_CAP SK_GRAPH_SLOTS
#define SK_TUNE_HOT_CALLS 3
#define SK_TUNE_TRIES 3
#define SK_TUNE_BUDGET_NS UINT64_C(2000000000)
#define SK_TUNE_DRAIN_NS UINT64_C(200000000)
#define SK_FLUSH_BYTES ((size_t)64 << 20)
#define SK_PLAN_SLOTS 128
#define SK_LT_CANDIDATES 64
#define SK_TUNE_REPS 3
#define SK_KMAJOR_SLOTS 512
#define SK_KMAJOR_RESERVE ((size_t)4 << 30)
#define SK_SWIGLU_SMEM_BYTES (3u * (128u + 160u) * 128u)

/* Flat C-ABI descriptors pinned to struct-layout definitions in rt_skinny_gemm_leaves.aln. */
typedef struct {
    int64_t c, l_step, dt, pv_off, pi_off, gx1, gy1, gx2;
} RtSkArgmaxPlan;
typedef struct {
    int64_t dt_in, dt_out, x_ptr, w_ptr, m, n, k;
} RtSkGemmReq;
typedef struct {
    int64_t fn_idx, tiles, bx, want_splits, max_splits, per_split, of32, need_scratch, is_bf;
} RtSkGemmPlan;
typedef struct {
    int64_t mode, defer_m2_8_nt, a_ptr, b_ptr, m, n, k, tb, lda, ldb, ldc, alpha_bits, beta_bits;
} RtSkF32Req;
typedef struct {
    int64_t fn_idx, tiles, bx, flags, is_gemv;
} RtSkF32Plan;
typedef struct {
    int64_t arch_ok, has_m32, has_128x80, x_ptr, w_ptr, y_ptr, m, f, k;
} RtSkSwigluReq;
typedef struct {
    int64_t variant, grid, smem, used_m32;
} RtSkSwigluPlan;
typedef struct {
    int64_t row, km, ta, tb_op, ar, ac, lda, br, bc, ldb, cr, cc, ldc;
} RtSkLtDescPlan;
typedef struct {
    int64_t m, dt, tb, tf32, deterministic, has_lt, plain_en, has_cb, has_gemm_ex, ptr_or, warmup_dry;
} RtSkPrefillReq;
typedef struct {
    int64_t m, n, k, dt, tb;
} RtSkPlanKey;
typedef struct {
    int64_t slot, gen, epoch, w, n, k;
} RtSkKmKey;
typedef struct {
    int64_t gid, cap_seq, stream;
} RtSkGraphKey;

_Static_assert(sizeof(RtSkArgmaxPlan) == 64 && offsetof(RtSkArgmaxPlan, gx2) == 56 &&
                   sizeof(RtSkGemmReq) == 56 && offsetof(RtSkGemmReq, k) == 48 &&
                   sizeof(RtSkGemmPlan) == 72 && offsetof(RtSkGemmPlan, is_bf) == 64 &&
                   sizeof(RtSkF32Req) == 104 && offsetof(RtSkF32Req, beta_bits) == 96 &&
                   sizeof(RtSkF32Plan) == 40 && offsetof(RtSkF32Plan, is_gemv) == 32 &&
                   sizeof(RtSkSwigluReq) == 72 && offsetof(RtSkSwigluReq, k) == 64 &&
                   sizeof(RtSkSwigluPlan) == 32 && offsetof(RtSkSwigluPlan, used_m32) == 24 &&
                   sizeof(RtSkLtDescPlan) == 104 && offsetof(RtSkLtDescPlan, ldc) == 96 &&
                   sizeof(RtSkPrefillReq) == 88 && offsetof(RtSkPrefillReq, warmup_dry) == 80 &&
                   sizeof(RtSkPlanKey) == 40 && offsetof(RtSkPlanKey, tb) == 32 &&
                   sizeof(RtSkKmKey) == 48 && offsetof(RtSkKmKey, k) == 40 &&
                   sizeof(RtSkGraphKey) == 24 && offsetof(RtSkGraphKey, stream) == 16 &&
                   DT_F32 == 0 && DT_BF16 == 8 && CUBLAS_OP_N == 0 && CUBLAS_OP_T == 1 && SK_CNT_BYTES == 65536 &&
                   SK_DATA_BYTES == 2031616 && SK_MAX_TILES == 16384 && SK_SWIGLU_SMEM_BYTES == 110592,
               "skinny_gemm leaf ABI mismatch");

#ifndef ALIEN_ML_HAVE_W3D_LEAVES
#error "ext/ml/rt_cuda_skinny_gemm.h requires -DALIEN_ML_HAVE_W3D_LEAVES + rt_skinny_gemm_leaves.o"
#endif
#ifndef ALIEN_ML_HAVE_W8F_SHAMPOO_PRETRAIN_LEAVES
#error "ext/ml/rt_cuda_skinny_gemm.h requires -DALIEN_ML_HAVE_W8F_SHAMPOO_PRETRAIN_LEAVES + rt_w8f_shampoo_pretrain_leaves_b.o"
#endif
typedef struct { int64_t v0, v1, v2, v3, v4, v5, v6, v7; } RtW8fSkIo;
#define SK_OFF(T, F, O) (offsetof(T, F) == (O))
_Static_assert(sizeof(RtW8fSkIo) == 64 && SK_OFF(RtW8fSkIo, v0, 0) && SK_OFF(RtW8fSkIo, v1, 8) &&
                   SK_OFF(RtW8fSkIo, v2, 16) && SK_OFF(RtW8fSkIo, v3, 24) && SK_OFF(RtW8fSkIo, v4, 32) &&
                   SK_OFF(RtW8fSkIo, v5, 40) && SK_OFF(RtW8fSkIo, v6, 48) && SK_OFF(RtW8fSkIo, v7, 56),
               "RtW8fSkIo layout mismatch");
extern int64_t w8f_sk_reclaim_pools(uint8_t *gb, int64_t gbl, uint8_t *gk, int64_t gkl, uint8_t *eb, int64_t ebl,
                                    uint8_t *es, int64_t esl, uint8_t *sp, int64_t spl, const uint8_t *cg, int64_t cgl,
                                    const uint8_t *ls, int64_t lsl, uint8_t *io, int64_t iol);
extern int64_t w8f_sk_km_sweep_slots(uint8_t *km, int64_t kml, uint8_t *kk, int64_t kkl, const uint8_t *sl, int64_t sll,
                                     uint8_t *out_f, int64_t ofl, uint8_t *io, int64_t iol);
extern int64_t w8f_sk_reset_km_plans(uint8_t *plans, int64_t plen, int64_t n_plans);
extern int64_t w8f_sk_km_build_plan(int64_t is_cap, int64_t n_km, int64_t n, int64_t k, int64_t free_mem, uint8_t *out, int64_t ol);
extern int64_t w8f_sk_prefill_plan(const uint8_t *in, int64_t ilen, uint8_t *out, int64_t olen);
extern int64_t sk_as_parse_f32_mode(const uint8_t *s, int64_t n);
extern int64_t sk_as_prefer_inplace(const uint8_t *s, int64_t n);
extern int64_t sk_as_parse_budget_ns(const uint8_t *s, int64_t n);
extern int64_t sk_as_swiglu_arch_ok(const uint8_t *s, int64_t n);
extern int64_t sk_as_abba_reps(int64_t m, int64_t n, int64_t k);
extern int64_t sk_as_abba_eligible(int64_t dt, const uint8_t *arch, int64_t n, int64_t m, int64_t N, int64_t k);
extern int64_t sk_as_sort6_u32(uint8_t *vals, int64_t n);
extern int64_t sk_as_plan_argmax(int64_t n, int64_t v, int64_t bf16, int64_t logits_ptr, uint8_t *out, int64_t olen);
extern int64_t sk_as_plan_gemm(const uint8_t *req, int64_t rlen, uint8_t *out, int64_t olen);
extern int64_t sk_as_plan_gemm_f32(const uint8_t *req, int64_t rlen, uint8_t *out, int64_t olen);
extern int64_t sk_as_plan_rope_qkv(int64_t s, int64_t hq, int64_t hkv, int64_t dh);
extern int64_t sk_as_plan_swiglu(const uint8_t *req, int64_t rlen, uint8_t *out, int64_t olen);
extern int64_t sk_as_plan_lt_desc(int64_t kind_flags, int64_t m, int64_t n, int64_t k, uint8_t *out, int64_t olen);
extern int64_t sk_as_prefill_eligible(const uint8_t *req, int64_t rlen);
extern int64_t sk_as_cgraph_ok(int64_t uses_static, int64_t cg_epoch, int64_t has_cx, int64_t sw, int64_t cx_epoch);
extern int64_t sk_as_plan_find(const uint8_t *keys, int64_t klen, const uint8_t *ht, int64_t hlen, const uint8_t *tgt,
                               int64_t tlen);
extern int64_t sk_as_plan_ht_put(const uint8_t *keys, int64_t klen, uint8_t *ht, int64_t hlen, int64_t idx);
extern int64_t sk_as_km_find(const uint8_t *keys, int64_t klen, const uint8_t *ht, int64_t hlen, const uint8_t *tgt,
                             int64_t tlen);
extern int64_t sk_as_km_ht_sync(const uint8_t *keys, int64_t klen, uint8_t *ht, int64_t hlen, int64_t op);
extern int64_t sk_as_graph_buf_find(const uint8_t *keys, int64_t klen, const uint8_t *ht, int64_t hlen,
                                    const uint8_t *tgt, int64_t tlen);
extern int64_t sk_as_graph_ht_sync(const uint8_t *keys, int64_t klen, uint8_t *ht, int64_t hlen, int64_t op);
extern int64_t sk_as_eager_buf_find(const uint8_t *streams, int64_t slen, int64_t n_eager, int64_t stream);

typedef struct {
    CUstream stream;
    CUdeviceptr buf;
} RtSkStreamBuf;
typedef struct {
    int gid;
    uint64_t cap_seq;
    CUstream stream;
    CUdeviceptr buf;
    bool pinned;
} RtSkGraphBuf;
typedef struct {
    int m, n, k, kind, calls, tries, f32_inplace_splitk;
    bool tuned, tb;
    RtDtype dt;
    RtLtAlgo algo;
    size_t ws;
} RtSkPlan;
typedef struct {
    int slot;
    uint64_t gen, epoch;
    CUdeviceptr w, wt;
    int n, k;
} RtSkKmajor;

_Static_assert(sizeof(RtSkStreamBuf) == 16 && SK_OFF(RtSkStreamBuf, stream, 0) && SK_OFF(RtSkStreamBuf, buf, 8) &&
                   sizeof(RtSkGraphBuf) == 40 && SK_OFF(RtSkGraphBuf, gid, 0) && SK_OFF(RtSkGraphBuf, cap_seq, 8) &&
                   SK_OFF(RtSkGraphBuf, stream, 16) && SK_OFF(RtSkGraphBuf, buf, 24) && SK_OFF(RtSkGraphBuf, pinned, 32) &&
                   sizeof(RtSkKmajor) == 48 && SK_OFF(RtSkKmajor, slot, 0) && SK_OFF(RtSkKmajor, gen, 8) &&
                   SK_OFF(RtSkKmajor, epoch, 16) && SK_OFF(RtSkKmajor, w, 24) && SK_OFF(RtSkKmajor, wt, 32) &&
                   sizeof(RtSkPlan) == 112 && SK_OFF(RtSkPlan, kind, 12) && SK_OFF(RtSkPlan, calls, 16) &&
                   SK_OFF(RtSkPlan, f32_inplace_splitk, 24) && SK_OFF(RtSkPlan, tuned, 28) && SK_OFF(RtSkPlan, ws, 104) &&
                   sizeof(RtSlot) == 224 && SK_OFF(RtSlot, in_use, 0) && SK_OFF(RtSlot, gen, 8) &&
                   SK_OFF(RtSlot, dev_ptr, 104),
               "RtSk W8F struct ABI layout mismatch");
#undef SK_OFF
_Static_assert(SK_STREAM_SLOTS == 16 && SK_GRAPH_SLOTS == 128 && SK_SPARES == 4 && SK_SPARE_CAP == 128 &&
                   SK_PLAN_SLOTS == 128 && SK_KMAJOR_SLOTS == 512 && SK_KMAJOR_RESERVE == ((size_t)4 << 30) &&
                   SK_TUNE_HOT_CALLS == 3 && SK_TUNE_BUDGET_NS == UINT64_C(2000000000) && SK_TUNE_DRAIN_NS == UINT64_C(200000000) &&
                   SK_PLAN_DEFER == 0 && SK_PLAN_LT_COL == 1 && SK_PLAN_LT_ROW == 2 && SK_PLAN_KMAJOR == 3 &&
                   SK_PLAN_CLASSIC == 4 && SK_PLAN_KM_COL == 5 && SK_PLAN_KM_ROW == 6 && RT_MAX_CGRAPHS == 258 &&
                   RT_MAX_STREAMS == 16 && sizeof(((RtCudaGraph *)0)->in_use) == 1 &&
                   sizeof(((RtCudaGraph *)0)->cap_seq) == 8 && sizeof(RtCudaGraph) <= 65535 &&
                   sizeof(CUstream) == 8 && sizeof(CUdeviceptr) == 8,
               "RtSk W8F constants/enum mismatch");

typedef struct {
    CUmodule mod, mod_f32, mod_swiglu;
    CUfunction fn[SK_FN_COUNT], fn_f32[SK_F32_FN_COUNT], fn_swiglu, fn_swiglu_m32, fn_rope_qkv;
    int load_error, f32_load_error, swiglu_load_error, f32_inplace_last_splitk;
    bool static_weights, clock_warmed, layout_set_probed;
    uint64_t static_epoch, f32_inplace_hits, swiglu_m32_hits;
    RtSkKmajor km[SK_KMAJOR_SLOTS];
    RtSkKmKey km_keys[SK_KMAJOR_SLOTS];
    uint16_t km_ht[SK_KMAJOR_SLOTS * 2];
    int n_km, n_eager, n_graph, n_spare, n_plans;
    RtSkStreamBuf eager[SK_STREAM_SLOTS];
    uint64_t eager_streams[SK_STREAM_SLOTS];
    RtSkGraphBuf graph[SK_GRAPH_SLOTS];
    RtSkGraphKey graph_keys[SK_GRAPH_SLOTS];
    uint16_t graph_ht[SK_GRAPH_SLOTS * 2];
    CUdeviceptr spare[SK_SPARE_CAP];
    RtSkPlan plans[SK_PLAN_SLOTS];
    RtSkPlanKey plan_keys[SK_PLAN_SLOTS];
    uint16_t plan_ht[SK_PLAN_SLOTS * 2];
    CUevent ev0, ev1;
    CUdeviceptr flush;
    cublasStatus_t (*layout_set)(RtLtLayout, int, const void *, size_t);
} RtSkinnyCtx;

static void rt_sk_free_buf(RtState *st, CUdeviceptr p) {
    if (p && st->cu.loaded && !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.cuMemFree_v2)
        (void)st->cu.cuMemFree_v2(p);
}

/* Runs after every CUDA graph is destroyed and every stream drained (chained from the late
 * teardown hook), so no replay can still reference a scratch buffer. */
static void rt_sk_teardown(void *opaque) {
    RtState *st = opaque;
    RtSkinnyCtx *cx = st->cu.skinny;
    st->cu.sampling_teardown = st->cu.skinny_prior_teardown;
    st->cu.skinny_prior_teardown = NULL;
    if (cx) {
        for (int i = 0; i < cx->n_eager; ++i) rt_sk_free_buf(st, cx->eager[i].buf);
        for (int i = 0; i < cx->n_graph; ++i)
            if (!cx->graph[i].pinned) rt_sk_free_buf(st, cx->graph[i].buf);
        for (int i = 0; i < cx->n_spare; ++i) rt_sk_free_buf(st, cx->spare[i]);
        for (int i = 0; i < cx->n_km; ++i) rt_sk_free_buf(st, cx->km[i].wt);
        rt_sk_free_buf(st, cx->flush);
        bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
        CUmodule mods[3] = {cx->mod_swiglu, cx->mod_f32, cx->mod};
        if (st->cu.loaded && !cap_blocked && st->cu.cuEventDestroy_v2) {
            if (cx->ev0) (void)st->cu.cuEventDestroy_v2(cx->ev0);
            if (cx->ev1) (void)st->cu.cuEventDestroy_v2(cx->ev1);
        }
        for (int i = 0; i < 3; ++i) {
            if (!mods[i]) continue;
            if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)mods[i]);
            else if (st->cu.loaded && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(mods[i]);
        }
        free(cx);
        st->cu.skinny = NULL;
    }
    if (st->cu.sampling_teardown) st->cu.sampling_teardown(st);
}

/* Registers rt_sk_teardown in the late teardown chain (called once from rt_cleanup_all). */
static void rt_sk_chain_teardown(RtState *st) {
    if (!st->cu.skinny || st->cu.sampling_teardown == rt_sk_teardown) return;
    if (!st->cu.loaded) {
        free(st->cu.skinny);
        st->cu.skinny = NULL;
        return;
    }
    st->cu.skinny_prior_teardown = st->cu.sampling_teardown;
    st->cu.sampling_teardown = rt_sk_teardown;
}

/* Releases copies whose weight slot was freed/reallocated or whose static epoch was revoked (eager, no live graph). */
static void rt_sk_km_sweep(RtState *st, RtSkinnyCtx *cx);

/* Shared PTX kernel-table resolver for modules loaded via direct cuModuleLoadDataEx (pack-ptx safe). */
static bool rt_sk_load_fns(RtState *st, CUresult r, CUmodule mod, const char *const *names, int count, CUfunction *fns,
                           CUmodule *out_mod, int *out_err) {
    *out_mod = NULL;
    if (r != CUDA_SUCCESS || !mod) {
        *out_err = r ? (int)r : -1;
        return false;
    }
    for (int i = 0; i < count; ++i) {
        CUresult fr = st->cu.cuModuleGetFunction(&fns[i], mod, names[i]);
        if (fr != CUDA_SUCCESS || !fns[i]) {
            (void)st->cu.cuModuleUnload(mod);
            *out_err = fr ? (int)fr : -3;
            return false;
        }
    }
    *out_mod = mod;
    return true;
}

/* Returns the loaded context, or NULL (callers then keep their existing kernels). The module is
 * loaded on the first eager call; a capture never loads it. Every eager entry also releases stale
 * K-major weight copies (static-weight mode), so freed weights do not pin device memory. */
static RtSkinnyCtx *rt_sk_ctx(RtState *st) {
    if (!st->is_cuda || !st->cu.loaded || st->cu.is_mock || st->poisoned) return NULL;
    RtSkinnyCtx *cx = st->cu.skinny;
    if (cx && cx->mod) {
        if (cx->n_km && !st->cu.is_capturing) rt_sk_km_sweep(st, cx);
        return cx;
    }
    if ((cx && cx->load_error) || st->cu.is_capturing) return NULL;
    if (!cx) {
        cx = calloc(1, sizeof(*cx));
        if (!cx) return NULL;
        st->cu.skinny = cx;
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    (void)rt_sk_load_fns;
    cx->load_error = -1;
    return NULL;
#else
    static const char *const names[SK_FN_COUNT] = {"alien_sk_argmax_p1", "alien_sk_argmax_p2", "alien_sk_bf16_w4",
                                                   "alien_sk_bf16_w8", "alien_sk_f32"};
    const char *sw = getenv("ALIEN_ML_STATIC_WEIGHTS");
    cx->static_weights = sw && strcmp(sw, "1") == 0;
    CUmodule mod = NULL;
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_CUDA_SKINNY_PTX, 0, NULL, NULL);
    return rt_sk_load_fns(st, r, mod, names, SK_FN_COUNT, cx->fn, &cx->mod, &cx->load_error) ? cx : NULL;
#endif
}

/* Allocates one scratch buffer with zeroed counters (stream-ordered before any later use: eager
 * users share the stream, graph users start after CGRAPH_BEGIN drains every stream). */
static CUdeviceptr rt_sk_alloc_scratch(RtState *st) {
    CUdeviceptr p = 0;
    if (st->cu.is_capturing || st->cu.cuMemAlloc_v2(&p, SK_SCRATCH_BYTES) != CUDA_SUCCESS || !p) return 0;
    if (st->cu.cuMemsetD8Async(p, 0, SK_CNT_BYTES, st->cu.stream) != CUDA_SUCCESS) {
        (void)st->cu.cuMemFree_v2(p);
        return 0;
    }
    st->cuda_allocs++;
    return p;
}

static inline void rt_sk_graph_ht(RtSkinnyCtx *cx, int64_t op) {
    (void)sk_as_graph_ht_sync((const uint8_t *)cx->graph_keys, (int64_t)sizeof(cx->graph_keys), (uint8_t *)cx->graph_ht,
                              (int64_t)sizeof(cx->graph_ht), op);
}

static inline void rt_sk_km_ht(RtSkinnyCtx *cx, int64_t op) {
    (void)sk_as_km_ht_sync((const uint8_t *)cx->km_keys, (int64_t)sizeof(cx->km_keys), (uint8_t *)cx->km_ht,
                           (int64_t)sizeof(cx->km_ht), op);
}

/* Buffers of freed graphs (CGRAPH_FREE drains every stream first) and of destroyed streams return to
 * the spare list; their counters are already zero because every kernel resets what it used. Never
 * frees: a cuMemFree would invalidate an open capture (the eager path trims the list instead). */
static RtW8fSkIo rt_sk_reclaim(RtState *st, RtSkinnyCtx *cx) {
    uint64_t ls[RT_MAX_STREAMS + 3];
    int nls = 0;
    ls[nls++] = (uint64_t)(uintptr_t)st->cu.stream;
    const RtCudaStreamsState *ss = (const RtCudaStreamsState *)st->streams_state;
    if (ss) {
        ls[nls++] = (uint64_t)(uintptr_t)ss->default_stream;
        ls[nls++] = (uint64_t)(uintptr_t)ss->comm_stream;
        for (int i = 1; i < RT_MAX_STREAMS; ++i)
            if (ss->stream_used[i]) ls[nls++] = (uint64_t)(uintptr_t)ss->streams[i];
    }
    int64_t cgm = (int64_t)((uint64_t)sizeof(RtCudaGraph) | ((uint64_t)offsetof(RtCudaGraph, in_use) << 16) |
                            ((uint64_t)offsetof(RtCudaGraph, cap_seq) << 32));
    RtW8fSkIo io = {cx->n_graph, cx->n_eager, cx->n_spare, nls, cgm, 0, 0, 0};
    if (w8f_sk_reclaim_pools((uint8_t *)cx->graph, (int64_t)sizeof(cx->graph), (uint8_t *)cx->graph_keys,
                             (int64_t)sizeof(cx->graph_keys), (uint8_t *)cx->eager, (int64_t)sizeof(cx->eager),
                             (uint8_t *)cx->eager_streams, (int64_t)sizeof(cx->eager_streams), (uint8_t *)cx->spare,
                             (int64_t)sizeof(cx->spare), (const uint8_t *)st->cgraphs, (int64_t)sizeof(st->cgraphs),
                             (const uint8_t *)ls, (int64_t)sizeof(ls), (uint8_t *)&io, (int64_t)sizeof(io)) != 0)
        return (RtW8fSkIo){0};
    cx->n_graph = (int)io.v0;
    cx->n_eager = (int)io.v1;
    cx->n_spare = (int)io.v2;
    if (io.v3) rt_sk_graph_ht(cx, -(int64_t)cx->n_graph - 1);
    io.v4 = io.v4 < 0 ? 0 : (io.v4 > cx->n_spare ? cx->n_spare : io.v4);
    int64_t max_bank = (int64_t)SK_SPARE_CAP - (int64_t)(cx->n_spare - io.v4) - (int64_t)cx->n_graph;
    io.v5 = (io.v5 < 0 || max_bank <= 0) ? 0 : (io.v5 > max_bank ? max_bank : io.v5);
    return io;
}

/* Capture with no spare left: a graph-private buffer from the capture-safe allocator, pinned to
 * the graph (freed with it) and zeroed by a captured memset node, so the split never depends on
 * how many spares happened to be banked. */
static CUdeviceptr rt_sk_capture_alloc(RtState *st, int gid) {
    CUdeviceptr p = 0;
    if (!st->cu.cuThreadExchangeStreamCaptureMode || !rt_cgraph_pin(st, gid, 0, SK_SCRATCH_BYTES)) return 0;
    RtCudaGraph *cg = &st->cgraphs[gid];
    if (rt_cuda_mem_alloc_cap_safe(st, &p, SK_SCRATCH_BYTES) != CUDA_SUCCESS || !p) {
        cg->n_pinned_pool--;
        return 0;
    }
    cg->pinned_pool[cg->n_pinned_pool - 1] = (CudaPoolEntry){.dev_ptr = p, .alloc_bytes = SK_SCRATCH_BYTES};
    st->cuda_allocs++;
    if (st->cu.cuMemsetD8Async(p, 0, SK_CNT_BYTES, st->cu.stream) != CUDA_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return 0;
    }
    return p;
}

/* Scratch of the current stream (eager) or of the capturing graph; 0 means "run without scratch".
 * Buffers are never shared by two streams or two graphs, so concurrent replays cannot race. */
static CUdeviceptr rt_sk_scratch(RtState *st, RtSkinnyCtx *cx) {
    CUstream s = st->cu.stream;
    if (st->cu.is_capturing) {
        int gid = st->cu.capturing_gid;
        if (gid <= 0 || gid >= RT_MAX_CGRAPHS || !st->cgraphs[gid].in_use || st->plan_own_capture) return 0;
        uint64_t seq = st->cgraphs[gid].cap_seq;
        RtSkGraphKey gk = {gid, (int64_t)seq, (int64_t)(uintptr_t)s};
        int64_t hit = sk_as_graph_buf_find((const uint8_t *)cx->graph_keys, (int64_t)sizeof(cx->graph_keys),
                                           (const uint8_t *)cx->graph_ht, (int64_t)sizeof(cx->graph_ht),
                                           (const uint8_t *)&gk, (int64_t)sizeof(gk));
        if (hit >= 0) return cx->graph[hit].buf;
        (void)rt_sk_reclaim(st, cx);
        if (cx->n_graph >= SK_GRAPH_SLOTS) return 0;
        bool pinned = !cx->n_spare;
        CUdeviceptr p = pinned ? rt_sk_capture_alloc(st, gid) : cx->spare[--cx->n_spare];
        if (!p) return 0;
        int idx = cx->n_graph++;
        cx->graph[idx] = (RtSkGraphBuf){.gid = gid, .cap_seq = seq, .stream = s, .buf = p, .pinned = pinned};
        cx->graph_keys[idx] = gk;
        rt_sk_graph_ht(cx, idx);
        return p;
    }
    RtW8fSkIo io = rt_sk_reclaim(st, cx);
    for (int64_t i = 0; i < io.v4 && cx->n_spare > 0; ++i) rt_sk_free_buf(st, cx->spare[--cx->n_spare]);
    for (int64_t i = 0; i < io.v5 && cx->n_spare < SK_SPARE_CAP && cx->n_spare + cx->n_graph < SK_SPARE_CAP; ++i) {
        CUdeviceptr p = rt_sk_alloc_scratch(st);
        if (!p) break;
        cx->spare[cx->n_spare++] = p;
    }
    int64_t ehit = sk_as_eager_buf_find((const uint8_t *)cx->eager_streams, (int64_t)sizeof(cx->eager_streams),
                                        cx->n_eager, (int64_t)(uintptr_t)s);
    if (ehit >= 0) return cx->eager[ehit].buf;
    if (cx->n_eager >= SK_STREAM_SLOTS) return 0;
    CUdeviceptr p = rt_sk_alloc_scratch(st);
    if (!p) return 0;
    int idx = cx->n_eager++;
    cx->eager[idx] = (RtSkStreamBuf){.stream = s, .buf = p};
    cx->eager_streams[idx] = (uint64_t)(uintptr_t)s;
    return p;
}

static int rt_sk_fail_i(char *ec, char *eb, size_t sz, const char *code, const char *what, int val) {
    if (ec) snprintf(ec, 64, "%s", code);
    if (eb && sz > 0) snprintf(eb, sz, "%s: %d", what, val);
    return -1;
}

static int rt_sk_do_launch(RtState *st, CUfunction fn, unsigned gx, unsigned gy, unsigned bx, unsigned smem,
                           void **params, const char *name, char *errcode, char *errbuf, size_t errsz) {
    CUresult r = st->cu.cuLaunchKernel(fn, gx, gy, 1u, bx, 1u, 1u, smem, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return rt_sk_fail_i(errcode, errbuf, errsz, "ERR_CUDA", name, (int)r);
    }
    st->cuda_launches++;
    return 1;
}

/* -------------------------------------------------------------------------
 * Two-pass argmax. Returns 1 (done), -1 (launch error) or 0 (caller runs the one-block kernel:
 * single-chunk rows, no module, no scratch, or N beyond one grid dimension).
 * ------------------------------------------------------------------------- */
static int rt_sk_argmax(RtState *st, CUdeviceptr logits, bool bf16, CUdeviceptr ids, bool ids64, int N, int V,
                        int ids_ld, CUdeviceptr pos, int wr_off, int T, char *errcode, char *errbuf, size_t errsz) {
    RtSkArgmaxPlan pl = {0};
    if (!sk_as_plan_argmax(N, V, bf16 ? 1 : 0, (int64_t)(uint64_t)logits, (uint8_t *)&pl, (int64_t)sizeof(pl)))
        return 0;
    RtSkinnyCtx *cx = rt_sk_ctx(st);
    CUdeviceptr ws = cx ? rt_sk_scratch(st, cx) : 0;
    if (!ws) return 0;
    int L = (int)pl.l_step, C = (int)pl.c, dt = (int)pl.dt, is64 = ids64 ? 1 : 0;
    CUdeviceptr pv = ws + (CUdeviceptr)pl.pv_off, pi = ws + (CUdeviceptr)pl.pi_off;
    void *p1[7] = {&logits, &pv, &pi, &V, &L, &C, &dt};
    if (rt_sk_do_launch(st, cx->fn[SK_FN_AM1], (unsigned)pl.gx1, (unsigned)pl.gy1, 256u, 0u, p1, "XFORM_ARGMAX(pass1)",
                        errcode, errbuf, errsz) < 0)
        return -1;
    void *p2[10] = {&pv, &pi, &ids, &N, &C, &ids_ld, &pos, &wr_off, &T, &is64};
    return rt_sk_do_launch(st, cx->fn[SK_FN_AM2], (unsigned)pl.gx2, 1u, 128u, 0u, p2, "XFORM_ARGMAX(pass2)", errcode,
                           errbuf, errsz);
}

/* Skinny-M GEMM y[M,N] = x[M,K] @ w[N,K]^T for 2 <= M <= 8 (packed rows, alpha 1, beta 0). */
static int rt_sk_gemm(RtState *st, RtDtype dt_in, RtDtype dt_out, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y,
                      int M, int N, int K, char *errcode, char *errbuf, size_t errsz) {
    RtSkGemmReq rq = {(int64_t)dt_in, (int64_t)dt_out, (int64_t)(uint64_t)x, (int64_t)(uint64_t)w, M, N, K};
    RtSkGemmPlan pl = {0};
    if (!sk_as_plan_gemm((const uint8_t *)&rq, (int64_t)sizeof(rq), (uint8_t *)&pl, (int64_t)sizeof(pl))) return 0;
    RtSkinnyCtx *cx = rt_sk_ctx(st);
    if (!cx) return 0;
    CUdeviceptr ws = pl.need_scratch ? rt_sk_scratch(st, cx) : 0;
    int S = ws ? (int)pl.max_splits : 1;
    CUdeviceptr cnt = ws;
    ws += ws ? SK_CNT_BYTES : 0;
    int of32 = (int)pl.of32;
    void *p[10] = {&x, &w, &y, &ws, &cnt, &M, &N, &K, &S, &of32};
    return rt_sk_do_launch(st, cx->fn[pl.is_bf ? pl.fn_idx : SK_FN_F32], (unsigned)pl.tiles, (unsigned)S,
                           pl.is_bf ? (unsigned)pl.bx : 128u, 0u, p,
                           pl.is_bf ? "XFORM_GEMM(skinny bf16)" : "XFORM_GEMM(skinny f32)", errcode, errbuf, errsz);
}

/* -------------------------------------------------------------------------
 * Strict IEEE FP32 skinny-M GEMM (1 <= M <= 64, NT and NN, arbitrary alpha/beta/ld).
 * Controlled by ALIEN_ML_SKINNY_GEMM: 0 = off (cuBLAS baseline), 1 = auto (default), 2 = force on.
 * In-CTA warp split-K requires zero scratch buffers and is 100% CUDA Graph capture/replay safe.
 * ------------------------------------------------------------------------- */
static int rt_sk_f32_mode(void) {
    static int cached = -1;
    int m = __atomic_load_n(&cached, __ATOMIC_RELAXED);
    if (m >= 0) return m;
    const char *v = getenv("ALIEN_ML_SKINNY_GEMM");
    m = (int)sk_as_parse_f32_mode((const uint8_t *)(v ? v : ""), v ? (int64_t)strlen(v) : 0);
    __atomic_store_n(&cached, m, __ATOMIC_RELAXED);
    return m;
}

static RtSkinnyCtx *rt_sk_f32_ctx(RtState *st) {
    RtSkinnyCtx *cx = rt_sk_ctx(st);
    if (!cx || cx->mod_f32) return cx;
    if (cx->f32_load_error || st->cu.is_capturing) return NULL;
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    cx->f32_load_error = -1;
    return NULL;
#else
    static const char *const names[SK_F32_FN_COUNT] = {"alien_sk_f32_gemv_nt",  "alien_sk_f32_gemv_nn",
                                                       "alien_sk_f32_nt_16x16", "alien_sk_f32_nn_16x16",
                                                       "alien_sk_f32_nt_16x32", "alien_sk_f32_nn_16x32"};
    CUmodule mod = NULL;
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_CUDA_SKINNY_F32_PTX, 0, NULL, NULL);
    return rt_sk_load_fns(st, r, mod, names, SK_F32_FN_COUNT, cx->fn_f32, &cx->mod_f32, &cx->f32_load_error) ? cx : NULL;
#endif
}

/* Pre-loads the F32 skinny-M and BF16 fused GEMM+SwiGLU modules eagerly outside capture (called
 * from rt_cublas_init) so even a session whose very first GEMM occurs inside CUDA Graph capture
 * uses the exact same kernel as eager execution (preserving bitwise eager == replay parity). */
static RtSkinnyCtx *rt_sk_swiglu_ctx(RtState *st);
static void rt_sk_f32_preinit(RtState *st) {
    if (!st || st->cu.is_capturing) return;
    if (rt_sk_f32_mode() != 0) (void)rt_sk_f32_ctx(st);
    (void)rt_sk_swiglu_ctx(st);
}

/* Shared arch predicate for fused BF16 GEMM+SwiGLU (sm_80..sm_99; Blackwell sm_100+ uses cuBLASLt). */
static bool rt_sk_swiglu_arch_ok(const RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_mock) return false;
    return sk_as_swiglu_arch_ok((const uint8_t *)st->sm_arch, (int64_t)strlen(st->sm_arch)) != 0;
}

static RtSkinnyCtx *rt_sk_swiglu_ctx(RtState *st) {
    RtSkinnyCtx *cx = rt_sk_ctx(st);
    if (!cx || cx->mod_swiglu) return cx;
    if (cx->swiglu_load_error || st->cu.is_capturing) return NULL;
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    cx->swiglu_load_error = -1;
    return NULL;
#else
    int major = 0, optin = 0;
    if (!st->cu.cuDeviceGetAttribute || !st->cu.cuFuncSetAttribute ||
        st->cu.cuDeviceGetAttribute(&major, 75, st->cu.dev) != CUDA_SUCCESS || major < 8) {
        cx->swiglu_load_error = -2;
        return NULL;
    }
    CUmodule mod = NULL, loaded = NULL;
    CUfunction fn_rope = NULL;
    const char *rope_nm = "alien_sk_rope_qkv_bshd";
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_CUDA_BF16_GEMM_SWIGLU_PTX, 0, NULL, NULL);
    if (!rt_sk_load_fns(st, r, mod, &rope_nm, 1, &fn_rope, &loaded, &cx->swiglu_load_error) || !fn_rope) {
        if (loaded) (void)st->cu.cuModuleUnload(loaded);
        if (!cx->swiglu_load_error) cx->swiglu_load_error = -3;
        return NULL;
    }
    if (rt_sk_swiglu_arch_ok(st)) {
        CUfunction fn_m32 = NULL, fn_sw = NULL;
        if (st->cu.cuModuleGetFunction(&fn_m32, loaded, "alien_sk_bf16_gemm_swiglu_m32") == CUDA_SUCCESS && fn_m32)
            cx->fn_swiglu_m32 = fn_m32;
        if (st->cu.cuDeviceGetAttribute(&optin, 97, st->cu.dev) == CUDA_SUCCESS && optin >= (int)SK_SWIGLU_SMEM_BYTES &&
            st->cu.cuModuleGetFunction(&fn_sw, loaded, "alien_sk_bf16_gemm_swiglu_128x80") == CUDA_SUCCESS && fn_sw &&
            st->cu.cuFuncSetAttribute(fn_sw, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
                                      (int)SK_SWIGLU_SMEM_BYTES) == CUDA_SUCCESS) {
            (void)st->cu.cuFuncSetAttribute(fn_sw, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100);
            cx->fn_swiglu = fn_sw;
        }
    }
    cx->mod_swiglu = loaded;
    cx->fn_rope_qkv = fn_rope;
    return cx;
#endif
}

/* Reports whether the fused M<=32 BF16 GEMM+SwiGLU kernel (12 KiB static SMEM) is loaded and ready. */
static int rt_sk_swiglu_m32_avail(RtState *st) {
    RtSkinnyCtx *cx = rt_sk_swiglu_arch_ok(st) ? rt_sk_swiglu_ctx(st) : NULL;
    return (cx && cx->fn_swiglu_m32) ? 1 : 0;
}

/* Reports whether the fused 128x80 BF16 GEMM+SwiGLU kernel (110592 B opt-in SMEM) is loaded and ready. */
static int rt_sk_swiglu_128x80_avail(RtState *st) {
    RtSkinnyCtx *cx = rt_sk_swiglu_arch_ok(st) ? rt_sk_swiglu_ctx(st) : NULL;
    return (cx && cx->fn_swiglu) ? 1 : 0;
}

/* Reports whether any fused BF16 GEMM+SwiGLU kernel (m32 or 128x80) is available on this device. */
static int rt_sk_swiglu_avail(RtState *st) {
    return (rt_sk_swiglu_m32_avail(st) || rt_sk_swiglu_128x80_avail(st)) ? 1 : 0;
}

/* Reports how many DT_F32 prefill launches used a cuBLASLt INPLACE split-K (>1) plan. */
static uint64_t rt_sk_f32_inplace_hits(const RtState *st) {
    return (st && st->cu.skinny) ? ((const RtSkinnyCtx *)st->cu.skinny)->f32_inplace_hits : 0;
}

/* Reports the RT_LT_ALGO_SPLITK_NUM (>1) of the most recent DT_F32 INPLACE split-K launch. */
static int rt_sk_f32_inplace_last_splitk(const RtState *st) {
    return (st && st->cu.skinny) ? ((const RtSkinnyCtx *)st->cu.skinny)->f32_inplace_last_splitk : 0;
}

/* Reports how many fused BF16 GEMM+SwiGLU launches executed the M<=32 kernel. */
static uint64_t rt_sk_swiglu_m32_hits(const RtState *st) {
    return (st && st->cu.skinny) ? ((const RtSkinnyCtx *)st->cu.skinny)->swiglu_m32_hits : 0;
}

/* Fused single-launch GQA prefill NeoX RoPE + V-split in native BSHD layout.
 * Returns 1 (launched), -1 (error), or 0 (caller falls back to 2x XFORM_ROPE_FWD). */
static int rt_sk_rope_qkv_bshd(RtState *st, CUdeviceptr qkv, CUdeviceptr q_out, CUdeviceptr k_out,
                               CUdeviceptr v_out, CUdeviceptr cos_tab, CUdeviceptr sin_tab,
                               int S, int Hq, int Hkv, int Dh, int ld, int pos_off, bool is_bf16,
                               char *errcode, char *errbuf, size_t errsz) {
    int64_t gy = sk_as_plan_rope_qkv(S, Hq, Hkv, Dh);
    if (gy <= 0) return 0;
    RtSkinnyCtx *cx = rt_sk_swiglu_ctx(st);
    if (!cx || !cx->fn_rope_qkv) return 0;
    int bf = is_bf16 ? 1 : 0;
    void *p[13] = {&qkv, &q_out, &k_out, &v_out, &cos_tab, &sin_tab, &S, &Hq, &Hkv, &Dh, &ld, &pos_off, &bf};
    return rt_sk_do_launch(st, cx->fn_rope_qkv, (unsigned)S, (unsigned)gy, 128u, 0u, p, "XFORM_ROPE_QKV_BSHD", errcode,
                           errbuf, errsz);
}

/* Fused BF16 Tensor-Core Gate+Up GEMM + SwiGLU:
 *   Y[M, F] = silu(X[M, K] @ W[0..F, K]^T) * (X[M, K] @ W[F..2F, K]^T).
 * Precision contract: when launched (16 <= M <= 128, K >= 64, K % 64 == 0), SiLU is applied
 * directly to the FP32 GEMM accumulators before final BF16 store (higher intermediate precision,
 * avoiding BF16 overflow/underflow of intermediate gate/up values), whereas the 2-step fallback
 * rounds intermediate gate/up through BF16 scratch before XFORM_SWIGLU_FWD.
 * Returns 1 (launched), -1 (error), or 0 (caller runs GEMM + SwiGLU fallback). */
static int rt_sk_bf16_gemm_swiglu(RtState *st, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y,
                                  int M, int F, int K, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_sk_swiglu_arch_ok(st)) return 0;
    /* Run shape and alignment eligibility checks before loading the SwiGLU CUDA module. */
    RtSkSwigluReq rq = {1, 1, 1, (int64_t)(uint64_t)x, (int64_t)(uint64_t)w, (int64_t)(uint64_t)y, M, F, K};
    RtSkSwigluPlan pl = {0};
    if (!sk_as_plan_swiglu((const uint8_t *)&rq, (int64_t)sizeof(rq), (uint8_t *)&pl, (int64_t)sizeof(pl))) return 0;
    RtSkinnyCtx *cx = rt_sk_swiglu_ctx(st);
    if (!cx) return 0;
    rq.has_m32 = cx->fn_swiglu_m32 ? 1 : 0;
    rq.has_128x80 = cx->fn_swiglu ? 1 : 0;
    if (!sk_as_plan_swiglu((const uint8_t *)&rq, (int64_t)sizeof(rq), (uint8_t *)&pl, (int64_t)sizeof(pl))) return 0;
    CUfunction fn = pl.used_m32 ? cx->fn_swiglu_m32 : cx->fn_swiglu;
    void *p[6] = {&x, &w, &y, &M, &F, &K};
    int rc = rt_sk_do_launch(st, fn, (unsigned)pl.grid, 1u, 256u, (unsigned)pl.smem, p, "XFORM_GEMM_SWIGLU", errcode,
                             errbuf, errsz);
    if (rc > 0 && pl.used_m32) cx->swiglu_m32_hits++;
    return rc;
}

/* Records that the currently capturing CUDA Graph depends on a static-weight K-major copy
 * from the given epoch, so CGRAPH_RUN refuses replay if XFORM_STATIC_WEIGHTS is later revoked. */
static void rt_sk_cgraph_record_static(RtState *st, uint64_t epoch) {
    if (!st || !st->cu.is_capturing || st->cu.capturing_gid <= 0 || st->cu.capturing_gid >= RT_MAX_CGRAPHS) return;
    RtCudaGraph *cg = &st->cgraphs[st->cu.capturing_gid];
    cg->uses_static_kmajor = true;
    cg->static_kmajor_epoch = epoch;
}

/* Fails closed before replaying any CUDA Graph whose captured K-major FP32 weights were revoked. */
static bool rt_sk_cgraph_validate(RtState *st, const RtCudaGraph *cg,
                                  char *errcode, char *errbuf, size_t errsz) {
    if (!cg) return true;
    const RtSkinnyCtx *cx = st ? (const RtSkinnyCtx *)st->cu.skinny : NULL;
    if (!sk_as_cgraph_ok(cg->uses_static_kmajor ? 1 : 0, (int64_t)cg->static_kmajor_epoch, cx ? 1 : 0,
                         (cx && cx->static_weights) ? 1 : 0, cx ? (int64_t)cx->static_epoch : 0)) {
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_STALE_HANDLE",
                              "CUDA Graph captured static FP32 weights that were revoked; free and recapture");
    }
    return true;
}

/* Declares (or revokes) static immutable inference weights for this session. When enabled,
 * FP32 M > 8 prefill GEMMs may cache K-major weight copies when NN times faster. When revoked,
 * static_epoch advances (invalidating every prior copy and refusing CGRAPH_RUN on previously
 * captured static-weight graphs) and cached K-major plans are reset so subsequent mutable or
 * re-enabled GEMMs never read stale copies. */
static bool rt_sk_set_static_weights(RtState *st, bool enable, char *errcode, char *errbuf, size_t errsz) {
    if (!st || st->cu.is_capturing)
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_STATE",
                              "XFORM_STATIC_WEIGHTS cannot be called during CUDA Graph capture");
    if (st->poisoned)
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "XFORM_STATIC_WEIGHTS: session is poisoned");
    if (!st->is_cuda || (!enable && !st->cu.skinny)) return true;
    if (!st->cu.loaded || st->cu.is_mock)
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "XFORM_STATIC_WEIGHTS requires a live CUDA driver");
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_NO_CUDA", "skinny_gemm built without generated PTX overlay");
#else
    RtSkinnyCtx *cx = rt_sk_ctx(st);
    if (!cx) {
        const RtSkinnyCtx *peek = (const RtSkinnyCtx *)st->cu.skinny;
        bool oom = !peek || peek->load_error == RT_CUDA_ERROR_OUT_OF_MEMORY;
        return rt_cgraph_fail(errcode, errbuf, errsz, oom ? "ERR_OOM" : "ERR_UNSUPPORTED",
                              oom ? "XFORM_STATIC_WEIGHTS: out of memory loading skinny PTX module"
                                  : "XFORM_STATIC_WEIGHTS: failed to load skinny PTX module");
    }
    cx->static_weights = enable;
    if (!enable) {
        cx->static_epoch++;
        (void)w8f_sk_reset_km_plans((uint8_t *)cx->plans, (int64_t)sizeof(cx->plans), cx->n_plans);
        if (cx->n_km) rt_sk_km_sweep(st, cx);
    }
    return true;
#endif
}

/* Returns 1 (launched), -1 (launch error), or 0 (caller keeps existing path / cuBLAS).
 * defer_m2_8_nt: true when called from rt_xf_gemm (where legacy rt_sk_gemm M=2..8 NT follows),
 * false when called from rt_cublas_gemm (which has no legacy M=2..8 NT fallback). */
static int rt_sk_gemm_f32(RtState *st, CUdeviceptr a, CUdeviceptr b, CUdeviceptr c, int M, int N, int K, bool tb,
                          int lda, int ldb, int ldc, float alpha, float beta, bool defer_m2_8_nt,
                          char *errcode, char *errbuf, size_t errsz) {
    uint32_t abits = 0, bbits = 0;
    memcpy(&abits, &alpha, 4);
    memcpy(&bbits, &beta, 4);
    RtSkF32Req rq = {rt_sk_f32_mode(), defer_m2_8_nt ? 1 : 0, (int64_t)(uint64_t)a, (int64_t)(uint64_t)b,
                     M, N, K, tb ? 1 : 0, lda, ldb, ldc, (int64_t)abits, (int64_t)bbits};
    RtSkF32Plan pl = {0};
    if (!sk_as_plan_gemm_f32((const uint8_t *)&rq, (int64_t)sizeof(rq), (uint8_t *)&pl, (int64_t)sizeof(pl))) return 0;
    RtSkinnyCtx *cx = rt_sk_f32_ctx(st);
    if (!cx) return 0;
    int flags = (int)pl.flags;
    if (pl.is_gemv) {
        void *p[9] = {&a, &b, &c, &N, &K, &ldb, &alpha, &beta, &flags};
        return rt_sk_do_launch(st, cx->fn_f32[pl.fn_idx], (unsigned)pl.tiles, 1u, 128u, 0u, p,
                               tb ? "GEMM(skinny f32 gemv nt)" : "GEMM(skinny f32 gemv nn)", errcode, errbuf, errsz);
    }
    void *p[12] = {&a, &b, &c, &M, &N, &K, &lda, &ldb, &ldc, &alpha, &beta, &flags};
    return rt_sk_do_launch(st, cx->fn_f32[pl.fn_idx], (unsigned)pl.tiles, 1u, (unsigned)pl.bx, 0u, p,
                           tb ? "GEMM(skinny f32 nt)" : "GEMM(skinny f32 nn)", errcode, errbuf, errsz);
}

/* Prefill plan cache (FP32 / BF16, CUBLAS_COMPUTE_32F). */
typedef struct {
    RtLtOp op;
    RtLtLayout a, b, c;
    const void *pa, *pb;
} RtSkLtDesc;

static void rt_sk_lt_desc_free(struct RtCublasLt *lt, RtSkLtDesc *d) {
    if (d->c) lt->layout_destroy(d->c);
    if (d->b) lt->layout_destroy(d->b);
    if (d->a) lt->layout_destroy(d->a);
    if (d->op) lt->op_destroy(d->op);
    memset(d, 0, sizeof(*d));
}

/* Four equivalent formulations of y[M,N] = x[M,K] @ w[N,K]^T (w is wt[K,N] for the KM_* kinds):
 *   LT_COL  D[N,M] = op_T(w as col [K,N]) * x(col [K,M])        (the classic column-major mapping)
 *   LT_ROW  D[M,N] = x(row [M,K]) * op_T(w row [N,K]), every layout row-major
 *   KM_COL  D[N,M] = wt(col [N,K]) * x(col [K,M])                (NN on the K-major copy)
 *   KM_ROW  D[M,N] = x(row [M,K]) * wt(row [K,N]), every layout row-major */
static bool rt_sk_lt_desc(RtState *st, RtSkinnyCtx *cx, const RtSkPlan *p, int kind, CUdeviceptr x,
                          CUdeviceptr w, RtSkLtDesc *d) {
    struct RtCublasLt *lt = st->cublaslt;
    const cudaDataType_t dt = p->dt == DT_BF16 ? CUDA_R_16BF : CUDA_R_32F;
    memset(d, 0, sizeof(*d));
    int64_t kf = (int64_t)kind | ((p->tb ? 1 : 0) << 8) | ((cx->layout_set ? 1 : 0) << 9);
    RtSkLtDescPlan g = {0};
    if (!sk_as_plan_lt_desc(kf, p->m, p->n, p->k, (uint8_t *)&g, (int64_t)sizeof(g))) return false;
    int32_t ta = (int32_t)g.ta, tb = (int32_t)g.tb_op, order = 1;
    cublasStatus_t s = lt->op_create(&d->op, CUBLAS_COMPUTE_32F, CUDA_R_32F);
    if (s == CUBLAS_STATUS_SUCCESS) s = lt->op_set(d->op, RT_LT_DESC_TRANSA, &ta, sizeof(ta));
    if (s == CUBLAS_STATUS_SUCCESS) s = lt->op_set(d->op, RT_LT_DESC_TRANSB, &tb, sizeof(tb));
    RtLtLayout *lays[3] = {&d->a, &d->b, &d->c};
    const int64_t dims[3][3] = {{g.ar, g.ac, g.lda}, {g.br, g.bc, g.ldb}, {g.cr, g.cc, g.ldc}};
    for (int i = 0; i < 3 && s == CUBLAS_STATUS_SUCCESS; ++i) {
        s = lt->layout_create(lays[i], dt, (uint64_t)dims[i][0], (uint64_t)dims[i][1], dims[i][2]);
        if (s == CUBLAS_STATUS_SUCCESS && g.row) s = cx->layout_set(*lays[i], 1, &order, sizeof(order));
    }
    if (s != CUBLAS_STATUS_SUCCESS) {
        rt_sk_lt_desc_free(lt, d);
        return false;
    }
    d->pa = (const void *)(uintptr_t)(g.row ? x : w);
    d->pb = (const void *)(uintptr_t)(g.row ? w : x);
    return true;
}

/* One cuBLASLt launch: 1 launched, 0 nothing launched (a workspace algorithm found no graph lease or
 * stream workspace), -1 the library refused or failed (*status). Eager calls use the stream
 * workspace, captures the graph's private lease. */
static int rt_sk_lt_run(RtState *st, const RtSkLtDesc *d, CUdeviceptr y, const RtLtAlgo *algo, size_t bytes,
                        cublasStatus_t *status) {
    struct RtCublasLt *lt = st->cublaslt;
    CUdeviceptr ws = 0;
    if (bytes) {
        if (st->cu.is_capturing)
            ws = rt_lt_claim_graph_workspace(st);
        else {
            char details[256];
            RtLtStreamBufs *bufs = rt_lt_stream_bufs(st, details, sizeof(details));
            ws = bufs ? bufs->workspace : 0;
            rt_lt_warm_graph_workspace(st);
        }
        if (!ws) return 0;
    }
    const float alpha = 1.0f, beta = 0.0f;
    void *out = (void *)(uintptr_t)y;
    *status = lt->matmul(lt->handle, d->op, &alpha, d->pa, d->a, d->pb, d->b, &beta, out, d->c, out, d->c, algo,
                         (void *)(uintptr_t)ws, bytes, st->cu.stream);
    return *status == CUBLAS_STATUS_SUCCESS ? 1 : -1;
}

/* Classic cuBLAS launch with the XFORM math policy (default math: FP32 compute, never TF32). wt != 0
 * selects the NN GEMM on the K-major weight copy wt[K, N] (eager timing only). */
static cublasStatus_t rt_sk_classic(RtState *st, const RtSkPlan *p, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y,
                                    CUdeviceptr wt) {
    const float one = 1.0f, zero = 0.0f;
    CublasApi *cb = &st->cublas;
    int M = p->m, N = p->n, K = p->k;
    cublasStatus_t s;
    bool mm = cb->cublasSetMathMode && cb->cublasSetMathMode(cb->handle, CUBLAS_DEFAULT_MATH) == CUBLAS_STATUS_SUCCESS;
    if (wt || !p->tb)
        s = cb->cublasSgemm_v2(cb->handle, CUBLAS_OP_N, CUBLAS_OP_N, N, M, K, &one,
                               (const float *)(uintptr_t)(wt ? wt : w), N, (const float *)(uintptr_t)x, K, &zero,
                               (float *)(uintptr_t)y, N);
    else if (p->dt == DT_F32)
        s = cb->cublasSgemm_v2(cb->handle, CUBLAS_OP_T, CUBLAS_OP_N, N, M, K, &one, (const float *)(uintptr_t)w, K,
                               (const float *)(uintptr_t)x, K, &zero, (float *)(uintptr_t)y, N);
    else
        s = cb->cublasGemmEx(cb->handle, CUBLAS_OP_T, CUBLAS_OP_N, N, M, K, &one, (const void *)(uintptr_t)w,
                             CUDA_R_16BF, K, (const void *)(uintptr_t)x, CUDA_R_16BF, K, &zero, (void *)(uintptr_t)y,
                             CUDA_R_16BF, N, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT_TENSOR_OP);
    if (mm && cb->cublasSetMathMode(cb->handle, CUBLAS_PEDANTIC_MATH) != CUBLAS_STATUS_SUCCESS) {
        st->poisoned = true;
        return (cublasStatus_t)14;
    }
    return s;
}

/* One launch of a candidate (d == NULL: classic cuBLAS, wt != 0: classic NN on the K-major copy). */
static cublasStatus_t rt_sk_launch_cand(RtState *st, const RtSkLtDesc *d, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y,
                                        const RtLtAlgo *algo, size_t bytes, const RtSkPlan *p, CUdeviceptr wt) {
    if (!d) return rt_sk_classic(st, p, x, w, y, wt);
    cublasStatus_t s = CUBLAS_STATUS_SUCCESS;
    return rt_sk_lt_run(st, d, y, algo, bytes, &s) == 0 ? (cublasStatus_t)15 : s;
}

/* Records ev1, waits up to deadline, and returns elapsed ms from ev0 (INFINITY on timeout or error). */
static float rt_sk_event_ms(RtState *st, RtSkinnyCtx *cx, uint64_t deadline) {
    if (st->cu.cuEventRecord(cx->ev1, st->cu.stream) != CUDA_SUCCESS) {
        st->poisoned = true;
        return INFINITY;
    }
    if (!rt_lt_wait_event(st, cx->ev1, deadline)) return INFINITY;
    float ms = 0.0f;
    if (st->cu.cuEventElapsedTime(&ms, cx->ev0, cx->ev1) != CUDA_SUCCESS) {
        st->poisoned = true;
        return INFINITY;
    }
    return ms;
}

/* Mean GPU time of SK_TUNE_REPS launches after one warmup. Each timed launch starts from a cold L2
 * (SK_FLUSH_BYTES are written first, untimed), as in a real model where every layer streams new
 * weights; repeating one weight would favour candidates that hit L2. INFINITY when the candidate is
 * refused, the deadline passes (events are polled, never waited on blindly) or a launch fails; a
 * failure that is not a refusal poisons the session (it may be an asynchronous fault). */
static float rt_sk_time(RtState *st, RtSkinnyCtx *cx, const RtSkLtDesc *d, CUdeviceptr x, CUdeviceptr w,
                        CUdeviceptr y, const RtLtAlgo *algo, size_t bytes, const RtSkPlan *p, uint64_t deadline,
                        CUdeviceptr wt, float prune_ms) {
    float total = 0.0f;
    for (int i = 0; i <= SK_TUNE_REPS; ++i) {
        if (!rt_lt_budget_left(deadline)) return INFINITY;
        if (cx->flush && st->cu.cuMemsetD8Async(cx->flush, (unsigned char)i, SK_FLUSH_BYTES, st->cu.stream) != CUDA_SUCCESS) {
            st->poisoned = true;
            return INFINITY;
        }
        if (i > 0 && st->cu.cuEventRecord(cx->ev0, st->cu.stream) != CUDA_SUCCESS) {
            st->poisoned = true;
            return INFINITY;
        }
        cublasStatus_t s = rt_sk_launch_cand(st, d, x, w, y, algo, bytes, p, wt);
        if (s != CUBLAS_STATUS_SUCCESS) {
            if (s != (cublasStatus_t)15) st->poisoned = true;
            return INFINITY;
        }
        if (i == 0) continue;
        float ms = rt_sk_event_ms(st, cx, deadline);
        if (!isfinite(ms)) return INFINITY;
        if (i == 1 && ms > prune_ms) return ms;
        total += ms;
    }
    return total > 0.0f ? total / SK_TUNE_REPS : INFINITY;
}

static inline float rt_sk_time_classic(RtState *st, RtSkinnyCtx *cx, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y,
                                       const RtSkPlan *p, uint64_t dl, CUdeviceptr wt) {
    return rt_sk_time(st, cx, NULL, x, w, y, NULL, 0, p, dl, wt, INFINITY);
}

/* -------------------------------------------------------------------------
 * Opt-in static-weight mode (ALIEN_ML_STATIC_WEIGHTS=1): the caller declares that every FP32 [N, K]
 * B operand of a packed XFORM_GEMM (the weights of an inference deployment) is never written in place
 * after its first use, so a K-major copy may be kept and the GEMM run as NN (prefill and any M > 8
 * call). Each copy costs N*K*4 bytes of device memory outside the slot accounting. Copies are bound
 * to (slot, generation, base pointer): a freed or reallocated slot never reuses one, and stale copies
 * are released on the next eager call once no graph is live.
 * ------------------------------------------------------------------------- */
static void rt_sk_km_sweep_or_evict(RtState *st, RtSkinnyCtx *cx, int evict_idx) {
    if (cx->n_km <= 0) return;
    CUdeviceptr freed[SK_KMAJOR_SLOTS];
    RtW8fSkIo io = {cx->n_km, cx->static_weights ? 1 : 0, (int64_t)cx->static_epoch, evict_idx, RT_MAX_SLOTS, 0, 0, 0};
    if (w8f_sk_km_sweep_slots((uint8_t *)cx->km, (int64_t)sizeof(cx->km), (uint8_t *)cx->km_keys,
                              (int64_t)sizeof(cx->km_keys), (const uint8_t *)st->slots, (int64_t)sizeof(st->slots),
                              (uint8_t *)freed, (int64_t)sizeof(freed), (uint8_t *)&io, (int64_t)sizeof(io)) != 0)
        return;
    for (int64_t i = 0; i < io.v1; ++i) rt_sk_free_buf(st, freed[i]);
    cx->n_km = (int)io.v0;
    if (io.v2) rt_sk_km_ht(cx, -(int64_t)cx->n_km - 1);
}

static void rt_sk_km_sweep(RtState *st, RtSkinnyCtx *cx) {
    if (!st->cu.is_capturing && !rt_lt_graphs_live(st)) rt_sk_km_sweep_or_evict(st, cx, -1);
}

static RtSkKmajor *rt_sk_km_find(RtState *st, RtSkinnyCtx *cx, int slot, CUdeviceptr w, int N, int K) {
    if (slot < 0 || !st->slots[slot].in_use) return NULL;
    RtSkKmKey tgt = {slot, (int64_t)st->slots[slot].gen, (int64_t)cx->static_epoch, (int64_t)(uint64_t)w, N, K};
    int64_t idx = sk_as_km_find((const uint8_t *)cx->km_keys, (int64_t)sizeof(cx->km_keys), (const uint8_t *)cx->km_ht,
                                (int64_t)sizeof(cx->km_ht), (const uint8_t *)&tgt, (int64_t)sizeof(tgt));
    return (idx >= 0 && st->slots[slot].dev_ptr == w) ? &cx->km[idx] : NULL;
}

/* Builds the K-major copy wt[K, N] of w[N, K] (eager only) with a cuBLASLt transpose, keeping
 * SK_KMAJOR_RESERVE bytes of device memory free. Returns NULL when it cannot. */
static RtSkKmajor *rt_sk_km_build(RtState *st, RtSkinnyCtx *cx, int slot, CUdeviceptr w, int N, int K) {
    struct RtCublasLt *lt = st->cublaslt;
    if (st->cu.is_capturing || cx->n_km >= SK_KMAJOR_SLOTS || N <= 0 || K <= 0 || !st->cu.cuMemGetInfo_v2) return NULL;
    size_t fr = 0, total = 0;
    RtW8fSkIo bo = {0};
    if (st->cu.cuMemGetInfo_v2(&fr, &total) != CUDA_SUCCESS ||
        !w8f_sk_km_build_plan(0, cx->n_km, N, K, (int64_t)fr, (uint8_t *)&bo, (int64_t)sizeof(bo)))
        return NULL;
    size_t bytes = (size_t)bo.v0;
    CUdeviceptr wt = 0;
    if (st->cu.cuMemAlloc_v2(&wt, bytes) != CUDA_SUCCESS || !wt) return NULL;
    st->cuda_allocs++;
    RtLtTransform desc = NULL;
    RtLtLayout a = NULL, c = NULL;
    const int32_t trans = CUBLAS_OP_T;
    const float one = 1.0f, zero = 0.0f;
    cublasStatus_t s = lt->transform_create(&desc, CUDA_R_32F);
    if (s == CUBLAS_STATUS_SUCCESS) s = lt->transform_set(desc, RT_LT_TRANSFORM_TRANSA, &trans, sizeof(trans));
    if (s == CUBLAS_STATUS_SUCCESS) s = lt->layout_create(&a, CUDA_R_32F, (uint64_t)K, (uint64_t)N, K);
    if (s == CUBLAS_STATUS_SUCCESS) s = lt->layout_create(&c, CUDA_R_32F, (uint64_t)N, (uint64_t)K, N);
    if (s == CUBLAS_STATUS_SUCCESS)
        s = lt->transform(lt->handle, desc, &one, (const void *)(uintptr_t)w, a, &zero, NULL, NULL,
                          (void *)(uintptr_t)wt, c, st->cu.stream);
    if (c) lt->layout_destroy(c);
    if (a) lt->layout_destroy(a);
    if (desc) lt->transform_destroy(desc);
    if (s != CUBLAS_STATUS_SUCCESS || rt_cuda_sync(st) != CUDA_SUCCESS) {
        if (s == CUBLAS_STATUS_SUCCESS || s != (cublasStatus_t)15) st->poisoned = true;
        rt_sk_free_buf(st, wt);
        return NULL;
    }
    int idx = cx->n_km++;
    cx->km[idx] = (RtSkKmajor){
        .slot = slot, .gen = st->slots[slot].gen, .epoch = cx->static_epoch, .w = w, .wt = wt, .n = N, .k = K};
    cx->km_keys[idx] =
        (RtSkKmKey){slot, (int64_t)st->slots[slot].gen, (int64_t)cx->static_epoch, (int64_t)(uint64_t)w, N, K};
    rt_sk_km_ht(cx, idx);
    return &cx->km[idx];
}

/* Returns split-K count (> 1) iff algo is an active RT_LT_RED_INPLACE split-K algorithm, else 0. */
static int rt_sk_algo_f32_inplace_splitk(const struct RtCublasLt *lt, const RtLtAlgo *algo) {
    if (!lt || !lt->algo_cfg_get || !algo) return 0;
    uint32_t red = 0;
    int32_t splitk = 1;
    size_t got = 0;
    if (lt->algo_cfg_get(algo, RT_LT_ALGO_REDUCTION_SCHEME, &red, sizeof(red), &got) != CUBLAS_STATUS_SUCCESS ||
        red != (uint32_t)RT_LT_RED_INPLACE ||
        lt->algo_cfg_get(algo, RT_LT_ALGO_SPLITK_NUM, &splitk, sizeof(splitk), &got) != CUBLAS_STATUS_SUCCESS ||
        splitk <= 1)
        return 0;
    return (int)splitk;
}

/* Opt-in sanitizer/test knob: when ALIEN_ML_SK_PREFER_F32_INPLACE=1, DT_F32 M>=256 tuning
 * restricts to RT_LT_RED_INPLACE split-K (>1) candidates even under synccheck/racecheck barrier
 * instrumentation (where split-K measures artificially slower than non-split-K). Off in prod. */
static bool rt_sk_prefer_f32_inplace(void) {
    const char *env = getenv("ALIEN_ML_SK_PREFER_F32_INPLACE");
    return env && sk_as_prefer_inplace((const uint8_t *)env, (int64_t)strlen(env)) != 0;
}

static inline RtW8fSkIo rt_sk_prefill_query(int64_t kind, int64_t calls, RtDtype dt, int m, int wslot,
                                            uint64_t budget_ns, int64_t flags) {
    RtW8fSkIo in = {kind, calls, (int64_t)dt, m, wslot, (int64_t)budget_ns, flags, 0}, out = {0};
    if (w8f_sk_prefill_plan((const uint8_t *)&in, (int64_t)sizeof(in), (uint8_t *)&out, (int64_t)sizeof(out)) != 0)
        return (RtW8fSkIo){0};
    return out;
}

static int rt_sk_lt_heur(struct RtCublasLt *lt, const RtSkLtDesc *d, RtLtPreference pref, int max_c,
                         RtLtHeuristic *cand) {
    int count = 0;
    RtLtPreference ps[2] = {pref, lt->pref};
    for (int i = 0; i < (pref == lt->pref ? 1 : 2) && count <= 0; ++i)
        if (lt->heuristic(lt->handle, d->op, d->a, d->b, d->c, d->c, ps[i], max_c, cand, &count) !=
            CUBLAS_STATUS_SUCCESS)
            count = 0;
    return count;
}

/* Times every heuristic candidate of one formulation, keeping the best in *plan / *best. */
static void rt_sk_tune_kind(RtState *st, RtSkinnyCtx *cx, int kind, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y,
                            RtSkPlan *plan, float *best, uint64_t deadline) {
    struct RtCublasLt *lt = st->cublaslt;
    RtSkLtDesc d;
    if (!rt_sk_lt_desc(st, cx, plan, kind, x, w, &d)) return;
    RtLtHeuristic cand[SK_LT_CANDIDATES];
    int64_t pfl = (rt_sk_prefer_f32_inplace() ? 8 : 0) | (lt->pref16 ? 16 : 0) | (rt_gemm_fp32_reduction() ? 32 : 0);
    RtW8fSkIo po = rt_sk_prefill_query(0, 0, plan->dt, plan->m, 0, 0, pfl);
    bool force_inplace = (po.v3 & 4) != 0;
    int count = rt_sk_lt_heur(lt, &d, (po.v3 & 8) ? lt->pref16 : lt->pref, SK_LT_CANDIDATES, cand);
    for (int i = 0; i < count && !st->poisoned && rt_lt_budget_left(deadline); ++i) {
        if (cand[i].state != CUBLAS_STATUS_SUCCESS || cand[i].workspace_size > RT_LT_WORKSPACE_BYTES) continue;
        if (force_inplace) {
            if (rt_sk_algo_f32_inplace_splitk(lt, &cand[i].algo) <= 1) continue;
            cublasStatus_t s = rt_sk_launch_cand(st, &d, x, w, y, &cand[i].algo, cand[i].workspace_size, plan, 0);
            if (s != CUBLAS_STATUS_SUCCESS) {
                if (s != (cublasStatus_t)15) st->poisoned = true;
                continue;
            }
            if (st->cu.cuEventRecord(cx->ev1, st->cu.stream) != CUDA_SUCCESS || !rt_lt_wait_event(st, cx->ev1, deadline))
                break;
            *best = 0.0f;
            plan->kind = kind;
            plan->algo = cand[i].algo;
            plan->ws = cand[i].workspace_size;
            break;
        }
        float ms =
            rt_sk_time(st, cx, &d, x, w, y, &cand[i].algo, cand[i].workspace_size, plan, deadline, 0, *best * 1.25f);
        if (ms < *best) {
            *best = ms;
            plan->kind = kind;
            plan->algo = cand[i].algo;
            plan->ws = cand[i].workspace_size;
        }
    }
    rt_sk_lt_desc_free(lt, &d);
}

/* One eager launch through the shared cuBLASLt route seeds its descriptor (and its no-workspace
 * algorithm), so a later capture that finds no graph workspace lease for the plan can still fall back. */
static void rt_sk_seed_shared(RtState *st, const RtSkPlan *p, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y) {
    int64_t nx = (int64_t)p->m * p->k, nw = (int64_t)p->n * p->k, ny = (int64_t)p->m * p->n;
    size_t es = rt_dtype_size(p->dt);
    RtSlot xs = {.dtype = p->dt, .numel = nx, .nbytes = (size_t)nx * es, .is_cuda = true, .dev_ptr = x};
    RtSlot ws = {.dtype = p->dt, .numel = nw, .nbytes = (size_t)nw * es, .is_cuda = true, .dev_ptr = w};
    RtSlot ys = {.dtype = p->dt, .numel = ny, .nbytes = (size_t)ny * es, .is_cuda = true, .dev_ptr = y};
    char details[256];
    if (rt_cublaslt_gemm(st, &xs, &ws, &ys, p->m, p->n, p->k, false, p->tb, p->k, p->tb ? p->k : p->n, p->n, details,
                         sizeof(details)) < 0)
        st->poisoned = true;
}

/* Times n_rep consecutive launches with NO L2 flush (for A-B-B-A head-to-head on large compute-bound GEMMs). */
static float rt_sk_time_burst(RtState *st, RtSkinnyCtx *cx, const RtSkLtDesc *d, CUdeviceptr x, CUdeviceptr w,
                              CUdeviceptr y, const RtLtAlgo *algo, size_t bytes, const RtSkPlan *p,
                              uint64_t deadline, int n_rep) {
    if (!rt_lt_budget_left(deadline)) return INFINITY;
    if (st->cu.cuEventRecord(cx->ev0, st->cu.stream) != CUDA_SUCCESS) {
        st->poisoned = true;
        return INFINITY;
    }
    for (int i = 0; i < n_rep; ++i) {
        cublasStatus_t s = rt_sk_launch_cand(st, d, x, w, y, algo, bytes, p, 0);
        if (s != CUBLAS_STATUS_SUCCESS) {
            if (s != (cublasStatus_t)15) st->poisoned = true;
            return INFINITY;
        }
    }
    float ms = rt_sk_event_ms(st, cx, deadline);
    return (ms > 0.0f && isfinite(ms)) ? (ms / (float)n_rep) : INFINITY;
}

/* 3-round interleaved A-B-B-A head-to-head burst comparison; returns median(A)/median(B) or 0.0f on failure. */
static float rt_sk_abba_ratio(RtState *st, RtSkinnyCtx *cx, const RtSkLtDesc *da, const RtLtAlgo *aa, size_t wa,
                              const RtSkLtDesc *db, const RtLtAlgo *ab, size_t wb, CUdeviceptr x, CUdeviceptr w,
                              CUdeviceptr y, const RtSkPlan *p, uint64_t deadline, int n_rep) {
    float ra[6], rb[6];
    static const int ord[4] = {0, 1, 1, 0};
    for (int r = 0; r < 3; ++r) {
        int ia = r * 2, ib = r * 2;
        for (int s = 0; s < 4; ++s) {
            bool is_b = ord[s] != 0;
            float t = rt_sk_time_burst(st, cx, is_b ? db : da, x, w, y, is_b ? ab : aa, is_b ? wb : wa, p, deadline,
                                       n_rep);
            if (!isfinite(t) || st->poisoned) return 0.0f;
            if (is_b) rb[ib++] = t;
            else ra[ia++] = t;
        }
    }
    (void)sk_as_sort6_u32((uint8_t *)ra, (int64_t)sizeof(ra));
    (void)sk_as_sort6_u32((uint8_t *)rb, (int64_t)sizeof(rb));
    return (ra[2] + ra[3]) / (rb[2] + rb[3]);
}

static bool rt_sk_tune_bf16_abba(RtState *st, RtSkinnyCtx *cx, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y,
                                 RtSkPlan *plan, uint64_t deadline) {
    struct RtCublasLt *lt = st->cublaslt;
    RtSkLtDesc d_col, d_inc;
    bool has_inc = (plan->kind == SK_PLAN_LT_COL || plan->kind == SK_PLAN_LT_ROW), confirmed = false;
    if (!rt_sk_lt_desc(st, cx, plan, SK_PLAN_LT_COL, x, w, &d_col)) return false;
    if (has_inc && !rt_sk_lt_desc(st, cx, plan, plan->kind, x, w, &d_inc)) {
        rt_sk_lt_desc_free(lt, &d_col);
        return false;
    }
    const RtSkLtDesc *inc_d = has_inc ? &d_inc : NULL;
    const RtLtAlgo *inc_a = has_inc ? &plan->algo : NULL;
    size_t inc_w = has_inc ? plan->ws : 0;
    RtLtHeuristic cand[16];
    int count = rt_sk_lt_heur(lt, &d_col, (lt->pref16 && !rt_gemm_fp32_reduction()) ? lt->pref16 : lt->pref, 16, cand);
    int n_rep = (int)sk_as_abba_reps(plan->m, plan->n, plan->k), lim = count > 8 ? 8 : count, win_i = -1;
    float best_gain = 1.0f;
    if (count > 0 && isfinite(rt_sk_time_burst(st, cx, inc_d, x, w, y, inc_a, inc_w, plan, deadline, 2)) &&
        !st->poisoned) {
        for (int i = 0; i < lim && !st->poisoned && rt_lt_budget_left(deadline); ++i) {
            if (cand[i].state != CUBLAS_STATUS_SUCCESS || cand[i].workspace_size > RT_LT_WORKSPACE_BYTES ||
                !isfinite(rt_sk_time_burst(st, cx, &d_col, x, w, y, &cand[i].algo, cand[i].workspace_size, plan,
                                           deadline, 1)))
                continue;
            float gain = rt_sk_abba_ratio(st, cx, inc_d, inc_a, inc_w, &d_col, &cand[i].algo, cand[i].workspace_size, x,
                                          w, y, plan, deadline, n_rep);
            if (st->poisoned) {
                win_i = -1;
                break;
            }
            if (gain > 1.012f && gain > best_gain) {
                best_gain = gain;
                win_i = i;
            }
        }
        if (win_i >= 0 && !st->poisoned && rt_lt_budget_left(deadline) &&
            rt_sk_abba_ratio(st, cx, inc_d, inc_a, inc_w, &d_col, &cand[win_i].algo, cand[win_i].workspace_size, x, w,
                             y, plan, deadline, n_rep) > 1.010f &&
            !st->poisoned) {
            plan->kind = SK_PLAN_LT_COL;
            plan->algo = cand[win_i].algo;
            plan->ws = cand[win_i].workspace_size;
            confirmed = true;
        }
    }
    if (has_inc) rt_sk_lt_desc_free(lt, &d_inc);
    rt_sk_lt_desc_free(lt, &d_col);
    return confirmed;
}

/* Builds the plan for one hot shape (eager only), within SK_TUNE_BUDGET_NS of GPU wall time. Work
 * queued earlier must drain within SK_TUNE_DRAIN_NS, else the tuning is retried on a later call
 * (at most SK_TUNE_TRIES times). A candidate must beat classic cuBLAS by 0.5%, and again on a
 * confirming re-time against a fresh classic time, to replace it, so timing noise never flips it. */
static void rt_sk_tune(RtState *st, RtSkinnyCtx *cx, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y, RtSkPlan *plan,
                       int wslot) {
    struct RtCublasLt *lt = st->cublaslt;
    plan->tuned = true;
    if (!st->cu.has_batch_events || !st->cu.cuEventElapsedTime || !lt->event_query ||
        (!cx->ev0 && st->cu.cuEventCreate(&cx->ev0, 0) != CUDA_SUCCESS) ||
        (!cx->ev1 && st->cu.cuEventCreate(&cx->ev1, 0) != CUDA_SUCCESS))
        return;
    if (!cx->layout_set_probed) {
        cx->layout_set_probed = true;
        cx->layout_set = dlsym(lt->lib, "cublasLtMatrixLayoutSetAttribute");
    }
    if (!cx->flush) {
        if (st->cu.cuMemAlloc_v2(&cx->flush, SK_FLUSH_BYTES) == CUDA_SUCCESS) st->cuda_allocs++;
        else cx->flush = 0;
    }
    /* Opt-in ALIEN_ML_SK_TUNE_BUDGET_MS clamped to [100, 60000] ms (default SK_TUNE_BUDGET_NS = 2000 ms). */
    const char *benv = getenv("ALIEN_ML_SK_TUNE_BUDGET_MS");
    uint64_t budget_ns = (uint64_t)sk_as_parse_budget_ns((const uint8_t *)(benv ? benv : ""),
                                                         benv ? (int64_t)strlen(benv) : 0);
    int64_t tfl = 1 | (rt_sk_prefer_f32_inplace() ? 8 : 0);
    RtW8fSkIo po = rt_sk_prefill_query(0, 0, plan->dt, plan->m, 1, budget_ns, tfl);
    uint64_t drain_ns = (uint64_t)po.v4, confirm_ns = (uint64_t)po.v5;
    bool force_inplace = (po.v3 & 4) != 0;
    uint64_t now = rt_lt_monotonic_ns();
    if (!now || st->cu.cuEventRecord(cx->ev0, st->cu.stream) != CUDA_SUCCESS) return;
    if (!rt_lt_wait_event(st, cx->ev0, now + drain_ns)) {
        plan->tuned = st->poisoned || ++plan->tries >= SK_TUNE_TRIES;
        return;
    }
    rt_sk_seed_shared(st, plan, x, w, y);
    if (st->poisoned) return;
    uint64_t deadline = rt_lt_monotonic_ns() + budget_ns;
    if (!cx->clock_warmed) {
        uint64_t w_end = rt_lt_monotonic_ns() + UINT64_C(80000000);
        if (w_end > deadline) w_end = deadline;
        while (!st->poisoned && rt_lt_budget_left(w_end) &&
               isfinite(rt_sk_time_classic(st, cx, x, w, y, plan, deadline, 0))) {
        }
        cx->clock_warmed = true;
        if (st->poisoned) return;
        deadline = rt_lt_monotonic_ns() + budget_ns;
    }
    float classic = INFINITY;
    if (!force_inplace) {
        classic = rt_sk_time_classic(st, cx, x, w, y, plan, deadline, 0);
        if (isfinite(classic)) classic = rt_sk_time_classic(st, cx, x, w, y, plan, deadline, 0);
        if (!isfinite(classic) || st->poisoned) return;
    }
    float best = force_inplace ? INFINITY : (classic * 0.995f);
    plan->kind = SK_PLAN_CLASSIC;
    rt_sk_tune_kind(st, cx, SK_PLAN_LT_COL, x, w, y, plan, &best, deadline);
    if (!force_inplace || plan->kind == SK_PLAN_CLASSIC)
        rt_sk_tune_kind(st, cx, SK_PLAN_LT_ROW, x, w, y, plan, &best, deadline);
    bool abba_confirmed = false;
    if (sk_as_abba_eligible((int64_t)plan->dt, (const uint8_t *)st->sm_arch, (int64_t)strlen(st->sm_arch), plan->m,
                            plan->n, plan->k) &&
        !st->poisoned && rt_lt_budget_left(deadline))
        abba_confirmed = rt_sk_tune_bf16_abba(st, cx, x, w, y, plan, deadline);
    RtSkKmajor *km = NULL;
    bool built = false;
    if (plan->tb && wslot > 0 && cx->static_weights && plan->dt == DT_F32 && !st->poisoned &&
        (!force_inplace || plan->kind == SK_PLAN_CLASSIC)) {
        km = rt_sk_km_find(st, cx, wslot, w, plan->n, plan->k);
        if (!km) built = (km = rt_sk_km_build(st, cx, wslot, w, plan->n, plan->k)) != NULL;
        if (!force_inplace && km) {
            float ms = rt_sk_time_classic(st, cx, x, w, y, plan, deadline, km->wt);
            if (ms < best) {
                best = ms;
                plan->kind = SK_PLAN_KMAJOR;
                plan->ws = 0;
            }
        }
        if (km) {
            static const int km_k[2] = {SK_PLAN_KM_COL, SK_PLAN_KM_ROW};
            for (int ki = 0; ki < 2 && (!force_inplace || plan->kind == SK_PLAN_CLASSIC); ++ki)
                rt_sk_tune_kind(st, cx, km_k[ki], x, km->wt, y, plan, &best, deadline);
        }
    }
    if (plan->kind == SK_PLAN_CLASSIC || st->poisoned) {
        if (built && !st->poisoned) rt_sk_km_sweep_or_evict(st, cx, (int)(km - cx->km));
        return;
    }
    if (!force_inplace && !abba_confirmed) {
        RtSkLtDesc d;
        float again = INFINITY;
        uint64_t confirm = rt_lt_monotonic_ns() + confirm_ns;
        bool on_km = plan->kind == SK_PLAN_KM_COL || plan->kind == SK_PLAN_KM_ROW;
        if (plan->kind == SK_PLAN_KMAJOR)
            again = rt_sk_time_classic(st, cx, x, w, y, plan, confirm, km->wt);
        else if (rt_sk_lt_desc(st, cx, plan, plan->kind, x, on_km ? km->wt : w, &d)) {
            again = rt_sk_time(st, cx, &d, x, w, y, &plan->algo, plan->ws, plan, confirm, 0, INFINITY);
            rt_sk_lt_desc_free(lt, &d);
        }
        float base = rt_sk_time_classic(st, cx, x, w, y, plan, confirm, 0);
        if (!(again < 0.995f * fminf(classic, base))) plan->kind = SK_PLAN_CLASSIC;
    }
    po = rt_sk_prefill_query(plan->kind, 0, plan->dt, plan->m, 1, budget_ns, tfl);
    plan->f32_inplace_splitk =
        (plan->dt == DT_F32 && (po.v3 & 2)) ? rt_sk_algo_f32_inplace_splitk(lt, &plan->algo) : 0;
    if (built && !(po.v3 & 1)) rt_sk_km_sweep_or_evict(st, cx, (int)(km - cx->km));
}

/* Classic cuBLAS for a CLASSIC plan, with the shared route's capture discipline: a captured launch
 * uses the graph's private workspace lease (restored afterwards), an eager one banks leases first.
 * Returns 1, -1, or 0 when nothing was launched (no lease: the caller's route runs instead). */
static int rt_sk_classic_run(RtState *st, const RtSkPlan *p, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y,
                             CUdeviceptr wt, char *errcode, char *errbuf, size_t errsz) {
    CublasApi *cb = &st->cublas;
    CUdeviceptr original = 0, graph_ws = 0;
    if (st->cu.is_capturing) {
        graph_ws = cb->cublasSetWorkspace_v2 ? rt_cublaslt_classic_graph_workspace(st) : 0;
        if (!graph_ws) return 0;
        original = rt_cublas_stream_workspace(cb, st->cu.stream);
        if (cb->cublasSetWorkspace_v2(cb->handle, (void *)(uintptr_t)graph_ws, RT_CUBLAS_WORKSPACE_BYTES) !=
            CUBLAS_STATUS_SUCCESS)
            return 0;
    } else {
        rt_lt_warm_graph_workspace(st);
    }
    cublasStatus_t s = rt_sk_classic(st, p, x, w, y, wt);
    if (graph_ws && cb->cublasSetWorkspace_v2(cb->handle, (void *)(uintptr_t)original, RT_CUBLAS_WORKSPACE_BYTES) !=
                        CUBLAS_STATUS_SUCCESS) {
        st->poisoned = true;
        s = (cublasStatus_t)14;
    }
    if (s != CUBLAS_STATUS_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return rt_sk_fail_i(errcode, errbuf, errsz, "ERR_CUDA", "XFORM_GEMM classic plan failed: status", (int)s);
    }
    st->cublas_calls++;
    return 1;
}

static RtSkPlan *rt_sk_plan_find(RtSkinnyCtx *cx, RtDtype dt, int M, int N, int K, bool tb) {
    RtSkPlanKey tgt = {M, N, K, (int64_t)dt, tb ? 1 : 0};
    int64_t idx =
        sk_as_plan_find((const uint8_t *)cx->plan_keys, (int64_t)sizeof(cx->plan_keys), (const uint8_t *)cx->plan_ht,
                        (int64_t)sizeof(cx->plan_ht), (const uint8_t *)&tgt, (int64_t)sizeof(tgt));
    return idx >= 0 ? &cx->plans[idx] : NULL;
}

/* Returns 1 (ran the cached plan), -1 (error) or 0 (caller keeps its route). Shapes are tuned on
 * their SK_TUNE_HOT_CALLS-th eager call (the first in static-weight mode, so every layer's weight
 * gets its K-major copy during the eager warmup), so one-off shapes never pay for a search.
 * Requires 256-byte aligned operands (the alignment cuBLASLt heuristics assume by default) and
 * honours ALIEN_ML_NO_CUBLASLT_GEMM like the plain cuBLASLt route. wslot: slot index of the weight
 * when w is its base pointer, else 0. */
static int rt_sk_prefill(RtState *st, RtDtype dt, CUdeviceptr x, CUdeviceptr w, CUdeviceptr y, int M, int N, int K,
                         bool tb, int wslot, char *errcode, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st->cublaslt;
    RtSkPrefillReq pr = {M, (int64_t)dt, tb ? 1 : 0, st->tf32 ? 1 : 0, st->deterministic ? 1 : 0,
                         (lt && lt->handle) ? 1 : 0, (lt && lt->plain_enabled) ? 1 : 0, st->cublas.loaded ? 1 : 0,
                         st->cublas.cublasGemmEx ? 1 : 0, (int64_t)(uint64_t)(x | w | y), st->plan_warmup_dry ? 1 : 0};
    if (!sk_as_prefill_eligible((const uint8_t *)&pr, (int64_t)sizeof(pr))) return 0;
    RtSkinnyCtx *cx = rt_sk_ctx(st);
    if (!cx) return 0;
    RtSkPlan *plan = rt_sk_plan_find(cx, dt, M, N, K, tb);
    if (!plan) {
        if (st->cu.is_capturing || cx->n_plans >= SK_PLAN_SLOTS) return 0;
        int idx = cx->n_plans++;
        plan = &cx->plans[idx];
        *plan = (RtSkPlan){.m = M, .n = N, .k = K, .kind = SK_PLAN_DEFER, .tb = tb, .dt = dt};
        cx->plan_keys[idx] = (RtSkPlanKey){M, N, K, (int64_t)dt, tb ? 1 : 0};
        (void)sk_as_plan_ht_put((const uint8_t *)cx->plan_keys, (int64_t)sizeof(cx->plan_keys), (uint8_t *)cx->plan_ht,
                                (int64_t)sizeof(cx->plan_ht), idx);
    }
    int64_t fl = (plan->tuned ? 1 : 0) | (st->cu.is_capturing ? 2 : 0) | (cx->static_weights ? 4 : 0);
    RtW8fSkIo ao = rt_sk_prefill_query(plan->kind, plan->calls, dt, M, wslot, 0, fl);
    plan->calls = (int)ao.v1;
    if (ao.v0) {
        rt_sk_tune(st, cx, x, w, y, plan, wslot);
        if (st->poisoned) {
            (void)rt_cgraph_fail(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "CUDA fault while timing prefill GEMM plans");
            return -1;
        }
        ao = rt_sk_prefill_query(plan->kind, plan->calls, dt, M, wslot, 0, fl | 1);
    }
    if (ao.v2 == 0) return 0;
    if (ao.v2 == 1) return rt_sk_classic_run(st, plan, x, w, y, 0, errcode, errbuf, errsz);
    CUdeviceptr wop = w;
    const RtSkKmajor *km_used = NULL;
    if (ao.v2 == 2 || ao.v2 == 3) {
        RtSkKmajor *km = rt_sk_km_find(st, cx, wslot, w, N, K);
        if (!km) km = rt_sk_km_build(st, cx, wslot, w, N, K);
        if (st->poisoned) {
            (void)rt_cgraph_fail(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "CUDA fault while building a K-major weight copy");
            return -1;
        }
        if (!km) return 0;
        if (ao.v2 == 2) {
            int cr = rt_sk_classic_run(st, plan, x, w, y, km->wt, errcode, errbuf, errsz);
            if (cr > 0) rt_sk_cgraph_record_static(st, km->epoch);
            return cr;
        }
        wop = km->wt;
        km_used = km;
    }
    RtSkLtDesc d;
    if (!rt_sk_lt_desc(st, cx, plan, plan->kind, x, wop, &d)) return 0;
    cublasStatus_t s = CUBLAS_STATUS_SUCCESS;
    int r = rt_sk_lt_run(st, &d, y, &plan->algo, plan->ws, &s);
    rt_sk_lt_desc_free(lt, &d);
    if (r == 0) return 0;
    if (r < 0) {
        rt_cgraph_mark_failed(st);
        return rt_sk_fail_i(errcode, errbuf, errsz, "ERR_CUDA", "XFORM_GEMM cuBLASLt plan failed: status", (int)s);
    }
    if (km_used) rt_sk_cgraph_record_static(st, km_used->epoch);
    if (plan->f32_inplace_splitk > 1) {
        cx->f32_inplace_hits++;
        cx->f32_inplace_last_splitk = plan->f32_inplace_splitk;
    }
    st->cublas_calls++;
    return 1;
}

#endif /* ALIEN_ML_RT_CUDA_SKINNY_GEMM_H */
