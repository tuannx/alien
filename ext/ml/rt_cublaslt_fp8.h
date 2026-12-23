/* C11 cuBLASLt FP8 Engine & Hopper/Ada/Blackwell Workspace Manager (thin shell).
 * Pure-CPU dtype/epilogue lookup, QGEMM eligibility, geometric scratch sizing, O(1)
 * hash+LRU plan-cache lookup, aux PTX grid/vectorization planning, 24-bit post-epilogue
 * flag encoding, complete FP8 GEMM validation/aliasing/overflow/path/key planning, and
 * autotune policy/top-K/median-3/sort-4 live in freestanding Typed Alien-S
 * (ext/ml/kernels/rt_cublaslt_fp8_leaves.aln).
 * Build-time PTX overlay (rt_cublaslt_fp8_ptx.h) is emitted by emit_ml_ptx.aln.
 *
 * Safety invariants:
 * - Capture-status queries fail closed on any active/invalidated capture
 *   (cap != 0) or non-success driver query (incl. 906); external capture IDs
 *   are exported only when cap == 1 (ACTIVE) so invalidated captures never
 *   lease graph scratch slots.
 * - Eager and captured-graph 32 MiB workspaces and scratch buffers never alias
 *   each other; abandoned/poisoned sessions free host wrappers without calling
 *   into the CUDA driver.
 * - Fast Path 1/2 runs native cuBLASLt FP8 directly into d_ptr; SiLU / amax /
 *   row_amax on reduced-precision BF16/FP16 D route through Fast Path 3 (FP32
 *   accumulator -> single-pass post-epilogue) so SiLU never double-rounds and
 *   FP16 overflow never poisons amax with +Inf. */
#ifndef ALIEN_ML_RT_CUBLASLT_FP8_H
#define ALIEN_ML_RT_CUBLASLT_FP8_H

#include <dlfcn.h>
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define RT_FP8_CUDA_R_8F_E4M3 ((cudaDataType_t)28)
#define RT_FP8_CUDA_R_8F_E5M2 ((cudaDataType_t)29)

enum {
    RT_FP8_DESC_A_SCALE_POINTER = 17,
    RT_FP8_DESC_B_SCALE_POINTER = 18,
    RT_FP8_DESC_C_SCALE_POINTER = 19,
    RT_FP8_DESC_D_SCALE_POINTER = 20,
    RT_FP8_DESC_AMAX_D_POINTER = 21,
    RT_FP8_DESC_FAST_ACCUM = 25,
    RT_FP8_DESC_BIAS_DATA_TYPE = 26,
    RT_FP8_DESC_A_SCALE_MODE = 31,
    RT_FP8_DESC_B_SCALE_MODE = 32
};

enum { RT_FP8_LT_SCALE_SCALAR_32F = 0, RT_FP8_LT_SCALE_OUTER_VEC_32F = 3 };

#define RT_FP8_LT_WORKSPACE_BYTES ((size_t)32 * 1024 * 1024)
#define RT_FP8_LT_CACHE_SIZE      64
#define RT_FP8_LT_MAX_STREAMS     32
#define RT_FP8_LT_MAX_EXT_GRAPHS  16
#define RT_FP8_LT_GRAPH_RESERVES  4
#define RT_FP8_LT_HEURISTIC_MAX   64
#define RT_FP8_LT_TUNE_BUDGET_NS  UINT64_C(500000000)
#define RT_FP8_LT_OUTER_VEC_VER   120900u

#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cublaslt_fp8_ptx.h"
#endif

typedef enum {
    RT_FP8_DT_E4M3 = 0,
    RT_FP8_DT_E5M2 = 1,
    RT_FP8_DT_BF16 = 2,
    RT_FP8_DT_FP16 = 3,
    RT_FP8_DT_F32 = 4
} RtFp8Dtype;

typedef enum {
    RT_FP8_EPI_NONE = 0,
    RT_FP8_EPI_BIAS = 1,
    RT_FP8_EPI_RELU = 2,
    RT_FP8_EPI_RELU_BIAS = 3,
    RT_FP8_EPI_GELU = 4,
    RT_FP8_EPI_GELU_BIAS = 5,
    RT_FP8_EPI_SILU = 6,
    RT_FP8_EPI_SILU_BIAS = 7
} RtFp8Epilogue;

typedef enum { RT_FP8_SCALE_NONE = 0, RT_FP8_SCALE_TENSOR = 1, RT_FP8_SCALE_ROWWISE = 2 } RtFp8ScaleMode;

typedef struct {
    int64_t m, n, k;
    int trans_a, trans_b;
    RtFp8Dtype a_dtype, b_dtype, d_dtype, bias_dtype;
    RtFp8Epilogue epilogue;
    RtFp8ScaleMode scale_mode;
    int fast_accum;
    float alpha, beta;
    CUdeviceptr a_ptr, b_ptr, c_ptr, d_ptr, bias_ptr;
    CUdeviceptr scale_a_ptr, scale_b_ptr, scale_c_ptr, scale_d_ptr, amax_d_ptr, row_amax_d_ptr;
} RtFp8GemmDesc;

typedef struct {
    int m, n, k, a_cu_dt, b_cu_dt, c_cu_dt, d_cu_dt, bias_cu_dt;
    uint32_t lt_epilogue;
    int lt_scale_mode, fast_accum;
    uint8_t has_a_sc, has_b_sc, has_c_sc, has_d_sc, has_amax_d, has_bias;
} RtFp8CacheKey;

typedef struct {
    uint64_t used;
    RtFp8CacheKey key;
    RtLtOp op;
    RtLtLayout la, lb, lc, ld;
    RtLtAlgo algo, no_ws_algo, det_algo;
    size_t ws_bytes, det_ws_bytes;
    bool valid, has_no_ws, tuned;
} RtFp8CacheEntry;

typedef struct RtFp8ScratchNode {
    CUdeviceptr ptr;
    size_t bytes;
    struct RtFp8ScratchNode *prev;
} RtFp8ScratchNode;

typedef struct {
    CUstream stream;
    CUdeviceptr workspace;
    RtFp8ScratchNode *scratch;
    uint64_t sc_bytes;
} RtFp8StreamSlot;
typedef struct {
    uint64_t capture_id;
    CUdeviceptr workspace;
    RtFp8ScratchNode *scratch;
    uint64_t sc_bytes;
} RtFp8ExtGraphWs;

typedef struct {
    RtFp8StreamSlot streams[RT_FP8_LT_MAX_STREAMS];
    RtFp8ExtGraphWs ext_graph_ws[RT_FP8_LT_MAX_EXT_GRAPHS];
    CUdeviceptr graph_ws[RT_MAX_CGRAPHS];
    RtFp8ScratchNode *graph_scratch[RT_MAX_CGRAPHS];
    uint64_t graph_sc_bytes[RT_MAX_CGRAPHS];
    CUdeviceptr spare_graph_ws[RT_FP8_LT_GRAPH_RESERVES];
    RtFp8ScratchNode *spare_graph_scratch[RT_FP8_LT_GRAPH_RESERVES];
    uint64_t spare_sc_bytes[RT_FP8_LT_GRAPH_RESERVES];
    RtFp8ScratchNode *plan_scratch;
    uint64_t plan_sc_bytes;
    int32_t n_streams, n_ext_graph_ws, n_spare_graph_ws, n_spare_graph_scratch;
    uint8_t has_external_capture;
    uint8_t _pad[7];
} RtFp8PoolState;

typedef struct {
    bool initialized, has_hw_fp8, has_native_outer_vec;
    int cc_major, cc_minor;
    size_t lt_version;
    CUmodule aux_mod;
    CUfunction fn_transpose_u8, fn_dequant_f32, fn_quant_bf16_vec;
    CUfunction fn_res_rmsnorm_bf16, fn_swiglu_bf16, fn_post_epilogue;
    CUresult (*fn_stream_is_capturing)(CUstream, int *);
    CUresult (*fn_stream_get_capture_info_v2)(CUstream, int *, uint64_t *, void *, void *, size_t *);
    CUresult (*fn_memset_d32_async)(CUdeviceptr, unsigned int, size_t, CUstream);
    RtLtPreference fp8_pref, fp8_no_ws_pref;
    CUevent ev_start, ev_stop;
    RtFp8PoolState pool;
    RtFp8ScratchNode *retired_scratch;
    uint16_t cache_ht[128];
    RtFp8CacheEntry cache[RT_FP8_LT_CACHE_SIZE];
    uint64_t cache_clock;
    uint64_t calls_native_lt, calls_native_lt_post, calls_f32_fallback, calls_transposes;
    uint64_t cache_hits, cache_misses;
} RtFp8LtEngine;

/* Pinned flat layouts matching Fp8Key / Fp8CacheMeta / Fp8Aux* / Fp8PostReq / Fp8Plan* / Fp8TunePlan. */
typedef struct {
    int64_t stride, used_off, key_off, cap, slot_idx, is_hit;
    RtFp8CacheKey key;
    uint32_t _pad;
} RtFp8CacheMeta;
typedef struct {
    int64_t op, d0, d1, d2, p0, p1, p2, flags;
} RtFp8AuxReq;
typedef struct {
    int64_t gx, gy, use_vec;
} RtFp8AuxOut;
typedef struct {
    int64_t in_dt, d_dt, bias_dt, post_epi, scale_mode, apply_bias, apply_ab, write_d;
    int64_t has_sca, has_scb, has_scc, has_scd, do_amax, do_ramax_c_beta;
} RtFp8PostReq;
typedef struct {
    int64_t m, n, k, trans_a, trans_b, a_dt, b_dt, d_dt, bias_dt, epilogue, scale_mode, fast_accum;
    int64_t alpha_u32, beta_u32, a_ptr, b_ptr, c_ptr, d_ptr, bias_ptr;
    int64_t scale_a_ptr, scale_b_ptr, scale_c_ptr, scale_d_ptr, amax_d_ptr, row_amax_d_ptr, eng_flags;
} RtFp8PlanReq;
typedef struct {
    int64_t err_id, mk, nk, mn, need_tr_a, need_tr_b, tr_a_bytes, tr_b_bytes, scr_direct;
    int64_t acc_bytes, a_f32_bytes, b_f32_bytes, scr_hw_f32, scr_fallback, ovf_flags, path_flags;
    int64_t direct_post_epi, flags_direct_post, flags_f32_post, d_eb, has_bias, silu;
    int64_t native_amax, direct_do_amax, direct_do_ramax, rsv0;
    RtFp8CacheKey ck_direct, ck_hw_f32, ck_f32;
    uint32_t _pad;
} RtFp8PlanOut;
typedef struct {
    int64_t eligible, tune_bytes, is_large, lim_cnt, prewarm, probe_rep, final_rep, n_rep_h2h;
} RtFp8TunePlan;
typedef struct {
    int32_t idx[4];
    uint32_t ms[4];
} RtFp8TopK;

#define O(T, f, v) (offsetof(T, f) == (v))
#define K(f, v) O(RtFp8CacheKey, f, v)
#define Q(f, v) O(RtFp8PlanReq, f, v)
#define P(f, v) O(RtFp8PlanOut, f, v)
#define S(f, v) O(RtFp8PoolState, f, v)
#define G(f, v) O(RtFp8GemmDesc, f, v)
_Static_assert(RT_FP8_CUDA_R_8F_E4M3==28 && RT_FP8_CUDA_R_8F_E5M2==29 && RT_FP8_DESC_A_SCALE_POINTER==17 && RT_FP8_DESC_B_SCALE_POINTER==18 && RT_FP8_DESC_C_SCALE_POINTER==19 && RT_FP8_DESC_D_SCALE_POINTER==20 && RT_FP8_DESC_AMAX_D_POINTER==21 && RT_FP8_DESC_FAST_ACCUM==25 && RT_FP8_DESC_BIAS_DATA_TYPE==26 && RT_FP8_DESC_A_SCALE_MODE==31 && RT_FP8_DESC_B_SCALE_MODE==32 && RT_FP8_LT_SCALE_SCALAR_32F==0 && RT_FP8_LT_HEURISTIC_MAX==64 && RT_MAX_CGRAPHS==258 && RT_FP8_LT_MAX_STREAMS==32 && RT_FP8_LT_MAX_EXT_GRAPHS==16 && RT_FP8_LT_GRAPH_RESERVES==4 && RT_FP8_LT_OUTER_VEC_VER==120900u, "RtFp8 enums/constants ABI");
_Static_assert(sizeof(RtFp8CacheKey)==52 && K(m,0) && K(n,4) && K(k,8) && K(a_cu_dt,12) && K(b_cu_dt,16) && K(c_cu_dt,20) && K(d_cu_dt,24) && K(bias_cu_dt,28) && K(lt_epilogue,32) && K(lt_scale_mode,36) && K(fast_accum,40) && K(has_a_sc,44) && K(has_b_sc,45) && K(has_c_sc,46) && K(has_d_sc,47) && K(has_amax_d,48) && K(has_bias,49) && sizeof(RtFp8CacheMeta)==104 && O(RtFp8CacheMeta,key,48) && sizeof(RtFp8AuxReq)==64 && sizeof(RtFp8AuxOut)==24 && sizeof(RtFp8PostReq)==112 && sizeof(RtFp8TunePlan)==64 && sizeof(RtFp8TopK)==32, "RtFp8CacheKey/meta ABI");
_Static_assert(sizeof(RtFp8PlanReq)==208 && Q(m,0) && Q(n,8) && Q(k,16) && Q(trans_a,24) && Q(trans_b,32) && Q(a_dt,40) && Q(b_dt,48) && Q(d_dt,56) && Q(bias_dt,64) && Q(epilogue,72) && Q(scale_mode,80) && Q(fast_accum,88) && Q(alpha_u32,96) && Q(beta_u32,104) && Q(a_ptr,112) && Q(b_ptr,120) && Q(c_ptr,128) && Q(d_ptr,136) && Q(bias_ptr,144) && Q(scale_a_ptr,152) && Q(scale_b_ptr,160) && Q(scale_c_ptr,168) && Q(scale_d_ptr,176) && Q(amax_d_ptr,184) && Q(row_amax_d_ptr,192) && Q(eng_flags,200) && sizeof(RtFp8PlanOut)==368 && P(tr_a_bytes,48) && P(tr_b_bytes,56) && P(scr_direct,64) && P(acc_bytes,72) && P(a_f32_bytes,80) && P(b_f32_bytes,88) && P(scr_hw_f32,96) && P(scr_fallback,104) && P(ovf_flags,112) && P(ck_direct,208) && P(ck_hw_f32,260) && P(ck_f32,312), "RtFp8PlanReq/Out ABI");
_Static_assert(sizeof(RtFp8StreamSlot)==32 && O(RtFp8StreamSlot,stream,0) && O(RtFp8StreamSlot,workspace,8) && O(RtFp8StreamSlot,scratch,16) && O(RtFp8StreamSlot,sc_bytes,24) && sizeof(RtFp8ExtGraphWs)==32 && O(RtFp8ExtGraphWs,capture_id,0) && O(RtFp8ExtGraphWs,workspace,8) && O(RtFp8ExtGraphWs,scratch,16) && O(RtFp8ExtGraphWs,sc_bytes,24) && sizeof(RtFp8PoolState)==7864 && S(streams,0) && S(ext_graph_ws,1024) && S(graph_ws,1536) && S(graph_scratch,3600) && S(graph_sc_bytes,5664) && S(spare_graph_ws,7728) && S(spare_graph_scratch,7760) && S(spare_sc_bytes,7792) && S(plan_scratch,7824) && S(plan_sc_bytes,7832) && S(n_streams,7840) && S(n_ext_graph_ws,7844) && S(n_spare_graph_ws,7848) && S(n_spare_graph_scratch,7852) && S(has_external_capture,7856), "RtFp8PoolState ABI");
_Static_assert(sizeof(RtFp8GemmDesc)==160 && G(m,0) && G(n,8) && G(k,16) && G(trans_a,24) && G(trans_b,28) && G(a_dtype,32) && G(b_dtype,36) && G(d_dtype,40) && G(bias_dtype,44) && G(epilogue,48) && G(scale_mode,52) && G(fast_accum,56) && G(alpha,60) && G(beta,64) && G(a_ptr,72) && G(b_ptr,80) && G(c_ptr,88) && G(d_ptr,96) && G(bias_ptr,104) && G(scale_a_ptr,112) && G(scale_b_ptr,120) && G(scale_c_ptr,128) && G(scale_d_ptr,136) && G(amax_d_ptr,144) && G(row_amax_d_ptr,152), "RtFp8GemmDesc ABI");
#undef G
#undef S
#undef P
#undef Q
#undef K
#undef O

#ifndef ALIEN_ML_HAVE_W8A_CUBLAS_LEAVES
#error "ext/ml/rt_cublaslt_fp8.h requires Wave 8A freestanding Alien-S leaves (-DALIEN_ML_HAVE_W8A_CUBLAS_LEAVES and rt_w8a_cublas_leaves_{a,b,c}.o)"
#endif
#ifndef ALIEN_ML_HAVE_W3B_LEAVES
#error "rt_cublaslt_fp8.h requires -DALIEN_ML_HAVE_W3B_LEAVES and ext/ml/kernels/rt_cublaslt_fp8_leaves.o"
#endif

extern int64_t w8a_fp8_init_caps(int64_t, int64_t, int64_t, const uint8_t *, int64_t);
extern int64_t w8a_fp8_capture_classify(int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_reclaim_dead(uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_ensure_scratch_plan(uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_pick_workspace(uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, const uint8_t *, int64_t);
extern int64_t w8a_fp8_stream_detach(uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_warm_scratch_mask(const uint8_t *, int64_t, int64_t);
extern int64_t w8a_fp8_heur_select(const uint8_t *, int64_t, int64_t, const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_tune_collect(const uint8_t *, int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_exec_algo_plan(int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_pack_plan_req(const uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_desc_attr_plan(const uint8_t *, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_bind_attrs_plan(const uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_tune_h2h_step(int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp8_path_plan(const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t fp8_as_dtype_info(int64_t);
extern int64_t fp8_as_epi_info(int64_t);
extern int64_t fp8_as_qgemm_valid(int64_t, int64_t, int64_t);
extern int64_t fp8_as_scratch_cap(int64_t);
extern int64_t fp8_as_find_u64(const uint8_t *, int64_t, int64_t, int64_t, int64_t);
extern int64_t fp8_as_cache_lookup(const uint8_t *, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t fp8_as_aux_grid(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t fp8_as_post_epi_flags(const uint8_t *, int64_t);
extern int64_t fp8_as_plan_gemm(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t fp8_as_tune_plan(int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t fp8_as_topk_insert(uint8_t *, int64_t, int64_t, int64_t, int64_t);
extern int64_t fp8_as_top4_ensure(uint8_t *, int64_t, int64_t, int64_t);
extern int64_t fp8_as_median3_u32(int64_t, int64_t, int64_t);
extern int64_t fp8_as_sort4_u32(uint8_t *, int64_t);

static inline cudaDataType_t rt_fp8_to_cuda_dt(RtFp8Dtype dt) { return (cudaDataType_t)(fp8_as_dtype_info((int64_t)dt) & 255); }
static inline size_t rt_fp8_elem_bytes(RtFp8Dtype dt) { return (size_t)((fp8_as_dtype_info((int64_t)dt) >> 8) & 255); }
static inline bool rt_fp8_is_fp8_dt(RtFp8Dtype dt) { return ((fp8_as_dtype_info((int64_t)dt) >> 16) & 1) != 0; }
static inline bool rt_fp8_epi_has_bias(RtFp8Epilogue ep) { return ((fp8_as_epi_info((int64_t)ep) >> 16) & 1) != 0; }
static inline bool rt_fp8_epi_has_silu(RtFp8Epilogue ep) { return ((fp8_as_epi_info((int64_t)ep) >> 17) & 1) != 0; }
static inline uint32_t rt_fp8_to_lt_epilogue(RtFp8Epilogue ep) { return (uint32_t)(fp8_as_epi_info((int64_t)ep) & 65535); }

/* =========================================================================
 * Part 1: Upgraded Weight-Only QGEMM cuBLASLt Path (rt_qgemm_fp8.h)
 * ========================================================================= */

static inline int8_t rt_fp8_fast_accum_default(void) {
    const char *env = getenv("ALIEN_ML_FP8_FAST_ACCUM");
    return (env && env[0] == '1' && env[1] == '\0') ? (int8_t)1 : (int8_t)0;
}

static inline bool rt_fp8_apply_desc_plan(struct RtCublasLt *lt, const RtFp8CacheKey *key, RtLtOp *op,
                                          RtLtLayout *la, RtLtLayout *lb, RtLtLayout *lc, RtLtLayout *ld,
                                          bool ignore_fa_err) {
    RtLtDescAttr attrs[13];
    RtLtDescLay lays[4];
    int64_t na = w8a_fp8_desc_attr_plan((const uint8_t *)key, sizeof(*key), (uint8_t *)attrs, sizeof(attrs),
                                        (uint8_t *)lays, sizeof(lays));
    RtLtLayout *lptrs[4] = {la, lb, lc, ld};
    return na > 0 && rt_lt_apply_desc_plan(lt, CUBLAS_COMPUTE_32F, op, attrs, na, lays, 4, lptrs,
                                           ignore_fa_err ? (uint32_t)RT_FP8_DESC_FAST_ACCUM : 0u) ==
                         CUBLAS_STATUS_SUCCESS;
}

static inline bool rt_fp8_select_heur(struct RtCublasLt *lt, RtLtPreference pref, RtLtPreference no_ws_pref, RtLtOp op,
                                      RtLtLayout la, RtLtLayout lb, RtLtLayout lc, RtLtLayout ld, size_t max_ws,
                                      RtLtAlgo *algo_out, size_t *ws_out, RtLtAlgo *nw_out, bool *has_nw_out) {
    RtLtHeuristic hs[RT_FP8_LT_HEURISTIC_MAX], h0 = {0};
    int cnt = 0, cnt0 = 0;
    if (pref &&
        lt->heuristic(lt->handle, op, la, lb, lc, ld, pref, RT_FP8_LT_HEURISTIC_MAX, hs, &cnt) != CUBLAS_STATUS_SUCCESS)
        cnt = 0;
    if (no_ws_pref &&
        lt->heuristic(lt->handle, op, la, lb, lc, ld, no_ws_pref, 1, &h0, &cnt0) != CUBLAS_STATUS_SUCCESS)
        cnt0 = 0;
    int64_t hsel[3] = {0};
    if (!w8a_fp8_heur_select((const uint8_t *)hs, sizeof(hs), cnt, (const uint8_t *)&h0, sizeof(h0), cnt0,
                             (int64_t)max_ws, (uint8_t *)hsel, sizeof(hsel)))
        return false;
    if (hsel[2]) {
        *nw_out = h0.algo;
        *has_nw_out = true;
    }
    *algo_out = hsel[1] >= 0 ? hs[hsel[1]].algo : h0.algo;
    *ws_out = hsel[1] >= 0 ? hs[hsel[1]].workspace_size : 0;
    return true;
}

static void rt_fp8_lt_prepare(struct RtCublasLt *lt, RtLtEntry *e, RtLtKey key) {
    RtLtEntry f = {.key = key};
    RtFp8CacheKey ck = {.m = key.m, .n = key.n, .k = key.k, .a_cu_dt = (int)RT_FP8_CUDA_R_8F_E4M3,
                        .b_cu_dt = (int)RT_FP8_CUDA_R_8F_E4M3, .c_cu_dt = (int)CUDA_R_32F, .d_cu_dt = (int)CUDA_R_32F,
                        .lt_epilogue = (uint32_t)RT_LT_NONE, .fast_accum = rt_fp8_fast_accum_default()};
    if (!rt_fp8_apply_desc_plan(lt, &ck, &f.op, &f.first, &f.second, NULL, &f.out, true) ||
        !rt_fp8_select_heur(lt, lt->pref, lt->no_workspace_pref, f.op, f.first, f.second, f.out, f.out,
                            RT_LT_WORKSPACE_BYTES, &f.algo, &f.workspace_size, &f.no_workspace_algo,
                            &f.has_no_workspace_algo)) {
        rt_lt_entry_destroy(lt, &f);
        f = (RtLtEntry){.key = key};
    }
    rt_lt_entry_destroy(lt, e);
    *e = f;
}

static inline bool rt_fp8_driver_is_capturing(const RtState *st) {
    if (!st) return false;
    if (st->cu.is_capturing || st->cu.capture_stuck) return true;
    if (!st->cu.cuStreamIsCapturing) return false;
    int cap = 0;
    return st->cu.cuStreamIsCapturing(st->cu.stream, &cap) != CUDA_SUCCESS || cap != 0;
}

/* Dry plan warm-up populates this cache and pre-allocates graph workspaces;
 * a cold manual or external capture falls back cleanly to PTX or no_workspace_algo. */
static const RtLtEntry *rt_fp8_lt_entry(RtState *st, int64_t m, int64_t n, int64_t k) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!st->cu.fn_fp8_lt_pack || !lt || !lt->handle || !lt->plain_enabled || (!lt->pref && !lt->no_workspace_pref) ||
        !fp8_as_qgemm_valid(m, n, k))
        return NULL;
    const char *opt = getenv("ALIEN_ML_FP8_LT");
    if (opt && strcmp(opt, "0") == 0) return NULL;
    bool capturing = rt_fp8_driver_is_capturing(st);
    RtLtKey key = {.m = (int)m, .n = (int)n, .k = (int)k, .tb = 1, .lda = (int)k, .ldb = (int)k, .ldc = (int)n,
                   .dtype = DT_U8, .ep = RT_LT_NONE};
    RtLtEntry *old = NULL;
    RtLtEntry *hit = rt_lt_plain_lookup(lt, key, &old);
    if (!hit) {
        if (capturing) return NULL;
        if (!old->used) ++lt->n_plain_entries;
        rt_fp8_lt_prepare(lt, old, key);
        hit = old;
    }
    hit->used = ++lt->plain_clock;
    if (hit->op && hit->workspace_size > 0 && !capturing) rt_lt_warm_graph_workspace(st);
    return hit->op ? hit : NULL;
}

/* Uses persistent per-stream 32 MiB workspace eagerly and a private per-graph
 * 32 MiB workspace lease during capture (rt_lt_matmul internally falls back to
 * e->no_workspace_algo if no graph workspace lease is available; external captures
 * outside st->cu.is_capturing use no_workspace_algo to avoid sharing eager storage). */
static bool rt_fp8_lt_run(RtState *st, const RtLtEntry *e, CUdeviceptr a, CUdeviceptr w, CUdeviceptr c,
                          char *ec, char *eb, size_t ez) {
    bool ext_cap = !st->cu.is_capturing && rt_fp8_driver_is_capturing(st);
    const RtLtStreamBufs *eager = NULL;
    char ws_err[256] = {0};
    bool has_ws_ptr = true;
    if (ext_cap) {
        has_ws_ptr = false;
    } else if (e->workspace_size > 0 && !st->cu.is_capturing) {
        eager = rt_lt_stream_bufs(st, ws_err, sizeof(ws_err));
        has_ws_ptr = eager != NULL;
    }
    int64_t ep[3] = {0};
    int64_t afl = (e->has_no_workspace_algo ? 2 : 0) | (has_ws_ptr ? 4 : 0);
    if (w8a_fp8_exec_algo_plan(afl, (int64_t)e->workspace_size, (int64_t)e->workspace_size, (uint8_t *)ep,
                               sizeof(ep)) == 0) {
        if (ext_cap)
            rt_op_errf(ec, eb, ez, "ERR_CAPTURE",
                       "cuBLASLt FP8 QGEMM requires internal graph lease or workspace-free algo during external capture");
        else
            rt_op_errf(ec, eb, ez, "ERR_CUDA", "cuBLASLt FP8 workspace failed: %s", ws_err);
        return false;
    }
    const RtLtAlgo *algo = ep[0] == 2 ? &e->no_workspace_algo : &e->algo;
    RtSlot packed = {.dev_ptr = a};
    cublasStatus_t status = rt_lt_matmul(st, eager, e, (const void *)(uintptr_t)w, &packed, (void *)(uintptr_t)c, algo,
                                         (size_t)ep[1]);
    if (status != CUBLAS_STATUS_SUCCESS) {
        rt_cgraph_mark_failed(st);
        rt_op_errf(ec, eb, ez, "ERR_CUDA", "cuBLASLt FP8 QGEMM launch failed: %d", status);
        return false;
    }
    st->cublas_calls++;
    return true;
}

/* =========================================================================
 * Part 2: Full Production FP8 cuBLASLt Engine (RtFp8LtEngine)
 * ========================================================================= */

static inline bool rt_fp8_set_err(char *ec, char *eb, size_t ez, const char *code, const char *msg) {
    if (ec && code) strcpy(ec, code);
    if (eb && ez && msg) snprintf(eb, ez, "%s", msg);
    return false;
}

static inline bool rt_fp8_get_capture_state(const RtState *st, const RtFp8LtEngine *eng, CUstream stream,
                                            uint64_t *ext_capture_id_out) {
    uint64_t cid = 0, out_cid = 0;
    int cap = 0;
    int64_t rc = 0, mode = 3;
    if (st->cu.is_capturing) {
        mode = 0;
    } else if (eng && eng->fn_stream_get_capture_info_v2) {
        mode = 1;
        rc = (int64_t)eng->fn_stream_get_capture_info_v2(stream, &cap, &cid, NULL, NULL, NULL);
    } else if (eng && eng->fn_stream_is_capturing) {
        mode = 2;
        rc = (int64_t)eng->fn_stream_is_capturing(stream, &cap);
    }
    bool is_cap = w8a_fp8_capture_classify(mode, rc, cap, (int64_t)cid, (uint8_t *)&out_cid, sizeof(out_cid)) != 0;
    if (ext_capture_id_out) *ext_capture_id_out = out_cid;
    return is_cap;
}

static inline bool rt_fp8_is_stream_capturing(const RtState *st, const RtFp8LtEngine *eng, CUstream stream) {
    return rt_fp8_get_capture_state(st, eng, stream, NULL);
}

static inline void rt_fp8_cache_entry_destroy(struct RtCublasLt *lt, RtFp8CacheEntry *e) {
    if (!lt) return;
    if (e->ld) lt->layout_destroy(e->ld);
    if (e->lc) lt->layout_destroy(e->lc);
    if (e->lb) lt->layout_destroy(e->lb);
    if (e->la) lt->layout_destroy(e->la);
    if (e->op) lt->op_destroy(e->op);
    memset(e, 0, sizeof(*e));
}

static inline void rt_fp8_free_scratch_list(RtState *st, RtFp8ScratchNode *head, bool dev_free) {
    while (head) {
        RtFp8ScratchNode *prev = head->prev;
        if (dev_free && head->ptr) st->cu.cuMemFree_v2(head->ptr);
        free(head);
        head = prev;
    }
}

static inline void rt_fp8_free_all_pools(RtState *st, RtFp8LtEngine *eng, bool dev_ok) {
    RtFp8PoolState *p = &eng->pool;
    for (int i = 0; i < p->n_streams; ++i) {
        if (dev_ok && p->streams[i].workspace) st->cu.cuMemFree_v2(p->streams[i].workspace);
        rt_fp8_free_scratch_list(st, p->streams[i].scratch, dev_ok);
    }
    for (int i = 0; i < RT_MAX_CGRAPHS; ++i) {
        if (dev_ok && p->graph_ws[i]) st->cu.cuMemFree_v2(p->graph_ws[i]);
        rt_fp8_free_scratch_list(st, p->graph_scratch[i], dev_ok);
    }
    for (int i = 0; i < p->n_ext_graph_ws; ++i) {
        if (dev_ok && p->ext_graph_ws[i].workspace) st->cu.cuMemFree_v2(p->ext_graph_ws[i].workspace);
        rt_fp8_free_scratch_list(st, p->ext_graph_ws[i].scratch, dev_ok);
    }
    for (int i = 0; i < p->n_spare_graph_ws; ++i)
        if (dev_ok && p->spare_graph_ws[i]) st->cu.cuMemFree_v2(p->spare_graph_ws[i]);
    for (int i = 0; i < p->n_spare_graph_scratch; ++i)
        rt_fp8_free_scratch_list(st, p->spare_graph_scratch[i], dev_ok);
    rt_fp8_free_scratch_list(st, p->plan_scratch, dev_ok);
    rt_fp8_free_scratch_list(st, eng->retired_scratch, dev_ok);
}

/* Frees host-side wrapper nodes without touching CUDA driver state (for abandoned/poisoned sessions). */
static inline void rt_fp8_lt_engine_abandon_host(RtFp8LtEngine *eng) {
    if (!eng) return;
    rt_fp8_free_all_pools(NULL, eng, false);
    memset(eng, 0, sizeof(*eng));
}

/* Releases engine-owned cuBLASLt cache/prefs, workspaces, scratch, and auxiliary PTX module.
 * Leaves st->cublaslt lifecycle to rt_cuda_shutdown (which runs after all graphs are destroyed). */
static inline void rt_fp8_lt_engine_free(RtState *st, RtFp8LtEngine *eng) {
    if (!st || !eng) return;
    struct RtCublasLt *lt = st->cublaslt;
    if (lt && lt->handle) {
        for (int i = 0; i < RT_FP8_LT_CACHE_SIZE; ++i) rt_fp8_cache_entry_destroy(lt, &eng->cache[i]);
        if (eng->fp8_pref) lt->pref_destroy(eng->fp8_pref);
        if (eng->fp8_no_ws_pref) lt->pref_destroy(eng->fp8_no_ws_pref);
    }
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    bool dev_ok = st->cu.loaded && !st->poisoned && !cap_blocked && st->cu.cuMemFree_v2 != NULL;
    rt_fp8_free_all_pools(st, eng, dev_ok);
    if (!cap_blocked && st->cu.loaded && !st->poisoned) {
        if (eng->ev_start && st->cu.cuEventDestroy_v2) (void)st->cu.cuEventDestroy_v2(eng->ev_start);
        if (eng->ev_stop && st->cu.cuEventDestroy_v2) (void)st->cu.cuEventDestroy_v2(eng->ev_stop);
        if (eng->aux_mod && st->cu.cuModuleUnload) st->cu.cuModuleUnload(eng->aux_mod);
    } else if (cap_blocked && eng->aux_mod) {
        (void)rt_cublas_defer_stuck_handle((void *)eng->aux_mod);
    }
    memset(eng, 0, sizeof(*eng));
}

static inline bool rt_fp8_lt_engine_init(RtState *st, RtFp8LtEngine *eng, char *errbuf, size_t errsz) {
    if (!st || !eng) {
        if (errbuf && errsz) snprintf(errbuf, errsz, "rt_fp8_lt_engine_init: NULL state/engine");
        return false;
    }
    if (eng->initialized) return true;
    memset(eng, 0, sizeof(*eng));
    if (!st->cublaslt && !rt_cublaslt_init(st, errbuf, errsz)) return false;
    if (!st->cublaslt || !st->cublaslt->handle) {
        if (errbuf && errsz) snprintf(errbuf, errsz, "rt_fp8_lt_engine_init: libcublasLt unavailable");
        return false;
    }
    struct RtCublasLt *lt = st->cublaslt;
    typedef size_t (*FnLtVer)(void);
    FnLtVer fn_ver = (FnLtVer)dlsym(lt->lib, "cublasLtGetVersion");
    eng->lt_version = fn_ver ? fn_ver() : 0;
    int maj = 8, min_cc = 0;
    void *dl_cu = st->cu.dl_handle ? st->cu.dl_handle : RTLD_DEFAULT;
    if (dl_cu) {
        CUresult (*fn_attr)(int *, int, CUdevice) = NULL;
        CUresult (*fn_dev)(CUdevice *) = NULL;
        CUdevice dev = st->cu.dev;
        int a = 0, b = 0;
        if (rt_cublas_load_sym(dl_cu, "cuDeviceGetAttribute", &fn_attr) &&
            (!rt_cublas_load_sym(dl_cu, "cuCtxGetDevice", &fn_dev) || fn_dev(&dev) == CUDA_SUCCESS) &&
            fn_attr(&a, 75, dev) == CUDA_SUCCESS && fn_attr(&b, 76, dev) == CUDA_SUCCESS) {
            maj = a;
            min_cc = b;
        }
        (void)rt_cublas_load_sym(dl_cu, "cuStreamIsCapturing", &eng->fn_stream_is_capturing);
        (void)rt_cublas_load_sym(dl_cu, "cuStreamGetCaptureInfo_v2", &eng->fn_stream_get_capture_info_v2);
        (void)rt_cublas_load_sym(dl_cu, "cuMemsetD32Async", &eng->fn_memset_d32_async);
    }
    eng->cc_major = maj;
    eng->cc_minor = min_cc;
    const char *force_fb = getenv("ALIEN_ML_FP8_LT_FORCE_FALLBACK");
    int64_t caps = w8a_fp8_init_caps(maj, min_cc, (int64_t)eng->lt_version,
                                     (const uint8_t *)(force_fb ? force_fb : ""),
                                     force_fb ? (int64_t)strlen(force_fb) : 0);
    eng->has_hw_fp8 = (caps & 1) != 0;
    eng->has_native_outer_vec = (caps & 2) != 0;
    const char *emsg = NULL;
    if (rt_lt_make_pref(lt, &eng->fp8_pref, RT_FP8_LT_WORKSPACE_BYTES, RT_LT_RED_ALL) != CUBLAS_STATUS_SUCCESS ||
        rt_lt_make_pref(lt, &eng->fp8_no_ws_pref, 0u, 0u) != CUBLAS_STATUS_SUCCESS) {
        emsg = "failed creating cuBLASLt preferences";
        goto fail;
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    emsg = "built without generated PTX overlay";
    goto fail;
#else
    const char *ptx = eng->has_hw_fp8 ? RT_FP8_AUX_SM89_PTX : RT_FP8_AUX_SM80_PTX;
    if ((st->cu.cuModuleLoadDataEx(&eng->aux_mod, ptx, 0, NULL, NULL) != CUDA_SUCCESS || !eng->aux_mod) &&
        (!eng->has_hw_fp8 ||
         st->cu.cuModuleLoadDataEx(&eng->aux_mod, RT_FP8_AUX_SM80_PTX, 0, NULL, NULL) != CUDA_SUCCESS ||
         !eng->aux_mod)) {
        emsg = "failed loading auxiliary PTX";
        goto fail;
    }
    #define F8_F(f, n) {offsetof(RtFp8LtEngine, f), "alien_fp8_" n}
    static const struct { size_t off; const char *name; } fns[6] = {
        F8_F(fn_transpose_u8, "transpose_u8"), F8_F(fn_dequant_f32, "dequant_to_f32"),
        F8_F(fn_quant_bf16_vec, "quant_bf16_vec"), F8_F(fn_res_rmsnorm_bf16, "res_rmsnorm_bf16"),
        F8_F(fn_swiglu_bf16, "swiglu_bf16"), F8_F(fn_post_epilogue, "post_epilogue")};
    #undef F8_F
    for (int i = 0; i < 6; ++i) {
        if (st->cu.cuModuleGetFunction((CUfunction *)((uint8_t *)eng + fns[i].off), eng->aux_mod, fns[i].name) !=
            CUDA_SUCCESS) {
            emsg = "missing auxiliary PTX kernel entry";
            goto fail;
        }
    }
    if (eng->has_hw_fp8 && !st->cu.is_mock && st->cu.cuEventCreate && st->cu.cuEventElapsedTime) {
        (void)st->cu.cuEventCreate(&eng->ev_start, 0);
        (void)st->cu.cuEventCreate(&eng->ev_stop, 0);
    }
    eng->initialized = true;
    return true;
#endif
fail:
    if (errbuf && errsz && emsg) snprintf(errbuf, errsz, "rt_fp8_lt_engine_init: %s", emsg);
    rt_fp8_lt_engine_free(st, eng);
    return false;
}

static inline RtFp8ScratchNode *rt_fp8_alloc_scratch_node(RtState *st, size_t needed, char *errbuf, size_t errsz) {
    size_t cap = (size_t)fp8_as_scratch_cap((int64_t)needed);
    RtFp8ScratchNode *node = (RtFp8ScratchNode *)calloc(1, sizeof(*node));
    if (!node) {
        if (errbuf && errsz) snprintf(errbuf, errsz, "FP8 scratch host OOM");
        return NULL;
    }
    CUresult cr = st->cu.cuMemAlloc_v2(&node->ptr, cap);
    if (cr != CUDA_SUCCESS || !node->ptr) {
        free(node);
        if (errbuf && errsz) snprintf(errbuf, errsz, "FP8 scratch alloc (%zu B) failed: CUresult=%d", cap, (int)cr);
        return NULL;
    }
    st->cuda_allocs++;
    node->bytes = cap;
    return node;
}

static inline int64_t rt_fp8_cg_meta(void) {
    return (int64_t)((uint64_t)sizeof(RtCudaGraph) | ((uint64_t)offsetof(RtCudaGraph, in_use) << 32));
}

/* STREAM_FREE hook (called after stream synchronization): detaches and releases the stream's
 * eager 32 MiB workspace and scratch so freed streams never exhaust the 32-slot table or leak. */
static inline void rt_fp8_lt_on_stream_free(RtState *st, RtFp8LtEngine *eng, CUstream stream) {
    if (!st || !eng || !eng->initialized) return;
    RtFp8PoolState *p = &eng->pool;
    if (!rt_lt_graphs_live(st) && !p->has_external_capture && eng->retired_scratch) {
        rt_fp8_free_scratch_list(st, eng->retired_scratch, true);
        eng->retired_scratch = NULL;
    }
    int64_t idx = fp8_as_find_u64((const uint8_t *)p->streams, (int64_t)sizeof(p->streams),
                                  (int64_t)sizeof(RtFp8StreamSlot), p->n_streams, (int64_t)(uintptr_t)stream);
    uint64_t gone[2] = {0, 0};
    if (idx < 0 || w8a_fp8_stream_detach((uint8_t *)p, sizeof(*p), idx, (uint8_t *)gone, sizeof(gone)) == 0) return;
    if (gone[0] && st->cu.cuMemFree_v2) st->cu.cuMemFree_v2((CUdeviceptr)gone[0]);
    rt_fp8_free_scratch_list(st, (RtFp8ScratchNode *)(uintptr_t)gone[1], true);
}

static inline RtFp8StreamSlot *rt_fp8_get_stream_slot(RtState *st, RtFp8LtEngine *eng, CUstream stream,
                                                      bool capturing, char *errbuf, size_t errsz) {
    RtFp8PoolState *p = &eng->pool;
    int64_t idx = fp8_as_find_u64((const uint8_t *)p->streams, (int64_t)sizeof(p->streams),
                                  (int64_t)sizeof(RtFp8StreamSlot), p->n_streams, (int64_t)(uintptr_t)stream);
    if (idx >= 0) return &p->streams[idx];
    if (capturing) {
        if (errbuf && errsz) snprintf(errbuf, errsz, "FP8 cuBLASLt stream workspace cold during CUDA Graph capture; call warmup_stream first");
        return NULL;
    }
    if (p->n_streams >= RT_FP8_LT_MAX_STREAMS) {
        if (errbuf && errsz) snprintf(errbuf, errsz, "FP8 cuBLASLt stream table full (%d)", RT_FP8_LT_MAX_STREAMS);
        return NULL;
    }
    CUdeviceptr ws = 0;
    CUresult cr = st->cu.cuMemAlloc_v2(&ws, RT_FP8_LT_WORKSPACE_BYTES);
    if (cr != CUDA_SUCCESS || !ws) {
        if (errbuf && errsz) snprintf(errbuf, errsz, "FP8 cuBLASLt 32 MiB workspace alloc failed: CUresult=%d", (int)cr);
        return NULL;
    }
    st->cuda_allocs++;
    RtFp8StreamSlot *slot = &p->streams[p->n_streams++];
    slot->stream = stream;
    slot->workspace = ws;
    slot->scratch = NULL;
    slot->sc_bytes = 0;
    return slot;
}

/* Guarantees private per-graph / per-external-capture scratch isolation: during capture, NEVER
 * returns eager slot->scratch (public graphs may replay asynchronously on any stream). */
static inline CUdeviceptr rt_fp8_ensure_scratch(RtState *st, RtFp8LtEngine *eng, RtFp8StreamSlot *slot,
                                                size_t needed, bool capturing, uint64_t ext_capture_id,
                                                char *errbuf, size_t errsz) {
    if (needed == 0) return 0;
    RtFp8PoolState *p = &eng->pool;
    int64_t rq[7] = {slot ? (int64_t)(slot - p->streams) : -1,
                     (int64_t)needed,
                     (capturing ? 1 : 0) | (st->cu.is_capturing ? 2 : 0) | (st->plan_own_capture ? 4 : 0),
                     st->cu.capturing_gid,
                     (int64_t)ext_capture_id,
                     0,
                     0};
    uint64_t out[2] = {0, 0};
    int64_t rc = w8a_fp8_ensure_scratch_plan((uint8_t *)p, sizeof(*p), (const uint8_t *)st->cgraphs,
                                             sizeof(st->cgraphs), rt_fp8_cg_meta(), (const uint8_t *)rq, sizeof(rq),
                                             (uint8_t *)out, sizeof(out));
    if (rc == 1) return ((RtFp8ScratchNode *)(uintptr_t)out[0])->ptr;
    if (rc < 0) {
        if (errbuf && errsz) {
            const char *kind = rc == -1 ? "plan" : (rc == -3 ? "external CUDA Graph" : "CUDA Graph");
            snprintf(errbuf, errsz, "FP8 cuBLASLt %s scratch (%zu B) cold during capture; pre-warm stream", kind,
                     needed);
        }
        return 0;
    }
    RtFp8ScratchNode *node = rt_fp8_alloc_scratch_node(st, needed, errbuf, errsz);
    if (!node) return 0;
    rq[5] = (int64_t)(uintptr_t)node;
    rq[6] = (int64_t)node->bytes;
    (void)w8a_fp8_ensure_scratch_plan((uint8_t *)p, sizeof(*p), (const uint8_t *)st->cgraphs, sizeof(st->cgraphs),
                                      rt_fp8_cg_meta(), (const uint8_t *)rq, sizeof(rq), (uint8_t *)out, sizeof(out));
    rt_fp8_free_scratch_list(st, (RtFp8ScratchNode *)(uintptr_t)out[0], true);
    return node->ptr;
}

static inline void rt_fp8_reclaim_dead_scratch(RtState *st, RtFp8LtEngine *eng) {
    uint64_t to_free[RT_MAX_CGRAPHS];
    int64_t nf = w8a_fp8_reclaim_dead((uint8_t *)&eng->pool, sizeof(eng->pool), (const uint8_t *)st->cgraphs,
                                      sizeof(st->cgraphs), rt_fp8_cg_meta(), 1, (uint8_t *)to_free, sizeof(to_free)) &
                 65535;
    for (int64_t i = 0; i < nf; ++i) rt_fp8_free_scratch_list(st, (RtFp8ScratchNode *)(uintptr_t)to_free[i], true);
}

static inline void rt_fp8_warm_graph_pool(RtState *st, RtFp8LtEngine *eng, bool capturing) {
    if (capturing) return;
    uint64_t to_free[RT_MAX_CGRAPHS];
    int64_t r = w8a_fp8_reclaim_dead((uint8_t *)&eng->pool, sizeof(eng->pool), (const uint8_t *)st->cgraphs,
                                     sizeof(st->cgraphs), rt_fp8_cg_meta(), 3, (uint8_t *)to_free, sizeof(to_free));
    for (int64_t i = 0; i < (r & 65535); ++i)
        rt_fp8_free_scratch_list(st, (RtFp8ScratchNode *)(uintptr_t)to_free[i], true);
    int64_t need_ws = (r >> 16) & 65535;
    for (int64_t w = 0; w < need_ws && eng->pool.n_spare_graph_ws < RT_FP8_LT_GRAPH_RESERVES; ++w) {
        CUdeviceptr ptr = 0;
        if (st->cu.cuMemAlloc_v2(&ptr, RT_FP8_LT_WORKSPACE_BYTES) != CUDA_SUCCESS || !ptr) break;
        st->cuda_allocs++;
        eng->pool.spare_graph_ws[eng->pool.n_spare_graph_ws++] = ptr;
    }
}

static inline bool rt_fp8_warm_graph_scratch(RtState *st, RtFp8LtEngine *eng, size_t min_bytes,
                                             bool capturing, char *errbuf, size_t errsz) {
    if (capturing || min_bytes == 0) return true;
    rt_fp8_reclaim_dead_scratch(st, eng);
    RtFp8PoolState *p = &eng->pool;
    int64_t mask = w8a_fp8_warm_scratch_mask((const uint8_t *)p, sizeof(*p), (int64_t)min_bytes);
    for (int i = 0; i < RT_FP8_LT_GRAPH_RESERVES; ++i) {
        if (!(mask & (1LL << i))) continue;
        RtFp8ScratchNode *fresh = rt_fp8_alloc_scratch_node(st, min_bytes, errbuf, errsz);
        if (!fresh) return false;
        if (i < p->n_spare_graph_scratch)
            rt_fp8_free_scratch_list(st, p->spare_graph_scratch[i], true);
        else
            p->n_spare_graph_scratch = i + 1;
        p->spare_graph_scratch[i] = fresh;
        p->spare_sc_bytes[i] = fresh->bytes;
    }
    if (mask & 16) {
        RtFp8ScratchNode *fresh = rt_fp8_alloc_scratch_node(st, min_bytes, errbuf, errsz);
        if (!fresh) return false;
        if (p->plan_scratch) {
            if (rt_lt_graphs_live(st)) {
                p->plan_scratch->prev = eng->retired_scratch;
                eng->retired_scratch = p->plan_scratch;
            } else
                rt_fp8_free_scratch_list(st, p->plan_scratch, true);
        }
        p->plan_scratch = fresh;
        p->plan_sc_bytes = fresh->bytes;
    }
    return true;
}

/* Pre-allocates the 32 MiB stream workspace, spare graph workspace pool, and optional eager +
 * per-graph spare scratch pools BEFORE CUDA Graph capture begins. Safe to call repeatedly. */
static inline bool rt_fp8_lt_engine_warmup_stream(RtState *st, RtFp8LtEngine *eng, CUstream stream,
                                                  size_t min_scratch_bytes, char *errbuf, size_t errsz) {
    if (!eng || !eng->initialized) {
        if (!rt_fp8_lt_engine_init(st, eng, errbuf, errsz)) return false;
    }
    bool cap = rt_fp8_is_stream_capturing(st, eng, stream);
    RtFp8StreamSlot *slot = rt_fp8_get_stream_slot(st, eng, stream, cap, errbuf, errsz);
    if (!slot) return false;
    if (min_scratch_bytes > 0 && (!rt_fp8_ensure_scratch(st, eng, slot, min_scratch_bytes, cap, 0, errbuf, errsz) ||
                                  !rt_fp8_warm_graph_scratch(st, eng, min_scratch_bytes, cap, errbuf, errsz)))
        return false;
    rt_fp8_warm_graph_pool(st, eng, cap);
    return true;
}

static inline CUdeviceptr rt_fp8_pick_workspace(RtState *st, RtFp8LtEngine *eng, RtFp8StreamSlot *slot,
                                                bool capturing, uint64_t ext_capture_id) {
    int64_t rq[6] = {slot ? (int64_t)slot->workspace : 0,
                     (st->cublaslt && st->cublaslt->plan_ws) ? (int64_t)st->cublaslt->plan_ws : 0,
                     (capturing ? 1 : 0) | (st->cu.is_capturing ? 2 : 0) | (st->plan_own_capture ? 4 : 0),
                     st->cu.capturing_gid,
                     (int64_t)ext_capture_id,
                     0};
    return (CUdeviceptr)(uint64_t)w8a_fp8_pick_workspace((uint8_t *)&eng->pool, sizeof(eng->pool),
                                                         (const uint8_t *)st->cgraphs, sizeof(st->cgraphs),
                                                         rt_fp8_cg_meta(), (const uint8_t *)rq, sizeof(rq));
}

static inline RtFp8CacheEntry *rt_fp8_cache_lookup_or_prepare(RtState *st, RtFp8LtEngine *eng,
                                                              const RtFp8CacheKey *key) {
    struct RtCublasLt *lt = st->cublaslt;
    RtFp8CacheMeta cm = {.stride = (int64_t)sizeof(RtFp8CacheEntry),
                         .used_off = (int64_t)offsetof(RtFp8CacheEntry, used),
                         .key_off = (int64_t)offsetof(RtFp8CacheEntry, key),
                         .cap = RT_FP8_LT_CACHE_SIZE,
                         .key = *key};
    int64_t sl = fp8_as_cache_lookup((const uint8_t *)eng->cache, (int64_t)sizeof(eng->cache), (uint8_t *)eng->cache_ht,
                                     (int64_t)sizeof(eng->cache_ht), (uint8_t *)&cm, (int64_t)sizeof(cm));
    if (sl < 0 || sl >= RT_FP8_LT_CACHE_SIZE) return NULL;
    RtFp8CacheEntry *lru = &eng->cache[sl];
    if (cm.is_hit) {
        lru->used = ++eng->cache_clock;
        eng->cache_hits++;
        return lru;
    }
    eng->cache_misses++;
    rt_fp8_cache_entry_destroy(lt, lru);

    RtFp8CacheEntry f = {.key = *key};
    bool found = rt_fp8_apply_desc_plan(lt, key, &f.op, &f.la, &f.lb, &f.lc, &f.ld, false) &&
                 rt_fp8_select_heur(lt, eng->fp8_pref, eng->fp8_no_ws_pref, f.op, f.la, f.lb, f.lc, f.ld,
                                    RT_FP8_LT_WORKSPACE_BYTES, &f.algo, &f.ws_bytes, &f.no_ws_algo, &f.has_no_ws);
    if (!found) {
        rt_fp8_cache_entry_destroy(lt, &f);
        f.key = *key;
        f.valid = false;
    } else {
        f.det_algo = f.algo;
        f.det_ws_bytes = f.ws_bytes;
        f.valid = true;
    }
    f.used = ++eng->cache_clock;
    *lru = f;
    return lru;
}

static inline bool rt_fp8_launch_aux(RtState *st, CUfunction fn, CUstream stream, unsigned gx, unsigned gy, unsigned bx,
                                     unsigned by, void **params, const char *name, char *ec, char *eb, size_t ez) {
    CUresult cr = st->cu.cuLaunchKernel(fn, gx, gy, 1, bx, by, 1, 0, stream, params, NULL);
    if (cr != CUDA_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return rt_op_errf(ec, eb, ez, "ERR_CUDA", "%s launch failed: CUresult=%d", name, (int)cr);
    }
    return true;
}

static inline bool rt_fp8_aux_grid_launch(RtState *st, CUfunction fn, CUstream stream, const RtFp8AuxReq *rq,
                                          unsigned bx, unsigned by, void **params, const char *name, char *ec, char *eb,
                                          size_t ez) {
    RtFp8AuxOut go = {0};
    (void)fp8_as_aux_grid((const uint8_t *)rq, sizeof(*rq), (uint8_t *)&go, sizeof(go));
    return rt_fp8_launch_aux(st, fn, stream, (unsigned)go.gx, (unsigned)go.gy, bx, by, params, name, ec, eb, ez);
}

static inline bool rt_fp8_launch_transpose(RtState *st, RtFp8LtEngine *eng, CUstream stream,
                                           CUdeviceptr src, CUdeviceptr dst, int64_t rows, int64_t cols,
                                           char *ec, char *eb, size_t ez) {
    RtFp8AuxReq rq = {.op = 1, .d0 = rows, .d1 = cols};
    void *params[] = {&src, &dst, &rows, &cols};
    if (!rt_fp8_aux_grid_launch(st, eng->fn_transpose_u8, stream, &rq, 32, 8, params, "alien_fp8_transpose_u8", ec, eb,
                                ez))
        return false;
    eng->calls_transposes++;
    return true;
}

static inline bool rt_fp8_launch_dequant_f32(RtState *st, RtFp8LtEngine *eng, CUstream stream,
                                             CUdeviceptr src, CUdeviceptr dst, int64_t n, int is_e5m2,
                                             char *ec, char *eb, size_t ez) {
    RtFp8AuxReq rq = {.op = 2, .d0 = n};
    uint32_t e5 = is_e5m2 ? 1u : 0u;
    void *params[] = {&src, &dst, &n, &e5};
    return rt_fp8_aux_grid_launch(st, eng->fn_dequant_f32, stream, &rq, 256, 1, params, "alien_fp8_dequant_to_f32", ec,
                                  eb, ez);
}

static inline bool rt_fp8_launch_quant_bf16_vec(RtState *st, RtFp8LtEngine *eng, CUstream stream,
                                                CUdeviceptr src, CUdeviceptr dst, CUdeviceptr scale_inv,
                                                int64_t n, char *ec, char *eb, size_t ez) {
    int64_t hw89 = (eng->cc_major > 8 || (eng->cc_major == 8 && eng->cc_minor >= 9)) ? 1 : 0;
    RtFp8AuxReq rq = {.op = 3, .d0 = n, .p0 = (int64_t)src, .p1 = (int64_t)dst, .flags = hw89};
    void *params[] = {&src, &dst, &scale_inv, &n};
    return rt_fp8_aux_grid_launch(st, eng->fn_quant_bf16_vec, stream, &rq, 256, 1, params, "alien_fp8_quant_bf16_vec",
                                  ec, eb, ez);
}

static inline bool rt_fp8_launch_res_rmsnorm_bf16(RtState *st, RtFp8LtEngine *eng, CUstream stream,
                                                  CUdeviceptr x, CUdeviceptr r, CUdeviceptr w,
                                                  CUdeviceptr xsum, CUdeviceptr y,
                                                  int64_t rows, int64_t cols, float eps,
                                                  char *ec, char *eb, size_t ez) {
    RtFp8AuxReq rq = {.op = 4, .d0 = rows};
    void *params[] = {&x, &r, &w, &xsum, &y, &rows, &cols, &eps};
    if (!rt_fp8_aux_grid_launch(st, eng->fn_res_rmsnorm_bf16, stream, &rq, 256, 1, params, "alien_fp8_res_rmsnorm_bf16",
                                ec, eb, ez))
        return false;
    st->cuda_launches++;
    return true;
}

static inline bool rt_fp8_launch_swiglu_bf16(RtState *st, RtFp8LtEngine *eng, CUstream stream,
                                             CUdeviceptr gate, CUdeviceptr up, CUdeviceptr y,
                                             int64_t rows, int64_t cols, int64_t ld_in,
                                             char *ec, char *eb, size_t ez) {
    RtFp8AuxReq rq = {.op = 5, .d0 = rows, .d1 = cols, .d2 = ld_in, .p0 = (int64_t)gate, .p1 = (int64_t)up,
                      .p2 = (int64_t)y, .flags = eng->has_hw_fp8 ? 1 : 0};
    void *params[] = {&gate, &up, &y, &rows, &cols, &ld_in};
    if (!rt_fp8_aux_grid_launch(st, eng->fn_swiglu_bf16, stream, &rq, 256, 1, params, "alien_fp8_swiglu_bf16", ec, eb,
                                ez))
        return false;
    st->cuda_launches++;
    return true;
}

static inline bool rt_fp8_launch_post_flags(RtState *st, RtFp8LtEngine *eng, CUstream stream, CUdeviceptr in_p,
                                            const RtFp8GemmDesc *desc, uint32_t flags, bool do_amax_d, char *ec,
                                            char *eb, size_t ez) {
    if (do_amax_d && desc->amax_d_ptr) {
        if (!eng->fn_memset_d32_async) {
            rt_cgraph_mark_failed(st);
            return rt_fp8_set_err(ec, eb, ez, "ERR_CUDA", "cuMemsetD32Async unavailable for amax_d initialization");
        }
        CUresult mr = eng->fn_memset_d32_async(desc->amax_d_ptr, 0u, 1, stream);
        if (mr != CUDA_SUCCESS) {
            rt_cgraph_mark_failed(st);
            return rt_op_errf(ec, eb, ez, "ERR_CUDA", "cuMemsetD32Async(amax_d) failed: CUresult=%d", (int)mr);
        }
    }
    CUdeviceptr c_p = desc->c_ptr, d_p = desc->d_ptr, b_p = desc->bias_ptr;
    CUdeviceptr sca = desc->scale_a_ptr, scb = desc->scale_b_ptr, scc = desc->scale_c_ptr, scd = desc->scale_d_ptr;
    CUdeviceptr amax = desc->amax_d_ptr, ramax = desc->row_amax_d_ptr;
    int64_t m = desc->m, n = desc->n;
    float alpha = desc->alpha, beta = desc->beta;
    void *params[] = {&in_p, &c_p, &d_p, &b_p, &sca, &scb, &scc, &scd, &amax, &ramax, &m, &n, &flags, &alpha, &beta};
    return rt_fp8_launch_aux(st, eng->fn_post_epilogue, stream, (unsigned)m, 1, 256, 1, params,
                             "alien_fp8_post_epilogue", ec, eb, ez);
}

static inline bool rt_fp8_launch_post_epilogue(RtState *st, RtFp8LtEngine *eng, CUstream stream, CUdeviceptr in_p,
                                               RtFp8Dtype in_dt, const RtFp8GemmDesc *desc, bool apply_bias,
                                               bool apply_ab, bool write_d, RtFp8Epilogue post_epi, bool do_amax_d,
                                               bool do_row_amax_d, char *ec, char *eb, size_t ez) {
    RtFp8PostReq rq = {(int64_t)in_dt, (int64_t)desc->d_dtype, (int64_t)desc->bias_dtype, (int64_t)post_epi,
                       (int64_t)desc->scale_mode, apply_bias ? 1 : 0, apply_ab ? 1 : 0, write_d ? 1 : 0,
                       desc->scale_a_ptr ? 1 : 0, desc->scale_b_ptr ? 1 : 0, desc->scale_c_ptr ? 1 : 0,
                       desc->scale_d_ptr ? 1 : 0, (do_amax_d && desc->amax_d_ptr) ? 1 : 0,
                       ((do_row_amax_d && desc->row_amax_d_ptr) ? 1 : 0) |
                           ((desc->c_ptr && desc->beta != 0.0f) ? 2 : 0)};
    uint32_t flags = (uint32_t)fp8_as_post_epi_flags((const uint8_t *)&rq, sizeof(rq));
    return rt_fp8_launch_post_flags(st, eng, stream, in_p, desc, flags, do_amax_d, ec, eb, ez);
}

static inline uint64_t rt_fp8_now_ns(void) { return rt_lt_monotonic_ns(); }

static inline bool rt_fp8_warm_one(struct RtCublasLt *lt, CUstream stream, const RtFp8CacheEntry *hit,
                                   CUdeviceptr la_p, CUdeviceptr lb_p, const void *c_arg, CUdeviceptr tune_d,
                                   float alpha, const RtLtHeuristic *h, void *ws) {
    float zb = 0.0f;
    return lt->matmul(lt->handle, hit->op, &alpha, (const void *)(uintptr_t)la_p, hit->la,
                      (const void *)(uintptr_t)lb_p, hit->lb, &zb, c_arg, hit->lc, (void *)(uintptr_t)tune_d, hit->ld,
                      &h->algo, ws, h->workspace_size, stream) == CUBLAS_STATUS_SUCCESS;
}

static inline bool rt_fp8_time_reps(RtState *st, RtFp8LtEngine *eng, CUstream stream, const RtFp8CacheEntry *hit,
                                    CUdeviceptr la_p, CUdeviceptr lb_p, const void *c_arg, CUdeviceptr tune_d,
                                    float alpha, const RtLtHeuristic *h, void *ws, int reps, float *ms_out) {
    struct RtCublasLt *lt = st->cublaslt;
    float ms = 0.0f;
    if (st->cu.cuEventRecord(eng->ev_start, stream) != CUDA_SUCCESS) return false;
    for (int rr = 0; rr < reps; ++rr)
        if (!rt_fp8_warm_one(lt, stream, hit, la_p, lb_p, c_arg, tune_d, alpha, h, ws)) return false;
    if (st->cu.cuEventRecord(eng->ev_stop, stream) != CUDA_SUCCESS ||
        st->cu.cuEventSynchronize(eng->ev_stop) != CUDA_SUCCESS ||
        st->cu.cuEventElapsedTime(&ms, eng->ev_start, eng->ev_stop) != CUDA_SUCCESS || !isfinite(ms) || ms <= 0.0f)
        return false;
    *ms_out = ms / (float)reps;
    return true;
}

/* Empirically autotunes up to RT_FP8_LT_HEURISTIC_MAX cuBLASLt FP8 candidates into a temporary scratch
 * output buffer (leaving caller's C/D untouched) once per cached shape on hardware FP8 GPUs outside capture.
 * Skipped under SET_DETERMINISTIC 1 so heuristic #0 stays bitwise reproducible across runs. */
static inline void rt_fp8_tune_entry(RtState *st, RtFp8LtEngine *eng, CUstream stream, RtFp8StreamSlot *slot,
                                     RtFp8CacheEntry *hit, CUdeviceptr lt_a_ptr, CUdeviceptr lt_b_ptr, float alpha) {
    if (st->deterministic) return;
    hit->tuned = true;
    const char *dis = getenv("ALIEN_ML_FP8_LT_AUTOTUNE");
    if (!eng->has_hw_fp8 || st->cu.is_mock || hit->key.has_amax_d || !eng->ev_start || !eng->ev_stop ||
        !st->cu.cuEventRecord || !st->cu.cuEventSynchronize || !st->cu.cuEventElapsedTime ||
        (dis && dis[0] == '0' && dis[1] == '\0'))
        return;
    RtFp8TunePlan tp;
    memset(&tp, 0, sizeof(tp));
    if (!fp8_as_tune_plan(hit->key.m, hit->key.n, hit->key.k, hit->key.d_cu_dt, (uint8_t *)&tp, sizeof(tp))) return;
    struct RtCublasLt *lt = st->cublaslt;
    RtLtHeuristic hs[RT_FP8_LT_HEURISTIC_MAX];
    int cnt = 0;
    if (lt->heuristic(lt->handle, hit->op, hit->la, hit->lb, hit->lc, hit->ld, eng->fp8_pref, RT_FP8_LT_HEURISTIC_MAX,
                      hs, &cnt) != CUBLAS_STATUS_SUCCESS ||
        cnt <= 1)
        return;
    if (cnt > RT_FP8_LT_HEURISTIC_MAX) cnt = RT_FP8_LT_HEURISTIC_MAX;
    CUdeviceptr tune_d = 0;
    if (st->cu.cuMemAlloc_v2(&tune_d, (size_t)tp.tune_bytes) != CUDA_SUCCESS || !tune_d) return;
    const void *c_arg = (hit->key.c_cu_dt == hit->key.d_cu_dt) ? (const void *)(uintptr_t)tune_d : NULL;
    void *eager_ws = slot ? (void *)(uintptr_t)slot->workspace : NULL;
    uint8_t tc_buf[80];
    int64_t n_valid = w8a_fp8_tune_collect((const uint8_t *)hs, sizeof(hs), cnt, tp.lim_cnt, eager_ws ? 1 : 0,
                                           RT_FP8_LT_WORKSPACE_BYTES, tc_buf, sizeof(tc_buf));
    int64_t first_i64 = -1;
    memcpy(&first_i64, tc_buf, 8);
    int first_i = (int)first_i64;
    if (first_i >= 0) {
        uint64_t deadline = rt_fp8_now_ns() + RT_FP8_LT_TUNE_BUDGET_NS;
        int best_i = tp.is_large ? -1 : first_i;
        RtFp8TopK top = {.idx = {first_i, -1, -1, -1}, .ms = {0x7F7FFFFFu, 0x7F7FFFFFu, 0x7F7FFFFFu, 0x7F7FFFFFu}};
        int64_t n_top = 0, max_k = tp.is_large ? 3 : 4;
        if (tp.prewarm > 0) {
            void *ws0 = hs[first_i].workspace_size ? eager_ws : NULL;
            for (int pw = 0; pw < (int)tp.prewarm; ++pw)
                (void)rt_fp8_warm_one(lt, stream, hit, lt_a_ptr, lt_b_ptr, c_arg, tune_d, alpha, &hs[first_i], ws0);
            (void)st->cu.cuStreamSynchronize(stream);
        }
        float first_scr_ms = 1e30f;
        for (int vi = 0; vi < (int)n_valid; ++vi) {
            int i = (int)tc_buf[16 + vi];
            if (i > first_i && rt_fp8_now_ns() > deadline) break;
            void *ws = hs[i].workspace_size ? eager_ws : NULL;
            float ms = 0.0f;
            if (!rt_fp8_warm_one(lt, stream, hit, lt_a_ptr, lt_b_ptr, c_arg, tune_d, alpha, &hs[i], ws) ||
                !rt_fp8_time_reps(st, eng, stream, hit, lt_a_ptr, lt_b_ptr, c_arg, tune_d, alpha, &hs[i], ws,
                                  (int)tp.probe_rep, &ms))
                continue;
            if (tp.is_large && i > first_i && rt_fp8_now_ns() > deadline) break;
            if (i == first_i) {
                first_scr_ms = ms;
                if (tp.is_large) best_i = first_i;
            }
            uint32_t mu = 0;
            memcpy(&mu, &ms, 4);
            n_top = fp8_as_topk_insert((uint8_t *)&top, sizeof(top), n_top | (max_k << 8), i, mu);
        }
        if (!tp.is_large) {
            n_top = fp8_as_top4_ensure((uint8_t *)&top, sizeof(top), n_top, first_i);
            float best_ms = 1e30f, first_ms = 1e30f;
            for (int k = 0; k < (int)n_top; ++k) {
                int ci = top.idx[k];
                if (ci < 0) continue;
                void *ws = hs[ci].workspace_size ? eager_ws : NULL;
                bool ok_c = rt_fp8_warm_one(lt, stream, hit, lt_a_ptr, lt_b_ptr, c_arg, tune_d, alpha, &hs[ci], ws);
                uint32_t su[3] = {0};
                for (int s = 0; ok_c && s < 3; ++s) {
                    float m_s = 0.0f;
                    ok_c = rt_fp8_time_reps(st, eng, stream, hit, lt_a_ptr, lt_b_ptr, c_arg, tune_d, alpha, &hs[ci], ws,
                                            (int)tp.final_rep, &m_s);
                    if (ok_c) memcpy(&su[s], &m_s, 4);
                }
                if (!ok_c) continue;
                uint32_t mu = (uint32_t)fp8_as_median3_u32(su[0], su[1], su[2]);
                float med = 0.0f;
                memcpy(&med, &mu, 4);
                if (ci == first_i && med > 0.0f) first_ms = med;
                if (med > 0.0f && med < best_ms) {
                    best_ms = med;
                    best_i = ci;
                }
            }
            if (best_i != first_i && first_ms < 1e29f && !(best_ms < first_ms * 0.996f)) best_i = first_i;
        } else {
            float top0_ms = 1e30f;
            if (n_top > 0) memcpy(&top0_ms, &top.ms[0], 4);
            if (n_top > 0 && top.idx[0] != first_i && (first_scr_ms >= 1e29f || top0_ms < first_scr_ms * 0.997f)) {
                int base_idx = (first_scr_ms >= 1e29f) ? top.idx[0] : first_i;
                void *ws0 = hs[base_idx].workspace_size ? eager_ws : NULL;
                float best_gain = 1.020f;
                best_i = base_idx;
                for (int k = 0; k < (int)n_top; ++k) {
                    int ci = top.idx[k];
                    if (ci < 0 || ci == base_idx || rt_fp8_now_ns() > deadline) continue;
                    void *wsc = hs[ci].workspace_size ? eager_ws : NULL;
                    uint32_t ra_u[4] = {0}, rb_u[4] = {0};
                    bool ok_c = true;
                    for (int r = 0; ok_c && r < 2; ++r) {
                        for (int q = 0; ok_c && q < 4; ++q) {
                            int idx = (int)w8a_fp8_tune_h2h_step(r, q, base_idx, ci, -1, (uint8_t *)ra_u, 16,
                                                                 (uint8_t *)rb_u, 16);
                            float ms_q = 0.0f;
                            ok_c = rt_fp8_now_ns() <= deadline &&
                                   rt_fp8_time_reps(st, eng, stream, hit, lt_a_ptr, lt_b_ptr, c_arg, tune_d, alpha,
                                                    &hs[idx], idx == base_idx ? ws0 : wsc, (int)tp.n_rep_h2h, &ms_q) &&
                                   rt_fp8_now_ns() <= deadline;
                            if (ok_c) {
                                uint32_t mu = 0;
                                memcpy(&mu, &ms_q, 4);
                                (void)w8a_fp8_tune_h2h_step(r, q, base_idx, ci, (int64_t)mu, (uint8_t *)ra_u, 16,
                                                            (uint8_t *)rb_u, 16);
                            }
                        }
                    }
                    if (!ok_c) continue;
                    (void)fp8_as_sort4_u32((uint8_t *)ra_u, 16);
                    (void)fp8_as_sort4_u32((uint8_t *)rb_u, 16);
                    float fv[4];
                    memcpy(&fv[0], &ra_u[1], 8);
                    memcpy(&fv[2], &rb_u[1], 8);
                    float gain = (fv[0] + fv[1]) / (fv[2] + fv[3]);
                    if (gain > best_gain) {
                        best_gain = gain;
                        best_i = ci;
                    }
                }
            }
        }
        if (best_i >= 0) {
            hit->algo = hs[best_i].algo;
            hit->ws_bytes = hs[best_i].workspace_size;
        }
    }
    (void)st->cu.cuStreamSynchronize(stream);
    (void)st->cu.cuMemFree_v2(tune_d);
}

static inline bool rt_fp8_bind_and_run_lt(RtState *st, RtFp8LtEngine *eng, CUstream stream, RtFp8StreamSlot *slot,
                                          bool capturing, uint64_t ext_capture_id, RtFp8CacheEntry *hit,
                                          CUdeviceptr lt_a_ptr, CUdeviceptr lt_b_ptr, CUdeviceptr c_ptr,
                                          CUdeviceptr d_ptr, CUdeviceptr bias_ptr, CUdeviceptr sc_b_ptr,
                                          CUdeviceptr sc_a_ptr, CUdeviceptr sc_c_ptr, CUdeviceptr sc_d_ptr,
                                          CUdeviceptr amax_d_ptr, float alpha, float beta, char *ec, char *eb,
                                          size_t ez) {
    struct RtCublasLt *lt = st->cublaslt;
    uint64_t bptrs[6] = {bias_ptr, sc_b_ptr, sc_a_ptr, sc_c_ptr, sc_d_ptr, amax_d_ptr};
    RtLtDescAttr battrs[6];
    int64_t nba = w8a_fp8_bind_attrs_plan((const uint8_t *)&hit->key, sizeof(hit->key), (const uint8_t *)bptrs,
                                          sizeof(bptrs), (uint8_t *)battrs, sizeof(battrs));
    for (int64_t i = 0; i < nba; ++i) {
        void *p = (void *)(uintptr_t)battrs[i].val;
        if (lt->op_set(hit->op, (RtLtOpAttr)battrs[i].attr, &p, sizeof(p)) != CUBLAS_STATUS_SUCCESS) {
            rt_cgraph_mark_failed(st);
            return rt_op_errf(ec, eb, ez, "ERR_CUDA", "cuBLASLt bind attr=%u failed", battrs[i].attr);
        }
    }
    if (!capturing && !hit->tuned && !st->deterministic)
        rt_fp8_tune_entry(st, eng, stream, slot, hit, lt_a_ptr, lt_b_ptr, alpha);
    size_t want_ws = st->deterministic ? hit->det_ws_bytes : hit->ws_bytes;
    CUdeviceptr ws_ptr = want_ws > 0 ? rt_fp8_pick_workspace(st, eng, slot, capturing, ext_capture_id) : 0;
    int64_t ep[3] = {0};
    int64_t afl = (st->deterministic ? 1 : 0) | (hit->has_no_ws ? 2 : 0) | (ws_ptr ? 4 : 0) |
                  (beta != 0.0f ? 8 : 0) | (hit->key.c_cu_dt == hit->key.d_cu_dt ? 16 : 0);
    if (w8a_fp8_exec_algo_plan(afl, (int64_t)hit->ws_bytes, (int64_t)hit->det_ws_bytes, (uint8_t *)ep, sizeof(ep)) ==
        0) {
        rt_cgraph_mark_failed(st);
        return rt_fp8_set_err(ec, eb, ez, capturing ? "ERR_CAPTURE" : "ERR_CUDA", "cuBLASLt FP8 workspace unavailable");
    }
    const RtLtAlgo *algo = ep[0] == 2 ? &hit->no_ws_algo : (ep[0] == 1 ? &hit->det_algo : &hit->algo);
    const void *c_arg = ep[2] == 0 ? (const void *)(uintptr_t)c_ptr
                                   : (ep[2] == 1 ? (const void *)(uintptr_t)d_ptr : NULL);
    cublasStatus_t s = lt->matmul(lt->handle, hit->op, &alpha, (const void *)(uintptr_t)lt_a_ptr, hit->la,
                                  (const void *)(uintptr_t)lt_b_ptr, hit->lb, &beta, c_arg, hit->lc,
                                  (void *)(uintptr_t)d_ptr, hit->ld, algo, (void *)(uintptr_t)ws_ptr,
                                  (size_t)ep[1], stream);
    if (s != CUBLAS_STATUS_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return rt_op_errf(ec, eb, ez, "ERR_CUDA", "cuBLASLt FP8 matmul failed: status=%d", (int)s);
    }
    st->cublas_calls++;
    return true;
}

/* Full validation + dispatch for FP8 GEMM:
 *   D[M, N] = act(alpha * scale(op(A) @ op(B)) + beta * C + bias[N]) * d_scale_inv
 * plus optional amax_d[1] and per-row row_amax_d[M]. */
static inline CUresult rt_cuda_sm90a_dense_fp8_gemm(
    RtState *st, CUdeviceptr a_ptr, CUdeviceptr b_ptr, CUdeviceptr d_ptr,
    CUdeviceptr sc_a_ptr, CUdeviceptr sc_b_ptr, int64_t M, int64_t N, int64_t K, float alpha);

static inline bool rt_fp8_prepare_nt(RtState *st, RtFp8LtEngine *eng, CUstream stream, const RtFp8GemmDesc *desc,
                                     const RtFp8PlanOut *po, CUdeviceptr scr, CUdeviceptr *a_nt, CUdeviceptr *b_nt,
                                     char *ec, char *eb, size_t ez) {
    *a_nt = desc->a_ptr;
    *b_nt = desc->b_ptr;
    if (po->need_tr_a) {
        *a_nt = scr;
        if (!rt_fp8_launch_transpose(st, eng, stream, desc->a_ptr, *a_nt, desc->k, desc->m, ec, eb, ez)) return false;
    }
    if (po->need_tr_b) {
        *b_nt = scr + (CUdeviceptr)po->tr_a_bytes;
        if (!rt_fp8_launch_transpose(st, eng, stream, desc->b_ptr, *b_nt, desc->k, desc->n, ec, eb, ez)) return false;
    }
    return true;
}

static inline bool rt_fp8_alloc_prep_nt(RtState *st, RtFp8LtEngine *eng, CUstream stream, RtFp8StreamSlot *slot,
                                        const RtFp8GemmDesc *desc, const RtFp8PlanOut *po, int pid, uint64_t pp[4],
                                        bool capturing, uint64_t ext_cid, CUdeviceptr *scr_out, CUdeviceptr *a_nt,
                                        CUdeviceptr *b_nt, char *ec, char *eb, size_t ez) {
    if (!w8a_fp8_path_plan((const uint8_t *)po, sizeof(*po), pid, 0, (uint8_t *)pp, 32))
        return rt_fp8_set_err(ec, eb, ez, "OVERFLOW",
                              pid == 2 ? "FP8 fallback scratch size overflow" : "FP8 scratch byte size overflow");
    size_t scr_bytes = (size_t)pp[0];
    *scr_out = scr_bytes ? rt_fp8_ensure_scratch(st, eng, slot, scr_bytes, capturing, ext_cid, eb, ez) : 0;
    if (scr_bytes && !*scr_out) {
        if (ec) strcpy(ec, capturing ? "ERR_CAPTURE" : "ERR_CUDA");
        return false;
    }
    if (!w8a_fp8_path_plan((const uint8_t *)po, sizeof(*po), pid, (int64_t)*scr_out, (uint8_t *)pp, 32))
        return rt_fp8_set_err(ec, eb, ez, "OVERFLOW", "FP8 scratch pointer overflow");
    return rt_fp8_prepare_nt(st, eng, stream, desc, po, *scr_out, a_nt, b_nt, ec, eb, ez);
}
static inline bool rt_fp8_lt_gemm_ex_cap(RtState *st, RtFp8LtEngine *eng, const RtFp8GemmDesc *desc,
                                         bool force_capturing, char *ec, char *eb, size_t ez) {
    if (!st || !eng || !desc) return rt_fp8_set_err(ec, eb, ez, "BAD_ARGS", "rt_fp8_lt_gemm_ex: NULL argument");
    if (!eng->initialized) {
        if (force_capturing || rt_fp8_driver_is_capturing(st))
            return rt_fp8_set_err(ec, eb, ez, "ERR_CAPTURE", "rt_fp8_lt_gemm_ex: engine uninitialized during capture");
        if (!rt_fp8_lt_engine_init(st, eng, eb, ez)) {
            if (ec) strcpy(ec, "ERR_CUDA");
            return false;
        }
    }
    int64_t efl = (eng->has_hw_fp8 ? 1 : 0) | (eng->has_native_outer_vec ? 2 : 0) | (st->deterministic ? 4 : 0) |
                  (st->cu.sm90a_wgmma ? 8 : 0);
    RtFp8PlanReq rq;
    (void)w8a_fp8_pack_plan_req((const uint8_t *)desc, (int64_t)sizeof(*desc), efl, (uint8_t *)&rq,
                                (int64_t)sizeof(rq));
    RtFp8PlanOut po;
    memset(&po, 0, sizeof(po));
    if (fp8_as_plan_gemm((const uint8_t *)&rq, sizeof(rq), (uint8_t *)&po, sizeof(po)) != 0) {
        static const char *const msgs[16] = {
            "", "FP8 GEMM dimensions must be in [1, INT_MAX]", "FP8 GEMM inputs must be E4M3 or E5M2",
            "E5M2 x E5M2 is unsupported on FP8 tensor cores", "invalid FP8 GEMM output dtype",
            "invalid FP8 GEMM epilogue", "invalid FP8 GEMM scale_mode", "FP8 GEMM alpha and beta must be finite",
            "FP8 GEMM a_ptr/b_ptr/d_ptr must be non-NULL", "FP8 GEMM writable output must not alias another operand",
            "FP8 GEMM d_ptr misaligned for output dtype", "FP8 GEMM beta != 0 requires aligned non-NULL c_ptr",
            "FP8 GEMM bias requires aligned BF16/FP16/F32 bias_ptr",
            "ROWWISE scaling requires non-NULL scale_a_ptr[M] and scale_b_ptr[N]",
            "FP8 scale and amax pointers must be 4-byte aligned", "FP8 GEMM element count overflow"};
        int eid = (po.err_id >= 1 && po.err_id <= 15) ? (int)po.err_id : 8;
        const char *code = eid == 1 ? "BAD_SHAPE" : (eid <= 4 ? "BAD_DTYPE" : (eid == 15 ? "OVERFLOW" : "BAD_ARGS"));
        return rt_fp8_set_err(ec, eb, ez, code, msgs[eid]);
    }

    CUstream stream = st->cu.stream;
    uint64_t ext_cid = 0;
    bool capturing = rt_fp8_get_capture_state(st, eng, stream, &ext_cid) || force_capturing;
    RtFp8StreamSlot *slot = rt_fp8_get_stream_slot(st, eng, stream, capturing, eb, ez);
    if (!slot) {
        if (ec) strcpy(ec, capturing ? "ERR_CAPTURE" : "ERR_CUDA");
        return false;
    }
    rt_fp8_warm_graph_pool(st, eng, capturing);

    if (po.path_flags & 1) {
        RtFp8CacheEntry *hit = rt_fp8_cache_lookup_or_prepare(st, eng, &po.ck_direct);
        if (hit && hit->valid) {
            uint64_t pp[4] = {0};
            CUdeviceptr scr = 0, a_nt = 0, b_nt = 0;
            if (!rt_fp8_alloc_prep_nt(st, eng, stream, slot, desc, &po, 0, pp, capturing, ext_cid, &scr, &a_nt, &b_nt,
                                      ec, eb, ez))
                return false;
            if (po.path_flags & 8) {
                CUresult gr = rt_cuda_sm90a_dense_fp8_gemm(st, a_nt, b_nt, desc->d_ptr, desc->scale_a_ptr,
                                                           desc->scale_b_ptr, desc->m, desc->n, desc->k, desc->alpha);
                if (gr == CUDA_SUCCESS) {
                    st->cuda_launches++;
                    return true;
                }
                if (capturing && gr != (CUresult)-1) {
                    if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
                    return rt_op_errf(ec, eb, ez, "ERR_CUDA", "sm90a dense FP8 GEMM launch failed during capture (%d)",
                                      (int)gr);
                }
            }
            if (!rt_fp8_bind_and_run_lt(st, eng, stream, slot, capturing, ext_cid, hit, b_nt, a_nt, desc->c_ptr,
                                        desc->d_ptr, desc->bias_ptr, desc->scale_b_ptr, desc->scale_a_ptr,
                                        desc->scale_c_ptr, desc->scale_d_ptr, po.native_amax ? desc->amax_d_ptr : 0,
                                        desc->alpha, desc->beta, ec, eb, ez))
                return false;
            if (!(po.path_flags & 4)) {
                eng->calls_native_lt++;
                return true;
            }
            if (!rt_fp8_launch_post_flags(st, eng, stream, desc->d_ptr, desc, (uint32_t)po.flags_direct_post,
                                          po.direct_do_amax != 0, ec, eb, ez))
                return false;
            eng->calls_native_lt_post++;
            return true;
        }
    }

    if (po.ovf_flags & 1) return rt_fp8_set_err(ec, eb, ez, "OVERFLOW", "FP8 scratch byte size overflow");

    for (int pid = 1; pid <= 2; ++pid) {
        if (pid == 1 && !(po.path_flags & 2)) continue;
        RtFp8CacheEntry *hit = rt_fp8_cache_lookup_or_prepare(st, eng, pid == 1 ? &po.ck_hw_f32 : &po.ck_f32);
        if (!hit || !hit->valid) {
            if (pid == 1) continue;
            return rt_fp8_set_err(ec, eb, ez, "ERR_CUDA", "cuBLASLt F32 fallback heuristic unavailable");
        }
        uint64_t pp[4] = {0};
        CUdeviceptr scr = 0, a_nt = 0, b_nt = 0;
        if (!rt_fp8_alloc_prep_nt(st, eng, stream, slot, desc, &po, pid, pp, capturing, ext_cid, &scr, &a_nt, &b_nt, ec,
                                  eb, ez))
            return false;
        CUdeviceptr la_in = b_nt, lb_in = a_nt, acc_ptr = (CUdeviceptr)pp[3];
        if (pid == 2) {
            lb_in = (CUdeviceptr)pp[1];
            la_in = (CUdeviceptr)pp[2];
            if (!rt_fp8_launch_dequant_f32(st, eng, stream, a_nt, lb_in, po.mk, desc->a_dtype == RT_FP8_DT_E5M2, ec, eb,
                                           ez) ||
                !rt_fp8_launch_dequant_f32(st, eng, stream, b_nt, la_in, po.nk, desc->b_dtype == RT_FP8_DT_E5M2, ec, eb,
                                           ez))
                return false;
        }
        if (!rt_fp8_bind_and_run_lt(st, eng, stream, slot, capturing, ext_cid, hit, la_in, lb_in, acc_ptr, acc_ptr, 0,
                                    0, 0, 0, 0, 0, 1.0f, 0.0f, ec, eb, ez) ||
            !rt_fp8_launch_post_flags(st, eng, stream, acc_ptr, desc, (uint32_t)po.flags_f32_post,
                                      desc->amax_d_ptr != 0, ec, eb, ez))
            return false;
        if (pid == 1)
            eng->calls_native_lt_post++;
        else
            eng->calls_f32_fallback++;
        return true;
    }
    return false;
}

static inline bool rt_fp8_lt_gemm_ex(RtState *st, RtFp8LtEngine *eng, const RtFp8GemmDesc *desc,
                                     char *ec, char *eb, size_t ez) {
    return rt_fp8_lt_gemm_ex_cap(st, eng, desc, false, ec, eb, ez);
}

/* Live cuBLASLt FP8 ABI self-test: verifies real libcublasLt accepts every FP8
 * descriptor, attribute ID, layout dtype (E4M3, E5M2, BF16, FP16, F32), epilogue,
 * fast_accum, scale/amax pointer attribute, and 32 MiB workspace preference.
 * Runs cleanly on ANY CUDA GPU (Ampere, Ada, Hopper, Blackwell). */
static inline bool rt_fp8_lt_probe_desc_abi(RtState *st, RtFp8LtEngine *eng, char *errbuf, size_t errsz) {
    if (!eng || !eng->initialized) {
        if (!rt_fp8_lt_engine_init(st, eng, errbuf, errsz)) return false;
    }
    struct RtCublasLt *lt = st->cublaslt;
    const uint32_t epis[4] = {(uint32_t)RT_LT_NONE, (uint32_t)RT_LT_BIAS, (uint32_t)RT_LT_RELU_BIAS,
                              (uint32_t)RT_LT_GELU_BIAS};
    const cudaDataType_t a_dts[3] = {RT_FP8_CUDA_R_8F_E4M3, RT_FP8_CUDA_R_8F_E4M3, RT_FP8_CUDA_R_8F_E5M2};
    const cudaDataType_t b_dts[3] = {RT_FP8_CUDA_R_8F_E4M3, RT_FP8_CUDA_R_8F_E5M2, RT_FP8_CUDA_R_8F_E4M3};
    const cudaDataType_t d_dts[5] = {CUDA_R_16BF, CUDA_R_16F, CUDA_R_32F, RT_FP8_CUDA_R_8F_E4M3, RT_FP8_CUDA_R_8F_E5M2};
    for (int p = 0; p < 3; ++p) {
        for (int di = 0; di < 5; ++di) {
            RtLtOp op = NULL;
            RtLtLayout la = NULL, lb = NULL, ld = NULL;
            RtFp8CacheKey pk = {.m = 64, .n = 64, .k = 64, .a_cu_dt = (int)a_dts[p], .b_cu_dt = (int)b_dts[p],
                                .c_cu_dt = (int)d_dts[di], .d_cu_dt = (int)d_dts[di], .bias_cu_dt = (int)CUDA_R_16BF,
                                .lt_epilogue = epis[di & 3], .fast_accum = 1, .has_a_sc = 1, .has_b_sc = 1,
                                .has_d_sc = 1, .has_amax_d = 1, .has_bias = 1};
            bool ok = rt_fp8_apply_desc_plan(lt, &pk, &op, &la, &lb, NULL, &ld, false);
            if (ld) lt->layout_destroy(ld);
            if (lb) lt->layout_destroy(lb);
            if (la) lt->layout_destroy(la);
            if (op) lt->op_destroy(op);
            if (!ok) {
                if (errbuf && errsz) snprintf(errbuf, errsz, "cuBLASLt FP8 ABI probe failed at pair=%d out=%d", p, di);
                return false;
            }
        }
    }
    return true;
}

#endif /* ALIEN_ML_RT_CUBLASLT_FP8_H */
