#ifndef ALIEN_ML_RT_CUBLASLT_H
#define ALIEN_ML_RT_CUBLASLT_H

/* NVIDIA cuBLASLt 12/13 C ABI thin C11 shell.
 * Pure-CPU epilogue tables/parsing, strict env/handle+offset/view parsing, full exec validation
 * & byte-range aliasing guards, descriptor geometry, CGRAPH scratch layout, fused SiLU planning,
 * autotune eligibility/budget/median math, O(1) clz M-bucketing, O(1) hash+LRU cache lookup,
 * O(N) open-addressing heuristic dedup, sibling/family selection, and O(1) size-bucketed dead-graph
 * transpose-scratch leases live in freestanding Typed Alien-S (ext/ml/kernels/rt_cublaslt_leaves.aln). */
#include <stddef.h>

typedef struct cublasLtContext *RtLtHandle;
typedef struct RtLtOpOpaque *RtLtOp;
typedef struct RtLtLayoutOpaque *RtLtLayout;
typedef struct RtLtTransformOpaque *RtLtTransform;
typedef struct RtLtPreferenceOpaque *RtLtPreference;
typedef struct { uint64_t data[8]; } RtLtAlgo;
typedef struct {
    RtLtAlgo algo;
    size_t workspace_size;
    cublasStatus_t state;
    float waves_count;
    int reserved[4];
} RtLtHeuristic;

typedef enum {
    RT_LT_DESC_TRANSA = 3,
    RT_LT_DESC_TRANSB = 4,
    RT_LT_DESC_EPILOGUE = 7,
    RT_LT_DESC_BIAS_POINTER = 8,
    RT_LT_DESC_AUX_POINTER = 11,
    RT_LT_DESC_AUX_LD = 12
} RtLtOpAttr;

typedef enum {
    RT_LT_PREF_MAX_WORKSPACE_BYTES = 1,
    RT_LT_PREF_REDUCTION_SCHEME_MASK = 3
} RtLtPreferenceAttr;

typedef enum { RT_LT_TRANSFORM_TRANSA = 2 } RtLtTransformAttr;

typedef enum {
    RT_LT_NONE = 1,
    RT_LT_BIAS = 4,
    RT_LT_RELU_BIAS = 2 | 4,
    RT_LT_RELU_AUX_BIAS = 2 | 4 | 128,
    RT_LT_GELU_BIAS = 32 | 4,
    RT_LT_GELU_AUX_BIAS = 32 | 4 | 128,
    RT_LT_DRELU_BGRAD = 8 | 16 | 128,
    RT_LT_DGELU_BGRAD = 64 | 16 | 128,
    /* This is Lt BGRADA. The row-major B is passed as Lt's first operand. */
    RT_LT_BGRADB = 256,
    /* CR8-W3 pseudo-epilogue: Lt BIAS, then an in-place SiLU on the output (Lt has no SiLU epilogue). */
    RT_LT_SILU_BIAS = 4 | 0x10000,
    /* CR10-W1: bias-free activations (Lt RELU / GELU, and Lt NONE + in-place SiLU) for POP_LT_GEMM. */
    RT_LT_RELU = 2,
    RT_LT_GELU = 32,
    RT_LT_SILU = 1 | 0x10000
} RtLtEpilogue;

/* CR11-W1: symbolic-M/N/K fixed-configuration GEMM kernels (zero-stall dynamic-shape route). */
#include "rt_cuda_gemm_sym.h"

/* rt_cuda_plan_ops.h: lazy plan_recsys module load (outside capture). */
static bool rt_cuda_ensure_plan_recsys_mod(RtState *st, char *errcode, char *errbuf, size_t errsz);
/* rt_cuda_tbe_fast.h (plan_recsys module): the SiLU half of RT_LT_SILU_BIAS. */
static bool rt_cr8_silu_inplace(RtState *st, CUdeviceptr x, int64_t n, RtDtype dt, char *errcode, char *errbuf,
                                size_t errsz);

typedef struct {
    int m, n, k, ta, tb, lda, ldb, ldc;
    RtDtype dtype;
    RtLtEpilogue ep;
    int tf32; /* f32 only: "<epilogue>_tf32" selects CUBLAS_COMPUTE_32F_FAST_TF32 */
    int acc;  /* L3: 1 when beta=1.0 (LT_GEMM_ACC with C_in), 0 when beta=0.0 */
} RtLtKey;

typedef struct {
    uint64_t used;
    RtLtKey key;
    RtLtOp op;
    RtLtLayout first, second, out, transpose_input;
    RtLtAlgo algo, no_workspace_algo, det_algo;
    size_t workspace_size, det_workspace_size;
    bool has_no_workspace_algo, has_det_algo, prefer_classic, tune_done;
    unsigned int hot_calls, tune_tries;
} RtLtEntry;

/* Pinned O(1) size-bucketed dead-graph transpose-scratch state matching rt_cublaslt_leaves.aln (4272 B). */
typedef struct {
    uint64_t tbkt_mask;
    int32_t reclaimable_graph_scratch;
    uint32_t _tbkt_pad;
    uint64_t tbkt_gid_max[RT_MAX_CGRAPHS];
    int16_t tbkt_head[64];
    int16_t tbkt_next[RT_MAX_CGRAPHS];
    int16_t tbkt_prev[RT_MAX_CGRAPHS];
    int16_t reclaimable_sc_cnt[RT_MAX_CGRAPHS];
    int8_t tbkt_of_gid[RT_MAX_CGRAPHS];
    uint8_t tbkt_queued[RT_MAX_CGRAPHS];
} RtLtTbktState;

/* Pinned flat C-ABI descriptors matching xa-lt-layout-src in rt_cublaslt_leaves.aln. */
typedef struct {
    int64_t dev_ptr, numel, nbytes, dtype, flags, slot_id;
} RtLtSlotDesc;
typedef struct {
    int64_t handle, off, has_off;
} RtLtHandleOff;
typedef struct {
    int64_t err_code, dev_ptr, numel, nbytes;
} RtLtViewOut;
typedef struct {
    int64_t st_tf32, bias_given, aux_given;
    RtLtKey key;
} RtLtExecReq;
typedef struct {
    int64_t err_code, aux_ld;
    RtLtKey key;
} RtLtExecOut;
typedef struct {
    int64_t cu_dt, transpose_first, trans_first, trans_second, native_ep;
    int64_t first_rows, first_cols, first_ld, second_rows, second_cols, second_ld;
    int64_t out_rows, out_cols, out_ld, tr_rows, compute;
} RtLtDescGeom;
typedef struct {
    int64_t a_bytes, b_bytes, bias_bytes, c_bytes, total, a_elems, b_elems, c_elems;
} RtLtCgScratch;
typedef struct {
    int64_t eligible, tile, gx, gy, bx, fn_idx;
} RtLtSiluPlan;
typedef struct {
    int64_t flags, first, count, scratch_cap, env_budget_ns, rsv;
    RtLtKey key;
} RtLtSelReq;
typedef struct {
    int64_t eligible, use_ws_tail, out_bytes, available, try_classic, try_sweep, budget_ns, confirm_ns;
} RtLtSelPlan;
typedef struct {
    int64_t eligible, batch_reps, n_samples, skip_classic;
} RtLtPlainCfg;
typedef struct {
    int64_t stride, used_off, key_off, count, cap, ht_mask, slot_idx, is_hit;
    RtLtKey key;
} RtLtCacheMeta;
typedef struct {
    int64_t stride, used_off, key_off, op_off, tr_off, cap, best_idx, rsv;
    RtLtKey key;
} RtLtSibMeta;
typedef struct {
    uint64_t meta[4];
    uint16_t ht[256];
    uint32_t keep[64];
} RtLtMergeWork;

typedef struct {
    int64_t n_spare_ws, n_free_ws, n_sc, in_use_skip;
    uint64_t free_ws[18], sc_ptrs[18];
} RtLtReapOut;
typedef struct {
    uint32_t inited, nt, ns, splitk, swz, red_mask, ti, g, si, sw;
    uint32_t out_tile, out_stage, out_sk, out_sw, out_r2, pad;
} RtLtSweepState;
typedef struct {
    uint32_t off, slen;
} RtLtTokSpan;
typedef struct {
    int64_t vid, v0, v1, v2, v3, v4, is_prep, is_acc;
} RtLtVerbOut;
typedef struct {
    uint32_t attr, sz;
    uint64_t val;
} RtLtDescAttr;
typedef struct {
    uint64_t cu_dt, rows, cols;
    int64_t ld;
} RtLtDescLay;

#define O(T, f, v) (offsetof(T, f) == (v))
#define K(f, v) O(RtLtKey, f, v)
#define E(f, v) O(RtLtEntry, f, v)
#define G(f, v) O(RtLtDescGeom, f, v)
#define R(f, v) O(RtLtReapOut, f, v)
#define S(f, v) O(RtLtSweepState, f, v)
#define V(f, v) O(RtLtVerbOut, f, v)
#define T(f, v) O(RtLtTbktState, f, v)
_Static_assert(sizeof(RtLtKey)==48 && K(m,0) && K(n,4) && K(k,8) && K(ta,12) && K(tb,16) && K(lda,20) && K(ldb,24) && K(ldc,28) && K(dtype,32) && K(ep,36) && K(tf32,40) && K(acc,44), "RtLtKey ABI");
_Static_assert(RT_SYM_MODE_OFF==0 && RT_SYM_MODE_ON==1 && RT_SYM_MODE_AUTO==2 && DT_F32==0 && DT_F16==7 && DT_BF16==8 && CUBLAS_OP_N==0 && CUBLAS_OP_T==1 && RT_LT_DESC_TRANSA==3 && RT_LT_DESC_TRANSB==4 && RT_LT_DESC_EPILOGUE==7 && RT_LT_DESC_BIAS_POINTER==8 && RT_LT_DESC_AUX_POINTER==11 && RT_LT_DESC_AUX_LD==12 && RT_LT_NONE==1 && RT_LT_RELU==2 && RT_LT_BIAS==4 && RT_LT_RELU_BIAS==6 && RT_LT_GELU==32 && RT_LT_GELU_BIAS==36 && RT_LT_RELU_AUX_BIAS==134 && RT_LT_DRELU_BGRAD==152 && RT_LT_GELU_AUX_BIAS==164 && RT_LT_DGELU_BGRAD==208 && RT_LT_BGRADB==256 && RT_LT_SILU==65537 && RT_LT_SILU_BIAS==65540, "RtLt enums ABI");
_Static_assert(sizeof(RtLtAlgo)==64 && sizeof(RtLtHeuristic)==96 && O(RtLtHeuristic,algo,0) && O(RtLtHeuristic,workspace_size,64) && O(RtLtHeuristic,state,72) && CUBLAS_STATUS_SUCCESS==0, "RtLtHeuristic ABI");
_Static_assert(sizeof(RtLtEntry)==320 && E(used,0) && E(key,8) && E(op,56) && E(algo,96) && E(no_workspace_algo,160) && E(det_algo,224) && E(workspace_size,288) && E(det_workspace_size,296) && E(has_no_workspace_algo,304) && E(has_det_algo,305) && E(prefer_classic,306) && E(tune_done,307) && E(hot_calls,308), "RtLtEntry ABI");
_Static_assert(sizeof(RtLtSlotDesc)==48 && O(RtLtSlotDesc,slot_id,40) && sizeof(RtLtHandleOff)==24 && sizeof(RtLtViewOut)==32 && sizeof(RtLtExecReq)==72 && O(RtLtExecReq,key,24) && sizeof(RtLtExecOut)==64 && O(RtLtExecOut,key,16) && sizeof(RtLtCgScratch)==64 && sizeof(RtLtSiluPlan)==48 && sizeof(RtLtSelReq)==96 && O(RtLtSelReq,key,48) && sizeof(RtLtSelPlan)==64 && sizeof(RtLtPlainCfg)==32 && sizeof(RtLtCacheMeta)==112 && O(RtLtCacheMeta,key,64) && sizeof(RtLtSibMeta)==112 && O(RtLtSibMeta,key,64) && sizeof(RtLtMergeWork)==800, "RtLt W3B flat ABI");
_Static_assert(sizeof(RtLtDescGeom)==128 && G(cu_dt,0) && G(transpose_first,8) && G(trans_first,16) && G(trans_second,24) && G(native_ep,32) && G(first_rows,40) && G(first_cols,48) && G(first_ld,56) && G(second_rows,64) && G(second_cols,72) && G(second_ld,80) && G(out_rows,88) && G(out_cols,96) && G(out_ld,104) && G(tr_rows,112) && G(compute,120), "RtLtDescGeom ABI");
_Static_assert(sizeof(RtLtReapOut)==320 && R(n_spare_ws,0) && R(n_free_ws,8) && R(n_sc,16) && R(in_use_skip,24) && R(free_ws,32) && R(sc_ptrs,176) && sizeof(RtLtSweepState)==64 && S(inited,0) && S(nt,4) && S(ns,8) && S(splitk,12) && S(swz,16) && S(red_mask,20) && S(ti,24) && S(g,28) && S(si,32) && S(sw,36) && S(out_tile,40) && S(out_stage,44) && S(out_sk,48) && S(out_sw,52) && S(out_r2,56) && sizeof(RtLtTokSpan)==8 && O(RtLtTokSpan,off,0) && O(RtLtTokSpan,slen,4) && sizeof(RtLtVerbOut)==64 && V(vid,0) && V(v0,8) && V(v1,16) && V(v2,24) && V(v3,32) && V(v4,40) && V(is_prep,48) && V(is_acc,56) && sizeof(RtLtDescAttr)==16 && O(RtLtDescAttr,attr,0) && O(RtLtDescAttr,sz,4) && O(RtLtDescAttr,val,8) && sizeof(RtLtDescLay)==32 && O(RtLtDescLay,cu_dt,0) && O(RtLtDescLay,rows,8) && O(RtLtDescLay,cols,16) && O(RtLtDescLay,ld,24), "RtLt W8A structs ABI");
_Static_assert(sizeof(RtLtTbktState)==4272 && T(tbkt_mask,0) && T(tbkt_gid_max,16) && T(tbkt_head,2080) && T(tbkt_next,2208) && T(tbkt_prev,2724) && T(reclaimable_sc_cnt,3240) && T(tbkt_of_gid,3756) && T(tbkt_queued,4014) && sizeof(((RtCudaGraph *)0)->in_use)==1 && RT_MAX_CGRAPHS==258, "RtLtTbktState ABI");
#undef T
#undef V
#undef S
#undef R
#undef G
#undef E
#undef K
#undef O

#ifndef ALIEN_ML_HAVE_W8A_CUBLAS_LEAVES
#error "ext/ml/rt_cublaslt.h requires Wave 8A freestanding Alien-S leaves (-DALIEN_ML_HAVE_W8A_CUBLAS_LEAVES and rt_w8a_cublas_leaves_{a,b,c}.o)"
#endif
#ifndef ALIEN_ML_HAVE_W3B_LEAVES
#error "rt_cublaslt.h requires -DALIEN_ML_HAVE_W3B_LEAVES and ext/ml/kernels/rt_cublaslt_leaves.o"
#endif

#define RT_LT_CACHE_SIZE 256
#define RT_LT_PLAIN_CACHE_SIZE 512
#define RT_LT_GRAPH_RESERVES 4
#define RT_LT_WORKSPACE_BYTES (32 * 1024 * 1024)
#define RT_LT_TUNE_MIN_FMA (UINT64_C(128) * 1024 * 1024)
/* Raise tuning ceilings to 4T FMA so Blackwell-scale GEMMs like [8192,28672,8192] (1.92T) are tuned. */
#define RT_LT_TUNE_MAX_FMA (UINT64_C(4096) * 1024 * 1024 * 1024)
#define RT_LT_PLAIN_TUNE_MAX_FMA (UINT64_C(4096) * 1024 * 1024 * 1024)
#define RT_LT_PREPARE_CANDIDATES 32
#define RT_LT_PLAIN_CANDIDATES 64
#define RT_LT_PREPARE_CANDIDATES_16 RT_LT_PLAIN_CANDIDATES
#define RT_LT_PLAIN_HOT_WINDOW 32
#define RT_LT_HOT_WINDOW RT_LT_PLAIN_HOT_WINDOW
#define RT_LT_TUNE_WARMUPS 2
#define RT_LT_TUNE_SAMPLES 5
/* M3 / L4 / L5: wall-clock tuning deadline, early candidate prune ratio, win margin, and scratch cap. */
#define RT_LT_SELECT_BUDGET_NS UINT64_C(200000000)
#define RT_LT_SELECT_PRUNE_RATIO 1.20f
#define RT_LT_SELECT_WIN_RATIO 0.97f
/* Scoped deeper budget and tighter win margin strictly for LT_GEMM_ACC strict-IEEE FP32 algo-ID sweep. */
#define RT_LT_ACC_F32_SWEEP_BUDGET_NS UINT64_C(1200000000)
#define RT_LT_ACC_F32_WIN_RATIO 0.995f
#define RT_LT_TUNE_SCRATCH_MAX_BYTES (128u * 1024u * 1024u)
#define RT_LT_TUNE_MIN_HITS_DEFAULT 2u
/* A plain search gets RT_LT_PLAIN_BUDGET_SCALE times the cost of timing heuristic #0, clamped
 * to [BUDGET, MAX_BUDGET], for empirical timing-based selection across up to 64 candidates and classic cuBLAS. */
#define RT_LT_PLAIN_BUDGET_NS UINT64_C(80000000)
#define RT_LT_PLAIN_MAX_BUDGET_NS UINT64_C(800000000)
#define RT_LT_PLAIN_BUDGET_SCALE 32
/* Earlier eager work may still be queued; wait this long for it before timing anything. */
#define RT_LT_PLAIN_DRAIN_NS UINT64_C(200000000)
#define RT_LT_PLAIN_TUNE_TRIES 3
enum { RT_LT_EVENT_NOT_READY = 600 };
/* CR11-W8: cublasLtReductionScheme_t bits, cublasLtMatmulAlgoConfigAttributes_t ids. */
enum { RT_LT_RED_INPLACE = 1, RT_LT_RED_COMPUTE_TYPE = 2, RT_LT_RED_OUTPUT_TYPE = 4, RT_LT_RED_ALL = 7 };
enum { RT_LT_ALGO_SPLITK_NUM = 2, RT_LT_ALGO_REDUCTION_SCHEME = 3 };

typedef struct RtLtScratch {
    CUdeviceptr ptr;
    size_t bytes;
    struct RtLtScratch *previous;
} RtLtScratch;

/* cuBLASLt must not share one workspace (nor the BGRADB transpose scratch) between streams that
 * can run concurrently: after STREAM_SET two streams' split-K partials would race. Each stream the
 * dispatcher runs on owns its buffers, allocated outside capture and kept until shutdown. */
typedef struct {
    CUstream stream;
    CUdeviceptr workspace;
    RtLtScratch *scratch;
    CUevent plain_start, plain_stop;
} RtLtStreamBufs;

/* CR15-W3: per-family cold dynamic-M representatives. A family is every RtLtKey field except m and lda; bucket b
 * holds heuristic #0 of M = 2^b (M = 1 .. 65536), so an unseen eager M reuses a resident, already launched
 * algorithm instead of a synchronous cuBLASLt heuristic query (and its lazy kernel load) on the dispatch path. */
#define RT_LT_FAM_BUCKETS 17
#define RT_LT_FAM_CACHE 32
/* Representative kernels are first-launched on the current operands only up to this many FMAs. */
#define RT_LT_FAM_WARM_MAX_FMA (UINT64_C(8) * 1024 * 1024 * 1024)

typedef struct {
    RtLtKey key;
    uint64_t used; /* LRU clock; 0 = free slot */
    uint32_t have, tried, warmed; /* bucket bits with an algorithm / already queried / already warmed */
    RtLtAlgo algo[RT_LT_FAM_BUCKETS];
} RtLtFamily;

#define RT_LT_MAX_GRAPH_STREAMS 18

typedef struct {
    CUstream stream;
    CUdeviceptr ws;
    RtLtScratch *scratch;
    uint64_t sc_bytes;
} RtLtGraphWsSlot;

/* Pinned O(1) graph workspace & transpose-scratch lease state matching w8a_lt_* (188,776 B). */
typedef struct {
    RtLtGraphWsSlot graph_ws[RT_MAX_CGRAPHS][RT_LT_MAX_GRAPH_STREAMS];
    CUdeviceptr spare_graph_ws[RT_MAX_CGRAPHS * RT_LT_MAX_GRAPH_STREAMS];
    uint64_t spare_sc_bytes[RT_LT_MAX_GRAPH_STREAMS];
    uint64_t graph_ws_recycled;
    uint64_t max_transpose_bytes;
    int32_t n_graph_ws[RT_MAX_CGRAPHS];
    int32_t reclaimable_gids[RT_MAX_CGRAPHS];
    int32_t total_graph_slots;
    int32_t live_graph_ws_total;
    int32_t reclaimable_graph_ws;
    int32_t n_reclaimable_gids;
    int16_t reclaimable_ws_cnt[RT_MAX_CGRAPHS];
    uint8_t reclaimable_queued[RT_MAX_CGRAPHS];
    uint8_t _pad[2];
} RtLtLeaseCore;

#define RT_O(T, f, v) (offsetof(T, f) == (v))
_Static_assert(sizeof(RtLtStreamBufs) == 40 && RT_O(RtLtStreamBufs, stream, 0) && RT_O(RtLtStreamBufs, workspace, 8) &&
                   RT_O(RtLtStreamBufs, scratch, 16) && RT_O(RtLtStreamBufs, plain_start, 24) &&
                   RT_O(RtLtStreamBufs, plain_stop, 32) && sizeof(RtLtGraphWsSlot) == 32 &&
                   RT_O(RtLtGraphWsSlot, stream, 0) && RT_O(RtLtGraphWsSlot, ws, 8) &&
                   RT_O(RtLtGraphWsSlot, scratch, 16) && RT_O(RtLtGraphWsSlot, sc_bytes, 24) &&
                   sizeof(RtLtFamily) == 1160 && RT_O(RtLtFamily, have, 56) && RT_O(RtLtFamily, tried, 60) &&
                   RT_O(RtLtFamily, warmed, 64) && RT_O(RtLtFamily, algo, 72) && RT_LT_MAX_GRAPH_STREAMS == 18 &&
                   RT_LT_FAM_BUCKETS == 17 && RT_LT_CACHE_SIZE == 256 && RT_LT_GRAPH_RESERVES == 4 &&
                   RT_LT_HOT_WINDOW == 32 && RT_LT_PLAIN_HOT_WINDOW == 32 && RT_LT_PLAIN_CANDIDATES == 64 &&
                   RT_LT_PREPARE_CANDIDATES_16 == 64 && RT_LT_TUNE_MIN_FMA == UINT64_C(134217728) &&
                   RT_LT_TUNE_MAX_FMA == UINT64_C(4398046511104) && RT_LT_EVENT_NOT_READY == 600,
               "RtLtStreamBufs/GraphWsSlot/Family/Tuning ABI");
_Static_assert(sizeof(RtLtLeaseCore) == 188776 && RT_O(RtLtLeaseCore, graph_ws, 0) &&
                   RT_O(RtLtLeaseCore, spare_graph_ws, 148608) && RT_O(RtLtLeaseCore, spare_sc_bytes, 185760) &&
                   RT_O(RtLtLeaseCore, graph_ws_recycled, 185904) && RT_O(RtLtLeaseCore, max_transpose_bytes, 185912) &&
                   RT_O(RtLtLeaseCore, n_graph_ws, 185920) && RT_O(RtLtLeaseCore, reclaimable_gids, 186952) &&
                   RT_O(RtLtLeaseCore, total_graph_slots, 187984) && RT_O(RtLtLeaseCore, live_graph_ws_total, 187988) &&
                   RT_O(RtLtLeaseCore, reclaimable_graph_ws, 187992) && RT_O(RtLtLeaseCore, n_reclaimable_gids, 187996) &&
                   RT_O(RtLtLeaseCore, reclaimable_ws_cnt, 188000) && RT_O(RtLtLeaseCore, reclaimable_queued, 188516),
               "RtLtLeaseCore ABI");
#undef RT_O

struct RtCublasLt {
    void *lib;
    RtLtHandle handle;
    /* pref (and no_workspace_pref) allow only COMPUTE_TYPE split-K; CR11-W8 pref16 allows every reduction
     * scheme for bf16 / f16 heuristics (NULL when the library refuses it). */
    RtLtPreference pref, no_workspace_pref, pref16;
    RtLtTransform transpose;
    RtLtStreamBufs bufs[RT_CUBLAS_MAX_WORKSPACES];
    int n_bufs;
    /* Buffers of freed streams that a live CUDA Graph may still replay against: detached from
     * bufs (so a recycled CUstream address gets fresh buffers) and freed once no graph is live. */
    RtLtStreamBufs *retired;
    int n_retired, cap_retired;
    /* Public graph replay may select any stream and run asynchronously, and a single
     * graph may capture concurrent branches on distinct streams. Keying private
     * workspace and transpose-scratch leases by (graph_id, capture_stream) keeps every
     * graph and every concurrent branch stream disjoint from other graphs, sibling
     * branches, and eager GEMMs. PLAN_RUN replays are synchronous and share one workspace. */
    RtLtLeaseCore lease;
    /* O(1) size-bucketed dead-graph transpose-scratch index (bucket b = floor(log2(max_sc))). */
    RtLtTbktState tbkt;
    CUdeviceptr plan_ws;
    int n_spare_graph_ws;
    bool reap_pending;
    RtLtStreamBufs spare_transpose[RT_LT_MAX_GRAPH_STREAMS], plan_transpose;
    CUevent tune_start, tune_stop;
    CUresult (*event_query)(CUevent);
    CUmodule silu_gemm_mod;
    CUfunction fn_silu[12];
    int silu_gemm_state; /* 0 = untested, 1 = loaded, -1 = unavailable/disabled */
    bool plain_enabled;
    uint64_t clock, plain_clock;
    uint16_t entries_ht[512], plain_ht[1024];
    RtLtEntry entries[RT_LT_CACHE_SIZE], plain_entries[RT_LT_PLAIN_CACHE_SIZE];
    int n_plain_entries;
    RtLtFamily fam[RT_LT_FAM_CACHE];
    uint64_t fam_clock;
    cublasStatus_t (*create)(RtLtHandle *);
    cublasStatus_t (*destroy)(RtLtHandle);
    cublasStatus_t (*op_create)(RtLtOp *, cublasComputeType_t, cudaDataType_t);
    cublasStatus_t (*op_destroy)(RtLtOp);
    cublasStatus_t (*op_set)(RtLtOp, RtLtOpAttr, const void *, size_t);
    cublasStatus_t (*layout_create)(RtLtLayout *, cudaDataType_t, uint64_t, uint64_t, int64_t);
    cublasStatus_t (*layout_destroy)(RtLtLayout);
    cublasStatus_t (*pref_create)(RtLtPreference *);
    cublasStatus_t (*pref_destroy)(RtLtPreference);
    cublasStatus_t (*pref_set)(RtLtPreference, RtLtPreferenceAttr, const void *, size_t);
    cublasStatus_t (*transform_create)(RtLtTransform *, cudaDataType_t);
    cublasStatus_t (*transform_destroy)(RtLtTransform);
    cublasStatus_t (*transform_set)(RtLtTransform, RtLtTransformAttr, const void *, size_t);
    cublasStatus_t (*transform)(RtLtHandle, RtLtTransform, const void *, const void *, RtLtLayout,
                                const void *, const void *, RtLtLayout, void *, RtLtLayout, CUstream);
    cublasStatus_t (*heuristic)(RtLtHandle, RtLtOp, RtLtLayout, RtLtLayout,
                               RtLtLayout, RtLtLayout, RtLtPreference, int, RtLtHeuristic *, int *);
    cublasStatus_t (*matmul)(RtLtHandle, RtLtOp, const void *, const void *, RtLtLayout,
                            const void *, RtLtLayout, const void *, const void *, RtLtLayout,
                            void *, RtLtLayout, const RtLtAlgo *, void *, size_t, CUstream);
    /* CR11-W1: optional cublasLtMatmulAlgoCheck (ALIEN_ML_LT_NO_STALL_CACHE bucket reuse) and the
     * symbolic GEMM module with the zero-stall telemetry. */
    cublasStatus_t (*algo_check)(RtLtHandle, RtLtOp, RtLtLayout, RtLtLayout, RtLtLayout, RtLtLayout,
                                 const RtLtAlgo *, RtLtHeuristic *);
    /* CR11-W8: optional algorithm config accessors (ALIEN_ML_GEMM_FP32_REDUCTION rewrites split-K schemes). */
    cublasStatus_t (*algo_cfg_get)(const RtLtAlgo *, int, void *, size_t, size_t *);
    cublasStatus_t (*algo_cfg_set)(RtLtAlgo *, int, const void *, size_t);
    RtSymGemm sym;
};

extern int64_t w8a_lt_reap_gid(uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_on_cgraph_free(uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_drain_next_tbkt_gid(uint8_t *, int64_t, int64_t, int64_t);
extern int64_t w8a_lt_recycle_ws(uint8_t *, int64_t, const uint8_t *, int64_t, int64_t);
extern int64_t w8a_lt_extract_gid_sc(uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_claim_graph_ws(uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_claim_graph_sc(uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_prepare_sc_plan(uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_stream_buf_op(uint8_t *, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_warm_ws_plan(int64_t, int64_t, int64_t, int64_t);
extern int64_t w8a_lt_cgraph_collect_pending(const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_heur_scan(const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_heur_query_plan(const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_entry_commit_algo(uint8_t *, int64_t, const uint8_t *, int64_t, const uint8_t *, int64_t, int64_t);
extern int64_t w8a_lt_entry_install_checked(uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, const uint8_t *, int64_t, int64_t);
extern int64_t w8a_lt_hot_tune_step(uint8_t *, int64_t, int64_t, int64_t, int64_t);
extern int64_t w8a_lt_sweep_init_step(const uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_wait_event_step(int64_t, int64_t, int64_t, int64_t, int64_t);
extern int64_t w8a_lt_init_policy(const uint8_t *, int64_t, const uint8_t *, int64_t, const uint8_t *, int64_t, int64_t);
extern int64_t w8a_lt_cand_filter(const uint8_t *, int64_t, int64_t, int64_t, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_desc_attr_plan(const uint8_t *, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_fam_bucket_order(int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_fam_warm_filter(uint8_t *, int64_t, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_fam_warm_fail(uint8_t *, int64_t, int64_t, int64_t);
extern int64_t w8a_lt_sym_route_policy(int64_t, int64_t, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_exec_launch_plan(const uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_lt_verb_parse(const uint8_t *, int64_t, int64_t, const uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_ep_info(int64_t);
extern int64_t lt_as_parse_epilogue(const uint8_t *, int64_t);
extern int64_t lt_as_parse_tune_min_hits(const uint8_t *, int64_t);
extern int64_t lt_as_parse_budget_ns(const uint8_t *, int64_t);
extern int64_t lt_as_parse_scratch_cap(const uint8_t *, int64_t);
extern int64_t lt_as_cold_buckets_off(const uint8_t *, int64_t);
extern int64_t lt_as_sm_ge_100(const uint8_t *, int64_t);
extern int64_t lt_as_confirm_reserve_ns(int64_t);
extern int64_t lt_as_parse_handle_off(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_resolve_view_off(const uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_dev_overlap(int64_t, int64_t, int64_t, int64_t);
extern int64_t lt_as_exec_validate(const uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_desc_geom(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_cgraph_scratch_layout(const uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_silu_plan(const uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_select_plan(const uint8_t *, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_plain_tune_cfg(int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_plain_budget_ns(int64_t);
extern int64_t lt_as_fp32_reduce_splits(int64_t, int64_t, int64_t);
extern int64_t lt_as_median_u32(uint8_t *, int64_t, int64_t);
extern int64_t lt_as_m_bucket(int64_t);
extern int64_t lt_as_key_eq(const uint8_t *, int64_t, const uint8_t *, int64_t);
extern int64_t lt_as_cache_lookup(const uint8_t *, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_merge_heuristics(const uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_bucket_sibling(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_family_find(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t lt_as_family_warm_m(int64_t, int64_t, int64_t);
extern int64_t lt_as_tbkt_of(int64_t);
extern int64_t lt_as_tbkt_remove(uint8_t *, int64_t, int64_t);
extern int64_t lt_as_tbkt_push(uint8_t *, int64_t, int64_t, int64_t, int64_t);
extern int64_t lt_as_tbkt_pick_gid(uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, int64_t);
extern int64_t lt_as_scratch_grow_cap(int64_t, int64_t);
extern int64_t lt_as_spare_target(const uint8_t *, int64_t, int64_t, int64_t);

/* The cuBLASLt epilogue helpers backed by lt_as_ep_info. */
static inline uint32_t rt_lt_native_epilogue(RtLtEpilogue ep) { return (uint32_t)(lt_as_ep_info((int64_t)ep) & 65535); }
static inline bool rt_lt_ep_takes_bias(RtLtEpilogue ep) { return ((lt_as_ep_info((int64_t)ep) >> 16) & 1) != 0; }
static inline bool rt_lt_ep_has_silu(RtLtEpilogue ep) { return ((lt_as_ep_info((int64_t)ep) >> 17) & 1) != 0; }
static inline bool rt_lt_ep_forward(RtLtEpilogue ep) { return ((lt_as_ep_info((int64_t)ep) >> 18) & 1) != 0; }
static inline bool rt_lt_ep_has_bias(RtLtEpilogue ep) { return ((lt_as_ep_info((int64_t)ep) >> 19) & 1) != 0; }

/* Plan epilogue callers predate explicit leading dimensions and use packed rows. */
static inline RtLtKey rt_lt_packed_defaults(RtLtKey key) {
    if (!key.lda) key.lda = key.ta ? key.m : key.k;
    if (!key.ldb) key.ldb = key.tb ? key.k : key.n;
    if (!key.ldc) key.ldc = key.n;
    return key;
}

static inline void rt_lt_pack_slot(const RtSlot *s, RtLtSlotDesc *d) {
    if (!s) {
        memset(d, 0, sizeof(*d));
        return;
    }
    d->dev_ptr = (int64_t)(uint64_t)s->dev_ptr;
    d->numel = s->numel;
    d->nbytes = (int64_t)(uint64_t)s->nbytes;
    d->dtype = (int64_t)s->dtype;
    d->flags = 1 | (s->is_cuda ? 2 : 0) | (s->is_kv_pool ? 4 : 0) | (rt_slot_is_readonly(s) ? 8 : 0);
    d->slot_id = (int64_t)(uintptr_t)s;
}

static inline float rt_lt_median_f32(const float *vals, int n) {
    uint32_t bits[RT_LT_TUNE_SAMPLES];
    memcpy(bits, vals, (size_t)n * sizeof(uint32_t));
    uint32_t med = (uint32_t)lt_as_median_u32((uint8_t *)bits, (int64_t)((size_t)n * sizeof(uint32_t)), (int64_t)n);
    float out = 0.0f;
    memcpy(&out, &med, sizeof(out));
    return out;
}

static void rt_lt_entry_destroy(struct RtCublasLt *lt, RtLtEntry *e) {
    if (e->transpose_input) lt->layout_destroy(e->transpose_input);
    if (e->out) lt->layout_destroy(e->out);
    if (e->second) lt->layout_destroy(e->second);
    if (e->first) lt->layout_destroy(e->first);
    if (e->op) lt->op_destroy(e->op);
}

static void rt_lt_free_scratch(RtState *st, RtLtScratch *scratch) {
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    while (scratch) {
        RtLtScratch *previous = scratch->previous;
        if (!cap_blocked && scratch->ptr) st->cu.cuMemFree_v2(scratch->ptr);
        free(scratch);
        scratch = previous;
    }
}

/* Frees one stream's workspace and every scratch generation it still holds. */
static void rt_lt_free_bufs(RtState *st, RtLtStreamBufs *bufs) {
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    if (!cap_blocked && bufs->workspace) st->cu.cuMemFree_v2(bufs->workspace);
    rt_lt_free_scratch(st, bufs->scratch);
    if (!cap_blocked && bufs->plain_start) st->cu.cuEventDestroy_v2(bufs->plain_start);
    if (!cap_blocked && bufs->plain_stop) st->cu.cuEventDestroy_v2(bufs->plain_stop);
    memset(bufs, 0, sizeof(*bufs));
}

/* rt_cuda_graph.h marks an aborted capture so an incomplete graph cannot replay. */
static void rt_cgraph_mark_failed(RtState *st);

/* O(1) live-graph check via maintained live_cgraph_count and live_plan_cgraph_count
 * (zero scans over RT_MAX_CGRAPHS or RT_MAX_PLANS). */
static bool rt_lt_graphs_live(const RtState *st) {
    return st && (st->live_cgraph_count > 0 || st->live_plan_cgraph_count > 0);
}

#ifdef ALIEN_ML_RT_FFI_SELFTEST
static int g_st_ws_graph_scans = 0;
#define RT_LT_NOTE_GRAPH_SCAN() (g_st_ws_graph_scans++)
#else
#define RT_LT_NOTE_GRAPH_SCAN() ((void)0)
#endif

static CUdeviceptr rt_lt_recycle_workspace(RtState *st);

static inline int rt_lt_tbkt_of(size_t bytes) {
    return (int)lt_as_tbkt_of((int64_t)(uint64_t)bytes);
}

static void rt_lt_tbkt_remove(struct RtCublasLt *lt, int gid) {
    if (!lt) return;
    (void)lt_as_tbkt_remove((uint8_t *)&lt->tbkt, (int64_t)sizeof(lt->tbkt), (int64_t)gid);
}

static void rt_lt_tbkt_push(struct RtCublasLt *lt, int gid, size_t max_bytes, int sc_cnt) {
    if (!lt) return;
    (void)lt_as_tbkt_push((uint8_t *)&lt->tbkt, (int64_t)sizeof(lt->tbkt), (int64_t)gid, (int64_t)(uint64_t)max_bytes,
                          (int64_t)sc_cnt);
}

static inline int64_t rt_lt_cg_meta(void) {
    return (int64_t)((uint64_t)sizeof(RtCudaGraph) | ((uint64_t)offsetof(RtCudaGraph, in_use) << 32));
}

static inline void rt_lt_sync_gid_sc_bytes(struct RtCublasLt *lt, int gid) {
    int n = lt->lease.n_graph_ws[gid];
    if (n > RT_LT_MAX_GRAPH_STREAMS) n = RT_LT_MAX_GRAPH_STREAMS;
    for (int k = 0; k < n; ++k)
        lt->lease.graph_ws[gid][k].sc_bytes =
            lt->lease.graph_ws[gid][k].scratch ? (uint64_t)lt->lease.graph_ws[gid][k].scratch->bytes : 0u;
}

static inline void rt_lt_sync_spare_sc_bytes(struct RtCublasLt *lt) {
    for (int s = 0; s < RT_LT_MAX_GRAPH_STREAMS; ++s)
        lt->lease.spare_sc_bytes[s] = lt->spare_transpose[s].scratch ? (uint64_t)lt->spare_transpose[s].scratch->bytes : 0u;
}

/* Drains dead graph gid's leased workspaces and transpose scratch slots in strict O(1)
 * (bounded by RT_LT_MAX_GRAPH_STREAMS == 18) with zero scan over the graph table.
 * Refuses to reap a live graph slot (in_use == true) if gid was reused while queued. */
static void rt_cublaslt_reap_one_gid(RtState *st, int i) {
    struct RtCublasLt *lt = st ? st->cublaslt : NULL;
    if (!lt || i <= 0 || i >= RT_MAX_CGRAPHS) return;
    rt_lt_tbkt_remove(lt, i);
    RtLtReapOut ro = {.n_spare_ws = lt->n_spare_graph_ws};
    if (w8a_lt_reap_gid((uint8_t *)&lt->lease, sizeof(lt->lease), (const uint8_t *)st->cgraphs, sizeof(st->cgraphs),
                        (int64_t)i, rt_lt_cg_meta(), (uint8_t *)&ro, sizeof(ro)) <= 0)
        return;
    lt->n_spare_graph_ws = (int)ro.n_spare_ws;
    for (int64_t f = 0; f < ro.n_free_ws; ++f) st->cu.cuMemFree_v2((CUdeviceptr)ro.free_ws[f]);
    if (ro.n_sc > 0) rt_lt_sync_spare_sc_bytes(lt);
    for (int64_t k = 0; k < ro.n_sc; ++k) {
        RtLtScratch *sc = (RtLtScratch *)(uintptr_t)ro.sc_ptrs[k];
        /* Dead graph i's private scratch generations are unreferenced by any other graph. */
        if (sc->previous) {
            rt_lt_free_scratch(st, sc->previous);
            sc->previous = NULL;
        }
        int target = (int)lt_as_spare_target((const uint8_t *)lt->lease.spare_sc_bytes,
                                             (int64_t)sizeof(lt->lease.spare_sc_bytes), RT_LT_MAX_GRAPH_STREAMS,
                                             (int64_t)(uint64_t)sc->bytes);
        if (target >= 0) {
            rt_lt_free_scratch(st, lt->spare_transpose[target].scratch);
            lt->spare_transpose[target].scratch = sc;
            lt->lease.spare_sc_bytes[target] = (uint64_t)sc->bytes;
        } else {
            rt_lt_free_scratch(st, sc);
        }
    }
}

/* Records dead graph gid's leased workspaces and transpose scratch onto the O(1) indexed
 * reclaimable_gids stack and size-bucketed tbkt list so recycle and teardown never scan the table. */
static void rt_cublaslt_on_cgraph_free(RtState *st, int gid) {
    struct RtCublasLt *lt = st ? st->cublaslt : NULL;
    if (!lt || gid <= 0 || gid >= RT_MAX_CGRAPHS) return;
    rt_lt_sync_gid_sc_bytes(lt, gid);
    uint64_t sc_info[2] = {0, 0};
    if (w8a_lt_on_cgraph_free((uint8_t *)&lt->lease, sizeof(lt->lease), (int64_t)gid, (uint8_t *)sc_info,
                              sizeof(sc_info)) == 1)
        rt_lt_tbkt_push(lt, gid, (size_t)sc_info[0], (int)sc_info[1]);
    if (lt->lease.n_graph_ws[gid] != 0 && st->cu.is_capturing) lt->reap_pending = true;
}

/* Drains all queued dead graphs from reclaimable_gids and tbkt in O(k) with zero scan over
 * 1..RT_MAX_CGRAPHS. Skips any queued gid that became in_use again without corrupting counts. */
static void rt_cublaslt_drain_reclaimable(RtState *st) {
    struct RtCublasLt *lt = st ? st->cublaslt : NULL;
    if (!lt || st->cu.is_capturing) return;
    if (lt->lease.n_reclaimable_gids < 0 || lt->lease.n_reclaimable_gids > RT_MAX_CGRAPHS)
        lt->lease.n_reclaimable_gids = 0;
    while (lt->lease.n_reclaimable_gids > 0) {
        int qid = lt->lease.reclaimable_gids[--lt->lease.n_reclaimable_gids];
        rt_cublaslt_reap_one_gid(st, qid);
    }
    for (int iter = 0; iter < RT_MAX_CGRAPHS; ++iter) {
        int64_t pk = w8a_lt_drain_next_tbkt_gid((uint8_t *)&lt->tbkt, sizeof(lt->tbkt), 0, 0);
        if (pk == 0) break;
        rt_cublaslt_reap_one_gid(st, (int)(pk & 65535));
        (void)w8a_lt_drain_next_tbkt_gid((uint8_t *)&lt->tbkt, sizeof(lt->tbkt), 1, pk);
    }
}

/* Reclaims dead graph workspaces/scratch and retired stream buffers in strictly O(k) via
 * maintained O(1) counters (live_cgraph_count, live_plan_cgraph_count) and reclaimable queues
 * with zero full scans over RT_MAX_CGRAPHS or RT_MAX_PLANS. */
static void rt_cublaslt_reap_retired(RtState *st) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt) return;
    if (st->cu.is_capturing) {
        lt->reap_pending = true;
        return;
    }
    rt_cublaslt_drain_reclaimable(st);
    if (!rt_lt_graphs_live(st)) {
        while (lt->n_spare_graph_ws > RT_LT_GRAPH_RESERVES) {
            CUdeviceptr excess = lt->lease.spare_graph_ws[--lt->n_spare_graph_ws];
            lt->lease.spare_graph_ws[lt->n_spare_graph_ws] = 0;
            if (excess) st->cu.cuMemFree_v2(excess);
        }
        for (int s = 0; s < RT_LT_MAX_GRAPH_STREAMS; ++s) {
            if (lt->spare_transpose[s].scratch && lt->spare_transpose[s].scratch->previous) {
                rt_lt_free_scratch(st, lt->spare_transpose[s].scratch->previous);
                lt->spare_transpose[s].scratch->previous = NULL;
            }
        }
        for (int i = 0; i < lt->n_retired; ++i) rt_lt_free_bufs(st, &lt->retired[i]);
        lt->n_retired = 0;
    }
    lt->reap_pending = false;
}

/* STREAM_FREE hook (the stream is already synchronized): detaches the stream's workspace and
 * scratch so neither the 20-entry table nor a recycled CUstream address keeps them. They are
 * freed now, or retired until the last live CUDA Graph is destroyed. */
static void rt_cublaslt_on_stream_free(RtState *st, CUstream stream) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt) return;
    rt_cublaslt_reap_retired(st);
    RtLtStreamBufs gone;
    int64_t next_n = w8a_lt_stream_buf_op((uint8_t *)lt->bufs, sizeof(lt->bufs), lt->n_bufs,
                                          (int64_t)(uintptr_t)stream, 1, (uint8_t *)&gone, sizeof(gone));
    if (next_n < 0) return;
    lt->n_bufs = (int)next_n;
    if (!rt_lt_graphs_live(st) && !st->cu.is_capturing) {
        rt_lt_free_bufs(st, &gone);
        return;
    }
    if (lt->n_retired == lt->cap_retired) {
        uint64_t gr[2] = {0, 0};
        if (w8a_lt_stream_buf_op(NULL, 0, 0, lt->cap_retired, 2, (uint8_t *)gr, sizeof(gr)) == 0) return;
        RtLtStreamBufs *grown = (RtLtStreamBufs *)realloc(lt->retired, (size_t)gr[1]);
        if (!grown) return; /* Leak rather than free VRAM a live graph may still use. */
        lt->retired = grown;
        lt->cap_retired = (int)gr[0];
    }
    gone.stream = NULL;
    lt->retired[lt->n_retired++] = gone;
}

/* Release a complete or partially initialized library before trying the next one. */
static void rt_lt_close_library(struct RtCublasLt *lt, bool cap_blocked) {
    if (lt->pref16) lt->pref_destroy(lt->pref16);
    if (lt->no_workspace_pref) lt->pref_destroy(lt->no_workspace_pref);
    if (lt->pref) lt->pref_destroy(lt->pref);
    if (lt->transpose) lt->transform_destroy(lt->transpose);
    if (lt->handle) {
        if (!cap_blocked && lt->destroy) {
            lt->destroy(lt->handle);
        } else if (cap_blocked) {
            (void)rt_cublas_defer_stuck_handle((void *)lt->handle);
        }
    }
    if (lt->lib) dlclose(lt->lib);
    lt->pref16 = lt->no_workspace_pref = lt->pref = NULL;
    lt->transpose = NULL;
    lt->handle = NULL;
    lt->lib = NULL;
    lt->algo_check = NULL;
    lt->algo_cfg_get = NULL;
    lt->algo_cfg_set = NULL;
}

/* Shared cuBLASLt MatmulDesc + MatrixLayout builder used across rt_cublaslt.h, fp8, and fp4. */
static inline cublasStatus_t rt_lt_apply_desc_plan(struct RtCublasLt *lt, cublasComputeType_t compute, RtLtOp *op,
                                                   const RtLtDescAttr *attrs, int64_t na, const RtLtDescLay *lays,
                                                   int64_t nl, RtLtLayout **lptrs, uint32_t ignore_attr) {
    cublasStatus_t s = lt->op_create(op, compute, CUDA_R_32F);
    for (int64_t i = 0; s == CUBLAS_STATUS_SUCCESS && i < na; ++i) {
        cublasStatus_t r = lt->op_set(*op, (RtLtOpAttr)attrs[i].attr, &attrs[i].val, (size_t)attrs[i].sz);
        if (r != CUBLAS_STATUS_SUCCESS && !(ignore_attr && attrs[i].attr == ignore_attr)) s = r;
    }
    for (int64_t i = 0; s == CUBLAS_STATUS_SUCCESS && i < nl; ++i) {
        if (!lptrs[i]) continue;
        s = lt->layout_create(lptrs[i], (cudaDataType_t)lays[i].cu_dt, lays[i].rows, lays[i].cols, lays[i].ld);
    }
    return s;
}

static inline void rt_lt_release_ev_or_defer(RtState *st, CUevent ev, bool cap_blocked) {
    if (!ev) return;
    if (!cap_blocked && st->cu.cuEventDestroy_v2) (void)st->cu.cuEventDestroy_v2(ev);
    else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)ev);
}

static void rt_cublaslt_shutdown(RtState *st) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt) return;
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    for (int i = 0; i < RT_LT_CACHE_SIZE; ++i) rt_lt_entry_destroy(lt, &lt->entries[i]);
    for (int i = 0; i < lt->n_plain_entries; ++i) rt_lt_entry_destroy(lt, &lt->plain_entries[i]);
    rt_lt_close_library(lt, cap_blocked);
    for (int i = 0; i < lt->n_bufs; ++i) rt_lt_free_bufs(st, &lt->bufs[i]);
    for (int i = 0; i < lt->n_retired; ++i) rt_lt_free_bufs(st, &lt->retired[i]);
    for (int i = 1; i < RT_MAX_CGRAPHS; ++i) {
        for (int k = 0; k < lt->lease.n_graph_ws[i]; ++k) {
            if (!cap_blocked && lt->lease.graph_ws[i][k].ws) st->cu.cuMemFree_v2(lt->lease.graph_ws[i][k].ws);
            rt_lt_free_scratch(st, lt->lease.graph_ws[i][k].scratch);
        }
        lt->lease.n_graph_ws[i] = 0;
    }
    for (int k = 0; k < RT_LT_MAX_GRAPH_STREAMS; ++k) rt_lt_free_bufs(st, &lt->spare_transpose[k]);
    rt_lt_free_bufs(st, &lt->plan_transpose);
    for (int i = 0; i < lt->n_spare_graph_ws; ++i)
        if (!cap_blocked && lt->lease.spare_graph_ws[i]) st->cu.cuMemFree_v2(lt->lease.spare_graph_ws[i]);
    if (!cap_blocked && lt->plan_ws) st->cu.cuMemFree_v2(lt->plan_ws);
    rt_lt_release_ev_or_defer(st, lt->tune_start, cap_blocked);
    rt_lt_release_ev_or_defer(st, lt->tune_stop, cap_blocked);
    if (lt->silu_gemm_mod) {
        if (!cap_blocked && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(lt->silu_gemm_mod);
        else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)lt->silu_gemm_mod);
    }
    rt_sym_gemm_unload(st, &lt->sym);
    free(lt->retired);
    free(lt);
    st->cublaslt = NULL;
}

/* CR11-W8: creates a cuBLASLt preference with given workspace limit and optional reduction scheme mask (0 = skip). */
static cublasStatus_t rt_lt_make_pref(struct RtCublasLt *lt, RtLtPreference *out, uint64_t ws, uint32_t red) {
    if (*out) return CUBLAS_STATUS_SUCCESS;
    cublasStatus_t s = lt->pref_create(out);
    if (s == CUBLAS_STATUS_SUCCESS) s = lt->pref_set(*out, RT_LT_PREF_MAX_WORKSPACE_BYTES, &ws, sizeof(ws));
    if (s == CUBLAS_STATUS_SUCCESS && red != 0u)
        s = lt->pref_set(*out, RT_LT_PREF_REDUCTION_SCHEME_MASK, &red, sizeof(red));
    if (s != CUBLAS_STATUS_SUCCESS && *out) {
        lt->pref_destroy(*out);
        *out = NULL;
    }
    return s;
}

/* dlopen alone cannot establish compatibility: creation and preferences may fail. */
static bool rt_lt_open_library(struct RtCublasLt *lt, const char *name, char *errbuf, size_t errsz) {
    lt->lib = dlopen(name, RTLD_NOW | RTLD_LOCAL);
    if (!lt->lib) {
        snprintf(errbuf, errsz, "could not load cuBLASLt: %s", dlerror());
        return false;
    }
    #define LT_S(f, n, o) {offsetof(struct RtCublasLt, f), "cublasLt" n, o}
    static const struct { size_t off; const char *sym; bool opt; } syms[] = {
        LT_S(create, "Create", false), LT_S(destroy, "Destroy", false),
        LT_S(op_create, "MatmulDescCreate", false), LT_S(op_destroy, "MatmulDescDestroy", false),
        LT_S(op_set, "MatmulDescSetAttribute", false), LT_S(layout_create, "MatrixLayoutCreate", false),
        LT_S(layout_destroy, "MatrixLayoutDestroy", false), LT_S(pref_create, "MatmulPreferenceCreate", false),
        LT_S(pref_destroy, "MatmulPreferenceDestroy", false), LT_S(pref_set, "MatmulPreferenceSetAttribute", false),
        LT_S(transform_create, "MatrixTransformDescCreate", false),
        LT_S(transform_destroy, "MatrixTransformDescDestroy", false),
        LT_S(transform_set, "MatrixTransformDescSetAttribute", false), LT_S(transform, "MatrixTransform", false),
        LT_S(heuristic, "MatmulAlgoGetHeuristic", false), LT_S(matmul, "Matmul", false),
        LT_S(algo_check, "MatmulAlgoCheck", true), LT_S(algo_cfg_get, "MatmulAlgoConfigGetAttribute", true),
        LT_S(algo_cfg_set, "MatmulAlgoConfigSetAttribute", true)};
    #undef LT_S
    for (size_t i = 0; i < sizeof(syms) / sizeof(syms[0]); ++i) {
        void *fn = dlsym(lt->lib, syms[i].sym);
        if (!fn && !syms[i].opt) {
            snprintf(errbuf, errsz, "missing cuBLASLt symbol %s", syms[i].sym);
            goto fail;
        }
        memcpy((uint8_t *)lt + syms[i].off, &fn, sizeof(fn));
    }
    cublasStatus_t status = lt->create(&lt->handle);
    if (status == CUBLAS_STATUS_SUCCESS && !lt->handle) {
        snprintf(errbuf, errsz, "cuBLASLt returned an empty handle");
        goto fail;
    }
    /* Keep split-K intermediates in the FP32 compute type for pref / no_workspace_pref. */
    if (status == CUBLAS_STATUS_SUCCESS)
        status = rt_lt_make_pref(lt, &lt->pref, RT_LT_WORKSPACE_BYTES, RT_LT_RED_COMPUTE_TYPE);
    if (status == CUBLAS_STATUS_SUCCESS)
        status = rt_lt_make_pref(lt, &lt->no_workspace_pref, 0u, RT_LT_RED_COMPUTE_TYPE);
    if (status != CUBLAS_STATUS_SUCCESS) {
        snprintf(errbuf, errsz, "cuBLASLt initialization failed: status=%d", status);
        goto fail;
    }
    /* CR11-W8: pref16 allows every split-K reduction scheme for bf16/f16 heuristics (optional). */
    (void)rt_lt_make_pref(lt, &lt->pref16, RT_LT_WORKSPACE_BYTES, RT_LT_RED_ALL);
    return true;

fail:
    rt_lt_close_library(lt, false);
    return false;
}

/* Parses ALIEN_ML_LT_TUNE_MIN_HITS: strict ASCII digits '1'..'9' followed by '0'..'9' in 1..1000000,
 * rejecting whitespace, signs, and invalid values (falling back to default 2). */
static unsigned int rt_lt_parse_tune_min_hits(const char *env) {
    if (!env) return RT_LT_TUNE_MIN_HITS_DEFAULT;
    return (unsigned int)lt_as_parse_tune_min_hits((const uint8_t *)env, (int64_t)strlen(env));
}

/* Minimum hit count before empirical autotuning of an epilogue cuBLASLt shape (cached per RtState). */
static unsigned int rt_lt_tune_min_hits(RtState *st) {
    if (st && st->lt_tune_min_hits_cached != 0u) return st->lt_tune_min_hits_cached;
    unsigned int v = rt_lt_parse_tune_min_hits(getenv("ALIEN_ML_LT_TUNE_MIN_HITS"));
    if (st) st->lt_tune_min_hits_cached = v;
    return v;
}

static bool rt_cublaslt_init(RtState *st, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = calloc(1, sizeof(*lt));
    if (!lt) {
        snprintf(errbuf, errsz, "could not allocate cuBLASLt state");
        return false;
    }
    /* Even without Lt, classic cuBLAS can reserve isolated graph workspaces. */
    st->cublaslt = lt;
    (void)rt_lt_tune_min_hits(st);
    (void)rt_sym_gemm_no_stall_cache(st);
    /* CR11-W1: load the symbolic GEMM module at startup, so no dispatch ever loads it. */
    if (rt_sym_gemm_mode() != RT_SYM_MODE_OFF) (void)rt_sym_gemm_ensure(st, &lt->sym);
    const char *am = getenv("ALIEN_ML_ALLOW_MOCK"), *ml = getenv("ALIEN_ML_CUBLASLT_LIB");
    const char *nl = getenv("ALIEN_ML_NO_CUBLASLT_GEMM");
    int64_t pol = 0;
    for (int v13 = 0; v13 < 2; ++v13) {
        pol = w8a_lt_init_policy((const uint8_t *)(am ? am : ""), am ? (int64_t)strlen(am) : 0,
                                 (const uint8_t *)(ml ? ml : ""), ml ? (int64_t)strlen(ml) : 0,
                                 (const uint8_t *)(nl ? nl : ""), nl ? (int64_t)strlen(nl) : 0, v13);
        if ((pol & 15) == 0 || v13 || !rt_cublas_driver_supports_v13(st)) break;
    }
    int mode = (int)(pol & 15);
    static const char *const candidates[] = {"libcublasLt.so.13", "libcublasLt.so.12", "libcublasLt.so"};
    bool opened = false;
    if (mode == 0) {
        opened = rt_lt_open_library(lt, ml, errbuf, errsz);
    } else {
        for (size_t i = (mode == 1) ? 0 : 1; i < 3 && !opened; ++i)
            opened = rt_lt_open_library(lt, candidates[i], errbuf, errsz);
    }
    if (!opened) return false;
    lt->plain_enabled = ((pol >> 4) & 1) != 0;
    if (st->cu.dl_handle) (void)rt_cublas_load_sym(st->cu.dl_handle, "cuEventQuery", &lt->event_query);
    return true;
}

/* Returns the current stream's workspace and scratch, allocating the workspace on first use.
 * NULL (with errbuf set) during capture of a stream that never ran cuBLASLt, or on OOM. */
static RtLtStreamBufs *rt_lt_stream_bufs(RtState *st, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st->cublaslt;
    if (lt->n_bufs > 0 && lt->bufs[0].stream == st->cu.stream) return &lt->bufs[0];
    int64_t hit = w8a_lt_stream_buf_op((uint8_t *)lt->bufs, sizeof(lt->bufs), lt->n_bufs,
                                       (int64_t)(uintptr_t)st->cu.stream, 0, NULL, 0);
    if (hit >= 0) return &lt->bufs[hit];
    if (st->cu.is_capturing) {
        snprintf(errbuf, errsz, "cuBLASLt has no workspace on this stream; prepare or run it before CUDA Graph capture");
        return NULL;
    }
    if (lt->n_bufs >= RT_CUBLAS_MAX_WORKSPACES) {
        snprintf(errbuf, errsz, "cuBLASLt workspace table is full (%d streams)", RT_CUBLAS_MAX_WORKSPACES);
        return NULL;
    }
    CUdeviceptr workspace = 0;
    CUresult result = st->cu.cuMemAlloc_v2(&workspace, RT_LT_WORKSPACE_BYTES);
    if (result != CUDA_SUCCESS) {
        snprintf(errbuf, errsz, "cuBLASLt workspace allocation failed: CUDA status=%d", result);
        return NULL;
    }
    st->cuda_allocs++;
    RtLtStreamBufs *bufs = &lt->bufs[lt->n_bufs++];
    bufs->stream = st->cu.stream;
    bufs->workspace = workspace;
    bufs->scratch = NULL;
    return bufs;
}

typedef RtLtStreamBufs RtLtStreamWs;
static RtLtStreamWs *rt_lt_stream_ws(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    RtLtStreamBufs *bufs = rt_lt_stream_bufs(st, errbuf, errsz);
    if (!bufs && errcode) strcpy(errcode, st->cu.is_capturing ? "ERR_CAPTURE" : "ERR_CUDA");
    return bufs;
}

/* Grow geometrically. Keep older addresses while graphs can reference them. */
static bool rt_lt_prepare_transpose(RtState *st, RtLtStreamBufs *bufs, size_t needed, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st->cublaslt;
    if (bufs->scratch && bufs->scratch->bytes >= needed) return true;
    if (st->cu.is_capturing) {
        snprintf(errbuf, errsz, "cuBLASLt transpose scratch is cold on this stream; run it before CUDA Graph capture");
        return false;
    }
    if (!lt->transpose) {
        RtLtTransform desc = NULL;
        const int32_t trans = CUBLAS_OP_T;
        cublasStatus_t status = lt->transform_create(&desc, CUDA_R_32F);
        if (status == CUBLAS_STATUS_SUCCESS)
            status = lt->transform_set(desc, RT_LT_TRANSFORM_TRANSA, &trans, sizeof(trans));
        if (status != CUBLAS_STATUS_SUCCESS) {
            if (desc) lt->transform_destroy(desc);
            snprintf(errbuf, errsz, "cuBLASLt transpose setup failed: status=%d", status);
            return false;
        }
        lt->transpose = desc;
    }
    RtLtScratch *scratch = calloc(1, sizeof(*scratch));
    if (!scratch) {
        snprintf(errbuf, errsz, "could not allocate cuBLASLt transpose state");
        return false;
    }
    size_t capacity = (size_t)(uint64_t)lt_as_scratch_grow_cap(
        bufs->scratch ? (int64_t)(uint64_t)bufs->scratch->bytes : 0, (int64_t)(uint64_t)needed);
    CUresult result = st->cu.cuMemAlloc_v2(&scratch->ptr, capacity);
    if (result != CUDA_SUCCESS) {
        snprintf(errbuf, errsz, "cuBLASLt transpose allocation failed: CUDA status=%d", result);
        free(scratch);
        return false;
    }
    scratch->bytes = capacity;
    scratch->previous = bufs->scratch;
    bufs->scratch = scratch;
    st->cuda_allocs++;
    /* Older generations stay while any graph (CGRAPH or plan) may replay against them. */
    if (rt_lt_graphs_live(st)) return true;
    rt_lt_free_scratch(st, scratch->previous);
    scratch->previous = NULL;
    return true;
}

static cublasStatus_t rt_lt_bind_aux(struct RtCublasLt *lt, RtLtOp op, RtSlot *bias, RtSlot *aux) {
    cublasStatus_t status = CUBLAS_STATUS_SUCCESS;
    if (bias) {
        void *ptr = (void *)(uintptr_t)bias->dev_ptr;
        status = lt->op_set(op, RT_LT_DESC_BIAS_POINTER, &ptr, sizeof(ptr));
    }
    if (status == CUBLAS_STATUS_SUCCESS && aux) {
        void *ptr = (void *)(uintptr_t)aux->dev_ptr;
        status = lt->op_set(op, RT_LT_DESC_AUX_POINTER, &ptr, sizeof(ptr));
    }
    return status;
}

static cublasStatus_t rt_lt_matmul_raw_ex(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *e,
                                          const void *first, const RtSlot *a, const void *c_in, void *out,
                                          float beta, const RtLtAlgo *algo, size_t workspace_size) {
    const float alpha = 1.0f;
    struct RtCublasLt *lt = st->cublaslt;
    return lt->matmul(lt->handle, e->op, &alpha, first, e->first,
                      (const void *)(uintptr_t)a->dev_ptr, e->second, &beta, c_in, e->out,
                      out, e->out, algo, (void *)(uintptr_t)bufs->workspace, workspace_size, st->cu.stream);
}

/* CR11-W8: true for the bf16 / f16 keys whose heuristics may use every split-K reduction scheme. */
static bool rt_lt_key_16bit(RtLtKey key) { return key.dtype == DT_BF16 || key.dtype == DT_F16; }

/* ALIEN_ML_GEMM_FP32_REDUCTION=1: rewrites a split-K candidate that reduces in the 16-bit output type (INPLACE or
 * OUTPUT_TYPE) into a COMPUTE_TYPE (FP32) reduction, lowering the split count until the FP32 partials fit the
 * workspace; cublasLtMatmulAlgoCheck validates the result. False when the candidate must be dropped. */
static bool rt_lt_fp32_reduce(struct RtCublasLt *lt, const RtLtEntry *e, RtLtHeuristic *h) {
    uint32_t red = 0, compute = RT_LT_RED_COMPUTE_TYPE;
    int32_t splits = 1;
    size_t got = 0;
    if (!lt->algo_cfg_get || lt->algo_cfg_get(&h->algo, RT_LT_ALGO_REDUCTION_SCHEME, &red, sizeof(red), &got) !=
            CUBLAS_STATUS_SUCCESS) return false;
    if (!(red & (RT_LT_RED_INPLACE | RT_LT_RED_OUTPUT_TYPE))) return true;
    RtLtAlgo algo = h->algo;
    if (!lt->algo_cfg_set || !lt->algo_check ||
        lt->algo_cfg_get(&algo, RT_LT_ALGO_SPLITK_NUM, &splits, sizeof(splits), &got) != CUBLAS_STATUS_SUCCESS ||
        lt->algo_cfg_set(&algo, RT_LT_ALGO_REDUCTION_SCHEME, &compute, sizeof(compute)) != CUBLAS_STATUS_SUCCESS)
        return false;
    for (int pass = 0; pass < 2; ++pass) {
        if (pass) {
            splits = (int32_t)lt_as_fp32_reduce_splits(e->key.m, e->key.n, splits);
            if (splits < 2 || lt->algo_cfg_set(&algo, RT_LT_ALGO_SPLITK_NUM, &splits, sizeof(splits)) !=
                                  CUBLAS_STATUS_SUCCESS) return false;
        }
        RtLtHeuristic res;
        memset(&res, 0, sizeof(res));
        if (lt->algo_check(lt->handle, e->op, e->first, e->second, e->out, e->out, &algo, &res) ==
                CUBLAS_STATUS_SUCCESS && res.state == CUBLAS_STATUS_SUCCESS && res.workspace_size <= RT_LT_WORKSPACE_BYTES) {
            h->algo = algo;
            h->workspace_size = res.workspace_size;
            return true;
        }
    }
    return false;
}

/* O(N) open-addressing hash deduplication of heuristic candidates via lt_as_merge_heuristics. */
static void rt_lt_merge_heuristics(RtLtHeuristic *out, int *count, int cap, const RtLtHeuristic *extra, int n) {
    if (!out || !count || !extra || n <= 0 || *count >= cap) return;
    RtLtMergeWork w;
    w.meta[0] = (uint64_t)sizeof(RtLtHeuristic);
    w.meta[1] = (uint64_t)(*count);
    w.meta[2] = (uint64_t)cap;
    w.meta[3] = (uint64_t)n;
    int64_t kept = lt_as_merge_heuristics((const uint8_t *)out, (int64_t)((size_t)(*count) * sizeof(RtLtHeuristic)),
                                          (const uint8_t *)extra, (int64_t)((size_t)n * sizeof(RtLtHeuristic)),
                                          (uint8_t *)&w, (int64_t)sizeof(w));
    for (int64_t k = 0; k < kept && *count < cap; ++k)
        out[(*count)++] = extra[w.keep[k]];
}

/* CR11-W8: the heuristic candidates (best first) of a descriptor set. f32 queries pref unchanged. bf16 / f16 list
 * pref16's candidates (every reduction scheme, the kernels cublasGemmEx and PyTorch run) first, then pref's
 * distinct COMPUTE_TYPE-only ones so empirical tuning compares both; ALIEN_ML_GEMM_FP32_REDUCTION=1 then rewrites
 * (or drops) every candidate that would reduce split-K partials in the 16-bit output type. */
static cublasStatus_t rt_lt_heuristics(struct RtCublasLt *lt, const RtLtEntry *e, RtLtHeuristic *out, int cap,
                                       int *count) {
    *count = 0;
    bool fp32 = rt_gemm_fp32_reduction();
    int64_t hp[4] = {0};
    int64_t hfl = (fp32 ? 1 : 0) | (lt->pref16 ? 2 : 0) |
                  ((lt->algo_cfg_get && lt->algo_cfg_set && lt->algo_check) ? 4 : 0);
    if (!w8a_lt_heur_query_plan((const uint8_t *)&e->key, sizeof(e->key), hfl, cap, (uint8_t *)hp, sizeof(hp))) {
        cublasStatus_t s = lt->heuristic(lt->handle, e->op, e->first, e->second, e->out, e->out, lt->pref, cap, out, count);
        if (*count < 0) *count = 0;
        if (*count > cap) *count = cap;
        return s;
    }
    RtLtHeuristic extra[RT_LT_PREPARE_CANDIDATES_16];
    cap = (int)hp[1];
    int n16 = 0, n = 0, first = (int)hp[2];
    cublasStatus_t s16 = lt->heuristic(lt->handle, e->op, e->first, e->second, e->out, e->out, lt->pref16,
                                       first, out, &n16);
    if (n16 < 0) n16 = 0;
    if (n16 > first) n16 = first;
    *count = s16 == CUBLAS_STATUS_SUCCESS ? n16 : 0;
    cublasStatus_t s = cap > 1 || !*count
        ? lt->heuristic(lt->handle, e->op, e->first, e->second, e->out, e->out, lt->pref, cap, extra, &n)
        : CUBLAS_STATUS_SUCCESS;
    if (n < 0) n = 0;
    if (n > cap) n = cap;
    if (s == CUBLAS_STATUS_SUCCESS) rt_lt_merge_heuristics(out, count, cap, extra, n);
    if (fp32) {
        int kept = 0;
        for (int i = 0; i < *count; ++i) {
            if (out[i].state == CUBLAS_STATUS_SUCCESS && rt_lt_fp32_reduce(lt, e, &out[i])) out[kept++] = out[i];
        }
        *count = kept;
    }
    return *count ? CUBLAS_STATUS_SUCCESS : s16 != CUBLAS_STATUS_SUCCESS ? s16 : s;
}

/* Ensures a pair of tuning events exist on st; when check_busy is true, also verifies neither
 * previous record is still queued (RT_LT_EVENT_NOT_READY -> BUSY, deferred fault -> poisoned). */
typedef enum { RT_LT_TUNE_SETTLED, RT_LT_TUNE_BUSY, RT_LT_TUNE_RETRY } RtLtTuneResult;

static RtLtTuneResult rt_lt_ensure_events(RtState *st, CUevent *ev0, CUevent *ev1, bool check_busy, bool *ready) {
    CudaApi *cu = &st->cu;
    struct RtCublasLt *lt = st->cublaslt;
    *ready = false;
    if (st->cu.is_capturing || !cu->has_batch_events || !cu->cuEventElapsedTime || (check_busy && !lt->event_query))
        return RT_LT_TUNE_SETTLED;
    CUevent *evs[2] = {ev0, ev1};
    for (int i = 0; i < 2; ++i) {
        if (!*evs[i]) {
            if (cu->cuEventCreate(evs[i], 0) != CUDA_SUCCESS) return RT_LT_TUNE_SETTLED;
        } else if (check_busy) {
            CUresult r = lt->event_query(*evs[i]);
            if (r == RT_LT_EVENT_NOT_READY) return RT_LT_TUNE_BUSY;
            if (r != CUDA_SUCCESS) {
                st->poisoned = true;
                return RT_LT_TUNE_SETTLED;
            }
        }
    }
    *ready = true;
    return RT_LT_TUNE_SETTLED;
}

/* Tuning must not overwrite the events used for enclosing BATCH_RUN timing. */
static bool rt_lt_tune_events(RtState *st) {
    bool ready = false;
    (void)rt_lt_ensure_events(st, &st->cublaslt->tune_start, &st->cublaslt->tune_stop, false, &ready);
    return ready;
}

static uint64_t rt_lt_monotonic_ns(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return 0;
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + (uint64_t)now.tv_nsec;
}

static bool rt_lt_budget_left(uint64_t deadline) {
    uint64_t now = rt_lt_monotonic_ns();
    return now && now < deadline;
}

/* Wall-clock budget for rt_lt_select_algo (default 200 ms; ALIEN_ML_LT_TUNE_BUDGET_MS overrides in [1, 5000]). */
static uint64_t rt_lt_select_budget_ns(void) {
    const char *env = getenv("ALIEN_ML_LT_TUNE_BUDGET_MS");
    if (!env || !env[0]) return RT_LT_SELECT_BUDGET_NS;
    return (uint64_t)lt_as_parse_budget_ns((const uint8_t *)env, (int64_t)strlen(env));
}

/* Scratch cap for cuBLASLt autotuning (default 128 MiB; ALIEN_ML_LT_TUNE_SCRATCH_MB overrides with
 * strict ASCII digits, 0 disables temporary tuning scratch, values > 2048 saturate to 2048 MiB). */
static size_t rt_lt_tune_scratch_cap(void) {
    const char *env = getenv("ALIEN_ML_LT_TUNE_SCRATCH_MB");
    if (!env || !env[0]) return RT_LT_TUNE_SCRATCH_MAX_BYTES;
    return (size_t)(uint64_t)lt_as_parse_scratch_cap((const uint8_t *)env, (int64_t)strlen(env));
}

/* Returns true when a cold cuBLASLt epilogue shape should run empirical autotuning immediately
 * (explicit LT_GEMM_PREPARE, PLAN_RUN warmup before CUDA Graph capture, or ALIEN_ML_LT_TUNE_MIN_HITS=1). */
static bool rt_lt_should_tune_now(RtState *st, bool prepare) {
    if (st->deterministic) return false;
    if (prepare) return true;
    if (rt_sym_gemm_no_stall_cache(st)) return false;
    return st->plan_warmup_dry || rt_lt_tune_min_hits(st) <= 1u;
}

/* Reserves ~16.7% (at least 5 ms when budget >= 30 ms) of a tuning budget for confirming
 * measured winners after exploration yields. */
static inline uint64_t rt_lt_confirm_reserve_ns(uint64_t budget_ns) {
    return (uint64_t)lt_as_confirm_reserve_ns((int64_t)budget_ns);
}

/* Polls ev with deadline awareness via cuEventQuery: epilogue mode (sync_on_exp=true) uses 64
 * sched_yield spins + 50 us backoff; plain mode (sync_on_exp=false) uses 20 us backoff.
 * Checks fatal CUDA error before deadline expiry and checks deadline before every event_query.
 * Returns 1 when complete within deadline, 0 on deadline expiry, or -1 on CUDA error. */
static int rt_lt_wait_event_ex(const CudaApi *cu, const struct RtCublasLt *lt, CUevent ev, uint64_t deadline,
                               bool sync_on_exp) {
    int spins = 0;
    int64_t q_res = -1;
    int64_t mfl = (lt->event_query ? 1 : 0) | (!sync_on_exp ? 2 : 0);
    for (;;) {
        uint64_t now = deadline ? rt_lt_monotonic_ns() : 0;
        int64_t act = w8a_lt_wait_event_step((int64_t)now, (int64_t)deadline, mfl, q_res, spins);
        if (act == 0) return (!sync_on_exp || cu->cuEventSynchronize(ev) == CUDA_SUCCESS) ? 0 : -1;
        if (act == 1) return 1;
        if (act == 2) return -1;
        if (act == 3) {
            if (cu->cuEventSynchronize(ev) != CUDA_SUCCESS) return -1;
            return (deadline && !rt_lt_budget_left(deadline)) ? 0 : 1;
        }
        if (act == 6) {
            q_res = (int64_t)lt->event_query(ev);
            continue;
        }
        if (act == 4) {
            sched_yield();
            spins++;
        } else {
            struct timespec ts = {0, act == 7 ? 20000 : 50000};
            (void)nanosleep(&ts, NULL);
        }
        q_res = -1;
    }
}

static inline int rt_lt_wait_event_deadline(const CudaApi *cu, const struct RtCublasLt *lt, uint64_t deadline) {
    return rt_lt_wait_event_ex(cu, lt, lt->tune_stop, deadline, true);
}

/* Drains enqueued tuning work via event or stream sync; poisons st when completion cannot be
 * confirmed so callers quarantine temporary scratch buffers instead of freeing live VRAM. */
static bool rt_lt_drain_stream_or_poison(RtState *st, bool try_event) {
    CudaApi *cu = &st->cu;
    struct RtCublasLt *lt = st->cublaslt;
    if (try_event && lt && lt->tune_stop && cu->cuEventRecord && cu->cuEventSynchronize &&
        cu->cuEventRecord(lt->tune_stop, cu->stream) == CUDA_SUCCESS &&
        cu->cuEventSynchronize(lt->tune_stop) == CUDA_SUCCESS) {
        return true;
    }
    if (rt_cuda_sync(st) == CUDA_SUCCESS) return true;
    st->poisoned = true;
    return false;
}

static inline cublasStatus_t rt_lt_run_cand(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *e,
                                            const RtSlot *a, const RtSlot *b, const void *cp, const RtSlot *out_slot,
                                            float beta, const RtLtHeuristic *cand) {
    RtLtKey key = e->key;
    if (cand)
        return rt_lt_matmul_raw_ex(st, bufs, e, (const void *)(uintptr_t)b->dev_ptr, a, cp,
                                   (void *)(uintptr_t)out_slot->dev_ptr, beta, &cand->algo, cand->workspace_size);
    return rt_cublas_classic_gemm(st, a, b, out_slot, key.m, key.n, key.k, key.ta, key.tb, key.lda, key.ldb, key.ldc);
}

/* Shared GPU event timing engine for both epilogue autotuning (is_plain=false: drain/poison on fault,
 * early prune on sample 0) and plain GEMM autotuning (is_plain=true: batched reps, non-blocking expiry). */
static float rt_lt_time_cand(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *e, const RtSlot *a,
                             const RtSlot *b, const void *cp, const RtSlot *out_slot, float beta,
                             const RtLtHeuristic *cand, CUevent ev_start, CUevent ev_stop, int warmups, int n_samples,
                             int reps, float prune_ms, uint64_t deadline, bool is_plain) {
    CudaApi *cu = &st->cu;
    struct RtCublasLt *lt = st->cublaslt;
    if (deadline && !rt_lt_budget_left(deadline)) return INFINITY;
    bool enqueued = false;
    for (int w = 0; w < warmups; ++w) {
        if (deadline && !rt_lt_budget_left(deadline)) goto expired;
        cublasStatus_t s = rt_lt_run_cand(st, bufs, e, a, b, cp, out_slot, beta, cand);
        if (s != CUBLAS_STATUS_SUCCESS) {
            if (is_plain && s != (cublasStatus_t)15) st->poisoned = true;
            goto failed;
        }
        enqueued = true;
    }
    float samples[RT_LT_TUNE_SAMPLES];
    for (int i = 0; i < n_samples; ++i) {
        if (deadline && !rt_lt_budget_left(deadline)) goto expired;
        if (cu->cuEventRecord(ev_start, cu->stream) != CUDA_SUCCESS) goto fail_poison;
        for (int r = 0; r < reps; ++r) {
            cublasStatus_t s = rt_lt_run_cand(st, bufs, e, a, b, cp, out_slot, beta, cand);
            if (s != CUBLAS_STATUS_SUCCESS) {
                if (is_plain && s != (cublasStatus_t)15) st->poisoned = true;
                goto failed;
            }
        }
        if (deadline && is_plain && !rt_lt_budget_left(deadline)) return INFINITY;
        if (cu->cuEventRecord(ev_stop, cu->stream) != CUDA_SUCCESS) goto fail_poison;
        enqueued = true;
        int wr = rt_lt_wait_event_ex(cu, lt, ev_stop, deadline, !is_plain);
        if (wr < 0) goto fail_poison;
        enqueued = false;
        if (wr == 0) return INFINITY;
        if (cu->cuEventElapsedTime(&samples[i], ev_start, ev_stop) != CUDA_SUCCESS) goto fail_poison;
        samples[i] /= (float)reps;
        if (!isfinite(samples[i]) || samples[i] <= 0.0f) {
            if (is_plain) return INFINITY;
            goto failed;
        }
        if (!is_plain && i == 0 && isfinite(prune_ms) && samples[0] > prune_ms) return INFINITY;
    }
    return rt_lt_median_f32(samples, n_samples);

expired:
    if (!is_plain && enqueued) (void)rt_lt_drain_stream_or_poison(st, true);
    return INFINITY;

fail_poison:
    if (is_plain) st->poisoned = true;
failed:
    /* A timing or drain error can be an earlier execution fault; poison if sync fails so callers
     * quarantine scratch_out rather than freeing VRAM with unconfirmed in-flight GPU work. */
    if (!is_plain) (void)rt_lt_drain_stream_or_poison(st, false);
    return INFINITY;
}

/* Times one cuBLASLt candidate (or classic cuBLAS when candidate == NULL): 2 warmups + median of 5 GPU events,
 * pruning early when the first timed sample exceeds prune_ms or when deadline expires mid-poll. */
static float rt_lt_measure(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *e, const RtSlot *a,
                           const RtSlot *b, const RtSlot *c_in, void *out, const RtLtHeuristic *candidate,
                           float prune_ms, uint64_t deadline) {
    RtLtKey key = e->key;
    if (!a || !b || a->dtype != key.dtype || b->dtype != key.dtype) return INFINITY;
    const void *cp = (key.acc && c_in) ? (const void *)(uintptr_t)c_in->dev_ptr : out;
    RtSlot out_slot = {.in_use = true, .is_cuda = true, .dtype = key.dtype, .dev_ptr = (CUdeviceptr)(uintptr_t)out,
                       .numel = (int64_t)(key.m - 1) * key.ldc + key.n};
    return rt_lt_time_cand(st, bufs, e, a, b, cp, &out_slot, key.acc ? 1.0f : 0.0f, candidate, st->cublaslt->tune_start,
                           st->cublaslt->tune_stop, RT_LT_TUNE_WARMUPS, RT_LT_TUNE_SAMPLES, 1, prune_ms, deadline,
                           false);
}

/* Re-measures base_cand and win_cand head-to-head; returns true (writing re_win to *win_ms_out) if confirmed faster. */
static bool rt_lt_confirm_win(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *e, const RtSlot *a,
                              const RtSlot *b, const RtSlot *c_in, void *out, const RtLtHeuristic *base_cand,
                              const RtLtHeuristic *win_cand, float base_ms, float win_ms, float ratio,
                              uint64_t deadline, bool check_repeat_vs_win, float *win_ms_out) {
    if (st->poisoned || !isfinite(win_ms) || !isfinite(base_ms) || !(win_ms < base_ms * ratio) ||
        (deadline && !rt_lt_budget_left(deadline)))
        return false;
    float re_base = rt_lt_measure(st, bufs, e, a, b, c_in, out, base_cand, INFINITY, deadline);
    if (st->poisoned || !isfinite(re_base) || (check_repeat_vs_win && !(win_ms < re_base * ratio)) ||
        (deadline && !rt_lt_budget_left(deadline)))
        return false;
    float re_win = rt_lt_measure(st, bufs, e, a, b, c_in, out, win_cand, INFINITY, deadline);
    if (isfinite(re_win) && re_win < fminf(base_ms, re_base) * ratio) {
        if (win_ms_out) *win_ms_out = re_win;
        return true;
    }
    return false;
}

/* Sweeps cuBLASLt algo IDs (tiles/stages/splitK/swizzle) for FP32 beta=1.0 LT_GEMM_ACC or opt-in
 * BF16 (ALIEN_ML_LT_BF16_SWEEP=1) when heuristics miss a faster configuration (explores up to
 * explore_deadline, reserving time up to confirm_deadline so measured winners confirm instead of
 * being discarded on expiry). */
static void rt_lt_algo_sweep(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *e, const RtSlot *a,
                             const RtSlot *b, const RtSlot *c_in, void *out, size_t available,
                             uint64_t explore_deadline, uint64_t confirm_deadline,
                             RtLtHeuristic *best_out, float *best_ms_io) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt->lib || !lt->algo_check || !lt->algo_cfg_set || !isfinite(*best_ms_io)) return;
    if (explore_deadline && !rt_lt_budget_left(explore_deadline)) return;
    typedef cublasStatus_t (*LtGetIdsFn)(RtLtHandle, int, int, int, int, int, int, int, int *, int *);
    typedef cublasStatus_t (*LtAlgoInitFn)(RtLtHandle, int, int, int, int, int, int, int, RtLtAlgo *);
    typedef cublasStatus_t (*LtAlgoCapFn)(const RtLtAlgo *, int, void *, size_t, size_t *);
    LtGetIdsFn get_ids = (LtGetIdsFn)dlsym(lt->lib, "cublasLtMatmulAlgoGetIds");
    LtAlgoInitFn init = (LtAlgoInitFn)dlsym(lt->lib, "cublasLtMatmulAlgoInit");
    LtAlgoCapFn cap = (LtAlgoCapFn)dlsym(lt->lib, "cublasLtMatmulAlgoCapGetAttribute");
    if (!get_ids || !init || !cap) return;
    enum { COMPUTE_32F = 68, R_32F = 0, R_16BF = 14, CAP_SPLITK = 0, CAP_RED = 1, CAP_SWZ = 2,
           CAP_TILES = 6, CAP_STAGES = 13, CFG_TILE = 1, CFG_SPLITK = 2, CFG_RED = 3, CFG_SWZ = 4, CFG_STAGES = 6 };
    const int r_dt = (e->key.dtype == DT_BF16) ? R_16BF : R_32F;
    int ids[64], nids = 0;
    if (get_ids(lt->handle, COMPUTE_32F, R_32F, r_dt, r_dt, r_dt, r_dt, 64, ids, &nids) != CUBLAS_STATUS_SUCCESS)
        return;
    if (nids > 64) nids = 64;
    RtLtHeuristic cand_best = *best_out;
    float best_ms = *best_ms_io;
    bool improved = false;
    for (int ii = 0; ii < nids && !st->poisoned && (!explore_deadline || rt_lt_budget_left(explore_deadline)); ++ii) {
        RtLtAlgo base;
        if (init(lt->handle, COMPUTE_32F, R_32F, r_dt, r_dt, r_dt, r_dt, ids[ii], &base) != CUBLAS_STATUS_SUCCESS)
            continue;
        int tiles[64], stages[64], splitk = 0, swz = 0;
        uint32_t red_mask = 0;
        size_t sz = 0;
        RtLtSweepState sws = {0};
        if (cap(&base, CAP_TILES, tiles, sizeof(tiles), &sz) == CUBLAS_STATUS_SUCCESS) sws.nt = (uint32_t)(sz / sizeof(int));
        if (cap(&base, CAP_STAGES, stages, sizeof(stages), &sz) == CUBLAS_STATUS_SUCCESS) sws.ns = (uint32_t)(sz / sizeof(int));
        (void)cap(&base, CAP_SPLITK, &splitk, sizeof(splitk), &sz);
        (void)cap(&base, CAP_SWZ, &swz, sizeof(swz), &sz);
        (void)cap(&base, CAP_RED, &red_mask, sizeof(red_mask), &sz);
        sws.splitk = (uint32_t)splitk;
        sws.swz = (uint32_t)swz;
        sws.red_mask = red_mask;
        while (!st->poisoned && (!explore_deadline || rt_lt_budget_left(explore_deadline)) &&
               w8a_lt_sweep_init_step((const uint8_t *)tiles, sizeof(tiles), (const uint8_t *)stages, sizeof(stages),
                                      (uint8_t *)&sws, sizeof(sws))) {
            const int ca[5] = {CFG_TILE, CFG_STAGES, CFG_SPLITK, CFG_SWZ, CFG_RED};
            const uint32_t cv[5] = {sws.out_tile, sws.out_stage, sws.out_sk, sws.out_sw, sws.out_r2};
            RtLtAlgo cfg = base;
            RtLtHeuristic chk = {0};
            bool cfg_ok = true;
            for (int ci = 0; cfg_ok && ci < 5; ++ci)
                cfg_ok = lt->algo_cfg_set(&cfg, ca[ci], &cv[ci], sizeof(uint32_t)) == CUBLAS_STATUS_SUCCESS;
            if (!cfg_ok || lt->algo_check(lt->handle, e->op, e->first, e->second, e->out, e->out, &cfg, &chk) !=
                               CUBLAS_STATUS_SUCCESS ||
                chk.state != CUBLAS_STATUS_SUCCESS || chk.workspace_size > available)
                continue;
            chk.algo = cfg;
            float ms = rt_lt_measure(st, bufs, e, a, b, c_in, out, &chk, best_ms * RT_LT_SELECT_PRUNE_RATIO,
                                     explore_deadline);
            if (isfinite(ms) && ms < best_ms) {
                best_ms = ms;
                cand_best = chk;
                improved = true;
            }
        }
    }
    float re_win = 0.0f;
    if (improved &&
        rt_lt_confirm_win(st, bufs, e, a, b, c_in, out, best_out, &cand_best, *best_ms_io, best_ms,
                          RT_LT_ACC_F32_WIN_RATIO, confirm_deadline, false, &re_win)) {
        *best_out = cand_best;
        *best_ms_io = re_win;
    }
}

/* Epilogue prepares leave user slots untouched by using the tail of workspace or a capped temp scratch as D. */
static int rt_lt_select_algo(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *e, const RtSlot *a,
                             const RtSlot *b, const RtSlot *c_in, const RtLtHeuristic *candidates, int first, int count,
                             bool *prefer_classic_out, RtLtHeuristic *override_out, bool *has_override_out) {
    if (prefer_classic_out) *prefer_classic_out = false;
    if (has_override_out) *has_override_out = false;
    RtLtKey key = e->key;
    if (!a || !b || a->dtype != key.dtype || b->dtype != key.dtype) return first;
    if (rt_cuda_capture_state(st) != 0) return first;
    int64_t hs[4] = {0};
    (void)w8a_lt_heur_scan((const uint8_t *)(candidates + first),
                           (int64_t)((size_t)(count - first) * sizeof(RtLtHeuristic)), count - first,
                           RT_LT_WORKSPACE_BYTES, (uint8_t *)hs, sizeof(hs));
    size_t max_ws = (size_t)(uint64_t)hs[2];
    const char *bf16_sw_env = getenv("ALIEN_ML_LT_BF16_SWEEP");
    const char *bud_env = getenv("ALIEN_ML_LT_TUNE_BUDGET_MS");
    int64_t rfl = (prefer_classic_out ? 1 : 0) | (st->cublas.loaded ? 2 : 0) | (st->cu.is_mock ? 4 : 0) |
                  ((override_out && has_override_out) ? 8 : 0) |
                  ((bf16_sw_env && strcmp(bf16_sw_env, "1") == 0) ? 16 : 0) | ((bud_env && bud_env[0]) ? 32 : 0) |
                  (st->deterministic ? 64 : 0);
    RtLtSelReq sreq = {
        rfl, first, count, (int64_t)(uint64_t)rt_lt_tune_scratch_cap(), (int64_t)rt_lt_select_budget_ns(), 0, key};
    RtLtSelPlan sp;
    memset(&sp, 0, sizeof(sp));
    if (!lt_as_select_plan((const uint8_t *)&sreq, (int64_t)sizeof(sreq), (int64_t)(uint64_t)max_ws, (uint8_t *)&sp,
                           (int64_t)sizeof(sp)) ||
        !rt_lt_tune_events(st))
        return first;
    size_t available = (size_t)(uint64_t)sp.available;
    CUdeviceptr scratch_out = 0;
    void *out = NULL;
    if (sp.use_ws_tail) {
        out = (void *)(uintptr_t)(bufs->workspace + available);
    } else {
        if (st->cu.cuMemAlloc_v2(&scratch_out, (size_t)(uint64_t)sp.out_bytes) != CUDA_SUCCESS || !scratch_out)
            return first;
        st->cuda_allocs++;
        st->lt_tune_scratch_allocs++;
        out = (void *)(uintptr_t)scratch_out;
    }
    int chosen = first;
    if (st->cu.aux_forked && st->cu.cuStreamSynchronize) {
        if (st->cu.aux_saved_stream) (void)st->cu.cuStreamSynchronize(st->cu.aux_saved_stream);
        if (st->cu.aux_stream) (void)st->cu.cuStreamSynchronize(st->cu.aux_stream);
    }
    uint64_t t0 = rt_lt_monotonic_ns();
    uint64_t deadline = t0 ? t0 + (uint64_t)sp.budget_ns : 0;
    uint64_t explore_deadline = deadline ? (deadline - (uint64_t)sp.confirm_ns) : 0;
    float baseline = rt_lt_measure(st, bufs, e, a, b, c_in, out, &candidates[first], INFINITY, deadline);
    float best_time = baseline;
    int best = first;
    uint8_t cidxs[RT_LT_PLAIN_CANDIDATES];
    int64_t n_c = w8a_lt_cand_filter((const uint8_t *)candidates, (int64_t)((size_t)count * sizeof(RtLtHeuristic)),
                                     count, first + 1, (int64_t)available, (const uint8_t *)"", 0, cidxs, sizeof(cidxs));
    for (int64_t ci = 0; ci < n_c && !st->poisoned; ++ci) {
        if (explore_deadline && !rt_lt_budget_left(explore_deadline)) break;
        int i = (int)cidxs[ci];
        float prune = isfinite(best_time) ? best_time * RT_LT_SELECT_PRUNE_RATIO : INFINITY;
        float ms = rt_lt_measure(st, bufs, e, a, b, c_in, out, &candidates[i], prune, explore_deadline);
        if (ms < best_time) {
            best = i;
            best_time = ms;
        }
    }
    float chosen_time = baseline;
    if (!st->poisoned && !isfinite(baseline) && isfinite(best_time)) {
        chosen = best;
        chosen_time = best_time;
    } else if (isfinite(baseline) && best != first &&
               rt_lt_confirm_win(st, bufs, e, a, b, c_in, out, &candidates[first], &candidates[best], baseline,
                                 best_time, RT_LT_SELECT_WIN_RATIO, deadline, true, &chosen_time)) {
        chosen = best;
    }
    if (!st->poisoned && sp.try_sweep && isfinite(chosen_time) &&
        (!explore_deadline || rt_lt_budget_left(explore_deadline))) {
        RtLtHeuristic ov = candidates[chosen];
        float ov_ms = chosen_time;
        rt_lt_algo_sweep(st, bufs, e, a, b, c_in, out, available, explore_deadline, deadline, &ov, &ov_ms);
        if (ov_ms < chosen_time) {
            *override_out = ov;
            *has_override_out = true;
            chosen_time = ov_ms;
        }
    }
    if (!st->poisoned && sp.try_classic && isfinite(chosen_time) && (!deadline || rt_lt_budget_left(deadline))) {
        float cl = rt_lt_measure(st, bufs, e, a, b, c_in, out, NULL, chosen_time * RT_LT_SELECT_PRUNE_RATIO, deadline);
        const RtLtHeuristic *lt_win = (has_override_out && *has_override_out) ? override_out : &candidates[chosen];
        if (isfinite(cl) && rt_lt_confirm_win(st, bufs, e, a, b, c_in, out, lt_win, NULL, chosen_time, cl,
                                              RT_LT_SELECT_WIN_RATIO, deadline, false, NULL))
            *prefer_classic_out = true;
    }
    if (scratch_out && !st->poisoned) {
        /* Quarantine scratch_out when session is poisoned (unconfirmed drain may leave GPU work live). */
        st->cu.cuMemFree_v2(scratch_out);
    }
    return chosen;
}

/* A timed-out trial can leave events queued. Keep them with their stream and
 * report BUSY until both previous records complete. */
static RtLtTuneResult rt_lt_plain_events(RtState *st, RtLtStreamBufs *bufs, bool *ready) {
    return rt_lt_ensure_events(st, &bufs->plain_start, &bufs->plain_stop, true, ready);
}

/* Polls a recorded event until it completes (true) or the deadline passes
 * (false). Any other status is a deferred fault and poisons the session. */
static bool rt_lt_wait_event(RtState *st, CUevent event, uint64_t deadline) {
    int r = rt_lt_wait_event_ex(&st->cu, st->cublaslt, event, deadline, false);
    if (r < 0) st->poisoned = true;
    return r > 0;
}

/* Plain candidates write the same output on the same stream: batched 4x for sub-ms shapes (<=5e11 FLOPs)
 * and ultra-lean 1+1 for large/frontier shapes (>5e11 FLOPs) to keep Blackwell TDP boost clocks cool. */
static float rt_lt_measure_plain(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *e,
                                 const RtSlot *a, const RtSlot *b, const RtSlot *out,
                                 const RtLtHeuristic *candidate, uint64_t deadline) {
    RtLtPlainCfg pcfg = {0};
    (void)lt_as_plain_tune_cfg(e->key.m, e->key.n, e->key.k, 0, (uint8_t *)&pcfg, (int64_t)sizeof(pcfg));
    int reps = pcfg.batch_reps > 0 ? (int)pcfg.batch_reps : 1;
    int ns = pcfg.n_samples > 0 ? (int)pcfg.n_samples : 1;
    return rt_lt_time_cand(st, bufs, e, a, b, (const void *)(uintptr_t)out->dev_ptr, out, 0.0f, candidate,
                           bufs->plain_start, bufs->plain_stop, 1, ns, reps, INFINITY, deadline, true);
}

/* Times the remaining Lt heuristics against the current best while a whole
 * trial (cost_ns) still fits before the deadline, confirming any replacement
 * head-to-head against heuristic #0 so a cold first sample never mispicks. */
static void rt_lt_search_plain(RtState *st, RtLtStreamBufs *bufs, RtLtEntry *e, const RtSlot *a,
                               const RtSlot *b, const RtSlot *out, const RtLtHeuristic *top,
                               float *best, uint64_t cost_ns, uint64_t deadline) {
    struct RtCublasLt *lt = st->cublaslt;
    RtLtHeuristic candidates[RT_LT_PLAIN_CANDIDATES];
    int count = 0;
    if (!rt_lt_budget_left(deadline) ||
        rt_lt_heuristics(lt, e, candidates, RT_LT_PLAIN_CANDIDATES, &count) != CUBLAS_STATUS_SUCCESS) return;
    int best_idx = -1;
    float best_ms = *best;
    uint8_t cidxs[RT_LT_PLAIN_CANDIDATES];
    int64_t n_c = w8a_lt_cand_filter((const uint8_t *)candidates, sizeof(candidates), count, 0, RT_LT_WORKSPACE_BYTES,
                                     (const uint8_t *)&top->algo, sizeof(top->algo), cidxs, sizeof(cidxs));
    for (int64_t ci = 0; ci < n_c && !st->poisoned && rt_lt_budget_left(deadline); ++ci) {
        int i = (int)cidxs[ci];
        uint64_t now = rt_lt_monotonic_ns();
        if (!now || now + cost_ns >= deadline) break; /* Never abandon a trial mid-flight. */
        float ms = rt_lt_measure_plain(st, bufs, e, a, b, out, &candidates[i], deadline);
        if (ms < best_ms * 0.996f) {
            best_ms = ms;
            best_idx = i;
        }
    }
    if (best_idx >= 0 && !st->poisoned && rt_lt_budget_left(deadline)) {
        float re_top = rt_lt_measure_plain(st, bufs, e, a, b, out, top, deadline);
        float re_win = (!st->poisoned && rt_lt_budget_left(deadline))
            ? rt_lt_measure_plain(st, bufs, e, a, b, out, &candidates[best_idx], deadline)
            : INFINITY;
        float top_ref = isfinite(re_top) ? fminf(*best, re_top) : *best;
        if (!st->poisoned && isfinite(re_win) && re_win < top_ref * 0.996f) {
            *best = re_win;
            e->algo = candidates[best_idx].algo;
            e->workspace_size = candidates[best_idx].workspace_size;
        } else if (isfinite(re_top) && re_top < *best) {
            *best = re_top;
        }
    }
}

/* Wide or long-reuse workloads keep heuristic #0; only frequently reused
 * exact shapes earn one bounded empirical search, always including classic
 * cuBLAS. Earlier queued work drains first so it cannot eat the budget. */
static RtLtTuneResult rt_lt_tune_plain(RtState *st, RtLtStreamBufs *bufs, RtLtEntry *e,
                                       const RtSlot *a, const RtSlot *b, const RtSlot *out) {
    if (st->deterministic) return RT_LT_TUNE_SETTLED;
    struct RtCublasLt *lt = st->cublaslt;
    RtLtKey key = e->key;
    int64_t is_bw =
        (key.dtype == DT_BF16 && lt_as_sm_ge_100((const uint8_t *)st->sm_arch, (int64_t)strlen(st->sm_arch)) != 0) ? 1
                                                                                                                   : 0;
    int64_t pflags = is_bw | (key.tf32 ? 2 : 0) | (st->cublas.cublasGemmEx ? 4 : 0);
    RtLtPlainCfg pcfg;
    memset(&pcfg, 0, sizeof(pcfg));
    if (!lt->event_query || !lt_as_plain_tune_cfg(key.m, key.n, key.k, pflags, (uint8_t *)&pcfg, (int64_t)sizeof(pcfg)))
        return RT_LT_TUNE_SETTLED;
    bool ready;
    RtLtTuneResult events = rt_lt_plain_events(st, bufs, &ready);
    if (!ready) return events;
    uint64_t drain = rt_lt_monotonic_ns();
    if (!drain) return RT_LT_TUNE_SETTLED;
    if (st->cu.cuEventRecord(bufs->plain_start, st->cu.stream) != CUDA_SUCCESS) {
        st->poisoned = true;
        return RT_LT_TUNE_SETTLED;
    }
    if (!rt_lt_wait_event(st, bufs->plain_start, drain + RT_LT_PLAIN_DRAIN_NS)) return RT_LT_TUNE_RETRY;
    uint64_t start = rt_lt_monotonic_ns();
    if (!start) return RT_LT_TUNE_SETTLED;
    RtLtHeuristic top = {.algo = e->algo, .workspace_size = e->workspace_size};
    float best = rt_lt_measure_plain(st, bufs, e, a, b, out, &top, start + RT_LT_PLAIN_MAX_BUDGET_NS);
    uint64_t now = rt_lt_monotonic_ns();
    if (st->poisoned || !isfinite(best) || now <= start) return RT_LT_TUNE_RETRY;
    uint64_t cost = now - start;
    uint64_t deadline = start + (uint64_t)lt_as_plain_budget_ns((int64_t)cost);
    float classic = pcfg.skip_classic ? INFINITY : rt_lt_measure_plain(st, bufs, e, a, b, out, NULL, deadline);
    if (st->poisoned) return RT_LT_TUNE_SETTLED;
    rt_lt_search_plain(st, bufs, e, a, b, out, &top, &best, cost, deadline);
    if (!st->poisoned) e->prefer_classic = classic < best * 0.995f;
    return RT_LT_TUNE_SETTLED;
}

/* The main heuristic list may be entirely split-K. Query again at limit 0 so
 * additional captures can still use Lt after the last workspace is leased. */
static void rt_lt_cache_no_workspace(struct RtCublasLt *lt, RtLtEntry *e,
                                     const RtLtHeuristic *results, int first, int count) {
    int64_t hs[4] = {0};
    if (count > first &&
        w8a_lt_heur_scan((const uint8_t *)(results + first), (int64_t)((size_t)(count - first) * sizeof(RtLtHeuristic)),
                         count - first, RT_LT_WORKSPACE_BYTES, (uint8_t *)hs, sizeof(hs)) >= 0 &&
        hs[1] >= 0) {
        e->no_workspace_algo = results[first + (int)hs[1]].algo;
        e->has_no_workspace_algo = true;
        return;
    }
    RtLtHeuristic candidate;
    int n = 0;
    if (lt->heuristic(lt->handle, e->op, e->first, e->second, e->out, e->out,
                      lt->no_workspace_pref, 1, &candidate, &n) == CUBLAS_STATUS_SUCCESS &&
        n == 1 && candidate.state == CUBLAS_STATUS_SUCCESS && !candidate.workspace_size) {
        e->no_workspace_algo = candidate.algo;
        e->has_no_workspace_algo = true;
    }
}

/* Creates the matmul descriptor and the layouts of a fresh entry for key (packed defaults applied).
 * Host-only: no heuristic query and no device work. */
static cublasStatus_t rt_lt_entry_descs(struct RtCublasLt *lt, RtLtEntry *fresh, RtLtKey key,
                                        RtSlot *bias, RtSlot *aux, int64_t aux_ld) {
    RtLtDescGeom g = {0};
    (void)lt_as_desc_geom((const uint8_t *)&key, (int64_t)sizeof(key), (uint8_t *)&g, (int64_t)sizeof(g));
    RtLtDescAttr attrs[6];
    RtLtDescLay lays[4];
    int64_t pk = w8a_lt_desc_attr_plan((const uint8_t *)&g, sizeof(g), key.ldb, (bias ? 1 : 0) | (aux ? 2 : 0),
                                       bias ? (int64_t)bias->dev_ptr : 0, aux ? (int64_t)aux->dev_ptr : 0, aux_ld,
                                       (uint8_t *)attrs, sizeof(attrs), (uint8_t *)lays, sizeof(lays));
    RtLtLayout *lptrs[4] = {&fresh->first, &fresh->second, &fresh->out, &fresh->transpose_input};
    return rt_lt_apply_desc_plan(lt, (cublasComputeType_t)g.compute, &fresh->op, attrs, pk & 255, lays,
                                 (pk >> 8) & 255, lptrs, 0u);
}

/* Shared heuristic scan + optional empirical autotune + commit into entry e. Returns 1 ok, 0 no valid, -1 poisoned. */
static int rt_lt_select_and_commit(RtState *st, const RtLtStreamBufs *bufs, RtLtEntry *e, const RtSlot *a,
                                   const RtSlot *b, const RtSlot *c_in, const RtLtHeuristic *cands, int count,
                                   bool do_select, bool mark_done) {
    int64_t hs[4] = {0};
    int first = (int)w8a_lt_heur_scan((const uint8_t *)cands, (int64_t)((size_t)count * sizeof(RtLtHeuristic)), count,
                                     RT_LT_WORKSPACE_BYTES, (uint8_t *)hs, sizeof(hs));
    if (first < 0) return 0;
    bool pref_classic = false, has_ov = false;
    RtLtHeuristic ov = {0};
    int best = do_select ? rt_lt_select_algo(st, bufs, e, a, b, c_in, cands, first, count, &pref_classic, &ov, &has_ov)
                         : first;
    if (st->poisoned) return -1;
    const RtLtHeuristic *win = has_ov ? &ov : &cands[best];
    (void)w8a_lt_entry_commit_algo((uint8_t *)e, sizeof(*e), (const uint8_t *)&cands[first], sizeof(RtLtHeuristic),
                                   (const uint8_t *)win, sizeof(RtLtHeuristic),
                                   (pref_classic ? 1 : 0) | (mark_done ? 2 : 0));
    rt_lt_cache_no_workspace(st->cublaslt, e, cands, first, count);
    return 1;
}

static bool rt_lt_entry_prepare_acc(RtState *st, const RtLtStreamBufs *bufs, RtLtEntry *e, RtLtKey key,
                                    const RtSlot *a, const RtSlot *b, const RtSlot *c_in, const RtSlot *plain_out,
                                    RtSlot *bias, RtSlot *aux, int64_t aux_ld,
                                    char *errcode, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt->handle) return rt_op_errf(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "cuBLASLt is unavailable on this driver");
    key = rt_lt_packed_defaults(key);
    RtLtEntry fresh = {.key = key};
    uint32_t epilogue = rt_lt_native_epilogue(key.ep);
    cublasStatus_t status = rt_lt_entry_descs(lt, &fresh, key, bias, aux, aux_ld);
    if (status != CUBLAS_STATUS_SUCCESS) {
        rt_lt_entry_destroy(lt, &fresh);
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "cuBLASLt descriptor setup failed: status=%d", status);
    }
    /* CR12-W2: plain GEMMs take the best heuristic (a few when FP32 reductions may drop some); epilogue and
     * LT_GEMM_ACC prepares query up to 64 candidates (pref16 + pref for 16-bit, pref for strict f32) and
     * autotune empirically. */
    RtLtHeuristic candidates[RT_LT_PLAIN_CANDIDATES];
    int count = 0;
    int64_t hp[4] = {0};
    (void)w8a_lt_heur_query_plan((const uint8_t *)&key, sizeof(key),
                                 (rt_gemm_fp32_reduction() ? 1 : 0) | (plain_out ? 8 : 0), RT_LT_PLAIN_CANDIDATES,
                                 (uint8_t *)hp, sizeof(hp));
    status = rt_lt_heuristics(lt, &fresh, candidates, (int)hp[3], &count);
    if (status == CUBLAS_STATUS_SUCCESS &&
        rt_lt_select_and_commit(st, bufs, &fresh, a, b, c_in, candidates, count, plain_out == NULL,
                                plain_out == NULL) > 0) {
        rt_lt_entry_destroy(lt, e);
        *e = fresh;
        return true;
    }
    rt_lt_entry_destroy(lt, &fresh);
    if (st->poisoned) return rt_op_errf(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "CUDA synchronization failed while tuning cuBLASLt");
    return rt_op_errf(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "no cuBLASLt heuristic for %dx%dx%d, transposes %d%d, dtype %d, epilogue %u (status=%d)", key.m, key.n, key.k, key.ta, key.tb, key.dtype, epilogue, status);
}

static bool rt_lt_entry_prepare_ex(RtState *st, const RtLtStreamBufs *bufs, RtLtEntry *e, RtLtKey key,
                                   const RtSlot *a, const RtSlot *b, const RtSlot *plain_out,
                                   RtSlot *bias, RtSlot *aux, int64_t aux_ld,
                                   char *errcode, char *errbuf, size_t errsz) {
    return rt_lt_entry_prepare_acc(st, bufs, e, key, a, b, NULL, plain_out, bias, aux, aux_ld, errcode, errbuf, errsz);
}

/* Promotes a cold heuristic-only cuBLASLt entry to an empirically autotuned algorithm once it becomes hot
 * within RT_LT_HOT_WINDOW (hot_calls >= ALIEN_ML_LT_TUNE_MIN_HITS), during PLAN_RUN warmup,
 * on CGRAPH_BEGIN pre-capture promotion, or on explicit LT_GEMM_PREPARE. */
static bool rt_lt_maybe_tune_hot(RtState *st, const RtLtStreamBufs *bufs, RtLtEntry *hit, bool force,
                                 const RtSlot *a, const RtSlot *b, const RtSlot *c_in, RtSlot *bias, RtSlot *aux,
                                 char *errcode, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st ? st->cublaslt : NULL;
    if (!hit || hit->tune_done || !bufs || !lt || !lt->handle) return true;
    int64_t hfl = (st->cu.is_capturing ? 1 : 0) | (st->deterministic ? 2 : 0) |
                  (rt_sym_gemm_no_stall_cache(st) ? 4 : 0) | (force ? 8 : 0) | (st->plan_warmup_dry ? 16 : 0);
    if (!w8a_lt_hot_tune_step((uint8_t *)hit, sizeof(*hit), (int64_t)lt->clock, (int64_t)rt_lt_tune_min_hits(st), hfl))
        return true;
    if (rt_lt_bind_aux(lt, hit->op, bias, aux) != CUBLAS_STATUS_SUCCESS) return true;
    RtLtHeuristic candidates[RT_LT_PLAIN_CANDIDATES];
    int count = 0;
    if (rt_lt_heuristics(lt, hit, candidates, RT_LT_PLAIN_CANDIDATES, &count) != CUBLAS_STATUS_SUCCESS) return true;
    if (rt_lt_select_and_commit(st, bufs, hit, a, b, c_in, candidates, count, true, true) < 0)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_SESSION_POISONED",
                          "CUDA synchronization failed while tuning cuBLASLt");
    return true;
}

static bool rt_lt_key_equal(RtLtKey a, RtLtKey b) {
    return lt_as_key_eq((const uint8_t *)&a, (int64_t)sizeof(a), (const uint8_t *)&b, (int64_t)sizeof(b)) != 0;
}

static RtLtEntry *rt_lt_find_entry_ht(RtLtEntry *entries, uint16_t *ht, size_t ht_bytes, int ht_mask, int count,
                                      int capacity, RtLtKey key, RtLtEntry **oldest) {
    RtLtCacheMeta meta = {(int64_t)sizeof(RtLtEntry), (int64_t)offsetof(RtLtEntry, used),
                          (int64_t)offsetof(RtLtEntry, key), count, capacity, ht_mask, 0, 0, key};
    int64_t idx = lt_as_cache_lookup((const uint8_t *)entries, (int64_t)((size_t)capacity * sizeof(RtLtEntry)),
                                     (uint8_t *)ht, (int64_t)ht_bytes, (uint8_t *)&meta, (int64_t)sizeof(meta));
    if (idx < 0 || idx >= capacity) {
        *oldest = &entries[0];
        return NULL;
    }
    if (meta.is_hit) return &entries[idx];
    *oldest = &entries[idx];
    return NULL;
}

static RtLtEntry *rt_lt_cache_lookup(struct RtCublasLt *lt, RtLtKey key, RtLtEntry **oldest) {
    return rt_lt_find_entry_ht(lt->entries, lt->entries_ht, sizeof(lt->entries_ht), 511, RT_LT_CACHE_SIZE,
                               RT_LT_CACHE_SIZE, key, oldest);
}

static RtLtEntry *rt_lt_plain_lookup(struct RtCublasLt *lt, RtLtKey key, RtLtEntry **oldest) {
    return rt_lt_find_entry_ht(lt->plain_entries, lt->plain_ht, sizeof(lt->plain_ht), 1023, lt->n_plain_entries,
                               RT_LT_PLAIN_CACHE_SIZE, key, oldest);
}

static RtLtEpilogue rt_lt_parse_epilogue_ex(const char *name, int *tf32_out) {
    *tf32_out = 0;
    if (!name) return (RtLtEpilogue)0;
    int64_t r = lt_as_parse_epilogue((const uint8_t *)name, (int64_t)strlen(name));
    if (r == 0) return (RtLtEpilogue)0;
    *tf32_out = (int)((r >> 24) & 1);
    return (RtLtEpilogue)(r & 0xFFFFFF);
}

static bool rt_lt_slot_fits(const RtSlot *s, RtDtype dtype, int64_t elems) {
    /* Every slot holds the base of a CUDA allocation. Check the alignment
     * used by the heuristic preferences so it also holds on cache hits. */
    return s && s->is_cuda && s->dtype == dtype && s->numel >= elems &&
           s->dev_ptr && s->dev_ptr % 256 == 0;
}

/* Slots become reusable only after graph exec teardown and its replay drain.
 * Pops directly from the O(1) reclaimable_gids stack (zero full-table graph scans). */
static CUdeviceptr rt_lt_recycle_workspace(RtState *st) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt) return 0;
    return (CUdeviceptr)(uint64_t)w8a_lt_recycle_ws((uint8_t *)&lt->lease, sizeof(lt->lease),
                                                    (const uint8_t *)st->cgraphs, sizeof(st->cgraphs), rt_lt_cg_meta());
}

static uint64_t rt_lt_graph_ws_recycled(const RtState *st) {
    return (st && st->cublaslt) ? st->cublaslt->lease.graph_ws_recycled : 0;
}

static CUdeviceptr rt_lt_alloc_workspace(RtState *st) {
    CUdeviceptr ptr = 0;
    if (st->cu.cuMemAlloc_v2(&ptr, RT_LT_WORKSPACE_BYTES) != CUDA_SUCCESS) return 0;
    st->cuda_allocs++;
    return ptr;
}

static int rt_lt_total_graph_ws(const RtState *st) {
    const struct RtCublasLt *lt = st->cublaslt;
    return lt ? (lt->n_spare_graph_ws + lt->lease.live_graph_ws_total) : 0;
}

static void rt_lt_fill_spare_ws(RtState *st, int target, int max_tot) {
    struct RtCublasLt *lt = st->cublaslt;
    while (lt->n_spare_graph_ws < target) {
        CUdeviceptr ptr = rt_lt_recycle_workspace(st);
        if (!ptr && rt_lt_total_graph_ws(st) < max_tot) ptr = rt_lt_alloc_workspace(st);
        if (!ptr || lt->n_spare_graph_ws >= max_tot) break;
        lt->lease.spare_graph_ws[lt->n_spare_graph_ws++] = ptr;
    }
}

/* Bank a bounded set of workspaces before capture so several graphs may be
 * captured consecutively. During capture one can only claim or recycle. */
static void rt_lt_warm_graph_workspace(RtState *st) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt || (!st->plan_warmup_dry && !st->cu.is_capturing && !lt->reap_pending &&
                lt->n_spare_graph_ws >= RT_LT_GRAPH_RESERVES))
        return;
    int64_t fl = (lt->reap_pending ? 2 : 0) | (st->plan_warmup_dry ? 4 : 0) | (st->cu.is_capturing ? 8 : 0) |
                 ((lt->handle || st->cublas.cublasSetWorkspace_v2) ? 16 : 0);
    int64_t wp = w8a_lt_warm_ws_plan(lt->n_spare_graph_ws, lt->lease.live_graph_ws_total, 0, fl);
    if (wp == 0) return;
    if (wp & (INT64_C(1) << 32)) {
        if (!lt->plan_ws) lt->plan_ws = rt_lt_alloc_workspace(st);
        return;
    }
    rt_lt_fill_spare_ws(st, (int)(wp & 65535), (int)((wp >> 16) & 65535));
}

static int rt_streams_capture_count(const RtState *st); /* rt_cuda_streams.h */

/* Pops one dead-graph transpose scratch >= bytes in strictly O(1) via size-bucket bitmask
 * (bucket b = floor(log2(max_sc))). On a size miss across any number of dead graphs, exits
 * immediately in O(1) with zero scan over the dead-graph pool. */
static RtLtScratch *rt_lt_pop_reclaimable_transpose(RtState *st, size_t bytes) {
    struct RtCublasLt *lt = st ? st->cublaslt : NULL;
    if (!lt || lt->tbkt.tbkt_mask == 0) return NULL;
    int64_t cg_meta = rt_lt_cg_meta();
    for (;;) {
        int gid = (int)lt_as_tbkt_pick_gid((uint8_t *)&lt->tbkt, (int64_t)sizeof(lt->tbkt),
                                            (const uint8_t *)st->cgraphs, (int64_t)sizeof(st->cgraphs),
                                            (int64_t)(uint64_t)bytes, cg_meta);
        if (gid <= 0) return NULL;
        rt_lt_sync_gid_sc_bytes(lt, gid);
        uint64_t ex[3] = {0, 0, 0};
        (void)w8a_lt_extract_gid_sc((uint8_t *)&lt->lease, sizeof(lt->lease), gid, (int64_t)(uint64_t)bytes,
                                    (uint8_t *)ex, sizeof(ex));
        if (ex[2] > 0 && ex[1] > 0) rt_lt_tbkt_push(lt, gid, (size_t)ex[1], (int)ex[2]);
        if (ex[0]) return (RtLtScratch *)(uintptr_t)ex[0];
    }
}

static bool rt_lt_prepare_graph_transposes(RtState *st, size_t bytes, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt || bytes == 0) return true;
    rt_lt_sync_spare_sc_bytes(lt);
    uint8_t targets[RT_LT_MAX_GRAPH_STREAMS];
    int64_t nf = w8a_lt_prepare_sc_plan((uint8_t *)&lt->lease, sizeof(lt->lease), (int64_t)(uint64_t)bytes,
                                        rt_streams_capture_count(st), targets, sizeof(targets));
    for (int64_t i = 0; i < nf; ++i) {
        int s = (int)targets[i];
        /* O(1) size-bucketed recycling from dead-graph pool (zero table scan on miss). */
        RtLtScratch *sc = rt_lt_pop_reclaimable_transpose(st, bytes);
        if (sc) {
            /* Dead graph's scratch and unclaimed spare_transpose[s] are unreferenced by any live graph. */
            rt_lt_free_scratch(st, sc->previous);
            sc->previous = NULL;
            rt_lt_free_scratch(st, lt->spare_transpose[s].scratch);
            lt->spare_transpose[s].scratch = sc;
        } else {
            if (!rt_lt_prepare_transpose(st, &lt->spare_transpose[s], bytes, errbuf, errsz)) return false;
            if (lt->spare_transpose[s].scratch && lt->spare_transpose[s].scratch->previous) {
                rt_lt_free_scratch(st, lt->spare_transpose[s].scratch->previous);
                lt->spare_transpose[s].scratch->previous = NULL;
            }
        }
        lt->lease.spare_sc_bytes[s] =
            lt->spare_transpose[s].scratch ? (uint64_t)lt->spare_transpose[s].scratch->bytes : 0u;
    }
    return true;
}

/* Lazily provision spare graph workspaces (and any prepared transpose scratch)
 * right before CGRAPH_BEGIN enters capture: 1 spare for single-stream capture,
 * or 1 per live capture stream when multiple streams exist, so concurrent
 * branches in one graph each receive a disjoint private workspace and scratch
 * without bloating eager sessions beyond RT_LT_GRAPH_RESERVES (4 x 32 MiB). */
static void rt_lt_ensure_cgraph_workspace(RtState *st) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt) return;
    int64_t fl = 1 | (st->cu.is_capturing ? 8 : 0) | ((lt->handle || st->cublas.cublasSetWorkspace_v2) ? 16 : 0);
    int64_t wp = w8a_lt_warm_ws_plan(lt->n_spare_graph_ws, lt->lease.live_graph_ws_total, rt_streams_capture_count(st), fl);
    if (wp == 0) return;
    if (lt->reap_pending) rt_cublaslt_reap_retired(st);
    rt_lt_fill_spare_ws(st, (int)(wp & 65535), (int)((wp >> 16) & 65535));
    if (lt->n_spare_graph_ws > RT_LT_GRAPH_RESERVES) lt->reap_pending = true;
    if (lt->lease.max_transpose_bytes > 0) {
        char eb[128] = {0};
        (void)rt_lt_prepare_graph_transposes(st, (size_t)lt->lease.max_transpose_bytes, eb, sizeof(eb));
    }
}

/* Computes 256-byte-aligned scratch slices for A, B, optional bias, and optional acc C_in of a forward cuBLASLt entry,
 * capping A+B+bias and C_in independently at rt_lt_tune_scratch_cap() (default 128 MiB each, matching D's cap). */
static bool rt_lt_cgraph_scratch_layout(RtLtKey key, size_t *a_bytes_out, size_t *b_bytes_out,
                                        size_t *bias_bytes_out, size_t *c_bytes_out, size_t *total_out,
                                        int64_t *a_elems_out, int64_t *b_elems_out, int64_t *c_elems_out) {
    RtLtCgScratch cs;
    memset(&cs, 0, sizeof(cs));
    if (!lt_as_cgraph_scratch_layout((const uint8_t *)&key, (int64_t)sizeof(key),
                                     (int64_t)(uint64_t)rt_lt_tune_scratch_cap(), (uint8_t *)&cs, (int64_t)sizeof(cs)))
        return false;
    *a_bytes_out = (size_t)(uint64_t)cs.a_bytes;
    *b_bytes_out = (size_t)(uint64_t)cs.b_bytes;
    *bias_bytes_out = (size_t)(uint64_t)cs.bias_bytes;
    *c_bytes_out = (size_t)(uint64_t)cs.c_bytes;
    *total_out = (size_t)(uint64_t)cs.total;
    *a_elems_out = cs.a_elems;
    *b_elems_out = cs.b_elems;
    *c_elems_out = cs.c_elems;
    return true;
}

static inline RtSlot rt_lt_tmp_slot(bool in_use, RtDtype dt, CUdeviceptr ptr, int64_t nel, size_t nb) {
    return (RtSlot){.in_use = in_use, .is_cuda = true, .dtype = dt, .dev_ptr = ptr, .numel = nel, .nbytes = nb, .alloc_bytes = nb};
}

    /* Pre-tunes recently-hit untuned cuBLASLt forward entries before CUDA Graph capture begins, using
 * bounded temporary zeroed scratch buffers (<= 128 MiB A+B+bias plus <= 128 MiB C_in when acc=1) so
 * one eager warmup + CGRAPH_BEGIN captures the empirically tuned algorithm without touching live user
 * tensors. Returns false only if poisoned. */
static bool rt_cublaslt_tune_pending_for_cgraph(RtState *st) {
    if (!st || !st->is_cuda || st->cu.is_mock || st->cu.is_capturing || st->poisoned)
        return !st || !st->poisoned;
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt || !lt->handle || rt_sym_gemm_no_stall_cache(st)) return true;
    uint16_t raw_pend[RT_LT_CACHE_SIZE];
    int64_t nr = w8a_lt_cgraph_collect_pending((const uint8_t *)lt->entries, sizeof(lt->entries), (int64_t)lt->clock,
                                               st->deterministic ? 1 : 0, (uint8_t *)raw_pend, sizeof(raw_pend));
    if (st->deterministic) {
        if (nr != 0) rt_lt_warm_graph_workspace(st);
        return true;
    }
    int pending[RT_LT_CACHE_SIZE], n_pending = 0;
    size_t max_scratch = 0;
    for (int64_t p = 0; p < nr; ++p) {
        size_t ab = 0, bb = 0, bib = 0, cb = 0, tot = 0;
        int64_t ae = 0, be = 0, ce = 0;
        if (!rt_lt_cgraph_scratch_layout(lt->entries[raw_pend[p]].key, &ab, &bb, &bib, &cb, &tot, &ae, &be, &ce))
            continue;
        pending[n_pending++] = (int)raw_pend[p];
        if (tot > max_scratch) max_scratch = tot;
    }
    if (n_pending == 0 || max_scratch == 0) return true;
    char eb[256] = {0};
    RtLtStreamBufs *bufs = rt_lt_stream_bufs(st, eb, sizeof(eb));
    if (!bufs) return true;
    CUdeviceptr ab_scratch = 0;
    if (st->cu.cuMemAlloc_v2(&ab_scratch, max_scratch) != CUDA_SUCCESS || !ab_scratch) return true;
    st->cuda_allocs++;
    st->lt_tune_scratch_allocs++;
    if (st->cu.cuMemsetD8Async &&
        st->cu.cuMemsetD8Async(ab_scratch, 0, max_scratch, st->cu.stream) != CUDA_SUCCESS) {
        st->cu.cuMemFree_v2(ab_scratch);
        return !st->poisoned;
    }
    for (int p = 0; p < n_pending && !st->poisoned; ++p) {
        RtLtEntry *e = &lt->entries[pending[p]];
        size_t ab = 0, bb = 0, bib = 0, cb = 0, tot = 0;
        int64_t ae = 0, be = 0, ce = 0;
        if (!rt_lt_cgraph_scratch_layout(e->key, &ab, &bb, &bib, &cb, &tot, &ae, &be, &ce)) continue;
        RtSlot sa = rt_lt_tmp_slot(true, e->key.dtype, ab_scratch, ae, ab);
        RtSlot sb = rt_lt_tmp_slot(true, e->key.dtype, ab_scratch + ab, be, bb);
        RtSlot sbias = rt_lt_tmp_slot(bib > 0, e->key.dtype, ab_scratch + ab + bb, e->key.n, bib);
        RtSlot sc = rt_lt_tmp_slot(cb > 0, e->key.dtype, ab_scratch + ab + bb + bib, ce, cb);
        (void)rt_lt_maybe_tune_hot(st, bufs, e, true, &sa, &sb, cb > 0 ? &sc : NULL, bib > 0 ? &sbias : NULL, NULL,
                                   NULL, NULL, 0);
        if (!st->poisoned && (e->workspace_size || e->prefer_classic)) rt_lt_warm_graph_workspace(st);
    }
    if (!st->poisoned) (void)rt_cuda_sync(st);
    st->cu.cuMemFree_v2(ab_scratch);
    return !st->poisoned;
}

/* PLAN_RUN graph launches are synchronized before the daemon accepts another
 * request. Public graphs can overlap each other, eager launches, and sibling
 * capture streams inside the same graph, so leases are keyed by (gid, stream). */
static CUdeviceptr rt_lt_claim_graph_workspace(RtState *st) {
    struct RtCublasLt *lt = st->cublaslt;
    if (st->plan_own_capture) return lt->plan_ws;
    int64_t n_sp = lt->n_spare_graph_ws;
    CUdeviceptr ws = (CUdeviceptr)(uint64_t)w8a_lt_claim_graph_ws(
        (uint8_t *)&lt->lease, sizeof(lt->lease), (const uint8_t *)st->cgraphs, sizeof(st->cgraphs),
        st->cu.capturing_gid, (int64_t)(uintptr_t)st->cu.stream, rt_lt_cg_meta(), (uint8_t *)&n_sp, sizeof(n_sp));
    lt->n_spare_graph_ws = (int)n_sp;
    return ws;
}

/* The classic fallback may share a lease with preceding Lt nodes on this graph. */
static CUdeviceptr rt_cublaslt_classic_graph_workspace(RtState *st) {
    _Static_assert(RT_LT_WORKSPACE_BYTES >= RT_CUBLAS_WORKSPACE_BYTES, "classic workspace fits Lt lease");
    if (!st->cublaslt || !st->cublas.cublasSetWorkspace_v2 ||
        !rt_cublas_stream_workspace(&st->cublas, st->cu.stream)) return 0;
    return rt_lt_claim_graph_workspace(st);
}

/* Lease transpose scratch independently of eager work AND per (gid, capture_stream)
 * so concurrent capture branches in one graph never alias transpose buffers. Larger
 * generations may join the lease, while captured transforms keep their original address. */
static RtLtScratch *rt_lt_claim_graph_transpose(RtState *st, size_t bytes) {
    struct RtCublasLt *lt = st->cublaslt;
    if (st->plan_own_capture) {
        RtLtScratch *p = lt->plan_transpose.scratch;
        return (p && p->bytes >= bytes) ? p : NULL;
    }
    int gid = st->cu.capturing_gid;
    if (gid > 0 && gid < RT_MAX_CGRAPHS) rt_lt_sync_gid_sc_bytes(lt, gid);
    rt_lt_sync_spare_sc_bytes(lt);
    int64_t io[6] = {gid, (int64_t)(uintptr_t)st->cu.stream, (int64_t)(uint64_t)bytes, 0, 0, 0};
    int64_t rc = w8a_lt_claim_graph_sc((uint8_t *)&lt->lease, sizeof(lt->lease), (const uint8_t *)st->cgraphs,
                                       sizeof(st->cgraphs), (uint8_t *)lt->spare_transpose, sizeof(lt->spare_transpose),
                                       rt_lt_cg_meta(), (uint8_t *)io, sizeof(io));
    if (rc == 0) {
        RtLtScratch *fresh = rt_lt_pop_reclaimable_transpose(st, bytes);
        if (!fresh) return NULL;
        io[3] = (int64_t)(uintptr_t)fresh;
        io[4] = (int64_t)(uint64_t)fresh->bytes;
        rc = w8a_lt_claim_graph_sc((uint8_t *)&lt->lease, sizeof(lt->lease), (const uint8_t *)st->cgraphs,
                                   sizeof(st->cgraphs), (uint8_t *)lt->spare_transpose, sizeof(lt->spare_transpose),
                                   rt_lt_cg_meta(), (uint8_t *)io, sizeof(io));
    }
    if (rc == 1) return (RtLtScratch *)(uintptr_t)io[3];
    if (rc == 2) {
        RtLtScratch *fresh = (RtLtScratch *)(uintptr_t)io[3], *held = (RtLtScratch *)(uintptr_t)io[5];
        RtLtScratch *last = fresh;
        while (last->previous) last = last->previous;
        last->previous = held;
        return fresh;
    }
    if (rc == -2 && io[3]) rt_lt_free_scratch(st, (RtLtScratch *)(uintptr_t)io[3]);
    return NULL;
}

/* Use private storage for all captured Lt matmuls (including plan epilogues),
 * not the eager stream's workspace. Public graphs can replay on other streams. */
static cublasStatus_t rt_lt_matmul_ex(RtState *st, const RtLtStreamBufs *eager, const RtLtEntry *e,
                                      const void *first, const RtSlot *a, const void *c_in, void *out,
                                      float beta, const RtLtAlgo *algo, size_t bytes) {
    RtLtStreamBufs lease = {0};
    if (bytes && st->cu.is_capturing) {
        lease.workspace = rt_lt_claim_graph_workspace(st);
        if (!lease.workspace) {
            if (!e->has_no_workspace_algo) return (cublasStatus_t)15; /* CUBLAS_STATUS_NOT_SUPPORTED */
            algo = &e->no_workspace_algo;
            bytes = 0;
        }
    } else if (bytes) {
        if (!eager) return (cublasStatus_t)15;
        lease.workspace = eager->workspace;
        rt_lt_warm_graph_workspace(st);
    }
    return rt_lt_matmul_raw_ex(st, &lease, e, first, a, c_in, out, beta, algo, bytes);
}

static cublasStatus_t rt_lt_matmul(RtState *st, const RtLtStreamBufs *eager, const RtLtEntry *e,
                                   const void *first, const RtSlot *a, void *out,
                                   const RtLtAlgo *algo, size_t bytes) {
    return rt_lt_matmul_ex(st, eager, e, first, a, out, out, 0.0f, algo, bytes);
}

/* Dispatch a prepared plain GEMM. Failure must not trigger a second launch. */
static int rt_lt_run_plain(RtState *st, const RtLtStreamBufs *eager, const RtLtEntry *hit,
                           const RtSlot *a, const RtSlot *b, RtSlot *d,
                           char *errbuf, size_t errsz) {
    const RtLtAlgo *run_algo = &hit->algo;
    size_t run_ws = hit->workspace_size;
    if (__builtin_expect(st->deterministic, 0)) {
        int64_t lp[5] = {0};
        (void)w8a_lt_exec_launch_plan((const uint8_t *)hit, sizeof(*hit), (const uint8_t *)&hit->key, sizeof(hit->key),
                                      2, (uint8_t *)lp, sizeof(lp));
        run_algo = lp[0] ? &hit->det_algo : &hit->algo;
        run_ws = (size_t)lp[1];
    }
    cublasStatus_t status = rt_lt_matmul(st, eager, hit, (const void *)(uintptr_t)b->dev_ptr, a,
                                         (void *)(uintptr_t)d->dev_ptr, run_algo, run_ws);
    if (status != CUBLAS_STATUS_SUCCESS) {
        if (errbuf && errsz) snprintf(errbuf, errsz, "cublasLtMatmul failed: status=%d", status);
        rt_cgraph_mark_failed(st);
        return -1;
    }
    st->cublas_calls++;
    return 1;
}

/* CR11-W1: zero-stall route of plain GEMMs (rt_cublas_gemm via rt_cublaslt_gemm, spans already validated).
 * ALIEN_ML_SYM_GEMM=1 runs every f32 / bf16 / f16 GEMM on the symbolic kernels; auto only the shapes the
 * plain cuBLASLt cache has not prepared (a cold shape would otherwise query the heuristic, or fall back to
 * classic cuBLAS, on the dispatch path). Returns 1 when it ran, -1 on a launch error, 0 otherwise. */
static int rt_lt_sym_plain(RtState *st, const RtSlot *a, const RtSlot *b, RtSlot *c, int m, int n, int k,
                           bool ta, bool tb, int lda, int ldb, int ldc, char *errbuf, size_t errsz) {
    RtSymMode mode = rt_sym_gemm_mode();
    struct RtCublasLt *lt = st->cublaslt;
    if (mode == RT_SYM_MODE_OFF || !lt || st->cu.is_mock || !a || !b || !c || !a->is_cuda || !b->is_cuda ||
        !c->is_cuda || a->dtype != b->dtype || a->dtype != c->dtype)
        return 0;
    if (mode == RT_SYM_MODE_AUTO && lt->handle && lt->plain_enabled) {
        RtLtKey key = {.m = m, .n = n, .k = k, .ta = ta, .tb = tb, .lda = lda, .ldb = ldb,
                       .ldc = ldc, .dtype = a->dtype, .ep = RT_LT_NONE};
        RtLtEntry *oldest = NULL;
        RtLtEntry *hit = rt_lt_plain_lookup(lt, key, &oldest);
        if (hit && hit->op) return 0;
    }
    RtSymLaunch l;
    if (!rt_sym_gemm_ensure(st, &lt->sym) ||
        !rt_sym_gemm_plan(&lt->sym, a->dtype, m, n, k, ta, tb, lda, ldb, ldc, 0, &l))
        return 0;
    if (mode == RT_SYM_MODE_AUTO) lt->sym.lt_cache_misses++;
    char ec[64];
    int rc = rt_sym_gemm_launch(st, &lt->sym, &l, a->dev_ptr, b->dev_ptr, 0, c->dev_ptr, m, n, k, ec, errbuf, errsz);
    if (rc > 0) lt->sym.plain_hits++;
    return rc;
}

/* rt_cublas_gemm validates spans and aliases before calling this optional
 * route. A cold capture or unsupported shape may use the classic cuBLAS path;
 * never fall back after attempting a launch. */
static int rt_cublaslt_gemm(RtState *st, const RtSlot *a, const RtSlot *b, RtSlot *c,
                           int m, int n, int k, bool ta, bool tb, int lda, int ldb, int ldc,
                           char *errbuf, size_t errsz) {
    int tf32 = (st->tf32 && a && a->dtype == DT_F32) ? 1 : 0;
    if (!tf32) {
        int sym = rt_lt_sym_plain(st, a, b, c, m, n, k, ta, tb, lda, ldb, ldc, errbuf, errsz);
        if (sym != 0) return sym;
    }
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt || !lt->handle || !lt->plain_enabled || st->cu.is_mock ||
        !rt_lt_slot_fits(a, a->dtype, 0) || !rt_lt_slot_fits(b, a->dtype, 0) ||
        !rt_lt_slot_fits(c, a->dtype, 0)) return 0;
    RtLtKey key = {.m = m, .n = n, .k = k, .ta = ta, .tb = tb, .lda = lda, .ldb = ldb,
                   .ldc = ldc, .dtype = a->dtype, .ep = RT_LT_NONE, .tf32 = tf32};
    RtLtEntry *oldest = NULL;
    RtLtEntry *hit = rt_lt_plain_lookup(lt, key, &oldest);
    uint64_t tick = ++lt->plain_clock;
    if (!hit) {
        if (st->cu.is_capturing) return 0;
        char ec[64], details[256];
        bool empty = !oldest->used;
        uint64_t t0 = rt_sym_now_ns();
        lt->sym.lt_cache_misses++;
        bool prepared = rt_lt_entry_prepare_ex(st, NULL, oldest, key, a, b, c, NULL, NULL, 0, ec, details, sizeof(details));
        rt_sym_gemm_note_stall(&lt->sym, t0);
        if (!prepared) {
            if (st->poisoned) {
                if (errbuf && errsz) snprintf(errbuf, errsz, "%s", details);
                return -1;
            }
            rt_lt_entry_destroy(lt, oldest);
            *oldest = (RtLtEntry){.key = key}; /* Remember the unavailable descriptor. */
        }
        if (empty) ++lt->n_plain_entries;
        hit = oldest;
    }
    uint64_t last = hit->used;
    hit->used = tick;
    if (!hit->op) return 0;

    RtLtStreamBufs *bufs = NULL;
    bool pref_classic = !st->deterministic && hit->prefer_classic;
    size_t run_ws = (st->deterministic && hit->has_det_algo) ? hit->det_workspace_size : hit->workspace_size;
    if (!st->cu.is_capturing) {
        /* Repeated sweeps with dozens of distinct shapes are not hot reuse.
         * Promote to empirical autotuning once hit reaches rt_lt_tune_min_hits(st) (default 2). */
        bool tune = false;
        if (!hit->tune_done && !st->deterministic) {
            hit->used = last;
            int64_t pfl = 32 | (rt_sym_gemm_no_stall_cache(st) ? 4 : 0);
            tune = w8a_lt_hot_tune_step((uint8_t *)hit, sizeof(*hit), (int64_t)tick,
                                        (int64_t)rt_lt_tune_min_hits(st), pfl) != 0;
            hit->used = tick;
        }
        if (tune || (!pref_classic && run_ws)) {
            char details[256];
            bufs = rt_lt_stream_bufs(st, details, sizeof(details));
            if (!bufs) return 0;
        }
        if (tune) {
            RtLtTuneResult r = rt_lt_tune_plain(st, bufs, hit, a, b, c);
            hit->tune_done = r == RT_LT_TUNE_SETTLED ||
                             (r == RT_LT_TUNE_RETRY && ++hit->tune_tries >= RT_LT_PLAIN_TUNE_TRIES);
            if (st->poisoned) {
                if (errbuf && errsz) snprintf(errbuf, errsz, "CUDA fault while timing cuBLASLt candidates");
                return -1;
            }
            pref_classic = !st->deterministic && hit->prefer_classic;
        }
        if (pref_classic) return 0;
    } else if (pref_classic && rt_cublaslt_classic_graph_workspace(st)) {
        return 0;
    }
    return rt_lt_run_plain(st, bufs, hit, a, b, c, errbuf, errsz);
}

/* CR9-W2: Single-pass fused sm_80 mma.sync.m16n8k16 BF16/FP16 GEMM + bias + SiLU PTX kernel.
 * CTA tile 64x64x32, 4 warps (128 threads, 2x2 warp grid, 32x32 per warp = 2x4 m16n8k16 tiles),
 * double-buffered 16 KB XOR-swizzled shared memory with 16-byte cp.async.cg.shared.global and
 * ldmatrix.x4. Zero stack frame, zero spills across sm_80/86/90/100. */
/* Pure-Alien PTX emitted into build-time overlay rt_cublaslt_silu_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_cublaslt_silu.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cublaslt_silu_ptx.h"
#endif

static bool rt_lt_silu_gemm_plan(RtLtKey key, RtLtSiluPlan *out) {
    const char *env = getenv("ALIEN_ML_FUSED_SILU_GEMM");
    int64_t f2 = (env && strcmp(env, "2") == 0) ? 1 : 0;
    RtLtSiluPlan sp;
    memset(&sp, 0, sizeof(sp));
    bool ok =
        lt_as_silu_plan((const uint8_t *)&key, (int64_t)sizeof(key), f2, (uint8_t *)&sp, (int64_t)sizeof(sp)) != 0;
    if (out) *out = sp;
    return ok;
}

/* Lazy-load the fused sm_80 GEMM+bias+SiLU PTX module outside CUDA Graph capture. */
static bool rt_lt_silu_gemm_ensure(RtState *st) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt) return false;
    if (lt->silu_gemm_state != 0) return lt->silu_gemm_state == 1;
    const char *env = getenv("ALIEN_ML_FUSED_SILU_GEMM");
    if (env && strcmp(env, "0") == 0) goto disable;
    if (st->cu.is_capturing || !st->cu.cuModuleLoadDataEx || !st->cu.cuModuleGetFunction) return false;
    if (st->cu.cuDeviceGetAttribute) {
        int major = 0;
        if (st->cu.cuDeviceGetAttribute(&major, 75, st->cu.dev) == CUDA_SUCCESS && major < 8) goto disable;
    }
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
    CUmodule mod = NULL;
    if (st->cu.cuModuleLoadDataEx(&mod, RT_CR9_SILU_GEMM_PTX, 0, NULL, NULL) != CUDA_SUCCESS || !mod) goto disable;
    static const char *const k_names[12] = {
        "alien_cr9_gemm32_silu_bias_bf16_nn",  "alien_cr9_gemm32_silu_bias_bf16_nt",
        "alien_cr9_gemm32_silu_bias_f16_nn",   "alien_cr9_gemm32_silu_bias_f16_nt",
        "alien_cr9_gemm_silu_bias_bf16_nn",    "alien_cr9_gemm_silu_bias_bf16_nt",
        "alien_cr9_gemm_silu_bias_f16_nn",     "alien_cr9_gemm_silu_bias_f16_nt",
        "alien_cr9_gemm128_silu_bias_bf16_nn", "alien_cr9_gemm128_silu_bias_bf16_nt",
        "alien_cr9_gemm128_silu_bias_f16_nn",  "alien_cr9_gemm128_silu_bias_f16_nt"};
    for (int i = 0; i < 12; ++i) {
        if (st->cu.cuModuleGetFunction(&lt->fn_silu[i], mod, k_names[i]) != CUDA_SUCCESS) {
            if (st->cu.cuModuleUnload) st->cu.cuModuleUnload(mod);
            memset(lt->fn_silu, 0, sizeof(lt->fn_silu));
            goto disable;
        }
    }
    lt->silu_gemm_mod = mod;
    lt->silu_gemm_state = 1;
    return true;
#endif
disable:
    lt->silu_gemm_state = -1;
    return false;
}

static int rt_lt_silu_gemm_launch(RtState *st, RtLtKey key, const RtLtSiluPlan *sp, const RtSlot *a, const RtSlot *b,
                                  const RtSlot *bias, RtSlot *d, char *errcode, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st->cublaslt;
    CUdeviceptr pa = a->dev_ptr, pb = b->dev_ptr, pbias = bias->dev_ptr, pd = d->dev_ptr;
    int32_t m = key.m, n = key.n, k = key.k;
    void *params[] = {&pa, &pb, &pbias, &pd, &m, &n, &k};
    CUresult r = st->cu.cuLaunchKernel(lt->fn_silu[sp->fn_idx], (unsigned)sp->gx, (unsigned)sp->gy, 1, (unsigned)sp->bx,
                                       1, 1, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        rt_cgraph_mark_failed(st);
        rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "fused silu_bias mma kernel launch failed: CUDA status=%d", r);
        return -1;
    }
    st->cuda_launches++;
    return 1;
}

/* CR11-W1 begin: zero-stall routes (symbolic GEMM kernels and bucketed cuBLASLt algorithm reuse). */

/* Ceil(log2(m)): the M bucket of the no-stall algorithm cache. */
static inline int rt_lt_m_bucket(int m) {
    return (int)lt_as_m_bucket((int64_t)m);
}

/* True when algo is valid for e's descriptors within the workspace cap; *ws receives its workspace size. */
static bool rt_lt_algo_fits(struct RtCublasLt *lt, const RtLtEntry *e, const RtLtAlgo *algo, size_t *ws) {
    RtLtHeuristic res;
    memset(&res, 0, sizeof(res));
    if (lt->algo_check(lt->handle, e->op, e->first, e->second, e->out, e->out, algo, &res) != CUBLAS_STATUS_SUCCESS ||
        res.state != CUBLAS_STATUS_SUCCESS || res.workspace_size > RT_LT_WORKSPACE_BYTES)
        return false;
    *ws = res.workspace_size;
    return true;
}

/* The prepared epilogue entry with key's N, K, transposes, dtype, epilogue and B / D layouts whose M bucket
 * is nearest to key's (same bucket first, then larger buckets before smaller ones), or NULL. */
static RtLtEntry *rt_lt_bucket_sibling(struct RtCublasLt *lt, RtLtKey key) {
    RtLtSibMeta meta = {(int64_t)sizeof(RtLtEntry), (int64_t)offsetof(RtLtEntry, used),
                        (int64_t)offsetof(RtLtEntry, key), (int64_t)offsetof(RtLtEntry, op),
                        (int64_t)offsetof(RtLtEntry, transpose_input), RT_LT_CACHE_SIZE, -1, 0, key};
    int64_t idx = lt_as_bucket_sibling((const uint8_t *)lt->entries, (int64_t)sizeof(lt->entries), (uint8_t *)&meta,
                                       (int64_t)sizeof(meta));
    return (idx >= 0 && idx < RT_LT_CACHE_SIZE) ? &lt->entries[idx] : NULL;
}

/* ALIEN_ML_LT_NO_STALL_CACHE: builds the cache entry of a cold key from a bucket sibling's algorithm,
 * validated by cublasLtMatmulAlgoCheck: host-only descriptor work, no heuristic, no tuning, no new
 * kernel. True when the entry now exists (the cuBLASLt path then hits it). */
static bool rt_lt_bucket_build(RtState *st, RtLtKey key, RtSlot *bias) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt || !lt->handle || !lt->algo_check || st->cu.is_capturing || st->deterministic || !rt_lt_ep_forward(key.ep)) return false;
    key = rt_lt_packed_defaults(key);
    RtLtEntry *sib = rt_lt_bucket_sibling(lt, key);
    if (!sib) return false;
    sib->used = ++lt->clock; /* keep the sibling out of the eviction choice below */
    RtLtAlgo algo = sib->algo, no_ws = sib->no_workspace_algo;
    bool has_no_ws = sib->has_no_workspace_algo;
    RtLtEntry fresh = {.key = key};
    size_t ws = 0, ws0 = 1;
    if (rt_lt_entry_descs(lt, &fresh, key, bias, NULL, 0) != CUBLAS_STATUS_SUCCESS ||
        !rt_lt_algo_fits(lt, &fresh, &algo, &ws)) {
        rt_lt_entry_destroy(lt, &fresh);
        return false;
    }
    bool nw_ok = has_no_ws && rt_lt_algo_fits(lt, &fresh, &no_ws, &ws0) && ws0 == 0;
    (void)w8a_lt_entry_install_checked((uint8_t *)&fresh, sizeof(fresh), (const uint8_t *)&algo, sizeof(algo),
                                       (int64_t)ws, (const uint8_t *)&no_ws, sizeof(no_ws), (nw_ok ? 1 : 0) | 2);
    RtLtEntry *oldest = NULL;
    (void)rt_lt_cache_lookup(lt, key, &oldest);
    rt_lt_entry_destroy(lt, oldest);
    *oldest = fresh;
    oldest->used = ++lt->clock;
    return true;
}

/* CR15-W3 begin: default-on cold dynamic-M bucket representatives (see RtLtFamily). */

/* ALIEN_ML_LT_COLD_BUCKETS: unset / 1 serves unseen eager forward shapes from their family's bucket
 * representatives; 0 / false / off (case-insensitive) restores per-shape synchronous heuristic queries. */
static bool rt_lt_cold_buckets_enabled(void) {
    const char *e = getenv("ALIEN_ML_LT_COLD_BUCKETS");
    return !(e && lt_as_cold_buckets_off((const uint8_t *)e, (int64_t)strlen(e)) != 0);
}

/* The family slot of key, created (evicting the least recently used slot) when absent. */
static RtLtFamily *rt_lt_family_get(struct RtCublasLt *lt, RtLtKey key) {
    RtLtSibMeta meta = {(int64_t)sizeof(RtLtFamily), (int64_t)offsetof(RtLtFamily, used),
                        (int64_t)offsetof(RtLtFamily, key), 0, 0, RT_LT_FAM_CACHE, 0, 0, key};
    int64_t idx =
        lt_as_family_find((const uint8_t *)lt->fam, (int64_t)sizeof(lt->fam), (uint8_t *)&meta, (int64_t)sizeof(meta));
    RtLtFamily *f = &lt->fam[(idx >= 0 && idx < RT_LT_FAM_CACHE) ? idx : 0];
    if (!meta.rsv) {
        memset(f, 0, sizeof(*f));
        f->key = key;
    }
    f->used = ++lt->fam_clock;
    return f;
}

/* Queries heuristic #0 of every not yet queried representative M = 2^b with temporary host-only descriptors.
 * Returns the bucket bits that gained an algorithm. */
static uint32_t rt_lt_family_fill(struct RtCublasLt *lt, RtLtFamily *f, RtLtKey key, RtSlot *bias) {
    uint32_t got = 0;
    int req = rt_lt_key_16bit(key) && rt_gemm_fp32_reduction() ? 4 : 1;
    for (int b = 0; b < RT_LT_FAM_BUCKETS; ++b) {
        uint32_t bit = UINT32_C(1) << b;
        if (f->tried & bit) continue;
        f->tried |= bit;
        RtLtKey rk = key;
        rk.m = 1 << b;
        rk.lda = key.ta ? rk.m : key.k;
        RtLtEntry tmp = {.key = rk};
        RtLtHeuristic h[4];
        int count = 0;
        memset(h, 0, sizeof(h));
        if (rt_lt_entry_descs(lt, &tmp, rk, bias, NULL, 0) == CUBLAS_STATUS_SUCCESS &&
            rt_lt_heuristics(lt, &tmp, h, req, &count) == CUBLAS_STATUS_SUCCESS) {
            int64_t hs[4] = {0};
            int fi = (int)w8a_lt_heur_scan((const uint8_t *)h, sizeof(h), count > 4 ? 4 : count, RT_LT_WORKSPACE_BYTES,
                                           (uint8_t *)hs, sizeof(hs));
            if (fi >= 0) {
                f->algo[b] = h[fi].algo;
                f->have |= bit;
                f->warmed &= ~bit;
                got |= bit;
            }
        }
        rt_lt_entry_destroy(lt, &tmp);
    }
    return got;
}

/* Builds cache slot e for key from the nearest representative cublasLtMatmulAlgoCheck accepts (same bucket,
 * then larger before smaller), plus a workspace-free representative for capture. Host-only; false on no match. */
static bool rt_lt_family_derive(struct RtCublasLt *lt, const RtLtFamily *f, RtLtEntry *e, RtLtKey key, RtSlot *bias) {
    uint8_t order[RT_LT_FAM_BUCKETS];
    int64_t n_ord = w8a_lt_fam_bucket_order((int64_t)f->have, rt_lt_m_bucket(key.m), order, sizeof(order));
    RtLtEntry fresh = {.key = key};
    int win_b = -1, nw_b = -1;
    size_t ws = 0, ws0 = 1;
    if (rt_lt_entry_descs(lt, &fresh, key, bias, NULL, 0) == CUBLAS_STATUS_SUCCESS) {
        for (int64_t oi = 0; oi < n_ord && win_b < 0; ++oi)
            if (rt_lt_algo_fits(lt, &fresh, &f->algo[order[oi]], &ws)) win_b = (int)order[oi];
        for (int b = 0; win_b >= 0 && ws && b < RT_LT_FAM_BUCKETS && nw_b < 0; ++b)
            if ((f->have & (UINT32_C(1) << b)) && rt_lt_algo_fits(lt, &fresh, &f->algo[b], &ws0) && ws0 == 0) nw_b = b;
    }
    if (win_b < 0) {
        rt_lt_entry_destroy(lt, &fresh);
        return false;
    }
    const RtLtAlgo *nwa = nw_b >= 0 ? &f->algo[nw_b] : &f->algo[win_b];
    (void)w8a_lt_entry_install_checked((uint8_t *)&fresh, sizeof(fresh), (const uint8_t *)&f->algo[win_b],
                                       sizeof(RtLtAlgo), (int64_t)ws, (const uint8_t *)nwa, sizeof(RtLtAlgo),
                                       (nw_b >= 0 ? 1 : 0) | 4);
    rt_lt_entry_destroy(lt, e);
    *e = fresh;
    return true;
}

/* First-launches each distinct representative gained by a fill on the current operands, so lazy kernel
 * loading happens on this already synchronous call, not on a later unseen M. When M * N * K exceeds
 * RT_LT_FAM_WARM_MAX_FMA, temporary descriptors sized to M_warm = min(M, max(1, MAX_FMA / (N * K))) rows
 * of the same buffers keep warming within both the buffer bounds and the FMA budget. D is overwritten by
 * the real GEMM afterwards (beta = 0, forward epilogue, no C input). Not counted as cuBLAS calls. */
static void rt_lt_family_warm(RtState *st, const RtLtStreamBufs *bufs, RtLtFamily *f, uint32_t pending,
                              const RtLtEntry *e, const RtSlot *a, const RtSlot *b, RtSlot *d, RtSlot *bias) {
    struct RtCublasLt *lt = st->cublaslt;
    int m_warm = (int)lt_as_family_warm_m(e->key.m, e->key.n, e->key.k);
    RtLtEntry tmp = {0};
    const RtLtEntry *warm_e = e;
    if (m_warm < e->key.m) {
        RtLtKey wk = e->key;
        wk.m = m_warm;
        tmp.key = wk;
        if (rt_lt_entry_descs(lt, &tmp, wk, bias, NULL, 0) != CUBLAS_STATUS_SUCCESS) {
            rt_lt_entry_destroy(lt, &tmp);
            return;
        }
        warm_e = &tmp;
    } else if (rt_lt_bind_aux(lt, e->op, bias, NULL) != CUBLAS_STATUS_SUCCESS) {
        return;
    }
    uint8_t idxs[RT_LT_FAM_BUCKETS];
    int64_t n_warm = w8a_lt_fam_warm_filter((uint8_t *)f, sizeof(*f), (int64_t)pending, (const uint8_t *)&e->algo,
                                            sizeof(e->algo), idxs, sizeof(idxs));
    void *out = (void *)(uintptr_t)d->dev_ptr;
    const void *first = (const void *)(uintptr_t)b->dev_ptr;
    for (int64_t wi = 0; wi < n_warm; ++wi) {
        int i = (int)idxs[wi];
        uint32_t bit = UINT32_C(1) << i;
        size_t ws = 0;
        if (!rt_lt_algo_fits(lt, warm_e, &f->algo[i], &ws)) {
            f->warmed |= bit;
            continue;
        }
        if (rt_lt_matmul_ex(st, bufs, warm_e, first, a, out, out, 0.0f, &f->algo[i], ws) != CUBLAS_STATUS_SUCCESS) {
            /* Drop the failing bucket permanently (keep its tried bit set to prevent infinite retry stalls),
             * and allow strictly later unattempted buckets to be retried on a subsequent shape. */
            (void)w8a_lt_fam_warm_fail((uint8_t *)f, sizeof(*f), (int64_t)pending, i);
            break;
        }
        f->warmed |= bit;
    }
    if (warm_e == &tmp) rt_lt_entry_destroy(lt, &tmp);
}

/* Cold path of an unseen eager forward shape in the default mode (no symbolic route, no no-stall cache, no
 * immediate tuning, outside capture): the first shape of a family fills its representatives (one counted
 * synchronous stall) and first-launches them; every later unseen M derives its entry host-only (a bucket hit).
 * The derived entry stays heuristic-grade, so RT_LT_HOT_WINDOW still autotunes it once it turns hot.
 * Returns the new cache entry, or NULL to take the heuristic path. */
static RtLtEntry *rt_lt_cold_bucket_entry(RtState *st, const RtLtStreamBufs *bufs, RtLtKey key, RtSlot *a, RtSlot *b,
                                         RtSlot *d, RtSlot *bias) {
    struct RtCublasLt *lt = st->cublaslt;
    if (!lt || !lt->handle || !lt->algo_check || !bufs || st->cu.is_capturing || st->deterministic || key.acc ||
        !rt_lt_ep_forward(key.ep) || rt_sym_gemm_no_stall_cache(st) || !rt_lt_cold_buckets_enabled())
        return NULL;
    uint64_t t0 = rt_sym_now_ns();
    key = rt_lt_packed_defaults(key);
    RtLtFamily *f = rt_lt_family_get(lt, key);
    uint32_t all = (UINT32_C(1) << RT_LT_FAM_BUCKETS) - 1u;
    bool filled = (f->tried & all) != all;
    if (filled) (void)rt_lt_family_fill(lt, f, key, bias);
    RtLtEntry *slot = NULL;
    if (rt_lt_cache_lookup(lt, key, &slot) || !slot || !f->have || !rt_lt_family_derive(lt, f, slot, key, bias))
        return NULL;
    slot->used = ++lt->clock;
    uint32_t pending = f->have & ~f->warmed;
    if (pending) rt_lt_family_warm(st, bufs, f, pending, slot, a, b, d, bias);
    lt->sym.lt_cache_misses++;
    if (filled || pending)
        rt_sym_gemm_note_stall(&lt->sym, t0);
    else
        lt->sym.lt_bucket_hits++;
    return slot;
}
/* CR15-W3 end */

/* Zero-stall symbolic / no-stall-cache route for validated key (1=ran, -1=err, 0=cuBLASLt). */
static int rt_lt_sym_route(RtState *st, RtSymMode mode, bool no_stall, RtLtKey key, bool prepare, RtSlot *a, RtSlot *b,
                           RtSlot *d, RtSlot *bias, bool *launched, char *errcode, char *errbuf, size_t errsz) {
    if (mode == RT_SYM_MODE_OFF && !no_stall) return 0;
    if (mode != RT_SYM_MODE_ON && st->cublaslt) {
        RtLtEntry *oldest = NULL, *hit = prepare ? NULL : rt_lt_cache_lookup(st->cublaslt, key, &oldest);
        if (prepare || (hit && (!st->deterministic || hit->has_det_algo))) return 0;
    }
    uint64_t sym_meta = 0;
    int64_t base_fl = (prepare ? 1 : 0) | (no_stall ? 2 : 0) | (st->deterministic ? 4 : 0) |
                      (st->cu.is_capturing ? 64 : 0);
    int64_t act = w8a_lt_sym_route_policy(base_fl | (st->cublaslt ? 128 : 0) | 256, (int64_t)mode, 0,
                                          (const uint8_t *)&key, sizeof(key), (uint8_t *)&sym_meta, sizeof(sym_meta));
    if (act == 0) return 0;
    if (!st->cublaslt) {
        char eb[256];
        (void)rt_cublaslt_init(st, eb, sizeof(eb));
        if (!st->cublaslt) return 0;
        if (mode == RT_SYM_MODE_ON && ((sym_meta >> 8) & 1)) act = 3;
        else if (prepare) return 0;
    }
    struct RtCublasLt *lt = st->cublaslt;
    if (act != 3) {
        RtLtEntry *oldest = NULL, *hit = rt_lt_cache_lookup(lt, key, &oldest);
        int64_t fl = base_fl | 128 | (hit ? 8 : 0) | ((hit && hit->has_det_algo) ? 16 : 0) |
                     (rt_lt_silu_gemm_plan(key, NULL) ? 32 : 0);
        act = w8a_lt_sym_route_policy(fl, (int64_t)mode, lt->silu_gemm_state, (const uint8_t *)&key, sizeof(key),
                                      (uint8_t *)&sym_meta, sizeof(sym_meta));
        if (act == 0) return 0;
        if (act == 2) {
            if (rt_lt_bucket_build(st, key, bias)) {
                lt->sym.lt_cache_misses++;
                lt->sym.lt_bucket_hits++;
                return 0;
            }
            if (((sym_meta >> 8) & 1) == 0) return 0;
        }
    }
    RtSymLaunch l;
    if (!rt_sym_gemm_ensure(st, &lt->sym) ||
        !rt_sym_gemm_plan(&lt->sym, key.dtype, key.m, key.n, key.k, key.ta != 0, key.tb != 0, key.lda, key.ldb,
                          key.ldc, (uint32_t)(sym_meta & 255), &l))
        return 0;
    if (prepare) return 1;
    if (mode == RT_SYM_MODE_AUTO) lt->sym.lt_cache_misses++;
    if (launched) *launched = true;
    return rt_sym_gemm_launch(st, &lt->sym, &l, a->dev_ptr, b->dev_ptr, bias ? bias->dev_ptr : 0, d->dev_ptr,
                              key.m, key.n, key.k, errcode, errbuf, errsz);
}

/* LT_SYM_STATS <h> [reset]: writes the RT_SYM_STATS_N i64 telemetry values (rt_sym_gemm_stats) into the
 * existing i64 tensor h (CPU or CUDA, outside capture), optionally zeroing the counters afterwards. */
static int rt_lt_sym_stats_verb(RtState *st, uint64_t h, int reset, char *errcode, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st->cublaslt;
    RtSlot *s = rt_lookup_handle(st, h);
    int64_t v[RT_SYM_STATS_N];
    rt_sym_gemm_stats(lt ? &lt->sym : NULL, v);
    bool ok = s && s->dtype == DT_I64 && s->numel >= RT_SYM_STATS_N;
    if (ok && s->is_cuda)
        ok = !st->cu.is_capturing && st->cu.cuMemcpyHtoD_v2 && st->cu.cuMemcpyHtoD_v2(s->dev_ptr, v, sizeof(v)) == CUDA_SUCCESS;
    else if (ok)
        ok = s->host_ptr != NULL && memcpy(s->host_ptr, v, sizeof(v)) != NULL;
    if (!ok) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG",
                   "LT_SYM_STATS needs a live i64 tensor of at least %d elements (not during capture)", RT_SYM_STATS_N);
        return -1;
    }
    if (reset && lt) rt_sym_gemm_stats_reset(&lt->sym);
    return 1;
}
/* CR11-W1 end */

/* Byte-range overlap check on GPU device pointers (fail-closed on overflow). */
static inline bool rt_lt_dev_overlap(CUdeviceptr p0, uint64_t n0, CUdeviceptr p1, uint64_t n1) {
    return lt_as_dev_overlap((int64_t)(uint64_t)p0, (int64_t)n0, (int64_t)(uint64_t)p1, (int64_t)n1) != 0;
}

/* Syntax-only parser for "<handle>" or "<handle>+<elem_off>" (element offset >= 0; "0+<off>" rejected). */
static bool rt_lt_parse_handle_off(const char *tok, uint64_t *h_out, int64_t *off_out, bool *has_off_out) {
    if (!tok) return false;
    RtLtHandleOff ho;
    memset(&ho, 0, sizeof(ho));
    if (!lt_as_parse_handle_off((const uint8_t *)tok, (int64_t)strlen(tok), (uint8_t *)&ho, (int64_t)sizeof(ho)))
        return false;
    *h_out = (uint64_t)ho.handle;
    *off_out = ho.off;
    *has_off_out = ho.has_off != 0;
    return true;
}

/* Resolves a parsed (handle, elem_off) into a validated stack RtSlot view (byte offset must keep 256-byte
 * alignment checked downstream by rt_lt_slot_fits). When !has_off and h is missing, sets *ptr_out = NULL
 * and returns true so existing wire error codes (ERR_INVALID_ARG / ERR_STALE_HANDLE) are preserved. */
static bool rt_lt_resolve_slot_view(RtState *st, uint64_t h, int64_t off, bool has_off, bool allow_zero,
                                    RtSlot *view_out, RtSlot **ptr_out, char *errcode, char *errbuf, size_t errsz) {
    if (allow_zero && h == 0 && !has_off) {
        *ptr_out = NULL;
        return true;
    }
    RtSlot *s = rt_lookup_handle(st, h);
    if (!s) {
        if (has_off) return rt_op_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "cuBLASLt view references stale or unknown handle");
        *ptr_out = NULL;
        return true;
    }
    if (off == 0) {
        *ptr_out = s;
        return true;
    }
    RtLtSlotDesc sd;
    rt_lt_pack_slot(s, &sd);
    RtLtViewOut vo;
    memset(&vo, 0, sizeof(vo));
    int64_t rc =
        lt_as_resolve_view_off((const uint8_t *)&sd, (int64_t)sizeof(sd), off, (uint8_t *)&vo, (int64_t)sizeof(vo));
    if (rc != 0) {
        const char *msg = rc == -2   ? "cuBLASLt slot +off byte offset overflow"
                          : rc == -3 ? "cuBLASLt slot +off exceeds slot size or pointer range"
                                     : "cuBLASLt slot +off requires a CUDA slot with 0 <= off <= numel";
        return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s", msg);
    }
    *view_out = *s;
    view_out->dev_ptr = (CUdeviceptr)(uint64_t)vo.dev_ptr;
    view_out->numel = vo.numel;
    view_out->nbytes = (size_t)(uint64_t)vo.nbytes;
    *ptr_out = view_out;
    return true;
}

/* Validates one rt_cublaslt_exec[_ex] request and completes key (dtype, packed leading dimensions); *aux_ld_out
 * receives the aux leading dimension of the aux epilogues (0 otherwise). False with errcode set. */
static bool rt_lt_exec_validate(RtState *st, RtLtKey *kp, RtSlot *a, RtSlot *b, RtSlot *c_in, RtSlot *d,
                                RtSlot *bias, RtSlot *aux, bool bias_given, bool aux_given, int64_t *aux_ld_out,
                                char *errcode, char *errbuf, size_t errsz) {
    if (!st->is_cuda || !st->cu.loaded || st->cu.is_mock)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "cuBLASLt requires a physical CUDA backend");
    RtLtExecReq req = {st->tf32 ? 1 : 0, bias_given ? 1 : 0, aux_given ? 1 : 0, *kp};
    RtLtSlotDesc sl[6];
    rt_lt_pack_slot(a, &sl[0]);
    rt_lt_pack_slot(b, &sl[1]);
    rt_lt_pack_slot(c_in, &sl[2]);
    rt_lt_pack_slot(d, &sl[3]);
    rt_lt_pack_slot(bias, &sl[4]);
    rt_lt_pack_slot(aux, &sl[5]);
    RtLtExecOut out = {0};
    int64_t rc = lt_as_exec_validate((const uint8_t *)&req, (int64_t)sizeof(req), (const uint8_t *)sl,
                                     (int64_t)sizeof(sl), (uint8_t *)&out, (int64_t)sizeof(out));
    if (rc != 0) {
        const char *msg = rc == -1 ? "cuBLASLt requires positive dimensions, 0/1 transpose flags and f32/f16/bf16 slots"
                                   : "cuBLASLt slot dtype, size, alignment, or output alias mismatch";
        return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s", msg);
    }
    *kp = out.key;
    *aux_ld_out = out.aux_ld;
    return true;
}

static inline int rt_lt_fail(char *ec, char *eb, size_t ez, const char *code, const char *msg) {
    (void)rt_op_errf(ec, eb, ez, code, "%s", msg);
    return -1;
}

/* Dispatches a prepared cuBLASLt entry (beta=0 when c_in == NULL, beta=1 when c_in != NULL). */
static int rt_lt_exec_launch(RtState *st, const RtLtStreamBufs *bufs, const RtLtEntry *hit, RtLtKey key,
                             RtSlot *a, RtSlot *b, RtSlot *c_in, RtSlot *d, RtSlot *bias, RtSlot *aux,
                             const RtLtScratch *transpose, bool *launched,
                             char *errcode, char *errbuf, size_t errsz) {
    struct RtCublasLt *lt = st->cublaslt;
    const RtLtAlgo *run_algo = &hit->algo;
    size_t run_ws = hit->workspace_size;
    if (__builtin_expect(st->deterministic || hit->prefer_classic || st->cu.is_capturing, 0)) {
        bool has_cgws = (!c_in && !st->deterministic && hit->prefer_classic && key.ep == RT_LT_NONE && !key.tf32 &&
                         st->cublas.loaded && !st->cu.is_mock && st->cu.is_capturing)
                            ? (rt_cublaslt_classic_graph_workspace(st) != 0)
                            : true;
        int64_t lp[5] = {0};
        int64_t lfl = (c_in ? 1 : 0) | (st->deterministic ? 2 : 0) | (st->cublas.loaded ? 4 : 0) |
                      (st->cu.is_mock ? 8 : 0) | (st->cu.is_capturing ? 16 : 0) | (has_cgws ? 32 : 0);
        (void)w8a_lt_exec_launch_plan((const uint8_t *)hit, sizeof(*hit), (const uint8_t *)&key, sizeof(key), lfl,
                                      (uint8_t *)lp, sizeof(lp));
        run_algo = lp[0] ? &hit->det_algo : &hit->algo;
        run_ws = (size_t)lp[1];
        if (lp[2]) {
            CUdeviceptr gws = 0, orig = 0;
            if (!rt_cublas_capture_ws_begin(st, &gws, &orig, "LT_GEMM", errbuf, errsz)) {
                strcpy(errcode, "ERR_CAPTURE");
                return -1;
            }
            if (launched) *launched = true;
            cublasStatus_t cs = rt_cublas_classic_gemm(st, a, b, d, key.m, key.n, key.k,
                                                       key.ta != 0, key.tb != 0, key.lda, key.ldb, key.ldc);
            bool ws_ok = rt_cublas_capture_ws_end(st, gws, orig, "LT_GEMM", errbuf, errsz);
            if (cs != CUBLAS_STATUS_SUCCESS || !ws_ok) {
                rt_cgraph_mark_failed(st);
                strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA");
                if (cs != CUBLAS_STATUS_SUCCESS) snprintf(errbuf, errsz, "classic cuBLAS GEMM failed: status=%d", cs);
                return -1;
            }
            st->cublas_calls++;
            return 1;
        }
        if (lp[3] && !rt_lt_claim_graph_workspace(st)) {
            rt_cgraph_mark_failed(st);
            return rt_lt_fail(errcode, errbuf, errsz, "ERR_CAPTURE",
                              "cuBLASLt graph workspace is cold; prepare it before capture");
        }
    }
    const void *first = (const void *)(uintptr_t)b->dev_ptr;
    if (launched) *launched = true;
    if (hit->transpose_input) {
        const float alpha = 1.0f, beta0 = 0.0f;
        void *transposed = (void *)(uintptr_t)transpose->ptr;
        cublasStatus_t status = lt->transform(lt->handle, lt->transpose, &alpha, first, hit->transpose_input,
                                              &beta0, NULL, NULL, transposed, hit->first, st->cu.stream);
        if (status != CUBLAS_STATUS_SUCCESS) {
            rt_cgraph_mark_failed(st);
            return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "cublasLtMatrixTransform failed: status=%d", status)
                       ? 0
                       : -1;
        }
        st->cuda_launches++;
        first = transposed;
    }
    void *out = (void *)(uintptr_t)d->dev_ptr;
    const void *cp = c_in ? (const void *)(uintptr_t)c_in->dev_ptr : out;
    float beta = c_in ? 1.0f : 0.0f;
    cublasStatus_t status = rt_lt_bind_aux(lt, hit->op, bias, aux);
    if (status == CUBLAS_STATUS_SUCCESS) {
        status = rt_lt_matmul_ex(st, bufs, hit, first, a, cp, out, beta, run_algo, run_ws);
        if (c_in && status == (cublasStatus_t)15 && run_ws && hit->has_no_workspace_algo)
            status = rt_lt_matmul_ex(st, bufs, hit, first, a, cp, out, beta, &hit->no_workspace_algo, 0);
    }
    if (status != CUBLAS_STATUS_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "cublasLtMatmul failed: status=%d", status) ? 0 : -1;
    }
    st->cublas_calls++;
    if (rt_lt_ep_has_silu(key.ep) &&
        !rt_cr8_silu_inplace(st, d->dev_ptr, (int64_t)key.m * key.n, key.dtype, errcode, errbuf, errsz)) {
        rt_cgraph_mark_failed(st);
        return -1;
    }
    return 1;
}

/* CR10-W1 / CR12-W2: one validated cuBLASLt GEMM (or prepare). When c_in != NULL, runs with beta=1.0
 * accumulation: D = ep(op(A) @ op(B) + C_in (+ bias)). */
static int rt_cublaslt_exec_ex(RtState *st, RtLtKey key, bool prepare, RtSlot *a, RtSlot *b, RtSlot *c_in,
                               RtSlot *d, RtSlot *bias, RtSlot *aux, bool bias_given, bool aux_given,
                               bool *launched, char *errcode, char *errbuf, size_t errsz) {
    if (launched) *launched = false;
    key.acc = c_in ? 1 : 0;
    int64_t aux_ld = 0;
    if (!rt_lt_exec_validate(st, &key, a, b, c_in, d, bias, aux, bias_given, aux_given, &aux_ld, errcode, errbuf, errsz))
        return -1;
    RtSymMode sym_mode = rt_sym_gemm_mode(); bool no_stall = rt_sym_gemm_no_stall_cache(st);
    if (__builtin_expect(sym_mode != RT_SYM_MODE_OFF || no_stall, 0)) {
        int sym = rt_lt_sym_route(st, sym_mode, no_stall, key, prepare, a, b, d, bias, launched, errcode, errbuf, errsz);
        if (sym != 0) return sym;
    }
    if (!st->cublaslt && !st->cu.is_capturing && !rt_cublaslt_init(st, errbuf, errsz)) {
        strcpy(errcode, "ERR_CUDA");
        return -1;
    }
    struct RtCublasLt *lt = st->cublaslt;
    if (lt && !lt->handle)
        return rt_lt_fail(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "cuBLASLt is unavailable on this driver");
    if (lt && lt->reap_pending) rt_cublaslt_reap_retired(st);
    RtLtSiluPlan silu_pl;
    if (!c_in && !st->deterministic && rt_lt_silu_gemm_plan(key, &silu_pl) && rt_lt_silu_gemm_ensure(st)) {
        if (prepare) return 1;
        if (launched) *launched = true;
        return rt_lt_silu_gemm_launch(st, key, &silu_pl, a, b, bias, d, errcode, errbuf, errsz);
    }
    RtLtStreamBufs *bufs = NULL;
    if (!st->cu.is_capturing && !(bufs = rt_lt_stream_bufs(st, errbuf, errsz))) {
        strcpy(errcode, "ERR_CUDA");
        return -1;
    }
    RtLtEntry *oldest = NULL;
    RtLtEntry *hit = lt ? rt_lt_cache_lookup(lt, key, &oldest) : NULL;
    if (hit && st->deterministic && !hit->has_det_algo) {
        oldest = hit;
        hit = NULL;
    }
    if (!hit && st->cu.is_capturing) {
        rt_cgraph_mark_failed(st);
        return rt_lt_fail(errcode, errbuf, errsz, "ERR_CAPTURE",
                          "cuBLASLt shape is cold; prepare or run it before CUDA Graph capture");
    }
    RtLtScratch *transpose = NULL;
    if (key.ep == RT_LT_BGRADB && key.tb) {
        RtLtEntry dummy_e = {0};
        int64_t trp[5] = {0};
        (void)w8a_lt_exec_launch_plan((const uint8_t *)(hit ? hit : &dummy_e), sizeof(RtLtEntry), (const uint8_t *)&key,
                                      sizeof(key), 0, (uint8_t *)trp, sizeof(trp));
        if (trp[4] < 0)
            return rt_lt_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "cuBLASLt transpose scratch size overflow");
        if (trp[4] > 0) {
            size_t bytes = (size_t)trp[4];
            if (st->cu.is_capturing) {
                transpose = rt_lt_claim_graph_transpose(st, bytes);
                if (!transpose) {
                    rt_cgraph_mark_failed(st);
                    return rt_lt_fail(errcode, errbuf, errsz, "ERR_CAPTURE",
                                      "cuBLASLt transpose scratch is cold; prepare it before capture");
                }
            } else {
                if (!rt_lt_prepare_transpose(st, bufs, bytes, errbuf, errsz) ||
                    (st->plan_warmup_dry && !rt_lt_prepare_transpose(st, &lt->plan_transpose, bytes, errbuf, errsz))) {
                    strcpy(errcode, "ERR_CUDA");
                    return -1;
                }
                if (bytes > lt->lease.max_transpose_bytes) lt->lease.max_transpose_bytes = bytes;
                if (prepare && !rt_lt_prepare_graph_transposes(st, bytes, errbuf, errsz)) {
                    strcpy(errcode, "ERR_CUDA");
                    return -1;
                }
                transpose = bufs->scratch;
            }
        }
    }
    if (!hit) {
        uint64_t t0 = rt_sym_now_ns();
        const RtSlot *heur_only = rt_lt_should_tune_now(st, prepare) ? NULL : d;
        if (!(heur_only && !prepare && (hit = rt_lt_cold_bucket_entry(st, bufs, key, a, b, d, bias)) != NULL)) {
            if (!rt_lt_entry_prepare_acc(st, bufs, oldest, key, a, b, c_in, heur_only, bias, aux, aux_ld, errcode,
                                         errbuf, errsz))
                return -1;
            hit = oldest;
            if (!hit->tune_done) hit->hot_calls = 1;
            if (!prepare) {
                lt->sym.lt_cache_misses++;
                rt_sym_gemm_note_stall(&lt->sym, t0);
            }
        }
    } else if (!hit->tune_done &&
               !rt_lt_maybe_tune_hot(st, bufs, hit, prepare, a, b, c_in, bias, aux, errcode, errbuf, errsz)) {
        return -1;
    }
    hit->used = ++lt->clock;
    if (rt_lt_ep_has_silu(key.ep) && !st->cu.is_capturing &&
        !rt_cuda_ensure_plan_recsys_mod(st, errcode, errbuf, errsz))
        return -1;
    if (prepare) {
        size_t prep_ws = (st->deterministic && hit->has_det_algo) ? hit->det_workspace_size : hit->workspace_size;
        if (prep_ws) rt_lt_warm_graph_workspace(st);
        return 1;
    }
    return rt_lt_exec_launch(st, bufs, hit, key, a, b, c_in, d, bias, aux, transpose, launched, errcode, errbuf, errsz);
}

static int rt_cublaslt_exec(RtState *st, RtLtKey key, bool prepare, RtSlot *a, RtSlot *b, RtSlot *d,
                            RtSlot *bias, RtSlot *aux, bool bias_given, bool aux_given, bool *launched,
                            char *errcode, char *errbuf, size_t errsz) {
    return rt_cublaslt_exec_ex(st, key, prepare, a, b, NULL, d, bias, aux, bias_given, aux_given,
                               launched, errcode, errbuf, errsz);
}

/* CR12-W2: beta=1.0 cuBLASLt accumulation: D = ep(op(A) @ op(B) + C_in (+ bias)). */
static int rt_cublaslt_gemm_acc(RtState *st, RtLtKey key, bool prepare, RtSlot *a, RtSlot *b, RtSlot *c_in,
                                RtSlot *d, RtSlot *bias, bool bias_given, bool *launched,
                                char *errcode, char *errbuf, size_t errsz) {
    return rt_cublaslt_exec_ex(st, key, prepare, a, b, c_in, d, bias, NULL, bias_given, false,
                               launched, errcode, errbuf, errsz);
}

/* Packs ONLY integer token spans into buf+sp for w8a_lt_verb_parse / w8a_fp4_parse_tokens.
 * Strips leading '0's (only while followed by an ASCII digit) so arbitrary-length zero-padded
 * integers parse identically to rt_parse_u64/rt_parse_int; tokens > 24B normalized get slen=0. */
static inline uint32_t rt_lt_pack_tok_spans(char **toks, int start, int n, uint8_t *buf, size_t bsz, RtLtTokSpan *sp) {
    uint32_t pos = 0;
    for (int i = 0; i < n; ++i) {
        const char *s = toks[start + i];
        sp[i].off = pos;
        sp[i].slen = 0;
        if (!s || !s[0]) continue;
        size_t p = 0;
        uint32_t dst = pos;
        if (s[0] == '-') {
            if (dst >= (uint32_t)bsz) continue;
            buf[dst++] = '-';
            p = 1;
        }
        while (s[p] == '0' && (unsigned)(s[p + 1] - '0') <= 9u) ++p;
        uint32_t lim = pos + 24u;
        if (lim > (uint32_t)bsz) lim = (uint32_t)bsz;
        while (s[p] != '\0' && dst < lim) buf[dst++] = (uint8_t)s[p++];
        if (s[p] != '\0') continue;
        sp[i].slen = dst - pos;
        pos = dst;
    }
    return pos;
}

/* Returns 1 on success, -1 for a rejected request, and 0 for another verb. */
RT_NOINLINE static int rt_cublaslt_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                                char *errcode, char *errbuf, size_t errsz) {
    if (!verb || verb[0] != 'L' || verb[1] != 'T' || verb[2] != '_') return 0;
    size_t vlen = strlen(verb);
    uint8_t tbuf[128];
    RtLtTokSpan sp[5];
    int start = 3, nc = 0;
    if (ntoks == 14) {
        start = (vlen >= 11 && verb[8] == 'A') ? 8 : 7;
        nc = 5;
    } else if (ntoks == 4 || ntoks == 5) {
        nc = ntoks - 3;
    }
    uint32_t tlen = nc > 0 ? rt_lt_pack_tok_spans(toks, start, nc, tbuf, sizeof(tbuf), sp) : 0;
    RtLtVerbOut vo = {0};
    int64_t vid = w8a_lt_verb_parse((const uint8_t *)verb, (int64_t)vlen, ntoks, tbuf, (int64_t)tlen,
                                    (const uint8_t *)sp, (int64_t)((size_t)nc * sizeof(sp[0])), (uint8_t *)&vo,
                                    sizeof(vo));
    if (vo.vid == 0) return 0;
    if (vo.vid == 1) {
        if (vid < 0 || !st->is_cuda || !st->cublaslt || !rt_sym_gemm_ensure(st, &st->cublaslt->sym))
            return rt_lt_fail(errcode, errbuf, errsz, vid < 0 ? "ERR_PARSE" : "ERR_UNSUPPORTED",
                              "LT_SYM_PREPARE: symbolic GEMM kernels unavailable (needs CUDA sm_80+, outside capture)");
        return 1;
    }
    if (vo.vid == 2)
        return vid < 0 ? rt_lt_fail(errcode, errbuf, errsz, "ERR_PARSE", "LT_SYM_STATS expects <i64 handle> [0|1]")
                       : rt_lt_sym_stats_verb(st, (uint64_t)vo.v0, (int)vo.v1, errcode, errbuf, errsz);
    bool is_acc = vo.is_acc != 0, is_prep = vo.is_prep != 0;
    static const int hidx_acc[5] = {4, 5, 6, 7, 13}, hidx_std[5] = {4, 5, 6, 12, 13};
    const int *hidx = is_acc ? hidx_acc : hidx_std;
    RtLtKey key = {.m = (int)vo.v0, .n = (int)vo.v1, .k = (int)vo.v2, .ta = (int)vo.v3, .tb = (int)vo.v4};
    uint64_t hs[5] = {0};
    int64_t offs[5] = {0};
    bool hoff[5] = {false};
    bool ok = vid > 0 && (key.ep = rt_lt_parse_epilogue_ex(toks[3], &key.tf32)) != (RtLtEpilogue)0;
    for (int i = 0; ok && i < 5; ++i) ok = rt_lt_parse_handle_off(toks[hidx[i]], &hs[i], &offs[i], &hoff[i]);
    if (!ok) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE",
                   is_acc ? "%s expects ep A[+off] B[+off] C[+off] D[+off] M N K ta tb bias[+off] (256B-aligned +off)"
                          : "%s expects ep A[+off] B[+off] D[+off] M N K ta tb bias[+off] aux[+off] (256B-aligned +off)",
                   verb);
        return -1;
    }
    if (is_acc && !hoff[2] && !rt_lookup_handle(st, hs[2])) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "%s: unknown accumulator C handle", verb);
        return -1;
    }
    if (!st->is_cuda || !st->cu.loaded || st->cu.is_mock)
        return rt_lt_fail(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "cuBLASLt requires a physical CUDA backend");
    RtSlot views[5], *ss[5] = {NULL};
    uint32_t allow_z = is_acc ? (1u << 4) : ((1u << 3) | (1u << 4));
    for (int i = 0; i < 5; ++i)
        if (!rt_lt_resolve_slot_view(st, hs[i], offs[i], hoff[i], (allow_z & (1u << i)) != 0, &views[i], &ss[i],
                                     errcode, errbuf, errsz))
            return -1;
    if (is_acc && !ss[2]) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "%s: unknown accumulator C handle", verb);
        return -1;
    }
    return rt_cublaslt_exec_ex(st, key, is_prep, ss[0], ss[1], is_acc ? ss[2] : NULL, ss[is_acc ? 3 : 2],
                               ss[is_acc ? 4 : 3], is_acc ? NULL : ss[4],
                               is_acc ? (hs[4] != 0 || hoff[4]) : (hs[3] != 0 || hoff[3]),
                               !is_acc && (hs[4] != 0 || hoff[4]), NULL, errcode, errbuf, errsz);
}

#endif /* ALIEN_ML_RT_CUBLASLT_H */
