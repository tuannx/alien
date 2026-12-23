#ifndef ALIEN_ML_RT_PLAN_H
#define ALIEN_ML_RT_PLAN_H

#ifndef ALIEN_ML_HAVE_W6_PLAN_LEAVES
#error "ext/ml/rt_plan.h requires Wave W6-Plan freestanding Alien-S leaves (-DALIEN_ML_HAVE_W6_PLAN_LEAVES and rt_plan_leaves_{parse,graph,valid,exec}.o)"
#endif

#include <stddef.h>
#include "rt_common.h"
#include "rt_cuda_optim_guard.h" /* CR11-W3 */
#include "rt_cuda_cg_patch.h" /* CR11-W5 */

/* Daemon-Side Pre-Parsed Compiled Plans (PLAN_CREATE / PLAN_RUN / PLAN_FREE):
 * compiles an op sequence once into flat C structs with precomputed last-use expiry lists. */

#define RT_PLAN_MAX_OPS 16384
#ifndef RT_PLAN_MAX_IO
#define RT_PLAN_MAX_IO  4096
#endif
#define RT_PLAN_MAX_CG_BUFS (RT_PLAN_MAX_OPS + RT_PLAN_MAX_IO)
/* CR5-W1: the warm-up frees one buffer per op (plus the inputs) into cu_pool before capture. */
_Static_assert(RT_MAX_POOL >= RT_PLAN_MAX_OPS + RT_PLAN_MAX_IO,
               "cu_pool must hold a full plan's warm-up buffers so any plan can be graph-captured");

/* Per-session sink armed around one handle_plan_run call by fused bulk verbs. */
typedef struct {
    bool active, failed;
    int n_out, failed_at;
    uint64_t hs[RT_PLAN_MAX_IO];
    char code[64], msg[256];
} RtPlanSink;

/* Compact slot descriptor passed to signature-matching freestanding leaves. */
typedef struct { uint64_t ptr; int64_t len; uint32_t dtype, flags; } W6eSlotInfo;

/* Per-session non-aliasing scratch for plan compilation and execution (owned by RtState.plan_scratch). */
typedef struct {
    char *create_toks[RT_PLAN_MAX_IO + 16];
    RtPlanSink sink;
    char out_buf[RT_PLAN_MAX_IO * 22 + 16];
    CUdeviceptr slot_dst[RT_PLAN_MAX_IO];
    RtCudaCopy stage_copies[RT_PLAN_MAX_IO];
    RtCudaCopy out_copies[RT_PLAN_MAX_IO];
    RtSlot *run_in_slots[RT_PLAN_MAX_IO];
    W6eSlotInfo sig_info[RT_PLAN_MAX_IO];
    uint64_t run_out_hs[RT_PLAN_MAX_IO];
    int run_donate_slots[RT_PLAN_MAX_IO];
    uint64_t run_reg_h[RT_PLAN_MAX_OPS];
    uint64_t run_free_regs[RT_PLAN_MAX_OPS];
    size_t run_arena_rec_nbytes[RT_PLAN_MAX_OPS];
} RtPlanScratch;

/* Per-session lazily allocated scratch for optional CUDA Graph plan capture (owned by
 * RtState.plan_capture_scratch; freed in rt_cleanup_all_ex and ffi_fork_drop_abandoned_ctxs). */
typedef struct {
    RtSlot in_slots[RT_PLAN_MAX_IO];
    RtSlot *in_slot_ptrs[RT_PLAN_MAX_IO];
    uint64_t warm_reg_h[RT_PLAN_MAX_OPS];
    size_t warm_nbytes[RT_PLAN_MAX_OPS];
    int64_t warm_numel[RT_PLAN_MAX_OPS];
    RtDtype warm_dtype[RT_PLAN_MAX_OPS];
    bool warm_arena_elig[RT_PLAN_MAX_OPS];
    bool view_out_src[RT_PLAN_MAX_OPS];
    bool patch_in_ok[RT_PLAN_MAX_IO];
    bool patch_reg_ok[RT_PLAN_MAX_OPS];
    RtCgpBufDesc patch_desc[2 * RT_PLAN_MAX_IO];
} RtPlanCaptureScratch;

_Static_assert(((2 * RT_PLAN_MAX_IO) & ((2 * RT_PLAN_MAX_IO) - 1)) == 0,
               "2 * RT_PLAN_MAX_IO must be a power of 2 for patch segment tree scratch");

static inline RtPlanScratch *rt_plan_ensure_scratch(RtState *st) {
    if (!st) return NULL;
    if (st->plan_scratch) return (RtPlanScratch *)st->plan_scratch;
    return RT_SCRATCH_OOM_HIT(0) ? NULL : (RtPlanScratch *)(st->plan_scratch = calloc(1, sizeof(RtPlanScratch)));
}

static inline RtPlanCaptureScratch *rt_plan_ensure_capture_scratch(RtState *st) {
    if (!st) return NULL;
    if (st->plan_capture_scratch) return (RtPlanCaptureScratch *)st->plan_capture_scratch;
    return RT_SCRATCH_OOM_HIT(1) ? NULL : (RtPlanCaptureScratch *)(st->plan_capture_scratch = malloc(sizeof(RtPlanCaptureScratch)));
}
typedef enum {
    POP_FILL = 1,
    POP_ARANGE,
    POP_EW_UNARY,
    POP_EW_BINARY,
    POP_EW_TERNARY,
    POP_CAST,
    POP_COPY_STRIDED,
    POP_CONCAT2,
    POP_GEMM,
    POP_BMM,
    POP_BMM_EX,
    POP_REDUCE_AXIS,
    POP_GATHER,
    POP_SCATTER_ADD,
    POP_EMBEDDING_BAG,
    POP_EMBEDDING_BAG_BWD,
    POP_ROWWISE_ADAGRAD_STATE,
    POP_ROWWISE_ADAGRAD_PARAM,
    POP_JAGGED_TO_PADDED,
    POP_PADDED_TO_JAGGED,
    POP_ARGSORT,
    POP_BUCKETIZE,
    POP_UNIQUE_CONSECUTIVE,
    POP_HSTU_ATTN_FWD,
    POP_HSTU_ATTN_BWD,
    POP_TBE_FWD,
    POP_TBE_BWD_ADAGRAD,
    POP_TBE_QUANT_FWD,
    POP_INTERACT_DOT_FWD,
    POP_INTERACT_DOT_BWD,
    POP_QGEMM,
    POP_GEMM_EPI,
    POP_LAYERNORM_FWD,
    POP_LAYERNORM_BWD,
    POP_EW_CHAIN,
    POP_KERNEL_LAUNCH,
    POP_CPU_FUSED,
    POP_CPU_VERB,
    POP_PAGED_ATTN_APPEND,
    POP_ALLOC,
    POP_TOPK_F32,
    POP_QGATHER,
    /* CR10-W1: cuBLASLt / fused mma GEMM + bias + activation (LT_GEMM inside PLAN_BEGIN ... PLAN_END). */
    POP_LT_GEMM,
    /* CR11-W3: device-side NaN/Inf guard and conditional (no-op on non-finite) optimizer steps. */
    POP_GRAD_FINITE_INIT,
    POP_GRAD_FINITE_CHECK,
    POP_ADAMW_GUARDED,
    POP_ADAGRAD_GUARDED,
    POP_GUARD_STEP_ADVANCE,
    /* Generic INT8 quantized inference matmul (W8A16, W8A8 static/dynamic). */
    POP_QUANT_MATMUL,
    /* Fused multi-tensor GPU/CPU AdamW step (reuses alien_optim_adamw_f32, 1 launch for K tensors). */
    POP_ADAMW_MULTI,
    /* Fused multi-tensor GPU/CPU AMP BF16 AdamW step (reuses alien_optim_adamw_amp_bf16, 5-tuple). */
    POP_ADAMW_AMP_MULTI,
    /* Fused multi-tensor GPU/CPU global L2 grad norm + clip (reuses alien_optim_gnorm_{f32,bf16}). */
    POP_GRAD_NORM_MULTI,
    /* O(1) zero-copy sub-buffer offset view (VIEW <src> <dtype> <elem_offset> <numel>). */
    POP_VIEW,
    /* Batched multi-table EmbeddingBag fwd/bwd, coalesced RowwiseAdagrad, and multi-tensor Gram-Newton-Schulz Muon. */
    POP_EMB_BAG_MULTI,
    POP_EMB_BAG_BWD_MULTI,
    POP_RWAD_MULTI,
    POP_MUON_GNS_MULTI
} RtPlanOpKind;

static inline bool rt_plan_is_multi_op(RtPlanOpKind k) {
    return k == POP_ADAMW_MULTI || k == POP_ADAMW_AMP_MULTI || k == POP_GRAD_NORM_MULTI || k == POP_EMB_BAG_MULTI ||
           k == POP_EMB_BAG_BWD_MULTI || k == POP_RWAD_MULTI || k == POP_MUON_GNS_MULTI;
}

typedef enum {
    REF_NONE = 0,
    REF_REG = 1,
    REF_INPUT = 2,
    REF_HANDLE = 3
} RtRefKind;

typedef struct {
    uint8_t kind;
    int32_t idx;
    uint64_t handle;
} RtPlanRef;

typedef struct {
    uint8_t arg_kind; /* 'r'=1, 'w'=2, 's'=3 */
    RtDtype dtype;
    RtPlanRef ref;    /* for 'r' / 'w' */
    AlienArg scalar;  /* for 's' */
    bool writes_ext;
} RtPlanKernelArg;

typedef struct {
    int kid;
    uint32_t gx, gy, gz, bx, by, bz;
    uint32_t smem_bytes;
    bool checked;
    int nargs;
    RtPlanKernelArg args[48];
} RtPlanKernelLaunch;

#define RT_CPU_FUSED_REGS 32
#define RT_CPU_FUSED_MAX_SUMS 2

typedef enum {
    CF_INPUT, CF_LITERAL, CF_SUM,
    CF_ADD, CF_SUB, CF_MUL, CF_DIV,
    CF_NEG, CF_ABS, CF_SQRT, CF_RSQRT, CF_RELU,
    CF_EXP, CF_TANH, CF_SIGMOID, CF_SILU, CF_GELU,
    CF_LITERAL64, CF_WIDEN, CF_NARROW
} RtCpuFusedOpcode;

/* The low bit denotes varying columns; the high bit denotes varying rows. */
enum { CF_SCALAR = 0, CF_COL = 1, CF_ROW = 2, CF_MATRIX = 3 };

typedef union { float f32; double f64; } RtCpuFusedValue;

typedef struct {
    uint8_t code, a, b, layout;
    bool wide, splat;
    uint8_t wide_sum_input; /* source register + 1 for a direct widened row sum */
    bool wide_sum_square;
    uint16_t input;
    RtCpuFusedValue literal;
    uint32_t tiles;
} RtCpuFusedInsn;

typedef struct {
    int64_t rows, cols;
    int count, n_row_insns;
    uint8_t row_insns[RT_CPU_FUSED_REGS];
    RtCpuFusedInsn insns[RT_CPU_FUSED_REGS];
} RtCpuFused;

typedef struct {
    int ntoks;
    int nrefs;
    uint8_t ref_pos[8];
    char toks[24][48];
} RtCpuVerbOp;

typedef struct {
    RtPlanOpKind kind;
    RtDtype dtype;
    char sub_op[24];
    RtPlanRef refs[8];
    AlienArg scalar;
    int64_t dims[8];
    int64_t shape[8];
    int64_t in_st[8];
    int64_t out_st[8];
    double fparams[4];
    RtPlanKernelLaunch *klaunch;
    const uint64_t *run_count_ptr;
    RtEwChainSpec *ew_chain;
    RtCpuFused *cpu_fused;
    RtCpuVerbOp *cpu_verb;
    /* Plan-owned device scratch for CUDA ops whose captured graph needs stable buffers
     * (TBE_BWD_ADAGRAD hash / gradient rows); NULL on the CPU backend. */
    RtCudaScratch *dscratch;
    /* CR10-W1: POP_LT_GEMM route memo, decided by eager runs (the pre-capture warm-up included) and
     * replayed verbatim inside capture: 0 unknown, 1 cuBLASLt / fused mma, 2 cuBLAS + epilogue kernels. */
    int *lt_route;
    /* CR11-W3: literal hyperparameters of a guarded optimizer op (NULL for every other op). */
    RtOgCfg *og_cfg;
    /* Fused multi-tensor AdamW step descriptor & refs (POP_ADAMW_MULTI only). */
    struct RtPlanAdamwMulti *adamw_multi;
} RtPlanOp;

#define RT_PLAN_ADAMW_MULTI_MAX_K 512
/* Bind only steady-state plans: one recapture is amortized over the long replay tail. */
#define RT_PLAN_BIND_STREAK 16
#define RT_PLAN_ADAMW_MULTI_ALLOWED_FLAGS \
    (RT_OPTIM_F_USE_NORM | RT_OPTIM_F_USE_SCALER | RT_OPTIM_F_DECOUPLED | RT_OPTIM_F_ZERO_GRAD | RT_OPTIM_F_LR_FROM_STATE | RT_OPTIM_F_NO_ADVANCE)

struct RtPlanAdamwMulti {
    RtPlanRef state_ref;
    int k, nrefs;
    RtPlanRef *refs;
    int64_t *dims;
    double lr, beta1, beta2, eps, wd, max_norm;
    uint32_t flags, gy, eager_gy;
    bool is_gnorm, is_amp;
    uint64_t *host_desc, *eager_host_desc;
    size_t host_desc_bytes, eager_host_desc_bytes;
    uint64_t blk_off, part_off, chunk, eager_blk_off, eager_part_off, eager_chunk;
    uint32_t n_blocks, eager_n_blocks;
    bool desc_uploaded, desc_pending_flush, eager_uploaded;
    RtCudaScratch eager_dscratch;
};

typedef struct {
    CUdeviceptr dev_ptr;
    size_t alloc_bytes;
} RtPlanCgBuf;

typedef struct {
    uint8_t *k, *v, *saved;
    size_t heads, head_bytes, head_stride;
} RtPlanKvUndo;

typedef struct {
    RtPlanKvUndo *entries;
    uint8_t *next;
    size_t used;
} RtPlanKvTxn;

struct RtCompiledPlan {
    int id;
    int n_inputs;
    int n_outputs;
    int n_ops;
    int *out_regs;
    int *expire_head;
    int *expire_next;
    int *optim_ops;
    int n_optim_ops;
    RtPlanOp *ops;
    bool has_paged_append;
    /* Sized once from validated CPU pools; records are live only within PLAN_RUN. */
    RtPlanKvUndo *kv_undo;
    uint8_t *kv_undo_data;
    /* CUDA Graph auto-capture/replay state (torch.compile reduce-overhead parallel).
     * cgraph_enable is set at PLAN_CREATE when the plan is CUDA-safe and
     * ALIEN_ML_PLAN_CGRAPH != "0"; cg_disabled is sticky-set on any capture failure
     * and forces eager fall-back on every subsequent PLAN_RUN. */
    bool cgraph_enable;
    bool cg_captured;
    bool cg_disabled;
    bool cg_tf32;
    bool has_adamw_multi_in_ref;
    /* CR9-W3: compute epoch closed by the newest PLAN_RUN ASYNC replay (0 = none). Until a join proves it
     * complete, freeing the graph or its plan-owned buffers first joins the stream. */
    uint64_t cg_async_epoch;
    /* The stream that replay was queued on (always the session default stream: ASYNC is refused once
     * other streams exist) and whether it is still unjoined. A run, free or recapture of this plan on
     * any other stream first joins it, since the plan's staging, output and scratch buffers are single. */
    CUstream cg_async_stream;
    CUevent cg_async_ev;
    bool cg_async_ev_recorded;
    bool cg_async_pending;
    /* Set at PLAN_CREATE when a run updates caller-visible tensors in place (TBE_BWD_ADAGRAD on
     * non-register weights / accumulators): once its graph launched, a run is never retried. */
    bool cg_mutates_ext;
    /* Cached O(1) flags for POP_ALLOC ZERO_ONCE persistent scratch: has_zero_once is fixed at
     * PLAN_CREATE; zero_once_dirty is set on error/abort and cleared only by rt_plan_zero_once_reset. */
    bool has_zero_once;
    bool zero_once_dirty;
    uint64_t cg_captures;
    uint64_t cg_replays;
    /* CR5-W1: rerouted column-reduction launches of successful eager / capture runs (counted when
     * the run completes, so an abandoned capture and its eager rerun count once). */
    uint64_t colred_launches;
    uint64_t run_count;
    /* Persistent CUDA Graph resources and per-input signature so a shape change
     * triggers a clean re-capture. All dev_ptrs are owned by the plan and freed
     * on rt_plan_free_struct via cuMemFree_v2 (never returned to the pool). */
    CUgraphExec cg_exec;
    int cg_n_in;
    RtPlanCgBuf cg_in_bufs[RT_PLAN_MAX_IO];
    size_t cg_in_nbytes[RT_PLAN_MAX_IO];
    int64_t cg_in_numel[RT_PLAN_MAX_IO];
    RtDtype cg_in_dtype[RT_PLAN_MAX_IO];
    int cg_n_out;
    RtPlanCgBuf cg_out_bufs[RT_PLAN_MAX_IO];
    size_t cg_out_nbytes[RT_PLAN_MAX_IO];
    int64_t cg_out_numel[RT_PLAN_MAX_IO];
    RtDtype cg_out_dtype[RT_PLAN_MAX_IO];
    int cg_n_scratch;
    RtPlanCgBuf cg_scratch_bufs[RT_PLAN_MAX_CG_BUFS];
    /* Zero-copy replay. A staged input is copied into the plan-owned cg_in_bufs[i] before every
     * replay; a bound input is read in place at the caller address captured in cg_in_ptrs[i],
     * so a replay may run only while that run's input slot still sits at exactly that address
     * (same signature, live handle). Graph-safe plans never write their inputs (see
     * rt_plan_is_cgraph_safe), so in-place reads match the staged snapshot bit for bit. */
    CUdeviceptr cg_in_ptrs[RT_PLAN_MAX_IO];
    bool cg_in_bound[RT_PLAN_MAX_IO];
    /* Bind policy: inputs whose caller address held for RT_PLAN_BIND_STREAK consecutive runs are
     * bound by one recapture; an input that later moves is recaptured staged and never bound
     * again, and a second move disables binding for the plan (at most 3 extra captures). */
    bool cg_bind_want[RT_PLAN_MAX_IO];
    bool cg_bind_never[RT_PLAN_MAX_IO];
    CUdeviceptr cg_last_ptr[RT_PLAN_MAX_IO];
    uint32_t cg_ptr_streak[RT_PLAN_MAX_IO];
    bool cg_bind_enable;
    bool cg_bind_pending;
    uint64_t cg_binds, cg_unbinds, cg_in_copies, cg_in_skipped;
    /* Captures forced by the bind policy (a pending bind or a moved bound input), as opposed to
     * captures caused by a first run or a signature change (cg_captures counts both). */
    uint64_t cg_bind_captures;
    /* Copy source of each replay output: cg_out_bufs[cg_out_src[j]]. A duplicate output entry
     * (two outputs naming one register) points at the entry that owns the buffer; ownership for
     * rt_plan_cg_destroy stays in cg_out_bufs (the duplicate's dev_ptr is 0). */
    int cg_out_src[RT_PLAN_MAX_IO];
    /* Remaining replay copies (staged inputs, outputs) go through one batch-copy launch per 128
     * (ALIEN_ML_PLAN_CG_BATCH_COPY=0 keeps one cuMemcpyDtoDAsync_v2 per buffer). */
    bool cg_bcopy_enable;
    uint64_t cg_copy_batches;
    /* Zero-copy pointer patching (rt_cuda_cg_patch.h, opt-in: ALIEN_ML_PLAN_CG_PATCH=1, PLAN_CG_PATCH or
     * RT_DLPACK_RUN_CG_PATCH). Patch buffer b < cg_n_in is input b, the rest are outputs b - cg_n_in.
     * cg_zc_in / cg_zc_out mark the buffers this launch reads or writes in place at the caller's address;
     * cg_patch_release frees the staging buffers patching made idle once the first launch completed
     * (they are re-allocated on demand when a later launch has to stage). */
    RtCgPatch *cg_patch;
    bool cg_patch_enable;
    bool cg_patch_release;
    bool cg_zc_in[RT_PLAN_MAX_IO];
    bool cg_zc_out[RT_PLAN_MAX_IO];
    int cg_patch_n_in, cg_patch_n_out;
    uint64_t cg_patch_hits, cg_patch_fallbacks, cg_d2d_bytes_saved;
    uint64_t cg_patch_released;
    /* Per-plan CPU static scratch arena state (greedy interval packing). */
    int *last_use;
    bool *is_out;
    bool arena_enable;
    bool arena_built;
    void *arena_buf;
    size_t arena_bytes;
    size_t *arena_off;
    size_t *arena_nbytes;
    int arena_n_in;
    size_t arena_in_nbytes[RT_PLAN_MAX_IO];
    int64_t arena_in_numel[RT_PLAN_MAX_IO];
    RtDtype arena_in_dtype[RT_PLAN_MAX_IO];
    uint64_t arena_runs;
    uint64_t arena_builds;
    uint64_t arena_last_host_allocs;
    uint64_t arena_sig_mismatches;
    bool arena_paused;
    uint64_t arena_steady_streak;
    int arena_last_n_in;
    size_t arena_last_in_nbytes[RT_PLAN_MAX_IO];
    int64_t arena_last_in_numel[RT_PLAN_MAX_IO];
    RtDtype arena_last_in_dtype[RT_PLAN_MAX_IO];
    /* Pre-allocated quarantine chunk transferred on poisoned/stuck teardown with 0 malloc/realloc. */
    RtCublasStuckChunk *cg_qchunk;
    /* Interval-packing GPU scratch arena (256B-aligned) for CUDA Graph capture. */
    bool cg_arena_enable;
    CUdeviceptr cg_arena_dev;
    size_t cg_arena_bytes;
    size_t cg_arena_raw_bytes;
    int cg_arena_slots;
    size_t *cg_arena_off;
    size_t *cg_arena_nbytes;
    RtDtype *cg_arena_dtype;
    size_t cg_arena_max_bytes;   /* ALIEN_ML_PLAN_CUDA_ARENA_MAX_BYTES */
    uint64_t cg_arena_fallbacks; /* non-arena re-warms */
};

/* Wave W6-Plan freestanding Alien-S leaf ABI structs, hidden C prototypes, and static pins. */
#if defined(__GNUC__) || defined(__clang__)
#define RT_W6_HIDDEN __attribute__((visibility("hidden")))
#else
#define RT_W6_HIDDEN
#endif

typedef struct { uint32_t off, slen; } W6pSpan;
typedef struct { int64_t off_k, n_inputs, cur_op, opt_flag; RtPlanRef ref; } W6pRefCoreIo;
typedef struct { uint32_t insn_idx, wide, tok_off, tok_len; } W6pCfLit;
typedef struct { int64_t ntoks, n_inputs, cur_off_k, pad; RtCpuFused cf; W6pCfLit lits[32]; uint8_t tmp[56]; } W6pCfIo;
typedef struct { W6pRefCoreIo ref_io; uint32_t arg_kind, dtype, writes_ext, val_off, val_len, pad; } W6pKlArgIo;
typedef struct {
    W6pRefCoreIo ref_io;
    int64_t ntoks, is_cuda, k_out;
    uint64_t flags_out;
    int64_t has_in_out, pad;
    RtPlanRef state_ref;
    uint8_t pad2[16];
    W6pSpan spans[2060];
    RtPlanRef refs[2048];
} W6pAdamwIo;
typedef struct {
    W6pRefCoreIo ref_io;
    int64_t ntoks, is_cuda, k_out;
    uint64_t flags_out;
    int64_t has_in_out, pad;
    RtPlanRef state_ref;
    uint8_t pad2[16];
    W6pSpan spans[2572];
    RtPlanRef refs[2560];
} W6pAdamwAmpIo;
typedef struct { int64_t n; uint64_t align, redzone, max_bytes; int64_t odd_half_pad, pad0; uint64_t total, raw_sum; int64_t slots; } W5aArenaIo;
typedef struct { int64_t last_use; uint64_t nbytes; int64_t numel, flags; } W5aArenaItem;
typedef struct { uint64_t base, end; int64_t is_write; } RtAdamwSpan;
typedef struct { int64_t k, is_amp; uint64_t def_wd_bits, magic_kind, words, blk_off, chunk, nblk; } W5aAdamwIo;
typedef struct { int64_t numel; uint64_t p[5]; } W5aAdamwIn;
typedef struct {
    uint32_t kind, dtype;
    RtPlanRef refs[8];
    int64_t dims[8], shape[8], src_strides[8], dst_strides[8];
    uint32_t sub_tok, flags, n_fs, err_sub, fs_tok[8], fs_dst[8], fs_dt[8];
    uint32_t kl_smem, kl_kid, kl_grid[3], kl_block[3], kl_check, kl_nargs;
} W6pOpOut;
typedef struct {
    W6pRefCoreIo ref_io;
    int64_t ntoks, is_cuda, max_kernels;
    uint32_t vid, ref_cmd;
    W6pOpOut out;
    uint8_t pad[16];
    W6pSpan spans[RT_PLAN_MAX_IO + 16];
} W6pOpIo;
typedef struct {
    uint8_t seen_bits[2048];
    W6pSpan tok_spans[4112];
    int32_t out_regs[RT_PLAN_MAX_IO];
    W6pSpan op_lines[RT_PLAN_MAX_OPS];
} W6pHdrWork;
typedef struct { uint32_t is_gnorm, flags, state_idx, pad; } W6vOptimStep;
typedef struct { uint32_t pend, exact, skip_seen, pad; uint64_t nr, ar, step_ub, sb0, smin, smax; } W6vOptimState;
typedef struct { uint64_t dev_ptr, nbytes, slot_id; } W6vAliasRec;
typedef struct {
    int64_t ntoks, n_inputs, cur_op, pad;
    RtPlanRef refs[8];
    RtCpuVerbOp cv;
    W6pSpan spans[24];
    uint64_t scratch[3];
} W6eCpuVerbIo;
typedef struct {
    int nsh;
    RtOptimStateReg *regs[RT_OPTIM_MAX_STATES];
    W6vOptimState states[RT_OPTIM_MAX_STATES];
} RtPlanOptimTxn;

/* Static ABI pins for every leaf-consumed C struct (sizeof + offsetof) and mirrored enum/cap constant. */
_Static_assert(sizeof(W6pSpan) == 8 && offsetof(W6pSpan, slen) == 4 &&
               sizeof(RtPlanRef) == 16 && offsetof(RtPlanRef, idx) == 4 && offsetof(RtPlanRef, handle) == 8,
               "Span/Ref ABI");
_Static_assert(sizeof(W6pRefCoreIo) == 48 && offsetof(W6pRefCoreIo, ref) == 32, "ParseIo ABI");
_Static_assert(sizeof(RtCpuFusedInsn) == 32 && offsetof(RtCpuFusedInsn, code) == 0 &&
               offsetof(RtCpuFusedInsn, a) == 1 && offsetof(RtCpuFusedInsn, b) == 2 &&
               offsetof(RtCpuFusedInsn, layout) == 3 && offsetof(RtCpuFusedInsn, wide) == 4 &&
               offsetof(RtCpuFusedInsn, splat) == 5 && offsetof(RtCpuFusedInsn, wide_sum_input) == 6 &&
               offsetof(RtCpuFusedInsn, wide_sum_square) == 7 && offsetof(RtCpuFusedInsn, input) == 8 &&
               offsetof(RtCpuFusedInsn, literal) == 16 && offsetof(RtCpuFusedInsn, tiles) == 24 &&
               sizeof(RtCpuFused) == 1080 && offsetof(RtCpuFused, rows) == 0 &&
               offsetof(RtCpuFused, cols) == 8 && offsetof(RtCpuFused, count) == 16 &&
               offsetof(RtCpuFused, n_row_insns) == 20 && offsetof(RtCpuFused, row_insns) == 24 &&
               offsetof(RtCpuFused, insns) == 56 && sizeof(W6pCfIo) == 1680,
               "CpuFused ABI");
_Static_assert(sizeof(W6pKlArgIo) == 72 && sizeof(W6pAdamwIo) == 49376 &&
               sizeof(W6pAdamwAmpIo) == 61664 && offsetof(W6pAdamwAmpIo, refs) == 20704 &&
               sizeof(W5aArenaIo) == 72 && sizeof(W5aArenaItem) == 32 && sizeof(RtAdamwSpan) == 24 &&
               sizeof(W5aAdamwIo) == 64 && sizeof(W5aAdamwIn) == 48 &&
               sizeof(W6pOpOut) == 544 && offsetof(W6pOpIo, spans) == 640 &&
               offsetof(W6pHdrWork, op_lines) == 51328,
               "OpIo/Hdr ABI");
_Static_assert(sizeof(RtCgpBufDesc) == 32 && offsetof(RtCgpBufDesc, cand) == 24 &&
               sizeof(RtCgpInterval) == 24 && offsetof(RtCgpInterval, idx) == 16 &&
               sizeof(RtCudaCopy) == 24 && offsetof(RtCudaCopy, dst) == 0 &&
               offsetof(RtCudaCopy, src) == 8 && offsetof(RtCudaCopy, nbytes) == 16 &&
               sizeof(RtPlanCgBuf) == 16 &&
               offsetof(RtPlanCgBuf, dev_ptr) == 0 && offsetof(RtPlanCgBuf, alloc_bytes) == 8,
               "Cgp/Copy/CgBuf ABI");
_Static_assert(sizeof(bool) == 1 && sizeof(W6vOptimStep) == 16 && sizeof(W6vOptimState) == 64 &&
               sizeof(W6vAliasRec) == 24 && offsetof(W6vAliasRec, slot_id) == 16 &&
               sizeof(W6eSlotInfo) == 24 && offsetof(W6eSlotInfo, flags) == 20 &&
               RT_HANDLE_SLOT_BITS == 15 && RT_PLAN_MAX_CG_BUFS == 20480 &&
               RT_PLAN_ADAMW_MULTI_MAX_K == 512 && RT_PLAN_BIND_STREAK == 16,
               "Valid/Alias/SlotInfo ABI");
_Static_assert(sizeof(AlienArg) == 32 && offsetof(AlienArg, kind) == 0 &&
               offsetof(AlienArg, dtype) == 4 && offsetof(AlienArg, ptr) == 8 &&
               offsetof(AlienArg, len) == 16 && offsetof(AlienArg, val) == 24 &&
               sizeof(RtCpuVerbOp) == 1168 && offsetof(RtCpuVerbOp, ntoks) == 0 &&
               offsetof(RtCpuVerbOp, nrefs) == 4 && offsetof(RtCpuVerbOp, ref_pos) == 8 &&
               offsetof(RtCpuVerbOp, toks) == 16 &&
               sizeof(W6eCpuVerbIo) == 1544 && offsetof(W6eCpuVerbIo, refs) == 32 &&
               offsetof(W6eCpuVerbIo, cv) == 160 && offsetof(W6eCpuVerbIo, spans) == 1328,
               "Exec ABI");
_Static_assert(sizeof(RtPlanKernelArg) == 64 && offsetof(RtPlanKernelArg, arg_kind) == 0 &&
               offsetof(RtPlanKernelArg, dtype) == 4 && offsetof(RtPlanKernelArg, ref) == 8 &&
               offsetof(RtPlanKernelArg, scalar) == 24 && offsetof(RtPlanKernelArg, writes_ext) == 56 &&
               sizeof(RtPlanKernelLaunch) == 3112 && offsetof(RtPlanKernelLaunch, kid) == 0 &&
               offsetof(RtPlanKernelLaunch, gx) == 4 && offsetof(RtPlanKernelLaunch, gy) == 8 &&
               offsetof(RtPlanKernelLaunch, gz) == 12 && offsetof(RtPlanKernelLaunch, bx) == 16 &&
               offsetof(RtPlanKernelLaunch, by) == 20 && offsetof(RtPlanKernelLaunch, bz) == 24 &&
               offsetof(RtPlanKernelLaunch, smem_bytes) == 28 && offsetof(RtPlanKernelLaunch, checked) == 32 &&
               offsetof(RtPlanKernelLaunch, nargs) == 36 && offsetof(RtPlanKernelLaunch, args) == 40,
               "KLaunch ABI");
_Static_assert(sizeof(RtPlanOp) == 552 && offsetof(RtPlanOp, kind) == 0 && offsetof(RtPlanOp, dtype) == 4 &&
               offsetof(RtPlanOp, sub_op) == 8 && offsetof(RtPlanOp, refs) == 32 &&
               offsetof(RtPlanOp, scalar) == 160 && offsetof(RtPlanOp, dims) == 192 &&
               offsetof(RtPlanOp, shape) == 256 && offsetof(RtPlanOp, in_st) == 320 &&
               offsetof(RtPlanOp, out_st) == 384 && offsetof(RtPlanOp, fparams) == 448 &&
               offsetof(RtPlanOp, klaunch) == 480 && offsetof(RtPlanOp, ew_chain) == 496 &&
               offsetof(RtPlanOp, cpu_fused) == 504 && offsetof(RtPlanOp, cpu_verb) == 512 &&
               offsetof(RtPlanOp, dscratch) == 520 && offsetof(RtPlanOp, adamw_multi) == 544,
               "RtPlanOp ABI");
_Static_assert(sizeof(RtSlot) == 224 && offsetof(RtSlot, in_use) == 0 && offsetof(RtSlot, next_free) == 4 &&
               offsetof(RtSlot, gen) == 8 && offsetof(RtSlot, epoch) == 16 && offsetof(RtSlot, dtype) == 20 &&
               offsetof(RtSlot, numel) == 24 && offsetof(RtSlot, nbytes) == 32 &&
               offsetof(RtSlot, alloc_bytes) == 40 && offsetof(RtSlot, is_cuda) == 48 &&
               offsetof(RtSlot, is_kv_pool) == 49 && offsetof(RtSlot, arena_owned) == 51 &&
               offsetof(RtSlot, is_mmap) == 52 && offsetof(RtSlot, mmap_writable) == 53 &&
               offsetof(RtSlot, is_readonly) == 54 && offsetof(RtSlot, is_optim_state) == 56 &&
               offsetof(RtSlot, kv_meta.num_blocks) == 64 && offsetof(RtSlot, kv_meta.n_kv_heads) == 72 &&
               offsetof(RtSlot, kv_meta.block_size) == 80 && offsetof(RtSlot, kv_meta.head_dim) == 88 &&
               offsetof(RtSlot, host_ptr) == 96 && offsetof(RtSlot, dev_ptr) == 104 &&
               offsetof(RtSlot, is_external) == 128 && offsetof(RtSlot, last_use_epoch) == 160,
               "RtSlot ABI");
_Static_assert(sizeof(RtCompiledPlan) == 905736 &&
               offsetof(RtCompiledPlan, cg_captured) == 89 && offsetof(RtCompiledPlan, cg_tf32) == 91 &&
               offsetof(RtCompiledPlan, cg_async_ev) == 112 && offsetof(RtCompiledPlan, cg_async_pending) == 121 &&
               offsetof(RtCompiledPlan, cg_exec) == 160 && offsetof(RtCompiledPlan, cg_n_in) == 168 &&
               offsetof(RtCompiledPlan, cg_in_bufs) == 176 && offsetof(RtCompiledPlan, cg_in_nbytes) == 65712 &&
               offsetof(RtCompiledPlan, cg_in_numel) == 98480 && offsetof(RtCompiledPlan, cg_in_dtype) == 131248 &&
               offsetof(RtCompiledPlan, cg_n_out) == 147632 && offsetof(RtCompiledPlan, cg_out_bufs) == 147640 &&
               offsetof(RtCompiledPlan, cg_out_nbytes) == 213176 && offsetof(RtCompiledPlan, cg_out_numel) == 245944 &&
               offsetof(RtCompiledPlan, cg_out_dtype) == 278712 && offsetof(RtCompiledPlan, cg_n_scratch) == 295096 &&
               offsetof(RtCompiledPlan, cg_scratch_bufs) == 295104 && offsetof(RtCompiledPlan, cg_in_ptrs) == 622784 &&
               offsetof(RtCompiledPlan, cg_in_bound) == 655552 && offsetof(RtCompiledPlan, cg_bind_want) == 659648 &&
               offsetof(RtCompiledPlan, cg_bind_never) == 663744 && offsetof(RtCompiledPlan, cg_last_ptr) == 667840 &&
               offsetof(RtCompiledPlan, cg_ptr_streak) == 700608 && offsetof(RtCompiledPlan, cg_bind_enable) == 716992 &&
               offsetof(RtCompiledPlan, cg_bind_pending) == 716993 && offsetof(RtCompiledPlan, cg_binds) == 717000 &&
               offsetof(RtCompiledPlan, cg_unbinds) == 717008 && offsetof(RtCompiledPlan, cg_in_copies) == 717016 &&
               offsetof(RtCompiledPlan, cg_in_skipped) == 717024 && offsetof(RtCompiledPlan, cg_out_src) == 717040 &&
               offsetof(RtCompiledPlan, cg_patch) == 733440 && offsetof(RtCompiledPlan, cg_patch_enable) == 733448 &&
               offsetof(RtCompiledPlan, cg_patch_release) == 733449 && offsetof(RtCompiledPlan, cg_zc_in) == 733450 &&
               offsetof(RtCompiledPlan, cg_zc_out) == 737546 && offsetof(RtCompiledPlan, cg_patch_n_in) == 741644 &&
               offsetof(RtCompiledPlan, cg_patch_n_out) == 741648 && offsetof(RtCompiledPlan, cg_patch_hits) == 741656 &&
               offsetof(RtCompiledPlan, cg_patch_fallbacks) == 741664 &&
               offsetof(RtCompiledPlan, cg_d2d_bytes_saved) == 741672 &&
               offsetof(RtCompiledPlan, cg_patch_released) == 741680 &&
               offsetof(RtCompiledPlan, arena_built) == 741705 && offsetof(RtCompiledPlan, arena_n_in) == 741744 &&
               offsetof(RtCompiledPlan, arena_in_nbytes) == 741752 && offsetof(RtCompiledPlan, arena_in_numel) == 774520 &&
               offsetof(RtCompiledPlan, arena_in_dtype) == 807288 && offsetof(RtCompiledPlan, arena_runs) == 823672 &&
               offsetof(RtCompiledPlan, arena_sig_mismatches) == 823696 &&
               offsetof(RtCompiledPlan, arena_paused) == 823704 &&
               offsetof(RtCompiledPlan, arena_steady_streak) == 823712 &&
               offsetof(RtCompiledPlan, arena_last_n_in) == 823720 &&
               offsetof(RtCompiledPlan, arena_last_in_nbytes) == 823728 &&
               offsetof(RtCompiledPlan, arena_last_in_numel) == 856496 &&
               offsetof(RtCompiledPlan, arena_last_in_dtype) == 889264,
               "RtCompiledPlan ABI");
_Static_assert(DT_F32 == 0 && DT_F64 == 1 && DT_I32 == 2 && DT_U32 == 3 && DT_I64 == 4 &&
               DT_U64 == 5 && DT_BOOL == 6 && DT_F16 == 7 && DT_BF16 == 8 && DT_U8 == 9 &&
               REF_NONE == 0 && REF_REG == 1 && REF_INPUT == 2 && REF_HANDLE == 3,
               "Dtype/Ref enums");
_Static_assert(POP_FILL == 1 && POP_ARANGE == 2 && POP_EW_UNARY == 3 && POP_EW_BINARY == 4 &&
               POP_EW_TERNARY == 5 && POP_CAST == 6 && POP_COPY_STRIDED == 7 && POP_CONCAT2 == 8 &&
               POP_GEMM == 9 && POP_BMM == 10 && POP_BMM_EX == 11 && POP_REDUCE_AXIS == 12 &&
               POP_GATHER == 13 && POP_SCATTER_ADD == 14 && POP_EMBEDDING_BAG == 15 &&
               POP_EMBEDDING_BAG_BWD == 16 && POP_ROWWISE_ADAGRAD_STATE == 17 &&
               POP_ROWWISE_ADAGRAD_PARAM == 18 && POP_JAGGED_TO_PADDED == 19 &&
               POP_PADDED_TO_JAGGED == 20 && POP_ARGSORT == 21 && POP_BUCKETIZE == 22 &&
               POP_UNIQUE_CONSECUTIVE == 23 && POP_HSTU_ATTN_FWD == 24 && POP_HSTU_ATTN_BWD == 25 &&
               POP_TBE_FWD == 26 && POP_TBE_BWD_ADAGRAD == 27 && POP_TBE_QUANT_FWD == 28 &&
               POP_INTERACT_DOT_FWD == 29 && POP_INTERACT_DOT_BWD == 30 && POP_QGEMM == 31 &&
               POP_GEMM_EPI == 32 && POP_LAYERNORM_FWD == 33 && POP_LAYERNORM_BWD == 34 &&
               POP_EW_CHAIN == 35 && POP_KERNEL_LAUNCH == 36 && POP_CPU_FUSED == 37 &&
               POP_CPU_VERB == 38 && POP_PAGED_ATTN_APPEND == 39 && POP_ALLOC == 40 &&
               POP_TOPK_F32 == 41 && POP_QGATHER == 42 && POP_LT_GEMM == 43 &&
               POP_GRAD_FINITE_INIT == 44 && POP_GRAD_FINITE_CHECK == 45 && POP_ADAMW_GUARDED == 46 &&
               POP_ADAGRAD_GUARDED == 47 && POP_GUARD_STEP_ADVANCE == 48 && POP_QUANT_MATMUL == 49 &&
               POP_ADAMW_MULTI == 50 && POP_ADAMW_AMP_MULTI == 51 && POP_GRAD_NORM_MULTI == 52 &&
               POP_VIEW == 53 && POP_EMB_BAG_MULTI == 54 && POP_EMB_BAG_BWD_MULTI == 55 &&
               POP_RWAD_MULTI == 56 && POP_MUON_GNS_MULTI == 57,
               "OpKind enum");
_Static_assert(CF_INPUT == 0 && CF_LITERAL == 1 && CF_SUM == 2 && CF_ADD == 3 && CF_SUB == 4 &&
               CF_MUL == 5 && CF_DIV == 6 && CF_NEG == 7 && CF_ABS == 8 && CF_SQRT == 9 &&
               CF_RSQRT == 10 && CF_RELU == 11 && CF_EXP == 12 && CF_TANH == 13 && CF_SIGMOID == 14 &&
               CF_SILU == 15 && CF_GELU == 16 && CF_LITERAL64 == 17 && CF_WIDEN == 18 && CF_NARROW == 19 &&
               RT_TBE_FP8 == 9 && RT_QM_MODE_W8A16 == 0u && RT_QM_MODE_W8A8_STATIC == 1u &&
               RT_QM_MODE_W8A8_DYNAMIC == 2u,
               "CF/TBE/QM enums");
_Static_assert(RT_LT_NONE == 1 && RT_LT_RELU == 2 && RT_LT_BIAS == 4 && RT_LT_RELU_BIAS == 6 &&
               RT_LT_GELU == 32 && RT_LT_GELU_BIAS == 36 && RT_LT_RELU_AUX_BIAS == 134 &&
               RT_LT_DRELU_BGRAD == 152 && RT_LT_GELU_AUX_BIAS == 164 && RT_LT_DGELU_BGRAD == 208 &&
               RT_LT_BGRADB == 256 && RT_LT_SILU == 65537 && RT_LT_SILU_BIAS == 65540,
               "LtEpilogue enum");
_Static_assert(RT_OPTIM_STATE_LANES == 64 && RT_OPTIM_MAX_STATES == 64 &&
               RT_OPTIM_F_USE_NORM == 1u && RT_OPTIM_F_USE_SCALER == 2u && RT_OPTIM_F_DECOUPLED == 4u &&
               RT_OPTIM_F_ZERO_GRAD == 8u && RT_OPTIM_F_LR_FROM_STATE == 32u &&
               RT_OPTIM_F_NO_ADVANCE == 64u && RT_OPTIM_N_NO_FINALIZE == 2u &&
               RT_PLAN_ADAMW_MULTI_ALLOWED_FLAGS == 111u && RT_PLAN_MAX_OPS == 16384 &&
               RT_PLAN_MAX_IO == 4096 && RT_MAX_SLOTS == 32768 && RT_OG_MAX_STATIC_STEP == 10000000 &&
               RT_MAX_SLOT_BYTES == 68719476736ULL && RT_MAX_BLOB_READ_BYTES == 268435456u,
               "Optim/Plan caps");

extern int64_t w5a_cp_arena_pack(uint8_t *io, int64_t ilen, uint8_t *buf, int64_t blen, uint8_t *offs, int64_t olen);
extern int64_t w5a_cp_spans_ok(uint8_t *sp, int64_t slen, int64_t n);
extern int64_t w5a_cp_adamw_desc(uint8_t *io, int64_t ilen, const uint8_t *ins, int64_t inlen, uint8_t *desc, int64_t dlen);
typedef const void *W6R;
typedef void *W6W;
typedef int64_t W6I;
#define W6F(name, ...) extern W6I name(__VA_ARGS__) RT_W6_HIDDEN
W6F(w6p_parse_ref, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6p_parse_opt_ref, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6p_split_line_spans, W6R, W6I, W6W, W6I, W6I);
W6F(w6p_parse_plan_header, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6p_parse_cpu_fused, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6p_parse_klaunch_arg, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6p_parse_adamw_multi_refs, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6p_parse_op_line, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6g_arena_plan_pack, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6g_cg_alloc_idx_prep, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6g_segtree_build_static, W6W, W6I, W6W, W6I, W6I);
W6F(w6g_cgp_unique_query, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6g_cgp_scalar_clash, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6v_input_aliases_raw, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6v_adamw_hyper_ok, W6R, W6I, W6I);
W6F(w6v_adamw_validate_raw, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6v_adamw_desc_plan_raw, W6R, W6I, W6W, W6I);
W6F(w6v_adamw_desc_fill_raw, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6v_optim_rounds_step, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6v_paged_append_direct, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6v_donate_check_outputs, W6R, W6I, W6R, W6I, W6I);
W6F(w6v_lt_gemm_cpu_check, W6R, W6I, W6W, W6I);
W6F(w6v_cpu_fused_plan, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6v_tbe_sr_step_ok, W6R, W6I, W6I);
W6F(w6v_cg_slot_dsts, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6v_format_u64_into, W6W, W6I, W6R, W6I, W6W, W6I);
W6F(w6v_cg_out_from, W6R, W6I, W6R, W6I, W6I);
W6F(w6v_check_resident_refs, W6W, W6I, W6R, W6I, W6W, W6I);
W6F(w6v_resolve_don_bits, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6e_op_ref_spec, W6I);
W6F(w6e_klaunch_pack_args, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6e_gemm_bmm_dims, W6R, W6I, W6I, W6W, W6I);
W6F(w6e_cpu_verb_parse, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6e_pl_arena_safe, W6R, W6I, W6I);
W6F(w6e_pl_cgraph_safe, W6R, W6I, W6I);
W6F(w6e_pl_cg_preload_mask, W6R, W6I, W6I);
W6F(w6e_pl_post_graph, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6e_pl_cgp_clean, W6R, W6I, W6W, W6I);
W6F(w6e_pl_sig_match, W6R, W6I, W6R, W6I, W6I);
W6F(w6e_pl_cg_bind_moves, W6R, W6I, W6W, W6I, W6I);
W6F(w6e_pl_cg_bind_gate, W6R, W6I, W6W, W6I, W6I);
W6F(w6e_pl_cg_track_ptrs, W6R, W6I, W6W, W6I, W6I);
W6F(w6e_pl_cg_stage_plan, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6e_pl_cg_out_copy_plan, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6e_pl_arena_pre_step, W6W, W6I, W6I);
W6F(w6e_pl_arena_post_step, W6W, W6I, W6I);
W6F(w6e_pl_patch_synth_slots, W6R, W6I, W6W, W6I, W6I);
W6F(w6e_apply_op_out, W6R, W6I, W6W, W6I);
W6F(w6e_init_klaunch_hdr, W6R, W6I, W6W, W6I);
W6F(w6e_pl_ref_handles_live, W6R, W6I, W6W, W6I, W6I, W6I);
W6F(w6e_pl_cg_reset, W6W, W6I);
W6F(w6e_pl_cgp_release_collect, W6W, W6I, W6W, W6I);
W6F(w6e_pl_cg_apply_detach, W6W, W6I, W6W, W6I, W6W, W6I);
W6F(w6e_pl_kv_preflight_direct, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6e_pl_cgp_commit_ok, W6W, W6I, W6R, W6I);
W6F(w6e_alloc_zbytes, W6I, W6I, W6W, W6I);
W6F(w6e_pl_cgp_fill_scalars, W6R, W6I, W6W, W6I, W6I);
W6F(w6e_pl_cgp_build_descs, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6e_pl_eager_cpu_outs_ok, W6R, W6I, W6R, W6I, W6I);
W6F(w6e_init_borrowed_slot, W6W, W6I, W6R, W6I);
W6F(w6e_pl_holds_cuda, W6R, W6I, W6R, W6I, W6I);
W6F(w6e_cuda_strided_direct, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6e_pl_collect_free_regs, W6R, W6I, W6W, W6I, W6W, W6I);
W6F(w6e_op_mutates_ext, W6R, W6I, W6R, W6I, W6I);
W6F(w6e_pl_collect_wr_slots, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(w6e_resolve_in_handles, W6R, W6I, W6R, W6I, W6W, W6I);
W6F(pml_muon_plan, W6W, W6I, W6W, W6I);
W6F(pml_muon_cpu, W6R, W6I, W6I, W6W, W6I, W6W, W6I, W6W, W6I, W6W, W6I, W6W, W6I, W6R, W6I);
W6F(pml_gnorm_cpu, W6W, W6I, W6R, W6I, W6I, W6I, double);
W6F(pml_rwad_cpu, W6R, W6I, W6W, W6I, W6R, W6I, W6W, W6I, W6R, W6I, W6W, W6I, float, float, float);
#undef W6F

static inline bool rt_plan_env_eq(const char *k, char c) {
    const char *v = getenv(k);
    return v && v[0] == c && v[1] == '\0';
}

/* UB-free slot-table index lookup via uintptr_t (returns -1 for external/DLPack or synthetic slots). */
static inline int32_t rt_plan_slot_idx(const RtState *st, const RtSlot *s) {
    if (!st || !s) return -1;
    uintptr_t base = (uintptr_t)&st->slots[0];
    uintptr_t end = (uintptr_t)&st->slots[RT_MAX_SLOTS];
    uintptr_t p = (uintptr_t)s;
    if (p < base || p >= end || ((p - base) % sizeof(RtSlot)) != 0) return -1;
    return (int32_t)((p - base) / sizeof(RtSlot));
}

static void rt_w6_in_ptrs(RtSlot *const *in_slots, int ni, uint64_t *ptrs) {
    for (int i = 0; i < ni; ++i) ptrs[i] = in_slots[i] ? (uint64_t)in_slots[i]->dev_ptr : 0ULL;
}

/* Signature matcher over packed W6eSlotInfo descriptors: works identically for st->slots and
 * external DLPack run_in_slots (zero pointer UB, unconditionally zero-malloc even for ni > 64). */
static bool rt_w6_sig_match(RtState *st, const RtCompiledPlan *pl, RtSlot *const *in_slots, int ni, int mode) {
    if (!pl || ni < 0 || ni > RT_PLAN_MAX_IO) return false;
    W6eSlotInfo stk[64];
    if (ni == 0) stk[0] = (W6eSlotInfo){0};
    RtPlanScratch *ps = (ni <= 64 || !st) ? NULL : (RtPlanScratch *)st->plan_scratch;
    if (ni > 64 && !ps) return false;
    W6eSlotInfo *info = ni <= 64 ? stk : ps->sig_info;
    for (int i = 0; i < ni; ++i) {
        const RtSlot *s = in_slots[i];
        if (s) {
            info[i] = (W6eSlotInfo){
                .ptr = (uint64_t)s->nbytes,
                .len = s->numel,
                .dtype = (uint32_t)s->dtype,
                .flags = 2u | (s->is_cuda ? 1u : 0u),
            };
        } else {
            info[i] = (W6eSlotInfo){0};
        }
    }
    W6I mode_ni = ((W6I)mode << 32) | (W6I)(uint32_t)ni;
    return w6e_pl_sig_match(info, (W6I)ni * (W6I)sizeof(*info), pl, (W6I)sizeof(*pl), mode_ni) == 1;
}
/* A failed or aborted run (graph launch / replay, capture or eager op) may have stopped between the
 * TBE gradient accumulate / ZERO_ONCE kernel and its self-reset: force a re-zero before reuse. */
static void rt_plan_scratch_mark_dirty(RtCompiledPlan *pl) {
    if (!pl) return;
    if (pl->has_zero_once) pl->zero_once_dirty = true;
    for (int i = 0; pl->ops && i < pl->n_ops; ++i)
        if (pl->ops[i].dscratch) pl->ops[i].dscratch->dirty = true;
}

/* Strictly O(1): true iff any POP_ALLOC ZERO_ONCE persistent scratch in pl is marked dirty and
 * must be re-zeroed (by dropping the captured graph and running rt_plan_zero_once_reset) before
 * any CUDA Graph replay. */
static bool rt_plan_has_dirty_zero_once(const RtCompiledPlan *pl) {
    return pl && pl->zero_once_dirty;
}

/* CR9-W3: PLAN_RUN ASYNC may skip its join only on the session default stream with no user streams,
 * so the unjoined replay always sits on a stream that lives as long as the session. */
static bool rt_plan_async_allowed(const RtState *st) {
    const RtCudaStreamsState *ss = (const RtCudaStreamsState *)st->streams_state;
    return st->is_cuda && !st->is_inproc && !st->has_user_streams && (!ss || st->cu.stream == ss->default_stream);
}

/* CR9-W3: joins pl's unjoined PLAN_RUN ASYNC replay on the stream that launched it (not only the
 * selected one). False when the join failed; the session is then poisoned and nothing is freed. */
static bool rt_plan_async_join(RtState *st, RtCompiledPlan *pl) {
    if (!pl->cg_async_pending) return true;
    /* CGRAPH_BEGIN drained every stream before the capture began. */
    if (st->cu.is_capturing) return true;
    bool ok = !st->poisoned && st->is_cuda && st->cu.loaded;
    if (ok && pl->cg_async_ev_recorded && pl->cg_async_ev && st->cu.cuEventSynchronize) {
        ok = (!st->is_inproc && !st->has_user_streams && !st->dlpack_stream_active &&
              pl->cg_async_stream == st->cu.stream && pl->cg_async_epoch <= st->comp_completed_epoch) ||
             (st->cu.cuEventSynchronize(pl->cg_async_ev) == CUDA_SUCCESS);
    } else if (ok && pl->cg_async_stream == st->cu.stream) {
        ok = (!st->is_inproc && !st->has_user_streams && !st->dlpack_stream_active &&
              pl->cg_async_epoch <= st->comp_completed_epoch) ||
             rt_cuda_sync(st) == CUDA_SUCCESS;
    } else if (ok) {
        ok = pl->cg_async_stream == NULL
            ? (st->cu.cuStreamSynchronize(NULL) == CUDA_SUCCESS)
            : rt_streams_sync_handle(st, pl->cg_async_stream, NULL, NULL, 0);
    }
    if (!ok) { st->poisoned = true; return false; }
    pl->cg_async_pending = false;
    pl->cg_async_stream = NULL;
    pl->cg_async_ev_recorded = false;
    pl->cg_async_epoch = 0;
    return true;
}

/* CR11-W5: joins every plan's unjoined async replay (rt_cu_pool_join, before pooled blocks go back
 * to the driver). False when a join failed (the session is then poisoned). */
static bool rt_plan_join_async_all(RtState *st) {
    if (!st || !st->plan_async_maybe) return true;
    for (int i = 0; i < RT_MAX_PLANS; ++i) {
        RtCompiledPlan *pl = st->plans[i];
        if (pl && pl->cg_async_pending && !rt_plan_async_join(st, pl)) return false;
    }
    if (!st->cu.is_capturing) st->plan_async_maybe = false;
    return true;
}

/* Orders stream after pl's pending async replay using zero-host-stall cuStreamWaitEvent when
 * stream matches (guarding against ABA CUstream handle pointer reuse), or joins on the host
 * via rt_plan_async_join when switching streams or when event wait is unavailable/fails. */
static bool rt_plan_async_wait_stream(RtState *st, RtCompiledPlan *pl, CUstream stream) {
    if (!pl->cg_async_pending || st->cu.is_capturing) return true;
    if (pl->cg_async_stream == stream && pl->cg_async_ev_recorded && pl->cg_async_ev &&
        st->cu.cuStreamWaitEvent) {
        if (st->cu.cuStreamWaitEvent(stream, pl->cg_async_ev, 0u) == CUDA_SUCCESS) {
            return true;
        }
    }
    return rt_plan_async_join(st, pl);
}
/* Single transition point for pl->cg_exec so st->live_plan_cgraph_count stays exact across
 * both PLAN_RUN and DLPack capture/destroy/quarantine paths. */
static inline void rt_plan_cg_set_exec(RtState *st, RtCompiledPlan *pl, CUgraphExec exec) {
    if (!pl) return;
    bool was = pl->cg_exec != NULL;
    bool now = exec != NULL;
    pl->cg_exec = exec;
    if (st && was != now) {
        if (now) st->live_plan_cgraph_count++;
        else if (st->live_plan_cgraph_count > 0) st->live_plan_cgraph_count--;
    }
}

/* Pre-allocates pl->cg_qchunk capacity before capture/launch so poisoned/stuck teardown transfers
 * all parked handles in O(1) with zero malloc/realloc and zero dynamic-loader calls. */
static inline bool rt_plan_cg_reserve_quarantine(RtCompiledPlan *pl, size_t need) {
    if (!pl) return false;
    return rt_cublas_stuck_chunk_grow(&pl->cg_qchunk, need);
}

/* Forgets every plan-owned graph buffer without freeing it: a poisoned session (or a failed join of
 * an async replay) may still have kernels touching them; the context release reclaims the memory.
 * Strictly allocation-free: transfers pre-owned pl->cg_qchunk with 0 malloc/realloc/dlopen. */
static void rt_plan_cg_quarantine(RtState *st, RtCompiledPlan *pl) {
    bool defer_handles = st && (st->cu.is_capturing || st->cu.capture_stuck || st->poisoned);
    rt_cgp_free(st, pl->cg_patch); /* CR11-W5: host tables and the template graph only, never the exec */
    pl->cg_patch = NULL;
    RtCublasStuckChunk *qc = pl->cg_qchunk;
    pl->cg_qchunk = NULL;
    if (defer_handles) {
        size_t qn = 0;
        size_t qcap = qc ? qc->cap : 0;
#define Q_PUSH(ptr_)                                                      \
    do {                                                                  \
        void *qp_ = (ptr_);                                               \
        if (qp_) {                                                        \
            if (qc && qn < qcap) qc->items[qn++] = qp_;                   \
            else (void)rt_cublas_defer_stuck_handle(qp_);                 \
        }                                                                 \
    } while (0)
        Q_PUSH((void *)pl->cg_exec);
        Q_PUSH((void *)pl->cg_async_ev);
        for (int i = 0; i < pl->cg_n_in; ++i)
            if (pl->cg_in_bufs[i].dev_ptr) Q_PUSH((void *)(uintptr_t)pl->cg_in_bufs[i].dev_ptr);
        for (int i = 0; i < pl->cg_n_out; ++i)
            if (pl->cg_out_bufs[i].dev_ptr && pl->cg_out_bufs[i].alloc_bytes > 0)
                Q_PUSH((void *)(uintptr_t)pl->cg_out_bufs[i].dev_ptr);
        for (int i = 0; i < pl->cg_n_scratch; ++i)
            if (pl->cg_scratch_bufs[i].dev_ptr) Q_PUSH((void *)(uintptr_t)pl->cg_scratch_bufs[i].dev_ptr);
        if (pl->cg_arena_dev) Q_PUSH((void *)(uintptr_t)pl->cg_arena_dev);
#undef Q_PUSH
        if (qc) {
            qc->len = qn;
            rt_cublas_stuck_chunk_commit(&qc);
        }
    } else if (qc) {
        free(qc);
    }
    pl->cg_arena_dev = 0;
    pl->cg_arena_bytes = 0;
    pl->cg_arena_raw_bytes = 0;
    pl->cg_arena_slots = 0;
    rt_plan_cg_set_exec(st, pl, NULL);
    pl->cg_async_ev = NULL;
    pl->cg_async_ev_recorded = false;
    (void)w6e_pl_cg_reset(pl, (W6I)sizeof(*pl));
}

/* True iff pl holds any CUDA driver resource: a graph exec or template graph, an async replay event
 * or unjoined replay, graph buffers, GPU scratch arena, or plan-owned device scratch. */
static bool rt_plan_holds_cuda(const RtCompiledPlan *pl) {
    if (!pl) return false;
    if (pl->cg_arena_dev != 0) return true;
    int64_t rc = w6e_pl_holds_cuda(pl, (int64_t)sizeof(*pl), pl->ops, (int64_t)pl->n_ops * (int64_t)sizeof(RtPlanOp), pl->n_ops);
    if (rc <= 1) return rc == 1;
    for (int i = 0; pl->ops && i < pl->n_ops; ++i) {
        if ((pl->ops[i].dscratch && pl->ops[i].dscratch->ptr) ||
            (pl->ops[i].adamw_multi && pl->ops[i].adamw_multi->eager_dscratch.ptr)) return true;
    }
    return false;
}
/* Releases every persistent CUDA Graph buffer + exec owned by `pl`. Safe to call
 * even when no capture ever succeeded (all fields are zero-initialized). Marks the
 * plan scratch dirty: a destroyed graph may have been aborted mid-run. Returns false when the
 * resources were quarantined instead (poisoned session), so PLAN_FREE can report it.
 * Strictly allocation-free: never allocates heap memory during teardown. */
static bool rt_plan_cg_destroy(RtState *st, RtCompiledPlan *pl) {
    if (!pl || !st) return true;
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    /* CR9-W3: an async replay may still read or write the buffers cuMemFree'd below. A plan holding
     * no CUDA resource makes no driver call here, so an active or stuck capture never blocks its
     * release; outside capture a poisoned session still reports false so recapture paths bail. */
    bool was_async_pending = pl->cg_async_pending;
    bool clean = rt_plan_holds_cuda(pl) ? (!cap_blocked && rt_plan_async_join(st, pl) && !st->poisoned)
                                        : (cap_blocked || !st->poisoned);
    if (was_async_pending && !clean) st->plan_async_lost = true;
    pl->cg_async_pending = false;
    pl->cg_async_stream = NULL;
    pl->cg_async_ev_recorded = false;
    pl->cg_async_epoch = 0;
    bool had_exec = pl->cg_exec != NULL;
    rt_plan_scratch_mark_dirty(pl);
    if (!clean) rt_plan_cg_quarantine(st, pl);
    if (st->is_cuda && st->cu.loaded) {
        if (pl->cg_async_ev && !cap_blocked && st->cu.cuEventDestroy_v2) {
            (void)st->cu.cuEventDestroy_v2(pl->cg_async_ev);
            pl->cg_async_ev = NULL;
        }
        if (pl->cg_exec && st->cu.cuGraphExecDestroy) {
            (void)st->cu.cuGraphExecDestroy(pl->cg_exec);
        }
        if (st->cu.cuMemFree_v2) {
            for (int i = 0; i < pl->cg_n_in; ++i)
                if (pl->cg_in_bufs[i].dev_ptr) (void)st->cu.cuMemFree_v2(pl->cg_in_bufs[i].dev_ptr);
            for (int i = 0; i < pl->cg_n_out; ++i)
                if (pl->cg_out_bufs[i].dev_ptr && pl->cg_out_bufs[i].alloc_bytes > 0)
                    (void)st->cu.cuMemFree_v2(pl->cg_out_bufs[i].dev_ptr);
            for (int i = 0; i < pl->cg_n_scratch; ++i)
                if (pl->cg_scratch_bufs[i].dev_ptr) (void)st->cu.cuMemFree_v2(pl->cg_scratch_bufs[i].dev_ptr);
            if (pl->cg_arena_dev) (void)st->cu.cuMemFree_v2(pl->cg_arena_dev);
        }
    }
    pl->cg_arena_dev = 0;
    pl->cg_arena_bytes = 0;
    pl->cg_arena_raw_bytes = 0;
    pl->cg_arena_slots = 0;
    free(pl->cg_arena_off); pl->cg_arena_off = NULL;
    free(pl->cg_arena_nbytes); pl->cg_arena_nbytes = NULL;
    free(pl->cg_arena_dtype); pl->cg_arena_dtype = NULL;
    rt_plan_cg_set_exec(st, pl, NULL);
    rt_cgp_free(st, pl->cg_patch); /* CR11-W5 */
    pl->cg_patch = NULL;
    free(pl->cg_qchunk);
    pl->cg_qchunk = NULL;
    /* CR3-W1: bound inputs belong to the caller and were never cuMemFree'd above (dev_ptr 0). */
    (void)w6e_pl_cg_reset(pl, (W6I)sizeof(*pl));
    for (int i = 0; pl->ops && i < pl->n_ops; ++i) {
        if (pl->ops[i].adamw_multi) {
            pl->ops[i].adamw_multi->desc_uploaded = false;
            pl->ops[i].adamw_multi->desc_pending_flush = false;
        }
    }
    /* Retired cuBLASLt buffers of freed streams wait for the last live graph, which may be this one. */
    if (had_exec && clean) rt_cublaslt_reap_retired(st);
    return clean;
}

#define RT_PLAN_ARENA_MAX_BYTES (2ULL * 1024ULL * 1024ULL * 1024ULL)

static void rt_plan_arena_destroy(RtState *st, RtCompiledPlan *pl) {
    if (!pl) return;
    if (pl->arena_buf && pl->arena_bytes > 0) RT_ASAN_UNPOISON(pl->arena_buf, pl->arena_bytes);
    if (st && pl->arena_bytes > 0)
        st->arena_total_bytes = st->arena_total_bytes >= pl->arena_bytes ? st->arena_total_bytes - pl->arena_bytes : 0;
    free(pl->arena_buf);
    free(pl->arena_off);
    free(pl->arena_nbytes);
    pl->arena_buf = NULL;
    pl->arena_off = NULL;
    pl->arena_nbytes = NULL;
    pl->arena_bytes = 0;
    pl->arena_built = false;
    pl->arena_n_in = 0;
    memset(pl->arena_in_nbytes, 0, sizeof(pl->arena_in_nbytes));
    memset(pl->arena_in_numel, 0, sizeof(pl->arena_in_numel));
    memset(pl->arena_in_dtype, 0, sizeof(pl->arena_in_dtype));
}
static inline bool rt_plan_is_arena_safe(const RtCompiledPlan *pl) {
    return pl && w6e_pl_arena_safe(pl->ops, (int64_t)pl->n_ops * (int64_t)sizeof(RtPlanOp), pl->n_ops) == 1;
}

static bool rt_plan_arena_sig_match(RtState *st, const RtCompiledPlan *pl, RtSlot *const *in_slots, int ni) {
    return rt_w6_sig_match(st, pl, in_slots, ni, 0);
}
static bool rt_plan_arena_last_sig_match(RtState *st, const RtCompiledPlan *pl, RtSlot *const *in_slots, int ni) {
    return rt_w6_sig_match(st, pl, in_slots, ni, 1);
}

static void rt_plan_arena_save_last_sig(RtCompiledPlan *pl, RtSlot *const *in_slots, int ni) {
    pl->arena_last_n_in = ni;
    for (int i = 0; i < ni; ++i) {
        pl->arena_last_in_nbytes[i] = in_slots[i]->nbytes;
        pl->arena_last_in_numel[i] = in_slots[i]->numel;
        pl->arena_last_in_dtype[i] = in_slots[i]->dtype;
    }
}

/* Greedy descending-size interval packing for CPU non-output plan intermediates.
 * Every placed block is 64-byte aligned and strictly disjoint from all overlapping
 * live intervals [op_idx, last_use[op_idx]]. Under RT_HAS_ASAN, inserts 64-byte
 * leading/trailing poisoned redzones around every block and poisons the arena on
 * creation so OOB and use-after-expiry trigger ASan use-after-poison. Disables
 * arena on build failure so oversized plans never retry O(n_ops^2) packing. */
static void rt_plan_arena_build(RtState *st, RtCompiledPlan *pl, RtSlot *const *in_slots,
                                int ni, const size_t *rec_nbytes) {
    if (!pl || !pl->arena_enable || !pl->last_use || !pl->is_out) return;
    rt_plan_arena_destroy(st, pl);
    int n = pl->n_ops;
    size_t un = (size_t)(n > 0 ? n : 1);
    size_t *offs = (size_t *)malloc(un * sizeof(size_t));
    size_t *nbs = (size_t *)calloc(un, sizeof(size_t));
    uint8_t *in_b = (uint8_t *)malloc(un * 13u);
    uint8_t *work = (uint8_t *)malloc(un * 56u);
    int64_t hdr[4] = { (int64_t)n, (int64_t)RT_ARENA_REDZONE, (int64_t)RT_PLAN_ARENA_MAX_BYTES, 0 };
    bool ok = offs && nbs && in_b && work;
    if (ok && n > 0) {
        memcpy(nbs, rec_nbytes, (size_t)n * 8u);
        memcpy(in_b, rec_nbytes, (size_t)n * 8u);
        memcpy(in_b + (size_t)n * 8u, pl->last_use, (size_t)n * 4u);
        memcpy(in_b + (size_t)n * 12u, pl->is_out, (size_t)n);
    }
    if (ok) ok = w6g_arena_plan_pack(in_b, (W6I)n * 13, work, (W6I)n * 56, hdr, 32) == 1;
    if (ok && n > 0) memcpy(offs, work, (size_t)n * 8u);
    free(in_b);
    free(work);
    void *buf = NULL;
    size_t total = ok ? (size_t)hdr[3] : 0;
    if (ok && total > 0 && (posix_memalign(&buf, 64, total) != 0 || !buf)) ok = false;
    if (!ok) {
        free(offs);
        free(nbs);
        pl->arena_enable = false;
        return;
    }
    if (total > 0) {
        RT_ASAN_POISON(buf, total);
        if (st) st->arena_total_bytes += total;
    }
    pl->arena_buf = buf;
    pl->arena_bytes = total;
    pl->arena_off = offs;
    pl->arena_nbytes = nbs;
    pl->arena_n_in = ni;
    for (int i = 0; i < ni; ++i) {
        pl->arena_in_nbytes[i] = in_slots[i]->nbytes;
        pl->arena_in_numel[i] = in_slots[i]->numel;
        pl->arena_in_dtype[i] = in_slots[i]->dtype;
    }
    pl->arena_built = true;
    pl->arena_builds++;
}

#define RT_PLAN_CUDA_ARENA_ALIGN 256u
#define RT_PLAN_CUDA_ARENA_MAX_BYTES (64ULL * 1024ULL * 1024ULL * 1024ULL)

static inline bool rt_plan_cuda_arena_op_ok(const RtPlanOp *op) {
    if (!op) return false;
    if (op->kind == POP_ALLOC) return op->dims[1] != 2;
    uint64_t m = (1ULL << POP_FILL) | (1ULL << POP_EW_UNARY) | (1ULL << POP_EW_BINARY) | (1ULL << POP_EW_TERNARY) |
                 (1ULL << POP_CAST) | (1ULL << POP_COPY_STRIDED) | (1ULL << POP_GEMM) | (1ULL << POP_BMM) |
                 (1ULL << POP_BMM_EX) | (1ULL << POP_REDUCE_AXIS) | (1ULL << POP_GEMM_EPI) | (1ULL << POP_LT_GEMM);
    return (unsigned)op->kind < 64u && ((m >> (unsigned)op->kind) & 1ULL) != 0ULL;
}

static bool rt_plan_cuda_arena_build(RtState *st, RtCompiledPlan *pl, const size_t *rec_nbytes,
                                     const int64_t *rec_numel, const RtDtype *rec_dtype, const bool *elig) {
    if (!st || !pl || !pl->last_use || pl->n_ops <= 0) return true;
    int n = pl->n_ops;
    size_t *offs = (size_t *)malloc((size_t)n * sizeof(size_t));
    size_t *nbs = (size_t *)calloc((size_t)n, sizeof(size_t));
    RtDtype *dts = (RtDtype *)calloc((size_t)n, sizeof(RtDtype));
    uint8_t *work = (uint8_t *)malloc((size_t)n * 64u);
    W5aArenaIo io = { n, RT_PLAN_CUDA_ARENA_ALIGN, 0u, pl->cg_arena_max_bytes, 1, 0, 0, 0, 0 };
    bool ok = offs && nbs && dts && work;
    if (ok) {
        W5aArenaItem *it = (W5aArenaItem *)work;
        for (int i = 0; i < n; ++i)
            it[i] = (W5aArenaItem){ pl->last_use[i], rec_nbytes[i], rec_numel[i],
                                    (elig[i] ? 1 : 0) | ((int64_t)rec_dtype[i] << 8) };
        ok = w5a_cp_arena_pack((uint8_t *)&io, (int64_t)sizeof(io), work, (int64_t)((size_t)n * 64u),
                               (uint8_t *)offs, (int64_t)((size_t)n * 8u)) != 0;
    }
    free(work);
    if (!ok) { free(offs); free(nbs); free(dts); return false; }
    if (io.total == 0 || io.slots == 0) { free(offs); free(nbs); free(dts); return true; }
    for (int i = 0; i < n; ++i) if (offs[i] != SIZE_MAX) { nbs[i] = rec_nbytes[i]; dts[i] = rec_dtype[i]; }
    CUdeviceptr dev = 0;
    if (st->cu.cuMemAlloc_v2(&dev, (size_t)io.total) != CUDA_SUCCESS || !dev) { free(offs); free(nbs); free(dts); return false; }
    st->cuda_allocs++;
    pl->cg_arena_dev = dev; pl->cg_arena_bytes = (size_t)io.total; pl->cg_arena_raw_bytes = (size_t)io.raw_sum;
    pl->cg_arena_slots = (int)io.slots; pl->cg_arena_off = offs; pl->cg_arena_nbytes = nbs; pl->cg_arena_dtype = dts;
    return true;
}

static void rt_plan_free_struct(RtCompiledPlan *pl) {
    if (!pl) return;
    for (int i = 0; pl->ops && i < pl->n_ops; ++i) {
        free(pl->ops[i].klaunch);
        free(pl->ops[i].ew_chain);
        free(pl->ops[i].cpu_fused);
        free(pl->ops[i].cpu_verb);
        free(pl->ops[i].dscratch);
        free(pl->ops[i].lt_route);
        free(pl->ops[i].og_cfg);
        if (pl->ops[i].adamw_multi) {
            free(pl->ops[i].adamw_multi->refs);
            free(pl->ops[i].adamw_multi->dims);
            free(pl->ops[i].adamw_multi->host_desc);
            free(pl->ops[i].adamw_multi->eager_host_desc);
            free(pl->ops[i].adamw_multi);
        }
    }
    free(pl->ops);
    rt_plan_arena_destroy(NULL, pl);
    free(pl->cg_arena_off);
    free(pl->cg_arena_nbytes);
    free(pl->cg_arena_dtype);
    free(pl->last_use);
    free(pl->is_out);
    free(pl->out_regs);
    free(pl->expire_head);
    free(pl->expire_next);
    free(pl->optim_ops);
    free(pl->kv_undo);
    rt_cgp_free(NULL, pl->cg_patch); /* CR11-W5: host tables (rt_plan_cg_destroy already ran on CUDA) */
    free(pl->cg_qchunk);
    free(pl);
}
static bool rt_plan_free_with_cg(RtState *st, RtCompiledPlan *pl) {
    if (!pl) return true;
    bool clean = rt_plan_cg_destroy(st, pl);
    if (pl->ops && st && st->is_cuda && st->cu.loaded) {
        bool any = false;
        for (int i = 0; i < pl->n_ops; ++i) {
            any = any || (pl->ops[i].dscratch && pl->ops[i].dscratch->ptr) ||
                  (pl->ops[i].adamw_multi && pl->ops[i].adamw_multi->eager_dscratch.ptr);
        }
        /* Eager runs may still have kernels reading the scratch in flight, on any stream they ran on. */
        if (any && clean && !st->cu.is_capturing && !st->cu.capture_stuck)
            clean = st->has_user_streams ? rt_streams_drain_all(st, false) : rt_cuda_sync(st) == CUDA_SUCCESS;
        /* A failed join leaves the scratch to the context release instead of freeing live memory. */
        for (int i = 0; i < pl->n_ops; ++i) {
            if (clean) {
                rt_cuda_scratch_release(st, pl->ops[i].dscratch);
                if (pl->ops[i].adamw_multi)
                    rt_cuda_scratch_release(st, &pl->ops[i].adamw_multi->eager_dscratch);
            } else {
                if (pl->ops[i].dscratch) pl->ops[i].dscratch->ptr = 0;
                if (pl->ops[i].adamw_multi) pl->ops[i].adamw_multi->eager_dscratch.ptr = 0;
            }
        }
    }
    rt_plan_arena_destroy(st, pl);
    rt_plan_free_struct(pl);
    return clean;
}

/* Returns true when every op in a plan is CUDA-Graph-capturable (static output
 * shapes, no host sync, no dynamic-size producers like UNIQUE_CONSECUTIVE). Also rejects any
 * KERNEL_LAUNCH that synchronously reads a checked error flag (host sync during
 * capture is forbidden on real NVIDIA drivers) or that writes to a non-plan slot
 * via `writes_ext` (capture must be side-effect-free w.r.t. caller handles).
 * The in-place TBE backward replays against its weight / accumulator buffers, so they
 * must be plan handles or registers: a plan input is copied into a capture-private
 * buffer and the update would never reach the caller's tensor. Stochastic rounding
 * derives its key from the run counter on the host, which a replay cannot advance. */
static inline bool rt_plan_is_cgraph_safe(const RtCompiledPlan *pl) {
    if (!pl) return false;
    int64_t r = w6e_pl_cgraph_safe(pl->ops, (int64_t)pl->n_ops * (int64_t)sizeof(RtPlanOp), pl->n_ops);
    if (r <= 0) return false;
    if (r == 2) {
        for (int i = 0; i < pl->n_ops; ++i) {
            const RtPlanKernelLaunch *kl = pl->ops[i].kind == POP_KERNEL_LAUNCH ? pl->ops[i].klaunch : NULL;
            if (!kl) continue;
            if (kl->checked) return false;
            for (int a = 0; a < kl->nargs; ++a) if (kl->args[a].writes_ext) return false;
        }
    }
    return true;
}

/* True when an op updates a non-register (caller-visible) tensor in place. */
static bool rt_plan_op_mutates_ext(const RtPlanOp *op) {
    const struct RtPlanAdamwMulti *am = rt_plan_is_multi_op(op->kind) ? op->adamw_multi : NULL;
    int64_t meta = am ? ((int64_t)am->k | (am->is_gnorm ? (1LL << 16) : 0) |
                         ((am->flags & RT_OPTIM_F_ZERO_GRAD) ? (1LL << 17) : 0) | ((int64_t)am->state_ref.kind << 20))
                      : 0;
    return w6e_op_mutates_ext(op, (W6I)sizeof(*op), am ? am->refs : (const void *)op, am ? (W6I)am->nrefs * 16 : 0, meta) == 1;
}

/* True when a run updates caller-visible tensors in place: a TBE_BWD_ADAGRAD or guard op whose
 * updated tensors are not plan registers, or a KERNEL_LAUNCH writing a non-register buffer. */
static bool rt_plan_mutates_ext(const RtCompiledPlan *pl) {
    for (int i = 0; i < pl->n_ops; ++i) {
        if (rt_plan_op_mutates_ext(&pl->ops[i])) return true;
        if (pl->ops[i].kind == POP_KERNEL_LAUNCH && pl->ops[i].klaunch)
            for (int a = 0; a < pl->ops[i].klaunch->nargs; ++a)
                if (pl->ops[i].klaunch->args[a].writes_ext) return true;
    }
    return false;
}
/* Verifies that every REF_HANDLE (and REF_HANDLE inside a KERNEL_LAUNCH arg) in a
 * plan is still live before we accept a captured-graph replay, and stamps last_use_epoch
 * on every live CUDA resident handle slot so overlapped async copy-stream fences wait. */
static bool rt_plan_ref_handles_live(RtState *st, const RtCompiledPlan *pl) {
    uint64_t ep = st->comp_epoch ? st->comp_epoch : 1u;
    int64_t rc = w6e_pl_ref_handles_live(pl->ops, (int64_t)pl->n_ops * (int64_t)sizeof(RtPlanOp),
                                         st->slots, (int64_t)sizeof(st->slots), pl->n_ops, (W6I)ep);
    if (rc <= 1) return rc == 1;
    for (int i = 0; i < pl->n_ops; ++i) {
        const RtPlanOp *op = &pl->ops[i];
        if (rt_plan_is_multi_op(op->kind) && op->adamw_multi) {
            const struct RtPlanAdamwMulti *am = op->adamw_multi;
            if (am->state_ref.kind == REF_HANDLE && !rt_lookup_any(st, am->state_ref.handle)) return false;
            for (int t = 0; t < am->nrefs; ++t)
                if (am->refs[t].kind == REF_HANDLE && !rt_lookup_handle(st, am->refs[t].handle)) return false;
        }
        if (op->kind == POP_KERNEL_LAUNCH && op->klaunch) {
            for (int a = 0; a < op->klaunch->nargs; ++a) {
                const RtPlanKernelArg *pa = &op->klaunch->args[a];
                if ((pa->arg_kind == 1 || pa->arg_kind == 2) && pa->ref.kind == REF_HANDLE &&
                    !rt_lookup_handle(st, pa->ref.handle))
                    return false;
            }
        }
    }
    return true;
}

static inline W6vAliasRec rt_plan_alias_rec(const RtSlot *s) {
    if (!s) return (W6vAliasRec){0, 0, 0};
    return (W6vAliasRec){
        .dev_ptr = s->is_cuda ? (uint64_t)s->dev_ptr : 0ULL,
        .nbytes = (uint64_t)s->nbytes,
        .slot_id = (uint64_t)(uintptr_t)s,
    };
}

/* O((ni + writes) log ni) overlap check between PLAN_RUN inputs and resident tensors mutated in place.
 * Zero-alloc stack fast path (<= 64 inputs, 64-entry streamed write batches, no write-count cap,
 * fail-closed on OOM/error, zero pointer-subtraction UB for external DLPack slots). */
static bool rt_plan_input_aliases_update(RtState *st, const RtCompiledPlan *pl, RtSlot *const *in_slots, int ni) {
    if (!pl->cg_mutates_ext || ni <= 0) return false;
    if (ni > RT_PLAN_MAX_IO) return true;
    W6vAliasRec in_stk[64];
    W6vAliasRec wr_stk[64];
    uint8_t work_stk[40 + 64 * 16];
    size_t work_sz = ni <= 8 ? 40u : (40u + (size_t)ni * 16u);
    W6vAliasRec *in_rec = ni <= 64 ? in_stk : (W6vAliasRec *)malloc((size_t)ni * sizeof(*in_rec));
    uint8_t *work = work_sz <= sizeof(work_stk) ? work_stk : (uint8_t *)malloc(work_sz);
    if (!in_rec || !work) {
        if (in_rec != in_stk) free(in_rec);
        if (work != work_stk) free(work);
        return true; /* fail closed -> eager */
    }
    for (int k = 0; k < ni; ++k) in_rec[k] = rt_plan_alias_rec(in_slots[k]);
    int64_t hdr[5] = { (int64_t)ni, 0, 0, 0, 0 };
    memcpy(work, hdr, sizeof(hdr));
    bool hit = false;
    int wn = 0;
#define ALIAS_FLUSH()                                                                                               \
    do {                                                                                                            \
        if (wn > 0) {                                                                                               \
            int64_t nw64 = (int64_t)wn;                                                                             \
            memcpy(work + 8, &nw64, 8);                                                                             \
            int64_t arc = w6v_input_aliases_raw(in_rec, (W6I)ni * 24, wr_stk, (W6I)wn * 24, work, (W6I)work_sz);    \
            wn = 0;                                                                                                 \
            if (arc != 0) {                                                                                         \
                hit = true;                                                                                         \
            }                                                                                                       \
        }                                                                                                           \
    } while (0)

    struct {
        int64_t hdr[2];
        int32_t sidxs[64];
    } idx_io;
    idx_io.hdr[0] = 0;
    idx_io.hdr[1] = 0;
    for (; !hit;) {
        int64_t crc = w6e_pl_collect_wr_slots(pl->ops, (W6I)pl->n_ops * (W6I)sizeof(RtPlanOp),
                                              st->slots, (W6I)sizeof(st->slots), &idx_io, (W6I)sizeof(idx_io));
        if (crc < 0) {
            hit = true;
            break;
        }
        for (int64_t k = 0; k < idx_io.hdr[1] && !hit; ++k) {
            wr_stk[wn++] = rt_plan_alias_rec(&st->slots[idx_io.sidxs[k]]);
            if (wn == 64) ALIAS_FLUSH();
        }
        if (crc == 1) break;
    }
    for (int i = 0; i < pl->n_ops && !hit; ++i) {
        const RtPlanOp *op = &pl->ops[i];
        if (!rt_plan_is_multi_op(op->kind) || !op->adamw_multi) continue;
        const struct RtPlanAdamwMulti *am = op->adamw_multi;
        bool is_aw = (op->kind == POP_ADAMW_MULTI || op->kind == POP_ADAMW_AMP_MULTI || op->kind == POP_MUON_GNS_MULTI);
        if (am->state_ref.kind == REF_HANDLE && (is_aw || op->kind == POP_GRAD_NORM_MULTI)) {
            RtSlot *sl = rt_lookup_any(st, am->state_ref.handle);
            if (sl) {
                wr_stk[wn++] = rt_plan_alias_rec(sl);
                if (wn == 64) ALIAS_FLUSH();
            }
        }
        if (hit || op->kind == POP_GRAD_NORM_MULTI) continue;
        int stride = op->kind == POP_RWAD_MULTI ? 3 : is_aw && !am->is_amp ? 4 : 5;
        bool zg = is_aw && (am->flags & RT_OPTIM_F_ZERO_GRAD) != 0;
        for (int t = 0; t < am->k && !hit; ++t) {
            for (int j = 0; j < stride && !hit; ++j) {
                bool wr = is_aw ? (j != 1 || zg)
                          : op->kind == POP_RWAD_MULTI ? (j == 0 || j == 2) : (j == 4);
                if (wr && am->refs[t * stride + j].kind == REF_HANDLE) {
                    RtSlot *sl = rt_lookup_handle(st, am->refs[t * stride + j].handle);
                    if (sl) {
                        wr_stk[wn++] = rt_plan_alias_rec(sl);
                        if (wn == 64) ALIAS_FLUSH();
                    }
                }
            }
        }
    }
    if (!hit) ALIAS_FLUSH();
#undef ALIAS_FLUSH
    if (in_rec != in_stk) free(in_rec);
    if (work != work_stk) free(work);
    return hit;
}
/* CR11-W5: zero-copy pointer patching opt-in (ALIEN_ML_PLAN_CG_PATCH=1) and the staging-buffer
 * release opt-out (ALIEN_ML_PLAN_CG_PATCH_RELEASE=0), read once per CUDA Graph plan. */
static void rt_plan_cgp_env(RtCompiledPlan *pl) {
    pl->cg_patch_enable = !pl->has_adamw_multi_in_ref && rt_plan_env_eq("ALIEN_ML_PLAN_CG_PATCH", '1');
    pl->cg_patch_release = !rt_plan_env_eq("ALIEN_ML_PLAN_CG_PATCH_RELEASE", '0');
}
/* Formats the PLAN_INFO payload for the diagnostic RPC. */
static void rt_plan_info_payload(const RtCompiledPlan *pl, char *buf, size_t sz) {
    snprintf(buf, sz,
             "ops=%d cgraph=%d replays=%llu captures=%llu "
             "arena_bytes=%zu arena_runs=%llu arena_builds=%llu arena_last_host_allocs=%llu "
             "cg_bind=%d cg_binds=%llu cg_unbinds=%llu cg_in_copies=%llu cg_in_skipped=%llu cg_copy_batches=%llu "
             "cg_bind_captures=%llu colred=%llu",
             pl->n_ops, pl->cgraph_enable ? 1 : 0,
             (unsigned long long)pl->cg_replays,
             (unsigned long long)pl->cg_captures,
             pl->arena_bytes,
             (unsigned long long)pl->arena_runs,
             (unsigned long long)pl->arena_builds,
             (unsigned long long)pl->arena_last_host_allocs,
             pl->cg_bind_enable ? 1 : 0,
             (unsigned long long)pl->cg_binds,
             (unsigned long long)pl->cg_unbinds,
             (unsigned long long)pl->cg_in_copies,
             (unsigned long long)pl->cg_in_skipped,
             (unsigned long long)pl->cg_copy_batches,
             (unsigned long long)pl->cg_bind_captures,
             (unsigned long long)pl->colred_launches);
    /* CR11-W5: zero-copy pointer patching counters. */
    size_t used = strlen(buf);
    if (used < sz)
        snprintf(buf + used, sz - used,
                 " cg_patch=%d cg_patch_live=%d cg_patch_in=%d cg_patch_out=%d cg_patch_opaque=%d cg_patch_hits=%llu "
                 "cg_patch_fallbacks=%llu cg_d2d_bytes_saved=%llu cg_patch_sets=%llu cg_patch_released=%llu"
                 " cg_arena=%d cg_arena_bytes=%zu cg_arena_raw_bytes=%zu cg_arena_slots=%d cg_scratch=%d cg_arena_fallbacks=%llu",
                 pl->cg_patch_enable ? 1 : 0, pl->cg_patch ? 1 : 0, pl->cg_patch_n_in, pl->cg_patch_n_out,
                 pl->cg_patch ? pl->cg_patch->n_opaque : 0, (unsigned long long)pl->cg_patch_hits,
                 (unsigned long long)pl->cg_patch_fallbacks, (unsigned long long)pl->cg_d2d_bytes_saved,
                 (unsigned long long)(pl->cg_patch ? pl->cg_patch->node_sets : 0),
                 (unsigned long long)pl->cg_patch_released,
                 pl->cg_arena_enable ? 1 : 0, pl->cg_arena_bytes, pl->cg_arena_raw_bytes,
                 pl->cg_arena_slots, pl->cg_n_scratch, (unsigned long long)pl->cg_arena_fallbacks);
}

/* CR5-W1: frees parked cu_pool blocks above `keep` entries, after rt_cu_pool_join drained every
 * stream (a parked block may last have been used on any of them). PLAN_RUN calls it with
 * RT_POOL_EAGER_MAX once a run ends, so the capture reservation never outlives the run. No-op mid-capture or poisoned. */
static void rt_plan_pool_trim(RtState *st, int keep) {
    if (!st->is_cuda || st->cu.is_capturing || st->cu.capture_stuck || st->poisoned || !st->cu.cuMemFree_v2) return;
    if (st->cu_pool_len <= keep) { rt_cu_pool_enforce_cap(st); /* CR11-W5 */ return; }
    if (!rt_cu_pool_join(st)) return; /* CR11-W5: async replays and an adopted caller stream too */
    while (st->cu_pool_len > keep) {
        CudaPoolEntry e = st->cu_pool[--st->cu_pool_len];
        st->cu_pool_bytes -= e.alloc_bytes;
        if (e.dev_ptr) (void)st->cu.cuMemFree_v2(e.dev_ptr);
    }
    rt_cu_pool_enforce_cap(st); /* CR11-W5: the byte cap too, once the warm-up reservation is gone */
}

/* CR5-W1: the cu_pool limit admitting all n pre-capture warm-up outputs (the capture's whole
 * simultaneous working set). Older parked blocks are evicted first when the table cannot hold
 * both, so the reservation holds however many blocks earlier work left parked. */
static int rt_plan_warmup_pool_limit(RtState *st, int n) {
    if (n > RT_MAX_POOL) n = RT_MAX_POOL;
    if (st->cu_pool_len > RT_MAX_POOL - n) rt_plan_pool_trim(st, RT_MAX_POOL - n);
    int lim = st->cu_pool_len + n;
    if (lim < RT_POOL_EAGER_MAX) lim = RT_POOL_EAGER_MAX;
    return lim < RT_MAX_POOL ? lim : RT_MAX_POOL;
}

static void rt_plans_free_all(RtState *st) {
    for (int i = 1; i < RT_MAX_PLANS; ++i)
        if (st->plans[i]) { (void)rt_plan_free_with_cg(st, st->plans[i]); st->plans[i] = NULL; }
}

/* Post-fork drop: discard inherited compiled plans without making CUDA calls on
 * the parent's dead context. Only host memory owned by the plan struct is freed. */
static inline void rt_plans_fork_drop_all(RtState *st) {
    for (int i = 1; i < RT_MAX_PLANS; ++i)
        if (st->plans[i]) { rt_plan_free_struct(st->plans[i]); st->plans[i] = NULL; }
}
/* Plan ids are (generation << RT_PLAN_SLOT_BITS) | slot, like slot handles: the
 * 23-bit generation keeps every id a positive int, and a stale or double-freed
 * id is refused instead of naming a plan created later in the same slot. */
#define RT_PLAN_SLOT_BITS 8
_Static_assert(RT_MAX_PLANS == (1 << RT_PLAN_SLOT_BITS), "plan id slot bits must cover RT_MAX_PLANS");

static int rt_plan_make_id(RtState *st, int slot) {
    st->plan_seq = (st->plan_seq + 1u) & 0x7FFFFFu;
    if (st->plan_seq == 0u) st->plan_seq = 1u;
    return (int)((st->plan_seq << RT_PLAN_SLOT_BITS) | (uint32_t)slot);
}

static RtCompiledPlan *rt_plan_lookup(RtState *st, int plan_id) {
    if (plan_id <= 0) return NULL;
    int slot = plan_id & (RT_MAX_PLANS - 1);
    if (slot <= 0) return NULL;
    RtCompiledPlan *pl = st->plans[slot];
    return (pl && pl->id == plan_id) ? pl : NULL;
}

static bool rt_plan_parse_ref_ex(const char *tok, int ni, int cop, int *lu, RtPlanRef *out, bool opt, char *eb, size_t esz) {
    W6pRefCoreIo io = { .n_inputs = ni, .cur_op = cop };
    W6I rc = (opt ? w6p_parse_opt_ref : w6p_parse_ref)(tok, (W6I)strlen(tok), lu, lu ? (W6I)cop * 4 : 0, &io, (W6I)sizeof(io));
    if (rc != 1) return snprintf(eb, esz, "invalid plan ref: %s", tok), false;
    *out = io.ref; return true;
}
static inline bool rt_plan_parse_ref(const char *t, int ni, int co, int *lu, RtPlanRef *o, char *eb, size_t es) { return rt_plan_parse_ref_ex(t, ni, co, lu, o, false, eb, es); }
static inline bool rt_plan_parse_opt_ref(const char *t, int ni, int co, int *lu, RtPlanRef *o, char *eb, size_t es) { return rt_plan_parse_ref_ex(t, ni, co, lu, o, true, eb, es); }
/* Successful ops publish a fresh slot. A register only refers backwards and
 * remains live through its last use; inputs are pinned by delaying donation
 * until commit (and during CUDA Graph capture in_slots points at synthetic
 * private RtSlot entries backed by pl->cg_in_bufs so caller slots are never
 * mutated and aliasing inputs stay distinct). Literal handles need a gen check. */
static inline RtSlot *rt_plan_resolve_slot(RtState *st, const RtPlanRef *ref,
                                           const uint64_t *reg_h, RtSlot *const *in_slots) {
    RtSlot *s = NULL;
    switch (ref->kind) {
        case REF_REG: s = &st->slots[rt_handle_slot(reg_h[ref->idx])]; break;
        case REF_INPUT: s = in_slots[ref->idx]; break;
        case REF_HANDLE: return rt_lookup_handle(st, ref->handle);
        default: return NULL;
    }
    return (s && !s->is_optim_state) ? s : NULL;
}
static inline RtSlot *rt_plan_resolve_state(RtState *st, const RtPlanRef *ref, const uint64_t *reg_h, RtSlot *const *in_slots) {
    return ref->kind == REF_REG ? &st->slots[rt_handle_slot(reg_h[ref->idx])] : ref->kind == REF_INPUT ? in_slots[ref->idx] : ref->kind == REF_HANDLE ? rt_lookup_any(st, ref->handle) : NULL;
}

static bool rt_plan_parse_f64_tok(const char *tok, double *out) {
    AlienArg a;
    if (!rt_parse_scalar_val(DT_F64, tok, &a)) return false;
    *out = a.val.f64;
    return true;
}

/* Parse one bounded, topologically ordered f32 program from pre-tokenized spans. The physical
 * layout of an argument may broadcast into the result, but never in the other direction. */
static bool rt_plan_parse_cpu_fused_spans(const char *line, size_t line_len, const W6pSpan *spans, int ntoks,
                                          int n_inputs, RtPlanOp *op, char *errbuf, size_t errsz) {
    _Static_assert(RT_CPU_FUSED_REGS <= 32 && RT_CPU_FUSED_REGS + 3 < 64, "CPU fused plan token or mask overflow");
    W6pCfIo io = { .ntoks = ntoks, .n_inputs = n_inputs };
    int64_t nl = w6p_parse_cpu_fused(line, (W6I)line_len, spans, (W6I)ntoks * 8, &io, (W6I)sizeof(io));
    if (nl < 0) return snprintf(errbuf, errsz, "invalid CPU_FUSED program"), false;
    for (int64_t li = 0; li < nl; ++li) {
        char num[64];
        AlienArg val;
        size_t kl = io.lits[li].tok_len;
        if (kl == 0 || kl >= sizeof(num)) return snprintf(errbuf, errsz, "invalid CPU_FUSED program"), false;
        memcpy(num, line + io.lits[li].tok_off, kl);
        num[kl] = '\0';
        if (!rt_parse_scalar_val(io.lits[li].wide ? DT_F64 : DT_F32, num, &val))
            return snprintf(errbuf, errsz, "invalid CPU_FUSED program"), false;
        if (io.lits[li].wide) io.cf.insns[io.lits[li].insn_idx].literal.f64 = val.val.f64;
        else io.cf.insns[io.lits[li].insn_idx].literal.f32 = val.val.f32;
    }
    if (!(op->cpu_fused = (RtCpuFused *)malloc(sizeof(RtCpuFused))))
        return snprintf(errbuf, errsz, "could not allocate CPU fused program"), false;
    *op->cpu_fused = io.cf;
    op->kind = POP_CPU_FUSED;
    return true;
}

/* Token-array entrypoint matching the pre-W6 signature for internal unit harnesses. */
static inline bool rt_plan_parse_cpu_fused(char **toks, int ntoks, int n_inputs,
                                           RtPlanOp *op, char *errbuf, size_t errsz) {
    if (!toks || ntoks < 4 || ntoks > RT_CPU_FUSED_REGS + 3)
        return snprintf(errbuf, errsz, "invalid CPU_FUSED program"), false;
    char buf[2048];
    W6pSpan spans[RT_CPU_FUSED_REGS + 3];
    size_t pos = 0;
    for (int i = 0; i < ntoks; ++i) {
        if (!toks[i]) return snprintf(errbuf, errsz, "invalid CPU_FUSED program"), false;
        size_t sl = strlen(toks[i]);
        if (pos + sl + 1u >= sizeof(buf)) return snprintf(errbuf, errsz, "invalid CPU_FUSED program"), false;
        spans[i] = (W6pSpan){ (uint32_t)pos, (uint32_t)sl };
        memcpy(buf + pos, toks[i], sl);
        pos += sl;
        buf[pos++] = ' ';
    }
    return rt_plan_parse_cpu_fused_spans(buf, pos, spans, ntoks, n_inputs, op, errbuf, errsz);
}

/* Token-array ALLOC parser entrypoint matching the pre-W6 signature for FFI selftests (delegates to W6 leaf). */
static inline bool rt_plan_parse_alloc(const RtState *st, char **toks, int ntoks,
                                       RtPlanOp *op, char *errbuf, size_t errsz) {
    if (!toks || ntoks < 1 || ntoks > 16 || !op)
        return snprintf(errbuf, errsz, "bad plan ALLOC"), false;
    char buf[256];
    W6pOpIo *io = (W6pOpIo *)calloc(1, sizeof(*io));
    if (!io) return snprintf(errbuf, errsz, "OOM"), false;
    size_t pos = 0;
    for (int i = 0; i < ntoks; ++i) {
        if (!toks[i]) { free(io); return snprintf(errbuf, errsz, "bad plan ALLOC"), false; }
        size_t sl = strlen(toks[i]);
        if (pos + sl + 1u >= sizeof(buf)) { free(io); return snprintf(errbuf, errsz, "bad plan ALLOC"), false; }
        io->spans[i] = (W6pSpan){ (uint32_t)pos, (uint32_t)sl };
        memcpy(buf + pos, toks[i], sl);
        pos += sl;
        buf[pos++] = ' ';
    }
    io->ntoks = ntoks;
    io->is_cuda = (st && st->is_cuda) ? 1 : 0;
    io->max_kernels = RT_MAX_KERNELS;
    int64_t rc = w6p_parse_op_line(buf, (W6I)pos, NULL, 0, io, (W6I)sizeof(*io));
    if (rc != 1 || io->out.kind != POP_ALLOC) {
        free(io);
        return snprintf(errbuf, errsz, "bad plan ALLOC"), false;
    }
    memset(op, 0, sizeof(*op));
    (void)w6e_apply_op_out(io, (W6I)sizeof(*io), op, (W6I)sizeof(*op));
    bool need_ds = (io->out.flags & 1u) != 0u;
    free(io);
    if (need_ds && !(op->dscratch = (RtCudaScratch *)calloc(1, sizeof(RtCudaScratch))))
        return snprintf(errbuf, errsz, "OOM"), false;
    return true;
}
/* ALLOC <dtype> <numel> [UNINIT|ZERO_ONCE]: allocates a plan register. Default (dims[1]=0) zeroes
 * on every run; UNINIT (dims[1]=1) skips zeroing; ZERO_ONCE (dims[1]=2) binds a plan-owned
 * persistent dscratch buffer on CUDA that is zeroed before capture (zero memset nodes inside the
 * CUDA Graph) and re-zeroed whenever marked dirty on error/abort (falling back to normal pooled
 * zero-init on eager or caller-captured runs). Kernels consuming a ZERO_ONCE buffer MUST restore
 * any read-before-write scratch state (such as self-resetting Last-CTA atomic counters) back to
 * zero before returning so consecutive CUDA Graph replays remain deterministic. Byte size overflow
 * is rejected at PLAN_CREATE.
 * TOPK_F32 <scores> <B> <N> <K> <idx-reg>: the indices land in a plan register (normally an ALLOC
 * i64[B*K]) so the op never writes a caller tensor and stays CUDA-Graph capturable. */

/* Wraps a plan-owned persistent CUDA device buffer in a borrowed slot (is_external=true,
 * ext_free_fn=NULL) so rt_free_slot_idx releases the slot without recycling or freeing dev_ptr. */
static int rt_alloc_borrowed_cuda_slot(RtState *st, RtDtype dt, int64_t numel, size_t nbytes,
                                       CUdeviceptr dev_ptr, uint64_t *out_h, char *errbuf, size_t errsz) {
    int slot = st->free_slot_head ? st->free_slot_head : st->last_new_slot + 1;
    if (slot >= RT_MAX_SLOTS) {
        snprintf(errbuf, errsz, "slot table full");
        return -1;
    }
    RtSlot *s = &st->slots[slot];
    if (st->free_slot_head) st->free_slot_head = s->next_free;
    else st->last_new_slot = slot;
    uint64_t gen = rt_advance_gen(s->gen == 0 ? st->handle_seed : s->gen);
    uint64_t args[7] = { gen, (uint64_t)st->epoch_depth, (uint64_t)dt, (uint64_t)numel, (uint64_t)nbytes,
                         (uint64_t)dev_ptr, st->comp_epoch ? st->comp_epoch : 1u };
    (void)w6e_init_borrowed_slot(s, (int64_t)sizeof(*s), args, (int64_t)sizeof(args));
    st->active_handles++;
    st->active_bytes += nbytes;
    if (st->active_bytes > st->peak_bytes) st->peak_bytes = st->active_bytes;
    if (out_h) *out_h = rt_make_handle(slot, gen);
    return slot;
}
/* Re-zeroes every POP_ALLOC ZERO_ONCE persistent dscratch buffer on CUDA OUTSIDE graph capture
 * (after warm-up sync, before cuStreamBeginCapture_v2) so the captured graph needs 0 memset nodes
 * and starts its first launch with a guaranteed all-zero scratch buffer. */
static bool rt_plan_zero_once_reset(RtState *st, RtCompiledPlan *pl) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_capturing || !pl || !pl->ops || !pl->has_zero_once) return true;
    bool any = false;
    char ec[64] = {0}, eb[128] = {0};
    for (int i = 0; i < pl->n_ops; ++i) {
        RtPlanOp *op = &pl->ops[i];
        if (op->kind != POP_ALLOC || op->dims[1] != 2 || op->dims[0] <= 0 || !op->dscratch) continue;
        uint64_t sz[2] = {0};
        bool fresh = false;
        if (w6e_alloc_zbytes((int64_t)op->dtype, op->dims[0], sz, 16) != 1 ||
            !rt_cuda_scratch_ensure(st, op->dscratch, (size_t)sz[1], &fresh, ec, eb, sizeof(eb)) ||
            st->cu.cuMemsetD8Async(op->dscratch->ptr, 0, (size_t)sz[1], st->cu.stream) != CUDA_SUCCESS) {
            op->dscratch->dirty = pl->zero_once_dirty = true;
            return false;
        }
        op->dscratch->dirty = false;
        any = true;
    }
    if (any && rt_cuda_sync(st) != CUDA_SUCCESS) {
        rt_plan_scratch_mark_dirty(pl);
        return false;
    }
    pl->zero_once_dirty = false;
    return true;
}
/* Executes ALLOC: default (dims[1]=0) zero-fills every run; UNINIT (dims[1]=1) skips zeroing;
 * ZERO_ONCE (dims[1]=2) uses plan-owned op->dscratch during plan warm-up/capture (0 memset nodes
 * recorded in CUDA Graphs) and normal pooled zero-init on eager or caller-captured runs. */
static bool rt_plan_exec_alloc(RtState *st, const RtPlanOp *op, uint64_t *out_h,
                               char *errcode, char *errbuf, size_t errsz) {
    if (op->dims[1] == 2 && st->is_cuda && op->dims[0] > 0 && op->dscratch &&
        (st->plan_warmup_dry || (st->cu.is_capturing && st->plan_own_capture))) {
        uint64_t sz[2] = {0};
        if (w6e_alloc_zbytes((int64_t)op->dtype, op->dims[0], sz, 16) != 1)
            return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "plan ALLOC ZERO_ONCE byte size overflow");
        if (st->plan_warmup_dry && !st->cu.is_capturing) {
            bool fresh = false;
            if (!rt_cuda_scratch_ensure(st, op->dscratch, (size_t)sz[1], &fresh, errcode, errbuf, errsz)) {
                op->dscratch->dirty = true;
                return false;
            }
            if (fresh || op->dscratch->dirty) {
                if (st->cu.cuMemsetD8Async(op->dscratch->ptr, 0, (size_t)sz[1], st->cu.stream) != CUDA_SUCCESS) {
                    op->dscratch->dirty = true;
                    return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "plan ALLOC ZERO_ONCE initial zero fill failed");
                }
                op->dscratch->dirty = false;
            }
        } else if (!op->dscratch->ptr || op->dscratch->bytes < (size_t)sz[1] || op->dscratch->dirty) {
            return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "plan ALLOC ZERO_ONCE scratch not prepared before capture");
        }
        if (rt_alloc_borrowed_cuda_slot(st, op->dtype, op->dims[0], (size_t)sz[0], op->dscratch->ptr, out_h, errbuf, errsz) < 0) {
            strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
            return false;
        }
        return true;
    }
    bool zero_init = (op->dims[1] != 1);
    int slot = rt_alloc_slot_ex(st, op->dtype, op->dims[0], zero_init, out_h, errbuf, errsz);
    if (slot < 0) {
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    RtSlot *s = &st->slots[slot];
    if (zero_init && st->is_cuda && s->nbytes > 0 &&
        st->cu.cuMemsetD8Async(s->dev_ptr, 0, s->nbytes, st->cu.stream) != CUDA_SUCCESS) {
        if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "plan ALLOC zero fill failed");
    }
    return true;
}


/* CR10-W1 / CR12-W2 begin */
/* Parses "LT_GEMM ep A B bias|none M N K ta tb [odt]" (forward epilogues + bgradb),
 * "LT_GEMM drelu_bgrad A B dbias aux M N K ta tb [odt]", and
 * "LT_GEMM_ACC ep A B bias|none C_in M N K ta tb [odt]" (forward epilogues, beta=1.0). */
/* CR10-W1 / CR12-W2: LT_GEMM / LT_GEMM_ACC parsed by w6p_parse_lt_gemm via w6p_parse_op_line. */

/* Widens element i of a host f32 / bf16 / f16 buffer. */
static inline float rt_plan_lt_widen(const RtSlot *s, int64_t i) {
    if (s->dtype == DT_BF16) return rt_bf16_to_f32(((const uint16_t *)s->host_ptr)[i]);
    if (s->dtype == DT_F16) return rt_f16_to_f32(((const uint16_t *)s->host_ptr)[i]);
    return ((const float *)s->host_ptr)[i];
}

/* Stores float x into element i of a host f32 / bf16 / f16 buffer. */
static inline void rt_plan_lt_store(RtSlot *s, int64_t i, float x) {
    if (s->dtype == DT_BF16) ((uint16_t *)s->host_ptr)[i] = rt_f32_to_bf16(x);
    else if (s->dtype == DT_F16) ((uint16_t *)s->host_ptr)[i] = rt_f32_to_f16(x);
    else ((float *)s->host_ptr)[i] = x;
}

/* Exact CPU reference of POP_LT_GEMM / LT_GEMM_ACC (forward epilogues, optional C_in, bgradb, drelu_bgrad). */
static bool rt_plan_lt_gemm_cpu(RtState *st, RtLtEpilogue ep, const RtSlot *a, const RtSlot *b,
                                RtSlot *bias, const RtSlot *c_in, const RtSlot *aux,
                                RtDtype odt, int64_t M, int64_t N, int64_t K, bool ta, bool tb,
                                uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RtSlot sc[5];
    memset(sc, 0, sizeof(sc));
    if (a) sc[0] = *a;
    if (b) sc[1] = *b;
    if (bias) sc[2] = *bias;
    if (c_in) sc[3] = *c_in;
    if (aux) sc[4] = *aux;
    int64_t lio[13] = {
        (int64_t)ep, (int64_t)odt, M, N, K,
        (int64_t)(uintptr_t)a, (int64_t)(uintptr_t)b,
        (int64_t)(uintptr_t)bias, (int64_t)(uintptr_t)c_in,
        (int64_t)(uintptr_t)aux, 0, 0, 0
    };
    int64_t lrc = w6v_lt_gemm_cpu_check(sc, (W6I)sizeof(sc), lio, (W6I)sizeof(lio));
    if (lrc != 1)
        return rt_op_err(errcode, errbuf, errsz, lrc == -1 ? "BAD_DTYPE" : "SHAPE_MISMATCH",
                         lrc == -1 ? "LT_GEMM needs matching f32 / bf16 / f16 host A and B"
                         : lrc == -3 ? "LT_GEMM drelu_bgrad aux mismatch" : "LT_GEMM bias / shape mismatch");
    int64_t mn = lio[10], aux_ld = lio[11];
    bool is_bgrad = lio[12] != 0;
    int oslot = rt_alloc_slot_ex(st, odt, mn, false, out_h, errbuf, errsz);
    if (oslot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    uint64_t g_h = 0;
    if (!rt_gemm2_op(st, a, b, M, N, K, ta, tb, &g_h, errcode, errbuf, errsz)) {
        rt_free_slot_idx(st, oslot);
        *out_h = 0;
        return false;
    }
    const RtSlot *g = &st->slots[rt_handle_slot(g_h)];
    RtSlot *out = &st->slots[oslot];
    if (is_bgrad) {
        int32_t bsl = rt_plan_slot_idx(st, bias);
        if (bsl >= 0) rt_wpack_invalidate_slot(st, rt_make_handle(bsl, bias->gen), bias->host_ptr);
    }
    if (ep == RT_LT_BGRADB) {
        for (int64_t i = 0; i < mn; ++i) rt_plan_lt_store(out, i, rt_plan_lt_widen(g, i));
        for (int64_t c = 0; c < N; ++c) {
            float acc = 0.0f;
            for (int64_t k = 0; k < K; ++k) acc += rt_plan_lt_widen(b, tb ? c * K + k : k * N + c);
            rt_plan_lt_store(bias, c, acc);
        }
    } else if (ep == RT_LT_DRELU_BGRAD) {
        const uint8_t *mask = (const uint8_t *)aux->host_ptr;
        int64_t row_bytes = aux_ld / 8;
        for (int64_t c = 0; c < N; ++c) {
            float acc = 0.0f;
            for (int64_t r = 0; r < M; ++r) {
                int64_t i = r * N + c;
                bool keep = ((mask[r * row_bytes + (c >> 3)] >> (c & 7)) & 1) != 0;
                float x = keep ? rt_plan_lt_widen(g, i) : 0.0f;
                rt_plan_lt_store(out, i, x);
                acc += x;
            }
            rt_plan_lt_store(bias, c, acc);
        }
    } else {
        RtGemmEpiAct act = rt_pr_lt_epi_act(ep);
        for (int64_t r = 0; r < M; ++r) {
            for (int64_t c = 0; c < N; ++c) {
                int64_t i = r * N + c;
                float x = rt_plan_lt_widen(g, i);
                if (bias) x = x + rt_plan_lt_widen(bias, c);
                if (c_in) x = x + rt_plan_lt_widen(c_in, i);
                if (act == RT_EPI_RELU) x = rt_relu_f32(x);
                else if (act == RT_EPI_SILU) x = rt_silu_f32(x);
                else if (act == RT_EPI_GELU_TANH) x = rt_gelu_tanh_f32(x);
                rt_plan_lt_store(out, i, x);
            }
        }
    }
    rt_free_slot_idx(st, rt_handle_slot(g_h));
    return true;
}

/* CR10-W1 / CR12-W2 end */

/* True for the guard plan verbs. */
/* CR11-W3: Guard plan lines (GRAD_FINITE_INIT/CHECK, ADAMW_STEP_GUARDED, ROWWISE_ADAGRAD_GUARDED,
 * GRAD_GUARD_STEP_ADVANCE) are parsed by w6p_parse_og_op via w6p_parse_op_line. In-place operands
 * must be resident handles or plan registers: a plan input is a per-run snapshot (a staged copy
 * under CUDA Graph replay), so an update to it would be lost. */


/* Multi-Tensor Fused AdamW (POP_ADAMW_MULTI / ADAMW_MULTI_STEP) + TF32 Plan Invalidation:
 * updates K tuples + GPU step state in one launch with zero per-replay H2D copies in CUDA Graphs. */

/* Invalidates live captured CUDA Graphs and POP_LT_GEMM route memos across all
 * compiled plans when SET_TF32 toggles st->tf32. */
static void rt_plan_on_tf32_change(RtState *st) {
    if (!st) return;
    for (int i = 1; i < RT_MAX_PLANS; ++i) {
        RtCompiledPlan *pl = st->plans[i];
        if (!pl) continue;
        (void)rt_plan_cg_destroy(st, pl);
        for (int j = 0; pl->ops && j < pl->n_ops; ++j) {
            if (pl->ops[j].lt_route) *pl->ops[j].lt_route = 0;
        }
    }
}

static bool rt_adamw_multi_hyper_ok(double lr, double b1, double b2, double eps, double wd, uint64_t flags) {
    double vals[5] = { lr, b1, b2, eps, wd };
    return w6v_adamw_hyper_ok(vals, (int64_t)sizeof(vals), (int64_t)flags) == 1;
}

static bool rt_adamw_multi_validate_slots(RtState *st, RtSlot *state, uint64_t state_h, int k,
                                          RtSlot *const *slots, uint32_t flags, bool is_amp,
                                          char *errcode, char *errbuf, size_t errsz) {
    const char *nm = is_amp ? "ADAMW_AMP_MULTI_STEP" : "ADAMW_MULTI_STEP";
    int arity = is_amp ? 5 : 4;
    if (st->is_cuda && (state_h == 0 || !rt_optim_state_by_handle(st, state_h, NULL, errcode, errbuf, errsz))) return false;
    RtSlot *sc = (RtSlot *)calloc((size_t)k * (size_t)arity, sizeof(RtSlot));
    size_t work_sz = 32u + ((size_t)k * (size_t)arity + 1u) * 24u;
    uint8_t *work = (uint8_t *)malloc(work_sz);
    if (!sc || !work) {
        free(sc);
        free(work);
        return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "%s alloc failed", nm);
    }
    for (int i = 0; i < k * arity; ++i) if (slots[i]) sc[i] = *slots[i];
    RtSlot st_cp = state ? *state : (RtSlot){0};
    int64_t hdr[4] = { k, (st->is_cuda ? 1 : 0) | (is_amp ? 2 : 0), (int64_t)flags, 0 };
    memcpy(work, hdr, 32);
    int64_t rc = w6v_adamw_validate_raw(&st_cp, (W6I)sizeof(RtSlot), sc, (W6I)(k * arity) * (W6I)sizeof(RtSlot), work, (W6I)work_sz);
    memcpy(hdr, work, 32);
    free(sc);
    free(work);
    if (rc == 1) return true;
    return rt_op_errf(errcode, errbuf, errsz, rc == -4 ? "SHAPE_MISMATCH" : "ERR_INVALID_ARG",
                      "%s validation failed (code=%lld tuple=%lld)", nm, (long long)rc, (long long)hdr[3]);
}

static bool rt_adamw_multi_build_desc(const RtState *st, int k, RtSlot *const *slots, bool is_amp, uint64_t **desc_out, size_t *bytes_out,
                                      uint64_t *blk_off_out, uint64_t *chunk_out, uint32_t *nblk_out,
                                      char *errcode, char *errbuf, size_t errsz) {
    (void)st;
    if (is_amp) {
        W5aAdamwIn ins[RT_PLAN_ADAMW_MULTI_MAX_K];
        for (int t = 0; t < k; ++t) {
            ins[t] = (W5aAdamwIn){ slots[t * 5]->numel, {0, 0, 0, 0, 0} };
            for (int j = 0; j < 5; ++j) ins[t].p[j] = (uint64_t)slots[t * 5 + j]->dev_ptr;
        }
        double def_wd = -1.0; uint64_t def_wd_bits = 0; memcpy(&def_wd_bits, &def_wd, 8);
        W5aAdamwIo io = { k, 1, def_wd_bits, RT_OPTIM_MAGIC | ((uint64_t)RT_OPTIM_KIND_AMP << 32), 0, 0, 0, 0 };
        int64_t rc = w5a_cp_adamw_desc((uint8_t *)&io, (int64_t)sizeof(io), (const uint8_t *)ins, (int64_t)((size_t)k * sizeof(W5aAdamwIn)), NULL, 0);
        if (rc != 0) return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", rc == -2 ? "ADAMW_AMP_MULTI_STEP exceeds CTA grid limit" : "ADAMW_AMP_MULTI_STEP tensor too large");
        size_t desc_bytes = (size_t)(io.words * 8ULL);
        uint64_t *buf = (uint64_t *)calloc((size_t)io.words, sizeof(uint64_t));
        if (!buf) return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "ADAMW_AMP_MULTI_STEP descriptor alloc failed");
        (void)w5a_cp_adamw_desc((uint8_t *)&io, (int64_t)sizeof(io), (const uint8_t *)ins, (int64_t)((size_t)k * sizeof(W5aAdamwIn)),
                                (uint8_t *)buf, (int64_t)desc_bytes);
        *desc_out = buf; *bytes_out = desc_bytes; *blk_off_out = io.blk_off; *chunk_out = io.chunk; *nblk_out = (uint32_t)io.nblk;
        return true;
    }
    RtSlot *sc = (RtSlot *)calloc((size_t)k * 4u, sizeof(RtSlot));
    if (!sc) return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "ADAMW_MULTI_STEP descriptor alloc failed");
    for (int i = 0; i < k * 4; ++i) if (slots[i]) sc[i] = *slots[i];
    uint64_t hdr[8] = { (uint64_t)k, RT_OPTIM_MAGIC | ((uint64_t)RT_OPTIM_KIND_ADAM << 32), 0, 0, 0, 0, 0, 0 };
    if (w6v_adamw_desc_plan_raw(sc, (W6I)(k * 4) * (W6I)sizeof(RtSlot), hdr, 64) != 1) {
        free(sc);
        return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "ADAMW_MULTI_STEP descriptor bounds exceeded");
    }
    uint64_t *buf = (uint64_t *)calloc((size_t)hdr[7], sizeof(uint64_t));
    bool ok = buf && w6v_adamw_desc_fill_raw(sc, (W6I)(k * 4) * (W6I)sizeof(RtSlot), hdr, 64, buf, (W6I)hdr[5]) == 1;
    free(sc);
    if (!ok) {
        free(buf);
        return rt_op_errf(errcode, errbuf, errsz, buf ? "ERR_INTERNAL" : "ERR_OOM", "ADAMW_MULTI_STEP descriptor build failed");
    }
    *desc_out = buf;
    *bytes_out = (size_t)hdr[5];
    *blk_off_out = hdr[4];
    *chunk_out = hdr[2];
    *nblk_out = (uint32_t)hdr[3];
    return true;
}
static void rt_adamw_multi_cpu(RtSlot *state, int k, RtSlot *const *slots, bool is_amp,
                               double lr, double b1, double b2, double eps, double wd, uint32_t flags) {
    RtOptimStateImg img;
    memcpy(&img, state->host_ptr, sizeof(img));
    bool use_norm = (flags & RT_OPTIM_F_USE_NORM) != 0;
    bool skip = use_norm && (img.found_inf != 0.0f);
    float inv_scale = (flags & RT_OPTIM_F_USE_SCALER) ? (float)(1.0 / (double)img.scale) : 1.0f;
    float clip_coef = use_norm ? img.clip_coef : 1.0f;
    double lr_eff = (flags & RT_OPTIM_F_LR_FROM_STATE) ? img.lr : lr;
    double b1_pow = img.beta1_pow * b1;
    double b2_pow = img.beta2_pow * b2;
    float step_size = (float)(-(lr_eff / (1.0 - b1_pow)));
    float bc2s = (float)sqrt(1.0 - b2_pow);
    float omb1 = (float)(1.0 - b1);
    float neg_b1 = -(1.0f - omb1);
    bool small_lerp = fabsf(omb1) < 0.5f;
    float b2f = (float)b2;
    float omb2 = (float)(1.0 - b2);
    float epsf = (float)eps;
    bool has_wd = wd != 0.0;
    bool decoupled = (flags & RT_OPTIM_F_DECOUPLED) != 0;
    bool zg = (flags & RT_OPTIM_F_ZERO_GRAD) != 0;
    float wd_fac = decoupled ? (float)(1.0 - lr_eff * wd) : (float)wd;
    int arity = is_amp ? 5 : 4;
    for (int t = 0; t < k; ++t) {
        float *P = (float *)slots[t * arity + 0]->host_ptr;
        void *G_raw = slots[t * arity + 1]->host_ptr;
        float *M = (float *)slots[t * arity + 2]->host_ptr;
        float *V = (float *)slots[t * arity + 3]->host_ptr;
        uint16_t *B = is_amp ? (uint16_t *)slots[t * arity + 4]->host_ptr : NULL;
        int64_t n = slots[t * arity + 0]->numel;
        if (skip) {
            if (zg && n > 0) memset(G_raw, 0, (size_t)n * (is_amp ? sizeof(uint16_t) : sizeof(float)));
            continue;
        }
        float *Gf = (float *)G_raw;
        uint16_t *Gb = (uint16_t *)G_raw;
        for (int64_t i = 0; i < n; ++i) {
            float g_in = is_amp ? rt_bf16_to_f32(Gb[i]) : Gf[i];
            float p = P[i], g = (g_in * inv_scale) * clip_coef, m = M[i], v = V[i];
            if (has_wd) {
                if (decoupled) p = p * wd_fac;
                else g = fmaf(wd_fac, p, g);
            }
            float diff = g - m;
            m = small_lerp ? fmaf(omb1, diff, m) : fmaf(diff, neg_b1, g);
            v = fmaf(omb2, g * g, v * b2f);
            float denom = sqrtf(v) / bc2s + epsf;
            p = fmaf(step_size, m / denom, p);
            P[i] = p; M[i] = m; V[i] = v;
            if (is_amp) B[i] = rt_f32_to_bf16(p);
            if (zg) {
                if (is_amp) Gb[i] = 0u;
                else Gf[i] = 0.0f;
            }
        }
    }
    if (!(flags & RT_OPTIM_F_NO_ADVANCE)) {
        if (skip) img.skipped += 1u;
        else { img.beta1_pow = b1_pow; img.beta2_pow = b2_pow; img.step += 1.0f; }
        if (use_norm) img.reserved[0] = 0u;
        memcpy(state->host_ptr, &img, sizeof(img));
    }
}

/* Forward decls for multi-tensor sparse/grad-norm/view/profiler handlers defined in alien_ml_rt.c. */
static bool rt_plan_multi_stage_desc(RtState *st, const RtPlanOp *op, struct RtPlanAdamwMulti *am,
                                     uint64_t **desc_io, size_t desc_bytes, size_t total_scratch,
                                     uint64_t blk_off, uint64_t part_off, uint64_t chunk, uint32_t nblk,
                                     CUdeviceptr *base_out, uint64_t *blk_out, uint64_t *part_out,
                                     uint64_t *chunk_out, uint32_t *nblk_out, bool *dry_out,
                                     char *errcode, char *errbuf, size_t errsz);
static bool rt_plan_parse_grad_norm_multi(RtState *st, char **toks, int ntoks, int n_inputs, int cur_op,
                                          int *last_use, RtPlanOp *op, bool *has_in_ref_out, char *errbuf, size_t errsz);
static bool rt_plan_exec_grad_norm_multi(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                                         RtSlot *const *in_slots, uint64_t *out_h, bool *mutated_ext,
                                         char *errcode, char *errbuf, size_t errsz);
static bool rt_plan_exec_view(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                              RtSlot *const *in_slots, uint64_t *out_h, char *errcode, char *errbuf, size_t errsz);
static bool rt_plan_parse_emb_multi(RtState *st, char **toks, int ntoks, int n_inputs, int cur_op,
                                    int *last_use, RtPlanOp *op, bool is_bwd, bool *has_in_ref_out, char *errbuf, size_t errsz);
static bool rt_plan_exec_emb_multi(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                                   RtSlot *const *in_slots, uint64_t *out_h, bool *mutated_ext,
                                   char *errcode, char *errbuf, size_t errsz);
static bool rt_plan_parse_rwad_multi(RtState *st, char **toks, int ntoks, int n_inputs, int cur_op,
                                     int *last_use, RtPlanOp *op, bool *has_in_ref_out, char *errbuf, size_t errsz);
static bool rt_plan_exec_rwad_multi(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                                    RtSlot *const *in_slots, uint64_t *out_h, bool *mutated_ext,
                                    char *errcode, char *errbuf, size_t errsz);
static bool rt_plan_multi_prep_cuda(RtState *st, const RtPlanOp *op, struct RtPlanAdamwMulti *am, int oslot,
                                    uint64_t *out_h, uint64_t **desc_io, size_t db, size_t tot, uint64_t bo,
                                    uint64_t po, uint64_t ch, uint32_t nb, CUdeviceptr *base, uint64_t *ubo,
                                    uint64_t *upo, uint64_t *uch, uint32_t *unb, bool *dry, char *ec, char *eb,
                                    size_t esz);
RT_NOINLINE static void handle_plan_profile(RtState *st, int fd, uint64_t req_id, char **toks, int ntoks);

/* Parses ADAMW_MULTI_STEP (mode 0, 4-tuple), ADAMW_AMP_MULTI_STEP (mode 1, 5-tuple: master grad m v model), or
 * MUON_GNS_MULTI_STEP (mode 2: <state|none> <lr> <mom> <ns_steps> <eps> <wd> <flags> <K>
 * [master grad buf model rows cols]...). */
static bool rt_plan_parse_adamw_multi(RtState *st, const char *line, size_t line_len, const W6pSpan *spans,
                                      char **toks, int ntoks, int n_inputs, int cur_op,
                                      int *last_use, RtPlanOp *op, int mode, bool *has_in_ref_out,
                                      char *errbuf, size_t errsz) {
    const char *nm = toks[0];
    int arity = mode == 1 ? 5 : 4;
    int max_nt = mode ? 2572 : 2060;
    size_t io_sz = mode ? sizeof(W6pAdamwAmpIo) : sizeof(W6pAdamwIo);
    void *io_mem = calloc(1, io_sz);
    if (!io_mem) return snprintf(errbuf, errsz, "plan %s alloc failed", nm), false;
    W6pAdamwIo *aio = (W6pAdamwIo *)io_mem;
    aio->ref_io.n_inputs = n_inputs;
    aio->ref_io.cur_op = cur_op;
    aio->ntoks = ntoks;
    aio->is_cuda = (st->is_cuda ? 1 : 0) | (mode << 1);
    if (ntoks > 0 && ntoks <= max_nt) memcpy(aio->spans, spans, (size_t)ntoks * sizeof(W6pSpan));
    int64_t rc = w6p_parse_adamw_multi_refs(line, (W6I)line_len, last_use, (W6I)cur_op * 4, io_mem, (W6I)io_sz);
    double lr = 0.0, b1 = 0.0, b2 = 0.0, eps = 0.0, wd = 0.0;
    if (rc != 1 || !rt_optim_parse_f64(toks[2], &lr) || !rt_optim_parse_f64(toks[3], &b1) ||
        !rt_optim_parse_f64(toks[4], &b2) || !rt_optim_parse_f64(toks[5], &eps) ||
        !rt_optim_parse_f64(toks[6], &wd) ||
        !rt_adamw_multi_hyper_ok(lr, b1, b2, eps, wd, aio->flags_out | (uint64_t)(mode == 2) << 32)) {
        if (rc < 0) snprintf(errbuf, errsz, "bad plan %s (code %lld)", nm, (long long)rc);
        else snprintf(errbuf, errsz, "bad plan %s hyperparameters", nm);
        free(io_mem); return false;
    }
    int k = (int)aio->k_out, nr = k * (arity + (mode == 2));
    struct RtPlanAdamwMulti *am = (struct RtPlanAdamwMulti *)calloc(1, sizeof(*am));
    RtPlanRef *refs = (RtPlanRef *)calloc((size_t)nr, sizeof(RtPlanRef));
    if (!am || !refs || (st->is_cuda && !(op->dscratch = (RtCudaScratch *)calloc(1, sizeof(RtCudaScratch))))) {
        free(am);
        free(refs);
        free(op->dscratch);
        op->dscratch = NULL;
        free(io_mem);
        return snprintf(errbuf, errsz, "plan %s alloc failed", nm), false;
    }
    const RtPlanRef *src_refs = mode ? ((W6pAdamwAmpIo *)io_mem)->refs : aio->refs;
    memcpy(refs, src_refs, (size_t)nr * sizeof(RtPlanRef));
    *am = (struct RtPlanAdamwMulti){ .state_ref = aio->state_ref, .k = k, .nrefs = arity * k, .refs = refs,
                                     .lr = lr, .beta1 = b1, .beta2 = b2, .eps = eps, .wd = wd,
                                     .flags = (uint32_t)aio->flags_out, .is_amp = mode == 1 };
    op->kind = mode == 2 ? POP_MUON_GNS_MULTI : mode ? POP_ADAMW_AMP_MULTI : POP_ADAMW_MULTI; op->adamw_multi = am;
    if (has_in_ref_out && aio->has_in_out) *has_in_ref_out = true;
    free(io_mem);
    return true;
}
/* Flushes any pending capture-time multi-op descriptors into their plan-owned
 * device scratch buffers right after cuStreamEndCapture and before the first cuGraphLaunch. */
static bool rt_plan_flush_adamw_descs(RtState *st, RtCompiledPlan *pl,
                                      char *errcode, char *errbuf, size_t errsz) {
    if (!st || !st->is_cuda || !pl || !pl->ops) return true;
    for (int i = 0; i < pl->n_ops; ++i) {
        RtPlanOp *op = &pl->ops[i];
        if (!rt_plan_is_multi_op(op->kind) || !op->adamw_multi || !op->adamw_multi->desc_pending_flush) continue;
        struct RtPlanAdamwMulti *am = op->adamw_multi;
        if (!op->dscratch || !op->dscratch->ptr || op->dscratch->bytes < am->host_desc_bytes || !am->host_desc) return rt_op_errf(errcode, errbuf, errsz, "ERR_INTERNAL", "multi-op capture scratch missing");
        CUresult r = st->cu.cuMemcpyHtoD_v2(op->dscratch->ptr, am->host_desc, am->host_desc_bytes);
        if (r != CUDA_SUCCESS) return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "multi-op descriptor flush failed: %d", r);
        am->desc_pending_flush = false;
        am->desc_uploaded = true;
    }
    return true;
}

static bool rt_adamw_multi_check_state(RtState *st, RtSlot *state, uint64_t state_h, uint32_t flags,
                                       RtOptimStateReg **reg_out, char *ec, char *eb, size_t esz) {
    if (st->is_cuda) {
        RtOptimStateReg *reg = NULL;
        if (!rt_optim_state_by_handle(st, state_h, &reg, ec, eb, esz)) return false;
        if (reg_out) *reg_out = reg;
        if (st->plan_warmup_dry || st->cu.is_capturing) return true;
        return rt_optim_check_round(reg, flags, ec, eb, esz) && rt_optim_check_step_ceiling(st, state, reg, flags, ec, eb, esz);
    }
    RtOptimStateImg cimg; memcpy(&cimg, state->host_ptr, sizeof(cimg));
    if ((flags & RT_OPTIM_F_USE_NORM) && (cimg.reserved[0] & 3u) != 2u) return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "ADAMW_MULTI_STEP USE_NORM requires a fresh finalized GRAD_NORM_MULTI");
    if (rt_optim_decode_step(cimg.step) >= 16777216ULL && !((flags & RT_OPTIM_F_USE_NORM) && cimg.found_inf != 0.0f && cimg.step == 16777216.0f)) return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "ADAMW_MULTI_STEP step counter invalid or reached 2^24 float32 ceiling");
    return true;
}

/* Applies a precomputed optimizer round/step transition allocation-free and infallibly after launch. */
static inline void rt_plan_optim_rounds_apply(const RtPlanOptimTxn *txn) {
    if (!txn) return;
    for (int j = 0; j < txn->nsh; ++j) {
        RtOptimStateReg *r = txn->regs[j];
        const W6vOptimState *s = &txn->states[j];
        r->norm_pending = s->pend != 0;
        r->norm_round = s->nr;
        r->adv_round = s->ar;
        r->step_ub = s->step_ub;
        if (s->exact == 0) r->step_exact = false;
    }
}

/* Allocation-free (stack-chunked) optimizer round/step validator and transition builder.
 * Validates rounds/ceilings fail-closed (never skipping a missing state lookup) and fills txn
 * before graph launch so the caller applies txn infallibly after cuGraphLaunch succeeds.
 * Returns 1=ok, 0=hard error, -1=uncertain 2^24 ceiling -> eager. */
static int rt_plan_optim_rounds_prepare(RtState *st, const RtCompiledPlan *pl, RtPlanOptimTxn *txn,
                                        char *ec, char *eb, size_t esz) {
    if (txn) txn->nsh = 0;
    if (!st->is_cuda || pl->n_optim_ops <= 0) return 1;
    RtPlanOptimTxn local_txn;
    RtPlanOptimTxn *out = txn ? txn : &local_txn;
    RtSlot *slots[RT_OPTIM_MAX_STATES];
    W6vOptimStep chunk[64];
    int nsh = 0;
    for (int oi = 0; oi < pl->n_optim_ops; ++oi) {
        int i = pl->optim_ops[oi];
        const struct RtPlanAdamwMulti *am = pl->ops[i].adamw_multi;
        if (!am || am->state_ref.kind != REF_HANDLE) continue;
        RtOptimStateReg *reg = NULL;
        RtSlot *sl = rt_lookup_any(st, am->state_ref.handle);
        if (!sl || !rt_optim_state_by_handle(st, am->state_ref.handle, &reg, ec, eb, esz)) {
            if (!sl) rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale optimizer state handle in plan");
            return 0;
        }
        int idx = -1;
        for (int j = 0; j < nsh; ++j) {
            if (out->regs[j] == reg) {
                idx = j;
                break;
            }
        }
        if (idx < 0) {
            if (nsh >= RT_OPTIM_MAX_STATES) {
                rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "too many optimizer states in plan");
                return 0;
            }
            out->regs[nsh] = reg;
            slots[nsh] = sl;
            nsh++;
        }
    }
    out->nsh = nsh;
    if (nsh == 0) return 1;
    for (;;) {
        for (int j = 0; j < nsh; ++j) {
            RtOptimStateReg *r = out->regs[j];
            out->states[j] = (W6vOptimState){
                r->norm_pending ? 1u : 0u, r->step_exact ? 1u : 0u, 0u, 0u,
                r->norm_round, r->adv_round, r->step_ub, 0, 0, 0
            };
        }
        bool need_eager = false;
        bool need_refresh = false;
        int64_t refresh_idx = 0;
        int64_t err_kind = 0;
        int oi = 0;
        bool first_chunk = true;
        while (oi < pl->n_optim_ops) {
            int nc = 0;
            while (oi < pl->n_optim_ops && nc < 64) {
                int i = pl->optim_ops[oi++];
                const struct RtPlanAdamwMulti *am = pl->ops[i].adamw_multi;
                if (!am || am->state_ref.kind != REF_HANDLE) continue;
                RtOptimStateReg *reg = NULL;
                RtSlot *sl = rt_lookup_any(st, am->state_ref.handle);
                if (!sl || !rt_optim_state_by_handle(st, am->state_ref.handle, &reg, ec, eb, esz)) {
                    if (!sl) rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale optimizer state handle in plan");
                    return 0;
                }
                int idx = -1;
                for (int j = 0; j < nsh; ++j) {
                    if (out->regs[j] == reg) {
                        idx = j;
                        break;
                    }
                }
                if (idx < 0) {
                    rt_op_errf(ec, eb, esz, "ERR_INTERNAL", "optimizer state index missing in plan");
                    return 0;
                }
                chunk[nc++] = (W6vOptimStep){ /* flag 256 (no_step): Muon never reads or advances the f32 step */
                    pl->ops[i].kind == POP_GRAD_NORM_MULTI ? 1u : 0u,
                    am->flags | (pl->ops[i].kind == POP_MUON_GNS_MULTI ? 256u : 0u), (uint32_t)idx, 0u
                };
            }
            bool is_last = (oi >= pl->n_optim_ops);
            if (nc == 0 && !is_last) continue;
            int64_t mode_flags = (first_chunk ? 0 : 2) | (is_last ? 0 : 4);
            int64_t hdr[6] = { nc, nsh, mode_flags, 0, 0, 0 };
            int64_t rc = w6v_optim_rounds_step(chunk, (W6I)nc * 16, out->states, (W6I)nsh * 64,
                                               hdr, (W6I)sizeof(hdr));
            first_chunk = false;
            if (rc == 0) {
                err_kind = hdr[3];
                rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG",
                           err_kind == 2 ? "optimizer step counter reached 2^24 float32 ceiling"
                                         : "USE_NORM requires a fresh finalized GRAD_NORM_MULTI");
                return 0;
            }
            if (rc == -2) {
                need_refresh = true;
                refresh_idx = hdr[4];
                break;
            }
            if (rc == -1) need_eager = true;
        }
        if (need_refresh) {
            if (refresh_idx < 0 || refresh_idx >= nsh ||
                !rt_optim_refresh_step(st, slots[refresh_idx], out->regs[refresh_idx], NULL, ec, eb, esz))
                return 0;
            continue;
        }
        return need_eager ? -1 : 1;
    }
}

static bool rt_adamw_multi_launch_cuda(RtState *st, CUdeviceptr base, uint64_t blk_off, uint64_t chunk,
                                       CUdeviceptr st_ptr, uint32_t nblk, uint32_t flags, bool is_amp,
                                       double lr, double b1, double b2, double eps, double wd,
                                       RtOptimStateReg *reg, char *ec, char *eb, size_t esz) {
    RtOptimCtx *cx = (RtOptimCtx *)st->cu.optim_ctx;
    CUdeviceptr pblk = base + (CUdeviceptr)blk_off, ptens = base + 64u;
    void *params[11] = { &pblk, &ptens, &chunk, &st_ptr, &nblk, &flags, &lr, &b1, &b2, &eps, &wd };
    CUresult r = st->cu.cuLaunchKernel(is_amp ? cx->fn_adamw_amp : cx->fn_adamw_f32, nblk, 1u, 1u, RT_OPTIM_THREADS, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
        return rt_op_errf(ec, eb, esz, "ERR_CUDA", "%s launch failed: %d", is_amp ? "ADAMW_AMP_MULTI_STEP" : "ADAMW_MULTI_STEP", r);
    }
    st->cuda_launches++;
    if (reg && !st->cu.is_capturing) rt_optim_note_opt(reg, flags);
    return true;
}

static bool rt_adamw_multi_prep_run(RtState *st, RtSlot *state, uint64_t state_h, int k, RtSlot *const *slots,
                                    bool is_amp, double lr, double b1, double b2, double eps, double wd, uint32_t flags,
                                    RtOptimStateReg **reg_out, uint64_t **desc_out, size_t *db_out,
                                    uint64_t *bo_out, uint64_t *ch_out, uint32_t *nb_out,
                                    char *ec, char *eb, size_t esz) {
    if (!rt_adamw_multi_validate_slots(st, state, state_h, k, slots, flags, is_amp, ec, eb, esz) ||
        !rt_adamw_multi_check_state(st, state, state_h, flags, reg_out, ec, eb, esz)) return false;
    if (!st->is_cuda) {
        rt_adamw_multi_cpu(state, k, slots, is_amp, lr, b1, b2, eps, wd, flags);
        return true;
    }
    return rt_cuda_ensure_optim_mod(st, ec, eb, esz) &&
           rt_adamw_multi_build_desc(st, k, slots, is_amp, desc_out, db_out, bo_out, ch_out, nb_out, ec, eb, esz);
}

static bool rt_plan_exec_adamw_multi(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                                     RtSlot *const *in_slots, uint64_t *out_h, bool *mutated_ext,
                                     char *errcode, char *errbuf, size_t errsz) {
    struct RtPlanAdamwMulti *am = op->adamw_multi;
    if (!am) return rt_op_errf(errcode, errbuf, errsz, "ERR_INTERNAL", "missing ADAMW_MULTI_STEP config");
    bool is_amp = am->is_amp;
    const char *nm = is_amp ? "ADAMW_AMP_MULTI_STEP" : "ADAMW_MULTI_STEP";
    int arity = is_amp ? 5 : 4;
    if (st->is_cuda && st->cu.is_capturing && !st->plan_own_capture) return rt_op_errf(errcode, errbuf, errsz, "ERR_CAPTURE", "plan %s does not support external CGRAPH_BEGIN capture", nm);
    RtSlot *state = rt_plan_resolve_state(st, &am->state_ref, reg_h, in_slots), *slots_buf[RT_PLAN_ADAMW_MULTI_MAX_K * 5];
    if (!state) return rt_op_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale state handle");
    for (int i = 0; i < am->k * arity; ++i)
        if (!(slots_buf[i] = rt_plan_resolve_slot(st, &am->refs[i], reg_h, in_slots)))
            return rt_op_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale %s handle", nm);
    uint64_t state_h = am->state_ref.kind == REF_HANDLE ? am->state_ref.handle : 0;
    RtOptimStateReg *reg = NULL; uint64_t *desc = NULL, blk_off = 0, chunk = 0, ub = 0, up = 0, uc = 0;
    size_t db = 0; uint32_t nblk = 0, un = 0; CUdeviceptr base = 0; bool dry = false;
    if (!rt_adamw_multi_prep_run(st, state, state_h, am->k, slots_buf, is_amp, am->lr, am->beta1, am->beta2, am->eps, am->wd,
                                 am->flags, &reg, &desc, &db, &blk_off, &chunk, &nblk, errcode, errbuf, errsz)) return false;
    int oslot = rt_alloc_slot_ex(st, DT_U32, 1, false, out_h, errbuf, errsz);
    if (oslot < 0) {
        free(desc);
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (!st->is_cuda) {
        *(uint32_t *)st->slots[oslot].host_ptr = 0u;
        if (mutated_ext && rt_plan_op_mutates_ext(op)) *mutated_ext = true;
        return true;
    }
    if (!rt_plan_multi_prep_cuda(st, op, am, oslot, out_h, &desc, db, db, blk_off, 0, chunk, nblk,
                                 &base, &ub, &up, &uc, &un, &dry, errcode, errbuf, errsz))
        return false;
    if (dry) return true;
    if (!rt_adamw_multi_launch_cuda(st, base, ub, uc, state->dev_ptr, un, am->flags, is_amp, am->lr, am->beta1, am->beta2, am->eps, am->wd, reg, errcode, errbuf, errsz)) {
        rt_free_slot_idx(st, oslot);
        *out_h = 0;
        return false;
    }
    if (mutated_ext && rt_plan_op_mutates_ext(op) && !st->cu.is_capturing) *mutated_ext = true;
    return true;
}

/* MUON_GNS_MULTI_STEP glue over the rt_plan_multi_leaves.aln leaves (validation, blob, launch list, O(K) eager blob
 * compare, CPU step). io words: [0] K [1] flags [2..6] lr..wd [7] mode [8..9] state ptr, bytes [10] desc / [11] total /
 * [12] CPU ws bytes [16] launches [17..94] launch list [95] state meta, then {ptr, nbytes, numel, meta} x 4, R, C. */
enum { RT_MU_MODE = 7, RT_MU_ST = 8, RT_MU_DB = 10, RT_MU_TOT = 11, RT_MU_WS = 12, RT_MU_NL = 16, RT_MU_L = 17,
       RT_MU_SMETA = 95, RT_MU_REC = 96, RT_MU_RW = 18 };
_Static_assert(offsetof(struct RtPlanAdamwMulti, wd) == offsetof(struct RtPlanAdamwMulti, lr) + 32 &&
               RT_MU_L + 2 * (3 + 3 * 12) <= RT_MU_SMETA && RT_MU_REC * 8 == 768 && RT_MU_RW * 8 == 144, "Muon io");
static inline void rt_muon_slot(uint64_t *r, const RtSlot *s, bool ro) {
    r[0] = s->is_cuda ? (uint64_t)s->dev_ptr : (uint64_t)(uintptr_t)s->host_ptr;
    r[1] = s->nbytes; r[2] = (uint64_t)s->numel;
    r[3] = (uint64_t)s->dtype | (uint64_t)ro << 8 | (uint64_t)s->is_cuda << 9;
}
static bool rt_plan_exec_muon_multi(RtState *st, const RtPlanOp *op, const uint64_t *reg_h, RtSlot *const *in_slots,
                                    uint64_t *out_h, bool *mutated_ext, char *ec, char *eb, size_t esz) {
    struct RtPlanAdamwMulti *am = op->adamw_multi;
    bool cu = st->is_cuda, norm = (am->flags & RT_OPTIM_F_USE_NORM) != 0, dry = false, hit = false;
    bool eager = cu && !st->plan_warmup_dry && !st->cu.is_capturing;
    bool consume = norm && !(am->flags & RT_OPTIM_F_NO_ADVANCE); /* NO_ADVANCE: a later ADAMW step consumes */
    int k = am->k, oslot = -1;
    W6I rc = 1, ion = (RT_MU_REC + 3 + 30 * (W6I)k) * 8, db = 0;
    RtSlot *s, *state = am->state_ref.kind ? rt_plan_resolve_state(st, &am->state_ref, reg_h, in_slots) : NULL;
    RtOptimStateReg *reg = NULL;
    uint64_t *io = NULL, *blob = NULL, blen = 0, u0, u1, u2;
    uint32_t u3;
    CUdeviceptr base = 0, stp = state && cu ? state->dev_ptr : 0;
    const char *code = "ERR_INVALID_ARG", *msg = NULL;
    if (cu && st->cu.is_capturing && !st->plan_own_capture)
        return rt_op_errf(ec, eb, esz, "ERR_CAPTURE", "MUON_GNS_MULTI_STEP requires plan capture");
    if (am->state_ref.kind != REF_NONE && !state) return rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale state");
    /* USE_NORM needs a fresh finalized GRAD_NORM round (rt_plan_optim_rounds_prepare checks CUDA Graph replays). */
    if (state && cu && (!rt_optim_state_by_handle(st, am->state_ref.handle, &reg, ec, eb, esz) ||
                        (norm && eager && !rt_optim_check_round(reg, RT_OPTIM_F_USE_NORM, ec, eb, esz))))
        return false;
    if (!(io = (uint64_t *)calloc((size_t)ion, 1))) return rt_op_errf(ec, eb, esz, "ERR_OOM", "MUON_GNS_MULTI_STEP io");
    io[0] = (uint64_t)k; io[1] = am->flags; memcpy(io + 2, &am->lr, 40);
    uint64_t sr[4] = { 0 }; /* writable f32 state (rt_slot_is_readonly also flags every OPTIM_STATE_NEW slot) */
    if (state) rt_muon_slot(sr, state, state->is_readonly || state->is_mmap);
    io[RT_MU_ST] = sr[0]; io[RT_MU_ST + 1] = sr[1]; io[RT_MU_SMETA] = sr[3]; io[RT_MU_MODE] = 3;
    for (int t = 0; t < 4 * k; ++t) { /* master, grad, buf, model records, then the rows, cols words */
        if (!(s = rt_plan_resolve_slot(st, &am->refs[t], reg_h, in_slots))) {
            code = "ERR_STALE_HANDLE"; msg = "stale handle"; goto fail;
        }
        rt_muon_slot(io + RT_MU_REC + (t / 4) * RT_MU_RW + (t % 4) * 4, s, rt_slot_is_readonly(s));
        if (t % 4 == 3) memcpy(io + RT_MU_REC + (t / 4) * RT_MU_RW + 16, &am->refs[4 * k + t / 4], 16);
    }
    /* Warm eager hit: mode 3 compares the inputs with the validated key of the uploaded blob in O(K) and fills the
     * launch list, skipping validation, the O(K) radix overlap sort, and the table rebuild. On a CUDA cold miss,
     * mode 4 computes desc_bytes without sorting spans so mode 1 validates and radix-sorts spans once while filling. */
    hit = eager && am->eager_uploaded && am->eager_dscratch.ptr && am->eager_host_desc &&
          am->eager_host_desc_bytes >= 256 &&
          pml_muon_plan(io, ion, am->eager_host_desc, (W6I)am->eager_host_desc_bytes) == 2;
    io[RT_MU_MODE] = cu ? 4 : 0;
    if (!hit && (rc = pml_muon_plan(io, ion, NULL, 0)) != 1) { msg = "invalid tensors or state slot"; goto fail; }
    if (norm && !cu && (((const uint8_t *)state->host_ptr)[offsetof(RtOptimStateImg, reserved)] & 3u) != 2u) {
        msg = "USE_NORM requires a fresh finalized GRAD_NORM_MULTI"; goto fail;
    }
    if ((oslot = rt_alloc_slot_ex(st, DT_U32, 1, false, out_h, eb, esz)) < 0) {
        free(io); strcpy(ec, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM"); return false;
    }
    if (!cu) {
        uint8_t *ws = (uint8_t *)malloc(io[RT_MU_WS] + 256);
        *(uint32_t *)st->slots[oslot].host_ptr = 0u;
        if (!ws) { code = "ERR_OOM"; msg = "workspace"; goto fail; }
        if (mutated_ext && rt_plan_op_mutates_ext(op)) *mutated_ext = true;
        for (int t = 0; rc > 0 && t < k; ++t) { /* 1 updated, 2 found_inf skip */
            const uint64_t *r = io + RT_MU_REC + RT_MU_RW * t;
            rc = pml_muon_cpu(io, ion, t, (void *)(uintptr_t)r[0], (W6I)r[1], (void *)(uintptr_t)r[4], (W6I)r[5],
                              (void *)(uintptr_t)r[8], (W6I)r[9], (void *)(uintptr_t)r[12], (W6I)r[13], ws,
                              (W6I)io[RT_MU_WS] + 256, state ? state->host_ptr : NULL, state ? (W6I)state->nbytes : 0);
        }
        free(ws);
        if (rc > 0 && consume) ((uint8_t *)state->host_ptr)[offsetof(RtOptimStateImg, reserved)] &= (uint8_t)~3u;
        if (rc > 0) { free(io); return true; }
        code = "ERR_INTERNAL"; msg = "CPU step failed"; goto fail;
    }
    if (!rt_cuda_plan_ops_ready(st, ec, eb, esz)) goto fail;
    db = (W6I)io[RT_MU_DB];
    if (!hit) {
        if (!(blob = (uint64_t *)calloc(1, (size_t)db))) { code = "ERR_OOM"; msg = "blob"; goto fail; }
        io[RT_MU_MODE] = 1;
        if ((rc = pml_muon_plan(io, ion, blob, db)) != 1) { msg = "invalid tensors or state slot"; goto fail; }
        if (io[RT_MU_DB] != (uint64_t)db) { code = "ERR_INTERNAL"; msg = "descriptor size mismatch"; goto fail; }
    }
    blen = io[RT_MU_TOT];
    if (!rt_plan_multi_prep_cuda(st, op, am, oslot, out_h, &blob, (size_t)db, (size_t)blen, 0, 0, 0, 0, &base, &u0, &u1,
                                 &u2, &u3, &dry, ec, eb, esz) || dry)
        { free(io); return dry; } /* prep frees the blob and the status slot on failure */
    if (mutated_ext && rt_plan_op_mutates_ext(op) && !st->cu.is_capturing) *mutated_ext = true; /* pre_sum writes buf */
    for (const uint32_t *L = (const uint32_t *)(io + RT_MU_L), *e = L + 4 * io[RT_MU_NL]; L < e; L += 4) {
        uint32_t arg = L[3]; void *pa[4] = { &base, &blen, &stp, &arg };
        CUfunction fn = st->fn_plan_muon[L[0] & 3];
        if (st->cu.cuLaunchKernel(fn, L[1], 1u, 1u, L[2], 1u, 1u, 0, st->cu.stream, pa, NULL) != CUDA_SUCCESS) {
            if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
            code = "ERR_CUDA"; msg = "launch failed"; goto fail;
        }
        st->cuda_launches++;
    }
    if (reg && consume && eager) reg->adv_round = reg->norm_round; /* consumed; Muon never advances the step */
    free(io);
    return true;
fail:
    free(io); free(blob);
    if (oslot >= 0) { rt_free_slot_idx(st, oslot); *out_h = 0; }
    return !msg ? false : rc <= 0
         ? rt_op_errf(ec, eb, esz, code, "MUON_GNS_MULTI_STEP %s (code %lld)", msg, (long long)rc)
         : rt_op_errf(ec, eb, esz, code, "MUON_GNS_MULTI_STEP %s", msg);
}

/* Standalone RPC: ADAMW_MULTI_STEP (4-tuple) or ADAMW_AMP_MULTI_STEP (5-tuple: master grad m v model). */
RT_NOINLINE static void handle_adamw_multi_step(RtState *st, int fd, uint64_t req_id, char **toks, int ntoks, bool is_amp) {
    int arity = is_amp ? 5 : 4;
    uint64_t state_h = 0, flags64 = 0; double lr = 0.0, b1 = 0.0, b2 = 0.0, eps = 0.0, wd = 0.0; int k = 0;
    if (ntoks < 11 + arity || !rt_parse_u64(toks[3], &state_h) || !rt_optim_parse_f64(toks[4], &lr) ||
        !rt_optim_parse_f64(toks[5], &b1) || !rt_optim_parse_f64(toks[6], &b2) || !rt_optim_parse_f64(toks[7], &eps) ||
        !rt_optim_parse_f64(toks[8], &wd) || !rt_parse_u64(toks[9], &flags64) || !rt_parse_int(toks[10], &k) ||
        k < 1 || k > RT_PLAN_ADAMW_MULTI_MAX_K || ntoks != 11 + arity * k || flags64 > UINT32_MAX ||
        !rt_adamw_multi_hyper_ok(lr, b1, b2, eps, wd, (uint32_t)flags64)) {
        send_err(fd, req_id, 0, "ERR_PARSE", is_amp ? "bad ADAMW_AMP_MULTI_STEP arguments" : "bad ADAMW_MULTI_STEP arguments"); return;
    }
    if (st->is_cuda && st->cu.is_capturing) { send_err(fd, req_id, 0, "ERR_CAPTURE", "standalone multi-tensor AdamW not allowed during capture"); return; }
    RtSlot *state = rt_lookup_any(st, state_h), *slots_buf[RT_PLAN_ADAMW_MULTI_MAX_K * 5];
    if (!state) { send_err(fd, req_id, 0, "ERR_STALE_HANDLE", "stale state handle"); return; }
    uint64_t shs[RT_PLAN_ADAMW_MULTI_MAX_K * 5]; int32_t sidx[RT_PLAN_ADAMW_MULTI_MAX_K * 5];
    for (int i = 0; i < k * arity; ++i)
        if (!rt_parse_u64(toks[11 + i], &shs[i])) { send_err(fd, req_id, 0, "ERR_STALE_HANDLE", is_amp ? "stale ADAMW_AMP_MULTI_STEP handle" : "stale ADAMW_MULTI_STEP handle"); return; }
    if (w6e_resolve_in_handles(shs, (W6I)(k * arity) * 8, st->slots, (W6I)sizeof(st->slots), sidx, (W6I)(k * arity) * 4) != 1) {
        send_err(fd, req_id, 0, "ERR_STALE_HANDLE", is_amp ? "stale ADAMW_AMP_MULTI_STEP handle" : "stale ADAMW_MULTI_STEP handle");
        return;
    }
    uint64_t ep = st->comp_epoch ? st->comp_epoch : 1u;
    for (int i = 0; i < k * arity; ++i) {
        slots_buf[i] = &st->slots[sidx[i]];
        if (slots_buf[i]->is_cuda) slots_buf[i]->last_use_epoch = ep;
    }
    char ec[64] = {0}, eb[256] = {0}; RtOptimStateReg *reg = NULL;
    uint64_t *desc = NULL, blk_off = 0, chunk = 0; size_t db = 0; uint32_t nblk = 0;
    if (!rt_adamw_multi_prep_run(st, state, state_h, k, slots_buf, is_amp, lr, b1, b2, eps, wd, (uint32_t)flags64,
                                 &reg, &desc, &db, &blk_off, &chunk, &nblk, ec, eb, sizeof(eb))) {
        send_err(fd, req_id, 0, ec[0] ? ec : "ERR_INVALID_ARG", eb); return;
    }
    if (!st->is_cuda) { send_ok(fd, req_id, NULL); return; }
    RtOptimCtx *cx = (RtOptimCtx *)st->cu.optim_ctx;
    if (rt_cuda_sync(st) != CUDA_SUCCESS) { free(desc); send_err(fd, req_id, 0, "ERR_CUDA", "CUDA sync failed before multi-tensor AdamW"); return; }
    if (cx->multi_step_alloc < db) {
        if (cx->multi_step_dev) { (void)st->cu.cuMemFree_v2(cx->multi_step_dev); cx->multi_step_dev = 0; cx->multi_step_alloc = 0; }
        size_t alloc_sz = (db + 4095u) & ~(size_t)4095u;
        if (st->cu.cuMemAlloc_v2(&cx->multi_step_dev, alloc_sz) != CUDA_SUCCESS) { free(desc); send_err(fd, req_id, 0, "ERR_OOM", "multi-tensor AdamW scratch alloc failed"); return; }
        cx->multi_step_alloc = alloc_sz; st->cuda_allocs++;
    }
    CUresult r = st->cu.cuMemcpyHtoD_v2(cx->multi_step_dev, desc, db); free(desc);
    if (r != CUDA_SUCCESS) { send_err(fd, req_id, 0, "ERR_CUDA", "multi-tensor AdamW descriptor upload failed"); return; }
    if (!rt_adamw_multi_launch_cuda(st, cx->multi_step_dev, blk_off, chunk, state->dev_ptr, nblk, (uint32_t)flags64, is_amp,
                                    lr, b1, b2, eps, wd, reg, ec, eb, sizeof(eb))) { send_err(fd, req_id, 0, ec[0] ? ec : "ERR_CUDA", eb); return; }
    send_ok(fd, req_id, NULL);
}

static bool rt_plan_parse_op(RtState *st, const char *line, size_t line_len, W6pOpIo *op_io,
                             char **toks, int ntoks, int n_inputs, int cur_op, int *last_use,
                             RtPlanOp *op, char *errcode, char *errbuf, size_t errsz) {
    memset(op, 0, sizeof(*op));
#define P_ERR(m) ((errbuf[0] ? 0 : snprintf(errbuf, errsz, "%s", (m))), false)
    const char *v = toks[0];
    if (!st->is_cuda && strcmp(v, "FILL") != 0 && strcmp(v, "ALLOC") != 0 &&
        strcmp(v, "TOPK_F32") != 0 && strcmp(v, "CPU_FUSED") != 0 && rt_cpu_fused_is_plan_verb(v)) {
        W6eCpuVerbIo vio = { .ntoks = ntoks, .n_inputs = n_inputs, .cur_op = cur_op };
        if (ntoks > 0 && ntoks <= 24) memcpy(vio.spans, op_io->spans, (size_t)ntoks * sizeof(W6pSpan));
        if (w6e_cpu_verb_parse(line, (int64_t)line_len, last_use, (int64_t)cur_op * 4, &vio, (int64_t)sizeof(vio)) != 1)
            return P_ERR("bad plan CPU verb");
        if (!(op->cpu_verb = (RtCpuVerbOp *)malloc(sizeof(RtCpuVerbOp)))) return P_ERR("OOM");
        *op->cpu_verb = vio.cv;
        memcpy(op->refs, vio.refs, sizeof(op->refs));
        op->kind = POP_CPU_VERB;
        return true;
    }
    op_io->ref_io.n_inputs = n_inputs;
    op_io->ref_io.cur_op = cur_op;
    op_io->ntoks = ntoks;
    op_io->is_cuda = st->is_cuda ? 1 : 0;
    op_io->max_kernels = RT_MAX_KERNELS;
    int64_t rc = w6p_parse_op_line(line, (int64_t)line_len, last_use, (int64_t)cur_op * 4, op_io, (int64_t)sizeof(*op_io));
    if (rc == 0) { snprintf(errbuf, errsz, "unsupported plan op: %s", v); return false; }
    if (rc < 0) { snprintf(errbuf, errsz, "bad plan %s (code %u)", v, op_io->out.err_sub); return false; }
    const W6pOpOut *o = &op_io->out;
    if (o->kind == POP_CPU_FUSED) {
        if (st->is_cuda) return P_ERR("CPU_FUSED requires a CPU backend");
        return rt_plan_parse_cpu_fused_spans(line, line_len, op_io->spans, ntoks, n_inputs, op, errbuf, errsz);
    }
    (void)w6e_apply_op_out(op_io, (int64_t)sizeof(*op_io), op, (int64_t)sizeof(*op));
    if (o->sub_tok != UINT32_MAX) strcpy(op->sub_op, toks[o->sub_tok]);
    if (o->flags & 1u) {
        if (!(op->dscratch = (RtCudaScratch *)calloc(1, sizeof(RtCudaScratch)))) return P_ERR("OOM");
    }
    if (o->flags & 2u) {
        if (!(op->lt_route = (int *)calloc(1, sizeof(int)))) { free(op->dscratch); op->dscratch = NULL; return P_ERR("OOM"); }
    }
    if (o->flags & 4u) {
        if (!(op->og_cfg = (RtOgCfg *)calloc(1, sizeof(RtOgCfg)))) return P_ERR("OOM");
        if (op->kind == POP_ADAMW_GUARDED) op->og_cfg->step = op->dims[0];
        if (op->kind == POP_ADAGRAD_GUARDED) { op->og_cfg->V = op->dims[0]; op->og_cfg->D = op->dims[1]; }
    }
    for (uint32_t fi = 0; fi < o->n_fs; ++fi) {
        int32_t ti = (int32_t)o->fs_tok[fi];
        uint32_t dst = o->fs_dst[fi], md = o->fs_dt[fi];
        bool ok = false;
        if (md == 200u) {
            ok = rt_parse_scalar_val(DT_F32, ti >= 0 ? toks[ti] : "1", &op->scalar) && isfinite(op->scalar.val.f32);
        } else if (md == 201u) {
            AlienArg sc;
            ok = rt_parse_scalar_val(DT_F32, toks[ti], &sc) && sc.val.f32 > 0 && isfinite(sc.val.f32);
            if (ok) op->fparams[0] = sc.val.f32;
        } else if (dst == 0u) {
            ok = rt_parse_scalar_val((RtDtype)md, toks[ti], &op->scalar);
        } else if (dst <= 3u) {
            ok = rt_plan_parse_f64_tok(toks[ti], &op->fparams[dst - 1u]);
        } else if (dst >= 10u && dst <= 15u && op->og_cfg) {
            RtOgCfg *c = op->og_cfg;
            double *ogp[5] = { &c->lr, &c->beta1, &c->beta2, &c->eps, &c->wd };
            ok = dst < 15u ? rt_og_f64(toks[ti], ogp[dst - 10u]) : rt_og_parse_inv_lit(toks[ti], c);
        }
        if (!ok) {
            free(op->dscratch);
            free(op->lt_route);
            free(op->og_cfg);
            op->dscratch = NULL;
            op->lt_route = NULL;
            op->og_cfg = NULL;
            snprintf(errbuf, errsz, "bad plan %s", v);
            return false;
        }
    }
    if (o->flags & 4u) {
        RtOgCfg *c = op->og_cfg;
        bool ok = op->kind == POP_ADAMW_GUARDED ? (rt_og_adam_cfg_ok(c) && (rt_og_prepare_bias(c, op->refs[5].kind != REF_NONE), rt_og_bias_ok(c)))
                : op->kind == POP_ADAGRAD_GUARDED ? rt_og_adagrad_cfg_ok(c)
                : (c->beta1 >= 0.0 && c->beta1 < 1.0 && c->beta2 >= 0.0 && c->beta2 < 1.0);
        if (!ok) {
            free(op->og_cfg);
            op->og_cfg = NULL;
            snprintf(errbuf, errsz, "bad plan %s hyperparameters", v);
            return false;
        }
    }
    if (o->flags & 64u) {
        RtEwChainSpec *spec = (RtEwChainSpec *)calloc(1, sizeof(*spec));
        if (!spec) return P_ERR("OOM");
        spec->n_steps = (int)op->dims[0];
        for (int s = 0; s < spec->n_steps; ++s) {
            if (!rt_ew_chain_parse_step(toks[3 + s], &spec->steps[s])) {
                free(spec); snprintf(errbuf, errsz, "bad plan EW_CHAIN step %d", s); return false;
            }
        }
        op->ew_chain = spec;
    }
    if (o->flags & 128u) {
        int kid = (int)o->kl_kid;
        if (!st->kernels[kid].in_use) return P_ERR("bad plan KERNEL_LAUNCH header");
        if (o->kl_smem > 0u && !rt_cuda_kernel_validate_smem(st, &st->kernels[kid], o->kl_smem, NULL, errcode, errbuf, errsz))
            return false;
        RtPlanKernelLaunch *kl = (RtPlanKernelLaunch *)calloc(1, sizeof(*kl));
        if (!kl) return P_ERR("OOM");
        (void)w6e_init_klaunch_hdr(op_io, (int64_t)sizeof(*op_io), kl, (int64_t)sizeof(*kl));
        for (int a = 0; a < kl->nargs; ++a) {
            W6pKlArgIo ka = {0};
            ka.ref_io.n_inputs = n_inputs; ka.ref_io.cur_op = cur_op;
            const char *sp = toks[10 + a];
            if (w6p_parse_klaunch_arg(sp, (int64_t)strlen(sp), last_use, (int64_t)cur_op * 4, &ka, (int64_t)sizeof(ka)) != 1) {
                free(kl); return P_ERR("bad plan kernel arg");
            }
            kl->args[a].arg_kind = (uint8_t)ka.arg_kind;
            kl->args[a].dtype = (RtDtype)ka.dtype;
            kl->args[a].writes_ext = ka.writes_ext != 0u;
            if (ka.arg_kind == 3u) {
                if (!rt_parse_scalar_val((RtDtype)ka.dtype, sp + ka.val_off, &kl->args[a].scalar)) {
                    free(kl); return P_ERR("bad plan kernel scalar");
                }
            } else {
                kl->args[a].ref = ka.ref_io.ref;
            }
        }
        /* CR5-W1: a rerouted column reduction keeps its partial sums in plan-owned scratch, so a
         * captured graph never replays into a pooled block that a later allocation reuses. */
        if (o->kl_smem == 0u && st->is_cuda && st->kernels[kid].colred &&
            !(op->dscratch = (RtCudaScratch *)calloc(1, sizeof(RtCudaScratch)))) {
            free(kl); return P_ERR("OOM");
        }
        op->klaunch = kl;
    }
    return true;
#undef P_ERR
}

/* PLAN_CREATE alone accepts h:<handle>:<dtype>:<numel>. Check and strip the
 * annotation once; the generation-checked reference guards the same slot at replay. */
static bool rt_plan_check_resident_refs(RtState *st, char *line_buf, size_t llen, W6pOpIo *op_io,
                                        char *errcode, char *errbuf, size_t errsz) {
    int64_t rc = w6v_check_resident_refs(line_buf, (W6I)llen + 1, st->slots, (W6I)sizeof(st->slots), op_io, (W6I)sizeof(*op_io));
    if (rc == 1) return true;
    return rt_op_err(errcode, errbuf, errsz, rc == -2 ? "ERR_STALE_HANDLE" : rc == -3 ? "BAD_SHAPE" : "ERR_PARSE",
                     rc == -2 ? "invalid typed resident handle" : rc == -3 ? "typed resident dtype/numel mismatch" : "bad typed resident reference");
}

static bool rt_plan_create_buf(RtState *st, const char *raw, size_t raw_len,
                               int *out_plan_id, int *failed_at,
                               char *errcode, char *errbuf, size_t errsz) {
    *failed_at = 0;
    if (!raw || raw_len == 0 || raw_len > RT_MAX_BLOB_READ_BYTES)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "invalid plan buffer length");
    if (memchr(raw, '\0', raw_len) || memchr(raw, '\r', raw_len))
        return rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "NUL/CR not allowed in plan");
    int slot_id = -1;
    for (int i = 1; i < RT_MAX_PLANS; ++i) {
        if (!st->plans[i]) {
            slot_id = i;
            break;
        }
    }
    if (slot_id < 0) return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "plan table full (max %d)", RT_MAX_PLANS - 1);
    RtPlanScratch *ps = rt_plan_ensure_scratch(st);
    if (!ps) return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "plan scratch allocation failed");
    W6pHdrWork *hw = (W6pHdrWork *)malloc(sizeof(*hw));
    if (!hw) { strcpy(errcode, "ERR_OOM"); return false; }
    int64_t hdr[4] = {0};
    if (w6p_parse_plan_header(raw, (W6I)raw_len, hw, (W6I)sizeof(*hw), hdr, 32) != 1) {
        static const char *const k_hdr_msgs[11] = {
            "bad plan header",
            "invalid plan buffer length",
            "NUL/CR not allowed in plan",
            "plan exceeds max line limit",
            "plan too short",
            "malformed INPUTS line",
            "malformed OUTPUTS line",
            "bad output reg",
            "duplicate output reg",
            "malformed NOPS line",
            "output reg out of range",
        };
        int64_t hc = (hdr[3] >= 1 && hdr[3] <= 10) ? hdr[3] : 0;
        free(hw);
        return rt_op_err(errcode, errbuf, errsz,
                         (hc == 8 || hc == 10) ? "ERR_INVALID_ARG" : "ERR_PARSE",
                         k_hdr_msgs[hc]);
    }
    uint64_t ni = (uint64_t)hdr[0], no = (uint64_t)hdr[1], k = (uint64_t)hdr[2];
    size_t max_line = 1;
    for (uint64_t i = 0; i < k; ++i) if (hw->op_lines[i].slen > max_line) max_line = hw->op_lines[i].slen;
    int *out_regs = (int *)malloc((no > 0 ? no : 1) * sizeof(int));
    RtCompiledPlan *pl = (RtCompiledPlan *)calloc(1, sizeof(RtCompiledPlan));
    RtPlanOp *ops = (RtPlanOp *)calloc(k > 0 ? k : 1, sizeof(RtPlanOp));
    int *expire_head = (int *)malloc((k > 0 ? k : 1) * sizeof(int));
    int *expire_next = (int *)malloc((k > 0 ? k : 1) * sizeof(int));
    int *last_use = (int *)malloc((k > 0 ? k : 1) * sizeof(int));
    bool *is_out = (bool *)calloc(k > 0 ? k : 1, sizeof(bool));
    char *line_buf = (char *)malloc(max_line + 1u);
    W6pOpIo *op_io = (W6pOpIo *)malloc(sizeof(*op_io));
    uint8_t *gwork = (uint8_t *)malloc(32u + (size_t)(k ? k : 1) * 18u);
    if (!out_regs || !pl || !ops || !expire_head || !expire_next || !last_use || !is_out || !line_buf || !op_io || !gwork) {
        free(hw);
        free(out_regs);
        free(pl);
        free(ops);
        free(expire_head);
        free(expire_next);
        free(last_use);
        free(is_out);
        free(line_buf);
        free(op_io);
        free(gwork);
        strcpy(errcode, "ERR_OOM");
        return false;
    }
    for (uint64_t i = 0; i < no; ++i) {
        out_regs[i] = hw->out_regs[i];
        is_out[out_regs[i]] = true;
    }
    for (uint64_t i = 0; i < k; ++i) last_use[i] = (int)i;
    pl->n_inputs = (int)ni;
    pl->n_outputs = (int)no;
    pl->n_ops = (int)k;
    pl->out_regs = out_regs;
    pl->ops = ops;
    pl->expire_head = expire_head;
    pl->expire_next = expire_next;
    char **toks = ps->create_toks;
    for (uint64_t i = 0; i < k; ++i) {
        size_t llen = hw->op_lines[i].slen;
        memcpy(line_buf, raw + hw->op_lines[i].off, llen);
        line_buf[llen] = '\0';
        int ont = (int)w6p_split_line_spans(line_buf, (int64_t)llen, op_io->spans, (int64_t)sizeof(op_io->spans), RT_PLAN_MAX_IO + 16);
        if (ont <= 0) { rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "empty plan op at %llu", (unsigned long long)i); goto create_fail; }
        op_io->ntoks = ont;
        if (!rt_plan_check_resident_refs(st, line_buf, llen, op_io, errcode, errbuf, errsz)) { *failed_at = (int)i; goto create_fail; }
        for (int ti = 0; ti < ont; ++ti) { line_buf[op_io->spans[ti].off + op_io->spans[ti].slen] = '\0'; toks[ti] = line_buf + op_io->spans[ti].off; }
        errcode[0] = '\0'; errbuf[0] = '\0';
        int am_mode = strcmp(toks[0], "MUON_GNS_MULTI_STEP") == 0 ? 2 : strcmp(toks[0], "ADAMW_AMP_MULTI_STEP") == 0;
        bool parsed_ok = (am_mode || strcmp(toks[0], "ADAMW_MULTI_STEP") == 0)
            ? rt_plan_parse_adamw_multi(st, line_buf, llen, op_io->spans, toks, ont, (int)ni, (int)i, last_use, &ops[i],
                                        am_mode, &pl->has_adamw_multi_in_ref, errbuf, errsz)
            : strcmp(toks[0], "GRAD_NORM_MULTI") == 0
            ? rt_plan_parse_grad_norm_multi(st, toks, ont, (int)ni, (int)i, last_use, &ops[i], &pl->has_adamw_multi_in_ref, errbuf, errsz)
            : (strcmp(toks[0], "EMB_BAG_MULTI") == 0 || strcmp(toks[0], "EMB_BAG_BWD_MULTI") == 0)
            ? rt_plan_parse_emb_multi(st, toks, ont, (int)ni, (int)i, last_use, &ops[i], strcmp(toks[0], "EMB_BAG_BWD_MULTI") == 0, &pl->has_adamw_multi_in_ref, errbuf, errsz)
            : strcmp(toks[0], "ROWWISE_ADAGRAD_MULTI") == 0
            ? rt_plan_parse_rwad_multi(st, toks, ont, (int)ni, (int)i, last_use, &ops[i], &pl->has_adamw_multi_in_ref, errbuf, errsz)
            : rt_plan_parse_op(st, line_buf, llen, op_io, toks, ont, (int)ni, (int)i, last_use, &ops[i], errcode, errbuf, errsz);
        if (!parsed_ok) { *failed_at = (int)i; if (!errcode[0]) strcpy(errcode, "ERR_PARSE"); goto create_fail; }
        if (ops[i].kind == POP_VIEW && ops[i].refs[0].kind == REF_INPUT) pl->has_adamw_multi_in_ref = true;
        if (ops[i].kind == POP_PAGED_ATTN_APPEND) pl->has_paged_append = true;
        ops[i].run_count_ptr = &pl->run_count;
    }
    /* Reject POP_ALLOC ZERO_ONCE (and transitive POP_VIEW aliases) plan outputs in O(k),
     * propagate POP_VIEW lifetimes back to their source register (keeping sources of output VIEWs
     * alive until after output clone), build expire_head/expire_next, and collect optim_ops. */
    int64_t ghdr[4] = { (int64_t)k, 0, 0, 0 };
    memcpy(gwork, ghdr, 32);
    if (k > 0) memcpy(gwork + 32u, last_use, (size_t)k * 4u);
    int64_t prc = w6e_pl_post_graph(ops, (int64_t)(k * sizeof(RtPlanOp)), is_out, (int64_t)k, gwork, (int64_t)(32u + (size_t)(k ? k : 1) * 18u));
    memcpy(ghdr, gwork, 32);
    if (prc != 1) {
        *failed_at = prc == 0 ? (int)ghdr[2] : 0;
        rt_op_errf(errcode, errbuf, errsz, prc == 0 ? "ERR_INVALID_ARG" : "ERR_INTERNAL",
                   prc == 0 ? "plan ALLOC ZERO_ONCE cannot be a plan output" : "plan expiry build failed");
        goto create_fail;
    }
    pl->has_zero_once = ghdr[1] != 0;
    for (uint64_t i = 0; i < k; ++i) {
        if (ops[i].kind == POP_KERNEL_LAUNCH && ops[i].klaunch && ops[i].klaunch->smem_bytes > 0u) {
            errcode[0] = '\0'; errbuf[0] = '\0';
            if (!rt_cuda_kernel_prepare_smem(st, &st->kernels[ops[i].klaunch->kid], ops[i].klaunch->smem_bytes, errcode, errbuf, errsz)) {
                *failed_at = (int)i; if (!errcode[0]) strcpy(errcode, "ERR_UNSUPPORTED"); goto create_fail;
            }
        }
    }
    if (k > 0) {
        memcpy(last_use, gwork + 32u, (size_t)k * 4u);
        memcpy(expire_head, gwork + 32u + (size_t)k * 4u, (size_t)k * 4u);
        memcpy(expire_next, gwork + 32u + (size_t)k * 8u, (size_t)k * 4u);
        for (uint64_t i = 0; i < k; ++i)
            if (gwork[32u + (size_t)k * 16u + i] && ops[i].klaunch && !ops[i].klaunch->checked) ops[i].dims[7] = 1;
    }
    free(hw);
    free(line_buf);
    free(op_io);
    pl->last_use = last_use;
    pl->is_out = is_out;
    pl->arena_last_n_in = -1;
    if (!st->is_cuda && rt_plan_is_arena_safe(pl)) pl->arena_enable = !rt_plan_env_eq("ALIEN_ML_PLAN_ARENA", '0');
    else if (st->is_cuda) {
        const char *cmax = getenv("ALIEN_ML_PLAN_CUDA_ARENA_MAX_BYTES");
        uint64_t mb = RT_PLAN_CUDA_ARENA_MAX_BYTES;
        bool ok = !(cmax && cmax[0]) || (rt_parse_u64(cmax, &mb) && mb > 0u);
        pl->cg_arena_enable = ok && !rt_plan_env_eq("ALIEN_ML_PLAN_CUDA_ARENA", '0');
        pl->cg_arena_max_bytes = ok ? (size_t)(mb < RT_PLAN_CUDA_ARENA_MAX_BYTES ? mb : RT_PLAN_CUDA_ARENA_MAX_BYTES) : 0u;
    }
    pl->id = rt_plan_make_id(st, slot_id);
    /* Enable CUDA Graph auto-capture on CUDA sessions for static-shape plans only
     * when explicitly opted in via ALIEN_ML_PLAN_CGRAPH=1. Default stays off so
     * existing callers (and byte-for-byte sync-count regression tests) are not
     * disturbed; high-level ml-compile-fast enables it when the reduce-overhead
     * path is desired. ALIEN_ML_PLAN_CGRAPH=0 unconditionally disables it. */
    if (st->is_cuda && st->cu.loaded && rt_cgraph_plan_supported(st) && rt_plan_is_cgraph_safe(pl)) {
        pl->cgraph_enable = st->plan_cgraph_mode != 0 ? (st->plan_cgraph_mode > 0) : rt_plan_env_eq("ALIEN_ML_PLAN_CGRAPH", '1');
    }
    pl->cg_mutates_ext = rt_plan_mutates_ext(pl);
    int nop = (int)ghdr[3];
    if (nop > 0) {
        pl->optim_ops = (int *)malloc((size_t)nop * sizeof(int));
        if (!pl->optim_ops) { free(gwork); rt_plan_free_struct(pl); return rt_op_err(errcode, errbuf, errsz, "ERR_OOM", "plan optim_ops OOM"); }
        memcpy(pl->optim_ops, gwork + 32u + (size_t)k * 12u, (size_t)nop * 4u);
        pl->n_optim_ops = nop;
    }
    free(gwork);
    /* CR3-W1: zero-copy bound replay inputs (ALIEN_ML_PLAN_CG_BIND=0 keeps every input staged). */
    if (pl->cgraph_enable) {
        pl->cg_bind_enable = !rt_plan_env_eq("ALIEN_ML_PLAN_CG_BIND", '0');
        pl->cg_bcopy_enable = !rt_plan_env_eq("ALIEN_ML_PLAN_CG_BATCH_COPY", '0');
        rt_plan_cgp_env(pl); /* CR11-W5 */
        if (pl->has_adamw_multi_in_ref) pl->cg_patch_enable = false;
    }
    st->plans[slot_id] = pl;
    *out_plan_id = pl->id;
    return true;
create_fail:
    free(hw);
    free(line_buf);
    free(op_io);
    free(gwork);
    free(last_use);
    free(is_out);
    rt_plan_free_struct(pl);
    return false;
}
/* Use the same f32 operation and exceptional-value rules as eager rt_ops: the activations are
 * rt_ops.h's one-lane helpers, equal to a lane of the vector tiles below and of eager EW_UNARY.
 * ReLU decides on the bit pattern (rt_relu_f32 / rt_relu_f64): the old isnan-guarded `a > 0`
 * select was if-converted into a signaling compare, raising FE_INVALID on a quiet-NaN lane. */
static inline float rt_cpu_fused_scalar(unsigned code, float a, float b) {
    switch (code) {
        case CF_ADD: return a + b;
        case CF_SUB: return a - b;
        case CF_MUL: return a * b;
        case CF_DIV: return a / b;
        case CF_NEG: return -a;
        case CF_ABS: return fabsf(a);
        case CF_SQRT: return sqrtf(a);
        case CF_RSQRT: return 1.0f / sqrtf(a);
        case CF_RELU: return rt_relu_f32(a);
        case CF_EXP: return rt_exp_f32(a);
        case CF_TANH: return rt_tanh_f32(a);
        case CF_SIGMOID: return rt_sigmoid_f32(a);
        case CF_SILU: return rt_silu_f32(a);
        case CF_GELU: return rt_gelu_f32(a);
        default: return 0.0f;
    }
}

static inline double rt_cpu_fused_scalar_wide(unsigned code, double a, double b) {
    switch (code) {
        case CF_ADD: return a + b;
        case CF_SUB: return a - b;
        case CF_MUL: return a * b;
        case CF_DIV: return a / b;
        case CF_NEG: return -a;
        case CF_ABS: return fabs(a);
        case CF_SQRT: return sqrt(a);
        case CF_RSQRT: return 1.0 / sqrt(a);
        case CF_RELU: return rt_relu_f64(a);
        default: return 0.0;
    }
}

static inline RtCpuFusedValue rt_cpu_fused_scalar_insn(const RtCpuFusedInsn *ins, const RtCpuFusedValue *r) {
    unsigned code = ins->code;
    if (code == CF_WIDEN) return (RtCpuFusedValue){.f64 = (double)r[ins->a].f32};
    if (code == CF_NARROW) return (RtCpuFusedValue){.f32 = (float)r[ins->a].f64};
    if (ins->wide)
        return (RtCpuFusedValue){.f64 = rt_cpu_fused_scalar_wide(code, r[ins->a].f64,
                                                              code <= CF_DIV ? r[ins->b].f64 : 0.0)};
    return (RtCpuFusedValue){.f32 = rt_cpu_fused_scalar(code, r[ins->a].f32,
                                                     code <= CF_DIV ? r[ins->b].f32 : 0.0f)};
}

#if defined(__AVX512F__)
/* Eager EW_UNARY's lane-wise kernels on one 16-column tile: each lane depends on its own input
 * alone (polynomial in range, trap-safe libm outside it), so tiles, scalar tail columns
 * (rt_cpu_fused_scalar) and eager agree bit for bit wherever a column falls. */
static inline __m512 rt_cpu_fused_activation(unsigned code, __m512 x) {
    switch (code) {
        case CF_EXP: return rt_avx512_exp_full_ps(x);
        case CF_TANH: return rt_avx512_tanh_ps(x);
        case CF_SIGMOID: return rt_avx512_sigmoid_ps(x);
        case CF_SILU: return rt_avx512_silu_ps(x);
        default: return rt_avx512_gelu_ps(x);
    }
}

/* Evaluate several independent tiles per dispatch, amortizing bytecode decode. */
#define RT_CPU_FUSED_TILES 4

typedef union {
    __m512 f32[RT_CPU_FUSED_TILES];
    struct { __m512d lo, hi; } f64[RT_CPU_FUSED_TILES];
} RtCpuFusedVec;

static inline __m512d rt_cpu_fused_vector_wide(unsigned code, __m512d a, __m512d b) {
    switch (code) {
        case CF_ADD: return _mm512_add_pd(a, b);
        case CF_SUB: return _mm512_sub_pd(a, b);
        case CF_MUL: return _mm512_mul_pd(a, b);
        case CF_DIV: return _mm512_div_pd(a, b);
        case CF_NEG:
            return _mm512_castsi512_pd(_mm512_xor_si512(_mm512_castpd_si512(a), _mm512_set1_epi64(INT64_MIN)));
        case CF_ABS:
            return _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(a), _mm512_set1_epi64(INT64_MAX)));
        case CF_SQRT: return _mm512_sqrt_pd(a);
        case CF_RSQRT: return _mm512_div_pd(_mm512_set1_pd(1.0), _mm512_sqrt_pd(a));
        default: return rt_avx512_relu_pd(a);
    }
}

/* Evaluate only the transitive tile dependencies of this sum or final output.
 * Row constants (including earlier reductions) already occupy their registers. */
static inline void rt_cpu_fused_tiles(const RtCpuFused *p, uint8_t result, int64_t col, int count,
                                     const float *const *src, RtCpuFusedVec *r) {
    uint32_t pending = p->insns[result].tiles;
    while (pending) {
        unsigned i = (unsigned)__builtin_ctz(pending);
        pending &= pending - 1;
        const RtCpuFusedInsn *ins = &p->insns[i];
        unsigned code = ins->code;
        if (code == CF_INPUT) {
            for (int k = 0; k < count; ++k) r[i].f32[k] = _mm512_loadu_ps(src[i] + col + 16 * k);
            continue;
        }
        if (code == CF_WIDEN) {
            for (int k = 0; k < count; ++k) {
                __m512 f = r[ins->a].f32[k];
                r[i].f64[k].lo = _mm512_cvtps_pd(_mm512_castps512_ps256(f));
                r[i].f64[k].hi = _mm512_cvtps_pd(_mm512_castps512_ps256(_mm512_shuffle_f32x4(f, f, 0x4e)));
            }
            continue;
        }
        if (code == CF_NARROW) {
            for (int k = 0; k < count; ++k) {
                __m512 lo = _mm512_castps256_ps512(_mm512_cvtpd_ps(r[ins->a].f64[k].lo));
                __m512 hi = _mm512_castps256_ps512(_mm512_cvtpd_ps(r[ins->a].f64[k].hi));
                r[i].f32[k] = _mm512_shuffle_f32x4(lo, hi, 0x44);
            }
            continue;
        }
        if (ins->wide) {
            for (int k = 0; k < count; ++k) {
                __m512d blo = code <= CF_DIV ? r[ins->b].f64[k].lo : _mm512_setzero_pd();
                __m512d bhi = code <= CF_DIV ? r[ins->b].f64[k].hi : _mm512_setzero_pd();
                r[i].f64[k].lo = rt_cpu_fused_vector_wide(code, r[ins->a].f64[k].lo, blo);
                r[i].f64[k].hi = rt_cpu_fused_vector_wide(code, r[ins->a].f64[k].hi, bhi);
            }
            continue;
        }
        const __m512 *a = r[ins->a].f32, *b = r[ins->b].f32;
        __m512 *out = r[i].f32;
#define CF_TILE_MAP(expr) do { for (int k = 0; k < count; ++k) out[k] = (expr); } while (0)
        switch (code) {
            case CF_ADD: CF_TILE_MAP(_mm512_add_ps(a[k], b[k])); break;
            case CF_SUB: CF_TILE_MAP(_mm512_sub_ps(a[k], b[k])); break;
            case CF_MUL: CF_TILE_MAP(_mm512_mul_ps(a[k], b[k])); break;
            case CF_DIV: CF_TILE_MAP(_mm512_div_ps(a[k], b[k])); break;
            case CF_NEG:
                CF_TILE_MAP(_mm512_castsi512_ps(_mm512_xor_si512(_mm512_castps_si512(a[k]), _mm512_set1_epi32(INT32_MIN))));
                break;
            case CF_ABS:
                CF_TILE_MAP(_mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(a[k]), _mm512_set1_epi32(INT32_MAX))));
                break;
            case CF_SQRT: CF_TILE_MAP(_mm512_sqrt_ps(a[k])); break;
            case CF_RSQRT: CF_TILE_MAP(_mm512_div_ps(_mm512_set1_ps(1.0f), _mm512_sqrt_ps(a[k]))); break;
            case CF_RELU: CF_TILE_MAP(rt_avx512_relu_ps(a[k])); break;
            default: CF_TILE_MAP(rt_cpu_fused_activation(code, a[k])); break;
        }
#undef CF_TILE_MAP
    }
}
static inline int rt_cpu_fused_tile_count(int64_t remaining) {
    int64_t full = remaining / 16;
    return (int)(full < RT_CPU_FUSED_TILES ? full : RT_CPU_FUSED_TILES);
}

/* Direct widened norm inputs avoid decoding the same load/cast/square program
 * twice. Keep the eager reduction's f64 summation order and the f32 cast. */
static inline double rt_cpu_fused_wide_sum(const float *in, int64_t n, bool square) {
    double sum = 0.0;
    int64_t j = 0;
    for (; j + 8 <= n; j += 8) {
        double lanes[8];
        __m512d x = _mm512_cvtps_pd(_mm256_loadu_ps(in + j));
        if (square) x = _mm512_mul_pd(x, x);
        _mm512_storeu_pd(lanes, x);
        for (int k = 0; k < 8; ++k) sum += lanes[k];
    }
    for (; j < n; ++j) {
        double x = (double)in[j];
        sum += square ? x * x : x;
    }
    return sum;
}
#endif

/* Scalar tail and portable fallback. Register writes round each graph node to
 * f32, just like the eager temporary buffers. */
static inline RtCpuFusedValue rt_cpu_fused_lane(const RtCpuFused *p, uint8_t result, int64_t col,
                                                 const float *const *src, RtCpuFusedValue *r) {
    uint32_t pending = p->insns[result].tiles;
    while (pending) {
        unsigned i = (unsigned)__builtin_ctz(pending);
        pending &= pending - 1;
        const RtCpuFusedInsn *ins = &p->insns[i];
        r[i] = ins->code == CF_INPUT ? (RtCpuFusedValue){.f32 = src[i][col]} : rt_cpu_fused_scalar_insn(ins, r);
    }
    return r[result];
}

/* Work is split into units of one row and `chunk` output columns (chunk == cols unless the
 * program has no row sums, see rt_plan_cpu_fused); `row_chunks` units cover one row. */
typedef struct {
    const RtCpuFused *prog;
    const float *inputs[RT_CPU_FUSED_REGS];
    float *out;
    int64_t chunk, row_chunks;
} RtCpuFusedTask;

/* Evaluates the row-level instructions of `row`, then its output columns [c0, c1). Every
 * column is a lane-wise function of its own inputs and the row values, so any 64-aligned split
 * of a row writes exactly the bits a whole-row pass would. */
static void rt_cpu_fused_row(const RtCpuFusedTask *task, int64_t row, int64_t c0, int64_t c1) {
    const RtCpuFused *p = task->prog;
    const uint8_t result = (uint8_t)(p->count - 1);
    const float *src[RT_CPU_FUSED_REGS];
    RtCpuFusedValue r[RT_CPU_FUSED_REGS];
#if defined(__AVX512F__)
    RtCpuFusedVec v[RT_CPU_FUSED_REGS];
#endif
    for (int i = 0; i < p->count; ++i) {
        if (p->insns[i].code == CF_INPUT) {
            unsigned mode = p->insns[i].layout;
            src[i] = task->inputs[i] + (mode == CF_MATRIX ? row * p->cols : mode == CF_ROW ? row : 0);
        }
    }
    for (int j = 0; j < p->n_row_insns; ++j) {
        unsigned i = p->row_insns[j];
        const RtCpuFusedInsn *ins = &p->insns[i];
#if defined(__AVX512F__)
        if (ins->wide_sum_input) {
            r[i].f64 = rt_cpu_fused_wide_sum(src[ins->wide_sum_input - 1], p->cols, ins->wide_sum_square);
        } else
#endif
        if (ins->code == CF_SUM && ins->wide) {
            /* Eager f64 sums contiguous axes in index order. Keep that order
             * even though the producer can compute a whole vector at once. */
            int64_t col = 0;
            double sum = 0.0;
#if defined(__AVX512F__)
            for (int count; (count = rt_cpu_fused_tile_count(p->cols - col)) > 0; col += 16 * count) {
                rt_cpu_fused_tiles(p, ins->a, col, count, src, v);
                for (int k = 0; k < count; ++k) {
                    double lanes[16];
                    _mm512_storeu_pd(lanes, v[ins->a].f64[k].lo);
                    _mm512_storeu_pd(lanes + 8, v[ins->a].f64[k].hi);
                    for (int j2 = 0; j2 < 16; ++j2) sum += lanes[j2];
                }
            }
#endif
            for (; col < p->cols; ++col) sum += rt_cpu_fused_lane(p, ins->a, col, src, r).f64;
            r[i].f64 = sum;
        } else if (ins->code == CF_SUM) {
            int64_t col = 0;
            float sum = 0.0f;
#if defined(__AVX512F__)
            if (p->cols >= 16) {
                __m512 acc = _mm512_setzero_ps();
                for (int count; (count = rt_cpu_fused_tile_count(p->cols - col)) > 0; col += 16 * count) {
                    rt_cpu_fused_tiles(p, ins->a, col, count, src, v);
                    for (int k = 0; k < count; ++k) acc = _mm512_add_ps(acc, v[ins->a].f32[k]);
                }
                sum = _mm512_reduce_add_ps(acc);
            }
#endif
            for (; col < p->cols; ++col) sum += rt_cpu_fused_lane(p, ins->a, col, src, r).f32;
            r[i].f32 = sum;
        } else if (ins->code == CF_INPUT) {
            r[i].f32 = *src[i];
        } else if (ins->code == CF_LITERAL || ins->code == CF_LITERAL64) {
            r[i] = ins->literal;
        } else {
            r[i] = rt_cpu_fused_scalar_insn(ins, r);
        }
#if defined(__AVX512F__)
        if (ins->splat) {
            for (int k = 0; k < RT_CPU_FUSED_TILES; ++k) {
                if (ins->wide) v[i].f64[k].lo = v[i].f64[k].hi = _mm512_set1_pd(r[i].f64);
                else v[i].f32[k] = _mm512_set1_ps(r[i].f32);
            }
        }
#endif
    }
    float *out = task->out + row * p->cols;
    int64_t col = c0;
#if defined(__AVX512F__)
    for (int count; (count = rt_cpu_fused_tile_count(c1 - col)) > 0; col += 16 * count) {
        rt_cpu_fused_tiles(p, result, col, count, src, v);
        for (int k = 0; k < count; ++k) _mm512_storeu_ps(out + col + 16 * k, v[result].f32[k]);
    }
#endif
    for (; col < c1; ++col) out[col] = rt_cpu_fused_lane(p, result, col, src, r).f32;
}

/* Runs one contiguous span of (row, column chunk) units per worker. */
static void rt_cpu_fused_worker(void *ctx, int tid, int nt) {
    const RtCpuFusedTask *task = ctx;
    const RtCpuFused *p = task->prog;
    const int64_t units = p->rows * task->row_chunks;
    const int64_t u0 = units * tid / nt, u1 = units * (tid + 1) / nt;
    for (int64_t u = u0; u < u1; ++u) {
        int64_t row = u / task->row_chunks, c0 = (u % task->row_chunks) * task->chunk;
        int64_t c1 = p->cols - c0 > task->chunk ? c0 + task->chunk : p->cols;
        rt_cpu_fused_row(task, row, c0, c1);
    }
}

/* Below this many elements a program with fewer rows than pool threads stays on thread 0. */
#define RT_CPU_FUSED_SPLIT_MIN 32768

static bool rt_plan_cpu_fused(RtState *st, const RtCpuFused *p, RtSlot *const *in_slots,
                              uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    W6eSlotInfo in_meta[RT_CPU_FUSED_REGS];
    memset(in_meta, 0, sizeof(in_meta));
    for (int i = 0; i < p->count && i < RT_CPU_FUSED_REGS; ++i) {
        if (p->insns[i].code != CF_INPUT) continue;
        const RtSlot *s = p->insns[i].input < RT_PLAN_MAX_IO ? in_slots[p->insns[i].input] : NULL;
        if (s) {
            in_meta[i] = (W6eSlotInfo){
                .ptr = (uint64_t)(uintptr_t)s->host_ptr,
                .len = s->numel,
                .dtype = (uint32_t)s->dtype,
                .flags = 2u | (s->is_cuda ? 1u : 0u),
            };
        }
    }
    uint8_t io[304];
    int64_t hdr[6] = { RT_POOL_MAX_THREADS, 0, 0, 0, 0, 0 };
    memcpy(io, hdr, 48);
    if (w6v_cpu_fused_plan(p, (W6I)sizeof(*p), in_meta, (W6I)sizeof(in_meta), io, (W6I)sizeof(io)) != 1)
        return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "CPU_FUSED input layout or dtype mismatch");
    memcpy(hdr, io, 48);
    int slot = rt_alloc_slot_ex(st, DT_F32, hdr[5], false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtCpuFusedTask task = { .prog = p, .out = st->slots[slot].host_ptr, .chunk = hdr[2], .row_chunks = hdr[3] };
    memcpy(task.inputs, io + 48, sizeof(task.inputs));
    /* Few rows (a rank-1 program is one row): also split columns into 64-aligned chunks
     * (four 16-lane tiles) so every pool thread gets work. Row sums need whole rows. */
    rt_pool_run(&st->pool, (int)hdr[4], rt_cpu_fused_worker, &task);
    return true;
}
/* A token consists of one head row per KV head, strided by block_size in each pool. */
static void rt_plan_kv_copy(const RtPlanKvUndo *u, bool restore) {
    for (size_t h = 0; h < u->heads; ++h) {
        uint8_t *k = u->k + h * u->head_stride, *v = u->v + h * u->head_stride, *sv = u->saved + 2 * h * u->head_bytes;
        memcpy(restore ? k : sv, restore ? sv : k, u->head_bytes);
        memcpy(restore ? v : sv + u->head_bytes, restore ? sv + u->head_bytes : v, u->head_bytes);
    }
}
/* CR5-W1: lends a rerouted column reduction this op's plan-owned partial-sum scratch, grown
 * only outside capture (the pre-capture warm-up runs every op first), so the captured graph
 * replays into a buffer no other op or allocation can receive. True with st->colred_ws left 0
 * when the launch is not rerouted or needs no partials; false (the op fails, so a capture is
 * abandoned and the eager rerun reports it) when the scratch cannot be reserved, since a
 * successful launch must never fall back to another summation order. */
static bool rt_plan_colred_lend(RtState *st, const RtPlanOp *op, const RtPlanKernelLaunch *kl,
                                const AlienArg *kargs, RtSlot *const *kslots,
                                char *errcode, char *errbuf, size_t errsz) {
    const RtKernel *k = &st->kernels[kl->kid];
    int64_t dims[3];
    CUdeviceptr in = 0, out = 0;
    if (!rt_colred_try_route(k, kl->gx, kl->gy, kl->gz, kl->nargs, kargs, kslots, dims, &in, &out)) return true;
    size_t need = rt_colred_scratch_bytes(dims[0], dims[1], dims[2], k->colred);
    bool fresh = false;
    if (need == 0) return true;
    if (!rt_cuda_scratch_ensure(st, op->dscratch, need, &fresh, errcode, errbuf, errsz)) return false;
    st->colred_ws = op->dscratch->ptr;
    st->colred_ws_bytes = op->dscratch->bytes;
    return true;
}

static bool rt_plan_exec_op(RtState *st, const RtPlanOp *op,
                            const uint64_t *reg_h, RtSlot *const *in_slots,
                            uint64_t *out_h, bool *mutated_ext, RtPlanKvTxn *kv_txn,
                            char *errcode, char *errbuf, size_t errsz) {
#define E_OUT out_h, errcode, errbuf, errsz
#define E_ERR(c, m) rt_op_err(errcode, errbuf, errsz, (c), (m))
#define E_STALE E_ERR("ERR_STALE_HANDLE", "stale handle")
#define P_SL(ri) rt_plan_resolve_slot(st, &op->refs[(ri)], reg_h, in_slots)
#define NOTE_MUT() do { if (mutated_ext && rt_plan_op_mutates_ext(op) && !(st->is_cuda && (st->cu.is_capturing || st->plan_warmup_dry))) *mutated_ext = true; } while (0)
    RtSlot *s[8] = {0};
    int64_t spec = w6e_op_ref_spec((int64_t)op->kind);
    if (spec != 0) {
        uint32_t req = (uint32_t)(spec & 0xFF), opt = (uint32_t)((spec >> 8) & 0xFF), ro = (uint32_t)((spec >> 16) & 0xFF);
        for (int r = 0; r < 8; ++r) {
            uint32_t bit = 1u << r;
            if ((req & bit) || ((opt & bit) && op->refs[r].kind != REF_NONE)) {
                s[r] = P_SL(r);
                if (op->kind == POP_PAGED_ATTN_APPEND) {
                    if (!s[r] || s[r]->is_cuda) return E_ERR("BAD_HANDLE", "invalid CPU decode ref");
                } else if (!s[r]) return E_STALE;
                if ((ro & bit) && rt_slot_is_readonly(s[r]))
                    return E_ERR("ERR_INVALID_ARG", "target tensor is read-only");
            }
        }
    }
    const int64_t *d = op->dims;
    switch (op->kind) {
        case POP_CPU_FUSED: return rt_plan_cpu_fused(st, op->cpu_fused, in_slots, E_OUT);
        case POP_CPU_VERB: {
            const RtCpuVerbOp *cv = op->cpu_verb;
            char *rtoks[24]; RtSlot *dslots[24];
            for (int ti = 0; ti < cv->ntoks; ++ti) { rtoks[ti] = (char *)cv->toks[ti]; dslots[ti] = NULL; }
            for (int ri = 0; ri < cv->nrefs; ++ri) {
                RtSlot *rs = P_SL(ri);
                if (!rs) return E_STALE;
                dslots[cv->ref_pos[ri]] = rs;
            }
            return rt_cpu_fused_exec_slots(st, rtoks, cv->ntoks, true, NULL, 0, dslots, E_OUT) == 1;
        }
        case POP_ALLOC: return rt_plan_exec_alloc(st, op, E_OUT);
        case POP_TOPK_F32:
            if (!s[1]->in_use) return E_STALE;
            return (st->is_cuda ? rt_cuda_topk_f32 : rt_op_topk_f32)(st, s[0], d[0], d[1], d[2], s[1], E_OUT);
        case POP_FILL: return st->is_cuda ? rt_cuda_fill(st, op->dtype, d[0], &op->scalar, E_OUT) : rt_op_fill(st, op->dtype, d[0], &op->scalar, E_OUT);
        case POP_ARANGE: return rt_op_arange(st, op->dtype, d[0], E_OUT);
        /* CR3-W2: f32 exp / silu / rsqrt run on the stream-ordered CUDA vec kernels (plan + graph safe). */
        case POP_EW_UNARY: return st->is_cuda ? rt_cuda_vec_unary(st, op->sub_op, s[0], E_OUT) : rt_op_ew_unary(st, op->sub_op, s[0], E_OUT);
        /* CR2-W3: equal-numel f32 add / sub / mul / div (and CR3-W2 NaN-propagating max) run on CUDA vec kernels. */
        case POP_EW_BINARY: return st->is_cuda ? rt_cuda_vec_bin(st, op->sub_op, s[0], s[1], E_OUT) : rt_op_ew_binary(st, op->sub_op, s[0], s[1], E_OUT);
        case POP_EW_TERNARY: return rt_op_ew_ternary_where(st, s[0], s[1], s[2], E_OUT);
        case POP_CAST: return rt_op_cast(st, op->dtype, s[0], E_OUT);
        case POP_COPY_STRIDED: {
            /* CR2-W3 begin: f32 and half (bf16/f16) strided copies on CUDA. */
            if (st->is_cuda) {
                if (s[0]->is_cuda && (s[0]->dtype == DT_BF16 || s[0]->dtype == DT_F16))
                    return rt_cuda_half_copy_strided(st, s[0], (int)d[0], d[1], op->shape, op->in_st,
                                                     d[2], d[3], op->out_st, E_OUT);
                int64_t cov = 0, sr = w6e_cuda_strided_direct(op, (int64_t)sizeof(*op), s[0], (int64_t)sizeof(RtSlot), &cov, 8);
                if (sr != 1) return E_ERR("ERR_INVALID_ARG", sr == -2 ? "CUDA COPY_STRIDED needs a device f32 source and unit inner strides" : "bad CUDA COPY_STRIDED shape");
                int oslot = rt_alloc_slot_ex(st, DT_F32, d[2], false, out_h, errbuf, errsz);
                if (oslot < 0) { strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM"); return false; }
                if (!cov && st->slots[oslot].nbytes > 0 &&
                    st->cu.cuMemsetD32Async(st->slots[oslot].dev_ptr, 0u, (size_t)d[2], st->cu.stream) != CUDA_SUCCESS) {
                    rt_free_slot_idx(st, oslot); *out_h = 0; return E_ERR("ERR_CUDA", "CUDA COPY_STRIDED zero fill failed");
                }
                if (!rt_cuda_vec_copy_row_strided_into(st, s[0], &st->slots[oslot], (int)d[0], d[1], op->shape, op->in_st, d[3], op->out_st, errcode, errbuf, errsz)) {
                    rt_free_slot_idx(st, oslot); *out_h = 0; return false;
                }
                return true;
            }
            return rt_op_copy_strided(st, s[0], (int)d[0], d[1], op->shape, op->in_st, d[2], d[3], op->out_st, E_OUT);
        }
        case POP_CONCAT2: return rt_op_concat2(st, s[0], s[1], d[0], d[1], d[2], E_OUT);
        case POP_GEMM:
        case POP_BMM: {
            bool is_bmm = op->kind == POP_BMM;
            if (st->is_cuda) {
                int64_t onum = 0;
                if (!st->cublas.loaded || w6e_gemm_bmm_dims(op, (int64_t)sizeof(*op), is_bmm ? 1 : 0, &onum, 8) != 1)
                    return E_ERR("ERR_CUDA", is_bmm ? "CUDA plan BMM error" : "CUDA plan GEMM error");
                int oslot = rt_alloc_slot(st, s[0]->dtype, onum, out_h, errbuf, errsz);
                if (oslot < 0) { strcpy(errcode, "ERR_OOM"); return false; }
                bool ok = is_bmm ? rt_cublas_bmm(st, s[0], s[1], &st->slots[oslot], d[0], d[1], d[2], d[3], d[4] != 0, d[5] != 0, errbuf, errsz)
                                 : rt_cublas_gemm(st, s[0], s[1], &st->slots[oslot], d[0], d[1], d[2], d[3] != 0, d[4] != 0, errbuf, errsz);
                if (!ok) { rt_free_slot_idx(st, oslot); *out_h = 0; strcpy(errcode, "ERR_CUDA"); return false; }
                return true;
            }
            /* Same engine and bits as the GEMM verb (rt_gemm.h), so a compiled plan runs the 2-D tiled
             * f32 kernel too; everything it does not cover falls back to rt_op_gemm. */
            return is_bmm ? rt_gemm2_bmm_op(st, s[0], s[1], d[0], d[1], d[2], d[3], d[4] != 0, d[5] != 0, E_OUT)
                          : rt_gemm2_op(st, s[0], s[1], d[0], d[1], d[2], d[3] != 0, d[4] != 0, E_OUT);
        }
        case POP_BMM_EX:
            return st->is_cuda ? rt_cuda_op_bmm_ex(st, s[0], s[1], d[0], d[1], d[2], d[3], d[4] != 0, d[5] != 0, op->dtype, op->scalar.val.f32, op->dscratch, E_OUT)
                               : rt_op_bmm_ex(st, s[0], s[1], d[0], d[1], d[2], d[3], d[4] != 0, d[5] != 0, op->dtype, op->scalar.val.f32, E_OUT);
        case POP_REDUCE_AXIS: return rt_op_reduce_axis(st, op->sub_op, s[0], d[0], d[1], d[2], E_OUT);
        case POP_GATHER: return rt_op_gather(st, s[0], s[1], d[0], d[1], E_OUT);
        case POP_QGATHER: return rt_qd_op_gather(st, op->sub_op, s[0], s[1], s[2], d[0], d[1], E_OUT);
        case POP_SCATTER_ADD: return rt_op_scatter_add(st, d[0], d[1], s[0], s[1], E_OUT);
        case POP_EMBEDDING_BAG: return (st->is_cuda ? rt_cuda_op_embedding_bag : rt_op_embedding_bag)(st, s[0], s[1], s[2], s[3], d[0], d[1], d[2], (int)d[3], E_OUT);
        case POP_EMBEDDING_BAG_BWD: return (st->is_cuda ? rt_cuda_op_embedding_bag_bwd : rt_op_embedding_bag_bwd)(st, s[0], s[1], s[2], s[3], d[0], d[1], d[2], (int)d[3], E_OUT);
        case POP_ROWWISE_ADAGRAD_STATE: return (st->is_cuda ? rt_cuda_op_rowwise_adagrad_state : rt_op_rowwise_adagrad_state)(st, s[0], s[1], s[2], d[0], d[1], op->fparams[0], E_OUT);
        case POP_ROWWISE_ADAGRAD_PARAM: return (st->is_cuda ? rt_cuda_op_rowwise_adagrad_param : rt_op_rowwise_adagrad_param)(st, s[0], s[1], s[2], d[0], d[1], op->fparams[0], op->fparams[1], op->fparams[2], E_OUT);
        case POP_JAGGED_TO_PADDED:
            if (s[0]->dtype != op->dtype) return E_ERR("ERR_INVALID_ARG", "jagged pad dtype mismatch");
            return (st->is_cuda ? rt_cuda_op_jagged_to_padded : rt_op_jagged_to_padded)(st, s[0], s[1], d[0], d[1], d[2], &op->scalar, E_OUT);
        case POP_PADDED_TO_JAGGED: return (st->is_cuda ? rt_cuda_op_padded_to_jagged : rt_op_padded_to_jagged)(st, s[0], s[1], d[0], d[1], d[2], d[3], E_OUT);
        case POP_ARGSORT: return (st->is_cuda ? rt_cuda_op_argsort : rt_op_argsort)(st, s[0], d[0], d[1], d[2], d[3] != 0, E_OUT);
        case POP_BUCKETIZE: return (st->is_cuda ? rt_cuda_op_bucketize : rt_op_bucketize)(st, s[0], s[1], d[0] != 0, E_OUT);
        case POP_UNIQUE_CONSECUTIVE: return (st->is_cuda ? rt_cuda_op_unique_consecutive : rt_op_unique_consecutive)(st, s[0], E_OUT);
        case POP_HSTU_ATTN_FWD: return (st->is_cuda ? rt_cuda_op_hstu_fwd : rt_op_hstu_attn_fwd)(st, s[0], s[1], s[2], s[3], s[4], d[0], d[1], d[2], d[3], d[4], d[5], op->fparams[0], d[6], d[7], E_OUT);
        case POP_HSTU_ATTN_BWD: return (st->is_cuda ? rt_cuda_op_hstu_bwd : rt_op_hstu_attn_bwd)(st, s[0], s[1], s[2], s[3], s[4], s[5], d[0], d[1], d[2], d[3], d[4], d[5], op->fparams[0], d[6], d[7], E_OUT);
        case POP_TBE_FWD: return (st->is_cuda ? rt_cuda_op_tbe_fwd : rt_op_tbe_fwd)(st, s[0], s[1], s[2], s[3], s[4], d[0], d[1], d[2], (int)d[3], E_OUT);
        case POP_TBE_BWD_ADAGRAD: {
            if (st->is_cuda) {
                /* Inside a caller's CGRAPH_BEGIN capture the caller's graph must not embed the
                 * plan-owned scratch (PLAN_FREE would free it under the graph): a temporary pooled
                 * slot is used instead, which CGRAPH_END pins for the graph's lifetime. */
                RtCudaScratch *tps = (st->cu.is_capturing && !st->plan_own_capture) ? NULL : op->dscratch;
                bool tbe_mut = false;
                bool ok = rt_cuda_op_tbe_bwd_adagrad(st, s[0], s[1], s[2], s[3], s[4], s[5], s[6], d[0], d[1], d[2],
                                                     op->fparams[0], op->fparams[1], op->fparams[2], (int)d[3], (int)d[5],
                                                     tps, out_h, &tbe_mut, errcode, errbuf, errsz);
                /* Only an executed (not recorded, not warm-up) update kernel launch mutates caller state. */
                if (tbe_mut && (op->refs[0].kind != REF_REG || op->refs[1].kind != REF_REG) && mutated_ext &&
                    !st->cu.is_capturing && !st->plan_warmup_dry) *mutated_ext = true;
                return ok;
            }
            int64_t active_rows = 0;
            uint64_t sr_step = (uint64_t)d[7] + (op->run_count_ptr ? *op->run_count_ptr : 0);
            if (op->refs[7].kind != REF_NONE) {
                RtSlot *sstep = P_SL(7);
                if (!sstep) return E_ERR("ERR_STALE_HANDLE", "stale step handle");
                int64_t raw_step = (!sstep->is_cuda && sstep->dtype == DT_I64 && sstep->numel >= 1) ? *(const int64_t *)sstep->host_ptr : -1;
                if (w6v_tbe_sr_step_ok(sstep, (W6I)sizeof(*sstep), raw_step) != 1)
                    return E_ERR("ERR_INVALID_ARG", "plan TBE_BWD_ADAGRAD_SR step must be non-negative host i64 scalar");
                sr_step = (uint64_t)raw_step;
            }
            if (!rt_op_tbe_bwd_adagrad_ex(st, s[0], s[1], s[2], s[3], s[4], s[5], s[6], d[0], d[1], d[2],
                                          op->fparams[0], op->fparams[1], op->fparams[2], (int)d[3], true,
                                          (int)d[5], (uint64_t)d[6], sr_step, NULL, NULL, &active_rows, errcode, errbuf, errsz))
                return false;
            if ((op->refs[0].kind != REF_REG || op->refs[1].kind != REF_REG) && mutated_ext) *mutated_ext = true;
            int cslot = rt_alloc_slot_ex(st, DT_I64, 1, false, out_h, errbuf, errsz);
            if (cslot < 0) { strcpy(errcode, "ERR_OOM"); return false; }
            *(int64_t *)st->slots[cslot].host_ptr = active_rows;
            return true;
        }
        case POP_TBE_QUANT_FWD: return (st->is_cuda ? rt_cuda_op_tbe_quant_fwd : rt_op_tbe_quant_fwd)(st, s[0], s[1], s[2], s[3], s[4], s[5], d[0], d[1], d[2], (int)d[3], (int)d[4], E_OUT);
        case POP_INTERACT_DOT_FWD: return (st->is_cuda ? rt_cuda_op_interact_fwd : rt_op_interact_dot_fwd)(st, s[0], s[1], d[0], d[1], d[2], E_OUT);
        case POP_INTERACT_DOT_BWD: return (st->is_cuda ? rt_cuda_op_interact_bwd : rt_op_interact_dot_bwd)(st, s[0], s[1], s[2], d[0], d[1], d[2], E_OUT);
        case POP_PAGED_ATTN_APPEND: {
            RtSlot *kp = s[3], *vp = s[4], *bt = s[5], *sl = s[6], *sm = s[7];
            const int32_t *slot = (const int32_t *)sm->host_ptr, *table = (const int32_t *)bt->host_ptr;
            int64_t pio[14] = {0};
            for (int i = 0; i < 8; ++i) pio[i] = (int64_t)rt_plan_slot_idx(st, s[i]);
            pio[8] = (sl->dtype == DT_I32 && sl->numel == 1) ? *(const int32_t *)sl->host_ptr : 0;
            if (sm->dtype == DT_I32 && sm->numel == 2) {
                pio[9] = slot[0];
                pio[10] = slot[1];
            }
            int64_t prc = w6v_paged_append_direct(op, (W6I)sizeof(*op), st->slots, (W6I)sizeof(st->slots), pio, (W6I)sizeof(pio));
            if (prc != 1) return prc == -1 ? E_ERR("BAD_SHAPE", "invalid paged decode geometry") : E_ERR("BAD_ARGS", "decode write slot does not match context");
            if (table[pio[8]] != slot[0]) return E_ERR("BAD_ARGS", "decode write slot does not match context");
            for (int64_t ti = 0; ti <= pio[8]; ++ti) if (table[ti] < 0 || table[ti] >= pio[9]) return E_ERR("BAD_ARGS", "decode page outside the KV pool");
            uint64_t h[4], slot_h = rt_make_handle((int)pio[7], sm->gen);
            for (int i = 0; i < 4; ++i) h[i] = rt_make_handle((int)pio[i + 1], s[i + 1]->gen);
            if (!kv_txn || !kv_txn->entries) return E_ERR("ERR_INTERNAL", "missing paged KV undo buffer");
            /* Pool geometry and the physical page/offset have already been checked. */
            RtPlanKvUndo *u = &kv_txn->entries[kv_txn->used++];
            *u = (RtPlanKvUndo){(uint8_t *)kp->host_ptr + (size_t)pio[13], (uint8_t *)vp->host_ptr + (size_t)pio[13],
                                kv_txn->next, (size_t)d[1], (size_t)pio[11], (size_t)pio[12]};
            kv_txn->next += 2 * (size_t)d[1] * (size_t)pio[11];
            rt_plan_kv_copy(u, false);
            if (!rt_op_kv_pool_apply(st, h[2], h[3], 0, 0, h[0], h[1], slot_h, 1, errcode, errbuf, errsz)) return false;
            int32_t one = 1; RtSlot ql = {.dtype = DT_I32, .numel = 1, .host_ptr = &one};
            return rt_op_paged_attn(st, s[0], kp, vp, bt, &ql, sl, 1, d[0], d[1], d[2], 1, (float)op->fparams[0], E_OUT);
        }
        case POP_QGEMM: return rt_dispatch_qgemm(st, op->sub_op, s[0], s[1], s[2], d[0], d[1], d[2], E_OUT);
        case POP_QUANT_MATMUL: return rt_op_quant_matmul(st, (uint32_t)d[3], s[0], s[1], s[2], s[3], s[4], d[0], d[1], d[2], op->dtype, E_OUT);
        case POP_LT_GEMM: {
            RtLtEpilogue ep = (RtLtEpilogue)d[5];
            bool ok = st->is_cuda
                ? rt_cuda_op_lt_gemm(st, ep, (int)d[6], op->dtype, s[0], s[1], s[2], s[3], s[4], d[7] != 0,
                                     d[0], d[1], d[2], d[3] != 0, d[4] != 0, op->lt_route, op->dscratch, E_OUT)
                : rt_plan_lt_gemm_cpu(st, ep, s[0], s[1], s[2], s[3], s[4], d[7] ? op->dtype : s[0]->dtype,
                                      d[0], d[1], d[2], d[3] != 0, d[4] != 0, E_OUT);
            if (ok) NOTE_MUT();
            return ok;
        }
        case POP_GRAD_FINITE_INIT: case POP_GRAD_FINITE_CHECK: case POP_ADAMW_GUARDED:
        case POP_ADAGRAD_GUARDED: case POP_GUARD_STEP_ADVANCE: {
            bool ok;
            if (op->kind == POP_GRAD_FINITE_INIT) ok = rt_og_finite_init(st, s[0], E_OUT);
            else if (op->kind == POP_GRAD_FINITE_CHECK) ok = rt_og_finite_check(st, s[0], s[1], E_OUT);
            else if (op->kind == POP_ADAMW_GUARDED) { RtOgAdamArgs a = {s[0], s[1], s[2], s[3], s[4], s[5], s[6]}; ok = rt_og_adamw(st, &a, op->og_cfg, E_OUT); }
            else if (op->kind == POP_ADAGRAD_GUARDED) { RtOgAdagradArgs a = {s[0], s[1], s[2], s[3], s[4]}; ok = rt_og_adagrad(st, &a, op->og_cfg, E_OUT); }
            else ok = rt_og_step_advance(st, s[0], s[1], op->og_cfg->beta1, op->og_cfg->beta2, E_OUT);
            /* Only an executed (not recorded, not warm-up) update mutates caller state. */
            if (ok) NOTE_MUT();
            return ok;
        }
        case POP_ADAMW_MULTI:
        case POP_ADAMW_AMP_MULTI:
            return rt_plan_exec_adamw_multi(st, op, reg_h, in_slots, out_h, mutated_ext, errcode, errbuf, errsz);
        case POP_GRAD_NORM_MULTI: return rt_plan_exec_grad_norm_multi(st, op, reg_h, in_slots, out_h, mutated_ext, errcode, errbuf, errsz);
        case POP_VIEW: return rt_plan_exec_view(st, op, reg_h, in_slots, E_OUT);
        case POP_EMB_BAG_MULTI: case POP_EMB_BAG_BWD_MULTI:
            return rt_plan_exec_emb_multi(st, op, reg_h, in_slots, out_h, mutated_ext, errcode, errbuf, errsz);
        case POP_RWAD_MULTI: return rt_plan_exec_rwad_multi(st, op, reg_h, in_slots, out_h, mutated_ext, errcode, errbuf, errsz);
        case POP_MUON_GNS_MULTI:
            return rt_plan_exec_muon_multi(st, op, reg_h, in_slots, out_h, mutated_ext, errcode, errbuf, errsz);
        case POP_GEMM_EPI: return (st->is_cuda ? rt_cuda_op_gemm_epi : rt_op_gemm_epi)(st, op->sub_op, s[0], s[1], s[2], s[3], d[0], d[1], d[2], d[3] != 0, d[4] != 0, E_OUT);
        case POP_LAYERNORM_FWD: return rt_op_layernorm_fwd(st, s[0], s[1], s[2], d[0], d[1], op->scalar.val.f32, E_OUT);
        case POP_LAYERNORM_BWD: return rt_op_layernorm_bwd(st, s[0], s[1], s[2], d[0], d[1], op->scalar.val.f32, d[2] != 0, E_OUT);
        case POP_EW_CHAIN: return rt_op_ew_chain(st, s[0], op->ew_chain, E_OUT);
        case POP_KERNEL_LAUNCH: {
            const RtPlanKernelLaunch *kl = op->klaunch;
            if (!kl || kl->kid <= 0 || kl->kid >= RT_MAX_KERNELS || !st->kernels[kl->kid].in_use) return E_ERR("ERR_INVALID_ARG", "plan kernel no longer loaded");
            /* CR2-W3: resolved slot pointers, never `sl - st->slots`: in a plan's own capture a
             * REF_INPUT resolves to a synthetic capture slot outside st->slots. */
            AlienArg kargs[48];
            RtSlot *kslots[48] = {0};
            RtSlot ksc[48] = {{0}};
            for (int a = 0; a < kl->nargs; ++a) {
                if (kl->args[a].arg_kind == 3) continue;
                kslots[a] = rt_plan_resolve_slot(st, &kl->args[a].ref, reg_h, in_slots);
                if (kslots[a]) ksc[a] = *kslots[a];
            }
            int64_t prc = w6e_klaunch_pack_args(kl, (W6I)sizeof(*kl), ksc, (W6I)kl->nargs * (W6I)sizeof(RtSlot), kargs, (W6I)sizeof(kargs));
            if (prc <= 0) return prc == -1 ? E_ERR("ERR_STALE_HANDLE", "stale kernel arg handle") : E_ERR("ERR_INVALID_ARG", "kernel arg dtype mismatch");
            uint32_t eflag = 0;
            bool submitted = false;
            /* CR5-W1: inside a caller's CGRAPH capture the plan scratch must not be embedded (PLAN_FREE
             * would free it under that graph); the reduction borrows a block CGRAPH_END pins instead. */
            if (op->dscratch && !(st->cu.is_capturing && !st->plan_own_capture) &&
                !rt_plan_colred_lend(st, op, kl, kargs, kslots, errcode, errbuf, errsz)) return false;
            bool ok = rt_kernel_launch(st, kl->kid, kl->gx, kl->gy, kl->gz, kl->bx, kl->by, kl->bz,
                                       kl->smem_bytes, kl->checked, false, true, kl->nargs, kargs, kslots, &eflag, &submitted,
                                       errcode, errbuf, errsz);
            st->colred_ws = 0;
            st->colred_ws_bytes = 0;
            if (submitted && prc == 2 && mutated_ext) *mutated_ext = true;
            if (!ok) return false;
            int eslot = rt_alloc_slot_ex(st, DT_U32, 1, false, out_h, errbuf, errsz);
            if (eslot < 0) {
                strcpy(errcode, "ERR_OOM");
                return false;
            }
            if (st->is_cuda) {
                if ((d[7] == 0 || eflag != 0) && st->cu.cuMemsetD32Async(st->slots[eslot].dev_ptr, eflag, 1, st->cu.stream) != CUDA_SUCCESS) {
                    rt_free_slot_idx(st, eslot);
                    *out_h = 0;
                    strcpy(errcode, "ERR_CUDA");
                    return false;
                }
            } else {
                *(uint32_t *)st->slots[eslot].host_ptr = eflag;
            }
            return true;
        }
    }
    return E_ERR("ERR_INTERNAL", "unknown plan op kind");
#undef NOTE_MUT
#undef P_SL
#undef E_STALE
#undef E_ERR
#undef E_OUT
}
/* CR9-W3: result sink for fused bulk verbs (UL_RUN_DL in rt_bulk_io.h). While active, PLAN_RUN records
 * its output handles or its error here instead of replying, so one RPC can chain upload, run and download.
 * The dispatcher is single threaded; the sink is armed and disarmed around one handle_plan_run call. */
/* Reply with a PLAN_RUN error, or record it in the armed per-session sink (the fused caller replies itself). */
static void rt_plan_reply_err(RtState *st, int fd, uint64_t req_id, int at, const char *code, const char *msg) {
    RtPlanScratch *ps = st ? (RtPlanScratch *)st->plan_scratch : NULL;
    RtPlanSink *k = ps ? &ps->sink : NULL;
    if (!k || !k->active) { send_err(fd, req_id, at, code, msg); return; }
    k->failed = true; k->failed_at = at;
    snprintf(k->code, sizeof(k->code), "%s", code ? code : "ERR_INTERNAL");
    snprintf(k->msg, sizeof(k->msg), "%s", msg ? msg : "plan failure");
}
/* PLAN_RUN ASYNC: the replay is queued on st->cu.stream and the reply goes out without a join. Inputs,
 * plan references and fresh outputs were stamped with the current compute epoch by their lookups and
 * allocation; closing that epoch here keeps every later copy-stream fence (UPLOAD_MULTI_INTO_ARENA_OVERLAP,
 * DOWNLOAD_MULTI_ARENA_ASYNC) conservative until a join proves the run complete. A plan that updates
 * caller tensors in place may touch any slot, so it fences every overlapped upload like CGRAPH_RUN does. */
static void rt_plan_async_mark(RtState *st, RtCompiledPlan *pl) {
    uint64_t ep = st->comp_epoch ? st->comp_epoch : 1u;
    if (pl->cg_mutates_ext || pl->has_paged_append) st->comp_any_slot_epoch = ep;
    pl->cg_async_epoch = ep; pl->cg_async_stream = st->cu.stream; pl->cg_async_ev_recorded = false;
    if (st->is_cuda && st->cu.loaded && !st->cu.is_capturing) {
        if (!pl->cg_async_ev && st->cu.cuEventCreate && st->cu.cuEventCreate(&pl->cg_async_ev, 2u /* CU_EVENT_DISABLE_TIMING */) != CUDA_SUCCESS)
            pl->cg_async_ev = NULL;
        if (pl->cg_async_ev && st->cu.cuEventRecord && st->cu.cuEventRecord(pl->cg_async_ev, st->cu.stream) == CUDA_SUCCESS)
            pl->cg_async_ev_recorded = true;
    }
    pl->cg_async_pending = st->plan_async_maybe = true;
    st->comp_epoch = ep + 1u;
}
/* Emits the PLAN_RUN OK response with the output handle list (or fills the armed fused-verb sink). */
static void rt_plan_send_outputs(RtState *st, int fd, uint64_t req_id, const uint64_t *out_hs, int n_out) {
    RtPlanScratch *ps = rt_plan_ensure_scratch(st);
    if (!ps) { send_err(fd, req_id, 0, "ERR_OOM", "plan scratch allocation failed"); return; }
    if (ps->sink.active) { memcpy(ps->sink.hs, out_hs, (size_t)n_out * 8u); ps->sink.n_out = n_out; return; }
    uint64_t hs_ep[RT_PLAN_MAX_IO + 1];
    if (n_out > 0) memcpy(hs_ep, out_hs, (size_t)n_out * 8u);
    hs_ep[n_out] = (uint64_t)st->epoch_depth;
    (void)w6v_format_u64_into(st->slots, (W6I)sizeof(st->slots), hs_ep, (W6I)(n_out + 1) * 8, ps->out_buf, (W6I)sizeof(ps->out_buf));
    send_ok(fd, req_id, ps->out_buf);
}
/* Returns true when the input signature on this PLAN_RUN still matches the one
 * captured by the plan's live CUDA Graph. */
static bool rt_plan_cg_sig_match(RtState *st, const RtCompiledPlan *pl,
                                 RtSlot *const *in_slots, int ni) {
    return pl && pl->cg_tf32 == st->tf32 && rt_w6_sig_match(st, pl, in_slots, ni, 2);
}


/* Move bookkeeping for bound inputs, run on every graph-eligible PLAN_RUN whether or not the
 * signature still matches: a bound input whose live slot left its captured address is never
 * bound again, the live graph is destroyed (the capture path re-records this run; its warm-up
 * runs every op eagerly, so the result is exact), and a second move disables binding for the
 * plan. Returns true when a bound input moved. */
static bool rt_plan_cg_bind_moves(RtState *st, RtCompiledPlan *pl, RtSlot *const *in_slots, int ni) {
    uint64_t ptrs[RT_PLAN_MAX_IO];
    rt_w6_in_ptrs(in_slots, ni, ptrs);
    /* Two moves in one plan: its callers re-allocate inputs, so stop binding (bounds recaptures). */
    if (w6e_pl_cg_bind_moves(ptrs, (int64_t)ni * 8, pl, (int64_t)sizeof(*pl), ni) != 1) return false;
    rt_plan_cg_destroy(st, pl);
    return true;
}

/* True when input i of this run may be bound by the capture in progress: binding is wanted and
 * the input still sits at the address that held for the whole streak (a pending bind whose input
 * moved, or a signature change that brought a new buffer, captures it staged). */
static bool rt_plan_cg_may_bind(const RtCompiledPlan *pl, int i, const RtSlot *in_s) {
    return pl->cg_bind_enable && pl->cg_bind_want[i] && !pl->cg_bind_never[i] && in_s->dev_ptr != 0 &&
           in_s->dev_ptr == pl->cg_last_ptr[i] && pl->cg_ptr_streak[i] >= RT_PLAN_BIND_STREAK;
}

/* Replay gate (signature hit, live graph): true unless a bind recapture is pending and would bind
 * something, in which case the live graph is destroyed and the run falls through to the
 * (bind-policy) capture path. A pending bind none of whose candidates still sits at its streak
 * address would recapture binding nothing, so it is cancelled and the staged graph replays (the
 * plan may arm again after a fresh streak). */
static bool rt_plan_cg_bind_gate(RtState *st, RtCompiledPlan *pl, RtSlot *const *in_slots, int ni, bool *bind_capture) {
    if (!pl->cg_bind_pending) return true;
    uint64_t ptrs[RT_PLAN_MAX_IO]; rt_w6_in_ptrs(in_slots, ni, ptrs);
    if (w6e_pl_cg_bind_gate(ptrs, (int64_t)ni * 8, pl, (int64_t)sizeof(*pl), ni) == 1) return true;
    *bind_capture = true;
    rt_plan_cg_destroy(st, pl);
    return false;
}

/* Records each input's caller address after a run that used (or just built) the graph. Once, when
 * some input kept its address for RT_PLAN_BIND_STREAK runs, arms one recapture that binds every
 * input stable that long; plans that already bound or unbound are never re-armed. */
static void rt_plan_cg_track_ptrs(RtCompiledPlan *pl, RtSlot *const *in_slots, int ni) {
    uint64_t ptrs[RT_PLAN_MAX_IO]; rt_w6_in_ptrs(in_slots, ni, ptrs);
    (void)w6e_pl_cg_track_ptrs(ptrs, (int64_t)ni * 8, pl, (int64_t)sizeof(*pl), ni);
}

/* Static half of the patch proof: in_ok[i] / reg_ok[r] stay true only when every op producing or
 * reading input i / register r is a raw-pointer op. False when the plan holds side-table ops. */
static bool rt_plan_cgp_clean(const RtCompiledPlan *pl, bool *in_ok, bool *reg_ok) {
    size_t io_sz = 32u + (size_t)pl->n_inputs + (size_t)pl->n_ops;
    uint8_t *io = (uint8_t *)malloc(io_sz);
    if (!io) return false;
    int64_t hdr[4] = { pl->n_ops, pl->n_inputs, 0, 0 };
    memcpy(io, hdr, 32);
    bool ok = w6e_pl_cgp_clean(pl->ops, (int64_t)pl->n_ops * (int64_t)sizeof(RtPlanOp), io, (int64_t)io_sz) == 1;
    if (ok) {
        for (int i = 0; i < pl->n_inputs; ++i) in_ok[i] = io[32u + (size_t)i] != 0u;
        for (int r = 0; r < pl->n_ops; ++r) reg_ok[r] = io[32u + (size_t)pl->n_inputs + (size_t)r] != 0u;
    }
    free(io);
    return ok;
}
/* Static max-last segment tree over RtCgAllocLog closed intervals: O(A log A) build,
 * strict worst-case O(log A) per uniqueness query (even with enclosing [0, HUGE] entries). */
typedef struct {
    RtCgpSegTree tree;
    bool valid;
    bool has_overflow;
} RtCgAllocIdx;

static void rt_cg_alloc_idx_free(RtCgAllocIdx *idx) {
    if (!idx) return;
    rt_cgp_segtree_free(&idx->tree);
    memset(idx, 0, sizeof(*idx));
}

/* Conservatively indexes non-null zero-byte log entries as non-exact points [ptr, ptr]
 * (idx = 0) inside w6g_cg_alloc_idx_prep so any query spanning ptr fails closed. */
static void rt_cg_alloc_idx_build(const RtCgAllocLog *lg, RtCgAllocIdx *idx) {
    memset(idx, 0, sizeof(*idx));
    if (!lg || !lg->active || lg->overflow || lg->n <= 0 || lg->n > (1 << 29)) return;
    int n = lg->n;
    RtCgpInterval *iv = RT_SCRATCH_OOM_HIT(9) ? NULL : (RtCgpInterval *)malloc((size_t)n * sizeof(*iv));
    if (!iv) return;
    int64_t n_iv = w6g_cg_alloc_idx_prep(lg->ptrs, (int64_t)n * 8, lg->bytes, (int64_t)n * 8, iv, (int64_t)n * 24);
    if (n_iv < 0) {
        free(iv);
        idx->has_overflow = (n_iv == -1);
        return;
    }
    if (n_iv == 0) {
        free(iv);
        idx->valid = true;
        return;
    }
    uint32_t P = rt_cgp_next_pow2((int)n_iv);
    uint64_t *seg_max = (uint64_t *)malloc((size_t)P * 2u * sizeof(*seg_max));
    if (!seg_max) {
        free(iv);
        return;
    }
    int64_t rp = w6g_segtree_build_static(iv, (int64_t)n_iv * 24, seg_max, (int64_t)P * 16, n_iv);
    if (rp != (int64_t)P) {
        free(iv);
        free(seg_max);
        return;
    }
    idx->tree.iv = iv;
    idx->tree.seg_max = seg_max;
    idx->tree.n = (int)n_iv;
    idx->tree.P = P;
    idx->tree.owns_mem = true;
    idx->valid = true;
}

/* True when the capture handed out closed range [base, base + span - 1] exactly once as a
 * single non-empty allocation starting at base with bytes >= span: no other captured op ever
 * owned any byte in that range. Fails closed on empty/overflowing query or overflowing log.
 * Stops on the 1st non-exact overlap or 2nd exact hit: strict worst-case O(log A). */
static bool rt_plan_cgp_unique_indexed(const RtCgAllocIdx *idx, CUdeviceptr base, size_t span) {
    if (!idx || !idx->valid || idx->has_overflow || idx->tree.n <= 0 || !idx->tree.seg_max) return false;
    uint8_t q_io[800];
    uint64_t hdr[4] = { (uint64_t)base, (uint64_t)span, (uint64_t)idx->tree.n, (uint64_t)idx->tree.P };
    memcpy(q_io, hdr, 32);
    return w6g_cgp_unique_query(idx->tree.iv, (int64_t)idx->tree.n * 24,
                                idx->tree.seg_max, (int64_t)idx->tree.P * 16, q_io, (int64_t)sizeof(q_io)) == 1;
}

/* Drops every proposed buffer whose closed range holds one of the plan's literal 64-bit scalars
 * (a FILL value, a KERNEL_LAUNCH scalar argument), or whose base < 4 GiB, or whose range is empty
 * or overflows u64. Uses a dynamic alive-max segment tree: strict worst-case O((nb + n_scalars) log nb). */
static void rt_plan_cgp_scalar_clash(const RtCompiledPlan *pl, RtCgpBufDesc *desc, int nb) {
    if (!desc || nb <= 0) return;
    uint32_t P = rt_cgp_next_pow2(nb);
    size_t work_sz = 808u + (size_t)nb * 24u + (size_t)P * 18u;
    uint8_t work_stk[808u + 64u * 24u + 64u * 18u];
    uint8_t *work = work_sz <= sizeof(work_stk) ? work_stk : (uint8_t *)malloc(work_sz);
    if (!work) {
        for (int b = 0; b < nb; ++b) desc[b].cand = false;
        return;
    }
    int64_t hdr[4] = { (int64_t)nb, 0, 0, 0 };
    memcpy(work, hdr, 32);
    uint64_t sc_stk[64];
    sc_stk[0] = 0;
    int64_t rc = w6g_cgp_scalar_clash(sc_stk, 0, desc, (W6I)nb * 32, work, (W6I)work_sz);
    if (rc == 0) {
        for (int b = 0; b < nb; ++b) desc[b].cand = false;
        if (work != work_stk) free(work);
        return;
    }
    if (rc == 2 || !pl || pl->n_ops <= 0) {
        if (work != work_stk) free(work);
        return;
    }
    /* Stream ops in small chunks so dead-tree early exit terminates at op 0 without scanning 16,384 ops. */
    for (int base = 0; base < pl->n_ops; base += 16) {
        int cnt = pl->n_ops - base < 16 ? pl->n_ops - base : 16;
        int64_t ns = w6e_pl_cgp_fill_scalars(&pl->ops[base], (W6I)cnt * (W6I)sizeof(RtPlanOp),
                                             sc_stk, (W6I)sizeof(sc_stk), cnt);
        if (ns < 0) {
            for (int b = 0; b < nb; ++b) desc[b].cand = false;
            break;
        }
        if (ns > 0) {
            memcpy(work + 8, &ns, 8);
            rc = w6g_cgp_scalar_clash(sc_stk, ns * 8, desc, (W6I)nb * 32, work, (W6I)work_sz);
            if (rc == 0) {
                for (int b = 0; b < nb; ++b) desc[b].cand = false;
                break;
            }
            if (rc == 2) break;
        }
        ns = 0;
        bool stop = false;
        for (int i = base; i < base + cnt && !stop; ++i) {
            if (pl->ops[i].kind != POP_KERNEL_LAUNCH || !pl->ops[i].klaunch) continue;
            const RtPlanKernelLaunch *kl = pl->ops[i].klaunch;
            for (int a = 0; a < kl->nargs; ++a) {
                if (kl->args[a].arg_kind != 3) continue;
                uint64_t v = kl->args[a].scalar.val.u64;
                if (v < (UINT64_C(1) << 32)) continue;
                sc_stk[ns++] = v;
                if (ns == 64) {
                    memcpy(work + 8, &ns, 8);
                    rc = w6g_cgp_scalar_clash(sc_stk, ns * 8, desc, (W6I)nb * 32, work, (W6I)work_sz);
                    ns = 0;
                    if (rc == 0) {
                        for (int b = 0; b < nb; ++b) desc[b].cand = false;
                        stop = true;
                        break;
                    }
                    if (rc == 2) {
                        stop = true;
                        break;
                    }
                }
            }
        }
        if (stop) break;
        if (ns > 0) {
            memcpy(work + 8, &ns, 8);
            rc = w6g_cgp_scalar_clash(sc_stk, ns * 8, desc, (W6I)nb * 32, work, (W6I)work_sz);
            if (rc == 0) {
                for (int b = 0; b < nb; ++b) desc[b].cand = false;
                break;
            }
            if (rc == 2) break;
        }
    }
    if (work != work_stk) free(work);
}
/* After a successful capture (cg_exec set, outputs detached): builds the patch table from the
 * template graph (ownership taken) and closes the capture allocation log. Patchable inputs leave
 * the CR3-W1 bind policy (a patched replay already reads them in place). */
static void rt_plan_cg_patch_attach(RtState *st, RtCompiledPlan *pl, CUgraph graph) {
    rt_cgp_free(st, pl->cg_patch);
    pl->cg_patch = NULL;
    pl->cg_patch_n_in = pl->cg_patch_n_out = 0;
    RtPlanCaptureScratch *cs = pl->cg_patch_enable && graph ? rt_plan_ensure_capture_scratch(st) : NULL;
    if (!cs || !rt_plan_cgp_clean(pl, cs->patch_in_ok, cs->patch_reg_ok)) {
        if (graph && st->cu.cuGraphDestroy) (void)st->cu.cuGraphDestroy(graph);
        if (pl->cg_patch_enable) st->cg_patch_rejects++;
        rt_cg_alloc_log_set(st, false);
        return;
    }
    RtCgpBufDesc *desc = cs->patch_desc;
    int ni = pl->cg_n_in, no = pl->cg_n_out;
    uint8_t okf[2 * RT_PLAN_MAX_IO];
    for (int i = 0; i < ni; ++i) okf[i] = cs->patch_in_ok[i] ? 1u : 0u;
    RtCgAllocIdx alloc_idx;
    rt_cg_alloc_idx_build(&st->cg_alloc_log, &alloc_idx);
    for (int j = 0; j < no; ++j)
        okf[ni + j] = (cs->patch_reg_ok[pl->out_regs[j]] &&
                       rt_plan_cgp_unique_indexed(&alloc_idx, pl->cg_out_bufs[j].dev_ptr, pl->cg_out_bufs[j].alloc_bytes)) ? 1u : 0u;
    (void)w6e_pl_cgp_build_descs(pl, (int64_t)sizeof(*pl), okf, (int64_t)(ni + no), desc, (int64_t)(ni + no) * 32);
    rt_cg_alloc_idx_free(&alloc_idx);
    rt_cg_alloc_log_set(st, false);
    rt_plan_cgp_scalar_clash(pl, desc, ni + no);
    pl->cg_patch = rt_cgp_create(st, graph, desc, ni + no);
    if (!pl->cg_patch) { st->cg_patch_rejects++; return; }
    st->cg_patch_plans++;
    uint8_t okb[2 * RT_PLAN_MAX_IO];
    for (int i = 0; i < ni + no; ++i) okb[i] = pl->cg_patch->ok[i] ? 1u : 0u;
    (void)w6e_pl_cgp_commit_ok(pl, (int64_t)sizeof(*pl), okb, (int64_t)(ni + no));
}
/* Re-allocates a released staging buffer (input when out == false) for a launch that must stage. */
static bool rt_plan_cgp_canon(RtState *st, RtCompiledPlan *pl, bool out, int k) {
    RtPlanCgBuf *b = out ? &pl->cg_out_bufs[k] : &pl->cg_in_bufs[k];
    if (b->dev_ptr) return true;
    size_t nb = out ? pl->cg_out_nbytes[k] : pl->cg_in_nbytes[k], a = 0;
    CUdeviceptr d = 0;
    if (!rt_cuda_alloc_dev(st, nb ? nb : 1, &d, &a)) return false;
    b->dev_ptr = d; b->alloc_bytes = a;
    return true;
}

/* True when a caller input may be read in place by the graph: same size, cuMemAlloc alignment, and
 * (for externally owned memory) resident on this session's device. */
static bool rt_plan_cgp_in_eligible(const RtState *st, const RtCompiledPlan *pl, int i, const RtSlot *s) {
    CUdeviceptr v = s ? s->dev_ptr : 0;
    return v && s->is_cuda && (v % RT_CGP_ALIGN == 0) && s->nbytes == pl->cg_in_nbytes[i] &&
           (!s->is_external || rt_cgp_ptr_device(st, pl->cg_patch, v, s->nbytes));
}

/* Points every patchable buffer of the live exec at this launch's caller buffer (out_dst[j] == 0 or
 * a NULL out_dst keeps output j staged) or back at its staging buffer, then commits. Sets
 * cg_zc_in / cg_zc_out. False on an allocation or setter failure (the exec must then be destroyed). */
static bool rt_plan_cgp_bind(RtState *st, RtCompiledPlan *pl, RtSlot *const *in_slots, const CUdeviceptr *out_dst) {
    RtCgPatch *p = pl->cg_patch;
    memset(pl->cg_zc_in, 0, (size_t)pl->cg_n_in);
    memset(pl->cg_zc_out, 0, (size_t)pl->cg_n_out);
    if (!p) return true;
    for (int i = 0; i < pl->cg_n_in; ++i) {
        if (!p->ok[i]) continue;
        bool zc = rt_plan_cgp_in_eligible(st, pl, i, in_slots[i]);
        if (!zc && !rt_plan_cgp_canon(st, pl, false, i)) return false;
        rt_cgp_retarget(p, i, zc ? in_slots[i]->dev_ptr : pl->cg_in_bufs[i].dev_ptr);
        pl->cg_zc_in[i] = zc;
    }
    for (int j = 0; j < pl->cg_n_out; ++j) {
        int b = pl->cg_n_in + j;
        if (!p->ok[b]) continue;
        CUdeviceptr v = out_dst ? out_dst[j] : 0;
        bool zc = v != 0 && (v % RT_CGP_ALIGN == 0);
        if (!zc && !rt_plan_cgp_canon(st, pl, true, j)) return false;
        rt_cgp_retarget(p, b, zc ? v : pl->cg_out_bufs[j].dev_ptr);
        pl->cg_zc_out[j] = zc;
    }
    return rt_cgp_commit(st, p, pl->cg_exec);
}
/* Frees the staging buffers the first (synchronized) patched launch left idle (opt-out:
 * ALIEN_ML_PLAN_CG_PATCH_RELEASE=0); their bytes go back to cu_pool, under its cap. Also counts
 * that launch's in-place inputs (its outputs were counted by the copy step). Chunked into a
 * fixed 64-entry stack buffer with zero heap allocation (no partial counter updates on OOM). */
static void rt_plan_cgp_release(RtState *st, RtCompiledPlan *pl) {
    if (!pl->cg_patch) return;
    RtPlanCgBuf stk[65];
    stk[0] = (RtPlanCgBuf){0, 0};
    for (;;) {
        uint64_t h0 = pl->cg_patch_hits;
        uint64_t s0 = pl->cg_d2d_bytes_saved;
        int64_t rc = w6e_pl_cgp_release_collect(pl, (int64_t)sizeof(*pl), stk, (int64_t)sizeof(stk));
        st->cg_patch_hits += pl->cg_patch_hits - h0;
        st->cg_d2d_bytes_saved += pl->cg_d2d_bytes_saved - s0;
        if (rc < 0) break;
        size_t nf = stk[0].alloc_bytes;
        for (size_t k = 0; k < nf; ++k)
            rt_cuda_free_dev(st, stk[1u + k].dev_ptr, stk[1u + k].alloc_bytes);
        if (rc == 1) break;
    }
}
/* Where output j's values sit after a launch and its copies: the caller buffer when patched, the
 * owning entry's location for a duplicate output, the staging buffer otherwise (0: no source). */
static CUdeviceptr rt_plan_cg_out_from(const RtCompiledPlan *pl, int j, const CUdeviceptr *dst) {
    return (CUdeviceptr)w6v_cg_out_from(pl, (W6I)sizeof(*pl), dst ? (W6R)dst : (W6R)pl,
                                        dst ? (W6I)pl->cg_n_out * 8 : 0, ((W6I)j << 32) | (dst ? 1 : 0));
}

/* Fills ps->slot_dst[j] with the device address of reserved output slot j (the daemon's patch targets). */
static const CUdeviceptr *rt_plan_cg_slot_dsts(RtState *st, const RtCompiledPlan *pl, const uint64_t *out_hs) {
    RtPlanScratch *ps = rt_plan_ensure_scratch(st);
    if (!ps || w6v_cg_slot_dsts(out_hs, (W6I)pl->cg_n_out * 8, st->slots, (W6I)sizeof(st->slots), ps->slot_dst, (W6I)sizeof(ps->slot_dst)) != 1)
        return NULL;
    return ps->slot_dst;
}

/* Binds the live exec for this launch (CR11-W5: patched inputs are read in place, outputs with a
 * nonzero out_dst[j] are written in place) and stages every other input the graph does not read in
 * place into its plan-owned buffer. False on a bind or copy failure, before any launch. */
static bool rt_plan_cg_stage_io(RtState *st, RtCompiledPlan *pl, RtSlot *const *in_slots, const CUdeviceptr *out_dst) {
    RtPlanScratch *ps = rt_plan_ensure_scratch(st);
    if (!ps || !rt_plan_cgp_bind(st, pl, in_slots, out_dst)) return false;
    uint64_t ptrs[RT_PLAN_MAX_IO], h0 = pl->cg_patch_hits, s0 = pl->cg_d2d_bytes_saved, f0 = pl->cg_patch_fallbacks;
    rt_w6_in_ptrs(in_slots, pl->cg_n_in, ptrs);
    int64_t n = w6e_pl_cg_stage_plan(ptrs, (int64_t)pl->cg_n_in * 8, pl, (int64_t)sizeof(*pl), ps->stage_copies, (int64_t)sizeof(ps->stage_copies));
    st->cg_patch_hits += pl->cg_patch_hits - h0;
    st->cg_d2d_bytes_saved += pl->cg_d2d_bytes_saved - s0;
    st->cg_patch_fallbacks += pl->cg_patch_fallbacks - f0;
    return n >= 0 && rt_cuda_copy_many(st, ps->stage_copies, (int)n, pl->cg_bcopy_enable, &pl->cg_copy_batches);
}

/* Stages every replay input the graph does not read in place into its plan-owned buffer; outputs
 * stay in their staging buffers (the fused bulk path reads them there). */
static bool rt_plan_cg_stage_inputs(RtState *st, RtCompiledPlan *pl, RtSlot *const *in_slots) {
    return rt_plan_cg_stage_io(st, pl, in_slots, NULL);
}

/* Authoritative copy source of output j (duplicate entries resolve to the owning entry), or 0
 * when the recorded source is invalid. */
static CUdeviceptr rt_plan_cg_out_src(const RtCompiledPlan *pl, int j) {
    return rt_plan_cg_out_from(pl, j, NULL);
}

/* Copies the graph's outputs into dst (first launch and every replay, batched or per-buffer),
 * skipping the outputs the graph wrote in place (CR11-W5). False on a CUDA error or a missing
 * source buffer, which is refused before anything is queued. */
static bool rt_plan_cg_copy_outputs_to(RtState *st, RtCompiledPlan *pl, const CUdeviceptr *dst) {
    RtPlanScratch *ps = rt_plan_ensure_scratch(st);
    if (!ps) return false;
    uint64_t h0 = pl->cg_patch_hits, s0 = pl->cg_d2d_bytes_saved, f0 = pl->cg_patch_fallbacks;
    int64_t n = w6e_pl_cg_out_copy_plan(dst, (int64_t)pl->cg_n_out * 8, pl, (int64_t)sizeof(*pl), ps->out_copies, (int64_t)sizeof(ps->out_copies));
    st->cg_patch_hits += pl->cg_patch_hits - h0;
    st->cg_d2d_bytes_saved += pl->cg_d2d_bytes_saved - s0;
    st->cg_patch_fallbacks += pl->cg_patch_fallbacks - f0;
    return n >= 0 && rt_cuda_copy_many(st, ps->out_copies, (int)n, pl->cg_bcopy_enable, &pl->cg_copy_batches);
}
/* Capture-time input setup: bound inputs keep the caller address, the rest get a plan-owned
 * staging buffer filled from the caller's tensor. Returns false on allocation / copy failure. */
static bool rt_plan_cg_prepare_input(RtState *st, RtCompiledPlan *pl, int i, const RtSlot *in_s) {
    if (!in_s) return false;
    pl->cg_in_nbytes[i] = in_s->nbytes;
    pl->cg_in_numel[i] = in_s->numel;
    pl->cg_in_dtype[i] = in_s->dtype;
    pl->cg_n_in = i + 1;
    if (rt_plan_cg_may_bind(pl, i, in_s)) {
        pl->cg_in_bound[i] = true;
        pl->cg_in_ptrs[i] = in_s->dev_ptr;
        return true;
    }
    size_t a = 0;
    if (!rt_cuda_alloc_dev(st, in_s->alloc_bytes ? in_s->alloc_bytes : 1, &pl->cg_in_bufs[i].dev_ptr, &a)) return false;
    pl->cg_in_bufs[i].alloc_bytes = a; pl->cg_in_ptrs[i] = pl->cg_in_bufs[i].dev_ptr;
    return in_s->nbytes == 0 ||
           st->cu.cuMemcpyDtoDAsync_v2(pl->cg_in_bufs[i].dev_ptr, in_s->dev_ptr, in_s->nbytes, st->cu.stream) == CUDA_SUCCESS;
}

/* Validates resident handles, KV pool geometry/disjointness, and allocates pl->kv_undo before any PAGED_ATTN_APPEND executes. */
static bool rt_plan_kv_preflight(RtState *st, RtCompiledPlan *pl, RtSlot *const *in_slots,
                                 uint64_t *paged_slots, int *fail_at, char *ec, char *eb, size_t esz) {
    if (!pl->has_paged_append) return true;
    if (!rt_plan_ref_handles_live(st, pl)) { *fail_at = 0; return rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "invalid resident decode handle"); }
    size_t io_sz = 4160u + (size_t)pl->n_inputs * 4u;
    uint8_t *io = (uint8_t *)malloc(io_sz);
    if (!io) { *fail_at = 0; return rt_op_errf(ec, eb, esz, "OOM", "kv preflight alloc failed"); }
    int64_t hdr[8] = { pl->n_ops, pl->n_inputs, pl->kv_undo ? 1 : 0, (int64_t)sizeof(RtPlanKvUndo), 0, 0, 0, 0 };
    memcpy(io, hdr, 64);
    for (int i = 0; i < pl->n_inputs; ++i) {
        int32_t si = rt_plan_slot_idx(st, in_slots[i]);
        memcpy(io + 4160u + (size_t)i * 4u, &si, 4);
    }
    int64_t rc = w6e_pl_kv_preflight_direct(pl->ops, (int64_t)pl->n_ops * (int64_t)sizeof(RtPlanOp),
                                            st->slots, (int64_t)sizeof(st->slots), io, (int64_t)io_sz);
    memcpy(hdr, io, 64);
    if (paged_slots) memcpy(paged_slots, io + 64u, 4096u);
    free(io);
    if (rc != 1) {
        *fail_at = (int)hdr[4];
        return rc == -2 ? rt_op_errf(ec, eb, esz, "BAD_SHAPE", "paged decode pools cannot alias other layers")
               : rc == -3 ? rt_op_errf(ec, eb, esz, "OVERFLOW", "paged KV undo size overflow")
               : rc == -4 ? rt_op_errf(ec, eb, esz, "OOM", "could not allocate paged KV undo buffer")
                          : rt_op_errf(ec, eb, esz, "BAD_SHAPE", "invalid paged decode pools");
    }
    if (hdr[5] > 0) {
        if (!(pl->kv_undo = (RtPlanKvUndo *)malloc((size_t)hdr[6]))) {
            *fail_at = 0; return rt_op_errf(ec, eb, esz, "OOM", "could not allocate paged KV undo buffer");
        }
        pl->kv_undo_data = (uint8_t *)(pl->kv_undo + (size_t)hdr[5]);
    }
    return true;
}

static bool rt_plan_check_donate_outs(const uint64_t *hs, int n_out, const uint64_t *donate_bits) {
    int32_t sl[RT_PLAN_MAX_IO];
    for (int j = 0; j < n_out; ++j) sl[j] = (int32_t)rt_handle_slot(hs[j]);
    return w6v_donate_check_outputs(sl, (int64_t)n_out * 4, donate_bits, 4096, n_out) == 1;
}

static void rt_plan_clear_cap_state(RtState *st, bool *capture_active) {
    st->cu.is_capturing = st->cu.capture_stuck = st->plan_own_capture = *capture_active = false;
    st->cu.cap_origin_stream = NULL; st->cu.cap_origin_sid = 0;
}

static bool rt_plan_alloc_cg_outs(RtState *st, const RtCompiledPlan *pl, uint64_t *out_hs, char *eb, size_t esz) {
    for (int j = 0; j < pl->cg_n_out; ++j) {
        if (rt_alloc_slot(st, pl->cg_out_dtype[j], pl->cg_out_numel[j], &out_hs[j], eb, esz) < 0) {
            for (int k = 0; k < j; ++k) rt_free_slot_idx(st, rt_handle_slot(out_hs[k]));
            return false;
        }
    }
    return true;
}
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
RT_NOINLINE static void handle_plan_run(RtState *st, int fd, uint64_t req_id, char **toks, int ntoks) {
#define R_FAIL(i, c, m) rt_plan_reply_err(st, fd, req_id, (i), (c), (m))
#define FREE_H(h) rt_free_slot_idx(st, rt_handle_slot((h)))
    /* V1 <req_id> PLAN_RUN <plan_id> <ni> [in_h...] <nd> [don_h...] */
    if (ntoks < 6) {
        R_FAIL(0, "ERR_PARSE", "PLAN_RUN expects plan_id ni ... nd ...");
        return;
    }
    int plan_id = 0;
    uint64_t ni = 0;
    RtCompiledPlan *pl = NULL;
    if (!rt_parse_int(toks[3], &plan_id) || !(pl = rt_plan_lookup(st, plan_id))) {
        R_FAIL(0, "ERR_INVALID_ARG", "unknown plan_id");
        return;
    }
    if (!rt_parse_u64(toks[4], &ni) || ni > RT_PLAN_MAX_IO ||
        ni != (uint64_t)pl->n_inputs || ntoks < 6 + (int)ni) {
        R_FAIL(0, "ERR_INVALID_ARG", "PLAN_RUN input count mismatch");
        return;
    }
    RtPlanScratch *ps = rt_plan_ensure_scratch(st);
    if (!ps) {
        R_FAIL(0, "ERR_OOM", "plan scratch allocation failed");
        return;
    }
    RtSlot **in_slots = ps->run_in_slots;
    uint64_t *out_hs = ps->run_out_hs;
    if (ni > 0) {
        uint64_t in_hs[RT_PLAN_MAX_IO];
        int32_t in_idx[RT_PLAN_MAX_IO];
        for (uint64_t i = 0; i < ni; ++i) {
            if (!rt_parse_u64(toks[5 + i], &in_hs[i])) {
                R_FAIL(0, "ERR_STALE_HANDLE", "invalid PLAN_RUN input handle");
                return;
            }
        }
        if (w6e_resolve_in_handles(in_hs, (W6I)ni * 8, st->slots, (W6I)sizeof(st->slots), in_idx, (W6I)ni * 4) != 1) {
            R_FAIL(0, "ERR_STALE_HANDLE", "invalid PLAN_RUN input handle");
            return;
        }
        uint64_t ep = st->comp_epoch ? st->comp_epoch : 1u;
        for (uint64_t i = 0; i < ni; ++i) {
            in_slots[i] = &st->slots[in_idx[i]];
            if (in_slots[i]->is_cuda) in_slots[i]->last_use_epoch = ep;
        }
    }
    uint64_t paged_slots[(RT_MAX_SLOTS + 63) / 64];
    {
        int kv_fail = 0; char kvec[64] = {0}, kveb[256] = {0};
        if (!rt_plan_kv_preflight(st, pl, in_slots, paged_slots, &kv_fail, kvec, kveb, sizeof(kveb))) {
            R_FAIL(kv_fail, kvec, kveb);
            return;
        }
    }
    uint64_t nd = 0;
    int don_pos = 5 + (int)ni;
    /* CR9-W3: an optional trailing ASYNC token (PLAN_RUN_ASYNC) skips the replay's final join. */
    bool async = rt_parse_u64(toks[don_pos], &nd) && nd <= RT_PLAN_MAX_IO && ntoks == don_pos + 2 + (int)nd &&
                 strcmp(toks[ntoks - 1], "ASYNC") == 0;
    if (async) ntoks--;
    /* The in-process library shares no stream bookkeeping across sessions: it always joins. */
    async = async && rt_plan_async_allowed(st);
    if (!rt_parse_u64(toks[don_pos], &nd) || nd > RT_PLAN_MAX_IO || ntoks != don_pos + 1 + (int)nd) {
        R_FAIL(0, "ERR_PARSE", "malformed PLAN_RUN donate handles");
        return;
    }
    uint64_t donate_bits[2 * ((RT_MAX_SLOTS + 63) / 64)];
    int *donate_slots = ps->run_donate_slots;
    if (nd) {
        uint64_t don_hs[RT_PLAN_MAX_IO];
        for (uint64_t i = 0; i < nd; ++i) {
            if (!rt_parse_u64(toks[don_pos + 1 + i], &don_hs[i])) don_hs[i] = 0;
            donate_slots[i] = rt_handle_slot(don_hs[i]);
        }
        W6I db_len = 4096;
        if (pl->has_paged_append) {
            memcpy(donate_bits + ((RT_MAX_SLOTS + 63) / 64), paged_slots, sizeof(paged_slots));
            db_len = 8192;
        }
        int64_t drc = w6v_resolve_don_bits(don_hs, (W6I)nd * 8, st->slots, (W6I)sizeof(st->slots),
                                           donate_bits, db_len);
        if (drc != 1) {
            R_FAIL(0, drc == -1 ? "ERR_STALE_HANDLE" : "ERR_INVALID_ARG",
                   drc == -1 ? "invalid PLAN_RUN donate handle"
                             : drc == -2 ? "cannot donate a paged decode pool" : "duplicate donate handle");
            return;
        }
        uint64_t ep = st->comp_epoch ? st->comp_epoch : 1u;
        for (uint64_t i = 0; i < nd; ++i) {
            if (st->slots[donate_slots[i]].is_cuda) st->slots[donate_slots[i]].last_use_epoch = ep;
        }
    }
    /* CR9-W3: a replay this plan left unjoined on another stream may still read its staging buffers or
     * write its outputs and scratch: join it before this run stages, launches or recaptures. */
    if (pl->cg_async_pending && !rt_plan_async_wait_stream(st, pl, st->cu.stream)) {
        R_FAIL(0, "ERR_SESSION_POISONED", "join of the plan's async replay failed");
        return;
    }
    RtPlanKvTxn kv_txn = {.entries = pl->kv_undo, .next = pl->kv_undo_data};
    char errcode[64] = {0}, errbuf[256] = {0};

    /* Fast path: CUDA Graph replay when a valid capture matches. Inside caller CGRAPH_BEGIN
     * capture neither replay nor auto-capture may run; run eagerly into caller's graph. */
    /* An input sharing bytes with a resident tensor the plan updates in place would be read from
     * its pre-update snapshot by a graph: run eagerly, and drop a live graph so this run cannot
     * regrow or dirty the plan scratch it replays against. */
    bool cg_alias = st->is_cuda && st->cu.loaded && !st->cu.is_capturing && pl->cgraph_enable &&
                    rt_plan_input_aliases_update(st, pl, in_slots, (int)ni);
    if (cg_alias && !rt_plan_cg_destroy(st, pl)) {
        R_FAIL(pl->n_ops, "ERR_SESSION_POISONED",
                          "join before aliased plan teardown failed");
        return;
    }
    /* CR3-W1: bound-input move bookkeeping runs on signature hits and misses alike. A capture forced
     * by the bind policy (a bound input moved while the signature still matched, or a pending bind)
     * is counted in cg_bind_captures, apart from first-run and signature-change captures. */
    bool cg_dirty_zo = rt_plan_has_dirty_zero_once(pl);
    if (cg_dirty_zo && !st->cu.is_capturing && pl->cg_captured && !rt_plan_cg_destroy(st, pl)) {
        R_FAIL(pl->n_ops, "ERR_SESSION_POISONED",
                          "join before dirty ZERO_ONCE reset failed");
        return;
    }
    bool cg_elig = st->is_cuda && st->cu.loaded && !st->cu.is_capturing && pl->cgraph_enable &&
                   st->plan_cgraph_mode >= 0 && !cg_alias && !cg_dirty_zo;
    bool cg_sig = cg_elig && rt_plan_cg_sig_match(st, pl, in_slots, (int)ni);
    bool cg_bind_capture = cg_elig && rt_plan_cg_bind_moves(st, pl, in_slots, (int)ni) && cg_sig;
    bool optim_force_eager = false;
    if (cg_elig && !pl->cg_disabled && cg_sig && pl->cg_captured &&
        rt_plan_ref_handles_live(st, pl) && rt_plan_cg_bind_gate(st, pl, in_slots, (int)ni, &cg_bind_capture)) {
        RtPlanOptimTxn replay_optim_txn;
        replay_optim_txn.nsh = 0;
        int o_rc = rt_plan_optim_rounds_prepare(st, pl, &replay_optim_txn, errcode, errbuf, sizeof(errbuf));
        if (o_rc == 0) {
            R_FAIL(pl->n_ops, errcode[0] ? errcode : "ERR_INVALID_ARG", errbuf);
            return;
        }
        if (o_rc < 0) optim_force_eager = true;
        else {
        bool launched = false;
        /* Reserve every output slot before any copy or launch: a full slot table then fails the
         * run cleanly, with nothing executed, no table updated and the graph kept. */
        if (!rt_plan_alloc_cg_outs(st, pl, out_hs, errbuf, sizeof(errbuf))) {
            R_FAIL(pl->n_ops, "ERR_OOM", errbuf[0] ? errbuf : "plan output allocation failed");
            return;
        }
        int n_alloced = pl->cg_n_out;
        /* CR11-W5: patched inputs / outputs are bound to the caller's buffers instead of staged. */
        const CUdeviceptr *out_dst = rt_plan_cg_slot_dsts(st, pl, out_hs);
        if (!out_dst || !rt_plan_cg_stage_io(st, pl, in_slots, out_dst)) goto cg_replay_fail;
        /* From here a failure may follow a (partial) graph run that already updated tables. */
        launched = true;
        if (st->cu.cuGraphLaunch(pl->cg_exec, st->cu.stream) != CUDA_SUCCESS) goto cg_replay_fail;
        rt_plan_optim_rounds_apply(&replay_optim_txn);
        if (!rt_plan_cg_copy_outputs_to(st, pl, out_dst)) { strcpy(errcode, "ERR_CUDA"); goto cg_replay_fail; }
        /* An SHM serving frame that reads this run's output back inline gets its D2H queued here, so the
         * replay's one join covers it (rt_bulk_shm_append_output then only copies host memory). */
        if (pl->cg_n_out >= 1 && !async)
            rt_bulk_prefetch_output(st, rt_plan_cg_out_from(pl, 0, out_dst), pl->cg_out_nbytes[0], out_hs[0]);
        if (async) rt_plan_async_mark(st, pl);
        else if (rt_cuda_sync(st) != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); goto cg_replay_fail; }
        if (nd) {
            if (!rt_plan_check_donate_outs(out_hs, pl->cg_n_out, donate_bits)) {
                for (int k = 0; k < pl->cg_n_out; ++k) if (out_hs[k]) FREE_H(out_hs[k]);
                R_FAIL(pl->n_ops, "ERR_INVALID_ARG", "donate handle aliases plan output");
                return;
            }
            for (uint64_t d = 0; d < nd; ++d) rt_free_slot_idx(st, donate_slots[d]);
        }
        pl->cg_replays++;
        rt_plan_cg_track_ptrs(pl, in_slots, (int)ni); /* CR3-W1 */
        rt_plan_send_outputs(st, fd, req_id, out_hs, pl->cg_n_out);
        return;
cg_replay_fail:
        /* Sync any pending async work before releasing fresh output slots back to
         * the pool (the launcher/copy that failed may still have in-flight ops).
         * If sync fails, poison the session and quarantine the slots instead of freeing them. */
        {
            bool sync_ok = (rt_cuda_sync(st) == CUDA_SUCCESS) && !st->poisoned;
            if (sync_ok) {
                for (int k = 0; k < n_alloced; ++k)
                    if (out_hs[k]) FREE_H(out_hs[k]);
            } else {
                st->poisoned = true;
            }
        }
        rt_plan_cg_destroy(st, pl);
        pl->cg_disabled = true;
        rt_plan_scratch_mark_dirty(pl);
        if (st->poisoned || (launched && pl->cg_mutates_ext)) {
            /* The graph may have updated caller tensors (an eager rerun would apply them twice),
             * or the stream already faulted (CR3-W1: e.g. in the batch-copy probe, before any
             * launch): either way nothing more may be submitted in this RPC. */
            st->poisoned = true;
            R_FAIL(pl->n_ops, "ERR_SESSION_POISONED",
                     launched ? "CUDA Graph replay of an in-place plan failed after launch"
                              : "CUDA stream faulted while staging a CUDA Graph replay");
            return;
        }
        /* Nothing ran (or the graph only writes plan buffers): fall through to the eager path. */
        }
    }

    /* Capture path: (re)build the CUDA Graph on this run. */
    uint64_t *reg_h = ps->run_reg_h;
    memset(reg_h, 0, (size_t)pl->n_ops * sizeof(uint64_t));
    bool mutated_ext = false;
    int failed_at = 0, n_written = 0;
    uint64_t colred_before = st->colred_launches; /* CR5-W1: reset at plan_exec */
    bool do_capture = (!optim_force_eager && st->is_cuda && st->cu.loaded && !st->cu.is_capturing && pl->cgraph_enable &&
                       st->plan_cgraph_mode >= 0 && !pl->cg_disabled && !cg_alias &&
                       rt_cgraph_plan_supported(st) && pl->n_ops <= RT_MAX_POOL);
    bool capture_active = false;
    RtPlanCaptureScratch *plan_capture_scratch = NULL;
    /* Set once this run begins its own capture; the warm-up has then already run every op. */
    bool capture_attempted = false;
    RtSlot *const *cg_in_slot_ptrs_for_exec = NULL;

    RtPlanOptimTxn cap_optim_txn;
    cap_optim_txn.nsh = 0;
    if (do_capture) {
        int o_rc = rt_plan_optim_rounds_prepare(st, pl, &cap_optim_txn, errcode, errbuf, sizeof(errbuf));
        if (o_rc == 0) {
            R_FAIL(pl->n_ops, errcode[0] ? errcode : "ERR_INVALID_ARG", errbuf);
            return;
        }
        if (o_rc < 0) do_capture = false;
    }
    if (do_capture) {
        plan_capture_scratch = rt_plan_ensure_capture_scratch(st);
        /* Capture is optional. On OOM, run eagerly without touching capture state. */
        if (!plan_capture_scratch) do_capture = false;
    }

    if (do_capture) {
        /* CRITICAL-4: pre-load the PTX module OUTSIDE capture. Real NVIDIA driver
         * rejects cuModuleLoadDataEx during cuStreamBeginCapture_v2 (and the mock
         * now mirrors that). Any op in the plan that uses rt_cuda_ensure_plan_ops_mod
         * forces a pre-load here. */
        int64_t pmask = w6e_pl_cg_preload_mask(pl->ops, (int64_t)pl->n_ops * (int64_t)sizeof(RtPlanOp), pl->n_ops);
        if (pmask & 4) (void)rt_cuda_cast_ensure(st);
        if (pmask & 8) rt_quant_matmul_prepare_capture(st);
        if (pmask & 1) {
            char ec[64] = {0}, eb[256] = {0};
            if (!rt_cuda_plan_ops_ready(st, ec, eb, sizeof(eb))) {
                pl->cg_disabled = true; do_capture = false;
            }
        }
        /* CR11-W3: the guard PTX module loads outside the capture. */
        if (do_capture && (pmask & 16) && !rt_og_prepare_capture(st)) { pl->cg_disabled = true; do_capture = false; }
        /* Pre-load the multi-tensor optimizer PTX module outside capture for POP_ADAMW_MULTI / POP_GRAD_NORM_MULTI. */
        if (do_capture && (pmask & 32)) {
            char ec[64] = {0}, eb[256] = {0};
            if (!rt_cuda_ensure_optim_mod(st, ec, eb, sizeof(eb))) { pl->cg_disabled = true; do_capture = false; }
        }
        if (do_capture && (pmask & 2)) {
            char ec[64] = {0}, eb[256] = {0};
            if (!rt_cuda_ensure_plan_recsys_mod(st, ec, eb, sizeof(eb))) { pl->cg_disabled = true; do_capture = false; }
        }
    }

    if (do_capture) {
        /* Discard any previous CG state (signature changed or not yet captured) and
         * allocate persistent per-input buffers BEFORE the warm-up so warmup's
         * freed output buffers land in st->cu_pool AFTER cg_in_bufs are reserved
         * (otherwise the warmup pool entries would be consumed by cg_in_bufs). */
        if (!rt_plan_cg_destroy(st, pl)) {
            R_FAIL(pl->n_ops, "ERR_SESSION_POISONED",
                              "join before plan recapture failed");
            return;
        }
        bool prep_ok = rt_plan_cg_reserve_quarantine(pl, 3u + (size_t)ni + (size_t)pl->n_outputs + (size_t)pl->n_ops);
        /* CR3-W1: staged inputs get a plan-owned copy, bound inputs keep the caller address. */
        for (int i = 0; i < (int)ni && prep_ok; ++i)
            prep_ok = rt_plan_cg_prepare_input(st, pl, i, in_slots[i]);
        if (prep_ok && rt_cuda_sync(st) != CUDA_SUCCESS) prep_ok = false;

        /* Warm-up eager pass pre-fills st->cu_pool (holding all warm_reg_h until sync) so capture never allocs. */
        if (prep_ok) {
            uint64_t *warm_reg_h = plan_capture_scratch->warm_reg_h;
            size_t *warm_nbytes = plan_capture_scratch->warm_nbytes;
            int64_t *warm_numel = plan_capture_scratch->warm_numel;
            RtDtype *warm_dtype = plan_capture_scratch->warm_dtype;
            bool *warm_arena_elig = plan_capture_scratch->warm_arena_elig;
            bool *view_out_src = plan_capture_scratch->view_out_src;
            bool use_cg_arena = pl->cg_arena_enable && pl->last_use && pl->is_out;
        cg_warm:
            memset(warm_reg_h, 0, (size_t)pl->n_ops * sizeof(uint64_t));
            if (use_cg_arena) {
                memset(warm_nbytes, 0, (size_t)pl->n_ops * sizeof(size_t));
                memset(warm_numel, 0, (size_t)pl->n_ops * sizeof(int64_t));
                memset(warm_dtype, 0, (size_t)pl->n_ops * sizeof(RtDtype));
                memset(warm_arena_elig, 0, (size_t)pl->n_ops * sizeof(bool));
                memset(view_out_src, 0, (size_t)pl->n_ops * sizeof(bool));
                /* Sources backing POP_VIEW outputs never alias. */
                for (int i = pl->n_ops - 1; i >= 0; --i) {
                    if (pl->ops[i].kind == POP_VIEW && pl->ops[i].refs[0].kind == REF_REG &&
                        (pl->is_out[i] || view_out_src[i])) {
                        view_out_src[pl->ops[i].refs[0].idx] = true;
                    }
                }
            }
            bool warm_ok = true;
            char wec[64] = {0}, web[256] = {0};
            /* CR2-W3: the warm-up reserves buffers only for caller-visible in-place updates. Arena mode uncaps
             * cu_pool and expires eligible temps in FIFO order (1x live VRAM). */
            st->plan_warmup_dry = true;
            if (use_cg_arena) st->plan_pool_limit = RT_MAX_POOL;
            for (int i = 0; i < pl->n_ops && warm_ok; ++i) {
                uint64_t woh = 0, a0 = st->cuda_slot_allocs;
                wec[0] = '\0'; web[0] = '\0';
                if (!rt_plan_exec_op(st, &pl->ops[i], warm_reg_h, in_slots,
                                     &woh, NULL, NULL, wec, web, sizeof(web))) {
                    warm_ok = false; break;
                }
                warm_reg_h[i] = woh;
                if (use_cg_arena && woh) {
                    RtSlot *ws = rt_lookup_handle(st, woh);
                    bool elig = !pl->is_out[i] && !view_out_src[i] &&
                                rt_plan_cuda_arena_op_ok(&pl->ops[i]) &&
                                (st->cuda_slot_allocs - a0 == 1u) &&
                                ws && ws->is_cuda && !ws->is_external && ws->dev_ptr != 0 && ws->nbytes > 0;
                    warm_arena_elig[i] = elig;
                    if (elig) {
                        warm_nbytes[i] = ws->nbytes;
                        warm_numel[i] = ws->numel;
                        warm_dtype[i] = ws->dtype;
                    }
                    for (int j = pl->expire_head[i]; j >= 0; j = pl->expire_next[j]) {
                        if (warm_reg_h[j] && warm_arena_elig[j]) {
                            rt_free_slot_idx(st, rt_handle_slot(warm_reg_h[j]));
                            warm_reg_h[j] = 0;
                        }
                    }
                }
            }
            st->plan_warmup_dry = false;
            st->plan_pool_limit = 0;
            /* Always drain the stream before freeing warm-up buffers (prevents GPU UAF on mid-warmup error). */
            if (rt_cuda_sync(st) != CUDA_SUCCESS) {
                st->poisoned = true;
                warm_ok = false;
            }
            /* Trim the pool only when the arena replaces a warm-up buffer. */
            int n_elig = 0;
            for (int i = 0; use_cg_arena && i < pl->n_ops; ++i) n_elig += warm_arena_elig[i] ? 1 : 0;
            bool arena_go = use_cg_arena && n_elig > 0 && warm_ok && !st->poisoned;
            if (arena_go) rt_plan_pool_trim(st, 0);
            int n_rem = 0;
            for (int i = 0; i < pl->n_ops; ++i) n_rem += warm_reg_h[i] != 0;
            st->plan_pool_limit = rt_plan_warmup_pool_limit(st, n_rem);
            for (int i = 0; i < pl->n_ops; ++i) {
                if (warm_reg_h[i]) {
                    FREE_H(warm_reg_h[i]);
                    warm_reg_h[i] = 0;
                }
            }
            st->plan_pool_limit = 0;
            if (arena_go && !rt_plan_cuda_arena_build(st, pl, warm_nbytes, warm_numel, warm_dtype, warm_arena_elig)) {
                /* Arena warm-up recycled buffers: re-warm without it and capture normally. */
                use_cg_arena = false;
                pl->cg_arena_fallbacks++;
                goto cg_warm;
            }
            if (!warm_ok || st->poisoned || !rt_plan_zero_once_reset(st, pl)) prep_ok = false;
        }
        /* Use a separate synthetic slot for every input position, even if caller
         * handles alias. Captured params must refer to that position's persistent buffer. */
        if (prep_ok) {
            for (int i = 0; i < (int)ni; ++i) {
                plan_capture_scratch->in_slots[i] = *in_slots[i];
                plan_capture_scratch->in_slot_ptrs[i] = &plan_capture_scratch->in_slots[i];
            }
            (void)w6e_pl_patch_synth_slots(pl, (int64_t)sizeof(*pl), plan_capture_scratch->in_slots, (int64_t)ni * (int64_t)sizeof(RtSlot), (int64_t)ni);
            for (int i = (int)ni; i < RT_PLAN_MAX_IO; ++i) plan_capture_scratch->in_slot_ptrs[i] = NULL;
            cg_in_slot_ptrs_for_exec = plan_capture_scratch->in_slot_ptrs;
        }
        if (prep_ok && st->cu.cuStreamBeginCapture_v2(st->cu.stream, CU_STREAM_CAPTURE_MODE_THREAD_LOCAL) == CUDA_SUCCESS) {
            st->cu.is_capturing = true;
            st->plan_own_capture = true;
            st->cu.cap_origin_stream = st->cu.stream;
            st->cu.cap_origin_sid = rt_streams_get_active_sid(st);
            capture_active = true;
            capture_attempted = true;
            rt_cg_alloc_log_set(st, pl->cg_patch_enable); /* CR11-W5 */
        } else {
            prep_ok = false;
        }
        if (!prep_ok) {
            rt_plan_cg_destroy(st, pl);
            pl->cg_disabled = true;
            do_capture = false;
            cg_in_slot_ptrs_for_exec = NULL;
            if (st->poisoned) {
                R_FAIL(pl->n_ops, "ERR_SESSION_POISONED",
                                  "CUDA stream fault during plan capture prep");
                return;
            }
        }
    }

    /* Execute every op. In capture mode we skip the usual expiry so that no slot
     * dev_ptr captured inside the graph gets recycled; we detach and retain them
     * as cg_scratch/cg_out buffers right after cuStreamEndCapture. */
    uint64_t host_allocs_before = st->host_allocs;
    size_t *arena_rec_nbytes = ps->run_arena_rec_nbytes;
    bool use_cpu_arena = false;
    bool rec_cpu_arena = false;
    if (!st->is_cuda && pl->arena_enable) {
        /* While thrash-paused, wait for 2 prior matching steady runs so the 3rd
         * consecutive steady run records sizes and rebuilds the arena on success. */
        int64_t mf = (pl->arena_built && rt_plan_arena_sig_match(st, pl, in_slots, (int)ni) ? 1 : 0) |
                     (pl->arena_paused && rt_plan_arena_last_sig_match(st, pl, in_slots, (int)ni) ? 2 : 0);
        int64_t act = w6e_pl_arena_pre_step(pl, (int64_t)sizeof(*pl), mf);
        if (act & 1) rt_plan_arena_destroy(st, pl);
        use_cpu_arena = (act & 2) != 0; rec_cpu_arena = (act & 4) != 0;
        if (rec_cpu_arena && pl->n_ops > 0) memset(arena_rec_nbytes, 0, (size_t)pl->n_ops * sizeof(size_t));
    }
plan_exec:
    /* A cold multi-op plan should not pay for a second wake just because the
     * first GEMV woke a subset of the workers. The next replay samples anew. */
    if (!st->is_cuda && pl->n_ops > 1)
        st->pool.plan_entry_parked = rt_pool_parked_snapshot(&st->pool);
    colred_before = st->colred_launches; /* CR5-W1: committed to pl only on success */
    for (int i = 0; i < pl->n_ops; ++i) {
        failed_at = i;
        uint64_t out_h = 0;
        errcode[0] = '\0';
        errbuf[0] = '\0';
        RtSlot *const *exec_in = cg_in_slot_ptrs_for_exec ? cg_in_slot_ptrs_for_exec : in_slots;
        if (use_cpu_arena && pl->arena_off && pl->arena_off[i] != SIZE_MAX) {
            st->arena_bind_ptr = (uint8_t *)pl->arena_buf + pl->arena_off[i];
            st->arena_bind_nbytes = pl->arena_nbytes[i];
        } else {
            st->arena_bind_ptr = NULL;
            st->arena_bind_nbytes = 0;
        }
        if (capture_active && pl->cg_arena_dev != 0 && pl->cg_arena_off && pl->cg_arena_off[i] != SIZE_MAX) {
            st->cuda_arena_bind_ptr = pl->cg_arena_dev + (CUdeviceptr)pl->cg_arena_off[i];
            st->cuda_arena_bind_nbytes = pl->cg_arena_nbytes[i];
            st->cuda_arena_bind_dtype = pl->cg_arena_dtype[i];
        } else {
            st->cuda_arena_bind_ptr = 0;
            st->cuda_arena_bind_nbytes = 0;
        }
        bool ok = rt_plan_exec_op(st, &pl->ops[i], reg_h, exec_in, &out_h, &mutated_ext, &kv_txn,
                                  errcode, errbuf, sizeof(errbuf));
        st->arena_bind_ptr = NULL;
        st->arena_bind_nbytes = 0;
        st->cuda_arena_bind_ptr = 0;
        st->cuda_arena_bind_nbytes = 0;
        /* Error paths in delegated ops may already have released their result. */
        reg_h[i] = (ok || rt_lookup_handle(st, out_h)) ? out_h : 0;
        n_written = i + 1;
        if (!ok || !out_h || st->poisoned) goto plan_failed;
        if (rec_cpu_arena) {
            arena_rec_nbytes[i] = st->slots[rt_handle_slot(out_h)].nbytes;
        }
        /* On synchronous CPU backend, expire dead intermediates immediately; on async CUDA,
         * defer freeing until after rt_cuda_sync so in-flight device ops never see recycled memory. */
        if (!st->is_cuda) {
            for (int j = pl->expire_head[i]; j >= 0; j = pl->expire_next[j]) {
                FREE_H(reg_h[j]);
                reg_h[j] = 0;
            }
            if (st->poisoned) goto plan_failed;
        }
    }
    st->pool.plan_entry_parked = 0;

    if (capture_active) {
        /* End capture, instantiate exec. No caller slot restoration needed since
         * we never mutated any caller slot (CRITICAL-2 fix). */
        CUstream cap_s = st->cu.stream;
        CUgraph graph = NULL;
        CUresult eres = st->cu.cuStreamEndCapture(cap_s, &graph);
        bool unjoined_clean = false;
        bool ended = rt_cgraph_confirm_capture_ended(st, cap_s, eres, &unjoined_clean);
        if (!ended) {
            if (graph) st->cu.cuGraphDestroy(graph);
            st->poisoned = true;
            st->cu.capture_stuck = true;
            st->plan_own_capture = false;
            capture_active = false;
            failed_at = pl->n_ops;
            strcpy(errcode, "ERR_SESSION_POISONED");
            snprintf(errbuf, sizeof(errbuf), "cuStreamEndCapture failed without confirmed exit: %d", eres);
            pl->cg_disabled = true;
            goto plan_failed;
        }
        rt_plan_clear_cap_state(st, &capture_active);
#define CG_ABORT(c, m) do { failed_at = pl->n_ops; strcpy(errcode, (c)); snprintf(errbuf, sizeof(errbuf), "%s", (m)); rt_plan_cg_destroy(st, pl); pl->cg_disabled = true; goto plan_failed; } while (0)
        if (eres != CUDA_SUCCESS || !graph) {
            if (graph) st->cu.cuGraphDestroy(graph);
            CG_ABORT("ERR_CUDA", "cuStreamEndCapture failed");
        }
        if (st->n_deferred_frees > 0) {
            /* rt_cgraph_park_free deferred a pool-full free mid-capture. Only failing ops free
             * today, but the graph could reference such a block, so never publish it: plan_failed
             * releases the blocks and reruns the request eagerly. */
            st->cu.cuGraphDestroy(graph);
            CG_ABORT("ERR_CUDA", "plan capture freed a device buffer");
        }
        CUgraphExec exec = NULL;
        CUresult ires = st->cu.cuGraphInstantiateWithFlags(&exec, graph, 0ULL);
        /* CR11-W5: a patch-enabled plan keeps the template for its node handles (rt_plan_cg_patch_attach). */
        if (ires != CUDA_SUCCESS || !exec || !pl->cg_patch_enable) { st->cu.cuGraphDestroy(graph); graph = NULL; }
        if (ires != CUDA_SUCCESS || !exec) {
            if (exec) st->cu.cuGraphExecDestroy(exec);
            CG_ABORT("ERR_CUDA", "cuGraphInstantiateWithFlags failed");
        }
        rt_plan_cg_set_exec(st, pl, exec);
        /* The capture succeeded, so a later failure (the first launch, an output allocation or
         * copy) is reported as is: rerunning the plan eagerly would execute it a second time
         * (rev-1 R47 MED-1). */
        capture_attempted = false;
        /* Detach all reg dev_ptrs from the slot table and retain them as persistent
         * scratch/output buffers owned by the plan. HIGH-4 fix: when two output
         * entries name the same reg (duplicate out_regs), only the first detaches
         * the slot and the rest copy the same dev_ptr/alloc without a double-free
         * (tracked via cg_out_owned[]). */
        size_t o_rh = ((32u + (size_t)pl->n_outputs * 4u) + 7u) & ~7u;
        size_t o_fh = o_rh + (size_t)pl->n_ops * 8u;
        size_t wsz = o_fh + (size_t)pl->n_ops * 13u + 16u;
        uint8_t *dw = (uint8_t *)malloc(wsz);
        bool cg_scratch_overflow = !dw;
        if (dw) {
            int64_t dhdr[4] = { pl->n_ops, pl->n_outputs, 0, 0 };
            memcpy(dw, dhdr, 32);
            if (pl->n_outputs > 0) memcpy(dw + 32u, pl->out_regs, (size_t)pl->n_outputs * 4u);
            if (pl->n_ops > 0) memcpy(dw + o_rh, reg_h, (size_t)pl->n_ops * 8u);
            (void)w6e_pl_cg_apply_detach(st->slots, (int64_t)sizeof(st->slots), pl, (int64_t)sizeof(*pl), dw, (int64_t)wsz);
            memcpy(dhdr, dw, 32);
            if (pl->n_ops > 0) memcpy(reg_h, dw + o_rh, (size_t)pl->n_ops * 8u);
            for (int64_t fi = 0; fi < dhdr[2]; ++fi) {
                uint64_t fh = 0;
                memcpy(&fh, dw + o_fh + (size_t)fi * 8u, 8u);
                FREE_H(fh);
            }
            cg_scratch_overflow = dhdr[3] != 0;
            free(dw);
        }
        if (!cg_scratch_overflow &&
            !rt_plan_cg_reserve_quarantine(pl, 3u + (size_t)pl->cg_n_in + (size_t)pl->cg_n_out + (size_t)pl->cg_n_scratch))
            cg_scratch_overflow = true;
        pl->cg_captured = true;
        pl->cg_tf32 = st->tf32;
        pl->cg_captures++;
        rt_plan_cg_patch_attach(st, pl, graph); /* CR11-W5: takes the template graph */
        graph = NULL;
        if (cg_scratch_overflow) CG_ABORT("ERR_OOM", "CUDA Graph capture scratch buffer limit exceeded");
        if (!rt_plan_flush_adamw_descs(st, pl, errcode, errbuf, sizeof(errbuf))) {
            failed_at = pl->n_ops; rt_plan_cg_destroy(st, pl); pl->cg_disabled = true; goto plan_failed;
        }
        {
            bool any_bound = false;
            for (int i = 0; i < pl->cg_n_in; ++i) any_bound = any_bound || pl->cg_in_bound[i];
            if (any_bound) pl->cg_binds++;
            if (cg_bind_capture) pl->cg_bind_captures++;
            pl->cg_bind_pending = false;
            rt_plan_cg_track_ptrs(pl, in_slots, (int)ni);
        }
        /* Reserve every output slot before the first launch: a full slot table then fails the
         * run cleanly (the recorded graph never ran and is kept for the next run). */
        if (!rt_plan_alloc_cg_outs(st, pl, out_hs, errbuf, sizeof(errbuf))) {
            failed_at = pl->n_ops;
            strcpy(errcode, "ERR_OOM");
            goto plan_failed;
        }
        int n_alloced = pl->cg_n_out;
        /* From the launch on the graph may have updated caller tensors in place, so a failure
         * poisons the session instead of returning a retryable error (never rerun eagerly). */
        mutated_ext = mutated_ext || pl->cg_mutates_ext;
        /* CR11-W5: bind patched buffers to the caller's inputs and the reserved outputs (the staged
         * inputs already hold this run's bytes). A failed bind never launched: report it as is. */
        const CUdeviceptr *first_dst = rt_plan_cg_slot_dsts(st, pl, out_hs);
        const char *lfail = NULL;
        bool lsync = false, ldirty = false;
        /* On real CUDA cuStreamBeginCapture only records; the kernels never ran.
         * Launch the freshly instantiated graph once so cg_out_bufs contain the
         * actual first-run outputs before we D2D copy them to the caller. */
        if (!first_dst || !rt_plan_cgp_bind(st, pl, in_slots, first_dst)) {
            lfail = "CUDA Graph pointer patch before the first launch failed";
        } else if (st->cu.cuGraphLaunch(pl->cg_exec, st->cu.stream) != CUDA_SUCCESS) {
            lsync = ldirty = true;
            lfail = "first cuGraphLaunch after capture failed";
        } else {
            rt_plan_optim_rounds_apply(&cap_optim_txn);
            /* D2D copy cg_out_bufs -> the reserved output slots, with the same authoritative source
             * resolution (duplicate outputs read the owning entry) as every replay (CR3-W1). */
            if (!rt_plan_cg_copy_outputs_to(st, pl, first_dst)) {
                if (pl->cg_mutates_ext) st->poisoned = true;
                lsync = ldirty = true;
                lfail = "plan output copy after the first CUDA Graph launch failed";
            } else if (rt_cuda_sync(st) != CUDA_SUCCESS) {
                if (pl->cg_mutates_ext) st->poisoned = true;
                ldirty = true;
                lfail = "CUDA plan sync after the first CUDA Graph launch failed";
            }
        }
        if (lfail) {
            if (lsync) (void)rt_cuda_sync(st);
            for (int k = 0; k < n_alloced; ++k) FREE_H(out_hs[k]);
            if (ldirty) rt_plan_scratch_mark_dirty(pl);
            CG_ABORT(st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA", lfail);
        }
#undef CG_ABORT
        rt_plan_cgp_release(st, pl); /* CR11-W5: the synchronized launch left these staging buffers idle */
        if (nd) {
            if (!rt_plan_check_donate_outs(out_hs, pl->cg_n_out, donate_bits)) {
                for (int k = 0; k < pl->cg_n_out; ++k) if (out_hs[k]) FREE_H(out_hs[k]);
                rt_plan_pool_trim(st, RT_POOL_EAGER_MAX); /* CR5-W1 */
                R_FAIL(pl->n_ops, "ERR_INVALID_ARG", "donate handle aliases plan output");
                return;
            }
            for (uint64_t d = 0; d < nd; ++d) rt_free_slot_idx(st, donate_slots[d]);
        }
        pl->colred_launches += st->colred_launches - colred_before; /* CR5-W1 */
        rt_plan_pool_trim(st, RT_POOL_EAGER_MAX); /* CR5-W1: drop the capture reservation */
        rt_plan_send_outputs(st, fd, req_id, out_hs, pl->cg_n_out);
        return;
    }

    /* Eager CUDA / CPU path (no capture). Clone any POP_VIEW outputs before expiring intermediates. */
    for (int oi = 0; oi < pl->n_outputs; ++oi) {
        int ri = pl->out_regs[oi];
        RtSlot *os = reg_h[ri] ? rt_lookup_handle(st, reg_h[ri]) : NULL;
        if (!os || !os->is_external || pl->ops[ri].kind != POP_VIEW) continue;
        uint64_t nh = 0;
        int nslot = rt_alloc_slot(st, os->dtype, os->numel, &nh, errbuf, sizeof(errbuf));
        if (nslot < 0) {
            failed_at = pl->n_ops;
            strcpy(errcode, "ERR_OOM");
            goto plan_failed;
        }
        RtSlot *ns = &st->slots[nslot];
        bool cp_ok = os->nbytes == 0 || (st->is_cuda ? (rt_cuda_plan_copy_d2d(st, ns->dev_ptr, os->dev_ptr, os->nbytes) == CUDA_SUCCESS)
                                                     : (memcpy(ns->host_ptr, os->host_ptr, os->nbytes), true));
        if (!cp_ok) {
            rt_free_slot_idx(st, nslot);
            failed_at = pl->n_ops;
            strcpy(errcode, "ERR_CUDA");
            goto plan_failed;
        }
        FREE_H(reg_h[ri]);
        reg_h[ri] = nh;
    }
    if (st->is_cuda && st->cu.loaded) {
        /* Mid-capture nothing executes and a sync would fail, so (like handle_batch_run_buf)
         * skip it: expired intermediates go to cu_pool, which CGRAPH_END pins to the graph,
         * so no later allocation can alias them. */
        if (!st->cu.is_capturing && rt_cuda_sync(st) != CUDA_SUCCESS) {
            failed_at = pl->n_ops;
            strcpy(errcode, "ERR_CUDA");
            strcpy(errbuf, "CUDA plan commit sync failed");
            goto plan_failed;
        }
        for (int i = 0; i < pl->n_ops; ++i)
            for (int j = pl->expire_head[i]; j >= 0; j = pl->expire_next[j]) if (reg_h[j]) { FREE_H(reg_h[j]); reg_h[j] = 0; }
    }
    for (int i = 0; i < pl->n_outputs; ++i) out_hs[i] = reg_h[pl->out_regs[i]];
    /* Free any non-output backing registers held alive for output POP_VIEW clones
     * without clobbering live output handles in reg_h (preserved for plan_failed: rollback). */
    {
        int64_t nf = w6e_pl_collect_free_regs(pl->is_out, pl->n_ops, reg_h, (W6I)pl->n_ops * 8,
                                              ps->run_free_regs, (W6I)sizeof(ps->run_free_regs));
        for (int64_t fi = 0; fi < nf; ++fi) FREE_H(ps->run_free_regs[fi]);
    }
    if (st->poisoned) {
        failed_at = pl->n_ops;
        goto plan_failed;
    }
    if (!st->is_cuda) {
        if (w6e_pl_eager_cpu_outs_ok(out_hs, (int64_t)pl->n_outputs * 8, st->slots, (int64_t)sizeof(st->slots), pl->n_outputs) != 1) {
            failed_at = pl->n_ops;
            st->poisoned = true;
            strcpy(errcode, "ERR_INTERNAL");
            strcpy(errbuf, "plan output backed by scratch arena");
            goto plan_failed;
        }
        if (st->arena_live_slots != 0) {
            failed_at = pl->n_ops;
            st->poisoned = true;
            strcpy(errcode, "ERR_INTERNAL");
            strcpy(errbuf, "scratch arena slot leaked across plan run");
            goto plan_failed;
        }
    }
    /* Only live slots can alias: both sets were validated in this invocation. */
    if (nd && !rt_plan_check_donate_outs(out_hs, pl->n_outputs, donate_bits)) {
        failed_at = pl->n_ops;
        strcpy(errcode, "ERR_INVALID_ARG");
        strcpy(errbuf, "donate handle aliases plan output");
        goto plan_failed;
    }
    for (uint64_t d = 0; d < nd; ++d) rt_free_slot_idx(st, donate_slots[d]);
    if (st->poisoned) {
        failed_at = pl->n_ops;
        strcpy(errcode, "ERR_SESSION_POISONED");
        goto plan_failed;
    }
    pl->run_count++;
    if (!st->is_cuda) {
        pl->arena_last_host_allocs = st->host_allocs - host_allocs_before;
        int64_t pf = (use_cpu_arena ? 1 : 0) | (rec_cpu_arena ? 2 : 0) |
                     (pl->arena_paused && rt_plan_arena_last_sig_match(st, pl, in_slots, (int)ni) ? 4 : 0);
        int64_t act = w6e_pl_arena_post_step(pl, (int64_t)sizeof(*pl), pf);
        if ((act & 1) && pl->arena_buf && pl->arena_bytes > 0) RT_ASAN_POISON(pl->arena_buf, pl->arena_bytes);
        else if (act & 2) rt_plan_arena_build(st, pl, in_slots, (int)ni, arena_rec_nbytes);
        else if (act & 4) rt_plan_arena_save_last_sig(pl, in_slots, (int)ni);
    }
    pl->colred_launches += st->colred_launches - colred_before; /* CR5-W1 */
    rt_plan_pool_trim(st, RT_POOL_EAGER_MAX); /* CR5-W1: a failed capture's warm-up reservation */
    rt_plan_send_outputs(st, fd, req_id, out_hs, pl->n_outputs);
    return;

plan_failed:
    rt_plan_scratch_mark_dirty(pl);
    /* CPU scatter is synchronous. Pools survive expiry and cannot be donated. */
    while (kv_txn.used) rt_plan_kv_copy(&kv_txn.entries[--kv_txn.used], true);
    st->pool.plan_entry_parked = 0;
    st->arena_bind_ptr = NULL;
    st->arena_bind_nbytes = 0;
    st->cuda_arena_bind_ptr = 0;
    st->cuda_arena_bind_nbytes = 0;
    /* CRITICAL-4: if we crashed mid-capture always end capture cleanly, destroy any
     * persistent cg state we started building, and sticky-disable capture so the
     * eager fall-back is the only remaining path (zero VRAM leak, no re-entry). */
    if (capture_active) {
        CUstream cap_s = st->cu.stream;
        CUgraph g = NULL;
        CUresult er = st->cu.cuStreamEndCapture(cap_s, &g);
        if (g) (void)st->cu.cuGraphDestroy(g);
        bool unjoined_clean = false;
        bool ended = rt_cgraph_confirm_capture_ended(st, cap_s, er, &unjoined_clean);
        st->plan_own_capture = false;
        capture_active = false;
        pl->cg_disabled = true;
        if (!ended) {
            st->poisoned = true;
            st->cu.capture_stuck = true;
        } else {
            rt_plan_clear_cap_state(st, &capture_active); rt_plan_cg_destroy(st, pl);
        }
    }
    /* Release the blocks a failing op freed mid-capture while the pool was full (deferred by
     * rt_cgraph_park_free): the capture has ended and its graph is gone. A no-op inside a
     * caller's CGRAPH_BEGIN capture or stuck capture. */
    if (!st->cu.is_capturing && !st->cu.capture_stuck) {
        rt_cgraph_drain_deferred_frees(st, 0);
    }
    rt_cg_alloc_log_set(st, false); /* CR11-W5 */
    cg_in_slot_ptrs_for_exec = NULL;
    /* The plan's own capture has ended above (unless capture_stuck), so is_capturing now means
     * a caller's CGRAPH_BEGIN capture or stuck capture: never sync it. */
    if (st->is_cuda && st->cu.loaded && !st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck) {
        (void)rt_cuda_sync(st);
    }
    for (int j = 0; j < n_written; ++j) {
        if (reg_h[j]) FREE_H(reg_h[j]);
    }
    if (!st->is_cuda) {
        if (st->arena_live_slots != 0) {
            st->poisoned = true;
        } else if (use_cpu_arena && pl->arena_buf && pl->arena_bytes > 0) {
            RT_ASAN_POISON(pl->arena_buf, pl->arena_bytes);
        }
    }
    if (capture_attempted && !mutated_ext && !st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck) {
        /* Every op already ran in the warm-up, so this failure is specific to the capture
         * (e.g. an op that refuses to be recorded): rerun the request eagerly instead of
         * failing it. The inputs are untouched and nothing was donated yet. */
        capture_attempted = false;
        memset(reg_h, 0, (size_t)pl->n_ops * sizeof(uint64_t));
        n_written = 0;
        failed_at = 0;
        goto plan_exec;
    }
    rt_plan_pool_trim(st, RT_POOL_EAGER_MAX); /* CR5-W1 */
    if (mutated_ext || st->poisoned) {
        st->poisoned = true;
        R_FAIL(failed_at, "ERR_SESSION_POISONED", errbuf[0] ? errbuf : "plan failure");
    } else {
        R_FAIL(failed_at, errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
    }
#undef FREE_H
#undef R_FAIL
}

#endif /* ALIEN_ML_RT_PLAN_H */
