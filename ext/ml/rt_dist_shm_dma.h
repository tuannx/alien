#ifndef ALIEN_ML_RT_DIST_SHM_DMA_H
#define ALIEN_ML_RT_DIST_SHM_DMA_H

/* rt_dist_shm_dma.h -- Full-Duplex Host-SHM DMA Collectives for Multi-GPU PCIe Nodes.
 *
 * Provides non-blocking, zero-SM-contention PCIe DMA + AVX-512 collective verbs on
 * single-node multi-GPU hosts (W in 2..8):
 *   1. FSDP8 Full-Duplex DMA Collectives (AG on H2D + RS on D2H run simultaneously):
 *        SHM_DMA_AG_ASYNC <pg> <in_h> <out_h> <wait_eid> <done_eid>
 *        SHM_DMA_RS_ASYNC <pg> <in_h> <out_h> <wait_eid> <done_eid>
 *        SHM_DMA_SYNC <pg>
 *      - AG pipelines 1/W D2H + (W-1)/W H2D + 1/W local D2D on dedicated copy streams
 *        with zero CPU threads and zero SM usage.
 *      - RS pipelines D2H into NUMA-local SHM, reduces all W shards in deterministic rank
 *        order 0..W-1 in FP32 with AVX-512 (single BF16 rounding), and H2Ds the 1/W BF16/F32
 *        reduced shard straight to `out` (zero GPU kernel launches, balanced full-duplex
 *        D2H/H2D when overlapped with next-step AG).
 *   2. Direct Host-SHM Context-Parallel KV Broadcast & dK/dV Reduction (Zig-Zag CP=2..8):
 *        SHM_CP_PREPARE <pg> <kv_bytes> <dkv_bytes>
 *        SHM_CP_KV_PUT <pg> <slot> <wait_eid> <done_eid> <n> <h0> ...
 *        SHM_CP_KV_GET <pg> <src> <slot> <wait_eid> <done_eid> <n> <h0> ...
 *        SHM_CP_KV_DONE <pg> <slot>
 *        SHM_CP_DKV_START <pg> <n_steps> <unit_elems>
 *        SHM_CP_DKV_PUT <pg> <dst> <step> <wait_eid> <done_eid> <n> <h0> ...
 *        SHM_CP_DKV_GET <pg> <wait_eid> <done_eid> <n> <h0> ...
 *      - Eliminates (W-1)-hop ring KV forwarding (1x D2H instead of 7x) and skips unused
 *        k1/v1 and dk1/dv1 transfers on causal j < r pairs, exploiting the step bijection
 *        dst = (r - step + W) % W for deterministic, double-buffered AVX-512 dK/dV reduction.
 *
 * Hardware-queue invariant (CUDA_DEVICE_MAX_CONNECTIONS):
 *   The six dedicated NON_BLOCKING copy streams (s_ag_up, s_ag_dn, s_rs_up, s_rs_dn, s_cp_up,
 *   s_cp_dn) issue cross-stream cuStreamWaitValue64 / cuStreamWriteValue64 pairs across ranks.
 *   That requires >= 2 independent hardware work queues; if CUDA_DEVICE_MAX_CONNECTIONS is
 *   explicitly set to <= 1 (forcing all streams onto one hardware queue), rt_dma_setup marks
 *   the channel unavailable so every collective falls back cleanly to NCCL with zero deadlock.
 *
 * Every collective falls back cleanly to NCCL when the SHM DMA channel is unavailable.
 * Included from alien_ml_rt.c after rt_cuda_fsdp_overlap.h. */

#include <sys/mman.h>
#if defined(__linux__)
#include <sys/syscall.h>
#endif
#include <fcntl.h>
#include <sched.h>
#if defined(__x86_64__) && (defined(__AVX512F__) || defined(__AVX2__))
#include <immintrin.h>
#endif

#define RT_DMA_MAX_W 8
#define RT_DMA_AG_DEPTH 4u
#define RT_DMA_AG_CHUNK (4u << 20)
#define RT_DMA_RS_DEPTH 8u
#define RT_DMA_RS_CHUNK (1u << 20)
#define RT_DMA_RS_MAX_JOBS 512u
#define RT_DMA_CP_MAX_JOBS 32u
#define RT_DMA_HELPERS 3
#define RT_DMA_CTL_BYTES 8192u
#define RT_DMA_REC_BYTES 256u
#define RT_DMA_MAGIC 0x31414D44u /* "DMA1" */
#define RT_DMA_CP_MAGIC 0x32414D44u /* "DMA2" */

enum { RT_DMA_NONE = 0, RT_DMA_READY = 1, RT_DMA_FAILED = 2 };

/* Shared control page layout (8 KiB, cache-line separated per rank). */
typedef struct {
    volatile uint64_t ag_up[8];         /* 0..63 */
    volatile uint64_t ag_dn[8];         /* 64..127 */
    volatile uint64_t rs_up[8];         /* 128..191 */
    volatile uint64_t rs_red[8];        /* 192..255 */
    volatile uint64_t rs_dn[8];         /* 256..319 */
    volatile uint64_t rs_go_up[8];      /* 320..383 */
    volatile uint64_t rs_go_dn[8];      /* 384..447 */
    volatile uint64_t cp_kv_up[2][8];   /* 448..575 */
    volatile uint64_t cp_kv_dn[2][8];   /* 576..703 */
    volatile uint64_t cp_dkv_up[2][8];  /* 704..831 */
    volatile uint64_t cp_dkv_dn[2][8];  /* 832..959 */
    volatile uint64_t cp_dkv_rdy[8];    /* 960..1023 */
    volatile uint64_t cp_dkv_get_dn[8]; /* 1024..1087 */
    uint8_t pad[RT_DMA_CTL_BYTES - 1088];
} RtDmaCtl;
_Static_assert(sizeof(RtDmaCtl) == RT_DMA_CTL_BYTES, "RtDmaCtl size");

typedef struct {
    uint32_t magic;
    int32_t rank;
    uint32_t ok;
    uint32_t phase;
    uint64_t aux0, aux1;
    char shm_name[64];
    uint8_t pad[RT_DMA_REC_BYTES - 96];
} RtDmaRec;
_Static_assert(sizeof(RtDmaRec) == RT_DMA_REC_BYTES && offsetof(RtDmaRec, magic) == 0 &&
               offsetof(RtDmaRec, rank) == 4 && offsetof(RtDmaRec, ok) == 8 &&
               offsetof(RtDmaRec, phase) == 12 && offsetof(RtDmaRec, aux0) == 16 &&
               offsetof(RtDmaRec, aux1) == 24 && offsetof(RtDmaRec, shm_name) == 32, "RtDmaRec layout");

/* Pinned flat structs matching ext/ml/kernels/rt_dist_shm_dma_leaves.aln. */
typedef struct { int64_t ag_off, ag_len, rs_in_off, rs_in_len, rs_out_off, rs_out_len, ar_ooff, ar_olen; } DmaSetupRanges;
typedef struct { int64_t w, kind, dtype, op_code, ptr_or, in_bytes, out_bytes, cfg_has_min, cfg_min_bytes; } DmaCollPlanIn;
typedef struct { int64_t w, in_dt, w_dt, out_dt, res_dt, rows, cols, in_bytes, align_mask; } DmaRmsCheckIn;
_Static_assert(sizeof(DmaSetupRanges) == 64 && sizeof(DmaCollPlanIn) == 72 && sizeof(DmaRmsCheckIn) == 72, "Dma plan sizes");

#ifndef ALIEN_ML_HAVE_W2H_LEAVES
#error "rt_dist_shm_dma.h requires -DALIEN_ML_HAVE_W2H_LEAVES and rt_dist_shm_dma_leaves.o"
#endif
extern int64_t dma_as_offset(int64_t kind, int64_t a, int64_t b, int64_t c, int64_t d);
extern int64_t dma_as_validate_ag_rs(int64_t kind, int64_t w, int64_t in_n, int64_t out_n, int64_t alias);
extern int64_t dma_as_validate_ar_slice(int64_t in_n, int64_t out_n, int64_t has_slice, int64_t off, int64_t snum);
extern int64_t dma_as_cp_prepare_plan(int64_t w, int64_t kv_b, int64_t dkv_b, uint8_t *out, int64_t on);
extern int64_t dma_as_shm_name_ok(const uint8_t *nm, int64_t nn, const uint8_t *pfx, int64_t pn);
extern int64_t dma_as_parse_boot_id(const uint8_t *buf, int64_t bn, uint8_t *out, int64_t on);
extern int64_t dma_as_parse_env_u64(const uint8_t *s, int64_t sn, int64_t lo, int64_t hi, uint8_t *out, int64_t on);
extern int64_t dma_as_ar_chunk(int64_t bytes);
extern int64_t dma_as_cap_chunk_bytes(int64_t cfg_cb, int64_t xfer_b, int64_t max_ch);
extern int64_t dma_as_cap_zc_nctas(int64_t cfg_ctas, int64_t xfer_b);
extern int64_t dma_as_pool_part_range(int64_t tot, int64_t part, int64_t parts, uint8_t *out, int64_t on);
extern int64_t dma_as_ar_slice_range(int64_t len, int64_t rank, int64_t w, uint8_t *out, int64_t on);
extern int64_t dma_as_setup_ranges(int64_t w, int64_t rank, uint8_t *out, int64_t on);
extern int64_t dma_as_recs_ok(const uint8_t *all, int64_t an, int64_t w, int64_t magic, int64_t phase);
extern int64_t dma_as_cp_recs_ok(const uint8_t *all, int64_t an, int64_t w, int64_t kv_st, int64_t dkv_st);
extern int64_t dma_as_cap_recs_ok(const uint8_t *all, int64_t an, int64_t w, int64_t magic, int64_t phase);
extern int64_t dma_as_cap_phase1_ok(const uint8_t *all, int64_t an, int64_t w);
extern int64_t dma_as_cap_coll_route(const uint8_t *in, int64_t inn);
extern int64_t dma_as_cap_rmsnorm_ok(const uint8_t *in, int64_t inn);

#ifndef ALIEN_ML_HAVE_W8C_DIST_LEAVES
#error "ext/ml/rt_dist_shm_dma.h requires -DALIEN_ML_HAVE_W8C_DIST_LEAVES and rt_w8c_dist_leaves_{a,b,c}.o"
#endif

typedef struct { int64_t verb_id, pg_id, a0, a1, a2, a3, a4, a5, a6, a7, h0, h1, h2, h3; } W8cDmaCmd;
typedef struct { int64_t g, slot, off, clen, prev, has_prev, nch, pad0; } W8cDmaAgChunk;
typedef struct { int64_t nch, bytes, byte_off, use_dma, is_full_slice, tmo_ms, dev_go_up, dev_up, dev_go_dn, dev_dn; } W8cDmaRsPlan;
typedef struct { int64_t g, slot, off, clen, b0, n_elems, wait_all_dn, pad0; } W8cDmaRsStep;
typedef struct { int64_t op_kind, rank, w, stride, cur_gen, arg0, arg1, n, kv_st, dkv_st; } W8cDmaCpIn;
typedef struct { int64_t next_gen, wait_ctl_off, sig_ctl_off, wait_val, sig_val, need_wait, wait_all_peers, shm_rank, n, ctl_slot, o[4], l[4]; } W8cDmaCpPlan;
typedef struct { int64_t want, slot, sender, do_second, ctl_up_off, ctl_dn_off; } W8cDmaCpWork;
typedef struct { int64_t cap_off, single_hw_q, force, pci_bdf, eligible, pad0; } W8cDmaCapPciOut;
typedef struct { int64_t rank, phase, ok, elig_force_ctas, boot_lo, boot_hi, uuid_lo, uuid_hi, pci_bdf, chunk_kb, min_bytes, pad0; } W8cDmaCapRecIn;
typedef struct { int64_t g_gen, c_state, c_gen, flags; } W8cDmaCapGEnt;
typedef struct { int64_t mode, rank, w, k, ch, max_sub, total_b, in_ptr, out_ptr, dev_stage; } W8cDmaCapStepIn;
typedef struct { int64_t slot, off, clen, n_steps, peer0, pad0, pad1, pad2, pr[8], u[8], d[8]; } W8cDmaCapStepOut;
typedef struct { int64_t nv, blocks, threads, tmo_ns, seq_off, pad0; } W8cDmaCapGridOut;

typedef struct {
    uint64_t g0;
    uint64_t n_chunks;
    size_t sh_bytes;
    size_t chunk_bytes;
    int ar_mode; /* 0 = RS avg, 1 = AR sum, 2 = AR mean */
    bool bf16;
    uint64_t timeout_ms;
} RtDmaRsJob;

typedef struct {
    uint64_t gen;
    int n_steps;
    size_t unit_elems; /* f32 elements per single dK/dV tensor */
    uint64_t base_step_seq;
    uint64_t timeout_ms;
} RtDmaCpJob;

_Static_assert(sizeof(W8cDmaCmd) == 112 && offsetof(W8cDmaCmd, verb_id) == 0 && offsetof(W8cDmaCmd, pg_id) == 8 &&
               offsetof(W8cDmaCmd, a0) == 16 && offsetof(W8cDmaCmd, a1) == 24 && offsetof(W8cDmaCmd, a2) == 32 &&
               offsetof(W8cDmaCmd, a3) == 40 && offsetof(W8cDmaCmd, a4) == 48 && offsetof(W8cDmaCmd, a5) == 56 &&
               offsetof(W8cDmaCmd, a6) == 64 && offsetof(W8cDmaCmd, a7) == 72 && offsetof(W8cDmaCmd, h0) == 80 &&
               offsetof(W8cDmaCmd, h1) == 88 && offsetof(W8cDmaCmd, h2) == 96 && offsetof(W8cDmaCmd, h3) == 104 &&
               sizeof(W8cDmaAgChunk) == 64 && offsetof(W8cDmaAgChunk, g) == 0 && offsetof(W8cDmaAgChunk, slot) == 8 &&
               offsetof(W8cDmaAgChunk, off) == 16 && offsetof(W8cDmaAgChunk, clen) == 24 &&
               offsetof(W8cDmaAgChunk, prev) == 32 && offsetof(W8cDmaAgChunk, has_prev) == 40 &&
               offsetof(W8cDmaAgChunk, nch) == 48 && offsetof(W8cDmaAgChunk, pad0) == 56 &&
               sizeof(W8cDmaRsPlan) == 80 && offsetof(W8cDmaRsPlan, nch) == 0 && offsetof(W8cDmaRsPlan, bytes) == 8 &&
               offsetof(W8cDmaRsPlan, byte_off) == 16 && offsetof(W8cDmaRsPlan, use_dma) == 24 &&
               offsetof(W8cDmaRsPlan, is_full_slice) == 32 && offsetof(W8cDmaRsPlan, tmo_ms) == 40 &&
               offsetof(W8cDmaRsPlan, dev_go_up) == 48 && offsetof(W8cDmaRsPlan, dev_up) == 56 &&
               offsetof(W8cDmaRsPlan, dev_go_dn) == 64 && offsetof(W8cDmaRsPlan, dev_dn) == 72 &&
               sizeof(W8cDmaRsStep) == 64 && offsetof(W8cDmaRsStep, g) == 0 && offsetof(W8cDmaRsStep, slot) == 8 &&
               offsetof(W8cDmaRsStep, off) == 16 && offsetof(W8cDmaRsStep, clen) == 24 &&
               offsetof(W8cDmaRsStep, b0) == 32 && offsetof(W8cDmaRsStep, n_elems) == 40 &&
               offsetof(W8cDmaRsStep, wait_all_dn) == 48 && offsetof(W8cDmaRsStep, pad0) == 56 &&
               sizeof(RtDmaRsJob) == 48 && offsetof(RtDmaRsJob, g0) == 0 && offsetof(RtDmaRsJob, n_chunks) == 8 &&
               offsetof(RtDmaRsJob, sh_bytes) == 16 && offsetof(RtDmaRsJob, chunk_bytes) == 24 &&
               offsetof(RtDmaRsJob, ar_mode) == 32 && offsetof(RtDmaRsJob, bf16) == 36 &&
               offsetof(RtDmaRsJob, timeout_ms) == 40 &&
               sizeof(RtDmaCpJob) == 40 && offsetof(RtDmaCpJob, gen) == 0 && offsetof(RtDmaCpJob, n_steps) == 8 &&
               offsetof(RtDmaCpJob, unit_elems) == 16 && offsetof(RtDmaCpJob, base_step_seq) == 24 &&
               offsetof(RtDmaCpJob, timeout_ms) == 32 &&
               sizeof(RtDmaRec) == 256 && offsetof(RtDmaRec, magic) == 0 && offsetof(RtDmaRec, rank) == 4 &&
               offsetof(RtDmaRec, ok) == 8 && offsetof(RtDmaRec, phase) == 12 &&
               offsetof(RtDmaRec, aux0) == 16 && offsetof(RtDmaRec, aux1) == 24 &&
               offsetof(RtDmaRec, shm_name) == 32 &&
               sizeof(W8cDmaCpIn) == 80 && offsetof(W8cDmaCpIn, op_kind) == 0 && offsetof(W8cDmaCpIn, rank) == 8 &&
               offsetof(W8cDmaCpIn, w) == 16 && offsetof(W8cDmaCpIn, stride) == 24 &&
               offsetof(W8cDmaCpIn, cur_gen) == 32 && offsetof(W8cDmaCpIn, arg0) == 40 &&
               offsetof(W8cDmaCpIn, arg1) == 48 && offsetof(W8cDmaCpIn, n) == 56 &&
               offsetof(W8cDmaCpIn, kv_st) == 64 && offsetof(W8cDmaCpIn, dkv_st) == 72 &&
               sizeof(W8cDmaCpPlan) == 144 && offsetof(W8cDmaCpPlan, next_gen) == 0 &&
               offsetof(W8cDmaCpPlan, wait_ctl_off) == 8 && offsetof(W8cDmaCpPlan, sig_ctl_off) == 16 &&
               offsetof(W8cDmaCpPlan, wait_val) == 24 && offsetof(W8cDmaCpPlan, sig_val) == 32 &&
               offsetof(W8cDmaCpPlan, need_wait) == 40 && offsetof(W8cDmaCpPlan, wait_all_peers) == 48 &&
               offsetof(W8cDmaCpPlan, shm_rank) == 56 && offsetof(W8cDmaCpPlan, n) == 64 &&
               offsetof(W8cDmaCpPlan, ctl_slot) == 72 && offsetof(W8cDmaCpPlan, o) == 80 &&
               offsetof(W8cDmaCpPlan, l) == 112 &&
               sizeof(W8cDmaCpWork) == 48 && offsetof(W8cDmaCpWork, want) == 0 && offsetof(W8cDmaCpWork, slot) == 8 &&
               offsetof(W8cDmaCpWork, sender) == 16 && offsetof(W8cDmaCpWork, do_second) == 24 &&
               offsetof(W8cDmaCpWork, ctl_up_off) == 32 && offsetof(W8cDmaCpWork, ctl_dn_off) == 40 &&
               sizeof(W8cDmaCapPciOut) == 48 && offsetof(W8cDmaCapPciOut, cap_off) == 0 &&
               offsetof(W8cDmaCapPciOut, single_hw_q) == 8 && offsetof(W8cDmaCapPciOut, force) == 16 &&
               offsetof(W8cDmaCapPciOut, pci_bdf) == 24 && offsetof(W8cDmaCapPciOut, eligible) == 32 &&
               offsetof(W8cDmaCapPciOut, pad0) == 40 &&
               sizeof(W8cDmaCapRecIn) == 96 && offsetof(W8cDmaCapRecIn, rank) == 0 &&
               offsetof(W8cDmaCapRecIn, phase) == 8 && offsetof(W8cDmaCapRecIn, ok) == 16 &&
               offsetof(W8cDmaCapRecIn, elig_force_ctas) == 24 && offsetof(W8cDmaCapRecIn, boot_lo) == 32 &&
               offsetof(W8cDmaCapRecIn, boot_hi) == 40 && offsetof(W8cDmaCapRecIn, uuid_lo) == 48 &&
               offsetof(W8cDmaCapRecIn, uuid_hi) == 56 && offsetof(W8cDmaCapRecIn, pci_bdf) == 64 &&
               offsetof(W8cDmaCapRecIn, chunk_kb) == 72 && offsetof(W8cDmaCapRecIn, min_bytes) == 80 &&
               offsetof(W8cDmaCapRecIn, pad0) == 88 &&
               sizeof(W8cDmaCapGEnt) == 32 && offsetof(W8cDmaCapGEnt, g_gen) == 0 &&
               offsetof(W8cDmaCapGEnt, c_state) == 8 && offsetof(W8cDmaCapGEnt, c_gen) == 16 &&
               offsetof(W8cDmaCapGEnt, flags) == 24 &&
               sizeof(W8cDmaCapStepIn) == 80 && offsetof(W8cDmaCapStepIn, mode) == 0 &&
               offsetof(W8cDmaCapStepIn, rank) == 8 && offsetof(W8cDmaCapStepIn, w) == 16 &&
               offsetof(W8cDmaCapStepIn, k) == 24 && offsetof(W8cDmaCapStepIn, ch) == 32 &&
               offsetof(W8cDmaCapStepIn, max_sub) == 40 && offsetof(W8cDmaCapStepIn, total_b) == 48 &&
               offsetof(W8cDmaCapStepIn, in_ptr) == 56 && offsetof(W8cDmaCapStepIn, out_ptr) == 64 &&
               offsetof(W8cDmaCapStepIn, dev_stage) == 72 &&
               sizeof(W8cDmaCapStepOut) == 256 && offsetof(W8cDmaCapStepOut, slot) == 0 &&
               offsetof(W8cDmaCapStepOut, off) == 8 && offsetof(W8cDmaCapStepOut, clen) == 16 &&
               offsetof(W8cDmaCapStepOut, n_steps) == 24 && offsetof(W8cDmaCapStepOut, peer0) == 32 &&
               offsetof(W8cDmaCapStepOut, pr) == 64 && offsetof(W8cDmaCapStepOut, u) == 128 &&
               offsetof(W8cDmaCapStepOut, d) == 192 &&
               sizeof(W8cDmaCapGridOut) == 48 && offsetof(W8cDmaCapGridOut, nv) == 0 &&
               offsetof(W8cDmaCapGridOut, blocks) == 8 && offsetof(W8cDmaCapGridOut, threads) == 16 &&
               offsetof(W8cDmaCapGridOut, tmo_ns) == 24 && offsetof(W8cDmaCapGridOut, seq_off) == 32 &&
               offsetof(W8cDmaCapGridOut, pad0) == 40 &&
               offsetof(RtDmaCtl, ag_up) == 0 && offsetof(RtDmaCtl, ag_dn) == 64 &&
               offsetof(RtDmaCtl, rs_up) == 128 && offsetof(RtDmaCtl, rs_red) == 192 &&
               offsetof(RtDmaCtl, rs_dn) == 256 && offsetof(RtDmaCtl, rs_go_up) == 320 &&
               offsetof(RtDmaCtl, rs_go_dn) == 384 && offsetof(RtDmaCtl, cp_kv_up) == 448 &&
               offsetof(RtDmaCtl, cp_kv_dn) == 576 && offsetof(RtDmaCtl, cp_dkv_up) == 704 &&
               offsetof(RtDmaCtl, cp_dkv_dn) == 832 && offsetof(RtDmaCtl, cp_dkv_rdy) == 960 &&
               offsetof(RtDmaCtl, cp_dkv_get_dn) == 1024 &&
               RT_DMA_NONE == 0 && RT_DMA_READY == 1 && RT_DMA_FAILED == 2 &&
               RT_DMA_MAX_W == 8 && RT_DMA_AG_DEPTH == 4u && RT_DMA_RS_DEPTH == 8u &&
               RT_DMA_AG_CHUNK == (1u << 22) && RT_DMA_RS_CHUNK == (1u << 20) &&
               RT_DMA_CTL_BYTES == 8192u && RT_DMA_REC_BYTES == 256u,
               "W8C SHM DMA ABI layouts and constants must match rt_w8c_dist_leaves_a.aln");

extern int64_t w8c_dma_parse_verb(const uint8_t *v, int64_t vn, const uint8_t *b, int64_t bn, const uint8_t *sp, int64_t spn, int64_t nt, uint8_t *out, int64_t on);
extern int64_t w8c_dma_ag_chunk_plan(int64_t g0, int64_t k, int64_t sh_b, int64_t rank_w, uint8_t *out, int64_t on);
extern int64_t w8c_dma_rs_ar_plan(int64_t flags, int64_t elem_off, int64_t slice_numel, int64_t chsz, int64_t pg_tmo_ms, uint8_t *out, int64_t on);
extern int64_t w8c_dma_rs_job_init(uint8_t *job, int64_t jn, int64_t g0, int64_t nch, int64_t sh_b, int64_t chsz, int64_t mode_bf16_tmo);
extern int64_t w8c_dma_rs_chunk_step(int64_t g0, int64_t k, int64_t sh_b, int64_t chsz, int64_t flags, int64_t ar_b0_b1, uint8_t *out, int64_t on);
extern int64_t w8c_dma_cp_plan_op(const uint8_t *in, int64_t inn, const uint8_t *lens, int64_t ln, uint8_t *out, int64_t on);
extern int64_t w8c_dma_cp_dkv_job_init(int64_t w_ns_tmo, int64_t unit_elems, int64_t dkv_stride, int64_t cur_gen, int64_t base_seq, uint8_t *job, int64_t jn);
extern int64_t w8c_dma_cp_worker_step(int64_t base_seq, int64_t rk_w_s, int64_t kv_st, int64_t dkv_st, uint8_t *out, int64_t on);
extern int64_t w8c_dma_rec_init(uint8_t *rec, int64_t rn, int64_t m_r_p_ok, int64_t aux0, int64_t aux1, const uint8_t *nm, int64_t nn);
extern int64_t w8c_dma_cap_pci_env(const uint8_t *b, int64_t bn, const uint8_t *sp, int64_t spn, const uint8_t *pci, int64_t pn, int64_t extra_ok, uint8_t *out, int64_t on);
extern int64_t w8c_dma_cap_rec_init(uint8_t *rec, int64_t rn, const uint8_t *in, int64_t inn, const uint8_t *nm, int64_t nn);
extern int64_t w8c_dma_cap_match_p2p(const uint8_t *all, int64_t an, const uint8_t *devs, int64_t dn, int64_t wr_nf);
extern int64_t w8c_dma_cap_graph_check(const uint8_t *ents, int64_t en, int64_t mask);
extern int64_t w8c_dma_cap_entry_route(int64_t c_state, int64_t c_gen, int64_t close_gen, int64_t flags);
extern int64_t w8c_dma_cap_emit_step(const uint8_t *in, int64_t inn, uint8_t *out, int64_t on);
extern int64_t w8c_dma_cap_grid_plan(int64_t k_w, int64_t bytes, int64_t rows, int64_t pg_tmo_ms, uint8_t *out, int64_t on);

typedef struct {
    int mode; /* 0 = reduce_all (with scale), 1 = acc_f32 */
    const uint8_t *srcs[RT_DMA_MAX_W];
    int W;
    uint8_t *dst;
    const float *fsrc;
    float *fdst;
    size_t n_elems;
    float scale;
    bool bf16;
    bool overwrite;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    atomic_uint_fast64_t gen;
    atomic_int done;
    atomic_int sleeping;
    atomic_int stop;
    int n_help;
    bool started;
    int node;
    pthread_t tid[RT_DMA_HELPERS];
} RtDmaPool;

typedef struct {
    bool started;
    pthread_t thr;
    pthread_mutex_t mu;
    pthread_cond_t cv, space_cv, idle_cv;
    atomic_bool stop;
    uint32_t head, tail, inflight;
    RtDmaPool pool;
} RtDmaQueue;

typedef struct {
    int state;
    uint64_t gen;
    int W, rank, node;
    RtState *st;
    /* Main FSDP AG/RS SHM channel */
    char shm_name[64];
    uint8_t *map;
    size_t bytes;
    bool reg, linked;
    CUdeviceptr dev;
    /* Dedicated copy streams */
    CUstream s_ag_up, s_ag_dn;
    CUstream s_rs_up, s_rs_dn;
    CUstream s_cp_up, s_cp_dn;
    CUdeviceptr scratch;
    void *stage;
    /* Counters & RS worker queue */
    uint64_t ag_gseq, rs_gseq;
    uint64_t rs_slot_last[RT_DMA_RS_DEPTH];
    bool rs_slot_ar[RT_DMA_RS_DEPTH];
    atomic_bool ag_fault;
    atomic_bool rs_fault;
    RtDmaQueue rsq;
    RtDmaRsJob rs_q[RT_DMA_RS_MAX_JOBS];
    /* Optional Direct Context-Parallel KV/dKV SHM segment */
    int cp_state;
    char cp_shm_name[64];
    uint8_t *cp_map;
    size_t cp_bytes;
    size_t cp_kv_stride;  /* max bytes for 4 KV tensors per rank, 4 KiB aligned */
    size_t cp_dkv_stride; /* max bytes for 4 FP32 dKV tensors per rank, 4 KiB aligned */
    bool cp_reg, cp_linked;
    uint64_t cp_kv_gen[2];
    uint64_t cp_dkv_seq;      /* global incoming dKV step counter (1-based) */
    uint64_t cp_dkv_job_gen;  /* completed dKV accumulation generation */
    atomic_bool cp_fault;
    RtDmaQueue cpq;
    RtDmaCpJob cp_q[RT_DMA_CP_MAX_JOBS];
} RtDmaChan;

static RtDmaChan g_dma[RT_MAX_DIST_GROUPS];

/* -------------------------------------------------------------------------
 * Offset Helpers & SIMD Reduction Kernels
 * ------------------------------------------------------------------------- */

static inline RtDmaCtl *rt_dma_ctl(RtDmaChan *c) { return (RtDmaCtl *)c->map; }

static inline size_t rt_dma_ag_off(int r, uint64_t slot) { return (size_t)dma_as_offset(0, r, (int64_t)slot, 0, 0); }
static inline size_t rt_dma_rs_in_base(const RtDmaChan *c) { return (size_t)dma_as_offset(1, c->W, 0, 0, 0); }
static inline size_t rt_dma_rs_in_off(const RtDmaChan *c, int o, int wr, uint64_t sl) { return (size_t)dma_as_offset(2, c->W, o, wr, (int64_t)sl); }
static inline size_t rt_dma_rs_out_off(const RtDmaChan *c, int o, uint64_t sl) { return (size_t)dma_as_offset(3, c->W, o, (int64_t)sl, 0); }
static inline size_t rt_dma_ar_out_off(const RtDmaChan *c, uint64_t sl) { return (size_t)dma_as_offset(4, c->W, (int64_t)sl, 0, 0); }
static inline size_t rt_dma_total_bytes(int W) { return (size_t)dma_as_offset(5, W, 0, 0, 0); }
static inline size_t rt_dma_cp_kv_off(const RtDmaChan *c, int r, int sl) { return (size_t)dma_as_offset(6, (int64_t)c->cp_kv_stride, r, sl, 0); }
static inline size_t rt_dma_cp_dkv_in_off(const RtDmaChan *c, int dst, int sl) {
    return (size_t)dma_as_offset(7, c->W, (int64_t)c->cp_kv_stride, (int64_t)c->cp_dkv_stride, (int64_t)dst | ((int64_t)sl << 16));
}
static inline size_t rt_dma_cp_dkv_acc_off(const RtDmaChan *c, int o) { return (size_t)dma_as_offset(8, c->W, (int64_t)c->cp_kv_stride, (int64_t)c->cp_dkv_stride, o); }

/* Reduces W BF16 or F32 buffers in rank order 0..W-1 in FP32, scales by scale (1.0 = sum, 1/W = mean),
 * and writes exact dtype to dst (reuses rt_hr_reduce_bufs from rt_dist_hostred.h). */
static void rt_dma_reduce_all(const uint8_t *const *srcs, int W, uint8_t *dst, size_t n_elems, bool bf16, float scale) {
    rt_hr_reduce_bufs(srcs, W, dst, n_elems, bf16, scale);
}

/* Accumulates FP32 src into FP32 dst (dst[i] += src[i], or dst[i] = src[i] when overwrite is true). */
static void rt_dma_acc_f32(float *dst, const float *src, size_t n_elems, bool overwrite) {
    if (overwrite) {
        memcpy(dst, src, n_elems * sizeof(float));
        return;
    }
    size_t i = 0;
#if defined(__x86_64__) && defined(__AVX512F__)
    for (; i + 16u <= n_elems; i += 16u) {
        __m512 a = _mm512_loadu_ps(dst + i);
        __m512 b = _mm512_loadu_ps(src + i);
        _mm512_storeu_ps(dst + i, _mm512_add_ps(a, b));
    }
#elif defined(__x86_64__) && defined(__AVX2__)
    for (; i + 8u <= n_elems; i += 8u) {
        __m256 a = _mm256_loadu_ps(dst + i);
        __m256 b = _mm256_loadu_ps(src + i);
        _mm256_storeu_ps(dst + i, _mm256_add_ps(a, b));
    }
#endif
    for (; i < n_elems; ++i) dst[i] += src[i];
}

/* Spins on a volatile uint64_t until *p >= want, bounded by deadline_ns and responsive to stop/fault flags. */
static bool rt_dma_wait_u64(volatile uint64_t *p, uint64_t want, uint64_t deadline_ns,
                            const atomic_bool *stop_flag, const atomic_bool *fault_flag) {
    return rt_hr_spin_until_ex(p, want, deadline_ns, stop_flag, fault_flag);
}

/* Validates a POSIX SHM object name received from rank 0 ("<prefix><safe chars>", no extra slash or traversal). */
static bool rt_dma_shm_name_ok(const char *name, const char *prefix) {
    if (!name || !prefix) return false;
    return dma_as_shm_name_ok((const uint8_t *)name, (int64_t)strlen(name), (const uint8_t *)prefix, (int64_t)strlen(prefix)) != 0;
}

/* Opens an existing SHM object strictly without following symlinks and verifies prefix, regular file, UID, mode 0600, and size. */
static inline int rt_dma_shm_open_verified(const char *name, const char *prefix, size_t expected_bytes) {
    if (!rt_dma_shm_name_ok(name, prefix)) return -1;
    return rt_dist_shm_open_verified(name, expected_bytes, 0);
}

/* Creates a sized POSIX SHM object with "/alien-" prefix validation and optional pre-allocated header prefix. */
static inline bool rt_dma_shm_create_sized(const char *name, size_t bytes, size_t prealloc_head, bool *linked_out) {
    *linked_out = false;
    if (!rt_dma_shm_name_ok(name, "/alien-")) return false;
    return rt_dist_shm_create_sized(name, bytes, prealloc_head, linked_out, NULL);
}

/* -------------------------------------------------------------------------
 * Per-Worker Cleanly-Joined AVX-512 Helper Pool (zero detached threads)
 * ------------------------------------------------------------------------- */

static void rt_dma_pool_exec_part(const RtDmaPool *p, int part) {
    uint64_t rng[2] = {0, 0};
    if (dma_as_pool_part_range((int64_t)p->n_elems, (int64_t)part, (int64_t)(p->n_help + 1), (uint8_t *)rng, 16) <= 0) return;
    size_t lo = (size_t)rng[0], hi = (size_t)rng[1];
    if (p->mode == 0) {
        size_t esz = p->bf16 ? 2u : 4u;
        const uint8_t *ps[RT_DMA_MAX_W];
        for (int q = 0; q < p->W; ++q) ps[q] = p->srcs[q] + lo * esz;
        rt_dma_reduce_all(ps, p->W, p->dst + lo * esz, hi - lo, p->bf16, p->scale);
    } else {
        rt_dma_acc_f32(p->fdst + lo, p->fsrc + lo, hi - lo, p->overwrite);
    }
}

typedef struct { RtDmaPool *p; int idx; } RtDmaHelpArg;

static void *rt_dma_pool_worker(void *arg) {
    RtDmaHelpArg *ha = (RtDmaHelpArg *)arg;
    RtDmaPool *p = ha->p;
    int me = ha->idx;
    free(ha);
    if (p->node >= 0) rt_hr_numa_place(NULL, 0, p->node);
    uint_fast64_t seen = 0;
    while (rt_hr_pool_wait_gen(&p->mu, &p->cv, &p->stop, NULL, &p->sleeping, &p->gen, &seen)) {
        rt_dma_pool_exec_part(p, me + 1);
        atomic_fetch_add_explicit(&p->done, 1, memory_order_release);
    }
    return NULL;
}

static void rt_dma_pool_init(RtDmaPool *p, int node) {
    memset(p, 0, sizeof(*p));
    p->node = node;
    pthread_mutex_init(&p->mu, NULL);
    pthread_cond_init(&p->cv, NULL);
    for (int i = 0; i < RT_DMA_HELPERS; ++i) {
        RtDmaHelpArg *ha = (RtDmaHelpArg *)malloc(sizeof(*ha));
        if (!ha) break;
        ha->p = p;
        ha->idx = i;
        if (pthread_create(&p->tid[i], NULL, rt_dma_pool_worker, ha) != 0) {
            free(ha);
            break;
        }
        p->n_help = i + 1;
    }
    p->started = true;
}

static void rt_dma_pool_destroy(RtDmaPool *p) {
    if (!p->started) return;
    pthread_mutex_lock(&p->mu);
    atomic_store_explicit(&p->stop, 1, memory_order_seq_cst);
    pthread_cond_broadcast(&p->cv);
    pthread_mutex_unlock(&p->mu);
    for (int i = 0; i < p->n_help; ++i) pthread_join(p->tid[i], NULL);
    pthread_mutex_destroy(&p->mu);
    pthread_cond_destroy(&p->cv);
    p->started = false;
    p->n_help = 0;
}

static void rt_dma_pool_run(RtDmaPool *p, bool fast_wake) {
    atomic_store_explicit(&p->done, 0, memory_order_relaxed);
    if (fast_wake) {
        atomic_fetch_add_explicit(&p->gen, 1, memory_order_seq_cst);
        if (atomic_load_explicit(&p->sleeping, memory_order_seq_cst) > 0) {
            pthread_mutex_lock(&p->mu);
            pthread_cond_broadcast(&p->cv);
            pthread_mutex_unlock(&p->mu);
        }
    } else {
        pthread_mutex_lock(&p->mu);
        atomic_fetch_add_explicit(&p->gen, 1, memory_order_release);
        pthread_cond_broadcast(&p->cv);
        pthread_mutex_unlock(&p->mu);
    }
    rt_dma_pool_exec_part(p, 0);
    while (atomic_load_explicit(&p->done, memory_order_acquire) < p->n_help) rt_cpu_relax();
}

static void rt_dma_pool_reduce(RtDmaPool *p, const uint8_t *const *srcs, int W, uint8_t *dst, size_t n_elems,
                               bool bf16, float scale) {
    if (W <= 0 || W > RT_DMA_MAX_W) return;
    if (!p->started || p->n_help == 0 || n_elems < 16384u) {
        rt_dma_reduce_all(srcs, W, dst, n_elems, bf16, scale);
        return;
    }
    p->mode = 0;
    for (int q = 0; q < W; ++q) p->srcs[q] = srcs[q];
    p->W = W;
    p->dst = dst;
    p->n_elems = n_elems;
    p->scale = scale;
    p->bf16 = bf16;
    rt_dma_pool_run(p, true);
}

static void rt_dma_pool_acc(RtDmaPool *p, float *dst, const float *src, size_t n_elems, bool overwrite) {
    if (!p->started || p->n_help == 0 || n_elems < 65536u) {
        rt_dma_acc_f32(dst, src, n_elems, overwrite);
        return;
    }
    p->mode = 1;
    p->fdst = dst;
    p->fsrc = src;
    p->n_elems = n_elems;
    p->overwrite = overwrite;
    rt_dma_pool_run(p, false);
}

/* -------------------------------------------------------------------------
 * Collective Setup Helpers
 * ------------------------------------------------------------------------- */

static bool rt_dma_allgather_rec(RtState *st, RtDistGroup *pg, RtDmaChan *c, const RtDmaRec *rec,
                                 char *errcode, char *errbuf, size_t errsz) {
    return rt_dist_nccl_ag_rec(st, pg, c->scratch, c->stage, 0, RT_DMA_REC_BYTES * (size_t)(pg->world_size + 1),
                               RT_DMA_REC_BYTES, rec, false, "SHM DMA setup", errcode, errbuf, errsz);
}

static bool rt_dma_all_ok(const RtDmaChan *c, int W, uint32_t magic, uint32_t phase) {
    const uint8_t *all = (const uint8_t *)c->stage + RT_DMA_REC_BYTES * (size_t)(W + 1);
    return dma_as_recs_ok(all, (int64_t)((size_t)W * RT_DMA_REC_BYTES), (int64_t)W, (int64_t)magic, (int64_t)phase) != 0;
}

/* -------------------------------------------------------------------------
 * Background Workers: FSDP ReduceScatter & Direct CP dK/dV Reduction
 * ------------------------------------------------------------------------- */

/* Shared worker queue lifecycle & pop/done/push/drain helpers for RS and CP background threads. */
static bool rt_dma_q_start(RtDmaQueue *q, atomic_bool *fault, void *(*fn)(void *), RtDmaChan *c) {
    if (q->started) return true;
    pthread_mutex_init(&q->mu, NULL);
    pthread_cond_init(&q->cv, NULL);
    pthread_cond_init(&q->space_cv, NULL);
    pthread_cond_init(&q->idle_cv, NULL);
    atomic_store_explicit(&q->stop, false, memory_order_relaxed);
    atomic_store_explicit(fault, false, memory_order_relaxed);
    q->head = q->tail = q->inflight = 0;
    rt_dma_pool_init(&q->pool, c->node);
    if (pthread_create(&q->thr, NULL, fn, c) != 0) {
        rt_dma_pool_destroy(&q->pool);
        pthread_mutex_destroy(&q->mu);
        pthread_cond_destroy(&q->cv);
        pthread_cond_destroy(&q->space_cv);
        pthread_cond_destroy(&q->idle_cv);
        return false;
    }
    q->started = true;
    return true;
}

static void rt_dma_q_stop(RtDmaQueue *q) {
    if (q->started) {
        pthread_mutex_lock(&q->mu);
        atomic_store_explicit(&q->stop, true, memory_order_release);
        pthread_cond_broadcast(&q->cv);
        pthread_cond_broadcast(&q->space_cv);
        pthread_mutex_unlock(&q->mu);
        pthread_join(q->thr, NULL);
        pthread_mutex_destroy(&q->mu);
        pthread_cond_destroy(&q->cv);
        pthread_cond_destroy(&q->space_cv);
        pthread_cond_destroy(&q->idle_cv);
        q->started = false;
    }
    rt_dma_pool_destroy(&q->pool);
}

static void rt_dma_q_drain(RtDmaQueue *q) {
    if (!q->started) return;
    pthread_mutex_lock(&q->mu);
    while (q->inflight > 0 || q->head != q->tail) pthread_cond_wait(&q->idle_cv, &q->mu);
    pthread_mutex_unlock(&q->mu);
}

static bool rt_dma_q_pop(RtDmaQueue *q, uint32_t cap, void *arr, size_t elem_sz, void *out) {
    pthread_mutex_lock(&q->mu);
    while (!atomic_load_explicit(&q->stop, memory_order_acquire) && q->head == q->tail) {
        pthread_cond_wait(&q->cv, &q->mu);
    }
    if (atomic_load_explicit(&q->stop, memory_order_acquire)) {
        pthread_mutex_unlock(&q->mu);
        return false;
    }
    memcpy(out, (const uint8_t *)arr + (size_t)(q->head % cap) * elem_sz, elem_sz);
    q->head++;
    pthread_cond_signal(&q->space_cv);
    pthread_mutex_unlock(&q->mu);
    return true;
}

static void rt_dma_q_done(RtDmaQueue *q) {
    pthread_mutex_lock(&q->mu);
    if (q->inflight > 0) q->inflight--;
    if (q->inflight == 0 && q->head == q->tail) pthread_cond_broadcast(&q->idle_cv);
    pthread_mutex_unlock(&q->mu);
}

static bool rt_dma_q_wait_slot(RtDmaQueue *q, const atomic_bool *fault, uint32_t cap, RtDistGroup *pg, const char *verb,
                               char *errcode, char *errbuf, size_t errsz) {
    pthread_mutex_lock(&q->mu);
    while (!atomic_load_explicit(fault, memory_order_acquire) &&
           !atomic_load_explicit(&q->stop, memory_order_acquire) &&
           q->tail - q->head >= cap) {
        pthread_cond_wait(&q->space_cv, &q->mu);
    }
    if (atomic_load_explicit(fault, memory_order_acquire) ||
        atomic_load_explicit(&q->stop, memory_order_acquire)) {
        pthread_mutex_unlock(&q->mu);
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT", "%s: channel faulted while waiting for worker queue", verb);
    }
    return true;
}

static void rt_dma_q_commit(RtDmaQueue *q) {
    q->tail++;
    q->inflight++;
    pthread_cond_signal(&q->cv);
    pthread_mutex_unlock(&q->mu);
}

static void *rt_dma_rs_worker(void *arg) {
    RtDmaChan *c = (RtDmaChan *)arg;
    if (c->node >= 0) rt_hr_numa_place(NULL, 0, c->node);
    RtDmaCtl *ctl = rt_dma_ctl(c);
    RtDmaRsJob job;
    while (rt_dma_q_pop(&c->rsq, RT_DMA_RS_MAX_JOBS, c->rs_q, sizeof(job), &job)) {
        uint64_t deadline = (uint64_t)rt_fx_now_ns() + job.timeout_ms * 1000000ull;
        bool ok = !atomic_load_explicit(&c->rs_fault, memory_order_acquire);
        const size_t chsz = job.chunk_bytes > 0 ? job.chunk_bytes : RT_DMA_RS_CHUNK;
        for (uint64_t k = 0; ok && k < job.n_chunks; ++k) {
            uint64_t g = job.g0 + k;
            uint64_t slot = (g - 1u) % RT_DMA_RS_DEPTH;
            uint64_t prev = c->rs_slot_last[slot];
            bool prev_ar = c->rs_slot_ar[slot];
            size_t rem_b = job.sh_bytes - (size_t)k * chsz;
            size_t len_b = rem_b < chsz ? rem_b : chsz;
            uint64_t sl[2] = {0, 0};
            int64_t ar_b0_b1 = 0;
            if (job.ar_mode != 0 &&
                dma_as_ar_slice_range((int64_t)len_b, (int64_t)c->rank, (int64_t)c->W, (uint8_t *)sl, 16) > 0) {
                ar_b0_b1 = (int64_t)sl[0] | ((int64_t)sl[1] << 32);
            }
            int64_t fl = (int64_t)c->rank | ((int64_t)c->W << 8) | ((int64_t)job.ar_mode << 16) |
                         ((job.bf16 ? 1 : 0) << 24) | (INT64_C(1) << 25) | ((prev_ar ? 1 : 0) << 26);
            W8cDmaRsStep stp;
            if (w8c_dma_rs_chunk_step((int64_t)job.g0, (int64_t)k, (int64_t)job.sh_bytes, (int64_t)chsz,
                                      fl, ar_b0_b1, (uint8_t *)&stp, (int64_t)sizeof(stp)) != 0) {
                ok = false;
                break;
            }
            for (int q = 0; q < c->W && ok; ++q) {
                ok = rt_dma_wait_u64(&ctl->rs_up[q], (uint64_t)stp.g, deadline, &c->rsq.stop, &c->rs_fault);
            }
            if (ok && prev != UINT64_MAX) {
                if (stp.wait_all_dn) {
                    for (int q = 0; q < c->W && ok; ++q) {
                        ok = rt_dma_wait_u64(&ctl->rs_dn[q], prev, deadline, &c->rsq.stop, &c->rs_fault);
                    }
                } else {
                    ok = rt_dma_wait_u64(&ctl->rs_dn[c->rank], prev, deadline, &c->rsq.stop, &c->rs_fault);
                }
            }
            if (!ok) break;
            if (stp.n_elems > 0) {
                const uint8_t *srcs[RT_DMA_MAX_W];
                for (int q = 0; q < c->W; ++q) {
                    srcs[q] = (job.ar_mode == 0)
                        ? (c->map + rt_dma_rs_in_off(c, c->rank, q, (uint64_t)stp.slot))
                        : (c->map + rt_dma_rs_in_off(c, q, q, (uint64_t)stp.slot) + (size_t)stp.b0);
                }
                uint8_t *out_p = (job.ar_mode == 0)
                    ? (c->map + rt_dma_rs_out_off(c, c->rank, (uint64_t)stp.slot))
                    : (c->map + rt_dma_ar_out_off(c, (uint64_t)stp.slot) + (size_t)stp.b0);
                float scale = (job.ar_mode == 1) ? 1.0f : (1.0f / (float)c->W);
                rt_dma_pool_reduce(&c->rsq.pool, srcs, c->W, out_p, (size_t)stp.n_elems, job.bf16, scale);
            }
            c->rs_slot_last[stp.slot] = (uint64_t)stp.g;
            c->rs_slot_ar[stp.slot] = (job.ar_mode != 0);
            if (job.ar_mode == 0) __atomic_store_n(&ctl->rs_go_dn[c->rank], (uint64_t)stp.g, __ATOMIC_RELEASE);
            __atomic_store_n(&ctl->rs_red[c->rank], (uint64_t)stp.g, __ATOMIC_RELEASE);
            for (int q = 0; q < c->W && ok; ++q) {
                ok = rt_dma_wait_u64(&ctl->rs_red[q], (uint64_t)stp.g, deadline, &c->rsq.stop, &c->rs_fault);
            }
            if (!ok) break;
            if (job.ar_mode != 0) __atomic_store_n(&ctl->rs_go_dn[c->rank], (uint64_t)stp.g, __ATOMIC_RELEASE);
            __atomic_store_n(&ctl->rs_go_up[c->rank], (uint64_t)stp.g + RT_DMA_RS_DEPTH, __ATOMIC_RELEASE);
        }
        if (!ok) {
            atomic_store_explicit(&c->rs_fault, true, memory_order_release);
            __atomic_store_n(&ctl->rs_go_up[c->rank], UINT64_MAX / 2, __ATOMIC_RELEASE);
            __atomic_store_n(&ctl->rs_go_dn[c->rank], UINT64_MAX / 2, __ATOMIC_RELEASE);
        }
        rt_dma_q_done(&c->rsq);
    }
    return NULL;
}

static void *rt_dma_cp_worker(void *arg) {
    RtDmaChan *c = (RtDmaChan *)arg;
    if (c->node >= 0) rt_hr_numa_place(NULL, 0, c->node);
    RtDmaCtl *ctl = rt_dma_ctl(c);
    RtDmaCpJob job;
    while (rt_dma_q_pop(&c->cpq, RT_DMA_CP_MAX_JOBS, c->cp_q, sizeof(job), &job)) {
        uint64_t deadline = (uint64_t)rt_fx_now_ns() + job.timeout_ms * 1000000ull;
        bool ok = !atomic_load_explicit(&c->cp_fault, memory_order_acquire);
        /* Wait for previous layer's H2D download of cp_dkv_acc[rank] to finish before overwriting. */
        if (ok && job.gen > 1u) {
            ok = rt_dma_wait_u64(&ctl->cp_dkv_get_dn[c->rank], job.gen - 1u, deadline, &c->cpq.stop, &c->cp_fault);
        }
        float *acc = (float *)(c->cp_map + rt_dma_cp_dkv_acc_off(c, c->rank));
        bool have0 = false, have1 = false;
        const size_t u = job.unit_elems;
        for (int s = 1; ok && s <= job.n_steps; ++s) {
            W8cDmaCpWork wk;
            int64_t rws = (int64_t)c->rank | ((int64_t)c->W << 8) | ((int64_t)s << 16);
            if (w8c_dma_cp_worker_step((int64_t)job.base_step_seq, rws, (int64_t)c->cp_kv_stride,
                                       (int64_t)c->cp_dkv_stride, (uint8_t *)&wk, (int64_t)sizeof(wk)) != 0) {
                ok = false;
                break;
            }
            volatile uint64_t *up_p = (volatile uint64_t *)(c->map + (size_t)wk.ctl_up_off);
            volatile uint64_t *dn_p = (volatile uint64_t *)(c->map + (size_t)wk.ctl_dn_off);
            ok = rt_dma_wait_u64(up_p, (uint64_t)wk.want, deadline, &c->cpq.stop, &c->cp_fault);
            if (!ok) break;
            const float *in = (const float *)(c->cp_map + rt_dma_cp_dkv_in_off(c, c->rank, (int)wk.slot));
            /* Every sender != rank contributes dk0, dv0 (first 2*u f32 elements). */
            rt_dma_pool_acc(&c->cpq.pool, acc, in, 2u * u, !have0);
            have0 = true;
            /* Only senders with sender < rank contribute dk1, dv1 (next 2*u f32 elements). */
            if (wk.do_second) {
                rt_dma_pool_acc(&c->cpq.pool, acc + 2u * u, in + 2u * u, 2u * u, !have1);
                have1 = true;
            }
            __atomic_store_n(dn_p, (uint64_t)wk.want, __ATOMIC_RELEASE);
        }
        if (ok) {
            if (!have0) memset(acc, 0, 2u * u * sizeof(float));
            if (c->rank > 0 && !have1) memset(acc + 2u * u, 0, 2u * u * sizeof(float));
            __atomic_store_n(&ctl->cp_dkv_rdy[c->rank], job.gen, __ATOMIC_RELEASE);
        } else {
            atomic_store_explicit(&c->cp_fault, true, memory_order_release);
            __atomic_store_n(&ctl->cp_dkv_rdy[c->rank], UINT64_MAX / 2, __ATOMIC_RELEASE);
        }
        rt_dma_q_done(&c->cpq);
    }
    return NULL;
}

/* -------------------------------------------------------------------------
 * Channel Lifecycle & Teardown
 * ------------------------------------------------------------------------- */

static bool rt_dma_sync_streams(RtState *st, const CUstream *ss, int n) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->poisoned || !st->cu.cuStreamSynchronize) return true;
    bool ok = true;
    for (int i = 0; i < n; ++i) {
        if (ss[i] && st->cu.cuStreamSynchronize(ss[i]) != CUDA_SUCCESS) {
            st->poisoned = true;
            ok = false;
        }
    }
    return ok;
}

static bool rt_dma_sync_chan(RtState *st, RtDmaChan *c) {
    if (!c || c->state != RT_DMA_READY) return true;
    rt_dma_q_drain(&c->rsq);
    rt_dma_q_drain(&c->cpq);
    bool ok = !atomic_load_explicit(&c->rs_fault, memory_order_acquire) &&
              !atomic_load_explicit(&c->ag_fault, memory_order_acquire) &&
              !atomic_load_explicit(&c->cp_fault, memory_order_acquire);
    CUstream ss[6] = { c->s_ag_up, c->s_ag_dn, c->s_rs_up, c->s_rs_dn, c->s_cp_up, c->s_cp_dn };
    if (!rt_dma_sync_streams(st, ss, 6)) ok = false;
    return ok;
}

static void rt_dma_cap_free(RtState *st, int pg_id);
static bool rt_dma_cap_sync(RtState *st, int pg_id);

static bool rt_dma_sync_all(RtState *st) {
    bool ok = true;
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) {
        if (g_dma[i].state == RT_DMA_READY && (!g_dma[i].st || g_dma[i].st == st) &&
            !rt_dma_sync_chan(st, &g_dma[i])) ok = false;
        if (!rt_dma_cap_sync(st, i)) ok = false;
    }
    return ok;
}

/* release_waits: full teardown only (rt_dma_free). A re-prepare keeps the shared control page, so releasing its
 * semaphores there would leave cp_dkv_rdy / cp_dkv_dn pre-satisfied for the next session's GPU waits. */
static void rt_dma_cp_free(RtState *st, RtDmaChan *c, bool release_waits) {
    rt_dma_q_stop(&c->cpq);
    /* Release any GPU streams parked on cp_dkv_* wait values before synchronizing after an abrupt worker stop. */
    if (release_waits && c->map && c->rank >= 0 && c->rank < RT_DMA_MAX_W) {
        RtDmaCtl *ctl = rt_dma_ctl(c);
        __atomic_store_n(&ctl->cp_dkv_rdy[c->rank], UINT64_MAX / 2u, __ATOMIC_RELEASE);
        for (int sl = 0; sl < 2; ++sl) {
            __atomic_store_n(&ctl->cp_dkv_dn[sl][c->rank], UINT64_MAX / 2u, __ATOMIC_RELEASE);
        }
    }
    bool cap_blocked = st && (st->cu.is_capturing || st->cu.capture_stuck);
    bool cuda_ok = st && st->is_cuda && st->cu.loaded && !st->poisoned && !cap_blocked;
    if (cuda_ok && c->s_cp_up && st->cu.cuStreamSynchronize) (void)st->cu.cuStreamSynchronize(c->s_cp_up);
    if (cuda_ok && c->s_cp_dn && st->cu.cuStreamSynchronize) (void)st->cu.cuStreamSynchronize(c->s_cp_dn);
    rt_dist_shm_unmap(c->cp_map, c->cp_bytes, c->cp_reg, c->cp_linked, c->cp_shm_name, cuda_ok, cap_blocked);
    c->cp_reg = c->cp_linked = false;
    c->cp_map = NULL;
    c->cp_state = RT_DMA_NONE;
    c->cp_bytes = c->cp_kv_stride = c->cp_dkv_stride = 0;
}

static void rt_dma_free(RtState *st, RtDmaChan *c) {
    rt_dma_cp_free(st, c, true);
    rt_dma_q_stop(&c->rsq);
    /* Release any GPU streams parked on ag / rs_go_up / rs_go_dn before synchronizing after an abrupt worker stop. */
    if (c->map && c->rank >= 0 && c->rank < RT_DMA_MAX_W) {
        RtDmaCtl *ctl = rt_dma_ctl(c);
        __atomic_store_n(&ctl->ag_up[c->rank], UINT64_MAX / 2u, __ATOMIC_RELEASE);
        __atomic_store_n(&ctl->ag_dn[c->rank], UINT64_MAX / 2u, __ATOMIC_RELEASE);
        __atomic_store_n(&ctl->rs_go_up[c->rank], UINT64_MAX / 2u, __ATOMIC_RELEASE);
        __atomic_store_n(&ctl->rs_go_dn[c->rank], UINT64_MAX / 2u, __ATOMIC_RELEASE);
    }
    bool cap_blocked = st && (st->cu.is_capturing || st->cu.capture_stuck);
    bool cuda_ok = st && st->is_cuda && st->cu.loaded && !st->poisoned && !cap_blocked;
    CUstream *ss[6] = { &c->s_ag_up, &c->s_ag_dn, &c->s_rs_up, &c->s_rs_dn, &c->s_cp_up, &c->s_cp_dn };
    for (int i = 0; i < 6; ++i) {
        if (*ss[i] && cuda_ok) {
            if (st->cu.cuStreamSynchronize) (void)st->cu.cuStreamSynchronize(*ss[i]);
            if (st->cu.cuStreamDestroy_v2) (void)st->cu.cuStreamDestroy_v2(*ss[i]);
        }
        *ss[i] = NULL;
    }
    rt_dist_shm_unmap(c->map, c->bytes, c->reg, c->linked, c->shm_name, cuda_ok, cap_blocked);
    if (c->scratch && cuda_ok && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(c->scratch);
    rt_dist_free_host_buf(&c->stage, cuda_ok, cap_blocked);
    memset(c, 0, sizeof(*c));
}

static void rt_dma_group_closing(int pg_id) {
    if (pg_id < 0 || pg_id >= RT_MAX_DIST_GROUPS) return;
    RtDmaChan *c = &g_dma[pg_id];
    RtState *owner = c->st;
    if (owner && (c->state != RT_DMA_NONE || c->map || c->cp_map)) rt_dma_free(owner, c);
    rt_dma_cap_free(NULL, pg_id);
}

static void rt_dma_cleanup_all(RtState *st) {
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) {
        if (g_dma[i].state != RT_DMA_NONE || g_dma[i].map || g_dma[i].cp_map) {
            rt_dma_free(g_dma[i].st ? g_dma[i].st : st, &g_dma[i]);
        }
        rt_dma_cap_free(st, i);
    }
}

static bool rt_dma_ensure_rs_thread(RtDmaChan *c);
static bool rt_dma_ensure_cp_thread(RtDmaChan *c);

static bool rt_dma_setup_abort(RtState *st, RtDmaChan *c, bool rv) {
    uint64_t gen = c->gen;
    rt_dma_free(st, c);
    c->state = RT_DMA_FAILED;
    c->gen = gen;
    c->st = st;
    return rv;
}

static uint8_t *rt_dma_map_peer_shm(const char *peer_name, size_t peer_cap, const char *prefix, size_t total,
                                    int node, const size_t *offs, const size_t *lens, int n_ranges,
                                    bool zero_ctl, size_t ctl_bytes) {
    char name[64];
    snprintf(name, sizeof(name), "%.*s", (int)(peer_cap - 1), peer_name);
    if (!rt_dma_shm_name_ok(name, prefix)) return NULL;
    return rt_hr_shm_map_numa(name, total, 0, node, offs, lens, n_ranges, zero_ctl, ctl_bytes);
}

/* Runs one setup all-gather phase & verifies all-ok (returns 1 ok, 0 peer fail, -1 exchange fail). */
static int rt_dma_setup_phase(RtState *st, RtDistGroup *pg, RtDmaChan *c, RtDmaRec *rec, uint32_t magic,
                              uint32_t phase, bool ok, char *errcode, char *errbuf, size_t errsz) {
    rec->phase = phase;
    rec->ok = ok ? 1u : 0u;
    if (!rt_dma_allgather_rec(st, pg, c, rec, errcode, errbuf, errsz)) return -1;
    return rt_dma_all_ok(c, c->W, magic, phase) ? 1 : 0;
}

static bool rt_dma_setup(RtState *st, RtDistGroup *pg, RtDmaChan *c,
                         char *errcode, char *errbuf, size_t errsz) {
    rt_hr_resolve(st);
    const char *mc_env = getenv("CUDA_DEVICE_MAX_CONNECTIONS");
    bool single_hw_q = (mc_env && *mc_env && atoi(mc_env) <= 1);
    const char *force_dma = getenv("ALIEN_ML_SHM_DMA_FORCE");
    bool skip_nvlink = !(force_dma && strcmp(force_dma, "1") == 0) && rt_os_prefer_p2p(st);
    if (single_hw_q || skip_nvlink || !g_hrg.wait64 || !g_hrg.write64 || !g_osg.cuMemHostRegister || !g_osg.cuMemHostUnregister ||
        !g_osg.cuMemHostGetDevicePointer || !g_osg.cuMemHostAlloc || !g_osg.cuMemFreeHost ||
        pg->world_size < 2 || pg->world_size > RT_DMA_MAX_W) {
        c->state = RT_DMA_FAILED;
        c->gen = g_dist_close_gen[pg->pg_id];
        c->st = st;
        return true;
    }
    if (c->map || c->state != RT_DMA_NONE) rt_dma_free(c->st ? c->st : st, c);
    c->st = st;
    c->W = pg->world_size;
    c->rank = pg->rank;
    c->node = rt_hr_numa_node(st);
    c->gen = g_dist_close_gen[pg->pg_id];
    c->state = RT_DMA_FAILED;
    c->bytes = rt_dma_total_bytes(c->W);

    size_t W = (size_t)c->W;
    if (st->cu.cuMemAlloc_v2(&c->scratch, RT_DMA_REC_BYTES * (W + 1)) != CUDA_SUCCESS ||
        g_osg.cuMemHostAlloc(&c->stage, 2u * RT_DMA_REC_BYTES * (W + 1), 0u) != CUDA_SUCCESS) {
        rt_nccl_abort_comm(pg);
        rt_dist_abort_group(pg);
        rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "SHM DMA setup staging alloc failed");
        return rt_dma_setup_abort(st, c, false);
    }

    bool r0_ok = (pg->rank != 0) ||
                 rt_dist_shm_rank0_create("/alien-dma-", pg->pg_id, c->gen, c->bytes, RT_DMA_CTL_BYTES,
                                          c->shm_name, &c->linked, NULL);
    RtDmaRec rec;
    int64_t m1 = (int64_t)RT_DMA_MAGIC | ((int64_t)pg->rank << 32) | (INT64_C(1) << 40) | ((r0_ok ? 1LL : 0LL) << 48);
    (void)w8c_dma_rec_init((uint8_t *)&rec, (int64_t)sizeof(rec), m1, 0, 0,
                           (const uint8_t *)(pg->rank == 0 ? c->shm_name : ""),
                           pg->rank == 0 ? (int64_t)strlen(c->shm_name) : 0);
    int p1 = rt_dma_setup_phase(st, pg, c, &rec, RT_DMA_MAGIC, 1, r0_ok, errcode, errbuf, errsz);
    if (p1 < 0) return rt_dma_setup_abort(st, c, false);
    const RtDmaRec *all = (const RtDmaRec *)((const uint8_t *)c->stage + RT_DMA_REC_BYTES * (W + 1));
    DmaSetupRanges sr;
    if (p1 > 0 && dma_as_setup_ranges((int64_t)c->W, (int64_t)c->rank, (uint8_t *)&sr, (int64_t)sizeof(sr)) == 0) {
        size_t offs[3 + RT_DMA_RS_DEPTH] = { (size_t)sr.ag_off, (size_t)sr.rs_in_off, (size_t)sr.rs_out_off };
        size_t lens[3 + RT_DMA_RS_DEPTH] = { (size_t)sr.ag_len, (size_t)sr.rs_in_len, (size_t)sr.rs_out_len };
        for (unsigned j = 0; j < RT_DMA_RS_DEPTH; ++j) {
            offs[3 + j] = rt_dma_ar_out_off(c, j) + (size_t)sr.ar_ooff;
            lens[3 + j] = (size_t)sr.ar_olen;
        }
        c->map = rt_dma_map_peer_shm(all[0].shm_name, sizeof(all[0].shm_name), "/alien-dma-", c->bytes,
                                     c->node, offs, lens, 3 + (int)RT_DMA_RS_DEPTH, pg->rank == 0, RT_DMA_CTL_BYTES);
    }
    int p2 = rt_dma_setup_phase(st, pg, c, &rec, RT_DMA_MAGIC, 2, p1 > 0 && c->map != NULL, errcode, errbuf, errsz);
    if (p2 < 0) return rt_dma_setup_abort(st, c, false);
    bool lok = (p2 > 0) && g_osg.cuMemHostRegister(c->map, c->bytes, 0x1u | 0x2u) == CUDA_SUCCESS;
    c->reg = lok;
    lok = lok && g_osg.cuMemHostGetDevicePointer(&c->dev, c->map, 0) == CUDA_SUCCESS;
    CUstream *ss[6] = { &c->s_ag_up, &c->s_ag_dn, &c->s_rs_up, &c->s_rs_dn, &c->s_cp_up, &c->s_cp_dn };
    for (int i = 0; lok && i < 6; ++i) lok = (st->cu.cuStreamCreate(ss[i], 0x1u) == CUDA_SUCCESS);
    lok = lok && rt_dma_ensure_rs_thread(c);
    int p3 = rt_dma_setup_phase(st, pg, c, &rec, RT_DMA_MAGIC, 3, lok, errcode, errbuf, errsz);
    if (p3 < 0) return rt_dma_setup_abort(st, c, false);
    if (c->linked) {
        shm_unlink(c->shm_name);
        c->linked = false;
    }
    if (p3 == 0) return rt_dma_setup_abort(st, c, true);
    atomic_store_explicit(&c->ag_fault, false, memory_order_relaxed);
    c->ag_gseq = c->rs_gseq = 0;
    for (unsigned j = 0; j < RT_DMA_RS_DEPTH; ++j) {
        c->rs_slot_last[j] = UINT64_MAX;
        c->rs_slot_ar[j] = false;
    }
    /* Pre-release initial RS_DEPTH slots so s_rs_up never stalls on job 0 or across back-to-back jobs. */
    __atomic_store_n(&rt_dma_ctl(c)->rs_go_up[c->rank], RT_DMA_RS_DEPTH, __ATOMIC_RELEASE);
    c->state = RT_DMA_READY;
    return true;
}

static bool rt_dma_ensure_rs_thread(RtDmaChan *c) { return rt_dma_q_start(&c->rsq, &c->rs_fault, rt_dma_rs_worker, c); }
static bool rt_dma_ensure_cp_thread(RtDmaChan *c) { return rt_dma_q_start(&c->cpq, &c->cp_fault, rt_dma_cp_worker, c); }

static bool rt_dma_check_pg_owner(RtState *st, RtDistGroup *pg, const char *verb,
                                  char *errcode, char *errbuf, size_t errsz) {
    if (pg->owner && pg->owner != st) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s: pg_id %d belongs to another session", verb, pg->pg_id);
    return true;
}

static bool rt_dma_ensure_chan(RtState *st, RtDistGroup *pg, RtDmaChan **out,
                               char *errcode, char *errbuf, size_t errsz) {
    RtDmaChan *c = &g_dma[pg->pg_id];
    if (c->state != RT_DMA_NONE && c->gen == g_dist_close_gen[pg->pg_id] && c->st && c->st != st) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM DMA: pg_id %d belongs to another session", pg->pg_id);
    if (c->state == RT_DMA_READY && c->gen == g_dist_close_gen[pg->pg_id]) {
        *out = c;
        return true;
    }
    if (c->state == RT_DMA_FAILED && c->gen == g_dist_close_gen[pg->pg_id]) {
        *out = NULL;
        return true;
    }
    if (!rt_dma_setup(st, pg, c, errcode, errbuf, errsz)) return false;
    *out = (c->state == RT_DMA_READY) ? c : NULL;
    return true;
}

/* Shared prologue for SHM_DMA_{AG,RS,AR}_ASYNC: checks session, streams, live owned NCCL pg, CUDA handles, dtype, events. */
static bool rt_dma_coll_prologue(RtState *st, int pg_id, uint64_t in_h, uint64_t out_h, int wait_eid, int done_eid,
                                 const char *verb, RtCudaStreamsState **ss_out, RtDistGroup **pg_out,
                                 RtSlot **in_out, RtSlot **out_out, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_fsdp_check_session(st, errcode, errbuf, errsz)) return false;
    RtCudaStreamsState *ss = rt_streams_ensure(st, errcode, errbuf, errsz);
    if (!ss) return false;
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg || !rt_dma_check_pg_owner(st, pg, verb, errcode, errbuf, errsz)) return false;
    RtSlot *s_in = rt_lookup_handle(st, in_h);
    RtSlot *s_out = rt_lookup_handle(st, out_h);
    if (!s_in || !s_out || !s_in->is_cuda || !s_out->is_cuda) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "%s: stale or non-CUDA handle", verb);
    }
    if (!rt_fsdp_check_dtype(s_in, s_out, errcode, errbuf, errsz)) return false;
    if (!pg->is_nccl || !pg->nccl_comm || !g_nccl.loaded) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s: requires active NCCL process group", verb);
    }
    if (!rt_streams_check_event_opt(ss, wait_eid, "wait", errcode, errbuf, errsz) ||
        !rt_streams_check_event_opt(ss, done_eid, "done", errcode, errbuf, errsz)) {
        return false;
    }
    *ss_out = ss;
    *pg_out = pg;
    *in_out = s_in;
    *out_out = s_out;
    return true;
}

/* Push job to background AVX-512 reducer BEFORE enqueueing GPU stream ops so rs_thr
 * pre-releases rs_go_up and stays deadlock-free even under compute-sanitizer initcheck
 * (which synchronizes cuMemcpyAsync calls synchronously on the calling thread). */
static bool rt_dma_rs_enqueue(RtDistGroup *pg, RtDmaChan *c, uint64_t nch, size_t bytes, size_t chsz,
                              int ar_mode, bool bf16, int64_t tmo_ms, const char *verb, uint64_t *g0_out,
                              char *errcode, char *errbuf, size_t errsz) {
    if (!rt_dma_q_wait_slot(&c->rsq, &c->rs_fault, RT_DMA_RS_MAX_JOBS, pg, verb, errcode, errbuf, errsz)) return false;
    uint64_t g0 = c->rs_gseq + 1u;
    c->rs_gseq += nch;
    RtDmaRsJob *j = &c->rs_q[c->rsq.tail % RT_DMA_RS_MAX_JOBS];
    int64_t mbt = (int64_t)ar_mode | ((bf16 ? 1LL : 0LL) << 8) | (tmo_ms << 16);
    (void)w8c_dma_rs_job_init((uint8_t *)j, (int64_t)sizeof(*j), (int64_t)g0, (int64_t)nch,
                              (int64_t)bytes, (int64_t)chsz, mbt);
    rt_dma_q_commit(&c->rsq);
    *g0_out = g0;
    return true;
}

static bool rt_dma_fault_err(atomic_bool *flag, const char *verb, const char *what,
                             char *errcode, char *errbuf, size_t errsz) {
    atomic_store_explicit(flag, true, memory_order_release);
    return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "%s: %s failed", verb, what);
}

/* -------------------------------------------------------------------------
 * 1. SHM_DMA_AG_ASYNC: Full-Duplex Pipelined Host-SHM DMA AllGather
 * ------------------------------------------------------------------------- */

static bool rt_dma_ag_async(RtState *st, int pg_id, uint64_t in_h, uint64_t out_h,
                            int wait_eid, int done_eid,
                            char *errcode, char *errbuf, size_t errsz) {
    RtCudaStreamsState *ss = NULL;
    RtDistGroup *pg = NULL;
    RtSlot *s_in = NULL, *s_out = NULL;
    if (!rt_dma_coll_prologue(st, pg_id, in_h, out_h, wait_eid, done_eid, "SHM_DMA_AG_ASYNC",
                              &ss, &pg, &s_in, &s_out, errcode, errbuf, errsz)) return false;
    int W = pg->world_size;
    if (dma_as_validate_ag_rs(0, W, s_in->numel, s_out->numel, 0) != 0) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_DMA_AG_ASYNC: out.numel must equal in.numel * W");
    }
    if (W == 1 || W > RT_DMA_MAX_W || s_in->nbytes == 0 || (s_in->nbytes & 15u) != 0) {
        return rt_fsdp_ag_async(st, pg_id, in_h, out_h, wait_eid, done_eid, errcode, errbuf, errsz);
    }
    RtDmaChan *c = NULL;
    if (!rt_dma_ensure_chan(st, pg, &c, errcode, errbuf, errsz)) return false;
    if (!c) return rt_fsdp_ag_async(st, pg_id, in_h, out_h, wait_eid, done_eid, errcode, errbuf, errsz);
    if (atomic_load_explicit(&c->ag_fault, memory_order_acquire)) {
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT", "SHM_DMA_AG_ASYNC: channel faulted on prior collective");
    }
    if (!rt_streams_wait_event_on(st, ss, c->s_ag_up, wait_eid, errcode, errbuf, errsz) ||
        !rt_streams_wait_event_on(st, ss, c->s_ag_dn, wait_eid, errcode, errbuf, errsz)) return false;

    CudaApi *cu = &st->cu;
    size_t sh_b = s_in->nbytes;
    uint64_t g0 = c->ag_gseq;
    CUdeviceptr ag_up_base = c->dev + offsetof(RtDmaCtl, ag_up);
    CUdeviceptr ag_dn_base = c->dev + offsetof(RtDmaCtl, ag_dn);

    /* Own shard D2D copy on s_ag_dn (full HBM bandwidth, zero PCIe traffic). */
    if (cu->cuMemcpyDtoDAsync_v2(s_out->dev_ptr + (size_t)c->rank * sh_b, s_in->dev_ptr, sh_b, c->s_ag_dn) != CUDA_SUCCESS) {
        return rt_dma_fault_err(&c->ag_fault, "SHM_DMA_AG_ASYNC", "local D2D copy", errcode, errbuf, errsz);
    }
    int64_t rw = (int64_t)c->rank | ((int64_t)W << 16);
    uint64_t nch = (sh_b + RT_DMA_AG_CHUNK - 1u) / RT_DMA_AG_CHUNK;
    for (uint64_t k = 0; k < nch; ++k) {
        W8cDmaAgChunk ck;
        if (w8c_dma_ag_chunk_plan((int64_t)g0, (int64_t)k, (int64_t)sh_b, rw, (uint8_t *)&ck, (int64_t)sizeof(ck)) <= 0) {
            return rt_dma_fault_err(&c->ag_fault, "SHM_DMA_AG_ASYNC", "chunk plan", errcode, errbuf, errsz);
        }
        if (ck.has_prev) {
            for (int q = 0; q < W; ++q) {
                if (q != c->rank && g_hrg.wait64(c->s_ag_up, ag_dn_base + (size_t)q * 8u, (uint64_t)ck.prev, 0u) != CUDA_SUCCESS) {
                    return rt_dma_fault_err(&c->ag_fault, "SHM_DMA_AG_ASYNC", "wait64(ag_dn)", errcode, errbuf, errsz);
                }
            }
        }
        if (cu->cuMemcpyDtoHAsync_v2(c->map + rt_dma_ag_off(c->rank, (uint64_t)ck.slot),
                                     s_in->dev_ptr + (size_t)ck.off, (size_t)ck.clen, c->s_ag_up) != CUDA_SUCCESS ||
            g_hrg.write64(c->s_ag_up, ag_up_base + (size_t)c->rank * 8u, (uint64_t)ck.g, 0u) != CUDA_SUCCESS) {
            return rt_dma_fault_err(&c->ag_fault, "SHM_DMA_AG_ASYNC", "D2H upload", errcode, errbuf, errsz);
        }
        for (int q = 0; q < W; ++q) {
            if (q == c->rank) continue;
            if (g_hrg.wait64(c->s_ag_dn, ag_up_base + (size_t)q * 8u, (uint64_t)ck.g, 0u) != CUDA_SUCCESS ||
                cu->cuMemcpyHtoDAsync_v2(s_out->dev_ptr + (size_t)q * sh_b + (size_t)ck.off,
                                         c->map + rt_dma_ag_off(q, (uint64_t)ck.slot), (size_t)ck.clen, c->s_ag_dn) != CUDA_SUCCESS) {
                return rt_dma_fault_err(&c->ag_fault, "SHM_DMA_AG_ASYNC", "H2D download", errcode, errbuf, errsz);
            }
        }
        if (g_hrg.write64(c->s_ag_dn, ag_dn_base + (size_t)c->rank * 8u, (uint64_t)ck.g, 0u) != CUDA_SUCCESS) {
            return rt_dma_fault_err(&c->ag_fault, "SHM_DMA_AG_ASYNC", "write64(ag_dn)", errcode, errbuf, errsz);
        }
    }
    /* Join this rank's own s_ag_up into s_ag_dn before done_eid so callers waiting on done_eid
     * can safely overwrite/free `in` without racing against in-flight local D2H chunks. */
    if (g_hrg.wait64(c->s_ag_dn, ag_up_base + (size_t)c->rank * 8u, g0 + nch, 0u) != CUDA_SUCCESS) {
        return rt_dma_fault_err(&c->ag_fault, "SHM_DMA_AG_ASYNC", "wait64(self ag_up)", errcode, errbuf, errsz);
    }
    c->ag_gseq = g0 + nch;
    return rt_streams_record_event_on(st, ss, c->s_ag_dn, done_eid, errcode, errbuf, errsz);
}

/* -------------------------------------------------------------------------
 * 2. SHM_DMA_RS_ASYNC & SHM_DMA_AR_ASYNC: Full-Duplex Host-SHM DMA RS / AR
 *    RS: Balanced 8/8 D2H + 1/8 BF16/F32 H2D, zero GPU kernel launches.
 *    AR: Exact 1.0x S D2H + 1.0x S H2D full duplex, deterministic FP32 AVX-512.
 * ------------------------------------------------------------------------- */

static bool rt_dma_rs_ar_submit(RtState *st, RtCudaStreamsState *ss, RtDistGroup *pg, RtDmaChan *c,
                                const RtSlot *s_in, RtSlot *s_out, const W8cDmaRsPlan *pl, size_t chsz,
                                int ar_mode, int wait_eid, int done_eid, const char *verb,
                                char *errcode, char *errbuf, size_t errsz) {
    if (atomic_load_explicit(&c->rs_fault, memory_order_acquire) || !c->rsq.started) {
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT", "%s: channel faulted on prior collective", verb);
    }
    if (!rt_streams_wait_event_on(st, ss, c->s_rs_up, wait_eid, errcode, errbuf, errsz)) return false;
    bool bf16 = (s_in->dtype == DT_BF16);
    uint64_t g0 = 0;
    if (!rt_dma_rs_enqueue(pg, c, (uint64_t)pl->nch, (size_t)pl->bytes, chsz, ar_mode, bf16, pl->tmo_ms,
                           verb, &g0, errcode, errbuf, errsz)) return false;
    CudaApi *cu = &st->cu;
    CUdeviceptr dev_go_up = c->dev + (size_t)pl->dev_go_up, dev_up = c->dev + (size_t)pl->dev_up;
    CUdeviceptr dev_go_dn = c->dev + (size_t)pl->dev_go_dn, dev_dn = c->dev + (size_t)pl->dev_dn;
    int64_t fl = (int64_t)c->rank | ((int64_t)c->W << 8) | ((int64_t)ar_mode << 16) | ((bf16 ? 1 : 0) << 24);
    for (int64_t k = 0; k < pl->nch; ++k) {
        W8cDmaRsStep stp;
        if (w8c_dma_rs_chunk_step((int64_t)g0, k, pl->bytes, (int64_t)chsz, fl, 0,
                                  (uint8_t *)&stp, (int64_t)sizeof(stp)) != 0 ||
            g_hrg.wait64(c->s_rs_up, dev_go_up, (uint64_t)stp.g, 0u) != CUDA_SUCCESS) {
            return rt_dma_fault_err(&c->rs_fault, verb, "wait64(rs_go_up)", errcode, errbuf, errsz);
        }
        if (ar_mode == 0) {
            for (int q = 0; q < c->W; ++q) {
                if (cu->cuMemcpyDtoHAsync_v2(c->map + rt_dma_rs_in_off(c, q, c->rank, (uint64_t)stp.slot),
                                             s_in->dev_ptr + (size_t)q * (size_t)pl->bytes + (size_t)stp.off,
                                             (size_t)stp.clen, c->s_rs_up) != CUDA_SUCCESS) {
                    return rt_dma_fault_err(&c->rs_fault, verb, "D2H", errcode, errbuf, errsz);
                }
            }
        } else if (cu->cuMemcpyDtoHAsync_v2(c->map + rt_dma_rs_in_off(c, c->rank, c->rank, (uint64_t)stp.slot),
                                            s_in->dev_ptr + (size_t)pl->byte_off + (size_t)stp.off,
                                            (size_t)stp.clen, c->s_rs_up) != CUDA_SUCCESS) {
            return rt_dma_fault_err(&c->rs_fault, verb, "D2H upload", errcode, errbuf, errsz);
        }
        size_t out_off = (ar_mode == 0)
            ? rt_dma_rs_out_off(c, c->rank, (uint64_t)stp.slot)
            : rt_dma_ar_out_off(c, (uint64_t)stp.slot);
        if (g_hrg.write64(c->s_rs_up, dev_up, (uint64_t)stp.g, 0u) != CUDA_SUCCESS ||
            g_hrg.wait64(c->s_rs_dn, dev_go_dn, (uint64_t)stp.g, 0u) != CUDA_SUCCESS ||
            cu->cuMemcpyHtoDAsync_v2(s_out->dev_ptr + (size_t)pl->byte_off + (size_t)stp.off,
                                     c->map + out_off, (size_t)stp.clen, c->s_rs_dn) != CUDA_SUCCESS ||
            g_hrg.write64(c->s_rs_dn, dev_dn, (uint64_t)stp.g, 0u) != CUDA_SUCCESS) {
            return rt_dma_fault_err(&c->rs_fault, verb, "H2D download", errcode, errbuf, errsz);
        }
    }
    return rt_streams_record_event_on(st, ss, c->s_rs_dn, done_eid, errcode, errbuf, errsz);
}

static bool rt_dma_rs_async(RtState *st, int pg_id, uint64_t in_h, uint64_t out_h,
                            int wait_eid, int done_eid,
                            char *errcode, char *errbuf, size_t errsz) {
    RtCudaStreamsState *ss = NULL;
    RtDistGroup *pg = NULL;
    RtSlot *s_in = NULL, *s_out = NULL;
    if (!rt_dma_coll_prologue(st, pg_id, in_h, out_h, wait_eid, done_eid, "SHM_DMA_RS_ASYNC",
                              &ss, &pg, &s_in, &s_out, errcode, errbuf, errsz)) return false;
    int W = pg->world_size;
    int64_t vr = dma_as_validate_ag_rs(1, W, s_in->numel, s_out->numel, s_in == s_out ? 1 : 0);
    if (vr == -1) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_DMA_RS_ASYNC: in.numel must be divisible by W, out.numel == in.numel/W");
    if (vr == -2) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_DMA_RS_ASYNC: input and output must not alias");
    if (W > RT_DMA_MAX_W) {
        return rt_fsdp_rs_async(st, pg_id, in_h, out_h, wait_eid, done_eid, errcode, errbuf, errsz);
    }
    size_t esz = (s_in->dtype == DT_BF16) ? 2u : 4u;
    W8cDmaRsPlan pl;
    int64_t fl = ((int64_t)W << 8) | ((int64_t)pg->rank << 24) | ((int64_t)esz << 40);
    if (w8c_dma_rs_ar_plan(fl, 0, s_out->numel, RT_DMA_RS_CHUNK, pg->timeout_ms, (uint8_t *)&pl, (int64_t)sizeof(pl)) != 0 ||
        !pl.use_dma) {
        return rt_fsdp_rs_async(st, pg_id, in_h, out_h, wait_eid, done_eid, errcode, errbuf, errsz);
    }
    RtDmaChan *c = NULL;
    if (!rt_dma_ensure_chan(st, pg, &c, errcode, errbuf, errsz)) return false;
    if (!c) return rt_fsdp_rs_async(st, pg_id, in_h, out_h, wait_eid, done_eid, errcode, errbuf, errsz);
    return rt_dma_rs_ar_submit(st, ss, pg, c, s_in, s_out, &pl, RT_DMA_RS_CHUNK, 0,
                               wait_eid, done_eid, "SHM_DMA_RS_ASYNC", errcode, errbuf, errsz);
}

static size_t rt_dma_ar_chunk(size_t bytes) { return (size_t)dma_as_ar_chunk((int64_t)bytes); }

static bool rt_dma_ar_async(RtState *st, int pg_id, uint64_t in_h, uint64_t out_h,
                            const char *op_str, bool has_slice, int64_t elem_off, int64_t slice_numel,
                            int wait_eid, int done_eid,
                            char *errcode, char *errbuf, size_t errsz) {
    if (st && st->is_cuda && st->cu.is_capturing) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_CAPTURE", "SHM_DMA_AR_ASYNC cannot run during CUDA Graph capture");
    }
    RtCudaStreamsState *ss = NULL;
    RtDistGroup *pg = NULL;
    RtSlot *s_in = NULL, *s_out = NULL;
    if (!rt_dma_coll_prologue(st, pg_id, in_h, out_h, wait_eid, done_eid, "SHM_DMA_AR_ASYNC",
                              &ss, &pg, &s_in, &s_out, errcode, errbuf, errsz)) return false;
    int ar_mode = (strcmp(op_str, "sum") == 0) ? 1 : ((strcmp(op_str, "mean") == 0) ? 2 : 0);
    if (ar_mode == 0) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_DMA_AR_ASYNC: op must be sum or mean");
    int64_t sr_rc = dma_as_validate_ar_slice(s_in->numel, s_out->numel, has_slice ? 1 : 0, elem_off, slice_numel);
    if (sr_rc == -1) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_DMA_AR_ASYNC: in/out numel mismatch");
    if (sr_rc == -2) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_DMA_AR_ASYNC: slice range out of bounds");
    if (!has_slice) {
        elem_off = 0;
        slice_numel = s_in->numel;
    }
    size_t esz = (s_in->dtype == DT_BF16) ? 2u : 4u;
    size_t chsz = rt_dma_ar_chunk((size_t)slice_numel * esz);
    bool full_sl = (elem_off == 0 && slice_numel == s_in->numel && s_in->numel == s_out->numel);
    W8cDmaRsPlan pl;
    int64_t fl = 1LL | ((int64_t)pg->world_size << 8) | ((int64_t)pg->rank << 24) |
                 ((int64_t)esz << 40) | ((full_sl ? 1LL : 0LL) << 48);
    if (w8c_dma_rs_ar_plan(fl, elem_off, slice_numel, (int64_t)chsz, pg->timeout_ms,
                           (uint8_t *)&pl, (int64_t)sizeof(pl)) != 0) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_DMA_AR_ASYNC: slice range overflow");
    }

    /* Helper fallback to NCCL async on comm lane (for W > 8, NVLink, W == 1, small/unaligned tensors, or single HW queue). */
    RtDmaChan *c = NULL;
    if (pg->world_size <= RT_DMA_MAX_W && pl.use_dma) {
        if (!rt_dma_ensure_chan(st, pg, &c, errcode, errbuf, errsz)) return false;
    }
    if (!c) {
        if (pl.is_full_slice) {
            return rt_streams_nccl_async_op(st, 1, pg_id, in_h, out_h, op_str, 0, wait_eid, done_eid, errcode, errbuf, errsz);
        }
        if (!rt_streams_ensure_lane(st, ss, pg_id, errcode, errbuf, errsz)) return false;
        CUstream lane_s = ss->lanes[pg_id].stream;
        if (!rt_streams_wait_event_on(st, ss, lane_s, wait_eid, errcode, errbuf, errsz)) return false;
        ncclDataType_t ndt = (s_in->dtype == DT_BF16) ? ncclBfloat16 : ncclFloat32;
        ncclRedOp_t nop = (ar_mode == 2) ? ncclAvg : ncclSum;
        if (slice_numel > 0 &&
            !rt_dist_nccl_launch_on_stream(pg, 1, (const void *)(uintptr_t)(s_in->dev_ptr + (size_t)pl.byte_off),
                                           (void *)(uintptr_t)(s_out->dev_ptr + (size_t)pl.byte_off),
                                           (size_t)slice_numel, ndt, nop, 0, lane_s, errcode, errbuf, errsz)) {
            return false;
        }
        ss->comm_seq++;
        ss->lanes[pg_id].seq++;
        return rt_streams_record_event_on(st, ss, lane_s, done_eid, errcode, errbuf, errsz);
    }
    return rt_dma_rs_ar_submit(st, ss, pg, c, s_in, s_out, &pl, chsz, ar_mode,
                               wait_eid, done_eid, "SHM_DMA_AR_ASYNC", errcode, errbuf, errsz);
}

/* -------------------------------------------------------------------------
 * 3. Direct Host-SHM Context-Parallel KV Broadcast & dK/dV Reduction
 * ------------------------------------------------------------------------- */

static bool rt_dma_cp_prepare(RtState *st, int pg_id, size_t kv_bytes, size_t dkv_bytes,
                              int *ready_out, char *errcode, char *errbuf, size_t errsz) {
    *ready_out = 0;
    if (!rt_fsdp_check_session(st, errcode, errbuf, errsz)) return false;
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg || !pg->is_nccl || !pg->nccl_comm || !g_nccl.loaded) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_CP_PREPARE requires active NCCL process group");
    if (!rt_dma_check_pg_owner(st, pg, "SHM_CP_PREPARE", errcode, errbuf, errsz)) return false;
    if (pg->world_size < 2 || pg->world_size > RT_DMA_MAX_W) return true;
    RtDmaChan *c = NULL;
    if (!rt_dma_ensure_chan(st, pg, &c, errcode, errbuf, errsz)) return false;
    if (!c) return true;

    uint64_t cp_plan[3] = {0, 0, 0};
    if (dma_as_cp_prepare_plan((int64_t)c->W, (int64_t)kv_bytes, (int64_t)dkv_bytes, (uint8_t *)cp_plan, 24) != 0)
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_CP_PREPARE: total SHM size overflow");
    size_t kv_st = (size_t)cp_plan[0], dkv_st = (size_t)cp_plan[1], total = (size_t)cp_plan[2];
    size_t W = (size_t)c->W;
    if (atomic_load_explicit(&c->cp_fault, memory_order_acquire)) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT", "SHM_CP_PREPARE: channel faulted on prior collective");
    }
    if (c->cp_state == RT_DMA_READY && c->cp_kv_stride >= kv_st && c->cp_dkv_stride >= dkv_st) {
        *ready_out = 1;
        return true;
    }
    if (!rt_dma_sync_chan(st, c)) return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT", "SHM_CP_PREPARE: channel sync failed before re-prepare");
    rt_dma_cp_free(st, c, false);

    c->cp_kv_stride = kv_st;
    c->cp_dkv_stride = dkv_st;
    c->cp_bytes = total;

    bool r0_ok = (c->rank != 0) ||
                 rt_dist_shm_rank0_create("/alien-cp-", pg_id, c->gen, total, 0u, c->cp_shm_name, &c->cp_linked, NULL);
    RtDmaRec rec;
    int64_t m1 = (int64_t)RT_DMA_CP_MAGIC | ((int64_t)c->rank << 32) | (INT64_C(1) << 40) | ((r0_ok ? 1LL : 0LL) << 48);
    (void)w8c_dma_rec_init((uint8_t *)&rec, (int64_t)sizeof(rec), m1, (int64_t)kv_st, (int64_t)dkv_st,
                           (const uint8_t *)(c->rank == 0 ? c->cp_shm_name : ""),
                           c->rank == 0 ? (int64_t)strlen(c->cp_shm_name) : 0);
    if (!rt_dma_allgather_rec(st, pg, c, &rec, errcode, errbuf, errsz)) {
        rt_dma_cp_free(st, c, false);
        c->cp_state = RT_DMA_FAILED;
        return false;
    }
    const RtDmaRec *all = (const RtDmaRec *)((const uint8_t *)c->stage + RT_DMA_REC_BYTES * (W + 1));
    bool ok1 = dma_as_cp_recs_ok((const uint8_t *)all, (int64_t)(W * RT_DMA_REC_BYTES), (int64_t)c->W, (int64_t)kv_st, (int64_t)dkv_st) != 0;
    if (ok1) {
        size_t offs[3] = { rt_dma_cp_kv_off(c, c->rank, 0), rt_dma_cp_dkv_in_off(c, c->rank, 0), rt_dma_cp_dkv_acc_off(c, c->rank) };
        size_t lens[3] = { 2u * kv_st, 2u * dkv_st, dkv_st };
        c->cp_map = rt_dma_map_peer_shm(all[0].shm_name, sizeof(all[0].shm_name), "/alien-cp-", total,
                                        c->node, offs, lens, 3, false, 0);
    }
    int p2 = rt_dma_setup_phase(st, pg, c, &rec, RT_DMA_CP_MAGIC, 2, ok1 && c->cp_map != NULL, errcode, errbuf, errsz);
    if (p2 < 0) {
        rt_dma_cp_free(st, c, false);
        c->cp_state = RT_DMA_FAILED;
        return false;
    }
    bool lok = (p2 > 0) && g_osg.cuMemHostRegister(c->cp_map, total, 0x1u) == CUDA_SUCCESS;
    c->cp_reg = lok;
    lok = lok && rt_dma_ensure_cp_thread(c);
    int p3 = rt_dma_setup_phase(st, pg, c, &rec, RT_DMA_CP_MAGIC, 3, lok, errcode, errbuf, errsz);
    if (p3 < 0) {
        rt_dma_cp_free(st, c, false);
        c->cp_state = RT_DMA_FAILED;
        return false;
    }
    if (c->cp_linked) {
        shm_unlink(c->cp_shm_name);
        c->cp_linked = false;
    }
    if (p3 == 0) {
        rt_dma_cp_free(st, c, false);
        c->cp_state = RT_DMA_FAILED;
        return true;
    }
    c->cp_state = RT_DMA_READY;
    *ready_out = 1;
    return true;
}

/* Validates session, live process group ownership, generation, readiness, and fault state for SHM_CP_* verbs. */
static RtDmaChan *rt_dma_get_cp_chan(RtState *st, int pg_id, const char *verb, RtDistGroup **pg_out,
                                     char *errcode, char *errbuf, size_t errsz) {
    if (!rt_fsdp_check_session(st, errcode, errbuf, errsz)) return NULL;
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return NULL;
    if (!rt_dma_check_pg_owner(st, pg, verb, errcode, errbuf, errsz)) return NULL;
    RtDmaChan *c = &g_dma[pg_id];
    if (c->state != RT_DMA_READY || c->cp_state != RT_DMA_READY ||
        c->gen != g_dist_close_gen[pg_id] || c->st != st) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s: channel not prepared", verb);
        return NULL;
    }
    if (atomic_load_explicit(&c->cp_fault, memory_order_acquire)) {
        rt_dist_abort_group(pg);
        rt_op_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT", "%s: channel faulted on prior collective", verb);
        return NULL;
    }
    if (pg_out) *pg_out = pg;
    return c;
}

/* Unified executor for CP transfer ops: 0=KV_PUT, 1=KV_GET, 3=DKV_PUT, 4=DKV_GET. */
static bool rt_dma_cp_exec_xfer(RtState *st, int op, int pg_id, int arg0, int arg1, int wait_eid, int done_eid,
                                int n, const uint64_t *hs, const char *verb,
                                char *errcode, char *errbuf, size_t errsz) {
    bool is_dkv = (op == 3 || op == 4);
    bool is_put = (op == 0 || op == 3);
    /* Validate slot (for KV) and tensor count BEFORE rt_streams_ensure so validation order matches CPU ERR_NO_CUDA checks. */
    if ((!is_dkv && (arg0 < 0 || arg0 > 1)) || n < 1 || n > 4 || (is_dkv && n != 2 && n != 4)) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s: bad slot or tensor count", verb);
    }
    RtCudaStreamsState *ss = rt_streams_ensure(st, errcode, errbuf, errsz);
    if (!ss) return false;
    RtDmaChan *c = rt_dma_get_cp_chan(st, pg_id, verb, NULL, errcode, errbuf, errsz);
    if (!c) return false;
    uint64_t cur_gen = (op == 0 || op == 1) ? c->cp_kv_gen[arg0]
                                            : ((op == 3) ? c->cp_dkv_seq : c->cp_dkv_job_gen);
    size_t stride = is_dkv ? c->cp_dkv_stride : c->cp_kv_stride;
    /* Pre-validate src/dst/step/gen BEFORE event and handle checks via w8c_dma_cp_plan_op with zero lengths. */
    int64_t zlens[4] = {0, 0, 0, 0};
    W8cDmaCpIn in = {
        op, c->rank, c->W, (int64_t)stride, (int64_t)cur_gen,
        arg0, arg1, n, (int64_t)c->cp_kv_stride, (int64_t)c->cp_dkv_stride
    };
    W8cDmaCpPlan pl;
    if (w8c_dma_cp_plan_op((const uint8_t *)&in, (int64_t)sizeof(in),
                           (const uint8_t *)zlens, (int64_t)(sizeof(int64_t) * (size_t)n),
                           (uint8_t *)&pl, (int64_t)sizeof(pl)) != 0) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s: invalid src/dst/step or missing prerequisite", verb);
    }
    if (!rt_streams_check_event_opt(ss, wait_eid, "wait", errcode, errbuf, errsz) ||
        !rt_streams_check_event_opt(ss, done_eid, "done", errcode, errbuf, errsz)) return false;

    RtSlot *slots[4] = {0};
    int64_t lens[4] = {0};
    size_t chk_off = 0;
    for (int i = 0; i < n; ++i) {
        RtSlot *s = rt_lookup_handle(st, hs[i]);
        if (!s || !s->is_cuda || (is_dkv && s->dtype != DT_F32) || s->nbytes > stride - chk_off) {
            return rt_dist_errf(errcode, errbuf, errsz, s ? "ERR_INVALID_ARG" : "ERR_STALE_HANDLE",
                                "%s: bad tensor slot %d", verb, i);
        }
        slots[i] = s;
        lens[i] = (int64_t)s->nbytes;
        chk_off += s->nbytes;
    }
    int64_t prc = w8c_dma_cp_plan_op((const uint8_t *)&in, (int64_t)sizeof(in),
                                     (const uint8_t *)lens, (int64_t)(sizeof(int64_t) * (size_t)n),
                                     (uint8_t *)&pl, (int64_t)sizeof(pl));
    if (prc != 0) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s: invalid args or stride overflow", verb);

    CUstream stream = is_put ? c->s_cp_up : c->s_cp_dn;
    if (!rt_streams_wait_event_on(st, ss, stream, wait_eid, errcode, errbuf, errsz)) return false;
    if (pl.need_wait) {
        if (pl.wait_all_peers) {
            for (int q = 0; q < c->W; ++q) {
                if (q != c->rank &&
                    g_hrg.wait64(stream, c->dev + (size_t)pl.wait_ctl_off + (size_t)q * 8u, (uint64_t)pl.wait_val, 0u) != CUDA_SUCCESS) {
                    return rt_dma_fault_err(&c->cp_fault, verb, "wait64", errcode, errbuf, errsz);
                }
            }
        } else if (g_hrg.wait64(stream, c->dev + (size_t)pl.wait_ctl_off, (uint64_t)pl.wait_val, 0u) != CUDA_SUCCESS) {
            return rt_dma_fault_err(&c->cp_fault, verb, "wait64", errcode, errbuf, errsz);
        }
    }
    size_t shm_off = (!is_dkv)
        ? rt_dma_cp_kv_off(c, (int)pl.shm_rank, (int)pl.ctl_slot)
        : ((op == 3) ? rt_dma_cp_dkv_in_off(c, (int)pl.shm_rank, (int)pl.ctl_slot)
                     : rt_dma_cp_dkv_acc_off(c, (int)pl.shm_rank));
    uint8_t *base = c->cp_map + shm_off;
    for (int i = 0; i < n; ++i) {
        CUresult cr = is_put ? st->cu.cuMemcpyDtoHAsync_v2(base + (size_t)pl.o[i], slots[i]->dev_ptr, (size_t)pl.l[i], stream)
                             : st->cu.cuMemcpyHtoDAsync_v2(slots[i]->dev_ptr, base + (size_t)pl.o[i], (size_t)pl.l[i], stream);
        if (cr != CUDA_SUCCESS) return rt_dma_fault_err(&c->cp_fault, verb, is_put ? "D2H" : "H2D", errcode, errbuf, errsz);
    }
    if (op != 1 && g_hrg.write64(stream, c->dev + (size_t)pl.sig_ctl_off, (uint64_t)pl.sig_val, 0u) != CUDA_SUCCESS) {
        return rt_dma_fault_err(&c->cp_fault, verb, "write64", errcode, errbuf, errsz);
    }
    if (op == 0) c->cp_kv_gen[arg0] = (uint64_t)pl.next_gen;
    else if (op == 3) c->cp_dkv_seq = (uint64_t)pl.next_gen;
    return rt_streams_record_event_on(st, ss, stream, done_eid, errcode, errbuf, errsz);
}

static bool rt_dma_cp_kv_put(RtState *st, int pg_id, int slot, int wait_eid, int done_eid,
                             int n, const uint64_t *hs, char *errcode, char *errbuf, size_t errsz) {
    return rt_dma_cp_exec_xfer(st, 0, pg_id, slot, 0, wait_eid, done_eid, n, hs, "SHM_CP_KV_PUT", errcode, errbuf, errsz);
}

static bool rt_dma_cp_kv_get(RtState *st, int pg_id, int src, int slot, int wait_eid, int done_eid,
                             int n, const uint64_t *hs, char *errcode, char *errbuf, size_t errsz) {
    return rt_dma_cp_exec_xfer(st, 1, pg_id, slot, src, wait_eid, done_eid, n, hs, "SHM_CP_KV_GET", errcode, errbuf, errsz);
}

static bool rt_dma_cp_dkv_put(RtState *st, int pg_id, int dst, int step, int wait_eid, int done_eid,
                              int n, const uint64_t *hs, char *errcode, char *errbuf, size_t errsz) {
    return rt_dma_cp_exec_xfer(st, 3, pg_id, dst, step, wait_eid, done_eid, n, hs, "SHM_CP_DKV_PUT", errcode, errbuf, errsz);
}

static bool rt_dma_cp_dkv_get(RtState *st, int pg_id, int wait_eid, int done_eid, int n, const uint64_t *hs,
                              char *errcode, char *errbuf, size_t errsz) {
    return rt_dma_cp_exec_xfer(st, 4, pg_id, 0, 0, wait_eid, done_eid, n, hs, "SHM_CP_DKV_GET", errcode, errbuf, errsz);
}

static bool rt_dma_cp_kv_done(RtState *st, int pg_id, int slot, char *errcode, char *errbuf, size_t errsz) {
    RtDmaChan *c = rt_dma_get_cp_chan(st, pg_id, "SHM_CP_KV_DONE", NULL, errcode, errbuf, errsz);
    if (!c) return false;
    W8cDmaCpIn in = {
        2, c->rank, c->W, (int64_t)c->cp_kv_stride, (slot >= 0 && slot <= 1) ? (int64_t)c->cp_kv_gen[slot] : 0,
        slot, 0, 0, (int64_t)c->cp_kv_stride, (int64_t)c->cp_dkv_stride
    };
    W8cDmaCpPlan pl;
    if (w8c_dma_cp_plan_op((const uint8_t *)&in, (int64_t)sizeof(in), (const uint8_t *)&in, 0,
                           (uint8_t *)&pl, (int64_t)sizeof(pl)) != 0) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_CP_KV_DONE: invalid slot or missing KV put");
    }
    if (g_hrg.write64(c->s_cp_dn, c->dev + (size_t)pl.sig_ctl_off, (uint64_t)pl.sig_val, 0u) != CUDA_SUCCESS) {
        return rt_dma_fault_err(&c->cp_fault, "SHM_CP_KV_DONE", "write64", errcode, errbuf, errsz);
    }
    return true;
}

static bool rt_dma_cp_dkv_start(RtState *st, int pg_id, int n_steps, size_t unit_elems,
                                char *errcode, char *errbuf, size_t errsz) {
    RtDistGroup *pg = NULL;
    RtDmaChan *c = rt_dma_get_cp_chan(st, pg_id, "SHM_CP_DKV_START", &pg, errcode, errbuf, errsz);
    if (!c) return false;
    int64_t tmo = pg->timeout_ms > 0 ? (int64_t)pg->timeout_ms : 60000;
    int64_t wnt = (int64_t)c->W | ((int64_t)(n_steps & 0xff) << 8) | (tmo << 16);
    RtDmaCpJob job;
    if (!c->cpq.started || n_steps < 1 || n_steps >= c->W ||
        w8c_dma_cp_dkv_job_init(wnt, (int64_t)unit_elems, (int64_t)c->cp_dkv_stride,
                                (int64_t)c->cp_dkv_job_gen, (int64_t)c->cp_dkv_seq,
                                (uint8_t *)&job, (int64_t)sizeof(job)) != 0) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_CP_DKV_START: invalid channel or shape");
    }
    if (!rt_dma_q_wait_slot(&c->cpq, &c->cp_fault, RT_DMA_CP_MAX_JOBS, pg, "SHM_CP_DKV_START", errcode, errbuf, errsz)) return false;
    c->cp_dkv_job_gen = job.gen;
    c->cp_q[c->cpq.tail % RT_DMA_CP_MAX_JOBS] = job;
    rt_dma_q_commit(&c->cpq);
    return true;
}

/* -------------------------------------------------------------------------
 * RPC Dispatcher: Returns 1 = OK, -1 = ERROR, 0 = unknown verb
 * ------------------------------------------------------------------------- */

static int rt_dma_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                               char *payload, size_t payload_sz,
                               char *errcode, char *errbuf, size_t errsz) {
    if (strncmp(verb, "SHM_", 4) != 0) return 0;
    payload[0] = '\0';
    char tbuf[512];
    char *pbuf = tbuf;
    size_t tlen = 0;
    uint32_t spans[24] = {0};
    bool packed = rt_w8c_pack_toks(toks, ntoks, tbuf, sizeof(tbuf), &pbuf, &tlen, spans, 12);
    W8cDmaCmd cmd;
    int64_t vid = w8c_dma_parse_verb((const uint8_t *)verb, (int64_t)strlen(verb),
                                     (const uint8_t *)pbuf, (int64_t)tlen,
                                     (const uint8_t *)spans, (int64_t)sizeof(spans),
                                     packed ? ntoks : -1,
                                     (uint8_t *)&cmd, (int64_t)sizeof(cmd));
    if (pbuf != tbuf) free(pbuf);
    if (vid == 0) return 0;
    if (cmd.verb_id >= 4 && st && st->is_cuda && st->cu.is_capturing) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_CAPTURE", "%s cannot run during CUDA Graph capture", verb);
        return -1;
    }
    static const char *const errs[11] = {
        "SHM_DMA_AG_ASYNC expects pg in_h out_h wait_eid done_eid",
        "SHM_DMA_RS_ASYNC expects pg in_h out_h wait_eid done_eid",
        "SHM_DMA_AR_ASYNC expects pg in_h out_h op wait_eid done_eid [elem_off numel]",
        "SHM_DMA_SYNC expects pg_id",
        "SHM_CP_PREPARE expects pg kv_bytes dkv_bytes",
        "SHM_CP_KV_PUT expects pg slot wait_eid done_eid n h0 ...",
        "SHM_CP_KV_GET expects pg src slot wait_eid done_eid n h0 ...",
        "SHM_CP_KV_DONE expects pg slot",
        "SHM_CP_DKV_START expects pg n_steps unit_elems",
        "SHM_CP_DKV_PUT expects pg dst step wait_eid done_eid n h0 ...",
        "SHM_CP_DKV_GET expects pg wait_eid done_eid n h0 ..."
    };
    if (vid < 0) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "%s", errs[-vid - 1]);
        return -1;
    }
    int pg = (int)cmd.pg_id;
    uint64_t hs[4] = { (uint64_t)cmd.h0, (uint64_t)cmd.h1, (uint64_t)cmd.h2, (uint64_t)cmd.h3 };
    if (vid == 1 || vid == 2) {
        bool ok = (vid == 1)
            ? rt_dma_ag_async(st, pg, (uint64_t)cmd.a0, (uint64_t)cmd.a1, (int)cmd.a2, (int)cmd.a3, errcode, errbuf, errsz)
            : rt_dma_rs_async(st, pg, (uint64_t)cmd.a0, (uint64_t)cmd.a1, (int)cmd.a2, (int)cmd.a3, errcode, errbuf, errsz);
        return ok ? 1 : -1;
    }
    if (vid == 3) {
        return rt_dma_ar_async(st, pg, (uint64_t)cmd.a0, (uint64_t)cmd.a1, toks[6], cmd.a4 != 0,
                               cmd.a5, cmd.a6, (int)cmd.a2, (int)cmd.a3, errcode, errbuf, errsz) ? 1 : -1;
    }
    if (vid == 4) {
        if ((g_dma[pg].st && g_dma[pg].st != st) ||
            (g_dist_groups[pg].active && g_dist_groups[pg].owner && g_dist_groups[pg].owner != st)) {
            rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "SHM_DMA_SYNC: pg_id %d belongs to another session", pg);
            return -1;
        }
        if (!rt_dma_sync_chan(st, &g_dma[pg])) {
            rt_op_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT", "SHM_DMA_SYNC detected peer fault or CUDA stream error");
            return -1;
        }
        return 1;
    }
    if (vid == 5) {
        int ready = 0;
        if (!rt_dma_cp_prepare(st, pg, (size_t)cmd.a0, (size_t)cmd.a1, &ready, errcode, errbuf, errsz)) return -1;
        snprintf(payload, payload_sz, "%d", ready);
        return 1;
    }
    if (vid == 8) return rt_dma_cp_kv_done(st, pg, (int)cmd.a0, errcode, errbuf, errsz) ? 1 : -1;
    if (vid == 9) return rt_dma_cp_dkv_start(st, pg, (int)cmd.a0, (size_t)cmd.a1, errcode, errbuf, errsz) ? 1 : -1;
    if (vid == 6) {
        return rt_dma_cp_kv_put(st, pg, (int)cmd.a0, (int)cmd.a1, (int)cmd.a2, (int)cmd.a3,
                                hs, errcode, errbuf, errsz) ? 1 : -1;
    }
    if (vid == 7) {
        return rt_dma_cp_kv_get(st, pg, (int)cmd.a0, (int)cmd.a1, (int)cmd.a2, (int)cmd.a3, (int)cmd.a4,
                                hs, errcode, errbuf, errsz) ? 1 : -1;
    }
    if (vid == 10) {
        return rt_dma_cp_dkv_put(st, pg, (int)cmd.a0, (int)cmd.a1, (int)cmd.a2, (int)cmd.a3, (int)cmd.a4,
                                 hs, errcode, errbuf, errsz) ? 1 : -1;
    }
    return rt_dma_cp_dkv_get(st, pg, (int)cmd.a0, (int)cmd.a1, (int)cmd.a2,
                             hs, errcode, errbuf, errsz) ? 1 : -1;
}

/* -------------------------------------------------------------------------
 * 4. Pure-GPU Full-Duplex Host-SHM DMA Graph Collectives (AG / RS / AR)
 *
 * Zero-CPU-thread, 100% static CUDA Graph capture+replay safe (and eager safe)
 * full-duplex Host-SHM DMA fast path for large (> 512 KB) AllReduce, AllGather,
 * and ReduceScatter on single-node PCIe/PHB multi-GPU hosts (W = 2..8).
 *
 * Auto-detects NVLink (via CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED == 1
 * across every peer pair, covering V100/A100/H100/B200) and multi-node topologies
 * (via boot_id + verified POSIX SHM open + distinct local device IDs) so NVLink
 * and multi-node deployments automatically keep NCCL with zero overhead.
 * ------------------------------------------------------------------------- */

#define RT_DMA_CAP_DEPTH 4u
#define RT_DMA_CAP_CHUNK (2u << 20)
#define RT_DMA_CAP_CTL_BYTES 40960u
#define RT_DMA_CAP_MAGIC 0x33414D44u /* "DMA3" */
#define RT_DMA_CAP_OFF_UP 0u
#define RT_DMA_CAP_OFF_DN 2048u
#define RT_DMA_CAP_OFF_ABORT 4096u
#define RT_DMA_CAP_OFF_ZC_UP 4160u
#define RT_DMA_CAP_OFF_ZC_RANK_DN 20544u
#define RT_DMA_ZC_MAX_CTAS 32u
#define RT_DMA_ZC_MAX (1u << 20)
#define RT_DMA_ZC_SHIFT 20u

typedef struct {
    struct { volatile uint64_t v; uint8_t pad[56]; } up[RT_DMA_CAP_DEPTH][8];
    struct { volatile uint64_t v; uint8_t pad[56]; } dn[RT_DMA_CAP_DEPTH][8];
    volatile uint32_t abort_flag;
    uint8_t abort_pad[60];
    struct { volatile uint64_t v; uint8_t pad[56]; } zc_up[RT_DMA_ZC_MAX_CTAS][8];
    struct { volatile uint64_t v; uint8_t pad[56]; } zc_rank_dn[8];
    uint8_t pad[RT_DMA_CAP_CTL_BYTES - 21056];
} RtDmaCapCtl;
_Static_assert(sizeof(RtDmaCapCtl) == RT_DMA_CAP_CTL_BYTES, "RtDmaCapCtl size");
_Static_assert(offsetof(RtDmaCapCtl, up) == RT_DMA_CAP_OFF_UP, "RtDmaCapCtl up offset");
_Static_assert(offsetof(RtDmaCapCtl, dn) == RT_DMA_CAP_OFF_DN, "RtDmaCapCtl dn offset");
_Static_assert(offsetof(RtDmaCapCtl, abort_flag) == RT_DMA_CAP_OFF_ABORT, "RtDmaCapCtl abort offset");
_Static_assert(offsetof(RtDmaCapCtl, zc_up) == RT_DMA_CAP_OFF_ZC_UP, "RtDmaCapCtl zc_up offset");
_Static_assert(offsetof(RtDmaCapCtl, zc_rank_dn) == RT_DMA_CAP_OFF_ZC_RANK_DN, "RtDmaCapCtl zc_rank_dn offset");

typedef struct {
    uint32_t magic;
    int32_t rank;
    uint32_t ok;
    uint32_t phase;
    uint32_t eligible_local;
    uint32_t force_local;
    uint32_t zc_ctas;
    uint32_t p2p_direct_mask;
    uint64_t boot_id_lo;
    uint64_t boot_id_hi;
    uint64_t gpu_uuid_lo;
    uint64_t gpu_uuid_hi;
    uint64_t pci_bdf;
    uint64_t chunk_kb;
    uint64_t min_bytes;
    char shm_name[64];
    uint8_t pad[RT_DMA_REC_BYTES - 152];
} RtDmaCapRec;
_Static_assert(sizeof(RtDmaCapRec) == RT_DMA_REC_BYTES &&
               offsetof(RtDmaCapRec, magic) == 0 && offsetof(RtDmaCapRec, rank) == 4 &&
               offsetof(RtDmaCapRec, ok) == 8 && offsetof(RtDmaCapRec, phase) == 12 &&
               offsetof(RtDmaCapRec, eligible_local) == 16 &&
               offsetof(RtDmaCapRec, force_local) == 20 && offsetof(RtDmaCapRec, zc_ctas) == 24 &&
               offsetof(RtDmaCapRec, p2p_direct_mask) == 28 && offsetof(RtDmaCapRec, boot_id_lo) == 32 &&
               offsetof(RtDmaCapRec, boot_id_hi) == 40 && offsetof(RtDmaCapRec, gpu_uuid_lo) == 48 &&
               offsetof(RtDmaCapRec, gpu_uuid_hi) == 56 && offsetof(RtDmaCapRec, pci_bdf) == 64 &&
               offsetof(RtDmaCapRec, chunk_kb) == 72 && offsetof(RtDmaCapRec, min_bytes) == 80 &&
               offsetof(RtDmaCapRec, shm_name) == 88 &&
               RT_DMA_CAP_MAGIC == 0x33414D44u && RT_DMA_CAP_CTL_BYTES == 40960u &&
               RT_DMA_CAP_CHUNK == (1u << 21) && RT_DMA_CAP_DEPTH == 4u,
               "RtDmaCapRec layout and DMA cap constants must match rt_w8c_dist_leaves_a.aln");

typedef struct {
    int state;
    bool tried;
    uint64_t gen;
    uint64_t dma_gen; /* monotonic non-zero generation per live setup; 0 when freed */
    int W, rank, node;
    RtState *st;
    char shm_name[64];
    uint8_t *map;
    size_t bytes;
    bool reg, linked;
    CUdeviceptr dev;
    CUstream s_up, s_dn;
    CUevent ev_fork, ev_up, ev_dn, ev_done, ev_cap_order;
    bool has_ev_done, cap_has_prev;
    /* Frozen collectively-negotiated geometry (never re-read getenv() on hot path) */
    size_t cfg_chunk_bytes;
    unsigned int cfg_zc_ctas;
    size_t cfg_min_bytes;
    bool cfg_has_min_bytes;
    CUdeviceptr dev_stage; /* RT_DMA_CAP_CHUNK bytes VRAM staging for peer shards */
    CUdeviceptr dev_seq;   /* (8 + 32) * u64 seqs + 2 * u32 ZC arrival counters */
    CUmodule mod;
    CUfunction fn_wait_slot;
    CUfunction fn_sig_up;
    CUfunction fn_wait_up;
    CUfunction fn_sig_dn;
    CUfunction fn_red_bf16;
    CUfunction fn_red_f32;
    CUfunction fn_copy_v4;
    CUfunction fn_zc_ag;
    CUfunction fn_zc_red_bf16;
    CUfunction fn_zc_red_f32;
    CUfunction fn_zc_ar_rmsnorm_bf16;
} RtDmaCap;

_Static_assert(RT_MAX_DIST_GROUPS <= 16, "RtCudaGraph.dma_gen capacity");

static RtDmaCap g_dma_cap[RT_MAX_DIST_GROUPS];
static _Atomic uint64_t g_dma_cap_gen_seq = 0;

static inline RtDmaCapCtl *rt_dma_cap_ctl(RtDmaCap *c) { return (RtDmaCapCtl *)c->map; }

static inline size_t rt_dma_cap_slot_off(int r, uint32_t sl) { return (size_t)dma_as_offset(9, r, (int64_t)sl, 0, 0); }
static inline size_t rt_dma_cap_zc_base(int W) { return (size_t)dma_as_offset(10, W, 0, 0, 0); }
static inline size_t rt_dma_cap_zc_off(int W, int r, uint32_t ps) { return (size_t)dma_as_offset(11, W, r, (int64_t)ps, 0); }
static inline size_t rt_dma_cap_total_bytes(int W) { return (size_t)dma_as_offset(12, W, 0, 0, 0); }

/* Pure-Alien PTX emitted into build-time overlay rt_dist_shm_dma_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_dist_shm_dma*.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_dist_shm_dma_ptx.h"
#endif

/* Parses /proc/sys/kernel/random/boot_id into 128 raw bits (fail-closed: returns false on read/parse error or all-zero). */
static bool rt_dma_cap_read_boot_id(uint64_t *lo_out, uint64_t *hi_out) {
    *lo_out = 0ull;
    *hi_out = 0ull;
    int fd = open("/proc/sys/kernel/random/boot_id", O_RDONLY);
    if (fd < 0) return false;
    char buf[64];
    ssize_t n = read(fd, buf, sizeof(buf) - 1);
    close(fd);
    if (n <= 0) return false;
    uint64_t pair[2] = {0, 0};
    if (!dma_as_parse_boot_id((const uint8_t *)buf, (int64_t)n, (uint8_t *)pair, 16)) return false;
    *lo_out = pair[0];
    *hi_out = pair[1];
    return true;
}

static bool rt_dma_cap_check_poison(RtState *st, int pg_id_or_all, char *errcode, char *errbuf, size_t errsz) {
    int lo = (pg_id_or_all >= 0) ? pg_id_or_all : 0;
    int hi = (pg_id_or_all >= 0) ? (pg_id_or_all + 1) : RT_MAX_DIST_GROUPS;
    if (lo < 0) lo = 0;
    if (hi > RT_MAX_DIST_GROUPS) hi = RT_MAX_DIST_GROUPS;
    for (int i = lo; i < hi; ++i) {
        RtDmaCap *c = &g_dma_cap[i];
        if (c->state != RT_DMA_READY || !c->map || (c->st && st && c->st != st)) continue;
        if (__atomic_load_n(&rt_dma_cap_ctl(c)->abort_flag, __ATOMIC_ACQUIRE) != 0u) {
            if (g_dist_groups[i].active && !rt_dist_group_foreign(i)) {
                rt_nccl_abort_comm(&g_dist_groups[i]);
            }
            if (errcode) strcpy(errcode, "ERR_DIST_TIMEOUT");
            if (errbuf && errsz > 0) {
                snprintf(errbuf, errsz, "SHM DMA cap collective timed out or aborted on pg %d (peer absent or stalled)", i);
            }
            return false;
        }
    }
    return true;
}

static bool rt_dma_cap_sync(RtState *st, int pg_id) {
    if (pg_id < 0 || pg_id >= RT_MAX_DIST_GROUPS) return true;
    RtDmaCap *c = &g_dma_cap[pg_id];
    if (c->state != RT_DMA_READY || (c->st && st && c->st != st)) return true;
    bool ok = true;
    RtState *s = c->st ? c->st : st;
    /* Synchronize active stream, ev_done (any prior stream), and DMA side streams FIRST, then inspect abort_flag. */
    if (s && s->is_cuda && s->cu.loaded && !s->poisoned) {
        if (!s->cu.is_capturing && c->has_ev_done && c->ev_done && s->cu.cuEventSynchronize &&
            s->cu.cuEventSynchronize(c->ev_done) != CUDA_SUCCESS) {
            s->poisoned = true;
            ok = false;
        }
        CUstream ss[3] = { s->cu.is_capturing ? NULL : s->cu.stream, c->s_up, c->s_dn };
        if (!rt_dma_sync_streams(s, ss, 3)) ok = false;
    }
    if (!rt_dma_cap_check_poison(s, pg_id, NULL, NULL, 0)) ok = false;
    return ok;
}

static void rt_dma_cap_graph_clear_cap(RtState *st) {
    for (int pg_id = 0; pg_id < RT_MAX_DIST_GROUPS; ++pg_id) {
        if (!st || !g_dma_cap[pg_id].st || g_dma_cap[pg_id].st == st) {
            g_dma_cap[pg_id].cap_has_prev = false;
        }
    }
}

static void rt_dma_cap_graph_release(RtState *st, int slot) {
    if (st && slot > 0 && slot < RT_MAX_CGRAPHS) {
        st->cgraphs[slot].dma_pg_mask = 0u;
        memset(st->cgraphs[slot].dma_gen, 0, sizeof(st->cgraphs[slot].dma_gen));
    }
}

static void rt_dma_cap_graph_note(RtState *st, int pg_id, uint64_t dma_gen) {
    if (!st || !st->cu.is_capturing || dma_gen == 0u) return;
    int slot = st->cu.capturing_gid;
    if (slot <= 0 || slot >= RT_MAX_CGRAPHS || pg_id < 0 || pg_id >= RT_MAX_DIST_GROUPS) return;
    st->cgraphs[slot].dma_gen[pg_id] = dma_gen;
    st->cgraphs[slot].dma_pg_mask |= (1u << pg_id);
}

static bool rt_dma_cap_graph_validate(RtState *st, int slot, char *errcode, char *errbuf, size_t errsz) {
    if (!st || slot <= 0 || slot >= RT_MAX_CGRAPHS) return true;
    const RtCudaGraph *g = &st->cgraphs[slot];
    uint32_t mask = g->dma_pg_mask;
    if (mask == 0u) return true;
    W8cDmaCapGEnt ents[RT_MAX_DIST_GROUPS];
    memset(ents, 0, sizeof(ents));
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) {
        if ((mask & (1u << i)) == 0u) continue;
        RtDmaCap *c = &g_dma_cap[i];
        int64_t fl = (c->map ? 1LL : 0LL) | ((!c->st || c->st == st) ? 2LL : 0LL) |
                     ((g_dist_groups[i].active && !g_dist_groups[i].aborted && !rt_dist_group_foreign(i)) ? 4LL : 0LL) |
                     ((c->map && __atomic_load_n(&rt_dma_cap_ctl(c)->abort_flag, __ATOMIC_ACQUIRE) != 0u) ? 8LL : 0LL);
        ents[i] = (W8cDmaCapGEnt){ (int64_t)g->dma_gen[i], c->state, (int64_t)c->dma_gen, fl };
    }
    int64_t rc = w8c_dma_cap_graph_check((const uint8_t *)ents, (int64_t)sizeof(ents), (int64_t)mask);
    if (rc == 0) return true;
    int pg_id = (rc <= -17) ? (int)(-rc - 17) : (int)(-rc - 1);
    if (rc <= -17) {
        rt_nccl_abort_comm(&g_dist_groups[pg_id]);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT",
                            "SHM DMA cap channel for pg %d timed out or aborted on prior collective", pg_id);
    }
    return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_INVALID",
                        "stale CUDA Graph replay rejected: SHM DMA channel for pg %d was destroyed or recreated", pg_id);
}

static bool rt_dma_cap_graph_ev_op(RtState *st, int slot, CUstream stream, bool is_record,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (!st || st->cu.is_capturing || slot <= 0 || slot >= RT_MAX_CGRAPHS) return true;
    uint32_t mask = st->cgraphs[slot].dma_pg_mask;
    for (int pg_id = 0; mask != 0u && pg_id < RT_MAX_DIST_GROUPS; ++pg_id) {
        if ((mask & (1u << pg_id)) == 0u) continue;
        RtDmaCap *c = &g_dma_cap[pg_id];
        if (c->state != RT_DMA_READY || !c->ev_done) continue;
        if (!is_record) {
            if (c->has_ev_done && (!st->cu.cuStreamWaitEvent || st->cu.cuStreamWaitEvent(stream, c->ev_done, 0u) != CUDA_SUCCESS)) {
                return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "SHM DMA ev_done stream wait failed on pg %d", pg_id);
            }
        } else {
            if (!st->cu.cuEventRecord || st->cu.cuEventRecord(c->ev_done, stream) != CUDA_SUCCESS) {
                st->poisoned = true;
                return rt_dist_errf(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "SHM DMA ev_done event record failed on pg %d", pg_id);
            }
            c->has_ev_done = true;
        }
    }
    return true;
}

static bool rt_dma_cap_graph_wait_ev(RtState *st, int slot, CUstream stream,
                                     char *errcode, char *errbuf, size_t errsz) {
    return rt_dma_cap_graph_ev_op(st, slot, stream, false, errcode, errbuf, errsz);
}

static bool rt_dma_cap_graph_post_launch(RtState *st, int slot, CUstream stream,
                                         char *errcode, char *errbuf, size_t errsz) {
    return rt_dma_cap_graph_ev_op(st, slot, stream, true, errcode, errbuf, errsz);
}

static void rt_dma_cap_free(RtState *st, int pg_id) {
    if (pg_id < 0 || pg_id >= RT_MAX_DIST_GROUPS) return;
    RtDmaCap *c = &g_dma_cap[pg_id];
    if (c->state == RT_DMA_NONE && !c->tried && !c->map && !c->dev_stage && !c->mod) return;
    RtState *s = c->st ? c->st : st;
    if (c->map) __atomic_store_n(&rt_dma_cap_ctl(c)->abort_flag, 1u, __ATOMIC_RELEASE);
    bool cap_blocked = s && (s->cu.is_capturing || s->cu.capture_stuck);
    bool cuda_ok = s && s->is_cuda && s->cu.loaded && !s->poisoned && !cap_blocked;
    if (cuda_ok) {
        if (c->has_ev_done && c->ev_done && s->cu.cuEventSynchronize) (void)s->cu.cuEventSynchronize(c->ev_done);
        CUstream ss[2] = { c->s_up, c->s_dn };
        for (int i = 0; i < 2; ++i)
            if (ss[i]) { (void)s->cu.cuStreamSynchronize(ss[i]); (void)s->cu.cuStreamDestroy_v2(ss[i]); }
        CUevent evs[5] = { c->ev_fork, c->ev_up, c->ev_dn, c->ev_done, c->ev_cap_order };
        for (int i = 0; i < 5; ++i)
            if (evs[i] && s->cu.cuEventDestroy_v2) (void)s->cu.cuEventDestroy_v2(evs[i]);
        if (c->dev_stage && s->cu.cuMemFree_v2) (void)s->cu.cuMemFree_v2(c->dev_stage);
        if (c->dev_seq && s->cu.cuMemFree_v2) (void)s->cu.cuMemFree_v2(c->dev_seq);
        if (c->mod && s->cu.cuModuleUnload) (void)s->cu.cuModuleUnload(c->mod);
    } else if (cap_blocked && c->mod) {
        (void)rt_cublas_defer_stuck_handle((void *)c->mod);
    }
    rt_dist_shm_unmap(c->map, c->bytes, c->reg, c->linked, c->shm_name, cuda_ok, cap_blocked);
    memset(c, 0, sizeof(*c));
}

static bool rt_dma_cap_allgather_rec(RtState *st, RtDistGroup *pg, CUdeviceptr scratch, void *stage,
                                     const RtDmaCapRec *rec, char *errcode, char *errbuf, size_t errsz) {
    return rt_dist_nccl_ag_rec(st, pg, scratch, stage, 0, RT_DMA_REC_BYTES * (size_t)(pg->world_size + 1),
                               RT_DMA_REC_BYTES, rec, false, "SHM DMA cap setup", errcode, errbuf, errsz);
}

typedef struct { uint8_t bytes[16]; } RtDmaCuUuid;
typedef CUresult (*RtDmaFnDevUuid)(RtDmaCuUuid *, CUdevice);
typedef CUresult (*RtDmaFnP2pAttr)(int *, int, CUdevice, CUdevice);

/* Allocation-free bounded-batch P2P scan across all visible peer GPUs. */
static int64_t rt_dma_cap_scan_p2p(RtState *st, const RtDmaCapRec *all, int W, int rk, bool force,
                                   RtDmaFnDevUuid fn_uuid, RtDmaFnP2pAttr fn_p2p) {
    int64_t buf[64 * 3], base = (int64_t)W | ((int64_t)rk << 8) | ((force ? 1LL : 0LL) << 48);
    int64_t an = (int64_t)((size_t)W * RT_DMA_REC_BYTES);
    uint32_t mask = 0u;
    int nd = 0, nr = 0;
    if (fn_uuid && fn_p2p && st->cu.cuDeviceGet && st->cu.cuDeviceGetCount &&
        st->cu.cuDeviceGetCount(&nd) == CUDA_SUCCESS && nd > 1) {
        for (int d = 0; d < nd; ++d) {
            CUdevice dev = 0;
            RtDmaCuUuid u = {{0}};
            int nat = 0;
            if (st->cu.cuDeviceGet(&dev, d) != CUDA_SUCCESS || dev == st->cu.dev ||
                fn_uuid(&u, dev) != CUDA_SUCCESS) continue;
            size_t bi = (size_t)nr * 3u;
            memcpy(&buf[bi], u.bytes, 16);
            buf[bi + 2u] = (fn_p2p(&nat, 3, st->cu.dev, dev) == CUDA_SUCCESS && nat != 0);
            if (++nr == 64) {
                mask = (uint32_t)w8c_dma_cap_match_p2p((const uint8_t *)all, an, (const uint8_t *)buf, 1536,
                                                       base | (64LL << 16) | ((int64_t)(mask & 0xffu) << 49));
                nr = 0;
            }
        }
    }
    return w8c_dma_cap_match_p2p((const uint8_t *)all, an, (const uint8_t *)buf, (int64_t)nr * 24,
                                 base | ((int64_t)nr << 16) | ((int64_t)(mask & 0xffu) << 49));
}

static bool rt_dma_cap_recs_ok(const void *stage, int W, uint32_t magic, uint32_t phase) {
    const uint8_t *all = (const uint8_t *)stage + RT_DMA_REC_BYTES * (size_t)(W + 1);
    return dma_as_cap_recs_ok(all, (int64_t)((size_t)W * RT_DMA_REC_BYTES), (int64_t)W, (int64_t)magic, (int64_t)phase) != 0;
}

static bool rt_dma_cap_setup_abort(RtState *st, int pg_id, uint64_t close_gen,
                                   CUdeviceptr scratch, void *stage, bool rv) {
    if (scratch) (void)st->cu.cuMemFree_v2(scratch);
    free(stage);
    rt_dma_cap_free(st, pg_id);
    RtDmaCap *c = &g_dma_cap[pg_id];
    c->state = RT_DMA_FAILED;
    c->tried = true;
    c->gen = close_gen;
    c->st = st;
    return rv;
}

static bool rt_dma_cap_setup(RtState *st, RtDistGroup *pg, RtDmaCap *c,
                             char *errcode, char *errbuf, size_t errsz) {
    rt_hr_resolve(st);
    uint64_t close_gen = g_dist_close_gen[pg->pg_id];
    /* Collective-only precheck: every rank in a live multi-GPU NCCL group enters Phase 1 together. */
    if (!st || !pg || pg->world_size < 2 || pg->world_size > RT_DMA_MAX_W ||
        !pg->is_nccl || !pg->nccl_comm || !g_nccl.loaded || st->cu.is_mock ||
        !st->cu.cuMemAlloc_v2 || !st->cu.cuMemcpyHtoDAsync_v2 || !st->cu.cuMemcpyDtoHAsync_v2) {
        c->state = RT_DMA_FAILED;
        c->tried = true;
        c->gen = close_gen;
        c->st = st;
        return true;
    }

    if (c->map || c->state != RT_DMA_NONE) rt_dma_cap_free(c->st ? c->st : st, pg->pg_id);
    c->st = st;
    c->W = pg->world_size;
    c->rank = pg->rank;
    c->node = rt_hr_numa_node(st);
    c->gen = close_gen;
    c->state = RT_DMA_FAILED;
    c->tried = true;
    c->bytes = rt_dma_cap_total_bytes(c->W);

    /* Gather all rank-local eligibility & geometry parameters (never return before Phase 1 AllGather!). */
    uint64_t cfg[3] = { 0u, RT_DMA_ZC_MAX_CTAS, UINT64_MAX };
    static const char *const enames[3] = { "ALIEN_ML_SHM_DMA_CHUNK_KB", "ALIEN_ML_SHM_DMA_ZC_CTAS", "ALIEN_ML_SHM_DMA_MIN_BYTES" };
    static const int64_t elos[3] = { 1, 1, 0 }, ehis[3] = { (int64_t)(RT_DMA_CAP_CHUNK >> 10), (int64_t)RT_DMA_ZC_MAX_CTAS, -2 };
    bool env_ok = true;
    for (int i = 0; i < 3; ++i) {
        const char *ev = getenv(enames[i]);
        if (ev && *ev && !dma_as_parse_env_u64((const uint8_t *)ev, (int64_t)strlen(ev), elos[i], ehis[i], (uint8_t *)&cfg[i], 8)) {
            env_ok = false;
        }
    }
    uint64_t cfg_chunk_kb = cfg[0], cfg_min_b = cfg[2];
    uint32_t cfg_zc_ctas = (uint32_t)cfg[1];

    int av[4] = { 0, -1, -1, -1 };
    static const int aids[4] = { 75, 33, 34, 50 };
    bool sm_ok = (st->cu.cuDeviceGetAttribute != NULL);
    for (int i = 0; sm_ok && i < 4; ++i) sm_ok = (st->cu.cuDeviceGetAttribute(&av[i], aids[i], st->cu.dev) == CUDA_SUCCESS);
    sm_ok = sm_ok && av[0] >= 8;
    int pci_bus = av[1], pci_dev = av[2], pci_dom = av[3];

    RtDmaFnDevUuid fn_uuid = NULL;
    if (st->cu.dl_handle) {
        RtDistDlSym usym = { &fn_uuid, "cuDeviceGetUuid_v2", "cuDeviceGetUuid" };
        (void)rt_dist_dl_load(st->cu.dl_handle, &usym, 1);
    }
    uint64_t uuid_lo = 0ull, uuid_hi = 0ull;
    RtDmaCuUuid self_u = {{0}};
    bool uuid_ok = (fn_uuid && fn_uuid(&self_u, st->cu.dev) == CUDA_SUCCESS);
    if (uuid_ok) {
        memcpy(&uuid_lo, self_u.bytes, 8);
        memcpy(&uuid_hi, self_u.bytes + 8, 8);
        uuid_ok = (uuid_lo != 0ull || uuid_hi != 0ull);
    }

    uint64_t boot_lo = 0ull, boot_hi = 0ull;
    bool boot_ok = rt_dma_cap_read_boot_id(&boot_lo, &boot_hi);
    bool syms_ok = (st->cu.dl_handle != NULL &&
                    g_osg.cuMemHostRegister && g_osg.cuMemHostUnregister && g_osg.cuMemHostGetDevicePointer &&
                    st->cu.cuEventCreate && st->cu.cuEventRecord && st->cu.cuEventDestroy_v2 &&
                    st->cu.cuEventSynchronize && st->cu.cuStreamWaitEvent && st->cu.cuStreamCreate &&
                    st->cu.cuStreamDestroy_v2 && st->cu.cuMemcpyDtoDAsync_v2 &&
                    st->cu.cuModuleLoadDataEx && st->cu.cuModuleGetFunction && st->cu.cuModuleUnload &&
                    st->cu.cuLaunchKernel && st->cu.cuMemsetD32Async);
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
    bool ptx_ok = true;
#else
    bool ptx_ok = false;
#endif
    const char *e0 = getenv("ALIEN_ML_SHM_DMA_CAP"), *e1 = getenv("CUDA_DEVICE_MAX_CONNECTIONS"), *e2 = getenv("ALIEN_ML_SHM_DMA_FORCE");
    const char *s0 = (!e0) ? "" : ((strlen(e0) <= 2u) ? e0 : "xx"), *s1 = e1 ? e1 : "", *s2 = (!e2) ? "" : ((strlen(e2) <= 2u) ? e2 : "xx");
    char *etoks[6] = { (char *)"", (char *)"", (char *)"", (char *)s0, (char *)s1, (char *)s2 };
    char ebuf[256], *epbuf = ebuf;
    size_t elen = 0;
    uint32_t espans[6] = {0};
    bool epacked = rt_w8c_pack_toks(etoks, 6, ebuf, sizeof(ebuf), &epbuf, &elen, espans, 3);
    int64_t pci_in[4] = { pci_dom, pci_bus, pci_dev, sm_ok ? 1 : 0 };
    W8cDmaCapPciOut po;
    (void)w8c_dma_cap_pci_env((const uint8_t *)epbuf, (int64_t)elen, (const uint8_t *)espans, (int64_t)sizeof(espans),
                              (const uint8_t *)pci_in, (int64_t)sizeof(pci_in),
                              (epacked && ptx_ok && syms_ok && uuid_ok && boot_ok && env_ok) ? 1 : 0,
                              (uint8_t *)&po, (int64_t)sizeof(po));
    if (epbuf != ebuf) free(epbuf);
    bool eligible_local = (po.eligible != 0), force = (po.force != 0);

    size_t W = (size_t)c->W;
    CUdeviceptr scratch = 0;
    void *stage = calloc(2u * (W + 1), RT_DMA_REC_BYTES);
    if (!stage || st->cu.cuMemAlloc_v2(&scratch, RT_DMA_REC_BYTES * (W + 1)) != CUDA_SUCCESS) {
        rt_nccl_abort_comm(pg);
        rt_dist_abort_group(pg);
        rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "SHM DMA cap setup staging alloc failed");
        return rt_dma_cap_setup_abort(st, pg->pg_id, close_gen, scratch, stage, false);
    }

    bool r0_ok = (pg->rank == 0 && eligible_local)
        ? rt_dist_shm_rank0_create("/alien-dmacap-", pg->pg_id, c->gen, c->bytes, RT_DMA_CAP_CTL_BYTES,
                                   c->shm_name, &c->linked, NULL)
        : eligible_local;
    RtDmaCapRec rec;
    W8cDmaCapRecIn rin = {
        pg->rank, 1, r0_ok ? 1 : 0,
        (eligible_local ? 1 : 0) | ((force ? 1 : 0) << 1) | ((int64_t)cfg_zc_ctas << 8),
        (int64_t)boot_lo, (int64_t)boot_hi, (int64_t)uuid_lo, (int64_t)uuid_hi,
        po.pci_bdf, (int64_t)cfg_chunk_kb, (int64_t)cfg_min_b, 0
    };
    const char *rnm = (pg->rank == 0 && eligible_local) ? c->shm_name : "";
    (void)w8c_dma_cap_rec_init((uint8_t *)&rec, (int64_t)sizeof(rec), (const uint8_t *)&rin, (int64_t)sizeof(rin),
                               (const uint8_t *)rnm, (int64_t)strlen(rnm));
    if (!rt_dma_cap_allgather_rec(st, pg, scratch, stage, &rec, errcode, errbuf, errsz))
        return rt_dma_cap_setup_abort(st, pg->pg_id, close_gen, scratch, stage, false);

    const RtDmaCapRec *all = (const RtDmaCapRec *)((const uint8_t *)stage + RT_DMA_REC_BYTES * (W + 1));
    if (!dma_as_cap_phase1_ok((const uint8_t *)all, (int64_t)(W * RT_DMA_REC_BYTES), (int64_t)c->W))
        return rt_dma_cap_setup_abort(st, pg->pg_id, close_gen, scratch, stage, true);

    /* Peer NVLink UUID scan. */
    RtDmaFnP2pAttr fn_p2p = (RtDmaFnP2pAttr)dlsym(st->cu.dl_handle, "cuDeviceGetP2PAttribute");
    int64_t p2p_res = rt_dma_cap_scan_p2p(st, all, c->W, c->rank, force, fn_uuid, fn_p2p);
    uint32_t p2p_direct_mask = (uint32_t)(p2p_res & 0xffffffffLL);
    bool want_shm = ((p2p_res >> 32) != 0);

    if (want_shm) {
        size_t offs[2] = { rt_dma_cap_slot_off(c->rank, 0), rt_dma_cap_zc_off(c->W, c->rank, 0) };
        size_t lens[2] = { (size_t)RT_DMA_CAP_DEPTH * RT_DMA_CAP_CHUNK, 2u * (size_t)RT_DMA_ZC_MAX };
        c->map = rt_dma_map_peer_shm(all[0].shm_name, sizeof(all[0].shm_name), "/alien-dmacap-", c->bytes,
                                     c->node, offs, lens, 2, pg->rank == 0, RT_DMA_CAP_CTL_BYTES);
    }

    rec.phase = 2;
    rec.ok = (want_shm && c->map != NULL) ? 1u : 0u;
    rec.p2p_direct_mask = p2p_direct_mask;
    if (!rt_dma_cap_allgather_rec(st, pg, scratch, stage, &rec, errcode, errbuf, errsz))
        return rt_dma_cap_setup_abort(st, pg->pg_id, close_gen, scratch, stage, false);
    if (!rt_dma_cap_recs_ok(stage, c->W, RT_DMA_CAP_MAGIC, 2))
        return rt_dma_cap_setup_abort(st, pg->pg_id, close_gen, scratch, stage, true);

    size_t seq_u64s = 8u + RT_DMA_ZC_MAX_CTAS + 3u;
    bool lok = g_osg.cuMemHostRegister(c->map, c->bytes, 0x1u | 0x2u) == CUDA_SUCCESS;
    c->reg = lok;
    lok = lok && g_osg.cuMemHostGetDevicePointer(&c->dev, c->map, 0) == CUDA_SUCCESS &&
          st->cu.cuStreamCreate(&c->s_up, 0x1u) == CUDA_SUCCESS &&
          st->cu.cuStreamCreate(&c->s_dn, 0x1u) == CUDA_SUCCESS;
    CUevent *evs[5] = { &c->ev_fork, &c->ev_up, &c->ev_dn, &c->ev_done, &c->ev_cap_order };
    for (int i = 0; lok && i < 5; ++i) lok = (st->cu.cuEventCreate(evs[i], 0x2u) == CUDA_SUCCESS);
    lok = lok &&
          st->cu.cuMemAlloc_v2(&c->dev_stage, RT_DMA_CAP_CHUNK) == CUDA_SUCCESS &&
          st->cu.cuMemAlloc_v2(&c->dev_seq, seq_u64s * sizeof(uint64_t)) == CUDA_SUCCESS &&
          st->cu.cuMemsetD32Async(c->dev_seq, 0u, 2u * seq_u64s, st->cu.stream) == CUDA_SUCCESS &&
          rt_cuda_sync(st) == CUDA_SUCCESS;
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
    if (lok) {
        const RtDistCuFn cfns[11] = {
            { &c->fn_wait_slot, "alien_dma_wait_slot_free" }, { &c->fn_sig_up, "alien_dma_signal_up" },
            { &c->fn_wait_up, "alien_dma_wait_all_up" }, { &c->fn_sig_dn, "alien_dma_signal_dn" },
            { &c->fn_red_bf16, "alien_dma_red_bf16_v8" }, { &c->fn_red_f32, "alien_dma_red_f32_v4" },
            { &c->fn_copy_v4, "alien_dma_copy_v4" }, { &c->fn_zc_ag, "alien_dma_zc_ag_v4" },
            { &c->fn_zc_red_bf16, "alien_dma_zc_red_bf16_v8" }, { &c->fn_zc_red_f32, "alien_dma_zc_red_f32_v4" },
            { &c->fn_zc_ar_rmsnorm_bf16, "alien_dma_zc_ar_rmsnorm_bf16" }
        };
        lok = rt_dist_cu_load_mod(st, RT_DMA_CAP_PTX, &c->mod, cfns, 11);
    }
#else
    lok = false;
#endif

    rec.phase = 3;
    rec.ok = lok ? 1u : 0u;
    if (!rt_dma_cap_allgather_rec(st, pg, scratch, stage, &rec, errcode, errbuf, errsz))
        return rt_dma_cap_setup_abort(st, pg->pg_id, close_gen, scratch, stage, false);
    bool ok3 = rt_dma_cap_recs_ok(stage, c->W, RT_DMA_CAP_MAGIC, 3);
    (void)st->cu.cuMemFree_v2(scratch);
    free(stage);
    if (c->linked) {
        shm_unlink(c->shm_name);
        c->linked = false;
    }
    if (!ok3) return rt_dma_cap_setup_abort(st, pg->pg_id, close_gen, 0, NULL, true);
    /* Freeze negotiated geometry so the hot path never re-reads getenv(). */
    c->cfg_chunk_bytes = (cfg_chunk_kb > 0u) ? ((size_t)cfg_chunk_kb << 10) : 0u;
    c->cfg_zc_ctas = (unsigned int)cfg_zc_ctas;
    c->cfg_has_min_bytes = (cfg_min_b != UINT64_MAX);
    c->cfg_min_bytes = c->cfg_has_min_bytes ? (size_t)cfg_min_b : 0u;
    c->has_ev_done = false;
    c->dma_gen = atomic_fetch_add_explicit(&g_dma_cap_gen_seq, 1u, memory_order_relaxed) + 1u;
    c->state = RT_DMA_READY;
    c->tried = true;
    return true;
}

static size_t rt_dma_cap_chunk_bytes(const RtDmaCap *c, size_t xfer_bytes, size_t max_chunk) {
    return (size_t)dma_as_cap_chunk_bytes((int64_t)c->cfg_chunk_bytes, (int64_t)xfer_bytes, (int64_t)max_chunk);
}

static bool rt_dma_cap_fork(CudaApi *cu, RtDmaCap *c, CUstream stream) {
    if (cu->cuEventRecord(c->ev_fork, stream) != CUDA_SUCCESS) return false;
    if (cu->cuStreamWaitEvent(c->s_up, c->ev_fork, 0u) != CUDA_SUCCESS) return false;
    if (cu->cuStreamWaitEvent(c->s_dn, c->ev_fork, 0u) != CUDA_SUCCESS) {
        /* Clean up partial s_up fork so CUDA Graph capture never leaves a dangling unjoined stream. */
        if (cu->cuEventRecord(c->ev_up, c->s_up) == CUDA_SUCCESS) {
            (void)cu->cuStreamWaitEvent(stream, c->ev_up, 0u);
        }
        return false;
    }
    return true;
}

/* Rank-invariant adaptive CTA count (1..16, clamped to collectively agreed cfg_zc_ctas). */
static unsigned int rt_dma_cap_zc_nctas(const RtDmaCap *c, size_t xfer_b) {
    return (unsigned int)dma_as_cap_zc_nctas((int64_t)c->cfg_zc_ctas, (int64_t)xfer_b);
}

/* Unified zero-copy kernel launcher (kind 0=AG, 1=RED/RS, 2=AR+RMSNorm) with rank-invariant CTA count. */
static bool rt_dma_cap_launch_zc(RtState *st, RtDmaCap *c, int kind, CUdeviceptr in_ptr, CUdeviceptr res_ptr,
                                 CUdeviceptr w_ptr, CUdeviceptr out_ptr, uint64_t a0, uint64_t a1,
                                 bool bf16, int op_code, uint32_t is_rs, float eps, uint64_t tmo_ns, CUstream stream) {
    CUdeviceptr ctl_p = c->dev, zbase = c->dev + rt_dma_cap_zc_base(c->W), seq_p = c->dev_seq + 8u * sizeof(uint64_t);
    uint32_t rk = (uint32_t)c->rank, wd = (uint32_t)c->W, op = (uint32_t)op_code;
    uint64_t sh64 = a0, nv = a0 / 16u;
    float sc = (op_code == 1) ? (1.0f / (float)c->W) : 1.0f;
    size_t xfer_b = (kind == 2) ? (size_t)(a0 * a1 * 2ull) : ((kind == 1 && is_rs) ? (size_t)a0 * (size_t)(c->W - 1) : (size_t)a0);
    unsigned int nctas = rt_dma_cap_zc_nctas(c, xfer_b);
    CUfunction fn = (kind == 0) ? c->fn_zc_ag : ((kind == 2) ? c->fn_zc_ar_rmsnorm_bf16 : (bf16 ? c->fn_zc_red_bf16 : c->fn_zc_red_f32));
    void *p_ag[10] = { &in_ptr, &out_ptr, &ctl_p, &zbase, &seq_p, &sh64, &nv, &rk, &wd, &tmo_ns };
    void *p_rd[13] = { &in_ptr, &out_ptr, &ctl_p, &zbase, &seq_p, &sh64, &nv, &rk, &wd, &op, &sc, &is_rs, &tmo_ns };
    void *p_rm[13] = { &in_ptr, &res_ptr, &w_ptr, &out_ptr, &ctl_p, &zbase, &seq_p, &a0, &a1, &rk, &wd, &eps, &tmo_ns };
    void **params = (kind == 0) ? p_ag : ((kind == 1) ? p_rd : p_rm);
    return st->cu.cuLaunchKernel(fn, nctas, 1u, 1u, 256u, 1u, 1u, 0u, stream, params, NULL) == CUDA_SUCCESS;
}

/* Lazily loads the per-RtState fallback RMSNorm module outside CUDA Graph capture. */
static bool rt_dma_rmsnorm_ensure_fn(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_mock) return false;
    if (st->cu.dma_rmsnorm_fn) return true;
    if (st->cu.dma_rmsnorm_failed || st->cu.is_capturing) return false;
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
    const RtDistCuFn fn_spec = { &st->cu.dma_rmsnorm_fn, "alien_dma_rmsnorm_bf16" };
    if (st->cu.dma_rmsnorm_mod) {
        if (st->cu.cuModuleGetFunction &&
            st->cu.cuModuleGetFunction(&st->cu.dma_rmsnorm_fn, st->cu.dma_rmsnorm_mod, fn_spec.name) == CUDA_SUCCESS) return true;
    } else if (rt_dist_cu_load_mod(st, RT_DMA_CAP_PTX, &st->cu.dma_rmsnorm_mod, &fn_spec, 1)) {
        return true;
    }
#endif
    st->cu.dma_rmsnorm_fn = NULL;
    st->cu.dma_rmsnorm_failed = true;
    return false;
}

/* Returns true iff every rank in pg unanimously advertised fallback RMSNorm PTX during DIST_INIT
 * (independent of SHM DMA / NVLink fallback, valid across all world sizes and inside CUDA Graph capture)
 * and this rank's RMSNorm function handle is loaded. */
static bool rt_dma_rmsnorm_group_ready(RtState *st, RtDistGroup *pg) {
    if (pg && pg->is_nccl && (pg->ptx_group_caps & RT_DIST_CAP_FB_RMSNORM) == 0u) {
        return false;
    }
    return rt_dma_rmsnorm_ensure_fn(st);
}

/* Pre-warms per-RtState fallback RMSNorm module prior to cuStreamBeginCapture_v2 only when THIS context
 * owns an active distributed process group (never triggers DMA JIT on unrelated single-GPU contexts). */
static void rt_dma_rmsnorm_prepare_capture(RtState *st) {
    if (!st || st->cu.dma_rmsnorm_fn || st->cu.dma_rmsnorm_failed) return;
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) {
        if (rt_dist_group_live(i)) {
            (void)rt_dma_rmsnorm_ensure_fn(st);
            return;
        }
    }
}

static bool rt_dma_cap_launch_rmsnorm_fb(RtState *st, int pg_id, const char *ar_path,
                                         CUdeviceptr in_ptr, CUdeviceptr res_ptr,
                                         CUdeviceptr w_ptr, CUdeviceptr out_ptr, uint64_t rows, uint64_t cols,
                                         float eps, CUstream stream) {
    if (!rt_dma_rmsnorm_ensure_fn(st)) return false;
    CUdeviceptr abort_p = 0u;
    uint32_t abort_exp = 0u;
    if (ar_path && pg_id >= 0 && pg_id < RT_MAX_DIST_GROUPS) {
        if (strcmp(ar_path, "shm_dma") == 0 && g_dma_cap[pg_id].state == RT_DMA_READY && g_dma_cap[pg_id].dev_seq) {
            abort_p = g_dma_cap[pg_id].dev_seq + 328u;
        } else if (strcmp(ar_path, "p2p") == 0 && g_dist_groups[pg_id].active &&
                   g_dist_groups[pg_id].p2p_ar_ready && g_nccl_p2p.ctrl_dev[pg_id]) {
            abort_p = g_nccl_p2p.ctrl_dev[pg_id];
            abort_exp = g_dist_groups[pg_id].p2p_gen;
        }
    }
    W8cDmaCapGridOut gp;
    (void)w8c_dma_cap_grid_plan(1LL | (1LL << 8), 0, (int64_t)rows, 0, (uint8_t *)&gp, (int64_t)sizeof(gp));
    void *params[9] = { &in_ptr, &res_ptr, &w_ptr, &out_ptr, &rows, &cols, &eps, &abort_p, &abort_exp };
    return st->cu.cuLaunchKernel(st->cu.dma_rmsnorm_fn, (unsigned)gp.blocks, 1u, 1u, (unsigned)gp.threads,
                                 1u, 1u, 0u, stream, params, NULL) == CUDA_SUCCESS;
}

/* Launches 1x1 control kernel: kind 0=wait_slot, 1=sig_up, 2=wait_up, 3=sig_dn. */
static bool rt_dma_cap_launch_ctl(RtState *st, RtDmaCap *c, int kind, uint32_t slot, bool wait_self, uint64_t tmo_ns) {
    CUdeviceptr ctl_p = c->dev, seq_p = c->dev_seq;
    uint32_t rk = (uint32_t)c->rank, wd = (uint32_t)c->W, skip = wait_self ? wd : rk;
    CUfunction fn = (kind == 0) ? c->fn_wait_slot : ((kind == 1) ? c->fn_sig_up : ((kind == 2) ? c->fn_wait_up : c->fn_sig_dn));
    CUstream s = (kind <= 1) ? c->s_up : c->s_dn;
    void *p_ws[6] = { &ctl_p, &seq_p, &slot, &rk, &wd, &tmo_ns };
    void *p_wu[6] = { &ctl_p, &seq_p, &slot, &wd, &skip, &tmo_ns };
    void *p_sg[4] = { &ctl_p, &seq_p, &slot, &rk };
    void **params = (kind == 0) ? p_ws : ((kind == 2) ? p_wu : p_sg);
    return st->cu.cuLaunchKernel(fn, 1u, 1u, 1u, 1u, 1u, 1u, 0u, s, params, NULL) == CUDA_SUCCESS;
}

static bool rt_dma_cap_launch_red(RtState *st, RtDmaCap *c, const CUdeviceptr ptrs[8], CUdeviceptr dst,
                                  size_t bytes, bool bf16, int op_code, uint32_t slot) {
    W8cDmaCapGridOut gp;
    (void)w8c_dma_cap_grid_plan(2LL | ((int64_t)c->W << 8), (int64_t)bytes, 0, 0, (uint8_t *)&gp, (int64_t)sizeof(gp));
    if (gp.nv == 0) return rt_dma_cap_launch_ctl(st, c, 3, slot, false, 0);
    uint64_t nv = (uint64_t)gp.nv;
    CUdeviceptr p0 = ptrs[0], p1 = ptrs[1], p2 = ptrs[2], p3 = ptrs[3];
    CUdeviceptr p4 = ptrs[4], p5 = ptrs[5], p6 = ptrs[6], p7 = ptrs[7];
    uint32_t wd = (uint32_t)c->W, op = (uint32_t)op_code, rk = (uint32_t)c->rank;
    float sc = (op_code == 1) ? (1.0f / (float)c->W) : 1.0f;
    CUdeviceptr ctl_p = c->dev, seq_p = c->dev_seq;
    void *params[17] = {
        &p0, &p1, &p2, &p3, &p4, &p5, &p6, &p7,
        &dst, &nv, &wd, &op, &sc, &ctl_p, &seq_p, &slot, &rk
    };
    return st->cu.cuLaunchKernel(bf16 ? c->fn_red_bf16 : c->fn_red_f32, (unsigned)gp.blocks, 1u, 1u,
                                 (unsigned)gp.threads, 1u, 1u, 0u, c->s_dn, params, NULL) == CUDA_SUCCESS;
}

static bool rt_dma_cap_launch_copy_v4(RtState *st, RtDmaCap *c, CUdeviceptr src, CUdeviceptr dst,
                                      size_t nbytes, CUstream s) {
    W8cDmaCapGridOut gp;
    (void)w8c_dma_cap_grid_plan(3LL | ((int64_t)c->W << 8), (int64_t)nbytes, 0, 0, (uint8_t *)&gp, (int64_t)sizeof(gp));
    if (gp.nv == 0) return true;
    uint64_t nv = (uint64_t)gp.nv;
    CUdeviceptr seq_p = c->dev_seq;
    void *params[4] = { &src, &dst, &nv, &seq_p };
    return st->cu.cuLaunchKernel(c->fn_copy_v4, (unsigned)gp.blocks, 1u, 1u, (unsigned)gp.threads,
                                 1u, 1u, 0u, s, params, NULL) == CUDA_SUCCESS;
}

/* Always join both side streams back to caller stream even on error (prevents error 904). */
static bool rt_dma_cap_join(CudaApi *cu, RtDmaCap *c, CUstream stream, bool ok) {
    bool j_ok = (cu->cuEventRecord(c->ev_up, c->s_up) == CUDA_SUCCESS &&
                 cu->cuEventRecord(c->ev_dn, c->s_dn) == CUDA_SUCCESS &&
                 cu->cuStreamWaitEvent(stream, c->ev_up, 0u) == CUDA_SUCCESS &&
                 cu->cuStreamWaitEvent(stream, c->ev_dn, 0u) == CUDA_SUCCESS);
    return ok && j_ok;
}

/* Emits one full-duplex pipelined AG (mode=0), RS (mode=1), or W=2 AR2 (mode=2) pass on stream. */
static bool rt_dma_cap_emit_pass(RtState *st, RtDmaCap *c, int mode, CUdeviceptr in_ptr, CUdeviceptr out_ptr,
                                 size_t total_b, bool skip_local_d2d, bool bf16, int op_code,
                                 uint64_t tmo_ns, CUstream stream) {
    CudaApi *cu = &st->cu;
    if (!rt_dma_cap_fork(cu, c, stream)) return false;
    bool ok = true;
    size_t max_sub = (mode == 1) ? ((RT_DMA_CAP_CHUNK / (size_t)(c->W - 1)) & ~(size_t)4095u) : RT_DMA_CAP_CHUNK;
    size_t ch = rt_dma_cap_chunk_bytes(c, total_b, max_sub);
    size_t nch = (total_b + ch - 1u) / ch;
    for (size_t k = 0; ok && k < nch; ++k) {
        W8cDmaCapStepIn sin = {
            mode, c->rank, c->W, (int64_t)k, (int64_t)ch, (int64_t)max_sub, (int64_t)total_b,
            (int64_t)in_ptr, (int64_t)out_ptr, (int64_t)c->dev_stage
        };
        W8cDmaCapStepOut so;
        ok = (w8c_dma_cap_emit_step((const uint8_t *)&sin, (int64_t)sizeof(sin),
                                    (uint8_t *)&so, (int64_t)sizeof(so)) == 0) &&
             rt_dma_cap_launch_ctl(st, c, 0, (uint32_t)so.slot, false, tmo_ns);
        uint32_t slot = (uint32_t)so.slot;
        size_t my_slot_off = rt_dma_cap_slot_off(c->rank, slot);
        if (ok && mode == 0) {
            ok = cu->cuMemcpyDtoHAsync_v2(c->map + my_slot_off, in_ptr + (size_t)so.off, (size_t)so.clen, c->s_up) == CUDA_SUCCESS &&
                 rt_dma_cap_launch_ctl(st, c, 1, slot, false, 0) &&
                 rt_dma_cap_launch_ctl(st, c, 2, slot, false, tmo_ns);
            if (ok && k == 0u && !skip_local_d2d && out_ptr + (size_t)c->rank * total_b != in_ptr) {
                ok = rt_dma_cap_launch_copy_v4(st, c, in_ptr, out_ptr + (size_t)c->rank * total_b, total_b, c->s_dn);
            }
            for (int64_t i = 0; ok && i < so.n_steps; ++i) {
                int src = (int)so.pr[i];
                ok = cu->cuMemcpyHtoDAsync_v2(c->dev_stage, c->map + rt_dma_cap_slot_off(src, slot),
                                              (size_t)so.clen, c->s_dn) == CUDA_SUCCESS &&
                     rt_dma_cap_launch_copy_v4(st, c, c->dev_stage, out_ptr + (size_t)src * total_b + (size_t)so.off,
                                               (size_t)so.clen, c->s_dn);
            }
            if (ok) ok = rt_dma_cap_launch_ctl(st, c, 3, slot, false, 0);
        } else if (ok && mode == 1) {
            for (int64_t i = 0; ok && i < so.n_steps; ++i) {
                int owner = (c->rank + (int)i + 1) % c->W;
                ok = cu->cuMemcpyDtoHAsync_v2(c->map + my_slot_off + (size_t)so.u[i],
                                              in_ptr + (size_t)owner * total_b + (size_t)so.off,
                                              (size_t)so.clen, c->s_up) == CUDA_SUCCESS;
            }
            if (ok) ok = rt_dma_cap_launch_ctl(st, c, 1, slot, false, 0) && rt_dma_cap_launch_ctl(st, c, 2, slot, false, tmo_ns);
            CUdeviceptr ptrs[8] = {0};
            for (int q = 0; q < c->W; ++q) ptrs[q] = (CUdeviceptr)so.pr[q];
            for (int64_t i = 0; ok && i < so.n_steps; ++i) {
                int src = (c->rank + (int)i + 1) % c->W;
                ok = cu->cuMemcpyHtoDAsync_v2(ptrs[src], c->map + rt_dma_cap_slot_off(src, slot) + (size_t)so.d[i],
                                              (size_t)so.clen, c->s_dn) == CUDA_SUCCESS;
            }
            if (ok) ok = rt_dma_cap_launch_red(st, c, ptrs, out_ptr + (size_t)so.off, (size_t)so.clen, bf16, op_code, slot);
        } else if (ok) {
            int peer = (int)so.peer0;
            ok = cu->cuMemcpyDtoHAsync_v2(c->map + my_slot_off, in_ptr + (size_t)so.off, (size_t)so.clen, c->s_up) == CUDA_SUCCESS &&
                 rt_dma_cap_launch_ctl(st, c, 1, slot, false, 0) &&
                 rt_dma_cap_launch_ctl(st, c, 2, slot, (in_ptr == out_ptr), tmo_ns) &&
                 cu->cuMemcpyHtoDAsync_v2(c->dev_stage, c->map + rt_dma_cap_slot_off(peer, slot),
                                          (size_t)so.clen, c->s_dn) == CUDA_SUCCESS;
            if (ok) {
                CUdeviceptr ptrs[8] = { (CUdeviceptr)so.pr[0], (CUdeviceptr)so.pr[1], 0, 0, 0, 0, 0, 0 };
                ok = rt_dma_cap_launch_red(st, c, ptrs, out_ptr + (size_t)so.off, (size_t)so.clen, bf16, op_code, slot);
            }
        }
    }
    return rt_dma_cap_join(cu, c, stream, ok);
}

/* Shared channel entry & setup gate for rt_dma_cap_coll / rt_dma_cap_ar_rmsnorm (abort_flag checked AFTER eligibility).
 * Returns: 1 = ready (*c_out set), 0 = fallback to NCCL, -1 = error. */
static int rt_dma_cap_enter(RtState *st, RtDistGroup *pg, RtDmaCap **c_out,
                            char *errcode, char *errbuf, size_t errsz) {
    if (!st || !pg || pg->world_size < 2 || pg->world_size > RT_DMA_MAX_W) return 0;
    if (pg->owner && pg->owner != st) return 0;
    RtDmaCap *c = &g_dma_cap[pg->pg_id];
    uint64_t close_gen = g_dist_close_gen[pg->pg_id];
    int64_t fl = (c->tried ? 1LL : 0LL) | ((!c->st || c->st == st) ? 2LL : 0LL) |
                 (st->cu.is_capturing ? 4LL : 0LL);
    int64_t er = w8c_dma_cap_entry_route(c->state, (int64_t)c->gen, (int64_t)close_gen, fl);
    if (er == 0) return 0;
    /* Run collective negotiation ONCE per process group BEFORE checking any rank-local env vars or size thresholds,
     * so no rank can unilaterally skip Phase 1 ncclAllGather when env vars differ across ranks. */
    if (er == 1) {
        if (!rt_dma_cap_setup(st, pg, c, errcode, errbuf, errsz)) return -1;
        if (c->state != RT_DMA_READY || c->gen != close_gen) return 0;
    }
    *c_out = c;
    return 1;
}

/* Checks abort_flag ONLY after collective/rmsnorm eligibility is confirmed (so ineligible ops still fall back to NCCL). */
static bool rt_dma_cap_check_abort(RtState *st, RtDistGroup *pg, RtDmaCap *c,
                                   char *errcode, char *errbuf, size_t errsz) {
    bool ab = (c->map && __atomic_load_n(&rt_dma_cap_ctl(c)->abort_flag, __ATOMIC_ACQUIRE) != 0u);
    int64_t fl = 3LL | (st->cu.is_capturing ? 4LL : 0LL) | (ab ? 8LL : 0LL);
    if (w8c_dma_cap_entry_route(c->state, (int64_t)c->gen, (int64_t)g_dist_close_gen[pg->pg_id], fl) < 0) {
        if (!st->cu.is_capturing) rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_TIMEOUT", "SHM DMA cap channel faulted on prior collective");
    }
    return true;
}

/* Serializes concurrent eager streams / graph replays via ev_done, AND intra-capture branches via ev_cap_order. */
static bool rt_dma_cap_wait_order(RtState *st, RtDmaCap *c, CUstream stream,
                                  char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.is_capturing) {
        if (c->cap_has_prev && c->ev_cap_order && st->cu.cuStreamWaitEvent(stream, c->ev_cap_order, 0u) != CUDA_SUCCESS) {
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "SHM DMA cap ev_cap_order stream wait failed");
        }
    } else if (c->has_ev_done && c->ev_done && st->cu.cuStreamWaitEvent(stream, c->ev_done, 0u) != CUDA_SUCCESS) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "SHM DMA cap ev_done stream wait failed");
    }
    return true;
}

static bool rt_dma_cap_record_order(RtState *st, RtDistGroup *pg, RtDmaCap *c, CUstream stream,
                                    char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.is_capturing) {
        if (c->ev_cap_order) {
            if (st->cu.cuEventRecord(c->ev_cap_order, stream) != CUDA_SUCCESS) {
                return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "SHM DMA cap ev_cap_order event record failed");
            }
            c->cap_has_prev = true;
        }
        rt_dma_cap_graph_note(st, pg->pg_id, c->dma_gen);
    } else if (c->ev_done) {
        if (st->cu.cuEventRecord(c->ev_done, stream) != CUDA_SUCCESS) {
            st->poisoned = true;
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "SHM DMA cap ev_done event record failed");
        }
        c->has_ev_done = true;
    }
    return true;
}

/* Capture-safe & eager Full-Duplex Host-SHM DMA collective router for rt_streams_nccl_capture_op.
 * Returns: 1 = executed via Host-SHM DMA, 0 = not eligible / fallback to NCCL, -1 = error (errcode set). */
static int rt_dma_cap_coll(RtState *st, RtDistGroup *pg, int kind, const RtSlot *in, RtSlot *out,
                           int op_code, CUstream stream, char *errcode, char *errbuf, size_t errsz) {
    if (!in || !out) return 0;
    RtDmaCap *c = NULL;
    int er = rt_dma_cap_enter(st, pg, &c, errcode, errbuf, errsz);
    if (er <= 0) return er;
    int W = pg->world_size;
    DmaCollPlanIn pin = { W, kind, (int64_t)in->dtype, op_code, (int64_t)(in->dev_ptr | out->dev_ptr),
                          (int64_t)in->nbytes, (int64_t)out->nbytes, c->cfg_has_min_bytes ? 1 : 0, (int64_t)c->cfg_min_bytes };
    int64_t route = dma_as_cap_coll_route((const uint8_t *)&pin, (int64_t)sizeof(pin));
    if (route == 0) return 0;
    if (!rt_dma_cap_check_abort(st, pg, c, errcode, errbuf, errsz)) return -1;
    if (!rt_dma_cap_wait_order(st, c, stream, errcode, errbuf, errsz)) return -1;

    W8cDmaCapGridOut gp;
    (void)w8c_dma_cap_grid_plan((int64_t)W << 8, 0, 0, pg->timeout_ms, (uint8_t *)&gp, (int64_t)sizeof(gp));
    uint64_t tmo_ns = (uint64_t)gp.tmo_ns;
    bool bf16 = (in->dtype == DT_BF16), ok = false;
    if (route == 1) ok = rt_dma_cap_launch_zc(st, c, 0, in->dev_ptr, 0, 0, out->dev_ptr, in->nbytes, 0, false, 0, 0u, 0.0f, tmo_ns, stream);
    else if (route == 2) ok = rt_dma_cap_emit_pass(st, c, 0, in->dev_ptr, out->dev_ptr, in->nbytes, false, false, 0, tmo_ns, stream);
    else if (route == 3) ok = rt_dma_cap_launch_zc(st, c, 1, in->dev_ptr, 0, 0, out->dev_ptr, out->nbytes, 0, bf16, op_code, 1u, 0.0f, tmo_ns, stream);
    else if (route == 4) ok = rt_dma_cap_emit_pass(st, c, 1, in->dev_ptr, out->dev_ptr, out->nbytes, false, bf16, op_code, tmo_ns, stream);
    else if (route == 5) ok = rt_dma_cap_launch_zc(st, c, 1, in->dev_ptr, 0, 0, out->dev_ptr, in->nbytes, 0, bf16, op_code, 0u, 0.0f, tmo_ns, stream);
    else if (route == 6) ok = rt_dma_cap_emit_pass(st, c, 2, in->dev_ptr, out->dev_ptr, in->nbytes, false, bf16, op_code, tmo_ns, stream);
    else {
        size_t sh_b = in->nbytes / (size_t)W;
        CUdeviceptr mid = out->dev_ptr + (size_t)c->rank * sh_b;
        ok = (route == 7)
            ? (rt_dma_cap_launch_zc(st, c, 1, in->dev_ptr, 0, 0, mid, sh_b, 0, bf16, op_code, 1u, 0.0f, tmo_ns, stream) &&
               rt_dma_cap_launch_zc(st, c, 0, mid, 0, 0, out->dev_ptr, sh_b, 0, false, 0, 0u, 0.0f, tmo_ns, stream))
            : (rt_dma_cap_emit_pass(st, c, 1, in->dev_ptr, mid, sh_b, false, bf16, op_code, tmo_ns, stream) &&
               rt_dma_cap_emit_pass(st, c, 0, mid, out->dev_ptr, sh_b, true, false, 0, tmo_ns, stream));
    }
    if (!ok) {
        __atomic_store_n(&rt_dma_cap_ctl(c)->abort_flag, 1u, __ATOMIC_RELEASE);
        rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "SHM DMA cap collective kind=%d failed", kind);
        return -1;
    }
    return rt_dma_cap_record_order(st, pg, c, stream, errcode, errbuf, errsz) ? 1 : -1;
}

/* Capture-safe & eager Zero-Copy Fused AllReduce_sum + optional Residual + RMSNorm (BF16).
 * Returns: 1 = executed via fused ZC kernel, 0 = ineligible (caller falls back to AR + RMSNorm), -1 = error. */
static int rt_dma_cap_ar_rmsnorm(RtState *st, RtDistGroup *pg, const RtSlot *in, const RtSlot *res,
                                 const RtSlot *weight, RtSlot *out, uint64_t rows, uint64_t cols, float eps,
                                 CUstream stream, char *errcode, char *errbuf, size_t errsz) {
    if (!in || !weight || !out) return 0;
    RtDmaCap *c = NULL;
    int er = rt_dma_cap_enter(st, pg, &c, errcode, errbuf, errsz);
    if (er <= 0) return er;
    DmaRmsCheckIn rin = { pg->world_size, (int64_t)in->dtype, (int64_t)weight->dtype, (int64_t)out->dtype,
                          res ? (int64_t)res->dtype : -1, (int64_t)rows, (int64_t)cols, (int64_t)in->nbytes,
                          (int64_t)(in->dev_ptr | weight->dev_ptr | out->dev_ptr | (res ? res->dev_ptr : 0u)) };
    if (!dma_as_cap_rmsnorm_ok((const uint8_t *)&rin, (int64_t)sizeof(rin))) return 0;
    if (!rt_dma_cap_check_abort(st, pg, c, errcode, errbuf, errsz)) return -1;
    if (!rt_dma_cap_wait_order(st, c, stream, errcode, errbuf, errsz)) return -1;

    W8cDmaCapGridOut gp;
    (void)w8c_dma_cap_grid_plan((int64_t)pg->world_size << 8, 0, 0, pg->timeout_ms, (uint8_t *)&gp, (int64_t)sizeof(gp));
    if (!rt_dma_cap_launch_zc(st, c, 2, in->dev_ptr, res ? res->dev_ptr : 0u, weight->dev_ptr, out->dev_ptr,
                              rows, cols, true, 0, 0u, eps, (uint64_t)gp.tmo_ns, stream)) {
        __atomic_store_n(&rt_dma_cap_ctl(c)->abort_flag, 1u, __ATOMIC_RELEASE);
        rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "SHM DMA cap fused AllReduce+RMSNorm launch failed");
        return -1;
    }
    return rt_dma_cap_record_order(st, pg, c, stream, errcode, errbuf, errsz) ? 1 : -1;
}

#endif /* ALIEN_ML_RT_DIST_SHM_DMA_H */
