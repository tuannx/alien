#ifndef ALIEN_ML_RT_DIST_FAST_H
#define ALIEN_ML_RT_DIST_FAST_H

/* rt_dist_fast.h -- one-op schedule exchange for small NCCL collectives (persist-dist C2).
 *
 * C1's S7 preflight cost every synchronous NCCL collective a second, blocking NCCL op: a slot
 * allocation, a synchronous HtoD of the 32 B record, an all-gather, a bounded wait and a synchronous
 * DtoH. On this 4x A100 PCIe box that is ~42 us of NCCL + host time against ~28 us for a 4 B
 * all-reduce itself, so small-message TP collectives paid for two NCCL ops.
 *
 * The exchange keeps the C1 safety model (every rank verifies every rank's schedule record before
 * any result is used; mismatches abort the group; one rank's local rejection fails every rank and
 * keeps the group healthy) but makes it cheaper and lets small payloads ride along:
 *
 *  - Every NCCL-group collective starts with ONE fixed-count ncclAllGather of a block of
 *    RT_FX_HDR + pg->fx_mode_cap bytes per rank. fx_mode_cap is group state updated identically on
 *    every rank from the verified records of the previous exchange (it tracks the payload size of
 *    the last inline-eligible collective), so all ranks always issue the same NCCL count: schedule
 *    mismatches and poisoned (locally rejected) records are detected exactly as before, and a
 *    rejecting rank that does not even know the tensor size can still join.
 *  - Inline path: an ALLREDUCE (sum/mean/max on f32/f64/f16/bf16/i32/i64) or ALLTOALL whose payload
 *    fits in fx_mode_cap travels inside the block. The result is produced on device right after the
 *    all-gather (a PTX reduce kernel over the W blocks, or a 2D copy picking this rank's chunk), and
 *    is only handed back once the records verified. One NCCL op instead of two. C3 adds equal-count
 *    ALLGATHER (every block's payload, in rank order) and BROADCAST (the root block's payload; other
 *    blocks carry only the header), both through the same gated chunk-pick kernel.
 *  - C3 deferred schedule audit of the S11 async collectives (see the section before the end of this
 *    file): their records are folded into a per-group running hash compared at the next verified
 *    exchange, plus a lane audit on the group's comm stream every ALIEN_ML_DIST_ASYNC_AUDIT (16) async
 *    collectives, read at the next comm-lane host sync.
 *  - Large path: header-only block, then the real NCCL op, exactly like C1 but without the
 *    synchronous copies or slot churn (pinned header staging, persistent device blocks).
 *  - Opt-in trusted path (ALIEN_ML_DIST_TRUSTED_BYTES=n, default 0 = off): ALLREDUCE / ALLTOALL of
 *    at most n bytes skip the exchange entirely. Each rank folds the skipped schedule records into
 *    a running hash that the next verified exchange compares (forced at least every
 *    RT_FX_AUDIT_EVERY trusted collectives), so a diverged schedule is still reported
 *    (ERR_DIST_SCHEDULE_MISMATCH, group aborted). The thresholds are negotiated (minimum over
 *    ranks) through the verified records, so an inconsistent environment cannot desynchronize
 *    NCCL counts. Trade-off, documented in docs/ML-GUIDE.md: a mismatched trusted collective can
 *    hang until the group timeout (bounded, then aborted), and a rank that rejects a trusted
 *    collective locally makes its peers time out instead of failing together.
 *
 * Knobs (read once): ALIEN_ML_DIST_FAST_EXCHANGE=0 restores the C1 preflight (every rank must agree;
 * a mixed group fails its first collective with ERR_DIST_SCHEDULE_MISMATCH or ERR_DIST_TIMEOUT and
 * aborts), ALIEN_ML_DIST_INLINE_BYTES (default 32768, 0 disables inline payloads, max 1 MiB),
 * ALIEN_ML_DIST_TRUSTED_BYTES (default 0), ALIEN_ML_DIST_ASYNC_AUDIT (default 16, 0 = no lane audits;
 * negotiated at the group's first verified exchange, the default before that).
 *
 * Included by rt_dist.h after the group/record definitions. */

#include <stddef.h>

#ifndef ALIEN_ML_HAVE_DIST_LLM_LEAVES
#error "rt_dist_fast.h requires -DALIEN_ML_HAVE_DIST_LLM_LEAVES and rt_dist_llm_leaves.o"
#endif

#define RT_FX_MAGIC 0x31584641u /* "AFX1" */
#define RT_FX_HDR 128u
#define RT_FX_INLINE_DEFAULT 32768u
#define RT_FX_INLINE_LIMIT (1u << 20)
#define RT_FX_TRUST_LIMIT (1u << 30)
#define RT_FX_AUDIT_EVERY 64u
#define RT_FX_INLINE_BUDGET ((size_t)128u << 10)
#define RT_FX_MIN_BLOCKS 9 /* device blocks sized for at least W = 8 so small groups never regrow */
#define RT_FX_FLAG_INLINE 1u
#define RT_FX_FLAG_LANE_AUDIT 2u /* a lane-audit exchange block (header only, on a group's comm lane) */

/* Deferred schedule audit of collectives that run WITHOUT a verified exchange (persist-dist C3): the
 * S11 async verbs and the fused async bucket. Record kinds are disjoint from the synchronous op codes. */
#define RT_FX_AUDIT_ASYNC 0x100   /* + NCCL kind: 1 allreduce, 2 allgather, 3 reducescatter, 4 broadcast */
#define RT_FX_AUDIT_BUCKET 0x110  /* fused NCCL_BUCKET_ALLREDUCE(_OUT)_ASYNC */
#define RT_FX_OP_LANE_AUDIT 0x120 /* DistPreflight.op_code of a lane-audit block */
#define RT_FX_LANE_AUDIT_DEFAULT 16u /* lane audit ahead of every 16th async collective of a group */
#define RT_FX_LANE_AUDIT_LIMIT (1u << 20)

/* One rank's block header (the first RT_FX_HDR bytes of its all-gather block). */
typedef struct {
    uint32_t magic;
    int32_t rank;          /* sender's rank in the group */
    uint32_t block_cap;    /* payload capacity this exchange was issued with (the agreed fx_mode_cap) */
    uint32_t flags;        /* RT_FX_FLAG_INLINE: the payload follows the header */
    DistPreflight pf;      /* schedule record (op_code < 0 = poisoned / rejected locally) */
    uint64_t trust_hash;   /* running hash of trusted collectives since the last verified exchange */
    uint32_t trust_n;      /* number of such collectives */
    uint32_t inline_req;   /* sender's inline-payload limit (negotiated: minimum over ranks) */
    uint32_t trust_req;    /* sender's trusted-path limit (negotiated: minimum over ranks) */
    uint32_t audit_n;      /* deferred-audit records (S11 async collectives) since the last verified exchange */
    uint64_t audit_hash;   /* running hash of those records (rt_fx_audit_note) */
    uint32_t audit_req;    /* sender's lane-audit interval (negotiated: minimum over ranks) */
    uint32_t graph_req;    /* C3: sender allows graph-captured collectives on this group (negotiated: minimum;
                            * not part of the device gate, ranks may differ) */
    uint32_t os_bytes;     /* C4: sender's one-shot all-reduce threshold (negotiated: minimum; outside the gate) */
    uint32_t os_tmask;     /* C4: sender's one-shot transports (RT_OS_T_*; negotiated: intersection) */
    uint64_t os_host;      /* C4: sender's host identity (boot_id + hostname); one-shot needs all equal */
    uint32_t os_two;       /* W5: sender's two-shot minimum bytes (negotiated: 0 if any rank is 0, else maximum) */
    uint32_t os_two_pad;
    uint8_t pad[RT_FX_HDR - 120];
    uint64_t check;        /* FNV-1a over the bytes before this field */
} RtFxHdr;

_Static_assert(sizeof(DistPreflight) == 32, "DistPreflight wire size");
_Static_assert(sizeof(RtFxHdr) == RT_FX_HDR && offsetof(RtFxHdr, magic) == 0 && offsetof(RtFxHdr, rank) == 4 &&
               offsetof(RtFxHdr, block_cap) == 8 && offsetof(RtFxHdr, flags) == 12 && offsetof(RtFxHdr, pf) == 16 &&
               offsetof(RtFxHdr, trust_hash) == 48 && offsetof(RtFxHdr, trust_n) == 56 &&
               offsetof(RtFxHdr, inline_req) == 60 && offsetof(RtFxHdr, trust_req) == 64 &&
               offsetof(RtFxHdr, audit_n) == 68 && offsetof(RtFxHdr, audit_hash) == 72 &&
               offsetof(RtFxHdr, audit_req) == 80 && offsetof(RtFxHdr, graph_req) == 84 &&
               offsetof(RtFxHdr, os_bytes) == 88 && offsetof(RtFxHdr, os_tmask) == 92 &&
               offsetof(RtFxHdr, os_host) == 96 && offsetof(RtFxHdr, os_two) == 104 &&
               offsetof(RtFxHdr, os_two_pad) == 108 && offsetof(RtFxHdr, pad) == 112 &&
               offsetof(RtFxHdr, check) == RT_FX_HDR - 8, "RtFxHdr wire layout (PTX & DllmFxHdr)");
_Static_assert(RT_FX_MAGIC == 0x31584641u && RT_FX_HDR == 128u && RT_FX_INLINE_LIMIT == (1u << 20) &&
               RT_FX_AUDIT_EVERY == 64u && RT_FX_INLINE_BUDGET == ((size_t)128u << 10) && RT_FX_MIN_BLOCKS == 9 &&
               RT_FX_FLAG_INLINE == 1u && RT_FX_LANE_AUDIT_LIMIT == (1u << 20) && RT_DIST_MAX_WORLD == 256,
               "rt_dist_fast constants pinned for DllmFx leaves");

typedef struct {
    int64_t rank, block_cap, flags, trust_hash, trust_n, inline_req, trust_req, audit_n, audit_hash, audit_req,
        graph_req, os_bytes_mask, os_host, os_two;
} DllmFxHdrCfg;
typedef struct {
    int64_t w, local_inline_env, check_meta1, has_inl, cur_mode_cap, cur_negotiated, cur_lane_every;
} DllmFxVerifyCtx;
typedef struct {
    int64_t bad_rank, inl_max, tr_max, au_every, gr_ok, os_bytes, os_tmask, os_two, next_mode_cap, reset_lane_cnt,
        rode, clamped_cap;
} DllmFxVerifyRes;
typedef struct {
    int64_t kind, dt, nbytes, numel, w, rank, root, stride, has_pick, has_hdst;
} DllmFxPostReq;
typedef struct {
    int64_t fn_idx, blocks_x, rows, in_off, cb;
} DllmFxPostPlan;
#define FX_F(T, f, o) (offsetof(T, f) == (o))
_Static_assert(sizeof(DllmFxHdrCfg) == 112 && FX_F(DllmFxHdrCfg, rank, 0) && FX_F(DllmFxHdrCfg, os_two, 104) &&
               sizeof(DllmFxVerifyCtx) == 56 && FX_F(DllmFxVerifyCtx, w, 0) && FX_F(DllmFxVerifyCtx, cur_lane_every, 48) &&
               sizeof(DllmFxVerifyRes) == 96 && FX_F(DllmFxVerifyRes, bad_rank, 0) && FX_F(DllmFxVerifyRes, inl_max, 8) &&
               FX_F(DllmFxVerifyRes, tr_max, 16) && FX_F(DllmFxVerifyRes, au_every, 24) && FX_F(DllmFxVerifyRes, gr_ok, 32) &&
               FX_F(DllmFxVerifyRes, os_bytes, 40) && FX_F(DllmFxVerifyRes, os_tmask, 48) && FX_F(DllmFxVerifyRes, os_two, 56) &&
               FX_F(DllmFxVerifyRes, next_mode_cap, 64) && FX_F(DllmFxVerifyRes, reset_lane_cnt, 72) &&
               FX_F(DllmFxVerifyRes, rode, 80) && FX_F(DllmFxVerifyRes, clamped_cap, 88) &&
               sizeof(DllmFxPostReq) == 80 && FX_F(DllmFxPostReq, kind, 0) && FX_F(DllmFxPostReq, has_hdst, 72) &&
               sizeof(DllmFxPostPlan) == 40 && FX_F(DllmFxPostPlan, fn_idx, 0) && FX_F(DllmFxPostPlan, blocks_x, 8) &&
               FX_F(DllmFxPostPlan, rows, 16) && FX_F(DllmFxPostPlan, in_off, 24) && FX_F(DllmFxPostPlan, cb, 32),
               "DllmFx ABI pin");
#undef FX_F

extern int64_t dllm_as_fx_fnv(const uint8_t *buf, int64_t len, int64_t seed);
extern int64_t dllm_as_fx_parse_env_u32(const uint8_t *s, int64_t len, int64_t dflt, int64_t maxv);
extern int64_t dllm_as_fx_inline_eligible(const uint8_t *pf, int64_t len, int64_t w, int64_t inline_max);
extern int64_t dllm_as_fx_trusted_ok(const uint8_t *pf, int64_t len, int64_t w, int64_t trust_cap, int64_t trust_n,
                                     int64_t force_ver);
extern int64_t dllm_as_fx_buf_need(int64_t w, int64_t inline_env);
extern int64_t dllm_as_fx_build_hdr(uint8_t *dst, int64_t dlen, const uint8_t *pf, int64_t plen, const uint8_t *cfg,
                                    int64_t clen);
extern int64_t dllm_as_fx_post_plan(const uint8_t *req, int64_t rlen, uint8_t *out, int64_t olen);
extern int64_t dllm_as_fx_verify_exchange(const uint8_t *all, int64_t alen, const uint8_t *loc, int64_t llen,
                                          const uint8_t *ctx, int64_t clen, uint8_t *out_numels, int64_t onlen,
                                          uint8_t *out, int64_t olen);

/* Driver CUDA_MEMCPY2D (cuda.h layout; CUmemorytype is a 4-byte enum). */
typedef struct {
    size_t srcXInBytes, srcY;
    int srcMemoryType;
    const void *srcHost;
    CUdeviceptr srcDevice;
    void *srcArray;
    size_t srcPitch;
    size_t dstXInBytes, dstY;
    int dstMemoryType;
    void *dstHost;
    CUdeviceptr dstDevice;
    void *dstArray;
    size_t dstPitch;
    size_t WidthInBytes, Height;
} RtFxMemcpy2D;

#define RT_FX_MEM_HOST 1
#define RT_FX_MEM_DEVICE 2

/* Inline payload of one exchange and the device post-op that consumes the gathered blocks. */
#define RT_FX_KIND_ALLREDUCE 1 /* reduce kernel over the W payloads */
#define RT_FX_KIND_ALLTOALL 2  /* chunk pick: chunk `rank` of every block, in rank order */
#define RT_FX_KIND_ALLGATHER 3 /* chunk pick: every block's whole payload, in rank order (equal counts) */
#define RT_FX_KIND_BROADCAST 4 /* chunk pick: the root block's payload (only the root stages one) */
_Static_assert(RT_FX_KIND_ALLREDUCE == 1 && RT_FX_KIND_ALLTOALL == 2 && RT_FX_KIND_ALLGATHER == 3 &&
               RT_FX_KIND_BROADCAST == 4, "RT_FX_KIND constants pinned");
typedef struct {
    int kind;              /* RT_FX_KIND_* */
    CUdeviceptr src;       /* payload source (copied into this rank's send block; unused off-root for broadcast) */
    size_t nbytes;         /* payload bytes of one block (all-gather: this rank's input) */
    CUdeviceptr dst;       /* result destination */
    RtDtype dt;
    int64_t numel;
    int red_op;            /* all-reduce: 0 sum, 1 mean, 2 max */
    int root;              /* broadcast: source rank */
} RtFxInline;

/* One deferred-audit record (rt_fx_audit_note): what the collective moved, in per-rank program order. */
typedef struct {
    int32_t pg_id;
    int32_t kind;          /* RT_FX_AUDIT_* */
    int64_t numel;         /* elements (all-gather: per rank; reduce-scatter: input; bucket: total) */
    int32_t dtype;
    int32_t op;            /* reduce op, broadcast root, or 0 */
    uint64_t layout;       /* bucket: FNV-1a over (non-empty tensor count, their numels); 0 otherwise */
} RtFxAuditRec;

_Static_assert(sizeof(RtFxAuditRec) == 32, "RtFxAuditRec hash layout");

/* Sticky device verdict of a group's lane audits, in device-mapped pinned memory (64 B per group): written
 * by alien_fx_audit when a gathered lane-audit header differs from this rank's, read by the host at the
 * next comm sync. tag = (generation << 32) | (1 + first diverging rank); 0 or a stale generation = clean. */
typedef struct {
    uint64_t tag;
    uint32_t idx;          /* lane audit (per group, 0-based) that found the divergence */
    uint32_t their_n;
    uint64_t their_hash;
    uint32_t my_n;
    uint32_t pad0;
    uint64_t my_hash;
    uint64_t pad1[3];
} RtFxVerdict;

_Static_assert(sizeof(RtFxVerdict) == 64 && offsetof(RtFxVerdict, their_hash) == 16 &&
               offsetof(RtFxVerdict, my_hash) == 32, "RtFxVerdict layout (alien_fx_audit hard-codes it)");

typedef struct {
    int enabled;           /* -1 unknown, 0 off, 1 on */
    uint32_t inline_env;
    uint32_t trust_env;
    bool syms;
    CUresult (*cuMemHostAlloc)(void **, size_t, unsigned int);
    CUresult (*cuMemFreeHost)(void *);
    CUresult (*cuMemcpy2DAsync)(const RtFxMemcpy2D *, CUstream);
    CUresult (*cuMemHostGetDevicePointer)(CUdeviceptr *, void *, unsigned int);
    uint8_t *hbuf;         /* send header + RT_DIST_MAX_WORLD received headers */
    bool hbuf_pinned;
    bool hbuf_mapped;      /* hbuf is device-mapped: the post kernel writes the headers into it */
    CUdeviceptr hbuf_dev;
    CUdeviceptr dbuf;      /* send block + received blocks */
    size_t dbuf_bytes;
    CUdeviceptr retired[8]; /* outgrown dbufs, freed at teardown */
    int n_retired;
    CUdeviceptr preconn;   /* persistent P2P pre-connection scratch (reserved before every READY vote) */
    CUmodule mod;
    bool mod_tried;
    CUfunction fn_f32, fn_f64, fn_half, fn_i32, fn_i64, fn_stage, fn_pick, fn_audit;
    /* Lane audits (persist-dist C3): per-group device exchange blocks (send + RT_DIST_MAX_WORLD received
     * headers each) and the mapped verdict array (RtFxVerdict per group). */
    uint32_t audit_env;    /* ALIEN_ML_DIST_ASYNC_AUDIT (lane-audit interval; 0 = no lane audits) */
    CUdeviceptr adbuf;
    RtFxVerdict *vd_host;
    CUdeviceptr vd_dev;
    uint32_t lane_gen;     /* last verdict generation handed to a group */
    /* Telemetry (INFO): synchronous collectives timed between dist_begin/end_collective. */
    int64_t t0_ns;
    uint64_t colls, coll_ns, n_inline, n_trusted, n_hdr, n_audit_notes, n_lane_audits;
} RtFxState;

static RtFxState g_fx = { .enabled = -1 };

/* persist-dist C3 (rt_dist_graph.h): this rank's graph-collective opt-in for pg, advertised in every
 * exchange header and negotiated like inline_req / trust_req. */
static uint32_t rt_dist_graph_req(RtState *st, const RtDistGroup *pg);

/* persist-dist C4 (rt_dist_oneshot.h): one-shot graph all-reduce opt-in fields and the setup hook run at the end of
 * a verified exchange. */
static uint32_t rt_os_req_bytes(RtState *st, const RtDistGroup *pg);
static uint32_t rt_os_req_mask(RtState *st, const RtDistGroup *pg);
static uint64_t rt_os_host(RtState *st);
static uint32_t rt_os_req_two(RtState *st, const RtDistGroup *pg);
static bool rt_os_after_exchange(RtState *st, RtDistGroup *pg, int op_code, char *errcode, char *errbuf, size_t errsz);
static void rt_os_pg_info(RtState *st, const RtDistGroup *pg, char *buf, size_t sz);

static int64_t rt_fx_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + ts.tv_nsec;
}

static uint32_t rt_fx_env_u32(const char *name, uint32_t dflt, uint32_t maxv) {
    const char *v = getenv(name);
    if (!v || !*v) return dflt;
    return (uint32_t)dllm_as_fx_parse_env_u32((const uint8_t *)v, (int64_t)strlen(v), (int64_t)dflt, (int64_t)maxv);
}

static uint64_t rt_fx_fnv(const void *p, size_t n, uint64_t h) {
    return (uint64_t)dllm_as_fx_fnv((const uint8_t *)p, (int64_t)n, (int64_t)h);
}

/* -------------------------------------------------------------------------
 * PTX 7.0 inline all-reduce kernels: out[i] = op over the W gathered blocks (rank order 0..W-1, so
 * every rank computes bit-identical results). f16/bf16 accumulate in f32 and round once; mean on
 * floats pre-multiplies by 1/W like NCCL's ncclAvg, on integers it sums then divides (truncating).
 * Params: out, in (= first block payload), block stride (bytes), W, n, op (0 sum 1 mean 2 max),
 * flag (half kernel: 1 = bf16), scale (f64 1/W). 0 spills on sm_80 and sm_90.
 * ------------------------------------------------------------------------- */

/* Pure-Alien PTX emitted into build-time overlay rt_dist_fast_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_dist_fast.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_dist_fast_ptx.h"
#endif

/* -------------------------------------------------------------------------
 * Resources & configuration
 * ------------------------------------------------------------------------- */

/* Loads the optional driver entry points and the reduce module once (failure only disables the
 * inline all-reduce, advertised to peers as a zero inline limit so every rank agrees). */
static void rt_fx_init_syms(RtState *st) {
    if (g_fx.syms) return;
    g_fx.syms = true;
    if (st->cu.dl_handle) {
        void *s = dlsym(st->cu.dl_handle, "cuMemHostAlloc");
        if (s) memcpy(&g_fx.cuMemHostAlloc, &s, sizeof(s));
        s = dlsym(st->cu.dl_handle, "cuMemFreeHost");
        if (s) memcpy(&g_fx.cuMemFreeHost, &s, sizeof(s));
        s = dlsym(st->cu.dl_handle, "cuMemcpy2DAsync_v2");
        if (s) memcpy(&g_fx.cuMemcpy2DAsync, &s, sizeof(s));
        s = dlsym(st->cu.dl_handle, "cuMemHostGetDevicePointer_v2");
        if (s) memcpy(&g_fx.cuMemHostGetDevicePointer, &s, sizeof(s));
    }
}

static bool rt_fx_load_module(RtState *st) {
    if (g_fx.mod) return true;
    if (g_fx.mod_tried) return false;
    g_fx.mod_tried = true;
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    (void)st;
    return false;
#else
    if (!st->cu.cuModuleLoadDataEx || !st->cu.cuModuleGetFunction || !st->cu.cuLaunchKernel) return false;
    CUmodule mod = NULL;
    if (st->cu.cuModuleLoadDataEx(&mod, RT_FX_PTX, 0, NULL, NULL) != CUDA_SUCCESS || !mod) return false;
    bool ok = st->cu.cuModuleGetFunction(&g_fx.fn_f32, mod, "alien_fx_reduce_f32") == CUDA_SUCCESS &&
              st->cu.cuModuleGetFunction(&g_fx.fn_f64, mod, "alien_fx_reduce_f64") == CUDA_SUCCESS &&
              st->cu.cuModuleGetFunction(&g_fx.fn_half, mod, "alien_fx_reduce_half") == CUDA_SUCCESS &&
              st->cu.cuModuleGetFunction(&g_fx.fn_i32, mod, "alien_fx_reduce_i32") == CUDA_SUCCESS &&
              st->cu.cuModuleGetFunction(&g_fx.fn_i64, mod, "alien_fx_reduce_i64") == CUDA_SUCCESS &&
              st->cu.cuModuleGetFunction(&g_fx.fn_stage, mod, "alien_fx_stage") == CUDA_SUCCESS &&
              st->cu.cuModuleGetFunction(&g_fx.fn_pick, mod, "alien_fx_pick") == CUDA_SUCCESS &&
              st->cu.cuModuleGetFunction(&g_fx.fn_audit, mod, "alien_fx_audit") == CUDA_SUCCESS;
    if (!ok) {
        if (st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(mod);
        return false;
    }
    g_fx.mod = mod;
    return true;
#endif
}

/* True when this session uses the fast exchange (real CUDA, async copies, not disabled by env). */
static bool rt_fx_enabled(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_mock) return false;
    if (!st->cu.cuMemcpyHtoDAsync_v2 || !st->cu.cuMemcpyDtoHAsync_v2 || !st->cu.cuMemcpyDtoDAsync_v2) return false;
    if (g_fx.enabled < 0) {
        const char *e = getenv("ALIEN_ML_DIST_FAST_EXCHANGE");
        g_fx.enabled = (e && strcmp(e, "0") == 0) ? 0 : 1;
        g_fx.inline_env = rt_fx_env_u32("ALIEN_ML_DIST_INLINE_BYTES", RT_FX_INLINE_DEFAULT, RT_FX_INLINE_LIMIT) & ~255u;
        g_fx.trust_env = rt_fx_env_u32("ALIEN_ML_DIST_TRUSTED_BYTES", 0, RT_FX_TRUST_LIMIT);
        g_fx.audit_env = rt_fx_env_u32("ALIEN_ML_DIST_ASYNC_AUDIT", RT_FX_LANE_AUDIT_DEFAULT, RT_FX_LANE_AUDIT_LIMIT);
    }
    return g_fx.enabled == 1;
}

/* This rank's advertised inline limit: 0 when the reduce module is unavailable. */
static uint32_t rt_fx_inline_req(RtState *st) {
    if (g_fx.inline_env == 0) return 0;
    return rt_fx_load_module(st) ? g_fx.inline_env : 0;
}

/* Ensures the pinned header staging and device blocks for a W-rank exchange (persistent; the
 * previous exchange always completed or poisoned the session before we get here again). */
static bool rt_fx_ensure_buffers(RtState *st, int W, char *errcode, char *errbuf, size_t errsz) {
    rt_fx_init_syms(st);
    if (!g_fx.hbuf) {
        size_t hb = (size_t)(RT_DIST_MAX_WORLD + 1) * RT_FX_HDR;
        void *p = NULL;
        /* Device-mapped pinned staging (CU_MEMHOSTALLOC_PORTABLE | DEVICEMAP): the post kernel writes
         * the gathered headers straight into it. Plain pinned (then pageable) memory otherwise. */
        if (g_fx.cuMemHostAlloc && g_fx.cuMemHostGetDevicePointer &&
            g_fx.cuMemHostAlloc(&p, hb, 0x01u | 0x02u) == CUDA_SUCCESS && p) {
            CUdeviceptr dp = 0;
            g_fx.hbuf_pinned = true;
            if (g_fx.cuMemHostGetDevicePointer(&dp, p, 0) == CUDA_SUCCESS && dp) {
                g_fx.hbuf_mapped = true;
                g_fx.hbuf_dev = dp;
            }
        } else if (g_fx.cuMemHostAlloc && g_fx.cuMemHostAlloc(&p, hb, 0) == CUDA_SUCCESS && p) {
            g_fx.hbuf_pinned = true;
        } else {
            p = malloc(hb);
            g_fx.hbuf_pinned = false;
        }
        if (!p) return rt_dist_errf(errcode, errbuf, errsz, "ERR_OOM", "schedule exchange header staging allocation failed");
        g_fx.hbuf = (uint8_t *)p;
    }
    int64_t need_i = dllm_as_fx_buf_need((int64_t)W, (int64_t)g_fx.inline_env);
    if (need_i < 0) return rt_dist_errf(errcode, errbuf, errsz, "ERR_OOM", "invalid schedule exchange buffer geometry");
    size_t need = (size_t)need_i;
    if (g_fx.dbuf && g_fx.dbuf_bytes >= need) return true;
    if (g_fx.dbuf) {
        /* cuMemFree implicitly synchronizes the device and could block behind an async comm kernel a
         * peer has not matched yet (review M2): retire the old blocks until session teardown. */
        if (g_fx.n_retired < (int)(sizeof(g_fx.retired) / sizeof(g_fx.retired[0]))) {
            g_fx.retired[g_fx.n_retired++] = g_fx.dbuf;
        }
        g_fx.dbuf = 0;
        g_fx.dbuf_bytes = 0;
    }
    CUdeviceptr d = 0;
    if (st->cu.cuMemAlloc_v2(&d, need) != CUDA_SUCCESS || !d) return rt_dist_errf(errcode, errbuf, errsz, "ERR_OOM", "schedule exchange device blocks (%zu B) allocation failed", need);
    g_fx.dbuf = d;
    g_fx.dbuf_bytes = need;
    return true;
}

/* Reserves the persistent P2P pre-connection scratch (C2 review-2 M1). rt_nccl_preconnect runs AFTER
 * the two-phase commit of DIST_INIT / DIST_SPLIT; a scratch allocation failing there (OOM) left the
 * peers blocked forever in ncclGroupEnd's untimed lazy connect. Reserving it inside every rank's READY
 * check folds that failure into the vote, so every rank fails together before ncclCommInitRank. */
static inline bool rt_fx_reserve_preconnect(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_mock || g_fx.preconn) return true;
    CUdeviceptr d = 0;
    if (!st->cu.cuMemAlloc_v2 || st->cu.cuMemAlloc_v2(&d, (size_t)(RT_DIST_MAX_WORLD + 1) * sizeof(int32_t)) != CUDA_SUCCESS || !d) {
        return false;
    }
    g_fx.preconn = d;
    return true;
}

/* persist-dist C5: loads the fast-exchange PTX module (exchange, reduce and lane-audit kernels) at DIST_INIT /
 * DIST_SPLIT (every rank's READY check, context current), i.e. before the client allocates its working set,
 * captures CUDA Graphs and starts overlapping async collectives with compute. Loaded lazily by the first async
 * collective instead (rt_fx_lane_resources, for the lane audits), the same module measurably slowed every later
 * compute-overlapped step: GPT-12L DDP 108.0 -> 111.8 ms and Llama-350M DDP 264 -> 278 ms per step on 4x A100
 * (PCIe, NCCL SHM), with the comm-only and compute-only passes unchanged; the lane-audit buffers themselves were
 * ruled out by A/B. A failure is ignored here: the lazy paths see it (mod_tried) and fall back exactly as before. */
static inline void rt_fx_preload(RtState *st) {
    if (!rt_fx_enabled(st)) return;
    rt_fx_init_syms(st);
    (void)rt_fx_load_module(st);
}

/* Session teardown: frees the staging buffers and the module (called with the context current). */
static void rt_fx_shutdown(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded) return;
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    bool can_cu = !st->poisoned && !cap_blocked;
    if (g_fx.dbuf && st->cu.cuMemFree_v2 && can_cu) (void)st->cu.cuMemFree_v2(g_fx.dbuf);
    for (int i = 0; i < g_fx.n_retired; ++i) {
        if (g_fx.retired[i] && st->cu.cuMemFree_v2 && can_cu) (void)st->cu.cuMemFree_v2(g_fx.retired[i]);
        g_fx.retired[i] = 0;
    }
    g_fx.n_retired = 0;
    if (g_fx.preconn && st->cu.cuMemFree_v2 && can_cu) (void)st->cu.cuMemFree_v2(g_fx.preconn);
    g_fx.preconn = 0;
    if (g_fx.adbuf && st->cu.cuMemFree_v2 && can_cu) (void)st->cu.cuMemFree_v2(g_fx.adbuf);
    g_fx.adbuf = 0;
    if (g_fx.vd_host) {
        if (g_fx.cuMemFreeHost && can_cu) (void)g_fx.cuMemFreeHost(g_fx.vd_host);
        else if (cap_blocked) (void)rt_cublas_defer_stuck_handle(g_fx.vd_host);
    }
    g_fx.vd_host = NULL;
    g_fx.vd_dev = 0;
    g_fx.dbuf = 0;
    g_fx.dbuf_bytes = 0;
    if (g_fx.hbuf) {
        if (g_fx.hbuf_pinned) {
            if (g_fx.cuMemFreeHost && can_cu) (void)g_fx.cuMemFreeHost(g_fx.hbuf);
            else if (cap_blocked) (void)rt_cublas_defer_stuck_handle(g_fx.hbuf);
        } else {
            free(g_fx.hbuf);
        }
        g_fx.hbuf = NULL;
    }
    g_fx.hbuf_mapped = false;
    g_fx.hbuf_dev = 0;
    if (g_fx.mod) {
        if (st->cu.cuModuleUnload && can_cu) (void)st->cu.cuModuleUnload(g_fx.mod);
        else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)g_fx.mod);
    }
    g_fx.mod = NULL;
    g_fx.mod_tried = false;
}

/* Agreed group policy delegated to freestanding Typed Alien-S leaves (rt_dist_llm_leaves.aln). */
static bool rt_fx_inline_eligible(const DistPreflight *p, int W, uint32_t inline_max) {
    return dllm_as_fx_inline_eligible((const uint8_t *)p, (int64_t)sizeof(*p), (int64_t)W, (int64_t)inline_max) == 1;
}

/* C5 (review L2): set by verbs requiring reject-together across multiple collectives in one RPC
 * (MOE_EP_FORWARD) so every rank skips the trusted path and can join the exchange poisoned. */
static bool g_fx_force_verified;

static bool rt_fx_trusted_ok(const RtDistGroup *pg, const DistPreflight *p) {
    return dllm_as_fx_trusted_ok((const uint8_t *)p, (int64_t)sizeof(*p), (int64_t)pg->world_size,
                                 (int64_t)pg->fx_trust_cap, (int64_t)pg->fx_trust_n,
                                 g_fx_force_verified ? 1 : 0) == 1;
}

/* Folds a trusted collective's schedule record into the group's running audit hash. */
static void rt_fx_trust_note(RtDistGroup *pg, const DistPreflight *p) {
    uint64_t h = pg->fx_trust_hash ? pg->fx_trust_hash : 1469598103934665603ULL;
    pg->fx_trust_hash = rt_fx_fnv(p, sizeof(*p), h);
    pg->fx_trust_n++;
}

static void rt_fx_fail(RtDistGroup *pg, bool abort_group, char *errcode, const char *code) {
    if (abort_group) rt_dist_abort_group(pg);
    strcpy(errcode, code);
}

/* Enqueues the post-op consuming gathered blocks (inline reduce/pick kernel, header write-back, or driver-copy fallback). */
static bool rt_fx_post_op(RtState *st, const RtFxInline *inl, CUdeviceptr recv, size_t stride, int W, int rank,
                          CUdeviceptr hdst, CUstream stream) {
    DllmFxPostReq req = { inl ? inl->kind : 0, inl ? (int64_t)inl->dt : 0, inl ? (int64_t)inl->nbytes : 0,
                          inl ? inl->numel : 0, W, rank, inl ? inl->root : 0, (int64_t)stride,
                          g_fx.fn_pick ? 1 : 0, hdst != 0 ? 1 : 0 };
    DllmFxPostPlan pl = {0};
    if (dllm_as_fx_post_plan((const uint8_t *)&req, (int64_t)sizeof(req), (uint8_t *)&pl, (int64_t)sizeof(pl)) != 0)
        return false;
    if (pl.fn_idx == 7) return true;
    uint64_t stride64 = (uint64_t)stride;
    uint32_t w = (uint32_t)W, rank32 = (uint32_t)rank;
    CUdeviceptr hsrc = recv, in = recv + (CUdeviceptr)pl.in_off, out = inl ? inl->dst : 0;
    if (pl.fn_idx >= 0 && pl.fn_idx <= 5) {
        CUfunction fns[6] = { g_fx.fn_f32, g_fx.fn_f64, g_fx.fn_half, g_fx.fn_half, g_fx.fn_i32, g_fx.fn_i64 };
        CUfunction fn = fns[pl.fn_idx];
        if (!fn) return false;
        if (pl.blocks_x == 0) return true;
        uint64_t n = inl->numel > 0 ? (uint64_t)inl->numel : 0;
        uint32_t op = (uint32_t)inl->red_op, flag = pl.fn_idx == 3 ? 1u : 0u;
        double scale = 1.0 / (double)W;
        void *params[11] = { &out, &in, &stride64, &w, &n, &op, &flag, &scale, &hsrc, &hdst, &rank32 };
        if (st->cu.cuLaunchKernel(fn, (unsigned int)pl.blocks_x, 1u, 1u, 256u, 1u, 1u, 0, stream, params, NULL) != CUDA_SUCCESS)
            return false;
        st->cuda_launches++;
        return true;
    }
    uint64_t cb = (uint64_t)pl.cb;
    if (pl.fn_idx == 6) {
        void *params[8] = { &out, &in, &stride64, &w, &cb, &hsrc, &hdst, &rank32 };
        if (st->cu.cuLaunchKernel(g_fx.fn_pick, (unsigned int)pl.blocks_x, (unsigned int)pl.rows, 1u, 256u, 1u, 1u, 0,
                                  stream, params, NULL) != CUDA_SUCCESS) return false;
        st->cuda_launches++;
        return true;
    }
    /* Driver-copy fallback (no verdict gate): only all-to-all without module reaches here,
     * where every rank advertises a zero inline limit (rt_fx_inline_req) and nothing rides inline. */
    if (g_fx.cuMemcpy2DAsync) {
        RtFxMemcpy2D c = {0};
        c.srcMemoryType = RT_FX_MEM_DEVICE;
        c.srcDevice = in;
        c.srcPitch = stride;
        c.dstMemoryType = RT_FX_MEM_DEVICE;
        c.dstDevice = out;
        c.dstPitch = (size_t)cb;
        c.WidthInBytes = (size_t)cb;
        c.Height = (size_t)W;
        return g_fx.cuMemcpy2DAsync(&c, stream) == CUDA_SUCCESS;
    }
    for (int j = 0; j < W; ++j)
        if (st->cu.cuMemcpyDtoDAsync_v2(out + (CUdeviceptr)(cb * (uint64_t)j), in + stride * (size_t)j, (size_t)cb,
                                        stream) != CUDA_SUCCESS) return false;
    return true;
}

/* Lane-audit interval of group pg: the compile-time default until the first verified exchange negotiated
 * one (minimum over ranks of ALIEN_ML_DIST_ASYNC_AUDIT), so a mixed environment can never make ranks
 * enqueue lane audits at different points. 0 = no lane audits (records are still folded and compared). */
static uint32_t rt_fx_lane_every(const RtDistGroup *pg) {
    return pg->fx_negotiated ? pg->fx_lane_every : RT_FX_LANE_AUDIT_DEFAULT;
}

/* One schedule exchange on NCCL group pg (see the header comment). `inl` (optional) is an inline
 * payload: the caller has already decided it fits the agreed fx_mode_cap. On success out_numels (optional)
 * holds every rank's meta1 and *rode (optional) tells whether the inline result was written: always for
 * all-reduce / all-to-all / broadcast (their records and inline decisions are verified identical), and for
 * an all-gather only when every rank rode inline with the same count (uneven counts or a rank that could
 * not ride: the caller runs the NCCL all-gather; the device gate kept every store off). Failure semantics
 * are C1's: ERR_DIST_PEER_REJECTED (a rank joined poisoned; group healthy), ERR_DIST_SCHEDULE_MISMATCH
 * (group aborted), or the bounded wait's timeout / NCCL errors (communicator aborted). */
static bool rt_fx_exchange(RtState *st, RtDistGroup *pg, const DistPreflight *local, bool check_meta1,
                           int64_t *out_numels, const RtFxInline *inl, bool *rode,
                           char *errcode, char *errbuf, size_t errsz) {
    int W = pg->world_size;
    uint32_t cap = pg->fx_mode_cap;
    if (rode) *rode = false;
    if (!rt_fx_ensure_buffers(st, W, errcode, errbuf, errsz)) {
        /* Local resource failure before the exchange: peers would block in it, so abort like C1. */
        rt_dist_abort_group(pg);
        return false;
    }
    if (inl && (inl->nbytes > cap || (inl->kind != RT_FX_KIND_ALLTOALL && !g_fx.mod))) {
        rt_fx_fail(pg, true, errcode, "ERR_INTERNAL");
        snprintf(errbuf, errsz, "inline payload does not fit the agreed exchange block");
        return false;
    }
    /* Payload this rank stages into its own block: none off-root for a broadcast. */
    size_t stage_nb = inl ? inl->nbytes : 0;
    if (inl && inl->kind == RT_FX_KIND_BROADCAST && pg->rank != inl->root) stage_nb = 0;
    const size_t stride = RT_FX_HDR + (size_t)cap;
    CUstream stream = st->cu.stream;
    CUdeviceptr dsend = g_fx.dbuf, drecv = g_fx.dbuf + stride;
    RtFxHdr *hs = (RtFxHdr *)g_fx.hbuf;
    uint8_t *hr = g_fx.hbuf + RT_FX_HDR;
    DllmFxHdrCfg hcfg = { pg->rank, cap, inl ? RT_FX_FLAG_INLINE : 0u, (int64_t)pg->fx_trust_hash, pg->fx_trust_n,
                          rt_fx_inline_req(st), g_fx.trust_env, pg->fx_audit_n, (int64_t)pg->fx_audit_hash,
                          g_fx.audit_env, rt_dist_graph_req(st, pg),
                          (int64_t)((uint64_t)rt_os_req_bytes(st, pg) | ((uint64_t)rt_os_req_mask(st, pg) << 32)),
                          (int64_t)rt_os_host(st), rt_os_req_two(st, pg) };
    if (dllm_as_fx_build_hdr((uint8_t *)hs, (int64_t)sizeof(*hs), (const uint8_t *)local, (int64_t)sizeof(*local),
                             (const uint8_t *)&hcfg, (int64_t)sizeof(hcfg)) != 0) {
        rt_fx_fail(pg, true, errcode, "ERR_INTERNAL");
        snprintf(errbuf, errsz, "schedule exchange header build failed");
        return false;
    }

    /* Kernel path (3 stream ops: stage, all-gather, post with header write-back into mapped memory)
     * when the module and a mapped staging buffer exist; driver copies otherwise (5 ops). */
    const bool kpath = g_fx.mod && g_fx.fn_stage && g_fx.hbuf_mapped;
    bool ok;
    if (kpath) {
        uint64_t hw[16];
        memcpy(hw, hs, sizeof(hw));
        CUdeviceptr src = stage_nb ? inl->src : 0;
        uint64_t nb = (uint64_t)stage_nb;
        void *params[19] = { &dsend, &src, &nb, &hw[0], &hw[1], &hw[2], &hw[3], &hw[4], &hw[5], &hw[6], &hw[7],
                             &hw[8], &hw[9], &hw[10], &hw[11], &hw[12], &hw[13], &hw[14], &hw[15] };
        uint64_t blocks = (nb / 4u + 255u) / 256u;
        if (blocks < 1u) blocks = 1u;
        if (blocks > 64u) blocks = 64u;
        ok = st->cu.cuLaunchKernel(g_fx.fn_stage, (unsigned int)blocks, 1u, 1u, 256u, 1u, 1u, 0, stream, params,
                                   NULL) == CUDA_SUCCESS;
        if (ok) st->cuda_launches++;
    } else {
        ok = st->cu.cuMemcpyHtoDAsync_v2(dsend, hs, RT_FX_HDR, stream) == CUDA_SUCCESS;
        if (ok && stage_nb > 0) {
            ok = st->cu.cuMemcpyDtoDAsync_v2(dsend + RT_FX_HDR, inl->src, stage_nb, stream) == CUDA_SUCCESS;
        }
    }
    if (!ok) {
        rt_fx_fail(pg, true, errcode, "ERR_CUDA");
        snprintf(errbuf, errsz, "schedule exchange staging copy failed");
        return false;
    }
    rt_nccl_mark_launch(st); /* M5: the group timeout starts when the stream reaches the all-gather */
    if (g_nccl.ncclAllGather((const void *)(uintptr_t)dsend, (void *)(uintptr_t)drecv, stride, ncclUint8,
                             pg->nccl_comm, stream) != ncclSuccess) {
        rt_fx_fail(pg, true, errcode, "ERR_DIST_NCCL");
        snprintf(errbuf, errsz, "NCCL schedule exchange all-gather failed");
        return false;
    }
    /* From here on peers may complete: failures abort this rank's communicator (they then fail at
     * their bounded wait or next collective) exactly like C1's post-preflight failures. */
    if (kpath) {
        ok = rt_fx_post_op(st, inl, drecv, stride, W, pg->rank, g_fx.hbuf_dev + RT_FX_HDR, stream);
    } else if (inl && !rt_fx_post_op(st, inl, drecv, stride, W, pg->rank, 0, stream)) {
        ok = false;
    }
    if (ok && !kpath) {
        if (g_fx.cuMemcpy2DAsync) {
            RtFxMemcpy2D c;
            memset(&c, 0, sizeof(c));
            c.srcMemoryType = RT_FX_MEM_DEVICE;
            c.srcDevice = drecv;
            c.srcPitch = stride;
            c.dstMemoryType = RT_FX_MEM_HOST;
            c.dstHost = hr;
            c.dstPitch = RT_FX_HDR;
            c.WidthInBytes = RT_FX_HDR;
            c.Height = (size_t)W;
            ok = g_fx.cuMemcpy2DAsync(&c, stream) == CUDA_SUCCESS;
        } else {
            for (int j = 0; j < W && ok; ++j) {
                ok = st->cu.cuMemcpyDtoHAsync_v2(hr + (size_t)j * RT_FX_HDR, drecv + stride * (size_t)j, RT_FX_HDR,
                                                 stream) == CUDA_SUCCESS;
            }
        }
    }
    if (!ok) {
        rt_nccl_abort_comm(pg);
        if (!st->poisoned && rt_cuda_sync(st) != CUDA_SUCCESS) st->poisoned = true;
        return rt_dist_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA", "schedule exchange post-op launch failed");
    }
    if (!rt_nccl_wait(st, pg, "NCCL schedule exchange", errcode, errbuf, errsz)) return false;
    if (inl) g_fx.n_inline++;
    else g_fx.n_hdr++;

    const RtFxHdr *all = (const RtFxHdr *)hr;
    DllmFxVerifyCtx vctx = { W, g_fx.inline_env, check_meta1 ? 1 : 0, inl != NULL ? 1 : 0, pg->fx_mode_cap,
                             pg->fx_negotiated ? 1 : 0, pg->fx_lane_every };
    DllmFxVerifyRes vres = {0};
    int64_t vrc = dllm_as_fx_verify_exchange(hr, (int64_t)((size_t)W * RT_FX_HDR), (const uint8_t *)hs,
                                             (int64_t)sizeof(*hs), (const uint8_t *)&vctx, (int64_t)sizeof(vctx),
                                             (uint8_t *)out_numels, out_numels ? (int64_t)((size_t)W * sizeof(int64_t)) : 0,
                                             (uint8_t *)&vres, (int64_t)sizeof(vres));
    if (vrc < 0 || vrc == 1 || vrc == 2 || vrc == 3) {
        rt_dist_abort_group_consistent(pg);
        if (vrc < 0)
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_INTERNAL", "schedule exchange verification failed");
        int j = (int)vres.bad_rank;
        if (vrc == 1) return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_SCHEDULE_MISMATCH",
            "schedule exchange block from rank %d is malformed (magic %#x, rank %d, block %u vs %u); mixed daemon versions or ALIEN_ML_DIST_FAST_EXCHANGE differs across ranks",
            j, all[j].magic, all[j].rank, all[j].block_cap, cap);
        if (vrc == 2) return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_SCHEDULE_MISMATCH",
            "trusted fast-path schedule diverged: rank %d ran %u trusted collectives (hash %016" PRIx64 ") vs %u (%016" PRIx64 ") here since the last verified exchange",
            j, all[j].trust_n, all[j].trust_hash, pg->fx_trust_n, pg->fx_trust_hash);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_SCHEDULE_MISMATCH",
            "async collective schedule diverged: rank %d enqueued %u async collectives (hash %016" PRIx64 ") vs %u (%016" PRIx64 ") here since the last verified exchange on group %d",
            j, all[j].audit_n, all[j].audit_hash, pg->fx_audit_n, pg->fx_audit_hash, pg->pg_id);
    }
    pg->fx_graph_ok = (uint32_t)vres.gr_ok;
    pg->fx_os_bytes = (uint32_t)vres.os_bytes;
    pg->fx_os_tmask = (uint32_t)vres.os_tmask;
    pg->fx_os_two = (uint32_t)vres.os_two;
    pg->fx_inline_max = (uint32_t)vres.inl_max;
    pg->fx_trust_cap = (uint32_t)vres.tr_max;
    pg->fx_trust_n = 0;
    pg->fx_trust_hash = 0;
    pg->fx_audit_n = 0;
    pg->fx_audit_hash = 0;
    if (vres.reset_lane_cnt) {
        pg->fx_lane_every = (uint32_t)vres.au_every;
        pg->fx_lane_cnt = 0;
    }
    pg->fx_negotiated = true;
    pg->fx_mode_cap = (uint32_t)vres.clamped_cap;
    if (vrc == 4) {
        int j = (int)vres.bad_rank;
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_PEER_REJECTED",
            "rank %d rejected collective seq=%" PRId64 " locally (bad argument or local failure); group stays healthy",
            j, all[j].pf.seq_num);
    }
    if (vrc == 5) {
        int j = (int)vres.bad_rank;
        const DistPreflight *p = &all[j].pf;
        rt_dist_abort_group_consistent(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_SCHEDULE_MISMATCH",
            "collective schedule mismatch with rank %d (seq=%" PRId64 " vs %" PRId64 ", op=%d vs %d, numel=%" PRId64 " vs %" PRId64 ", dtype=%d vs %d, arg=%d vs %d)",
            j, local->seq_num, p->seq_num, local->op_code, p->op_code, local->meta1, p->meta1, local->meta2, p->meta2, local->meta3, p->meta3);
    }
    if (rode) *rode = vres.rode != 0;
    pg->fx_mode_cap = (uint32_t)vres.next_mode_cap;
    /* C4: first verified exchange allowing one-shot sets it up on every rank (agreed trigger);
     * a failed setup already aborted the communicator, so propagate the error here. */
    return rt_os_after_exchange(st, pg, local->op_code, errcode, errbuf, errsz);
}

/* -------------------------------------------------------------------------
 * Collective fast paths (return 1 = done, -1 = failed with errcode set, 0 = not taken: the caller
 * runs the ordinary header exchange + NCCL op)
 * ------------------------------------------------------------------------- */

/* Shared trusted path: folds the record into the audit hash and runs `launch` with no exchange. */
static int rt_fx_trusted_finish(RtState *st, RtDistGroup *pg, bool launched, const char *what,
                                char *errcode, char *errbuf, size_t errsz) {
    if (!launched) {
        rt_dist_abort_group(pg);
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_DIST_NCCL");
        snprintf(errbuf, errsz, "%s (trusted fast path) launch failed", what);
        return -1;
    }
    if (!rt_nccl_wait(st, pg, what, errcode, errbuf, errsz)) return -1;
    g_fx.n_trusted++;
    return 1;
}

/* ALLREDUCE fast paths: trusted (opt-in) or inline. `out` may alias `in`. */
static int rt_fx_allreduce(RtState *st, RtDistGroup *pg, const DistPreflight *npf, RtSlot *in, RtSlot *out,
                           ncclDataType_t ndt, ncclRedOp_t nop, char *errcode, char *errbuf, size_t errsz) {
    if (pg->world_size <= 1 || !rt_fx_enabled(st) || !in->is_cuda || !out->is_cuda) return 0;
    if (rt_fx_trusted_ok(pg, npf)) {
        g_dist_preflight_entered = true; /* past the point where a poisoned join could help */
        rt_fx_trust_note(pg, npf);
        rt_nccl_mark_launch(st);
        bool launched = in->numel == 0 ||
                        g_nccl.ncclAllReduce((const void *)(uintptr_t)in->dev_ptr, (void *)(uintptr_t)out->dev_ptr,
                                             (size_t)in->numel, ndt, nop, pg->nccl_comm, st->cu.stream) == ncclSuccess;
        return rt_fx_trusted_finish(st, pg, launched, "ncclAllReduce", errcode, errbuf, errsz);
    }
    if (rt_fx_inline_eligible(npf, pg->world_size, pg->fx_inline_max) && in->nbytes <= (size_t)pg->fx_mode_cap &&
        g_fx.mod) {
        g_dist_preflight_entered = true;
        RtFxInline inl = { RT_FX_KIND_ALLREDUCE, in->dev_ptr, in->nbytes, out->dev_ptr, in->dtype, in->numel,
                           (int)npf->meta3, 0 };
        return rt_fx_exchange(st, pg, npf, true, NULL, &inl, NULL, errcode, errbuf, errsz) ? 1 : -1;
    }
    return 0;
}

/* ALLTOALL fast paths into a pre-allocated `out` (numel divisible by W already checked by caller
 * for the inline path via eligibility). */
static inline int rt_fx_alltoall(RtState *st, RtDistGroup *pg, const DistPreflight *npf, RtSlot *in, RtSlot *out,
                          ncclDataType_t ndt, char *errcode, char *errbuf, size_t errsz) {
    if (pg->world_size <= 1 || !rt_fx_enabled(st) || !in->is_cuda || !out->is_cuda) return 0;
    if (rt_fx_inline_eligible(npf, pg->world_size, pg->fx_inline_max) && in->nbytes <= (size_t)pg->fx_mode_cap) {
        g_dist_preflight_entered = true;
        RtFxInline inl = { RT_FX_KIND_ALLTOALL, in->dev_ptr, in->nbytes, out->dev_ptr, in->dtype, in->numel, 0, 0 };
        return rt_fx_exchange(st, pg, npf, true, NULL, &inl, NULL, errcode, errbuf, errsz) ? 1 : -1;
    }
    (void)ndt;
    return 0;
}

/* True when this rank's ALLGATHER of `in` (record npf) can ride inline in the next exchange: agreed inline
 * limit and block capacity, chunk-pick kernel loaded. Purely local: with per-rank counts peers may decide
 * differently, which rt_fx_allgather resolves identically on every rank from the gathered headers. The
 * caller then allocates the W x numel output BEFORE the exchange, so an OOM is a reject-together failure. */
static inline bool rt_fx_allgather_inline_ok(RtState *st, const RtDistGroup *pg, const DistPreflight *npf, const RtSlot *in) {
    return pg->world_size > 1 && rt_fx_enabled(st) && in->is_cuda && g_fx.fn_pick &&
           rt_fx_inline_eligible(npf, pg->world_size, pg->fx_inline_max) && in->nbytes <= (size_t)pg->fx_mode_cap;
}

/* ALLGATHER inline exchange into the pre-allocated CUDA `out` (W x in->numel elements). Returns 1 = done
 * (every rank rode with the same count: the pick kernel wrote the W payloads in rank order), 2 = the records
 * verified (every rank's count in numels) but the result did not ride (uneven counts, or a rank that could
 * not inline; `out` untouched): the caller runs the NCCL all-gather, -1 = failed (errcode set). */
static inline int rt_fx_allgather(RtState *st, RtDistGroup *pg, const DistPreflight *npf, RtSlot *in, RtSlot *out,
                           int64_t *numels, char *errcode, char *errbuf, size_t errsz) {
    g_dist_preflight_entered = true;
    RtFxInline inl = { RT_FX_KIND_ALLGATHER, in->dev_ptr, in->nbytes, out->dev_ptr, in->dtype, in->numel, 0, 0 };
    bool rode = false;
    if (!rt_fx_exchange(st, pg, npf, false, numels, &inl, &rode, errcode, errbuf, errsz)) return -1;
    return rode ? 1 : 2;
}

/* BROADCAST inline path into `out` (may alias `in`; numel / dtype equal): the root's payload rides in its
 * block, every other block carries only the header, and the pick kernel copies the root block's payload to
 * `out` on every rank (the root included, so in place and out of place behave alike). Returns 1 = done,
 * -1 = failed, 0 = not taken (the caller runs the header exchange + ncclBroadcast). */
static inline int rt_fx_broadcast(RtState *st, RtDistGroup *pg, const DistPreflight *npf, RtSlot *in, RtSlot *out,
                           char *errcode, char *errbuf, size_t errsz) {
    if (pg->world_size <= 1 || !rt_fx_enabled(st) || !in->is_cuda || !out->is_cuda || !g_fx.fn_pick) return 0;
    if (!rt_fx_inline_eligible(npf, pg->world_size, pg->fx_inline_max) || in->nbytes > (size_t)pg->fx_mode_cap) return 0;
    g_dist_preflight_entered = true;
    RtFxInline inl = { RT_FX_KIND_BROADCAST, in->dev_ptr, in->nbytes, out->dev_ptr, in->dtype, in->numel, 0,
                       (int)npf->meta3 };
    return rt_fx_exchange(st, pg, npf, true, NULL, &inl, NULL, errcode, errbuf, errsz) ? 1 : -1;
}

/* -------------------------------------------------------------------------
 * Deferred schedule audit of async collectives (persist-dist C3)
 *
 * The S11 async verbs (NCCL_*_ASYNC) and the fused async bucket run on a group's comm lane with no schedule
 * check, so divergent async schedules used to return wrong data silently (same NCCL count, e.g. a different
 * bucket partition with the same total) or hang until a bounded wait timed out (different counts). Now:
 *
 *  1. Every async collective's record (RtFxAuditRec: kind, dtype, numel, reduce op / root, bucket layout)
 *     is folded into the group's running (count, hash) at enqueue time, in per-rank program order
 *     (rt_fx_audit_note). The next verified exchange on the group compares it like the trusted-path hash
 *     (ERR_DIST_SCHEDULE_MISMATCH "async collective schedule diverged", group aborted consistently).
 *  2. Groups that only ever run async work (DP gradient buckets) get a deferred verification point on the
 *     lane itself: ahead of every rt_fx_lane_every(pg)-th async collective of the group (default 16;
 *     ALIEN_ML_DIST_ASYNC_AUDIT=n, negotiated) a lane audit is enqueued: the stage kernel writes a header
 *     carrying the record snapshot (this collective included), one 128 B per rank all-gather, and
 *     alien_fx_audit compares the W headers on device into a sticky verdict in mapped host memory. No host
 *     wait is added: the verdict is read at the next host sync that joins the lane (NCCL_COMM_SYNC,
 *     EVENT_SYNC, STREAM_SYNC -1; rt_fx_lane_check), where every rank reports ERR_DIST_SCHEDULE_MISMATCH. An
 *     audit placed ahead of a count-divergent collective completes before that collective hangs, so the
 *     bounded wait's ERR_DIST_TIMEOUT is reported as the mismatch it is.
 *     Cost (4x A100, SHM): ~15-20 us of lane time per audit between small collectives, ~66 us between
 *     back-to-back 4 MiB ones (the all-gather is a rank barrier: the ring drain of one big collective no
 *     longer overlaps the next), i.e. ~0.3% at the default interval for 4 MiB collectives.
 *
 * The lane-audit trigger is a function of the folded record count and agreed state only, so ranks whose
 * schedules agree enqueue identical NCCL sequences. Residuals (docs/ML-GUIDE.md): divergent async results
 * may be consumed before the audit point (up to 16 collectives later, then the next lane sync); a count
 * divergence that hangs NCCL before the next lane audit still ends in the bounded ERR_DIST_TIMEOUT
 * (ALIEN_ML_DIST_ASYNC_AUDIT=1 audits ahead of every async collective); ALIEN_ML_DIST_FAST_EXCHANGE=0 (C1
 * preflight) skips the audit entirely.
 * ------------------------------------------------------------------------- */

/* Folds one collective that ran WITHOUT a verified exchange into group pg's deferred-audit record. Callers
 * fold only once the collective passed every local check (a locally rejected collective enqueues nothing
 * and is not folded). Also the hook for other unverified collectives (e.g. CUDA-graph-captured ones). */
static void rt_fx_audit_note(RtDistGroup *pg, const RtFxAuditRec *r) {
    uint64_t h = pg->fx_audit_n ? pg->fx_audit_hash : 1469598103934665603ULL;
    pg->fx_audit_hash = rt_fx_fnv(r, sizeof(*r), h);
    pg->fx_audit_n++;
    g_fx.n_audit_notes++;
}

/* FNV-1a bucket layout digest: the non-empty tensor count, then each non-empty numel in order. */
static inline uint64_t rt_fx_layout_hash(uint64_t h, int64_t v) {
    return rt_fx_fnv(&v, sizeof(v), h ? h : 1469598103934665603ULL);
}

/* Lane-audit resources (module, per-group device blocks, mapped verdicts); allocated once. */
static bool rt_fx_lane_resources(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (g_fx.adbuf && g_fx.vd_host) return true;
    rt_fx_init_syms(st);
    if (!rt_fx_load_module(st) || !g_fx.fn_audit || !g_fx.fn_stage) return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "async schedule-audit kernels unavailable (PTX module load failed)");
    if (!g_fx.vd_host) {
        void *p = NULL;
        CUdeviceptr dp = 0;
        size_t vb = sizeof(RtFxVerdict) * RT_MAX_DIST_GROUPS;
        if (!g_fx.cuMemHostAlloc || !g_fx.cuMemHostGetDevicePointer || !g_fx.cuMemFreeHost ||
            g_fx.cuMemHostAlloc(&p, vb, 0x01u | 0x02u) != CUDA_SUCCESS || !p)
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_OOM", "async schedule-audit verdict (mapped pinned) allocation failed");
        if (g_fx.cuMemHostGetDevicePointer(&dp, p, 0) != CUDA_SUCCESS || !dp) {
            (void)g_fx.cuMemFreeHost(p);
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "async schedule-audit verdict cannot be device-mapped");
        }
        memset(p, 0, vb);
        g_fx.vd_host = (RtFxVerdict *)p;
        g_fx.vd_dev = dp;
    }
    if (!g_fx.adbuf) {
        size_t need = (size_t)RT_MAX_DIST_GROUPS * (RT_DIST_MAX_WORLD + 1) * RT_FX_HDR;
        CUdeviceptr d = 0;
        if (st->cu.cuMemAlloc_v2(&d, need) != CUDA_SUCCESS || !d) return rt_dist_errf(errcode, errbuf, errsz, "ERR_OOM", "async schedule-audit device blocks (%zu B) allocation failed", need);
        g_fx.adbuf = d;
    }
    return true;
}

/* Called by the async enqueue paths after every local check and BEFORE their submission counters advance:
 * false (errcode set; nothing folded or enqueued, i.e. a plain local rejection) when lane audits are on for
 * pg but their resources are unavailable. */
static inline bool rt_fx_audit_prepare(RtState *st, const RtDistGroup *pg, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_fx_enabled(st) || pg->world_size <= 1 || rt_fx_lane_every(pg) == 0) return true;
    return rt_fx_lane_resources(st, errcode, errbuf, errsz);
}

/* Enqueues lane audit #pg->fx_lane_k on `lane` (see the section comment). */
static bool rt_fx_lane_audit(RtState *st, RtDistGroup *pg, CUstream lane, char *errcode, char *errbuf, size_t errsz) {
    int li = (int)(pg - g_dist_groups);
    if (pg->fx_lane_gen == 0) {
        if (++g_fx.lane_gen == 0) ++g_fx.lane_gen;
        pg->fx_lane_gen = g_fx.lane_gen;
    }
    RtFxHdr h;
    DistPreflight lpf = { pg->pg_id, RT_FX_OP_LANE_AUDIT, (int64_t)pg->fx_lane_k, 0, 0, 0 };
    DllmFxHdrCfg hcfg = { pg->rank, 0, RT_FX_FLAG_LANE_AUDIT, 0, 0, 0, 0, pg->fx_audit_n,
                          (int64_t)pg->fx_audit_hash, 0, 0, 0, 0, 0 };
    if (dllm_as_fx_build_hdr((uint8_t *)&h, (int64_t)sizeof(h), (const uint8_t *)&lpf, (int64_t)sizeof(lpf),
                             (const uint8_t *)&hcfg, (int64_t)sizeof(hcfg)) != 0) {
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INTERNAL", "lane audit header build failed on group %d", pg->pg_id);
    }
    uint64_t hw[16];
    memcpy(hw, &h, sizeof(hw));
    CUdeviceptr dsend = g_fx.adbuf + (CUdeviceptr)((size_t)li * (RT_DIST_MAX_WORLD + 1) * RT_FX_HDR);
    CUdeviceptr drecv = dsend + RT_FX_HDR, src = 0;
    uint64_t nb = 0;
    void *sp[19] = { &dsend, &src, &nb, &hw[0], &hw[1], &hw[2], &hw[3], &hw[4], &hw[5], &hw[6], &hw[7],
                     &hw[8], &hw[9], &hw[10], &hw[11], &hw[12], &hw[13], &hw[14], &hw[15] };
    CUdeviceptr vd = g_fx.vd_dev + (CUdeviceptr)((size_t)li * sizeof(RtFxVerdict));
    uint32_t w32 = (uint32_t)pg->world_size, r32 = (uint32_t)pg->rank, gen = pg->fx_lane_gen, idx = pg->fx_lane_k;
    void *ap[6] = { &drecv, &w32, &r32, &vd, &gen, &idx };
    bool ok = st->cu.cuLaunchKernel(g_fx.fn_stage, 1u, 1u, 1u, 32u, 1u, 1u, 0, lane, sp, NULL) == CUDA_SUCCESS;
    ok = ok && g_nccl.ncclAllGather((const void *)(uintptr_t)dsend, (void *)(uintptr_t)drecv, RT_FX_HDR, ncclUint8,
                                    pg->nccl_comm, lane) == ncclSuccess;
    ok = ok && st->cu.cuLaunchKernel(g_fx.fn_audit, 1u, 1u, 1u, 256u, 1u, 1u, 0, lane, ap, NULL) == CUDA_SUCCESS;
    if (!ok) {
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_DIST_NCCL", "async schedule lane audit launch failed on group %d", pg->pg_id);
    }
    st->cuda_launches += 2;
    pg->fx_lane_k++;
    g_fx.n_lane_audits++;
    return true;
}

/* Async-collective hook, called right before the collective's first enqueue on its comm lane (after
 * rt_fx_audit_prepare and the submission counters): folds the record and, ahead of every
 * rt_fx_lane_every(pg)-th async collective of the group, enqueues a lane audit. False only when the audit
 * launch failed (errcode set, group aborted). No-op without the fast exchange. */
static inline bool rt_fx_audit_async(RtState *st, RtDistGroup *pg, CUstream lane, const RtFxAuditRec *r,
                              char *errcode, char *errbuf, size_t errsz) {
    if (!rt_fx_enabled(st) || pg->world_size <= 1) return true;
    rt_fx_audit_note(pg, r);
    uint32_t every = rt_fx_lane_every(pg);
    if (every == 0 || !g_fx.adbuf || !g_fx.vd_host) return true;
    if (++pg->fx_lane_cnt < every) return true;
    pg->fx_lane_cnt = 0;
    return rt_fx_lane_audit(st, pg, lane, errcode, errbuf, errsz);
}

/* Lane-audit verdicts at a host sync point that joined comm lanes (non-blocking reads of mapped memory):
 * false with ERR_DIST_SCHEDULE_MISMATCH (replacing any errcode, e.g. the ERR_DIST_TIMEOUT of a collective
 * that hung behind the divergence) when a completed lane audit of a group in scope (RT_LANE_ALL = -1: every
 * group) found a divergence. That group is aborted, gracefully when `drained` (its lane is idle, so its
 * communicator is consistent everywhere). Each divergence is reported once (a verified exchange that already
 * reported one for the group, via rt_dist_abort_group_consistent, suppresses it). */
static inline bool rt_fx_lane_check(int scope, bool drained, char *errcode, char *errbuf, size_t errsz) {
    if (!g_fx.vd_host) return true;
    bool ok = true;
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) {
        if (scope >= 0 && i != scope) continue;
        RtDistGroup *pg = &g_dist_groups[i];
        if (!pg->active || pg->fx_lane_k == 0 || pg->fx_lane_reported || rt_dist_group_foreign(i)) continue;
        uint64_t tag = __atomic_load_n(&g_fx.vd_host[i].tag, __ATOMIC_ACQUIRE);
        if ((uint32_t)(tag >> 32) != pg->fx_lane_gen || (uint32_t)tag == 0) continue;
        const volatile RtFxVerdict *v = &g_fx.vd_host[i];
        int j = (int)(uint32_t)tag - 1;
        pg->fx_lane_reported = true;
        if (drained) rt_dist_abort_group_consistent(pg);
        else rt_dist_abort_group(pg);
        if (ok) {
            strcpy(errcode, "ERR_DIST_SCHEDULE_MISMATCH");
            snprintf(errbuf, errsz, "async collective schedule diverged on group %d (lane audit #%u): rank %d had "
                     "enqueued %u async collectives (hash %016" PRIx64 ") vs %u (%016" PRIx64 ") here since the last "
                     "verified exchange; group aborted", pg->pg_id, v->idx, j, v->their_n, v->their_hash, v->my_n,
                     v->my_hash);
        }
        ok = false;
    }
    return ok;
}

#endif
