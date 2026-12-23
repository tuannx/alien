#ifndef ALIEN_ML_RT_DIST_GRAPH_H
#define ALIEN_ML_RT_DIST_GRAPH_H

/* rt_dist_graph.h -- verified NCCL collectives inside CUDA Graph capture (persist-dist C3, c3-graph).
 *
 * A TP decode step issues ~160 dependent all-reduces interleaved with GEMMs. Even on C2's one-op
 * exchange, every verified DIST_ALLREDUCE costs one RPC, one schedule exchange (stage kernel +
 * all-gather + post kernel + host wait) and one host wait for the NCCL op. Capturing the whole step
 * into one CUDA Graph removes all of that per collective: one RPC, ONE verified exchange and one
 * bounded wait per replay. Outside the daemon (graph-scratch/bench/graphmb.c) 160 dependent 16 KiB
 * bf16 all-reduces with a dependent kernel between them run at ~31 us per collective replayed vs
 * ~42 us launched + host-polled one by one, and the daemon's verified in-place path costs ~68 us.
 *
 * Opt-in and negotiation. A rank opts in per group with DIST_GRAPH_ENABLE <pg> 1 (or for every group
 * with ALIEN_ML_DIST_GRAPH=1). The opt-in rides in every exchange header (RtFxHdr.graph_req) and is
 * negotiated like inline_req / trust_req: pg->fx_graph_ok is the minimum over ranks, taken from the
 * last verified exchange, so it is identical on every rank. Capturing a collective needs
 * fx_graph_ok == 1 (one eager verified collective after the opt-in negotiates it); otherwise every
 * rank refuses the capture identically (the C2 behavior), so a mixed environment can never leave one
 * rank capturing while another runs the collective eagerly.
 *
 * Capture (inside CGRAPH_BEGIN / CGRAPH_END; CUDA tensors, NCCL groups). C3 captured DIST_ALLREDUCE (in place
 * or out of place, sum / mean / max, every NCCL dtype); C4 (c4-gcoll) adds, on the same model:
 *   - DIST_ALLGATHER pg seq in [out]: equal counts (out = W x in.numel, given or allocated during capture). A count
 *     exchange is impossible at capture time, so a captured all-gather always assumes equal counts and uneven
 *     counts fail the CGRAPH_END verification (numel is in the record) with ERR_DIST_SCHEDULE_MISMATCH;
 *   - DIST_BROADCAST pg seq src in [out]: in place (out = in), into out, or allocated; the root is in the record;
 *   - DIST_REDUCESCATTER pg seq op in [out]: sum / mean / max, numel % W == 0 (the uneven floor-shard form needs a
 *     grouped ncclReduce and is refused during capture); out (numel / W) given or allocated during capture;
 *   - DIST_ALLREDUCE_MULTI (rt_nccl_opt.h): pack kernel + ONE all-reduce over the packed buffer + unpack kernel,
 *     with a graph-owned descriptor table and staging buffer (pinned to the graph, rt_cgraph_pin); the partition
 *     (tensor count + 64-bit hash of the sizes) is in the record.
 * Every all-reduce-type enqueue goes through rt_dg_enqueue_allreduce (the merge contract with c4-oneshot), whose
 * returned transport kind is folded into the record. Each collective is enqueued on the capturing stream (NCCL
 * 2.10 accepts CU_STREAM_CAPTURE_MODE_THREAD_LOCAL, the daemon's mode), bracketed by two captured event-record
 * nodes (marks) that the replay wait uses as per-collective launch marks. No exchange runs and no group state
 * (fx_mode_cap, trusted hash, seq) changes at capture time. Each captured record {pg, op, seq, numel, dtype,
 * red_op / root, transport kind, multi partition} is folded into the graph's FNV hash and count.
 *
 * Verification group (C4). Every graph with collectives has ONE verification group V on which CGRAPH_END and
 * CGRAPH_RUN run their single verified exchange. Undeclared (plain CGRAPH_BEGIN, the C3 behavior) V is the group
 * of the first captured collective and every captured collective must be on V. CGRAPH_BEGIN <pg> declares V = pg
 * up front (B1): a local failure BEFORE the first captured collective (or a failed CGRAPH_BEGIN <pg> itself) then
 * still joins V's CGRAPH_END verification poisoned, so every rank fails with ERR_DIST_PEER_REJECTED and V stays
 * healthy; a declared graph always verifies at CGRAPH_END, even with no collective captured. A declared graph may
 * also capture collectives of any other NCCL group G contained in V (B2, multi-group graphs: e.g. V = world with
 * TP {0,1},{2,3} and DP {0,2},{1,3} collectives); a group not contained in V is refused locally. Containment is
 * proven locally from each group's members in terms of the DIST_INIT group it descends from (rt_dist_group_within).
 * Why one exchange on V is enough for several groups: the record hash covers every captured record including its
 * pg id, so equal hashes on every member of V mean every member captured the SAME sequence of (pg id, collective)
 * records (SPMD: each rank's TP group has one pg id, its DP group another). A group's pg id is agreed by all its
 * members (every verified record carries it), and a rank holds one active group per id, so for every captured
 * group G (all of whose members are in V) all members of G captured the same collectives of G in the same order,
 * and the cross-group order is identical everywhere (so the replay cannot deadlock on a cyclic group order, which
 * a per-group verification would let through). The go / no-go is ONE exchange on V, seen identically by every
 * member of every captured group: consistent, bounded by V's timeout, deadlock-free. This replaces the sketched
 * anchor / per-group / commit three-phase protocol with the same guarantees and one exchange per replay.
 *
 * Capture verification (CGRAPH_END, a collective call for graphs with collectives). After
 * instantiation every rank runs one verified exchange on the group (non-capturing stream) with the
 * record {op = RT_DIST_OP_GRAPH_CAPTURE, seq = agreed graph_seq, numel = 63-bit capture hash,
 * dtype = -1, aux = collective count}. Different captures fail together with
 * ERR_DIST_SCHEDULE_MISMATCH (group aborted, C1 rule); a rank whose capture failed after the
 * collectives were recorded (end capture / instantiate) joins with a poisoned record, so every rank
 * fails with ERR_DIST_PEER_REJECTED and the group stays healthy. The graph is discarded on failure.
 * A local failure MID-capture (any failed RPC aborts the open capture) is remembered when the graph had
 * recorded, or was recording, a collective of a group, or declared V (g_dg_pending); that rank's next CGRAPH_END,
 * which finds no capture, joins the verification with a poisoned record too (review-1 MEDIUM-1, C4 B1). *
 * Replay (CGRAPH_RUN / CGRAPH_RUN_MANY / fast-IPC graph ops). ONE verified exchange with
 * {op = RT_DIST_OP_GRAPH_RUN, seq = graph_seq, numel = hash63(capture hash, repeat), aux = count}
 * BEFORE any kernel of the graph is launched: a different graph, repeat count or a missing peer fails
 * every rank (mismatch / timeout) with no graph NCCL kernel enqueued. Then cuGraphLaunch and a
 * bounded wait: the timeout of the collective's OWN group applies per collective, from the moment its leading mark
 * completes (the stream reached that NCCL op) until its trailing mark completes, so long healthy compute between
 * collectives is never blamed on a peer (the M5 launch-mark rule; the compute phase itself is bounded
 * by ALIEN_ML_NCCL_LAUNCH_WAIT_MS like rt_nccl_wait). On expiry the stuck collective's communicator is aborted
 * (helper-thread rt_nccl_abort_comm) and the RPC returns ERR_DIST_TIMEOUT. In a multi-group graph the captured
 * kernels of the other groups behind it cannot be cancelled and would hold NCCL's device-synchronizing teardown
 * (or hang on a dead peer), so every group with captured collectives is aborted together on helper threads. Replays are always waited
 * for (sync = 0 is treated as sync): an unwaited replay would leave a peer-dependent host wait to a
 * later unbounded stream sync. repeat > 1 runs `repeat` launches under the one exchange (repeat is
 * part of the verified record), each waited before the next.
 *
 * Exchange records use dtype -1 so rt_fx_pf_bytes() is 0: graph exchanges leave fx_mode_cap
 * unchanged (exactly like barriers), identically on every rank. They also audit the trusted-path hash.
 *
 * Lifetime. DIST_DESTROY of a group never refuses; it bumps g_dist_close_gen[pg], which invalidates
 * every graph that captured (or declared) that group: CGRAPH_RUN then fails locally with ERR_DIST_GROUP_ABORTED
 * (when V itself is gone no exchange is possible; when only a captured group G != V is gone or aborted the rank
 * joins V's replay exchange poisoned, so its peers fail together) and the graph must be freed (CGRAPH_FREE works in any order; the exec of
 * a destroyed communicator is never launched again). An aborted group (timeout / mismatch) refuses
 * replays the same way until it is destroyed and re-created.
 *
 * Prompt return (C4 B3, default; ALIEN_ML_DIST_GRAPH_DRAIN_ASYNC=0 restores the synchronous path described next):
 * on expiry the replay starts the helper-thread aborts and returns ERR_DIST_TIMEOUT at once; the session stream is
 * marked draining and every later RPC except host-only ones (PING, DIST_PG_INFO, DIST_GRAPH_DRAIN) first waits for
 * the drain (bounded, ALIEN_ML_DIST_GRAPH_DRAIN_GATE_MS, default 20 s, below the client's 30 s read bound) under
 * the same rules as rt_streams_finish_aborts, and fails with ERR_DIST_DRAINING while it lasts. No CUDA call can
 * therefore queue behind the helpers' device-synchronizing teardowns, and the overall bound (and poison) is the
 * C3 one. SHUTDOWN / client teardown finish the drain first.
 *
 * Residual (documented in docs/ML-GUIDE.md): a peer that dies or wedges AFTER a verified replay header
 * leaves this rank's remaining captured NCCL kernels to exit one by one after the abort (NCCL 2.10
 * polls its abort flag every ~1M spins, ~1.7 s per kernel here); the RPC is still bounded: the abort runs on
 * a helper thread (streams state is forced before every replay launch, so the inline fallback that would
 * block in NCCL's teardown cudaFree until the graph drained is never taken), bounded by
 * ALIEN_ML_NCCL_LAUNCH_WAIT_MS (default 60 s; rt_streams_finish_aborts, which escalates only to groups verifiably
 * stuck on comm, each escalation extending the bound to at least 10 s after it), after which the session is
 * marked poisoned; then a 10 s drain of the session stream.
 */

/* Creates the session's streams state (alien_ml_rt.c, after rt_cuda_streams.h), so rt_nccl_abort_comm takes
 * the bounded helper-thread path: the inline fallback (no streams state) would block in NCCL's teardown
 * cudaFree until every remaining kernel of an in-flight graph drained (review H1). */
static void rt_dg_streams_ensure(RtState *st);

/* Aborts (bounded, on helper threads, concurrently) every NCCL group whose bit is set in mask (alien_ml_rt.c, after
 * rt_cuda_streams.h): a multi-group replay failure must not leave one teardown blocked behind another group's
 * captured kernel. */
static void rt_dg_abort_mask(RtState *st, uint32_t mask);

/* C4 B3 (alien_ml_rt.c, after rt_cuda_streams.h): prompt return from a failed replay. rt_dg_abort_async starts the
 * helper-thread aborts of mask WITHOUT waiting for NCCL's device-synchronizing teardowns (which last until every
 * remaining captured kernel of the replay has exited, ~1.7 s each on NCCL 2.10) and marks the session stream as
 * draining; false = no streams state (the caller keeps the synchronous C3 path). rt_dg_drain_wait waits up to
 * wait_ms (< 0: until done) with the C3 finish-abort rules (escalation to groups verifiably stuck on comm, the
 * launch-wait bound extended by observed progress, then poison; a 10 s stream drain after the teardowns): 1 =
 * drained, 0 = still draining, -1 = bound expired (session poisoned). rt_dg_drain_gate runs before every RPC. */
static bool rt_dg_abort_async(RtState *st, uint32_t mask, int gid);
static int rt_dg_drain_wait(RtState *st, int64_t wait_ms);
static inline bool rt_dg_drain_active(void);

#define RT_DIST_OP_GRAPH_RUN 20
#define RT_DIST_OP_GRAPH_CAPTURE 21
#define RT_DIST_OP_GRAPH_COMMIT 22 /* C4: post-replay commit of a multi-group graph (rt_dist_graph_run) */
#define RT_DGRAPH_MAX_COLLS (1u << 20)
#define RT_DGRAPH_MAX_REPEAT 4096
#define RT_DG_MAX_MARK_STRIDE 65536u
#define RT_CU_EVENT_RECORD_EXTERNAL 1u
#define RT_DG_COLL_PG_MASK 0x7fu
#define RT_DG_COLL_SPARSE  0x80u /* coll_pg[i] flag: collective i is an unmarked sparse NCCL collective */

#include "rt_dist_oneshot.h" /* persist-dist C4: one-shot small-message all-reduce inside graphs */

typedef struct {
    int pg;           /* verification group V (declared, or the group of the first collective); -1 = none */
    uint64_t gen;     /* g_dist_close_gen[pg] at capture (any close since invalidates the graph) */
    bool declared;    /* C4: V declared by CGRAPH_BEGIN <pg> (CGRAPH_END always verifies; other groups within V allowed) */
    uint32_t n;       /* captured collectives */
    uint64_t hash;    /* FNV-1a over their schedule records */
    CUevent *marks;   /* 2 per collective: [2i] before, [2i + 1] after collective i (event-record nodes) */
    uint8_t *coll_pg; /* C4: process group of collective i in low 7 bits, RT_DG_COLL_SPARSE in bit 7 */
    uint32_t n_marks, cap_marks;
    uint32_t used;    /* C4: bit g = collectives of group g were captured */
    uint64_t used_gen[RT_MAX_DIST_GROUPS]; /* g_dist_close_gen[g] when g's first collective was captured */
    int try_pg;       /* negotiated group of the collective being captured (before it is recorded); -1 = none */
    uint64_t try_gen;
    /* C4 final step (rt_dist_graph_pre_end): capture dependencies right after the last captured collective (the final
     * one-shot barrier is anchored there, so trailing compute is never in front of it), and which final step the graph
     * ends with. one_sided: an all-gather / broadcast / reduce-scatter was captured (a late peer can complete those
     * from data a failed rank already posted). */
    void **tail;
    uint32_t tail_n, tail_cap;
    bool tail_ok;
    bool one_sided;
    bool fin_barrier; /* ends with a one-shot barrier on V's channel */
    bool fin_commit;  /* ends with the post-replay commit exchange on V (single group, no channel) */
    /* Sparse marks (DIST_GRAPH_MARKS): an unmarked NCCL all-reduce was captured after the last marked collective,
     * so the replay wait bounds the graph tail by the launch-wait rule + the tightest group timeout across
     * sparse_tail_mask until tail_mark (one event recorded right after the last captured collective at CGRAPH_END,
     * rt_dg_close_sparse_tail) completes. sparse_lw: the launch-wait bound in force when the first unmarked collective
     * was captured (a later in-process change of ALIEN_ML_NCCL_LAUNCH_WAIT_MS cannot disarm an existing graph). */
    bool sparse_tail;
    bool sparse_any;
    bool has_replay_marks; /* O(1) bit set iff any non-NULL replay mark was recorded (enables O(1) batch eligibility) */
    int sparse_tail_pg;
    uint32_t sparse_tail_mask;
    int64_t sparse_lw;
    CUevent tail_mark;
} RtDistGraph;

static inline int rt_dg_coll_pg(const RtDistGraph *dg, uint32_t i) {
    return (int)(dg->coll_pg[i] & RT_DG_COLL_PG_MASK);
}

static RtDistGraph g_dgraph[RT_MAX_CGRAPHS];

/* Aborted capture whose peers will wait in CGRAPH_END's verification exchange (review-1 MEDIUM-1): the graph had
 * recorded (or was recording) collectives of a group, or declared its verification group (C4 B1), or a
 * CGRAPH_BEGIN <pg> failed locally. The wire layer aborts an open capture on ANY failed RPC; the peers keep
 * capturing. This rank's next CGRAPH_END (which finds no capture) joins that exchange with a poisoned record, so
 * every rank fails together (ERR_DIST_PEER_REJECTED) and the group stays healthy. Cleared by CGRAPH_BEGIN. An
 * UNDECLARED graph's failure before its first collective cannot be attributed to a group and remains a peer
 * timeout (documented; declare the group to close it). */
typedef struct {
    bool on;
    int pg;
    uint64_t gen;
} RtDistGraphPending;

static RtDistGraphPending g_dg_pending;

typedef struct {
    bool tried;
    bool env;         /* ALIEN_ML_DIST_GRAPH=1: opt every group in */
    CUresult (*cuEventRecordWithFlags)(CUevent, CUstream, unsigned int);
    /* INFO telemetry */
    uint64_t n_captured, n_replays, n_replay_colls, replay_ns;
    /* C4: capture-dependency editing for the anchored final barrier (CUDA >= 11.3; absent = barrier at the end) */
    CUresult (*cuStreamGetCaptureInfo_v2)(CUstream, int *, uint64_t *, void **, void *const **, size_t *);
    CUresult (*cuStreamUpdateCaptureDependencies)(CUstream, void **, size_t, unsigned int);
} RtDistGraphState;

static RtDistGraphState g_dg;

static void rt_dg_resolve(RtState *st) {
    if (g_dg.tried || !st || !st->is_cuda || !st->cu.loaded) return;
    g_dg.tried = true;
    const char *e = getenv("ALIEN_ML_DIST_GRAPH");
    g_dg.env = e && strcmp(e, "1") == 0;
    if (st->cu.dl_handle && !st->cu.is_mock) {
        const RtDistDlSym syms[3] = {
            { &g_dg.cuEventRecordWithFlags, "cuEventRecordWithFlags", NULL },
            { &g_dg.cuStreamGetCaptureInfo_v2, "cuStreamGetCaptureInfo_v2", NULL },
            { &g_dg.cuStreamUpdateCaptureDependencies, "cuStreamUpdateCaptureDependencies", NULL }
        };
        uint64_t m = rt_dist_dl_load(st->cu.dl_handle, syms, 3);
        if ((m & 6ull) != 6ull) {
            g_dg.cuStreamGetCaptureInfo_v2 = NULL;
            g_dg.cuStreamUpdateCaptureDependencies = NULL;
        }
    }
}

/* Pinned flat layout matching DgWaitState in ext/ml/kernels/rt_dist_graph_leaves.aln. */
typedef struct {
    int64_t ci_pg, span_mask, span_start, pre_done;
    int64_t sparse_any, sparse_tail, sparse_tail_pg, sparse_tail_mask;
    int64_t tail_live, oe, oe_pg, os_exp;
    int64_t now, clk, nowatch, nowatch_ms;
    int64_t ci_mark_nonnull;
    int64_t out_watch_mask, out_watch_tmo, out_watch_pg;
    int64_t out_cpg, out_timeout, out_expired, out_err_mask;
} DgWaitState;
_Static_assert(sizeof(DgWaitState) == 192 && offsetof(DgWaitState, out_watch_mask) == 136 &&
               offsetof(DgWaitState, out_err_mask) == 184, "DgWaitState layout must match .aln");

#ifndef ALIEN_ML_HAVE_W2H_LEAVES
#error "rt_dist_graph.h requires -DALIEN_ML_HAVE_W2H_LEAVES and rt_dist_graph_leaves.o"
#endif
extern int64_t dg_as_fnv1a(const uint8_t *buf, int64_t n, int64_t seed);
extern int64_t dg_as_hash63(int64_t h, int64_t extra);
extern int64_t dg_as_rec_kind(int64_t dg_pg, int64_t pg_id, int64_t kind);
extern int64_t dg_as_fold_rec(const uint8_t *rec, int64_t rn, int64_t prev_hash);
extern int64_t dg_as_fold_final(int64_t prev_hash, int64_t has_chan);
extern int64_t dg_as_parse_redop(const uint8_t *s, int64_t n, int64_t allow_max);
extern int64_t dg_as_pending_refuses(const uint8_t *verb, int64_t n);
extern int64_t dg_as_req_optin(int64_t is_nccl, int64_t has_ev_fn, int64_t graph_req, int64_t env_on);
extern int64_t dg_as_mark_stride(int64_t pg_id, int64_t lw_ms, int64_t os_marks, int64_t stored_gen, const uint8_t *env, int64_t en);
extern int64_t dg_as_timeout_ms(int64_t pg_tmo, const uint8_t *env, int64_t en);
extern int64_t dg_as_next_marks_cap(int64_t n_marks, int64_t cap_marks);
extern int64_t dg_as_needs_commit(int64_t pg, int64_t used_mask);
extern int64_t dg_as_abort_set(int64_t pg, int64_t used_mask);
extern int64_t dg_as_can_batch_os(int64_t n, int64_t os_gcolls, int64_t flags, const uint8_t *marks, int64_t mn);
extern int64_t dg_as_allgather_total(int64_t numel, int64_t w);
extern int64_t dg_as_reducescatter_chunk(int64_t numel, int64_t w);
extern int64_t dg_as_prologue_check(int64_t flags, int64_t dg_pg, int64_t pg_id, int64_t dg_n);
extern int64_t dg_as_os_chan_tick(uint8_t *prog, int64_t pn, int64_t en, int64_t dn, int64_t now, int64_t lim_ms);
extern int64_t dg_as_capture_mode(int64_t numel, int64_t os_nomark, int64_t mstride, int64_t cur_n);
extern int64_t dg_as_wait_select_watch(uint8_t *st, int64_t stn, const uint8_t *tmo, int64_t tn);

#ifndef ALIEN_ML_HAVE_W8C_DIST_LEAVES
#error "ext/ml/rt_dist_graph.h requires -DALIEN_ML_HAVE_W8C_DIST_LEAVES and rt_w8c_dist_leaves_{a,b,c}.o"
#endif

typedef struct { int64_t pg_id, op, seq, numel, dtype, meta, rec_kind, multi_n, aux, close_gen, sparse_unmarked, sparse_lw; } W8cDgCommitIn;
typedef struct { int64_t oe, os_exp, tail_live, pre_done, span_start, ci, ci_pg, cpg, async_err, timeout, tmo_cpg, os_tmo_ms; } W8cDgDiagIn;
typedef struct { int64_t ecode_id, why_id, where_id, after_ms, multi; } W8cDgDiagOut;

_Static_assert(sizeof(RtDistGraph) == 256 && offsetof(RtDistGraph, pg) == 0 && offsetof(RtDistGraph, gen) == 8 &&
               offsetof(RtDistGraph, declared) == 16 && offsetof(RtDistGraph, n) == 20 &&
               offsetof(RtDistGraph, hash) == 24 && offsetof(RtDistGraph, used) == 56 &&
               offsetof(RtDistGraph, used_gen) == 64 && offsetof(RtDistGraph, try_pg) == 192 &&
               offsetof(RtDistGraph, try_gen) == 200 && offsetof(RtDistGraph, one_sided) == 225 &&
               offsetof(RtDistGraph, sparse_tail) == 228 && offsetof(RtDistGraph, sparse_any) == 229 &&
               offsetof(RtDistGraph, has_replay_marks) == 230 && offsetof(RtDistGraph, sparse_tail_pg) == 232 &&
               offsetof(RtDistGraph, sparse_tail_mask) == 236 && offsetof(RtDistGraph, sparse_lw) == 240 &&
               sizeof(W8cDgCommitIn) == 96 && offsetof(W8cDgCommitIn, pg_id) == 0 && offsetof(W8cDgCommitIn, op) == 8 &&
               offsetof(W8cDgCommitIn, seq) == 16 && offsetof(W8cDgCommitIn, numel) == 24 &&
               offsetof(W8cDgCommitIn, dtype) == 32 && offsetof(W8cDgCommitIn, meta) == 40 &&
               offsetof(W8cDgCommitIn, rec_kind) == 48 && offsetof(W8cDgCommitIn, multi_n) == 56 &&
               offsetof(W8cDgCommitIn, aux) == 64 && offsetof(W8cDgCommitIn, close_gen) == 72 &&
               offsetof(W8cDgCommitIn, sparse_unmarked) == 80 && offsetof(W8cDgCommitIn, sparse_lw) == 88 &&
               sizeof(W8cDgDiagIn) == 96 && offsetof(W8cDgDiagIn, oe) == 0 && offsetof(W8cDgDiagIn, os_exp) == 8 &&
               offsetof(W8cDgDiagIn, tail_live) == 16 && offsetof(W8cDgDiagIn, pre_done) == 24 &&
               offsetof(W8cDgDiagIn, span_start) == 32 && offsetof(W8cDgDiagIn, ci) == 40 &&
               offsetof(W8cDgDiagIn, ci_pg) == 48 && offsetof(W8cDgDiagIn, cpg) == 56 &&
               offsetof(W8cDgDiagIn, async_err) == 64 && offsetof(W8cDgDiagIn, timeout) == 72 &&
               offsetof(W8cDgDiagIn, tmo_cpg) == 80 && offsetof(W8cDgDiagIn, os_tmo_ms) == 88 &&
               sizeof(W8cDgDiagOut) == 40 && offsetof(W8cDgDiagOut, ecode_id) == 0 &&
               offsetof(W8cDgDiagOut, why_id) == 8 && offsetof(W8cDgDiagOut, where_id) == 16 &&
               offsetof(W8cDgDiagOut, after_ms) == 24 && offsetof(W8cDgDiagOut, multi) == 32 &&
               RT_DGRAPH_MAX_REPEAT == 4096 && RT_DG_MAX_MARK_STRIDE == 65536u && RT_DG_COLL_SPARSE == 0x80u &&
               RT_DIST_OP_GRAPH_RUN == 20 && RT_DIST_OP_GRAPH_CAPTURE == 21 && RT_DIST_OP_GRAPH_COMMIT == 22,
               "W8C dist_graph ABI layouts and constants must match rt_w8c_dist_leaves_c.aln");

extern int64_t w8c_dg_parse_verb(const uint8_t *v, int64_t vn, const uint8_t *b, int64_t bn, const uint8_t *sp, int64_t spn, int64_t nt, uint8_t *out, int64_t on);
extern int64_t w8c_dg_commit_state(uint8_t *dg, int64_t dgn, uint8_t *rec, int64_t rn, const uint8_t *in, int64_t inn);
extern int64_t w8c_dg_check_used_live(const uint8_t *dg, int64_t dgn, const uint8_t *cg, int64_t cgn, int64_t masks);
extern int64_t w8c_dg_wait_init(uint8_t *es, int64_t esn, uint8_t *op, int64_t opn, int64_t osm, const uint8_t *ot, int64_t otn, int64_t nw);
extern int64_t w8c_dg_wait_async_step(uint8_t *es, int64_t esn, int64_t masks, int64_t now);
extern int64_t w8c_dg_wait_diag_plan(const uint8_t *in, int64_t inn, int64_t amask, uint8_t *out, int64_t on);
extern int64_t w8c_dg_abort_stuck_collect(uint8_t *dg, int64_t dgn, uint8_t *out, int64_t on);

/* This rank's advertised opt-in for pg (RtFxHdr.graph_req): 1 iff opted in (verb or env) and the
 * driver can capture event-record nodes (the per-collective replay marks). */
static uint32_t rt_dist_graph_req(RtState *st, const RtDistGroup *pg) {
    rt_dg_resolve(st);
    return (uint32_t)dg_as_req_optin((pg && pg->is_nccl) ? 1 : 0, g_dg.cuEventRecordWithFlags ? 1 : 0,
                                     pg ? (int64_t)pg->graph_req : 0, g_dg.env ? 1 : 0);
}

/* persist-dist C5: true iff this rank could opt pg in to graph-captured collectives (an NCCL group, capturable replay
 * marks, not explicitly opted out with DIST_GRAPH_ENABLE pg 0). Local; engines agree on it before relying on it. */
static bool rt_dist_graph_req_capable(RtState *st, const RtDistGroup *pg) {
    rt_dg_resolve(st);
    return pg && pg->is_nccl && pg->nccl_comm && g_dg.cuEventRecordWithFlags && pg->graph_req >= 0;
}

/* True iff graph gid captured collectives. n > 0 as well: g_dgraph starts zeroed (pg 0) for gids that were
 * never begun (review-1 LOW-3; rt_fast_ipc.h asks before validating the gid). */
static bool rt_dist_graph_has(int gid) {
    return gid > 0 && gid < RT_MAX_CGRAPHS && g_dgraph[gid].n > 0 && g_dgraph[gid].pg >= 0;
}

/* True iff CGRAPH_END of gid must run the verification exchange: it captured collectives or declared V (C4). */
static bool rt_dg_needs_verify(int gid) {
    return gid > 0 && gid < RT_MAX_CGRAPHS && g_dgraph[gid].pg >= 0 && (g_dgraph[gid].n > 0 || g_dgraph[gid].declared);
}

static void rt_dist_graph_reset(int gid) {
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS) return;
    free(g_dgraph[gid].tail);
    memset(&g_dgraph[gid], 0, sizeof(g_dgraph[gid]));
    g_dgraph[gid].pg = -1;
    g_dgraph[gid].try_pg = -1;
    rt_os_graph_reset(gid);
}

/* CGRAPH_BEGIN: a new capture supersedes any pending rejection of an aborted one. */
static void rt_dist_graph_clear_pending(void) {
    g_dg_pending.on = false;
}

static void rt_dg_set_pending(int pg, uint64_t gen) {
    if (pg < 0 || pg >= RT_MAX_DIST_GROUPS) return;
    const RtDistGroup *g = &g_dist_groups[pg];
    if (!g->active || g->aborted || !g->is_nccl || g_dist_close_gen[pg] != gen) return;
    g_dg_pending.on = true;
    g_dg_pending.pg = pg;
    g_dg_pending.gen = gen;
}

/* rt_cgraph_abort_capture hook (before the graph record is dropped): remembers the group whose peers will
 * wait in CGRAPH_END's verification for this aborted capture (the declared group, else the captured one). */
static void rt_dist_graph_note_abort(int gid) {
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS) return;
    const RtDistGraph *dg = &g_dgraph[gid];
    bool known = dg->pg >= 0 && (dg->n > 0 || dg->declared);
    rt_dg_set_pending(known ? dg->pg : dg->try_pg, known ? dg->gen : dg->try_gen);
}

/* Capture-safe peer-abort helper for stuck captures: when capture exit is unconfirmed and the
 * session is poisoned, no later CGRAPH_END can run to join peers. Abort TCP ring fds and the
 * NCCL communicator via ncclCommAbort (never blocking ncclCommDestroy, without enqueueing
 * new CUDA stream work) so peer ranks fail promptly instead of hanging until timeout. */
static void rt_dist_graph_abort_pg_stuck(int pg_id, uint64_t gen) {
    if (pg_id < 0 || pg_id >= RT_MAX_DIST_GROUPS) return;
    if (g_dg_pending.on && g_dg_pending.pg == pg_id) {
        g_dg_pending.on = false;
    }
    RtDistGroup *pg = &g_dist_groups[pg_id];
    if (!pg->active || g_dist_close_gen[pg_id] != gen) return;
    rt_dist_abort_group(pg);
    if (pg->is_nccl && pg->nccl_comm) {
        ncclResult_t (*fn_abort)(ncclComm_t) =
            g_nccl.ncclCommAbort ? g_nccl.ncclCommAbort : g_nccl_p2p.ncclCommAbort;
        if (!fn_abort) {
            rt_nccl_p2p_resolve(NULL);
            fn_abort = g_nccl_p2p.ncclCommAbort;
        }
        if (fn_abort) {
            (void)fn_abort(pg->nccl_comm);
            pg->nccl_comm = NULL;
        }
    }
}

static void rt_dist_graph_abort_stuck(int gid) {
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS) return;
    int64_t pairs[18 * 2];
    int64_t cnt = w8c_dg_abort_stuck_collect((uint8_t *)&g_dgraph[gid], (int64_t)sizeof(RtDistGraph),
                                             (uint8_t *)pairs, (int64_t)sizeof(pairs));
    for (int64_t i = 0; i < cnt; ++i) {
        rt_dist_graph_abort_pg_stuck((int)pairs[2 * i], (uint64_t)pairs[2 * i + 1]);
    }
}

/* C4 (review MEDIUM-2): true for a collective (or comm-lane) verb issued while an aborted capture's peers are still
 * capturing (g_dg_pending, no capture open on this rank): it is refused locally until CGRAPH_END / CGRAPH_BEGIN. */
static inline bool rt_dist_graph_pending_refuses(const RtState *st, const char *verb) {
    if (!g_dg_pending.on || !st || !st->is_cuda || st->cu.is_capturing || !verb) return false;
    return dg_as_pending_refuses((const uint8_t *)verb, (int64_t)strlen(verb)) != 0;
}

/* CGRAPH_BEGIN <pg> (C4 B1): validates the declared verification group before the capture starts. */
static bool rt_dist_graph_decl_ok(int pg_id, char *errcode, char *errbuf, size_t errsz) {
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return false;
    if (!pg->is_nccl || !pg->nccl_comm) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CGRAPH_BEGIN %d: a graph's declared group must be a live NCCL process group", pg_id);
    return true;
}

/* CGRAPH_BEGIN <pg> succeeded: gid's verification group is pg from now on. */
static void rt_dist_graph_declare(int gid, int pg_id) {
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS || pg_id < 0 || pg_id >= RT_MAX_DIST_GROUPS) return;
    g_dgraph[gid].pg = pg_id;
    g_dgraph[gid].gen = g_dist_close_gen[pg_id];
    g_dgraph[gid].declared = true;
}

/* CGRAPH_BEGIN <pg> failed locally after validating pg: the peers capture and then verify on pg, so this rank's
 * next CGRAPH_END (no capture open) joins that verification poisoned. */
static void rt_dist_graph_note_begin_fail(int pg_id) {
    if (pg_id >= 0 && pg_id < RT_MAX_DIST_GROUPS) rt_dg_set_pending(pg_id, g_dist_close_gen[pg_id]);
}

static void rt_dg_sleep_ns(long ns) {
    struct timespec sl = { 0, ns };
    nanosleep(&sl, NULL);
}

/* Destroys the graph's marks (after its exec is gone) and clears its record. */
static void rt_dist_graph_release(RtState *st, int gid) {
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS) return;
    RtDistGraph *dg = &g_dgraph[gid];
    if (dg->marks || dg->tail_mark) {
        if (st && st->is_cuda && st->cu.loaded && st->cu.cuEventDestroy_v2 && !st->poisoned) {
            /* Destroying events mid-capture (another graph's CGRAPH_FREE) must not invalidate a
             * THREAD_LOCAL capture: relax this thread's mode around it, like rt_cgraph_discard. */
            CUstreamCaptureMode mode = CU_STREAM_CAPTURE_MODE_RELAXED;
            bool relaxed = st->cu.is_capturing && st->cu.cuThreadExchangeStreamCaptureMode &&
                           st->cu.cuThreadExchangeStreamCaptureMode(&mode) == CUDA_SUCCESS;
            for (uint32_t i = 0; dg->marks && i < dg->n_marks; ++i) {
                if (dg->marks[i]) (void)st->cu.cuEventDestroy_v2(dg->marks[i]);
            }
            if (dg->tail_mark) (void)st->cu.cuEventDestroy_v2(dg->tail_mark);
            if (relaxed) (void)st->cu.cuThreadExchangeStreamCaptureMode(&mode);
        }
        free(dg->marks);
    }
    free(dg->coll_pg);
    rt_dist_graph_reset(gid);
}

static uint64_t rt_dg_hash63(uint64_t h, int64_t extra) {
    return (uint64_t)dg_as_hash63((int64_t)h, extra);
}

/* Reserves space for two more replay marks (one collective) without uint32_t wrap or realloc(..., 0). */
static bool rt_dg_reserve_marks(RtDistGraph *dg) {
    if (!dg) return false;
    int64_t nc64 = dg_as_next_marks_cap((int64_t)dg->n_marks, (int64_t)dg->cap_marks);
    if (nc64 <= 0) return false;
    if ((uint32_t)nc64 <= dg->cap_marks) return true;
    uint32_t nc = (uint32_t)nc64;
    CUevent *nm = (CUevent *)realloc(dg->marks, (size_t)nc * sizeof(CUevent));
    if (!nm) return false;
    dg->marks = nm;
    uint8_t *np = (uint8_t *)realloc(dg->coll_pg, (size_t)(nc / 2u));
    if (!np) return false; /* marks keeps its larger block; cap_marks stays, so the next call retries */
    dg->coll_pg = np;
    dg->cap_marks = nc;
    return true;
}

/* Creates n DISABLE_TIMING events in relaxed capture mode (safe mid-capture). */
static bool rt_dg_create_events_relaxed(RtState *st, CUevent *evs, int n) {
    if (!st->cu.cuEventCreate) return false;
    CUstreamCaptureMode mode = CU_STREAM_CAPTURE_MODE_RELAXED;
    bool relaxed = st->cu.cuThreadExchangeStreamCaptureMode &&
                   st->cu.cuThreadExchangeStreamCaptureMode(&mode) == CUDA_SUCCESS;
    bool ok = true;
    for (int i = 0; i < n; ++i) {
        evs[i] = NULL;
        if (ok && (st->cu.cuEventCreate(&evs[i], 2u /* DISABLE_TIMING */) != CUDA_SUCCESS || !evs[i])) ok = false;
    }
    if (relaxed) (void)st->cu.cuThreadExchangeStreamCaptureMode(&mode);
    if (!ok) {
        for (int i = 0; i < n; ++i) {
            if (evs[i] && st->cu.cuEventDestroy_v2) (void)st->cu.cuEventDestroy_v2(evs[i]);
            evs[i] = NULL;
        }
    }
    return ok;
}

/* Creates the two marks of the next collective (relaxed capture mode: event creation mid-capture). */
static bool rt_dg_new_marks(RtState *st, RtDistGraph *dg, CUevent *pre, CUevent *post) {
    CUevent evs[2] = { NULL, NULL };
    if (!rt_dg_reserve_marks(dg) || !rt_dg_create_events_relaxed(st, evs, 2)) return false;
    dg->marks[dg->n_marks++] = evs[0];
    dg->marks[dg->n_marks++] = evs[1];
    dg->has_replay_marks = true;
    *pre = evs[0];
    *post = evs[1];
    dg->sparse_tail = false; /* every marked collective (all-reduce, gather / scatter / broadcast, multi) ends a sparse tail */
    dg->sparse_tail_mask = 0u;
    return true;
}

/* Sparse replay marks (opt-in per group: DIST_GRAPH_MARKS <pg> <stride>, or ALIEN_ML_DIST_GRAPH_MARK_STRIDE).
 * The two event-record marks of a captured NCCL all-reduce cost a few microseconds each per replay (about 4 us per
 * collective on a 2-GPU PCIe pair in m15_dist_graph_sparse_marks_test), which adds up in decode graphs that capture
 * two all-reduces per layer. With stride N > 1, only every N-th captured collective of the graph (indices N-1, 2N-1,
 * ...) keeps its marks; the others are captured unmarked. Hang detection stays bounded: a collective stuck in an
 * unmarked all-reduce stops the stream in front of the next marked collective, whose clock then starts by the
 * M5 launch-wait rule (ALIEN_ML_NCCL_LAUNCH_WAIT_MS) and expires after the tightest group timeout in the active
 * unmarked span; an unmarked tail after the last marked collective is clocked the same way from the moment that
 * collective completed (sparse_tail). The cost is coarser attribution and a detection bound of launch-wait + timeout
 * instead of timeout; it also requires every stretch of N collectives plus the compute between them to finish within
 * the launch-wait bound, so the policy is refused (stride 1 kept) when ALIEN_ML_NCCL_LAUNCH_WAIT_MS is 0 or when
 * ALIEN_ML_DIST_ONESHOT_MARKS=1 forces full marks. Default stride 1 = the C3/C4 marks unchanged. */
static uint32_t g_dg_mark_stride[RT_MAX_DIST_GROUPS]; /* 0 = follow the env (default 1) */
static uint64_t g_dg_mark_gen[RT_MAX_DIST_GROUPS];    /* g_dist_close_gen[pg] when the verb set it */

/* Effective mark stride of pg: the DIST_GRAPH_MARKS value set on the live instance of pg, else the env, else 1. */
static uint32_t rt_dg_mark_stride(int pg_id) {
    int64_t sg = (pg_id >= 0 && pg_id < RT_MAX_DIST_GROUPS)
        ? ((int64_t)g_dg_mark_stride[pg_id] | ((int64_t)(g_dg_mark_gen[pg_id] == g_dist_close_gen[pg_id] ? 1 : 0) << 32))
        : 0;
    const char *e = getenv("ALIEN_ML_DIST_GRAPH_MARK_STRIDE");
    const char *es = e ? e : "";
    return (uint32_t)dg_as_mark_stride((int64_t)pg_id, rt_nccl_launch_wait_ms(), rt_os_marks_env() ? 1 : 0, sg,
                                       (const uint8_t *)es, (int64_t)strlen(es));
}

/* C4 coordinator: a captured one-shot collective carries NO replay marks (two event-record nodes cost ~3 us per
 * collective on replay). Its slots hold NULL; the replay wait skips it in the mark walk and clocks it from the
 * channel's host progress words instead (rt_os_progress), and its kernel bounds itself (abort word, poison word,
 * %globaltimer deadline). */
static bool rt_dg_null_marks(RtDistGraph *dg) {
    if (!rt_dg_reserve_marks(dg)) return false;
    dg->marks[dg->n_marks++] = NULL;
    dg->marks[dg->n_marks++] = NULL;
    return true;
}

/* Records one replay mark on the capturing stream. */
static bool rt_dg_mark(CUevent ev, CUstream s) {
    return g_dg.cuEventRecordWithFlags(ev, s, RT_CU_EVENT_RECORD_EXTERNAL) == CUDA_SUCCESS;
}

/* Enqueues one captured allreduce on stream s (NCCL, or the C4 one-shot path when eligible, or the Wave 6 two-shot
 * kernel on the same channel above its crossover). Returns the transport kind folded into the record hash (0 = NCCL,
 * 1 = one-shot, 2 = two-shot), or -1 if the enqueue failed. */
static int rt_dg_enqueue_allreduce(RtState *st, RtDistGroup *pg, const void *in, void *out, size_t numel,
                                   ncclDataType_t ndt, int alien_dtype, int red_op, CUstream s) {
    if (numel == 0) return 0;
    /* C4: the choice is a function of agreed state (channel ready, agreed threshold) and of the record itself
     * (bytes, dtype, op), so every rank makes it identically; the kind is part of the capture hash anyway. */
    size_t bytes = numel * rt_dtype_size((RtDtype)alien_dtype);
    RtOsChan *c = rt_os_eligible(pg, bytes, alien_dtype, red_op, (CUdeviceptr)(uintptr_t)in, (CUdeviceptr)(uintptr_t)out);
    if (c) {
        bool two = rt_os_twoshot(pg, c, bytes);
        bool ok = two ? rt_ts_launch(st, pg, c, (CUdeviceptr)(uintptr_t)in, (CUdeviceptr)(uintptr_t)out, bytes,
                                     alien_dtype, red_op, s)
                      : rt_os_launch(st, pg, c, (CUdeviceptr)(uintptr_t)in, (CUdeviceptr)(uintptr_t)out, numel,
                                     alien_dtype, red_op, s);
        if (!ok) return -1;
        int gid = st->cu.capturing_gid;
        if (gid > 0 && gid < RT_MAX_CGRAPHS) g_os_gcolls[gid]++;
        g_osg.n_captured++;
        return two ? 2 : 1;
    }
    ncclRedOp_t nop = (red_op == 0) ? ncclSum : (red_op == 1 ? ncclAvg : ncclMax);
    return g_nccl.ncclAllReduce(in, out, numel, ndt, nop, pg->nccl_comm, s) == ncclSuccess ? 0 : -1;
}

/* One captured collective's schedule record (folded into the graph hash; 48 bytes, no padding). */
typedef struct {
    int32_t pg, op;     /* op: 1 allreduce, 2 allgather, 3 reducescatter, 4 broadcast, 8 allreduce_multi */
    int64_t seq, numel; /* numel: input elements (multi: padded flat elements) */
    int32_t dtype, meta;/* meta: red_op, broadcast root, or multi meta3 (sizes hash << 2 | red_op) */
    int32_t kind, n;    /* kind: rt_dg_enqueue_allreduce transport (0 = NCCL); n: multi tensor count */
    uint64_t aux;       /* multi: 64-bit FNV of the per-tensor sizes */
} RtDgRec;
_Static_assert(sizeof(RtDgRec) == 48 && offsetof(RtDgRec, pg) == 0 && offsetof(RtDgRec, op) == 4 &&
               offsetof(RtDgRec, seq) == 8 && offsetof(RtDgRec, numel) == 16 && offsetof(RtDgRec, dtype) == 24 &&
               offsetof(RtDgRec, meta) == 28 && offsetof(RtDgRec, kind) == 32 && offsetof(RtDgRec, n) == 36 &&
               offsetof(RtDgRec, aux) == 40, "RtDgRec layout must match DgRec");

static int32_t rt_dg_rec_kind(const RtDistGraph *dg, int pg_id, int kind) {
    return (int32_t)dg_as_rec_kind((int64_t)dg->pg, (int64_t)pg_id, (int64_t)kind);
}

/* Folds one successfully enqueued collective of pg_id into gid's record. */
/* Stream being captured by the collective in flight (set by rt_dg_capture_prologue). */
static CUstream g_dg_cap_s;

/* Queries current capture dependencies on stream s (returns NULL on absence/failure). */
static void *const *rt_dg_get_cap_deps(CUstream s, size_t *nd_out) {
    *nd_out = 0;
    if (!g_dg.cuStreamGetCaptureInfo_v2 || !s) return NULL;
    int status = 0;
    uint64_t id = 0;
    void *graph = NULL, *const *deps = NULL;
    if (g_dg.cuStreamGetCaptureInfo_v2(s, &status, &id, &graph, &deps, nd_out) != CUDA_SUCCESS || !deps) {
        *nd_out = 0;
        return NULL;
    }
    return deps;
}

/* Saves the capture dependencies right after a captured collective (the anchor of the final one-shot barrier). A failed
 * query only falls back to a barrier at the end of the graph (tail_ok = false). */
static void rt_dg_save_tail(RtDistGraph *dg) {
    dg->tail_ok = false;
    size_t nd = 0;
    void *const *deps = rt_dg_get_cap_deps(g_dg_cap_s, &nd);
    if (!deps || nd == 0 || nd > 64) return;
    if (nd > dg->tail_cap || !dg->tail) {
        void **nt = (void **)realloc(dg->tail, nd * sizeof(void *));
        if (!nt) return;
        dg->tail = nt;
        dg->tail_cap = (uint32_t)nd;
    }
    memcpy(dg->tail, deps, nd * sizeof(void *));
    dg->tail_n = (uint32_t)nd;
    dg->tail_ok = true;
}

static void rt_dg_capture_commit_ex(RtDistGraph *dg, int pg_id, const RtDgRec *rec, bool sparse_unmarked, int64_t lw_ms) {
    rt_dg_save_tail(dg);
    uint32_t idx = dg->n;
    RtDgRec out_rec;
    W8cDgCommitIn cin = {
        pg_id, rec->op, rec->seq, rec->numel, rec->dtype, rec->meta, rec->kind, rec->n, (int64_t)rec->aux,
        (int64_t)g_dist_close_gen[pg_id], sparse_unmarked ? 1 : 0, lw_ms
    };
    int64_t cpg = w8c_dg_commit_state((uint8_t *)dg, (int64_t)sizeof(*dg), (uint8_t *)&out_rec, (int64_t)sizeof(out_rec),
                                      (const uint8_t *)&cin, (int64_t)sizeof(cin));
    if (cpg >= 0) dg->coll_pg[idx] = (uint8_t)cpg;
    dg->hash = (uint64_t)dg_as_fold_rec((const uint8_t *)&out_rec, (int64_t)sizeof(out_rec), (int64_t)dg->hash);
    g_dg.n_captured++;
}

static void rt_dg_capture_commit(RtDistGraph *dg, int pg_id, const RtDgRec *rec) {
    rt_dg_capture_commit_ex(dg, pg_id, rec, false, 0);
}

#define RT_DG_FAIL(code, ...) do { strcpy(errcode, code); snprintf(errbuf, errsz, __VA_ARGS__); return false; } while (0)
#define RT_DG_FAILN(code, ...) do { strcpy(errcode, code); snprintf(errbuf, errsz, __VA_ARGS__); return NULL; } while (0)

/* Common prologue of every graph-captured collective (see the header comment): the open capture, the group, the
 * negotiation and the graph's group rules. Any failure is local: the wire layer aborts this rank's capture, and
 * peers that keep capturing fail at CGRAPH_END's verification. Returns the group (and the graph in *dgp). */
static RtDistGroup *rt_dg_capture_prologue(RtState *st, int pg_id, const char *what, RtDistGraph **dgp,
                                           char *errcode, char *errbuf, size_t errsz) {
    g_fx.t0_ns = 0; /* not an executed collective: keep it out of dist_colls / dist_coll_ns */
    g_dg_cap_s = st->cu.stream;
    int gid = st->cu.capturing_gid;
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS) RT_DG_FAILN("ERR_INVALID_ARG", "no CUDA Graph capture in progress");
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return NULL;
    RtDistGraph *dg = &g_dgraph[gid];
    bool negotiated = pg->world_size <= 1 ? rt_dist_graph_req(st, pg) != 0 : pg->fx_graph_ok != 0;
    int64_t pflags = ((pg->is_nccl && pg->nccl_comm) ? 1 : 0) | (pg->world_size > 1 ? 2 : 0) |
                     (rt_fx_enabled(st) ? 4 : 0) | (negotiated ? 8 : 0) |
                     (g_dg.cuEventRecordWithFlags ? 16 : 0) | (dg->declared ? 32 : 0) |
                     ((dg->pg >= 0 && rt_dist_group_within(pg_id, dg->pg)) ? 64 : 0);
    int64_t prc = dg_as_prologue_check(pflags, (int64_t)dg->pg, (int64_t)pg_id, (int64_t)dg->n);
    if (prc >= -5 && prc <= -1) {
        static const char *const perrs[5] = {
            "dist operations cannot run during CUDA Graph capture (needs an NCCL process group)",
            "dist operations cannot run during CUDA Graph capture (ALIEN_ML_DIST_FAST_EXCHANGE=0)",
            "dist operations cannot run during CUDA Graph capture unless graph collectives are negotiated on pg",
            "a CUDA Graph may capture collectives of one process group only; declare a containing group with CGRAPH_BEGIN <pg>",
            "graph-captured collective refused: pg is not contained in the group declared by CGRAPH_BEGIN"
        };
        RT_DG_FAILN("ERR_INVALID_ARG", "%s (%s on pg %d, graph %d)", perrs[-prc - 1], what, pg_id, gid);
    }
    if (dg->pg < 0) {
        dg->try_pg = pg_id;
        dg->try_gen = g_dist_close_gen[pg_id];
    }
    if (prc == -6) RT_DG_FAILN("ERR_INVALID_ARG", "too many collectives in one CUDA Graph");
    *dgp = dg;
    return pg;
}

/* Output of a captured collective: the given tensor (into_h != 0: dtype / numel / device checked) or a new tensor
 * allocated during capture (owned by the graph: replays write it, like any capture-time output). *in is
 * re-resolved after an allocation (the slot table may move). Returns the output slot or NULL; *out_slot is the
 * new slot index (-1 = none) to free on a later failure. */
static RtSlot *rt_dg_capture_out(RtState *st, uint64_t in_h, RtSlot **in, uint64_t into_h, int64_t want, uint64_t *out_h,
                                 int *out_slot, const char *what, char *errcode, char *errbuf, size_t errsz) {
    *out_slot = -1;
    if (into_h != 0) {
        RtSlot *out = rt_lookup_handle(st, into_h);
        if (!out) RT_DG_FAILN("ERR_STALE_HANDLE", "stale output handle");
        if (out->dtype != (*in)->dtype || out->numel != want || !out->is_cuda) {
            RT_DG_FAILN("ERR_INVALID_ARG", "graph-captured %s output must be a CUDA tensor of the input dtype with %" PRId64
                        " elements", what, want);
        }
        *out_h = into_h;
        return out;
    }
    int slot = rt_alloc_slot(st, (*in)->dtype, want, out_h, errbuf, errsz);
    if (slot < 0) {
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return NULL;
    }
    *in = rt_lookup_handle(st, in_h);
    if (!*in) {
        rt_free_slot_idx(st, slot);
        RT_DG_FAILN("ERR_STALE_HANDLE", "stale input handle");
    }
    *out_slot = slot;
    return &st->slots[slot];
}

/* CUDA input of a captured collective with an NCCL dtype. */
static RtSlot *rt_dg_capture_in(RtState *st, uint64_t in_h, ncclDataType_t *ndt, const char *what,
                                char *errcode, char *errbuf, size_t errsz) {
    RtSlot *in = rt_lookup_handle(st, in_h);
    if (!in) RT_DG_FAILN("ERR_STALE_HANDLE", "stale input handle");
    if (!in->is_cuda || !rt_dtype_to_nccl(in->dtype, ndt)) {
        RT_DG_FAILN("ERR_INVALID_ARG", "graph-captured %s needs a CUDA tensor of an NCCL dtype", what);
    }
    return in;
}

/* Enqueues the NCCL op of one captured collective between its two marks (op: 2 allgather, 3 reducescatter,
 * 4 broadcast; count = NCCL count). Returns false on any enqueue failure (nothing ran: capture only). */
static bool rt_dg_enqueue_marked(RtState *st, RtDistGraph *dg, RtDistGroup *pg, int op, const void *sb, void *rb,
                                 size_t count, ncclDataType_t ndt, int red_op, int root) {
    CUevent pre = NULL, post = NULL;
    if (!rt_dg_new_marks(st, dg, &pre, &post)) return false;
    CUstream s = st->cu.stream;
    bool ok = rt_dg_mark(pre, s);
    if (ok && count > 0) {
        ncclRedOp_t nop = (red_op == 0) ? ncclSum : (red_op == 1 ? ncclAvg : ncclMax);
        ncclResult_t nr = (ncclResult_t)4; /* ncclInvalidArgument */
        if (op == 2) nr = g_nccl.ncclAllGather(sb, rb, count, ndt, pg->nccl_comm, s);
        else if (op == 3) nr = g_nccl.ncclReduceScatter(sb, rb, count, ndt, nop, pg->nccl_comm, s);
        else if (op == 4) nr = g_nccl.ncclBroadcast(sb, rb, count, ndt, root, pg->nccl_comm, s);
        ok = nr == ncclSuccess;
    }
    return ok && rt_dg_mark(post, s);
}

/* Enqueues one captured all-reduce of numel elements from in to out (in place iff in == out) and folds its record into
 * dg (the body shared by DIST_ALLREDUCE's slot form and the C5 pointer form). Returns false with the error set; nothing
 * ran on the communicator (capture only), so the group stays healthy and the caller frees what it allocated. */
static bool rt_dg_capture_allreduce_core(RtState *st, RtDistGraph *dg, RtDistGroup *pg, int pg_id, int64_t seq_num,
                                         int red_op, CUdeviceptr in_p, CUdeviceptr out_p, int64_t numel, RtDtype dtype,
                                         ncclDataType_t ndt, char *errcode, char *errbuf, size_t errsz) {
    CUevent pre = NULL, post = NULL;
    CUstream s = st->cu.stream;
    int kind = -1;
    /* C4: a one-shot collective (eligibility = agreed state + the record, as in rt_dg_enqueue_allreduce) is captured
     * without replay marks (rt_dg_null_marks); everything else keeps the two marks. */
    const bool os_nomark = numel > 0 && !rt_os_marks_env() &&
                           rt_os_eligible(pg, (size_t)numel * rt_dtype_size(dtype), (int)dtype, red_op, in_p, out_p) != NULL;
    const uint32_t mstride = os_nomark ? 1u : rt_dg_mark_stride(pg_id);
    const int64_t cap_mode = dg_as_capture_mode(numel, os_nomark ? 1 : 0, (int64_t)mstride, (int64_t)dg->n);
    bool sparse_unmarked = false;
    if (cap_mode == 0 || cap_mode == 1) {
        /* cap_mode 0 = one-shot (self-bounded); cap_mode 1 = sparse marks (bounded by next mark / sparse tail). */
        if (!rt_dg_null_marks(dg)) RT_DG_FAIL("ERR_OOM", "could not grow the replay mark table of a graph-captured collective");
        kind = rt_dg_enqueue_allreduce(st, pg, (const void *)(uintptr_t)in_p, (void *)(uintptr_t)out_p,
                                       (size_t)numel, ndt, (int)dtype, red_op, s);
        if (cap_mode == 0 && kind != 1 && kind != 2) kind = -1; /* unmarked must be one-/two-shot, never unclocked NCCL */
        if (cap_mode == 1 && kind == 0) sparse_unmarked = true;
    } else {
        if (!rt_dg_new_marks(st, dg, &pre, &post)) {
            RT_DG_FAIL("ERR_OOM", "could not create the replay marks of a graph-captured collective");
        }
        kind = rt_dg_mark(pre, s) ? 0 : -1;
        if (kind >= 0 && numel > 0) {
            kind = rt_dg_enqueue_allreduce(st, pg, (const void *)(uintptr_t)in_p, (void *)(uintptr_t)out_p,
                                           (size_t)numel, ndt, (int)dtype, red_op, s);
        }
        if (kind >= 0 && !rt_dg_mark(post, s)) kind = -1;
    }
    if (kind < 0) {
        RT_DG_FAIL("ERR_DIST_NCCL", "enqueueing the all-reduce (%s) into the CUDA Graph capture failed",
                   os_nomark ? "one-shot" : "NCCL");
    }
    /* W7 R2: a narrowed two-shot grid is part of the schedule; sparse_lw > 0 when sparse_unmarked. */
    RtDgRec rec = {
        pg_id, 1, seq_num, numel, (int32_t)dtype, red_op, rt_dg_rec_kind(dg, pg_id, kind), 0,
        (kind == 2 && st->cu.ts_cap) ? st->cu.ts_cap : 0u
    };
    rt_dg_capture_commit_ex(dg, pg_id, &rec, sparse_unmarked, sparse_unmarked ? rt_nccl_launch_wait_ms() : 0);
    return true;
}

/* Unified slot capture path for DIST_ALLREDUCE (1), DIST_ALLGATHER (2), DIST_REDUCESCATTER (3), DIST_BROADCAST (4). */
static bool rt_dg_capture_slot_op(RtState *st, int op, int pg_id, int64_t seq_num, const char *op_str,
                                  int src_rank, uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                                  char *errcode, char *errbuf, size_t errsz) {
    static const char *const whats[4] = { "DIST_ALLREDUCE", "DIST_ALLGATHER", "DIST_REDUCESCATTER", "DIST_BROADCAST" };
    const char *what = whats[op - 1];
    RtDistGraph *dg = NULL;
    RtDistGroup *pg = rt_dg_capture_prologue(st, pg_id, what, &dg, errcode, errbuf, errsz);
    if (!pg) return false;
    int meta = 0;
    if (op == 1 || op == 3) {
        meta = op_str ? (int)dg_as_parse_redop((const uint8_t *)op_str, (int64_t)strlen(op_str), 1) : -1;
        if (meta < 0) RT_DG_FAIL("ERR_INVALID_ARG", "unsupported %s op: %s", what, op_str);
    } else if (op == 4) {
        if (src_rank < 0 || src_rank >= pg->world_size) RT_DG_FAIL("ERR_INVALID_ARG", "invalid src_rank %d", src_rank);
        meta = src_rank;
    }
    ncclDataType_t ndt = ncclFloat32;
    RtSlot *in = rt_dg_capture_in(st, in_h, &ndt, what, errcode, errbuf, errsz);
    if (!in) return false;
    int64_t want = in->numel, count = in->numel;
    if (op == 2) {
        want = dg_as_allgather_total(in->numel, (int64_t)pg->world_size);
        if (want < 0) RT_DG_FAIL("ERR_INVALID_ARG", "allgather output size overflow");
    } else if (op == 3) {
        want = dg_as_reducescatter_chunk(in->numel, (int64_t)pg->world_size);
        if (want < 0) {
            RT_DG_FAIL("ERR_INVALID_ARG", "an uneven DIST_REDUCESCATTER (numel %" PRId64 " %% world_size %d != 0: floor shards "
                       "via grouped ncclReduce) cannot be captured into a CUDA Graph; pad the input", in->numel, pg->world_size);
        }
        count = want;
    }
    int out_slot = -1;
    RtSlot *out = rt_dg_capture_out(st, in_h, &in, into_h, want, out_h, &out_slot, what, errcode, errbuf, errsz);
    if (!out) return false;
    if (op == 1) {
        if (!rt_dg_capture_allreduce_core(st, dg, pg, pg_id, seq_num, meta, in->dev_ptr, out->dev_ptr,
                                          in->numel, in->dtype, ndt, errcode, errbuf, errsz)) {
            rt_free_slot_idx(st, out_slot);
            return false;
        }
        return true;
    }
    if (!rt_dg_enqueue_marked(st, dg, pg, op, (const void *)(uintptr_t)in->dev_ptr, (void *)(uintptr_t)out->dev_ptr,
                              (size_t)count, ndt, op == 3 ? meta : 0, op == 4 ? meta : 0)) {
        rt_free_slot_idx(st, out_slot);
        RT_DG_FAIL("ERR_DIST_NCCL", "enqueueing the NCCL %s into the CUDA Graph capture failed", what);
    }
    RtDgRec rec = { pg_id, op, seq_num, in->numel, (int32_t)in->dtype, meta, 0, 0, 0 };
    rt_dg_capture_commit(dg, pg_id, &rec);
    return true;
}

static bool rt_dist_graph_capture_allreduce(RtState *st, int pg_id, int64_t seq_num, const char *op_str,
                                            uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                                            char *errcode, char *errbuf, size_t errsz) {
    return rt_dg_capture_slot_op(st, 1, pg_id, seq_num, op_str, 0, in_h, into_h, out_h, errcode, errbuf, errsz);
}

/* persist-dist C5: pointer-level capture entry points for engines that own raw device buffers instead of slots
 * (rt_cuda_llama3_tp4.h's whole-step decode graph). Same prologue (open capture, negotiated group, declared-group
 * rules), the same 48 B record folded into the capture hash, the same marks and the same rt_dg_enqueue_allreduce
 * one-shot hook as the slot forms, so CGRAPH_END's verification, the per-replay header exchange, the bounded replay
 * wait, the final one-shot barrier / commit and the abort / drain paths apply unchanged. The caller owns the buffers
 * and must keep them alive (and at 16-byte aligned device addresses for the one-shot path) while the graph lives.
 * red_op: 0 sum, 2 max (1 = mean stays NCCL). */
static bool rt_dist_graph_capture_allreduce_ptr(RtState *st, int pg_id, int64_t seq_num, int red_op, CUdeviceptr in_p,
                                                CUdeviceptr out_p, int64_t numel, RtDtype dtype,
                                                char *errcode, char *errbuf, size_t errsz) {
    RtDistGraph *dg = NULL;
    ncclDataType_t ndt = ncclFloat32;
    RtDistGroup *pg = rt_dg_capture_prologue(st, pg_id, "DIST_ALLREDUCE", &dg, errcode, errbuf, errsz);
    if (!pg) return false;
    if (red_op < 0 || red_op > 2 || numel < 0 || !in_p || !out_p || !rt_dtype_to_nccl(dtype, &ndt)) {
        RT_DG_FAIL("ERR_INVALID_ARG", "graph-captured all-reduce needs device buffers, an NCCL dtype and sum / mean / max");
    }
    return rt_dg_capture_allreduce_core(st, dg, pg, pg_id, seq_num, red_op, in_p, out_p, numel, dtype, ndt,
                                        errcode, errbuf, errsz);
}

/* C5 pointer form of the captured all-gather (equal counts): out holds world_size x numel elements. */
static bool rt_dist_graph_capture_allgather_ptr(RtState *st, int pg_id, int64_t seq_num, CUdeviceptr in_p,
                                                CUdeviceptr out_p, int64_t numel, RtDtype dtype,
                                                char *errcode, char *errbuf, size_t errsz) {
    RtDistGraph *dg = NULL;
    ncclDataType_t ndt = ncclFloat32;
    RtDistGroup *pg = rt_dg_capture_prologue(st, pg_id, "DIST_ALLGATHER", &dg, errcode, errbuf, errsz);
    if (!pg) return false;
    if (numel < 0 || !in_p || !out_p || !rt_dtype_to_nccl(dtype, &ndt)) {
        RT_DG_FAIL("ERR_INVALID_ARG", "graph-captured all-gather needs device buffers and an NCCL dtype");
    }
    if (!rt_dg_enqueue_marked(st, dg, pg, 2, (const void *)(uintptr_t)in_p, (void *)(uintptr_t)out_p,
                              (size_t)numel, ndt, 0, 0)) {
        RT_DG_FAIL("ERR_DIST_NCCL", "enqueueing the NCCL all-gather into the CUDA Graph capture failed");
    }
    RtDgRec rec = { pg_id, 2, seq_num, numel, (int32_t)dtype, 0, 0, 0, 0 };
    rt_dg_capture_commit(dg, pg_id, &rec);
    return true;
}

static bool rt_dist_graph_capture_allgather(RtState *st, int pg_id, int64_t seq_num, uint64_t in_h, uint64_t into_h,
                                            uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return rt_dg_capture_slot_op(st, 2, pg_id, seq_num, NULL, 0, in_h, into_h, out_h, errcode, errbuf, errsz);
}

static bool rt_dist_graph_capture_broadcast(RtState *st, int pg_id, int64_t seq_num, int src_rank, uint64_t in_h,
                                            uint64_t into_h, uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return rt_dg_capture_slot_op(st, 4, pg_id, seq_num, NULL, src_rank, in_h, into_h, out_h, errcode, errbuf, errsz);
}

static bool rt_dist_graph_capture_reducescatter(RtState *st, int pg_id, int64_t seq_num, const char *op_str, uint64_t in_h,
                                                uint64_t into_h, uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return rt_dg_capture_slot_op(st, 3, pg_id, seq_num, op_str, 0, in_h, into_h, out_h, errcode, errbuf, errsz);
}

/* Resolves the live verification group of a graph, or fails locally (destroyed / re-created / aborted). */
static RtDistGroup *rt_dg_group(int gid, char *errcode, char *errbuf, size_t errsz) {
    RtDistGraph *dg = &g_dgraph[gid];
    if (dg->pg < 0 || dg->pg >= RT_MAX_DIST_GROUPS) return NULL;
    RtDistGroup *pg = &g_dist_groups[dg->pg];
    if (!pg->active || g_dist_close_gen[dg->pg] != dg->gen) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_DIST_GROUP_ABORTED",
                   "CUDA Graph %d captured collectives of process group %d, which was destroyed since; CGRAPH_FREE it and re-capture",
                   gid, dg->pg);
        return NULL;
    }
    if (pg->aborted || !pg->nccl_comm) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_DIST_GROUP_ABORTED", "CUDA Graph %d: process group %d is aborted", gid, dg->pg);
        return NULL;
    }
    return pg;
}

static bool rt_dg_preflight_exchange(RtState *st, RtDistGroup *pg, int op, uint64_t hash, int64_t extra,
                                     uint32_t n_colls, bool local_ok, char *ec, char *eb, size_t ebsz) {
    DistPreflight rec = {
        pg->pg_id, local_ok ? op : -1, pg->graph_seq,
        (hash || extra) ? (int64_t)rt_dg_hash63(hash, extra) : 0, -1, (int32_t)n_colls
    };
    return dist_nccl_preflight(st, pg, &rec, true, NULL, ec, eb, ebsz);
}

/* C4: every OTHER group with captured collectives is still the live group the graph captured. */
static bool rt_dg_used_live(int gid, char *errcode, char *errbuf, size_t errsz) {
    const RtDistGraph *dg = &g_dgraph[gid];
    int64_t act_m = 0, ab_m = 0, cm_m = 0;
    for (int g = 0; g < RT_MAX_DIST_GROUPS; ++g) {
        if (g_dist_groups[g].active) act_m |= (INT64_C(1) << g);
        if (g_dist_groups[g].aborted) ab_m |= (INT64_C(1) << g);
        if (g_dist_groups[g].nccl_comm) cm_m |= (INT64_C(1) << g);
    }
    int64_t rc = w8c_dg_check_used_live((const uint8_t *)dg, (int64_t)sizeof(*dg),
                                        (const uint8_t *)g_dist_close_gen, (int64_t)sizeof(g_dist_close_gen),
                                        act_m | (ab_m << 16) | (cm_m << 32));
    if (rc < 0) return true;
    int g = (int)(rc & 0xff);
    return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_GROUP_ABORTED",
                        "CUDA Graph %d captured collectives of process group %d, which is %s since; "
                        "CGRAPH_FREE it and re-capture", gid, g, (rc >> 8) ? "destroyed" : "aborted");
}

/* CGRAPH_END hook: verifies a graph with collectives (or a declared group) across its verification group. local_ok =
 * false means this rank's capture failed after recording collectives (end capture / instantiate): join with a
 * poisoned record so every rank fails together, keeping the caller's error. Returns false on any failure (the
 * caller discards the graph). */
static bool rt_dist_graph_end_verify(RtState *st, int gid, bool local_ok, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_dg_needs_verify(gid)) return local_ok;
    RtDistGraph *dg = &g_dgraph[gid];
    char gc[64] = {0}, gb[256] = {0};
    RtDistGroup *pg = rt_dg_group(gid, gc, gb, sizeof(gb));
    if (!pg) {
        if (local_ok) rt_op_errf(errcode, errbuf, errsz, gc, "%s", gb);
        return false;
    }
    if (local_ok && !rt_dg_used_live(gid, errcode, errbuf, errsz)) local_ok = false; /* joins poisoned below */
    char ec[64] = {0}, eb[256] = {0};
    bool ok = rt_dg_preflight_exchange(st, pg, RT_DIST_OP_GRAPH_CAPTURE, dg->hash, 0, dg->n, local_ok, ec, eb, sizeof(eb));
    if (!local_ok) return false;
    if (!ok) {
        const char *code = ec[0] ? ec : "ERR_INTERNAL";
        return rt_dist_errf(errcode, errbuf, errsz, code,
                            "CGRAPH_END capture verification (%u collectives, verified on pg %d): %s%s", dg->n, dg->pg, eb,
                            strcmp(code, "ERR_DIST_SCHEDULE_MISMATCH") == 0
                                ? " (ranks captured different collectives: count, order, group, root, op, dtype or size)" : "");
    }
    pg->graph_seq++;
    return true;
}

/* CGRAPH_END hook when no capture is open: if an aborted capture had recorded collectives of a group (or declared
 * one), join that group's CGRAPH_END verification with a poisoned record (op -1, seq = the agreed graph_seq), so the
 * peers fail with ERR_DIST_PEER_REJECTED right away instead of timing out and aborting the group. graph_seq
 * does not advance on any rank (the exchange fails everywhere). ALIEN_ML_DIST_REJECT_TOGETHER=0 disables it,
 * like the eager poisoned join. Appends a note to errbuf (the caller's "no active capture" error). */
static void rt_dist_graph_join_pending(RtState *st, char *errbuf, size_t errsz) {
    if (!g_dg_pending.on) return;
    RtDistGraphPending pd = g_dg_pending;
    g_dg_pending.on = false;
    const char *rt_env = getenv("ALIEN_ML_DIST_REJECT_TOGETHER");
    if (!st || st->poisoned || (rt_env && strcmp(rt_env, "0") == 0) || pd.pg < 0 || pd.pg >= RT_MAX_DIST_GROUPS) return;
    RtDistGroup *pg = &g_dist_groups[pd.pg];
    if (!pg->active || pg->aborted || !pg->nccl_comm || g_dist_close_gen[pd.pg] != pd.gen) return;
    char ec[64] = {0}, eb[256] = {0};
    (void)rt_dg_preflight_exchange(st, pg, -1, 0, 0, 0, false, ec, eb, sizeof(eb));
    if (errbuf && errsz > 0) {
        size_t used = strlen(errbuf);
        if (used < errsz) {
            snprintf(errbuf + used, errsz - used,
                     " (capture aborted by earlier failure; joined pg %d CGRAPH_END verification rejected: %s)",
                     pd.pg, ec[0] ? ec : "ok");
        }
    }
}

/* Per-collective NCCL timeout of pg (the group timeout, ALIEN_ML_NCCL_TIMEOUT_MS overrides; 0 = none). */
static int64_t rt_dg_timeout_ms(const RtDistGroup *pg) {
    const char *ov = getenv("ALIEN_ML_NCCL_TIMEOUT_MS");
    const char *es = ov ? ov : "";
    return dg_as_timeout_ms(pg ? (int64_t)pg->timeout_ms : 0, (const uint8_t *)es, (int64_t)strlen(es));
}

static bool rt_dg_needs_commit(const RtDistGraph *dg) {
    return dg_as_needs_commit((int64_t)dg->pg, (int64_t)dg->used) != 0;
}

/* Groups a failed replay aborts: every group with captured collectives, plus V when the graph commits on V. */
static uint32_t rt_dg_abort_set(const RtDistGraph *dg) {
    return (uint32_t)dg_as_abort_set((int64_t)dg->pg, (int64_t)dg->used);
}

static void rt_dg_abort_replay(RtState *st, const RtDistGraph *dg, RtDistGroup *stuck) {
    rt_dg_streams_ensure(st);
    uint32_t all = rt_dg_abort_set(dg);
    uint32_t others = all & ~(1u << (int)(stuck - g_dist_groups));
    if (others == 0) {
        rt_nccl_abort_comm(stuck); /* bounded helper-thread abort; on expiry it poisons the session */
        return;
    }
    rt_dg_abort_mask(st, all);
    if (stuck->nccl_comm) rt_nccl_abort_comm(stuck); /* not live NCCL in the mask walk: still mark it aborted */
}

/* Marks every group with captured collectives aborted (stream fault: no NCCL teardown can be trusted). */
static void rt_dg_abort_state(const RtDistGraph *dg) {
    for (int g = 0; g < RT_MAX_DIST_GROUPS; ++g) {
        if (dg->used & (1u << g)) rt_dist_abort_group(&g_dist_groups[g]);
    }
}

/* C4 one-shot: groups of graph gid whose one-shot channel is live, when the graph captured one-shot collectives. */
static uint32_t rt_dg_os_mask(const RtDistGraph *dg, int gid) {
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS || (g_os_gcolls[gid] == 0 && !dg->fin_barrier)) return 0;
    uint32_t m = 0;
    for (int g = 0; g < RT_MAX_DIST_GROUPS; ++g) {
        if ((dg->used & (1u << g)) && rt_os_chan(&g_dist_groups[g]) != NULL) m |= 1u << g;
    }
    return m;
}

/* First non-zero one-shot error word over mask (0 = none); *gp = its group. */
static uint32_t rt_dg_os_error(uint32_t mask, int *gp) {
    for (int g = 0; mask != 0 && g < RT_MAX_DIST_GROUPS; ++g) {
        if (!(mask & (1u << g))) continue;
        uint32_t e = rt_os_error(&g_dist_groups[g]);
        if (e != 0) {
            if (gp) *gp = g;
            return e;
        }
    }
    return 0;
}

/* Raises the abort word of every one-shot channel in mask BEFORE any communicator abort, so the replay's remaining
 * one-shot kernels exit within microseconds (NCCL kernels drain at ~1.7 s each), then measures the local drain
 * (up to 50 ms). Returns the drain time in us, or -1 (not drained: NCCL kernels of a hybrid graph still pending). */
static double rt_dg_os_abort(RtState *st, uint32_t mask, bool measure) {
    if (mask == 0) return -1.0;
    int64_t ta = rt_fx_now_ns();
    for (int g = 0; g < RT_MAX_DIST_GROUPS; ++g) {
        if (mask & (1u << g)) rt_os_raise_abort(&g_dist_groups[g]);
    }
    if (!measure) return -1.0; /* review D L-4: only the final barrier is one-shot; NCCL kernels never drain in 50 ms */
    while (g_nccl_p2p.cuStreamQuery(st->cu.stream) == RT_CUDA_ERROR_NOT_READY && rt_fx_now_ns() - ta < 50000000LL) {
        rt_dg_sleep_ns(20000L); /* review A LOW-5: no 50 ms busy spin */
    }
    double us = g_nccl_p2p.cuStreamQuery(st->cu.stream) == CUDA_SUCCESS ? (double)(rt_fx_now_ns() - ta) / 1e3 : -1.0;
    g_osg.n_errors++;
    g_osg.last_drain_us = us >= 0 ? (uint64_t)us : UINT64_MAX;
    return us;
}

/* Checks NCCL async error across err_mask; returns true if a group faulted (setting *cpg_io). */
static bool rt_dg_wait_poll_async(uint32_t err_mask, int64_t now, bool expired,
                                  int64_t err_since[RT_MAX_DIST_GROUPS], int *cpg_io) {
    int64_t g_err_mask = 0;
    for (int g = 0; g < RT_MAX_DIST_GROUPS; ++g) {
        if (!(err_mask & (1u << g))) continue;
        RtDistGroup *eg = &g_dist_groups[g];
        ncclResult_t ae = ncclSuccess;
        if (eg->nccl_comm && g_nccl_p2p.ncclCommGetAsyncError &&
            g_nccl_p2p.ncclCommGetAsyncError(eg->nccl_comm, &ae) == ncclSuccess && ae != ncclSuccess) {
            g_err_mask |= (INT64_C(1) << g);
        }
    }
    int64_t hit = w8c_dg_wait_async_step((uint8_t *)err_since, (int64_t)(RT_MAX_DIST_GROUPS * sizeof(int64_t)),
                                         (int64_t)err_mask | (g_err_mask << 16) | (expired ? (INT64_C(1) << 32) : 0),
                                         now);
    if (hit >= 0) {
        *cpg_io = (int)hit;
        return true;
    }
    return false;
}

/* Aborts and formats failure diagnostics when a replay wait expires or detects an error. */
static bool rt_dg_wait_report_fail(RtState *st, RtDistGraph *dg, int gid, int rep, uint32_t osm,
                                   uint32_t oe, int oe_pg, int os_exp, bool tail_live, bool pre_done,
                                   uint32_t span_start, uint32_t ci, int cpg, int64_t timeout,
                                   const int64_t tmo_of[RT_MAX_DIST_GROUPS], bool async_err,
                                   char *errcode, char *errbuf, size_t errsz) {
    const bool os = osm != 0;
    const uint32_t n = dg->n;
    RtDistGroup *pg = &g_dist_groups[cpg];
    double drain_us = rt_dg_os_abort(st, osm, g_os_gcolls[gid] > 0);
    if (os && oe == 0) oe = rt_dg_os_error(osm, &oe_pg);
    W8cDgDiagIn din = {
        (int64_t)oe, os_exp, tail_live ? 1 : 0, pre_done ? 1 : 0, (int64_t)span_start, (int64_t)ci,
        (int64_t)rt_dg_coll_pg(dg, ci), cpg, async_err ? 1 : 0, timeout, tmo_of[cpg],
        (int64_t)(rt_os_tmo_ns(pg) / 1000000ull)
    };
    W8cDgDiagOut dout;
    (void)w8c_dg_wait_diag_plan((const uint8_t *)&din, (int64_t)sizeof(din), (int64_t)rt_dg_abort_set(dg),
                                (uint8_t *)&dout, (int64_t)sizeof(dout));
    static const char *const ecodes[2] = { "ERR_DIST_TIMEOUT", "ERR_DIST_NCCL" };
    static const char *const whys[3] = {
        "hit the one-shot device deadline", "hit an NCCL async error", "timed out (peer never matched)"
    };
    const char *ecode = ecodes[dout.ecode_id & 1], *why = whys[dout.why_id % 3];
    char osb[128] = "", where[48];
    if (os) {
        char dr_s[24];
        if (drain_us >= 0) snprintf(dr_s, sizeof(dr_s), "%.0f us", drain_us > 1e9 ? 1e9 : drain_us);
        else snprintf(dr_s, sizeof(dr_s), "> 50 ms");
        snprintf(osb, sizeof(osb), " (one-shot channel: %s; one-shot drain %s)",
                 oe != 0 ? rt_os_errname(oe) : "host abort raised", dr_s);
    }
    if (dout.where_id == 0) snprintf(where, sizeof(where), "a one-shot collective or the final barrier");
    else if (dout.where_id == 1) snprintf(where, sizeof(where), "an unmarked tail collective (of %u)", n);
    else if (dout.where_id == 2) snprintf(where, sizeof(where), "an unmarked collective after %u/%u", span_start - 1u, n);
    else if (dout.where_id == 3) snprintf(where, sizeof(where), "an unmarked collective before %u/%u", ci, n);
    else snprintf(where, sizeof(where), "collective %u/%u", ci, n);
    const bool multi = dout.multi != 0;
    const char *ae_env = getenv("ALIEN_ML_DIST_GRAPH_DRAIN_ASYNC");
    const char *tail_msg = "";
    bool poisoned = st->poisoned;
    if (!(ae_env && strcmp(ae_env, "0") == 0) && rt_dg_abort_async(st, multi ? rt_dg_abort_set(dg) : (1u << cpg), gid)) {
        int dw = rt_dg_drain_wait(st, 0);
        poisoned = (dw < 0);
        tail_msg = (dw > 0) ? "" : "; draining in the background (later RPCs wait or get ERR_DIST_DRAINING)";
    } else {
        rt_dg_abort_replay(st, dg, pg);
        int64_t drain_dl = dist_now_ms() + 10000;
        CUresult dr = RT_CUDA_ERROR_NOT_READY;
        while (!st->poisoned && (dr = g_nccl_p2p.cuStreamQuery(st->cu.stream)) == RT_CUDA_ERROR_NOT_READY &&
               dist_now_ms() < drain_dl) {
            rt_dg_sleep_ns(100000L);
        }
        if (dr != CUDA_SUCCESS) st->poisoned = true;
        poisoned = st->poisoned;
        if (poisoned) tail_msg = " (stream did not drain: session poisoned)";
    }
    return rt_dist_errf(errcode, errbuf, errsz, poisoned ? "ERR_SESSION_POISONED" : ecode,
                        "CUDA Graph %d replay %d: %s on pg %d %s after %" PRId64 " ms%s; %s aborted%s",
                        gid, rep, where, cpg, why, dout.after_ms, osb,
                        multi ? "every captured group" : "communicator", tail_msg);
}

static inline bool rt_dg_mark_done(CUevent ev) {
    return ev == NULL || g_nccl_p2p.cuEventQuery(ev) == CUDA_SUCCESS;
}

/* Bounded wait for one launched replay (see the header comment). */
static bool rt_dist_graph_wait(RtState *st, int gid, int rep, char *errcode, char *errbuf, size_t errsz) {
    RtDistGraph *dg = &g_dgraph[gid];
    rt_nccl_p2p_resolve(st);
    const uint32_t osm = rt_dg_os_mask(dg, gid);
    if (!g_nccl_p2p.cuStreamQuery || !g_nccl_p2p.cuEventQuery) {
        if (rt_cuda_sync(st) != CUDA_SUCCESS) {
            rt_dg_abort_state(dg);
            RT_DG_FAIL("ERR_SESSION_POISONED", "cuStreamSynchronize failed after CUDA Graph %d replay", gid);
        }
        int eg = -1;
        uint32_t e0 = rt_dg_os_error(osm, &eg);
        if (e0 != 0 && eg >= 0) {
            rt_dg_abort_replay(st, dg, &g_dist_groups[eg]);
            RT_DG_FAIL("ERR_DIST_TIMEOUT", "CUDA Graph %d replay: one-shot channel of pg %d %s; communicator aborted",
                       gid, eg, rt_os_errname(e0));
        }
        return true;
    }
    const int64_t lw_env = rt_nccl_launch_wait_ms();
    const int64_t lw = (dg->sparse_any && lw_env <= 0) ? dg->sparse_lw : lw_env;
    const uint32_t n = dg->n;
    const bool os = osm != 0;
    const RtDistGroup *vpg = (dg->pg >= 0 && dg->pg < RT_MAX_DIST_GROUPS) ? &g_dist_groups[dg->pg] : NULL;
    const bool nowatch = os && vpg && rt_dist_fault_take(RT_DIST_FAULT_ONESHOT_NOWATCH, vpg->rank);
    if (os && vpg && rt_dist_fault_take(RT_DIST_FAULT_ONESHOT_DIE, vpg->rank)) {
        rt_dg_sleep_ns(30000000L);
        kill(getpid(), SIGKILL);
    }
    int64_t tmo_of[RT_MAX_DIST_GROUPS];
    uint64_t os_tmos[RT_MAX_DIST_GROUPS];
    for (int g = 0; g < RT_MAX_DIST_GROUPS; ++g) {
        tmo_of[g] = (dg->used & (1u << g)) ? rt_dg_timeout_ms(&g_dist_groups[g]) : 0;
        os_tmos[g] = (nowatch && (osm & (1u << g))) ? rt_os_tmo_ns(&g_dist_groups[g]) : 0ull;
    }
    uint32_t oe = 0, cur = 0, span_start = 0, span_mask = 0;
    int oe_pg = -1;
    bool pre_done = false;
    int64_t now = dist_now_ms(), clk = -1, phase0 = now;
    int64_t err_since[RT_MAX_DIST_GROUPS], os_prog[RT_MAX_DIST_GROUPS][3];
    int64_t nowatch_ms = w8c_dg_wait_init((uint8_t *)err_since, (int64_t)sizeof(err_since),
                                          (uint8_t *)os_prog, (int64_t)sizeof(os_prog),
                                          (int64_t)osm, (const uint8_t *)os_tmos, (int64_t)sizeof(os_tmos),
                                          nowatch ? 1 : 0);
    for (uint64_t it = 0;; ++it) {
        CUresult r = g_nccl_p2p.cuStreamQuery(st->cu.stream);
        if (r == CUDA_SUCCESS && os && (oe = rt_dg_os_error(osm, &oe_pg)) != 0) {
            r = (CUresult)RT_CUDA_ERROR_NOT_READY;
            it |= 31;
        }
        if (r == CUDA_SUCCESS) { st->cuda_syncs++; return true; }
        if (r != RT_CUDA_ERROR_NOT_READY) {
            st->poisoned = true;
            rt_dg_abort_state(dg);
            RT_DG_FAIL("ERR_SESSION_POISONED", "CUDA stream fault (%d) during CUDA Graph %d replay", (int)r, gid);
        }
        if ((it & 31) != 31) {
            if (it > 4096) rt_dg_sleep_ns(20000L);
            continue;
        }
        now = dist_now_ms();
        while (cur < n && rt_dg_mark_done(dg->marks[2u * cur + 1u])) {
            if (dg->marks[2u * cur + 1u] != NULL) { span_start = cur + 1u; span_mask = 0u; }
            else if (dg->coll_pg[cur] & 0x80u) span_mask |= (1u << (dg->coll_pg[cur] & 0x7fu));
            cur++;
            clk = -1; pre_done = false; phase0 = now;
        }
        int os_exp = -1;
        for (int g = 0; os && g < RT_MAX_DIST_GROUPS; ++g) {
            uint64_t en = 0, dn = 0;
            if (!(osm & (1u << g)) || !rt_os_progress(&g_dist_groups[g], &en, &dn)) continue;
            int64_t lim = tmo_of[g] > 0 ? (nowatch ? nowatch_ms : tmo_of[g]) : 0;
            int64_t tk = dg_as_os_chan_tick((uint8_t *)os_prog[g], 24, (int64_t)en, (int64_t)dn, now, lim);
            if (tk & 1) phase0 = now;
            if ((tk & 2) && os_exp < 0) os_exp = g;
        }
        if (os && oe == 0) oe = rt_dg_os_error(osm, &oe_pg);
        bool tail_live = false;
        if (cur >= n && oe == 0 && os_exp < 0) {
            if (!dg->sparse_tail || lw <= 0 || (dg->tail_mark && rt_dg_mark_done(dg->tail_mark))) continue;
            tail_live = true;
            if (clk < 0 && now - phase0 >= lw) clk = now;
        }
        const uint32_t ci = cur >= n ? n - 1u : cur;
        if (!tail_live && oe == 0 && os_exp < 0) {
            if (!pre_done && rt_dg_mark_done(dg->marks[2u * ci])) {
                pre_done = true;
                clk = now;
            } else if (clk < 0 && lw > 0 && now - phase0 >= lw) {
                clk = now;
            }
        }
        DgWaitState ws = { (int64_t)(n > 0 ? rt_dg_coll_pg(dg, ci) : 0), (int64_t)span_mask, (int64_t)span_start,
                           pre_done ? 1 : 0, dg->sparse_any ? 1 : 0, dg->sparse_tail ? 1 : 0,
                           (int64_t)dg->sparse_tail_pg, (int64_t)dg->sparse_tail_mask, tail_live ? 1 : 0,
                           (int64_t)oe, (int64_t)oe_pg, (int64_t)os_exp, now, clk, nowatch ? 1 : 0, nowatch_ms,
                           dg->marks[2u * ci] != NULL ? 1 : 0, 0, 0, 0, 0, 0, 0, 0 };
        (void)dg_as_wait_select_watch((uint8_t *)&ws, (int64_t)sizeof(ws), (const uint8_t *)tmo_of, (int64_t)sizeof(tmo_of));
        int cpg = (int)ws.out_cpg;
        bool expired = ws.out_expired != 0;
        bool async_err = rt_dg_wait_poll_async((uint32_t)ws.out_err_mask, now, expired, err_since, &cpg);
        if (!expired && !async_err && oe == 0) continue;
        return rt_dg_wait_report_fail(st, dg, gid, rep, osm, oe, oe_pg, os_exp, tail_live, pre_done,
                                      span_start, ci, cpg, ws.out_timeout, tmo_of, async_err, errcode, errbuf, errsz);
    }
}

/* Bounded chunk depth for pipelined pure one-shot / multimem replays: 32 replays amortize host
 * stream-wait latency to ~0.3 us/iter on microsecond AllReduce graphs while capping queued work
 * well inside the 10 s drain timeout even on heavy multi-millisecond TP4 decode graphs. */
#define RT_DG_OS_BATCH_CHUNK 32

/* Pure one-shot / multimem single-group graphs carry zero CUevent replay marks and clock every
 * collective (plus the final barrier) from the channel's monotonic host progress words and error
 * word. Pipelining up to RT_DG_OS_BATCH_CHUNK launches per bounded rt_dist_graph_wait keeps full
 * per-collective hang detection, bounded abort drain, and microsecond kernel abort while removing
 * per-replay host synchronization bubbles. ALIEN_ML_DIST_ONESHOT_BATCH_WAIT=0 restores per-iteration waits. */
static bool rt_dg_can_batch_os(const RtDistGraph *dg, int gid, int repeat) {
    if (!dg || gid <= 0 || gid >= RT_MAX_CGRAPHS) return false;
    const char *env = getenv("ALIEN_ML_DIST_ONESHOT_BATCH_WAIT");
    int64_t flags = (repeat > 1 ? 1 : 0) | 2 |
                    ((dg->sparse_any || dg->sparse_tail || dg->fin_commit || rt_dg_needs_commit(dg)) ? 4 : 0) |
                    (rt_os_marks_env() ? 8 : 0) |
                    ((env && strcmp(env, "0") == 0) ? 16 : 0) |
                    (rt_dg_os_mask(dg, gid) != 0u ? 32 : 0) |
                    (dg->has_replay_marks ? 64 : 128);
    return dg_as_can_batch_os((int64_t)dg->n, (int64_t)g_os_gcolls[gid], flags, NULL, 0) != 0;
}

static bool rt_optim_cgraph_check_and_note(RtState *st, const RtCudaGraph *cg, int repeat, bool commit, char *ec, char *eb, size_t esz);
/* CGRAPH_RUN hook for graphs with collectives: one verified exchange on the verification group, then launch(es) +
 * bounded waits. `local_code` non-empty = this rank already failed a local pre-check: it joins poisoned. */
static bool rt_dist_graph_run(RtState *st, int gid, int repeat, bool profile, const char *local_code,
                              const char *local_msg, char *errcode, char *errbuf, size_t errsz) {
    RtDistGraph *dg = &g_dgraph[gid];
    RtDistGroup *pg = rt_dg_group(gid, errcode, errbuf, errsz);
    if (!pg) return false;
    char lc[64] = {0}, lb[256] = {0};
    if (local_code && local_code[0]) {
        rt_op_errf(lc, lb, sizeof(lb), local_code, "%s", local_msg ? local_msg : "");
    } else if (repeat > RT_DGRAPH_MAX_REPEAT) {
        rt_op_errf(lc, lb, sizeof(lb), "ERR_INVALID_ARG", "CUDA Graph %d has collectives: repeat %d > %d",
                   gid, repeat, RT_DGRAPH_MAX_REPEAT);
    } else if (!rt_dg_used_live(gid, lc, lb, sizeof(lb))) {
        /* C4: a captured group other than the verification group is gone: reject together on V. */
    } else if ((dg->used & (dg->used - 1u)) != 0 && (rt_dg_streams_ensure(st), st->streams_state == NULL)) {
        /* C4 (review MEDIUM-1): without the streams state a multi-group abort would be inline and sequential. */
        rt_op_errf(lc, lb, sizeof(lb), "ERR_UNSUPPORTED",
                   "CUDA Graph %d captured several groups but no streams state could be created for bounded concurrent aborts", gid);
    } else if (rt_dist_fault_take(RT_DIST_FAULT_GRAPH_REJECT, pg->rank)) {
        rt_op_errf(lc, lb, sizeof(lb), "ERR_DIST_FAULT_INJECTED",
                   "injected local rejection of CUDA Graph %d replay (DIST_FAULT graph_reject)", gid);
    } else if (!rt_optim_cgraph_check_and_note(st, &st->cgraphs[gid], repeat, false, lc, lb, sizeof(lb))) {
        /* optimizer step ceiling check failed locally: join collective preflight poisoned */
    }
    if (repeat < 1) repeat = 1;
    bool local_ok = lc[0] == '\0';
    int64_t t0 = rt_fx_now_ns();
    char ec[64] = {0}, eb[256] = {0};
    bool ok = rt_dg_preflight_exchange(st, pg, RT_DIST_OP_GRAPH_RUN, dg->hash, repeat, dg->n, local_ok, ec, eb, sizeof(eb));
    if (!local_ok) return rt_dist_errf(errcode, errbuf, errsz, lc, "%s", lb);
    if (!ok) {
        return rt_dist_errf(errcode, errbuf, errsz, ec[0] ? ec : "ERR_INTERNAL",
                            "CUDA Graph %d replay header (%u collectives, verified on pg %d): %s", gid, dg->n, dg->pg, eb);
    }
    pg->graph_seq++;
    rt_dg_streams_ensure(st); /* any abort below must be the bounded helper-thread one (review H1) */
    RtDistGroup *first = &g_dist_groups[rt_dg_coll_pg(dg, 0)];
    if (rt_dist_fault_take(RT_DIST_FAULT_GRAPH_SKIP, pg->rank)) {
        /* Test only: models a rank that dies right after the verified header (its peers launch): its own
         * communicators go away too (the stream is idle, so this abort is quick). */
        rt_dg_abort_replay(st, dg, first);
        RT_DG_FAIL("ERR_DIST_FAULT_INJECTED", "injected: CUDA Graph %d launch skipped after the verified replay header "
                   "(DIST_FAULT graph_skip)", gid);
    }
    bool use_ev = profile && st->cu.has_batch_events && st->cu.cuEventRecord && st->cu.cuEventElapsedTime &&
                  st->cu.cuEventRecord(st->cu.ev_start, st->cu.stream) == CUDA_SUCCESS;
    CUresult er = (CUresult)RT_CUDA_ERROR_NOT_READY;
    const bool batch_os = rt_dg_can_batch_os(dg, gid, repeat);
    const int os_chunk = batch_os ? RT_DG_OS_BATCH_CHUNK : 1;
    for (int it = 0; it < repeat; ) {
        int chunk_end = it + os_chunk;
        if (chunk_end > repeat) chunk_end = repeat;
        for (int j = it; j < chunk_end; ++j) {
            CUresult r = st->cu.cuGraphLaunch(st->cgraphs[gid].exec, st->cu.stream);
            if (r != CUDA_SUCCESS) {
                /* The peers launched after the verified header and will wait for this rank: abort. */
                if (batch_os && j > it) (void)rt_dg_os_abort(st, rt_dg_os_mask(dg, gid), true);
                rt_dg_abort_replay(st, dg, first);
                if (!st->poisoned && rt_cuda_sync(st) != CUDA_SUCCESS) st->poisoned = true;
                RT_DG_FAIL(st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA",
                           "cuGraphLaunch failed (%d) after the verified replay header; communicator aborted", r);
            }
            st->cuda_launches++;
            (void)rt_optim_cgraph_check_and_note(st, &st->cgraphs[gid], 1, true, NULL, NULL, 0);
            if (use_ev && j == repeat - 1) er = st->cu.cuEventRecord(st->cu.ev_stop, st->cu.stream);
        }
        if (!rt_dist_graph_wait(st, gid, it, errcode, errbuf, errsz)) return false;
        it = chunk_end;
    }
    if (rt_dg_needs_commit(dg) || dg->fin_commit) {
        /* C4: multi-group commit (see rt_dg_needs_commit), or final commit of a single-group graph without a one-shot
         * barrier (rt_dist_graph_pre_end). A peer whose replay failed aborted V, so this fails within V's timeout. */
        char cc[64] = {0}, cb[256] = {0};
        if (!rt_dg_preflight_exchange(st, pg, RT_DIST_OP_GRAPH_COMMIT, dg->hash, repeat, dg->n, true, cc, cb, sizeof(cb))) {
            rt_dg_abort_mask(st, rt_dg_abort_set(dg));
            const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (cc[0] ? cc : "ERR_INTERNAL");
            return rt_dist_errf(errcode, errbuf, errsz, code,
                                "CUDA Graph %d replay commit on pg %d failed (peer replay failed; %s aborted): %s",
                                gid, dg->pg, rt_dg_needs_commit(dg) ? "every captured group and pg" : "pg", cb);
        }
        pg->graph_seq++;
    }
    if (use_ev && er == CUDA_SUCCESS) {
        float ms = 0.0f;
        if (st->cu.cuEventElapsedTime(&ms, st->cu.ev_start, st->cu.ev_stop) == CUDA_SUCCESS) {
            st->last_batch_ms = (double)ms / (double)repeat;
        }
    }
    g_dg.n_replays += (uint64_t)repeat;
    g_dg.n_replay_colls += (uint64_t)repeat * dg->n;
    g_osg.n_replay_colls += (uint64_t)repeat * g_os_gcolls[gid];
    g_dg.replay_ns += (uint64_t)(rt_fx_now_ns() - t0);
    return true;
}

/* DIST_GRAPH_ENABLE <pg> <0|1>: this rank's opt-in for graph-captured collectives on pg (negotiated at
 * the next verified exchange; overrides ALIEN_ML_DIST_GRAPH for this group). Payload:
 * "graph_req=<advertised 0|1> graph_ok=<agreed value now>". */
static int rt_dist_graph_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                      char *payload, size_t payload_sz,
                                      char *errcode, char *errbuf, size_t errsz) {
    if (strncmp(verb, "DIST_GRAPH_", 11) != 0) return 0;
    char tbuf[512];
    char *pbuf = tbuf;
    size_t tlen = 0;
    uint32_t spans[8] = {0};
    bool packed = rt_w8c_pack_toks(toks, ntoks, tbuf, sizeof(tbuf), &pbuf, &tlen, spans, 4);
    W8cVerbCmd cmd;
    int64_t vid = w8c_dg_parse_verb((const uint8_t *)verb, (int64_t)strlen(verb),
                                    (const uint8_t *)pbuf, (int64_t)tlen,
                                    (const uint8_t *)spans, (int64_t)sizeof(spans),
                                    packed ? ntoks : -1,
                                    (uint8_t *)&cmd, (int64_t)sizeof(cmd));
    if (pbuf != tbuf) free(pbuf);
    if (vid == 0) return 0;
    if (vid < 0) {
        static const char *const errs[3] = {
            "DIST_GRAPH_DRAIN expects [wait_ms]",
            "DIST_GRAPH_MARKS expects pg stride (1..65536)",
            "DIST_GRAPH_ENABLE expects pg 0|1"
        };
        rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "%s", errs[-vid - 1]);
        return -1;
    }
    if (vid == 1) {
        /* DIST_GRAPH_DRAIN [wait_ms] (C4 B3): waits up to wait_ms (default 0, max 25000) for an aborted replay's
         * background drain. Payload "draining=<0|1>". Host-only, so it is never gated. */
        int dw = rt_dg_drain_wait(st, (int)cmd.a0);
        if (dw < 0 || st->poisoned) {
            rt_op_errf(errcode, errbuf, errsz, "ERR_SESSION_POISONED",
                       "an aborted CUDA Graph replay did not drain within its bound: session poisoned");
            return -1;
        }
        snprintf(payload, payload_sz, "draining=%d", dw > 0 ? 0 : 1);
        return 1;
    }
    int pg_id = (int)cmd.pg_id;
    if (!rt_dist_group_live(pg_id)) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid or inactive pg_id %d", pg_id);
        return -1;
    }
    if (vid == 2) {
        g_dg_mark_stride[pg_id] = (uint32_t)cmd.a0;
        g_dg_mark_gen[pg_id] = g_dist_close_gen[pg_id];
        snprintf(payload, payload_sz, "mark_stride=%u", rt_dg_mark_stride(pg_id));
        return 1;
    }
    RtDistGroup *pg = &g_dist_groups[pg_id];
    pg->graph_req = cmd.a0 ? (int8_t)1 : (int8_t)-1; /* explicit: overrides ALIEN_ML_DIST_GRAPH either way */
    uint32_t req = rt_dist_graph_req(st, pg);
    snprintf(payload, payload_sz, "graph_req=%u graph_ok=%u", req, pg->world_size <= 1 ? req : pg->fx_graph_ok);
    return 1;
}

#undef RT_DG_FAIL

/* Branch anchoring at the capture point saved after the last collective (rt_dg_save_tail): rt_dg_anchor_begin saves
 * the current capture tip into tip[0..tip_cap-1] (leaving 1 slot for the anchored node) and moves the capture onto
 * the saved dependencies (false: not anchored, the next node simply goes at the end); rt_dg_anchor_end re-joins the
 * tip with the single node captured since. */
static bool rt_dg_anchor_begin(RtDistGraph *dg, CUstream s, void **tip, size_t tip_cap, size_t *ntip, bool *ok) {
    *ntip = 0;
    *ok = true;
    if (!(dg->tail_ok && dg->tail_n > 0 && tip_cap >= 2 && g_dg.cuStreamUpdateCaptureDependencies)) return false;
    void *const *deps = rt_dg_get_cap_deps(s, ntip);
    if (!deps || *ntip == 0 || *ntip >= tip_cap) {
        *ntip = 0;
        return false;
    }
    memcpy(tip, deps, *ntip * sizeof(void *));
    *ok = g_dg.cuStreamUpdateCaptureDependencies(s, dg->tail, dg->tail_n, 1u /* SET */) == CUDA_SUCCESS;
    return true;
}

static bool rt_dg_anchor_end(CUstream s, void **tip, size_t ntip) {
    size_t nb = 0;
    void *const *deps = rt_dg_get_cap_deps(s, &nb);
    if (!deps || nb != 1) return false;
    tip[ntip++] = deps[0];
    return g_dg.cuStreamUpdateCaptureDependencies(s, tip, ntip, 1u /* SET: tip + the anchored node */) == CUDA_SUCCESS;
}

/* Executes an anchored capture op (mark ev when ev!=NULL, else one-shot barrier on c) right after the last collective. */
static bool rt_dg_capture_anchored(RtState *st, RtDistGraph *dg, const RtDistGroup *pg, RtOsChan *c, CUevent ev) {
    CUstream s = st->cu.stream;
    void *tip[66];
    size_t ntip = 0;
    bool ok = true;
    const bool anchored = rt_dg_anchor_begin(dg, s, tip, 66, &ntip, &ok);
    ok = ok && (ev ? rt_dg_mark(ev, s) : rt_os_launch(st, pg, c, 0, 0, 0, (int)DT_F32, 0, s));
    if (ok && anchored) ok = rt_dg_anchor_end(s, tip, ntip);
    return ok;
}

/* Sparse marks: closes an unmarked NCCL tail with ONE event recorded right after the last captured collective (a branch
 * off the capture dependencies saved there, re-joined with the current tip), so the replay wait stops clocking the
 * tail the moment the last collective completes and never times trailing compute (the C4 trailing-compute rule).
 * Without the driver entry points (or saved dependencies) the event goes at the end of the capture: still bounded,
 * trailing compute then counts against the launch-wait bound. No event when the last collective was marked. */
static bool rt_dg_close_sparse_tail(RtState *st, RtDistGraph *dg) {
    if (!dg->sparse_tail || dg->tail_mark) return true;
    CUevent ev = NULL;
    if (!rt_dg_create_events_relaxed(st, &ev, 1)) return false;
    dg->tail_mark = ev; /* owned by the graph from here on (rt_dist_graph_release) */
    return rt_dg_capture_anchored(st, dg, NULL, NULL, ev);
}

/* CGRAPH_END hook BEFORE the capture ends (review A CRITICAL-1). One-shot collectives are publish-then-leave: a rank posts
 * its payload and flags before it waits, so a peer more than the group timeout late still completes a collective the
 * failed rank gave up on, and the failed rank's stream goes on to later kernels (an NCCL broadcast it roots, a W = 2
 * all-gather) that hand the late peer stale data, which then reported OK. A single-group graph with one-shot collectives
 * therefore ends with a one-shot barrier (a launch with n = 0: flags only): a rank whose replay failed has a poisoned
 * channel or a raised abort word, so its barrier never publishes and every peer fails that barrier within the group
 * timeout. Multi-group graphs end with the commit exchange instead (rt_dg_needs_commit). The barrier is part of the
 * capture hash. Returns false (error set) if it cannot be enqueued: the caller joins CGRAPH_END's verification poisoned. */
static bool rt_dist_graph_pre_end(RtState *st, int gid, char *errcode, char *errbuf, size_t errsz) {
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS || !rt_dist_graph_has(gid)) return true;
    RtDistGraph *dg = &g_dgraph[gid];
    if (!rt_dg_close_sparse_tail(st, dg)) return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL", "CUDA Graph %d: recording the sparse-marks tail event into the capture failed", gid);
    /* Re-review C CRITICAL-1 / review D H-1: every captured collective kind can complete on a late peer from data a failed
     * rank already posted: one-shot (publish-then-leave), NCCL all-gather / broadcast / reduce-scatter (a W = 2 broadcast
     * root's stale push), and NCCL all-reduces too under the Tree algorithm (a W = 2 chain: the leaf sends up before it
     * waits, so a late root completes). So every graph with collectives ends with a final step a failed rank never joins. */
    if (rt_dg_needs_commit(dg)) return true; /* multi-group: the commit exchange on V */
    RtDistGroup *pg = &g_dist_groups[dg->pg];
    RtOsChan *c = rt_os_chan(pg);
    dg->hash = (uint64_t)dg_as_fold_final((int64_t)dg->hash, c ? 1 : 0);
    if (!c) {
        /* No ready channel (one-shot off or unavailable; a destroyed group fails verification right after): the graph
         * ends with the commit exchange on V after each replay instead. */
        dg->fin_commit = true;
        return true;
    }
    /* Re-review C MEDIUM-1: anchor the barrier right after the last captured collective (a branch off the capture
     * dependencies saved there, re-joined with the current tip), so compute after the last collective never sits in
     * front of it and is never blamed on a peer. Without the driver entry points it goes at the end. */
    if (!rt_dg_capture_anchored(st, dg, pg, c, NULL)) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL",
                            "CUDA Graph %d: enqueueing the final one-shot barrier into the capture failed", gid);
    }
    dg->fin_barrier = true;
    return true;
}

/* CGRAPH_RUN / CGRAPH_RUN_MANY (text and fast-IPC) of a graph with collectives while this rank's aborted capture is still
 * pending (review B LOW-3): its replay header would be matched against the peers' CGRAPH_END verification. */
static bool rt_dist_graph_run_refused(int gid, char *errcode, char *errbuf, size_t errsz) {
    if (!g_dg_pending.on || !rt_dist_graph_has(gid)) return false;
    rt_op_errf(errcode, errbuf, errsz, "ERR_CAPTURE_ABORTED",
               "this rank's CUDA Graph capture was aborted while peers are still capturing: call CGRAPH_END before replaying graph %d",
               gid);
    return true;
}

/* CGRAPH_BEGIN <pg> whose validation failed locally (review B LOW-4): no capture opened on this rank while its peers
 * capture, so refuse its collectives like an aborted capture (no group to join: the peers time out at CGRAPH_END). */
static void rt_dist_graph_note_decl_fail(void) {
    g_dg_pending.on = true;
    g_dg_pending.pg = -1;
    g_dg_pending.gen = 0;
}
#undef RT_DG_FAILN

#endif /* ALIEN_ML_RT_DIST_GRAPH_H */
