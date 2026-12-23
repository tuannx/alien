#ifndef ALIEN_ML_RT_DIST_H
#define ALIEN_ML_RT_DIST_H

#include "rt_common.h"
#include <arpa/inet.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>

#if defined(__AVX512F__)
#include <immintrin.h>
#endif

/* Alias onto shared -Wformat-checked rt_op_errf in rt_common.h. */
#define rt_dist_errf rt_op_errf

#define RT_MAX_DIST_GROUPS 16
#define RT_DIST_MAGIC "AMLDIST1"
#define RT_DIST_NCCL_MAGIC "AMLDIST2"
#ifndef RT_DIST_MAX_WORLD
#define RT_DIST_MAX_WORLD 256
#endif
#define RT_DIST_CAP_BF16_CAST  (1u << 0)
#define RT_DIST_CAP_FB_RMSNORM (1u << 1)
#define RT_DIST_CAP_VALID      (1u << 7)

/* -------------------------------------------------------------------------
 * Minimal Dynamic NCCL ABI (zero NCCL SDK header dependency)
 * ------------------------------------------------------------------------- */

typedef struct {
    void *dl_handle;
    bool loaded;
    ncclResult_t (*ncclGetUniqueId)(ncclUniqueId *uniqueId);
    ncclResult_t (*ncclCommInitRank)(ncclComm_t *comm, int nranks, ncclUniqueId commId, int rank);
    ncclResult_t (*ncclAllReduce)(const void *sendbuff, void *recvbuff, size_t count,
                                  ncclDataType_t datatype, ncclRedOp_t op, ncclComm_t comm, CUstream stream);
    ncclResult_t (*ncclAllGather)(const void *sendbuff, void *recvbuff, size_t sendcount,
                                  ncclDataType_t datatype, ncclComm_t comm, CUstream stream);
    ncclResult_t (*ncclReduceScatter)(const void *sendbuff, void *recvbuff, size_t recvcount,
                                      ncclDataType_t datatype, ncclRedOp_t op, ncclComm_t comm, CUstream stream);
    ncclResult_t (*ncclBroadcast)(const void *sendbuff, void *recvbuff, size_t count,
                                  ncclDataType_t datatype, int root, ncclComm_t comm, CUstream stream);
    ncclResult_t (*ncclCommDestroy)(ncclComm_t comm);
    ncclResult_t (*ncclCommAbort)(ncclComm_t comm);
    ncclResult_t (*ncclCommGetAsyncError)(ncclComm_t comm, ncclResult_t *asyncError);
    /* Optional NCCL 2.7+ P2P symbols for AllToAll / AllToAllv */
    ncclResult_t (*ncclGroupStart)(void);
    ncclResult_t (*ncclGroupEnd)(void);
    ncclResult_t (*ncclSend)(const void *sendbuff, size_t count, ncclDataType_t datatype,
                             int peer, ncclComm_t comm, CUstream stream);
    ncclResult_t (*ncclRecv)(void *recvbuff, size_t count, ncclDataType_t datatype,
                             int peer, ncclComm_t comm, CUstream stream);
} RtNcclApi;

static RtNcclApi g_nccl;

typedef struct { void *dst; const char *name; const char *alt; } RtDistDlSym;

static uint64_t rt_dist_dl_load(void *h, const RtDistDlSym *syms, size_t n) {
    uint64_t mask = 0;
    for (size_t i = 0; i < n; ++i) {
        void *s = dlsym(h, syms[i].name);
        if (!s && syms[i].alt) s = dlsym(h, syms[i].alt);
        if (s) {
            memcpy(syms[i].dst, &s, sizeof(s));
            mask |= (1ull << i);
        }
    }
    return mask;
}

static bool rt_nccl_load_sym(void *h, const char *name, void *dst) {
    RtDistDlSym s = { dst, name, NULL };
    return rt_dist_dl_load(h, &s, 1) != 0;
}

static bool rt_nccl_load(char *errbuf, size_t errsz) {
    if (g_nccl.loaded) return true;
    const char *lib_path = "libnccl.so.2";
    const char *allow_mock = getenv("ALIEN_ML_ALLOW_MOCK");
    const char *mock_lib = getenv("ALIEN_ML_NCCL_LIB");
    if (allow_mock && strcmp(allow_mock, "1") == 0 && mock_lib && mock_lib[0] != '\0') {
        lib_path = mock_lib;
        fprintf(stderr, "[alien-ml-rt] WARNING: loading mock/override NCCL library: %s\n", lib_path);
    }
    void *h = dlopen(lib_path, RTLD_NOW | RTLD_LOCAL);
    if (!h) {
        snprintf(errbuf, errsz, "dlopen(%s) failed: %s", lib_path, dlerror());
        return false;
    }
    g_nccl.dl_handle = h;
    /* Bits 0..6 required; 7..10 optional P2P symbols (non-fatal if absent in minimal mock NCCL);
     * 11..12 optional (present since NCCL 2.4): needed to bound collectives by timeout_ms. */
    const RtDistDlSym syms[13] = {
        { &g_nccl.ncclGetUniqueId, "ncclGetUniqueId", NULL },
        { &g_nccl.ncclCommInitRank, "ncclCommInitRank", NULL },
        { &g_nccl.ncclAllReduce, "ncclAllReduce", NULL },
        { &g_nccl.ncclAllGather, "ncclAllGather", NULL },
        { &g_nccl.ncclReduceScatter, "ncclReduceScatter", NULL },
        { &g_nccl.ncclBroadcast, "ncclBroadcast", NULL },
        { &g_nccl.ncclCommDestroy, "ncclCommDestroy", NULL },
        { &g_nccl.ncclGroupStart, "ncclGroupStart", NULL },
        { &g_nccl.ncclGroupEnd, "ncclGroupEnd", NULL },
        { &g_nccl.ncclSend, "ncclSend", NULL },
        { &g_nccl.ncclRecv, "ncclRecv", NULL },
        { &g_nccl.ncclCommAbort, "ncclCommAbort", NULL },
        { &g_nccl.ncclCommGetAsyncError, "ncclCommGetAsyncError", NULL }
    };
    if ((rt_dist_dl_load(h, syms, 13) & 0x7full) != 0x7full) {
        dlclose(h);
        memset(&g_nccl, 0, sizeof(g_nccl));
        snprintf(errbuf, errsz, "missing required NCCL symbols in %s", lib_path);
        return false;
    }
    g_nccl.loaded = true;
    return true;
}

/* Pinned flat layout matching DistA2avCtx in ext/ml/kernels/rt_dist_leaves.aln. */
typedef struct {
    int64_t w, r, es, in_numel, qmode, row_dim, out_recv_tot, out_wire_bytes;
} DistA2avCtx;
_Static_assert(sizeof(DistA2avCtx) == 64 && offsetof(DistA2avCtx, qmode) == 32 &&
               offsetof(DistA2avCtx, out_wire_bytes) == 56, "DistA2avCtx layout must match .aln");

#ifndef ALIEN_ML_HAVE_W2H_LEAVES
#error "rt_dist.h requires -DALIEN_ML_HAVE_W2H_LEAVES and rt_dist_leaves.o"
#endif
extern int64_t dist_as_dtype_to_nccl(int64_t dt);
extern int64_t dist_as_parse_redop(const uint8_t *s, int64_t n, int64_t allow_max);
extern int64_t dist_as_parse_qmode(const uint8_t *s, int64_t n);
extern int64_t dist_as_group_within(int64_t g, int64_t v);
extern int64_t dist_as_init_validate(int64_t pg_id, int64_t rank, int64_t w, int64_t port, int64_t auth_len, int64_t active);
extern int64_t dist_as_ct_eq(const uint8_t *a, int64_t an, const uint8_t *b, int64_t bn);
extern int64_t dist_as_normalize_host(const uint8_t *host, int64_t hn, uint8_t *out, int64_t out_n);
extern int64_t dist_as_chunk_start(int64_t n, int64_t r, int64_t w);
extern int64_t dist_as_chunk_end(int64_t n, int64_t r, int64_t w);
extern int64_t dist_as_ring_step(int64_t n, int64_t r_s_ph, int64_t w, uint8_t *out, int64_t on);
extern int64_t dist_as_ring_buf_sizes(int64_t numel, int64_t w, int64_t es, int64_t is_lowp, uint8_t *out, int64_t on);
extern int64_t dist_as_fault_parse(const uint8_t *spec, int64_t n, uint8_t *out, int64_t out_n);
extern int64_t dist_as_fault_take(uint8_t *st, int64_t st_n, int64_t kind, int64_t rank);
extern int64_t dist_as_hello_build(uint8_t *dst, int64_t dn, const uint8_t *auth, int64_t an, int64_t prp, int64_t is_nccl);
extern int64_t dist_as_hello_verify(const uint8_t *h, int64_t hn, const uint8_t *auth, int64_t an, int64_t meta);
extern int64_t dist_as_preflight_match(const uint8_t *l, int64_t ln, const uint8_t *r, int64_t rn, int64_t chk1);
extern int64_t dist_as_preflight_check_all(const uint8_t *l, int64_t ln, const uint8_t *all, int64_t an, int64_t w_flags);
extern int64_t dist_as_preflight_match_qcomms(const uint8_t *l, int64_t ln, const uint8_t *r, int64_t rn, int64_t exp_rd);
extern int64_t dist_as_quant_split_bytes(int64_t nelem, int64_t qmode, int64_t row_dim);
extern int64_t dist_as_allgather_plan(const uint8_t *numels, int64_t nn, uint8_t *ol, int64_t oln, int64_t w, int64_t es);
extern int64_t dist_as_a2av_plan(uint8_t *ctx, int64_t cn, const uint8_t *sp, int64_t spn, uint8_t *offs, int64_t on);
extern int64_t dist_as_a2av_peer_verify(const uint8_t *ctx, int64_t cn, const uint8_t *ps, int64_t psn, int64_t exp_r, int64_t pay);
extern int64_t dist_as_reduce_int(uint8_t *dst, int64_t dn, const uint8_t *src, int64_t sn, int64_t is_i64, int64_t rop);
extern int64_t dist_as_a2a_equal_splits(int64_t numel, int64_t w, uint8_t *splits, int64_t sn);
extern int64_t dist_as_peer_wire_bytes(const uint8_t *splits, int64_t sn, int64_t w, int64_t r, int64_t es);
extern int64_t dist_as_ag_check_even(const uint8_t *numels, int64_t nn, int64_t w, int64_t expect);
extern int64_t dist_as_scale_mean_int(uint8_t *dst, int64_t dn, int64_t is_i64, int64_t w);

#ifndef ALIEN_ML_HAVE_W8C_DIST_LEAVES
#error "ext/ml/rt_dist.h requires -DALIEN_ML_HAVE_W8C_DIST_LEAVES and rt_w8c_dist_leaves_{a,b,c}.o"
#endif

typedef struct { int64_t pg_id, rank, w, timeout_ms, is_cuda, allow_mock, pad0, pad1; } W8cDistInitIn;
typedef struct {
    int64_t op_code, pg_id, seq_num, w, rank, is_nccl, in_dt, in_numel, in_cuda, red_op_or_src;
    int64_t has_into, out_dt, out_numel, out_flags;
} W8cDistCollReq;
typedef struct {
    int64_t nop, es, out_numel, need_uneven_rs, ndt_ok, pad0;
    int32_t pf_pg, pf_op;
    int64_t pf_seq, pf_meta1;
    int32_t pf_meta2, pf_meta3;
} W8cDistCollPlan;
typedef struct { int64_t w, rank, n_splits, in_dt, in_numel, is_nccl, has_p2p_syms, qmode, row_dim; } W8cDistA2avReq;
typedef struct { int64_t is_recv, peer, byte_off, count; } W8cDistNcclOp;

_Static_assert(sizeof(W8cDistInitIn) == 64 && offsetof(W8cDistInitIn, pg_id) == 0 && offsetof(W8cDistInitIn, rank) == 8 &&
               offsetof(W8cDistInitIn, w) == 16 && offsetof(W8cDistInitIn, timeout_ms) == 24 &&
               offsetof(W8cDistInitIn, is_cuda) == 32 && offsetof(W8cDistInitIn, allow_mock) == 40 &&
               sizeof(W8cDistCollReq) == 112 && offsetof(W8cDistCollReq, op_code) == 0 &&
               offsetof(W8cDistCollReq, pg_id) == 8 && offsetof(W8cDistCollReq, seq_num) == 16 &&
               offsetof(W8cDistCollReq, w) == 24 && offsetof(W8cDistCollReq, rank) == 32 &&
               offsetof(W8cDistCollReq, is_nccl) == 40 && offsetof(W8cDistCollReq, in_dt) == 48 &&
               offsetof(W8cDistCollReq, in_numel) == 56 && offsetof(W8cDistCollReq, in_cuda) == 64 &&
               offsetof(W8cDistCollReq, red_op_or_src) == 72 && offsetof(W8cDistCollReq, has_into) == 80 &&
               offsetof(W8cDistCollReq, out_dt) == 88 && offsetof(W8cDistCollReq, out_numel) == 96 &&
               offsetof(W8cDistCollReq, out_flags) == 104 &&
               sizeof(W8cDistCollPlan) == 80 && offsetof(W8cDistCollPlan, nop) == 0 && offsetof(W8cDistCollPlan, es) == 8 &&
               offsetof(W8cDistCollPlan, out_numel) == 16 && offsetof(W8cDistCollPlan, need_uneven_rs) == 24 &&
               offsetof(W8cDistCollPlan, pf_pg) == 48 && offsetof(W8cDistCollPlan, pf_op) == 52 &&
               offsetof(W8cDistCollPlan, pf_seq) == 56 && offsetof(W8cDistCollPlan, pf_meta1) == 64 &&
               offsetof(W8cDistCollPlan, pf_meta2) == 72 && offsetof(W8cDistCollPlan, pf_meta3) == 76 &&
               sizeof(W8cDistA2avReq) == 72 && offsetof(W8cDistA2avReq, w) == 0 && offsetof(W8cDistA2avReq, rank) == 8 &&
               offsetof(W8cDistA2avReq, n_splits) == 16 && offsetof(W8cDistA2avReq, in_dt) == 24 &&
               offsetof(W8cDistA2avReq, in_numel) == 32 && offsetof(W8cDistA2avReq, is_nccl) == 40 &&
               offsetof(W8cDistA2avReq, has_p2p_syms) == 48 && offsetof(W8cDistA2avReq, qmode) == 56 &&
               offsetof(W8cDistA2avReq, row_dim) == 64 &&
               sizeof(W8cDistNcclOp) == 32 && offsetof(W8cDistNcclOp, is_recv) == 0 && offsetof(W8cDistNcclOp, peer) == 8 &&
               offsetof(W8cDistNcclOp, byte_off) == 16 && offsetof(W8cDistNcclOp, count) == 24 &&
               RT_MAX_DIST_GROUPS == 16 && RT_DIST_MAX_WORLD == 256 && RT_DIST_CAP_VALID == 128 &&
               ncclSum == 0 && ncclMax == 2 && ncclAvg == 4 &&
               DT_F32 == 0 && DT_F64 == 1 && DT_I32 == 2 && DT_I64 == 4 && DT_F16 == 7 && DT_BF16 == 8,
               "W8C dist ABI layouts and constants must match rt_w8c_dist_leaves_b.aln");

extern int64_t w8c_dist_fmt_shm_name(uint8_t *out, int64_t on, const uint8_t *pfx, int64_t pn, int64_t pid_pg, int64_t gen, int64_t ctr);
extern int64_t w8c_dist_init_group(const uint8_t *in, int64_t inn, const uint8_t *bk, int64_t bn, const uint8_t *au, int64_t an, uint8_t *pg, int64_t pgn);
extern int64_t w8c_dist_boot_seen_mark(int64_t hv, int64_t w, uint8_t *seen, int64_t sn, uint8_t *out, int64_t on);
extern int64_t w8c_dist_boot_cap_codec(int64_t mode, int64_t val);
extern int64_t w8c_dist_ring_wire_plan(int64_t rk_w_pg, const uint8_t *rp, int64_t rpn, uint8_t *out, int64_t on);
extern int64_t w8c_dist_addr_is_unspec(int64_t is_v6, const uint8_t *addr, int64_t an);
extern int64_t w8c_dist_listen_plan(const uint8_t *hbuf, int64_t hn, int64_t flags);
extern int64_t w8c_dist_connect_plan(const uint8_t *hbuf, int64_t hn, int64_t ufl, int64_t rem_ms, int64_t has_next, uint8_t *out, int64_t on);
extern int64_t w8c_dist_coll_plan(const uint8_t *req, int64_t rn, int64_t my_numel, uint8_t *out, int64_t on);
extern int64_t w8c_dist_ag_ring_step(int64_t r_s_w, const uint8_t *bo, int64_t bon, const uint8_t *bl, int64_t bln, uint8_t *out, int64_t on);
extern int64_t w8c_dist_bcast_role(int64_t rank, int64_t src_rank, int64_t w);
extern int64_t w8c_dist_a2av_precheck(const uint8_t *req, int64_t rn, int64_t pay_b, uint8_t *out, int64_t on);
extern int64_t w8c_dist_a2av_relay_step(int64_t r_step_w, int64_t rlen64, int64_t hdr_b, int64_t max_slot_b);
extern int64_t w8c_dist_a2av_nccl_ops(int64_t w, int64_t es, const uint8_t *sp, int64_t spn, const uint8_t *of, int64_t ofn, uint8_t *out, int64_t on);
extern int64_t w8c_dist_f32_all_finite(const uint8_t *src, int64_t sn, int64_t nelem);
extern int64_t w8c_dist_parse_launch_wait(const uint8_t *s, int64_t n, int64_t def_ms);

/* Shared token-span packer for W8C RPC verb dispatchers across dist headers.
 * Uses caller stack buffer sbuf[scap] on the fast path; spills to malloc up to 64 KiB for
 * long tokens (e.g. 299-char zero-padded decimals) and fails closed on overflow/OOM without clipping. */
static bool rt_w8c_pack_toks(char **toks, int ntoks, char *sbuf, size_t scap,
                             char **out_buf, size_t *out_len, uint32_t *spans, int max_args) {
    *out_buf = sbuf;
    *out_len = 0;
    int na = ntoks > 3 ? ntoks - 3 : 0;
    if (na > max_args) return false;
    size_t total = 0;
    for (int i = 0; i < na; ++i) {
        const char *t = toks[3 + i] ? toks[3 + i] : "";
        size_t tl = strlen(t);
        if (tl > 65536u - total) return false;
        total += tl;
    }
    char *dst = sbuf;
    if (total > scap) {
        dst = (char *)malloc(total);
        if (!dst) return false;
    }
    size_t pos = 0;
    for (int i = 0; i < na; ++i) {
        const char *t = toks[3 + i] ? toks[3 + i] : "";
        size_t tl = strlen(t);
        spans[2 * i] = (uint32_t)pos;
        spans[2 * i + 1] = (uint32_t)tl;
        if (tl > 0) memcpy(dst + pos, t, tl);
        pos += tl;
    }
    *out_buf = dst;
    *out_len = pos;
    return true;
}

static bool rt_dtype_to_nccl(RtDtype dt, ncclDataType_t *out) {
    int64_t r = dist_as_dtype_to_nccl((int64_t)dt);
    if (r < 0) return false;
    *out = (ncclDataType_t)r;
    return true;
}

/* -------------------------------------------------------------------------
 * Process Group State
 * ------------------------------------------------------------------------- */

#define RT_P2P_AR_MAX_WORLD 8
#define RT_NCCL_COMM_EV_SLOTS 8

typedef struct {
    bool active;
    bool aborted;
    bool is_nccl;
    int pg_id;
    int rank;
    int world_size;
    int timeout_ms;
    char auth_token[128];
    int send_fd;
    int recv_fd;
    ncclComm_t nccl_comm;
    /* Direct NVLink/PCIe P2P / Zero-Copy SHM one-shot small-message AllReduce arena */
    bool p2p_ar_ready;
    bool p2p_is_shm;
    bool p2p_all_nvlink;
    uint32_t p2p_gen;
    size_t p2p_max_bytes;
    size_t p2p_slot_stride;
    size_t p2p_cta_stride;
    CUdeviceptr p2p_self_ptr;
    CUdeviceptr p2p_peer_ptrs[RT_P2P_AR_MAX_WORLD];
    void *p2p_shm_host;
    size_t p2p_shm_bytes;
    CUstream p2p_last_stream;
    bool p2p_has_last_stream;
    CUevent p2p_order_ev;
    /* Fast schedule exchange, verified graph collectives, and one-shot/two-shot all-reduce */
    uint32_t fx_mode_cap;
    uint32_t fx_inline_max;
    uint32_t fx_trust_cap;
    uint32_t fx_trust_n;
    uint64_t fx_trust_hash;
    uint32_t fx_audit_n;
    uint64_t fx_audit_hash;
    bool fx_negotiated;
    bool fx_lane_reported;
    uint32_t fx_lane_every;
    uint32_t fx_lane_cnt;
    uint32_t fx_lane_k;
    uint32_t fx_lane_gen;
    const void *owner; /* creating in-process context (g_rt_reg_owner), NULL in the daemon */
    bool abort_graceful;
    int8_t graph_req;
    uint32_t fx_graph_ok;
    int64_t graph_seq;
    uint32_t fx_os_bytes;
    uint32_t fx_os_tmask;
    uint32_t fx_os_two;
    /* Dedicated high-priority NCCL communication stream & lightweight event handoff */
    CUstream nccl_comm_stream;
    CUevent nccl_ev_compute_ready;
    CUevent nccl_ev_done[RT_NCCL_COMM_EV_SLOTS];
    bool nccl_ev_done_recorded[RT_NCCL_COMM_EV_SLOTS];
    int nccl_last_done_slot_plus1; /* 0 = none, 1..RT_NCCL_COMM_EV_SLOTS = last recorded slot + 1 */
    bool nccl_compute_waited;      /* true after a compute stream waited on an event from nccl_comm_stream */
    uint8_t nccl_waited_mask;      /* bitmask of comm_done slots waited on by any compute stream */
    CUstream nccl_waited_streams[RT_NCCL_COMM_EV_SLOTS][16]; /* exact compute streams waiting on each slot */
    uint8_t nccl_waited_nstreams[RT_NCCL_COMM_EV_SLOTS];     /* count of distinct streams waiting on each slot */
    CUdeviceptr bf16_send_buf;
    size_t bf16_send_cap;
    CUdeviceptr bf16_recv_buf;
    size_t bf16_recv_cap;
    CUfunction fn_f32_to_bf16;
    CUfunction fn_bf16_to_f32;
    uint8_t ptx_group_caps; /* group-wide intersection of RT_DIST_CAP_* negotiated during DIST_INIT */
} RtDistGroup;
_Static_assert(sizeof(RtDistGroup) == 1600 && offsetof(RtDistGroup, active) == 0 &&
               offsetof(RtDistGroup, aborted) == 1 && offsetof(RtDistGroup, is_nccl) == 2 &&
               offsetof(RtDistGroup, pg_id) == 4 && offsetof(RtDistGroup, rank) == 8 &&
               offsetof(RtDistGroup, world_size) == 12 && offsetof(RtDistGroup, timeout_ms) == 16 &&
               offsetof(RtDistGroup, auth_token) == 20 && offsetof(RtDistGroup, send_fd) == 148 &&
               offsetof(RtDistGroup, recv_fd) == 152,
               "RtDistGroup ABI layout must match rt_w8c_dist_leaves_b.aln");

static bool rt_streams_comm_idle(RtState *st);
static bool rt_streams_comm_wedged(void);
static void rt_os_group_closing(int pg_id);
static void rt_hr_group_closing(int pg_id); /* Wave 7 host-reduce channel teardown (rt_dist_hostred.h) */
static void rt_dma_group_closing(int pg_id); /* Full-duplex Host-SHM DMA teardown (rt_dist_shm_dma.h) */
static bool rt_dist_graph_capture_allreduce(RtState *st, int pg_id, int64_t seq_num, const char *op_str,
                                            uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                                            char *errcode, char *errbuf, size_t errsz);
static bool rt_dist_graph_capture_allgather(RtState *st, int pg_id, int64_t seq_num, uint64_t in_h, uint64_t into_h,
                                            uint64_t *out_h, char *errcode, char *errbuf, size_t errsz);
static bool rt_dist_graph_capture_broadcast(RtState *st, int pg_id, int64_t seq_num, int src_rank, uint64_t in_h,
                                            uint64_t into_h, uint64_t *out_h, char *errcode, char *errbuf, size_t errsz);
static bool rt_dist_graph_capture_reducescatter(RtState *st, int pg_id, int64_t seq_num, const char *op_str,
                                                uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                                                char *errcode, char *errbuf, size_t errsz);
static bool rt_dist_group_within(int g, int v) {
    return dist_as_group_within((int64_t)g, (int64_t)v) != 0;
}
static bool g_dist_preflight_entered;
static uint64_t g_dist_close_gen[RT_MAX_DIST_GROUPS];

#define RT_DIST_FAULT_NONE 0
#define RT_DIST_FAULT_UID_DROP 1
#define RT_DIST_FAULT_GO_SKIP 2
#define RT_DIST_FAULT_GO_LATE 3
#define RT_DIST_FAULT_GRAPH_REJECT 4
#define RT_DIST_FAULT_GRAPH_SKIP 5
#define RT_DIST_FAULT_ONESHOT_NOWATCH 6
#define RT_DIST_FAULT_ONESHOT_DIE 7
#define RT_DIST_FAULT_ONESHOT_SETUP 8
#define RT_DIST_FAULT_ONESHOT_SETUP_SKIP 9
#define RT_DIST_FAULT_BOOT_TRANSIENT 10

typedef struct {
    bool env_parsed;
    int env_kind;
    int env_rank;
    int armed_kind;
    int armed_rank;
} RtDistFault;
_Static_assert(sizeof(RtDistFault) == 20 && offsetof(RtDistFault, env_parsed) == 0 &&
               offsetof(RtDistFault, env_kind) == 4 && offsetof(RtDistFault, env_rank) == 8 &&
               offsetof(RtDistFault, armed_kind) == 12 && offsetof(RtDistFault, armed_rank) == 16,
               "RtDistFault layout must match DistFaultSt");

static RtDistFault g_dist_fault;

static bool rt_dist_fault_parse(const char *spec, int *kind, int *rank) {
    int64_t out[2] = { RT_DIST_FAULT_NONE, -1 };
    const char *s = spec ? spec : "";
    bool ok = dist_as_fault_parse((const uint8_t *)s, (int64_t)strlen(s), (uint8_t *)out, 16) != 0;
    *kind = (int)out[0];
    *rank = (int)out[1];
    return ok;
}

static inline void dist_begin_collective(void) {}
static inline bool dist_end_collective(RtState *st, bool ok, int pg_id, int64_t next) {
    (void)st; (void)pg_id; (void)next;
    return ok;
}

static bool rt_dist_fault_take(int kind, int rank) {
    if (!g_dist_fault.env_parsed) {
        g_dist_fault.env_parsed = true;
        if (!rt_dist_fault_parse(getenv("ALIEN_ML_DIST_FAULT"), &g_dist_fault.env_kind, &g_dist_fault.env_rank))
            g_dist_fault.env_kind = RT_DIST_FAULT_NONE;
    }
    return dist_as_fault_take((uint8_t *)&g_dist_fault, (int64_t)sizeof(g_dist_fault), (int64_t)kind, (int64_t)rank) != 0;
}
static int64_t rt_nccl_launch_wait_ms(void) {
    const char *v = getenv("ALIEN_ML_NCCL_LAUNCH_WAIT_MS");
    return (v && v[0] != '\0') ? w8c_dist_parse_launch_wait((const uint8_t *)v, (int64_t)strlen(v), 60000) : 60000;
}
static void rt_nccl_mark_launch(RtState *st) { (void)st; }

/* Owned by the daemon's serial request loop. Worker threads never access group state. */
static RtDistGroup g_dist_groups[RT_MAX_DIST_GROUPS];

/* NCCL P2P/uneven-count/bounded-wait extensions, defined in rt_nccl_p2p.h (included at the end). */
static bool rt_nccl_wait(RtState *st, RtDistGroup *pg, const char *what, char *errcode, char *errbuf, size_t errsz);
static bool rt_nccl_allgather_counts(RtState *st, RtDistGroup *pg, RtSlot *in, ncclDataType_t ndt,
                                     const int64_t *counts, uint64_t *out_h,
                                     char *errcode, char *errbuf, size_t errsz);
static bool rt_nccl_reducescatter_uneven(RtState *st, RtDistGroup *pg, RtSlot *in, RtSlot *out, ncclDataType_t ndt,
                                         ncclRedOp_t nop, char *errcode, char *errbuf, size_t errsz);
static void rt_nccl_abort_comm(RtDistGroup *pg);
static bool rt_nccl_preconnect(RtState *st, RtDistGroup *pg, char *errcode, char *errbuf, size_t errsz);
static bool rt_nccl_comm_ensure_bf16_mod(RtState *st, RtDistGroup *pg,
                                         char *errcode, char *errbuf, size_t errsz);
static bool rt_dma_rmsnorm_ensure_fn(RtState *st);

/* Probes actual per-rank device readiness for optional PTX modules (BF16 cast & fallback RMSNorm)
 * before the bounded DIST_INIT handshake so heterogeneous/failed-load ranks never diverge at collective entry. */
static uint8_t rt_dist_probe_local_ptx_caps(RtState *st, RtDistGroup *pg) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_capturing) return 0u;
    if (st->cu.cuCtxSetCurrent && st->cu.ctx) {
        if (st->cu.cuCtxSetCurrent(st->cu.ctx) != CUDA_SUCCESS) return 0u;
    }
    uint8_t caps = 0u;
    char ec[32], eb[128];
    if (pg && rt_nccl_comm_ensure_bf16_mod(st, pg, ec, eb, sizeof(eb))) {
        caps |= RT_DIST_CAP_BF16_CAST;
    }
    if (rt_dma_rmsnorm_ensure_fn(st)) {
        caps |= RT_DIST_CAP_FB_RMSNORM;
    }
    return caps;
}

static void rt_dist_init_cleanup_bf16(RtState *st, RtDistGroup *pg) {
    (void)st;
    if (!pg) return;
    /* Context-owned st->cu.dist_bf16_cast_mod is unloaded once on rt_cuda_destroy. */
    pg->fn_f32_to_bf16 = NULL;
    pg->fn_bf16_to_f32 = NULL;
    pg->ptx_group_caps = 0u;
}
static void rt_p2p_ar_teardown(RtState *st, RtDistGroup *pg);
static bool rt_p2p_ar_free_group(RtState *st, RtDistGroup *pg, bool do_barrier, int64_t barrier_cap_ms,
                                 char *errcode, char *errbuf, size_t errsz);
static bool rt_p2p_ar_check_poison(RtState *st, char *errcode, char *errbuf, size_t errsz);
static void rt_p2p_ar_clear_ctrl(int pg_id);
static bool rt_dist_group_foreign(int i);
static void rt_p2p_ar_on_stream_free(CUstream stream);
static void rt_p2p_ar_on_stream_sync(CUstream stream);
static bool rt_p2p_ar_order_before_graph(RtState *st, CUstream stream, char *errcode, char *errbuf, size_t errsz);
static void rt_p2p_ar_unload_mod(RtState *st);
static void rt_nccl_comm_free_group(RtState *st, RtDistGroup *pg);
static ncclResult_t (*rt_nccl_p2p_abort_fn(bool resolve))(ncclComm_t);
static bool rt_nccl_comm_order_sync_op(RtState *st, RtDistGroup *pg,
                                       char *errcode, char *errbuf, size_t errsz);

typedef struct {
    char magic[8];
    int32_t pg_id;
    int32_t rank;
    int32_t ring_port;
    char auth_token[128];
} DistHello;
_Static_assert(sizeof(DistHello) == 148 && offsetof(DistHello, magic) == 0 && offsetof(DistHello, pg_id) == 8 &&
               offsetof(DistHello, rank) == 12 && offsetof(DistHello, ring_port) == 16 &&
               offsetof(DistHello, auth_token) == 20, "DistHello layout must match DistHelloHdr");

typedef struct {
    int32_t pg_id;
    int32_t op_code; /* 1=allreduce, 2=allgather, 3=reducescatter, 4=broadcast, 5=barrier */
    int64_t seq_num;
    int64_t meta1;   /* numel */
    int32_t meta2;   /* dtype */
    int32_t meta3;   /* red_op or src_rank */
} DistPreflight;
_Static_assert(sizeof(DistPreflight) == 32 && offsetof(DistPreflight, pg_id) == 0 &&
               offsetof(DistPreflight, op_code) == 4 && offsetof(DistPreflight, seq_num) == 8 &&
               offsetof(DistPreflight, meta1) == 16 && offsetof(DistPreflight, meta2) == 24 &&
               offsetof(DistPreflight, meta3) == 28, "DistPreflight layout must match DistPfRec");

/* -------------------------------------------------------------------------
 * Bounded-Timeout TCP & Ring Helpers
 * ------------------------------------------------------------------------- */

static int64_t dist_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000LL);
}

static void dist_set_nonblock(int fd, bool nb) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return;
    if (nb) flags |= O_NONBLOCK;
    else flags &= ~O_NONBLOCK;
    (void)fcntl(fd, F_SETFL, flags);
}

static void dist_set_nodelay(int fd) {
    int one = 1;
    (void)setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
}

static inline bool dist_ct_eq(const char *a, const char *b, size_t n) {
    return dist_as_ct_eq((const uint8_t *)a, (int64_t)n, (const uint8_t *)b, (int64_t)n) != 0;
}

static bool dist_poll_one(int fd, short events, int64_t deadline, short *out_rev, bool *timed_out) {
    for (;;) {
        int64_t rem = deadline - dist_now_ms();
        if (rem <= 0) {
            if (timed_out) *timed_out = true;
            return false;
        }
        struct pollfd pfd = { fd, events, 0 };
        int pr = poll(&pfd, 1, (int)(rem > INT_MAX ? INT_MAX : rem));
        if (pr < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (pr == 0) {
            if (timed_out) *timed_out = true;
            return false;
        }
        if (out_rev) *out_rev = pfd.revents;
        return true;
    }
}

static bool dist_io_exact(int fd, void *buf, size_t len, bool is_send, int64_t deadline, bool *timed_out) {
    if (timed_out) *timed_out = false;
    uint8_t *p = (uint8_t *)buf;
    size_t off = 0;
    while (off < len) {
        short rev = 0;
        if (!dist_poll_one(fd, is_send ? POLLOUT : POLLIN, deadline, &rev, timed_out)) return false;
        if (is_send && (rev & (POLLERR | POLLHUP | POLLNVAL))) return false;
        ssize_t n = is_send ? send(fd, p + off, len - off, MSG_NOSIGNAL)
                            : recv(fd, p + off, len - off, 0);
        if (n < 0) {
            if (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK) continue;
            return false;
        }
        if (n == 0) return false;
        off += (size_t)n;
    }
    return true;
}

static bool dist_send_exact(int fd, const void *buf, size_t len, int64_t deadline, bool *timed_out) {
    return dist_io_exact(fd, (void *)(uintptr_t)buf, len, true, deadline, timed_out);
}

static bool dist_recv_exact(int fd, void *buf, size_t len, int64_t deadline, bool *timed_out) {
    return dist_io_exact(fd, buf, len, false, deadline, timed_out);
}

static int dist_nb_io_step(int fd, void *buf, size_t len, size_t *off, bool is_send) {
    uint8_t *p = (uint8_t *)buf + *off;
    ssize_t n = is_send ? send(fd, p, len - *off, MSG_NOSIGNAL | MSG_DONTWAIT)
                        : recv(fd, p, len - *off, MSG_DONTWAIT);
    if (n < 0) return (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK) ? 0 : -1;
    if (n == 0) return -1;
    *off += (size_t)n;
    return 1;
}

/* Simultaneous non-blocking send + recv over ring sockets (deadlock-free for any W >= 2 and any size) */
static bool dist_ring_sendrecv(int send_fd, const void *sbuf, size_t slen,
                               int recv_fd, void *rbuf, size_t rlen,
                               int64_t deadline, bool *timed_out) {
    if (timed_out) *timed_out = false;
    size_t soff = 0, roff = 0;
    while (soff < slen || roff < rlen) {
        int64_t rem = deadline - dist_now_ms();
        if (rem <= 0) {
            if (timed_out) *timed_out = true;
            return false;
        }
        struct pollfd pfds[2];
        int nfds = 0, sidx = -1, ridx = -1;
        if (soff < slen) {
            sidx = nfds++;
            pfds[sidx] = (struct pollfd){ send_fd, POLLOUT, 0 };
        }
        if (roff < rlen) {
            ridx = nfds++;
            pfds[ridx] = (struct pollfd){ recv_fd, POLLIN, 0 };
        }
        int pr = poll(pfds, (nfds_t)nfds, (int)(rem > INT_MAX ? INT_MAX : rem));
        if (pr < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (pr == 0) {
            if (timed_out) *timed_out = true;
            return false;
        }
        if (sidx >= 0 && (pfds[sidx].revents & (POLLOUT | POLLERR | POLLHUP | POLLNVAL))) {
            if ((pfds[sidx].revents & (POLLERR | POLLHUP | POLLNVAL)) ||
                dist_nb_io_step(send_fd, (void *)(uintptr_t)sbuf, slen, &soff, true) < 0) return false;
        }
        if (ridx >= 0 && (pfds[ridx].revents & (POLLIN | POLLERR | POLLHUP | POLLNVAL))) {
            if (dist_nb_io_step(recv_fd, rbuf, rlen, &roff, false) < 0) return false;
        }
    }
    return true;
}

static bool dist_normalize_host(const char *host, char *buf, size_t bufsz, bool *out_bracketed) {
    if (out_bracketed) *out_bracketed = false;
    if (!buf || bufsz < 2) return false;
    const char *h = host ? host : "";
    int64_t r = dist_as_normalize_host((const uint8_t *)h, (int64_t)strlen(h), (uint8_t *)buf, (int64_t)bufsz);
    if (r < 0) return false;
    if (out_bracketed) *out_bracketed = (r != 0);
    return true;
}

/* True for 0.0.0.0, :: and ::ffff:0.0.0.0, the addresses connect() silently turns into loopback. */
static int dist_sockaddr_unspec_kind(const struct sockaddr *sa) {
    if (!sa) return 0;
    if (sa->sa_family == AF_INET) {
        return (int)w8c_dist_addr_is_unspec(0, (const uint8_t *)&((const struct sockaddr_in *)sa)->sin_addr, 4);
    }
    if (sa->sa_family == AF_INET6) {
        return (int)w8c_dist_addr_is_unspec(1, (const uint8_t *)&((const struct sockaddr_in6 *)sa)->sin6_addr, 16);
    }
    return 0;
}

/* Classifies every numeric spelling getaddrinfo accepts (inet_aton forms such as "0" or "0x0", IPv4-mapped
 * "::ffff:0.0.0.0", scope ids such as "::%1"): bit0 for v4 unspec, bit1 for v6 "::". */
static int64_t dist_host_unspec_flags(const char *hbuf) {
    if (!hbuf || !hbuf[0]) return 0;
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = AI_NUMERICHOST;
    if (getaddrinfo(hbuf, NULL, &hints, &res) != 0 || !res) return 0;
    int64_t fl = 0;
    for (const struct addrinfo *ai = res; ai; ai = ai->ai_next) {
        int k = dist_sockaddr_unspec_kind(ai->ai_addr);
        if (k == 1) fl |= 1;
        else if (k == 2) fl |= 2;
    }
    freeaddrinfo(res);
    return fl;
}

static int dist_bind_addrlist(const struct addrinfo *res, bool dualstack_v6, int *out_err) {
    int last_err = EADDRNOTAVAIL;
    for (const struct addrinfo *ai = res; ai; ai = ai->ai_next) {
        if (ai->ai_family != AF_INET && ai->ai_family != AF_INET6) continue;
        int s = rt_socket_cloexec(ai->ai_family, ai->ai_socktype, false);
        if (s < 0) {
            last_err = errno;
            continue;
        }
        int one = 1;
        (void)setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        if (ai->ai_family == AF_INET6 && dualstack_v6) {
            int zero = 0;
            (void)setsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, &zero, sizeof(zero));
        }
        if (bind(s, ai->ai_addr, ai->ai_addrlen) == 0 && listen(s, RT_DIST_MAX_WORLD) == 0) {
            return s;
        }
        last_err = errno;
        close(s);
    }
    if (out_err) *out_err = last_err;
    return -1;
}

static int dist_gai_bind(const char *node, const char *port_s, int family, int flags, bool dual_v6,
                         int *out_gai, int *out_err) {
    struct addrinfo hints = { .ai_family = family, .ai_socktype = SOCK_STREAM, .ai_flags = flags }, *res = NULL;
    *out_gai = getaddrinfo(node, port_s, &hints, &res);
    int fd = -1;
    if (*out_gai == 0 && res) {
        fd = dist_bind_addrlist(res, dual_v6, out_err);
        freeaddrinfo(res);
    }
    return fd;
}

static int dist_listen_tcp(const char *host, int port, int *out_port, char *errbuf, size_t errsz) {
    char hbuf[256], port_s[16];
    bool bracketed = false;
    if (port < 0 || port > 65535 || !dist_normalize_host(host, hbuf, sizeof(hbuf), &bracketed)) {
        snprintf(errbuf, errsz, "invalid listen host/port: %s:%d", host ? host : "", port);
        return -1;
    }
    snprintf(port_s, sizeof(port_s), "%d", port);
    int64_t lmode = w8c_dist_listen_plan((const uint8_t *)hbuf, (int64_t)strlen(hbuf),
                                         dist_host_unspec_flags(hbuf) | (bracketed ? 4 : 0));
    int fd = -1, last_err = 0, last_gai = 0;

    if (lmode == 0) {
        fd = dist_gai_bind(NULL, port_s, AF_INET6, AI_PASSIVE, true, &last_gai, &last_err);
        /* Fall back to IPv4 wildcard ONLY when IPv6 is unavailable on an IPv4-only kernel;
         * NEVER mask EADDRINUSE on any wildcard spelling (NULL, "", "*", "::"). */
        if (fd < 0 && (last_gai != 0 || last_err == EAFNOSUPPORT || last_err == EPROTONOSUPPORT || last_err == EADDRNOTAVAIL)) {
            fd = dist_gai_bind(NULL, port_s, AF_INET, AI_PASSIVE, false, &last_gai, &last_err);
        }
    } else if (lmode == 1) {
        fd = dist_gai_bind(NULL, port_s, AF_INET, AI_PASSIVE, false, &last_gai, &last_err);
    } else {
        fd = dist_gai_bind(hbuf, port_s, lmode == 2 ? AF_INET6 : AF_UNSPEC,
                           lmode == 2 ? AI_NUMERICHOST : 0, false, &last_gai, &last_err);
    }

    if (fd < 0) {
        snprintf(errbuf, errsz, "%s(%.96s:%d) failed: %.96s",
                 last_gai ? "getaddrinfo" : "bind/listen", hbuf[0] ? hbuf : "::", port,
                 last_gai ? gai_strerror(last_gai) : strerror(last_err));
        return -1;
    }
    if (out_port) {
        struct sockaddr_storage bound;
        socklen_t blen = sizeof(bound);
        int fam = (getsockname(fd, (struct sockaddr *)&bound, &blen) == 0) ? (int)bound.ss_family : -1;
        if (fam == AF_INET) *out_port = (int)ntohs(((const struct sockaddr_in *)&bound)->sin_port);
        else if (fam == AF_INET6) *out_port = (int)ntohs(((const struct sockaddr_in6 *)&bound)->sin6_port);
        else {
            snprintf(errbuf, errsz, "getsockname failed (family=%d): %s", fam, strerror(errno));
            close(fd);
            return -1;
        }
    }
    return fd;
}

static int dist_accept_timeout(int listen_fd, int64_t deadline, bool *timed_out) {
    if (timed_out) *timed_out = false;
    while (dist_poll_one(listen_fd, POLLIN, deadline, NULL, timed_out)) {
        int cfd = rt_accept_cloexec(listen_fd);
        if (cfd >= 0) return cfd;
        if (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK) return -1;
    }
    return -1;
}

static void dist_sleep_ms(int64_t ms) {
    struct timespec sl = { 0, (long)ms * 1000000L };
    nanosleep(&sl, NULL);
}

static int dist_connect_retry(const char *host, int port, int64_t deadline, bool *timed_out) {
    if (timed_out) *timed_out = false;
    if (port < 1 || port > 65535) return -1;

    char hbuf[256], port_s[16];
    bool bracketed = false;
    if (!dist_normalize_host(host, hbuf, sizeof(hbuf), &bracketed)) return -1;
    int64_t cplan[2] = {0, 0};
    /* wildcard addresses are listen-only, not valid connect targets */
    if (!w8c_dist_connect_plan((const uint8_t *)hbuf, (int64_t)strlen(hbuf), dist_host_unspec_flags(hbuf),
                               0, 0, (uint8_t *)cplan, 16)) return -1;
    snprintf(port_s, sizeof(port_s), "%d", port);

    struct addrinfo hints = {
        .ai_family = bracketed ? AF_INET6 : AF_UNSPEC,
        .ai_socktype = SOCK_STREAM,
        .ai_flags = bracketed ? AI_NUMERICHOST : 0
    }, *res = NULL;
    for (;;) {
        int gai = getaddrinfo(hbuf[0] ? hbuf : "127.0.0.1", port_s, &hints, &res);
        if (gai == 0 && res) break;
        if (res) { freeaddrinfo(res); res = NULL; }
        int64_t rem = (gai == EAI_AGAIN) ? (deadline - dist_now_ms()) : -1;
        if (rem <= 0) {
            if (gai == EAI_AGAIN && timed_out) *timed_out = true;
            return -1;
        }
        (void)w8c_dist_connect_plan((const uint8_t *)hbuf, (int64_t)strlen(hbuf), 0, rem, 0, (uint8_t *)cplan, 16);
        dist_sleep_ms(cplan[1]);
    }
    for (const struct addrinfo *ai = res; ai; ai = ai->ai_next) {
        if (dist_sockaddr_unspec_kind(ai->ai_addr) != 0) {
            freeaddrinfo(res);
            return -1; /* a host that resolves to a wildcard address (any spelling or name) is listen-only */
        }
    }

    int64_t rem = 0;
    while ((rem = deadline - dist_now_ms()) > 0) {
        for (const struct addrinfo *ai = res; ai && (rem = deadline - dist_now_ms()) > 0; ai = ai->ai_next) {
            if (ai->ai_family != AF_INET && ai->ai_family != AF_INET6) continue;
            int fd = rt_socket_cloexec(ai->ai_family, ai->ai_socktype, true);
            if (fd < 0) continue;
            bool ok = (connect(fd, ai->ai_addr, ai->ai_addrlen) == 0);
            if (!ok && errno == EINPROGRESS) {
                (void)w8c_dist_connect_plan((const uint8_t *)hbuf, (int64_t)strlen(hbuf), 0, rem,
                                            ai->ai_next ? 1 : 0, (uint8_t *)cplan, 16);
                int so_err = -1;
                socklen_t slen = sizeof(so_err);
                if (dist_poll_one(fd, POLLOUT, dist_now_ms() + cplan[0], NULL, NULL) &&
                    getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &slen) == 0 && so_err == 0) ok = true;
            }
            if (ok) {
                freeaddrinfo(res);
                dist_set_nonblock(fd, false);
                return fd;
            }
            close(fd);
        }
        if ((rem = deadline - dist_now_ms()) <= 0) break;
        (void)w8c_dist_connect_plan((const uint8_t *)hbuf, (int64_t)strlen(hbuf), 0, rem, 0, (uint8_t *)cplan, 16);
        dist_sleep_ms(cplan[1]);
    }
    freeaddrinfo(res);
    if (timed_out) *timed_out = true;
    return -1;
}

static inline int64_t dist_chunk_start(int64_t N, int r, int W) {
    return dist_as_chunk_start(N, (int64_t)r, (int64_t)W);
}

static inline int64_t dist_chunk_end(int64_t N, int r, int W) {
    return dist_as_chunk_end(N, (int64_t)r, (int64_t)W);
}

/* -------------------------------------------------------------------------
 * Reduction Helpers (Host Buffer)
 * ------------------------------------------------------------------------- */

/* ncclMax uses fmax semantics (a NaN operand loses to a number); match it so TCP and NCCL agree. */
static inline float dist_max_f32(float a, float b) {
    return isnan(a) ? b : (isnan(b) ? a : rt_max_f32(a, b));
}

static inline double dist_max_f64(double a, double b) {
    return isnan(a) ? b : (isnan(b) ? a : rt_max_f64(a, b));
}

static void dist_reduce_inplace(void *dst, const void *src, int64_t n, RtDtype dt, int red_op) {
    /* red_op: 0=sum, 1=mean (accumulates as sum), 2=max */
    if (n <= 0) return;
    if (dt == DT_F32) {
        float *d = (float *)dst;
        const float *s = (const float *)src;
        if (red_op == 2) {
            int64_t i = 0;
#if defined(__AVX512F__)
            for (; i <= n - 16; i += 16) {
                __m512 a = _mm512_loadu_ps(d + i), b = _mm512_loadu_ps(s + i);
                /* Right NaN loses unless left is also NaN. For ties keep left,
                 * except when right has a positive sign and left a negative one. */
                __mmask16 a_nan = _mm512_cmp_ps_mask(a, a, _CMP_UNORD_Q);
                __mmask16 b_nan = _mm512_mask_cmp_ps_mask((__mmask16)~a_nan, b, b, _CMP_UNORD_Q);
                __mmask16 numeric = (__mmask16)~(a_nan | b_nan);
                __mmask16 gt = _mm512_mask_cmp_ps_mask(numeric, a, b, _CMP_GT_OQ);
                __mmask16 tie = _mm512_mask_cmp_ps_mask(numeric, a, b, _CMP_EQ_OQ);
                __m512i sign = _mm512_set1_epi32(INT32_MIN);
                __mmask16 neg_a = _mm512_test_epi32_mask(_mm512_castps_si512(a), sign);
                __mmask16 neg_b = _mm512_test_epi32_mask(_mm512_castps_si512(b), sign);
                __mmask16 keep_a = b_nan | gt | (tie & (~neg_a | neg_b));
                _mm512_storeu_ps(d + i, _mm512_mask_blend_ps(keep_a, b, a));
            }
#endif
            for (; i < n; ++i) d[i] = dist_max_f32(d[i], s[i]);
        } else {
            for (int64_t i = 0; i < n; ++i) d[i] += s[i];
        }
    } else if (dt == DT_F64) {
        double *d = (double *)dst;
        const double *s = (const double *)src;
        if (red_op == 2) {
            int64_t i = 0;
#if defined(__AVX512F__)
            for (; i <= n - 8; i += 8) {
                __m512d a = _mm512_loadu_pd(d + i), b = _mm512_loadu_pd(s + i);
                __mmask8 a_nan = _mm512_cmp_pd_mask(a, a, _CMP_UNORD_Q);
                __mmask8 b_nan = _mm512_mask_cmp_pd_mask((__mmask8)~a_nan, b, b, _CMP_UNORD_Q);
                __mmask8 numeric = (__mmask8)~(a_nan | b_nan);
                __mmask8 gt = _mm512_mask_cmp_pd_mask(numeric, a, b, _CMP_GT_OQ);
                __mmask8 tie = _mm512_mask_cmp_pd_mask(numeric, a, b, _CMP_EQ_OQ);
                __m512i sign = _mm512_set1_epi64(INT64_MIN);
                __mmask8 neg_a = _mm512_test_epi64_mask(_mm512_castpd_si512(a), sign);
                __mmask8 neg_b = _mm512_test_epi64_mask(_mm512_castpd_si512(b), sign);
                __mmask8 keep_a = b_nan | gt | (tie & (~neg_a | neg_b));
                _mm512_storeu_pd(d + i, _mm512_mask_blend_pd(keep_a, b, a));
            }
#endif
            for (; i < n; ++i) d[i] = dist_max_f64(d[i], s[i]);
        } else {
            for (int64_t i = 0; i < n; ++i) d[i] += s[i];
        }
    } else if (dt == DT_I32 || dt == DT_I64) {
        size_t nb = (size_t)n * (dt == DT_I64 ? 8u : 4u);
        (void)dist_as_reduce_int((uint8_t *)dst, (int64_t)nb, (const uint8_t *)src, (int64_t)nb, dt == DT_I64 ? 1 : 0, (int64_t)red_op);
    } else if (dt == DT_F16 || dt == DT_BF16) {
        uint16_t *d = (uint16_t *)dst;
        const uint16_t *s = (const uint16_t *)src;
        bool bf = (dt == DT_BF16);
        for (int64_t i = 0; i < n; ++i) {
            float dv = bf ? rt_bf16_to_f32(d[i]) : rt_f16_to_f32(d[i]);
            float sv = bf ? rt_bf16_to_f32(s[i]) : rt_f16_to_f32(s[i]);
            float r = (red_op == 2) ? dist_max_f32(dv, sv) : (dv + sv);
            d[i] = bf ? rt_f32_to_bf16(r) : rt_f32_to_f16(r);
        }
    }
}

/* ncclAvg on floating types is a pre-multiplied sum; sum-then-divide overflows to Inf for
 * finite inputs near the type maximum. Integer mean stays sum-then-divide (as in NCCL). */
static void dist_premul_mean_inplace(void *dst, int64_t n, RtDtype dt, int W) {
    if (n <= 0 || W <= 1) return;
    if (dt == DT_F32) {
        float *d = (float *)dst;
        float sc = 1.0f / (float)W;
        for (int64_t i = 0; i < n; ++i) d[i] *= sc;
    } else if (dt == DT_F64) {
        double *d = (double *)dst;
        double sc = 1.0 / (double)W;
        for (int64_t i = 0; i < n; ++i) d[i] *= sc;
    }
}

static void dist_lowp_to_f32(const void *src, float *dst, int64_t n, RtDtype dt) {
    if (n > 0) (void)cmn_as_lowp_to_f32_buf((const uint8_t *)src, n * 2, (uint8_t *)dst, n * 4, n, dt == DT_BF16 ? 1 : 0);
}

static void dist_f32_to_lowp(const float *src, void *dst, int64_t n, RtDtype dt, int div_w) {
    if (n <= 0) return;
    if (div_w <= 1) {
        (void)cmn_as_f32_to_lowp_buf((const uint8_t *)src, n * 4, (uint8_t *)dst, n * 2, n, dt == DT_BF16 ? 1 : 0);
        return;
    }
    uint16_t *d = (uint16_t *)dst;
    float denom = (float)div_w;
    for (int64_t i = 0; i < n; ++i) d[i] = (dt == DT_F16) ? rt_f32_to_f16(src[i] / denom) : rt_f32_to_bf16(src[i] / denom);
}

static void dist_scale_mean_inplace(void *dst, int64_t n, RtDtype dt, int W) {
    if (n <= 0 || W <= 1) return;
    if (dt == DT_F32) {
        float *d = (float *)dst;
        float denom = (float)W;
        for (int64_t i = 0; i < n; ++i) d[i] /= denom;
    } else if (dt == DT_F64) {
        double *d = (double *)dst;
        double denom = (double)W;
        for (int64_t i = 0; i < n; ++i) d[i] /= denom;
    } else if (dt == DT_I32 || dt == DT_I64) {
        size_t nb = (size_t)n * (dt == DT_I64 ? 8u : 4u);
        (void)dist_as_scale_mean_int((uint8_t *)dst, (int64_t)nb, dt == DT_I64 ? 1 : 0, (int64_t)W);
    } else if (dt == DT_F16 || dt == DT_BF16) {
        uint16_t *d = (uint16_t *)dst;
        float denom = (float)W;
        bool bf = (dt == DT_BF16);
        for (int64_t i = 0; i < n; ++i) {
            float v = (bf ? rt_bf16_to_f32(d[i]) : rt_f16_to_f32(d[i])) / denom;
            d[i] = bf ? rt_f32_to_bf16(v) : rt_f32_to_f16(v);
        }
    }
}

/* -------------------------------------------------------------------------
 * Preflight Schedule Verification over Ring
 * ------------------------------------------------------------------------- */

/* Marks a process group aborted and closes ring sockets immediately so peer
 * ranks observe EOF instead of stalling or reading later protocol frames as data. */
static void rt_dist_abort_group(RtDistGroup *pg) {
    if (!pg) return;
    pg->aborted = true;
    if (pg->send_fd >= 0) { close(pg->send_fd); pg->send_fd = -1; }
    if (pg->recv_fd >= 0) { close(pg->recv_fd); pg->recv_fd = -1; }
}

static bool dist_ring_sr_checked(RtState *st, RtDistGroup *pg, const void *sbuf, size_t slen,
                                 void *rbuf, size_t rlen, int64_t deadline, const char *what,
                                 char *errcode, char *errbuf, size_t errsz) {
    bool timed_out = false;
    if (dist_ring_sendrecv(pg->send_fd, sbuf, slen, pg->recv_fd, rbuf, rlen, deadline, &timed_out)) return true;
    rt_dist_abort_group(pg);
    const char *ec = (st && st->poisoned) ? "ERR_SESSION_POISONED"
                                          : (timed_out ? "ERR_DIST_TIMEOUT" : "ERR_DIST_GROUP_ABORTED");
    return rt_dist_errf(errcode, errbuf, errsz, ec, "%s", what);
}

static void rt_dist_abort_group_consistent(RtDistGroup *pg) {
    if (!pg) return;
    bool was_aborted = pg->aborted;
    rt_dist_abort_group(pg);
    if (!was_aborted) pg->abort_graceful = true;
    pg->fx_lane_reported = true;
}

#include "rt_dist_fast.h"

/* Ring preflight exchange: validates schedule agreement (pg_id, seq_num, op_code, dtype, meta)
 * across all W ranks. When expected_row_dim > 0 (QComms), ranks may propagate a negative meta1
 * (-row_dim) on local data validation errors (e.g. NaN/Inf in int8 input); all W-1 ring steps
 * complete before returning so TCP streams stay synchronized and the process group stays healthy
 * for subsequent collectives. */
static bool dist_preflight_ring_ex(RtDistGroup *pg, const DistPreflight *local,
                                   bool check_meta1, int64_t *out_numels,
                                   int64_t expected_row_dim, bool *out_data_err,
                                   int64_t deadline, char *errcode, char *errbuf, size_t errsz) {
    bool any_data_err = (expected_row_dim > 0 && local->meta1 < 0);
    if (out_numels) out_numels[pg->rank] = local->meta1;
    if (pg->world_size <= 1) {
        if (out_data_err) *out_data_err = any_data_err;
        return true;
    }

    DistPreflight send_pf = *local, recv_pf;
    for (int s = 0; s < pg->world_size - 1; ++s) {
        if (!dist_ring_sr_checked(NULL, pg, &send_pf, sizeof(send_pf), &recv_pf, sizeof(recv_pf),
                                  deadline, "preflight ring exchange failed", errcode, errbuf, errsz)) return false;
        bool ok = true;
        if (expected_row_dim > 0) {
            int64_t qrc = dist_as_preflight_match_qcomms((const uint8_t *)local, (int64_t)sizeof(*local),
                                                         (const uint8_t *)&recv_pf, (int64_t)sizeof(recv_pf),
                                                         expected_row_dim);
            if (qrc < 0) ok = false;
            else if (qrc > 0) any_data_err = true;
        } else if (!dist_as_preflight_match((const uint8_t *)local, (int64_t)sizeof(*local),
                                            (const uint8_t *)&recv_pf, (int64_t)sizeof(recv_pf),
                                            check_meta1 ? 1 : 0)) {
            ok = false;
        }
        if (!ok) {
            rt_dist_abort_group(pg);
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_SCHEDULE_MISMATCH",
                                "collective schedule mismatch (seq=%" PRId64 " vs %" PRId64 ", op=%d vs %d)",
                                local->seq_num, recv_pf.seq_num, local->op_code, recv_pf.op_code);
        }
        if (out_numels) {
            int src_r = (pg->rank - 1 - s + pg->world_size * 2) % pg->world_size;
            out_numels[src_r] = recv_pf.meta1;
        }
        send_pf = recv_pf;
    }
    if (out_data_err) *out_data_err = any_data_err;
    return true;
}

static bool dist_preflight_ring(RtDistGroup *pg, const DistPreflight *local,
                                bool check_meta1, int64_t *out_numels, int64_t deadline,
                                char *errcode, char *errbuf, size_t errsz) {
    return dist_preflight_ring_ex(pg, local, check_meta1, out_numels, 0, NULL, deadline, errcode, errbuf, errsz);
}

/* -------------------------------------------------------------------------
 * Slot <-> Host Buffer Copy Helpers
 * ------------------------------------------------------------------------- */

static bool dist_slot_copy_host(RtState *st, const RtSlot *s, void *host_buf, size_t nbytes, bool to_host,
                                char *errcode, char *errbuf, size_t errsz) {
    if (to_host && s->is_cuda && rt_cuda_sync(st) != CUDA_SUCCESS) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "cuStreamSynchronize failed before dist read");
    }
    if (nbytes == 0) return true;
    if (s->is_cuda) {
        CUresult cr = to_host ? st->cu.cuMemcpyDtoH_v2(host_buf, s->dev_ptr, nbytes)
                              : st->cu.cuMemcpyHtoD_v2(s->dev_ptr, host_buf, nbytes);
        if (cr != CUDA_SUCCESS) return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "CUDA dist host copy failed");
    } else if (to_host) {
        memcpy(host_buf, s->host_ptr, nbytes);
    } else {
        memcpy(s->host_ptr, host_buf, nbytes);
    }
    return true;
}

static bool dist_slot_to_host(RtState *st, const RtSlot *s, void *dst, size_t nbytes, char *ec, char *eb, size_t esz) {
    return dist_slot_copy_host(st, s, dst, nbytes, true, ec, eb, esz);
}
static bool dist_host_to_slot(RtState *st, RtSlot *s, const void *src, size_t nbytes, char *ec, char *eb, size_t esz) {
    return dist_slot_copy_host(st, s, (void *)(uintptr_t)src, nbytes, false, ec, eb, esz);
}

/* -------------------------------------------------------------------------
 * Process Group Lifecycle: INIT / DESTROY / CLEANUP
 * ------------------------------------------------------------------------- */

static void rt_dist_close_group_ex(RtDistGroup *pg, bool cap_blocked) {
    if (!pg->active) return;
    pg->owner = NULL;
    if (pg->is_nccl) rt_os_group_closing((int)(pg - g_dist_groups));
    if (pg->is_nccl) rt_hr_group_closing((int)(pg - g_dist_groups));
    if (pg->is_nccl) rt_dma_group_closing((int)(pg - g_dist_groups));
    if (pg->send_fd >= 0) { close(pg->send_fd); pg->send_fd = -1; }
    if (pg->recv_fd >= 0) { close(pg->recv_fd); pg->recv_fd = -1; }
    if (pg->is_nccl && pg->nccl_comm && g_nccl.loaded) {
        /* ncclCommDestroy waits for in-flight device work and calls cudaDeviceSynchronize;
         * under stuck capture or an already-aborted group, use ncclCommAbort or quarantine the
         * communicator in the process-lifetime deferred owner rather than blocking/syncing. */
        bool must_abort = cap_blocked || pg->aborted;
        ncclResult_t (*fn_abort)(ncclComm_t) =
            g_nccl.ncclCommAbort ? g_nccl.ncclCommAbort : rt_nccl_p2p_abort_fn(must_abort);
        if (must_abort) {
            if (fn_abort) {
                (void)fn_abort(pg->nccl_comm);
            } else {
                (void)rt_cublas_defer_stuck_handle((void *)pg->nccl_comm);
            }
        } else if (g_nccl.ncclCommDestroy) {
            (void)g_nccl.ncclCommDestroy(pg->nccl_comm);
        }
        pg->nccl_comm = NULL;
    }
    pg->active = false;
    pg->aborted = false;
    int idx = (int)(pg - g_dist_groups);
    if (idx >= 0 && idx < RT_MAX_DIST_GROUPS) g_dist_close_gen[idx]++;
}

static void rt_dist_close_group(RtDistGroup *pg) {
    rt_dist_close_group_ex(pg, false);
}

static void rt_dist_cleanup_groups(RtState *st, bool owner_only) {
    bool cap_blocked = st && (st->cu.is_capturing || st->cu.capture_stuck);
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) {
        if (!g_dist_groups[i].active) continue;
        if (owner_only && g_dist_groups[i].owner != (const void *)st) continue;
        char ec[64] = {0}, eb[256] = {0};
        (void)rt_p2p_ar_free_group(st, &g_dist_groups[i], true, 2000, ec, eb, sizeof(eb));
        /* Same teardown as rt_dist_cleanup_all: drain the comm stream and release its wire buffers and events. */
        rt_nccl_comm_free_group(st, &g_dist_groups[i]);
        rt_dist_close_group_ex(&g_dist_groups[i], cap_blocked);
        /* Like rt_dist_destroy: a latched P2P watchdog / stale-replay flag must not fail a surviving context
         * once the slot reads inactive (the control block itself outlives the group until cleanup_all). */
        if (owner_only) rt_p2p_ar_clear_ctrl(i);
    }
}

static void rt_dist_cleanup_all(RtState *st) {
    rt_fx_shutdown(st);
    rt_dist_cleanup_groups(st, false);
    rt_p2p_ar_unload_mod(st);
}

/* Releases the process groups one in-process context created (its destroy while other contexts stay live). */
static void rt_dist_cleanup_owner(RtState *st) {
    rt_dist_cleanup_groups(st, true);
}

/* True when pg_id names an active group the calling context owns (another context's group reads as inactive). */
static bool rt_dist_group_live(int pg_id) {
    return pg_id >= 0 && pg_id < RT_MAX_DIST_GROUPS && g_dist_groups[pg_id].active &&
           g_dist_groups[pg_id].owner == g_rt_reg_owner;
}

/* True when slot i holds an active group another in-process context owns: process-wide scans (abort epochs,
 * P2P ordering and poison checks) must skip it, so no context can tear down, order on or fail on it. */
static bool rt_dist_group_foreign(int i) {
    return i >= 0 && i < RT_MAX_DIST_GROUPS && g_dist_groups[i].active && g_dist_groups[i].owner != g_rt_reg_owner;
}

static RtDistGroup *rt_dist_get_group(int pg_id, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_dist_group_live(pg_id)) { rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid or inactive pg_id %d", pg_id); return NULL; }
    RtDistGroup *pg = &g_dist_groups[pg_id];
    if (pg->aborted) { rt_op_errf(errcode, errbuf, errsz, "ERR_DIST_GROUP_ABORTED", "process group %d is aborted", pg_id); return NULL; }
    return pg;
}

/* Waits for queued NCCL work, bounded by the group timeout (S7). Unified with S17's
 * rt_nccl_wait (rt_nccl_p2p.h): cuStreamQuery polling + ncclCommGetAsyncError (with S7's
 * peer-teardown grace window); on timeout or an asynchronous NCCL error the communicator is
 * aborted, so an absent/dead/mismatched peer cannot wedge the daemon in cuStreamSynchronize. */
static bool dist_nccl_wait(RtState *st, RtDistGroup *pg, const char *what,
                           char *errcode, char *errbuf, size_t errsz) {
    return rt_nccl_wait(st, pg, what, errcode, errbuf, errsz);
}

/* NCCL counterpart of dist_preflight_ring: all-gathers every rank's DistPreflight record so
 * that seq/op/dtype/numel mismatches are detected identically on all ranks before the real
 * collective is enqueued (NCCL itself hangs or corrupts memory on mismatched calls). */
static bool dist_nccl_preflight(RtState *st, RtDistGroup *pg, const DistPreflight *local,
                                bool check_meta1, int64_t *out_numels,
                                char *errcode, char *errbuf, size_t errsz) {
    if (!rt_nccl_comm_order_sync_op(st, pg, errcode, errbuf, errsz)) return false;
    if (rt_fx_enabled(st)) return rt_fx_exchange(st, pg, local, check_meta1, out_numels, NULL, NULL, errcode, errbuf, errsz);
    int W = pg->world_size;
    if (out_numels) out_numels[pg->rank] = local->meta1;
    if (W <= 1) return true;
    const size_t rec = sizeof(DistPreflight);
    uint64_t h = 0;
    int slot = rt_alloc_slot(st, DT_U8, (int64_t)(rec * (size_t)W), &h, errbuf, errsz);
    if (slot < 0) {
        rt_nccl_abort_comm(pg);
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    RtSlot *s = &st->slots[slot];
    uint8_t *base = s->is_cuda ? (uint8_t *)(uintptr_t)s->dev_ptr : (uint8_t *)s->host_ptr;
    uint8_t *mine = base + (size_t)pg->rank * rec;
    DistPreflight all[RT_DIST_MAX_WORLD];
    CUstream stream = st->is_cuda ? st->cu.stream : NULL;
    const char *ferr = NULL, *fmsg = NULL;
    if (s->is_cuda) {
        if (st->cu.cuMemcpyHtoD_v2((CUdeviceptr)(uintptr_t)mine, local, rec) != CUDA_SUCCESS) {
            ferr = "ERR_CUDA";
            fmsg = "cuMemcpyHtoD_v2 failed for NCCL preflight";
        }
    } else {
        memcpy(mine, local, rec);
    }
    if (!ferr && g_nccl.ncclAllGather(mine, base, rec, ncclUint8, pg->nccl_comm, stream) != ncclSuccess) {
        ferr = "ERR_DIST_NCCL";
        fmsg = "NCCL preflight all-gather failed";
    }
    if (ferr) {
        rt_free_slot_idx(st, slot);
        rt_nccl_abort_comm(pg);
        return rt_dist_errf(errcode, errbuf, errsz, ferr, "%s", fmsg);
    }
    if (!dist_nccl_wait(st, pg, "NCCL preflight", errcode, errbuf, errsz)) {
        rt_free_slot_idx(st, slot);
        return false;
    }
    bool dtoh_ok = s->is_cuda ? (st->cu.cuMemcpyDtoH_v2(all, s->dev_ptr, rec * (size_t)W) == CUDA_SUCCESS)
                              : (memcpy(all, base, rec * (size_t)W), true);
    rt_free_slot_idx(st, slot);
    if (!dtoh_ok) {
        rt_nccl_abort_comm(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "cuMemcpyDtoH_v2 failed for NCCL preflight");
    }
    int64_t bad = dist_as_preflight_check_all((const uint8_t *)local, (int64_t)sizeof(*local),
                                              (const uint8_t *)all, (int64_t)(rec * (size_t)W),
                                              (int64_t)W | ((int64_t)(check_meta1 ? 1 : 0) << 16));
    if (bad >= 0) {
        const DistPreflight *p = &all[bad];
        rt_nccl_abort_comm(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_SCHEDULE_MISMATCH", "collective schedule mismatch with rank %d (seq=%" PRId64 " vs %" PRId64 ", op=%d vs %d, numel=%" PRId64 " vs %" PRId64 ")", (int)bad, local->seq_num, p->seq_num, local->op_code, p->op_code, local->meta1, p->meta1);
    }
    if (out_numels) for (int i = 0; i < W; ++i) out_numels[i] = all[i].meta1;
    return true;
}

/* Collectives synchronize the stream and stage through host memory; inside a CUDA Graph
 * capture that sync fails and permanently poisons the session (and an NCCL peer that is
 * not capturing would block forever). Reject before touching the stream. */
static bool dist_reject_capture(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    int cap_st = rt_cuda_capture_state(st);
    if (cap_st > 0) {
        strcpy(errcode, "ERR_CAPTURE");
        snprintf(errbuf, errsz, "dist operations cannot run during CUDA Graph capture");
        return true;
    }
    if (cap_st < 0) {
        st->poisoned = true;
        strcpy(errcode, "ERR_SESSION_POISONED");
        snprintf(errbuf, errsz, "CUDA stream fault detected during capture query");
        return true;
    }
    return false;
}

static bool dist_boot_io_err(int fd, bool timed_out, const char *tag, const char *what,
                             char *errcode, char *errbuf, size_t errsz) {
    if (fd >= 0) close(fd);
    return rt_dist_errf(errcode, errbuf, errsz, timed_out ? "ERR_DIST_TIMEOUT" : "ERR_IO", "%s %s failed", tag, what);
}

/* Shared bootstrap rendezvous for both NCCL (payload = ncclUniqueId + cap byte) and TCP (payload = ring_ports). */
static bool dist_bootstrap_exchange(RtDistGroup *pg, bool is_nccl, const char *master_host, int master_port,
                                    int64_t deadline, uint8_t local_caps, uint8_t *io_group_caps,
                                    void *payload, size_t payload_sz, int32_t *ring_ports, int my_ring_port,
                                    char *errcode, char *errbuf, size_t errsz) {
    int W = pg->world_size, rank = pg->rank, pg_id = pg->pg_id;
    const char *tag = is_nccl ? "nccl bootstrap" : "bootstrap";
    if (rank == 0) {
        int boot_fd = dist_listen_tcp(master_host, master_port, NULL, errbuf, errsz);
        if (boot_fd < 0) {
            strcpy(errcode, "ERR_IO");
            return false;
        }
        int peer_fds[RT_DIST_MAX_WORLD];
        uint8_t seen[32] = { 1u }; /* rank 0 already seen */
        for (int i = 0; i < W; ++i) peer_fds[i] = -1;
        bool boot_ok = true;
        int64_t vmeta = (int64_t)pg_id | ((int64_t)W << 16) | (is_nccl ? (INT64_C(1) << 32) : 0);
        for (int c = 0; c < W - 1; ++c) {
            bool to = false;
            int cfd = dist_accept_timeout(boot_fd, deadline, &to);
            if (cfd < 0) {
                boot_ok = dist_boot_io_err(-1, to, tag, "accept", errcode, errbuf, errsz);
                break;
            }
            DistHello h;
            if (!dist_recv_exact(cfd, &h, sizeof(h), deadline, &to)) {
                boot_ok = dist_boot_io_err(cfd, to, tag, "recv hello", errcode, errbuf, errsz);
                break;
            }
            int64_t hv = dist_as_hello_verify((const uint8_t *)&h, (int64_t)sizeof(h), (const uint8_t *)pg->auth_token, 128, vmeta);
            int64_t po[2] = {0, 0};
            if (!w8c_dist_boot_seen_mark(hv, W, seen, (int64_t)sizeof(seen), (uint8_t *)po, 16)) {
                uint8_t reject = 0;
                (void)dist_send_exact(cfd, &reject, 1, dist_now_ms() + 500, NULL);
                close(cfd);
                boot_ok = rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_AUTH", "%s auth/rank/pg_id verification failed", tag);
                break;
            }
            if (is_nccl) *io_group_caps &= (uint8_t)(po[1] & 0x3fu);
            else ring_ports[po[0]] = (int32_t)po[1];
            peer_fds[po[0]] = cfd;
        }
        close(boot_fd);
        /* ncclGetUniqueId spawns a bootstrap-root thread and listening socket that only exit
         * once all ranks join; for W > 1 create it only after every peer passed the handshake. */
        if (boot_ok && is_nccl && g_nccl.ncclGetUniqueId((ncclUniqueId *)payload) != ncclSuccess) {
            boot_ok = rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL", "ncclGetUniqueId failed");
        }
        if (boot_ok) {
            /* Bit 7 = RT_DIST_CAP_VALID (mutual protocol sentinel), bit 0 = 1 (accepted),
             * bits 1..6 = group-wide intersected PTX capabilities. Legacy status==1 lacks bit 7. */
            uint8_t ok_byte = is_nccl ? (uint8_t)w8c_dist_boot_cap_codec(0, (int64_t)*io_group_caps) : 1u;
            for (int r = 1; r < W; ++r) {
                bool to = false;
                if (!dist_send_exact(peer_fds[r], &ok_byte, 1, deadline, &to) ||
                    !dist_send_exact(peer_fds[r], payload, payload_sz, deadline, &to)) {
                    boot_ok = dist_boot_io_err(-1, to, tag, "send payload", errcode, errbuf, errsz);
                    break;
                }
            }
        }
        for (int r = 1; r < W; ++r) if (peer_fds[r] >= 0) close(peer_fds[r]);
        return boot_ok;
    }

    bool to = false;
    int cfd = dist_connect_retry(master_host, master_port, deadline, &to);
    if (cfd < 0) return dist_boot_io_err(-1, to, tag, "connect", errcode, errbuf, errsz);
    DistHello h;
    int64_t aux = is_nccl ? (int64_t)(RT_DIST_CAP_VALID | local_caps) : (int64_t)my_ring_port;
    (void)dist_as_hello_build((uint8_t *)&h, (int64_t)sizeof(h), (const uint8_t *)pg->auth_token, 128,
                              (int64_t)pg_id | ((int64_t)rank << 16) | (aux << 32), is_nccl ? 1 : 0);
    uint8_t status = 0;
    if (!dist_send_exact(cfd, &h, sizeof(h), deadline, &to) || !dist_recv_exact(cfd, &status, 1, deadline, &to)) {
        return dist_boot_io_err(cfd, to, tag, "handshake", errcode, errbuf, errsz);
    }
    int64_t dec = is_nccl ? w8c_dist_boot_cap_codec(1, (int64_t)status) : ((status == 1) ? 0 : -1);
    if (dec < 0) {
        close(cfd);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_AUTH", "%s rejected by master", tag);
    }
    if (is_nccl) *io_group_caps = (uint8_t)dec;
    if (!dist_recv_exact(cfd, payload, payload_sz, deadline, &to)) {
        return dist_boot_io_err(cfd, to, tag, "recv payload", errcode, errbuf, errsz);
    }
    close(cfd);
    return true;
}

static bool dist_ring_wire_peer(RtDistGroup *pg, bool is_send, int port_or_lfd, const DistHello *my_hello,
                                int64_t ring_meta, int64_t deadline, char *errcode, char *errbuf, size_t errsz) {
    bool to = false;
    int fd = is_send ? dist_connect_retry("127.0.0.1", port_or_lfd, deadline, &to)
                     : dist_accept_timeout(port_or_lfd, deadline, &to);
    DistHello peer_h;
    bool io_ok = (fd >= 0) && (is_send ? dist_send_exact(fd, my_hello, sizeof(*my_hello), deadline, &to)
                                       : dist_recv_exact(fd, &peer_h, sizeof(peer_h), deadline, &to));
    if (!io_ok) {
        return dist_boot_io_err(fd, to, "ring", is_send ? "connect next" : "accept prev", errcode, errbuf, errsz);
    }
    if (!is_send && dist_as_hello_verify((const uint8_t *)&peer_h, (int64_t)sizeof(peer_h),
                                         (const uint8_t *)pg->auth_token, 128, ring_meta) < 0) {
        close(fd);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_AUTH", "ring peer auth verification failed");
    }
    if (is_send) pg->send_fd = fd;
    else pg->recv_fd = fd;
    return true;
}

static bool rt_dist_init(RtState *st, int pg_id, int rank, int world_size,
                         const char *backend, const char *master_host, int master_port,
                         const char *auth_token, int timeout_ms,
                         char *errcode, char *errbuf, size_t errsz) {
    if (dist_reject_capture(st, errcode, errbuf, errsz)) return false;
    size_t auth_len = auth_token ? strlen(auth_token) : 0;
    int64_t iv = dist_as_init_validate(pg_id, rank, world_size, master_port, (int64_t)auth_len,
                                       (pg_id >= 0 && pg_id < RT_MAX_DIST_GROUPS && g_dist_groups[pg_id].active) ? 1 : 0);
    if (iv < 0) {
        static const char *const ierrs[5] = {
            "pg_id out of range", "pg_id already active", "invalid rank/world_size",
            "auth_token must be 1..127 bytes", "invalid master_port (must be 1..65535)"
        };
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s",
                            (iv >= -5) ? ierrs[-iv - 1] : "invalid dist_init args");
    }

    const char *allow_mock = getenv("ALIEN_ML_ALLOW_MOCK");
    W8cDistInitIn iin = {
        pg_id, rank, world_size, timeout_ms,
        (st && st->is_cuda) ? 1 : 0, (allow_mock && strcmp(allow_mock, "1") == 0) ? 1 : 0, 0, 0
    };
    RtDistGroup *pg = &g_dist_groups[pg_id];
    int64_t bk_rc = w8c_dist_init_group((const uint8_t *)&iin, (int64_t)sizeof(iin),
                                        (const uint8_t *)(backend ? backend : ""),
                                        backend ? (int64_t)strlen(backend) : 0,
                                        (const uint8_t *)(auth_token ? auth_token : ""), (int64_t)auth_len,
                                        (uint8_t *)pg, (int64_t)sizeof(*pg));
    if (bk_rc == -1) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "unknown dist backend: %s", backend);
    if (bk_rc == -2) return rt_dist_errf(errcode, errbuf, errsz, "ERR_NO_CUDA", "nccl transport requires --backend cuda");
    pg->owner = g_rt_reg_owner;
    int64_t deadline = dist_now_ms() + (int64_t)pg->timeout_ms;

    if (pg->is_nccl) {
        if (!rt_nccl_load(errbuf, errsz)) {
            strcpy(errcode, "ERR_DIST_NCCL");
            return false;
        }
        uint8_t local_caps = rt_dist_probe_local_ptx_caps(st, pg), group_caps = local_caps;
        ncclUniqueId uid = {{0}};
        bool ok = (world_size == 1)
            ? (g_nccl.ncclGetUniqueId(&uid) == ncclSuccess ||
               rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL", "ncclGetUniqueId failed"))
            : dist_bootstrap_exchange(pg, true, master_host, master_port, deadline, local_caps, &group_caps,
                                      &uid, sizeof(uid), NULL, 0, errcode, errbuf, errsz);
        if (ok && st && st->is_cuda && st->cu.loaded && st->cu.cuCtxSetCurrent && st->cu.ctx &&
            st->cu.cuCtxSetCurrent(st->cu.ctx) != CUDA_SUCCESS) {
            ok = rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "cuCtxSetCurrent failed before ncclCommInitRank");
        }
        if (ok) {
            pg->ptx_group_caps = group_caps;
            if (g_nccl.ncclCommInitRank(&pg->nccl_comm, world_size, uid, rank) != ncclSuccess) {
                ok = rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL", "ncclCommInitRank failed");
            } else if (!rt_nccl_preconnect(st, pg, errcode, errbuf, errsz)) {
                rt_nccl_abort_comm(pg);
                ok = false;
            }
        }
        if (!ok) {
            rt_dist_init_cleanup_bf16(st, pg);
            return false;
        }
        pg->active = true;
        return true;
    }

    /* TCP backend */
    if (world_size == 1) {
        pg->active = true;
        return true;
    }
    int my_ring_port = 0;
    int ring_listen_fd = dist_listen_tcp("127.0.0.1", 0, &my_ring_port, errbuf, errsz);
    if (ring_listen_fd < 0) {
        strcpy(errcode, "ERR_IO");
        return false;
    }
    int32_t ring_ports[RT_DIST_MAX_WORLD];
    memset(ring_ports, 0, sizeof(ring_ports));
    ring_ports[rank] = (int32_t)my_ring_port;
    if (!dist_bootstrap_exchange(pg, false, master_host, master_port, deadline, 0, NULL,
                                 ring_ports, (size_t)world_size * sizeof(int32_t), ring_ports, my_ring_port,
                                 errcode, errbuf, errsz)) {
        close(ring_listen_fd);
        return false;
    }

    /* Deadlock-free ring wiring for ANY W >= 2:
     * Rank 0 connects to 1 then accepts from W-1.
     * Ranks 1..W-1 accept from rank-1 then connect to (rank+1)%W. */
    int64_t rwire[4] = {0};
    int64_t rwp = (int64_t)rank | ((int64_t)world_size << 16) | ((int64_t)pg_id << 32);
    if (w8c_dist_ring_wire_plan(rwp, (const uint8_t *)ring_ports, (int64_t)((size_t)world_size * sizeof(int32_t)),
                                (uint8_t *)rwire, 32) != 0) {
        close(ring_listen_fd);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_AUTH", "invalid next_rank ring_port");
    }
    DistHello my_hello;
    (void)dist_as_hello_build((uint8_t *)&my_hello, (int64_t)sizeof(my_hello), (const uint8_t *)pg->auth_token, 128,
                              (int64_t)pg_id | ((int64_t)rank << 16) | ((int64_t)my_ring_port << 32), 0);
    bool wired = (rank == 0)
        ? (dist_ring_wire_peer(pg, true, (int)rwire[2], &my_hello, 0, deadline, errcode, errbuf, errsz) &&
           dist_ring_wire_peer(pg, false, ring_listen_fd, NULL, rwire[3], deadline, errcode, errbuf, errsz))
        : (dist_ring_wire_peer(pg, false, ring_listen_fd, NULL, rwire[3], deadline, errcode, errbuf, errsz) &&
           dist_ring_wire_peer(pg, true, (int)rwire[2], &my_hello, 0, deadline, errcode, errbuf, errsz));
    close(ring_listen_fd);
    if (!wired) {
        if (pg->send_fd >= 0) {
            close(pg->send_fd);
            pg->send_fd = -1;
        }
        if (pg->recv_fd >= 0) {
            close(pg->recv_fd);
            pg->recv_fd = -1;
        }
        return false;
    }
    dist_set_nodelay(pg->send_fd);
    dist_set_nodelay(pg->recv_fd);
    dist_set_nonblock(pg->send_fd, true);
    dist_set_nonblock(pg->recv_fd, true);
    pg->active = true;
    return true;
}

/* Tears down process group pg_id. Refused during a CUDA Graph capture like every dist op: the
 * caller drains the comm stream first, and ncclCommDestroy waits for device work. */
static bool rt_dist_destroy(RtState *st, int pg_id, char *errcode, char *errbuf, size_t errsz) {
    if (dist_reject_capture(st, errcode, errbuf, errsz)) return false;
    if (!rt_dist_group_live(pg_id)) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid or inactive pg_id %d", pg_id);
    char ec[64] = {0}, eb[256] = {0};
    (void)rt_p2p_ar_free_group(st, &g_dist_groups[pg_id], true, 0, ec, eb, sizeof(eb));
    rt_nccl_comm_free_group(st, &g_dist_groups[pg_id]);
    rt_dist_close_group(&g_dist_groups[pg_id]);
    rt_p2p_ar_clear_ctrl(pg_id);
    return true;
}

/* -------------------------------------------------------------------------
 * Collectives: ALLREDUCE, ALLGATHER, REDUCESCATTER, BROADCAST, BARRIER
 * ------------------------------------------------------------------------- */

/* Wave 7 host-reduced eager all-reduce (rt_dist_hostred.h): 0 = not taken, 1 = done, -1 = failed. */
static int rt_hr_allreduce(RtState *st, RtDistGroup *pg, DistPreflight *npf, RtSlot *in, RtSlot *out, int red_op,
                           char *errcode, char *errbuf, size_t errsz);

/* Shared TCP ring Reduce-Scatter phase (handles both low-precision FP32 accumulation and native dtypes). */
static bool dist_ring_rs_host(RtState *st, RtDistGroup *pg, uint8_t *buf, int64_t numel, RtDtype dt,
                              int red_op, int64_t deadline, const char *what,
                              char *errcode, char *errbuf, size_t errsz) {
    int W = pg->world_size, r = pg->rank;
    size_t es = rt_dtype_size(dt);
    bool is_lowp = (dt == DT_F16 || dt == DT_BF16);
    uint64_t bsz[2] = {0, 0};
    if (dist_as_ring_buf_sizes(numel, W, (int64_t)es, is_lowp ? 1 : 0, (uint8_t *)bsz, 16) != 0) {
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", "ring scratch size overflow");
    }
    uint8_t *work = is_lowp ? (uint8_t *)malloc(bsz[0] ? (size_t)bsz[0] : 1u) : buf;
    uint8_t *tmp = (uint8_t *)malloc(bsz[1] ? (size_t)bsz[1] : 1u);
    bool ok = (work && tmp);
    if (!ok) {
        rt_dist_abort_group(pg);
        rt_op_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", "ring scratch alloc failed");
    } else {
        RtDtype rdt = is_lowp ? DT_F32 : dt;
        size_t res = is_lowp ? sizeof(float) : es;
        if (is_lowp) dist_lowp_to_f32(buf, (float *)work, numel, dt);
        if (red_op == 1) dist_premul_mean_inplace(work, numel, rdt, W);
        for (int s = 0; ok && s < W - 1; ++s) {
            int64_t stp[4] = {0};
            (void)dist_as_ring_step(numel, (int64_t)r | ((int64_t)s << 16), W, (uint8_t *)stp, 32);
            ok = dist_ring_sr_checked(st, pg, work + (size_t)stp[0] * res, (size_t)stp[1] * res,
                                      tmp, (size_t)stp[3] * res, deadline, what, errcode, errbuf, errsz);
            if (ok) dist_reduce_inplace(work + (size_t)stp[2] * res, tmp, stp[3], rdt, red_op);
        }
        if (ok && is_lowp) {
            int64_t ms = dist_chunk_start(numel, r, W), me = dist_chunk_end(numel, r, W);
            dist_f32_to_lowp((const float *)work + ms, buf + (size_t)ms * es, me - ms, dt, 1);
        }
    }
    if (is_lowp) free(work);
    free(tmp);
    return ok;
}

/* Shared validation, preflight planning, and output-slot allocation for ALLREDUCE/REDUCESCATTER/BROADCAST. */
static bool dist_coll_prepare(RtState *st, int op_code, int pg_id, int64_t seq_num, int red_op_or_src,
                              uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                              RtDistGroup **pg_out, RtSlot **in_out, RtSlot **out_out, int *out_slot_out,
                              ncclDataType_t *ndt_out, W8cDistCollPlan *plan_out, DistPreflight *pf_out,
                              const char *what, char *errcode, char *errbuf, size_t errsz) {
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return false;
    if (op_code == 4 && (red_op_or_src < 0 || red_op_or_src >= pg->world_size)) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid src_rank %d", red_op_or_src);
    }
    RtSlot *in = rt_lookup_handle(st, in_h);
    if (!in) return rt_dist_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale input handle");
    *ndt_out = ncclFloat32;
    bool ndt_ok = !pg->is_nccl || rt_dtype_to_nccl(in->dtype, ndt_out);
    RtSlot *into = into_h ? rt_lookup_handle(st, into_h) : NULL;
    int64_t my_n = (op_code == 3)
        ? (dist_chunk_end(in->numel, pg->rank, pg->world_size) - dist_chunk_start(in->numel, pg->rank, pg->world_size))
        : in->numel;
    int64_t ofl = into ? (1 | (into->is_cuda ? 2 : 0) | (into->is_mmap ? 4 : 0) | (rt_slot_is_readonly(into) ? 8 : 0)) : 0;
    W8cDistCollReq req = {
        op_code, pg_id, seq_num, pg->world_size, pg->rank, pg->is_nccl ? (ndt_ok ? 1 : 2) : 0,
        (int64_t)in->dtype, in->numel, in->is_cuda ? 1 : 0, red_op_or_src,
        into_h ? 1 : 0, into ? (int64_t)into->dtype : 0, into ? into->numel : 0, ofl
    };
    int64_t rc = w8c_dist_coll_plan((const uint8_t *)&req, (int64_t)sizeof(req), my_n,
                                    (uint8_t *)plan_out, (int64_t)sizeof(*plan_out));
    if (rc != 0) {
        static const char *const cerrs[5] = {
            "invalid op or src_rank", "unsupported dtype", "stale into handle", "bad into handle", "invalid request"
        };
        const char *em = (rc <= -1 && rc >= -5) ? cerrs[-rc - 1] : "invalid request";
        return rt_dist_errf(errcode, errbuf, errsz, rc == -3 ? "ERR_STALE_HANDLE" : "ERR_INVALID_ARG", "%s: %s", what, em);
    }
    int out_slot = -1;
    RtSlot *out = into;
    if (into_h) {
        *out_h = into_h;
    } else {
        out_slot = rt_alloc_slot(st, in->dtype, plan_out->out_numel, out_h, errbuf, errsz);
        if (out_slot < 0) {
            strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
            return false;
        }
        out = &st->slots[out_slot];
    }
    memcpy(pf_out, &plan_out->pf_pg, sizeof(DistPreflight));
    *pg_out = pg;
    *in_out = in;
    *out_out = out;
    *out_slot_out = out_slot;
    return true;
}

/* Shared TCP collective host-staging setup (preflight + host buffer + optional slot_to_host copy). */
static uint8_t *dist_tcp_coll_stage(RtState *st, RtDistGroup *pg, const DistPreflight *pf, int64_t deadline,
                                    const RtSlot *in, size_t buf_bytes, bool copy_in, int out_slot,
                                    char *errcode, char *errbuf, size_t errsz) {
    if (!dist_preflight_ring(pg, pf, true, NULL, deadline, errcode, errbuf, errsz)) {
        rt_free_slot_idx(st, out_slot);
        if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
        return NULL;
    }
    uint8_t *buf = (uint8_t *)malloc(buf_bytes > 0 ? buf_bytes : 1u);
    if (!buf) {
        rt_dist_abort_group(pg);
        rt_free_slot_idx(st, out_slot);
        rt_op_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", "host alloc failed");
        return NULL;
    }
    if (copy_in && !dist_slot_to_host(st, in, buf, in->nbytes, errcode, errbuf, errsz)) {
        rt_dist_abort_group(pg);
        free(buf);
        rt_free_slot_idx(st, out_slot);
        if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
        return NULL;
    }
    return buf;
}

static bool dist_tcp_coll_finish(RtState *st, RtSlot *out, uint8_t *buf, const void *src, size_t nbytes,
                                 int out_slot, char *errcode, char *errbuf, size_t errsz) {
    bool ok = dist_host_to_slot(st, out, src, nbytes, errcode, errbuf, errsz);
    free(buf);
    if (!ok) {
        rt_free_slot_idx(st, out_slot);
        if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
    }
    return ok;
}

/* Shared NCCL collective execution (preflight + launch + bounded wait + out_slot cleanup on failure). */
static bool dist_nccl_exec_coll(RtState *st, RtDistGroup *pg, int op, const DistPreflight *pf, bool do_pf,
                                const void *sb, void *rb, size_t count, ncclDataType_t ndt, ncclRedOp_t nop,
                                int root, int out_slot, const char *what, char *errcode, char *errbuf, size_t errsz) {
    if (do_pf && !dist_nccl_preflight(st, pg, pf, true, NULL, errcode, errbuf, errsz)) {
        rt_free_slot_idx(st, out_slot);
        if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
        return false;
    }
    CUstream s = (st && st->is_cuda) ? st->cu.stream : NULL;
    ncclResult_t nr = ncclSuccess;
    if (op == 1) nr = g_nccl.ncclAllReduce(sb, rb, count, ndt, nop, pg->nccl_comm, s);
    else if (op == 2) nr = g_nccl.ncclAllGather(sb, rb, count, ndt, pg->nccl_comm, s);
    else if (op == 3) nr = g_nccl.ncclReduceScatter(sb, rb, count, ndt, nop, pg->nccl_comm, s);
    else if (op == 4) nr = g_nccl.ncclBroadcast(sb, rb, count, ndt, root, pg->nccl_comm, s);
    if (nr != ncclSuccess) {
        rt_nccl_abort_comm(pg);
        rt_free_slot_idx(st, out_slot);
        return rt_dist_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_DIST_NCCL",
                            "%s failed", what);
    }
    if (!dist_nccl_wait(st, pg, what, errcode, errbuf, errsz)) {
        rt_free_slot_idx(st, out_slot);
        return false;
    }
    return true;
}

static bool rt_dist_allreduce_into(RtState *st, int pg_id, int64_t seq_num, const char *op_str,
                                   uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (st && st->is_cuda && st->cu.is_capturing) {
        return rt_dist_graph_capture_allreduce(st, pg_id, seq_num, op_str, in_h, into_h, out_h, errcode, errbuf, errsz);
    }
    int red_op = op_str ? (int)dist_as_parse_redop((const uint8_t *)op_str, (int64_t)strlen(op_str), 1) : -1;
    RtDistGroup *pg = NULL;
    RtSlot *in = NULL, *out = NULL;
    int out_slot = -1;
    ncclDataType_t ndt = ncclFloat32;
    W8cDistCollPlan plan;
    DistPreflight pf;
    if (!dist_coll_prepare(st, 1, pg_id, seq_num, red_op, in_h, into_h, out_h,
                           &pg, &in, &out, &out_slot, &ndt, &plan, &pf, "DIST_ALLREDUCE", errcode, errbuf, errsz)) {
        return false;
    }

    if (pg->is_nccl) {
        ncclRedOp_t nop = (ncclRedOp_t)plan.nop;
        /* Wave 7: large f32 / bf16 sums on the opt-in host-reduced path (ALIEN_ML_DIST_HOSTRED_BYTES). */
        int hr = rt_hr_allreduce(st, pg, &pf, in, out, red_op, errcode, errbuf, errsz);
        if (hr != 0) {
            if (hr < 0) {
                rt_free_slot_idx(st, out_slot);
                if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
            }
            return hr > 0;
        }
        int fx = rt_fx_allreduce(st, pg, &pf, in, out, ndt, nop, errcode, errbuf, errsz);
        if (fx != 0) {
            if (fx < 0) rt_free_slot_idx(st, out_slot);
            return fx > 0;
        }
        const void *sb = in->is_cuda ? (const void *)(uintptr_t)in->dev_ptr : in->host_ptr;
        void *rb = out->is_cuda ? (void *)(uintptr_t)out->dev_ptr : out->host_ptr;
        return dist_nccl_exec_coll(st, pg, 1, &pf, true, sb, rb, (size_t)in->numel, ndt, nop, 0,
                                   out_slot, "ncclAllReduce", errcode, errbuf, errsz);
    }

    int64_t deadline = dist_now_ms() + (int64_t)pg->timeout_ms;
    uint8_t *buf = dist_tcp_coll_stage(st, pg, &pf, deadline, in, in->nbytes, true, out_slot, errcode, errbuf, errsz);
    if (!buf) return false;

    int W = pg->world_size, r = pg->rank;
    size_t es = (size_t)plan.es;
    if (W >= 2 && in->numel > 0) {
        if (!dist_ring_rs_host(st, pg, buf, in->numel, in->dtype, red_op, deadline,
                               "allreduce phase 1 failed", errcode, errbuf, errsz)) {
            free(buf);
            rt_free_slot_idx(st, out_slot);
            return false;
        }
        for (int s = 0; s < W - 1; ++s) {
            int64_t stp[4] = {0};
            (void)dist_as_ring_step(in->numel, (int64_t)r | ((int64_t)s << 16) | (INT64_C(1) << 32), W, (uint8_t *)stp, 32);
            if (!dist_ring_sr_checked(st, pg, buf + (size_t)stp[0] * es, (size_t)stp[1] * es,
                                      buf + (size_t)stp[2] * es, (size_t)stp[3] * es,
                                      deadline, "allreduce phase 2 failed", errcode, errbuf, errsz)) {
                free(buf);
                rt_free_slot_idx(st, out_slot);
                return false;
            }
        }
        if (red_op == 1 && (in->dtype == DT_I32 || in->dtype == DT_I64)) {
            dist_scale_mean_inplace(buf, in->numel, in->dtype, W);
        }
    }
    return dist_tcp_coll_finish(st, out, buf, buf, in->nbytes, out_slot, errcode, errbuf, errsz);
}

static inline bool rt_dist_allreduce(RtState *st, int pg_id, int64_t seq_num, const char *op_str,
                              uint64_t in_h, uint64_t *out_h,
                              char *errcode, char *errbuf, size_t errsz) {
    return rt_dist_allreduce_into(st, pg_id, seq_num, op_str, in_h, 0, out_h, errcode, errbuf, errsz);
}

static bool rt_dist_allgather_into(RtState *st, int pg_id, int64_t seq_num,
                                   uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (st && st->is_cuda && st->cu.is_capturing) {
        return rt_dist_graph_capture_allgather(st, pg_id, seq_num, in_h, into_h, out_h, errcode, errbuf, errsz);
    }
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return false;
    RtSlot *in = rt_lookup_handle(st, in_h);
    if (!in) return rt_dist_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale input handle");

    int W = pg->world_size, r = pg->rank;
    size_t es = rt_dtype_size(in->dtype);
    DistPreflight pf = { pg_id, 2, seq_num, in->numel, (int32_t)in->dtype, 0 };

    if (pg->is_nccl) {
        ncclDataType_t ndt;
        if (!rt_dtype_to_nccl(in->dtype, &ndt)) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "unsupported NCCL dtype");
        int64_t ag_numels[RT_DIST_MAX_WORLD];
        if (!dist_nccl_preflight(st, pg, &pf, false, ag_numels, errcode, errbuf, errsz)) {
            if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
            return false;
        }
        if (into_h) {
            int64_t total = dist_as_ag_check_even((const uint8_t *)ag_numels, (int64_t)((size_t)W * 8u), W, in->numel);
            if (total < 0) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "DIST_ALLGATHER into requires equal counts");
            RtSlot *out = rt_lookup_handle(st, into_h);
            if (!out || out->dtype != in->dtype || out->numel != total || !out->is_cuda || !in->is_cuda) {
                return rt_dist_errf(errcode, errbuf, errsz, out ? "ERR_INVALID_ARG" : "ERR_STALE_HANDLE",
                                    "bad DIST_ALLGATHER into handle");
            }
            if (!dist_nccl_exec_coll(st, pg, 2, &pf, false, (const void *)(uintptr_t)in->dev_ptr,
                                     (void *)(uintptr_t)out->dev_ptr, (size_t)in->numel, ndt, ncclSum, 0,
                                     -1, "ncclAllGather", errcode, errbuf, errsz)) return false;
            *out_h = into_h;
            return true;
        }
        return rt_nccl_allgather_counts(st, pg, in, ndt, ag_numels, out_h, errcode, errbuf, errsz);
    }

    int64_t deadline = dist_now_ms() + (int64_t)pg->timeout_ms;
    int64_t numels[RT_DIST_MAX_WORLD];
    memset(numels, 0, sizeof(numels));
    if (!dist_preflight_ring(pg, &pf, false, numels, deadline, errcode, errbuf, errsz)) return false;

    size_t ag_ol[2 * RT_DIST_MAX_WORLD];
    int64_t total_numel = dist_as_allgather_plan((const uint8_t *)numels, (int64_t)((size_t)W * 8u),
                                                 (uint8_t *)ag_ol, (int64_t)((size_t)W * 16u), (int64_t)W, (int64_t)es);
    if (total_numel < 0) {
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_OOM", "allgather size overflow");
    }
    const size_t *byte_offsets = ag_ol, *byte_lens = ag_ol + W;
    size_t total_bytes = (size_t)total_numel * es;

    int out_slot = rt_alloc_slot(st, in->dtype, total_numel, out_h, errbuf, errsz);
    if (out_slot < 0) {
        rt_dist_abort_group(pg);
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    RtSlot *out = &st->slots[out_slot];
    uint8_t *buf = (uint8_t *)malloc(total_bytes > 0 ? total_bytes : 1u);
    bool ok = (buf != NULL);
    if (!ok) {
        rt_dist_abort_group(pg);
        rt_op_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", "host alloc failed");
    } else if (!dist_slot_to_host(st, in, buf + byte_offsets[r], in->nbytes, errcode, errbuf, errsz)) {
        rt_dist_abort_group(pg);
        if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
        ok = false;
    }
    for (int s = 0; ok && s < W - 1; ++s) {
        int64_t stp[6] = {0};
        (void)w8c_dist_ag_ring_step((int64_t)r | ((int64_t)s << 16) | ((int64_t)W << 32),
                                    (const uint8_t *)byte_offsets, (int64_t)((size_t)W * 8u),
                                    (const uint8_t *)byte_lens, (int64_t)((size_t)W * 8u), (uint8_t *)stp, 48);
        ok = dist_ring_sr_checked(st, pg, buf + (size_t)stp[2], (size_t)stp[3],
                                  buf + (size_t)stp[4], (size_t)stp[5],
                                  deadline, "allgather ring step failed", errcode, errbuf, errsz);
    }
    if (!ok) {
        free(buf);
        rt_free_slot_idx(st, out_slot);
        return false;
    }
    return dist_tcp_coll_finish(st, out, buf, buf, total_bytes, out_slot, errcode, errbuf, errsz);
}

static inline bool rt_dist_allgather(RtState *st, int pg_id, int64_t seq_num,
                              uint64_t in_h, uint64_t *out_h,
                              char *errcode, char *errbuf, size_t errsz) {
    return rt_dist_allgather_into(st, pg_id, seq_num, in_h, 0, out_h, errcode, errbuf, errsz);
}

static bool rt_dist_reducescatter_into(RtState *st, int pg_id, int64_t seq_num, const char *op_str,
                                       uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                                       char *errcode, char *errbuf, size_t errsz) {
    if (st && st->is_cuda && st->cu.is_capturing) {
        return rt_dist_graph_capture_reducescatter(st, pg_id, seq_num, op_str, in_h, into_h, out_h, errcode, errbuf, errsz);
    }
    int red_op = op_str ? (int)dist_as_parse_redop((const uint8_t *)op_str, (int64_t)strlen(op_str), 0) : -1;
    RtDistGroup *pg = NULL;
    RtSlot *in = NULL, *out = NULL;
    int out_slot = -1;
    ncclDataType_t ndt = ncclFloat32;
    W8cDistCollPlan plan;
    DistPreflight pf;
    if (!dist_coll_prepare(st, 3, pg_id, seq_num, red_op, in_h, into_h, out_h,
                           &pg, &in, &out, &out_slot, &ndt, &plan, &pf, "DIST_REDUCESCATTER", errcode, errbuf, errsz)) {
        return false;
    }

    int W = pg->world_size, r = pg->rank;
    int64_t my_start = dist_chunk_start(in->numel, r, W), my_numel = plan.out_numel;
    size_t es = (size_t)plan.es;

    if (pg->is_nccl) {
        ncclRedOp_t nop = (ncclRedOp_t)plan.nop;
        /* Floor shards (S17): numel % W != 0 reduces onto [r*N/W, (r+1)*N/W) via grouped ncclReduce. */
        if (plan.need_uneven_rs) {
            if (!dist_nccl_preflight(st, pg, &pf, true, NULL, errcode, errbuf, errsz)) {
                rt_free_slot_idx(st, out_slot);
                if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
                return false;
            }
            if (!rt_nccl_reducescatter_uneven(st, pg, in, out, ndt, nop, errcode, errbuf, errsz)) {
                rt_free_slot_idx(st, out_slot);
                return false;
            }
            return true;
        }
        const void *sb = in->is_cuda ? (const void *)(uintptr_t)in->dev_ptr : in->host_ptr;
        void *rb = out->is_cuda ? (void *)(uintptr_t)out->dev_ptr : out->host_ptr;
        return dist_nccl_exec_coll(st, pg, 3, &pf, true, sb, rb, (size_t)my_numel, ndt, nop, 0,
                                   out_slot, "ncclReduceScatter", errcode, errbuf, errsz);
    }

    int64_t deadline = dist_now_ms() + (int64_t)pg->timeout_ms;
    uint8_t *buf = dist_tcp_coll_stage(st, pg, &pf, deadline, in, in->nbytes, true, out_slot, errcode, errbuf, errsz);
    if (!buf) return false;
    if (W >= 2 && in->numel > 0) {
        if (!dist_ring_rs_host(st, pg, buf, in->numel, in->dtype, red_op, deadline,
                               "reducescatter ring step failed", errcode, errbuf, errsz)) {
            free(buf);
            rt_free_slot_idx(st, out_slot);
            return false;
        }
        if (red_op == 1 && (in->dtype == DT_I32 || in->dtype == DT_I64)) {
            dist_scale_mean_inplace(buf + (size_t)my_start * es, my_numel, in->dtype, W);
        }
    }
    return dist_tcp_coll_finish(st, out, buf, buf + (size_t)my_start * es, (size_t)my_numel * es,
                                out_slot, errcode, errbuf, errsz);
}

static inline bool rt_dist_reducescatter(RtState *st, int pg_id, int64_t seq_num, const char *op_str,
                                  uint64_t in_h, uint64_t *out_h,
                                  char *errcode, char *errbuf, size_t errsz) {
    return rt_dist_reducescatter_into(st, pg_id, seq_num, op_str, in_h, 0, out_h, errcode, errbuf, errsz);
}

static bool rt_dist_broadcast_into(RtState *st, int pg_id, int64_t seq_num, int src_rank,
                                   uint64_t in_h, uint64_t into_h, uint64_t *out_h,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (st && st->is_cuda && st->cu.is_capturing) {
        return rt_dist_graph_capture_broadcast(st, pg_id, seq_num, src_rank, in_h, into_h, out_h, errcode, errbuf, errsz);
    }
    RtDistGroup *pg = NULL;
    RtSlot *in = NULL, *out = NULL;
    int out_slot = -1;
    ncclDataType_t ndt = ncclFloat32;
    W8cDistCollPlan plan;
    DistPreflight pf;
    if (!dist_coll_prepare(st, 4, pg_id, seq_num, src_rank, in_h, into_h, out_h,
                           &pg, &in, &out, &out_slot, &ndt, &plan, &pf, "DIST_BROADCAST", errcode, errbuf, errsz)) {
        return false;
    }

    if (pg->is_nccl) {
        const void *sb = in->is_cuda ? (const void *)(uintptr_t)in->dev_ptr : in->host_ptr;
        void *rb = out->is_cuda ? (void *)(uintptr_t)out->dev_ptr : out->host_ptr;
        return dist_nccl_exec_coll(st, pg, 4, &pf, true, sb, rb, (size_t)in->numel, ndt, ncclSum, src_rank,
                                   out_slot, "ncclBroadcast", errcode, errbuf, errsz);
    }

    int64_t deadline = dist_now_ms() + (int64_t)pg->timeout_ms;
    bool need_src = (pg->rank == src_rank || pg->world_size == 1);
    uint8_t *buf = dist_tcp_coll_stage(st, pg, &pf, deadline, in, in->nbytes, need_src, out_slot, errcode, errbuf, errsz);
    if (!buf) return false;
    int64_t brole = w8c_dist_bcast_role(pg->rank, src_rank, pg->world_size);
    if (brole != 0 && in->nbytes > 0) {
        bool timed_out = false;
        bool ok = true;
        if (brole == 1) {
            ok = dist_send_exact(pg->send_fd, buf, in->nbytes, deadline, &timed_out);
        } else {
            ok = dist_recv_exact(pg->recv_fd, buf, in->nbytes, deadline, &timed_out);
            if (ok && brole == 2) ok = dist_send_exact(pg->send_fd, buf, in->nbytes, deadline, &timed_out);
        }
        if (!ok) {
            rt_dist_abort_group(pg);
            free(buf);
            rt_free_slot_idx(st, out_slot);
            return rt_dist_errf(errcode, errbuf, errsz,
                                st->poisoned ? "ERR_SESSION_POISONED"
                                             : (timed_out ? "ERR_DIST_TIMEOUT" : "ERR_DIST_GROUP_ABORTED"),
                                "broadcast relay failed");
        }
    }
    return dist_tcp_coll_finish(st, out, buf, buf, in->nbytes, out_slot, errcode, errbuf, errsz);
}

static inline bool rt_dist_broadcast(RtState *st, int pg_id, int64_t seq_num, int src_rank,
                              uint64_t in_h, uint64_t *out_h,
                              char *errcode, char *errbuf, size_t errsz) {
    return rt_dist_broadcast_into(st, pg_id, seq_num, src_rank, in_h, 0, out_h, errcode, errbuf, errsz);
}

static bool rt_dist_barrier(RtState *st, int pg_id, int64_t seq_num,
                            char *errcode, char *errbuf, size_t errsz) {
    if (dist_reject_capture(st, errcode, errbuf, errsz)) return false;
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return false;
    if (pg->is_nccl) {
        /* The preflight all-gather completes only after every rank joined (schedule check). */
        DistPreflight npf = { pg_id, 5, seq_num, 0, 0, 0 };
        if (!dist_nccl_preflight(st, pg, &npf, true, NULL, errcode, errbuf, errsz)) {
            if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
            return false;
        }
        /* Then drain this rank's stream through one pooled NCCL op so a faulted stream is
         * reported by the barrier itself (a one-rank group has no preflight exchange). */
        uint64_t bh = 0;
        int bslot = rt_alloc_slot(st, DT_I32, 1, &bh, errbuf, errsz);
        if (bslot < 0) {
            rt_nccl_abort_comm(pg);
            strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
            return false;
        }
        RtSlot *bs = &st->slots[bslot];
        void *bbuf = bs->is_cuda ? (void *)(uintptr_t)bs->dev_ptr : bs->host_ptr;
        if (bs->is_cuda && st->cu.cuMemsetD32Async(bs->dev_ptr, 0u, 1, st->cu.stream) != CUDA_SUCCESS) {
            rt_free_slot_idx(st, bslot);
            rt_nccl_abort_comm(pg);
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_CUDA", "failed to zero CUDA barrier buffer");
        }
        bool bok = dist_nccl_exec_coll(st, pg, 1, NULL, false, bbuf, bbuf, 1, ncclInt32, ncclSum, 0,
                                       bslot, "NCCL barrier", errcode, errbuf, errsz);
        if (bok) rt_free_slot_idx(st, bslot);
        return bok;
    }
    int64_t deadline = dist_now_ms() + (int64_t)pg->timeout_ms;
    DistPreflight pf = { pg_id, 5, seq_num, 0, 0, 0 };
    return dist_preflight_ring(pg, &pf, true, NULL, deadline, errcode, errbuf, errsz);
}

/* Explicit-stream non-blocking NCCL launcher (used by rt_cuda_streams.h for async comm overlap). */
static bool rt_dist_nccl_launch_on_stream(RtDistGroup *pg, int kind, const void *sb, void *rb,
                                          size_t count, ncclDataType_t ndt, ncclRedOp_t nop,
                                          int root, CUstream stream,
                                          char *errcode, char *errbuf, size_t errsz) {
    ncclResult_t nr = ncclSuccess;
    if (kind == 1) nr = g_nccl.ncclAllReduce(sb, rb, count, ndt, nop, pg->nccl_comm, stream);
    else if (kind == 2) nr = g_nccl.ncclAllGather(sb, rb, count, ndt, pg->nccl_comm, stream);
    else if (kind == 3) nr = g_nccl.ncclReduceScatter(sb, rb, count, ndt, nop, pg->nccl_comm, stream);
    else if (kind == 4) nr = g_nccl.ncclBroadcast(sb, rb, count, ndt, root, pg->nccl_comm, stream);
    if (nr != ncclSuccess) {
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL", "async NCCL op %d failed: %d", kind, nr);
    }
    return true;
}

/* -------------------------------------------------------------------------
 * Quantized AllToAllv (QComms: bf16 / f16 / row-wise affine int8)
 * Compresses peer embedding splits before TCP transfer and dequantizes on
 * receive, cutting wire volume by 2x (bf16/f16) and ~3.5-4x (int8).
 * ------------------------------------------------------------------------- */

enum {
    RT_DIST_Q_F32 = 0,
    RT_DIST_Q_BF16 = 1,
    RT_DIST_Q_F16 = 2,
    RT_DIST_Q_INT8 = 3
};

static inline bool rt_dist_parse_qmode(const char *s, int *out_qmode) {
    if (!s) return false;
    int64_t r = dist_as_parse_qmode((const uint8_t *)s, (int64_t)strlen(s));
    if (r < 0) return false;
    *out_qmode = (int)r;
    return true;
}

static inline bool rt_dist_quant_split_bytes(int64_t nelem, int qmode, int64_t row_dim, size_t *out_bytes) {
    int64_t r = dist_as_quant_split_bytes(nelem, (int64_t)qmode, row_dim);
    if (r < 0) return false;
    *out_bytes = (size_t)r;
    return true;
}

static inline uint8_t rt_dist_quant_int8_f32_scalar(float v, float mn, float inv_scale) {
#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif
    float qf = (v - mn) * inv_scale + 0.5f;
    if (qf < 0.0f) qf = 0.0f;
    if (qf > 255.0f) qf = 255.0f;
    return (uint8_t)(int)qf;
}

/* Rejects NaN / +-Inf. The AVX-512 body tests exponent bits (rt_avx512_out_of_range): the previous
 * MINPS / MAXPS scan raised FE_INVALID on a quiet-NaN lane, so an FP-trapping daemon died with SIGFPE
 * where the scalar build returns false. Remaining tail uses trap-free bit-level w8c_dist_f32_all_finite. */
static bool rt_dist_check_finite_f32(const float *src, int64_t nelem) {
    if (nelem <= 0) return true;
    int64_t i = 0;
#if defined(__AVX512F__)
    for (; i + 16 <= nelem; i += 16) {
        if (rt_avx512_out_of_range(_mm512_loadu_ps(src + i), FLT_MAX) != 0) return false;
    }
#endif
    int64_t rem = nelem - i;
    if (rem > 0) {
        if ((uint64_t)rem > (uint64_t)INT64_MAX / 4u) return false;
        return w8c_dist_f32_all_finite((const uint8_t *)(src + i), rem * 4, rem) != 0;
    }
    return true;
}

static bool rt_dist_quant_pack_buf(const float *src, int64_t nelem, int qmode, int64_t row_dim, uint8_t *dst) {
    if (nelem <= 0) return true;
    if (qmode == RT_DIST_Q_BF16 || qmode == RT_DIST_Q_F16) {
        uint16_t *out16 = (uint16_t *)(void *)dst;
        int64_t i = 0;
#if defined(__AVX512F__)
        for (; i + 16 <= nelem; i += 16) {
            __m512 v = _mm512_loadu_ps(src + i);
            __m256i v16 = (qmode == RT_DIST_Q_BF16)
                ? rt_avx512_f32_to_bf16_rne(v)
                : _mm512_cvtps_ph(v, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
            _mm256_storeu_si256((__m256i *)(void *)(out16 + i), v16);
        }
#endif
        if (i < nelem) {
            int64_t rem = nelem - i;
            (void)cmn_as_f32_to_lowp_buf((const uint8_t *)(src + i), rem * 4, (uint8_t *)(out16 + i), rem * 2,
                                         rem, qmode == RT_DIST_Q_BF16 ? 1 : 0);
        }
        return true;
    }
    if (qmode == RT_DIST_Q_INT8) {
        int64_t nrows = nelem / row_dim;
        size_t row_bytes = (size_t)row_dim + 8u;
        for (int64_t r = 0; r < nrows; ++r) {
            const float *row = src + r * row_dim;
            float mn = row[0], mx = row[0];
            int64_t d = 0;
#if defined(__AVX512F__)
            if (row_dim >= 16) {
                /* Non-finite lanes are rejected on their bits before MINPS / MAXPS (which raise
                 * FE_INVALID on a quiet NaN), matching the scalar loop's isfinite-first order. */
                __m512 vmin = _mm512_loadu_ps(row);
                if (rt_avx512_out_of_range(vmin, FLT_MAX) != 0) return false;
                __m512 vmax = vmin;
                for (d = 16; d + 16 <= row_dim; d += 16) {
                    __m512 v = _mm512_loadu_ps(row + d);
                    if (rt_avx512_out_of_range(v, FLT_MAX) != 0) return false;
                    vmin = _mm512_min_ps(vmin, v);
                    vmax = _mm512_max_ps(vmax, v);
                }
                mn = _mm512_reduce_min_ps(vmin);
                mx = _mm512_reduce_max_ps(vmax);
            }
#endif
            for (; d < row_dim; ++d) {
                float v = row[d];
                if (!isfinite(v)) return false;
                if (v < mn) mn = v;
                if (v > mx) mx = v;
            }
            if (!isfinite(mn) || !isfinite(mx)) return false;
            if (mn == 0.0f) mn = 0.0f;
            double range = (double)mx - (double)mn;
            double scale_d = (range > 0.0) ? (range / 255.0) : 0.0;
            float scale_f = rt_tbe_quant_stored_scale(scale_d, 255.0, mn, mx);
            uint8_t *dst_row = dst + (size_t)r * row_bytes;
            memcpy(dst_row, &scale_f, 4);
            memcpy(dst_row + 4, &mn, 4);
            uint8_t *qrow = dst_row + 8;
            if (scale_f == 0.0f) {
                memset(qrow, 0, (size_t)row_dim);
            } else if (scale_f > 1e-30f && range < 1e30) {
                /* Identical non-FMA f32 formula in AVX-512 body and scalar tail
                 * (and non-AVX-512 hosts) for cross-ISA bit-exact wire bytes. */
                float inv_scale = (float)(1.0 / scale_d);
                int64_t qd = 0;
#if defined(__AVX512F__)
                if (row_dim >= 16) {
                    __m512 vmn = _mm512_set1_ps(mn);
                    __m512 vinv = _mm512_set1_ps(inv_scale);
                    __m512 vzero = _mm512_setzero_ps();
                    __m512 v255 = _mm512_set1_ps(255.0f);
                    __m512 vhalf = _mm512_set1_ps(0.5f);
                    for (; qd + 16 <= row_dim; qd += 16) {
                        __m512 v = _mm512_loadu_ps(row + qd);
                        __m512 qf = _mm512_add_ps(_mm512_mul_ps(_mm512_sub_ps(v, vmn), vinv), vhalf);
                        qf = _mm512_min_ps(_mm512_max_ps(qf, vzero), v255);
                        __m512i qi = _mm512_cvttps_epi32(qf);
                        _mm_storeu_si128((__m128i *)(void *)(qrow + qd), _mm512_cvtusepi32_epi8(qi));
                    }
                }
#endif
                for (; qd < row_dim; ++qd) {
                    qrow[qd] = rt_dist_quant_int8_f32_scalar(row[qd], mn, inv_scale);
                }
            } else {
                for (int64_t qd = 0; qd < row_dim; ++qd) {
                    qrow[qd] = rt_tbe_quant_scalar(row[qd], mn, scale_d, 255.0);
                }
            }
        }
        return true;
    }
    return false;
}

static void rt_dist_quant_unpack_buf(const uint8_t *src, int64_t nelem, int qmode, int64_t row_dim, float *dst) {
#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif
    if (nelem <= 0) return;
    if (qmode == RT_DIST_Q_BF16 || qmode == RT_DIST_Q_F16) {
        const uint16_t *in16 = (const uint16_t *)(const void *)src;
        int64_t i = 0;
#if defined(__AVX512F__)
        for (; i + 16 <= nelem; i += 16) {
            __m512 v = (qmode == RT_DIST_Q_BF16)
                ? rt_avx512_load_bf16_as_f32(in16 + i)
                : rt_avx512_load_f16_as_f32(in16 + i);
            _mm512_storeu_ps(dst + i, v);
        }
#endif
        if (i < nelem) {
            int64_t rem = nelem - i;
            (void)cmn_as_lowp_to_f32_buf((const uint8_t *)(in16 + i), rem * 2, (uint8_t *)(dst + i), rem * 4,
                                         rem, qmode == RT_DIST_Q_BF16 ? 1 : 0);
        }
        return;
    }
    if (qmode == RT_DIST_Q_INT8) {
        int64_t nrows = nelem / row_dim;
        size_t row_bytes = (size_t)row_dim + 8u;
        for (int64_t r = 0; r < nrows; ++r) {
            const uint8_t *src_row = src + (size_t)r * row_bytes;
            float scale = 0.0f, bias = 0.0f;
            memcpy(&scale, src_row, 4);
            memcpy(&bias, src_row + 4, 4);
            const uint8_t *qrow = src_row + 8;
            float *out_row = dst + r * row_dim;
            int64_t d = 0;
            /* Shared TBE guard: |255 * scale| in double, quiet islessequal (an ordered `<=` raised
             * FE_INVALID on a quiet-NaN wire scale and killed an FP-trapping daemon with SIGFPE). */
            if (rt_tbe_quant_row_wide(8, scale)) {
                double sd = (double)scale, bd = (double)bias;
                for (; d < row_dim; ++d) {
                    out_row[d] = (float)((double)qrow[d] * sd + bd);
                }
            } else {
#if defined(__AVX512F__)
                __m512 vs = _mm512_set1_ps(scale);
                __m512 vb = _mm512_set1_ps(bias);
                for (; d + 16 <= row_dim; d += 16) {
                    __m128i raw = _mm_loadu_si128((const __m128i *)(const void *)(qrow + d));
                    __m512 qf = _mm512_cvtepi32_ps(_mm512_cvtepu8_epi32(raw));
                    _mm512_storeu_ps(out_row + d, _mm512_add_ps(_mm512_mul_ps(qf, vs), vb));
                }
#endif
                for (; d < row_dim; ++d) {
                    out_row[d] = (float)qrow[d] * scale + bias;
                }
            }
        }
    }
}

/* Shared W-1 step TCP ring packet relay for both raw all_to_all_v (qmode < 0) and QComms (qmode >= 0).
 * Consumes *io_cur_pkt on all exit paths (frees on completion or error). */
static bool dist_a2av_ring_relay(RtDistGroup *pg, const DistA2avCtx *ctx, int qmode, int64_t row_dim,
                                 size_t es, size_t hdr_bytes, const int64_t *recv_splits, const int64_t *recv_off,
                                 uint8_t *rbuf, uint8_t **io_cur_pkt, size_t cur_len, int64_t deadline,
                                 const char *tag, char *errcode, char *errbuf, size_t errsz) {
    int W = pg->world_size, r = pg->rank;
    uint8_t *cur_pkt = *io_cur_pkt;
    *io_cur_pkt = NULL;
    for (int step = 0; step < W - 1; ++step) {
        uint64_t slen64 = (uint64_t)cur_len, rlen64 = 0;
        if (!dist_ring_sr_checked(NULL, pg, &slen64, sizeof(slen64), &rlen64, sizeof(rlen64),
                                  deadline, "all_to_all_v length relay failed", errcode, errbuf, errsz)) {
            free(cur_pkt);
            return false;
        }
        /* Since row_dim >= 3 for int8, (row_dim + 8) < 4 * row_dim and bf16/f16
         * is 0.5x f32, so every valid payload is strictly bounded by RT_MAX_SLOT_BYTES. */
        int64_t src64 = w8c_dist_a2av_relay_step((int64_t)r | ((int64_t)step << 16) | ((int64_t)W << 32),
                                                 (int64_t)rlen64, (int64_t)hdr_bytes, (int64_t)RT_MAX_SLOT_BYTES);
        if (src64 < 0) {
            free(cur_pkt);
            rt_dist_abort_group(pg);
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_GROUP_ABORTED", "%s corrupt packet length", tag);
        }
        uint8_t *next_pkt = (uint8_t *)malloc((size_t)(rlen64 > 0 ? rlen64 : 1u));
        if (!next_pkt) {
            free(cur_pkt);
            rt_dist_abort_group(pg);
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_OOM", "%s recv packet alloc failed", tag);
        }
        if (!dist_ring_sr_checked(NULL, pg, cur_pkt, cur_len, next_pkt, (size_t)rlen64,
                                  deadline, "all_to_all_v payload relay failed", errcode, errbuf, errsz)) {
            free(next_pkt);
            free(cur_pkt);
            return false;
        }
        free(cur_pkt);
        cur_pkt = next_pkt;
        cur_len = (size_t)rlen64;

        int src = (int)src64;
        int64_t pob = dist_as_a2av_peer_verify((const uint8_t *)ctx, (int64_t)sizeof(*ctx),
                                               cur_pkt, (int64_t)hdr_bytes, recv_splits[src],
                                               (int64_t)(cur_len - hdr_bytes));
        if (pob < 0) {
            free(cur_pkt);
            rt_dist_abort_group(pg);
            return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_MISMATCH",
                                "%s split mismatch from rank %d", tag, src);
        }
        if (recv_splits[src] > 0) {
            if (qmode >= 0) {
                rt_dist_quant_unpack_buf(cur_pkt + hdr_bytes + (size_t)pob, recv_splits[src], qmode, row_dim,
                                         (float *)(void *)rbuf + recv_off[src]);
            } else {
                memcpy(rbuf + (size_t)recv_off[src] * es, cur_pkt + hdr_bytes + (size_t)pob,
                       (size_t)recv_splits[src] * es);
            }
        }
    }
    free(cur_pkt);
    return true;
}

/* Unified core for variable-split AllToAllv (qmode < 0) and QComms (qmode >= 0). */
static bool dist_a2av_core(RtState *st, int pg_id, int64_t seq_num, uint64_t in_h,
                           int qmode, int64_t row_dim, int n_splits,
                           const int64_t *send_splits, const int64_t *recv_splits,
                           uint64_t *out_h, uint64_t *out_wire_bytes,
                           char *errcode, char *errbuf, size_t errsz) {
    if (out_wire_bytes) *out_wire_bytes = 0;
    if (dist_reject_capture(st, errcode, errbuf, errsz)) return false;
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return false;
    RtSlot *in = rt_lookup_handle(st, in_h);
    if (!in) return rt_dist_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "invalid input handle");
    int W = pg->world_size, r = pg->rank;
    const bool f32_quant = (qmode == RT_DIST_Q_F32);
    if (f32_quant) qmode = -1;
    const bool is_q = (qmode >= 0);
    const char *tag = is_q ? "all_to_all_v_quant" : "all_to_all_v";
    ncclDataType_t ndt = ncclFloat32;
    bool has_p2p = !is_q && rt_dtype_to_nccl(in->dtype, &ndt) && g_nccl.ncclGroupStart &&
                   g_nccl.ncclGroupEnd && g_nccl.ncclSend && g_nccl.ncclRecv;
    W8cDistA2avReq req = { W, r, n_splits, (int64_t)in->dtype, in->numel, pg->is_nccl ? 1 : 0, has_p2p ? 1 : 0, qmode, row_dim };
    int64_t pout[3] = {0};
    int64_t pr0 = (!send_splits || !recv_splits)
        ? -1
        : w8c_dist_a2av_precheck((const uint8_t *)&req, (int64_t)sizeof(req), is_q ? 0 : (int64_t)in->nbytes, (uint8_t *)pout, 24);
    if (pr0 == -1) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid %s world/splits", tag);
    if (pr0 == -2) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG",
                            pg->is_nccl ? "%s is supported on TCP process groups" : "unsupported dtype for %s", tag);
    }
    if (pr0 == -3) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "int8 %s requires row_dim >= 3", tag);
    if (pr0 != 0 && pr0 != -5) return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s packet size overflow", tag);

    int64_t sp_pair[2 * RT_DIST_MAX_WORLD], offs[3 * RT_DIST_MAX_WORLD];
    memcpy(sp_pair, send_splits, (size_t)W * sizeof(int64_t));
    memcpy(sp_pair + W, recv_splits, (size_t)W * sizeof(int64_t));
    size_t es = (pr0 == 0) ? (size_t)pout[0] : rt_dtype_size(in->dtype);
    DistA2avCtx ctx = { W, r, (int64_t)es, in->numel, qmode, row_dim, 0, 0 };
    int64_t prc = dist_as_a2av_plan((uint8_t *)&ctx, (int64_t)sizeof(ctx),
                                    (const uint8_t *)sp_pair, (int64_t)((size_t)W * 16u),
                                    (uint8_t *)offs, (int64_t)((size_t)W * (is_q ? 24u : 16u)));
    if (prc != 0) {
        static const char *const perrs[6] = {
            "negative split", "splits not divisible by row_dim", "split sum overflow",
            "send_splits sum != input numel", "self send_split != self recv_split", "wire payload overflow"
        };
        const char *em = (prc <= -1 && prc >= -6) ? perrs[-prc - 1] : "plan error";
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s: %s", tag, em);
    }
    if (pr0 == -5) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL",
                            "NCCL P2P symbols or dtype unavailable for %s", tag);
    }
    const int64_t *send_off = offs, *recv_off = offs + W, *wire_splits = offs + 2 * W;
    size_t wire_pay = is_q ? (size_t)ctx.out_wire_bytes : in->nbytes;
    if (is_q && w8c_dist_a2av_precheck((const uint8_t *)&req, (int64_t)sizeof(req), (int64_t)wire_pay, (uint8_t *)pout, 24) != 0) {
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s packet size overflow", tag);
    }
    size_t hdr_bytes = (size_t)pout[1], cur_len = (size_t)pout[2];

    if (!is_q && pg->is_nccl) {
        int out_slot = rt_alloc_slot_ex(st, in->dtype, ctx.out_recv_tot, false, out_h, errbuf, errsz);
        if (out_slot < 0) {
            strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
            return false;
        }
        RtSlot *out = &st->slots[out_slot];
        DistPreflight npf = { pg_id, 6, seq_num, 0, (int32_t)in->dtype, 0 };
        if (!dist_nccl_preflight(st, pg, &npf, false, NULL, errcode, errbuf, errsz)) {
            rt_free_slot_idx(st, out_slot);
            *out_h = 0;
            if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
            return false;
        }
        W8cDistNcclOp ops[2 * RT_DIST_MAX_WORLD];
        int64_t nops = w8c_dist_a2av_nccl_ops(W, (int64_t)es, (const uint8_t *)sp_pair, (int64_t)((size_t)W * 16u),
                                              (const uint8_t *)offs, (int64_t)((size_t)W * 16u),
                                              (uint8_t *)ops, (int64_t)sizeof(ops));
        const uint8_t *sb = in->is_cuda ? (const uint8_t *)(uintptr_t)in->dev_ptr : (const uint8_t *)in->host_ptr;
        uint8_t *rb = out->is_cuda ? (uint8_t *)(uintptr_t)out->dev_ptr : (uint8_t *)out->host_ptr;
        CUstream stream = (st && st->is_cuda) ? st->cu.stream : NULL;
        ncclResult_t nr = (nops < 0) ? (ncclResult_t)4 : g_nccl.ncclGroupStart();
        if (nr == ncclSuccess) {
            ncclResult_t fe = ncclSuccess;
            for (int64_t i = 0; i < nops && fe == ncclSuccess; ++i) {
                fe = ops[i].is_recv
                    ? g_nccl.ncclRecv(rb + (size_t)ops[i].byte_off, (size_t)ops[i].count, ndt, (int)ops[i].peer, pg->nccl_comm, stream)
                    : g_nccl.ncclSend(sb + (size_t)ops[i].byte_off, (size_t)ops[i].count, ndt, (int)ops[i].peer, pg->nccl_comm, stream);
            }
            ncclResult_t ee = g_nccl.ncclGroupEnd();
            nr = (fe != ncclSuccess) ? fe : ee;
        }
        if (nr != ncclSuccess) {
            rt_nccl_abort_comm(pg);
            rt_free_slot_idx(st, out_slot);
            *out_h = 0;
            return rt_dist_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_DIST_NCCL", "NCCL all_to_all_v failed");
        }
        if (!dist_nccl_wait(st, pg, "NCCL all_to_all_v", errcode, errbuf, errsz)) {
            rt_free_slot_idx(st, out_slot);
            *out_h = 0;
            return false;
        }
        if (out_wire_bytes && f32_quant) {
            *out_wire_bytes = (uint64_t)dist_as_peer_wire_bytes((const uint8_t *)send_splits, (int64_t)((size_t)W * 8u), W, r, (int64_t)es);
        }
        return true;
    }

    /* TCP path (shared by raw all_to_all_v and QComms): stage CUDA input, pack packet, preflight, relay, unstage. */
    uint8_t *send_stage = NULL, *recv_stage = NULL, *cur_pkt = NULL;
    int out_slot = -1;
    bool ok = false;
    size_t send_bytes = in->nbytes;
    if (in->is_cuda) send_stage = (uint8_t *)malloc(send_bytes ? send_bytes : 1u);
    const uint8_t *sbuf = in->is_cuda ? send_stage : in->host_ptr;
    if (!sbuf) {
        if (!is_q) rt_dist_abort_group(pg);
        rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "%s send stage OOM", tag);
        goto fail;
    }
    if (in->is_cuda && !dist_slot_to_host(st, in, send_stage, send_bytes, errcode, errbuf, errsz)) {
        /* Raw TCP all_to_all_v must abort the group on CUDA staging failure so peers never hang. */
        if (!is_q) rt_dist_abort_group(pg);
        goto fail;
    }
    bool local_finite_ok = (!is_q || qmode != RT_DIST_Q_INT8 || send_splits[r] <= 0 ||
                            rt_dist_check_finite_f32((const float *)(const void *)sbuf + send_off[r], send_splits[r]));
    if (W >= 2 && local_finite_ok) {
        cur_pkt = (uint8_t *)malloc(cur_len > 0 ? cur_len : 1u);
        if (!cur_pkt) {
            if (!is_q) rt_dist_abort_group(pg);
            rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "%s packet OOM", tag);
            goto fail;
        }
        memcpy(cur_pkt, is_q ? wire_splits : send_splits, hdr_bytes);
        if (!is_q) {
            if (send_bytes > 0) memcpy(cur_pkt + hdr_bytes, sbuf, send_bytes);
        } else {
            size_t woff = hdr_bytes;
            for (int p = 0; p < W; ++p) {
                if (wire_splits[p] <= 0) continue;
                size_t sb = 0;
                (void)rt_dist_quant_split_bytes(wire_splits[p], qmode, row_dim, &sb);
                if (!rt_dist_quant_pack_buf((const float *)(const void *)sbuf + send_off[p], wire_splits[p],
                                            qmode, row_dim, cur_pkt + woff)) {
                    local_finite_ok = false;
                    free(cur_pkt);
                    cur_pkt = NULL;
                    break;
                }
                woff += sb;
            }
        }
    }
    out_slot = rt_alloc_slot_ex(st, is_q ? DT_F32 : in->dtype, ctx.out_recv_tot, false, out_h, errbuf, errsz);
    if (out_slot < 0) {
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        goto fail;
    }
    RtSlot *out = &st->slots[out_slot];
    int64_t deadline = dist_now_ms() + (int64_t)pg->timeout_ms;
    DistPreflight pf = { pg_id, is_q ? 8 : 6, seq_num, is_q ? (local_finite_ok ? row_dim : -row_dim) : 0,
                         (int32_t)in->dtype, is_q ? (int32_t)qmode : 0 };
    bool any_data_err = false;
    if (!dist_preflight_ring_ex(pg, &pf, false, NULL, is_q ? row_dim : 0, is_q ? &any_data_err : NULL,
                                deadline, errcode, errbuf, errsz) || any_data_err) {
        if (any_data_err) {
            rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG",
                       local_finite_ok ? "%s peer non-finite value in int8 input" : "%s non-finite value in int8 input", tag);
        } else if (st->poisoned) {
            strcpy(errcode, "ERR_SESSION_POISONED");
        }
        goto fail;
    }
    if (out->is_cuda) recv_stage = (uint8_t *)malloc(out->nbytes ? out->nbytes : 1u);
    uint8_t *rbuf = out->is_cuda ? recv_stage : out->host_ptr;
    if (!rbuf) {
        rt_dist_abort_group(pg);
        rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "%s recv stage OOM", tag);
        goto fail;
    }
    /* Copy self slice directly with zero quantization loss and zero wire traffic. */
    if (send_splits[r] > 0) memcpy(rbuf + (size_t)recv_off[r] * es, sbuf + (size_t)send_off[r] * es, (size_t)send_splits[r] * es);
    ok = (W < 2) || dist_a2av_ring_relay(pg, &ctx, qmode, row_dim, es, hdr_bytes, recv_splits, recv_off,
                                         rbuf, &cur_pkt, cur_len, deadline, tag, errcode, errbuf, errsz);
    if (ok && out->is_cuda && !dist_host_to_slot(st, out, recv_stage, out->nbytes, errcode, errbuf, errsz)) {
        rt_dist_abort_group(pg);
        ok = false;
    }
fail:
    free(cur_pkt);
    free(send_stage);
    free(recv_stage);
    if (!ok) {
        if (out_slot >= 0) {
            rt_free_slot_idx(st, out_slot);
            *out_h = 0;
        }
        return false;
    }
    if (out_wire_bytes) {
        *out_wire_bytes = f32_quant
            ? (uint64_t)dist_as_peer_wire_bytes((const uint8_t *)send_splits, (int64_t)((size_t)W * 8u), W, r, (int64_t)es)
            : (uint64_t)wire_pay;
    }
    return true;
}

static bool rt_dist_all_to_all_v(RtState *st, int pg_id, int64_t seq_num, uint64_t in_h, int n_splits,
                                 const int64_t *send_splits, const int64_t *recv_splits,
                                 uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return dist_a2av_core(st, pg_id, seq_num, in_h, -1, 0, n_splits, send_splits, recv_splits,
                          out_h, NULL, errcode, errbuf, errsz);
}

/* Equal-split AllToAll (divides numel evenly across W ranks). */
static bool rt_dist_all_to_all(RtState *st, int pg_id, int64_t seq_num, uint64_t in_h,
                               uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (dist_reject_capture(st, errcode, errbuf, errsz)) return false;
    RtDistGroup *pg = rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return false;
    RtSlot *in = rt_lookup_handle(st, in_h);
    if (!in) return rt_dist_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "invalid input handle");
    int W = pg->world_size;
    int64_t splits[RT_DIST_MAX_WORLD];
    if (dist_as_a2a_equal_splits(in->numel, (int64_t)W, (uint8_t *)splits, (int64_t)sizeof(splits)) < 0)
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "all_to_all requires input numel divisible by world_size");
    return rt_dist_all_to_all_v(st, pg_id, seq_num, in_h, W, splits, splits, out_h, errcode, errbuf, errsz);
}

static bool rt_dist_all_to_all_v_quant(RtState *st, int pg_id, int64_t seq_num,
                                       uint64_t in_h, int qmode, int64_t row_dim,
                                       int n_splits, const int64_t *send_splits, const int64_t *recv_splits,
                                       uint64_t *out_h, uint64_t *out_wire_bytes,
                                       char *errcode, char *errbuf, size_t errsz) {
    return dist_a2av_core(st, pg_id, seq_num, in_h, qmode, row_dim, n_splits, send_splits, recv_splits,
                          out_h, out_wire_bytes, errcode, errbuf, errsz);
}

#include "rt_nccl_p2p.h"

#endif /* ALIEN_ML_RT_DIST_H */
