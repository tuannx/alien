#ifndef ALIEN_ML_RT_DIST_ONESHOT_H
#define ALIEN_ML_RT_DIST_ONESHOT_H

/* rt_dist_oneshot.h -- one-shot small-message all-reduce inside CUDA Graphs (persist-dist C4, c4-oneshot).
 *
 * C3's graph-captured verified DIST_ALLREDUCEs replay at the NCCL SHM device floor (18-29 us at 4 B-16 KiB on
 * this 4x A100 PCIe box). A one-shot kernel (every rank publishes its payload, one bounded flag barrier, every
 * rank reduces all W payloads in rank order) replays faster below 64 KiB (out-of-daemon numbers in
 * docs/ML-GUIDE.md "One-Shot Small-Message Allreduce in Graphs"). This file productionizes it as an automatic,
 * thresholded fast path for graph-captured all-reduces of at most ALIEN_ML_DIST_ONESHOT_BYTES (default 65536;
 * 0 disables): f32 / bf16, sum (f32 accumulation, one final rounding) and max, in or out of place. Everything
 * else (mean, other dtypes, larger tensors, eager collectives) stays on NCCL. Device side: rt_dist_oneshot_ptx.h.
 *
 * Transports (ALIEN_ML_DIST_ONESHOT_TRANSPORT=auto|host|p2p|multimem, default auto):
 *  - multimem: NVSwitch-5 hardware multicast (cuMulticastCreate + PTX 8.x multimem.ld_reduce / multimem.red,
 *    Blackwell cc >= 10, default 512 KiB; falling back to p2p or host clamps back to 64 KiB).
 *  - host: one POSIX shm segment per group (created by rank 0, opened by name by every rank, registered
 *    DEVICEMAP|PORTABLE, unlinked once every rank reported its mapping), both write target and read region.
 *  - p2p: push model over CUDA IPC: every rank's region lives in its own device memory, peers write into it
 *    (posted writes) and every rank polls only its own flags. Measured safe after peer death:
 *    the driver keeps an exported allocation alive while it is imported (a SIGKILLed exporter's buffer stays
 *    writable by the importer, no Xid, a fresh process allocating on that GPU sees none of the writes).
 *  - auto = multimem when supported on Blackwell NVSwitch, then p2p (on NVLink Blackwell) or host (PCIe).
 *
 * Negotiation (agreed, never a local decision). Every exchange header (RtFxHdr, outside the device gate) carries
 * this rank's byte threshold (os_bytes), transport capability mask (os_tmask) and host identity (os_host = FNV of
 * boot_id + hostname). rt_fx_exchange folds them into pg->fx_os_bytes (minimum; 0 if any host id differs) and
 * pg->fx_os_tmask (intersection), identically on every rank. At the end of a verified exchange that left
 * fx_graph_ok == 1, fx_os_bytes > 0 and fx_os_tmask != 0 on a group whose channel was never set up, every rank
 * runs rt_os_setup inside that same RPC (never during a capture): (1) a bounded NCCL all-gather of a 256 B
 * record (shm name / IPC handle) on the session stream, (2) open the peers' buffers, (3) a second all-gather of
 * the per-rank success bits. The channel becomes ready only if every rank succeeded, identically everywhere;
 * otherwise every rank cleans up and the group stays on NCCL graphs (reason in INFO / DIST_PG_INFO). A setup
 * failure never fails the user's collective (an exchange timeout aborts the communicator like any NCCL op, so
 * the next collective reports it).
 *
 * Capture (rt_dg_enqueue_allreduce in rt_dist_graph.h). A collective takes the one-shot kernel iff the channel is
 * ready, bytes <= the agreed threshold, dtype f32/bf16 and op sum/max: all functions of agreed state and of the
 * verified record. The kind (0 NCCL, 1 one-shot) is folded into the capture hash, so a divergence fails at
 * CGRAPH_END before any kernel runs. The block count is a pure function of (bytes, transport), identical on every
 * rank (block b waits for every rank's block b).
 *
 * Bounds. Every spin polls the host abort word, the channel poison word and a %globaltimer deadline of the group
 * timeout + 1 s (ALIEN_ML_NCCL_LAUNCH_WAIT_MS for timeout 0). rt_dist_graph_wait polls the error word on every
 * check (and after the stream completes); on host expiry it raises the abort word BEFORE aborting the communicator
 * so the remaining one-shot kernels exit in microseconds (drain time in INFO dist_oneshot_drain_us). A channel
 * error poisons the channel for good: the group is aborted and must be destroyed and re-created.
 *
 * Teardown (rt_dist_close_group -> rt_os_close): the abort word is raised, then the buffers are released only when
 * the session stream and every comm lane are idle and the session is not poisoned (cuMemFree / unregister /
 * IPC close can synchronize the device); otherwise the channel is parked and reaped later (leaked at shutdown
 * if never idle). Zero /dev/shm residue: the segment name is unlinked at the end of setup. */

#include "rt_dist_oneshot_ptx.h"
#include "rt_dist_twoshot_ptx.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stddef.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/un.h>

#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_dist_oneshot_mm_ptx.h"
#endif

#define RT_TS_DEFAULT_BYTES 0u
#define RT_OS_DEFAULT_BYTES 65536u
#define RT_OS_MULTIMEM_DEFAULT_BYTES 524288u
#define RT_OS_LIMIT_BYTES (1u << 20)
#define RT_OS_MAX_WORLD 8
#define RT_OS_T_HOST 1u
#define RT_OS_T_P2P 2u
#define RT_OS_T_MULTIMEM 4u
#define RT_OS_REC 256u
#define RT_OS_MAGIC 0x3153534fu /* "OSS1" */
#define RT_OS_MAX_PARKED 16
#define RT_OS_HCTL_BYTES 4096u
#define RT_OS_HCTL_SEND 256u
#define RT_OS_HCTL_RECV 512u

enum { RT_OS_NONE = 0, RT_OS_READY = 1, RT_OS_FAILED = 2 };

typedef struct {
    int64_t enabled, is_nccl, w, env_bytes, env_bytes_exp, env_mask, ovr_active, req_bytes, req_mask, pad0;
} RtOsCfgIn;
_Static_assert(sizeof(RtOsCfgIn) == 80 && offsetof(RtOsCfgIn, req_mask) == 64, "RtOsCfgIn layout");
typedef struct {
    int64_t req_bytes, req_mask, ts_mod_ok, w, ts_ovr_active, ts_req_bytes, ts_env_set, ts_env_bytes;
} RtOsTwoIn;
_Static_assert(sizeof(RtOsTwoIn) == 64 && offsetof(RtOsTwoIn, ts_env_bytes) == 56, "RtOsTwoIn layout");
typedef struct {
    int64_t mm_disabled, mm_syms_ok, maj, mc, vmm, sms, h_posix, h_fab, env_bytes_exp, env_mask, env_bytes;
} RtOsMmProbeIn;
_Static_assert(sizeof(RtOsMmProbeIn) == 88 && offsetof(RtOsMmProbeIn, env_bytes) == 80, "RtOsMmProbeIn layout");
typedef struct {
    int64_t mm_avail, mm_has_posix, mm_has_fabric, out_env_mask, out_env_bytes;
} RtOsMmProbeOut;
_Static_assert(sizeof(RtOsMmProbeOut) == 40 && offsetof(RtOsMmProbeOut, out_env_bytes) == 32, "RtOsMmProbeOut layout");
typedef struct {
    int64_t slot, foff, cslot, roff, f2off, nonce_off, region_bytes, shm_bytes;
} RtOsGeom;
_Static_assert(sizeof(RtOsGeom) == 64 && offsetof(RtOsGeom, shm_bytes) == 56, "RtOsGeom layout");
typedef struct {
    int64_t chan_ready, chan_transport, chan_bytes, bytes, dtype, red_op, in_ptr, out_ptr, chan_w;
} RtOsEligIn;
_Static_assert(sizeof(RtOsEligIn) == 72 && offsetof(RtOsEligIn, chan_w) == 64, "RtOsEligIn layout");
typedef struct {
    int64_t pg_id, aborted, has_comm, op_code, fx_graph_ok, fx_os_bytes, fx_os_tmask, w, is_capturing, chan_tried;
} RtOsAfterExIn;
_Static_assert(sizeof(RtOsAfterExIn) == 80 && offsetof(RtOsAfterExIn, chan_tried) == 72, "RtOsAfterExIn layout");

#ifndef ALIEN_ML_HAVE_W3C_LEAVES
#error "rt_dist_oneshot.h requires -DALIEN_ML_HAVE_W3C_LEAVES + rt_dist_oneshot_leaves.o"
#endif
extern int64_t os_as_parse_mask(const uint8_t *s, int64_t n);
extern int64_t os_as_fnv1a(const uint8_t *d, int64_t n, int64_t seed);
extern int64_t os_as_mm_probe_caps(const uint8_t *in, int64_t in_n, uint8_t *out, int64_t on);
extern int64_t os_as_cfg_bytes(const uint8_t *in, int64_t in_n);
extern int64_t os_as_req_mask(int64_t enabled, int64_t env_mask, int64_t ovr_active, int64_t req_mask);
extern int64_t os_as_req_two(const uint8_t *in, int64_t in_n);
extern int64_t os_as_engine_default(int64_t pg_id, int64_t bytes, int64_t env_set, int64_t ovr_active,
                                    int64_t chan_tried);
extern int64_t os_as_parse_i64_bound(const uint8_t *s, int64_t n, int64_t lo, int64_t hi, uint8_t *out, int64_t on);
extern int64_t os_as_align_sz(int64_t n, int64_t g);
extern int64_t os_as_chan_geom(int64_t w, int64_t bytes, int64_t transport, uint8_t *out, int64_t on);
extern int64_t os_as_build_cands(int64_t mask, int64_t prefer_p2p, uint8_t *out, int64_t on);
extern int64_t os_as_fallback_bytes(int64_t tr, int64_t mask, int64_t cur_bytes);
extern int64_t os_as_rec_init(uint8_t *rec, int64_t rn, int64_t rank, int64_t t_ok, int64_t bytes, int64_t pid);
extern int64_t os_as_rec_verify(const uint8_t *recs, int64_t rn, int64_t w_mode, int64_t transport, int64_t gen_tag);
extern int64_t os_as_shm_name_ok(const uint8_t *name, int64_t nn);
extern int64_t os_as_mm_nonce_pack(int64_t sz, int64_t ht);
extern int64_t os_as_mm_nonce_unpack(int64_t nonce, int64_t foff, uint8_t *out, int64_t on);
extern int64_t os_as_mm_match_peer_pid(const uint8_t *recs, int64_t rn, int64_t w, int64_t served_mask,
                                       int64_t peer_pid);
extern int64_t os_as_after_exchange_needed(const uint8_t *in, int64_t in_n);
extern int64_t os_as_blocks(int64_t transport, int64_t bytes);
extern int64_t os_as_ts_blocks(int64_t bytes, int64_t ts_cap);
extern int64_t os_as_eligible(const uint8_t *in, int64_t in_n);
extern int64_t os_as_twoshot(const uint8_t *in, int64_t in_n, int64_t cslot, int64_t ts_loaded, int64_t two);
extern int64_t os_as_tmo_ns(int64_t dg_tmo_ms, int64_t launch_wait_ms);
extern int64_t os_as_pg_info_why(int64_t fx_graph_ok, int64_t fx_os_bytes, int64_t fx_os_tmask);

#ifndef ALIEN_ML_HAVE_W8C_DIST_LEAVES
#error "ext/ml/rt_dist_oneshot.h requires -DALIEN_ML_HAVE_W8C_DIST_LEAVES and rt_w8c_dist_leaves_{a,b,c}.o"
#endif

typedef struct { int64_t verb_id, pg_id, a0, a1, a2, a3; } W8cVerbCmd;
typedef struct { int64_t ready, bytes, transport, use_chan_reason, twoshot_bytes, mc_bytes; } W8cOsPgInfo;
_Static_assert(sizeof(W8cVerbCmd) == 48 && offsetof(W8cVerbCmd, verb_id) == 0 && offsetof(W8cVerbCmd, pg_id) == 8 &&
               offsetof(W8cVerbCmd, a0) == 16 && offsetof(W8cVerbCmd, a1) == 24 &&
               offsetof(W8cVerbCmd, a2) == 32 && offsetof(W8cVerbCmd, a3) == 40 &&
               sizeof(W8cOsPgInfo) == 48 && offsetof(W8cOsPgInfo, ready) == 0 && offsetof(W8cOsPgInfo, bytes) == 8 &&
               offsetof(W8cOsPgInfo, transport) == 16 && offsetof(W8cOsPgInfo, use_chan_reason) == 24 &&
               offsetof(W8cOsPgInfo, twoshot_bytes) == 32 && offsetof(W8cOsPgInfo, mc_bytes) == 40 &&
               RT_OS_NONE == 0 && RT_OS_READY == 1 && RT_OS_FAILED == 2 &&
               RT_OS_T_HOST == 1u && RT_OS_T_P2P == 2u && RT_OS_T_MULTIMEM == 4u &&
               RT_OS_LIMIT_BYTES == (1u << 20) && RT_OS_MAX_WORLD == 8,
               "W8C oneshot ABI layouts and constants must match rt_w8c_dist_leaves_c.aln");

extern int64_t w8c_os_parse_verb(const uint8_t *v, int64_t vn, const uint8_t *b, int64_t bn, const uint8_t *sp, int64_t spn, int64_t nt, uint8_t *out, int64_t on);
extern int64_t w8c_os_chan_detach_transport(uint8_t *c, int64_t cn, uint8_t *tmp, int64_t tn);
extern int64_t w8c_os_chan_has_any(const uint8_t *c, int64_t cn);
extern int64_t w8c_os_resolve_caps(int64_t sym_mask, int64_t env_mask);
extern int64_t w8c_os_setup_init_chan(uint8_t *c, int64_t cn, int64_t gen, int64_t w_rank, int64_t bytes);
extern int64_t w8c_os_setup_verdict(int64_t tr, int64_t all1, int64_t every);
extern int64_t w8c_os_pg_info_pack(const uint8_t *c, int64_t cn, int64_t close_gen, int64_t fx_os_b, uint8_t *out, int64_t on);

typedef struct { char reserved[64]; } RtCuIpcMemHandle;
typedef unsigned long long RtCuMemHandle;

typedef struct {
    int type; /* 1 = CU_MEM_LOCATION_TYPE_DEVICE */
    int id;
} RtCuMemLocation;

typedef struct {
    int type;                 /* 1 = CU_MEM_ALLOCATION_TYPE_PINNED */
    int requestedHandleTypes; /* 0x1 = POSIX_FD, 0x8 = FABRIC */
    RtCuMemLocation location;
    void *win32HandleMetaData;
    struct {
        unsigned char compressionType;
        unsigned char gpuDirectRDMACapable;
        unsigned short usage;
        unsigned char reserved[4];
    } allocFlags;
} RtCuMemAllocProp;

typedef struct {
    unsigned int numDevices;
    size_t size;
    unsigned long long handleTypes;
    unsigned long long flags;
} RtCuMulticastProp;

typedef struct {
    RtCuMemLocation location;
    int flags; /* 3 = CU_MEM_ACCESS_FLAGS_PROT_READWRITE */
} RtCuMemAccessDesc;

typedef struct {
    int state;
    uint64_t gen;            /* g_dist_close_gen[pg] at setup */
    uint32_t transport;      /* RT_OS_T_* in use (READY) */
    uint32_t bytes;          /* agreed threshold the channel was built for */
    uint64_t slot;           /* slot stride (>= bytes, 256-aligned) */
    int W, rank;
    char reason[64];
    /* host transport */
    char shm_name[64];
    void *shm_map;
    size_t shm_bytes;
    bool shm_reg;
    bool shm_linked;         /* rank 0: name still linked in /dev/shm */
    CUdeviceptr shm_dev;
    /* p2p transport */
    CUdeviceptr preg;
    size_t preg_bytes;
    CUdeviceptr peer[RT_OS_MAX_WORLD];
    /* multimem transport (NVSwitch-5 cuMulticastCreate + PTX 8.x multimem) */
    RtCuMemHandle mc_h, mc_phys_h;
    CUdeviceptr uc_va, mc_va;
    size_t mc_bytes;
    CUdevice mc_dev;
    bool mc_bound;
    uint32_t mc_htype;       /* 0x1 = POSIX_FD, 0x8 = FABRIC */
    int mc_sock_fd1;         /* fd + 1 (0 = none) for rank-0 abstract Unix socket during setup */
    int mc_exp_fd1;          /* fd + 1 (0 = none) for rank-0 exported POSIX fd during setup */
    /* common */
    CUdeviceptr ctl;         /* device: u64 epoch, u32 done, u32 poison, u32 arrived */
    void *hctl;              /* host-mapped: u32 abort, u32 error; setup staging */
    CUdeviceptr hctl_dev;
    /* kernel params */
    CUdeviceptr rbase, w[8];
    uint32_t nw;
    uint64_t foff;
    uint32_t two;            /* W5: agreed two-shot minimum bytes this channel was built with (0 = one-shot only) */
    /* Wave 6 two-shot area of the host region: reduced chunks at roff ([parity][owner][cslot]), flag2 at f2off, the
     * setup nonce at nonce_off. */
    uint64_t cslot, roff, f2off, nonce_off;
} RtOsChan;
_Static_assert(sizeof(RtOsChan) == 496 && offsetof(RtOsChan, state) == 0 && offsetof(RtOsChan, gen) == 8 &&
               offsetof(RtOsChan, transport) == 16 && offsetof(RtOsChan, bytes) == 20 &&
               offsetof(RtOsChan, slot) == 24 && offsetof(RtOsChan, W) == 32 && offsetof(RtOsChan, rank) == 36 &&
               offsetof(RtOsChan, reason) == 40 && offsetof(RtOsChan, shm_name) == 104 &&
               offsetof(RtOsChan, shm_map) == 168 && offsetof(RtOsChan, shm_bytes) == 176 &&
               offsetof(RtOsChan, shm_reg) == 184 && offsetof(RtOsChan, shm_linked) == 185 &&
               offsetof(RtOsChan, shm_dev) == 192 && offsetof(RtOsChan, preg) == 200 &&
               offsetof(RtOsChan, preg_bytes) == 208 && offsetof(RtOsChan, peer) == 216 &&
               offsetof(RtOsChan, mc_h) == 280 && offsetof(RtOsChan, mc_phys_h) == 288 &&
               offsetof(RtOsChan, uc_va) == 296 && offsetof(RtOsChan, mc_va) == 304 &&
               offsetof(RtOsChan, mc_bytes) == 312 && offsetof(RtOsChan, mc_dev) == 320 &&
               offsetof(RtOsChan, mc_bound) == 324 && offsetof(RtOsChan, mc_htype) == 328 &&
               offsetof(RtOsChan, mc_sock_fd1) == 332 && offsetof(RtOsChan, mc_exp_fd1) == 336 &&
               offsetof(RtOsChan, ctl) == 344 && offsetof(RtOsChan, hctl) == 352 &&
               offsetof(RtOsChan, rbase) == 368 && offsetof(RtOsChan, w) == 376 &&
               offsetof(RtOsChan, nw) == 440 && offsetof(RtOsChan, two) == 456,
               "RtOsChan ABI layout must match rt_w8c_dist_leaves_c.aln");

typedef struct {
    bool tried, enabled;
    bool env_bytes_explicit;
    uint32_t env_bytes, env_mask;
    uint64_t host_id;
    RtState *st;
    CUmodule mod;
    CUfunction fn_f32, fn_bf16;
    CUmodule ts_mod;                 /* Wave 6 two-shot kernels (loaded with the one-shot module, or not at all) */
    CUfunction ts_f32, ts_bf16;
    CUmodule mm_mod;                 /* NVSwitch-5 PTX 8.x multimem kernels (loaded on cc >= 10 when multicast ok) */
    CUfunction mm_f32, mm_bf16, mm_bar;
    bool mm_avail, mm_has_posix, mm_has_fabric;
    uint32_t ts_env_bytes;           /* two-shot crossover (ALIEN_ML_DIST_TWOSHOT_BYTES, default RT_TS_DEFAULT_BYTES) */
    uint64_t n_ts_captured;
    bool mod_tried;
    /* Setup all-gather buffers shared by every channel setup (setups are serialized on the RPC thread), allocated
     * with the module: a rank that has them can always join both setup exchanges, so a later per-channel allocation
     * failure only votes "not ok" (review LOW-2) instead of aborting the group. */
    CUdeviceptr gscratch;   /* RT_OS_REC * (RT_OS_MAX_WORLD + 1) */
    void *gstage;           /* pinned host staging, RT_OS_HCTL_BYTES */
    CUresult (*cuMemHostAlloc)(void **, size_t, unsigned int);
    CUresult (*cuMemFreeHost)(void *);
    CUresult (*cuMemHostGetDevicePointer)(CUdeviceptr *, void *, unsigned int);
    CUresult (*cuMemHostRegister)(void *, size_t, unsigned int);
    CUresult (*cuMemHostUnregister)(void *);
    CUresult (*cuIpcGetMemHandle)(RtCuIpcMemHandle *, CUdeviceptr);
    CUresult (*cuIpcOpenMemHandle)(CUdeviceptr *, RtCuIpcMemHandle, unsigned int);
    CUresult (*cuIpcCloseMemHandle)(CUdeviceptr);
    /* VMM + Multicast driver symbols (optional, CUDA 12.1+) */
    CUresult (*cuMulticastCreate)(RtCuMemHandle *, const RtCuMulticastProp *);
    CUresult (*cuMulticastAddDevice)(RtCuMemHandle, CUdevice);
    CUresult (*cuMulticastBindMem)(RtCuMemHandle, size_t, RtCuMemHandle, size_t, size_t, unsigned long long);
    CUresult (*cuMulticastUnbind)(RtCuMemHandle, CUdevice, size_t, size_t);
    CUresult (*cuMulticastGetGranularity)(size_t *, const RtCuMulticastProp *, int);
    CUresult (*cuMemCreate)(RtCuMemHandle *, size_t, const RtCuMemAllocProp *, unsigned long long);
    CUresult (*cuMemRelease)(RtCuMemHandle);
    CUresult (*cuMemAddressReserve)(CUdeviceptr *, size_t, size_t, CUdeviceptr, unsigned long long);
    CUresult (*cuMemAddressFree)(CUdeviceptr, size_t);
    CUresult (*cuMemMap)(CUdeviceptr, size_t, size_t, RtCuMemHandle, unsigned long long);
    CUresult (*cuMemUnmap)(CUdeviceptr, size_t);
    CUresult (*cuMemSetAccess)(CUdeviceptr, size_t, const RtCuMemAccessDesc *, size_t);
    CUresult (*cuMemExportToShareableHandle)(void *, RtCuMemHandle, int, unsigned long long);
    CUresult (*cuMemImportFromShareableHandle)(RtCuMemHandle *, void *, int);
    CUresult (*cuMemGetAllocationGranularity)(size_t *, const RtCuMemAllocProp *, int);
    /* INFO */
    uint64_t n_captured, n_replay_colls, n_errors, last_drain_us, n_setups, n_parked, n_leaked;
    uint32_t last_transport;
    char last_reason[64];
    int8_t p2p_pref;     /* cached rt_os_prefer_p2p(): 0 = unqueried, 1 = no, 2 = yes (per p2p_pref_dev) */
    CUdevice p2p_pref_dev;
} RtOsState;

static RtOsState g_osg;
static RtOsChan g_os[RT_MAX_DIST_GROUPS];
static RtOsChan g_os_parked[RT_OS_MAX_PARKED];
static int g_os_n_parked;
static uint32_t g_os_gcolls[RT_MAX_CGRAPHS];   /* one-shot collectives captured per graph */
/* Per-group overrides (DIST_ONESHOT verb): -1 = follow the env. Kept outside RtDistGroup (memset at INIT). */
static int64_t g_os_req_bytes[RT_MAX_DIST_GROUPS];
static int32_t g_os_req_mask[RT_MAX_DIST_GROUPS];
static uint64_t g_os_req_gen[RT_MAX_DIST_GROUPS];
/* Wave 6: per-group two-shot crossover override (DIST_TWOSHOT pg bytes|-1), valid while g_ts_req_gen == close gen + 1. */
static int64_t g_ts_req_bytes[RT_MAX_DIST_GROUPS];
static uint64_t g_ts_req_gen[RT_MAX_DIST_GROUPS];

static uint32_t rt_os_parse_mask(const char *v) {
    return (uint32_t)os_as_parse_mask((const uint8_t *)(v ? v : ""), v ? (int64_t)strlen(v) : 0);
}

static const char *rt_os_tname(uint32_t t) {
    if (t == RT_OS_T_MULTIMEM) return "multimem";
    return t == RT_OS_T_HOST ? "host" : (t == RT_OS_T_P2P ? "p2p" : "none");
}

/* M6: Prefer NVLink P2P over host-SHM ONLY on Blackwell (cc >= 10) with native peer atomics,
 * keeping H100/A100 defaults and the 64 KiB one-shot threshold (where NCCL wins > 64 KiB) intact. */
static bool rt_os_prefer_p2p_query(RtState *st) {
    int maj = 0;
    if (!st->cu.cuDeviceGetAttribute ||
        st->cu.cuDeviceGetAttribute(&maj, 75, st->cu.dev) != CUDA_SUCCESS || maj < 10) return false;
    int n_dev = 0;
    if (!st->cu.cuDeviceGetCount || st->cu.cuDeviceGetCount(&n_dev) != CUDA_SUCCESS || n_dev < 2) return false;
    typedef CUresult (*FnP2pAttr)(int *, int, CUdevice, CUdevice);
    FnP2pAttr fn_p2p = (FnP2pAttr)dlsym(st->cu.dl_handle, "cuDeviceGetP2PAttribute");
    CUdevice d0 = 0, d1 = 0;
    if (!fn_p2p || !st->cu.cuDeviceGet ||
        st->cu.cuDeviceGet(&d0, 0) != CUDA_SUCCESS || st->cu.cuDeviceGet(&d1, 1) != CUDA_SUCCESS) return false;
    int access = 0, atomic = 0;
    /* CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED = 2, NATIVE_ATOMIC_SUPPORTED = 3 */
    return fn_p2p(&access, 2, d0, d1) == CUDA_SUCCESS && access != 0 &&
           fn_p2p(&atomic, 3, d0, d1) == CUDA_SUCCESS && atomic != 0;
}

/* Cached once per device so eager all-reduces do not re-query the driver on every call. */
static bool rt_os_prefer_p2p(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_mock || !st->cu.dl_handle) return false;
    if (g_osg.p2p_pref != 0 && g_osg.p2p_pref_dev == st->cu.dev) return g_osg.p2p_pref == 2;
    bool r = rt_os_prefer_p2p_query(st);
    g_osg.p2p_pref = r ? 2 : 1;
    g_osg.p2p_pref_dev = st->cu.dev;
    return r;
}

#ifdef ALIEN_ML_HAVE_GENERATED_PTX
typedef struct { CUfunction *dst; const char *name; } RtDistCuFn;

static bool rt_dist_cu_load_mod(RtState *st, const char *ptx, CUmodule *mod_out, const RtDistCuFn *fns, size_t n) {
    CUmodule m = NULL;
    if (!st->cu.cuModuleLoadDataEx || !st->cu.cuModuleGetFunction ||
        st->cu.cuModuleLoadDataEx(&m, ptx, 0u, NULL, NULL) != CUDA_SUCCESS || !m) return false;
    for (size_t i = 0; i < n; ++i) {
        if (st->cu.cuModuleGetFunction(fns[i].dst, m, fns[i].name) != CUDA_SUCCESS) {
            if (st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(m);
            return false;
        }
    }
    *mod_out = m;
    return true;
}
#endif

static bool rt_dist_shm_fstat_ok(int fd, size_t expected_bytes, bool check_sz) {
    struct stat sb;
    return fstat(fd, &sb) == 0 && S_ISREG(sb.st_mode) && sb.st_uid == geteuid() &&
           (sb.st_mode & 0077) == 0 && (!check_sz || (sb.st_size >= 0 && (size_t)sb.st_size == expected_bytes));
}

static bool rt_dist_shm_name_basic_ok(const char *name) {
    return name && name[0] == '/' && name[1] != '\0' && strchr(name + 1, '/') == NULL;
}

/* Opens an existing POSIX SHM object without following symlinks and verifies regular file, UID, mode 0600, and size. */
static int rt_dist_shm_open_verified(const char *name, size_t expected_bytes, int extra_flags) {
    if (!rt_dist_shm_name_basic_ok(name) || expected_bytes == 0 || expected_bytes > (size_t)INT64_MAX) return -1;
    int flags = O_RDWR | extra_flags;
#ifdef O_NOFOLLOW
    flags |= O_NOFOLLOW;
#endif
    int fd = shm_open(name, flags, 0600);
    if (fd < 0) return -1;
    if (!rt_dist_shm_fstat_ok(fd, expected_bytes, true)) {
        close(fd);
        return -1;
    }
    return fd;
}

/* Creates a sized POSIX SHM object (0600, O_EXCL|O_NOFOLLOW) and optionally pre-allocates prealloc_head bytes. */
static bool rt_dist_shm_create_sized(const char *name, size_t bytes, size_t prealloc_head, bool *linked_out, void **map_out) {
    *linked_out = false;
    if (map_out) *map_out = NULL;
    if (!rt_dist_shm_name_basic_ok(name) || bytes == 0 || bytes > (size_t)INT64_MAX || prealloc_head > bytes) return false;
    int flags = O_RDWR | O_CREAT | O_EXCL;
#ifdef O_NOFOLLOW
    flags |= O_NOFOLLOW;
#endif
    int fd = shm_open(name, flags, 0600);
    if (fd < 0) return false;
    *linked_out = true;
    bool ok = rt_dist_shm_fstat_ok(fd, bytes, false) && ftruncate(fd, (off_t)bytes) == 0;
    if (ok && prealloc_head > 0) ok = (rt_posix_fallocate(fd, 0, (off_t)prealloc_head) == 0);
    if (ok && map_out) {
        void *m = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
        if (m == MAP_FAILED) ok = false;
        else *map_out = m;
    }
    close(fd);
    if (!ok) {
        shm_unlink(name);
        *linked_out = false;
    }
    return ok;
}

/* Formats a unique process-scoped POSIX SHM name via w8c_dist_fmt_shm_name and creates it (0600, O_EXCL). */
static bool rt_dist_shm_rank0_create(const char *prefix, int pg_id, uint64_t gen, size_t bytes,
                                     size_t prealloc_head, char name_out[64], bool *linked_out, void **map_out) {
    static _Atomic uint32_t g_shm_ctr = 0;
    uint32_t id = atomic_fetch_add_explicit(&g_shm_ctr, 1u, memory_order_relaxed) + 1u;
    int64_t pid_pg = (int64_t)(uint32_t)getpid() | ((int64_t)(uint32_t)pg_id << 32);
    name_out[0] = '\0';
    if (w8c_dist_fmt_shm_name((uint8_t *)name_out, 64, (const uint8_t *)prefix, (int64_t)strlen(prefix),
                              pid_pg, (int64_t)gen, (int64_t)id) <= 0) {
        *linked_out = false;
        if (map_out) *map_out = NULL;
        return false;
    }
    return rt_dist_shm_create_sized(name_out, bytes, prealloc_head, linked_out, map_out);
}

static void rt_dist_free_host_buf(void **ptr, bool cuda_ok, bool cap_blocked) {
    if (!*ptr) return;
    if (cuda_ok && g_osg.cuMemFreeHost) (void)g_osg.cuMemFreeHost(*ptr);
    else if (cap_blocked) (void)rt_cublas_defer_stuck_handle(*ptr);
    *ptr = NULL;
}

/* Shared bounded NCCL all-gather of a setup record (staged_err: one-shot ERR_CUDA+poison vs HR/DMA ERR_DIST_NCCL). */
static bool rt_dist_nccl_ag_rec(RtState *st, RtDistGroup *pg, CUdeviceptr scratch, void *stage,
                                size_t send_off, size_t recv_off, size_t rec_sz, const void *rec,
                                bool staged_err, const char *what, char *errcode, char *errbuf, size_t errsz) {
    uint8_t *h = (uint8_t *)stage;
    size_t W = (size_t)pg->world_size;
    memcpy(h + send_off, rec, rec_sz);
    CUstream s = st->cu.stream;
    if (!staged_err) rt_nccl_mark_launch(st);
    if (st->cu.cuMemcpyHtoDAsync_v2(scratch, h + send_off, rec_sz, s) != CUDA_SUCCESS) {
        rt_nccl_abort_comm(pg);
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, staged_err ? "ERR_CUDA" : "ERR_DIST_NCCL", "%s %s", what,
                            staged_err ? "staging copy failed" : "all-gather failed");
    }
    if (staged_err) rt_nccl_mark_launch(st);
    if (g_nccl.ncclAllGather((const void *)(uintptr_t)scratch, (void *)(uintptr_t)(scratch + rec_sz),
                             rec_sz, ncclUint8, pg->nccl_comm, s) != ncclSuccess) {
        rt_nccl_abort_comm(pg);
        rt_dist_abort_group(pg);
        return rt_dist_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL", "%s all-gather failed", what);
    }
    if (st->cu.cuMemcpyDtoHAsync_v2(h + recv_off, scratch + rec_sz, rec_sz * W, s) != CUDA_SUCCESS) {
        rt_nccl_abort_comm(pg);
        rt_dist_abort_group(pg);
        if (staged_err && !st->poisoned && rt_cuda_sync(st) != CUDA_SUCCESS) st->poisoned = true;
        return rt_dist_errf(errcode, errbuf, errsz, staged_err ? "ERR_CUDA" : "ERR_DIST_NCCL", "%s %s", what,
                            staged_err ? "readback enqueue failed; communicator aborted" : "all-gather failed");
    }
    return rt_nccl_wait(st, pg, what, errcode, errbuf, errsz);
}

static void rt_os_resolve(RtState *st) {
    if (g_osg.tried || !st || !st->is_cuda || !st->cu.loaded) return;
    g_osg.tried = true;
    snprintf(g_osg.last_reason, sizeof(g_osg.last_reason), "none");
    const char *env_b = getenv("ALIEN_ML_DIST_ONESHOT_BYTES");
    g_osg.env_bytes_explicit = (env_b && *env_b);
    g_osg.env_bytes = rt_fx_env_u32("ALIEN_ML_DIST_ONESHOT_BYTES", RT_OS_DEFAULT_BYTES, RT_OS_LIMIT_BYTES);
    g_osg.env_mask = rt_os_parse_mask(getenv("ALIEN_ML_DIST_ONESHOT_TRANSPORT"));
    g_osg.ts_env_bytes = rt_fx_env_u32("ALIEN_ML_DIST_TWOSHOT_BYTES", RT_TS_DEFAULT_BYTES, RT_OS_LIMIT_BYTES + 1u);
    if (st->cu.is_mock || !st->cu.dl_handle) return; /* optional symbols stay optional (mock libs) */
    const RtDistDlSym syms[23] = {
        { &g_osg.cuMemHostAlloc, "cuMemHostAlloc", NULL },
        { &g_osg.cuMemFreeHost, "cuMemFreeHost", NULL },
        { &g_osg.cuMemHostGetDevicePointer, "cuMemHostGetDevicePointer_v2", NULL },
        { &g_osg.cuMemHostRegister, "cuMemHostRegister_v2", NULL },
        { &g_osg.cuMemHostUnregister, "cuMemHostUnregister", NULL },
        { &g_osg.cuIpcGetMemHandle, "cuIpcGetMemHandle", NULL },
        { &g_osg.cuIpcOpenMemHandle, "cuIpcOpenMemHandle_v2", "cuIpcOpenMemHandle" },
        { &g_osg.cuIpcCloseMemHandle, "cuIpcCloseMemHandle", NULL },
        { &g_osg.cuMulticastCreate, "cuMulticastCreate", NULL },
        { &g_osg.cuMulticastAddDevice, "cuMulticastAddDevice", NULL },
        { &g_osg.cuMulticastBindMem, "cuMulticastBindMem", NULL },
        { &g_osg.cuMulticastUnbind, "cuMulticastUnbind", NULL },
        { &g_osg.cuMulticastGetGranularity, "cuMulticastGetGranularity", NULL },
        { &g_osg.cuMemCreate, "cuMemCreate", NULL },
        { &g_osg.cuMemRelease, "cuMemRelease", NULL },
        { &g_osg.cuMemAddressReserve, "cuMemAddressReserve", NULL },
        { &g_osg.cuMemAddressFree, "cuMemAddressFree", NULL },
        { &g_osg.cuMemMap, "cuMemMap", NULL },
        { &g_osg.cuMemUnmap, "cuMemUnmap", NULL },
        { &g_osg.cuMemSetAccess, "cuMemSetAccess", NULL },
        { &g_osg.cuMemExportToShareableHandle, "cuMemExportToShareableHandle", NULL },
        { &g_osg.cuMemImportFromShareableHandle, "cuMemImportFromShareableHandle", NULL },
        { &g_osg.cuMemGetAllocationGranularity, "cuMemGetAllocationGranularity", NULL }
    };
    int64_t caps = w8c_os_resolve_caps((int64_t)rt_dist_dl_load(st->cu.dl_handle, syms, 23), (int64_t)g_osg.env_mask);
    if (caps < 0) return;
    g_osg.env_mask = (uint32_t)(caps & 7);
    bool mm_syms = ((caps >> 8) != 0);
    /* Probe NVSwitch-5 multicast support on Blackwell (cc >= 10) with >= 64 SMs so nb <= 64 is deadlock-free. */
    const char *mm_dis = getenv("ALIEN_ML_DIST_MULTIMEM");
    int av[6] = {0};
    static const int aids[6] = { 75, 132, 102, 16, 103, 128 };
    if (mm_syms && st->cu.cuDeviceGetAttribute) {
        for (int i = 0; i < 6; ++i) (void)st->cu.cuDeviceGetAttribute(&av[i], aids[i], st->cu.dev);
    }
    RtOsMmProbeIn pin = { (mm_dis && strcmp(mm_dis, "0") == 0) ? 1 : 0, mm_syms ? 1 : 0,
                          av[0], av[1], av[2], av[3], av[4], av[5],
                          g_osg.env_bytes_explicit ? 1 : 0, (int64_t)g_osg.env_mask, (int64_t)g_osg.env_bytes };
    RtOsMmProbeOut pout = {0};
    (void)os_as_mm_probe_caps((const uint8_t *)&pin, (int64_t)sizeof(pin), (uint8_t *)&pout, (int64_t)sizeof(pout));
    g_osg.mm_avail = pout.mm_avail != 0;
    g_osg.mm_has_posix = pout.mm_has_posix != 0;
    g_osg.mm_has_fabric = pout.mm_has_fabric != 0;
    g_osg.env_mask = (uint32_t)pout.out_env_mask;
    g_osg.env_bytes = (uint32_t)pout.out_env_bytes;
    uint64_t hid = 1469598103934665603ULL;
    char buf[256] = {0};
    FILE *f = fopen("/proc/sys/kernel/random/boot_id", "r");
    if (f) {
        size_t n = fread(buf, 1, sizeof(buf) - 1, f);
        fclose(f);
        hid = (uint64_t)os_as_fnv1a((const uint8_t *)buf, (int64_t)n, (int64_t)hid);
    }
    memset(buf, 0, sizeof(buf));
    if (gethostname(buf, sizeof(buf) - 1) == 0) {
        hid = (uint64_t)os_as_fnv1a((const uint8_t *)buf, (int64_t)strlen(buf), (int64_t)hid);
    }
    g_osg.host_id = hid ? hid : 1;
    g_osg.enabled = true;
}

static bool rt_os_load_module(RtState *st) {
    if (g_osg.mod) return true;
    if (g_osg.mod_tried) return false;
    g_osg.mod_tried = true;
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    (void)st;
    (void)RT_OS_PTX;
    return false;
#else
    if (!st->cu.cuLaunchKernel) return false;
    /* Wave 6: the two-shot module loads with it or the whole channel stays off on this rank (it then advertises 0, so
     * the group agrees on "off"): a rank can never run one-shot where its peers run two-shot. */
    const RtDistCuFn os_fns[2] = { { &g_osg.fn_f32, "alien_os_f32" }, { &g_osg.fn_bf16, "alien_os_bf16" } };
    const RtDistCuFn ts_fns[2] = { { &g_osg.ts_f32, "alien_ts_f32" }, { &g_osg.ts_bf16, "alien_ts_bf16" } };
    CUmodule mod = NULL, ts = NULL;
    if (!rt_dist_cu_load_mod(st, RT_OS_PTX, &mod, os_fns, 2) ||
        !rt_dist_cu_load_mod(st, RT_TS_PTX, &ts, ts_fns, 2)) {
        if (mod && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(mod);
        return false;
    }
    if (st->cu.cuMemAlloc_v2(&g_osg.gscratch, (size_t)RT_OS_REC * (RT_OS_MAX_WORLD + 1)) != CUDA_SUCCESS || !g_osg.gscratch ||
        g_osg.cuMemHostAlloc(&g_osg.gstage, RT_OS_HCTL_BYTES, 0) != CUDA_SUCCESS || !g_osg.gstage) {
        if (g_osg.gscratch && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(g_osg.gscratch);
        g_osg.gscratch = 0;
        g_osg.gstage = NULL;
        if (st->cu.cuModuleUnload) {
            (void)st->cu.cuModuleUnload(mod);
            (void)st->cu.cuModuleUnload(ts);
        }
        return false;
    }
    g_osg.mod = mod;
    g_osg.ts_mod = ts;
    if (g_osg.mm_avail) {
        const RtDistCuFn mm_fns[3] = {
            { &g_osg.mm_f32, "alien_mm_f32" }, { &g_osg.mm_bf16, "alien_mm_bf16" }, { &g_osg.mm_bar, "alien_mm_barrier" }
        };
        if (!rt_dist_cu_load_mod(st, RT_MM_PTX, &g_osg.mm_mod, mm_fns, 3)) {
            g_osg.mm_avail = false;
            g_osg.env_mask &= ~RT_OS_T_MULTIMEM;
            if (!g_osg.env_bytes_explicit) g_osg.env_bytes = RT_OS_DEFAULT_BYTES;
        }
    }
    return true;
#endif
}

/* Does this rank's group-pg override still apply (it is reset when the group is re-created)? */
static bool rt_os_override(const RtDistGroup *pg) {
    int id = pg->pg_id;
    return id >= 0 && id < RT_MAX_DIST_GROUPS && g_os_req_gen[id] == g_dist_close_gen[id] + 1u;
}

/* This rank's configured threshold for pg (env / DIST_ONESHOT), without loading anything. */
static uint32_t rt_os_cfg_bytes(RtState *st, const RtDistGroup *pg) {
    rt_os_resolve(st);
    if (!pg) return 0;
    bool ovr = rt_os_override(pg);
    RtOsCfgIn q = { g_osg.enabled ? 1 : 0, pg->is_nccl ? 1 : 0, pg->world_size, (int64_t)g_osg.env_bytes,
                    g_osg.env_bytes_explicit ? 1 : 0, (int64_t)g_osg.env_mask, ovr ? 1 : 0,
                    ovr ? g_os_req_bytes[pg->pg_id] : -1, ovr ? g_os_req_mask[pg->pg_id] : -1, 0 };
    return (uint32_t)os_as_cfg_bytes((const uint8_t *)&q, (int64_t)sizeof(q));
}

/* RtFxHdr.os_bytes: this rank's byte threshold for pg (0 = off / unsupported here). The module (and the shared setup
 * buffers) load only for groups that opted in to graph collectives, and never during a capture (review LOW-5); a rank
 * that cannot load them advertises 0, so the group agrees on "off". */
static uint32_t rt_os_req_bytes(RtState *st, const RtDistGroup *pg) {
    if (rt_os_cfg_bytes(st, pg) == 0 || rt_dist_graph_req(st, pg) == 0) return 0;
    if (!g_osg.mod && (st->cu.is_capturing || !rt_os_load_module(st))) return 0;
    return rt_os_cfg_bytes(st, pg);
}

/* RtFxHdr.os_two (W5+W6 unified): this rank's two-shot crossover for pg, 0 when one-shot is off, host transport is
 * not offered, W < 3, or the two-shot module did not load. */
static uint32_t rt_os_req_mask(RtState *st, const RtDistGroup *pg);
static uint32_t rt_os_req_two(RtState *st, const RtDistGroup *pg) {
    int id = pg ? pg->pg_id : -1;
    bool ovr = id >= 0 && id < RT_MAX_DIST_GROUPS && g_ts_req_gen[id] == g_dist_close_gen[id] + 1u;
    const char *env = getenv("ALIEN_ML_DIST_TWOSHOT_BYTES");
    RtOsTwoIn q = { (int64_t)rt_os_req_bytes(st, pg), (int64_t)rt_os_req_mask(st, pg), g_osg.ts_mod ? 1 : 0,
                    pg ? pg->world_size : 0, ovr ? 1 : 0, ovr ? g_ts_req_bytes[id] : -1,
                    (env && *env) ? 1 : 0, (int64_t)g_osg.ts_env_bytes };
    return (uint32_t)os_as_req_two((const uint8_t *)&q, (int64_t)sizeof(q));
}

static uint32_t rt_os_req_mask(RtState *st, const RtDistGroup *pg) {
    rt_os_resolve(st);
    if (!pg) return 0;
    bool ovr = rt_os_override(pg);
    return (uint32_t)os_as_req_mask(g_osg.enabled ? 1 : 0, (int64_t)g_osg.env_mask, ovr ? 1 : 0,
                                    ovr ? g_os_req_mask[pg->pg_id] : -1);
}

static uint64_t rt_os_host(RtState *st) {
    rt_os_resolve(st);
    return g_osg.enabled ? g_osg.host_id : 0;
}

/* The live, ready channel of pg (NULL otherwise). */
static RtOsChan *rt_os_chan(const RtDistGroup *pg) {
    if (!pg || pg->pg_id < 0 || pg->pg_id >= RT_MAX_DIST_GROUPS) return NULL;
    RtOsChan *c = &g_os[pg->pg_id];
    if (c->state != RT_OS_READY || c->gen != g_dist_close_gen[pg->pg_id]) return NULL;
    return c;
}

static volatile uint32_t *rt_os_hwords(const RtOsChan *c) {
    return (volatile uint32_t *)c->hctl;
}

static void rt_os_unmap_va(CUdeviceptr *va, size_t bytes, bool cuda_ok) {
    if (*va && cuda_ok) {
        if (g_osg.cuMemUnmap) (void)g_osg.cuMemUnmap(*va, bytes);
        if (g_osg.cuMemAddressFree) (void)g_osg.cuMemAddressFree(*va, bytes);
    }
    *va = 0;
}

/* Shared CUDA-registered host SHM unmap/unlink teardown (reused by rt_dist_hostred.h & rt_dist_shm_dma.h). */
static void rt_dist_shm_unmap(void *map, size_t bytes, bool reg, bool linked, const char *name,
                              bool cuda_ok, bool cap_blocked) {
    if (cuda_ok && reg && g_osg.cuMemHostUnregister) (void)g_osg.cuMemHostUnregister(map);
    /* Keep still-CUDA-registered host mappings mapped under stuck capture to avoid GPU DMA page faults. */
    if (map && (!reg || !cap_blocked)) munmap(map, bytes);
    if (linked && name) shm_unlink(name);
}

static void rt_os_mm_close_fds(RtOsChan *c) {
    if (c->mc_sock_fd1 > 0) {
        close(c->mc_sock_fd1 - 1);
        c->mc_sock_fd1 = 0;
    }
    if (c->mc_exp_fd1 > 0) {
        close(c->mc_exp_fd1 - 1);
        c->mc_exp_fd1 = 0;
    }
}

/* Releases host-only mappings/links safely even under stuck capture (never frees still-CUDA-registered shm). */
static void rt_os_release_host_only(RtOsChan *c, bool cap_blocked) {
    rt_dist_shm_unmap(c->shm_map, c->shm_bytes, c->shm_reg, c->shm_linked, c->shm_name, false, cap_blocked);
    c->shm_linked = false;
    c->shm_map = NULL;
    if (c->hctl && cap_blocked) (void)rt_cublas_defer_stuck_handle(c->hctl);
}

/* Releases every resource of c (the caller made sure nothing can still run on it). */
static void rt_os_free(RtState *st, RtOsChan *c) {
    bool cap_blocked = st && (st->cu.is_capturing || st->cu.capture_stuck);
    bool cuda_ok = st && st->is_cuda && st->cu.loaded && !st->poisoned && !cap_blocked;
    for (int q = 0; q < RT_OS_MAX_WORLD; ++q) {
        if (c->peer[q] && cuda_ok && g_osg.cuIpcCloseMemHandle) (void)g_osg.cuIpcCloseMemHandle(c->peer[q]);
        c->peer[q] = 0;
    }
    if (c->preg && cuda_ok && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(c->preg);
    c->preg = 0;
    rt_os_mm_close_fds(c);
    rt_os_unmap_va(&c->mc_va, c->mc_bytes, cuda_ok);
    rt_os_unmap_va(&c->uc_va, c->mc_bytes, cuda_ok);
    if (c->mc_bound && c->mc_h && cuda_ok && g_osg.cuMulticastUnbind) {
        (void)g_osg.cuMulticastUnbind(c->mc_h, c->mc_dev, 0, c->mc_bytes);
    }
    c->mc_bound = false;
    RtCuMemHandle *mhs[2] = { &c->mc_phys_h, &c->mc_h };
    for (int i = 0; i < 2; ++i) {
        if (*mhs[i] && cuda_ok && g_osg.cuMemRelease) (void)g_osg.cuMemRelease(*mhs[i]);
        *mhs[i] = 0;
    }
    rt_dist_shm_unmap(c->shm_map, c->shm_bytes, c->shm_reg, c->shm_linked, c->shm_name, cuda_ok, cap_blocked);
    c->shm_reg = false;
    c->shm_linked = false;
    c->shm_map = NULL;
    if (c->ctl && cuda_ok && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(c->ctl);
    c->ctl = 0;
    rt_dist_free_host_buf(&c->hctl, cuda_ok, cap_blocked);
    c->hctl_dev = 0;
}

static bool rt_os_quiet(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->poisoned) return false;
    if (st->cu.is_capturing || st->cu.capture_stuck) return false; /* querying the capturing stream would invalidate the capture (LOW-4) */
    rt_nccl_p2p_resolve(st); /* before the comm-lane probe, which needs cuStreamQuery */
    if (rt_streams_comm_wedged() || !rt_streams_comm_idle(st)) return false;
    if (g_nccl_p2p.cuStreamQuery && g_nccl_p2p.cuStreamQuery(st->cu.stream) != CUDA_SUCCESS) return false;
    return true;
}

/* Frees parked channels once nothing can run on them any more. */
static void rt_os_reap(RtState *st) {
    if (g_os_n_parked == 0 || !rt_os_quiet(st)) return;
    for (int i = 0; i < g_os_n_parked; ++i) rt_os_free(st, &g_os_parked[i]);
    g_os_n_parked = 0;
}

/* Frees c now when nothing can be running (session stream and comm lanes idle), else parks it for rt_os_reap
 * (cuMemFree / unregister / IPC close can synchronize the device: never behind a possibly stuck kernel). */
static void rt_os_park_or_free(RtState *st, RtOsChan *c) {
    if (c->shm_linked) { /* host-only resources never touch device state: release now across all paths (LOW-7/L2) */
        shm_unlink(c->shm_name);
        c->shm_linked = false;
    }
    rt_os_mm_close_fds(c);
    if (rt_os_quiet(st)) {
        rt_os_free(st, c);
    } else if (g_os_n_parked < RT_OS_MAX_PARKED) {
        g_os_parked[g_os_n_parked++] = *c;
        g_osg.n_parked++;
    } else {
        rt_os_release_host_only(c, st && (st->cu.is_capturing || st->cu.capture_stuck));
        g_osg.n_leaked++;
    }
    memset(c, 0, sizeof(*c));
}

/* Closes pg's channel (group close / failed setup). Raises the abort word first so an in-flight kernel exits. */
static void rt_os_close_chan(RtState *st, RtOsChan *c) {
    if (!w8c_os_chan_has_any((const uint8_t *)c, (int64_t)sizeof(*c))) {
        memset(c, 0, sizeof(*c));
        return;
    }
    if (c->hctl) rt_os_hwords(c)[0] = 1u;
    rt_os_park_or_free(st, c);
}

/* rt_dist_close_group hook. */
static void rt_os_group_closing(int pg_id) {
    if (pg_id < 0 || pg_id >= RT_MAX_DIST_GROUPS) return;
    RtState *st = g_osg.st;
    rt_os_close_chan(st, &g_os[pg_id]);
    rt_os_reap(st);
}

static void rt_os_cleanup_all(RtState *st) {
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) rt_os_close_chan(st, &g_os[i]);
    rt_os_reap(st);
    bool cap_blocked = st && (st->cu.is_capturing || st->cu.capture_stuck);
    for (int i = 0; i < g_os_n_parked; ++i) rt_os_release_host_only(&g_os_parked[i], cap_blocked);
    g_osg.n_leaked += (uint64_t)g_os_n_parked;
    g_os_n_parked = 0;
    bool q = rt_os_quiet(st);
    if (g_osg.gscratch && q && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(g_osg.gscratch);
    g_osg.gscratch = 0;
    rt_dist_free_host_buf(&g_osg.gstage, q, cap_blocked);
    CUmodule *mods[3] = { &g_osg.mod, &g_osg.ts_mod, &g_osg.mm_mod };
    for (int i = 0; i < 3; ++i) {
        if (*mods[i]) {
            if (st && st->cu.cuModuleUnload && q) (void)st->cu.cuModuleUnload(*mods[i]);
            else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)*mods[i]);
            *mods[i] = NULL;
        }
    }
    g_osg.mm_f32 = NULL;
    g_osg.mm_bf16 = NULL;
    g_osg.mm_bar = NULL;
    g_osg.mod_tried = false;
}

/* One bounded setup all-gather of RT_OS_REC bytes per rank through the group communicator. */
static bool rt_os_allgather(RtState *st, RtDistGroup *pg, const void *rec, char *errcode, char *errbuf, size_t errsz) {
    return rt_dist_nccl_ag_rec(st, pg, g_osg.gscratch, g_osg.gstage, RT_OS_HCTL_SEND, RT_OS_HCTL_RECV,
                               RT_OS_REC, rec, true, "one-shot channel setup", errcode, errbuf, errsz);
}

typedef struct {
    uint32_t magic;
    int32_t rank;
    uint32_t transport;
    uint32_t ok;            /* exchange 2: local success bit */
    uint64_t gen_tag;       /* agreed setup id (pg, threshold, transport): sanity */
    char shm_name[64];
    RtCuIpcMemHandle ipc;
    uint64_t nonce;         /* host transport: random token rank 0 also wrote into the segment (checked after mmap) */
    int32_t pid;            /* OS pid for SO_PEERCRED authentication on SCM_RIGHTS multicast fd transfer */
    uint8_t pad[RT_OS_REC - 88 - 64 - 8 - 4];
} RtOsRec;

_Static_assert(sizeof(RtOsRec) == RT_OS_REC && offsetof(RtOsRec, magic) == 0 && offsetof(RtOsRec, rank) == 4 &&
                   offsetof(RtOsRec, transport) == 8 && offsetof(RtOsRec, ok) == 12 &&
                   offsetof(RtOsRec, gen_tag) == 16 && offsetof(RtOsRec, shm_name) == 24 &&
                   offsetof(RtOsRec, nonce) == 152 && offsetof(RtOsRec, pid) == 160,
               "RtOsRec layout must match OsRecHdr in .aln");
_Static_assert(RT_OS_HCTL_RECV + RT_OS_REC * RT_OS_MAX_WORLD <= RT_OS_HCTL_BYTES, "setup staging fits the control page");

static void rt_os_reason(RtOsChan *c, const char *r) {
    snprintf(c->reason, sizeof(c->reason), "%s", r);
    snprintf(g_osg.last_reason, sizeof(g_osg.last_reason), "%s", r);
}

/* Local preparation of transport t before exchange 1 (rank 0 creates the host segment). */
static bool rt_os_prepare(RtState *st, RtDistGroup *pg, RtOsChan *c, uint32_t t, RtOsRec *rec) {
    RtOsGeom gm = {0};
    if (os_as_chan_geom(c->W, (int64_t)c->bytes, (int64_t)t, (uint8_t *)&gm, (int64_t)sizeof(gm)) != 0) return false;
    c->slot = (uint64_t)gm.slot;
    c->foff = (uint64_t)gm.foff;
    if (t == RT_OS_T_HOST) {
        c->cslot = (uint64_t)gm.cslot;
        c->roff = (uint64_t)gm.roff;
        c->f2off = (uint64_t)gm.f2off;
        c->nonce_off = (uint64_t)gm.nonce_off;
        c->shm_bytes = (size_t)gm.shm_bytes;
        if (pg->rank != 0) return true;
        if (!rt_dist_shm_rank0_create("/alien-os-", pg->pg_id, g_dist_close_gen[pg->pg_id], c->shm_bytes, 0,
                                      c->shm_name, &c->shm_linked, &c->shm_map)) return false;
        uint64_t nonce = 0;
        FILE *ur = fopen("/dev/urandom", "rb");
        if (!ur || fread(&nonce, sizeof(nonce), 1, ur) != 1) nonce = (uint64_t)rt_fx_now_ns() ^ ((uint64_t)getpid() << 32);
        if (ur) fclose(ur);
        nonce |= 1u;
        memcpy((uint8_t *)c->shm_map + c->nonce_off, &nonce, sizeof(nonce));
        rec->nonce = nonce;
        snprintf(rec->shm_name, sizeof(rec->shm_name), "%s", c->shm_name);
        return true;
    }
    size_t region = (size_t)gm.region_bytes;
    c->preg_bytes = region;
    if (st->cu.cuMemAlloc_v2(&c->preg, region) != CUDA_SUCCESS || !c->preg) {
        c->preg = 0;
        return false;
    }
    if (st->cu.cuMemsetD8Async(c->preg, 0, region, st->cu.stream) != CUDA_SUCCESS) return false;
    if (st->cu.cuStreamSynchronize(st->cu.stream) != CUDA_SUCCESS) return false;
    return g_osg.cuIpcGetMemHandle(&rec->ipc, c->preg) == CUDA_SUCCESS;
}

/* After exchange 1: map the peers' buffers. */
static bool rt_os_open(RtOsChan *c, uint32_t t, const RtOsRec *all, int rank) {
    if (t == RT_OS_T_HOST) {
        if (rank != 0) {
            if (!os_as_shm_name_ok((const uint8_t *)all[0].shm_name, (int64_t)sizeof(all[0].shm_name))) return false;
            snprintf(c->shm_name, sizeof(c->shm_name), "%s", all[0].shm_name);
            int fd = rt_dist_shm_open_verified(c->shm_name, c->shm_bytes, 0);
            if (fd < 0) return false;
            void *m = mmap(NULL, c->shm_bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
            close(fd);
            if (m == MAP_FAILED) return false;
            c->shm_map = m;
            uint64_t tok = 0;
            memcpy(&tok, (uint8_t *)c->shm_map + c->nonce_off, sizeof(tok));
            if (tok == 0 || tok != all[0].nonce) return false;
        }
        if (!c->shm_map || g_osg.cuMemHostRegister(c->shm_map, c->shm_bytes, 0x1u | 0x2u) != CUDA_SUCCESS) return false;
        c->shm_reg = true;
        if (g_osg.cuMemHostGetDevicePointer(&c->shm_dev, c->shm_map, 0) != CUDA_SUCCESS || !c->shm_dev) return false;
        c->rbase = c->shm_dev;
        c->w[0] = c->shm_dev;
        c->nw = 1;
        return true;
    }
    c->rbase = c->preg;
    c->nw = 0;
    for (int q = 0; q < c->W; ++q) {
        if (q == rank) continue;
        CUdeviceptr p = 0;
        if (g_osg.cuIpcOpenMemHandle(&p, all[q].ipc, 1u) != CUDA_SUCCESS || !p) return false;
        c->peer[q] = p;
        c->w[c->nw++] = p;
    }
    return true;
}

/* Undoes a failed transport attempt (both exchanges completed on every rank, so no peer still opens our buffers
 * except through mappings it closes itself). */
static void rt_os_unprepare(RtState *st, RtOsChan *c) {
    RtOsChan t;
    if (w8c_os_chan_detach_transport((uint8_t *)c, (int64_t)sizeof(*c), (uint8_t *)&t, (int64_t)sizeof(t))) {
        rt_os_park_or_free(st, &t); /* never a cuMemFree behind a busy lane (another group's async work) */
    }
}

/* Abstract Unix socket SCM_RIGHTS fd transfer for single-node CUDA multicast POSIX_FD handles (0 /tmp residue). */
static int rt_os_mm_fd_io(int sock, int send_fd) {
    char b = (send_fd >= 0) ? 'M' : 0;
    struct iovec iov = { &b, 1 };
    union {
        char buf[CMSG_SPACE(sizeof(int))];
        struct cmsghdr align;
    } u = {0};
    struct msghdr msg = {0};
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = u.buf;
    msg.msg_controllen = sizeof(u.buf);
    if (send_fd >= 0) {
        struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
        cm->cmsg_level = SOL_SOCKET;
        cm->cmsg_type = SCM_RIGHTS;
        cm->cmsg_len = CMSG_LEN(sizeof(int));
        memcpy(CMSG_DATA(cm), &send_fd, sizeof(int));
        return sendmsg(sock, &msg, MSG_NOSIGNAL) == 1 ? 0 : -1;
    }
    if (recvmsg(sock, &msg, 0) != 1) return -1;
    struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
    if (!cm || cm->cmsg_level != SOL_SOCKET || cm->cmsg_type != SCM_RIGHTS || cm->cmsg_len != CMSG_LEN(sizeof(int))) return -1;
    int fd = -1;
    memcpy(&fd, CMSG_DATA(cm), sizeof(int));
    return fd;
}

static size_t rt_os_align_sz(size_t n, size_t g) {
    return (size_t)os_as_align_sz((int64_t)n, (int64_t)g);
}

static socklen_t rt_os_mm_init_sockaddr(struct sockaddr_un *sa, const char *sname) {
    memset(sa, 0, sizeof(*sa));
    sa->sun_family = AF_UNIX;
    sa->sun_path[0] = '\0'; /* abstract namespace: zero filesystem files */
    size_t slen = strlen(sname);
    if (slen == 0 || slen >= sizeof(sa->sun_path) - 1) return 0;
    memcpy(sa->sun_path + 1, sname, slen);
    return (socklen_t)(offsetof(struct sockaddr_un, sun_path) + 1 + slen);
}

static RtCuMemAllocProp rt_os_mm_alloc_prop(CUdevice dev, uint32_t ht) {
    RtCuMemAllocProp ap = {0};
    ap.type = 1;
    ap.requestedHandleTypes = (int)ht;
    ap.location.type = 1;
    ap.location.id = (int)dev;
    return ap;
}

static size_t rt_os_mm_query_gran(CUdevice dev, int W, size_t bytes, uint32_t ht, size_t def_gran) {
    RtCuMulticastProp mp = { (unsigned int)W, bytes, (unsigned long long)ht, 0 };
    size_t g_min = 0, g_mem = 0;
    /* Use CU_MULTICAST_GRANULARITY_MINIMUM (0) and CU_MEM_ALLOC_GRANULARITY_MINIMUM (0) to avoid multi-100 MiB bloat. */
    if (g_osg.cuMulticastGetGranularity(&g_min, &mp, 0) != CUDA_SUCCESS || g_min == 0) {
        if (def_gran == 0) return 0;
        g_min = 0;
    }
    RtCuMemAllocProp ap = rt_os_mm_alloc_prop(dev, ht);
    if (g_osg.cuMemGetAllocationGranularity(&g_mem, &ap, 0) != CUDA_SUCCESS || g_mem == 0) g_mem = g_min;
    size_t gran = g_min > g_mem ? g_min : g_mem;
    return gran > 0 ? gran : def_gran;
}

static bool rt_os_mm_import_add(RtState *st, RtOsChan *c, void *hptr, int ht) {
    if (g_osg.cuMemImportFromShareableHandle(&c->mc_h, hptr, ht) != CUDA_SUCCESS || !c->mc_h) {
        c->mc_h = 0;
        return false;
    }
    return g_osg.cuMulticastAddDevice(c->mc_h, st->cu.dev) == CUDA_SUCCESS;
}

/* Multicast phase 1 (before Exchange 1): rank 0 creates cuMulticastCreate, exports shareable handle, adds dev 0. */
static bool rt_os_mm_prepare(RtState *st, RtDistGroup *pg, RtOsChan *c, RtOsRec *rec) {
    if (!g_osg.mm_avail || !g_osg.mm_mod) return false;
    RtOsGeom gm = {0};
    if (os_as_chan_geom(c->W, (int64_t)c->bytes, RT_OS_T_MULTIMEM, (uint8_t *)&gm, (int64_t)sizeof(gm)) != 0)
        return false;
    c->slot = (uint64_t)gm.slot;
    c->foff = (uint64_t)gm.foff;
    c->mc_dev = st->cu.dev;
    if (pg->rank != 0) return true;
    uint32_t try_ht[2];
    int ntry = 0;
    if (g_osg.mm_has_posix) try_ht[ntry++] = 0x1u;
    if (g_osg.mm_has_fabric) try_ht[ntry++] = 0x8u;
    size_t min_bytes = (size_t)gm.region_bytes;
    for (int hi = 0; hi < ntry; ++hi) {
        uint32_t ht = try_ht[hi];
        size_t gran = rt_os_mm_query_gran(st->cu.dev, c->W, min_bytes, ht, 0);
        if (gran == 0) continue;
        RtCuMulticastProp mp = { (unsigned int)c->W, rt_os_align_sz(min_bytes, gran), (unsigned long long)ht, 0 };
        RtCuMemHandle mh = 0;
        if (g_osg.cuMulticastCreate(&mh, &mp) != CUDA_SUCCESS || !mh) continue;
        bool ok = (g_osg.cuMulticastAddDevice(mh, st->cu.dev) == CUDA_SUCCESS);
        if (ok && ht == 0x8u) {
            char fbuf[64] = {0};
            ok = (g_osg.cuMemExportToShareableHandle(fbuf, mh, 0x8, 0) == CUDA_SUCCESS);
            if (ok) memcpy(rec->ipc.reserved, fbuf, 64);
        } else if (ok) {
            int exp_fd = -1, ls = -1;
            char sname[64] = {0};
            static _Atomic uint32_t mm_ctr = 0;
            uint32_t mm_id = atomic_fetch_add_explicit(&mm_ctr, 1u, memory_order_relaxed) + 1u;
            int64_t pid_pg = (int64_t)(uint32_t)getpid() | ((int64_t)(uint32_t)pg->pg_id << 32);
            int64_t snlen = w8c_dist_fmt_shm_name((uint8_t *)sname, (int64_t)sizeof(sname),
                                                  (const uint8_t *)"alien-mm-", 9, pid_pg,
                                                  (int64_t)g_dist_close_gen[pg->pg_id], (int64_t)mm_id);
            struct sockaddr_un sa;
            socklen_t alen = (snlen > 0) ? rt_os_mm_init_sockaddr(&sa, sname) : 0;
            ok = (alen > 0 && g_osg.cuMemExportToShareableHandle(&exp_fd, mh, 0x1, 0) == CUDA_SUCCESS && exp_fd >= 0 &&
                  (ls = socket(AF_UNIX, SOCK_STREAM, 0)) >= 0 &&
                  bind(ls, (struct sockaddr *)&sa, alen) == 0 && listen(ls, 16) == 0);
            if (ok) {
                c->mc_sock_fd1 = ls + 1;
                c->mc_exp_fd1 = exp_fd + 1;
                snprintf(rec->shm_name, sizeof(rec->shm_name), "%s", sname);
            } else {
                if (ls >= 0) close(ls);
                if (exp_fd >= 0) close(exp_fd);
            }
        }
        if (!ok) {
            (void)g_osg.cuMemRelease(mh);
            continue;
        }
        c->mc_h = mh;
        c->mc_bytes = mp.size;
        c->mc_htype = ht;
        rec->nonce = (uint64_t)os_as_mm_nonce_pack((int64_t)mp.size, (int64_t)ht);
        return true;
    }
    return false;
}

/* Authenticates AF_UNIX peer via SO_PEERCRED (fail-closed on non-Linux); returns peer PID (> 0) or -1. */
static int32_t rt_os_mm_peer_pid(int cs, uid_t want_uid) {
#if defined(__linux__)
    struct ucred cred;
    socklen_t clen = sizeof(cred);
    if (getsockopt(cs, SOL_SOCKET, SO_PEERCRED, &cred, &clen) == 0 && clen == sizeof(cred) &&
        cred.uid == want_uid && cred.pid > 0) return (int32_t)cred.pid;
#else
    (void)cs;
    (void)want_uid;
#endif
    return -1;
}

/* Multicast phase 1.5 (after Exchange 1, before Exchange 1.5): import handle, add every device, allocate physical mem. */
static bool rt_os_mm_add_and_alloc(RtState *st, RtOsChan *c, const RtOsRec *all, int rank) {
    uint64_t hs[2] = {0, 0};
    if (!os_as_mm_nonce_unpack((int64_t)all[0].nonce, (int64_t)c->foff, (uint8_t *)hs, 16)) return false;
    uint32_t ht = (uint32_t)hs[0];
    c->mc_bytes = (size_t)hs[1];
    c->mc_htype = ht;
    c->mc_dev = st->cu.dev;
    if (ht == 0x1u) {
        uid_t my_uid = getuid();
        if (rank == 0) {
            int ls = c->mc_sock_fd1 - 1, exp_fd = c->mc_exp_fd1 - 1, served = 0;
            bool ok = (ls >= 0 && exp_fd >= 0);
            uint32_t served_mask = 0u;
            int64_t dl = rt_fx_now_ns() + 3000000000LL;
            while (ok && served < c->W - 1) {
                int64_t rem = (dl - rt_fx_now_ns()) / 1000000LL;
                if (rem <= 0) { ok = false; break; }
                struct pollfd pfd = { ls, POLLIN, 0 };
                if (poll(&pfd, 1, (int)(rem > 500 ? 500 : rem)) <= 0) continue;
                int cs = accept(ls, NULL, NULL);
                if (cs < 0) continue;
                int32_t ppid = rt_os_mm_peer_pid(cs, my_uid);
                int mr = (ppid > 0)
                    ? (int)os_as_mm_match_peer_pid((const uint8_t *)all, (int64_t)((size_t)c->W * RT_OS_REC),
                                                   c->W, (int64_t)served_mask, (int64_t)ppid)
                    : -1;
                if (mr < 0) {
                    close(cs);
                    continue;
                }
                bool sent = (rt_os_mm_fd_io(cs, exp_fd) == 0);
                close(cs);
                if (!sent) { ok = false; break; }
                served_mask |= (1u << mr);
                served++;
            }
            rt_os_mm_close_fds(c);
            if (!ok) return false;
        } else {
            if (!all[0].shm_name[0] || memchr(all[0].shm_name, '\0', sizeof(all[0].shm_name)) == NULL || all[0].pid <= 0) return false;
            struct sockaddr_un sa;
            socklen_t alen = rt_os_mm_init_sockaddr(&sa, all[0].shm_name);
            int cs = alen > 0 ? socket(AF_UNIX, SOCK_STREAM, 0) : -1;
            if (cs < 0) return false;
            struct timeval tv = { 2, 0 };
            (void)setsockopt(cs, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
            bool conn = false;
            for (int tries = 0; tries < 200; ++tries) {
                if (connect(cs, (struct sockaddr *)&sa, alen) == 0) { conn = true; break; }
                struct timespec sl = { 0, 10000000L };
                nanosleep(&sl, NULL);
            }
            int imp_fd = (conn && rt_os_mm_peer_pid(cs, my_uid) == all[0].pid) ? rt_os_mm_fd_io(cs, -1) : -1;
            close(cs);
            if (imp_fd < 0) return false;
            bool imp_ok = rt_os_mm_import_add(st, c, (void *)(uintptr_t)(unsigned int)imp_fd, 0x1);
            close(imp_fd);
            if (!imp_ok) return false;
        }
    } else if (rank != 0) {
        char fbuf[64];
        memcpy(fbuf, all[0].ipc.reserved, 64);
        if (!rt_os_mm_import_add(st, c, (void *)fbuf, 0x8)) return false;
    }
    RtCuMemAllocProp ap = rt_os_mm_alloc_prop(st->cu.dev, ht);
    if (g_osg.cuMemCreate(&c->mc_phys_h, c->mc_bytes, &ap, 0) != CUDA_SUCCESS || !c->mc_phys_h) {
        c->mc_phys_h = 0;
        return false;
    }
    return true;
}

static bool rt_os_mm_map_va(RtCuMemHandle mh, size_t bytes, size_t gran, const RtCuMemAccessDesc *desc,
                            CUdeviceptr *out_va) {
    if (g_osg.cuMemAddressReserve(out_va, bytes, gran, 0, 0) != CUDA_SUCCESS || !*out_va) {
        *out_va = 0;
        return false;
    }
    if (g_osg.cuMemMap(*out_va, bytes, 0, mh, 0) != CUDA_SUCCESS) {
        (void)g_osg.cuMemAddressFree(*out_va, bytes);
        *out_va = 0;
        return false;
    }
    return g_osg.cuMemSetAccess(*out_va, bytes, desc, 1) == CUDA_SUCCESS;
}

/* Multicast phase 2 (only after Exchange 1.5 proved ALL W devices were added): bind physical mem, map UC & MC VAs, zero. */
static bool rt_os_mm_bind_and_map(RtState *st, RtOsChan *c) {
    if (g_osg.cuMulticastBindMem(c->mc_h, 0, c->mc_phys_h, 0, c->mc_bytes, 0) != CUDA_SUCCESS) return false;
    c->mc_bound = true;
    size_t gran = rt_os_mm_query_gran(st->cu.dev, c->W, c->mc_bytes, c->mc_htype, 2u * 1024u * 1024u);
    RtCuMemAccessDesc desc = { { 1, (int)st->cu.dev }, 3 };
    if (!rt_os_mm_map_va(c->mc_phys_h, c->mc_bytes, gran, &desc, &c->uc_va) ||
        !rt_os_mm_map_va(c->mc_h, c->mc_bytes, gran, &desc, &c->mc_va)) {
        return false;
    }
    return st->cu.cuMemsetD8Async(c->uc_va, 0, c->mc_bytes, st->cu.stream) == CUDA_SUCCESS &&
           st->cu.cuStreamSynchronize(st->cu.stream) == CUDA_SUCCESS;
}

/* Runs one confirmation all-gather round (Phase 1.5 or Phase 2) and verifies unanimous ok. Returns -1 on exchange fail, 0/1 on verdict. */
static int rt_os_confirm_exchange(RtState *st, RtDistGroup *pg, RtOsChan *c, uint32_t t, uint64_t gtag,
                                  bool local_ok, char *ec, char *eb, size_t ebsz) {
    RtOsRec r;
    (void)os_as_rec_init((uint8_t *)&r, (int64_t)sizeof(r), pg->rank,
                         (int64_t)t | ((local_ok ? 1LL : 0LL) << 16), (int64_t)c->bytes, 0);
    if (!rt_os_allgather(st, pg, &r, ec, eb, ebsz)) return -1;
    const uint8_t *all = (const uint8_t *)g_osg.gstage + RT_OS_HCTL_RECV;
    return os_as_rec_verify(all, (int64_t)(sizeof(RtOsRec) * (size_t)c->W), c->W | (1LL << 16),
                            (int64_t)t, (int64_t)gtag) != 0 ? 1 : 0;
}

/* Collective channel setup (see the header comment). Never fails the caller: errors only disable the path. */
static void rt_os_setup(RtState *st, RtDistGroup *pg, char *errcode, char *errbuf, size_t errsz) {
    RtOsChan *c = &g_os[pg->pg_id];
    if (c->state != RT_OS_NONE || c->hctl) rt_os_close_chan(st, c);
    (void)w8c_os_setup_init_chan((uint8_t *)c, (int64_t)sizeof(*c), (int64_t)g_dist_close_gen[pg->pg_id],
                                 (int64_t)pg->world_size | ((int64_t)pg->rank << 16), (int64_t)pg->fx_os_bytes);
    g_osg.st = st;
    g_osg.n_setups++;
    if (rt_dist_fault_take(RT_DIST_FAULT_ONESHOT_SETUP_SKIP, pg->rank)) {
        /* Test only: this rank dies in the setup (its communicator goes away, no exchange joined). */
        rt_os_reason(c, "fault");
        rt_nccl_abort_comm(pg);
        rt_dist_abort_group(pg);
        if (errcode && errbuf) {
            snprintf(errcode, 64, "ERR_DIST_FAULT_INJECTED");
            snprintf(errbuf, errsz, "injected: crashed out of the one-shot channel setup (DIST_FAULT oneshot_setup_skip)");
        }
        return;
    }
    char ec[64] = {0}, eb[256] = {0};
    /* Per-channel control words; a local failure still joins both exchanges (through the shared setup buffers that
     * advertising a non-zero threshold required) and votes ok = 0, so every rank agrees on the outcome. */
    bool common = g_osg.gscratch && g_osg.gstage &&
                  st->cu.cuMemAlloc_v2(&c->ctl, 256) == CUDA_SUCCESS && c->ctl &&
                  g_osg.cuMemHostAlloc(&c->hctl, RT_OS_HCTL_BYTES, 0x2u /* DEVICEMAP */) == CUDA_SUCCESS && c->hctl &&
                  g_osg.cuMemHostGetDevicePointer(&c->hctl_dev, c->hctl, 0) == CUDA_SUCCESS;
    if (!g_osg.gscratch || !g_osg.gstage) {
        /* Unreachable: a rank advertises a non-zero threshold only with the shared buffers allocated. */
        rt_os_reason(c, "alloc");
        rt_os_close_chan(st, c);
        c->state = RT_OS_FAILED;
        c->gen = g_dist_close_gen[pg->pg_id];
        return;
    }
    if (c->hctl) memset(c->hctl, 0, RT_OS_HCTL_BYTES);
    static const uint64_t ctl0[8] = { 1u, 0u, 0u, 0u, 0u, 0u, 0u, 0u }; /* epoch 1, done 0, poison 0, arrived 0 */
    bool ctl_ok = common && st->cu.cuMemcpyHtoDAsync_v2(c->ctl, ctl0, sizeof(ctl0), st->cu.stream) == CUDA_SUCCESS;
    uint32_t cand[3] = {0};
    uint32_t mask = pg->fx_os_tmask;
    int ncand =
        (int)os_as_build_cands((int64_t)mask, rt_os_prefer_p2p(st) ? 1 : 0, (uint8_t *)cand, (int64_t)sizeof(cand));
    const char *why = "transport";
    for (int ci = 0; ci < ncand; ++ci) {
        uint32_t t = cand[ci];
        c->bytes = (uint32_t)os_as_fallback_bytes((int64_t)t, (int64_t)mask, (int64_t)c->bytes);
        c->slot = (uint64_t)os_as_align_sz((int64_t)c->bytes, 256);
        RtOsRec rec;
        uint64_t gtag = (uint64_t)os_as_rec_init((uint8_t *)&rec, (int64_t)sizeof(rec), pg->rank, (int64_t)t,
                                                 (int64_t)c->bytes, (int64_t)getpid());
        bool fault = ci == 0 && rt_dist_fault_take(RT_DIST_FAULT_ONESHOT_SETUP, pg->rank);
        bool lok = ctl_ok && !fault &&
                   (t == RT_OS_T_MULTIMEM ? rt_os_mm_prepare(st, pg, c, &rec) : rt_os_prepare(st, pg, c, t, &rec));
        rec.ok = lok ? 1u : 0u;
        if (!rt_os_allgather(st, pg, &rec, ec, eb, sizeof(eb))) {
            why = "exchange";
            rt_os_unprepare(st, c);
            break;
        }
        const RtOsRec *all = (const RtOsRec *)((uint8_t *)g_osg.gstage + RT_OS_HCTL_RECV);
        RtOsRec *copy = (RtOsRec *)malloc(sizeof(RtOsRec) * (size_t)c->W);
        if (copy) memcpy(copy, all, sizeof(RtOsRec) * (size_t)c->W);
        int64_t v1 = copy ? os_as_rec_verify((const uint8_t *)copy, (int64_t)(sizeof(RtOsRec) * (size_t)c->W), c->W,
                                             (int64_t)t, (int64_t)gtag)
                          : 0;
        bool all1 = (v1 == 2);
        bool oko = false;
        if (t == RT_OS_T_MULTIMEM) {
            bool add_ok = all1 && rt_os_mm_add_and_alloc(st, c, copy, pg->rank);
            free(copy);
            int v15 = rt_os_confirm_exchange(st, pg, c, t, gtag, add_ok, ec, eb, sizeof(eb));
            if (v15 < 0) {
                why = "exchange";
                rt_os_unprepare(st, c);
                break;
            }
            oko = (v15 > 0) && rt_os_mm_bind_and_map(st, c);
        } else {
            oko = all1 && rt_os_open(c, t, copy, pg->rank);
            free(copy);
        }
        int v2 = rt_os_confirm_exchange(st, pg, c, t, gtag, oko, ec, eb, sizeof(eb));
        if (v2 < 0) {
            why = "exchange";
            rt_os_unprepare(st, c);
            break;
        }
        if (c->shm_linked) {
            shm_unlink(c->shm_name);
            c->shm_linked = false;
        }
        int64_t verd = w8c_os_setup_verdict((int64_t)t, all1 ? 1 : 0, v2 > 0 ? 1 : 0);
        if (verd == 0) {
            c->transport = t;
            c->two = t == RT_OS_T_HOST ? pg->fx_os_two : 0u;
            c->state = RT_OS_READY;
            g_osg.last_transport = t;
            rt_os_reason(c, "none");
            return;
        }
        static const char *const vwhys[7] = {
            "none", "mm_prepare", "mm_map", "host_prepare", "p2p_prepare", "host_map", "p2p_open"
        };
        why = (verd >= 1 && verd <= 6) ? vwhys[verd] : "transport";
        rt_os_unprepare(st, c);
    }
    rt_os_reason(c, ncand == 0 ? "transport" : why);
    rt_os_close_chan(st, c);
    c->state = RT_OS_FAILED;
    c->gen = g_dist_close_gen[pg->pg_id];
    snprintf(c->reason, sizeof(c->reason), "%s", g_osg.last_reason);
    if (ec[0] && errcode && errbuf) { /* a setup exchange failed: its communicator is aborted (see rt_os_after_exchange) */
        snprintf(errcode, 64, "%s", ec);
        snprintf(errbuf, errsz, "one-shot channel setup (pg %d): %s", pg->pg_id, eb);
    }
}

/* rt_fx_exchange hook, at the end of a verified exchange (agreed state just updated identically everywhere). Never in
 * a graph header exchange (CGRAPH_END verification / CGRAPH_RUN: the op code is verified identical, so every rank
 * skips together): a setup failure there must not reach a graph launch. Returns false iff the setup aborted the
 * group's communicator (a setup all-gather failed): the caller's exchange then fails with that error, so no caller
 * goes on to use the aborted communicator (review HIGH-1). */
static bool rt_os_after_exchange(RtState *st, RtDistGroup *pg, int op_code, char *errcode, char *errbuf, size_t errsz) {
    if (!pg) return true;
    int id = pg->pg_id;
    bool tried = (id >= 0 && id < RT_MAX_DIST_GROUPS && g_os[id].gen == g_dist_close_gen[id] && g_os[id].state != RT_OS_NONE);
    RtOsAfterExIn q = { id, pg->aborted ? 1 : 0, pg->nccl_comm ? 1 : 0, op_code, (int64_t)pg->fx_graph_ok,
                        (int64_t)pg->fx_os_bytes, (int64_t)pg->fx_os_tmask, pg->world_size,
                        st->cu.is_capturing ? 1 : 0, tried ? 1 : 0 };
    if (!os_as_after_exchange_needed((const uint8_t *)&q, (int64_t)sizeof(q))) return true;
    rt_os_setup(st, pg, errcode, errbuf, errsz);
    if (pg->aborted || !pg->nccl_comm) {
        if (errcode && !errcode[0]) rt_op_errf(errcode, errbuf, errsz, "ERR_DIST_GROUP_ABORTED", "one-shot channel setup aborted pg %d", pg->pg_id);
        return false;
    }
    return true;
}

/* Block count of a one-shot launch: a pure function of (bytes, transport), identical on every rank. */
static unsigned rt_os_blocks(uint32_t transport, size_t bytes) {
    return (unsigned)os_as_blocks((int64_t)transport, (int64_t)bytes);
}

/* True iff a captured all-reduce of (bytes, dtype, op) takes the one-shot / multimem kernel on this group.
 * Agreed inputs only (channel state, threshold, the verified record); pointer alignment is always 256 B. */
static RtOsChan *rt_os_eligible(const RtDistGroup *pg, size_t bytes, int alien_dtype, int red_op,
                                CUdeviceptr in, CUdeviceptr out) {
    RtOsChan *c = rt_os_chan(pg);
    RtOsEligIn q = { c ? 1 : 0, c ? (int64_t)c->transport : 0, c ? (int64_t)c->bytes : 0, (int64_t)bytes,
                     alien_dtype, red_op, (int64_t)in, (int64_t)out, c ? c->W : 0 };
    return os_as_eligible((const uint8_t *)&q, (int64_t)sizeof(q)) ? c : NULL;
}

/* Device deadline of one spin: the group timeout + 1 s (the launch-wait cap for timeout 0). */
static int64_t rt_dg_timeout_ms(const RtDistGroup *pg); /* rt_dist_graph.h */
static uint64_t rt_os_tmo_ns(const RtDistGroup *pg) {
    return (uint64_t)os_as_tmo_ns(rt_dg_timeout_ms(pg), rt_nccl_launch_wait_ms());
}

/* Unified W5+W6: true iff a one-shot-eligible all-reduce of `bytes` takes the two-shot kernel: host transport,
 * W >= 3, a whole number of 16-byte units, at least the agreed channel crossover c->two (negotiated via RtFxHdr.os_two
 * from DIST_TWOSHOT / ALIEN_ML_DIST_TWOSHOT_BYTES / rt_ts_default_bytes). */
static bool rt_os_twoshot(const RtDistGroup *pg, const RtOsChan *c, size_t bytes) {
    (void)pg;
    RtOsEligIn q = {c ? 1 : 0,   c ? (int64_t)c->transport : 0, c ? (int64_t)c->bytes : 0, (int64_t)bytes, 0, 0, 0, 0,
                    c ? c->W : 0};
    return os_as_twoshot((const uint8_t *)&q, (int64_t)sizeof(q), c ? (int64_t)c->cslot : 0,
                         (g_osg.ts_f32 && g_osg.ts_bf16) ? 1 : 0, c ? (int64_t)c->two : 0) != 0;
}

/* Wave 6 / W7 R2: block count of a two-shot launch, a pure function of bytes (and of the session's agreed ts_cap,
 * 0 = default 32): one block per 16 KiB, 1 to cap. A narrow grid keeps an all-reduce that runs concurrently with
 * GEMMs (Llama-3 mb=2 comm branch) from stalling them; the capture folds ts_cap into RtDgRec.aux, and keeping it on
 * RtState avoids cross-session data races when multiple contexts capture concurrently. */
static unsigned rt_ts_blocks(size_t bytes, unsigned ts_cap) {
    return (unsigned)os_as_ts_blocks((int64_t)bytes, (int64_t)ts_cap);
}

/* Wave 6: enqueues one two-shot all-reduce on stream s (capture). */
static bool rt_ts_launch(RtState *st, const RtDistGroup *pg, RtOsChan *c, CUdeviceptr in, CUdeviceptr out,
                         size_t bytes, int alien_dtype, int red_op, CUstream s) {
    CUfunction fn = alien_dtype == (int)DT_BF16 ? g_osg.ts_bf16 : g_osg.ts_f32;
    if (!fn) return false;
    uint32_t units = (uint32_t)(bytes / 16u), rank = (uint32_t)c->rank, W = (uint32_t)c->W, op = (uint32_t)red_op;
    uint64_t slot = c->slot, cslot = c->cslot, foff = c->foff, roff = c->roff, f2off = c->f2off, tmo = rt_os_tmo_ns(pg);
    CUdeviceptr base = c->shm_dev, ctl = c->ctl, hctl = c->hctl_dev;
    void *params[15] = { &in, &out, &base, &ctl, &hctl, &units, &slot, &cslot, &foff, &roff, &f2off, &tmo,
                         &rank, &W, &op };
    if (st->cu.cuLaunchKernel(fn, rt_ts_blocks(bytes, st->cu.ts_cap), 1u, 1u, 256u, 1u, 1u, 0, s, params, NULL) != CUDA_SUCCESS)
        return false;
    g_osg.n_ts_captured++;
    return true;
}

/* Enqueues one one-shot or NVSwitch-5 multimem all-reduce on stream s (capture). */
static bool rt_os_launch(RtState *st, const RtDistGroup *pg, RtOsChan *c, CUdeviceptr in, CUdeviceptr out,
                         size_t numel, int alien_dtype, int red_op, CUstream s) {
    if (c->transport == RT_OS_T_MULTIMEM) {
        uint64_t foff = c->foff, tmo = rt_os_tmo_ns(pg);
        uint32_t W = (uint32_t)c->W;
        CUdeviceptr uc = c->uc_va, mc = c->mc_va, ctl = c->ctl, hctl = c->hctl_dev;
        if (numel == 0) {
            if (!g_osg.mm_bar) return false;
            void *bp[7] = { &uc, &mc, &ctl, &hctl, &foff, &tmo, &W };
            return st->cu.cuLaunchKernel(g_osg.mm_bar, 1u, 1u, 1u, 1u, 1u, 1u, 0, s, bp, NULL) == CUDA_SUCCESS;
        }
        CUfunction mm_fn = alien_dtype == (int)DT_BF16 ? g_osg.mm_bf16 : g_osg.mm_f32;
        if (!mm_fn) return false;
        size_t bytes = numel * (alien_dtype == (int)DT_BF16 ? 2u : 4u);
        uint64_t n = (uint64_t)numel, slot = c->slot;
        uint32_t op = (uint32_t)red_op;
        void *mp[12] = { &in, &out, &uc, &mc, &ctl, &hctl, &n, &slot, &foff, &tmo, &W, &op };
        unsigned nb = rt_os_blocks(RT_OS_T_MULTIMEM, bytes);
        return st->cu.cuLaunchKernel(mm_fn, nb, 1u, 1u, 1024u, 1u, 1u, 0, s, mp, NULL) == CUDA_SUCCESS;
    }
    CUfunction fn = alien_dtype == (int)DT_BF16 ? g_osg.fn_bf16 : g_osg.fn_f32;
    if (!fn) return false;
    size_t bytes = numel * (alien_dtype == (int)DT_BF16 ? 2u : 4u);
    uint64_t n = (uint64_t)numel, slot = c->slot, foff = c->foff, tmo = rt_os_tmo_ns(pg);
    uint32_t rank = (uint32_t)c->rank, W = (uint32_t)c->W, nw = c->nw, op = (uint32_t)red_op, vec = 1u;
    CUdeviceptr ctl = c->ctl, hctl = c->hctl_dev, rbase = c->rbase;
    CUdeviceptr w[8];
    memcpy(w, c->w, sizeof(w));
    void *params[22] = { &in, &out, &rbase, &w[0], &w[1], &w[2], &w[3], &w[4], &w[5], &w[6], &w[7],
                         &ctl, &hctl, &n, &slot, &foff, &tmo, &rank, &W, &nw, &op, &vec };
    unsigned nb = rt_os_blocks(c->transport, bytes);
    return st->cu.cuLaunchKernel(fn, nb, 1u, 1u, 256u, 1u, 1u, 0, s, params, NULL) == CUDA_SUCCESS;
}

/* rt_dist_graph_wait hooks. Error word of pg's channel (0 = none). */
static uint32_t rt_os_error(const RtDistGroup *pg) {
    const RtOsChan *c = rt_os_chan(pg);
    return c ? rt_os_hwords(c)[1] : 0u;
}

static void rt_os_raise_abort(const RtDistGroup *pg) {
    const RtOsChan *c = rt_os_chan(pg);
    if (c) rt_os_hwords(c)[0] = 1u;
}

/* C4 coordinator: host progress words of pg's channel (rt_dist_oneshot_ptx.h): *entered / *done = epoch of the last
 * one-shot launch that passed its poison check / that completed. Returns false without a channel. */
static bool rt_os_progress(const RtDistGroup *pg, uint64_t *entered, uint64_t *done) {
    const RtOsChan *c = rt_os_chan(pg);
    if (!c || !c->hctl) return false;
    const volatile uint64_t *w = (const volatile uint64_t *)((const uint8_t *)c->hctl + 64);
    *entered = w[0];
    *done = w[1];
    return true;
}

/* ALIEN_ML_DIST_ONESHOT_MARKS=1 keeps the two replay marks around captured one-shot collectives (C3 clocking, for
 * A/B measurement); by default they carry none and the replay wait clocks them from the host progress words. Local
 * (it changes no kernel and no record). */
static bool rt_os_marks_env(void) {
    static _Atomic int v = -1;
    int cur = atomic_load_explicit(&v, memory_order_relaxed);
    if (cur < 0) {
        const char *e = getenv("ALIEN_ML_DIST_ONESHOT_MARKS");
        cur = (e && strcmp(e, "1") == 0) ? 1 : 0;
        atomic_store_explicit(&v, cur, memory_order_relaxed);
    }
    return cur == 1;
}

static const char *rt_os_errname(uint32_t e) {
    return e == 1u ? "host abort" : (e == 2u ? "device deadline" : (e == 3u ? "channel poisoned" : "error"));
}

static void rt_os_graph_reset(int gid) {
    if (gid > 0 && gid < RT_MAX_CGRAPHS) g_os_gcolls[gid] = 0;
}

static inline int rt_os_ready_groups(void) {
    int n = 0;
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) {
        if (g_os[i].state == RT_OS_READY && g_os[i].gen == g_dist_close_gen[i] && rt_dist_group_live(i)) n++;
    }
    return n;
}

/* DIST_PG_INFO fields. */
static void rt_os_pg_info(RtState *st, const RtDistGroup *pg, char *buf, size_t sz) {
    const RtOsChan *c = &g_os[pg->pg_id];
    W8cOsPgInfo info;
    (void)w8c_os_pg_info_pack((const uint8_t *)c, (int64_t)sizeof(*c), (int64_t)g_dist_close_gen[pg->pg_id],
                              (int64_t)pg->fx_os_bytes, (uint8_t *)&info, (int64_t)sizeof(info));
    static const char *const whys[4] = {"graph_off", "off_or_hosts_differ", "transport_mismatch", "pending"};
    int64_t wi = os_as_pg_info_why((int64_t)pg->fx_graph_ok, (int64_t)pg->fx_os_bytes, (int64_t)pg->fx_os_tmask);
    const char *why = (wi >= 0 && wi < 4) ? whys[wi] : "pending";
    const char *rsn = info.use_chan_reason == 1 ? c->reason : (info.use_chan_reason == 2 ? "none" : why);
    snprintf(buf, sz, " oneshot=%d oneshot_bytes=%u oneshot_req=%u oneshot_tmask=%u oneshot_transport=%s oneshot_reason=%s"
             " twoshot_bytes=%u mc_bytes=%zu",
             (int)info.ready, (unsigned)info.bytes, rt_os_cfg_bytes(st, pg), pg->fx_os_tmask,
             info.ready ? rt_os_tname((uint32_t)info.transport) : "none", rsn,
             (unsigned)info.twoshot_bytes, (size_t)info.mc_bytes);
}

/* persist-dist C5: a native engine's default threshold for a group it drives (the TP=4 Llama-3 whole-step graph),
 * applied exactly like DIST_ONESHOT <pg> <bytes>, but only while it can still take effect and nothing was configured:
 * no ALIEN_ML_DIST_ONESHOT_BYTES in the environment, no DIST_ONESHOT override for this group, and no channel set up (or
 * failed) for it yet. Local: it is negotiated (minimum over ranks) at the next verified exchange like any override, so
 * the group always agrees. Returns true if applied. */
static bool rt_os_engine_default(RtState *st, const RtDistGroup *pg, int64_t bytes) {
    if (!pg) return false;
    int id = pg->pg_id;
    const char *env = getenv("ALIEN_ML_DIST_ONESHOT_BYTES");
    bool tried =
        (id >= 0 && id < RT_MAX_DIST_GROUPS && g_os[id].gen == g_dist_close_gen[id] && g_os[id].state != RT_OS_NONE);
    int64_t clamped = os_as_engine_default(id, bytes, (env && *env) ? 1 : 0, rt_os_override(pg) ? 1 : 0, tried ? 1 : 0);
    if (clamped < 0) return false;
    rt_os_resolve(st);
    g_os_req_bytes[id] = clamped;
    g_os_req_mask[id] = -1;
    g_os_req_gen[id] = g_dist_close_gen[id] + 1u;
    return true;
}

/* DIST_ONESHOT <pg> <bytes|-1> [auto|host|p2p|multimem]: this rank's per-group threshold / transport override (negotiated
 * at the next verified exchange; -1 = follow ALIEN_ML_DIST_ONESHOT_BYTES). Must come before the channel is set up
 * (the first verified exchange after graph collectives are negotiated); later changes only affect the advertised
 * value. Payload: the DIST_PG_INFO one-shot fields. */
static int rt_os_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks, char *payload, size_t payload_sz,
                              char *errcode, char *errbuf, size_t errsz) {
    if (strncmp(verb, "DIST_", 5) != 0 || (verb[5] != 'O' && verb[5] != 'T')) return 0;
    char tbuf[512];
    char *pbuf = tbuf;
    size_t tlen = 0;
    uint32_t spans[8] = {0};
    bool packed = rt_w8c_pack_toks(toks, ntoks, tbuf, sizeof(tbuf), &pbuf, &tlen, spans, 4);
    W8cVerbCmd cmd;
    int64_t vid = w8c_os_parse_verb((const uint8_t *)verb, (int64_t)strlen(verb),
                                    (const uint8_t *)pbuf, (int64_t)tlen,
                                    (const uint8_t *)spans, (int64_t)sizeof(spans),
                                    packed ? ntoks : -1,
                                    (uint8_t *)&cmd, (int64_t)sizeof(cmd));
    if (pbuf != tbuf) free(pbuf);
    if (vid == 0) return 0;
    static const char *const errs[3] = {
        "DIST_TS_CAP expects cap in 0..32",
        "DIST_TWOSHOT expects pg bytes|-1",
        "DIST_ONESHOT expects pg bytes|-1 [auto|host|p2p|multimem]"
    };
    int64_t val = 0;
    int64_t lo = (vid == 1) ? 0 : -1;
    int64_t hi = (vid == 1) ? 32 : ((vid == 2) ? ((int64_t)RT_OS_LIMIT_BYTES + 1) : INT64_MAX);
    const char *vtok = (vid == 1) ? toks[3] : (vid > 0 ? toks[4] : NULL);
    if (vid < 0 || !os_as_parse_i64_bound((const uint8_t *)vtok, (int64_t)strlen(vtok), lo, hi, (uint8_t *)&val, 8)) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "%s", errs[(vid < 0 ? -vid : vid) - 1]);
        return -1;
    }
    if (vid == 1) {
        st->cu.ts_cap = (unsigned)val;
        snprintf(payload, payload_sz, "%u", st->cu.ts_cap);
        return 1;
    }
    uint32_t m = (vid == 3 && cmd.a2) ? rt_os_parse_mask(toks[5]) : (RT_OS_T_HOST | RT_OS_T_P2P | RT_OS_T_MULTIMEM);
    if (vid == 3 && cmd.a2 && m == 0) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "%s", errs[2]);
        return -1;
    }
    int pg_id = (int)cmd.pg_id;
    if (!rt_dist_group_live(pg_id)) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid or inactive pg_id %d", pg_id);
        return -1;
    }
    if (vid == 2) {
        rt_os_resolve(st);
        g_ts_req_bytes[pg_id] = val;
        g_ts_req_gen[pg_id] = g_dist_close_gen[pg_id] + 1u;
    } else {
        g_os_req_bytes[pg_id] = val;
        g_os_req_mask[pg_id] = cmd.a2 ? (int32_t)m : -1;
        g_os_req_gen[pg_id] = g_dist_close_gen[pg_id] + 1u;
    }
    rt_os_pg_info(st, &g_dist_groups[pg_id], payload, payload_sz);
    if (payload[0] == ' ') memmove(payload, payload + 1, strlen(payload));
    return 1;
}

#include "rt_dist_hostred.h" /* Wave 7: host-reduced eager all-reduce (opt-in) */

#endif /* ALIEN_ML_RT_DIST_ONESHOT_H */
