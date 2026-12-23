#ifndef ALIEN_ML_RT_NCCL_OPT_H
#define ALIEN_ML_RT_NCCL_OPT_H

/* rt_nccl_opt.h -- 4-GPU collective fast paths and leak accounting (persist-dist C1).
 *
 *  - DIST_ALLREDUCE_MULTI <pg> <seq> <op> <n> <in_csv> [<out_csv>]: fused multi-tensor synchronous
 *    all-reduce. The n tensors (one dtype) are packed into one pooled flat buffer, reduced by ONE
 *    S7 schedule preflight plus ONE ncclAllReduce, and unpacked in place (or into the given
 *    pre-allocated outputs). A DDP / TP step with k small gradients therefore pays one preflight
 *    and one NCCL launch instead of k of each, which dominates small-message latency on PCIe PHB.
 *    The preflight record carries the padded flat numel and a hash of the per-tensor sizes, so
 *    ranks that partition the same total differently fail with ERR_DIST_SCHEDULE_MISMATCH.
 *    Pack and unpack are ONE kernel launch each on real CUDA (persist-dist C2): alien_multi_copy
 *    walks a device descriptor table (dst, src, nbytes, zero_tail per tensor) uploaded with one
 *    cuMemcpyHtoDAsync. Each tensor starts at a 16-byte aligned offset of the flat buffer (the
 *    padding is zero-filled, reduced and discarded); the layout depends only on the per-tensor
 *    sizes, so every rank agrees whichever copy path it takes. Mock CUDA keeps per-tensor D2D
 *    copies, host sessions memcpy; ALIEN_ML_MULTI_PACK_KERNEL=0 forces the D2D copies.
 *    persist-dist C4 (c4-gcoll): inside CUDA Graph capture (rt_dist_graph.h model) the pack kernel, the single
 *    all-reduce over the packed buffer (rt_dg_enqueue_allreduce) and the unpack kernel are captured on the
 *    session stream between two replay marks. The descriptor table and the flat staging buffer live in ONE
 *    graph-owned device block (rt_cgraph_pin: released only with the graph, never aliased while its exec
 *    exists); the table is written once at capture time through a private non-blocking upload stream (a
 *    local host-to-device copy, bounded; the legacy stream would implicitly sync with the capturing one).
 *    The record carries the padded flat numel, dtype, meta3 and the partition (tensor count + 64-bit hash of
 *    the sizes), so a different partition fails CGRAPH_END on every rank.
 *  - rt_count_open_fds: open fd count of this process, reported by INFO as open_fds= so soak
 *    tests can assert zero leaked fds (TCP ring / listen sockets, fast-IPC memfds, NCCL proxy
 *    sockets) across DIST_INIT / DIST_SPLIT / DIST_DESTROY cycles.
 *
 * Included by alien_ml_rt.c after rt_cuda_streams.h (reuses its handle-list parser); the session
 * teardown calls rt_nccl_opt_shutdown before rt_cuda_shutdown. */

#include <dirent.h>

#ifndef ALIEN_ML_HAVE_DIST_LLM_LEAVES
#error "rt_nccl_opt.h requires -DALIEN_ML_HAVE_DIST_LLM_LEAVES and rt_dist_llm_leaves.o"
#endif

#ifndef RT_NCCL_MULTI_MAX
#define RT_NCCL_MULTI_MAX 512
#endif

typedef struct {
    uint64_t out_ptr, in_dev, out_dev;
    int64_t in_numel, out_numel;
    uint64_t in_nbytes, flags;
} DllmNcclSlotMeta;
typedef struct {
    int64_t red_op, ndt, dtype, es, total_numel, pad_bytes, flat_numel, nd, max_bytes, sizes_hash29, meta3, aux_hash64,
        err_idx, err_idx2;
} DllmNcclMultiPlan;
typedef struct {
    int64_t gx, table_bytes, table_round;
} DllmNcclGridOut;
#define NM_O(T, f, o) (offsetof(T, f) == (o))
_Static_assert(sizeof(DllmNcclSlotMeta) == 56 && NM_O(DllmNcclSlotMeta, out_ptr, 0) &&
               NM_O(DllmNcclSlotMeta, in_dev, 8) && NM_O(DllmNcclSlotMeta, out_dev, 16) &&
               NM_O(DllmNcclSlotMeta, in_numel, 24) && NM_O(DllmNcclSlotMeta, out_numel, 32) &&
               NM_O(DllmNcclSlotMeta, in_nbytes, 40) && NM_O(DllmNcclSlotMeta, flags, 48) &&
               sizeof(DllmNcclGridOut) == 24 && NM_O(DllmNcclGridOut, gx, 0) &&
               NM_O(DllmNcclGridOut, table_bytes, 8) && NM_O(DllmNcclGridOut, table_round, 16) &&
               sizeof(DllmNcclMultiPlan) == 112 && NM_O(DllmNcclMultiPlan, red_op, 0) &&
               NM_O(DllmNcclMultiPlan, ndt, 8) && NM_O(DllmNcclMultiPlan, dtype, 16) &&
               NM_O(DllmNcclMultiPlan, es, 24) && NM_O(DllmNcclMultiPlan, total_numel, 32) &&
               NM_O(DllmNcclMultiPlan, pad_bytes, 40) && NM_O(DllmNcclMultiPlan, flat_numel, 48) &&
               NM_O(DllmNcclMultiPlan, nd, 56) && NM_O(DllmNcclMultiPlan, max_bytes, 64) &&
               NM_O(DllmNcclMultiPlan, sizes_hash29, 72) && NM_O(DllmNcclMultiPlan, meta3, 80) &&
               NM_O(DllmNcclMultiPlan, aux_hash64, 88) && NM_O(DllmNcclMultiPlan, err_idx, 96) &&
               NM_O(DllmNcclMultiPlan, err_idx2, 104), "DllmNccl ABI pin");
#undef NM_O

extern int64_t dllm_as_nccl_pack_round(int64_t);
extern int64_t dllm_as_nccl_multi_validate(int64_t, const uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t dllm_as_nccl_build_desc_table(const uint8_t *, int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);

/* Returns the number of open fds of this process (excluding the directory stream used to count
 * them), or -1 when /proc is unavailable. */
static inline int rt_count_open_fds(void) {
    DIR *d = opendir("/proc/self/fd");
    if (!d) return -1;
    int n = 0;
    struct dirent *e;
    while ((e = readdir(d)) != NULL) {
        if (e->d_name[0] == '.') continue;
        n++;
    }
    closedir(d);
    return n > 0 ? n - 1 : 0;
}

/* Stream-ordered copy of nbytes between slot memory (device or host session). */
static bool rt_nccl_multi_copy(RtState *st, bool is_cuda, void *dst, const void *src, size_t nbytes, CUstream stream) {
    if (nbytes == 0) return true;
    if (!is_cuda) {
        memcpy(dst, src, nbytes);
        return true;
    }
    CUdeviceptr d = (CUdeviceptr)(uintptr_t)dst, s = (CUdeviceptr)(uintptr_t)src;
    if (st->cu.cuMemcpyDtoDAsync_v2) return st->cu.cuMemcpyDtoDAsync_v2(d, s, nbytes, stream) == CUDA_SUCCESS;
    return st->cu.cuMemcpyDtoD_v2 && rt_cu_dtod(st, d, s, nbytes) == CUDA_SUCCESS;
}

/* -------------------------------------------------------------------------
 * Single-launch multi-tensor pack / unpack (persist-dist C2)
 *
 * alien_multi_copy(desc): grid (gx, n_desc) x 256 threads. blockIdx.y selects a 32-byte
 * descriptor {dst, src, nbytes, zero_tail}; the gx blocks of that row grid-stride over it:
 *   - dst and src both 16-byte aligned: ld.global.nc.v4.u32 / st.global.v4.u32 over nbytes/16
 *     vectors, then a byte tail;
 *   - both 4-byte aligned: u32 words, then a byte tail;
 *   - otherwise: bytes only.
 * The byte tail also stores zero_tail zero bytes after the copied range (the flat buffer's
 * alignment padding, so it never carries stale bytes into the reduction). One launch packs every
 * tensor; a second launch over the mirrored table unpacks. The flat buffer is written only by pack
 * and read only by unpack, and destinations are distinct slots, so .nc loads are safe.
 * 0 spills on sm_80 and sm_90 (ptxas -v).
 * ------------------------------------------------------------------------- */

#define RT_NCCL_PACK_ALIGN 16u
#define RT_NCCL_PACK_THREADS 256u
#define RT_NCCL_PACK_MAX_BLOCKS 4096u
#define RT_NCCL_PACK_DESC_WORDS 4u /* u64 words per descriptor */
#define RT_NCCL_PACK_TABLE_BYTES ((size_t)2 * RT_NCCL_MULTI_MAX * RT_NCCL_PACK_DESC_WORDS * sizeof(uint64_t))
_Static_assert(RT_NCCL_MULTI_MAX == 512 && RT_NCCL_PACK_ALIGN == 16u && RT_NCCL_PACK_THREADS == 256u &&
               RT_NCCL_PACK_MAX_BLOCKS == 4096u && RT_NCCL_PACK_DESC_WORDS == 4u &&
               RT_MAX_SLOT_BYTES == (64ULL * 1024ULL * 1024ULL * 1024ULL), "rt_nccl_opt constants pinned");

/* Pure-Alien PTX emitted into build-time overlay rt_nccl_opt_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_nccl_opt.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_nccl_opt_ptx.h"
#endif

/* Lazily created per-process pack state (one daemon process = one session). The descriptor table
 * lives in one fixed device buffer (2 x RT_NCCL_MULTI_MAX descriptors = 32 KiB) staged from one
 * pinned host buffer, so nothing grows or leaks across calls. Reuse is guarded by an event recorded
 * on the session stream after the last kernel that reads the table: a call that finds it still
 * pending (an earlier call's wait failed while its kernels were queued) takes the D2D-copy path
 * instead of overwriting a table a queued kernel may still read. */
typedef struct {
    bool tried;       /* lazy init attempted */
    bool usable;      /* module, function, buffers and event ready */
    bool unsafe;      /* completion of the last table use cannot be proven: never reuse it */
    bool ev_pending;  /* ev recorded after the last table use, not yet observed complete */
    bool host_pinned;
    CUmodule mod;
    CUfunction fn;
    uint64_t *host_desc;
    CUdeviceptr dev_desc;
    CUevent ev;
    CUstream up_stream; /* C4: private non-blocking stream for graph-owned descriptor tables (capture time) */
    CUresult (*cuMemHostAlloc)(void **, size_t, unsigned int);
    CUresult (*cuMemFreeHost)(void *);
    CUresult (*cuEventQuery)(CUevent);
    const RtState *owner;
    CUcontext owner_ctx;
} RtNcclPackState;

static RtNcclPackState g_nccl_pack;

static inline bool rt_nccl_pack_round_checked(size_t nbytes, size_t *out) {
    int64_t r = dllm_as_nccl_pack_round((int64_t)nbytes);
    if (r < 0) return false;
    *out = (size_t)r;
    return true;
}

/* Releases the pack state. idle == false (a queued kernel may still read the table) or stuck
 * capture skips driver frees on purpose; pageable host memory is still freed cleanly. */
static void rt_nccl_pack_release(RtState *st, bool idle) {
    RtNcclPackState *pk = &g_nccl_pack;
    bool cap_blocked = st && (st->cu.is_capturing || st->cu.capture_stuck);
    bool can_cu = idle && st && st->is_cuda && st->cu.loaded && !st->poisoned && !cap_blocked;
    if (can_cu) {
        if (pk->dev_desc && st->cu.cuMemFree_v2) (void)st->cu.cuMemFree_v2(pk->dev_desc);
        if (pk->host_desc) {
            if (pk->host_pinned && pk->cuMemFreeHost) (void)pk->cuMemFreeHost(pk->host_desc);
            else if (!pk->host_pinned) free(pk->host_desc);
        }
        if (pk->ev && st->cu.cuEventDestroy_v2) (void)st->cu.cuEventDestroy_v2(pk->ev);
        if (pk->up_stream && st->cu.cuStreamDestroy_v2) (void)st->cu.cuStreamDestroy_v2(pk->up_stream);
        if (pk->mod && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(pk->mod);
    } else {
        if (pk->host_desc) {
            if (!pk->host_pinned) free(pk->host_desc); /* pageable H2D copies are staged before the call returns */
            else if (cap_blocked) (void)rt_cublas_defer_stuck_handle(pk->host_desc);
        }
        if (pk->mod && cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)pk->mod);
    }
    memset(pk, 0, sizeof(*pk));
}

/* One-time init of the pack module, descriptor buffers and guard event. Returns true when the
 * single-launch path may be used for this call (initialized and the table is idle). */
static void rt_nccl_pack_init(RtState *st) {
    RtNcclPackState *pk = &g_nccl_pack;
    if (pk->tried) return;
    {
        pk->tried = true;
        pk->owner = st;
        pk->owner_ctx = st->cu.ctx;
        const char *env = getenv("ALIEN_ML_MULTI_PACK_KERNEL");
        if (env && strcmp(env, "0") == 0) return;
        if (!st->cu.dl_handle || !st->cu.cuModuleLoadDataEx || !st->cu.cuModuleGetFunction ||
            !st->cu.cuLaunchKernel || !st->cu.cuMemcpyHtoDAsync_v2 || !st->cu.cuEventCreate ||
            !st->cu.cuEventRecord || !st->cu.cuMemAlloc_v2)
            return;
        void *sym = dlsym(st->cu.dl_handle, "cuEventQuery");
        if (sym) memcpy(&pk->cuEventQuery, &sym, sizeof(sym));
        sym = dlsym(st->cu.dl_handle, "cuMemHostAlloc");
        if (sym) memcpy(&pk->cuMemHostAlloc, &sym, sizeof(sym));
        sym = dlsym(st->cu.dl_handle, "cuMemFreeHost");
        if (sym) memcpy(&pk->cuMemFreeHost, &sym, sizeof(sym));
        if (!pk->cuEventQuery) return;
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
        return;
#else
        bool ok = st->cu.cuModuleLoadDataEx(&pk->mod, RT_NCCL_MULTI_COPY_PTX, 0, NULL, NULL) == CUDA_SUCCESS && pk->mod;
        ok = ok && st->cu.cuModuleGetFunction(&pk->fn, pk->mod, "alien_multi_copy") == CUDA_SUCCESS && pk->fn;
        if (ok) {
            void *hp = NULL;
            if (pk->cuMemHostAlloc && pk->cuMemFreeHost &&
                pk->cuMemHostAlloc(&hp, RT_NCCL_PACK_TABLE_BYTES, 0) == CUDA_SUCCESS && hp) {
                pk->host_pinned = true;
            } else {
                hp = malloc(RT_NCCL_PACK_TABLE_BYTES);
            }
            pk->host_desc = (uint64_t *)hp;
            ok = hp != NULL;
        }
        ok = ok && st->cu.cuMemAlloc_v2(&pk->dev_desc, RT_NCCL_PACK_TABLE_BYTES) == CUDA_SUCCESS && pk->dev_desc;
        ok = ok && (st->cu.cuEventCreate(&pk->ev, 0x2u /* CU_EVENT_DISABLE_TIMING */) == CUDA_SUCCESS ||
                    st->cu.cuEventCreate(&pk->ev, 0u) == CUDA_SUCCESS) && pk->ev;
        if (!ok) {
            rt_nccl_pack_release(st, true);
            pk->tried = true; /* keep the D2D-copy path for the rest of the session */
            pk->owner = st;
            pk->owner_ctx = st->cu.ctx;
            return;
        }
        pk->usable = true;
#endif
    }
}

static bool rt_nccl_pack_ensure(RtState *st) {
    RtNcclPackState *pk = &g_nccl_pack;
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_mock || st->cu.is_capturing) return false;
    rt_nccl_pack_init(st);
    if (!pk->usable || pk->unsafe) return false;
    if ((pk->owner && pk->owner != st) || (pk->owner_ctx && pk->owner_ctx != st->cu.ctx)) return false;
    if (pk->ev_pending) {
        CUresult q = pk->cuEventQuery(pk->ev);
        if (q != CUDA_SUCCESS) {
            if (q != RT_CUDA_ERROR_NOT_READY) pk->unsafe = true;
            return false;
        }
        pk->ev_pending = false;
    }
    return true;
}

/* Launches alien_multi_copy over nd descriptors at device address table. */
static bool rt_nccl_pack_launch(RtState *st, CUdeviceptr table, unsigned int nd, unsigned int gx, CUstream stream) {
    void *params[1] = { &table };
    return st->cu.cuLaunchKernel(g_nccl_pack.fn, gx, nd, 1u, RT_NCCL_PACK_THREADS, 1u, 1u, 0u, stream, params, NULL) ==
           CUDA_SUCCESS;
}

/* C4: true when the pack kernel can be captured (module loaded; initialized here under relaxed capture mode if
 * no eager multi ran yet). The shared descriptor table is not used by graphs, so its guard does not apply. */
static bool rt_nccl_pack_capture_ready(RtState *st) {
    RtNcclPackState *pk = &g_nccl_pack;
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_mock) return false;
    if (!pk->tried) {
        CUstreamCaptureMode mode = CU_STREAM_CAPTURE_MODE_RELAXED;
        bool relaxed = st->cu.cuThreadExchangeStreamCaptureMode &&
                       st->cu.cuThreadExchangeStreamCaptureMode(&mode) == CUDA_SUCCESS;
        rt_nccl_pack_init(st);
        if (relaxed) (void)st->cu.cuThreadExchangeStreamCaptureMode(&mode);
    }
    return pk->usable && pk->fn &&
           (!pk->owner || pk->owner == st) && (!pk->owner_ctx || pk->owner_ctx == st->cu.ctx);
}

/* C4 CGRAPH_BEGIN pre-hook (alien_ml_rt.c, before the capture starts): loads the pack module outside capture, so a
 * captured DIST_ALLREDUCE_MULTI normally needs no module load under relaxed capture mode (review LOW-2). */
static inline void rt_nccl_pack_prepare_capture(RtState *st) {
    if (st && st->is_cuda && st->cu.loaded && !st->cu.is_mock && !st->cu.is_capturing) rt_nccl_pack_init(st);
}

/* C4: writes nbytes of host table to device dst at capture time through the private non-blocking upload stream
 * (relaxed capture mode; bounded 10 s poll: a local copy that depends on no peer). Returns 1 = written, 0 = the
 * copy was never enqueued, -1 = enqueued but not proven complete (dst must then be leaked, never reused). */
static int rt_nccl_pack_upload_cap(RtState *st, CUdeviceptr dst, const void *host, size_t nbytes) {
    RtNcclPackState *pk = &g_nccl_pack;
    if ((pk->owner && pk->owner != st) || (pk->owner_ctx && pk->owner_ctx != st->cu.ctx)) return 0;
    rt_nccl_p2p_resolve(st);
    if (!st->cu.cuStreamCreate || !st->cu.cuMemcpyHtoDAsync_v2 || !g_nccl_p2p.cuStreamQuery) return 0;
    CUstreamCaptureMode mode = CU_STREAM_CAPTURE_MODE_RELAXED;
    bool relaxed = st->cu.cuThreadExchangeStreamCaptureMode &&
                   st->cu.cuThreadExchangeStreamCaptureMode(&mode) == CUDA_SUCCESS;
    int rc = 0;
    if (!pk->up_stream && st->cu.cuStreamCreate(&pk->up_stream, 1u /* CU_STREAM_NON_BLOCKING */) != CUDA_SUCCESS) {
        pk->up_stream = NULL;
    }
    if (pk->up_stream && st->cu.cuMemcpyHtoDAsync_v2(dst, host, nbytes, pk->up_stream) == CUDA_SUCCESS) {
        rc = -1;
        int64_t dl = dist_now_ms() + 10000;
        CUresult q = RT_CUDA_ERROR_NOT_READY;
        while ((q = g_nccl_p2p.cuStreamQuery(pk->up_stream)) == RT_CUDA_ERROR_NOT_READY && dist_now_ms() < dl) {
            struct timespec sl = { 0, 20000L };
            nanosleep(&sl, NULL);
        }
        if (q == CUDA_SUCCESS) rc = 1;
    }
    if (relaxed) (void)st->cu.cuThreadExchangeStreamCaptureMode(&mode);
    return rc;
}

/* Copies all n tensors between flat staging base and slot memory (pack when to_flat is true, else unpack). */
static bool rt_nccl_multi_copy_all(RtState *st, bool is_cuda, bool to_flat, uint8_t *fbase, int n,
                                   RtSlot *const *slots, CUstream s) {
    size_t off = 0, pb = 0;
    for (int i = 0; i < n; ++i) {
        void *sp = rt_p2p_slot_ptr(slots[i]);
        if (!rt_nccl_multi_copy(st, is_cuda, to_flat ? (void *)(fbase + off) : sp,
                                to_flat ? (const void *)sp : (const void *)(fbase + off), slots[i]->nbytes, s) ||
            !rt_nccl_pack_round_checked(slots[i]->nbytes, &pb))
            return false;
        off += pb;
    }
    return true;
}

/* C4: records a validated DIST_ALLREDUCE_MULTI inside CUDA Graph capture with a fresh graph-owned staging block. */
static bool rt_nccl_multi_capture(RtState *st, RtDistGraph *dg, RtDistGroup *pg, int pg_id, int64_t seq, int n,
                                  RtSlot *const *ins, RtSlot *const *outs, const DllmNcclSlotMeta *meta,
                                  const DllmNcclMultiPlan *pl, char *errcode, char *errbuf, size_t errsz) {
    if (!ins[0]->is_cuda) return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "graph-captured DIST_ALLREDUCE_MULTI needs CUDA tensors");
    int gid = st->cu.capturing_gid;
    unsigned int nd = (unsigned int)pl->nd;
    bool use_kernel = nd > 0 && rt_nccl_pack_capture_ready(st);
    size_t table_bytes = use_kernel ? (size_t)nd * 64u : 0u;
    size_t table_round = (table_bytes + 255u) & ~(size_t)255u;
    size_t block = table_round + (size_t)pl->pad_bytes;
    /* Fresh allocation, never a cu_pool block (review HIGH-1): the descriptor table is uploaded once at
     * capture time, so a captured writer of a pooled block would clobber it on every replay. */
    CUdeviceptr base = 0;
    size_t block_alloc = block > 0 ? rt_cuda_align_alloc(block) : 0;
    if (block > 0 && (rt_cuda_mem_alloc_cap_safe(st, &base, block_alloc) != CUDA_SUCCESS || !base))
        return rt_op_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM",
                          "graph-owned DIST_ALLREDUCE_MULTI staging (%zu bytes) allocation failed", block);
    CUdeviceptr fbase = base + (CUdeviceptr)table_round;
    unsigned int gx = 1u;
    if (use_kernel) {
        uint64_t *tab = (uint64_t *)calloc(table_bytes / sizeof(uint64_t), sizeof(uint64_t));
        DllmNcclGridOut go = {0};
        int up = 0;
        int64_t brc = tab ? dllm_as_nccl_build_desc_table((const uint8_t *)meta, (int64_t)((size_t)n * sizeof(*meta)), n,
                                                          (int64_t)fbase, pl->nd, pl->max_bytes, (uint8_t *)tab,
                                                          (int64_t)table_bytes, (uint8_t *)&go, sizeof(go)) : 0;
        if (tab && brc == 0) {
            gx = (unsigned int)go.gx;
            up = rt_nccl_pack_upload_cap(st, base, tab, table_bytes);
        }
        free(tab);
        if (up != 1) {
            /* up==0 (never enqueued): pin to free on graph discard; up==-1 leaks to avoid aliasing a pending copy. */
            if (up == 0) (void)rt_cgraph_pin(st, gid, base, block_alloc);
            return rt_op_errf(errcode, errbuf, errsz, brc < 0 ? "ERR_INVALID_ARG" : "ERR_CUDA",
                              "uploading the graph-owned DIST_ALLREDUCE_MULTI descriptor table failed");
        }
    }
    /* Graph-owned from here: freed only when the graph is discarded (leaked on pin-list OOM, never aliased). */
    if (block > 0) (void)rt_cgraph_pin(st, gid, base, block_alloc);
    CUevent pre = NULL, post = NULL;
    if (!rt_dg_new_marks(st, dg, &pre, &post)) return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "could not create the replay marks of a graph-captured collective");
    CUstream s = st->cu.stream;
    uint8_t *fptr = (uint8_t *)(uintptr_t)fbase;
    bool ok = rt_dg_mark(pre, s);
    if (ok && use_kernel) ok = rt_nccl_pack_launch(st, base, nd, gx, s);
    else if (ok) ok = rt_nccl_multi_copy_all(st, true, true, fptr, n, ins, s);
    int kind = ok ? 0 : -1;
    if (ok && pl->flat_numel > 0)
        kind = rt_dg_enqueue_allreduce(st, pg, fptr, fptr, (size_t)pl->flat_numel, (ncclDataType_t)pl->ndt,
                                       (int)pl->dtype, (int)pl->red_op, s);
    ok = kind >= 0;
    if (ok && use_kernel) ok = rt_nccl_pack_launch(st, base + (CUdeviceptr)(table_bytes / 2u), nd, gx, s);
    else if (ok) ok = rt_nccl_multi_copy_all(st, true, false, fptr, n, outs, s);
    ok = ok && rt_dg_mark(post, s);
    if (!ok) return rt_op_errf(errcode, errbuf, errsz, "ERR_DIST_NCCL", "enqueueing the fused multi all-reduce into the CUDA Graph capture failed");
    RtDgRec rec = {0};
    rec.pg = pg_id; rec.op = 8; rec.seq = seq; rec.numel = pl->flat_numel; rec.dtype = (int32_t)pl->dtype;
    rec.meta = (int32_t)pl->meta3; rec.kind = rt_dg_rec_kind(dg, pg_id, kind); rec.n = n; rec.aux = (uint64_t)pl->aux_hash64;
    rt_dg_capture_commit(dg, pg_id, &rec);
    return true;
}

/* Session teardown hook (alien_ml_rt.c rt_cleanup_all, before rt_cuda_shutdown): waits (bounded)
 * for the last table use, then frees the module, buffers and event. */
static void rt_nccl_opt_shutdown(RtState *st) {
    RtNcclPackState *pk = &g_nccl_pack;
    if (pk->owner && pk->owner != st) return;
    bool idle = !pk->unsafe && st && st->is_cuda && st->cu.loaded && !st->poisoned &&
                !st->cu.is_capturing && !st->cu.capture_stuck;
    if (idle && pk->ev_pending && pk->cuEventQuery) {
        int64_t dl = dist_now_ms() + 10000;
        CUresult q = RT_CUDA_ERROR_NOT_READY;
        while ((q = pk->cuEventQuery(pk->ev)) == RT_CUDA_ERROR_NOT_READY && dist_now_ms() < dl) {
            struct timespec sl = { 0, 100000L };
            nanosleep(&sl, NULL);
        }
        idle = q == CUDA_SUCCESS;
    }
    rt_nccl_pack_release(st, idle);
}

/* Fused multi-tensor all-reduce (eager or CUDA Graph capture); out_hs == NULL reduces in place. */
static bool rt_nccl_allreduce_multi(RtState *st, int pg_id, int64_t seq, const char *op_str, int n,
                                    const uint64_t *in_hs, const uint64_t *out_hs,
                                    char *errcode, char *errbuf, size_t errsz) {
    bool cap = st && st->is_cuda && st->cu.is_capturing;
    RtDistGraph *dg = NULL;
    RtDistGroup *pg = cap ? rt_dg_capture_prologue(st, pg_id, "DIST_ALLREDUCE_MULTI", &dg, errcode, errbuf, errsz)
                          : rt_dist_get_group(pg_id, errcode, errbuf, errsz);
    if (!pg) return false;
    if (!pg->is_nccl || !pg->nccl_comm)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "DIST_ALLREDUCE_MULTI requires a live nccl process group");
    DllmNcclMultiPlan pl = {0};
    const uint8_t *op_b = (const uint8_t *)(op_str ? op_str : "");
    int64_t op_l = op_str ? (int64_t)strlen(op_str) : 0;
    /* Validate op and count BEFORE scratch/heap allocation and before touching any slot epoch. */
    int64_t pre = dllm_as_nccl_multi_validate(n, op_b, op_l, NULL, 0, NULL, 0, (uint8_t *)&pl, sizeof(pl));
    const char *bad = "ERR_INVALID_ARG";
    if (pre == -1) return rt_op_errf(errcode, errbuf, errsz, bad, "unsupported allreduce op: %s", op_str ? op_str : "");
    if (pre == -2) return rt_op_errf(errcode, errbuf, errsz, bad, "tensor count %d out of range 1..%d", n, RT_NCCL_MULTI_MAX);
    RtDispatchScratch *ds = rt_disp_ensure_scratch(st);
    size_t meta_b = (size_t)n * sizeof(DllmNcclSlotMeta);
    void *vbuf = ds ? malloc(meta_b + 4096u) : NULL;
    if (!vbuf) return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "DIST_ALLREDUCE_MULTI scratch allocation failed");
    DllmNcclSlotMeta *meta = (DllmNcclSlotMeta *)vbuf;
    uint8_t *ht = (uint8_t *)vbuf + meta_b;
    RtSlot **ins = ds->nccl_ins, **outs = ds->nccl_outs;
    for (int i = 0; i < n; ++i) {
        RtSlot *si = rt_lookup_handle_peek(st, in_hs[i]);
        RtSlot *so = out_hs ? rt_lookup_handle_peek(st, out_hs[i]) : si;
        ins[i] = (si && !si->is_optim_state) ? si : NULL;
        outs[i] = (so && !so->is_optim_state) ? so : NULL;
        RtSlot *a = ins[i], *b = outs[i];
        uint64_t fl = (a ? (1ULL | (a->is_cuda ? 4ULL : 0ULL) | ((uint64_t)(uint8_t)a->dtype << 8)) : 0ULL) |
                      (b ? (2ULL | (b->is_cuda ? 8ULL : 0ULL) | ((uint64_t)(uint8_t)b->dtype << 16)) : 0ULL);
        meta[i] = (DllmNcclSlotMeta){ (uint64_t)(uintptr_t)b, a ? (uint64_t)a->dev_ptr : 0ULL,
                                      b ? (uint64_t)b->dev_ptr : 0ULL, a ? a->numel : 0, b ? b->numel : 0,
                                      a ? (uint64_t)a->nbytes : 0ULL, fl };
    }
    int64_t vrc = dllm_as_nccl_multi_validate(n, op_b, op_l, (const uint8_t *)meta, (int64_t)meta_b, ht, 4096,
                                              (uint8_t *)&pl, sizeof(pl));
    if (vrc != 0) {
        free(vbuf);
        if (vrc == -3) return rt_op_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale handle at multi index %" PRId64, pl.err_idx);
        if (vrc == -4) return rt_op_errf(errcode, errbuf, errsz, bad, "multi index %" PRId64 ": every input/output must share one dtype, device and numel pairing", pl.err_idx);
        if (vrc == -5) return rt_op_errf(errcode, errbuf, errsz, bad, "total numel overflow");
        if (vrc == -6) return rt_op_errf(errcode, errbuf, errsz, bad, "multi destinations %" PRId64 " and %" PRId64 " alias the same tensor", pl.err_idx, pl.err_idx2);
        if (vrc == -7) return rt_op_errf(errcode, errbuf, errsz, bad, "unsupported NCCL dtype");
        if (vrc == -8) return rt_op_errf(errcode, errbuf, errsz, bad, "unsupported element size %zu", (size_t)pl.es);
        if (vrc == -9) return rt_op_errf(errcode, errbuf, errsz, bad, "fused buffer too large");
        return rt_op_errf(errcode, errbuf, errsz, "ERR_INTERNAL", "DIST_ALLREDUCE_MULTI validation failed");
    }
    if (ins[0]->is_cuda) {
        uint64_t ep = st->comp_epoch ? st->comp_epoch : 1u;
        for (int i = 0; i < n; ++i) {
            ins[i]->last_use_epoch = ep;
            outs[i]->last_use_epoch = ep;
        }
    }
    if (cap) {
        bool cok = rt_nccl_multi_capture(st, dg, pg, pg_id, seq, n, ins, outs, meta, &pl, errcode, errbuf, errsz);
        free(vbuf);
        return cok;
    }
    ncclRedOp_t nop = pl.red_op == 0 ? ncclSum : (pl.red_op == 1 ? ncclAvg : ncclMax);
    bool use_kernel = ins[0]->is_cuda && rt_nccl_pack_ensure(st);
    /* Allocate flat buffer BEFORE preflight so OOM becomes a local rejection (poisoned preflight),
     * letting every rank fail together with the group healthy instead of aborting the communicator. */
    int fslot = -1;
    if (pl.flat_numel > 0) {
        uint64_t fh = 0;
        fslot = rt_alloc_slot_ex(st, (RtDtype)pl.dtype, pl.flat_numel, false, &fh, errbuf, errsz);
        if (fslot < 0) {
            free(vbuf);
            strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
            return false;
        }
    }
    DistPreflight npf = { pg_id, 8, seq, pl.flat_numel, (int32_t)pl.dtype, (int32_t)pl.meta3 };
    if (!dist_nccl_preflight(st, pg, &npf, true, NULL, errcode, errbuf, errsz)) {
        free(vbuf);
        if (fslot >= 0) rt_free_slot_idx(st, fslot);
        if (st->poisoned) strcpy(errcode, "ERR_SESSION_POISONED");
        return false;
    }
    if (fslot < 0) {
        free(vbuf);
        return true;
    }
    RtSlot *flat = &st->slots[fslot];
    bool is_cuda = flat->is_cuda;
    uint8_t *fbase = (uint8_t *)rt_p2p_slot_ptr(flat);
    CUstream stream = (st && st->is_cuda) ? st->cu.stream : NULL;
    bool ok = true;
    int64_t brc = 0;
    if (use_kernel && is_cuda) {
        RtNcclPackState *pk = &g_nccl_pack;
        DllmNcclGridOut go = {0};
        brc = dllm_as_nccl_build_desc_table((const uint8_t *)meta, (int64_t)meta_b, n, (int64_t)(uintptr_t)fbase, pl.nd,
                                            pl.max_bytes, (uint8_t *)pk->host_desc, (int64_t)RT_NCCL_PACK_TABLE_BYTES,
                                            (uint8_t *)&go, sizeof(go));
        free(vbuf);
        ok = brc == 0;
        if (ok) {
            size_t tb = (size_t)go.table_bytes;
            unsigned int gx = (unsigned int)go.gx, nd = (unsigned int)pl.nd;
            pk->ev_pending = true; /* guard event below is recorded whatever happens next */
            ok = st->cu.cuMemcpyHtoDAsync_v2(pk->dev_desc, pk->host_desc, tb, stream) == CUDA_SUCCESS &&
                 rt_nccl_pack_launch(st, pk->dev_desc, nd, gx, stream);
            if (ok) rt_nccl_mark_launch(st);
            if (ok && g_nccl.ncclAllReduce(fbase, fbase, (size_t)pl.flat_numel, (ncclDataType_t)pl.ndt, nop, pg->nccl_comm, stream) != ncclSuccess)
                ok = false;
            ok = ok && rt_nccl_pack_launch(st, pk->dev_desc + (CUdeviceptr)(tb / 2u), nd, gx, stream);
            if (st->cu.cuEventRecord(pk->ev, stream) != CUDA_SUCCESS) pk->unsafe = true;
        }
    } else {
        free(vbuf);
        ok = rt_nccl_multi_copy_all(st, is_cuda, true, fbase, n, ins, stream);
        if (ok) rt_nccl_mark_launch(st);
        if (ok && g_nccl.ncclAllReduce(fbase, fbase, (size_t)pl.flat_numel, (ncclDataType_t)pl.ndt, nop, pg->nccl_comm, stream) != ncclSuccess)
            ok = false;
        if (ok) ok = rt_nccl_multi_copy_all(st, is_cuda, false, fbase, n, outs, stream);
    }
    if (!ok) {
        rt_nccl_abort_comm(pg);
        CUresult sr = st->poisoned ? CUDA_SUCCESS : rt_cuda_sync(st);
        if (sr != CUDA_SUCCESS && sr != RT_CUDA_ERR_DIST_TIMEOUT) st->poisoned = true; /* bounded join: drained (R-5) */
        rt_free_slot_idx(st, fslot);
        return rt_op_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : (brc < 0 ? bad : "ERR_DIST_NCCL"),
                          "fused multi all-reduce launch failed");
    }
    bool waited = dist_nccl_wait(st, pg, "fused multi all-reduce", errcode, errbuf, errsz);
    rt_free_slot_idx(st, fslot); /* stream-ordered: later users of the block queue behind unpack */
    return waited;
}

/* Called by rt_cuda_hardening.h before cuMemFree (persist-asan C4 M-3): cuMemFree synchronizes the context, so a
 * comm-lane collective whose peer never posts would block it forever. Drains every busy comm lane with the bounded
 * per-lane wait (rt_streams_drain_comm, persist-dist C3: only groups whose ops outlived their timeout are aborted, and
 * the abort is latched for the next comm sync, C4 R1). The latch (g_rt_comm_abort_owner) and g_rt_join_expired live
 * in rt_cuda_streams.h. Returns false when the session is poisoned or the comm streams are wedged. */
static int rt_nccl_opt_report_drain_abort(RtState *st, const char *verb, char **toks, int ntoks,
                                          char *errcode, char *errbuf, size_t errsz) {
    (void)st; (void)verb; (void)toks; (void)ntoks; (void)errcode; (void)errbuf; (void)errsz;
    return 0;
}

/* Verb dispatch for this header; returns 1 handled-OK, -1 handled-error, 0 not ours. */
RT_NOINLINE static int rt_nccl_opt_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                    char *payload, size_t payload_sz,
                                    char *errcode, char *errbuf, size_t errsz) {
    int ar = rt_nccl_opt_report_drain_abort(st, verb, toks, ntoks, errcode, errbuf, errsz);
    if (ar) return ar;
    if (strcmp(verb, "DIST_ALLREDUCE_MULTI") != 0) return 0;
    payload[0] = '\0';
    int pg_id = 0, n = 0;
    int64_t seq = 0;
    if ((ntoks != 8 && ntoks != 9) || !rt_parse_int(toks[3], &pg_id) || !rt_parse_i64(toks[4], &seq) ||
        !rt_parse_int(toks[6], &n)) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "DIST_ALLREDUCE_MULTI expects pg seq op n in_csv [out_csv]"); return -1;
    }
    if (n < 1 || n > RT_NCCL_MULTI_MAX) { rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "tensor count %d out of range 1..%d", n, RT_NCCL_MULTI_MAX); return -1; }
    RtDispatchScratch *ds = rt_disp_ensure_scratch(st);
    if (!ds) { rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "DIST_ALLREDUCE_MULTI scratch allocation failed"); return -1; }
    uint64_t *in_hs = ds->nccl_in_hs;
    uint64_t *out_hs = ds->nccl_out_hs;
    if (!rt_streams_parse_handle_list(toks, ntoks, 7, n, true, in_hs, errcode, errbuf, errsz)) return -1;
    if (ntoks == 9 && !rt_streams_parse_handle_list(toks, ntoks, 8, n, true, out_hs, errcode, errbuf, errsz)) return -1;
    dist_begin_collective();
    bool ok = rt_nccl_allreduce_multi(st, pg_id, seq, toks[5], n, in_hs, ntoks == 9 ? out_hs : NULL,
                                      errcode, errbuf, errsz);
    if (!dist_end_collective(st, ok, pg_id, seq)) return -1;
    snprintf(payload, payload_sz, "%d", n);
    return 1;
}

#endif
