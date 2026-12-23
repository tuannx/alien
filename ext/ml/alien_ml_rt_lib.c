/* In-process shared-library build of the Alien-ML runtime: libalien_ml_rt.so.
 * Compiles alien_ml_rt.c (ALIEN_ML_RT_LIBRARY) plus rt_ffi_api.h C ABI on the same RtState/dispatch path.
 * Build: make ml-runtime (with Vulkan), or standalone CPU/CUDA:
 *   ./build/alien-run --lib-dir lib ext/ml/build_rt_lib_leaves.aln --out-dir ext/ml/build
 *   W2=$(./build/alien-run --lib-dir lib ext/ml/kernels/build_fs_leaf_obj.aln --batch-w2 all --out-dir ext/ml/build --cache)
 *   cc -std=c11 -O3 -march=native -ffp-contract=off -fno-fast-math -Wall -Wextra -Werror -fPIC -shared \
 *      -fvisibility=hidden ext/ml/alien_ml_rt_lib.c $W2 ext/ml/build/rt_dlpack_leaves.o \
 *      ext/ml/build/rt_dw_stream_leaves.o -o ext/ml/build/libalien_ml_rt.so -pthread -ldl -lm
 */

#define ALIEN_ML_RT_LIBRARY 1

/* Daemon-only helpers (signal handler, accept loop support) are unused without main(). */
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#endif
#include "alien_ml_rt.c"
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif

#include <stdarg.h>
#if defined(ALIEN_ML_RT_FFI_SELFTEST) && defined(__GLIBC__) && \
    (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 33))
#include <malloc.h>
#define ST_HAS_MALLINFO2 1
#else
#define ST_HAS_MALLINFO2 0
#endif

#include "rt_ffi_api.h"

static void ffi_shampoo_cleanup_session(RtState *st, uint64_t sid, bool cuda_abandoned);
static void ffi_shampoo_fork_reset(void);
static void ffi_swish_ln_cleanup_session(RtState *st, uint64_t sid, bool cuda_abandoned);
static void ffi_swish_ln_fork_reset(void);
static void ffi_wgmma_cleanup_session(RtState *st, uint64_t sid, bool cuda_abandoned);
static void ffi_wgmma_fork_reset(void);
static void ffi_fp8_lt_abandon_session(RtState *st);

_Static_assert(RT_FFI_F32 == DT_F32 && RT_FFI_F64 == DT_F64 && RT_FFI_I32 == DT_I32 && RT_FFI_U32 == DT_U32 &&
                   RT_FFI_I64 == DT_I64 && RT_FFI_U64 == DT_U64 && RT_FFI_BOOL == DT_BOOL &&
                   RT_FFI_F16 == DT_F16 && RT_FFI_BF16 == DT_BF16 && RT_FFI_U8 == DT_U8,
               "RT_FFI dtype codes must match RtDtype");
_Static_assert(sizeof(RtDLTensor) == 48 && sizeof(RtDLManagedTensor) == 64, "legacy DLPack layout");
_Static_assert(sizeof(RtFfiTensorView) == 64, "RtFfiTensorView fits the 64-byte out-parameter cell");
_Static_assert(RT_FFI_MULTI_MAX == RT_PLAN_MAX_IO, "FFI batch and plan handle limits must agree");

/* Request/response scratch for the typed helpers: PLAN_RUN carries at most 2 * RT_PLAN_MAX_IO handles. */
#define RT_FFI_SCRATCH_BYTES ((size_t)(2 * RT_PLAN_MAX_IO + 16) * 24u)

/* Per-context in-process runtime slot: each context owns its own RtState, opaque salted handle,
 * session id, closed flag, and private command/scratch buffers. */
typedef struct {
    bool in_use;
    bool is_singleton;
    bool closed;
    uint64_t session_id;
    RtFfiState *handle;
    RtState *st;
    char *line;
    size_t line_cap;
    char *req;
    char *resp;
    struct FfiDwStream *dw;
} FfiCtxSlot;

/* Per-session non-aliasing scratch for multi-tensor and plan FFI entry points
 * (owned by RtState.ffi_scratch; freed in rt_cleanup_all_ex and ffi_fork_drop_abandoned_ctxs). */
typedef struct {
    RtSlot *write_slots[RT_FFI_MULTI_MAX];
    RtSlot *dl_slots[RT_FFI_MULTI_MAX];
    CUdeviceptr cg_patch_dst[RT_PLAN_MAX_IO];
    CUdeviceptr cg_copy_dst[RT_PLAN_MAX_IO];
    uint64_t cg_alloc_hs[RT_PLAN_MAX_IO];
    uint64_t cold_tmp_hs[RT_PLAN_MAX_IO];
    RtSlot *one_in_slots[RT_PLAN_MAX_IO];
    RtSlot *one_reuse_slots[RT_PLAN_MAX_IO];
    RtSlot *d2h_slots[RT_PLAN_MAX_IO];
    RtSlot *sync_in_slots[RT_PLAN_MAX_IO];
    RtSlot *sync_reuse_slots[RT_PLAN_MAX_IO];
} RtFfiScratch;

static inline RtFfiScratch *ffi_ensure_scratch(RtState *st) {
    if (!st) return NULL;
    if (st->ffi_scratch) return (RtFfiScratch *)st->ffi_scratch;
    if (RT_SCRATCH_OOM_HIT(2)) return NULL;
    RtFfiScratch *fs = (RtFfiScratch *)malloc(sizeof(*fs));
    if (!fs) return NULL;
    st->ffi_scratch = fs;
    return fs;
}

/* Serializes entry points into the runtime registries and per-context dispatcher. */
static pthread_mutex_t g_ffi_mu = PTHREAD_MUTEX_INITIALIZER;
/* Live in-process contexts (slot 0 is checked first on the fast path). */
static FfiCtxSlot g_ffi_ctxs[RT_FFI_MAX_CONTEXTS];
static int g_ffi_live_count = 0;
static bool g_ffi_singleton_live = false;
/* Mirrors the active singleton RtState* (legacy white-box harnesses inspect g_ffi_live;
 * the pointer is set here and read by test harnesses that link the .so, so the accessor
 * below keeps it visible to the compiler). */
static RtState *g_ffi_live = NULL;

/* Returns the singleton live RtState* for white-box test harnesses. */
RT_FFI_API void *alien_ml_ffi_live_state(void) {
    pthread_mutex_lock(&g_ffi_mu);
    void *p = g_ffi_live;
    pthread_mutex_unlock(&g_ffi_mu);
    return p;
}
/* Currently entered slot (non-NULL only while g_ffi_mu is held inside an entry point). */
static FfiCtxSlot *g_ffi_active_slot = NULL;
/* Monotonic session id generator (0 is never used; ids are never reused). */
static uint64_t g_ffi_next_session_id = 0;
/* Random odd mask mixed into every handle (chosen at the first create), so handles are never NULL, never
 * aligned like a real object pointer, and not guessable from the session id. */
static uint64_t g_ffi_handle_salt = 0;
/* The calling thread's own CUDA binding as the current call found it (g_ffi_prev_known: the driver could
 * report it), and whether ffi_bind_cuda replaced it with the session context (ffi_leave then restores it;
 * alien_ml_ffi_destroy restores it either way). */
static CUcontext g_ffi_prev_ctx = NULL;
static bool g_ffi_prev_known = false;
static bool g_ffi_ctx_swapped = false;
/* Set when the current call could not bind the session context (only destroy and stats continue then). */
static bool g_ffi_bind_failed = false;
/* Session ids stop at 2^59 - 1, so an id and its handle token (a salt below 2^47 XOR id << 1) both stay below
 * 2^60 and fit an Alien fixnum (lib/ml/runtime_ffi.aln holds them as i64), and ids never wrap to 0. */
#define FFI_SESSION_ID_MAX ((UINT64_C(1) << 59) - 1)
/* Process-wide count of DLPack descriptors whose deleter has not run yet. */
static _Atomic int64_t g_ffi_dl_live = 0;
/* Per-thread last error message. */
static _Thread_local char g_ffi_err[512];
/* True while this thread holds g_ffi_mu: the runtime forks its C11 kernel compiler from inside a call. */
static _Thread_local bool g_ffi_in_call = false;

/* Tracked pinned host allocations (protected by g_ffi_mu; freed on pinned_free or session destroy). */
typedef struct {
    void *ptr;
    uint64_t sid;
    bool is_cu_host;
    bool orphaned;
} FfiPinnedEntry;
static FfiPinnedEntry *g_ffi_pinned = NULL;
static size_t g_ffi_pinned_len = 0;
static size_t g_ffi_pinned_cap = 0;

/* Slow path of ffi_join_async_if_pending: scans plans and joins any pending async CUDA replays. */
static bool ffi_join_async_slow(RtState *st) {
    if (!st->is_cuda || !st->cu.loaded || st->cu.is_capturing) return true;
    bool any_pending = false;
    for (int i = 0; i < RT_MAX_PLANS; ++i) {
        if (st->plans[i] && st->plans[i]->cg_async_pending) {
            any_pending = true;
            break;
        }
    }
    if (!any_pending) {
        st->plan_async_maybe = false;
        return true;
    }
    if (!rt_plan_join_async_all(st)) return false;
    if (rt_cuda_sync(st) != CUDA_SUCCESS) {
        st->poisoned = true;
        return false;
    }
    st->plan_async_maybe = false;
    return true;
}

/* Joins any unjoined in-process async plan replays on CUDA before memory release or host readback. */
static inline bool ffi_join_async_if_pending(RtState *st) {
    if (__builtin_expect(!st || !st->plan_async_maybe, 1)) return true;
    return ffi_join_async_slow(st);
}

/* CUDA-free liveness check for whether session st still has any unjoined async plan replay
 * (or dropped an unconfirmed replay via rt_plan_cg_destroy). Clears a stale plan_async_maybe
 * hint when no plan is actually pending so an idle poisoned session does not block healthy
 * peers' pinned_free or orphan their pinned buffers on destroy. */
static bool ffi_session_has_pending_async_plan(RtState *st) {
    if (!st) return false;
    if (st->plan_async_lost) return true;
    if (!st->plan_async_maybe) return false;
    for (int i = 0; i < RT_MAX_PLANS; ++i) {
        if (st->plans[i] && st->plans[i]->cg_async_pending) return true;
    }
    st->plan_async_maybe = false;
    return false;
}

/* Drains pending async DMA and async plan replays across all other live CUDA sessions in g_ffi_ctxs
 * before freeing a process-wide CUDA pinned host buffer (caller holds g_ffi_mu).
 * Temporarily binds each peer session's CUDA context when needed and restores the active binding. */
static bool ffi_drain_peer_sessions_for_pinned(RtState *cur_st, uint64_t cur_sid,
                                               int32_t *err_rc_out, const char **err_msg_out) {
    for (int j = 0; j < RT_FFI_MAX_CONTEXTS; ++j) {
        if (!g_ffi_ctxs[j].in_use || g_ffi_ctxs[j].st == NULL) continue;
        if (g_ffi_ctxs[j].session_id == cur_sid || g_ffi_ctxs[j].st == cur_st) continue;
        RtState *ost = g_ffi_ctxs[j].st;
        if (!ost->is_cuda || !ost->cu.loaded) continue;
        bool has_async_plan = ffi_session_has_pending_async_plan(ost);
        bool need_drain = ost->cu.async_dma_pending || has_async_plan;
        if (!need_drain) continue;
        if (ost->poisoned) {
            if (err_rc_out) *err_rc_out = RT_FFI_E_POISONED;
            if (err_msg_out) *err_msg_out = "ERR_SESSION_POISONED live peer CUDA session is poisoned";
            return false;
        }
        if (ost->cu.is_capturing || ost->cu.capture_stuck) {
            if (err_rc_out) *err_rc_out = RT_FFI_E_UNSUPPORTED;
            if (err_msg_out) *err_msg_out = "ERR_CAPTURE peer session capturing with pending async DMA";
            return false;
        }
        CUcontext saved_ctx = NULL;
        bool had_saved = (ost->cu.cuCtxGetCurrent != NULL && ost->cu.cuCtxGetCurrent(&saved_ctx) == CUDA_SUCCESS);
        bool switched = false;
        if (ost->cu.ctx != NULL && ost->cu.cuCtxSetCurrent != NULL && (!had_saved || saved_ctx != ost->cu.ctx)) {
            if (ost->cu.cuCtxSetCurrent(ost->cu.ctx) != CUDA_SUCCESS) {
                if (err_rc_out) *err_rc_out = RT_FFI_E_POISONED;
                if (err_msg_out) *err_msg_out = "ERR_SESSION_POISONED failed to bind peer CUDA context";
                return false;
            }
            switched = true;
        }
        bool ok = true;
        int32_t fail_rc = RT_FFI_E_POISONED;
        const char *fail_msg = "ERR_SESSION_POISONED failed to drain peer async DMA";
        if (ost->cu.async_dma_pending && !rt_cuda_drain_async_dma(ost)) {
            ok = false;
            fail_rc = ost->poisoned ? RT_FFI_E_POISONED : RT_FFI_E_UNSUPPORTED;
            fail_msg = ost->poisoned ? "ERR_SESSION_POISONED failed to drain peer async DMA"
                                     : "ERR_CAPTURE peer async DMA stream capturing";
        }
        if (ok && has_async_plan) {
            int peer_cap = ost->plan_async_lost ? -1 : rt_cuda_capture_state(ost);
            if (peer_cap > 0) {
                ok = false;
                fail_rc = RT_FFI_E_UNSUPPORTED;
                fail_msg = "ERR_CAPTURE peer session capturing with pending async plan";
            } else if (peer_cap < 0 || !rt_plan_join_async_all(ost) || rt_cuda_sync(ost) != CUDA_SUCCESS) {
                ost->poisoned = true;
                ok = false;
                fail_rc = RT_FFI_E_POISONED;
                fail_msg = "ERR_SESSION_POISONED failed to drain peer async plan";
            } else {
                ost->plan_async_maybe = false;
            }
        }
        if (switched) {
            CUcontext restore_ctx = had_saved
                                        ? saved_ctx
                                        : ((cur_st && cur_st->is_cuda && cur_st->cu.loaded && !g_ffi_bind_failed)
                                               ? cur_st->cu.ctx
                                               : NULL);
            if (ost->cu.cuCtxSetCurrent(restore_ctx) != CUDA_SUCCESS && ok) {
                ok = false;
                fail_rc = RT_FFI_E_POISONED;
                fail_msg = "ERR_SESSION_POISONED failed to restore CUDA context after peer drain";
            }
        }
        if (!ok) {
            if (err_rc_out) *err_rc_out = fail_rc;
            if (err_msg_out) *err_msg_out = fail_msg;
            return false;
        }
    }
    return true;
}

/* Releases all pinned host buffers owned by sid (caller holds g_ffi_mu, st still live). */
static void ffi_pinned_cleanup_session(RtState *st, uint64_t sid) {
    if (g_ffi_pinned_len == 0) {
        if (g_ffi_pinned != NULL) {
            free(g_ffi_pinned);
            g_ffi_pinned = NULL;
            g_ffi_pinned_cap = 0;
        }
        return;
    }
    /* If this CUDA session is torn down while async DMA or async plan replays remain unconfirmed,
     * queued work on its streams may still access any live CUDA pinned host buffer after
     * cuStreamDestroy returns. Mark every live CUDA pinned entry orphaned so later pinned_free
     * and session cleanup quarantine it instead of calling cuMemFreeHost. */
    if (st != NULL && st->is_cuda && (st->cu.async_dma_pending || ffi_session_has_pending_async_plan(st))) {
        for (size_t i = 0; i < g_ffi_pinned_len; ++i) {
            if (g_ffi_pinned[i].is_cu_host) g_ffi_pinned[i].orphaned = true;
        }
    }
    bool has_cu_host = false;
    for (size_t i = 0; i < g_ffi_pinned_len; ++i) {
        if (g_ffi_pinned[i].sid == sid && g_ffi_pinned[i].is_cu_host && !g_ffi_pinned[i].orphaned) {
            has_cu_host = true;
            break;
        }
    }
    int cap_st = (has_cu_host && st != NULL && st->is_cuda && st->cu.loaded && !g_ffi_bind_failed)
                     ? rt_cuda_capture_state(st)
                     : 0;
    bool cap_blocked = has_cu_host && st != NULL && (st->cu.is_capturing || st->cu.capture_stuck || cap_st > 0);
    bool dma_unconfirmed =
        has_cu_host && st != NULL && st->is_cuda && st->cu.async_dma_pending && !rt_cuda_drain_async_dma(st);
    bool peer_unconfirmed =
        has_cu_host && !cap_blocked && !dma_unconfirmed && !g_ffi_bind_failed &&
        (st == NULL || !st->poisoned) && cap_st >= 0 &&
        !ffi_drain_peer_sessions_for_pinned(st, sid, NULL, NULL);
    bool sync_unconfirmed =
        has_cu_host && ((st != NULL && (st->poisoned || cap_st < 0)) || peer_unconfirmed);
    CUresult (*fn_free_host)(void *) = NULL;
    if (has_cu_host && st != NULL && st->is_cuda && st->cu.loaded && st->cu.dl_handle != NULL &&
        !g_ffi_bind_failed && !cap_blocked && !dma_unconfirmed && !sync_unconfirmed) {
        rt_cuda_load_opt_sym(st->cu.dl_handle, "cuMemFreeHost", &fn_free_host);
    }
    size_t keep = 0;
    for (size_t i = 0; i < g_ffi_pinned_len; ++i) {
        if (g_ffi_pinned[i].sid != sid) {
            g_ffi_pinned[keep++] = g_ffi_pinned[i];
            continue;
        }
        if (g_ffi_pinned[i].is_cu_host) {
            if (g_ffi_pinned[i].orphaned) {
                (void)rt_cublas_defer_stuck_handle(g_ffi_pinned[i].ptr);
            } else if (fn_free_host != NULL) {
                (void)fn_free_host(g_ffi_pinned[i].ptr);
            } else if (cap_blocked || dma_unconfirmed || sync_unconfirmed) {
                (void)rt_cublas_defer_stuck_handle(g_ffi_pinned[i].ptr);
            }
        } else {
            free(g_ffi_pinned[i].ptr);
        }
    }
    g_ffi_pinned_len = keep;
    if (g_ffi_pinned_len == 0) {
        free(g_ffi_pinned);
        g_ffi_pinned = NULL;
        g_ffi_pinned_cap = 0;
    }
}

/* fork() safety. A child inherits the runtime's memory but none of its worker threads, so its first pooled
 * kernel would wait for them forever. The child therefore abandons the inherited runtime: every call with
 * its handle fails with RT_FFI_E_CLOSED, and nothing of it is freed or unlinked (its session directory,
 * blobs and locks still belong to the parent). The prepare handler only try-locks g_ffi_mu: blocking there
 * could deadlock against a call that forks the C11 compiler while glibc holds its atfork lock.
 * g_ffi_fork_held records whether this thread's prepare took g_ffi_mu. It is thread-local because glibc may
 * run the atfork handlers of fork() calls in different threads concurrently (el9's glibc 2.34 does): with one
 * shared flag, a thread whose try-lock failed cleared the flag of the thread that held the mutex, so the
 * parent never unlocked it (every later call deadlocked) or unlocked it under another thread. A fork() child
 * runs on a copy of the forking thread, so it reads its own prepare's result. A child whose prepare found
 * g_ffi_mu taken cannot tell a call in flight from another thread's overlapping fork(), so both are treated
 * as a call in flight (FFI_FORK_UNUSABLE below). */
static _Thread_local bool g_ffi_fork_held = false;
/* Child state: FFI_FORK_ABANDONED once an inherited live runtime was dropped (its process-wide registry
 * entries are released by the next alien_ml_ffi_create), FFI_FORK_UNUSABLE when another thread held g_ffi_mu
 * at fork() time, inside a call or across its own concurrent fork() (the registries may be half-updated, so
 * no runtime can be created in this child). */
enum { FFI_FORK_NONE = 0, FFI_FORK_ABANDONED = 1, FFI_FORK_UNUSABLE = 2, FFI_FORK_VULKAN = 3 };
static int g_ffi_fork_state = FFI_FORK_NONE;
static pthread_once_t g_ffi_atfork_once = PTHREAD_ONCE_INIT;

/* Inherited parent context allocations stashed by ffi_atfork_child (async-signal-safe)
 * and reclaimed on normal post-fork entry or library unload without calling GPU APIs. */
typedef struct {
    RtState *st;
    char *line;
    char *req;
    char *resp;
} FfiAbandonedCtx;
static FfiAbandonedCtx g_ffi_abandoned[RT_FFI_MAX_CONTEXTS];
static int g_ffi_abandoned_n = 0;
static FfiPinnedEntry *g_ffi_abandoned_pinned = NULL;
static size_t g_ffi_abandoned_pinned_len = 0;

/* Takes the entry-point mutex and marks this thread as inside a call. */
static void ffi_lock(void) {
    pthread_mutex_lock(&g_ffi_mu);
    g_ffi_in_call = true;
}

/* Clears the in-call mark and releases the entry-point mutex. */
static void ffi_unlock(void) {
    g_ffi_in_call = false;
    pthread_mutex_unlock(&g_ffi_mu);
}

static void ffi_dw_atfork_prepare(void);
static void ffi_dw_atfork_parent(void);
static void ffi_dw_atfork_child(void);

/* pthread_atfork prepare: holds g_ffi_mu across fork() when no call is in flight, so the child's copy is
 * consistent; never blocks (see above), and is a no-op for the runtime's own compiler fork. */
static void ffi_atfork_prepare(void) {
    g_ffi_fork_held = !g_ffi_in_call && pthread_mutex_trylock(&g_ffi_mu) == 0;
    if (g_ffi_fork_held) ffi_dw_atfork_prepare();
}

/* pthread_atfork parent: releases what prepare took. */
static void ffi_atfork_parent(void) {
    if (g_ffi_fork_held) {
        ffi_dw_atfork_parent();
        pthread_mutex_unlock(&g_ffi_mu);
    }
    g_ffi_fork_held = false;
}

/* pthread_atfork child: abandons the inherited runtime (see above). The runtime's own compiler child,
 * forked from inside a call, only execs or _exits and is left untouched. */
static void ffi_atfork_child(void) {
    static const pthread_mutex_t fresh = PTHREAD_MUTEX_INITIALIZER;
    if (g_ffi_in_call) return;
    if (g_ffi_fork_held) {
        ffi_dw_atfork_child();
        g_ffi_fork_held = false;
        pthread_mutex_unlock(&g_ffi_mu);
    } else {
        /* Another thread held the mutex when this thread's prepare ran (inside a call, or across its own
         * concurrent fork()) and does not exist here: reset it, and refuse every later create because a call
         * may have left the state half-updated. */
        memcpy(&g_ffi_mu, &fresh, sizeof(fresh));
        g_ffi_fork_state = FFI_FORK_UNUSABLE;
    }
    /* g_rt_sigbus_mu (rt_common.h) is taken by guarded-access setup inside calls and by destroy and unload.
     * A holder that does not exist here would deadlock the child's exit-time ffi_library_fini, so reset it
     * and treat the possibly half-updated SIGBUS state like an interrupted call. */
    if (pthread_mutex_trylock(&g_rt_sigbus_mu) == 0) {
        pthread_mutex_unlock(&g_rt_sigbus_mu);
    } else {
        memcpy(&g_rt_sigbus_mu, &fresh, sizeof(fresh));
        g_ffi_fork_state = FFI_FORK_UNUSABLE;
    }
    /* No other threads survive fork() in the child: reset in-flight handler counts so
     * exit-time rt_sigbus_fini() never spins on a dead parent thread's handler frame. */
    atomic_store_explicit(&g_rt_sigbus_in_flight, 0, memory_order_relaxed);
    g_rt_sigbus_tls_depth = 0;
    if (pthread_mutex_trylock(&g_rt_pg_sess_mu) == 0) {
        pthread_mutex_unlock(&g_rt_pg_sess_mu);
    } else {
        memcpy(&g_rt_pg_sess_mu, &fresh, sizeof(fresh));
        g_ffi_fork_state = FFI_FORK_UNUSABLE;
    }
    for (int i = 0; i < RT_FFI_MAX_CONTEXTS; ++i) {
        if (g_ffi_ctxs[i].in_use && g_ffi_ctxs[i].st != NULL &&
            rt_async_ckpt_fork_check_busy(g_ffi_ctxs[i].st, &fresh)) {
            g_ffi_fork_state = FFI_FORK_UNUSABLE;
        }
    }
#ifndef RT_STATE_HAS_SAFETENSORS
    if (pthread_mutex_trylock(&g_rt_st_mu) == 0) {
        pthread_mutex_unlock(&g_rt_st_mu);
    } else {
        memcpy(&g_rt_st_mu, &fresh, sizeof(fresh));
        g_ffi_fork_state = FFI_FORK_UNUSABLE;
    }
#endif
    g_ffi_ctx_swapped = false; /* the forking call's CUDA binding state does not carry into the child */
    g_ffi_prev_known = false;
    g_ffi_prev_ctx = NULL;
    g_ffi_bind_failed = false;
    g_ffi_active_slot = NULL;
    g_wire_st = NULL;
    g_rt_reg_owner = NULL;
    if (g_ffi_live_count > 0) {
        for (int i = 0; i < RT_FFI_MAX_CONTEXTS; ++i) {
            if (!g_ffi_ctxs[i].in_use) continue;
#ifdef ALIEN_ML_WITH_VULKAN
            /* The inherited Vulkan loader/ICD can own locks and worker threads.
             * Never reopen it in this child without exec, even after a quiet fork. */
            if (g_ffi_ctxs[i].st != NULL && g_ffi_ctxs[i].st->vulkan && g_ffi_fork_state == FFI_FORK_NONE) {
                g_ffi_fork_state = FFI_FORK_VULKAN;
            }
#endif
            if (g_ffi_abandoned_n < RT_FFI_MAX_CONTEXTS) {
                FfiAbandonedCtx *a = &g_ffi_abandoned[g_ffi_abandoned_n++];
                a->st = g_ffi_ctxs[i].st;
                a->line = g_ffi_ctxs[i].line;
                a->req = g_ffi_ctxs[i].req;
                a->resp = g_ffi_ctxs[i].resp;
            }
            memset(&g_ffi_ctxs[i], 0, sizeof(g_ffi_ctxs[i]));
        }
        if (g_ffi_fork_state == FFI_FORK_NONE) g_ffi_fork_state = FFI_FORK_ABANDONED;
        g_ffi_live_count = 0;
        g_ffi_singleton_live = false;
        g_ffi_live = NULL;
    }
    if (g_ffi_pinned != NULL && g_ffi_abandoned_pinned == NULL) {
        g_ffi_abandoned_pinned = g_ffi_pinned;
        g_ffi_abandoned_pinned_len = g_ffi_pinned_len;
    }
    g_ffi_pinned = NULL;
    g_ffi_pinned_len = 0;
    g_ffi_pinned_cap = 0;
    ffi_shampoo_fork_reset();
    ffi_swish_ln_fork_reset();
    ffi_wgmma_fork_reset();
}

/* Registers the fork handlers once per process (glibc drops them again if the library is unloaded). */
static void ffi_atfork_register(void) {
    (void)pthread_atfork(ffi_atfork_prepare, ffi_atfork_parent, ffi_atfork_child);
}

/* Library unload restores the SIGBUS disposition the mmap-table guard replaced: alien_ml_ffi_destroy calls
 * rt_sigbus_uninstall, and so does ffi_library_fini (below) when no runtime is live. */

/* Records a formatted message for alien_ml_ffi_last_error() and returns code. */
static int32_t ffi_fail(int32_t code, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
static int32_t ffi_fail(int32_t code, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(g_ffi_err, sizeof(g_ffi_err), fmt, ap);
    va_end(ap);
    if (code == RT_FFI_E_POISONED) rt_cublas_pin_dso_if_stuck();
    return code;
}

/* The opaque handle of session sid: a bijection of the never-reused id, odd and never dereferenced. */
static RtFfiState *ffi_handle_for(uint64_t sid) {
    return (RtFfiState *)(uintptr_t)(g_ffi_handle_salt ^ (sid << 1));
}

/* Makes this library permanent (RTLD_NODELETE): called once a DLPack deleter pointer has escaped to a
 * consumer, or when another SIGBUS handler may chain into ours, since either may run after every other
 * reference to the library was dlclose'd. A no-op when the runtime is linked into an executable. */
static _Atomic bool g_ffi_dso_pinned = false;

static void ffi_pin_library(void) {
    if (atomic_exchange_explicit(&g_ffi_dso_pinned, true, memory_order_acq_rel)) return;
    void (*fn)(void) = ffi_pin_library;
    void *addr = NULL;
    memcpy(&addr, &fn, sizeof(addr));
    Dl_info info;
    if (dladdr(addr, &info) != 0 && info.dli_fname != NULL && info.dli_fname[0] != '\0') {
        (void)dlopen(info.dli_fname, RTLD_NOW | RTLD_NOLOAD | RTLD_NODELETE); /* never closed */
    }
}

/* Binds the session's CUDA context on the calling thread for the duration of one call (the runtime made
 * it current only on the thread that created the session), remembering the thread's own binding. */
static int32_t ffi_bind_cuda(RtState *st) {
    g_ffi_prev_known = false;
    g_ffi_prev_ctx = NULL;
    g_ffi_ctx_swapped = false;
    if (!st->is_cuda || !st->cu.loaded || !st->cu.ctx || !st->cu.cuCtxSetCurrent) return RT_FFI_OK;
    CUcontext cur = NULL;
    bool known = st->cu.cuCtxGetCurrent && st->cu.cuCtxGetCurrent(&cur) == CUDA_SUCCESS;
    g_ffi_prev_known = known;
    g_ffi_prev_ctx = known ? cur : NULL;
    if (known && cur == st->cu.ctx) return RT_FFI_OK;
    if (st->cu.cuCtxSetCurrent(st->cu.ctx) != CUDA_SUCCESS) {
        return ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuCtxSetCurrent failed for the session context");
    }
    g_ffi_ctx_swapped = known;
    return RT_FFI_OK;
}

/* Rebinds the context the calling thread had before ffi_bind_cuda (st may be NULL once destroyed). */
static void ffi_unbind_cuda(RtState *st) {
    if (g_ffi_ctx_swapped && st != NULL && st->cu.loaded && st->cu.cuCtxSetCurrent) {
        (void)st->cu.cuCtxSetCurrent(g_ffi_prev_ctx);
    }
    g_ffi_ctx_swapped = false;
    g_ffi_prev_known = false;
    g_ffi_prev_ctx = NULL;
    g_ffi_bind_failed = false;
}

/* Looks up the live context slot matching opaque handle (caller holds g_ffi_mu). */
static FfiCtxSlot *ffi_find_slot(RtFfiState *handle) {
    if (handle == NULL || g_ffi_live_count <= 0) return NULL;
    if (g_ffi_ctxs[0].in_use && g_ffi_ctxs[0].handle == handle) return &g_ffi_ctxs[0];
    for (int i = 1; i < RT_FFI_MAX_CONTEXTS; ++i) {
        if (g_ffi_ctxs[i].in_use && g_ffi_ctxs[i].handle == handle) return &g_ffi_ctxs[i];
    }
    return NULL;
}

/* Locks the runtime and checks that handle names a live, open context; returns RT_FFI_OK with the lock
 * held, g_ffi_active_slot/g_wire_st bound, and the session in *out. With cuda, the session's CUDA context
 * is bound on this thread and finished DLPack device buffers go back to the pool; without it the call
 * touches no driver state at all. */
static int32_t ffi_enter_ex(RtFfiState *handle, bool allow_closed, bool cuda, RtState **out) {
    g_ffi_err[0] = '\0';
    ffi_lock();
    FfiCtxSlot *slot = ffi_find_slot(handle);
    if (slot == NULL || slot->st == NULL) {
        ffi_unlock();
        return ffi_fail(RT_FFI_E_CLOSED, "ERR_CLOSED not a live in-process runtime");
    }
    if (slot->closed && !allow_closed) {
        ffi_unlock();
        return ffi_fail(RT_FFI_E_CLOSED, "ERR_CLOSED session was shut down");
    }
    RtState *st = slot->st;
    int32_t rc = cuda ? ffi_bind_cuda(st) : RT_FFI_OK;
    if (rc != RT_FFI_OK && !allow_closed) {
        ffi_unlock();
        return rc;
    }
    g_ffi_bind_failed = rc != RT_FFI_OK;
    g_ffi_active_slot = slot;
    g_wire_st = st;
    g_rt_reg_owner = st;
    g_ffi_err[0] = '\0';
    if (cuda && rc == RT_FFI_OK && st->dl_zombies != NULL) rt_dl_zombies_reap(st);
    *out = st;
    return RT_FFI_OK;
}

/* ffi_enter_ex for an entry point that runs runtime work (the session context bound). */
static int32_t ffi_enter(RtFfiState *handle, bool allow_closed, RtState **out) {
    return ffi_enter_ex(handle, allow_closed, true, out);
}

/* Detaches any deferred external deleters from st so they run after g_ffi_mu is released. */
static void ffi_take_ext_defers(RtState *st, RtExtDefer **out_arr, int *out_n) {
    *out_arr = NULL;
    *out_n = 0;
    if (st == NULL || st->n_ext_defers <= 0) return;
    *out_arr = st->ext_defers;
    *out_n = st->n_ext_defers;
    st->ext_defers = NULL;
    st->n_ext_defers = 0;
    st->cap_ext_defers = 0;
}

static void ffi_run_ext_defers(RtExtDefer *arr, int n) {
    if (arr == NULL) return;
    for (int i = 0; i < n; ++i) {
        if (arr[i].fn) arr[i].fn(arr[i].ctx);
    }
    free(arr);
}

/* Unlocks and returns rc, so call sites read `return ffi_leave(rc);`. A failed call ends an open CUDA
 * Graph capture, as send_err and the SHM binary frames do (the graph would silently lack its work). */
static int32_t ffi_leave(int32_t rc) {
    RtState *st = g_ffi_active_slot != NULL ? g_ffi_active_slot->st : NULL;
    if (rc < 0 && st != NULL) {
        (void)rt_cgraph_abort_capture(st);
        rt_cu_aux_force_join(st);
    }
    RtExtDefer *defers = NULL;
    int n_defers = 0;
    ffi_take_ext_defers(st, &defers, &n_defers);
    ffi_unbind_cuda(st);
    g_wire_st = NULL;
    g_rt_reg_owner = NULL;
    g_ffi_active_slot = NULL;
    ffi_unlock();
    ffi_run_ext_defers(defers, n_defers);
    return rc;
}

/* Maps a daemon error code string to the closest RT_FFI_E_* status (preserving legacy RPC mapping). */
static int32_t ffi_code_status(const char *code) {
    if (strcmp(code, "ERR_SESSION_POISONED") == 0) return RT_FFI_E_POISONED;
    if (strcmp(code, "ERR_STALE_HANDLE") == 0) return RT_FFI_E_STALE;
    if (strcmp(code, "ERR_OOM") == 0) return RT_FFI_E_OOM;
    return RT_FFI_E_RPC;
}

/* Maps direct GPU/CUDA-Graph/EXT_MULTI error codes to specific RT_FFI_E_* statuses. */
static int32_t ffi_gpu_code_status(const char *code) {
    if (strcmp(code, "ERR_SESSION_POISONED") == 0) return RT_FFI_E_POISONED;
    if (strcmp(code, "ERR_STALE_HANDLE") == 0) return RT_FFI_E_STALE;
    if (strcmp(code, "ERR_OOM") == 0) return RT_FFI_E_OOM;
    if (strcmp(code, "ERR_INVALID_ARG") == 0) return RT_FFI_E_INVAL;
    if (strcmp(code, "ERR_UNSUPPORTED") == 0 || strcmp(code, "ERR_CAPTURE") == 0) return RT_FFI_E_UNSUPPORTED;
    if (strcmp(code, "ERR_CUDA") == 0) return RT_FFI_E_CUDA;
    return RT_FFI_E_RPC;
}

/* Points the daemon's response capture (send_all) at buf[0..cap). */
static void ffi_capture_begin(RtState *st, char *buf, uint64_t cap) {
    st->shm_base = buf;
    st->shm_resp_off = 0;
    st->shm_resp_cap = cap > UINT32_MAX ? UINT32_MAX : (uint32_t)cap;
    st->shm_resp_capture = true;
    st->shm_resp_overflow = false;
    st->shm_resp_pos = 0;
}

/* Restores the no-SHM state; the mapping fields never keep a caller pointer between calls. */
static void ffi_capture_end(RtState *st) {
    st->shm_resp_capture = false;
    st->shm_base = NULL;
    st->shm_resp_cap = 0;
}

/* Parses exactly n bytes of s as a decimal u64 under rt_parse_u64's rules (digits only, any number of
 * leading zeros, no overflow), so a token is accepted here iff handle_line would accept it. */
static bool ffi_parse_u64_n(const char *s, size_t n, uint64_t *out) {
    if (n == 0) return false;
    uint64_t v = 0;
    for (size_t i = 0; i < n; ++i) {
        unsigned int d = (unsigned char)s[i] - (unsigned int)'0';
        if (d > 9 || v > UINT64_MAX / 10u || (v == UINT64_MAX / 10u && d > UINT64_MAX % 10u)) return false;
        v = v * 10u + d;
    }
    *out = v;
    return true;
}

/* Classification of a request line for the SHM transport verbs. */
typedef enum { FFI_NOT_SHM = 0, FFI_SHM_VERB, FFI_SHM_BAD_ID } FfiShmKind;

/* Classifies "V1 <id> SHM_*" (SHM_INIT, SHM_ENTER, SHM_DETACH or any other SHM_* name: transport verbs
 * with no meaning in-process). During a call st->shm_base holds the caller's response buffer, so SHM_ENTER
 * would serve a ring out of it. Tokens split exactly as rt_parse_header3 splits them and the verb is
 * matched before the req_id, so no req_id spelling (for example one zero-padded past 31 digits) gets one
 * through; FFI_SHM_BAD_ID is a req_id handle_line would reject as well. handle_line also refuses every
 * SHM_* verb of an in-process session (RtState.is_inproc), so this early answer is defense in depth. */
static FfiShmKind ffi_shm_verb_kind(const char *line, uint64_t *req_id) {
    const char *p = line;
    const char *tok[3];
    size_t tlen[3];
    for (int i = 0; i < 3; ++i) {
        while (*p == ' ' || *p == '\t') p++;
        if (!*p) return FFI_NOT_SHM;
        tok[i] = p;
        while (*p && *p != ' ' && *p != '\t') p++;
        tlen[i] = (size_t)(p - tok[i]);
    }
    if (tlen[0] != 2 || tok[0][0] != 'V' || tok[0][1] != '1') return FFI_NOT_SHM;
    if (tlen[2] < 4 || memcmp(tok[2], "SHM_", 4) != 0) return FFI_NOT_SHM;
    return ffi_parse_u64_n(tok[1], tlen[1], req_id) ? FFI_SHM_VERB : FFI_SHM_BAD_ID;
}

/* Writes a pre-dispatch error line (framing, size, OOM) as the SHM ring does, setting *out_len, and returns
 * RT_FFI_E_OVERFLOW instead of RT_FFI_OK when out_cap truncated the line (no final LF). */
static int32_t ffi_text_reply(RtState *st, char *out, uint32_t cap32, const char *msg, uint64_t *out_len) {
    uint32_t n = rt_shm_text_err(st, (uint8_t *)out, cap32, msg);
    *out_len = n;
    if (n == 0 || out[n - 1] != '\n') {
        return ffi_fail(RT_FFI_E_OVERFLOW, "ERR_INTERNAL error reply exceeds out_cap");
    }
    return RT_FFI_OK;
}

/* Dispatches one internally formatted request and returns RT_FFI_OK with *payload pointing at the
 * NUL-terminated text after "OK <id>", or the mapped error status with "<code> <msg>" recorded. */
static int32_t ffi_dispatch_internal(RtState *st, char *line, const char **payload) {
    char *resp = g_ffi_active_slot->resp;
    ffi_capture_begin(st, resp, RT_FFI_SCRATCH_BYTES - 1u);
    (void)handle_line(st, -1, line);
    bool overflow = st->shm_resp_overflow;
    size_t n = st->shm_resp_pos;
    ffi_capture_end(st);
    if (overflow) {
        return ffi_fail(RT_FFI_E_OVERFLOW, "ERR_INTERNAL internal response exceeds scratch");
    }
    if (n > 0 && resp[n - 1] == '\n') n--;
    resp[n] = '\0';
    char *r = resp;
    if (strncmp(r, "OK ", 3) == 0) {
        char *p = r + 3;
        while (*p >= '0' && *p <= '9') p++;
        while (*p == ' ') p++;
        *payload = p;
        return RT_FFI_OK;
    }
    if (strncmp(r, "ERR ", 4) == 0) {
        /* ERR <req_id> <op_idx> <code> <msg> */
        char *p = r + 4;
        for (int skip = 0; skip < 2; ++skip) {
            while (*p && *p != ' ') p++;
            while (*p == ' ') p++;
        }
        char code[64] = {0};
        size_t cl = 0;
        while (p[cl] && p[cl] != ' ' && cl + 1 < sizeof(code)) {
            code[cl] = p[cl];
            cl++;
        }
        code[cl] = '\0';
        return ffi_fail(ffi_code_status(code), "%s", p);
    }
    return ffi_fail(RT_FFI_E_RPC, "ERR_INTERNAL unexpected response: %.200s", r);
}

/* Parses up to cap space-separated decimal handles from payload into out, setting *n. */
static int32_t ffi_parse_handles(const char *payload, uint64_t *out, int32_t cap, int32_t *n) {
    int32_t cnt = 0;
    const char *p = payload;
    while (*p) {
        while (*p == ' ') p++;
        if (!*p) break;
        uint64_t v = 0;
        bool any = false;
        while (*p >= '0' && *p <= '9') {
            v = v * 10u + (uint64_t)(*p - '0');
            p++;
            any = true;
        }
        if (!any || (*p && *p != ' ')) return ffi_fail(RT_FFI_E_RPC, "ERR_INTERNAL malformed handle list");
        if (cnt >= cap) return ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE output handle buffer too small");
        out[cnt++] = v;
    }
    *n = cnt;
    return RT_FFI_OK;
}

/* Parses exactly one handle from an internal response payload. */
static int32_t ffi_parse_one(const char *payload, uint64_t *out_h) {
    int32_t n = 0;
    uint64_t h = 0;
    int32_t rc = ffi_parse_handles(payload, &h, 1, &n);
    if (rc != RT_FFI_OK) return rc;
    if (n != 1) return ffi_fail(RT_FFI_E_RPC, "ERR_INTERNAL expected one handle");
    *out_h = h;
    return RT_FFI_OK;
}

/* Rejects work on a poisoned session, as handle_line does for every verb but SHUTDOWN. */
static int32_t ffi_check_poison(RtState *st) {
    if (st->poisoned) return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED session is poisoned");
    return RT_FFI_OK;
}

#include "rt_ffi_dw.h"

RT_FFI_API uint32_t alien_ml_ffi_abi_version(void) {
    return RT_FFI_ABI_VERSION;
}

RT_FFI_API const char *alien_ml_ffi_last_error(void) {
    return g_ffi_err;
}

RT_FFI_API uint64_t alien_ml_ffi_session_id(RtFfiState *handle) {
    ffi_lock();
    FfiCtxSlot *slot = ffi_find_slot(handle);
    uint64_t id = slot != NULL ? slot->session_id : 0u;
    ffi_unlock();
    return id;
}

/* Reclaims pure-CPU heap allocations of inherited parent FFI contexts in a fork() child without
 * calling CUDA/Vulkan/Metal driver APIs, joining dead parent threads, or unlinking parent files. */
static void ffi_fork_drop_abandoned_ctxs(void) {
    for (int k = 0; k < g_ffi_abandoned_n; ++k) {
        FfiAbandonedCtx *a = &g_ffi_abandoned[k];
        free(a->line);
        free(a->req);
        free(a->resp);
        RtState *st = a->st;
        if (st != NULL) {
            for (int i = 1; i < RT_MAX_SLOTS; ++i) {
                RtSlot *s = &st->slots[i];
                if (!s->in_use) continue;
                if (s->dl_pin && !s->is_cuda) rt_dl_detach(st, s);
                if (s->is_mmap) {
                    if (s->host_ptr && s->alloc_bytes > 0) munmap(s->host_ptr, s->alloc_bytes);
                } else if (!s->is_external && !s->arena_owned && !s->is_metal && s->host_ptr) {
                    free(s->host_ptr);
                }
                /* Never invoke foreign ext_free_fn (e.g. DLPack deleters) inside a forked child. */
                s->ext_free_fn = NULL;
                s->ext_free_ctx = NULL;
                s->host_ptr = NULL;
                s->in_use = false;
            }
            rt_plans_fork_drop_all(st);
            rt_hybrid_tbe_fork_drop(st);
            rt_tbe_scratch_free(st);
            rt_qgemm_scratch_free(st);
            rt_qd_scratch_free(st);
            rt_hstu_scratch_free(st);
            rt_bf16_ws_free(st);
            rt_host_pool_drain(st);
            rt_batch_scratch_free(st);
            rt_session_scratch_free(st);
            rt_async_ckpt_fork_drop(st);
            rt_session_ext_states_free_host(st);
            rt_hopper_soc_rms_clear_host(st);
            free(st->cu.sm90a_wgmma);
            st->cu.sm90a_wgmma = NULL;
            st->cu.sm90a_wgmma_free = NULL;
            st->cu.sm90a_tried = false;
            free(st->ext_defers);
            free(st->pool.core);
            if (st->dir_fd >= 0) close(st->dir_fd);
            if (st->lock_fd >= 0) close(st->lock_fd);
            free(st);
        }
        memset(a, 0, sizeof(*a));
    }
    g_ffi_abandoned_n = 0;
    if (g_ffi_abandoned_pinned != NULL) {
        for (size_t i = 0; i < g_ffi_abandoned_pinned_len; ++i) {
            if (!g_ffi_abandoned_pinned[i].is_cu_host) free(g_ffi_abandoned_pinned[i].ptr);
        }
        free(g_ffi_abandoned_pinned);
        g_ffi_abandoned_pinned = NULL;
        g_ffi_abandoned_pinned_len = 0;
    }
}

/* Releases the process-wide registry entries and CPU-only inherited context allocations a fork() child
 * inherited from its abandoned runtime (columnar readers, ANN indexes, dynamic embedding tables,
 * CPU_WPACK weight packs, batch scratch, safetensors side-tables, PathGuard session entries, async
 * checkpoint state, and process groups), without invoking GPU APIs or unlinking parent files. */
static void ffi_fork_drop_inherited(void) {
    pq_cleanup();
    rt_ann_release_all();
    rt_wpack_release_state(NULL);
    rt_dyn_emb_release_all();
    rt_safetensors_fork_drop_all();
    rt_pg_fork_drop_all();
    ffi_fork_drop_abandoned_ctxs();
    for (int i = 0; i < RT_MAX_DIST_GROUPS; ++i) {
        RtDistGroup *pg = &g_dist_groups[i];
        if (!pg->active) continue;
        if (pg->send_fd >= 0) close(pg->send_fd);
        if (pg->recv_fd >= 0) close(pg->recv_fd);
        pg->send_fd = -1;
        pg->recv_fd = -1;
        pg->nccl_comm = NULL;
        pg->active = false;
        pg->aborted = false;
    }
}

/* The CUDA driver kept mapped across rt_cuda_shutdown (which unbinds the session context and closes the
 * session's driver handle), so a thread's own binding can be given back afterwards. */
typedef struct {
    void *dl;                                            /* our own reference to the driver library */
    CUresult (*set)(CUcontext);                          /* cuCtxSetCurrent */
    CUresult (*state)(CUdevice, unsigned int *, int *); /* optional cuDevicePrimaryCtxGetState */
    CUcontext session_ctx;                               /* the session's primary context */
    CUdevice dev;
} FfiCudaKeep;

/* Takes the driver reference for st's CUDA backend (an empty keep for a CPU session or when the driver
 * library cannot be named). */
static FfiCudaKeep ffi_cuda_keep(const RtState *st) {
    FfiCudaKeep k;
    memset(&k, 0, sizeof(k));
    if (!st->is_cuda || !st->cu.loaded || st->cu.cuCtxSetCurrent == NULL) return k;
    void *sym = NULL;
    Dl_info info;
    memcpy(&sym, &st->cu.cuCtxSetCurrent, sizeof(sym));
    if (dladdr(sym, &info) != 0 && info.dli_fname != NULL) k.dl = dlopen(info.dli_fname, RTLD_NOW | RTLD_NOLOAD);
    if (k.dl == NULL) return k;
    k.set = st->cu.cuCtxSetCurrent;
    void *gs = dlsym(k.dl, "cuDevicePrimaryCtxGetState");
    memcpy(&k.state, &gs, sizeof(gs));
    k.session_ctx = st->cu.ctx;
    k.dev = st->cu.dev;
    return k;
}

/* After the session's CUDA teardown, binds ctx (the calling thread's own binding, when known) again and
 * drops the driver reference. The session's primary context is bound again only while the driver reports
 * that something else still keeps it active (the host retains it); otherwise, or when binding fails, NULL is
 * left bound. */
static void ffi_cuda_rebind(FfiCudaKeep *k, bool known, CUcontext ctx) {
    if (k->dl == NULL) return;
    if (known && k->set != NULL) {
        CUcontext target = ctx;
        if (target != NULL && target == k->session_ctx) {
            /* A failed or unavailable query counts as inactive: never bind a context that may be released. */
            unsigned int flags = 0;
            int active = 0;
            if (k->state == NULL || k->state(k->dev, &flags, &active) != CUDA_SUCCESS || !active) target = NULL;
        }
        if (k->set(target) != CUDA_SUCCESS && target != NULL) (void)k->set(NULL);
    }
    dlclose(k->dl);
    k->dl = NULL;
}

/* For a destroy whose call could not bind the session context (driver deinitialized at exit, lost device):
 * device teardown would then run in the caller's own context, so the session's device state is left to the
 * driver. Unbinds the calling thread (nothing below may act in its context; ffi_cuda_rebind restores it),
 * drops our primary-context retain and marks the driver unloaded, so rt_cleanup_all frees the host state
 * and only closes the driver handle. */
static void ffi_cuda_abandon(RtState *st) {
    if (!st->is_cuda || !st->cu.loaded) {
        rt_hopper_soc_rms_clear_host(st);
        return;
    }
    if (st->cu.cuCtxSetCurrent != NULL) (void)st->cu.cuCtxSetCurrent(NULL);
    if (st->cu.ctx != NULL && st->cu.cuDevicePrimaryCtxRelease != NULL) (void)st->cu.cuDevicePrimaryCtxRelease(st->cu.dev);
    st->cu.ctx = NULL;
    st->cu.loaded = false;
    rt_hopper_soc_rms_clear_host(st);
}

/* Undoes a CUDA init whose create failed later, handing the creating thread its own binding back. */
static void ffi_cuda_abort_init(RtState *st) {
    FfiCudaKeep k = ffi_cuda_keep(st);
    bool known = st->cu.caller_ctx_known;
    CUcontext ctx = st->cu.caller_ctx;
    rt_cuda_shutdown(st);
    ffi_cuda_rebind(&k, known, ctx);
}

/* Shared runtime creation core for both singleton alien_ml_ffi_create and multi-context alien_ml_ffi_gpu_create. */
static RtFfiState *ffi_create_impl(const char *backend, int32_t explicit_device_id, int32_t threads, bool singleton) {
    g_ffi_err[0] = '\0';
    const char *be = backend ? backend : "auto";
    bool cpu = strcmp(be, "cpu") == 0;
    bool cuda = strcmp(be, "cuda") == 0;
    bool vulkan = strcmp(be, "vulkan") == 0;
    if (!cpu && !cuda && !vulkan && strcmp(be, "auto") != 0) {
        ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG invalid backend: %.64s", be);
        return NULL;
    }
    (void)pthread_once(&g_ffi_atfork_once, ffi_atfork_register);
    ffi_lock();
    if (singleton && g_ffi_singleton_live) {
        ffi_unlock();
        ffi_fail(RT_FFI_E_BUSY, "ERR_BUSY an in-process runtime is already live in this process");
        return NULL;
    }
    int slot_idx = -1;
    for (int i = 0; i < RT_FFI_MAX_CONTEXTS; ++i) {
        if (!g_ffi_ctxs[i].in_use) {
            slot_idx = i;
            break;
        }
    }
    if (slot_idx < 0) {
        ffi_unlock();
        ffi_fail(RT_FFI_E_BUSY, "ERR_BUSY maximum in-process contexts (%d) already live", RT_FFI_MAX_CONTEXTS);
        return NULL;
    }
    if (g_ffi_next_session_id >= FFI_SESSION_ID_MAX) {
        ffi_unlock();
        ffi_fail(RT_FFI_E_INIT, "ERR_INIT in-process session ids are exhausted in this process");
        return NULL;
    }
    if (g_ffi_fork_state == FFI_FORK_UNUSABLE) {
        ffi_unlock();
        ffi_fail(RT_FFI_E_INIT, "ERR_INIT this process was forked while another thread was inside an "
                                "alien_ml_ffi_* call or a concurrent fork(); create the runtime in a freshly "
                                "started process");
        return NULL;
    }
    if (g_ffi_fork_state == FFI_FORK_VULKAN) {
        ffi_unlock();
        ffi_fail(RT_FFI_E_INIT, "ERR_INIT Vulkan runtime inherited across fork; exec before creating a session");
        return NULL;
    }
    if (g_ffi_fork_state == FFI_FORK_ABANDONED) {
        ffi_fork_drop_inherited();
        g_ffi_fork_state = FFI_FORK_NONE;
    }
    if (g_ffi_handle_salt == 0) {
        uint64_t salt = 0;
        if (getentropy(&salt, sizeof(salt)) != 0) salt = (uint64_t)(uintptr_t)&g_ffi_mu ^ (uint64_t)time(NULL);
        g_ffi_handle_salt = (salt & UINT64_C(0x00007ffffffffffe)) | UINT64_C(0x0000100000000001);
    }
    /* Explicit device_id >= 0 overrides ALIEN_ML_DEVICE_ID; otherwise ALIEN_ML_DEVICE_ID selects CUDA ordinal. */
    int device_id = 0;
    bool device_set = false;
    if (!cpu && !vulkan) {
        if (explicit_device_id >= 0) {
            device_id = (int)explicit_device_id;
            device_set = true;
        } else {
            const char *env_dev = getenv("ALIEN_ML_DEVICE_ID");
            if (env_dev && env_dev[0] != '\0') {
                uint64_t dev_v = 0;
                if (!rt_parse_u64(env_dev, &dev_v) || dev_v > INT_MAX) {
                    ffi_unlock();
                    ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG invalid ALIEN_ML_DEVICE_ID");
                    return NULL;
                }
                device_id = (int)dev_v;
                device_set = true;
            }
        }
    }
    RtState *st = (RtState *)calloc(1, sizeof(RtState));
    char *req = (char *)malloc(RT_FFI_SCRATCH_BYTES);
    char *resp = (char *)malloc(RT_FFI_SCRATCH_BYTES);
    if (!st || !req || !resp) {
        free(st);
        free(req);
        free(resp);
        ffi_unlock();
        ffi_fail(RT_FFI_E_OOM, "ERR_OOM runtime state allocation failed");
        return NULL;
    }
    st->dir_fd = -1;
    st->lock_fd = -1;
    st->is_inproc = true;
    char errbuf[256] = {0};
    int32_t rc = RT_FFI_OK;
    if (getentropy(&st->handle_seed, sizeof(st->handle_seed)) != 0) {
        rc = ffi_fail(RT_FFI_E_INIT, "ERR_INIT handle namespace: %s", strerror(errno));
    } else {
        st->handle_seed &= RT_HANDLE_GEN_MASK;
        const char *env_det = getenv("ALIEN_ML_DETERMINISTIC");
        st->deterministic = env_det && strcmp(env_det, "1") == 0;
        const char *env_tf32 = getenv("ALIEN_ML_TF32");
        st->tf32 = env_tf32 && strcmp(env_tf32, "1") == 0;
        if (vulkan) {
            RtVulkanStatus vk = rt_open_vulkan(st, false, errbuf, sizeof(errbuf));
            if (vk == RT_VULKAN_ERR_UNAVAILABLE)
                rc = ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_NO_VULKAN UNAVAILABLE: %s", errbuf);
            else if (vk != RT_VULKAN_OK)
                rc = ffi_fail(RT_FFI_E_INIT, "ERR_VULKAN: %s", errbuf);
        } else if (!cpu) {
            RtCudaInitStatus cu_rc = rt_cuda_init_ex(st, cuda || device_set, device_id, errbuf, sizeof(errbuf));
            if (cu_rc == RT_CUDA_INIT_UNAVAILABLE)
                rc = ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_NO_CUDA UNAVAILABLE: %s", errbuf);
            else if (cu_rc != RT_CUDA_INIT_OK)
                rc = ffi_fail(RT_FFI_E_INIT, "ERR_CUDA_INIT_FAIL: %s", errbuf);
        }
#if defined(ALIEN_ML_WITH_VULKAN) && !defined(__APPLE__)
        if (rc == RT_FFI_OK && !cpu && !cuda && !vulkan && !device_set && !st->is_cuda && !st->deterministic)
            (void)rt_open_vulkan(st, true, errbuf, sizeof(errbuf));
#endif
        if (rc == RT_FFI_OK && !rt_setup_cache_dir(st, errbuf, sizeof(errbuf))) {
            ffi_cuda_abort_init(st);
            rc = ffi_fail(RT_FFI_E_INIT, "ERR_INIT cache dir failed: %s", errbuf);
        } else if (rc == RT_FFI_OK && !rt_create_session_dir(st, errbuf, sizeof(errbuf))) {
            ffi_cuda_abort_init(st);
            rc = ffi_fail(RT_FFI_E_INIT, "ERR_INIT session dir failed: %s", errbuf);
        }
    }
    if (rc != RT_FFI_OK) {
        rt_close_vulkan(st);
        free(st);
        free(req);
        free(resp);
        ffi_unlock();
        return NULL;
    }
    if (threads > 0) {
        /* The pool sizes itself as min(ALIEN_ML_THREADS or 8, cpu_budget) on first use; lowering the
         * cached budget caps it without touching the process environment. */
        int budget = rt_pool_cpu_budget(&st->pool);
        st->pool.cpu_budget = threads < budget ? threads : budget;
    }
    /* rt_cuda_init bound the session context on this thread; every call binds it again, so the creating
     * thread gets its own binding back. */
    if (st->is_cuda && st->cu.loaded && st->cu.caller_ctx_known && st->cu.caller_ctx != st->cu.ctx) {
        (void)st->cu.cuCtxSetCurrent(st->cu.caller_ctx);
    }
    uint64_t sid = ++g_ffi_next_session_id;
    RtFfiState *handle = ffi_handle_for(sid);
    FfiCtxSlot *slot = &g_ffi_ctxs[slot_idx];
    memset(slot, 0, sizeof(*slot));
    slot->in_use = true;
    slot->is_singleton = singleton;
    slot->closed = false;
    slot->session_id = sid;
    slot->handle = handle;
    slot->st = st;
    slot->req = req;
    slot->resp = resp;
    g_ffi_live_count++;
    if (singleton) {
        g_ffi_singleton_live = true;
        g_ffi_live = st;
    }
    ffi_unlock();
    return handle;
}

RT_FFI_API RtFfiState *alien_ml_ffi_create(const char *backend, int32_t threads) {
    return ffi_create_impl(backend, -1, threads, true);
}

RT_FFI_API RtFfiState *alien_ml_ffi_gpu_create(const char *backend, int32_t device_id, int32_t threads) {
    return ffi_create_impl(backend, device_id, threads, false);
}

RT_FFI_API int32_t alien_ml_ffi_gpu_is_cuda(RtFfiState *handle) {
    RtState *st = NULL;
    int32_t rc = ffi_enter_ex(handle, true, false, &st);
    if (rc != RT_FFI_OK) return rc;
    int32_t is_cu = (st->is_cuda && st->cu.loaded) ? 1 : 0;
    return ffi_leave(is_cu);
}

RT_FFI_API int32_t alien_ml_ffi_destroy(RtFfiState *handle) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, true, &st);
    if (rc != RT_FFI_OK) return rc;
    FfiCtxSlot *slot = g_ffi_active_slot;
    (void)rt_cgraph_abort_capture(st); /* a departed client cannot finish its capture, as in main() */
    if (!st->cu.is_capturing && !st->cu.capture_stuck) {
        rt_cu_aux_force_join(st);
    }
    ffi_dw_destroy_session_locked(st, slot);
    if (st->is_cuda && st->dlpack_stream_active) {
        if (st->cu.loaded && st->cu.cuStreamSynchronize &&
            !st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck) {
            (void)st->cu.cuStreamSynchronize(st->cu.stream);
        }
        st->cu.stream = st->dlpack_saved_stream;
        st->dlpack_stream_active = false;
    }
    /* rt_cleanup_all_ex unbinds the session context (leaving NULL) and closes the session's driver handle. The
     * calling thread gets the binding it had on entry back, also when that was the session's own primary
     * context and the host still holds it (PyTorch on the same GPU). */
    bool prev_known = g_ffi_prev_known;
    CUcontext prev_ctx = g_ffi_prev_ctx;
    FfiCudaKeep keep;
    memset(&keep, 0, sizeof(keep));
    if (prev_known) keep = ffi_cuda_keep(st);
    if (g_ffi_bind_failed) {
        ffi_cuda_abandon(st);
    } else if (st->is_cuda && st->cu.loaded && !st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck) {
        (void)rt_cuda_drain_async_dma(st);
        (void)rt_plan_join_async_all(st);
        (void)rt_cuda_sync(st);
    }
    /* Destroy live CUDA Graphs before unloading FFI PTX modules or freeing captured scratch
     * (rt_cgraph_shutdown_all is idempotent and rt_cuda_shutdown will observe 0 live graphs). */
    if (!g_ffi_bind_failed && st->is_cuda && st->cu.loaded) {
        rt_cgraph_shutdown_all_prepare(st);
        rt_cgraph_shutdown_all(st);
    }
    bool cuda_abandon = g_ffi_bind_failed || st->cu.is_capturing || st->cu.capture_stuck;
    ffi_pinned_cleanup_session(st, slot->session_id);
    ffi_shampoo_cleanup_session(st, slot->session_id, cuda_abandon || st->poisoned);
    ffi_swish_ln_cleanup_session(st, slot->session_id, cuda_abandon);
    ffi_wgmma_cleanup_session(st, slot->session_id, cuda_abandon);
    if (g_ffi_bind_failed) ffi_fp8_lt_abandon_session(st);
    bool was_singleton = slot->is_singleton;
    bool is_last = (g_ffi_live_count <= 1);
    rt_cleanup_all_ex(st, -1, -1, is_last);
    RtExtDefer *defers = NULL;
    int n_defers = 0;
    ffi_take_ext_defers(st, &defers, &n_defers);
    free(st->ext_defers);
    st->ext_defers = NULL;
    ffi_cuda_rebind(&keep, prev_known, prev_ctx);
    g_ffi_ctx_swapped = false;
    g_ffi_prev_known = false;
    g_ffi_prev_ctx = NULL;
    g_ffi_bind_failed = false;
    g_wire_st = NULL;
    g_rt_reg_owner = NULL;
    g_ffi_active_slot = NULL;
    free(st);
    free(slot->line);
    free(slot->req);
    free(slot->resp);
    memset(slot, 0, sizeof(*slot));
    if (g_ffi_live_count > 0) g_ffi_live_count--;
    if (was_singleton) {
        g_ffi_singleton_live = false;
        g_ffi_live = NULL;
    }
    /* Uninstall SIGBUS guard once the last live session closes and all pool threads are joined. */
    if (g_ffi_live_count == 0) {
        if (!rt_sigbus_uninstall_and_drain(atomic_load_explicit(&g_ffi_dso_pinned, memory_order_acquire))) {
            ffi_pin_library();
        }
    }
    ffi_unlock();
    ffi_run_ext_defers(defers, n_defers);
    return RT_FFI_OK;
}

/* Ensures slot->line has at least need bytes of capacity (caller holds g_ffi_mu). */
static char *ffi_ensure_line(FfiCtxSlot *slot, size_t need) {
    if (need <= slot->line_cap) return slot->line;
    size_t ncap = slot->line_cap ? slot->line_cap : 4096u;
    while (ncap < need) ncap *= 2u;
    char *nb = (char *)realloc(slot->line, ncap);
    if (!nb) return NULL;
    slot->line = nb;
    slot->line_cap = ncap;
    return nb;
}

/* Shared RPC dispatch core for alien_ml_ffi_rpc and alien_ml_ffi_exec_cmd (caller holds g_ffi_mu). */
static int32_t ffi_rpc_locked(FfiCtxSlot *slot, RtState *st, const char *cmd, uint64_t cmd_len, bool auto_v1,
                              char *out, uint64_t out_cap, uint64_t *out_len) {
    *out_len = 0; /* caller memory is touched only once the session is known live */
    uint32_t cap32 = out_cap > UINT32_MAX ? UINT32_MAX : (uint32_t)out_cap;
    bool prepend_v1 = auto_v1 && cmd_len > 0 &&
                      !(cmd_len >= 2 && cmd[0] == 'V' && cmd[1] == '1' &&
                        (cmd_len == 2 || cmd[2] == ' ' || cmd[2] == '\t'));
    uint64_t prefix_len = prepend_v1 ? 5u : 0u; /* "V1 1 " */
    if (cmd_len > (uint64_t)RT_MAX_LINE_BYTES - prefix_len) {
        return ffi_text_reply(st, out, cap32, "ERR 0 0 ERR_PARSE line exceeds max bytes\n", out_len);
    }
    size_t len = (size_t)(cmd_len + prefix_len);
    char *line = ffi_ensure_line(slot, len + 1u);
    if (!line) {
        return ffi_text_reply(st, out, cap32, "ERR 0 0 ERR_OOM failed to allocate line buffer\n", out_len);
    }
    if (prepend_v1) memcpy(line, "V1 1 ", 5);
    if (cmd_len > 0) memcpy(line + prefix_len, cmd, (size_t)cmd_len);
    if (len > 0 && line[len - 1] == '\n') len--;
    line[len] = '\0';
    /* Same framing rules and texts as the SHM ring (rt_shm_serve_loop). */
    const char *bad = NULL;
    if (memchr(line, '\0', len) != NULL) {
        bad = "ERR 0 0 ERR_PARSE NUL byte not allowed\n";
    } else if (memchr(line, '\r', len) != NULL) {
        bad = "ERR 0 0 ERR_PARSE CR not allowed\n";
    } else if (memchr(line, '\n', len) != NULL) {
        bad = "ERR 0 0 ERR_PARSE embedded LF not allowed\n";
    }
    if (bad != NULL) {
        return ffi_text_reply(st, out, cap32, bad, out_len);
    }
    if (!rt_qm_stream_is_capturing(st) && !ffi_join_async_if_pending(st)) {
        return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan join failed before rpc");
    }
    uint64_t shm_req_id = 0;
    FfiShmKind shm_kind = ffi_shm_verb_kind(line, &shm_req_id);
    ffi_capture_begin(st, out, out_cap);
    bool cont = true;
    if (shm_kind == FFI_SHM_VERB) {
        send_err(-1, shm_req_id, 0, "ERR_UNSUPPORTED", "SHM transport verbs are not available in-process");
    } else if (shm_kind == FFI_SHM_BAD_ID) {
        send_err(-1, 0, 0, "ERR_PARSE", "invalid req_id"); /* handle_line's exact reply, without dispatching */
    } else {
        cont = handle_line(st, -1, line);
    }
    bool overflow = st->shm_resp_overflow;
    size_t n = st->shm_resp_pos;
    ffi_capture_end(st);
    int32_t rc = RT_FFI_OK;
    if (overflow) {
        /* The caller sees a failure, so a capture must not keep the request's work (as the SHM ring). */
        *out_len = rt_shm_text_err(st, (uint8_t *)out, cap32, "ERR 0 0 ERR_INTERNAL response exceeds out_cap\n");
        rc = ffi_fail(RT_FFI_E_OVERFLOW, "ERR_INTERNAL response exceeds out_cap");
    } else {
        *out_len = n;
    }
    if (!cont) {
        slot->closed = true;
        if (rc == RT_FFI_OK) rc = RT_FFI_SHUTDOWN;
    }
    return rc;
}

RT_FFI_API int32_t alien_ml_ffi_rpc(RtFfiState *handle, const char *cmd, uint64_t cmd_len, char *out, uint64_t out_cap,
                              uint64_t *out_len) {
    if ((cmd == NULL && cmd_len > 0) || out == NULL || out_cap == 0 || out_len == NULL) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL buffer or zero out_cap");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    return ffi_leave(ffi_rpc_locked(g_ffi_active_slot, st, cmd, cmd_len, false, out, out_cap, out_len));
}

RT_FFI_API int64_t alien_ml_ffi_exec_cmd(RtFfiState *handle, const char *cmd, uint64_t cmd_len, char *resp_buf,
                                         uint64_t resp_cap) {
    if ((cmd == NULL && cmd_len > 0) || resp_buf == NULL || resp_cap == 0) {
        return (int64_t)ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL buffer or zero resp_cap");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return (int64_t)rc;
    uint64_t out_len = 0;
    rc = ffi_rpc_locked(g_ffi_active_slot, st, cmd, cmd_len, true, resp_buf, resp_cap, &out_len);
    if (rc == RT_FFI_OK || rc == RT_FFI_SHUTDOWN) {
        if (out_len < resp_cap) resp_buf[out_len] = '\0';
        (void)ffi_leave(RT_FFI_OK);
        return (int64_t)out_len;
    }
    return (int64_t)ffi_leave(rc);
}

/* Shared upload body: allocates a slot of dt and fills it from src, narrowing doubles when from_f64. */
static int32_t ffi_upload_locked(RtState *st, int32_t dtype, const void *src, int64_t numel, bool from_f64,
                                 uint64_t *out_h) {
    int32_t rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return rc;
    if (out_h == NULL || numel < 0 || (src == NULL && numel > 0)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL src/out_h or negative numel");
    }
    if (dtype < (int32_t)DT_F32 || dtype > (int32_t)DT_U8) {
        return ffi_fail(RT_FFI_E_DTYPE, "ERR_INVALID_ARG unknown dtype code %d", (int)dtype);
    }
    RtDtype dt = (RtDtype)dtype;
    size_t es = rt_dtype_size(dt);
    size_t nbytes = 0;
    if (__builtin_mul_overflow((size_t)numel, es, &nbytes)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG upload byte size overflow");
    }
    /* Mirrors the UPLOAD_INLINE / binary upload capture check before anything is allocated. */
    if (st->is_cuda && st->cu.is_capturing && !rt_cuda_upload_capturable(nbytes)) {
        return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_UPLOAD);
    }
    uint64_t h = 0;
    char errbuf[256] = {0};
    int slot = rt_alloc_slot_ex(st, dt, numel, false, &h, errbuf, sizeof(errbuf));
    if (slot < 0) {
        if (st->poisoned) return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED %s", errbuf);
        return ffi_fail(RT_FFI_E_OOM, "ERR_OOM %s", errbuf[0] ? errbuf : "allocation failed");
    }
    RtSlot *s = &st->slots[slot];
    if (nbytes > 0) {
        const void *bytes = src;
        float *tmp = NULL;
        if (from_f64) {
            float *dst = s->is_cuda ? (tmp = (float *)malloc(nbytes)) : (float *)s->host_ptr;
            if (!dst) {
                rt_free_slot_idx(st, slot);
                return ffi_fail(RT_FFI_E_OOM, "ERR_OOM conversion buffer allocation failed");
            }
            const double *d = (const double *)src;
            for (int64_t i = 0; i < numel; ++i) dst[i] = (float)d[i];
            bytes = dst;
        }
        if (s->is_cuda) {
            CUresult r = rt_cuda_upload_bytes_cap_safe(st, s->dev_ptr, bytes, nbytes);
            free(tmp);
            if (r != CUDA_SUCCESS) {
                rt_free_slot_idx(st, slot);
                if (st->poisoned) return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuMemcpyHtoD_v2 failed");
                return ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuMemcpyHtoD_v2 failed");
            }
        } else if (!from_f64 && src != NULL) { /* src is non-NULL whenever nbytes > 0 (checked above) */
            memmove(s->host_ptr, src, nbytes); /* src may alias runtime memory (a tensor_ptr view) */
        }
    }
    *out_h = h;
    return RT_FFI_OK;
}

RT_FFI_API int32_t alien_ml_ffi_upload(RtFfiState *handle, int32_t dtype, const void *src, int64_t numel, uint64_t *out_h) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    return ffi_leave(ffi_upload_locked(st, dtype, src, numel, false, out_h));
}

RT_FFI_API int32_t alien_ml_ffi_upload_f32(RtFfiState *handle, const float *src, int64_t numel, uint64_t *out_h) {
    return alien_ml_ffi_upload(handle, RT_FFI_F32, src, numel, out_h);
}

RT_FFI_API int32_t alien_ml_ffi_upload_f32_from_f64(RtFfiState *handle, const double *src, int64_t numel,
                                              uint64_t *out_h) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    return ffi_leave(ffi_upload_locked(st, RT_FFI_F32, src, numel, true, out_h));
}

/* Looks up a live tensor for a readback, synchronizing CUDA work first (as the binary download does). */
static int32_t ffi_lookup_for_read(RtState *st, uint64_t h, RtSlot **out) {
    int32_t rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return rc;
    RtSlot *s = rt_lookup_handle(st, h);
    if (!s) return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale handle");
    if (s->is_cuda) {
        if (st->cu.is_capturing) {
            return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_DOWNLOAD);
        }
        if (!rt_plan_join_async_all(st) || rt_cuda_sync(st) != CUDA_SUCCESS) {
            return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamSynchronize before download failed");
        }
    }
    *out = s;
    return RT_FFI_OK;
}

/* Host copies made by the typed download and write helpers. */
typedef enum { FFI_COPY_BYTES = 0, FFI_MOVE_BYTES, FFI_WIDEN_F32 } FfiHostCopy;

/* Copies nbytes source bytes: memcpy, memmove (the ranges may overlap), or nbytes / 4 floats widened to
 * doubles. Kept out of line so the guarded caller below holds no loop state across sigsetjmp. */
__attribute__((noinline)) static void ffi_host_copy(FfiHostCopy kind, void *dst, const void *src, size_t nbytes) {
    if (kind == FFI_COPY_BYTES) {
        memcpy(dst, src, nbytes);
    } else if (kind == FFI_MOVE_BYTES) {
        memmove(dst, src, nbytes);
    } else {
        const float *f = (const float *)src;
        double *d = (double *)dst;
        for (size_t i = 0; i < nbytes / sizeof(float); ++i) d[i] = (double)f[i];
    }
}

/* Runs a host copy that touches the pages of an mmap-backed tensor under the SIGBUS guard, as DOWNLOAD,
 * DOWNLOAD_INLINE and the SHM binary download do: when the backing file was truncated (or a write into a
 * shared mapping finds no disk space) it returns false, with dst possibly partly written, instead of letting
 * SIGBUS kill the host process. */
static bool ffi_host_copy_guarded(FfiHostCopy kind, void *dst, const void *src, size_t nbytes) {
    if (nbytes == 0) return true;
    if (!rt_sigbus_init()) return false;
    volatile bool ok = false;
    RT_SIGBUS_TRY_BEGIN()
        ffi_host_copy(kind, dst, src, nbytes);
        ok = true;
    RT_SIGBUS_CATCH()
        ok = false;
    RT_SIGBUS_TRY_END()
    return ok;
}

/* Reports a SIGBUS caught on an mmap-backed tensor, worded like the daemon's ERR_IO replies. */
static int32_t ffi_mmap_fault(bool writing) {
    return ffi_fail(RT_FFI_E_RPC, "%s",
                    writing ? "ERR_IO write mmap I/O error (SIGBUS: backing file truncated or ENOSPC)"
                            : "ERR_IO download mmap I/O error (SIGBUS: backing file truncated)");
}

/* Copies nbytes of slot s into host memory dst (DtoH on CUDA, under the SIGBUS guard for an mmap table). */
static int32_t ffi_copy_out(RtState *st, RtSlot *s, void *dst, size_t nbytes) {
    if (nbytes == 0) return RT_FFI_OK;
    if (s->is_cuda) {
        if (st->cu.cuMemcpyDtoH_v2(dst, s->dev_ptr, nbytes) != CUDA_SUCCESS) {
            return ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuMemcpyDtoH_v2 failed");
        }
    } else if (s->is_mmap) {
        if (!ffi_host_copy_guarded(FFI_MOVE_BYTES, dst, s->host_ptr, nbytes)) return ffi_mmap_fault(false);
    } else {
        memmove(dst, s->host_ptr, nbytes);
    }
    return RT_FFI_OK;
}

/* Shared in-place overwrite body used by alien_ml_ffi_write, alien_ml_ffi_upload_direct, and upload_multi_into.
 * Like the daemon's in-place bulk uploads (rt_bulk_invalidate) and SAFETENSORS_LOAD_INTO, an overwrite retires
 * every CPU_WPACK snapshot built from (or stored in) this slot, so a later GEMM never reads stale packed weights,
 * and drops the hybrid TBE dense-prefix fence, which only holds while no RPC mutates a tensor. */
static int32_t ffi_write_slot_locked(RtState *st, RtSlot *s, const void *src, uint64_t nbytes) {
    if (nbytes == 0) return RT_FFI_OK;
    ht_dense_invalidate(st);
    if (!s->is_cuda) rt_wpack_invalidate_slot(st, rt_make_handle((int)(s - st->slots), s->gen), s->host_ptr);
    if (s->is_cuda) {
        if (st->cu.is_capturing && !rt_cuda_upload_capturable((size_t)nbytes)) {
            return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_UPLOAD);
        }
        if (rt_cuda_upload_bytes_cap_safe(st, s->dev_ptr, src, (size_t)nbytes) != CUDA_SUCCESS) {
            if (st->poisoned) {
                return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuMemcpyHtoD_v2 failed");
            }
            return ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuMemcpyHtoD_v2 failed");
        }
    } else if (s->is_mmap) {
        /* A shared file mapping faults once its backing file was truncated or the disk is full. */
        if (!ffi_host_copy_guarded(FFI_MOVE_BYTES, s->host_ptr, src, (size_t)nbytes)) {
            return ffi_mmap_fault(true);
        }
    } else {
        memmove(s->host_ptr, src, (size_t)nbytes); /* src may be a view of this very tensor */
    }
    return RT_FFI_OK;
}

/* Validates handle, byte length, src pointer, mmap writability, and capture rules for an in-place write. */
static int32_t ffi_write_validate_locked(RtState *st, uint64_t h, const void *src, uint64_t nbytes, RtSlot **out_slot) {
    int32_t rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return rc;
    RtSlot *s = rt_lookup_handle(st, h);
    if (!s) return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale handle");
    if (nbytes != (uint64_t)s->nbytes) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG write of %" PRIu64 " bytes into a %zu-byte tensor",
                        nbytes, s->nbytes);
    }
    if (src == NULL && nbytes > 0) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL src");
    if (rt_slot_is_readonly(s)) {
        return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_INVALID_ARG tensor is a read-only mapping");
    }
    if (s->is_cuda && nbytes > 0 && st->cu.is_capturing && !rt_cuda_upload_capturable((size_t)nbytes)) {
        return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_UPLOAD);
    }
    *out_slot = s;
    return RT_FFI_OK;
}

RT_FFI_API int32_t alien_ml_ffi_write(RtFfiState *handle, uint64_t h, const void *src, uint64_t nbytes) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    RtSlot *s = NULL;
    rc = ffi_write_validate_locked(st, h, src, nbytes, &s);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (s->is_cuda && !ffi_join_async_if_pending(st)) {
        return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan join failed before write"));
    }
    return ffi_leave(ffi_write_slot_locked(st, s, src, nbytes));
}

RT_FFI_API int32_t alien_ml_ffi_upload_direct(RtFfiState *handle, uint64_t h, const void *host_ptr, uint64_t nbytes) {
    return alien_ml_ffi_write(handle, h, host_ptr, nbytes);
}

/* Orders st->cu.stream after any pending async plan replay using zero-host-stall cuStreamWaitEvent when
 * the plan ran on st->cu.stream, falling back to host join on cross-stream or unavailable event wait. */
static bool ffi_order_async_plans_on_stream(RtState *st) {
    if (!st || !st->plan_async_maybe) return true;
    for (int i = 0; i < RT_MAX_PLANS; ++i) {
        RtCompiledPlan *pl = st->plans[i];
        if (pl && pl->cg_async_pending) {
            if (!rt_plan_async_wait_stream(st, pl, st->cu.stream)) return false;
        }
    }
    return true;
}

/* Async FFI DMA requires single-stream ownership on the session's primary compute stream so
 * alien_ml_ffi_cuda_sync() and tensor/pinned teardown always account for in-flight transfers. */
static bool ffi_async_dma_stream_ok(const RtState *st) {
    const RtCudaStreamsState *ss = (const RtCudaStreamsState *)st->streams_state;
    return !st->dlpack_stream_active && !st->has_user_streams && !st->cu.aux_forked &&
           (!ss || st->cu.stream == ss->default_stream);
}

RT_FFI_API int32_t alien_ml_ffi_upload_async(RtFfiState *handle, uint64_t h, const void *host_ptr, uint64_t nbytes) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    RtSlot *s = NULL;
    rc = ffi_write_validate_locked(st, h, host_ptr, nbytes, &s);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (s->is_cuda) {
        int cap_st = rt_cuda_capture_state(st);
        if (cap_st > 0) {
            return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_UPLOAD));
        }
        if (cap_st < 0) {
            st->poisoned = true;
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamIsCapturing failed"));
        }
        if (!ffi_async_dma_stream_ok(st)) {
            return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED,
                                      "ERR_UNSUPPORTED upload_async requires the default single compute stream (no user, aux, or adopted DLPack stream)"));
        }
        if (nbytes == 0) return ffi_leave(RT_FFI_OK);
        if (st->cu.cuMemcpyHtoDAsync_v2 != NULL) {
            if (!ffi_order_async_plans_on_stream(st)) {
                return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan ordering failed before upload_async"));
            }
            ht_dense_invalidate(st);
            if (st->cu.cuMemcpyHtoDAsync_v2(s->dev_ptr, host_ptr, (size_t)nbytes, st->cu.stream) != CUDA_SUCCESS) {
                return ffi_leave(ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuMemcpyHtoDAsync_v2 failed"));
            }
            st->cu.async_dma_pending = true;
            st->cu.async_dma_stream = st->cu.stream;
            return ffi_leave(RT_FFI_OK);
        }
        /* Sync fallback (cuMemcpyHtoD_v2 uses the legacy default stream): join plans + drain active stream first,
         * then synchronize legacy stream 0 after copy so pageable H2D has completed before nonblocking compute reads it. */
        if (!ffi_join_async_if_pending(st) || rt_cuda_sync(st) != CUDA_SUCCESS) {
            st->poisoned = true;
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED sync failed before upload fallback"));
        }
        rc = ffi_write_slot_locked(st, s, host_ptr, nbytes);
        if (rc == RT_FFI_OK && st->cu.cuStreamSynchronize != NULL &&
            st->cu.cuStreamSynchronize(NULL) != CUDA_SUCCESS) {
            st->poisoned = true;
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED legacy stream sync failed after upload fallback"));
        }
        return ffi_leave(rc);
    }
    if (nbytes == 0) return ffi_leave(RT_FFI_OK);
    return ffi_leave(ffi_write_slot_locked(st, s, host_ptr, nbytes));
}

RT_FFI_API int32_t alien_ml_ffi_download_async(RtFfiState *handle, uint64_t h, void *dst, uint64_t dst_cap,
                                               uint64_t *out_nbytes) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    if (out_nbytes) *out_nbytes = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    RtSlot *s = rt_lookup_handle(st, h);
    if (!s) return ffi_leave(ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale handle"));
    if (out_nbytes) *out_nbytes = (uint64_t)s->nbytes;
    if ((uint64_t)s->nbytes > dst_cap) {
        return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE tensor of %zu bytes exceeds dst_cap", s->nbytes));
    }
    if (dst == NULL && s->nbytes > 0) return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL dst"));
    if (s->is_cuda) {
        int cap_st = rt_cuda_capture_state(st);
        if (cap_st > 0) {
            return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_DOWNLOAD));
        }
        if (cap_st < 0) {
            st->poisoned = true;
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamIsCapturing failed"));
        }
        if (!ffi_async_dma_stream_ok(st)) {
            return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED,
                                      "ERR_UNSUPPORTED download_async requires the default single compute stream (no user, aux, or adopted DLPack stream)"));
        }
        if (s->nbytes == 0) return ffi_leave(RT_FFI_OK);
        if (st->cu.cuMemcpyDtoHAsync_v2 != NULL) {
            if (!ffi_order_async_plans_on_stream(st)) {
                return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan ordering failed before download_async"));
            }
            /* Stream-ordered non-blocking D2H on st->cu.stream (zero host cuStreamSynchronize stall). */
            if (st->cu.cuMemcpyDtoHAsync_v2(dst, s->dev_ptr, s->nbytes, st->cu.stream) != CUDA_SUCCESS) {
                return ffi_leave(ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuMemcpyDtoHAsync_v2 failed"));
            }
            st->cu.async_dma_pending = true;
            st->cu.async_dma_stream = st->cu.stream;
            return ffi_leave(RT_FFI_OK);
        }
        if (!ffi_join_async_if_pending(st) || rt_cuda_sync(st) != CUDA_SUCCESS) {
            st->poisoned = true;
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED sync before download fallback failed"));
        }
    }
    if (s->nbytes == 0) return ffi_leave(RT_FFI_OK);
    return ffi_leave(ffi_copy_out(st, s, dst, s->nbytes));
}

RT_FFI_API int32_t alien_ml_ffi_download(RtFfiState *handle, uint64_t h, void *dst, uint64_t dst_cap, uint64_t *out_nbytes) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    if (out_nbytes) *out_nbytes = 0;
    RtSlot *s = NULL;
    rc = ffi_lookup_for_read(st, h, &s);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (out_nbytes) *out_nbytes = (uint64_t)s->nbytes;
    if ((uint64_t)s->nbytes > dst_cap) {
        return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE tensor of %zu bytes exceeds dst_cap", s->nbytes));
    }
    if (dst == NULL && s->nbytes > 0) return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL dst"));
    return ffi_leave(ffi_copy_out(st, s, dst, s->nbytes));
}

/* Shared typed f32 readback: copies floats, or widens them to doubles when as_f64. */
static int32_t ffi_download_f32_impl(RtFfiState *handle, uint64_t h, void *dst, int64_t dst_numel, bool as_f64,
                                     int64_t *out_numel) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    if (out_numel) *out_numel = 0;
    RtSlot *s = NULL;
    rc = ffi_lookup_for_read(st, h, &s);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (s->dtype != DT_F32) return ffi_leave(ffi_fail(RT_FFI_E_DTYPE, "ERR_BAD_DTYPE tensor is not f32"));
    if (out_numel) *out_numel = s->numel;
    if (dst_numel < s->numel) {
        return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE tensor of %" PRId64 " floats exceeds dst",
                                  s->numel));
    }
    if (dst == NULL && s->numel > 0) return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL dst"));
    if (!as_f64) return ffi_leave(ffi_copy_out(st, s, dst, s->nbytes));
    const float *srcf = (const float *)s->host_ptr;
    float *tmp = NULL;
    if (s->is_cuda && s->nbytes > 0) {
        tmp = (float *)malloc(s->nbytes);
        if (!tmp) return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM conversion buffer allocation failed"));
        rc = ffi_copy_out(st, s, tmp, s->nbytes);
        if (rc != RT_FFI_OK) {
            free(tmp);
            return ffi_leave(rc);
        }
        srcf = tmp;
    }
    double *d = (double *)dst;
    bool ok = true;
    if (s->is_mmap) {
        ok = ffi_host_copy_guarded(FFI_WIDEN_F32, d, srcf, s->nbytes);
    } else {
        for (int64_t i = 0; i < s->numel; ++i) d[i] = (double)srcf[i];
    }
    free(tmp);
    return ffi_leave(ok ? RT_FFI_OK : ffi_mmap_fault(false));
}

RT_FFI_API int32_t alien_ml_ffi_download_f32(RtFfiState *handle, uint64_t h, float *dst, int64_t dst_numel,
                                       int64_t *out_numel) {
    return ffi_download_f32_impl(handle, h, dst, dst_numel, false, out_numel);
}

RT_FFI_API int32_t alien_ml_ffi_download_f32_as_f64(RtFfiState *handle, uint64_t h, double *dst, int64_t dst_numel,
                                              int64_t *out_numel) {
    return ffi_download_f32_impl(handle, h, dst, dst_numel, true, out_numel);
}

/* Fills a validated view of slot s (shared by tensor_view and tensor_ptr). */
static void ffi_fill_view(RtState *st, RtSlot *s, uint64_t h, RtFfiTensorView *v) {
    memset(v, 0, sizeof(*v));
    v->data = s->is_cuda ? NULL : s->host_ptr;
    v->dev_ptr = s->is_cuda ? (uint64_t)s->dev_ptr : 0u;
    v->handle = h;
    v->numel = s->numel;
    v->nbytes = (uint64_t)s->nbytes;
    v->dtype = (int32_t)s->dtype;
    v->elem_bytes = (int32_t)rt_dtype_size(s->dtype);
    v->device_type = s->is_cuda ? RT_FFI_DEVICE_CUDA : RT_FFI_DEVICE_CPU;
    v->device_id = s->is_cuda ? st->device_id : 0;
    v->read_only = rt_slot_is_readonly(s) ? 1 : 0;
}

RT_FFI_API int32_t alien_ml_ffi_tensor_view(RtFfiState *handle, uint64_t h, RtFfiTensorView *out) {
    if (out == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL view");
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    RtSlot *s = NULL;
    rc = ffi_lookup_for_read(st, h, &s);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    ffi_fill_view(st, s, h, out);
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API const void *alien_ml_ffi_tensor_ptr(RtFfiState *handle, uint64_t h, int32_t *out_dtype, int64_t *out_numel) {
    RtFfiTensorView v;
    memset(&v, 0, sizeof(v));
    if (alien_ml_ffi_tensor_view(handle, h, &v) != RT_FFI_OK) return NULL;
    if (v.device_type != RT_FFI_DEVICE_CPU) {
        ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED_BACKEND tensor lives on a CUDA device; use alien_ml_ffi_tensor_view");
        return NULL;
    }
    if (out_dtype) *out_dtype = v.dtype;
    if (out_numel) *out_numel = v.numel;
    return v.data;
}

/* DLPack descriptor plus its shape storage in one allocation, and the pin it holds one reference of. */
typedef struct {
    RtDLManagedTensor mt;
    int64_t shape[8];
    RtDlPin *pin;
} RtFfiDLBlock;

/* Frees one exported descriptor and drops its pin reference; when that was the last reference of a
 * buffer whose slot is already gone, the buffer is released here. Never touches RtState, so it is safe
 * on any thread and after alien_ml_ffi_destroy. */
static void ffi_dl_deleter(RtDLManagedTensor *self) {
    if (self == NULL) return;
    RtFfiDLBlock *b = (RtFfiDLBlock *)self->manager_ctx;
    RtDlPin *pin = b->pin;
    free(b);
    atomic_fetch_sub(&g_ffi_dl_live, 1);
    if (pin != NULL) rt_dl_pin_unref(pin);
}

RT_FFI_API int32_t alien_ml_ffi_dlpack_export(RtFfiState *handle, uint64_t h, int32_t ndim, const int64_t *shape,
                                        RtDLManagedTensor **out) {
    if (out == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL out");
    if (ndim < 0 || ndim > 8 || (shape == NULL && ndim > 1)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG ndim must be 0..8 (NULL shape needs ndim 0 or 1)");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out = NULL;
    RtSlot *s = NULL;
    rc = ffi_lookup_for_read(st, h, &s);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    static const RtDLDataType dl_types[] = {
        {2, 32, 1}, {2, 64, 1}, {0, 32, 1}, {1, 32, 1}, {0, 64, 1},
        {1, 64, 1}, {6, 8, 1},  {2, 16, 1}, {4, 16, 1}, {1, 8, 1},
    };
    _Static_assert(sizeof(dl_types) / sizeof(dl_types[0]) == (size_t)DT_U8 + 1u, "one DLPack type per RtDtype");
    if ((int32_t)s->dtype < 0 || (int32_t)s->dtype > (int32_t)DT_U8) {
        return ffi_leave(ffi_fail(RT_FFI_E_DTYPE, "ERR_BAD_DTYPE unknown dtype"));
    }
    /* Legacy DLManagedTensor has no read-only flag, so a consumer could write through a PROT_READ mapping. */
    if (rt_slot_is_readonly(s)) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_INVALID_ARG read-only mappings cannot be exported as DLPack"));
    }
    /* Plan scratch-arena memory belongs to its plan; such slots only exist inside one PLAN_RUN anyway. */
    if (s->arena_owned) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_INVALID_ARG plan scratch-arena tensors cannot be exported"));
    }
    /* A Metal slot's host_ptr is the CPU view of an MTLBuffer: rt_dl_detach would hand it to free(). */
    if (s->is_metal) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_INVALID_ARG Metal tensors cannot be exported as DLPack"));
    }
    if (s->is_external) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_INVALID_ARG external tensors cannot be re-exported as DLPack"));
    }
    int64_t prod = 1;
    int64_t dims[8];
    for (int32_t i = 0; i < ndim; ++i) {
        dims[i] = shape ? shape[i] : s->numel;
        if (dims[i] < 0 || __builtin_mul_overflow(prod, dims[i], &prod)) {
            return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG negative or overflowing shape"));
        }
    }
    if (prod != s->numel) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG shape product %" PRId64 " != numel %" PRId64, prod,
                                  s->numel));
    }
    if (s->dl_pin != NULL && atomic_load(&s->dl_pin->refs) >= UINT32_MAX - 1u) {
        return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE too many live DLPack exports of one tensor"));
    }
    /* strides == NULL tells the consumer to derive compact row-major strides from the shape, which PyTorch
     * and NumPy do with max(dim, 1). A zero dimension lets the product be 0 while such a stride overflows
     * (shape [0, 2^62, 2^62]): no consumer can represent that tensor (PyTorch raises after taking the
     * capsule), so refuse every shape whose compact byte strides do not fit in int64. */
    int64_t stride = (int64_t)rt_dtype_size(s->dtype);
    for (int32_t i = ndim - 1; i > 0; --i) {
        if (__builtin_mul_overflow(stride, dims[i] > 1 ? dims[i] : 1, &stride)) {
            return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG compact strides of the shape overflow int64"));
        }
    }
    RtFfiDLBlock *b = (RtFfiDLBlock *)calloc(1, sizeof(RtFfiDLBlock));
    if (!b) return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM DLPack descriptor allocation failed"));
    if (s->dl_pin == NULL) {
        RtDlPin *pin = (RtDlPin *)calloc(1, sizeof(RtDlPin));
        if (!pin) {
            free(b);
            return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM DLPack pin allocation failed"));
        }
        atomic_init(&pin->refs, 1); /* the slot's owner reference */
        s->dl_pin = pin;
    }
    atomic_fetch_add_explicit(&s->dl_pin->refs, 1, memory_order_relaxed);
    b->pin = s->dl_pin;
    for (int32_t i = 0; i < ndim; ++i) b->shape[i] = dims[i];
    b->mt.dl_tensor.data = s->is_cuda ? (void *)(uintptr_t)s->dev_ptr : s->host_ptr;
    b->mt.dl_tensor.device.device_type = s->is_cuda ? RT_FFI_DEVICE_CUDA : RT_FFI_DEVICE_CPU;
    b->mt.dl_tensor.device.device_id = s->is_cuda ? st->device_id : 0;
    b->mt.dl_tensor.ndim = ndim;
    b->mt.dl_tensor.dtype = dl_types[s->dtype];
    b->mt.dl_tensor.shape = ndim > 0 ? b->shape : NULL;
    b->mt.dl_tensor.strides = NULL;
    b->mt.dl_tensor.byte_offset = 0;
    b->mt.manager_ctx = b;
    b->mt.deleter = ffi_dl_deleter;
    atomic_fetch_add(&g_ffi_dl_live, 1);
    ffi_pin_library();
    *out = &b->mt;
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_dlpack_stats(int64_t *live_exports, int64_t *detached_buffers, int64_t *detached_bytes) {
    if (live_exports) *live_exports = atomic_load(&g_ffi_dl_live);
    if (detached_buffers) *detached_buffers = atomic_load(&g_rt_dl_detached);
    if (detached_bytes) *detached_bytes = atomic_load(&g_rt_dl_detached_bytes);
    return RT_FFI_OK;
}

RT_FFI_API uint32_t alien_ml_ffi_scratch_cas(uint32_t *word, uint32_t expected, uint32_t desired) {
    if (word == NULL) return UINT32_MAX;
    uint32_t seen = expected;
    (void)__atomic_compare_exchange_n(word, &seen, desired, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    return seen;
}

RT_FFI_API int32_t alien_ml_ffi_free(RtFfiState *handle, uint64_t h) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    /* Same order as the FREE verb in handle_line. */
    if (rt_dyn_emb_try_free(st, h)) return ffi_leave(RT_FFI_OK);
    RtSlot *fs = rt_lookup_any(st, h);
    if (!fs) return ffi_leave(ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale handle"));
    if (fs->is_cuda && st->cu.async_dma_pending && rt_cuda_async_dma_capture_state(st) > 0) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED,
                                  "ERR_CAPTURE free cannot drain pending async DMA while stream capture is active"));
    }
    if (!ffi_join_async_if_pending(st)) {
        return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan join failed before free"));
    }
    rt_free_slot_idx(st, rt_handle_slot(h));
    if (st->poisoned) {
        return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamSynchronize failed during free"));
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_stats(RtFfiState *handle, int64_t *active_handles, int64_t *active_bytes,
                                int64_t *active_blobs) {
    RtState *st = NULL;
    int32_t rc = ffi_enter_ex(handle, true, false, &st); /* reads three counters: no CUDA binding or frees */
    if (rc != RT_FFI_OK) return rc;
    if (active_handles) *active_handles = st->active_handles;
    if (active_bytes) *active_bytes = (int64_t)st->active_bytes;
    if (active_blobs) *active_blobs = st->active_blobs;
    return ffi_leave(RT_FFI_OK);
}

#ifdef ALIEN_ML_RT_TEST_HOOKS
RT_FFI_API size_t alien_ml_test_qd_scratch_cap(RtFfiState *handle) {
    RtState *st = NULL;
    if (ffi_enter_ex(handle, true, false, &st) != RT_FFI_OK) return (size_t)-1;
    size_t cap = st->qd_scratch_cap;
    (void)ffi_leave(RT_FFI_OK);
    return cap;
}
#endif

/* Appends " <v>" to buf at *pos (buf has RT_FFI_SCRATCH_BYTES capacity, sized for the largest request). */
static void ffi_put_u64(char *buf, size_t *pos, uint64_t v) {
    buf[(*pos)++] = ' ';
    *pos += rt_fmt_u64(buf + *pos, v);
}

/* Appends " <v>" for a signed value. */
static void ffi_put_i64(char *buf, size_t *pos, int64_t v) {
    if (v < 0) {
        buf[(*pos)++] = ' ';
        buf[(*pos)++] = '-';
        *pos += rt_fmt_u64(buf + *pos, (uint64_t)0 - (uint64_t)v);
    } else {
        ffi_put_u64(buf, pos, (uint64_t)v);
    }
}

/* Appends a literal string. */
static void ffi_put_str(char *buf, size_t *pos, const char *s) {
    size_t n = strlen(s);
    memcpy(buf + *pos, s, n);
    *pos += n;
}

RT_FFI_API int32_t alien_ml_ffi_plan_run(RtFfiState *handle, int64_t plan_id, const uint64_t *inputs, int32_t n_in,
                                   const uint64_t *donate, int32_t n_donate, uint64_t *outputs, int32_t out_cap,
                                   int32_t *n_out) {
    if (n_in < 0 || n_in > RT_PLAN_MAX_IO || n_donate < 0 || n_donate > RT_PLAN_MAX_IO || out_cap < 0 ||
        (n_in > 0 && inputs == NULL) || (n_donate > 0 && donate == NULL) || (out_cap > 0 && outputs == NULL) ||
        n_out == NULL) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG bad PLAN_RUN buffers or counts");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *n_out = 0;
    /* Refuse a too-small output buffer before running: the run would allocate outputs the caller could
     * never learn (or free) and would consume donated inputs. */
    RtCompiledPlan *pl = (plan_id >= INT_MIN && plan_id <= INT_MAX) ? rt_plan_lookup(st, (int)plan_id) : NULL;
    if (pl != NULL && pl->n_outputs > out_cap) {
        *n_out = pl->n_outputs;
        return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE plan has %d outputs, out_cap is %d",
                                  pl->n_outputs, (int)out_cap));
    }
    char *req = g_ffi_active_slot->req;
    size_t pos = 0;
    ffi_put_str(req, &pos, "V1 1 PLAN_RUN");
    ffi_put_i64(req, &pos, plan_id);
    ffi_put_u64(req, &pos, (uint64_t)n_in);
    for (int32_t i = 0; i < n_in; ++i) ffi_put_u64(req, &pos, inputs[i]);
    ffi_put_u64(req, &pos, (uint64_t)n_donate);
    for (int32_t i = 0; i < n_donate; ++i) ffi_put_u64(req, &pos, donate[i]);
    req[pos] = '\0';
    const char *payload = NULL;
    rc = ffi_dispatch_internal(st, req, &payload);
    if (rc == RT_FFI_OK) rc = ffi_parse_handles(payload, outputs, out_cap, n_out);
    return ffi_leave(rc);
}

RT_FFI_API int32_t alien_ml_ffi_paged_attn_step(RtFfiState *handle, const uint64_t *hs, int64_t num_new_tokens,
                                          int64_t batch, int64_t n_heads, int64_t n_kv_heads, int64_t max_blocks,
                                          int32_t causal, double scale, uint64_t *out_h) {
    if (hs == NULL || out_h == NULL || num_new_tokens < 0) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL hs/out_h or negative num_new_tokens");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    char *req = g_ffi_active_slot->req;
    const char *payload = NULL;
    size_t pos = 0;
    if (num_new_tokens > 0) {
        ffi_put_str(req, &pos, "V1 1 KV_POOL_APPLY");
        ffi_put_u64(req, &pos, hs[RT_FFI_PA_K_POOL]);
        ffi_put_u64(req, &pos, hs[RT_FFI_PA_V_POOL]);
        ffi_put_str(req, &pos, " 0 0");
        ffi_put_u64(req, &pos, hs[RT_FFI_PA_K_NEW]);
        ffi_put_u64(req, &pos, hs[RT_FFI_PA_V_NEW]);
        ffi_put_u64(req, &pos, hs[RT_FFI_PA_SLOT_MAP]);
        ffi_put_i64(req, &pos, num_new_tokens);
        req[pos] = '\0';
        rc = ffi_dispatch_internal(st, req, &payload);
        if (rc != RT_FFI_OK) return ffi_leave(rc);
        pos = 0;
    }
    float scale_f = (float)scale;
    uint32_t bits = 0;
    memcpy(&bits, &scale_f, sizeof(bits));
    ffi_put_str(req, &pos, "V1 2 PAGED_ATTN");
    for (int i = RT_FFI_PA_Q; i <= RT_FFI_PA_SEQ_LENS; ++i) ffi_put_u64(req, &pos, hs[i]);
    ffi_put_i64(req, &pos, batch);
    ffi_put_i64(req, &pos, n_heads);
    ffi_put_i64(req, &pos, n_kv_heads);
    ffi_put_i64(req, &pos, max_blocks);
    ffi_put_str(req, &pos, causal ? " 1" : " 0");
    pos += (size_t)snprintf(req + pos, 16, " 0x%08" PRIx32, bits);
    req[pos] = '\0';
    rc = ffi_dispatch_internal(st, req, &payload);
    if (rc == RT_FFI_OK) rc = ffi_parse_one(payload, out_h);
    return ffi_leave(rc);
}

RT_FFI_API int32_t alien_ml_ffi_qgemm_step(RtFfiState *handle, const char *mode, uint64_t a, uint64_t qw, uint64_t s,
                                     int64_t m, int64_t n, int64_t k, uint64_t *out_h) {
    if (mode == NULL || out_h == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL mode/out_h");
    size_t ml = strnlen(mode, 33);
    if (ml == 0 || ml > 32) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG QGEMM mode must be 1..32 bytes");
    for (size_t i = 0; i < ml; ++i) {
        unsigned char c = (unsigned char)mode[i];
        if (c <= 32 || c == 127) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG QGEMM mode has a control byte");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    char *req = g_ffi_active_slot->req;
    size_t pos = 0;
    ffi_put_str(req, &pos, "V1 1 QGEMM ");
    ffi_put_str(req, &pos, mode);
    ffi_put_u64(req, &pos, a);
    ffi_put_u64(req, &pos, qw);
    ffi_put_u64(req, &pos, s);
    ffi_put_i64(req, &pos, m);
    ffi_put_i64(req, &pos, n);
    ffi_put_i64(req, &pos, k);
    req[pos] = '\0';
    const char *payload = NULL;
    rc = ffi_dispatch_internal(st, req, &payload);
    if (rc == RT_FFI_OK) rc = ffi_parse_one(payload, out_h);
    return ffi_leave(rc);
}

/* -------------------------------------------------------------------------
 * Direct Zero-IPC GPU / CUDA Graph / Multi-IO / EXT_MULTI Fast Paths
 * ------------------------------------------------------------------------- */

RT_FFI_API int32_t alien_ml_ffi_cuda_sync(RtFfiState *handle) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (st->is_cuda) {
        int cap_st = rt_cuda_capture_state(st);
        int dma_cap = rt_cuda_async_dma_capture_state(st);
        if (cap_st > 0 || dma_cap > 0) {
            return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE sync is not allowed during CUDA Graph capture"));
        }
        if (cap_st < 0 || dma_cap < 0) {
            st->poisoned = true;
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamIsCapturing failed"));
        }
        if (!rt_plan_join_async_all(st) || !rt_cuda_drain_async_dma(st) || !rt_streams_drain_all(st, false)) {
            return ffi_leave(ffi_fail(st->poisoned ? RT_FFI_E_POISONED : RT_FFI_E_CUDA,
                                      "%s CUDA stream synchronization failed",
                                      st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA"));
        }
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_cgraph_begin(RtFfiState *handle) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (!ffi_join_async_if_pending(st)) {
        return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan join failed before capture"));
    }
    rt_cgraph_prepare_all(st);
    char errcode[64] = {0}, errbuf[256] = {0};
    if (!rt_cgraph_begin(st, errcode, errbuf, sizeof(errbuf))) {
        const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_CUDA");
        return ffi_leave(ffi_fail(ffi_gpu_code_status(code), "%s %s", code, errbuf));
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_cgraph_end(RtFfiState *handle, int32_t *out_graph_id) {
    if (out_graph_id == NULL) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL out_graph_id");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_graph_id = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    char errcode[64] = {0}, errbuf[256] = {0};
    int gid = rt_cgraph_end(st, errcode, errbuf, sizeof(errbuf));
    if (gid <= 0) {
        const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_CUDA");
        return ffi_leave(ffi_fail(ffi_gpu_code_status(code), "%s %s", code, errbuf));
    }
    *out_graph_id = (int32_t)gid;
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_cgraph_launch_fast(RtFfiState *handle, int32_t graph_id) {
    if (graph_id <= 0) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG invalid CUDA Graph id");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    char errcode[64] = {0}, errbuf[256] = {0};
    if (!rt_p2p_ar_check_poison(st, errcode, errbuf, sizeof(errbuf)) ||
        !rt_dma_cap_check_poison(st, -1, errcode, errbuf, sizeof(errbuf)) ||
        !rt_p2p_ar_order_before_graph(st, st->cu.stream, errcode, errbuf, sizeof(errbuf)) ||
        !rt_cgraph_run(st, (int)graph_id, false, 1, false, errcode, errbuf, sizeof(errbuf)) ||
        !rt_dma_cap_check_poison(st, -1, errcode, errbuf, sizeof(errbuf)) ||
        !rt_p2p_ar_check_poison(st, errcode, errbuf, sizeof(errbuf))) {
        const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_CUDA");
        return ffi_leave(ffi_fail(ffi_gpu_code_status(code), "%s %s", code, errbuf));
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_cgraph_launch_ex(RtFfiState *handle, int32_t graph_id, int32_t do_sync, int32_t repeat) {
    if (graph_id <= 0 || repeat <= 0 || (do_sync != 0 && do_sync != 1)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG invalid graph_id, do_sync, or repeat");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    char errcode[64] = {0}, errbuf[256] = {0};
    if (!rt_p2p_ar_check_poison(st, errcode, errbuf, sizeof(errbuf)) ||
        !rt_dma_cap_check_poison(st, -1, errcode, errbuf, sizeof(errbuf)) ||
        !rt_p2p_ar_order_before_graph(st, st->cu.stream, errcode, errbuf, sizeof(errbuf)) ||
        !rt_cgraph_run(st, (int)graph_id, do_sync != 0, (int)repeat, false, errcode, errbuf, sizeof(errbuf))) {
        const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_CUDA");
        return ffi_leave(ffi_fail(ffi_gpu_code_status(code), "%s %s", code, errbuf));
    }
    if (do_sync != 0) rt_p2p_ar_on_stream_sync(st->cu.stream);
    if (!rt_dma_cap_check_poison(st, -1, errcode, errbuf, sizeof(errbuf)) ||
        !rt_p2p_ar_check_poison(st, errcode, errbuf, sizeof(errbuf))) {
        const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_CUDA");
        return ffi_leave(ffi_fail(ffi_gpu_code_status(code), "%s %s", code, errbuf));
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_cgraph_free(RtFfiState *handle, int32_t graph_id) {
    if (graph_id <= 0) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG invalid CUDA Graph id");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    char errcode[64] = {0}, errbuf[256] = {0};
    if (!rt_cgraph_free(st, (int)graph_id, errcode, errbuf, sizeof(errbuf))) {
        const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_CUDA");
        return ffi_leave(ffi_fail(ffi_gpu_code_status(code), "%s %s", code, errbuf));
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_upload_multi(RtFfiState *handle, int32_t count, const int32_t *dtypes,
                                             const void *const *ptrs, const int64_t *numels, uint64_t *out_handles) {
    if (count < 0 || count > RT_FFI_MULTI_MAX) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG upload_multi count out of range (0..%d)", RT_FFI_MULTI_MAX);
    }
    if (count > 0 && (dtypes == NULL || ptrs == NULL || numels == NULL || out_handles == NULL)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL upload_multi array");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    for (int32_t i = 0; i < count; ++i) out_handles[i] = 0;
    for (int32_t i = 0; i < count; ++i) {
        uint64_t h = 0;
        rc = ffi_upload_locked(st, dtypes[i], ptrs[i], numels[i], false, &h);
        if (rc != RT_FFI_OK) {
            for (int32_t j = 0; j < i; ++j) {
                if (out_handles[j] != 0 && rt_lookup_handle(st, out_handles[j])) {
                    rt_free_slot_idx(st, rt_handle_slot(out_handles[j]));
                }
                out_handles[j] = 0;
            }
            return ffi_leave(rc);
        }
        out_handles[i] = h;
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_upload_multi_into(RtFfiState *handle, int32_t count, const uint64_t *handles,
                                                  const void *const *ptrs, const uint64_t *nbytes) {
    if (count < 0 || count > RT_FFI_MULTI_MAX) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG upload_multi_into count out of range (0..%d)",
                        RT_FFI_MULTI_MAX);
    }
    if (count > 0 && (handles == NULL || ptrs == NULL || nbytes == NULL)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL upload_multi_into array");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (count == 0) return ffi_leave(RT_FFI_OK);
    RtFfiScratch *fs = ffi_ensure_scratch(st);
    if (!fs) return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate FFI scratch"));
    RtSlot **slots = fs->write_slots;
    bool any_cuda = false;
    for (int32_t i = 0; i < count; ++i) {
        rc = ffi_write_validate_locked(st, handles[i], ptrs[i], nbytes[i], &slots[i]);
        if (rc != RT_FFI_OK) return ffi_leave(rc);
        if (slots[i]->is_cuda) any_cuda = true;
    }
    if (any_cuda && !ffi_join_async_if_pending(st)) {
        return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan join failed before write"));
    }
    for (int32_t i = 0; i < count; ++i) {
        rc = ffi_write_slot_locked(st, slots[i], ptrs[i], nbytes[i]);
        if (rc != RT_FFI_OK) return ffi_leave(rc);
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_download_multi(RtFfiState *handle, int32_t count, const uint64_t *handles,
                                               void *const *dsts, const uint64_t *caps, uint64_t *out_nbytes) {
    if (count < 0 || count > RT_FFI_MULTI_MAX) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG download_multi count out of range (0..%d)", RT_FFI_MULTI_MAX);
    }
    if (count > 0 && (handles == NULL || dsts == NULL || caps == NULL)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL download_multi array");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (out_nbytes != NULL) {
        for (int32_t i = 0; i < count; ++i) out_nbytes[i] = 0;
    }
    if (count == 0) return ffi_leave(RT_FFI_OK);
    RtFfiScratch *fs = ffi_ensure_scratch(st);
    if (!fs) return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate FFI scratch"));
    RtSlot **slots = fs->dl_slots;
    bool any_cuda = false;
    for (int32_t i = 0; i < count; ++i) {
        RtSlot *s = rt_lookup_handle(st, handles[i]);
        if (!s) return ffi_leave(ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale handle at index %d", (int)i));
        if (out_nbytes != NULL) out_nbytes[i] = (uint64_t)s->nbytes;
        if ((uint64_t)s->nbytes > caps[i]) {
            return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE tensor %d of %zu bytes exceeds cap",
                                      (int)i, s->nbytes));
        }
        if (dsts[i] == NULL && s->nbytes > 0) {
            return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL dst at index %d", (int)i));
        }
        if (s->is_cuda) any_cuda = true;
        slots[i] = s;
    }
    if (any_cuda) {
        if (st->cu.is_capturing) {
            return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_DOWNLOAD));
        }
        if (!rt_plan_join_async_all(st) || rt_cuda_sync(st) != CUDA_SUCCESS) {
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamSynchronize before download failed"));
        }
    }
    for (int32_t i = 0; i < count; ++i) {
        rc = ffi_copy_out(st, slots[i], dsts[i], slots[i]->nbytes);
        if (rc != RT_FFI_OK) return ffi_leave(rc);
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_ext_multi(RtFfiState *handle, const char *cmds, uint64_t cmds_len, int32_t *out_count) {
    if (cmds == NULL && cmds_len > 0) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL cmds with nonzero length");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    if (out_count != NULL) *out_count = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (cmds_len > (uint64_t)RT_MAX_LINE_BYTES) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_PARSE EXT_MULTI exceeds max line bytes"));
    }
    size_t len = (size_t)cmds_len;
    char *line = ffi_ensure_line(g_ffi_active_slot, len + 1u);
    if (!line) {
        return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate EXT_MULTI line buffer"));
    }
    if (len > 0) memcpy(line, cmds, len);
    if (len > 0 && line[len - 1] == '\n') len--;
    line[len] = '\0';
    if (memchr(line, '\0', len) != NULL || memchr(line, '\r', len) != NULL || memchr(line, '\n', len) != NULL) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_PARSE control byte not allowed in EXT_MULTI"));
    }
    if (!ffi_join_async_if_pending(st)) {
        return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan join failed before ext_multi"));
    }
    char t0[3] = "V1";
    char t1[2] = "1";
    char errcode[64] = {0}, errbuf[256] = {0};
    int cnt = 0;
    if (!rt_ext_multi_exec(st, t0, t1, line, &cnt, errcode, errbuf, sizeof(errbuf))) {
        const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_INTERNAL");
        return ffi_leave(ffi_fail(ffi_gpu_code_status(code), "%s %s", code, errbuf));
    }
    if (out_count != NULL) *out_count = (int32_t)cnt;
    return ffi_leave(RT_FFI_OK);
}

/* -------------------------------------------------------------------------
 * Zero-RPC In-Process Compiled Plan, Repeat Replay & Pinned Sync I/O
 * ------------------------------------------------------------------------- */

/* Direct handle-based mmap-ro restriction check matching rt_plan_check_mmap_allowed. */
static bool ffi_plan_check_mmap_handles(RtState *st, RtCompiledPlan *pl, const int64_t *in_handles, int32_t n_in) {
    if (st->active_mmap_handles <= 0) return true;
    RtPlanMmapCache *mc = &st->plan_mmap[pl->id & (RT_MAX_PLANS - 1)];
    if (mc->plan_id != pl->id) rt_plan_mmap_cache_build(mc, pl);
    if (mc->n_ext_handles < 0) {
        if (rt_plan_ext_handles_have_mmap_slow(st, pl)) return false;
    } else {
        for (int i = 0; i < mc->n_ext_handles; ++i) {
            if (rt_handle_is_mmap(st, mc->ext_handles[i])) return false;
        }
    }
    if (mc->has_non_tbe_in) {
        for (int32_t i = 0; i < n_in; ++i) {
            if (mc->non_tbe_in_mask[i >> 6] & (UINT64_C(1) << (i & 63u))) {
                if (rt_handle_is_mmap(st, (uint64_t)in_handles[i])) return false;
            }
        }
    }
    return true;
}

/* Forward declaration for unified DLPack reuse-slot patch helper defined in alien_ml_dlpack.c. */
static void dlp_cg_patch_reuse_slots(RtState *st, const RtCompiledPlan *pl, RtSlot *const *in_slots, int32_t n_in,
                                     RtSlot *const *reuse_slots, CUdeviceptr *patch_dst, CUdeviceptr *copy_dst);

/* Builds safe CG_PATCH output targets (patch_dst[j] = 0 falls back to staged copy) and final copy
 * destinations (copy_dst[j]) for REUSE_OUTS, sharing dlp_cg_patch_dsts safety & complexity rules. */
static void ffi_plan_cg_build_reuse_dsts(RtState *st, const RtCompiledPlan *pl, RtSlot *const *in_slots, int32_t n_in,
                                         RtSlot *const *reuse_slots, CUdeviceptr *patch_dst, CUdeviceptr *copy_dst) {
    dlp_cg_patch_reuse_slots(st, pl, in_slots, n_in, reuse_slots, patch_dst, copy_dst);
}

/* In-process async CUDA Graph replay invariant (M5):
 * Unlike the daemon's rt_plan_async_allowed() (which disables async for is_inproc), in-process
 * plan_run_handles / plan_run_repeat / plan_sync_io intentionally allow unjoined async replay on
 * the session default stream when no user streams exist (!st->has_user_streams && default stream).
 * Soundness is preserved because every memory-releasing or host-reading FFI boundary (ffi_free,
 * ffi_download*, ffi_download_multi, ffi_dlpack_export, ffi_cuda_sync, ffi_pinned_free, ffi_destroy,
 * and ffi_plan_sync_io sync/error paths) calls rt_plan_join_async_all(st) + rt_cuda_sync(st). */
static bool ffi_plan_async_allowed(const RtState *st) {
    const RtCudaStreamsState *ss = (const RtCudaStreamsState *)st->streams_state;
    return st->is_cuda && st->cu.loaded && !st->cu.is_capturing && !st->has_user_streams &&
           (!ss || st->cu.stream == ss->default_stream);
}

/* Validates caller-provided output handles for RT_FFI_PLAN_REUSE_OUTS in O(n_out) time. */
static int32_t ffi_plan_validate_reuse_outs(RtState *st, int32_t n_out, const int64_t *out_handles,
                                            RtSlot **out_slots) {
    uint32_t seen_gen = (n_out > 1) ? rt_state_next_reuse_gen(st) : 0u;
    for (int32_t j = 0; j < n_out; ++j) {
        if (out_handles[j] <= 0) {
            return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE invalid reuse output handle at index %d", (int)j);
        }
        RtSlot *os = rt_lookup_handle(st, (uint64_t)out_handles[j]);
        if (!os) {
            return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale reuse output handle at index %d", (int)j);
        }
        if (rt_slot_is_readonly(os) || os->is_kv_pool) {
            return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG reuse output handle %d is not writable", (int)j);
        }
        if (os->is_cuda != st->is_cuda) {
            return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG reuse output handle %d backend mismatch", (int)j);
        }
        if (seen_gen != 0u) {
            if (os->reuse_seen == seen_gen) {
                return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG duplicate reuse output handle at index %d", (int)j);
            }
            os->reuse_seen = seen_gen;
        }
        out_slots[j] = os;
    }
    return RT_FFI_OK;
}

/* Zero-ASCII CUDA Graph replay fast path. Returns 1 on handled (with *rc_out set), 0 to fall back to cold path. */
static int ffi_plan_try_cg_replay(RtState *st, RtCompiledPlan *pl, RtSlot **in_slots, int32_t n_in,
                                  int64_t *out_handles, RtSlot **reuse_slots, int32_t *out_n, uint32_t flags,
                                  bool skip_async_mark, int32_t *rc_out) {
    ht_dense_invalidate(st);
    bool cg_alias = st->is_cuda && st->cu.loaded && !st->cu.is_capturing && pl->cgraph_enable &&
                    rt_plan_input_aliases_update(st, pl, in_slots, (int)n_in);
    if (cg_alias && !rt_plan_cg_destroy(st, pl)) {
        *rc_out = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED join before aliased plan teardown failed");
        return 1;
    }
    bool cg_dirty_zo = rt_plan_has_dirty_zero_once(pl);
    if (cg_dirty_zo && !st->cu.is_capturing && pl->cg_captured && !rt_plan_cg_destroy(st, pl)) {
        *rc_out = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED join before dirty ZERO_ONCE reset failed");
        return 1;
    }
    bool cg_elig = st->is_cuda && st->cu.loaded && !st->cu.is_capturing && pl->cgraph_enable &&
                   st->plan_cgraph_mode >= 0 && !cg_alias && !cg_dirty_zo;
    bool cg_sig = cg_elig && rt_plan_cg_sig_match(st, pl, in_slots, (int)n_in);
    bool cg_bind_cap = cg_elig && rt_plan_cg_bind_moves(st, pl, in_slots, (int)n_in) && cg_sig;
    if (!(cg_elig && !pl->cg_disabled && cg_sig && pl->cg_captured &&
          rt_plan_ref_handles_live(st, pl) &&
          rt_plan_cg_bind_gate(st, pl, in_slots, (int)n_in, &cg_bind_cap))) return 0;
    RtPlanOptimTxn optim_txn = {0};
    { char oec[64] = {0}, oeb[256] = {0}; int orc = rt_plan_optim_rounds_prepare(st, pl, &optim_txn, oec, oeb, sizeof(oeb));
      if (orc == 0) { *rc_out = ffi_fail(RT_FFI_E_INVAL, "%s %s", oec[0] ? oec : "ERR_INVALID_ARG", oeb); return 1; }
      if (orc < 0) return 0; }
    bool reuse = (flags & RT_FFI_PLAN_REUSE_OUTS) != 0u;
    bool do_async = (flags & RT_FFI_PLAN_ASYNC) != 0u && ffi_plan_async_allowed(st);
    RtFfiScratch *fs = ffi_ensure_scratch(st);
    if (!fs) {
        *rc_out = ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate FFI scratch");
        return 1;
    }
    CUdeviceptr *patch_dst = fs->cg_patch_dst;
    CUdeviceptr *copy_dst = fs->cg_copy_dst;
    uint64_t *alloc_hs = fs->cg_alloc_hs;
    int n_alloced = 0;
    char errbuf[256] = {0};
    if (reuse) {
        for (int j = 0; j < pl->cg_n_out; ++j) {
            if (reuse_slots[j]->dtype != pl->cg_out_dtype[j]) {
                *rc_out = ffi_fail(RT_FFI_E_DTYPE, "ERR_INVALID_ARG reuse output %d dtype mismatch", j);
                return 1;
            }
            if (reuse_slots[j]->numel != pl->cg_out_numel[j] || reuse_slots[j]->nbytes != pl->cg_out_nbytes[j]) {
                *rc_out = ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG reuse output %d size mismatch", j);
                return 1;
            }
        }
        ffi_plan_cg_build_reuse_dsts(st, pl, in_slots, n_in, reuse_slots, patch_dst, copy_dst);
    } else {
        for (int j = 0; j < pl->cg_n_out; ++j) {
            if (rt_alloc_slot(st, pl->cg_out_dtype[j], pl->cg_out_numel[j], &alloc_hs[j], errbuf, sizeof(errbuf)) < 0) {
                for (int k = 0; k < n_alloced; ++k) rt_free_slot_idx(st, rt_handle_slot(alloc_hs[k]));
                *rc_out = ffi_fail(RT_FFI_E_OOM, "ERR_OOM %s", errbuf[0] ? errbuf : "plan output allocation failed");
                return 1;
            }
            n_alloced = j + 1;
            copy_dst[j] = st->slots[rt_handle_slot(alloc_hs[j])].dev_ptr;
            patch_dst[j] = copy_dst[j];
        }
    }
    bool launched = false;
    if (!rt_plan_cg_stage_io(st, pl, in_slots, patch_dst)) goto cg_fail;
    launched = true;
    if (st->cu.cuGraphLaunch(pl->cg_exec, st->cu.stream) != CUDA_SUCCESS) goto cg_fail;
    rt_plan_optim_rounds_apply(&optim_txn);
    if (!rt_plan_cg_copy_outputs_to(st, pl, copy_dst)) goto cg_fail;
    if (do_async) {
        if (!skip_async_mark) rt_plan_async_mark(st, pl);
    } else if (rt_cuda_sync(st) != CUDA_SUCCESS) {
        goto cg_fail;
    } else if (pl->cg_async_pending && pl->cg_async_stream == st->cu.stream) {
        pl->cg_async_pending = false;
        pl->cg_async_stream = NULL;
        pl->cg_async_ev_recorded = false;
        pl->cg_async_epoch = 0;
    }
    pl->cg_replays++;
    rt_plan_cg_track_ptrs(pl, in_slots, (int)n_in);
    *out_n = pl->cg_n_out;
    if (!reuse) {
        for (int j = 0; j < pl->cg_n_out; ++j) out_handles[j] = (int64_t)alloc_hs[j];
    }
    *rc_out = RT_FFI_OK;
    return 1;
cg_fail:
    {
        bool sync_ok = (rt_cuda_sync(st) == CUDA_SUCCESS) && !st->poisoned;
        if (sync_ok) {
            for (int k = 0; k < n_alloced; ++k) rt_free_slot_idx(st, rt_handle_slot(alloc_hs[k]));
        } else {
            st->poisoned = true;
        }
    }
    rt_plan_cg_destroy(st, pl);
    pl->cg_disabled = true;
    rt_plan_scratch_mark_dirty(pl);
    if (st->poisoned || (launched && pl->cg_mutates_ext)) {
        st->poisoned = true;
        *rc_out = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED CUDA Graph replay failed");
        return 1;
    }
    return 0;
}

/* Cold / first-capture / CPU eager plan run; copies into reuse_slots and frees temporaries if REUSE_OUTS. */
static int32_t ffi_plan_run_cold_locked(RtState *st, RtCompiledPlan *pl, const int64_t *in_handles, int32_t n_in,
                                        int64_t *out_handles, RtSlot **reuse_slots, int32_t max_out, int32_t *out_n,
                                        uint32_t flags) {
    char *req = g_ffi_active_slot->req;
    size_t pos = 0;
    ffi_put_str(req, &pos, "V1 1 PLAN_RUN");
    ffi_put_i64(req, &pos, (int64_t)pl->id);
    ffi_put_u64(req, &pos, (uint64_t)n_in);
    for (int32_t i = 0; i < n_in; ++i) ffi_put_u64(req, &pos, (uint64_t)in_handles[i]);
    ffi_put_str(req, &pos, " 0");
    req[pos] = '\0';
    RtFfiScratch *fs = ffi_ensure_scratch(st);
    if (!fs) return ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate FFI scratch");
    const char *payload = NULL;
    int32_t rc = ffi_dispatch_internal(st, req, &payload);
    if (rc != RT_FFI_OK) return rc;
    uint64_t *tmp_hs = fs->cold_tmp_hs;
    int32_t nout = 0;
    rc = ffi_parse_handles(payload, tmp_hs, max_out, &nout);
    if (rc != RT_FFI_OK) return rc;
    if (!(flags & RT_FFI_PLAN_REUSE_OUTS)) {
        for (int32_t j = 0; j < nout; ++j) out_handles[j] = (int64_t)tmp_hs[j];
        *out_n = nout;
        return RT_FFI_OK;
    }
    int32_t copy_rc = RT_FFI_OK;
    for (int32_t j = 0; j < nout; ++j) {
        RtSlot *src = rt_lookup_handle(st, tmp_hs[j]);
        if (!src || src->dtype != reuse_slots[j]->dtype) {
            copy_rc = ffi_fail(RT_FFI_E_DTYPE, "ERR_INVALID_ARG reuse output %d dtype mismatch", (int)j);
            break;
        }
        if (src->numel != reuse_slots[j]->numel || src->nbytes != reuse_slots[j]->nbytes) {
            copy_rc = ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG reuse output %d size mismatch", (int)j);
            break;
        }
    }
    if (copy_rc == RT_FFI_OK) {
        ht_dense_invalidate(st);
        bool queued_async_dtod = false;
        for (int32_t j = 0; j < nout; ++j) {
            RtSlot *src = rt_lookup_handle(st, tmp_hs[j]);
            if (src->nbytes == 0) continue;
            if (st->is_cuda) {
                CUresult cu_rc = st->cu.cuMemcpyDtoDAsync_v2
                                     ? st->cu.cuMemcpyDtoDAsync_v2(reuse_slots[j]->dev_ptr, src->dev_ptr, src->nbytes,
                                                                   st->cu.stream)
                                     : st->cu.cuMemcpyDtoD_v2(reuse_slots[j]->dev_ptr, src->dev_ptr, src->nbytes);
                if (cu_rc != CUDA_SUCCESS) {
                    copy_rc = ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA DtoD copy into reuse output failed");
                    break;
                }
                if (st->cu.cuMemcpyDtoDAsync_v2) queued_async_dtod = true;
            } else {
                rt_wpack_invalidate_slot(st, (uint64_t)out_handles[j], reuse_slots[j]->host_ptr);
                if (reuse_slots[j]->is_mmap) {
                    if (!ffi_host_copy_guarded(FFI_MOVE_BYTES, reuse_slots[j]->host_ptr, src->host_ptr, src->nbytes)) {
                        copy_rc = ffi_mmap_fault(true);
                        break;
                    }
                } else {
                    memmove(reuse_slots[j]->host_ptr, src->host_ptr, src->nbytes);
                }
            }
        }
        if (st->is_cuda && !st->cu.is_capturing) {
            if (copy_rc == RT_FFI_OK) {
                if (rt_cuda_sync(st) != CUDA_SUCCESS) {
                    copy_rc = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED sync after reuse output copy failed");
                }
            } else if (queued_async_dtod) {
                /* Drain any earlier async DtoD before releasing tmp_hs back to the device pool. */
                (void)rt_cuda_sync(st);
            }
        }
    }
    for (int32_t j = 0; j < nout; ++j) {
        if (rt_lookup_handle(st, tmp_hs[j])) rt_free_slot_idx(st, rt_handle_slot(tmp_hs[j]));
    }
    if (copy_rc == RT_FFI_OK) *out_n = nout;
    return copy_rc;
}

/* Executes one step of compiled plan pl with pre-validated in_slots / reuse_slots under g_ffi_mu. */
static int32_t ffi_plan_run_resolved_locked(RtState *st, RtCompiledPlan *pl, const int64_t *in_handles,
                                            RtSlot **in_slots, int32_t n_in, int64_t *out_handles,
                                            RtSlot **reuse_slots, int32_t max_out, int32_t *out_n, uint32_t flags,
                                            bool skip_async_mark) {
    if ((flags & RT_FFI_PLAN_CG_PATCH) != 0u && (!pl->cgraph_enable || !pl->cg_patch_enable) &&
        st->plan_cgraph_mode >= 0 && st->is_cuda && st->cu.loaded && !st->cu.is_capturing) {
        const char *cg_env = getenv("ALIEN_ML_PLAN_CGRAPH");
        bool cg_env_off = (st->plan_cgraph_mode == 0 && cg_env != NULL && strcmp(cg_env, "0") == 0);
        if (!cg_env_off && rt_cgraph_plan_supported(st) && rt_plan_is_cgraph_safe(pl)) {
            if (!pl->cgraph_enable) {
                pl->cgraph_enable = true;
                pl->cg_bind_enable = true;
                pl->cg_bcopy_enable = true;
            }
            if (!pl->cg_patch_enable && !pl->has_adamw_multi_in_ref) {
                const char *ren = getenv("ALIEN_ML_PLAN_CG_PATCH_RELEASE");
                pl->cg_patch_enable = true;
                pl->cg_patch_release = !(ren != NULL && strcmp(ren, "0") == 0);
                if (pl->cg_captured && !pl->cg_patch && !rt_plan_cg_destroy(st, pl)) {
                    return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED destroy prior graph for CG_PATCH failed");
                }
            }
        }
    }
    if (pl->cg_async_pending && pl->cg_async_stream != st->cu.stream && !rt_plan_async_join(st, pl)) {
        return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED join of plan async replay failed");
    }
    int32_t cg_rc = RT_FFI_OK;
    if (ffi_plan_try_cg_replay(st, pl, in_slots, n_in, out_handles, reuse_slots, out_n, flags,
                               skip_async_mark, &cg_rc)) {
        return cg_rc;
    }
    return ffi_plan_run_cold_locked(st, pl, in_handles, n_in, out_handles, reuse_slots, max_out, out_n, flags);
}

/* Executes one step of compiled plan pl under g_ffi_mu. */
static int32_t ffi_plan_run_one_locked(RtState *st, RtCompiledPlan *pl, const int64_t *in_handles, int32_t n_in,
                                       int64_t *out_handles, int32_t max_out, int32_t *out_n, uint32_t flags) {
    RtFfiScratch *fs = ffi_ensure_scratch(st);
    if (!fs) return ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate FFI scratch");
    RtSlot **in_slots = fs->one_in_slots;
    for (int32_t i = 0; i < n_in; ++i) {
        if (in_handles[i] <= 0 || !(in_slots[i] = rt_lookup_handle(st, (uint64_t)in_handles[i]))) {
            return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE invalid PLAN_RUN input handle at index %d", (int)i);
        }
    }
    if (!ffi_plan_check_mmap_handles(st, pl, in_handles, n_in)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s", RT_MMAP_OP_ERR);
    }
    RtSlot **reuse_slots = fs->one_reuse_slots;
    if ((flags & RT_FFI_PLAN_REUSE_OUTS) != 0u) {
        int32_t vrc = ffi_plan_validate_reuse_outs(st, pl->n_outputs, out_handles, reuse_slots);
        if (vrc != RT_FFI_OK) return vrc;
        if (pl->cg_captured && pl->cg_n_out == pl->n_outputs) {
            for (int32_t j = 0; j < pl->n_outputs; ++j) {
                if (reuse_slots[j]->dtype != pl->cg_out_dtype[j]) {
                    return ffi_fail(RT_FFI_E_DTYPE, "ERR_INVALID_ARG reuse output %d dtype mismatch", (int)j);
                }
                if (reuse_slots[j]->numel != pl->cg_out_numel[j] || reuse_slots[j]->nbytes != pl->cg_out_nbytes[j]) {
                    return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG reuse output %d size mismatch", (int)j);
                }
            }
        }
    }
    return ffi_plan_run_resolved_locked(st, pl, in_handles, in_slots, n_in, out_handles, reuse_slots,
                                        max_out, out_n, flags, false);
}

RT_FFI_API int32_t alien_ml_ffi_plan_run_handles(RtFfiState *handle, int32_t plan_id, const int64_t *in_handles,
                                                 int32_t n_in, int64_t *out_handles, int32_t max_out, int32_t *out_n,
                                                 uint32_t flags) {
    if (plan_id <= 0 || n_in < 0 || n_in > RT_PLAN_MAX_IO || max_out < 0 || max_out > RT_PLAN_MAX_IO ||
        (n_in > 0 && in_handles == NULL) || (max_out > 0 && out_handles == NULL) || out_n == NULL ||
        (flags & ~RT_FFI_PLAN_FLAGS_MASK) != 0u) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG bad plan_run_handles arguments");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_n = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    RtCompiledPlan *pl = rt_plan_lookup(st, (int)plan_id);
    if (!pl) return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG unknown plan_id"));
    if (n_in != pl->n_inputs) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG plan expects %d inputs, got %d",
                                  pl->n_inputs, (int)n_in));
    }
    if (pl->n_outputs > max_out) {
        *out_n = pl->n_outputs;
        return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE plan has %d outputs, max_out is %d",
                                  pl->n_outputs, (int)max_out));
    }
    rc = ffi_plan_run_one_locked(st, pl, in_handles, n_in, out_handles, max_out, out_n, flags);
    return ffi_leave(rc);
}

/* Releases output handles allocated by step 0 of plan_run_repeat / plan_sync_io on error. */
static void ffi_plan_free_owned_outs(RtState *st, int64_t *out_handles, int32_t owned_n) {
    for (int32_t j = 0; j < owned_n; ++j) {
        if (out_handles[j] > 0 && rt_lookup_handle(st, (uint64_t)out_handles[j])) {
            rt_free_slot_idx(st, rt_handle_slot((uint64_t)out_handles[j]));
        }
        out_handles[j] = 0;
    }
}

RT_FFI_API int32_t alien_ml_ffi_plan_run_repeat(RtFfiState *handle, int32_t plan_id, int32_t n_steps,
                                                const int64_t *in_handles_table, int32_t n_in, int32_t per_step_inputs,
                                                int64_t *out_handles, int32_t max_out, int32_t *out_n, uint32_t flags) {
    if (plan_id <= 0 || n_steps <= 0 || n_steps > 1000000 || n_in < 0 || n_in > RT_PLAN_MAX_IO ||
        (n_in > 0 && in_handles_table == NULL) || (per_step_inputs != 0 && per_step_inputs != 1) ||
        max_out < 0 || max_out > RT_PLAN_MAX_IO || (max_out > 0 && out_handles == NULL) || out_n == NULL ||
        (flags & ~RT_FFI_PLAN_FLAGS_MASK) != 0u) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG bad plan_run_repeat arguments");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_n = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    RtCompiledPlan *pl = rt_plan_lookup(st, (int)plan_id);
    if (!pl) return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG unknown plan_id"));
    if (n_in != pl->n_inputs) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG plan expects %d inputs, got %d",
                                  pl->n_inputs, (int)n_in));
    }
    if (pl->n_outputs > max_out) {
        *out_n = pl->n_outputs;
        return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE plan has %d outputs, max_out is %d",
                                  pl->n_outputs, (int)max_out));
    }
    bool caller_reuse = (flags & RT_FFI_PLAN_REUSE_OUTS) != 0u;
    int32_t owned_n = 0;
    uint32_t step_flags = flags | RT_FFI_PLAN_ASYNC;
    for (int32_t step = 0; step < n_steps; ++step) {
        const int64_t *step_ins =
            (n_in > 0) ? (per_step_inputs ? &in_handles_table[(size_t)step * (size_t)n_in] : in_handles_table) : NULL;
        uint32_t cur_flags = (step == 0) ? step_flags : (step_flags | RT_FFI_PLAN_REUSE_OUTS);
        rc = ffi_plan_run_one_locked(st, pl, step_ins, n_in, out_handles, max_out, out_n, cur_flags);
        if (rc != RT_FFI_OK) {
            bool sync_ok = true;
            if (st->is_cuda && st->cu.loaded && !st->cu.is_capturing) {
                sync_ok = rt_plan_join_async_all(st) && (rt_cuda_sync(st) == CUDA_SUCCESS) && !st->poisoned;
                if (!sync_ok) st->poisoned = true;
            }
            if (!caller_reuse && owned_n > 0) {
                if (sync_ok && !st->poisoned) {
                    ffi_plan_free_owned_outs(st, out_handles, owned_n);
                } else {
                    for (int32_t j = 0; j < owned_n; ++j) out_handles[j] = 0;
                }
            }
            if (st->poisoned && rc != RT_FFI_E_POISONED) {
                rc = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED sync in plan_run_repeat failed");
            }
            *out_n = 0;
            return ffi_leave(rc);
        }
        if (step == 0 && !caller_reuse) owned_n = *out_n;
    }
    if (st->is_cuda && st->cu.loaded && !st->cu.is_capturing &&
        ((flags & RT_FFI_PLAN_ASYNC) == 0u || !ffi_plan_async_allowed(st))) {
        if (!rt_plan_join_async_all(st) || rt_cuda_sync(st) != CUDA_SUCCESS) {
            st->poisoned = true;
            if (!caller_reuse && owned_n > 0) {
                for (int32_t j = 0; j < owned_n; ++j) out_handles[j] = 0;
            }
            *out_n = 0;
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED final sync in plan_run_repeat failed"));
        }
    }
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_pinned_alloc(RtFfiState *handle, uint64_t nbytes, void **out_ptr) {
    if (out_ptr == NULL || nbytes == 0 || nbytes > (UINT64_C(1) << 40)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG bad pinned_alloc size or out_ptr");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_ptr = NULL;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (g_ffi_pinned_len == g_ffi_pinned_cap) {
        size_t ncap = g_ffi_pinned_cap ? g_ffi_pinned_cap * 2u : 16u;
        FfiPinnedEntry *nb = (FfiPinnedEntry *)realloc(g_ffi_pinned, ncap * sizeof(*nb));
        if (!nb) return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM pinned table allocation failed"));
        g_ffi_pinned = nb;
        g_ffi_pinned_cap = ncap;
    }
    void *ptr = NULL;
    bool is_cu_host = false;
    if (st->is_cuda) {
        int cap_st = rt_cuda_capture_state(st);
        if (cap_st > 0) {
            return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE pinned_alloc not allowed during capture"));
        }
        if (cap_st < 0) {
            st->poisoned = true;
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamIsCapturing failed"));
        }
        if (!st->cu.loaded || st->cu.dl_handle == NULL) {
            return ffi_leave(ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA driver unavailable for cuMemHostAlloc"));
        }
        CUresult (*fn_alloc)(void **, size_t, unsigned int) = NULL;
        rt_cuda_load_opt_sym(st->cu.dl_handle, "cuMemHostAlloc", &fn_alloc);
        if (fn_alloc == NULL) {
            return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED cuMemHostAlloc unavailable"));
        }
        if (fn_alloc(&ptr, (size_t)nbytes, 1u) != CUDA_SUCCESS || ptr == NULL) {
            return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM cuMemHostAlloc failed"));
        }
        is_cu_host = true;
    } else {
        if (posix_memalign(&ptr, 64u, (size_t)nbytes) != 0 || ptr == NULL) {
            return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM pinned host buffer allocation failed"));
        }
    }
    g_ffi_pinned[g_ffi_pinned_len].ptr = ptr;
    g_ffi_pinned[g_ffi_pinned_len].sid = g_ffi_active_slot->session_id;
    g_ffi_pinned[g_ffi_pinned_len].is_cu_host = is_cu_host;
    g_ffi_pinned[g_ffi_pinned_len].orphaned = false;
    g_ffi_pinned_len++;
    *out_ptr = ptr;
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_pinned_free(RtFfiState *handle, void *ptr) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    if (ptr == NULL) return ffi_leave(RT_FFI_OK);
    uint64_t sid = g_ffi_active_slot->session_id;
    for (size_t i = 0; i < g_ffi_pinned_len; ++i) {
        if (g_ffi_pinned[i].ptr == ptr && g_ffi_pinned[i].sid == sid) {
            bool is_cu_host = g_ffi_pinned[i].is_cu_host;
            bool orphaned = g_ffi_pinned[i].orphaned;
            if (is_cu_host) {
                if (st->poisoned) {
                    return ffi_leave(ffi_fail(RT_FFI_E_POISONED,
                                              "ERR_SESSION_POISONED pinned_free refused on poisoned session"));
                }
                if (st->is_cuda && st->cu.loaded) {
                    int cap_st = rt_cuda_capture_state(st);
                    if (cap_st > 0) {
                        return ffi_leave(
                            ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE pinned_free not allowed during capture"));
                    }
                    if (cap_st < 0) {
                        st->poisoned = true;
                        return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamIsCapturing failed"));
                    }
                    if (!rt_cuda_drain_async_dma(st)) {
                        return ffi_leave(ffi_fail(st->poisoned ? RT_FFI_E_POISONED : RT_FFI_E_UNSUPPORTED,
                                                  "%s failed to drain pending async DMA before pinned_free",
                                                  st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CAPTURE"));
                    }
                    if (!rt_plan_join_async_all(st) || rt_cuda_sync(st) != CUDA_SUCCESS) {
                        st->poisoned = true;
                        return ffi_leave(ffi_fail(RT_FFI_E_POISONED,
                                                  "ERR_SESSION_POISONED CUDA sync failed before pinned_free"));
                    }
                    int32_t peer_rc = RT_FFI_E_POISONED;
                    const char *peer_msg = "ERR_SESSION_POISONED peer async DMA drain failed before pinned_free";
                    if (!ffi_drain_peer_sessions_for_pinned(st, sid, &peer_rc, &peer_msg)) {
                        return ffi_leave(ffi_fail(peer_rc, "%s", peer_msg));
                    }
                }
                if (orphaned) {
                    (void)rt_cublas_defer_stuck_handle(ptr);
                } else {
                    CUresult (*fn_free)(void *) = NULL;
                    if (st->is_cuda && st->cu.loaded && st->cu.dl_handle != NULL) {
                        rt_cuda_load_opt_sym(st->cu.dl_handle, "cuMemFreeHost", &fn_free);
                    }
                    if (fn_free == NULL || fn_free(ptr) != CUDA_SUCCESS) {
                        return ffi_leave(ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuMemFreeHost failed"));
                    }
                }
            } else {
                free(ptr);
            }
            g_ffi_pinned[i] = g_ffi_pinned[g_ffi_pinned_len - 1u];
            g_ffi_pinned_len--;
            if (g_ffi_pinned_len == 0) {
                free(g_ffi_pinned);
                g_ffi_pinned = NULL;
                g_ffi_pinned_cap = 0;
            }
            return ffi_leave(RT_FFI_OK);
        }
    }
    return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG unknown or already-freed pinned pointer"));
}

/* Validates and resolves all inputs, mmap constraints, REUSE_OUTS handles/shapes, and output buffer caps
 * once before enqueueing any async H2D uploads or executing any plan ops (M3). */
static int32_t ffi_plan_sync_io_prevalidate_locked(RtState *st, RtCompiledPlan *pl, const int64_t *in_handles,
                                                   const void *const *in_host_ptrs, const uint64_t *in_nbytes,
                                                   int32_t n_in, const int64_t *out_handles,
                                                   void *const *out_host_ptrs, const uint64_t *out_caps,
                                                   uint32_t flags, RtSlot **in_slots, RtSlot **reuse_slots) {
    for (int32_t i = 0; i < n_in; ++i) {
        if (in_handles[i] <= 0) {
            return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE invalid PLAN_RUN input handle at index %d", (int)i);
        }
        if (in_host_ptrs != NULL && in_host_ptrs[i] != NULL) {
            int32_t vrc = ffi_write_validate_locked(st, (uint64_t)in_handles[i], in_host_ptrs[i], in_nbytes[i],
                                                    &in_slots[i]);
            if (vrc != RT_FFI_OK) return vrc;
        } else {
            in_slots[i] = rt_lookup_handle(st, (uint64_t)in_handles[i]);
            if (!in_slots[i]) {
                return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE invalid PLAN_RUN input handle at index %d", (int)i);
            }
        }
    }
    if (!ffi_plan_check_mmap_handles(st, pl, in_handles, n_in)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s", RT_MMAP_OP_ERR);
    }
    bool reuse = (flags & RT_FFI_PLAN_REUSE_OUTS) != 0u;
    if (reuse) {
        int32_t vrc = ffi_plan_validate_reuse_outs(st, pl->n_outputs, out_handles, reuse_slots);
        if (vrc != RT_FFI_OK) return vrc;
        if (pl->cg_captured && pl->cg_n_out == pl->n_outputs) {
            for (int32_t j = 0; j < pl->n_outputs; ++j) {
                if (reuse_slots[j]->dtype != pl->cg_out_dtype[j]) {
                    return ffi_fail(RT_FFI_E_DTYPE, "ERR_INVALID_ARG reuse output %d dtype mismatch", (int)j);
                }
                if (reuse_slots[j]->numel != pl->cg_out_numel[j] || reuse_slots[j]->nbytes != pl->cg_out_nbytes[j]) {
                    return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG reuse output %d size mismatch", (int)j);
                }
            }
        }
    }
    if (out_host_ptrs != NULL) {
        for (int32_t j = 0; j < pl->n_outputs; ++j) {
            if (out_host_ptrs[j] == NULL) continue;
            if (st->is_cuda && st->cu.is_capturing) {
                return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_DOWNLOAD);
            }
            if (reuse && (uint64_t)reuse_slots[j]->nbytes > out_caps[j]) {
                return ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE output %d of %zu bytes exceeds cap", (int)j,
                                reuse_slots[j]->nbytes);
            }
            if (!reuse && pl->cg_captured && pl->cg_n_out == pl->n_outputs &&
                (uint64_t)pl->cg_out_nbytes[j] > out_caps[j]) {
                return ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE output %d of %zu bytes exceeds cap", (int)j,
                                pl->cg_out_nbytes[j]);
            }
        }
    }
    return RT_FFI_OK;
}

/* Async H2D / CPU upload of pre-validated inputs for alien_ml_ffi_plan_sync_io (caller holds g_ffi_mu). */
static int32_t ffi_sync_io_h2d_locked(RtState *st, RtSlot *const *in_slots, const void *const *in_host_ptrs,
                                      const uint64_t *in_nbytes, int32_t n_in) {
    if (in_host_ptrs == NULL || n_in == 0) return RT_FFI_OK;
    bool cuda_async = st->is_cuda && !st->cu.is_capturing && st->cu.cuMemcpyHtoDAsync_v2 != NULL;
    if (cuda_async) ht_dense_invalidate(st);
    for (int32_t i = 0; i < n_in; ++i) {
        if (in_host_ptrs[i] == NULL || in_nbytes[i] == 0) continue;
        if (cuda_async && in_slots[i]->is_cuda) {
            if (st->cu.cuMemcpyHtoDAsync_v2(in_slots[i]->dev_ptr, in_host_ptrs[i], (size_t)in_nbytes[i],
                                            st->cu.stream) != CUDA_SUCCESS) {
                return ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuMemcpyHtoDAsync_v2 failed at input %d", (int)i);
            }
            st->cu.async_dma_pending = true;
            st->cu.async_dma_stream = st->cu.stream;
        } else {
            int32_t wrc = ffi_write_slot_locked(st, in_slots[i], in_host_ptrs[i], in_nbytes[i]);
            if (wrc != RT_FFI_OK) return wrc;
        }
    }
    return RT_FFI_OK;
}

/* Async D2H / CPU download of outputs for alien_ml_ffi_plan_sync_io (caller holds g_ffi_mu). */
static int32_t ffi_sync_io_d2h_locked(RtState *st, const int64_t *out_handles, RtSlot *const *reuse_slots,
                                      void *const *out_host_ptrs, const uint64_t *out_caps, uint64_t *out_nbytes,
                                      int32_t n_out, bool *queued_async_out) {
    if (queued_async_out) *queued_async_out = false;
    RtSlot *const *slots = reuse_slots;
    if (!slots) {
        RtFfiScratch *fs = ffi_ensure_scratch(st);
        if (!fs) return ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate FFI scratch");
        RtSlot **slots_buf = fs->d2h_slots;
        for (int32_t j = 0; j < n_out; ++j) {
            slots_buf[j] = rt_lookup_handle(st, (uint64_t)out_handles[j]);
            if (!slots_buf[j]) return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE missing output slot %d", (int)j);
        }
        slots = slots_buf;
    }
    for (int32_t j = 0; j < n_out; ++j) {
        if (out_nbytes != NULL) out_nbytes[j] = (uint64_t)slots[j]->nbytes;
        if (out_host_ptrs != NULL && out_host_ptrs[j] != NULL && (uint64_t)slots[j]->nbytes > out_caps[j]) {
            return ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE output %d of %zu bytes exceeds cap", (int)j,
                            slots[j]->nbytes);
        }
    }
    if (out_host_ptrs == NULL) return RT_FFI_OK;
    for (int32_t j = 0; j < n_out; ++j) {
        if (out_host_ptrs[j] == NULL || slots[j]->nbytes == 0) continue;
        if (slots[j]->is_cuda) {
            if (st->cu.is_capturing) {
                return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s", RT_CGRAPH_NO_DOWNLOAD);
            }
            CUresult cu_rc =
                st->cu.cuMemcpyDtoHAsync_v2 != NULL
                    ? st->cu.cuMemcpyDtoHAsync_v2(out_host_ptrs[j], slots[j]->dev_ptr, slots[j]->nbytes, st->cu.stream)
                    : st->cu.cuMemcpyDtoH_v2(out_host_ptrs[j], slots[j]->dev_ptr, slots[j]->nbytes);
            if (cu_rc != CUDA_SUCCESS) {
                return ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cuMemcpyDtoHAsync_v2 failed at output %d", (int)j);
            }
            if (st->cu.cuMemcpyDtoHAsync_v2 != NULL) {
                st->cu.async_dma_pending = true;
                st->cu.async_dma_stream = st->cu.stream;
                if (queued_async_out) *queued_async_out = true;
            }
        } else {
            int32_t crc = ffi_copy_out(st, slots[j], out_host_ptrs[j], slots[j]->nbytes);
            if (crc != RT_FFI_OK) return crc;
        }
    }
    return RT_FFI_OK;
}

RT_FFI_API int32_t alien_ml_ffi_plan_sync_io(RtFfiState *handle, int32_t plan_id, const int64_t *in_handles,
                                             const void *const *in_host_ptrs, const uint64_t *in_nbytes, int32_t n_in,
                                             int64_t *out_handles, void *const *out_host_ptrs, const uint64_t *out_caps,
                                             uint64_t *out_nbytes, int32_t max_out, int32_t *out_n, uint32_t flags) {
    if (plan_id <= 0 || n_in < 0 || n_in > RT_PLAN_MAX_IO || max_out < 0 || max_out > RT_PLAN_MAX_IO ||
        (n_in > 0 && in_handles == NULL) || (n_in > 0 && in_host_ptrs != NULL && in_nbytes == NULL) ||
        (max_out > 0 && out_handles == NULL) || (max_out > 0 && out_host_ptrs != NULL && out_caps == NULL) ||
        out_n == NULL || (flags & ~RT_FFI_PLAN_FLAGS_MASK) != 0u) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG bad plan_sync_io arguments");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_n = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    RtCompiledPlan *pl = rt_plan_lookup(st, (int)plan_id);
    if (!pl) return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG unknown plan_id"));
    if (n_in != pl->n_inputs) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG plan expects %d inputs, got %d",
                                  pl->n_inputs, (int)n_in));
    }
    if (pl->n_outputs > max_out) {
        *out_n = pl->n_outputs;
        return ffi_leave(ffi_fail(RT_FFI_E_OVERFLOW, "ERR_TOO_LARGE plan has %d outputs, max_out is %d",
                                  pl->n_outputs, (int)max_out));
    }
    RtFfiScratch *fs = ffi_ensure_scratch(st);
    if (!fs) return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate FFI scratch"));
    RtSlot **in_slots = fs->sync_in_slots;
    RtSlot **reuse_slots = fs->sync_reuse_slots;
    rc = ffi_plan_sync_io_prevalidate_locked(st, pl, in_handles, in_host_ptrs, in_nbytes, n_in, out_handles,
                                             out_host_ptrs, out_caps, flags, in_slots, reuse_slots);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    bool caller_reuse = (flags & RT_FFI_PLAN_REUSE_OUTS) != 0u;
    bool sync_after = (flags & RT_FFI_PLAN_ASYNC) == 0u;
    bool has_cuda_h2d = false;
    if (in_host_ptrs != NULL && st->is_cuda) {
        for (int32_t i = 0; i < n_in; ++i) {
            if (in_host_ptrs[i] != NULL && in_nbytes[i] > 0 && in_slots[i]->is_cuda) {
                has_cuda_h2d = true;
                break;
            }
        }
    }
    if (has_cuda_h2d && !ffi_join_async_if_pending(st)) {
        return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan join failed before sync_io h2d"));
    }
    rc = ffi_sync_io_h2d_locked(st, in_slots, in_host_ptrs, in_nbytes, n_in);
    if (rc != RT_FFI_OK) goto sync_err;
    rc = ffi_plan_run_resolved_locked(st, pl, in_handles, in_slots, n_in, out_handles, reuse_slots, max_out, out_n,
                                      flags | RT_FFI_PLAN_ASYNC, sync_after);
    if (rc != RT_FFI_OK) goto sync_err;
    bool queued_async_d2h = false;
    rc = ffi_sync_io_d2h_locked(st, out_handles, caller_reuse ? reuse_slots : NULL, out_host_ptrs, out_caps,
                                out_nbytes, *out_n, &queued_async_d2h);
    if (rc != RT_FFI_OK) goto sync_err;
    if (st->is_cuda && st->cu.loaded && !st->cu.is_capturing) {
        if (!sync_after && ffi_plan_async_allowed(st)) {
            /* Track queued async D2H under pl's async marker so ffi_free / pinned_free / rpc join it. */
            if (queued_async_d2h) rt_plan_async_mark(st, pl);
        } else if (rt_cuda_sync(st) != CUDA_SUCCESS || !rt_plan_join_async_all(st)) {
            rc = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED sync in plan_sync_io failed");
            goto sync_err;
        }
    }
    return ffi_leave(RT_FFI_OK);
sync_err:
    {
        bool sync_ok = true;
        if (st->is_cuda && st->cu.loaded && !st->cu.is_capturing) {
            sync_ok = (rt_cuda_sync(st) == CUDA_SUCCESS) && rt_plan_join_async_all(st) && !st->poisoned;
            if (!sync_ok) st->poisoned = true;
        }
        if (!caller_reuse && *out_n > 0) {
            if (sync_ok && !st->poisoned) {
                ffi_plan_free_owned_outs(st, out_handles, *out_n);
            } else {
                for (int32_t j = 0; j < *out_n; ++j) out_handles[j] = 0;
            }
        }
        if (st->poisoned && rc != RT_FFI_E_POISONED) {
            rc = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED sync in plan_sync_io failed");
        }
    }
    *out_n = 0;
    return ffi_leave(rc);
}

/* dlclose (or exit): hand SIGBUS back to the handler we replaced, so no handler points into unmapped code,
 * also when a session was left live (a contract violation; its next guarded access would install the guard
 * again). Holding the entry mutex keeps every guarded access out meanwhile. A call still running on another
 * thread, or a fork() child whose SIGBUS state may be half-updated, leaves the handler installed. */
__attribute__((destructor)) static void ffi_library_fini(void) {
    if (g_ffi_fork_state == FFI_FORK_UNUSABLE || g_ffi_fork_state == FFI_FORK_VULKAN) return;
    if (pthread_mutex_trylock(&g_ffi_mu) != 0) return;
    if (g_ffi_fork_state == FFI_FORK_ABANDONED) {
        ffi_fork_drop_inherited();
        g_ffi_fork_state = FFI_FORK_NONE;
    }
    (void)rt_sigbus_fini();
    pthread_mutex_unlock(&g_ffi_mu);
}

#include "alien_ml_dlpack.c"
#include "rt_ffi_shampoo.h"
#include "rt_ffi_quant.h"
#include "rt_ffi_dist.h"
#include "rt_ffi_swish_ln.h"
#include "rt_ffi_sm90a_wgmma.h"
#include "rt_ffi_fp8_lt.h"

#if defined(ALIEN_ML_RT_FFI_SELFTEST) && !defined(ALIEN_ML_RT_FFI_WHITEBOX_ONLY)

/* Standalone C self-test of the in-process ABI (built as an executable, not part of the library):
 *   cc ... -DALIEN_ML_RT_FFI_SELFTEST ext/ml/alien_ml_rt_lib.c ext/ml/build/rt_dlpack_leaves.o ext/ml/build/rt_dw_stream_leaves.o -o rt_ffi_selftest -pthread -ldl -lm
 * tests/ml/m13_ffi_inproc_rt_test.aln builds it with -O3, ASan+UBSan and TSan. The concurrent-caller, DLPack-race,
 * DMA / host-reduce, cuBLASLt workspace, scratch-OOM, small-stack, and extension-ownership whitebox checks run in
 * tests/ml/m20_rt_cpu_selftest_ffi_test.aln, and the mock-CUDA checks (M5 context binding, H1 DLPack exports,
 * device-buffer pins, poisoned-session guards, CUDA extension ownership, the W31D capture-scratch and stuck-capture
 * invariants, the session-id limit and the TBE fast-path mutation boundary) run in
 * tests/ml/m21_rt_cuda_selftest_ffi_test.aln (Pure-Alien suites over a whitebox-only include of this file). This
 * file keeps the ABI version / unknown-backend / optimizer checks and the SA_SIGINFO SIGBUS chaining and uninstall
 * regressions (M3: also racing a re-install, one-shot host handlers, and fork() children leaving through exit()
 * while another thread held the guard lock).
 *   rt_ffi_selftest                               run every in-process check
 *   rt_ffi_selftest --dlopen <lib.so>             run the SIGBUS chaining / dlclose check against a built library
 *   rt_ffi_selftest --dlopen-plan-clean <lib.so>  run the mock-CUDA clean plan unload check against a built library
 * With ALIEN_ML_ALLOW_MOCK=1 and ALIEN_ML_CUDA_LIB pointing at the context-tracking mock built by m13, the --dlopen
 * run adds the mock-CUDA clean plan and stuck-capture DSO pin checks. */

static int g_st_fail = 0;

/* Records one failed expectation without stopping, so a run reports every broken check. */
static void st_check(bool ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "[FAIL] %s (last_error=%s)\n", what, alien_ml_ffi_last_error());
        g_st_fail++;
    }
}

/* Sends one V1 line and returns the response length; the response is NUL-terminated in out. */
static int32_t st_rpc(RtFfiState *st, const char *line, char *out, size_t cap, uint64_t *n) {
    *n = 0;
    int32_t rc = alien_ml_ffi_rpc(st, line, strlen(line), out, cap - 1, n);
    out[*n < cap ? *n : cap - 1] = '\0';
    return rc;
}

/* Runs an op line and parses the single handle of "OK <id> <h>". */
static uint64_t st_op(RtFfiState *st, const char *line) {
    char out[256];
    uint64_t n = 0;
    if (st_rpc(st, line, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK ", 3) != 0) {
        fprintf(stderr, "[FAIL] op %s -> %s\n", line, out);
        g_st_fail++;
        return 0;
    }
    const char *p = strchr(out + 3, ' ');
    return p ? strtoull(p + 1, NULL, 10) : 0;
}

/* Writes a scratch file path under TMPDIR (or /tmp) into buf. */
static void st_tmp_path(char *buf, size_t cap, const char *tag) {
    const char *tmpdir = getenv("TMPDIR");
    snprintf(buf, cap, "%s/rt_ffi_selftest_%s_%d_XXXXXX", (tmpdir && tmpdir[0] == '/') ? tmpdir : "/tmp", tag,
             (int)getpid());
}

_Static_assert(RT_MAX_KERNELS == 4096 && RT_PLAN_MAX_IO == 4096 && RT_PLAN_MAX_OPS == 16384,
               "large-plan runtime capacities");

/* ---------------------------------------------------------------------------
 * M3: SA_SIGINFO SIGBUS chaining, recovery after chaining, uninstall on destroy
 * --------------------------------------------------------------------------- */

static sigjmp_buf g_st_bus_jb;
static volatile sig_atomic_t g_st_bus_code = 0;
static void *volatile g_st_bus_addr = NULL;

/* The host's own SIGBUS handler: records the kernel's siginfo and jumps back to the probe. */
static void st_host_bus_handler(int sig, siginfo_t *si, void *uc) {
    (void)sig;
    (void)uc;
    g_st_bus_code = si ? si->si_code : -999;
    g_st_bus_addr = si ? si->si_addr : NULL;
    siglongjmp(g_st_bus_jb, 1);
}

/* Touches a page past the end of a truncated file mapping; true when the host handler saw that exact
 * fault (BUS_ADRERR at the touched address) rather than a re-raised copy. */
static bool st_host_fault(void) {
    char path[PATH_MAX];
    st_tmp_path(path, sizeof(path), "bus");
    int fd = mkstemp(path);
    if (fd < 0 || ftruncate(fd, 8192) != 0) return false;
    volatile unsigned char *p = (volatile unsigned char *)mmap(NULL, 8192, PROT_READ, MAP_SHARED, fd, 0);
    bool ok = false;
    if (p != MAP_FAILED && ftruncate(fd, 0) == 0) {
        g_st_bus_code = 0;
        g_st_bus_addr = NULL;
        volatile bool faulted = false;
        if (sigsetjmp(g_st_bus_jb, 1) == 0) {
            (void)p[4096];
        } else {
            faulted = true;
        }
        ok = faulted && g_st_bus_code == BUS_ADRERR && g_st_bus_addr == (void *)(p + 4096);
    }
    if (p != MAP_FAILED) munmap((void *)p, 8192);
    close(fd);
    unlink(path);
    return ok;
}

/* Opens a 64-float mapping, truncates its file, and checks that both the V1 DOWNLOAD_INLINE verb and the
 * typed C download report ERR_IO instead of dying on SIGBUS. */
static bool st_runtime_fault(RtFfiState *st) {
    char path[PATH_MAX];
    st_tmp_path(path, sizeof(path), "rtbus");
    int fd = mkstemp(path);
    if (fd < 0 || ftruncate(fd, 256) != 0) return false;
    char line[PATH_MAX + 64], out[512];
    uint64_t n = 0;
    snprintf(line, sizeof(line), "V1 1 TBE_MMAP_OPEN %s f32 64", path);
    uint64_t h = st_op(st, line);
    bool ok = h != 0 && ftruncate(fd, 0) == 0;
    close(fd);
    snprintf(line, sizeof(line), "V1 2 DOWNLOAD_INLINE %" PRIu64, h);
    ok = ok && st_rpc(st, line, out, sizeof(out), &n) == RT_FFI_OK && strstr(out, "ERR_IO") != NULL;
    float buf[64];
    uint64_t nb = 0;
    ok = ok && alien_ml_ffi_download(st, h, buf, sizeof(buf), &nb) == RT_FFI_E_RPC &&
         strncmp(alien_ml_ffi_last_error(), "ERR_IO ", 7) == 0;
    if (h != 0) alien_ml_ffi_free(st, h);
    unlink(path);
    return ok;
}

static volatile sig_atomic_t g_st_mask_hits = 0;
static volatile sig_atomic_t g_st_mask_usr1_blocked = 0;

/* Returning host SIGBUS handler that checks whether host sa_mask blocked SIGUSR1 on entry. */
static void st_host_bus_mask_handler(int sig, siginfo_t *si, void *uc) {
    (void)sig;
    (void)si;
    (void)uc;
    sigset_t m;
    sigemptyset(&m);
    if (sigprocmask(SIG_SETMASK, NULL, &m) == 0 && sigismember(&m, SIGUSR1) == 1)
        g_st_mask_usr1_blocked = 1;
    g_st_mask_hits++;
}

static volatile sig_atomic_t g_st_repl_bus_hits = 0;

static void st_replacement_host_bus(int sig, siginfo_t *si, void *uc) {
    (void)sig;
    (void)si;
    (void)uc;
    g_st_repl_bus_hits = g_st_repl_bus_hits + 1;
}

/* Verifies in-process FFI SAFETENSORS_OPEN/LOAD/CLOSE, per-owner RtState & PathGuard cleanup,
 * rt_st_guarded_copy[_rows] SIGBUS recovery, host sa_mask chaining, rt_lt_tune_scratch_cap(),
 * and fork() child drop of inherited safetensors FDs / side-table capacity (all 64 contexts). */
static void st_safetensors_sigbus(void) {
    struct sigaction host, saved, cur;
    memset(&host, 0, sizeof(host));
    host.sa_sigaction = st_host_bus_handler;
    host.sa_flags = SA_SIGINFO;
    sigemptyset(&host.sa_mask);
    sigaction(SIGBUS, &host, &saved);

    char path[PATH_MAX];
    st_tmp_path(path, sizeof(path), "stffi");
    int fd = mkstemp(path);
    st_check(fd >= 0, "ST-FFI create temp safetensors file");
    if (fd >= 0) {
        const char *hdr = "{\"w\":{\"dtype\":\"F32\",\"shape\":[2,3],\"data_offsets\":[0,24]}}";
        uint64_t hlen = (uint64_t)strlen(hdr);
        const float vals[6] = {1.25f, -2.5f, 3.75f, 4.0f, 5.5f, -6.25f};
        bool w_ok = write(fd, &hlen, 8) == 8 && write(fd, hdr, hlen) == (ssize_t)hlen &&
                    write(fd, vals, sizeof(vals)) == (ssize_t)sizeof(vals);
        close(fd);
        st_check(w_ok, "ST-FFI write minimal safetensors");

        RtFfiState *s1 = alien_ml_ffi_gpu_create("cpu", 0, 2);
        RtFfiState *s2 = alien_ml_ffi_gpu_create("cpu", 0, 2);
        st_check(s1 != NULL && s2 != NULL, "ST-FFI create two contexts");
        if (s1 && s2) {
            char line[PATH_MAX + 64], out[512];
            uint64_t n = 0;
            snprintf(line, sizeof(line), "V1 2 SAFETENSORS_OPEN %s", path);
            uint64_t fid1 = st_op(s1, line);
            uint64_t fid2 = st_op(s2, line);
            st_check(fid1 != 0 && fid2 != 0, "ST-FFI open in two contexts");
            snprintf(line, sizeof(line), "V1 3 SAFETENSORS_LOAD %" PRIu64 " w f32", fid1);
            uint64_t h1 = st_op(s1, line);
            st_check(h1 != 0, "ST-FFI load in s1");
            sigaction(SIGBUS, NULL, &cur);
            st_check((cur.sa_flags & SA_SIGINFO) && cur.sa_sigaction == rt_sigbus_handler,
                     "ST-FFI SAFETENSORS_LOAD uses chaining rt_sigbus_handler");
            st_check(st_host_fault(), "ST-FFI unarmed host SIGBUS chains after SAFETENSORS_LOAD");

            /* Direct SIGBUS fault probe on rt_st_guarded_copy & rt_st_guarded_copy_rows (fail-closed). */
            char bpath[PATH_MAX];
            st_tmp_path(bpath, sizeof(bpath), "stbus");
            int bfd = mkstemp(bpath);
            st_check(bfd >= 0, "ST-FFI create temp SIGBUS fault file");
            bool bok = bfd >= 0 && ftruncate(bfd, 8192) == 0;
            uint8_t *mp = bok ? (uint8_t *)mmap(NULL, 8192, PROT_READ, MAP_SHARED, bfd, 0) : MAP_FAILED;
            st_check(mp != MAP_FAILED, "ST-FFI mmap temp SIGBUS fault file");
            if (mp != MAP_FAILED) {
                bok = ftruncate(bfd, 0) == 0;
                uint8_t tmp[64];
                st_check(bok && !rt_st_guarded_copy(tmp, mp + 4096, sizeof(tmp)),
                         "ST-FFI rt_st_guarded_copy catches SIGBUS cleanly");
                st_check(bok && !rt_st_guarded_copy_rows(tmp, 16, mp + 4096, 16, 16, 4),
                         "ST-FFI rt_st_guarded_copy_rows catches SIGBUS cleanly");
                munmap(mp, 8192);
            }
            if (bfd >= 0) {
                close(bfd);
                unlink(bpath);
            }
            st_check(st_host_fault(), "ST-FFI host SIGBUS still chains after guarded_copy faults");

            /* Per-owner PathGuard session-file isolation (same relative leaf across two owners: 2 -> 1 -> 0). */
            char d1[PATH_MAX], d2[PATH_MAX], f1[PATH_MAX + 32], f2[PATH_MAX + 32];
            st_tmp_path(d1, sizeof(d1), "pgd1");
            st_tmp_path(d2, sizeof(d2), "pgd2");
            bool dok = mkdtemp(d1) != NULL && mkdtemp(d2) != NULL;
            st_check(dok, "ST-FFI create two temp session dirs for PathGuard isolation");
            if (dok) {
                int dfd1 = open(d1, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
                int dfd2 = open(d2, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
                st_check(dfd1 >= 0 && dfd2 >= 0, "ST-FFI open session dir fds");
                if (dfd1 >= 0 && dfd2 >= 0) {
                    ffi_lock();
                    FfiCtxSlot *sl1 = ffi_find_slot(s1);
                    FfiCtxSlot *sl2 = ffi_find_slot(s2);
                    if (sl1 && sl2) {
                        if (sl1->st->dir_fd >= 0) close(sl1->st->dir_fd);
                        if (sl1->st->session_dir[0] != '\0') (void)rmdir(sl1->st->session_dir);
                        sl1->st->dir_fd = dfd1;
                        snprintf(sl1->st->session_dir, sizeof(sl1->st->session_dir), "%s", d1);
                        if (sl2->st->dir_fd >= 0) close(sl2->st->dir_fd);
                        if (sl2->st->session_dir[0] != '\0') (void)rmdir(sl2->st->session_dir);
                        sl2->st->dir_fd = dfd2;
                        snprintf(sl2->st->session_dir, sizeof(sl2->st->session_dir), "%s", d2);
                    }
                    ffi_unlock();
                    uint64_t ha1 = 0, ha2 = 0;
                    st_check(alien_ml_ffi_upload(s1, 0, vals, 6, &ha1) == RT_FFI_OK &&
                             alien_ml_ffi_upload(s2, 0, vals, 6, &ha2) == RT_FFI_OK,
                             "ST-FFI upload save tensors");
                    uint64_t w1 = st_op(s1, "V1 10 SAFETENSORS_SAVE_BEGIN same.safetensors");
                    uint64_t w2 = st_op(s2, "V1 10 SAFETENSORS_SAVE_BEGIN same.safetensors");
                    st_check(w1 != 0 && w2 != 0, "ST-FFI SAVE_BEGIN same relative leaf in both owners");
                    snprintf(line, sizeof(line), "V1 11 SAFETENSORS_SAVE_ADD %" PRIu64 " w:2x3 %" PRIu64, w1, ha1);
                    st_check(st_rpc(s1, line, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK ", 3) == 0,
                             "ST-FFI SAVE_ADD s1");
                    snprintf(line, sizeof(line), "V1 11 SAFETENSORS_SAVE_ADD %" PRIu64 " w:2x3 %" PRIu64, w2, ha2);
                    st_check(st_rpc(s2, line, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK ", 3) == 0,
                             "ST-FFI SAVE_ADD s2");
                    snprintf(line, sizeof(line), "V1 12 SAFETENSORS_SAVE_COMMIT %" PRIu64, w1);
                    st_check(st_rpc(s1, line, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK ", 3) == 0,
                             "ST-FFI SAVE_COMMIT s1");
                    snprintf(line, sizeof(line), "V1 12 SAFETENSORS_SAVE_COMMIT %" PRIu64, w2);
                    st_check(st_rpc(s2, line, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK ", 3) == 0,
                             "ST-FFI SAVE_COMMIT s2");
                    snprintf(f1, sizeof(f1), "%s/same.safetensors", d1);
                    snprintf(f2, sizeof(f2), "%s/same.safetensors", d2);
                    struct stat sb;
                    st_check(g_rt_pg_nsess == 2 && stat(f1, &sb) == 0 && stat(f2, &sb) == 0,
                             "ST-FFI PathGuard tracks 2 owners for same relative leaf");

                    /* Destroy s1: 2 -> 1, d1/same.safetensors unlinked, d2/same.safetensors intact. */
                    st_check(alien_ml_ffi_destroy(s1) == RT_FFI_OK, "ST-FFI destroy s1");
                    s1 = NULL;
                    st_check(g_rt_pg_nsess == 1 && stat(f1, &sb) != 0 && stat(f2, &sb) == 0,
                             "ST-FFI s1 destroy sweeps only s1 leaf (2 -> 1)");
                    uint64_t r2 = st_op(s2, "V1 13 SAFETENSORS_OPEN same.safetensors");
                    st_check(r2 != 0, "ST-FFI s2 still opens its own relative same.safetensors");
                    snprintf(line, sizeof(line), "V1 14 SAFETENSORS_LOAD %" PRIu64 " w f32", r2);
                    uint64_t rh2 = st_op(s2, line);
                    float rgot[6] = {0};
                    uint64_t rnb = 0;
                    st_check(rh2 != 0 && alien_ml_ffi_download(s2, rh2, rgot, sizeof(rgot), &rnb) == RT_FFI_OK &&
                             rnb == sizeof(rgot) && memcmp(rgot, vals, sizeof(vals)) == 0,
                             "ST-FFI s2 loads exact values from its relative same.safetensors");
                    snprintf(line, sizeof(line), "V1 15 SAFETENSORS_CLOSE %" PRIu64, r2);
                    (void)st_rpc(s2, line, out, sizeof(out), &n);

                    /* Check s2's original fid2 still works after s1 destroy too. */
                    snprintf(line, sizeof(line), "V1 16 SAFETENSORS_LOAD %" PRIu64 " w f32", fid2);
                    uint64_t h2 = st_op(s2, line);
                    float got[6] = {0};
                    uint64_t nb = 0;
                    st_check(h2 != 0 && alien_ml_ffi_download(s2, h2, got, sizeof(got), &nb) == RT_FFI_OK &&
                             nb == sizeof(got) && memcmp(got, vals, sizeof(vals)) == 0,
                             "ST-FFI s2 keeps loading exact values after s1 destroy");
                    snprintf(line, sizeof(line), "V1 17 SAFETENSORS_CLOSE %" PRIu64, fid2);
                    st_check(st_rpc(s2, line, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK ", 3) == 0,
                             "ST-FFI close fid2");

                    /* Destroy s2: 1 -> 0, d2/same.safetensors unlinked. */
                    st_check(alien_ml_ffi_destroy(s2) == RT_FFI_OK, "ST-FFI destroy s2");
                    s2 = NULL;
                    st_check(g_rt_pg_nsess == 0 && stat(f2, &sb) != 0,
                             "ST-FFI s2 destroy sweeps s2 leaf (1 -> 0)");
                } else {
                    if (dfd1 >= 0) close(dfd1);
                    if (dfd2 >= 0) close(dfd2);
                }
                rmdir(d1);
                rmdir(d2);
            }
        }
        if (s1) alien_ml_ffi_destroy(s1);
        if (s2) alien_ml_ffi_destroy(s2);
        sigaction(SIGBUS, NULL, &cur);
        st_check((cur.sa_flags & SA_SIGINFO) && cur.sa_sigaction == st_host_bus_handler,
                 "ST-FFI destroy last context restores host SIGBUS handler");

        /* Host sa_mask preservation probe: host handler specifies SIGUSR1 in sa_mask. */
        {
            sigset_t orig_mask, after_mask, unblk;
            sigemptyset(&unblk);
            sigaddset(&unblk, SIGUSR1);
            sigprocmask(SIG_UNBLOCK, &unblk, &orig_mask);
            struct sigaction mhost, msaved;
            memset(&mhost, 0, sizeof(mhost));
            mhost.sa_sigaction = st_host_bus_mask_handler;
            mhost.sa_flags = SA_SIGINFO;
            sigemptyset(&mhost.sa_mask);
            sigaddset(&mhost.sa_mask, SIGUSR1);
            sigaction(SIGBUS, &mhost, &msaved);

            RtFfiState *sm = alien_ml_ffi_gpu_create("cpu", 0, 2);
            st_check(sm != NULL, "ST-FFI sa_mask create context");
            if (sm) {
                char line[PATH_MAX + 64];
                snprintf(line, sizeof(line), "V1 1 SAFETENSORS_OPEN %s", path);
                uint64_t fm = st_op(sm, line);
                snprintf(line, sizeof(line), "V1 2 SAFETENSORS_LOAD %" PRIu64 " w f32", fm);
                uint64_t hm = st_op(sm, line);
                st_check(fm != 0 && hm != 0, "ST-FFI sa_mask load installs rt_sigbus_handler");
                g_st_mask_hits = 0;
                g_st_mask_usr1_blocked = 0;
                raise(SIGBUS);
                sigemptyset(&after_mask);
                sigprocmask(SIG_SETMASK, NULL, &after_mask);
                st_check(g_st_mask_hits == 1 && g_st_mask_usr1_blocked == 1,
                         "ST-FFI chained host handler sees SIGUSR1 blocked per host sa_mask");
                st_check(sigismember(&after_mask, SIGUSR1) == 0,
                         "ST-FFI thread signal mask restored after chained host handler returns");
                st_check(alien_ml_ffi_destroy(sm) == RT_FFI_OK, "ST-FFI sa_mask destroy context");
            }
            sigaction(SIGBUS, &msaved, NULL);
            sigprocmask(SIG_SETMASK, &orig_mask, NULL);
        }

        /* Fork child drops inherited safetensors FDs & side-table slots (opens all 64 contexts cleanly). */
        {
            RtFfiState *p1 = alien_ml_ffi_gpu_create("cpu", 0, 2);
            RtFfiState *p2 = alien_ml_ffi_gpu_create("cpu", 0, 2);
            st_check(p1 != NULL && p2 != NULL, "ST-FFI fork parent create two contexts");
            char line[PATH_MAX + 64];
            snprintf(line, sizeof(line), "V1 1 SAFETENSORS_OPEN %s", path);
            uint64_t pf1 = p1 ? st_op(p1, line) : 0;
            uint64_t pf2 = p2 ? st_op(p2, line) : 0;
            st_check(pf1 != 0 && pf2 != 0, "ST-FFI fork parent open safetensors in both contexts");
            pid_t pid = fork();
            st_check(pid >= 0, "ST-FFI fork() succeeds");
            if (pid == 0) {
                RtFfiState *cs[RT_FFI_MAX_CONTEXTS];
                memset(cs, 0, sizeof(cs));
                bool ok = true;
                for (int i = 0; i < RT_FFI_MAX_CONTEXTS; ++i) {
                    cs[i] = alien_ml_ffi_gpu_create("cpu", 0, 2);
                    if (!cs[i]) { ok = false; break; }
                    uint64_t cf = st_op(cs[i], line);
                    if (cf == 0) { ok = false; break; }
                }
                for (int i = 0; i < RT_FFI_MAX_CONTEXTS; ++i) {
                    if (cs[i] && alien_ml_ffi_destroy(cs[i]) != RT_FFI_OK) ok = false;
                }
                _exit(ok ? 0 : 1);
            } else if (pid > 0) {
                int wstatus = 0;
                st_check(waitpid(pid, &wstatus, 0) == pid && WIFEXITED(wstatus) && WEXITSTATUS(wstatus) == 0,
                         "ST-FFI fork child drops inherited safetensors & opens all 64 contexts");
            }
            /* Parent's inherited handles must remain completely untouched and readable. */
            if (p1 && pf1) {
                snprintf(line, sizeof(line), "V1 2 SAFETENSORS_LOAD %" PRIu64 " w f32", pf1);
                uint64_t ph = st_op(p1, line);
                float pgot[6] = {0};
                uint64_t pnb = 0;
                st_check(ph != 0 && alien_ml_ffi_download(p1, ph, pgot, sizeof(pgot), &pnb) == RT_FFI_OK &&
                         pnb == sizeof(pgot) && memcmp(pgot, vals, sizeof(vals)) == 0,
                         "ST-FFI fork parent handle still loads exact values");
            }
            if (p1) alien_ml_ffi_destroy(p1);
            if (p2) alien_ml_ffi_destroy(p2);
        }

        /* Unit check for rt_lt_tune_scratch_cap() strict ASCII digit parsing & saturation clamp. */
        {
            const char *prev_env = getenv("ALIEN_ML_LT_TUNE_SCRATCH_MB");
            char saved_env[64] = {0};
            bool had_env = prev_env != NULL;
            if (had_env) snprintf(saved_env, sizeof(saved_env), "%s", prev_env);
            unsetenv("ALIEN_ML_LT_TUNE_SCRATCH_MB");
            st_check(rt_lt_tune_scratch_cap() == (size_t)128u * 1048576u, "LT-CAP unset -> 128 MiB");
            setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", "0", 1);
            st_check(rt_lt_tune_scratch_cap() == 0u, "LT-CAP 0 -> 0");
            setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", "256", 1);
            st_check(rt_lt_tune_scratch_cap() == (size_t)256u * 1048576u, "LT-CAP 256 -> 256 MiB");
            setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", "2048", 1);
            st_check(rt_lt_tune_scratch_cap() == (size_t)2048u * 1048576u, "LT-CAP 2048 -> 2048 MiB");
            setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", "4096", 1);
            st_check(rt_lt_tune_scratch_cap() == (size_t)2048u * 1048576u, "LT-CAP 4096 saturates to 2048 MiB");
            setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", "999999999999999999999999", 1);
            st_check(rt_lt_tune_scratch_cap() == (size_t)2048u * 1048576u, "LT-CAP huge saturates to 2048 MiB");
            setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", " 256", 1);
            st_check(rt_lt_tune_scratch_cap() == (size_t)128u * 1048576u, "LT-CAP leading space rejected -> 128 MiB");
            setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", "+256", 1);
            st_check(rt_lt_tune_scratch_cap() == (size_t)128u * 1048576u, "LT-CAP leading plus rejected -> 128 MiB");
            setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", "-1", 1);
            st_check(rt_lt_tune_scratch_cap() == (size_t)128u * 1048576u, "LT-CAP negative rejected -> 128 MiB");
            if (had_env) setenv("ALIEN_ML_LT_TUNE_SCRATCH_MB", saved_env, 1);
            else unsetenv("ALIEN_ML_LT_TUNE_SCRATCH_MB");
        }

        /* Fail-closed guard install check: if rt_sigbus_init() fails, guarded copies fail without touching src. */
        {
            uint8_t tmp[64] = {0};
            atomic_store_explicit(&g_rt_sigbus_fail_init, true, memory_order_release);
            st_check(!rt_sigbus_init(), "ST-FFI rt_sigbus_init returns false on install failure");
            st_check(!rt_st_guarded_copy(tmp, NULL, 16),
                     "ST-FFI rt_st_guarded_copy fails closed without dereferencing src when guard install fails");
            st_check(!rt_st_guarded_copy_rows(tmp, 16, NULL, 16, 16, 2),
                     "ST-FFI rt_st_guarded_copy_rows fails closed without dereferencing src when guard install fails");
            st_check(!ffi_host_copy_guarded(FFI_COPY_BYTES, tmp, NULL, 16),
                     "ST-FFI ffi_host_copy_guarded fails closed without dereferencing src when guard install fails");
            atomic_store_explicit(&g_rt_sigbus_fail_init, false, memory_order_release);
        }

        /* Chain deduplication across 50 install/uninstall cycles with stirred stack bytes. */
        {
            struct sigaction dhost, dsaved;
            memset(&dhost, 0, sizeof(dhost));
            dhost.sa_sigaction = st_host_bus_mask_handler;
            dhost.sa_flags = SA_SIGINFO | SA_NODEFER;
            sigemptyset(&dhost.sa_mask);
            sigaddset(&dhost.sa_mask, SIGUSR1);
            sigaction(SIGBUS, &dhost, &dsaved);

            size_t before = 0, after = 0;
            pthread_mutex_lock(&g_rt_sigbus_mu);
            for (RtSigbusChain *c = g_rt_sigbus_chains; c != NULL; c = c->next) before++;
            pthread_mutex_unlock(&g_rt_sigbus_mu);

            bool all_ok = true;
            for (int iter = 0; iter < 50; ++iter) {
                volatile uint8_t stir[512];
                for (size_t k = 0; k < sizeof(stir); ++k) stir[k] = (uint8_t)((iter * 37 + (int)k) & 0xff);
                (void)stir[0];
                if (!rt_sigbus_init()) all_ok = false;
                if (!rt_sigbus_uninstall()) all_ok = false;
            }

            pthread_mutex_lock(&g_rt_sigbus_mu);
            for (RtSigbusChain *c = g_rt_sigbus_chains; c != NULL; c = c->next) after++;
            pthread_mutex_unlock(&g_rt_sigbus_mu);

            sigaction(SIGBUS, &dsaved, NULL);
            st_check(all_ok && (after == before + 1),
                     "ST-FFI 50 rt_sigbus_init/uninstall cycles deduplicate normalized sa_mask into 1 chain node");
        }

        /* Displaced SIGBUS handler detection: host replaces SIGBUS without chaining -> fail closed,
         * never clobber host handler, resume cleanly once our guard is restored. */
        {
            st_check(rt_sigbus_init(), "ST-FFI displaced probe: initial rt_sigbus_init succeeds");
            struct sigaction repl, prev_guard, live;
            memset(&repl, 0, sizeof(repl));
            repl.sa_sigaction = st_replacement_host_bus;
            repl.sa_flags = SA_SIGINFO;
            sigemptyset(&repl.sa_mask);
            g_st_repl_bus_hits = 0;
            st_check(sigaction(SIGBUS, &repl, &prev_guard) == 0,
                     "ST-FFI displaced probe: host replaces SIGBUS without chaining");
            st_check(!rt_sigbus_init(),
                     "ST-FFI displaced probe: rt_sigbus_init returns false when displaced");
            memset(&live, 0, sizeof(live));
            sigaction(SIGBUS, NULL, &live);
            st_check((live.sa_flags & SA_SIGINFO) && live.sa_sigaction == st_replacement_host_bus,
                     "ST-FFI displaced probe: rt_sigbus_init does not clobber replacement host handler");
            uint8_t tmp[64] = {0};
            st_check(!rt_st_guarded_copy(tmp, NULL, 16),
                     "ST-FFI displaced probe: rt_st_guarded_copy fails closed without touching src");
            st_check(!rt_st_guarded_copy_rows(tmp, 16, NULL, 16, 16, 2),
                     "ST-FFI displaced probe: rt_st_guarded_copy_rows fails closed without touching src");
            st_check(!ffi_host_copy_guarded(FFI_COPY_BYTES, tmp, NULL, 16),
                     "ST-FFI displaced probe: ffi_host_copy_guarded fails closed without touching src");
            st_check(g_st_repl_bus_hits == 0,
                     "ST-FFI displaced probe: replacement host handler was never invoked");
            st_check(!rt_sigbus_uninstall(),
                     "ST-FFI displaced probe: rt_sigbus_uninstall refuses to clobber replacement handler");
            memset(&live, 0, sizeof(live));
            sigaction(SIGBUS, NULL, &live);
            st_check((live.sa_flags & SA_SIGINFO) && live.sa_sigaction == st_replacement_host_bus,
                     "ST-FFI displaced probe: replacement host handler still intact after uninstall");
            st_check(sigaction(SIGBUS, &prev_guard, NULL) == 0,
                     "ST-FFI displaced probe: restore guard handler");
            st_check(rt_sigbus_init(),
                     "ST-FFI displaced probe: rt_sigbus_init resumes returning true after restore");
            st_check(rt_sigbus_uninstall(),
                     "ST-FFI displaced probe: clean uninstall succeeds after restore");
        }

        /* Multi-owner PathGuard session-file quota isolation: context A hitting 64 files must not starve context B. */
        {
            char qa_dir[PATH_MAX], qb_dir[PATH_MAX];
            st_tmp_path(qa_dir, sizeof(qa_dir), "pgqa");
            st_tmp_path(qb_dir, sizeof(qb_dir), "pgqb");
            bool qok = mkdtemp(qa_dir) != NULL && mkdtemp(qb_dir) != NULL;
            st_check(qok, "ST-FFI quota probe: create two temp session dirs");
            if (qok) {
                int da = open(qa_dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
                int db = open(qb_dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
                st_check(da >= 0 && db >= 0, "ST-FFI quota probe: open two session dir fds");
                if (da >= 0 && db >= 0) {
                    RtState *oa = (RtState *)calloc(1, sizeof(RtState));
                    RtState *ob = (RtState *)calloc(1, sizeof(RtState));
                    st_check(oa != NULL && ob != NULL, "ST-FFI quota probe: alloc owner states");
                    if (oa && ob) {
                        oa->dir_fd = da;
                        ob->dir_fd = db;
                        snprintf(oa->session_dir, sizeof(oa->session_dir), "%s", qa_dir);
                        snprintf(ob->session_dir, sizeof(ob->session_dir), "%s", qb_dir);
                        bool a64_ok = true;
                        for (int i = 0; i < RT_PG_MAX_SESSION_FILES; ++i) {
                            char leaf[32], tmpn[NAME_MAX + 1];
                            snprintf(leaf, sizeof(leaf), "f%d.safetensors", i);
                            RtPathRef ref;
                            const char *code = NULL, *msg = NULL;
                            if (!rt_pg_resolve(oa, leaf, true, &ref, &code, &msg)) { a64_ok = false; break; }
                            int tfd = rt_pg_create_tmp(&ref, (unsigned long long)(i + 1), tmpn, sizeof(tmpn));
                            if (tfd < 0) { rt_pg_release(&ref); a64_ok = false; break; }
                            close(tfd);
                            if (!rt_pg_commit_tmp(&ref, tmpn, &msg)) { rt_pg_release(&ref); a64_ok = false; break; }
                            rt_pg_release(&ref);
                        }
                        st_check(a64_ok, "ST-FFI quota probe: owner A commits 64 session files");
                        /* 65th file on owner A must fail with quota error. */
                        RtPathRef ref65;
                        const char *c65 = NULL, *m65 = NULL;
                        char tmp65[NAME_MAX + 1];
                        bool a65_rejected = false;
                        if (rt_pg_resolve(oa, "f64.safetensors", true, &ref65, &c65, &m65)) {
                            int tfd = rt_pg_create_tmp(&ref65, 65ull, tmp65, sizeof(tmp65));
                            if (tfd >= 0) {
                                close(tfd);
                                a65_rejected = !rt_pg_commit_tmp(&ref65, tmp65, &m65) &&
                                               m65 != NULL && strstr(m65, "too many files") != NULL;
                            }
                            rt_pg_release(&ref65);
                        }
                        st_check(a65_rejected, "ST-FFI quota probe: owner A 65th session file rejected by quota");
                        /* Owner B must still be able to commit its own session files cleanly. */
                        RtPathRef refb;
                        const char *cb = NULL, *mb = NULL;
                        char tmpb[NAME_MAX + 1];
                        bool b_ok = false;
                        if (rt_pg_resolve(ob, "b0.safetensors", true, &refb, &cb, &mb)) {
                            int tfd = rt_pg_create_tmp(&refb, 100ull, tmpb, sizeof(tmpb));
                            if (tfd >= 0) {
                                close(tfd);
                                b_ok = rt_pg_commit_tmp(&refb, tmpb, &mb);
                            }
                            rt_pg_release(&refb);
                        }
                        st_check(b_ok && g_rt_pg_nsess == (size_t)(RT_PG_MAX_SESSION_FILES + 1),
                                 "ST-FFI quota probe: owner B not starved when owner A is at 64");
                        rt_pg_cleanup_session(oa);
                        st_check(g_rt_pg_nsess == 1,
                                 "ST-FFI quota probe: cleanup A removes A's 64 entries and keeps B's 1");
                        rt_pg_cleanup_session(ob);
                        st_check(g_rt_pg_nsess == 0 && rt_pg_buckets_empty_locked(),
                                 "ST-FFI quota probe: cleanup B frees backing array with 0 leaks");

                        /* Fresh-context CKPT_ASYNC_* into session dir when g_rt_pg_sess_files == NULL
                         * (both sync_mode=1 and sync_mode=0) + multi-owner isolation with owner A at 64 files. */
                        uint64_t hb = 0;
                        int slot_b = rt_alloc_slot_ex(ob, DT_F32, 4, true, &hb, NULL, 0);
                        st_check(slot_b >= 0 && hb != 0, "ST-FFI CKPT_ASYNC probe: alloc tensor slot on owner B");
                        if (slot_b >= 0 && hb != 0) {
                            char payload[512], ecode[64], ebuf[256], hstr[32], fchk[PATH_MAX + 64];
                            snprintf(hstr, sizeof(hstr), "%" PRIu64, hb);
                            for (int sm = 1; sm >= 0; --sm) {
                                st_check(rt_pg_buckets_empty_locked() && g_rt_pg_nsess == 0,
                                         "ST-FFI CKPT_ASYNC fresh probe starts with g_rt_pg_sess_files == NULL");
                                char leaf[32], sflag[4], v1[4] = "V1", r1s[4] = "1", r2s[4] = "2", r3s[4] = "3", r4s[4] = "4";
                                char vb[24] = "CKPT_ASYNC_BEGIN", va[24] = "CKPT_ASYNC_ADD", vc[24] = "CKPT_ASYNC_COMMIT", vw[24] = "CKPT_ASYNC_WAIT";
                                char one[4] = "1", zero[4] = "0", wname[4] = "w";
                                snprintf(leaf, sizeof(leaf), "%s", sm ? "ckpt_sync.bin" : "ckpt_async.bin");
                                snprintf(sflag, sizeof(sflag), "%d", sm);
                                char *tb[9] = {v1, r1s, vb, leaf, one, zero, one, sflag, zero};
                                int r1 = rt_cuda_async_ckpt_try_dispatch(ob, vb, tb, 9, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf));
                                uint64_t jid = (r1 == 1) ? strtoull(payload, NULL, 10) : 0;
                                char jstr[32] = {0};
                                snprintf(jstr, sizeof(jstr), "%" PRIu64, jid);
                                char *ta[6] = {v1, r2s, va, jstr, wname, hstr};
                                char *tc[4] = {v1, r3s, vc, jstr};
                                int r2 = (r1 == 1 && jid > 0) ? rt_cuda_async_ckpt_try_dispatch(ob, va, ta, 6, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                                int r3 = (r2 == 1) ? rt_cuda_async_ckpt_try_dispatch(ob, vc, tc, 4, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                                if (r3 == 1 && sm == 0 && jid > 0) {
                                    char *tw[4] = {v1, r4s, vw, jstr};
                                    r3 = rt_cuda_async_ckpt_try_dispatch(ob, vw, tw, 4, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf));
                                }
                                snprintf(fchk, sizeof(fchk), "%s/%s", qb_dir, leaf);
                                struct stat csb;
                                st_check(r1 == 1 && r2 == 1 && r3 == 1 && g_rt_pg_nsess == 1 && stat(fchk, &csb) == 0,
                                         sm ? "ST-FFI CKPT_ASYNC sync_mode=1 on NULL backing array commits & registers"
                                            : "ST-FFI CKPT_ASYNC sync_mode=0 on NULL backing array commits & registers");
                                rt_pg_cleanup_session(ob);
                                st_check(g_rt_pg_nsess == 0 && rt_pg_buckets_empty_locked() && stat(fchk, &csb) != 0,
                                         "ST-FFI CKPT_ASYNC teardown removes session file & frees backing array");
                            }
                            /* Multi-owner CKPT_ASYNC: Owner A fills 64 files -> Owner B CKPT_ASYNC succeeds & cleans up. */
                            bool a_refill = true;
                            for (int i = 0; i < RT_PG_MAX_SESSION_FILES; ++i) {
                                char leaf[32], tmpn[NAME_MAX + 1];
                                snprintf(leaf, sizeof(leaf), "a%d.st", i);
                                RtPathRef ref;
                                const char *code = NULL, *msg = NULL;
                                if (!rt_pg_resolve(oa, leaf, true, &ref, &code, &msg)) { a_refill = false; break; }
                                int tfd = rt_pg_create_tmp(&ref, (unsigned long long)(i + 200), tmpn, sizeof(tmpn));
                                if (tfd < 0) { rt_pg_release(&ref); a_refill = false; break; }
                                close(tfd);
                                if (!rt_pg_commit_tmp(&ref, tmpn, &msg)) { rt_pg_release(&ref); a_refill = false; break; }
                                rt_pg_release(&ref);
                            }
                            char v1b[4] = "V1", r10[4] = "10", r11[4] = "11", r12[4] = "12", b_leaf[24] = "ckpt_owner_b.bin";
                            char vb2[24] = "CKPT_ASYNC_BEGIN", va2[24] = "CKPT_ASYNC_ADD", vc2[24] = "CKPT_ASYNC_COMMIT";
                            char two[4] = "2", one2[4] = "1", zero2[4] = "0", wname2[4] = "w";
                            char *tb2[9] = {v1b, r10, vb2, b_leaf, two, zero2, one2, one2, zero2};
                            int rb1 = rt_cuda_async_ckpt_try_dispatch(ob, vb2, tb2, 9, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf));
                            uint64_t jid2 = (rb1 == 1) ? strtoull(payload, NULL, 10) : 0;
                            char jstr2[32] = {0};
                            snprintf(jstr2, sizeof(jstr2), "%" PRIu64, jid2);
                            char *ta2[6] = {v1b, r11, va2, jstr2, wname2, hstr};
                            char *tc2[4] = {v1b, r12, vc2, jstr2};
                            int rb2 = (rb1 == 1 && jid2 > 0) ? rt_cuda_async_ckpt_try_dispatch(ob, va2, ta2, 6, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                            int rb3 = (rb2 == 1) ? rt_cuda_async_ckpt_try_dispatch(ob, vc2, tc2, 4, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                            snprintf(fchk, sizeof(fchk), "%s/ckpt_owner_b.bin", qb_dir);
                            struct stat csb;
                            st_check(a_refill && rb1 == 1 && rb2 == 1 && rb3 == 1 &&
                                     g_rt_pg_nsess == (size_t)(RT_PG_MAX_SESSION_FILES + 1) && stat(fchk, &csb) == 0,
                                     "ST-FFI CKPT_ASYNC owner B succeeds & tracks while owner A holds 64 files");
                            rt_pg_cleanup_session(ob);
                            st_check(g_rt_pg_nsess == (size_t)RT_PG_MAX_SESSION_FILES && stat(fchk, &csb) != 0,
                                     "ST-FFI CKPT_ASYNC cleanup owner B removes B's checkpoint without touching A's 64");
                            rt_pg_cleanup_session(oa);
                            st_check(rt_pg_session_count() == 0 && rt_pg_buckets_empty_locked(),
                                     "ST-FFI CKPT_ASYNC cleanup owner A leaves 0 entries & NULL backing array");

                            /* Atomic quota reservation tests:
                             * Case 1: pending CKPT_ASYNC reserves slot #1 -> 63 safetensors commit, 64th fails,
                             *         then pending CKPT_ASYNC commits into its reserved slot (total 64, 0 leaked). */
                            char p_leaf[24] = "pending.ackpt", vab[24] = "CKPT_ASYNC_ABORT";
                            char *tbp[9] = {v1b, r10, vb2, p_leaf, two, zero2, one2, one2, zero2};
                            int rp1 = rt_cuda_async_ckpt_try_dispatch(ob, vb2, tbp, 9, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf));
                            uint64_t jidp = (rp1 == 1) ? strtoull(payload, NULL, 10) : 0;
                            bool b63_ok = true;
                            for (int i = 0; i < RT_PG_MAX_SESSION_FILES - 1; ++i) {
                                char leaf[32], tmpn[NAME_MAX + 1];
                                snprintf(leaf, sizeof(leaf), "p%d.st", i);
                                RtPathRef ref;
                                const char *code = NULL, *msg = NULL;
                                if (!rt_pg_resolve(ob, leaf, true, &ref, &code, &msg)) { b63_ok = false; break; }
                                int tfd = rt_pg_create_tmp(&ref, (unsigned long long)(i + 400), tmpn, sizeof(tmpn));
                                if (tfd < 0) { rt_pg_release(&ref); b63_ok = false; break; }
                                close(tfd);
                                if (!rt_pg_commit_tmp(&ref, tmpn, &msg)) { rt_pg_release(&ref); b63_ok = false; break; }
                                rt_pg_release(&ref);
                            }
                            bool b64_rejected = false;
                            {
                                RtPathRef ref;
                                const char *code = NULL, *msg = NULL;
                                char tmpn[NAME_MAX + 1];
                                if (rt_pg_resolve(ob, "p63.st", true, &ref, &code, &msg)) {
                                    int tfd = rt_pg_create_tmp(&ref, 499ull, tmpn, sizeof(tmpn));
                                    if (tfd >= 0) {
                                        close(tfd);
                                        b64_rejected = !rt_pg_commit_tmp(&ref, tmpn, &msg) &&
                                                       msg != NULL && strstr(msg, "too many files") != NULL;
                                    }
                                    rt_pg_release(&ref);
                                }
                            }
                            char jstrp[32] = {0};
                            snprintf(jstrp, sizeof(jstrp), "%" PRIu64, jidp);
                            char *tap[6] = {v1b, r11, va2, jstrp, wname2, hstr};
                            char *tcp[4] = {v1b, r12, vc2, jstrp};
                            int rp2 = (rp1 == 1 && jidp > 0) ? rt_cuda_async_ckpt_try_dispatch(ob, va2, tap, 6, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                            int rp3 = (rp2 == 1) ? rt_cuda_async_ckpt_try_dispatch(ob, vc2, tcp, 4, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                            snprintf(fchk, sizeof(fchk), "%s/pending.ackpt", qb_dir);
                            st_check(rp1 == 1 && b63_ok && b64_rejected && rp2 == 1 && rp3 == 1 &&
                                     rt_pg_session_count() == (size_t)RT_PG_MAX_SESSION_FILES && stat(fchk, &csb) == 0,
                                     "ST-FFI quota reservation: pending CKPT_ASYNC reserves slot against 64th safetensors & commits cleanly");
                            rt_pg_cleanup_session(ob);
                            st_check(rt_pg_session_count() == 0 && stat(fchk, &csb) != 0,
                                     "ST-FFI quota reservation: cleanup removes all 64 files including pending.ackpt");

                            /* Case 2: 63 committed -> async X (sync_mode=0) begins & commits -> sync Y rejected ->
                             *         0 untracked files survive cleanup; plus ABORT releases reservation slot. */
                            bool c63_ok = true;
                            for (int i = 0; i < RT_PG_MAX_SESSION_FILES - 1; ++i) {
                                char leaf[32], tmpn[NAME_MAX + 1];
                                snprintf(leaf, sizeof(leaf), "c%d.st", i);
                                RtPathRef ref;
                                const char *code = NULL, *msg = NULL;
                                if (!rt_pg_resolve(ob, leaf, true, &ref, &code, &msg)) { c63_ok = false; break; }
                                int tfd = rt_pg_create_tmp(&ref, (unsigned long long)(i + 600), tmpn, sizeof(tmpn));
                                if (tfd < 0) { rt_pg_release(&ref); c63_ok = false; break; }
                                close(tfd);
                                if (!rt_pg_commit_tmp(&ref, tmpn, &msg)) { rt_pg_release(&ref); c63_ok = false; break; }
                                rt_pg_release(&ref);
                            }
                            /* Abort test: reserve slot #64 then ABORT -> slot #64 freed for async X. */
                            char ab_leaf[24] = "aborted.ackpt";
                            char *tba[9] = {v1b, r10, vb2, ab_leaf, two, zero2, one2, zero2, zero2};
                            int rab1 = rt_cuda_async_ckpt_try_dispatch(ob, vb2, tba, 9, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf));
                            uint64_t jidab = (rab1 == 1) ? strtoull(payload, NULL, 10) : 0;
                            char jstrab[32] = {0};
                            snprintf(jstrab, sizeof(jstrab), "%" PRIu64, jidab);
                            char *tabort[4] = {v1b, r11, vab, jstrab};
                            int rab2 = (rab1 == 1 && jidab > 0) ? rt_cuda_async_ckpt_try_dispatch(ob, vab, tabort, 4, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                            st_check(c63_ok && rab1 == 1 && rab2 == 1 && rt_pg_session_count() == (size_t)(RT_PG_MAX_SESSION_FILES - 1),
                                     "ST-FFI quota reservation: CKPT_ASYNC_ABORT releases reserved slot");
                            char x_leaf[24] = "async_x.ackpt", vw2[24] = "CKPT_ASYNC_WAIT";
                            char *tbx[9] = {v1b, r10, vb2, x_leaf, two, zero2, one2, zero2, zero2};
                            int rx1 = rt_cuda_async_ckpt_try_dispatch(ob, vb2, tbx, 9, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf));
                            uint64_t jidx = (rx1 == 1) ? strtoull(payload, NULL, 10) : 0;
                            char jstrx[32] = {0};
                            snprintf(jstrx, sizeof(jstrx), "%" PRIu64, jidx);
                            char *tax[6] = {v1b, r11, va2, jstrx, wname2, hstr};
                            char *tcx[4] = {v1b, r12, vc2, jstrx};
                            char *twx[4] = {v1b, r12, vw2, jstrx};
                            int rx2 = (rx1 == 1 && jidx > 0) ? rt_cuda_async_ckpt_try_dispatch(ob, va2, tax, 6, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                            int rx3 = (rx2 == 1) ? rt_cuda_async_ckpt_try_dispatch(ob, vc2, tcx, 4, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                            /* While async X is writing (or just finished), sync Y must be rejected! */
                            bool y_rejected = false;
                            {
                                RtPathRef ref;
                                const char *code = NULL, *msg = NULL;
                                char tmpn[NAME_MAX + 1];
                                if (rt_pg_resolve(ob, "sync_y.st", true, &ref, &code, &msg)) {
                                    int tfd = rt_pg_create_tmp(&ref, 700ull, tmpn, sizeof(tmpn));
                                    if (tfd >= 0) {
                                        close(tfd);
                                        y_rejected = !rt_pg_commit_tmp(&ref, tmpn, &msg) &&
                                                     msg != NULL && strstr(msg, "too many files") != NULL;
                                    }
                                    rt_pg_release(&ref);
                                }
                            }
                            int rx4 = (rx3 == 1) ? rt_cuda_async_ckpt_try_dispatch(ob, vw2, twx, 4, payload, sizeof(payload), ecode, ebuf, sizeof(ebuf)) : -1;
                            snprintf(fchk, sizeof(fchk), "%s/async_x.ackpt", qb_dir);
                            st_check(rx1 == 1 && rx2 == 1 && rx3 == 1 && y_rejected && rx4 == 1 &&
                                     rt_pg_session_count() == (size_t)RT_PG_MAX_SESSION_FILES && stat(fchk, &csb) == 0,
                                     "ST-FFI quota reservation: 63 + in-flight async X rejects sync Y & tracks async X");
                            rt_pg_cleanup_session(ob);
                            st_check(rt_pg_session_count() == 0 && rt_pg_buckets_empty_locked() && stat(fchk, &csb) != 0,
                                     "ST-FFI quota reservation: teardown removes async X + all 63 files with 0 survivors");

                            rt_free_slot_idx(ob, slot_b);
                            rt_async_ckpt_shutdown(ob);
                        }
                    }
                    rt_host_pool_drain(oa);
                    rt_host_pool_drain(ob);
                    free(oa);
                    free(ob);
                }
                if (da >= 0) close(da);
                if (db >= 0) close(db);
                rmdir(qa_dir);
                rmdir(qb_dir);
            }
        }

        unlink(path);
    }
    sigaction(SIGBUS, &saved, NULL);
}

static void st_sigbus(void) {
    struct sigaction host, saved;
    memset(&host, 0, sizeof(host));
    host.sa_sigaction = st_host_bus_handler;
    host.sa_flags = SA_SIGINFO;
    sigemptyset(&host.sa_mask);
    sigaction(SIGBUS, &host, &saved);
    st_check(st_host_fault(), "M3 host fault before any session reaches the host handler");
    RtFfiState *st = alien_ml_ffi_create("cpu", 2);
    st_check(st != NULL, "M3 create");
    if (st) {
        st_check(st_runtime_fault(st), "M3 the runtime turns a truncated mapping into ERR_IO (verb and typed download)");
        struct sigaction cur;
        sigaction(SIGBUS, NULL, &cur);
        st_check((cur.sa_flags & SA_SIGINFO) && cur.sa_sigaction == rt_sigbus_handler && (cur.sa_flags & SA_ONSTACK),
                 "M3 the runtime handler is installed with SA_SIGINFO | SA_ONSTACK");
        st_check(st_host_fault(), "M3 an unarmed fault is chained to the host handler with the kernel's siginfo");
        st_check(st_runtime_fault(st), "M3 the runtime still recovers its own faults after chaining");
        st_check(st_host_fault(), "M3 a second unarmed fault is chained again");
        st_check(alien_ml_ffi_destroy(st) == RT_FFI_OK, "M3 destroy");
        sigaction(SIGBUS, NULL, &cur);
        st_check((cur.sa_flags & SA_SIGINFO) && cur.sa_sigaction == st_host_bus_handler,
                 "M3 destroy restores the host handler");
        st_check(st_host_fault(), "M3 host fault after destroy reaches the host handler");
        /* A later session installs again on its first guarded access. */
        st = alien_ml_ffi_create("cpu", 2);
        st_check(st != NULL && st_runtime_fault(st), "M3 a new session reinstalls and recovers");
        if (st) alien_ml_ffi_destroy(st);
        sigaction(SIGBUS, NULL, &cur);
        st_check(cur.sa_sigaction == st_host_bus_handler, "M3 and gives SIGBUS back again");
    }
    sigaction(SIGBUS, &saved, NULL);
}

/* ---------------------------------------------------------------------------
 * M3 follow-ups: install/uninstall racing chained faults, one-shot host handlers, fork() children
 * --------------------------------------------------------------------------- */

static volatile sig_atomic_t g_st_race_hits = 0;

/* Host SA_SIGINFO handler of the race probe: counts deliveries (raise() runs it on the raising thread). */
static void st_race_host_handler(int sig, siginfo_t *si, void *uc) {
    (void)sig;
    (void)si;
    (void)uc;
    g_st_race_hits = g_st_race_hits + 1;
}

typedef struct {
    _Atomic bool stop;
    _Atomic long cycles;
} StRaceCtl;

/* Installs and uninstalls the runtime guard in a tight loop while the main thread raises SIGBUS. */
static void *st_race_toggler(void *arg) {
    StRaceCtl *c = (StRaceCtl *)arg;
    while (!atomic_load(&c->stop)) {
        if (rt_sigbus_init()) (void)rt_sigbus_uninstall();
        atomic_fetch_add(&c->cycles, 1);
    }
    return NULL;
}

/* An unarmed SIGBUS chained while another thread re-installs the guard reads one consistent record of the
 * host handler (TSan reports any unsynchronized access) and reaches the host handler exactly once. */
static void st_sigbus_race(void) {
    struct sigaction host, saved, cur;
    memset(&host, 0, sizeof(host));
    host.sa_sigaction = st_race_host_handler;
    host.sa_flags = SA_SIGINFO;
    sigemptyset(&host.sa_mask);
    sigaction(SIGBUS, &host, &saved);
#if defined(RT_HAS_TSAN) || defined(RT_HAS_ASAN)
    const int raises = 4000;
#else
    const int raises = 40000;
#endif
    StRaceCtl ctl;
    atomic_init(&ctl.stop, false);
    atomic_init(&ctl.cycles, 0);
    g_st_race_hits = 0;
    pthread_t t;
    pthread_create(&t, NULL, st_race_toggler, &ctl);
    for (int spin = 0; spin < 1000000 && atomic_load(&ctl.cycles) == 0; ++spin) sched_yield();
    for (int i = 0; i < raises; ++i) raise(SIGBUS);
    atomic_store(&ctl.stop, true);
    pthread_join(t, NULL);
    st_check(g_st_race_hits == raises && atomic_load(&ctl.cycles) > 0,
             "M3 every SIGBUS raised while another thread installs and uninstalls the guard reaches the host once");
    sigaction(SIGBUS, NULL, &cur);
    st_check((cur.sa_flags & SA_SIGINFO) && cur.sa_sigaction == st_race_host_handler,
             "M3 the host handler is current again after the install/uninstall race");
    sigaction(SIGBUS, &saved, NULL);
}

static volatile sig_atomic_t g_st_oneshot_hits = 0;

/* One-shot (SA_RESETHAND) host handler. */
static void st_oneshot_handler(int sig, siginfo_t *si, void *uc) {
    (void)sig;
    (void)si;
    (void)uc;
    g_st_oneshot_hits = g_st_oneshot_hits + 1;
}

/* In a fork() child: installs the one-shot host handler, the runtime guard over it, and raises once;
 * returns 0 when the host handler ran exactly once. */
static int st_oneshot_child_setup(void) {
    alarm(20);
    (void)rt_sigbus_uninstall();
    struct sigaction host;
    memset(&host, 0, sizeof(host));
    host.sa_sigaction = st_oneshot_handler;
    host.sa_flags = SA_SIGINFO | SA_RESETHAND;
    sigemptyset(&host.sa_mask);
    if (sigaction(SIGBUS, &host, NULL) != 0) return 2;
    if (!rt_sigbus_init()) return 4;
    raise(SIGBUS);
    return g_st_oneshot_hits == 1 ? 0 : 3;
}

/* Waits for a child, retrying on EINTR; returns its wait status (0 for a failed fork). */
static int st_wait_child(pid_t pid) {
    int status = 0;
    if (pid <= 0) return 0x7f00;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return 0x7f00;
    }
    return status;
}

/* Chaining honors SA_RESETHAND: the host's one-shot handler runs once, the next unarmed SIGBUS takes the
 * default action, and uninstall then restores SIG_DFL instead of the spent handler. */
static void st_sigbus_resethand(void) {
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        int rc = st_oneshot_child_setup();
        if (rc != 0) _exit(rc);
        raise(SIGBUS); /* default action: the child dies with SIGBUS here */
        _exit(4);
    }
    int status = st_wait_child(pid);
    bool died = WIFSIGNALED(status) && WTERMSIG(status) == SIGBUS;
#if defined(RT_HAS_ASAN) || defined(RT_HAS_TSAN)
    /* A sanitizer may report the default-action SIGBUS itself and exit non-zero instead. */
    died = died || (WIFEXITED(status) && WEXITSTATUS(status) != 0 && WEXITSTATUS(status) != 2 &&
                    WEXITSTATUS(status) != 3 && WEXITSTATUS(status) != 4 && WEXITSTATUS(status) != 0x7f);
#endif
    st_check(died, "M3 a one-shot (SA_RESETHAND) host handler runs once, then an unarmed SIGBUS takes the default action");
    fflush(stdout);
    pid = fork();
    if (pid == 0) {
        int rc = st_oneshot_child_setup();
        if (rc != 0) _exit(rc);
        if (!rt_sigbus_uninstall()) _exit(5);
        struct sigaction cur;
        if (sigaction(SIGBUS, NULL, &cur) != 0) _exit(6);
        _exit(cur.sa_handler == SIG_DFL ? 0 : 7);
    }
    status = st_wait_child(pid);
    st_check(WIFEXITED(status) && WEXITSTATUS(status) == 0,
             "M3 uninstall after the one-shot handler ran restores SIG_DFL, not the spent handler");
}

/* Queues SIGBUS with si_code code to the calling thread, as the kernel's asynchronous memory-error report
 * (BUS_MCEERR_AO) arrives; returns 0 on success. */
static int st_queue_sigbus(int code) {
    siginfo_t si;
    memset(&si, 0, sizeof(si));
    si.si_signo = SIGBUS;
    si.si_code = code;
    return (int)syscall(SYS_rt_tgsigqueueinfo, (pid_t)getpid(), (pid_t)syscall(SYS_gettid), SIGBUS, &si);
}

/* True when a guarded copy from past the end of a truncated mapping is caught (returns false). */
static bool st_guard_catches(void) {
    char path[PATH_MAX];
    st_tmp_path(path, sizeof(path), "abus");
    int fd = mkstemp(path);
    if (fd < 0 || ftruncate(fd, 8192) != 0) return false;
    unsigned char *p = (unsigned char *)mmap(NULL, 8192, PROT_READ, MAP_SHARED, fd, 0);
    bool caught = false;
    if (p != MAP_FAILED && ftruncate(fd, 0) == 0) {
        unsigned char buf[16];
        caught = !rt_memcpy_sigbus_guarded(buf, p + 4096, sizeof(buf));
    }
    if (p != MAP_FAILED) munmap(p, 8192);
    close(fd);
    unlink(path);
    return caught;
}

/* In a fork() child: installs the guard over disposition dfl and queues an asynchronous BUS_MCEERR_AO to itself.
 * Returns 3 when the signal left it alive (then 0 when the guard still catches a fault, 4 when not). */
static int st_async_child(void (*dfl)(int)) {
    alarm(20);
    (void)rt_sigbus_uninstall();
    signal(SIGBUS, dfl);
    if (!rt_sigbus_init()) return 5;
    if (st_queue_sigbus(BUS_MCEERR_AO) != 0) return 2;
    if (dfl == SIG_DFL) return 3;
    return st_guard_catches() ? 0 : 4;
}

/* A queued or asynchronous SIGBUS never re-executes a fault, so it must not be treated as one: over SIG_DFL it
 * takes the default action, over SIG_IGN it is ignored, and in both cases the guard is never left disabled
 * behind a SIG_DFL disposition. */
static void st_sigbus_async(void) {
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) _exit(st_async_child(SIG_DFL));
    int status = st_wait_child(pid);
    bool died = WIFSIGNALED(status) && WTERMSIG(status) == SIGBUS;
#if defined(RT_HAS_ASAN) || defined(RT_HAS_TSAN)
    /* A sanitizer may report the default-action SIGBUS itself and exit non-zero instead. */
    died = died || (WIFEXITED(status) && WEXITSTATUS(status) != 0 && WEXITSTATUS(status) != 2 &&
                    WEXITSTATUS(status) != 3 && WEXITSTATUS(status) != 0x7f);
#endif
    st_check(died, "M3 a queued BUS_MCEERR_AO over SIG_DFL takes the default action instead of disabling the guard");
    fflush(stdout);
    pid = fork();
    if (pid == 0) _exit(st_async_child(SIG_IGN));
    status = st_wait_child(pid);
    char what[160];
    snprintf(what, sizeof(what), "M3 a queued BUS_MCEERR_AO over SIG_IGN is ignored and the guard keeps catching faults (status 0x%x)",
             (unsigned)status);
    st_check(WIFEXITED(status) && WEXITSTATUS(status) == 0, what);
}

typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int state; /* 0 starting, 1 holding the locks, 2 told to release them */
    bool in_call;
} StHold;

/* Holds g_rt_sigbus_mu (and with in_call the entry mutex too, as a running call does) until told to stop. */
static void *st_hold_locks(void *arg) {
    StHold *h = (StHold *)arg;
    if (h->in_call) ffi_lock();
    pthread_mutex_lock(&g_rt_sigbus_mu);
    pthread_mutex_lock(&h->mu);
    h->state = 1;
    pthread_cond_broadcast(&h->cv);
    while (h->state != 2) pthread_cond_wait(&h->cv, &h->mu);
    pthread_mutex_unlock(&h->mu);
    pthread_mutex_unlock(&g_rt_sigbus_mu);
    if (h->in_call) ffi_unlock();
    return NULL;
}

/* A fork() child taken while another thread held the SIGBUS guard lock (optionally inside a call) leaves
 * through exit(), which runs ffi_library_fini, without deadlocking on the inherited locks. */
static void st_fork_exit(bool in_call) {
    (void)pthread_once(&g_ffi_atfork_once, ffi_atfork_register);
    StHold h;
    pthread_mutex_init(&h.mu, NULL);
    pthread_cond_init(&h.cv, NULL);
    h.state = 0;
    h.in_call = in_call;
    pthread_t t;
    pthread_create(&t, NULL, st_hold_locks, &h);
    pthread_mutex_lock(&h.mu);
    while (h.state != 1) pthread_cond_wait(&h.cv, &h.mu);
    pthread_mutex_unlock(&h.mu);
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid == 0) {
        alarm(10);
        exit(0); /* destructors run here */
    }
    int status = st_wait_child(pid);
    pthread_mutex_lock(&h.mu);
    h.state = 2;
    pthread_cond_broadcast(&h.cv);
    pthread_mutex_unlock(&h.mu);
    pthread_join(t, NULL);
    pthread_mutex_destroy(&h.mu);
    pthread_cond_destroy(&h.cv);
    char what[200];
    snprintf(what, sizeof(what), "M3 a fork() child exits via exit() while another thread%s holds the SIGBUS guard lock (status 0x%x)",
             in_call ? ", inside a call," : "", (unsigned)status);
    st_check(WIFEXITED(status) && WEXITSTATUS(status) == 0, what);
}

/* Fork with live CPU context holding safetensors + CKPT_ASYNC state: child reclaims CPU-only
 * inherited allocations, resets g_ackpt without hanging, and runs fresh safetensors + CKPT_ASYNC. */
static void st_fork_child_safetensors_ckpt(void) {
    RtFfiState *parent = alien_ml_ffi_gpu_create("cpu", 0, 1);
    st_check(parent != NULL, "fork-st: parent create");
    if (!parent) return;
    float vals[4] = {1.0f, 2.0f, 3.0f, 4.0f};
    uint64_t hp = 0;
    st_check(alien_ml_ffi_upload_f32(parent, vals, 4, &hp) == RT_FFI_OK, "fork-st: parent upload");
    char out[512], cmd[256];
    uint64_t n = 0;
    unsigned long long sid = 0, fid = 0, jid = 0;
    bool pok = st_rpc(parent, "V1 1 SAFETENSORS_SAVE_BEGIN p.safetensors", out, sizeof(out), &n) == RT_FFI_OK &&
               sscanf(out, "OK 1 %llu", &sid) == 1;
    if (pok) {
        snprintf(cmd, sizeof(cmd), "V1 2 SAFETENSORS_SAVE_ADD %llu w %llu", sid, (unsigned long long)hp);
        pok = st_rpc(parent, cmd, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK 2", 4) == 0;
    }
    if (pok) {
        snprintf(cmd, sizeof(cmd), "V1 3 SAFETENSORS_SAVE_COMMIT %llu", sid);
        pok = st_rpc(parent, cmd, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK 3", 4) == 0;
    }
    if (pok) {
        pok = st_rpc(parent, "V1 4 SAFETENSORS_OPEN p.safetensors", out, sizeof(out), &n) == RT_FFI_OK &&
              sscanf(out, "OK 4 %llu", &fid) == 1;
    }
    if (pok) {
        pok = st_rpc(parent, "V1 5 CKPT_ASYNC_BEGIN p.ackpt 1 0 1 0 0", out, sizeof(out), &n) == RT_FFI_OK &&
              sscanf(out, "OK 5 %llu", &jid) == 1;
    }
    if (pok) {
        snprintf(cmd, sizeof(cmd), "V1 6 CKPT_ASYNC_ADD %llu w %llu", jid, (unsigned long long)hp);
        pok = st_rpc(parent, cmd, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK 6", 4) == 0;
    }
    if (pok) {
        snprintf(cmd, sizeof(cmd), "V1 7 CKPT_ASYNC_COMMIT %llu", jid);
        pok = st_rpc(parent, cmd, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK 7", 4) == 0;
    }
    if (pok) {
        snprintf(cmd, sizeof(cmd), "V1 8 CKPT_ASYNC_WAIT %llu", jid);
        pok = st_rpc(parent, cmd, out, sizeof(out), &n) == RT_FFI_OK && strncmp(out, "OK 8", 4) == 0;
    }
    st_check(pok, "fork-st: parent safetensors + CKPT_ASYNC setup");
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid == 0) {
        alarm(15);
        RtFfiState *ch = alien_ml_ffi_gpu_create("cpu", 0, 1);
        if (!ch) _exit(10);
        uint64_t hc = 0;
        if (alien_ml_ffi_upload_f32(ch, vals, 4, &hc) != RT_FFI_OK) _exit(11);
        unsigned long long csid = 0, cfid = 0, cjid = 0;
        if (st_rpc(ch, "V1 1 SAFETENSORS_SAVE_BEGIN c.safetensors", out, sizeof(out), &n) != RT_FFI_OK ||
            sscanf(out, "OK 1 %llu", &csid) != 1) _exit(12);
        snprintf(cmd, sizeof(cmd), "V1 2 SAFETENSORS_SAVE_ADD %llu w %llu", csid, (unsigned long long)hc);
        if (st_rpc(ch, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 2", 4) != 0) _exit(13);
        snprintf(cmd, sizeof(cmd), "V1 3 SAFETENSORS_SAVE_COMMIT %llu", csid);
        if (st_rpc(ch, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 3", 4) != 0) _exit(14);
        if (st_rpc(ch, "V1 4 SAFETENSORS_OPEN c.safetensors", out, sizeof(out), &n) != RT_FFI_OK ||
            sscanf(out, "OK 4 %llu", &cfid) != 1) _exit(15);
        snprintf(cmd, sizeof(cmd), "V1 5 SAFETENSORS_CLOSE %llu", cfid);
        if (st_rpc(ch, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 5", 4) != 0) _exit(16);
        if (st_rpc(ch, "V1 6 CKPT_ASYNC_BEGIN c.ackpt 2 0 1 0 0", out, sizeof(out), &n) != RT_FFI_OK ||
            sscanf(out, "OK 6 %llu", &cjid) != 1) _exit(17);
        snprintf(cmd, sizeof(cmd), "V1 7 CKPT_ASYNC_ADD %llu w %llu", cjid, (unsigned long long)hc);
        if (st_rpc(ch, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 7", 4) != 0) _exit(18);
        snprintf(cmd, sizeof(cmd), "V1 8 CKPT_ASYNC_COMMIT %llu", cjid);
        if (st_rpc(ch, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 8", 4) != 0) _exit(19);
        snprintf(cmd, sizeof(cmd), "V1 9 CKPT_ASYNC_WAIT %llu", cjid);
        if (st_rpc(ch, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 9", 4) != 0) _exit(20);
        if (alien_ml_ffi_destroy(ch) != RT_FFI_OK) _exit(21);
        exit(0);
    }
    int status = st_wait_child(pid);
    st_check(WIFEXITED(status) && WEXITSTATUS(status) == 0,
             "fork-st: child creates fresh context with safetensors + CKPT_ASYNC and exits cleanly");
    if (fid) {
        snprintf(cmd, sizeof(cmd), "V1 9 SAFETENSORS_CLOSE %llu", fid);
        (void)st_rpc(parent, cmd, out, sizeof(out), &n);
    }
    st_check(alien_ml_ffi_destroy(parent) == RT_FFI_OK, "fork-st: parent destroy intact after child fork");
}

/* Stress test: concurrent CKPT_ASYNC_COMMIT (sync_mode=0, 16 MiB tensor) + rapid fork() + exit(0).
 * Verifies atomic ownership transfer in rt_ackpt_writer_main and FFI_FORK_UNUSABLE handling prevent
 * any double-free or crash across 200+ concurrent forks. */
static void st_fork_concurrent_ackpt_commit(void) {
    RtFfiState *parent = alien_ml_ffi_gpu_create("cpu", 0, 1);
    st_check(parent != NULL, "fork-ackpt: parent create");
    if (!parent) return;
    char out[512], cmd[256];
    uint64_t n = 0;
    unsigned long long h = 0;
    /* 16 MiB tensor = 4,194,304 f32 elements */
    bool ok = st_rpc(parent, "V1 1 FILL f32 4194304 1.25", out, sizeof(out), &n) == RT_FFI_OK &&
              sscanf(out, "OK 1 %llu", &h) == 1;
    st_check(ok, "fork-ackpt: allocate 16 MiB f32 tensor");
    if (!ok) {
        (void)alien_ml_ffi_destroy(parent);
        return;
    }
    int bad_children = 0;
    int total_forks = 0;
    for (int round = 0; round < 10 && bad_children == 0; ++round) {
        unsigned long long jid = 0;
        snprintf(cmd, sizeof(cmd), "V1 2 CKPT_ASYNC_BEGIN stress_%d.ackpt %d 0 1 0 0", round, round + 1);
        if (st_rpc(parent, cmd, out, sizeof(out), &n) != RT_FFI_OK || sscanf(out, "OK 2 %llu", &jid) != 1) {
            bad_children++;
            break;
        }
        snprintf(cmd, sizeof(cmd), "V1 3 CKPT_ASYNC_ADD %llu w %llu", jid, h);
        if (st_rpc(parent, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 3", 4) != 0) {
            bad_children++;
            break;
        }
        snprintf(cmd, sizeof(cmd), "V1 4 CKPT_ASYNC_COMMIT %llu", jid);
        if (st_rpc(parent, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 4", 4) != 0) {
            bad_children++;
            break;
        }
        /* Rapidly fork + exit(0) 20 times per 16 MiB background write (200 total forks). */
        for (int f = 0; f < 20; ++f) {
            fflush(stdout);
            fflush(stderr);
            pid_t pid = fork();
            if (pid == 0) {
                alarm(10);
                exit(0);
            }
            if (pid < 0) {
                bad_children++;
                break;
            }
            int st = st_wait_child(pid);
            total_forks++;
            if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
                bad_children++;
                break;
            }
        }
        snprintf(cmd, sizeof(cmd), "V1 5 CKPT_ASYNC_WAIT %llu", jid);
        if (st_rpc(parent, cmd, out, sizeof(out), &n) != RT_FFI_OK || strncmp(out, "OK 5", 4) != 0) {
            bad_children++;
            break;
        }
    }
    st_check(bad_children == 0 && total_forks == 200,
             "fork-ackpt: 200 concurrent fork()+exit(0) children during 16 MiB CKPT_ASYNC_COMMIT exit 0 cleanly");
    st_check(alien_ml_ffi_destroy(parent) == RT_FFI_OK, "fork-ackpt: parent destroy clean");
}

static _Atomic bool g_st_sb_stop = false;
static _Atomic int g_st_sb_hits = 0;
static void st_sb_ret_handler(int sig, siginfo_t *info, void *uctx) {
    (void)sig;
    (void)info;
    (void)uctx;
    atomic_fetch_add_explicit(&g_st_sb_hits, 1, memory_order_relaxed);
}
static void *st_sb_raiser_thread(void *arg) {
    (void)arg;
    while (!atomic_load_explicit(&g_st_sb_stop, memory_order_relaxed)) {
        (void)raise(SIGBUS);
    }
    return NULL;
}

/* Stress test: 2 threads continuously firing raise(SIGBUS) through rt_sigbus_handler while parent
 * forks 400 children that exit(0) (invoking rt_sigbus_fini): verifies g_rt_sigbus_in_flight reset
 * in ffi_atfork_child prevents any child hang (0/400 hangs). */
static void st_fork_sigbus_quiescence(void) {
    struct sigaction prev, ret;
    memset(&ret, 0, sizeof(ret));
    ret.sa_sigaction = st_sb_ret_handler;
    ret.sa_flags = SA_SIGINFO;
    sigemptyset(&ret.sa_mask);
    sigaction(SIGBUS, &ret, &prev);
    RtFfiState *st = alien_ml_ffi_create("cpu", 1);
    st_check(st != NULL && rt_sigbus_init(), "fork-sigbus: install rt_sigbus_handler over returning host handler");
    atomic_store(&g_st_sb_stop, false);
    atomic_store(&g_st_sb_hits, 0);
    pthread_t th[2];
    pthread_create(&th[0], NULL, st_sb_raiser_thread, NULL);
    pthread_create(&th[1], NULL, st_sb_raiser_thread, NULL);
    int bad = 0;
    for (int i = 0; i < 400 && bad == 0; ++i) {
        fflush(stdout);
        fflush(stderr);
        pid_t pid = fork();
        if (pid == 0) {
            alarm(5);
            exit(0);
        }
        if (pid < 0) {
            bad++;
            break;
        }
        int status = st_wait_child(pid);
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) bad++;
    }
    atomic_store(&g_st_sb_stop, true);
    pthread_join(th[0], NULL);
    pthread_join(th[1], NULL);
    if (st) (void)alien_ml_ffi_destroy(st);
    sigaction(SIGBUS, &prev, NULL);
    st_check(bad == 0 && atomic_load(&g_st_sb_hits) > 0,
             "fork-sigbus: 400 fork()+exit(0) children during active SIGBUS handler traffic exit cleanly (0 hangs)");
}

typedef RtFfiState *(*StCreateFn)(const char *, int32_t);
typedef int32_t (*StDestroyFn)(RtFfiState *);
typedef int32_t (*StRpcFn)(RtFfiState *, const char *, uint64_t, char *, uint64_t, uint64_t *);
typedef int32_t (*StDownloadFn)(RtFfiState *, uint64_t, void *, uint64_t, uint64_t *);
typedef int32_t (*StPinnedAllocFn)(RtFfiState *, uint64_t, void **);
typedef int32_t (*StUploadF32Fn)(RtFfiState *, const float *, int64_t, uint64_t *);
typedef int32_t (*StDownloadF32Fn)(RtFfiState *, uint64_t, float *, int64_t, int64_t *);
typedef int32_t (*StFreeFn)(RtFfiState *, uint64_t);
typedef int32_t (*StPlanStatsFn)(RtFfiState *, int64_t, RtDlPlanStats *);

/* Through a dlopen'ed library: maps a 64-float file, truncates it, and checks that a typed download reports
 * the caught SIGBUS (RT_FFI_E_RPC "ERR_IO ...") instead of dying. */
static bool st_dl_fault(StRpcFn rpc, StDownloadFn download, RtFfiState *st) {
    char path[PATH_MAX];
    st_tmp_path(path, sizeof(path), "dlbus");
    int fd = mkstemp(path);
    char line[PATH_MAX + 64], out[512];
    uint64_t n = 0;
    snprintf(line, sizeof(line), "V1 1 TBE_MMAP_OPEN %s f32 64", path);
    bool ok = fd >= 0 && ftruncate(fd, 256) == 0 && rpc(st, line, strlen(line), out, sizeof(out) - 1, &n) == 0;
    out[n] = '\0';
    unsigned long long h = 0;
    ok = ok && sscanf(out, "OK 1 %llu", &h) == 1 && ftruncate(fd, 0) == 0;
    float buf[64];
    uint64_t nb = 0;
    ok = ok && download(st, (uint64_t)h, buf, sizeof(buf), &nb) == RT_FFI_E_RPC;
    snprintf(line, sizeof(line), "V1 2 FREE %llu", h);
    (void)rpc(st, line, strlen(line), out, sizeof(out) - 1, &n);
    if (fd >= 0) close(fd);
    unlink(path);
    return ok;
}

/* dlclose without destroy (a contract violation) after the guard was installed: unloading must still hand
 * SIGBUS back to the host, so a host fault in a fork() child reaches the host handler instead of jumping
 * into unmapped code (SIGSEGV). Returns the number of failed checks. */
static int st_dlclose_live(const char *lib_path) {
    void *lib = dlopen(lib_path, RTLD_NOW | RTLD_LOCAL);
    StCreateFn create = lib ? (StCreateFn)dlsym(lib, "alien_ml_ffi_create") : NULL;
    StRpcFn rpc = lib ? (StRpcFn)dlsym(lib, "alien_ml_ffi_rpc") : NULL;
    StDownloadFn download = lib ? (StDownloadFn)dlsym(lib, "alien_ml_ffi_download") : NULL;
    RtFfiState *st = (create && rpc && download) ? create("cpu", 1) : NULL;
    bool installed = st != NULL && st_dl_fault(rpc, download, st);
    printf("%s dlopen host: a fresh copy installs the guard and catches a fault\n", installed ? "[PASS]" : "[FAIL]");
    if (lib) dlclose(lib); /* the session is left live on purpose */
    struct sigaction cur;
    sigaction(SIGBUS, NULL, &cur);
    bool restored = (cur.sa_flags & SA_SIGINFO) && cur.sa_sigaction == st_host_bus_handler;
    printf("%s dlopen host: dlclose without destroy restores the host handler\n", restored ? "[PASS]" : "[FAIL]");
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) _exit(st_host_fault() ? 0 : 1);
    int status = st_wait_child(pid);
    bool child_ok = WIFEXITED(status) && WEXITSTATUS(status) == 0;
    printf("%s dlopen host: a host fault in a fork() child after that dlclose reaches the host handler (status 0x%x)\n",
           child_ok ? "[PASS]" : "[FAIL]", (unsigned)status);
    return !installed + !restored + !child_ok;
}

/* Isolated child checks for DSO dlclose unload vs stuck-capture RTLD_NODELETE pin. */
static int st_dlclose_clean_unload(const char *lib_path) {
    signal(SIGBUS, SIG_DFL);
    void *lib = dlopen(lib_path, RTLD_NOW | RTLD_LOCAL);
    StCreateFn create = lib ? (StCreateFn)dlsym(lib, "alien_ml_ffi_create") : NULL;
    StDestroyFn destroy = lib ? (StDestroyFn)dlsym(lib, "alien_ml_ffi_destroy") : NULL;
    RtFfiState *st = (create && destroy) ? create("cpu", 1) : NULL;
    bool ok = (st != NULL && destroy(st) == RT_FFI_OK);
    if (lib) dlclose(lib);
    void *still = dlopen(lib_path, RTLD_LAZY | RTLD_NOLOAD);
    if (still) dlclose(still);
    ok = ok && (still == NULL);
    printf("%s dlopen host: clean 0-stuck dlclose unloads DSO (RTLD_NOLOAD == NULL)\n", ok ? "[PASS]" : "[FAIL]");
    return ok ? 0 : 1;
}

/* Clean mock-CUDA PLAN_RUN (CUDA Graph capture + replay -> exercises st->plan_capture_scratch,
 * st->plan_scratch, st->disp_scratch) followed by destroy + dlclose across 5 cycles: must unload
 * DSO on every cycle, leak 0 B under Valgrind, and stay bounded (< 64 KiB) in mallinfo2().uordblks. */
static int st_dlclose_plan_clean(const char *lib_path) {
    signal(SIGBUS, SIG_DFL);
    const char *prev_pcg = getenv("ALIEN_ML_PLAN_CGRAPH");
    char prev_pcg_buf[64] = {0};
    bool had_pcg = prev_pcg != NULL;
    if (had_pcg) snprintf(prev_pcg_buf, sizeof(prev_pcg_buf), "%s", prev_pcg);
    setenv("ALIEN_ML_PLAN_CGRAPH", "1", 1);
    bool ok = true;
    size_t uord_base = 0;
    size_t uord_after = 0;
    for (int cyc = 0; ok && cyc < 5; ++cyc) {
        void *lib = dlopen(lib_path, RTLD_NOW | RTLD_LOCAL);
        StCreateFn create = lib ? (StCreateFn)dlsym(lib, "alien_ml_ffi_create") : NULL;
        StDestroyFn destroy = lib ? (StDestroyFn)dlsym(lib, "alien_ml_ffi_destroy") : NULL;
        StRpcFn rpc = lib ? (StRpcFn)dlsym(lib, "alien_ml_ffi_rpc") : NULL;
        StUploadF32Fn upload_f32 = lib ? (StUploadF32Fn)dlsym(lib, "alien_ml_ffi_upload_f32") : NULL;
        StDownloadF32Fn download_f32 = lib ? (StDownloadF32Fn)dlsym(lib, "alien_ml_ffi_download_f32") : NULL;
        StFreeFn free_h = lib ? (StFreeFn)dlsym(lib, "alien_ml_ffi_free") : NULL;
        StPlanStatsFn plan_stats = lib ? (StPlanStatsFn)dlsym(lib, "alien_ml_dlpack_plan_stats") : NULL;
        RtFfiState *st = (create && destroy && rpc && upload_f32 && download_f32 && free_h && plan_stats)
                             ? create("cuda", 0)
                             : NULL;
        ok = (st != NULL);
        float in[16], out[16];
        for (int i = 0; i < 16; ++i) in[i] = (float)(i + 1 + cyc);
        uint64_t in_h = 0;
        if (ok) ok = (upload_f32(st, in, 16, &in_h) == RT_FFI_OK && in_h != 0);
        char resp[512], cmd[256];
        uint64_t rn = 0;
        unsigned long long pid = 0;
        if (ok) {
            const char *plan = "V1 1 PLAN_CREATE_INLINE INPUTS 1;OUTPUTS 1 2;NOPS 3;"
                               "FILL f32 16 3.0;EW_BINARY add p:0 r:0;EW_BINARY mul r:1 r:0";
            ok = rpc(st, plan, strlen(plan), resp, sizeof(resp) - 1, &rn) == RT_FFI_OK &&
                 (resp[rn] = '\0', sscanf(resp, "OK 1 %llu", &pid) == 1 && pid > 0);
        }
        for (int run = 0; ok && run < 2; ++run) {
            snprintf(cmd, sizeof(cmd), "V1 %d PLAN_RUN %llu 1 %" PRIu64 " 0", 2 + run, pid, in_h);
            unsigned long long oh = 0;
            ok = rpc(st, cmd, strlen(cmd), resp, sizeof(resp) - 1, &rn) == RT_FFI_OK &&
                 (resp[rn] = '\0', sscanf(resp, "OK %*d %llu", &oh) == 1 && oh > 0);
            int64_t got = 0;
            if (ok) {
                memset(out, 0, sizeof(out));
                ok = download_f32(st, (uint64_t)oh, out, 16, &got) == RT_FFI_OK && got == 16;
                for (int i = 0; ok && i < 16; ++i) {
                    float exp = (in[i] + 3.0f) * 3.0f;
                    if (out[i] != exp) ok = false;
                }
                if (free_h(st, (uint64_t)oh) != RT_FFI_OK) ok = false;
            }
        }
        if (ok) {
            RtDlPlanStats ps;
            memset(&ps, 0, sizeof(ps));
            ok = plan_stats(st, (int64_t)pid, &ps) == RT_FFI_OK &&
                 ps.cg_captured == 1 && ps.cg_captures == 1 && ps.cg_replays == 1;
        }
        if (st && pid > 0) {
            snprintf(cmd, sizeof(cmd), "V1 9 PLAN_FREE %llu", pid);
            (void)rpc(st, cmd, strlen(cmd), resp, sizeof(resp) - 1, &rn);
        }
        if (st && in_h != 0) (void)free_h(st, in_h);
        if (st) ok = (destroy(st) == RT_FFI_OK) && ok;
        if (lib) dlclose(lib);
        void *still = dlopen(lib_path, RTLD_LAZY | RTLD_NOLOAD);
        if (still) dlclose(still);
        ok = ok && (still == NULL);
#if ST_HAS_MALLINFO2
        struct mallinfo2 mi = mallinfo2();
        if (cyc == 0) uord_base = mi.uordblks;
        if (cyc == 4) uord_after = mi.uordblks;
#endif
    }
    if (had_pcg) setenv("ALIEN_ML_PLAN_CGRAPH", prev_pcg_buf, 1);
    else unsetenv("ALIEN_ML_PLAN_CGRAPH");
    size_t leak_delta = (uord_after > uord_base) ? (uord_after - uord_base) : 0u;
    ok = ok && (leak_delta < 65536u);
    printf("%s dlopen host: 5x clean mock-CUDA PLAN_RUN capture+replay destroy+dlclose unloads cleanly (uordblks delta=%zu B)\n",
           ok ? "[PASS]" : "[FAIL]", leak_delta);
    return ok ? 0 : 1;
}

static int st_dlclose_stuck_pin(const char *lib_path) {
    signal(SIGBUS, SIG_DFL);
    void *lib = dlopen(lib_path, RTLD_NOW | RTLD_LOCAL);
    StCreateFn create = lib ? (StCreateFn)dlsym(lib, "alien_ml_ffi_create") : NULL;
    StDestroyFn destroy = lib ? (StDestroyFn)dlsym(lib, "alien_ml_ffi_destroy") : NULL;
    StRpcFn rpc = lib ? (StRpcFn)dlsym(lib, "alien_ml_ffi_rpc") : NULL;
    StPinnedAllocFn palloc = lib ? (StPinnedAllocFn)dlsym(lib, "alien_ml_ffi_pinned_alloc") : NULL;
    RtFfiState *st = (create && destroy && rpc && palloc) ? create("cuda", 0) : NULL;
    void *pinned = NULL;
    char out[512];
    uint64_t n = 0;
    bool ok = (st != NULL && palloc(st, 4096u, &pinned) == RT_FFI_OK && pinned != NULL);
    if (ok) {
        /* Graph A stays live (its exec must stay owned through the stuck shutdown), then capture B. */
        const char *a1 = "V1 11 CGRAPH_BEGIN";
        const char *a2 = "V1 12 CGRAPH_END";
        ok = rpc(st, a1, strlen(a1), out, sizeof(out) - 1, &n) == RT_FFI_OK &&
             (out[n] = '\0', strncmp(out, "OK 11", 5) == 0) &&
             rpc(st, a2, strlen(a2), out, sizeof(out) - 1, &n) == RT_FFI_OK &&
             (out[n] = '\0', strncmp(out, "OK 12", 5) == 0);
    }
    if (ok) {
        const char *c1 = "V1 1 CGRAPH_BEGIN";
        ok = rpc(st, c1, strlen(c1), out, sizeof(out) - 1, &n) == RT_FFI_OK &&
             (out[n] = '\0', strncmp(out, "OK 1", 4) == 0);
    }
    if (ok) {
        setenv("ALIEN_ML_MOCK_CUDA_STUCK_END_RC", "908", 1);
        const char *c2 = "V1 2 CGRAPH_END";
        ok = rpc(st, c2, strlen(c2), out, sizeof(out) - 1, &n) == RT_FFI_OK &&
             (out[n] = '\0', strstr(out, "ERR_SESSION_POISONED") != NULL);
    }
    if (st) ok = (destroy(st) == RT_FFI_OK) && ok;
    unsetenv("ALIEN_ML_MOCK_CUDA_STUCK_END_RC");
    if (lib) dlclose(lib);
    void *still = dlopen(lib_path, RTLD_LAZY | RTLD_NOLOAD);
    bool pinned_dso = (still != NULL);
    if (still) dlclose(still);
    ok = ok && pinned_dso;
    printf("%s dlopen host: live Graph A + stuck-capture CGRAPH_END 908 dlclose keeps DSO pinned (RTLD_NOLOAD != NULL)\n",
           ok ? "[PASS]" : "[FAIL]");
    return ok ? 0 : 1;
}

/* --dlopen mode: the same SIGBUS sequence against a built libalien_ml_rt.so, then dlclose, then a host
 * fault (a dangling runtime handler would turn it into SIGSEGV). Uses only the library's C ABI. */
static int st_dlopen_host(const char *lib_path) {
    setvbuf(stdout, NULL, _IONBF, 0);
    int fails = 0;
    /* Run clean-unload and stuck-pin DSO checks in isolated children before SIGBUS chaining. */
    {
        fflush(stdout);
        pid_t cpid = fork();
        if (cpid == 0) _exit(st_dlclose_clean_unload(lib_path));
        int cstatus = st_wait_child(cpid);
        if (!(WIFEXITED(cstatus) && WEXITSTATUS(cstatus) == 0)) fails++;
    }
    {
        const char *cl = getenv("ALIEN_ML_CUDA_LIB");
        if (cl && cl[0] != '\0') {
            fflush(stdout);
            pid_t ppid = fork();
            if (ppid == 0) _exit(st_dlclose_plan_clean(lib_path));
            int pstatus = st_wait_child(ppid);
            if (!(WIFEXITED(pstatus) && WEXITSTATUS(pstatus) == 0)) fails++;
            fflush(stdout);
            pid_t spid = fork();
            if (spid == 0) _exit(st_dlclose_stuck_pin(lib_path));
            int sstatus = st_wait_child(spid);
            if (!(WIFEXITED(sstatus) && WEXITSTATUS(sstatus) == 0)) fails++;
        } else {
            printf("[SKIP] dlopen host: mock-CUDA clean plan & stuck-capture checks (ALIEN_ML_CUDA_LIB not set)\n");
        }
    }
    struct sigaction host;
    memset(&host, 0, sizeof(host));
    host.sa_sigaction = st_host_bus_handler;
    host.sa_flags = SA_SIGINFO;
    sigemptyset(&host.sa_mask);
    sigaction(SIGBUS, &host, NULL);
    /* Run st_dlclose_live in an isolated fresh subprocess BEFORE this process pins the DSO on
     * chained-host-handler destroy, so dlclose-without-destroy exercises an unpinned fresh copy. */
    {
        fflush(stdout);
        pid_t lpid = fork();
        if (lpid == 0) _exit(st_dlclose_live(lib_path) ? 1 : 0);
        int lstatus = st_wait_child(lpid);
        if (!(WIFEXITED(lstatus) && WEXITSTATUS(lstatus) == 0)) fails++;
    }
    void *lib = dlopen(lib_path, RTLD_NOW | RTLD_LOCAL);
    if (!lib) {
        printf("[FAIL] dlopen %s: %s\n", lib_path, dlerror());
        return 1;
    }
    StCreateFn create = (StCreateFn)dlsym(lib, "alien_ml_ffi_create");
    StDestroyFn destroy = (StDestroyFn)dlsym(lib, "alien_ml_ffi_destroy");
    StRpcFn rpc = (StRpcFn)dlsym(lib, "alien_ml_ffi_rpc");
    StDownloadFn download = (StDownloadFn)dlsym(lib, "alien_ml_ffi_download");
    RtFfiState *st = (create && destroy && rpc && download) ? create("cpu", 1) : NULL;
    if (!st) {
        printf("[FAIL] dlopen host: create\n");
        return 1;
    }
    for (int round = 0; round < 2; ++round) {
        bool ok = st_dl_fault(rpc, download, st);
        printf("%s dlopen host: runtime fault %d is ERR_IO\n", ok ? "[PASS]" : "[FAIL]", round);
        fails += !ok;
        bool hf = st_host_fault();
        printf("%s dlopen host: unarmed host fault %d chained with the kernel's siginfo\n", hf ? "[PASS]" : "[FAIL]", round);
        fails += !hf;
    }
    destroy(st);
    struct sigaction cur;
    sigaction(SIGBUS, NULL, &cur);
    bool restored = (cur.sa_flags & SA_SIGINFO) && cur.sa_sigaction == st_host_bus_handler;
    printf("%s dlopen host: destroy restores the host handler\n", restored ? "[PASS]" : "[FAIL]");
    fails += !restored;
    dlclose(lib);
    bool after = st_host_fault();
    printf("%s dlopen host: host fault after dlclose reaches the host handler\n", after ? "[PASS]" : "[FAIL]");
    fails += !after;
    /* 5 cycles of dlopen -> create -> SAFETENSORS_SAVE/OPEN -> destroy -> dlclose:
     * verifies rt_sigbus_fini() frees chain records with 0 bytes lost across repeated unloads. */
    {
        bool cyc_ok = true;
        for (int cyc = 0; cyc < 5 && cyc_ok; ++cyc) {
            void *lh = dlopen(lib_path, RTLD_NOW | RTLD_LOCAL);
            if (!lh) { cyc_ok = false; break; }
            StCreateFn cr = (StCreateFn)dlsym(lh, "alien_ml_ffi_create");
            StDestroyFn ds = (StDestroyFn)dlsym(lh, "alien_ml_ffi_destroy");
            StRpcFn rp = (StRpcFn)dlsym(lh, "alien_ml_ffi_rpc");
            RtFfiState *cs = (cr && ds && rp) ? cr("cpu", 1) : NULL;
            if (!cs) { dlclose(lh); cyc_ok = false; break; }
            char out[512], cmd[256];
            uint64_t n = 0;
            unsigned long long h = 0, sid = 0, fid = 0;
            const char *c1 = "V1 1 FILL f32 4 1.0";
            cyc_ok = rp(cs, c1, strlen(c1), out, sizeof(out) - 1, &n) == 0 &&
                     (out[n] = '\0', sscanf(out, "OK 1 %llu", &h) == 1);
            if (cyc_ok) {
                const char *c2 = "V1 2 SAFETENSORS_SAVE_BEGIN cyc.safetensors";
                cyc_ok = rp(cs, c2, strlen(c2), out, sizeof(out) - 1, &n) == 0 &&
                         (out[n] = '\0', sscanf(out, "OK 2 %llu", &sid) == 1);
            }
            if (cyc_ok) {
                snprintf(cmd, sizeof(cmd), "V1 3 SAFETENSORS_SAVE_ADD %llu w %llu", sid, h);
                cyc_ok = rp(cs, cmd, strlen(cmd), out, sizeof(out) - 1, &n) == 0 && strncmp(out, "OK 3", 4) == 0;
            }
            if (cyc_ok) {
                snprintf(cmd, sizeof(cmd), "V1 4 SAFETENSORS_SAVE_COMMIT %llu", sid);
                cyc_ok = rp(cs, cmd, strlen(cmd), out, sizeof(out) - 1, &n) == 0 && strncmp(out, "OK 4", 4) == 0;
            }
            if (cyc_ok) {
                const char *c5 = "V1 5 SAFETENSORS_OPEN cyc.safetensors";
                cyc_ok = rp(cs, c5, strlen(c5), out, sizeof(out) - 1, &n) == 0 &&
                         (out[n] = '\0', sscanf(out, "OK 5 %llu", &fid) == 1);
            }
            if (cyc_ok) {
                snprintf(cmd, sizeof(cmd), "V1 6 SAFETENSORS_CLOSE %llu", fid);
                cyc_ok = rp(cs, cmd, strlen(cmd), out, sizeof(out) - 1, &n) == 0 && strncmp(out, "OK 6", 4) == 0;
            }
            ds(cs);
            dlclose(lh);
        }
        printf("%s dlopen host: 5x dlopen -> SAFETENSORS_OPEN -> destroy -> dlclose cycles clean\n",
               cyc_ok ? "[PASS]" : "[FAIL]");
        fails += !cyc_ok;
    }
    if (fails) {
        printf("[FAIL] rt_ffi dlopen host: %d failed checks\n", fails);
        return 1;
    }
    printf("[PASS] rt_ffi dlopen host\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--dlopen") == 0) return st_dlopen_host(argv[2]);
    if (argc == 3 && strcmp(argv[1], "--dlopen-plan-clean") == 0) return st_dlclose_plan_clean(argv[2]);
    if (argc == 2 && strcmp(argv[1], "--selftest-w32b-only") == 0) {
        fprintf(stderr, "[ERROR] --selftest-w32b-only retired: run tests/ml/m19_w32b_bigo_ffi_test.aln "
                        "(thread/stack/OOM/DMA/workspace checks live in tests/ml/m20_rt_cpu_selftest_ffi_test.aln)\n");
        return 2;
    }
    st_check(alien_ml_ffi_abi_version() == RT_FFI_ABI_VERSION, "ABI version");
    st_check(alien_ml_ffi_create("tpu", 0) == NULL && strstr(alien_ml_ffi_last_error(), "invalid backend") != NULL,
             "unknown backend");
    /* Optimizer FFI selftest retired to Pure-Alien C-ABI (tests/ml/ffi/m14_shampoo_ffi_test.aln, Wave 8F). */
    /* The cuBLASLt graph-scan telemetry counter is read by tests/ml/m20_rt_cpu_ws_cabi_test.aln through the whitebox shim. */
    (void)g_st_ws_graph_scans;
    st_sigbus();
    st_safetensors_sigbus();
    st_sigbus_race();
    st_sigbus_resethand();
    st_sigbus_async();
    st_fork_exit(false);
    st_fork_exit(true);
    st_fork_child_safetensors_ckpt();
    st_fork_concurrent_ackpt_commit();
    st_fork_sigbus_quiescence();
    if (g_st_fail) {
        printf("[FAIL] rt_ffi selftest: %d failed checks\n", g_st_fail);
        return 1;
    }
    printf("[PASS] rt_ffi selftest\n");
    return 0;
}
#endif /* ALIEN_ML_RT_FFI_SELFTEST */
