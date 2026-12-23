/* Thin C-ABI / POSIX / allocation / atomic / bulk-copy boundary shim for mock_libcuda.so.
 * Pure PTX .entry scanning, 35 built-in PTX kernel emulators, env/integer parsing,
 * fault-injection counters, device/context/function attribute & SMEM validation,
 * capture/graph state-machine validation, event elapsed time, and TMA tensor-map
 * validation live in zero-UND --lib --freestanding --hidden
 * ext/ml/kernels/mock_libcuda_fs.aln (+ mock_libcuda_drv_fs.aln).
 * Bulk memcpy/memmove/memset stay in C for native SIMD throughput and ASan overrun checks. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include "rt_device_abi.h"

#define CUDA_ERROR_INVALID_VALUE 1
#define CUDA_ERROR_OUT_OF_MEMORY 2
#define CUDA_ERROR_ILLEGAL_STATE 401
#define CUDA_ERROR_NOT_FOUND 500
#define CUDA_ERROR_NOT_SUPPORTED 801
#define CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED 900
#define CUDA_ERROR_STREAM_CAPTURE_INVALIDATED 901
#define CUDA_ERROR_STREAM_CAPTURE_IMPLICIT 906
#define MOCK_FUNC_ATTR_MAX_DYNAMIC_SMEM 8
#define MOCK_STREAM_NON_BLOCKING 1u
#define MOCK_CAPTURE_MAX_PARAMS 32
#define MOCK_STREAM_MAGIC UINT64_C(0x4d4f434b53545231)
#define MOCK_HOST_CTX_MAX 160

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__,
               "mock_libcuda_fs.aln and mock_libcuda_drv_fs.aln assume little-endian u32 halves");
#endif

/* Mock CUDA Graphs. Work queued on a capturing stream is recorded instead of
 * executed and replayed by cuGraphLaunch: kernel launches (the built-in plan,
 * alien_pr_* RecSys, fp8, topk, vec, and cr9 cast kernels are emulated on the
 * CPU, others are no-ops), memsets, device copies and host-to-device copies
 * (which re-read their source on every replay). Calls the CUDA driver forbids
 * during capture (synchronizing the capturing stream, legacy-stream work while
 * a blocking stream captures, device-to-host copies, cuMemFree, and cuMemAlloc
 * or module loads outside relaxed mode) fail and invalidate the capture, as on
 * real hardware. */
typedef void (*MockHostFn)(const void *ctx);

typedef enum {
    MOCK_NODE_LAUNCH = 1,
    MOCK_NODE_MEMCPY_D2D = 2,
    MOCK_NODE_MEMSET = 3,
    MOCK_NODE_MEMCPY_H2D = 4,
    MOCK_NODE_HOST = 5
} MockNodeKind;

struct CUctx_st {
    int dev;
    int refcount;
};

struct CUfunc_st {
    char name[128];
    int max_dynamic_smem;
    struct CUfunc_st *next;
};

struct CUmod_st {
    size_t image_len;
    char *image;
    struct CUfunc_st *funcs;
};

typedef struct {
    int kind;
    /* MOCK_NODE_LAUNCH */
    struct CUfunc_st *func;
    unsigned int gx, gy, gz, bx, by, bz;
    int nparam;
    uint64_t params[MOCK_CAPTURE_MAX_PARAMS];
    /* MOCK_NODE_MEMCPY_D2D and MOCK_NODE_MEMCPY_H2D (host_src) */
    CUdeviceptr dst, src;
    const void *host_src;
    size_t nbytes;
    /* MOCK_NODE_MEMSET: memset_n elements of memset_elem (1, 2 or 4) bytes */
    unsigned int memset_val;
    unsigned int memset_elem;
    size_t memset_n;
    /* MOCK_NODE_HOST: host callback and its copied argument block */
    MockHostFn host_fn;
    unsigned char host_ctx[MOCK_HOST_CTX_MAX];
} MockGraphNode;

struct CUgraph_st {
    MockGraphNode *nodes;
    size_t len;
    size_t cap;
};

struct CUgraphExec_st {
    MockGraphNode *nodes; /* owned heap copy */
    size_t len;
};

/* CR2-W3: test-only host-work hook. mock_libcublas.so reaches it through the stream it was
 * given (magic-checked), so its GEMMs are recorded into and replayed by mock CUDA Graphs
 * instead of running once at capture time. */
struct CUstream_st {
    unsigned int flags;
    unsigned int pad;
    uint64_t magic;
    CUresult (*enqueue_host)(CUstream, MockHostFn, const void *, size_t);
};

struct CUevent_st {
    int id;
    unsigned int flags;
    int recorded;
    struct timespec ts;
};

typedef struct {
    void *dst;
    const void *src;
    size_t nbytes;
    CUstream stream;
} MockDeferredCopy;

_Static_assert(sizeof(struct CUctx_st) == 8 && offsetof(struct CUctx_st, dev) == 0 &&
                   offsetof(struct CUctx_st, refcount) == 4 &&
                   offsetof(struct CUfunc_st, name) == 0 &&
                   offsetof(struct CUfunc_st, max_dynamic_smem) == 128 &&
                   offsetof(struct CUfunc_st, next) == 136 &&
                   offsetof(struct CUstream_st, magic) == 8 &&
                   offsetof(struct CUevent_st, recorded) == 8 &&
                   offsetof(struct CUevent_st, ts) == 16 &&
                   offsetof(struct timespec, tv_sec) == 0 &&
                   offsetof(struct timespec, tv_nsec) == 8 &&
                   sizeof(((struct timespec *)0)->tv_sec) == 8 &&
                   sizeof(((struct timespec *)0)->tv_nsec) == 8 &&
                   sizeof(MockDeferredCopy) == 32 && offsetof(MockDeferredCopy, dst) == 0 &&
                   offsetof(MockDeferredCopy, src) == 8 &&
                   offsetof(MockDeferredCopy, nbytes) == 16 &&
                   offsetof(MockDeferredCopy, stream) == 24,
               "CU handle / deferred-copy layouts must match mock_libcuda_drv_fs.aln");
_Static_assert(sizeof(MockGraphNode) == 520 && offsetof(MockGraphNode, kind) == 0 &&
                   offsetof(MockGraphNode, nparam) == 40 &&
                   offsetof(MockGraphNode, params) == 48 &&
                   offsetof(MockGraphNode, dst) == 304 &&
                   offsetof(MockGraphNode, src) == 312 &&
                   offsetof(MockGraphNode, host_src) == 320 &&
                   offsetof(MockGraphNode, nbytes) == 328 &&
                   offsetof(MockGraphNode, memset_val) == 336 &&
                   offsetof(MockGraphNode, memset_elem) == 340 &&
                   offsetof(MockGraphNode, memset_n) == 344 &&
                   offsetof(MockGraphNode, host_fn) == 352 &&
                   offsetof(MockGraphNode, host_ctx) == 360,
               "MockGraphNode layout must match mock_libcuda_drv_fs.aln");
_Static_assert(CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK == 8 &&
                   CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR == 75 &&
                   CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR == 76 &&
                   CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN == 97 &&
                   CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES == 1 &&
                   CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES == 8 &&
                   CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT == 9 &&
                   CU_STREAM_CAPTURE_MODE_GLOBAL == 0 && CU_STREAM_CAPTURE_MODE_RELAXED == 2,
               "CUDA enum constants must match mock_libcuda_drv_fs.aln");

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC visibility push(hidden)
#endif
extern int32_t mock_cu_fs_ptx_has_entry(const char *image, const char *name);
extern int32_t mock_cu_fs_env_is_one(const char *s);
extern int32_t mock_cu_fs_env_nonzero(const char *s);
extern int64_t mock_cu_fs_parse_i64(const char *s, int64_t def_val);
extern int32_t mock_cu_fs_num_gpus(const char *env);
extern int32_t mock_cu_fs_fail_nth(const char *env_val, int64_t *counter);
extern int32_t mock_cu_fs_format_event_log(const char *kind, int32_t id, char *buf, int32_t cap);
extern int32_t mock_cu_fs_format_call_log(const char *name, char *buf, int32_t cap);
extern int32_t mock_cu_fs_device_get(int32_t *out_dev, int32_t ordinal, int32_t ngpus);
extern int32_t mock_cu_fs_device_get_name(char *name, int32_t len, int32_t dev, int32_t ngpus);
extern int32_t mock_cu_fs_device_get_attr(int32_t *pi, int32_t attrib, int32_t dev, int32_t ngpus, const char **envs);
extern int32_t mock_cu_fs_ctx_retain(void *ctx, void **pctx, int32_t dev);
extern int32_t mock_cu_fs_ctx_release(void *ctx);
extern void *mock_cu_fs_func_find(void *head, const char *name);
extern void mock_cu_fs_func_init(void *f, const char *name, void *next);
extern int32_t mock_cu_fs_func_get_attr(int32_t *pi, int32_t attrib, const void *hfunc, const char *env_static_smem, const char *env_maj);
extern int32_t mock_cu_fs_func_set_attr(void *hfunc, int32_t attrib, int32_t value, const char *env_maj);
extern int32_t mock_cu_fs_memcpy_sync_check(uint64_t dst, uint64_t src, uint64_t nbytes, int32_t flags, int32_t *cap_inv);
extern int32_t mock_cu_fs_memset_sync_check(uint64_t dst, uint64_t count, int32_t flags, int32_t *cap_inv);
extern int32_t mock_cu_fs_bcopy_validate(void **kp, int32_t enabled, int32_t capturing, int32_t fault_env, int32_t *ctx_fault);
extern void mock_cu_fs_defer_orphan(void *arr, uint64_t len, void *stream);
extern int32_t mock_cu_fs_tensor_map_encode(void *tmap, uint32_t rank, void *gaddr, const uint64_t *gdim, const uint32_t *bdim, const uint32_t *estrides);
extern int32_t mock_cu_fs_mem_get_info(size_t *free_out, size_t *total_out, const char *env_vf);
extern int32_t mock_cu_fs_stream_valid(const void *s);
extern int32_t mock_cu_fs_launch_validate(const void *func, const void *stream, uint32_t smem);
extern int32_t mock_cu_fs_exchange_capture_mode(int32_t *mode, int32_t *thread_mode);
extern int32_t mock_cu_fs_begin_capture_validate(const void *stream, int32_t mode, const void *cap_graph);
extern int32_t mock_cu_fs_end_capture_check(const void *stream, void **ph_graph, const void *cap_graph, const void *cap_stream, const char *stuck_env);
extern int32_t mock_cu_fs_capture_status(const void *stream, const void *cap_graph, const void *cap_stream, int32_t flags, int32_t *out_st);
extern int32_t mock_cu_fs_graph_abort_end(const void *nodes, uint64_t len, const char *abort_env, int64_t *launches, size_t *out_end);
extern int32_t mock_cu_fs_validate_event_stream(const void *ev, const void *stream);
extern int32_t mock_cu_fs_query_event(const void *ev, int32_t fail_sync, int32_t ctx_fault, int32_t not_ready);
extern int32_t mock_cu_fs_event_elapsed_ms(float *out_ms, const void *h_start, const void *h_end);
extern void mock_cu_fs_node_init_memcpy(void *node, int32_t kind, uint64_t dst, uint64_t src, uint64_t nbytes);
extern void mock_cu_fs_node_init_memset(void *node, uint64_t dst, uint32_t val, uint32_t elem, uint64_t cnt);
extern void mock_cu_fs_node_init_host(void *node, void *fn, const void *ctx, uint64_t len);
extern void mock_cu_fs_snapshot_params(void *node, const char *name, void **kp);
extern int64_t mock_cu_fs_kernel_dispatch_plan(const char *name, const uint64_t *params, uint32_t gx, uint32_t gz);
extern void mock_cu_fs_dispatch_kernel(const char *name, const uint64_t *params, int64_t gx, int64_t gz, void *scratch);
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC visibility pop
#endif

static struct CUctx_st g_primary_ctx = {0, 0};
static CUstream g_stream;
static CUstream g_capture_stream;
static struct CUgraph_st *g_capture;
static int g_capture_mode;
static int g_capture_invalid;
/* The calling thread's capture interaction mode (cuThreadExchangeStreamCaptureMode). The mock
 * serves one thread, so a single global stands in for the thread-local value. */
static int g_thread_capture_mode = CU_STREAM_CAPTURE_MODE_GLOBAL;
/* CR3-W1: sticky device fault (an illegal address in a kernel): every later synchronization
 * fails, like a real faulted context. */
static int g_mock_ctx_fault;
static MockDeferredCopy *g_deferred_copies;
static size_t g_deferred_len;
static size_t g_deferred_cap;

static int mock_fault(const char *name) {
    return mock_cu_fs_env_is_one(getenv(name));
}

static int mock_capturing(CUstream s) {
    return g_capture != NULL && s != NULL && s == g_capture_stream;
}

/* Fails a call that conflicts with the active capture and invalidates it. */
static CUresult mock_capture_violation(CUresult code) {
    if (g_capture) g_capture_invalid = 1;
    return code;
}

/* Legacy-stream work is invalid while a blocking (non-NON_BLOCKING) stream captures. */
static int mock_legacy_conflict(void) {
    return g_capture != NULL && g_capture_stream != NULL &&
           (g_capture_stream->flags & MOCK_STREAM_NON_BLOCKING) == 0;
}

/* A potentially unsafe call is allowed mid-capture only when the capture or the calling
 * thread's interaction mode is relaxed. */
static int mock_unsafe_call_conflict(void) {
    return g_capture != NULL && g_capture_mode != CU_STREAM_CAPTURE_MODE_RELAXED &&
           g_thread_capture_mode != CU_STREAM_CAPTURE_MODE_RELAXED;
}

static int32_t mock_sync_flags(int fail) {
    return (mock_legacy_conflict() ? 1 : 0) | (fail ? 2 : 0) | (g_capture ? 4 : 0);
}

static void mock_log_call(const char *name) {
    const char *p = getenv("ALIEN_ML_MOCK_CUDA_LOG");
    if (!p || p[0] == '\0') return;
    int fd = open(p, O_WRONLY | O_CREAT | O_APPEND | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (fd < 0) return;
    char buf[128];
    int32_t n = mock_cu_fs_format_call_log(name, buf, (int32_t)sizeof(buf));
    if (n > 0) {
        ssize_t wr = write(fd, buf, (size_t)n);
        (void)wr;
    }
    close(fd);
}

static void mock_log_event(const char *kind, int id) {
    const char *p = getenv("ALIEN_ML_MOCK_CUDA_EVENT_LOG");
    if (!p || p[0] == '\0') return;
    int fd = open(p, O_WRONLY | O_CREAT | O_APPEND, 0600);
    if (fd < 0) return;
    char buf[64];
    int32_t n = mock_cu_fs_format_event_log(kind, id, buf, (int32_t)sizeof(buf));
    if (n > 0) {
        ssize_t wr = write(fd, buf, (size_t)n);
        (void)wr;
    }
    close(fd);
}

/* Lock-free hardware CAS reservation for alien_pr_tbe_assign stays at the C11 atomic boundary
 * so concurrent multi-stream launches never lose reservations on full signed 64-bit counters. */
static void mock_exec_pr_tbe_assign_atomic(const MockGraphNode *n) {
    const int64_t *keys = (const int64_t *)(uintptr_t)n->params[0];
    int64_t *vals = (int64_t *)(uintptr_t)n->params[1];
    int64_t *rows = (int64_t *)(uintptr_t)n->params[2];
    int64_t *cnt = (int64_t *)(uintptr_t)n->params[3];
    int64_t cap = 0, rows_cap = 0;
    memcpy(&cap, &n->params[4], sizeof(cap));
    memcpy(&rows_cap, &n->params[5], sizeof(rows_cap));
    int64_t *claim = (int64_t *)(uintptr_t)n->params[6];
    if (!keys || !vals || !rows || !cnt) return;
    for (int64_t h = 0; h < cap; ++h) {
        if (keys[h] == -1) continue;
        if (claim) __atomic_add_fetch(claim, 1, __ATOMIC_RELAXED);
        int64_t slot = -1, old = __atomic_load_n(cnt, __ATOMIC_RELAXED);
        while (old < rows_cap) {
            if (__atomic_compare_exchange_n(cnt, &old, old + 1, 0, __ATOMIC_RELAXED,
                                            __ATOMIC_RELAXED)) {
                slot = old;
                break;
            }
        }
        vals[h] = slot;
        if (slot >= 0) rows[slot] = keys[h];
    }
}

static void mock_dispatch_kernel(struct CUfunc_st *func, const MockGraphNode *n) {
    if (!func) return;
    int64_t plan = mock_cu_fs_kernel_dispatch_plan(func->name, n->params, n->gx, n->gz);
    if (plan == -2) {
        mock_exec_pr_tbe_assign_atomic(n);
        return;
    }
    if (plan < 0) return;
    uint64_t sbuf[8] = {0};
    void *scratch = (plan > (int64_t)sizeof(sbuf)) ? malloc((size_t)plan) : (void *)sbuf;
    if (!scratch) return;
    mock_cu_fs_dispatch_kernel(func->name, n->params, (int64_t)n->gx, (int64_t)n->gz, scratch);
    if (scratch != (void *)sbuf) free(scratch);
}

/* Native C bulk memset keeps SIMD fill throughput and ASan 1-byte overrun detection intact. */
static void mock_memset_exec(CUdeviceptr dst, unsigned int val, unsigned int elem, size_t cnt) {
    if (cnt == 0 || dst == 0) return;
    if (elem == 1u) {
        memset((void *)(uintptr_t)dst, (int)(val & 0xFFu), cnt);
    } else if (elem == 2u) {
        uint16_t *p = (uint16_t *)(uintptr_t)dst;
        for (size_t i = 0; i < cnt; ++i) p[i] = (uint16_t)val;
    } else {
        uint32_t *p = (uint32_t *)(uintptr_t)dst;
        for (size_t i = 0; i < cnt; ++i) p[i] = (uint32_t)val;
    }
}

/* Records n into the active capture. ALIEN_ML_MOCK_CUDA_FAIL_CAPTURE_NODE=1 makes every
 * recording fail and invalidate the capture (a node the driver cannot record), so a captured
 * op fails after it has allocated its output. */
static CUresult mock_record(const MockGraphNode *n) {
    if (g_capture_invalid) return CUDA_ERROR_STREAM_CAPTURE_INVALIDATED;
    if (mock_fault("ALIEN_ML_MOCK_CUDA_FAIL_CAPTURE_NODE")) {
        return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    }
    if (g_capture->len == g_capture->cap) {
        size_t ncap = g_capture->cap ? g_capture->cap * 2 : 16;
        MockGraphNode *nn = (MockGraphNode *)realloc(g_capture->nodes, ncap * sizeof(*nn));
        if (!nn) return mock_capture_violation(CUDA_ERROR_OUT_OF_MEMORY);
        g_capture->nodes = nn;
        g_capture->cap = ncap;
    }
    g_capture->nodes[g_capture->len++] = *n;
    return CUDA_SUCCESS;
}

static CUresult mock_memset_async(CUdeviceptr dst, unsigned int val, unsigned int elem,
                                  size_t cnt, CUstream stream) {
    if (!mock_cu_fs_stream_valid(stream)) return CUDA_ERROR_INVALID_VALUE;
    if (cnt == 0) return CUDA_SUCCESS;
    if (dst == 0) return CUDA_ERROR_INVALID_VALUE;
    if (mock_capturing(stream)) {
        MockGraphNode n;
        mock_cu_fs_node_init_memset(&n, dst, val, elem, cnt);
        return mock_record(&n);
    }
    mock_memset_exec(dst, val, elem, cnt);
    return CUDA_SUCCESS;
}

/* Runs host work in stream order: recorded as a MOCK_NODE_HOST while the stream captures. */
static CUresult mock_enqueue_host(CUstream s, MockHostFn fn, const void *ctx, size_t len) {
    if (!mock_cu_fs_stream_valid(s) || !fn || len > MOCK_HOST_CTX_MAX) {
        return CUDA_ERROR_INVALID_VALUE;
    }
    if (mock_capturing(s)) {
        MockGraphNode n;
        mock_cu_fs_node_init_host(&n, (void *)(uintptr_t)fn, ctx, len);
        return mock_record(&n);
    }
    fn(ctx);
    return CUDA_SUCCESS;
}

static void mock_replay_node(const MockGraphNode *n) {
    switch (n->kind) {
        case MOCK_NODE_LAUNCH:
            mock_dispatch_kernel(n->func, n);
            break;
        case MOCK_NODE_MEMCPY_D2D:
            if (n->dst && n->src && n->nbytes > 0) {
                memmove((void *)(uintptr_t)n->dst, (const void *)(uintptr_t)n->src, n->nbytes);
            }
            break;
        case MOCK_NODE_MEMCPY_H2D:
            if (n->dst && n->host_src && n->nbytes > 0) {
                memcpy((void *)(uintptr_t)n->dst, n->host_src, n->nbytes);
            }
            break;
        case MOCK_NODE_MEMSET:
            mock_memset_exec(n->dst, n->memset_val, n->memset_elem, n->memset_n);
            break;
        case MOCK_NODE_HOST:
            if (n->host_fn) n->host_fn(n->host_ctx);
            break;
        default:
            break;
    }
}

static CUresult mock_defer_copy_push(void *dst, const void *src, size_t nbytes, CUstream stream) {
    if (g_deferred_len == g_deferred_cap) {
        size_t ncap = g_deferred_cap ? g_deferred_cap * 2u : 16u;
        MockDeferredCopy *nb = (MockDeferredCopy *)realloc(g_deferred_copies, ncap * sizeof(*nb));
        if (!nb) return CUDA_ERROR_OUT_OF_MEMORY;
        g_deferred_copies = nb;
        g_deferred_cap = ncap;
    }
    g_deferred_copies[g_deferred_len++] = (MockDeferredCopy){dst, src, nbytes, stream};
    return CUDA_SUCCESS;
}

static void mock_defer_copy_flush(CUstream stream) {
    if (g_deferred_len == 0) return;
    size_t keep = 0;
    for (size_t i = 0; i < g_deferred_len; ++i) {
        if (stream == NULL || g_deferred_copies[i].stream == stream) {
            memcpy(g_deferred_copies[i].dst, g_deferred_copies[i].src, g_deferred_copies[i].nbytes);
        } else {
            g_deferred_copies[keep++] = g_deferred_copies[i];
        }
    }
    g_deferred_len = keep;
    if (g_deferred_len == 0 && g_deferred_copies != NULL) {
        free(g_deferred_copies);
        g_deferred_copies = NULL;
        g_deferred_cap = 0;
    }
}

__attribute__((destructor)) static void mock_defer_copy_atexit_flush(void) {
    mock_defer_copy_flush(NULL);
}

/* CR3-W1: opt-in emulation of alien_plan_batch_copy (ALIEN_ML_MOCK_CUDA_BCOPY=1) so the daemon's
 * batched replay copies run on the mock: params[0] is the by-value {dst, src, nbytes} table,
 * params[1] the u32 entry count. A null address, or ALIEN_ML_MOCK_CUDA_BCOPY_FAULT=1, faults the
 * context instead of copying. Returns 0 when the emulation is off or the stream captures. */
static int mock_bcopy_launch(CUstream s, void **kp) {
    int32_t m = mock_cu_fs_bcopy_validate(kp, mock_fault("ALIEN_ML_MOCK_CUDA_BCOPY"),
                                          mock_capturing(s),
                                          mock_fault("ALIEN_ML_MOCK_CUDA_BCOPY_FAULT"),
                                          &g_mock_ctx_fault);
    if (m == -2) return 0;
    if (m < 0) return 1;
    const unsigned char *tab = (const unsigned char *)kp[0];
    for (int32_t i = 0; i < m; ++i) {
        uint64_t e[3];
        memcpy(e, tab + (size_t)i * sizeof(e), sizeof(e));
        if (e[2] == 0) continue;
        if (e[0] == 0 || e[1] == 0) {
            g_mock_ctx_fault = 1;
            return 1;
        }
        memmove((void *)(uintptr_t)e[0], (const void *)(uintptr_t)e[1], (size_t)e[2]);
    }
    return 1;
}

CUresult cuInit(unsigned int Flags) {
    (void)Flags;
    mock_log_call("cuInit");
    return CUDA_SUCCESS;
}

CUresult cuDeviceGetCount(int *count) {
    mock_log_call("cuDeviceGetCount");
    if (!count) return CUDA_ERROR_INVALID_VALUE;
    *count = mock_cu_fs_num_gpus(getenv("ALIEN_ML_MOCK_NUM_GPUS"));
    return CUDA_SUCCESS;
}

CUresult cuDeviceGet(CUdevice *d, int ord) {
    mock_log_call("cuDeviceGet");
    return (CUresult)mock_cu_fs_device_get(d, ord,
                                           mock_cu_fs_num_gpus(getenv("ALIEN_ML_MOCK_NUM_GPUS")));
}

CUresult cuCtxGetDevice(CUdevice *d) {
    mock_log_call("cuCtxGetDevice");
    if (!d) return CUDA_ERROR_INVALID_VALUE;
    *d = g_primary_ctx.dev;
    return CUDA_SUCCESS;
}

CUresult cuDeviceGetName(char *name, int len, CUdevice dev) {
    mock_log_call("cuDeviceGetName");
    return (CUresult)mock_cu_fs_device_get_name(
        name, len, dev, mock_cu_fs_num_gpus(getenv("ALIEN_ML_MOCK_NUM_GPUS")));
}

CUresult cuDeviceGetAttribute(int *pi, int attrib, CUdevice dev) {
    mock_log_call("cuDeviceGetAttribute");
    const char *envs[3] = {
        getenv("ALIEN_ML_MOCK_CC_MAJOR"),
        getenv("ALIEN_ML_MOCK_CC_MINOR"),
        getenv("ALIEN_ML_MOCK_SM_COUNT"),
    };
    return (CUresult)mock_cu_fs_device_get_attr(
        pi, attrib, dev, mock_cu_fs_num_gpus(getenv("ALIEN_ML_MOCK_NUM_GPUS")), envs);
}

CUresult cuDevicePrimaryCtxRetain(CUcontext *pctx, CUdevice dev) {
    mock_log_call("cuDevicePrimaryCtxRetain");
    return (CUresult)mock_cu_fs_ctx_retain(&g_primary_ctx, (void **)pctx, dev);
}

CUresult cuCtxSetCurrent(CUcontext ctx) {
    (void)ctx;
    mock_log_call("cuCtxSetCurrent");
    return CUDA_SUCCESS;
}

CUresult cuDevicePrimaryCtxRelease(CUdevice dev) {
    (void)dev;
    mock_log_call("cuDevicePrimaryCtxRelease");
    return (CUresult)mock_cu_fs_ctx_release(&g_primary_ctx);
}

CUresult cuDevicePrimaryCtxRelease_v2(CUdevice dev) {
    return cuDevicePrimaryCtxRelease(dev);
}

CUresult cuMemAlloc_v2(CUdeviceptr *dptr, size_t bytesize) {
    mock_log_call("cuMemAlloc_v2");
    if (!dptr) return CUDA_ERROR_INVALID_VALUE;
    /* Outside relaxed mode the driver forbids cuMemAlloc_v2 during stream capture;
     * enforce the same rule so a missed pool pre-warm is caught at test time. */
    if (mock_unsafe_call_conflict()) {
        return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    }
    static int64_t alloc_nth = 0;
    if (mock_cu_fs_fail_nth(getenv("ALIEN_ML_MOCK_CUDA_FAIL_ALLOC_NTH"), &alloc_nth)) {
        return CUDA_ERROR_OUT_OF_MEMORY;
    }
    size_t sz = bytesize ? bytesize : 1;
    if (mock_fault("ALIEN_ML_MOCK_CUDA_LIMIT_ALLOC") && sz > 256) {
        return CUDA_ERROR_OUT_OF_MEMORY;
    }
    void *p = malloc(sz);
    if (!p) return CUDA_ERROR_OUT_OF_MEMORY;
    *dptr = (CUdeviceptr)(uintptr_t)p;
    return CUDA_SUCCESS;
}

CUresult cuMemFree_v2(CUdeviceptr dptr) {
    mock_log_call("cuMemFree_v2");
    /* cuMemFree_v2 may synchronize, which a capture forbids. */
    if (g_capture) return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    if (dptr != 0) free((void *)(uintptr_t)dptr);
    return CUDA_SUCCESS;
}

CUresult cuMemcpyHtoD_v2(CUdeviceptr dst, const void *src, size_t n) {
    mock_log_call("cuMemcpyHtoD_v2");
    int32_t rc = mock_cu_fs_memcpy_sync_check(dst, (uintptr_t)src, n, mock_sync_flags(0),
                                              &g_capture_invalid);
    if (rc >= 0) return (CUresult)rc;
    memcpy((void *)(uintptr_t)dst, src, n);
    return CUDA_SUCCESS;
}

CUresult cuMemcpyDtoH_v2(void *dst, CUdeviceptr src, size_t n) {
    mock_log_call("cuMemcpyDtoH_v2");
    int32_t rc = mock_cu_fs_memcpy_sync_check(
        (uintptr_t)dst, src, n, mock_sync_flags(mock_fault("ALIEN_ML_MOCK_CUDA_FAIL_DTOH")),
        &g_capture_invalid);
    if (rc >= 0) return (CUresult)rc;
    memcpy(dst, (const void *)(uintptr_t)src, n);
    return CUDA_SUCCESS;
}

CUresult cuMemsetD8_v2(CUdeviceptr dst, unsigned char uc, size_t n) {
    mock_log_call("cuMemsetD8_v2");
    int32_t rc = mock_cu_fs_memset_sync_check(dst, n, mock_sync_flags(0), &g_capture_invalid);
    if (rc >= 0) return (CUresult)rc;
    mock_memset_exec(dst, uc, 1u, n);
    return CUDA_SUCCESS;
}

CUresult cuMemsetD16_v2(CUdeviceptr dst, unsigned short us, size_t n) {
    mock_log_call("cuMemsetD16_v2");
    int32_t rc = mock_cu_fs_memset_sync_check(dst, n, mock_sync_flags(0), &g_capture_invalid);
    if (rc >= 0) return (CUresult)rc;
    mock_memset_exec(dst, us, 2u, n);
    return CUDA_SUCCESS;
}

CUresult cuMemsetD32_v2(CUdeviceptr dst, unsigned int ui, size_t n) {
    mock_log_call("cuMemsetD32_v2");
    int32_t rc = mock_cu_fs_memset_sync_check(dst, n, mock_sync_flags(0), &g_capture_invalid);
    if (rc >= 0) return (CUresult)rc;
    mock_memset_exec(dst, ui, 4u, n);
    return CUDA_SUCCESS;
}

CUresult cuMemsetD8Async(CUdeviceptr dst, unsigned char uc, size_t n, CUstream s) {
    mock_log_call("cuMemsetD8Async");
    return mock_memset_async(dst, uc, 1u, n, s);
}

CUresult cuMemsetD16Async(CUdeviceptr dst, unsigned short us, size_t n, CUstream s) {
    mock_log_call("cuMemsetD16Async");
    return mock_memset_async(dst, us, 2u, n, s);
}

CUresult cuMemsetD32Async(CUdeviceptr dst, unsigned int ui, size_t n, CUstream s) {
    mock_log_call("cuMemsetD32Async");
    if (mock_fault("ALIEN_ML_MOCK_CUDA_TRACE")) {
        char b[128];
        snprintf(b, sizeof(b), "memset.d32 %llu %u %zu", (unsigned long long)dst, ui, n);
        mock_log_call(b);
    }
    return mock_memset_async(dst, ui, 4u, n, s);
}

/* Test hooks: -DALIEN_ML_MOCK_OMIT_DTOD / -DALIEN_ML_MOCK_OMIT_DTOD_ASYNC drop these optional
 * driver exports so tests can cover the daemon's fallbacks for drivers that lack them. */
#ifndef ALIEN_ML_MOCK_OMIT_DTOD
CUresult cuMemcpyDtoD_v2(CUdeviceptr dst, CUdeviceptr src, size_t n) {
    mock_log_call("cuMemcpyDtoD_v2");
    int32_t rc = mock_cu_fs_memcpy_sync_check(dst, src, n, mock_sync_flags(0), &g_capture_invalid);
    if (rc >= 0) return (CUresult)rc;
    memmove((void *)(uintptr_t)dst, (const void *)(uintptr_t)src, n);
    return CUDA_SUCCESS;
}
#endif

#ifndef ALIEN_ML_MOCK_OMIT_DTOD_ASYNC
CUresult cuMemcpyDtoDAsync_v2(CUdeviceptr dst, CUdeviceptr src, size_t n, CUstream s) {
    mock_log_call("cuMemcpyDtoDAsync_v2");
    if (!mock_cu_fs_stream_valid(s) || mock_fault("ALIEN_ML_MOCK_CUDA_FAIL_DTOD_ASYNC")) {
        return CUDA_ERROR_INVALID_VALUE;
    }
    if (n == 0) return CUDA_SUCCESS;
    if (dst == 0 || src == 0) return CUDA_ERROR_INVALID_VALUE;
    if (mock_capturing(s)) {
        MockGraphNode node;
        mock_cu_fs_node_init_memcpy(&node, MOCK_NODE_MEMCPY_D2D, dst, src, n);
        return mock_record(&node);
    }
    memmove((void *)(uintptr_t)dst, (const void *)(uintptr_t)src, n);
    return CUDA_SUCCESS;
}
#endif

CUresult cuMemcpyHtoDAsync_v2(CUdeviceptr dst, const void *src, size_t n, CUstream s) {
    mock_log_call("cuMemcpyHtoDAsync_v2");
    if (n == 0) return CUDA_SUCCESS;
    if (dst == 0 || !src) return CUDA_ERROR_INVALID_VALUE;
    if (mock_capturing(s)) {
        /* A captured HtoD node re-reads srcHost on every replay. */
        MockGraphNode node;
        mock_cu_fs_node_init_memcpy(&node, MOCK_NODE_MEMCPY_H2D, dst, (uintptr_t)src, n);
        return mock_record(&node);
    }
    if (mock_cu_fs_env_nonzero(getenv("ALIEN_ML_MOCK_CUDA_DEFER_ASYNC_DMA"))) {
        return mock_defer_copy_push((void *)(uintptr_t)dst, src, n, s);
    }
    memcpy((void *)(uintptr_t)dst, src, n);
    return CUDA_SUCCESS;
}

CUresult cuMemcpyDtoHAsync_v2(void *dst, CUdeviceptr src, size_t n, CUstream s) {
    mock_log_call("cuMemcpyDtoHAsync_v2");
    if (mock_capturing(s)) return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    if (n == 0) return CUDA_SUCCESS;
    if (!dst || src == 0) return CUDA_ERROR_INVALID_VALUE;
    if (mock_cu_fs_env_nonzero(getenv("ALIEN_ML_MOCK_CUDA_DEFER_ASYNC_DMA"))) {
        return mock_defer_copy_push(dst, (const void *)(uintptr_t)src, n, s);
    }
    memcpy(dst, (const void *)(uintptr_t)src, n);
    return CUDA_SUCCESS;
}

CUresult cuModuleLoadDataEx(CUmodule *module, const void *image, unsigned int numOptions,
                            CUjit_option *options, void **optionValues) {
    (void)numOptions;
    (void)options;
    (void)optionValues;
    mock_log_call("cuModuleLoadDataEx");
    if (!module || !image) return CUDA_ERROR_INVALID_VALUE;
    /* Outside relaxed mode the driver forbids cuModuleLoadDataEx during stream capture;
     * enforce the same rule so a missing pre-capture ensure_mod call is caught at test time. */
    if (mock_unsafe_call_conflict()) {
        return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    }
    struct CUmod_st *m = (struct CUmod_st *)calloc(1, sizeof(*m));
    if (!m) return CUDA_ERROR_OUT_OF_MEMORY;
    m->image_len = strlen((const char *)image);
    m->image = (char *)malloc(m->image_len + 1);
    if (!m->image) {
        free(m);
        return CUDA_ERROR_OUT_OF_MEMORY;
    }
    memcpy(m->image, image, m->image_len + 1);
    *module = m;
    return CUDA_SUCCESS;
}

CUresult cuModuleGetFunction(CUfunction *hfunc, CUmodule hmod, const char *name) {
    mock_log_call("cuModuleGetFunction");
    if (!hfunc || !hmod || !name) return CUDA_ERROR_INVALID_VALUE;
    /* Shares the daemon's .entry lexer semantics (mock_cu_fs_ptx_has_entry in
     * mock_libcuda_drv_fs.aln) so whitespace, comments and quoted strings
     * have the same meaning when a test resolves a kernel through the mock. */
    if (!hmod->image || !mock_cu_fs_ptx_has_entry(hmod->image, name)) {
        return CUDA_ERROR_NOT_FOUND;
    }
    struct CUfunc_st *existing = (struct CUfunc_st *)mock_cu_fs_func_find(hmod->funcs, name);
    if (existing) {
        *hfunc = existing;
        return CUDA_SUCCESS;
    }
    struct CUfunc_st *f = (struct CUfunc_st *)calloc(1, sizeof(*f));
    if (!f) return CUDA_ERROR_OUT_OF_MEMORY;
    mock_cu_fs_func_init(f, name, hmod->funcs);
    hmod->funcs = f;
    *hfunc = f;
    return CUDA_SUCCESS;
}

CUresult cuFuncGetAttribute(int *pi, int attrib, CUfunction hfunc) {
    mock_log_call("cuFuncGetAttribute");
    return (CUresult)mock_cu_fs_func_get_attr(pi, attrib, hfunc,
                                              getenv("ALIEN_ML_MOCK_STATIC_SMEM"),
                                              getenv("ALIEN_ML_MOCK_CC_MAJOR"));
}

CUresult cuFuncSetAttribute(CUfunction hfunc, int attrib, int value) {
    mock_log_call("cuFuncSetAttribute");
    return (CUresult)mock_cu_fs_func_set_attr(hfunc, attrib, value,
                                              getenv("ALIEN_ML_MOCK_CC_MAJOR"));
}

CUresult cuModuleUnload(CUmodule hmod) {
    mock_log_call("cuModuleUnload");
    if (!hmod) return CUDA_ERROR_INVALID_VALUE;
    for (struct CUfunc_st *cur = hmod->funcs, *next; cur; cur = next) {
        next = cur->next;
        free(cur);
    }
    free(hmod->image);
    free(hmod);
    return CUDA_SUCCESS;
}

CUresult cuLaunchKernel(CUfunction f, unsigned int gx, unsigned int gy, unsigned int gz,
                        unsigned int bx, unsigned int by, unsigned int bz,
                        unsigned int smem, CUstream hStream, void **kp, void **extra) {
    (void)extra;
    mock_log_call("cuLaunchKernel");
    if (f && mock_fault("ALIEN_ML_MOCK_CUDA_TRACE")) mock_log_call(f->name);
    int32_t lv = mock_cu_fs_launch_validate(f, hStream, smem);
    if (lv == 1) return CUDA_ERROR_INVALID_VALUE;
    if (lv == 2 && mock_bcopy_launch(hStream, kp)) {
        return CUDA_SUCCESS;
    }
    MockGraphNode n = {
        .kind = MOCK_NODE_LAUNCH,
        .func = f,
        .gx = gx,
        .gy = gy,
        .gz = gz,
        .bx = bx,
        .by = by,
        .bz = bz,
    };
    mock_cu_fs_snapshot_params(&n, f->name, kp);
    if (mock_capturing(hStream)) return mock_record(&n);
    mock_dispatch_kernel(f, &n);
    return CUDA_SUCCESS;
}

CUresult cuThreadExchangeStreamCaptureMode(CUstreamCaptureMode *mode) {
    mock_log_call("cuThreadExchangeStreamCaptureMode");
    return (CUresult)mock_cu_fs_exchange_capture_mode((int32_t *)mode, &g_thread_capture_mode);
}

CUresult cuStreamBeginCapture_v2(CUstream hStream, CUstreamCaptureMode mode) {
    mock_log_call("cuStreamBeginCapture_v2");
    int32_t rc = mock_cu_fs_begin_capture_validate(hStream, (int32_t)mode, g_capture);
    if (rc != CUDA_SUCCESS) return (CUresult)rc;
    struct CUgraph_st *g = (struct CUgraph_st *)calloc(1, sizeof(*g));
    if (!g) return CUDA_ERROR_OUT_OF_MEMORY;
    g_capture = g;
    g_capture_stream = hStream;
    g_capture_mode = mode;
    g_capture_invalid = 0;
    return CUDA_SUCCESS;
}

CUresult cuStreamEndCapture(CUstream hStream, CUgraph *phGraph) {
    mock_log_call("cuStreamEndCapture");
    int32_t rc = mock_cu_fs_end_capture_check(hStream, (void **)phGraph, g_capture,
                                              g_capture_stream,
                                              getenv("ALIEN_ML_MOCK_CUDA_STUCK_END_RC"));
    if (rc != CUDA_SUCCESS) return (CUresult)rc;
    struct CUgraph_st *g = g_capture;
    int invalid = g_capture_invalid;
    g_capture = NULL;
    g_capture_stream = NULL;
    g_capture_invalid = 0;
    if (invalid) {
        free(g->nodes);
        free(g);
        return CUDA_ERROR_STREAM_CAPTURE_INVALIDATED;
    }
    *phGraph = g;
    return CUDA_SUCCESS;
}

/* Reports CU_STREAM_CAPTURE_STATUS_NONE (0), _ACTIVE (1) or _INVALIDATED (2). */
CUresult cuStreamIsCapturing(CUstream hStream, int *captureStatus) {
    mock_log_call("cuStreamIsCapturing");
    int32_t fl = (g_capture_invalid ? 1 : 0) |
                 (mock_fault("ALIEN_ML_MOCK_CUDA_FAIL_CAP_QUERY") ? 2 : 0) |
                 (g_mock_ctx_fault ? 4 : 0);
    return (CUresult)mock_cu_fs_capture_status(hStream, g_capture, g_capture_stream, fl,
                                               captureStatus);
}

CUresult cuGraphInstantiateWithFlags(CUgraphExec *phExec, CUgraph hGraph,
                                     unsigned long long flags) {
    (void)flags;
    mock_log_call("cuGraphInstantiateWithFlags");
    if (!phExec || !hGraph) return CUDA_ERROR_INVALID_VALUE;
    struct CUgraphExec_st *e = (struct CUgraphExec_st *)calloc(1, sizeof(*e));
    if (!e) return CUDA_ERROR_OUT_OF_MEMORY;
    if (hGraph->len > 0) {
        e->nodes = (MockGraphNode *)malloc(hGraph->len * sizeof(*e->nodes));
        if (!e->nodes) {
            free(e);
            return CUDA_ERROR_OUT_OF_MEMORY;
        }
        memcpy(e->nodes, hGraph->nodes, hGraph->len * sizeof(*e->nodes));
    }
    e->len = hGraph->len;
    *phExec = e;
    return CUDA_SUCCESS;
}

CUresult cuGraphInstantiate(CUgraphExec *phExec, CUgraph hGraph, void *phErrorNode, char *log,
                            size_t bufsz) {
    (void)phErrorNode;
    (void)log;
    (void)bufsz;
    return cuGraphInstantiateWithFlags(phExec, hGraph, 0ULL);
}

CUresult cuGraphLaunch(CUgraphExec hExec, CUstream hStream) {
    mock_log_call("cuGraphLaunch");
    if (!hExec || !mock_cu_fs_stream_valid(hStream)) return CUDA_ERROR_INVALID_VALUE;
    if (g_capture) return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    /* ALIEN_ML_MOCK_CUDA_GRAPH_ABORT_LAUNCH=K makes the K-th launch (1-based) replay every node
     * before the graph's last kernel launch and then fail, like a graph aborted mid-run. */
    static int64_t launches = 0;
    size_t end = hExec->len;
    int32_t aborted = mock_cu_fs_graph_abort_end(
        hExec->nodes, hExec->len, getenv("ALIEN_ML_MOCK_CUDA_GRAPH_ABORT_LAUNCH"), &launches, &end);
    for (size_t i = 0; i < end; ++i) {
        mock_replay_node(&hExec->nodes[i]);
    }
    return aborted ? CUDA_ERROR_INVALID_VALUE : CUDA_SUCCESS;
}

CUresult cuGraphDestroy(CUgraph hGraph) {
    mock_log_call("cuGraphDestroy");
    if (!hGraph) return CUDA_ERROR_INVALID_VALUE;
    free(hGraph->nodes);
    free(hGraph);
    return CUDA_SUCCESS;
}

CUresult cuGraphExecDestroy(CUgraphExec hExec) {
    mock_log_call("cuGraphExecDestroy");
    if (!hExec) return CUDA_ERROR_INVALID_VALUE;
    free(hExec->nodes);
    free(hExec);
    return CUDA_SUCCESS;
}

CUresult cuStreamCreate(CUstream *phStream, unsigned int Flags) {
    mock_log_call("cuStreamCreate");
    if (!phStream) return CUDA_ERROR_INVALID_VALUE;
    if (mock_fault("ALIEN_ML_MOCK_CUDA_FAIL_STREAM_CREATE")) return CUDA_ERROR_OUT_OF_MEMORY;
    struct CUstream_st *s = (struct CUstream_st *)calloc(1, sizeof(*s));
    if (!s) return CUDA_ERROR_OUT_OF_MEMORY;
    s->flags = Flags;
    s->magic = MOCK_STREAM_MAGIC;
    s->enqueue_host = mock_enqueue_host;
    *phStream = s;
    if (!g_stream) g_stream = s;
    return CUDA_SUCCESS;
}

CUresult cuStreamSynchronize(CUstream hStream) {
    mock_log_call("cuStreamSynchronize");
    if ((hStream && !mock_cu_fs_stream_valid(hStream)) ||
        mock_fault("ALIEN_ML_MOCK_CUDA_FAIL_SYNC") || g_mock_ctx_fault) {
        return CUDA_ERROR_INVALID_VALUE;
    }
    /* NULL is the legacy default stream. Mock work completes synchronously, so draining it only
     * needs the capture rule: legacy-stream work is invalid while a blocking stream captures. */
    if (!hStream) {
        if (mock_legacy_conflict()) {
            return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_IMPLICIT);
        }
        mock_defer_copy_flush(NULL);
        return CUDA_SUCCESS;
    }
    /* The driver forbids synchronizing a stream in capture mode, and it invalidates the capture. */
    if (mock_capturing(hStream)) {
        return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    }
    /* ALIEN_ML_MOCK_CUDA_FAIL_SYNC_AFTER=N lets the first N synchronizations succeed and fails
     * every later one (e.g. a batch commit that succeeds followed by a pool-full free that does
     * not). */
    static long syncs_ok = 0;
    const char *after = getenv("ALIEN_ML_MOCK_CUDA_FAIL_SYNC_AFTER");
    if (after && after[0] != '\0') {
        long lim = (long)mock_cu_fs_parse_i64(after, 0);
        long cur = __atomic_load_n(&syncs_ok, __ATOMIC_RELAXED);
        while (cur < lim && !__atomic_compare_exchange_n(&syncs_ok, &cur, cur + 1, 0,
                                                         __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
        }
        if (cur >= lim) return CUDA_ERROR_INVALID_VALUE;
    } else {
        __atomic_add_fetch(&syncs_ok, 1, __ATOMIC_RELAXED);
    }
    mock_defer_copy_flush(hStream);
    return CUDA_SUCCESS;
}

/* Models real CUDA cuStreamDestroy semantics: destroying a stream returns immediately while
 * queued async copies remain pending until a later device-wide sync (NULL stream) or exit.
 * Clearing the stream tag prevents accidental matching against a future recycled CUstream address. */
CUresult cuStreamDestroy_v2(CUstream hStream) {
    mock_log_call("cuStreamDestroy_v2");
    if (!hStream) return CUDA_ERROR_INVALID_VALUE;
    if (g_deferred_len > 0) mock_cu_fs_defer_orphan(g_deferred_copies, g_deferred_len, hStream);
    if (hStream == g_capture_stream && g_capture) {
        /* Destroying a capturing stream abandons (and frees) the partial graph. */
        free(g_capture->nodes);
        free(g_capture);
        g_capture = NULL;
        g_capture_stream = NULL;
        g_capture_invalid = 0;
    }
    if (hStream == g_stream) g_stream = NULL;
    hStream->magic = 0;
    free(hStream);
    return CUDA_SUCCESS;
}

CUresult cuEventCreate(CUevent *phEvent, unsigned int Flags) {
    mock_log_call("cuEventCreate");
    if (!phEvent) return CUDA_ERROR_INVALID_VALUE;
    static int64_t ev_create_nth = 0;
    if (mock_cu_fs_fail_nth(getenv("ALIEN_ML_MOCK_CUDA_FAIL_EVENT_CREATE_NTH"), &ev_create_nth)) {
        return CUDA_ERROR_OUT_OF_MEMORY;
    }
    struct CUevent_st *e = (struct CUevent_st *)calloc(1, sizeof(*e));
    if (!e) return CUDA_ERROR_OUT_OF_MEMORY;
    static int next_ev_id = 0;
    e->id = ++next_ev_id;
    e->flags = Flags;
    mock_log_event("CREATE", e->id);
    *phEvent = e;
    return CUDA_SUCCESS;
}

CUresult cuEventRecord(CUevent hEvent, CUstream hStream) {
    mock_log_call("cuEventRecord");
    if (mock_cu_fs_validate_event_stream(hEvent, hStream) != CUDA_SUCCESS) {
        return CUDA_ERROR_INVALID_VALUE;
    }
    clock_gettime(CLOCK_MONOTONIC, &hEvent->ts);
    hEvent->recorded = 1;
    return CUDA_SUCCESS;
}

CUresult cuEventSynchronize(CUevent hEvent) {
    mock_log_call("cuEventSynchronize");
    return hEvent ? CUDA_SUCCESS : CUDA_ERROR_INVALID_VALUE;
}

CUresult cuEventElapsedTime(float *pMs, CUevent hStart, CUevent hEnd) {
    mock_log_call("cuEventElapsedTime");
    return (CUresult)mock_cu_fs_event_elapsed_ms(pMs, hStart, hEnd);
}

CUresult cuEventDestroy_v2(CUevent hEvent) {
    mock_log_call("cuEventDestroy_v2");
    if (!hEvent) return CUDA_ERROR_INVALID_VALUE;
    mock_log_event("DESTROY", hEvent->id);
    free(hEvent);
    static int64_t ev_destroy_nth = 0;
    if (mock_cu_fs_fail_nth(getenv("ALIEN_ML_MOCK_CUDA_FAIL_EVENT_DESTROY_NTH"), &ev_destroy_nth)) {
        return CUDA_ERROR_INVALID_VALUE;
    }
    return CUDA_SUCCESS;
}

CUresult cuStreamWaitEvent(CUstream hStream, CUevent hEvent, unsigned int Flags) {
    (void)Flags;
    mock_log_call("cuStreamWaitEvent");
    return (CUresult)mock_cu_fs_validate_event_stream(hEvent, hStream);
}

CUresult cuStreamQuery(CUstream hStream) {
    mock_log_call("cuStreamQuery");
    if ((hStream && !mock_cu_fs_stream_valid(hStream)) ||
        mock_fault("ALIEN_ML_MOCK_CUDA_FAIL_SYNC") || g_mock_ctx_fault) {
        return CUDA_ERROR_INVALID_VALUE;
    }
    const char *busy = getenv("ALIEN_ML_MOCK_CUDA_BUSY_FILE");
    if (busy && busy[0] && hStream && access(busy, F_OK) == 0) {
        return (CUresult)600;
    }
    return CUDA_SUCCESS;
}

CUresult cuEventQuery(CUevent hEvent) {
    mock_log_call("cuEventQuery");
    return (CUresult)mock_cu_fs_query_event(hEvent, mock_fault("ALIEN_ML_MOCK_CUDA_FAIL_SYNC"),
                                            g_mock_ctx_fault,
                                            mock_fault("ALIEN_ML_MOCK_CUDA_EVENT_NOT_READY"));
}

CUresult cuTensorMapEncodeTiled(void *tmap, int dt, uint32_t rank, void *gaddr,
                                const uint64_t *gdim, const uint64_t *gstr, const uint32_t *bdim,
                                const uint32_t *estr, int interleave, int swizzle, int l2,
                                int oob) {
    (void)dt;
    (void)gstr;
    (void)interleave;
    (void)swizzle;
    (void)l2;
    (void)oob;
    mock_log_call("cuTensorMapEncodeTiled");
    CUresult rc = (CUresult)mock_cu_fs_tensor_map_encode(tmap, rank, gaddr, gdim, bdim, estr);
    if (rc != CUDA_SUCCESS) return rc;
    memset(tmap, 0, 128);
    return CUDA_SUCCESS;
}

CUresult cuMemGetInfo_v2(size_t *free_out, size_t *total_out) {
    mock_log_call("cuMemGetInfo_v2");
    return (CUresult)mock_cu_fs_mem_get_info(free_out, total_out,
                                             getenv("ALIEN_ML_MOCK_CUDA_VRAM_FREE"));
}

#ifdef ALIEN_ML_MOCK_WITH_HOST_ALLOC
/* Opt-in page-locked host allocations (malloc-backed), refused mid-capture like cuMemFree_v2. */
CUresult cuMemHostAlloc(void **pp, size_t bytesize, unsigned int Flags) {
    (void)Flags;
    mock_log_call("cuMemHostAlloc");
    if (g_capture) return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    if (!pp) return CUDA_ERROR_INVALID_VALUE;
    *pp = malloc(bytesize ? bytesize : 1);
    return *pp ? CUDA_SUCCESS : CUDA_ERROR_OUT_OF_MEMORY;
}

CUresult cuMemFreeHost(void *p) {
    mock_log_call("cuMemFreeHost");
    if (g_capture) return mock_capture_violation(CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
    free(p);
    return CUDA_SUCCESS;
}
#endif
