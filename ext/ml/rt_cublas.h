#ifndef ALIEN_ML_RT_CUBLAS_H
#define ALIEN_ML_RT_CUBLAS_H

/* Thin cuBLAS C11 dlopen/dlsym & API dispatch shell.
 * Pure-CPU workspace lookup, slot overlap, GEMM / BMM / BMM_EX / classic-GEMM
 * validation, overflow-checked sizing, stride/ld geometry, and dispatch planning
 * live in freestanding Typed Alien-S (ext/ml/kernels/rt_cublas_leaves.aln). */

#include "rt_common.h"
#include <stddef.h>

static bool rt_cublaslt_init(RtState *st, char *errbuf, size_t errsz);
static void rt_lt_warm_graph_workspace(RtState *st);
static CUdeviceptr rt_cublaslt_classic_graph_workspace(RtState *st);
static void rt_cgraph_mark_failed(RtState *st);
static int rt_cublaslt_gemm(RtState *st, const RtSlot *a, const RtSlot *b, RtSlot *c, int m, int n, int k, bool ta,
                            bool tb, int lda, int ldb, int ldc, char *errbuf, size_t errsz);
static void rt_sk_f32_preinit(RtState *st);
static int rt_sk_gemm_f32(RtState *st, CUdeviceptr a, CUdeviceptr b, CUdeviceptr c, int M, int N, int K, bool tb,
                          int lda, int ldb, int ldc, float alpha, float beta, bool defer_m2_8_nt,
                          char *errcode, char *errbuf, size_t errsz);

/* Pinned flat layouts matching CbSlot / CbArgs / CbPlan / CbWsEntry in rt_cublas_leaves.aln. */
typedef struct {
    int64_t dev_ptr, numel, nbytes, dtype, is_cuda, slot_id;
} RtCbSlotDesc;
typedef struct {
    int64_t op, batch, m, n, k, ta, tb, tf32, is_mock, has_ex, alpha_u32, aux;
} RtCbArgsDesc;
typedef struct {
    int64_t err_code, action, zero_bytes, op_a, op_b, lda, ldb, ldc;
    int64_t stride_a, stride_b, stride_c, dt_ab, dt_c, classic_kind, route_flags;
} RtCbPlanDesc;

_Static_assert(sizeof(RtCbSlotDesc) == 48 && offsetof(RtCbSlotDesc, dtype) == 24 &&
                   offsetof(RtCbSlotDesc, slot_id) == 40,
               "RtCbSlotDesc must match CbSlot");
_Static_assert(sizeof(RtCbArgsDesc) == 96 && offsetof(RtCbArgsDesc, alpha_u32) == 80, "RtCbArgsDesc must match CbArgs");
_Static_assert(sizeof(RtCbPlanDesc) == 120 && offsetof(RtCbPlanDesc, stride_a) == 64 &&
                   offsetof(RtCbPlanDesc, route_flags) == 112,
               "RtCbPlanDesc must match CbPlan");
_Static_assert(sizeof(((CublasApi *)0)->ws[0]) == 16 &&
                   offsetof(CublasApi, ws[0].ptr) - offsetof(CublasApi, ws[0].stream) == 8,
               "CublasApi.ws entry must match CbWsEntry");

#ifndef ALIEN_ML_HAVE_W8A_CUBLAS_LEAVES
#error "ext/ml/rt_cublas.h requires Wave 8A freestanding Alien-S leaves (-DALIEN_ML_HAVE_W8A_CUBLAS_LEAVES and rt_w8a_cublas_leaves_{a,b,c}.o)"
#endif
#ifndef ALIEN_ML_HAVE_W3B_LEAVES
#error "ext/ml/rt_cublas.h requires -DALIEN_ML_HAVE_W3B_LEAVES and ext/ml/kernels/rt_cublas_leaves.o"
#endif

_Static_assert(CUBLAS_COMPUTE_32F == 68 && CUBLAS_COMPUTE_32F_PEDANTIC == 69 && CUBLAS_COMPUTE_32F_FAST_TF32 == 77 &&
                   CUBLAS_GEMM_DEFAULT == -1 && CUBLAS_GEMM_DEFAULT_TENSOR_OP == 99 && CUDA_R_32F == 0,
               "cuBLAS compute/algo enums must match w8a_cb_bmm_ex_cfg");

extern int64_t w8a_cb_stuck_alloc_bytes(int64_t, int64_t, int64_t);
extern int64_t w8a_cb_stuck_grow_cap(int64_t, int64_t, int64_t);
extern int64_t w8a_cb_init_policy(const uint8_t *, int64_t, const uint8_t *, int64_t, const uint8_t *, int64_t,
                                  const uint8_t *, int64_t, int64_t);
extern int64_t w8a_cb_ws_add(uint8_t *, int64_t, int64_t, int64_t, int64_t, int64_t);
extern int64_t w8a_cb_bmm_ex_cfg(int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t cb_as_stream_ws_find(const uint8_t *, int64_t, int64_t, int64_t);
extern int64_t cb_as_slots_overlap(const uint8_t *, int64_t, const uint8_t *, int64_t);
extern int64_t cb_as_plan_op(const uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);

/* CR11-W8: ALIEN_ML_GEMM_FP32_REDUCTION=1 keeps every bf16 / f16 split-K partial sum in FP32 (cuBLASLt
 * COMPUTE_TYPE reductions, classic cuBLAS without reduced-precision reductions). The default lets both
 * libraries reduce split-K partials in the 16-bit output type, as PyTorch's default cuBLAS settings do. */
static bool rt_gemm_fp32_reduction(void) {
    const char *e = getenv("ALIEN_ML_GEMM_FP32_REDUCTION");
    return e && strcmp(e, "1") == 0;
}

static bool rt_cublas_load_sym(void *h, const char *name, void *dst) {
    void *sym = dlsym(h, name);
    if (!sym) return false;
    memcpy(dst, &sym, sizeof(sym));
    return true;
}

/* Explicit .13 libraries require a CUDA 13+ driver API (version >= 13000). */
static inline bool rt_cublas_driver_supports_v13(RtState *st) {
    if (!st || !st->cu.dl_handle) return false;
    CUresult (*fn)(int *) = NULL;
    int version = 0;
    return rt_cublas_load_sym(st->cu.dl_handle, "cuDriverGetVersion", &fn) && fn(&version) == CUDA_SUCCESS &&
           version >= 13000;
}

/* Process-lifetime deferred owner for handles abandoned while CUDA Graph capture exit was unconfirmed
 * (is_capturing || capture_stuck): cuBLAS/cuBLASLt handles cannot safely be destroyed while capture state
 * is unknown. The first 256 handles live in a zero-allocation static inline chunk; additional handles spill
 * into linked heap chunks rooted at process lifetime (0 Valgrind/LSan lost bytes). On host OOM during
 * overflow growth, increments drop counter and returns false. */
typedef struct RtCublasStuckChunk {
    struct RtCublasStuckChunk *next;
    size_t len;
    size_t cap;
    void *volatile *items;
} RtCublasStuckChunk;

#define RT_CUBLAS_STUCK_INLINE_CAP 256u
static pthread_mutex_t g_cublas_stuck_mu = PTHREAD_MUTEX_INITIALIZER;
static void *volatile g_cublas_stuck_inline_buf[RT_CUBLAS_STUCK_INLINE_CAP];
static RtCublasStuckChunk g_cublas_stuck_inline_chunk = {
    NULL, 0u, RT_CUBLAS_STUCK_INLINE_CAP, g_cublas_stuck_inline_buf
};
static RtCublasStuckChunk *volatile g_cublas_stuck_head = &g_cublas_stuck_inline_chunk;
static RtCublasStuckChunk *volatile g_cublas_stuck_tail = &g_cublas_stuck_inline_chunk;
static size_t g_cublas_stuck_total = 0u;
static size_t g_cublas_stuck_dropped = 0u;
#if !defined(_WIN32)
static pthread_mutex_t g_cublas_dso_pin_mu = PTHREAD_MUTEX_INITIALIZER;
static int g_cublas_stuck_dso_pinned = 0;

/* Pins our DSO in process memory once (without holding g_cublas_stuck_mu across dladdr/dlopen)
 * so a subsequent dlclose() cannot unmap g_cublas_stuck_inline_chunk / g_cublas_stuck_head and
 * there is zero lock-order inversion with the dynamic loader lock. */
static void rt_cublas_pin_self_dso_once(void) {
    if (__atomic_load_n(&g_cublas_stuck_dso_pinned, __ATOMIC_ACQUIRE) != 0) return;
    pthread_mutex_lock(&g_cublas_dso_pin_mu);
    if (__atomic_load_n(&g_cublas_stuck_dso_pinned, __ATOMIC_RELAXED) == 0) {
        void (*fn)(void) = rt_cublas_pin_self_dso_once;
        void *addr = NULL;
        memcpy(&addr, &fn, sizeof(addr));
        Dl_info dli;
        memset(&dli, 0, sizeof(dli));
        if (dladdr(addr, &dli) != 0 && dli.dli_fname && dli.dli_fname[0] && dli.dli_fbase) {
            void *pin = dlopen(dli.dli_fname, RTLD_LAZY | RTLD_NOLOAD | RTLD_NODELETE);
            if (pin) dlclose(pin);
            (void)dlerror();
        }
        __atomic_store_n(&g_cublas_stuck_dso_pinned, 1, __ATOMIC_RELEASE);
    }
    pthread_mutex_unlock(&g_cublas_dso_pin_mu);
}
#endif

_Static_assert(sizeof(RtCublasStuckChunk) == 32 && offsetof(RtCublasStuckChunk, next) == 0 &&
                   offsetof(RtCublasStuckChunk, len) == 8 && offsetof(RtCublasStuckChunk, cap) == 16 &&
                   offsetof(RtCublasStuckChunk, items) == 24,
               "RtCublasStuckChunk ABI layout");

/* Pre-allocates a quarantine chunk outside teardown so poisoned/stuck teardown transfers all
 * parked handles in O(1) with zero malloc/realloc and zero loader pinning. Clean sessions that
 * free the chunk without committing never pin the DSO, so dlclose() unloads cleanly. */
static inline RtCublasStuckChunk *rt_cublas_stuck_chunk_alloc(size_t cap) {
    if (cap == 0u) cap = 1u;
    size_t bytes = (size_t)(uint64_t)w8a_cb_stuck_alloc_bytes((int64_t)cap, (int64_t)sizeof(RtCublasStuckChunk),
                                                              (int64_t)sizeof(void *));
    if (bytes == 0u) return NULL;
    RtCublasStuckChunk *c = (RtCublasStuckChunk *)malloc(bytes);
    if (!c) return NULL;
    c->next = NULL;
    c->len = 0u;
    c->cap = cap;
    c->items = (void *volatile *)(c + 1);
    return c;
}

static inline bool rt_cublas_stuck_chunk_grow(RtCublasStuckChunk **chunkp, size_t need) {
    if (!chunkp) return false;
    if (need == 0u) return true;
    size_t cur_cap = *chunkp ? (*chunkp)->cap : 0u;
    size_t cap = (size_t)(uint64_t)w8a_cb_stuck_grow_cap((int64_t)cur_cap, (int64_t)need, 16);
    if (cap == 0u) return true;
    RtCublasStuckChunk *nc = rt_cublas_stuck_chunk_alloc(cap);
    if (!nc) return false;
    if (*chunkp) {
        RtCublasStuckChunk *old = *chunkp;
        for (size_t i = 0; i < old->len; ++i) nc->items[i] = old->items[i];
        nc->len = old->len;
        free(old);
    }
    *chunkp = nc;
    return true;
}

static inline void rt_cublas_stuck_link_locked(RtCublasStuckChunk *c) {
    c->next = NULL;
    g_cublas_stuck_tail->next = c;
    g_cublas_stuck_tail = c;
    g_cublas_stuck_total += c->len;
}

/* Transfers ownership of a pre-allocated quarantine chunk to process-lifetime storage in O(1),
 * strictly preserving chronological insertion order. Allocation-free and zero loader calls. */
static inline void rt_cublas_stuck_chunk_commit(RtCublasStuckChunk **chunkp) {
    if (!chunkp || !*chunkp) return;
    RtCublasStuckChunk *c = *chunkp;
    *chunkp = NULL;
    if (c->len == 0u) {
        free(c);
        return;
    }
    pthread_mutex_lock(&g_cublas_stuck_mu);
    rt_cublas_stuck_link_locked(c);
    pthread_mutex_unlock(&g_cublas_stuck_mu);
}

#define RT_HAVE_CUBLAS_DEFER_STUCK_HANDLE 1
static bool rt_cublas_defer_stuck_handle(void *h) {
    if (!h) return true;
#if !defined(_WIN32)
    rt_cublas_pin_self_dso_once();
#endif
    bool ok = true;
    pthread_mutex_lock(&g_cublas_stuck_mu);
    RtCublasStuckChunk *tail = g_cublas_stuck_tail;
    if (tail->len < tail->cap) {
        tail->items[tail->len++] = h;
        g_cublas_stuck_total++;
    } else {
        size_t new_cap = (size_t)(uint64_t)w8a_cb_stuck_grow_cap((int64_t)tail->cap, 0, 256);
        RtCublasStuckChunk *nc = rt_cublas_stuck_chunk_alloc(new_cap);
        if (!nc) {
            g_cublas_stuck_dropped++;
            ok = false;
        } else {
            nc->items[0] = h;
            nc->len = 1u;
            rt_cublas_stuck_link_locked(nc);
        }
    }
    pthread_mutex_unlock(&g_cublas_stuck_mu);
    return ok;
}

static inline size_t rt_cublas_stuck_handle_count(void) {
    pthread_mutex_lock(&g_cublas_stuck_mu);
    size_t n = g_cublas_stuck_total;
    pthread_mutex_unlock(&g_cublas_stuck_mu);
    return n;
}

static inline void rt_cublas_pin_dso_if_stuck(void) {
#if !defined(_WIN32)
    if (rt_cublas_stuck_handle_count() > 0u) rt_cublas_pin_self_dso_once();
#endif
}

static inline void *rt_cublas_stuck_handle_at(size_t idx) {
    void *h = NULL;
    pthread_mutex_lock(&g_cublas_stuck_mu);
    RtCublasStuckChunk *c = g_cublas_stuck_head;
    while (c) {
        if (idx < c->len) {
            h = c->items[idx];
            break;
        }
        idx -= c->len;
        c = c->next;
    }
    pthread_mutex_unlock(&g_cublas_stuck_mu);
    return h;
}

static inline size_t rt_cublas_stuck_handle_dropped(void) {
    pthread_mutex_lock(&g_cublas_stuck_mu);
    size_t n = g_cublas_stuck_dropped;
    pthread_mutex_unlock(&g_cublas_stuck_mu);
    return n;
}

static inline void rt_cb_pack_slot(const RtSlot *s, RtCbSlotDesc *d) {
    if (!s) {
        memset(d, 0, sizeof(*d));
        return;
    }
    d->dev_ptr = (int64_t)(uint64_t)s->dev_ptr;
    d->numel = s->numel;
    d->nbytes = (int64_t)(uint64_t)s->nbytes;
    d->dtype = (int64_t)s->dtype;
    d->is_cuda = s->is_cuda ? 1 : 0;
    d->slot_id = (int64_t)(uintptr_t)s;
}

static inline int64_t rt_cb_plan_3(const RtCbArgsDesc *ar, const RtSlot *a, const RtSlot *b, const RtSlot *c,
                                   RtCbPlanDesc *pl) {
    RtCbSlotDesc sl[3];
    rt_cb_pack_slot(a, &sl[0]);
    rt_cb_pack_slot(b, &sl[1]);
    rt_cb_pack_slot(c, &sl[2]);
    memset(pl, 0, sizeof(*pl));
    return cb_as_plan_op((const uint8_t *)ar, (int64_t)sizeof(*ar), (const uint8_t *)sl, (int64_t)sizeof(sl),
                         (uint8_t *)pl, (int64_t)sizeof(*pl));
}

/* Returns the eager workspace needed to restore the handle after recording a graph node. */
static CUdeviceptr rt_cublas_stream_workspace(const CublasApi *cb, CUstream stream) {
    return (CUdeviceptr)(uint64_t)cb_as_stream_ws_find((const uint8_t *)cb->ws, (int64_t)sizeof(cb->ws),
                                                       (int64_t)cb->n_ws, (int64_t)(uintptr_t)stream);
}

/* (Re)attaches stream's persistent 32 MiB workspace (allocating it on first use, outside
 * capture): cublasSetStream resets cuBLAS to its default pool, which allocates lazily, so this
 * runs at handle creation and after every stream switch. If no workspace can be attached the
 * handle keeps cuBLAS's default pool for that stream. */
static void rt_cublas_attach_workspace(RtState *st, CUstream stream) {
    CublasApi *cb = &st->cublas;
    if (!cb->handle || !cb->cublasSetWorkspace_v2) return;
    CUdeviceptr ws = rt_cublas_stream_workspace(cb, stream);
    if (!ws) {
        if (cb->n_ws >= RT_CUBLAS_MAX_WORKSPACES || st->cu.is_capturing || !st->cu.cuMemAlloc_v2) return;
        if (st->cu.cuMemAlloc_v2(&ws, RT_CUBLAS_WORKSPACE_BYTES) != CUDA_SUCCESS) return;
        int64_t next_n = w8a_cb_ws_add((uint8_t *)cb->ws, (int64_t)sizeof(cb->ws), (int64_t)cb->n_ws,
                                       RT_CUBLAS_MAX_WORKSPACES, (int64_t)(uintptr_t)stream, (int64_t)(uint64_t)ws);
        if (next_n < 0) return;
        cb->n_ws = (int)next_n;
    }
    (void)cb->cublasSetWorkspace_v2(cb->handle, (void *)(uintptr_t)ws, RT_CUBLAS_WORKSPACE_BYTES);
}

/* Binds the cuBLAS handle to stream and restores that stream's persistent workspace. */
static cublasStatus_t rt_cublas_set_stream(RtState *st, CUstream stream) {
    cublasStatus_t s = st->cublas.cublasSetStream_v2(st->cublas.handle, stream);
    if (s == CUBLAS_STATUS_SUCCESS) rt_cublas_attach_workspace(st, stream);
    return s;
}

static void rt_cublas_close_library(CublasApi *cb) {
    if (!cb) return;
    if (cb->handle && cb->cublasDestroy_v2) {
        (void)cb->cublasDestroy_v2(cb->handle);
        cb->handle = NULL;
    }
    if (cb->dl_handle) {
        dlclose(cb->dl_handle);
        cb->dl_handle = NULL;
    }
    cb->loaded = false;
}

/* Open and fully configure one cuBLAS library candidate (symbols, handle,
 * stream, and pedantic FP32 math mode); clean up completely on failure. */
static bool rt_cublas_open_library(RtState *st, const char *lib_name, CublasApi *out) {
    memset(out, 0, sizeof(*out));
    void *h = dlopen(lib_name, RTLD_NOW | RTLD_LOCAL);
    if (!h) return false;
    CublasApi cb;
    memset(&cb, 0, sizeof(cb));
    cb.dl_handle = h;
    #define CB_S(f, o) {offsetof(CublasApi, f), #f, o}
    static const struct { size_t off; const char *sym; bool opt; } syms[] = {
        CB_S(cublasCreate_v2, false), CB_S(cublasDestroy_v2, false), CB_S(cublasSetStream_v2, false),
        CB_S(cublasSgemm_v2, false), CB_S(cublasDgemm_v2, false), CB_S(cublasSgemmStridedBatched, false),
        CB_S(cublasDgemmStridedBatched, false), CB_S(cublasSetMathMode, false), CB_S(cublasGemmEx, true),
        CB_S(cublasGemmStridedBatchedEx, true), CB_S(cublasSetWorkspace_v2, true)};
    #undef CB_S
    bool ok = true;
    for (size_t i = 0; i < sizeof(syms) / sizeof(syms[0]); ++i) {
        if (!rt_cublas_load_sym(h, syms[i].sym, (uint8_t *)&cb + syms[i].off) && !syms[i].opt) ok = false;
    }
    if (!ok || cb.cublasCreate_v2(&cb.handle) != CUBLAS_STATUS_SUCCESS || !cb.handle ||
        cb.cublasSetStream_v2(cb.handle, st->cu.stream) != CUBLAS_STATUS_SUCCESS ||
        cb.cublasSetMathMode(cb.handle, CUBLAS_PEDANTIC_MATH) != CUBLAS_STATUS_SUCCESS) {
        rt_cublas_close_library(&cb);
        return false;
    }
    cb.loaded = true;
    *out = cb;
    return true;
}

static bool rt_cublas_init(RtState *st) {
    if (!st) return false;
    memset(&st->cublas, 0, sizeof(st->cublas));
    const char *no_cb = getenv("ALIEN_ML_NO_CUBLAS"), *allow_m = getenv("ALIEN_ML_ALLOW_MOCK");
    const char *mock_cb = getenv("ALIEN_ML_CUBLAS_LIB"), *mock_cu = getenv("ALIEN_ML_CUDA_LIB");
    int64_t fl = (st->is_cuda ? 1 : 0) | (st->cu.loaded ? 2 : 0) | (st->cu.is_mock ? 4 : 0), pol = 0;
    for (int pass = 0; pass < 2; ++pass) {
        pol = w8a_cb_init_policy((const uint8_t *)(no_cb ? no_cb : ""), no_cb ? (int64_t)strlen(no_cb) : 0,
                                 (const uint8_t *)(allow_m ? allow_m : ""), allow_m ? (int64_t)strlen(allow_m) : 0,
                                 (const uint8_t *)(mock_cb ? mock_cb : ""), mock_cb ? (int64_t)strlen(mock_cb) : 0,
                                 (const uint8_t *)(mock_cu ? mock_cu : ""), mock_cu ? (int64_t)strlen(mock_cu) : 0, fl);
        if (pol < 2 || pass || !rt_cublas_driver_supports_v13(st)) break;
        fl |= 8;
    }
    if (pol == 0) return false;
    CublasApi cb;
    memset(&cb, 0, sizeof(cb));
    bool loaded = false;
    if (pol == 1) {
        fprintf(stderr, "[alien-ml-rt] WARNING: loading test mock cuBLAS lib: %s\n", mock_cb);
        loaded = rt_cublas_open_library(st, mock_cb, &cb);
    } else {
        static const char *const CANDIDATES[] = {"libcublas.so.13", "libcublas.so.12", "libcublas.so.11",
                                                 "libcublas.so"};
        for (size_t i = (pol == 2) ? 0 : 1; i < 4; ++i) {
            if (rt_cublas_open_library(st, CANDIDATES[i], &cb)) {
                loaded = true;
                break;
            }
        }
    }
    if (!loaded) return false;
    st->cublas = cb;
    rt_cublas_attach_workspace(st, st->cu.stream);
    if (pol != 1 && !st->cu.is_mock) {
        if (!st->cublaslt) {
            char err[256];
            (void)rt_cublaslt_init(st, err, sizeof(err));
            rt_lt_warm_graph_workspace(st);
        }
        rt_sk_f32_preinit(st);
    }
    return true;
}

static void rt_cublas_shutdown(RtState *st) {
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    if (st->cublas.loaded && st->cublas.handle) {
        if (!cap_blocked && st->cublas.cublasDestroy_v2)
            (void)st->cublas.cublasDestroy_v2(st->cublas.handle);
        else if (cap_blocked)
            (void)rt_cublas_defer_stuck_handle((void *)st->cublas.handle);
        st->cublas.handle = NULL;
    }
    for (int i = 0; i < st->cublas.n_ws; ++i) {
        if (!cap_blocked && st->cublas.ws[i].ptr && st->cu.loaded && st->cu.cuMemFree_v2)
            (void)st->cu.cuMemFree_v2(st->cublas.ws[i].ptr);
        st->cublas.ws[i].ptr = 0;
    }
    st->cublas.n_ws = 0;
    if (st->cublas.dl_handle) {
        dlclose(st->cublas.dl_handle);
        st->cublas.dl_handle = NULL;
    }
    st->cublas.loaded = false;
}

static bool rt_cublas_zero_slot(RtState *st, RtSlot *C, size_t zero_bytes, char *errbuf, size_t errsz) {
    if (zero_bytes > C->nbytes) zero_bytes = C->nbytes;
    if (zero_bytes == 0) return true;
    CUresult r = st->cu.cuMemsetD8Async(C->dev_ptr, 0, zero_bytes, st->cu.stream);
    if (r != CUDA_SUCCESS) {
        if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuMemsetD8Async zeroing C failed: %d", r);
        return false;
    }
    return true;
}

/* CR11-W8: bf16 / f16 Tensor Core GEMMs run under CUBLAS_DEFAULT_MATH, so cuBLAS picks its split-K kernels the
 * way PyTorch's handle does (adding CUBLAS_MATH_DISALLOW_REDUCED_PRECISION_REDUCTION, 16, under
 * ALIEN_ML_GEMM_FP32_REDUCTION=1). The handle otherwise stays CUBLAS_PEDANTIC_MATH: strict IEEE FP32, no TF32.
 * True when the mode changed; a library that refuses it simply keeps pedantic math for the call. */
static bool rt_cublas_math16_enter(RtState *st) {
    cublasMath_t mode = rt_gemm_fp32_reduction() ? (cublasMath_t)16 : CUBLAS_DEFAULT_MATH;
    return st->cublas.cublasSetMathMode(st->cublas.handle, mode) == CUBLAS_STATUS_SUCCESS;
}

/* Restores CUBLAS_PEDANTIC_MATH after a 16-bit call (when entered) and passes its status through. A failed
 * restore would leave later FP32 GEMMs without the pedantic guarantee, so it poisons the session. */
static cublasStatus_t rt_cublas_math16_leave(RtState *st, bool entered, cublasStatus_t status) {
    if (!entered) return status;
    cublasStatus_t restored = st->cublas.cublasSetMathMode(st->cublas.handle, CUBLAS_PEDANTIC_MATH);
    if (restored == CUBLAS_STATUS_SUCCESS) return status;
    st->poisoned = true;
    return status == CUBLAS_STATUS_SUCCESS ? restored : status;
}

/* Enters CUBLAS_DEFAULT_MATH for FP32 Tensor-Core TF32 calls (restored to CUBLAS_PEDANTIC_MATH by
 * rt_cublas_math16_leave). */
static bool rt_cublas_math_tf32_enter(RtState *st) {
    return st->cublas.cublasSetMathMode(st->cublas.handle, CUBLAS_DEFAULT_MATH) == CUBLAS_STATUS_SUCCESS;
}

/* Launches a validated GEMM via classic cuBLAS, also used as the autotune baseline. */
static cublasStatus_t rt_cublas_classic_gemm(RtState *st, const RtSlot *a, const RtSlot *b, const RtSlot *c,
                                             int m, int n, int k, bool ta, bool tb, int lda, int ldb, int ldc) {
    RtCbArgsDesc ar = {.op = 4, .ta = ta ? 1 : 0, .tb = tb ? 1 : 0, .tf32 = st->tf32 ? 1 : 0,
                       .is_mock = st->cu.is_mock ? 1 : 0, .has_ex = st->cublas.cublasGemmEx ? 1 : 0};
    RtCbPlanDesc pl;
    if (rt_cb_plan_3(&ar, a, b, c, &pl) != 0) return (cublasStatus_t)(pl.err_code == 3 ? 15 : 7);
    cublasOperation_t opb = (cublasOperation_t)pl.op_b, opa = (cublasOperation_t)pl.op_a;
    const void *ap = (const void *)(uintptr_t)a->dev_ptr, *bp = (const void *)(uintptr_t)b->dev_ptr;
    void *cp = (void *)(uintptr_t)c->dev_ptr;
    const float alpha = 1.0f, beta = 0.0f;
    bool tf32_ent = (pl.classic_kind == 1) && rt_cublas_math_tf32_enter(st);
    int64_t cfg[6] = {0};
    int64_t mode = w8a_cb_bmm_ex_cfg(pl.classic_kind, tf32_ent ? 1 : 0, pl.dt_ab, pl.dt_ab, (uint8_t *)cfg, sizeof(cfg));
    if (mode == 0) {
        const double da = 1.0, db = 0.0;
        return st->cublas.cublasDgemm_v2(st->cublas.handle, opb, opa, n, m, k, &da, bp, ldb, ap, lda, &db, cp, ldc);
    }
    if (mode == 2) {
        bool entered = cfg[1] == 2 ? true : (cfg[1] == 1 ? rt_cublas_math16_enter(st) : false);
        cudaDataType_t dt = (cudaDataType_t)cfg[4];
        return rt_cublas_math16_leave(
            st, entered,
            st->cublas.cublasGemmEx(st->cublas.handle, opb, opa, n, m, k, &alpha, bp, dt, ldb, ap, dt, lda, &beta, cp,
                                    dt, ldc, (cublasComputeType_t)cfg[2], (cublasGemmAlgo_t)cfg[3]));
    }
    return st->cublas.cublasSgemm_v2(st->cublas.handle, opb, opa, n, m, k, &alpha, bp, ldb, ap, lda, &beta, cp, ldc);
}

/* Classic-cuBLAS capture discipline shared by GEMM and BMM: inside a capture the handle records against a private
 * graph workspace (split-K or batched kernels may use one even on a cold shape), never the eager stream's pool that
 * a replay could overlap; eager calls bank graph workspaces for later captures. Returns false (graph marked failed)
 * when no private workspace is available; *graph_ws / *original are what rt_cublas_capture_ws_end restores. */
static bool rt_cublas_capture_ws_begin(RtState *st, CUdeviceptr *graph_ws, CUdeviceptr *original, const char *what,
                                       char *errbuf, size_t errsz) {
    CublasApi *cb = &st->cublas;
    *graph_ws = 0;
    *original = 0;
    if (st->cu.is_capturing && !st->cu.is_mock) {
        const char *msg = NULL;
        if (!cb->cublasSetWorkspace_v2) {
            msg = "capture requires cublasSetWorkspace_v2";
        } else if (!(*graph_ws = rt_cublaslt_classic_graph_workspace(st))) {
            msg = "capture needs a private workspace; warm it first";
        } else {
            *original = rt_cublas_stream_workspace(cb, st->cu.stream);
            if (cb->cublasSetWorkspace_v2(cb->handle, (void *)(uintptr_t)*graph_ws, RT_CUBLAS_WORKSPACE_BYTES) !=
                CUBLAS_STATUS_SUCCESS)
                msg = "could not bind its graph workspace";
        }
        if (msg) {
            rt_cgraph_mark_failed(st);
            if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuBLAS %s %s", what, msg);
            return false;
        }
    } else if (!st->cu.is_mock) {
        rt_lt_warm_graph_workspace(st);
    }
    return true;
}

/* Restores the stream workspace after a captured call (no-op outside capture); failure poisons the session. */
static bool rt_cublas_capture_ws_end(RtState *st, CUdeviceptr graph_ws, CUdeviceptr original, const char *what,
                                     char *errbuf, size_t errsz) {
    if (graph_ws && st->cublas.cublasSetWorkspace_v2(st->cublas.handle, (void *)(uintptr_t)original,
                                                     RT_CUBLAS_WORKSPACE_BYTES) != CUBLAS_STATUS_SUCCESS) {
        st->poisoned = true;
        rt_cgraph_mark_failed(st);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuBLAS %s could not restore stream workspace", what);
        return false;
    }
    return true;
}

static bool rt_cb_report_err(const char *tag, int64_t code, char *errbuf, size_t errsz) {
    static const char *const msgs[8] = {"",
                                        "requires CUDA slots",
                                        "requires matching f32, f64, f16, or bf16 dtypes",
                                        "cublasGemmStridedBatchedEx not available",
                                        "dimensions out of int range",
                                        "buffer size mismatch",
                                        "output aliases input",
                                        "alpha must be finite"};
    if (errbuf && errsz > 0 && code >= 1 && code <= 7) snprintf(errbuf, errsz, "cuBLAS %s %s", tag, msgs[code]);
    return false;
}

/* Shared init check + W3B plan validation + action 0/1 handling for GEMM/BMM/BMM_EX.
 * Returns 1 to continue dispatch, 0 if completed (noop/zero_c), -1 on error (errbuf set). */
static int rt_cb_prepare_exec(RtState *st, const RtCbArgsDesc *ar, const RtSlot *A, const RtSlot *B, RtSlot *C,
                              const char *tag, RtCbPlanDesc *pl, char *errbuf, size_t errsz) {
    if (!st || !st->is_cuda || !st->cu.loaded || !st->cublas.loaded) {
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuBLAS not initialized");
        return -1;
    }
    if (rt_cb_plan_3(ar, A, B, C, pl) != 0) {
        if (ar->op == 3 && pl->err_code == 6 && st->cu.is_capturing) rt_cgraph_mark_failed(st);
        if (ar->op == 3 && pl->err_code == 2) {
            if (errbuf && errsz > 0)
                snprintf(errbuf, errsz, "unsupported cublasGemmStridedBatchedEx dtype combination");
            return -1;
        }
        (void)rt_cb_report_err(tag, pl->err_code, errbuf, errsz);
        return -1;
    }
    if (pl->action == 0) return 0;
    if (pl->action == 1) return rt_cublas_zero_slot(st, C, (size_t)pl->zero_bytes, errbuf, errsz) ? 0 : -1;
    return 1;
}

static bool rt_cublas_gemm(RtState *st, RtSlot *A, RtSlot *B, RtSlot *C,
                           int64_t M, int64_t N, int64_t K, bool ta, bool tb,
                           char *errbuf, size_t errsz) {
    RtCbArgsDesc ar = {.op = 1, .m = M, .n = N, .k = K, .ta = ta ? 1 : 0, .tb = tb ? 1 : 0,
                       .tf32 = (st && st->tf32) ? 1 : 0, .is_mock = (st && st->cu.is_mock) ? 1 : 0,
                       .has_ex = (st && st->cublas.cublasGemmEx) ? 1 : 0};
    RtCbPlanDesc pl;
    int pr = rt_cb_prepare_exec(st, &ar, A, B, C, "GEMM", &pl, errbuf, errsz);
    if (pr <= 0) return pr == 0;
    if (pl.route_flags & 1) {
        int sk = rt_sk_gemm_f32(st, A->dev_ptr, B->dev_ptr, C->dev_ptr, (int)M, (int)N, (int)K, tb, (int)pl.lda,
                                (int)pl.ldb, (int)pl.ldc, 1.0f, 0.0f, false, NULL, errbuf, errsz);
        if (sk != 0) return sk > 0;
    }
    if (pl.route_flags & 2) {
        int lt = rt_cublaslt_gemm(st, A, B, C, (int)M, (int)N, (int)K, ta, tb, (int)pl.lda, (int)pl.ldb, (int)pl.ldc,
                                  errbuf, errsz);
        if (lt != 0) return lt > 0;
    }
    if (pl.route_flags & 4) {
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cublasGemmEx not available for f16/bf16 GEMM");
        return false;
    }
    CUdeviceptr original = 0, graph_ws = 0;
    if (!rt_cublas_capture_ws_begin(st, &graph_ws, &original, "GEMM", errbuf, errsz)) return false;
    cublasStatus_t status =
        rt_cublas_classic_gemm(st, A, B, C, (int)M, (int)N, (int)K, ta, tb, (int)pl.lda, (int)pl.ldb, (int)pl.ldc);
    if (!rt_cublas_capture_ws_end(st, graph_ws, original, "GEMM", errbuf, errsz)) return false;
    if (status != CUBLAS_STATUS_SUCCESS) {
        rt_cgraph_mark_failed(st);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuBLAS GEMM failed: status=%d", status);
        return false;
    }
    st->cublas_calls++;
    return true;
}

static bool rt_cublas_bmm_dispatch(RtState *st, const RtSlot *A, const RtSlot *B, RtSlot *C, const RtCbPlanDesc *pl,
                                   int batch, int M, int N, int K, float alpha, const char *tag, char *errbuf,
                                   size_t errsz) {
    CUdeviceptr original = 0, graph_ws = 0;
    if (!rt_cublas_capture_ws_begin(st, &graph_ws, &original, tag, errbuf, errsz)) return false;
    cublasOperation_t opB = (cublasOperation_t)pl->op_b, opA = (cublasOperation_t)pl->op_a;
    int ldb = (int)pl->ldb, lda = (int)pl->lda, ldc = (int)pl->ldc;
    long long sB = (long long)pl->stride_b, sA = (long long)pl->stride_a, sC = (long long)pl->stride_c;
    const void *bp = (const void *)(uintptr_t)B->dev_ptr, *ap = (const void *)(uintptr_t)A->dev_ptr;
    void *cp = (void *)(uintptr_t)C->dev_ptr;
    float beta = 0.0f;
    bool tf32_ent = (pl->classic_kind == 1 || pl->classic_kind == 5) && rt_cublas_math_tf32_enter(st);
    int64_t cfg[6] = {0};
    int64_t mode = w8a_cb_bmm_ex_cfg(pl->classic_kind, tf32_ent ? 1 : 0, pl->dt_ab, pl->dt_c, (uint8_t *)cfg, sizeof(cfg));
    cublasStatus_t status;
    if (mode == 0) {
        double da = 1.0, db = 0.0;
        status =
            st->cublas.cublasDgemmStridedBatched(st->cublas.handle, opB, opA, N, M, K, &da, (const double *)bp, ldb, sB,
                                                 (const double *)ap, lda, sA, &db, (double *)cp, ldc, sC, batch);
    } else if (mode == 2) {
        bool entered = cfg[1] == 2 ? true : (cfg[1] == 1 ? rt_cublas_math16_enter(st) : false);
        status = rt_cublas_math16_leave(
            st, entered,
            st->cublas.cublasGemmStridedBatchedEx(
                st->cublas.handle, opB, opA, N, M, K, &alpha, bp, (cudaDataType_t)cfg[4], ldb, sB, ap,
                (cudaDataType_t)cfg[4], lda, sA, &beta, cp, (cudaDataType_t)cfg[5], ldc, sC, batch,
                (cublasComputeType_t)cfg[2], (cublasGemmAlgo_t)cfg[3]));
    } else {
        status =
            st->cublas.cublasSgemmStridedBatched(st->cublas.handle, opB, opA, N, M, K, &alpha, (const float *)bp, ldb,
                                                 sB, (const float *)ap, lda, sA, &beta, (float *)cp, ldc, sC, batch);
    }
    if (!rt_cublas_capture_ws_end(st, graph_ws, original, tag, errbuf, errsz)) return false;
    if (status != CUBLAS_STATUS_SUCCESS) {
        if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuBLAS %s failed: status=%d", tag, status);
        return false;
    }
    st->cublas_calls++;
    return true;
}

static bool rt_cublas_bmm(RtState *st, RtSlot *A, RtSlot *B, RtSlot *C, int64_t batch, int64_t M, int64_t N, int64_t K,
                          bool ta, bool tb, char *errbuf, size_t errsz) {
    RtCbArgsDesc ar = {.op = 2, .batch = batch, .m = M, .n = N, .k = K, .ta = ta ? 1 : 0, .tb = tb ? 1 : 0,
                       .tf32 = (st && st->tf32) ? 1 : 0, .is_mock = (st && st->cu.is_mock) ? 1 : 0,
                       .has_ex = (st && st->cublas.cublasGemmStridedBatchedEx) ? 1 : 0};
    RtCbPlanDesc pl;
    int pr = rt_cb_prepare_exec(st, &ar, A, B, C, "BMM", &pl, errbuf, errsz);
    if (pr <= 0) return pr == 0;
    return rt_cublas_bmm_dispatch(st, A, B, C, &pl, (int)batch, (int)M, (int)N, (int)K, 1.0f, "BMM", errbuf, errsz);
}

/* True when two CUDA slots refer to the same slot or overlapping device byte ranges. */
static bool rt_cublas_slots_overlap(const RtSlot *a, const RtSlot *b) {
    RtCbSlotDesc da, db;
    rt_cb_pack_slot(a, &da);
    rt_cb_pack_slot(b, &db);
    return cb_as_slots_overlap((const uint8_t *)&da, sizeof(da), (const uint8_t *)&db, sizeof(db)) != 0;
}

/* Low-level row-major batched GEMM via cublasGemmStridedBatchedEx with explicit output dtype
 * and FP32 alpha scale (beta = 0). Supports only hardware-valid cuBLAS dtype tuples:
 *   - (bf16, bf16) -> bf16 | f32  (CUBLAS_COMPUTE_32F, Tensor Core)
 *   - (f16,  f16)  -> f16  | f32  (CUBLAS_COMPUTE_32F, Tensor Core)
 *   - (f32,  f32)  -> f32         (CUBLAS_COMPUTE_32F_PEDANTIC, used after lossless A/B widening)
 * Mixed A/B formats and cross-16-bit outputs are handled explicitly by rt_cuda_op_bmm_ex. */
static bool rt_cublas_bmm_ex_raw(RtState *st, const RtSlot *A, const RtSlot *B, RtSlot *C,
                                 int64_t batch, int64_t M, int64_t N, int64_t K,
                                 bool ta, bool tb, float alpha,
                                 char *errbuf, size_t errsz) {
    uint32_t au = 0;
    memcpy(&au, &alpha, sizeof(au));
    RtCbArgsDesc ar = {.op = 3, .batch = batch, .m = M, .n = N, .k = K, .ta = ta ? 1 : 0, .tb = tb ? 1 : 0,
                       .tf32 = (st && st->tf32) ? 1 : 0, .is_mock = (st && st->cu.is_mock) ? 1 : 0,
                       .has_ex = (st && st->cublas.cublasGemmStridedBatchedEx) ? 1 : 0, .alpha_u32 = (int64_t)au};
    RtCbPlanDesc pl;
    int pr = rt_cb_prepare_exec(st, &ar, A, B, C, "BMM_EX", &pl, errbuf, errsz);
    if (pr <= 0) return pr == 0;
    return rt_cublas_bmm_dispatch(st, A, B, C, &pl, (int)batch, (int)M, (int)N, (int)K, alpha, "BMM_EX", errbuf, errsz);
}

#endif /* ALIEN_ML_RT_CUBLAS_H */
