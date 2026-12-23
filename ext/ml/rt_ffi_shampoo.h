#ifndef ALIEN_ML_RT_FFI_SHAMPOO_H
#define ALIEN_ML_RT_FFI_SHAMPOO_H

/* Typed in-process C ABI bindings for ext/ml/rt_cuda_shampoo.h:
 *   - AdamClippy V3 (alien_ml_ffi_adam_clippy_step)
 *   - Distributed Shampoo state lifecycle (alien_ml_ffi_shampoo_create/step/destroy)
 *   - Indexed RowwiseAdagrad (alien_ml_ffi_rowwise_adagrad_step)
 *
 * Designed for direct #include in ext/ml/alien_ml_rt_lib.c after the session entry/exit
 * helpers (ffi_enter, ffi_leave, ffi_fail, ffi_check_poison, ffi_join_async_if_pending)
 * and any scratch helper block (DEFINE_HELPERS_BEGIN/END), before ALIEN_ML_RT_FFI_SELFTEST.
 *
 * Security and correctness invariants:
 *   - Uses the session's existing handle table, g_ffi_mu serialization, and CUDA context
 *     binding/restoration; never accepts raw device addresses from callers.
 *   - Validates every tensor handle, backend match, mmap/kv-pool restriction, dtype,
 *     exact element count, alignment, pairwise non-aliasing (by handle and byte range),
 *     CUDA Graph capture prohibition, and finite hyperparameter bounds before dispatch.
 *   - Invalidates CPU weight-pack snapshots and hybrid-TBE dense fences on mutable writes.
 *   - Never performs implicit host/device transfers or silent CPU fallback on GPU errors.
 *   - Session-scoped, generation-tagged Shampoo state handles (< 2^60, Alien fixnum safe)
 *     are automatically torn down by ffi_shampoo_cleanup_session() on session destroy.
 */

#include <stddef.h>
#include <stdint.h>

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wshadow"
#endif
#include "rt_cuda_shampoo.h"
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif

_Static_assert(sizeof(RtFfiAdamClippyOpts) == 40 && offsetof(RtFfiAdamClippyOpts, gamma2) == 28 &&
                   offsetof(RtFfiAdamClippyOpts, step) == 32,
               "RtFfiAdamClippyOpts ABI layout mismatch");
_Static_assert(sizeof(RtFfiShampooOpts) == 28 && offsetof(RtFfiShampooOpts, graft) == 20 &&
                   offsetof(RtFfiShampooOpts, root_iterations) == 24,
               "RtFfiShampooOpts ABI layout mismatch");
_Static_assert(RT_FFI_SHAMPOO_GRAFT_ADAM == (uint32_t)RT_SHAMPOO_ADAM &&
                   RT_FFI_SHAMPOO_GRAFT_RMSPROP == (uint32_t)RT_SHAMPOO_RMSPROP,
               "Shampoo graft enum mismatch");
_Static_assert(RT_FFI_SHAMPOO_DEFAULT_BLOCK == RT_SHAMPOO_DEFAULT_BLOCK &&
                   RT_FFI_SHAMPOO_MAX_BLOCK == RT_SHAMPOO_MAX_BLOCK &&
                   RT_FFI_SHAMPOO_MAX_ITERATIONS == RT_SHAMPOO_MAX_ITERATIONS,
               "Shampoo constant mismatch");

#ifndef ALIEN_ML_HAVE_W2G_LEAVES
#error "rt_ffi_shampoo.h requires -DALIEN_ML_HAVE_W2G_LEAVES and rt_w2g_ffi_leaves.o"
#endif
#ifndef ALIEN_ML_HAVE_W8F_SHAMPOO_PRETRAIN_LEAVES
#error "rt_ffi_shampoo.h requires -DALIEN_ML_HAVE_W8F_SHAMPOO_PRETRAIN_LEAVES and rt_w8f_shampoo_pretrain_leaves_a.o"
#endif

#ifndef ALIEN_ML_W2G_FFI_DECLS_DEFINED
#define ALIEN_ML_W2G_FFI_DECLS_DEFINED
/* Pinned C-ABI structs matching ext/ml/kernels/rt_w2g_ffi_leaves.aln (w2gf_as_*). */
typedef struct { uint64_t handle, addr, nbytes, alloc_bytes; int64_t numel; uint64_t meta; } W2gFfiSlot;
typedef struct { int64_t v0, v1, v2, v3, v4, v5, v6, v7; } W2gFfiOut;
_Static_assert(sizeof(W2gFfiSlot) == 48 && offsetof(W2gFfiSlot, handle) == 0 && offsetof(W2gFfiSlot, addr) == 8 &&
                   offsetof(W2gFfiSlot, nbytes) == 16 && offsetof(W2gFfiSlot, alloc_bytes) == 24 &&
                   offsetof(W2gFfiSlot, numel) == 32 && offsetof(W2gFfiSlot, meta) == 40 &&
                   sizeof(W2gFfiOut) == 64 && offsetof(W2gFfiOut, v0) == 0 && offsetof(W2gFfiOut, v1) == 8 &&
                   offsetof(W2gFfiOut, v2) == 16 && offsetof(W2gFfiOut, v3) == 24 && offsetof(W2gFfiOut, v4) == 32 &&
                   offsetof(W2gFfiOut, v5) == 40 && offsetof(W2gFfiOut, v6) == 48 && offsetof(W2gFfiOut, v7) == 56,
               "W2gFfi ABI layout mismatch");

static inline void w2gf_pack_slot(W2gFfiSlot *dst, uint64_t h, const RtSlot *s) {
    if (!s) { memset(dst, 0, sizeof(*dst)); return; }
    size_t eb = rt_dtype_size(s->dtype);
    dst->handle = h;
    dst->addr = s->is_cuda ? (uint64_t)s->dev_ptr : (uint64_t)(uintptr_t)s->host_ptr;
    dst->nbytes = (uint64_t)s->nbytes;
    dst->alloc_bytes = (uint64_t)s->alloc_bytes;
    dst->numel = s->numel;
    dst->meta = ((uint64_t)(uint8_t)s->dtype) | (((uint64_t)(uint8_t)eb) << 8) | (UINT64_C(1) << 16) |
                (s->is_cuda ? (UINT64_C(1) << 17) : 0u) | (s->is_external ? (UINT64_C(1) << 18) : 0u);
}
#endif

extern int64_t w2gf_as_validate_backing(const uint8_t *slot, int64_t slen);
extern int64_t w2gf_as_slots_overlap(int64_t a0, int64_t an, int64_t a_cu, int64_t b0, int64_t bn, int64_t b_cu);
extern int64_t w2gf_as_sid_find(const uint8_t *tbl, int64_t tlen, int64_t cnt, int64_t stride, int64_t sid);
extern int64_t w2gf_as_shampoo_map_status(int64_t status);
extern int64_t w2gf_as_shampoo_handle_make(int64_t idx, int64_t gen);
extern int64_t w2gf_as_shampoo_handle_decode(int64_t h, int64_t cap);
extern int64_t w2gf_as_shampoo_create_check(int64_t rows, int64_t cols, int64_t block, int64_t rank, int64_t world, int64_t max_b);
extern int64_t w2gf_as_shampoo_step_validate(const uint8_t *slots, int64_t slen, int64_t rows, int64_t cols, int64_t graft);
extern int64_t w2gf_as_adam_validate_slots(const uint8_t *slots, int64_t slen, uint8_t *out, int64_t olen);
extern int64_t w2gf_as_rowwise_validate_slots(const uint8_t *slots, int64_t slen, int64_t rows_cols, int64_t cnt, uint8_t *out, int64_t olen);

extern int64_t w8f_sh_sid_grow_plan(int64_t cur_len, int64_t cur_cap, int64_t stride);
extern int64_t w8f_sh_sid_compact(uint8_t *tbl, int64_t tlen, int64_t count, int64_t stride, int64_t sid,
                                  int64_t extract_off, uint8_t *out_rem, int64_t rlen);
extern int64_t w8f_sh_state_lookup(const uint8_t *states, int64_t slen, int64_t cap, int64_t idx, int64_t sid, int64_t h);
extern int64_t w8f_sh_state_alloc_plan(const uint8_t *states, int64_t slen, int64_t cap, int64_t next_gen);
extern int64_t w8f_sh_state_publish(uint8_t *states, int64_t slen, int64_t cap, int64_t idx, const uint8_t *init, int64_t ilen);
extern int64_t w8f_sh_state_sweep(uint8_t *states, int64_t slen, int64_t cap, int64_t start_idx, int64_t sid,
                                  uint8_t *out_ptrs, int64_t olen);
extern int64_t w8f_sh_check_session(int64_t is_metal, int64_t is_cuda, int64_t cu_loaded, int64_t is_capturing);
extern int64_t w8f_sh_check_tensor_flags(int64_t flags, int64_t st_is_cuda, int64_t mutable_slot, int64_t dt_size);
extern int64_t w8f_sh_pack_adam_opts(const uint8_t *src, int64_t slen, int64_t is_v3, uint8_t *dst, int64_t dlen);
extern int64_t w8f_sh_adam_launch_count(int64_t count, int64_t flags);
extern int64_t w8f_sh_pack_shampoo_opts(const uint8_t *src, int64_t slen, uint8_t *dst, int64_t dlen);
extern int64_t w8f_sh_cu_ensure_check(int64_t is_cuda, int64_t loaded, int64_t has_dl, int64_t api_mask,
                                      int64_t check_major, int64_t major);

/* -------------------------------------------------------------------------
 * Session-scoped CUDA shampoo context and state registries (guarded by g_ffi_mu)
 * ------------------------------------------------------------------------- */

#define FFI_SHAMPOO_MAX_STATES 4096u
#define FFI_SHAMPOO_SLOT_MASK  UINT64_C(0xFFFF)
#define FFI_SHAMPOO_GEN_SHIFT  16u
#define FFI_SHAMPOO_GEN_MAX    ((UINT64_C(1) << 40) - 1u)

typedef struct {
    uint64_t sid;
    rt_cuda_shampoo_t *cu;
} FfiShampooCuEntry;

typedef struct {
    bool in_use;
    bool is_cuda;
    uint64_t sid;
    uint64_t gen;
    uint32_t rows;
    uint32_t cols;
    uint32_t block;
    uint32_t rank;
    uint32_t world;
    rt_cuda_shampoo_state_t *state;
} FfiShampooStateEntry;

typedef struct {
    void *data;
    size_t len;
    size_t cap;
} FfiSidTable;

_Static_assert(sizeof(FfiShampooCuEntry) == 16 && offsetof(FfiShampooCuEntry, sid) == 0 &&
                   offsetof(FfiShampooCuEntry, cu) == 8 &&
                   sizeof(FfiShampooStateEntry) == 56 && offsetof(FfiShampooStateEntry, in_use) == 0 &&
                   offsetof(FfiShampooStateEntry, is_cuda) == 1 && offsetof(FfiShampooStateEntry, sid) == 8 &&
                   offsetof(FfiShampooStateEntry, gen) == 16 && offsetof(FfiShampooStateEntry, rows) == 24 &&
                   offsetof(FfiShampooStateEntry, cols) == 28 && offsetof(FfiShampooStateEntry, block) == 32 &&
                   offsetof(FfiShampooStateEntry, rank) == 36 && offsetof(FfiShampooStateEntry, world) == 40 &&
                   offsetof(FfiShampooStateEntry, state) == 48 &&
                   FFI_SHAMPOO_MAX_STATES == 4096u && FFI_SHAMPOO_GEN_SHIFT == 16u &&
                   FFI_SHAMPOO_GEN_MAX == UINT64_C(1099511627775) && RT_SHAMPOO_REDUCTION_BLOCKS == 1024u &&
                   RT_SHAMPOO_THREADS == 256u,
               "FfiShampoo W8F ABI layout/constants mismatch");

static FfiSidTable g_ffi_shampoo_cus = { NULL, 0, 0 };

static FfiShampooStateEntry *g_ffi_shampoo_states = NULL;
static size_t g_ffi_shampoo_states_cap = 0;
static size_t g_ffi_shampoo_states_live = 0;
static uint64_t g_ffi_shampoo_next_gen = 0;

/* Fallback for driver mocks that do not export cuDriverGetVersion (prevents NULL call in rt_shampoo_lt_open). */
static CUresult ffi_shampoo_missing_driver_version(int *version) {
    if (version != NULL) *version = 0;
    return 1;
}

/* Maps rt_shampoo_status_t to RT_FFI_E_* and records a diagnostic message in g_ffi_err. */
static int32_t ffi_shampoo_map_status(rt_shampoo_status_t status, const char *op) {
    int32_t code = (int32_t)w2gf_as_shampoo_map_status((int64_t)status);
    if (code == RT_FFI_OK) return RT_FFI_OK;
    const char *tag = (status == RT_SHAMPOO_NO_CONVERGENCE) ? "ERR_NO_CONVERGENCE"
                      : (code == RT_FFI_E_INVAL ? "ERR_INVALID_ARG"
                      : (code == RT_FFI_E_OOM ? "ERR_OOM"
                      : (code == RT_FFI_E_UNSUPPORTED ? "ERR_UNSUPPORTED_BACKEND"
                      : (code == RT_FFI_E_CUDA ? "ERR_CUDA" : "ERR_INTERNAL"))));
    return ffi_fail(code, "%s %s: status %d", tag, op, (int)status);
}

/* Shared linear session-keyed registry helpers (every entry struct begins with uint64_t sid). */
static void *ffi_sid_table_find(const FfiSidTable *t, size_t stride, uint64_t sid) {
    if (!t->data || t->len == 0) return NULL;
    int64_t off = w2gf_as_sid_find((const uint8_t *)t->data, (int64_t)(t->len * stride),
                                   (int64_t)t->len, (int64_t)stride, (int64_t)sid);
    return off < 0 ? NULL : ((uint8_t *)t->data + (size_t)off);
}

static void *ffi_sid_table_get_or_alloc(FfiSidTable *t, size_t stride, uint64_t sid) {
    void *ex = ffi_sid_table_find(t, stride, sid);
    if (ex != NULL) return ex;
    int64_t nc = w8f_sh_sid_grow_plan((int64_t)t->len, (int64_t)t->cap, (int64_t)stride);
    if (nc < 0) return NULL;
    if (nc > 0) {
        void *grown = realloc(t->data, (size_t)nc * stride);
        if (grown == NULL) return NULL;
        t->data = grown;
        t->cap = (size_t)nc;
    }
    uint8_t *slot = (uint8_t *)t->data + (t->len++) * stride;
    memset(slot, 0, stride);
    memcpy(slot, &sid, sizeof(sid));
    return slot;
}

static void ffi_sid_table_free_if_empty(FfiSidTable *t) {
    if (t->len == 0 && t->data != NULL) { free(t->data); t->data = NULL; t->cap = 0; }
}

static inline int32_t ffi_common_check_cu_launch_apis(const RtState *st, const char *op) {
    if (!st->cu.loaded || !st->cu.cuModuleLoadDataEx || !st->cu.cuModuleGetFunction || !st->cu.cuLaunchKernel)
        return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_NO_CUDA %s requires CUDA driver module/launch APIs", op);
    return RT_FFI_OK;
}

/* Closes a single borrowed-context rt_cuda_shampoo_t without closing st->cu's context, stream, or dl handle. */
static void ffi_shampoo_cu_close_one(rt_cuda_shampoo_t *cu, bool cuda_abandoned) {
    if (cu == NULL) return;
    if (cuda_abandoned) {
        /* Driver may be deinitialized or in a foreign context; avoid any driver calls. */
        free(cu);
        return;
    }
    if (cu->stream != NULL && cu->cuStreamSynchronize != NULL) {
        (void)cu->cuStreamSynchronize(cu->stream);
    }
    cu->stream = NULL; /* stream belongs to RtState, never destroyed here */
    rt_cuda_shampoo_close(cu);
}

/* Lazily initializes a per-session rt_cuda_shampoo_t borrowing st->cu's driver, context, and active stream. */
static int32_t ffi_shampoo_cu_ensure(RtState *st, uint64_t sid, rt_cuda_shampoo_t **out_cu) {
    FfiShampooCuEntry *existing_ent = (FfiShampooCuEntry *)ffi_sid_table_find(&g_ffi_shampoo_cus, sizeof(*existing_ent), sid);
    rt_cuda_shampoo_t *existing = existing_ent ? existing_ent->cu : NULL;
    if (existing != NULL) {
        existing->stream = st->cu.stream;
        *out_cu = existing;
        return RT_FFI_OK;
    }
    int64_t api_mask = (st->cu.cuDeviceGetAttribute ? 1 : 0) | (st->cu.cuModuleLoadDataEx ? 2 : 0) |
                       (st->cu.cuModuleGetFunction ? 4 : 0) | (st->cu.cuModuleUnload ? 8 : 0) |
                       (st->cu.cuLaunchKernel ? 16 : 0) | (st->cu.cuMemAlloc_v2 ? 32 : 0) |
                       (st->cu.cuMemFree_v2 ? 64 : 0) | (st->cu.cuMemsetD8Async ? 128 : 0) |
                       (st->cu.cuMemcpyDtoH_v2 ? 256 : 0) | (st->cu.cuMemcpyHtoD_v2 ? 512 : 0) |
                       (st->cu.cuStreamSynchronize ? 1024 : 0);
    int64_t chk = w8f_sh_cu_ensure_check(st->is_cuda ? 1 : 0, st->cu.loaded ? 1 : 0,
                                         st->cu.dl_handle != NULL ? 1 : 0, api_mask, 0, 0);
    if (chk == 1) return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED_BACKEND CUDA driver not loaded for session");
    if (chk == 2) return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED_BACKEND required CUDA driver entry points missing");
    int major = 0;
    if (st->cu.cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, st->cu.dev) != CUDA_SUCCESS) {
        return ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA failed to query device compute capability");
    }
    if (w8f_sh_cu_ensure_check(1, 1, 1, api_mask, 1, major) != 0) {
        return ffi_fail(RT_FFI_E_UNSUPPORTED,
                        "ERR_UNSUPPORTED_BACKEND shampoo CUDA kernels require sm_80+ (got sm_%d0)", major);
    }
    rt_cuda_shampoo_t *cu = (rt_cuda_shampoo_t *)calloc(1, sizeof(*cu));
    if (cu == NULL) {
        return ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate shampoo CUDA context");
    }
    /* Borrow st->cu's driver, context, and stream; lib/retained/bound stay NULL/false. */
    cu->dev = st->cu.dev;
    cu->ctx = st->cu.ctx;
    cu->stream = st->cu.stream;
    cu->cuInit = st->cu.cuInit;
    cu->cuDeviceGetCount = st->cu.cuDeviceGetCount;
    cu->cuDeviceGet = st->cu.cuDeviceGet;
    cu->cuDeviceGetAttribute = st->cu.cuDeviceGetAttribute;
    cu->cuCtxGetCurrent = st->cu.cuCtxGetCurrent;
    cu->cuCtxSetCurrent = st->cu.cuCtxSetCurrent;
    cu->cuDevicePrimaryCtxRetain = st->cu.cuDevicePrimaryCtxRetain;
    cu->cuDevicePrimaryCtxRelease_v2 = st->cu.cuDevicePrimaryCtxRelease;
    cu->cuStreamCreate = st->cu.cuStreamCreate;
    cu->cuStreamDestroy_v2 = st->cu.cuStreamDestroy_v2;
    cu->cuStreamSynchronize = st->cu.cuStreamSynchronize;
    cu->cuModuleLoadDataEx = st->cu.cuModuleLoadDataEx;
    cu->cuModuleGetFunction = st->cu.cuModuleGetFunction;
    cu->cuModuleUnload = st->cu.cuModuleUnload;
    cu->cuLaunchKernel = st->cu.cuLaunchKernel;
    cu->cuMemAlloc_v2 = st->cu.cuMemAlloc_v2;
    cu->cuMemFree_v2 = st->cu.cuMemFree_v2;
    cu->cuMemsetD8Async = st->cu.cuMemsetD8Async;
    cu->cuMemcpyDtoH_v2 = st->cu.cuMemcpyDtoH_v2;
    cu->cuMemcpyHtoD_v2 = st->cu.cuMemcpyHtoD_v2;
    if (!rt_shampoo_load_symbol(st->cu.dl_handle, "cuDriverGetVersion", &cu->cuDriverGetVersion,
                                sizeof(cu->cuDriverGetVersion))) {
        cu->cuDriverGetVersion = ffi_shampoo_missing_driver_version;
    }
    int32_t frc = RT_FFI_OK;
    if (cu->cuModuleLoadDataEx(&cu->module, rt_shampoo_ptx, 0, NULL, NULL) != CUDA_SUCCESS) {
        frc = ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA failed to load shampoo PTX module");
        goto cu_fail;
    }
    static const char *const k_names[RT_SH_NKERNELS] = { RT_SH_KERNEL_NAMES };
    for (unsigned i = 0; i < RT_SH_NKERNELS; ++i) {
        if (cu->cuModuleGetFunction(&cu->fn[i], cu->module, k_names[i]) != CUDA_SUCCESS) {
            frc = ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA failed to resolve shampoo kernel %s", k_names[i]);
            goto cu_fail;
        }
    }
    if (cu->cuMemAlloc_v2(&cu->reduce, (RT_SHAMPOO_REDUCTION_BLOCKS + 2u) * sizeof(double)) != CUDA_SUCCESS) {
        frc = ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to allocate shampoo reduction scratch");
        goto cu_fail;
    }
    FfiShampooCuEntry *ent = (FfiShampooCuEntry *)ffi_sid_table_get_or_alloc(&g_ffi_shampoo_cus, sizeof(*ent), sid);
    if (ent == NULL) {
        frc = ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to grow shampoo CUDA context registry");
        goto cu_fail;
    }
    ent->cu = cu;
    *out_cu = cu;
    return RT_FFI_OK;
cu_fail:
    if (cu->reduce) (void)cu->cuMemFree_v2(cu->reduce);
    if (cu->module) (void)cu->cuModuleUnload(cu->module);
    free(cu);
    return frc;
}

static void ffi_shampoo_states_free_if_empty(void) {
    if (g_ffi_shampoo_states_live == 0 && g_ffi_shampoo_states != NULL) {
        free(g_ffi_shampoo_states);
        g_ffi_shampoo_states = NULL;
        g_ffi_shampoo_states_cap = 0;
    }
}

/* Destroys all Shampoo states and any lazy CUDA shampoo context owned by sid (called from alien_ml_ffi_destroy). */
static void ffi_shampoo_cleanup_session(RtState *st, uint64_t sid, bool cuda_abandoned) {
    /* First tear down every Shampoo state belonging to sid in linear O(cap) time (before closing cu). */
    size_t cursor = 0;
    while (g_ffi_shampoo_states != NULL && cursor < g_ffi_shampoo_states_cap) {
        uint64_t batch[66] = {0};
        int64_t n = w8f_sh_state_sweep((uint8_t *)g_ffi_shampoo_states,
                                       (int64_t)(g_ffi_shampoo_states_cap * sizeof(*g_ffi_shampoo_states)),
                                       (int64_t)g_ffi_shampoo_states_cap, (int64_t)cursor, (int64_t)sid,
                                       (uint8_t *)batch, (int64_t)sizeof(batch));
        if (n < 0) break;
        g_ffi_shampoo_states_live = (g_ffi_shampoo_states_live > (size_t)batch[0])
                                        ? (g_ffi_shampoo_states_live - (size_t)batch[0])
                                        : 0;
        for (int64_t i = 0; i < n; ++i) {
            rt_cuda_shampoo_state_t *sp = (rt_cuda_shampoo_state_t *)(uintptr_t)batch[2 + i];
            if (cuda_abandoned) sp->cu = NULL;
            else if (sp->cu != NULL && st != NULL && st->is_cuda) sp->cu->stream = st->cu.stream;
            rt_shampoo_state_destroy(sp);
        }
        if ((size_t)batch[1] <= cursor) break;
        cursor = (size_t)batch[1];
    }
    ffi_shampoo_states_free_if_empty();
    /* Then release the session's lazy CUDA shampoo context, if any. */
    while (g_ffi_shampoo_cus.data != NULL && g_ffi_shampoo_cus.len > 0) {
        uint64_t rem[17] = {0};
        int64_t keep = w8f_sh_sid_compact((uint8_t *)g_ffi_shampoo_cus.data,
                                          (int64_t)(g_ffi_shampoo_cus.len * sizeof(FfiShampooCuEntry)),
                                          (int64_t)g_ffi_shampoo_cus.len, (int64_t)sizeof(FfiShampooCuEntry),
                                          (int64_t)sid, (int64_t)offsetof(FfiShampooCuEntry, cu),
                                          (uint8_t *)rem, (int64_t)sizeof(rem));
        if (keep < 0) break;
        g_ffi_shampoo_cus.len = (size_t)keep;
        if (rem[0] == 0) break;
        for (uint64_t i = 0; i < rem[0]; ++i) {
            rt_cuda_shampoo_t *cu = (rt_cuda_shampoo_t *)(uintptr_t)rem[1 + i];
            if (!cuda_abandoned && cu != NULL && st != NULL && st->is_cuda) cu->stream = st->cu.stream;
            ffi_shampoo_cu_close_one(cu, cuda_abandoned);
        }
    }
    ffi_sid_table_free_if_empty(&g_ffi_shampoo_cus);
}

/* Drops inherited Shampoo state pointers in a fork() child (called from ffi_atfork_child). */
static void ffi_shampoo_fork_reset(void) {
    g_ffi_shampoo_cus = (FfiSidTable){0};
    g_ffi_shampoo_states = NULL;
    g_ffi_shampoo_states_cap = 0;
    g_ffi_shampoo_states_live = 0;
}

/* Looks up a live Shampoo state belonging to the active session sid. */
static FfiShampooStateEntry *ffi_shampoo_lookup_state(uint64_t sid, uint64_t h) {
    int64_t idx = w2gf_as_shampoo_handle_decode((int64_t)h, (int64_t)g_ffi_shampoo_states_cap);
    if (idx < 0 || g_ffi_shampoo_states == NULL) return NULL;
    int64_t ok = w8f_sh_state_lookup((const uint8_t *)g_ffi_shampoo_states,
                                     (int64_t)(g_ffi_shampoo_states_cap * sizeof(*g_ffi_shampoo_states)),
                                     (int64_t)g_ffi_shampoo_states_cap, idx, (int64_t)sid, (int64_t)h);
    return ok < 0 ? NULL : &g_ffi_shampoo_states[(size_t)ok];
}

/* Allocates a free slot in g_ffi_shampoo_states (caller holds g_ffi_mu). */
static int32_t ffi_shampoo_alloc_state_slot(size_t *out_idx) {
    static const uint8_t dummy = 0;
    const uint8_t *base = g_ffi_shampoo_states ? (const uint8_t *)g_ffi_shampoo_states : &dummy;
    int64_t rc = w8f_sh_state_alloc_plan(base, (int64_t)(g_ffi_shampoo_states_cap * sizeof(*g_ffi_shampoo_states)),
                                         (int64_t)g_ffi_shampoo_states_cap, (int64_t)g_ffi_shampoo_next_gen);
    if (rc >= 0) {
        *out_idx = (size_t)rc;
        return RT_FFI_OK;
    }
    if (rc == -2) return ffi_fail(RT_FFI_E_OOM, "ERR_OOM shampoo state generation counter exhausted");
    if (rc == -1 || rc == -3) {
        return ffi_fail(RT_FFI_E_OOM, "ERR_OOM shampoo state table full (%u live states)",
                        (unsigned)FFI_SHAMPOO_MAX_STATES);
    }
    size_t ncap = (size_t)(-rc - 16);
    FfiShampooStateEntry *nb = (FfiShampooStateEntry *)realloc(g_ffi_shampoo_states, ncap * sizeof(*nb));
    if (nb == NULL) {
        return ffi_fail(RT_FFI_E_OOM, "ERR_OOM failed to grow shampoo state table");
    }
    memset(nb + g_ffi_shampoo_states_cap, 0, (ncap - g_ffi_shampoo_states_cap) * sizeof(*nb));
    *out_idx = g_ffi_shampoo_states_cap;
    g_ffi_shampoo_states = nb;
    g_ffi_shampoo_states_cap = ncap;
    return RT_FFI_OK;
}

/* -------------------------------------------------------------------------
 * Common tensor handle, backend, dtype, alignment, and aliasing validators
 * ------------------------------------------------------------------------- */

/* Checks session readiness: not poisoned, supported backend (CPU or CUDA), and not in CUDA Graph capture. */
static int32_t ffi_shampoo_check_session(RtState *st, const char *op) {
    int32_t rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return rc;
#ifndef ALIEN_ML_HAVE_W4A_LEAVES
    return ffi_fail(RT_FFI_E_UNSUPPORTED,
                    "ERR_UNSUPPORTED %s: requires -DALIEN_ML_HAVE_W4A_LEAVES + rt_cuda_shampoo_leaves.o", op);
#else
    int64_t sr = w8f_sh_check_session(st->is_metal ? 1 : 0, st->is_cuda ? 1 : 0,
                                      st->cu.loaded ? 1 : 0, st->cu.is_capturing ? 1 : 0);
    if (sr == 0) return RT_FFI_OK;
    if (sr == 3) return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE %s is not CUDA Graph capturable", op);
    return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED_BACKEND %s: %s", op,
                    sr == 1 ? "Metal backend is not supported" : "CUDA driver not loaded");
#endif
}

/* Shared slot backing validator and overlap helper used by rt_ffi_{shampoo,dist,swish_ln,sm90a_wgmma,fp8_lt}.h. */
static int32_t ffi_common_validate_backing(const RtSlot *s, const char *pfx, const char *name) {
    W2gFfiSlot ws;
    w2gf_pack_slot(&ws, 0, s);
    int64_t v = w2gf_as_validate_backing((const uint8_t *)&ws, (int64_t)sizeof(ws));
    if (v == 0) return RT_FFI_OK;
    return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s %s %s", pfx, name,
                    v == 2 ? "misaligned or null CUDA buffer"
                           : (v == 3 ? "misaligned or null host buffer" : "has malformed tensor backing"));
}

static inline bool ffi_common_slots_overlap(const RtSlot *a, const RtSlot *b) {
    if (!a || !b) return false;
    uint64_t a0 = a->is_cuda ? (uint64_t)a->dev_ptr : (uint64_t)(uintptr_t)a->host_ptr;
    uint64_t b0 = b->is_cuda ? (uint64_t)b->dev_ptr : (uint64_t)(uintptr_t)b->host_ptr;
    return w2gf_as_slots_overlap((int64_t)a0, (int64_t)a->nbytes, a->is_cuda ? 1 : 0,
                                 (int64_t)b0, (int64_t)b->nbytes, b->is_cuda ? 1 : 0) != 0;
}

/* Batch resolves and validates n optimizer tensor handles (optional slots skip lookup when handle == 0). */
static int32_t ffi_shampoo_lookup_batch(RtState *st, const uint64_t *hs, const char *const *roles,
                                        uint32_t mut_mask, uint32_t req_mask, unsigned n,
                                        RtSlot **slots, W2gFfiSlot *ws) {
    static const int32_t ec[6] = {RT_FFI_E_INVAL, RT_FFI_E_INVAL, RT_FFI_E_UNSUPPORTED,
                                  RT_FFI_E_UNSUPPORTED, RT_FFI_E_UNSUPPORTED, RT_FFI_E_DTYPE};
    static const char *const tg[6] = {"ERR_INVALID_ARG", "ERR_INVALID_ARG", "ERR_UNSUPPORTED_BACKEND",
                                      "ERR_UNSUPPORTED_BACKEND", "ERR_INVALID_ARG", "ERR_BAD_DTYPE"};
    static const char *const ms[6] = {RT_MMAP_OP_ERR, "KV pool tensor is not valid for optimizer ops",
                                      "Metal tensor is not supported",
                                      "tensor backend does not match session backend", "tensor is read-only",
                                      "unknown tensor dtype"};
    for (unsigned i = 0; i < n; ++i) {
        slots[i] = NULL;
        if (hs[i] != 0 || ((req_mask & (1u << i)) != 0u)) {
            RtSlot *s = rt_lookup_handle(st, hs[i]);
            if (s == NULL) return ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale or unknown %s handle", roles[i]);
            int64_t fl = (s->is_mmap ? 1 : 0) | (s->is_kv_pool ? 2 : 0) | (s->is_metal ? 4 : 0) |
                         (s->is_cuda ? 8 : 0) | (rt_slot_is_readonly(s) ? 16 : 0);
            int64_t rc = w8f_sh_check_tensor_flags(fl, st->is_cuda ? 1 : 0, (mut_mask & (1u << i)) != 0u ? 1 : 0,
                                                   (int64_t)rt_dtype_size(s->dtype));
            if (rc != 0) {
                int idx = (rc >= 1 && rc <= 6) ? (int)(rc - 1) : 0;
                return ffi_fail(ec[idx], "%s %s: %s", tg[idx], roles[i], ms[idx]);
            }
            int32_t brc = ffi_common_validate_backing(s, "shampoo", roles[i]);
            if (brc != RT_FFI_OK) return brc;
            slots[i] = s;
        }
        w2gf_pack_slot(&ws[i], hs[i], slots[i]);
    }
    return RT_FFI_OK;
}

/* Invalidates CPU weight-pack caches and hybrid-TBE dense fence before mutating slots in place. */
static void ffi_shampoo_invalidate_mutable(RtState *st, const uint64_t *hs, RtSlot *const *slots, size_t n) {
    ht_dense_invalidate(st);
    if (st->is_cuda) return;
    for (size_t i = 0; i < n; ++i) {
        if (slots[i] != NULL && !slots[i]->is_cuda) {
            rt_wpack_invalidate_slot(st, hs[i], slots[i]->host_ptr);
        }
    }
}

/* Finish work before publishing state or allowing callers to switch streams.
 * This protects the borrowed CUDA module and state even when a caller switches
 * to an unrelated stream or destroys the runtime immediately after an update. */
static int32_t ffi_shampoo_finish_cuda(RtState *st, const char *op) {
    if (rt_cuda_sync(st) == CUDA_SUCCESS) return RT_FFI_OK;
    st->poisoned = true;
    return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED %s stream did not complete", op);
}

/* -------------------------------------------------------------------------
 * 1. AdamClippy V3
 * ------------------------------------------------------------------------- */

#define SH_OFF_EQ(A, B, F) (offsetof(A, F) == offsetof(B, F))
#define SH_ADAM_BASE_EQ(A)                                                                            \
    (SH_OFF_EQ(A, rt_adam_clippy_options_t, lr) && SH_OFF_EQ(A, rt_adam_clippy_options_t, beta1) &&  \
     SH_OFF_EQ(A, rt_adam_clippy_options_t, beta2) && SH_OFF_EQ(A, rt_adam_clippy_options_t, eps) && \
     SH_OFF_EQ(A, rt_adam_clippy_options_t, weight_decay) &&                                          \
     SH_OFF_EQ(A, rt_adam_clippy_options_t, grad_scale) &&                                            \
     SH_OFF_EQ(A, rt_adam_clippy_options_t, gamma1) && SH_OFF_EQ(A, rt_adam_clippy_options_t, gamma2) && \
     SH_OFF_EQ(A, rt_adam_clippy_options_t, step))
_Static_assert(sizeof(RtFfiAdamClippyOpts) == 40 && sizeof(rt_adam_clippy_options_t) == 40 &&
                   SH_ADAM_BASE_EQ(RtFfiAdamClippyOpts) && SH_ADAM_BASE_EQ(RtFfiAdamClippyV3Opts) &&
                   sizeof(RtFfiAdamClippyV3Opts) == 48 && sizeof(rt_adam_clippy_v3_options_t) == 48 &&
                   offsetof(rt_adam_clippy_v3_options_t, base) == 0 &&
                   SH_OFF_EQ(RtFfiAdamClippyV3Opts, rt_adam_clippy_v3_options_t, flags) &&
                   SH_OFF_EQ(RtFfiAdamClippyV3Opts, rt_adam_clippy_v3_options_t, reserved) &&
                   sizeof(RtFfiShampooOpts) == 28 && sizeof(rt_shampoo_options_t) == 28 &&
                   SH_OFF_EQ(RtFfiShampooOpts, rt_shampoo_options_t, lr) &&
                   SH_OFF_EQ(RtFfiShampooOpts, rt_shampoo_options_t, beta1) &&
                   SH_OFF_EQ(RtFfiShampooOpts, rt_shampoo_options_t, beta2) &&
                   SH_OFF_EQ(RtFfiShampooOpts, rt_shampoo_options_t, eps) &&
                   SH_OFF_EQ(RtFfiShampooOpts, rt_shampoo_options_t, weight_decay) &&
                   SH_OFF_EQ(RtFfiShampooOpts, rt_shampoo_options_t, graft) &&
                   sizeof(((RtFfiShampooOpts *)0)->graft) == sizeof(((rt_shampoo_options_t *)0)->graft) &&
                   SH_OFF_EQ(RtFfiShampooOpts, rt_shampoo_options_t, root_iterations) &&
                   RT_FFI_ADAM_CLIPPY_FLAG_NONE == RT_ADAM_CLIPPY_FLAG_NONE &&
                   RT_FFI_ADAM_CLIPPY_FLAG_TENSORWISE == RT_ADAM_CLIPPY_FLAG_TENSORWISE &&
                   RT_ADAM_CLIPPY_FLAG_TENSORWISE == 1u,
               "AdamClippy/Shampoo opts C-ABI layout/flags mismatch");
#undef SH_ADAM_BASE_EQ
#undef SH_OFF_EQ

static int32_t ffi_shampoo_enter(RtFfiState *handle, const char *op, RtState **out_st) {
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    if ((rc = ffi_shampoo_check_session(st, op)) != RT_FFI_OK) return ffi_leave(rc);
    *out_st = st;
    return RT_FFI_OK;
}

static int32_t ffi_shampoo_enter_cuda(RtState *st, rt_cuda_shampoo_t **out_cu) {
    if (!ffi_join_async_if_pending(st)) {
        return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async plan join failed");
    }
    return out_cu ? ffi_shampoo_cu_ensure(st, g_ffi_active_slot->session_id, out_cu) : RT_FFI_OK;
}

static int32_t ffi_adam_clippy_step_impl(RtFfiState *handle, uint64_t weights_h, uint64_t shadow_h, uint64_t grad_h,
                                         uint64_t m_h, uint64_t v_h, uint64_t v_max_h,
                                         const rt_adam_clippy_v3_options_t *v3, const char *op) {
    RtState *st = NULL;
    int32_t rc = ffi_shampoo_enter(handle, op, &st);
    if (rc != RT_FFI_OK) return rc;
    if (v3 == NULL) return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s: NULL opts", op));

    const uint64_t hs[6] = {weights_h, grad_h, m_h, v_h, shadow_h, v_max_h};
    static const char *const roles[6] = {"weights", "grad", "m", "v", "shadow", "v_max"};
    RtSlot *sl[6] = {0};
    W2gFfiSlot ws[6];
    if ((rc = ffi_shampoo_lookup_batch(st, hs, roles, 0x3Du, 0x0Fu, 6u, sl, ws)) != RT_FFI_OK) return ffi_leave(rc);
    W2gFfiOut vout = {0};
    int64_t vrc = w2gf_as_adam_validate_slots((const uint8_t *)ws, (int64_t)sizeof(ws),
                                              (uint8_t *)&vout, (int64_t)sizeof(vout));
    if (vrc != 0) {
        if (vrc <= 5) return ffi_leave(ffi_fail(RT_FFI_E_DTYPE, "ERR_BAD_DTYPE %s: invalid tensor dtype (%d)", op, (int)vrc));
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s: %s", op,
                                  vrc == 6 ? "element count out of uint32 range"
                                           : (vrc == 7 ? "tensor numel mismatch" : "buffers must not alias")));
    }
    rt_shampoo_dtype_t gdt = (rt_shampoo_dtype_t)vout.v0;
    uint32_t count = (uint32_t)vout.v1;
    if (!rt_shampoo_adam_v3_valid(gdt, v3)) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL,
                                  "ERR_INVALID_ARG %s: invalid hyperparameters or flags (check step>=1, "
                                  "lr/wd/grad_scale/gamma>=0, 0<=beta1<1, 0<=beta2<=1, eps>0, finite, reserved==0)",
                                  op));
    }

    uint64_t mut_hs[5] = {weights_h, m_h, v_h, shadow_h, v_max_h};
    RtSlot *mut_slots[5] = {sl[0], sl[2], sl[3], sl[4], sl[5]};
    ffi_shampoo_invalidate_mutable(st, mut_hs, mut_slots, 5);

    if (st->is_cuda) {
        rt_cuda_shampoo_t *cu = NULL;
        if ((rc = ffi_shampoo_enter_cuda(st, &cu)) != RT_FFI_OK) return ffi_leave(rc);
        rt_shampoo_status_t sr = rt_cuda_adam_clippy_v3_step(
            cu, sl[0]->dev_ptr, sl[4] ? sl[4]->dev_ptr : 0, sl[1]->dev_ptr, sl[2]->dev_ptr, sl[3]->dev_ptr,
            sl[5] ? sl[5]->dev_ptr : 0, count, gdt, v3);
        if (count > 0) {
            if (sr == RT_SHAMPOO_OK) st->cuda_launches += (uint64_t)w8f_sh_adam_launch_count(count, v3->flags);
            rc = ffi_shampoo_finish_cuda(st, op);
            if (rc != RT_FFI_OK) return ffi_leave(rc);
        }
        return ffi_leave(ffi_shampoo_map_status(sr, op));
    }
    rt_shampoo_status_t sr = rt_cpu_adam_clippy_v3_step(
        (float *)sl[0]->host_ptr, sl[4] ? (uint16_t *)sl[4]->host_ptr : NULL, sl[1]->host_ptr,
        (float *)sl[2]->host_ptr, (float *)sl[3]->host_ptr, sl[5] ? (float *)sl[5]->host_ptr : NULL, count, gdt, v3);
    return ffi_leave(ffi_shampoo_map_status(sr, op));
}

static int32_t ffi_adam_pack_and_step(RtFfiState *handle, uint64_t wh, uint64_t sh, uint64_t gh, uint64_t mh,
                                      uint64_t vh, uint64_t vmh, const void *opts, size_t sz, int64_t is_v3,
                                      const char *op) {
    rt_adam_clippy_v3_options_t v3;
    const rt_adam_clippy_v3_options_t *vp =
        (opts && w8f_sh_pack_adam_opts((const uint8_t *)opts, (int64_t)sz, is_v3, (uint8_t *)&v3, (int64_t)sizeof(v3)) == 0)
            ? &v3
            : NULL;
    return ffi_adam_clippy_step_impl(handle, wh, sh, gh, mh, vh, vmh, vp, op);
}

RT_FFI_API int32_t alien_ml_ffi_adam_clippy_step(RtFfiState *handle, uint64_t weights_h, uint64_t shadow_h,
                                                 uint64_t grad_h, uint64_t m_h, uint64_t v_h, uint64_t v_max_h,
                                                 const RtFfiAdamClippyOpts *opts) {
    return ffi_adam_pack_and_step(handle, weights_h, shadow_h, grad_h, m_h, v_h, v_max_h, opts, sizeof(*opts), 0,
                                  "adam_clippy_step");
}

RT_FFI_API int32_t alien_ml_ffi_adam_clippy_v3_step(RtFfiState *handle, uint64_t weights_h, uint64_t shadow_h,
                                                    uint64_t grad_h, uint64_t m_h, uint64_t v_h, uint64_t v_max_h,
                                                    const RtFfiAdamClippyV3Opts *opts) {
    return ffi_adam_pack_and_step(handle, weights_h, shadow_h, grad_h, m_h, v_h, v_max_h, opts, sizeof(*opts), 1,
                                  "adam_clippy_v3_step");
}

/* -------------------------------------------------------------------------
 * 2. Distributed Shampoo state create / step / destroy
 * ------------------------------------------------------------------------- */

RT_FFI_API int32_t alien_ml_ffi_shampoo_create(RtFfiState *handle, uint32_t rows, uint32_t cols, uint32_t block,
                                               uint32_t rank, uint32_t world, uint64_t *out_shampoo_h) {
    if (out_shampoo_h == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG shampoo_create: NULL out_shampoo_h");
    *out_shampoo_h = 0;
    RtState *st = NULL;
    int32_t rc = ffi_shampoo_enter(handle, "shampoo_create", &st);
    if (rc != RT_FFI_OK) return rc;

    int64_t eff_b = w2gf_as_shampoo_create_check(rows, cols, block, rank, world, (int64_t)RT_MAX_SLOT_BYTES);
    if (eff_b <= 0) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG shampoo_create: invalid rows/cols/block/rank/world"));
    }
    uint32_t eff_block = (uint32_t)eff_b;
    size_t idx = 0;
    if ((rc = ffi_shampoo_alloc_state_slot(&idx)) != RT_FFI_OK) return ffi_leave(rc);

    rt_cuda_shampoo_t *cu = NULL;
    if (st->is_cuda && (rc = ffi_shampoo_enter_cuda(st, &cu)) != RT_FFI_OK) return ffi_leave(rc);

    rt_cuda_shampoo_state_t *s = NULL;
    rt_shampoo_status_t sr = rt_shampoo_state_init(&s, cu, rows, cols, eff_block, rank, world);
    if (sr != RT_SHAMPOO_OK) return ffi_leave(ffi_shampoo_map_status(sr, "shampoo_create"));

    if (cu != NULL && s->dev_state != 0) {
        rc = ffi_shampoo_finish_cuda(st, "shampoo_create");
        if (rc != RT_FFI_OK) {
            s->cu = NULL; /* An unsuccessful drain cannot prove the device buffers are idle. */
            rt_shampoo_state_destroy(s);
            return ffi_leave(rc);
        }
    }

    uint64_t gen = g_ffi_shampoo_next_gen + 1u;
    FfiShampooStateEntry init = {true, st->is_cuda, g_ffi_active_slot->session_id, gen, rows, cols, eff_block,
                                 rank, world, s};
    if (w8f_sh_state_publish((uint8_t *)g_ffi_shampoo_states,
                             (int64_t)(g_ffi_shampoo_states_cap * sizeof(*g_ffi_shampoo_states)),
                             (int64_t)g_ffi_shampoo_states_cap, (int64_t)idx,
                             (const uint8_t *)&init, (int64_t)sizeof(init)) != 0) {
        rt_shampoo_state_destroy(s);
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INTERNAL shampoo_create: failed to publish state slot"));
    }
    g_ffi_shampoo_next_gen = gen;
    g_ffi_shampoo_states_live++;
    *out_shampoo_h = (uint64_t)w2gf_as_shampoo_handle_make((int64_t)idx, (int64_t)gen);
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_ffi_shampoo_step(RtFfiState *handle, uint64_t shampoo_h, uint64_t weights_h,
                                             uint64_t grad_h, const RtFfiShampooOpts *opts) {
    if (opts == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG shampoo_step: NULL opts");
    RtState *st = NULL;
    int32_t rc = ffi_shampoo_enter(handle, "shampoo_step", &st);
    if (rc != RT_FFI_OK) return rc;

    FfiShampooStateEntry *e = ffi_shampoo_lookup_state(g_ffi_active_slot->session_id, shampoo_h);
    if (e == NULL) return ffi_leave(ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale or foreign shampoo state handle"));
    if (e->is_cuda != st->is_cuda) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED_BACKEND shampoo state backend mismatch"));
    }
    if (e->state->failed) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL,
                                  "ERR_INVALID_ARG shampoo_step: state previously failed; destroy and recreate"));
    }

    const uint64_t hs[2] = {weights_h, grad_h};
    static const char *const roles[2] = {"weights", "grad"};
    RtSlot *sl[2] = {0};
    W2gFfiSlot ws[2];
    if ((rc = ffi_shampoo_lookup_batch(st, hs, roles, 0x01u, 0x03u, 2u, sl, ws)) != RT_FFI_OK) return ffi_leave(rc);
    int64_t vrc = w2gf_as_shampoo_step_validate((const uint8_t *)ws, (int64_t)sizeof(ws),
                                                (int64_t)e->rows, (int64_t)e->cols, (int64_t)opts->graft);
    if (vrc != 0) {
        if (vrc == 1) return ffi_leave(ffi_fail(RT_FFI_E_DTYPE, "ERR_BAD_DTYPE shampoo_step: weights and grad must be f32"));
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG shampoo_step: %s",
                                  vrc == 2 ? "tensor shape mismatch"
                                           : (vrc == 3 ? "weights and grad must not alias" : "unknown graft mode")));
    }
    rt_shampoo_options_t so;
    if (w8f_sh_pack_shampoo_opts((const uint8_t *)opts, (int64_t)sizeof(*opts), (uint8_t *)&so, (int64_t)sizeof(so)) != 0) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG shampoo_step: failed to pack options"));
    }
    if (!rt_shampoo_step_valid(e->state, &so)) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL,
                                  "ERR_INVALID_ARG shampoo_step: invalid hyperparameters or changed beta/graft"));
    }

    ffi_shampoo_invalidate_mutable(st, &weights_h, &sl[0], 1);

    if (st->is_cuda) {
        if ((rc = ffi_shampoo_enter_cuda(st, NULL)) != RT_FFI_OK) return ffi_leave(rc);
        e->state->cu->stream = st->cu.stream;
        rt_shampoo_status_t sr = rt_cuda_shampoo_step(e->state, sl[0]->dev_ptr, sl[1]->dev_ptr, &so);
        if (sr == RT_SHAMPOO_OK && e->state->count > 0) st->cuda_launches++;
        if (sr == RT_SHAMPOO_BACKEND) {
            rc = ffi_shampoo_finish_cuda(st, "shampoo_step");
            if (rc != RT_FFI_OK) return ffi_leave(rc);
        }
        return ffi_leave(ffi_shampoo_map_status(sr, "shampoo_step"));
    }
    rt_shampoo_status_t sr = rt_cpu_shampoo_step(e->state, (float *)sl[0]->host_ptr, (const float *)sl[1]->host_ptr, &so);
    return ffi_leave(ffi_shampoo_map_status(sr, "shampoo_step"));
}

RT_FFI_API int32_t alien_ml_ffi_shampoo_destroy(RtFfiState *handle, uint64_t shampoo_h) {
    RtState *st = NULL;
    int32_t rc = ffi_shampoo_enter(handle, "shampoo_destroy", &st);
    if (rc != RT_FFI_OK) return rc;

    FfiShampooStateEntry *e = ffi_shampoo_lookup_state(g_ffi_active_slot->session_id, shampoo_h);
    if (e == NULL) return ffi_leave(ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale or foreign shampoo state handle"));
    if (e->state->cu != NULL && st->is_cuda) e->state->cu->stream = st->cu.stream;
    rt_shampoo_state_destroy(e->state);
    e->state = NULL;
    e->in_use = false;
    e->sid = 0;
    if (g_ffi_shampoo_states_live > 0) g_ffi_shampoo_states_live--;
    ffi_shampoo_states_free_if_empty();
    return ffi_leave(RT_FFI_OK);
}

/* -------------------------------------------------------------------------
 * 3. Indexed RowwiseAdagrad
 * ------------------------------------------------------------------------- */

RT_FFI_API int32_t alien_ml_ffi_rowwise_adagrad_step(RtFfiState *handle, uint64_t weights_h, uint64_t acc_h,
                                                     uint64_t indices_h, uint64_t grad_h,
                                                     uint32_t rows, uint32_t cols, uint32_t count,
                                                     float lr, float eps, float weight_decay) {
    RtState *st = NULL;
    int32_t rc = ffi_shampoo_enter(handle, "rowwise_adagrad_step", &st);
    if (rc != RT_FFI_OK) return rc;

    const uint64_t hs[4] = {weights_h, acc_h, indices_h, grad_h};
    static const char *const roles[4] = {"weights", "acc", "indices", "grad"};
    RtSlot *sl[4] = {0};
    W2gFfiSlot ws[4];
    if ((rc = ffi_shampoo_lookup_batch(st, hs, roles, 0x03u, 0x0Fu, 4u, sl, ws)) != RT_FFI_OK) return ffi_leave(rc);
    W2gFfiOut vout = {0};
    int64_t rc_arg = (int64_t)(((uint64_t)rows << 32) | (uint64_t)cols);
    int64_t vrc = w2gf_as_rowwise_validate_slots((const uint8_t *)ws, (int64_t)sizeof(ws), rc_arg,
                                                 (int64_t)count, (uint8_t *)&vout, (int64_t)sizeof(vout));
    if (vrc != 0) {
        if (vrc <= 4) return ffi_leave(ffi_fail(RT_FFI_E_DTYPE, "ERR_BAD_DTYPE rowwise_adagrad_step: bad dtype (%d)", (int)vrc));
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG rowwise_adagrad_step: invalid shape or aliasing (%d)", (int)vrc));
    }
    rt_shampoo_dtype_t wt = (rt_shampoo_dtype_t)vout.v0, gt = (rt_shampoo_dtype_t)vout.v1;
    if (!rt_shampoo_sparse_valid(rows, cols, count, wt, gt, lr, eps, weight_decay)) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL,
                                  "ERR_INVALID_ARG rowwise_adagrad_step: invalid dimensions or hyperparameters"));
    }

    ffi_shampoo_invalidate_mutable(st, hs, sl, 2);

    if (st->is_cuda) {
        rt_cuda_shampoo_t *cu = NULL;
        if ((rc = ffi_shampoo_enter_cuda(st, &cu)) != RT_FFI_OK) return ffi_leave(rc);
        rt_shampoo_status_t sr = rt_cuda_rowwise_adagrad_sparse(
            cu, sl[0]->dev_ptr, sl[1]->dev_ptr, sl[2]->dev_ptr, sl[3]->dev_ptr, rows, cols, count, wt, gt, lr, eps, weight_decay);
        if (count > 0) {
            if (sr == RT_SHAMPOO_OK) st->cuda_launches++;
            if ((rc = ffi_shampoo_finish_cuda(st, "rowwise_adagrad_step")) != RT_FFI_OK) return ffi_leave(rc);
        }
        return ffi_leave(ffi_shampoo_map_status(sr, "rowwise_adagrad_step"));
    }
    rt_shampoo_status_t sr = rt_cpu_rowwise_adagrad(
        sl[0]->host_ptr, (float *)sl[1]->host_ptr, (const uint32_t *)sl[2]->host_ptr, sl[3]->host_ptr,
        rows, cols, count, wt, gt, lr, eps, weight_decay);
    return ffi_leave(ffi_shampoo_map_status(sr, "rowwise_adagrad_step"));
}

/* Read-only diagnostic for Pure-Alien C-ABI teardown tests verifying empty/freed registries. */
RT_FFI_API void alien_ml_test_shampoo_reg_stats(int64_t *live_states, int64_t *states_alloc,
                                                int64_t *cu_len, int64_t *cu_alloc) {
    pthread_mutex_lock(&g_ffi_mu);
    if (live_states) *live_states = (int64_t)g_ffi_shampoo_states_live;
    if (states_alloc) *states_alloc = g_ffi_shampoo_states != NULL ? 1 : 0;
    if (cu_len) *cu_len = (int64_t)g_ffi_shampoo_cus.len;
    if (cu_alloc) *cu_alloc = g_ffi_shampoo_cus.data != NULL ? 1 : 0;
    pthread_mutex_unlock(&g_ffi_mu);
}

/* Optimizer FFI selftest (CPU + CUDA mock + 4-thread concurrent + mmap + capture refusal)
 * retired to Pure-Alien C-ABI in tests/ml/ffi/m14_shampoo_ffi_test.aln (Wave 8F). */
#endif /* ALIEN_ML_RT_FFI_SHAMPOO_H */
