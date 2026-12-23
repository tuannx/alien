#ifndef ALIEN_ML_RT_CUBLASLT_FP4_H
#define ALIEN_ML_RT_CUBLASLT_FP4_H

/* Native Blackwell (sm_100 / sm_103) Hardware FP4 (NVFP4 & MXFP4) cuBLASLt 13+ Engine,
 * Fused BF16->NVFP4 Quant+Swizzle, 4-Rows/Warp HBM3e NVFP4 GEMV, and Wide BF16 RMSNorm (D <= 65536).
 *
 * Pure-Alien PTX overlay (rt_cublaslt_fp4_ptx.h) is emitted at build time by
 * ext/ml/kernels/emit_ml_ptx.aln from ext/ml/kernels/emit_cublaslt_fp4.aln
 * (9 .visible .entry kernels, PTX 7.0 sm_80, 0 .local, 0 spills, 0 B stack on sm_80..sm_103a).
 *
 * Verbs:
 *   FP4_LT_PREPARE
 *   FP4_LT_GEMM mode a b sa sb c|0 d M N K alpha beta
 *     (M >= 1; when M % 16 != 0, A/D/C buffers must be allocated for ceil16(M) rows and
 *      FP4_QUANT_NVFP4 zero-pads SFA rows >= M so Blackwell tcgen05 computes exact rows 0..M-1)
 *   FP4_SWIZZLE_SF mode sf_in sf_out rows K [exp_shift]
 *   FP4_QUANT_NVFP4 x q sf_swiz s2|0 M K
 *   FP4_SWIGLU_QUANT_NVFP4 ff q sf_swiz M F
 *   FP4_RESIDUAL_RMSNORM_QUANT_NVFP4 x r|0 w|0 xs|0 q sf_swiz M D eps
 */

#include <dlfcn.h>
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define RT_FP4_CUDA_R_4F_E2M1            ((cudaDataType_t)33)
#define RT_FP4_LT_SCALE_VEC16_UE4M3      1
#define RT_FP4_LT_SCALE_VEC32_UE8M0      2
#define RT_FP4_DESC_A_SCALE_POINTER      17
#define RT_FP4_DESC_B_SCALE_POINTER      18
#define RT_FP4_DESC_A_SCALE_MODE         31
#define RT_FP4_DESC_B_SCALE_MODE         32
#define RT_FP4_LT_CACHE_SIZE             128
#define RT_FP4_LT_HEUR_MAX               64
#define RT_FP4_LT_WORKSPACE_BYTES        ((size_t)256 * 1024 * 1024)
#define RT_FP4_LT_TUNE_BUDGET_NS         UINT64_C(800000000)

#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cublaslt_fp4_ptx.h"
#endif

typedef struct {
    int m, n, k, d_cu_dt, scale_mode, has_c;
} RtFp4LtKey;

typedef struct {
    uint64_t used;
    RtFp4LtKey key;
    RtLtOp op;
    RtLtLayout la, lb, lc;
    RtLtAlgo algo, no_ws_algo, det_algo;
    size_t ws_bytes, det_ws_bytes;
    bool valid, has_no_ws, tuned;
} RtFp4LtEntry;

typedef struct {
    bool initialized, has_hw_fp4, ptx_failed;
    int cc_major, cc_minor;
    size_t lt_version, ws_cap_bytes;
    CUmodule mod;
    CUfunction fn_gemv_m1_fast, fn_swizzle_e4m3, fn_mxfp4_to_nv_sf;
    CUfunction fn_quant_nvfp4, fn_quant_nvfp4_small_m, fn_rmsnorm_wide_bf16;
    CUfunction fn_swiglu_quant_nvfp4, fn_swiglu_quant_small_m, fn_res_rmsnorm_quant_nvfp4;
    RtLtPreference pref, no_ws_pref;
    CUdeviceptr ws_eager, ws_graph;
    CUevent ev_start, ev_stop;
    uint64_t clock;
    uint16_t cache_ht[256];
    RtFp4LtEntry cache[RT_FP4_LT_CACHE_SIZE];
} RtFp4LtState;

/* Pinned flat layouts matching Fp4Slot / Fp4Key / Fp4CacheMeta / Fp4TuneCfg / Fp4Args / Fp4Plan. */
typedef struct {
    int64_t dev_ptr, numel, nbytes, alloc_bytes, dtype, flags, slot_id;
} RtFp4SlotDesc;
typedef struct {
    int64_t stride, used_off, key_off, cap, slot_idx, is_hit;
    RtFp4LtKey key;
} RtFp4CacheMeta;
typedef struct {
    int64_t eligible, tune_bytes, prewarm, probe_rep, final_rep, ensure_first;
} RtFp4TuneCfg;
typedef struct {
    int64_t op, phase, d[8];
} RtFp4ArgsDesc;
typedef struct {
    int64_t err_code, fn_idx, gx, aux[8];
} RtFp4PlanDesc;
typedef struct {
    int32_t idx[4];
    uint32_t ms[4];
} RtFp4Top4;

#define RT_O(T, f, v) (offsetof(T, f) == (v))
_Static_assert(sizeof(RtFp4LtKey) == 24 && RT_O(RtFp4LtKey, m, 0) && RT_O(RtFp4LtKey, n, 4) && RT_O(RtFp4LtKey, k, 8) &&
                   RT_O(RtFp4LtKey, d_cu_dt, 12) && RT_O(RtFp4LtKey, scale_mode, 16) && RT_O(RtFp4LtKey, has_c, 20) &&
                   sizeof(RtFp4LtEntry) == 280 && RT_O(RtFp4LtEntry, algo, 64) && RT_O(RtFp4LtEntry, no_ws_algo, 128) &&
                   RT_O(RtFp4LtEntry, det_algo, 192) && RT_O(RtFp4LtEntry, ws_bytes, 256) &&
                   RT_O(RtFp4LtEntry, det_ws_bytes, 264) && RT_O(RtFp4LtEntry, valid, 272) &&
                   RT_O(RtFp4LtEntry, has_no_ws, 273) && sizeof(RtLtHeuristic) == 96 &&
                   RT_O(RtLtHeuristic, workspace_size, 64) && RT_O(RtLtHeuristic, state, 72) &&
                   CUBLAS_STATUS_SUCCESS == 0 && RT_FP4_LT_HEUR_MAX == 64 && RT_FP4_LT_WORKSPACE_BYTES == 268435456u &&
                   RT_FP4_CUDA_R_4F_E2M1 == 33 && RT_FP4_DESC_A_SCALE_POINTER == 17 &&
                   RT_FP4_DESC_B_SCALE_POINTER == 18 && RT_FP4_DESC_A_SCALE_MODE == 31 && RT_FP4_DESC_B_SCALE_MODE == 32 &&
                   sizeof(RtFp4SlotDesc) == 56 && RT_O(RtFp4SlotDesc, flags, 40) && RT_O(RtFp4SlotDesc, slot_id, 48) &&
                   sizeof(RtFp4CacheMeta) == 72 && RT_O(RtFp4CacheMeta, key, 48) && sizeof(RtFp4TuneCfg) == 48 &&
                   RT_O(RtFp4TuneCfg, ensure_first, 40) && sizeof(RtFp4ArgsDesc) == 80 && RT_O(RtFp4ArgsDesc, d, 16) &&
                   sizeof(RtFp4PlanDesc) == 88 && RT_O(RtFp4PlanDesc, aux, 24) && sizeof(RtFp4Top4) == 32 &&
                   RT_O(RtFp4Top4, ms, 16),
               "RtFp4 ABI");
#undef RT_O

#ifndef ALIEN_ML_HAVE_W8A_CUBLAS_LEAVES
#error "ext/ml/rt_cublaslt_fp4.h requires Wave 8A freestanding Alien-S leaves (-DALIEN_ML_HAVE_W8A_CUBLAS_LEAVES and rt_w8a_cublas_leaves_{a,b,c}.o)"
#endif
#ifndef ALIEN_ML_HAVE_W3B_LEAVES
#error "rt_cublaslt_fp4.h requires -DALIEN_ML_HAVE_W3B_LEAVES and ext/ml/kernels/rt_cublaslt_fp4_leaves.o"
#endif

extern int64_t w8a_fp4_init_caps(int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp4_desc_plan(const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp4_heur_scan(const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp4_entry_commit(uint8_t *, int64_t, const uint8_t *, int64_t, const uint8_t *, int64_t, const uint8_t *, int64_t);
extern int64_t w8a_fp4_ws_select(int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8a_fp4_parse_tokens(const uint8_t *, int64_t, const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t fp4_as_verb_id(const uint8_t *, int64_t, int64_t);
extern int64_t fp4_as_parse_mode(const uint8_t *, int64_t);
extern int64_t fp4_as_slot_overlap(const uint8_t *, int64_t, const uint8_t *, int64_t);
extern int64_t fp4_as_cache_lookup(const uint8_t *, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t fp4_as_tune_cfg(int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t fp4_as_top4_insert(uint8_t *, int64_t, int64_t, int64_t, int64_t);
extern int64_t fp4_as_top4_ensure(uint8_t *, int64_t, int64_t, int64_t);
extern int64_t fp4_as_median3_u32(int64_t, int64_t, int64_t);
extern int64_t fp4_as_plan_op(const uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t);

static inline void rt_fp4_pack_slot(const RtSlot *s, RtFp4SlotDesc *d) {
    if (!s) {
        memset(d, 0, sizeof(*d));
        return;
    }
    d->dev_ptr = (int64_t)(uint64_t)s->dev_ptr;
    d->numel = s->numel;
    d->nbytes = (int64_t)(uint64_t)s->nbytes;
    d->alloc_bytes = (int64_t)(uint64_t)s->alloc_bytes;
    d->dtype = (int64_t)s->dtype;
    d->flags = 1 | (s->is_cuda ? 2 : 0);
    d->slot_id = (int64_t)(uintptr_t)s;
}

static inline bool rt_fp4_parse_toks(char **a, int count, uint64_t u64_mask, int64_t *vals) {
    uint8_t buf[256];
    RtLtTokSpan sp[10];
    if (count <= 0 || count > 10) return false;
    uint32_t pos = rt_lt_pack_tok_spans(a, 0, count, buf, sizeof(buf), sp);
    return w8a_fp4_parse_tokens(buf, (int64_t)pos, (const uint8_t *)sp, (int64_t)((size_t)count * sizeof(sp[0])),
                                (int64_t)u64_mask, (int64_t)count, (uint8_t *)vals,
                                (int64_t)((size_t)count * sizeof(int64_t))) == 1;
}

static inline void rt_fp4_resolve_slots(RtState *st, const int64_t *hs, int n, uint32_t opt_mask, RtSlot **ss,
                                        RtFp4SlotDesc *sl) {
    for (int i = 0; i < n; ++i) {
        uint64_t h = (uint64_t)hs[i];
        ss[i] = ((opt_mask & (1u << i)) && h == 0) ? NULL : rt_lookup_handle(st, h);
        rt_fp4_pack_slot(ss[i], &sl[i]);
    }
}

static inline uint64_t rt_fp4_now_ns(void) { return rt_lt_monotonic_ns(); }

static inline void rt_fp4_entry_destroy(struct RtCublasLt *lt, RtFp4LtEntry *e) {
    if (!lt || !e) return;
    if (e->la) lt->layout_destroy(e->la);
    if (e->lb) lt->layout_destroy(e->lb);
    if (e->lc) lt->layout_destroy(e->lc);
    if (e->op) lt->op_destroy(e->op);
    memset(e, 0, sizeof(*e));
}

static inline void rt_fp4_lt_shutdown(void *vst) {
    RtState *st = (RtState *)vst;
    if (!st || !st->fp4_lt_state) return;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    if (st->cublaslt && st->cublaslt->handle) {
#if defined(__linux__)
        if (!st->cu.is_mock && st->cublaslt->destroy) {
            Dl_info dli;
            memset(&dli, 0, sizeof(dli));
            if (dladdr((void *)(uintptr_t)st->cublaslt->destroy, &dli) && dli.dli_fname && dli.dli_fname[0]) {
                void *pin = dlopen(dli.dli_fname, RTLD_LAZY | RTLD_NOLOAD | RTLD_NODELETE);
                if (pin) dlclose(pin);
            }
        }
#endif
        for (int i = 0; i < RT_FP4_LT_CACHE_SIZE; ++i)
            rt_fp4_entry_destroy(st->cublaslt, &fs->cache[i]);
        if (fs->pref) { st->cublaslt->pref_destroy(fs->pref); fs->pref = NULL; }
        if (fs->no_ws_pref) { st->cublaslt->pref_destroy(fs->no_ws_pref); fs->no_ws_pref = NULL; }
    }
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    if (st->cu.loaded && !st->poisoned && !cap_blocked) {
        if (fs->ws_eager && st->cu.cuMemFree_v2) { (void)st->cu.cuMemFree_v2(fs->ws_eager); fs->ws_eager = 0; }
        if (fs->ws_graph && st->cu.cuMemFree_v2) { (void)st->cu.cuMemFree_v2(fs->ws_graph); fs->ws_graph = 0; }
        if (fs->ev_start && st->cu.cuEventDestroy_v2) { (void)st->cu.cuEventDestroy_v2(fs->ev_start); fs->ev_start = NULL; }
        if (fs->ev_stop && st->cu.cuEventDestroy_v2) { (void)st->cu.cuEventDestroy_v2(fs->ev_stop); fs->ev_stop = NULL; }
        if (fs->mod && st->cu.cuModuleUnload) { (void)st->cu.cuModuleUnload(fs->mod); fs->mod = NULL; }
    } else if (cap_blocked && fs->mod) {
        (void)rt_cublas_defer_stuck_handle((void *)fs->mod);
        fs->mod = NULL;
    }
    free(fs);
    st->fp4_lt_state = NULL;
}

static inline bool rt_fp4_lt_ensure_ptx(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_mock)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_UNSUPPORTED",
                          "FP4 Blackwell kernels require a physical CUDA device");
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    if (fs && fs->mod) return true;
    if (fs && fs->ptx_failed)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "FP4 PTX module is unavailable (an earlier load failed)");
    if (st->cu.is_capturing)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CAPTURE", "call FP4_LT_PREPARE before CUDA Graph capture");
    int maj = 0, min_cc = 0;
    if (!st->cu.cuDeviceGetAttribute || st->cu.cuDeviceGetAttribute(&maj, 75, st->cu.dev) != CUDA_SUCCESS || maj < 8)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "FP4 kernels require sm_80 or newer");
    (void)st->cu.cuDeviceGetAttribute(&min_cc, 76, st->cu.dev);
    if (!fs) {
        fs = (RtFp4LtState *)calloc(1, sizeof(*fs));
        if (!fs) return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "FP4 state host OOM");
        st->fp4_lt_state = fs;
        st->fp4_lt_teardown = rt_fp4_lt_shutdown;
    }
    fs->cc_major = maj;
    fs->cc_minor = min_cc;
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    fs->ptx_failed = true;
    return rt_op_errf(errcode, errbuf, errsz, "ERR_NO_CUDA", "FP4 Blackwell runtime built without generated PTX overlay");
#else
    CUmodule mod = NULL;
    CUresult cr = st->cu.cuModuleLoadDataEx(&mod, RT_FP4_BLACKWELL_PTX, 0, NULL, NULL);
    if (cr != CUDA_SUCCESS || !mod) {
        fs->ptx_failed = true;
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "FP4 PTX load failed: %d", (int)cr);
    }
    static const struct {
        size_t off;
        const char *name;
    } fns[9] = {{offsetof(RtFp4LtState, fn_gemv_m1_fast), "alien_nvfp4_gemv_m1_fast"},
                {offsetof(RtFp4LtState, fn_swizzle_e4m3), "alien_fp4_swizzle_e4m3"},
                {offsetof(RtFp4LtState, fn_mxfp4_to_nv_sf), "alien_fp4_mxfp4_to_nv_sf"},
                {offsetof(RtFp4LtState, fn_quant_nvfp4), "alien_fp4_quant_nvfp4"},
                {offsetof(RtFp4LtState, fn_quant_nvfp4_small_m), "alien_fp4_quant_nvfp4_small_m"},
                {offsetof(RtFp4LtState, fn_rmsnorm_wide_bf16), "alien_rmsnorm_wide_bf16"},
                {offsetof(RtFp4LtState, fn_swiglu_quant_nvfp4), "alien_fp4_swiglu_quant_nvfp4"},
                {offsetof(RtFp4LtState, fn_swiglu_quant_small_m), "alien_fp4_swiglu_quant_small_m"},
                {offsetof(RtFp4LtState, fn_res_rmsnorm_quant_nvfp4), "alien_fp4_res_rmsnorm_quant_nvfp4"}};
    for (int i = 0; i < 9; ++i) {
        if (st->cu.cuModuleGetFunction((CUfunction *)((uint8_t *)fs + fns[i].off), mod, fns[i].name) != CUDA_SUCCESS) {
            (void)st->cu.cuModuleUnload(mod);
            fs->ptx_failed = true;
            return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "FP4 PTX kernel lookup failed");
        }
    }
    fs->mod = mod;
    return true;
#endif
}

static inline bool rt_fp4_launch_1d(RtState *st, CUfunction fn, unsigned gx, unsigned bx, void **params,
                                    const char *tag, char *ec, char *eb, size_t ez) {
    CUresult cr = st->cu.cuLaunchKernel(fn, gx, 1u, 1u, bx, 1u, 1u, 0u, st->cu.stream, params, NULL);
    if (cr != CUDA_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return rt_op_errf(ec, eb, ez, "ERR_CUDA", "%s launch failed: %d", tag, (int)cr);
    }
    st->cuda_launches++;
    return true;
}

static inline bool rt_fp4_lt_ensure_init(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_fp4_lt_ensure_ptx(st, errcode, errbuf, errsz)) return false;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    if (fs->initialized) return true;
    if (st->cu.is_capturing)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CAPTURE", "call FP4_LT_PREPARE before CUDA Graph capture");
    if (!st->cublaslt) {
        char eb[256] = {0};
        (void)rt_cublaslt_init(st, eb, sizeof(eb));
    }
    if (!st->cublaslt || !st->cublaslt->handle)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "FP4_LT_GEMM requires libcublasLt (CUDA 12.8+)");
    struct RtCublasLt *lt = st->cublaslt;
    typedef size_t (*FnLtVer)(void);
    FnLtVer fn_ver = (FnLtVer)dlsym(lt->lib, "cublasLtGetVersion");
    fs->lt_version = fn_ver ? fn_ver() : 0;
    size_t ws_try[3] = {0, 0, 0};
    fs->has_hw_fp4 = w8a_fp4_init_caps(fs->cc_major, (int64_t)fs->lt_version, (uint8_t *)ws_try, sizeof(ws_try)) != 0;
    if (fs->has_hw_fp4 && (!fs->ws_eager || !fs->ws_graph)) {
        size_t chosen = 0;
        for (int ti = 0; ti < 3 && chosen == 0; ++ti) {
            CUdeviceptr we = 0, wg = 0;
            if (st->cu.cuMemAlloc_v2(&we, ws_try[ti]) != CUDA_SUCCESS || !we) continue;
            if (st->cu.cuMemAlloc_v2(&wg, ws_try[ti]) == CUDA_SUCCESS && wg) {
                if (fs->ws_eager) (void)st->cu.cuMemFree_v2(fs->ws_eager);
                if (fs->ws_graph) (void)st->cu.cuMemFree_v2(fs->ws_graph);
                fs->ws_eager = we;
                fs->ws_graph = wg;
                chosen = ws_try[ti];
            } else {
                (void)st->cu.cuMemFree_v2(we);
            }
        }
        if (chosen == 0) return rt_op_errf(errcode, errbuf, errsz, "ERR_OOM", "FP4 workspace alloc failed");
        fs->ws_cap_bytes = chosen;
    } else if (fs->ws_cap_bytes == 0) {
        fs->ws_cap_bytes = RT_FP4_LT_WORKSPACE_BYTES;
    }
    if (rt_lt_make_pref(lt, &fs->pref, (uint64_t)fs->ws_cap_bytes, 0u) != CUBLAS_STATUS_SUCCESS)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "FP4 cuBLASLt preference creation failed");
    if (rt_lt_make_pref(lt, &fs->no_ws_pref, 0u, 0u) != CUBLAS_STATUS_SUCCESS)
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "FP4 cuBLASLt no-workspace preference creation failed");
    if (fs->has_hw_fp4 && st->cu.cuEventCreate && st->cu.cuEventElapsedTime) {
        if (!fs->ev_start) (void)st->cu.cuEventCreate(&fs->ev_start, 0);
        if (!fs->ev_stop) (void)st->cu.cuEventCreate(&fs->ev_stop, 0);
    }
    fs->initialized = true;
    return true;
}

/* Wide BF16 RMSNorm (+ optional fused residual add) for frontier hidden widths D in (8192, 65536]. */
static bool rt_fp4_rmsnorm_wide_bf16(RtState *st, CUdeviceptr px, CUdeviceptr pr, CUdeviceptr pw,
                                     CUdeviceptr pxs, CUdeviceptr py, int M, int D, float eps,
                                     char *errcode, char *errbuf, size_t errsz) {
    if (!rt_fp4_lt_ensure_ptx(st, errcode, errbuf, errsz)) return false;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    uint32_t ud = (uint32_t)D;
    void *params[] = {&px, &pr, &pw, &pxs, &py, &ud, &eps};
    return rt_fp4_launch_1d(st, fs->fn_rmsnorm_wide_bf16, (unsigned)M, 256u, params, "alien_rmsnorm_wide_bf16",
                            errcode, errbuf, errsz);
}

/* Fast 4-rows/warp HBM3e NVFP4 M=1 GEMV hook (called by rt_nvfp4_matmul for unswizzled legacy W). */
static inline int rt_fp4_try_gemv_m1_fast(RtState *st, CUdeviceptr px, CUdeviceptr pw, CUdeviceptr ps1,
                                          CUdeviceptr ps2, CUdeviceptr pr, CUdeviceptr po,
                                          uint32_t N, uint32_t K, char *errcode, char *errbuf, size_t errsz) {
    const char *dis = getenv("ALIEN_ML_NVFP4_FAST_GEMV");
    if (dis && strcmp(dis, "0") == 0) return 0;
    RtFp4ArgsDesc ar = {.op = 6, .d = {(int64_t)N, (int64_t)K, (int64_t)px, (int64_t)pw, (int64_t)ps1}};
    RtFp4PlanDesc pl;
    memset(&pl, 0, sizeof(pl));
    if (fp4_as_plan_op((const uint8_t *)&ar, sizeof(ar), NULL, 0, (uint8_t *)&pl, sizeof(pl)) != 0) return 0;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    if (!fs || !fs->fn_gemv_m1_fast) {
        if (st->cu.is_capturing) return 0;
        char ec[64] = {0}, eb[256] = {0};
        if (!rt_fp4_lt_ensure_ptx(st, ec, eb, sizeof(eb))) return 0;
        fs = (RtFp4LtState *)st->fp4_lt_state;
    }
    void *params[] = {&px, &pw, &ps1, &ps2, &pr, &po, &N, &K};
    return rt_fp4_launch_1d(st, fs->fn_gemv_m1_fast, (unsigned)pl.gx, 128u, params, "alien_nvfp4_gemv_m1_fast",
                            errcode, errbuf, errsz)
               ? 1
               : -1;
}

static inline bool rt_fp4_slot_overlap(const RtSlot *a, const RtSlot *b) {
    RtFp4SlotDesc da, db;
    rt_fp4_pack_slot(a, &da);
    rt_fp4_pack_slot(b, &db);
    return fp4_as_slot_overlap((const uint8_t *)&da, sizeof(da), (const uint8_t *)&db, sizeof(db)) != 0;
}

static inline bool rt_fp4_warm_one(RtState *st, RtFp4LtState *fs, const RtFp4LtEntry *f, CUdeviceptr pa,
                                   CUdeviceptr pb, CUdeviceptr tune_d, float alpha, const RtLtHeuristic *h) {
    struct RtCublasLt *lt = st->cublaslt;
    void *ws = h->workspace_size ? (void *)(uintptr_t)fs->ws_eager : NULL;
    float zb = 0.0f;
    return lt->matmul(lt->handle, f->op, &alpha, (const void *)(uintptr_t)pb, f->la, (const void *)(uintptr_t)pa,
                      f->lb, &zb, (const void *)(uintptr_t)tune_d, f->lc, (void *)(uintptr_t)tune_d, f->lc, &h->algo,
                      ws, h->workspace_size, st->cu.stream) == CUBLAS_STATUS_SUCCESS;
}

static inline bool rt_fp4_time_batch(RtState *st, RtFp4LtState *fs, const RtFp4LtEntry *f, CUdeviceptr pa,
                                     CUdeviceptr pb, CUdeviceptr tune_d, float alpha, const RtLtHeuristic *h, int reps,
                                     float *ms_out) {
    float ms = 0.0f;
    if (st->cu.cuEventRecord(fs->ev_start, st->cu.stream) != CUDA_SUCCESS) return false;
    for (int rr = 0; rr < reps; ++rr)
        if (!rt_fp4_warm_one(st, fs, f, pa, pb, tune_d, alpha, h)) return false;
    if (st->cu.cuEventRecord(fs->ev_stop, st->cu.stream) != CUDA_SUCCESS ||
        st->cu.cuEventSynchronize(fs->ev_stop) != CUDA_SUCCESS ||
        st->cu.cuEventElapsedTime(&ms, fs->ev_start, fs->ev_stop) != CUDA_SUCCESS || !isfinite(ms) || ms <= 0.0f)
        return false;
    *ms_out = ms / (float)reps;
    return true;
}

static inline RtFp4LtEntry *rt_fp4_lt_lookup_or_prepare(RtState *st, RtFp4LtState *fs, const RtFp4LtKey *key,
                                                        CUdeviceptr pa, CUdeviceptr pb, CUdeviceptr psa,
                                                        CUdeviceptr psb, float alpha) {
    struct RtCublasLt *lt = st->cublaslt;
    RtFp4CacheMeta cm = {.stride = (int64_t)sizeof(RtFp4LtEntry), .used_off = (int64_t)offsetof(RtFp4LtEntry, used),
                         .key_off = (int64_t)offsetof(RtFp4LtEntry, key), .cap = RT_FP4_LT_CACHE_SIZE, .key = *key};
    int64_t sl = fp4_as_cache_lookup((const uint8_t *)fs->cache, (int64_t)sizeof(fs->cache), (uint8_t *)fs->cache_ht,
                                     (int64_t)sizeof(fs->cache_ht), (uint8_t *)&cm, (int64_t)sizeof(cm));
    if (sl < 0 || sl >= RT_FP4_LT_CACHE_SIZE) return NULL;
    RtFp4LtEntry *lru = &fs->cache[sl];
    if (cm.is_hit) {
        lru->used = ++fs->clock;
        return lru;
    }
    if (st->cu.is_capturing) return NULL;
    rt_fp4_entry_destroy(lt, lru);

    RtFp4LtEntry f = {.key = *key};
    RtLtDescAttr attrs[6];
    RtLtDescLay lays[3];
    int64_t na = w8a_fp4_desc_plan((const uint8_t *)key, sizeof(*key), (int64_t)psa, (int64_t)psb, (uint8_t *)attrs,
                                   sizeof(attrs), (uint8_t *)lays, sizeof(lays));
    RtLtLayout *lptrs[3] = {&f.la, &f.lb, &f.lc};
    bool ok = na > 0 &&
              rt_lt_apply_desc_plan(lt, CUBLAS_COMPUTE_32F, &f.op, attrs, na, lays, 3, lptrs, 0u) ==
                  CUBLAS_STATUS_SUCCESS;

    RtLtHeuristic hs[RT_FP4_LT_HEUR_MAX], h0;
    int cnt = 0, c0 = 0;
    size_t ws_cap = fs->ws_cap_bytes ? fs->ws_cap_bytes : RT_FP4_LT_WORKSPACE_BYTES;
    int64_t best_i = -1, heur0_i = -1, no_ws_i = -1;
    if (ok &&
        lt->heuristic(lt->handle, f.op, f.la, f.lb, f.lc, f.lc, fs->pref, RT_FP4_LT_HEUR_MAX, hs, &cnt) ==
            CUBLAS_STATUS_SUCCESS &&
        cnt > 0) {
        if (cnt > RT_FP4_LT_HEUR_MAX) cnt = RT_FP4_LT_HEUR_MAX;
        uint8_t hscan[88];
        int64_t hm[3] = {-1, -1, 0};
        (void)w8a_fp4_heur_scan((const uint8_t *)hs, (int64_t)sizeof(hs), cnt, (int64_t)ws_cap, hscan, sizeof(hscan));
        memcpy(hm, hscan, sizeof(hm));
        best_i = heur0_i = hm[0];
        no_ws_i = hm[1];
        int64_t n_valid = hm[2];
        RtFp4TuneCfg tc = {0};
        if (best_i >= 0 && cnt > 1 && !st->cu.is_capturing && !st->deterministic && fs->ev_start && fs->ev_stop &&
            st->cu.cuEventRecord && st->cu.cuEventSynchronize && st->cu.cuEventElapsedTime &&
            fp4_as_tune_cfg(key->m, key->n, key->k, key->d_cu_dt, (uint8_t *)&tc, sizeof(tc))) {
            CUdeviceptr tune_d = 0;
            if (st->cu.cuMemAlloc_v2(&tune_d, (size_t)tc.tune_bytes) == CUDA_SUCCESS && tune_d) {
                int first_i = (int)best_i;
                for (int pw = 0; pw < (int)tc.prewarm; ++pw)
                    (void)rt_fp4_warm_one(st, fs, &f, pa, pb, tune_d, alpha, &hs[first_i]);
                if (tc.prewarm > 0) (void)st->cu.cuStreamSynchronize(st->cu.stream);
                uint64_t deadline = rt_fp4_now_ns() + RT_FP4_LT_TUNE_BUDGET_NS;
                RtFp4Top4 top = {.idx = {first_i, -1, -1, -1},
                                 .ms = {0x7F7FFFFFu, 0x7F7FFFFFu, 0x7F7FFFFFu, 0x7F7FFFFFu}};
                int64_t n_top = 0;
                for (int vi = 0; vi < (int)n_valid; ++vi) {
                    int i = (int)hscan[24 + vi];
                    if (i > 0 && rt_fp4_now_ns() > deadline) break;
                    float p_ms = 0.0f;
                    if (!rt_fp4_warm_one(st, fs, &f, pa, pb, tune_d, alpha, &hs[i]) ||
                        !rt_fp4_time_batch(st, fs, &f, pa, pb, tune_d, alpha, &hs[i], (int)tc.probe_rep, &p_ms))
                        continue;
                    uint32_t mu = 0;
                    memcpy(&mu, &p_ms, 4);
                    n_top = fp4_as_top4_insert((uint8_t *)&top, sizeof(top), n_top, i, mu);
                }
                if (tc.ensure_first) n_top = fp4_as_top4_ensure((uint8_t *)&top, sizeof(top), n_top, first_i);
                uint32_t best_u = 0x7F7FFFFFu;
                for (int k = 0; k < (int)n_top; ++k) {
                    int ci = top.idx[k];
                    if (ci < 0) continue;
                    bool ok_c = rt_fp4_warm_one(st, fs, &f, pa, pb, tune_d, alpha, &hs[ci]);
                    uint32_t su[3] = {0, 0, 0};
                    for (int s = 0; ok_c && s < 3; ++s) {
                        float ms = 0.0f;
                        ok_c = rt_fp4_time_batch(st, fs, &f, pa, pb, tune_d, alpha, &hs[ci], (int)tc.final_rep, &ms);
                        if (ok_c) memcpy(&su[s], &ms, 4);
                    }
                    if (!ok_c) continue;
                    uint32_t med = (uint32_t)fp4_as_median3_u32(su[0], su[1], su[2]);
                    if (med < best_u) {
                        best_u = med;
                        best_i = ci;
                    }
                }
                (void)st->cu.cuStreamSynchronize(st->cu.stream);
                (void)st->cu.cuMemFree_v2(tune_d);
                f.tuned = true;
            }
        }
    }
    memset(&h0, 0, sizeof(h0));
    bool h0_ok = ok && no_ws_i < 0 &&
                 lt->heuristic(lt->handle, f.op, f.la, f.lb, f.lc, f.lc, fs->no_ws_pref, 1, &h0, &c0) ==
                     CUBLAS_STATUS_SUCCESS &&
                 c0 == 1;
    int64_t creq[5] = {best_i, heur0_i, no_ws_i, h0_ok ? 1 : 0, cnt};
    if (!ok || w8a_fp4_entry_commit((uint8_t *)&f, sizeof(f), (const uint8_t *)hs, sizeof(hs), (const uint8_t *)&h0,
                                    sizeof(h0), (const uint8_t *)creq, sizeof(creq)) == 0) {
        rt_fp4_entry_destroy(lt, &f);
        f.key = *key;
        f.valid = false;
    }
    f.used = ++fs->clock;
    *lru = f;
    return lru;
}

static inline bool rt_fp4_run_plan_2phase(RtState *st, RtFp4ArgsDesc *ar, const int64_t *hs, int n_slots,
                                          uint32_t opt_mask, bool need_init, const char *p0_ovf_msg,
                                          const char *p0_bad_msg, const char *p1_bad_msg, RtSlot **ss,
                                          RtFp4PlanDesc *pl, char *ec, char *eb, size_t ez) {
    memset(pl, 0, sizeof(*pl));
    if (fp4_as_plan_op((const uint8_t *)ar, sizeof(*ar), NULL, 0, (uint8_t *)pl, sizeof(*pl)) != 0)
        return rt_op_errf(ec, eb, ez, "ERR_INVALID_ARG", "%s", pl->err_code == 2 ? p0_ovf_msg : p0_bad_msg);
    if (!(need_init ? rt_fp4_lt_ensure_init(st, ec, eb, ez) : rt_fp4_lt_ensure_ptx(st, ec, eb, ez))) return false;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    if (need_init && !fs->has_hw_fp4)
        return rt_op_errf(ec, eb, ez, "ERR_UNSUPPORTED",
                          "FP4_LT_GEMM requires Blackwell (sm_100+) and cuBLASLt >= 12.8");
    RtFp4SlotDesc sl[6];
    rt_fp4_resolve_slots(st, hs, n_slots, opt_mask, ss, sl);
    ar->phase = 1;
    if (fp4_as_plan_op((const uint8_t *)ar, sizeof(*ar), (const uint8_t *)sl,
                       (int64_t)((size_t)n_slots * sizeof(sl[0])), (uint8_t *)pl, sizeof(*pl)) != 0) {
        const char *msg = p1_bad_msg;
        if (!msg)
            msg = pl->err_code == 3 ? "FP4_LT_GEMM: bad slot handles or dtypes"
                  : pl->err_code == 4 ? "FP4_LT_GEMM: beta != 0 requires non-zero C handle"
                                      : "FP4_LT_GEMM: slot size (need ceil16(M) rows), alignment or alias violation";
        return rt_op_errf(ec, eb, ez, "ERR_INVALID_ARG", "%s", msg);
    }
    return true;
}

static inline int rt_fp4_lt_gemm_verb(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    int64_t mode = fp4_as_parse_mode((const uint8_t *)a[0], (int64_t)strlen(a[0]));
    if (mode == 0)
        return rt_lt_fail(errcode, errbuf, errsz, "ERR_PARSE", "FP4_LT_GEMM mode must be nvfp4 or mxfp4");
    int64_t tv[9] = {0};
    double al_d = 1.0, be_d = 0.0;
    bool parsed = rt_fp4_parse_toks(a + 1, 9, 0x3Fu, tv) && rt_parse_f64_str(a[10], &al_d) &&
                  rt_parse_f64_str(a[11], &be_d);
    int M = (int)tv[6], N = (int)tv[7], K = (int)tv[8];
    bool ab_ok = parsed && isfinite(al_d) && isfinite(be_d) && isfinite((float)al_d) && isfinite((float)be_d);
    RtFp4ArgsDesc ar = {.op = 1, .phase = 0, .d = {mode, M, N, K, tv[4] ? 1 : 0, be_d != 0.0 ? 1 : 0, ab_ok ? 1 : 0}};
    RtSlot *ss[6];
    RtFp4PlanDesc pl;
    if (!rt_fp4_run_plan_2phase(
            st, &ar, tv, 6, 1u << 4, true, "FP4_LT_GEMM: shape overflow",
            "FP4_LT_GEMM: bad args/dims (need M>=1, N%16==0, K%32==0, finite f32 alpha/beta)", NULL, ss, &pl, errcode,
            errbuf, errsz))
        return -1;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    int M_exec = (int)pl.aux[0];
    RtFp4LtKey key = {
        .m = M_exec, .n = N, .k = K, .d_cu_dt = (int)pl.aux[1], .scale_mode = (int)pl.aux[2], .has_c = (int)pl.aux[3]};
    float alpha = (float)al_d, beta = (float)be_d;
    CUdeviceptr pc_ptr = ss[4] ? ss[4]->dev_ptr : ss[5]->dev_ptr;
    RtFp4LtEntry *e = rt_fp4_lt_lookup_or_prepare(st, fs, &key, ss[0]->dev_ptr, ss[1]->dev_ptr, ss[2]->dev_ptr,
                                                  ss[3]->dev_ptr, alpha);
    if (!e || !e->valid)
        return rt_op_errf(errcode, errbuf, errsz, st->cu.is_capturing ? "ERR_CAPTURE" : "ERR_UNSUPPORTED",
                          "FP4_LT_GEMM: no cuBLASLt FP4 heuristic for %dx%dx%d", M_exec, N, K)
                   ? 0
                   : -1;
    struct RtCublasLt *lt = st->cublaslt;
    const void *p_sb = (const void *)(uintptr_t)ss[3]->dev_ptr, *p_sa = (const void *)(uintptr_t)ss[2]->dev_ptr;
    if (lt->op_set(e->op, (RtLtOpAttr)RT_FP4_DESC_A_SCALE_POINTER, &p_sb, sizeof(p_sb)) != CUBLAS_STATUS_SUCCESS ||
        lt->op_set(e->op, (RtLtOpAttr)RT_FP4_DESC_B_SCALE_POINTER, &p_sa, sizeof(p_sa)) != CUBLAS_STATUS_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return rt_lt_fail(errcode, errbuf, errsz, "ERR_CUDA", "FP4_LT_GEMM: failed binding scale pointers");
    }
    int64_t wp[3] = {0};
    int64_t wfl = (st->deterministic ? 1 : 0) | (st->cu.is_capturing ? 2 : 0) | (e->has_no_ws ? 4 : 0);
    if (w8a_fp4_ws_select(wfl, (int64_t)e->ws_bytes, (int64_t)e->det_ws_bytes, (int64_t)fs->ws_eager,
                          (int64_t)fs->ws_graph, (uint8_t *)wp, sizeof(wp)) == 0) {
        rt_cgraph_mark_failed(st);
        return rt_lt_fail(errcode, errbuf, errsz, "ERR_CAPTURE", "FP4_LT_GEMM: no capture workspace");
    }
    const RtLtAlgo *algo = wp[0] == 2 ? &e->no_ws_algo : (wp[0] == 1 ? &e->det_algo : &e->algo);
    cublasStatus_t cs = lt->matmul(lt->handle, e->op, &alpha, (const void *)(uintptr_t)ss[1]->dev_ptr, e->la,
                                   (const void *)(uintptr_t)ss[0]->dev_ptr, e->lb, &beta,
                                   (const void *)(uintptr_t)pc_ptr, e->lc, (void *)(uintptr_t)ss[5]->dev_ptr, e->lc,
                                   algo, (void *)(uintptr_t)wp[2], (size_t)wp[1], st->cu.stream);
    if (cs != CUBLAS_STATUS_SUCCESS) {
        rt_cgraph_mark_failed(st);
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "FP4_LT_GEMM cublasLtMatmul failed: status=%d", (int)cs)
                   ? 0
                   : -1;
    }
    st->cublas_calls++;
    return 1;
}

static inline int rt_fp4_swizzle_sf_verb(RtState *st, char **a, int narg, char *errcode, char *errbuf, size_t errsz) {
    int64_t mode = fp4_as_parse_mode((const uint8_t *)a[0], (int64_t)strlen(a[0]));
    int64_t tv[5] = {0};
    bool ok = mode != 0 && rt_fp4_parse_toks(a + 1, narg == 6 ? 5 : 4, 0x3u, tv);
    RtFp4ArgsDesc ar = {.op = 2, .phase = 0, .d = {ok ? mode : 0, tv[2], tv[3], tv[4]}};
    RtSlot *ss[2];
    RtFp4PlanDesc pl;
    if (!rt_fp4_run_plan_2phase(st, &ar, tv, 2, 0u, false, "FP4_SWIZZLE_SF: shape/grid overflow",
                                "FP4_SWIZZLE_SF expects mode sf_in sf_out rows K [exp_shift in -127..127]",
                                "FP4_SWIZZLE_SF: bad slot dtype, size or alias", ss, &pl, errcode, errbuf, errsz))
        return -1;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    CUdeviceptr pi = ss[0]->dev_ptr, po = ss[1]->dev_ptr;
    uint32_t ur = (uint32_t)tv[2], cols_nv = (uint32_t)pl.aux[0], pad_r = (uint32_t)pl.aux[1],
             pad_c = (uint32_t)pl.aux[2];
    int exp_shift = (int)tv[4];
    void *p_nv[] = {&pi, &po, &ur, &cols_nv, &pad_r, &pad_c};
    void *p_mx[] = {&pi, &po, &ur, &cols_nv, &pad_r, &pad_c, &exp_shift};
    return rt_fp4_launch_1d(st, pl.fn_idx == 0 ? fs->fn_swizzle_e4m3 : fs->fn_mxfp4_to_nv_sf, (unsigned)pl.gx, 256u,
                            pl.fn_idx == 0 ? p_nv : p_mx, "FP4_SWIZZLE_SF", errcode, errbuf, errsz)
               ? 1
               : -1;
}

static inline int rt_fp4_quant_pair_verb(RtState *st, bool is_sw, char **a, char *errcode, char *errbuf, size_t errsz) {
    int64_t tv[6] = {0};
    bool ok = rt_fp4_parse_toks(a, is_sw ? 5 : 6, is_sw ? 0x7u : 0xFu, tv);
    int64_t hs[4] = {tv[0], tv[1], tv[2], is_sw ? 0 : tv[3]};
    int M = (int)tv[is_sw ? 3 : 4], K = (int)tv[is_sw ? 4 : 5];
    const char *tag = is_sw ? "FP4_SWIGLU_QUANT_NVFP4" : "FP4_QUANT_NVFP4";
    RtFp4ArgsDesc ar = {.op = is_sw ? 4 : 3, .phase = 0, .d = {ok ? M : 0, ok ? K : 0, hs[3] ? 1 : 0}};
    RtSlot *ss[4];
    RtFp4PlanDesc pl;
    if (!rt_fp4_run_plan_2phase(
            st, &ar, hs, 4, 1u << 3, false,
            is_sw ? "FP4_SWIGLU_QUANT_NVFP4: shape/grid overflow" : "FP4_QUANT_NVFP4: shape/grid overflow",
            is_sw ? "FP4_SWIGLU_QUANT_NVFP4: bad args/dims (need M>=1, K%32==0)"
                  : "FP4_QUANT_NVFP4: bad args/dims (need M>=1, K%32==0)",
            is_sw ? "FP4_SWIGLU_QUANT_NVFP4: bad slot dtype, size, align or alias"
                  : "FP4_QUANT_NVFP4: bad slot dtype, size, align or alias",
            ss, &pl, errcode, errbuf, errsz))
        return -1;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    CUdeviceptr px = ss[0]->dev_ptr, pq = ss[1]->dev_ptr, psf = ss[2]->dev_ptr, ps2 = ss[3] ? ss[3]->dev_ptr : 0;
    uint32_t um = (uint32_t)M, uk = (uint32_t)K, u0 = (uint32_t)(pl.fn_idx ? pl.aux[1] : pl.aux[0]),
             u1 = (uint32_t)(pl.fn_idx ? pl.aux[2] : pl.aux[1]);
    CUfunction fn = is_sw ? (pl.fn_idx ? fs->fn_swiglu_quant_small_m : fs->fn_swiglu_quant_nvfp4)
                          : (pl.fn_idx ? fs->fn_quant_nvfp4_small_m : fs->fn_quant_nvfp4);
    void *p_q[] = {&px, &pq, &psf, &ps2, &um, &uk, &u0, &u1};
    void *p_s[] = {&px, &pq, &psf, &um, &uk, &u0, &u1};
    return rt_fp4_launch_1d(st, fn, (unsigned)pl.gx, 256u, is_sw ? p_s : p_q, tag, errcode, errbuf, errsz) ? 1 : -1;
}

static inline int rt_fp4_quant_nvfp4_verb(RtState *st, char **a, char *ec, char *eb, size_t ez) {
    return rt_fp4_quant_pair_verb(st, false, a, ec, eb, ez);
}
static inline int rt_fp4_swiglu_quant_verb(RtState *st, char **a, char *ec, char *eb, size_t ez) {
    return rt_fp4_quant_pair_verb(st, true, a, ec, eb, ez);
}

static inline int rt_fp4_res_rmsnorm_quant_verb(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    int64_t tv[8] = {0};
    double eps_d = 1e-5;
    bool ok = rt_fp4_parse_toks(a, 8, 0x3Fu, tv) && rt_parse_f64_str(a[8], &eps_d) && isfinite(eps_d) &&
              isfinite((float)eps_d) && eps_d >= 0.0;
    int M = (int)tv[6], D = (int)tv[7];
    RtFp4ArgsDesc ar = {.op = 5, .phase = 0, .d = {M, D, tv[1] ? 1 : 0, tv[2] ? 1 : 0, tv[3] ? 1 : 0, ok ? 1 : 0}};
    RtSlot *ss[6];
    RtFp4PlanDesc pl;
    if (!rt_fp4_run_plan_2phase(
            st, &ar, tv, 6, (1u << 1) | (1u << 2) | (1u << 3), false,
            "FP4_RESIDUAL_RMSNORM_QUANT_NVFP4: shape/grid overflow",
            "FP4_RESIDUAL_RMSNORM_QUANT_NVFP4 expects x r|0 w|0 xs|0 q sf_swiz M D eps",
            "FP4_RESIDUAL_RMSNORM_QUANT_NVFP4: bad slot dtype, size, align or alias", ss, &pl, errcode, errbuf, errsz))
        return -1;
    RtFp4LtState *fs = (RtFp4LtState *)st->fp4_lt_state;
    CUdeviceptr px = ss[0]->dev_ptr, pr = ss[1] ? ss[1]->dev_ptr : 0, pw = ss[2] ? ss[2]->dev_ptr : 0;
    CUdeviceptr pxs = ss[3] ? ss[3]->dev_ptr : 0, pq = ss[4]->dev_ptr, psf = ss[5]->dev_ptr;
    uint32_t um = (uint32_t)M, ud = (uint32_t)D, pad_m = (uint32_t)pl.aux[0], pad_c = (uint32_t)pl.aux[1];
    float eps = (float)eps_d;
    void *params[] = {&px, &pr, &pw, &pxs, &pq, &psf, &um, &ud, &pad_m, &pad_c, &eps};
    return rt_fp4_launch_1d(st, fs->fn_res_rmsnorm_quant_nvfp4, (unsigned)pl.gx, 256u, params,
                            "FP4_RESIDUAL_RMSNORM_QUANT_NVFP4", errcode, errbuf, errsz)
               ? 1
               : -1;
}

static inline int rt_fp4_lt_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                         char *errcode, char *errbuf, size_t errsz) {
    int64_t vid = fp4_as_verb_id((const uint8_t *)verb, (int64_t)strlen(verb), (int64_t)ntoks);
    if (vid == 0) return 0;
    if (vid < 0) {
        rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "%s: wrong argument count", verb);
        return -1;
    }
    if (vid == 1) return rt_fp4_lt_ensure_init(st, errcode, errbuf, errsz) ? 1 : -1;
    if (vid == 2) return rt_fp4_lt_gemm_verb(st, toks + 3, errcode, errbuf, errsz);
    if (vid == 3) return rt_fp4_swizzle_sf_verb(st, toks + 3, ntoks - 3, errcode, errbuf, errsz);
    if (vid == 4) return rt_fp4_quant_pair_verb(st, false, toks + 3, errcode, errbuf, errsz);
    if (vid == 5) return rt_fp4_quant_pair_verb(st, true, toks + 3, errcode, errbuf, errsz);
    return rt_fp4_res_rmsnorm_quant_verb(st, toks + 3, errcode, errbuf, errsz);
}

#endif /* ALIEN_ML_RT_CUBLASLT_FP4_H */
