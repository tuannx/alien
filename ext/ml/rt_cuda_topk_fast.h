/* CR7-W2: 2-pass multi-CTA radix-select CUDA TOPK_F32 for wide low-batch shapes.
 *
 * Part 1 (always): RT_CUDA_TOPK_FAST_PTX_SRC, a PTX 7.0 body (no .version header) that
 * rt_cuda_plan_ops.h appends to RT_CUDA_PLAN_RECSYS_PTX, so the kernels share that module's lazy
 * load, CUDA Graph rules and shutdown unload. Every entry is 0-spill / 0-stack on sm_80/86/90/100.
 *
 *   alien_topk_f32_stage1   Grid = (P, B, 1), block = (512, 1, 1), ~5.3 KiB shared memory.
 *                           Each CTA scans its contiguous 16-byte-aligned N/P slice with v4.b32
 *                           loads (2048 elements/iter; scalar fallback when unaligned or on tail),
 *                           runs 8-bit MSB warp-aggregated radix-select (CAP = 512), sorts <= 512
 *                           candidates with warp-butterfly bitonic sort (or ordered ballot-select
 *                           on >512 ties), and writes K u64 composites (key << 32 | ~orig_idx).
 *   alien_topk_f32_merge    Grid = (B, 1, 1), block = (512, 1, 1), ~5.1 KiB shared memory.
 *                           Loads all M = P * K (<= 4096) u64 composites per row into 8 registers
 *                           per thread, runs register-resident 8-bit MSB radix-select (falling
 *                           through to ~orig_idx radix-select if >512 candidates tie at the K-th
 *                           key), sorts <= 512 survivors with warp-butterfly bitonic sort, fetches
 *                           exact original f32 bits from x, and writes vals[B, K] and idx[B, K].
 *
 * Semantics are bit-identical to alien_topk_f32_radix and CPU rt_op_topk_f32:
 *   - NaN (any sign/payload) maps to key 0xFFFFFFFF (highest for largest=1, lowest for largest=0),
 *   - -0.0 and +0.0 map to the same key (0x80000000 for largest=1),
 *   - Ties break by smallest original index (~orig_idx descending),
 *   - Output f32 values preserve the exact original bit pattern from x.
 *
 * Part 2 (with rt_common.h): per-session (RtState*, CUcontext, CUmodule) CUfunction cache,
 * refreshed by rt_cuda_ensure_plan_recsys_mod and cleared by rt_topk_fast_unbind on shutdown.
 * Part 3 (RT_TOPK_FAST_HOST): host dispatch used by rt_cuda_topk_f32.
 * ALIEN_ML_TOPK_FAST=0 disables the fast kernels (single-CTA radix path), 1 (default) enables
 * them, 2 additionally fails an eligible call when the fast kernels are unavailable. */

#ifndef RT_CUDA_TOPK_FAST_PTX_DONE
#define RT_CUDA_TOPK_FAST_PTX_DONE 1

/* Pure-Alien PTX emitted into build-time overlay rt_cuda_topk_fast_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_topk_fast.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_topk_fast_ptx.h"
#else
#define RT_CUDA_TOPK_FAST_PTX_SRC ""
#endif

#endif /* RT_CUDA_TOPK_FAST_PTX_DONE */

/* -------------------------------------------------------------------------
 * Part 2: per-session (RtState*, CUcontext, CUmodule) CUfunction cache.
 * ------------------------------------------------------------------------- */
#if defined(ALIEN_ML_RT_COMMON_H) && !defined(RT_CUDA_TOPK_FAST_BIND_DONE)
#define RT_CUDA_TOPK_FAST_BIND_DONE 1

#ifndef ALIEN_ML_HAVE_CUDA_RECSYS_FAST_LEAVES
#error "ext/ml/rt_cuda_topk_fast.h requires -DALIEN_ML_HAVE_CUDA_RECSYS_FAST_LEAVES + rt_cuda_recsys_fast_leaves.o"
#endif
extern int64_t rcf_as_parse_mode(const uint8_t *s, int64_t n);
extern int64_t rcf_as_topk_plan(int64_t is_mock, int64_t B, int64_t N, int64_t K, int64_t largest,
                                uint8_t *out, int64_t out_n);

#define RT_TOPK_FAST_ENTS 32

typedef struct RtTopkFastFns {
    CUfunction stage1;
    CUfunction merge;
} RtTopkFastFns;

typedef struct RtTopkFastEntry {
    const RtState *st;
    CUcontext ctx;
    CUmodule mod;
    RtTopkFastFns fn;
} RtTopkFastEntry;

static pthread_mutex_t g_rt_topk_fast_mu = PTHREAD_MUTEX_INITIALIZER;
static RtTopkFastEntry g_rt_topk_fast[RT_TOPK_FAST_ENTS];
static unsigned g_rt_topk_fast_next = 0;

/* 0 = disabled (single-CTA radix), 1 = default enabled, 2 = strict (error if unavailable). */
static inline int rt_topk_fast_mode(void) {
    const char *v = getenv("ALIEN_ML_TOPK_FAST");
    if (!v) return 1;
    int64_t n = !v[0] ? 0 : !v[1] ? 1 : !v[2] ? 2 : 3;
    int64_t m = rcf_as_parse_mode((const uint8_t *)v, n);
    return m < 0 ? 0 : (int)m;
}

/* Binds the fast 2-pass top-K functions of mod for session st. */
__attribute__((unused)) static bool rt_topk_fast_bind(const RtState *st, CUmodule mod, RtTopkFastFns *out) {
    RtTopkFastFns fn;
    memset(&fn, 0, sizeof(fn));
    bool ok = mod != NULL && st->cu.cuModuleGetFunction != NULL &&
              st->cu.cuModuleGetFunction(&fn.stage1, mod, "alien_topk_f32_stage1") == CUDA_SUCCESS && fn.stage1 &&
              st->cu.cuModuleGetFunction(&fn.merge, mod, "alien_topk_f32_merge") == CUDA_SUCCESS && fn.merge;
    pthread_mutex_lock(&g_rt_topk_fast_mu);
    int hit = -1;
    for (int i = 0; i < RT_TOPK_FAST_ENTS && hit < 0; ++i)
        if (g_rt_topk_fast[i].st == st) hit = i;
    for (int i = 0; i < RT_TOPK_FAST_ENTS && hit < 0 && ok; ++i)
        if (!g_rt_topk_fast[i].st) hit = i;
    if (hit < 0 && ok) hit = (int)(g_rt_topk_fast_next++ % RT_TOPK_FAST_ENTS);
    if (hit >= 0) {
        g_rt_topk_fast[hit].st = ok ? st : NULL;
        g_rt_topk_fast[hit].ctx = ok ? st->cu.ctx : NULL;
        g_rt_topk_fast[hit].mod = ok ? mod : NULL;
        g_rt_topk_fast[hit].fn = fn;
    }
    pthread_mutex_unlock(&g_rt_topk_fast_mu);
    if (ok && out) *out = fn;
    return ok;
}

/* Drops every entry of st (called from rt_cuda_shutdown before unloading plan_recsys_mod). */
__attribute__((unused)) static void rt_topk_fast_unbind(const RtState *st) {
    pthread_mutex_lock(&g_rt_topk_fast_mu);
    for (int i = 0; i < RT_TOPK_FAST_ENTS; ++i)
        if (g_rt_topk_fast[i].st == st) memset(&g_rt_topk_fast[i], 0, sizeof(g_rt_topk_fast[i]));
    pthread_mutex_unlock(&g_rt_topk_fast_mu);
}

/* Looks up st's fast top-K functions for its current context and plan_recsys module. */
__attribute__((unused)) static bool rt_topk_fast_lookup(const RtState *st, RtTopkFastFns *out) {
    bool ok = false;
    pthread_mutex_lock(&g_rt_topk_fast_mu);
    for (int i = 0; i < RT_TOPK_FAST_ENTS && !ok; ++i) {
        if (g_rt_topk_fast[i].st == st && g_rt_topk_fast[i].mod &&
            g_rt_topk_fast[i].mod == st->cu.plan_recsys_mod && g_rt_topk_fast[i].ctx == st->cu.ctx) {
            *out = g_rt_topk_fast[i].fn;
            ok = true;
        }
    }
    pthread_mutex_unlock(&g_rt_topk_fast_mu);
    return ok;
}

#endif /* RT_CUDA_TOPK_FAST_BIND_DONE */

/* -------------------------------------------------------------------------
 * Part 3: host dispatch (RT_TOPK_FAST_HOST; used by rt_cuda_topk_f32).
 * ------------------------------------------------------------------------- */
#if defined(RT_TOPK_FAST_HOST) && defined(RT_CUDA_TOPK_FAST_BIND_DONE) && !defined(RT_CUDA_TOPK_FAST_HOST_DONE)
#define RT_CUDA_TOPK_FAST_HOST_DONE 1

typedef struct RcfTopkPlan {
    int64_t parts, out_numel, tail_off, alloc_numel, chunk32, m32, lg32;
} RcfTopkPlan;
_Static_assert(sizeof(RcfTopkPlan) == 56 && offsetof(RcfTopkPlan, parts) == 0 &&
               offsetof(RcfTopkPlan, out_numel) == 8 && offsetof(RcfTopkPlan, tail_off) == 16 &&
               offsetof(RcfTopkPlan, alloc_numel) == 24 && offsetof(RcfTopkPlan, chunk32) == 32 &&
               offsetof(RcfTopkPlan, m32) == 40 && offsetof(RcfTopkPlan, lg32) == 48,
               "RcfTopkPlan ABI");

/* Resolves fast top-K functions. Returns 1 (use fast), 0 (fallback radix), -1 (strict error). */
static int rt_topk_fast_select(RtState *st, bool eligible, RtTopkFastFns *fn,
                               char *errcode, char *errbuf, size_t errsz) {
    int mode = rt_topk_fast_mode();
    if (mode == 0 || !eligible) return 0;
    if (rt_topk_fast_lookup(st, fn)) return 1;
    if (st->cu.plan_recsys_mod && rt_topk_fast_bind(st, st->cu.plan_recsys_mod, fn)) return 1;
    if (mode == 2) {
        rt_cuda_plan_err(errcode, errbuf, errsz, "ERR_CUDA", "ALIEN_ML_TOPK_FAST=2: fast TOPK kernels unavailable");
        return -1;
    }
    return 0;
}

/* Launches 2-pass multi-CTA TOPK_F32 for wide low-batch shapes via rcf_as_topk_plan.
 * Returns 1 when handled, 0 when the single-CTA radix kernel should run, -1 on error. */
static int rt_topk_fast_run(RtState *st, const RtSlot *x, int64_t B, int64_t N, int64_t K, int largest,
                            RtSlot *idx, uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    RcfTopkPlan pl;
    int64_t prc = rcf_as_topk_plan(st->cu.is_mock ? 1 : 0, B, N, K, largest, (uint8_t *)&pl, (int64_t)sizeof(pl));
    if (prc <= 0) {
        if (prc < 0) {
            rt_cuda_plan_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "TOPK_F32 fast plan failed");
            return -1;
        }
        return 0;
    }
    RtTopkFastFns fn;
    int sel = rt_topk_fast_select(st, true, &fn, errcode, errbuf, errsz);
    if (sel <= 0) return sel;
    int slot = rt_alloc_slot_ex(st, DT_F32, pl.alloc_numel, false, out_h, errbuf, errsz);
    if (slot < 0) {
        rt_cuda_plan_err(errcode, NULL, 0, "ERR_OOM", "");
        return -1;
    }
    RtSlot *s = &st->slots[slot];
    size_t keep_bytes = (size_t)pl.out_numel * 4u;
    if (st->active_bytes >= s->nbytes - keep_bytes) st->active_bytes -= s->nbytes - keep_bytes;
    s->numel = pl.out_numel;
    s->nbytes = keep_bytes;
    CUdeviceptr px = x->dev_ptr, pv = s->dev_ptr, pi = idx->dev_ptr;
    CUdeviceptr pscr = pv + (CUdeviceptr)((size_t)pl.tail_off * 4u);
    uint32_t P = (uint32_t)pl.parts, n32 = (uint32_t)N, k32 = (uint32_t)K;
    uint32_t chunk32 = (uint32_t)pl.chunk32, lg32 = (uint32_t)pl.lg32, m32 = (uint32_t)pl.m32;
    void *p1[7] = { &px, &pscr, &n32, &k32, &P, &chunk32, &lg32 };
    void *p2a[7] = { &px, &pscr, &pv, &pi, &n32, &k32, &m32 };
    if (st->cu.cuLaunchKernel(fn.stage1, P, (unsigned int)B, 1u, 512u, 1u, 1u, 0, st->cu.stream, p1, NULL) != CUDA_SUCCESS) {
        rt_free_slot_idx(st, slot); *out_h = 0;
        rt_cuda_plan_err(errcode, errbuf, errsz, "ERR_CUDA", "TOPK_F32 fast stage1 launch failed");
        return -1;
    }
    st->cuda_launches++;
    if (st->cu.cuLaunchKernel(fn.merge, (unsigned int)B, 1u, 1u, 512u, 1u, 1u, 0, st->cu.stream, p2a, NULL) != CUDA_SUCCESS) {
        rt_free_slot_idx(st, slot); *out_h = 0;
        rt_cuda_plan_err(errcode, errbuf, errsz, "ERR_CUDA", "TOPK_F32 fast merge launch failed");
        return -1;
    }
    st->cuda_launches++;
    return 1;
}

#endif /* RT_CUDA_TOPK_FAST_HOST_DONE */
