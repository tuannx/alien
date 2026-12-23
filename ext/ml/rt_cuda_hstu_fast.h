/* CR6-W2: shared-memory tiled Flash-style CUDA HSTU_ATTN_FWD and deterministic HSTU_ATTN_BWD.
 *
 * Part 1 (always): RT_CUDA_HSTU_FAST_PTX_SRC, a PTX 7.0 body (no .version header) that
 * rt_cuda_plan_ops.h appends to RT_CUDA_PLAN_RECSYS_PTX, so the kernels share that module's lazy
 * load, CUDA Graph rules and shutdown unload. Every entry has 0 stack frame and 0 spill bytes on
 * sm_80 / 86 / 90 / 100.
 *
 *   alien_hstu_ff_fwd_rN    block = (64-query tile, h, b), 256 threads. Q, K and V tiles of 64 rows
 *                           are staged in shared memory (all loads of a tile issued before its
 *                           stores); each thread computes a 4 x 4 block of S = Q K^T (rows 4ty + a,
 *                           keys tx + 16b) with 128-bit shared loads, applies scale, bias, SiLU, 1/N
 *                           and the masks, writes W to shared memory and accumulates O = W V for RPT
 *                           rows x 4 columns. Warp w owns rows 8w .. 8w + 7 in both phases, so W is
 *                           warp-private (bar.warp.sync only) and a warp skips the 16-key blocks and
 *                           4-key steps that are masked for all its rows (causal, past L).
 *   alien_hstu_ff_dq_rN     backward query pass (same tiling): recomputes S and dW = dO V^T,
 *                           dS = dW * norm * SiLU'(s) * scale and dQ = dS K. Bias gradients:
 *                           relative bias diagonals are summed per tile in a fixed order into a
 *                           per-block shared array, then flushed to a per-block partial row; a
 *                           dense per-(b, h) bias slice is written directly; a broadcast dense
 *                           bias writes per-(b, h) 64 x 64 tile partials.
 *   alien_hstu_ff_dkv_rN    backward key pass: 64 stationary keys, 32-query tiles; dV = W^T dO and
 *                           dK = dS^T Q from the same recomputed tiles.
 *   alien_hstu_ff_dbrel / alien_hstu_ff_dbdense   fixed-order reductions of those partials.
 *   alien_hstu_ff_prep      zeroes the output only when seq_offsets is malformed (otherwise every
 *                           row is written by the kernels above, so no memset is needed).
 *
 * rN is the column variant: r2 (D <= 32), r4 (D <= 64), r8 (D <= 128): every thread owns
 * RPT = N rows x one float4 column of the O / dQ / dK / dV tile. Each per-element epilogue is
 * instantiated per mode (bias none / rel / dense, f32 / bf16, tile crossing the causal diagonal or
 * not) and chosen once per tile. The few accumulation steps that cross the causal diagonal skip the
 * masked pairs instead of multiplying them by zero, so NaN / Inf inputs of masked pairs never leak
 * (exactly the CPU reference's NaN positions). No float atomics are used: every output element and
 * every bias gradient is summed in a fixed order, so the backward is deterministic run to run.
 *
 * Part 2 (with rt_common.h): per-session CUfunction table keyed on (RtState, CUcontext, CUmodule),
 * unbound by rt_cuda_shutdown.
 * Part 3 (RT_HSTU_FAST_HOST): host dispatch used by rt_cuda_op_hstu_fwd / rt_cuda_op_hstu_bwd. The bias
 * gradient workspace is a private tail of the backward output allocation, so its lifetime (eager,
 * caller CGRAPH capture or a plan's own capture) is exactly that of the tensor it belongs to.
 * ALIEN_ML_HSTU_FAST=0 disables the fast kernels (alien_pr_hstu_* path), 1 (default) picks per call
 * with the measured shape rule of rt_hstu_fast_prefer (CR7-W3), 2 always uses the fast kernels for an
 * eligible call and fails it when they are unavailable.
 *
 * CR8-W3 (Part 1b, RT_CUDA_HSTU_TC_PTX_SRC): bf16 calls with D % 8 == 0 and D <= 64 run Tensor-Core kernels
 * (mma.sync m16n8k16 bf16 -> f32) through the same parameters, workspace and reductions; ALIEN_ML_HSTU_TC=0
 * keeps the CR6 kernels, 1 (default) takes them for every eligible call, 2 fails an eligible call without them. */

#ifndef RT_CUDA_HSTU_FAST_PTX_DONE
#define RT_CUDA_HSTU_FAST_PTX_DONE 1

/* Pure-Alien PTX overlay (rt_cuda_hstu_fast_ptx.h) is emitted at build time by
 * ext/ml/kernels/emit_ml_ptx.aln from ext/ml/kernels/emit_hstu_fast.aln
 * (PTX 7.0, sm_80; 18 HSTU Fast FF + Tensor-Core MMA kernels; zero .local). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_hstu_fast_ptx.h"
#else
#define RT_CUDA_HSTU_FF_PTX_SRC ""
#define RT_CUDA_HSTU_TC_PTX_SRC ""
#endif

/* The body appended to RT_CUDA_PLAN_RECSYS_PTX: inside the runtime (rt_common.h included first) the CR6 and CR8
 * entries; a standalone include (the CR6 libc-only extractor) keeps exactly the 12 CR6 entries, and the CR8 test
 * certifies RT_CUDA_HSTU_TC_PTX_SRC on its own. */
#if defined(ALIEN_ML_RT_COMMON_H)
#define RT_CUDA_HSTU_FAST_PTX_SRC RT_CUDA_HSTU_FF_PTX_SRC RT_CUDA_HSTU_TC_PTX_SRC
#else
#define RT_CUDA_HSTU_FAST_PTX_SRC RT_CUDA_HSTU_FF_PTX_SRC
#endif

#endif /* RT_CUDA_HSTU_FAST_PTX_DONE */

/* -------------------------------------------------------------------------
 * Part 2: per-session function binding (needs rt_common.h; compiled with the PTX-only build too).
 * ------------------------------------------------------------------------- */
#if defined(ALIEN_ML_RT_COMMON_H) && !defined(RT_CUDA_HSTU_FAST_BIND_DONE)
#define RT_CUDA_HSTU_FAST_BIND_DONE 1

#ifndef ALIEN_ML_HAVE_CUDA_RECSYS_FAST_LEAVES
#error "ext/ml/rt_cuda_hstu_fast.h requires -DALIEN_ML_HAVE_CUDA_RECSYS_FAST_LEAVES + rt_cuda_recsys_fast_leaves.o"
#endif
extern int64_t rcf_as_parse_mode(const uint8_t *s, int64_t n);
extern int64_t rcf_as_hstu_smem(int64_t kind, int64_t v, int64_t nbl);
extern int64_t rcf_as_hstu_shape_plan(const uint8_t *req, int64_t req_n, uint8_t *out, int64_t out_n);
extern int64_t rcf_as_hstu_pick(const uint8_t *req, int64_t req_n, const uint8_t *plan, int64_t plan_n,
                                const uint8_t *fn, int64_t fn_n, uint8_t *out, int64_t out_n);

/* Column variants: r2 (D <= 32), r4 (D <= 64), r8 (D <= 128). */
#define RT_HSTU_FAST_NV 3

/* CR8-W3 Tensor-Core variants: t2 (D <= 32), t4 (D <= 64). */
#define RT_HSTU_TC_NV 2

typedef struct RtHstuFastFns {
    CUfunction fwd[RT_HSTU_FAST_NV], dq[RT_HSTU_FAST_NV], dkv[RT_HSTU_FAST_NV], dbrel, dbdense, prep;
    unsigned vmask; /* bit v: variant v got its dynamic shared-memory opt-in on this device */
    CUfunction tfwd[RT_HSTU_TC_NV], tdq[RT_HSTU_TC_NV], tdkv[RT_HSTU_TC_NV]; /* CR8-W3 */
    unsigned tmask; /* bit t: Tensor-Core variant t resolved and got its shared-memory opt-in */
    int sms, smem_sm; /* SM count and shared memory per SM (bytes); 0 when the driver cannot say */
} RtHstuFastFns;

/* Per-session function cache keyed by live (st, CUcontext, CUmodule); evicted/stale entries rebind on demand,
 * so the 16-slot table bounds memory rather than availability and rt_hstu_fast_unbind drops st on shutdown. */
typedef struct RtHstuFastEnt {
    const RtState *st;
    CUcontext ctx;
    CUmodule mod;
    RtHstuFastFns fn;
} RtHstuFastEnt;

#define RT_HSTU_FAST_ENTS 16
#define RT_HSTU_FAST_MAX_NBL 4095u
_Static_assert(RT_HSTU_FAST_NV == 3 && RT_HSTU_TC_NV == 2 && RT_HSTU_FAST_MAX_NBL == 4095u, "HSTU const ABI");
static RtHstuFastEnt g_rt_hstu_fast[RT_HSTU_FAST_ENTS];
static unsigned g_rt_hstu_fast_next;
static pthread_mutex_t g_rt_hstu_fast_mu = PTHREAD_MUTEX_INITIALIZER;

__attribute__((unused)) static int rt_hstu_env_mode(const char *key) {
    const char *e = getenv(key);
    if (!e) return 1;
    int64_t n = !e[0] ? 0 : !e[1] ? 1 : !e[2] ? 2 : 3;
    int64_t m = rcf_as_parse_mode((const uint8_t *)e, n);
    return m < 0 ? 0 : (int)m;
}

__attribute__((unused)) static int rt_hstu_tc_mode(void) { return rt_hstu_env_mode("ALIEN_ML_HSTU_TC"); }
__attribute__((unused)) static int rt_hstu_fast_mode(void) { return rt_hstu_env_mode("ALIEN_ML_HSTU_FAST"); }

/* Opts the three kernels of variant v into their shared-memory sizes via rcf_as_hstu_smem. */
__attribute__((unused)) static bool rt_hstu_fast_optin(RtState *st, const RtHstuFastFns *fn, int v) {
    CUresult (*set_attr)(CUfunction, int, int) = NULL;
    void *sym = st->cu.dl_handle ? dlsym(st->cu.dl_handle, "cuFuncSetAttribute") : NULL;
    memcpy(&set_attr, &sym, sizeof(set_attr));
    int64_t sf = rcf_as_hstu_smem(0, v, 0), sq = rcf_as_hstu_smem(1, v, RT_HSTU_FAST_MAX_NBL),
            sk = rcf_as_hstu_smem(2, v, 0);
    if (!set_attr || sf < 0 || sq < 0 || sk < 0) return false;
    return set_attr(fn->fwd[v], 8, (int)sf) == CUDA_SUCCESS &&
           set_attr(fn->dq[v], 8, (int)sq) == CUDA_SUCCESS &&
           set_attr(fn->dkv[v], 8, (int)sk) == CUDA_SUCCESS;
}

/* Resolves Tensor-Core variant t and opts it into its largest dynamic shared memory. */
__attribute__((unused)) static bool rt_hstu_tc_resolve(RtState *st, RtHstuFastFns *fn, CUmodule mod, int t) {
    static const char *const tn[RT_HSTU_TC_NV] = { "t2", "t4" };
    char name[64];
    snprintf(name, sizeof(name), "alien_hstu_tc_fwd_%s", tn[t]);
    bool ok = st->cu.cuModuleGetFunction(&fn->tfwd[t], mod, name) == CUDA_SUCCESS && fn->tfwd[t];
    snprintf(name, sizeof(name), "alien_hstu_tc_dq_%s", tn[t]);
    ok = ok && st->cu.cuModuleGetFunction(&fn->tdq[t], mod, name) == CUDA_SUCCESS && fn->tdq[t];
    snprintf(name, sizeof(name), "alien_hstu_tc_dkv_%s", tn[t]);
    ok = ok && st->cu.cuModuleGetFunction(&fn->tdkv[t], mod, name) == CUDA_SUCCESS && fn->tdkv[t];
    CUresult (*set_attr)(CUfunction, int, int) = NULL;
    void *sym = ok && st->cu.dl_handle ? dlsym(st->cu.dl_handle, "cuFuncSetAttribute") : NULL;
    memcpy(&set_attr, &sym, sizeof(set_attr));
    int64_t sf = rcf_as_hstu_smem(3, t, 0), sq = rcf_as_hstu_smem(4, t, RT_HSTU_FAST_MAX_NBL),
            sk = rcf_as_hstu_smem(5, t, 0);
    return ok && set_attr && sf >= 0 && sq >= 0 && sk >= 0 &&
           set_attr(fn->tfwd[t], 8, (int)sf) == CUDA_SUCCESS &&
           set_attr(fn->tdq[t], 8, (int)sq) == CUDA_SUCCESS &&
           set_attr(fn->tdkv[t], 8, (int)sk) == CUDA_SUCCESS;
}

/* Resolves the fast entries of a freshly loaded plan_recsys module for st (called by
 * rt_cuda_ensure_plan_recsys_mod, and by rt_hstu_fast_select on a miss) and opts each variant into its
 * shared memory. A module without them leaves st with no entry. Returns whether all 12 resolved; out
 * (optional) receives them even if a later bind evicts the entry. */
__attribute__((unused)) static bool rt_hstu_fast_bind(RtState *st, CUmodule mod, RtHstuFastFns *out) {
    static const char *const vn[RT_HSTU_FAST_NV] = { "r2", "r4", "r8" };
    RtHstuFastFns fn;
    memset(&fn, 0, sizeof(fn));
    bool ok = mod != NULL && st->cu.cuModuleGetFunction != NULL;
    char name[64];
    for (int v = 0; ok && v < RT_HSTU_FAST_NV; ++v) {
        snprintf(name, sizeof(name), "alien_hstu_ff_fwd_%s", vn[v]);
        ok = st->cu.cuModuleGetFunction(&fn.fwd[v], mod, name) == CUDA_SUCCESS && fn.fwd[v];
        snprintf(name, sizeof(name), "alien_hstu_ff_dq_%s", vn[v]);
        ok = ok && st->cu.cuModuleGetFunction(&fn.dq[v], mod, name) == CUDA_SUCCESS && fn.dq[v];
        snprintf(name, sizeof(name), "alien_hstu_ff_dkv_%s", vn[v]);
        ok = ok && st->cu.cuModuleGetFunction(&fn.dkv[v], mod, name) == CUDA_SUCCESS && fn.dkv[v];
    }
    ok = ok && st->cu.cuModuleGetFunction(&fn.dbrel, mod, "alien_hstu_ff_dbrel") == CUDA_SUCCESS && fn.dbrel;
    ok = ok && st->cu.cuModuleGetFunction(&fn.dbdense, mod, "alien_hstu_ff_dbdense") == CUDA_SUCCESS && fn.dbdense;
    ok = ok && st->cu.cuModuleGetFunction(&fn.prep, mod, "alien_hstu_ff_prep") == CUDA_SUCCESS && fn.prep;
    for (int v = 0; ok && v < RT_HSTU_FAST_NV; ++v)
        if (rt_hstu_fast_optin(st, &fn, v)) fn.vmask |= 1u << v;
    for (int t = 0; ok && t < RT_HSTU_TC_NV; ++t)
        if (rt_hstu_tc_resolve(st, &fn, mod, t)) fn.tmask |= 1u << t;
    /* 16 == MULTIPROCESSOR_COUNT, 81 == MAX_SHARED_MEMORY_PER_MULTIPROCESSOR (for the dispatch rule). */
    if (ok && st->cu.cuDeviceGetAttribute &&
        (st->cu.cuDeviceGetAttribute(&fn.sms, 16, st->cu.dev) != CUDA_SUCCESS ||
         st->cu.cuDeviceGetAttribute(&fn.smem_sm, 81, st->cu.dev) != CUDA_SUCCESS || fn.sms < 0 || fn.smem_sm < 0))
        fn.sms = fn.smem_sm = 0;
    pthread_mutex_lock(&g_rt_hstu_fast_mu);
    int hit = -1;
    for (int i = 0; i < RT_HSTU_FAST_ENTS && hit < 0; ++i)
        if (g_rt_hstu_fast[i].st == st) hit = i;
    for (int i = 0; i < RT_HSTU_FAST_ENTS && hit < 0 && ok; ++i)
        if (!g_rt_hstu_fast[i].st) hit = i;
    if (hit < 0 && ok) hit = (int)(g_rt_hstu_fast_next++ % RT_HSTU_FAST_ENTS);
    if (hit >= 0) {
        g_rt_hstu_fast[hit].st = ok ? st : NULL;
        g_rt_hstu_fast[hit].ctx = ok ? st->cu.ctx : NULL;
        g_rt_hstu_fast[hit].mod = ok ? mod : NULL;
        g_rt_hstu_fast[hit].fn = fn;
    }
    pthread_mutex_unlock(&g_rt_hstu_fast_mu);
    if (ok && out) *out = fn;
    return ok;
}

/* Drops every entry of st (rt_cuda_shutdown, before its modules and context go away). */
__attribute__((unused)) static void rt_hstu_fast_unbind(const RtState *st) {
    pthread_mutex_lock(&g_rt_hstu_fast_mu);
    for (int i = 0; i < RT_HSTU_FAST_ENTS; ++i)
        if (g_rt_hstu_fast[i].st == st) memset(&g_rt_hstu_fast[i], 0, sizeof(g_rt_hstu_fast[i]));
    pthread_mutex_unlock(&g_rt_hstu_fast_mu);
}

/* Copies st's fast functions when they belong to its current context and plan_recsys module. */
__attribute__((unused)) static bool rt_hstu_fast_lookup(const RtState *st, RtHstuFastFns *out) {
    bool ok = false;
    pthread_mutex_lock(&g_rt_hstu_fast_mu);
    for (int i = 0; i < RT_HSTU_FAST_ENTS && !ok; ++i) {
        if (g_rt_hstu_fast[i].st == st && g_rt_hstu_fast[i].mod && g_rt_hstu_fast[i].mod == st->cu.plan_recsys_mod &&
            g_rt_hstu_fast[i].ctx == st->cu.ctx) {
            *out = g_rt_hstu_fast[i].fn;
            ok = true;
        }
    }
    pthread_mutex_unlock(&g_rt_hstu_fast_mu);
    return ok;
}

#endif /* RT_CUDA_HSTU_FAST_BIND_DONE */

/* -------------------------------------------------------------------------
 * Part 3: host dispatch (RT_HSTU_FAST_HOST; needs the rt_cuda_plan_ops.h launch helpers and RtPrHstuGeo).
 * ------------------------------------------------------------------------- */
#if defined(RT_HSTU_FAST_HOST) && defined(RT_CUDA_HSTU_FAST_BIND_DONE) && !defined(RT_CUDA_HSTU_FAST_HOST_DONE)
#define RT_CUDA_HSTU_FAST_HOST_DONE 1

/* Inputs of one fast HSTU call (already validated by rt_pr_hstu_check). */
typedef struct RtHstuFastArgs {
    const RtSlot *dO, *Q, *K, *V, *offs, *bias;
    const RtPrHstuGeo *g;
    int64_t B, total_L, H, D, max_S;
    double scale;
    int64_t norm_mode, causal;
} RtHstuFastArgs;

typedef struct RcfHstuReq {
    int64_t is_mock, bwd, q_dtype, has_do, bmode, dBb, dHb, causal;
    int64_t nb, total_l, nh, nd, max_s, n_qkv, bias_numel, total_out;
    uint64_t pq, pk, pv, pdo;
} RcfHstuReq;
typedef struct RcfHstuPlan {
    int64_t v, gx, gq, nbl, vec, scratch, tail_off, alloc_numel, nblk, prep_n32, prep_gx, nbytes, tc_var;
} RcfHstuPlan;
typedef struct RcfHstuFnInfo {
    int64_t fast_mode, tc_mode, sms, smem_sm, tmask;
} RcfHstuFnInfo;
typedef struct RcfHstuPickOut {
    int64_t tv, threads, smem_a, smem_b;
} RcfHstuPickOut;
_Static_assert(DT_F32 == 0 && DT_BF16 == 8, "HSTU dtype ABI");
_Static_assert(sizeof(RcfHstuReq) == 160 && offsetof(RcfHstuReq, is_mock) == 0 && offsetof(RcfHstuReq, bwd) == 8 &&
               offsetof(RcfHstuReq, q_dtype) == 16 && offsetof(RcfHstuReq, has_do) == 24 &&
               offsetof(RcfHstuReq, bmode) == 32 && offsetof(RcfHstuReq, dBb) == 40 &&
               offsetof(RcfHstuReq, dHb) == 48 && offsetof(RcfHstuReq, causal) == 56 &&
               offsetof(RcfHstuReq, nb) == 64 && offsetof(RcfHstuReq, total_l) == 72 && offsetof(RcfHstuReq, nh) == 80 &&
               offsetof(RcfHstuReq, nd) == 88 && offsetof(RcfHstuReq, max_s) == 96 &&
               offsetof(RcfHstuReq, n_qkv) == 104 && offsetof(RcfHstuReq, bias_numel) == 112 &&
               offsetof(RcfHstuReq, total_out) == 120 && offsetof(RcfHstuReq, pq) == 128 &&
               offsetof(RcfHstuReq, pk) == 136 && offsetof(RcfHstuReq, pv) == 144 && offsetof(RcfHstuReq, pdo) == 152,
               "RcfHstuReq ABI");
_Static_assert(sizeof(RcfHstuPlan) == 104 && offsetof(RcfHstuPlan, v) == 0 && offsetof(RcfHstuPlan, gx) == 8 &&
               offsetof(RcfHstuPlan, gq) == 16 && offsetof(RcfHstuPlan, nbl) == 24 && offsetof(RcfHstuPlan, vec) == 32 &&
               offsetof(RcfHstuPlan, scratch) == 40 && offsetof(RcfHstuPlan, tail_off) == 48 &&
               offsetof(RcfHstuPlan, alloc_numel) == 56 && offsetof(RcfHstuPlan, nblk) == 64 &&
               offsetof(RcfHstuPlan, prep_n32) == 72 && offsetof(RcfHstuPlan, prep_gx) == 80 &&
               offsetof(RcfHstuPlan, nbytes) == 88 && offsetof(RcfHstuPlan, tc_var) == 96, "RcfHstuPlan ABI");
_Static_assert(sizeof(RcfHstuFnInfo) == 40 && offsetof(RcfHstuFnInfo, fast_mode) == 0 &&
               offsetof(RcfHstuFnInfo, tc_mode) == 8 && offsetof(RcfHstuFnInfo, sms) == 16 &&
               offsetof(RcfHstuFnInfo, smem_sm) == 24 && offsetof(RcfHstuFnInfo, tmask) == 32, "RcfHstuFnInfo ABI");
_Static_assert(sizeof(RcfHstuPickOut) == 32 && offsetof(RcfHstuPickOut, tv) == 0 &&
               offsetof(RcfHstuPickOut, threads) == 8 && offsetof(RcfHstuPickOut, smem_a) == 16 &&
               offsetof(RcfHstuPickOut, smem_b) == 24, "RcfHstuPickOut ABI");

/* Legacy dispatch-rule compat view delegating directly to rcf_as_hstu_pick. */
typedef struct RtHstuFastPlan {
    int v;
    int32_t bm;
    unsigned gx, nbl;
} RtHstuFastPlan;

__attribute__((unused)) static inline bool rt_hstu_fast_prefer(const RtHstuFastArgs *a, const RtHstuFastPlan *p,
                                                               const RtHstuFastFns *fn, bool bwd) {
    RcfHstuReq req = { 0, bwd ? 1 : 0, 0, 0, p->bm, 0, 0, 0, a->B, a->total_L, a->H, a->D, a->max_S, 0, 0, 0, 0, 0, 0, 0 };
    RcfHstuPlan pl = { p->v, (int64_t)p->gx, 0, (int64_t)p->nbl, 0, 0, 0, 0, 0, 0, 0, 0, -1 };
    RcfHstuFnInfo fi = { 1, 0, fn->sms, fn->smem_sm, 0 };
    RcfHstuPickOut out;
    return rcf_as_hstu_pick((const uint8_t *)&req, (int64_t)sizeof(req), (const uint8_t *)&pl, (int64_t)sizeof(pl),
                            (const uint8_t *)&fi, (int64_t)sizeof(fi), (uint8_t *)&out, (int64_t)sizeof(out)) == 1;
}

/* Resolves fast functions for an eligible call: 1 (use fast), 0 (fallback), -1 (strict mode error). */
static int rt_hstu_fast_select(RtState *st, bool eligible, int v, RtHstuFastFns *fn,
                               char *errcode, char *errbuf, size_t errsz) {
    int mode = rt_hstu_fast_mode();
    if (mode == 0 || !eligible) return 0;
    bool have = rt_hstu_fast_lookup(st, fn);
    if (!have && st->cu.plan_recsys_mod) have = rt_hstu_fast_bind(st, st->cu.plan_recsys_mod, fn);
    if (have && (fn->vmask & (1u << v))) return 1;
    if (mode == 2) {
        rt_cuda_plan_err(errcode, errbuf, errsz, "ERR_CUDA", "ALIEN_ML_HSTU_FAST=2: fast HSTU kernels unavailable");
        return -1;
    }
    return 0;
}

/* Parameter storage for the 23-parameter HSTU fast kernels. */
typedef struct RtHstuFastParams {
    CUdeviceptr pq, pk, pv, po, pb, pout, pdo, paux;
    int32_t totL, Hi, Di, mS, bm, bH, dBb, dHb, nm, ca, bf, o64, vec, gqi, Bi;
    float fs;
    void *params[23];
} RtHstuFastParams;

static void rt_hstu_fast_build_req(const RtState *st, const RtHstuFastArgs *a, bool bwd, int64_t total_out,
                                   RcfHstuReq *r) {
    *r = (RcfHstuReq){ st->cu.is_mock ? 1 : 0, bwd ? 1 : 0, (int64_t)a->Q->dtype, a->dO ? 1 : 0, a->g->bmode,
                       a->g->dBb, a->g->dHb, a->causal, a->B, a->total_L, a->H, a->D, a->max_S, a->g->n_qkv,
                       a->g->bias_numel, total_out, (uint64_t)a->Q->dev_ptr, (uint64_t)a->K->dev_ptr,
                       (uint64_t)a->V->dev_ptr, a->dO ? (uint64_t)a->dO->dev_ptr : 0u };
}

static void rt_hstu_fast_bind_params(const RtHstuFastArgs *a, const RcfHstuPlan *pl, CUdeviceptr out,
                                     CUdeviceptr aux, RtHstuFastParams *p) {
    memset(p, 0, sizeof(*p));
    p->pq = a->Q->dev_ptr; p->pk = a->K->dev_ptr; p->pv = a->V->dev_ptr; p->po = a->offs->dev_ptr;
    p->pb = a->bias ? a->bias->dev_ptr : (CUdeviceptr)0; p->pout = out;
    p->pdo = a->dO ? a->dO->dev_ptr : (CUdeviceptr)0; p->paux = aux;
    p->totL = (int32_t)a->total_L; p->Hi = (int32_t)a->H; p->Di = (int32_t)a->D; p->mS = (int32_t)a->max_S;
    p->bm = a->g->bmode; p->bH = a->g->biasH; p->dBb = a->g->dBb; p->dHb = a->g->dHb;
    p->nm = (int32_t)a->norm_mode; p->ca = (int32_t)a->causal; p->bf = a->Q->dtype == DT_BF16;
    p->o64 = a->offs->dtype == DT_I64; p->vec = (int32_t)pl->vec; p->gqi = (int32_t)pl->gq;
    p->Bi = (int32_t)a->B; p->fs = (float)a->scale;
    void *pp[23] = { &p->pq, &p->pk, &p->pv, &p->po, &p->pb, &p->pout, &p->pdo, &p->paux, &p->totL, &p->Hi, &p->Di,
                     &p->mS, &p->bm, &p->bH, &p->dBb, &p->dHb, &p->nm, &p->ca, &p->bf, &p->o64, &p->vec, &p->gqi, &p->fs };
    memcpy(p->params, pp, sizeof(pp));
}

/* Plans, selects, and picks TC (2), FF fast (1), fallback (0), or error (-1) via rcf_as_hstu_{shape_plan,pick}. */
static int rt_hstu_fast_prepare(RtState *st, const RtHstuFastArgs *a, bool bwd, int64_t total_out,
                                RcfHstuPlan *pl, RtHstuFastFns *fn, RcfHstuPickOut *pk,
                                char *errcode, char *errbuf, size_t errsz) {
    RcfHstuReq req;
    rt_hstu_fast_build_req(st, a, bwd, total_out, &req);
    int64_t sr = rcf_as_hstu_shape_plan((const uint8_t *)&req, (int64_t)sizeof(req), (uint8_t *)pl, (int64_t)sizeof(*pl));
    if (sr < 0) { rt_cuda_plan_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "HSTU fast shape plan failed"); return -1; }
    int sel = rt_hstu_fast_select(st, sr > 0, sr > 0 ? (int)pl->v : 0, fn, errcode, errbuf, errsz);
    if (sel <= 0) return sel;
    RcfHstuFnInfo fi = { rt_hstu_fast_mode(), rt_hstu_tc_mode(), fn->sms, fn->smem_sm, (int64_t)fn->tmask };
    int64_t pr = rcf_as_hstu_pick((const uint8_t *)&req, (int64_t)sizeof(req), (const uint8_t *)pl, (int64_t)sizeof(*pl),
                                  (const uint8_t *)&fi, (int64_t)sizeof(fi), (uint8_t *)pk, (int64_t)sizeof(*pk));
    if (pr == -2) {
        rt_cuda_plan_err(errcode, errbuf, errsz, "ERR_CUDA", "ALIEN_ML_HSTU_TC=2: Tensor-Core HSTU kernels unavailable");
        return -1;
    }
    if (pr < 0) { rt_cuda_plan_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "HSTU fast pick failed"); return -1; }
    return (int)pr;
}

/* Zeroes n32 words at out unless the offsets are well formed (then the fast kernels write every row). */
static bool rt_hstu_fast_prep(RtState *st, const RtHstuFastFns *fn, RtHstuFastParams *p, CUdeviceptr out,
                              uint64_t n32, unsigned gx, char *errcode, char *errbuf, size_t errsz) {
    CUdeviceptr pout = out;
    uint64_t n = n32;
    int32_t lim = p->bm != 0;
    void *pp[8] = { &p->po, &pout, &n, &p->totL, &p->Bi, &p->mS, &lim, &p->o64 };
    return rt_pr_launch(st, fn->prep, gx, 1u, 1u, 256u, 1u, 0u, pp, "HSTU fast prep", errcode, errbuf, errsz);
}

/* Fast HSTU_ATTN_FWD into out (Q's dtype). Returns 1 when launched, 0 for fallback, -1 on error. */
static int rt_hstu_fast_fwd(RtState *st, const RtHstuFastArgs *a, CUdeviceptr out, char *errcode, char *errbuf, size_t errsz) {
    RcfHstuPlan pl;
    RtHstuFastFns fn;
    RcfHstuPickOut pk;
    int pick = rt_hstu_fast_prepare(st, a, false, 0, &pl, &fn, &pk, errcode, errbuf, errsz);
    if (pick <= 0) return pick;
    RtHstuFastParams p;
    rt_hstu_fast_bind_params(a, &pl, out, (CUdeviceptr)0, &p);
    bool zeroed = (pl.nbytes & 3) == 0
                      ? rt_hstu_fast_prep(st, &fn, &p, out, (uint64_t)pl.prep_n32, (unsigned)pl.prep_gx, errcode, errbuf, errsz)
                      : rt_pr_zero_bytes(st, out, (size_t)pl.nbytes, errcode, errbuf, errsz);
    bool tc = pick == 2;
    CUfunction f = tc ? fn.tfwd[pk.tv] : fn.fwd[pl.v];
    if (!zeroed || !rt_pr_launch(st, f, (unsigned)pl.gx, (unsigned)a->H, (unsigned)a->B, (unsigned)pk.threads, 1u,
                                 (unsigned)pk.smem_a, p.params, tc ? "HSTU_ATTN_FWD tensor-core" : "HSTU_ATTN_FWD fast",
                                 errcode, errbuf, errsz))
        return -1;
    return 1;
}

/* Fast HSTU_ATTN_BWD: allocates and fills the packed f32 [dQ | dK | dV | d_bias] output.
 * Returns 1 when handled, 0 for fallback (nothing allocated), -1 on error (nothing left allocated). */
static int rt_hstu_fast_bwd(RtState *st, const RtHstuFastArgs *a, int64_t total, uint64_t *out_h,
                            char *errcode, char *errbuf, size_t errsz) {
    RcfHstuPlan pl;
    RtHstuFastFns fn;
    RcfHstuPickOut pk;
    int pick = rt_hstu_fast_prepare(st, a, true, total, &pl, &fn, &pk, errcode, errbuf, errsz);
    if (pick <= 0) return pick;
    int slot = rt_alloc_slot_ex(st, DT_F32, pl.alloc_numel, false, out_h, errbuf, errsz);
    if (slot < 0) { rt_cuda_plan_err(errcode, NULL, 0, "ALLOC_FAIL", ""); return -1; }
    RtSlot *s = &st->slots[slot];
    if (pl.scratch > 0) {
        size_t keep = (size_t)total * 4u;
        if (st->active_bytes >= s->nbytes - keep) st->active_bytes -= s->nbytes - keep;
        s->numel = total;
        s->nbytes = keep;
    }
    CUdeviceptr base = s->dev_ptr, dbias = base + (CUdeviceptr)((size_t)a->g->n_qkv * 12u),
                tail = base + (CUdeviceptr)((size_t)pl.tail_off * 4u);
    CUdeviceptr aux = (a->g->bmode == 1 || pl.scratch > 0) ? tail : a->g->bmode == 2 ? dbias : (CUdeviceptr)0;
    RtHstuFastParams p;
    rt_hstu_fast_bind_params(a, &pl, base, aux, &p);
    bool tc = pick == 2;
    CUfunction fq = tc ? fn.tdq[pk.tv] : fn.dq[pl.v], fk = tc ? fn.tdkv[pk.tv] : fn.dkv[pl.v];
    bool ok = rt_hstu_fast_prep(st, &fn, &p, base, (uint64_t)pl.prep_n32, (unsigned)pl.prep_gx, errcode, errbuf, errsz) &&
              !(p.bm == 2 && pl.scratch == 0 &&
                !rt_pr_zero_bytes(st, dbias, (size_t)a->g->bias_numel * 4u, errcode, errbuf, errsz)) &&
              rt_pr_launch(st, fq, (unsigned)pl.gx, (unsigned)a->H, (unsigned)a->B, (unsigned)pk.threads, 1u,
                           (unsigned)pk.smem_a, p.params, "HSTU_ATTN_BWD fast dq", errcode, errbuf, errsz) &&
              rt_pr_launch(st, fk, (unsigned)pl.gx, (unsigned)a->H, (unsigned)a->B, (unsigned)pk.threads, 1u,
                           (unsigned)pk.smem_b, p.params, "HSTU_ATTN_BWD fast dkv", errcode, errbuf, errsz);
    if (ok && p.bm == 1) {
        int32_t Bi = p.Bi, gxi = (int32_t)pl.gx, nbi = (int32_t)pl.nbl;
        void *pr[7] = { &tail, &dbias, &Bi, &p.Hi, &gxi, &nbi, &p.bH };
        ok = rt_pr_launch(st, fn.dbrel, (unsigned)pl.nblk, 1u, 1u, 256u, 1u, 1024u, pr,
                          "HSTU_ATTN_BWD fast d_rel_bias", errcode, errbuf, errsz);
    } else if (ok && p.bm == 2 && pl.scratch > 0) {
        int32_t Bi = p.Bi, nel = (int32_t)a->g->bias_numel;
        void *pd[13] = { &tail, &dbias, &p.po, &p.totL, &Bi, &p.Hi, &p.mS, &p.dBb, &p.dHb, &p.ca, &p.o64, &p.gqi, &nel };
        ok = rt_pr_launch(st, fn.dbdense, (unsigned)pl.nblk, 1u, 1u, 256u, 1u, 2048u, pd,
                          "HSTU_ATTN_BWD fast d_bias", errcode, errbuf, errsz);
    }
    if (!ok) { rt_free_slot_idx(st, slot); *out_h = 0; return -1; }
    return 1;
}

#endif /* RT_CUDA_HSTU_FAST_HOST_DONE */
