/* Standalone compiled translation unit for Alien-ML Hopper (sm_90a) modular microkernels.
 * PTX is generated purely from Alien into a build-time overlay (RT_HSOC_HAVE_GENERATED_PTX);
 * validation, env parsing, state bookkeeping, error formatting, and TMA/dispatch planning
 * live in zero-UND ext/ml/kernels/rt_hopper_soc_leaves.aln. */
#include <stddef.h>
#include "rt_common.h"
#include "rt_cuda_hopper_soc.h"
#ifdef RT_HSOC_HAVE_GENERATED_PTX
#include "rt_cuda_hopper_soc_ptx.c"
#endif

#define RT_HSOC_CU_ATTR_MAX_DYN_SMEM 8

typedef struct { _Alignas(64) uint64_t b[16]; } HsocTmap;
typedef struct { uint32_t block_x; int32_t width; uint32_t invd_bits; } HsocRmsPlan;
typedef struct { uint64_t gdim[4], gstr[3], addr; uint32_t box[4], rank; int32_t dt, swz, pad_; } HsocTmapDesc;

_Static_assert(sizeof(bool) == 1 && sizeof(CUfunction) == 8 && sizeof(CUmodule) == 8 &&
               sizeof(HsocRmsPlan) == 12 && offsetof(HsocRmsPlan, width) == 4 && offsetof(HsocRmsPlan, invd_bits) == 8 &&
               sizeof(HsocTmapDesc) == 96 && offsetof(HsocTmapDesc, gstr) == 32 && offsetof(HsocTmapDesc, addr) == 56 &&
               offsetof(HsocTmapDesc, box) == 64 && offsetof(HsocTmapDesc, rank) == 80 && offsetof(HsocTmapDesc, swz) == 88 &&
               sizeof(RtHopperSoc90a) == 48 && offsetof(RtHopperSoc90a, fn_gg_bf16_c1) == 8 &&
               offsetof(RtHopperSoc90a, fn_gg_fp8_c1) == 16 && offsetof(RtHopperSoc90a, fn_fa3_bf16_s2q2) == 24 &&
               offsetof(RtHopperSoc90a, fn_fa3_fp8_bc128) == 32 && offsetof(RtHopperSoc90a, ready) == 40 &&
               offsetof(RtState, cu.hsoc_rms_d8192) - offsetof(RtState, cu.hsoc_rms_mod) == 8 &&
               offsetof(RtState, cu.hsoc_rms_gen) - offsetof(RtState, cu.hsoc_rms_mod) == 16 &&
               offsetof(RtState, cu.hsoc_rms_state) - offsetof(RtState, cu.hsoc_rms_mod) == 24 &&
               sizeof(((RtState *)0)->cu.hsoc_rms_state) == 1,
               "Hsoc layouts must match rt_hopper_soc_leaves.aln");

extern int32_t hsoc_fs_env_enabled(const char *e);
extern int32_t hsoc_fs_rms_gate(int32_t st_ok, int32_t rms_state, const char *dis_env, int32_t has_fns);
extern int32_t hsoc_fs_rms_cc_step(int32_t cc_ok, int32_t maj, int32_t min_cc, int32_t cap_any);
extern int32_t hsoc_fs_rms_commit(void *rms_blk, uint64_t mod, uint64_t f8, uint64_t fg, void *out8, void *outg);
extern int32_t hsoc_fs_rms_err(int32_t cr, char *errcode, char *errbuf, uint64_t errsz);
extern int32_t hsoc_fs_free_action(int32_t has_mod, int32_t can_unload, int32_t cap_blocked, int32_t has_defer_out);
extern int32_t hsoc_fs_init_guard(RtHopperSoc90a *s, int32_t st_ok, const uint64_t *fns);
extern int32_t hsoc_fs_init_finish(RtHopperSoc90a *s, uint64_t mod, int32_t ok);
extern int32_t hsoc_fs_plan_rms(const uint64_t *ptrs, int32_t m, int32_t d, const float *eps, HsocRmsPlan *plan);
extern int32_t hsoc_fs_select_launch(uint64_t st_ptr, uint64_t cu_launch, const RtHopperSoc90a *hsoc, int32_t kind,
                                     uint64_t t0, uint64_t t1, uint64_t t2, uint64_t t3, uint32_t gx, CUfunction *fn_out);
extern int32_t hsoc_fs_plan_fa3_4d(int32_t is_fp8, const uint64_t *ptrs, uint64_t b, uint64_t sq,
                                   uint64_t sk, uint64_t h, uint64_t h_kv, HsocTmapDesc *reqs);
extern int32_t hsoc_fs_plan_dense_fp8(const char *dis_gg, const RtHopperSoc90a *hsoc, const uint64_t *ptrs,
                                      uint64_t m, uint64_t n, uint64_t k, const float *alpha, HsocTmapDesc *reqs);

static inline CUresult hsoc_enc(RtHopperSocTmapEncodeFn f, HsocTmap *t, const HsocTmapDesc *r) {
    static const uint32_t e1[4] = {1, 1, 1, 1};
    return f(t, r->dt, r->rank, (void *)(uintptr_t)r->addr, r->gdim, r->gstr, r->box, e1, 0, r->swz, 2, 0);
}

bool rt_hopper_soc_fa3_enabled(void) { return hsoc_fs_env_enabled(getenv("ALIEN_ML_DISABLE_HSOC_FA3")) != 0; }

static bool rt_hopper_soc_rms_ensure(RtState *st, bool is_capturing, CUfunction *out_d8192, CUfunction *out_gen) {
    int32_t st_ok = (st && st->cu.loaded && !st->cu.is_mock && !st->poisoned && !st->cu.capture_stuck) ? 1 : 0;
    int32_t has_fns = (st && st->cu.cuDeviceGetAttribute && st->cu.cuModuleLoadDataEx && st->cu.cuModuleGetFunction) ? 1 : 0;
    int32_t rms_state = st ? st->cu.hsoc_rms_state : -1;
    const char *dis_env = (st_ok && rms_state == 0) ? getenv("ALIEN_ML_DISABLE_HSOC_RMSNORM") : NULL;
    int32_t step = hsoc_fs_rms_gate(st_ok, rms_state, dis_env, has_fns);
    if (step == 1) return hsoc_fs_rms_commit(&st->cu.hsoc_rms_mod, 0, 0, 0, out_d8192, out_gen) != 0;
    if (step != 2) { if (step == 3 && st) st->cu.hsoc_rms_state = -1; return false; }
    int maj = 0, min_cc = 0;
    int cc_ok = (st->cu.cuDeviceGetAttribute(&maj, 75, st->cu.dev) == CUDA_SUCCESS &&
                 st->cu.cuDeviceGetAttribute(&min_cc, 76, st->cu.dev) == CUDA_SUCCESS);
    int32_t cs = hsoc_fs_rms_cc_step(cc_ok, maj, min_cc, is_capturing || st->cu.is_capturing || st->cu.capture_stuck);
    if (cs != 2) { if (cs == 0) st->cu.hsoc_rms_state = -1; return false; }
#ifdef RT_HSOC_HAVE_GENERATED_PTX
    CUmodule mod = NULL; CUfunction f8 = NULL, fg = NULL;
    if (st->cu.cuModuleLoadDataEx(&mod, RT_HOPPER_SOC_RMS_SM90A_PTX, 0, NULL, NULL) != CUDA_SUCCESS || !mod) {
        st->cu.hsoc_rms_state = -1; return false;
    }
    if (st->cu.cuModuleGetFunction(&f8, mod, "alien_hopper_res_rmsnorm_bf16_d8192") != CUDA_SUCCESS ||
        st->cu.cuModuleGetFunction(&fg, mod, "alien_hopper_res_rmsnorm_bf16_gen") != CUDA_SUCCESS || !f8 || !fg) {
        if (st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(mod);
        st->cu.hsoc_rms_state = -1; return false;
    }
    return hsoc_fs_rms_commit(&st->cu.hsoc_rms_mod, (uintptr_t)mod, (uintptr_t)f8, (uintptr_t)fg, out_d8192, out_gen) != 0;
#else
    (void)out_d8192; (void)out_gen; st->cu.hsoc_rms_state = -1; return false;
#endif
}

int rt_hopper_soc_res_rmsnorm_bf16(
    RtState *st, CUdeviceptr px, CUdeviceptr pr, CUdeviceptr pw, CUdeviceptr pxs, CUdeviceptr py,
    int M, int D, float eps, bool is_capturing, bool *out_cap_fail, char *errcode, char *errbuf, size_t errsz) {
    if (out_cap_fail) *out_cap_fail = false;
    if (!st || !st->cu.loaded || !st->cu.cuLaunchKernel) return 0;
    const uint64_t ptrs[5] = { px, pr, pw, pxs, py };
    HsocRmsPlan pl;
    int32_t kind = hsoc_fs_plan_rms(ptrs, M, D, &eps, &pl);
    CUfunction fn_d8192 = NULL, fn_gen = NULL;
    if (kind == 0 || !rt_hopper_soc_rms_ensure(st, is_capturing, &fn_d8192, &fn_gen)) return 0;
    float invD; memcpy(&invD, &pl.invd_bits, sizeof(invD));
    void *args_fast[] = { &px, &pr, &pw, &pxs, &py, &M, &eps, &invD };
    void *args_gen[]  = { &px, &pr, &pw, &pxs, &py, &M, &pl.width, &eps, &invD };
    CUresult cr = st->cu.cuLaunchKernel(kind == 1 ? fn_d8192 : fn_gen, (unsigned)M, 1u, 1u,
                                        pl.block_x, 1u, 1u, 0u, st->cu.stream, kind == 1 ? args_fast : args_gen, NULL);
    if (cr != CUDA_SUCCESS) {
        if (st->cu.is_capturing && out_cap_fail) *out_cap_fail = true;
        (void)hsoc_fs_rms_err((int32_t)cr, errcode, errbuf, errsz);
        return -1;
    }
    st->cuda_launches++; st->cu.hsoc_rms_launches++;
    return 1;
}

void rt_hopper_soc_90a_free_ex(RtState *st, RtHopperSoc90a *s, CUmodule *out_defer_mod) {
    if (out_defer_mod) *out_defer_mod = NULL;
    if (!s) return;
    int32_t act = hsoc_fs_free_action(s->mod != NULL, st && st->cu.loaded && !st->poisoned && st->cu.cuModuleUnload,
                                      st && (st->cu.is_capturing || st->cu.capture_stuck), out_defer_mod != NULL);
    if (act == 1) (void)st->cu.cuModuleUnload(s->mod);
    else if (act == 2) *out_defer_mod = s->mod;
    (void)hsoc_fs_init_finish(s, 0, 0);
}

void rt_hopper_soc_90a_init(RtState *st, RtHopperSoc90a *s, RtHopperSocSetAttrFn fn_set_attr) {
    const uint64_t fns[3] = { (uintptr_t)fn_set_attr, (uintptr_t)(st ? st->cu.cuModuleLoadDataEx : NULL),
                              (uintptr_t)(st ? st->cu.cuModuleGetFunction : NULL) };
    if (!hsoc_fs_init_guard(s, st && st->cu.loaded && !st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck, fns)) return;
#ifdef RT_HSOC_HAVE_GENERATED_PTX
    CUmodule mod = NULL;
    if (st->cu.cuModuleLoadDataEx(&mod, RT_HOPPER_SOC_SM90A_PTX, 0, NULL, NULL) != CUDA_SUCCESS || !mod) return;
    CUfunction *slots[4] = { &s->fn_gg_bf16_c1, &s->fn_gg_fp8_c1, &s->fn_fa3_bf16_s2q2, &s->fn_fa3_fp8_bc128 };
    static const char *const names[4] = { "alien_hopper_ggemm_bf16_c1", "alien_hopper_ggemm_fp8_c1",
                                          "alien_hopper_fa3_bf16_s2q2", "alien_hopper_fa3_fp8_bc128" };
    int ok = 1;
    for (int i = 0; i < 4 && ok; ++i)
        if (st->cu.cuModuleGetFunction(slots[i], mod, names[i]) != CUDA_SUCCESS) ok = 0;
    for (int i = 0; i < 4 && ok; ++i)
        if (fn_set_attr(*slots[i], RT_HSOC_CU_ATTR_MAX_DYN_SMEM, i < 2 ? RT_HSOC_GG_SMEM_B : RT_HSOC_FA3_SMEM_B) != CUDA_SUCCESS) ok = 0;
    if (!ok && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(mod);
    (void)hsoc_fs_init_finish(s, (uintptr_t)mod, ok);
#endif
}

static CUresult hsoc_launch384(RtState *st, const RtHopperSoc90a *hsoc, int32_t kind,
                               const void *t0, const void *t1, const void *t2, const void *t3,
                               unsigned gx, unsigned smem, void **args, uint64_t *ctr) {
    CUfunction fn = NULL;
    if (!hsoc_fs_select_launch((uintptr_t)st, (uintptr_t)(st ? st->cu.cuLaunchKernel : NULL), hsoc, kind,
                               (uintptr_t)t0, (uintptr_t)t1, (uintptr_t)t2, (uintptr_t)t3, gx, &fn)) return (CUresult)-1;
    CUresult cr = st->cu.cuLaunchKernel(fn, gx, 1u, 1u, 384u, 1u, 1u, smem, st->cu.stream, args, NULL);
    if (cr == CUDA_SUCCESS) (*ctr)++;
    return cr;
}

CUresult rt_hopper_soc_fa3_bf16_launch(
    RtState *st, const RtHopperSoc90a *hsoc, const void *tmq, const void *tmk, const void *tmv, const void *tmo,
    CUdeviceptr out, CUdeviceptr lse, CUdeviceptr norm, int32_t B, int32_t Sq, int32_t Sk, int32_t H, int32_t H_kv,
    float eff_scale, int32_t m_i32, int32_t use_tma_o, unsigned gx) {
    void *args[] = { (void *)(uintptr_t)tmq, (void *)(uintptr_t)tmk, (void *)(uintptr_t)tmv, (void *)(uintptr_t)tmo,
                     &out, &lse, &norm, &B, &Sq, &Sk, &H, &H_kv, &eff_scale, &m_i32, &use_tma_o };
    return hsoc_launch384(st, hsoc, 2, tmq, tmk, tmv, tmo, gx, (unsigned)RT_HSOC_FA3_SMEM_B, args, st ? &st->cu.hsoc_fa3_bf16_launches : NULL);
}

CUresult rt_hopper_soc_fa3_fp8_launch(
    RtState *st, const RtHopperSoc90a *hsoc, const void *tmq, const void *tmk, const void *tmv, const void *tmo,
    CUdeviceptr out, CUdeviceptr lse, int32_t B, int32_t Sq, int32_t Sk, int32_t H, int32_t H_kv,
    float eff_scale, float out_scale, int32_t causal, int32_t use_tma_o, unsigned gx) {
    void *args[] = { (void *)(uintptr_t)tmq, (void *)(uintptr_t)tmk, (void *)(uintptr_t)tmv, (void *)(uintptr_t)tmo,
                     &out, &lse, &B, &Sq, &Sk, &H, &H_kv, &eff_scale, &out_scale, &causal, &use_tma_o };
    return hsoc_launch384(st, hsoc, 3, tmq, tmk, tmv, tmo, gx, (unsigned)RT_HSOC_FA3_SMEM_B, args, st ? &st->cu.hsoc_fa3_fp8_launches : NULL);
}

CUresult rt_hopper_soc_ggemm_launch(
    RtState *st, const RtHopperSoc90a *hsoc, bool is_fp8, const void *tmx, const void *tmw, const void *tmo,
    CUdeviceptr off, CUdeviceptr bias, CUdeviceptr alpha_p, CUdeviceptr out, int32_t G, int32_t total_M,
    int32_t K, int32_t N, float ab_scale, float out_inv, int32_t ep, int32_t bf, int32_t flags, unsigned sms) {
    void *args[] = { (void *)(uintptr_t)tmx, (void *)(uintptr_t)tmw, (void *)(uintptr_t)tmo, &off, &bias, &alpha_p, &out,
                     &G, &total_M, &K, &N, &ab_scale, &out_inv, &ep, &bf, &flags };
    return hsoc_launch384(st, hsoc, is_fp8 ? 1 : 0, tmx, tmw, tmo, tmo, sms, (unsigned)RT_HSOC_GG_SMEM_B, args, st ? &st->cu.hsoc_gg_launches : NULL);
}

CUresult rt_hopper_soc_fa3_4d_dispatch(
    RtState *st, const RtHopperSoc90a *hsoc, RtHopperSocTmapEncodeFn f, bool is_fp8,
    CUdeviceptr q, CUdeviceptr k, CUdeviceptr v, CUdeviceptr out, CUdeviceptr lse, CUdeviceptr norm,
    int64_t B, int64_t Sq, int64_t Sk, int64_t H, int64_t H_kv, float es, float os, int32_t causal, unsigned gx) {
    const uint64_t ptrs[4] = { q, k, v, out };
    HsocTmapDesc req[4]; HsocTmap tm[4];
    int32_t mode = f ? hsoc_fs_plan_fa3_4d(is_fp8, ptrs, (uint64_t)B, (uint64_t)Sq, (uint64_t)Sk, (uint64_t)H, (uint64_t)H_kv, req) : 0;
    if (!mode) return (CUresult)-1;
    for (int i = 0; i < 3; ++i) if (hsoc_enc(f, &tm[i], &req[i]) != CUDA_SUCCESS) return (CUresult)-1;
    int32_t uo = (mode == 2 && hsoc_enc(f, &tm[3], &req[3]) == CUDA_SUCCESS) ? 1 : 0;
    if (!uo) memset(&tm[3], 0, sizeof(tm[3]));
    return is_fp8 ? rt_hopper_soc_fa3_fp8_launch(st, hsoc, &tm[0], &tm[1], &tm[2], &tm[3], out, lse, (int32_t)B, (int32_t)Sq, (int32_t)Sk, (int32_t)H, (int32_t)H_kv, es, os, causal, uo, gx)
                  : rt_hopper_soc_fa3_bf16_launch(st, hsoc, &tm[0], &tm[1], &tm[2], &tm[3], out, lse, norm, (int32_t)B, (int32_t)Sq, (int32_t)Sk, (int32_t)H, (int32_t)H_kv, es, causal, uo, gx);
}

CUresult rt_hopper_soc_dense_fp8_dispatch(
    RtState *st, const RtHopperSoc90a *hsoc, RtHopperSocTmapEncodeFn f, unsigned sms,
    CUdeviceptr a, CUdeviceptr b, CUdeviceptr d, CUdeviceptr sca, CUdeviceptr scb, int64_t M, int64_t N, int64_t K, float alpha) {
    const uint64_t ptrs[5] = { a, b, d, sca, scb };
    HsocTmapDesc req[3]; HsocTmap tm[3];
    int32_t fl = f ? hsoc_fs_plan_dense_fp8(getenv("ALIEN_ML_DISABLE_HSOC_GG"), hsoc, ptrs, (uint64_t)M, (uint64_t)N, (uint64_t)K, &alpha, req) : 0;
    if (!fl) return (CUresult)-1;
    for (int i = 0; i < 3; ++i) if (hsoc_enc(f, &tm[i], &req[i]) != CUDA_SUCCESS) return (CUresult)-1;
    return rt_hopper_soc_ggemm_launch(st, hsoc, true, &tm[0], &tm[1], &tm[2], 0, sca, scb, d, 1, (int32_t)M, (int32_t)K, (int32_t)N, alpha, 1.0f, 0, 0, fl, sms);
}
