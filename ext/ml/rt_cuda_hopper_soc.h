/* Thin C-ABI header for Alien-ML Hopper (sm_90a) modular microkernels (rt_cuda_hopper_soc.c). */
#ifndef ALIEN_ML_RT_CUDA_HOPPER_SOC_H
#define ALIEN_ML_RT_CUDA_HOPPER_SOC_H

#define RT_HSOC_GG_SMEM_B  230400
#define RT_HSOC_FA3_SMEM_B 230400

typedef struct {
    CUmodule mod;
    CUfunction fn_gg_bf16_c1, fn_gg_fp8_c1, fn_fa3_bf16_s2q2, fn_fa3_fp8_bc128;
    bool ready;
} RtHopperSoc90a;

typedef CUresult (*RtHopperSocSetAttrFn)(CUfunction hfunc, int attrib, int value);
typedef CUresult (*RtHopperSocTmapEncodeFn)(
    void *tmap, int dt, uint32_t rank, void *addr, const uint64_t *gdim, const uint64_t *gstr,
    const uint32_t *box, const uint32_t *estr, int il, int swz, int l2, int oob);

/* Clears per-session Hopper RMSNorm handles without calling CUDA driver APIs (abandon/fork safe). */
static inline void rt_hopper_soc_rms_clear_host(RtState *st) {
    if (!st) return;
    st->cu.hsoc_rms_mod = NULL; st->cu.hsoc_rms_d8192 = NULL; st->cu.hsoc_rms_gen = NULL; st->cu.hsoc_rms_state = 0;
}

#ifdef ALIEN_ML_WITH_HOPPER_SOC
bool rt_hopper_soc_fa3_enabled(void);
int rt_hopper_soc_res_rmsnorm_bf16(
    RtState *st, CUdeviceptr px, CUdeviceptr pr, CUdeviceptr pw, CUdeviceptr pxs, CUdeviceptr py,
    int M, int D, float eps, bool is_capturing, bool *out_cap_fail, char *errcode, char *errbuf, size_t errsz);
void rt_hopper_soc_90a_free_ex(RtState *st, RtHopperSoc90a *s, CUmodule *out_defer_mod);
void rt_hopper_soc_90a_init(RtState *st, RtHopperSoc90a *s, RtHopperSocSetAttrFn fn_set_attr);
CUresult rt_hopper_soc_fa3_bf16_launch(
    RtState *st, const RtHopperSoc90a *hsoc, const void *tmq, const void *tmk, const void *tmv, const void *tmo,
    CUdeviceptr out, CUdeviceptr lse_or_zero, CUdeviceptr norm_or_zero, int32_t B, int32_t Sq, int32_t Sk,
    int32_t H, int32_t H_kv, float eff_scale, int32_t m_i32, int32_t use_tma_o, unsigned int gx_pers);
CUresult rt_hopper_soc_fa3_fp8_launch(
    RtState *st, const RtHopperSoc90a *hsoc, const void *tmq, const void *tmk, const void *tmv, const void *tmo,
    CUdeviceptr out, CUdeviceptr lse_or_zero, int32_t B, int32_t Sq, int32_t Sk, int32_t H, int32_t H_kv,
    float eff_scale, float out_scale, int32_t causal, int32_t use_tma_o, unsigned int gx_pers);
CUresult rt_hopper_soc_ggemm_launch(
    RtState *st, const RtHopperSoc90a *hsoc, bool is_fp8, const void *tmx, const void *tmw, const void *tmo,
    CUdeviceptr offsets_i32, CUdeviceptr bias_or_zero, CUdeviceptr alpha_f32_or_zero, CUdeviceptr out,
    int32_t G, int32_t total_M, int32_t K, int32_t N, float ab_scale, float out_inv_scale,
    int32_t ep_i32, int32_t bf_i32, int32_t flags, unsigned int sms);
CUresult rt_hopper_soc_fa3_4d_dispatch(
    RtState *st, const RtHopperSoc90a *hsoc, RtHopperSocTmapEncodeFn fn_tmap, bool is_fp8,
    CUdeviceptr q, CUdeviceptr k, CUdeviceptr v, CUdeviceptr out, CUdeviceptr lse_or_zero, CUdeviceptr norm_or_zero,
    int64_t B, int64_t Sq, int64_t Sk, int64_t H, int64_t H_kv, float eff_scale, float out_scale,
    int32_t causal, unsigned int gx_pers);
CUresult rt_hopper_soc_dense_fp8_dispatch(
    RtState *st, const RtHopperSoc90a *hsoc, RtHopperSocTmapEncodeFn fn_tmap, unsigned int sms,
    CUdeviceptr a_ptr, CUdeviceptr b_ptr, CUdeviceptr d_ptr, CUdeviceptr sc_a_ptr, CUdeviceptr sc_b_ptr,
    int64_t M, int64_t N, int64_t K, float alpha);
#else /* Single-TU legacy builds without rt_cuda_hopper_soc.c */
static inline void rt_hsoc_ign_(int z, ...) { (void)z; }
static inline bool rt_hopper_soc_fa3_enabled(void) { return false; }
static inline int rt_hopper_soc_res_rmsnorm_bf16(RtState *st, CUdeviceptr px, CUdeviceptr pr, CUdeviceptr pw, CUdeviceptr pxs, CUdeviceptr py, int M, int D, float eps, bool cap, bool *cf, char *ec, char *eb, size_t es) { rt_hsoc_ign_(0, st, px, pr, pw, pxs, py, M, D, eps, cap, ec, eb, es); if (cf) *cf = false; return 0; }
static inline void rt_hopper_soc_90a_free_ex(RtState *st, RtHopperSoc90a *s, CUmodule *dm) { (void)st; if (dm) *dm = NULL; if (s) memset(s, 0, sizeof(*s)); }
static inline void rt_hopper_soc_90a_init(RtState *st, RtHopperSoc90a *s, RtHopperSocSetAttrFn f) { (void)st; (void)f; if (s) memset(s, 0, sizeof(*s)); }
static inline CUresult rt_hopper_soc_fa3_bf16_launch(RtState *st, const RtHopperSoc90a *h, const void *q, const void *k, const void *v, const void *o, CUdeviceptr op, CUdeviceptr l, CUdeviceptr n, int32_t B, int32_t Sq, int32_t Sk, int32_t H, int32_t Hk, float es, int32_t m, int32_t u, unsigned gx) { rt_hsoc_ign_(0, st, h, q, k, v, o, op, l, n, B, Sq, Sk, H, Hk, es, m, u, gx); return (CUresult)-1; }
static inline CUresult rt_hopper_soc_fa3_fp8_launch(RtState *st, const RtHopperSoc90a *h, const void *q, const void *k, const void *v, const void *o, CUdeviceptr op, CUdeviceptr l, int32_t B, int32_t Sq, int32_t Sk, int32_t H, int32_t Hk, float es, float os, int32_t c, int32_t u, unsigned gx) { rt_hsoc_ign_(0, st, h, q, k, v, o, op, l, B, Sq, Sk, H, Hk, es, os, c, u, gx); return (CUresult)-1; }
static inline CUresult rt_hopper_soc_ggemm_launch(RtState *st, const RtHopperSoc90a *h, bool fp8, const void *x, const void *w, const void *o, CUdeviceptr of, CUdeviceptr bi, CUdeviceptr al, CUdeviceptr op, int32_t G, int32_t M, int32_t K, int32_t N, float ab, float oi, int32_t ep, int32_t bf, int32_t fl, unsigned sms) { rt_hsoc_ign_(0, st, h, fp8, x, w, o, of, bi, al, op, G, M, K, N, ab, oi, ep, bf, fl, sms); return (CUresult)-1; }
static inline CUresult rt_hopper_soc_fa3_4d_dispatch(RtState *st, const RtHopperSoc90a *h, RtHopperSocTmapEncodeFn f, bool fp8, CUdeviceptr q, CUdeviceptr k, CUdeviceptr v, CUdeviceptr o, CUdeviceptr l, CUdeviceptr n, int64_t B, int64_t Sq, int64_t Sk, int64_t H, int64_t Hk, float es, float os, int32_t c, unsigned gx) { rt_hsoc_ign_(0, st, h, f, fp8, q, k, v, o, l, n, B, Sq, Sk, H, Hk, es, os, c, gx); return (CUresult)-1; }
static inline CUresult rt_hopper_soc_dense_fp8_dispatch(RtState *st, const RtHopperSoc90a *h, RtHopperSocTmapEncodeFn f, unsigned sms, CUdeviceptr a, CUdeviceptr b, CUdeviceptr d, CUdeviceptr sa, CUdeviceptr sb, int64_t M, int64_t N, int64_t K, float al) { rt_hsoc_ign_(0, st, h, f, sms, a, b, d, sa, sb, M, N, K, al); return (CUresult)-1; }
#endif /* ALIEN_ML_WITH_HOPPER_SOC */

#endif /* ALIEN_ML_RT_CUDA_HOPPER_SOC_H */
