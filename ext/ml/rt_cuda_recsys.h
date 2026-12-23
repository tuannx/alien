#ifndef ALIEN_ML_RT_CUDA_RECSYS_H
#define ALIEN_ML_RT_CUDA_RECSYS_H

#include "rt_common.h"

#ifndef ALIEN_ML_HAVE_CUDA_RECSYS_FAST_LEAVES
#error "ext/ml/rt_cuda_recsys.h requires -DALIEN_ML_HAVE_CUDA_RECSYS_FAST_LEAVES + rt_cuda_recsys_fast_leaves.o"
#endif
extern int64_t rcf_as_recsys_plan(const uint8_t *req, int64_t req_n, const uint8_t *slots, int64_t slots_n,
                                  uint8_t *out, int64_t out_n);
extern int64_t rcf_as_recsys_verb(const uint8_t *verb, int64_t verb_n, int64_t ntoks);

typedef struct RcfSlot {
    uint64_t slot_ptr, dev_ptr;
    int64_t numel;
    uint64_t nbytes;
    uint32_t dtype, flags;
} RcfSlot;
typedef struct RcfRsReq {
    int64_t op, flags, d0, d1, d2, d3, d4, d5, d6, d7, d8;
} RcfRsReq;
typedef struct RcfRsPlan {
    int64_t v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11;
} RcfRsPlan;
_Static_assert(DT_F32 == 0 && DT_I32 == 2 && DT_I64 == 4, "RecSys dtype ABI");
_Static_assert(sizeof(RcfSlot) == 40 && offsetof(RcfSlot, slot_ptr) == 0 && offsetof(RcfSlot, dev_ptr) == 8 &&
               offsetof(RcfSlot, numel) == 16 && offsetof(RcfSlot, nbytes) == 24 && offsetof(RcfSlot, dtype) == 32 &&
               offsetof(RcfSlot, flags) == 36, "RcfSlot ABI");
_Static_assert(sizeof(RcfRsReq) == 88 && offsetof(RcfRsReq, op) == 0 && offsetof(RcfRsReq, flags) == 8 &&
               offsetof(RcfRsReq, d0) == 16 && offsetof(RcfRsReq, d1) == 24 && offsetof(RcfRsReq, d2) == 32 &&
               offsetof(RcfRsReq, d3) == 40 && offsetof(RcfRsReq, d4) == 48 && offsetof(RcfRsReq, d5) == 56 &&
               offsetof(RcfRsReq, d6) == 64 && offsetof(RcfRsReq, d7) == 72 && offsetof(RcfRsReq, d8) == 80, "RcfRsReq ABI");
_Static_assert(sizeof(RcfRsPlan) == 96 && offsetof(RcfRsPlan, v0) == 0 && offsetof(RcfRsPlan, v1) == 8 &&
               offsetof(RcfRsPlan, v2) == 16 && offsetof(RcfRsPlan, v3) == 24 && offsetof(RcfRsPlan, v4) == 32 &&
               offsetof(RcfRsPlan, v5) == 40 && offsetof(RcfRsPlan, v6) == 48 && offsetof(RcfRsPlan, v7) == 56 &&
               offsetof(RcfRsPlan, v8) == 64 && offsetof(RcfRsPlan, v9) == 72 && offsetof(RcfRsPlan, v10) == 80 &&
               offsetof(RcfRsPlan, v11) == 88, "RcfRsPlan ABI");

/* -------------------------------------------------------------------------
 * Built-in PTX 7.0 Fused GPU RecSys & Optimizer Kernels (sm_80 / sm_90, 0 spills)
 *
 * All kernels are 100% stream-ordered and CUDA-Graph-capturable:
 *   1. TBE_FWD: Table-Batched EmbeddingBag Forward (T tables x B bags in 1 launch)
 *   2. TBE_BWD_ADAGRAD: sparse active-row dedup, CSR-ordered gradient sums,
 *      and RowWiseAdagrad updates without a [V, D] dense gradient buffer
 *   3. DLRM_INTERACT_FWD / BWD: Fused upper-triangular dot interaction (zero [B, F, F])
 *   4. BIAS_RELU_FWD / RELU_BIAS_BWD: Fused MLP bias+ReLU forward and grad+dbias reduce
 *   5. BCE_FWD_BWD / HINGE_FWD_BWD: Fused weighted BCEWithLogits + within-session hinge
 *   6. ADAM_ADVANCE / ADAM_STEP: Fused in-place Adam / AdamW (CUDA-Graph-safe!)
 *   7. SLICE_2D_TO_3D / SLICE_3D_TO_2D: Dense embedding insert/extract into [B, F, D]
 * ------------------------------------------------------------------------- */

/* Pure-Alien PTX emitted into build-time overlay rt_cuda_recsys_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_recsys*.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_recsys_ptx.h"
#endif

static bool rt_cuda_ensure_recsys_mod(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.recsys_mod) return true;
    if (!st->is_cuda || !st->cu.loaded) {
        if (errcode) strcpy(errcode, "ERR_NO_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "CUDA not initialized");
        return false;
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    if (errcode) strcpy(errcode, "ERR_NO_CUDA");
    if (errbuf && errsz > 0) snprintf(errbuf, errsz, "recsys: built without generated PTX overlay");
    return false;
#else
    CUmodule mod = NULL;
    const size_t scalar_len = sizeof(RT_CUDA_RECSYS_PTX) - 1;
    size_t preamble_len = 0;
    int nl_seen = 0;
    while (preamble_len + 1 < sizeof(RT_CUDA_TBE_D64_PTX) && nl_seen < 3) {
        if (RT_CUDA_TBE_D64_PTX[preamble_len++] == '\n') nl_seen++;
    }
    const size_t vec_len = sizeof(RT_CUDA_TBE_D64_PTX) - preamble_len;
    char *ptx = malloc(scalar_len + vec_len);
    if (!ptx) {
        if (errcode) strcpy(errcode, "ERR_OOM");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cannot assemble RecSys PTX module");
        return false;
    }
    memcpy(ptx, RT_CUDA_RECSYS_PTX, scalar_len);
    memcpy(ptx + scalar_len, RT_CUDA_TBE_D64_PTX + preamble_len, vec_len);
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, ptx, 0, NULL, NULL);
    free(ptx);
    if (r != CUDA_SUCCESS || !mod) {
        if (errcode) strcpy(errcode, "ERR_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuModuleLoadDataEx(recsys) failed: %d", r);
        return false;
    }
    bool ok = true;
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_fwd,          mod, "alien_tbe_fwd_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_fwd_d64, mod, "alien_tbe_fwd_f32_d64") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_ht_clear,     mod, "alien_tbe_ht_clear") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_dedup_insert, mod, "alien_tbe_dedup_insert") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_dedup_lookup, mod, "alien_tbe_dedup_lookup") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_zero_grads,   mod, "alien_tbe_bwd_zero_grads") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_bwd_accum,    mod, "alien_tbe_bwd_accum") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_dedup_insert_det, mod, "alien_tbe_dedup_insert_det") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_dedup_link_det,   mod, "alien_tbe_dedup_link_det") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_bwd_accum_det,    mod, "alien_tbe_bwd_accum_det") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_adagrad_apply,mod, "alien_tbe_rowwise_adagrad_apply") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_zero_grads_d64, mod, "alien_tbe_bwd_zero_grads_d64") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_tbe_adagrad_d64, mod, "alien_tbe_rowwise_adagrad_d64") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_interact_fwd,     mod, "alien_dlrm_interact_fwd_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_interact_bwd,     mod, "alien_dlrm_interact_bwd_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_bias_relu_fwd,    mod, "alien_bias_relu_fwd_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_relu_bias_bwd,    mod, "alien_relu_bias_bwd_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_bce_fwd_bwd,      mod, "alien_bce_logits_fwd_bwd_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_hinge_fwd_bwd,    mod, "alien_pairwise_hinge_fwd_bwd_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_adam_advance,     mod, "alien_adam_step_advance") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_adam_step,        mod, "alien_adam_step_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_copy_2d_to_3d,    mod, "alien_copy_2d_to_3d_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_copy_3d_to_2d,    mod, "alien_copy_3d_to_2d_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_copy_2d_slice,    mod, "alien_copy_2d_slice_f32") == CUDA_SUCCESS);
    ok = ok && (st->cu.cuModuleGetFunction(&st->cu.fn_fill_u64,         mod, "alien_fill_u64") == CUDA_SUCCESS);
    if (!ok) {
        st->cu.cuModuleUnload(mod);
        if (errcode) strcpy(errcode, "ERR_CUDA");
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuModuleGetFunction(recsys) failed");
        return false;
    }
    st->cu.recsys_mod = mod;
    return true;
#endif
}

static inline bool rt_rs_fail(const char *msg, char *errcode, char *errbuf, size_t errsz) {
    strcpy(errcode, "ERR_INVALID_ARG");
    snprintf(errbuf, errsz, "%s", msg);
    return false;
}

static inline void rt_rs_pack_slots(RcfSlot *dst, RtSlot *const *src, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        const RtSlot *s = src[i];
        dst[i] = (RcfSlot){ (uint64_t)(uintptr_t)s, s ? (uint64_t)s->dev_ptr : 0u, s ? s->numel : 0,
                            s ? (uint64_t)s->nbytes : 0u, s ? (uint32_t)s->dtype : 0u,
                            (s ? 1u : 0u) | ((s && s->is_cuda) ? 2u : 0u) };
    }
}

/* Cold error formatter for rcf_as_recsys_plan failures. */
static int rt_rs_plan_err(const char *op, int64_t rc, const char *const *names, size_t nslots,
                          const RcfRsPlan *pl, char *errcode, char *errbuf, size_t errsz) {
    static const char *const msgs[23] = {
        NULL, "TBE: partial table row", "TBE: indices must have <= 2^31-1 elements",
        "TBE_FWD: output aliases tables", "TBE_FWD: operands must be naturally aligned",
        "TBE_BWD_ADAGRAD: deterministic B*T must be < 2^31-1", "TBE_BWD_ADAGRAD: total table rows must be <= 2^31-1",
        NULL, "TBE_BWD_ADAGRAD scratch or operand slots must be distinct",
        "TBE_BWD_ADAGRAD: operands must be naturally aligned",
        "bad DLRM_INTERACT_FWD args", "bad DLRM_INTERACT_BWD args (need P >= F*(F-1)/2, D <= 1024)",
        "bad BIAS_RELU_FWD args", "bad RELU_BIAS_BWD args", "bad BCE_FWD_BWD args", "bad HINGE_FWD_BWD args",
        NULL, NULL, "ADAM_STEP: grad, m and v must have param's element count",
        "ADAM_STEP slots must be distinct", "bad COPY_SLICE args", "COPY_SLICE src and dst must be distinct",
        "bad COPY_2D_SLICE args"
    };
    strcpy(errcode, "ERR_INVALID_ARG");
    if (rc == -2 && pl->v0 >= 0 && (size_t)pl->v0 < nslots) {
        const char *dt_s = pl->v1 == DT_F32 ? "f32" : (pl->v1 == DT_I32 ? "i32" : "i64");
        snprintf(errbuf, errsz, "%s: operand %s must be a CUDA %s slot with >= %lld elements",
                 op, names[pl->v0], dt_s, (long long)pl->v2);
    } else if (rc == -3 && pl->v0 >= 1 && pl->v0 <= 22 && msgs[pl->v0]) {
        snprintf(errbuf, errsz, "%s", msgs[pl->v0]);
    } else if (rc == -4) {
        snprintf(errbuf, errsz, "%s: need power-of-2 ht_cap > %lld and max_active >= %lld (min(nnz, total_rows))",
                 op, (long long)pl->v0, (long long)pl->v0);
    } else if (rc == -5) {
        snprintf(errbuf, errsz, "%s: bad dims (need B>0, 0<T<=65535, 0<D<=%d, 0<=out_f_off, out_f_off+T<=out_F)",
                 op, (int)pl->v0);
    } else {
        snprintf(errbuf, errsz, "%s: invalid plan request", op);
    }
    return -1;
}

/* Packs nslots into stack RcfSlot[] and runs rcf_as_recsys_plan once; inline lets GCC/Clang unroll from regs. */
static inline int rt_rs_plan_run(const RcfRsReq *req, RtSlot *const *raw, size_t nslots, RcfRsPlan *pl) {
    RcfSlot slots[12];
    if (nslots > 12) return -1;
    rt_rs_pack_slots(slots, raw, nslots);
    return (int)rcf_as_recsys_plan((const uint8_t *)req, (int64_t)sizeof(*req), (const uint8_t *)slots,
                                   (int64_t)(nslots * sizeof(RcfSlot)), (uint8_t *)pl, (int64_t)sizeof(*pl));
}

/* Validates a RecSys op via rcf_as_recsys_plan, formatting exact parent errors on failure. */
static inline int rt_rs_plan_check(const char *op, const RcfRsReq *req, RtSlot *const *raw, const char *const *names,
                                   size_t nslots, RcfRsPlan *pl, char *errcode, char *errbuf, size_t errsz) {
    int rc = rt_rs_plan_run(req, raw, nslots, pl);
    return rc >= 0 ? rc : rt_rs_plan_err(op, rc, names, nslots, pl, errcode, errbuf, errsz);
}

/* Shared TBE operand check compat shim delegating directly to rcf_as_recsys_plan (op=0, flags=1). */
__attribute__((unused)) static inline bool rt_rs_tbe_check(
    const char *op, RtSlot *tables, RtSlot *row_offs, RtSlot *indices, RtSlot *offsets, RtSlot *out,
    int32_t B, int32_t T, int32_t D, int32_t d_max, int32_t out_F, int32_t out_f_off,
    uint64_t *total_rows, int32_t *nnz_cap, char *errcode, char *errbuf, size_t errsz) {
    RtSlot *raw[5] = { tables, row_offs, indices, offsets, out };
    static const char *const nm[5] = { "tables", "row_offs", "indices", "offsets", "out/dout" };
    RcfRsReq req;
    req.op = 0; req.flags = 1; req.d0 = B; req.d1 = T; req.d2 = D; req.d3 = out_F; req.d4 = out_f_off; req.d5 = d_max;
    RcfRsPlan pl;
    if (rt_rs_plan_check(op, &req, raw, nm, 5, &pl, errcode, errbuf, errsz) < 0) return false;
    *total_rows = (uint64_t)pl.v0;
    *nnz_cap = (int32_t)pl.v1;
    return true;
}

static bool rt_recsys_tbe_fwd(RtState *st, RtSlot *tables, RtSlot *row_offs, RtSlot *indices, RtSlot *offsets,
                              RtSlot *out, int32_t B, int32_t T, int32_t D, int32_t out_F, int32_t out_f_off,
                              int32_t mode_mean, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[5] = { tables, row_offs, indices, offsets, out };
    static const char *const nm[5] = { "tables", "row_offs", "indices", "offsets", "out/dout" };
    RcfRsReq req;
    req.op = 0; req.flags = 0; req.d0 = B; req.d1 = T; req.d2 = D; req.d3 = out_F; req.d4 = out_f_off; req.d5 = 0;
    RcfRsPlan pl;
    if (rt_rs_plan_check("TBE_FWD", &req, raw, nm, 5, &pl, errcode, errbuf, errsz) < 0) return false;
    uint64_t total_rows = (uint64_t)pl.v0;
    int32_t nnz_cap = (int32_t)pl.v1;
    CUdeviceptr p0 = tables->dev_ptr, p1 = row_offs->dev_ptr, p2 = indices->dev_ptr,
                p3 = offsets->dev_ptr, p4 = out->dev_ptr;
    void *params[13] = { &p0, &p1, &p2, &p3, &p4, &B, &T, &D, &out_F, &out_f_off, &mode_mean, &total_rows, &nnz_cap };
    CUresult r = st->cu.cuLaunchKernel(pl.v2 ? st->cu.fn_tbe_fwd_d64 : st->cu.fn_tbe_fwd,
                                       (unsigned int)pl.v3, (unsigned int)pl.v4, 1u,
                                       (unsigned int)pl.v5, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "TBE_FWD launch failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_tbe_bwd_adagrad(RtState *st, RtSlot *tables, RtSlot *row_acc, RtSlot *row_offs, RtSlot *indices,
                                      RtSlot *offsets, RtSlot *dout, RtSlot *ht_keys, RtSlot *ht_slots,
                                      RtSlot *active_rows, RtSlot *active_cnt, RtSlot *nnz_slot, RtSlot *active_grads,
                                      int32_t B, int32_t T, int32_t D, int32_t out_F, int32_t out_f_off, int32_t mode_mean,
                                      int32_t ht_cap, int32_t max_active, float lr, float eps,
                                      char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[12] = { tables, row_offs, indices, offsets, dout, row_acc, ht_keys, ht_slots,
                        active_rows, active_cnt, nnz_slot, active_grads };
    static const char *const nm[12] = { "tables", "row_offs", "indices", "offsets", "out/dout", "row_acc",
                                        "ht_keys", "ht_slots", "active_rows", "active_cnt", "nnz_slot", "active_grads" };
    RcfRsReq req = { 1, st->deterministic ? 1 : 0, B, T, D, out_F, out_f_off, ht_cap, max_active, 0, 0 };
    RcfRsPlan pl;
    int pr = rt_rs_plan_run(&req, raw, 12, &pl);
    if (pr < 0 && pr > -100) return rt_rs_plan_err("TBE_BWD_ADAGRAD", pr, nm, 12, &pl, errcode, errbuf, errsz) >= 0;
    if (!(lr >= 0.0f) || !(eps > 0.0f) || !isfinite(lr) || !isfinite(eps)) {
        return rt_rs_fail("TBE_BWD_ADAGRAD: need finite lr >= 0 and eps > 0", errcode, errbuf, errsz);
    }
    if (pr <= -100) return rt_rs_plan_err("TBE_BWD_ADAGRAD", pr + 100, nm, 12, &pl, errcode, errbuf, errsz) >= 0;
    uint64_t total_rows = (uint64_t)pl.v0;
    int32_t nnz_cap = (int32_t)pl.v1, mask = (int32_t)pl.v2;
    CUdeviceptr pt = tables->dev_ptr, pa = row_acc->dev_ptr, pro = row_offs->dev_ptr,
                pi = indices->dev_ptr, po = offsets->dev_ptr, pdo = dout->dev_ptr,
                phk = ht_keys->dev_ptr, phs = ht_slots->dev_ptr, par = active_rows->dev_ptr,
                pac = active_cnt->dev_ptr, pns = nnz_slot->dev_ptr, pag = active_grads->dev_ptr;
    unsigned int bag_blocks = (unsigned int)pl.v3;
    CUresult r;
    {
        void *p[4] = { &phk, &phs, &pac, &ht_cap };
        r = st->cu.cuLaunchKernel(st->cu.fn_tbe_ht_clear, (unsigned int)pl.v4, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, p, NULL);
        if (r != CUDA_SUCCESS) goto fail;
        st->cuda_launches++;
    }
    /* Dedup caps probes <= ht_cap and active_rows < max_active; deterministic mode pre-fills nnz_slot with
     * 0xFFFFFFFE (-2) so each occurrence is claimed once, preventing cycles when bags overlap. */
    const bool det = st->deterministic, vec_zero = pl.v5 != 0, vec_apply = pl.v6 != 0;
    {
        void *p[13] = { &pro, &pi, &po, &phk, &phs, &par, &pac, &B, &T, &mask, &total_rows, &nnz_cap, &max_active };
        r = st->cu.cuLaunchKernel(det ? st->cu.fn_tbe_dedup_insert_det : st->cu.fn_tbe_dedup_insert,
                                  bag_blocks, 1u, 1u, 128u, 1u, 1u, 0, st->cu.stream, p, NULL);
        if (r != CUDA_SUCCESS) goto fail;
        st->cuda_launches++;
    }
    if (det && indices->numel > 0) {
        r = st->cu.cuMemsetD32Async(pns, 0xFFFFFFFEu, (size_t)indices->numel, st->cu.stream);
        if (r != CUDA_SUCCESS) goto fail;
    }
    {
        void *p[11] = { &pro, &pi, &po, &phk, &phs, &pns, &B, &T, &mask, &total_rows, &nnz_cap };
        r = st->cu.cuLaunchKernel(det ? st->cu.fn_tbe_dedup_link_det : st->cu.fn_tbe_dedup_lookup,
                                  bag_blocks, 1u, 1u, 128u, 1u, 1u, 0, st->cu.stream, p, NULL);
        if (r != CUDA_SUCCESS) goto fail;
        st->cuda_launches++;
    }
    if (det) {
        void *p[16] = { &pdo, &po, &pns, &pag, &phk, &phs, &par, &pac,
                        &B, &T, &D, &out_F, &out_f_off, &mode_mean, &mask, &nnz_cap };
        r = st->cu.cuLaunchKernel(st->cu.fn_tbe_bwd_accum_det, (unsigned int)max_active, 1u, 1u,
                                  (unsigned int)pl.v8, 1u, 1u, 0, st->cu.stream, p, NULL);
        if (r != CUDA_SUCCESS) goto fail;
        st->cuda_launches++;
    } else {
        void *pz[3] = { &pag, &pac, vec_zero ? &max_active : &D };
        r = st->cu.cuLaunchKernel(vec_zero ? st->cu.fn_tbe_zero_grads_d64 : st->cu.fn_tbe_zero_grads,
                                  (unsigned int)pl.v10, 1u, 1u, (unsigned int)pl.v11, 1u, 1u, 0, st->cu.stream, pz, NULL);
        if (r != CUDA_SUCCESS) goto fail;
        st->cuda_launches++;
        void *p[11] = { &pdo, &po, &pns, &pag, &B, &T, &D, &out_F, &out_f_off, &mode_mean, &nnz_cap };
        r = st->cu.cuLaunchKernel(st->cu.fn_tbe_bwd_accum, (unsigned int)B, (unsigned int)T, 1u,
                                  (unsigned int)D, 1u, 1u, 0, st->cu.stream, p, NULL);
        if (r != CUDA_SUCCESS) goto fail;
        st->cuda_launches++;
    }
    {
        void *p[8] = { &pt, &pa, &par, &pag, &pac, vec_apply ? &max_active : &D, &lr, &eps };
        r = st->cu.cuLaunchKernel(vec_apply ? st->cu.fn_tbe_adagrad_d64 : st->cu.fn_tbe_adagrad_apply,
                                  vec_apply ? (unsigned int)pl.v7 : (unsigned int)max_active, 1u, 1u,
                                  (unsigned int)pl.v9, 1u, 1u, 0, st->cu.stream, p, NULL);
        if (r != CUDA_SUCCESS) goto fail;
        st->cuda_launches++;
    }
    return true;
fail:
    strcpy(errcode, "ERR_CUDA");
    snprintf(errbuf, errsz, "TBE_BWD_ADAGRAD launch failed: %d", r);
    return false;
}

static bool rt_recsys_interact_fwd(RtState *st, RtSlot *all_f, RtSlot *pair_i, RtSlot *pair_j, RtSlot *out,
                                   int32_t B, int32_t F, int32_t D, int32_t P,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[4] = { all_f, pair_i, pair_j, out };
    static const char *const nm[4] = { "all_f", "pair_i", "pair_j", "out" };
    RcfRsReq req = { 2, 0, B, F, D, P, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    if (rt_rs_plan_check("DLRM_INTERACT_FWD", &req, raw, nm, 4, &pl, errcode, errbuf, errsz) < 0) return false;
    CUdeviceptr p0 = all_f->dev_ptr, p1 = pair_i->dev_ptr, p2 = pair_j->dev_ptr, p3 = out->dev_ptr;
    void *params[8] = { &p0, &p1, &p2, &p3, &B, &F, &D, &P };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_interact_fwd, (unsigned int)B, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "DLRM_INTERACT_FWD failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_interact_bwd(RtState *st, RtSlot *all_f, RtSlot *dout, RtSlot *d_all_f,
                                   int32_t B, int32_t F, int32_t D, int32_t P,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[3] = { all_f, dout, d_all_f };
    static const char *const nm[3] = { "all_f", "dout", "d_all_f" };
    RcfRsReq req = { 3, 0, B, F, D, P, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    if (rt_rs_plan_check("DLRM_INTERACT_BWD", &req, raw, nm, 3, &pl, errcode, errbuf, errsz) < 0) return false;
    CUdeviceptr p0 = all_f->dev_ptr, p1 = dout->dev_ptr, p2 = d_all_f->dev_ptr;
    void *params[7] = { &p0, &p1, &p2, &B, &F, &D, &P };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_interact_bwd, (unsigned int)B, (unsigned int)F, 1u,
                                       (unsigned int)D, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "DLRM_INTERACT_BWD failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_bias_relu_fwd(RtState *st, RtSlot *x, RtSlot *bias, RtSlot *out,
                                    int32_t B, int32_t C, int32_t do_relu,
                                    char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[3] = { x, bias, out };
    static const char *const nm[3] = { "x", "bias", "out" };
    RcfRsReq req = { 4, 0, B, C, 0, 0, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    if (rt_rs_plan_check("BIAS_RELU_FWD", &req, raw, nm, 3, &pl, errcode, errbuf, errsz) < 0) return false;
    CUdeviceptr p0 = x->dev_ptr, p1 = bias->dev_ptr, p2 = out->dev_ptr;
    void *params[6] = { &p0, &p1, &p2, &B, &C, &do_relu };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_bias_relu_fwd, (unsigned int)pl.v0, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "BIAS_RELU_FWD failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_relu_bias_bwd(RtState *st, RtSlot *y, RtSlot *dy, RtSlot *dx, RtSlot *dbias,
                                    int32_t B, int32_t C, int32_t do_relu,
                                    char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[4] = { y, dy, dx, dbias };
    static const char *const nm[4] = { "y", "dy", "dx", "dbias" };
    RcfRsReq req = { 5, st->deterministic ? 1 : 0, B, C, do_relu, 0, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    if (rt_rs_plan_check("RELU_BIAS_BWD", &req, raw, nm, 4, &pl, errcode, errbuf, errsz) < 0) return false;
    int32_t use_atomic = (int32_t)pl.v2;
    if (use_atomic && st->cu.cuMemsetD32Async(dbias->dev_ptr, 0, (size_t)C, st->cu.stream) != CUDA_SUCCESS) {
        strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "RELU_BIAS_BWD zero dbias failed"); return false;
    }
    CUdeviceptr p0 = y->dev_ptr, p1 = dy->dev_ptr, p2 = dx->dev_ptr, p3 = dbias->dev_ptr;
    void *params[8] = { &p0, &p1, &p2, &p3, &B, &C, &do_relu, &use_atomic };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_relu_bias_bwd, (unsigned int)pl.v0, (unsigned int)pl.v1, 1u,
                                       32u, 8u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "RELU_BIAS_BWD failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_bce_fwd_bwd(RtState *st, RtSlot *logits, RtSlot *labels, RtSlot *dlogits, RtSlot *loss_out,
                                  int32_t B, float pos_weight, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[4] = { logits, labels, dlogits, loss_out };
    static const char *const nm[4] = { "logits", "labels", "dlogits", "loss_out" };
    RcfRsReq req = { 6, 0, B, 0, 0, 0, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    int pr = rt_rs_plan_run(&req, raw, 4, &pl);
    if (pr < 0 && pr > -100) return rt_rs_plan_err("BCE_FWD_BWD", pr, nm, 4, &pl, errcode, errbuf, errsz) >= 0;
    if (!(pos_weight >= 0.0f) || !isfinite(pos_weight)) {
        return rt_rs_fail("bad BCE_FWD_BWD args", errcode, errbuf, errsz);
    }
    if (pr <= -100) return rt_rs_plan_err("BCE_FWD_BWD", pr + 100, nm, 4, &pl, errcode, errbuf, errsz) >= 0;
    CUdeviceptr p0 = logits->dev_ptr, p1 = labels->dev_ptr, p2 = dlogits->dev_ptr, p3 = loss_out->dev_ptr;
    void *params[6] = { &p0, &p1, &p2, &p3, &B, &pos_weight };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_bce_fwd_bwd, 1u, 1u, 1u, (unsigned int)pl.v0, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "BCE_FWD_BWD failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_hinge_fwd_bwd(RtState *st, RtSlot *logits, RtSlot *labels, RtSlot *sess_ids,
                                    RtSlot *dlogits, RtSlot *loss_out, int32_t B, float inv_pairs,
                                    char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[5] = { logits, labels, sess_ids, dlogits, loss_out };
    static const char *const nm[5] = { "logits", "labels", "sess_ids", "dlogits", "loss_out" };
    if (B <= 0 || !(inv_pairs >= 0.0f) || loss_out == logits || loss_out == labels ||
        loss_out == dlogits || dlogits == logits || dlogits == labels) {
        return rt_rs_fail("bad HINGE_FWD_BWD args", errcode, errbuf, errsz);
    }
    RcfRsReq req = { 7, 0, B, 0, 0, 0, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    if (rt_rs_plan_check("HINGE_FWD_BWD", &req, raw, nm, 5, &pl, errcode, errbuf, errsz) < 0) return false;
    CUdeviceptr p0 = logits->dev_ptr, p1 = labels->dev_ptr, p2 = sess_ids->dev_ptr,
                p3 = dlogits->dev_ptr, p4 = loss_out->dev_ptr;
    void *params[7] = { &p0, &p1, &p2, &p3, &p4, &B, &inv_pairs };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_hinge_fwd_bwd, 1u, 1u, 1u, (unsigned int)pl.v0, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "HINGE_FWD_BWD failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_adam_advance(RtState *st, RtSlot *step_buf, float beta1, float beta2,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[1] = { step_buf };
    static const char *const nm[1] = { "step_buf" };
    RcfRsReq req = { 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    if (rt_rs_plan_check("ADAM_ADVANCE", &req, raw, nm, 1, &pl, errcode, errbuf, errsz) < 0) return false;
    if (!(beta1 >= 0.0f && beta1 < 1.0f && beta2 >= 0.0f && beta2 < 1.0f)) {
        return rt_rs_fail("bad ADAM_ADVANCE args", errcode, errbuf, errsz);
    }
    CUdeviceptr p0 = step_buf->dev_ptr;
    void *params[3] = { &p0, &beta1, &beta2 };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_adam_advance, 1u, 1u, 1u, 1u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "ADAM_ADVANCE failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_adam_step(RtState *st, RtSlot *param, RtSlot *grad, RtSlot *m, RtSlot *v,
                                RtSlot *step_buf, float lr, float beta1, float beta2,
                                float eps, float wd, int32_t coupled,
                                char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    if (!param) return false; /* Preserve legacy silent false so daemon emits ERR_INTERNAL fallback. */
    RtSlot *raw[5] = { param, grad, m, v, step_buf };
    static const char *const nm[5] = { "param", "grad", "m", "v", "step_buf" };
    RcfRsReq req = { 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    int pr = rt_rs_plan_run(&req, raw, 5, &pl);
    if (pr < 0 && pr > -100) return rt_rs_plan_err("ADAM_STEP", pr, nm, 5, &pl, errcode, errbuf, errsz) >= 0;
    if (!(lr >= 0.0f) || !(eps > 0.0f) || !(wd >= 0.0f) || !isfinite(lr) || !isfinite(eps) || !isfinite(wd) ||
        !(beta1 >= 0.0f && beta1 < 1.0f && beta2 >= 0.0f && beta2 < 1.0f)) {
        return rt_rs_fail("bad ADAM_STEP args", errcode, errbuf, errsz);
    }
    if (pr <= -100) return rt_rs_plan_err("ADAM_STEP", pr + 100, nm, 5, &pl, errcode, errbuf, errsz) >= 0;
    if (pr == 1) return true;
    uint64_t n = (uint64_t)param->numel;
    CUdeviceptr p0 = param->dev_ptr, p1 = grad->dev_ptr, p2 = m->dev_ptr, p3 = v->dev_ptr, p4 = step_buf->dev_ptr;
    void *params[12] = { &p0, &p1, &p2, &p3, &p4, &n, &lr, &beta1, &beta2, &eps, &wd, &coupled };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_adam_step, (unsigned int)pl.v0, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "ADAM_STEP failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_copy_slice(RtState *st, bool to_3d, RtSlot *src, RtSlot *dst,
                                 int32_t B, int32_t F, int32_t D, int32_t fidx,
                                 char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[2] = { src, dst };
    static const char *const nm[2] = { "src", "dst" };
    RcfRsReq req = { 10, to_3d ? 1 : 0, B, F, D, fidx, 0, 0, 0, 0, 0 };
    RcfRsPlan pl;
    if (rt_rs_plan_check(to_3d ? "COPY_2D_TO_3D" : "COPY_3D_TO_2D", &req, raw, nm, 2, &pl, errcode, errbuf, errsz) < 0)
        return false;
    CUdeviceptr p0 = src->dev_ptr, p1 = dst->dev_ptr;
    void *params[6] = { &p0, &p1, &B, &F, &D, &fidx };
    CUresult r = st->cu.cuLaunchKernel(to_3d ? st->cu.fn_copy_2d_to_3d : st->cu.fn_copy_3d_to_2d,
                                       (unsigned int)pl.v0, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "COPY_SLICE failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static bool rt_recsys_copy_2d_slice(RtState *st, RtSlot *src, RtSlot *dst, int32_t B, int32_t ss, int32_t so,
                                    int32_t ds, int32_t doff, int32_t w, float scale, bool scaled,
                                    char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    RtSlot *raw[2] = { src, dst };
    static const char *const nm[2] = { "src", "dst" };
    RcfRsReq req = { 11, scaled ? 1 : 0, B, ss, so, ds, doff, w, 0, 0, 0 };
    RcfRsPlan pl;
    int pr = rt_rs_plan_run(&req, raw, 2, &pl);
    if (pr < 0 && pr > -100) return rt_rs_plan_err("COPY_2D_SLICE", pr, nm, 2, &pl, errcode, errbuf, errsz) >= 0;
    if (!isfinite(scale)) return rt_rs_fail("bad COPY_2D_SLICE args", errcode, errbuf, errsz);
    if (pr <= -100) return rt_rs_plan_err("COPY_2D_SLICE", pr + 100, nm, 2, &pl, errcode, errbuf, errsz) >= 0;
    CUdeviceptr p0 = src->dev_ptr, p1 = dst->dev_ptr;
    void *params[9] = { &p0, &p1, &B, &ss, &so, &ds, &doff, &w, &scale };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_copy_2d_slice, (unsigned int)pl.v0, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { strcpy(errcode, "ERR_CUDA"); snprintf(errbuf, errsz, "COPY_2D_SLICE failed: %d", r); return false; }
    st->cuda_launches++;
    return true;
}

static RtSlot *rt_ext_slot(RtState *st, const char *tok) {
    uint64_t h = 0;
    return rt_parse_u64(tok, &h) ? rt_lookup_handle(st, h) : NULL;
}

static bool rt_ext_parse_f32(const char *s, float *out) {
    if (!s || !*s) return false;
    char *end = NULL;
    double v = strtod(s, &end);
    if (!end || *end != '\0') return false;
    *out = (float)v;
    return true;
}

static int rt_cuda_ext_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                char *payload, size_t payload_sz,
                                char *errcode, char *errbuf, size_t errsz) {
    payload[0] = '\0';
    int64_t vid = verb ? rcf_as_recsys_verb((const uint8_t *)verb, (int64_t)strlen(verb), (int64_t)ntoks) : 0;
    if (vid == 0) return 0;
    if (vid < 0) {
        static const char *const perr[22] = {
            NULL, "CGRAPH_BEGIN takes 0 or 1 args", "CGRAPH_END takes no args",
            "CGRAPH_RUN expects gid [sync] [repeat]", "CGRAPH_RUN expects gid [sync] [repeat]", NULL, NULL,
            "GEMM_INTO expects A B C M N K ta tb", "BMM_INTO expects A B C B M N K ta tb",
            "TBE_FWD expects 11 args", "TBE_BWD_ADAGRAD expects 22 args"
        };
        int64_t pid = -1000 - vid;
        strcpy(errcode, "ERR_PARSE");
        if (pid >= 1 && pid <= 10 && perr[pid]) snprintf(errbuf, errsz, "%s", perr[pid]);
        return -1;
    }
    switch (vid) {
    case 1: {
        int pg_id = -1;
        if (ntoks == 4 && (!rt_parse_int(toks[3], &pg_id) || pg_id < 0)) {
            strcpy(errcode, "ERR_PARSE"); snprintf(errbuf, errsz, "CGRAPH_BEGIN expects optional pg_id"); return -1;
        }
        return rt_cgraph_begin_decl(st, pg_id, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 2: {
        int gid = rt_cgraph_end(st, errcode, errbuf, errsz);
        if (gid < 0) return -1;
        snprintf(payload, payload_sz, "%d", gid);
        return 1;
    }
    case 3:
    case 4: {
        int gid = 0, do_sync = 1, repeat = 1;
        if (!rt_parse_int(toks[3], &gid)) {
            strcpy(errcode, "ERR_PARSE"); snprintf(errbuf, errsz, "CGRAPH_RUN expects gid [sync] [repeat]"); return -1;
        }
        if (ntoks >= 5 && (!rt_parse_int(toks[4], &do_sync) || (do_sync != 0 && do_sync != 1))) {
            strcpy(errcode, "ERR_PARSE"); snprintf(errbuf, errsz, "CGRAPH_RUN sync must be 0 or 1"); return -1;
        }
        if (ntoks >= 6 && !rt_parse_int(toks[5], &repeat)) { strcpy(errcode, "ERR_PARSE"); return -1; }
        /* Enforce P2P/DMA poison & stream-order fences across graph replay so captured kernels see clean state. */
        if (!rt_p2p_ar_check_poison(st, errcode, errbuf, errsz) ||
            !rt_dma_cap_check_poison(st, -1, errcode, errbuf, errsz) ||
            !rt_p2p_ar_order_before_graph(st, st->cu.stream, errcode, errbuf, errsz) ||
            !rt_cgraph_run(st, gid, do_sync != 0, repeat, vid == 3, errcode, errbuf, errsz)) return -1;
        if (do_sync != 0) rt_p2p_ar_on_stream_sync(st->cu.stream);
        if (!rt_dma_cap_check_poison(st, -1, errcode, errbuf, errsz)) return -1;
        return rt_p2p_ar_check_poison(st, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 5: {
        int gid = 0;
        if (!rt_parse_int(toks[3], &gid)) { strcpy(errcode, "ERR_PARSE"); return -1; }
        return rt_cgraph_free(st, gid, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 6:
        return rt_cuda_copy_into(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]), errcode, errbuf, errsz) ? 1 : -1;
    case 7:
    case 8: {
        bool is_bmm = (vid == 8);
        int64_t B = 1, M = 0, N = 0, K = 0, ta = 0, tb = 0;
        int off = is_bmm ? 7 : 6;
        if ((is_bmm && !rt_parse_i64(toks[6], &B)) ||
            !rt_parse_i64(toks[off], &M) || !rt_parse_i64(toks[off + 1], &N) || !rt_parse_i64(toks[off + 2], &K) ||
            !rt_parse_i64(toks[off + 3], &ta) || !rt_parse_i64(toks[off + 4], &tb)) {
            strcpy(errcode, "ERR_PARSE");
            snprintf(errbuf, errsz, is_bmm ? "BMM_INTO expects A B C B M N K ta tb" : "GEMM_INTO expects A B C M N K ta tb");
            return -1;
        }
        RtSlot *raw[3] = { rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]), rt_ext_slot(st, toks[5]) };
        RcfSlot sl[3];
        rt_rs_pack_slots(sl, raw, 3);
        RcfRsReq req = { 12, 0, B, M, N, K, 0, 0, 0, 0, 0 };
        RcfRsPlan pl;
        if (rcf_as_recsys_plan((const uint8_t *)&req, (int64_t)sizeof(req), (const uint8_t *)sl,
                               (int64_t)sizeof(sl), (uint8_t *)&pl, (int64_t)sizeof(pl)) < 0) {
            strcpy(errcode, "ERR_INVALID_ARG");
            snprintf(errbuf, errsz, is_bmm ? "BMM output aliases input" : "GEMM output aliases input");
            return -1;
        }
        bool ok = is_bmm ? rt_cublas_bmm(st, raw[0], raw[1], raw[2], B, M, N, K, ta != 0, tb != 0, errbuf, errsz)
                         : rt_cublas_gemm(st, raw[0], raw[1], raw[2], M, N, K, ta != 0, tb != 0, errbuf, errsz);
        if (!ok) { strcpy(errcode, "ERR_CUDA"); return -1; }
        return 1;
    }
    case 9: {
        int B = 0, T = 0, D = 0, out_F = 0, out_f_off = 0, mode_mean = 0;
        if (!rt_parse_int(toks[8], &B) || !rt_parse_int(toks[9], &T) || !rt_parse_int(toks[10], &D) ||
            !rt_parse_int(toks[11], &out_F) || !rt_parse_int(toks[12], &out_f_off) || !rt_parse_int(toks[13], &mode_mean)) {
            strcpy(errcode, "ERR_PARSE"); snprintf(errbuf, errsz, "TBE_FWD expects 11 args"); return -1;
        }
        return rt_recsys_tbe_fwd(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]), rt_ext_slot(st, toks[5]),
                                 rt_ext_slot(st, toks[6]), rt_ext_slot(st, toks[7]),
                                 B, T, D, out_F, out_f_off, mode_mean, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 10: {
        int B = 0, T = 0, D = 0, out_F = 0, out_f_off = 0, mode_mean = 0, ht_cap = 0, max_active = 0;
        float lr = 0.0f, eps = 0.0f;
        if (!rt_parse_int(toks[15], &B) || !rt_parse_int(toks[16], &T) || !rt_parse_int(toks[17], &D) ||
            !rt_parse_int(toks[18], &out_F) || !rt_parse_int(toks[19], &out_f_off) || !rt_parse_int(toks[20], &mode_mean) ||
            !rt_parse_int(toks[21], &ht_cap) || !rt_parse_int(toks[22], &max_active) ||
            !rt_ext_parse_f32(toks[23], &lr) || !rt_ext_parse_f32(toks[24], &eps)) {
            strcpy(errcode, "ERR_PARSE"); snprintf(errbuf, errsz, "TBE_BWD_ADAGRAD expects 22 args"); return -1;
        }
        return rt_recsys_tbe_bwd_adagrad(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]), rt_ext_slot(st, toks[5]),
                                         rt_ext_slot(st, toks[6]), rt_ext_slot(st, toks[7]), rt_ext_slot(st, toks[8]),
                                         rt_ext_slot(st, toks[9]), rt_ext_slot(st, toks[10]), rt_ext_slot(st, toks[11]),
                                         rt_ext_slot(st, toks[12]), rt_ext_slot(st, toks[13]), rt_ext_slot(st, toks[14]),
                                         B, T, D, out_F, out_f_off, mode_mean, ht_cap, max_active, lr, eps,
                                         errcode, errbuf, errsz) ? 1 : -1;
    }
    case 11: {
        int B = 0, F = 0, D = 0, P = 0;
        if (!rt_parse_int(toks[7], &B) || !rt_parse_int(toks[8], &F) || !rt_parse_int(toks[9], &D) || !rt_parse_int(toks[10], &P)) {
            strcpy(errcode, "ERR_PARSE"); return -1;
        }
        return rt_recsys_interact_fwd(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]),
                                      rt_ext_slot(st, toks[5]), rt_ext_slot(st, toks[6]),
                                      B, F, D, P, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 12: {
        int B = 0, F = 0, D = 0, P = 0;
        if (!rt_parse_int(toks[6], &B) || !rt_parse_int(toks[7], &F) || !rt_parse_int(toks[8], &D) || !rt_parse_int(toks[9], &P)) {
            strcpy(errcode, "ERR_PARSE"); return -1;
        }
        return rt_recsys_interact_bwd(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]),
                                      rt_ext_slot(st, toks[5]), B, F, D, P, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 13: {
        int B = 0, C = 0, do_relu = 1;
        if (!rt_parse_int(toks[6], &B) || !rt_parse_int(toks[7], &C) || !rt_parse_int(toks[8], &do_relu)) {
            strcpy(errcode, "ERR_PARSE"); return -1;
        }
        return rt_recsys_bias_relu_fwd(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]),
                                       rt_ext_slot(st, toks[5]), B, C, do_relu, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 14: {
        int B = 0, C = 0, do_relu = 1;
        if (!rt_parse_int(toks[7], &B) || !rt_parse_int(toks[8], &C) || !rt_parse_int(toks[9], &do_relu)) {
            strcpy(errcode, "ERR_PARSE"); return -1;
        }
        return rt_recsys_relu_bias_bwd(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]),
                                       rt_ext_slot(st, toks[5]), rt_ext_slot(st, toks[6]),
                                       B, C, do_relu, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 15: {
        int B = 0; float pw = 1.0f;
        if (!rt_parse_int(toks[7], &B) || !rt_ext_parse_f32(toks[8], &pw)) { strcpy(errcode, "ERR_PARSE"); return -1; }
        return rt_recsys_bce_fwd_bwd(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]),
                                     rt_ext_slot(st, toks[5]), rt_ext_slot(st, toks[6]),
                                     B, pw, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 16: {
        int B = 0; float inv_p = 1.0f;
        if (!rt_parse_int(toks[8], &B) || !rt_ext_parse_f32(toks[9], &inv_p)) { strcpy(errcode, "ERR_PARSE"); return -1; }
        return rt_recsys_hinge_fwd_bwd(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]), rt_ext_slot(st, toks[5]),
                                       rt_ext_slot(st, toks[6]), rt_ext_slot(st, toks[7]),
                                       B, inv_p, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 17: {
        float b1 = 0.9f, b2 = 0.999f;
        if (!rt_ext_parse_f32(toks[4], &b1) || !rt_ext_parse_f32(toks[5], &b2)) { strcpy(errcode, "ERR_PARSE"); return -1; }
        return rt_recsys_adam_advance(st, rt_ext_slot(st, toks[3]), b1, b2, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 18: {
        float lr = 0.0f, b1 = 0.0f, b2 = 0.0f, eps = 0.0f, wd = 0.0f; int coupled = 0;
        if (!rt_ext_parse_f32(toks[8], &lr) || !rt_ext_parse_f32(toks[9], &b1) || !rt_ext_parse_f32(toks[10], &b2) ||
            !rt_ext_parse_f32(toks[11], &eps) || !rt_ext_parse_f32(toks[12], &wd) || !rt_parse_int(toks[13], &coupled)) {
            strcpy(errcode, "ERR_PARSE"); return -1;
        }
        return rt_recsys_adam_step(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]), rt_ext_slot(st, toks[5]),
                                   rt_ext_slot(st, toks[6]), rt_ext_slot(st, toks[7]),
                                   lr, b1, b2, eps, wd, coupled, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 19:
    case 20: {
        int B = 0, F = 0, D = 0, fidx = 0;
        if (!rt_parse_int(toks[5], &B) || !rt_parse_int(toks[6], &F) || !rt_parse_int(toks[7], &D) || !rt_parse_int(toks[8], &fidx)) {
            strcpy(errcode, "ERR_PARSE"); return -1;
        }
        return rt_recsys_copy_slice(st, vid == 19, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]),
                                    B, F, D, fidx, errcode, errbuf, errsz) ? 1 : -1;
    }
    case 21: {
        int B = 0, ss = 0, so = 0, ds = 0, doff = 0, w = 0; float scale = 1.0f;
        if (!rt_parse_int(toks[5], &B) || !rt_parse_int(toks[6], &ss) || !rt_parse_int(toks[7], &so) ||
            !rt_parse_int(toks[8], &ds) || !rt_parse_int(toks[9], &doff) || !rt_parse_int(toks[10], &w) ||
            (ntoks == 12 && (!rt_ext_parse_f32(toks[11], &scale) || !isfinite(scale)))) {
            strcpy(errcode, "ERR_PARSE"); return -1;
        }
        return rt_recsys_copy_2d_slice(st, rt_ext_slot(st, toks[3]), rt_ext_slot(st, toks[4]),
                                       B, ss, so, ds, doff, w, scale, ntoks == 12, errcode, errbuf, errsz) ? 1 : -1;
    }
    default: return 0;
    }
}

static int rt_cuda_ext_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                    char *payload, size_t payload_sz,
                                    char *errcode, char *errbuf, size_t errsz) {
    int result = rt_cuda_ext_dispatch(st, verb, toks, ntoks, payload, payload_sz, errcode, errbuf, errsz);
    /* A capture can contain a prefix of a failed multi-node op. Never publish it. */
    if (result < 0 && st->cu.is_capturing && strncmp(verb, "CGRAPH_", 7) != 0) rt_cgraph_mark_failed(st);
    return result;
}

#endif /* ALIEN_ML_RT_CUDA_RECSYS_H */
