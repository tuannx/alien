#ifndef ALIEN_ML_RT_CUDA_LLAMA3_PP_H
#define ALIEN_ML_RT_CUDA_LLAMA3_PP_H

/* rt_cuda_llama3_pp.h -- W7 R2 pipeline-parallel (layer-split) prefill twin of the TP Llama-3 engine (INIT option pp,
 * with spec=R, graph mode 0; rt_cuda_llama3_tp4.h includes this header after the W5 / W7 helpers).
 *
 * Why. Every TP all-reduce on a PCIe-only box crosses host memory, and a TP prefill moves 2 x layers x R x dim bf16
 * through it per R-token chunk (70B: ~1 ms of host traffic per token at TP = 4 whatever the chunking). A layer split
 * moves only the hidden state at W - 1 stage boundaries. So on a group of W ranks, rank s also holds FULL-width weights
 * for layers [s L / W, (s + 1) L / W) and runs them on R-row chunks of one prompt; the stages form a pipeline
 * (stage s computes chunk c while stage s + 1 computes chunk c - 1) whose only traffic is one [R, dim] x 2 NCCL
 * send / recv per chunk and boundary. At the end every stage hands the KV heads of its layers to the TP decode ranks in
 * one grouped NCCL all-to-all, written straight into the parked TP engine's paged pools (LLAMA3_PP_FILL), and the TP
 * engine resumes decode (LLAMA3_RESUME) exactly like after the share twin's prefill.
 *
 * Bit-exact with the TP engine. The stage reproduces the TP twin's arithmetic element by element:
 *  - column-parallel GEMMs (fused q|k|v, fused gate|up, LM head) run full width with the split-K factor the TP twin
 *    plans for its shard shape (rt_l3pp_plan): each output element's K reduction depends only on K and the split;
 *  - row-parallel GEMMs (o_proj, down_proj) are loaded as the W TP shards (K / W columns each) and run as W GEMMs
 *    into bf16 partials, then l3pp_rank_sum adds them exactly like the host one- / two-shot all-reduce (f32 from rank
 *    0's value, add.rn.f32 in rank order, one bf16 rounding);
 *  - the paged attention takes the TP twin's split-KV partition size (the B = 1 plan at H / W heads) and works per head;
 *    RMSNorm, RoPE, SwiGLU and the embedding are per row or per element.
 * So PP prefill + RESUME emits the same tokens and logits as the TP twin and the token-by-token TP engine
 * (m11_llama3_pp_prefill_test). Knobs that would change the TP plan (ALIEN_ML_LLAMA3_L3_SPLITS, ALIEN_ML_LLAMA3_GEMM)
 * are refused.
 *
 * Memory: full-width weights of L / W layers (70B W4: ~8.8 GB per rank at W = 4, ~4.4 GB at W = 8) plus the full
 * embedding and head, full-head KV of its layers, and the all-to-all send staging. */

/* Pure-Alien PTX emitted into build-time overlay rt_cuda_llama3_pp_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_llama3_pp.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_llama3_pp_ptx.h"
#endif

#define RT_L3PP_OP_FILL 74 /* LLAMA3_PP_FILL preflight record */

#ifndef ALIEN_ML_HAVE_DIST_LLM_LEAVES
#error "rt_cuda_llama3_pp.h requires -DALIEN_ML_HAVE_DIST_LLM_LEAVES"
#endif

typedef struct { int64_t sq, skv, sqkv, sf, sgu, so, sd, sh, ws, sem, part_b, sh_b, rec_b, st_b; } DllmL3ppPlanOut;
#define PO(f, o) (offsetof(DllmL3ppPlanOut, f) == (o))
_Static_assert(LLAMA3_MAX_WORLD == 8 && L3T_KV_BF16 == 0 && RT_PA_BLOCK == 16 && DT_I32 == 2 &&
               sizeof(DllmL3ppPlanOut) == 112 && PO(sq, 0) && PO(skv, 8) && PO(sqkv, 16) && PO(sf, 24) &&
               PO(sgu, 32) && PO(so, 40) && PO(sd, 48) && PO(sh, 56) && PO(ws, 64) && PO(sem, 72) &&
               PO(part_b, 80) && PO(sh_b, 88) && PO(rec_b, 96) && PO(st_b, 104), "l3pp ABI pin");
#undef PO

extern int64_t dllm_as_l3pp_setup_validate(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t dllm_as_l3pp_plan(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t dllm_as_l3pp_lender_check(const uint8_t *, int64_t);
extern int64_t dllm_as_l3pp_fill_validate(const uint8_t *, int64_t, uint8_t *, int64_t);
extern int64_t dllm_as_l3pp_build_records(const uint8_t *, int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t dllm_as_l3pp_handoff_geom(int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t dllm_as_l3pp_rowpar_geom(int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);

/* One stage layer's row-parallel matrices as the W TP shards. */
typedef struct {
    RtLlama3Matrix o[LLAMA3_MAX_WORLD], down[LLAMA3_MAX_WORLD];
} RtL3ppRowPar;

typedef struct RtL3pp {
    int W, stage, per;          /* TP group size = stage count, this rank's stage, layers per stage */
    RtL3ppRowPar *rp;           /* [per] */
    CUdeviceptr part, shard_in; /* [W][R][dim] bf16 partials; [R][max(dim, ffn) / W] compact shard input */
    CUdeviceptr recs;           /* f32 metadata records [capacity / R][R + 1] */
    CUdeviceptr staging;        /* hand-off send staging [W - 1][per][2][blocks][kv / W][16][dh] bf16 */
    CUdeviceptr rstaging;       /* hand-off receive staging, same layout per source rank */
    size_t staging_bytes;
    CUevent ev[3];              /* fill start, pipeline end, hand-off end */
    CUmodule mod;               /* RT_L3PP_PTX in this engine's context */
    CUfunction sum;             /* l3pp_rank_sum */
    double pipe_ms, handoff_ms;
} RtL3pp;

/* Loads the rank-sum kernel into the engine's own context (per engine, unloaded at close: no module or session
 * pointer is cached across sessions). */
static bool rt_l3pp_module(RtLlama3Call c, RtL3pp *p) {
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    (void)p;
    return rt_llama3_error(c, "ERR_UNSUPPORTED", "Llama-3 pp built without generated PTX overlay");
#else
    CudaApi *cu = &c.st->cu;
    if (!cu->cuModuleLoadDataEx || cu->cuModuleLoadDataEx(&p->mod, RT_L3PP_PTX, 0, NULL, NULL) != CUDA_SUCCESS || !p->mod) {
        p->mod = NULL;
        return rt_llama3_error(c, "ERR_UNSUPPORTED", "Llama-3 pp rank-sum module failed to load");
    }
    if (cu->cuModuleGetFunction(&p->sum, p->mod, "l3pp_rank_sum") != CUDA_SUCCESS)
        return rt_llama3_error(c, "ERR_UNSUPPORTED", "Llama-3 pp rank-sum kernel missing");
    return true;
#endif
}

/* Re-plans stage matrices with TP twin split-K factors and allocates L3 workspace and PP staging buffers. */
static bool rt_l3pp_plan(RtLlama3Call c, RtLlama3Model *m) {
    RtL3pp *p = m->pp;
    const RtLlama3Shape *s = &m->shape;
    int64_t fl = (m->use_l3 ? 1 : 0) | (m->fuse_qkv ? 2 : 0) | (m->fuse_gu ? 4 : 0) |
                 (rt_llama3_env_off("ALIEN_ML_LLAMA3_FUSE") ? 8 : 0);
    int64_t sms = (int64_t)rt_pa_query_sms(c.st), hn = (int64_t)m->head.n;
    int64_t preq[14] = {p->W, p->per, m->batch, m->capacity, m->spec, m->blocks, s->dim, s->kv, s->dh, s->ffn, s->vocab, sms, fl, hn};
    DllmL3ppPlanOut po = {0};
    _Static_assert(sizeof(preq) == 112, "DllmL3ppPlanReq");
    int64_t prc = dllm_as_l3pp_plan((const uint8_t *)preq, sizeof(preq), (uint8_t *)&po, sizeof(po));
    if (prc == -1)
        return rt_llama3_error(c, "ERR_UNSUPPORTED", "Llama-3 pp needs the L3 kernels and the TP engine's fusions");
    if (prc != 0) return rt_llama3_error(c, "ERR_INVALID_ARG", "Llama-3 pp plan bounds/overflow");
    m->head.l3_splits = (uint32_t)po.sh;
    for (int i = 0; i < p->per; i++) {
        RtLlama3Layer *l = &m->layer[i];
        if (m->fuse_qkv) l->qkv.l3_splits = (uint32_t)po.sqkv;
        else {
            l->weight[L3_Q].l3_splits = (uint32_t)po.sq;
            l->weight[L3_K].l3_splits = (uint32_t)po.skv;
            l->weight[L3_V].l3_splits = (uint32_t)po.skv;
        }
        if (m->fuse_gu) l->gu.l3_splits = (uint32_t)po.sgu;
        else {
            l->weight[L3_GATE].l3_splits = (uint32_t)po.sf;
            l->weight[L3_UP].l3_splits = (uint32_t)po.sf;
        }
        for (int r = 0; r < p->W; r++) {
            p->rp[i].o[r].l3_splits = (uint32_t)po.so;
            p->rp[i].down[r].l3_splits = (uint32_t)po.sd;
        }
    }
    rt_llama3_free(c.st, m->l3_ws);
    rt_llama3_free(c.st, m->l3_sem);
    m->l3_ws = m->l3_sem = 0;
    snprintf(m->gemm_name, sizeof(m->gemm_name), "pp%d/%d:qkv%u,gu%u,o%u,d%u,h%u|bi", p->stage, p->W,
             (unsigned)po.sqkv, (unsigned)po.sgu, (unsigned)po.so, (unsigned)po.sd, (unsigned)po.sh);
    if (po.ws && (!rt_llama3_alloc(c, &m->l3_ws, (size_t)po.ws * 4u) ||
                  !rt_llama3_alloc(c, &m->l3_sem, (size_t)po.sem * 4u) ||
                  !rt_llama3_cuda(c, c.st->cu.cuMemsetD32Async(m->l3_sem, 0, (size_t)po.sem, c.st->cu.stream),
                                  "L3 semaphore reset")))
        return false;
    p->staging_bytes = (size_t)po.st_b;
    if (!rt_l3pp_module(c, p)) return false;
    CUdeviceptr *ptrs[5] = { &p->part, &p->shard_in, &p->recs, &p->staging, &p->rstaging };
    size_t szs[5] = { (size_t)po.part_b, (size_t)po.sh_b, (size_t)po.rec_b, p->staging_bytes, p->staging_bytes };
    for (int b = 0; b < 5; b++) if (!rt_llama3_alloc(c, ptrs[b], szs[b])) return false;
    for (int e = 0; e < 3; e++) if (!rt_llama3_cuda(c, c.st->cu.cuEventCreate(&p->ev[e], 0), "pp event")) return false;
    return true;
}

/* INIT (option pp): validates preconditions and turns m into stage `rank` of a W-stage pipeline at full width. */
static bool rt_l3pp_setup(RtLlama3Call c, RtLlama3Model *m, const RtDistGroup *pg, int graphs) {
    if (!m->pp_req) return true;
    const char *sp = getenv("ALIEN_ML_LLAMA3_L3_SPLITS"), *gm = getenv("ALIEN_ML_LLAMA3_GEMM");
    int64_t req[11] = { m->spec, m->shared ? 1 : 0, graphs, m->micro ? 1 : 0, m->local_am ? 1 : 0, m->kv_dtype,
                        m->shape.layers, pg->world_size, pg->rank, (sp && *sp) ? 1 : 0, (gm && *gm) ? 1 : 0 };
    int64_t so[2] = {0, 0};
    _Static_assert(sizeof(req) == 88 && sizeof(so) == 16, "DllmL3ppSetupReq");
    if (dllm_as_l3pp_setup_validate((const uint8_t *)req, sizeof(req), (uint8_t *)so, sizeof(so)) != 0)
        return rt_llama3_error(c, "ERR_INVALID_ARG", "Llama-3 pp needs spec=R, graph mode 0, bf16 KV, layers % W == 0, "
                                                     "no share / mb / am and no L3_SPLITS / GEMM overrides");
    RtL3pp *p = calloc(1, sizeof(*p));
    if (p) p->rp = calloc((size_t)so[0], sizeof(*p->rp));
    if (!p || !p->rp) {
        free(p);
        return rt_llama3_error(c, "ERR_OOM", "cannot allocate the pipeline state");
    }
    p->W = pg->world_size;
    p->stage = pg->rank;
    p->per = (int)so[0];
    m->pp = p;
    m->layer0 = (int)so[1];
    m->pp_world = p->W;
    m->shape.layers = p->per;
    m->world = 1;
    m->rank = 0;
    return true;
}

/* Loads matrix w (L3_O or L3_DOWN) of stage layer i as the W TP shards (HF checkpoint: same columns, same RTN groups
 * as the TP engine's shards). */
static bool rt_l3pp_hf_rowpar(RtLlama3Call c, RtLlama3Model *m, RtStState *s, const RtStFile *f, const char *name, int i,
                              int w, CUdeviceptr raw_dev, size_t raw_bytes, CUdeviceptr codes_dev, CUdeviceptr err_dev) {
    RtL3pp *p = m->pp;
    int k = (w == L3_O ? m->shape.dim : m->shape.ffn) / p->W;
    bool ok = true;
    for (int r = 0; r < p->W && ok; r++) {
        m->rank = r;
        m->world = p->W;
        ok = rt_llama3_hf_matrix(c, m, s, f, name, w == L3_O ? &p->rp[i].o[r] : &p->rp[i].down[r], m->shape.dim, k,
                                 false, false, 0, raw_dev, raw_bytes, codes_dev, err_dev);
        m->rank = 0;
        m->world = 1;
    }
    return ok;
}

/* Fixture form of rt_l3pp_hf_rowpar: the deterministic generator windows of the TP shards. */
static bool rt_l3pp_fixture_rowpar(RtLlama3Call c, RtLlama3Model *m, int i, int w, float scale, CUdeviceptr tmp, int fd,
                                   uint8_t *io) {
    RtL3pp *p = m->pp;
    int k = (w == L3_O ? m->shape.dim : m->shape.ffn) / p->W;
    bool ok = true;
    for (int r = 0; r < p->W && ok; r++)
        ok = rt_llama3_matrix(c, m, w == L3_O ? &p->rp[i].o[r] : &p->rp[i].down[r], m->shape.dim, k, 0,
                              (unsigned)(r * k), (uint32_t)(1000 + 7 * (m->layer0 + i) + w), scale, false, tmp, fd, io);
    return ok;
}

/* One device-to-device pitched copy of `height` rows of `width` bytes. */
static bool rt_l3pp_copy2d(RtLlama3Call c, CUdeviceptr dst, size_t dpitch, CUdeviceptr src, size_t spitch, size_t width,
                           size_t height, const char *tag) {
    RtFxMemcpy2D cp = { .srcMemoryType = RT_FX_MEM_DEVICE, .srcDevice = src, .srcPitch = spitch,
                        .dstMemoryType = RT_FX_MEM_DEVICE, .dstDevice = dst, .dstPitch = dpitch,
                        .WidthInBytes = width, .Height = height };
    return rt_llama3_cuda(c, g_fx.cuMemcpy2DAsync(&cp, c.st->cu.stream), tag);
}

/* Row-parallel linear of stage layer i (o_proj or down_proj): W shard GEMMs into bf16 partials, then rank-order sum. */
static bool rt_l3pp_rowpar(RtLlama3Call c, RtLlama3Model *m, int i, int w, CUdeviceptr x, CUdeviceptr out) {
    RtL3pp *p = m->pp;
    RtState *st = c.st;
    int64_t g[8] = {0};
    _Static_assert(sizeof(g) == 64, "DllmL3ppRowparGeom");
    if (dllm_as_l3pp_rowpar_geom(m->batch, m->shape.dim, m->shape.ffn, p->W, w == L3_O ? 1 : 0, (uint8_t *)g, sizeof(g)) != 0)
        return rt_llama3_error(c, "ERR_INVALID_ARG", "Llama-3 pp rowpar geometry invalid");
    rt_fx_init_syms(st);
    if (!g_fx.cuMemcpy2DAsync || !p->sum)
        return rt_llama3_error(c, "ERR_UNSUPPORTED", "Llama-3 pp needs cuMemcpy2DAsync and the rank-sum kernel");
    for (int r = 0; r < p->W; r++) {
        const RtLlama3Matrix *mat = w == L3_O ? &p->rp[i].o[r] : &p->rp[i].down[r];
        if (!rt_l3pp_copy2d(c, p->shard_in, (size_t)g[3], x + (CUdeviceptr)((size_t)r * (size_t)g[4]),
                            (size_t)g[2], (size_t)g[4], (size_t)m->batch, "pp shard input") ||
            !rt_llama3_linear(c, m, mat, p->shard_in, p->part + (CUdeviceptr)((size_t)r * (size_t)g[5])))
            return false;
    }
    CUdeviceptr part = p->part;
    uint32_t units = (uint32_t)g[6], W = (uint32_t)p->W;
    void *a[] = {&part, &out, &units, &W};
    return rt_llama3_cuda(c, st->cu.cuLaunchKernel(p->sum, (unsigned)g[7], 1, 1, 256, 1, 1, 0, st->cu.stream, a, NULL),
                          "pp rank sum");
}

/* Frees the pipeline state (the stream is idle). */
static void rt_l3pp_close(RtState *st, RtLlama3Model *m) {
    RtL3pp *p = m->pp;
    if (!p) return;
    bool cap_blocked = st && (st->cu.is_capturing || st->cu.capture_stuck);
    bool cu_ok = st && st->cu.loaded && !st->poisoned && !cap_blocked;
    for (int i = 0; p->rp && i < p->per; i++)
        for (int r = 0; r < p->W; r++) {
            rt_llama3_free_matrix(st, &p->rp[i].o[r]);
            rt_llama3_free_matrix(st, &p->rp[i].down[r]);
        }
    CUdeviceptr bufs[] = {p->part, p->shard_in, p->recs, p->staging, p->rstaging};
    for (size_t b = 0; b < sizeof(bufs) / sizeof(bufs[0]); b++) rt_llama3_free(st, bufs[b]);
    for (int e = 0; e < 3; e++) {
        if (!p->ev[e]) continue;
        if (cu_ok && st->cu.cuEventDestroy_v2) (void)st->cu.cuEventDestroy_v2(p->ev[e]);
        else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)p->ev[e]);
    }
    if (p->mod) {
        if (cu_ok && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(p->mod);
        else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)p->mod);
    }
    free(p->rp);
    free(p);
    m->pp = NULL;
}

static bool rt_l3pp_xfer_pair(RtState *st, RtDistGroup *pg, bool send, int peer, CUdeviceptr a, CUdeviceptr b, size_t n) {
    bool ok = g_nccl_p2p.ncclGroupStart() == ncclSuccess;
    if (send) ok = ok && g_nccl_p2p.ncclSend((const void *)(uintptr_t)a, n, ncclBfloat16, peer, pg->nccl_comm, st->cu.stream) == ncclSuccess &&
                   g_nccl_p2p.ncclSend((const void *)(uintptr_t)b, n, ncclBfloat16, peer, pg->nccl_comm, st->cu.stream) == ncclSuccess;
    else ok = ok && g_nccl_p2p.ncclRecv((void *)(uintptr_t)a, n, ncclBfloat16, peer, pg->nccl_comm, st->cu.stream) == ncclSuccess &&
              g_nccl_p2p.ncclRecv((void *)(uintptr_t)b, n, ncclBfloat16, peer, pg->nccl_comm, st->cu.stream) == ncclSuccess;
    return g_nccl_p2p.ncclGroupEnd() == ncclSuccess && ok;
}

/* One stage's work on chunk ch: unpack metadata, embed or recv residual pair, run layers, send or head+argmax. */
static bool rt_l3pp_chunk(RtLlama3Call c, RtLlama3Model *m, RtDistGroup *pg, int ch, int last_ch) {
    RtL3pp *p = m->pp;
    RtState *st = c.st;
    size_t width = (size_t)m->batch * (size_t)m->shape.dim;
    CUdeviceptr rec = p->recs + (CUdeviceptr)((size_t)ch * (size_t)(m->spec + 1) * 4u);
    if (!rt_llama3_spec_unpack(st, &m->kernels, rec, m->tokens.dev_ptr, m->pos, m->lengths.dev_ptr, m->slots.dev_ptr,
                               (unsigned)m->spec, (unsigned)m->blocks * RT_PA_BLOCK, (unsigned)m->shape.vocab,
                               c.code, c.message, c.capacity))
        return false;
    bool ok = p->stage == 0
                  ? rt_llama3_embed(st, &m->kernels, m->x, m->embed.words, m->embed.scales, m->tokens.dev_ptr,
                                    (unsigned)m->batch, (unsigned)m->shape.dim, (unsigned)m->shape.vocab, 0u,
                                    c.code, c.message, c.capacity)
                  : (rt_l3pp_xfer_pair(st, pg, false, p->stage - 1, m->resid, m->down, width) ||
                     rt_llama3_error(c, "ERR_DIST_NCCL", "Llama-3 pp stage receive failed"));
    for (int i = 0; ok && i < p->per; i++)
        ok = rt_llama3_compute(c, m, i, L3_ATTN) && rt_llama3_compute(c, m, i, L3_FFN);
    if (!ok) return false;
    if (p->stage < p->W - 1)
        return rt_l3pp_xfer_pair(st, pg, true, p->stage + 1, m->resid, m->down, width) ||
               rt_llama3_error(c, "ERR_DIST_NCCL", "Llama-3 pp stage send failed");
    if (ch != last_ch) return true;
    RtSlot *logits = rt_lookup_handle(st, m->logits_handle);
    if (!logits) return rt_llama3_error(c, "ERR_INTERNAL", "Llama-3 logits buffer missing");
    return rt_llama3_norm(c, m, m->resid, m->down, m->final_norm, 0) &&
           rt_llama3_linear(c, m, &m->head, m->normed, logits->dev_ptr) &&
           rt_sampling_argmax(st, logits, &m->spec_out, m->batch, m->shape.vocab, c.code, c.message, c.capacity);
}

/* Returns the parked TP decode engine whose KV pools receive the hand-off, or NULL with error set. */
static const RtLlama3Model *rt_l3pp_lender(RtLlama3Call c, const RtLlama3Model *m, int n) {
    const RtLlama3Model *L = c.st->llama3_aux;
    const RtL3pp *p = m->pp;
    bool ok = false;
    if (L) {
        const RtLlama3Shape *ls = &L->shape, *ms = &m->shape;
        int64_t lfl = (L->pp ? 1 : 0) | (L->spec ? 2 : 0) | (L->shared ? 4 : 0);
        int64_t fhe = (L->fixture == m->fixture && L->hf_ckpt == m->hf_ckpt) ? 1 : 0;
        int64_t req[20] = { 1, lfl, L->pg_id, m->pg_id, L->world, p->W, L->rank, p->stage, ls->layers, p->per,
                            ls->dim, ms->dim, ls->kv, ms->kv, ls->dh, ms->dh, L->kv_dtype, L->capacity, n, fhe };
        _Static_assert(sizeof(req) == 160, "DllmL3ppLenderReq");
        ok = dllm_as_l3pp_lender_check((const uint8_t *)req, sizeof(req)) == 1;
    }
    if (!ok) {
        rt_llama3_error(c, "ERR_INVALID_ARG", "Llama-3 pp needs the parked TP decode engine of this group (bf16 KV, capacity >= the prompt)");
        return NULL;
    }
    return L;
}

/* KV hand-off: pack per-rank head shards [0, nb), exchange W-1 messages via grouped NCCL, unpack into TP pools. */
static bool rt_l3pp_handoff(RtLlama3Call c, RtLlama3Model *m, const RtLlama3Model *L, RtDistGroup *pg, int n) {
    RtL3pp *p = m->pp;
    CudaApi *cu = &c.st->cu;
    int64_t g[7] = {0};
    _Static_assert(sizeof(g) == 56, "DllmL3ppHandoffGeom");
    if (dllm_as_l3pp_handoff_geom(n, m->shape.kv, m->shape.dh, p->W, p->per, (uint8_t *)g, sizeof(g)) != 0)
        return rt_llama3_error(c, "ERR_INVALID_ARG", "Llama-3 pp KV hand-off geometry invalid");
    size_t nb = (size_t)g[0], slice = (size_t)g[2], pitch = (size_t)g[3], region = (size_t)g[4], msg = (size_t)g[5];
    for (int r = 0, ri = 0; r < p->W; r++) {
        for (int i = 0; i < p->per; i++) {
            const RtLlama3Layer *src = &m->layer[i], *dst = &L->layer[m->layer0 + i];
            for (int kv = 0; kv < 2; kv++) {
                CUdeviceptr s = (kv ? src->values.dev_ptr : src->keys.dev_ptr) + (CUdeviceptr)((size_t)r * slice);
                CUdeviceptr d = r == p->stage ? (kv ? dst->values.dev_ptr : dst->keys.dev_ptr)
                                              : p->staging + (CUdeviceptr)((size_t)ri * msg + (size_t)(2 * i + kv) * region);
                if (!rt_l3pp_copy2d(c, d, slice, s, pitch, slice, nb, "pp KV copy")) return false;
            }
        }
        if (r != p->stage) ri++;
    }
    CUstream s = cu->stream;
    bool ok = g_nccl_p2p.ncclGroupStart() == ncclSuccess;
    for (int r = 0, ri = 0; r < p->W; r++) {
        if (r == p->stage) continue;
        CUdeviceptr out = p->staging + (CUdeviceptr)((size_t)ri * msg), in = p->rstaging + (CUdeviceptr)((size_t)ri * msg);
        ok = ok && g_nccl_p2p.ncclSend((const void *)(uintptr_t)out, (size_t)g[6], ncclBfloat16, r, pg->nccl_comm, s) == ncclSuccess &&
             g_nccl_p2p.ncclRecv((void *)(uintptr_t)in, (size_t)g[6], ncclBfloat16, r, pg->nccl_comm, s) == ncclSuccess;
        ri++;
    }
    ok = g_nccl_p2p.ncclGroupEnd() == ncclSuccess && ok;
    if (!ok) return rt_llama3_error(c, "ERR_DIST_NCCL", "Llama-3 pp KV hand-off failed");
    for (int r = 0, ri = 0; ok && r < p->W; r++) {
        if (r == p->stage) continue;
        for (int j = 0; ok && j < p->per; j++) {
            const RtLlama3Layer *dst = &L->layer[r * p->per + j];
            CUdeviceptr in = p->rstaging + (CUdeviceptr)((size_t)ri * msg + (size_t)(2 * j) * region);
            ok = rt_llama3_cuda(c, cu->cuMemcpyDtoDAsync_v2(dst->keys.dev_ptr, in, region, s), "pp KV unpack") &&
                 rt_llama3_cuda(c, cu->cuMemcpyDtoDAsync_v2(dst->values.dev_ptr, in + (CUdeviceptr)region, region, s), "pp KV unpack");
        }
        ri++;
    }
    return ok;
}

/* Builds and uploads chunk metadata records {p, t_0..t_{R-1}} for n prompt tokens (tokens read on stage 0 only). */
static bool rt_l3pp_records(RtLlama3Call c, RtLlama3Model *m, const RtSlot *toks, int n, int chunks) {
    int R = m->spec;
    size_t rbytes = (size_t)chunks * (size_t)(R + 1) * sizeof(float);
    float *rec = malloc(rbytes);
    int32_t *ids = m->pp->stage == 0 ? malloc((size_t)n * sizeof(int32_t)) : NULL;
    bool ok = rec && (m->pp->stage != 0 || ids);
    if (!ok) rt_llama3_error(c, "ERR_OOM", "cannot allocate the pp records");
    if (ok && ids) ok = rt_llama3_cuda(c, c.st->cu.cuMemcpyDtoH_v2(ids, toks->dev_ptr, (size_t)n * 4u), "pp token read");
    if (ok) {
        int64_t brc = dllm_as_l3pp_build_records((const uint8_t *)ids, ids ? (int64_t)((size_t)n * 4u) : 0,
                                                 m->pp->stage, n, R, m->shape.vocab, (uint8_t *)rec, (int64_t)rbytes);
        if (brc == -1) ok = rt_llama3_error(c, "ERR_INVALID_ARG", "Llama-3 pp prompt token outside the vocabulary");
        else if (brc != 0) ok = rt_llama3_error(c, "ERR_INVALID_ARG", "Llama-3 pp prompt record bounds invalid");
    }
    if (ok) ok = rt_llama3_cuda(c, c.st->cu.cuMemcpyHtoD_v2(m->pp->recs, rec, rbytes), "pp record upload");
    free(rec);
    free(ids);
    return ok;
}

/* LLAMA3_PP_FILL h n: prefill n prompt tokens, hand KV to parked TP engine, broadcast first token; local rejection poisons preflight. */
static bool rt_l3pp_fill(RtLlama3Call c, RtLlama3Model *m, uint64_t handle, int n, char *reply, size_t size) {
    RtState *st = c.st;
    RtL3pp *p = m->pp;
    RtDistGroup *pg = rt_dist_get_group(m->pg_id, c.code, c.message, c.capacity);
    if (!pg) return false;
    if (!pg->is_nccl || pg->rank != p->stage || pg->world_size != p->W)
        return rt_llama3_error(c, "ERR_INVALID_ARG", "Llama-3 process group changed");
    char lc[64] = {0}, lb[256] = {0};
    RtLlama3Call lcall = {st, lc, lb, sizeof(lb)};
    int R = m->spec;
    const RtSlot *toks = rt_lookup_handle(st, handle);
    rt_nccl_p2p_resolve(st);
    const RtLlama3Model *L = rt_l3pp_lender(lcall, m, n);
    rt_fx_init_syms(st);
    int64_t freq[7] = { n, R, m->capacity, toks ? 1 : 0, (toks && toks->is_cuda) ? 1 : 0,
                        toks ? (int64_t)toks->dtype : -1, toks ? toks->numel : 0 };
    int64_t fout[4] = {0, 0, 0, 0};
    _Static_assert(sizeof(freq) == 56 && sizeof(fout) == 32, "DllmL3ppFillReq");
    if (L && (!g_nccl_p2p.ncclGroupStart || !g_nccl_p2p.ncclSend || !g_nccl_p2p.ncclRecv || !g_nccl.ncclBroadcast ||
              !g_fx.cuMemcpy2DAsync || !st->cu.cuMemcpyDtoDAsync_v2))
        rt_llama3_error(lcall, "ERR_UNSUPPORTED", "Llama-3 pp needs NCCL send / recv / broadcast and async copies");
    else if (L && dllm_as_l3pp_fill_validate((const uint8_t *)freq, sizeof(freq), (uint8_t *)fout, sizeof(fout)) != 0)
        rt_llama3_error(lcall, "ERR_INVALID_ARG", "Llama-3 pp prompt: i32 CUDA tokens, 1 <= n, whole chunks <= capacity");
    else if (L)
        (void)rt_l3pp_records(lcall, m, toks, n, (int)fout[0]);
    DistPreflight pf = {m->pg_id, lc[0] ? -1 : RT_L3PP_OP_FILL, (int64_t)m->next_run, n, 0, R};
    bool pre = (lc[0] && !rt_llama3_reject_together()) ||
               dist_nccl_preflight(st, pg, &pf, true, NULL, c.code, c.message, c.capacity);
    if (lc[0]) {
        strcpy(c.code, lc);
        snprintf(c.message, c.capacity, "%s", lb);
        return false;
    }
    if (!pre) return false;
    m->next_run++;
    uint64_t t0 = rt_llama3_time_us();
    int chunks = (int)fout[0], last_ch = (int)fout[1];
    CUdeviceptr first = m->spec_out.dev_ptr + (CUdeviceptr)fout[3];
    CUstream s = st->cu.stream;
    bool ok = rt_llama3_cuda(c, st->cu.cuEventRecord(p->ev[0], s), "pp event");
    for (int ch = 0; ok && ch < chunks; ch++) ok = rt_l3pp_chunk(c, m, pg, ch, last_ch);
    ok = ok && rt_llama3_cuda(c, st->cu.cuEventRecord(p->ev[1], s), "pp event") &&
         rt_l3pp_handoff(c, m, L, pg, n) &&
         (g_nccl.ncclBroadcast((const void *)(uintptr_t)first, (void *)(uintptr_t)first, 1, ncclInt32, p->W - 1,
                               pg->nccl_comm, s) == ncclSuccess ||
          rt_llama3_error(c, "ERR_DIST_NCCL", "Llama-3 pp first-token broadcast failed")) &&
         rt_llama3_cuda(c, st->cu.cuEventRecord(p->ev[2], s), "pp event") &&
         dist_nccl_wait(st, pg, "Llama-3 pp prefill", c.code, c.message, c.capacity);
    int32_t tok = -1;
    float pipe = 0.0f, hand = 0.0f;
    ok = ok && rt_llama3_cuda(c, st->cu.cuMemcpyDtoH_v2(&tok, first, 4u), "pp token download") &&
         rt_llama3_cuda(c, st->cu.cuEventElapsedTime(&pipe, p->ev[0], p->ev[1]), "pp interval") &&
         rt_llama3_cuda(c, st->cu.cuEventElapsedTime(&hand, p->ev[1], p->ev[2]), "pp interval") &&
         rt_llama3_peak(c, m);
    if (!ok) {
        rt_nccl_abort_comm(pg);
        return false;
    }
    if (tok < 0 || tok >= m->shape.vocab) return rt_llama3_error(c, "ERR_INTERNAL", "Llama-3 pp first token out of range");
    p->pipe_ms = pipe;
    p->handoff_ms = hand;
    snprintf(reply, size, "%" PRIu64 " %d %.0f %.0f", rt_llama3_time_us() - t0, (int)tok, pipe * 1000.0, hand * 1000.0);
    return true;
}

/* INIT tail of a pp twin (every rank already committed): one grouped exchange with both pipeline neighbours and one
 * all-to-all of a few bytes, so the NCCL peer connections exist before the first timed fill. */
static bool rt_l3pp_warm(RtLlama3Call c, RtLlama3Model *m) {
    RtL3pp *p = m->pp;
    RtDistGroup *pg = rt_dist_get_group(m->pg_id, c.code, c.message, c.capacity);
    if (!pg) return false;
    rt_nccl_p2p_resolve(c.st);
    if (!g_nccl_p2p.ncclGroupStart || !g_nccl_p2p.ncclSend || !g_nccl_p2p.ncclRecv)
        return rt_llama3_error(c, "ERR_UNSUPPORTED", "Llama-3 pp needs NCCL send / recv");
    bool ok = g_nccl_p2p.ncclGroupStart() == ncclSuccess;
    for (int r = 0; r < p->W; r++) {
        if (r == p->stage) continue;
        ok = ok && g_nccl_p2p.ncclSend((const void *)(uintptr_t)p->part, 8, ncclBfloat16, r, pg->nccl_comm,
                                       c.st->cu.stream) == ncclSuccess &&
             g_nccl_p2p.ncclRecv((void *)(uintptr_t)(p->part + 64u + (CUdeviceptr)r * 16u), 8, ncclBfloat16, r,
                                 pg->nccl_comm, c.st->cu.stream) == ncclSuccess;
    }
    ok = g_nccl_p2p.ncclGroupEnd() == ncclSuccess && ok;
    if (ok) ok = dist_nccl_wait(c.st, pg, "Llama-3 pp warm-up", c.code, c.message, c.capacity);
    else rt_llama3_error(c, "ERR_DIST_NCCL", "Llama-3 pp warm-up exchange failed");
    if (!ok) rt_nccl_abort_comm(pg);
    return ok;
}

#endif /* ALIEN_ML_RT_CUDA_LLAMA3_PP_H */
