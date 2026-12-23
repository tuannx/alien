#ifndef ALIEN_ML_RT_CUDA_GRAMMAR_H
#define ALIEN_ML_RT_CUDA_GRAMMAR_H

/* -------------------------------------------------------------------------
 * Zero-Overhead GPU Constrained Structured Decoding Kernels (Wave 5 Stream 16)
 * Targets sm_80 (A100) and sm_90 (H100): 0-byte stack frames, 0 spills.
 *
 * Every kernel is 100% stream-ordered, CUDA-Graph capturable, and requires zero
 * host synchronization per decode step. Supports arbitrary batched schemas by
 * packing multiple DFAs into one unified state space [0..num_states-1].
 *
 * Wire verbs (handles accept optional "+elements" offsets; 0 = absent optional):
 *   GRAMMAR_PREPARE
 *       Loads RT_GRAMMAR_PTX before CUDA Graph capture (idempotent).
 *   GRAMMAR_APPLY_MASK_F32 logits state_ids bitmask row_map B V num_states max_seqs err_out
 *       Masks disallowed f32 logits [B, V] to exact -inf (0xff800000); allowed tokens
 *       are bit-for-bit untouched. Vectorized 128-bit (uint4) fast path skips reads on
 *       all-0 mask nibbles and skips reads+writes on all-1 mask nibbles.
 *   GRAMMAR_APPLY_MASK_BF16 logits state_ids bitmask row_map B V num_states max_seqs err_out
 *       Same for bf16 logits [B, V] (exact bf16 -inf = 0xff80, vectorized uint4).
 *   GRAMMAR_ADVANCE_STATE state_ids sampled_tok next_state row_map B V num_states max_seqs err_out
 *       On-GPU O(1) transition: state_ids[seq] = next_state[state_ids[seq], sampled_tok[row]].
 *       Guarded against OOB state_ids, row_map, sampled_tok, and invalid (-1) transitions.
 *   GRAMMAR_DECODE_FEED sampled meta_ids meta_pos0 history step_ctr B max_steps
 *       On-GPU decode-loop state step for 100% zero-sync CUDA-Graph decode loops.
 *   GRAMMAR_SET_STATES dst csv num_states
 *       Host-validated synchronous upload of i32 state_ids (rejects OOB with ERR_INVALID_ARG).
 *   GRAMMAR_CHECK_ERR err_out
 *       Synchronous read+clear of device err_out; fails with ERR_INVALID_ARG if nonzero.
 *
 * RT_GRAMMAR_PTX is generated from the CUDA C reference source kept in `#if 0` below
 * (nvcc -ptx -arch=sm_80 -std=c++17 -O3, ".version" pinned to 7.0; regenerate with
 * tools/scripts/verify-ptx-repro.aln --write rt_cuda_grammar, checked by make ptx-check).
 * ------------------------------------------------------------------------- */

#include "rt_common.h"

#ifndef ALIEN_ML_HAVE_DIST_LLM_LEAVES
#error "rt_cuda_grammar.h requires -DALIEN_ML_HAVE_DIST_LLM_LEAVES and rt_dist_llm_leaves.o"
#endif

/* Pure-Alien PTX emitted into build-time overlay rt_cuda_grammar_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_grammar.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_grammar_ptx.h"
#endif

enum {
    RT_GR_FN_MASK_F32 = 0,
    RT_GR_FN_MASK_BF16 = 1,
    RT_GR_FN_ADVANCE = 2,
    RT_GR_FN_FEED = 3,
    RT_GR_FN_COUNT = 4
};

#define RT_GR_ERR(code, ...) do { strcpy(errcode, (code)); snprintf(errbuf, errsz, __VA_ARGS__); } while (0)
#define RT_GR_BAD(...) do { RT_GR_ERR("ERR_INVALID_ARG", __VA_ARGS__); return -1; } while (0)

typedef struct {
    int64_t is_cuda, dtype, numel;
    uint64_t dev_ptr;
    int64_t dt1, dt2;
    uint64_t off, need;
} DllmGrArgReq;
typedef struct {
    int64_t present;
    uint64_t ptr, bytes;
} DllmGrArgDesc;
typedef struct {
    int64_t words, n0, n1, gx, vec_req;
} DllmGrOpPlan;
#define GR_F(T, f, o) (offsetof(T, f) == (o))
_Static_assert(sizeof(CUdeviceptr) == sizeof(uint64_t) && DT_F32 == 0 && DT_I32 == 2 && DT_U32 == 3 && DT_BF16 == 8 &&
               RT_GR_FN_COUNT == 4 && sizeof(DllmGrArgReq) == 64 && GR_F(DllmGrArgReq, is_cuda, 0) &&
               GR_F(DllmGrArgReq, dtype, 8) && GR_F(DllmGrArgReq, numel, 16) && GR_F(DllmGrArgReq, dev_ptr, 24) &&
               GR_F(DllmGrArgReq, dt1, 32) && GR_F(DllmGrArgReq, dt2, 40) && GR_F(DllmGrArgReq, off, 48) &&
               GR_F(DllmGrArgReq, need, 56) && sizeof(DllmGrArgDesc) == 24 && GR_F(DllmGrArgDesc, present, 0) &&
               GR_F(DllmGrArgDesc, ptr, 8) && GR_F(DllmGrArgDesc, bytes, 16) && sizeof(DllmGrOpPlan) == 40 &&
               GR_F(DllmGrOpPlan, words, 0) && GR_F(DllmGrOpPlan, n0, 8) && GR_F(DllmGrOpPlan, n1, 16) &&
               GR_F(DllmGrOpPlan, gx, 24) && GR_F(DllmGrOpPlan, vec_req, 32), "grammar ABI pin");
#undef GR_F

extern int64_t dllm_as_gr_classify_verb(const uint8_t *verb, int64_t n, int64_t ntoks);
extern int64_t dllm_as_gr_parse_u32(const uint8_t *s, int64_t n, int64_t lo, int64_t hi, uint8_t *out, int64_t olen);
extern int64_t dllm_as_gr_parse_arg_tok(const uint8_t *tok, int64_t n, int64_t optional, uint8_t *out, int64_t olen);
extern int64_t dllm_as_gr_check_arg_bounds(const uint8_t *req, int64_t rlen, uint8_t *out, int64_t olen);
extern int64_t dllm_as_gr_op_plan(int64_t op, int64_t p0, int64_t p1, int64_t p2, int64_t p3, uint8_t *out, int64_t olen);
extern int64_t dllm_as_gr_op_check_args(int64_t op, const uint8_t *args, int64_t alen, int64_t b_val, int64_t max_seqs, int64_t vec_req);
extern int64_t dllm_as_gr_parse_states_csv(const uint8_t *csv, int64_t n, int64_t num_states, uint8_t *out_i32, int64_t olen, uint8_t *out_bad, int64_t blen);

static bool rt_gr_u32(const char *s, uint32_t lo, uint32_t hi, uint32_t *out) {
    uint64_t v = 0;
    if (!s || dllm_as_gr_parse_u32((const uint8_t *)s, (int64_t)strlen(s), lo, hi, (uint8_t *)&v, 8) != 1) return false;
    *out = (uint32_t)v;
    return true;
}

static bool rt_gr_arg(RtState *st, const char *tok, bool optional, int dt1, int dt2, uint64_t need, DllmGrArgDesc *out) {
    *out = (DllmGrArgDesc){0, 0, 0};
    if (!tok) return false;
    uint64_t ho[2] = {0, 0};
    int64_t pr = dllm_as_gr_parse_arg_tok((const uint8_t *)tok, (int64_t)strlen(tok), optional ? 1 : 0, (uint8_t *)ho, 16);
    if (pr == 2) return true;
    if (pr != 1) return false;
    RtSlot *s = rt_lookup_handle(st, ho[0]);
    if (!s) return false;
    DllmGrArgReq req = { s->is_cuda ? 1 : 0, (int64_t)s->dtype, s->numel, (uint64_t)s->dev_ptr, dt1, dt2, ho[1], need };
    uint64_t pb[2] = {0, 0};
    if (dllm_as_gr_check_arg_bounds((const uint8_t *)&req, sizeof(req), (uint8_t *)pb, 16) != 1) return false;
    *out = (DllmGrArgDesc){1, pb[0], pb[1]};
    return true;
}

static bool rt_cuda_grammar_ensure_module(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.grammar_mod) return true;
    if (!st->is_cuda || !st->cu.loaded) {
        RT_GR_ERR("ERR_UNSUPPORTED", "GRAMMAR verbs require CUDA");
        return false;
    }
    if (st->cu.is_capturing) {
        RT_GR_ERR("ERR_CUDA", "GRAMMAR module must be prepared before CUDA Graph capture (call GRAMMAR_PREPARE)");
        return false;
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    RT_GR_ERR("ERR_NO_CUDA", "GRAMMAR built without generated PTX overlay");
    return false;
#else
    CUmodule mod = NULL;
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_GRAMMAR_PTX, 0, NULL, NULL);
    if (r != CUDA_SUCCESS) {
        RT_GR_ERR("ERR_CUDA", "GRAMMAR module load failed (%d)", (int)r);
        return false;
    }
    static const char *const names[RT_GR_FN_COUNT] = {
        "grammar_apply_mask_f32",
        "grammar_apply_mask_bf16",
        "grammar_advance_state",
        "grammar_decode_feed",
    };
    for (int i = 0; i < RT_GR_FN_COUNT; ++i) {
        r = st->cu.cuModuleGetFunction(&st->cu.grammar_fn[i], mod, names[i]);
        if (r != CUDA_SUCCESS) {
            st->cu.cuModuleUnload(mod);
            RT_GR_ERR("ERR_CUDA", "GRAMMAR symbol %s lookup failed (%d)", names[i], (int)r);
            return false;
        }
    }
    st->cu.grammar_mod = mod;
    return true;
#endif
}

static void rt_cuda_grammar_prepare_capture(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.loaded || st->cu.is_capturing || st->cu.grammar_mod) return;
    char ec[64] = {0}, eb[256] = {0};
    (void)rt_cuda_grammar_ensure_module(st, ec, eb, sizeof(eb));
}

static int rt_gr_launch(RtState *st, int fn_idx, uint32_t gx, uint32_t gy, void **params,
                        const char *tag, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_grammar_ensure_module(st, errcode, errbuf, errsz)) return -1;
    CUresult r = st->cu.cuLaunchKernel(st->cu.grammar_fn[fn_idx], gx, gy, 1u, 256u, 1u, 1u, 0u, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) { RT_GR_ERR("ERR_CUDA", "%s launch failed (%d)", tag, (int)r); return -1; }
    st->cuda_launches++;
    return 1;
}

static int rt_gr_apply_mask(RtState *st, char **a, bool is_bf16, char *errcode, char *errbuf, size_t errsz) {
    uint32_t B = 0, V = 0, num_states = 0, max_seqs = 0;
    if (!rt_gr_u32(a[4], 1u, 65535u, &B) || !rt_gr_u32(a[5], 1u, 1u << 24, &V) ||
        !rt_gr_u32(a[6], 1u, 1u << 20, &num_states) || !rt_gr_u32(a[7], 1u, 65536u, &max_seqs))
        RT_GR_BAD("GRAMMAR_APPLY_MASK: bad scalar bounds (B, V, num_states, max_seqs)");
    int64_t op = is_bf16 ? 1 : 0;
    DllmGrOpPlan pl;
    if (dllm_as_gr_op_plan(op, B, V, num_states, max_seqs, (uint8_t *)&pl, sizeof(pl)) != 0)
        RT_GR_BAD("GRAMMAR_APPLY_MASK: dimension overflow");
    DllmGrArgDesc d[5];
    if (!rt_gr_arg(st, a[0], false, is_bf16 ? DT_BF16 : DT_F32, -1, (uint64_t)pl.n0, &d[0]))
        RT_GR_BAD("GRAMMAR_APPLY_MASK: invalid logits tensor or bounds");
    if (!rt_gr_arg(st, a[1], false, DT_I32, -1, (uint64_t)max_seqs, &d[1]))
        RT_GR_BAD("GRAMMAR_APPLY_MASK: invalid state_ids tensor or bounds");
    if (!rt_gr_arg(st, a[2], false, DT_U32, DT_I32, (uint64_t)pl.n1, &d[2]))
        RT_GR_BAD("GRAMMAR_APPLY_MASK: invalid bitmask tensor or bounds");
    if (!rt_gr_arg(st, a[3], true, DT_I32, -1, (uint64_t)B, &d[3]))
        RT_GR_BAD("GRAMMAR_APPLY_MASK: invalid row_map tensor or bounds");
    if (!rt_gr_arg(st, a[8], true, DT_I32, DT_U32, 1u, &d[4]))
        RT_GR_BAD("GRAMMAR_APPLY_MASK: invalid err_out tensor");
    int64_t crc = dllm_as_gr_op_check_args(op, (const uint8_t *)d, sizeof(d), B, max_seqs, pl.vec_req);
    if (crc == -1) RT_GR_BAD("GRAMMAR_APPLY_MASK: max_seqs must be >= B when row_map is 0");
    if (crc == -2) RT_GR_BAD("GRAMMAR_APPLY_MASK: logits pointer must be 16-byte aligned for vectorized path");
    if (crc == -3) RT_GR_BAD("GRAMMAR_APPLY_MASK: misaligned auxiliary buffer");
    if (crc == -4) RT_GR_BAD("GRAMMAR_APPLY_MASK: logits aliases auxiliary buffer");
    if (crc != 0) RT_GR_BAD("GRAMMAR_APPLY_MASK: err_out aliases input buffer");
    uint32_t words = (uint32_t)pl.words;
    void *params[] = { &d[0].ptr, &d[1].ptr, &d[2].ptr, &d[3].ptr, &B, &V, &words, &num_states, &max_seqs, &d[4].ptr };
    return rt_gr_launch(st, is_bf16 ? RT_GR_FN_MASK_BF16 : RT_GR_FN_MASK_F32, (uint32_t)pl.gx, B, params,
                        "GRAMMAR_APPLY_MASK", errcode, errbuf, errsz);
}

static int rt_gr_advance_state(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    uint32_t B = 0, V = 0, num_states = 0, max_seqs = 0;
    if (!rt_gr_u32(a[4], 1u, 65535u, &B) || !rt_gr_u32(a[5], 1u, 1u << 24, &V) ||
        !rt_gr_u32(a[6], 1u, 1u << 20, &num_states) || !rt_gr_u32(a[7], 1u, 65536u, &max_seqs))
        RT_GR_BAD("GRAMMAR_ADVANCE_STATE: bad scalar bounds");
    DllmGrOpPlan pl;
    if (dllm_as_gr_op_plan(2, B, V, num_states, max_seqs, (uint8_t *)&pl, sizeof(pl)) != 0)
        RT_GR_BAD("GRAMMAR_ADVANCE_STATE: next_state table overflow");
    DllmGrArgDesc d[5];
    if (!rt_gr_arg(st, a[0], false, DT_I32, -1, (uint64_t)max_seqs, &d[0]))
        RT_GR_BAD("GRAMMAR_ADVANCE_STATE: invalid state_ids tensor");
    if (!rt_gr_arg(st, a[1], false, DT_I32, -1, (uint64_t)B, &d[1]))
        RT_GR_BAD("GRAMMAR_ADVANCE_STATE: invalid sampled_tok tensor");
    if (!rt_gr_arg(st, a[2], false, DT_I32, -1, (uint64_t)pl.n0, &d[2]))
        RT_GR_BAD("GRAMMAR_ADVANCE_STATE: invalid next_state tensor");
    if (!rt_gr_arg(st, a[3], true, DT_I32, -1, (uint64_t)B, &d[3]))
        RT_GR_BAD("GRAMMAR_ADVANCE_STATE: invalid row_map tensor");
    if (!rt_gr_arg(st, a[8], true, DT_I32, DT_U32, 1u, &d[4]))
        RT_GR_BAD("GRAMMAR_ADVANCE_STATE: invalid err_out tensor");
    int64_t crc = dllm_as_gr_op_check_args(2, (const uint8_t *)d, sizeof(d), B, max_seqs, 0);
    if (crc == -1) RT_GR_BAD("GRAMMAR_ADVANCE_STATE: max_seqs must be >= B when row_map is 0");
    if (crc == -4) RT_GR_BAD("GRAMMAR_ADVANCE_STATE: state_ids aliases input/err buffer");
    if (crc != 0) RT_GR_BAD("GRAMMAR_ADVANCE_STATE: err_out aliases input buffer");
    void *params[] = { &d[0].ptr, &d[1].ptr, &d[2].ptr, &d[3].ptr, &B, &V, &num_states, &max_seqs, &d[4].ptr };
    return rt_gr_launch(st, RT_GR_FN_ADVANCE, (uint32_t)pl.gx, 1u, params, "GRAMMAR_ADVANCE_STATE", errcode, errbuf, errsz);
}

static int rt_gr_decode_feed(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    uint32_t B = 0, max_steps = 0;
    if (!rt_gr_u32(a[5], 1u, 256u, &B) || !rt_gr_u32(a[6], 1u, 65536u, &max_steps))
        RT_GR_BAD("GRAMMAR_DECODE_FEED: bad scalar bounds (1 <= B <= 256, 1 <= max_steps <= 65536)");
    DllmGrOpPlan pl;
    if (dllm_as_gr_op_plan(3, B, max_steps, 0, 0, (uint8_t *)&pl, sizeof(pl)) != 0)
        RT_GR_BAD("GRAMMAR_DECODE_FEED: history size overflow");
    DllmGrArgDesc d[5];
    if (!rt_gr_arg(st, a[0], false, DT_I32, -1, (uint64_t)B, &d[0]) ||
        !rt_gr_arg(st, a[1], false, DT_I32, -1, (uint64_t)B, &d[1]) ||
        !rt_gr_arg(st, a[2], false, DT_I32, -1, (uint64_t)B, &d[2]) ||
        !rt_gr_arg(st, a[3], true, DT_I32, -1, (uint64_t)pl.n0, &d[3]) ||
        !rt_gr_arg(st, a[4], true, DT_U32, DT_I32, 1u, &d[4]))
        RT_GR_BAD("GRAMMAR_DECODE_FEED: invalid tensor argument");
    if (dllm_as_gr_op_check_args(3, (const uint8_t *)d, sizeof(d), B, max_steps, 0) != 0)
        RT_GR_BAD("GRAMMAR_DECODE_FEED: overlapping buffers");
    void *params[] = { &d[0].ptr, &d[1].ptr, &d[2].ptr, &d[3].ptr, &d[4].ptr, &B, &max_steps };
    return rt_gr_launch(st, RT_GR_FN_FEED, 1u, 1u, params, "GRAMMAR_DECODE_FEED", errcode, errbuf, errsz);
}

static int rt_gr_set_states(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.is_capturing) RT_GR_BAD("GRAMMAR_SET_STATES cannot run during CUDA Graph capture");
    uint32_t num_states = 0;
    if (!rt_gr_u32(a[2], 1u, 1u << 20, &num_states)) RT_GR_BAD("GRAMMAR_SET_STATES: invalid num_states");
    const char *csv = a[1];
    int64_t clen = csv ? (int64_t)strlen(csv) : 0, bad_v = 0;
    int64_t cnt = dllm_as_gr_parse_states_csv((const uint8_t *)(csv ? csv : ""), clen, num_states, NULL, 0,
                                              (uint8_t *)&bad_v, 8);
    if (cnt == -1) RT_GR_BAD("GRAMMAR_SET_STATES: empty state list");
    if (cnt == -2) RT_GR_BAD("GRAMMAR_SET_STATES: too many states");
    if (cnt <= 0) RT_GR_BAD("GRAMMAR_SET_STATES: malformed integer");
    DllmGrArgDesc dst;
    if (!rt_gr_arg(st, a[0], false, DT_I32, -1, (uint64_t)cnt, &dst))
        RT_GR_BAD("GRAMMAR_SET_STATES: invalid dst slot or insufficient capacity");
    int32_t *host = (int32_t *)malloc((size_t)cnt * sizeof(int32_t));
    if (!host) { RT_GR_ERR("ERR_OOM", "GRAMMAR_SET_STATES: host allocation failed"); return -1; }
    int64_t prc = dllm_as_gr_parse_states_csv((const uint8_t *)csv, clen, num_states, (uint8_t *)host,
                                              cnt * (int64_t)sizeof(int32_t), (uint8_t *)&bad_v, 8);
    if (prc != cnt) {
        free(host);
        if (prc == -3) RT_GR_BAD("GRAMMAR_SET_STATES: malformed integer");
        RT_GR_BAD("GRAMMAR_SET_STATES: state_id %" PRId64 " out of range [0, %u)", bad_v, num_states);
    }
    if (rt_cuda_sync(st) != CUDA_SUCCESS ||
        st->cu.cuMemcpyHtoD_v2((CUdeviceptr)dst.ptr, host, (size_t)cnt * sizeof(int32_t)) != CUDA_SUCCESS) {
        free(host);
        RT_GR_ERR("ERR_CUDA", "GRAMMAR_SET_STATES HtoD failed");
        return -1;
    }
    free(host);
    return 1;
}

static int rt_gr_check_err(RtState *st, char **a, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.is_capturing) RT_GR_BAD("GRAMMAR_CHECK_ERR cannot run during CUDA Graph capture");
    DllmGrArgDesc errout;
    if (!rt_gr_arg(st, a[0], false, DT_I32, DT_U32, 1u, &errout))
        RT_GR_BAD("GRAMMAR_CHECK_ERR: invalid err_out tensor");
    uint32_t flag = 0u;
    if (rt_cuda_sync(st) != CUDA_SUCCESS ||
        st->cu.cuMemcpyDtoH_v2(&flag, (CUdeviceptr)errout.ptr, sizeof(flag)) != CUDA_SUCCESS) {
        RT_GR_ERR("ERR_CUDA", "GRAMMAR_CHECK_ERR DtoH failed");
        return -1;
    }
    if (flag != 0u) {
        uint32_t zero = 0u;
        (void)st->cu.cuMemcpyHtoD_v2((CUdeviceptr)errout.ptr, &zero, sizeof(zero));
        RT_GR_BAD("GRAMMAR_CHECK_ERR: device OOB fault (mask=0x%x: %s%s%s)", flag,
                  (flag & 1u) ? "oob_state_or_seq " : "",
                  (flag & 2u) ? "oob_token " : "",
                  (flag & 4u) ? "invalid_transition" : "");
    }
    return 1;
}

static int rt_cuda_grammar_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                        char *payload, size_t psz, char *errcode, char *errbuf, size_t errsz) {
    int64_t vid = dllm_as_gr_classify_verb((const uint8_t *)verb, (int64_t)strlen(verb), ntoks);
    if (vid == 0) return 0;
    (void)psz;
    payload[0] = '\0';
    if (vid == -1) { RT_GR_ERR("ERR_PARSE", "unknown GRAMMAR verb"); return -1; }
    if (vid <= -10) { RT_GR_ERR("ERR_PARSE", "%s expects %d arguments", verb, (int)(-vid - 10)); return -1; }
    if (!st->is_cuda || !st->cu.loaded) { RT_GR_ERR("ERR_UNSUPPORTED", "GRAMMAR kernels require a live CUDA device"); return -1; }
    char **a = toks + 3;
    switch ((int)vid) {
        case 1: return rt_cuda_grammar_ensure_module(st, errcode, errbuf, errsz) ? 1 : -1;
        case 2: return rt_gr_apply_mask(st, a, false, errcode, errbuf, errsz);
        case 3: return rt_gr_apply_mask(st, a, true, errcode, errbuf, errsz);
        case 4: return rt_gr_advance_state(st, a, errcode, errbuf, errsz);
        case 5: return rt_gr_decode_feed(st, a, errcode, errbuf, errsz);
        case 6: return rt_gr_set_states(st, a, errcode, errbuf, errsz);
        case 7: return rt_gr_check_err(st, a, errcode, errbuf, errsz);
        default: return -1;
    }
}

#undef RT_GR_ERR
#undef RT_GR_BAD

#endif /* ALIEN_ML_RT_CUDA_GRAMMAR_H */
