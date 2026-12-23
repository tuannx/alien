/* Zero-copy DLPack / raw-CUdeviceptr + caller-stream implementation for libalien_ml_rt.so.
 *
 * Included by ext/ml/alien_ml_rt_lib.c so all alien_ml_dlpack_* symbols share the in-process
 * runtime lock, CUDA context binding, slot table, and compiled plan executor with zero IPC.
 */

#include "rt_dlpack.h"

/* Interval entry for O((n_in + n_out) log(n_in + n_out)) DLPack overlap detection. */
typedef struct {
    uint64_t lo;
    uint64_t last;    /* inclusive end byte (wraparound-safe) */
    int32_t out_idx;  /* >= 0 for output j, -1 for input */
} RtDlpInterval;

/* ABI layout & enum pins matching ext/ml/kernels/rt_dlpack_leaves.aln. */
_Static_assert(sizeof(size_t) == 8 && sizeof(uintptr_t) == 8 && sizeof(bool) == 1 &&
               sizeof(RtDlpInterval) == 24 && offsetof(RtDlpInterval, lo) == 0 &&
               offsetof(RtDlpInterval, last) == 8 && offsetof(RtDlpInterval, out_idx) == 16 &&
               sizeof(RtDlPtrArg) == 24 && offsetof(RtDlPtrArg, dev_ptr) == 0 &&
               offsetof(RtDlPtrArg, numel) == 8 && offsetof(RtDlPtrArg, dtype) == 16 &&
               offsetof(RtDlPtrArg, flags) == 20, "RtDlpInterval/RtDlPtrArg ABI mismatch");
_Static_assert(sizeof(RtDLDataType) == 4 && offsetof(RtDLDataType, code) == 0 &&
               offsetof(RtDLDataType, bits) == 1 && offsetof(RtDLDataType, lanes) == 2 &&
               sizeof(RtDLTensor) == 48 && offsetof(RtDLTensor, data) == 0 &&
               offsetof(RtDLTensor, device) == 8 && offsetof(RtDLTensor, ndim) == 16 &&
               offsetof(RtDLTensor, dtype) == 20 && offsetof(RtDLTensor, shape) == 24 &&
               offsetof(RtDLTensor, strides) == 32 && offsetof(RtDLTensor, byte_offset) == 40,
               "RtDLDataType/RtDLTensor ABI mismatch");
_Static_assert(DT_F32 == 0 && DT_F64 == 1 && DT_I32 == 2 && DT_U32 == 3 && DT_I64 == 4 &&
               DT_U64 == 5 && DT_BOOL == 6 && DT_F16 == 7 && DT_BF16 == 8 && DT_U8 == 9 &&
               RT_CGP_ALIGN == 256u && RT_MAX_SLOT_BYTES == (64ULL << 30) &&
               POP_FILL == 1 && POP_GEMM == 9 && POP_BMM == 10 && POP_BMM_EX == 11 &&
               POP_EMBEDDING_BAG == 15 && POP_EMBEDDING_BAG_BWD == 16 && POP_ROWWISE_ADAGRAD_STATE == 17 &&
               POP_ROWWISE_ADAGRAD_PARAM == 18 && POP_JAGGED_TO_PADDED == 19 && POP_PADDED_TO_JAGGED == 20 &&
               POP_ARGSORT == 21 && POP_BUCKETIZE == 22 && POP_HSTU_ATTN_FWD == 24 && POP_HSTU_ATTN_BWD == 25 &&
               POP_TBE_FWD == 26 && POP_TBE_BWD_ADAGRAD == 27 && POP_TBE_QUANT_FWD == 28 &&
               POP_INTERACT_DOT_FWD == 29 && POP_INTERACT_DOT_BWD == 30 && POP_GEMM_EPI == 32 &&
               POP_ALLOC == 40 && POP_TOPK_F32 == 41 && POP_LT_GEMM == 43 && POP_ADAMW_MULTI == 50 && POP_ADAMW_AMP_MULTI == 51 &&
               POP_GRAD_NORM_MULTI == 52 && POP_EMB_BAG_MULTI == 54 && POP_EMB_BAG_BWD_MULTI == 55 &&
               POP_RWAD_MULTI == 56 && POP_MUON_GNS_MULTI == 57, "RtDtype/RtPlanOpKind pin mismatch");

/* Freestanding Typed Alien-S leaves (ext/ml/kernels/rt_dlpack_leaves.aln -> rt_dlpack_leaves.o). */
extern int32_t dlp_as_ptr_aligned(uint64_t addr, uint64_t nbytes, uint64_t elem_size);
extern int32_t dlp_as_ranges_overlap(uint64_t a, uint64_t na, uint64_t b, uint64_t nb);
extern uint64_t dlp_as_interval_last(uint64_t base, uint64_t nbytes);
extern int32_t dlp_as_sort_intervals(RtDlpInterval *iv, int64_t n);
extern int64_t dlp_as_merge_sorted_intervals(RtDlpInterval *iv, int64_t n);
extern int32_t dlp_as_mark_overlapping_outputs(RtDlpInterval *iv, int64_t n_iv, uint8_t *out_hit, int32_t n_out);
extern int32_t dlp_as_ranges_bsearch_overlap(const RtDlpInterval *merged, int64_t m, uint64_t lo, uint64_t last);
extern int32_t dlp_as_can_direct_output_op(int32_t kind);
extern int32_t dlp_as_classify_plan_ops(const int32_t *kinds, int32_t n_ops);
extern int32_t dlp_as_pool_trim_decision(uint64_t pool_bytes, const char *max_mb_env, const char *min_free_env,
                                         uint64_t max_bytes, uint64_t *out_caps);
extern int32_t dlp_as_validate_buf(int32_t dt, uint64_t numel, uint64_t addr, uint64_t limit, uint64_t *out_nb);
extern int32_t dlp_as_validate_ptr_args(const RtDlPtrArg *args, int32_t n, uint64_t limit, uint64_t *out_nb, int32_t *out_bad);
extern int32_t dlp_as_validate_dlpack_pre(const RtDLTensor *t, uint64_t *out_meta);
extern int32_t dlp_as_validate_dlpack_addr(uint64_t base, uint64_t byte_off, int32_t dt, uint64_t numel, uint64_t *out_addr);
extern int32_t dlp_as_plan_candidates(const uint64_t *in_r, int32_t n_in, const uint64_t *out_r, int32_t n_out, uint8_t *cm, RtDlpInterval *ov_iv);
extern int32_t dlp_as_filter_refs(const uint64_t *out_r, int32_t n_out, uint8_t *cm, const RtDlpInterval *ref_iv, int64_t n_ref, RtDlpInterval *filt_iv);
extern int32_t dlp_as_plan_static_inputs(const uint64_t *in_r, int32_t n_in, const uint64_t *out_r, int32_t n_out, uint8_t *sm, RtDlpInterval *ov_iv);
extern uint64_t dlp_as_ref_compact_cap(RtDlpInterval *iv, uint64_t *io_n, uint64_t cap, uint64_t *out_ncap);

/* Per-session non-aliasing scratch for DLPack pointer-plan execution and CUDA Graph capture
 * (owned by RtState.dlp_scratch; freed in rt_cleanup_all_ex and ffi_fork_drop_abandoned_ctxs). */
typedef struct {
    CUdeviceptr patch_dst[RT_PLAN_MAX_IO];
    CUdeviceptr copy_dst[RT_PLAN_MAX_IO];
    RtDlpInterval ov_intervals[2 * RT_PLAN_MAX_IO];
    RtDlpInterval filt_intervals[RT_PLAN_MAX_IO];
    uint64_t in_ranges[2 * RT_PLAN_MAX_IO];
    uint64_t out_ranges[2 * RT_PLAN_MAX_IO];
    uint8_t cand_mask[RT_PLAN_MAX_IO];
    int detached_for_reg[RT_PLAN_MAX_OPS];
    bool is_out[RT_PLAN_MAX_OPS];
    int32_t plan_op_kinds[RT_PLAN_MAX_OPS];
    uint64_t cap_warm_reg_h[RT_PLAN_MAX_OPS];
    uint64_t cap_reg_h[RT_PLAN_MAX_OPS];
    RtSlot cap_in_slots[RT_PLAN_MAX_IO];
    RtSlot *cap_in_ptrs[RT_PLAN_MAX_IO];
    CudaPoolEntry saved_pool[RT_MAX_POOL];
    uint64_t eager_reg_h[RT_PLAN_MAX_OPS];
    int32_t eager_reg_to_out[RT_PLAN_MAX_OPS];
    RtSlot run_in_slots[RT_PLAN_MAX_IO];
    RtSlot *run_in_ptrs[RT_PLAN_MAX_IO];
    uint64_t run_in_nbytes[RT_PLAN_MAX_IO];
    uint64_t run_out_nbytes_u64[RT_PLAN_MAX_IO];
    size_t run_out_nbytes[RT_PLAN_MAX_IO];
} RtDlpackScratch;

static inline RtDlpackScratch *dlp_ensure_scratch(RtState *st) {
    if (!st) return NULL;
    if (st->dlp_scratch) return (RtDlpackScratch *)st->dlp_scratch;
    if (RT_SCRATCH_OOM_HIT(3)) return NULL;
    RtDlpackScratch *ds = (RtDlpackScratch *)malloc(sizeof(*ds));
    if (!ds) return NULL;
    st->dlp_scratch = ds; return ds;
}

static const char *dlp_ext_err_msg(int32_t rc, bool rebind) {
    if (rc == -3) return rebind ? "NULL dev_ptr with nonzero numel" : "NULL external pointer with nonzero numel";
    if (rc == -4) return rebind ? "misaligned dev_ptr" : "misaligned external tensor pointer";
    if (rc == -5) return rebind ? "dev_ptr address range overflow" : "external tensor address range overflow";
    return rebind ? "invalid rebind numel" : "bad external tensor dtype or numel";
}
static int32_t dlp_ptr_err_fail(const char *k, int i, int32_t rc) {
    if (rc == -2) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s[%d] byte size overflow", k, i);
    if (rc == -3) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL pointer on %s[%d]", k, i);
    if (rc == -4) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG misaligned pointer on %s[%d]", k, i);
    if (rc == -5) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG address range overflow on %s[%d]", k, i);
    return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG bad %s[%d] dtype or numel", k, i);
}

/* Deleter trampoline invoked from rt_free_slot_idx when an owned DLPack slot is freed. */
static void dlp_release_managed_tensor(void *ctx) {
    RtDLManagedTensor *mt = (RtDLManagedTensor *)ctx;
    if (mt && mt->deleter) mt->deleter(mt);
}

/* Allocates a slot table entry pointing at caller-owned device or host memory (zero copy). */
static int32_t dlp_alloc_external_slot(RtState *st, RtDtype dt, int64_t numel, bool is_cuda,
                                       void *host_ptr, CUdeviceptr dev_ptr,
                                       void (*free_fn)(void *), void *free_ctx, uint64_t *out_h) {
    uint64_t ext_addr = is_cuda ? (uint64_t)dev_ptr : (uint64_t)(uintptr_t)host_ptr;
    uint64_t limit = is_cuda ? UINT64_MAX : (uint64_t)UINTPTR_MAX;
    uint64_t nb_u64 = 0;
    int32_t vrc = dlp_as_validate_buf((int32_t)dt, (uint64_t)numel, ext_addr, limit, &nb_u64);
    if (vrc != 0) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s", dlp_ext_err_msg(vrc, false));
    size_t nbytes = (size_t)nb_u64;
    int slot = st->free_slot_head ? st->free_slot_head : st->last_new_slot + 1;
    if (slot >= RT_MAX_SLOTS) {
        return ffi_fail(RT_FFI_E_OOM, "ERR_OOM slot table full");
    }
    RtSlot *s = &st->slots[slot];
    if (st->free_slot_head) st->free_slot_head = s->next_free;
    else st->last_new_slot = slot;
    uint64_t next_gen = rt_advance_gen(s->gen == 0 ? st->handle_seed : s->gen);
    memset(s, 0, sizeof(*s));
    s->gen = next_gen;
    s->in_use = true;
    s->epoch = st->epoch_depth;
    s->dtype = dt;
    s->numel = numel;
    s->nbytes = nbytes;
    s->is_cuda = is_cuda;
    s->is_external = true;
    s->ext_free_fn = free_fn;
    s->ext_free_ctx = free_ctx;
    s->host_ptr = is_cuda ? NULL : host_ptr;
    s->dev_ptr = is_cuda ? dev_ptr : 0;
    s->last_use_epoch = st->comp_epoch ? st->comp_epoch : 1u;
    st->active_handles++;
    st->active_bytes += nbytes;
    if (st->active_bytes > st->peak_bytes) st->peak_bytes = st->active_bytes;
    *out_h = rt_make_handle(slot, s->gen);
    return RT_FFI_OK;
}

/* Synchronizes an arbitrary CUDA stream, including legacy default stream NULL (0). */
static bool dlp_sync_stream(RtState *st, CUstream stream) {
    if (!st->is_cuda || !st->cu.loaded || !st->cu.cuStreamSynchronize) return true;
    if (st->cu.cuStreamSynchronize(stream) != CUDA_SUCCESS) {
        st->poisoned = true;
        return false;
    }
    st->cuda_syncs++;
    return true;
}

/* Switches st->cu.stream (and cuBLAS handle if loaded) to target stream. */
static bool dlp_switch_stream(RtState *st, CUstream target) {
    if (!st->is_cuda || !st->cu.loaded) return true;
    if (st->cu.stream == target) return true;
    if (st->cublas.loaded && st->cublas.handle && st->cublas.cublasSetStream_v2) {
        if (rt_cublas_set_stream(st, target) != CUBLAS_STATUS_SUCCESS) return false;
    }
    st->cu.stream = target;
    return true;
}

/* Inline wrappers forwarding interval & overlap primitives to freestanding Typed Alien-S leaves. */
static inline bool dlp_ranges_overlap(uint64_t a, size_t na, uint64_t b, size_t nb) {
    return dlp_as_ranges_overlap(a, (uint64_t)na, b, (uint64_t)nb) != 0;
}
static inline uint64_t dlp_interval_last(uint64_t base, size_t nbytes) {
    return dlp_as_interval_last(base, (uint64_t)nbytes);
}
static inline void dlp_sort_intervals(RtDlpInterval *a, size_t n) { (void)dlp_as_sort_intervals(a, (int64_t)n); }
static inline void dlp_mark_overlapping_outputs(RtDlpInterval *iv, size_t n_iv, bool *out_overlapped, int32_t n_out) { (void)dlp_as_mark_overlapping_outputs(iv, (int64_t)n_iv, (uint8_t *)out_overlapped, n_out); }
static inline size_t dlp_merge_sorted_intervals(RtDlpInterval *iv, size_t n) { return (size_t)dlp_as_merge_sorted_intervals(iv, (int64_t)n); }
static inline bool dlp_ranges_bsearch_overlap(const RtDlpInterval *merged, size_t m, uint64_t lo, uint64_t last) { return dlp_as_ranges_bsearch_overlap(merged, (int64_t)m, lo, last) != 0; }

/* Validates caller input/output pointer descriptors via freestanding Typed Alien-S and fills synthetic RtSlots. */
static int32_t dlp_validate_ptr_args(const RtState *st, const RtCompiledPlan *pl, RtDlpackScratch *ds,
                                     int32_t n_in, const RtDlPtrArg *inputs,
                                     int32_t n_out, const RtDlPtrArg *outputs,
                                     RtSlot *in_slots, RtSlot **in_ptrs, size_t *out_nbytes) {
    if (n_in != pl->n_inputs || n_out != pl->n_outputs) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG plan expects %d inputs / %d outputs, got %d / %d",
                        pl->n_inputs, pl->n_outputs, (int)n_in, (int)n_out);
    }
    if ((n_in > 0 && inputs == NULL) || (n_out > 0 && outputs == NULL)) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL inputs or outputs array");
    }
    uint64_t limit = st->is_cuda ? UINT64_MAX : (uint64_t)UINTPTR_MAX;
    int32_t bad = 0;
    int32_t rc = dlp_as_validate_ptr_args(inputs, n_in, limit, ds->run_in_nbytes, &bad);
    if (rc != 0) return dlp_ptr_err_fail("input", (int)bad, rc);
    rc = dlp_as_validate_ptr_args(outputs, n_out, limit, ds->run_out_nbytes_u64, &bad);
    if (rc != 0) return dlp_ptr_err_fail("output", (int)bad, rc);
    for (int32_t i = 0; i < n_in; ++i) {
        RtSlot *s = &in_slots[i];
        memset(s, 0, sizeof(*s));
        s->in_use = true;
        s->is_external = true;
        s->is_cuda = st->is_cuda;
        s->dtype = (RtDtype)inputs[i].dtype;
        s->numel = inputs[i].numel;
        s->nbytes = (size_t)ds->run_in_nbytes[i];
        s->alloc_bytes = s->nbytes;
        s->dev_ptr = st->is_cuda ? (CUdeviceptr)inputs[i].dev_ptr : 0;
        s->host_ptr = st->is_cuda ? NULL : (void *)(uintptr_t)inputs[i].dev_ptr;
        in_ptrs[i] = s;
    }
    for (int32_t j = 0; j < n_out; ++j) out_nbytes[j] = (size_t)ds->run_out_nbytes_u64[j];
    return RT_FFI_OK;
}

/* CR11-W5: true when output j has a source after a launch: its staging buffer, or (released after a
 * patched first launch) an owning entry the patch table can re-stage on demand. */
static bool dlp_cg_out_ok(const RtCompiledPlan *pl, int j) {
    if (rt_plan_cg_out_src(pl, j)) return true;
    int s = pl->cg_out_src[j];
    return s >= 0 && s <= j && s < pl->cg_n_out && pl->cg_patch && pl->cg_patch->ok[pl->cg_n_in + s];
}

/* True when output j is marked patchable in pl->cg_patch->ok[pl->cg_n_in + j]. */
static inline bool dlp_cg_patch_out_ok(const RtCompiledPlan *pl, int32_t j) {
    if (!pl || !pl->cg_patch || !pl->cg_patch->ok || j < 0 || pl->cg_n_in < 0) return false;
    if (j > INT_MAX - pl->cg_n_in) return false;
    int ok_idx = pl->cg_n_in + j;
    return ok_idx < pl->cg_patch->nbuf && pl->cg_patch->ok[ok_idx];
}

static bool dlp_any_ref_overlaps_range(RtState *st, const RtCompiledPlan *pl, uint64_t base, size_t nbytes);
static bool dlp_collect_merged_ref_ranges(RtState *st, const RtCompiledPlan *pl, RtDlpackScratch *ds,
                                          RtDlpInterval **out_buf, size_t *out_count);

static void dlp_fill_in_ranges(uint64_t *dst, RtSlot *const *in_ptrs, int32_t n_in) {
    for (int32_t i = 0; i < n_in; ++i) {
        dst[2 * i] = (uint64_t)in_ptrs[i]->dev_ptr;
        dst[2 * i + 1] = (uint64_t)in_ptrs[i]->nbytes;
    }
}

/* Resolves disjoint 256B-aligned output candidates in ds->cand_mask[0..n_out) against ds->in_ranges,
 * ds->out_ranges, and pl's CUDA REF_HANDLEs via freestanding Typed Alien-S leaves. */
static bool dlp_resolve_disjoint_outputs(RtState *st, const RtCompiledPlan *pl, RtDlpackScratch *ds,
                                         int32_t n_in, int32_t n_out) {
    int32_t mode = dlp_as_plan_candidates(ds->in_ranges, n_in, ds->out_ranges, n_out, ds->cand_mask, ds->ov_intervals);
    if (mode == -1) return false;
    if (mode >= 0) {
        if (dlp_any_ref_overlaps_range(st, pl, ds->out_ranges[2 * mode], (size_t)ds->out_ranges[2 * mode + 1])) {
            ds->cand_mask[mode] = 0;
            return false;
        }
        return true;
    }
    RtDlpInterval *ref_iv = NULL;
    size_t n_ref = 0u;
    if (!dlp_collect_merged_ref_ranges(st, pl, ds, &ref_iv, &n_ref)) return false;
    int32_t kept = dlp_as_filter_refs(ds->out_ranges, n_out, ds->cand_mask, ref_iv, (int64_t)n_ref, ds->filt_intervals);
    if (ref_iv && ref_iv != ds->ov_intervals) free(ref_iv);
    return kept > 0;
}

/* CR11-W5: per-output patch targets of a DLPack launch. Output j is written in place only when the
 * plan has a patch table marking output j patchable, the caller buffer is cuMemAlloc-aligned,
 * resident on this device, and shares no byte with any input, other output, or plan REF_HANDLE. */
static const CUdeviceptr *dlp_cg_patch_dsts(RtState *st, const RtCompiledPlan *pl, int32_t n_in,
                                            RtSlot *const *in_ptrs, int32_t n_out, const RtDlPtrArg *outputs,
                                            const size_t *out_nbytes) {
    RtDlpackScratch *ds = dlp_ensure_scratch(st);
    if (!ds) return NULL;
    CUdeviceptr *dst = ds->patch_dst;
    if (n_out <= 0) return dst;
    if (n_out > RT_PLAN_MAX_IO) return NULL;
    memset(dst, 0, (size_t)n_out * sizeof(dst[0]));
    if (!pl || !pl->cg_patch || !pl->cg_patch->ok || n_in < 0 || n_in > RT_PLAN_MAX_IO) return dst;
    dlp_fill_in_ranges(ds->in_ranges, in_ptrs, n_in);
    for (int32_t j = 0; j < n_out; ++j) {
        ds->out_ranges[2 * j] = outputs[j].dev_ptr;
        ds->out_ranges[2 * j + 1] = (uint64_t)out_nbytes[j];
        ds->cand_mask[j] = dlp_cg_patch_out_ok(pl, j) ? 1u : 0u;
    }
    if (!dlp_resolve_disjoint_outputs(st, pl, ds, n_in, n_out)) return dst;
    for (int32_t j = 0; j < n_out; ++j) {
        if (ds->cand_mask[j] && rt_cgp_ptr_device(st, pl->cg_patch, (CUdeviceptr)outputs[j].dev_ptr, out_nbytes[j])) {
            dst[j] = (CUdeviceptr)outputs[j].dev_ptr;
        }
    }
    return dst;
}

/* Builds safe CG_PATCH output targets (patch_dst[j] = 0 falls back to staged copy) and final copy
 * destinations (copy_dst[j]) for REUSE_OUTS sharing dlp_cg_patch_dsts overlap & residency rules. */
static void dlp_cg_patch_reuse_slots(RtState *st, const RtCompiledPlan *pl, RtSlot *const *in_slots, int32_t n_in,
                                     RtSlot *const *reuse_slots, CUdeviceptr *patch_dst, CUdeviceptr *copy_dst) {
    int32_t n_out = pl ? (int32_t)pl->cg_n_out : 0, n_cand = 0, sole = -1;
    for (int32_t j = 0; j < n_out; ++j) { copy_dst[j] = reuse_slots[j]->dev_ptr; patch_dst[j] = 0; }
    if (n_out <= 0 || n_out > RT_PLAN_MAX_IO || !pl->cg_patch || !pl->cg_patch->ok ||
        n_in < 0 || n_in > RT_PLAN_MAX_IO) return;
    for (int32_t j = 0; j < n_out; ++j)
        if (dlp_cg_patch_out_ok(pl, j) && reuse_slots[j]->dev_ptr && reuse_slots[j]->nbytes > 0 &&
            dlp_as_ptr_aligned((uint64_t)reuse_slots[j]->dev_ptr, (uint64_t)reuse_slots[j]->nbytes, 256u)) { sole = j; ++n_cand; }
    if (n_cand == 0) return;
    if (n_cand == 1) {
        uint64_t b = (uint64_t)reuse_slots[sole]->dev_ptr, nb = (uint64_t)reuse_slots[sole]->nbytes;
        for (int32_t i = 0; i < n_in; ++i)
            if (dlp_as_ranges_overlap(b, nb, (uint64_t)in_slots[i]->dev_ptr, (uint64_t)in_slots[i]->nbytes)) return;
        for (int32_t j = 0; j < n_out; ++j)
            if (j != sole && dlp_as_ranges_overlap(b, nb, (uint64_t)reuse_slots[j]->dev_ptr, (uint64_t)reuse_slots[j]->nbytes)) return;
        if (!dlp_any_ref_overlaps_range(st, pl, b, (size_t)nb) &&
            (!reuse_slots[sole]->is_external || rt_cgp_ptr_device(st, pl->cg_patch, reuse_slots[sole]->dev_ptr, reuse_slots[sole]->nbytes)))
            patch_dst[sole] = reuse_slots[sole]->dev_ptr;
        return;
    }
    RtDlpackScratch *ds = dlp_ensure_scratch(st);
    if (!ds) return;
    dlp_fill_in_ranges(ds->in_ranges, in_slots, n_in);
    for (int32_t j = 0; j < n_out; ++j) {
        ds->out_ranges[2 * j] = (uint64_t)reuse_slots[j]->dev_ptr;
        ds->out_ranges[2 * j + 1] = (uint64_t)reuse_slots[j]->nbytes;
        ds->cand_mask[j] = dlp_cg_patch_out_ok(pl, j) ? 1u : 0u;
    }
    if (!dlp_resolve_disjoint_outputs(st, pl, ds, n_in, n_out)) return;
    for (int32_t j = 0; j < n_out; ++j)
        if (ds->cand_mask[j] && (!reuse_slots[j]->is_external || rt_cgp_ptr_device(st, pl->cg_patch, reuse_slots[j]->dev_ptr, reuse_slots[j]->nbytes)))
            patch_dst[j] = reuse_slots[j]->dev_ptr;
}

/* Validates output descriptors against captured plan output metadata before launching. */
static bool dlp_cg_check_outputs(const RtCompiledPlan *pl, int32_t n_out, const RtDlPtrArg *outputs,
                                 const size_t *out_nbytes, char *errbuf, size_t errsz) {
    for (int32_t j = 0; j < n_out; ++j) {
        if ((int)pl->cg_out_dtype[j] != outputs[j].dtype || pl->cg_out_numel[j] != outputs[j].numel ||
            pl->cg_out_nbytes[j] != out_nbytes[j]) {
            snprintf(errbuf, errsz, "output[%d] shape/dtype mismatch (plan numel=%" PRId64 " dt=%d)",
                     (int)j, pl->cg_out_numel[j], (int)pl->cg_out_dtype[j]);
            return false;
        }
        if (out_nbytes[j] > 0 && (!dlp_cg_out_ok(pl, (int)j) || outputs[j].dev_ptr == 0)) {
            snprintf(errbuf, errsz, "invalid CUDA Graph output buffer at %d", (int)j);
            return false;
        }
    }
    return true;
}

/* Copies plan CUDA Graph outputs directly into caller device pointers (skipping exact self-matches). */
static bool dlp_cg_copy_outputs_to_ptrs(RtState *st, RtCompiledPlan *pl,
                                        int32_t n_out, const RtDlPtrArg *outputs,
                                        const size_t *out_nbytes, char *errbuf, size_t errsz) {
    RtDlpackScratch *ds = dlp_ensure_scratch(st);
    if (!ds) return false;
    CUdeviceptr *dst = ds->copy_dst;
    if (!dlp_cg_check_outputs(pl, n_out, outputs, out_nbytes, errbuf, errsz)) return false;
    for (int32_t j = 0; j < n_out; ++j) dst[j] = (CUdeviceptr)outputs[j].dev_ptr;
    /* CR11-W5: outputs the graph wrote in place are skipped, duplicates read their owner's location. */
    return rt_plan_cg_copy_outputs_to(st, pl, dst);
}

/* Runs the steady-state CUDA Graph replay directly on caller_stream with zero sync when async. */
static int32_t dlp_cg_replay(RtState *st, RtCompiledPlan *pl, CUstream caller_stream,
                             RtSlot *const *in_ptrs, int32_t n_out, const RtDlPtrArg *outputs,
                             const size_t *out_nbytes, bool async, bool *fallback_eager) {
    *fallback_eager = false; char errcode[64] = {0}, errbuf[256] = {0};
    if (!dlp_cg_check_outputs(pl, n_out, outputs, out_nbytes, errbuf, sizeof(errbuf))) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s", errbuf);
    if (pl->cg_async_pending && !rt_plan_async_wait_stream(st, pl, caller_stream)) return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async join before replay failed");
    CUstream saved = st->cu.stream;
    st->cu.stream = caller_stream;
    RtPlanOptimTxn optim_txn = {0};
    int o_rc = rt_plan_optim_rounds_prepare(st, pl, &optim_txn, errcode, errbuf, sizeof(errbuf));
    if (o_rc == 0) { st->cu.stream = saved; return ffi_fail(RT_FFI_E_INVAL, "%s %s", errcode[0] ? errcode : "ERR_INVALID_ARG", errbuf); }
    if (o_rc < 0) { st->cu.stream = saved; *fallback_eager = true; return RT_FFI_OK; }
    bool launched = false;
    /* CR11-W5: patched inputs / outputs are bound to the caller's buffers instead of staged. */
    if (!rt_plan_cg_stage_io(st, pl, in_ptrs,
                             dlp_cg_patch_dsts(st, pl, pl->cg_n_in, in_ptrs, n_out, outputs, out_nbytes)))
        goto replay_fail;
    launched = true;
    if (st->cu.cuGraphLaunch(pl->cg_exec, caller_stream) != CUDA_SUCCESS) goto replay_fail;
    rt_plan_optim_rounds_apply(&optim_txn);
    if (!dlp_cg_copy_outputs_to_ptrs(st, pl, n_out, outputs, out_nbytes, errbuf, sizeof(errbuf))) goto replay_fail;
    st->cu.stream = saved;
    if (async) {
        st->cu.stream = caller_stream;
        rt_plan_async_mark(st, pl);
        st->cu.stream = saved;
    } else {
        if (!dlp_sync_stream(st, caller_stream)) {
            return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED cuStreamSynchronize after replay failed");
        }
        pl->cg_async_pending = false;
        pl->cg_async_stream = NULL;
        pl->cg_async_ev_recorded = false;
    }
    pl->cg_replays++;
    rt_plan_cg_track_ptrs(pl, in_ptrs, pl->cg_n_in);
    return RT_FFI_OK;

replay_fail:
    st->cu.stream = saved;
    (void)dlp_sync_stream(st, caller_stream);
    rt_plan_cg_destroy(st, pl);
    pl->cg_disabled = true;
    rt_plan_scratch_mark_dirty(pl);
    if (st->poisoned || (launched && pl->cg_mutates_ext)) {
        st->poisoned = true;
        return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED CUDA Graph replay failed");
    }
    *fallback_eager = true;
    return RT_FFI_OK;
}

/* Pre-arms RT_DLPACK_ARG_STATIC inputs via freestanding Typed Alien-S, skipping output overlaps. */
static void dlp_prearm_static_inputs(RtDlpackScratch *ds, RtCompiledPlan *pl, int32_t n_in,
                                     const RtDlPtrArg *inputs, const RtSlot *in_slots,
                                     int32_t n_out, const RtDlPtrArg *outputs,
                                     const size_t *out_nbytes) {
    if (!pl->cg_bind_enable || !ds || n_in <= 0) return;
    for (int32_t i = 0; i < n_in; ++i) {
        ds->in_ranges[2 * i] = inputs[i].dev_ptr;
        ds->in_ranges[2 * i + 1] = (uint64_t)in_slots[i].nbytes;
        ds->cand_mask[i] = ((inputs[i].flags & RT_DLPACK_ARG_STATIC) && !pl->cg_bind_never[i] &&
                            inputs[i].dev_ptr != 0u) ? 1u : 0u;
    }
    for (int32_t j = 0; j < n_out; ++j) {
        ds->out_ranges[2 * j] = outputs[j].dev_ptr;
        ds->out_ranges[2 * j + 1] = (uint64_t)out_nbytes[j];
    }
    if (dlp_as_plan_static_inputs(ds->in_ranges, n_in, ds->out_ranges, n_out, ds->cand_mask, ds->ov_intervals) <= 0) {
        return;
    }
    for (int32_t i = 0; i < n_in; ++i) {
        if (!ds->cand_mask[i]) continue;
        pl->cg_bind_want[i] = true;
        pl->cg_last_ptr[i] = (CUdeviceptr)inputs[i].dev_ptr;
        pl->cg_ptr_streak[i] = RT_PLAN_BIND_STREAK;
    }
}

/* Detaches captured register buffers into plan-owned cg_out_bufs and cg_scratch_bufs.
 * Returns false if scratch capacity RT_PLAN_MAX_CG_BUFS overflowed (overflowed buffers are freed via st). */
static bool dlp_cg_detach_buffers(RtState *st, RtCompiledPlan *pl, uint64_t *reg_h,
                                  RtSlot *const *in_ptrs, int32_t n_in) {
    RtDlpackScratch *ds = dlp_ensure_scratch(st);
    if (!ds) return false;
    int *detached_for_reg = ds->detached_for_reg;
    bool *is_out = ds->is_out;
    memset(is_out, 0, (size_t)pl->n_ops * sizeof(bool));
    for (int j = 0; j < pl->n_outputs; ++j) is_out[pl->out_regs[j]] = true;
    for (int i = 0; i < pl->n_ops; ++i) detached_for_reg[i] = -1;
    for (int j = 0; j < pl->n_outputs; ++j) {
        int ri = pl->out_regs[j];
        pl->cg_out_src[j] = j;
        if (detached_for_reg[ri] >= 0) {
            int src = detached_for_reg[ri];
            pl->cg_out_src[j] = src;
            pl->cg_out_bufs[j] = pl->cg_out_bufs[src];
            pl->cg_out_nbytes[j] = pl->cg_out_nbytes[src];
            pl->cg_out_numel[j] = pl->cg_out_numel[src];
            pl->cg_out_dtype[j] = pl->cg_out_dtype[src];
            pl->cg_out_bufs[j].dev_ptr = 0;
            pl->cg_out_bufs[j].alloc_bytes = 0;
            continue;
        }
        RtSlot *os = rt_lookup_handle(st, reg_h[ri]);
        if (os) {
            pl->cg_out_bufs[j].dev_ptr = os->dev_ptr;
            pl->cg_out_bufs[j].alloc_bytes = os->is_external ? 0 : os->alloc_bytes;
            pl->cg_out_nbytes[j] = os->nbytes;
            pl->cg_out_numel[j] = os->numel;
            pl->cg_out_dtype[j] = os->dtype;
            if (!os->is_external) { os->dev_ptr = 0; os->alloc_bytes = 0; os->nbytes = 0; }
            rt_free_slot_idx(st, rt_handle_slot(reg_h[ri]));
            detached_for_reg[ri] = j;
            reg_h[ri] = 0;
        }
    }
    pl->cg_n_out = pl->n_outputs;
    bool overflow = false;
    for (int i = 0; i < pl->n_ops; ++i) {
        if (is_out[i] || !reg_h[i]) continue;
        RtSlot *rs = rt_lookup_handle(st, reg_h[i]);
        if (rs) {
            if (!rs->is_external && rs->dev_ptr != 0) {
                if (pl->cg_n_scratch < RT_PLAN_MAX_CG_BUFS) {
                    pl->cg_scratch_bufs[pl->cg_n_scratch].dev_ptr = rs->dev_ptr;
                    pl->cg_scratch_bufs[pl->cg_n_scratch].alloc_bytes = rs->alloc_bytes;
                    pl->cg_n_scratch++;
                    rs->dev_ptr = 0; rs->alloc_bytes = 0; rs->nbytes = 0;
                } else {
                    overflow = true;
                }
            }
            rt_free_slot_idx(st, rt_handle_slot(reg_h[i]));
        }
        reg_h[i] = 0;
    }
    pl->cg_captured = true;
    pl->cg_tf32 = st->tf32;
    pl->cg_captures++;
    bool any_bound = false;
    for (int i = 0; i < pl->cg_n_in; ++i) any_bound = any_bound || pl->cg_in_bound[i];
    if (any_bound) pl->cg_binds++;
    pl->cg_bind_pending = false;
    rt_plan_cg_track_ptrs(pl, in_ptrs, n_in);
    return !overflow;
}

/* Restores st->cu_pool from saved_pool; frees isolated capture-pool blocks when safe (not poisoned). */
static void dlp_restore_pool(RtState *st, const CudaPoolEntry *saved_pool,
                             int saved_pool_len, size_t saved_pool_bytes, bool free_isolated) {
    if (free_isolated && !st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck) {
        for (int p = 0; p < st->cu_pool_len; ++p) {
            if (st->cu_pool[p].dev_ptr) (void)st->cu.cuMemFree_v2(st->cu_pool[p].dev_ptr);
        }
    }
    st->cu_pool_len = saved_pool_len;
    st->cu_pool_bytes = saved_pool_bytes;
    if (saved_pool_len > 0) memcpy(st->cu_pool, saved_pool, (size_t)saved_pool_len * sizeof(CudaPoolEntry));
}

/* Frees all remaining live handles in reg_h[0..n_ops) and clears them to 0. */
static void dlp_free_reg_handles(RtState *st, uint64_t *reg_h, int n_ops) {
    for (int i = 0; i < n_ops; ++i) {
        if (reg_h[i]) { rt_free_slot_idx(st, rt_handle_slot(reg_h[i])); reg_h[i] = 0; }
    }
}

/* Aborts capture preparation/instantiation, restores cu_pool & saved_stream, and sets fallback_eager. */
static int32_t dlp_cap_abort(RtState *st, RtCompiledPlan *pl, const CudaPoolEntry *saved_pool,
                             int saved_len, size_t saved_bytes, CUstream saved_stream,
                             bool free_iso, bool *fallback_eager, const char *poison_msg) {
    dlp_restore_pool(st, saved_pool, saved_len, saved_bytes, free_iso);
    (void)rt_plan_cg_destroy(st, pl);
    pl->cg_disabled = true;
    (void)dlp_switch_stream(st, saved_stream);
    *fallback_eager = !st->poisoned;
    return st->poisoned ? ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED %s", poison_msg) : RT_FFI_OK;
}

/* Captures pl into a CUDA Graph on the session's non-NULL private stream with per-op scratch
 * buffer reuse (isolating st->cu_pool so capture only allocates peak-simultaneous HBM), executes
 * the first launch, copies outputs into caller pointers, and joins once. */
static int32_t dlp_cg_capture_and_run(RtState *st, RtCompiledPlan *pl, CUstream caller_stream,
                                      int32_t n_in, const RtDlPtrArg *inputs, const RtSlot *in_slots,
                                      RtSlot *const *in_ptrs, int32_t n_out, const RtDlPtrArg *outputs,
                                      const size_t *out_nbytes, bool *fallback_eager) {
    RtDlpackScratch *ds = dlp_ensure_scratch(st);
    if (!ds) {
        *fallback_eager = false;
        return ffi_fail(RT_FFI_E_OOM, "ERR_OOM DLPack capture scratch allocation failed");
    }
    uint64_t *warm_reg_h = ds->cap_warm_reg_h;
    uint64_t *reg_h = ds->cap_reg_h;
    RtSlot *cap_in_slots = ds->cap_in_slots;
    RtSlot **cap_in_ptrs = ds->cap_in_ptrs;
    CudaPoolEntry *saved_pool = ds->saved_pool;
    *fallback_eager = false;

    CUstream cap_stream = st->dlpack_stream_active && st->dlpack_saved_stream ? st->dlpack_saved_stream : st->cu.stream;
    if (cap_stream == NULL) { *fallback_eager = true; return RT_FFI_OK; }
    if (!dlp_sync_stream(st, caller_stream)) {
        return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED sync caller_stream before capture failed");
    }
    CUstream saved_stream = st->cu.stream;
    if (!dlp_switch_stream(st, cap_stream)) { *fallback_eager = true; return RT_FFI_OK; }

    for (int i = 0; i < pl->n_ops; ++i) ds->plan_op_kinds[i] = (int32_t)pl->ops[i].kind;
    int32_t op_mask = dlp_as_classify_plan_ops(ds->plan_op_kinds, pl->n_ops);
    if (op_mask & 4) (void)rt_cuda_cast_ensure(st);
    char ec[64] = {0}, eb[256] = {0};
    if (((op_mask & 1) && !rt_cuda_plan_ops_ready(st, ec, eb, sizeof(eb))) ||
        ((op_mask & 8) && !rt_cuda_ensure_optim_mod(st, ec, eb, sizeof(eb))) ||
        ((op_mask & 2) && !rt_cuda_ensure_plan_recsys_mod(st, ec, eb, sizeof(eb)))) {
        (void)dlp_switch_stream(st, saved_stream);
        pl->cg_disabled = true;
        *fallback_eager = true;
        return RT_FFI_OK;
    }

    if (pl->cg_async_pending && !rt_plan_async_wait_stream(st, pl, cap_stream)) { (void)dlp_switch_stream(st, saved_stream); return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async join before capture failed"); }
    RtPlanOptimTxn cap_optim_txn = {0};
    { int o_rc = rt_plan_optim_rounds_prepare(st, pl, &cap_optim_txn, ec, eb, sizeof(eb));
      if (o_rc == 0) { (void)dlp_switch_stream(st, saved_stream); return ffi_fail(RT_FFI_E_INVAL, "%s %s", ec[0] ? ec : "ERR_INVALID_ARG", eb); }
      if (o_rc < 0) { (void)dlp_switch_stream(st, saved_stream); *fallback_eager = true; return RT_FFI_OK; } }
    if (!rt_plan_cg_destroy(st, pl) || st->poisoned) { (void)dlp_switch_stream(st, saved_stream); pl->cg_disabled = true; return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED destroy prior graph before capture failed"); }
    dlp_prearm_static_inputs(ds, pl, n_in, inputs, in_slots, n_out, outputs, out_nbytes);
    bool prep_ok = rt_plan_cg_reserve_quarantine(pl, 3u + (size_t)n_in + (size_t)pl->n_outputs + (size_t)pl->n_ops) &&
                   rt_streams_drain_all(st, false);
    for (int i = 0; i < n_in && prep_ok; ++i) prep_ok = rt_plan_cg_prepare_input(st, pl, i, in_ptrs[i]);
    if (prep_ok && rt_cuda_sync(st) != CUDA_SUCCESS) prep_ok = false;

    /* Isolate st->cu_pool during warm-up + capture so intermediate buffers are reused in-stream
     * (10x-40x lower HBM on deep models) and every captured scratch buffer belongs strictly to pl. */
    int saved_pool_len = st->cu_pool_len;
    size_t saved_pool_bytes = st->cu_pool_bytes;
    if (saved_pool_len > 0) memcpy(saved_pool, st->cu_pool, (size_t)saved_pool_len * sizeof(CudaPoolEntry));
    st->cu_pool_len = 0;
    st->cu_pool_bytes = 0;

    if (prep_ok) {
        memset(warm_reg_h, 0, (size_t)pl->n_ops * sizeof(uint64_t));
        bool warm_ok = true;
        st->plan_warmup_dry = true;
        st->plan_pool_limit = RT_MAX_POOL;
        for (int i = 0; i < pl->n_ops && warm_ok; ++i) {
            uint64_t woh = 0;
            ec[0] = '\0'; eb[0] = '\0';
            if (!rt_plan_exec_op(st, &pl->ops[i], warm_reg_h, in_ptrs, &woh, NULL, NULL, ec, eb, sizeof(eb))) {
                warm_ok = false; break;
            }
            warm_reg_h[i] = woh;
            for (int j = pl->expire_head[i]; j >= 0; j = pl->expire_next[j]) {
                if (warm_reg_h[j]) { rt_free_slot_idx(st, rt_handle_slot(warm_reg_h[j])); warm_reg_h[j] = 0; }
            }
        }
        st->plan_warmup_dry = false;
        /* Always drain cap_stream before freeing warm-up buffers (prevents GPU UAF on mid-warmup error). */
        if (rt_cuda_sync(st) != CUDA_SUCCESS) {
            st->poisoned = true;
            warm_ok = false;
        }
        dlp_free_reg_handles(st, warm_reg_h, pl->n_ops);
        st->plan_pool_limit = 0;
        if (!warm_ok || st->poisoned || !rt_plan_zero_once_reset(st, pl)) prep_ok = false;
    }
    if (!prep_ok) {
        return dlp_cap_abort(st, pl, saved_pool, saved_pool_len, saved_pool_bytes, saved_stream,
                             true, fallback_eager, "capture warm-up failed");
    }

    for (int i = 0; i < n_in; ++i) {
        cap_in_slots[i] = *in_ptrs[i];
        cap_in_slots[i].dev_ptr = pl->cg_in_ptrs[i];
        if (!pl->cg_in_bound[i]) cap_in_slots[i].alloc_bytes = pl->cg_in_bufs[i].alloc_bytes;
        cap_in_slots[i].host_ptr = NULL;
        cap_in_slots[i].is_cuda = true;
        cap_in_slots[i].in_use = true;
        cap_in_ptrs[i] = &cap_in_slots[i];
    }
    memset(reg_h, 0, (size_t)pl->n_ops * sizeof(uint64_t));
    if (st->cu.cuStreamBeginCapture_v2(cap_stream, CU_STREAM_CAPTURE_MODE_THREAD_LOCAL) != CUDA_SUCCESS) {
        dlp_restore_pool(st, saved_pool, saved_pool_len, saved_pool_bytes, true);
        (void)rt_plan_cg_destroy(st, pl);
        pl->cg_disabled = true;
        (void)dlp_switch_stream(st, saved_stream);
        *fallback_eager = true;
        return RT_FFI_OK;
    }
    st->cu.is_capturing = true;
    st->plan_own_capture = true;
    st->cu.cap_origin_stream = cap_stream;
    st->cu.cap_origin_sid = rt_streams_get_active_sid(st);
    st->plan_pool_limit = RT_MAX_POOL;
    rt_cg_alloc_log_set(st, pl->cg_patch_enable); /* CR11-W5 */
    bool cap_ok = true;
    for (int i = 0; i < pl->n_ops; ++i) {
        uint64_t oh = 0;
        ec[0] = '\0'; eb[0] = '\0';
        bool ok = rt_plan_exec_op(st, &pl->ops[i], reg_h, cap_in_ptrs, &oh, NULL, NULL, ec, eb, sizeof(eb));
        reg_h[i] = (ok || rt_lookup_handle(st, oh)) ? oh : 0;
        if (!ok || !oh || st->poisoned) { cap_ok = false; break; }
        for (int j = pl->expire_head[i]; j >= 0; j = pl->expire_next[j]) {
            if (reg_h[j]) { rt_free_slot_idx(st, rt_handle_slot(reg_h[j])); reg_h[j] = 0; }
        }
    }
    st->plan_pool_limit = 0;
    CUgraph graph = NULL;
    CUresult eres = st->cu.cuStreamEndCapture(cap_stream, &graph);
    bool unjoined_clean = false;
    bool ended = rt_cgraph_confirm_capture_ended(st, cap_stream, eres, &unjoined_clean);
    if (!ended) {
        if (graph) st->cu.cuGraphDestroy(graph);
        st->poisoned = true;
        st->cu.capture_stuck = true;
        st->plan_own_capture = false;
        rt_cg_alloc_log_set(st, false);
        dlp_free_reg_handles(st, reg_h, pl->n_ops);
        dlp_restore_pool(st, saved_pool, saved_pool_len, saved_pool_bytes, false);
        pl->cg_disabled = true;
        st->cu.stream = saved_stream;
        *fallback_eager = false;
        return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED capture failed without confirmed exit");
    }
    st->cu.is_capturing = false;
    st->cu.capture_stuck = false;
    st->cu.cap_origin_stream = NULL;
    st->cu.cap_origin_sid = 0;
    st->plan_own_capture = false;
    CUgraphExec exec = NULL;
    if (cap_ok && eres == CUDA_SUCCESS && graph && st->n_deferred_frees == 0) {
        if (st->cu.cuGraphInstantiateWithFlags(&exec, graph, 0ULL) != CUDA_SUCCESS) exec = NULL;
    }
    /* CR11-W5: a patch-enabled plan keeps the template for its node handles (rt_plan_cg_patch_attach). */
    if (graph && (!exec || !pl->cg_patch_enable)) {
        st->cu.cuGraphDestroy(graph);
        graph = NULL;
    }
    if (!exec) {
        rt_cg_alloc_log_set(st, false);
        rt_cgraph_drain_deferred_frees(st, 0);
        dlp_free_reg_handles(st, reg_h, pl->n_ops);
        return dlp_cap_abort(st, pl, saved_pool, saved_pool_len, saved_pool_bytes, saved_stream,
                             true, fallback_eager, "capture failed");
    }

    rt_plan_cg_set_exec(st, pl, exec);
    bool scratch_overflow = !dlp_cg_detach_buffers(st, pl, reg_h, in_ptrs, n_in);
    rt_plan_cg_patch_attach(st, pl, graph); /* CR11-W5: takes the template graph, closes the log */
    /* Transfer all recycled scratch blocks from our isolated capture pool into pl->cg_scratch_bufs. */
    for (int p = 0; p < st->cu_pool_len; ++p) {
        if (!st->cu_pool[p].dev_ptr) continue;
        if (pl->cg_n_scratch < RT_PLAN_MAX_CG_BUFS) {
            pl->cg_scratch_bufs[pl->cg_n_scratch].dev_ptr = st->cu_pool[p].dev_ptr;
            pl->cg_scratch_bufs[pl->cg_n_scratch].alloc_bytes = st->cu_pool[p].alloc_bytes;
            pl->cg_n_scratch++;
            st->cu_pool[p].dev_ptr = 0;
        } else {
            scratch_overflow = true;
        }
    }
    dlp_restore_pool(st, saved_pool, saved_pool_len, saved_pool_bytes, scratch_overflow);
    if (!scratch_overflow &&
        !rt_plan_cg_reserve_quarantine(pl, 3u + (size_t)pl->cg_n_in + (size_t)pl->cg_n_out + (size_t)pl->cg_n_scratch))
        scratch_overflow = true;
    if (scratch_overflow) {
        (void)rt_plan_cg_destroy(st, pl);
        pl->cg_disabled = true;
        (void)dlp_switch_stream(st, saved_stream);
        *fallback_eager = !st->poisoned;
        return st->poisoned ? ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED capture scratch overflow") : RT_FFI_OK;
    }

    ec[0] = '\0'; eb[0] = '\0';
    if (!rt_plan_flush_adamw_descs(st, pl, ec, eb, sizeof(eb))) {
        (void)rt_plan_cg_destroy(st, pl);
        pl->cg_disabled = true;
        (void)dlp_switch_stream(st, saved_stream);
        return ffi_fail(st->poisoned ? RT_FFI_E_POISONED : RT_FFI_E_CUDA,
                        "ERR_CUDA %s", eb[0] ? eb : "ADAMW_MULTI_STEP descriptor flush failed");
    }

    eb[0] = '\0';
    if (!dlp_cg_check_outputs(pl, n_out, outputs, out_nbytes, eb, sizeof(eb))) {
        (void)dlp_switch_stream(st, saved_stream);
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s", eb);
    }
    bool launched = rt_plan_cgp_bind(st, pl, in_ptrs, dlp_cg_patch_dsts(st, pl, n_in, in_ptrs, n_out, outputs, out_nbytes)) &&
                    st->cu.cuGraphLaunch(pl->cg_exec, cap_stream) == CUDA_SUCCESS;
    if (launched) rt_plan_optim_rounds_apply(&cap_optim_txn);
    bool run_ok = launched && dlp_cg_copy_outputs_to_ptrs(st, pl, n_out, outputs, out_nbytes, eb, sizeof(eb)) && rt_cuda_sync(st) == CUDA_SUCCESS;
    if (run_ok) rt_plan_cgp_release(st, pl); /* CR11-W5 */
    (void)dlp_switch_stream(st, saved_stream);
    if (!run_ok) {
        if (launched && pl->cg_mutates_ext) st->poisoned = true;
        (void)rt_plan_cg_destroy(st, pl);
        pl->cg_disabled = true;
        return ffi_fail(st->poisoned ? RT_FFI_E_POISONED : RT_FFI_E_CUDA,
                        st->poisoned ? "ERR_SESSION_POISONED mutating graph failed after launch" : "ERR_CUDA first CUDA Graph launch after capture failed");
    }
    return RT_FFI_OK;
}

/* Queries current device free VRAM via the per-session cuMemGetInfo_v2 pointer without syncing. */
static bool dlp_cuda_free_vram(RtState *st, size_t *out_free) {
    if (!st->is_cuda || !st->cu.loaded || !st->cu.cuMemGetInfo_v2) return false;
    size_t free_b = 0, total_b = 0;
    if (st->cu.cuMemGetInfo_v2(&free_b, &total_b) != CUDA_SUCCESS) return false;
    *out_free = free_b;
    return true;
}

/* Decides whether cu_pool should be trimmed via freestanding Typed Alien-S policy leaf. */
static bool dlp_should_trim_pool(RtState *st, size_t *out_target_cap) {
    uint64_t caps[3] = {0, 0, 0};
    int32_t dec = dlp_as_pool_trim_decision((uint64_t)st->cu_pool_bytes, getenv("ALIEN_ML_CUDA_POOL_MAX_MB"),
                                            getenv("ALIEN_ML_CUDA_POOL_MIN_FREE_MB"), (uint64_t)SIZE_MAX, caps);
    if (dec <= 0) return false;
    *out_target_cap = (size_t)caps[0];
    if (dec == 1) return true;
    size_t free_b = 0;
    return !dlp_cuda_free_vram(st, &free_b) || (uint64_t)free_b < caps[1];
}

/* Records runtime-owned CUevent on caller_stream so future cross-stream syncs stay valid even if
 * the caller destroys caller_stream. Falls back to synchronous stream drain if event recording fails. */
static bool dlp_mark_pool_event(RtState *st, CUstream caller_stream) {
    if (!st->is_cuda || st->cu_pool_len == 0) return true;
    if (!st->dlpack_pool_ev && st->cu.cuEventCreate) {
        /* CU_EVENT_DISABLE_TIMING = 2 */
        if (st->cu.cuEventCreate(&st->dlpack_pool_ev, 2u) != CUDA_SUCCESS) st->dlpack_pool_ev = NULL;
    }
    if (st->dlpack_pool_ev && st->cu.cuEventRecord &&
        st->cu.cuEventRecord(st->dlpack_pool_ev, caller_stream) == CUDA_SUCCESS) {
        st->dlpack_pool_stream = caller_stream;
        st->dlpack_pool_ev_pending = true;
        return true;
    }
    st->dlpack_pool_ev_pending = false;
    return dlp_sync_stream(st, caller_stream);
}

/* Evicts largest cached CUDA pool blocks down to cap_bytes after draining all streams. */
static bool dlp_trim_pool_to_cap(RtState *st, size_t cap_bytes) {
    if (!st->is_cuda || st->cu.is_capturing || st->cu_pool_bytes <= cap_bytes || st->cu_pool_len == 0) return true;
    if (!rt_streams_drain_all(st, false)) return false;
    while (st->cu_pool_len > 0 && st->cu_pool_bytes > cap_bytes) {
        int best = 0;
        for (int i = 1; i < st->cu_pool_len; ++i) {
            if (st->cu_pool[i].alloc_bytes > st->cu_pool[best].alloc_bytes) best = i;
        }
        CUdeviceptr p = st->cu_pool[best].dev_ptr;
        size_t ab = st->cu_pool[best].alloc_bytes;
        st->cu_pool[best] = st->cu_pool[st->cu_pool_len - 1];
        st->cu_pool_len--;
        st->cu_pool_bytes = (st->cu_pool_bytes >= ab) ? (st->cu_pool_bytes - ab) : 0;
        if (p) (void)st->cu.cuMemFree_v2(p);
    }
    return true;
}

typedef bool (*RtDlpRefHandleVisitor)(uint64_t handle, void *ctx);

/* Authoritative REF_HANDLE walker matching rt_plan_ref_handles_live: visits op->refs[0..7],
 * POP_ADAMW_MULTI state_ref + refs[0..4*k-1], and POP_KERNEL_LAUNCH pointer args. Stops early
 * and returns false as soon as visit(handle, ctx) returns false; returns true if all visited. */
static bool dlp_walk_plan_ref_handles(const RtCompiledPlan *pl, RtDlpRefHandleVisitor visit, void *ctx) {
    for (int i = 0; i < pl->n_ops; ++i) {
        const RtPlanOp *op = &pl->ops[i];
        for (int r = 0; r < (int)(sizeof(op->refs) / sizeof(op->refs[0])); ++r) {
            if (op->refs[r].kind == REF_HANDLE && !visit(op->refs[r].handle, ctx)) return false;
        }
        if (rt_plan_is_multi_op(op->kind) && op->adamw_multi) {
            const struct RtPlanAdamwMulti *am = op->adamw_multi;
            if (am->state_ref.kind == REF_HANDLE && !visit(am->state_ref.handle, ctx)) return false;
            if (am->refs) {
                for (int t = 0; t < am->nrefs; ++t) {
                    if (am->refs[t].kind == REF_HANDLE && !visit(am->refs[t].handle, ctx)) return false;
                }
            }
        }
        if (op->kind == POP_KERNEL_LAUNCH && op->klaunch) {
            for (int a = 0; a < op->klaunch->nargs; ++a) {
                const RtPlanKernelArg *pa = &op->klaunch->args[a];
                if ((pa->arg_kind == 1 || pa->arg_kind == 2) && pa->ref.kind == REF_HANDLE &&
                    !visit(pa->ref.handle, ctx)) {
                    return false;
                }
            }
        }
    }
    return true;
}

typedef struct {
    RtState *st;
    uint64_t base;
    size_t nbytes;
    uint32_t seen_gen;
    bool hit;
} RtDlpRefProbeCtx;

/* Visitor for dlp_any_ref_overlaps_range: marks hit and stops early on first overlapping CUDA ref. */
static bool dlp_ref_probe_visit(uint64_t handle, void *vctx) {
    RtDlpRefProbeCtx *ctx = (RtDlpRefProbeCtx *)vctx;
    if (handle == 0u) return true;
    RtSlot *hs = rt_lookup_any(ctx->st, handle);
    if (!hs || !hs->is_cuda || hs->nbytes == 0u || hs->dev_ptr == 0u) return true;
    if (hs->dlp_ref_seen == ctx->seen_gen) return true;
    hs->dlp_ref_seen = ctx->seen_gen;
    if (dlp_ranges_overlap(ctx->base, ctx->nbytes, (uint64_t)hs->dev_ptr, hs->nbytes)) {
        ctx->hit = true;
        return false;
    }
    return true;
}

/* Single-candidate sparse probe: returns true iff any live CUDA REF_HANDLE in pl overlaps
 * [base, base + nbytes), deduplicating slots in O(1) with zero sorting and zero heap allocation. */
static bool dlp_any_ref_overlaps_range(RtState *st, const RtCompiledPlan *pl,
                                       uint64_t base, size_t nbytes) {
    if (!st || !pl || pl->n_ops <= 0 || base == 0u || nbytes == 0u) return false;
    RtDlpRefProbeCtx ctx;
    ctx.st = st;
    ctx.base = base;
    ctx.nbytes = nbytes;
    ctx.seen_gen = rt_state_next_dlp_ref_gen(st);
    ctx.hit = false;
    (void)dlp_walk_plan_ref_handles(pl, dlp_ref_probe_visit, &ctx);
    return ctx.hit;
}

/* Appends a live CUDA REF_HANDLE byte range to *buf, compacting via freestanding Typed Alien-S before growing. */
static bool dlp_push_ref_interval(uint64_t base, size_t nbytes, RtDlpInterval *inline_buf,
                                  RtDlpInterval **buf, size_t *n, size_t *cap) {
    if (*n == *cap) {
        uint64_t cur_n = (uint64_t)*n, new_cap = 0u;
        uint64_t bytes = dlp_as_ref_compact_cap(*buf, &cur_n, (uint64_t)*cap, &new_cap);
        *n = (size_t)cur_n;
        if (bytes == UINT64_MAX) return false;
        if (bytes > 0u) {
            if (RT_SCRATCH_OOM_HIT(11)) return false;
            RtDlpInterval *nb = (*buf == inline_buf) ? (RtDlpInterval *)malloc((size_t)bytes)
                                                     : (RtDlpInterval *)realloc(*buf, (size_t)bytes);
            if (!nb) return false;
            if (*buf == inline_buf && *n > 0u) memcpy(nb, inline_buf, *n * sizeof(RtDlpInterval));
            *buf = nb;
            *cap = (size_t)new_cap;
        }
    }
    (*buf)[(*n)++] = (RtDlpInterval){ base, dlp_interval_last(base, nbytes), -1 };
    return true;
}

typedef struct {
    RtState *st;
    RtDlpInterval *inline_buf;
    RtDlpInterval *buf;
    size_t n;
    size_t cap;
    uint32_t seen_gen;
} RtDlpRefCollectCtx;

/* Visitor for dlp_collect_merged_ref_ranges_ex: deduplicates and appends each live CUDA ref range. */
static bool dlp_ref_collect_visit(uint64_t handle, void *vctx) {
    RtDlpRefCollectCtx *ctx = (RtDlpRefCollectCtx *)vctx;
    if (handle == 0u) return true;
    RtSlot *hs = rt_lookup_any(ctx->st, handle);
    if (!hs || !hs->is_cuda || hs->nbytes == 0u || hs->dev_ptr == 0u) return true;
    if (hs->dlp_ref_seen == ctx->seen_gen) return true;
    hs->dlp_ref_seen = ctx->seen_gen;
    return dlp_push_ref_interval((uint64_t)hs->dev_ptr, hs->nbytes,
                                 ctx->inline_buf, &ctx->buf, &ctx->n, &ctx->cap);
}

/* Collects all live CUDA REF_HANDLE byte ranges referenced by pl, deduplicating repeated live
 * slots in unlimited O(1) via RtSlot.dlp_ref_seen, sorting, and merging them into disjoint sorted
 * intervals. Uses inline_buf up to inline_cap entries (compacting in place before growing); on OOM
 * frees any heap buffer and returns false (fail closed). */
static bool dlp_collect_merged_ref_ranges_ex(RtState *st, const RtCompiledPlan *pl,
                                             RtDlpInterval *inline_buf, size_t inline_cap,
                                             RtDlpInterval **out_buf, size_t *out_count) {
    if (!st || !pl || pl->n_ops <= 0) {
        *out_buf = inline_buf;
        *out_count = 0u;
        return true;
    }
    RtDlpRefCollectCtx ctx;
    ctx.st = st;
    ctx.inline_buf = inline_buf;
    ctx.buf = inline_buf;
    ctx.n = 0u;
    ctx.cap = inline_cap;
    ctx.seen_gen = rt_state_next_dlp_ref_gen(st);
    if (!dlp_walk_plan_ref_handles(pl, dlp_ref_collect_visit, &ctx)) {
        if (ctx.buf != inline_buf) free(ctx.buf);
        *out_buf = NULL;
        *out_count = 0u;
        return false;
    }
    dlp_sort_intervals(ctx.buf, ctx.n);
    *out_buf = ctx.buf;
    *out_count = dlp_merge_sorted_intervals(ctx.buf, ctx.n);
    return true;
}

/* Production wrapper reusing ds->ov_intervals (8,192 inline slots; zero heap allocation up to
 * 8,192 distinct live CUDA REF_HANDLE slots once ds->ov_hit has been populated). */
static bool dlp_collect_merged_ref_ranges(RtState *st, const RtCompiledPlan *pl, RtDlpackScratch *ds,
                                          RtDlpInterval **out_buf, size_t *out_count) {
    return dlp_collect_merged_ref_ranges_ex(st, pl, ds->ov_intervals,
                                            sizeof(ds->ov_intervals) / sizeof(ds->ov_intervals[0]),
                                            out_buf, out_count);
}

/* Executes pl eagerly on caller_stream (CUDA) or host (CPU), writing non-overlapping 256B-aligned
 * CUDA plan outputs directly into caller device pointers with zero D2D copy and bounded cu_pool. */
static int32_t dlp_exec_eager(RtState *st, RtCompiledPlan *pl, CUstream caller_stream,
                              int32_t n_in, RtSlot *const *in_ptrs, int32_t n_out,
                              const RtDlPtrArg *outputs, const size_t *out_nbytes, bool async) {
    RtDlpackScratch *ds = dlp_ensure_scratch(st);
    if (!ds) return ffi_fail(RT_FFI_E_OOM, "ERR_OOM DLPack eager scratch allocation failed");
    uint64_t *reg_h = ds->eager_reg_h;
    int32_t *reg_to_out = ds->eager_reg_to_out;
    memset(reg_h, 0, (size_t)pl->n_ops * sizeof(uint64_t));
    if (st->is_cuda && pl->cg_async_pending && !rt_plan_async_wait_stream(st, pl, caller_stream)) {
        return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED async join before eager failed");
    }
    if (st->is_cuda && st->dlpack_pool_ev_pending && !rt_dlpack_pool_wait_stream(st, caller_stream)) {
        return ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED pool event join before eager failed");
    }
    if (st->is_cuda) {
        for (int i = 0; i < pl->n_ops; ++i) reg_to_out[i] = -1;
        dlp_fill_in_ranges(ds->in_ranges, in_ptrs, n_in);
        for (int32_t j = 0; j < n_out; ++j) {
            int ri = pl->out_regs[j];
            ds->out_ranges[2 * j] = outputs[j].dev_ptr;
            ds->out_ranges[2 * j + 1] = (uint64_t)out_nbytes[j];
            ds->cand_mask[j] = (ri >= 0 && ri < pl->n_ops && dlp_as_can_direct_output_op((int32_t)pl->ops[ri].kind)) ? 1u : 0u;
        }
        if (dlp_resolve_disjoint_outputs(st, pl, ds, n_in, n_out)) {
            for (int32_t j = 0; j < n_out; ++j) {
                int ri = pl->out_regs[j];
                if (ds->cand_mask[j] && reg_to_out[ri] < 0) reg_to_out[ri] = j;
            }
        }
    }
    CUstream saved_stream = st->is_cuda ? st->cu.stream : NULL;
    if (st->is_cuda && !dlp_switch_stream(st, caller_stream)) {
        return ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cublasSetStream failed for caller stream");
    }
    char ec[64] = {0}, eb[256] = {0};
    int32_t rc = RT_FFI_OK;
    if (st->is_cuda) {
        st->dlpack_eager_stream = caller_stream;
        st->dlpack_eager_active = true;
    }
    bool mutated_ext = false;
    for (int i = 0; i < pl->n_ops; ++i) {
        uint64_t oh = 0;
        ec[0] = '\0'; eb[0] = '\0';
        if (st->is_cuda && reg_to_out[i] >= 0) {
            int32_t oj = reg_to_out[i];
            st->dlpack_out_target_ptr = (CUdeviceptr)outputs[oj].dev_ptr;
            st->dlpack_out_target_bytes = out_nbytes[oj];
            st->dlpack_out_target_dtype = (RtDtype)outputs[oj].dtype;
            st->dlpack_out_target_armed = true;
        }
        bool ok = rt_plan_exec_op(st, &pl->ops[i], reg_h, in_ptrs, &oh, &mutated_ext, NULL, ec, eb, sizeof(eb));
        st->dlpack_out_target_armed = false;
        reg_h[i] = (ok || rt_lookup_handle(st, oh)) ? oh : 0;
        if (!ok || !oh || st->poisoned) {
            if (mutated_ext) st->poisoned = true;
            rc = ffi_fail(st->poisoned ? RT_FFI_E_POISONED : ffi_gpu_code_status(ec[0] ? ec : "ERR_INTERNAL"),
                          "%s op %d: %s", st->poisoned ? "ERR_SESSION_POISONED" : (ec[0] ? ec : "ERR_INTERNAL"),
                          i, eb[0] ? eb : "plan op failed");
            break;
        }
        /* Safe on both CPU and single-stream in-order CUDA: expired intermediates recycle via cu_pool. */
        for (int j = pl->expire_head[i]; j >= 0; j = pl->expire_next[j]) {
            if (reg_h[j]) { rt_free_slot_idx(st, rt_handle_slot(reg_h[j])); reg_h[j] = 0; }
        }
    }
    if (rc == RT_FFI_OK) {
        for (int32_t j = 0; j < n_out; ++j) {
            RtSlot *os = rt_lookup_handle(st, reg_h[pl->out_regs[j]]);
            if (!os || (int)os->dtype != outputs[j].dtype || os->numel != outputs[j].numel ||
                os->nbytes != out_nbytes[j]) {
                rc = ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG eager output[%d] mismatch", (int)j);
                break;
            }
            if (out_nbytes[j] == 0) continue;
            if (st->is_cuda) {
                if (os->dev_ptr == (CUdeviceptr)outputs[j].dev_ptr) continue;
                if (st->cu.cuMemcpyDtoDAsync_v2((CUdeviceptr)outputs[j].dev_ptr, os->dev_ptr,
                                                out_nbytes[j], caller_stream) != CUDA_SUCCESS) {
                    rc = ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA eager output D2D copy failed");
                    break;
                }
            } else {
                void *dst = (void *)(uintptr_t)outputs[j].dev_ptr;
                if (dst != os->host_ptr) memmove(dst, os->host_ptr, out_nbytes[j]);
            }
        }
    }
    if (rc != RT_FFI_OK && mutated_ext) {
        st->poisoned = true;
        rc = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED eager plan failed after mutating external state");
    }
    dlp_free_reg_handles(st, reg_h, pl->n_ops);
    if (st->is_cuda) {
        st->dlpack_eager_active = false;
        st->dlpack_eager_stream = NULL;
        if (!async || rc != RT_FFI_OK) {
            if (!dlp_sync_stream(st, caller_stream) && rc == RT_FFI_OK) {
                rc = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED eager stream sync failed");
            }
            if (!st->poisoned) {
                st->dlpack_pool_ev_pending = false;
                if (pl->cg_async_pending && pl->cg_async_stream == caller_stream) {
                    pl->cg_async_pending = false;
                    pl->cg_async_stream = NULL;
                    pl->cg_async_ev_recorded = false;
                }
            }
        } else if (st->cu_pool_len > 0) {
            if (!dlp_mark_pool_event(st, caller_stream)) {
                rc = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED pool event record failed");
            }
        }
        size_t cap_bytes = 0;
        if (dlp_should_trim_pool(st, &cap_bytes)) {
            if (!dlp_trim_pool_to_cap(st, cap_bytes) && rc == RT_FFI_OK) {
                rc = ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED CUDA pool trim failed");
            }
        }
        (void)dlp_switch_stream(st, saved_stream);
    }
    if (rc == RT_FFI_OK) pl->run_count++;
    return rc;
}

/* Shared session-entry helpers (enter + poison check, and optional read-only plan lookup). */
static int32_t dlp_enter_live(RtFfiState *handle, RtState **out_st) {
    int32_t rc = ffi_enter(handle, false, out_st);
    if (rc != RT_FFI_OK) return rc;
    rc = ffi_check_poison(*out_st);
    return rc != RT_FFI_OK ? ffi_leave(rc) : RT_FFI_OK;
}

static int32_t dlp_enter_plan(RtFfiState *handle, int64_t plan_id, bool ro, RtState **out_st, RtCompiledPlan **out_pl) {
    int32_t rc = ro ? ffi_enter_ex(handle, true, false, out_st) : dlp_enter_live(handle, out_st);
    if (rc != RT_FFI_OK) return rc;
    *out_pl = (plan_id >= INT_MIN && plan_id <= INT_MAX) ? rt_plan_lookup(*out_st, (int)plan_id) : NULL;
    return *out_pl ? RT_FFI_OK : ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG unknown plan_id"));
}

/* -------------------------------------------------------------------------
 * Public Exported DLPack / Raw-CUdeviceptr / Caller-Stream API
 * ------------------------------------------------------------------------- */

RT_FFI_API uint32_t alien_ml_dlpack_abi_version(void) { return RT_DLPACK_ABI_VERSION; }

RT_FFI_API int32_t alien_ml_dlpack_set_stream(RtFfiState *handle, uint64_t cu_stream) {
    RtState *st = NULL;
    int32_t rc = dlp_enter_live(handle, &st);
    if (rc != RT_FFI_OK) return rc;
    if (!st->is_cuda || !st->cu.loaded) return ffi_leave(RT_FFI_OK);
    if (st->cu.is_capturing) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE cannot switch stream during capture"));
    }
    if (st->cu.async_dma_pending && !rt_cuda_drain_async_dma(st)) {
        return ffi_leave(ffi_fail(st->poisoned ? RT_FFI_E_POISONED : RT_FFI_E_UNSUPPORTED,
                                  "%s failed to drain pending async DMA before stream switch",
                                  st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CAPTURE"));
    }
    CUstream target = NULL, next_saved = st->dlpack_saved_stream;
    bool next_active = st->dlpack_stream_active;
    if (cu_stream == RT_DLPACK_STREAM_RESTORE) {
        if (!st->dlpack_stream_active) return ffi_leave(RT_FFI_OK);
        target = st->dlpack_saved_stream;
        next_active = false;
    } else {
        if (!st->dlpack_stream_active) { next_saved = st->cu.stream; next_active = true; }
        target = (CUstream)(uintptr_t)cu_stream;
    }
    if (!dlp_switch_stream(st, target)) return ffi_leave(ffi_fail(RT_FFI_E_CUDA, "ERR_CUDA cublasSetStream failed"));
    st->dlpack_saved_stream = next_saved;
    st->dlpack_stream_active = next_active;
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_dlpack_get_stream(RtFfiState *handle, uint64_t *out_cu_stream) {
    if (out_cu_stream == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL out_cu_stream");
    RtState *st = NULL;
    int32_t rc = ffi_enter_ex(handle, true, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_cu_stream = (st->is_cuda && st->cu.loaded) ? (uint64_t)(uintptr_t)st->cu.stream : 0u;
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_dlpack_wrap_cuda(RtFfiState *handle, int32_t dtype, uint64_t dev_ptr, int64_t numel,
                                             uint64_t *out_h) {
    if (out_h == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL out_h");
    if (dtype < 0 || dtype > (int32_t)DT_U8) return ffi_fail(RT_FFI_E_DTYPE, "ERR_BAD_DTYPE unknown dtype");
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_h = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (!st->is_cuda) return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED wrap_cuda requires a CUDA session"));
    return ffi_leave(dlp_alloc_external_slot(st, (RtDtype)dtype, numel, true, NULL, (CUdeviceptr)dev_ptr, NULL, NULL, out_h));
}

RT_FFI_API int32_t alien_ml_dlpack_rebind_cuda(RtFfiState *handle, uint64_t h, uint64_t dev_ptr, int64_t numel) {
    RtState *st = NULL;
    int32_t rc = dlp_enter_live(handle, &st);
    if (rc != RT_FFI_OK) return rc;
    RtSlot *s = rt_lookup_handle(st, h);
    if (!s) return ffi_leave(ffi_fail(RT_FFI_E_STALE, "ERR_STALE_HANDLE stale handle"));
    if (!s->is_external || !s->is_cuda || s->ext_free_fn != NULL) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG handle is not a rebindable external CUDA slot"));
    }
    uint64_t nb_u64 = 0;
    int32_t vrc = dlp_as_validate_buf((int32_t)s->dtype, (uint64_t)numel, dev_ptr, UINT64_MAX, &nb_u64);
    if (vrc != 0) return ffi_leave(ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG %s", dlp_ext_err_msg(vrc, true)));
    size_t nb = (size_t)nb_u64;
    st->active_bytes = (st->active_bytes >= s->nbytes) ? (st->active_bytes - s->nbytes) : 0;
    s->dev_ptr = (CUdeviceptr)dev_ptr;
    s->numel = numel;
    s->nbytes = nb;
    st->active_bytes += nb;
    if (st->active_bytes > st->peak_bytes) st->peak_bytes = st->active_bytes;
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_dlpack_from_dlpack(RtFfiState *handle, RtDLManagedTensor *mt, int32_t take_ownership,
                                               uint64_t *out_h) {
    if (mt == NULL || out_h == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL mt or out_h");
    const RtDLTensor *t = &mt->dl_tensor;
    uint64_t meta[2] = {0, 0};
    int32_t prc = dlp_as_validate_dlpack_pre(t, meta);
    if (prc != 0) {
        if (prc == -2) return ffi_fail(RT_FFI_E_DTYPE, "ERR_BAD_DTYPE unsupported DLPack dtype");
        if (prc == -4) return ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED non-contiguous DLPack tensor");
        return ffi_fail(RT_FFI_E_INVAL, (prc == -3) ? "ERR_INVALID_ARG negative or overflowing DLPack shape" : "ERR_INVALID_ARG invalid DLPack ndim or shape");
    }
    RtDtype dt = (RtDtype)meta[0];
    int64_t numel = (int64_t)meta[1];
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_h = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    bool is_cuda = (t->device.device_type == RT_FFI_DEVICE_CUDA);
    if (is_cuda != st->is_cuda || (!is_cuda && t->device.device_type != RT_FFI_DEVICE_CPU)) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED DLPack device mismatch"));
    }
    if (is_cuda && t->device.device_id != st->device_id) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_UNSUPPORTED DLPack CUDA device_id mismatch"));
    }
    uint64_t addr = 0;
    int32_t arc = dlp_as_validate_dlpack_addr((uint64_t)(uintptr_t)t->data, t->byte_offset, (int32_t)dt,
                                              (uint64_t)numel, &addr);
    if (arc != 0) {
        return ffi_leave(ffi_fail(RT_FFI_E_INVAL, (arc == -1) ? "ERR_INVALID_ARG NULL DLPack data pointer" : (arc == -2) ? "ERR_INVALID_ARG DLPack byte_offset overflow" : "ERR_INVALID_ARG misaligned DLPack data pointer"));
    }
    void (*fn)(void *) = (take_ownership != 0 && mt->deleter != NULL) ? dlp_release_managed_tensor : NULL;
    rc = dlp_alloc_external_slot(st, dt, numel, is_cuda, is_cuda ? NULL : (void *)(uintptr_t)addr,
                                 is_cuda ? (CUdeviceptr)addr : 0, fn, fn ? (void *)mt : NULL, out_h);
    return ffi_leave(rc);
}

RT_FFI_API int32_t alien_ml_dlpack_plan_run_ptrs(RtFfiState *handle, int64_t plan_id, uint64_t cu_stream,
                                                 int32_t n_in, const RtDlPtrArg *inputs,
                                                 int32_t n_out, const RtDlPtrArg *outputs,
                                                 uint32_t run_flags) {
    if (n_in < 0 || n_in > RT_PLAN_MAX_IO || n_out < 0 || n_out > RT_PLAN_MAX_IO) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG plan IO count out of range");
    }
    RtState *st = NULL;
    RtCompiledPlan *pl = NULL;
    int32_t rc = dlp_enter_plan(handle, plan_id, false, &st, &pl);
    if (rc != RT_FFI_OK) return rc;
    if (st->is_cuda && st->cu.is_capturing) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE plan_run_ptrs cannot run during capture"));
    }

    RtDlpackScratch *ds = dlp_ensure_scratch(st);
    if (!ds) return ffi_leave(ffi_fail(RT_FFI_E_OOM, "ERR_OOM DLPack scratch allocation failed"));
    rc = dlp_validate_ptr_args(st, pl, ds, n_in, inputs, n_out, outputs, ds->run_in_slots, ds->run_in_ptrs, ds->run_out_nbytes);
    if (rc != RT_FFI_OK) return ffi_leave(rc);

    CUstream caller_stream = (CUstream)(uintptr_t)cu_stream;
    /* Enable CUDA Graph capture automatically for DLPack pointer plans unless explicitly opted out. */
    if (!pl->cgraph_enable && !pl->cg_disabled && !(run_flags & RT_DLPACK_RUN_NO_CGRAPH) &&
        st->plan_cgraph_mode >= 0 &&
        st->is_cuda && st->cu.loaded && rt_cgraph_plan_supported(st) && rt_plan_is_cgraph_safe(pl)) {
        const char *en = getenv("ALIEN_ML_PLAN_CGRAPH");
        if (st->plan_cgraph_mode > 0 || !(en && en[0] == '0' && en[1] == '\0')) {
            pl->cgraph_enable = true;
            const char *ben = getenv("ALIEN_ML_PLAN_CG_BIND");
            pl->cg_bind_enable = !(ben && ben[0] == '0' && ben[1] == '\0');
            const char *cen = getenv("ALIEN_ML_PLAN_CG_BATCH_COPY");
            pl->cg_bcopy_enable = !(cen && cen[0] == '0' && cen[1] == '\0');
            rt_plan_cgp_env(pl); /* CR11-W5 */
        }
    }
    /* CR11-W5: RT_DLPACK_RUN_CG_PATCH opts this plan into zero-copy pointer patching; a graph captured
     * without a patch table is dropped so the next capture builds one. */
    if ((run_flags & RT_DLPACK_RUN_CG_PATCH) && !pl->cg_patch_enable &&
        !pl->has_adamw_multi_in_ref && st->is_cuda) {
        if ((pl->cg_exec || pl->cg_captured) && !rt_plan_cg_destroy(st, pl))
            return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED join before patch enable failed"));
        const char *ren = getenv("ALIEN_ML_PLAN_CG_PATCH_RELEASE");
        pl->cg_patch_enable = true;
        pl->cg_patch_release = !(ren && strcmp(ren, "0") == 0);
    }
    bool use_cg = st->is_cuda && st->cu.loaded && !st->cu.is_capturing && pl->cgraph_enable && !pl->cg_disabled &&
                  st->plan_cgraph_mode >= 0 &&
                  !(run_flags & RT_DLPACK_RUN_NO_CGRAPH) && rt_cgraph_plan_supported(st) &&
                  pl->n_ops <= RT_MAX_POOL && !rt_plan_input_aliases_update(st, pl, ds->run_in_ptrs, n_in);
    if (use_cg) {
        bool dirty_zo = rt_plan_has_dirty_zero_once(pl);
        if (dirty_zo && (pl->cg_exec || pl->cg_captured)) {
            if (!rt_plan_cg_destroy(st, pl))
                return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED join before dirty ZERO_ONCE reset failed"));
        }
        bool sig_ok = rt_plan_cg_sig_match(st, pl, ds->run_in_ptrs, n_in);
        bool bind_cap = rt_plan_cg_bind_moves(st, pl, ds->run_in_ptrs, n_in) && sig_ok;
        bool fallback = false;
        if (sig_ok && pl->cg_captured && !dirty_zo && rt_plan_ref_handles_live(st, pl) &&
            rt_plan_cg_bind_gate(st, pl, ds->run_in_ptrs, n_in, &bind_cap)) {
            rc = dlp_cg_replay(st, pl, caller_stream, ds->run_in_ptrs, n_out, outputs, ds->run_out_nbytes,
                               (run_flags & RT_DLPACK_RUN_ASYNC) != 0, &fallback);
        } else {
            rc = dlp_cg_capture_and_run(st, pl, caller_stream, n_in, inputs, ds->run_in_slots, ds->run_in_ptrs,
                                        n_out, outputs, ds->run_out_nbytes, &fallback);
        }
        if (!fallback) return ffi_leave(rc);
    }
    return ffi_leave(dlp_exec_eager(st, pl, caller_stream, n_in, ds->run_in_ptrs, n_out, outputs,
                                    ds->run_out_nbytes, (run_flags & RT_DLPACK_RUN_ASYNC) != 0));
}

RT_FFI_API int32_t alien_ml_dlpack_plan_stats(RtFfiState *handle, int64_t plan_id, RtDlPlanStats *out) {
    if (out == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL out");
    RtState *st = NULL;
    RtCompiledPlan *pl = NULL;
    int32_t rc = dlp_enter_plan(handle, plan_id, true, &st, &pl);
    if (rc != RT_FFI_OK) return rc;
    *out = (RtDlPlanStats){ pl->n_ops, pl->cgraph_enable ? 1 : 0, pl->cg_captured ? 1 : 0, pl->cg_disabled ? 1 : 0,
                            pl->cg_captures, pl->cg_replays, pl->cg_in_copies, pl->cg_in_skipped, pl->cg_copy_batches };
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_dlpack_load_ptx(RtFfiState *handle, const char *name,
                                            uint32_t bx, uint32_t by, uint32_t bz, uint32_t smem_bytes,
                                            const char *ptx, uint64_t ptx_len, int32_t *out_kid) {
    if (name == NULL || ptx == NULL || ptx_len == 0 || out_kid == NULL || bx == 0 || by == 0 || bz == 0) {
        return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG bad load_ptx arguments");
    }
    RtState *st = NULL;
    int32_t rc = ffi_enter(handle, false, &st);
    if (rc != RT_FFI_OK) return rc;
    *out_kid = 0;
    rc = ffi_check_poison(st);
    if (rc != RT_FFI_OK) return ffi_leave(rc);
    if (!st->is_cuda || !st->cu.loaded) return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_NO_CUDA load_ptx requires CUDA"));
    if (st->cu.is_capturing) return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE cannot load PTX during capture"));
    char ec[64] = {0}, eb[256] = {0};
    int kid = rt_kernel_load(st, true, name, bx, by, bz, 0u, smem_bytes, 0, NULL,
                             (const uint8_t *)ptx, (size_t)ptx_len, ec, eb, sizeof(eb));
    if (kid < 0) {
        return ffi_leave(ffi_fail(ffi_gpu_code_status(ec[0] ? ec : "ERR_CUDA"),
                                  "%s %s", ec[0] ? ec : "ERR_CUDA", eb[0] ? eb : "PTX load failed"));
    }
    *out_kid = (int32_t)kid;
    return ffi_leave(RT_FFI_OK);
}

/* -------------------------------------------------------------------------
 * CR11-W5: bounded / reclaimable device pool and patch telemetry (append-only ABI)
 * ------------------------------------------------------------------------- */

RT_FFI_API int32_t alien_ml_ctx_set_pool_cap_mb(RtFfiState *handle, uint64_t mb) {
    if (mb > RT_CU_POOL_MAX_MB) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG pool cap above %llu MiB",
                                                (unsigned long long)RT_CU_POOL_MAX_MB);
    RtState *st = NULL;
    int32_t rc = dlp_enter_live(handle, &st);
    if (rc != RT_FFI_OK) return rc;
    if (st->is_cuda && st->cu.is_capturing) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE cannot change the pool cap during capture"));
    }
    bool joined = rt_ctx_set_pool_cap_mb(st, mb);
    if (st->poisoned) return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED pool trim join failed"));
    return ffi_leave(joined ? RT_FFI_OK : ffi_fail(RT_FFI_E_CUDA, "ERR_DIST_TIMEOUT pool trim stream join failed"));
}

RT_FFI_API int32_t alien_ml_ctx_trim_pool(RtFfiState *handle, uint64_t target_bytes, uint64_t *out_freed_bytes) {
    if (out_freed_bytes) *out_freed_bytes = 0;
    RtState *st = NULL;
    int32_t rc = dlp_enter_live(handle, &st);
    if (rc != RT_FFI_OK) return rc;
    if (st->is_cuda && st->cu.is_capturing) {
        return ffi_leave(ffi_fail(RT_FFI_E_UNSUPPORTED, "ERR_CAPTURE cannot trim the pool during capture"));
    }
    bool joined = true;
    size_t freed = rt_ctx_trim_pool(st, target_bytes > (uint64_t)SIZE_MAX ? SIZE_MAX : (size_t)target_bytes, &joined);
    if (out_freed_bytes) *out_freed_bytes = (uint64_t)freed;
    if (st->poisoned) return ffi_leave(ffi_fail(RT_FFI_E_POISONED, "ERR_SESSION_POISONED pool trim join failed"));
    return ffi_leave(joined ? RT_FFI_OK : ffi_fail(RT_FFI_E_CUDA, "ERR_DIST_TIMEOUT pool trim stream join failed"));
}

RT_FFI_API int32_t alien_ml_ctx_pool_stats(RtFfiState *handle, RtDlPoolStats *out) {
    if (out == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL out");
    RtState *st = NULL;
    int32_t rc = ffi_enter_ex(handle, true, false, &st);
    if (rc != RT_FFI_OK) return rc;
    RtCtxPoolStats ps;
    rt_ctx_pool_stats(st, &ps);
    *out = (RtDlPoolStats){ ps.pool_bytes, ps.cap_bytes, ps.entries, ps.trims, ps.trimmed_bytes,
                            ps.evictions, ps.oom_flushes };
    return ffi_leave(RT_FFI_OK);
}

RT_FFI_API int32_t alien_ml_dlpack_plan_patch_stats(RtFfiState *handle, int64_t plan_id, RtDlPlanPatchStats *out) {
    if (out == NULL) return ffi_fail(RT_FFI_E_INVAL, "ERR_INVALID_ARG NULL out");
    RtState *st = NULL;
    RtCompiledPlan *pl = NULL;
    int32_t rc = dlp_enter_plan(handle, plan_id, true, &st, &pl);
    if (rc != RT_FFI_OK) return rc;
    *out = (RtDlPlanPatchStats){ pl->cg_patch_enable ? 1 : 0, pl->cg_patch ? 1 : 0, pl->cg_patch_n_in,
                                 pl->cg_patch_n_out, pl->cg_patch_hits, pl->cg_patch_fallbacks,
                                 pl->cg_d2d_bytes_saved, pl->cg_patch ? pl->cg_patch->node_sets : 0,
                                 pl->cg_patch_released };
    return ffi_leave(RT_FFI_OK);
}
