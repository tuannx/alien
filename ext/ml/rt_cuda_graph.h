#ifndef ALIEN_ML_RT_CUDA_GRAPH_H
#define ALIEN_ML_RT_CUDA_GRAPH_H

#ifndef ALIEN_ML_HAVE_W8B_CUDA_CORE_LEAVES
#error "ext/ml/rt_cuda_graph.h requires Wave 8B freestanding Alien-S leaves (-DALIEN_ML_HAVE_W8B_CUDA_CORE_LEAVES and rt_w8b_cuda_core_leaves_c.o)"
#endif
#if defined(ALIEN_ML_HAVE_GENERATED_PTX) && !defined(ALIEN_ML_HAVE_W4A_LEAVES)
#error "rt_cuda_graph.h requires -DALIEN_ML_HAVE_W4A_LEAVES + rt_cuda_graph_leaves.o on PTX builds"
#endif

#include "rt_dist_graph.h"
#include "rt_common.h"
#include <stddef.h>

/* Forward declarations: RtDmaCap CUDA Graph lifecycle & poison hooks (rt_dist_shm_dma.h). */
static void rt_dma_cap_graph_clear_cap(RtState *st);
static void rt_dma_cap_graph_release(RtState *st, int slot);
static bool rt_dma_cap_graph_validate(RtState *st, int slot, char *errcode, char *errbuf, size_t errsz);
static bool rt_dma_cap_graph_wait_ev(RtState *st, int slot, CUstream stream, char *errcode, char *errbuf, size_t errsz);
static bool rt_dma_cap_graph_post_launch(RtState *st, int slot, CUstream stream, char *errcode, char *errbuf, size_t errsz);
static bool rt_dma_cap_check_poison(RtState *st, int pg_id_or_all, char *errcode, char *errbuf, size_t errsz);
static void rt_cuda_free_dev(RtState *st, CUdeviceptr ptr, size_t alloc_bytes);
static bool rt_sk_cgraph_validate(RtState *st, const RtCudaGraph *cg, char *errcode, char *errbuf, size_t errsz);
static bool rt_streams_drain_all(RtState *st, bool teardown);
static int rt_streams_get_active_sid(const RtState *st);
static void rt_streams_cap_reset(RtState *st);
static bool rt_streams_has_unjoined(const RtState *st);
static void rt_streams_rejoin_captured(RtState *st);
static bool rt_streams_cleanup_unjoined(RtState *st, CUstream s);
static void rt_dma_rmsnorm_prepare_capture(RtState *st);
static bool rt_optim_sync_inexact_steps(RtState *st, char *ec, char *eb, size_t esz);

#ifndef CUDA_ERROR_OUT_OF_MEMORY
#define CUDA_ERROR_OUT_OF_MEMORY 2
#endif
#ifndef CUDA_ERROR_UNKNOWN
#define CUDA_ERROR_UNKNOWN 999
#endif
#ifndef RT_CUDA_ERROR_STREAM_CAPTURE_UNJOINED
#define RT_CUDA_ERROR_STREAM_CAPTURE_UNJOINED 904
#endif

#define RT_CGRAPH_NO_DOWNLOAD "download is not allowed during CUDA Graph capture"
#define RT_CGRAPH_NO_UPLOAD "upload too large to capture in a CUDA Graph (upload before CGRAPH_BEGIN)"

typedef struct {
    uint64_t dev_ptr;
    int64_t numel;
    uint64_t nbytes;
    uint32_t dtype;
    uint32_t is_cuda;
} RtCgSlotMeta;

/* ABI layout pins matching struct-layout definitions in rt_cuda_graph_leaves.aln. */
_Static_assert(RT_MAX_CGRAPHS == 258 && RT_MAX_DEFERRED_FREES == 256 && RT_CG_MAX_CAP_STREAMS == 20,
               "CUDA Graph table constants mismatch");
_Static_assert(RT_CUDA_ERROR_STREAM_CAPTURE_INVALIDATED == 901 && RT_CUDA_ERROR_STREAM_CAPTURE_UNJOINED == 904,
               "CUDA capture error code mismatch");
_Static_assert(sizeof(CudaPoolEntry) == 24 && offsetof(CudaPoolEntry, alloc_bytes) == 0 &&
               offsetof(CudaPoolEntry, dev_ptr) == 8 && offsetof(CudaPoolEntry, free_epoch) == 16,
               "CudaPoolEntry layout mismatch");
_Static_assert(sizeof(RtCgStreamWs) == 32 && offsetof(RtCgStreamWs, stream) == 0 &&
               offsetof(RtCgStreamWs, ws) == 8, "RtCgStreamWs layout mismatch");
_Static_assert(sizeof(RtCgStreamWsTable) == 648 && offsetof(RtCgStreamWsTable, count) == 640,
               "RtCgStreamWsTable layout mismatch");
_Static_assert(sizeof(RtCgSlotMeta) == 32 && offsetof(RtCgSlotMeta, numel) == 8 &&
               offsetof(RtCgSlotMeta, nbytes) == 16 && offsetof(RtCgSlotMeta, dtype) == 24 &&
               offsetof(RtCgSlotMeta, is_cuda) == 28, "RtCgSlotMeta layout mismatch");
/* ABI layout pins matching Wave 8B leaves in rt_w8b_cuda_core_leaves_c.aln. */
#define W8_SL(f, o) (offsetof(RtSlot, f) == (o))
#define W8_CU(f, o) (offsetof(CudaApi, f) == (o))
#define W8_CG(f, o) (offsetof(RtCudaGraph, f) == (o))
_Static_assert(RT_HANDLE_SLOT_BITS == 15 && RT_MAX_SLOTS == 32768 && RT_MAX_POOL == 20480 &&
               sizeof(RtSlot) == 224 && W8_SL(in_use, 0) && W8_SL(gen, 8) && W8_SL(is_cuda, 48) &&
               W8_SL(last_use_epoch, 160) && sizeof(CudaApi) == 6344 && W8_CU(loaded, 8) && W8_CU(stream, 24) &&
               W8_CU(cuMemFree_v2, 80) && W8_CU(cuStreamCreate, 136) && W8_CU(cuStreamSynchronize, 144) &&
               W8_CU(cuEventCreate, 160) && W8_CU(cuEventRecord, 168) && W8_CU(cuStreamWaitEvent, 240) &&
               W8_CU(cuMemcpyDtoD_v2, 288) && W8_CU(cuMemcpyDtoDAsync_v2, 312) && W8_CU(cuStreamBeginCapture_v2, 320) &&
               W8_CU(cuStreamEndCapture, 328) && W8_CU(cuGraphInstantiateWithFlags, 352) && W8_CU(cuGraphLaunch, 360) &&
               W8_CU(cuGraphExecDestroy, 368) && W8_CU(cuGraphDestroy, 376) &&
               W8_CU(cuThreadExchangeStreamCaptureMode, 384) && W8_CU(aux_stream, 448) && W8_CU(aux_ev_fork, 456) &&
               W8_CU(aux_ev_join, 464) && W8_CU(aux_forked, 480) && W8_CU(is_capturing, 481) &&
               W8_CU(capture_stuck, 482) && W8_CU(cap_origin_stream, 496) && W8_CU(cap_origin_sid, 504) &&
               W8_CU(cap_origin_id, 512) && W8_CU(is_mock, 528) && W8_CU(capturing_gid, 532) &&
               W8_CU(cgraph_serial, 536) && W8_CU(ts_cap, 5328),
               "W8B graph RtSlot/CudaApi layout mismatch");
_Static_assert(sizeof(RtCudaGraph) == 2344 && W8_CG(in_use, 0) && W8_CG(failed_capture, 1) && W8_CG(engine_owned, 2) &&
               W8_CG(id, 24) && W8_CG(exec, 32) && W8_CG(n_pinned_pool, 40) && W8_CG(cap_pinned_pool, 44) &&
               W8_CG(pinned_pool, 48) && W8_CG(private_ws, 56) && W8_CG(n_owned, 64) && W8_CG(cap_owned, 68) &&
               W8_CG(owned, 72) && W8_CG(flash_handles, 80) && W8_CG(ref_handles, 112) && W8_CG(n_ref_handles, 120) &&
               W8_CG(ref_active_handles, 124) && W8_CG(ref_allocations, 128) && W8_CG(cap_seq, 136) &&
               W8_CG(kv_quant_ws, 144) && W8_CG(paged_attn_ws, 792) && W8_CG(lora_ws, 1440) &&
               W8_CG(emb_hist_handle, 2088) && W8_CG(emb_tstate_handle, 2096) && W8_CG(emb_hist_cap, 2104) &&
               W8_CG(emb_hist_pushes, 2108) && W8_CG(uses_static_kmajor, 2112) && W8_CG(static_kmajor_epoch, 2120) &&
               sizeof(((RtState *)0)->cgraphs) == 604752 && sizeof(((RtState *)0)->slots) == 7340032 &&
               sizeof(((RtState *)0)->deferred_frees) == 6144 && sizeof(((RtState *)0)->cu_pool) == 491520,
               "W8B graph RtCudaGraph/RtState layout mismatch");
#undef W8_SL
#undef W8_CU
#undef W8_CG

extern int64_t w8b_cg_cu_caps(const uint8_t *, int64_t, int64_t, int64_t);
extern int64_t w8b_cg_scan_graphs(const uint8_t *, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8b_cg_discard_reset(uint8_t *, int64_t);
extern int64_t w8b_cg_cap_state_op(uint8_t *, int64_t, uint8_t *, int64_t, int64_t, int64_t, int64_t, int64_t);
extern int64_t w8b_cg_snapshot_handles(const uint8_t *, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t w8b_cg_end_commit_pool(uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t, const uint8_t *, int64_t);
extern int64_t w8b_cg_handles_live(uint8_t *, int64_t, const uint8_t *, int64_t, uint8_t *, int64_t, int64_t, int64_t, int64_t);
extern int64_t w8b_cg_shutdown_drain(const uint8_t *, int64_t, uint8_t *, int64_t, int64_t, uint8_t *, int64_t, uint8_t *, int64_t);

static bool rt_cgraph_fail(char *code, char *message, size_t size, const char *name, const char *what) {
    if (code) strcpy(code, name);
    if (message && size > 0) snprintf(message, size, "%s", what);
    return false;
}

static void rt_cgraph_mark_failed(RtState *st) {
    if (st)
        (void)w8b_cg_cap_state_op((uint8_t *)&st->cu, (int64_t)sizeof(st->cu),
                                  (uint8_t *)st->cgraphs, (int64_t)sizeof(st->cgraphs), 2, 0, 0, 0);
}

#ifdef ALIEN_ML_HAVE_W4A_LEAVES
extern int64_t w4a_cg_upload_capturable(int64_t nbytes);
extern int64_t w4a_cg_upload_mode(int64_t dst, int64_t nbytes, int64_t has_d32, int64_t has_d8);
extern int64_t w4a_cg_ws_capacity(int64_t need);
extern int64_t w4a_cg_plan_grow(int64_t cur_len, int64_t cur_cap, int64_t extra, int64_t init_cap, int64_t elem_sz, int64_t hdr_sz);
extern int64_t w4a_cg_id_to_slot(int64_t id);
extern int64_t w4a_cg_alloc_slot_id(const uint8_t *in_use, int64_t n, int64_t serial);
extern int64_t w4a_cg_take_owned(uint8_t *owned, int64_t olen, int64_t n_owned, int64_t p);
extern int64_t w4a_cg_stream_ws_find(const uint8_t *tbl, int64_t tlen, int64_t stream);
extern int64_t w4a_cg_park_action(int64_t cap_gid, int64_t is_cap, int64_t owned_in_cap, int64_t n_def, int64_t pool_len, int64_t pool_lim);
extern int64_t w4a_cg_release_action(int64_t pool_len, int64_t pool_lim, int64_t pool_bytes, int64_t alloc_bytes, int64_t cap_flags);
extern int64_t w4a_cg_emb_hist_ok(int64_t rel_steps, int64_t pushes, int64_t repeat, int64_t cap);
extern int64_t w4a_cg_copy_into_check(const uint8_t *src, int64_t slen, const uint8_t *dst, int64_t dlen, int64_t cu_flags);
extern int64_t w4a_cg_free_check(int64_t slot, int64_t is_cap, int64_t cap_gid, int64_t has_exch, int64_t poisoned);
extern int64_t w4a_cg_aux_check(int64_t op, int64_t flags, int64_t which, int64_t active_sid);
extern int64_t w4a_cg_confirm_end(int64_t end_rc, int64_t any_stuck, int64_t info_ok, int64_t cap_st);

static inline int64_t rt_cg_caps(const RtState *st, int gid) {
    return st ? w8b_cg_cu_caps((const uint8_t *)&st->cu, (int64_t)sizeof(st->cu), st->is_cuda ? 1 : 0, gid) : 0;
}

static bool rt_cgraph_supported(const RtState *st) { return (rt_cg_caps(st, 0) & 1) != 0; }

static bool rt_cgraph_plan_supported(const RtState *st) { return (rt_cg_caps(st, 0) & 2) != 0; }

static bool rt_cuda_upload_capturable(size_t nbytes) {
    return w4a_cg_upload_capturable((int64_t)nbytes) != 0;
}

static CUresult rt_cuda_upload_bytes_cap_safe(RtState *st, CUdeviceptr dst, const void *src, size_t nbytes) {
    if (nbytes == 0) return CUDA_SUCCESS;
    if (!st->cu.is_capturing) return st->cu.cuMemcpyHtoD_v2(dst, src, nbytes);
    const uint8_t *p = (const uint8_t *)src;
    int64_t mode = w4a_cg_upload_mode((int64_t)(uint64_t)dst, (int64_t)nbytes,
                                      st->cu.cuMemsetD32Async ? 1 : 0, st->cu.cuMemsetD8Async ? 1 : 0);
    if (mode == 1) {
        for (size_t off = 0; off < nbytes; off += 4) {
            CUresult r = st->cu.cuMemsetD32Async(dst + off, rt_device_le32(p + off), 1, st->cu.stream);
            if (r != CUDA_SUCCESS) { rt_cgraph_mark_failed(st); return r; }
        }
        return CUDA_SUCCESS;
    }
    if (mode == 2) {
        for (size_t off = 0; off < nbytes; ++off) {
            CUresult r = st->cu.cuMemsetD8Async(dst + off, p[off], 1, st->cu.stream);
            if (r != CUDA_SUCCESS) { rt_cgraph_mark_failed(st); return r; }
        }
        return CUDA_SUCCESS;
    }
    rt_cgraph_mark_failed(st);
    return RT_CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED;
}

static void *rt_cgraph_grow_buf(void *ptr, int len, int *cap, int extra, int init_cap, size_t elem_sz) {
    int64_t ncap = w4a_cg_plan_grow(len, *cap, extra, init_cap, (int64_t)elem_sz, 0);
    if (ncap == 0) return ptr;
    if (ncap < 0) return NULL;
    void *np = realloc(ptr, (size_t)ncap * elem_sz);
    if (!np) return NULL;
    *cap = (int)ncap;
    return np;
}

static bool rt_cgraph_reserve_pins(RtState *st, int gid, int extra) {
    RtCudaGraph *cg = &st->cgraphs[gid];
    if (extra <= 0) return true;
    CudaPoolEntry *np = (CudaPoolEntry *)rt_cgraph_grow_buf(cg->pinned_pool, cg->n_pinned_pool, &cg->cap_pinned_pool, extra, 16, sizeof(CudaPoolEntry));
    if (!np) return false;
    cg->pinned_pool = np;
    return true;
}

static bool rt_cgraph_pin(RtState *st, int gid, CUdeviceptr p, size_t alloc_bytes) {
    if (!rt_cgraph_reserve_pins(st, gid, 1)) return false;
    RtCudaGraph *cg = &st->cgraphs[gid];
    cg->pinned_pool[cg->n_pinned_pool++] = (CudaPoolEntry){.alloc_bytes = alloc_bytes, .dev_ptr = p, .free_epoch = 0};
    return true;
}

static void rt_cgraph_pin_fallback(RtState *st, CUdeviceptr p, size_t alloc_bytes, bool fail_capture) {
    if (fail_capture) rt_cgraph_mark_failed(st);
    if (st->cu_pool_len < RT_MAX_POOL) {
        st->cu_pool[st->cu_pool_len++] = (CudaPoolEntry){.alloc_bytes = alloc_bytes, .dev_ptr = p, .free_epoch = 0};
        st->cu_pool_bytes += alloc_bytes;
    }
}

static _Atomic uint64_t g_rt_cgraph_seq = 0;

static bool rt_cgraph_grow_owned(RtCudaGraph *cg) {
    CUdeviceptr *np = (CUdeviceptr *)rt_cgraph_grow_buf(cg->owned, cg->n_owned, &cg->cap_owned, 1, 32, sizeof(CUdeviceptr));
    if (!np) return false;
    cg->owned = np;
    return true;
}

static bool rt_cgraph_add_ref(RtState *st, int h, CUdeviceptr p) {
    RtCudaGraph *cg = &st->cgraphs[h];
    if (!rt_cgraph_grow_owned(cg)) return false;
    cg->owned[cg->n_owned++] = p;
    return true;
}

static bool rt_cgraph_reserve_owned(RtState *st) {
    int gid = st->cu.is_capturing ? st->cu.capturing_gid : 0;
    return (gid <= 0 || gid >= RT_MAX_CGRAPHS) ? true : rt_cgraph_grow_owned(&st->cgraphs[gid]);
}

static void rt_cgraph_note_alloc(RtState *st, CUdeviceptr p) {
    if (!st->cu.is_capturing) return;
    int gid = st->cu.capturing_gid;
    if (gid > 0 && gid < RT_MAX_CGRAPHS && st->cgraphs[gid].n_owned < st->cgraphs[gid].cap_owned)
        st->cgraphs[gid].owned[st->cgraphs[gid].n_owned++] = p;
}

static bool rt_cgraph_take_owned(RtCudaGraph *cg, CUdeviceptr p) {
    if (!cg->owned || cg->n_owned <= 0) return false;
    int64_t nn = w4a_cg_take_owned((uint8_t *)cg->owned, (int64_t)((size_t)cg->n_owned * sizeof(CUdeviceptr)),
                                   cg->n_owned, (int64_t)(uint64_t)p);
    if (nn < 0) return false;
    cg->n_owned = (int)nn;
    return true;
}

static inline int64_t rt_cg_scan(const RtState *st, int mode, int skip, uint64_t seq, void *out, size_t osz) {
    return w8b_cg_scan_graphs((const uint8_t *)st->cgraphs, (int64_t)sizeof(st->cgraphs), mode, skip, (int64_t)seq,
                              (uint8_t *)out, (int64_t)osz);
}

static bool rt_cgraph_park_free(RtState *st, CUdeviceptr p, size_t alloc_bytes) {
    int cap_gid = st->cu.is_capturing ? st->cu.capturing_gid : 0;
    uint16_t cand[RT_MAX_CGRAPHS], later[RT_MAX_CGRAPHS];
    int64_t nc = rt_cg_scan(st, 0, cap_gid, 0, cand, sizeof(cand));
    for (int64_t ci = 0; ci < nc; ++ci) {
        int g = cand[ci];
        RtCudaGraph *cg = &st->cgraphs[g];
        if (!rt_cgraph_take_owned(cg, p)) continue;
        bool ok = rt_cgraph_pin(st, g, p, alloc_bytes);
        int64_t nl = ok ? rt_cg_scan(st, 1, g, cg->cap_seq, later, sizeof(later)) : 0;
        for (int64_t li = 0; ok && li < nl; ++li) ok = rt_cgraph_add_ref(st, later[li], p);
        if (!ok && cg->n_pinned_pool > 0 && cg->pinned_pool[cg->n_pinned_pool - 1].dev_ptr == p)
            cg->pinned_pool[cg->n_pinned_pool - 1].dev_ptr = 0;
        return true;
    }
    int owned_in_cap = (cap_gid > 0 && cap_gid < RT_MAX_CGRAPHS && rt_cgraph_take_owned(&st->cgraphs[cap_gid], p)) ? 1 : 0;
    int64_t act = w4a_cg_park_action(cap_gid, st->cu.is_capturing ? 1 : 0, owned_in_cap,
                                     st->n_deferred_frees, st->cu_pool_len, rt_cu_pool_limit(st));
    if (act == 1 || act == 4) {
        st->deferred_frees[st->n_deferred_frees++] = (CudaPoolEntry){.alloc_bytes = alloc_bytes, .dev_ptr = p, .free_epoch = 0};
        return true;
    }
    if (act == 2 || act == 3) {
        if (!rt_cgraph_pin(st, cap_gid, p, alloc_bytes)) rt_cgraph_pin_fallback(st, p, alloc_bytes, act == 2);
        return true;
    }
    return act == 5;
}

static void rt_cgraph_drain_deferred_frees(RtState *st, int gid) {
    if (st->cu.is_capturing || st->cu.capture_stuck) return;
    int n = st->n_deferred_frees;
    st->n_deferred_frees = 0;
    for (int i = 0; i < n; ++i) {
        CUdeviceptr p = st->deferred_frees[i].dev_ptr;
        size_t bytes = st->deferred_frees[i].alloc_bytes;
        st->deferred_frees[i].dev_ptr = 0;
        if (gid > 0 && gid < RT_MAX_CGRAPHS && st->cgraphs[gid].in_use) (void)rt_cgraph_pin(st, gid, p, bytes);
        else rt_cuda_free_dev(st, p, bytes);
    }
}

static void rt_cuda_defer_private_ws_chunk(RtState *st, RtDeferredWsChunk *ch) {
    if (!st || !ch) return;
    ch->next = NULL;
    if (st->cu.deferred_private_ws_tail) st->cu.deferred_private_ws_tail->next = ch;
    else st->cu.deferred_private_ws_head = ch;
    st->cu.deferred_private_ws_tail = ch;
}

static bool rt_cuda_free_ws_chain(RtState *st, RtDeferredWsChunk **head_p, RtDeferredWsChunk **tail_p,
                                  bool dev_free_ok, bool poison_on_err) {
    if (!st || !head_p) return true;
    RtDeferredWsChunk *ch = *head_p;
    *head_p = NULL;
    if (tail_p) *tail_p = NULL;
    bool ok = true;
    for (RtDeferredWsChunk *nx; ch; ch = nx) {
        nx = ch->next;
        if (dev_free_ok && st->cu.cuMemFree_v2)
            for (int i = 0; i < ch->count; ++i)
                if (ch->ptrs[i] && st->cu.cuMemFree_v2(ch->ptrs[i]) != CUDA_SUCCESS) {
                    if (poison_on_err) st->poisoned = true;
                    ok = false;
                }
        free(ch);
    }
    return ok;
}

static bool rt_cuda_drain_deferred_private_ws_ex(RtState *st, bool poison_on_err) {
    if (!st || st->cu.is_capturing || st->cu.capture_stuck) return true;
    return rt_cuda_free_ws_chain(st, &st->cu.deferred_private_ws_head, &st->cu.deferred_private_ws_tail, true, poison_on_err);
}

static bool rt_cuda_drain_deferred_private_ws(RtState *st) { return rt_cuda_drain_deferred_private_ws_ex(st, true); }

static void rt_cuda_free_deferred_private_ws_chunks(RtState *st, bool dev_free_ok) {
    if (!st) return;
    (void)rt_cuda_free_ws_chain(st, &st->cu.deferred_private_ws_head, &st->cu.deferred_private_ws_tail, dev_free_ok, false);
    free(st->cu.restore_quarantine_slot);
    st->cu.restore_quarantine_slot = NULL;
}

static CUresult rt_cuda_mem_alloc_cap_safe(RtState *st, CUdeviceptr *p, size_t bytes) {
    if (!st || st->poisoned || st->cu.capture_stuck) return CUDA_ERROR_UNKNOWN;
    if (!st->cu.is_capturing || !st->cu.cuThreadExchangeStreamCaptureMode) return st->cu.cuMemAlloc_v2(p, bytes);
    if (!st->cu.restore_quarantine_slot) {
        RtDeferredWsChunk *q = (RtDeferredWsChunk *)malloc(sizeof(RtDeferredWsChunk) + sizeof(CUdeviceptr));
        if (!q) return CUDA_ERROR_OUT_OF_MEMORY;
        q->next = NULL; q->count = 0; q->cap = 1; q->ptrs[0] = 0;
        st->cu.restore_quarantine_slot = q;
    }
    CUstreamCaptureMode mode = CU_STREAM_CAPTURE_MODE_RELAXED;
    CUresult r = st->cu.cuThreadExchangeStreamCaptureMode(&mode);
    if (r != CUDA_SUCCESS) return r;
    CUresult ar = st->cu.cuMemAlloc_v2(p, bytes);
    CUresult rr = st->cu.cuThreadExchangeStreamCaptureMode(&mode);
    if (rr != CUDA_SUCCESS) {
        st->poisoned = true;
        if (ar == CUDA_SUCCESS && p && *p) {
            RtDeferredWsChunk *q = st->cu.restore_quarantine_slot;
            st->cu.restore_quarantine_slot = NULL;
            q->next = NULL; q->count = 1; q->ptrs[0] = *p;
            rt_cuda_defer_private_ws_chunk(st, q); *p = 0;
        }
        return (ar != CUDA_SUCCESS) ? ar : rr;
    }
    return ar;
}

static bool rt_cgraph_pin_private(RtCudaGraph *cg, CUdeviceptr p) {
    if (!cg) return false;
    RtDeferredWsChunk *ch = cg->private_ws;
    int cur_cnt = ch ? ch->count : 0, cur_cap = ch ? ch->cap : 0;
    int64_t ncap = w4a_cg_plan_grow(cur_cnt, cur_cap, 1, 8, (int64_t)sizeof(CUdeviceptr), (int64_t)sizeof(RtDeferredWsChunk));
    if (ncap < 0) return false;
    if (ncap > 0) {
        bool was_null = (ch == NULL);
        RtDeferredWsChunk *nch = (RtDeferredWsChunk *)realloc(ch, sizeof(RtDeferredWsChunk) + (size_t)ncap * sizeof(CUdeviceptr));
        if (!nch) return false;
        if (was_null) { nch->next = NULL; nch->count = 0; }
        nch->cap = (int)ncap;
        cg->private_ws = ch = nch;
    }
    ch->ptrs[ch->count++] = p;
    return true;
}

static size_t rt_cg_ws_capacity(size_t need) { return (size_t)w4a_cg_ws_capacity((int64_t)need); }

/* Graph-private capture scratch allocator: records every allocated block in cg->private_ws so it
 * is freed directly in O(count) on CGRAPH_FREE, capture abort, CGRAPH_END failure, or
 * rt_cgraph_shutdown_all without scanning other graphs' pinned_pool/owned tables.
 * When ws != NULL, reuses ws->dev_ptr if need <= ws->alloc_bytes; when ws == NULL (table overflow
 * fallback), allocates a fresh private block directly so parallel branches still never alias. */
static CUdeviceptr rt_cg_capture_ws_entry(RtState *st, int gid, CudaPoolEntry *ws, size_t need) {
    if (!st || gid <= 0 || gid >= RT_MAX_CGRAPHS) return 0;
    if (ws && ws->dev_ptr && need <= ws->alloc_bytes) return ws->dev_ptr;
    RtCudaGraph *cg = &st->cgraphs[gid];
    size_t capacity = rt_cg_ws_capacity(need);
    if (!st->cu.cuThreadExchangeStreamCaptureMode || !rt_cgraph_pin_private(cg, 0)) return 0;
    CUdeviceptr ptr = 0;
    if (rt_cuda_mem_alloc_cap_safe(st, &ptr, capacity) != CUDA_SUCCESS || !ptr) {
        size_t exact = rt_cuda_align_alloc(need);
        if (st->poisoned || exact >= capacity || rt_cuda_mem_alloc_cap_safe(st, &ptr, exact) != CUDA_SUCCESS || !ptr) {
            cg->private_ws->count--;
            return 0;
        }
        capacity = exact;
    }
    cg->private_ws->ptrs[cg->private_ws->count - 1] = ptr;
    if (ws) *ws = (CudaPoolEntry){ .dev_ptr = ptr, .alloc_bytes = capacity };
    st->cuda_allocs++;
    return ptr;
}

static CUdeviceptr rt_cg_capture_stream_ws(RtState *st, int gid, RtCgStreamWsTable *tbl, CUstream stream, size_t need) {
    if (!st || !tbl || gid <= 0 || gid >= RT_MAX_CGRAPHS) return 0;
    int64_t pos = w4a_cg_stream_ws_find((const uint8_t *)tbl, (int64_t)sizeof(*tbl), (int64_t)(uintptr_t)stream);
    if (pos >= 0 && pos < RT_CG_MAX_CAP_STREAMS) return rt_cg_capture_ws_entry(st, gid, &tbl->entries[pos].ws, need);
    if (pos >= 100 && pos < 100 + RT_CG_MAX_CAP_STREAMS) {
        RtCgStreamWs *e = &tbl->entries[pos - 100];
        e->stream = stream; memset(&e->ws, 0, sizeof(e->ws));
        CUdeviceptr ptr = rt_cg_capture_ws_entry(st, gid, &e->ws, need);
        if (ptr) tbl->count++;
        return ptr;
    }
    return rt_cg_capture_ws_entry(st, gid, NULL, need);
}

static bool rt_cgraph_release_pinned_pool(RtState *st, int gid) {
    if (!st || gid <= 0 || gid >= RT_MAX_CGRAPHS) return true;
    RtCudaGraph *cg = &st->cgraphs[gid];
    int64_t caps = rt_cg_caps(st, gid);
    bool ok = true, cap_blocked = (caps & 2048) != 0;
    if (cg->private_ws && cg->private_ws->count > 0 && cap_blocked) {
        rt_cuda_defer_private_ws_chunk(st, cg->private_ws);
        cg->private_ws = NULL;
    } else {
        ok = rt_cuda_free_ws_chain(st, &cg->private_ws, NULL, true, true);
    }
    if (!cap_blocked && !rt_cuda_drain_deferred_private_ws(st)) ok = false;
    free(cg->flash_handles); cg->flash_handles = NULL; cg->n_flash_handles = cg->flash_handle_capacity = cg->flash_sorted_n = 0;
    free(cg->ref_handles); cg->ref_handles = NULL; cg->n_ref_handles = 0;
    int64_t cap_fl = (caps >> 14) & 7;
    /* Pre-scan active graphs with owned pointers once: O(257 + P * n_active_owned) vs O(P * 257). */
    uint16_t owners[RT_MAX_CGRAPHS];
    int64_t n_own = (cg->n_pinned_pool > 0) ? rt_cg_scan(st, 0, gid, 0, owners, sizeof(owners)) : 0;
    for (int i = 0; i < cg->n_pinned_pool; ++i) {
        CudaPoolEntry e = cg->pinned_pool[i];
        if (!e.dev_ptr) continue;
        int holder = 0;
        for (int64_t oi = 0; oi < n_own && !holder; ++oi)
            if (rt_cgraph_take_owned(&st->cgraphs[owners[oi]], e.dev_ptr)) holder = owners[oi];
        if (holder) { (void)rt_cgraph_pin(st, holder, e.dev_ptr, e.alloc_bytes); continue; }
        int64_t act = w4a_cg_release_action(st->cu_pool_len, rt_cu_pool_limit(st), (int64_t)st->cu_pool_bytes,
                                            (int64_t)e.alloc_bytes, cap_fl);
        if (act == 1) { st->cu_pool[st->cu_pool_len++] = e; st->cu_pool_bytes += e.alloc_bytes; }
        else if (act == 2 && !rt_cgraph_pin(st, st->cu.capturing_gid, e.dev_ptr, e.alloc_bytes))
            rt_cgraph_pin_fallback(st, e.dev_ptr, e.alloc_bytes, false);
        else if (act == 3) (void)st->cu.cuMemFree_v2(e.dev_ptr);
    }
    free(cg->pinned_pool); cg->pinned_pool = NULL; cg->n_pinned_pool = cg->cap_pinned_pool = 0;
    return ok;
}

static void rt_cgraph_reap_lt(RtState *st) {
    if (!st->cublaslt) return;
    rt_cublaslt_drain_reclaimable(st);
    if (st->cublaslt->n_retired > 0 || st->cublaslt->n_spare_graph_ws > RT_LT_GRAPH_RESERVES)
        rt_cublaslt_reap_retired(st);
    else
        st->cublaslt->reap_pending = false;
}

static bool rt_cgraph_discard(RtState *st, int gid) {
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS) return true;
    RtCudaGraph *cg = &st->cgraphs[gid];
    if (cg->exec && st->cu.cuGraphExecDestroy) {
        CUstreamCaptureMode mode = CU_STREAM_CAPTURE_MODE_RELAXED;
        if (st->cu.is_capturing && (!st->cu.cuThreadExchangeStreamCaptureMode ||
            st->cu.cuThreadExchangeStreamCaptureMode(&mode) != CUDA_SUCCESS)) { st->poisoned = true; return false; }
        CUresult dr = st->cu.cuGraphExecDestroy(cg->exec);
        cg->exec = NULL;
        CUresult restore = st->cu.is_capturing ? st->cu.cuThreadExchangeStreamCaptureMode(&mode) : CUDA_SUCCESS;
        if (dr != CUDA_SUCCESS || restore != CUDA_SUCCESS) { st->poisoned = true; return false; }
    }
    rt_dist_graph_release(st, gid);
    rt_dma_cap_graph_release(st, gid);
    bool pool_ok = rt_cgraph_release_pinned_pool(st, gid);
    free(cg->owned);
    if (w8b_cg_discard_reset((uint8_t *)cg, (int64_t)sizeof(*cg)) > 0) {
        if (st->live_cgraph_count > 0) st->live_cgraph_count--;
        rt_cublaslt_on_cgraph_free(st, gid);
    }
    if (st->cu.splitk.used_in_cgraph && !st->cu.is_capturing && !rt_lt_graphs_live(st)) st->cu.splitk.used_in_cgraph = false;
    if (!st->cu.is_capturing) rt_cgraph_reap_lt(st);
    return pool_ok && !st->poisoned;
}

static inline int64_t rt_cu_aux_flags(const RtState *st) { return (rt_cg_caps(st, 0) >> 2) & 31; }

static int rt_cgraph_fail_i(char *code, char *message, size_t size, const char *name, const char *what) {
    (void)rt_cgraph_fail(code, message, size, name, what);
    return -1;
}

static bool rt_cu_aux_ensure(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    int64_t rc = w4a_cg_aux_check(0, rt_cu_aux_flags(st), 0, 0);
    if (rc == 0) return true;
    if (rc == -1) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "aux stream requires physical CUDA");
    if (rc == -2) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_CAPTURE", "prepare aux stream before CUDA Graph capture");
    if (rc < 0) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "CUDA stream/event driver symbols missing");
    if ((!st->cu.aux_stream && st->cu.cuStreamCreate(&st->cu.aux_stream, 1u /* CU_STREAM_NON_BLOCKING */) != CUDA_SUCCESS) ||
        (!st->cu.aux_ev_fork && st->cu.cuEventCreate(&st->cu.aux_ev_fork, 2u /* CU_EVENT_DISABLE_TIMING */) != CUDA_SUCCESS) ||
        (!st->cu.aux_ev_join && st->cu.cuEventCreate(&st->cu.aux_ev_join, 2u /* CU_EVENT_DISABLE_TIMING */) != CUDA_SUCCESS))
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_CUDA", "aux stream/event creation failed");
    return true;
}

/* Rebinds classic cuBLAS to target stream when loaded so GEMMs follow aux stream switches. */
static bool rt_cu_aux_rebind_cublas(RtState *st, CUstream target) {
    return !(st->cublas.loaded && st->cublas.handle && st->cublas.cublasSetStream_v2) ||
           rt_cublas_set_stream(st, target) == CUBLAS_STATUS_SUCCESS;
}

static void rt_cu_aux_force_join(RtState *st) {
    if (!st || !st->cu.aux_forked) return;
    if (!st->cu.is_capturing &&
        ((st->cu.aux_stream && rt_cuda_stream_capture_state(st, st->cu.aux_stream) > 0) ||
         (st->cu.aux_saved_stream && rt_cuda_stream_capture_state(st, st->cu.aux_saved_stream) > 0))) return;
    if (st->cu.aux_stream && st->cu.aux_ev_join && st->cu.aux_saved_stream &&
        st->cu.cuEventRecord && st->cu.cuStreamWaitEvent) {
        (void)st->cu.cuEventRecord(st->cu.aux_ev_join, st->cu.aux_stream);
        (void)st->cu.cuStreamWaitEvent(st->cu.aux_saved_stream, st->cu.aux_ev_join, 0u);
    }
    if (st->cu.aux_saved_stream) { st->cu.stream = st->cu.aux_saved_stream; (void)rt_cu_aux_rebind_cublas(st, st->cu.stream); }
    st->cu.aux_saved_stream = NULL; st->cu.aux_forked = false;
}

static bool rt_cu_aux_fork(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cu_aux_ensure(st, errcode, errbuf, errsz)) return false;
    int64_t rc = w4a_cg_aux_check(1, rt_cu_aux_flags(st), 0, rt_streams_get_active_sid(st));
    if (rc == -4) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "aux stream is already forked");
    if (rc < 0) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "aux stream fork requires default stream (active_sid == 0)");
    st->cu.aux_saved_stream = st->cu.stream;
    if (st->cu.cuEventRecord(st->cu.aux_ev_fork, st->cu.aux_saved_stream) != CUDA_SUCCESS ||
        st->cu.cuStreamWaitEvent(st->cu.aux_stream, st->cu.aux_ev_fork, 0u) != CUDA_SUCCESS) {
        st->cu.aux_saved_stream = NULL;
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_CUDA", "aux stream fork event failed");
    }
    st->cu.aux_forked = true;
    return true;
}

static bool rt_cu_aux_use(RtState *st, int which, char *errcode, char *errbuf, size_t errsz) {
    if (w4a_cg_aux_check(2, rt_cu_aux_flags(st), which, 0) < 0)
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "aux stream not forked or invalid stream index");
    CUstream target = (which == 1) ? st->cu.aux_stream : st->cu.aux_saved_stream;
    if (!rt_cu_aux_rebind_cublas(st, target))
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_CUDA", "cublasSetStream_v2 failed during aux stream switch");
    st->cu.stream = target;
    return true;
}

static bool rt_cu_aux_join(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (w4a_cg_aux_check(3, rt_cu_aux_flags(st), 0, 0) < 0)
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "aux stream is not forked");
    CUresult r1 = st->cu.cuEventRecord(st->cu.aux_ev_join, st->cu.aux_stream);
    CUresult r2 = (r1 == CUDA_SUCCESS) ? st->cu.cuStreamWaitEvent(st->cu.aux_saved_stream, st->cu.aux_ev_join, 0u) : r1;
    st->cu.stream = st->cu.aux_saved_stream;
    bool blas_ok = rt_cu_aux_rebind_cublas(st, st->cu.stream);
    st->cu.aux_saved_stream = NULL; st->cu.aux_forked = false;
    if (r2 != CUDA_SUCCESS || !blas_ok)
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_CUDA", "aux stream join event or cuBLAS rebind failed");
    return true;
}

static bool rt_cgraph_confirm_capture_ended(RtState *st, CUstream end_s, CUresult end_rc, bool *unjoined_clean_out) {
    if (unjoined_clean_out) *unjoined_clean_out = false;
    int any_stuck = (end_rc == RT_CUDA_ERROR_STREAM_CAPTURE_UNJOINED) ? (rt_streams_cleanup_unjoined(st, end_s) ? 1 : 0) : 0;
    int info_ok = 0, cap_st = 0;
    if (end_rc != CUDA_SUCCESS && end_rc != RT_CUDA_ERROR_STREAM_CAPTURE_INVALIDATED &&
        end_rc != RT_CUDA_ERROR_STREAM_CAPTURE_UNJOINED && st && st->cu.cuStreamGetCaptureInfo_v2 && end_s) {
        info_ok = st->cu.cuStreamGetCaptureInfo_v2(end_s, &cap_st, NULL, NULL, NULL, NULL) == CUDA_SUCCESS ? 1 : 0;
    }
    int64_t cls = w4a_cg_confirm_end((int64_t)end_rc, any_stuck, info_ok, cap_st);
    if (cls == 2 && unjoined_clean_out) *unjoined_clean_out = true;
    return cls != 0;
}

static inline void rt_cgraph_clear_cap_state(RtState *st) {
    rt_dma_cap_graph_clear_cap(st);
    (void)w8b_cg_cap_state_op((uint8_t *)&st->cu, (int64_t)sizeof(st->cu), NULL, 0, 1, 0, 0, 0);
}

static bool rt_cgraph_abort_capture(RtState *st) {
    if (!st || !st->cu.is_capturing || st->cu.capture_stuck) return false;
    rt_cu_aux_force_join(st);
    int gid = st->cu.capturing_gid;
    rt_streams_rejoin_captured(st);
    CUstream end_s = st->cu.cap_origin_stream ? st->cu.cap_origin_stream : st->cu.stream;
    CUgraph graph = NULL;
    CUresult er = st->cu.cuStreamEndCapture ? st->cu.cuStreamEndCapture(end_s, &graph) : CUDA_ERROR_UNKNOWN;
    if (graph && st->cu.cuGraphDestroy) (void)st->cu.cuGraphDestroy(graph);
    bool unjoined_clean = false;
    if (!rt_cgraph_confirm_capture_ended(st, end_s, er, &unjoined_clean)) {
        st->poisoned = st->cu.capture_stuck = true;
        rt_dist_graph_abort_stuck(gid);
        return false;
    }
    rt_cgraph_clear_cap_state(st);
    if (er != CUDA_SUCCESS && er != RT_CUDA_ERROR_STREAM_CAPTURE_INVALIDATED && !unjoined_clean) st->poisoned = true;
    rt_dist_graph_note_abort(gid);
    (void)rt_cgraph_discard(st, gid);
    rt_cgraph_drain_deferred_frees(st, 0);
    (void)rt_cuda_drain_deferred_private_ws(st);
    return true;
}

static bool rt_cgraph_begin_fail(int pg_id, char *ec, char *eb, size_t es, const char *code, const char *msg) {
    if (pg_id >= 0) rt_dist_graph_note_begin_fail(pg_id);
    return rt_cgraph_fail(ec, eb, es, code, msg);
}

static bool rt_cgraph_begin_decl(RtState *st, int pg_id, char *errcode, char *errbuf, size_t errsz) {
    if (pg_id >= 0 && !rt_dist_graph_decl_ok(pg_id, errcode, errbuf, errsz)) { rt_dist_graph_note_decl_fail(); return false; }
    if (!rt_cgraph_supported(st))
        return rt_cgraph_begin_fail(pg_id, errcode, errbuf, errsz, "ERR_UNSUPPORTED", "CUDA Graphs require CUDA Driver API support");
    if (st->poisoned || st->cu.is_capturing || st->cu.aux_forked)
        return rt_cgraph_begin_fail(pg_id, errcode, errbuf, errsz, "ERR_INVALID_ARG", "CUDA Graph capture unavailable in this state");
    if (st->cu.aux_stream && st->cu.cuStreamSynchronize && st->cu.cuStreamSynchronize(st->cu.aux_stream) != CUDA_SUCCESS) {
        st->poisoned = true;
        return rt_cgraph_begin_fail(pg_id, errcode, errbuf, errsz, "ERR_SESSION_POISONED", "CUDA aux stream sync before graph capture failed");
    }
    uint8_t in_use[RT_MAX_CGRAPHS];
    (void)rt_cg_scan(st, 2, 0, 0, in_use, sizeof(in_use));
    int64_t alloc_id = w4a_cg_alloc_slot_id(in_use, RT_MAX_CGRAPHS, st->cu.cgraph_serial);
    if (alloc_id < 0)
        return rt_cgraph_begin_fail(pg_id, errcode, errbuf, errsz, "ERR_OOM", "CUDA Graph table or id space exhausted");
    int slot = (int)(alloc_id & 0xffff), id = (int)(alloc_id >> 16);
    if (!rt_cuda_drain_async_dma(st) || !rt_streams_drain_all(st, false))
        return rt_cgraph_begin_fail(pg_id, errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_DIST_TIMEOUT",
                                    "CUDA sync before graph capture failed");
    rt_dist_graph_release(st, slot); rt_dma_cap_graph_release(st, slot);
    rt_dma_cap_graph_clear_cap(st); rt_dist_graph_clear_pending();
    if (!rt_cuda_cast_enabled() || !rt_cuda_cast_ensure(st)) {
        char hec[64] = {0}, heb[160] = {0};
        (void)rt_cuda_ensure_half_mod(st, hec, heb, sizeof(heb));
    }
    if (!rt_cublaslt_tune_pending_for_cgraph(st))
        return rt_cgraph_begin_fail(pg_id, errcode, errbuf, errsz, "ERR_SESSION_POISONED",
                                    "CUDA synchronization failed while tuning cuBLASLt before graph capture");
    rt_lt_ensure_cgraph_workspace(st);
    rt_dma_rmsnorm_prepare_capture(st);
    if (!st->cu.cap_rejoin_ev && st->cu.cuEventCreate &&
        st->cu.cuEventCreate(&st->cu.cap_rejoin_ev, 2u) != CUDA_SUCCESS) st->cu.cap_rejoin_ev = NULL;
    if (!rt_optim_sync_inexact_steps(st, errcode, errbuf, errsz)) {
        if (pg_id >= 0) rt_dist_graph_note_begin_fail(pg_id);
        if (!errcode || !errcode[0])
            return rt_cgraph_fail(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA",
                                  "CUDA synchronization failed while refreshing optimizer step before graph capture");
        return false;
    }
    CUresult r = st->cu.cuStreamBeginCapture_v2(st->cu.stream, CU_STREAM_CAPTURE_MODE_THREAD_LOCAL);
    if (r != CUDA_SUCCESS) {
        if (pg_id >= 0) rt_dist_graph_note_begin_fail(pg_id);
        return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "cuStreamBeginCapture_v2 failed: %d", r);
    }
    uint64_t seq = atomic_fetch_add_explicit(&g_rt_cgraph_seq, 1u, memory_order_relaxed) + 1u;
    int sid = rt_streams_get_active_sid(st);
    int64_t id_sid = (int64_t)(((uint64_t)(uint32_t)sid << 32) | (uint32_t)id);
    if (w8b_cg_cap_state_op((uint8_t *)&st->cu, (int64_t)sizeof(st->cu),
                            (uint8_t *)st->cgraphs, (int64_t)sizeof(st->cgraphs), 0, slot, id_sid, (int64_t)seq) <= 0) {
        CUgraph g_drop = NULL;
        if (st->cu.cuStreamEndCapture) (void)st->cu.cuStreamEndCapture(st->cu.stream, &g_drop);
        if (g_drop && st->cu.cuGraphDestroy) (void)st->cu.cuGraphDestroy(g_drop);
        if (pg_id >= 0) rt_dist_graph_note_begin_fail(pg_id);
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INTERNAL", "CUDA Graph capture state commit failed");
    }
    st->live_cgraph_count++;
    rt_streams_cap_reset(st);
    if (st->cu.cuStreamGetCaptureInfo_v2) {
        int cap_st = 0; uint64_t cap_id = 0;
        if (st->cu.cuStreamGetCaptureInfo_v2(st->cu.cap_origin_stream, &cap_st, &cap_id, NULL, NULL, NULL) == CUDA_SUCCESS && cap_st == 1)
            st->cu.cap_origin_id = cap_id;
    }
    if (pg_id >= 0) rt_dist_graph_declare(slot, pg_id);
    return true;
}

static inline bool rt_cgraph_begin(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    return rt_cgraph_begin_decl(st, -1, errcode, errbuf, errsz);
}

static int rt_cgraph_end_fail(RtState *st, int slot, CUgraph graph, bool dist_v,
                              char *ec, char *eb, size_t es, const char *code, const char *msg) {
    if (graph && st->cu.cuGraphDestroy) (void)st->cu.cuGraphDestroy(graph);
    if (dist_v) (void)rt_dist_graph_end_verify(st, slot, false, ec, eb, es);
    (void)rt_cgraph_discard(st, slot);
    rt_cgraph_drain_deferred_frees(st, 0);
    (void)rt_cuda_drain_deferred_private_ws(st);
    if (code) (void)rt_cgraph_fail(ec, eb, es, code, msg);
    return -1;
}

static int rt_cgraph_end(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cgraph_supported(st) || !st->cu.is_capturing) {
        if (st && st->is_cuda && !st->cu.is_capturing) rt_dist_graph_join_pending(st, errbuf, errsz);
        return rt_cgraph_fail_i(errcode, errbuf, errsz, "ERR_INVALID_ARG", "no active CUDA Graph capture");
    }
    if (st->cu.capture_stuck)
        return rt_cgraph_fail_i(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "CUDA Graph capture is stuck active; session poisoned");
    int slot = st->cu.capturing_gid;
    RtCudaGraph *cg = &st->cgraphs[slot];
    int id = cg->id;
    bool failed = cg->failed_capture;
    if (st->cu.aux_forked) { rt_cu_aux_force_join(st); failed = true; }
    if (st->cu.cap_origin_stream && (failed || st->cu.stream != st->cu.cap_origin_stream ||
        rt_streams_get_active_sid(st) != st->cu.cap_origin_sid || rt_streams_has_unjoined(st))) {
        rt_streams_rejoin_captured(st); failed = true;
    }
    char pre_c[64] = {0}, pre_b[256] = {0};
    const bool pre_ok = rt_dist_graph_pre_end(st, slot, pre_c, pre_b, sizeof(pre_b));
    CUstream end_s = st->cu.cap_origin_stream ? st->cu.cap_origin_stream : st->cu.stream;
    CUgraph graph = NULL;
    CUresult r = st->cu.cuStreamEndCapture(end_s, &graph);
    bool unjoined_clean = false;
    if (!rt_cgraph_confirm_capture_ended(st, end_s, r, &unjoined_clean)) {
        if (graph && st->cu.cuGraphDestroy) (void)st->cu.cuGraphDestroy(graph);
        st->poisoned = st->cu.capture_stuck = true;
        rt_dist_graph_abort_stuck(slot);
        (void)rt_op_errf(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "cuStreamEndCapture left capture active: %d", r);
        return -1;
    }
    rt_cgraph_clear_cap_state(st);
    if (r != CUDA_SUCCESS || !graph) {
        rt_cgraph_end_fail(st, slot, graph, true, errcode, errbuf, errsz, NULL, NULL);
        if (r != RT_CUDA_ERROR_STREAM_CAPTURE_INVALIDATED && !unjoined_clean) st->poisoned = true;
        (void)rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "cuStreamEndCapture failed: %d", r);
        return -1;
    }
    if (failed) return rt_cgraph_end_fail(st, slot, graph, true, errcode, errbuf, errsz, "ERR_CUDA", "discarded incomplete CUDA Graph capture");
    if (st->cu_pool_len > INT_MAX - st->n_deferred_frees || !rt_cgraph_reserve_pins(st, slot, st->cu_pool_len + st->n_deferred_frees))
        return rt_cgraph_end_fail(st, slot, graph, false, errcode, errbuf, errsz, "ERR_OOM", "cannot reserve CUDA Graph pin list");
    uint64_t *refs = NULL;
    int n_refs = 0;
    if (st->active_handles > 0) {
        refs = (uint64_t *)malloc((size_t)st->active_handles * sizeof(uint64_t));
        if (!refs) return rt_cgraph_end_fail(st, slot, graph, false, errcode, errbuf, errsz, "ERR_OOM", "cannot retain CUDA Graph handle snapshot");
        int64_t n_refs_i = w8b_cg_snapshot_handles((const uint8_t *)st->slots, (int64_t)sizeof(st->slots),
                                                   st->last_new_slot, st->active_handles, (uint8_t *)refs,
                                                   (int64_t)((size_t)st->active_handles * sizeof(uint64_t)));
        if (n_refs_i < 0) {
            free(refs);
            return rt_cgraph_end_fail(st, slot, graph, false, errcode, errbuf, errsz, "ERR_INTERNAL",
                                      "CUDA Graph handle snapshot failed");
        }
        n_refs = (int)n_refs_i;
    }
    CUgraphExec exec = NULL;
    r = st->cu.cuGraphInstantiateWithFlags(&exec, graph, 0ULL);
    (void)st->cu.cuGraphDestroy(graph);
    if (r != CUDA_SUCCESS || !exec) {
        free(refs);
        if (exec) (void)st->cu.cuGraphExecDestroy(exec);
        rt_cgraph_end_fail(st, slot, NULL, false, errcode, errbuf, errsz, NULL, NULL);
        (void)rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "cuGraphInstantiateWithFlags failed: %d", r);
        return -1;
    }
    int64_t cm[6] = {(int64_t)(uintptr_t)exec, (int64_t)(uintptr_t)refs, n_refs, st->active_handles,
                     (int64_t)(st->cuda_allocs + st->cuda_reuses), st->cu_pool_len};
    if (w8b_cg_end_commit_pool((uint8_t *)cg, (int64_t)sizeof(*cg), (const uint8_t *)st->cu_pool,
                               (int64_t)sizeof(st->cu_pool), (uint8_t *)cg->pinned_pool,
                               (int64_t)((size_t)cg->cap_pinned_pool * sizeof(CudaPoolEntry)),
                               (const uint8_t *)cm, (int64_t)sizeof(cm)) <= 0) {
        free(refs);
        (void)st->cu.cuGraphExecDestroy(exec);
        return rt_cgraph_end_fail(st, slot, NULL, false, errcode, errbuf, errsz, "ERR_INTERNAL",
                                  "CUDA Graph pool commit failed");
    }
    st->cu_pool_len = 0;
    st->cu_pool_bytes = 0;
    bool drain_ok = rt_cuda_drain_deferred_private_ws_ex(st, false);
    if (!rt_dist_graph_end_verify(st, slot, pre_ok && drain_ok, errcode, errbuf, errsz)) {
        if (!drain_ok) st->poisoned = true;
        (void)rt_cgraph_discard(st, slot); rt_cgraph_drain_deferred_frees(st, 0);
        if (!drain_ok) rt_cgraph_fail(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "deferred CUDA Graph workspace release failed");
        else if (errcode && !errcode[0] && pre_c[0]) { strcpy(errcode, pre_c); if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s", pre_b); }
        return -1;
    }
    if (!drain_ok) st->poisoned = true;
    rt_cgraph_drain_deferred_frees(st, slot);
    if (st->cublaslt && st->cublaslt->reap_pending) rt_cgraph_reap_lt(st);
    return id;
}

static int rt_cgraph_lookup_slot(RtState *st, int id) {
    if (!st) return 0;
    int slot = (int)w4a_cg_id_to_slot((int64_t)id);
    return (slot > 0 && st->cgraphs[slot].in_use && st->cgraphs[slot].id == id) ? slot : 0;
}

static int rt_cgraph_lookup(RtState *st, int id) { return rt_cgraph_lookup_slot(st, id); }

static bool rt_cgraph_handles_live(RtState *st, RtCudaGraph *cg) {
    return w8b_cg_handles_live((uint8_t *)cg, (int64_t)sizeof(*cg), (const uint8_t *)cg->ref_handles,
                               cg->ref_handles ? (int64_t)((size_t)cg->n_ref_handles * sizeof(uint64_t)) : 0,
                               (uint8_t *)st->slots, (int64_t)sizeof(st->slots),
                               (int64_t)(st->cuda_allocs + st->cuda_reuses), st->active_handles,
                               (int64_t)st->comp_epoch) != 0;
}

static bool rt_cgraph_run(RtState *st, int id, bool do_sync, int repeat, bool profile,
                          char *errcode, char *errbuf, size_t errsz) {
    int slot = rt_cgraph_lookup_slot(st, id);
    if (!rt_cgraph_supported(st) || slot == 0 || !st->cgraphs[slot].exec || st->poisoned || st->cu.is_capturing)
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid CUDA Graph id, repeat, or capture state");
    RtCudaGraph *cg = &st->cgraphs[slot];
    if (rt_dist_graph_run_refused(slot, errcode, errbuf, errsz)) return false;
    bool is_dist = rt_dist_graph_has(slot);
    char lec[64] = {0}, leb[256] = {0};
    bool local_ok = (repeat > 0)
                        ? (!(is_dist && !do_sync) || rt_cgraph_fail(lec, leb, sizeof(leb), "ERR_INVALID_ARG", "distributed CUDA Graph replay requires sync=1"))
                        : rt_cgraph_fail(lec, leb, sizeof(leb), "ERR_INVALID_ARG", "invalid CUDA Graph id, repeat, or capture state");
    local_ok = local_ok && rt_cuda_flash_validate_graph_slots(st, cg, lec, leb, sizeof(leb)) &&
               rt_sk_cgraph_validate(st, cg, lec, leb, sizeof(leb)) &&
               (rt_cgraph_handles_live(st, cg) || rt_cgraph_fail(lec, leb, sizeof(leb), "ERR_STALE_HANDLE", "CUDA Graph capture handles must remain live")) &&
               rt_dma_cap_graph_validate(st, slot, lec, leb, sizeof(leb)) &&
               rt_optim_cgraph_check_and_note(st, cg, repeat, false, lec, leb, sizeof(leb));
    if (is_dist) {
        if (local_ok) local_ok = rt_dma_cap_graph_wait_ev(st, slot, st->cu.stream, lec, leb, sizeof(leb));
        bool ok = rt_dist_graph_run(st, slot, repeat, profile, local_ok ? NULL : lec, local_ok ? NULL : leb, errcode, errbuf, errsz);
        if (ok && !rt_dma_cap_graph_post_launch(st, slot, st->cu.stream, errcode, errbuf, errsz)) return false;
        if (ok && !rt_dma_cap_check_poison(st, -1, errcode, errbuf, errsz)) return false;
        return ok;
    }
    if (!local_ok) return rt_cgraph_fail(errcode, errbuf, errsz, lec, leb);
    RtEmbHistSlot *eh_slot = NULL;
    if (cg->emb_hist_pushes > 0) {
        eh_slot = rt_emb_hist_find(st, cg->emb_hist_handle, true);
        if (!eh_slot) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_OOM", "CGRAPH_LAUNCH: lazy embedding history tracker table full");
        if (w4a_cg_emb_hist_ok(eh_slot->rel_steps, cg->emb_hist_pushes, repeat, cg->emb_hist_cap) == 0)
            return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CGRAPH_LAUNCH: lazy embedding history full (EMB_HIST_FULL); call PT_EMB_LAZY_FLUSH");
        eh_slot->tstate_handle = cg->emb_tstate_handle; eh_slot->max_hist = cg->emb_hist_cap;
    }
    if (do_sync) st->last_batch_ms = 0.0;
    CUgraphExec exec = cg->exec; CUstream stream = st->cu.stream;
    if (!rt_dma_cap_graph_wait_ev(st, slot, stream, errcode, errbuf, errsz)) return false;
    bool use_ev = do_sync && profile && st->cu.has_batch_events && st->cu.cuEventRecord && st->cu.cuEventElapsedTime &&
                  st->cu.cuEventRecord(st->cu.ev_start, stream) == CUDA_SUCCESS;
    CUresult (*launch)(CUgraphExec, CUstream) = st->cu.cuGraphLaunch;
    for (int it = 0; it < repeat; ++it) {
        CUresult r = launch(exec, stream);
        if (r != CUDA_SUCCESS) {
            st->cuda_launches += (uint64_t)it;
            if (it > 0) (void)rt_optim_cgraph_check_and_note(st, cg, it, true, NULL, NULL, 0);
            if (eh_slot) eh_slot->rel_steps += cg->emb_hist_pushes * it;
            st->poisoned = true;
            return rt_op_errf(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "cuGraphLaunch failed: %d", r);
        }
    }
    st->cuda_launches += (uint64_t)repeat;
    (void)rt_optim_cgraph_check_and_note(st, cg, repeat, true, NULL, NULL, 0);
    if (eh_slot) eh_slot->rel_steps += cg->emb_hist_pushes * repeat;
    st->comp_any_slot_epoch = st->comp_epoch ? st->comp_epoch : 1u;
    if (!rt_dma_cap_graph_post_launch(st, slot, stream, errcode, errbuf, errsz)) return false;
    if (do_sync) {
        if (use_ev) use_ev = st->cu.cuEventRecord(st->cu.ev_stop, stream) == CUDA_SUCCESS;
        if (rt_cuda_sync(st) != CUDA_SUCCESS)
            return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "CUDA sync after graph launch failed");
        if (!rt_dma_cap_check_poison(st, -1, errcode, errbuf, errsz)) return false;
        float ms = 0.0f;
        if (use_ev && st->cu.cuEventElapsedTime(&ms, st->cu.ev_start, st->cu.ev_stop) == CUDA_SUCCESS)
            st->last_batch_ms = (double)ms / (double)repeat;
    }
    return true;
}

static bool rt_cgraph_free(RtState *st, int id, char *errcode, char *errbuf, size_t errsz) {
    int slot = rt_cgraph_lookup_slot(st, id);
    int64_t caps = rt_cg_caps(st, 0);
    int64_t fc = w4a_cg_free_check(slot, (caps >> 4) & 1, st->cu.capturing_gid, (caps >> 13) & 1, st->poisoned ? 1 : 0);
    if (fc == -1) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid CUDA Graph id");
    if (fc == -2) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CUDA Graph is still being captured");
    if (fc == -3) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_UNSUPPORTED", "CGRAPH_FREE during capture requires cuThreadExchangeStreamCaptureMode");
    if (fc < 0) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "session poisoned; CUDA Graph storage quarantined");
    if (!st->cu.is_capturing && !rt_streams_drain_all(st, false))
        return rt_cgraph_fail(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_DIST_TIMEOUT", "CUDA Graph sync failed; storage retained");
    if (!rt_cgraph_discard(st, slot))
        return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_SESSION_POISONED", "CUDA Graph destroy or workspace release failed; session poisoned");
    return true;
}

static bool rt_cuda_copy_into(RtState *st, RtSlot *src, RtSlot *dst, char *errcode, char *errbuf, size_t errsz) {
    if (!src || !dst || rt_slot_is_readonly(dst)) return rt_cgraph_fail(errcode, errbuf, errsz, "ERR_INVALID_ARG", "COPY_INTO requires matching writable CUDA slots");
    RtCgSlotMeta sm = { (uint64_t)src->dev_ptr, src->numel, (uint64_t)src->nbytes, (uint32_t)src->dtype, src->is_cuda ? 1u : 0u };
    RtCgSlotMeta dm = { (uint64_t)dst->dev_ptr, dst->numel, (uint64_t)dst->nbytes, (uint32_t)dst->dtype, dst->is_cuda ? 1u : 0u };
    int64_t rc = w4a_cg_copy_into_check((const uint8_t *)&sm, (int64_t)sizeof(sm), (const uint8_t *)&dm, (int64_t)sizeof(dm), (rt_cg_caps(st, 0) >> 7) & 15);
    if (rc == 0) return true;
    if (rc < 0)
        return rt_cgraph_fail(errcode, errbuf, errsz, rc == -1 ? "ERR_INVALID_ARG" : "ERR_UNSUPPORTED",
                              rc == -1 ? "COPY_INTO requires matching writable CUDA slots" : "capture requires asynchronous D2D copy");
    CUresult r = (rc == 1) ? st->cu.cuMemcpyDtoDAsync_v2(dst->dev_ptr, src->dev_ptr, src->nbytes, st->cu.stream)
                           : st->cu.cuMemcpyDtoD_v2(dst->dev_ptr, src->dev_ptr, src->nbytes);
    if (r != CUDA_SUCCESS) return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "COPY_INTO failed: %d", r);
    if (!st->cu.is_capturing) rt_emb_hist_reset_handle(st, rt_slot_handle(st, dst), false);
    return true;
}

static CUresult rt_cuda_mem_free_stuck_noop(CUdeviceptr p) { (void)p; return CUDA_SUCCESS; }
static CUresult rt_cuda_graph_exec_destroy_stuck_noop(CUgraphExec e) { (void)e; return CUDA_SUCCESS; }
static CUresult rt_cuda_stream_sync_stuck_noop(CUstream s) { (void)s; return CUDA_SUCCESS; }
static CUresult rt_cuda_event_sync_stuck_noop(CUevent e) { (void)e; return CUDA_SUCCESS; }

static void rt_cgraph_shutdown_all_prepare(RtState *st) {
    if (st->cu.is_capturing) (void)rt_cgraph_abort_capture(st);
    if (st->cu.is_capturing || st->cu.capture_stuck) {
        st->cu.cuMemFree_v2 = rt_cuda_mem_free_stuck_noop;
        if (st->cu.cuGraphExecDestroy) st->cu.cuGraphExecDestroy = rt_cuda_graph_exec_destroy_stuck_noop;
        if (st->cu.cuStreamSynchronize) st->cu.cuStreamSynchronize = rt_cuda_stream_sync_stuck_noop;
        if (st->cu.cuEventSynchronize) st->cu.cuEventSynchronize = rt_cuda_event_sync_stuck_noop;
        return;
    }
    (void)rt_streams_drain_all(st, true);
}

static void rt_cgraph_shutdown_all(RtState *st) {
    if (st->cu.is_capturing) (void)rt_cgraph_abort_capture(st);
    int64_t caps = rt_cg_caps(st, 0);
    bool cap_blocked = (caps & 2048) != 0, dev_free_ok = (caps & 4096) != 0;
    uint64_t execs[RT_MAX_CGRAPHS * 2], def_ptrs[RT_MAX_DEFERRED_FREES];
    int64_t pk = w8b_cg_shutdown_drain((const uint8_t *)st->cgraphs, (int64_t)sizeof(st->cgraphs),
                                       (uint8_t *)st->deferred_frees, (int64_t)sizeof(st->deferred_frees),
                                       st->n_deferred_frees, (uint8_t *)execs, (int64_t)sizeof(execs),
                                       (uint8_t *)def_ptrs, (int64_t)sizeof(def_ptrs));
    int64_t ne = (pk >= 0) ? (pk >> 16) : 0, nd = (pk >= 0) ? (pk & 0xffff) : 0;
    st->n_deferred_frees = 0;
    st->live_cgraph_count = 0;
    for (int64_t i = 0; i < ne; ++i) {
        int g = (int)execs[i * 2];
        CUgraphExec ex = (CUgraphExec)(uintptr_t)execs[i * 2 + 1];
        RtCudaGraph *cg = &st->cgraphs[g];
        rt_dist_graph_release(st, g); rt_dma_cap_graph_release(st, g);
        if (ex) {
            if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)ex);
            else if (st->cu.cuGraphExecDestroy) (void)st->cu.cuGraphExecDestroy(ex);
        }
        (void)rt_cuda_free_ws_chain(st, &cg->private_ws, NULL, dev_free_ok, false);
        if (dev_free_ok) for (int p = 0; p < cg->n_pinned_pool; ++p) if (cg->pinned_pool[p].dev_ptr) (void)st->cu.cuMemFree_v2(cg->pinned_pool[p].dev_ptr);
        free(cg->pinned_pool); free(cg->flash_handles); free(cg->ref_handles); free(cg->owned);
        memset(cg, 0, sizeof(*cg));
    }
    if (dev_free_ok) for (int64_t i = 0; i < nd; ++i) (void)st->cu.cuMemFree_v2((CUdeviceptr)def_ptrs[i]);
    rt_cuda_free_deferred_private_ws_chunks(st, dev_free_ok);
}
#else
static inline bool rt_cgraph_supported(const RtState *st) { (void)st; return false; }
static inline bool rt_cgraph_plan_supported(const RtState *st) { (void)st; return false; }
static inline bool rt_cuda_upload_capturable(size_t n) { (void)n; return false; }
static inline CUresult rt_cuda_upload_bytes_cap_safe(RtState *st, CUdeviceptr d, const void *s, size_t n) {
    if (n == 0u) return CUDA_SUCCESS;
    if (st && !st->cu.is_capturing && st->cu.cuMemcpyHtoD_v2) return st->cu.cuMemcpyHtoD_v2(d, s, n);
    return 801;
}
static inline bool rt_cgraph_pin(RtState *st, int g, CUdeviceptr p, size_t n) { (void)st; (void)g; (void)p; (void)n; return false; }
static inline bool rt_cgraph_reserve_owned(RtState *st) { return !st || !st->cu.is_capturing; }
static inline void rt_cgraph_note_alloc(RtState *st, CUdeviceptr p) { (void)st; (void)p; }
static inline bool rt_cgraph_park_free(RtState *st, CUdeviceptr p, size_t n) { (void)st; (void)p; (void)n; return false; }
static inline void rt_cgraph_drain_deferred_frees(RtState *st, int g) { (void)st; (void)g; }
static inline CUresult rt_cuda_mem_alloc_cap_safe(RtState *st, CUdeviceptr *p, size_t n) {
    if (st && !st->cu.is_capturing && st->cu.cuMemAlloc_v2) return st->cu.cuMemAlloc_v2(p, n);
    if (p) *p = 0;
    return 801;
}
static inline size_t rt_cg_ws_capacity(size_t n) { return n; }
static inline CUdeviceptr rt_cg_capture_ws_entry(RtState *st, int g, CudaPoolEntry *w, size_t n) {
    (void)st; (void)g; (void)w; (void)n; return 0;
}
static inline CUdeviceptr rt_cg_capture_stream_ws(RtState *st, int g, RtCgStreamWsTable *t, CUstream s, size_t n) {
    (void)st; (void)g; (void)t; (void)s; (void)n; return 0;
}
static inline bool rt_cg_no_leaves(char *ec, char *eb, size_t es) {
    return rt_cgraph_fail(ec, eb, es, "ERR_NO_CUDA", "CUDA graph leaves require ALIEN_ML_HAVE_W4A_LEAVES");
}
static inline bool rt_cgraph_discard(RtState *st, int g) { (void)st; (void)g; return false; }
static inline bool rt_cu_aux_ensure(RtState *st, char *ec, char *eb, size_t es) { (void)st; return rt_cg_no_leaves(ec, eb, es); }
static inline void rt_cu_aux_force_join(RtState *st) { (void)st; }
static inline bool rt_cu_aux_fork(RtState *st, char *ec, char *eb, size_t es) { (void)st; return rt_cg_no_leaves(ec, eb, es); }
static inline bool rt_cu_aux_use(RtState *st, int w, char *ec, char *eb, size_t es) { (void)st; (void)w; return rt_cg_no_leaves(ec, eb, es); }
static inline bool rt_cu_aux_join(RtState *st, char *ec, char *eb, size_t es) { (void)st; return rt_cg_no_leaves(ec, eb, es); }
static inline bool rt_cgraph_confirm_capture_ended(RtState *st, CUstream s, CUresult rc, bool *u) {
    (void)st; (void)s; (void)rc; if (u) *u = false; return false;
}
static inline bool rt_cgraph_abort_capture(RtState *st) { (void)st; return false; }
static inline bool rt_cgraph_begin_decl(RtState *st, int pg, char *ec, char *eb, size_t es) { (void)st; (void)pg; return rt_cg_no_leaves(ec, eb, es); }
static inline bool rt_cgraph_begin(RtState *st, char *ec, char *eb, size_t es) { return rt_cgraph_begin_decl(st, -1, ec, eb, es); }
static inline int rt_cgraph_end(RtState *st, char *ec, char *eb, size_t es) { (void)st; (void)rt_cg_no_leaves(ec, eb, es); return -1; }
static inline int rt_cgraph_lookup_slot(RtState *st, int id) { (void)st; (void)id; return 0; }
static inline int rt_cgraph_lookup(RtState *st, int id) { (void)st; (void)id; return 0; }
static inline bool rt_cgraph_run(RtState *st, int id, bool sy, int rp, bool pr, char *ec, char *eb, size_t es) {
    (void)st; (void)id; (void)sy; (void)rp; (void)pr; return rt_cg_no_leaves(ec, eb, es);
}
static inline bool rt_cgraph_free(RtState *st, int id, char *ec, char *eb, size_t es) { (void)st; (void)id; return rt_cg_no_leaves(ec, eb, es); }
static inline bool rt_cuda_copy_into(RtState *st, RtSlot *src, RtSlot *dst, char *ec, char *eb, size_t es) {
    if (!st || !st->is_cuda || !st->cu.loaded || !src || !dst || !src->is_cuda || !dst->is_cuda ||
        rt_slot_is_readonly(dst) || src->dtype != dst->dtype || src->numel != dst->numel || src->nbytes != dst->nbytes)
        return rt_cgraph_fail(ec, eb, es, "ERR_INVALID_ARG", "COPY_INTO requires matching writable CUDA slots");
    if (st->cu.is_capturing)
        return rt_cgraph_fail(ec, eb, es, "ERR_NO_CUDA", "CUDA graph capture requires ALIEN_ML_HAVE_W4A_LEAVES");
    if (src->nbytes == 0u || src->dev_ptr == dst->dev_ptr) return true;
    if (!st->cu.cuMemcpyDtoDAsync_v2 && !st->cu.cuMemcpyDtoD_v2)
        return rt_cgraph_fail(ec, eb, es, "ERR_UNSUPPORTED", "COPY_INTO requires a CUDA D2D copy function");
    CUresult r = st->cu.cuMemcpyDtoDAsync_v2
                     ? st->cu.cuMemcpyDtoDAsync_v2(dst->dev_ptr, src->dev_ptr, src->nbytes, st->cu.stream)
                     : st->cu.cuMemcpyDtoD_v2(dst->dev_ptr, src->dev_ptr, src->nbytes);
    if (r != CUDA_SUCCESS) {
        if (ec) strcpy(ec, "ERR_CUDA");
        if (eb && es > 0) snprintf(eb, es, "COPY_INTO failed: %d", r);
        return false;
    }
    rt_emb_hist_reset_handle(st, rt_slot_handle(st, dst), false);
    return true;
}
static inline void rt_cgraph_shutdown_all_prepare(RtState *st) { (void)st; }
static inline void rt_cgraph_shutdown_all(RtState *st) {
    (void)st;
    /* Keep CUDA-graph sibling static hooks warning-free under -Werror in non-PTX builds. */
    (void)rt_dma_cap_graph_clear_cap; (void)rt_dma_cap_graph_release; (void)rt_dma_cap_graph_validate;
    (void)rt_dma_cap_graph_wait_ev; (void)rt_dma_cap_graph_post_launch; (void)rt_dma_rmsnorm_prepare_capture;
    (void)rt_streams_cap_reset; (void)rt_streams_has_unjoined; (void)rt_streams_rejoin_captured;
    (void)rt_streams_cleanup_unjoined; (void)rt_dist_graph_clear_pending; (void)rt_dist_graph_note_abort;
    (void)rt_dist_graph_abort_stuck; (void)rt_dist_graph_decl_ok; (void)rt_dist_graph_declare;
    (void)rt_dist_graph_note_begin_fail; (void)rt_dist_graph_release; (void)rt_dist_graph_end_verify;
    (void)rt_dist_graph_join_pending; (void)rt_dist_graph_pre_end; (void)rt_dist_graph_run_refused;
    (void)rt_dist_graph_note_decl_fail; (void)rt_cublaslt_on_cgraph_free;
    (void)rt_lt_ensure_cgraph_workspace; (void)rt_cublaslt_tune_pending_for_cgraph;
    (void)rt_optim_sync_inexact_steps;
}
#endif

#endif /* ALIEN_ML_RT_CUDA_GRAPH_H */
