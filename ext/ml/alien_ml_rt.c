#include "rt_common.h"
#include "rt_path_guard.h"
#include "rt_cublas.h"
#include "rt_cublaslt.h"
#include "rt_cuda_kernels.h"
/* CR1-W1 begin */
#include "rt_cpu_bf16.h"
/* CR1-W1 end */
#include "rt_neon_ops.h"
#include "rt_metal_ops.h"
#include "rt_vulkan_dispatch.h" /* public types only in legacy single-TU builds */
#include "rt_metal_dispatch.h"
#include "rt_qdecode.h"
#include "rt_ops.h"
#include "rt_gemm.h"
/* CR1-W3 begin */
#include "rt_cpu_fused_ops.h"
/* CR1-W3 end */
#include "rt_tbe_ops.h"
#include "rt_dyn_emb.h"
/* CR1-W2 begin */
#include "rt_interact_ops.h"
/* CR1-W2 end */
#include "rt_dist.h"
#include "rt_cuda_sm90a_wgmma.h"
#include "rt_cuda_flash_b128.h"
#include "rt_cuda_flash_bwd_v2.h"
#include "rt_cuda_flash_attn.h"
#include "rt_cuda_graph.h"
#include "rt_cuda_recsys.h"
#include "rt_cuda_plan_ops.h"
#include "rt_qgemm_fp8.h"
#include "rt_cuda_streams.h"
#include "rt_cuda_fsdp_overlap.h"
#include "rt_dist_shm_dma.h"
#include "rt_hybrid_tbe.h"
#include "rt_cuda_skinny_gemm.h"
#include "rt_cuda_xform_ops.h"
#include "rt_cuda_vit_fused.h"
#include "rt_cuda_recsys_v2.h"
#include "rt_cuda_optim.h"
#include "rt_cuda_optim_guard.h" /* CR11-W3 */
#include "rt_cuda_quant.h"
#include "rt_cuda_paged_attn.h"
#include "rt_cuda_kv_quant.h"
#include "rt_cuda_lora.h"
#include "rt_cuda_sampling.h"
#include "rt_cuda_quant_w4_turbo.h"
#include "rt_shm.h"
/* CR1-W4 begin */
#include "rt_ann_ops.h"
/* CR1-W4 end */

#ifndef ALIEN_ML_HAVE_W7_RT_LEAVES
#error "ext/ml/alien_ml_rt.c requires -DALIEN_ML_HAVE_W7_RT_LEAVES and rt_daemon_leaves_{wire,compute,batch,rpc}.o (Wave 7-RT)"
#endif

/* Freestanding Typed Alien-S Wave 7-RT daemon leaves (ext/ml/kernels/rt_daemon_leaves_*.aln). */
typedef struct { int64_t t0_off, t1_off, t2_off, t2_len, rest_off; uint64_t req_id; int64_t flags; } W7Header3;
typedef struct { int64_t nl_pos, status; } W7ScanLineOut;
typedef struct { int64_t op, dtype, n_refs, flags, str_tok, f_tok0, f_tok1, f_tok2, err_code, err_sub, ref_tok[6]; uint64_t ref_h[6]; int64_t iargs[10], shape[8], in_st[8], out_st[8]; } W7CompReq;
typedef struct { int64_t kind, dtype, val_off, val_len; } W7KernArgHdr;
typedef struct { uint64_t nblk, chunk, words, boff, poff; int64_t dummy; } W7GnormPlan;
typedef struct { int64_t is_bwd, v_dim, d_dim, l_in, b_dim, mode, s0_dt, sv_dt, so_dt, su_dt, sw_dt, s0_n, sv_n, so_n, su_n; } W7EmbTblIn;
typedef struct { int64_t sw_n, has_sw, su_ro, dev_ok; } W7EmbTblIn2;
typedef struct { int64_t v_dim, d_dim, is_f16, sw_dt, sg_dt, sa_dt, sw_n, sg_n, sa_n, ro_bad, cur_op, t_idx; } W7RwadTblIn;
typedef struct { int64_t kind, n_slots, f_tok; uint64_t sch0, sch1, h[5]; int64_t off[5], iargs[6], tmp[3], has_mask, err_kind; } W7Fp8Req;
typedef struct { int64_t is_cuda, dtype, numel; uint64_t dev_ptr; int64_t slot_id; } W7Fp8Slot;
typedef struct { int64_t is_ptx; uint64_t bx, by, bz, smem, dyn_smem; int64_t naliases; uint64_t blob_id; } W7KernLoadReq;
typedef struct { int64_t kid; uint64_t gx, gy, gz, bx, by, bz; int64_t chk, nargs; uint64_t dyn_smem; } W7KernLaunchReq;
typedef struct { int64_t kind, pg_id, seq_num, a0, a1, a2; uint64_t h0, h1; int64_t op_tok, red_op, has_h1, err; } W7DistReq;
typedef struct { int64_t kind, has_psw, dtype, err; uint64_t sr_seed, sr_step, h[7]; int64_t iargs[7]; } W7TbeReq;

/* Pin every ABI struct size, field offset, and enum value consumed by Wave 7-RT Alien-S leaves. */
#define W7_O(S, f, o) (offsetof(S, f) == (o))
_Static_assert(sizeof(W7Header3) == 56 && W7_O(W7Header3, t0_off, 0) && W7_O(W7Header3, t1_off, 8) &&
               W7_O(W7Header3, t2_off, 16) && W7_O(W7Header3, t2_len, 24) && W7_O(W7Header3, rest_off, 32) &&
               W7_O(W7Header3, req_id, 40) && W7_O(W7Header3, flags, 48), "W7Header3");
_Static_assert(sizeof(W7ScanLineOut) == 16 && W7_O(W7ScanLineOut, nl_pos, 0) && W7_O(W7ScanLineOut, status, 8), "W7ScanLineOut");
_Static_assert(sizeof(W7CompReq) == 448 && W7_O(W7CompReq, op, 0) && W7_O(W7CompReq, dtype, 8) &&
               W7_O(W7CompReq, n_refs, 16) && W7_O(W7CompReq, flags, 24) && W7_O(W7CompReq, str_tok, 32) &&
               W7_O(W7CompReq, f_tok0, 40) && W7_O(W7CompReq, f_tok1, 48) && W7_O(W7CompReq, f_tok2, 56) &&
               W7_O(W7CompReq, err_code, 64) && W7_O(W7CompReq, err_sub, 72) && W7_O(W7CompReq, ref_tok, 80) &&
               W7_O(W7CompReq, ref_h, 128) && W7_O(W7CompReq, iargs, 176) && W7_O(W7CompReq, shape, 256) &&
               W7_O(W7CompReq, in_st, 320) && W7_O(W7CompReq, out_st, 384), "W7CompReq");
_Static_assert(sizeof(W7KernArgHdr) == 32 && W7_O(W7KernArgHdr, kind, 0) && W7_O(W7KernArgHdr, dtype, 8) &&
               W7_O(W7KernArgHdr, val_off, 16) && W7_O(W7KernArgHdr, val_len, 24), "W7KernArgHdr");
_Static_assert(sizeof(W7GnormPlan) == 48 && W7_O(W7GnormPlan, nblk, 0) && W7_O(W7GnormPlan, chunk, 8) &&
               W7_O(W7GnormPlan, words, 16) && W7_O(W7GnormPlan, boff, 24) && W7_O(W7GnormPlan, poff, 32) &&
               W7_O(W7GnormPlan, dummy, 40), "W7GnormPlan");
_Static_assert(sizeof(W7EmbTblIn) == 120 && W7_O(W7EmbTblIn, is_bwd, 0) && W7_O(W7EmbTblIn, v_dim, 8) &&
               W7_O(W7EmbTblIn, d_dim, 16) && W7_O(W7EmbTblIn, l_in, 24) && W7_O(W7EmbTblIn, b_dim, 32) &&
               W7_O(W7EmbTblIn, mode, 40) && W7_O(W7EmbTblIn, s0_dt, 48) && W7_O(W7EmbTblIn, sv_dt, 56) &&
               W7_O(W7EmbTblIn, so_dt, 64) && W7_O(W7EmbTblIn, su_dt, 72) && W7_O(W7EmbTblIn, sw_dt, 80) &&
               W7_O(W7EmbTblIn, s0_n, 88) && W7_O(W7EmbTblIn, sv_n, 96) && W7_O(W7EmbTblIn, so_n, 104) &&
               W7_O(W7EmbTblIn, su_n, 112), "W7EmbTblIn");
_Static_assert(sizeof(W7EmbTblIn2) == 32 && W7_O(W7EmbTblIn2, sw_n, 0) && W7_O(W7EmbTblIn2, has_sw, 8) &&
               W7_O(W7EmbTblIn2, su_ro, 16) && W7_O(W7EmbTblIn2, dev_ok, 24), "W7EmbTblIn2");
_Static_assert(sizeof(W7RwadTblIn) == 96 && W7_O(W7RwadTblIn, v_dim, 0) && W7_O(W7RwadTblIn, d_dim, 8) &&
               W7_O(W7RwadTblIn, is_f16, 16) && W7_O(W7RwadTblIn, sw_dt, 24) && W7_O(W7RwadTblIn, sg_dt, 32) &&
               W7_O(W7RwadTblIn, sa_dt, 40) && W7_O(W7RwadTblIn, sw_n, 48) && W7_O(W7RwadTblIn, sg_n, 56) &&
               W7_O(W7RwadTblIn, sa_n, 64) && W7_O(W7RwadTblIn, ro_bad, 72) && W7_O(W7RwadTblIn, cur_op, 80) &&
               W7_O(W7RwadTblIn, t_idx, 88), "W7RwadTblIn");
_Static_assert(sizeof(W7Fp8Req) == 208 && W7_O(W7Fp8Req, kind, 0) && W7_O(W7Fp8Req, n_slots, 8) &&
               W7_O(W7Fp8Req, f_tok, 16) && W7_O(W7Fp8Req, sch0, 24) && W7_O(W7Fp8Req, sch1, 32) &&
               W7_O(W7Fp8Req, h, 40) && W7_O(W7Fp8Req, off, 80) && W7_O(W7Fp8Req, iargs, 120) &&
               W7_O(W7Fp8Req, tmp, 168) && W7_O(W7Fp8Req, has_mask, 192) && W7_O(W7Fp8Req, err_kind, 200), "W7Fp8Req");
_Static_assert(sizeof(W7Fp8Slot) == 40 && W7_O(W7Fp8Slot, is_cuda, 0) && W7_O(W7Fp8Slot, dtype, 8) &&
               W7_O(W7Fp8Slot, numel, 16) && W7_O(W7Fp8Slot, dev_ptr, 24) && W7_O(W7Fp8Slot, slot_id, 32), "W7Fp8Slot");
_Static_assert(sizeof(W7KernLoadReq) == 64 && W7_O(W7KernLoadReq, is_ptx, 0) && W7_O(W7KernLoadReq, bx, 8) &&
               W7_O(W7KernLoadReq, by, 16) && W7_O(W7KernLoadReq, bz, 24) && W7_O(W7KernLoadReq, smem, 32) &&
               W7_O(W7KernLoadReq, dyn_smem, 40) && W7_O(W7KernLoadReq, naliases, 48) && W7_O(W7KernLoadReq, blob_id, 56), "W7KernLoadReq");
_Static_assert(sizeof(W7KernLaunchReq) == 80 && W7_O(W7KernLaunchReq, kid, 0) && W7_O(W7KernLaunchReq, gx, 8) &&
               W7_O(W7KernLaunchReq, gy, 16) && W7_O(W7KernLaunchReq, gz, 24) && W7_O(W7KernLaunchReq, bx, 32) &&
               W7_O(W7KernLaunchReq, by, 40) && W7_O(W7KernLaunchReq, bz, 48) && W7_O(W7KernLaunchReq, chk, 56) &&
               W7_O(W7KernLaunchReq, nargs, 64) && W7_O(W7KernLaunchReq, dyn_smem, 72), "W7KernLaunchReq");
_Static_assert(sizeof(W7DistReq) == 96 && W7_O(W7DistReq, kind, 0) && W7_O(W7DistReq, pg_id, 8) &&
               W7_O(W7DistReq, seq_num, 16) && W7_O(W7DistReq, a0, 24) && W7_O(W7DistReq, a1, 32) &&
               W7_O(W7DistReq, a2, 40) && W7_O(W7DistReq, h0, 48) && W7_O(W7DistReq, h1, 56) &&
               W7_O(W7DistReq, op_tok, 64) && W7_O(W7DistReq, red_op, 72) && W7_O(W7DistReq, has_h1, 80) &&
               W7_O(W7DistReq, err, 88), "W7DistReq");
_Static_assert(sizeof(W7TbeReq) == 160 && W7_O(W7TbeReq, kind, 0) && W7_O(W7TbeReq, has_psw, 8) &&
               W7_O(W7TbeReq, dtype, 16) && W7_O(W7TbeReq, err, 24) && W7_O(W7TbeReq, sr_seed, 32) &&
               W7_O(W7TbeReq, sr_step, 40) && W7_O(W7TbeReq, h, 48) && W7_O(W7TbeReq, iargs, 104), "W7TbeReq");
_Static_assert(DT_F32 == 0 && DT_F64 == 1 && DT_I32 == 2 && DT_U32 == 3 && DT_I64 == 4 &&
               DT_U64 == 5 && DT_BOOL == 6 && DT_F16 == 7 && DT_BF16 == 8 && DT_U8 == 9 &&
               RT_FP8_DT_E4M3 == 0 && RT_FP8_DT_BF16 == 2 && RT_FP8_DT_F32 == 4, "RtDtype/Fp8 enums");
_Static_assert(RT_MAX_SLOTS == 32768 && RT_MAX_SLOT_BYTES == 68719476736ULL && RT_DIST_MAX_WORLD == 256 &&
               RT_PLAN_MAX_IO == 4096 && RT_PLAN_MMAP_EXT_INLINE == 8 && RT_MAX_KERNELS == 4096 &&
               RT_MAX_KERNEL_ARGS == 64 && RT_MAX_ALIASES == 32 && RT_EW_CHAIN_MAX_STEPS == 16 &&
               RT_HOST_POOL_MAX_ALLOC == 16777216, "rt_common");
_Static_assert(RT_TBE_FP8 == 9 && RT_OPTIM_MAGIC == 0x4F50544DULL && RT_OPTIM_KIND_G == 1 &&
               RT_PLAN_EMB_F_MEAN == 1ULL && RT_PLAN_EMB_F_HAS_W == 2ULL &&
               RT_PLAN_EMB_F_IDX_I64 == 4ULL && RT_PLAN_EMB_F_OFF_I64 == 8ULL, "TBE/Optim/Emb");
_Static_assert(sizeof(RtAlias) == 8 && W7_O(RtAlias, ro_idx, 0) && W7_O(RtAlias, mut_idx, 4) &&
               sizeof(RtPlanMmapCache) == 592 && W7_O(RtPlanMmapCache, n_ext_handles, 4) &&
               W7_O(RtPlanMmapCache, has_non_tbe_in, 8) && W7_O(RtPlanMmapCache, ext_handles, 16) &&
               W7_O(RtPlanMmapCache, non_tbe_in_mask, 80), "RtAlias/MmapCache");
#undef W7_O

#define W7R const uint8_t *, int64_t
#define W7W uint8_t *, int64_t
#define W7I int64_t
/* Wire leaves (23). */
extern W7I w7rt_wire_clean(W7W, W7R);
extern W7I w7rt_fmt_ok_u64(W7W, W7I, W7I);
extern W7I w7rt_fmt_ok_hdr(W7W, W7I, W7R, W7I);
extern W7I w7rt_fmt_err(W7W, W7I, W7I, W7R, W7R, W7I);
extern W7I w7rt_split_ws(W7W, W7W, W7I);
extern W7I w7rt_parse_header3(W7W, W7W);
extern W7I w7rt_hex_nibble(W7I);
extern W7I w7rt_hex_decode(W7R, W7W, W7I);
extern W7I w7rt_fmt_download_inline(W7R, W7I, W7W);
extern W7I w7rt_scan_recv_line(W7R, W7I, W7I, W7W);
extern W7I w7rt_host_bucket_for(W7I, W7W);
extern W7I w7rt_sanitize_dev_name(W7W);
extern W7I w7rt_fmt_cu_pool_kv(W7W, W7R, W7I);
extern W7I w7rt_fmt_slot_info(W7W, W7R, W7R, W7I);
extern W7I w7rt_fmt_kernel_list_entry(W7W, W7R, W7R, W7R, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I);
extern W7I w7rt_fmt_u64_list(W7W, W7R, W7I);
extern W7I w7rt_fmt_info_payload(W7W, W7R, W7R, W7R);
extern W7I w7rt_fmt_plan_profile(W7W, W7R, W7R, W7R, W7R, W7R, W7R, W7R);
extern W7I w7rt_fmt_blob_paths(W7W, W7W, W7R, W7I);
extern W7I w7rt_fmt_session_paths(W7W, W7W, W7W, W7R, W7I, W7I, W7I);
extern W7I w7rt_parse_cli_scan(W7R, W7R, W7I, W7W);
extern W7I w7rt_cli_finalize(W7R, W7I, W7I, W7R, W7W);
/* Compute leaves (9). */
extern W7I w7rt_compute_verb_id(W7R);
extern W7I w7rt_parse_ref(W7R, W7I, W7R, W7I, W7W);
extern W7I w7rt_parse_kernel_arg_hdr(W7R, W7W);
extern W7I w7rt_parse_compute_op(W7R, W7R, W7R, W7W, W7I, W7I, W7I, W7I);
extern W7I w7rt_validate_cuda_gemm_bmm(W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7W);
extern W7I w7rt_cuda_fill_plan(W7I, W7I, W7R, W7I, W7I, W7I, W7I, W7I, W7I);
extern W7I w7rt_fill_rand_u32_buf(W7W, W7I, W7I);
extern W7I w7rt_cuda_fill_pack_chunk(W7I, W7R, W7W, W7W, W7I);
extern W7I w7rt_vk_gemm_eligible(W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I);
/* Batch & multi-tensor leaves (21). */
extern W7I w7rt_batch_split_lines(W7W, W7I, W7W, W7I);
extern W7I w7rt_batch_check_dups_u64(W7R, W7I, W7W);
extern W7I w7rt_batch_build_expiry(W7I, W7R, W7R, W7W, W7W);
extern W7I w7rt_batch_scan_op_refs(W7R, W7R, W7I, W7I, W7I, W7W, W7W, W7W);
extern W7I w7rt_batch_topk_wrote_ext(W7R, W7R, W7R, W7I);
extern W7I w7rt_gnorm_multi_plan(W7I, W7R, W7R, W7W, W7W);
extern W7I w7rt_multi_spans_ok(W7W, W7I, W7W);
extern W7I w7rt_view_validate(W7I, W7I, W7I, W7I, W7I, W7W);
extern W7I w7rt_emb_multi_validate_table(W7R, W7R, W7W);
extern W7I w7rt_rwad_multi_validate_table(W7R, W7W);
extern W7I w7rt_plan_mmap_record_ref(W7W, W7I, W7I, W7I, W7I);
extern W7I w7rt_plan_prof_fnv1a(W7R);
extern W7I w7rt_plan_prof_label_id(W7I, W7I, W7R);
extern W7I w7rt_batch_parse_hdr_line(W7R, W7I, W7W, W7I, W7W);
extern W7I w7rt_plan_prof_top_insert(W7W, W7W, W7I, W7I, W7I, W7I);
extern W7I w7rt_plan_parse_multi_tables(W7I, W7I, W7R, W7R, W7I, W7I, W7I, W7W, W7W, W7W);
extern W7I w7rt_grow_cap(W7I, W7I, W7I, W7I);
extern W7I w7rt_batch_init_out_regs(W7I, W7R, W7I, W7W, W7W);
extern W7I w7rt_gnorm_validate_grads(W7I, W7I, W7I, W7I, W7R);
extern W7I w7rt_plan_mmap_extract_in(W7R, W7R, W7I, W7I, W7R, W7W);
extern W7I w7rt_epoch_pop_has_cuda(W7I, W7I, W7R, W7R, W7R, W7I, W7W);
/* RPC & policy leaves (15). */
extern W7I w7rt_ext_multi_gate(W7R, W7I, W7I, W7I);
extern W7I w7rt_is_big_ext_verb(W7R);
extern W7I w7rt_ext_verb_mmap_handles(W7R, W7R, W7R, W7I, W7W);
extern W7I w7rt_fp8_parse_rpc(W7R, W7R, W7R, W7I, W7W);
extern W7I w7rt_fp8_validate_slots(W7I, W7R, W7R, W7W);
extern W7I w7rt_parse_kernel_load(W7R, W7R, W7I, W7W, W7W);
extern W7I w7rt_parse_kernel_launch(W7R, W7R, W7I, W7I, W7I, W7W);
extern W7I w7rt_dist_slice_validate(W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7W);
extern W7I w7rt_parse_dist_rpc(W7R, W7R, W7R, W7I, W7W);
extern W7I w7rt_parse_tbe_rpc(W7R, W7R, W7R, W7I, W7W);
extern W7I w7rt_verb_dispatch_id(W7R);
extern W7I w7rt_parse_dist_a2av(W7I, W7R, W7R, W7I, W7W, W7W, W7W);
extern W7I w7rt_parse_epoch_pop(W7R, W7I, W7W, W7W);
extern W7I w7rt_slot_alloc_plan(W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7I, W7W);
extern W7I w7rt_parse_ctrl_verb(W7I, W7R, W7R, W7I, W7W);
#undef W7R
#undef W7W
#undef W7I

/* Packs char* token arrays into a flat slice + (off<<32)|len metadata table (stack fast path <= 1024 B / 256 toks). */
typedef struct {
    uint8_t inline_buf[1024];
    uint64_t inline_meta[256];
    uint8_t *heap_buf;
    uint64_t *heap_meta;
    uint8_t *ptr;
    uint64_t *meta;
    size_t len;
} W7TokBuf;

static bool w7_pack_toks(W7TokBuf *tb, char **toks, int ntoks) {
    tb->heap_buf = NULL;
    tb->heap_meta = NULL;
    tb->ptr = tb->inline_buf;
    tb->meta = tb->inline_meta;
    tb->len = 0;
    if (ntoks < 0) return false;
    if (ntoks > 256) {
        tb->heap_meta = (uint64_t *)malloc((size_t)ntoks * sizeof(uint64_t));
        if (!tb->heap_meta) return false;
        tb->meta = tb->heap_meta;
    }
    size_t total = 0;
    for (int i = 0; i < ntoks; ++i) {
        size_t l = toks[i] ? strlen(toks[i]) : 0u;
        if (l > 0xFFFFFFFFu || total > SIZE_MAX - l) { free(tb->heap_meta); tb->heap_meta = NULL; return false; }
        tb->meta[i] = ((uint64_t)total << 32) | (uint64_t)l;
        total += l;
    }
    if (total > sizeof(tb->inline_buf)) {
        tb->heap_buf = (uint8_t *)malloc(total);
        if (!tb->heap_buf) { free(tb->heap_meta); tb->heap_meta = NULL; return false; }
        tb->ptr = tb->heap_buf;
    }
    for (int i = 0; i < ntoks; ++i) {
        size_t off = (size_t)(tb->meta[i] >> 32);
        size_t l = (size_t)(tb->meta[i] & 0xFFFFFFFFu);
        if (l > 0) memcpy(tb->ptr + off, toks[i], l);
    }
    tb->len = total;
    return true;
}

static inline void w7_tokbuf_free(W7TokBuf *tb) {
    free(tb->heap_buf);
    free(tb->heap_meta);
    tb->heap_buf = NULL;
    tb->heap_meta = NULL;
}

#define RT_VULKAN_EXIT_UNAVAILABLE 4

/* Automatic selection accepts only integrated or discrete GPUs.
 * Virtual GPUs and software ICDs require explicit Vulkan selection. */
static RtVulkanStatus rt_open_vulkan(RtState *st, bool automatic, char *err, size_t cap) {
#ifdef ALIEN_ML_WITH_VULKAN
    RtVulkanCtx *ctx = NULL;
    RtVulkanStatus rc = rt_vulkan_init(&ctx, err, cap);
    if (rc != RT_VULKAN_OK) return rc;
    RtVulkanInfo info;
    (void)rt_vulkan_info(ctx, &info);
    if (automatic && (info.device_type != 1u && info.device_type != 2u)) {
        rt_vulkan_destroy(ctx);
        return RT_VULKAN_ERR_UNAVAILABLE;
    }
    st->vulkan = ctx;
    st->vulkan_auto = automatic;
    st->device_id = 0;
    snprintf(st->device_name, sizeof(st->device_name), "%.*s", (int)sizeof(st->device_name) - 1, info.device_name);
    (void)w7rt_sanitize_dev_name((uint8_t *)st->device_name, (int64_t)sizeof(st->device_name));
    return RT_VULKAN_OK;
#else
    (void)st;
    (void)automatic;
    snprintf(err, cap, "runtime was built without Vulkan support");
    return RT_VULKAN_ERR_UNAVAILABLE;
#endif
}

static void rt_close_vulkan(RtState *st) {
#ifdef ALIEN_ML_WITH_VULKAN
    if (st->vulkan) rt_vulkan_destroy(st->vulkan);
    st->vulkan = NULL;
#else
    (void)st;
#endif
}

#ifdef ALIEN_ML_WITH_VULKAN
/* Generic GEMM is shared by the single-command and BATCH paths. Unsupported
 * slots/shapes stay on the CPU; auto also falls back after a Vulkan failure. */
static int rt_vk_try_gemm(RtState *st, const RtSlot *a, const RtSlot *b, int64_t m, int64_t n, int64_t k,
                          bool ta, bool tb, uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (w7rt_vk_gemm_eligible((st->vulkan_auto && st->deterministic) ? 1 : 0, (a && b) ? 1 : 0,
                              a ? (int64_t)a->dtype : -1, b ? (int64_t)b->dtype : -1,
                              ((a && a->is_mmap) || (b && b->is_mmap)) ? 1 : 0, m, n, k, RT_VULKAN_MAX_ELEMS,
                              (a && b && a->host_ptr && b->host_ptr) ? 1 : 0, a ? a->numel : 0, b ? b->numel : 0) != 1) return 0;
    int slot = rt_alloc_slot_ex(st, DT_F32, m * n, false, out_h, errbuf, errsz);
    if (slot < 0) { strcpy(errcode, "ERR_OOM"); return -1; }
    RtMtlErr e = {errcode, errbuf, errsz};
    if (rt_vk_gemm(st, a, b, &st->slots[slot], (uint32_t)m, (uint32_t)n, (uint32_t)k, ta, tb, &e)) return 1;
    rt_free_slot_idx(st, slot);
    *out_h = 0;
    if (!st->vulkan_auto) return -1;
    errcode[0] = '\0';
    if (errsz) errbuf[0] = '\0';
    return 0;
}
#endif

/* Stream-ordered 64-bit fill. CUDA caps gridDim.x at 2^31 - 1, and rt_cuda_grid_1d_capped computes
 * ceil(work / 256) without overflow and clamps to 131072 (<= INT32_MAX); alien_fill_u64 grid-strides
 * in 64-bit with vectorized 16B stores when 16B-aligned (work = max(numel >> 1, 1)) and a scalar u64
 * tail loop when misaligned (work = numel), so a capped grid still writes all numel elements. */
static bool rt_cuda_fill_u64_async(RtState *st, CUdeviceptr dst, uint64_t val, uint64_t numel,
                                   char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) return false;
    if (numel == 0) return true;
    void *params[3] = { &dst, &val, &numel };
    bool aligned16 = (dst & (CUdeviceptr)15) == 0;
    uint64_t work = aligned16 ? ((numel >> 1) > 0 ? (numel >> 1) : 1ULL) : numel;
    unsigned int gx = rt_cuda_grid_1d_capped(work, 256u);
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_fill_u64, gx, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "alien_fill_u64 failed: %d", r);
    st->cuda_launches++;
    return true;
}

#define RT_IO_CHUNK_BYTES (16ULL * 1024ULL * 1024ULL)

static bool rt_fd_rw_exact(int fd, void *buf, size_t len, bool is_write) {
    uint8_t *p = (uint8_t *)buf;
    size_t off = 0;
    while (off < len) {
        ssize_t n = is_write ? write(fd, p + off, len - off) : read(fd, p + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) return false;
        off += (size_t)n;
    }
    return true;
}

static inline bool rt_read_fd_exact(int fd, void *buf, size_t len) { return rt_fd_rw_exact(fd, buf, len, false); }
static inline bool rt_write_file_all(int fd, const void *buf, size_t len) { return rt_fd_rw_exact(fd, (void *)buf, len, true); }

static void rt_bulk_cleanup(RtState *st);

static volatile sig_atomic_t g_stop = 0;

static void rt_sig_handler(int sig) {
    (void)sig;
    g_stop = 1;
}

/* -------------------------------------------------------------------------
 * File I/O and Slot / Blob Management
 * ------------------------------------------------------------------------- */

static bool rt_write_mmap_to_fd(int bfd, const void *src, size_t nbytes, bool *out_sigbus) {
    if (out_sigbus) *out_sigbus = false;
    if (nbytes == 0) return true;
    size_t chunk_sz = nbytes < (1024ULL * 1024ULL) ? nbytes : (1024ULL * 1024ULL);
    uint8_t *tmp = (uint8_t *)malloc(chunk_sz);
    if (!tmp) return false;
    size_t off = 0;
    bool ok = true;
    while (off < nbytes) {
        size_t take = nbytes - off;
        if (take > chunk_sz) take = chunk_sz;
        if (!rt_memcpy_sigbus_guarded(tmp, (const uint8_t *)src + off, take)) {
            if (out_sigbus) *out_sigbus = true;
            ok = false;
            break;
        }
        if (!rt_write_file_all(bfd, tmp, take)) {
            ok = false;
            break;
        }
        off += take;
    }
    free(tmp);
    return ok;
}

static bool rt_read_file_all(int dirfd, const char *name, uint8_t **out_buf, size_t *out_len) {
    /* O_NONBLOCK: a FIFO planted under the blob name must not wedge the
     * single-threaded daemon in open(); the S_ISREG check below rejects it. */
    int fd = (dirfd >= 0) ? openat(dirfd, name, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK)
                          : open(name, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return false;
    struct stat sb;
    if (fstat(fd, &sb) != 0 || !S_ISREG(sb.st_mode) || sb.st_size < 0 ||
        (uint64_t)sb.st_size > RT_MAX_BLOB_READ_BYTES) {
        close(fd);
        return false;
    }
    size_t sz = (size_t)sb.st_size;
    uint8_t *buf = (uint8_t *)malloc(sz + 1);
    if (!buf) {
        close(fd);
        return false;
    }
    size_t off = 0;
    while (off < sz) {
        ssize_t n = read(fd, buf + off, sz - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            free(buf);
            close(fd);
            return false;
        }
        if (n == 0) break;
        off += (size_t)n;
    }
    close(fd);
    if (off != sz) {
        free(buf);
        return false;
    }
    buf[sz] = '\0';
    *out_buf = buf;
    *out_len = sz;
    return true;
}

#if !defined(RT_HAS_ASAN)
/* O(1) size classes: 64, 128, then pairs (1.5 * 2^k, 2 * 2^k) for k = 7..23 (36 buckets).
 * Every class is 64-byte aligned and covers requests up to 16 MiB (RT_HOST_POOL_MAX_ALLOC). */
static inline int rt_host_bucket_for(size_t req, size_t *out_class_sz) {
    uint64_t csz = 0;
    int64_t b = w7rt_host_bucket_for((int64_t)req, (uint8_t *)&csz, 8);
    *out_class_sz = (size_t)csz;
    return (int)b;
}
#endif

static void *rt_host_alloc(RtState *st, size_t nbytes, bool zero_init, size_t *out_alloc) {
    size_t req = nbytes > 0 ? nbytes : 1;
#if !defined(RT_HAS_ASAN)
    size_t class_sz = 0;
    int b = rt_host_bucket_for(req, &class_sz);
    if (b >= 0 && st->host_bucket_len[b] > 0) {
        void *ptr = st->host_pool[b][--st->host_bucket_len[b]];
        st->host_pool_len--;
        st->host_pool_bytes -= class_sz;
        if (zero_init && nbytes > 0) memset(ptr, 0, nbytes);
        *out_alloc = class_sz;
        return ptr;
    }
    void *ptr = NULL;
    size_t align = 64u;
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (class_sz >= ((size_t)2u << 20)) align = (size_t)2u << 20;
#endif
    if (posix_memalign(&ptr, align, class_sz) != 0) return NULL;
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (class_sz >= ((size_t)2u << 20)) {
        static long cached_ps = 0;
        long ps = __atomic_load_n(&cached_ps, __ATOMIC_RELAXED);
        if (ps <= 0 && (ps = sysconf(_SC_PAGESIZE)) > 0) __atomic_store_n(&cached_ps, ps, __ATOMIC_RELAXED);
        if (ps > 0 && ((uintptr_t)ptr % (size_t)ps) == 0u && (class_sz & ~((size_t)ps - 1u)) > 0u)
            (void)madvise(ptr, class_sz & ~((size_t)ps - 1u), MADV_HUGEPAGE);
    }
#endif
    if (zero_init && nbytes > 0) memset(ptr, 0, nbytes);
    *out_alloc = class_sz;
    return ptr;
#else
    (void)st;
    void *ptr = zero_init ? calloc(req, 1) : malloc(req);
    *out_alloc = req;
    return ptr;
#endif
}

static void rt_host_free(RtState *st, void *ptr, size_t alloc_bytes) {
    if (!ptr) return;
#if !defined(RT_HAS_ASAN)
    size_t class_sz = 0;
    int b = rt_host_bucket_for(alloc_bytes, &class_sz);
    if (b >= 0 && class_sz == alloc_bytes &&
        st->host_bucket_len[b] < RT_HOST_BUCKET_CAP &&
        st->host_pool_len < RT_HOST_POOL_MAX &&
        st->host_pool_bytes + alloc_bytes <= RT_HOST_POOL_MAX_BYTES) {
        st->host_pool[b][st->host_bucket_len[b]++] = ptr;
        st->host_pool_len++;
        st->host_pool_bytes += alloc_bytes;
        return;
    }
#else
    (void)st;
    (void)alloc_bytes;
#endif
    free(ptr);
}

static void rt_host_pool_drain(RtState *st) {
    for (int b = 0; b < RT_HOST_POOL_BUCKETS; ++b) {
        while (st->host_bucket_len[b] > 0) {
            free(st->host_pool[b][--st->host_bucket_len[b]]);
        }
    }
    st->host_pool_len = 0;
    st->host_pool_bytes = 0;
}

static void rt_batch_scratch_free(RtState *st);

static int rt_alloc_slot_ex(RtState *st, RtDtype dt, int64_t numel, bool zero_init,
                            uint64_t *out_h, char *errbuf, size_t errsz) {
    uint64_t plan[3] = {0, 0, 0};
    int64_t pr = w7rt_slot_alloc_plan((int64_t)dt, numel, (int64_t)RT_MAX_SLOT_BYTES, st->is_cuda ? 1 : 0,
                                      st->dlpack_out_target_armed ? 1 : 0, (int64_t)st->dlpack_out_target_dtype,
                                      (int64_t)st->dlpack_out_target_bytes,
                                      st->arena_bind_ptr != NULL ? 1 : 0, (int64_t)st->arena_bind_nbytes,
                                      (uint8_t *)plan, 24);
    if (pr == -2) { snprintf(errbuf, errsz, "invalid dtype or negative numel"); return -1; }
    if (pr == -3) { snprintf(errbuf, errsz, "buffer byte size overflow"); return -1; }
    if (pr != 1) { snprintf(errbuf, errsz, "buffer byte size exceeds limit"); return -1; }
    size_t nbytes = (size_t)plan[0];
    size_t alloc_bytes = (size_t)plan[1];
    bool odd_half = (plan[2] & 1u) != 0u;
    bool use_dlp = (plan[2] & 2u) != 0u;
    bool use_arena = (plan[2] & 4u) != 0u;
    /* Pick a recycled slot first; otherwise claim the next untouched one. */
    int slot = st->free_slot_head ? st->free_slot_head : st->last_new_slot + 1;
    if (slot >= RT_MAX_SLOTS) {
        snprintf(errbuf, errsz, "slot table full");
        return -1;
    }
    RtSlot *s = &st->slots[slot];
    void *host_ptr = NULL;
    CUdeviceptr dev_ptr = 0;
    uint64_t metal_h = 0;
    /* CR1-W3 begin */
    bool from_arena = false;
    /* CR1-W3 end */
    bool from_ext_out = false;

    if (st->is_cuda) {
        st->cuda_slot_allocs++;
        bool from_cuda_arena = rt_cuda_arena_take(st, dt, nbytes, &dev_ptr);
        if (from_cuda_arena) {
            alloc_bytes = 0; from_ext_out = true;
        } else if (use_dlp) {
            dev_ptr = st->dlpack_out_target_ptr;
            from_ext_out = true;
            st->dlpack_out_target_armed = false;
        } else {
            st->dlpack_out_target_armed = false;
            if (!rt_cuda_alloc_dev(st, alloc_bytes, &dev_ptr, &alloc_bytes)) {
                snprintf(errbuf, errsz, "cuda device allocation failed");
                return -1;
            }
        }
        /* Zero +2B tail pad of odd-numel half slots (aligned alloc & CUDA arena reserve >= nbytes+2). */
        if ((!from_ext_out || from_cuda_arena) && odd_half && nbytes > 0) {
            CUresult mr = st->cu.cuMemsetD8Async(
                dev_ptr + (CUdeviceptr)nbytes, 0, 2, st->cu.stream);
            if (mr != CUDA_SUCCESS) {
                if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
                if (!from_cuda_arena) rt_cuda_free_dev(st, dev_ptr, alloc_bytes);
                snprintf(errbuf, errsz, "cuMemsetD8Async pad failed: %d", (int)mr);
                return -1;
            }
        }
    } else if (st->is_metal) {
        if (!rt_mtl_slot_alloc(st, nbytes, zero_init, &host_ptr, &metal_h, errbuf, errsz)) return -1;
    } else {
        /* CR1-W3 begin */
        void *ab_ptr = st->arena_bind_ptr;
        st->arena_bind_ptr = NULL;
        st->arena_bind_nbytes = 0;
        if (use_arena) {
            host_ptr = ab_ptr;
            RT_ASAN_UNPOISON(host_ptr, nbytes);
            if (zero_init) memset(host_ptr, 0, nbytes);
            from_arena = true;
            st->arena_slot_reuses++;
        } else {
            host_ptr = rt_host_alloc(st, nbytes, zero_init, &alloc_bytes);
            if (!host_ptr) {
                snprintf(errbuf, errsz, "host allocation failed");
                return -1;
            }
            st->host_allocs++;
        }
        /* CR1-W3 end */
    }

    /* Do not consume the slot if the allocation above failed. */
    if (st->free_slot_head) st->free_slot_head = s->next_free;
    else st->last_new_slot = slot;
    s->gen = rt_advance_gen(s->gen == 0 ? st->handle_seed : s->gen);
    s->in_use = true;
    s->epoch = st->epoch_depth;
    s->dtype = dt;
    s->numel = numel;
    s->nbytes = nbytes;
    s->alloc_bytes = alloc_bytes;
    s->is_cuda = st->is_cuda;
    s->is_kv_pool = false;
    s->is_vocab = false;
    /* CR1-W3 begin */
    s->arena_owned = from_arena;
    if (from_arena) st->arena_live_slots++;
    /* CR1-W3 end */
    s->is_mmap = false;
    s->mmap_writable = false;
    s->is_readonly = false; s->is_optim_state = false;
    s->host_ptr = host_ptr;
    s->dev_ptr = dev_ptr;
    s->last_use_epoch = st->is_cuda ? (st->comp_epoch ? st->comp_epoch : 1u) : 0u;
    s->flash_delta_ready = 0;
    s->flash_delta_o_ptr = 0;
    s->flash_delta_do_ptr = 0;
    s->flash_delta_self_ptr = 0;
    s->is_metal = metal_h != 0;
    s->metal_handle = metal_h;
    s->is_external = from_ext_out;
    s->ext_free_fn = NULL;
    s->ext_free_ctx = NULL;
    st->active_handles++;
    st->active_bytes += nbytes;
    if (st->active_bytes > st->peak_bytes) st->peak_bytes = st->active_bytes;
    if (out_h) *out_h = rt_make_handle(slot, s->gen);
    return slot;
}

static int rt_alloc_slot(RtState *st, RtDtype dt, int64_t numel, uint64_t *out_h,
                         char *errbuf, size_t errsz) {
    return rt_alloc_slot_ex(st, dt, numel, true, out_h, errbuf, errsz);
}

/* -------------------------------------------------------------------------
 * DLPack Export Pins (in-process library)
 * ------------------------------------------------------------------------- */

/* How a detached buffer is finally released. */
typedef enum {
    RT_DLPIN_NONE = 0, /* nothing to release here (still owned by the runtime, or deliberately leaked) */
    RT_DLPIN_HOST = 1, /* rt_host_alloc memory: free() */
    RT_DLPIN_MMAP = 2, /* TBE_MMAP_OPEN mapping: msync when writable, then munmap */
    RT_DLPIN_CUDA = 3  /* device memory that outlived its session: cuMemFree_v2 through a keepalive */
} RtDlPinKind;

/* Driver entry points that free device buffers after their session was destroyed. The keepalive owns a
 * dlopen reference (the driver stays mapped after rt_cuda_shutdown's dlclose) and a primary-context
 * retain (the buffers stay valid); the last orphaned buffer drops both. */
typedef struct {
    _Atomic uint32_t refs;
    void *dl;
    CUresult (*mem_free)(CUdeviceptr);
    CUresult (*ctx_set)(CUcontext);
    CUresult (*ctx_get)(CUcontext *);
    CUresult (*ctx_release)(CUdevice);
    CUcontext ctx;
    CUdevice dev;
} RtDlCudaKeep;

/* Shared lifetime record of one exported slot buffer. refs counts the slot's live DLPack exports
 * (its dlpack_exports) plus one owner reference that the runtime holds while the buffer belongs to it:
 * the slot itself, or the session's dl_zombies list for a CUDA buffer whose slot was freed. Whoever
 * drops the last reference releases the buffer. The record never points back at RtState, so the last
 * DLPack deleter may run on any thread, even after alien_ml_ffi_destroy. */
typedef struct RtDlPin {
    _Atomic uint32_t refs;
    RtDlPinKind kind;
    bool mmap_writable;
    void *host_ptr;
    size_t alloc_bytes;
    CUdeviceptr dev_ptr;
    RtDlCudaKeep *keep;
    struct RtDlPin *next; /* dl_zombies link */
} RtDlPin;

/* Process-wide accounting of detached buffers (freed slots whose memory only DLPack exports keep alive)
 * and their bytes, reported by alien_ml_ffi_dlpack_stats. */
static _Atomic int64_t g_rt_dl_detached = 0;
static _Atomic int64_t g_rt_dl_detached_bytes = 0;

/* Drops one keepalive reference; the last one releases the context retain and the driver reference. */
static void rt_dl_cuda_keep_unref(RtDlCudaKeep *k) {
    if (atomic_fetch_sub_explicit(&k->refs, 1, memory_order_acq_rel) != 1) return;
    if (k->ctx_release) (void)k->ctx_release(k->dev);
    if (k->dl) dlclose(k->dl);
    free(k);
}

/* Frees one orphaned device buffer with its context bound on the calling thread, restores the caller's
 * own binding when the driver can report it, and drops the buffer's keepalive reference. */
static void rt_dl_cuda_free(RtDlCudaKeep *k, CUdeviceptr p) {
    if (!k) return;
    CUcontext prev = NULL;
    bool known = k->ctx_get && k->ctx_get(&prev) == CUDA_SUCCESS;
    bool bound = (known && prev == k->ctx) || (k->ctx_set && k->ctx_set(k->ctx) == CUDA_SUCCESS);
    if (bound) (void)k->mem_free(p); /* never free in a foreign context: leak instead */
    if (known && prev != k->ctx && k->ctx_set) (void)k->ctx_set(prev);
    rt_dl_cuda_keep_unref(k);
}

/* Releases a detached buffer once nothing references it any more, then the record itself. */
static void rt_dl_pin_release(RtDlPin *pin) {
    switch (pin->kind) {
        case RT_DLPIN_HOST:
            free(pin->host_ptr);
            break;
        case RT_DLPIN_MMAP:
            if (pin->host_ptr && pin->alloc_bytes > 0) {
                if (pin->mmap_writable) (void)msync(pin->host_ptr, pin->alloc_bytes, MS_SYNC);
                munmap(pin->host_ptr, pin->alloc_bytes);
            }
            break;
        case RT_DLPIN_CUDA:
            rt_dl_cuda_free(pin->keep, pin->dev_ptr);
            break;
        default:
            break;
    }
    atomic_fetch_sub(&g_rt_dl_detached, 1);
    atomic_fetch_sub(&g_rt_dl_detached_bytes, (int64_t)pin->alloc_bytes);
    free(pin);
}

/* Drops one reference (an export's deleter, or the runtime's owner reference). */
static void rt_dl_pin_unref(RtDlPin *pin) {
    if (atomic_fetch_sub_explicit(&pin->refs, 1, memory_order_acq_rel) == 1) rt_dl_pin_release(pin);
}

/* Called by rt_free_slot_idx (FREE, EPOCH_POP, BATCH/PLAN_RUN donation, destroy) for an exported slot.
 * Without a live export the buffer takes the normal free path. Otherwise it leaves the slot without being
 * recycled: a host buffer or mapping now belongs to its exports, and a device buffer waits on dl_zombies
 * until rt_dl_zombies_reap sees its last export gone. */
static void rt_dl_detach(RtState *st, RtSlot *s) {
    RtDlPin *pin = s->dl_pin;
    s->dl_pin = NULL;
    if (atomic_load_explicit(&pin->refs, memory_order_acquire) == 1) {
        free(pin); /* no export is alive and none can start: the slot is going away under the lock */
        return;
    }
    if (s->arena_owned) return; /* unreachable (arena slots are never exported); leak the record */
    atomic_fetch_add(&g_rt_dl_detached, 1);
    atomic_fetch_add(&g_rt_dl_detached_bytes, (int64_t)s->alloc_bytes);
    pin->alloc_bytes = s->alloc_bytes;
    if (s->is_cuda) {
        pin->dev_ptr = s->dev_ptr;
        s->dev_ptr = 0;
        pin->next = st->dl_zombies; /* the list keeps the owner reference */
        st->dl_zombies = pin;
        return;
    }
    pin->kind = s->is_mmap ? RT_DLPIN_MMAP : RT_DLPIN_HOST;
    pin->mmap_writable = s->mmap_writable;
    pin->host_ptr = s->host_ptr;
    s->host_ptr = NULL;
    rt_dl_pin_unref(pin); /* the last export may have gone meanwhile: then this frees it now */
}

/* Hands device buffers whose last export is gone back to the normal free path (device pool, CUDA Graph
 * parking). Runs on the dispatch thread under the session lock, with the session context bound. */
static void rt_dl_zombies_reap(RtState *st) {
    RtDlPin **pp = &st->dl_zombies;
    while (*pp) {
        RtDlPin *pin = *pp;
        if (atomic_load_explicit(&pin->refs, memory_order_acquire) != 1) {
            pp = &pin->next;
            continue;
        }
        *pp = pin->next;
        rt_cuda_free_dev(st, pin->dev_ptr, pin->alloc_bytes);
        atomic_fetch_sub(&g_rt_dl_detached, 1);
        atomic_fetch_sub(&g_rt_dl_detached_bytes, (int64_t)pin->alloc_bytes);
        free(pin);
    }
}

/* Builds the keepalive for device buffers that outlive this session, or NULL when the driver reference
 * or the context retain cannot be taken. */
static RtDlCudaKeep *rt_dl_cuda_keep_new(RtState *st) {
    if (!st->cu.loaded || !st->cu.ctx || !st->cu.cuDevicePrimaryCtxRetain || !st->cu.cuMemFree_v2 ||
        !st->cu.cuCtxSetCurrent) {
        return NULL;
    }
    void *sym = NULL;
    memcpy(&sym, &st->cu.cuMemFree_v2, sizeof(sym));
    Dl_info info;
    void *dl = (dladdr(sym, &info) != 0 && info.dli_fname) ? dlopen(info.dli_fname, RTLD_NOW | RTLD_NOLOAD) : NULL;
    if (!dl) return NULL;
    RtDlCudaKeep *k = (RtDlCudaKeep *)calloc(1, sizeof(RtDlCudaKeep));
    CUcontext ctx = NULL;
    if (!k || st->cu.cuDevicePrimaryCtxRetain(&ctx, st->cu.dev) != CUDA_SUCCESS) {
        free(k);
        dlclose(dl);
        return NULL;
    }
    atomic_init(&k->refs, 1); /* the creator's reference, dropped once every zombie is handed over */
    k->dl = dl;
    k->mem_free = st->cu.cuMemFree_v2;
    k->ctx_set = st->cu.cuCtxSetCurrent;
    k->ctx_get = st->cu.cuCtxGetCurrent;
    k->ctx_release = st->cu.cuDevicePrimaryCtxRelease;
    k->ctx = ctx;
    k->dev = st->cu.dev;
    return k;
}

/* Session teardown, before rt_cuda_shutdown: reaps what it can, then hands every device buffer that an
 * export still references to a keepalive so the export stays valid after destroy (without one, the
 * buffer is leaked rather than freed under a live export). */
static void rt_dl_zombies_finish(RtState *st) {
    rt_dl_zombies_reap(st);
    if (!st->dl_zombies) return;
    RtDlCudaKeep *k = rt_dl_cuda_keep_new(st);
    while (st->dl_zombies) {
        RtDlPin *pin = st->dl_zombies;
        st->dl_zombies = pin->next;
        pin->next = NULL;
        if (atomic_load_explicit(&pin->refs, memory_order_acquire) == 1) {
            /* Its last export went away after the reap above: free it while the session is up. */
            rt_cuda_free_dev(st, pin->dev_ptr, pin->alloc_bytes);
            atomic_fetch_sub(&g_rt_dl_detached, 1);
            atomic_fetch_sub(&g_rt_dl_detached_bytes, (int64_t)pin->alloc_bytes);
            free(pin);
            continue;
        }
        if (k) {
            atomic_fetch_add(&k->refs, 1);
            pin->keep = k;
            pin->kind = RT_DLPIN_CUDA;
        }
        rt_dl_pin_unref(pin); /* the runtime's owner reference */
    }
    if (k) rt_dl_cuda_keep_unref(k);
}

static void rt_free_slot_idx(RtState *st, int slot) {
    if (slot <= 0 || slot >= RT_MAX_SLOTS) return;
    RtSlot *s = &st->slots[slot];
    if (!s->in_use) return;
    if (s->is_cuda && st->cu.async_dma_pending) {
        int cap_st = rt_cuda_async_dma_capture_state(st);
        bool drained = !st->poisoned && (cap_st == 0) && rt_cuda_drain_async_dma(st);
        if (cap_st < 0) st->poisoned = true;
        if (!drained) {
            /* Quarantine device/external allocation when DMA completion cannot be confirmed
             * (never recycle to pool or run external deleter while DMA may still touch memory,
             * and never poison healthy capture when cap_st > 0). */
            if (s->dev_ptr != 0) (void)rt_cublas_defer_stuck_handle((void *)(uintptr_t)s->dev_ptr);
            s->dev_ptr = 0;
            s->ext_free_fn = NULL;
            s->ext_free_ctx = NULL;
        }
    }
    rt_emb_hist_reset_handle(st, rt_make_handle(slot, s->gen), true);
    if (s->dl_pin) rt_dl_detach(st, s);
    if (!s->is_view) { if (st->active_bytes >= s->nbytes) st->active_bytes -= s->nbytes; else st->active_bytes = 0; }
    /* CR1-W3 begin */
    if (s->is_external) {
        void (*ext_fn)(void *) = s->ext_free_fn;
        void *ext_ctx = s->ext_free_ctx;
        bool was_cuda = s->is_cuda;
        s->is_external = false; s->is_view = false;
        s->is_mmap = false;
        s->mmap_writable = false;
        s->is_readonly = false; s->is_optim_state = false;
        s->ext_free_fn = NULL;
        s->ext_free_ctx = NULL;
        s->host_ptr = NULL;
        s->dev_ptr = 0;
        if (ext_fn) {
            if (was_cuda && st->is_cuda && st->cu.loaded && !st->cu.is_capturing && !st->cu.capture_stuck &&
                st->cu.cuStreamSynchronize) {
                if (st->cu.cuStreamSynchronize(st->cu.stream) != CUDA_SUCCESS) st->poisoned = true;
            }
            if (st->is_inproc) {
                if (st->n_ext_defers >= st->cap_ext_defers) {
                    int64_t ncap = w7rt_grow_cap((int64_t)st->cap_ext_defers, (int64_t)st->n_ext_defers + 1, 8, INT_MAX / 2);
                    size_t dbytes = 0;
                    if (ncap > 0 && !__builtin_mul_overflow((size_t)ncap, sizeof(RtExtDefer), &dbytes)) {
                        RtExtDefer *nd = (RtExtDefer *)realloc(st->ext_defers, dbytes);
                        if (nd) { st->ext_defers = nd; st->cap_ext_defers = (int)ncap; }
                    }
                }
                if (st->n_ext_defers < st->cap_ext_defers) {
                    st->ext_defers[st->n_ext_defers++] = (RtExtDefer){ ext_fn, ext_ctx };
                } else {
                    ext_fn(ext_ctx);
                }
            } else {
                ext_fn(ext_ctx);
            }
        }
    } else if (s->is_mmap) {
        if (s->host_ptr && s->alloc_bytes > 0) {
            if (s->mmap_writable) {
                (void)msync(s->host_ptr, s->alloc_bytes, MS_SYNC);
            }
            munmap(s->host_ptr, s->alloc_bytes);
        }
        s->host_ptr = NULL;
        s->is_mmap = false;
        s->mmap_writable = false;
        if (st->active_mmap_handles > 0) st->active_mmap_handles--;
    } else if (s->arena_owned) {
        if (s->host_ptr && s->nbytes > 0) {
            RT_ASAN_POISON(s->host_ptr, s->nbytes);
        }
        s->host_ptr = NULL;
        s->arena_owned = false;
        if (st->arena_live_slots > 0) st->arena_live_slots--;
    } else if (s->is_metal) {
        rt_mtl_slot_free(st, s);
    } else if (s->host_ptr) {
        rt_host_free(st, s->host_ptr, s->alloc_bytes);
        s->host_ptr = NULL;
    }
    /* CR1-W3 end */
    if (s->is_cuda && s->dev_ptr != 0) {
        rt_cuda_free_dev(st, s->dev_ptr, s->alloc_bytes);
        s->dev_ptr = 0;
    }
    s->in_use = false;
    s->is_vocab = false;
    s->is_readonly = false; s->is_optim_state = false;
    s->flash_delta_ready = 0;
    s->flash_delta_o_ptr = 0;
    s->flash_delta_do_ptr = 0;
    s->flash_delta_self_ptr = 0;
    if (s->is_kv_pool) {
        s->is_kv_pool = false;
        memset(&s->kv_meta, 0, sizeof(s->kv_meta));
    }
    s->gen = rt_advance_gen(s->gen);
    s->next_free = st->free_slot_head;
    st->free_slot_head = slot;
    if (st->active_handles > 0) st->active_handles--;
}

static RtBlob *rt_blob_alloc(RtState *st, size_t nbytes, char *errbuf, size_t errsz) {
    int idx = -1;
    for (int i = 0; i < RT_MAX_BLOBS; ++i) {
        if (!st->blobs[i].in_use) {
            idx = i;
            break;
        }
    }
    if (idx < 0) {
        snprintf(errbuf, errsz, "blob table full");
        return NULL;
    }
    RtBlob *b = &st->blobs[idx];
    uint64_t id = ++st->next_blob_id;
    if (w7rt_fmt_blob_paths((uint8_t *)b->name, (int64_t)sizeof(b->name), (uint8_t *)b->path, (int64_t)sizeof(b->path),
                            (const uint8_t *)st->session_dir, (int64_t)strlen(st->session_dir), (int64_t)id) != 1) {
        snprintf(errbuf, errsz, "blob path too long");
        return NULL;
    }
    int fd = openat(st->dir_fd, b->name, O_CREAT | O_EXCL | O_RDWR | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (fd < 0) {
        snprintf(errbuf, errsz, "blob create failed: %s", strerror(errno));
        return NULL;
    }
    close(fd);
    b->in_use = true;
    b->id = id;
    b->nbytes = nbytes;
    st->active_blobs++;
    return b;
}

static RtBlob *rt_blob_find(RtState *st, uint64_t id) {
    for (int i = 0; i < RT_MAX_BLOBS; ++i) {
        if (st->blobs[i].in_use && st->blobs[i].id == id) return &st->blobs[i];
    }
    return NULL;
}

static void rt_blob_unlink(RtState *st, RtBlob *b) {
    if (!b || !b->in_use) return;
    unlinkat(st->dir_fd, b->name, 0);
    b->in_use = false;
    if (st->active_blobs > 0) st->active_blobs--;
}

/* -------------------------------------------------------------------------
 * Session Directory, Stale Sweep & Lifecycle
 * ------------------------------------------------------------------------- */

static void rt_sweep_stale_dirs(const char *base_dir) {
    int base_fd = open(base_dir, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (base_fd < 0) return;
    DIR *d = fdopendir(base_fd);
    if (!d) {
        close(base_fd);
        return;
    }
    uid_t uid = getuid();
    char prefix[64];
    snprintf(prefix, sizeof(prefix), "alien-ml-%u-", (unsigned)uid);
    size_t plen = strlen(prefix);

    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (strncmp(de->d_name, prefix, plen) != 0) continue;
        int dfd = openat(base_fd, de->d_name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        if (dfd < 0) continue;
        struct stat sb;
        if (fstat(dfd, &sb) != 0 || !S_ISDIR(sb.st_mode) ||
            sb.st_uid != uid || (sb.st_mode & 077) != 0) {
            close(dfd);
            continue;
        }
        int lfd = openat(dfd, ".lock", O_RDWR | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
        if (lfd < 0) {
            close(dfd);
            continue;
        }
        struct stat lsb;
        if (fstat(lfd, &lsb) != 0 || !S_ISREG(lsb.st_mode)) {
            close(lfd);
            close(dfd);
            continue;
        }
        if (flock(lfd, LOCK_EX | LOCK_NB) == 0) {
            int dup_dfd = fcntl(dfd, F_DUPFD_CLOEXEC, 0);
            if (dup_dfd >= 0) {
                DIR *sub = fdopendir(dup_dfd);
                if (sub) {
                    struct dirent *sde;
                    while ((sde = readdir(sub)) != NULL) {
                        if (strcmp(sde->d_name, ".") == 0 || strcmp(sde->d_name, "..") == 0) continue;
                        unlinkat(dfd, sde->d_name, 0);
                    }
                    closedir(sub);
                } else {
                    close(dup_dfd);
                }
            }
            close(lfd);
            close(dfd);
            unlinkat(base_fd, de->d_name, AT_REMOVEDIR);
        } else {
            close(lfd);
            close(dfd);
        }
    }
    closedir(d);
}

static bool rt_create_session_dir(RtState *st, char *errbuf, size_t errsz) {
    const char *base = "/tmp";
    struct statvfs sv;
    if (statvfs("/dev/shm", &sv) == 0) {
        uint64_t avail = (uint64_t)sv.f_bavail * (uint64_t)sv.f_frsize;
        if (avail >= 64ULL * 1024ULL * 1024ULL) {
            base = "/dev/shm";
        }
    }
    if (strcmp(base, "/tmp") == 0) {
        const char *tmp = getenv("TMPDIR");
        if (tmp && tmp[0] == '/') base = tmp;
    }

    rt_sweep_stale_dirs(base);

    uid_t uid = getuid();
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    uint64_t nonce = ((uint64_t)ts.tv_nsec ^ ((uint64_t)getpid() << 16)) & 0xFFFFFFFFULL;
    char tmpl[PATH_MAX], final_dir[PATH_MAX], sock_path[sizeof(st->sock_path)];
    if (w7rt_fmt_session_paths((uint8_t *)tmpl, (int64_t)sizeof(tmpl), (uint8_t *)final_dir, (int64_t)sizeof(final_dir),
                               (uint8_t *)sock_path, (int64_t)sizeof(sock_path),
                               (const uint8_t *)base, (int64_t)strlen(base),
                               (int64_t)(unsigned)uid, (int64_t)(unsigned)getpid(), (int64_t)nonce) != 1) {
        snprintf(errbuf, errsz, "session path too long");
        return false;
    }
    if (!mkdtemp(tmpl)) {
        snprintf(errbuf, errsz, "mkdtemp failed: %s", strerror(errno));
        return false;
    }
    if (chmod(tmpl, 0700) != 0) {
        rmdir(tmpl);
        snprintf(errbuf, errsz, "chmod 0700 failed: %s", strerror(errno));
        return false;
    }
    int dfd = open(tmpl, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (dfd < 0) {
        rmdir(tmpl);
        snprintf(errbuf, errsz, "open session dir failed: %s", strerror(errno));
        return false;
    }
    int lfd = openat(dfd, ".lock", O_CREAT | O_EXCL | O_RDWR | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (lfd < 0 || flock(lfd, LOCK_EX | LOCK_NB) != 0) {
        snprintf(errbuf, errsz, "lock session dir failed");
        goto fail_dir;
    }
    if (rename(tmpl, final_dir) != 0) {
        snprintf(errbuf, errsz, "rename session dir failed: %s", strerror(errno));
        goto fail_dir;
    }
    snprintf(st->session_dir, sizeof(st->session_dir), "%s", final_dir);
    snprintf(st->sock_path, sizeof(st->sock_path), "%s", sock_path);
    st->dir_fd = dfd;
    st->lock_fd = lfd;
    return true;
fail_dir:
    if (lfd >= 0) close(lfd);
    unlinkat(dfd, ".lock", 0);
    close(dfd);
    rmdir(tmpl);
    return false;
}

static void rt_plans_free_all(RtState *st);

static void pq_cleanup(void);
static void pq_cleanup_owner(const void *owner);
static void rt_safetensors_teardown(RtState *st);
static void rt_llama3_close(RtState *st);
static void rt_llama3_close_all(RtState *st); /* W7: current + parked engines */

/* Native daemon-only serving engines (LLAMA3_*) remain gated to daemon mode;
 * PathGuard session file tracking is scoped per RtState owner so SAFETENSORS_* works in FFI. */
static bool rt_serving_daemon_paths(void) {
#ifdef ALIEN_ML_RT_LIBRARY
    return false;
#else
    return true;
#endif
}

/* Retire serving modules only after CUDA shutdown has drained and destroyed graphs. */
static void rt_serving_teardown(void *opaque) {
    RtState *st = opaque;
    st->cu.sampling_teardown = st->cu.serve_prior_teardown;
    st->cu.serve_prior_teardown = NULL;
    rt_safetensors_teardown(st);
    bool cap_blocked = st->cu.is_capturing || st->cu.capture_stuck;
    if (st->cu.sv_mod) {
        if (!st->poisoned && !cap_blocked && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(st->cu.sv_mod);
        else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)st->cu.sv_mod);
    }
    if (st->cu.l3_mod) {
        if (!st->poisoned && !cap_blocked && st->cu.cuModuleUnload) (void)st->cu.cuModuleUnload(st->cu.l3_mod);
        else if (cap_blocked) (void)rt_cublas_defer_stuck_handle((void *)st->cu.l3_mod);
    }
    st->cu.sv_mod = st->cu.l3_mod = NULL;
    memset(st->cu.sv_fn, 0, sizeof(st->cu.sv_fn));
    st->cu.sv_tc_ok = false;
    if (st->cu.sampling_teardown) st->cu.sampling_teardown(st);
}

/* Chain the existing late PTX teardown hook, after the graph and stream drain. */
static void rt_cuda_kvq_lora_teardown(void *opaque) {
    RtState *st = opaque;
    st->cu.sampling_teardown = st->cu.kvq_lora_prior_teardown;
    st->cu.kvq_lora_prior_teardown = NULL;
    rt_cuda_kv_quant_teardown(st);
    rt_cuda_lora_teardown(st);
    if (st->cu.sampling_teardown) st->cu.sampling_teardown(st);
}

static void rt_cuda_mxfp4_shutdown(RtState *st);
static void rt_kvx_cleanup(RtState *st);
static void rt_mig_cleanup(RtState *st);
static void rt_q3ep_cleanup(RtState *st);
static void rt_q3vl_cleanup(RtState *st);
static void rt_ds_cleanup(RtState *st);
static void rt_km_cleanup(RtState *st);
static void rt_l4_cleanup(RtState *st);
static void rt_mx_cleanup(RtState *st);
static void rt_mw_cleanup(RtState *st);
static void rt_wh_shutdown(RtState *st);
static void rt_tts_shutdown(RtState *st);
static void rt_omni_shutdown(RtState *st);
static void rt_ot_shutdown(RtState *st);
static void rt_moe_shutdown(RtState *st);
static void rt_scale8_shutdown(RtState *st);
static void rt_etbe_shutdown(RtState *st);
static void rt_async_ckpt_shutdown(RtState *st);
static void rt_ep8t_shutdown(RtState *st);
static void rt_nccl_opt_shutdown(RtState *st);
static void rt_jba_shutdown(RtState *st);

static void rt_cleanup_all_ex(RtState *st, int srv_fd, int cli_fd, bool release_globals) {
    if (release_globals) pq_cleanup();
    else pq_cleanup_owner(st);
    rt_shm_cleanup(st);
    if (cli_fd >= 0) close(cli_fd);
    if (srv_fd >= 0) close(srv_fd);
    if (st->is_cuda && st->cu.loaded) {
        rt_cgraph_shutdown_all_prepare(st);
    } else if (st->cu.is_capturing) {
        (void)rt_cgraph_abort_capture(st);
    }
    /* Drain (or abort) async collectives before any slot is freed: a pool-full free would
     * otherwise wait out the comm timeout or release a block a hung NCCL kernel still uses.
     * Never synchronize streams while a CUDA Graph capture is active or stuck. */
    if (!st->cu.is_capturing && !st->cu.capture_stuck) {
        rt_cuda_streams_sync_comm(st);
    }
    if (st->is_cuda && st->cu.loaded) {
        if (st->cu.stream && !st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck) (void)rt_cuda_sync(st);
        /* Destroy live CUDA Graphs before releasing plans, slots, scratch, or unloading PTX
         * modules (rt_moe_shutdown, rt_cuda_mxfp4_shutdown, etc.) in both daemon and FFI paths. */
        rt_cgraph_shutdown_all(st);
    }
    rt_llama3_close_all(st);
    if (!st->cu.loaded) rt_safetensors_teardown(st);
    ht_shutdown(st);
    rt_plans_free_all(st);
    rt_wpack_release_state(st);
    for (int i = 1; i < RT_MAX_SLOTS; ++i) {
        if (st->slots[i].in_use) rt_free_slot_idx(st, i);
    }
    /* Device buffers that DLPack exports still reference must outlive the CUDA shutdown below. */
    rt_dl_zombies_finish(st);
    for (int i = 0; i < RT_MAX_BLOBS; ++i) {
        if (st->blobs[i].in_use) rt_blob_unlink(st, &st->blobs[i]);
    }
    if (release_globals) rt_dist_cleanup_all(st);
    else rt_dist_cleanup_owner(st); /* in-process context closing while others stay live */
    rt_fsdp_p2p_unload(st);
    rt_pool_destroy(&st->pool);
    /* CR1-W2 begin */
    rt_tbe_scratch_free(st);
    /* CR1-W2 end */
    rt_qgemm_scratch_free(st);
    rt_qd_scratch_free(st);
    rt_hstu_scratch_free(st);
    rt_bf16_ws_free(st);
    /* CR1-W4 begin */
    if (release_globals) rt_ann_release_all();
    else rt_ann_release_owner(st);
    /* CR1-W4 end */
    if (release_globals) rt_dyn_emb_release_all();
    else rt_dyn_emb_release_owner(st);
    rt_kernels_cleanup(st);
    if (release_globals) rt_bulk_cleanup(st);
    if (!st->cu.loaded) {
        /* An abandoned FFI context still owns host metadata, but no live driver calls. */
        if (st->cu.sampling_teardown) st->cu.sampling_teardown(st);
        rt_cuda_kv_quant_teardown(st);
        rt_cuda_lora_teardown(st);
    } else if (st->cu.kv_quant || st->cu.lora_mod[0] || st->cu.lora_scratch_done) {
        st->cu.kvq_lora_prior_teardown = st->cu.sampling_teardown;
        st->cu.sampling_teardown = rt_cuda_kvq_lora_teardown;
    }
    rt_vit_gemm_free(st); /* host-only cuBLASLt descriptors, released while cuBLASLt is alive */
    if (st->cu.loaded && st->cu.vit_mod) {
        st->cu.vit_prior_teardown = st->cu.sampling_teardown;
        st->cu.sampling_teardown = rt_cuda_vit_chain_teardown;
    }
    if (st->cu.loaded) {
        st->cu.serve_prior_teardown = st->cu.sampling_teardown;
        st->cu.sampling_teardown = rt_serving_teardown;
    }
    rt_sk_chain_teardown(st);
    rt_og_chain_teardown(st); /* CR11-W3 */
    rt_kvx_cleanup(st);
    rt_mig_cleanup(st);
    rt_q3ep_cleanup(st);
    rt_q3vl_cleanup(st);
    rt_ds_cleanup(st);
    rt_km_cleanup(st);
    rt_l4_cleanup(st);
    rt_mx_cleanup(st);
    rt_mw_cleanup(st);
    rt_wh_shutdown(st);
    rt_tts_shutdown(st);
    rt_omni_shutdown(st);
    rt_ot_shutdown(st);
    rt_moe_shutdown(st);
    rt_scale8_shutdown(st);
    rt_async_ckpt_shutdown(st);
    rt_ep8t_shutdown(st);
    rt_etbe_shutdown(st);
    rt_nccl_opt_shutdown(st);
    if (release_globals) rt_dma_cleanup_all(st);
    if (release_globals) rt_hr_cleanup_all(st);
    if (release_globals) rt_os_cleanup_all(st);
    rt_cuda_mxfp4_shutdown(st);
    rt_jba_shutdown(st);
    rt_cuda_shutdown(st);
    rt_pg_cleanup_session(st); /* sweep any session files registered during async_ckpt teardown */
    rt_mtl_shutdown(st);
    rt_close_vulkan(st);
    rt_host_pool_drain(st);
    rt_batch_scratch_free(st);
    rt_session_scratch_free(st);
    rt_cublas_pin_dso_if_stuck();
    if (st->dir_fd >= 0) {
        unlinkat(st->dir_fd, "rt.sock", 0);
        unlinkat(st->dir_fd, ".lock", 0);
    }
    if (st->lock_fd >= 0) {
        close(st->lock_fd);
        st->lock_fd = -1;
    }
    if (st->dir_fd >= 0) {
        close(st->dir_fd);
        st->dir_fd = -1;
    }
    if (st->session_dir[0] != '\0') {
        rmdir(st->session_dir);
        st->session_dir[0] = '\0';
    }
}

static void rt_cleanup_all(RtState *st, int srv_fd, int cli_fd) {
    rt_cleanup_all_ex(st, srv_fd, cli_fd, true);
}

/* -------------------------------------------------------------------------
 * Wire Protocol Helpers
 * ------------------------------------------------------------------------- */

/* Session whose CUDA stream poisoning the response helpers enforce. Thread-local so
 * concurrent multi-context in-process callers never race on wire state. */
static _Thread_local RtState *g_wire_st = NULL;

static bool rt_wire_poisoned(void) {
    return g_wire_st && g_wire_st->poisoned;
}

static bool send_all(int fd, const char *buf, size_t len) {
    if (g_wire_st && g_wire_st->shm_resp_capture) {
        if (g_wire_st->shm_resp_overflow) return false;
        if (len > (size_t)g_wire_st->shm_resp_cap - g_wire_st->shm_resp_pos) {
            g_wire_st->shm_resp_overflow = true;
            return false;
        }
        if (len > 0) {
            unsigned char *dst = (unsigned char *)g_wire_st->shm_base + g_wire_st->shm_resp_off;
            memcpy(dst + g_wire_st->shm_resp_pos, buf, len);
            g_wire_st->shm_resp_pos += len;
        }
        return true;
    }
    size_t off = 0;
    while (off < len) {
        ssize_t n = send(fd, buf + off, len - off, MSG_NOSIGNAL);
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) return false;
        off += (size_t)n;
    }
    return true;
}

/* Sends one OK line; only SHUTDOWN calls this directly, since a poisoned
 * session must still be able to acknowledge its own shutdown. */
static void send_ok_raw(int fd, uint64_t req_id, const char *payload) {
    char small[512];
    size_t plen = (payload && payload[0] != '\0') ? strlen(payload) : 0u;
    int64_t r = w7rt_fmt_ok_hdr((uint8_t *)small, (int64_t)sizeof(small), (int64_t)req_id,
                                (const uint8_t *)(plen ? payload : ""), (int64_t)plen, plen ? 1 : 0);
    if (r > 0) {
        (void)send_all(fd, small, (size_t)r);
        return;
    }
    if (r < 0 && r > -1024) {
        if (send_all(fd, small, (size_t)(-r)) && send_all(fd, payload, plen)) (void)send_all(fd, "\n", 1);
        return;
    }
    if (r <= -1024) {
        /* Environment-derived paths (INFO) may carry control bytes. */
        char *line = (char *)malloc(plen + 2u);
        if (!line) return;
        int64_t cl = w7rt_wire_clean((uint8_t *)line, (int64_t)(plen + 1u), (const uint8_t *)payload, (int64_t)plen);
        if (cl >= 0) {
            line[cl] = '\n';
            if (send_all(fd, small, (size_t)(-r - 1024))) (void)send_all(fd, line, (size_t)cl + 1u);
        }
        free(line);
    }
}

/* File-backed downloads and other helpers may report a generic CUDA error after a failed
 * join. Promote it here, so the request that poisoned the session already reports that state. */
static void send_err(int fd, uint64_t req_id, int op_idx, const char *code, const char *msg) {
    char buf[1024];
    bool cap_aborted = g_wire_st && rt_cgraph_abort_capture(g_wire_st);
    if (g_wire_st) rt_cu_aux_force_join(g_wire_st);
    if (rt_wire_poisoned()) code = "ERR_SESSION_POISONED";
    const char *cs = code ? code : "ERR_INTERNAL";
    const char *ms = msg ? msg : "error";
    int64_t n = w7rt_fmt_err((uint8_t *)buf, (int64_t)sizeof(buf), (int64_t)req_id, (int64_t)op_idx,
                             (const uint8_t *)cs, (int64_t)strlen(cs),
                             (const uint8_t *)ms, (int64_t)strlen(ms), cap_aborted ? 1 : 0);
    if (n > 0) (void)send_all(fd, buf, (size_t)n);
}

/* Sends an OK line unless this request poisoned the session, in which case the
 * caller must learn the session is unusable rather than see a success. */
static void send_ok(int fd, uint64_t req_id, const char *payload) {
    if (rt_wire_poisoned()) {
        send_err(fd, req_id, 0, "ERR_SESSION_POISONED", "CUDA stream synchronization failed; session poisoned");
        return;
    }
    send_ok_raw(fd, req_id, payload);
}

/* Fast single-integer OK response ("OK <req_id> <val>\n") with zero snprintf overhead. */
static inline bool rt_ret_err(int fd, uint64_t req_id, const char *code, const char *msg) {
    send_err(fd, req_id, 0, code, msg);
    return true;
}

static void send_ok_u64(int fd, uint64_t req_id, uint64_t val) {
    if (rt_wire_poisoned()) {
        send_err(fd, req_id, 0, "ERR_SESSION_POISONED", "CUDA stream synchronization failed; session poisoned");
        return;
    }
    char buf[64];
    int64_t n = w7rt_fmt_ok_u64((uint8_t *)buf, (int64_t)sizeof(buf), (int64_t)req_id, (int64_t)val);
    if (n > 0) (void)send_all(fd, buf, (size_t)n);
}

static void send_ok_u64_pair(int fd, uint64_t req_id, uint64_t a, uint64_t b) {
    uint64_t pair[2] = { a, b };
    char payload[64];
    (void)w7rt_fmt_u64_list((uint8_t *)payload, (int64_t)sizeof(payload), (const uint8_t *)pair, 16, 2);
    send_ok(fd, req_id, payload);
}

#include "rt_safetensors.h"
#include "rt_cuda_llama3.h"
#include "rt_cuda_mamba2.h"
#include "rt_cuda_llama3_tp4.h"
#include "rt_cuda_kv_xfer.h"
#include "rt_cuda_cluster_migrate.h"
#include "rt_cuda_serve_ext.h"
#include "rt_cuda_w8a8.h"
#include "rt_quant_matmul.h"
#include "rt_cuda_sparse24.h"
#include "rt_cuda_qwen3_moe.h"
#include "rt_cuda_awq_gptq.h"
#include "rt_cuda_qwen3_tp8.h"
#include "rt_cuda_deepseek_mla.h"
#include "rt_cuda_deltanet.h"
#include "rt_cuda_mxfp4.h"
#include "rt_cublaslt_fp4.h"
#include "rt_cuda_nvfp4.h"
#include "rt_cuda_quant_suite.h"
#include "rt_cuda_recsys_quant.h"
#include "rt_cuda_grammar.h"
#include "rt_cuda_ann.h"
#include "rt_cuda_vision_vit.h"
#include "rt_cuda_hstu_prefix.h"
#include "rt_ffi_jagged.h"
#include "rt_cuda_jagged_attn.h"
#include "rt_cuda_llama4.h"
#include "rt_cuda_kimi_fp8.h"
#include "rt_cuda_mla_fp8.h"
#include "rt_cuda_moe_w4_tc.h"
#include "rt_cuda_vlm.h"
#include "rt_cuda_qwen3_vl_tp8.h"
#include "rt_cuda_flux.h"
#include "rt_cuda_whisper.h"
#include "rt_cuda_video_dit.h"
#include "rt_cuda_tts.h"
#include "rt_cuda_omni.h"
#include "rt_cuda_omni_talker.h"
#include "rt_cuda_conv1d_direct.h"
#include "rt_cuda_pretrain.h"
#include "rt_cuda_dcn_prod.h"
#include "rt_cuda_interact_bmm.h"
#include "rt_cuda_moe.h"
#include "rt_cuda_rl.h"
#include "rt_cuda_8gpu_scale.h"
#include "rt_cuda_4d_parallel.h"
#include "rt_cuda_async_ckpt.h"
#include "rt_cuda_ep8_train.h"
#include "rt_cuda_elastic_tbe.h"
#include "rt_nccl_opt.h"

static int split_ws_with_offs(char *s, char **toks, int max_toks, uint32_t *offs_buf, int offs_cap) {
    if (!s || max_toks < 0) return -1;
    uint32_t stack_offs[RT_PLAN_MAX_IO + 16];
    uint32_t *offs = stack_offs;
    bool heap_alloc = false;
    if (max_toks > (int)(sizeof(stack_offs) / sizeof(stack_offs[0]))) {
        if (offs_buf && max_toks <= offs_cap) {
            offs = offs_buf;
        } else {
            offs = (uint32_t *)malloc((size_t)max_toks * sizeof(uint32_t));
            if (!offs) return -1;
            heap_alloc = true;
        }
    }
    int64_t n = w7rt_split_ws((uint8_t *)s, (int64_t)strlen(s), (uint8_t *)offs, (int64_t)max_toks * 4, (int64_t)max_toks);
    for (int64_t i = 0; i < n; ++i) toks[i] = s + offs[i];
    if (heap_alloc) free(offs);
    return (int)n;
}

static int split_ws(char *s, char **toks, int max_toks) {
    return split_ws_with_offs(s, toks, max_toks, NULL, 0);
}

static const char RT_MMAP_OP_ERR[] = "mmap-backed TBE handle is only supported by TBE ops and DOWNLOAD";

static inline bool rt_handle_is_mmap(RtState *st, uint64_t h) {
    RtSlot *s = rt_lookup_handle(st, h);
    return s && s->is_mmap;
}

/* Resolve handle reference: either plain "<u64>" (standalone) or "h:<u64>" / "r:<idx>" (batch).
 * Rejects TBE_MMAP_OPEN slots when allow_mmap is false so non-TBE ops never dereference a
 * potentially truncated file mapping without a SIGBUS guard. */
static bool resolve_ref_ex(RtState *st, const char *tok, bool in_batch,
                           const uint64_t *reg_h, int cur_op, bool allow_mmap,
                           uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    uint64_t h = 0;
    *out_h = 0;
    int64_t r = w7rt_parse_ref((const uint8_t *)tok, (int64_t)strlen(tok), in_batch ? 1 : 0,
                               (const uint8_t *)(reg_h ? reg_h : &h), (reg_h && cur_op > 0) ? (int64_t)cur_op * 8 : 0,
                               (int64_t)cur_op, (uint8_t *)&h, 8);
    if (r == -3) return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid batch register ref");
    if (r < 0) return rt_op_err(errcode, errbuf, errsz, "ERR_PARSE", in_batch ? "bad handle ref" : "invalid handle integer");
    RtSlot *s = rt_lookup_handle(st, h);
    if (r == 1 && !s) return rt_op_err(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale handle");
    if (!allow_mmap && s && s->is_mmap) return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s", RT_MMAP_OP_ERR);
    *out_h = h;
    return true;
}

static bool resolve_ref(RtState *st, const char *tok, bool in_batch,
                        const uint64_t *reg_h, int cur_op,
                        uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    return resolve_ref_ex(st, tok, in_batch, reg_h, cur_op, false, out_h, errcode, errbuf, errsz);
}

static bool parse_kernel_arg(RtState *st, const char *spec, bool in_batch,
                             const uint64_t *reg_h, int cur_op,
                             AlienArg *arg, int *arg_slot,
                             char *errcode, char *errbuf, size_t errsz) {
    memset(arg, 0, sizeof(*arg));
    *arg_slot = 0;
    if (!spec) return rt_op_err(errcode, errbuf, errsz, "ERR_PARSE", "bad kernel arg spec");
    W7KernArgHdr hdr;
    int64_t pr = w7rt_parse_kernel_arg_hdr((const uint8_t *)spec, (int64_t)strlen(spec), (uint8_t *)&hdr, (int64_t)sizeof(hdr));
    if (pr == -4) return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "unknown dtype");
    if (pr < 0) return rt_op_err(errcode, errbuf, errsz, "ERR_PARSE", "bad kernel arg spec");
    RtDtype dt = (RtDtype)hdr.dtype;
    const char *val_s = spec + hdr.val_off;
    if (hdr.kind == 0) {
        if (!rt_parse_scalar_val(dt, val_s, arg)) return rt_op_err(errcode, errbuf, errsz, "ERR_PARSE", "bad scalar value");
        return true;
    }
    uint64_t h = 0;
    if (!resolve_ref(st, val_s, in_batch, reg_h, cur_op, &h, errcode, errbuf, errsz)) return false;
    RtSlot *s = rt_lookup_handle(st, h);
    if (!s) return rt_op_err(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale handle");
    if (s->dtype != dt) return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "kernel arg dtype mismatch");
    if (hdr.kind == 2 && rt_slot_is_readonly(s)) return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "cannot pass read-only mmap slot as writable slice");
    arg->kind = (int32_t)hdr.kind;
    arg->dtype = (int32_t)dt;
    arg->ptr = s->is_cuda ? (void *)(uintptr_t)s->dev_ptr : s->host_ptr;
    arg->len = s->numel;
    *arg_slot = rt_handle_slot(h);
    return true;
}

/* -------------------------------------------------------------------------
 * CUDA-Native Fill Helper
 * ------------------------------------------------------------------------- */

static bool rt_cuda_fill(RtState *st, RtDtype dt, int64_t numel, const AlienArg *val,
                         uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!st || !st->is_cuda || !st->cu.loaded) return rt_op_err(errcode, errbuf, errsz, "ERR_NO_CUDA", "CUDA not initialized");
    if (!val || numel < 0 || (!rt_is_std_dtype(dt) && dt != DT_U8)) return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid CUDA fill args");
    uint8_t raw8[8] = {0}, elem[8] = {0};
    memcpy(raw8, &val->val, 8);
    if (w7rt_cuda_fill_pack_chunk((int64_t)dt, raw8, 8, elem, 8, NULL, 0, numel) < 0) {
        return rt_op_err(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_INVALID_ARG", "unsupported CUDA fill dtype");
    }

    /* Pick the fill path before allocating, so a pattern a capture cannot record is refused
     * without touching the slot table or the pool: freeing a just-allocated slot mid-capture
     * can reach cuMemFree when the pool is full, which a capture forbids (rev-1 R47 HIGH-1).
     * plan: 1=d8_async, 2=d32_async, 3=d16 (async during capture; legacy cuMemsetD16_v2 outside capture),
     * 4=sm_80 PTX u64 fill kernel (never module-loaded mid-capture; falls back to plan=6 outside capture
     * when the module cannot load), 5=split 32-bit async memset nodes (<=64 elems during capture),
     * 6=legacy-stream HtoD chunk (refused during capture because it would invalidate capture). */
    int64_t plan = w7rt_cuda_fill_plan((int64_t)dt, numel, elem, 8, st->cu.is_capturing ? 1 : 0,
                                       st->cu.is_mock ? 1 : 0, st->cu.recsys_mod != NULL ? 1 : 0,
                                       st->cu.cuMemsetD16Async != NULL ? 1 : 0,
                                       st->cu.cuMemsetD16_v2 != NULL ? 1 : 0,
                                       st->cu.cuMemsetD32Async != NULL ? 1 : 0);
    if (plan == -2) return rt_op_err(errcode, errbuf, errsz, "ERR_CAPTURE", "this FILL pattern cannot be captured in a CUDA Graph");
    if (plan < 0) return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid CUDA fill args");
    if (plan == 4 && !st->cu.recsys_mod) {
        if (!rt_cuda_ensure_recsys_mod(st, errcode, errbuf, errsz)) {
            errcode[0] = '\0';
            if (errsz > 0) errbuf[0] = '\0';
            plan = 6;
        }
    }

    int slot = rt_alloc_slot(st, dt, numel, out_h, errbuf, errsz);
    if (slot < 0) {
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (plan == 0) return true;
    RtSlot *out = &st->slots[slot];
    CUresult r = CUDA_SUCCESS;
    const char *fmsg = "CUDA fill failed";
    if (plan == 1) {
        r = st->cu.cuMemsetD8Async(out->dev_ptr, elem[0], out->nbytes, st->cu.stream);
        fmsg = "CUDA stream fill failed";
    } else if (plan == 2) {
        uint32_t u32 = 0;
        memcpy(&u32, elem, sizeof(u32));
        r = st->cu.cuMemsetD32Async(out->dev_ptr, u32, (size_t)numel, st->cu.stream);
        fmsg = "CUDA stream fill failed";
    } else if (plan == 3) {
        uint16_t u16 = 0;
        memcpy(&u16, elem, 2);
        r = st->cu.cuMemsetD16Async ? st->cu.cuMemsetD16Async(out->dev_ptr, (unsigned short)u16, (size_t)numel, st->cu.stream)
                                    : st->cu.cuMemsetD16_v2(out->dev_ptr, (unsigned short)u16, (size_t)numel);
        fmsg = "CUDA 16-bit fill failed";
    } else if (plan == 4) {
        uint64_t u64 = 0;
        memcpy(&u64, elem, 8);
        if (rt_cuda_fill_u64_async(st, out->dev_ptr, u64, (uint64_t)numel, errcode, errbuf, errsz)) return true;
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return false;
    } else if (plan == 5) {
        uint32_t lo = 0, hi = 0;
        memcpy(&lo, elem, 4);
        memcpy(&hi, elem + 4, 4);
        fmsg = "CUDA capture 64-bit fill failed";
        for (int64_t i = 0; i < numel && r == CUDA_SUCCESS; ++i) {
            CUdeviceptr p = out->dev_ptr + (CUdeviceptr)((size_t)i * 8);
            r = st->cu.cuMemsetD32Async(p, lo, 1, st->cu.stream);
            if (r == CUDA_SUCCESS) r = st->cu.cuMemsetD32Async(p + 4, hi, 1, st->cu.stream);
        }
    } else {
        uint8_t chunk[8192];
        int64_t max_take = w7rt_cuda_fill_pack_chunk((int64_t)dt, raw8, 8, elem, 8, chunk, (int64_t)sizeof(chunk), numel);
        if (max_take <= 0) { rt_free_slot_idx(st, slot); *out_h = 0; return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "fill chunk failed"); }
        fmsg = "cuMemcpyHtoD_v2 fill failed";
        for (size_t off = 0; off < out->nbytes && r == CUDA_SUCCESS; ) {
            size_t take = out->nbytes - off;
            if (take > (size_t)max_take) take = (size_t)max_take;
            r = st->cu.cuMemcpyHtoD_v2(out->dev_ptr + (CUdeviceptr)off, chunk, take);
            off += take;
        }
    }
    if (r != CUDA_SUCCESS) {
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return rt_op_errf(errcode, errbuf, errsz, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA", "%s: %d", fmsg, r);
    }
    return true;
}

/* -------------------------------------------------------------------------
 * Unified Compute Op Executor (Standalone + BATCH_RUN)
 * ------------------------------------------------------------------------- */

/* CR1-W5 begin */
#include "rt_featprep_ops.h"
/* CR1-W5 end */
/* Fused CPU_* Transformer/optimizer verbs (needs resolve_ref above). */
#include "rt_cpu_fused_verbs.h"

static bool rt_exec_cuda_gemm_or_bmm(RtState *st, bool is_bmm, RtSlot *sa, RtSlot *sb,
                                     int64_t b, int64_t m, int64_t n, int64_t k, bool ta, bool tb,
                                     uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!st->is_cuda || !st->cublas.loaded) return rt_op_err(errcode, errbuf, errsz, "ERR_NO_CUDA", "cuBLAS not initialized");
    if (!sa || !sb || !sa->is_cuda || !sb->is_cuda || sa->dtype != sb->dtype) {
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CUDA GEMM/BMM requires matching CUDA slots");
    }
    int64_t out_n = 0;
    int64_t vr = w7rt_validate_cuda_gemm_bmm(is_bmm ? 1 : 0, (int64_t)sa->dtype, b, m, n, k,
                                             sa->numel, sb->numel, (uint8_t *)&out_n, 8);
    if (vr <= 0) return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CUDA GEMM/BMM dtype or shape mismatch");
    int out_slot = rt_alloc_slot(st, sa->dtype, out_n, out_h, errbuf, errsz);
    if (out_slot < 0) {
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    bool ok = is_bmm ? rt_cublas_bmm(st, sa, sb, &st->slots[out_slot], b, m, n, k, ta, tb, errbuf, errsz)
                     : rt_cublas_gemm(st, sa, sb, &st->slots[out_slot], m, n, k, ta, tb, errbuf, errsz);
    if (!ok) {
        rt_free_slot_idx(st, out_slot);
        *out_h = 0;
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA");
        return false;
    }
    return true;
}

static bool rt_exec_fill_rand(RtState *st, RtDtype dt, int64_t numel, int64_t seed64, float sc,
                              uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    uint32_t seed = (uint32_t)(uint64_t)seed64;
    if (st->is_cuda) {
        if (!st->cu.loaded) return rt_op_err(errcode, errbuf, errsz, "ERR_NO_CUDA", "CUDA not initialized");
        if (numel > 0 && !rt_cuda_ensure_half_mod(st, errcode, errbuf, errsz)) return false;
        int slot = rt_alloc_slot(st, dt, numel, out_h, errbuf, errsz);
        if (slot < 0) {
            strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
            return false;
        }
        if (numel > 0) {
            CUfunction fn = (dt == DT_F32) ? st->cu.fn_fill_rand_f32
                                           : (dt == DT_BF16) ? st->cu.fn_fill_rand_bf16 : st->cu.fn_fill_rand_u32;
            CUdeviceptr dp = st->slots[slot].dev_ptr;
            uint64_t un = (uint64_t)numel;
            void *params[4] = { &dp, &un, &seed, &sc };
            unsigned int gx = rt_cuda_grid_1d_capped(un, 256u);
            CUresult r = st->cu.cuLaunchKernel(fn, gx, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
            if (r != CUDA_SUCCESS) {
                rt_free_slot_idx(st, slot);
                *out_h = 0;
                return rt_op_errf(errcode, errbuf, errsz, "ERR_CUDA", "FILL_RAND launch failed: %d", (int)r);
            }
            st->cuda_launches++;
        }
        return true;
    }
    int slot = rt_alloc_slot(st, dt, numel, out_h, errbuf, errsz);
    if (slot < 0) {
        strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (dt == DT_U32) {
        if (w7rt_fill_rand_u32_buf((uint8_t *)st->slots[slot].host_ptr,
                                   (int64_t)st->slots[slot].nbytes, numel, seed64) < 0) {
            rt_free_slot_idx(st, slot);
            *out_h = 0;
            return rt_op_err(errcode, errbuf, errsz, "ERR_INTERNAL", "FILL_RAND u32 fill failed");
        }
        return true;
    }
    float sc2 = sc * 4.656612873077393e-10f;
    uint32_t s1 = seed * 0x9E3779B9u;
    uint32_t s2 = seed * 0xC2B2AE35u;
    for (int64_t i = 0; i < numel; ++i) {
        uint32_t x = ((uint32_t)i + s1) * 0x9E3779B1u;
        x = (x ^ (x >> 16)) * 0x85EBCA6Bu;
        x = ((x ^ (x >> 13)) ^ s2) * 0xC2B2AE35u;
        x = x ^ (x >> 16);
        if (dt == DT_F32) ((float *)st->slots[slot].host_ptr)[i] = (float)(int32_t)x * sc2;
        else ((uint16_t *)st->slots[slot].host_ptr)[i] = rt_f32_to_bf16((float)(int32_t)x * sc2);
    }
    return true;
}

static bool rt_comp_emit_err(const char *verb, int64_t ec, char *errcode, char *errbuf, size_t errsz) {
    if (ec == 2) return rt_op_errf(errcode, errbuf, errsz, "BAD_ARGS", "bad %s args", verb);
    if (ec == 3) return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid %s arg", verb);
    if (ec == 4) return rt_op_errf(errcode, errbuf, errsz, "ERR_NO_CUDA", "%s backend mismatch", verb);
    return rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "bad %s args", verb);
}

static bool exec_compute_op(RtState *st, char **toks, int ntoks, bool in_batch,
                            const uint64_t *reg_h, int cur_op,
                            uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
#define E_OUT out_h, errcode, errbuf, errsz
#define E_ERR(c, m) rt_op_err(errcode, errbuf, errsz, (c), (m))
    const char *verb = toks[0];
    int mtl_r = rt_mtl_exec_compute(st, toks, ntoks, in_batch, reg_h, cur_op, E_OUT);
    if (mtl_r != 0) return mtl_r > 0;
    /* Fused inference batches use CPU_* frequently. Skip the generic verb chain. */
    if (strncmp(verb, "CPU_", 4) == 0) {
        int fr = rt_cpu_fused_exec(st, toks, ntoks, in_batch, reg_h, cur_op, E_OUT);
        if (fr != 0) return fr > 0;
        return E_ERR("ERR_PARSE", "unknown compute verb");
    }
    /* CR1-W5 begin */
    if (fp_verb(verb)) {
        FpRpc rpc = {st, in_batch, reg_h, cur_op, E_OUT};
        return fp_exec(&rpc, toks, ntoks);
    }
    /* CR1-W5 end */
    W7TokBuf tb;
    if (!w7_pack_toks(&tb, toks, ntoks)) return E_ERR("ERR_OOM", "compute op token buffer OOM");
    W7CompReq req;
    uint64_t dummy_reg = 0;
    int64_t pr = w7rt_parse_compute_op(tb.ptr, (int64_t)tb.len, (const uint8_t *)tb.meta, (int64_t)ntoks * 8,
                                       (const uint8_t *)(reg_h ? reg_h : &dummy_reg),
                                       (reg_h && cur_op > 0) ? (int64_t)cur_op * 8 : 0,
                                       (uint8_t *)&req, (int64_t)sizeof(req),
                                       (int64_t)ntoks, in_batch ? 1 : 0, (int64_t)cur_op, st->is_cuda ? 1 : 0);
    w7_tokbuf_free(&tb);
    if (pr < 0) return E_ERR("ERR_PARSE", "unknown compute verb");
    if (req.err_code != 0 && req.err_sub == 0) return rt_comp_emit_err(verb, req.err_code, errcode, errbuf, errsz);

    AlienArg v0, v1, v2;
    memset(&v0, 0, sizeof(v0));
    memset(&v1, 0, sizeof(v1));
    memset(&v2, 0, sizeof(v2));
    if (req.op == 14) {
        v0.val.f32 = 1.0f;
        if (req.f_tok0 >= 0 && !rt_parse_scalar_val(DT_F32, toks[req.f_tok0], &v0)) {
            return E_ERR("ERR_PARSE", "expected BMM_EX A B batch M N K [ta tb] out_dtype [alpha]");
        }
    }

    RtSlot *s[6] = {NULL, NULL, NULL, NULL, NULL, NULL};
    bool allow_mmap = (req.flags & 1) != 0;
    for (int i = 0; i < req.n_refs; ++i) {
        if (req.ref_tok[i] < 0) continue;
        s[i] = rt_lookup_handle(st, req.ref_h[i]);
        if (!s[i]) return E_ERR("ERR_STALE_HANDLE", "stale handle");
        if (!allow_mmap && s[i]->is_mmap) return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "%s", RT_MMAP_OP_ERR);
    }
    if (req.err_code != 0) return rt_comp_emit_err(verb, req.err_code, errcode, errbuf, errsz);
    if ((req.flags & 4) != 0) {
        bool any_cu = st->is_cuda;
        for (int i = 0; i < req.n_refs; ++i) any_cu = any_cu || (s[i] && s[i]->is_cuda);
        if (any_cu) return rt_op_errf(errcode, errbuf, errsz, "ERR_NO_CUDA", "%s is CPU-only", verb);
    }

    const int64_t *a = req.iargs;
    RtDtype dt = (RtDtype)req.dtype;
    const char *sarg = (req.str_tok >= 0) ? toks[req.str_tok] : "";
    switch (req.op) {
        case 1: {
            bool zi = (req.flags & 8) != 0;
            int slot = rt_alloc_slot_ex(st, dt, a[0], zi, out_h, errbuf, errsz);
            if (slot < 0) { strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM"); return false; }
            RtSlot *sl = &st->slots[slot];
            if (zi && st->is_cuda && sl->nbytes > 0 &&
                st->cu.cuMemsetD8Async(sl->dev_ptr, 0, sl->nbytes, st->cu.stream) != CUDA_SUCCESS) {
                if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
                rt_free_slot_idx(st, slot);
                *out_h = 0;
                return E_ERR("ERR_CUDA", "ALLOC zero fill failed");
            }
            return true;
        }
        case 2:
            if (!rt_parse_scalar_val(dt, toks[req.f_tok0], &v0)) return E_ERR("ERR_PARSE", "bad FILL args");
            return st->is_cuda ? rt_cuda_fill(st, dt, a[0], &v0, E_OUT) : rt_op_fill(st, dt, a[0], &v0, E_OUT);
        case 3:
            if (!rt_parse_scalar_val(DT_F32, toks[req.f_tok0], &v0)) return E_ERR("ERR_PARSE", "bad FILL_RAND args");
            return rt_exec_fill_rand(st, dt, a[0], a[1], v0.val.f32, E_OUT);
        case 4:
            return rt_op_arange(st, dt, a[0], E_OUT);
        case 5:
            return rt_op_ew_unary(st, sarg, s[0], E_OUT);
        case 6:
            return rt_op_ew_binary(st, sarg, s[0], s[1], E_OUT);
        case 7:
            return rt_op_ew_ternary_where(st, s[0], s[1], s[2], E_OUT);
        case 8:
            if (st->is_cuda || s[0]->is_cuda) {
                if (st->is_cuda && s[0]->is_cuda &&
                    (dt == DT_BF16 || dt == DT_F16 || s[0]->dtype == DT_BF16 || s[0]->dtype == DT_F16)) {
                    return rt_cuda_half_cast(st, dt, s[0], E_OUT);
                }
                return E_ERR("ERR_NO_CUDA", "CAST is CPU-only");
            }
            return rt_op_cast(st, dt, s[0], E_OUT);
        case 9: {
            bool cuda_half = st->is_cuda && s[0]->is_cuda && (s[0]->dtype == DT_BF16 || s[0]->dtype == DT_F16);
            if ((st->is_cuda || s[0]->is_cuda) && !cuda_half) return E_ERR("ERR_NO_CUDA", "COPY_STRIDED is CPU-only");
            if (cuda_half) {
                return rt_cuda_half_copy_strided(st, s[0], (int)a[0], a[1], req.shape, req.in_st, a[2], a[3], req.out_st, E_OUT);
            }
            return rt_op_copy_strided(st, s[0], (int)a[0], a[1], req.shape, req.in_st, a[2], a[3], req.out_st, E_OUT);
        }
        case 10:
            return rt_op_concat2(st, s[0], s[1], a[0], a[1], a[2], E_OUT);
        case 11:
            if (st->is_cuda || s[0]->is_cuda || s[1]->is_cuda) {
                return rt_exec_cuda_gemm_or_bmm(st, false, s[0], s[1], 1, a[0], a[1], a[2], a[3] != 0, a[4] != 0, E_OUT);
            }
#ifdef ALIEN_ML_WITH_VULKAN
            if (st->vulkan) {
                int vk = rt_vk_try_gemm(st, s[0], s[1], a[0], a[1], a[2], a[3] != 0, a[4] != 0, E_OUT);
                if (vk != 0) return vk > 0;
            }
#endif
            return rt_gemm2_op(st, s[0], s[1], a[0], a[1], a[2], a[3] != 0, a[4] != 0, E_OUT);
        case 12:
            return rt_op_gemv_rows(st, s[0], s[1], a[0], a[1], a[2], E_OUT);
        case 13:
            if (st->is_cuda || s[0]->is_cuda || s[1]->is_cuda) {
                return rt_exec_cuda_gemm_or_bmm(st, true, s[0], s[1], a[0], a[1], a[2], a[3], a[4] != 0, a[5] != 0, E_OUT);
            }
            return rt_gemm2_bmm_op(st, s[0], s[1], a[0], a[1], a[2], a[3], a[4] != 0, a[5] != 0, E_OUT);
        case 14:
            if (!isfinite(v0.val.f32)) return E_ERR("ERR_INVALID_ARG", "BMM_EX requires 0/1 transpose flags and finite alpha");
            if (st->is_cuda || s[0]->is_cuda || s[1]->is_cuda) {
                return rt_cuda_op_bmm_ex(st, s[0], s[1], a[0], a[1], a[2], a[3], a[4] != 0, a[5] != 0, dt, v0.val.f32, NULL, E_OUT);
            }
            return rt_op_bmm_ex(st, s[0], s[1], a[0], a[1], a[2], a[3], a[4] != 0, a[5] != 0, dt, v0.val.f32, E_OUT);
        case 15: return rt_op_reduce_axis(st, sarg, s[0], a[0], a[1], a[2], E_OUT);
        case 16: return rt_op_gather(st, s[0], s[1], a[0], a[1], E_OUT);
        case 17: return rt_op_scatter_add(st, a[0], a[1], s[0], s[1], E_OUT);
        case 18:
        case 19: return rt_op_quant_pack(st, req.op == 18, sarg, s[0], a[0], a[1], a[2], E_OUT);
        case 20: return rt_dispatch_qgemm(st, sarg, s[0], s[1], s[2], a[0], a[1], a[2], E_OUT);
        case 21: return rt_op_quant_matmul(st, (uint32_t)a[0], s[0], s[1], s[2], s[3], s[4], a[1], a[2], a[3], dt, E_OUT);
        case 22:
        case 23: return rt_qd_op_pack(st, req.op == 22, sarg, s[0], a[0], a[1], a[2], E_OUT);
        case 24: return rt_qd_op_file_read(st, sarg, a[0], toks[req.f_tok0], a[1], E_OUT);
        case 25: return rt_qd_op_quantize(st, sarg, s[0], a[0], a[1], E_OUT);
        case 26: return rt_qd_op_gather(st, sarg, s[0], s[1], s[2], a[0], a[1], E_OUT);
        case 27:
            if (!rt_parse_scalar_val(DT_F32, toks[req.f_tok0], &v0)) return E_ERR("BAD_ARGS", "bad PAGED_ATTN args");
            return rt_op_paged_attn(st, s[0], s[1], s[2], s[3], s[4], s[5], a[0], a[1], a[2], a[3], a[4], v0.val.f32, E_OUT);
#define E_DISP(cu, cp, ...) (st->is_cuda ? cu(__VA_ARGS__) : cp(__VA_ARGS__))
        case 28: return E_DISP(rt_cuda_op_embedding_bag, rt_op_embedding_bag, st, s[0], s[1], s[2], s[3], a[0], a[1], a[2], (int)a[3], E_OUT);
        case 29: return E_DISP(rt_cuda_op_embedding_bag_bwd, rt_op_embedding_bag_bwd, st, s[0], s[1], s[2], s[3], a[0], a[1], a[2], (int)a[3], E_OUT);
        case 30:
            if (!rt_parse_scalar_val(DT_F64, toks[req.f_tok0], &v0)) return E_ERR("ERR_PARSE", "bad ROWWISE_ADAGRAD_STATE args");
            return E_DISP(rt_cuda_op_rowwise_adagrad_state, rt_op_rowwise_adagrad_state, st, s[0], s[1], s[2], a[0], a[1], v0.val.f64, E_OUT);
        case 31:
            if (!rt_parse_scalar_val(DT_F64, toks[req.f_tok0], &v0) ||
                !rt_parse_scalar_val(DT_F64, toks[req.f_tok1], &v1) ||
                !rt_parse_scalar_val(DT_F64, toks[req.f_tok2], &v2)) return E_ERR("ERR_PARSE", "bad ROWWISE_ADAGRAD_PARAM args");
            return E_DISP(rt_cuda_op_rowwise_adagrad_param, rt_op_rowwise_adagrad_param, st, s[0], s[1], s[2], a[0], a[1], v0.val.f64, v1.val.f64, v2.val.f64, E_OUT);
        case 32:
            if (!rt_parse_scalar_val(dt, toks[req.f_tok0], &v0)) return E_ERR("ERR_PARSE", "bad JAGGED_TO_PADDED args");
            return E_DISP(rt_cuda_op_jagged_to_padded, rt_op_jagged_to_padded, st, s[0], s[1], a[0], a[1], a[2], &v0, E_OUT);
        case 33: return E_DISP(rt_cuda_op_padded_to_jagged, rt_op_padded_to_jagged, st, s[0], s[1], a[0], a[1], a[2], a[3], E_OUT);
        case 34: return E_DISP(rt_cuda_op_argsort, rt_op_argsort, st, s[0], a[0], a[1], a[2], a[3] != 0, E_OUT);
        case 35: return E_DISP(rt_cuda_topk_f32, rt_op_topk_f32, st, s[0], a[0], a[1], a[2], s[1], E_OUT);
        case 36: return E_DISP(rt_cuda_op_bucketize, rt_op_bucketize, st, s[0], s[1], a[0] != 0, E_OUT);
        case 37: return E_DISP(rt_cuda_op_unique_consecutive, rt_op_unique_consecutive, st, s[0], E_OUT);
        case 38:
            if (!rt_parse_scalar_val(DT_F64, toks[req.f_tok0], &v0)) return E_ERR("ERR_PARSE", "bad HSTU_ATTN_FWD args");
            return E_DISP(rt_cuda_op_hstu_fwd, rt_op_hstu_attn_fwd, st, s[0], s[1], s[2], s[3], s[4], a[0], a[1], a[2], a[3], a[4], a[5], v0.val.f64, a[6], a[7], E_OUT);
        case 39:
            if (!rt_parse_scalar_val(DT_F64, toks[req.f_tok0], &v0)) return E_ERR("ERR_PARSE", "bad HSTU_ATTN_BWD args");
            return E_DISP(rt_cuda_op_hstu_bwd, rt_op_hstu_attn_bwd, st, s[0], s[1], s[2], s[3], s[4], s[5], a[0], a[1], a[2], a[3], a[4], a[5], v0.val.f64, a[6], a[7], E_OUT);
        case 40: return E_DISP(rt_cuda_op_tbe_fwd, rt_op_tbe_fwd, st, s[0], s[1], s[2], s[3], s[4], a[0], a[1], a[2], (int)a[3], E_OUT);
        case 41: return E_DISP(rt_cuda_op_tbe_quant_fwd, rt_op_tbe_quant_fwd, st, s[0], s[1], s[2], s[3], s[4], s[5], a[0], a[1], a[2], (int)a[3], (int)a[4], E_OUT);
        case 42: return E_DISP(rt_cuda_op_interact_fwd, rt_op_interact_dot_fwd, st, s[0], s[1], a[0], a[1], a[2], E_OUT);
        case 43: return E_DISP(rt_cuda_op_interact_bwd, rt_op_interact_dot_bwd, st, s[0], s[1], s[2], a[0], a[1], a[2], E_OUT);
        case 44: return rt_cuda_vec_bin(st, sarg, s[0], s[1], E_OUT);
        case 45: return rt_cuda_vec_bcast(st, sarg, (int32_t)a[0], (int32_t)a[1], a[2], a[3], s[0], s[1], E_OUT);
        case 46: return rt_cuda_vec_unary(st, sarg, s[0], E_OUT);
        case 47: return rt_cuda_vec_tril_mask(st, a[0], E_OUT);
        case 48: {
            bool dense_cover = (a[5] != 0) && rt_strided_dense_cover((int)a[0], req.shape, req.out_st, a[3], a[2], a[4]);
            int out_slot = rt_alloc_slot_ex(st, DT_F32, a[2], !dense_cover, out_h, errbuf, errsz);
            if (out_slot < 0) { strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM"); return false; }
            if (!rt_cuda_vec_copy_row_strided_into(st, s[0], &st->slots[out_slot], (int)a[0], a[1], req.shape, req.in_st, a[3], req.out_st, errcode, errbuf, errsz)) {
                rt_free_slot_idx(st, out_slot);
                *out_h = 0;
                return false;
            }
            return true;
        }
        case 49:
            *out_h = 0;
            return rt_cuda_vec_copy_row_strided_into(st, s[0], s[1], (int)a[0], a[1], req.shape, req.in_st, a[3], req.out_st, errcode, errbuf, errsz);
        case 50: return rt_cuda_vec_reduce_row(st, sarg, s[0], a[0], a[1], E_OUT);
        case 51: return rt_cuda_vec_softmax_row(st, s[0], a[0], a[1], E_OUT);
        case 52: return E_DISP(rt_cuda_op_gemm_epi, rt_op_gemm_epi, st, sarg, s[0], s[1], s[2], s[3], a[0], a[1], a[2], a[3] != 0, a[4] != 0, E_OUT);
#undef E_DISP
        case 53:
            if (!rt_parse_scalar_val(DT_F32, toks[req.f_tok0], &v0)) return E_ERR("ERR_PARSE", "bad LAYERNORM_FWD args");
            return rt_op_layernorm_fwd(st, s[0], s[1], s[2], a[0], a[1], v0.val.f32, E_OUT);
        case 54:
            if (!rt_parse_scalar_val(DT_F32, toks[req.f_tok0], &v0)) return E_ERR("ERR_PARSE", "bad LAYERNORM_BWD args");
            return rt_op_layernorm_bwd(st, s[0], s[1], s[2], a[0], a[1], v0.val.f32, a[2] != 0, E_OUT);
        case 55: {
            RtEwChainSpec spec;
            spec.n_steps = (int)a[0];
            for (int step = 0; step < spec.n_steps; ++step) {
                if (!rt_ew_chain_parse_step(toks[3 + step], &spec.steps[step])) {
                    return rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "bad EW_CHAIN step %d", step);
                }
            }
            return rt_op_ew_chain(st, s[0], &spec, E_OUT);
        }
        default:
            return E_ERR("ERR_PARSE", "unknown compute verb");
    }
#undef E_ERR
#undef E_OUT
}

static bool is_compute_verb(const char *v) {
    if (!v || !v[0]) return false;
    if (w7rt_compute_verb_id((const uint8_t *)v, (int64_t)strlen(v)) > 0) return true;
    return rt_cpu_fused_is_verb(v) || fp_verb(v);
}

/* -------------------------------------------------------------------------
 * BATCH_RUN Execution with Prevalidation, Last-Use Recycling & Poisoning
 * ------------------------------------------------------------------------- */

#define MAX_BATCH_OPS 65536
#define MAX_BATCH_HANDLES 4096
_Static_assert(MAX_BATCH_OPS == 65536 && MAX_BATCH_HANDLES == 4096, "BATCH_RUN limits");

typedef struct {
    char **lines;
    size_t lines_cap;
    uint64_t *donate_h;
    size_t donate_cap;
    uint64_t *out_regs;
    size_t out_regs_cap;
    bool *reg_is_out;
    int *last_use;
    char *(*op_toks)[64];
    int *op_ntoks;
    int *expire_head;
    int *expire_next;
    uint64_t *reg_h;
    size_t ops_cap;
    size_t op_toks_cap;
    char *out_buf;
    size_t out_buf_cap;
} RtBatchScratch;

/* Per-session batch scratch (lazily allocated, freed in rt_cleanup_all_ex and fork drop). */
#define RT_BATCH_CACHED_OPS 1024u
#define RT_BATCH_CACHED_LINES 2048u

static RtBatchScratch *rt_batch_ensure_scratch(RtState *st) {
    if (!st) return NULL;
    if (st->batch_scratch) return (RtBatchScratch *)st->batch_scratch;
    if (RT_SCRATCH_OOM_HIT(6)) return NULL;
    RtBatchScratch *bs = (RtBatchScratch *)calloc(1, sizeof(*bs));
    if (!bs) return NULL;
    st->batch_scratch = bs;
    return bs;
}

static void rt_batch_scratch_free(RtState *st) {
    if (!st || !st->batch_scratch) return;
    RtBatchScratch *bs = (RtBatchScratch *)st->batch_scratch;
    free(bs->lines);
    free(bs->donate_h);
    free(bs->out_regs);
    free(bs->reg_is_out);
    free(bs->last_use);
    free(bs->op_toks);
    free(bs->op_ntoks);
    free(bs->expire_head);
    free(bs->expire_next);
    free(bs->reg_h);
    free(bs->out_buf);
    free(bs);
    st->batch_scratch = NULL;
}

static bool rt_realloc_slot(void **slot, size_t bytes) {
    void *nb = realloc(*slot, bytes);
    if (!nb) return false;
    *slot = nb;
    return true;
}

static bool rt_batch_ensure_lines(RtBatchScratch *bs, size_t need) {
    if (need <= bs->lines_cap) return true;
    int64_t ncap = w7rt_grow_cap((int64_t)bs->lines_cap, (int64_t)need, 256, MAX_BATCH_OPS + 8);
    if (ncap <= 0 || !rt_realloc_slot((void **)&bs->lines, (size_t)ncap * sizeof(char *))) return false;
    bs->lines_cap = (size_t)ncap;
    return true;
}

static bool rt_batch_ensure_ops(RtBatchScratch *bs, size_t need) {
    if (need <= bs->ops_cap) return true;
    int64_t ncap = w7rt_grow_cap((int64_t)bs->ops_cap, (int64_t)need, 256, MAX_BATCH_OPS);
    if (ncap <= 0) return false;
    size_t uc = (size_t)ncap;
    bool ok = rt_realloc_slot((void **)&bs->reg_is_out, uc * sizeof(bool)) &&
              rt_realloc_slot((void **)&bs->last_use, uc * sizeof(int)) &&
              rt_realloc_slot((void **)&bs->op_ntoks, uc * sizeof(int)) &&
              rt_realloc_slot((void **)&bs->expire_head, uc * sizeof(int)) &&
              rt_realloc_slot((void **)&bs->expire_next, uc * sizeof(int)) &&
              rt_realloc_slot((void **)&bs->reg_h, uc * sizeof(uint64_t));
    if (!ok) return false;
    bs->ops_cap = uc;
    return true;
}

static bool rt_batch_ensure_op_toks(RtBatchScratch *bs, size_t need) {
    if (need <= bs->op_toks_cap) return true;
    int64_t ncap = w7rt_grow_cap((int64_t)bs->op_toks_cap, (int64_t)need, 64, MAX_BATCH_OPS);
    if (ncap <= 0 || !rt_realloc_slot((void **)&bs->op_toks, (size_t)ncap * sizeof(*bs->op_toks))) return false;
    bs->op_toks_cap = (size_t)ncap;
    return true;
}

/* CR3-W1: true when a successful batch TOPK_F32 stored indices into a caller tensor. The op was
 * validated (0 <= K <= N, indices[B*K]), so it wrote exactly when B*K > 0 and the destination is
 * a handle; an empty TOPK, or one into a batch register, mutates nothing outside the batch. */
static bool rt_batch_topk_wrote_ext(char **toks, int ntoks) {
    if (ntoks != 6) return false;
    return w7rt_batch_topk_wrote_ext((const uint8_t *)toks[2], (int64_t)strlen(toks[2]),
                                     (const uint8_t *)toks[4], (int64_t)strlen(toks[4]),
                                     (const uint8_t *)toks[5], (int64_t)strlen(toks[5]), (int64_t)ntoks) != 0;
}

static bool rt_exec_kernel_launch_common(RtState *st, char **toks, int ntoks, int arg_off, int max_args,
                                         bool in_batch, const uint64_t *reg_h, int cur_op, bool sync_after,
                                         uint32_t *out_eflag, bool *out_mutated_ext,
                                         char *errcode, char *errbuf, size_t errsz) {
    W7TokBuf ktb;
    W7KernLaunchReq kr;
    int64_t pr = w7_pack_toks(&ktb, toks, ntoks)
                     ? w7rt_parse_kernel_launch(ktb.ptr, (int64_t)ktb.len, (const uint8_t *)ktb.meta,
                                                (int64_t)ntoks * 8, (int64_t)ntoks, (int64_t)arg_off, (int64_t)max_args,
                                                (uint8_t *)&kr, (int64_t)sizeof(kr))
                     : -1;
    w7_tokbuf_free(&ktb);
    if (pr != 1) return rt_op_err(errcode, errbuf, errsz, "ERR_PARSE", "bad KERNEL_LAUNCH args");
    /* Zeroed so a kernel can never observe stale stack bytes as arguments. */
    AlienArg kargs[RT_MAX_KERNEL_ARGS];
    int kslots[RT_MAX_KERNEL_ARGS];
    memset(kargs, 0, sizeof(kargs));
    memset(kslots, 0, sizeof(kslots));
    bool writes_ext = false;
    int base = arg_off + 9;
    for (int a = 0; a < (int)kr.nargs; ++a) {
        const char *aspec = toks[base + a];
        if (!parse_kernel_arg(st, aspec, in_batch, reg_h, cur_op, &kargs[a], &kslots[a], errcode, errbuf, errsz)) return false;
        if (in_batch && aspec[0] == 'w' && aspec[1] == ':') {
            const char *c2 = strchr(aspec + 2, ':');
            if (c2 && c2[1] == 'h' && c2[2] == ':') writes_ext = true;
        }
    }
    bool submitted = false;
    RtSlot *kptrs[RT_MAX_KERNEL_ARGS];
    rt_kernel_slot_ptrs(st, (int)kr.nargs, kslots, kptrs);
    bool ok = rt_kernel_launch(st, (int)kr.kid, (uint32_t)kr.gx, (uint32_t)kr.gy, (uint32_t)kr.gz,
                               (uint32_t)kr.bx, (uint32_t)kr.by, (uint32_t)kr.bz, (uint32_t)kr.dyn_smem,
                               kr.chk != 0, sync_after, false, (int)kr.nargs, kargs, kptrs,
                               out_eflag, &submitted, errcode, errbuf, errsz);
    if (submitted && writes_ext && out_mutated_ext) *out_mutated_ext = true;
    return ok;
}

static bool rt_batch_has_dups_u64(const uint64_t *vals, uint64_t n) {
    if (n < 2u) return false;
    uint64_t stack_sc[256]; /* 1024 B radix counts + 2*64 u64 ping-pong */
    size_t need = 1024u + (size_t)n * 2u * sizeof(uint64_t);
    uint64_t *sc = stack_sc;
    if (need > sizeof(stack_sc)) {
        sc = (uint64_t *)malloc(need);
        if (!sc) return true; /* fail closed on OOM */
    }
    int64_t r = w7rt_batch_check_dups_u64((const uint8_t *)vals, (int64_t)(n * 8u), (int64_t)n,
                                          (uint8_t *)sc, (int64_t)need);
    if (sc != stack_sc) free(sc);
    return r != 0;
}

static int rt_batch_parse_u64_hdr(const char *line, int kind, uint64_t stack_buf[64],
                                  uint64_t **heap_slot, size_t *heap_cap, uint64_t **out_ptr, uint64_t *out_cnt) {
    uint64_t n = 0;
    size_t llen = strlen(line);
    int64_t r = w7rt_batch_parse_hdr_line((const uint8_t *)line, (int64_t)llen, (int64_t)kind,
                                          (uint8_t *)stack_buf, 64 * 8, 64, (uint8_t *)&n, 8);
    if (r == -2) {
        if (n > *heap_cap) {
            uint64_t *nb = (uint64_t *)realloc(*heap_slot, (size_t)n * sizeof(uint64_t));
            if (!nb) return -10;
            *heap_slot = nb;
            *heap_cap = (size_t)n;
        }
        *out_ptr = *heap_slot;
        r = w7rt_batch_parse_hdr_line((const uint8_t *)line, (int64_t)llen, (int64_t)kind,
                                      (uint8_t *)(*out_ptr), (int64_t)(n * 8u), (int64_t)n, (uint8_t *)&n, 8);
    } else if (n > 0) {
        *out_ptr = stack_buf;
    }
    *out_cnt = n;
    return (int)r;
}

RT_NOINLINE static void handle_batch_run_buf(RtState *st, int fd, uint64_t req_id,
                                 char *raw, size_t raw_len, bool free_raw, bool allow_semi) {
    size_t eff_len = allow_semi ? strlen(raw) : raw_len;
    uint32_t stack_lo[512];
    int max_lo = (eff_len <= 1024u) ? 512 : (MAX_BATCH_OPS + 8);
    uint32_t *line_offs = (max_lo <= 512) ? stack_lo : (uint32_t *)malloc((size_t)max_lo * sizeof(uint32_t));
    if (!line_offs) {
        if (free_raw) free(raw);
        send_err(fd, req_id, 0, "ERR_OOM", "OOM allocating batch line table");
        return;
    }
    int64_t nl_r = w7rt_batch_split_lines((uint8_t *)raw, (int64_t)eff_len, allow_semi ? 1 : 0,
                                          (uint8_t *)line_offs, (int64_t)max_lo * 4, (int64_t)max_lo);
    if (nl_r == -2) {
        if (line_offs != stack_lo) free(line_offs);
        if (free_raw) free(raw);
        send_err(fd, req_id, 0, "ERR_PARSE", "NUL and CR are not allowed in batch blobs");
        return;
    }
    if (nl_r < 3) {
        if (line_offs != stack_lo) free(line_offs);
        if (free_raw) free(raw);
        send_err(fd, req_id, 0, "ERR_PARSE", "batch blob too short");
        return;
    }
    int nlines = (int)nl_r;

    char *stack_lines[128];
    char **lines = stack_lines;
    RtBatchScratch *bs = rt_batch_ensure_scratch(st);
    if (!bs) {
        if (line_offs != stack_lo) free(line_offs);
        if (free_raw) free(raw);
        send_err(fd, req_id, 0, "ERR_OOM", "OOM allocating batch parse buffers");
        return;
    }
    if (nlines > 128) {
        if (!rt_batch_ensure_lines(bs, (size_t)nlines)) {
            if (line_offs != stack_lo) free(line_offs);
            if (free_raw) free(raw);
            send_err(fd, req_id, 0, "ERR_OOM", "OOM allocating batch line table");
            return;
        }
        lines = bs->lines;
    }
    for (int i = 0; i < nlines; ++i) lines[i] = raw + line_offs[i];
    if (line_offs != stack_lo) free(line_offs);

    uint64_t stack_donate[64];
    uint64_t stack_out_regs[64];
    bool stack_reg_is_out[64];
    int stack_last_use[64];
    int stack_op_ntoks[64];
    int stack_expire_head[64];
    int stack_expire_next[64];
    uint64_t stack_reg_h[64];
    char stack_out_buf[1024];

    uint64_t *donate_h = NULL;
    uint64_t *out_regs = NULL;
    bool *reg_is_out = NULL;
    int *last_use = NULL;
    char *(*op_toks)[64] = NULL;
    int *op_ntoks = NULL;
    int *expire_head = NULL;
    int *expire_next = NULL;
    uint64_t *reg_h = NULL;
    char *out_buf = NULL;
    uint64_t k = 0;

    /* Line 0: DONATE <nd> [h...] */
    uint64_t nd = 0;
    int hr0 = rt_batch_parse_u64_hdr(lines[0], 0, stack_donate, &bs->donate_h, &bs->donate_cap, &donate_h, &nd);
    if (hr0 == -10) { send_err(fd, req_id, 0, "ERR_OOM", "OOM allocating donate_h"); goto cleanup; }
    if (hr0 != 1 && hr0 != -3) { send_err(fd, req_id, 0, "ERR_PARSE", "malformed DONATE line"); goto cleanup; }
    uint64_t first_stale = nd;
    for (uint64_t i = 0; i < nd; ++i) {
        if (!rt_lookup_any(st, donate_h[i])) { first_stale = i; break; }
    }
    if (rt_batch_has_dups_u64(donate_h, first_stale)) { send_err(fd, req_id, 0, "ERR_INVALID_ARG", "duplicate donate handle"); goto cleanup; }
    if (first_stale < nd || hr0 == -3) { send_err(fd, req_id, 0, "ERR_STALE_HANDLE", "invalid donate handle"); goto cleanup; }

    /* Line 1: OUTPUTS <no> [r...] */
    uint64_t no = 0;
    int hr1 = rt_batch_parse_u64_hdr(lines[1], 1, stack_out_regs, &bs->out_regs, &bs->out_regs_cap, &out_regs, &no);
    if (hr1 == -10) { send_err(fd, req_id, 0, "ERR_OOM", "OOM allocating out_regs"); goto cleanup; }
    if (hr1 != 1 && hr1 != -3) { send_err(fd, req_id, 0, "ERR_PARSE", "malformed OUTPUTS line"); goto cleanup; }
    if (rt_batch_has_dups_u64(out_regs, no)) { send_err(fd, req_id, 0, "ERR_INVALID_ARG", "duplicate output reg index"); goto cleanup; }
    if (hr1 == -3) { send_err(fd, req_id, 0, "ERR_PARSE", "bad output reg index"); goto cleanup; }

    /* Line 2: NOPS <k> */
    if (w7rt_batch_parse_hdr_line((const uint8_t *)lines[2], (int64_t)strlen(lines[2]), 2,
                                  (uint8_t *)stack_donate, 0, 0, (uint8_t *)&k, 8) != 1 ||
        (uint64_t)(nlines - 3) != k) {
        send_err(fd, req_id, 0, "ERR_PARSE", "malformed NOPS line or op count mismatch");
        goto cleanup;
    }

    size_t k_alloc = k > 0 ? (size_t)k : 1u;
    if (!rt_batch_ensure_op_toks(bs, k_alloc)) {
        send_err(fd, req_id, 0, "ERR_OOM", "OOM allocating batch op_toks");
        goto cleanup;
    }
    op_toks = bs->op_toks;

    if (k_alloc <= 64u) {
        reg_is_out = stack_reg_is_out;
        last_use = stack_last_use;
        op_ntoks = stack_op_ntoks;
        expire_head = stack_expire_head;
        expire_next = stack_expire_next;
        reg_h = stack_reg_h;
    } else {
        if (!rt_batch_ensure_ops(bs, k_alloc)) {
            send_err(fd, req_id, 0, "ERR_OOM", "OOM allocating batch tables");
            goto cleanup;
        }
        reg_is_out = bs->reg_is_out;
        last_use = bs->last_use;
        op_ntoks = bs->op_ntoks;
        expire_head = bs->expire_head;
        expire_next = bs->expire_next;
        reg_h = bs->reg_h;
    }
    memset(reg_is_out, 0, k_alloc * sizeof(bool));
    memset(reg_h, 0, k_alloc * sizeof(uint64_t));

    size_t out_cap = (size_t)no * 22u + 16u;
    if (out_cap <= sizeof(stack_out_buf)) {
        out_buf = stack_out_buf;
    } else {
        if (out_cap > bs->out_buf_cap) {
            char *nb = (char *)realloc(bs->out_buf, out_cap);
            if (!nb) {
                send_err(fd, req_id, 0, "ERR_OOM", "OOM allocating batch out_buf");
                goto cleanup;
            }
            bs->out_buf = nb;
            bs->out_buf_cap = out_cap;
        }
        out_buf = bs->out_buf;
    }

    if (w7rt_batch_init_out_regs((int64_t)k, (const uint8_t *)(out_regs ? out_regs : stack_out_regs),
                                 (int64_t)(no * 8u), (int64_t)no,
                                 (uint8_t *)reg_is_out, (int64_t)k_alloc,
                                 (uint8_t *)last_use, (int64_t)(k_alloc * 4u)) != 1) {
        send_err(fd, req_id, 0, "ERR_INVALID_ARG", "output reg out of range");
        goto cleanup;
    }

    /* Prevalidate all ops & compute last_use before running op 0 */
    for (uint64_t i = 0; i < k; ++i) {
        op_ntoks[i] = split_ws(lines[3 + i], op_toks[i], 64);
        if (op_ntoks[i] < 1) {
            send_err(fd, req_id, (int)i, "ERR_PARSE", "empty op line");
            goto cleanup;
        }
        W7TokBuf otb;
        if (!w7_pack_toks(&otb, op_toks[i], op_ntoks[i])) {
            send_err(fd, req_id, (int)i, "ERR_OOM", "OOM packing batch op tokens");
            goto cleanup;
        }
        uint64_t ext_h[64];
        uint64_t op_fl = 0;
        int64_t nh = w7rt_batch_scan_op_refs(otb.ptr, (int64_t)otb.len, (const uint8_t *)otb.meta,
                                             (int64_t)op_ntoks[i] * 8, (int64_t)op_ntoks[i], (int64_t)i,
                                             is_compute_verb(op_toks[i][0]) ? 1 : 0,
                                             (uint8_t *)last_use, (int64_t)k_alloc * 4,
                                             (uint8_t *)ext_h, (int64_t)sizeof(ext_h),
                                             (uint8_t *)&op_fl, 8);
        w7_tokbuf_free(&otb);
        if (nh == -2) { send_err(fd, req_id, (int)i, "BATCH_FORBIDDEN", "top-level verb forbidden inside BATCH_RUN"); goto cleanup; }
        if (nh == -3) { send_err(fd, req_id, (int)i, "ERR_PARSE", "unknown batch op verb"); goto cleanup; }
        if (nh == -1) { send_err(fd, req_id, (int)i, "ERR_STALE_HANDLE", "invalid handle in batch op"); goto cleanup; }
        int64_t check_n = (nh >= 0) ? nh : (int64_t)(op_fl >> 8);
        bool allow_mmap = (op_fl & 1u) != 0u;
        for (int64_t hi = 0; hi < check_n; ++hi) {
            RtSlot *hs = rt_lookup_handle(st, ext_h[hi]);
            if (!hs) { send_err(fd, req_id, (int)i, "ERR_STALE_HANDLE", "invalid handle in batch op"); goto cleanup; }
            if (hs->is_mmap && !allow_mmap) { send_err(fd, req_id, (int)i, "ERR_INVALID_ARG", RT_MMAP_OP_ERR); goto cleanup; }
        }
        if (nh == -4) { send_err(fd, req_id, (int)i, "ERR_INVALID_ARG", "invalid reg ref in batch op"); goto cleanup; }
        if (nh < 0) { send_err(fd, req_id, (int)i, "ERR_STALE_HANDLE", "invalid handle in batch op"); goto cleanup; }
    }

    /* Bucket each non-output register by its final consumer (O(k)) and compute peak live registers. */
    int64_t peak_live = w7rt_batch_build_expiry((int64_t)k, (const uint8_t *)reg_is_out, (int64_t)k_alloc,
                                                (const uint8_t *)last_use, (int64_t)k_alloc * 4,
                                                (uint8_t *)expire_head, (int64_t)k_alloc * 4,
                                                (uint8_t *)expire_next, (int64_t)k_alloc * 4);
    /* Large batches: refuse up front if peak live registers exceed free slot capacity. */
    if (k > 8192) {
        int free_slots = RT_MAX_SLOTS - 1 - st->active_handles;
        if (peak_live > (int64_t)free_slots) {
            char msg[160];
            snprintf(msg, sizeof(msg), "batch needs up to %d live registers but only %d slots are free", (int)peak_live, free_slots);
            send_err(fd, req_id, 0, "ERR_OOM", msg);
            goto cleanup;
        }
    }

    /* Execute ops 0..k-1 */
    char errcode[64];
    char errbuf[256];
    bool mutated_external = false;
    int failed_at = 0;
    bool did_commit_sync = false;

    bool use_cuda_events = false;
    if (st->is_cuda && st->cu.loaded && !rt_cuda_any_capturing(st) && st->cu.has_batch_events && st->cu.cuEventRecord) {
        if (st->cu.cuEventRecord(st->cu.ev_start, st->cu.stream) == CUDA_SUCCESS) {
            use_cuda_events = true;
        }
    }

    for (uint64_t i = 0; i < k; ++i) {
        const char *v = op_toks[i][0];
        failed_at = (int)i;
        uint64_t out_h = 0;
        bool step_ok = false;
        errcode[0] = '\0';
        errbuf[0] = '\0';

        if (v[0] == 'F' && strcmp(v, "FAIL_TEST") == 0) {
            int64_t after = 0;
            if (op_ntoks[i] != 2 || !rt_parse_i64(op_toks[i][1], &after)) {
                strcpy(errcode, "ERR_PARSE");
                strcpy(errbuf, "bad FAIL_TEST args");
            } else {
                mutated_external = mutated_external || after != 0;
                strcpy(errcode, "ERR_INTERNAL");
                strcpy(errbuf, mutated_external ? "post-overwrite batch failure" : "pre-overwrite fail_test");
            }
            goto batch_failed;
        }

        if (v[0] == 'K' && strcmp(v, "KERNEL_LAUNCH") == 0) {
            uint32_t eflag = 0;
            step_ok = rt_exec_kernel_launch_common(st, op_toks[i], op_ntoks[i], 1, 48, true, reg_h, (int)i, false,
                                                   &eflag, &mutated_external, errcode, errbuf, sizeof(errbuf));
            if (step_ok && (reg_is_out[i] || last_use[i] != (int)i)) {
                int eslot = rt_alloc_slot(st, DT_U32, 1, &out_h, errbuf, sizeof(errbuf));
                if (eslot < 0) {
                    strcpy(errcode, "ERR_OOM");
                    step_ok = false;
                } else if (st->is_cuda) {
                    if (st->cu.cuMemsetD32Async(st->slots[eslot].dev_ptr, eflag, 1, st->cu.stream) != CUDA_SUCCESS) {
                        rt_free_slot_idx(st, eslot);
                        out_h = 0;
                        strcpy(errcode, "ERR_CUDA");
                        snprintf(errbuf, sizeof(errbuf), "storing CUDA eflag failed");
                        step_ok = false;
                    }
                } else {
                    *(uint32_t *)st->slots[eslot].host_ptr = eflag;
                }
            }
        } else {
            if (v[0] == 'C' && strcmp(v, "CUDA_COPY_STRIDED_INTO_F32") == 0 && op_ntoks[i] >= 3 &&
                op_toks[i][2][0] == 'h' && op_toks[i][2][1] == ':') {
                mutated_external = true;
            }
            step_ok = exec_compute_op(st, op_toks[i], op_ntoks[i], true, reg_h, (int)i,
                                      &out_h, errcode, errbuf, sizeof(errbuf));
            /* CR3-W1: TOPK_F32 writes its indices into an existing tensor; once it stored into a
             * caller handle (not a batch register) a later failure must poison the session. */
            if (step_ok && v[0] == 'T' && strcmp(v, "TOPK_F32") == 0 && rt_batch_topk_wrote_ext(op_toks[i], op_ntoks[i]))
                mutated_external = true;
        }

        if (!step_ok) goto batch_failed;
        reg_h[i] = out_h;
        if (st->poisoned) goto batch_failed;

        for (int j = expire_head[i]; j >= 0; j = expire_next[j]) {
            if (reg_h[j]) {
                rt_free_slot_idx(st, rt_handle_slot(reg_h[j]));
                reg_h[j] = 0;
            }
        }
        if (st->poisoned) goto batch_failed;
    }

    /* Synchronize CUDA stream ONCE at batch commit and record batch elapsed ms (skipped during graph capture) */
    if (st->is_cuda && st->cu.loaded && !st->cu.is_capturing) {
        CUresult er = CUDA_SUCCESS;
        if (use_cuda_events) {
            er = st->cu.cuEventRecord(st->cu.ev_stop, st->cu.stream);
        }
        did_commit_sync = true;
        if (rt_cuda_sync(st) != CUDA_SUCCESS) {
            failed_at = (int)k;
            strcpy(errcode, "ERR_CUDA");
            strcpy(errbuf, "CUDA batch commit sync failed");
            goto batch_failed;
        }
        if (use_cuda_events && er == CUDA_SUCCESS && st->cu.cuEventElapsedTime) {
            float ms = 0.0f;
            if (st->cu.cuEventElapsedTime(&ms, st->cu.ev_start, st->cu.ev_stop) == CUDA_SUCCESS) {
                st->last_batch_ms = (double)ms;
            }
        }
    }

    /* Invalidate all donated handles (bumps gen++) */
    for (uint64_t d = 0; d < nd; ++d) {
        rt_free_slot_idx(st, rt_handle_slot(donate_h[d]));
    }
    /* A pool-full donate free synchronizes the stream; if that poisoned the
     * session, release the outputs and report it instead of handing back
     * handles the client can no longer use. */
    if (st->poisoned) {
        failed_at = (int)k;
        strcpy(errcode, "ERR_SESSION_POISONED");
        strcpy(errbuf, "cuStreamSynchronize failed freeing donated handles");
        goto batch_failed;
    }

    /* Set owner_epoch = st->epoch_depth on outputs and format response without post-commit allocation */
    if (no == 1u) {
        uint64_t oh = reg_h[out_regs[0]];
        RtSlot *os = rt_lookup_handle(st, oh);
        if (os) os->epoch = st->epoch_depth;
        send_ok_u64(fd, req_id, oh);
        goto cleanup;
    }
    for (uint64_t i = 0; i < no; ++i) {
        uint64_t oh = reg_h[out_regs[i]];
        RtSlot *os = rt_lookup_handle(st, oh);
        if (os) os->epoch = st->epoch_depth;
        out_regs[i] = oh;
    }
    (void)w7rt_fmt_u64_list((uint8_t *)out_buf, (int64_t)out_cap,
                            (const uint8_t *)(out_regs ? out_regs : stack_out_regs),
                            (int64_t)(no * 8u), (int64_t)no);

    send_ok(fd, req_id, out_buf);
    goto cleanup;

batch_failed:
    if (st->is_cuda && !did_commit_sync && !st->poisoned && !rt_cuda_any_capturing(st)) (void)rt_cuda_sync(st);
    for (uint64_t j = 0; j < k; ++j) {
        if (reg_h[j]) rt_free_slot_idx(st, rt_handle_slot(reg_h[j]));
    }
    /* Mid-capture, kernel writes to external handles were only recorded, never executed, and
     * send_err aborts the capture: that is not a mutation that requires poisoning. */
    if ((mutated_external && !rt_cuda_any_capturing(st)) || st->poisoned) {
        st->poisoned = true;
        send_err(fd, req_id, failed_at, "ERR_SESSION_POISONED",
                 errbuf[0] ? errbuf : "post-mutation batch failure");
    } else {
        send_err(fd, req_id, failed_at, errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
    }

cleanup:
    if (free_raw) free(raw);
    /* A one-off large (or malformed) batch must not pin tens of MiB for the session. */
    if (bs->op_toks_cap > RT_BATCH_CACHED_OPS ||
        bs->lines_cap > RT_BATCH_CACHED_LINES) rt_batch_scratch_free(st);
}

static void handle_batch_run(RtState *st, int fd, uint64_t req_id, uint64_t blob_id) {
    RtBlob *b = rt_blob_find(st, blob_id);
    if (!b) {
        send_err(fd, req_id, 0, "ERR_INVALID_ARG", "unknown batch blob_id");
        return;
    }
    uint8_t *raw = NULL;
    size_t raw_len = 0;
    bool ok = rt_read_file_all(st->dir_fd, b->name, &raw, &raw_len);
    rt_blob_unlink(st, b);
    if (!ok) {
        send_err(fd, req_id, 0, "ERR_IO", "failed to read batch blob");
        return;
    }
    handle_batch_run_buf(st, fd, req_id, (char *)raw, raw_len, true, false);
}

static inline int rt_hex_nibble(char c) {
    return (int)w7rt_hex_nibble((int64_t)(unsigned char)c);
}

#include "rt_plan.h"

_Static_assert(sizeof(RtPlanRef) == 16 && offsetof(RtPlanRef, kind) == 0 &&
               offsetof(RtPlanRef, idx) == 4 && offsetof(RtPlanRef, handle) == 8, "RtPlanRef layout");
_Static_assert(RT_OPTIM_N_ALL == 3u && RT_PLAN_ADAMW_MULTI_MAX_K == 512, "Optim/Multi constants");

_Static_assert(sizeof(RtAdamwSpan) == 24 && offsetof(RtAdamwSpan, base) == 0 &&
               offsetof(RtAdamwSpan, end) == 8 && offsetof(RtAdamwSpan, is_write) == 16, "RtAdamwSpan layout");
_Static_assert(REF_NONE == 0 && REF_REG == 1 && REF_INPUT == 2 && REF_HANDLE == 3, "RtRefKind enums");
_Static_assert(POP_FILL == 1 && POP_CAST == 6 && POP_COPY_STRIDED == 7 && POP_GEMM == 9 && POP_BMM == 10 &&
               POP_BMM_EX == 11 && POP_REDUCE_AXIS == 12 && POP_EMBEDDING_BAG == 15 && POP_EMBEDDING_BAG_BWD == 16 &&
               POP_ROWWISE_ADAGRAD_STATE == 17 && POP_ROWWISE_ADAGRAD_PARAM == 18 && POP_TBE_FWD == 26 &&
               POP_TBE_BWD_ADAGRAD == 27 && POP_KERNEL_LAUNCH == 36 && POP_ALLOC == 40 && POP_LT_GEMM == 43 &&
               POP_ADAMW_MULTI == 50 && POP_ADAMW_AMP_MULTI == 51 && POP_GRAD_NORM_MULTI == 52 && POP_VIEW == 53 &&
               POP_EMB_BAG_MULTI == 54 && POP_EMB_BAG_BWD_MULTI == 55 && POP_RWAD_MULTI == 56, "RtPlanOpKind enums");

/* --- Multi-tensor GRAD_NORM / EMB_BAG / ROWWISE_ADAGRAD, VIEW, and PLAN_PROFILE --- */
static bool rt_plan_multi_stage_desc(RtState *st, const RtPlanOp *op, struct RtPlanAdamwMulti *am,
                                     uint64_t **desc_io, size_t db, size_t tot, uint64_t bo, uint64_t po,
                                     uint64_t ch, uint32_t nb, CUdeviceptr *base_out, uint64_t *blk_out,
                                     uint64_t *part_out, uint64_t *ch_out, uint32_t *nb_out, bool *dry_out,
                                     char *ec, char *eb, size_t esz) {
    uint64_t *desc = *desc_io; *desc_io = NULL; *dry_out = false;
    if (st->plan_warmup_dry) {
        bool fresh = false, ok = op->dscratch && rt_cuda_scratch_ensure(st, op->dscratch, tot, &fresh, ec, eb, esz);
        free(desc); if (!ok) return false;
        am->desc_uploaded = false; am->desc_pending_flush = false; *dry_out = true; return true;
    }
    if (st->cu.is_capturing) {
        if (!op->dscratch || !op->dscratch->ptr || op->dscratch->bytes < tot) {
            free(desc); rt_cgraph_mark_failed(st); return rt_op_errf(ec, eb, esz, "ERR_CAPTURE", "multi-op scratch too small");
        }
        free(am->host_desc); am->host_desc = desc; am->host_desc_bytes = db; am->blk_off = bo; am->part_off = po;
        am->chunk = ch; am->n_blocks = nb; am->desc_uploaded = false; am->desc_pending_flush = true;
        *base_out = op->dscratch->ptr; *blk_out = bo; *part_out = po; *ch_out = ch; *nb_out = nb; return true;
    }
    bool same = am->eager_uploaded && am->eager_dscratch.ptr && am->eager_host_desc &&
                am->eager_host_desc_bytes == db && am->eager_chunk == ch && am->eager_n_blocks == nb &&
                (!desc || memcmp(am->eager_host_desc, desc, db) == 0); /* NULL desc: the caller proved an O(K) hit */
    if (!same) {
        bool fresh = false;
        am->eager_uploaded = false; am->eager_host_desc_bytes = 0;
        if (!desc || !rt_cuda_scratch_ensure(st, &am->eager_dscratch, tot, &fresh, ec, eb, esz) || rt_cuda_sync(st) ||
            st->cu.cuMemcpyHtoD_v2(am->eager_dscratch.ptr, desc, db) != CUDA_SUCCESS) {
            free(desc); return rt_op_errf(ec, eb, esz, "ERR_CUDA", "multi-op desc upload failed");
        }
        free(am->eager_host_desc); am->eager_host_desc = desc; am->eager_host_desc_bytes = db; am->eager_blk_off = bo;
        am->eager_part_off = po; am->eager_chunk = ch; am->eager_n_blocks = nb; am->eager_uploaded = true;
    } else free(desc);
    *base_out = am->eager_dscratch.ptr; *blk_out = am->eager_blk_off; *part_out = am->eager_part_off;
    *ch_out = am->eager_chunk; *nb_out = am->eager_n_blocks; return true;
}
static bool rt_plan_multi_prep_cuda(RtState *st, const RtPlanOp *op, struct RtPlanAdamwMulti *am, int oslot,
                                    uint64_t *out_h, uint64_t **desc_io, size_t db, size_t tot, uint64_t bo,
                                    uint64_t po, uint64_t ch, uint32_t nb, CUdeviceptr *base, uint64_t *ubo,
                                    uint64_t *upo, uint64_t *uch, uint32_t *unb, bool *dry, char *ec, char *eb, size_t esz) {
    if (st->cu.cuMemsetD32Async(st->slots[oslot].dev_ptr, 0u, 1u, st->cu.stream) != CUDA_SUCCESS) {
        free(*desc_io); *desc_io = NULL; rt_free_slot_idx(st, oslot); *out_h = 0;
        return rt_op_errf(ec, eb, esz, "ERR_CUDA", "multi-op status zero failed");
    }
    if (!rt_plan_multi_stage_desc(st, op, am, desc_io, db, tot, bo, po, ch, nb, base, ubo, upo, uch, unb, dry, ec, eb, esz)) {
        rt_free_slot_idx(st, oslot); *out_h = 0; return false;
    }
    return true;
}
static bool rt_plan_multi_alloc_parse(RtState *st, int kind, int k, int ref_mult, int dim_mult,
                                      char **toks, int ntoks, int n_inputs, int cur_op, int *last_use,
                                      RtPlanOp *op, RtPlanOpKind op_kind, bool *has_in_out,
                                      struct RtPlanAdamwMulti **am_out, char *eb, size_t esz) {
    struct RtPlanAdamwMulti *am = (struct RtPlanAdamwMulti *)calloc(1, sizeof(*am));
    RtPlanRef *refs = (RtPlanRef *)calloc((size_t)k * (size_t)ref_mult, sizeof(RtPlanRef));
    int64_t *dims = dim_mult ? (int64_t *)calloc((size_t)k * (size_t)dim_mult, sizeof(int64_t)) : NULL;
    if (!am || !refs || (dim_mult && !dims)) { free(am); free(refs); free(dims); snprintf(eb, esz, "multi-op OOM"); return false; }
    W7TokBuf tb;
    int64_t hr = w7_pack_toks(&tb, toks, ntoks)
                     ? w7rt_plan_parse_multi_tables((int64_t)kind, (int64_t)k, tb.ptr, (int64_t)tb.len,
                                                    (const uint8_t *)tb.meta, (int64_t)ntoks * 8, (int64_t)ntoks,
                                                    (int64_t)n_inputs, (int64_t)cur_op,
                                                    (uint8_t *)last_use, (int64_t)(cur_op > 0 ? cur_op : 1) * 4,
                                                    (uint8_t *)refs, (int64_t)((size_t)k * (size_t)ref_mult * sizeof(RtPlanRef)),
                                                    (uint8_t *)(dims ? (void *)dims : (void *)refs),
                                                    dim_mult ? (int64_t)((size_t)k * (size_t)dim_mult * sizeof(int64_t)) : 0)
                     : -1;
    w7_tokbuf_free(&tb);
    if (hr < 0) { free(am); free(refs); free(dims); snprintf(eb, esz, "bad multi-op table"); return false; }
    if (st->is_cuda && !(op->dscratch = (RtCudaScratch *)calloc(1, sizeof(RtCudaScratch)))) {
        free(am); free(refs); free(dims); snprintf(eb, esz, "multi-op scratch OOM"); return false;
    }
    am->k = k; am->nrefs = k * ref_mult; am->refs = refs; am->dims = dims;
    op->kind = op_kind; op->adamw_multi = am;
    if (has_in_out && hr != 0) *has_in_out = true;
    *am_out = am;
    return true;
}

static bool rt_plan_parse_grad_norm_multi(RtState *st, char **toks, int ntoks, int n_inputs, int cur_op,
                                          int *last_use, RtPlanOp *op, bool *has_in_ref_out, char *eb, size_t esz) {
    RtPlanRef sr = {0}; double mn = 0.0; uint64_t fl = 0; int k = 0;
    if (ntoks < 6 || !rt_plan_parse_ref(toks[1], n_inputs, cur_op, last_use, &sr, eb, esz) ||
        !rt_optim_parse_f64(toks[2], &mn) || !rt_parse_u64(toks[3], &fl) || !rt_parse_int(toks[4], &k) ||
        k < 1 || k > RT_PLAN_ADAMW_MULTI_MAX_K || ntoks != 5 + k || (fl & ~RT_OPTIM_N_ALL) || !(mn >= 0.0) || !isfinite((float)mn))
        return (eb[0] ? 0 : snprintf(eb, esz, "bad plan GRAD_NORM_MULTI args")), false;
    if (sr.kind == REF_INPUT || (st->is_cuda && sr.kind != REF_HANDLE))
        return snprintf(eb, esz, "plan GRAD_NORM_MULTI state must be h:"), false;
    struct RtPlanAdamwMulti *am = NULL;
    if (!rt_plan_multi_alloc_parse(st, 1, k, 1, 0, toks, ntoks, n_inputs, cur_op, last_use, op, POP_GRAD_NORM_MULTI, has_in_ref_out, &am, eb, esz)) return false;
    am->state_ref = sr; am->max_norm = mn; am->flags = (uint32_t)fl; am->is_gnorm = true;
    return true;
}
static bool rt_plan_exec_grad_norm_multi(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                                         RtSlot *const *in_slots, uint64_t *out_h, bool *mutated_ext,
                                         char *ec, char *eb, size_t esz) {
    struct RtPlanAdamwMulti *am = op->adamw_multi;
    if (!am) return rt_op_errf(ec, eb, esz, "ERR_INTERNAL", "missing GRAD_NORM_MULTI config");
    if (st->is_cuda && st->cu.is_capturing && !st->plan_own_capture) return rt_op_errf(ec, eb, esz, "ERR_CAPTURE", "requires plan capture");
    RtSlot *state = rt_plan_resolve_state(st, &am->state_ref, reg_h, in_slots);
    if (!state) return rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale state");
    uint64_t sh = am->state_ref.kind == REF_HANDLE ? am->state_ref.handle : 0; RtOptimStateReg *reg = NULL;
    if (st->is_cuda) { if (!sh || !rt_optim_state_by_handle(st, sh, &reg, ec, eb, esz)) return false; }
    else if (state->is_cuda || state->dtype != DT_F32 || state->numel < RT_OPTIM_STATE_LANES || !state->host_ptr ||
             state->is_readonly || state->is_mmap)
        return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "CPU state must be writable f32[64]");
    RtSlot *gs[RT_PLAN_ADAMW_MULTI_MAX_K];
    uint64_t ginfo[RT_PLAN_ADAMW_MULTI_MAX_K * 4];
    uint64_t sb = st->is_cuda ? (uint64_t)state->dev_ptr : (uint64_t)(uintptr_t)state->host_ptr, se = sb + (uint64_t)state->nbytes;
    for (int t = 0; t < am->k; ++t) {
        gs[t] = rt_plan_resolve_slot(st, &am->refs[t], reg_h, in_slots);
        if (!gs[t]) return rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale grad");
        ginfo[t * 4 + 0] = gs[t]->is_cuda ? 1u : 0u;
        ginfo[t * 4 + 1] = (uint64_t)gs[t]->dtype;
        ginfo[t * 4 + 2] = (uint64_t)gs[t]->nbytes;
        ginfo[t * 4 + 3] = st->is_cuda ? (uint64_t)gs[t]->dev_ptr : (uint64_t)(uintptr_t)gs[t]->host_ptr;
    }
    int64_t gdt_r = w7rt_gnorm_validate_grads((int64_t)am->k, st->is_cuda ? 1 : 0, (int64_t)sb, (int64_t)se,
                                              (const uint8_t *)ginfo, (int64_t)((size_t)am->k * 32u));
    if (gdt_r < 0) return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "invalid/mixed/aliased grad");
    RtDtype gdt = (RtDtype)gdt_r;
    int oslot = rt_alloc_slot_ex(st, DT_U32, 1, false, out_h, eb, esz);
    if (oslot < 0) { strcpy(ec, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM"); return false; }
    if (!st->is_cuda) {
        *(uint32_t *)st->slots[oslot].host_ptr = 0u;
        int64_t ok = 1;
        int mode = (am->flags & RT_OPTIM_N_USE_SCALER ? 2 : 0) | (am->flags & RT_OPTIM_N_NO_FINALIZE ? 8 : 0);
        if (mutated_ext && rt_plan_op_mutates_ext(op)) *mutated_ext = true;
        for (int t = 0; ok == 1 && t <= am->k; ++t) { /* per-tensor f64 sum of squares into the state, then finalize */
            const RtSlot *g = t < am->k ? gs[t] : NULL;
            ok = pml_gnorm_cpu(state->host_ptr, 256, g ? g->host_ptr : NULL, g ? (W6I)g->nbytes : 0, g ? g->numel : 0,
                               (g ? gdt == DT_BF16 : 4) | mode, am->max_norm);
        }
        if (ok == 1) return true;
        rt_free_slot_idx(st, oslot); *out_h = 0;
        return rt_op_errf(ec, eb, esz, "ERR_INTERNAL", "GRAD_NORM_MULTI CPU step failed");
    }
    if (!rt_cuda_ensure_optim_mod(st, ec, eb, esz)) { rt_free_slot_idx(st, oslot); *out_h = 0; return false; }
    int64_t gv[2 * RT_PLAN_ADAMW_MULTI_MAX_K], *gp_ = gv + RT_PLAN_ADAMW_MULTI_MAX_K, k8 = (int64_t)am->k * 8;
    W7GnormPlan gp; uint64_t *desc = NULL;
    for (int t = 0; t < am->k; ++t) { gv[t] = gs[t]->numel; gp_[t] = (int64_t)gs[t]->dev_ptr; }
    const uint8_t *gn = (const uint8_t *)gv, *gd = (const uint8_t *)gp_;
    int64_t pr = w7rt_gnorm_multi_plan(am->k, gn, k8, gd, k8, (uint8_t *)&gp, sizeof gp, NULL, 0);
    if (pr == 1 && (desc = (uint64_t *)calloc(gp.words, 8)) != NULL)
        pr = w7rt_gnorm_multi_plan(am->k, gn, k8, gd, k8, (uint8_t *)&gp, sizeof gp, (uint8_t *)desc, (int64_t)gp.poff);
    if (pr != 1 || !desc) {
        const char *c = pr != 1 ? (desc ? "ERR_INTERNAL" : "ERR_INVALID_ARG") : "ERR_OOM";
        const char *m = pr == 1 ? "desc OOM" : pr == -2 ? "tensor too large" : desc ? "desc fill" : "grid overflow";
        free(desc); rt_free_slot_idx(st, oslot); *out_h = 0;
        return rt_op_errf(ec, eb, esz, c, "GRAD_NORM_MULTI %s", m);
    }
    CUdeviceptr base = 0; uint64_t ubo = 0, upo = 0, uch = 0; uint32_t unb = 0; bool dry = false;
    if (!rt_plan_multi_prep_cuda(st, op, am, oslot, out_h, &desc, gp.poff, gp.poff + gp.nblk * 8u, gp.boff, gp.poff,
                                 gp.chunk, (uint32_t)gp.nblk, &base, &ubo, &upo, &uch, &unb, &dry, ec, eb, esz))
        return false;
    if (dry) return true;
    RtOptimCtx *cx = (RtOptimCtx *)st->cu.optim_ctx;
    CUdeviceptr pblk = base + (CUdeviceptr)ubo, ptens = base + 64u, pst = state->dev_ptr, ppart = base + (CUdeviceptr)upo;
    uint32_t gw = 1u, fl = am->flags; float mn_f = (float)am->max_norm;
    void *params[9] = { &pblk, &ptens, &uch, &pst, &unb, &gw, &mn_f, &fl, &ppart };
    if (st->cu.cuLaunchKernel(gdt == DT_BF16 ? cx->fn_gnorm_bf16 : cx->fn_gnorm_f32, unb, 1u, 1u, RT_OPTIM_THREADS, 1u, 1u, 0, st->cu.stream, params, NULL) != CUDA_SUCCESS) {
        rt_free_slot_idx(st, oslot); *out_h = 0; if (st->cu.is_capturing) rt_cgraph_mark_failed(st);
        return rt_op_errf(ec, eb, esz, "ERR_CUDA", "GRAD_NORM_MULTI launch failed");
    }
    st->cuda_launches++; if (reg && !st->cu.is_capturing) { if (am->flags & RT_OPTIM_N_NO_FINALIZE) reg->norm_pending = true; else { reg->norm_pending = false; reg->norm_round++; } }
    if (mutated_ext && rt_plan_op_mutates_ext(op) && !st->cu.is_capturing) { *mutated_ext = true; } return true;
}
static bool rt_plan_exec_view(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                              RtSlot *const *in_slots, uint64_t *out_h, char *ec, char *eb, size_t esz) {
    RtSlot *src = rt_plan_resolve_slot(st, &op->refs[0], reg_h, in_slots);
    if (!src) return rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale VIEW source");
    uint64_t vb[2] = {0, 0};
    if (w7rt_view_validate((int64_t)src->dtype, (int64_t)op->dtype, src->numel,
                           op->dims[0], op->dims[1], (uint8_t *)vb, 16) != 1) {
        return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "bad VIEW dtype or bounds");
    }
    size_t boff = (size_t)vb[0], nb = (size_t)vb[1];
    int slot = st->free_slot_head ? st->free_slot_head : st->last_new_slot + 1;
    if (slot >= RT_MAX_SLOTS) return rt_op_errf(ec, eb, esz, "ERR_OOM", "slot table full");
    RtSlot *s = &st->slots[slot];
    if (st->free_slot_head) st->free_slot_head = s->next_free; else st->last_new_slot = slot;
    uint32_t old_gen = s->gen; memset(s, 0, sizeof(*s));
    s->gen = rt_advance_gen(old_gen == 0 ? st->handle_seed : old_gen);
    s->in_use = true; s->epoch = st->epoch_depth; s->dtype = op->dtype; s->numel = op->dims[1]; s->nbytes = nb;
    s->is_cuda = src->is_cuda; s->is_external = true; s->is_readonly = true; s->is_view = true;
    s->dev_ptr = src->is_cuda ? (nb ? src->dev_ptr + (CUdeviceptr)boff : src->dev_ptr) : 0;
    s->host_ptr = src->is_cuda ? NULL : (src->host_ptr ? (void *)((uint8_t *)src->host_ptr + boff) : NULL);
    s->last_use_epoch = st->comp_epoch ? st->comp_epoch : 1u;
    st->active_handles++; *out_h = rt_make_handle(slot, s->gen); return true;
}
static bool rt_plan_multi_push_span(const RtState *st, const RtSlot *sl, bool is_write, RtAdamwSpan *sp, size_t *ns) {
    if (!sl || sl->nbytes == 0) return true;
    uint64_t b = st->is_cuda ? (uint64_t)sl->dev_ptr : (uint64_t)(uintptr_t)sl->host_ptr;
    if (!b || UINT64_MAX - b < (uint64_t)sl->nbytes) return false;
    sp[(*ns)++] = (RtAdamwSpan){ b, b + (uint64_t)sl->nbytes, is_write };
    return true;
}
static bool rt_plan_multi_spans_ok(RtAdamwSpan *sp, size_t n) {
    if (n < 2u) return true;
    uint32_t stack_sc[768]; /* 1024 B radix counts + 2*256 u32 index ping-pong */
    size_t need = 1024u + n * 2u * sizeof(uint32_t);
    uint32_t *sc = (need <= sizeof(stack_sc)) ? stack_sc : (uint32_t *)malloc(need);
    if (!sc) return false; /* fail closed on OOM */
    int64_t r = w7rt_multi_spans_ok((uint8_t *)sp, (int64_t)(n * sizeof(RtAdamwSpan)), (int64_t)n,
                                    (uint8_t *)sc, (int64_t)need);
    if (sc != stack_sc) free(sc);
    return r == 1;
}

static bool rt_plan_parse_emb_multi(RtState *st, char **toks, int ntoks, int n_inputs, int cur_op,
                                    int *last_use, RtPlanOp *op, bool is_bwd, bool *has_in_ref_out, char *eb, size_t esz) {
    int k = 0;
    if (ntoks < 12 || !rt_parse_int(toks[1], &k) || k < 1 || k > 192 || ntoks != 2 + 10 * k)
        return snprintf(eb, esz, "bad plan EMB_BAG%s_MULTI args", is_bwd ? "_BWD" : ""), false;
    struct RtPlanAdamwMulti *am = NULL;
    return rt_plan_multi_alloc_parse(st, 2, k, 5, 5, toks, ntoks, n_inputs, cur_op, last_use,
                                     op, is_bwd ? POP_EMB_BAG_BWD_MULTI : POP_EMB_BAG_MULTI, has_in_ref_out, &am, eb, esz);
}
static bool rt_plan_exec_emb_multi(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                                   RtSlot *const *in_slots, uint64_t *out_h, bool *mutated_ext, char *ec, char *eb, size_t esz) {
    struct RtPlanAdamwMulti *am = op->adamw_multi; bool is_bwd = (op->kind == POP_EMB_BAG_BWD_MULTI);
    if (!am) return rt_op_errf(ec, eb, esz, "ERR_INTERNAL", "missing EMB_BAG_MULTI config");
    if (st->is_cuda && st->cu.is_capturing && !st->plan_own_capture) return rt_op_errf(ec, eb, esz, "ERR_CAPTURE", "requires plan capture");
    RtPlanEmbMultiDesc *hd = (RtPlanEmbMultiDesc *)calloc((size_t)am->k, sizeof(*hd));
    RtAdamwSpan *spans = (RtAdamwSpan *)malloc((size_t)am->k * 5u * sizeof(RtAdamwSpan));
    if (!hd || !spans) { free(hd); free(spans); return rt_op_errf(ec, eb, esz, "ERR_OOM", "EMB_BAG_MULTI OOM"); }
    size_t ns = 0;
    for (int t = 0; t < am->k; ++t) {
        RtSlot *s0 = rt_plan_resolve_slot(st, &am->refs[t * 5 + 0], reg_h, in_slots), *sv = rt_plan_resolve_slot(st, &am->refs[t * 5 + 1], reg_h, in_slots);
        RtSlot *so = rt_plan_resolve_slot(st, &am->refs[t * 5 + 2], reg_h, in_slots), *su = rt_plan_resolve_slot(st, &am->refs[t * 5 + 4], reg_h, in_slots);
        RtSlot *sw = am->refs[t * 5 + 3].kind == REF_NONE ? NULL : rt_plan_resolve_slot(st, &am->refs[t * 5 + 3], reg_h, in_slots);
        if (!s0 || !sv || !so || (am->refs[t * 5 + 3].kind != REF_NONE && !sw) || !su) { free(hd); free(spans); return rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale EMB_BAG_MULTI handle"); }
        W7EmbTblIn ei1 = {
            is_bwd ? 1 : 0, am->dims[t * 5 + 0], am->dims[t * 5 + 1], am->dims[t * 5 + 2], am->dims[t * 5 + 3], am->dims[t * 5 + 4],
            (int64_t)s0->dtype, (int64_t)sv->dtype, (int64_t)so->dtype, (int64_t)su->dtype, sw ? (int64_t)sw->dtype : 0,
            s0->numel, sv->numel, so->numel, su->numel
        };
        W7EmbTblIn2 ei2 = {
            sw ? sw->numel : 0, sw ? 1 : 0, rt_slot_is_readonly(su) ? 1 : 0,
            (s0->is_cuda == st->is_cuda && sv->is_cuda == st->is_cuda && so->is_cuda == st->is_cuda &&
             su->is_cuda == st->is_cuda && (!sw || sw->is_cuda == st->is_cuda)) ? 1 : 0
        };
        uint64_t eout[2] = {0, 0};
        if (w7rt_emb_multi_validate_table((const uint8_t *)&ei1, (int64_t)sizeof(ei1),
                                          (const uint8_t *)&ei2, (int64_t)sizeof(ei2), (uint8_t *)eout, 16) != 1 ||
            !rt_plan_multi_push_span(st, su, true, spans, &ns) || !rt_plan_multi_push_span(st, s0, false, spans, &ns) ||
            !rt_plan_multi_push_span(st, sv, false, spans, &ns) || !rt_plan_multi_push_span(st, so, false, spans, &ns) ||
            (sw && !rt_plan_multi_push_span(st, sw, false, spans, &ns))) {
            free(hd); free(spans); return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "invalid EMB_BAG_MULTI table %d", t);
        }
        int64_t V = am->dims[t * 5 + 0], D = am->dims[t * 5 + 1], L = (int64_t)eout[0], B = am->dims[t * 5 + 3];
        hd[t].p0 = st->is_cuda ? (uint64_t)s0->dev_ptr : (uint64_t)(uintptr_t)s0->host_ptr;
        hd[t].p_vals = st->is_cuda ? (uint64_t)sv->dev_ptr : (uint64_t)(uintptr_t)sv->host_ptr;
        hd[t].p_offs = st->is_cuda ? (uint64_t)so->dev_ptr : (uint64_t)(uintptr_t)so->host_ptr;
        hd[t].p_w = sw ? (st->is_cuda ? (uint64_t)sw->dev_ptr : (uint64_t)(uintptr_t)sw->host_ptr) : 0ULL;
        hd[t].p_out = st->is_cuda ? (uint64_t)su->dev_ptr : (uint64_t)(uintptr_t)su->host_ptr;
        hd[t].V = V; hd[t].D = D; hd[t].L = L; hd[t].B = B; /* rsv[0..4]: slot byte sizes for the CPU reference */
        hd[t].rsv[0] = s0->nbytes; hd[t].rsv[1] = sv->nbytes; hd[t].rsv[2] = so->nbytes;
        hd[t].rsv[3] = sw ? sw->nbytes : 0; hd[t].rsv[4] = su->nbytes;
        hd[t].flags = eout[1];
    }
    bool alias_ok = rt_plan_multi_spans_ok(spans, ns); free(spans);
    if (!alias_ok) { free(hd); return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "overlapping EMB_BAG_MULTI buffers"); }
    int oslot = rt_alloc_slot_ex(st, DT_U32, 1, false, out_h, eb, esz);
    if (oslot < 0) { free(hd); strcpy(ec, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM"); return false; }
    if (!st->is_cuda) {
        *(uint32_t *)st->slots[oslot].host_ptr = 0u;
        if (mutated_ext && rt_plan_op_mutates_ext(op)) *mutated_ext = true;
        bool ok = rt_cpu_emb_multi(hd, am->k, is_bwd);
        free(hd);
        if (ok) return true;
        rt_free_slot_idx(st, oslot); *out_h = 0;
        return rt_op_errf(ec, eb, esz, "ERR_INTERNAL", "EMB_BAG_MULTI CPU step failed");
    }
    if (!rt_cuda_plan_ops_ready(st, ec, eb, esz)) { free(hd); rt_free_slot_idx(st, oslot); *out_h = 0; return false; }
    size_t db = (size_t)am->k * sizeof(*hd); const uint8_t *desc = (const uint8_t *)hd;
    bool atom = is_bwd && w5a_cp_emb_atom_mode(desc, db, am->k, st->deterministic), dry = false;
    CUdeviceptr base = 0; uint64_t u_blk = 0, u_part = 0, u_chunk = 0; uint32_t u_nb = 0;
    for (;;) {
        int64_t nb = w5a_cp_emb_blk(desc, db, am->k, atom ? 2 : is_bwd, NULL, 0);
        size_t bsz = nb >= 0 ? (atom ? (size_t)am->k + 1u : (size_t)nb) * 8u : 0u, tot = db + bsz;
        uint64_t *buf = nb >= 0 ? (uint64_t *)malloc(tot) : NULL;
        bool packed = buf != NULL && (memcpy(buf, hd, db), w5a_cp_emb_blk(desc, db, am->k, atom ? 2 : is_bwd, (uint8_t *)buf + db, (int64_t)bsz) == nb);
        if (packed && rt_plan_multi_stage_desc(st, op, am, &buf, tot, tot, db, 0, (uint64_t)(atom ? 2 : is_bwd), (uint32_t)nb, &base, &u_blk, &u_part, &u_chunk, &u_nb, &dry, ec, eb, esz)) break;
        free(buf);
        if (atom && !st->cu.is_capturing && (nb < 0 || !buf || packed)) { atom = false; if (ec) ec[0] = '\0'; if (eb && esz) eb[0] = '\0'; continue; }
        free(hd); rt_free_slot_idx(st, oslot); *out_h = 0;
        if (packed && ec && ec[0]) return false;
        return rt_op_errf(ec, eb, esz, nb < 0 ? "ERR_INVALID_ARG" : !buf ? "ERR_OOM" : "ERR_INTERNAL", nb < 0 ? "grid overflow" : !buf ? "desc OOM" : "embedding block packing failed");
    }
    if (st->cu.cuMemsetD32Async(st->slots[oslot].dev_ptr, 0u, 1u, st->cu.stream) != CUDA_SUCCESS) {
        free(hd); rt_free_slot_idx(st, oslot); *out_h = 0; return rt_op_errf(ec, eb, esz, "ERR_CUDA", "multi-op status zero failed");
    }
    if (dry) { free(hd); return true; }
    bool ok = true;
    if (atom) {
        if (mutated_ext && rt_plan_op_mutates_ext(op) && !st->cu.is_capturing) *mutated_ext = true;
        for (int t = 0; ok && t < am->k; ++t)
            ok = rt_cuda_plan_fill_f32(st, hd[t].p_out, hd[t].V * hd[t].D, 0.0f, ec, eb, esz);
    }
    free(hd);
    CUfunction fn = atom ? st->cu.fn_plan_emb_bag_bwd_atom : is_bwd ? st->cu.fn_plan_emb_bag_bwd_multi : st->cu.fn_plan_emb_bag_multi;
    if (!ok || !rt_cuda_launch_emb_bag_multi_dev(st, fn, base, base + u_blk, u_nb, atom ? (uint32_t)am->k : u_nb, ec, eb, esz)) {
        rt_free_slot_idx(st, oslot); *out_h = 0; if (st->cu.is_capturing) rt_cgraph_mark_failed(st); return false;
    }
    if (mutated_ext && rt_plan_op_mutates_ext(op) && !st->cu.is_capturing) *mutated_ext = true;
    return true;
}

/* Parses ROWWISE_ADAGRAD_MULTI <state|none> <lr> <eps> <wd> <flags> <K> [<w> <g> <acc> <V> <D>]... */
static bool rt_plan_parse_rwad_multi(RtState *st, char **toks, int ntoks, int n_inputs, int cur_op,
                                     int *last_use, RtPlanOp *op, bool *has_in_ref_out, char *eb, size_t esz) {
    RtPlanRef sref = {0}; double lr = 0.0, eps = 0.0, wd = 0.0; uint64_t fl = 0; int k = 0;
    if (ntoks < 12 || !rt_plan_parse_opt_ref(toks[1], n_inputs, cur_op, last_use, &sref, eb, esz) ||
        !rt_optim_parse_f64(toks[2], &lr) || !rt_optim_parse_f64(toks[3], &eps) || !rt_optim_parse_f64(toks[4], &wd) ||
        !rt_parse_u64(toks[5], &fl) || !rt_parse_int(toks[6], &k) || k < 1 || k > 384 || ntoks != 7 + 5 * k ||
        (fl & ~(uint64_t)(RT_PLAN_RWAD_F_LR_STATE | RT_PLAN_RWAD_F_F16_SR)) != 0u ||
        !(lr >= 0.0) || !isfinite((float)lr) || !((float)eps > 0.0f) || !isfinite((float)eps) || !(wd >= 0.0) || !isfinite((float)wd) ||
        (fl != 0u && sref.kind == REF_NONE) || sref.kind == REF_INPUT) {
        if (!eb[0]) snprintf(eb, esz, "bad plan ROWWISE_ADAGRAD_MULTI args");
        return false;
    }
    struct RtPlanAdamwMulti *am = NULL;
    if (!rt_plan_multi_alloc_parse(st, 4, k, 3, 2, toks, ntoks, n_inputs, cur_op, last_use, op, POP_RWAD_MULTI, has_in_ref_out, &am, eb, esz)) return false;
    am->state_ref = sref; am->gy = (uint32_t)cur_op;
    am->lr = lr; am->eps = eps; am->wd = wd; am->flags = (uint32_t)fl;
    return true;
}

static bool rt_plan_exec_rwad_multi(RtState *st, const RtPlanOp *op, const uint64_t *reg_h,
                                    RtSlot *const *in_slots, uint64_t *out_h, bool *mutated_ext,
                                    char *ec, char *eb, size_t esz) {
    struct RtPlanAdamwMulti *am = op->adamw_multi;
    if (!am) return rt_op_errf(ec, eb, esz, "ERR_INTERNAL", "missing ROWWISE_ADAGRAD_MULTI config");
    if (st->is_cuda && st->cu.is_capturing && !st->plan_own_capture)
        return rt_op_errf(ec, eb, esz, "ERR_CAPTURE", "plan ROWWISE_ADAGRAD_MULTI requires plan capture");
    RtSlot *state = am->state_ref.kind == REF_NONE ? NULL : rt_plan_resolve_state(st, &am->state_ref, reg_h, in_slots);
    if (am->state_ref.kind != REF_NONE && !state) return rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale state");
    if (state) {
        if (st->is_cuda) {
            if (am->state_ref.kind != REF_HANDLE || !rt_optim_state_by_handle(st, am->state_ref.handle, NULL, ec, eb, esz)) return false;
        } else if (state->is_cuda || state->dtype != DT_F32 || state->numel < RT_OPTIM_STATE_LANES || !state->host_ptr)
            return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "ROWWISE_ADAGRAD_MULTI CPU state must be f32[64]");
    }
    bool is_f16 = (am->flags & RT_PLAN_RWAD_F_F16_SR) != 0;
    RtPlanRwadMultiDesc *hd = (RtPlanRwadMultiDesc *)calloc((size_t)am->k, sizeof(*hd));
    RtAdamwSpan *spans = (RtAdamwSpan *)malloc(((size_t)am->k * 3u + 1u) * sizeof(RtAdamwSpan));
    if (!hd || !spans) { free(hd); free(spans); return rt_op_errf(ec, eb, esz, "ERR_OOM", "ROWWISE_ADAGRAD_MULTI OOM"); }
    size_t ns = 0;
    if (state && !rt_plan_multi_push_span(st, state, false, spans, &ns)) { free(hd); free(spans); return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "bad state span"); }
    for (int t = 0; t < am->k; ++t) {
        RtSlot *sw = rt_plan_resolve_slot(st, &am->refs[t * 3 + 0], reg_h, in_slots);
        RtSlot *sg = rt_plan_resolve_slot(st, &am->refs[t * 3 + 1], reg_h, in_slots);
        RtSlot *sa = rt_plan_resolve_slot(st, &am->refs[t * 3 + 2], reg_h, in_slots);
        if (!sw || !sg || !sa) { free(hd); free(spans); return rt_op_errf(ec, eb, esz, "ERR_STALE_HANDLE", "stale ROWWISE_ADAGRAD_MULTI handle"); }
        W7RwadTblIn ri = {
            am->dims[t * 2 + 0], am->dims[t * 2 + 1], is_f16 ? 1 : 0,
            (int64_t)sw->dtype, (int64_t)sg->dtype, (int64_t)sa->dtype,
            sw->numel, sg->numel, sa->numel,
            (sw->is_cuda != st->is_cuda || sg->is_cuda != st->is_cuda || sa->is_cuda != st->is_cuda ||
             rt_slot_is_readonly(sw) || rt_slot_is_readonly(sa)) ? 1 : 0,
            (int64_t)am->gy, (int64_t)t
        };
        uint64_t sr_seed = 0;
        if (w7rt_rwad_multi_validate_table((const uint8_t *)&ri, (int64_t)sizeof(ri), (uint8_t *)&sr_seed, 8) != 1 ||
            !rt_plan_multi_push_span(st, sw, true, spans, &ns) || !rt_plan_multi_push_span(st, sa, true, spans, &ns) ||
            !rt_plan_multi_push_span(st, sg, false, spans, &ns)) {
            free(hd); free(spans); return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "invalid ROWWISE_ADAGRAD_MULTI table %d", t);
        }
        hd[t].p_w = st->is_cuda ? (uint64_t)sw->dev_ptr : (uint64_t)(uintptr_t)sw->host_ptr;
        hd[t].p_g = st->is_cuda ? (uint64_t)sg->dev_ptr : (uint64_t)(uintptr_t)sg->host_ptr;
        hd[t].p_acc = st->is_cuda ? (uint64_t)sa->dev_ptr : (uint64_t)(uintptr_t)sa->host_ptr;
        hd[t].V = ri.v_dim; hd[t].D = ri.d_dim; hd[t].flags = am->flags;
        hd[t].sr_seed = sr_seed;
    }
    bool alias_ok = rt_plan_multi_spans_ok(spans, ns); free(spans);
    if (!alias_ok) { free(hd); return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "overlapping ROWWISE_ADAGRAD_MULTI buffers"); }
    int oslot = rt_alloc_slot_ex(st, DT_U32, 1, false, out_h, eb, esz);
    if (oslot < 0) { free(hd); strcpy(ec, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM"); return false; }
    RtSlot *out_s = &st->slots[oslot];
    if (!st->is_cuda) {
        *(uint32_t *)out_s->host_ptr = 0u;
        float ls[32];
        int64_t ok = 1;
        if (mutated_ext && rt_plan_op_mutates_ext(op)) *mutated_ext = true;
        for (int t = 0; ok == 1 && t < am->k; ++t) {
            int64_t v = hd[t].V, vd = v * hd[t].D; /* V, D >= 0 and V * D were overflow-checked with the table */
            ok = (v > INT64_MAX / 4 || vd > INT64_MAX / 4) ? 0
               : pml_rwad_cpu(&hd[t], 64, (void *)(uintptr_t)hd[t].p_w, vd * (is_f16 ? 2 : 4),
                              (const void *)(uintptr_t)hd[t].p_g, vd * 4, (void *)(uintptr_t)hd[t].p_acc, v * 4,
                              state ? state->host_ptr : NULL, state ? 256 : 0, ls, 128, (float)am->lr, (float)am->eps,
                              (float)am->wd);
        }
        free(hd);
        if (ok == 1) return true;
        rt_free_slot_idx(st, oslot); *out_h = 0;
        return rt_op_errf(ec, eb, esz, "ERR_INTERNAL", "ROWWISE_ADAGRAD_MULTI CPU step failed");
    }
    if (!rt_cuda_plan_ops_ready(st, ec, eb, esz)) {
        free(hd); rt_free_slot_idx(st, oslot); *out_h = 0; return false;
    }
    uint32_t nblk = 0;
    if (!rt_plan_rwad_multi_build_blk(hd, am->k, NULL, &nblk)) {
        free(hd); rt_free_slot_idx(st, oslot); *out_h = 0; return rt_op_errf(ec, eb, esz, "ERR_INVALID_ARG", "ROWWISE_ADAGRAD_MULTI grid overflow");
    }
    size_t db = (size_t)am->k * sizeof(RtPlanRwadMultiDesc), bb = (size_t)nblk * sizeof(uint64_t), tot = (db + bb) ? (db + bb) : 16u;
    uint64_t *buf = (uint64_t *)calloc(1, tot);
    if (!buf) { free(hd); rt_free_slot_idx(st, oslot); *out_h = 0; return rt_op_errf(ec, eb, esz, "ERR_OOM", "ROWWISE_ADAGRAD_MULTI desc OOM"); }
    memcpy(buf, hd, db);
    if (nblk > 0) (void)rt_plan_rwad_multi_build_blk(hd, am->k, (uint64_t *)((uint8_t *)buf + db), &nblk);
    free(hd);
    CUdeviceptr base = 0; uint64_t u_blk = 0, u_part = 0, u_ch = 0; uint32_t u_nb = 0; bool dry = false;
    if (!rt_plan_multi_prep_cuda(st, op, am, oslot, out_h, &buf, tot, tot, (uint64_t)db, 0, 0, nblk,
                                 &base, &u_blk, &u_part, &u_ch, &u_nb, &dry, ec, eb, esz)) return false;
    if (dry) return true;
    if (!rt_cuda_launch_rwad_multi_dev(st, st->cu.fn_plan_rwad_multi, base, base + (CUdeviceptr)u_blk,
                                       state ? state->dev_ptr : (CUdeviceptr)0, u_nb, (float)am->lr, (float)am->eps, (float)am->wd,
                                       ec, eb, esz)) {
        rt_free_slot_idx(st, oslot); *out_h = 0; if (st->cu.is_capturing) rt_cgraph_mark_failed(st); return false;
    }
    if (mutated_ext && rt_plan_op_mutates_ext(op) && !st->cu.is_capturing) *mutated_ext = true;
    return true;
}

typedef struct { const char *name; double ms; uint32_t cnt; } RtPlanProfCat;
static const char *rt_plan_op_prof_label(const RtState *st, const RtPlanOp *op) {
    static const char *const LBL[27] = {
        NULL, "k:fused", "k:unknown", "ALLOC", "FILL", "VIEW", "GEMM", "LT_GEMM", "BMM", "BMM_EX",
        "EMBEDDING_BAG", "EMBEDDING_BAG_BWD", "EMB_BAG_MULTI", "EMB_BAG_BWD_MULTI", "ROWWISE_ADAGRAD_MULTI",
        "ROWWISE_ADAGRAD_STATE", "ROWWISE_ADAGRAD_PARAM", "ADAMW_MULTI_STEP", "GRAD_NORM_MULTI", "CAST", "COPY_STRIDED",
        "REDUCE_AXIS", "TBE_FWD", "OTHER", "TBE_BWD_ADAGRAD", "ADAMW_AMP_MULTI_STEP", "MUON_GNS_MULTI_STEP"
    };
    const char *kn = "";
    int has_k = 0;
    if (op->kind == POP_KERNEL_LAUNCH && op->klaunch) {
        int kid = op->klaunch->kid;
        if (kid > 0 && kid < RT_MAX_KERNELS && st->kernels[kid].in_use) {
            has_k = 1;
            kn = st->kernels[kid].name;
        }
    }
    int64_t lid = w7rt_plan_prof_label_id((int64_t)op->kind, (int64_t)has_k, (const uint8_t *)kn, (int64_t)strlen(kn));
    if (lid == 0) return kn;
    return (lid > 0 && lid < 27) ? LBL[lid] : "OTHER";
}
RT_NOINLINE static void handle_plan_profile(RtState *st, int fd, uint64_t req_id, char **toks, int ntoks) {
#define P_FAIL(i, c, m) rt_plan_reply_err(st, fd, req_id, (i), (c), (m))
    int pid = 0; uint64_t ni = 0; RtCompiledPlan *pl = NULL;
    if (ntoks < 5 || !rt_parse_int(toks[3], &pid) || !(pl = rt_plan_lookup(st, pid)) || !rt_parse_u64(toks[4], &ni) ||
        ni != (uint64_t)pl->n_inputs || ntoks != 5 + (int)ni) { P_FAIL(0, "ERR_PARSE", "bad PLAN_PROFILE"); return; }
    if (st->is_cuda && st->cu.is_capturing) { P_FAIL(0, "ERR_CAPTURE", "cannot profile in capture"); return; }
    if (pl->cg_async_pending && !rt_plan_async_wait_stream(st, pl, st->cu.stream)) { P_FAIL(0, "ERR_SESSION_POISONED", "join failed"); return; }
    if ((pl->cg_exec || pl->cg_captured) && !rt_plan_cg_destroy(st, pl)) { P_FAIL(0, "ERR_SESSION_POISONED", "cg destroy failed"); return; }
    RtPlanScratch *ps = rt_plan_ensure_scratch(st);
    if (!ps) { P_FAIL(0, "ERR_OOM", "plan scratch OOM"); return; }
    RtSlot **in_slots = ps->run_in_slots;
    for (uint64_t i = 0; i < ni; ++i) {
        uint64_t h = 0; if (!rt_parse_u64(toks[5 + i], &h) || !(in_slots[i] = rt_lookup_handle(st, h))) { P_FAIL(0, "ERR_STALE_HANDLE", "invalid input"); return; }
    }
    { int kv_fail = 0; char kvec[64] = {0}, kveb[256] = {0}; if (!rt_plan_kv_preflight(st, pl, in_slots, NULL, &kv_fail, kvec, kveb, sizeof(kveb))) { P_FAIL(kv_fail, kvec, kveb); return; } }
    int nops = pl->n_ops; uint32_t pcat_cap = 16u; while (pcat_cap < (uint32_t)(nops > 0 ? nops : 1) * 2u) pcat_cap <<= 1;
    bool use_ev = st->is_cuda && st->cu.loaded && st->cu.cuEventCreate && st->cu.cuEventRecord && st->cu.cuEventElapsedTime && st->cu.cuEventDestroy_v2;
    CUevent *evs = use_ev ? (CUevent *)calloc((size_t)nops + 1u, sizeof(CUevent)) : NULL;
    double *op_ms = (double *)calloc((size_t)(nops > 0 ? nops : 1), sizeof(double));
    RtPlanProfCat *cats = (RtPlanProfCat *)calloc(pcat_cap, sizeof(RtPlanProfCat));
    if ((use_ev && !evs) || !op_ms || !cats) { free(evs); free(op_ms); free(cats); P_FAIL(0, "ERR_OOM", "PLAN_PROFILE OOM"); return; }
    if (use_ev) {
        for (int i = 0; i <= nops; ++i) if (st->cu.cuEventCreate(&evs[i], 0u) != CUDA_SUCCESS) {
            for (int j = 0; j < i; ++j) (void)st->cu.cuEventDestroy_v2(evs[j]);
            free(evs); free(op_ms); free(cats); P_FAIL(0, "ERR_CUDA", "cuEventCreate failed"); return;
        }
        if (!pl->cg_mutates_ext) {
            uint64_t *wreg = ps->run_reg_h; memset(wreg, 0, (size_t)(nops > 0 ? nops : 1) * sizeof(uint64_t));
            st->plan_warmup_dry = true; bool wok = true;
            for (int i = 0; i < nops && wok; ++i) { uint64_t woh = 0; char wec[64] = {0}, web[256] = {0}; wok = rt_plan_exec_op(st, &pl->ops[i], wreg, in_slots, &woh, NULL, NULL, wec, web, sizeof(web)); wreg[i] = (woh && rt_lookup_handle(st, woh)) ? woh : 0; }
            st->plan_warmup_dry = false; if (rt_cuda_sync(st) != CUDA_SUCCESS) { st->poisoned = true; wok = false; }
            int nw = 0; for (int i = 0; i < nops; ++i) nw += wreg[i] != 0;
            st->plan_pool_limit = rt_plan_warmup_pool_limit(st, nw);
            for (int i = 0; i < nops; ++i) if (wreg[i]) { rt_free_slot_idx(st, rt_handle_slot(wreg[i])); wreg[i] = 0; }
            st->plan_pool_limit = 0; (void)rt_plan_zero_once_reset(st, pl);
            if (!wok || st->poisoned) { for (int j = 0; j <= nops; ++j) if (evs[j]) (void)st->cu.cuEventDestroy_v2(evs[j]); free(evs); free(op_ms); free(cats); P_FAIL(0, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA", "warmup failed"); return; }
        }
    }
    uint64_t *reg_h = ps->run_reg_h; memset(reg_h, 0, (size_t)(nops > 0 ? nops : 1) * sizeof(uint64_t));
    RtPlanKvTxn kv_txn = { .entries = pl->kv_undo, .next = pl->kv_undo_data };
    char ec[64] = {0}, eb[256] = {0}; bool ok = true, mut_ext = false; int n_wr = 0, fail_i = 0;
    if (use_ev && st->cu.cuEventRecord(evs[0], st->cu.stream) != CUDA_SUCCESS) { ok = false; strcpy(ec, "ERR_CUDA"); strcpy(eb, "cuEventRecord failed"); }
    for (int i = 0; i < nops && ok; ++i) {
        fail_i = i; uint64_t oh = 0; ec[0] = '\0'; eb[0] = '\0'; struct timespec t0 = {0}, t1 = {0};
        if (!use_ev) clock_gettime(CLOCK_MONOTONIC, &t0);
        ok = rt_plan_exec_op(st, &pl->ops[i], reg_h, in_slots, &oh, &mut_ext, &kv_txn, ec, eb, sizeof(eb));
        if (use_ev) { if (ok && st->cu.cuEventRecord(evs[i + 1], st->cu.stream) != CUDA_SUCCESS) { ok = false; strcpy(ec, "ERR_CUDA"); strcpy(eb, "cuEventRecord failed"); } }
        else { clock_gettime(CLOCK_MONOTONIC, &t1); op_ms[i] = (t1.tv_sec - t0.tv_sec) * 1e3 + (t1.tv_nsec - t0.tv_nsec) * 1e-6; }
        reg_h[i] = (ok || rt_lookup_handle(st, oh)) ? oh : 0; n_wr = i + 1;
        if (!ok || !oh || st->poisoned) { ok = false; break; }
        if (!st->is_cuda) for (int j = pl->expire_head[i]; j >= 0; j = pl->expire_next[j]) if (reg_h[j]) { rt_free_slot_idx(st, rt_handle_slot(reg_h[j])); reg_h[j] = 0; }
    }
    if (st->is_cuda && st->cu.loaded && rt_cuda_sync(st) != CUDA_SUCCESS) { ok = false; st->poisoned = true; strcpy(ec, "ERR_SESSION_POISONED"); }
    if (ok && use_ev) for (int i = 0; i < nops; ++i) { float ms = 0.0f; if (st->cu.cuEventElapsedTime(&ms, evs[i], evs[i + 1]) != CUDA_SUCCESS) { ok = false; strcpy(ec, "ERR_CUDA"); strcpy(eb, "cuEventElapsedTime failed"); break; } op_ms[i] = (double)ms; }
    if (evs) { for (int i = 0; i <= nops; ++i) if (evs[i]) (void)st->cu.cuEventDestroy_v2(evs[i]); free(evs); }
    for (int i = 0; i < n_wr; ++i) if (reg_h[i]) { rt_free_slot_idx(st, rt_handle_slot(reg_h[i])); reg_h[i] = 0; }
    if (mut_ext) st->comp_any_slot_epoch++;
    if (!ok) { while (kv_txn.used) rt_plan_kv_copy(&kv_txn.entries[--kv_txn.used], true); if (mut_ext) st->poisoned = true; free(cats); free(op_ms); P_FAIL(fail_i, st->poisoned ? "ERR_SESSION_POISONED" : (ec[0] ? ec : "ERR_INTERNAL"), eb[0] ? eb : "PLAN_PROFILE failed"); return; }
    pl->run_count++;
    enum { TOP_K = 10 };
    uint64_t top_keys[TOP_K] = {0};
    uint32_t top_idx[TOP_K] = {0};
    int ntop = 0;
    double total_ms = 0.0;
    for (int i = 0; i < nops; ++i) {
        const char *lb = rt_plan_op_prof_label(st, &pl->ops[i]);
        double m = op_ms[i];
        total_ms += m;
        uint64_t mbits = 0;
        double mp = (m > 0.0) ? m : 0.0;
        memcpy(&mbits, &mp, 8);
        ntop = (int)w7rt_plan_prof_top_insert((uint8_t *)top_keys, (int64_t)sizeof(top_keys),
                                              (uint8_t *)top_idx, (int64_t)sizeof(top_idx),
                                              (int64_t)ntop, TOP_K, (int64_t)mbits, (int64_t)i);
        uint32_t h = (uint32_t)w7rt_plan_prof_fnv1a((const uint8_t *)lb, (int64_t)strlen(lb));
        for (uint32_t s = 0; s < pcat_cap; ++s) {
            uint32_t idx = (h + s) & (pcat_cap - 1u);
            if (!cats[idx].name) { cats[idx] = (RtPlanProfCat){ lb, m, 1u }; break; }
            if (strcmp(cats[idx].name, lb) == 0) { cats[idx].ms += m; cats[idx].cnt++; break; }
        }
    }
    uint64_t ckeys[16] = {0};
    uint32_t cidx[16] = {0};
    int nt16 = 0, nextra = 0;
    uint32_t oc = 0;
    double om = 0.0;
    for (uint32_t i = 0; i < pcat_cap; ++i) {
        if (!cats[i].name) continue;
        uint64_t mbits = 0;
        double mp = (cats[i].ms > 0.0) ? cats[i].ms : 0.0;
        memcpy(&mbits, &mp, 8);
        if (nt16 == 16 && mbits <= ckeys[15]) {
            oc += cats[i].cnt;
            om += cats[i].ms;
            nextra++;
            continue;
        }
        if (nt16 == 16) {
            uint32_t ev = cidx[15];
            oc += cats[ev].cnt;
            om += cats[ev].ms;
            nextra++;
        }
        nt16 = (int)w7rt_plan_prof_top_insert((uint8_t *)ckeys, (int64_t)sizeof(ckeys),
                                              (uint8_t *)cidx, (int64_t)sizeof(cidx),
                                              (int64_t)nt16, 16, (int64_t)mbits, (int64_t)i);
    }
    char *cat_names[16];
    int64_t cat_st[16 * 2];
    for (int i = 0; i < nt16; ++i) {
        const RtPlanProfCat *c = &cats[cidx[i]];
        cat_names[i] = (char *)c->name;
        cat_st[i * 2] = (int64_t)c->cnt;
        cat_st[i * 2 + 1] = (int64_t)llround(c->ms > 0.0 ? c->ms * 1000.0 : 0.0);
    }
    char *op_names[TOP_K];
    int64_t op_st[TOP_K * 2];
    for (int i = 0; i < ntop; ++i) {
        int oi = (int)top_idx[i];
        const RtPlanOp *po = &pl->ops[oi];
        const char *ex = (po->kind == POP_KERNEL_LAUNCH && po->klaunch && po->klaunch->kid > 0 &&
                          po->klaunch->kid < RT_MAX_KERNELS && st->kernels[po->klaunch->kid].in_use)
                             ? st->kernels[po->klaunch->kid].name
                             : rt_plan_op_prof_label(st, po);
        op_names[i] = (char *)ex;
        op_st[i * 2] = (int64_t)oi;
        op_st[i * 2 + 1] = (int64_t)llround(op_ms[oi] > 0.0 ? op_ms[oi] * 1000.0 : 0.0);
    }
    W7TokBuf ctb, otb;
    int64_t hdr[7] = {
        (int64_t)llround(total_ms > 0.0 ? total_ms * 1000.0 : 0.0), (int64_t)nops,
        (int64_t)nt16, (int64_t)ntop, (int64_t)nextra, (int64_t)oc,
        (int64_t)llround(om > 0.0 ? om * 1000.0 : 0.0)
    };
    char out[4096];
    out[0] = '\0';
    if (w7_pack_toks(&ctb, cat_names, nt16) && w7_pack_toks(&otb, op_names, ntop)) {
        int64_t plen = w7rt_fmt_plan_profile((uint8_t *)out, (int64_t)sizeof(out), (const uint8_t *)hdr, (int64_t)sizeof(hdr),
                                             ctb.ptr, (int64_t)ctb.len, (const uint8_t *)ctb.meta, (int64_t)(nt16 * 8),
                                             (const uint8_t *)cat_st, (int64_t)(nt16 * 16),
                                             otb.ptr, (int64_t)otb.len, (const uint8_t *)otb.meta, (int64_t)(ntop * 8),
                                             (const uint8_t *)op_st, (int64_t)(ntop * 16));
        w7_tokbuf_free(&otb);
        w7_tokbuf_free(&ctb);
        if (plen < 0 || plen >= (int64_t)sizeof(out)) {
            out[0] = '\0';
            free(cats);
            free(op_ms);
            send_err(fd, req_id, 0, "ERR_INTERNAL", "PLAN_PROFILE: reply format failed");
            return;
        }
        out[plen] = '\0';
    } else {
        w7_tokbuf_free(&ctb);
        free(cats);
        free(op_ms);
        send_err(fd, req_id, 0, "ERR_OOM", "PLAN_PROFILE: token buffer OOM");
        return;
    }
    free(cats);
    free(op_ms);
    send_ok(fd, req_id, out);
#undef P_FAIL
}
#include "rt_qdecode_loop.h"
#include "rt_parquet_ops.h"

_Static_assert((RT_PLAN_MAX_IO + 63) / 64 <= RT_PLAN_MMAP_MAX_IO_WORDS,
               "RT_PLAN_MMAP_MAX_IO_WORDS must cover RT_PLAN_MAX_IO");

/* Walks all non-TBE plan refs: if mc != NULL populates RtPlanMmapCache, else checks for any mmap handle. */
static bool rt_plan_walk_non_tbe_refs(RtState *st, RtPlanMmapCache *mc, const RtCompiledPlan *pl) {
    if (mc) { memset(mc, 0, sizeof(*mc)); mc->plan_id = pl->id; }
#define VISIT_REF(rp) do { \
    if (mc) (void)w7rt_plan_mmap_record_ref((uint8_t *)mc, (int64_t)sizeof(*mc), (int64_t)(rp)->kind, (int64_t)(rp)->idx, (int64_t)(rp)->handle, (int64_t)pl->n_inputs); \
    else if ((rp)->kind == REF_HANDLE && rt_handle_is_mmap(st, (rp)->handle)) return true; \
} while (0)
    for (int i = 0; i < pl->n_ops; ++i) {
        const RtPlanOp *op = &pl->ops[i];
        if (op->kind == POP_TBE_FWD || op->kind == POP_TBE_QUANT_FWD) continue;
        if (op->kind == POP_TBE_BWD_ADAGRAD) { VISIT_REF(&op->refs[7]); continue; }
        for (int r = 0; r < (int)(sizeof(op->refs) / sizeof(op->refs[0])); ++r) VISIT_REF(&op->refs[r]);
        if (rt_plan_is_multi_op(op->kind) && op->adamw_multi) {
            VISIT_REF(&op->adamw_multi->state_ref);
            for (int t = 0; t < op->adamw_multi->nrefs; ++t) VISIT_REF(&op->adamw_multi->refs[t]);
        }
        if (op->kind == POP_KERNEL_LAUNCH && op->klaunch) {
            for (int a = 0; a < op->klaunch->nargs; ++a)
                if (op->klaunch->args[a].arg_kind == 1 || op->klaunch->args[a].arg_kind == 2) VISIT_REF(&op->klaunch->args[a].ref);
        }
        if (mc && op->kind == POP_CPU_FUSED && op->cpu_fused) {
            for (int k = 0; k < op->cpu_fused->count; ++k) {
                if (op->cpu_fused->insns[k].code == CF_INPUT && op->cpu_fused->insns[k].input < (uint16_t)pl->n_inputs) {
                    (void)w7rt_plan_mmap_record_ref((uint8_t *)mc, (int64_t)sizeof(*mc), REF_INPUT,
                                                    (int64_t)op->cpu_fused->insns[k].input, 0, (int64_t)pl->n_inputs);
                }
            }
        }
    }
#undef VISIT_REF
    return false;
}

static inline void rt_plan_mmap_cache_build(RtPlanMmapCache *mc, const RtCompiledPlan *pl) {
    (void)rt_plan_walk_non_tbe_refs(NULL, mc, pl);
}
static inline bool rt_plan_ext_handles_have_mmap_slow(RtState *st, const RtCompiledPlan *pl) {
    return rt_plan_walk_non_tbe_refs(st, NULL, pl);
}

static bool rt_plan_check_mmap_allowed_ex(RtState *st, char **toks, int ntoks, int hdr_toks) {
    if (st->active_mmap_handles <= 0 || ntoks < hdr_toks) return true;
    int plan_id = 0; uint64_t ni = 0; RtCompiledPlan *pl = NULL;
    if (!rt_parse_int(toks[3], &plan_id) || !(pl = rt_plan_lookup(st, plan_id))) return true;
    if (!rt_parse_u64(toks[4], &ni) || ni > RT_PLAN_MAX_IO ||
        ni != (uint64_t)pl->n_inputs || ntoks < hdr_toks + (int)ni) return true;
    RtPlanMmapCache *mc = &st->plan_mmap[plan_id & (RT_MAX_PLANS - 1)];
    if (mc->plan_id != pl->id) rt_plan_mmap_cache_build(mc, pl);
    if (mc->n_ext_handles < 0) {
        if (rt_plan_ext_handles_have_mmap_slow(st, pl)) return false;
    } else {
        for (int i = 0; i < mc->n_ext_handles; ++i) {
            if (rt_handle_is_mmap(st, mc->ext_handles[i])) return false;
        }
    }
    if (mc->has_non_tbe_in && ni > 0) {
        W7TokBuf mtb;
        if (!w7_pack_toks(&mtb, toks, 5 + (int)ni)) return false;
        uint64_t hs_stack[64];
        uint64_t *hs = (ni <= 64u) ? hs_stack : (uint64_t *)malloc((size_t)ni * sizeof(uint64_t));
        if (!hs) { w7_tokbuf_free(&mtb); return false; }
        int64_t nh = w7rt_plan_mmap_extract_in(mtb.ptr, (int64_t)mtb.len, (const uint8_t *)mtb.meta,
                                               (int64_t)(5 + ni) * 8, (int64_t)(5 + ni), (int64_t)ni,
                                               (const uint8_t *)mc->non_tbe_in_mask, (int64_t)sizeof(mc->non_tbe_in_mask),
                                               (uint8_t *)hs, (int64_t)(ni * 8u));
        w7_tokbuf_free(&mtb);
        bool blocked = false;
        for (int64_t i = 0; i < nh; ++i) {
            if (rt_handle_is_mmap(st, hs[i])) { blocked = true; break; }
        }
        if (hs != hs_stack) free(hs);
        if (blocked) return false;
    }
    return true;
}
static inline bool rt_plan_check_mmap_allowed(RtState *st, char **toks, int ntoks) { return rt_plan_check_mmap_allowed_ex(st, toks, ntoks, 6); }

static bool rt_ext_verb_uses_mmap(RtState *st, const char *verb, char **toks, int ntoks) {
    if (st->active_mmap_handles <= 0) return false;
    W7TokBuf tb;
    if (!w7_pack_toks(&tb, toks, ntoks)) return true; /* fail closed on OOM */
    int64_t stack_h[256];
    size_t cap = (ntoks > 256) ? (size_t)ntoks : 256u;
    int64_t *hs = (cap <= 256u) ? stack_h : (int64_t *)malloc(cap * sizeof(int64_t));
    if (!hs) { w7_tokbuf_free(&tb); return true; /* fail closed on OOM */ }
    int64_t nh = w7rt_ext_verb_mmap_handles((const uint8_t *)verb, (int64_t)strlen(verb),
                                            tb.ptr, (int64_t)tb.len, (const uint8_t *)tb.meta, (int64_t)ntoks * 8,
                                            (int64_t)ntoks, (uint8_t *)hs, (int64_t)(cap * sizeof(int64_t)));
    w7_tokbuf_free(&tb);
    if (nh < 0) {
        if (hs != stack_h) free(hs);
        return true; /* fail closed on error or buffer overflow */
    }
    bool found = false;
    for (int64_t i = 0; i < nh; ++i) {
        if (rt_handle_is_mmap(st, (uint64_t)hs[i])) { found = true; break; }
    }
    if (hs != stack_h) free(hs);
    return found;
}

#include "rt_bulk_io.h"

/* -------------------------------------------------------------------------
 * V1 ASCII-Line Protocol Dispatcher
 * ------------------------------------------------------------------------- */


#define RT_EXT_MULTI_MAX_OPS 4096
_Static_assert(RT_EXT_MULTI_MAX_OPS == 4096, "RT_EXT_MULTI_MAX_OPS constant");

/* Prepares all lazy PTX/workspace state required before CUDA Graph capture begins. */
static void rt_cgraph_prepare_all(RtState *st) {
    if (!st || !st->is_cuda || st->cu.is_capturing) return;
    rt_cuda_w4_turbo_prepare_capture(st);
    rt_cuda_mxfp4_prepare_capture(st);
    rt_cuda_w8a8_prepare_capture(st);
    if (!st->cu.is_mock) rt_quant_matmul_prepare_capture(st);
    rt_cuda_sp24_prepare_capture(st);
    rt_cuda_qs_prepare_capture(st);
    rt_cuda_rq_prepare_capture(st);
    rt_cuda_grammar_prepare_capture(st);
}

static bool rt_is_big_ext_verb(const char *verb) {
    return w7rt_is_big_ext_verb((const uint8_t *)verb, (int64_t)strlen(verb)) != 0;
}

static void rt_daemon_fp8_lt_teardown(void *vp) {
    RtState *st = (RtState *)vp;
    if (!st || !st->cu.fp8_lt_state) return;
    RtFp8LtEngine *eng = (RtFp8LtEngine *)st->cu.fp8_lt_state;
    if (eng->initialized) rt_fp8_lt_engine_free(st, eng);
    free(eng);
    st->cu.fp8_lt_state = NULL;
    st->cu.fp8_lt_teardown = NULL;
    st->cu.fp8_lt_on_stream_free = NULL;
}

static void rt_daemon_fp8_lt_on_stream_free(void *vp, CUstream stream) {
    RtState *st = (RtState *)vp;
    if (!st || !st->cu.fp8_lt_state) return;
    rt_fp8_lt_on_stream_free(st, (RtFp8LtEngine *)st->cu.fp8_lt_state, stream);
}

static RtFp8LtEngine *rt_daemon_fp8_lt_ensure(RtState *st, size_t scratch_bytes,
                                              char *errcode, char *errbuf, size_t errsz) {
    if (!st->is_cuda || !st->cu.loaded) {
        strcpy(errcode, "ERR_NO_CUDA");
        snprintf(errbuf, errsz, "FP8_LT requires CUDA session");
        return NULL;
    }
    RtFp8LtEngine *eng = (RtFp8LtEngine *)st->cu.fp8_lt_state;
    if (!eng) {
        if (st->cu.is_capturing) {
            strcpy(errcode, "ERR_CAPTURE");
            snprintf(errbuf, errsz, "call FP8_LT_PREPARE before CUDA Graph capture");
            return NULL;
        }
        eng = (RtFp8LtEngine *)calloc(1, sizeof(*eng));
        if (!eng) { strcpy(errcode, "ERR_OOM"); snprintf(errbuf, errsz, "FP8_LT OOM"); return NULL; }
        st->cu.fp8_lt_state = eng;
        st->cu.fp8_lt_teardown = rt_daemon_fp8_lt_teardown;
        st->cu.fp8_lt_on_stream_free = rt_daemon_fp8_lt_on_stream_free;
    }
    if (!eng->initialized || scratch_bytes > 0) {
        if (!rt_fp8_lt_engine_warmup_stream(st, eng, st->cu.stream, scratch_bytes, errbuf, errsz)) {
            strcpy(errcode, "ERR_CUDA");
            return NULL;
        }
    }
    return eng;
}

static void w7_fill_fp8_slot(const RtSlot *s, uint64_t h, W7Fp8Slot *out) {
    *out = s ? (W7Fp8Slot){ s->is_cuda ? 1 : 0, (int64_t)s->dtype, s->numel, (uint64_t)s->dev_ptr, (int64_t)rt_handle_slot(h) }
             : (W7Fp8Slot){ 0, 0, 0, 0, 0 };
}

/* Daemon RPC bridge for Hopper/Ada cuBLASLt FP8 GEMM & BF16->E4M3 quantization (rt_cublaslt_fp8.h):
 *   FP8_LT_PREPARE [scratch_bytes]
 *   FP8_LT_GEMM a[+off] b[+off] d[+off] scale_a_h scale_b_h M N K [fast_accum]
 *   FP8_QUANT_BF16 src_bf16[+off] dst_u8[+off] scale_inv_f32_or_0 rows cols
 *   FP8_RESIDUAL_RMSNORM_BF16 x[+off] r_or_0[+off] w[+off] xsum_or_0[+off] y_u8[+off] rows cols eps
 *   FP8_SWIGLU_BF16 gate[+off] up[+off] y_u8[+off] rows cols ld_in */
static int rt_cuda_fp8_rpc_try_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                        char *errcode, char *errbuf, size_t errsz) {
    if (strncmp(verb, "FP8_", 4) != 0) return 0;
    W7TokBuf tb;
    if (!w7_pack_toks(&tb, toks, ntoks)) return rt_op_err(errcode, errbuf, errsz, "ERR_OOM", "FP8 RPC token OOM"), -1;
    W7Fp8Req req;
    int64_t kind = w7rt_fp8_parse_rpc((const uint8_t *)verb, (int64_t)strlen(verb),
                                      tb.ptr, (int64_t)tb.len, (const uint8_t *)tb.meta, (int64_t)ntoks * 8,
                                      (int64_t)ntoks, (uint8_t *)&req, (int64_t)sizeof(req));
    w7_tokbuf_free(&tb);
    if (kind == 0) return 0;
    if (kind < 0) return rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "bad %s args", verb), -1;
    if (kind == 1) return rt_daemon_fp8_lt_ensure(st, (size_t)req.iargs[0], errcode, errbuf, errsz) ? 1 : -1;
    AlienArg eps_a;
    memset(&eps_a, 0, sizeof(eps_a));
    if (kind == 4 && (!rt_parse_scalar_val(DT_F32, toks[req.f_tok], &eps_a) || !isfinite(eps_a.val.f32) || eps_a.val.f32 < 0.0f)) {
        return rt_op_err(errcode, errbuf, errsz, "ERR_PARSE", "bad FP8_RESIDUAL_RMSNORM_BF16 args"), -1;
    }
    W7Fp8Slot slots[7];
    memset(slots, 0, sizeof(slots));
    for (int i = 0; i < req.n_slots; ++i) {
        if (!(req.has_mask & (INT64_C(1) << i))) continue;
        RtSlot *sl = rt_lookup_handle(st, req.h[i]);
        if (!sl || req.off[i] > sl->numel) return rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "bad %s slot handle or offset", verb), -1;
        w7_fill_fp8_slot(sl, req.h[i], &slots[i]);
    }
    RtSlot *sc0 = req.sch0 ? rt_lookup_handle(st, req.sch0) : NULL;
    RtSlot *sc1 = req.sch1 ? rt_lookup_handle(st, req.sch1) : NULL;
    if ((req.sch0 && !sc0) || (req.sch1 && !sc1)) return rt_op_errf(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale %s scale handle", verb), -1;
    if (kind == 2) { w7_fill_fp8_slot(sc0, req.sch0, &slots[3]); w7_fill_fp8_slot(sc1, req.sch1, &slots[4]); }
    else if (kind == 3) { w7_fill_fp8_slot(sc0, req.sch0, &slots[2]); }
    /* Validate CUDA flags, dtypes, alignments, bounds, and physical byte ranges so distinct handles
     * (e.g. DLPack views) of one device buffer cannot alias an output either. */
    uint64_t ptrs[7] = {0};
    if (w7rt_fp8_validate_slots(kind, (const uint8_t *)slots, (int64_t)sizeof(slots),
                                (const uint8_t *)&req, (int64_t)sizeof(req),
                                (uint8_t *)ptrs, (int64_t)sizeof(ptrs)) != 1) {
        return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "invalid %s slot dtype/shape/alias", verb), -1;
    }
    RtFp8LtEngine *eng = rt_daemon_fp8_lt_ensure(st, 0, errcode, errbuf, errsz);
    if (!eng) return -1;
    if (kind == 2) {
        RtFp8GemmDesc gd = {
            .a_ptr = ptrs[0], .b_ptr = ptrs[1], .d_ptr = ptrs[2],
            .scale_a_ptr = sc0 ? sc0->dev_ptr : 0, .scale_b_ptr = sc1 ? sc1->dev_ptr : 0,
            .m = req.iargs[0], .n = req.iargs[1], .k = req.iargs[2], .alpha = 1.0f, .beta = 0.0f,
            .a_dtype = RT_FP8_DT_E4M3, .b_dtype = RT_FP8_DT_E4M3, .d_dtype = (int)ptrs[3],
            .epilogue = RT_FP8_EPI_NONE, .scale_mode = (sc0 || sc1) ? RT_FP8_SCALE_TENSOR : RT_FP8_SCALE_NONE,
            .trans_a = 0, .trans_b = 1, .fast_accum = req.iargs[3] ? 1 : 0
        };
        return rt_fp8_lt_gemm_ex_cap(st, eng, &gd, st->cu.is_capturing, errcode, errbuf, errsz) ? 1 : -1;
    }
    if (kind == 3) {
        return rt_fp8_launch_quant_bf16_vec(st, eng, st->cu.stream, ptrs[0], ptrs[1],
                                            sc0 ? sc0->dev_ptr : 0, req.iargs[2], errcode, errbuf, errsz) ? 1 : -1;
    }
    if (kind == 4) {
        return rt_fp8_launch_res_rmsnorm_bf16(st, eng, st->cu.stream, ptrs[0], ptrs[1], ptrs[2], ptrs[3], ptrs[4],
                                              req.iargs[0], req.iargs[1], eps_a.val.f32, errcode, errbuf, errsz) ? 1 : -1;
    }
    return rt_fp8_launch_swiglu_bf16(st, eng, st->cu.stream, ptrs[0], ptrs[1], ptrs[2],
                                     req.iargs[0], req.iargs[1], req.iargs[2], errcode, errbuf, errsz) ? 1 : -1;
}

/* Out-of-line big-payload extension chain so its locals never inflate rt_try_ext_dispatch's stack. */
RT_NOINLINE static int rt_try_big_ext_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                               char *big_payload, size_t bpsz,
                                               char *errcode, char *errbuf, size_t errsz) {
    bool daemon_only = strncmp(verb, "LLAMA3_", 7) == 0;
    if (daemon_only && !rt_serving_daemon_paths()) {
        strcpy(errcode, "ERR_INVALID_ARG");
        snprintf(errbuf, errsz, "native Llama-3 engine requires the daemon");
        return -1;
    }
    int dr = rt_safetensors_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_l3am_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_llama3_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_mamba2_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_serve_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_mla_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_mw_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_kimi_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_deepseek_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_llama4_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_qwen3_tp8_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_mig_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_kvx_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_llama3_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_qwen3_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_ep8t_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_awq_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_vlm_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_qwen3_vl_tp8_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_flux_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_video_dit_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_deltanet_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_nvfp4_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_ann_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_vitf_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_hstup_try_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
    return dr;
}

/* Out-of-line non-distributed CUDA extension chain so its inlined locals never inflate
 * rt_try_ext_dispatch's stack frame on distributed or tight-stack calls. */
RT_NOINLINE static int rt_try_cuda_ext_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                                char *payload, size_t psz,
                                                char *errcode, char *errbuf, size_t errsz) {
    int dr = rt_cuda_xform_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_sampling_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_optim_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_paged_attn_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) {
        dr = rt_cuda_kv_quant_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
        if (dr == 0) dr = rt_cuda_lora_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
        if (dr < 0) rt_cgraph_mark_failed(st);
    }
    if (dr == 0) dr = rt_cuda_quant_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
    if (dr == 0 && rt_smp_replay_wrong_stream(st, verb, toks, ntoks)) {
        strcpy(errcode, "ERR_INVALID_ARG");
        snprintf(errbuf, errsz, "sampling graph must replay on its capture stream");
        dr = -1;
    }
    if (dr == 0 && rt_smp_stream_has_graph(st, verb, toks, ntoks)) {
        strcpy(errcode, "ERR_INVALID_ARG");
        snprintf(errbuf, errsz, "free the sampling graph before destroying its capture stream");
        dr = -1;
    }
    if (dr == 0) dr = rt_cuda_ext_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_streams_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_dma_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_fsdp_overlap_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_recsys_v2_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) {
        dr = rt_cublaslt_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
        if (dr < 0 && st->cu.is_capturing) rt_cgraph_mark_failed(st);
    }
    if (dr == 0) dr = rt_cuda_w4_turbo_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
    if (dr == 0) {
        dr = rt_flash_b128_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
        if (dr < 0 && st->cu.is_capturing) rt_cgraph_mark_failed(st);
    }
    if (dr == 0) dr = rt_cuda_flash_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
    if (dr == 0) {
        dr = rt_cuda_fp8_rpc_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
        if (dr < 0 && st->cu.is_capturing) rt_cgraph_mark_failed(st);
    }
    if (dr == 0) {
        dr = rt_fp4_lt_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
        if (dr < 0 && st->cu.is_capturing) rt_cgraph_mark_failed(st);
    }
    if (dr == 0) dr = rt_cuda_vit_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_sp24_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_w8a8_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_mxfp4_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_qs_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_rq_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_grammar_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_jba_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_jagged_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_whisper_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_tts_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_omni_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_omni_talker_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_conv1d_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_8gpu_scale_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_moe_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_pretrain_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_dcn_prod_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_interact_bmm_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_rl_try_dispatch(st, verb, toks, ntoks, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_4d_parallel_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_async_ckpt_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_cuda_etbe_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) { /* CR11-W3 */
        dr = rt_og_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
        if (dr < 0 && st->cu.is_capturing) rt_cgraph_mark_failed(st);
    }
    return dr;
}

/* Unified extension dispatcher shared by handle_line and EXT_MULTI. */
RT_NOINLINE static int rt_try_ext_dispatch(RtState *st, const char *verb, char **toks, int ntoks,
                                           char *payload, size_t psz, char *big_payload, size_t bpsz,
                                           char *errcode, char *errbuf, size_t errsz) {
    if (rt_is_big_ext_verb(verb)) {
        int dr = rt_try_big_ext_dispatch(st, verb, toks, ntoks, big_payload, bpsz, errcode, errbuf, errsz);
        if (dr != 0) return dr;
    }
    int dr = rt_nccl_p2p_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_nccl_opt_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_dist_graph_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_os_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_hr_try_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    if (dr == 0) dr = rt_try_cuda_ext_dispatch(st, verb, toks, ntoks, payload, psz, errcode, errbuf, errsz);
    return dr;
}

/* EXT_MULTI <cmd> ; <cmd> ; ... runs extension-chain verbs in order in one round trip. */
/* Executes ';'-separated extension verbs in order through the unified rt_try_ext_dispatch chain,
 * stopping at the first failure. Shared by daemon EXT_MULTI and in-process alien_ml_ffi_ext_multi. */
static bool rt_ext_multi_exec(RtState *st, char *t0, char *t1, char *rest, int *out_count,
                              char *errcode, char *errbuf, size_t errsz) {
    if (out_count) *out_count = 0;
    if (st->ext_multi_depth > 0) return rt_op_err(errcode, errbuf, errsz, "ERR_PARSE", "EXT_MULTI: nested EXT_MULTI not allowed");
    st->ext_multi_depth++;
    char *big_payload = (char *)malloc(RT_ST_PAYLOAD);
    if (!big_payload) {
        st->ext_multi_depth--;
        return rt_op_err(errcode, errbuf, errsz, "ERR_OOM", "EXT_MULTI: reply buffer allocation failed");
    }
    char *toks[256];
    char *p = rest;
    int idx = 0;
    while (p && *p) {
        char *semi = strchr(p, ';');
        if (semi) *semi = '\0';
        toks[0] = t0;
        toks[1] = t1;
        const int n = split_ws(p, toks + 2, 254);
        if (n < 0) {
            free(big_payload);
            st->ext_multi_depth--;
            return rt_op_errf(errcode, errbuf, errsz, "ERR_PARSE", "EXT_MULTI op %d: too many tokens (max 254)", idx);
        }
        if (n > 0) {
            const char *verb = toks[2];
            char payload[128] = {0}, sub_code[64] = {0}, sub_buf[256] = {0};
            big_payload[0] = '\0';
            int dr = -1;
            int64_t gate = w7rt_ext_multi_gate((const uint8_t *)verb, (int64_t)strlen(verb),
                                               (int64_t)idx, st->poisoned ? 1 : 0, st->is_inproc ? 1 : 0);
            if (gate == 2) {
                free(big_payload);
                st->ext_multi_depth--;
                return rt_op_errf(errcode, errbuf, errsz, "ERR_INVALID_ARG", "EXT_MULTI op %d: batch limit exceeded (max %d)", idx, RT_EXT_MULTI_MAX_OPS);
            }
            if (gate == 1) { strcpy(sub_code, "ERR_SESSION_POISONED"); snprintf(sub_buf, sizeof(sub_buf), "session is poisoned"); }
            else if (gate == 3) { strcpy(sub_code, "ERR_UNSUPPORTED"); snprintf(sub_buf, sizeof(sub_buf), "SHM transport verbs are not available in-process"); }
            else if (gate != 0) { strcpy(sub_code, "ERR_PARSE"); snprintf(sub_buf, sizeof(sub_buf), "verb not allowed in EXT_MULTI"); }
            else if (rt_ext_verb_uses_mmap(st, verb, toks, n + 2)) {
                /* Same mmap-handle refusal as the single-line path (a batched op must not bypass it). */
                strcpy(sub_code, "ERR_INVALID_ARG");
                snprintf(sub_buf, sizeof(sub_buf), "%s", RT_MMAP_OP_ERR);
            } else {
                dr = rt_try_ext_dispatch(st, verb, toks, n + 2, payload, sizeof(payload),
                                         big_payload, RT_ST_PAYLOAD, sub_code, sub_buf, sizeof(sub_buf));
                if (dr == 0) { dr = -1; strcpy(sub_code, "ERR_PARSE"); snprintf(sub_buf, sizeof(sub_buf), "not an extension verb"); }
            }
            if (dr < 0) {
                free(big_payload);
                st->ext_multi_depth--;
                strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : (sub_code[0] ? sub_code : "ERR_INTERNAL"));
                snprintf(errbuf, errsz, "EXT_MULTI op %d (%.32s): %.180s", idx, verb, sub_buf[0] ? sub_buf : "extension op failed");
                return false;
            }
            idx++;
        }
        p = semi ? semi + 1 : NULL;
    }
    free(big_payload);
    st->ext_multi_depth--;
    if (out_count) *out_count = idx;
    return true;
}

RT_NOINLINE static void handle_ext_multi(RtState *st, int fd, uint64_t req_id, char *t0, char *t1, char *rest) {
    char errcode[64] = {0}, errbuf[256] = {0};
    int idx = 0;
    if (!rt_ext_multi_exec(st, t0, t1, rest, &idx, errcode, errbuf, sizeof(errbuf))) {
        send_err(fd, req_id, 0, st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_INTERNAL"), errbuf);
        return;
    }
    char reply[32];
    snprintf(reply, sizeof(reply), "%d", idx);
    send_ok(fd, req_id, reply);
}

/* CR11-W5 begin */
/* Appends the cu_pool cap / reclaim and zero-copy CUDA Graph patch counters (space-led) to buf. */
static void rt_info_append_cg_pool(const RtState *st, char *payload, size_t sz) {
    size_t used = strlen(payload);
    if (used >= sz) return;
    uint64_t vals[13] = {
        (uint64_t)st->cu_pool_bytes, (uint64_t)st->cu_pool_cap_bytes, (uint64_t)(uint32_t)st->cu_pool_len,
        st->cu_pool_trims, st->cu_pool_trimmed_bytes, st->cu_pool_evictions, st->cu_pool_oom_flushes,
        st->cg_patch_hits, st->cg_patch_fallbacks, st->cg_d2d_bytes_saved,
        st->cg_patch_node_sets, st->cg_patch_plans, st->cg_patch_rejects
    };
    (void)w7rt_fmt_cu_pool_kv((uint8_t *)(payload + used), (int64_t)(sz - used),
                              (const uint8_t *)vals, (int64_t)sizeof(vals), 0);
}

/* Formats the CU_POOL_STATS / CU_POOL_TRIM / CU_POOL_CAP reply (freed: bytes this verb released). */
static void rt_cu_pool_reply(const RtState *st, int fd, uint64_t req_id, size_t freed) {
    RtCtxPoolStats ps;
    rt_ctx_pool_stats(st, &ps);
    uint64_t vals[8] = {
        (uint64_t)freed, ps.pool_bytes, ps.cap_bytes, ps.entries,
        ps.trims, ps.trimmed_bytes, ps.evictions, ps.oom_flushes
    };
    char payload[384];
    payload[0] = '\0';
    (void)w7rt_fmt_cu_pool_kv((uint8_t *)payload, (int64_t)sizeof(payload),
                              (const uint8_t *)vals, (int64_t)sizeof(vals), 1);
    send_ok(fd, req_id, payload);
}

static int64_t w7_parse_ctrl(int64_t vid, char **toks, int ntoks, uint64_t out[10]) {
    W7TokBuf tb;
    if (!w7_pack_toks(&tb, toks, ntoks)) return -1;
    int64_t r = w7rt_parse_ctrl_verb(vid, tb.ptr, (int64_t)tb.len, (const uint8_t *)tb.meta,
                                     (int64_t)ntoks * 8, (int64_t)ntoks, (uint8_t *)out, 80);
    w7_tokbuf_free(&tb);
    return r;
}

/* PLAN_CG_PATCH <plan_id> <0|1>: switches zero-copy pointer patching for one plan; a live graph is
 * dropped (joining any async replay first) so the next PLAN_RUN recaptures with the new setting. */
static void rt_handle_plan_cg_patch(RtState *st, int fd, uint64_t req_id, char **toks, int ntoks) {
    uint64_t ca[10] = {0};
    int64_t pr = w7_parse_ctrl(33, toks, ntoks, ca);
    if (pr == 0 || pr == -1) { send_err(fd, req_id, 0, "ERR_PARSE", "PLAN_CG_PATCH expects plan_id 0|1"); return; }
    RtCompiledPlan *pl = (pr == 1) ? rt_plan_lookup(st, (int)(int64_t)ca[0]) : NULL;
    if (!pl) { send_err(fd, req_id, 0, "ERR_INVALID_ARG", "unknown plan_id"); return; }
    if (st->is_cuda && st->cu.is_capturing) {
        send_err(fd, req_id, 0, "ERR_CAPTURE", "PLAN_CG_PATCH is not allowed during CUDA Graph capture");
        return;
    }
    bool on = ca[1] != 0;
    if (on && pl->has_adamw_multi_in_ref) {
        send_err(fd, req_id, 0, "ERR_INVALID_ARG", "PLAN_CG_PATCH is unsupported on plans with p: ADAMW_MULTI_STEP inputs");
        return;
    }
    if (on != pl->cg_patch_enable && (pl->cg_exec || pl->cg_captured) && !rt_plan_cg_destroy(st, pl)) {
        send_err(fd, req_id, 0, "ERR_SESSION_POISONED", "session poisoned; plan CUDA Graph storage quarantined");
        return;
    }
    const char *ren = getenv("ALIEN_ML_PLAN_CG_PATCH_RELEASE");
    pl->cg_patch_enable = on;
    pl->cg_patch_release = !(ren && strcmp(ren, "0") == 0);
    send_ok(fd, req_id, pl->cgraph_enable ? "cgraph=1" : "cgraph=0");
}

/* CU_POOL_TRIM [target_mb] / CU_POOL_CAP <mb> / CU_POOL_STATS: bounded, reclaimable cu_pool. */
static void rt_handle_cu_pool(RtState *st, int fd, uint64_t req_id, int64_t vid, char **toks, int ntoks) {
    uint64_t ca[10] = {0};
    bool stats = (vid == 8), cap = (vid == 7);
    if (w7_parse_ctrl(vid, toks, ntoks, ca) != 1) {
        send_err(fd, req_id, 0, "ERR_PARSE",
                 stats ? "CU_POOL_STATS takes no arguments"
                       : cap ? "CU_POOL_CAP expects a MiB count (0 = unbounded)"
                             : "CU_POOL_TRIM expects an optional target MiB count");
        return;
    }
    if (!stats && st->is_cuda && st->cu.is_capturing) {
        send_err(fd, req_id, 0, "ERR_CAPTURE", "cu_pool trims are not allowed during CUDA Graph capture");
        return;
    }
    uint64_t mb = ca[0];
    size_t freed = 0, before = st->cu_pool_bytes;
    bool joined = true;
    if (cap) {
        joined = rt_ctx_set_pool_cap_mb(st, mb);
        freed = before > st->cu_pool_bytes ? before - st->cu_pool_bytes : 0;
    } else if (!stats) {
        freed = rt_ctx_trim_pool(st, (size_t)(mb << 20), &joined);
    }
    if (st->poisoned || !joined) {
        send_err(fd, req_id, 0, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_DIST_TIMEOUT",
                 "stream join before the pool trim failed; nothing was freed");
        return;
    }
    rt_cu_pool_reply(st, fd, req_id, freed);
}

/* CR11-W5 end */

/* Out-of-line INFO handler so its PATH_MAX * 2 + 4096 reply buffer does not inflate handle_line. */
RT_NOINLINE static void rt_handle_info_verb(RtState *st, int fd, uint64_t req_id) {
    char payload[PATH_MAX * 2 + 4096];
    const RtLlama3Model *model = st->llama3_model;
    size_t vram_free = 0, vram_total = 0;
    if (st->is_cuda && st->cu.cuMemGetInfo_v2 && !st->cu.is_capturing) {
        (void)st->cu.cuMemGetInfo_v2(&vram_free, &vram_total);
    }
    const char *cp_ac_env = getenv("ALIEN_ML_CP_AC");
    int cp_ac_mode = (cp_ac_env && strcmp(cp_ac_env, "0") == 0) ? 0 :
                     (cp_ac_env && strcmp(cp_ac_env, "1") == 0) ? 1 : -1;
    unsigned int nccl_pg_mask = 0u;
    for (int i = 0; i < RT_MAX_DIST_GROUPS && i < 31; ++i) {
        if (rt_dist_group_live(i) && g_dist_groups[i].is_nccl && g_dist_groups[i].nccl_comm != NULL) {
            nccl_pg_mask |= (1u << (unsigned int)i);
        }
    }
    int live_graphs = 0;
    for (int g = 1; g < RT_MAX_CGRAPHS; ++g) live_graphs += st->cgraphs[g].in_use ? 1 : 0;
    int dyn_tables = rt_dyn_emb_active_count();
    size_t dyn_bytes = rt_dyn_emb_active_bytes();
    int fa4_ready = 0;
    uint64_t fa4_fwd_bf16 = 0, fa4_fwd_fp8 = 0, fa4_bwd_bf16 = 0, fa4_fwd_b256 = 0;
    rt_fa4_sm100_info(st, &fa4_ready, &fa4_fwd_bf16, &fa4_fwd_fp8, &fa4_bwd_bf16, &fa4_fwd_b256);
    /* CR11-W5: pool / patch counters go before the two trailing path fields clients parse last. */
    char cg_pool[768] = {0}, f_batch[32], f_ctrl[32], f_load[32];
    rt_info_append_cg_pool(st, cg_pool, sizeof(cg_pool));
    snprintf(f_batch, sizeof(f_batch), "%.6f", st->last_batch_ms);
    snprintf(f_ctrl, sizeof(f_ctrl), "%.0f", model ? model->control_ms * 1000.0 : 0.0);
    snprintf(f_load, sizeof(f_load), "%.1f", model ? model->load_ms : 0.0);
    char *svals[18] = {
        (char *)rt_mtl_backend_name(st), (char *)(st->device_name[0] ? st->device_name : "cpu"),
        (char *)((st->is_cuda && st->sm_arch[0]) ? st->sm_arch : "none"), f_batch,
        (char *)(st->cu.fn_fp8_lt_pack ? "native" : st->cu.fn_fp8_qgemm ? "portable" : "none"),
        (char *)rt_os_tname(g_osg.last_transport), (char *)(g_osg.last_reason[0] ? g_osg.last_reason : "none"),
        (char *)rt_llama3_mode_name(st), (char *)((model && model->mode_reason[0]) ? model->mode_reason : "none"),
        f_ctrl, (char *)((model && model->oneshot_reason[0]) ? model->oneshot_reason : "none"),
        (char *)((model && model->gemm_name[0]) ? model->gemm_name : "none"), f_load,
        (char *)((model && model->rope_desc[0]) ? model->rope_desc : "none"),
        (char *)(model ? rt_l3t_kv_name(model->kv_dtype) : "none"), cg_pool, st->session_dir, st->cache_dir
    };
#if defined(__AVX512F__)
    int has_avx512 = 1;
#else
    int has_avx512 = 0;
#endif
    uint64_t iv[93] = {
        (uint64_t)(int64_t)(st->is_cuda ? st->device_id : 0),
        (uint64_t)(int64_t)((st->is_cuda && st->cublas.loaded) ? 1 : 0),
        (uint64_t)(int64_t)((st->is_cuda && st->cublas.loaded && st->cublas.cublasGemmEx && st->cublas.cublasGemmStridedBatchedEx) ? 1 : 0),
        (uint64_t)(int64_t)(st->active_handles + dyn_tables), (uint64_t)(int64_t)dyn_tables,
        (uint64_t)(int64_t)st->active_blobs, (uint64_t)(int64_t)st->epoch_depth,
        (uint64_t)(st->active_bytes + dyn_bytes), (uint64_t)dyn_bytes, (uint64_t)st->peak_bytes,
        (uint64_t)st->cu_pool_bytes, st->cuda_allocs, st->cuda_reuses, st->cuda_launches, st->cuda_syncs,
        st->cublas_calls, st->lt_tune_scratch_allocs, (uint64_t)(int64_t)fa4_ready,
        fa4_fwd_bf16 + fa4_fwd_fp8 + fa4_bwd_bf16, fa4_fwd_bf16, fa4_fwd_fp8, fa4_bwd_bf16, fa4_fwd_b256,
        rt_fa4_sm100_cg2_launches(st), rt_fa4_sm100_fp8_cg2_launches(st),
        st->cu.hsoc_fa3_bf16_launches, st->cu.hsoc_fa3_fp8_launches, st->cu.hsoc_gg_launches, st->cu.hsoc_rms_launches,
        st->cu.legacy_fa3_bf16_launches, st->cu.legacy_fa3_fp8_launches, st->cu.legacy_gg_tma_launches, st->cu.legacy_gg_fb_launches,
        st->cu.splitk.gqa16_launches, (uint64_t)(int64_t)((st->cu.flash.bwd_v2_fn[0] && st->cu.flash.bwd_v2_fn[1]) ? 1 : 0),
        st->cu.flash.bwd_v2_launches, st->cu.flash.det_launches, st->cu.xform_det_launches,
        (uint64_t)(int64_t)rt_sk_swiglu_avail(st), (uint64_t)(int64_t)rt_sk_swiglu_m32_avail(st),
        (uint64_t)(int64_t)rt_sk_swiglu_128x80_avail(st), rt_sk_swiglu_m32_hits(st), rt_sk_f32_inplace_hits(st),
        (uint64_t)(int64_t)rt_sk_f32_inplace_last_splitk(st), rt_lt_graph_ws_recycled(st),
        (uint64_t)vram_free, (uint64_t)vram_total, (uint64_t)(int64_t)cp_ac_mode, (uint64_t)nccl_pg_mask,
        (uint64_t)(int64_t)(st->cu.is_capturing ? 1 : 0), (uint64_t)(int64_t)live_graphs,
        (uint64_t)(int64_t)(st->deterministic ? 1 : 0), (uint64_t)(int64_t)st->cublas.n_ws,
        g_fx.colls, g_fx.coll_ns, g_fx.n_inline, g_fx.n_hdr, g_fx.n_trusted, g_fx.n_audit_notes, g_fx.n_lane_audits,
        g_dg.n_captured, g_dg.n_replays, g_dg.n_replay_colls, g_dg.replay_ns,
        g_osg.n_captured, g_osg.n_replay_colls, (uint64_t)(int64_t)rt_os_ready_groups(),
        g_osg.n_errors, g_osg.last_drain_us, (uint64_t)(int64_t)g_os_n_parked,
        g_osg.n_ts_captured, g_osg.n_ts_captured, (uint64_t)g_osg.ts_env_bytes,
        g_hrg.n_colls, g_hrg.n_bytes, g_hrg.n_chunks, g_hrg.n_fallbacks, (uint64_t)g_hrg.env_bytes,
        model ? model->step_replays : 0u, (uint64_t)(model ? model->oneshot_req : (int64_t)0),
        (uint64_t)(int64_t)(model ? model->spec : 0),
        /* CR1-W3 begin */
        st->host_allocs, st->arena_slot_reuses, (uint64_t)st->arena_total_bytes,
        /* CR1-W3 end */
        (uint64_t)st->host_pool_bytes, (uint64_t)(int64_t)(st->is_cuda ? 0 : 1),
        (uint64_t)(int64_t)has_avx512, (uint64_t)(int64_t)RT_CPU_HAS_AVX512_BF16, st->qd_fast_hits,
        /* CR1-W2 begin */
        (uint64_t)(int64_t)rt_pool_default_threads(&st->pool), (uint64_t)(int64_t)(st->pool.initialized ? st->pool.nthreads : 0),
        (uint64_t)rt_tbe_scratch_bytes(st), (uint64_t)rt_qgemm_scratch_bytes(st)
        /* CR1-W2 end */
    };
    payload[0] = '\0';
    W7TokBuf stb;
    if (w7_pack_toks(&stb, svals, 18)) {
        (void)w7rt_fmt_info_payload((uint8_t *)payload, (int64_t)sizeof(payload),
                                    (const uint8_t *)iv, (int64_t)sizeof(iv),
                                    stb.ptr, (int64_t)stb.len, (const uint8_t *)stb.meta, 18 * 8);
        w7_tokbuf_free(&stb);
    }
#ifdef ALIEN_ML_WITH_VULKAN
    rt_vk_append_info(st, payload, sizeof(payload));
#endif
    send_ok(fd, req_id, payload);
}

static bool rt_download_to_blob(RtState *st, int fd, uint64_t req_id, RtSlot *s, bool inline_tag) {
    char errbuf[256];
    RtBlob *b = rt_blob_alloc(st, s->nbytes, errbuf, sizeof(errbuf));
    if (!b) return rt_ret_err(fd, req_id, "ERR_IO", errbuf);
    int fl = O_WRONLY | O_TRUNC | O_NOFOLLOW | O_CLOEXEC | (inline_tag ? 0 : O_NONBLOCK);
    int bfd = openat(st->dir_fd, b->name, fl);
    if (bfd < 0) {
        rt_blob_unlink(st, b);
        return rt_ret_err(fd, req_id, "ERR_IO", "failed to open download blob");
    }
    bool wok = true, sigbus = false;
    if (s->is_cuda) wok = rt_cuda_download_to_fd(st, s->dev_ptr, s->nbytes, bfd);
    else if (s->nbytes > 0) wok = s->is_mmap ? rt_write_mmap_to_fd(bfd, s->host_ptr, s->nbytes, &sigbus)
                                             : rt_write_file_all(bfd, s->host_ptr, s->nbytes);
    close(bfd);
    if (!wok) {
        rt_blob_unlink(st, b);
        return rt_ret_err(fd, req_id, s->is_cuda ? "ERR_CUDA" : "ERR_IO",
                          sigbus ? "DOWNLOAD mmap I/O error (SIGBUS: backing file truncated)" : "download write failed");
    }
    char payload[PATH_MAX + 96];
    snprintf(payload, sizeof(payload), "%s%" PRIu64 " %s %zu", inline_tag ? "BLOB " : "", b->id, b->path, s->nbytes);
    send_ok(fd, req_id, payload);
    return true;
}

/* Out-of-line blob / inline upload / download / SHM_INIT handlers so their PATH_MAX and 4 KiB
 * buffers never inflate handle_line's stack frame on tight pthread stacks. */
RT_NOINLINE static bool rt_handle_io_verbs(RtState *st, int fd, uint64_t req_id,
                                           int64_t vid, char **toks, int ntoks) {
#define R_ERR(c, m) rt_ret_err(fd, req_id, (c), (m))
    uint64_t ca[10] = {0};
    if (vid == 38) {
        if (st->shm_active) return R_ERR("ERR_INVALID_ARG", "SHM_INIT cannot be called while SHM is active");
        if (w7_parse_ctrl(38, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "SHM_INIT expects optional cap_bytes");
        char errbuf[256] = {0}, payload[PATH_MAX + 64];
        if (!rt_shm_init(st, ca[1] ? ca[0] : RT_SHM_DEFAULT_CAP, errbuf, sizeof(errbuf))) return R_ERR("ERR_IO", errbuf);
        snprintf(payload, sizeof(payload), "SHM %s %zu", st->shm_path, st->shm_size);
        send_ok(fd, req_id, payload);
        return true;
    }
    if (vid == 4) {
        if (w7_parse_ctrl(4, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "BLOB_ALLOC expects nbytes");
        char errbuf[256], payload[PATH_MAX + 64];
        RtBlob *b = rt_blob_alloc(st, (size_t)ca[0], errbuf, sizeof(errbuf));
        if (!b) return R_ERR("ERR_IO", errbuf);
        snprintf(payload, sizeof(payload), "%" PRIu64 " %s", b->id, b->path);
        send_ok(fd, req_id, payload);
        return true;
    }
    if (vid == 45) {
        int64_t pr = w7_parse_ctrl(45, toks, ntoks, ca);
        if (pr == -2) return R_ERR("ERR_INVALID_ARG", "UPLOAD_INLINE size invalid or > 4096");
        if (pr != 1) return R_ERR("ERR_PARSE", "UPLOAD_INLINE expects dtype numel [hex]");
        RtDtype dt = (RtDtype)ca[0];
        int64_t numel = (int64_t)ca[1];
        size_t expected = (size_t)ca[2];
        const char *hex = (ntoks == 6) ? toks[5] : "";
        uint8_t tmp[4096];
        int64_t hr = w7rt_hex_decode((const uint8_t *)hex, (int64_t)strlen(hex), tmp, (int64_t)sizeof(tmp), (int64_t)expected);
        if (hr == 0) return R_ERR("ERR_INVALID_ARG", "UPLOAD_INLINE hex length mismatch");
        if (hr < 0) return R_ERR("ERR_PARSE", "UPLOAD_INLINE invalid hex byte");
        if (st->is_cuda && st->cu.is_capturing && !rt_cuda_upload_capturable(expected)) return R_ERR("ERR_CAPTURE", RT_CGRAPH_NO_UPLOAD);
        uint64_t h = 0;
        char errbuf[256];
        int slot = rt_alloc_slot_ex(st, dt, numel, false, &h, errbuf, sizeof(errbuf));
        if (slot < 0) return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", errbuf);
        RtSlot *s = &st->slots[slot];
        if (expected > 0) {
            if (s->is_cuda) {
                if (rt_cuda_upload_bytes_cap_safe(st, s->dev_ptr, tmp, expected) != CUDA_SUCCESS) {
                    rt_free_slot_idx(st, slot);
                    return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA", "cuMemcpyHtoD_v2 failed");
                }
            } else {
                memcpy(s->host_ptr, tmp, expected);
            }
        }
        send_ok_u64(fd, req_id, h);
        return true;
    }
    if (vid == 11) {
        if (w7_parse_ctrl(11, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "DOWNLOAD_INLINE expects handle");
        RtSlot *s = rt_lookup_any(st, ca[0]);
        if (!s) return R_ERR("ERR_STALE_HANDLE", "stale handle");
        if (s->nbytes <= 512u) {
            if (s->is_cuda) {
                CUresult sr = rt_cuda_sync(st);
                if (sr != CUDA_SUCCESS) {
                    bool cap = (sr == CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED);
                    return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : (cap ? "ERR_INVALID_ARG" : "ERR_DIST_TIMEOUT"),
                                 st->poisoned ? "cuStreamSynchronize before download failed"
                                              : (cap ? "DOWNLOAD_INLINE is not allowed during CUDA Graph capture"
                                                     : "nccl_comm_stream drain timed out before download"));
                }
            }
            uint8_t tmp[512];
            const uint8_t *src = (const uint8_t *)s->host_ptr;
            if (s->nbytes > 0) {
                if (s->is_cuda) {
                    if (st->cu.cuMemcpyDtoH_v2(tmp, s->dev_ptr, s->nbytes) != CUDA_SUCCESS) return R_ERR("ERR_CUDA", "cuMemcpyDtoH_v2 failed");
                    src = tmp;
                } else if (s->is_mmap) {
                    if (!rt_memcpy_sigbus_guarded(tmp, s->host_ptr, s->nbytes)) {
                        return R_ERR("ERR_IO", "DOWNLOAD_INLINE mmap I/O error (SIGBUS: backing file truncated)");
                    }
                    src = tmp;
                }
            }
            char payload[512 * 2 + 48];
            payload[0] = '\0';
            (void)w7rt_fmt_download_inline(src ? src : tmp, (int64_t)s->nbytes, (int64_t)s->nbytes,
                                           (uint8_t *)payload, (int64_t)sizeof(payload));
            send_ok(fd, req_id, payload);
            return true;
        }
        return rt_download_to_blob(st, fd, req_id, s, true);
    }
    if (vid == 44) {
        if (w7_parse_ctrl(44, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "UPLOAD expects blob_id dtype numel");
        RtBlob *b = rt_blob_find(st, ca[0]);
        if (!b) return R_ERR("ERR_INVALID_ARG", "unknown blob_id");
        int ufd = openat(st->dir_fd, b->name, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
        rt_blob_unlink(st, b);
        if (ufd < 0) return R_ERR("ERR_IO", "failed to open upload blob");
        struct stat usb;
        if (fstat(ufd, &usb) != 0 || !S_ISREG(usb.st_mode) || usb.st_size < 0 ||
            (uint64_t)usb.st_size > RT_MAX_TENSOR_BLOB_BYTES) {
            close(ufd);
            return R_ERR("ERR_IO", "failed to stat upload blob");
        }
        size_t len = (size_t)usb.st_size;
        if (ca[3] == UINT64_MAX || (uint64_t)len != ca[3]) { close(ufd); return R_ERR("ERR_INVALID_ARG", "upload byte size mismatch"); }
        if (st->is_cuda && st->cu.is_capturing && !rt_cuda_upload_capturable(len)) { close(ufd); return R_ERR("ERR_CAPTURE", RT_CGRAPH_NO_UPLOAD); }
        uint64_t h = 0;
        char errbuf[256];
        int slot = rt_alloc_slot_ex(st, (RtDtype)ca[1], (int64_t)ca[2], false, &h, errbuf, sizeof(errbuf));
        if (slot < 0) { close(ufd); return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM", errbuf); }
        RtSlot *s = &st->slots[slot];
        bool cuda_err = false;
        bool uok = (len == 0) ? true
                              : (s->is_cuda ? rt_cuda_upload_from_fd(st, s->dev_ptr, len, ufd, &cuda_err)
                                            : rt_read_fd_exact(ufd, s->host_ptr, len));
        close(ufd);
        if (!uok) {
            rt_free_slot_idx(st, slot);
            return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : (cuda_err ? "ERR_CUDA" : "ERR_IO"),
                         cuda_err ? "cuMemcpyHtoD_v2 failed" : "upload read failed");
        }
        send_ok_u64(fd, req_id, h);
        return true;
    }
    if (vid == 10) {
        if (w7_parse_ctrl(10, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "DOWNLOAD expects handle");
        RtSlot *s = rt_lookup_any(st, ca[0]);
        if (!s) return R_ERR("ERR_STALE_HANDLE", "stale handle");
        return rt_download_to_blob(st, fd, req_id, s, false);
    }
    if (vid == 5) {
        if (w7_parse_ctrl(5, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "BLOB_ACK expects blob_id");
        RtBlob *b = rt_blob_find(st, ca[0]);
        if (!b) return R_ERR("ERR_INVALID_ARG", "unknown blob_id");
        rt_blob_unlink(st, b);
        send_ok(fd, req_id, NULL);
        return true;
    }
    return false;
#undef R_ERR
}

/* Out-of-line KERNEL_LIST / KERNEL_LOAD / KERNEL_LAUNCH handlers so their kargs/aliases arrays
 * never inflate handle_line's stack frame. */
RT_NOINLINE static bool rt_handle_kernel_verbs(RtState *st, int fd, uint64_t req_id,
                                               int64_t vid, char **toks, int ntoks) {
#define E_BUF errcode, errbuf, sizeof(errbuf)
#define R_ERR(c, m) rt_ret_err(fd, req_id, (c), (m))
    if (vid == 20) {
        if (ntoks != 3) return R_ERR("ERR_PARSE", "KERNEL_LIST takes no args");
        /* Each loaded PTX kernel contributes the legacy `name=kid` token (parsed by
         * rt-kernel-list) followed by a full signature token
         *   @kid:nparams:bx:by:bz:smem:aliases:code_sha:name
         * where nparams counts the .entry params including a checked-mode error flag (-1 when
         * unknown), aliases is the alias count followed by `,ro.mut` per declared pair, and
         * code_sha is the sha256 of the loaded PTX text. The name goes last so any non-space
         * byte in it stays unambiguous. A by-name cache (exec_rt) must match the whole
         * signature, so a same-named checked, custom, or differently shaped kernel can never
         * stand in for the kernel it expects. */
        enum { RT_KLIST_ENTRY_MAX = 640 };
        size_t count = 0;
        for (int i = 1; i < RT_MAX_KERNELS; ++i) {
            const RtKernel *k = &st->kernels[i];
            if (k->in_use && k->is_ptx && k->name[0] != '\0') count++;
        }
        size_t cap = count * RT_KLIST_ENTRY_MAX + 1;
        char *klist_buf = malloc(cap);
        if (!klist_buf) return R_ERR("ERR_OOM", "KERNEL_LIST reply buffer");
        size_t pos = 0;
        klist_buf[0] = '\0';
        for (int i = 1; i < RT_MAX_KERNELS; ++i) {
            const RtKernel *k = &st->kernels[i];
            if (!k->in_use || !k->is_ptx || k->name[0] == '\0') continue;
            int64_t w = w7rt_fmt_kernel_list_entry(
                (uint8_t *)(klist_buf + pos), (int64_t)(cap - pos),
                (const uint8_t *)k->name, (int64_t)strlen(k->name),
                (const uint8_t *)k->code_sha, (int64_t)strlen(k->code_sha),
                (const uint8_t *)k->aliases, (int64_t)sizeof(k->aliases),
                (int64_t)i, (int64_t)k->ptx_nparams, (int64_t)k->bx, (int64_t)k->by,
                (int64_t)k->bz, (int64_t)k->smem_bytes, (int64_t)k->naliases, pos == 0 ? 0 : 1);
            if (w < 0) {
                /* Never send a truncated (and possibly misnumbered) entry. */
                free(klist_buf);
                return R_ERR("ERR_INTERNAL", "KERNEL_LIST overflow");
            }
            pos += (size_t)w;
        }
        send_ok(fd, req_id, klist_buf);
        free(klist_buf);
        return true;
    }
    if (vid == 21) {
        W7TokBuf tb;
        W7KernLoadReq kl;
        RtAlias aliases[RT_MAX_ALIASES];
        int64_t kr = w7_pack_toks(&tb, toks, ntoks)
                         ? w7rt_parse_kernel_load(tb.ptr, (int64_t)tb.len, (const uint8_t *)tb.meta,
                                                  (int64_t)ntoks * 8, (int64_t)ntoks,
                                                  (uint8_t *)&kl, (int64_t)sizeof(kl),
                                                  (uint8_t *)aliases, (int64_t)sizeof(aliases))
                         : -1;
        w7_tokbuf_free(&tb);
        if (kr == -8) return R_ERR("ERR_UNSUPPORTED", "KERNEL_LOAD DYN_SMEM requires a PTX kernel");
        if (kr == -7 || kr == -11) return R_ERR("ERR_INVALID_ARG", "KERNEL_LOAD dims or DYN_SMEM out of u32 range");
        if (kr != 1 && kr != -12) return R_ERR("ERR_PARSE", "bad KERNEL_LOAD args");
        bool is_ptx = kl.is_ptx != 0;
        const char *kname = toks[4];
        if (is_ptx && st->cu.is_capturing) return R_ERR("ERR_CAPTURE", "cannot load PTX during capture");
        if (strlen(kname) >= sizeof(st->kernels[0].name)) return R_ERR("ERR_INVALID", "invalid kernel_load args");
        if (is_ptx && (!st->is_cuda || !st->cu.loaded)) return R_ERR("ERR_NO_CUDA", "PTX kernel requires CUDA");
        if (kr == -12) return R_ERR("ERR_PARSE", "bad code blob_id");
        RtBlob *b = rt_blob_find(st, kl.blob_id);
        if (!b) return R_ERR("ERR_INVALID_ARG", "unknown code blob_id");
        uint8_t *code = NULL;
        size_t code_len = 0;
        bool ok = rt_read_file_all(st->dir_fd, b->name, &code, &code_len);
        rt_blob_unlink(st, b);
        if (!ok) return R_ERR("ERR_IO", "failed to read code blob");
        char errcode[64] = {0}, errbuf[256] = {0};
        int kid = rt_kernel_load(st, is_ptx, kname, (uint32_t)kl.bx, (uint32_t)kl.by, (uint32_t)kl.bz,
                                 (uint32_t)kl.smem, (uint32_t)kl.dyn_smem, (int)kl.naliases, aliases, code, code_len, E_BUF);
        free(code);
        if (kid < 0) return R_ERR(errcode[0] ? errcode : "ERR_COMPILE", errbuf);
        send_ok_u64(fd, req_id, (uint64_t)kid);
        return true;
    }
    if (vid == 22) {
        uint32_t eflag = 0;
        char errcode[64] = {0}, errbuf[256] = {0};
        if (!rt_exec_kernel_launch_common(st, toks, ntoks, 3, RT_MAX_KERNEL_ARGS, false, NULL, 0,
                                          !st->cu.is_capturing, &eflag, NULL, E_BUF)) {
            return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_INTERNAL"), errbuf);
        }
        send_ok_u64(fd, req_id, (uint64_t)eflag);
        return true;
    }
    return false;
#undef R_ERR
#undef E_BUF
}

/* Out-of-line PLAN_* / DIST_* / TBE_* handlers so their per-branch error and reply buffers never
 * accumulate in handle_line's stack frame under GCC -O1/-O2 or Clang -O2. */
RT_NOINLINE static bool rt_handle_plan_dist_tbe_verbs(RtState *st, int fd, uint64_t req_id,
                                                      int64_t vid, const char *verb, char **toks, int ntoks) {
#define E_BUF errcode, errbuf, sizeof(errbuf)
#define R_ERR(c, m) rt_ret_err(fd, req_id, (c), (m))
    uint64_t ca[10] = {0};
    if (vid == 3) {
        if (w7_parse_ctrl(3, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "BATCH_RUN expects blob_id");
        handle_batch_run(st, fd, req_id, ca[0]);
        return true;
    }
    if (vid == 29) {
        if (w7_parse_ctrl(29, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "PLAN_CREATE expects blob_id");
        RtBlob *b = rt_blob_find(st, ca[0]);
        if (!b) return R_ERR("ERR_INVALID_ARG", "unknown plan blob_id");
        uint8_t *raw = NULL;
        size_t raw_len = 0;
        bool ok = rt_read_file_all(st->dir_fd, b->name, &raw, &raw_len);
        rt_blob_unlink(st, b);
        if (!ok || !raw || raw_len == 0) { free(raw); return R_ERR("ERR_IO", "failed to read plan blob"); }
        int plan_id = 0, failed_at = 0;
        char errcode[64] = {0}, errbuf[256] = {0};
        bool created = rt_plan_create_buf(st, (char *)raw, raw_len, &plan_id, &failed_at, E_BUF);
        free(raw);
        if (!created) { send_err(fd, req_id, failed_at, errcode[0] ? errcode : "ERR_PARSE", errbuf); return true; }
        send_ok_u64(fd, req_id, (uint64_t)(uint32_t)plan_id);
        return true;
    }
    if (vid == 31) {
        RtCompiledPlan *pl = NULL;
        if (w7_parse_ctrl(31, toks, ntoks, ca) != 1 || !(pl = rt_plan_lookup(st, (int)(int64_t)ca[0]))) return R_ERR("ERR_INVALID_ARG", "unknown plan_id");
        int plan_id = (int)(int64_t)ca[0];
        if ((st->cu.is_capturing || st->cu.capture_stuck) && rt_plan_holds_cuda(pl)) {
            /* Releasing the plan's own CUDA Graph resources would free or destroy them mid-capture. */
            return R_ERR("ERR_CAPTURE", "PLAN_FREE of a plan that owns a CUDA Graph is not allowed during CUDA Graph capture");
        }
        st->plans[plan_id & (RT_MAX_PLANS - 1)] = NULL;
        st->plan_mmap[plan_id & (RT_MAX_PLANS - 1)].plan_id = 0;
        /* CR9-W3: a failed join of an async replay quarantines the plan's device memory. */
        if (!rt_plan_free_with_cg(st, pl)) return R_ERR("ERR_SESSION_POISONED", "session poisoned; plan CUDA Graph storage quarantined");
        send_ok(fd, req_id, NULL);
        return true;
    }
    /* CR11-W5: PLAN_CG_PATCH, CU_POOL_TRIM, CU_POOL_CAP, CU_POOL_STATS. */
    if (vid == 33) { rt_handle_plan_cg_patch(st, fd, req_id, toks, ntoks); return true; }
    if (vid == 6 || vid == 7 || vid == 8) { rt_handle_cu_pool(st, fd, req_id, vid, toks, ntoks); return true; }
    if (vid == 32) {
        RtCompiledPlan *pl = NULL;
        if (w7_parse_ctrl(32, toks, ntoks, ca) != 1 || !(pl = rt_plan_lookup(st, (int)(int64_t)ca[0]))) return R_ERR("ERR_INVALID_ARG", "unknown plan_id");
        char payload[1024];
        rt_plan_info_payload(pl, payload, sizeof(payload));
        send_ok(fd, req_id, payload);
        return true;
    }
    if (verb[0] == 'D') {
        W7TokBuf dtb;
        W7DistReq dr;
        int64_t dk = w7_pack_toks(&dtb, toks, ntoks)
                         ? w7rt_parse_dist_rpc((const uint8_t *)verb, (int64_t)strlen(verb),
                                               dtb.ptr, (int64_t)dtb.len, (const uint8_t *)dtb.meta,
                                               (int64_t)ntoks * 8, (int64_t)ntoks, (uint8_t *)&dr, (int64_t)sizeof(dr))
                         : -1;
        w7_tokbuf_free(&dtb);
        if (dk < 0) return R_ERR("ERR_PARSE", "bad DIST_* args");
        if (dk > 0) {
            char errcode[64] = {0}, errbuf[256] = {0};
            uint64_t out_h = 0;
            if (dk == 1) {
                if (rt_handle_is_mmap(st, dr.h0)) return R_ERR("ERR_INVALID_ARG", RT_MMAP_OP_ERR);
                if (!rt_dist_all_to_all(st, (int)dr.pg_id, dr.seq_num, dr.h0, &out_h, E_BUF)) return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
                send_ok_u64(fd, req_id, out_h);
                return true;
            }
            if (dk == 2) {
                if (!rt_dist_init(st, (int)dr.pg_id, (int)dr.a0, (int)dr.a1, toks[6], toks[7], (int)dr.a2, toks[9], (int)dr.seq_num, E_BUF)) {
                    return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
                }
                send_ok_u64(fd, req_id, (uint64_t)(uint32_t)dr.pg_id);
                return true;
            }
            if (dk == 3) {
                if (rt_handle_is_mmap(st, dr.h0) || rt_handle_is_mmap(st, dr.h1)) return R_ERR("ERR_INVALID_ARG", RT_MMAP_OP_ERR);
                RtSlot *in = rt_lookup_handle(st, dr.h0), *out = rt_lookup_handle(st, dr.h1);
                if (!in || !out) return R_ERR("ERR_INVALID_ARG", "invalid DIST_ALLREDUCE_SLICE slots or range");
                if (dr.red_op < 0) return R_ERR("ERR_INVALID_ARG", "unsupported DIST_ALLREDUCE_SLICE op");
                uint64_t ptrs[2] = {0, 0};
                int64_t sv = w7rt_dist_slice_validate(in->is_cuda ? 1 : 0, out->is_cuda ? 1 : 0,
                                                      (int64_t)in->dtype, (int64_t)out->dtype,
                                                      (int64_t)in->dev_ptr, (int64_t)out->dev_ptr,
                                                      in->numel, out->numel, dr.a0, dr.a1, (uint8_t *)ptrs, 16);
                if (sv == 0) return R_ERR("ERR_INVALID_ARG", "invalid DIST_ALLREDUCE_SLICE slots or range");
                if (sv == -2) return R_ERR("ERR_INVALID_ARG", "DIST_ALLREDUCE_SLICE byte range overflow");
                if (sv != 1) return R_ERR("ERR_INVALID_ARG", "DIST_ALLREDUCE_SLICE: partially overlapping slices");
                CUdeviceptr ip = (CUdeviceptr)ptrs[0], op = (CUdeviceptr)ptrs[1];
                if (st->cu.is_capturing) {
                    if (!rt_dist_graph_capture_allreduce_ptr(st, (int)dr.pg_id, dr.seq_num, (int)dr.red_op, ip, op, dr.a1, in->dtype, E_BUF)) {
                        return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
                    }
                } else {
                    RtDistGroup *pg = rt_dist_get_group((int)dr.pg_id, E_BUF);
                    ncclDataType_t ndt = ncclFloat32;
                    if (!pg || !pg->is_nccl || !pg->nccl_comm || !rt_dtype_to_nccl(in->dtype, &ndt)) {
                        return R_ERR(errcode[0] ? errcode : "ERR_INVALID_ARG",
                                     errbuf[0] ? errbuf : "DIST_ALLREDUCE_SLICE requires an active NCCL group and valid dtype");
                    }
                    ncclRedOp_t nop = (dr.red_op == 0) ? ncclSum : (dr.red_op == 1 ? ncclAvg : ncclMax);
                    DistPreflight npf = { (int)dr.pg_id, 1, dr.seq_num, dr.a1, (int32_t)in->dtype, (int)dr.red_op };
                    if (!dist_nccl_preflight(st, pg, &npf, true, NULL, E_BUF)) return R_ERR(errcode[0] ? errcode : "ERR_DIST_NCCL", errbuf);
                    if (dr.a1 > 0 && g_nccl.ncclAllReduce((const void *)(uintptr_t)ip, (void *)(uintptr_t)op,
                                                          (size_t)dr.a1, ndt, nop, pg->nccl_comm, st->cu.stream) != ncclSuccess) {
                        rt_nccl_abort_comm(pg);
                        return R_ERR("ERR_DIST_NCCL", "DIST_ALLREDUCE_SLICE ncclAllReduce failed");
                    }
                    if (!dist_nccl_wait(st, pg, "ncclAllReduce", E_BUF)) return R_ERR(errcode[0] ? errcode : "ERR_DIST_NCCL", errbuf);
                }
                send_ok_u64(fd, req_id, dr.h1);
                return true;
            }
            if (dk == 4 || dk == 5 || dk == 6 || dk == 7) {
                uint64_t into_h = dr.has_h1 ? dr.h1 : 0u;
                if (rt_handle_is_mmap(st, dr.h0) || (into_h && rt_handle_is_mmap(st, into_h))) return R_ERR("ERR_INVALID_ARG", RT_MMAP_OP_ERR);
                bool ok = (dk == 4) ? rt_dist_allreduce_into(st, (int)dr.pg_id, dr.seq_num, toks[5], dr.h0, into_h, &out_h, E_BUF)
                        : (dk == 5) ? rt_dist_allgather_into(st, (int)dr.pg_id, dr.seq_num, dr.h0, into_h, &out_h, E_BUF)
                        : (dk == 6) ? rt_dist_reducescatter_into(st, (int)dr.pg_id, dr.seq_num, toks[5], dr.h0, into_h, &out_h, E_BUF)
                                    : rt_dist_broadcast_into(st, (int)dr.pg_id, dr.seq_num, (int)dr.a0, dr.h0, into_h, &out_h, E_BUF);
                if (!ok) return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
                send_ok_u64(fd, req_id, out_h);
                return true;
            }
            if (dk == 8) {
                if (!rt_dist_barrier(st, (int)dr.pg_id, dr.seq_num, E_BUF)) return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
                send_ok(fd, req_id, NULL);
                return true;
            }
            if (st->llama3_model && st->llama3_model->pg_id == (int)dr.pg_id) return R_ERR("ERR_INVALID_ARG", "close the Llama-3 model before destroying its group");
            if (!dist_reject_capture(st, E_BUF)) rt_cuda_streams_sync_comm(st);
            if (!rt_dist_destroy(st, (int)dr.pg_id, E_BUF)) return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
            send_ok(fd, req_id, NULL);
            return true;
        }
    }
    if (verb[0] == 'T') {
        if (st->is_cuda && ((strcmp(verb, "TBE_BWD_ADAGRAD") == 0 && ntoks == 25) || (strcmp(verb, "TBE_FWD") == 0 && ntoks == 14))) return false;
        W7TokBuf ttb;
        W7TbeReq tr;
        int64_t tk = w7_pack_toks(&ttb, toks, ntoks)
                         ? w7rt_parse_tbe_rpc((const uint8_t *)verb, (int64_t)strlen(verb),
                                              ttb.ptr, (int64_t)ttb.len, (const uint8_t *)ttb.meta,
                                              (int64_t)ntoks * 8, (int64_t)ntoks, (uint8_t *)&tr, (int64_t)sizeof(tr))
                         : -1;
        w7_tokbuf_free(&ttb);
        if (tk < 0) return R_ERR("ERR_PARSE", "bad TBE_* args");
        if (tk == 5 || tk == 6) {
            float lr = 0.0f, eps = 0.0f;
            if (tk == 5 && (!rt_ext_parse_f32(toks[23], &lr) || !rt_ext_parse_f32(toks[24], &eps))) {
                return R_ERR("ERR_PARSE", "TBE_BWD_ADAGRAD expects 22 args");
            }
            return R_ERR("ERR_INVALID_ARG", "CUDA TBE requires CUDA backend");
        }
        if (tk == 1 || tk == 2) {
            RtSlot *spsw = NULL;
            if (tr.has_psw) {
                spsw = rt_lookup_handle(st, tr.h[6]);
                if (!spsw) return R_ERR("ERR_STALE_HANDLE", "stale TBE_BWD_ADAGRAD psw handle");
            }
            AlienArg lr_a, eps_a, wd_a;
            if (!rt_parse_scalar_val(DT_F64, toks[13], &lr_a) ||
                !rt_parse_scalar_val(DT_F64, toks[14], &eps_a) ||
                !rt_parse_scalar_val(DT_F64, toks[15], &wd_a)) return R_ERR("ERR_PARSE", "bad TBE_BWD_ADAGRAD scalar args");
            RtSlot *sw = rt_lookup_handle(st, tr.h[0]), *sa = rt_lookup_handle(st, tr.h[1]), *sd = rt_lookup_handle(st, tr.h[2]);
            if (!sw || !sa || !sd) return R_ERR("ERR_STALE_HANDLE", "stale TBE_BWD_ADAGRAD handle");
            uint64_t out_w_h = tr.h[0], out_acc_h = tr.h[1];
            int64_t active_rows = 0;
            int sr_mode = (tk == 2) ? (int)tr.iargs[5] : 0;
            char errcode[64] = {0}, errbuf[256] = {0};
            /* CR2-W3 begin */
            if (st->is_cuda) {
                if (!rt_cuda_tbe_bwd_direct(st, sw, sa, sd, rt_lookup_handle(st, tr.h[3]), rt_lookup_handle(st, tr.h[4]),
                                            rt_lookup_handle(st, tr.h[5]), spsw, tr.iargs[0], tr.iargs[1], tr.iargs[2],
                                            lr_a.val.f64, eps_a.val.f64, wd_a.val.f64, (int)tr.iargs[3], tr.iargs[4] != 0,
                                            sr_mode, &out_w_h, &out_acc_h, E_BUF)) {
                    return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_INTERNAL"), errbuf);
                }
            } else {
                bool ok = (tk == 2)
                              ? rt_op_tbe_bwd_adagrad_ex(st, sw, sa, sd, rt_lookup_handle(st, tr.h[3]), rt_lookup_handle(st, tr.h[4]),
                                                         rt_lookup_handle(st, tr.h[5]), spsw, tr.iargs[0], tr.iargs[1], tr.iargs[2],
                                                         lr_a.val.f64, eps_a.val.f64, wd_a.val.f64, (int)tr.iargs[3], tr.iargs[4] != 0,
                                                         sr_mode, tr.sr_seed, tr.sr_step, &out_w_h, &out_acc_h, &active_rows, E_BUF)
                              : rt_op_tbe_bwd_adagrad_core(st, sw, sa, sd, rt_lookup_handle(st, tr.h[3]), rt_lookup_handle(st, tr.h[4]),
                                                           rt_lookup_handle(st, tr.h[5]), spsw, tr.iargs[0], tr.iargs[1], tr.iargs[2],
                                                           lr_a.val.f64, eps_a.val.f64, wd_a.val.f64, (int)tr.iargs[3], tr.iargs[4] != 0,
                                                           &out_w_h, &out_acc_h, &active_rows, E_BUF);
                if (!ok) return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
            }
            /* CR2-W3 end */
            send_ok_u64_pair(fd, req_id, out_w_h, out_acc_h);
            return true;
        }
        if (tk == 3) {
            RtSlot *sw = rt_lookup_handle(st, tr.h[0]);
            if (!sw) return R_ERR("ERR_STALE_HANDLE", "stale TBE_QUANT_PACK handle");
            if (tr.err == -3) return R_ERR("ERR_INVALID_ARG", "TBE_QUANT_PACK format must be 4, 8, or fp8");
            uint64_t out_q_h = 0, out_p_h = 0;
            char errcode[64] = {0}, errbuf[256] = {0};
            /* CR2-W3 begin */
            bool packed = st->is_cuda
                              ? rt_cuda_op_tbe_quant_pack(st, sw, tr.iargs[0], tr.iargs[1], (int)tr.iargs[2], &out_q_h, &out_p_h, E_BUF)
                              : rt_op_tbe_quant_pack(st, sw, tr.iargs[0], tr.iargs[1], (int)tr.iargs[2], &out_q_h, &out_p_h, E_BUF);
            /* CR2-W3 end */
            if (!packed) return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
            send_ok_u64_pair(fd, req_id, out_q_h, out_p_h);
            return true;
        }
        if (tk == 4) {
            uint64_t out_h = 0;
            char errcode[64] = {0}, errbuf[256] = {0};
            if (!rt_op_tbe_mmap_open(st, toks[3], (RtDtype)tr.dtype, tr.iargs[0], tr.iargs[1] != 0, &out_h, E_BUF)) {
                return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
            }
            send_ok_u64(fd, req_id, out_h);
            return true;
        }
    }
    return false;
#undef R_ERR
#undef E_BUF
}

static bool handle_line(RtState *st, int fd, char *line) {
#define E_BUF errcode, errbuf, sizeof(errbuf)
#define R_ERR(c, m) rt_ret_err(fd, req_id, (c), (m))
#define V_IS(s) (strcmp(verb, (s)) == 0)
    /* CR11-W5: blocks that re-entered cu_pool without a free (a released CUDA Graph's pinned pool)
     * are brought back under the idle-byte cap before the next verb. */
    if (st->cu_pool_cap_bytes && st->cu_pool_bytes > st->cu_pool_cap_bytes) rt_cu_pool_enforce_cap(st);
    W7Header3 hdr;
    if (w7rt_parse_header3((uint8_t *)line, (int64_t)strlen(line), (uint8_t *)&hdr, (int64_t)sizeof(hdr)) != 1 || !(hdr.flags & 1)) {
        send_err(fd, 0, 0, "ERR_PARSE", "expected V1 <req_id> <VERB>");
        return true;
    }
    /* The wire session is bound for both socket/ring and in-process dispatch.
     * Only HYBRID_TBE_DENSE and HYBRID_TBE_PREFETCH (hdr.flags bit 2) preserve the dense-prefix producer fence. */
    if (g_wire_st && g_wire_st->hybrid_tbe_state && !(hdr.flags & 4)) ht_dense_invalidate(g_wire_st);
    if (!(hdr.flags & 2)) {
        send_err(fd, 0, 0, "ERR_PARSE", "invalid req_id");
        return true;
    }
    char *t0 = line + hdr.t0_off, *t1 = line + hdr.t1_off, *t2 = line + hdr.t2_off, *rest = line + hdr.rest_off;
    uint64_t req_id = hdr.req_id;
    const char *verb = t2;

    /* An in-process session has no SHM ring (its capture fields point at the caller's response buffer),
     * so every SHM_* verb is refused here whatever spelling of the request id reached the dispatcher. */
    if (st->is_inproc && (hdr.flags & 8)) return R_ERR("ERR_UNSUPPORTED", "SHM transport verbs are not available in-process");
    rt_bulk_stage_guard(st, verb);
    if (st->poisoned && !(hdr.flags & 16)) return R_ERR("ERR_SESSION_POISONED", "session is poisoned");
    if (st->cu.is_capturing && (hdr.flags & 32)) return R_ERR("ERR_CAPTURE", RT_CGRAPH_NO_DOWNLOAD);

    if ((verb[0] == 'P' || verb[0] == 'A') && pq_dispatch(st, fd, req_id, verb, rest)) return true;
    /* Only bulk verbs enter rt_bulk_dispatch: GCC inlines its handlers into a ~20 KiB frame that DIST_* / DOWNLOAD / DELETE must not pay. */
    if ((verb[0] == 'U' || verb[0] == 'D') &&
        (strncmp(verb, "UPLOAD_MULTI", 12) == 0 || strncmp(verb, "DOWNLOAD_MULTI", 14) == 0 || strcmp(verb, "UL_RUN_DL") == 0) &&
        rt_bulk_dispatch(st, fd, req_id, verb, rest)) return true;
    int64_t vid = w7rt_verb_dispatch_id((const uint8_t *)verb, hdr.t2_len);
    if (vid == 14) {
        handle_ext_multi(st, fd, req_id, t0, t1, rest);
        return true;
    }

    /* Fast dispatch for highest-frequency verbs before generic split_ws. */
    if (vid == 1 || vid == 46 || vid == 26 || vid == 27 || vid == 28) {
        RtDispatchScratch *ds = rt_disp_ensure_scratch(st);
        if (!ds) return R_ERR("ERR_OOM", "dispatch scratch allocation failed");
        char **ltoks = ds->line_toks;
        ltoks[0] = t0; ltoks[1] = t1; ltoks[2] = t2;
        int max_r = (vid == 1 || vid == 46) ? (RT_PLAN_MAX_IO + 13) : (RT_PLAN_MAX_IO * 2 + 13);
        int nr = split_ws_with_offs(rest, ltoks + 3, max_r, ds->split_offs, RT_PLAN_MAX_IO * 2 + 16);
        if (nr < 0) return R_ERR("ERR_PARSE", "command too many tokens");
        if (vid == 1 || vid == 46) handle_adamw_multi_step(st, fd, req_id, ltoks, 3 + nr, vid == 46);
        else if (vid == 28) rt_qd_plan_decode_greedy(st, fd, req_id, ltoks, 3 + nr);
        else {
            if (!rt_plan_check_mmap_allowed_ex(st, ltoks, 3 + nr, vid == 27 ? 5 : 6)) return R_ERR("ERR_INVALID_ARG", RT_MMAP_OP_ERR);
            if (vid == 27) handle_plan_profile(st, fd, req_id, ltoks, 3 + nr);
            else handle_plan_run(st, fd, req_id, ltoks, 3 + nr);
        }
        return true;
    }
    if (vid == 2) {
        handle_batch_run_buf(st, fd, req_id, rest, 0u, false, true);
        return true;
    }
    if (vid == 25) {
        send_ok(fd, req_id, "PONG");
        return true;
    }
    if (vid == 30) {
        size_t rlen = strlen(rest);
        for (size_t i = 0; i < rlen; ++i) {
            if (rest[i] == ';') rest[i] = '\n';
        }
        int plan_id = 0, failed_at = 0;
        char errcode[64] = {0}, errbuf[256] = {0};
        if (!rt_plan_create_buf(st, rest, rlen, &plan_id, &failed_at, E_BUF)) {
            send_err(fd, req_id, failed_at, errcode[0] ? errcode : "ERR_PARSE", errbuf);
            return true;
        }
        send_ok_u64(fd, req_id, (uint64_t)plan_id);
        return true;
    }
    if (vid == 18) {
        char *ftoks[2];
        uint64_t h = 0;
        if (split_ws(rest, ftoks, 2) != 1 || !rt_parse_u64(ftoks[0], &h)) return R_ERR("ERR_PARSE", "FREE expects 1 handle");
        if (rt_dyn_emb_try_free(st, h)) {
            send_ok(fd, req_id, NULL);
            return true;
        }
        RtSlot *fs = rt_lookup_any(st, h);
        if (!fs) return R_ERR("ERR_STALE_HANDLE", "stale handle");
        if (fs->is_cuda && st->cu.async_dma_pending && rt_cuda_async_dma_capture_state(st) > 0) {
            return R_ERR("ERR_CAPTURE", "FREE cannot drain pending async DMA while stream capture is active");
        }
        rt_free_slot_idx(st, rt_handle_slot(h));
        if (st->poisoned) return R_ERR("ERR_SESSION_POISONED", "cuStreamSynchronize failed during free");
        send_ok(fd, req_id, NULL);
        return true;
    }
    if (vid == 37) {
        /* Host-side O(1) slot metadata query (zero GPU sync, safe during CUDA Graph capture).
         * Accepts 1..16 handles and returns space-separated "<dtype>:<numel>" pairs. */
        char *stoks[17];
        int n = split_ws(rest, stoks, 17);
        if (n < 1 || n > 16) return R_ERR("ERR_PARSE", "SLOT_INFO expects 1..16 handles");
        uint32_t dts[16];
        int64_t nums[16];
        for (int i = 0; i < n; ++i) {
            uint64_t h = 0;
            if (!rt_parse_u64(stoks[i], &h)) return R_ERR("ERR_PARSE", "SLOT_INFO: bad handle");
            RtSlot *sl = rt_lookup_any(st, h);
            if (!sl) return R_ERR("ERR_STALE_HANDLE", "SLOT_INFO: stale handle");
            dts[i] = (uint32_t)sl->dtype;
            nums[i] = sl->numel;
        }
        char out[512];
        if (w7rt_fmt_slot_info((uint8_t *)out, (int64_t)sizeof(out),
                               (const uint8_t *)dts, (int64_t)(n * 4),
                               (const uint8_t *)nums, (int64_t)(n * 8), (int64_t)n) < 0) {
            return R_ERR("ERR_INTERNAL", "SLOT_INFO: reply overflow");
        }
        send_ok(fd, req_id, out);
        return true;
    }
    if (vid == 35) {
        if (st->is_cuda && !st->cu.is_capturing) {
            char c_ec[64] = {0}, c_eb[256] = {0};
            if (!rt_dist_sync_comm_streams(st, true, false, c_ec, c_eb, sizeof(c_eb))) return R_ERR(c_ec[0] ? c_ec : "ERR_DIST_TIMEOUT", c_eb);
        }
        if (st->is_cuda && rt_cuda_sync(st) != CUDA_SUCCESS) {
            return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : "ERR_INVALID_ARG",
                         st->poisoned ? "cuStreamSynchronize failed" : "SYNC is not allowed during CUDA Graph capture");
        }
        if (st->is_cuda) {
            char p_ec[64] = {0}, p_eb[256] = {0};
            rt_p2p_ar_on_stream_sync(st->cu.stream);
            if (!rt_p2p_ar_check_poison(st, p_ec, p_eb, sizeof(p_eb))) return R_ERR(p_ec, p_eb);
            if (!rt_dma_sync_all(st)) {
                return R_ERR(st->poisoned ? "ERR_SESSION_POISONED" : "ERR_DIST_TIMEOUT",
                             "SYNC: SHM DMA channel fault or CUDA stream error");
            }
        }
        if (!rt_mtl_sync(st)) return R_ERR("ERR_METAL", rt_metal_last_error(st->metal));
        send_ok(fd, req_id, NULL);
        return true;
    }
    if (vid == 36) {
        send_ok_raw(fd, req_id, "BYE");
        return false;
    }
    if (vid == 15) {
        st->epoch_depth++;
        send_ok_u64(fd, req_id, (uint64_t)st->epoch_depth);
        return true;
    }

    if (vid == 12 || vid == 13) {
        bool is_q = (vid == 13);
        RtDispatchScratch *ds = rt_disp_ensure_scratch(st);
        if (!ds) return R_ERR("ERR_OOM", "DIST_ALL_TO_ALL_V scratch allocation failed");
        int nr = split_ws_with_offs(rest, ds->dist_toks, RT_DIST_MAX_WORLD * 2 + 16,
                                    ds->split_offs, RT_PLAN_MAX_IO * 2 + 16);
        W7TokBuf dtb;
        int64_t dhdr[6] = {0};
        int64_t ar = (nr >= 0 && w7_pack_toks(&dtb, ds->dist_toks, nr))
                         ? w7rt_parse_dist_a2av(is_q ? 1 : 0, dtb.ptr, (int64_t)dtb.len, (const uint8_t *)dtb.meta,
                                                (int64_t)nr * 8, (int64_t)nr, (uint8_t *)dhdr, (int64_t)sizeof(dhdr),
                                                (uint8_t *)ds->dist_ss, (int64_t)sizeof(ds->dist_ss),
                                                (uint8_t *)ds->dist_rs, (int64_t)sizeof(ds->dist_rs))
                         : -1;
        w7_tokbuf_free(&dtb);
        if (ar != 1) return R_ERR("ERR_PARSE", is_q ? "bad DIST_ALLTOALLV_QUANT args" : "bad DIST_ALL_TO_ALL_V args");
        int pg_id = (int)dhdr[0], W = (int)dhdr[3];
        int64_t seq_num = dhdr[1];
        uint64_t in_h = (uint64_t)dhdr[2], out_h = 0, wire_bytes = 0;
        char errcode[64] = {0}, errbuf[256] = {0};
        RtDistGroup *pg = rt_dist_get_group(pg_id, E_BUF);
        if (!pg) return R_ERR(errcode[0] ? errcode : "ERR_INVALID_ARG", errbuf);
        if (W != pg->world_size) return R_ERR("ERR_INVALID_ARG", "split count does not match world_size");
        if (rt_handle_is_mmap(st, in_h)) return R_ERR("ERR_INVALID_ARG", RT_MMAP_OP_ERR);
        if (is_q) {
            if (!rt_dist_all_to_all_v_quant(st, pg_id, seq_num, in_h, (int)dhdr[4], dhdr[5], W,
                                            ds->dist_ss, ds->dist_rs, &out_h, &wire_bytes, E_BUF)) {
                return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
            }
            send_ok_u64_pair(fd, req_id, out_h, wire_bytes);
        } else {
            if (!rt_dist_all_to_all_v(st, pg_id, seq_num, in_h, W, ds->dist_ss, ds->dist_rs, &out_h, E_BUF)) {
                return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
            }
            send_ok_u64(fd, req_id, out_h);
        }
        return true;
    }

    if (vid == 16) {
        if (st->epoch_depth <= 0) return R_ERR("ERR_INVALID_ARG", "epoch_depth already 0");
        uint64_t nkeep = 0, stack_keep[64];
        size_t rlen = strlen(rest);
        if (w7rt_parse_epoch_pop((const uint8_t *)rest, (int64_t)rlen, (int64_t)RT_MAX_SLOTS,
                                 NULL, 0, (uint8_t *)&nkeep, 8) != 1) {
            return R_ERR("ERR_PARSE", "bad EPOCH_POP args");
        }
        uint64_t *keep_h = NULL;
        if (nkeep > 0u) {
            keep_h = (nkeep <= 64u) ? stack_keep : (uint64_t *)malloc((size_t)nkeep * sizeof(uint64_t));
            if (!keep_h) return R_ERR("ERR_OOM", "OOM allocating EPOCH_POP keep list");
            uint64_t parsed = 0;
            int64_t pr = w7rt_parse_epoch_pop((const uint8_t *)rest, (int64_t)rlen, (int64_t)RT_MAX_SLOTS,
                                              (uint8_t *)keep_h, (int64_t)(nkeep * 8u), (uint8_t *)&parsed, 8);
            if (pr == -1) { if (keep_h != stack_keep) free(keep_h); return R_ERR("ERR_PARSE", "bad EPOCH_POP args"); }
            for (uint64_t i = 0; i < parsed; ++i) {
                if (!rt_lookup_any(st, keep_h[i]) && !rt_dyn_emb_is_valid(st, keep_h[i])) {
                    if (keep_h != stack_keep) free(keep_h);
                    return R_ERR("ERR_STALE_HANDLE", "invalid keep handle");
                }
            }
            if (pr == -2) { if (keep_h != stack_keep) free(keep_h); return R_ERR("ERR_STALE_HANDLE", "invalid keep handle"); }
            if (pr != 1) { if (keep_h != stack_keep) free(keep_h); return R_ERR("ERR_PARSE", "bad EPOCH_POP args"); }
        }
        int cur_epoch = st->epoch_depth;
        if (st->cu.async_dma_pending && rt_cuda_async_dma_capture_state(st) > 0) {
            size_t sn = (size_t)(st->last_new_slot + 1);
            uint8_t *sfl = (uint8_t *)malloc(sn * 2u);
            int32_t *sep = (int32_t *)malloc(sn * sizeof(int32_t));
            int32_t *kidx = nkeep ? (int32_t *)malloc((size_t)nkeep * sizeof(int32_t)) : NULL;
            bool has_cuda_to_free = (!sfl || !sep || (nkeep && !kidx)); /* fail closed on OOM */
            if (!has_cuda_to_free) {
                for (size_t i = 0; i < sn; ++i) {
                    sfl[i] = (uint8_t)((st->slots[i].in_use ? 1u : 0u) | (st->slots[i].is_cuda ? 2u : 0u));
                    sep[i] = st->slots[i].epoch;
                }
                for (uint64_t k = 0; k < nkeep; ++k) {
                    RtSlot *ks = rt_lookup_any(st, keep_h[k]);
                    kidx[k] = ks ? (int32_t)(ks - st->slots) : 0;
                }
                int32_t dummy = 0;
                has_cuda_to_free = w7rt_epoch_pop_has_cuda(st->last_new_slot, cur_epoch, sfl, (int64_t)sn,
                                                           (const uint8_t *)sep, (int64_t)(sn * 4u),
                                                           (const uint8_t *)(kidx ? kidx : &dummy), (int64_t)(nkeep * 4u),
                                                           (int64_t)nkeep, sfl + sn, (int64_t)sn) != 0;
            }
            free(kidx); free(sep); free(sfl);
            if (has_cuda_to_free) {
                if (keep_h != stack_keep) free(keep_h);
                return R_ERR("ERR_CAPTURE", "EPOCH_POP cannot drain pending async DMA while stream capture is active");
            }
        }
        st->epoch_depth--;
        for (uint64_t i = 0; i < nkeep; ++i) {
            RtSlot *s = rt_lookup_any(st, keep_h[i]);
            if (s && s->epoch == cur_epoch) s->epoch = st->epoch_depth;
            else rt_dyn_emb_epoch_promote(st, keep_h[i], cur_epoch);
        }
        if (keep_h != stack_keep) free(keep_h);
        int freed = 0;
        for (int i = 1; i <= st->last_new_slot; ++i) {
            if (st->slots[i].in_use && st->slots[i].epoch >= cur_epoch) {
                rt_free_slot_idx(st, i);
                freed++;
            }
        }
        freed += rt_dyn_emb_epoch_sweep(st, cur_epoch);
        if (st->poisoned) return R_ERR("ERR_SESSION_POISONED", "cuStreamSynchronize failed during epoch_pop");
        send_ok_u64(fd, req_id, (uint64_t)freed);
        return true;
    }

    char *toks[256];
    toks[0] = t0;
    toks[1] = t1;
    toks[2] = t2;
    int nr = split_ws(rest, toks + 3, 253);
    if (nr < 0) return R_ERR("ERR_PARSE", "too many command tokens");
    int ntoks = 3 + nr;
    if (rt_mtl_handle_line(st, fd, req_id, verb, toks, ntoks)) return true;

    /* Fast path for standalone compute verbs (GEMM, QGEMM, EW_*, PAGED_ATTN, etc.). */
    if (is_compute_verb(verb) && !(verb[0] == 'T' && V_IS("TBE_FWD") && ntoks == 14)) {
        uint64_t out_h = 0;
        char errcode[64] = {0}, errbuf[256] = {0};
        if (!exec_compute_op(st, toks + 2, ntoks - 2, false, NULL, 0, &out_h, E_BUF)) {
            const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_INTERNAL");
            send_err(fd, req_id, 0, code, errbuf);
            return true;
        }
        send_ok_u64(fd, req_id, out_h);
        return true;
    }

    if (vid == 19) {
        rt_handle_info_verb(st, fd, req_id);
        return true;
    }
    if (vid == 34) {
        st->peak_bytes = st->active_bytes + rt_dyn_emb_active_bytes();
        send_ok(fd, req_id, NULL);
        return true;
    }
    uint64_t ca[10] = {0};
    if (vid == 41 || vid == 42 || vid == 43) {
        if (w7_parse_ctrl(vid, toks, ntoks, ca) != 1) return R_ERR("ERR_PARSE", "SET_* expects 0 or 1");
        if (st->is_cuda && st->cu.is_capturing) return R_ERR("ERR_INVALID_ARG", "SET_* is not allowed during CUDA Graph capture");
        bool on = ca[0] != 0;
        if (vid == 41) { if (st->deterministic != on) { st->deterministic = on; rt_plan_on_tf32_change(st); } }
        else if (vid == 42) { if (st->tf32 != on) { st->tf32 = on; rt_plan_on_tf32_change(st); } }
        else st->plan_cgraph_mode = on ? 1 : -1;
        send_ok(fd, req_id, NULL);
        return true;
    }
    if (vid == 17) {
        if (w7_parse_ctrl(17, toks, ntoks, ca) != 1) return R_ERR("BAD_ARGS", "EPOCH_KEEP expects 1 handle");
        if (rt_dyn_emb_epoch_keep(st, ca[0])) { send_ok(fd, req_id, NULL); return true; }
        RtSlot *s = rt_lookup_any(st, ca[0]);
        if (!s) return R_ERR("BAD_HANDLE", "invalid or stale handle");
        s->epoch = 0;
        send_ok(fd, req_id, NULL);
        return true;
    }
    if (vid == 23) {
        if (w7_parse_ctrl(23, toks, ntoks, ca) != 1) return R_ERR("BAD_ARGS", "bad KV_POOL_ALLOC args");
        uint64_t out_h = 0;
        char errcode[64] = {0}, errbuf[256] = {0};
        if (!rt_op_kv_pool_alloc(st, (RtDtype)ca[0], (int64_t)ca[1], (int64_t)ca[2], (int64_t)ca[3], (int64_t)ca[4], &out_h, E_BUF)) {
            return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
        }
        send_ok_u64(fd, req_id, out_h);
        return true;
    }
    if (vid == 24) {
        if (w7_parse_ctrl(24, toks, ntoks, ca) != 1) return R_ERR("BAD_ARGS", "bad KV_POOL_APPLY args");
        if (rt_handle_is_mmap(st, ca[0]) || rt_handle_is_mmap(st, ca[1]) || rt_handle_is_mmap(st, ca[2]) ||
            rt_handle_is_mmap(st, ca[4]) || rt_handle_is_mmap(st, ca[5]) || rt_handle_is_mmap(st, ca[6])) {
            return R_ERR("ERR_INVALID_ARG", RT_MMAP_OP_ERR);
        }
        char errcode[64] = {0}, errbuf[256] = {0};
        if (!rt_op_kv_pool_apply(st, ca[0], ca[1], ca[2], (int64_t)ca[3], ca[4], ca[5], ca[6], (int64_t)ca[7], E_BUF)) {
            return R_ERR(errcode[0] ? errcode : "ERR_INTERNAL", errbuf);
        }
        send_ok(fd, req_id, NULL);
        return true;
    }
    if (vid == 39) {
        if (ntoks != 3) return R_ERR("ERR_PARSE", "SHM_ENTER takes no args");
        if (st->shm_base == NULL || st->shm_active) return R_ERR("ERR_INVALID_ARG", "SHM ring not initialized or already active");
        send_ok(fd, req_id, "SHM_READY");
        return rt_shm_serve_loop(st, fd, &g_stop, handle_line);
    }
    if (vid == 40) {
        if (ntoks != 3) return R_ERR("ERR_PARSE", "SHM_DETACH takes no args");
        if (!st->shm_active) return R_ERR("ERR_INVALID_ARG", "SHM_DETACH requires active SHM session");
        st->shm_detach_requested = true;
        send_ok(fd, req_id, "SHM_DETACHED");
        return true;
    }
    if (rt_handle_io_verbs(st, fd, req_id, vid, toks, ntoks)) return true;
    if (rt_handle_kernel_verbs(st, fd, req_id, vid, toks, ntoks)) return true;
    if (rt_handle_plan_dist_tbe_verbs(st, fd, req_id, vid, verb, toks, ntoks)) return true;
    /* CR1-W4 begin */
    if (rt_ext_verb_uses_mmap(st, verb, toks, ntoks)) return R_ERR("ERR_INVALID_ARG", RT_MMAP_OP_ERR);
    {
        char ann_payload[512] = {0}, errcode[64] = {0}, errbuf[256] = {0};
        int ar = rt_ann_try_dispatch(st, verb, toks, ntoks, ann_payload, sizeof(ann_payload),
                                     E_BUF);
        if (ar == 0) {
            ar = rt_dyn_emb_try_dispatch(st, verb, toks, ntoks, ann_payload, sizeof(ann_payload),
                                         E_BUF);
        }
        if (ar == 0) {
            ar = ht_try_dispatch(st, verb, toks, ntoks, ann_payload, sizeof(ann_payload),
                                 E_BUF);
        }
        if (ar != 0) {
            if (ar > 0) {
                send_ok(fd, req_id, ann_payload[0] ? ann_payload : NULL);
            } else {
                const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_INTERNAL");
                send_err(fd, req_id, 0, code, errbuf);
            }
            return true;
        }
    }
    /* CR1-W4 end */

    {
        if (ntoks == 3 && V_IS("CGRAPH_BEGIN")) rt_cgraph_prepare_all(st);
        char ext_payload[512] = {0}, errcode[64] = {0}, errbuf[256] = {0};
        char *big_payload = rt_is_big_ext_verb(verb) ? (char *)calloc(1, RT_ST_PAYLOAD) : NULL;
        if (rt_is_big_ext_verb(verb) && !big_payload) return R_ERR("ERR_OOM", "extension reply buffer allocation failed");
        int dr = rt_try_ext_dispatch(st, verb, toks, ntoks, ext_payload, sizeof(ext_payload),
                                     big_payload, big_payload ? RT_ST_PAYLOAD : 0u,
                                     E_BUF);
        if (dr != 0) {
            const char *out_p = (big_payload && big_payload[0]) ? big_payload : (ext_payload[0] ? ext_payload : NULL);
            if (dr > 0) {
                send_ok(fd, req_id, out_p);
            } else {
                const char *code = st->poisoned ? "ERR_SESSION_POISONED" : (errcode[0] ? errcode : "ERR_INTERNAL");
                send_err(fd, req_id, 0, code, errbuf);
            }
            free(big_payload);
            return true;
        }
        free(big_payload);
    }

    send_err(fd, req_id, 0, "ERR_PARSE", "unknown verb");
    return true;
#undef V_IS
#undef R_ERR
#undef E_BUF
}

/* -------------------------------------------------------------------------
 * Main Server Loop
 * ------------------------------------------------------------------------- */
#ifndef ALIEN_ML_RT_LIBRARY
int main(int argc, char **argv) {
    pid_t orig_ppid = getppid();
    rt_set_parent_death_sigterm(orig_ppid);
    if (getppid() != orig_ppid) _exit(0);

    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = rt_sig_handler;
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGINT, &sa, NULL);
    signal(SIGPIPE, SIG_IGN);

    const char *backend = "auto";
    int device_id = 0;
    bool device_set = false;
    W7TokBuf ctb;
    int64_t cscan[5] = {0};
    int64_t cr = w7_pack_toks(&ctb, argv + 1, argc - 1)
                     ? w7rt_parse_cli_scan(ctb.ptr, (int64_t)ctb.len, (const uint8_t *)ctb.meta,
                                           (int64_t)(argc - 1) * 8, (int64_t)(argc - 1), (uint8_t *)cscan, (int64_t)sizeof(cscan))
                     : -1;
    w7_tokbuf_free(&ctb);
    if (cr == 2) { fprintf(stderr, "[alien-ml-rt] --backend requires a value\n"); return 1; }
    if (cr == 3) { fprintf(stderr, "[alien-ml-rt] --device requires exactly one device name or ordinal\n"); return 1; }
    if (cr != 1) { fprintf(stderr, "[alien-ml-rt] unknown argument: %s\n", (cscan[3] >= 0 && cscan[3] < argc - 1) ? argv[1 + cscan[3]] : ""); return 1; }
    if (cscan[1] >= 0) backend = argv[1 + cscan[1]];
    if (cscan[2] >= 0) {
        const char *darg = argv[1 + cscan[2]];
        uint64_t dev_v = 0;
        const char *dev_be = NULL;
        if (!rt_parse_device_name(darg, &dev_be, &dev_v) && (!rt_parse_u64(darg, &dev_v) || dev_v > INT_MAX)) {
            fprintf(stderr, "[alien-ml-rt] invalid --device value: %s\n", darg);
            return 1;
        }
        if (dev_be && cscan[2] > cscan[1]) backend = dev_be;
        device_id = (int)dev_v;
        device_set = !dev_be || strcmp(dev_be, "auto") != 0;
    }
    const char *env_dev = getenv("ALIEN_ML_DEVICE_ID");
    int64_t cfin[3] = {0};
    int64_t fr = w7rt_cli_finalize((const uint8_t *)backend, (int64_t)strlen(backend), (int64_t)device_id,
                                   device_set ? 1 : 0, (const uint8_t *)(env_dev ? env_dev : ""),
                                   (int64_t)(env_dev ? strlen(env_dev) : 0u), (uint8_t *)cfin, (int64_t)sizeof(cfin));
    if (fr == 5) { fprintf(stderr, "[alien-ml-rt] invalid --backend value: %s\n", backend); return 1; }
    if (fr == 6) { fprintf(stderr, "[alien-ml-rt] only vulkan:0 (the highest-ranked compute device) is supported\n"); return 1; }
    if (fr != 1) { fprintf(stderr, "[alien-ml-rt] invalid ALIEN_ML_DEVICE_ID: %s\n", env_dev ? env_dev : ""); return 1; }
    bool cpu = cfin[0] == 1, cuda = cfin[0] == 2, metal = cfin[0] == 3, vulkan = cfin[0] == 4;
    device_id = (int)cfin[1];
    device_set = cfin[2] != 0;

    RtState *st = (RtState *)calloc(1, sizeof(RtState));
    if (!st) return 1;
    st->dir_fd = -1;
    st->lock_fd = -1;
    /* Session-local opaque handles must not start with identical generations
     * on every device. A fresh seed also separates restarted daemons. */
    if (getentropy(&st->handle_seed, sizeof(st->handle_seed)) != 0) {
        fprintf(stderr, "[alien-ml-rt] failed to initialize handle namespace: %s\n", strerror(errno));
        free(st);
        return 1;
    }
    st->handle_seed &= RT_HANDLE_GEN_MASK;
    const char *env_det = getenv("ALIEN_ML_DETERMINISTIC");
    st->deterministic = env_det && strcmp(env_det, "1") == 0;
    const char *env_tf32 = getenv("ALIEN_ML_TF32");
    st->tf32 = env_tf32 && strcmp(env_tf32, "1") == 0;
    rt_cu_pool_cap_from_env(st); /* CR11-W5 */

    char errbuf[256] = {0};
    if (metal && !rt_mtl_init(st, device_id, errbuf, sizeof(errbuf))) return rt_mtl_fail_no_metal(st, errbuf);
    if (vulkan) {
        RtVulkanStatus rc = rt_open_vulkan(st, false, errbuf, sizeof(errbuf));
        if (rc != RT_VULKAN_OK) {
            const char *code = rc == RT_VULKAN_ERR_UNAVAILABLE ? "ERR_NO_VULKAN UNAVAILABLE" : "ERR_VULKAN";
            printf("%s: %s\n", code, errbuf);
            fprintf(stderr, "[alien-ml-rt] %s: %s\n", code, errbuf);
            free(st);
            return rc == RT_VULKAN_ERR_UNAVAILABLE ? RT_VULKAN_EXIT_UNAVAILABLE : 1;
        }
    }
    if (!cpu && !metal && !vulkan) {
        RtCudaInitStatus cu_rc = rt_cuda_init_ex(st, cuda || device_set, device_id, errbuf, sizeof(errbuf));
        if (cu_rc != RT_CUDA_INIT_OK) {
            const char *code = (cu_rc == RT_CUDA_INIT_UNAVAILABLE)
                ? "ERR_NO_CUDA UNAVAILABLE" : "ERR_CUDA_INIT_FAIL";
            printf("%s: %s\n", code, errbuf);
            fflush(stdout);
            fprintf(stderr, "[alien-ml-rt] %s: %s\n", code, errbuf);
            free(st);
            return 1;
        }
    }

#if defined(ALIEN_ML_WITH_VULKAN) && !defined(__APPLE__)
    if (!cpu && !metal && !vulkan && !cuda && !device_set && !st->is_cuda && !st->deterministic)
        (void)rt_open_vulkan(st, true, errbuf, sizeof(errbuf));
#endif
    bool cache_ready = rt_setup_cache_dir(st, errbuf, sizeof(errbuf));
    if (!cache_ready || !rt_create_session_dir(st, errbuf, sizeof(errbuf))) {
        fprintf(stderr, "[alien-ml-rt] %s dir failed: %s\n", cache_ready ? "session" : "cache", errbuf);
        rt_cuda_shutdown(st);
        rt_mtl_shutdown(st);
        rt_close_vulkan(st);
        free(st);
        return 1;
    }

    int srv_fd = rt_socket_cloexec(AF_UNIX, SOCK_STREAM, false);
    if (srv_fd < 0) {
        fprintf(stderr, "[alien-ml-rt] socket failed: %s\n", strerror(errno));
        rt_cleanup_all(st, -1, -1);
        free(st);
        return 1;
    }
    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    if (strlen(st->sock_path) >= sizeof(addr.sun_path)) {
        fprintf(stderr, "[alien-ml-rt] sock_path exceeds sun_path\n");
        rt_cleanup_all(st, srv_fd, -1);
        free(st);
        return 1;
    }
    strcpy(addr.sun_path, st->sock_path);
    if (bind(srv_fd, (struct sockaddr *)&addr, sizeof(addr)) != 0 ||
        chmod(st->sock_path, 0600) != 0 ||
        listen(srv_fd, 4) != 0) {
        fprintf(stderr, "[alien-ml-rt] bind/listen failed: %s\n", strerror(errno));
        rt_cleanup_all(st, srv_fd, -1);
        free(st);
        return 1;
    }

    printf("READY %s %s %s\n", st->sock_path, st->session_dir, rt_mtl_backend_name(st));
    fflush(stdout);

    g_wire_st = st;
    int cli_fd = -1;
    while (!g_stop) {
        cli_fd = rt_accept_cloexec(srv_fd);
        if (cli_fd < 0) {
            if (errno == EINTR) continue;
            break;
        }
        char *buf = (char *)malloc(RT_MAX_LINE_BYTES + 1);
        if (!buf) {
            close(cli_fd);
            cli_fd = -1;
            break;
        }
        size_t used = 0;
        size_t scan_off = 0;
        bool pend_nul = false;
        bool pend_cr = false;
        bool running = true;
        while (!g_stop && running) {
            ssize_t n = recv(cli_fd, buf + used, RT_MAX_LINE_BYTES - used, 0);
            if (n < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (n == 0) break;
            used += (size_t)n;
            buf[used] = '\0';

            size_t start_off = 0;
            while (running) {
                W7ScanLineOut sc;
                int64_t st_r = w7rt_scan_recv_line((const uint8_t *)buf, (int64_t)used, (int64_t)scan_off,
                                                   (int64_t)used, (uint8_t *)&sc, (int64_t)sizeof(sc));
                if (st_r <= 0) {
                    if (st_r == 0) {
                        if (sc.status == 2) pend_nul = true;
                        else if (sc.status == 3) pend_cr = true;
                        scan_off = used;
                    }
                    break;
                }
                buf[sc.nl_pos] = '\0';
                if (pend_nul || sc.status == 2) {
                    send_err(cli_fd, 0, 0, "ERR_PARSE", "NUL byte not allowed");
                } else if (pend_cr || sc.status == 3) {
                    send_err(cli_fd, 0, 0, "ERR_PARSE", "CR not allowed");
                } else {
                    running = handle_line(st, cli_fd, buf + start_off);
                }
                start_off = (size_t)sc.nl_pos + 1u;
                scan_off = start_off;
                pend_nul = false;
                pend_cr = false;
            }
            size_t rem = used - start_off;
            if (rem > 0 && start_off > 0) memmove(buf, buf + start_off, rem);
            used = rem;
            scan_off = (scan_off >= start_off) ? (scan_off - start_off) : 0u;
            if (used >= RT_MAX_LINE_BYTES) {
                send_err(cli_fd, 0, 0, "ERR_PARSE", "line exceeds max bytes");
                break;
            }
        }
        free(buf);
        (void)rt_cgraph_abort_capture(st); /* a departed client cannot finish its capture (S7) */
        rt_cu_aux_force_join(st);
        close(cli_fd);
        cli_fd = -1;
        if (!running) break;
    }

    rt_cleanup_all(st, srv_fd, cli_fd);
    g_wire_st = NULL;
    free(st);
    return 0;
}
#endif /* ALIEN_ML_RT_LIBRARY */
