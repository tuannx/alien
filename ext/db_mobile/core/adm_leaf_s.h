/*
 * Private internal prototypes for Typed Alien-S zero-GC native leaves
 * (`lib/db_mobile/adm_{core,store}_leaf_s.aln` and `ext/db_mobile/core/adm_{store_posix_leaf,core}_s.aln`,
 * compiled via `--alien-s --hidden --out-obj`).
 * NOT exposed in public iOS/SwiftPM module headers (`adm_types.h`/`adm_store.h`/`adm_core.h`).
 * Verified 1:1 against `--emit-header` under strict C11 in `tests/db_mobile/c_core_test.aln`.
 */
#ifndef ADM_LEAF_S_H
#define ADM_LEAF_S_H

#include <stdint.h>

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "adm_leaf_s requires a little-endian target"
#endif
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC visibility push(hidden)
#endif

#ifdef __cplusplus
extern "C" {
#endif

int64_t adm_s_cstr_eq(const uint8_t *buf_base, int64_t buf_len, int64_t off, int64_t cap, const uint8_t *s_base, int64_t s_len);
int64_t adm_s_copy_cstr(uint8_t *dst_base, int64_t dst_len, int64_t off, int64_t max_ch, const uint8_t *src_base, int64_t src_len);
int64_t adm_s_check_io_span(int64_t off, int64_t n);
int64_t adm_s_rotate_err_is_fatal(int64_t st);
int64_t adm_s_mmap_seg_max_bytes(int64_t seg_kind);
int64_t adm_s_admq_write_hdr(uint8_t *dst_base, int64_t dst_len, int64_t total, int64_t op);
int64_t adm_s_rd_span_into(const uint8_t *buf_base, int64_t buf_len, int64_t pos, int64_t tag, int64_t *out, int64_t idx);
int64_t adm_s_rd_i64_into(const uint8_t *buf_base, int64_t buf_len, int64_t pos, int64_t *out, int64_t idx);
int64_t adm_s_rd_bool_into(const uint8_t *buf_base, int64_t buf_len, int64_t pos, int64_t *out, int64_t idx);
int64_t adm_s_rd_list_cnt(const uint8_t *buf_base, int64_t buf_len, int64_t pos);
int64_t adm_s_mv_skip_one(const uint8_t *buf_base, int64_t buf_len, int64_t pos);
int64_t adm_s_parse_create_resp(const uint8_t *body_base, int64_t body_len, int64_t *out);
int64_t adm_s_parse_open_select_hdr(const uint8_t *body_base, int64_t body_len, int64_t *out);
int64_t adm_s_parse_open_select_seg(const uint8_t *body_base, int64_t body_len, int64_t pos, int64_t *out);
int64_t adm_s_parse_open_end_resp(const uint8_t *body_base, int64_t body_len, int64_t *out);
int64_t adm_s_parse_rotate_resp(const uint8_t *body_base, int64_t body_len, int64_t *out);
int64_t adm_s_parse_write_resp(const uint8_t *body_base, int64_t body_len, int64_t *out);
int64_t adm_s_parse_ckpt_resp(const uint8_t *body_base, int64_t body_len, int64_t *out);
int64_t adm_s_parse_sync_resp(const uint8_t *body_base, int64_t body_len, int64_t mode, int64_t *out);
int64_t adm_s_parse_vec_receipt(const uint8_t *body_base, int64_t body_len, int64_t mode, int64_t *out);
int64_t adm_s_suspect_log_hdr_ok(const uint8_t *buf_base, int64_t buf_len, int64_t calc_hdr_crc);
int64_t adm_s_suspect_log_next_cand(const uint8_t *buf_base, int64_t buf_len, int64_t start_off, int64_t *out);
int64_t adm_s_extract_admn_log_seqs(const uint8_t *mb_base, int64_t mb_len, uint64_t *out_seqs);
int64_t adm_s_validate_adms_hdr(const uint8_t *hdr_base, int64_t hdr_len, int64_t exp_kind, int64_t exp_fmt, int64_t exp_len, uint64_t *out_pay);
int64_t adm_s_validate_adms_v2_footer(const uint8_t *footer_base, int64_t footer_len, int64_t nb);
int64_t adm_s_adme_log_hdr_valid(const uint8_t *hdr_base, int64_t hdr_len, int64_t calc_crc);
int64_t adm_s_admn_fast_pair_decide(const uint8_t *g_hdr_base, int64_t g_hdr_len, const uint8_t *o_hdr_base, int64_t o_hdr_len, int64_t has_other);
int64_t adm_s_adrs_prefetch_targets(const uint8_t *hbuf_base, int64_t hbuf_len, int64_t file_sz, uint64_t *out_blocks);
int64_t adm_s_fnv1a(const uint8_t *buf_base, int64_t buf_len, int64_t off, int64_t cap, int64_t stop_nul);
int64_t adm_s_cstr64_ht_reindex(const uint8_t *items_base, int64_t items_len, int64_t cnt, int64_t stride, uint32_t *ht, int64_t ht_cap);
int64_t adm_s_cstr64_ht_probe(const uint8_t *items_base, int64_t items_len, const uint32_t *ht, const uint8_t *name_base, int64_t name_len, int64_t cfg);
int64_t adm_s_quar_mark(uint8_t *tab_base, int64_t tab_len, const uint8_t *enc_name_base, int64_t enc_name_len, const uint8_t *ed_id_base, int64_t ed_id_len);
int64_t adm_s_quar_has(const uint8_t *tab_base, int64_t tab_len, const uint8_t *enc_name_base, int64_t enc_name_len, const uint8_t *ed_id_base, int64_t ed_id_len);
int64_t adm_s_inproc_lock_op(uint8_t *locks_base, int64_t locks_len, const uint8_t *enc_name_base, int64_t enc_name_len, int64_t mode);
int64_t adm_s_early_flush_op(uint8_t *tab_base, int64_t tab_len, const uint8_t *fname_base, int64_t fname_len, int64_t new_seq, int64_t mode);
int64_t adm_s_log_ledger_op(uint8_t *logs_base, int64_t logs_len, int64_t log_seq, int64_t active_seq, int64_t init_off, int64_t mode);
int64_t adm_s_vec_heap_op(uint8_t *entries_base, int64_t entries_len, int64_t cnt, int64_t sid, int64_t mode, uint64_t *out_old);
int64_t adm_s_mapped_find_name(const uint8_t *segs_base, int64_t segs_len, int64_t cnt, const uint8_t *name_base, int64_t name_len);
int64_t adm_s_mapped_find_sid(const uint8_t *segs_base, int64_t segs_len, int64_t cnt, int64_t sid, int64_t any_vec);
int64_t adm_s_vec_bind_check(const uint8_t *exp_imp_base, int64_t exp_imp_len, const uint8_t *meta_base, int64_t meta_len);
int64_t adm_s_admq_enc_small(uint8_t *dst_base, int64_t dst_len, int64_t op, int64_t kind, int64_t a0, int64_t a1);
int64_t adm_s_admq_enc_op(uint8_t *dst_base, int64_t dst_len, int64_t op_mode, const int64_t *vals, const uint8_t *s_base, int64_t s_len);
int64_t adm_s_frame_single_slot_select(uint8_t *slot_alloc_base, int64_t slot_alloc_len, int64_t slot_idx);
int64_t adm_s_mv_copy_cstr_list(const uint8_t *body_base, int64_t body_len, int64_t pos, int64_t cnt, uint8_t *dst_base, int64_t dst_len);
int64_t adm_s_parse_inspect_hdr(const uint8_t *body_base, int64_t body_len, int64_t skip_obs, int64_t *out);
int64_t adm_s_parse_ckpt_chunk_resp(const uint8_t *body_base, int64_t body_len, int64_t exp_tot, int64_t off, int64_t max_tot, int64_t *out);
int64_t adm_s_parse_open_select_logs(const uint8_t *body_base, int64_t body_len, int64_t pos, int64_t *out);
int64_t adm_s_parse_pub_or_load(const uint8_t *body_base, int64_t body_len, int64_t mode, int64_t *out);
int64_t adm_s_bytes_any_nonzero(const uint8_t *buf_base, int64_t buf_len);
int64_t adm_s_seal_parse_open_man(const uint8_t *mout_base, int64_t mout_len, uint8_t *logs_base, int64_t logs_len, int64_t *out_meta);
int64_t adm_s_seal_pack_unseal_log_req(const uint8_t *logs_base, int64_t logs_len, int64_t log_cnt, const int64_t *vals, uint8_t *lreq_base, int64_t lreq_len);
int64_t adm_s_seal_build_man_salts(const uint8_t *logs_base, int64_t logs_len, const uint64_t *seqs, const int64_t *meta, uint8_t *out_pairs_base, int64_t out_pairs_len);
int64_t adm_s_seal_commit_man_salts(uint8_t *logs_base, int64_t logs_len, const uint8_t *pairs_base, int64_t pairs_len, int64_t new_seq, int64_t new_first_lsn);
int64_t adm_s_seal_pack_seg_hdr(uint8_t *req_base, int64_t req_len, const uint8_t *salt_base, int64_t salt_len, const uint8_t *fname_base, int64_t fname_len);
int64_t adm_s_seal_pack_frame_req(const uint8_t *frame_base, int64_t frame_len, const int64_t *meta, uint8_t *req_base, int64_t req_len);
int64_t adm_s_next_pow2_cap(int64_t cur_cap, int64_t need, int64_t init_cap, int64_t max_cap);
int64_t adm_s_admit_check(int64_t cur_s, int64_t add_s, int64_t max_s, int64_t cur_b, int64_t add_b, int64_t budget);
int64_t adm_s_abi_short_buf_need(int64_t rc, int64_t bias, int64_t max_bytes);
int64_t adm_s_mapped_collect_staged(const uint8_t *segs_base, int64_t segs_len, int64_t cnt, uint8_t *out_base, int64_t out_len);
int64_t adm_s_vec_check_retired(const uint8_t *segs_base, int64_t segs_len, const uint8_t *ret_id_base, int64_t ret_id_len, const uint8_t *exp_old, int64_t exp_old_len);
int64_t adm_s_open_can_defer(int64_t flags, const int64_t *vals);
int64_t adm_s_vec_heap_budget_check(int64_t fsz, int64_t max_b, int64_t res_b, int64_t ret_b, int64_t *out);
int64_t adm_s_pk_args_ok(int64_t tid, int64_t lo, int64_t hi, int64_t lim, int64_t is_range);
int64_t adm_s_lru_cache_op(const uint8_t *cache_base, int64_t cache_len, const uint8_t *fname_base, int64_t fname_len, int64_t mode, int64_t *out);
int64_t adm_s_fmt_log_name(int64_t seq, uint8_t *dst_base, int64_t dst_len);
int64_t adm_s_log_name_eq(const uint8_t *fname_base, int64_t fname_len, int64_t seq);
int64_t adm_s_hex16_encode(const uint8_t *rnd8_base, int64_t rnd8_len, uint8_t *out_base, int64_t out_len, int64_t with_prefix);
int64_t adm_s_path_norm_and_contain(uint8_t *root_base, int64_t root_len, int64_t rlen, uint8_t *cont_base, int64_t cont_len, int64_t clen);
int64_t adm_s_path_next_comp(const uint8_t *rel_base, int64_t rel_len, int64_t pos, int64_t *out);
int64_t adm_s_path_split_parent(const uint8_t *path_base, int64_t path_len, int64_t leaf_cap, int64_t *out);
int64_t adm_s_getdents64_next(const uint8_t *dbuf_base, int64_t dbuf_len, int64_t pos, int64_t *out);
int64_t adm_s_ed_scan_classify_name(const uint8_t *dn_base, int64_t dn_len);
int64_t adm_s_seg_prefetch_spans(int64_t ssz, int64_t *out);
int64_t adm_s_statvfs_avail_bytes(int64_t bavail, int64_t frsize);
int64_t adm_s_admq_blob_frame(uint8_t *dst_base, int64_t dst_len, int64_t mode, int64_t *vals, const uint8_t *s_base, int64_t s_len);
int64_t adm_s_admq_enc_inspect_dir(uint8_t *dst_base, int64_t dst_len, const uint8_t *fnames_base, int64_t fnames_len, int64_t fcnt, int64_t dir_cnt);
int64_t adm_s_admq_enc_inspect_susp(uint8_t *dst_base, int64_t dst_len, const int64_t *vals, const uint8_t *sbuf_base, int64_t sbuf_len);
int64_t adm_s_ckpt_state_op(uint8_t *st_base, int64_t st_len, int64_t mode);
int64_t adm_s_mapped_put_entry(uint8_t *segs_base, int64_t segs_len, const int64_t *vals, const uint8_t *name_base, int64_t name_len, const uint8_t *stage);
int64_t adm_s_seal_pack_req(uint8_t *dst_base, int64_t dst_len, int64_t mode, const int64_t *vals, const uint8_t *src_base, int64_t src_len);
int64_t adm_s_admq_check_op(const uint8_t *buf_base, int64_t buf_len, int64_t mode, int64_t sealed, int64_t allow_sealed);
int64_t adm_sp_s_ancestry_step(uint8_t *cur_base, int64_t cur_len, int64_t clen, const uint8_t *root_base, int64_t root_len, const uint8_t *cont_base, int64_t cont_len);
int64_t adm_sp_s_batch_push(uint8_t *batch_base, int64_t batch_len, int64_t cnt, const uint8_t *dname_base, int64_t dname_len, const uint8_t *keep_base, int64_t keep_len);
int64_t adm_sp_s_row_push(uint8_t *rows_base, int64_t rows_len, int64_t cnt, int64_t stride, const uint8_t *name_base, int64_t name_len);
int64_t adm_sp_s_seq_name(int64_t mode, const uint8_t *fname_base, int64_t fname_len);
int64_t adm_sp_s_destroy_actions(const uint8_t *eds_base, int64_t eds_len, int64_t ed_cnt, const uint8_t *mc_base, int64_t mc_len, uint8_t *act_base, int64_t act_len);
int64_t adm_s_root_dir_plan(const uint8_t *root_base, int64_t root_len, const uint8_t *cont_base, int64_t cont_len, int64_t *out);
int64_t adm_s_core_policy(int64_t mode, const int64_t *vals, int64_t *out);
int64_t adm_s_boot_id_op(uint8_t *dst_base, int64_t dst_len, const uint8_t *src_base, int64_t src_len, int64_t mode, int64_t flag);
int64_t adm_s_store_fmt_name(uint8_t *dst_base, int64_t dst_len, int64_t mode, const int64_t *vals, const uint8_t *avoid_base, int64_t avoid_len);
int64_t adm_s_ed_scan_step(const uint8_t *dn_base, int64_t dn_len, uint8_t *eng_base, int64_t eng_len, int64_t *state);
int64_t adm_s_ed_fast_slot_plan(int64_t mode, const int64_t *vals, int64_t *out);
int64_t adm_s_open_ed_eval(const uint8_t *ed_base, int64_t ed_len, int64_t mode, const int64_t *vals, int64_t *out);
int64_t adm_s_destroy_plan_editions(const uint8_t *classes_base, int64_t classes_len, int64_t ed_cnt, int64_t adp_cls, int64_t strong_cls, uint8_t *out_mc);
int64_t adm_s_store_handle_guard(int64_t mode, const uint8_t *a_base, int64_t a_len, const uint8_t *b_base, int64_t b_len, const int64_t *vals);
int64_t adm_s_map_status(int64_t kind, int64_t c);
int64_t adm_s_admr_verify_hdr(const uint8_t *resp_base, int64_t resp_len, int64_t calc_crc, int64_t *out_st);
int64_t adm_s_classify_abi_reply(int64_t mode, const int64_t *vals, int64_t *out);
int64_t adm_s_serve_pack_cmd(uint8_t *cmd24_base, int64_t cmd24_len, uint8_t *scratch_base, int64_t scratch_len, const int64_t *vals, const uint8_t *meta);
int64_t adm_s_ptr_table_op(uint8_t *tab_base, int64_t tab_len, int64_t val, int64_t mode);
int64_t adm_s_open_flow_plan(int64_t mode, const uint8_t *buf_base, int64_t buf_len, const int64_t *vals, int64_t *out);
int64_t adm_s_core_op_plan(int64_t mode, const uint8_t *buf_base, int64_t buf_len, const int64_t *vals, int64_t *out);
int64_t adm_s_open_select_parse_segs(const uint8_t *body_base, int64_t body_len, uint8_t *segs, int64_t slen, const int64_t *vals, int64_t *out); /* writes exact out[0..2] */
int64_t adm_s_adrs_verify_step(int64_t mode, const uint8_t *p0, int64_t n0, const uint8_t *p1, int64_t n1, int64_t *io);
int64_t adm_s_admn_seg_meta_and_seal(int64_t mode, const uint8_t *buf, int64_t blen, const uint8_t *name, int64_t nlen, int64_t *out);
int64_t adm_s_admq_policy(int64_t prof, const uint8_t *buf, int64_t n, int64_t calc_crc, int64_t *out_op);
int64_t adm_s_vec_meta_encode(uint8_t *dst, int64_t cap, const int64_t *vals, const uint8_t *imp, int64_t ilen);
int64_t adm_s_seal_key_cfg_check(const int64_t *vals);
int64_t adm_s_ed_classify_state(const int64_t *vals);
int64_t adm_s_core_op_guard(int64_t mode, const int64_t *vals, int64_t *out);
int64_t adm_s_verify_sealed_inner_v1(const uint8_t *pt, int64_t n, const int64_t *vals);
int64_t adm_s_fault_check(int64_t op, int64_t *vals);
int64_t adm_s_create_check_editions(const uint8_t *classes, int64_t clen, int64_t ed_cnt);
int64_t adm_s_vec_heap_upsert(uint8_t *entries, int64_t elen, int64_t sid, int64_t new_b, int64_t *state);
int64_t adm_s_seal_io_plan(int64_t mode, const int64_t *vals, int64_t *out);
int64_t adm_s_store_log_update(int64_t mode, uint8_t *logs, int64_t llen, int64_t idx, const int64_t *vals, int64_t *out);
int64_t adm_s_store_policy(int64_t mode, const int64_t *vals, int64_t *out);
int64_t adm_s_ckpt_meta_plan(const uint8_t *man, const uint8_t *seg, const uint8_t *reg, const int64_t *vals, int64_t *out);
int64_t adm_s_core_lifecycle_plan(int64_t mode, const int64_t *vals, int64_t *out);
int64_t adm_s_seal_lookup_seg_meta(const uint8_t *segs_base, int64_t segs_len, const uint32_t *ht, const uint8_t *name_base, int64_t name_len, int64_t *io);
/* ext/db_mobile/core/adm_core_s.aln */
int64_t adm_s_ckpt_rb_walk(int64_t *ws, int64_t rc, int64_t *rq, const uint8_t *ft_base, int64_t ft_len, const uint8_t *tl_base, int64_t tl_len);
int64_t adm_s_susp_log_walk(int64_t *ws, int64_t rc, int64_t *rq);
int64_t adm_s_hc_adrs_io(int64_t dir, int64_t m, uint8_t *io_base, int64_t io_len, const int64_t *ab, int64_t *v);
int64_t adm_s_eng_name(int64_t mode, const uint8_t *src_base, int64_t src_len, uint8_t *dst_base, int64_t dst_len);
int64_t adm_s_ckpt_names(const uint8_t *body_base, int64_t body_len, const int64_t *cv, uint8_t *nm_base, int64_t nm_len, uint8_t *hdr_base, int64_t hdr_len);
int64_t adm_s_obs_name(int64_t mode, const uint8_t *src_base, int64_t src_len, const uint8_t *act_base, int64_t act_len, uint8_t *dst_base, int64_t dst_len, int64_t *io);
int64_t adm_s_load_walk(int64_t *ws, int64_t rc, int64_t *rq);
int64_t adm_s_ckpt_persist_walk(int64_t *ws, int64_t rc, int64_t *rq);
int64_t adm_s_rotate_walk(int64_t *ws, int64_t rc, int64_t *rq);

#ifdef __cplusplus
}
#endif
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC visibility pop
#endif

#endif /* ADM_LEAF_S_H */
