/* Private internal prototypes for Typed Alien-S leaves: `lib/touch/am_ios_leaf_s.aln` (am_ios_s_*, used by
 * am_ios_reconciler.c) and `ext/touch/ios/am_uikit_leaf_s.aln` (am_uikit_s_*, --allow-fp-simd, used by
 * AMUIKitHost.m). Never export from shared/framework binaries. */
#ifndef AM_IOS_LEAF_S_H
#define AM_IOS_LEAF_S_H
#include <stdint.h>
#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "am_ios_leaf_s requires a little-endian target"
#endif
#if defined(__GNUC__) || defined(__clang__)
#define AM_IOS_LEAF_HIDDEN __attribute__((visibility("hidden")))
#else
#define AM_IOS_LEAF_HIDDEN
#endif
#ifdef __cplusplus
extern "C" {
#endif
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_index_get(const uint32_t *entries, int64_t cap, int64_t key);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_index_op(uint32_t *entries, int64_t cap_op, int64_t key, int64_t val);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_index_rehash(uint32_t *dst, int64_t dst_cap, const uint32_t *src, int64_t src_cap);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_grow_cap(int64_t cur, int64_t need, int64_t init, int64_t max_cap, int64_t elem_sz);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_pending_rm(uint32_t *scrolls, uint32_t *idx, int64_t icap, int64_t cnt, int64_t slot);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_pending_op(uint32_t *scrolls, uint32_t *idx, const uint32_t *extra, int64_t *meta, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_node_find(const uint32_t *s_nodes, const uint32_t *s_ids, const uint32_t *b_nodes, const uint32_t *b_ids, int64_t caps, int64_t id);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_tree_walk(const uint32_t *s_nodes, const uint32_t *s_ids, const uint32_t *b_nodes, const uint32_t *b_ids, int64_t caps, int64_t *meta);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_node_life(uint32_t *nodes, uint32_t *ids, const uint32_t *src, int64_t a, int64_t b, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_children_op(uint32_t *ch, int64_t cnt, int64_t cid, int64_t pos_mode);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_node_op(uint32_t *node, const uint32_t *other, int64_t a, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_sat_add(int64_t a, int64_t b);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_validate_lazy(uint32_t *node, const uint32_t *old_node, int64_t scale_q4, int64_t s_phys);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_pass1_prop(uint32_t *node, const uint8_t *sbuf_base, int64_t sbuf_len, int64_t op_prop, int64_t i32_val);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_pass1_scroll(uint32_t *node, const uint32_t *op_w, int64_t *nb, int64_t flags);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_check_present(const uint32_t *pres, int64_t cnt, int64_t arg, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_validate_misc(const uint8_t *buf_base, int64_t buf_len, int64_t a, int64_t b, int64_t c, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_ammq_op(uint8_t *r_base, int64_t r_len, const uint8_t *q_base, int64_t q_len, int64_t qp, int64_t *meta);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_utf8_ok(const uint8_t *s_base, int64_t s_len, int64_t no_nul);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_valid_uri(const uint8_t *buf_base, int64_t buf_len, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_dl_op(uint8_t *fifo_base, int64_t fifo_len, const uint8_t *route_base, int64_t route_len, int64_t *meta, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_amev_write(uint8_t *dst_base, int64_t dst_len, const uint8_t *str_base, int64_t str_len, const int64_t *hdr, const int64_t *rec);
AM_IOS_LEAF_HIDDEN int64_t am_ios_s_event_op(const uint32_t *nodes, const uint32_t *ids, uint32_t *aux, const uint8_t *str_base, int64_t str_len, int64_t *meta);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_q4(double x);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_weight_idx(int64_t w);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_rgba_dark(int64_t rgba);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_img_magic_ok(const uint8_t *d_base, int64_t d_len);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_utf8_clamp(const uint8_t *s_base, int64_t s_len, int64_t max_bytes);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_anim_dt_us(double ts, double *last);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_anim_plan(int64_t dur_ms, int64_t curve, int64_t flags, double *out);
AM_IOS_LEAF_HIDDEN double am_uikit_s_kb_inset(double view_w, double view_h, double kb_y, double kb_w, double kb_h);
AM_IOS_LEAF_HIDDEN double am_uikit_s_scroll_offset(int64_t y, int64_t base, int64_t parked, double content_h,
                                                   double bounds_h);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_nav_plan(const uint32_t *es, int64_t depth, const uint32_t *old_ids,
                                               int64_t old_n, int64_t id_n, int64_t sheets);
/* am_uikit_s_pres_plan: route needs depth (<= 8) writable bytes (only route[keep..depth) is written) and must not
 * overlap es; old_ids holds min(old_n, 8) readable words. */
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_pres_plan(const uint32_t *es, int64_t depth, const uint32_t *old_ids,
                                                int64_t old_n, int64_t flags, uint8_t *route);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_chrome_bits(const uint8_t *r_base, int64_t r_len);
/* am_uikit_s_amef_next: cur must point to 7 writable int64_t words, zeroed before the first call. */
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_amef_next(const uint8_t *b_base, int64_t b_len, int64_t *cur);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_measure_pack(double w, double h, double line_h, int64_t max_lines,
                                                    int64_t max_w);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_photo_key(const uint8_t *k_base, int64_t k_len);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_ui_enum(int64_t sel, int64_t x);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_text_rev(int64_t text_rev, int64_t local_rev, int64_t len);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_a11y_role(const uint8_t *s_base, int64_t s_len);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_a11y_traits(int64_t cur, int64_t mask, int64_t hdr, int64_t sel, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_deep_link(const uint8_t *r_base, int64_t r_len);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_pres_layout(int64_t kind, double *io);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_chrome_frame(int64_t id, double *io);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_hero_geom(const float *hr, double *out);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_frame_geom(double *io);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_xform(int64_t tx, int64_t ty, int64_t rot, int64_t sc, double *out);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_img_cost(double w, double h, double scale);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_q4_vec(const double *in, uint32_t *out, int64_t n);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_scroll_sample(int64_t *st, int64_t ep, int64_t y, int64_t ch, int64_t vh);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_rgba_unit(int64_t rgba, double *out);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_chrome_style(int64_t id, int64_t dark, double *out);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_anim_out(const uint32_t *rec, uint16_t *hs, int64_t *st, uint32_t *xf, double *dv);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_kind_bits(int64_t k);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_view_slot(int64_t k, int64_t icon, int64_t mode);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_img_gate(const uint8_t *d_base, int64_t d_len, int64_t mode, int64_t a, int64_t b);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_prop_state(uint32_t *st, int64_t op, int64_t p, int64_t x);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_anim_slot(uint16_t *hs, int64_t *st, const uint16_t *h, int64_t op);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_press_plan(int64_t phase, int64_t flags, double *out);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_gesture_bind(int64_t ev, int64_t kind, double *out);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_gesture_fire(int64_t slot, int64_t state, double *gv, uint32_t *q);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_list_state(int64_t *st, int64_t op, const int64_t *w,
                                                 int64_t a, int64_t b, int64_t c);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_list_window(int64_t *st, const int64_t *w, int64_t scale_q4, double *io);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_z_place(int64_t *zp, int64_t at, int64_t i, int64_t z, int64_t cnt);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_text_state(uint32_t *ts, int64_t op, int64_t a);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_photo_next(int64_t pk, int64_t off, uint8_t *out_base, int64_t out_len);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_sf_symbol(const uint8_t *name_base, int64_t name_len, int64_t burst,
                                                uint8_t *out_base, int64_t out_len);
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_nav_anim(int64_t flags, int64_t tx, double width, double *o);
/* am_uikit_s_img_src: s_base holds s_len (0..65535) readable bytes (NULL only when s_len == 0). */
AM_IOS_LEAF_HIDDEN int64_t am_uikit_s_img_src(const uint8_t *s_base, int64_t s_len, int64_t flags, int64_t fit);
#ifdef __cplusplus
}
#endif
#endif /* AM_IOS_LEAF_S_H */
