-- @alien-proof: extracted
/-
  JpegCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero skipped proofs,
  zero custom axioms) formal proofs for `lib/jpeg_checked.aln` (ITU-T T.81 / JFIF 1.02
  Strict Anti-CVE JPEG Validator & Minimal 1x1 Baseline Grayscale Encoder), extracted
  mechanically into `JpegCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import AlienPrelude
import AlienTypedPrelude
import JpegCheckedExtracted

namespace JpegCheckedProof
open AlienPrelude AlienTypedPrelude JpegCheckedExtracted

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 0: Linear `dite` Walkers (`rw` only) and Bool/`decide` Normalization -/

private theorem dT.{u} {c : Prop} [Decidable c] {a : Sort u} {t : c -> a} {e : Not c -> a} (hc : c) :
    dite c t e = t hc := dite_eq_left hc
private theorem dF.{u} {c : Prop} [Decidable c] {a : Sort u} {t : c -> a} {e : Not c -> a} (hc : Not c) :
    dite c t e = e hc := dite_eq_right hc
private theorem dpF {c : Prop} [Decidable c] {a v : Int} {e : Not c -> Int} (h : dite c (fun _ => a) e = v)
    (hne : Ne a v) : Not c := fun hc => hne (by rw [dT hc] at h; exact h)
private theorem lB : (forall a b : Bool, ((a || b) = true) = (a = true \/ b = true)) /\ (forall a b : Bool,
    ((a && b) = true) = (a = true /\ b = true)) /\ (forall b : Bool, ((!b) = true) = (b = false)) /\ (forall b :
    Bool, ((!b) = false) = (b = true)) /\ (forall a b : Bool, ((a || b) = false) = (a = false /\ b = false)) /\
    (forall a b : Bool, ((a && b) = false) = (a = false \/ b = false)) /\ (forall {p : Prop} [Decidable p],
    (decide p = true) = p) /\ (forall {p : Prop} [Decidable p], (decide p = false) = Not p) /\ (forall {p : Prop}
    [Decidable p] {b : Bool}, ((if _h : p then b else false) = true) = (p /\ b = true)) /\ (forall {p : Prop}
    [Decidable p] {b : Bool}, ((if _h : p then true else b) = true) = (p \/ b = true)) /\ (forall {p : Prop}
    [Decidable p] {b : Bool}, ((if _h : p then b else false) = false) = (Not p \/ b = false)) /\ (forall {p : Prop}
    [Decidable p] {b : Bool}, ((if _h : p then true else b) = false) = (Not p /\ b = false)) /\ (forall {p : Prop}
    [Decidable p] {b : Bool}, ((if _h : p then false else b) = true) = (Not p /\ b = true)) /\ (forall {p : Prop}
    [Decidable p] {b : Bool}, ((if p then b else false) = true) = (p /\ b = true)) /\ (forall {p : Prop}
    [Decidable p] {b : Bool}, ((if p then true else b) = true) = (p \/ b = true)) /\ (forall {p : Prop}
    [Decidable p] {b : Bool}, ((if p then false else b) = true) = (Not p /\ b = true)) /\ ((false = true) = False)
    /\ ((true = false) = False) /\ (forall p : Prop, (False \/ p) = p) /\ (forall p : Prop, (p \/ False) = p) /\
    (forall p : Prop, (True /\ p) = p) /\ (forall p : Prop, (p /\ True) = p) /\ ((Not False) = True) /\ ((Not
    True) = False) /\ (forall p : Prop, (False /\ p) = False) /\ (forall p : Prop, (p /\ False) = False) /\ ((true =
    true) = True) /\ ((false = false) = True) := by
  repeat' apply And.intro
  all_goals intros; first | simp [Decidable.imp_iff_not_or]; done | (split <;> simp_all)

/-! ## Section 1: Private Low-Level Vector & Metadata Helpers -/

private theorem put_i64_len (mt : List Int) (i v : Int) :
    aI64VecLenTyped (jpeg_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold jpeg_checked_put_i64_typed; split <;> simp only [alien_i64Len_set]

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 <= i) (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (jpeg_checked_put_i64_typed mt i v) i = v := by
  unfold jpeg_checked_put_i64_typed; rw [dT (by simp only [lB]; omega)]; exact alien_i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 <= j) (hne : Ne j i) :
    aI64VecRefTyped (jpeg_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold jpeg_checked_put_i64_typed; split
  . rename_i h; simp only [lB] at h; exact alien_i64Ref_set_ne mt i j v (by omega) hj hne
  . rfl

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : Int) :
    aI64VecLenTyped (jpeg_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) = aI64VecLenTyped mt := by
  unfold jpeg_checked_meta_write_typed; split
  . rfl
  . repeat rw [put_i64_len]

private theorem meta_fail_len (mt : List Int) (err : Int) :
    aI64VecLenTyped (jpeg_checked_meta_fail_typed mt err) = aI64VecLenTyped mt :=
  meta_write_len mt _ _ _ _ _ _ _ _ _ _ _ _

private theorem meta_write_ref (mt : List Int) (hm : 12 <= aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : Int) (i : Int) (hi0 : 0 <= i) (hi1 : i < 12) :
    aI64VecRefTyped (jpeg_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else if i = 9 then s9 else if i = 10 then s10 else s11 := by
  unfold jpeg_checked_meta_write_typed; rw [dF (by omega)]
  have hcases : i = 11 \/ i = 10 \/ i = 9 \/ i = 8 \/ i = 7 \/ i = 6 \/ i = 5 \/ i = 4 \/ i = 3 \/ i = 2 \/ i = 1 \/ i =
      0 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]; rfl

private theorem get_i64_eq_ref (mt : List Int) (i : Int) (h0 : 0 <= i) (h1 : i < aI64VecLenTyped mt) :
    jpeg_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold jpeg_checked_get_i64_typed; rw [dT (by simp only [lB]; omega)]

private theorem meta_write_rc (mt : List Int) (hm : 12 <= aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : Int) :
    jpeg_checked_jpeg_meta_rc_typed (jpeg_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) = s0 := by
  unfold jpeg_checked_jpeg_meta_rc_typed; rw [meta_write_len, dF (by omega), get_i64_eq_ref _ 0 (by omega)
    (by rw [meta_write_len]; omega), meta_write_ref mt hm _ _ _ _ _ _ _ _ _ _ _ _ 0 (by omega) (by omega)]; rfl

private theorem meta_fail_rc (mt : List Int) (hm : 12 <= aI64VecLenTyped mt) (err : Int) :
    jpeg_checked_jpeg_meta_rc_typed (jpeg_checked_meta_fail_typed mt err) = err :=
  meta_write_rc mt hm _ _ _ _ _ _ _ _ _ _ _ _

private theorem meta_fail_slots (mt : List Int) (hm : 12 <= aI64VecLenTyped mt) (err : Int)
    (i : Int) (hi0 : 1 <= i) (hi1 : i < 12) :
    aI64VecRefTyped (jpeg_checked_meta_fail_typed mt err) i = -1 := by
  unfold jpeg_checked_meta_fail_typed
  rw [meta_write_ref mt hm err (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) i (by omega) hi1]
  have hcases : i = 11 \/ i = 10 \/ i = 9 \/ i = 8 \/ i = 7 \/ i = 6 \/ i = 5 \/ i = 4 \/ i = 3 \/ i = 2 \/ i = 1 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem clear_short_meta_loop_len (mt : List Int) (rem : Int) (hrem : rem >= 0) :
    aI64VecLenTyped (jpeg_checked_clear_short_meta_loop_typed mt rem hrem) = aI64VecLenTyped mt := by
  fun_induction jpeg_checked_clear_short_meta_loop_typed mt rem hrem
  . rfl
  . rename_i ih; rw [ih, put_i64_len]

private theorem clear_short_meta_loop_ref (mt : List Int) (rem : Int) (hrem : rem >= 0) (j : Int)
    (hj0 : 0 <= j) (hj1 : j < rem) (hrem_le : rem <= aI64VecLenTyped mt) :
    aI64VecRefTyped (jpeg_checked_clear_short_meta_loop_typed mt rem hrem) j = -1 := by
  fun_induction jpeg_checked_clear_short_meta_loop_typed mt rem hrem generalizing j
  . omega
  . rename_i mt1 rem1 hrem1 hgt ih; by_cases hjeq : j = rem1 - 1
    . subst hjeq
      have hne_loop (m : List Int) (r : Int) (hr : r >= 0) (k : Int) (hk0 : 0 <= k) (hk1 : r <= k) :
          aI64VecRefTyped (jpeg_checked_clear_short_meta_loop_typed m r hr) k = aI64VecRefTyped m k := by
        fun_induction jpeg_checked_clear_short_meta_loop_typed m r hr
        . rfl
        . rename_i m2 r2 hr2 hgt2 ih2; rw [ih2 (by omega), put_i64_ref_ne _ _ _ _ hk0 (by omega)]
      rw [hne_loop _ _ _ (rem1 - 1) (by omega) (by omega)]; exact put_i64_ref_same mt1 (rem1 -
          1) (-1) (by omega) (by omega)
    . exact ih j hj0 (by omega) (by rw [put_i64_len]; omega)

private theorem clear_short_meta_len (mt : List Int) :
    aI64VecLenTyped (jpeg_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt := by
  unfold jpeg_checked_clear_short_meta_typed; dsimp only; split
  . rfl
  . exact clear_short_meta_loop_len mt (aI64VecLenTyped mt) (by omega)

private theorem clear_short_meta_ref (mt : List Int) (j : Int) (hj0 : 0 <= j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (jpeg_checked_clear_short_meta_typed mt) j = -1 := by
  unfold jpeg_checked_clear_short_meta_typed; dsimp only; rw [dF (by omega)]
  exact clear_short_meta_loop_ref mt (aI64VecLenTyped mt) (by omega) j hj0 hj1 (by omega)

private theorem get_u8_bounds (buf : List Int) (i : Int) :
    0 <= jpeg_checked_get_u8_typed buf i /\ jpeg_checked_get_u8_typed buf i <= 255 := by
  unfold jpeg_checked_get_u8_typed; split
  . exact alien_u8Ref_bounds buf i
  . omega

private theorem be16_bounds (buf : List Int) (p : Int) :
    0 <= jpeg_checked_be16_typed buf p /\ jpeg_checked_be16_typed buf p <= 65535 := by
  unfold jpeg_checked_be16_typed; have h0 := get_u8_bounds buf p; have h1 := get_u8_bounds buf (p + 1); omega

private theorem mask_set_nonneg (m k : Int) (hm : 0 <= m) :
    0 <= jpeg_checked_mask_set_typed m k := by
  unfold jpeg_checked_mask_set_typed jpeg_checked_bit4_typed; repeat (first | split | omega)

private theorem skip_ff_loop_range (buf : List Int) (i end_v fills rem : Int) (hrem : rem >= 0) (hi : 0 <= i) :
    let r := jpeg_checked_skip_ff_loop_typed buf i end_v fills rem hrem
    r = -2 \/ r = -3 \/ (i <= r /\ r < end_v /\ Ne (jpeg_checked_get_u8_typed buf r) 255) := by
  fun_induction jpeg_checked_skip_ff_loop_typed buf i end_v fills rem hrem with
  | case1 => exact Or.inl rfl
  | case2 => exact Or.inl rfl
  | case3 => exact Or.inr (Or.inl rfl)
  | case4 => rename_i ih; have h := ih (by omega); omega
  | case5 => rename_i _ hlt hne; exact Or.inr (Or.inr (And.intro (by omega) (And.intro (by omega) hne)))

private theorem dite_eq_or {P : Prop} [Decidable P] {A : Type} {a : P -> A} {b : Not P -> A} {Q : A -> Prop}
    (ha : forall h, Q (a h)) (hb : forall h, Q (b h)) : Q (if h : P then a h else b h) := by
  by_cases h : P
  . simp only [h, reduceDIte]; exact ha h
  . simp only [h, reduceDIte]; exact hb h

private theorem mask_or_nonneg (a b : Int) (ha : 0 <= a) :
    0 <= jpeg_checked_mask_or_typed a b := by
  unfold jpeg_checked_mask_or_typed
  have h0 : 0 <= (if _h : jpeg_checked_mask_has_p_typed b 0 = true then jpeg_checked_mask_set_typed a 0 else a) :=
    dite_eq_or (fun _ => mask_set_nonneg a 0 ha) (fun _ => ha)
  have h1 : 0 <= (if _h : jpeg_checked_mask_has_p_typed b 1 = true then jpeg_checked_mask_set_typed _ 1 else _) :=
    dite_eq_or (fun _ => mask_set_nonneg _ 1 h0) (fun _ => h0)
  have h2 : 0 <= (if _h : jpeg_checked_mask_has_p_typed b 2 = true then jpeg_checked_mask_set_typed _ 2 else _) :=
    dite_eq_or (fun _ => mask_set_nonneg _ 2 h1) (fun _ => h1)
  exact dite_eq_or (fun _ => mask_set_nonneg _ 3 h2) (fun _ => h2)

private theorem parse_dqt_loop_range (buf : List Int) (cur seg_end : Int) (allow_pq1 : Bool)
    (mask seen_pq1 rem : Int) (hrem : rem >= 0) (hm : 0 <= mask) (hs : 0 <= seen_pq1) :
    let r := jpeg_checked_parse_dqt_loop_typed buf cur seg_end allow_pq1 mask seen_pq1 rem hrem
    r = -7 \/ 0 <= r := by
  fun_induction jpeg_checked_parse_dqt_loop_typed buf cur seg_end allow_pq1 mask seen_pq1 rem hrem with
  | case1 => right; omega
  | case2 => left; rfl
  | case3 => left; rfl
  | case4 => left; rfl
  | case5 => left; rfl
  | case6 => rename_i ih; exact ih (mask_set_nonneg _ _ hm) hs
  | case7 => left; rfl
  | case8 => rename_i ih; exact ih (mask_set_nonneg _ _ hm) (by omega)
  | case9 => left; rfl

private theorem validate_dqt_seg_range (buf : List Int) (p end_v flags sof_m sof_12 dqt_m seen_pq1 : Int)
    (hm : 0 <= dqt_m) (hs : 0 <= seen_pq1) :
    let r := jpeg_checked_validate_dqt_seg_typed buf p end_v flags sof_m sof_12 dqt_m seen_pq1
    r = -2 \/ r = -7 \/ 0 <= r := by
  dsimp only
  unfold jpeg_checked_validate_dqt_seg_typed
  split
  . left; rfl
  . dsimp only; split
    . right; left; rfl
    . split
      . left; rfl
      . rcases parse_dqt_loop_range buf (p + 2) (p + jpeg_checked_be16_typed buf p)
                 (jpeg_checked_flag_set_p_typed flags 32 && (decide (sof_m = 0) || decide (sof_12 = 1)))
                 dqt_m seen_pq1 (jpeg_checked_be16_typed buf p)
                 (by omega) hm hs with h | h
        . right; left; exact h
        . right; right; exact h

private theorem dc_al_set_nonneg (dc_al k al : Int) (hd : 0 <= dc_al) (hal : 0 <= al) :
    0 <= jpeg_checked_dc_al_set_typed dc_al k al := by
  unfold jpeg_checked_dc_al_set_typed jpeg_checked_dc_al_get_typed jpeg_checked_pow16_typed; dsimp only
  have hc : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ (Ne k 0 /\ Ne k 1 /\ Ne k 2 /\ Ne k 3) := by omega
  rcases hc with rfl | rfl | rfl | rfl | h
  all_goals first | (rw [dF h.1, dF h.2.1, dF h.2.2.1, dF h.2.2.2, dT rfl]; exact hd)
                  | (repeat (first | rw [dT (by decide)] | rw [dF (by decide)]))
                    rw [alien_fdiv_pos_eq _ _ (by decide), alien_fmod_pos_eq _ _ (by decide)]; omega

private theorem dc_al_update_mask_nonneg (dc_al cmask al : Int) (hd : 0 <= dc_al) (hal : 0 <= al) :
    0 <= jpeg_checked_dc_al_update_mask_typed dc_al cmask al := by
  unfold jpeg_checked_dc_al_update_mask_typed
  have h0 : 0 <= (if _ : jpeg_checked_mask_has_p_typed cmask 0 = true then jpeg_checked_dc_al_set_typed dc_al 0 al else
      dc_al) :=
    dite_eq_or (fun _ => dc_al_set_nonneg dc_al 0 al hd hal) (fun _ => hd)
  have h1 : 0 <= (if _ : jpeg_checked_mask_has_p_typed cmask 1 = true then jpeg_checked_dc_al_set_typed _ 1 al else
      _) :=
    dite_eq_or (fun _ => dc_al_set_nonneg _ 1 al h0 hal) (fun _ => h0)
  have h2 : 0 <= (if _ : jpeg_checked_mask_has_p_typed cmask 2 = true then jpeg_checked_dc_al_set_typed _ 2 al else
      _) :=
    dite_eq_or (fun _ => dc_al_set_nonneg _ 2 al h1 hal) (fun _ => h1)
  exact dite_eq_or (fun _ => dc_al_set_nonneg _ 3 al h2 hal) (fun _ => h2)

private theorem parse_dht_loop_range (buf : List Int) (cur seg_end : Int) (is_sof0 allow_12 : Bool)
    (dc_m ac_m seen_bits rem : Int) (hrem : rem >= 0) (hdc : 0 <= dc_m) (hac : 0 <= ac_m) (hsb : 0 <= seen_bits) :
    let r := jpeg_checked_parse_dht_loop_typed buf cur seg_end is_sof0 allow_12 dc_m ac_m seen_bits rem hrem
    r = -8 \/ 0 <= r := by
  fun_induction jpeg_checked_parse_dht_loop_typed buf cur seg_end is_sof0 allow_12 dc_m ac_m seen_bits rem hrem with
  | case1 => right; omega
  | case2 => left; rfl
  | case3 => left; rfl
  | case4 => left; rfl
  | case5 => left; rfl
  | case6 => left; rfl
  | case7 =>
    rename_i ih; apply ih
    . apply dite_eq_or (Q := fun x => 0 <= x)
      . intro _; exact mask_set_nonneg _ _ hdc
      . intro _; exact hdc
    . apply dite_eq_or (Q := fun x => 0 <= x)
      . intro _; exact mask_set_nonneg _ _ hac
      . intro _; exact hac
    . omega

private theorem validate_dht_seg_range (buf : List Int) (p end_v flags sof_m sof_12 dc_m ac_m seen_bits : Int)
    (hdc : 0 <= dc_m) (hac : 0 <= ac_m) (hsb : 0 <= seen_bits) :
    let r := jpeg_checked_validate_dht_seg_typed buf p end_v flags sof_m sof_12 dc_m ac_m seen_bits
    r = -2 \/ r = -8 \/ 0 <= r := by
  dsimp only
  unfold jpeg_checked_validate_dht_seg_typed
  apply dite_eq_or (Q := fun r => r = -2 \/ r = -8 \/ 0 <= r)
  . intro _; left; rfl
  . intro _; dsimp only; apply dite_eq_or (Q := fun r => r = -2 \/ r = -8 \/ 0 <= r)
    . intro _; right; left; rfl
    . intro hge; apply dite_eq_or (Q := fun r => r = -2 \/ r = -8 \/ 0 <= r)
      . intro _; left; rfl
      . intro _
        rcases parse_dht_loop_range buf (p + 2) (p + jpeg_checked_be16_typed buf p)
                 (decide (sof_m = 192))
                 (jpeg_checked_flag_set_p_typed flags 32 && (decide (sof_m = 0) || decide (sof_12 = 1)))
                 dc_m ac_m seen_bits (jpeg_checked_be16_typed buf p) (by omega) hdc hac hsb with h | h
        . right; left; exact h
        . right; right; exact h

private theorem validate_sof_header_range (buf : List Int)
    (p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m ac_m max_dim max_pixels max_dec : Int) :
    let r := jpeg_checked_validate_sof_header_typed buf p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m
        ac_m max_dim max_pixels max_dec
    r = 0 \/ r = -2 \/ r = -4 \/ r = -5 \/ r = -6 \/ r = -7 \/ r = -8 := by
  let Q : Int -> Prop := fun r => r = 0 \/ r = -2 \/ r = -4 \/ r = -5 \/ r = -6 \/ r = -7 \/ r = -8
  change Q (jpeg_checked_validate_sof_header_typed buf p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m ac_m
      max_dim max_pixels max_dec)
  unfold jpeg_checked_validate_sof_header_typed
  repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
                  exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) |
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) |
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) |
                  (apply dite_eq_or (Q := Q) <;> intro _ <;> try dsimp only))

private theorem parse_sof_comps_range (buf : List Int) (base idx comps mcu cids tq_m rem : Int)
    (hrem : rem >= 0) (hcids : 0 <= cids) (htq : 0 <= tq_m) :
    let r := jpeg_checked_parse_sof_comps_typed buf base idx comps mcu cids tq_m rem hrem
    r = -5 \/ 0 <= r := by
  fun_induction jpeg_checked_parse_sof_comps_typed buf base idx comps mcu cids tq_m rem hrem with
  | case1 => right; omega
  | case2 => left; rfl
  | case3 => left; rfl
  | case4 cur_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih
    . have hc := get_u8_bounds buf (base + cur_idx * 3)
      have hp : 0 <= jpeg_checked_pow256_typed cur_idx := by
        unfold jpeg_checked_pow256_typed; repeat (first | split | omega)
      exact Int.add_nonneg hcids (Int.mul_nonneg hc.1 hp)
    . exact mask_set_nonneg _ _ htq

private theorem sos_comp_step_range (buf : List Int) (base j sof_m comps cids dc_m ac_m : Int)
    (need_dc need_ac : Bool) (prev_slot : Int) (hp : -1 <= prev_slot) :
    let r := jpeg_checked_sos_comp_step_typed buf base j sof_m comps cids dc_m ac_m need_dc need_ac prev_slot
    r = -9 \/ 0 <= r := by
  dsimp only
  unfold jpeg_checked_sos_comp_step_typed
  dsimp only
  apply dite_eq_or (Q := fun r => r = -9 \/ 0 <= r)
  . intro _; left; rfl
  . intro h1
    have hgt : jpeg_checked_find_cid_slot_typed cids comps (jpeg_checked_get_u8_typed buf (base + j *
        2)) > prev_slot := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega
    apply dite_eq_or (Q := fun r => r = -9 \/ 0 <= r)
    . intro _; left; rfl
    . intro _; apply dite_eq_or (Q := fun r => r = -9 \/ 0 <= r)
      . intro _; left; rfl
      . intro _; apply dite_eq_or (Q := fun r => r = -9 \/ 0 <= r)
        . intro _; left; rfl
        . intro _; right; omega

private theorem parse_sos_comps_range (buf : List Int) (base j ns sof_m comps cids dc_m ac_m : Int)
    (need_dc need_ac : Bool) (prev_slot seen rem : Int) (hrem : rem >= 0)
    (hp : -1 <= prev_slot) (hseen : 0 <= seen) :
    let r := jpeg_checked_parse_sos_comps_typed buf base j ns sof_m comps cids dc_m ac_m need_dc need_ac prev_slot seen
        rem hrem
    r = -9 \/ 0 <= r := by
  fun_induction jpeg_checked_parse_sos_comps_typed buf base j ns sof_m comps cids dc_m ac_m need_dc need_ac prev_slot
      seen rem hrem with
  | case1 => right; exact hseen
  | case2 => left; rfl
  | case3 cur_j cur_prev cur_seen _ _ _ _ _ _ =>
    have hr := sos_comp_step_range buf base cur_j sof_m comps cids dc_m ac_m need_dc need_ac cur_prev hp; omega
  | case4 cur_j cur_prev cur_seen _ _ _ _ _ _ ih =>
    exact ih (by omega) (mask_set_nonneg _ _ hseen)

private theorem scan_entropy_loop_range (buf : List Int) (i end_v dri : Int)
    (allow_rst : Bool) (exp_rst seg_has_data rem : Int) (hrem : rem >= 0) (hi : 0 <= i) :
    let r := jpeg_checked_scan_entropy_loop_typed buf i end_v dri allow_rst exp_rst seg_has_data rem hrem
    r = -10 \/ i <= r := by
  fun_induction jpeg_checked_scan_entropy_loop_typed buf i end_v dri allow_rst exp_rst seg_has_data rem hrem with
  | case1 => left; rfl
  | case2 => left; rfl
  | case3 =>
    rename_i ih
    rcases ih (by omega) with h | h
    . left; exact h
    . right; omega
  | case4 => left; rfl
  | case5 =>
    rename_i ih
    rcases ih (by omega) with h | h
    . left; exact h
    . right; omega
  | case6 => left; rfl
  | case7 => left; rfl
  | case8 => left; rfl
  | case9 cur_i =>
    rename_i ih; have hff := skip_ff_loop_range buf (cur_i + 1) end_v 0 18 (by omega) (by omega)
    rcases hff with h | h | h
    . omega
    . omega
    . have h0 : 0 <= jpeg_checked_skip_ff_loop_typed buf (cur_i + 1) end_v 0 18 (by omega) + 1 := by omega
      rcases ih h0 with h | h
      . left; exact h
      . right; exact Int.le_trans (by omega) h
  | case10 cur_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hff := skip_ff_loop_range buf (cur_i + 1) end_v 0 18 (by omega) (by omega)
    rcases hff with h | h | h
    . omega
    . omega
    . right; omega
  | case11 => left; rfl
  | case12 => left; rfl
  | case13 =>
    rename_i ih
    rcases ih (by omega) with h | h
    . left; exact h
    . right; omega
  | case14 => right; omega
  | case15 => left; rfl

private theorem scan_sos_entropy_range (buf : List Int) (scan_start end_v dri flags : Int) (hs : 0 <= scan_start) :
    let r := jpeg_checked_scan_sos_entropy_typed buf scan_start end_v dri flags
    r = -10 \/ 0 < r := by
  dsimp only
  unfold jpeg_checked_scan_sos_entropy_typed
  apply dite_eq_or (Q := fun r => r = -10 \/ 0 < r); . intro _; left; rfl
  intro hlt
  apply dite_eq_or (Q := fun r => r = -10 \/ 0 < r)
  . intro _; apply dite_eq_or (Q := fun r => r = -10 \/ 0 < r)
    . intro h1
      have h1' : scan_start + 1 < end_v := by
        by_cases h : scan_start + 1 < end_v
        . exact h
        . exfalso; simp only [h, reduceDIte, Bool.false_eq_true] at h1
      rcases scan_entropy_loop_range buf (scan_start + 2) end_v dri
               (jpeg_checked_flag_set_p_typed flags 16) 0 1 (end_v - (scan_start + 2))
               (by omega) (by omega) with h | h
      . left; exact h
      . right; omega
    . intro _; left; rfl
  . intro _
    rcases scan_entropy_loop_range buf (scan_start + 1) end_v dri
             (jpeg_checked_flag_set_p_typed flags 16) 0 1 (end_v - (scan_start + 1))
             (by omega) (by omega) with h | h
    . left; exact h
    . right; omega

private theorem validate_sos_header_range (buf : List Int)
    (p end_v flags sof_m comps cids sof_tq dqt_m dc_m ac_m scanned_m dc_init ac_init dc_al scans max_scans : Int) :
    let r := jpeg_checked_validate_sos_header_typed buf p end_v flags sof_m comps cids sof_tq dqt_m dc_m ac_m scanned_m
        dc_init ac_init dc_al scans max_scans
    r = -2 \/ r = -7 \/ r = -9 \/ r = -11 \/ 0 <= r := by
  let Q : Int -> Prop := fun r => r = -2 \/ r = -7 \/ r = -9 \/ r = -11 \/ 0 <= r
  change Q (jpeg_checked_validate_sos_header_typed buf p end_v flags sof_m comps cids sof_tq dqt_m dc_m ac_m scanned_m
      dc_init ac_init dc_al scans max_scans)
  unfold jpeg_checked_validate_sos_header_typed
  apply dite_eq_or (Q := Q); . intro _; right; right; left; rfl
  intro _
  apply dite_eq_or (Q := Q); . intro _; right; right; right; left; rfl
  intro _
  apply dite_eq_or (Q := Q); . intro _; right; left; rfl
  intro _
  apply dite_eq_or (Q := Q); . intro _; left; rfl
  intro _; dsimp only
  apply dite_eq_or (Q := Q); . intro _; left; rfl
  intro _
  apply dite_eq_or (Q := Q); . intro _; right; right; left; rfl
  intro _
  apply dite_eq_or (Q := Q); . intro _; right; right; left; rfl
  intro _
  apply dite_eq_or (Q := Q); . intro _; right; right; left; rfl
  intro _
  apply dite_eq_or (Q := Q)
  . intro hcm
    have hpc := parse_sos_comps_range buf (p + 3) 0 (jpeg_checked_get_u8_typed buf (p + 2))
                  sof_m comps cids
                  (if _h : jpeg_checked_flag_set_p_typed flags 8 = true then
                     jpeg_checked_mask_set_typed (jpeg_checked_mask_set_typed dc_m 0) 1 else dc_m)
                  (if _h : jpeg_checked_flag_set_p_typed flags 8 = true then
                     jpeg_checked_mask_set_typed (jpeg_checked_mask_set_typed ac_m 0) 1 else ac_m)
                  (decide (jpeg_checked_get_u8_typed buf (p + (3 + 2 * jpeg_checked_get_u8_typed buf (p + 2))) = 0) &&
                   decide ((jpeg_checked_get_u8_typed buf (p + (5 + 2 * jpeg_checked_get_u8_typed buf (p + 2)))).fdiv 16
                       = 0))
                  (decide (jpeg_checked_get_u8_typed buf (p + (4 + 2 * jpeg_checked_get_u8_typed buf (p + 2))) > 0))
                  (-1) 0 4 (by omega) (by omega) (by omega)
    dsimp only [Q]; omega
  . intro hge
    apply dite_eq_or (Q := Q); . intro _; right; right; left; rfl
    intro _
    apply dite_eq_or (Q := Q); . intro _; right; right; left; rfl
    intro _; right; right; right; right; omega

private theorem validate_dri_seg_range (buf : List Int) (p end_v : Int) :
    let r := jpeg_checked_validate_dri_seg_typed buf p end_v
    r = -2 \/ r = -11 \/ 0 <= r := by
  unfold jpeg_checked_validate_dri_seg_typed
  dsimp only
  split; . left; rfl
  split; . right; left; rfl
  split; . left; rfl
  right; right; exact (be16_bounds buf (p + 2)).1

private theorem validate_app_seg_range (buf : List Int) (p end_v meta_b max_meta : Int) :
    let r := jpeg_checked_validate_app_seg_typed buf p end_v meta_b max_meta
    r = -2 \/ r = -12 \/ 0 <= r := by
  unfold jpeg_checked_validate_app_seg_typed
  dsimp only
  split; . left; rfl
  split; . right; left; rfl
  split; . left; rfl
  split; . right; left; rfl
  rename_i h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  right; right; omega

private theorem get_put (m : List Int) (i j v : Int) (hj : 0 <= j) (hj1 : j < aI64VecLenTyped m) :
    jpeg_checked_get_i64_typed (jpeg_checked_put_i64_typed m i v) j =
      if j = i then v else jpeg_checked_get_i64_typed m j := by
  rw [get_i64_eq_ref _ _ hj (by rw [put_i64_len]; exact hj1), get_i64_eq_ref _ _ hj hj1]; split
  . subst j; exact put_i64_ref_same m _ v hj hj1
  . exact put_i64_ref_ne m i j v hj (by assumption)

private theorem get_mw (mt : List Int) (hm : 12 <= aI64VecLenTyped mt) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : Int)
    (i : Int) (hi0 : 0 <= i) (hi1 : i < 12) :
    jpeg_checked_get_i64_typed (jpeg_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else if i = 9 then s9 else if i = 10 then s10 else s11 := by
  rw [get_i64_eq_ref _ _ hi0 (by rw
                                   [meta_write_len]; omega)]; exact meta_write_ref mt hm _ _ _ _ _ _ _ _ _ _ _ _ i hi0
      hi1

private theorem fmod_nn (x n : Int) (hn : 0 < n) : 0 <= Int.fmod x n := by
  rw [alien_fmod_pos_eq _ _ (by omega)]; exact Int.emod_nonneg x (by omega)

private theorem step_one_marker_post (buf : List Int) (pos end_v flags max_dim max_pixels max_dec max_scans max_meta :
    Int) (mt : List Int) (hm : 12 <= aI64VecLenTyped mt) (hpos : 0 <= pos) (hdq : 0 <= jpeg_checked_get_i64_typed mt 6)
      (hdc : 0 <= jpeg_checked_get_i64_typed mt 7) (hac : 0 <= jpeg_checked_get_i64_typed mt 8) :
    let m1 := jpeg_checked_step_one_marker_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta mt
    aI64VecLenTyped m1 = aI64VecLenTyped mt /\
    ((jpeg_checked_get_i64_typed m1 0 > 0 /\ 0 <= jpeg_checked_get_i64_typed m1 6 /\ 0 <= jpeg_checked_get_i64_typed m1
      7 /\ 0 <= jpeg_checked_get_i64_typed m1 8) \/ jpeg_checked_get_i64_typed m1 0 = 0 \/ (exists err, -13 <= err /\
      err <= -1 /\ m1 = jpeg_checked_meta_fail_typed mt err)) := by
  let Q : List Int -> Prop := fun m1 => aI64VecLenTyped m1 = aI64VecLenTyped mt /\
    ((jpeg_checked_get_i64_typed m1 0 > 0 /\ 0 <= jpeg_checked_get_i64_typed m1 6 /\ 0 <= jpeg_checked_get_i64_typed m1
        7
      /\ 0 <= jpeg_checked_get_i64_typed m1 8) \/ jpeg_checked_get_i64_typed m1 0 = 0 \/
     (exists err, -13 <= err /\ err <= -1 /\ m1 = jpeg_checked_meta_fail_typed mt err))
  have hfail (err : Int) (h1 : -13 <= err) (h2 : err <= -1) : Q (jpeg_checked_meta_fail_typed mt err) :=
    And.intro (meta_fail_len mt err) (Or.inr (Or.inr (Exists.intro err (And.intro h1 (And.intro h2 rfl)))))
  change Q (jpeg_checked_step_one_marker_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta mt)
  unfold jpeg_checked_step_one_marker_typed
  apply dite_eq_or (Q := Q); . intro _; exact hfail (-3) (by omega) (by omega)
  intro _; dsimp only; have hff := skip_ff_loop_range buf (pos + 1) end_v 0 18 (by omega) (by omega)
  apply dite_eq_or (Q := Q); . intro hmp; exact hfail _ (by omega) (by omega)
  intro hmp; generalize hMP : jpeg_checked_skip_ff_loop_typed buf (pos + 1) end_v 0 18 = MP at *
  have hmp_ge : pos + 1 <= MP := by omega
  have hbe := be16_bounds buf (MP + 1); have h6a := fmod_nn (jpeg_checked_get_i64_typed mt 6) 16 (by decide)
  have h6b := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 16) 2 (by decide)
  have h6c := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 32) 16 (by decide)
  have h6d := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 512) 2 (by decide)
  have h6e := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 1024) 2 (by decide)
  have h6f := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 2048) 2 (by decide)
  have h7a := fmod_nn (jpeg_checked_get_i64_typed mt 7) 16 (by decide)
  have h7b := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 7) 16) 16 (by decide)
  have h8a := fmod_nn (jpeg_checked_get_i64_typed mt 8) 16 (by decide)
  have h8b := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 8) 16) 16 (by decide)
  have h8c := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 8) 256) 16 (by decide)
  have h8d := fmod_nn (Int.fdiv (jpeg_checked_get_i64_typed mt 8) 4096) 65536 (by decide)
  apply dite_eq_or (Q := Q); . intro _; exact hfail (-3) (by omega) (by omega)
  intro _; apply dite_eq_or (Q := Q)
  . intro _; apply dite_eq_or (Q := Q); . intro _; exact hfail (-11) (by omega) (by omega)
    intro _; apply dite_eq_or (Q := Q); . intro _; exact hfail (-9) (by omega) (by omega)
    intro _; apply dite_eq_or (Q := Q); . intro _; exact hfail (-3) (by omega) (by omega)
    intro _; refine And.intro (meta_write_len mt _ _ _ _ _ _ _ _ _ _ _ _) (Or.inr (Or.inl ?_))
    rw [get_i64_eq_ref _ 0 (by omega) (by rw [meta_write_len]; omega), meta_write_ref mt hm 0 _ _ _ _ _ _ _ _ _ _ _ 0
      (by omega) (by omega)]; rfl
  intro _; apply dite_eq_or (Q := Q)
  . intro _; have hr := validate_dqt_seg_range buf (MP + 1) end_v flags (jpeg_checked_get_i64_typed mt 4)
      (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 512) 2) (Int.fmod (jpeg_checked_get_i64_typed mt 6) 16)
      (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 16) 2) h6a h6b
    apply dite_eq_or (Q := Q); . intro hnm; exact hfail _ (by omega) (by omega)
    intro hnm; refine And.intro (by simp only [put_i64_len]) (Or.inl ?_)
    simp (disch := (try simp only [put_i64_len]) <;> omega) only [get_put, Int.reduceEq, ite_true, ite_false]; omega
  intro _; apply dite_eq_or (Q := Q)
  . intro _; have hr := validate_dht_seg_range buf (MP + 1) end_v flags (jpeg_checked_get_i64_typed mt 4)
      (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 512) 2) (Int.fmod (jpeg_checked_get_i64_typed mt 7) 16)
      (Int.fmod (jpeg_checked_get_i64_typed mt 8) 16) (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 1024) 2 +
      Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 2048) 2 * 2) h7a h8a (by omega)
    apply dite_eq_or (Q := Q); . intro hpk; exact hfail _ (by omega) (by omega)
    intro hpk; refine And.intro (by simp only [put_i64_len]) (Or.inl ?_)
    generalize jpeg_checked_validate_dht_seg_typed _ _ _ _ _ _ _ _ _ = PK at *
    have := fmod_nn (Int.fdiv PK 256) 2 (by decide); have := fmod_nn (Int.fdiv PK 512) 2 (by decide)
    have := fmod_nn PK 16 (by decide); have := fmod_nn (Int.fdiv PK 16) 16 (by decide)
    simp (disch := (try simp only [put_i64_len]) <;> omega) only [get_put, Int.reduceEq, ite_true, ite_false]; omega
  intro _; apply dite_eq_or (Q := Q)
  . intro _; have hr := validate_sof_header_range buf (MP + 1) end_v (jpeg_checked_get_u8_typed buf MP) flags
      (jpeg_checked_get_i64_typed mt 4) (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 16) 2)
      (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 1024) 2)
      (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 2048) 2) (Int.fmod (jpeg_checked_get_i64_typed mt 7) 16)
      (Int.fmod (jpeg_checked_get_i64_typed mt 8) 16) max_dim max_pixels max_dec
    apply dite_eq_or (Q := Q); . intro hrc; exact hfail _ (by omega) (by omega)
    intro _; have hpk_r := parse_sof_comps_range buf (MP + 1 + 8) 0 (jpeg_checked_get_u8_typed buf (MP + 1 + 7)) 0 0 0 4
      (by omega) (by omega) (by omega)
    apply dite_eq_or (Q := Q); . intro hpk; exact hfail _ (by omega) (by omega)
    intro hpk; refine And.intro (meta_write_len mt _ _ _ _ _ _ _ _ _ _ _ _) (Or.inl ?_)
    have hntq : 0 <= Int.fdiv (jpeg_checked_parse_sof_comps_typed buf (MP + 1 + 8) 0
      (jpeg_checked_get_u8_typed buf (MP + 1 + 7)) 0 0 0 4) 4294967296 := by rw [alien_fdiv_pos_eq _ _
                                                                               (by decide)]; omega
    have hn12 : 0 <= (if _h : jpeg_checked_get_u8_typed buf (MP + 1 + 2) = 12 then (1 : Int) else 0) :=
      dite_eq_or (fun _ => by omega) (fun _ => by omega)
    simp (disch := omega) only [get_mw mt hm, Int.reduceEq, ite_true, ite_false]; omega
  intro _; apply dite_eq_or (Q := Q)
  . intro _; have hr := validate_sos_header_range buf (MP + 1) end_v flags (jpeg_checked_get_i64_typed mt 4)
      (jpeg_checked_get_i64_typed mt 3) (jpeg_checked_get_i64_typed mt 11)
      (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 6) 32) 16) (Int.fmod (jpeg_checked_get_i64_typed mt 6) 16)
      (Int.fmod (jpeg_checked_get_i64_typed mt 7) 16) (Int.fmod (jpeg_checked_get_i64_typed mt 8) 16)
      (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 7) 16) 16) (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt
          8)
      16) 16) (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 8) 256) 16)
      (Int.fmod (Int.fdiv (jpeg_checked_get_i64_typed mt 8) 4096) 65536) (jpeg_checked_get_i64_typed mt 5) max_scans
    apply dite_eq_or (Q := Q); . intro hcm; exact hfail _ (by omega) (by omega)
    intro hcm; have hsc := scan_sos_entropy_range buf ((MP + 1) + jpeg_checked_be16_typed buf (MP + 1)) end_v
      (jpeg_checked_get_i64_typed mt 9) flags (by omega)
    apply dite_eq_or (Q := Q); . intro hnpos; exact hfail _ (by omega) (by omega)
    intro hnpos; refine And.intro (by simp only [put_i64_len]) (Or.inl ?_)
    simp (disch := (try simp only [put_i64_len]) <;> omega) only [get_put, Int.reduceEq, ite_true, ite_false]
    refine And.intro (by omega) (And.intro hdq (And.intro (Int.add_nonneg h7a (Int.mul_nonneg (mask_or_nonneg _ _ h7b)
      (by omega))) (Int.add_nonneg h8a (Int.add_nonneg (Int.mul_nonneg (dite_eq_or (fun _ => mask_or_nonneg _ _ h8b)
      (fun _ => h8b)) (by omega)) (Int.add_nonneg (Int.mul_nonneg (dite_eq_or (fun _ => mask_or_nonneg _ _ h8c)
      (fun _ => h8c)) (by omega)) (Int.mul_nonneg (dite_eq_or (fun _ => dc_al_update_mask_nonneg _ _ _ h8d
      (fmod_nn _ _ (by decide))) (fun _ => h8d)) (by omega)))))))
  intro _; apply dite_eq_or (Q := Q)
  . intro _; have hr := validate_dri_seg_range buf (MP + 1) end_v
    apply dite_eq_or (Q := Q); . intro hndri; exact hfail _ (by omega) (by omega)
    intro _; refine And.intro (by simp only [put_i64_len]) (Or.inl ?_)
    simp (disch := (try simp only [put_i64_len]) <;> omega) only [get_put, Int.reduceEq, ite_true, ite_false]; omega
  intro _; apply dite_eq_or (Q := Q)
  . intro _; have hr := validate_app_seg_range buf (MP + 1) end_v (jpeg_checked_get_i64_typed mt 10) max_meta
    apply dite_eq_or (Q := Q); . intro hnmb; exact hfail _ (by omega) (by omega)
    intro _; refine And.intro (by simp only [put_i64_len]) (Or.inl ?_)
    simp (disch := (try simp only [put_i64_len]) <;> omega) only [get_put, Int.reduceEq, ite_true, ite_false]; omega
  intro _; apply dite_eq_or (Q := Q); . intro _; exact hfail (-6) (by omega) (by omega)
  intro _; exact hfail _ (by omega) (by omega)

private theorem parse_markers_loop_post (buf : List Int) (pos end_v flags max_dim max_pixels max_dec max_scans max_meta
    : Int)
    (mt : List Int) (rem : Int) (hrem : rem >= 0) (hm : 12 <= aI64VecLenTyped mt) (hpos : 0 <= pos)
    (hdq : 0 <= jpeg_checked_get_i64_typed mt 6)
    (hdc : 0 <= jpeg_checked_get_i64_typed mt 7)
    (hac : 0 <= jpeg_checked_get_i64_typed mt 8) :
    let res := jpeg_checked_parse_markers_loop_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta
        mt rem hrem
    aI64VecLenTyped res = aI64VecLenTyped mt /\
    (jpeg_checked_jpeg_meta_rc_typed res = 0 \/ (-13 <= jpeg_checked_jpeg_meta_rc_typed res /\
      jpeg_checked_jpeg_meta_rc_typed res <= -1 /\
      forall i : Int, 1 <= i -> i < 12 -> aI64VecRefTyped res i = -1)) := by
  fun_induction jpeg_checked_parse_markers_loop_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta
      mt
    rem hrem with
  | case1 | case2 =>
    dsimp only; rw [meta_fail_rc _ hm (-2)]
    exact And.intro (meta_fail_len _ (-2)) (Or.inr (And.intro (by decide) (And.intro (by decide) (meta_fail_slots _ hm
      (-2)))))
  | case3 =>
    rename_i cur_pos cur_mt _ _ _ _ m1 st hst; dsimp only [m1, st] at *
    have hstep := step_one_marker_post buf cur_pos end_v flags max_dim max_pixels max_dec max_scans max_meta cur_mt hm
        hpos
      hdq hdc hac
    rcases hstep.2 with h | h | h
    . omega
    . refine And.intro hstep.1 (Or.inl ?_); unfold jpeg_checked_jpeg_meta_rc_typed; rw [dF (by rw [hstep.1]; omega)]
      exact h
    . refine Exists.elim h (fun err herr => ?_); rw [herr.2.2, meta_fail_rc cur_mt hm err]
      exact And.intro (meta_fail_len cur_mt err) (Or.inr (And.intro herr.1 (And.intro herr.2.1 (meta_fail_slots cur_mt
        hm err))))
  | case4 =>
    rename_i cur_pos cur_mt _ _ _ _ m1 st hst ih; dsimp only [m1, st] at *
    have hstep := step_one_marker_post buf cur_pos end_v flags max_dim max_pixels max_dec max_scans max_meta cur_mt hm
        hpos
      hdq hdc hac
    rcases hstep.2 with h | h | h
    . have hrec := ih (by omega) (by omega) h.2.1 h.2.2.1 h.2.2.2; exact And.intro (by rw [hrec.1, hstep.1]) hrec.2
    . omega
    . refine Exists.elim h (fun err herr => ?_); rw [herr.2.2] at hst; have hrc := meta_fail_rc cur_mt hm err
      unfold jpeg_checked_jpeg_meta_rc_typed at hrc; rw [meta_fail_len, dF (by omega)] at hrc; omega

/-! ## Section 2: Core Universal Theorems (Pass 1) -/

/-- Universal metadata initialization and undersized-metadata clearing:
    `jpeg-meta-new` allocates exactly 12 slots all initialized to `-1` (`jpeg-meta-rc = -1`),
    and `jpeg-validate-into` clears ALL available slots `0..len(meta)-1` of any undersized
    `meta` (`< 12` slots) to `-1` via `clear-short-meta` while preserving length and reporting `-1`. -/
theorem jpeg_meta_new_and_undersized_meta_universal
    (buf : List Int) (pos end_v flags max_dim max_pixels max_dec max_scans max_meta : Int)
    (mt : List Int) (hsmall : aI64VecLenTyped mt < 12) :
    let res := jpeg_checked_jpeg_validate_into_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta
        mt
    aI64VecLenTyped jpeg_checked_jpeg_meta_new_typed = 12 /\
    jpeg_checked_jpeg_meta_rc_typed jpeg_checked_jpeg_meta_new_typed = -1 /\
    (forall i : Int, 0 <= i -> i < 12 -> aI64VecRefTyped jpeg_checked_jpeg_meta_new_typed i = -1) /\
    aI64VecLenTyped res = aI64VecLenTyped mt /\
    (forall j : Int, 0 <= j -> j < aI64VecLenTyped mt -> aI64VecRefTyped res j = -1) /\
    jpeg_checked_jpeg_meta_rc_typed res = -1 /\
    jpeg_checked_jpeg_meta_rc_typed mt = -1 := by
  dsimp only
  have hres : jpeg_checked_jpeg_validate_into_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta mt
      =
      jpeg_checked_clear_short_meta_typed mt := by unfold jpeg_checked_jpeg_validate_into_typed; rw [dT hsmall]
  refine And.intro (alien_i64Len_make 12 (-1) (by omega)) (And.intro rfl (And.intro (fun i hi0 hi1 => alien_i64Ref_make
    12 (-1) i hi0 hi1) (And.intro (by rw [hres]; exact clear_short_meta_len mt) (And.intro (fun j hj0 hj1 => by
    rw [hres]; exact clear_short_meta_ref mt j hj0 hj1) (And.intro ?_ ?_)))))
  . rw [hres]; unfold jpeg_checked_jpeg_meta_rc_typed; rw [clear_short_meta_len, dT hsmall]
  . unfold jpeg_checked_jpeg_meta_rc_typed; rw [dT hsmall]

/-- Universal error-code range & metadata clearing on EVERY error path:
    For any input buffer and any `meta` with `>= 12` slots, `jpeg-validate-into` preserves
    `len(meta)` and either succeeds (`rc = 0`) or returns an exact error code in `-13 .. -1`
    with EVERY metadata slot `1 .. 11` cleared to `-1`. -/
theorem jpeg_meta_cleared_on_every_error_universal
    (buf : List Int)
    (pos end_v flags max_dim max_pixels max_dec max_scans max_meta : Int)
    (mt : List Int) (hm : 12 <= aI64VecLenTyped mt) :
    let res := jpeg_checked_jpeg_validate_into_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta
        mt
    let rc := jpeg_checked_jpeg_meta_rc_typed res
    aI64VecLenTyped res = aI64VecLenTyped mt /\
    (rc = 0 \/ (-13 <= rc /\ rc <= -1 /\ forall i : Int, 1 <= i -> i < 12 -> aI64VecRefTyped res i = -1)) := by
  dsimp only; unfold jpeg_checked_jpeg_validate_into_typed; rw [dF (by omega)]
  have hF (e : Int) (h1 : -13 <= e) (h2 : e <= -1) : aI64VecLenTyped (jpeg_checked_meta_fail_typed mt e) =
      aI64VecLenTyped mt /\ (jpeg_checked_jpeg_meta_rc_typed (jpeg_checked_meta_fail_typed mt e) = 0 \/
      (-13 <= jpeg_checked_jpeg_meta_rc_typed (jpeg_checked_meta_fail_typed mt e) /\
      jpeg_checked_jpeg_meta_rc_typed (jpeg_checked_meta_fail_typed mt e) <= -1 /\ forall i : Int, 1 <= i -> i < 12 ->
      aI64VecRefTyped (jpeg_checked_meta_fail_typed mt e) i = -1)) := by
    rw [meta_fail_rc mt hm e]
    exact And.intro (meta_fail_len mt e) (Or.inr (And.intro h1 (And.intro h2 (fun i h1 h2 => meta_fail_slots mt hm e i
      h1 h2))))
  unfold jpeg_checked_check_bounds_typed jpeg_checked_jpeg_flags_valid_p_typed; have hn := alien_u8Len_nonneg buf
  by_cases hb1 : pos < 0 \/ end_v < pos \/ end_v > aU8VecLenTyped buf \/ flags < 0 \/ flags > 63 \/ max_dim < 1 \/
    max_pixels < 1 \/ max_dec < 1 \/ max_scans < 1 \/ max_meta < 0
  . rw [dT (by simp only [lB]; omega)]; exact hF _ (by decide) (by decide)
  rw [dF (by simp only [lB]; omega)]
  by_cases hb2 : end_v - pos <= 2 \/ Not (jpeg_checked_get_u8_typed buf pos = 255) \/
    Not (jpeg_checked_get_u8_typed buf (pos + 1) = 216)
  . rw [dT (by simp only [lB]; omega)]; exact hF _ (by decide) (by decide)
  rw [dF (by simp only [lB]; omega)]
  have hlen0 := meta_write_len mt (pos + 2) 0 0 0 0 0 0 0 0 0 0 0
  have hloop := parse_markers_loop_post buf (pos + 2) end_v flags max_dim max_pixels max_dec max_scans max_meta
    (jpeg_checked_meta_write_typed mt (pos + 2) 0 0 0 0 0 0 0 0 0 0 0) (end_v - (pos + 2)) (by omega) (by omega)
    (by omega) (by rw [get_mw mt hm _ _ _ _ _ _ _ _ _ _ _ _ 6 (by omega) (by omega)]; simp)
    (by rw [get_mw mt hm _ _ _ _ _ _ _ _ _ _ _ _ 7 (by omega) (by omega)]; simp)
    (by rw [get_mw mt hm _ _ _ _ _ _ _ _ _ _ _ _ 8 (by omega) (by omega)]; simp)
  exact And.intro (by rw [hloop.1, hlen0]) hloop.2

/-- Universal wrapper propagation (`jpeg-validate`, `jpeg-valid?`, `jpeg-validate-checked`)
    and `jpeg-flags-valid?` exact bitmask range (`0 .. 63`). -/
theorem jpeg_wrapper_propagation_universal
    (buf : List Int) (pos end_v flags max_dim max_pixels max_dec max_scans max_meta : Int) :
    (jpeg_checked_jpeg_flags_valid_p_typed flags = true <-> 0 <= flags /\ flags <= 63) /\
    (jpeg_checked_jpeg_valid_p_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta =
      decide (jpeg_checked_jpeg_validate_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta =
          0)) /\
    (let m := jpeg_checked_jpeg_validate_into_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta
        jpeg_checked_jpeg_meta_new_typed
     let rc := jpeg_checked_jpeg_validate_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta
     let chk := jpeg_checked_jpeg_validate_checked_typed buf pos end_v flags max_dim max_pixels max_dec max_scans
         max_meta
     (rc = 0 -> chk = ResultResult.result_ok (jpeg_checked_get_i64_typed m 11)) /\
     (Ne rc 0 -> chk = ResultResult.result_err (jpeg_checked_jpeg_err_msg_typed rc))) := by
  refine And.intro (by unfold jpeg_checked_jpeg_flags_valid_p_typed; simp only [lB, ge_iff_le]) (And.intro rfl ?_)
  dsimp only; refine And.intro (fun hrc => ?_) (fun hrc => ?_)
  all_goals unfold jpeg_checked_jpeg_validate_checked_typed; dsimp only; unfold jpeg_checked_jpeg_validate_typed at hrc
  . simp only [hrc, reduceDIte]
  . unfold jpeg_checked_jpeg_validate_typed; simp only [hrc, reduceDIte]

/-- Universal 61-bit fixnum range safety (`<= 2^60 - 1`), overflow-free `add-bounded` & `check-span`,
    and overflow-free SOF dimension/pixel/decoded-byte caps (`w * h <= max-pixels` and
    `w * h * comps * bytes_per_sample <= max-decoded-bytes`, with 2 bytes/sample for 12-bit frames). -/
theorem jpeg_fixnum61_and_overflow_free_bounds_universal
    (a b n pos k : Int)
    (buf : List Int) (p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m ac_m max_dim max_pixels max_dec :
        Int) :
    jpeg_checked_max_fixnum_typed = 2 ^ 60 - 1 /\
    (jpeg_checked_add_bounded_typed a b = if a < 0 \/ b < 0 \/ a + b > 2 ^ 60 - 1 then -1 else a + b) /\
    (jpeg_checked_check_span_typed n pos k = true <-> 0 <= n /\ 0 <= pos /\ 0 <= k /\ pos + k <= n) /\
    (jpeg_checked_validate_sof_header_typed buf p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m ac_m
        max_dim max_pixels max_dec = 0 ->
      let prec := jpeg_checked_get_u8_typed buf (p + 2)
      let h := jpeg_checked_be16_typed buf (p + 3)
      let w := jpeg_checked_be16_typed buf (p + 5)
      let comps := jpeg_checked_get_u8_typed buf (p + 7)
      let bps : Int := if prec = 12 then 2 else 1
      1 <= w /\ w <= max_dim /\ 1 <= h /\ h <= max_dim /\
      w * h <= max_pixels /\ ((w * h) * comps) * bps <= max_dec) := by
  refine And.intro rfl (And.intro ?_ (And.intro ?_ (fun hok => ?_)))
  . unfold jpeg_checked_add_bounded_typed jpeg_checked_max_fixnum_typed; simp only [dite_eq_ite, lB]; repeat' split
    all_goals omega
  . unfold jpeg_checked_check_span_typed; simp only [lB]; omega
  . dsimp only; unfold jpeg_checked_validate_sof_header_typed at hok
    repeat (first | (have := dpF hok (by decide); rw [dF this] at hok) | dsimp only at hok)
    clear hok
    generalize jpeg_checked_be16_typed buf (p + 5) = W at *; generalize jpeg_checked_be16_typed buf (p + 3) = H at *
    generalize jpeg_checked_get_u8_typed buf (p + 7) = C at *
    simp only [lB] at *; simp (disch := omega) only [alien_fdiv_pos_eq] at *
    have h1 := Int.mul_le_mul_of_nonneg_right (show W <= max_pixels / H by omega) (show 0 <= H by omega)
    have h2 := Int.ediv_mul_le max_pixels (show Ne H 0 by omega); have h3 := Int.ediv_mul_le max_dec (show Ne C 0
        by omega)
    refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      ?_))))
    by_cases h12 : jpeg_checked_get_u8_typed buf (p + 2) = 12
    . simp only [h12, dite_true, ite_true] at *
      have h4 := Int.mul_le_mul_of_nonneg_right (show W * H * 2 <= max_dec / C by omega) (show 0 <= C by omega)
      rw [Int.mul_right_comm (W * H) C 2]; omega
    . simp only [h12, dite_false, ite_false, Int.mul_one] at *
      have h4 := Int.mul_le_mul_of_nonneg_right (show W * H <= max_dec / C by omega) (show 0 <= C by omega); omega

/-- Universal SOI (`0xFF 0xD8`) mismatch rejection (`-2`), bad bounds/flags/caps rejection (`-1`),
    and truncated `< 4` byte input rejection (`<= 2` bytes -> `-2`; `3` bytes -> `-2` or `-3`). -/
theorem jpeg_soi_mismatch_and_short_input_rejection_universal
    (buf : List Int) (pos end_v flags max_dim max_pixels max_dec max_scans max_meta : Int)
    (mt : List Int) (hm : 12 <= aI64VecLenTyped mt)
    (hb : jpeg_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true)
    (hf : jpeg_checked_jpeg_flags_valid_p_typed flags = true)
    (hcaps : 1 <= max_dim /\ 1 <= max_pixels /\ 1 <= max_dec /\ 1 <= max_scans /\ 0 <= max_meta) :
    let rc := jpeg_checked_jpeg_meta_rc_typed
      (jpeg_checked_jpeg_validate_into_typed buf pos end_v flags max_dim max_pixels max_dec max_scans max_meta mt)
    ((Ne (jpeg_checked_get_u8_typed buf pos) 255 \/ Ne (jpeg_checked_get_u8_typed buf (pos + 1)) 216) -> rc = -2) /\
    (end_v - pos <= 2 -> rc = -2) /\
    (end_v - pos < 4 -> rc = -2 \/ rc = -3) := by
  dsimp only; unfold jpeg_checked_check_bounds_typed at hb; unfold jpeg_checked_jpeg_flags_valid_p_typed at hf
  simp only [lB] at hb hf; unfold jpeg_checked_jpeg_validate_into_typed jpeg_checked_check_bounds_typed
    jpeg_checked_jpeg_flags_valid_p_typed
  rw [dF (by omega), dF (by simp only [lB]; omega)]
  refine And.intro (fun hsoi => ?_) (And.intro (fun hle => ?_) (fun hlt4 => ?_))
  . rw [dT (by simp only [lB]; omega), meta_fail_rc mt hm]
  . rw [dT (by simp only [lB]; omega), meta_fail_rc mt hm]
  by_cases hsoi : end_v - pos <= 2 \/ Not (jpeg_checked_get_u8_typed buf pos = 255) \/
    Not (jpeg_checked_get_u8_typed buf (pos + 1) = 216)
  . rw [dT (by simp only [lB]; omega), meta_fail_rc mt hm]; exact Or.inl rfl
  rw [dF (by simp only [lB]; omega)]
  generalize hM : jpeg_checked_meta_write_typed mt (pos + 2) 0 0 0 0 0 0 0 0 0 0 0 = M
  have hM12 : 12 <= aI64VecLenTyped M := by rw [<- hM, meta_write_len]; exact hm
  have hst (e : Int) : jpeg_checked_get_i64_typed (jpeg_checked_meta_fail_typed M e) 0 = e := by
    have h := meta_fail_rc M hM12 e; unfold jpeg_checked_jpeg_meta_rc_typed at h; rwa [meta_fail_len,
        dF (by omega)] at h
  unfold jpeg_checked_parse_markers_loop_typed; rw [dF (by omega), dF (by omega)]; dsimp only
  unfold jpeg_checked_step_one_marker_typed
  by_cases h1 : (!decide (jpeg_checked_get_u8_typed buf (pos + 2) = 255)) = true
  . rw [dT h1, hst, dT (by omega), meta_fail_rc M hM12]; exact Or.inr rfl
  have hff : jpeg_checked_skip_ff_loop_typed buf (pos + 2 + 1) end_v 0 18 = -2 := by
    unfold jpeg_checked_skip_ff_loop_typed; rw [dF (by omega), dT (by omega)]
  rw [dF h1]; dsimp only; rw [hff, dT (show (-2 : Int) < 0 by decide), hst, dT (by omega), meta_fail_rc M hM12]
  exact Or.inl rfl

/-- Universal encoder size (`146` bytes) & undersized-dst / invalid-gray error safety (`-14`,
    leaving `dst` completely untouched on every error). -/
theorem jpeg_encode_1x1_size_and_error_safety_universal (gray dst_len wp : Int) (dst : List Int) :
    jpeg_checked_jpeg_encode_1x1_gray_size_typed = 146 /\
    (jpeg_checked_jpeg_encode_1x1_gray_check_typed gray dst_len wp = if 0 <= gray /\ gray <= 255 /\ 0 <= dst_len /\ 0 <=
      wp /\ wp + 146 <= dst_len then 146 else -14) /\
    ((gray < 0 \/ gray > 255 \/ wp < 0 \/ wp + 146 > aU8VecLenTyped dst) -> jpeg_checked_jpeg_encode_1x1_gray_into_typed
      gray dst wp = dst) := by
  have hchk (g dl w : Int) : jpeg_checked_jpeg_encode_1x1_gray_check_typed g dl w =
      if 0 <= g /\ g <= 255 /\ 0 <= dl /\ 0 <= w /\ w + 146 <= dl then 146 else -14 := by
    unfold jpeg_checked_jpeg_encode_1x1_gray_check_typed jpeg_checked_check_span_typed; simp only [dite_eq_ite, lB]
    repeat' split
    all_goals omega
  refine And.intro rfl (And.intro (hchk gray dst_len wp) (fun herr => ?_))
  unfold jpeg_checked_jpeg_encode_1x1_gray_into_typed; rw [hchk gray (aU8VecLenTyped dst) wp, ite_eq_right (by omega),
    dT (by omega)]

/-! ## Section 3: ITU-T T.81 Domain Universal Theorems (Pass 2) -/

private def sofMcuSum (buf : List Int) (base : Int) (idx : Nat) : Nat -> Int
  | 0 => 0
  | n + 1 =>
    let hv := jpeg_checked_get_u8_typed buf (base + (idx : Int) * 3 + 1)
    (hv.fdiv 16) * (hv.fmod 16) + sofMcuSum buf base (idx + 1) n

private theorem parse_sof_comps_inv (buf : List Int) (base idx comps mcu cids tq_m rem : Int)
    (hrem : rem >= 0) (hidx0 : 0 <= idx) (hidx_le : idx <= comps) (hmcu : mcu <= 10)
    (hok : 0 <= jpeg_checked_parse_sof_comps_typed buf base idx comps mcu cids tq_m rem hrem) :
    (forall k : Int, idx <= k -> k < comps ->
      let off := base + k * 3
      let hv := jpeg_checked_get_u8_typed buf (off + 1)
      let tq := jpeg_checked_get_u8_typed buf (off + 2)
      1 <= hv.fdiv 16 /\ hv.fdiv 16 <= 4 /\ 1 <= hv.fmod 16 /\ hv.fmod 16 <= 4 /\ tq <= 3) /\
    mcu + sofMcuSum buf base idx.toNat (comps - idx).toNat <= 10 := by
  fun_induction jpeg_checked_parse_sof_comps_typed buf base idx comps mcu cids tq_m rem hrem with
  | case1 cur_idx _ _ _ _ _ hge =>
    rw [show (comps - cur_idx).toNat = 0 by omega]; unfold sofMcuSum
    exact And.intro (fun k hk1 hk2 => by omega) (by omega)
  | case2 => omega
  | case3 => omega
  | case4 cur_idx cur_mcu =>
    rename_i hbad ih
    have hcond : Not ((jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fdiv 16 < 1) /\
        Not ((jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fdiv 16 > 4) /\
        Not ((jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fmod 16 < 1) /\
        Not ((jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fmod 16 > 4) /\
        Not (cur_mcu + (jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fdiv 16 *
          (jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fmod 16 > 10) /\
        Not (jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 2) > 3) := by
      repeat' apply And.intro
      all_goals intro h; apply hbad; repeat (first | rfl | (split <;> try omega))
    have hnmcu : cur_mcu + (jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fdiv 16 *
        (jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fmod 16 <= 10 := by omega
    have hrec := ih (by omega) (by omega) hnmcu hok
    have hstep : (comps - cur_idx).toNat = (comps - (cur_idx + 1)).toNat + 1 := by omega
    have hnat : (cur_idx + 1).toNat = cur_idx.toNat + 1 := by omega
    refine And.intro (fun k hk1 hk2 => ?_) ?_
    . by_cases hkeq : k = cur_idx
      . subst hkeq; dsimp only; omega
      . exact hrec.1 k (by omega) hk2
    . rw [hstep]; unfold sofMcuSum; rw [Int.toNat_of_nonneg hidx0, <- hnat]; dsimp only
      have hrec2 : cur_mcu + (jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fdiv 16 *
          (jpeg_checked_get_u8_typed buf (base + cur_idx * 3 + 1)).fmod 16 +
          sofMcuSum buf base (cur_idx + 1).toNat (comps - (cur_idx + 1)).toNat <= 10 := hrec.2
      omega

/-- Universal SOF mode, precision (SOF0 strictly 8-bit; 12-bit ONLY on SOF2 + ALLOW-12BIT),
    component-count, DQT/DHT-before-SOF precision/EOBRUN/Th=2..3 coherence (`-7`, `-8`), and flag-gating theorem. -/
theorem jpeg_sof_mode_and_policy_gating_universal
    (buf : List Int) (p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m ac_m max_dim max_pixels max_dec :
        Int) :
    (Ne sof_m 0 ->
      jpeg_checked_validate_sof_header_typed buf p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m ac_m
          max_dim max_pixels max_dec = -6) /\
    (sof_m = 0 -> m = 194 -> jpeg_checked_flag_set_p_typed flags 1 = false ->
      jpeg_checked_validate_sof_header_typed buf p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m ac_m
          max_dim max_pixels max_dec = -6) /\
    ((m = 193 \/ m = 195 \/ (197 <= m /\ m <= 199) \/ (201 <= m /\ m <= 207) \/ m = 220 \/ m = 222 \/ m = 223) <->
      jpeg_checked_unsupported_sof_marker_p_typed m = true) /\
    (jpeg_checked_validate_sof_header_typed buf p end_v m flags sof_m seen_pq1 seen_12_dht seen_eob_dht dc_m ac_m
        max_dim max_pixels max_dec = 0 ->
      let prec := jpeg_checked_get_u8_typed buf (p + 2)
      let comps := jpeg_checked_get_u8_typed buf (p + 7)
      let sl := jpeg_checked_be16_typed buf p
      (prec = 8 \/ (m = 194 /\ jpeg_checked_flag_set_p_typed flags 32 = true /\ prec = 12)) /\
      (comps = 1 \/ comps = 3 \/ (jpeg_checked_flag_set_p_typed flags 4 = true /\ comps = 4)) /\
      sl = 8 + 3 * comps /\
      (prec = 8 -> Ne seen_pq1 1 /\ Ne seen_12_dht 1) /\
      (m = 192 -> Ne seen_eob_dht 1 /\
        jpeg_checked_mask_has_p_typed dc_m 2 = false /\ jpeg_checked_mask_has_p_typed dc_m 3 = false /\
        jpeg_checked_mask_has_p_typed ac_m 2 = false /\ jpeg_checked_mask_has_p_typed ac_m 3 = false)) := by
  refine And.intro (fun hne => ?_) (And.intro (fun h0 hm hf => ?_) (And.intro ?_ (fun hok => ?_)))
  . unfold jpeg_checked_validate_sof_header_typed; rw [dT (by simp only [lB]; exact hne)]
  . unfold jpeg_checked_validate_sof_header_typed
    rw [dF (by simp only [lB]; omega), dT (by simp only [lB, hm, hf, eq_self, and_self])]
  . unfold jpeg_checked_unsupported_sof_marker_p_typed; simp only [lB]; omega
  . dsimp only; unfold jpeg_checked_validate_sof_header_typed at hok
    repeat (first | (have := dpF hok (by decide); rw [dF this] at hok) | dsimp only at hok)
    clear hok; simp only [Bool.not_eq_true, Bool.not_eq_false'] at *; simp only [lB] at *
    refine And.intro (by assumption) (And.intro (by assumption) (And.intro (by assumption) (And.intro
      (fun h8 => by omega) (fun h192 => ?_))))
    simp only [h192, eq_self, true_and, not_or, Bool.not_eq_true, lB] at *; exact And.intro (by omega) (by assumption)

/-- Universal SOF sampling-factor (`1..4`) & ITU-T T.81 B.2.3 MCU block budget (`sum(H_i * V_i) <= 10`)
    theorem (`-5`):
    - Whenever `parse-sof-comps` succeeds (`>= 0`) for `comps` components (`0 <= comps <= 4`),
      EVERY component has `1 <= H_k <= 4`, `1 <= V_k <= 4`, `Tq_k <= 3`, and total MCU blocks
      `sum_{k < comps} H_k * V_k <= 10`.
    - Conversely, if any component at step `idx < comps` violates `1 <= H <= 4`, `1 <= V <= 4`,
      `Tq <= 3`, or `mcu + H * V > 10`, `parse-sof-comps` immediately rejects with `-5`. -/
theorem jpeg_sof_sampling_and_mcu_budget_universal
    (buf : List Int) (base idx comps mcu cids tq_m rem : Int) (hrem : rem >= 0) :
    (0 <= comps -> 0 <= jpeg_checked_parse_sof_comps_typed buf base 0 comps 0 0 0 4 (by omega) ->
      (forall k : Int, 0 <= k -> k < comps ->
        let off := base + k * 3
        let hv := jpeg_checked_get_u8_typed buf (off + 1)
        let tq := jpeg_checked_get_u8_typed buf (off + 2)
        1 <= hv.fdiv 16 /\ hv.fdiv 16 <= 4 /\ 1 <= hv.fmod 16 /\ hv.fmod 16 <= 4 /\ tq <= 3) /\
      sofMcuSum buf base 0 comps.toNat <= 10) /\
    (idx < comps -> rem > 0 ->
      let off := base + idx * 3
      let hv := jpeg_checked_get_u8_typed buf (off + 1)
      let hs := hv.fdiv 16
      let vs := hv.fmod 16
      let tq := jpeg_checked_get_u8_typed buf (off + 2)
      (hs < 1 \/ hs > 4 \/ vs < 1 \/ vs > 4 \/ mcu + hs * vs > 10 \/ tq > 3 \/
       jpeg_checked_cid_seen_p_typed cids idx (jpeg_checked_get_u8_typed buf off) = true) ->
      jpeg_checked_parse_sof_comps_typed buf base idx comps mcu cids tq_m rem hrem = -5) := by
  constructor
  . intro hc hok; have h := parse_sof_comps_inv buf base 0 comps 0 0 0 4 (by omega) (by omega) hc (by omega) hok
    exact (And.intro h.1 (by simpa using h.2))
  . intro hlt hpos; dsimp only; intro hbad; unfold jpeg_checked_parse_sof_comps_typed
    simp only [show Not (idx >= comps) by omega, show Not (rem <= 0) by omega, reduceDIte]
    have htrue : (if _h : (jpeg_checked_get_u8_typed buf (base + idx * 3 + 1)).fdiv 16 < 1 then true
                  else if _h : (jpeg_checked_get_u8_typed buf (base + idx * 3 + 1)).fdiv 16 > 4 then true
                  else if _h : (jpeg_checked_get_u8_typed buf (base + idx * 3 + 1)).fmod 16 < 1 then true
                  else if _h : (jpeg_checked_get_u8_typed buf (base + idx * 3 + 1)).fmod 16 > 4 then true
                  else if _h : mcu + (jpeg_checked_get_u8_typed buf (base + idx * 3 + 1)).fdiv 16 *
                                     (jpeg_checked_get_u8_typed buf (base + idx * 3 + 1)).fmod 16 > 10 then true
                  else if _h : jpeg_checked_get_u8_typed buf (base + idx * 3 + 2) > 3 then true
                  else jpeg_checked_cid_seen_p_typed cids idx (jpeg_checked_get_u8_typed buf (base + idx *
                      3))) = true := by
      rcases hbad with h | h | h | h | h | h | h
      all_goals
        repeat (first | rfl | exact h | (split <;> try omega))
    simp only [htrue, reduceDIte]

private theorem dqt_nonzero_loop_rejects_zero (buf : List Int) (i step cnt rem : Int) (hrem : rem >= 0) (j : Int) (hj0 :
    0 <= j) (hj1 : j < cnt) (hj2 : j < rem) (hzero : (if step = 1 then jpeg_checked_get_u8_typed buf (i + j * step)
      else jpeg_checked_be16_typed buf (i + j * step)) = 0) :
    jpeg_checked_dqt_nonzero_loop_typed buf i step cnt rem hrem = false := by
  fun_induction jpeg_checked_dqt_nonzero_loop_typed buf i step cnt rem hrem generalizing j with
  | case1 => omega
  | case2 => omega
  | case3 => rfl
  | case4 cur_i cur_cnt cur_rem _ _ _ hnz ih =>
    by_cases hjz : j = 0
    . subst hjz; simp only [Int.zero_mul, Int.add_zero] at hzero; exfalso; apply hnz; by_cases hs : step = 1
      . simp only [hs, reduceIte] at hzero; simp only [hs, reduceDIte, hzero]
      . simp only [hs, reduceIte] at hzero; simp only [hs, reduceDIte, hzero]
    . apply ih (j - 1) (by omega) (by omega) (by omega)
      have heq : cur_i + step + (j - 1) * step = cur_i + j * step := by
        have h1 : (j - 1) * step = j * step - step := by rw [Int.sub_mul, Int.one_mul]
        omega
      rw [heq]; exact hzero

/-- Universal DQT zero-quantization-entry rejection (`q[k] == 0 -> -7`, divide-by-zero CVE)
    and `Pq`/`Tq` bounds theorem:
    - Any zero entry `q[j] = 0` (`0 <= j < 64`) in an 8-bit (`Pq=0`) or 16-bit (`Pq=1`) table
      causes `dqt-nonzero-loop` to return `false` and `parse-dqt-loop` to return `-7`.
    - Any `Tq > 3`, `Pq > 1`, or `Pq = 1` without `allow-pq1` causes `parse-dqt-loop` to return `-7`. -/
theorem jpeg_dqt_zero_entry_and_pt_bounds_universal (buf : List Int) (cur seg_end : Int) (allow_pq1 : Bool) (mask
    seen_pq1 rem : Int) (hrem : rem >= 0) (hcur : cur < seg_end) (hrem_pos : rem > 0) :
    let pt := jpeg_checked_get_u8_typed buf cur
    let pq := pt.fdiv 16
    let tq := pt.fmod 16
    (tq > 3 -> jpeg_checked_parse_dqt_loop_typed buf cur seg_end allow_pq1 mask seen_pq1 rem hrem = -7) /\
    (pq > 1 -> jpeg_checked_parse_dqt_loop_typed buf cur seg_end allow_pq1 mask seen_pq1 rem hrem = -7) /\
    (pq = 1 -> allow_pq1 = false -> jpeg_checked_parse_dqt_loop_typed buf cur seg_end allow_pq1 mask seen_pq1 rem hrem
      = -7) /\
    (pq = 0 -> (exists j : Int, 0 <= j /\ j < 64 /\ jpeg_checked_get_u8_typed buf (cur + 1 + j) = 0) ->
      jpeg_checked_parse_dqt_loop_typed buf cur seg_end allow_pq1 mask seen_pq1 rem hrem = -7) /\
    (pq = 1 -> (exists j : Int, 0 <= j /\ j < 64 /\ jpeg_checked_be16_typed buf (cur + 1 + j * 2) = 0) ->
      jpeg_checked_parse_dqt_loop_typed buf cur seg_end allow_pq1 mask seen_pq1 rem hrem = -7) := by
  have hhead : jpeg_checked_parse_dqt_loop_typed buf cur seg_end allow_pq1 mask seen_pq1 rem hrem =
      let pt := jpeg_checked_get_u8_typed buf cur
      let pq := pt.fdiv 16
      let tq := pt.fmod 16
      if _h : tq > 3 then -7
      else if _h : pq = 0 then
        if _h : (if _h : cur + 65 > seg_end then true else !(jpeg_checked_dqt_nonzero_loop_typed buf (cur + 1) 1 64 64
            (by omega))) = true then -7
        else jpeg_checked_parse_dqt_loop_typed buf (cur + 65) seg_end allow_pq1 (jpeg_checked_mask_set_typed mask
            tq) seen_pq1 (rem - 1) (by omega)
      else if _h : (decide (pq = 1) && allow_pq1) = true then
        if _h : (if _h : cur + 129 > seg_end then true else !(jpeg_checked_dqt_nonzero_loop_typed buf (cur + 1) 2 64 64
            (by omega))) = true then -7
        else jpeg_checked_parse_dqt_loop_typed buf (cur + 129) seg_end allow_pq1 (jpeg_checked_mask_set_typed mask
            tq) 1 (rem - 1) (by omega)
      else -7 := by
    rw [jpeg_checked_parse_dqt_loop_typed]
    simp only [show Not (cur = seg_end) by omega, show Not (rem <= 0) by omega, show Not (cur > seg_end) by omega,
        reduceDIte]
  refine (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . intro htq; rw [hhead]; dsimp only; simp only [htq, reduceDIte]
  . intro hpq; rw [hhead]; dsimp only; by_cases htq : (jpeg_checked_get_u8_typed buf cur).fmod 16 > 3
    . simp only [htq, reduceDIte]
    . simp only [htq, show Not ((jpeg_checked_get_u8_typed buf cur).fdiv 16 = 0) by omega,
                 show (decide ((jpeg_checked_get_u8_typed buf cur).fdiv 16 = 1) && allow_pq1) = false by
                   simp only [show Not ((jpeg_checked_get_u8_typed buf cur).fdiv 16 = 1) by omega, decide_false,
                       Bool.false_and],
                 Bool.false_eq_true, reduceDIte]
  . intro hpq ha; rw [hhead]; dsimp only; by_cases htq : (jpeg_checked_get_u8_typed buf cur).fmod 16 > 3
    . simp only [htq, reduceDIte]
    . simp only [htq, hpq, ha, show Not ((1 : Int) = 0) by omega, Bool.and_false, Bool.false_eq_true, reduceDIte]
  . intro hpq hex; refine Exists.elim hex (fun j hj => ?_); rw [hhead]; dsimp only
    by_cases htq : (jpeg_checked_get_u8_typed buf cur).fmod 16 > 3
    . simp only [htq, reduceDIte]
    . have hnz : jpeg_checked_dqt_nonzero_loop_typed buf (cur + 1) 1 64 64 (by omega) = false :=
        dqt_nonzero_loop_rejects_zero buf (cur + 1) 1 64 64 (by omega) j hj.1 hj.2.1 hj.2.1
        (by simp only [Int.mul_one, reduceIte]; exact hj.2.2)
      by_cases h65 : cur + 65 > seg_end
      . simp only [htq, hpq, h65, reduceDIte]
      . simp only [htq, hpq, h65, hnz, Bool.not_false, reduceDIte]
  . intro hpq hex; refine Exists.elim hex (fun j hj => ?_); rw [hhead]; dsimp only
    by_cases htq : (jpeg_checked_get_u8_typed buf cur).fmod 16 > 3
    . simp only [htq, reduceDIte]
    . cases allow_pq1
      . simp only [htq, hpq, show Not ((1 : Int) = 0) by omega, Bool.and_false, Bool.false_eq_true, reduceDIte]
      . have hnz : jpeg_checked_dqt_nonzero_loop_typed buf (cur + 1) 2 64 64 (by omega) = false :=
          dqt_nonzero_loop_rejects_zero buf (cur + 1) 2 64 64 (by omega) j hj.1 hj.2.1 hj.2.1
          (by simp only [show Not ((2 : Int) = 1) by omega, reduceIte]; exact hj.2.2)
        by_cases h129 : cur + 129 > seg_end
        . simp only [htq, hpq, show Not ((1 : Int) = 0) by omega, decide_true, Bool.true_and, h129, reduceDIte]
        . simp only [htq, hpq, show Not ((1 : Int) = 0) by omega, decide_true, Bool.true_and, h129, hnz, Bool.not_false,
            reduceDIte]

private def dhtSymSum (buf : List Int) (i : Int) (k : Nat) : Nat -> Int
  | 0 => 0
  | n + 1 => jpeg_checked_get_u8_typed buf (i + (k : Int)) + dhtSymSum buf i (k + 1) n

private def dhtKraftSum (buf : List Int) (i : Int) (k : Nat) (w : Int) : Nat -> Int
  | 0 => 0
  | n + 1 => jpeg_checked_get_u8_typed buf (i + (k : Int)) * w + dhtKraftSum buf i (k + 1) (w.fdiv 2) n

private theorem dht_counts_loop_inv (buf : List Int) (i k sum kraft weight rem : Int) (hrem : rem >= 0) (hk0 : 0 <= k)
    (hk16 : k <= 16) (hrem_eq : rem = 16 - k) (hsum : sum <= 256) (hkraft : kraft < 65536) (hok : 0 <=
      jpeg_checked_dht_counts_loop_typed buf i k sum kraft weight rem hrem) :
    jpeg_checked_dht_counts_loop_typed buf i k sum kraft weight rem hrem = sum + dhtSymSum buf i k.toNat (16 - k).toNat
      /\
    sum + dhtSymSum buf i k.toNat (16 - k).toNat <= 256 /\
    kraft + dhtKraftSum buf i k.toNat weight (16 - k).toNat < 65536 := by
  fun_induction jpeg_checked_dht_counts_loop_typed buf i k sum kraft weight rem hrem with
  | case1 cur_k cur_sum cur_kraft cur_w cur_rem _ hle =>
    have heq : (16 - cur_k).toNat = 0 := by omega
    rw [heq]; unfold dhtSymSum dhtKraftSum; exact (And.intro (by omega) (And.intro (by omega) (by omega)))
  | case2 cur_k cur_sum cur_kraft cur_w cur_rem _ _ hge =>
    have heq : (16 - cur_k).toNat = 0 := by omega
    rw [heq]; unfold dhtSymSum dhtKraftSum; exact (And.intro (by omega) (And.intro (by omega) (by omega)))
  | case3 => omega
  | case4 cur_k cur_sum cur_kraft cur_w cur_rem _ hrem_gt hlt _ _ _ hnot ih =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hnot
    have hrec := ih (by omega) (by omega) (by omega) (by omega) (by omega) hok
    have hstep : (16 - cur_k).toNat = (16 - (cur_k + 1)).toNat + 1 := by omega
    have hnat : (cur_k + 1).toNat = cur_k.toNat + 1 := by omega
    have hcast : ((cur_k.toNat : Nat) : Int) = cur_k := Int.toNat_of_nonneg hk0
    rw [hstep]; unfold dhtSymSum dhtKraftSum; rw [hcast, <- hnat]; refine (And.intro ?_ (And.intro ?_ ?_))
    . have h1 := hrec.1; omega
    . have h2 := hrec.2.1; omega
    . have h3 : cur_kraft + jpeg_checked_get_u8_typed buf (i + cur_k) * cur_w +
                  dhtKraftSum buf i (cur_k + 1).toNat (cur_w.fdiv 2) (16 - (cur_k + 1)).toNat < 65536 := hrec.2.2
      omega

/-- Universal DHT symbol-count (`1 <= sum(L_1..L_16) <= 256`), strict Kraft inequality
    (`sum(L_k * 2^(16-k)) < 65536`, T.81 C.2 forbidding all-ones code), baseline `Th in 0..1`,
    and DC/AC symbol-value validation theorem (`-8`). -/
theorem jpeg_dht_symbol_sum_and_kraft_universal (buf : List Int) (i cur seg_end : Int) (is_sof0 allow_12 : Bool) (dc_m
    ac_m seen_12 rem : Int) (hrem : rem >= 0) :
    (0 <= jpeg_checked_dht_counts_loop_typed buf i 0 0 0 32768 16 (by omega) -> jpeg_checked_dht_counts_loop_typed buf i
      0 0 0 32768 16 (by omega) = dhtSymSum buf i 0 16 /\ dhtSymSum buf i 0 16 <= 256 /\ dhtKraftSum buf i 0 32768 16 <
      65536) /\
    (forall k sum kraft weight : Int, 0 <= k -> k < 16 -> rem > 0 -> (sum + jpeg_checked_get_u8_typed buf (i + k) > 256
      \/ kraft + jpeg_checked_get_u8_typed buf (i + k) * weight >= 65536) -> jpeg_checked_dht_counts_loop_typed buf i k
      sum kraft weight rem hrem = -8) /\
    (cur < seg_end -> rem > 0 ->
      let tt := jpeg_checked_get_u8_typed buf cur
      let tc := tt.fdiv 16
      let th := tt.fmod 16
      (cur + 17 > seg_end \/ tc > 1 \/ th > 3 \/ (is_sof0 = true /\ th > 1) \/ jpeg_checked_dht_counts_loop_typed buf
      (cur + 1) 0 0 0 32768 16 (by omega) <= 0) -> jpeg_checked_parse_dht_loop_typed buf cur seg_end is_sof0 allow_12
        dc_m ac_m seen_12 rem hrem = -8) /\
      (forall cnt tc seen_bits : Int, forall allow_eob : Bool, cnt > 0 -> rem > 0 ->
      let sym := jpeg_checked_get_u8_typed buf i
      let ssss := sym.fmod 16
      ((tc = 0 /\ (sym > 15 \/ (allow_12 = false /\ sym > 11))) \/ (Ne tc 0 /\ Ne sym 0 /\ Ne sym 240 /\ ((allow_eob
      = false /\ ssss = 0) \/ ssss > 14 \/ (allow_12 = false /\ ssss > 10)))) -> jpeg_checked_dht_syms_loop_typed buf i
        cnt tc allow_12 allow_eob seen_bits rem hrem = -8) /\
      (forall sym tc : Int, Ne tc 0 -> Ne sym 0 -> Ne sym 240 -> sym.fmod 16 = 0 -> jpeg_checked_dht_sym_check_typed sym
        tc allow_12 true = 2) := by
  refine And.intro (fun hok => ?_) (And.intro (fun k sum kraft weight hk0 hk16 hpos hbad => ?_) (And.intro
    (fun hcur hpos hbad => ?_) (And.intro (fun cnt tc seen_bits allow_eob hcnt hpos hbad => ?_)
    (fun sym tc htcne hne0 hne240 hss0 => ?_))))
  . have h := dht_counts_loop_inv buf i 0 0 0 32768 16 (by omega) (by omega) (by omega) rfl (by omega) (by omega) hok
    exact And.intro (by simpa using h.1) (And.intro (by simpa using h.2.1) (by simpa using h.2.2))
  . unfold jpeg_checked_dht_counts_loop_typed; rw [dF (by omega), dF (by omega)]; dsimp only
    rw [dT (by simp only [lB]; omega)]
  . unfold jpeg_checked_parse_dht_loop_typed; rw [dF (by omega), dF (by omega)]
    by_cases h17 : cur + 17 > seg_end; . rw [dT h17]
    rw [dF h17]; dsimp only
    by_cases htt : (((decide ((jpeg_checked_get_u8_typed buf cur).fdiv 16 > 1)) || (decide
      ((jpeg_checked_get_u8_typed buf cur).fmod 16 > 3))) || (is_sof0 && (decide ((jpeg_checked_get_u8_typed buf
      cur).fmod 16 > 1)))) = true
    . rw [dT htt]
    rw [dF htt]; simp only [lB] at htt; cases is_sof0 <;> simp only [lB] at htt hbad <;> rw [dT
        (by simp only [lB]; omega)]
  . unfold jpeg_checked_dht_syms_loop_typed; rw [dF (by omega), dF (by omega)]; dsimp only
    have hchk : jpeg_checked_dht_sym_check_typed (jpeg_checked_get_u8_typed buf i) tc allow_12 allow_eob = -8 := by
      unfold jpeg_checked_dht_sym_check_typed; dsimp only
      rcases hbad with h | h
      . rw [dT h.1, dF (by omega)]; rcases h.2 with h2 | h2
        . rw [dF (by simp only [lB]; omega)]
        . rw [dF (by simp only [lB, h2.1] <;> omega)]
      . rw [dF h.1, dF (by simp only [lB]; omega)]; rcases h.2.2.2 with h3 | h3 | h3
        . rw [dT h3.2, dF (by simp only [h3.1]; decide)]
        . rw [dF (by omega), dF (by omega), dF (by simp only [lB]; omega)]
        . rw [dF (by omega), dF (by omega), dF (by simp only [lB, h3.1] <;> omega)]
    rw [hchk, dT (by omega)]
  . unfold jpeg_checked_dht_sym_check_typed; dsimp only; rw [dF htcne, dF (by simp only [lB]; omega), dT hss0, dT rfl]

/-- Universal SOS spectral selection (`Ss=0, Se=63, Ah=0, Al=0` for `SOF0`; progressive bounds
    for `SOF2`), progressive scan-order validity (`prog-scan-order-ok?`), strictly increasing
    frame-declaration component order, baseline `Td`/`Ta in 0..1`, empty-ECS rejection (`-10`),
    and table-mask lookup theorem (`-7`, `-9`, `-10`, `-11`). -/
theorem jpeg_sos_spectral_and_table_mask_universal (buf : List Int) (p end_v flags sof_m comps cids sof_tq dqt_m dc_m
    ac_m scanned_m dc_init ac_init dc_al scans max_scans : Int) (ns ss se ah al cmask base j prev_slot dri : Int)
      (need_dc need_ac : Bool) :
    (jpeg_checked_sos_spectral_ok_p_typed 192 ns ss se ah al = true <-> ss = 0 /\ se = 63 /\ ah = 0 /\ al = 0) /\
    (Ne sof_m 192 -> (jpeg_checked_sos_spectral_ok_p_typed sof_m ns ss se ah al = true <-> 0 <= ss /\ ss <= se /\ se <=
      63 /\ 0 <= ah /\ ah <= 13 /\ 0 <= al /\ al <= 13 /\ (ss > 0 \/ se = 0) /\ (ss = 0 \/ ns = 1) /\ (ah = 0 \/ ah = al
      + 1))) /\
    (jpeg_checked_prog_scan_order_ok_p_typed 194 ss ah cmask dc_init ac_init dc_al = true <-> if ss = 0 then (if ah = 0
      then jpeg_checked_masks_overlap_p_typed cmask dc_init = false else jpeg_checked_mask_subset_p_typed cmask dc_init
      = true /\ jpeg_checked_dc_al_match_mask_p_typed dc_al cmask ah = true) else (jpeg_checked_mask_subset_p_typed
      cmask dc_init = true /\ (ah = 0 \/ jpeg_checked_mask_subset_p_typed cmask ac_init = true))) /\
    (sof_m = 0 -> jpeg_checked_validate_sos_header_typed buf p end_v flags sof_m comps cids sof_tq dqt_m dc_m ac_m
      scanned_m dc_init ac_init dc_al scans max_scans = -9) /\
    (Ne sof_m 0 -> scans >= max_scans -> jpeg_checked_validate_sos_header_typed buf p end_v flags sof_m comps cids
      sof_tq dqt_m dc_m ac_m scanned_m dc_init ac_init dc_al scans max_scans = -11) /\
    (Ne sof_m 0 -> scans < max_scans -> jpeg_checked_mask_subset_p_typed sof_tq dqt_m = false ->
      jpeg_checked_validate_sos_header_typed buf p end_v flags sof_m comps cids sof_tq dqt_m dc_m ac_m scanned_m dc_init
      ac_init dc_al scans max_scans = -7) /\
    (let cs := jpeg_checked_get_u8_typed buf (base + j * 2)
     let tt := jpeg_checked_get_u8_typed buf (base + j * 2 + 1)
     let td := tt.fdiv 16
     let ta := tt.fmod 16
     let slot := jpeg_checked_find_cid_slot_typed cids comps cs
     (slot <= prev_slot \/ td > 3 \/ ta > 3 \/ (sof_m = 192 /\ (td > 1 \/ ta > 1)) \/ (need_dc = true /\
     jpeg_checked_mask_has_p_typed dc_m td = false) \/ (need_ac = true /\ jpeg_checked_mask_has_p_typed ac_m ta
       = false)) -> jpeg_checked_sos_comp_step_typed buf base j sof_m comps cids dc_m ac_m need_dc need_ac prev_slot
       = -9) /\
     ((p >= end_v \/ (jpeg_checked_get_u8_typed buf p = 255 /\ Ne (jpeg_checked_get_u8_typed buf (p + 1)) 0)) ->
       jpeg_checked_scan_sos_entropy_typed buf p end_v dri flags = -10) /\
     (forall (allow_rst : Bool) (exp_rst rem : Int) (hrem : rem >= 0), jpeg_checked_get_u8_typed buf p = 255 ->
       Ne (jpeg_checked_get_u8_typed buf (p + 1)) 0 -> jpeg_checked_scan_entropy_loop_typed buf p end_v dri allow_rst
       exp_rst 0 rem hrem = -10) := by
  refine (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      ?_))))))))
  . unfold jpeg_checked_sos_spectral_ok_p_typed; simp only [reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> (intro h; omega)
  . intro hne; unfold jpeg_checked_sos_spectral_ok_p_typed
    simp only [hne, reduceDIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; constructor <;> (intro h; omega)
  . unfold jpeg_checked_prog_scan_order_ok_p_typed
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, reduceDIte]; by_cases hss : ss = 0
    . simp only [hss, reduceDIte, reduceIte]; by_cases hah : ah = 0 <;> simp [hah]
    . simp only [hss, reduceDIte, reduceIte]
      cases hsub : jpeg_checked_mask_subset_p_typed cmask dc_init <;> by_cases hah : ah = 0 <;> simp [hah]
  . intro h0; unfold jpeg_checked_validate_sos_header_typed; simp only [h0, reduceDIte]
  . intro hne hge; unfold jpeg_checked_validate_sos_header_typed; simp only [hne, hge, reduceDIte]
  . intro hne hlt hsub; unfold jpeg_checked_validate_sos_header_typed
    simp only [hne, show Not (scans >= max_scans) by omega, hsub, Bool.not_false, reduceDIte]
  . dsimp only; intro hbad; unfold jpeg_checked_sos_comp_step_typed; dsimp only
    by_cases h1 : ((decide (jpeg_checked_find_cid_slot_typed cids comps (jpeg_checked_get_u8_typed buf (base + j * 2))
        <= prev_slot) ||
                    decide ((jpeg_checked_get_u8_typed buf (base + j * 2 + 1)).fdiv 16 > 3)) ||
                   decide ((jpeg_checked_get_u8_typed buf (base + j * 2 + 1)).fmod 16 > 3)) = true
    . simp only [h1, reduceDIte]
    . simp only [h1, Bool.false_eq_true, reduceDIte]; simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      by_cases hbase : (decide (sof_m = 192) &&
                        (decide ((jpeg_checked_get_u8_typed buf (base + j * 2 + 1)).fdiv 16 > 1) ||
                         decide ((jpeg_checked_get_u8_typed buf (base + j * 2 + 1)).fmod 16 > 1))) = true
      . simp only [hbase, reduceDIte]
      . simp only [hbase, Bool.false_eq_true, reduceDIte]
        rcases hbad with h | h | h | h | h | h
        . exact absurd (Or.inl (Or.inl h)) h1
        . exact absurd (Or.inl (Or.inr h)) h1
        . exact absurd (Or.inr h) h1
        . exfalso; apply hbase; simp only [h.1, decide_true, Bool.true_and, Bool.or_eq_true,
            decide_eq_true_eq]; exact h.2
        . simp only [h.1, h.2, Bool.not_false, reduceDIte]
        . split <;> simp only [h.1, h.2, Bool.not_false, Bool.false_eq_true, reduceDIte] <;> split <;> rfl
  . intro hempty; unfold jpeg_checked_scan_sos_entropy_typed
    rcases hempty with hge | h
    . simp only [hge, reduceDIte]
    . by_cases hge : p >= end_v
      . simp only [hge, reduceDIte]
      . simp only [hge, h.1, reduceDIte]
        by_cases hlt : p + 1 < end_v <;> simp only [hlt, h.2, decide_false, reduceDIte, Bool.false_eq_true]
  . intro allow_rst exp_rst rem hrem hff hne0; unfold jpeg_checked_scan_entropy_loop_typed; by_cases hrem0 : rem <= 0
    . simp only [hrem0, reduceDIte]
    . simp only [hrem0, reduceDIte]; by_cases hge : p >= end_v
      . simp only [hge, reduceDIte]
      . simp only [hge, hff, decide_true, Bool.not_true, Bool.false_eq_true, reduceDIte]; by_cases hge1 : p + 1 >= end_v
        . simp only [hge1, reduceDIte]
        . simp only [hge1, reduceDIte, hne0]

/-- Universal 4-bit table-mask algebra (`mask-has?`, `mask-set`, `mask-subset?`) over all
    16 masks (`0..15`) and all 4 JPEG table slots (`0..3`). -/
theorem jpeg_mask_algebra_universal (m req have_m k j : Int) (hm : 0 <= m /\ m < 16) (hk : 0 <= k /\ k < 4) (hj : 0 <= j
    /\ j < 4) :
    0 <= jpeg_checked_mask_set_typed m k /\
    jpeg_checked_mask_set_typed m k < 16 /\
    jpeg_checked_mask_has_p_typed (jpeg_checked_mask_set_typed m k) k = true /\
    (Ne j k -> jpeg_checked_mask_has_p_typed (jpeg_checked_mask_set_typed m k) j = jpeg_checked_mask_has_p_typed m j) /\
    (jpeg_checked_mask_subset_p_typed req have_m = true <-> forall s : Int, 0 <= s -> s < 4 ->
      jpeg_checked_mask_has_p_typed req s = true -> jpeg_checked_mask_has_p_typed have_m s = true) := by
  have h1 : forall a : Fin 16, forall b : Fin 4, forall c : Fin 4,
      0 <= jpeg_checked_mask_set_typed a.val b.val /\ jpeg_checked_mask_set_typed a.val b.val < 16 /\
      jpeg_checked_mask_has_p_typed (jpeg_checked_mask_set_typed a.val b.val) b.val = true /\
      (Ne (c.val : Int) (b.val : Int) -> jpeg_checked_mask_has_p_typed (jpeg_checked_mask_set_typed a.val b.val) c.val =
        jpeg_checked_mask_has_p_typed a.val c.val) := by
    decide +kernel
  have hinst := h1 (Fin.mk m.toNat (by omega)) (Fin.mk k.toNat (by omega)) (Fin.mk j.toNat (by omega))
  have hm_eq : ((m.toNat : Nat) : Int) = m := Int.toNat_of_nonneg hm.1
  have hk_eq : ((k.toNat : Nat) : Int) = k := Int.toNat_of_nonneg hk.1
  have hj_eq : ((j.toNat : Nat) : Int) = j := Int.toNat_of_nonneg hj.1
  rw [hm_eq, hk_eq, hj_eq] at hinst
  refine (And.intro hinst.1 (And.intro hinst.2.1 (And.intro hinst.2.2.1 (And.intro hinst.2.2.2 ?_))))
  have hsub_bool : forall r0 h0 r1 h1 r2 h2 r3 h3 : Bool,
      ((if _h : (if _h : (!r0) = true then true else h0) = true then
          if _h : (if _h : (!r1) = true then true else h1) = true then
            if _h : (if _h : (!r2) = true then true else h2) = true then
              if _h : (!r3) = true then true else h3
            else false
          else false
        else false) = true) <->
      ((r0 = true -> h0 = true) /\ (r1 = true -> h1 = true) /\ (r2 = true -> h2 = true) /\ (r3 = true -> h3 =
          true)) := by
    decide +kernel
  unfold jpeg_checked_mask_subset_p_typed
  rw [hsub_bool]
  constructor
  . intro hh s hs0 hs4 hreq
    have hs : s = 0 \/ s = 1 \/ s = 2 \/ s = 3 := by omega
    rcases hs with rfl | rfl | rfl | rfl
    . exact hh.1 hreq
    . exact hh.2.1 hreq
    . exact hh.2.2.1 hreq
    . exact hh.2.2.2 hreq
  . intro hall
    exact And.intro (hall 0 (by omega) (by omega)) (And.intro (hall 1 (by omega) (by omega)) (And.intro
      (hall 2 (by omega) (by omega)) (hall 3 (by omega) (by omega))))

/-- Universal `0xFF` fill-byte cap (`skip-ff-loop`):
    Returns `-2` on EOF, `-3` when `> 16` consecutive `0xFF` fill bytes occur, and otherwise
    returns the first non-`0xFF` byte offset `mp` in `[i, end_v)`. -/
theorem jpeg_skip_ff_fill_cap_universal (buf : List Int) (i end_v fills rem : Int) (hrem : rem >= 0) (hi : 0 <= i) :
    (let r := jpeg_checked_skip_ff_loop_typed buf i end_v fills rem hrem
     r = -2 \/ r = -3 \/ (i <= r /\ r < end_v /\ Ne (jpeg_checked_get_u8_typed buf r) 255)) /\
     (rem > 0 -> i < end_v -> jpeg_checked_get_u8_typed buf i = 255 -> fills >= 16 -> jpeg_checked_skip_ff_loop_typed
       buf i end_v fills rem hrem = -3) := by
  refine (And.intro (skip_ff_loop_range buf i end_v fills rem hrem hi) ?_)
  intro hpos hlt hff hcap
  unfold jpeg_checked_skip_ff_loop_typed
  simp only [show Not (rem <= 0) by omega, show Not (i >= end_v) by omega, hff, hcap, reduceDIte]

/-- Universal 1x1 encoder entropy-word `0xFF`-freedom across ALL 256 grayscale values (`0..255`):
    For every valid pixel `0 <= gray <= 255`, `encode-1x1-entropy-word` produces a 16-bit word
    whose high byte (`w / 256`) and low byte (`w % 256`) are BOTH strictly `!= 0xFF`, proving
    the 1x1 encoder never requires byte-stuffing and never injects a false marker. -/
theorem jpeg_encode_1x1_entropy_no_ff_universal (gray : Int) (h0 : 0 <= gray) (h1 : gray <= 255) :
    let w := jpeg_checked_encode_1x1_entropy_word_typed gray
    0 <= w /\ w < 65536 /\ Ne (w.fdiv 256) 255 /\ Ne (w.fmod 256) 255 := by
  have hall : forall g : Fin 256,
      let w := jpeg_checked_encode_1x1_entropy_word_typed g.val
      0 <= w /\ w < 65536 /\ Ne (w.fdiv 256) 255 /\ Ne (w.fmod 256) 255 := by
    decide +kernel
  have h := hall (Fin.mk gray.toNat (by omega))
  have hcast : ((gray.toNat : Nat) : Int) = gray := Int.toNat_of_nonneg h0
  rw [hcast] at h
  exact h

/-! ## Section 4: Concrete End-to-End Witness Theorems (Pass 3) -/

private def soiBytes : List Int := [255, 216]
private def eoiBytes : List Int := [255, 217]
private def dqt8Valid : List Int := [255, 219, 0, 67, 0] ++ List.replicate 64 1
private def dqt8Zero : List Int := [255, 219, 0, 67, 0] ++ List.replicate 63 1 ++ [0]
private def dqt16Valid : List Int := [255, 219, 0, 131, 16] ++ List.replicate 128 1
private def dhtDc0Ac0 : List Int :=
  [255, 196, 0, 38, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def sof0Gray1x1 : List Int := [255, 192, 0, 11, 8, 0, 1, 0, 1, 1, 1, 17, 0]
private def sof2Gray1x1 : List Int := [255, 194, 0, 11, 8, 0, 1, 0, 1, 1, 1, 17, 0]
private def sof0Gray12bit : List Int := [255, 192, 0, 11, 12, 0, 1, 0, 1, 1, 1, 17, 0]
private def sof2Gray12bit : List Int := [255, 194, 0, 11, 12, 0, 1, 0, 1, 1, 1, 17, 0]
private def sof0Cmyk1x1 : List Int :=
  [255, 192, 0, 20, 8, 0, 1, 0, 1, 4, 1, 17, 0, 2, 17, 0, 3, 17, 0, 4, 17, 0]
private def sof0BadMcu : List Int :=
  [255, 192, 0, 17, 8, 0, 1, 0, 1, 3, 1, 34, 0, 2, 34, 0, 3, 34, 0]
private def sosBase1 : List Int := [255, 218, 0, 8, 1, 1, 0, 0, 63, 0]
private def sosCmyk4 : List Int := [255, 218, 0, 14, 4, 1, 0, 2, 0, 3, 0, 4, 0, 0, 63, 0]
private def sosProgDc : List Int := [255, 218, 0, 8, 1, 1, 0, 0, 0, 0]
private def sosProgAc : List Int := [255, 218, 0, 8, 1, 1, 0, 1, 63, 0]
private def dri1 : List Int := [255, 221, 0, 4, 0, 1]

/-- Concrete end-to-end witness pinning ALL 14 exact error codes (`-1` through `-14`) on
    `jpeg-validate`, `jpeg-validate-checked`, and `jpeg-encode-1x1-gray-check`. -/
theorem witness_all_14_error_codes_pinned :
    let e1 : List Int := [255, 216, 255, 217]
    let e2 : List Int := [0, 0, 0, 0]
    let e3 : List Int := [255, 216, 0, 0]
    let e4 : List Int := soiBytes ++ [255, 192, 0, 11, 8, 0, 0, 0, 1, 1, 1, 17, 0] ++ eoiBytes
    let e5 : List Int := soiBytes ++ sof0BadMcu ++ eoiBytes
    let e6 : List Int := soiBytes ++ [255, 193, 0, 2] ++ eoiBytes
    let e7 : List Int := soiBytes ++ [255, 219, 0, 2] ++ eoiBytes
    let e8 : List Int := soiBytes ++ [255, 196, 0, 2] ++ eoiBytes
    let e9 : List Int := soiBytes ++ sosBase1 ++ [0] ++ eoiBytes
    let e10 : List Int := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ [1, 255, 1] ++ eoiBytes
    let e11 : List Int := soiBytes ++ sof0Gray1x1 ++ eoiBytes
    let e12 : List Int := soiBytes ++ [255, 224, 0, 1] ++ eoiBytes
    let e13 : List Int := soiBytes ++ soiBytes ++ eoiBytes
    jpeg_checked_jpeg_validate_typed e1 0 e1.length 64 1024 1048576 4194304 16 4096 = -1 /\
    jpeg_checked_jpeg_validate_typed e2 0 e2.length 0 1024 1048576 4194304 16 4096 = -2 /\
    jpeg_checked_jpeg_validate_typed e3 0 e3.length 0 1024 1048576 4194304 16 4096 = -3 /\
    jpeg_checked_jpeg_validate_typed e4 0 e4.length 0 1024 1048576 4194304 16 4096 = -4 /\
    jpeg_checked_jpeg_validate_typed e5 0 e5.length 0 1024 1048576 4194304 16 4096 = -5 /\
    jpeg_checked_jpeg_validate_typed e6 0 e6.length 0 1024 1048576 4194304 16 4096 = -6 /\
    jpeg_checked_jpeg_validate_typed e7 0 e7.length 0 1024 1048576 4194304 16 4096 = -7 /\
    jpeg_checked_jpeg_validate_typed e8 0 e8.length 0 1024 1048576 4194304 16 4096 = -8 /\
    jpeg_checked_jpeg_validate_typed e9 0 e9.length 0 1024 1048576 4194304 16 4096 = -9 /\
    jpeg_checked_jpeg_validate_typed e10 0 e10.length 8 1024 1048576 4194304 16 4096 = -10 /\
    jpeg_checked_jpeg_validate_typed e11 0 e11.length 0 1024 1048576 4194304 16 4096 = -11 /\
    jpeg_checked_jpeg_validate_typed e12 0 e12.length 0 1024 1048576 4194304 16 4096 = -12 /\
    jpeg_checked_jpeg_validate_typed e13 0 e13.length 0 1024 1048576 4194304 16 4096 = -13 /\
    jpeg_checked_jpeg_encode_1x1_gray_check_typed 128 145 0 = -14 /\
    jpeg_checked_jpeg_encode_1x1_gray_check_typed 256 146 0 = -14 /\
    jpeg_checked_jpeg_validate_checked_typed e7 0 e7.length 0 1024 1048576 4194304 16 4096 =
      ResultResult.result_err (jpeg_checked_jpeg_err_msg_typed (-7)) := by
  decide +kernel

/-- Concrete end-to-end witness for 1x1 baseline grayscale encoder -> `jpeg-validate-into`
    round-trip (`gray = 128`) with `0xAA`-filled buffer hygiene (prefix & suffix untouched)
    and dirty-metadata overwrite. -/
theorem witness_encode_1x1_baseline_roundtrip_and_hygiene :
    let encOff := jpeg_checked_jpeg_encode_1x1_gray_into_typed 128 (List.replicate 154 170) 4
    let dirtyMeta : List Int := List.replicate 12 999
    let mOff := jpeg_checked_jpeg_validate_into_typed encOff 4 150 0 1024 1048576 4194304 16 4096 dirtyMeta
    mOff = [0, 1, 1, 1, 192, 1, 1, 1, 1, 0, 0, 150] /\
    encOff.take 4 = [170, 170, 170, 170] /\
    encOff.drop 150 = [170, 170, 170, 170] := by
  have henc : jpeg_checked_jpeg_encode_1x1_gray_into_typed 128 (List.replicate 154 170) 4 =
      [170, 170, 170, 170, 255, 216, 255, 219, 0, 67, 0, 8] ++ List.replicate 63 1 ++
      [255, 192, 0, 11, 8, 0, 1, 0, 1, 1, 1, 17, 0, 255, 196, 0, 46, 0, 0, 0, 0, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       1, 2, 3, 4, 5, 6, 7, 8, 0, 16, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       255, 218, 0, 8, 1, 1, 0, 0, 63, 0, 128, 127, 255, 217, 170, 170, 170, 170] := by
    decide +kernel
  dsimp only
  rw [henc]
  decide +kernel

/-- Concrete end-to-end witness for progressive `SOF2` + multi-scan (DC + AC) + `max-scans` cap. -/
theorem witness_progressive_sof2_multiscan_and_max_scans :
    let prog := soiBytes ++ dqt8Valid ++ sof2Gray1x1 ++
                sosProgDc ++ [0] ++ sosProgAc ++ [0] ++ eoiBytes
    jpeg_checked_jpeg_validate_typed prog 0 prog.length 8 1024 1048576 4194304 2 4096 = -6 /\
    jpeg_checked_jpeg_validate_into_typed prog 0 prog.length 9 1024 1048576 4194304 2 4096
        jpeg_checked_jpeg_meta_new_typed =
      [0, 1, 1, 1, 194, 2, 1, 0, 0, 0, 0, (prog.length : Int)] /\
    jpeg_checked_jpeg_validate_typed prog 0 prog.length 9 1024 1048576 4194304 1 4096 = -11 := by
  decide +kernel

/-- Concrete end-to-end witness for `DRI` + `RST0..RST1` sequence, `0xFF 0x00` byte-stuffing,
    out-of-order `RST` rejection (`-10`), and `ALLOW-RST-NO-DRI` flag gating. -/
theorem witness_dri_rst_sequence_and_byte_stuffing :
    let rstOk := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ dri1 ++
                 sosBase1 ++ [255, 0, 1, 255, 208, 2, 255, 209, 3] ++ eoiBytes
    let rstBadSeq := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ dri1 ++
                     sosBase1 ++ [1, 255, 209, 0] ++ eoiBytes
    let rstNoDri := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++
                    sosBase1 ++ [1, 255, 208, 0] ++ eoiBytes
    let driBadLen := soiBytes ++ [255, 221, 0, 3, 0] ++ eoiBytes
    jpeg_checked_jpeg_validate_into_typed rstOk 0 rstOk.length 8 1024 1048576 4194304 16 4096
        jpeg_checked_jpeg_meta_new_typed =
      [0, 1, 1, 1, 192, 1, 1, 0, 0, 1, 0, (rstOk.length : Int)] /\
    jpeg_checked_jpeg_validate_typed rstBadSeq 0 rstBadSeq.length 8 1024 1048576 4194304 16 4096 = -10 /\
    jpeg_checked_jpeg_validate_typed rstNoDri 0 rstNoDri.length 8 1024 1048576 4194304 16 4096 = -10 /\
    jpeg_checked_jpeg_validate_typed rstNoDri 0 rstNoDri.length 24 1024 1048576 4194304 16 4096 = 0 /\
    jpeg_checked_jpeg_validate_typed driBadLen 0 driBadLen.length 8 1024 1048576 4194304 16 4096 = -11 := by
  decide +kernel

/-- Concrete end-to-end witness for trailing polyglot bytes after `EOI` (`-3` vs `ALLOW-TRAILING`)
    and cumulative `APP0`/`APP1`/`COM` `max-meta-bytes` cap (`-12`). -/
theorem witness_trailing_polyglot_and_meta_budget :
    let base := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ [0] ++ eoiBytes
    let poly := base ++ [80, 75, 3, 4]
    let app0 : List Int := [255, 224, 0, 5, 1, 2, 3]
    let app1 : List Int := [255, 225, 0, 5, 4, 5, 6]
    let com : List Int := [255, 254, 0, 5, 7, 8, 9]
    let withMeta := soiBytes ++ app0 ++ app1 ++ com ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ [0] ++ eoiBytes
    jpeg_checked_jpeg_validate_typed poly 0 poly.length 8 1024 1048576 4194304 16 4096 = -3 /\
    jpeg_checked_jpeg_validate_into_typed poly 0 poly.length 10 1024 1048576 4194304 16 4096
      jpeg_checked_jpeg_meta_new_typed = [0, 1, 1, 1, 192, 1, 1, 0, 0, 0, 0, (base.length : Int)] /\
    jpeg_checked_jpeg_validate_into_typed withMeta 0 withMeta.length 8 1024 1048576 4194304 16 9
      jpeg_checked_jpeg_meta_new_typed = [0, 1, 1, 1, 192, 1, 1, 0, 0, 0, 9, (withMeta.length : Int)] /\
    jpeg_checked_jpeg_validate_typed withMeta 0 withMeta.length 8 1024 1048576 4194304 16 8 = -12 := by
  decide +kernel

/-- Concrete end-to-end witness for DQT zero quantization entry CVE (`-7`), DHT `sum(L_1..L_16) > 256`
    (`-8`), and DHT Kraft inequality overflow (`-8`). -/
theorem witness_dqt_zero_and_dht_kraft_cve :
    let zeroDqt := soiBytes ++ dqt8Zero ++ eoiBytes
    let over256Counts : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 2]
    let kraftOver := soiBytes ++ [255, 196, 0, 22, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
        2] ++ eoiBytes
    jpeg_checked_jpeg_validate_typed zeroDqt 0 zeroDqt.length 0 1024 1048576 4194304 16 4096 = -7 /\
    jpeg_checked_dht_counts_loop_typed over256Counts 0 0 0 0 32768 16 (by omega) = -8 /\
    jpeg_checked_jpeg_validate_typed kraftOver 0 kraftOver.length 0 1024 1048576 4194304 16 4096 = -8 := by
  decide +kernel

/-- Concrete end-to-end witness for MCU budget > 10 (`-5`), 4-component CMYK (`ALLOW-CMYK` flag 4),
    and 12-bit SOF2 + 16-bit DQT (`ALLOW-12BIT` flag 32; 12-bit SOF0 strictly rejected `-5`). -/
theorem witness_sof_mcu_budget_and_12bit_cmyk_flags :
    let badMcu := soiBytes ++ sof0BadMcu ++ eoiBytes
    let cmyk := soiBytes ++ dqt8Valid ++ sof0Cmyk1x1 ++ sosCmyk4 ++ [0] ++ eoiBytes
    let j12Sof0 := soiBytes ++ dqt16Valid ++ sof0Gray12bit ++ sosBase1 ++ [0] ++ eoiBytes
    let j12Sof2 := soiBytes ++ dqt16Valid ++ sof2Gray12bit ++ sosProgDc ++ [0] ++ eoiBytes
    jpeg_checked_jpeg_validate_typed badMcu 0 badMcu.length 0 1024 1048576 4194304 16 4096 = -5 /\
    jpeg_checked_jpeg_validate_typed cmyk 0 cmyk.length 8 1024 1048576 4194304 16 4096 = -5 /\
    jpeg_checked_jpeg_validate_into_typed cmyk 0 cmyk.length 12 1024 1048576 4194304 16 4096
      jpeg_checked_jpeg_meta_new_typed = [0, 1, 1, 4, 192, 1, 1, 0, 0, 0, 0, (cmyk.length : Int)] /\
    jpeg_checked_jpeg_validate_typed j12Sof0 0 j12Sof0.length 40 1024 1048576 4194304 16 4096 = -5 /\
    jpeg_checked_jpeg_validate_typed j12Sof2 0 j12Sof2.length 9 1024 1048576 4194304 16 4096 = -7 /\
    jpeg_checked_jpeg_validate_typed j12Sof2 0 j12Sof2.length 41 1024 1048576 4194304 16 4096 = 0 := by
  decide +kernel

/-- Concrete end-to-end witness for MJPEG default DHT (`ALLOW-DEFAULT-DHT` flag 8) and
    `0xFF` fill-byte boundary (16 fill bytes accepted, 17 fill bytes rejected with `-3`). -/
theorem witness_mjpeg_default_dht_and_fill_bytes :
    let mjpeg := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ [0] ++ eoiBytes
    let fill16 := soiBytes ++ List.replicate 16 255 ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ [0] ++ eoiBytes
    let fill17 := soiBytes ++ List.replicate 17 255 ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ [0] ++ eoiBytes
    jpeg_checked_jpeg_validate_typed mjpeg 0 mjpeg.length 0 1024 1048576 4194304 16 4096 = -9 /\
    jpeg_checked_jpeg_validate_typed mjpeg 0 mjpeg.length 8 1024 1048576 4194304 16 4096 = 0 /\
    jpeg_checked_jpeg_validate_typed fill16 0 fill16.length 8 1024 1048576 4194304 16 4096 = 0 /\
    jpeg_checked_jpeg_validate_typed fill17 0 fill17.length 8 1024 1048576 4194304 16 4096 = -3 := by
  decide +kernel

/-- Concrete end-to-end witness verifying dirty 12-slot `meta` buffers are completely cleared
    to `[rc, -1, -1, ..., -1]` on `-1`, `-2`, `-7`, and `-10` error paths. -/
theorem witness_error_meta_clearing_end_to_end :
    let dirty : List Int := List.replicate 12 42
    let e7 := soiBytes ++ [255, 219, 0, 2] ++ eoiBytes
    let e10 := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ [1, 255, 1] ++ eoiBytes
    jpeg_checked_jpeg_validate_into_typed [255, 216, 255, 217] 0 4 64 1024 1048576 4194304 16 4096 dirty =
      [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] /\
    jpeg_checked_jpeg_validate_into_typed [0, 0, 0, 0] 0 4 0 1024 1048576 4194304 16 4096 dirty =
      [-2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] /\
    jpeg_checked_jpeg_validate_into_typed e7 0 e7.length 0 1024 1048576 4194304 16 4096 dirty =
      [-7, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] /\
    jpeg_checked_jpeg_validate_into_typed e10 0 e10.length 8 1024 1048576 4194304 16 4096 dirty =
      [-10, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] := by
  decide +kernel

/-- Concrete end-to-end witness pinning Round-2/3 T.81 SOF/DQT/DHT invariants:
    12-bit decoded-byte 2B/sample cap (`-4`), 16-bit DQT in 8-bit frame in BOTH orders (`-7`),
    strict Kraft `< 65536` (`L_1=2 -> -8`), zero-symbol DHT (`-8`), DC/AC symbol validation (`-8`),
    progressive AC EOBRUN `0x10` accepted on SOF2 (`0`) and rejected on SOF0 in BOTH orders (`-8`),
    and baseline SOF0 `Th in 0..1` in BOTH orders (`-8`). -/
theorem witness_t81_precision_dqt_and_dht_hardening :
    let j12Cap1 := soiBytes ++ sof2Gray12bit ++ eoiBytes
    let j12 := soiBytes ++ dqt16Valid ++ sof2Gray12bit ++ sosProgDc ++ [0] ++ eoiBytes
    let dqt16BeforeSof0 := soiBytes ++ dqt16Valid ++ sof0Gray1x1 ++ eoiBytes
    let dqt16AfterSof0 := soiBytes ++ sof0Gray1x1 ++ dqt16Valid ++ eoiBytes
    let dhtKraftEq := soiBytes ++ [255, 196, 0, 21, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ++ eoiBytes
    let dhtZeroSym := soiBytes ++ [255, 196, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ eoiBytes
    let dhtBadDc := soiBytes ++ [255, 196, 0, 20, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12] ++ eoiBytes
    let dhtEob := [255, 196, 0, 20, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16]
    let dhtBadAcAfterSof0 := soiBytes ++ sof0Gray1x1 ++ dhtEob ++ eoiBytes
    let dhtBadAcBeforeSof0 := soiBytes ++ dhtEob ++ sof0Gray1x1 ++ eoiBytes
    let dhtEobSof2Ok := soiBytes ++ dqt8Valid ++ sof2Gray1x1 ++ dhtEob ++ sosProgDc ++ [0] ++ [255, 218, 0, 8, 1, 1, 0,
        1, 63, 0] ++ [0] ++ eoiBytes
    let dhtSof0Th2After := soiBytes ++ sof0Gray1x1 ++ [255, 196, 0, 20, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0] ++ eoiBytes
    let dhtSof0Th2Before := soiBytes ++ [255, 196, 0, 20, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0] ++ sof0Gray1x1 ++ eoiBytes
    let dhtSof0Th3Before := soiBytes ++ [255, 196, 0, 20, 19, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0] ++ sof0Gray1x1 ++ eoiBytes
    jpeg_checked_jpeg_validate_typed j12Cap1 0 j12Cap1.length 41 1024 1048576 1 16 4096 = -4 /\
    jpeg_checked_jpeg_validate_typed j12 0 j12.length 41 1024 1048576 2 16 4096 = 0 /\
    jpeg_checked_jpeg_validate_typed dqt16BeforeSof0 0 dqt16BeforeSof0.length 40 1024 1048576 4194304 16 4096 = -7 /\
    jpeg_checked_jpeg_validate_typed dqt16AfterSof0 0 dqt16AfterSof0.length 40 1024 1048576 4194304 16 4096 = -7 /\
    jpeg_checked_jpeg_validate_typed dhtKraftEq 0 dhtKraftEq.length 0 1024 1048576 4194304 16 4096 = -8 /\
    jpeg_checked_jpeg_validate_typed dhtZeroSym 0 dhtZeroSym.length 0 1024 1048576 4194304 16 4096 = -8 /\
    jpeg_checked_jpeg_validate_typed dhtBadDc 0 dhtBadDc.length 0 1024 1048576 4194304 16 4096 = -8 /\
    jpeg_checked_jpeg_validate_typed dhtBadAcAfterSof0 0 dhtBadAcAfterSof0.length 0 1024 1048576 4194304 16 4096 = -8 /\
    jpeg_checked_jpeg_validate_typed dhtBadAcBeforeSof0 0 dhtBadAcBeforeSof0.length 0 1024 1048576 4194304 16 4096 = -8
        /\
    jpeg_checked_jpeg_validate_typed dhtEobSof2Ok 0 dhtEobSof2Ok.length 9 1024 1048576 4194304 16 4096 = 0 /\
    jpeg_checked_jpeg_validate_typed dhtSof0Th2After 0 dhtSof0Th2After.length 0 1024 1048576 4194304 16 4096 = -8 /\
    jpeg_checked_jpeg_validate_typed dhtSof0Th2Before 0 dhtSof0Th2Before.length 0 1024 1048576 4194304 16 4096 = -8 /\
    jpeg_checked_jpeg_validate_typed dhtSof0Th3Before 0 dhtSof0Th3Before.length 0 1024 1048576 4194304 16 4096 = -8 :=
        by
  decide +kernel

/-- Concrete end-to-end witness pinning Round-2/3/4 T.81 baseline SOS/ECS invariants:
    baseline SOF0 missing component at EOI (`-9`), duplicate baseline component scan (`-9`),
    empty ECS (`-10`), empty restart interval between `RST0` and `RST1` (`-10`),
    empty final restart interval after `RST0` (`-10`), and non-empty intervals around `RST0` (`0`). -/
theorem witness_t81_sos_and_ecs_hardening :
    let sof0Rgb := [255, 192, 0, 17, 8, 0, 1, 0, 1, 3, 1, 17, 0, 2, 17, 0, 3, 17, 0]
    let dri1 := [255, 221, 0, 4, 0, 1]
    let sosMissComp := soiBytes ++ dqt8Valid ++ sof0Rgb ++ [255, 218, 0, 8, 1, 1, 0, 0, 63, 0] ++ [0] ++ eoiBytes
    let sosDupBase := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ [0] ++ sosBase1 ++ [0] ++ eoiBytes
    let emptyEcs := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ sosBase1 ++ eoiBytes
    let emptyBetweenRst := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ dri1 ++ sosBase1 ++ [1, 255, 208, 255, 209,
        2] ++ eoiBytes
    let emptyAfterRst := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ dri1 ++ sosBase1 ++ [1, 255, 208] ++ eoiBytes
    let nonemptyRstOk := soiBytes ++ dqt8Valid ++ sof0Gray1x1 ++ dri1 ++ sosBase1 ++ [1, 255, 208, 2, 255, 209,
        3] ++ eoiBytes
    jpeg_checked_jpeg_validate_typed sosMissComp 0 sosMissComp.length 8 1024 1048576 4194304 16 4096 = -9 /\
    jpeg_checked_jpeg_validate_typed sosDupBase 0 sosDupBase.length 8 1024 1048576 4194304 16 4096 = -9 /\
    jpeg_checked_jpeg_validate_typed emptyEcs 0 emptyEcs.length 8 1024 1048576 4194304 16 4096 = -10 /\
    jpeg_checked_jpeg_validate_typed emptyBetweenRst 0 emptyBetweenRst.length 8 1024 1048576 4194304 16 4096 = -10 /\
    jpeg_checked_jpeg_validate_typed emptyAfterRst 0 emptyAfterRst.length 8 1024 1048576 4194304 16 4096 = -10 /\
    jpeg_checked_jpeg_validate_typed nonemptyRstOk 0 nonemptyRstOk.length 8 1024 1048576 4194304 16 4096 = 0 := by
  decide +kernel

/-- Concrete end-to-end witness pinning Round-2/3 T.81 progressive SOF2 multi-scan invariants:
    AC-refinement-before-initial (`-9`), raw DC refinement without DC table (`0`),
    DC bitplane progression (`Ah=0,Al=2 -> Ah=2,Al=1 -> Ah=1,Al=0` -> `0`),
    and DC bitplane skip (`Ah=0,Al=2 -> Ah=1,Al=0` -> `-9`). -/
theorem witness_t81_progressive_scan_order_hardening :
    let progAcRefBeforeInit := soiBytes ++ dqt8Valid ++ sof2Gray1x1 ++ sosProgDc ++ [0] ++ [255, 218, 0, 8, 1, 1, 0, 1,
        63, 16] ++ [0] ++ eoiBytes
    let progRawDcRef := soiBytes ++ dqt8Valid ++ sof2Gray1x1 ++ [255, 218, 0, 8, 1, 1, 0, 0, 0, 1] ++ [0] ++ [255, 218,
        0, 8, 1, 1, 32, 0, 0, 16] ++ [0] ++ eoiBytes
    let progDcBpOk := soiBytes ++ dqt8Valid ++ sof2Gray1x1 ++ [255, 218, 0, 8, 1, 1, 0, 0, 0, 2] ++ [0] ++ [255, 218, 0,
        8, 1, 1, 0, 0, 0, 33] ++ [0] ++ [255, 218, 0, 8, 1, 1, 0, 0, 0, 16] ++ [0] ++ eoiBytes
    let progDcBpSkip := soiBytes ++ dqt8Valid ++ sof2Gray1x1 ++ [255, 218, 0, 8, 1, 1, 0, 0, 0, 2] ++ [0] ++ [255, 218,
        0, 8, 1, 1, 0, 0, 0, 16] ++ [0] ++ eoiBytes
    jpeg_checked_jpeg_validate_typed progAcRefBeforeInit 0 progAcRefBeforeInit.length 9 1024 1048576 4194304 16 4096 =
        -9 /\
    jpeg_checked_jpeg_validate_typed progRawDcRef 0 progRawDcRef.length 9 1024 1048576 4194304 16 4096 = 0 /\
    jpeg_checked_jpeg_validate_typed progDcBpOk 0 progDcBpOk.length 9 1024 1048576 4194304 16 4096 = 0 /\
    jpeg_checked_jpeg_validate_typed progDcBpSkip 0 progDcBpSkip.length 9 1024 1048576 4194304 16 4096 = -9 := by
  decide +kernel

/-! ## Complete Axiom Audit (100% of Public Theorems) -/

#print axioms jpeg_meta_new_and_undersized_meta_universal
#print axioms jpeg_meta_cleared_on_every_error_universal
#print axioms jpeg_wrapper_propagation_universal
#print axioms jpeg_fixnum61_and_overflow_free_bounds_universal
#print axioms jpeg_soi_mismatch_and_short_input_rejection_universal
#print axioms jpeg_encode_1x1_size_and_error_safety_universal
#print axioms jpeg_sof_mode_and_policy_gating_universal
#print axioms jpeg_sof_sampling_and_mcu_budget_universal
#print axioms jpeg_dqt_zero_entry_and_pt_bounds_universal
#print axioms jpeg_dht_symbol_sum_and_kraft_universal
#print axioms jpeg_sos_spectral_and_table_mask_universal
#print axioms jpeg_mask_algebra_universal
#print axioms jpeg_skip_ff_fill_cap_universal
#print axioms jpeg_encode_1x1_entropy_no_ff_universal
#print axioms witness_all_14_error_codes_pinned
#print axioms witness_encode_1x1_baseline_roundtrip_and_hygiene
#print axioms witness_progressive_sof2_multiscan_and_max_scans
#print axioms witness_dri_rst_sequence_and_byte_stuffing
#print axioms witness_trailing_polyglot_and_meta_budget
#print axioms witness_dqt_zero_and_dht_kraft_cve
#print axioms witness_sof_mcu_budget_and_12bit_cmyk_flags
#print axioms witness_mjpeg_default_dht_and_fill_bytes
#print axioms witness_error_meta_clearing_end_to_end
#print axioms witness_t81_precision_dqt_and_dht_hardening
#print axioms witness_t81_sos_and_ecs_hardening
#print axioms witness_t81_progressive_scan_order_hardening

end JpegCheckedProof
