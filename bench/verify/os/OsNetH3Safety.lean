-- @alien-proof: extracted
/-
  OsNetH3Safety: universal Lean 4 safety theorems H3_1..H3_6 for the zero-import
  AlienNet v3 scalar HTTP/3 & QPACK decision kernel
  (lib/os/net_h3_access.aln -> bench/verify/os/OsNetH3Extracted.lean).
  Specification: docs/ALIEN-OS-NETWORKING-V3-DESIGN.md Sections 1.1, 5.2, 7.1.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsNetH3Extracted

open AlienPrelude
open OsNetH3Extracted

namespace OsNetH3Safety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

private theorem aFxWrap_of_inFix61 {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  by_cases hge : 0 <= n
  . have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]
    split <;> omega
  . have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 =
          n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [<- h1]
      exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]
    split <;> omega

private theorem wneg2 : aFxWrap (-2) = -2 := rfl
private theorem wneg1 : aFxWrap (-1) = -1 := rfl
private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w4 : aFxWrap 4 = 4 := rfl
private theorem w5 : aFxWrap 5 = 5 := rfl
private theorem w6 : aFxWrap 6 = 6 := rfl
private theorem w7 : aFxWrap 7 = 7 := rfl
private theorem w8 : aFxWrap 8 = 8 := rfl
private theorem w9 : aFxWrap 9 = 9 := rfl
private theorem whi20 : aFxWrap 1048575 = 1048575 := rfl
private theorem whi30 : aFxWrap 1073741823 = 1073741823 := rfl
private theorem wlo32 : aFxWrap 4294967295 = 4294967295 := rfl
private theorem wpow32 : aFxWrap 4294967296 = 4294967296 := rfl
private theorem wmaxid : aFxWrap 4503599627370495 = 4503599627370495 := rfl

private theorem dite_false_true {P : Prop} [Decidable P] {b : Bool} :
    ((if _ : P then b else false) = true) <-> (P /\ b = true) := by
  by_cases h : P <;> simp [h]

private theorem dite_true_eq_true {P : Prop} [Decidable P] {b : Bool} :
    ((if _ : P then true else b) = true) <-> (P \/ b = true) := by
  by_cases h : P <;> simp [h]

private theorem flag_iff {x : Int} (hx : inFix61 x) :
    os_net_h3_access_os_net_h3_flag_p_typed x = true <-> (x = 0 \/ x = 1) := by
  simp only [os_net_h3_access_os_net_h3_flag_p_typed, aFxWrap_of_inFix61 hx, w0, w1,
             Bool.or_eq_true, decide_eq_true_eq]

private theorem limbs_ok_iff {hi30 lo32 : Int} (hhi : inFix61 hi30) (hlo : inFix61 lo32) :
    os_net_h3_access_os_net_h3_vlq_limbs_ok_typed hi30 lo32 = true <->
      (0 <= hi30 /\ hi30 <= 1073741823 /\ 0 <= lo32 /\ lo32 <= 4294967295) := by
  simp only [os_net_h3_access_os_net_h3_vlq_limbs_ok_typed,
             os_net_h3_access_h3_vlq_hi30_max_typed, os_net_h3_access_h3_vlq_lo32_max_typed,
             aFxWrap_of_inFix61 hhi, aFxWrap_of_inFix61 hlo, w0, whi30, wlo32,
             dite_false_true, decide_eq_true_eq]

private theorem mul_add_in_fix61 {hi30 lo32 : Int}
    (hhi0 : 0 <= hi30) (hhi20 : hi30 <= 1048575) (hlo0 : 0 <= lo32) (hlo32 : lo32 <= 4294967295) :
    aFxAddInt (aFxMulInt hi30 4294967296) lo32 = hi30 * 4294967296 + lo32 := by
  have hhi_in : inFix61 hi30 := by unfold inFix61; omega
  have hlo_in : inFix61 lo32 := by unfold inFix61; omega
  have hm_in : inFix61 (hi30 * 4294967296) := by unfold inFix61; omega
  have ha_in : inFix61 (hi30 * 4294967296 + lo32) := by unfold inFix61; omega
  unfold aFxAddInt aFxMulInt
  simp only [aFxWrap_of_inFix61 hhi_in, aFxWrap_of_inFix61 hlo_in, wpow32,
             aFxWrap_of_inFix61 hm_in, aFxWrap_of_inFix61 ha_in]

-- ---------------------------------------------------------------------------
-- H3_1: 62-Bit VLQ Split-Limb (hi30, lo32) Field-Specific Projections
-- ---------------------------------------------------------------------------

theorem H3_1a_vlq_len_and_stream_id_bounds
    (hi30 lo32 max_len : Int)
    (hhi : inFix61 hi30) (hlo : inFix61 lo32) (hm : inFix61 max_len) :
    (os_net_h3_access_os_net_h3_vlq_len_ok_typed hi30 lo32 max_len = true <->
      (0 <= hi30 /\ hi30 <= 1048575 /\ 0 <= lo32 /\ lo32 <= 4294967295 /\
       0 <= max_len /\ max_len <= 4503599627370495 /\
       hi30 * 4294967296 + lo32 <= max_len)) /\
    (os_net_h3_access_os_net_h3_vlq_id_ok_typed hi30 lo32 = true <->
      (0 <= hi30 /\ hi30 <= 1048575 /\ 0 <= lo32 /\ lo32 <= 4294967295)) /\
    (hi30 > 1048575 ->
      os_net_h3_access_os_net_h3_vlq_proj_len_typed hi30 lo32 max_len = -1 /\
      os_net_h3_access_os_net_h3_vlq_proj_stream_id_typed hi30 lo32 = -1 /\
      os_net_h3_access_os_net_h3_vlq_proj_goaway_typed hi30 lo32 = -1) := by
  have hlen_proj :
      os_net_h3_access_os_net_h3_vlq_len_ok_typed hi30 lo32 max_len = true <->
      (0 <= hi30 /\ hi30 <= 1048575 /\ 0 <= lo32 /\ lo32 <= 4294967295 /\
       0 <= max_len /\ max_len <= 4503599627370495 /\
       hi30 * 4294967296 + lo32 <= max_len) := by
    unfold os_net_h3_access_os_net_h3_vlq_len_ok_typed
    unfold os_net_h3_access_os_net_h3_vlq_proj_len_typed
    by_cases hlimbs : os_net_h3_access_os_net_h3_vlq_limbs_ok_typed hi30 lo32 = true
    . have hl := (limbs_ok_iff hhi hlo).mp hlimbs
      simp only [hlimbs, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                 os_net_h3_access_h3_vlq_invalid_typed, os_net_h3_access_h3_max_id_typed,
                 os_net_h3_access_h3_vlq_hi20_max_typed,
                 aFxWrap_of_inFix61 hhi, aFxWrap_of_inFix61 hm, w0, wneg1, whi20, wmaxid]
      by_cases hm_bad : max_len < 0 \/ max_len > 4503599627370495
      . have hmb : (if _h : max_len < 0 then true else decide (max_len > 4503599627370495)) = true := by
          rw [dite_true_eq_true, decide_eq_true_eq]; exact hm_bad
        simp only [hmb, ↓reduceDIte, wneg1, decide_eq_true_eq]; omega
      . have hmb : (if _h : max_len < 0 then true else decide (max_len > 4503599627370495)) = false := by
          apply Bool.eq_false_iff.mpr; intro ht; rw [dite_true_eq_true, decide_eq_true_eq] at ht; exact hm_bad ht
        simp only [hmb, Bool.false_eq_true, ↓reduceDIte]
        by_cases hhi_gt : hi30 > 1048575
        . simp only [hhi_gt, ↓reduceDIte, wneg1, decide_eq_true_eq]; omega
        . simp only [hhi_gt, ↓reduceDIte]
          have hval : aFxAddInt (aFxMulInt hi30 4294967296) lo32 = hi30 * 4294967296 + lo32 :=
            mul_add_in_fix61 hl.1 (by omega) hl.2.2.1 hl.2.2.2
          have hval_in : inFix61 (hi30 * 4294967296 + lo32) := by unfold inFix61; omega
          have hval_wrap : aFxWrap (aFxAddInt (aFxMulInt hi30 4294967296) lo32) = hi30 * 4294967296 + lo32 := by
            rw [hval]; exact aFxWrap_of_inFix61 hval_in
          by_cases hle : hi30 * 4294967296 + lo32 <= max_len
          . simp only [hval_wrap]
            have hc : (decide (hi30 * 4294967296 + lo32 >= 0) &&
                       decide (hi30 * 4294967296 + lo32 <= max_len)) = true := by
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
            simp only [hc, ↓reduceDIte, hval_wrap, decide_eq_true_eq]; omega
          . simp only [hval_wrap]
            have hc : (decide (hi30 * 4294967296 + lo32 >= 0) &&
                       decide (hi30 * 4294967296 + lo32 <= max_len)) = false := by
              apply Bool.eq_false_iff.mpr; intro ht
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht; omega
            simp only [hc, Bool.false_eq_true, ↓reduceDIte, wneg1, decide_eq_true_eq]; omega
    . have hl_f : os_net_h3_access_os_net_h3_vlq_limbs_ok_typed hi30 lo32 = false :=
        Bool.eq_false_iff.mpr hlimbs
      have hnl : ¬(0 <= hi30 /\ hi30 <= 1073741823 /\ 0 <= lo32 /\ lo32 <= 4294967295) := by
        intro h'; exact hlimbs ((limbs_ok_iff hhi hlo).mpr h')
      simp only [hl_f, Bool.not_false, ↓reduceDIte, os_net_h3_access_h3_vlq_invalid_typed,
                 wneg1, w0, decide_eq_true_eq]
      omega
  have hid_proj :
      os_net_h3_access_os_net_h3_vlq_id_ok_typed hi30 lo32 = true <->
      (0 <= hi30 /\ hi30 <= 1048575 /\ 0 <= lo32 /\ lo32 <= 4294967295) := by
    by_cases hlimbs : os_net_h3_access_os_net_h3_vlq_limbs_ok_typed hi30 lo32 = true
    . have hl := (limbs_ok_iff hhi hlo).mp hlimbs
      have hhi_w : aFxWrap hi30 = hi30 := aFxWrap_of_inFix61 hhi
      by_cases hhi_gt : hi30 > 1048575
      . have hp : os_net_h3_access_os_net_h3_vlq_proj_stream_id_typed hi30 lo32 = -1 := by
          unfold os_net_h3_access_os_net_h3_vlq_proj_stream_id_typed
          simp only [hlimbs, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                     os_net_h3_access_h3_vlq_invalid_typed, os_net_h3_access_h3_vlq_hi20_max_typed,
                     hhi_w, whi20, hhi_gt]
        unfold os_net_h3_access_os_net_h3_vlq_id_ok_typed
        rw [hp]
        simp only [wneg1, w0, decide_eq_true_eq]
        constructor
        . intro h; exact absurd h (by decide)
        . intro h; exfalso; have hle := h.2.1; omega
      . have hval : aFxAddInt (aFxMulInt hi30 4294967296) lo32 = hi30 * 4294967296 + lo32 :=
          mul_add_in_fix61 hl.1 (by omega) hl.2.2.1 hl.2.2.2
        have hval_in : inFix61 (hi30 * 4294967296 + lo32) := by unfold inFix61; omega
        have hval_wrap : aFxWrap (aFxAddInt (aFxMulInt hi30 4294967296) lo32) = hi30 * 4294967296 + lo32 := by
          rw [hval]; exact aFxWrap_of_inFix61 hval_in
        have hp : os_net_h3_access_os_net_h3_vlq_proj_stream_id_typed hi30 lo32 = hi30 * 4294967296 + lo32 := by
          unfold os_net_h3_access_os_net_h3_vlq_proj_stream_id_typed
          simp only [hlimbs, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                     os_net_h3_access_h3_vlq_invalid_typed, os_net_h3_access_h3_max_id_typed,
                     os_net_h3_access_h3_vlq_hi20_max_typed, hhi_w, whi20, hhi_gt,
                     w0, wmaxid, hval, aFxWrap_of_inFix61 hval_in]
          have hc : (if _h : hi30 * 4294967296 + lo32 >= 0 then
                       decide (hi30 * 4294967296 + lo32 <= 4503599627370495)
                     else false) = true := by
            rw [dite_false_true, decide_eq_true_eq]; omega
          simp only [hc, ↓reduceDIte]
        unfold os_net_h3_access_os_net_h3_vlq_id_ok_typed
        rw [hp]
        simp only [aFxWrap_of_inFix61 hval_in, w0, decide_eq_true_eq]
        omega
    . have hl_f : os_net_h3_access_os_net_h3_vlq_limbs_ok_typed hi30 lo32 = false :=
        Bool.eq_false_iff.mpr hlimbs
      have hnl : ¬(0 <= hi30 /\ hi30 <= 1073741823 /\ 0 <= lo32 /\ lo32 <= 4294967295) := by
        intro h'; exact hlimbs ((limbs_ok_iff hhi hlo).mpr h')
      unfold os_net_h3_access_os_net_h3_vlq_id_ok_typed
      unfold os_net_h3_access_os_net_h3_vlq_proj_stream_id_typed
      simp only [hl_f, Bool.not_false, ↓reduceDIte, os_net_h3_access_h3_vlq_invalid_typed,
                 wneg1, w0, decide_eq_true_eq]
      omega
  refine ⟨hlen_proj, hid_proj, ?_⟩
  intro hgt
  have hp_len : os_net_h3_access_os_net_h3_vlq_proj_len_typed hi30 lo32 max_len = -1 := by
    unfold os_net_h3_access_os_net_h3_vlq_proj_len_typed
    simp only [os_net_h3_access_h3_vlq_invalid_typed, os_net_h3_access_h3_vlq_hi20_max_typed,
               aFxWrap_of_inFix61 hhi, whi20, hgt, ↓reduceDIte]
    split
    . rfl
    . split <;> simp
  have hp_id : os_net_h3_access_os_net_h3_vlq_proj_stream_id_typed hi30 lo32 = -1 := by
    unfold os_net_h3_access_os_net_h3_vlq_proj_stream_id_typed
    simp only [os_net_h3_access_h3_vlq_invalid_typed, os_net_h3_access_h3_vlq_hi20_max_typed,
               aFxWrap_of_inFix61 hhi, whi20, hgt, ↓reduceDIte]
    split <;> rfl
  have hp_go : os_net_h3_access_os_net_h3_vlq_proj_goaway_typed hi30 lo32 = -1 := by
    unfold os_net_h3_access_os_net_h3_vlq_proj_goaway_typed
    rw [hp_id]
    simp only [os_net_h3_access_h3_vlq_invalid_typed, wneg1, w0, Bool.and_eq_true,
               decide_eq_true_eq]
    split
    . omega
    . rfl
  exact ⟨hp_len, hp_id, hp_go⟩

theorem H3_1b_settings_key_split_limb_identity_no_collapse
    (a_hi30 a_lo32 b_hi30 b_lo32 : Int)
    (hah : inFix61 a_hi30) (hal : inFix61 a_lo32)
    (hbh : inFix61 b_hi30) (hbl : inFix61 b_lo32) :
    (os_net_h3_access_os_net_h3_settings_key_eq_typed a_hi30 a_lo32 b_hi30 b_lo32 = true <->
      (0 <= a_hi30 /\ a_hi30 <= 1073741823 /\ 0 <= a_lo32 /\ a_lo32 <= 4294967295 /\
       0 <= b_hi30 /\ b_hi30 <= 1073741823 /\ 0 <= b_lo32 /\ b_lo32 <= 4294967295 /\
       a_hi30 = b_hi30 /\ a_lo32 = b_lo32)) /\
    ((a_hi30 ≠ b_hi30 \/ a_lo32 ≠ b_lo32) ->
      os_net_h3_access_os_net_h3_settings_key_eq_typed a_hi30 a_lo32 b_hi30 b_lo32 = false) := by
  have hiff :
      os_net_h3_access_os_net_h3_settings_key_eq_typed a_hi30 a_lo32 b_hi30 b_lo32 = true <->
      (0 <= a_hi30 /\ a_hi30 <= 1073741823 /\ 0 <= a_lo32 /\ a_lo32 <= 4294967295 /\
       0 <= b_hi30 /\ b_hi30 <= 1073741823 /\ 0 <= b_lo32 /\ b_lo32 <= 4294967295 /\
       a_hi30 = b_hi30 /\ a_lo32 = b_lo32) := by
    simp only [os_net_h3_access_os_net_h3_settings_key_eq_typed, dite_false_true,
               limbs_ok_iff hah hal, limbs_ok_iff hbh hbl,
               aFxWrap_of_inFix61 hah, aFxWrap_of_inFix61 hal,
               aFxWrap_of_inFix61 hbh, aFxWrap_of_inFix61 hbl, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  refine ⟨hiff, ?_⟩
  intro hneq
  apply Bool.eq_false_iff.mpr
  intro ht
  have heq := hiff.mp ht
  omega

theorem H3_1c_frame_type_proj_known_vs_unknown_sentinel
    (hi30 lo32 : Int) (hhi : inFix61 hi30) (hlo : inFix61 lo32) :
    ((0 <= hi30 /\ hi30 <= 1073741823 /\ 0 <= lo32 /\ lo32 <= 4294967295) ->
      (if hi30 = 0 /\ lo32 <= 9 then
         os_net_h3_access_os_net_h3_vlq_frame_type_proj_typed hi30 lo32 = lo32
       else
         os_net_h3_access_os_net_h3_vlq_frame_type_proj_typed hi30 lo32 = -2)) /\
    ((hi30 < 0 \/ hi30 > 1073741823 \/ lo32 < 0 \/ lo32 > 4294967295) ->
      os_net_h3_access_os_net_h3_vlq_frame_type_proj_typed hi30 lo32 = -1) := by
  constructor
  . intro hdom
    have hlimbs : os_net_h3_access_os_net_h3_vlq_limbs_ok_typed hi30 lo32 = true :=
      (limbs_ok_iff hhi hlo).mpr hdom
    unfold os_net_h3_access_os_net_h3_vlq_frame_type_proj_typed
    unfold os_net_h3_access_os_net_h3_vlq_proj_type_typed
    simp only [hlimbs, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
               os_net_h3_access_h3_vlq_unknown_sentinel_typed,
               aFxWrap_of_inFix61 hhi, aFxWrap_of_inFix61 hlo, w0, w9,
               Bool.and_eq_true, decide_eq_true_eq]
    by_cases hk : hi30 = 0 /\ lo32 <= 9
    . simp only [hk, and_self, ↓reduceIte, ↓reduceDIte]
    . simp only [hk, ↓reduceIte, ↓reduceDIte]
  . intro hbad
    have hlimbs : os_net_h3_access_os_net_h3_vlq_limbs_ok_typed hi30 lo32 = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hdom := (limbs_ok_iff hhi hlo).mp ht
      omega
    unfold os_net_h3_access_os_net_h3_vlq_frame_type_proj_typed
    unfold os_net_h3_access_os_net_h3_vlq_proj_type_typed
    simp only [hlimbs, Bool.not_false, ↓reduceDIte, os_net_h3_access_h3_vlq_invalid_typed]

-- ---------------------------------------------------------------------------
-- H3_2: Static-Only Non-Huffman QPACK (RIC == 0 && DeltaBase == 0)
-- ---------------------------------------------------------------------------

theorem H3_2_qpack_static_only_non_huffman
    (ric sign_bit delta_base : Int)
    (hr : inFix61 ric) (hs : inFix61 sign_bit) (hd : inFix61 delta_base) :
    (os_net_h3_access_os_net_h3_qpack_prefix_ok_typed ric delta_base = true <->
      (ric = 0 /\ delta_base = 0)) /\
    (os_net_h3_access_os_net_h3_qpack_static_ok_typed ric sign_bit delta_base = true <->
      (ric = 0 /\ sign_bit = 0 /\ delta_base = 0)) := by
  simp only [os_net_h3_access_os_net_h3_qpack_prefix_ok_typed,
             os_net_h3_access_os_net_h3_qpack_static_ok_typed,
             aFxWrap_of_inFix61 hr, aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hd, w0,
             Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨trivial, by constructor <;> intro h <;> omega⟩

-- ---------------------------------------------------------------------------
-- H3_3: Singleton Critical Uni-Stream Discipline & Unknown Uni-Stream Cap
-- ---------------------------------------------------------------------------

theorem H3_3_singleton_critical_uni_stream_and_unknown_cap
    (uni_type already_seen unknown_cnt is_close : Int)
    (ht : inFix61 uni_type) (ha : inFix61 already_seen)
    (hu : inFix61 unknown_cnt) (hc : inFix61 is_close) :
    (os_net_h3_access_os_net_h3_uni_stream_ok_typed 1 already_seen unknown_cnt = false) /\
    ((uni_type = 0 \/ uni_type = 2 \/ uni_type = 3) ->
      (os_net_h3_access_os_net_h3_uni_stream_ok_typed uni_type already_seen unknown_cnt = true <->
        (already_seen = 0 /\ 0 <= unknown_cnt /\ unknown_cnt <= 4))) /\
    ((uni_type = 0 \/ uni_type = 2 \/ uni_type = 3) ->
      os_net_h3_access_os_net_h3_crit_uni_ok_typed uni_type already_seen unknown_cnt 1 = false) /\
    ((os_net_h3_access_os_net_h3_uni_stream_ok_typed uni_type already_seen unknown_cnt = true /\
      uni_type ≠ 0 /\ uni_type ≠ 2 /\ uni_type ≠ 3) ->
      (0 <= unknown_cnt /\ unknown_cnt < 4)) /\
    (os_net_h3_access_os_net_h3_uni_close_ok_typed is_close = true <-> is_close = 0) := by
  have hpush : os_net_h3_access_os_net_h3_uni_stream_ok_typed 1 already_seen unknown_cnt = false := by
    unfold os_net_h3_access_os_net_h3_uni_stream_ok_typed
    simp only [os_net_h3_access_h3_acc_uni_push_typed, w1, ↓reduceDIte]
    split
    . rfl
    . split <;> simp
  have hcrit_open :
      (uni_type = 0 \/ uni_type = 2 \/ uni_type = 3) ->
      (os_net_h3_access_os_net_h3_uni_stream_ok_typed uni_type already_seen unknown_cnt = true <->
        (already_seen = 0 /\ 0 <= unknown_cnt /\ unknown_cnt <= 4)) := by
    intro hcu
    unfold os_net_h3_access_os_net_h3_uni_stream_ok_typed
    simp only [os_net_h3_access_h3_acc_max_unknown_uni_typed, os_net_h3_access_h3_acc_uni_push_typed,
               os_net_h3_access_h3_acc_uni_control_typed, os_net_h3_access_h3_acc_uni_qpack_enc_typed,
               os_net_h3_access_h3_acc_uni_qpack_dec_typed,
               aFxWrap_of_inFix61 ht, aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hu,
               w0, w1, w2, w3, w4]
    by_cases hfl : os_net_h3_access_os_net_h3_flag_p_typed already_seen = true
    . have ha01 := (flag_iff ha).mp hfl
      simp only [hfl, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      by_cases hub : unknown_cnt < 0 \/ unknown_cnt > 4
      . have hub_t : (if _h : unknown_cnt < 0 then true else decide (unknown_cnt > 4)) = true := by
          rw [dite_true_eq_true, decide_eq_true_eq]; exact hub
        simp only [hub_t, ↓reduceDIte, Bool.false_eq_true]
        exact ⟨False.elim, by omega⟩
      . have hub_f : (if _h : unknown_cnt < 0 then true else decide (unknown_cnt > 4)) = false := by
          apply Bool.eq_false_iff.mpr; intro h'; rw [dite_true_eq_true, decide_eq_true_eq] at h'; exact hub h'
        have hnp : uni_type ≠ 1 := by omega
        have hct : (if _h : uni_type = 0 then true else if _h : uni_type = 2 then true else decide (uni_type = 3)) = true := by
          rw [dite_true_eq_true, dite_true_eq_true, decide_eq_true_eq]; exact hcu
        simp only [hub_f, Bool.false_eq_true, hnp, hct, ↓reduceDIte, decide_eq_true_eq]; omega
    . have hfl_f : os_net_h3_access_os_net_h3_flag_p_typed already_seen = false :=
        Bool.eq_false_iff.mpr hfl
      have hna : ¬(already_seen = 0 \/ already_seen = 1) := by
        intro h01; exact hfl ((flag_iff ha).mpr h01)
      simp only [hfl_f, Bool.not_false, ↓reduceDIte, Bool.false_eq_true]
      exact ⟨False.elim, by omega⟩
  have hcrit_close :
      (uni_type = 0 \/ uni_type = 2 \/ uni_type = 3) ->
      os_net_h3_access_os_net_h3_crit_uni_ok_typed uni_type already_seen unknown_cnt 1 = false := by
    intro hcu
    unfold os_net_h3_access_os_net_h3_crit_uni_ok_typed
    have hfl1 : os_net_h3_access_os_net_h3_flag_p_typed 1 = true := by rfl
    have hct : (if _h : uni_type = 0 then true else if _h : uni_type = 2 then true else decide (uni_type = 3)) = true := by
      rw [dite_true_eq_true, dite_true_eq_true, decide_eq_true_eq]; exact hcu
    simp only [hfl1, Bool.not_true, Bool.false_eq_true,
               os_net_h3_access_h3_acc_uni_control_typed, os_net_h3_access_h3_acc_uni_qpack_enc_typed,
               os_net_h3_access_h3_acc_uni_qpack_dec_typed,
               aFxWrap_of_inFix61 ht, w0, w1, w2, w3, hct, ↓reduceDIte]
  have hunk_cap :
      (os_net_h3_access_os_net_h3_uni_stream_ok_typed uni_type already_seen unknown_cnt = true /\
       uni_type ≠ 0 /\ uni_type ≠ 2 /\ uni_type ≠ 3) ->
      (0 <= unknown_cnt /\ unknown_cnt < 4) := by
    rintro ⟨hok, h0, h2, h3⟩
    unfold os_net_h3_access_os_net_h3_uni_stream_ok_typed at hok
    simp only [os_net_h3_access_h3_acc_max_unknown_uni_typed, os_net_h3_access_h3_acc_uni_push_typed,
               os_net_h3_access_h3_acc_uni_control_typed, os_net_h3_access_h3_acc_uni_qpack_enc_typed,
               os_net_h3_access_h3_acc_uni_qpack_dec_typed, os_net_h3_access_h3_vlq_unknown_sentinel_typed,
               aFxWrap_of_inFix61 ht, aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hu,
               w0, w1, w2, w3, w4, wneg2, h0, h2, ↓reduceDIte] at hok
    by_cases hfl : (!os_net_h3_access_os_net_h3_flag_p_typed already_seen) = true
    . simp only [hfl, ↓reduceDIte, Bool.false_eq_true] at hok
    . simp only [hfl, ↓reduceDIte] at hok
      by_cases hub : (if _h : unknown_cnt < 0 then true else decide (unknown_cnt > 4)) = true
      . simp only [hub, ↓reduceDIte, Bool.false_eq_true] at hok
      . have hge0 : 0 <= unknown_cnt := by
          by_cases hlt : unknown_cnt < 0
          . exfalso; apply hub; rw [dite_true_eq_true, decide_eq_true_eq]; exact Or.inl hlt
          . omega
        simp only [hub, ↓reduceDIte] at hok
        by_cases h1 : uni_type = 1
        . simp only [h1, ↓reduceDIte, Bool.false_eq_true] at hok
        . have hd3 : decide (uni_type = 3) = false := decide_eq_false h3
          simp only [h1, hd3, Bool.false_eq_true, ↓reduceDIte, dite_false_true, decide_eq_true_eq] at hok
          exact ⟨hge0, hok.2⟩
  have hclose : os_net_h3_access_os_net_h3_uni_close_ok_typed is_close = true <-> is_close = 0 := by
    simp only [os_net_h3_access_os_net_h3_uni_close_ok_typed, aFxWrap_of_inFix61 hc, w0,
               decide_eq_true_eq]
  exact ⟨hpush, hcrit_open, hcrit_close, hunk_cap, hclose⟩

-- ---------------------------------------------------------------------------
-- H3_4: Reserved HTTP/2 Frame & PUSH_PROMISE Refusal and Stream-Kind Admission
-- ---------------------------------------------------------------------------

theorem H3_4_reserved_h2_and_push_promise_refusal_and_stream_frame_admission
    (stream_kind frame_type : Int) (hs : inFix61 stream_kind) (hf : inFix61 frame_type) :
    ((frame_type = -1 \/ frame_type = 2 \/ frame_type = 5 \/
      frame_type = 6 \/ frame_type = 8 \/ frame_type = 9) ->
      os_net_h3_access_os_net_h3_frame_allowed_ok_typed stream_kind frame_type = false) /\
    (os_net_h3_access_os_net_h3_frame_allowed_ok_typed 0 frame_type = true <->
      (frame_type = 4 \/ frame_type = 7 \/ frame_type = 3 \/ frame_type = -2)) /\
    (os_net_h3_access_os_net_h3_frame_allowed_ok_typed 1 frame_type = true <->
      (frame_type = 0 \/ frame_type = 1 \/ frame_type = -2)) /\
    ((stream_kind ≠ 0 /\ stream_kind ≠ 1) ->
      os_net_h3_access_os_net_h3_frame_allowed_ok_typed stream_kind frame_type = false) := by
  have hres :
      os_net_h3_access_os_net_h3_frame_reserved_acc_p_typed frame_type = true <->
      (frame_type = 2 \/ frame_type = 6 \/ frame_type = 8 \/ frame_type = 9) := by
    simp only [os_net_h3_access_os_net_h3_frame_reserved_acc_p_typed, aFxWrap_of_inFix61 hf,
               w2, w6, w8, w9, Bool.or_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  have hforb :
      (frame_type = -1 \/ frame_type = 2 \/ frame_type = 5 \/
       frame_type = 6 \/ frame_type = 8 \/ frame_type = 9) ->
      os_net_h3_access_os_net_h3_frame_allowed_ok_typed stream_kind frame_type = false := by
    intro hbad
    unfold os_net_h3_access_os_net_h3_frame_allowed_ok_typed
    simp only [os_net_h3_access_h3_vlq_invalid_typed, os_net_h3_access_h3_acc_frame_push_promise_typed,
               aFxWrap_of_inFix61 hf, wneg1, w5]
    by_cases h1 : frame_type = -1
    . simp only [h1, ↓reduceDIte]
    . simp only [h1, ↓reduceDIte]
      by_cases h2 : frame_type = 2 \/ frame_type = 6 \/ frame_type = 8 \/ frame_type = 9
      . have hr := hres.mpr h2
        simp only [hr, ↓reduceDIte]
      . have h5 : frame_type = 5 := by omega
        subst h5
        simp only [↓reduceDIte]
        split <;> rfl
  have hctrl :
      os_net_h3_access_os_net_h3_frame_allowed_ok_typed 0 frame_type = true <->
      (frame_type = 4 \/ frame_type = 7 \/ frame_type = 3 \/ frame_type = -2) := by
    unfold os_net_h3_access_os_net_h3_frame_allowed_ok_typed
    simp only [os_net_h3_access_h3_vlq_invalid_typed, os_net_h3_access_h3_acc_frame_push_promise_typed,
               os_net_h3_access_h3_acc_stream_ctrl_typed, os_net_h3_access_h3_acc_frame_settings_typed,
               os_net_h3_access_h3_acc_frame_goaway_typed, os_net_h3_access_h3_acc_frame_cancel_push_typed,
               os_net_h3_access_h3_vlq_unknown_sentinel_typed,
               aFxWrap_of_inFix61 hf, wneg2, wneg1, w0, w3, w4, w5, w7]
    by_cases hm1 : frame_type = -1
    . simp only [hm1, ↓reduceDIte, Bool.false_eq_true]
      exact ⟨False.elim, by omega⟩
    . simp only [hm1, ↓reduceDIte]
      by_cases hr : os_net_h3_access_os_net_h3_frame_reserved_acc_p_typed frame_type = true
      . have hr' := hres.mp hr
        simp only [hr, ↓reduceDIte, Bool.false_eq_true]
        exact ⟨False.elim, by omega⟩
      . simp only [hr, ↓reduceDIte]
        by_cases h5 : frame_type = 5
        . simp only [h5, ↓reduceDIte, Bool.false_eq_true]
          exact ⟨False.elim, by omega⟩
        . simp only [h5, Bool.false_eq_true, ↓reduceDIte]
          rw [dite_true_eq_true, dite_true_eq_true, dite_true_eq_true, decide_eq_true_eq]
  have hreq :
      os_net_h3_access_os_net_h3_frame_allowed_ok_typed 1 frame_type = true <->
      (frame_type = 0 \/ frame_type = 1 \/ frame_type = -2) := by
    unfold os_net_h3_access_os_net_h3_frame_allowed_ok_typed
    simp only [os_net_h3_access_h3_vlq_invalid_typed, os_net_h3_access_h3_acc_frame_push_promise_typed,
               os_net_h3_access_h3_acc_stream_ctrl_typed, os_net_h3_access_h3_acc_stream_req_typed,
               os_net_h3_access_h3_acc_frame_data_typed, os_net_h3_access_h3_acc_frame_headers_typed,
               os_net_h3_access_h3_vlq_unknown_sentinel_typed,
               aFxWrap_of_inFix61 hf, wneg2, wneg1, w0, w1, w5]
    by_cases hm1 : frame_type = -1
    . simp only [hm1, ↓reduceDIte, Bool.false_eq_true]
      exact ⟨False.elim, by omega⟩
    . simp only [hm1, ↓reduceDIte]
      by_cases hr : os_net_h3_access_os_net_h3_frame_reserved_acc_p_typed frame_type = true
      . have hr' := hres.mp hr
        simp only [hr, ↓reduceDIte, Bool.false_eq_true]
        exact ⟨False.elim, by omega⟩
      . simp only [hr, ↓reduceDIte]
        by_cases h5 : frame_type = 5
        . simp only [h5, ↓reduceDIte, Bool.false_eq_true]
          exact ⟨False.elim, by omega⟩
        . simp only [h5, Bool.false_eq_true, ↓reduceDIte, show ¬((1 : Int) = 0) by omega]
          rw [dite_true_eq_true, dite_true_eq_true, decide_eq_true_eq]
  have hbad_sk :
      (stream_kind ≠ 0 /\ stream_kind ≠ 1) ->
      os_net_h3_access_os_net_h3_frame_allowed_ok_typed stream_kind frame_type = false := by
    rintro ⟨h0, h1⟩
    unfold os_net_h3_access_os_net_h3_frame_allowed_ok_typed
    simp only [os_net_h3_access_h3_acc_stream_ctrl_typed, os_net_h3_access_h3_acc_stream_req_typed,
               aFxWrap_of_inFix61 hs, w0, w1, h0, h1, ↓reduceDIte]
    split
    . rfl
    . split
      . rfl
      . split <;> rfl
  exact ⟨hforb, hctrl, hreq, hbad_sk⟩

-- ---------------------------------------------------------------------------
-- H3_5: SETTINGS Discipline & Monotonic Non-Increasing GOAWAY Stream-ID Bounds
-- ---------------------------------------------------------------------------

theorem H3_5a_settings_first_frame_no_dup_no_h2_forbidden
    (settings_seen is_dup key_hi30 key_lo32 : Int)
    (hs : inFix61 settings_seen) (hd : inFix61 is_dup)
    (hh : inFix61 key_hi30) (hl : inFix61 key_lo32) :
    (os_net_h3_access_os_net_h3_settings_ok_typed settings_seen is_dup key_hi30 key_lo32 = true <->
      (settings_seen = 0 /\ is_dup = 0 /\
       0 <= key_hi30 /\ key_hi30 <= 1073741823 /\
       0 <= key_lo32 /\ key_lo32 <= 4294967295 /\
       ¬(key_hi30 = 0 /\ 2 <= key_lo32 /\ key_lo32 <= 5))) /\
    ((key_hi30 > 0 /\ key_hi30 <= 1073741823 /\ 2 <= key_lo32 /\ key_lo32 <= 5) ->
      os_net_h3_access_os_net_h3_settings_ok_typed 0 0 key_hi30 key_lo32 = true) := by
  have hiff :
      os_net_h3_access_os_net_h3_settings_ok_typed settings_seen is_dup key_hi30 key_lo32 = true <->
      (settings_seen = 0 /\ is_dup = 0 /\
       0 <= key_hi30 /\ key_hi30 <= 1073741823 /\
       0 <= key_lo32 /\ key_lo32 <= 4294967295 /\
       ¬(key_hi30 = 0 /\ 2 <= key_lo32 /\ key_lo32 <= 5)) := by
    simp only [os_net_h3_access_os_net_h3_settings_ok_typed,
               os_net_h3_access_os_net_h3_settings_key_forbidden_p_typed,
               dite_false_true, limbs_ok_iff hh hl,
               aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hd,
               aFxWrap_of_inFix61 hh, aFxWrap_of_inFix61 hl,
               w0, w2, w5, Bool.not_eq_true', Bool.and_eq_false_iff,
               decide_eq_false_iff_not]
    constructor <;> intro h <;> omega
  refine ⟨hiff, ?_⟩
  intro hup
  simp only [os_net_h3_access_os_net_h3_settings_ok_typed,
             os_net_h3_access_os_net_h3_settings_key_forbidden_p_typed,
             dite_false_true, limbs_ok_iff hh hl,
             aFxWrap_of_inFix61 hh, aFxWrap_of_inFix61 hl,
             w0, w2, w5, Bool.not_eq_true', Bool.and_eq_false_iff,
             decide_eq_false_iff_not]
  refine ⟨trivial, trivial, ⟨by omega, by omega, by omega, by omega⟩, Or.inl (Or.inl (by omega))⟩

theorem H3_5b_goaway_monotonic_and_admit_bound
    (settings_seen prev_id new_id goaway_id next_stream_id : Int)
    (hs : inFix61 settings_seen) (hp : inFix61 prev_id) (hn : inFix61 new_id)
    (hg : inFix61 goaway_id) (hns : inFix61 next_stream_id) :
    (os_net_h3_access_os_net_h3_goaway_step_ok_typed settings_seen prev_id new_id = true ->
      (settings_seen = 1 /\ 0 <= new_id /\ new_id <= 4503599627370495 /\
       (prev_id ≠ -1 -> new_id <= prev_id))) /\
    ((prev_id >= 0 /\ new_id > prev_id) ->
      os_net_h3_access_os_net_h3_goaway_ok_typed prev_id new_id = false) /\
    ((goaway_id >= 0 /\ next_stream_id >= goaway_id) ->
      os_net_h3_access_os_net_h3_goaway_admit_ok_typed goaway_id next_stream_id = false) := by
  have hstep :
      os_net_h3_access_os_net_h3_goaway_step_ok_typed settings_seen prev_id new_id = true ->
      (settings_seen = 1 /\ 0 <= new_id /\ new_id <= 4503599627370495 /\
       (prev_id ≠ -1 -> new_id <= prev_id)) := by
    intro h
    simp only [os_net_h3_access_os_net_h3_goaway_step_ok_typed,
               os_net_h3_access_os_net_h3_goaway_ok_typed,
               os_net_h3_access_h3_max_id_typed,
               aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hp, aFxWrap_of_inFix61 hn,
               wneg1, w0, w1, wmaxid, dite_false_true, dite_true_eq_true,
               decide_eq_true_eq] at h
    rcases h with ⟨hs1, hge, hle, _, hor⟩
    refine ⟨hs1, hge, hle, ?_⟩
    intro hnp
    rcases hor with hp1 | ⟨_, _, _, hmono⟩
    . exact absurd hp1 hnp
    . exact hmono
  have hinc :
      (prev_id >= 0 /\ new_id > prev_id) ->
      os_net_h3_access_os_net_h3_goaway_ok_typed prev_id new_id = false := by
    intro hlt
    apply Bool.eq_false_iff.mpr
    intro ht
    simp only [os_net_h3_access_os_net_h3_goaway_ok_typed, os_net_h3_access_h3_max_id_typed,
               aFxWrap_of_inFix61 hp, aFxWrap_of_inFix61 hn,
               wneg1, w0, wmaxid, dite_false_true, dite_true_eq_true,
               decide_eq_true_eq] at ht
    omega
  have hadm :
      (goaway_id >= 0 /\ next_stream_id >= goaway_id) ->
      os_net_h3_access_os_net_h3_goaway_admit_ok_typed goaway_id next_stream_id = false := by
    intro hge
    apply Bool.eq_false_iff.mpr
    intro ht
    simp only [os_net_h3_access_os_net_h3_goaway_admit_ok_typed, os_net_h3_access_h3_max_id_typed,
               aFxWrap_of_inFix61 hg, aFxWrap_of_inFix61 hns,
               wneg1, w0, wmaxid, dite_false_true, dite_true_eq_true,
               decide_eq_true_eq] at ht
    omega
  exact ⟨hstep, hinc, hadm⟩

-- ---------------------------------------------------------------------------
-- H3_6: K7 Dual-Retirement Credit Hold
-- ---------------------------------------------------------------------------

theorem H3_6_k7_dual_retirement_credit_hold
    (worker_done transport_done : Int) (hw : inFix61 worker_done) (ht : inFix61 transport_done) :
    (os_net_h3_access_os_net_h3_k7_credit_ok_typed worker_done transport_done = true <->
      (worker_done = 1 /\ transport_done = 1)) /\
    ((worker_done ≠ 1 \/ transport_done ≠ 1) ->
      os_net_h3_access_os_net_h3_k7_credit_ok_typed worker_done transport_done = false) := by
  have hiff :
      os_net_h3_access_os_net_h3_k7_credit_ok_typed worker_done transport_done = true <->
      (worker_done = 1 /\ transport_done = 1) := by
    simp only [os_net_h3_access_os_net_h3_k7_credit_ok_typed,
               aFxWrap_of_inFix61 hw, aFxWrap_of_inFix61 ht, w1,
               Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hiff, ?_⟩
  intro hbad
  apply Bool.eq_false_iff.mpr
  intro ht1
  have := hiff.mp ht1
  omega

end OsNetH3Safety
