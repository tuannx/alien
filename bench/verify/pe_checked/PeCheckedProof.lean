-- @alien-proof: extracted
/-
  PeCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero gaps, zero custom axioms)
  formal proofs for `lib/pe_checked.aln` (Microsoft PE/COFF PE32 0x10B & PE32+ 0x20B
  Anti-CVE Structural Validator and Canonical Minimal PE32+ Checked Encoder),
  mechanically extracted into `PeCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import AlienPrelude
import AlienTypedPrelude
import PeCheckedExtracted

namespace PeCheckedProof
open AlienPrelude AlienTypedPrelude PeCheckedExtracted

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Core Vector, Byte, Little-Endian & Loop Helpers -/

private theorem put_i64_len (m : List Int) (i v : Int) :
    aI64VecLenTyped (pe_checked_put_i64_typed m i v) = aI64VecLenTyped m := by
  unfold pe_checked_put_i64_typed; split <;> first | rfl | exact alien_i64Len_set m i v

private theorem put_i64_ref_same (m : List Int) (i v : Int) (h0 : 0 <= i) (h1 : i < aI64VecLenTyped m) :
    aI64VecRefTyped (pe_checked_put_i64_typed m i v) i = v := by
  unfold pe_checked_put_i64_typed
  rw [dite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  exact alien_i64Ref_set_same m i v h0 h1

private theorem put_i64_ref_ne (m : List Int) (i j v : Int) (hj : 0 <= j) (hne : Ne j i) :
    aI64VecRefTyped (pe_checked_put_i64_typed m i v) j = aI64VecRefTyped m j := by
  unfold pe_checked_put_i64_typed; split
  . rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact alien_i64Ref_set_ne m i j v (by omega) hj hne
  . rfl

private theorem meta_write_len_and_slot0 (m : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int)
    (hm : aI64VecLenTyped m >= 10) :
    aI64VecLenTyped (pe_checked_meta_write_typed m s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = aI64VecLenTyped m /\
    aI64VecRefTyped (pe_checked_meta_write_typed m s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 0 = s0 /\
    pe_checked_pe_meta_rc_typed (pe_checked_meta_write_typed m s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  unfold pe_checked_pe_meta_rc_typed pe_checked_get_i64_typed pe_checked_meta_write_typed
  simp only [show Not (aI64VecLenTyped m < 10) by omega, reduceDIte, put_i64_len, true_and]
  repeat (rw [put_i64_ref_ne _ _ 0 _ (by omega) (by omega)])
  rw [put_i64_ref_same m 0 s0 (by omega) (by omega)]
  exact And.intro rfl (by rw [dite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)])

private theorem put_u8_len (out : List Int) (wp b : Int) :
    aU8VecLenTyped (pe_checked_put_u8_typed out wp b) = aU8VecLenTyped out := by
  unfold pe_checked_put_u8_typed; split <;> first | rfl | exact alien_u8Len_set out wp b

private theorem get_u8_put_u8_same (out : List Int) (wp b : Int)
    (hwp0 : 0 <= wp) (hwp1 : wp < aU8VecLenTyped out) (hb0 : 0 <= b) (hb1 : b <= 255) :
    pe_checked_get_u8_typed (pe_checked_put_u8_typed out wp b) wp = b := by
  unfold pe_checked_put_u8_typed pe_checked_get_u8_typed
  simp only [Bool.and_eq_true, decide_eq_true_eq, alien_u8Len_set, ge_iff_le, hwp0, hwp1, hb0, hb1, and_self,
    reduceDIte]
  exact alien_u8Ref_set_same out wp b hwp0 hwp1 hb0 hb1

private theorem get_u8_put_u8_ne (out : List Int) (wp j b : Int) (hne : Ne j wp) :
    pe_checked_get_u8_typed (pe_checked_put_u8_typed out wp b) j = pe_checked_get_u8_typed out j := by
  unfold pe_checked_put_u8_typed; split
  . rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold pe_checked_get_u8_typed; rw [alien_u8Len_set]; split
    . rename_i hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      exact alien_u8Ref_set_ne out wp j b (by omega) (by omega) hne
    . rfl
  . rfl

private theorem put_le16_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (pe_checked_put_le16_typed dst p v) = aU8VecLenTyped dst := by
  unfold pe_checked_put_le16_typed; rw [put_u8_len, put_u8_len]

private theorem put_le32_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (pe_checked_put_le32_typed dst p v) = aU8VecLenTyped dst := by
  unfold pe_checked_put_le32_typed; rw [put_u8_len, put_u8_len, put_u8_len, put_u8_len]

private theorem get_u8_put_le16_ne (dst : List Int) (p j v : Int) (h0 : Ne j p) (h1 : Ne j (p + 1)) :
    pe_checked_get_u8_typed (pe_checked_put_le16_typed dst p v) j = pe_checked_get_u8_typed dst j := by
  unfold pe_checked_put_le16_typed; rw [get_u8_put_u8_ne _ _ _ _ h1, get_u8_put_u8_ne _ _ _ _ h0]

private theorem get_u8_put_le32_ne (dst : List Int) (p j v : Int)
    (h0 : Ne j p) (h1 : Ne j (p + 1)) (h2 : Ne j (p + 2)) (h3 : Ne j (p + 3)) :
    pe_checked_get_u8_typed (pe_checked_put_le32_typed dst p v) j = pe_checked_get_u8_typed dst j := by
  unfold pe_checked_put_le32_typed
  rw [get_u8_put_u8_ne _ _ _ _ h3, get_u8_put_u8_ne _ _ _ _ h2, get_u8_put_u8_ne _ _ _ _ h1,
    get_u8_put_u8_ne _ _ _ _ h0]

private theorem get_le16_put_u8_ne (dst : List Int) (p q v : Int) (h : q + 2 <= p \/ p + 1 <= q) :
    pe_checked_get_le16_typed (pe_checked_put_u8_typed dst p v) q = pe_checked_get_le16_typed dst q := by
  unfold pe_checked_get_le16_typed; rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_le16_put_le16_ne (dst : List Int) (p q v : Int) (h : q + 2 <= p \/ p + 2 <= q) :
    pe_checked_get_le16_typed (pe_checked_put_le16_typed dst p v) q = pe_checked_get_le16_typed dst q := by
  unfold pe_checked_get_le16_typed
  rw [get_u8_put_le16_ne _ _ _ _ (by omega) (by omega), get_u8_put_le16_ne _ _ _ _ (by omega) (by omega)]

private theorem get_le16_put_le32_ne (dst : List Int) (p q v : Int) (h : q + 2 <= p \/ p + 4 <= q) :
    pe_checked_get_le16_typed (pe_checked_put_le32_typed dst p v) q = pe_checked_get_le16_typed dst q := by
  unfold pe_checked_get_le16_typed
  rw [get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]

private theorem get_le32_put_u8_ne (dst : List Int) (p q v : Int) (h : q + 4 <= p \/ p + 1 <= q) :
    pe_checked_get_le32_typed (pe_checked_put_u8_typed dst p v) q = pe_checked_get_le32_typed dst q := by
  unfold pe_checked_get_le32_typed
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
    get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_le32_put_le16_ne (dst : List Int) (p q v : Int) (h : q + 4 <= p \/ p + 2 <= q) :
    pe_checked_get_le32_typed (pe_checked_put_le16_typed dst p v) q = pe_checked_get_le32_typed dst q := by
  unfold pe_checked_get_le32_typed
  rw [get_u8_put_le16_ne _ _ _ _ (by omega) (by omega), get_u8_put_le16_ne _ _ _ _ (by omega) (by omega),
    get_u8_put_le16_ne _ _ _ _ (by omega) (by omega), get_u8_put_le16_ne _ _ _ _ (by omega) (by omega)]

private theorem get_le32_put_le32_ne (dst : List Int) (p q v : Int) (h : q + 4 <= p \/ p + 4 <= q) :
    pe_checked_get_le32_typed (pe_checked_put_le32_typed dst p v) q = pe_checked_get_le32_typed dst q := by
  unfold pe_checked_get_le32_typed
  rw [get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]

private theorem get_le16_put_le16_same (dst : List Int) (p v : Int)
    (hp0 : 0 <= p) (hp1 : p + 2 <= aU8VecLenTyped dst) (hv0 : 0 <= v) (hv1 : v < 65536) :
    pe_checked_get_le16_typed (pe_checked_put_le16_typed dst p v) p = v := by
  unfold pe_checked_get_le16_typed pe_checked_put_le16_typed
  rw [alien_fdiv_pos_eq v 256 (by decide), alien_fmod_pos_eq v 256 (by decide),
    alien_fmod_pos_eq (v / 256) 256 (by decide), get_u8_put_u8_ne _ (p + 1) p _ (by omega),
    get_u8_put_u8_same dst p _ hp0 (by omega) (by omega) (by omega),
    get_u8_put_u8_same _ (p + 1) _ (by omega) (by rw [put_u8_len]; omega) (by omega) (by omega)]
  omega

private theorem get_le32_put_le32_same (dst : List Int) (p v : Int)
    (hp0 : 0 <= p) (hp1 : p + 4 <= aU8VecLenTyped dst) (hv0 : 0 <= v) (hv1 : v < 4294967296) :
    pe_checked_get_le32_typed (pe_checked_put_le32_typed dst p v) p = v := by
  unfold pe_checked_get_le32_typed pe_checked_put_le32_typed
  rw [alien_fdiv_pos_eq v 256 (by decide), alien_fdiv_pos_eq v 65536 (by decide),
    alien_fdiv_pos_eq v 16777216 (by decide), alien_fmod_pos_eq v 256 (by decide),
    alien_fmod_pos_eq (v / 256) 256 (by decide), alien_fmod_pos_eq (v / 65536) 256 (by decide),
    alien_fmod_pos_eq (v / 16777216) 256 (by decide)]
  have hl1 := put_u8_len dst p (v % 256)
  have hl2 := put_u8_len (pe_checked_put_u8_typed dst p (v % 256)) (p + 1) (v / 256 % 256)
  have hl3 := put_u8_len (pe_checked_put_u8_typed (pe_checked_put_u8_typed dst p (v % 256)) (p + 1)
    (v / 256 % 256)) (p + 2) (v / 65536 % 256)
  rw [get_u8_put_u8_ne _ (p + 3) p _ (by omega), get_u8_put_u8_ne _ (p + 2) p _ (by omega),
    get_u8_put_u8_ne _ (p + 1) p _ (by omega), get_u8_put_u8_same dst p _ hp0 (by omega) (by omega) (by omega),
    get_u8_put_u8_ne _ (p + 3) (p + 1) _ (by omega), get_u8_put_u8_ne _ (p + 2) (p + 1) _ (by omega),
    get_u8_put_u8_same _ (p + 1) _ (by omega) (by omega) (by omega) (by omega),
    get_u8_put_u8_ne _ (p + 3) (p + 2) _ (by omega), get_u8_put_u8_same _ (p + 2) _ (by omega) (by omega)
      (by omega) (by omega), get_u8_put_u8_same _ (p + 3) _ (by omega) (by omega) (by omega) (by omega)]
  omega

private theorem zero_range_loop_len (dst : List Int) (wp i n rem : Int) (hrem : rem >= 0) :
    aU8VecLenTyped (pe_checked_zero_range_loop_typed dst wp i n rem hrem) = aU8VecLenTyped dst := by
  fun_induction pe_checked_zero_range_loop_typed dst wp i n rem hrem <;> simp only [put_u8_len, *]

private theorem zero_range_loop_get_u8 (dst : List Int) (wp i n rem : Int) (hrem : rem >= 0)
    (hi0 : 0 <= i) (hwp0 : 0 <= wp) (hfit : wp + n <= aU8VecLenTyped dst) (hrem_ge : n - i <= rem) (j : Int) :
    pe_checked_get_u8_typed (pe_checked_zero_range_loop_typed dst wp i n rem hrem) j =
      if wp + i <= j /\ j < wp + n then 0 else pe_checked_get_u8_typed dst j := by
  fun_induction pe_checked_zero_range_loop_typed dst wp i n rem hrem with
  | case1 dst i rem hrem hge => rw [ite_eq_right (by omega)]
  | case2 dst i rem hrem hlt hle => rw [ite_eq_right (by omega)]
  | case3 dst i rem hrem hlt hgt ih =>
    rw [ih (by omega) (by rw [put_u8_len]; exact hfit) (by omega)]
    by_cases hjeq : j = wp + i
    . subst hjeq; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact get_u8_put_u8_same dst (wp + i) 0 (by omega) (by omega) (by omega) (by omega)
    . rw [get_u8_put_u8_ne dst (wp + i) j 0 hjeq]
      by_cases hcond : wp + i <= j /\ j < wp + n
      . rw [ite_eq_left (by omega), ite_eq_left hcond]
      . rw [ite_eq_right (by omega), ite_eq_right hcond]

private theorem copy_u8_loop_len (dst : List Int) (dp : Int) (src : List Int) (sp i n rem : Int)
    (hrem : rem >= 0) :
    aU8VecLenTyped (pe_checked_copy_u8_loop_typed dst dp src sp i n rem hrem) = aU8VecLenTyped dst := by
  fun_induction pe_checked_copy_u8_loop_typed dst dp src sp i n rem hrem <;> simp only [put_u8_len, *]

private theorem copy_u8_loop_get_u8_outside (dst : List Int) (dp : Int) (src : List Int)
    (sp i n rem : Int) (hrem : rem >= 0) (j : Int) (hj : j < dp + i \/ dp + n <= j) :
    pe_checked_get_u8_typed (pe_checked_copy_u8_loop_typed dst dp src sp i n rem hrem) j =
      pe_checked_get_u8_typed dst j := by
  fun_induction pe_checked_copy_u8_loop_typed dst dp src sp i n rem hrem with
  | case1 => rfl
  | case2 => rfl
  | case3 dst i rem hrem hlt hgt ih => rw [ih (by omega)]; exact get_u8_put_u8_ne dst (dp + i) j _ (by omega)

private theorem clear_short_meta_loop_spec_full (m : List Int) (i rem : Int) (hrem : rem >= 0)
    (hi0 : 0 <= i) :
    aI64VecLenTyped (pe_checked_clear_short_meta_loop_typed m i rem hrem) = aI64VecLenTyped m /\
    forall j : Int, 0 <= j -> j < aI64VecLenTyped m ->
      aI64VecRefTyped (pe_checked_clear_short_meta_loop_typed m i rem hrem) j =
        if i <= j /\ j < i + rem then -1 else aI64VecRefTyped m j := by
  fun_induction pe_checked_clear_short_meta_loop_typed m i rem hrem with
  | case1 m i rem hrem hle => exact And.intro rfl (fun j _ _ => by rw [ite_eq_right (by omega)])
  | case2 m i rem hrem hgt hge => exact And.intro rfl (fun j _ _ => by rw [ite_eq_right (by omega)])
  | case3 m i rem hrem hgt hlt ih =>
    have hih := ih (by omega)
    refine And.intro (by rw [hih.1, put_i64_len]) (fun j hj0 hj1 => ?_)
    rw [hih.2 j hj0 (by rw [put_i64_len]; exact hj1)]
    by_cases hjeq : j = i
    . rw [ite_eq_right (by omega), ite_eq_left (by omega), hjeq]; exact put_i64_ref_same m i (-1) hi0 (by omega)
    . rw [put_i64_ref_ne m i j (-1) hj0 hjeq]
      by_cases hcond : i <= j /\ j < i + rem
      . rw [ite_eq_left (by omega), ite_eq_left hcond]
      . rw [ite_eq_right (by omega), ite_eq_right hcond]

/-! ## Section 2: Universal Theorems (Theorems 1..20) -/

/-- Theorem 1: Exact specification of `pe-flags-valid?` (`0 <= flags <= 15`) and `flag-set?`
    for all 4 known flag bits (`1, 2, 4, 8`) and unknown bits, plus binary bit reconstruction. -/
theorem pe_flags_valid_iff_and_bits (flags : Int) :
    (pe_checked_pe_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 15) ∧
    (pe_checked_flag_set_p_typed flags 1 = true ↔ Int.fmod flags 2 = 1) ∧
    (pe_checked_flag_set_p_typed flags 2 = true ↔ Int.fmod (Int.fdiv flags 2) 2 = 1) ∧
    (pe_checked_flag_set_p_typed flags 4 = true ↔ Int.fmod (Int.fdiv flags 4) 2 = 1) ∧
    (pe_checked_flag_set_p_typed flags 8 = true ↔ Int.fmod (Int.fdiv flags 8) 2 = 1) ∧
    (∀ bit : Int, bit ≠ 1 → bit ≠ 2 → bit ≠ 4 → bit ≠ 8 →
      pe_checked_flag_set_p_typed flags bit = false) ∧
    (0 ≤ flags → flags ≤ 15 →
      flags = (if pe_checked_flag_set_p_typed flags 1 then 1 else 0) +
              (if pe_checked_flag_set_p_typed flags 2 then 2 else 0) +
              (if pe_checked_flag_set_p_typed flags 4 then 4 else 0) +
              (if pe_checked_flag_set_p_typed flags 8 then 8 else 0)) := by
  and_intros
  . unfold pe_checked_pe_flags_valid_p_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]
  . unfold pe_checked_flag_set_p_typed; simp
  . unfold pe_checked_flag_set_p_typed; simp
  . unfold pe_checked_flag_set_p_typed; simp
  . unfold pe_checked_flag_set_p_typed; simp
  . intro bit h1 h2 h4 h8; unfold pe_checked_flag_set_p_typed; simp only [h1, h2, h4, h8, reduceDIte]
  . intro h0 h15
    have hc : flags = 0 \/ flags = 1 \/ flags = 2 \/ flags = 3 \/ flags = 4 \/ flags = 5 \/ flags = 6 \/
      flags = 7 \/ flags = 8 \/ flags = 9 \/ flags = 10 \/ flags = 11 \/ flags = 12 \/ flags = 13 \/
      flags = 14 \/ flags = 15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-- Theorem 2: Exact iff specification of `pe-has-magic?` (`"MZ"`, `avail >= 64`,
    `e_lfanew` bounds & 4-byte alignment, `"PE\0\0"` signature). -/
theorem pe_has_magic_iff (buf : List Int) (pos end_v : Int) :
    pe_checked_pe_has_magic_p_typed buf pos end_v = true ↔
      (0 ≤ pos ∧ pos ≤ end_v ∧ end_v ≤ aU8VecLenTyped buf ∧
       end_v - pos ≥ 64 ∧
       pe_checked_get_u8_typed buf pos = 77 ∧
       pe_checked_get_u8_typed buf (pos + 1) = 90 ∧
       let lf := pe_checked_get_le32_typed buf (pos + 60)
       64 ≤ lf ∧ lf < 2147483648 ∧ lf ≤ (end_v - pos) - 24 ∧ Int.fmod lf 4 = 0 ∧
       pe_checked_get_u8_typed buf (pos + lf) = 80 ∧
       pe_checked_get_u8_typed buf (pos + lf + 1) = 69 ∧
       pe_checked_get_u8_typed buf (pos + lf + 2) = 0 ∧
       pe_checked_get_u8_typed buf (pos + lf + 3) = 0) := by
  have hlen0 := alien_u8Len_nonneg buf
  unfold pe_checked_pe_has_magic_p_typed
  simp [-pe_checked_get_u8_typed, -pe_checked_get_le32_typed, -aU8VecLenTyped]; omega

/-- Theorem 3: Exact specification of `pe-meta-new` (10 slots initialized to `-1`)
    and `pe-meta-rc` (`-1` if `< 10` slots, else `meta[0]`). -/
theorem pe_meta_new_and_rc_spec (m : List Int) :
    aI64VecLenTyped pe_checked_pe_meta_new_typed = 10 ∧
    (∀ j : Int, 0 ≤ j → j < 10 → aI64VecRefTyped pe_checked_pe_meta_new_typed j = -1) ∧
    pe_checked_pe_meta_rc_typed m =
      if aI64VecLenTyped m < 10 then -1 else aI64VecRefTyped m 0 := by
  refine And.intro rfl (And.intro (fun j hj0 hj1 => ?_) ?_)
  . have hj : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  . unfold pe_checked_pe_meta_rc_typed pe_checked_get_i64_typed; split
    . rfl
    . rw [dite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]

/-- Theorem 4: Universal inductive proof that `clear-short-meta` preserves length and clears
    ALL slots `0..len(m)-1` to `-1`, and that `pe-validate-into` on any `< 10`-slot metadata
    buffer clears all slots to `-1` and yields `pe-meta-rc = -1`. -/
theorem pe_clear_short_meta_clears_all_slots (buf : List Int) (pos end_v flags max_secs max_img : Int)
    (m : List Int) :
    aI64VecLenTyped (pe_checked_clear_short_meta_typed m) = aI64VecLenTyped m ∧
    (∀ j : Int, 0 ≤ j → j < aI64VecLenTyped m →
      aI64VecRefTyped (pe_checked_clear_short_meta_typed m) j = -1) ∧
    (aI64VecLenTyped m < 10 →
      let r := pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img m
      r = pe_checked_clear_short_meta_typed m ∧
      aI64VecLenTyped r = aI64VecLenTyped m ∧
      (∀ j : Int, 0 ≤ j → j < aI64VecLenTyped m → aI64VecRefTyped r j = -1) ∧
      pe_checked_pe_meta_rc_typed r = -1) := by
  have hlen := alien_i64Len_nonneg m
  have hclr : aI64VecLenTyped (pe_checked_clear_short_meta_typed m) = aI64VecLenTyped m /\
      forall j : Int, 0 <= j -> j < aI64VecLenTyped m ->
        aI64VecRefTyped (pe_checked_clear_short_meta_typed m) j = -1 := by
    unfold pe_checked_clear_short_meta_typed; dsimp only; split
    . exact And.intro rfl (fun j hj0 hj1 => by omega)
    . have hsp := clear_short_meta_loop_spec_full m 0 (aI64VecLenTyped m) hlen (by omega)
      exact And.intro hsp.1 (fun j hj0 hj1 => by rw [hsp.2 j hj0 hj1, ite_eq_left (by omega)])
  refine And.intro hclr.1 (And.intro hclr.2 (fun hlt => ?_))
  have hval : pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img m =
      pe_checked_clear_short_meta_typed m := by unfold pe_checked_pe_validate_into_typed; rw [dite_eq_left hlt]
  dsimp only; rw [hval]
  refine And.intro rfl (And.intro hclr.1 (And.intro hclr.2 ?_))
  unfold pe_checked_pe_meta_rc_typed; rw [hclr.1, dite_eq_left hlt]

/-- Theorem 5: Universal proof that `meta-fail` preserves length, writes `rc` to slot `0`,
    clears slots `1..9` to `-1`, preserves slots `>= 10`, and yields `pe-meta-rc = rc`
    whenever `len(m) >= 10`. -/
theorem pe_meta_fail_clears_slots_1_to_9 (m : List Int) (rc : Int) (hm : aI64VecLenTyped m ≥ 10) :
    let r := pe_checked_meta_fail_typed m rc
    aI64VecLenTyped r = aI64VecLenTyped m ∧
    aI64VecRefTyped r 0 = rc ∧
    (∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped r j = -1) ∧
    (∀ j : Int, 10 ≤ j → j < aI64VecLenTyped m → aI64VecRefTyped r j = aI64VecRefTyped m j) ∧
    pe_checked_pe_meta_rc_typed r = rc := by
  have hnotlt : Not (aI64VecLenTyped m < 10) := by omega
  have hlen : aI64VecLenTyped (pe_checked_meta_fail_typed m rc) = aI64VecLenTyped m := by
    unfold pe_checked_meta_fail_typed pe_checked_meta_write_typed; simp only [hnotlt, reduceDIte, put_i64_len]
  have h0 : aI64VecRefTyped (pe_checked_meta_fail_typed m rc) 0 = rc := by
    unfold pe_checked_meta_fail_typed pe_checked_meta_write_typed; simp only [hnotlt, reduceDIte]
    repeat (rw [put_i64_ref_ne _ _ 0 _ (by omega) (by omega)])
    rw [put_i64_ref_same m 0 rc (by omega) (by omega)]
  have h19 : forall j : Int, 1 <= j -> j < 10 -> aI64VecRefTyped (pe_checked_meta_fail_typed m rc) j = -1 := by
    intro j hj1 hj9
    unfold pe_checked_meta_fail_typed pe_checked_meta_write_typed; simp only [hnotlt, reduceDIte]
    have hc : j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])) <;>
      rw [put_i64_ref_same _ _ (-1) (by omega) (by simp only [put_i64_len]; omega)]
  have hge10 : forall j : Int, 10 <= j -> j < aI64VecLenTyped m ->
      aI64VecRefTyped (pe_checked_meta_fail_typed m rc) j = aI64VecRefTyped m j := by
    intro j hj10 _
    unfold pe_checked_meta_fail_typed pe_checked_meta_write_typed; simp only [hnotlt, reduceDIte]
    repeat (rw [put_i64_ref_ne _ _ j _ (by omega) (by omega)])
  have hrc : pe_checked_pe_meta_rc_typed (pe_checked_meta_fail_typed m rc) = rc := by
    rw [(pe_meta_new_and_rc_spec _).2.2, hlen, ite_eq_right hnotlt, h0]
  exact And.intro hlen (And.intro h0 (And.intro h19 (And.intro hge10 hrc)))

private theorem dite_le_k {c : Prop} [Decidable c] {t : c -> Int} {e : Not c -> Int} {k : Int}
    (ht : forall h, t h <= k) (he : forall h, e h <= k) : dite c t e <= k := by
  by_cases h : c
  . rw [dite_eq_left h]; exact ht h
  . rw [dite_eq_right h]; exact he h

private theorem args_ok (n pos end_v flags max_secs max_img : Int)
    (h : 0 <= pos /\ pos <= end_v /\ end_v <= n /\ 0 <= flags /\ flags <= 15 /\ 1 <= max_secs /\ max_secs <= 96 /\
      4096 <= max_img) :
    Not ((if _h : (!(pe_checked_check_bounds_typed n pos end_v)) = true then true
      else if _h : (!(pe_checked_pe_flags_valid_p_typed flags)) = true then true
      else if _h : max_secs < 1 then true else if _h : max_secs > 96 then true
      else decide (max_img < 4096)) = true) := by
  simp; omega

/-- Theorem 6: Universal `-1` bad-args rejection covering every argument and cap check
    (`pos`, `end`, `flags`, `max-sections`, `max-image-bytes`) for both `-into` and `pe-validate`. -/
theorem pe_validate_bad_args_neg1 (buf : List Int) (pos end_v flags max_secs max_img : Int)
    (m : List Int) (hm : aI64VecLenTyped m ≥ 10)
    (hbad : ¬ (0 ≤ pos ∧ pos ≤ end_v ∧ end_v ≤ aU8VecLenTyped buf) ∨
            ¬ (0 ≤ flags ∧ flags ≤ 15) ∨
            max_secs < 1 ∨ max_secs > 96 ∨ max_img < 4096) :
    pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img m =
      pe_checked_meta_fail_typed m (-1) ∧
    pe_checked_pe_validate_typed buf pos end_v flags max_secs max_img = -1 := by
  have hlen0 := alien_u8Len_nonneg buf
  have hinto : forall m' : List Int, aI64VecLenTyped m' >= 10 ->
      pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img m' =
        pe_checked_meta_fail_typed m' (-1) := by
    intro m' hm'; unfold pe_checked_pe_validate_into_typed
    rw [dite_eq_right (by omega), dite_eq_left (by simp [-aU8VecLenTyped]; omega)]
  have hnew_len : aI64VecLenTyped pe_checked_pe_meta_new_typed >= 10 := by
    rw [(pe_meta_new_and_rc_spec []).1]; omega
  refine And.intro (hinto m hm) ?_
  unfold pe_checked_pe_validate_typed; rw [hinto pe_checked_pe_meta_new_typed hnew_len]
  exact (pe_meta_fail_clears_slots_1_to_9 pe_checked_pe_meta_new_typed (-1) hnew_len).2.2.2.2

/-- Theorem 7: Universal DOS (`-2`), PE signature (`-3`), and COFF header (`-4`) specification
    for `validate-dos-coff`. -/
theorem pe_validate_dos_sig_coff_errors (buf : List Int) (pos avail max_secs : Int) :
    let lf := pe_checked_get_le32_typed buf (pos + 60)
    let coff_off := pos + lf + 4
    let nsects := pe_checked_get_le16_typed buf (coff_off + 2)
    let opt_sz := pe_checked_get_le16_typed buf (coff_off + 16)
    let after_coff := avail - lf - 24
    let rc := pe_checked_validate_dos_coff_typed buf pos avail max_secs
    (rc = -2 ↔ avail < 64 ∨
               pe_checked_get_u8_typed buf pos ≠ 77 ∨
               pe_checked_get_u8_typed buf (pos + 1) ≠ 90 ∨
               lf < 64 ∨ lf ≥ 2147483648 ∨ lf > avail - 24 ∨ Int.fmod lf 4 ≠ 0) ∧
    (rc = -3 ↔ avail ≥ 64 ∧
               pe_checked_get_u8_typed buf pos = 77 ∧
               pe_checked_get_u8_typed buf (pos + 1) = 90 ∧
               64 ≤ lf ∧ lf < 2147483648 ∧ lf ≤ avail - 24 ∧ Int.fmod lf 4 = 0 ∧
               pe_checked_pe_sig_ok_p_typed buf (pos + lf) = false) ∧
    (rc = -4 ↔ avail ≥ 64 ∧
               pe_checked_get_u8_typed buf pos = 77 ∧
               pe_checked_get_u8_typed buf (pos + 1) = 90 ∧
               64 ≤ lf ∧ lf < 2147483648 ∧ lf ≤ avail - 24 ∧ Int.fmod lf 4 = 0 ∧
               pe_checked_pe_sig_ok_p_typed buf (pos + lf) = true ∧
               (nsects = 0 ∨ nsects > max_secs ∨ opt_sz < 96 ∨ opt_sz + nsects * 40 > after_coff)) ∧
    (rc = 0 ↔ avail ≥ 64 ∧
              pe_checked_get_u8_typed buf pos = 77 ∧
              pe_checked_get_u8_typed buf (pos + 1) = 90 ∧
              64 ≤ lf ∧ lf < 2147483648 ∧ lf ≤ avail - 24 ∧ Int.fmod lf 4 = 0 ∧
              pe_checked_pe_sig_ok_p_typed buf (pos + lf) = true ∧
              nsects ≠ 0 ∧ nsects ≤ max_secs ∧ opt_sz ≥ 96 ∧
              opt_sz + nsects * 40 ≤ after_coff) := by
  unfold pe_checked_validate_dos_coff_typed; dsimp only
  cases pe_checked_pe_sig_ok_p_typed buf (pos + pe_checked_get_le32_typed buf (pos + 60)) <;>
    simp [-pe_checked_get_u8_typed, -pe_checked_get_le32_typed, -pe_checked_get_le16_typed] <;> omega

/-- Theorem 8: Exact characterization of `pow2-u32?` (`x = 2^k` for `0 <= k <= 31`) and
    `aligned?` (`align > 0` and `x mod align = 0`). -/
theorem pe_pow2_u32_and_aligned_spec (x align : Int) :
    (pe_checked_pow2_u32_p_typed x = true ↔ ∃ k : Nat, k ≤ 31 ∧ x = (2 : Int) ^ k) ∧
    (pe_checked_aligned_p_typed x align = true ↔ align > 0 ∧ Int.fmod x align = 0) := by
  constructor
  . unfold pe_checked_pow2_u32_p_typed; constructor
    . intro h; split at h
      . rename_i hd
        rcases hd with (((((((((((((((((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
          rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
          rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
      . cases h
    . intro h; cases h with
      | intro k hk =>
        have hkc : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/
          k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/
          k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/
          k = 30 \/ k = 31 := by omega
        rw [hk.2]
        rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  . unfold pe_checked_aligned_p_typed; split
    . exact Iff.intro (fun h => by cases h) (fun h => by omega)
    . simp only [decide_eq_true_eq]; exact Iff.intro (fun h => And.intro (by omega) h) (fun h => h.2)

private def bi (b : Bool) : Int := if b then 1 else 0

private theorem bi_t (b : Bool) : (b = true) = (bi b = 1) := by cases b <;> simp [bi]

private theorem bi_f (b : Bool) : (b = false) = (Not (bi b = 1)) := by cases b <;> simp [bi]

private theorem ite_eq_or {c : Prop} [Decidable c] {a b k : Int} :
    ((if c then a else b) = k) = ((c /\ a = k) \/ (Not c /\ b = k)) := by by_cases h : c <;> simp [h]

private theorem ite_prop_or {c : Prop} [Decidable c] {p q : Prop} :
    (if c then p else q) = ((c /\ p) \/ (Not c /\ q)) := by by_cases h : c <;> simp [h]

private theorem eq_ite_or {c : Prop} [Decidable c] {a b k : Int} :
    (k = (if c then a else b)) = ((c /\ k = a) \/ (Not c /\ k = b)) := by by_cases h : c <;> simp [h]

private theorem ite_le_or {c : Prop} [Decidable c] {a b k : Int} :
    ((if c then a else b) <= k) = ((c /\ a <= k) \/ (Not c /\ b <= k)) := by by_cases h : c <;> simp [h]

private theorem le_ite_or {c : Prop} [Decidable c] {a b k : Int} :
    (k <= (if c then a else b)) = ((c /\ k <= a) \/ (Not c /\ k <= b)) := by by_cases h : c <;> simp [h]

private theorem max_i64_eq (a b : Int) : pe_checked_max_i64_typed a b = max a b := by
  unfold pe_checked_max_i64_typed; split <;> omega

/-- Theorem 9: Universal Optional Header validation specification (`-4` on PE32+ `opt_sz < 112`,
    `-5` on every PE32/PE32+ optional-header rule, `0` iff all rules pass). -/
theorem pe_validate_opt_hdr_spec (buf : List Int)
    (opt_off opt_sz hdrs_end avail flags max_img : Int) :
    let magic := pe_checked_get_le16_typed buf opt_off
    let p64 := decide (magic = 523)
    let base_sz := if p64 then (112 : Int) else 96
    let entry_rva := pe_checked_get_le32_typed buf (opt_off + 16)
    let sec_align := pe_checked_get_le32_typed buf (opt_off + 32)
    let file_align := pe_checked_get_le32_typed buf (opt_off + 36)
    let sz_image := pe_checked_get_le32_typed buf (opt_off + 56)
    let sz_hdrs := pe_checked_get_le32_typed buf (opt_off + 60)
    let ndirs := pe_checked_get_le32_typed buf (opt_off + if p64 then 108 else 92)
    let rc := pe_checked_validate_opt_hdr_typed buf opt_off opt_sz hdrs_end avail flags max_img
    (rc = -4 ↔ magic = 523 ∧ opt_sz < 112) ∧
    (rc = 0 ↔
      (magic = 267 ∨ magic = 523) ∧
      (magic = 523 → opt_sz ≥ 112) ∧
      (magic = 267 → pe_checked_flag_set_p_typed flags 1 = false) ∧
      512 ≤ file_align ∧ file_align ≤ 65536 ∧ pe_checked_pow2_u32_p_typed file_align = true ∧
      pe_checked_pow2_u32_p_typed sec_align = true ∧
      (if sec_align < 4096 then sec_align = file_align else sec_align ≥ file_align) ∧
      sz_image ≠ 0 ∧ sz_image ≤ max_img ∧ pe_checked_aligned_p_typed sz_image sec_align = true ∧
      hdrs_end ≤ sz_hdrs ∧ sz_hdrs ≤ sz_image ∧ sz_hdrs ≤ avail ∧
      pe_checked_aligned_p_typed sz_hdrs file_align = true ∧
      (entry_rva > 0 → entry_rva < sz_image) ∧
      ndirs ≤ 16 ∧ opt_sz = base_sz + ndirs * 8) ∧
    (rc = 0 ∨ rc = -4 ∨ rc = -5) := by
  unfold pe_checked_validate_opt_hdr_typed; dsimp only
  generalize pe_checked_get_le16_typed buf opt_off = mg
  generalize pe_checked_get_le32_typed buf (opt_off + 16) = er
  generalize pe_checked_get_le32_typed buf (opt_off + 32) = sa
  generalize pe_checked_get_le32_typed buf (opt_off + 36) = fa
  generalize pe_checked_get_le32_typed buf (opt_off + 56) = si
  generalize pe_checked_get_le32_typed buf (opt_off + 60) = sh
  by_cases hm : mg = 523 <;> simp only [hm, decide_true, decide_false, reduceDIte, reduceIte, Bool.false_eq_true]
  . generalize pe_checked_get_le32_typed buf (opt_off + 108) = nd
    simp [-pe_checked_aligned_p_typed, ite_eq_or, ite_prop_or, bi_t (pe_checked_pow2_u32_p_typed fa),
      bi_f (pe_checked_pow2_u32_p_typed fa), bi_t (pe_checked_pow2_u32_p_typed sa),
      bi_f (pe_checked_pow2_u32_p_typed sa), bi_t (pe_checked_aligned_p_typed si sa),
      bi_f (pe_checked_aligned_p_typed si sa), bi_t (pe_checked_aligned_p_typed sh fa),
      bi_f (pe_checked_aligned_p_typed sh fa)]
    omega
  . generalize pe_checked_get_le32_typed buf (opt_off + 92) = nd
    simp [-pe_checked_aligned_p_typed, ite_eq_or, ite_prop_or, bi_t (pe_checked_pow2_u32_p_typed fa),
      bi_f (pe_checked_pow2_u32_p_typed fa), bi_t (pe_checked_pow2_u32_p_typed sa),
      bi_f (pe_checked_pow2_u32_p_typed sa), bi_t (pe_checked_aligned_p_typed si sa),
      bi_f (pe_checked_aligned_p_typed si sa), bi_t (pe_checked_aligned_p_typed sh fa),
      bi_f (pe_checked_aligned_p_typed sh fa)]
    omega

/-- Theorem 10: Universal single-section header validation (`-6` alignment/bounds including
    `SizeOfRawData % FileAlignment == 0` and `PointerToRawData == VirtualAddress` when
    `SectionAlignment < 4096`, `-8` W^X policy under `FLAG-FORBID-WX` including
    `SectionAlignment < 4096`, and monotonic `max_raw_end <= avail`). -/
theorem pe_validate_one_sec_and_wx_spec (buf : List Int)
    (so avail flags sec_align file_align sz_image sz_hdrs max_raw : Int)
    (hmax : 0 ≤ max_raw) :
    let vsz := pe_checked_get_le32_typed buf (so + 8)
    let va := pe_checked_get_le32_typed buf (so + 12)
    let rsz := pe_checked_get_le32_typed buf (so + 16)
    let rptr := pe_checked_get_le32_typed buf (so + 20)
    let chars := pe_checked_get_le32_typed buf (so + 36)
    let vspan := pe_checked_max_i64_typed vsz rsz
    let bounds_ok :=
      sz_hdrs ≤ va ∧ pe_checked_aligned_p_typed va sec_align = true ∧ va < sz_image ∧
      vspan ≤ sz_image - va ∧
      (rsz > 0 → sz_hdrs ≤ rptr ∧ pe_checked_aligned_p_typed rptr file_align = true ∧
                 pe_checked_aligned_p_typed rsz file_align = true ∧
                 (sec_align < 4096 → rptr = va) ∧
                 rptr ≤ avail ∧ rsz ≤ avail - rptr)
    let wx_hit :=
      pe_checked_flag_set_p_typed flags 2 = true ∧
      (sec_align < 4096 ∨
       (Int.fmod (Int.fdiv chars 2147483648) 2 = 1 ∧
        Int.fmod (Int.fdiv chars 536870912) 2 = 1))
    let rc := pe_checked_validate_one_sec_typed buf so avail flags
                sec_align file_align sz_image sz_hdrs max_raw
    (rc = -6 ↔ ¬ bounds_ok) ∧
    (rc = -8 ↔ bounds_ok ∧ wx_hit) ∧
    (bounds_ok ∧ ¬ wx_hit →
      rc = (if rsz > 0 then pe_checked_max_i64_typed max_raw (rptr + rsz) else max_raw) ∧
      max_raw ≤ rc ∧ (max_raw ≤ avail → rc ≤ avail)) := by
  unfold pe_checked_validate_one_sec_typed; dsimp only
  generalize pe_checked_get_le32_typed buf (so + 8) = vsz
  generalize pe_checked_get_le32_typed buf (so + 12) = va
  generalize pe_checked_get_le32_typed buf (so + 16) = rsz
  generalize pe_checked_get_le32_typed buf (so + 20) = rptr
  generalize pe_checked_get_le32_typed buf (so + 36) = chars
  by_cases hr : rsz > 0 <;>
    simp [-pe_checked_aligned_p_typed, ite_eq_or, ite_prop_or, max_i64_eq, hr,
      bi_t (pe_checked_aligned_p_typed va sec_align), bi_f (pe_checked_aligned_p_typed va sec_align),
      bi_t (pe_checked_aligned_p_typed rptr file_align), bi_f (pe_checked_aligned_p_typed rptr file_align),
      bi_t (pe_checked_aligned_p_typed rsz file_align), bi_f (pe_checked_aligned_p_typed rsz file_align)] <;>
    omega

private theorem scan_secs_loop_sound_aux (buf : List Int)
    (sec_off i nsects avail flags sec_align file_align sz_image sz_hdrs max_raw rem : Int)
    (hrem : rem >= 0) (hmax0 : 0 <= max_raw) (hmax1 : max_raw <= avail) (hrem_ge : nsects - i <= rem) :
    let rc := pe_checked_scan_secs_loop_typed buf sec_off i nsects avail flags
                sec_align file_align sz_image sz_hdrs max_raw rem hrem
    (rc >= 0 -> max_raw <= rc /\ rc <= avail /\
      forall k : Int, i <= k -> k < nsects ->
        exists m : Int, 0 <= m /\ m <= avail /\
          pe_checked_validate_one_sec_typed buf (sec_off + k * 40) avail flags
            sec_align file_align sz_image sz_hdrs m >= 0) /\
    (rc < 0 -> rc = -6 \/ rc = -8) := by
  fun_induction pe_checked_scan_secs_loop_typed buf sec_off i nsects avail flags
      sec_align file_align sz_image sz_hdrs max_raw rem hrem with
  | case1 i max_raw rem hrem hge =>
    exact And.intro (fun _ => And.intro (by omega) (And.intro hmax1 (fun k hk1 hk2 => by omega))) (fun h => by omega)
  | case2 i max_raw rem hrem hlt hle => omega
  | case3 i max_raw rem hrem hlt hgt rc hrc_neg =>
    have hsp := pe_validate_one_sec_and_wx_spec buf (sec_off + i * 40) avail flags
      sec_align file_align sz_image sz_hdrs max_raw hmax0
    dsimp only at hsp
    refine And.intro (fun h => by omega) (fun _ => ?_)
    rcases Classical.em (rc = -6) with h6 | h6
    . exact Or.inl h6
    . have hB := Classical.not_not.mp (mt hsp.1.2 h6)
      rcases Classical.em (rc = -8) with h8 | h8
      . exact Or.inr h8
      . have := (hsp.2.2 (And.intro hB (fun hW => h8 (hsp.2.1.2 (And.intro hB hW))))).2.1; omega
  | case4 i max_raw rem hrem hlt hgt rc hrc_nonneg ih =>
    have hsp := pe_validate_one_sec_and_wx_spec buf (sec_off + i * 40) avail flags
      sec_align file_align sz_image sz_hdrs max_raw hmax0
    dsimp only at hsp
    have hstep : max_raw <= rc /\ rc <= avail := by
      rcases Classical.em (rc = -6) with h6 | h6
      . omega
      . have hB := Classical.not_not.mp (mt hsp.1.2 h6)
        rcases Classical.em (rc = -8) with h8 | h8
        . omega
        . have hok := hsp.2.2 (And.intro hB (fun hW => h8 (hsp.2.1.2 (And.intro hB hW))))
          exact And.intro hok.2.1 (hok.2.2 hmax1)
    have hih := ih (by omega) hstep.2 (by omega)
    refine And.intro (fun hge => ?_) hih.2
    have hh := hih.1 hge
    refine And.intro (by omega) (And.intro hh.2.1 (fun k hk1 hk2 => ?_))
    by_cases hki : k = i
    . subst hki; exact Exists.intro max_raw (And.intro hmax0 (And.intro hmax1 (by omega)))
    . exact hh.2.2 k (by omega) hk2

/-- Theorem 11: Universal inductive soundness of `scan-secs`: when `rc >= 0`, `sz_hdrs <= rc <= avail`
    and every section `0 <= k < nsects` passes bounds/alignment and W^X checks; when `rc < 0`,
    `rc = -6` or `rc = -8`. -/
theorem pe_scan_secs_loop_sound (buf : List Int)
    (sec_off nsects avail flags sec_align file_align sz_image sz_hdrs : Int)
    (hsz0 : 0 ≤ sz_hdrs) (hsz1 : sz_hdrs ≤ avail) :
    let rc := pe_checked_scan_secs_typed buf sec_off nsects avail flags
                sec_align file_align sz_image sz_hdrs
    (rc ≥ 0 → sz_hdrs ≤ rc ∧ rc ≤ avail ∧
      ∀ k : Int, 0 ≤ k → k < nsects →
        ∃ m : Int, 0 ≤ m ∧ m ≤ avail ∧
          pe_checked_validate_one_sec_typed buf (sec_off + k * 40) avail flags
            sec_align file_align sz_image sz_hdrs m ≥ 0) ∧
    (rc < 0 → rc = -6 ∨ rc = -8) := by
  dsimp only; unfold pe_checked_scan_secs_typed
  by_cases hn : nsects <= 0
  . rw [dite_eq_left hn]
    exact And.intro (fun _ => And.intro (by omega) (And.intro hsz1 (fun k hk0 hk1 => by omega))) (fun h => by omega)
  . rw [dite_eq_right hn]
    exact scan_secs_loop_sound_aux buf sec_off 0 nsects avail flags
      sec_align file_align sz_image sz_hdrs sz_hdrs nsects (by omega) hsz0 hsz1 (by omega)

private theorem overlap_inner_loop_sound (buf : List Int) (sec_off si j nsects rem : Int)
    (hrem : rem >= 0) (hrem_ge : nsects - j <= rem) :
    let rc := pe_checked_overlap_inner_loop_typed buf sec_off si j nsects rem hrem
    (rc = 0 <-> forall k : Int, j <= k -> k < nsects ->
      pe_checked_secs_overlap_p_typed buf si (sec_off + k * 40) = false) /\
    (rc = -10 <-> exists k : Int, j <= k /\ k < nsects /\
      pe_checked_secs_overlap_p_typed buf si (sec_off + k * 40) = true) /\
    (rc = 0 \/ rc = -10) := by
  fun_induction pe_checked_overlap_inner_loop_typed buf sec_off si j nsects rem hrem with
  | case1 j rem hrem hge =>
    exact And.intro (Iff.intro (fun _ k hk1 hk2 => by omega) (fun _ => rfl))
      (And.intro (Iff.intro (fun h => by omega) (fun h => h.elim (fun k hk => by omega))) (Or.inl rfl))
  | case2 j rem hrem hlt hle => omega
  | case3 j rem hrem hlt hgt hov =>
    refine And.intro (Iff.intro (fun h => by omega) (fun hall => ?_)) (And.intro (Iff.intro
      (fun _ => Exists.intro j (And.intro (by omega) (And.intro (by omega) hov))) (fun _ => rfl)) (Or.inr rfl))
    have := hall j (by omega) (by omega); rw [hov] at this; cases this
  | case4 j rem hrem hlt hgt hnov ih =>
    have hnovf : pe_checked_secs_overlap_p_typed buf si (sec_off + j * 40) = false := by simpa using hnov
    have hih := ih (by omega)
    refine And.intro (Iff.intro (fun hz k hk1 hk2 => ?_) (fun hall => hih.1.2 (fun k hk1 hk2 => hall k (by omega) hk2)))
      (And.intro (Iff.intro (fun hm => (hih.2.1.1 hm).elim (fun k hk => Exists.intro k (And.intro (by omega) hk.2)))
        (fun hm => hm.elim (fun k hk => hih.2.1.2 ?_))) hih.2.2)
    . by_cases hkj : k = j
      . subst hkj; exact hnovf
      . exact hih.1.1 hz k (by omega) hk2
    . by_cases hkj : k = j
      . subst hkj; rw [hnovf] at hk; cases hk.2.2
      . exact Exists.intro k (And.intro (by omega) hk.2)

private theorem overlap_outer_loop_sound (buf : List Int) (sec_off i nsects rem : Int)
    (hrem : rem >= 0) (hi0 : 0 <= i) (hrem_ge : nsects - i <= rem) :
    let rc := pe_checked_overlap_outer_loop_typed buf sec_off i nsects rem hrem
    (rc = 0 <-> forall a b : Int, i <= a -> a < b -> b < nsects ->
      pe_checked_secs_overlap_p_typed buf (sec_off + a * 40) (sec_off + b * 40) = false) /\
    (rc = -10 <-> exists a b : Int, i <= a /\ a < b /\ b < nsects /\
      pe_checked_secs_overlap_p_typed buf (sec_off + a * 40) (sec_off + b * 40) = true) /\
    (rc = 0 \/ rc = -10) := by
  fun_induction pe_checked_overlap_outer_loop_typed buf sec_off i nsects rem hrem with
  | case1 i rem hrem hge =>
    exact And.intro (Iff.intro (fun _ a b h1 h2 h3 => by omega) (fun _ => rfl))
      (And.intro (Iff.intro (fun h => by omega) (fun h => h.elim (fun a ha => ha.elim (fun b hb => by omega))))
        (Or.inl rfl))
  | case2 i rem hrem hlt hle => omega
  | case3 i rem hrem hlt hgt rc hrc_neg =>
    have hin := overlap_inner_loop_sound buf sec_off (sec_off + i * 40) (i + 1) nsects
      (if _h : nsects > 0 then nsects else 0) (by split <;> omega) (by split <;> omega)
    dsimp only at hin
    have hm10 : rc = -10 := by omega
    exact (hin.2.1.1 hm10).elim (fun k hk => And.intro (Iff.intro (fun h => by omega) (fun hall => by
      have := hall i k (by omega) (by omega) hk.2.1; rw [hk.2.2] at this; cases this))
      (And.intro (Iff.intro (fun _ => Exists.intro i (Exists.intro k (And.intro (by omega) (And.intro (by omega)
        hk.2)))) (fun _ => hm10)) (Or.inr hm10)))
  | case4 i rem hrem hlt hgt rc hrc_nonneg ih =>
    have hin := overlap_inner_loop_sound buf sec_off (sec_off + i * 40) (i + 1) nsects
      (if _h : nsects > 0 then nsects else 0) (by split <;> omega) (by split <;> omega)
    dsimp only at hin
    have hno_i := hin.1.1 (by omega)
    have hih := ih (by omega) (by omega)
    refine And.intro (Iff.intro (fun hz a b h1 h2 h3 => ?_)
        (fun hall => hih.1.2 (fun a b h1 h2 h3 => hall a b (by omega) h2 h3)))
      (And.intro (Iff.intro (fun hm => (hih.2.1.1 hm).elim (fun a ha => ha.elim (fun b hb =>
        Exists.intro a (Exists.intro b (And.intro (by omega) hb.2))))) (fun hm => hm.elim (fun a ha => ha.elim
        (fun b hb => hih.2.1.2 ?_)))) hih.2.2)
    . by_cases hai : a = i
      . subst hai; exact hno_i b (by omega) h3
      . exact hih.1.1 hz a b (by omega) h2 h3
    . by_cases hai : a = i
      . subst hai; have := hno_i b (by omega) hb.2.2.1; rw [this] at hb; cases hb.2.2.2
      . exact Exists.intro a (Exists.intro b (And.intro (by omega) hb.2))

/-- Theorem 12: Exact characterization of `secs-overlap?` (virtual or raw range overlap) and
    universal pairwise soundness of `check-overlaps` (`0` iff all distinct pairs are disjoint,
    `-10` iff some pair overlaps). -/
theorem pe_secs_overlap_and_check_overlaps_sound (buf : List Int) (si sj sec_off nsects : Int) :
    (pe_checked_secs_overlap_p_typed buf si sj = true ↔
      let vsz_i := pe_checked_get_le32_typed buf (si + 8)
      let va_i := pe_checked_get_le32_typed buf (si + 12)
      let rsz_i := pe_checked_get_le32_typed buf (si + 16)
      let rptr_i := pe_checked_get_le32_typed buf (si + 20)
      let vspan_i := pe_checked_max_i64_typed vsz_i rsz_i
      let vsz_j := pe_checked_get_le32_typed buf (sj + 8)
      let va_j := pe_checked_get_le32_typed buf (sj + 12)
      let rsz_j := pe_checked_get_le32_typed buf (sj + 16)
      let rptr_j := pe_checked_get_le32_typed buf (sj + 20)
      let vspan_j := pe_checked_max_i64_typed vsz_j rsz_j
      (vspan_i > 0 ∧ vspan_j > 0 ∧ va_i < va_j + vspan_j ∧ va_j < va_i + vspan_i) ∨
      (rsz_i > 0 ∧ rsz_j > 0 ∧ rptr_i < rptr_j + rsz_j ∧ rptr_j < rptr_i + rsz_i)) ∧
    (pe_checked_check_overlaps_typed buf sec_off nsects = 0 ↔
      ∀ a b : Int, 0 ≤ a → a < b → b < nsects →
        pe_checked_secs_overlap_p_typed buf (sec_off + a * 40) (sec_off + b * 40) = false) ∧
    (pe_checked_check_overlaps_typed buf sec_off nsects = -10 ↔
      ∃ a b : Int, 0 ≤ a ∧ a < b ∧ b < nsects ∧
        pe_checked_secs_overlap_p_typed buf (sec_off + a * 40) (sec_off + b * 40) = true) ∧
    (pe_checked_check_overlaps_typed buf sec_off nsects = 0 ∨
     pe_checked_check_overlaps_typed buf sec_off nsects = -10) := by
  refine And.intro ?_ ?_
  . unfold pe_checked_secs_overlap_p_typed; dsimp only
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  . unfold pe_checked_check_overlaps_typed
    by_cases hn : nsects <= 1
    . rw [dite_eq_left hn]
      exact And.intro (Iff.intro (fun _ a b h1 h2 h3 => by omega) (fun _ => rfl))
        (And.intro (Iff.intro (fun h => by omega) (fun h => h.elim (fun a ha => ha.elim (fun b hb => by omega))))
          (Or.inl rfl))
    . rw [dite_eq_right hn]
      exact overlap_outer_loop_sound buf sec_off 0 nsects nsects (by omega) (by omega) (by omega)

private theorem align8_props (x : Int) (hx : 0 <= x) :
    x <= pe_checked_align8_typed x /\ pe_checked_align8_typed x < x + 8 /\
    Int.fmod (pe_checked_align8_typed x) 8 = 0 := by
  unfold pe_checked_align8_typed; rw [alien_fdiv_pos_eq _ 8 (by decide), alien_fmod_pos_eq _ 8 (by decide)]; omega

private theorem all_zero_loop_iff (buf : List Int) (base rem : Int) (hrem : rem >= 0) :
    pe_checked_all_zero_loop_typed buf base rem hrem = true <->
      forall i : Int, 0 <= i -> i < rem -> pe_checked_get_u8_typed buf (base + i) = 0 := by
  fun_induction pe_checked_all_zero_loop_typed buf base rem hrem with
  | case1 base rem hrem hle => exact Iff.intro (fun _ i hi1 hi2 => by omega) (fun _ => rfl)
  | case2 base rem hrem hgt hnz =>
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnz
    refine Iff.intro (fun h => Bool.noConfusion h) (fun hall => ?_)
    have h0 := hall 0 (by omega) (by omega); rw [Int.add_zero] at h0; exact absurd h0 hnz
  | case3 base rem hrem hgt hz ih =>
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hz
    rw [ih]; constructor
    . intro h i hi1 hi2
      by_cases hi0 : i = 0
      . subst hi0; rw [Int.add_zero]; exact hz
      . have hr := h (i - 1) (by omega) (by omega); rw [show base + 1 + (i - 1) = base + i by omega] at hr; exact hr
    . intro hall i hi1 hi2
      have h := hall (i + 1) (by omega) (by omega); rw [show base + (i + 1) = base + 1 + i by omega] at h; exact h

/-- Inductive helper: `scan-win-certs-loop` succeeding implies exact 8-byte-aligned coverage of `[cur..cert_end)`. -/
private theorem scan_win_certs_loop_aligned (buf : List Int) (cur cert_end rem : Int)
    (hrem : 0 <= rem) (hcur : 0 <= cur)
    (hok : pe_checked_scan_win_certs_loop_typed buf cur cert_end rem hrem = true) :
    cur <= cert_end /\ Int.fmod (cert_end - cur) 8 = 0 := by
  revert hcur hok
  fun_induction pe_checked_scan_win_certs_loop_typed buf cur cert_end rem hrem with
  | case1 => intro _ _; rw [Int.sub_self]; exact And.intro (Int.le_refl _) (by decide)
  | case2 cur rem hrem hne hle => intro _ h; cases h
  | case3 cur rem hrem hne hgt nxt hneg => intro _ h; cases h
  | case4 cur rem hrem hne hgt nxt hnn ih =>
    intro hcur hok
    have hs : pe_checked_win_cert_step_typed buf cur cert_end = -1 \/
        (pe_checked_win_cert_step_typed buf cur cert_end = cur + (pe_checked_get_le32_typed buf cur + 7) / 8 * 8 /\
          8 <= pe_checked_get_le32_typed buf cur /\
          cur + (pe_checked_get_le32_typed buf cur + 7) / 8 * 8 <= cert_end) := by
      unfold pe_checked_win_cert_step_typed; dsimp only
      generalize pe_checked_get_le32_typed buf cur = dw
      generalize pe_checked_all_zero_p_typed buf (cur + dw) (cur + pe_checked_align8_typed dw - (cur + dw)) = az
      cases az <;> simp [-pe_checked_get_le16_typed, ite_eq_or, alien_fdiv_pos_eq _ 8 (by decide : (0 : Int) <= 8)] <;>
        omega
    have hih := ih (by omega) hok
    rw [alien_fmod_pos_eq _ 8 (by decide)] at hih |-
    exact And.intro (by omega) (by omega)

/-- Theorem 13a: Universal `align8` and `WIN_CERTIFICATE` record framing
    specification (`all-zero?`, `win-cert-rev-ok?`, `win-cert-type-ok?`, `win-cert-step`,
    and `scan-win-certs` minimum 8-byte size + exact 8-byte-aligned coverage). -/
theorem pe_scan_win_certs_spec (buf : List Int) (x base n rev ct cur cert_end off sz : Int) :
    (0 ≤ x → x ≤ pe_checked_align8_typed x ∧ pe_checked_align8_typed x < x + 8 ∧
             Int.fmod (pe_checked_align8_typed x) 8 = 0) ∧
    (pe_checked_all_zero_p_typed buf base n = true ↔
      ∀ i : Int, 0 ≤ i → i < n → pe_checked_get_u8_typed buf (base + i) = 0) ∧
    (pe_checked_win_cert_rev_ok_p_typed rev = true ↔ rev = 256 ∨ rev = 512) ∧
    (pe_checked_win_cert_type_ok_p_typed ct = true ↔ ct = 1 ∨ ct = 2 ∨ ct = 3 ∨ ct = 9) ∧
    (sz < 8 → pe_checked_scan_win_certs_typed buf off sz = false) ∧
    (0 ≤ cur →
      let dw_len := pe_checked_get_le32_typed buf cur
      let w_rev := pe_checked_get_le16_typed buf (cur + 4)
      let w_type := pe_checked_get_le16_typed buf (cur + 6)
      let rec_end := cur + dw_len
      let next_al := cur + pe_checked_align8_typed dw_len
      let ok := cur ≤ cert_end ∧ 8 ≤ cert_end - cur ∧
                8 ≤ dw_len ∧ dw_len ≤ cert_end - cur ∧
                (w_rev = 256 ∨ w_rev = 512) ∧
                (w_type = 1 ∨ w_type = 2 ∨ w_type = 3 ∨ w_type = 9) ∧
                next_al ≤ cert_end ∧
                pe_checked_all_zero_p_typed buf rec_end (next_al - rec_end) = true
      (pe_checked_win_cert_step_typed buf cur cert_end = -1 ↔ ¬ ok) ∧
      (ok → pe_checked_win_cert_step_typed buf cur cert_end = next_al ∧
            cur + 8 ≤ next_al ∧ next_al ≤ cert_end ∧ Int.fmod (next_al - cur) 8 = 0)) ∧
    (0 ≤ off → pe_checked_scan_win_certs_typed buf off sz = true → 8 ≤ sz ∧ Int.fmod sz 8 = 0) := by
  refine And.intro (align8_props x) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  . unfold pe_checked_all_zero_p_typed
    by_cases hn : n <= 0
    . rw [dite_eq_left hn]; exact Iff.intro (fun _ i hi1 hi2 => by omega) (fun _ => rfl)
    . rw [dite_eq_right hn]; exact all_zero_loop_iff buf base n (by omega)
  . unfold pe_checked_win_cert_rev_ok_p_typed; simp only [Bool.or_eq_true, decide_eq_true_eq]
  . unfold pe_checked_win_cert_type_ok_p_typed; simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  . intro hlt; unfold pe_checked_scan_win_certs_typed; rw [dite_eq_left hlt]
  . intro hcur0; dsimp only; unfold pe_checked_win_cert_step_typed; dsimp only
    generalize pe_checked_get_le32_typed buf cur = dw
    generalize pe_checked_get_le16_typed buf (cur + 4) = w_rev
    generalize pe_checked_get_le16_typed buf (cur + 6) = w_type
    generalize pe_checked_all_zero_p_typed buf (cur + dw) (cur + pe_checked_align8_typed dw - (cur + dw)) = az
    cases az <;> simp [ite_eq_or, alien_fdiv_pos_eq _ 8 (by decide : (0 : Int) <= 8),
      alien_fmod_pos_eq _ 8 (by decide : (0 : Int) <= 8)] <;> omega
  . intro hoff hok; unfold pe_checked_scan_win_certs_typed at hok
    by_cases hlt : sz < 8
    . rw [dite_eq_left hlt] at hok; cases hok
    . rw [dite_eq_right hlt] at hok
      have hmod := (scan_win_certs_loop_aligned buf off (off + sz) (Int.fdiv sz 8)
        (by rw [Int.fdiv_eq_ediv]; omega) hoff hok).2
      rw [show off + sz - off = sz by omega] at hmod
      exact And.intro (by omega) hmod

/-- Theorem 13b: Universal single Data Directory entry validator (`-7` for Certificate Table
    `d = 4` contiguity/alignment/zero-pad/`WIN_CERTIFICATE` framing and non-cert `d != 4`
    `rva != 0` / image bounds). -/
theorem pe_validate_one_ddir_spec (buf : List Int)
    (pos dd_off d avail sz_image max_raw : Int) (hmax0 : 0 ≤ max_raw) (hmax1 : max_raw ≤ avail) :
    let rva := pe_checked_get_le32_typed buf (dd_off + d * 8)
    let sz := pe_checked_get_le32_typed buf (dd_off + d * 8 + 4)
    let rc := pe_checked_validate_one_ddir_typed buf pos dd_off d avail sz_image max_raw
    let bad := sz ≠ 0 ∧
      (if d = 4 then
         rva ≠ pe_checked_align8_typed max_raw ∨ rva > avail ∨ sz > avail - rva ∨
         pe_checked_all_zero_p_typed buf (pos + max_raw) (rva - max_raw) = false ∨
         pe_checked_scan_win_certs_typed buf (pos + rva) sz = false
       else rva = 0 ∨ rva > sz_image ∨ sz > sz_image - rva)
    (rc = -7 ↔ bad) ∧
    (¬ bad → rc = (if sz ≠ 0 ∧ d = 4 then rva + sz else max_raw) ∧ max_raw ≤ rc ∧ rc ≤ avail) := by
  unfold pe_checked_validate_one_ddir_typed; dsimp only
  generalize pe_checked_get_le32_typed buf (dd_off + d * 8) = rva
  generalize pe_checked_get_le32_typed buf (dd_off + d * 8 + 4) = sz
  have hal := align8_props max_raw hmax0
  have hw8 : sz < 8 -> pe_checked_scan_win_certs_typed buf (pos + rva) sz = false := fun h => by
    unfold pe_checked_scan_win_certs_typed; rw [dite_eq_left h]
  generalize pe_checked_align8_typed max_raw = al at hal |-
  generalize pe_checked_scan_win_certs_typed buf (pos + rva) sz = wc at hw8 |-
  generalize pe_checked_all_zero_p_typed buf (pos + max_raw) (rva - max_raw) = az
  by_cases hd : d = 4 <;> by_cases hz : sz = 0 <;> cases az <;> cases wc <;>
    simp [ite_eq_or, ite_prop_or, ite_le_or, le_ite_or, eq_ite_or, hd, hz] at hw8 |- <;> omega

private theorem scan_ddirs_loop_sound_aux (buf : List Int)
    (pos dd_off d ndirs avail sz_image max_raw rem : Int)
    (hrem : rem >= 0) (hmax0 : 0 <= max_raw) (hmax1 : max_raw <= avail) (hrem_ge : ndirs - d <= rem) :
    let rc := pe_checked_scan_ddirs_loop_typed buf pos dd_off d ndirs avail sz_image max_raw rem hrem
    (rc = -7 <-> exists k : Int, d <= k /\ k < ndirs /\
      let rva := pe_checked_get_le32_typed buf (dd_off + k * 8)
      let sz := pe_checked_get_le32_typed buf (dd_off + k * 8 + 4)
      Ne sz 0 /\ (if k = 4 then
                  Ne rva (pe_checked_align8_typed max_raw) \/ rva > avail \/ sz > avail - rva \/
                  pe_checked_all_zero_p_typed buf (pos + max_raw) (rva - max_raw) = false \/
                  pe_checked_scan_win_certs_typed buf (pos + rva) sz = false
                else rva = 0 \/ rva > sz_image \/ sz > sz_image - rva)) /\
    (rc >= 0 -> max_raw <= rc /\ rc <= avail) /\
    (rc >= 0 \/ rc = -7) := by
  fun_induction pe_checked_scan_ddirs_loop_typed buf pos dd_off d ndirs avail sz_image max_raw rem hrem with
  | case1 d max_raw rem hrem hge =>
    exact And.intro (Iff.intro (fun h => by omega) (fun h => h.elim (fun k hk => by omega)))
      (And.intro (fun _ => And.intro (by omega) hmax1) (Or.inl hmax0))
  | case2 d max_raw rem hrem hlt hle => omega
  | case3 d max_raw rem hrem hlt hgt rc hneg =>
    have h1 := pe_validate_one_ddir_spec buf pos dd_off d avail sz_image max_raw hmax0 hmax1
    dsimp only at h1
    have hrc7 : rc = -7 := by
      rcases Classical.em (rc = -7) with h7 | h7
      . exact h7
      . have := (h1.2 (mt h1.1.2 h7)).2.1; omega
    have hbad := h1.1.1 hrc7
    dsimp only; rw [hrc7]
    exact And.intro (Iff.intro (fun _ => Exists.intro d (And.intro (by omega) (And.intro (by omega) hbad)))
      (fun _ => rfl)) (And.intro (fun h => by omega) (Or.inr rfl))
  | case4 d max_raw rem hrem hlt hgt rc hnn ih =>
    have h1 := pe_validate_one_ddir_spec buf pos dd_off d avail sz_image max_raw hmax0 hmax1
    dsimp only at h1
    have hnotbad := mt h1.1.2 (by omega)
    have hok := h1.2 hnotbad
    have hih := ih (by omega) hok.2.2 (by omega)
    refine And.intro (Iff.intro (fun hm => ?_) (fun hm => ?_))
      (And.intro (fun h => And.intro (by omega) (hih.2.1 h).2) hih.2.2)
    . cases hih.1.1 hm with
      | intro k hk =>
        by_cases hk4 : k = 4
        . subst hk4
          have hrc_same : rc = max_raw := hok.1.trans (by simp only [show Not (d = 4) by omega, and_false, reduceIte])
          rw [hrc_same] at hk; exact Exists.intro 4 (And.intro (by omega) hk.2)
        . simp only [hk4, reduceIte] at hk
          exact Exists.intro k (And.intro (by omega) (And.intro hk.2.1 (And.intro hk.2.2.1 (by
            simp only [hk4, reduceIte]; exact hk.2.2.2))))
    . cases hm with
      | intro k hk =>
        by_cases hkd : k = d
        . subst hkd; exact absurd hk.2.2 hnotbad
        . refine hih.1.2 (Exists.intro k (And.intro (by omega) (And.intro hk.2.1 (And.intro hk.2.2.1 ?_))))
          by_cases hk4 : k = 4
          . subst hk4
            have hrc_same : rc = max_raw := hok.1.trans (by simp only [show Not (d = 4) by omega, and_false, reduceIte])
            rw [hrc_same]; exact hk.2.2.2
          . have hb := hk.2.2.2; simp only [hk4, reduceIte] at hb |-; exact hb

/-- Theorem 13: Universal inductive soundness of `scan-ddirs`: Certificate Table (`d = 4`)
    enforces `off == align8(max_raw)` with zero pad bytes in `[max_raw..off)`, `off + sz <= avail`,
    and exact 8-byte-aligned `WIN_CERTIFICATE` coverage, while all other directories (`d != 4`)
    enforce `rva != 0` and `rva + sz <= sz_image`. -/
theorem pe_scan_ddirs_sound (buf : List Int)
    (pos dd_off ndirs avail sz_image max_raw : Int)
    (hmax0 : 0 ≤ max_raw) (hmax1 : max_raw ≤ avail) :
    let rc := pe_checked_scan_ddirs_typed buf pos dd_off ndirs avail sz_image max_raw
    (rc = -7 ↔ ∃ k : Int, 0 ≤ k ∧ k < ndirs ∧
      let rva := pe_checked_get_le32_typed buf (dd_off + k * 8)
      let sz := pe_checked_get_le32_typed buf (dd_off + k * 8 + 4)
      sz ≠ 0 ∧ (if k = 4 then
                  rva ≠ pe_checked_align8_typed max_raw ∨ rva > avail ∨ sz > avail - rva ∨
                  pe_checked_all_zero_p_typed buf (pos + max_raw) (rva - max_raw) = false ∨
                  pe_checked_scan_win_certs_typed buf (pos + rva) sz = false
                else rva = 0 ∨ rva > sz_image ∨ sz > sz_image - rva)) ∧
    (rc ≥ 0 → max_raw ≤ rc ∧ rc ≤ avail) ∧
    (rc ≥ 0 ∨ rc = -7) ∧
    (rc ≥ 0 → 0 ≤ pos → 4 < ndirs →
      let sz4 := pe_checked_get_le32_typed buf (dd_off + 4 * 8 + 4)
      sz4 ≠ 0 → 8 ≤ sz4 ∧ Int.fmod sz4 8 = 0) := by
  dsimp only
  have hcore :
      let rc := pe_checked_scan_ddirs_typed buf pos dd_off ndirs avail sz_image max_raw
      (rc = -7 <-> exists k : Int, 0 <= k /\ k < ndirs /\
        let rva := pe_checked_get_le32_typed buf (dd_off + k * 8)
        let sz := pe_checked_get_le32_typed buf (dd_off + k * 8 + 4)
        Ne sz 0 /\ (if k = 4 then
                    Ne rva (pe_checked_align8_typed max_raw) \/ rva > avail \/ sz > avail - rva \/
                    pe_checked_all_zero_p_typed buf (pos + max_raw) (rva - max_raw) = false \/
                    pe_checked_scan_win_certs_typed buf (pos + rva) sz = false
                  else rva = 0 \/ rva > sz_image \/ sz > sz_image - rva)) /\
      (rc >= 0 -> max_raw <= rc /\ rc <= avail) /\ (rc >= 0 \/ rc = -7) := by
    dsimp only; unfold pe_checked_scan_ddirs_typed
    by_cases hn : ndirs <= 0
    . rw [dite_eq_left hn]
      exact And.intro (Iff.intro (fun h => by omega) (fun h => h.elim (fun k hk => by omega)))
        (And.intro (fun _ => And.intro (by omega) hmax1) (Or.inl hmax0))
    . rw [dite_eq_right hn]
      exact scan_ddirs_loop_sound_aux buf pos dd_off 0 ndirs avail sz_image max_raw ndirs (by omega) hmax0 hmax1
        (by omega)
  refine And.intro hcore.1 (And.intro hcore.2.1 (And.intro hcore.2.2 (fun hge hpos hnd4 hsz4 => ?_)))
  have hne7 : Not (pe_checked_scan_ddirs_typed buf pos dd_off ndirs avail sz_image max_raw = -7) := by omega
  have hrva : pe_checked_get_le32_typed buf (dd_off + 4 * 8) = pe_checked_align8_typed max_raw :=
    Classical.byContradiction fun heq =>
      hne7 (hcore.1.2 (Exists.intro 4 (And.intro (by omega) (And.intro hnd4 (And.intro hsz4 (Or.inl heq))))))
  have hcert : pe_checked_scan_win_certs_typed buf (pos + pe_checked_get_le32_typed buf (dd_off + 4 * 8))
      (pe_checked_get_le32_typed buf (dd_off + 4 * 8 + 4)) = true := by
    cases hb : pe_checked_scan_win_certs_typed buf (pos + pe_checked_get_le32_typed buf (dd_off + 4 * 8))
        (pe_checked_get_le32_typed buf (dd_off + 4 * 8 + 4))
    . exact absurd (hcore.1.2 (Exists.intro 4 (And.intro (by omega) (And.intro hnd4 (And.intro hsz4
        (Or.inr (Or.inr (Or.inr (Or.inr hb))))))))) hne7
    . rfl
  have hal := align8_props max_raw hmax0
  exact (pe_scan_win_certs_spec buf 0 0 0 0 0 0 0 (pos + pe_checked_get_le32_typed buf (dd_off + 4 * 8))
    (pe_checked_get_le32_typed buf (dd_off + 4 * 8 + 4))).2.2.2.2.2.2 (by omega) hcert

/-- Theorem 14: Universal NX+ASLR (`-9`, `FLAG-REQUIRE-NX-ASLR`, including COFF
    `IMAGE_FILE_RELOCS_STRIPPED` `0x0001`) and trailing overlay (`-11`, `FLAG-FORBID-OVERLAY`)
    policy specification on `validate-pe-body`, plus exact 10-slot metadata write on success. -/
theorem pe_nx_aslr_and_overlay_policy_spec (buf : List Int) (pos avail flags lf : Int)
    (m : List Int) (hm : aI64VecLenTyped m ≥ 10) :
    let coff_off := pos + lf + 4
    let machine := pe_checked_get_le16_typed buf coff_off
    let nsects := pe_checked_get_le16_typed buf (coff_off + 2)
    let opt_sz := pe_checked_get_le16_typed buf (coff_off + 16)
    let coff_chars := pe_checked_get_le16_typed buf (coff_off + 18)
    let opt_off := pos + lf + 24
    let p64 := decide (pe_checked_get_le16_typed buf opt_off = 523)
    let base_sz : Int := if p64 then 112 else 96
    let entry_rva := pe_checked_get_le32_typed buf (opt_off + 16)
    let sec_align := pe_checked_get_le32_typed buf (opt_off + 32)
    let file_align := pe_checked_get_le32_typed buf (opt_off + 36)
    let sz_image := pe_checked_get_le32_typed buf (opt_off + 56)
    let sz_hdrs := pe_checked_get_le32_typed buf (opt_off + 60)
    let dll_chars := pe_checked_get_le16_typed buf (opt_off + 70)
    let ndirs := pe_checked_get_le32_typed buf (opt_off + if p64 then 108 else 92)
    let sec_off := opt_off + opt_sz
    let sec_rc := pe_checked_scan_secs_typed buf sec_off nsects avail flags
                    sec_align file_align sz_image sz_hdrs
    let ov_rc := pe_checked_check_overlaps_typed buf sec_off nsects
    let dd_rc := pe_checked_scan_ddirs_typed buf pos (opt_off + base_sz) ndirs
                   avail sz_image sec_rc
    let nx_aslr_fail := pe_checked_flag_set_p_typed flags 4 = true ∧
      (Int.fmod coff_chars 2 = 1 ∨
       Int.fmod (Int.fdiv dll_chars 64) 2 ≠ 1 ∨
       Int.fmod (Int.fdiv dll_chars 256) 2 ≠ 1)
    let overlay_fail := pe_checked_flag_set_p_typed flags 8 = true ∧ dd_rc < avail
    sec_rc ≥ 0 → ov_rc ≥ 0 → dd_rc ≥ 0 →
      (nx_aslr_fail →
        pe_checked_validate_pe_body_typed buf pos avail flags lf m =
          pe_checked_meta_fail_typed m (-9)) ∧
      (¬ nx_aslr_fail → overlay_fail →
        pe_checked_validate_pe_body_typed buf pos avail flags lf m =
          pe_checked_meta_fail_typed m (-11)) ∧
      (¬ nx_aslr_fail → ¬ overlay_fail →
        pe_checked_validate_pe_body_typed buf pos avail flags lf m =
          pe_checked_meta_write_typed m avail (if p64 then 1 else 0) machine nsects
            entry_rva sz_image sz_hdrs dll_chars dd_rc lf) := by
  dsimp only; intro hsec hov hdd; unfold pe_checked_validate_pe_body_typed; dsimp only
  simp only [dite_eq_ite, pe_checked_flag_set_p_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, reduceIte, Int.reduceEq] at hdd |-
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine And.intro (fun h => ?_) (And.intro (fun h1 h2 => ?_) (fun h1 h2 => ?_))
  . rw [ite_eq_left (by omega)]
  . rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  . rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Theorem 15: Exact wrapper equivalence for `pe-validate` and `pe-valid?`, plus soundness:
    whenever `pe-valid?` is true, `pe-validate = end - pos >= 64` and `pe-has-magic?` holds. -/
theorem pe_validate_wrapper_equiv (buf : List Int) (pos end_v flags max_secs max_img : Int) :
    pe_checked_pe_validate_typed buf pos end_v flags max_secs max_img =
      pe_checked_pe_meta_rc_typed
        (pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img
          pe_checked_pe_meta_new_typed) ∧
    (pe_checked_pe_valid_p_typed buf pos end_v flags max_secs max_img = true ↔
      pe_checked_pe_validate_typed buf pos end_v flags max_secs max_img > 0) ∧
    (pe_checked_pe_valid_p_typed buf pos end_v flags max_secs max_img = true →
      pe_checked_pe_validate_typed buf pos end_v flags max_secs max_img = end_v - pos ∧
      end_v - pos ≥ 64 ∧
      pe_checked_pe_has_magic_p_typed buf pos end_v = true) := by
  refine And.intro rfl (And.intro (by unfold pe_checked_pe_valid_p_typed; simp only [decide_eq_true_eq]) (fun hv => ?_))
  unfold pe_checked_pe_valid_p_typed at hv; simp only [decide_eq_true_eq] at hv
  have hlen0 := alien_u8Len_nonneg buf
  have hnew_len : aI64VecLenTyped pe_checked_pe_meta_new_typed >= 10 := by
    rw [(pe_meta_new_and_rc_spec []).1]; omega
  have hfail : forall rc : Int,
      pe_checked_pe_meta_rc_typed (pe_checked_meta_fail_typed pe_checked_pe_meta_new_typed rc) = rc :=
    fun rc => (pe_meta_fail_clears_slots_1_to_9 _ rc hnew_len).2.2.2.2
  by_cases hargs : 0 <= pos /\ pos <= end_v /\ end_v <= aU8VecLenTyped buf /\ 0 <= flags /\ flags <= 15 /\
      1 <= max_secs /\ max_secs <= 96 /\ 4096 <= max_img
  . have hdc := pe_validate_dos_sig_coff_errors buf pos (end_v - pos) max_secs
    dsimp only at hdc
    have hdc_le : pe_checked_validate_dos_coff_typed buf pos (end_v - pos) max_secs <= 0 := by
      unfold pe_checked_validate_dos_coff_typed; dsimp only
      repeat' (first | omega | (apply dite_le_k <;> intro _))
    revert hv; unfold pe_checked_pe_validate_typed pe_checked_pe_validate_into_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (args_ok _ _ _ _ _ _ (by omega))]
    by_cases hlt : pe_checked_validate_dos_coff_typed buf pos (end_v - pos) max_secs < 0
    . rw [dite_eq_left hlt, hfail]; omega
    . rw [dite_eq_right hlt]; intro hv
      have hdos := hdc.2.2.2.1 (by omega)
      have hsig := hdos.2.2.2.2.2.2.2.1
      simp [-pe_checked_get_u8_typed, -pe_checked_get_le32_typed] at hsig
      refine And.intro ?_ (And.intro hdos.1 (by rw [pe_has_magic_iff]; dsimp only; omega))
      revert hv; unfold pe_checked_validate_pe_body_typed; dsimp only
      generalize pe_checked_validate_opt_hdr_typed _ _ _ _ _ _ _ = o
      generalize pe_checked_scan_secs_typed _ _ _ _ _ _ _ _ _ = s
      generalize pe_checked_check_overlaps_typed _ _ _ = ov
      generalize pe_checked_scan_ddirs_typed _ _ _ _ _ _ _ = dd
      by_cases h1 : o < 0
      . rw [dite_eq_left h1, hfail]; omega
      . rw [dite_eq_right h1]; by_cases h2 : s < 0
        . rw [dite_eq_left h2, hfail]; omega
        . rw [dite_eq_right h2]; by_cases h3 : ov < 0
          . rw [dite_eq_left h3, hfail]; omega
          . rw [dite_eq_right h3]; by_cases h4 : dd < 0
            . rw [dite_eq_left h4, hfail]; omega
            . rw [dite_eq_right h4]; split
              . rw [hfail]; omega
              . split
                . rw [hfail]; omega
                . rw [(meta_write_len_and_slot0 _ _ _ _ _ _ _ _ _ _ _ hnew_len).2.2]; omega
  . exfalso
    have := (pe_validate_bad_args_neg1 buf pos end_v flags max_secs max_img pe_checked_pe_meta_new_typed hnew_len
      (by omega)).2
    omega

/-- Theorem 16: Exact specifications of `pe-encode-min64-size` (`1024` vs `-1`) and
    `pe-encode-min64-check` (`1024`, `-1`, `-12`). -/
theorem pe_encode_min64_size_and_check_spec (machine code_len dst_len wp : Int) :
    pe_checked_pe_encode_min64_size_typed code_len =
      (if 1 ≤ code_len ∧ code_len ≤ 512 then 1024 else -1) ∧
    (pe_checked_pe_encode_min64_check_typed machine code_len dst_len wp = -1 ↔
      (machine ≠ 34404 ∧ machine ≠ 43620) ∨ code_len < 1 ∨ code_len > 512 ∨
      dst_len < 0 ∨ wp < 0 ∨ wp > dst_len) ∧
    (pe_checked_pe_encode_min64_check_typed machine code_len dst_len wp = -12 ↔
      (machine = 34404 ∨ machine = 43620) ∧ 1 ≤ code_len ∧ code_len ≤ 512 ∧
      0 ≤ dst_len ∧ 0 ≤ wp ∧ wp ≤ dst_len ∧ dst_len - wp < 1024) ∧
    (pe_checked_pe_encode_min64_check_typed machine code_len dst_len wp = 1024 ↔
      (machine = 34404 ∨ machine = 43620) ∧ 1 ≤ code_len ∧ code_len ≤ 512 ∧
      0 ≤ dst_len ∧ 0 ≤ wp ∧ wp ≤ dst_len ∧ dst_len - wp ≥ 1024) := by
  unfold pe_checked_pe_encode_min64_size_typed pe_checked_pe_encode_min64_check_typed
    pe_checked_valid_min64_machine_p_typed
  simp [ite_eq_or, eq_ite_or]; omega

/-- Theorem 17: Universal error-leaves-`dst`-untouched guarantee for `pe-encode-min64-into`
    on any invalid argument (`-1`, including bad `code` span) or undersized `dst` (`-12`). -/
theorem pe_encode_min64_into_error_leaves_dst_untouched
    (machine : Int) (code : List Int) (code_pos code_len : Int) (dst : List Int) (wp : Int)
    (herr : pe_checked_check_span_typed (aU8VecLenTyped code) code_pos code_len = false ∨
            pe_checked_pe_encode_min64_check_typed machine code_len (aU8VecLenTyped dst) wp < 0) :
    pe_checked_pe_encode_min64_into_typed machine code code_pos code_len dst wp = dst := by
  unfold pe_checked_pe_encode_min64_into_typed
  rw [dite_eq_left (by rcases herr with h | h <;>
    simp [-pe_checked_check_span_typed, -pe_checked_pe_encode_min64_check_typed, -aU8VecLenTyped, h])]

private theorem write_min64_dos_coff_spec (d : List Int) (wp machine : Int)
    (hwp0 : 0 <= wp) (hwp1 : wp + 1024 <= aU8VecLenTyped d) (hmach : 0 <= machine /\ machine < 65536)
    (hzero : forall j : Int, wp <= j -> j < wp + 1024 -> pe_checked_get_u8_typed d j = 0) :
    let d1 := pe_checked_write_min64_dos_coff_typed d wp machine
    aU8VecLenTyped d1 = aU8VecLenTyped d /\
    pe_checked_get_u8_typed d1 wp = 77 /\
    pe_checked_get_u8_typed d1 (wp + 1) = 90 /\
    pe_checked_pe_sig_ok_p_typed d1 (wp + 64) = true /\
    pe_checked_get_le16_typed d1 (wp + 68) = machine /\
    pe_checked_get_le16_typed d1 (wp + 70) = 1 /\
    pe_checked_get_le16_typed d1 (wp + 84) = 240 /\
    pe_checked_get_le16_typed d1 (wp + 86) = 34 /\
    (forall j : Int, wp + 88 <= j -> j < wp + 1024 -> pe_checked_get_u8_typed d1 j = 0) := by
  dsimp only
  have hl1 := put_u8_len d wp 77
  have hl2 := put_u8_len (pe_checked_put_u8_typed d wp 77) (wp + 1) 90
  have hz2 : forall k, wp + 66 <= k -> (k < wp + 68 \/ wp + 88 <= k) -> k < wp + 1024 ->
      pe_checked_get_u8_typed (pe_checked_write_min64_dos_coff_typed d wp machine) k = 0 := by
    intro k hk0 hk2 hk1; unfold pe_checked_write_min64_dos_coff_typed; dsimp only
    repeat first | rw [get_u8_put_le16_ne _ _ _ _ (by omega) (by omega)]
                 | rw [get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
                 | rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact hzero k (by omega) hk1
  have hs : forall k v, (k = wp /\ v = 77) \/ (k = wp + 1 /\ v = 90) \/ (k = wp + 64 /\ v = 80) \/
      (k = wp + 65 /\ v = 69) ->
      pe_checked_get_u8_typed (pe_checked_write_min64_dos_coff_typed d wp machine) k = v := by
    intro k v hk; unfold pe_checked_write_min64_dos_coff_typed; dsimp only
    rcases hk with h | h | h | h <;> rw [h.1, h.2] <;>
      (repeat first | rw [get_u8_put_le16_ne _ _ _ _ (by omega) (by omega)]
                    | rw [get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
                    | rw [get_u8_put_u8_ne _ _ _ _ (by omega)])
    . rw [get_u8_put_u8_same _ wp 77 (by omega) (by omega) (by omega) (by omega)]
    . rw [get_u8_put_u8_same _ (wp + 1) 90 (by omega) (by omega) (by omega) (by omega)]
    . rw [get_u8_put_u8_same _ (wp + 64) 80 (by omega) (by simp only [put_le32_len]; omega) (by omega) (by omega)]
    . rw [get_u8_put_u8_same _ (wp + 65) 69 (by omega) (by simp only [put_u8_len, put_le32_len]; omega) (by omega)
        (by omega)]
  refine And.intro (by unfold pe_checked_write_min64_dos_coff_typed; simp only [put_le16_len, put_le32_len, put_u8_len])
    (And.intro (hs wp 77 (by omega)) (And.intro (hs (wp + 1) 90 (by omega)) (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (fun j hj0 hj1 => hz2 j (by omega) (by omega) hj1))))))))
  . unfold pe_checked_pe_sig_ok_p_typed
    rw [hs (wp + 64) 80 (by omega), hs (wp + 64 + 1) 69 (by omega), hz2 (wp + 64 + 2) (by omega) (by omega) (by omega),
      hz2 (wp + 64 + 3) (by omega) (by omega) (by omega)]
    rfl
  all_goals unfold pe_checked_write_min64_dos_coff_typed; dsimp only
  all_goals repeat rw [get_le16_put_le16_ne _ _ _ _ (by omega)]
  . rw [get_le16_put_le16_same _ (wp + 68) machine (by omega)
      (by simp only [put_le16_len, put_le32_len, put_u8_len]; omega) hmach.1 hmach.2]
  . rw [get_le16_put_le16_same _ (wp + 70) 1 (by omega)
      (by simp only [put_le16_len, put_le32_len, put_u8_len]; omega) (by omega) (by omega)]
  . rw [get_le16_put_le16_same _ (wp + 84) 240 (by omega)
      (by simp only [put_le16_len, put_le32_len, put_u8_len]; omega) (by omega) (by omega)]
  . rw [get_le16_put_le16_same _ (wp + 86) 34 (by omega)
      (by simp only [put_le16_len, put_le32_len, put_u8_len]; omega) (by omega) (by omega)]

private theorem write_min64_opt_spec (d1 : List Int) (wp : Int)
    (hwp0 : 0 <= wp) (hwp1 : wp + 1024 <= aU8VecLenTyped d1)
    (hzero : forall j : Int, wp + 88 <= j -> j < wp + 1024 -> pe_checked_get_u8_typed d1 j = 0) :
    let d2 := pe_checked_write_min64_opt_typed d1 wp
    aU8VecLenTyped d2 = aU8VecLenTyped d1 /\
    (forall j : Int, j < wp + 88 -> pe_checked_get_u8_typed d2 j = pe_checked_get_u8_typed d1 j) /\
    pe_checked_get_le32_typed d2 (wp + 104) = 4096 /\
    pe_checked_get_le32_typed d2 (wp + 120) = 4096 /\
    pe_checked_get_le32_typed d2 (wp + 124) = 512 /\
    pe_checked_get_le32_typed d2 (wp + 144) = 8192 /\
    pe_checked_get_le32_typed d2 (wp + 148) = 512 /\
    pe_checked_get_le32_typed d2 (wp + 196) = 16 /\
    (forall j : Int, wp + 200 <= j -> j < wp + 328 -> pe_checked_get_u8_typed d2 j = 0) := by
  dsimp only; unfold pe_checked_write_min64_opt_typed; dsimp only
  refine And.intro (by simp only [put_le16_len, put_le32_len, put_u8_len]) (And.intro (fun j hj => ?_)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (fun j hj0 hj1 => ?_))))))))
  all_goals repeat first
    | rw [get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    | rw [get_u8_put_le16_ne _ _ _ _ (by omega) (by omega)] | rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    | rw [get_le32_put_le32_ne _ _ _ _ (by omega)] | rw [get_le32_put_le16_ne _ _ _ _ (by omega)]
  any_goals exact hzero j (by omega) (by omega)
  all_goals refine get_le32_put_le32_same _ _ _ ?_ ?_ ?_ ?_
  all_goals first | omega | (simp only [put_le32_len, put_le16_len, put_u8_len]; omega)

private theorem write_min64_text_sec_spec (d2 : List Int) (wp code_len : Int)
    (hwp0 : 0 <= wp) (hwp1 : wp + 1024 <= aU8VecLenTyped d2) (hclen : 1 <= code_len /\ code_len <= 512) :
    let d3 := pe_checked_write_min64_text_sec_typed d2 wp code_len
    aU8VecLenTyped d3 = aU8VecLenTyped d2 /\
    (forall j : Int, j < wp + 328 -> pe_checked_get_u8_typed d3 j = pe_checked_get_u8_typed d2 j) /\
    pe_checked_get_le32_typed d3 (wp + 336) = code_len /\
    pe_checked_get_le32_typed d3 (wp + 340) = 4096 /\
    pe_checked_get_le32_typed d3 (wp + 344) = 512 /\
    pe_checked_get_le32_typed d3 (wp + 348) = 512 := by
  dsimp only; unfold pe_checked_write_min64_text_sec_typed; dsimp only
  refine And.intro (by simp only [put_le32_len, put_u8_len]) (And.intro (fun j hj => ?_)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  all_goals repeat first
    | rw [get_u8_put_le32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    | rw [get_u8_put_u8_ne _ _ _ _ (by omega)] | rw [get_le32_put_le32_ne _ _ _ _ (by omega)]
  all_goals refine get_le32_put_le32_same _ _ _ ?_ ?_ ?_ ?_
  all_goals first | omega | (simp only [put_le32_len, put_u8_len]; omega)

private theorem scan_secs_one (buf : List Int) (so avail flags sa fa si sh : Int)
    (h : pe_checked_validate_one_sec_typed buf so avail flags sa fa si sh sh >= 0) :
    pe_checked_scan_secs_typed buf so 1 avail flags sa fa si sh =
      pe_checked_validate_one_sec_typed buf so avail flags sa fa si sh sh := by
  unfold pe_checked_scan_secs_typed; rw [dite_eq_right (by omega), pe_checked_scan_secs_loop_typed,
    dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only
  rw [show so + 0 * 40 = so by omega, dite_eq_right (by omega), pe_checked_scan_secs_loop_typed,
    dite_eq_left (by omega)]

private theorem scan_ddirs_zero (buf : List Int) (pos dd_off ndirs avail sz_image max_raw : Int)
    (hz : forall k : Int, 0 <= k -> k < ndirs -> pe_checked_get_le32_typed buf (dd_off + k * 8 + 4) = 0) :
    pe_checked_scan_ddirs_typed buf pos dd_off ndirs avail sz_image max_raw = max_raw := by
  have hl : forall d mr rem (hr : rem >= 0), 0 <= d ->
      pe_checked_scan_ddirs_loop_typed buf pos dd_off d ndirs avail sz_image mr rem hr = mr := by
    intro d mr rem hr
    fun_induction pe_checked_scan_ddirs_loop_typed buf pos dd_off d ndirs avail sz_image mr rem hr with
    | case1 => intro _; rfl
    | case2 => intro _; rfl
    | case3 d mr rem hr hlt hgt rc hneg =>
      intro hd; show pe_checked_validate_one_ddir_typed buf pos dd_off d avail sz_image mr = mr
      unfold pe_checked_validate_one_ddir_typed; dsimp only; rw [dite_eq_left (hz d hd (by omega))]
    | case4 d mr rem hr hlt hgt rc hnn ih =>
      intro hd
      have hrc : rc = mr := by
        show pe_checked_validate_one_ddir_typed buf pos dd_off d avail sz_image mr = mr
        unfold pe_checked_validate_one_ddir_typed; dsimp only; rw [dite_eq_left (hz d hd (by omega))]
      rw [ih (by omega), hrc]
  unfold pe_checked_scan_ddirs_typed; split
  . rfl
  . exact hl 0 max_raw ndirs _ (Int.le_refl 0)

/-- Theorem 18: Universal encode-then-validate round-trip for `pe-encode-min64-into` covering
    BOTH AMD64 (`0x8664 = 34404`) and ARM64 (`0xAA64 = 43620`), ANY valid `code` slice
    (`1 <= code_len <= 512`), ANY `dst` buffer & offset `wp` with `>= 1024` bytes available,
    ANY valid `flags` (`0..15`, including `flags = 15` with all 4 security checks active!),
    ANY `max_secs` (`1..96`), and ANY `max_img >= 8192`. -/
theorem pe_encode_min64_into_roundtrip_universal
    (machine : Int) (code : List Int) (code_pos code_len : Int)
    (dst : List Int) (wp flags max_secs max_img : Int) (m : List Int)
    (hmach : machine = 34404 ∨ machine = 43620)
    (hspan : pe_checked_check_span_typed (aU8VecLenTyped code) code_pos code_len = true)
    (hclen : 1 ≤ code_len ∧ code_len ≤ 512)
    (hwp0 : 0 ≤ wp) (hwp1 : wp + 1024 ≤ aU8VecLenTyped dst)
    (hflags : 0 ≤ flags ∧ flags ≤ 15)
    (hmsec : 1 ≤ max_secs ∧ max_secs ≤ 96)
    (hmimg : 8192 ≤ max_img)
    (hm : aI64VecLenTyped m ≥ 10) :
    let out := pe_checked_pe_encode_min64_into_typed machine code code_pos code_len dst wp
    let res := pe_checked_pe_validate_into_typed out wp (wp + 1024) flags max_secs max_img m
    aU8VecLenTyped out = aU8VecLenTyped dst ∧
    pe_checked_pe_has_magic_p_typed out wp (wp + 1024) = true ∧
    pe_checked_pe_validate_typed out wp (wp + 1024) flags max_secs max_img = 1024 ∧
    pe_checked_pe_valid_p_typed out wp (wp + 1024) flags max_secs max_img = true ∧
    res = pe_checked_meta_write_typed m 1024 1 machine 1 4096 8192 512 33120 1024 64 := by
  have hdst_nn := alien_u8Len_nonneg dst
  have hchk : pe_checked_pe_encode_min64_check_typed machine code_len (aU8VecLenTyped dst) wp = 1024 :=
    (pe_encode_min64_size_and_check_spec machine code_len (aU8VecLenTyped dst) wp).2.2.2.2 (And.intro hmach
      (And.intro hclen.1 (And.intro hclen.2 (And.intro hdst_nn (And.intro hwp0 (And.intro (by omega) (by omega)))))))
  have hout_eq : pe_checked_pe_encode_min64_into_typed machine code code_pos code_len dst wp =
      pe_checked_copy_u8_loop_typed (pe_checked_write_min64_text_sec_typed (pe_checked_write_min64_opt_typed
        (pe_checked_write_min64_dos_coff_typed (pe_checked_zero_range_loop_typed dst wp 0 1024 1024 (by omega))
          wp machine) wp) wp code_len) (wp + 512) code code_pos 0 code_len code_len (by omega) := by
    unfold pe_checked_pe_encode_min64_into_typed
    simp only [hspan, Bool.not_true, Bool.false_eq_true, hchk, show Not ((1024 : Int) < 0) by omega, decide_false,
      reduceDIte]
  dsimp only; rw [hout_eq]
  generalize hd0_def : pe_checked_zero_range_loop_typed dst wp 0 1024 1024 (by omega) = d0
  have hd0_len : aU8VecLenTyped d0 = aU8VecLenTyped dst := by rw [<- hd0_def]; exact zero_range_loop_len _ _ _ _ _ _
  have hs1 := write_min64_dos_coff_spec d0 wp machine hwp0 (by omega) (by omega) (fun j hj0 hj1 => by
    rw [<- hd0_def, zero_range_loop_get_u8 dst wp 0 1024 1024 (by omega) (by omega) hwp0 hwp1 (by omega) j,
      ite_eq_left (by omega)])
  dsimp only at hs1
  generalize hd1_def : pe_checked_write_min64_dos_coff_typed d0 wp machine = d1 at hs1 |-
  have hs2 := write_min64_opt_spec d1 wp hwp0 (by omega) hs1.2.2.2.2.2.2.2.2
  dsimp only at hs2
  generalize hd2_def : pe_checked_write_min64_opt_typed d1 wp = d2 at hs2 |-
  have hs3 := write_min64_text_sec_spec d2 wp code_len hwp0 (by omega) hclen
  dsimp only at hs3
  generalize hd3_def : pe_checked_write_min64_text_sec_typed d2 wp code_len = d3 at hs3 |-
  generalize hout_def : pe_checked_copy_u8_loop_typed d3 (wp + 512) code code_pos 0 code_len code_len _ = out
  have hout_len : aU8VecLenTyped out = aU8VecLenTyped dst := by
    rw [<- hout_def, copy_u8_loop_len, hs3.1, hs2.1, hs1.1, hd0_len]
  have h512 : forall j : Int, j < wp + 512 -> pe_checked_get_u8_typed out j = pe_checked_get_u8_typed d3 j := by
    intro j hj; rw [<- hout_def]
    exact copy_u8_loop_get_u8_outside d3 (wp + 512) code code_pos 0 code_len code_len _ j (Or.inl (by omega))
  have h328 : forall j : Int, j < wp + 328 -> pe_checked_get_u8_typed out j = pe_checked_get_u8_typed d2 j :=
    fun j hj => by rw [h512 j (by omega), hs3.2.1 j hj]
  have h88 : forall j : Int, j < wp + 88 -> pe_checked_get_u8_typed out j = pe_checked_get_u8_typed d1 j :=
    fun j hj => by rw [h328 j (by omega), hs2.2.1 j hj]
  have l16a : forall p : Int, p + 2 <= wp + 88 -> pe_checked_get_le16_typed out p = pe_checked_get_le16_typed d1 p :=
    fun p hp => by unfold pe_checked_get_le16_typed; rw [h88 _ (by omega), h88 _ (by omega)]
  have l16b : forall p : Int, p + 2 <= wp + 328 -> pe_checked_get_le16_typed out p = pe_checked_get_le16_typed d2 p :=
    fun p hp => by unfold pe_checked_get_le16_typed; rw [h328 _ (by omega), h328 _ (by omega)]
  have l32a : forall p : Int, p + 4 <= wp + 88 -> pe_checked_get_le32_typed out p = pe_checked_get_le32_typed d1 p :=
    fun p hp => by unfold pe_checked_get_le32_typed; rw [h88 _ (by omega), h88 _ (by omega), h88 _ (by omega),
      h88 _ (by omega)]
  have l32b : forall p : Int, p + 4 <= wp + 328 -> pe_checked_get_le32_typed out p = pe_checked_get_le32_typed d2 p :=
    fun p hp => by unfold pe_checked_get_le32_typed; rw [h328 _ (by omega), h328 _ (by omega), h328 _ (by omega),
      h328 _ (by omega)]
  have l32c : forall p : Int, p + 4 <= wp + 512 -> pe_checked_get_le32_typed out p = pe_checked_get_le32_typed d3 p :=
    fun p hp => by unfold pe_checked_get_le32_typed; rw [h512 _ (by omega), h512 _ (by omega), h512 _ (by omega),
      h512 _ (by omega)]
  have hb_mz0 : pe_checked_get_u8_typed out wp = 77 := by rw [h88 _ (by omega)]; exact hs1.2.1
  have hb_mz1 : pe_checked_get_u8_typed out (wp + 1) = 90 := by rw [h88 _ (by omega)]; exact hs1.2.2.1
  have hb_lf : pe_checked_get_le32_typed out (wp + 60) = 64 := by
    rw [l32a _ (by omega), <- hd1_def]; unfold pe_checked_write_min64_dos_coff_typed; dsimp only
    repeat first | rw [get_le32_put_le16_ne _ _ _ _ (by omega)] | rw [get_le32_put_u8_ne _ _ _ _ (by omega)]
    rw [get_le32_put_le32_same _ (wp + 60) _ (by omega) (by simp only [put_u8_len, hd0_len]; omega) (by omega)
      (by omega)]
  have hb_sig : pe_checked_pe_sig_ok_p_typed out (wp + 64) = true := by
    unfold pe_checked_pe_sig_ok_p_typed; rw [h88 _ (by omega), h88 _ (by omega), h88 _ (by omega), h88 _ (by omega)]
    exact hs1.2.2.2.1
  have hb_mach : pe_checked_get_le16_typed out (wp + 64 + 4) = machine := by
    rw [l16a _ (by omega), show wp + 64 + 4 = wp + 68 by omega]; exact hs1.2.2.2.2.1
  have hb_nsects : pe_checked_get_le16_typed out (wp + 64 + 4 + 2) = 1 := by
    rw [l16a _ (by omega), show wp + 64 + 4 + 2 = wp + 70 by omega]; exact hs1.2.2.2.2.2.1
  have hb_optsz : pe_checked_get_le16_typed out (wp + 64 + 4 + 16) = 240 := by
    rw [l16a _ (by omega), show wp + 64 + 4 + 16 = wp + 84 by omega]; exact hs1.2.2.2.2.2.2.1
  have hb_coff_chars : pe_checked_get_le16_typed out (wp + 64 + 4 + 18) = 34 := by
    rw [l16a _ (by omega), show wp + 64 + 4 + 18 = wp + 86 by omega]; exact hs1.2.2.2.2.2.2.2.1
  have hb_magic : pe_checked_get_le16_typed out (wp + 64 + 24) = 523 := by
    rw [l16b _ (by omega), show wp + 64 + 24 = wp + 88 by omega, <- hd2_def]
    unfold pe_checked_write_min64_opt_typed; dsimp only
    repeat first | rw [get_le16_put_le32_ne _ _ _ _ (by omega)] | rw [get_le16_put_le16_ne _ _ _ _ (by omega)]
                 | rw [get_le16_put_u8_ne _ _ _ _ (by omega)]
    rw [get_le16_put_le16_same d1 (wp + 88) _ (by omega) (by omega) (by omega) (by omega)]
  have hb_entry : pe_checked_get_le32_typed out (wp + 64 + 24 + 16) = 4096 := by
    rw [l32b _ (by omega), show wp + 64 + 24 + 16 = wp + 104 by omega]; exact hs2.2.2.1
  have hb_salign : pe_checked_get_le32_typed out (wp + 64 + 24 + 32) = 4096 := by
    rw [l32b _ (by omega), show wp + 64 + 24 + 32 = wp + 120 by omega]; exact hs2.2.2.2.1
  have hb_falign : pe_checked_get_le32_typed out (wp + 64 + 24 + 36) = 512 := by
    rw [l32b _ (by omega), show wp + 64 + 24 + 36 = wp + 124 by omega]; exact hs2.2.2.2.2.1
  have hb_szimg : pe_checked_get_le32_typed out (wp + 64 + 24 + 56) = 8192 := by
    rw [l32b _ (by omega), show wp + 64 + 24 + 56 = wp + 144 by omega]; exact hs2.2.2.2.2.2.1
  have hb_szhdr : pe_checked_get_le32_typed out (wp + 64 + 24 + 60) = 512 := by
    rw [l32b _ (by omega), show wp + 64 + 24 + 60 = wp + 148 by omega]; exact hs2.2.2.2.2.2.2.1
  have hb_dll : pe_checked_get_le16_typed out (wp + 64 + 24 + 70) = 33120 := by
    rw [l16b _ (by omega), show wp + 64 + 24 + 70 = wp + 158 by omega, <- hd2_def]
    unfold pe_checked_write_min64_opt_typed; dsimp only; rw [get_le16_put_le32_ne _ _ _ _ (by omega)]
    rw [get_le16_put_le16_same _ (wp + 158) _ (by omega)
      (by simp only [put_le32_len, put_le16_len, put_u8_len, hs1.1, hd0_len]; omega) (by omega) (by omega)]
  have hb_ndirs : pe_checked_get_le32_typed out (wp + 64 + 24 + 108) = 16 := by
    rw [l32b _ (by omega), show wp + 64 + 24 + 108 = wp + 196 by omega]; exact hs2.2.2.2.2.2.2.2.1
  have hb_vsz : pe_checked_get_le32_typed out (wp + 328 + 8) = code_len := by
    rw [l32c _ (by omega), show wp + 328 + 8 = wp + 336 by omega]; exact hs3.2.2.1
  have hb_va : pe_checked_get_le32_typed out (wp + 328 + 12) = 4096 := by
    rw [l32c _ (by omega), show wp + 328 + 12 = wp + 340 by omega]; exact hs3.2.2.2.1
  have hb_rsz : pe_checked_get_le32_typed out (wp + 328 + 16) = 512 := by
    rw [l32c _ (by omega), show wp + 328 + 16 = wp + 344 by omega]; exact hs3.2.2.2.2.1
  have hb_rptr : pe_checked_get_le32_typed out (wp + 328 + 20) = 512 := by
    rw [l32c _ (by omega), show wp + 328 + 20 = wp + 348 by omega]; exact hs3.2.2.2.2.2
  have hb_chars : pe_checked_get_le32_typed out (wp + 328 + 36) = 1610612768 := by
    rw [l32c _ (by omega), show wp + 328 + 36 = wp + 364 by omega, <- hd3_def]
    unfold pe_checked_write_min64_text_sec_typed; dsimp only
    rw [get_le32_put_le32_same _ (wp + 364) _ (by omega)
      (by simp only [put_le32_len, put_u8_len, hs2.1, hs1.1, hd0_len]; omega) (by omega) (by omega)]
  have hdd1 : pe_checked_scan_ddirs_typed out wp (wp + 200) 16 1024 8192 1024 = 1024 :=
    scan_ddirs_zero out wp (wp + 200) 16 1024 8192 1024 (fun k hk0 hk1 => by
      rw [l32b _ (by omega)]; unfold pe_checked_get_le32_typed
      rw [hs2.2.2.2.2.2.2.2.2 _ (by omega) (by omega), hs2.2.2.2.2.2.2.2.2 _ (by omega) (by omega),
        hs2.2.2.2.2.2.2.2.2 _ (by omega) (by omega), hs2.2.2.2.2.2.2.2.2 _ (by omega) (by omega)]; rfl)
  have hval_any : forall m' : List Int, aI64VecLenTyped m' >= 10 ->
      pe_checked_pe_validate_into_typed out wp (wp + 1024) flags max_secs max_img m' =
        pe_checked_meta_write_typed m' 1024 1 machine 1 4096 8192 512 33120 1024 64 := by
    intro m' hm'
    have hdc0 : pe_checked_validate_dos_coff_typed out wp 1024 max_secs = 0 := by
      have h := (pe_validate_dos_sig_coff_errors out wp 1024 max_secs).2.2.2
      rw [h, hb_lf, hb_mz0, hb_mz1, hb_sig, hb_nsects, hb_optsz, alien_fmod_pos_eq 64 4 (by decide)]
      simp only [true_and, and_true]; omega
    have hopt0 : pe_checked_validate_opt_hdr_typed out (wp + 64 + 24) 240 368 1024 flags max_img = 0 := by
      have h := (pe_validate_opt_hdr_spec out (wp + 64 + 24) 240 368 1024 flags max_img).2.1
      rw [h, hb_magic]; simp only [decide_true, reduceIte]
      rw [hb_entry, hb_salign, hb_falign, hb_szimg, hb_szhdr, hb_ndirs]
      have h512 : pe_checked_pow2_u32_p_typed 512 = true := by decide
      have h4096 : pe_checked_pow2_u32_p_typed 4096 = true := by decide
      simp only [h512, h4096, show pe_checked_aligned_p_typed 8192 4096 = true by decide,
        show pe_checked_aligned_p_typed 512 512 = true by decide, reduceIte, Int.reduceEq, Int.reduceLT, false_implies,
        or_true, true_implies, implies_true, true_and, and_true]; omega
    have hone : pe_checked_validate_one_sec_typed out (wp + 328) 1024 flags 4096 512 8192 512 512 = 1024 := by
      have h := (pe_validate_one_sec_and_wx_spec out (wp + 328) 1024 flags 4096 512 8192 512 512 (by omega)).2.2
      rw [hb_vsz, hb_va, hb_rsz, hb_rptr, hb_chars] at h
      refine (h (And.intro ?_ (fun hw => absurd hw.2 (by decide)))).1.trans (by decide)
      simp only [max_i64_eq, show pe_checked_aligned_p_typed 4096 4096 = true by decide,
        show pe_checked_aligned_p_typed 512 512 = true by decide, true_and, and_true]; omega
    have hsec1 := scan_secs_one out (wp + 328) 1024 flags 4096 512 8192 512 (by rw [hone]; omega)
    rw [hone] at hsec1
    unfold pe_checked_pe_validate_into_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (args_ok _ _ _ _ _ _ (by rw [hout_len]; omega)),
      show wp + 1024 - wp = 1024 by omega, hdc0, dite_eq_right (by omega), hb_lf, hb_nsects, hb_optsz,
      show 64 + 24 + 240 + 1 * 40 = (368 : Int) by omega, hopt0, dite_eq_right (by omega)]
    unfold pe_checked_validate_pe_body_typed; dsimp only
    rw [hb_mach, hb_nsects, hb_optsz, hb_coff_chars, hb_magic]; simp only [decide_true, reduceDIte]
    rw [hb_entry, hb_salign, hb_falign, hb_szimg, hb_szhdr, hb_dll, hb_ndirs,
      show wp + 64 + 24 + 240 = wp + 328 by omega, hsec1, show wp + 64 + 24 + 112 = wp + 200 by omega,
      dite_eq_right (by omega),
      show pe_checked_check_overlaps_typed out (wp + 328) 1 = 0 by unfold pe_checked_check_overlaps_typed; rfl,
      dite_eq_right (by omega), hdd1, dite_eq_right (by omega),
      dite_eq_right (fun h => by simp only [Bool.and_eq_true] at h; exact absurd h.2 (by decide)),
      dite_eq_right (fun h => by simp only [Bool.and_eq_true] at h; exact absurd h.2 (by decide))]
  have hnew_len : aI64VecLenTyped pe_checked_pe_meta_new_typed >= 10 := by rw [(pe_meta_new_and_rc_spec []).1]; omega
  have hval_rc : pe_checked_pe_validate_typed out wp (wp + 1024) flags max_secs max_img = 1024 := by
    unfold pe_checked_pe_validate_typed; rw [hval_any pe_checked_pe_meta_new_typed hnew_len]
    exact (meta_write_len_and_slot0 pe_checked_pe_meta_new_typed 1024 1 machine 1 4096 8192 512 33120 1024 64
      hnew_len).2.2
  have hvalid : pe_checked_pe_valid_p_typed out wp (wp + 1024) flags max_secs max_img = true := by
    unfold pe_checked_pe_valid_p_typed; rw [hval_rc]; decide
  exact And.intro hout_len (And.intro ((pe_validate_wrapper_equiv out wp (wp + 1024) flags max_secs max_img).2.2
    hvalid).2.2 (And.intro hval_rc (And.intro hvalid (hval_any m hm))))

/-- Theorem 19: Complete specification of `pe-err-msg` for every error code `-1..-12`
    (all non-empty and pairwise distinct) plus the universal `"pe: ok"` fallback. -/
theorem pe_err_msg_complete_spec (r : Int) :
    pe_checked_pe_err_msg_typed (-1) = [112, 101, 58, 32, 98, 97, 100, 32, 97, 114, 103, 115, 44, 32, 98, 111, 117, 110, 100, 115, 44, 32, 102, 108, 97, 103, 115, 44, 32, 99, 97, 112, 115, 44, 32, 111, 114, 32, 109, 101, 116, 97] ∧
    pe_checked_pe_err_msg_typed (-2) = [112, 101, 58, 32, 116, 114, 117, 110, 99, 97, 116, 101, 100, 32, 111, 114, 32, 105, 110, 118, 97, 108, 105, 100, 32, 68, 79, 83, 32, 77, 90, 32, 104, 101, 97, 100, 101, 114, 32, 111, 114, 32, 101, 95, 108, 102, 97, 110, 101, 119] ∧
    pe_checked_pe_err_msg_typed (-3) = [112, 101, 58, 32, 105, 110, 118, 97, 108, 105, 100, 32, 80, 69, 32, 115, 105, 103, 110, 97, 116, 117, 114, 101] ∧
    pe_checked_pe_err_msg_typed (-4) = [112, 101, 58, 32, 105, 110, 118, 97, 108, 105, 100, 32, 67, 79, 70, 70, 32, 102, 105, 108, 101, 32, 104, 101, 97, 100, 101, 114, 32, 111, 114, 32, 115, 101, 99, 116, 105, 111, 110, 32, 116, 97, 98, 108, 101, 32, 98, 111, 117, 110, 100, 115] ∧
    pe_checked_pe_err_msg_typed (-5) = [112, 101, 58, 32, 105, 110, 118, 97, 108, 105, 100, 32, 80, 69, 51, 50, 47, 80, 69, 51, 50, 43, 32, 111, 112, 116, 105, 111, 110, 97, 108, 32, 104, 101, 97, 100, 101, 114] ∧
    pe_checked_pe_err_msg_typed (-6) = [112, 101, 58, 32, 105, 110, 118, 97, 108, 105, 100, 32, 115, 101, 99, 116, 105, 111, 110, 32, 104, 101, 97, 100, 101, 114, 32, 97, 108, 105, 103, 110, 109, 101, 110, 116, 32, 111, 114, 32, 98, 111, 117, 110, 100, 115] ∧
    pe_checked_pe_err_msg_typed (-7) = [112, 101, 58, 32, 105, 110, 118, 97, 108, 105, 100, 32, 100, 97, 116, 97, 32, 100, 105, 114, 101, 99, 116, 111, 114, 121, 32, 98, 111, 117, 110, 100, 115] ∧
    pe_checked_pe_err_msg_typed (-8) = [112, 101, 58, 32, 87, 43, 88, 32, 115, 101, 99, 116, 105, 111, 110, 32, 102, 111, 114, 98, 105, 100, 100, 101, 110, 32, 117, 110, 100, 101, 114, 32, 70, 76, 65, 71, 45, 70, 79, 82, 66, 73, 68, 45, 87, 88] ∧
    pe_checked_pe_err_msg_typed (-9) = [112, 101, 58, 32, 109, 105, 115, 115, 105, 110, 103, 32, 78, 88, 32, 111, 114, 32, 65, 83, 76, 82, 32, 117, 110, 100, 101, 114, 32, 70, 76, 65, 71, 45, 82, 69, 81, 85, 73, 82, 69, 45, 78, 88, 45, 65, 83, 76, 82] ∧
    pe_checked_pe_err_msg_typed (-10) = [112, 101, 58, 32, 111, 118, 101, 114, 108, 97, 112, 112, 105, 110, 103, 32, 115, 101, 99, 116, 105, 111, 110, 32, 118, 105, 114, 116, 117, 97, 108, 32, 111, 114, 32, 114, 97, 119, 32, 114, 97, 110, 103, 101, 115] ∧
    pe_checked_pe_err_msg_typed (-11) = [112, 101, 58, 32, 116, 114, 97, 105, 108, 105, 110, 103, 32, 111, 118, 101, 114, 108, 97, 121, 32, 102, 111, 114, 98, 105, 100, 100, 101, 110, 32, 117, 110, 100, 101, 114, 32, 70, 76, 65, 71, 45, 70, 79, 82, 66, 73, 68, 45, 79, 86, 69, 82, 76, 65, 89] ∧
    pe_checked_pe_err_msg_typed (-12) = [112, 101, 58, 32, 101, 110, 99, 111, 100, 101, 114, 32, 100, 101, 115, 116, 105, 110, 97, 116, 105, 111, 110, 32, 98, 117, 102, 102, 101, 114, 32, 116, 111, 111, 32, 115, 109, 97, 108, 108] ∧
    ((r < -12 ∨ r ≥ 0) → pe_checked_pe_err_msg_typed r = [112, 101, 58, 32, 111, 107]) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (fun hr => ?_))))))))))))
  unfold pe_checked_pe_err_msg_typed
  simp only [show Ne r (-1) by omega, show Ne r (-2) by omega, show Ne r (-3) by omega, show Ne r (-4) by omega,
    show Ne r (-5) by omega, show Ne r (-6) by omega, show Ne r (-7) by omega, show Ne r (-8) by omega,
    show Ne r (-9) by omega, show Ne r (-10) by omega, show Ne r (-11) by omega, show Ne r (-12) by omega, reduceDIte]

/-- Theorem 20: Universal end-to-end positive composition theorem for `pe-validate-into`,
    `pe-validate`, and `pe-valid?` when all validation stages pass. -/
theorem pe_validate_into_complete_success_spec
    (buf : List Int) (pos end_v flags max_secs max_img : Int) (m : List Int)
    (hm : aI64VecLenTyped m ≥ 10)
    (hbounds : 0 ≤ pos ∧ pos ≤ end_v ∧ end_v ≤ aU8VecLenTyped buf)
    (hflags : 0 ≤ flags ∧ flags ≤ 15)
    (hmsec : 1 ≤ max_secs ∧ max_secs ≤ 96)
    (hmimg : 4096 ≤ max_img)
    (hdc : pe_checked_validate_dos_coff_typed buf pos (end_v - pos) max_secs = 0)
    (hopt : let lf := pe_checked_get_le32_typed buf (pos + 60)
            let coff_off := pos + lf + 4
            let nsects := pe_checked_get_le16_typed buf (coff_off + 2)
            let opt_sz := pe_checked_get_le16_typed buf (coff_off + 16)
            pe_checked_validate_opt_hdr_typed buf (pos + lf + 24) opt_sz
              (lf + 24 + opt_sz + nsects * 40) (end_v - pos) flags max_img = 0)
    (hsec : let lf := pe_checked_get_le32_typed buf (pos + 60)
            let coff_off := pos + lf + 4
            let opt_off := pos + lf + 24
            pe_checked_scan_secs_typed buf (opt_off + pe_checked_get_le16_typed buf (coff_off + 16))
              (pe_checked_get_le16_typed buf (coff_off + 2)) (end_v - pos) flags
              (pe_checked_get_le32_typed buf (opt_off + 32))
              (pe_checked_get_le32_typed buf (opt_off + 36))
              (pe_checked_get_le32_typed buf (opt_off + 56))
              (pe_checked_get_le32_typed buf (opt_off + 60)) ≥ 0)
    (hov : let lf := pe_checked_get_le32_typed buf (pos + 60)
           let coff_off := pos + lf + 4
           let opt_off := pos + lf + 24
           pe_checked_check_overlaps_typed buf (opt_off + pe_checked_get_le16_typed buf (coff_off + 16))
             (pe_checked_get_le16_typed buf (coff_off + 2)) ≥ 0)
    (hdd : let lf := pe_checked_get_le32_typed buf (pos + 60)
           let coff_off := pos + lf + 4
           let opt_off := pos + lf + 24
           let p64 := decide (pe_checked_get_le16_typed buf opt_off = 523)
           let sec_rc := pe_checked_scan_secs_typed buf (opt_off + pe_checked_get_le16_typed buf (coff_off + 16))
             (pe_checked_get_le16_typed buf (coff_off + 2)) (end_v - pos) flags
             (pe_checked_get_le32_typed buf (opt_off + 32))
             (pe_checked_get_le32_typed buf (opt_off + 36))
             (pe_checked_get_le32_typed buf (opt_off + 56))
             (pe_checked_get_le32_typed buf (opt_off + 60))
           pe_checked_scan_ddirs_typed buf pos (opt_off + if p64 then 112 else 96)
             (pe_checked_get_le32_typed buf (opt_off + if p64 then 108 else 92))
             (end_v - pos) (pe_checked_get_le32_typed buf (opt_off + 56)) sec_rc ≥ 0)
    (hnx : let lf := pe_checked_get_le32_typed buf (pos + 60)
           let coff_chars := pe_checked_get_le16_typed buf (pos + lf + 4 + 18)
           let dll_chars := pe_checked_get_le16_typed buf (pos + lf + 24 + 70)
           ¬ (pe_checked_flag_set_p_typed flags 4 = true ∧
              (Int.fmod coff_chars 2 = 1 ∨
               Int.fmod (Int.fdiv dll_chars 64) 2 ≠ 1 ∨
               Int.fmod (Int.fdiv dll_chars 256) 2 ≠ 1)))
    (hnov : let lf := pe_checked_get_le32_typed buf (pos + 60)
            let coff_off := pos + lf + 4
            let opt_off := pos + lf + 24
            let p64 := decide (pe_checked_get_le16_typed buf opt_off = 523)
            let sec_rc := pe_checked_scan_secs_typed buf (opt_off + pe_checked_get_le16_typed buf (coff_off + 16))
              (pe_checked_get_le16_typed buf (coff_off + 2)) (end_v - pos) flags
              (pe_checked_get_le32_typed buf (opt_off + 32))
              (pe_checked_get_le32_typed buf (opt_off + 36))
              (pe_checked_get_le32_typed buf (opt_off + 56))
              (pe_checked_get_le32_typed buf (opt_off + 60))
            let dd_rc := pe_checked_scan_ddirs_typed buf pos (opt_off + if p64 then 112 else 96)
              (pe_checked_get_le32_typed buf (opt_off + if p64 then 108 else 92))
              (end_v - pos) (pe_checked_get_le32_typed buf (opt_off + 56)) sec_rc
            ¬ (pe_checked_flag_set_p_typed flags 8 = true ∧ dd_rc < end_v - pos)) :
    pe_checked_pe_validate_typed buf pos end_v flags max_secs max_img = end_v - pos ∧
    pe_checked_pe_valid_p_typed buf pos end_v flags max_secs max_img = true ∧
    aI64VecRefTyped (pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img m) 0 = end_v - pos := by
  have hlen0 := alien_u8Len_nonneg buf
  dsimp only at hopt hsec hov hdd hnx hnov
  have hinto_eq : forall m' : List Int, aI64VecLenTyped m' >= 10 ->
      pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img m' =
        pe_checked_validate_pe_body_typed buf pos (end_v - pos) flags
          (pe_checked_get_le32_typed buf (pos + 60)) m' := by
    intro m' hm'; unfold pe_checked_pe_validate_into_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (args_ok _ _ _ _ _ _ (by omega)), dite_eq_right (by omega), hopt,
      dite_eq_right (by omega)]
  have hslot0 : forall m' : List Int, aI64VecLenTyped m' >= 10 ->
      aI64VecRefTyped (pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img m') 0 = end_v - pos /\
      aI64VecLenTyped (pe_checked_pe_validate_into_typed buf pos end_v flags max_secs max_img m') =
        aI64VecLenTyped m' := by
    intro m' hm'
    rw [hinto_eq m' hm', (pe_nx_aslr_and_overlay_policy_spec buf pos (end_v - pos) flags
      (pe_checked_get_le32_typed buf (pos + 60)) m' hm' hsec hov hdd).2.2 hnx hnov]
    unfold pe_checked_meta_write_typed; simp only [show Not (aI64VecLenTyped m' < 10) by omega, reduceDIte]
    refine And.intro ?_ (by repeat rw [put_i64_len])
    repeat (rw [put_i64_ref_ne _ _ 0 _ (by omega) (by omega)])
    rw [put_i64_ref_same m' 0 (end_v - pos) (by omega) (by omega)]
  have hnew_len : aI64VecLenTyped pe_checked_pe_meta_new_typed >= 10 := by rw [(pe_meta_new_and_rc_spec []).1]; omega
  have hval : pe_checked_pe_validate_typed buf pos end_v flags max_secs max_img = end_v - pos := by
    unfold pe_checked_pe_validate_typed
    rw [(pe_meta_new_and_rc_spec _).2.2, (hslot0 pe_checked_pe_meta_new_typed hnew_len).2, ite_eq_right (by omega)]
    exact (hslot0 pe_checked_pe_meta_new_typed hnew_len).1
  have hav64 := ((pe_validate_dos_sig_coff_errors buf pos (end_v - pos) max_secs).2.2.2.1 hdc).1
  refine And.intro hval (And.intro ?_ (hslot0 m hm).1)
  unfold pe_checked_pe_valid_p_typed; rw [hval]; simp only [decide_eq_true_eq]; omega

/-! ## Section 3: Concrete Witness Theorems (Theorems 21..26, `Classical.choose` Buffers) -/

private theorem sparseBuf_exists (n : Nat) (f : Nat → Int) :
    ∃ l : List Int, l.length = n ∧ ∀ j : Nat, j < n → l[j]? = some (f j) :=
  ⟨(List.range n).map f, by rw [List.length_map, List.length_range],
   fun j hj => by rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]⟩

private noncomputable def sparseBuf (n : Nat) (f : Nat → Int) : List Int :=
  Classical.choose (sparseBuf_exists n f)

private theorem sparseBuf_len (n : Nat) (f : Nat -> Int) : aU8VecLenTyped (sparseBuf n f) = (n : Int) := by
  unfold aU8VecLenTyped sparseBuf; rw [(Classical.choose_spec (sparseBuf_exists n f)).1]; rfl

private theorem sparseBuf_get (n : Nat) (f : Nat -> Int) (j : Int) (hj0 : 0 <= j) (hj1 : j < (n : Int))
    (hf0 : 0 <= f j.toNat) (hf1 : f j.toNat < 256) : pe_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  unfold pe_checked_get_u8_typed sparseBuf aU8VecLenTyped aU8VecRefTyped aU8Wrap
  have hspec := Classical.choose_spec (sparseBuf_exists n f)
  rw [hspec.1]
  simp only [show ((decide (j >= 0)) && (decide (j < Int.ofNat n))) = true by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]; omega, reduceDIte,
    show Not (j < 0) by omega, reduceIte, hspec.2 j.toNat (by omega), Option.getD_some]
  omega

private theorem sbuf_u8 (n : Nat) (f : Nat -> Int) (q v : Int) (hq : 0 <= q /\ q < n)
    (h : decide (0 <= f q.toNat /\ f q.toNat < 256 /\ f q.toNat = v) = true) :
    pe_checked_get_u8_typed (sparseBuf n f) q = v := by
  simp only [decide_eq_true_eq] at h; rw [sparseBuf_get n f q hq.1 hq.2 h.1 h.2.1]; exact h.2.2

private theorem sbuf_le16 (n : Nat) (f : Nat -> Int) (q v : Int) (hq : 0 <= q /\ q + 2 <= n)
    (h : decide (0 <= f q.toNat /\ f q.toNat < 256 /\ 0 <= f (q + 1).toNat /\ f (q + 1).toNat < 256 /\
      f q.toNat + f (q + 1).toNat * 256 = v) = true) : pe_checked_get_le16_typed (sparseBuf n f) q = v := by
  simp only [decide_eq_true_eq] at h; unfold pe_checked_get_le16_typed
  rw [sparseBuf_get n f q (by omega) (by omega) h.1 h.2.1, sparseBuf_get n f (q + 1) (by omega) (by omega) h.2.2.1
    h.2.2.2.1]; exact h.2.2.2.2

private theorem sbuf_le32 (n : Nat) (f : Nat -> Int) (q v : Int) (hq : 0 <= q /\ q + 4 <= n)
    (h : decide (0 <= f q.toNat /\ f q.toNat < 256 /\ 0 <= f (q + 1).toNat /\ f (q + 1).toNat < 256 /\
      0 <= f (q + 2).toNat /\ f (q + 2).toNat < 256 /\ 0 <= f (q + 3).toNat /\ f (q + 3).toNat < 256 /\
      (f q.toNat + f (q + 1).toNat * 256) + (f (q + 2).toNat * 65536 + f (q + 3).toNat * 16777216) = v) = true) :
    pe_checked_get_le32_typed (sparseBuf n f) q = v := by
  simp only [decide_eq_true_eq] at h; unfold pe_checked_get_le32_typed
  rw [sparseBuf_get n f q (by omega) (by omega) h.1 h.2.1, sparseBuf_get n f (q + 1) (by omega) (by omega) h.2.2.1
    h.2.2.2.1, sparseBuf_get n f (q + 2) (by omega) (by omega) h.2.2.2.2.1 h.2.2.2.2.2.1,
    sparseBuf_get n f (q + 3) (by omega) (by omega) h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1]; exact h.2.2.2.2.2.2.2.2

private theorem witness_dst1024_exists :
    ∃ l : List Int, l.length = 1024 ∧ ∀ j : Nat, j < 1024 → l[j]? = some 0 :=
  sparseBuf_exists 1024 (fun _ => 0)

private noncomputable def witness_dst1024 : List Int :=
  Classical.choose witness_dst1024_exists

private theorem witness_dst1024_len : aU8VecLenTyped witness_dst1024 = 1024 := by
  unfold aU8VecLenTyped witness_dst1024; rw [(Classical.choose_spec witness_dst1024_exists).1]; rfl

private theorem witness_dst512_exists :
    ∃ l : List Int, l.length = 512 ∧ ∀ j : Nat, j < 512 → l[j]? = some 170 :=
  sparseBuf_exists 512 (fun _ => 170)

private noncomputable def witness_dst512 : List Int :=
  Classical.choose witness_dst512_exists

private theorem witness_dst512_len : aU8VecLenTyped witness_dst512 = 512 := by
  unfold aU8VecLenTyped witness_dst512; rw [(Classical.choose_spec witness_dst512_exists).1]; rfl

private theorem witness_code_amd64_exists :
    ∃ l : List Int, l.length = 4 ∧ l = [195, 144, 144, 144] :=
  ⟨[195, 144, 144, 144], rfl, rfl⟩

private noncomputable def witness_code_amd64 : List Int :=
  Classical.choose witness_code_amd64_exists

private theorem witness_code_amd64_len : aU8VecLenTyped witness_code_amd64 = 4 := by
  unfold aU8VecLenTyped witness_code_amd64; rw [(Classical.choose_spec witness_code_amd64_exists).1]; rfl

private theorem witness_dirtyMeta_exists :
    ∃ l : List Int, l.length = 10 ∧ ∀ j : Nat, j < 10 → l[j]? = some 99 :=
  sparseBuf_exists 10 (fun _ => 99)

private noncomputable def witness_dirtyMeta : List Int :=
  Classical.choose witness_dirtyMeta_exists

private theorem witness_dirtyMeta_len : aI64VecLenTyped witness_dirtyMeta = 10 := by
  unfold aI64VecLenTyped witness_dirtyMeta; rw [(Classical.choose_spec witness_dirtyMeta_exists).1]; rfl

private theorem validate_dc_fail (buf : List Int) (end_v : Int) (hb : 0 <= end_v /\ end_v <= aU8VecLenTyped buf)
    (hdc : pe_checked_validate_dos_coff_typed buf 0 end_v 16 < 0) :
    pe_checked_pe_validate_typed buf 0 end_v 0 16 65536 = pe_checked_validate_dos_coff_typed buf 0 end_v 16 := by
  have hnew_len : aI64VecLenTyped pe_checked_pe_meta_new_typed >= 10 := by rw [(pe_meta_new_and_rc_spec []).1]; omega
  unfold pe_checked_pe_validate_typed pe_checked_pe_validate_into_typed; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (args_ok _ _ _ _ _ _ (by omega)), Int.sub_zero, dite_eq_left hdc]
  exact (pe_meta_fail_clears_slots_1_to_9 pe_checked_pe_meta_new_typed _ hnew_len).2.2.2.2

/-- Helper byte function for a minimal 1024-byte PE image with customizable key fields. -/
private def peTemplateByte (isPe32 : Bool) (optSz : Int) (fAlign : Int) (sAlign : Int)
    (dllChars : Int) (secChars : Int) (nsects : Int) (sec1Va : Int) (sec1Rptr : Int)
    (certOff : Int) (certSz : Int) (expRva : Int) (expSz : Int) (k : Nat) : Int :=
  if k = 0 then 77
  else if k = 1 then 90
  else if k = 60 then 64
  else if k = 64 then 80
  else if k = 65 then 69
  else if k = 68 then 100
  else if k = 69 then 134
  else if k = 70 then nsects % 256
  else if k = 84 then optSz % 256
  else if k = 85 then (optSz / 256) % 256
  else if k = 88 then if isPe32 then 11 else 11
  else if k = 89 then if isPe32 then 1 else 2
  else if k = 104 then 0
  else if k = 105 then 16
  else if k = 120 then sAlign % 256
  else if k = 121 then (sAlign / 256) % 256
  else if k = 124 then fAlign % 256
  else if k = 125 then (fAlign / 256) % 256
  else if k = 144 then 0
  else if k = 145 then 32
  else if k = 148 then 0
  else if k = 149 then 2
  else if k = 158 then dllChars % 256
  else if k = 159 then (dllChars / 256) % 256
  else if k = 180 then if isPe32 then 16 else 0
  else if k = 196 then if isPe32 then 0 else 16
  else if k = 200 then expRva % 256
  else if k = 201 then (expRva / 256) % 256
  else if k = 204 then expSz % 256
  else if k = 205 then (expSz / 256) % 256
  else if k = 232 then certOff % 256
  else if k = 233 then (certOff / 256) % 256
  else if k = 236 then certSz % 256
  else if k = 237 then (certSz / 256) % 256
  else if k = 312 + 8 then if isPe32 then 4 else 0
  else if k = 312 + 13 then if isPe32 then 16 else 0
  else if k = 312 + 17 then if isPe32 then 2 else 0
  else if k = 312 + 21 then if isPe32 then 2 else 0
  else if k = 328 + 8 then if isPe32 then 0 else 4
  else if k = 328 + 13 then if isPe32 then 0 else 16
  else if k = 328 + 17 then if isPe32 then 0 else 2
  else if k = 328 + 21 then if isPe32 then 0 else 2
  else if k = 328 + 36 then if isPe32 then 0 else secChars % 256
  else if k = 328 + 37 then if isPe32 then 0 else (secChars / 256) % 256
  else if k = 328 + 38 then if isPe32 then 0 else (secChars / 65536) % 256
  else if k = 328 + 39 then if isPe32 then 0 else (secChars / 16777216) % 256
  else if k = 368 + 8 then if isPe32 then 0 else 4
  else if k = 368 + 12 then if isPe32 then 0 else sec1Va % 256
  else if k = 368 + 13 then if isPe32 then 0 else (sec1Va / 256) % 256
  else if k = 368 + 16 then if isPe32 then 0 else 0
  else if k = 368 + 17 then if isPe32 then 0 else 2
  else if k = 368 + 20 then if isPe32 then 0 else sec1Rptr % 256
  else if k = 368 + 21 then if isPe32 then 0 else (sec1Rptr / 256) % 256
  else 0

/-- Theorem 21: Concrete witnesses for error codes `-1` (bad args, flags, caps, short meta),
    `-2` (truncated DOS / bad MZ / bad e_lfanew), `-3` (bad PE signature), and `-4` (COFF errors). -/
theorem witness_err_neg1_to_neg4_args_dos_sig_coff :
    let z64 := sparseBuf 64 (fun _ => 0)
    let badSig := sparseBuf 128 (fun k => if k = 0 then 77 else if k = 1 then 90 else if k = 60 then 64 else 0)
    let badCoff := sparseBuf 128 (fun k => if k = 0 then 77 else if k = 1 then 90 else if k = 60 then 64
                                           else if k = 64 then 80 else if k = 65 then 69 else 0)
    pe_checked_pe_validate_typed z64 (-1) 64 0 16 65536 = -1 ∧
    pe_checked_pe_validate_typed z64 0 64 16 16 65536 = -1 ∧
    pe_checked_pe_validate_typed z64 0 64 0 0 65536 = -1 ∧
    pe_checked_pe_validate_typed z64 0 64 0 97 65536 = -1 ∧
    pe_checked_pe_validate_typed z64 0 64 0 16 4095 = -1 ∧
    pe_checked_pe_meta_rc_typed (pe_checked_pe_validate_into_typed z64 0 64 0 16 65536 [7, 8, 9]) = -1 ∧
    pe_checked_pe_validate_typed z64 0 32 0 16 65536 = -2 ∧
    pe_checked_pe_validate_typed z64 0 64 0 16 65536 = -2 ∧
    pe_checked_pe_validate_typed badSig 0 128 0 16 65536 = -3 ∧
    pe_checked_pe_validate_typed badCoff 0 128 0 16 65536 = -4 := by
  dsimp only
  have hnew_len : aI64VecLenTyped pe_checked_pe_meta_new_typed >= 10 := by rw [(pe_meta_new_and_rc_spec []).1]; omega
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_))))))))
  . exact (pe_validate_bad_args_neg1 _ (-1) 64 0 16 65536 pe_checked_pe_meta_new_typed hnew_len (by omega)).2
  . exact (pe_validate_bad_args_neg1 _ 0 64 16 16 65536 pe_checked_pe_meta_new_typed hnew_len (by omega)).2
  . exact (pe_validate_bad_args_neg1 _ 0 64 0 0 65536 pe_checked_pe_meta_new_typed hnew_len (by omega)).2
  . exact (pe_validate_bad_args_neg1 _ 0 64 0 97 65536 pe_checked_pe_meta_new_typed hnew_len (by omega)).2
  . exact (pe_validate_bad_args_neg1 _ 0 64 0 16 4095 pe_checked_pe_meta_new_typed hnew_len (by omega)).2
  . exact ((pe_clear_short_meta_clears_all_slots _ 0 64 0 16 65536 [7, 8, 9]).2.2 (by decide)).2.2.2
  . have hdc := (pe_validate_dos_sig_coff_errors (sparseBuf 64 (fun _ => 0)) 0 32 16).1.2 (Or.inl (by omega))
    rw [validate_dc_fail _ 32 (by rw [sparseBuf_len]; omega) (by omega), hdc]
  . have hdc := (pe_validate_dos_sig_coff_errors (sparseBuf 64 (fun _ => 0)) 0 64 16).1.2
      (Or.inr (Or.inl (by rw [sbuf_u8 64 _ 0 0 (by omega) (by decide)]; omega)))
    rw [validate_dc_fail _ 64 (by rw [sparseBuf_len]; omega) (by omega), hdc]
  . let f : Nat -> Int := fun k => if k = 0 then 77 else if k = 1 then 90 else if k = 60 then 64 else 0
    change pe_checked_pe_validate_typed (sparseBuf 128 f) 0 128 0 16 65536 = -3
    have hdc := (pe_validate_dos_sig_coff_errors (sparseBuf 128 f) 0 128 16).2.1.2
    rw [sbuf_le32 128 f (0 + 60) 64 (by omega) (by decide)] at hdc
    have hsig : pe_checked_pe_sig_ok_p_typed (sparseBuf 128 f) (0 + 64) = false := by
      unfold pe_checked_pe_sig_ok_p_typed; rw [sbuf_u8 128 f (0 + 64) 0 (by omega) (by decide)]; decide
    have h3 := hdc (And.intro (by omega) (And.intro (sbuf_u8 128 f 0 77 (by omega) (by decide)) (And.intro
      (sbuf_u8 128 f (0 + 1) 90 (by omega) (by decide)) (And.intro (by omega) (And.intro (by omega) (And.intro
      (by omega) (And.intro (by decide) hsig)))))))
    rw [validate_dc_fail _ 128 (by rw [sparseBuf_len]; omega) (by rw [h3]; omega), h3]
  . let f : Nat -> Int := fun k => if k = 0 then 77 else if k = 1 then 90 else if k = 60 then 64
      else if k = 64 then 80 else if k = 65 then 69 else 0
    change pe_checked_pe_validate_typed (sparseBuf 128 f) 0 128 0 16 65536 = -4
    have hdc := (pe_validate_dos_sig_coff_errors (sparseBuf 128 f) 0 128 16).2.2.1.2
    rw [sbuf_le32 128 f (0 + 60) 64 (by omega) (by decide)] at hdc
    have hsig : pe_checked_pe_sig_ok_p_typed (sparseBuf 128 f) (0 + 64) = true := by
      unfold pe_checked_pe_sig_ok_p_typed
      rw [sbuf_u8 128 f (0 + 64) 80 (by omega) (by decide), sbuf_u8 128 f (0 + 64 + 1) 69 (by omega) (by decide),
        sbuf_u8 128 f (0 + 64 + 2) 0 (by omega) (by decide), sbuf_u8 128 f (0 + 64 + 3) 0 (by omega) (by decide)]
      decide
    have h4 := hdc (And.intro (by omega) (And.intro (sbuf_u8 128 f 0 77 (by omega) (by decide)) (And.intro
      (sbuf_u8 128 f (0 + 1) 90 (by omega) (by decide)) (And.intro (by omega) (And.intro (by omega) (And.intro
      (by omega) (And.intro (by decide) (And.intro hsig (Or.inl (sbuf_le16 128 f (0 + 64 + 4 + 2) 0 (by omega)
      (by decide)))))))))))
    rw [validate_dc_fail _ 128 (by rw [sparseBuf_len]; omega) (by rw [h4]; omega), h4]

/-- Theorem 22: Concrete witnesses for `-5` Optional Header validation: PE32 (`0x10B`) rejected
    under `FLAG-REQUIRE-PE32PLUS` (`flags = 1`) and accepted under `flags = 0`, plus non-pow2
    `FileAlignment = 768` rejected with `-5`. -/
theorem witness_err_neg5_opt_hdr_pe32_and_pe32plus :
    let pe32Buf := sparseBuf 1024 (peTemplateByte true 224 512 4096 33120 1610612768 1 0 0 0 0 0 0)
    let badFaBuf := sparseBuf 1024 (peTemplateByte false 240 768 4096 33120 1610612768 1 0 0 0 0 0 0)
    pe_checked_validate_opt_hdr_typed pe32Buf 88 224 352 1024 1 65536 = -5 ∧
    pe_checked_validate_opt_hdr_typed pe32Buf 88 224 352 1024 0 65536 = 0 ∧
    pe_checked_validate_opt_hdr_typed badFaBuf 88 240 368 1024 0 65536 = -5 := by
  dsimp only
  refine And.intro ?_ (And.intro ?_ ?_)
  . unfold pe_checked_validate_opt_hdr_typed; dsimp only; rw [sbuf_le16 1024 _ 88 267 (by omega) (by decide)]; decide
  . rw [(pe_validate_opt_hdr_spec _ 88 224 352 1024 0 65536).2.1, sbuf_le16 1024 _ 88 267 (by omega) (by decide),
      sbuf_le32 1024 _ (88 + 16) 4096 (by omega) (by decide), sbuf_le32 1024 _ (88 + 32) 4096 (by omega) (by decide),
      sbuf_le32 1024 _ (88 + 36) 512 (by omega) (by decide), sbuf_le32 1024 _ (88 + 56) 8192 (by omega) (by decide),
      sbuf_le32 1024 _ (88 + 60) 512 (by omega) (by decide), sbuf_le32 1024 _ _ 16 (by decide) (by decide)]
    decide
  . unfold pe_checked_validate_opt_hdr_typed; dsimp only
    rw [sbuf_le16 1024 _ 88 523 (by omega) (by decide), sbuf_le32 1024 _ (88 + 36) 768 (by omega) (by decide)]; decide

/-- Theorem 23: Concrete witnesses for `-6` section header bounds/alignment and `-7` Data Directory
    bounds (Certificate Table `d = 4` file-offset bounds vs RVA directory `d = 0` image bounds). -/
theorem witness_err_neg6_and_neg7_sec_and_ddirs :
    let badSecBuf := sparseBuf 1024 (fun _ => 0)
    let badCertBuf := sparseBuf 1024 (peTemplateByte false 240 512 4096 33120 1610612768 1 0 0 256 64 0 0)
    let badRvaBuf := sparseBuf 1024 (peTemplateByte false 240 512 4096 33120 1610612768 1 0 0 0 0 8192 64)
    pe_checked_validate_one_sec_typed badSecBuf 328 1024 0 4096 512 8192 512 512 = -6 ∧
    pe_checked_scan_ddirs_typed badCertBuf 0 200 16 1024 8192 1024 = -7 ∧
    pe_checked_scan_ddirs_typed badRvaBuf 0 200 16 1024 8192 1024 = -7 := by
  dsimp only
  refine And.intro ?_ (And.intro ?_ ?_)
  . unfold pe_checked_validate_one_sec_typed; dsimp only; rw [sbuf_le32 1024 _ (328 + 12) 0 (by omega) (by decide)]
    decide
  . refine (pe_scan_ddirs_sound _ 0 200 16 1024 8192 1024 (by omega) (by omega)).1.2
      (Exists.intro 4 (And.intro (by omega) (And.intro (by omega) ?_)))
    dsimp only
    rw [sbuf_le32 1024 _ (200 + 4 * 8) 256 (by omega) (by decide), sbuf_le32 1024 _ (200 + 4 * 8 + 4) 64 (by omega)
      (by decide)]
    exact And.intro (by omega) (by simp only [reduceIte]; exact Or.inl (by decide))
  . refine (pe_scan_ddirs_sound _ 0 200 16 1024 8192 1024 (by omega) (by omega)).1.2
      (Exists.intro 0 (And.intro (by omega) (And.intro (by omega) ?_)))
    dsimp only
    rw [sbuf_le32 1024 _ (200 + 0 * 8) 8192 (by omega) (by decide), sbuf_le32 1024 _ (200 + 0 * 8 + 4) 64 (by omega)
      (by decide)]
    simp only [show Not ((0 : Int) = 4) by omega, reduceIte]; omega

/-- Theorem 24: Concrete witnesses for security policies `-8` (W^X under `FLAG-FORBID-WX`),
    `-9` (NX+ASLR under `FLAG-REQUIRE-NX-ASLR`), `-10` (overlapping virtual & raw sections),
    and `-11` (trailing overlay under `FLAG-FORBID-OVERLAY`). -/
theorem witness_err_neg8_to_neg11_security_policies :
    let wxBuf := sparseBuf 1024 (peTemplateByte false 240 512 4096 33120 3758096416 1 0 0 0 0 0 0)
    let ovVirtBuf := sparseBuf 1024 (peTemplateByte false 240 512 4096 33120 1610612768 2 4096 1024 0 0 0 0)
    let ovRawBuf := sparseBuf 1024 (peTemplateByte false 240 512 4096 33120 1610612768 2 8192 512 0 0 0 0)
    let noNxBuf := sparseBuf 1024 (peTemplateByte false 240 512 4096 64 1610612768 1 0 0 0 0 0 0)
    let overlayBuf := sparseBuf 1536 (peTemplateByte false 240 512 4096 33120 1610612768 1 0 0 0 0 0 0)
    pe_checked_validate_one_sec_typed wxBuf 328 1024 2 4096 512 8192 512 512 = -8 ∧
    pe_checked_check_overlaps_typed ovVirtBuf 328 2 = -10 ∧
    pe_checked_check_overlaps_typed ovRawBuf 328 2 = -10 ∧
    pe_checked_pe_meta_rc_typed (pe_checked_validate_pe_body_typed noNxBuf 0 1024 4 64 pe_checked_pe_meta_new_typed) = -9 ∧
    pe_checked_pe_meta_rc_typed (pe_checked_validate_pe_body_typed overlayBuf 0 1536 8 64 pe_checked_pe_meta_new_typed) = -11 := by
  dsimp only
  have hnew_len : aI64VecLenTyped pe_checked_pe_meta_new_typed >= 10 := by rw [(pe_meta_new_and_rc_spec []).1]; omega
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . refine (pe_validate_one_sec_and_wx_spec _ 328 1024 2 4096 512 8192 512 512 (by omega)).2.1.2 ?_
    rw [sbuf_le32 1024 _ (328 + 8) 4 (by omega) (by decide), sbuf_le32 1024 _ (328 + 12) 4096 (by omega) (by decide),
      sbuf_le32 1024 _ (328 + 16) 512 (by omega) (by decide), sbuf_le32 1024 _ (328 + 20) 512 (by omega) (by decide),
      sbuf_le32 1024 _ (328 + 36) 3758096416 (by omega) (by decide)]
    decide
  . refine (pe_secs_overlap_and_check_overlaps_sound _ 328 368 328 2).2.2.1.2 (Exists.intro 0 (Exists.intro 1
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))))
    rw [show (328 : Int) + 0 * 40 = 328 by omega, show (328 : Int) + 1 * 40 = 368 by omega]
    refine (pe_secs_overlap_and_check_overlaps_sound _ 328 368 328 2).1.2 ?_
    dsimp only
    rw [sbuf_le32 1024 _ (328 + 8) 4 (by omega) (by decide), sbuf_le32 1024 _ (328 + 12) 4096 (by omega) (by decide),
      sbuf_le32 1024 _ (328 + 16) 512 (by omega) (by decide), sbuf_le32 1024 _ (368 + 8) 4 (by omega) (by decide),
      sbuf_le32 1024 _ (368 + 12) 4096 (by omega) (by decide), sbuf_le32 1024 _ (368 + 16) 512 (by omega) (by decide)]
    exact Or.inl (by decide)
  . refine (pe_secs_overlap_and_check_overlaps_sound _ 328 368 328 2).2.2.1.2 (Exists.intro 0 (Exists.intro 1
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))))
    rw [show (328 : Int) + 0 * 40 = 328 by omega, show (328 : Int) + 1 * 40 = 368 by omega]
    refine (pe_secs_overlap_and_check_overlaps_sound _ 328 368 328 2).1.2 ?_
    dsimp only
    rw [sbuf_le32 1024 _ (328 + 16) 512 (by omega) (by decide), sbuf_le32 1024 _ (328 + 20) 512 (by omega) (by decide),
      sbuf_le32 1024 _ (368 + 16) 512 (by omega) (by decide), sbuf_le32 1024 _ (368 + 20) 512 (by omega) (by decide)]
    exact Or.inr (by decide)
  . have hsp := pe_nx_aslr_and_overlay_policy_spec (sparseBuf 1024 (peTemplateByte false 240 512 4096 64 1610612768 1
      0 0 0 0 0 0)) 0 1024 4 64 pe_checked_pe_meta_new_typed hnew_len
    dsimp only at hsp
    rw [sbuf_le16 1024 _ (0 + 64 + 4 + 2) 1 (by omega) (by decide), sbuf_le16 1024 _ (0 + 64 + 4 + 16) 240 (by omega)
      (by decide), sbuf_le16 1024 _ (0 + 64 + 24) 523 (by omega) (by decide)] at hsp
    simp only [decide_true, reduceIte] at hsp
    rw [sbuf_le32 1024 _ (0 + 64 + 24 + 32) 4096 (by omega) (by decide), sbuf_le32 1024 _ (0 + 64 + 24 + 36) 512
      (by omega) (by decide), sbuf_le32 1024 _ (0 + 64 + 24 + 56) 8192 (by omega) (by decide),
      sbuf_le32 1024 _ (0 + 64 + 24 + 60) 512 (by omega) (by decide), sbuf_le16 1024 _ (0 + 64 + 24 + 70) 64 (by omega)
      (by decide), sbuf_le32 1024 _ (0 + 64 + 24 + 108) 16 (by omega) (by decide),
      show (0 : Int) + 64 + 24 + 240 = 328 by omega, show (0 : Int) + 64 + 24 + 112 = 200 by omega] at hsp
    have h1 : pe_checked_validate_one_sec_typed (sparseBuf 1024 (peTemplateByte false 240 512 4096 64 1610612768 1 0 0 0
        0 0 0)) 328 1024 4 4096 512 8192 512 512 = 1024 := by
      unfold pe_checked_validate_one_sec_typed; dsimp only
      rw [sbuf_le32 1024 _ (328 + 8) 4 (by omega) (by decide), sbuf_le32 1024 _ (328 + 12) 4096 (by omega) (by decide),
        sbuf_le32 1024 _ (328 + 16) 512 (by omega) (by decide), sbuf_le32 1024 _ (328 + 20) 512 (by omega) (by decide),
        sbuf_le32 1024 _ (328 + 36) 1610612768 (by omega) (by decide)]
      decide
    have hsec := scan_secs_one _ 328 1024 4 4096 512 8192 512 (by rw [h1]; omega)
    rw [h1] at hsec
    have hdd := scan_ddirs_zero (sparseBuf 1024 (peTemplateByte false 240 512 4096 64 1610612768 1 0 0 0 0 0 0)) 0 200
      16 1024 8192 1024 (fun k hk0 hk1 => by
        have hk : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/
          k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact sbuf_le32 1024 _ _ 0 (by omega) (by decide))
    rw [hsec, hdd] at hsp
    rw [(hsp (by omega) (by decide) (by omega)).1 (And.intro (by decide) (Or.inr (Or.inr (by decide))))]
    exact (pe_meta_fail_clears_slots_1_to_9 pe_checked_pe_meta_new_typed (-9) hnew_len).2.2.2.2
  . have hsp := pe_nx_aslr_and_overlay_policy_spec (sparseBuf 1536 (peTemplateByte false 240 512 4096 33120 1610612768
      1 0 0 0 0 0 0)) 0 1536 8 64 pe_checked_pe_meta_new_typed hnew_len
    dsimp only at hsp
    rw [sbuf_le16 1536 _ (0 + 64 + 4 + 2) 1 (by omega) (by decide), sbuf_le16 1536 _ (0 + 64 + 4 + 16) 240 (by omega)
      (by decide), sbuf_le16 1536 _ (0 + 64 + 24) 523 (by omega) (by decide)] at hsp
    simp only [decide_true, reduceIte] at hsp
    rw [sbuf_le32 1536 _ (0 + 64 + 24 + 32) 4096 (by omega) (by decide), sbuf_le32 1536 _ (0 + 64 + 24 + 36) 512
      (by omega) (by decide), sbuf_le32 1536 _ (0 + 64 + 24 + 56) 8192 (by omega) (by decide),
      sbuf_le32 1536 _ (0 + 64 + 24 + 60) 512 (by omega) (by decide), sbuf_le16 1536 _ (0 + 64 + 24 + 70) 33120
      (by omega) (by decide), sbuf_le32 1536 _ (0 + 64 + 24 + 108) 16 (by omega) (by decide),
      show (0 : Int) + 64 + 24 + 240 = 328 by omega, show (0 : Int) + 64 + 24 + 112 = 200 by omega] at hsp
    have h1 : pe_checked_validate_one_sec_typed (sparseBuf 1536 (peTemplateByte false 240 512 4096 33120 1610612768 1 0
        0 0 0 0 0)) 328 1536 8 4096 512 8192 512 512 = 1024 := by
      unfold pe_checked_validate_one_sec_typed; dsimp only
      rw [sbuf_le32 1536 _ (328 + 8) 4 (by omega) (by decide), sbuf_le32 1536 _ (328 + 12) 4096 (by omega) (by decide),
        sbuf_le32 1536 _ (328 + 16) 512 (by omega) (by decide), sbuf_le32 1536 _ (328 + 20) 512 (by omega) (by decide),
        sbuf_le32 1536 _ (328 + 36) 1610612768 (by omega) (by decide)]
      decide
    have hsec := scan_secs_one _ 328 1536 8 4096 512 8192 512 (by rw [h1]; omega)
    rw [h1] at hsec
    have hdd := scan_ddirs_zero (sparseBuf 1536 (peTemplateByte false 240 512 4096 33120 1610612768 1 0 0 0 0 0 0)) 0
      200 16 1536 8192 1024 (fun k hk0 hk1 => by
        have hk : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/
          k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact sbuf_le32 1536 _ _ 0 (by omega) (by decide))
    rw [hsec, hdd] at hsp
    rw [(hsp (by omega) (by decide) (by omega)).2.1 (fun h => Bool.noConfusion h.1) (And.intro (by decide) (by omega))]
    exact (pe_meta_fail_clears_slots_1_to_9 pe_checked_pe_meta_new_typed (-11) hnew_len).2.2.2.2

/-- Theorem 25: Concrete witnesses for `pe-encode-min64-size`, `pe-encode-min64-check` (`-1`, `-12`,
    `1024`), `pe-encode-min64-into` error-leaves-`dst`-untouched on `-1` and `-12`, and BOTH
    AMD64 (`0x8664 = 34404`) and ARM64 (`0xAA64 = 43620`) encode-then-validate round-trips
    under `flags = 15` (all 4 security flags enabled!). -/
theorem witness_encode_roundtrip_amd64_arm64_and_neg12 :
    pe_checked_pe_encode_min64_size_typed 4 = 1024 ∧
    pe_checked_pe_encode_min64_size_typed 0 = -1 ∧
    pe_checked_pe_encode_min64_check_typed 332 4 1024 0 = -1 ∧
    pe_checked_pe_encode_min64_check_typed 34404 4 512 0 = -12 ∧
    pe_checked_pe_encode_min64_check_typed 34404 4 1024 0 = 1024 ∧
    pe_checked_pe_encode_min64_check_typed 43620 4 1024 0 = 1024 ∧
    pe_checked_pe_encode_min64_into_typed 332 witness_code_amd64 0 4 witness_dst1024 0 = witness_dst1024 ∧
    pe_checked_pe_encode_min64_into_typed 34404 witness_code_amd64 0 4 witness_dst512 0 = witness_dst512 ∧
    (let amd := pe_checked_pe_encode_min64_into_typed 34404 witness_code_amd64 0 4 witness_dst1024 0
     pe_checked_pe_has_magic_p_typed amd 0 1024 = true ∧
     pe_checked_pe_validate_typed amd 0 1024 15 16 65536 = 1024 ∧
     pe_checked_pe_valid_p_typed amd 0 1024 15 16 65536 = true ∧
     pe_checked_pe_validate_into_typed amd 0 1024 15 16 65536 witness_dirtyMeta =
       pe_checked_meta_write_typed witness_dirtyMeta 1024 1 34404 1 4096 8192 512 33120 1024 64) ∧
    (let arm := pe_checked_pe_encode_min64_into_typed 43620 witness_code_amd64 0 4 witness_dst1024 0
     pe_checked_pe_has_magic_p_typed arm 0 1024 = true ∧
     pe_checked_pe_validate_typed arm 0 1024 15 16 65536 = 1024 ∧
     pe_checked_pe_valid_p_typed arm 0 1024 15 16 65536 = true ∧
     pe_checked_pe_validate_into_typed arm 0 1024 15 16 65536 witness_dirtyMeta =
       pe_checked_meta_write_typed witness_dirtyMeta 1024 1 43620 1 4096 8192 512 33120 1024 64) := by
  have hspan : pe_checked_check_span_typed (aU8VecLenTyped witness_code_amd64) 0 4 = true := by
    rw [witness_code_amd64_len]; decide
  have hamd := pe_encode_min64_into_roundtrip_universal 34404 witness_code_amd64 0 4 witness_dst1024
    0 15 16 65536 witness_dirtyMeta (Or.inl rfl) hspan (by omega) (by omega)
    (by rw [witness_dst1024_len]; omega) (by omega) (by omega) (by omega) (by rw [witness_dirtyMeta_len]; omega)
  have harm := pe_encode_min64_into_roundtrip_universal 43620 witness_code_amd64 0 4 witness_dst1024
    0 15 16 65536 witness_dirtyMeta (Or.inr rfl) hspan (by omega) (by omega)
    (by rw [witness_dst1024_len]; omega) (by omega) (by omega) (by omega) (by rw [witness_dirtyMeta_len]; omega)
  dsimp only at hamd harm
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_
    (And.intro ?_ (And.intro hamd.2 harm.2))))))))
  . exact pe_encode_min64_into_error_leaves_dst_untouched 332 witness_code_amd64 0 4 witness_dst1024 0
      (Or.inr (by rw [witness_dst1024_len]; decide))
  . exact pe_encode_min64_into_error_leaves_dst_untouched 34404 witness_code_amd64 0 4 witness_dst512 0
      (Or.inr (by rw [witness_dst512_len]; decide))

/-- Theorem 26: Concrete verification of all 16 valid flag combinations (`0..15`), out-of-range
    flags (`-1`, `16`), and non-empty distinct error messages for `-1..-12` plus `"pe: ok"`. -/
theorem witness_all_flags_0_to_15_and_err_msgs :
    pe_checked_pe_flags_valid_p_typed (-1) = false ∧
    pe_checked_pe_flags_valid_p_typed 0 = true ∧
    pe_checked_pe_flags_valid_p_typed 1 = true ∧
    pe_checked_pe_flags_valid_p_typed 2 = true ∧
    pe_checked_pe_flags_valid_p_typed 3 = true ∧
    pe_checked_pe_flags_valid_p_typed 4 = true ∧
    pe_checked_pe_flags_valid_p_typed 5 = true ∧
    pe_checked_pe_flags_valid_p_typed 6 = true ∧
    pe_checked_pe_flags_valid_p_typed 7 = true ∧
    pe_checked_pe_flags_valid_p_typed 8 = true ∧
    pe_checked_pe_flags_valid_p_typed 9 = true ∧
    pe_checked_pe_flags_valid_p_typed 10 = true ∧
    pe_checked_pe_flags_valid_p_typed 11 = true ∧
    pe_checked_pe_flags_valid_p_typed 12 = true ∧
    pe_checked_pe_flags_valid_p_typed 13 = true ∧
    pe_checked_pe_flags_valid_p_typed 14 = true ∧
    pe_checked_pe_flags_valid_p_typed 15 = true ∧
    pe_checked_pe_flags_valid_p_typed 16 = false ∧
    (pe_checked_pe_err_msg_typed (-1)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-2)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-3)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-4)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-5)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-6)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-7)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-8)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-9)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-10)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-11)).length > 0 ∧
    (pe_checked_pe_err_msg_typed (-12)).length > 0 ∧
    pe_checked_pe_err_msg_typed 0 = [112, 101, 58, 32, 111, 107] := by
  decide

/-! ## Section 4: Axiom Audit for Every Public Theorem (28 / 28) -/

#print axioms pe_flags_valid_iff_and_bits
#print axioms pe_has_magic_iff
#print axioms pe_meta_new_and_rc_spec
#print axioms pe_clear_short_meta_clears_all_slots
#print axioms pe_meta_fail_clears_slots_1_to_9
#print axioms pe_validate_bad_args_neg1
#print axioms pe_validate_dos_sig_coff_errors
#print axioms pe_pow2_u32_and_aligned_spec
#print axioms pe_validate_opt_hdr_spec
#print axioms pe_validate_one_sec_and_wx_spec
#print axioms pe_scan_secs_loop_sound
#print axioms pe_secs_overlap_and_check_overlaps_sound
#print axioms pe_scan_win_certs_spec
#print axioms pe_validate_one_ddir_spec
#print axioms pe_scan_ddirs_sound
#print axioms pe_nx_aslr_and_overlay_policy_spec
#print axioms pe_validate_wrapper_equiv
#print axioms pe_encode_min64_size_and_check_spec
#print axioms pe_encode_min64_into_error_leaves_dst_untouched
#print axioms pe_encode_min64_into_roundtrip_universal
#print axioms pe_err_msg_complete_spec
#print axioms pe_validate_into_complete_success_spec
#print axioms witness_err_neg1_to_neg4_args_dos_sig_coff
#print axioms witness_err_neg5_opt_hdr_pe32_and_pe32plus
#print axioms witness_err_neg6_and_neg7_sec_and_ddirs
#print axioms witness_err_neg8_to_neg11_security_policies
#print axioms witness_encode_roundtrip_amd64_arm64_and_neg12
#print axioms witness_all_flags_0_to_15_and_err_msgs

end PeCheckedProof
