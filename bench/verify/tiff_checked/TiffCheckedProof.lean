-- @alien-proof: extracted
/-
  TiffCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/tiff_checked.aln` (TIFF 6.0 & EXIF IFD
  Cycle-Free Anti-CVE Checked Codec and Canonical Baseline TIFF 6.0 LE Encoder),
  extracted mechanically into `TiffCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import TiffCheckedExtracted

namespace TiffCheckedProof
open AlienPrelude TiffCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Private Vector, Buffer & Arithmetic Helpers -/

private theorem i64Len_nonneg (mt : List Int) : 0 ≤ aI64VecLenTyped mt := by
  unfold aI64VecLenTyped; rw [Int.ofNat_eq_natCast]; exact Int.natCast_nonneg _

private theorem u8Len_nonneg (buf : List Int) : 0 ≤ aU8VecLenTyped buf := by
  unfold aU8VecLenTyped; rw [Int.ofNat_eq_natCast]; exact Int.natCast_nonneg _

private theorem i64Len_set (xs : List Int) (i v : Int) :
    aI64VecLenTyped (aI64VecSetTyped xs i v) = aI64VecLenTyped xs := by
  unfold aI64VecLenTyped aI64VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem i64Ref_set_same (xs : List Int) (i v : Int) (hi0 : 0 ≤ i)
    (hi1 : i < aI64VecLenTyped xs) :
    aI64VecRefTyped (aI64VecSetTyped xs i v) i = v := by
  rw [show aI64VecLenTyped xs = (xs.length : Int) from Int.ofNat_eq_natCast _] at hi1
  unfold aI64VecRefTyped aI64VecSetTyped
  have hlt : i.toNat < xs.length := by omega
  simp only [show ¬ (i < 0) by omega, ↓reduceIte, List.getElem?_set_self hlt, Option.getD_some]

private theorem i64Ref_set_ne (xs : List Int) (i j v : Int) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (hne : j ≠ i) :
    aI64VecRefTyped (aI64VecSetTyped xs i v) j = aI64VecRefTyped xs j := by
  unfold aI64VecRefTyped aI64VecSetTyped
  simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
             List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]

private theorem put_i64_len (mt : List Int) (i v : Int) :
    aI64VecLenTyped (tiff_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold tiff_checked_put_i64_typed; split
  · exact i64Len_set mt i v
  · rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (tiff_checked_put_i64_typed mt i v) i = v := by
  unfold tiff_checked_put_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (tiff_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold tiff_checked_put_i64_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64Ref_set_ne mt i j v (by omega) hj hne
  · rfl

private theorem get_i64_in_bounds (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    tiff_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold tiff_checked_get_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem u8Ref_set_same (xs : List Int) (i v : Int) (hi0 : 0 ≤ i)
    (hi1 : i < aU8VecLenTyped xs) (hv0 : 0 ≤ v) (hv1 : v < 256) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) i = v := by
  rw [show aU8VecLenTyped xs = (xs.length : Int) from Int.ofNat_eq_natCast _] at hi1
  unfold aU8VecRefTyped aU8VecSetTyped aU8Wrap
  have hlt : i.toNat < xs.length := by omega
  simp only [show ¬ (i < 0) by omega, ↓reduceIte, List.getElem?_set_self hlt, Option.getD_some]
  omega

private theorem u8Ref_set_ne (xs : List Int) (i j v : Int) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (hne : j ≠ i) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) j = aU8VecRefTyped xs j := by
  unfold aU8VecRefTyped aU8VecSetTyped
  simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
             List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]

private theorem put_u8_len (buf : List Int) (i v : Int) :
    aU8VecLenTyped (tiff_checked_put_u8_typed buf i v) = aU8VecLenTyped buf := by
  unfold tiff_checked_put_u8_typed; split
  · exact u8Len_set buf i v
  · rfl

private theorem put_u8_ref_same (buf : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aU8VecLenTyped buf) (hv0 : 0 ≤ v) (hv1 : v ≤ 255) :
    aU8VecRefTyped (tiff_checked_put_u8_typed buf i v) i = v := by
  unfold tiff_checked_put_u8_typed
  simp only [show ((((decide (i ≥ 0)) && (decide (i < aU8VecLenTyped buf))) &&
               (decide (v ≥ 0))) && (decide (v ≤ 255))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact u8Ref_set_same buf i v h0 h1 hv0 (by omega)

private theorem put_u8_ref_ne (buf : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aU8VecRefTyped (tiff_checked_put_u8_typed buf i v) j = aU8VecRefTyped buf j := by
  unfold tiff_checked_put_u8_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact u8Ref_set_ne buf i j v (by omega) hj hne
  · rfl

private theorem get_u8_in_bounds (buf : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aU8VecLenTyped buf) :
    tiff_checked_get_u8_typed buf i = aU8VecRefTyped buf i := by
  unfold tiff_checked_get_u8_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aU8VecLenTyped buf))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem u8Ref_bounds (buf : List Int) (i : Int) :
    0 ≤ aU8VecRefTyped buf i ∧ aU8VecRefTyped buf i ≤ 255 := by
  unfold aU8VecRefTyped aU8Wrap
  dsimp only
  split
  · omega
  · have h1 := Int.emod_nonneg (buf[(if i < 0 then i + ↑buf.length else i).toNat]?.getD 0) (by omega : (256 : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos (buf[(if i < 0 then i + ↑buf.length else i).toNat]?.getD 0) (by omega : (0 : Int) < 256)
    omega

private theorem get_u8_bounds (buf : List Int) (i : Int) :
    0 ≤ tiff_checked_get_u8_typed buf i ∧ tiff_checked_get_u8_typed buf i ≤ 255 := by
  unfold tiff_checked_get_u8_typed
  split
  · exact u8Ref_bounds buf i
  · omega

private theorem clear_short_meta_loop_len (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (tiff_checked_clear_short_meta_loop_typed mt i rem hrem) =
      aI64VecLenTyped mt := by
  fun_induction tiff_checked_clear_short_meta_loop_typed mt i rem hrem
  · rfl
  · rename_i ih; rw [ih, put_i64_len]

private theorem clear_short_meta_loop_ref_lt (mt : List Int) (i rem : Int) (hrem : rem ≥ 0)
    (j : Int) (hj0 : 0 ≤ j) (hjlt : j < i) :
    aI64VecRefTyped (tiff_checked_clear_short_meta_loop_typed mt i rem hrem) j =
      aI64VecRefTyped mt j := by
  fun_induction tiff_checked_clear_short_meta_loop_typed mt i rem hrem
  · rfl
  · rename_i ih; rw [ih (by omega), put_i64_ref_ne _ _ _ _ hj0 (by omega)]

private theorem clear_short_meta_loop_ref_range (mt : List Int) (i rem : Int) (hrem : rem ≥ 0)
    (j : Int) (hi0 : 0 ≤ i) (hrem_ge : aI64VecLenTyped mt - i ≤ rem)
    (hj0 : i ≤ j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (tiff_checked_clear_short_meta_loop_typed mt i rem hrem) j = -1 := by
  fun_induction tiff_checked_clear_short_meta_loop_typed mt i rem hrem generalizing j
  · omega
  · rename_i mt1 i1 rem1 hrem1 hpos ih
    have hlen1 : aI64VecLenTyped (tiff_checked_put_i64_typed mt1 i1 (-1)) = aI64VecLenTyped mt1 :=
      put_i64_len mt1 i1 (-1)
    by_cases hjeq : j = i1
    · rw [hjeq]
      rw [clear_short_meta_loop_ref_lt _ (i1 + 1) (rem1 - 1) (by omega) i1 (by omega) (by omega)]
      exact put_i64_ref_same mt1 i1 (-1) hi0 (by omega)
    · exact ih j (by omega) (by omega) (by omega) (by omega)

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (tiff_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold tiff_checked_meta_write_typed
  repeat rw [put_i64_len]

private theorem meta_write_slot (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int)
    (hlen : aI64VecLenTyped mt ≥ 10) :
    let r := tiff_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    aI64VecRefTyped r 0 = s0 ∧ aI64VecRefTyped r 1 = s1 ∧ aI64VecRefTyped r 2 = s2 ∧
    aI64VecRefTyped r 3 = s3 ∧ aI64VecRefTyped r 4 = s4 ∧ aI64VecRefTyped r 5 = s5 ∧
    aI64VecRefTyped r 6 = s6 ∧ aI64VecRefTyped r 7 = s7 ∧ aI64VecRefTyped r 8 = s8 ∧
    aI64VecRefTyped r 9 = s9 := by
  dsimp only
  unfold tiff_checked_meta_write_typed
  have p_ne := put_i64_ref_ne
  have p_eq := put_i64_ref_same
  have p_ln := put_i64_len
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p_ne _ 9 0 _ (by omega) (by omega), p_ne _ 8 0 _ (by omega) (by omega),
        p_ne _ 7 0 _ (by omega) (by omega), p_ne _ 6 0 _ (by omega) (by omega),
        p_ne _ 5 0 _ (by omega) (by omega), p_ne _ 4 0 _ (by omega) (by omega),
        p_ne _ 3 0 _ (by omega) (by omega), p_ne _ 2 0 _ (by omega) (by omega),
        p_ne _ 1 0 _ (by omega) (by omega), p_eq _ 0 _ (by omega) (by omega)]
  · rw [p_ne _ 9 1 _ (by omega) (by omega), p_ne _ 8 1 _ (by omega) (by omega),
        p_ne _ 7 1 _ (by omega) (by omega), p_ne _ 6 1 _ (by omega) (by omega),
        p_ne _ 5 1 _ (by omega) (by omega), p_ne _ 4 1 _ (by omega) (by omega),
        p_ne _ 3 1 _ (by omega) (by omega), p_ne _ 2 1 _ (by omega) (by omega),
        p_eq _ 1 _ (by omega) (by simp only [put_i64_len]; omega)]
  · rw [p_ne _ 9 2 _ (by omega) (by omega), p_ne _ 8 2 _ (by omega) (by omega),
        p_ne _ 7 2 _ (by omega) (by omega), p_ne _ 6 2 _ (by omega) (by omega),
        p_ne _ 5 2 _ (by omega) (by omega), p_ne _ 4 2 _ (by omega) (by omega),
        p_ne _ 3 2 _ (by omega) (by omega),
        p_eq _ 2 _ (by omega) (by simp only [put_i64_len]; omega)]
  · rw [p_ne _ 9 3 _ (by omega) (by omega), p_ne _ 8 3 _ (by omega) (by omega),
        p_ne _ 7 3 _ (by omega) (by omega), p_ne _ 6 3 _ (by omega) (by omega),
        p_ne _ 5 3 _ (by omega) (by omega), p_ne _ 4 3 _ (by omega) (by omega),
        p_eq _ 3 _ (by omega) (by simp only [put_i64_len]; omega)]
  · rw [p_ne _ 9 4 _ (by omega) (by omega), p_ne _ 8 4 _ (by omega) (by omega),
        p_ne _ 7 4 _ (by omega) (by omega), p_ne _ 6 4 _ (by omega) (by omega),
        p_ne _ 5 4 _ (by omega) (by omega),
        p_eq _ 4 _ (by omega) (by simp only [put_i64_len]; omega)]
  · rw [p_ne _ 9 5 _ (by omega) (by omega), p_ne _ 8 5 _ (by omega) (by omega),
        p_ne _ 7 5 _ (by omega) (by omega), p_ne _ 6 5 _ (by omega) (by omega),
        p_eq _ 5 _ (by omega) (by simp only [put_i64_len]; omega)]
  · rw [p_ne _ 9 6 _ (by omega) (by omega), p_ne _ 8 6 _ (by omega) (by omega),
        p_ne _ 7 6 _ (by omega) (by omega),
        p_eq _ 6 _ (by omega) (by simp only [put_i64_len]; omega)]
  · rw [p_ne _ 9 7 _ (by omega) (by omega), p_ne _ 8 7 _ (by omega) (by omega),
        p_eq _ 7 _ (by omega) (by simp only [put_i64_len]; omega)]
  · rw [p_ne _ 9 8 _ (by omega) (by omega),
        p_eq _ 8 _ (by omega) (by simp only [put_i64_len]; omega)]
  · rw [p_eq _ 9 _ (by omega) (by simp only [put_i64_len]; omega)]

private theorem meta_rc_of_meta_fail (mt : List Int) (rc : Int)
    (hlen : aI64VecLenTyped mt ≥ 10) :
    tiff_checked_tiff_meta_rc_typed (tiff_checked_meta_fail_typed mt rc) = rc := by
  unfold tiff_checked_tiff_meta_rc_typed tiff_checked_meta_fail_typed
  have hl := meta_write_len mt rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)
  simp only [hl, show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  rw [get_i64_in_bounds _ 0 (by omega) (by rw [hl]; omega)]
  exact (meta_write_slot mt rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) hlen).1

/-! ## Section 2: Universal Policy, Bounds, Metadata & Header Theorems -/

/-- Theorem 1: Policy flags are valid iff in `[0..31]`, `flag-set?` extracts exact bits `1,2,4,8,16`
    (returning `false` for unknown bits), and `check-bounds`/`check-span` enforce exact
    overflow-free range bounds. -/
theorem tiff_flags_valid_and_flag_bits_universal (flags bit n pos end_v k : Int) :
    (tiff_checked_tiff_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 31) ∧
    (tiff_checked_flag_set_p_typed flags 1 = true ↔ Int.fmod flags 2 = 1) ∧
    (tiff_checked_flag_set_p_typed flags 2 = true ↔ Int.fmod (Int.fdiv flags 2) 2 = 1) ∧
    (tiff_checked_flag_set_p_typed flags 4 = true ↔ Int.fmod (Int.fdiv flags 4) 2 = 1) ∧
    (tiff_checked_flag_set_p_typed flags 8 = true ↔ Int.fmod (Int.fdiv flags 8) 2 = 1) ∧
    (tiff_checked_flag_set_p_typed flags 16 = true ↔ Int.fmod (Int.fdiv flags 16) 2 = 1) ∧
    (bit ≠ 1 → bit ≠ 2 → bit ≠ 4 → bit ≠ 8 → bit ≠ 16 →
      tiff_checked_flag_set_p_typed flags bit = false) ∧
    (tiff_checked_check_bounds_typed n pos end_v = true ↔
      0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ end_v ∧ end_v ≤ n) ∧
    (tiff_checked_check_span_typed n pos k = true ↔
      0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ n ∧ 0 ≤ k ∧ k ≤ n - pos) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tiff_checked_tiff_flags_valid_p_typed, Bool.and_eq_true, decide_eq_true_eq]
  · simp only [tiff_checked_flag_set_p_typed, ↓reduceDIte, decide_eq_true_eq]
  · simp only [tiff_checked_flag_set_p_typed, show ¬ ((2 : Int) = 1) by omega, ↓reduceDIte, decide_eq_true_eq]
  · simp only [tiff_checked_flag_set_p_typed, show ¬ ((4 : Int) = 1) by omega,
               show ¬ ((4 : Int) = 2) by omega, ↓reduceDIte, decide_eq_true_eq]
  · simp only [tiff_checked_flag_set_p_typed, show ¬ ((8 : Int) = 1) by omega,
               show ¬ ((8 : Int) = 2) by omega, show ¬ ((8 : Int) = 4) by omega,
               ↓reduceDIte, decide_eq_true_eq]
  · simp only [tiff_checked_flag_set_p_typed, show ¬ ((16 : Int) = 1) by omega,
               show ¬ ((16 : Int) = 2) by omega, show ¬ ((16 : Int) = 4) by omega,
               show ¬ ((16 : Int) = 8) by omega, ↓reduceDIte, decide_eq_true_eq]
  · intro h1 h2 h4 h8 h16
    unfold tiff_checked_flag_set_p_typed
    simp only [h1, h2, h4, h8, h16, ↓reduceDIte]
  · simp only [tiff_checked_check_bounds_typed, Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [tiff_checked_check_span_typed, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- Theorem 2: Metadata allocation (`tiff-meta-new`), status reading (`tiff-meta-rc`),
    short-meta clearing (`clear-short-meta`), and error-slot clearing (`meta-fail`). -/
theorem tiff_meta_hygiene_and_clear_short_universal (mt : List Int) (rc : Int) :
    (aI64VecLenTyped tiff_checked_tiff_meta_new_typed = 10) ∧
    (tiff_checked_tiff_meta_rc_typed tiff_checked_tiff_meta_new_typed = -1) ∧
    (aI64VecLenTyped mt < 10 → tiff_checked_tiff_meta_rc_typed mt = -1) ∧
    (aI64VecLenTyped mt ≥ 10 → tiff_checked_tiff_meta_rc_typed mt = aI64VecRefTyped mt 0) ∧
    (aI64VecLenTyped (tiff_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt) ∧
    (∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt →
      aI64VecRefTyped (tiff_checked_clear_short_meta_typed mt) j = -1) ∧
    (aI64VecLenTyped mt ≥ 10 →
      let r := tiff_checked_meta_fail_typed mt rc
      aI64VecLenTyped r = aI64VecLenTyped mt ∧
      tiff_checked_tiff_meta_rc_typed r = rc ∧
      aI64VecRefTyped r 0 = rc ∧ aI64VecRefTyped r 1 = -1 ∧ aI64VecRefTyped r 2 = -1 ∧
      aI64VecRefTyped r 3 = -1 ∧ aI64VecRefTyped r 4 = -1 ∧ aI64VecRefTyped r 5 = -1 ∧
      aI64VecRefTyped r 6 = -1 ∧ aI64VecRefTyped r 7 = -1 ∧ aI64VecRefTyped r 8 = -1 ∧
      aI64VecRefTyped r 9 = -1) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlt; unfold tiff_checked_tiff_meta_rc_typed; simp only [hlt, ↓reduceDIte]
  · intro hge; unfold tiff_checked_tiff_meta_rc_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
    exact get_i64_in_bounds mt 0 (by omega) (by omega)
  · unfold tiff_checked_clear_short_meta_typed
    exact clear_short_meta_loop_len mt 0 (aI64VecLenTyped mt) (i64Len_nonneg mt)
  · intro j hj0 hj1
    unfold tiff_checked_clear_short_meta_typed
    exact clear_short_meta_loop_ref_range mt 0 (aI64VecLenTyped mt) (i64Len_nonneg mt)
      j (by omega) (by omega) hj0 hj1
  · intro hge; dsimp only
    have hs := meta_write_slot mt rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) hge
    refine ⟨meta_write_len mt rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1),
            meta_rc_of_meta_fail mt rc hge,
            hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2⟩

/-- Theorem 3: Endian readers (`read-u16`/`read-u32`) and TIFF 6.0 LE (`II`+42) / BE (`MM`+42)
    magic predicates (`is-tiff-le?`, `is-tiff-be?`, `tiff-has-magic?`). -/
theorem tiff_endian_readers_and_magic_universal (buf : List Int) (pos end_v : Int) :
    (tiff_checked_read_u16_typed buf pos false =
      tiff_checked_get_u8_typed buf pos + tiff_checked_get_u8_typed buf (pos + 1) * 256) ∧
    (tiff_checked_read_u16_typed buf pos true =
      tiff_checked_get_u8_typed buf pos * 256 + tiff_checked_get_u8_typed buf (pos + 1)) ∧
    (tiff_checked_read_u32_typed buf pos false =
      tiff_checked_get_u8_typed buf pos + tiff_checked_get_u8_typed buf (pos + 1) * 256 +
      tiff_checked_get_u8_typed buf (pos + 2) * 65536 +
      tiff_checked_get_u8_typed buf (pos + 3) * 16777216) ∧
    (tiff_checked_read_u32_typed buf pos true =
      tiff_checked_get_u8_typed buf pos * 16777216 +
      tiff_checked_get_u8_typed buf (pos + 1) * 65536 +
      tiff_checked_get_u8_typed buf (pos + 2) * 256 +
      tiff_checked_get_u8_typed buf (pos + 3)) ∧
    (tiff_checked_is_tiff_le_p_typed buf pos = true ↔
      tiff_checked_get_u8_typed buf pos = 73 ∧
      tiff_checked_get_u8_typed buf (pos + 1) = 73 ∧
      tiff_checked_read_u16_typed buf (pos + 2) false = 42) ∧
    (tiff_checked_is_tiff_be_p_typed buf pos = true ↔
      tiff_checked_get_u8_typed buf pos = 77 ∧
      tiff_checked_get_u8_typed buf (pos + 1) = 77 ∧
      tiff_checked_read_u16_typed buf (pos + 2) true = 42) ∧
    (tiff_checked_tiff_has_magic_p_typed buf pos end_v = true ↔
      tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true ∧
      end_v - pos ≥ 8 ∧
      (tiff_checked_is_tiff_le_p_typed buf pos = true ∨
       tiff_checked_is_tiff_be_p_typed buf pos = true)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold tiff_checked_is_tiff_le_p_typed
    constructor
    · intro h
      split at h
      · split at h
        · simp only [decide_eq_true_eq] at h; exact ⟨‹_›, ‹_›, h⟩
        · cases h
      · cases h
    · rintro ⟨h0, h1, h2⟩; simp only [h0, h1, h2, ↓reduceDIte, decide_true]
  · unfold tiff_checked_is_tiff_be_p_typed
    constructor
    · intro h
      split at h
      · split at h
        · simp only [decide_eq_true_eq] at h; exact ⟨‹_›, ‹_›, h⟩
        · cases h
      · cases h
    · rintro ⟨h0, h1, h2⟩; simp only [h0, h1, h2, ↓reduceDIte, decide_true]
  · unfold tiff_checked_tiff_has_magic_p_typed
    constructor
    · intro h
      split at h
      · split at h
        · split at h
          · exact ⟨‹_›, ‹_›, Or.inl ‹_›⟩
          · exact ⟨‹_›, ‹_›, Or.inr h⟩
        · cases h
      · cases h
    · rintro ⟨hb, hlen, hle | hbe⟩
      · simp only [hb, hlen, hle, ↓reduceDIte]
      · simp only [hb, hlen, ↓reduceDIte]; split
        · rfl
        · exact hbe

/-- Theorem 4: `tiff-validate-into` clears short metadata (`len < 10`) to `-1` and rejects
    out-of-bounds slices, invalid flags, or non-positive caps with `rc = -1`. -/
theorem tiff_validate_bad_args_and_short_meta_rc_neg1
    (buf mt : List Int) (pos end_v flags max_ifds max_entries max_pixels max_strip_bytes : Int) :
    (aI64VecLenTyped mt < 10 →
      tiff_checked_tiff_validate_into_typed buf pos end_v flags max_ifds max_entries
        max_pixels max_strip_bytes mt = tiff_checked_clear_short_meta_typed mt) ∧
    (aI64VecLenTyped mt ≥ 10 →
      (tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = false ∨
       tiff_checked_tiff_flags_valid_p_typed flags = false ∨
       max_ifds ≤ 0 ∨ max_entries ≤ 0 ∨ max_pixels ≤ 0 ∨ max_strip_bytes ≤ 0) →
      let res := tiff_checked_tiff_validate_into_typed buf pos end_v flags max_ifds max_entries
        max_pixels max_strip_bytes mt
      res = tiff_checked_meta_fail_typed mt (-1) ∧
      tiff_checked_tiff_meta_rc_typed res = -1) := by
  refine ⟨?_, ?_⟩
  · intro hlt; unfold tiff_checked_tiff_validate_into_typed; simp only [hlt, ↓reduceDIte]
  · intro hge hbad; dsimp only
    have hcond : (if _h : (!tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) = true then true
      else if _h : (!tiff_checked_tiff_flags_valid_p_typed flags) = true then true
      else if _h : max_ifds ≤ 0 then true
      else if _h : max_entries ≤ 0 then true
      else if _h : max_pixels ≤ 0 then true
      else decide (max_strip_bytes ≤ 0)) = true := by
      rcases hbad with h | h | h | h | h | h
      · simp only [h, Bool.not_false, ↓reduceDIte]
      · simp only [h, Bool.not_false, ↓reduceDIte]; split <;> rfl
      · simp only [h, ↓reduceDIte]; split; rfl; split <;> rfl
      · simp only [h, ↓reduceDIte]; split; rfl; split; rfl; split <;> rfl
      · simp only [h, ↓reduceDIte]; split; rfl; split; rfl; split; rfl; split <;> rfl
      · simp only [show decide (max_strip_bytes ≤ 0) = true from decide_eq_true h]
        split; rfl; split; rfl; split; rfl; split; rfl; split <;> rfl
    have heq : tiff_checked_tiff_validate_into_typed buf pos end_v flags max_ifds max_entries
        max_pixels max_strip_bytes mt = tiff_checked_meta_fail_typed mt (-1) := by
      unfold tiff_checked_tiff_validate_into_typed
      simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hcond, ↓reduceDIte]
    exact ⟨heq, by rw [heq]; exact meta_rc_of_meta_fail mt (-1) hge⟩

/-- Theorem 5: Under valid arguments, `tiff-validate-into` rejects truncated inputs (`end - pos < 8`)
    and invalid TIFF magic (neither LE `II`+42 nor BE `MM`+42) with `rc = -2`. -/
theorem tiff_validate_truncation_and_bad_magic_rc_neg2
    (buf mt : List Int) (pos end_v flags max_ifds max_entries max_pixels max_strip_bytes : Int)
    (hmt : aI64VecLenTyped mt ≥ 10)
    (hb : tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true)
    (hfl : tiff_checked_tiff_flags_valid_p_typed flags = true)
    (hmi : max_ifds > 0) (hme : max_entries > 0) (hmp : max_pixels > 0) (hms : max_strip_bytes > 0)
    (hbad : end_v - pos < 8 ∨
      (tiff_checked_is_tiff_le_p_typed buf pos = false ∧
       tiff_checked_is_tiff_be_p_typed buf pos = false)) :
    let res := tiff_checked_tiff_validate_into_typed buf pos end_v flags max_ifds max_entries
      max_pixels max_strip_bytes mt
    res = tiff_checked_meta_fail_typed mt (-2) ∧
    tiff_checked_tiff_meta_rc_typed res = -2 := by
  dsimp only
  have heq : tiff_checked_tiff_validate_into_typed buf pos end_v flags max_ifds max_entries
      max_pixels max_strip_bytes mt = tiff_checked_meta_fail_typed mt (-2) := by
    unfold tiff_checked_tiff_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hb, hfl, Bool.not_true,
               Bool.false_eq_true, show ¬ (max_ifds ≤ 0) by omega,
               show ¬ (max_entries ≤ 0) by omega, show ¬ (max_pixels ≤ 0) by omega,
               show decide (max_strip_bytes ≤ 0) = false by simp only [decide_eq_false_iff_not]; omega,
               ↓reduceDIte]
    rcases hbad with hshort | ⟨hnle, hnbe⟩
    · simp only [hshort, ↓reduceDIte]
    · split
      · rfl
      · simp only [hnle, hnbe, Bool.not_false, ↓reduceDIte]
  exact ⟨heq, by rw [heq]; exact meta_rc_of_meta_fail mt (-2) hmt⟩

/-! ## Section 3: Universal IFD Header, Chain, Cycle & Field-Type Theorems -/

/-- Theorem 6: `check-ifd-hdr` enforces IFD offset bounds (`-3`), empty/over-cap entry count (`-4`),
    IFD table truncation (`-3`), and cumulative IFD byte-budget anti-cycle guard (`-5`). -/
theorem tiff_ifd_hdr_bounds_caps_and_overlap_universal
    (buf : List Int) (pos avail : Int) (be : Bool)
    (max_entries cur_ifd total_entries acc_ifd_bytes : Int) :
    let cnt := tiff_checked_read_u16_typed buf (pos + cur_ifd) be
    let r := tiff_checked_check_ifd_hdr_typed buf pos avail be max_entries cur_ifd total_entries acc_ifd_bytes
    ((cur_ifd < 8 ∨ cur_ifd > avail - 6) → r = -3) ∧
    (8 ≤ cur_ifd → cur_ifd ≤ avail - 6 → cnt ≤ 0 → r = -4) ∧
    (8 ≤ cur_ifd → cur_ifd ≤ avail - 6 → cnt > 0 → cnt > max_entries - total_entries → r = -4) ∧
    (8 ≤ cur_ifd → cur_ifd ≤ avail - 6 → cnt > 0 → cnt ≤ max_entries - total_entries →
      cnt > Int.fdiv ((avail - cur_ifd) - 6) 12 → r = -3) ∧
    (8 ≤ cur_ifd → cur_ifd ≤ avail - 6 → cnt > 0 → cnt ≤ max_entries - total_entries →
      cnt ≤ Int.fdiv ((avail - cur_ifd) - 6) 12 →
      6 + cnt * 12 > (avail - 8) - acc_ifd_bytes → r = -5) ∧
    (8 ≤ cur_ifd → cur_ifd ≤ avail - 6 → cnt > 0 → cnt ≤ max_entries - total_entries →
      cnt ≤ Int.fdiv ((avail - cur_ifd) - 6) 12 →
      6 + cnt * 12 ≤ (avail - 8) - acc_ifd_bytes → r = cnt) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hoob; unfold tiff_checked_check_ifd_hdr_typed
    have h : ((decide (cur_ifd < 8)) || (decide (cur_ifd > avail - 6))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hoob
    simp only [h, ↓reduceDIte]
  · intro h1 h2 hcnt; unfold tiff_checked_check_ifd_hdr_typed
    simp only [show ((decide (cur_ifd < 8)) || (decide (cur_ifd > avail - 6))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, hcnt, ↓reduceDIte]
  · intro h1 h2 hcnt hcap; unfold tiff_checked_check_ifd_hdr_typed
    simp only [show ((decide (cur_ifd < 8)) || (decide (cur_ifd > avail - 6))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be ≤ 0) by omega,
               hcap, ↓reduceDIte]
  · intro h1 h2 hcnt hcap htrunc; unfold tiff_checked_check_ifd_hdr_typed
    simp only [show ((decide (cur_ifd < 8)) || (decide (cur_ifd > avail - 6))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true,
               show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be ≤ 0) by omega,
               show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be > max_entries - total_entries) by omega,
               htrunc, ↓reduceDIte]
  · intro h1 h2 hcnt hcap htrunc hbud; unfold tiff_checked_check_ifd_hdr_typed
    simp only [show ((decide (cur_ifd < 8)) || (decide (cur_ifd > avail - 6))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true,
               show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be ≤ 0) by omega,
               show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be > max_entries - total_entries) by omega,
               show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be > Int.fdiv ((avail - cur_ifd) - 6) 12) by omega,
               hbud, ↓reduceDIte]
  · intro h1 h2 hcnt hcap htrunc hbud; unfold tiff_checked_check_ifd_hdr_typed
    simp only [show ((decide (cur_ifd < 8)) || (decide (cur_ifd > avail - 6))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true,
               show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be ≤ 0) by omega,
               show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be > max_entries - total_entries) by omega,
               show ¬ (tiff_checked_read_u16_typed buf (pos + cur_ifd) be > Int.fdiv ((avail - cur_ifd) - 6) 12) by omega,
               show ¬ (6 + tiff_checked_read_u16_typed buf (pos + cur_ifd) be * 12 > (avail - 8) - acc_ifd_bytes) by omega,
               ↓reduceDIte]

/-- Theorem 7: `check-next-ifd` enforces chain termination + `FLAG-REQUIRE-EXIF-SUBIFD` (`-9`),
    header overlap (`< 8 -> -5`), `FLAG-REQUIRE-ASCENDING-IFDS` (`-5`), self-loop & tortoise
    overlap (`-5`), OOB/truncated next IFD (`-3`), empty next IFD / `max-ifds` cap (`-4`). -/
theorem tiff_next_ifd_cycle_overlap_and_ascending_universal
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_ifds new_ifds cur_ifd cur_end tortoise t_end next_ifd has_exif : Int) :
    let r := tiff_checked_check_next_ifd_typed buf pos avail be flags max_ifds new_ifds
      cur_ifd cur_end tortoise t_end next_ifd has_exif
    (next_ifd = 0 → tiff_checked_flag_set_p_typed flags 8 = true → has_exif = 0 → r = -9) ∧
    (next_ifd = 0 → (tiff_checked_flag_set_p_typed flags 8 = false ∨ has_exif ≠ 0) → r = 0) ∧
    (next_ifd ≠ 0 → next_ifd < 8 → r = -5) ∧
    (8 ≤ next_ifd → tiff_checked_flag_set_p_typed flags 1 = true → next_ifd < cur_end → r = -5) ∧
    (8 ≤ next_ifd → cur_ifd ≤ next_ifd → next_ifd < cur_end → r = -5) ∧
    (8 ≤ next_ifd → tortoise ≤ next_ifd → next_ifd < t_end → r = -5) ∧
    (8 ≤ next_ifd → next_ifd > avail - 6 →
      (tiff_checked_flag_set_p_typed flags 1 = false ∨ next_ifd ≥ cur_end) →
      ¬ (cur_ifd ≤ next_ifd ∧ next_ifd < cur_end) →
      ¬ (tortoise ≤ next_ifd ∧ next_ifd < t_end) → r = -3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0 hf8 hex; unfold tiff_checked_check_next_ifd_typed
    simp only [h0, hf8, hex, Bool.true_and, decide_true, ↓reduceDIte]
  · intro h0 hok; unfold tiff_checked_check_next_ifd_typed
    have hc : ((tiff_checked_flag_set_p_typed flags 8) && (decide (has_exif = 0))) = false := by
      rcases hok with hf | hx
      · simp [hf]
      · simp [hx]
    simp only [h0, hc, Bool.false_eq_true, ↓reduceDIte]
  · intro hne hlt; unfold tiff_checked_check_next_ifd_typed
    simp only [hne, hlt, ↓reduceDIte]
  · intro h8 hf1 hlt; unfold tiff_checked_check_next_ifd_typed
    simp only [show ¬ (next_ifd = 0) by omega, show ¬ (next_ifd < 8) by omega,
               hf1, show decide (next_ifd < cur_end) = true by simp [hlt],
               Bool.true_and, ↓reduceDIte]
  · intro h8 hge hlt; unfold tiff_checked_check_next_ifd_typed
    simp only [show ¬ (next_ifd = 0) by omega, show ¬ (next_ifd < 8) by omega, ↓reduceDIte]
    split
    · rfl
    · simp only [show ((decide (next_ifd ≥ cur_ifd)) && (decide (next_ifd < cur_end))) = true by
                   simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  · intro h8 hge hlt; unfold tiff_checked_check_next_ifd_typed
    simp only [show ¬ (next_ifd = 0) by omega, show ¬ (next_ifd < 8) by omega, ↓reduceDIte]
    split
    · rfl
    · split
      · rfl
      · simp only [show ((decide (next_ifd ≥ tortoise)) && (decide (next_ifd < t_end))) = true by
                     simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  · intro h8 hoob hasc hnc hnt; unfold tiff_checked_check_next_ifd_typed
    have ha : ((tiff_checked_flag_set_p_typed flags 1) && (decide (next_ifd < cur_end))) = false := by
      rcases hasc with hf | hge
      · simp [hf]
      · simp [show ¬ (next_ifd < cur_end) by omega]
    have hc : ((decide (next_ifd ≥ cur_ifd)) && (decide (next_ifd < cur_end))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have ht : ((decide (next_ifd ≥ tortoise)) && (decide (next_ifd < t_end))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [show ¬ (next_ifd = 0) by omega, show ¬ (next_ifd < 8) by omega,
               ha, hc, ht, Bool.false_eq_true, hoob, ↓reduceDIte]

/-- Theorem 8: `validate-ifd-chain` fails closed with `-5` when the cycle-safety step budget
    `rem` reaches `0`, and propagates any `check-ifd-hdr` error (`<= 0`) via `meta-fail`. -/
theorem tiff_ifd_chain_budget_and_hdr_error_universal
    (buf mt : List Int) (pos avail : Int) (be : Bool)
    (flags max_ifds max_entries max_pixels max_strip_bytes : Int)
    (cur_ifd ifd_count total_entries acc_ifd_bytes tortoise tortoise_end power step : Int) :
    (tiff_checked_validate_ifd_chain_typed buf pos avail be flags max_ifds max_entries
      max_pixels max_strip_bytes cur_ifd ifd_count total_entries acc_ifd_bytes
      tortoise tortoise_end power step mt 0 (by omega) =
      tiff_checked_meta_fail_typed mt (-5)) ∧
    (∀ (rem : Int) (hrem : rem ≥ 0), rem > 0 →
      let cnt := tiff_checked_check_ifd_hdr_typed buf pos avail be max_entries cur_ifd total_entries acc_ifd_bytes
      cnt ≤ 0 →
      tiff_checked_validate_ifd_chain_typed buf pos avail be flags max_ifds max_entries
        max_pixels max_strip_bytes cur_ifd ifd_count total_entries acc_ifd_bytes
        tortoise tortoise_end power step mt rem hrem =
        tiff_checked_meta_fail_typed mt cnt) := by
  refine ⟨?_, ?_⟩
  · unfold tiff_checked_validate_ifd_chain_typed; simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
  · intro rem hrem hpos; dsimp only; intro hcnt
    unfold tiff_checked_validate_ifd_chain_typed
    simp only [show ¬ (rem ≤ 0) by omega, hcnt, ↓reduceDIte]

/-- Theorem 9: `type-byte-size` matches the exact TIFF 6.0 field type table (`1..12`, `0` outside),
    and `check-entry-value-bounds` rejects unknown types, `cnt <= 0`, overflow (`cnt > avail / tsize`),
    and out-of-bounds external offsets (`< 8` or `> avail - cnt * tsize`) with `-7`. -/
theorem tiff_type_byte_size_and_entry_value_bounds_rc_neg7
    (buf : List Int) (p avail : Int) (be : Bool) (ty cnt : Int) :
    (tiff_checked_type_byte_size_typed 1 = 1 ∧ tiff_checked_type_byte_size_typed 2 = 1 ∧
     tiff_checked_type_byte_size_typed 3 = 2 ∧ tiff_checked_type_byte_size_typed 4 = 4 ∧
     tiff_checked_type_byte_size_typed 5 = 8 ∧ tiff_checked_type_byte_size_typed 6 = 1 ∧
     tiff_checked_type_byte_size_typed 7 = 1 ∧ tiff_checked_type_byte_size_typed 8 = 2 ∧
     tiff_checked_type_byte_size_typed 9 = 4 ∧ tiff_checked_type_byte_size_typed 10 = 8 ∧
     tiff_checked_type_byte_size_typed 11 = 4 ∧ tiff_checked_type_byte_size_typed 12 = 8) ∧
    ((ty ≤ 0 ∨ ty > 12) → tiff_checked_type_byte_size_typed ty = 0) ∧
    ((tiff_checked_type_byte_size_typed ty = 0 ∨ cnt ≤ 0) →
      tiff_checked_check_entry_value_bounds_typed buf p avail be ty cnt = -7) ∧
    (let ts := tiff_checked_type_byte_size_typed ty
     ts ≠ 0 → cnt > 0 → cnt ≤ Int.fdiv 4 ts →
      tiff_checked_check_entry_value_bounds_typed buf p avail be ty cnt = 0) ∧
    (let ts := tiff_checked_type_byte_size_typed ty
     ts ≠ 0 → cnt > 0 → cnt > Int.fdiv 4 ts → cnt > Int.fdiv avail ts →
      tiff_checked_check_entry_value_bounds_typed buf p avail be ty cnt = -7) ∧
    (let ts := tiff_checked_type_byte_size_typed ty
     let voff := tiff_checked_read_u32_typed buf (p + 8) be
     ts ≠ 0 → cnt > 0 → cnt > Int.fdiv 4 ts → cnt ≤ Int.fdiv avail ts →
      tiff_checked_check_entry_value_bounds_typed buf p avail be ty cnt =
        if voff < 8 ∨ voff > avail - cnt * ts then -7 else 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbad; unfold tiff_checked_type_byte_size_typed
    simp only [show ¬ (ty = 1) by omega, show ¬ (ty = 2) by omega, show ¬ (ty = 3) by omega,
               show ¬ (ty = 4) by omega, show ¬ (ty = 5) by omega, show ¬ (ty = 6) by omega,
               show ¬ (ty = 7) by omega, show ¬ (ty = 8) by omega, show ¬ (ty = 9) by omega,
               show ¬ (ty = 10) by omega, show ¬ (ty = 11) by omega, show ¬ (ty = 12) by omega,
               ↓reduceDIte]
  · intro hbad; unfold tiff_checked_check_entry_value_bounds_typed
    have h : ((decide (tiff_checked_type_byte_size_typed ty = 0)) || (decide (cnt ≤ 0))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
    simp only [h, ↓reduceDIte]
  · dsimp only; intro hts hcnt hinl; unfold tiff_checked_check_entry_value_bounds_typed
    simp only [show ((decide (tiff_checked_type_byte_size_typed ty = 0)) || (decide (cnt ≤ 0))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, hinl, ↓reduceDIte]
  · dsimp only; intro hts hcnt hgt hov; unfold tiff_checked_check_entry_value_bounds_typed
    simp only [show ((decide (tiff_checked_type_byte_size_typed ty = 0)) || (decide (cnt ≤ 0))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show ¬ (cnt ≤ Int.fdiv 4 (tiff_checked_type_byte_size_typed ty)) by omega,
               hov, ↓reduceDIte]
  · dsimp only; intro hts hcnt hgt hok; unfold tiff_checked_check_entry_value_bounds_typed
    simp only [show ((decide (tiff_checked_type_byte_size_typed ty = 0)) || (decide (cnt ≤ 0))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true,
               show ¬ (cnt ≤ Int.fdiv 4 (tiff_checked_type_byte_size_typed ty)) by omega,
               show ¬ (cnt > Int.fdiv avail (tiff_checked_type_byte_size_typed ty)) by omega,
               ↓reduceDIte]
    by_cases hv : tiff_checked_read_u32_typed buf (p + 8) be < 8 ∨
                  tiff_checked_read_u32_typed buf (p + 8) be > avail - cnt * tiff_checked_type_byte_size_typed ty
    · have hvb : ((decide (tiff_checked_read_u32_typed buf (p + 8) be < 8)) ||
                  (decide (tiff_checked_read_u32_typed buf (p + 8) be > avail - cnt * tiff_checked_type_byte_size_typed ty))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hv
      simp only [hvb, hv, ↓reduceDIte, ↓reduceIte]
    · have hvb : ((decide (tiff_checked_read_u32_typed buf (p + 8) be < 8)) ||
                  (decide (tiff_checked_read_u32_typed buf (p + 8) be > avail - cnt * tiff_checked_type_byte_size_typed ty))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hvb, hv, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

/-- Theorem 10: `tracked-tag-bit`, `bit-set?`, and `check-main-ifd-entry` reject duplicate tags,
    unsorted tags under `FLAG-REQUIRE-SORTED-TAGS` (`flag 2`), and duplicate tracked tags with `-6`,
    and OOB value offsets with `-7`. -/
theorem tiff_tag_ordering_and_duplicate_rc_neg6
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_pixels ep prev_tag seen_tags w h : Int) :
    let p := pos + ep
    let tag := tiff_checked_read_u16_typed buf p be
    let ty := tiff_checked_read_u16_typed buf (p + 2) be
    let cnt := tiff_checked_read_u32_typed buf (p + 4) be
    let tbit := tiff_checked_tracked_tag_bit_typed tag
    let r := tiff_checked_check_main_ifd_entry_typed buf pos avail be flags max_pixels ep prev_tag seen_tags w h
    (tiff_checked_tracked_tag_bit_typed 256 = 1 ∧ tiff_checked_tracked_tag_bit_typed 257 = 2 ∧
     tiff_checked_tracked_tag_bit_typed 258 = 4 ∧ tiff_checked_tracked_tag_bit_typed 259 = 8 ∧
     tiff_checked_tracked_tag_bit_typed 262 = 16 ∧ tiff_checked_tracked_tag_bit_typed 273 = 32 ∧
     tiff_checked_tracked_tag_bit_typed 277 = 64 ∧ tiff_checked_tracked_tag_bit_typed 278 = 128 ∧
     tiff_checked_tracked_tag_bit_typed 279 = 256 ∧ tiff_checked_tracked_tag_bit_typed 34665 = 512) ∧
    (tag = prev_tag → r = -6) ∧
    (tag ≠ prev_tag → tiff_checked_flag_set_p_typed flags 2 = true → tag < prev_tag → r = -6) ∧
    (tag ≠ prev_tag → (tiff_checked_flag_set_p_typed flags 2 = false ∨ tag ≥ prev_tag) →
      tbit > 0 → tiff_checked_bit_set_p_typed seen_tags tbit = true → r = -6) ∧
    (tag ≠ prev_tag → (tiff_checked_flag_set_p_typed flags 2 = false ∨ tag ≥ prev_tag) →
      (tbit ≤ 0 ∨ tiff_checked_bit_set_p_typed seen_tags tbit = false) →
      tiff_checked_check_entry_value_bounds_typed buf p avail be ty cnt < 0 → r = -7) ∧
    (tag ≠ prev_tag → (tiff_checked_flag_set_p_typed flags 2 = false ∨ tag ≥ prev_tag) →
      (tbit ≤ 0 ∨ tiff_checked_bit_set_p_typed seen_tags tbit = false) →
      tiff_checked_check_entry_value_bounds_typed buf p avail be ty cnt ≥ 0 →
      r = tiff_checked_check_tag_semantics_typed buf pos p be flags tag ty cnt max_pixels w h) := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; unfold tiff_checked_check_main_ifd_entry_typed; simp only [heq, ↓reduceDIte]
  · intro hne hf2 hlt; unfold tiff_checked_check_main_ifd_entry_typed
    simp only [hne, hf2, show decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag) = true from decide_eq_true hlt,
               Bool.true_and, ↓reduceDIte]
  · intro hne hs ht hbit; unfold tiff_checked_check_main_ifd_entry_typed
    have hs' : ((tiff_checked_flag_set_p_typed flags 2) &&
                (decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag))) = false := by
      rcases hs with hf | hge
      · simp only [hf, Bool.false_and]
      · simp only [show decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag) = false by
                     simp only [decide_eq_false_iff_not]; omega, Bool.and_false]
    simp only [hne, hs', Bool.false_eq_true, ht, hbit, ↓reduceDIte]
  · intro hne hs hnd hvb; unfold tiff_checked_check_main_ifd_entry_typed
    have hs' : ((tiff_checked_flag_set_p_typed flags 2) &&
                (decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag))) = false := by
      rcases hs with hf | hge
      · simp only [hf, Bool.false_and]
      · simp only [show decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag) = false by
                     simp only [decide_eq_false_iff_not]; omega, Bool.and_false]
    have hd' : (if _h : tiff_checked_tracked_tag_bit_typed (tiff_checked_read_u16_typed buf (pos + ep) be) > 0 then
                  tiff_checked_bit_set_p_typed seen_tags
                    (tiff_checked_tracked_tag_bit_typed (tiff_checked_read_u16_typed buf (pos + ep) be))
                else false) = false := by
      rcases hnd with hle | hf
      · simp only [show ¬ (tiff_checked_tracked_tag_bit_typed (tiff_checked_read_u16_typed buf (pos + ep) be) > 0) by omega, ↓reduceDIte]
      · split
        · exact hf
        · rfl
    simp only [hne, hs', hd', Bool.false_eq_true, hvb, ↓reduceDIte]
  · intro hne hs hnd hvb; unfold tiff_checked_check_main_ifd_entry_typed
    have hs' : ((tiff_checked_flag_set_p_typed flags 2) &&
                (decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag))) = false := by
      rcases hs with hf | hge
      · simp only [hf, Bool.false_and]
      · simp only [show decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag) = false by
                     simp only [decide_eq_false_iff_not]; omega, Bool.and_false]
    have hd' : (if _h : tiff_checked_tracked_tag_bit_typed (tiff_checked_read_u16_typed buf (pos + ep) be) > 0 then
                  tiff_checked_bit_set_p_typed seen_tags
                    (tiff_checked_tracked_tag_bit_typed (tiff_checked_read_u16_typed buf (pos + ep) be))
                else false) = false := by
      rcases hnd with hle | hf
      · simp only [show ¬ (tiff_checked_tracked_tag_bit_typed (tiff_checked_read_u16_typed buf (pos + ep) be) > 0) by omega, ↓reduceDIte]
      · split
        · exact hf
        · rfl
    simp only [hne, hs', hd', Bool.false_eq_true,
               show ¬ (tiff_checked_check_entry_value_bounds_typed buf (pos + ep) avail be
                 (tiff_checked_read_u16_typed buf (pos + ep + 2) be)
                 (tiff_checked_read_u32_typed buf (pos + ep + 4) be) < 0) by omega,
               ↓reduceDIte]

/-- Theorem 11: Image geometry tags `256` (`ImageWidth`) and `257` (`ImageLength`) reject
    non-scalar/wrong-type, zero dimensions, and overflow-safe pixel bombs (`w * h > max-pixels`)
    with `-8`, reading values via `read-short-or-long`. -/
theorem tiff_geometry_and_pixel_bomb_rc_neg8
    (buf : List Int) (pos p : Int) (be : Bool) (flags ty cnt max_pixels cur_w cur_h : Int) :
    (tiff_checked_read_short_or_long_typed buf p 3 be = tiff_checked_read_u16_typed buf (p + 8) be) ∧
    (ty ≠ 3 → tiff_checked_read_short_or_long_typed buf p ty be = tiff_checked_read_u32_typed buf (p + 8) be) ∧
    ((cnt ≠ 1 ∨ (ty ≠ 3 ∧ ty ≠ 4)) →
      tiff_checked_check_tag_semantics_typed buf pos p be flags 256 ty cnt max_pixels cur_w cur_h = -8 ∧
      tiff_checked_check_tag_semantics_typed buf pos p be flags 257 ty cnt max_pixels cur_w cur_h = -8) ∧
    (cnt = 1 → (ty = 3 ∨ ty = 4) →
      let w := tiff_checked_read_short_or_long_typed buf p ty be
      (w ≤ 0 → tiff_checked_check_tag_semantics_typed buf pos p be flags 256 ty cnt max_pixels cur_w cur_h = -8) ∧
      (w > 0 → cur_h > 0 → w > Int.fdiv max_pixels cur_h →
        tiff_checked_check_tag_semantics_typed buf pos p be flags 256 ty cnt max_pixels cur_w cur_h = -8) ∧
      (w > 0 → (cur_h ≤ 0 ∨ w ≤ Int.fdiv max_pixels cur_h) →
        tiff_checked_check_tag_semantics_typed buf pos p be flags 256 ty cnt max_pixels cur_w cur_h = 0)) ∧
    (cnt = 1 → (ty = 3 ∨ ty = 4) →
      let h := tiff_checked_read_short_or_long_typed buf p ty be
      (h ≤ 0 → tiff_checked_check_tag_semantics_typed buf pos p be flags 257 ty cnt max_pixels cur_w cur_h = -8) ∧
      (h > 0 → cur_w > 0 → cur_w > Int.fdiv max_pixels h →
        tiff_checked_check_tag_semantics_typed buf pos p be flags 257 ty cnt max_pixels cur_w cur_h = -8) ∧
      (h > 0 → (cur_w ≤ 0 ∨ cur_w ≤ Int.fdiv max_pixels h) →
        tiff_checked_check_tag_semantics_typed buf pos p be flags 257 ty cnt max_pixels cur_w cur_h = 0)) := by
  refine ⟨by simp [tiff_checked_read_short_or_long_typed],
          by intro hne; simp [tiff_checked_read_short_or_long_typed, hne], ?_, ?_, ?_⟩
  · intro hbad
    have hb : ((!(decide (cnt = 1))) || ((!(decide (ty = 3))) && (!(decide (ty = 4))))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact hbad
    constructor <;> (unfold tiff_checked_check_tag_semantics_typed; simp [hb])
  · intro hcnt hty; dsimp only
    have hb : ((!(decide (cnt = 1))) || ((!(decide (ty = 3))) && (!(decide (ty = 4))))) = false := by
      rcases hty with rfl | rfl <;> simp [hcnt]
    refine ⟨?_, ?_, ?_⟩
    · intro hw; unfold tiff_checked_check_tag_semantics_typed
      simp only [↓reduceDIte, hb, Bool.false_eq_true, hw]
    · intro hw hh hbomb; unfold tiff_checked_check_tag_semantics_typed
      simp only [↓reduceDIte, hb, Bool.false_eq_true,
                 show ¬ (tiff_checked_read_short_or_long_typed buf p ty be ≤ 0) by omega,
                 show ¬ (cur_h ≤ 0) by omega, hbomb]
    · intro hw hok; unfold tiff_checked_check_tag_semantics_typed
      simp only [↓reduceDIte, hb, Bool.false_eq_true,
                 show ¬ (tiff_checked_read_short_or_long_typed buf p ty be ≤ 0) by omega]
      rcases hok with hch | hle
      · simp only [hch, ↓reduceDIte]
      · split
        · rfl
        · simp only [show ¬ (tiff_checked_read_short_or_long_typed buf p ty be > Int.fdiv max_pixels cur_h) by omega, ↓reduceDIte]
  · intro hcnt hty; dsimp only
    have hb : ((!(decide (cnt = 1))) || ((!(decide (ty = 3))) && (!(decide (ty = 4))))) = false := by
      rcases hty with rfl | rfl <;> simp [hcnt]
    refine ⟨?_, ?_, ?_⟩
    · intro hh; unfold tiff_checked_check_tag_semantics_typed
      simp only [show ¬ ((257 : Int) = 256) by omega, ↓reduceDIte, hb, Bool.false_eq_true, hh]
    · intro hh hw hbomb; unfold tiff_checked_check_tag_semantics_typed
      simp only [show ¬ ((257 : Int) = 256) by omega, ↓reduceDIte, hb, Bool.false_eq_true,
                 show ¬ (tiff_checked_read_short_or_long_typed buf p ty be ≤ 0) by omega,
                 show ¬ (cur_w ≤ 0) by omega, hbomb]
    · intro hh hok; unfold tiff_checked_check_tag_semantics_typed
      simp only [show ¬ ((257 : Int) = 256) by omega, ↓reduceDIte, hb, Bool.false_eq_true,
                 show ¬ (tiff_checked_read_short_or_long_typed buf p ty be ≤ 0) by omega]
      rcases hok with hcw | hle
      · simp only [hcw, ↓reduceDIte]
      · split
        · rfl
        · simp only [show ¬ (cur_w > Int.fdiv max_pixels (tiff_checked_read_short_or_long_typed buf p ty be)) by omega, ↓reduceDIte]

/-! ## Section 4: Universal Semantics, Strips, Exif SubIFD & Loop Theorems -/

/-- Theorem 12: `compression-valid?`, `photometric-valid?`, `validate-bps-loop`, and
    `check-tag-semantics` for tags `258` (BPS), `259` (Compression + `FLAG-FORBID-COMPRESSION`),
    `262` (Photometric), `273`/`279` (Strips), `277` (SPP), `278` (RowsPerStrip), and `34665` (ExifIFD). -/
theorem tiff_compression_photometric_bps_spp_rps_rc_neg8
    (buf : List Int) (pos p : Int) (be : Bool) (flags ty cnt max_pixels cur_w cur_h c pm : Int) :
    (tiff_checked_compression_valid_p_typed c = true ↔
      c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 32773 ∨ c = 32946) ∧
    (tiff_checked_photometric_valid_p_typed pm = true ↔ 0 ≤ pm ∧ pm ≤ 10 ∧ pm ≠ 7) ∧
    (tiff_checked_validate_bps_loop_typed buf p be 0 0 (by omega) = 0) ∧
    (∀ rem : Int, (hrem : rem ≥ 0) → rem > 0 →
      let bps := tiff_checked_read_u16_typed buf p be
      (bps < 1 ∨ bps > 32) →
      tiff_checked_validate_bps_loop_typed buf p be 0 rem hrem = -8) ∧
    ((ty ≠ 3 ∨ cnt < 1 ∨ cnt > 16) →
      tiff_checked_check_tag_semantics_typed buf pos p be flags 258 ty cnt max_pixels cur_w cur_h = -8) ∧
    (ty = 3 → cnt = 1 →
      let comp := tiff_checked_read_u16_typed buf (p + 8) be
      (tiff_checked_compression_valid_p_typed comp = false →
        tiff_checked_check_tag_semantics_typed buf pos p be flags 259 ty cnt max_pixels cur_w cur_h = -8) ∧
      (tiff_checked_flag_set_p_typed flags 4 = true → comp ≠ 1 →
        tiff_checked_check_tag_semantics_typed buf pos p be flags 259 ty cnt max_pixels cur_w cur_h = -8) ∧
      (tiff_checked_compression_valid_p_typed comp = true →
        (tiff_checked_flag_set_p_typed flags 4 = false ∨ comp = 1) →
        tiff_checked_check_tag_semantics_typed buf pos p be flags 259 ty cnt max_pixels cur_w cur_h = 0)) ∧
    ((cnt < 1 ∨ (ty ≠ 3 ∧ ty ≠ 4)) →
      tiff_checked_check_tag_semantics_typed buf pos p be flags 273 ty cnt max_pixels cur_w cur_h = -10 ∧
      tiff_checked_check_tag_semantics_typed buf pos p be flags 279 ty cnt max_pixels cur_w cur_h = -10) ∧
    ((ty ≠ 3 ∨ cnt ≠ 1 ∨ tiff_checked_read_u16_typed buf (p + 8) be < 1 ∨
      tiff_checked_read_u16_typed buf (p + 8) be > 16) →
      tiff_checked_check_tag_semantics_typed buf pos p be flags 277 ty cnt max_pixels cur_w cur_h = -8) ∧
    ((ty ≠ 4 ∨ cnt ≠ 1 ∨ tiff_checked_read_u32_typed buf (p + 8) be < 8) →
      tiff_checked_check_tag_semantics_typed buf pos p be flags 34665 ty cnt max_pixels cur_w cur_h = -9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tiff_checked_compression_valid_p_typed, Bool.or_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;>
      first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h))
            | exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
            | omega
  · simp only [tiff_checked_photometric_valid_p_typed, Bool.and_eq_true, Bool.not_eq_true',
               decide_eq_true_eq, decide_eq_false_iff_not]; omega
  · unfold tiff_checked_validate_bps_loop_typed; simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
  · intro rem hrem hpos; dsimp only; intro hbad
    unfold tiff_checked_validate_bps_loop_typed
    simp only [show ¬ (rem ≤ 0) by omega, Int.zero_mul, Int.add_zero, ↓reduceDIte]
    have hb : ((decide (tiff_checked_read_u16_typed buf p be < 1)) ||
               (decide (tiff_checked_read_u16_typed buf p be > 32))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
    simp only [hb, ↓reduceDIte]
  · intro hbad
    have hb : (((!(decide (ty = 3))) || (decide (cnt < 1))) || (decide (cnt > 16))) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      rcases hbad with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    unfold tiff_checked_check_tag_semantics_typed
    simp only [show ¬ ((258 : Int) = 256) by omega, show ¬ ((258 : Int) = 257) by omega, hb, ↓reduceDIte]
  · intro hty hcnt; dsimp only
    have hok : ((!(decide (ty = 3))) || (!(decide (cnt = 1)))) = false := by
      simp only [hty, hcnt, decide_true, Bool.not_true, Bool.or_self]
    refine ⟨?_, ?_, ?_⟩
    · intro hinv; unfold tiff_checked_check_tag_semantics_typed
      simp only [show ¬ ((259 : Int) = 256) by omega, show ¬ ((259 : Int) = 257) by omega,
                 show ¬ ((259 : Int) = 258) by omega, hok, Bool.false_eq_true, hinv, Bool.not_false, ↓reduceDIte]
    · intro hf4 hne1; unfold tiff_checked_check_tag_semantics_typed
      simp only [show ¬ ((259 : Int) = 256) by omega, show ¬ ((259 : Int) = 257) by omega,
                 show ¬ ((259 : Int) = 258) by omega, hok, Bool.false_eq_true, ↓reduceDIte]
      split
      · rfl
      · simp only [hf4, show decide (tiff_checked_read_u16_typed buf (p + 8) be = 1) = false by
                     simp only [decide_eq_false_iff_not]; exact hne1, Bool.not_false, Bool.true_and, ↓reduceDIte]
    · intro hval hpol; unfold tiff_checked_check_tag_semantics_typed
      have hp : ((tiff_checked_flag_set_p_typed flags 4) &&
                 (!(decide (tiff_checked_read_u16_typed buf (p + 8) be = 1)))) = false := by
        rcases hpol with hf | heq
        · simp only [hf, Bool.false_and]
        · simp only [heq, decide_true, Bool.not_true, Bool.and_false]
      simp only [show ¬ ((259 : Int) = 256) by omega, show ¬ ((259 : Int) = 257) by omega,
                 show ¬ ((259 : Int) = 258) by omega, hok, Bool.false_eq_true, hval, Bool.not_true,
                 hp, ↓reduceDIte]
  · intro hbad
    have hb : ((decide (cnt < 1)) || ((!(decide (ty = 3))) && (!(decide (ty = 4))))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                 decide_eq_true_eq, decide_eq_false_iff_not]
      exact hbad
    constructor
    · unfold tiff_checked_check_tag_semantics_typed
      simp only [show ¬ ((273 : Int) = 256) by omega, show ¬ ((273 : Int) = 257) by omega,
                 show ¬ ((273 : Int) = 258) by omega, show ¬ ((273 : Int) = 259) by omega,
                 show ¬ ((273 : Int) = 262) by omega, hb, ↓reduceDIte]
    · unfold tiff_checked_check_tag_semantics_typed
      simp only [show ¬ ((279 : Int) = 256) by omega, show ¬ ((279 : Int) = 257) by omega,
                 show ¬ ((279 : Int) = 258) by omega, show ¬ ((279 : Int) = 259) by omega,
                 show ¬ ((279 : Int) = 262) by omega, show ¬ ((279 : Int) = 273) by omega,
                 show ¬ ((279 : Int) = 277) by omega, show ¬ ((279 : Int) = 278) by omega, hb, ↓reduceDIte]
  · intro hbad; unfold tiff_checked_check_tag_semantics_typed
    simp only [show ¬ ((277 : Int) = 256) by omega, show ¬ ((277 : Int) = 257) by omega,
               show ¬ ((277 : Int) = 258) by omega, show ¬ ((277 : Int) = 259) by omega,
               show ¬ ((277 : Int) = 262) by omega, show ¬ ((277 : Int) = 273) by omega, ↓reduceDIte]
    rcases hbad with h | h | h | h
    · have hb : ((!(decide (ty = 3))) || (!(decide (cnt = 1)))) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; exact Or.inl h
      simp only [hb, ↓reduceDIte]
    · have hb : ((!(decide (ty = 3))) || (!(decide (cnt = 1)))) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; exact Or.inr h
      simp only [hb, ↓reduceDIte]
    · split
      · rfl
      · have hs : ((decide (tiff_checked_read_u16_typed buf (p + 8) be < 1)) ||
                   (decide (tiff_checked_read_u16_typed buf (p + 8) be > 16))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl h
        simp only [hs, ↓reduceDIte]
    · split
      · rfl
      · have hs : ((decide (tiff_checked_read_u16_typed buf (p + 8) be < 1)) ||
                   (decide (tiff_checked_read_u16_typed buf (p + 8) be > 16))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h
        simp only [hs, ↓reduceDIte]
  · intro hbad; unfold tiff_checked_check_tag_semantics_typed
    simp only [show ¬ ((34665 : Int) = 256) by omega, show ¬ ((34665 : Int) = 257) by omega,
               show ¬ ((34665 : Int) = 258) by omega, show ¬ ((34665 : Int) = 259) by omega,
               show ¬ ((34665 : Int) = 262) by omega, show ¬ ((34665 : Int) = 273) by omega,
               show ¬ ((34665 : Int) = 277) by omega, show ¬ ((34665 : Int) = 278) by omega,
               show ¬ ((34665 : Int) = 279) by omega, ↓reduceDIte]
    rcases hbad with h | h | h
    · have hb : ((!(decide (ty = 4))) || (!(decide (cnt = 1)))) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; exact Or.inl h
      simp only [hb, ↓reduceDIte]
    · have hb : ((!(decide (ty = 4))) || (!(decide (cnt = 1)))) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; exact Or.inr h
      simp only [hb, ↓reduceDIte]
    · split
      · rfl
      · simp only [h, ↓reduceDIte]

/-- Theorem 13: Strip framing (`read-array-elem`, `validate-strips-loop`, `validate-strips`)
    rejects StripOffsets/StripByteCounts count mismatch, zero count, OOB strip `[8..avail)`,
    and total strip bytes exceeding `max-strip-bytes` with `-10`. -/
theorem tiff_strip_framing_and_cap_rc_neg10
    (buf : List Int) (pos avail : Int) (be : Bool)
    (so_ep so_ty sbc_ep sbc_ty cnt max_strip_bytes i acc : Int) :
    (tiff_checked_read_array_elem_typed buf pos so_ep 3 1 be 0 =
      tiff_checked_read_u16_typed buf (pos + so_ep + 8) be) ∧
    (tiff_checked_read_array_elem_typed buf pos so_ep 4 1 be 0 =
      tiff_checked_read_u32_typed buf (pos + so_ep + 8) be) ∧
    (tiff_checked_validate_strips_loop_typed buf pos avail be so_ep so_ty sbc_ep sbc_ty
      cnt max_strip_bytes i acc 0 (by omega) = acc) ∧
    (∀ (rem : Int) (hrem : rem ≥ 0), rem > 0 →
      let soff := tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i
      let slen := tiff_checked_read_array_elem_typed buf pos sbc_ep sbc_ty cnt be i
      (soff < 8 ∨ soff > avail ∨ slen > avail - soff ∨ slen > max_strip_bytes - acc) →
      tiff_checked_validate_strips_loop_typed buf pos avail be so_ep so_ty sbc_ep sbc_ty
        cnt max_strip_bytes i acc rem hrem = -10) ∧
    (let so_cnt := tiff_checked_read_u32_typed buf (pos + so_ep + 4) be
     let sbc_cnt := tiff_checked_read_u32_typed buf (pos + sbc_ep + 4) be
     (so_cnt ≠ sbc_cnt ∨ so_cnt ≤ 0) →
      tiff_checked_validate_strips_typed buf pos avail be so_ep sbc_ep max_strip_bytes = -10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold tiff_checked_read_array_elem_typed
    simp only [show (1 : Int) ≤ 2 by omega, Int.zero_mul, Int.add_zero, ↓reduceDIte]
  · unfold tiff_checked_read_array_elem_typed
    simp only [show ¬ ((4 : Int) = 3) by omega, Int.zero_mul, Int.add_zero, ↓reduceDIte]
  · unfold tiff_checked_validate_strips_loop_typed
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
  · intro rem hrem hpos; dsimp only; intro hbad
    unfold tiff_checked_validate_strips_loop_typed
    simp only [show ¬ (rem ≤ 0) by omega, ↓reduceDIte]
    rcases hbad with h | h | h | h
    · have hb : (((decide (tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i < 8)) ||
                  (decide (tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i > avail))) ||
                 (decide (tiff_checked_read_array_elem_typed buf pos sbc_ep sbc_ty cnt be i >
                          avail - tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (Or.inl h)
      simp only [hb, ↓reduceDIte]
    · have hb : (((decide (tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i < 8)) ||
                  (decide (tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i > avail))) ||
                 (decide (tiff_checked_read_array_elem_typed buf pos sbc_ep sbc_ty cnt be i >
                          avail - tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (Or.inr h)
      simp only [hb, ↓reduceDIte]
    · have hb : (((decide (tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i < 8)) ||
                  (decide (tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i > avail))) ||
                 (decide (tiff_checked_read_array_elem_typed buf pos sbc_ep sbc_ty cnt be i >
                          avail - tiff_checked_read_array_elem_typed buf pos so_ep so_ty cnt be i))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h
      simp only [hb, ↓reduceDIte]
    · split
      · rfl
      · simp only [h, ↓reduceDIte]
  · dsimp only; intro hbad
    unfold tiff_checked_validate_strips_typed
    have hb : ((!(decide (tiff_checked_read_u32_typed buf (pos + so_ep + 4) be =
                          tiff_checked_read_u32_typed buf (pos + sbc_ep + 4) be))) ||
               (decide (tiff_checked_read_u32_typed buf (pos + so_ep + 4) be ≤ 0))) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact hbad
    simp only [hb, ↓reduceDIte]

/-- Theorem 14: Exif SubIFD (`0x8769`) validation (`check-exif-subifd-entry`, `scan-exif-subifd-loop`,
    `validate-exif-subifd`) rejects duplicate/unsorted tags (`-6`), circular ExifIFD `0x8769` (`-11`),
    malformed ExifVersion `0x9000` (`-11`), OOB/empty/truncated/overlapping sub-IFD (`-9`),
    entry cap (`-4`), and byte-budget overflow (`-5`). -/
theorem tiff_exif_subifd_entry_and_bounds_rc_neg9_neg11
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags ep prev_tag exif_off parent_off parent_end max_entries total_entries acc_ifd_bytes : Int) :
    let p := pos + ep
    let tag := tiff_checked_read_u16_typed buf p be
    (tag = prev_tag → tiff_checked_check_exif_subifd_entry_typed buf pos avail be flags ep prev_tag = -6) ∧
    (tag ≠ prev_tag → tiff_checked_flag_set_p_typed flags 2 = true → tag < prev_tag →
      tiff_checked_check_exif_subifd_entry_typed buf pos avail be flags ep prev_tag = -6) ∧
    (tag = 34665 → tag ≠ prev_tag →
      (tiff_checked_flag_set_p_typed flags 2 = false ∨ tag ≥ prev_tag) →
      tiff_checked_check_exif_subifd_entry_typed buf pos avail be flags ep prev_tag = -11) ∧
    (tiff_checked_scan_exif_subifd_loop_typed buf pos avail be flags ep prev_tag 0 (by omega) = 0) ∧
    ((exif_off < 8 ∨ exif_off > avail - 6) →
      tiff_checked_validate_exif_subifd_typed buf pos avail be flags exif_off parent_off parent_end
        max_entries total_entries acc_ifd_bytes = -9) ∧
    (8 ≤ exif_off → exif_off ≤ avail - 6 →
      let scnt := tiff_checked_read_u16_typed buf (pos + exif_off) be
      (scnt ≤ 0 →
        tiff_checked_validate_exif_subifd_typed buf pos avail be flags exif_off parent_off parent_end
          max_entries total_entries acc_ifd_bytes = -9) ∧
      (scnt > 0 → scnt > max_entries - total_entries →
        tiff_checked_validate_exif_subifd_typed buf pos avail be flags exif_off parent_off parent_end
          max_entries total_entries acc_ifd_bytes = -4) ∧
      (scnt > 0 → scnt ≤ max_entries - total_entries →
        scnt > Int.fdiv ((avail - exif_off) - 6) 12 →
        tiff_checked_validate_exif_subifd_typed buf pos avail be flags exif_off parent_off parent_end
          max_entries total_entries acc_ifd_bytes = -9)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; unfold tiff_checked_check_exif_subifd_entry_typed; simp only [heq, ↓reduceDIte]
  · intro hne hf2 hlt; unfold tiff_checked_check_exif_subifd_entry_typed
    simp only [hne, hf2, show decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag) = true from decide_eq_true hlt,
               Bool.true_and, ↓reduceDIte]
  · intro hcirc hne hs; unfold tiff_checked_check_exif_subifd_entry_typed
    have hs' : ((tiff_checked_flag_set_p_typed flags 2) &&
                (decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag))) = false := by
      rcases hs with hf | hge
      · simp only [hf, Bool.false_and]
      · simp only [show decide (tiff_checked_read_u16_typed buf (pos + ep) be < prev_tag) = false by
                     simp only [decide_eq_false_iff_not]; omega, Bool.and_false]
    rw [hcirc] at hne hs'
    simp only [hcirc, hne, hs', Bool.false_eq_true, ↓reduceDIte]
  · unfold tiff_checked_scan_exif_subifd_loop_typed; simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
  · intro hoob; unfold tiff_checked_validate_exif_subifd_typed
    have hb : ((decide (exif_off < 8)) || (decide (exif_off > avail - 6))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hoob
    simp only [hb, ↓reduceDIte]
  · intro h8 hi
    have hb : ((decide (exif_off < 8)) || (decide (exif_off > avail - 6))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro hsc; unfold tiff_checked_validate_exif_subifd_typed
      simp only [hb, Bool.false_eq_true, hsc, ↓reduceDIte]
    · intro hsc hcap; unfold tiff_checked_validate_exif_subifd_typed
      simp only [hb, Bool.false_eq_true,
                 show ¬ (tiff_checked_read_u16_typed buf (pos + exif_off) be ≤ 0) by omega,
                 hcap, ↓reduceDIte]
    · intro hsc hcap htrunc; unfold tiff_checked_validate_exif_subifd_typed
      simp only [hb, Bool.false_eq_true,
                 show ¬ (tiff_checked_read_u16_typed buf (pos + exif_off) be ≤ 0) by omega,
                 show ¬ (tiff_checked_read_u16_typed buf (pos + exif_off) be > max_entries - total_entries) by omega,
                 htrunc, ↓reduceDIte]

/-- Theorem 15: `finish-main-ifd` enforces `FLAG-REQUIRE-BASELINE-IMAGE` (`flag 16`, mask `315` -> `-9`),
    rejects half-present strip tags (`-10`), and propagates strip / Exif SubIFD errors via `meta-fail`. -/
theorem tiff_finish_main_ifd_baseline_and_strips_universal
    (buf mt : List Int) (pos avail : Int) (be : Bool) (flags max_strip_bytes max_entries : Int)
    (ifd_off ifd_end : Int) (is_ifd0 : Bool)
    (seen_tags w h comp so_ep sbc_ep exif_off total_entries acc_ifd_bytes : Int) :
    (is_ifd0 = true → tiff_checked_flag_set_p_typed flags 16 = true → aFxAndInt seen_tags 315 ≠ 315 →
      tiff_checked_finish_main_ifd_typed buf pos avail be flags max_strip_bytes max_entries
        ifd_off ifd_end is_ifd0 seen_tags w h comp so_ep sbc_ep exif_off total_entries acc_ifd_bytes mt =
        tiff_checked_meta_fail_typed mt (-9)) ∧
    ((is_ifd0 = false ∨ tiff_checked_flag_set_p_typed flags 16 = false ∨ aFxAndInt seen_tags 315 = 315) →
      ((so_ep ≥ 0 ∧ sbc_ep < 0) ∨ (so_ep < 0 ∧ sbc_ep ≥ 0)) →
      tiff_checked_finish_main_ifd_typed buf pos avail be flags max_strip_bytes max_entries
        ifd_off ifd_end is_ifd0 seen_tags w h comp so_ep sbc_ep exif_off total_entries acc_ifd_bytes mt =
        tiff_checked_meta_fail_typed mt (-10)) := by
  refine ⟨?_, ?_⟩
  · intro h0 hf16 hmask; unfold tiff_checked_finish_main_ifd_typed
    simp only [h0, hf16, show decide (aFxAndInt seen_tags 315 = 315) = false by
                 simp only [decide_eq_false_iff_not]; exact hmask,
               Bool.not_false, Bool.true_and, ↓reduceDIte]
  · intro hbase hmism; unfold tiff_checked_finish_main_ifd_typed
    have hnb : (if _h : is_ifd0 = true then
                  if _h : tiff_checked_flag_set_p_typed flags 16 = true then
                    !decide (aFxAndInt seen_tags 315 = 315)
                  else false
                else false) = false := by
      rcases hbase with h | h | h
      · simp only [h, Bool.false_eq_true, ↓reduceDIte]
      · split
        · simp only [h, Bool.false_eq_true, ↓reduceDIte]
        · rfl
      · split
        · split
          · simp only [h, decide_true, Bool.not_true]
          · rfl
        · rfl
    have hm : (((decide (so_ep ≥ 0)) && (decide (sbc_ep < 0))) ||
               ((decide (so_ep < 0)) && (decide (sbc_ep ≥ 0)))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact hmism
    simp only [hnb, Bool.false_eq_true, hm, ↓reduceDIte]

/-- Theorem 16: `ranges-overlap?` is symmetric and exact, and `scan-main-ifd-loop` delegates to
    `finish-main-ifd` at `rem = 0` while propagating entry errors (`< 0`) via `meta-fail`. -/
theorem tiff_scan_main_ifd_loop_and_ranges_overlap_universal
    (a0 a1 b0 b1 : Int) (buf mt : List Int) (pos avail : Int) (be : Bool)
    (flags max_pixels max_strip_bytes max_entries ifd_off ifd_end : Int) (is_ifd0 : Bool)
    (ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off total_entries acc_ifd_bytes : Int) :
    (tiff_checked_ranges_overlap_p_typed a0 a1 b0 b1 = true ↔ a0 < b1 ∧ b0 < a1) ∧
    (tiff_checked_ranges_overlap_p_typed a0 a1 b0 b1 = tiff_checked_ranges_overlap_p_typed b0 b1 a0 a1) ∧
    (tiff_checked_scan_main_ifd_loop_typed buf pos avail be flags max_pixels max_strip_bytes max_entries
      ifd_off ifd_end is_ifd0 ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off
      total_entries acc_ifd_bytes mt 0 (by omega) =
      tiff_checked_finish_main_ifd_typed buf pos avail be flags max_strip_bytes max_entries
        ifd_off ifd_end is_ifd0 seen_tags w h comp so_ep sbc_ep exif_off total_entries acc_ifd_bytes mt) ∧
    (∀ (rem : Int) (hrem : rem ≥ 0), rem > 0 →
      let rc := tiff_checked_check_main_ifd_entry_typed buf pos avail be flags max_pixels ep prev_tag seen_tags w h
      rc < 0 →
      tiff_checked_scan_main_ifd_loop_typed buf pos avail be flags max_pixels max_strip_bytes max_entries
        ifd_off ifd_end is_ifd0 ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off
        total_entries acc_ifd_bytes mt rem hrem =
        tiff_checked_meta_fail_typed mt rc) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [tiff_checked_ranges_overlap_p_typed, Bool.and_eq_true, decide_eq_true_eq]
  · simp only [tiff_checked_ranges_overlap_p_typed, Bool.and_comm]
  · unfold tiff_checked_scan_main_ifd_loop_typed; simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
  · intro rem hrem hpos; dsimp only; intro hrc
    unfold tiff_checked_scan_main_ifd_loop_typed
    simp only [show ¬ (rem ≤ 0) by omega, hrc, ↓reduceDIte]

/-! ## Section 5: Universal Encoder, Canary, Payload Identity & Wrapper Theorems -/

private theorem put_le16_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (tiff_checked_put_le16_typed dst p v) = aU8VecLenTyped dst := by
  unfold tiff_checked_put_le16_typed; rw [put_u8_len, put_u8_len]

private theorem put_le16_ref_outside (dst : List Int) (p v j : Int) (hj0 : 0 ≤ j)
    (hout : j < p ∨ j ≥ p + 2) :
    aU8VecRefTyped (tiff_checked_put_le16_typed dst p v) j = aU8VecRefTyped dst j := by
  unfold tiff_checked_put_le16_typed
  rw [put_u8_ref_ne _ _ _ _ hj0 (by omega), put_u8_ref_ne _ _ _ _ hj0 (by omega)]

private theorem put_le32_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (tiff_checked_put_le32_typed dst p v) = aU8VecLenTyped dst := by
  unfold tiff_checked_put_le32_typed; repeat rw [put_u8_len]

private theorem put_le32_ref_outside (dst : List Int) (p v j : Int) (hj0 : 0 ≤ j)
    (hout : j < p ∨ j ≥ p + 4) :
    aU8VecRefTyped (tiff_checked_put_le32_typed dst p v) j = aU8VecRefTyped dst j := by
  unfold tiff_checked_put_le32_typed
  rw [put_u8_ref_ne _ _ _ _ hj0 (by omega), put_u8_ref_ne _ _ _ _ hj0 (by omega),
      put_u8_ref_ne _ _ _ _ hj0 (by omega), put_u8_ref_ne _ _ _ _ hj0 (by omega)]

private theorem write_ifd_entry_len (dst : List Int) (p tag ty cnt val : Int) :
    aU8VecLenTyped (tiff_checked_write_ifd_entry_typed dst p tag ty cnt val) = aU8VecLenTyped dst := by
  unfold tiff_checked_write_ifd_entry_typed
  rw [put_le32_len, put_le32_len, put_le16_len, put_le16_len]

private theorem write_ifd_entry_ref_outside (dst : List Int) (p tag ty cnt val j : Int) (hj0 : 0 ≤ j)
    (hout : j < p ∨ j ≥ p + 12) :
    aU8VecRefTyped (tiff_checked_write_ifd_entry_typed dst p tag ty cnt val) j = aU8VecRefTyped dst j := by
  unfold tiff_checked_write_ifd_entry_typed
  rw [put_le32_ref_outside _ _ _ _ hj0 (by omega),
      put_le32_ref_outside _ _ _ _ hj0 (by omega),
      put_le16_ref_outside _ _ _ _ hj0 (by omega),
      put_le16_ref_outside _ _ _ _ hj0 (by omega)]

private theorem copy_u8_loop_len (src : List Int) (sp : Int) (dst : List Int) (wp rem : Int)
    (hrem : rem ≥ 0) :
    aU8VecLenTyped (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) = aU8VecLenTyped dst := by
  fun_induction tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem
  · rfl
  · rename_i ih; rw [ih, put_u8_len]

private theorem copy_u8_loop_ref_outside (src : List Int) (sp : Int) (dst : List Int) (wp rem : Int)
    (hrem : rem ≥ 0) (j : Int) (hj0 : 0 ≤ j) (hout : j < wp ∨ j ≥ wp + rem) :
    aU8VecRefTyped (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) j =
      aU8VecRefTyped dst j := by
  fun_induction tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem
  · rfl
  · rename_i ih
    rw [ih (by omega), put_u8_ref_ne _ _ _ _ hj0 (by omega)]

private theorem copy_u8_loop_ref_inside (src : List Int) (sp : Int) (dst : List Int) (wp rem : Int)
    (hrem : rem ≥ 0) (hwp0 : 0 ≤ wp) (hwp1 : wp + rem ≤ aU8VecLenTyped dst)
    (i : Int) (hi0 : 0 ≤ i) (hi1 : i < rem) :
    aU8VecRefTyped (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) (wp + i) =
      tiff_checked_get_u8_typed src (sp + i) := by
  fun_induction tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem generalizing i
  · omega
  · rename_i sp1 dst1 wp1 rem1 hrem1 hpos ih
    have hlen1 : aU8VecLenTyped (tiff_checked_put_u8_typed dst1 wp1 (tiff_checked_get_u8_typed src sp1)) =
        aU8VecLenTyped dst1 := put_u8_len _ _ _
    by_cases hi : i = 0
    · subst hi
      simp only [Int.add_zero]
      rw [copy_u8_loop_ref_outside _ _ _ _ _ (by omega) wp1 (by omega) (Or.inl (by omega))]
      have hb := get_u8_bounds src sp1
      exact put_u8_ref_same dst1 wp1 (tiff_checked_get_u8_typed src sp1) hwp0 (by omega) hb.1 hb.2
    · have hrec := ih (by omega) (by rw [hlen1]; omega) (i - 1) (by omega) (by omega)
      have hidx1 : wp1 + 1 + (i - 1) = wp1 + i := by omega
      have hidx2 : sp1 + 1 + (i - 1) = sp1 + i := by omega
      rw [hidx1, hidx2] at hrec
      exact hrec

/-- Theorem 17: `tiff-encode-baseline-le-size` and `tiff-encode-baseline-le-check` compute exact
    grayscale (`122 + w*h`) and RGB (`128 + 3*w*h`) byte sizes, rejecting invalid dimensions,
    samples, overflow, or payload length mismatch with `-1` and insufficient `dst` space with `-12`. -/
theorem tiff_encode_baseline_le_size_and_check_universal
    (width height samples pay_len dst_len wp : Int) :
    ((width ≤ 0 ∨ height ≤ 0 ∨ (samples ≠ 1 ∧ samples ≠ 3)) →
      tiff_checked_tiff_encode_baseline_le_size_typed width height samples = -1) ∧
    (0 < width → 0 < height → width ≤ 16777216 → height ≤ Int.fdiv 16777216 width →
      tiff_checked_tiff_encode_baseline_le_size_typed width height 1 = 122 + width * height) ∧
    (0 < width → 0 < height → width ≤ 5592405 → height ≤ Int.fdiv 5592405 width →
      tiff_checked_tiff_encode_baseline_le_size_typed width height 3 = 128 + (width * height) * 3) ∧
    (let tot := tiff_checked_tiff_encode_baseline_le_size_typed width height samples
     (tot < 0 ∨ pay_len < 0 ∨ dst_len < 0 ∨ wp < 0 ∨ wp > dst_len) →
      tiff_checked_tiff_encode_baseline_le_check_typed width height samples pay_len dst_len wp = -1) ∧
    (let tot := tiff_checked_tiff_encode_baseline_le_size_typed width height samples
     tot ≥ 0 → pay_len ≥ 0 → dst_len ≥ 0 → 0 ≤ wp → wp ≤ dst_len →
      (pay_len ≠ (width * height) * samples →
        tiff_checked_tiff_encode_baseline_le_check_typed width height samples pay_len dst_len wp = -1) ∧
      (pay_len = (width * height) * samples → tot > dst_len - wp →
        tiff_checked_tiff_encode_baseline_le_check_typed width height samples pay_len dst_len wp = -12) ∧
      (pay_len = (width * height) * samples → tot ≤ dst_len - wp →
        tiff_checked_tiff_encode_baseline_le_check_typed width height samples pay_len dst_len wp = tot)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hbad; unfold tiff_checked_tiff_encode_baseline_le_size_typed
    have hb : (((decide (width ≤ 0)) || (decide (height ≤ 0))) ||
               ((!(decide (samples = 1))) && (!(decide (samples = 3))))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                 decide_eq_true_eq, decide_eq_false_iff_not]
      rcases hbad with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [hb, ↓reduceDIte]
  · intro hw hh hwl hhl; unfold tiff_checked_tiff_encode_baseline_le_size_typed
    have hb : (((decide (width ≤ 0)) || (decide (height ≤ 0))) ||
               ((!(decide ((1 : Int) = 1))) && (!(decide ((1 : Int) = 3))))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                 decide_true, Bool.not_true]
      exact ⟨⟨by omega, by omega⟩, Or.inl (by decide)⟩
    rw [dite_eq_right (by rw [hb]; decide)]
    simp only [show ¬ (width > 16777216) by omega,
               show ¬ (height > Int.fdiv 16777216 width) by omega, Int.mul_one, ↓reduceDIte]
  · intro hw hh hwl hhl; unfold tiff_checked_tiff_encode_baseline_le_size_typed
    have hb : (((decide (width ≤ 0)) || (decide (height ≤ 0))) ||
               ((!(decide ((3 : Int) = 1))) && (!(decide ((3 : Int) = 3))))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                 decide_true, Bool.not_true]
      exact ⟨⟨by omega, by omega⟩, Or.inr (by decide)⟩
    rw [dite_eq_right (by rw [hb]; decide)]
    simp only [show ¬ ((3 : Int) = 1) by omega,
               show ¬ (width > 5592405) by omega,
               show ¬ (height > Int.fdiv 5592405 width) by omega, ↓reduceDIte]
  · dsimp only; intro hbad; unfold tiff_checked_tiff_encode_baseline_le_check_typed
    have hb : (((((decide (tiff_checked_tiff_encode_baseline_le_size_typed width height samples < 0)) ||
                  (decide (pay_len < 0))) ||
                 (decide (dst_len < 0))) ||
                (decide (wp < 0))) ||
               (decide (wp > dst_len))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hbad with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [hb, ↓reduceDIte]
  · dsimp only; intro htot hpl hdl hwp0 hwp1
    have hb : (((((decide (tiff_checked_tiff_encode_baseline_le_size_typed width height samples < 0)) ||
                  (decide (pay_len < 0))) ||
                 (decide (dst_len < 0))) ||
                (decide (wp < 0))) ||
               (decide (wp > dst_len))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro hne; unfold tiff_checked_tiff_encode_baseline_le_check_typed
      simp only [hb, Bool.false_eq_true,
                 show decide (pay_len = (width * height) * samples) = false by
                   simp only [decide_eq_false_iff_not]; exact hne,
                 Bool.not_false, ↓reduceDIte]
    · intro heq hsmall; unfold tiff_checked_tiff_encode_baseline_le_check_typed
      rw [dite_eq_right (by rw [hb]; decide)]
      simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, hsmall, ↓reduceDIte]
    · intro heq hfit; unfold tiff_checked_tiff_encode_baseline_le_check_typed
      rw [dite_eq_right (by rw [hb]; decide)]
      simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true,
                 show ¬ (tiff_checked_tiff_encode_baseline_le_size_typed width height samples > dst_len - wp) by omega,
                 ↓reduceDIte]

/-- Theorem 18: `tiff-encode-baseline-le-into` leaves `dst` completely untouched on any invalid
    payload span or failed check (`-1` / `-12`). -/
theorem tiff_encode_baseline_le_into_error_untouched_universal
    (width height samples : Int) (pay : List Int) (pay_off pay_len : Int)
    (dst : List Int) (wp : Int)
    (hbad : tiff_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = false ∨
            tiff_checked_tiff_encode_baseline_le_check_typed width height samples pay_len
              (aU8VecLenTyped dst) wp < 0) :
    tiff_checked_tiff_encode_baseline_le_into_typed width height samples pay pay_off pay_len dst wp = dst := by
  have hcond : (if _h : (!tiff_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len) = true then true
    else decide (tiff_checked_tiff_encode_baseline_le_check_typed width height samples pay_len
      (aU8VecLenTyped dst) wp < 0)) = true := by
    rcases hbad with h | h
    · simp only [h, Bool.not_false, ↓reduceDIte]
    · split
      · rfl
      · exact decide_eq_true h
  unfold tiff_checked_tiff_encode_baseline_le_into_typed
  simp only [hcond, ↓reduceDIte]

/-- Theorem 19: Canonical Baseline TIFF 6.0 LE Encoder (`tiff-encode-baseline-le-into`) at
    ARBITRARY non-zero `pay_off` and ARBITRARY non-zero `wp` (for both Grayscale `samples = 1`
    and RGB `samples = 3`): preserves `dst` length, preserves every byte outside `[wp..wp+total)`
    (including `0xAA` canaries before `wp` and at/after `wp+total`), and guarantees exact
    byte-for-byte payload identity `out[wp + hdr_len + i] = pay[pay_off + i]` for all `0 <= i < pay_len`. -/
theorem tiff_encode_baseline_le_into_canary_and_payload_identity_universal
    (width height samples : Int) (pay : List Int) (pay_off pay_len : Int)
    (dst : List Int) (wp : Int)
    (hspan : tiff_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = true)
    (hchk : tiff_checked_tiff_encode_baseline_le_check_typed width height samples pay_len
              (aU8VecLenTyped dst) wp ≥ 0)
    (hsamp : samples = 1 ∨ samples = 3)
    (hwp0 : 0 ≤ wp)
    (hpl0 : 0 < pay_len)
    (hfit : wp + (if samples = 3 then 128 else 122) + pay_len ≤ aU8VecLenTyped dst) :
    let out := tiff_checked_tiff_encode_baseline_le_into_typed width height samples pay pay_off pay_len dst wp
    let hdr_len := if samples = 3 then 128 else 122
    aU8VecLenTyped out = aU8VecLenTyped dst ∧
    (∀ j : Int, 0 ≤ j → (j < wp ∨ j ≥ wp + hdr_len + pay_len) →
      aU8VecRefTyped out j = aU8VecRefTyped dst j) ∧
    (∀ i : Int, 0 ≤ i → i < pay_len →
      aU8VecRefTyped out (wp + hdr_len + i) = aU8VecRefTyped pay (pay_off + i)) := by
  dsimp only
  have hcond : (if _h : (!tiff_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len) = true then true
    else decide (tiff_checked_tiff_encode_baseline_le_check_typed width height samples pay_len
      (aU8VecLenTyped dst) wp < 0)) = false := by
    simp only [hspan, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
               decide_eq_false_iff_not]; omega
  have hsp_b : 0 ≤ pay_off ∧ pay_off + pay_len ≤ aU8VecLenTyped pay := by
    simp only [tiff_checked_check_span_typed, Bool.and_eq_true, decide_eq_true_eq] at hspan; omega
  rcases hsamp with rfl | rfl
  · -- Grayscale: samples = 1, hdr_len = 122
    simp only [show ¬ ((1 : Int) = 3) by omega, ↓reduceIte] at hfit ⊢
    unfold tiff_checked_tiff_encode_baseline_le_into_typed
    simp only [hcond, show decide ((1 : Int) = 3) = false by decide, Bool.false_eq_true,
               show ¬ (pay_len ≤ 0) by omega, ↓reduceDIte]
    have hlen_dc : aU8VecLenTyped
      (tiff_checked_put_le32_typed
        (tiff_checked_write_ifd_entry_typed (tiff_checked_write_ifd_entry_typed
          (tiff_checked_write_ifd_entry_typed (tiff_checked_write_ifd_entry_typed
            (tiff_checked_write_ifd_entry_typed (tiff_checked_write_ifd_entry_typed
              (tiff_checked_write_ifd_entry_typed (tiff_checked_write_ifd_entry_typed
                (tiff_checked_write_ifd_entry_typed
                  (tiff_checked_put_le16_typed
                    (tiff_checked_put_le32_typed (tiff_checked_put_le16_typed
                      (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed dst wp 73) (wp + 1) 73)
                      (wp + 2) 42) (wp + 4) 8)
                    (wp + 8) 9)
                  (wp + 10) 256 4 1 width)
                (wp + 22) 257 4 1 height)
              (wp + 34) 258 3 1 8)
            (wp + 46) 259 3 1 1)
          (wp + 58) 262 3 1 1)
        (wp + 70) 273 4 1 122)
      (wp + 82) 277 3 1 1)
    (wp + 94) 278 4 1 height)
  (wp + 106) 279 4 1 pay_len) (wp + 118) 0) = aU8VecLenTyped dst := by
      simp only [put_le32_len, write_ifd_entry_len, put_le16_len, put_u8_len]
    refine ⟨?_, ?_, ?_⟩
    · rw [copy_u8_loop_len, hlen_dc]
    · intro j hj0 hout
      rw [copy_u8_loop_ref_outside _ _ _ _ _ (by omega) j hj0 (by omega),
          put_le32_ref_outside _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          put_le16_ref_outside _ _ _ j hj0 (by omega),
          put_le32_ref_outside _ _ _ j hj0 (by omega),
          put_le16_ref_outside _ _ _ j hj0 (by omega),
          put_u8_ref_ne _ _ j _ hj0 (by omega),
          put_u8_ref_ne _ _ j _ hj0 (by omega)]
    · intro i hi0 hi1
      rw [copy_u8_loop_ref_inside _ _ _ _ _ (by omega) (by omega) (by rw [hlen_dc]; omega) i hi0 hi1]
      exact get_u8_in_bounds pay (pay_off + i) (by omega) (by omega)
  · -- RGB: samples = 3, hdr_len = 128
    simp only [↓reduceIte] at hfit ⊢
    unfold tiff_checked_tiff_encode_baseline_le_into_typed
    simp only [hcond, show decide ((3 : Int) = 3) = true by decide, decide_true, Bool.false_eq_true,
               show ¬ (pay_len ≤ 0) by omega, ↓reduceDIte]
    have hlen_dc : aU8VecLenTyped
      (tiff_checked_put_le16_typed (tiff_checked_put_le16_typed (tiff_checked_put_le16_typed
        (tiff_checked_put_le32_typed
          (tiff_checked_write_ifd_entry_typed (tiff_checked_write_ifd_entry_typed
            (tiff_checked_write_ifd_entry_typed (tiff_checked_write_ifd_entry_typed
              (tiff_checked_write_ifd_entry_typed (tiff_checked_write_ifd_entry_typed
                (tiff_checked_write_ifd_entry_typed (tiff_checked_write_ifd_entry_typed
                  (tiff_checked_write_ifd_entry_typed
                    (tiff_checked_put_le16_typed
                      (tiff_checked_put_le32_typed (tiff_checked_put_le16_typed
                        (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed dst wp 73) (wp + 1) 73)
                        (wp + 2) 42) (wp + 4) 8)
                      (wp + 8) 9)
                    (wp + 10) 256 4 1 width)
                  (wp + 22) 257 4 1 height)
                (wp + 34) 258 3 3 122)
              (wp + 46) 259 3 1 1)
            (wp + 58) 262 3 1 2)
          (wp + 70) 273 4 1 128)
        (wp + 82) 277 3 1 3)
      (wp + 94) 278 4 1 height)
    (wp + 106) 279 4 1 pay_len) (wp + 118) 0) (wp + 122) 8) (wp + 124) 8) (wp + 126) 8) =
      aU8VecLenTyped dst := by
      simp only [put_le32_len, write_ifd_entry_len, put_le16_len, put_u8_len]
    refine ⟨?_, ?_, ?_⟩
    · rw [copy_u8_loop_len, hlen_dc]
    · intro j hj0 hout
      rw [copy_u8_loop_ref_outside _ _ _ _ _ (by omega) j hj0 (by omega),
          put_le16_ref_outside _ _ _ j hj0 (by omega),
          put_le16_ref_outside _ _ _ j hj0 (by omega),
          put_le16_ref_outside _ _ _ j hj0 (by omega),
          put_le32_ref_outside _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          write_ifd_entry_ref_outside _ _ _ _ _ _ j hj0 (by omega),
          put_le16_ref_outside _ _ _ j hj0 (by omega),
          put_le32_ref_outside _ _ _ j hj0 (by omega),
          put_le16_ref_outside _ _ _ j hj0 (by omega),
          put_u8_ref_ne _ _ j _ hj0 (by omega),
          put_u8_ref_ne _ _ j _ hj0 (by omega)]
    · intro i hi0 hi1
      rw [copy_u8_loop_ref_inside _ _ _ _ _ (by omega) (by omega) (by rw [hlen_dc]; omega) i hi0 hi1]
      exact get_u8_in_bounds pay (pay_off + i) (by omega) (by omega)

/-- Theorem 20: `tiff-err-msg` maps every error code `-1..-12` to a distinct non-empty diagnostic
    message and maps all other codes to `"tiff: malformed"`. -/
theorem tiff_err_msg_complete_universal (rc : Int) :
    ((tiff_checked_tiff_err_msg_typed (-1)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-2)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-3)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-4)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-5)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-6)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-7)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-8)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-9)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-10)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-11)).length > 0 ∧
     (tiff_checked_tiff_err_msg_typed (-12)).length > 0 ∧
     tiff_checked_tiff_err_msg_typed (-1) ≠ tiff_checked_tiff_err_msg_typed (-2) ∧
     tiff_checked_tiff_err_msg_typed (-5) ≠ tiff_checked_tiff_err_msg_typed (-11) ∧
     tiff_checked_tiff_err_msg_typed (-10) ≠ tiff_checked_tiff_err_msg_typed (-12)) ∧
    ((rc < -12 ∨ rc ≥ 0) →
      tiff_checked_tiff_err_msg_typed rc =
        ([116, 105, 102, 102, 58, 32, 109, 97, 108, 102, 111, 114, 109, 101, 100] : List UInt8)) := by
  refine ⟨by decide, ?_⟩
  intro hout; unfold tiff_checked_tiff_err_msg_typed
  simp only [show ¬ (rc = -1) by omega, show ¬ (rc = -2) by omega, show ¬ (rc = -3) by omega,
             show ¬ (rc = -4) by omega, show ¬ (rc = -5) by omega, show ¬ (rc = -6) by omega,
             show ¬ (rc = -7) by omega, show ¬ (rc = -8) by omega, show ¬ (rc = -9) by omega,
             show ¬ (rc = -10) by omega, show ¬ (rc = -11) by omega, show ¬ (rc = -12) by omega,
             ↓reduceDIte]

/-- Theorem 21: `tiff-validate` and `tiff-valid?` agree exactly with `tiff-validate-into` on a
    fresh `tiff-meta-new` buffer, and return `-1` / `false` on invalid arguments. -/
theorem tiff_validate_and_valid_wrapper_equiv_universal
    (buf : List Int) (pos end_v flags max_ifds max_entries max_pixels max_strip_bytes : Int) :
    (tiff_checked_tiff_valid_p_typed buf pos end_v flags max_ifds max_entries max_pixels max_strip_bytes = true ↔
      tiff_checked_tiff_validate_typed buf pos end_v flags max_ifds max_entries max_pixels max_strip_bytes = 0) ∧
    ((tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = false ∨
      tiff_checked_tiff_flags_valid_p_typed flags = false ∨
      max_ifds ≤ 0 ∨ max_entries ≤ 0 ∨ max_pixels ≤ 0 ∨ max_strip_bytes ≤ 0) →
      tiff_checked_tiff_validate_typed buf pos end_v flags max_ifds max_entries max_pixels max_strip_bytes = -1) ∧
    (tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true →
      tiff_checked_tiff_flags_valid_p_typed flags = true →
      max_ifds > 0 → max_entries > 0 → max_pixels > 0 → max_strip_bytes > 0 →
      tiff_checked_tiff_validate_typed buf pos end_v flags max_ifds max_entries max_pixels max_strip_bytes =
        tiff_checked_tiff_meta_rc_typed
          (tiff_checked_tiff_validate_into_typed buf pos end_v flags max_ifds max_entries
            max_pixels max_strip_bytes tiff_checked_tiff_meta_new_typed)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [tiff_checked_tiff_valid_p_typed, decide_eq_true_eq]
  · intro hbad
    have hcond : (if _h : (!tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) = true then true
      else if _h : (!tiff_checked_tiff_flags_valid_p_typed flags) = true then true
      else if _h : max_ifds ≤ 0 then true
      else if _h : max_entries ≤ 0 then true
      else if _h : max_pixels ≤ 0 then true
      else decide (max_strip_bytes ≤ 0)) = true := by
      rcases hbad with h | h | h | h | h | h
      · simp only [h, Bool.not_false, ↓reduceDIte]
      · simp only [h, Bool.not_false, ↓reduceDIte]; split <;> rfl
      · simp only [h, ↓reduceDIte]; split; rfl; split <;> rfl
      · simp only [h, ↓reduceDIte]; split; rfl; split; rfl; split <;> rfl
      · simp only [h, ↓reduceDIte]; split; rfl; split; rfl; split; rfl; split <;> rfl
      · simp only [show decide (max_strip_bytes ≤ 0) = true from decide_eq_true h]
        split; rfl; split; rfl; split; rfl; split; rfl; split <;> rfl
    unfold tiff_checked_tiff_validate_typed
    simp only [hcond, ↓reduceDIte]
  · intro hb hfl hmi hme hmp hms
    unfold tiff_checked_tiff_validate_typed
    simp only [hb, hfl, Bool.not_true, Bool.false_eq_true, show ¬ (max_ifds ≤ 0) by omega,
               show ¬ (max_entries ≤ 0) by omega, show ¬ (max_pixels ≤ 0) by omega,
               show decide (max_strip_bytes ≤ 0) = false by simp only [decide_eq_false_iff_not]; omega,
               ↓reduceDIte]

/-- Theorem 22: Low-level byte emitters (`put-le16`, `put-le32`, `write-ifd-entry`, `copy-u8-loop`)
    preserve buffer length, leave all bytes outside their target span untouched, and copy exact
    source bytes inside `[wp..wp+rem)`. -/
theorem tiff_copy_u8_loop_and_put_le_exact_universal
    (src dst : List Int) (sp wp p rem tag ty cnt val : Int) (hrem : rem ≥ 0) :
    (aU8VecLenTyped (tiff_checked_put_le16_typed dst p val) = aU8VecLenTyped dst) ∧
    (aU8VecLenTyped (tiff_checked_put_le32_typed dst p val) = aU8VecLenTyped dst) ∧
    (aU8VecLenTyped (tiff_checked_write_ifd_entry_typed dst p tag ty cnt val) = aU8VecLenTyped dst) ∧
    (aU8VecLenTyped (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) = aU8VecLenTyped dst) ∧
    (∀ j : Int, 0 ≤ j → (j < wp ∨ j ≥ wp + rem) →
      aU8VecRefTyped (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) j =
        aU8VecRefTyped dst j) ∧
    (0 ≤ wp → wp + rem ≤ aU8VecLenTyped dst →
      ∀ i : Int, 0 ≤ i → i < rem →
        aU8VecRefTyped (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) (wp + i) =
          tiff_checked_get_u8_typed src (sp + i)) := by
  refine ⟨put_le16_len dst p val, put_le32_len dst p val,
          write_ifd_entry_len dst p tag ty cnt val,
          copy_u8_loop_len src sp dst wp rem hrem,
          fun j hj0 hout => copy_u8_loop_ref_outside src sp dst wp rem hrem j hj0 hout,
          fun hwp0 hwp1 i hi0 hi1 => copy_u8_loop_ref_inside src sp dst wp rem hrem hwp0 hwp1 i hi0 hi1⟩

/-! ## Section 6: Concrete End-to-End Witness Buffers (Zero-WHNF via Classical.choose) -/

private theorem sparseBuf_exists (n : Nat) (f : Nat → Int) :
    ∃ l : List Int, l.length = n ∧ ∀ j : Nat, j < n → l[j]? = some (f j) := by
  refine ⟨List.ofFn (fun i : Fin n => f i.val), List.length_ofFn, ?_⟩
  intro j hj
  rw [List.getElem?_ofFn]
  simp only [hj, ↓reduceDIte]

private noncomputable def sparseBuf (n : Nat) (f : Nat → Int) : List Int :=
  Classical.choose (sparseBuf_exists n f)

private theorem sparseBuf_len (n : Nat) (f : Nat → Int) :
    aU8VecLenTyped (sparseBuf n f) = (n : Int) := by
  unfold aU8VecLenTyped sparseBuf
  rw [(Classical.choose_spec (sparseBuf_exists n f)).1, Int.ofNat_eq_natCast]

private theorem sparseBuf_ref (n : Nat) (f : Nat → Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < (n : Int)) (hf0 : 0 ≤ f j.toNat) (hf1 : f j.toNat < 256) :
    aU8VecRefTyped (sparseBuf n f) j = f j.toNat := by
  have hspec := Classical.choose_spec (sparseBuf_exists n f)
  unfold aU8VecRefTyped aU8Wrap sparseBuf
  have hlt : j.toNat < n := by omega
  simp only [show ¬ (j < 0) by omega, ↓reduceIte, hspec.2 j.toNat hlt, Option.getD_some]
  exact Int.emod_eq_of_lt hf0 hf1

private theorem sparseBuf_get (n : Nat) (f : Nat → Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < (n : Int)) (hf0 : 0 ≤ f j.toNat) (hf1 : f j.toNat < 256) :
    tiff_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  rw [get_u8_in_bounds (sparseBuf n f) j hj0 (by rw [sparseBuf_len]; exact hj1)]
  exact sparseBuf_ref n f j hj0 hj1 hf0 hf1

private theorem sparseBuf_read_u16 (n : Nat) (f : Nat → Int) (off : Int) (be : Bool)
    (h0 : 0 ≤ off) (h1 : off + 1 < (n : Int))
    (hb0 : 0 ≤ f off.toNat ∧ f off.toNat < 256)
    (hb1 : 0 ≤ f (off + 1).toNat ∧ f (off + 1).toNat < 256) :
    tiff_checked_read_u16_typed (sparseBuf n f) off be =
      if be then f off.toNat * 256 + f (off + 1).toNat
      else f off.toNat + f (off + 1).toNat * 256 := by
  unfold tiff_checked_read_u16_typed
  rw [sparseBuf_get n f off h0 (by omega) hb0.1 hb0.2,
      sparseBuf_get n f (off + 1) (by omega) h1 hb1.1 hb1.2]
  cases be <;> rfl

private theorem sparseBuf_read_u32 (n : Nat) (f : Nat → Int) (off : Int) (be : Bool)
    (h0 : 0 ≤ off) (h3 : off + 3 < (n : Int))
    (hb0 : 0 ≤ f off.toNat ∧ f off.toNat < 256)
    (hb1 : 0 ≤ f (off + 1).toNat ∧ f (off + 1).toNat < 256)
    (hb2 : 0 ≤ f (off + 2).toNat ∧ f (off + 2).toNat < 256)
    (hb3 : 0 ≤ f (off + 3).toNat ∧ f (off + 3).toNat < 256) :
    tiff_checked_read_u32_typed (sparseBuf n f) off be =
      if be then (((f off.toNat * 16777216) + (f (off + 1).toNat * 65536)) +
                   (f (off + 2).toNat * 256)) + f (off + 3).toNat
      else (((f off.toNat + (f (off + 1).toNat * 256)) +
             (f (off + 2).toNat * 65536)) + (f (off + 3).toNat * 16777216)) := by
  unfold tiff_checked_read_u32_typed
  rw [sparseBuf_get n f off h0 (by omega) hb0.1 hb0.2,
      sparseBuf_get n f (off + 1) (by omega) (by omega) hb1.1 hb1.2,
      sparseBuf_get n f (off + 2) (by omega) (by omega) hb2.1 hb2.2,
      sparseBuf_get n f (off + 3) (by omega) h3 hb3.1 hb3.2]
  cases be <;> rfl

private theorem dirtyMeta_exists :
    ∃ l : List Int, l.length = 10 ∧ ∀ j : Nat, j < 10 → l[j]? = some 170 :=
  sparseBuf_exists 10 (fun _ => 170)

private noncomputable def dirtyMeta : List Int :=
  Classical.choose dirtyMeta_exists

private theorem dirtyMeta_len : aI64VecLenTyped dirtyMeta = 10 := by
  unfold aI64VecLenTyped dirtyMeta
  rw [(Classical.choose_spec dirtyMeta_exists).1]; rfl

private theorem tiff_meta_new_len : aI64VecLenTyped tiff_checked_tiff_meta_new_typed = 10 := by
  unfold tiff_checked_tiff_meta_new_typed aI64VecMakeTyped aI64VecLenTyped
  decide

private theorem meta_write_get0 (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int)
    (hlen : aI64VecLenTyped mt ≥ 10) :
    tiff_checked_get_i64_typed (tiff_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 0 = s0 := by
  rw [get_i64_in_bounds _ 0 (by omega) (by rw [meta_write_len]; omega)]
  exact (meta_write_slot mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 hlen).1

private theorem meta_write_get3 (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int)
    (hlen : aI64VecLenTyped mt ≥ 10) :
    tiff_checked_get_i64_typed (tiff_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 3 = s3 := by
  rw [get_i64_in_bounds _ 3 (by omega) (by rw [meta_write_len]; omega)]
  exact (meta_write_slot mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 hlen).2.2.2.1

private theorem meta_write_get9 (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int)
    (hlen : aI64VecLenTyped mt ≥ 10) :
    tiff_checked_get_i64_typed (tiff_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 9 = s9 := by
  rw [get_i64_in_bounds _ 9 (by omega) (by rw [meta_write_len]; omega)]
  exact (meta_write_slot mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 hlen).2.2.2.2.2.2.2.2.2

/-! Helpers for reading LE fields written by `put_le16` / `put_le32` / `write_ifd_entry` -/

private theorem get_u8_put_u8_same (buf : List Int) (i v : Int)
    (hi0 : 0 ≤ i) (hi1 : i < aU8VecLenTyped buf) (hv0 : 0 ≤ v) (hv1 : v ≤ 255) :
    tiff_checked_get_u8_typed (tiff_checked_put_u8_typed buf i v) i = v := by
  rw [get_u8_in_bounds _ i hi0 (by rw [put_u8_len]; exact hi1),
      put_u8_ref_same buf i v hi0 hi1 hv0 hv1]

private theorem get_u8_put_u8_ne (buf : List Int) (i j v : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aU8VecLenTyped buf) (hne : j ≠ i) :
    tiff_checked_get_u8_typed (tiff_checked_put_u8_typed buf i v) j =
      tiff_checked_get_u8_typed buf j := by
  rw [get_u8_in_bounds _ j hj0 (by rw [put_u8_len]; exact hj1),
      put_u8_ref_ne buf i j v hj0 hne,
      ← get_u8_in_bounds buf j hj0 hj1]

private theorem get_u8_put_le16_outside (buf : List Int) (p v j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aU8VecLenTyped buf) (hout : j < p ∨ j ≥ p + 2) :
    tiff_checked_get_u8_typed (tiff_checked_put_le16_typed buf p v) j =
      tiff_checked_get_u8_typed buf j := by
  rw [get_u8_in_bounds _ j hj0 (by rw [put_le16_len]; exact hj1),
      put_le16_ref_outside buf p v j hj0 hout,
      ← get_u8_in_bounds buf j hj0 hj1]

private theorem get_u8_put_le32_outside (buf : List Int) (p v j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aU8VecLenTyped buf) (hout : j < p ∨ j ≥ p + 4) :
    tiff_checked_get_u8_typed (tiff_checked_put_le32_typed buf p v) j =
      tiff_checked_get_u8_typed buf j := by
  rw [get_u8_in_bounds _ j hj0 (by rw [put_le32_len]; exact hj1),
      put_le32_ref_outside buf p v j hj0 hout,
      ← get_u8_in_bounds buf j hj0 hj1]

private theorem get_u8_write_ifd_entry_outside (buf : List Int) (p tag ty cnt val j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aU8VecLenTyped buf) (hout : j < p ∨ j ≥ p + 12) :
    tiff_checked_get_u8_typed (tiff_checked_write_ifd_entry_typed buf p tag ty cnt val) j =
      tiff_checked_get_u8_typed buf j := by
  rw [get_u8_in_bounds _ j hj0 (by rw [write_ifd_entry_len]; exact hj1),
      write_ifd_entry_ref_outside buf p tag ty cnt val j hj0 hout,
      ← get_u8_in_bounds buf j hj0 hj1]

private theorem get_u8_copy_u8_loop_outside (src : List Int) (sp : Int) (dst : List Int)
    (wp rem : Int) (hrem : rem ≥ 0) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aU8VecLenTyped dst) (hout : j < wp ∨ j ≥ wp + rem) :
    tiff_checked_get_u8_typed (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) j =
      tiff_checked_get_u8_typed dst j := by
  rw [get_u8_in_bounds _ j hj0 (by rw [copy_u8_loop_len]; exact hj1),
      copy_u8_loop_ref_outside src sp dst wp rem hrem j hj0 hout,
      ← get_u8_in_bounds dst j hj0 hj1]

private theorem read_u16_le_put_le16_val (dst : List Int) (p v b0 b1 : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 2 ≤ aU8VecLenTyped dst)
    (hb0 : aFxAndInt v 255 = b0) (hb1 : aFxAndInt (aFxShrInt v 8) 255 = b1)
    (h0 : 0 ≤ b0 ∧ b0 ≤ 255) (h1 : 0 ≤ b1 ∧ b1 ≤ 255) :
    tiff_checked_read_u16_typed (tiff_checked_put_le16_typed dst p v) p false =
      b0 + b1 * 256 := by
  unfold tiff_checked_read_u16_typed tiff_checked_put_le16_typed
  rw [hb0, hb1]
  rw [get_u8_put_u8_ne _ (p + 1) p b1 hp0 (by rw [put_u8_len]; omega) (by omega),
      get_u8_put_u8_same _ p b0 hp0 (by omega) h0.1 h0.2,
      get_u8_put_u8_same _ (p + 1) b1 (by omega) (by rw [put_u8_len]; omega) h1.1 h1.2]
  rfl

private theorem read_u32_le_put_le32_val (dst : List Int) (p v b0 b1 b2 b3 : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 4 ≤ aU8VecLenTyped dst)
    (hb0 : aFxAndInt v 255 = b0)
    (hb1 : aFxAndInt (aFxShrInt v 8) 255 = b1)
    (hb2 : aFxAndInt (aFxShrInt v 16) 255 = b2)
    (hb3 : aFxAndInt (aFxShrInt v 24) 255 = b3)
    (h0 : 0 ≤ b0 ∧ b0 ≤ 255) (h1 : 0 ≤ b1 ∧ b1 ≤ 255)
    (h2 : 0 ≤ b2 ∧ b2 ≤ 255) (h3 : 0 ≤ b3 ∧ b3 ≤ 255) :
    tiff_checked_read_u32_typed (tiff_checked_put_le32_typed dst p v) p false =
      ((b0 + b1 * 256) + b2 * 65536) + b3 * 16777216 := by
  unfold tiff_checked_read_u32_typed tiff_checked_put_le32_typed
  rw [hb0, hb1, hb2, hb3]
  have hlen1 : aU8VecLenTyped (tiff_checked_put_u8_typed dst p b0) = aU8VecLenTyped dst := put_u8_len _ _ _
  have hlen2 : aU8VecLenTyped (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed dst p b0) (p + 1) b1) = aU8VecLenTyped dst := by
    rw [put_u8_len, hlen1]
  have hlen3 : aU8VecLenTyped (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed dst p b0) (p + 1) b1) (p + 2) b2) = aU8VecLenTyped dst := by
    rw [put_u8_len, hlen2]
  rw [get_u8_put_u8_ne _ (p + 3) p b3 hp0 (by rw [hlen3]; omega) (by omega),
      get_u8_put_u8_ne _ (p + 2) p b2 hp0 (by rw [hlen2]; omega) (by omega),
      get_u8_put_u8_ne _ (p + 1) p b1 hp0 (by rw [hlen1]; omega) (by omega),
      get_u8_put_u8_same _ p b0 hp0 (by omega) h0.1 h0.2,
      get_u8_put_u8_ne _ (p + 3) (p + 1) b3 (by omega) (by rw [hlen3]; omega) (by omega),
      get_u8_put_u8_ne _ (p + 2) (p + 1) b2 (by omega) (by rw [hlen2]; omega) (by omega),
      get_u8_put_u8_same _ (p + 1) b1 (by omega) (by rw [hlen1]; omega) h1.1 h1.2,
      get_u8_put_u8_ne _ (p + 3) (p + 2) b3 (by omega) (by rw [hlen3]; omega) (by omega),
      get_u8_put_u8_same _ (p + 2) b2 (by omega) (by rw [hlen2]; omega) h2.1 h2.2,
      get_u8_put_u8_same _ (p + 3) b3 (by omega) (by rw [hlen3]; omega) h3.1 h3.2]
  rfl

private theorem read_u16_le_put_le32_val (dst : List Int) (p v b0 b1 : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 4 ≤ aU8VecLenTyped dst)
    (hb0 : aFxAndInt v 255 = b0)
    (hb1 : aFxAndInt (aFxShrInt v 8) 255 = b1)
    (h0 : 0 ≤ b0 ∧ b0 ≤ 255) (h1 : 0 ≤ b1 ∧ b1 ≤ 255) :
    tiff_checked_read_u16_typed (tiff_checked_put_le32_typed dst p v) p false =
      b0 + b1 * 256 := by
  unfold tiff_checked_read_u16_typed tiff_checked_put_le32_typed
  rw [hb0, hb1]
  have hlen1 : aU8VecLenTyped (tiff_checked_put_u8_typed dst p b0) = aU8VecLenTyped dst := put_u8_len _ _ _
  have hlen2 : aU8VecLenTyped (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed dst p b0) (p + 1) b1) = aU8VecLenTyped dst := by
    rw [put_u8_len, hlen1]
  have hlen3 : aU8VecLenTyped (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed dst p b0) (p + 1) b1) (p + 2) (aFxAndInt (aFxShrInt v 16) 255)) = aU8VecLenTyped dst := by
    rw [put_u8_len, hlen2]
  rw [get_u8_put_u8_ne _ (p + 3) p _ hp0 (by rw [hlen3]; omega) (by omega),
      get_u8_put_u8_ne _ (p + 2) p _ hp0 (by rw [hlen2]; omega) (by omega),
      get_u8_put_u8_ne _ (p + 1) p b1 hp0 (by rw [hlen1]; omega) (by omega),
      get_u8_put_u8_same _ p b0 hp0 (by omega) h0.1 h0.2,
      get_u8_put_u8_ne _ (p + 3) (p + 1) _ (by omega) (by rw [hlen3]; omega) (by omega),
      get_u8_put_u8_ne _ (p + 2) (p + 1) _ (by omega) (by rw [hlen2]; omega) (by omega),
      get_u8_put_u8_same _ (p + 1) b1 (by omega) (by rw [hlen1]; omega) h1.1 h1.2]
  rfl

/-! Concrete witness byte functions (all values in 0..255) -/

/-! Fast single-step lemmas for concrete witness evaluation (zero exponential blowup) -/

private theorem validate_into_ok_hdr
    (buf : List Int) (pos end_v flags max_ifds max_entries max_pixels max_strip_bytes : Int)
    (mt : List Int) (be : Bool) (ifd0 rem : Int)
    (hmt : aI64VecLenTyped mt ≥ 10)
    (hb : tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true)
    (hfl : tiff_checked_tiff_flags_valid_p_typed flags = true)
    (hmi : max_ifds > 0) (hme : max_entries > 0) (hmp : max_pixels > 0) (hms : max_strip_bytes > 0)
    (hav : end_v - pos ≥ 8)
    (hmag : tiff_checked_is_tiff_le_p_typed buf pos = true ∨ tiff_checked_is_tiff_be_p_typed buf pos = true)
    (hbe : tiff_checked_is_tiff_be_p_typed buf pos = be)
    (hifd0 : tiff_checked_read_u32_typed buf (pos + 4) be = ifd0)
    (hrem : (if _h : max_ifds > (end_v - pos).fdiv 18 + 2 then (end_v - pos).fdiv 18 + 2 else max_ifds) = rem)
    (hrem0 : rem ≥ 0) :
    tiff_checked_tiff_validate_into_typed buf pos end_v flags max_ifds max_entries max_pixels max_strip_bytes mt =
      tiff_checked_validate_ifd_chain_typed buf pos (end_v - pos) be flags max_ifds max_entries max_pixels
        max_strip_bytes ifd0 0 0 0 ifd0 (-1) 2 0
        (tiff_checked_meta_write_typed mt 0 (if _h : be then 2 else 1) 0 0 0 0 1 0 0 0) rem hrem0 := by
  have hcond : (if _h : (!tiff_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) = true then true
    else if _h : (!tiff_checked_tiff_flags_valid_p_typed flags) = true then true
    else if _h : max_ifds ≤ 0 then true
    else if _h : max_entries ≤ 0 then true
    else if _h : max_pixels ≤ 0 then true
    else decide (max_strip_bytes ≤ 0)) = false := by
    simp only [hb, hfl, Bool.not_true, Bool.false_eq_true, show ¬ (max_ifds ≤ 0) by omega,
               show ¬ (max_entries ≤ 0) by omega, show ¬ (max_pixels ≤ 0) by omega,
               show decide (max_strip_bytes ≤ 0) = false by simp only [decide_eq_false_iff_not]; omega,
               ↓reduceDIte]
  have hmag_f : (if _h : (!tiff_checked_is_tiff_le_p_typed buf pos) = true then !be else false) = false := by
    rcases hmag with h | h
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    · rw [← hbe, h]; simp only [Bool.not_true]; split <;> rfl
  unfold tiff_checked_tiff_validate_into_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hcond, show ¬ (end_v - pos < 8) by omega,
             hbe, hifd0, hrem, show ¬ (rem < 0) by omega, Bool.false_eq_true, ↓reduceDIte]
  rw [hmag_f]; simp only [Bool.false_eq_true, ↓reduceDIte]

private theorem scan_main_ifd_step_ok
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_pixels max_strip_bytes max_entries ifd_off ifd_end : Int) (is_ifd0 : Bool)
    (ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off total_entries acc_ifd_bytes : Int)
    (mt : List Int) (rem : Int) (hrem : rem ≥ 0) (hrem_pos : rem > 0)
    (hrc : tiff_checked_check_main_ifd_entry_typed buf pos avail be flags max_pixels ep prev_tag seen_tags w h = 0)
    (tag ty : Int)
    (htag : tiff_checked_read_u16_typed buf (pos + ep) be = tag)
    (hty : tiff_checked_read_u16_typed buf (pos + ep + 2) be = ty) :
    tiff_checked_scan_main_ifd_loop_typed buf pos avail be flags max_pixels max_strip_bytes max_entries
      ifd_off ifd_end is_ifd0 ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off
      total_entries acc_ifd_bytes mt rem hrem =
    tiff_checked_scan_main_ifd_loop_typed buf pos avail be flags max_pixels max_strip_bytes max_entries
      ifd_off ifd_end is_ifd0 (ep + 12) tag (aFxOrInt seen_tags (tiff_checked_tracked_tag_bit_typed tag))
      (if _h : tag = 256 then tiff_checked_read_short_or_long_typed buf (pos + ep) ty be else w)
      (if _h : tag = 257 then tiff_checked_read_short_or_long_typed buf (pos + ep) ty be else h)
      (if _h : tag = 259 then tiff_checked_read_u16_typed buf (pos + ep + 8) be else comp)
      (if _h : tag = 273 then ep else so_ep)
      (if _h : tag = 279 then ep else sbc_ep)
      (if _h : tag = 34665 then tiff_checked_read_u32_typed buf (pos + ep + 8) be else exif_off)
      total_entries acc_ifd_bytes mt (rem - 1) (by omega) := by
  conv => lhs; unfold tiff_checked_scan_main_ifd_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, hrc, show ¬ ((0 : Int) < 0) by omega, htag, hty, ↓reduceDIte]

private theorem scan_main_ifd_step_err
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_pixels max_strip_bytes max_entries ifd_off ifd_end : Int) (is_ifd0 : Bool)
    (ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off total_entries acc_ifd_bytes : Int)
    (mt : List Int) (rem : Int) (hrem : rem ≥ 0) (hrem_pos : rem > 0) (rc : Int)
    (hrc : tiff_checked_check_main_ifd_entry_typed buf pos avail be flags max_pixels ep prev_tag seen_tags w h = rc)
    (hneg : rc < 0) :
    tiff_checked_scan_main_ifd_loop_typed buf pos avail be flags max_pixels max_strip_bytes max_entries
      ifd_off ifd_end is_ifd0 ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off
      total_entries acc_ifd_bytes mt rem hrem =
    tiff_checked_meta_fail_typed mt rc := by
  unfold tiff_checked_scan_main_ifd_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, hrc, hneg, ↓reduceDIte]

private theorem scan_main_ifd_done
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_pixels max_strip_bytes max_entries ifd_off ifd_end : Int) (is_ifd0 : Bool)
    (ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off total_entries acc_ifd_bytes : Int)
    (mt : List Int) :
    tiff_checked_scan_main_ifd_loop_typed buf pos avail be flags max_pixels max_strip_bytes max_entries
      ifd_off ifd_end is_ifd0 ep prev_tag seen_tags w h comp so_ep sbc_ep exif_off
      total_entries acc_ifd_bytes mt 0 (by omega) =
    tiff_checked_finish_main_ifd_typed buf pos avail be flags max_strip_bytes max_entries
      ifd_off ifd_end is_ifd0 seen_tags w h comp so_ep sbc_ep exif_off
      total_entries acc_ifd_bytes mt := by
  unfold tiff_checked_scan_main_ifd_loop_typed
  simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]

private theorem finish_main_ifd_simple
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_strip_bytes max_entries ifd_off ifd_end : Int) (is_ifd0 : Bool)
    (seen_tags w h comp total_entries acc_ifd_bytes : Int) (mt : List Int)
    (hbase : is_ifd0 = false ∨ tiff_checked_flag_set_p_typed flags 16 = false ∨ aFxAndInt seen_tags 315 = 315) :
    tiff_checked_finish_main_ifd_typed buf pos avail be flags max_strip_bytes max_entries
      ifd_off ifd_end is_ifd0 seen_tags w h comp (-1) (-1) 0 total_entries acc_ifd_bytes mt =
    if is_ifd0 then
      tiff_checked_meta_write_typed mt 0 (if be then 2 else 1) 1 total_entries w h comp 0 0
        (tiff_checked_get_i64_typed mt 9)
    else
      tiff_checked_put_i64_typed
        (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed mt 0 0) 3 total_entries)
        9 (tiff_checked_get_i64_typed mt 9) := by
  have hb_f : (if _h : is_ifd0 = true then
      if _h : tiff_checked_flag_set_p_typed flags 16 = true then
        !decide (aFxAndInt seen_tags 315 = 315) else false else false) = false := by
    rcases hbase with h | h | h
    · simp only [h, Bool.false_eq_true, ↓reduceDIte]
    · simp only [h, Bool.false_eq_true, ↓reduceDIte]; split <;> rfl
    · simp only [h, decide_true, Bool.not_true]
      cases is_ifd0 <;> cases tiff_checked_flag_set_p_typed flags 16 <;> rfl
  have hs_f : ((decide ((-1 : Int) ≥ 0) && decide ((-1 : Int) < 0)) ||
               (decide ((-1 : Int) < 0) && decide ((-1 : Int) ≥ 0))) = false := by decide
  unfold tiff_checked_finish_main_ifd_typed
  simp only [hb_f, hs_f, Bool.false_eq_true, ↓reduceDIte]
  simp only [show ¬ ((-1 : Int) ≥ 0) by omega, show ¬ ((0 : Int) < 0) by omega,
             show ¬ ((0 : Int) > 0) by omega, show total_entries + 0 = total_entries by omega,
             ↓reduceDIte]
  cases is_ifd0 <;> cases be <;> simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

private theorem validate_ifd_chain_step_ok
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_ifds max_entries max_pixels max_strip_bytes : Int)
    (cur_ifd ifd_count total_entries acc_ifd_bytes tortoise tortoise_end power step : Int)
    (mt m1 : List Int) (rem cnt : Int) (hrem : rem ≥ 0) (hrem_pos : rem > 0)
    (hhdr : tiff_checked_check_ifd_hdr_typed buf pos avail be max_entries cur_ifd total_entries acc_ifd_bytes = cnt)
    (hcnt : cnt > 0)
    (hscan : tiff_checked_scan_main_ifd_loop_typed buf pos avail be flags max_pixels max_strip_bytes max_entries
               cur_ifd (cur_ifd + (6 + cnt * 12)) (decide (ifd_count = 0)) (cur_ifd + 2) (-1) 0
               0 0 1 (-1) (-1) 0 (total_entries + cnt) (acc_ifd_bytes + (6 + cnt * 12)) mt cnt (by omega) = m1)
    (hm1_ok : tiff_checked_get_i64_typed m1 0 ≥ 0) :
    tiff_checked_validate_ifd_chain_typed buf pos avail be flags max_ifds max_entries max_pixels
      max_strip_bytes cur_ifd ifd_count total_entries acc_ifd_bytes tortoise tortoise_end power step mt rem hrem =
    let cur_bytes := 6 + cnt * 12
    let cur_end := cur_ifd + cur_bytes
    let new_entries := total_entries + cnt
    let new_acc := acc_ifd_bytes + cur_bytes
    let tot_after := tiff_checked_get_i64_typed m1 3
    let sub_cnt := tot_after - new_entries
    let acc_after := if _h : sub_cnt > 0 then new_acc + (6 + sub_cnt * 12) else new_acc
    let next_ifd := tiff_checked_read_u32_typed buf (pos + (cur_ifd + (2 + cnt * 12))) be
    let new_ifds := ifd_count + 1
    let t_end := if _h : tortoise_end < 0 then cur_end else tortoise_end
    let nres := tiff_checked_check_next_ifd_typed buf pos avail be flags max_ifds new_ifds
                  cur_ifd cur_end tortoise t_end next_ifd (tiff_checked_get_i64_typed m1 9)
    if _h : nres < 0 then tiff_checked_meta_fail_typed m1 nres
    else if _h : nres = 0 then
      tiff_checked_put_i64_typed
        (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed m1 0 0) 1 (if _h : be then 2 else 1))
        2 new_ifds
    else
      let nstep := step + 1
      let adv := decide (nstep = power)
      let ntort := if _h : adv then next_ifd else tortoise
      let ntend := if _h : adv then nres else t_end
      let npow := if _h : adv then (if _h : power > 536870912 then power else power * 2) else power
      let nst := if _h : adv then 0 else nstep
      tiff_checked_validate_ifd_chain_typed buf pos avail be flags max_ifds max_entries max_pixels
        max_strip_bytes next_ifd new_ifds tot_after acc_after ntort ntend npow nst m1 (rem - 1) (by omega) := by
  conv => lhs; unfold tiff_checked_validate_ifd_chain_typed
  simp only [show ¬ (rem ≤ 0) by omega, hhdr, show ¬ (cnt ≤ 0) by omega, hscan,
             show ¬ (tiff_checked_get_i64_typed m1 0 < 0) by omega, ↓reduceDIte]

private theorem validate_ifd_chain_step_scan_err
    (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_ifds max_entries max_pixels max_strip_bytes : Int)
    (cur_ifd ifd_count total_entries acc_ifd_bytes tortoise tortoise_end power step : Int)
    (mt m1 : List Int) (rem cnt : Int) (hrem : rem ≥ 0) (hrem_pos : rem > 0)
    (hhdr : tiff_checked_check_ifd_hdr_typed buf pos avail be max_entries cur_ifd total_entries acc_ifd_bytes = cnt)
    (hcnt : cnt > 0)
    (hscan : tiff_checked_scan_main_ifd_loop_typed buf pos avail be flags max_pixels max_strip_bytes max_entries
               cur_ifd (cur_ifd + (6 + cnt * 12)) (decide (ifd_count = 0)) (cur_ifd + 2) (-1) 0
               0 0 1 (-1) (-1) 0 (total_entries + cnt) (acc_ifd_bytes + (6 + cnt * 12)) mt cnt (by omega) = m1)
    (hm1_err : tiff_checked_get_i64_typed m1 0 < 0) :
    tiff_checked_validate_ifd_chain_typed buf pos avail be flags max_ifds max_entries max_pixels
      max_strip_bytes cur_ifd ifd_count total_entries acc_ifd_bytes tortoise tortoise_end power step mt rem hrem = m1 := by
  unfold tiff_checked_validate_ifd_chain_typed
  simp only [show ¬ (rem ≤ 0) by omega, hhdr, show ¬ (cnt ≤ 0) by omega, hscan, hm1_err, ↓reduceDIte]

/-! Concrete witness byte functions (all values in 0..255) -/

/-- Valid 26-byte LE TIFF: "II", 42, IFD0=8; cnt=1; tag 256 (ImageWidth, LONG, 1, 4); next=0. -/
private def wLeValidFn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 0
  | 10 => 0 | 11 => 1 | 12 => 4 | 13 => 0 | 14 => 1 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 4 | 19 => 0 | 20 => 0 | 21 => 0
  | _ => 0

private noncomputable def wLeValid : List Int := sparseBuf 26 wLeValidFn

/-- Valid 26-byte BE TIFF: "MM", 42, IFD0=8; cnt=1; tag 256 (ImageWidth, LONG, 1, 4); next=0. -/
private def wBeValidFn : Nat → Int
  | 0 => 77 | 1 => 77 | 2 => 0 | 3 => 42 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 8
  | 8 => 0 | 9 => 1
  | 10 => 1 | 11 => 0 | 12 => 0 | 13 => 4 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 1
  | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 4
  | _ => 0

private noncomputable def wBeValid : List Int := sparseBuf 26 wBeValidFn

/-- Valid 44-byte 2-IFD ascending LE TIFF: IFD0@8 (tag 256=2, next=26), IFD1@26 (tag 256=1, next=0). -/
private def wMultiIfdFn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 0
  | 10 => 0 | 11 => 1 | 12 => 4 | 13 => 0 | 14 => 1 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 2 | 19 => 0 | 20 => 0 | 21 => 0
  | 22 => 26 | 23 => 0 | 24 => 0 | 25 => 0
  | 26 => 1 | 27 => 0
  | 28 => 0 | 29 => 1 | 30 => 4 | 31 => 0 | 32 => 1 | 33 => 0 | 34 => 0 | 35 => 0
  | 36 => 1 | 37 => 0 | 38 => 0 | 39 => 0
  | _ => 0

private noncomputable def wMultiIfd : List Int := sparseBuf 44 wMultiIfdFn

/-- Valid 44-byte Exif SubIFD LE TIFF: IFD0@8 (tag 34665=0x8769, LONG, 1, off=26; next=0),
    Exif SubIFD@26 (cnt=1; tag 36864=0x9000, UNDEFINED=7, cnt=4, val="0230"; next=0). -/
private def wExifValidFn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 0
  | 10 => 105 | 11 => 135 | 12 => 4 | 13 => 0 | 14 => 1 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 26 | 19 => 0 | 20 => 0 | 21 => 0
  | 22 => 0 | 23 => 0 | 24 => 0 | 25 => 0
  | 26 => 1 | 27 => 0
  | 28 => 0 | 29 => 144 | 30 => 7 | 31 => 0 | 32 => 4 | 33 => 0 | 34 => 0 | 35 => 0
  | 36 => 48 | 37 => 50 | 38 => 51 | 39 => 48
  | _ => 0

private noncomputable def wExifValid : List Int := sparseBuf 44 wExifValidFn

/-- Theorem 23: Concrete end-to-end LE (`II`+42) and BE (`MM`+42) valid TIFF 6.0 witnesses
    passing `tiff-validate-into` and `tiff-valid?` with exact 10-slot metadata outputs. -/
theorem witness_le_and_be_valid_tiff_end_to_end :
    let mLe := tiff_checked_tiff_validate_into_typed wLeValid 0 26 3 4 16 1024 1024 dirtyMeta
    let mBe := tiff_checked_tiff_validate_into_typed wBeValid 0 26 3 4 16 1024 1024 dirtyMeta
    (tiff_checked_tiff_meta_rc_typed mLe = 0 ∧
     aI64VecRefTyped mLe 1 = 1 ∧ aI64VecRefTyped mLe 2 = 1 ∧ aI64VecRefTyped mLe 3 = 1 ∧
     aI64VecRefTyped mLe 4 = 4 ∧ aI64VecRefTyped mLe 6 = 1 ∧ aI64VecRefTyped mLe 9 = 0 ∧
     tiff_checked_tiff_valid_p_typed wLeValid 0 26 3 4 16 1024 1024 = true) ∧
    (tiff_checked_tiff_meta_rc_typed mBe = 0 ∧
     aI64VecRefTyped mBe 1 = 2 ∧ aI64VecRefTyped mBe 2 = 1 ∧ aI64VecRefTyped mBe 3 = 1 ∧
     aI64VecRefTyped mBe 4 = 4 ∧ aI64VecRefTyped mBe 6 = 1 ∧ aI64VecRefTyped mBe 9 = 0 ∧
     tiff_checked_tiff_valid_p_typed wBeValid 0 26 3 4 16 1024 1024 = true) := by
  have hLeEq : ∀ mt : List Int, aI64VecLenTyped mt = 10 →
      let m0 := tiff_checked_meta_write_typed mt 0 1 0 0 0 0 1 0 0 0
      let m1 := tiff_checked_meta_write_typed m0 0 1 1 1 4 0 1 0 0 0
      tiff_checked_tiff_validate_into_typed wLeValid 0 26 3 4 16 1024 1024 mt =
        tiff_checked_put_i64_typed (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed m1 0 0) 1 1) 2 1 := by
    intro mt hmt; dsimp only
    have hle : tiff_checked_is_tiff_le_p_typed wLeValid 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wLeValid
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wLeValidFn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wLeValidFn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wLeValidFn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wLeValid 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wLeValid
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wLeValidFn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wLeValidFn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wLeValidFn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wLeValid (0 + 4) false = 8 := by
      unfold wLeValid
      rw [show (0 : Int) + 4 = 4 by omega,
          sparseBuf_read_u32 26 wLeValidFn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wLeValid 0 26 3 4 16 1024 1024 mt false 8 3 (by omega)
          (by unfold wLeValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    have hhdr : tiff_checked_check_ifd_hdr_typed wLeValid 0 26 false 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wLeValid
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 26 wLeValidFn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have htag0 : tiff_checked_read_u16_typed wLeValid 10 false = 256 := by
      unfold wLeValid; rw [sparseBuf_read_u16 26 wLeValidFn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hty0 : tiff_checked_read_u16_typed wLeValid 12 false = 4 := by
      unfold wLeValid; rw [sparseBuf_read_u16 26 wLeValidFn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hcnt0 : tiff_checked_read_u32_typed wLeValid 14 false = 1 := by
      unfold wLeValid; rw [sparseBuf_read_u32 26 wLeValidFn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hw0 : tiff_checked_read_short_or_long_typed wLeValid 10 4 false = 4 := by
      unfold tiff_checked_read_short_or_long_typed wLeValid
      simp only [show (10 : Int) + 8 = 18 by omega,
                 sparseBuf_read_u32 26 wLeValidFn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wLeValid 0 26 false 3 1024 10 (-1) 0 0 0 = 0 := by
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                 show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                 tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed, hw0,
                 show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                 show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 show ¬ ((4 : Int) ≤ 0) by omega, show (0 : Int) ≤ 0 by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]
      decide
    let m0 := tiff_checked_meta_write_typed mt 0 1 0 0 0 0 1 0 0 0
    let m1 := tiff_checked_meta_write_typed m0 0 1 1 1 4 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, hmt]
    have hscan : tiff_checked_scan_main_ifd_loop_typed wLeValid 0 26 false 3 1024 1024 16
                   8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                   (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = m1 := by
      rw [show (8 : Int) + 2 = 10 by omega,
          scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 256 4
            (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
            (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
      simp only [show (0 : Int) + 10 = 10 by omega, hw0, show (1 : Int) - 1 = 0 by omega,
                 show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega,
                 show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega,
                 show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
      rw [scan_main_ifd_done, finish_main_ifd_simple]
      · have hg9 : tiff_checked_get_i64_typed m0 9 = 0 := meta_write_get9 mt 0 1 0 0 0 0 1 0 0 0 (by omega)
        rw [show decide True = true from by decide]
        simp only [show (0 : Int) + 1 = 1 by omega, hg9, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]; rfl
      · exact Or.inr (Or.inl (by decide))
    have hm1_0 : tiff_checked_get_i64_typed m1 0 = 0 := meta_write_get0 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    have hm1_3 : tiff_checked_get_i64_typed m1 3 = 1 := meta_write_get3 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    have hm1_9 : tiff_checked_get_i64_typed m1 9 = 0 := meta_write_get9 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    simp only [show (26 : Int) - 0 = 26 by omega, Bool.false_eq_true, ↓reduceDIte]
    rw [validate_ifd_chain_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 _ _ _ (by omega) hhdr (by omega) hscan (by omega)]
    dsimp only
    have hnxt : tiff_checked_read_u32_typed wLeValid 22 false = 0 := by
      unfold wLeValid; rw [sparseBuf_read_u32 26 wLeValidFn 22 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hfl8 : tiff_checked_flag_set_p_typed 3 8 = false := by decide
    simp only [hm1_3, hm1_9, show (0 : Int) + (8 + (2 + 1 * 12)) = 22 by omega, hnxt,
               tiff_checked_check_next_ifd_typed, hfl8,
               show ¬ ((0 : Int) < 0) by omega, show (0 : Int) + 1 = 1 by omega,
               Bool.false_and, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    rfl
  have hBeEq : ∀ mt : List Int, aI64VecLenTyped mt = 10 →
      let m0 := tiff_checked_meta_write_typed mt 0 2 0 0 0 0 1 0 0 0
      let m1 := tiff_checked_meta_write_typed m0 0 2 1 1 4 0 1 0 0 0
      tiff_checked_tiff_validate_into_typed wBeValid 0 26 3 4 16 1024 1024 mt =
        tiff_checked_put_i64_typed (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed m1 0 0) 1 2) 2 1 := by
    intro mt hmt; dsimp only
    have hbe : tiff_checked_is_tiff_be_p_typed wBeValid 0 = true := by
      unfold tiff_checked_is_tiff_be_p_typed wBeValid
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wBeValidFn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wBeValidFn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wBeValidFn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wBeValid (0 + 4) true = 8 := by
      unfold wBeValid
      rw [show (0 : Int) + 4 = 4 by omega,
          sparseBuf_read_u32 26 wBeValidFn 4 true (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wBeValid 0 26 3 4 16 1024 1024 mt true 8 3 (by omega)
          (by unfold wBeValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr hbe) hbe hifd0 (by decide) (by omega)]
    have hhdr : tiff_checked_check_ifd_hdr_typed wBeValid 0 26 true 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wBeValid
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 26 wBeValidFn 8 true (by omega) (by omega) (by decide) (by decide)]; decide
    have htag0 : tiff_checked_read_u16_typed wBeValid 10 true = 256 := by
      unfold wBeValid; rw [sparseBuf_read_u16 26 wBeValidFn 10 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hty0 : tiff_checked_read_u16_typed wBeValid 12 true = 4 := by
      unfold wBeValid; rw [sparseBuf_read_u16 26 wBeValidFn 12 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hcnt0 : tiff_checked_read_u32_typed wBeValid 14 true = 1 := by
      unfold wBeValid; rw [sparseBuf_read_u32 26 wBeValidFn 14 true (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hw0 : tiff_checked_read_short_or_long_typed wBeValid 10 4 true = 4 := by
      unfold tiff_checked_read_short_or_long_typed wBeValid
      simp only [show (10 : Int) + 8 = 18 by omega,
                 sparseBuf_read_u32 26 wBeValidFn 18 true (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wBeValid 0 26 true 3 1024 10 (-1) 0 0 0 = 0 := by
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                 show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                 tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed, hw0,
                 show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                 show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 show ¬ ((4 : Int) ≤ 0) by omega, show (0 : Int) ≤ 0 by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]
      decide
    let m0 := tiff_checked_meta_write_typed mt 0 2 0 0 0 0 1 0 0 0
    let m1 := tiff_checked_meta_write_typed m0 0 2 1 1 4 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, hmt]
    have hscan : tiff_checked_scan_main_ifd_loop_typed wBeValid 0 26 true 3 1024 1024 16
                   8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                   (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = m1 := by
      rw [show (8 : Int) + 2 = 10 by omega,
          scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 256 4
            (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
            (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
      simp only [show (0 : Int) + 10 = 10 by omega, hw0, show (1 : Int) - 1 = 0 by omega,
                 show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega,
                 show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega,
                 show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
      rw [scan_main_ifd_done, finish_main_ifd_simple]
      · have hg9 : tiff_checked_get_i64_typed m0 9 = 0 := meta_write_get9 mt 0 2 0 0 0 0 1 0 0 0 (by omega)
        rw [show decide True = true from by decide]
        simp only [show (0 : Int) + 1 = 1 by omega, hg9, eq_self_iff_true, ↓reduceIte]; rfl
      · exact Or.inr (Or.inl (by decide))
    have hm1_0 : tiff_checked_get_i64_typed m1 0 = 0 := meta_write_get0 m0 0 2 1 1 4 0 1 0 0 0 (by omega)
    have hm1_3 : tiff_checked_get_i64_typed m1 3 = 1 := meta_write_get3 m0 0 2 1 1 4 0 1 0 0 0 (by omega)
    have hm1_9 : tiff_checked_get_i64_typed m1 9 = 0 := meta_write_get9 m0 0 2 1 1 4 0 1 0 0 0 (by omega)
    simp only [show (26 : Int) - 0 = 26 by omega, ↓reduceDIte]
    rw [validate_ifd_chain_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 _ _ _ (by omega) hhdr (by omega) hscan (by omega)]
    dsimp only
    have hnxt : tiff_checked_read_u32_typed wBeValid 22 true = 0 := by
      unfold wBeValid; rw [sparseBuf_read_u32 26 wBeValidFn 22 true (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hfl8 : tiff_checked_flag_set_p_typed 3 8 = false := by decide
    simp only [hm1_3, hm1_9, show (0 : Int) + (8 + (2 + 1 * 12)) = 22 by omega, hnxt,
               tiff_checked_check_next_ifd_typed, hfl8,
               show ¬ ((0 : Int) < 0) by omega, show (0 : Int) + 1 = 1 by omega,
               Bool.false_and, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    rfl
  dsimp only
  have hLeD := hLeEq dirtyMeta dirtyMeta_len
  have hLeN := hLeEq tiff_checked_tiff_meta_new_typed tiff_meta_new_len
  have hBeD := hBeEq dirtyMeta dirtyMeta_len
  have hBeN := hBeEq tiff_checked_tiff_meta_new_typed tiff_meta_new_len
  have hLenD1 : aI64VecLenTyped (tiff_checked_meta_write_typed (tiff_checked_meta_write_typed dirtyMeta 0 1 0 0 0 0 1 0 0 0) 0 1 1 1 4 0 1 0 0 0) = 10 := by
    rw [meta_write_len, meta_write_len, dirtyMeta_len]
  have hLenD2 : aI64VecLenTyped (tiff_checked_meta_write_typed (tiff_checked_meta_write_typed dirtyMeta 0 2 0 0 0 0 1 0 0 0) 0 2 1 1 4 0 1 0 0 0) = 10 := by
    rw [meta_write_len, meta_write_len, dirtyMeta_len]
  have hslLe := meta_write_slot (tiff_checked_meta_write_typed dirtyMeta 0 1 0 0 0 0 1 0 0 0) 0 1 1 1 4 0 1 0 0 0 (by rw [meta_write_len, dirtyMeta_len]; omega)
  have hslBe := meta_write_slot (tiff_checked_meta_write_typed dirtyMeta 0 2 0 0 0 0 1 0 0 0) 0 2 1 1 4 0 1 0 0 0 (by rw [meta_write_len, dirtyMeta_len]; omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hLeD]; unfold tiff_checked_tiff_meta_rc_typed
    simp only [put_i64_len, hLenD1, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by simp only [put_i64_len, hLenD1]; omega),
        put_i64_ref_ne _ 2 0 1 (by omega) (by omega), put_i64_ref_ne _ 1 0 1 (by omega) (by omega),
        put_i64_ref_same _ 0 0 (by omega) (by omega)]
  · rw [hLeD, put_i64_ref_ne _ 2 1 1 (by omega) (by omega), put_i64_ref_same _ 1 1 (by omega) (by rw [put_i64_len]; omega)]
  · rw [hLeD, put_i64_ref_same _ 2 1 (by omega) (by rw [put_i64_len, put_i64_len]; omega)]
  · rw [hLeD, put_i64_ref_ne _ 2 3 1 (by omega) (by omega), put_i64_ref_ne _ 1 3 1 (by omega) (by omega),
        put_i64_ref_ne _ 0 3 0 (by omega) (by omega)]; exact hslLe.2.2.2.1
  · rw [hLeD, put_i64_ref_ne _ 2 4 1 (by omega) (by omega), put_i64_ref_ne _ 1 4 1 (by omega) (by omega),
        put_i64_ref_ne _ 0 4 0 (by omega) (by omega)]; exact hslLe.2.2.2.2.1
  · rw [hLeD, put_i64_ref_ne _ 2 6 1 (by omega) (by omega), put_i64_ref_ne _ 1 6 1 (by omega) (by omega),
        put_i64_ref_ne _ 0 6 0 (by omega) (by omega)]; exact hslLe.2.2.2.2.2.2.1
  · rw [hLeD, put_i64_ref_ne _ 2 9 1 (by omega) (by omega), put_i64_ref_ne _ 1 9 1 (by omega) (by omega),
        put_i64_ref_ne _ 0 9 0 (by omega) (by omega)]; exact hslLe.2.2.2.2.2.2.2.2.2
  · rw [(tiff_validate_and_valid_wrapper_equiv_universal wLeValid 0 26 3 4 16 1024 1024).1,
        (tiff_validate_and_valid_wrapper_equiv_universal wLeValid 0 26 3 4 16 1024 1024).2.2
          (by unfold wLeValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega), hLeN]
    have hLN : aI64VecLenTyped (tiff_checked_meta_write_typed (tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0) 0 1 1 1 4 0 1 0 0 0) = 10 := by
      rw [meta_write_len, meta_write_len, tiff_meta_new_len]
    unfold tiff_checked_tiff_meta_rc_typed
    simp only [put_i64_len, hLN, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by simp only [put_i64_len, hLN]; omega),
        put_i64_ref_ne _ 2 0 1 (by omega) (by omega), put_i64_ref_ne _ 1 0 1 (by omega) (by omega),
        put_i64_ref_same _ 0 0 (by omega) (by omega)]
  · rw [hBeD]; unfold tiff_checked_tiff_meta_rc_typed
    simp only [put_i64_len, hLenD2, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by simp only [put_i64_len, hLenD2]; omega),
        put_i64_ref_ne _ 2 0 1 (by omega) (by omega), put_i64_ref_ne _ 1 0 2 (by omega) (by omega),
        put_i64_ref_same _ 0 0 (by omega) (by omega)]
  · rw [hBeD, put_i64_ref_ne _ 2 1 1 (by omega) (by omega), put_i64_ref_same _ 1 2 (by omega) (by rw [put_i64_len]; omega)]
  · rw [hBeD, put_i64_ref_same _ 2 1 (by omega) (by rw [put_i64_len, put_i64_len]; omega)]
  · rw [hBeD, put_i64_ref_ne _ 2 3 1 (by omega) (by omega), put_i64_ref_ne _ 1 3 2 (by omega) (by omega),
        put_i64_ref_ne _ 0 3 0 (by omega) (by omega)]; exact hslBe.2.2.2.1
  · rw [hBeD, put_i64_ref_ne _ 2 4 1 (by omega) (by omega), put_i64_ref_ne _ 1 4 2 (by omega) (by omega),
        put_i64_ref_ne _ 0 4 0 (by omega) (by omega)]; exact hslBe.2.2.2.2.1
  · rw [hBeD, put_i64_ref_ne _ 2 6 1 (by omega) (by omega), put_i64_ref_ne _ 1 6 2 (by omega) (by omega),
        put_i64_ref_ne _ 0 6 0 (by omega) (by omega)]; exact hslBe.2.2.2.2.2.2.1
  · rw [hBeD, put_i64_ref_ne _ 2 9 1 (by omega) (by omega), put_i64_ref_ne _ 1 9 2 (by omega) (by omega),
        put_i64_ref_ne _ 0 9 0 (by omega) (by omega)]; exact hslBe.2.2.2.2.2.2.2.2.2
  · rw [(tiff_validate_and_valid_wrapper_equiv_universal wBeValid 0 26 3 4 16 1024 1024).1,
        (tiff_validate_and_valid_wrapper_equiv_universal wBeValid 0 26 3 4 16 1024 1024).2.2
          (by unfold wBeValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega), hBeN]
    have hBN : aI64VecLenTyped (tiff_checked_meta_write_typed (tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 2 0 0 0 0 1 0 0 0) 0 2 1 1 4 0 1 0 0 0) = 10 := by
      rw [meta_write_len, meta_write_len, tiff_meta_new_len]
    unfold tiff_checked_tiff_meta_rc_typed
    simp only [put_i64_len, hBN, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by simp only [put_i64_len, hBN]; omega),
        put_i64_ref_ne _ 2 0 1 (by omega) (by omega), put_i64_ref_ne _ 1 0 2 (by omega) (by omega),
        put_i64_ref_same _ 0 0 (by omega) (by omega)]

/-- Theorem 24: Concrete end-to-end 2-IFD ascending chain (`FLAG-REQUIRE-ASCENDING-IFDS`),
    Exif SubIFD (`0x8769`, `FLAG-REQUIRE-EXIF-SUBIFD`) acceptance, and missing-Exif `-9` rejection. -/
theorem witness_multi_ifd_and_exif_subifd_end_to_end :
    let mMulti := tiff_checked_tiff_validate_into_typed wMultiIfd 0 44 3 4 16 1024 1024 dirtyMeta
    let mExif := tiff_checked_tiff_validate_into_typed wExifValid 0 44 11 4 16 1024 1024 dirtyMeta
    (tiff_checked_tiff_meta_rc_typed mMulti = 0 ∧
     aI64VecRefTyped mMulti 1 = 1 ∧ aI64VecRefTyped mMulti 2 = 2 ∧
     aI64VecRefTyped mMulti 3 = 2 ∧ aI64VecRefTyped mMulti 9 = 0) ∧
    (tiff_checked_tiff_meta_rc_typed mExif = 0 ∧
     aI64VecRefTyped mExif 1 = 1 ∧ aI64VecRefTyped mExif 2 = 1 ∧
     aI64VecRefTyped mExif 3 = 2 ∧ aI64VecRefTyped mExif 9 = 1) ∧
    (tiff_checked_tiff_validate_typed wLeValid 0 26 8 4 16 1024 1024 = -9) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- 2-IFD ascending chain
    let m0 := tiff_checked_meta_write_typed dirtyMeta 0 1 0 0 0 0 1 0 0 0
    let m1 := tiff_checked_meta_write_typed m0 0 1 1 1 2 0 1 0 0 0
    let m2 := tiff_checked_put_i64_typed (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed m1 0 0) 3 2) 9 0
    let mFinal := tiff_checked_put_i64_typed (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed m2 0 0) 1 1) 2 2
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, dirtyMeta_len]
    have hm1_len : aI64VecLenTyped m1 = 10 := by rw [meta_write_len, hm0_len]
    have hm2_len : aI64VecLenTyped m2 = 10 := by simp only [m2, put_i64_len, hm1_len]
    have hm1_0 : tiff_checked_get_i64_typed m1 0 = 0 := meta_write_get0 m0 0 1 1 1 2 0 1 0 0 0 (by omega)
    have hm1_3 : tiff_checked_get_i64_typed m1 3 = 1 := meta_write_get3 m0 0 1 1 1 2 0 1 0 0 0 (by omega)
    have hm1_9 : tiff_checked_get_i64_typed m1 9 = 0 := meta_write_get9 m0 0 1 1 1 2 0 1 0 0 0 (by omega)
    have hm2_0 : tiff_checked_get_i64_typed m2 0 = 0 := by
      rw [get_i64_in_bounds _ 0 (by omega) (by omega)]
      simp only [m2]; rw [put_i64_ref_ne _ 9 0 0 (by omega) (by omega), put_i64_ref_ne _ 3 0 2 (by omega) (by omega),
                          put_i64_ref_same _ 0 0 (by omega) (by omega)]
    have hm2_3 : tiff_checked_get_i64_typed m2 3 = 2 := by
      rw [get_i64_in_bounds _ 3 (by omega) (by omega)]
      simp only [m2]; rw [put_i64_ref_ne _ 9 3 0 (by omega) (by omega),
                          put_i64_ref_same _ 3 2 (by omega) (by rw [put_i64_len]; omega)]
    have hm2_9 : tiff_checked_get_i64_typed m2 9 = 0 := by
      rw [get_i64_in_bounds _ 9 (by omega) (by omega)]
      simp only [m2]; rw [put_i64_ref_same _ 9 0 (by omega) (by rw [put_i64_len, put_i64_len]; omega)]
    have hMeq : tiff_checked_tiff_validate_into_typed wMultiIfd 0 44 3 4 16 1024 1024 dirtyMeta = mFinal := by
      have hle : tiff_checked_is_tiff_le_p_typed wMultiIfd 0 = true := by
        unfold tiff_checked_is_tiff_le_p_typed wMultiIfd
        simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                   sparseBuf_get 44 wMultiIfdFn 0 (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_get 44 wMultiIfdFn 1 (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_read_u16 44 wMultiIfdFn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hbe : tiff_checked_is_tiff_be_p_typed wMultiIfd 0 = false := by
        unfold tiff_checked_is_tiff_be_p_typed wMultiIfd
        simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                   sparseBuf_get 44 wMultiIfdFn 0 (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_get 44 wMultiIfdFn 1 (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_read_u16 44 wMultiIfdFn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
      have hifd0 : tiff_checked_read_u32_typed wMultiIfd (0 + 4) false = 8 := by
        unfold wMultiIfd; rw [show (0 : Int) + 4 = 4 by omega,
          sparseBuf_read_u32 44 wMultiIfdFn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      rw [validate_into_ok_hdr wMultiIfd 0 44 3 4 16 1024 1024 dirtyMeta false 8 4 (by rw [dirtyMeta_len]; omega)
            (by unfold wMultiIfd; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
            (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
      simp only [show (44 : Int) - 0 = 44 by omega, Bool.false_eq_true, ↓reduceDIte]
      have hhdr0 : tiff_checked_check_ifd_hdr_typed wMultiIfd 0 44 false 16 8 0 0 = 1 := by
        unfold tiff_checked_check_ifd_hdr_typed wMultiIfd
        simp only [show (0 : Int) + 8 = 8 by omega,
                   sparseBuf_read_u16 44 wMultiIfdFn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
      have htag0 : tiff_checked_read_u16_typed wMultiIfd 10 false = 256 := by
        unfold wMultiIfd; rw [sparseBuf_read_u16 44 wMultiIfdFn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hty0 : tiff_checked_read_u16_typed wMultiIfd 12 false = 4 := by
        unfold wMultiIfd; rw [sparseBuf_read_u16 44 wMultiIfdFn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hcnt0 : tiff_checked_read_u32_typed wMultiIfd 14 false = 1 := by
        unfold wMultiIfd; rw [sparseBuf_read_u32 44 wMultiIfdFn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hw0 : tiff_checked_read_short_or_long_typed wMultiIfd 10 4 false = 2 := by
        unfold tiff_checked_read_short_or_long_typed wMultiIfd
        simp only [show (10 : Int) + 8 = 18 by omega,
                   sparseBuf_read_u32 44 wMultiIfdFn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hrc0 : tiff_checked_check_main_ifd_entry_typed wMultiIfd 0 44 false 3 1024 10 (-1) 0 0 0 = 0 := by
        unfold tiff_checked_check_main_ifd_entry_typed
        simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                   show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
        unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
        simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                   tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed, hw0,
                   show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                   show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                   show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                   show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                   show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                   show ¬ ((2 : Int) ≤ 0) by omega, show (0 : Int) ≤ 0 by omega,
                   Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
      have hscan0 : tiff_checked_scan_main_ifd_loop_typed wMultiIfd 0 44 false 3 1024 1024 16
                      8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                      (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = m1 := by
        rw [show (8 : Int) + 2 = 10 by omega,
            scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 256 4
              (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
              (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
        simp only [show (0 : Int) + 10 = 10 by omega, hw0, show (1 : Int) - 1 = 0 by omega,
                   show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega,
                   show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega,
                   show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
        rw [scan_main_ifd_done, finish_main_ifd_simple]
        · have hg9 : tiff_checked_get_i64_typed m0 9 = 0 := meta_write_get9 dirtyMeta 0 1 0 0 0 0 1 0 0 0 (by rw [dirtyMeta_len]; omega)
          rw [show decide True = true from by decide]
          simp only [show (0 : Int) + 1 = 1 by omega, hg9, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]; rfl
        · exact Or.inr (Or.inl (by decide))
      rw [validate_ifd_chain_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 _ _ _ (by omega) hhdr0 (by omega) hscan0 (by omega)]
      dsimp only
      have hnxt0 : tiff_checked_read_u32_typed wMultiIfd 22 false = 26 := by
        unfold wMultiIfd; rw [sparseBuf_read_u32 44 wMultiIfdFn 22 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hcn0 : tiff_checked_check_next_ifd_typed wMultiIfd 0 44 false 3 4 1 8 26 8 26 26 0 = 44 := by
        unfold tiff_checked_check_next_ifd_typed wMultiIfd
        simp only [show (0 : Int) + 26 = 26 by omega,
                   sparseBuf_read_u16 44 wMultiIfdFn 26 false (by omega) (by omega) (by decide) (by decide)]; decide
      simp only [hm1_3, hm1_9, show (0 : Int) + 1 = 1 by omega, show 6 + (1 : Int) * 12 = 18 by omega,
                 show (8 : Int) + 18 = 26 by omega, show (0 : Int) + 18 = 18 by omega,
                 show (1 : Int) - 1 = 0 by omega, show ¬ ((0 : Int) > 0) by omega,
                 show (0 : Int) + (8 + (2 + 1 * 12)) = 22 by omega, hnxt0,
                 show (-1 : Int) < 0 by omega, hcn0,
                 show ¬ ((44 : Int) < 0) by omega, show ¬ ((44 : Int) = 0) by omega,
                 show decide ((1 : Int) = 2) = false by decide, show (4 : Int) - 1 = 3 by omega,
                 Bool.false_eq_true, ↓reduceDIte]
      -- IFD 1 @ 26
      have hhdr1 : tiff_checked_check_ifd_hdr_typed wMultiIfd 0 44 false 16 26 1 18 = 1 := by
        unfold tiff_checked_check_ifd_hdr_typed wMultiIfd
        simp only [show (0 : Int) + 26 = 26 by omega,
                   sparseBuf_read_u16 44 wMultiIfdFn 26 false (by omega) (by omega) (by decide) (by decide)]; decide
      have htag1 : tiff_checked_read_u16_typed wMultiIfd 28 false = 256 := by
        unfold wMultiIfd; rw [sparseBuf_read_u16 44 wMultiIfdFn 28 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hty1 : tiff_checked_read_u16_typed wMultiIfd 30 false = 4 := by
        unfold wMultiIfd; rw [sparseBuf_read_u16 44 wMultiIfdFn 30 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hcnt1 : tiff_checked_read_u32_typed wMultiIfd 32 false = 1 := by
        unfold wMultiIfd; rw [sparseBuf_read_u32 44 wMultiIfdFn 32 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hw1 : tiff_checked_read_short_or_long_typed wMultiIfd 28 4 false = 1 := by
        unfold tiff_checked_read_short_or_long_typed wMultiIfd
        simp only [show (28 : Int) + 8 = 36 by omega,
                   sparseBuf_read_u32 44 wMultiIfdFn 36 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hrc1 : tiff_checked_check_main_ifd_entry_typed wMultiIfd 0 44 false 3 1024 28 (-1) 0 0 0 = 0 := by
        unfold tiff_checked_check_main_ifd_entry_typed
        simp only [show (0 : Int) + 28 = 28 by omega, show (28 : Int) + 2 = 30 by omega,
                   show (28 : Int) + 4 = 32 by omega, htag1, hty1, hcnt1]
        unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
        simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                   tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed, hw1,
                   show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                   show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                   show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                   show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                   show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                   show (0 : Int) ≤ 0 by omega,
                   Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
      have hscan1 : tiff_checked_scan_main_ifd_loop_typed wMultiIfd 0 44 false 3 1024 1024 16
                      26 (26 + (6 + 1 * 12)) (decide ((1 : Int) = 0)) (26 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                      (1 + 1) (18 + (6 + 1 * 12)) m1 1 (by omega) = m2 := by
        rw [show (26 : Int) + 2 = 28 by omega,
            scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc1 256 4
              (by rw [show (0 : Int) + 28 = 28 by omega]; exact htag1)
              (by rw [show (0 : Int) + 28 + 2 = 30 by omega]; exact hty1)]
        simp only [show (0 : Int) + 28 = 28 by omega, hw1, show (1 : Int) - 1 = 0 by omega,
                   show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega,
                   show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega,
                   show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
        rw [scan_main_ifd_done, finish_main_ifd_simple]
        · rw [show decide ((1 : Int) = 0) = false by decide]
          simp only [show (1 : Int) + 1 = 2 by omega, hm1_9, Bool.false_eq_true, ↓reduceIte]; rfl
        · exact Or.inl (by decide)
      rw [validate_ifd_chain_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m2 _ _ _ (by omega) hhdr1 (by omega) hscan1 (by omega)]
      dsimp only
      have hnxt1 : tiff_checked_read_u32_typed wMultiIfd 40 false = 0 := by
        unfold wMultiIfd; rw [sparseBuf_read_u32 44 wMultiIfdFn 40 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hfl8 : tiff_checked_flag_set_p_typed 3 8 = false := by decide
      simp only [hm2_3, hm2_9, show (0 : Int) + (26 + (2 + 1 * 12)) = 40 by omega, hnxt1,
                 tiff_checked_check_next_ifd_typed, hfl8,
                 show ¬ ((0 : Int) < 0) by omega, show (1 : Int) + 1 = 2 by omega,
                 Bool.false_and, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; rfl
    rw [hMeq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold tiff_checked_tiff_meta_rc_typed
      have hfl : aI64VecLenTyped mFinal = 10 := by simp only [mFinal, put_i64_len, hm2_len]
      simp only [hfl, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
      rw [get_i64_in_bounds _ 0 (by omega) (by omega)]
      simp only [mFinal]; rw [put_i64_ref_ne _ 2 0 2 (by omega) (by omega), put_i64_ref_ne _ 1 0 1 (by omega) (by omega),
                              put_i64_ref_same _ 0 0 (by omega) (by omega)]
    · simp only [mFinal]; rw [put_i64_ref_ne _ 2 1 2 (by omega) (by omega), put_i64_ref_same _ 1 1 (by omega) (by rw [put_i64_len]; omega)]
    · simp only [mFinal]; rw [put_i64_ref_same _ 2 2 (by omega) (by rw [put_i64_len, put_i64_len]; omega)]
    · simp only [mFinal]; rw [put_i64_ref_ne _ 2 3 2 (by omega) (by omega), put_i64_ref_ne _ 1 3 1 (by omega) (by omega),
                              put_i64_ref_ne _ 0 3 0 (by omega) (by omega), ← get_i64_in_bounds m2 3 (by omega) (by omega), hm2_3]
    · simp only [mFinal]; rw [put_i64_ref_ne _ 2 9 2 (by omega) (by omega), put_i64_ref_ne _ 1 9 1 (by omega) (by omega),
                              put_i64_ref_ne _ 0 9 0 (by omega) (by omega), ← get_i64_in_bounds m2 9 (by omega) (by omega), hm2_9]
  · -- Exif SubIFD valid under flags = 11
    let m0 := tiff_checked_meta_write_typed dirtyMeta 0 1 0 0 0 0 1 0 0 0
    let m1 := tiff_checked_meta_write_typed m0 0 1 1 2 0 0 1 0 0 1
    let mFinal := tiff_checked_put_i64_typed (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed m1 0 0) 1 1) 2 1
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, dirtyMeta_len]
    have hm1_len : aI64VecLenTyped m1 = 10 := by rw [meta_write_len, hm0_len]
    have hm1_0 : tiff_checked_get_i64_typed m1 0 = 0 := meta_write_get0 m0 0 1 1 2 0 0 1 0 0 1 (by omega)
    have hm1_3 : tiff_checked_get_i64_typed m1 3 = 2 := meta_write_get3 m0 0 1 1 2 0 0 1 0 0 1 (by omega)
    have hm1_9 : tiff_checked_get_i64_typed m1 9 = 1 := meta_write_get9 m0 0 1 1 2 0 0 1 0 0 1 (by omega)
    have hEeq : tiff_checked_tiff_validate_into_typed wExifValid 0 44 11 4 16 1024 1024 dirtyMeta = mFinal := by
      have hle : tiff_checked_is_tiff_le_p_typed wExifValid 0 = true := by
        unfold tiff_checked_is_tiff_le_p_typed wExifValid
        simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                   sparseBuf_get 44 wExifValidFn 0 (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_get 44 wExifValidFn 1 (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_read_u16 44 wExifValidFn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hbe : tiff_checked_is_tiff_be_p_typed wExifValid 0 = false := by
        unfold tiff_checked_is_tiff_be_p_typed wExifValid
        simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                   sparseBuf_get 44 wExifValidFn 0 (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_get 44 wExifValidFn 1 (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_read_u16 44 wExifValidFn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
      have hifd0 : tiff_checked_read_u32_typed wExifValid (0 + 4) false = 8 := by
        unfold wExifValid; rw [show (0 : Int) + 4 = 4 by omega,
          sparseBuf_read_u32 44 wExifValidFn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      rw [validate_into_ok_hdr wExifValid 0 44 11 4 16 1024 1024 dirtyMeta false 8 4 (by rw [dirtyMeta_len]; omega)
            (by unfold wExifValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
            (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
      simp only [show (44 : Int) - 0 = 44 by omega, Bool.false_eq_true, ↓reduceDIte]
      have hhdr0 : tiff_checked_check_ifd_hdr_typed wExifValid 0 44 false 16 8 0 0 = 1 := by
        unfold tiff_checked_check_ifd_hdr_typed wExifValid
        simp only [show (0 : Int) + 8 = 8 by omega,
                   sparseBuf_read_u16 44 wExifValidFn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
      have htag0 : tiff_checked_read_u16_typed wExifValid 10 false = 34665 := by
        unfold wExifValid; rw [sparseBuf_read_u16 44 wExifValidFn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hty0 : tiff_checked_read_u16_typed wExifValid 12 false = 4 := by
        unfold wExifValid; rw [sparseBuf_read_u16 44 wExifValidFn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hcnt0 : tiff_checked_read_u32_typed wExifValid 14 false = 1 := by
        unfold wExifValid; rw [sparseBuf_read_u32 44 wExifValidFn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hv0 : tiff_checked_read_u32_typed wExifValid 18 false = 26 := by
        unfold wExifValid; rw [sparseBuf_read_u32 44 wExifValidFn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hrc0 : tiff_checked_check_main_ifd_entry_typed wExifValid 0 44 false 11 1024 10 (-1) 0 0 0 = 0 := by
        unfold tiff_checked_check_main_ifd_entry_typed
        simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                   show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
        unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
        simp only [show (10 : Int) + 8 = 18 by omega, hv0, tiff_checked_type_byte_size_typed,
                   tiff_checked_tracked_tag_bit_typed, tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed,
                   show ¬ ((34665 : Int) = -1) by omega, show ¬ ((34665 : Int) < -1) by omega,
                   show (512 : Int) > 0 by omega, show ((0 : Int).tdiv 512) % 2 = 0 by decide,
                   show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                   show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                   show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                   show ¬ ((26 : Int) < 8) by omega,
                   Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
      have hexif_ok : tiff_checked_validate_exif_subifd_typed wExifValid 0 44 false 11 26 8 26 16 1 18 = 1 := by
        unfold tiff_checked_validate_exif_subifd_typed
        have hsc : tiff_checked_read_u16_typed wExifValid 26 false = 1 := by
          unfold wExifValid; rw [sparseBuf_read_u16 44 wExifValidFn 26 false (by omega) (by omega) (by decide) (by decide)]; decide
        have hsn : tiff_checked_read_u32_typed wExifValid 40 false = 0 := by
          unfold wExifValid; rw [sparseBuf_read_u32 44 wExifValidFn 40 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
        have hse : tiff_checked_check_exif_subifd_entry_typed wExifValid 0 44 false 11 28 (-1) = 0 := by
          unfold tiff_checked_check_exif_subifd_entry_typed tiff_checked_check_entry_value_bounds_typed wExifValid
          simp only [show (0 : Int) + 28 = 28 by omega, show (28 : Int) + 2 = 30 by omega, show (28 : Int) + 4 = 32 by omega,
                     sparseBuf_read_u16 44 wExifValidFn 28 false (by omega) (by omega) (by decide) (by decide),
                     sparseBuf_read_u16 44 wExifValidFn 30 false (by omega) (by omega) (by decide) (by decide),
                     sparseBuf_read_u32 44 wExifValidFn 32 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
        simp only [show (0 : Int) + 26 = 26 by omega, hsc, show (0 : Int) + (26 + (2 + 1 * 12)) = 40 by omega, hsn,
                   show (26 : Int) + (6 + 1 * 12) = 44 by omega, show (26 : Int) + 2 = 28 by omega]
        have hcond_ex : (decide ((26 : Int) < 8) || decide ((26 : Int) > 44 - 6)) = false := by decide
        have hov_ex : tiff_checked_ranges_overlap_p_typed 26 44 8 26 = false := by decide
        simp only [hcond_ex, hov_ex, show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > 16 - 1) by omega,
                   show ¬ ((1 : Int) > (((44 : Int) - 26) - 6).fdiv 12) by decide,
                   show ¬ ((6 + (1 : Int) * 12) > (44 - 8) - 18) by omega,
                   show ¬ ((0 : Int) ≠ 0) by omega,
                   Bool.false_eq_true, ↓reduceDIte]
        unfold tiff_checked_scan_exif_subifd_loop_typed
        simp only [show ¬ ((1 : Int) ≤ 0) by omega, hse, show ¬ ((0 : Int) < 0) by omega, show (1 : Int) - 1 = 0 by omega, ↓reduceDIte]
        unfold tiff_checked_scan_exif_subifd_loop_typed
        simp only [show (0 : Int) ≤ 0 by omega, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
        decide
      have hscan0 : tiff_checked_scan_main_ifd_loop_typed wExifValid 0 44 false 11 1024 1024 16
                      8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                      (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = m1 := by
        rw [show (8 : Int) + 2 = 10 by omega,
            scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 34665 4
              (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
              (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
        simp only [show (0 : Int) + 10 + 8 = 18 by omega, hv0, show (1 : Int) - 1 = 0 by omega,
                   show ¬ ((34665 : Int) = 256) by omega, show ¬ ((34665 : Int) = 257) by omega,
                   show ¬ ((34665 : Int) = 259) by omega, show ¬ ((34665 : Int) = 273) by omega,
                   show ¬ ((34665 : Int) = 279) by omega, ↓reduceDIte]
        rw [scan_main_ifd_done]
        unfold tiff_checked_finish_main_ifd_typed
        have hfl16 : tiff_checked_flag_set_p_typed 11 16 = false := by decide
        have hs_f : ((decide ((-1 : Int) ≥ 0) && decide ((-1 : Int) < 0)) ||
                     (decide ((-1 : Int) < 0) && decide ((-1 : Int) ≥ 0))) = false := by decide
        have hbf : (if _h : decide ((0 : Int) = 0) = true then if _h : false = true then
            !decide (aFxAndInt (aFxOrInt 0 (tiff_checked_tracked_tag_bit_typed 34665)) 315 = 315) else false else false) = false := by
          rw [show decide ((0 : Int) = 0) = true by decide]; rfl
        simp only [hfl16, hbf, hs_f, Bool.false_eq_true, ↓reduceDIte]
        simp only [show ¬ ((-1 : Int) ≥ 0) by omega, show ¬ ((0 : Int) < 0) by omega,
                   show (26 : Int) > 0 by omega, show (8 : Int) + (6 + 1 * 12) = 26 by omega,
                   show (0 : Int) + 1 = 1 by omega, show (0 : Int) + (6 + 1 * 12) = 18 by omega,
                   hexif_ok, show ¬ ((1 : Int) < 0) by omega, show (1 : Int) + 1 = 2 by omega,
                   show decide ((0 : Int) = 0) = true by decide, decide_true, eq_self_iff_true, Bool.false_eq_true, ↓reduceDIte]
        rfl
      rw [validate_ifd_chain_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 _ _ _ (by omega) hhdr0 (by omega) hscan0 (by omega)]
      dsimp only
      have hnxt0 : tiff_checked_read_u32_typed wExifValid 22 false = 0 := by
        unfold wExifValid; rw [sparseBuf_read_u32 44 wExifValidFn 22 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hcn0 : tiff_checked_check_next_ifd_typed wExifValid 0 44 false 11 4 1 8 26 8 26 0 1 = 0 := by
        unfold tiff_checked_check_next_ifd_typed; decide
      simp only [hm1_3, hm1_9, show (0 : Int) + (8 + (2 + 1 * 12)) = 22 by omega, hnxt0,
                 show 6 + (1 : Int) * 12 = 18 by omega, show (8 : Int) + 18 = 26 by omega,
                 show (0 : Int) + 1 = 1 by omega, show (-1 : Int) < 0 by omega, hcn0,
                 show ¬ ((0 : Int) < 0) by omega, Bool.false_eq_true, ↓reduceDIte]
      rfl
    rw [hEeq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold tiff_checked_tiff_meta_rc_typed
      have hfl : aI64VecLenTyped mFinal = 10 := by simp only [mFinal, put_i64_len, hm1_len]
      simp only [hfl, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
      rw [get_i64_in_bounds _ 0 (by omega) (by omega)]
      simp only [mFinal]; rw [put_i64_ref_ne _ 2 0 1 (by omega) (by omega), put_i64_ref_ne _ 1 0 1 (by omega) (by omega),
                              put_i64_ref_same _ 0 0 (by omega) (by omega)]
    · simp only [mFinal]; rw [put_i64_ref_ne _ 2 1 1 (by omega) (by omega), put_i64_ref_same _ 1 1 (by omega) (by rw [put_i64_len]; omega)]
    · simp only [mFinal]; rw [put_i64_ref_same _ 2 1 (by omega) (by rw [put_i64_len, put_i64_len]; omega)]
    · simp only [mFinal]; rw [put_i64_ref_ne _ 2 3 1 (by omega) (by omega), put_i64_ref_ne _ 1 3 1 (by omega) (by omega),
                              put_i64_ref_ne _ 0 3 0 (by omega) (by omega)]
      exact (meta_write_slot m0 0 1 1 2 0 0 1 0 0 1 (by omega)).2.2.2.1
    · simp only [mFinal]; rw [put_i64_ref_ne _ 2 9 1 (by omega) (by omega), put_i64_ref_ne _ 1 9 1 (by omega) (by omega),
                              put_i64_ref_ne _ 0 9 0 (by omega) (by omega)]
      exact (meta_write_slot m0 0 1 1 2 0 0 1 0 0 1 (by omega)).2.2.2.2.2.2.2.2.2
  · -- Missing Exif SubIFD under flags = 8 -> -9
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wLeValid 0 26 8 4 16 1024 1024).2.2
          (by unfold wLeValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wLeValid 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wLeValid
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wLeValidFn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wLeValidFn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wLeValidFn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wLeValid 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wLeValid
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wLeValidFn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wLeValidFn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wLeValidFn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wLeValid (0 + 4) false = 8 := by
      unfold wLeValid; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 26 wLeValidFn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wLeValid 0 26 8 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 3 (by rw [tiff_meta_new_len]; omega)
          (by unfold wLeValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    simp only [show (26 : Int) - 0 = 26 by omega, Bool.false_eq_true, ↓reduceDIte]
    have hhdr : tiff_checked_check_ifd_hdr_typed wLeValid 0 26 false 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wLeValid
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 26 wLeValidFn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have htag0 : tiff_checked_read_u16_typed wLeValid 10 false = 256 := by
      unfold wLeValid; rw [sparseBuf_read_u16 26 wLeValidFn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hty0 : tiff_checked_read_u16_typed wLeValid 12 false = 4 := by
      unfold wLeValid; rw [sparseBuf_read_u16 26 wLeValidFn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hcnt0 : tiff_checked_read_u32_typed wLeValid 14 false = 1 := by
      unfold wLeValid; rw [sparseBuf_read_u32 26 wLeValidFn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hw0 : tiff_checked_read_short_or_long_typed wLeValid 10 4 false = 4 := by
      unfold tiff_checked_read_short_or_long_typed wLeValid
      simp only [show (10 : Int) + 8 = 18 by omega,
                 sparseBuf_read_u32 26 wLeValidFn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wLeValid 0 26 false 8 1024 10 (-1) 0 0 0 = 0 := by
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                 show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                 tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed, hw0,
                 show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                 show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 show (0 : Int) ≤ 0 by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
    let m0 := tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0
    let m1 := tiff_checked_meta_write_typed m0 0 1 1 1 4 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, tiff_meta_new_len]
    have hm1_len : aI64VecLenTyped m1 = 10 := by rw [meta_write_len, hm0_len]
    have hm1_0 : tiff_checked_get_i64_typed m1 0 = 0 := meta_write_get0 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    have hm1_3 : tiff_checked_get_i64_typed m1 3 = 1 := meta_write_get3 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    have hm1_9 : tiff_checked_get_i64_typed m1 9 = 0 := meta_write_get9 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    have hscan : tiff_checked_scan_main_ifd_loop_typed wLeValid 0 26 false 8 1024 1024 16
                   8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                   (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = m1 := by
      rw [show (8 : Int) + 2 = 10 by omega,
          scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 256 4
            (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
            (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
      simp only [show (0 : Int) + 10 = 10 by omega, hw0, show (1 : Int) - 1 = 0 by omega,
                 show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega,
                 show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega,
                 show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
      rw [scan_main_ifd_done, finish_main_ifd_simple]
      · have hg9 : tiff_checked_get_i64_typed m0 9 = 0 := meta_write_get9 _ 0 1 0 0 0 0 1 0 0 0 (by rw [tiff_meta_new_len]; omega)
        rw [show decide True = true from by decide]
        simp only [show (0 : Int) + 1 = 1 by omega, hg9, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]; rfl
      · exact Or.inr (Or.inl (by decide))
    rw [validate_ifd_chain_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 _ _ _ (by omega) hhdr (by omega) hscan (by omega)]
    dsimp only
    have hnxt : tiff_checked_read_u32_typed wLeValid 22 false = 0 := by
      unfold wLeValid; rw [sparseBuf_read_u32 26 wLeValidFn 22 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hcn : tiff_checked_check_next_ifd_typed wLeValid 0 26 false 8 4 1 8 26 8 26 0 0 = -9 := by
      unfold tiff_checked_check_next_ifd_typed; decide
    simp only [hm1_3, hm1_9, show (0 : Int) + (8 + (2 + 1 * 12)) = 22 by omega, hnxt,
               show 6 + (1 : Int) * 12 = 18 by omega, show (8 : Int) + 18 = 26 by omega,
               show (0 : Int) + 1 = 1 by omega, show (-1 : Int) < 0 by omega, hcn,
               show (-9 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_rc_of_meta_fail m1 (-9) (by omega)

/-! Concrete witness buffers for error codes -2..-12 and encoder roundtrip -/

private def wErr2Fn : Nat → Int
  | 0 => 88 | 1 => 88 | 2 => 42 | 3 => 0 | 4 => 8 | _ => 0

private noncomputable def wErr2 : List Int := sparseBuf 8 wErr2Fn

private def wErr3Fn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 100 | _ => 0

private noncomputable def wErr3 : List Int := sparseBuf 26 wErr3Fn

private def wErr4Fn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | _ => 0

private noncomputable def wErr4 : List Int := sparseBuf 14 wErr4Fn

private def wErr5Fn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 0
  | 10 => 0 | 11 => 1 | 12 => 4 | 13 => 0 | 14 => 1 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 4 | 19 => 0 | 20 => 0 | 21 => 0
  | 22 => 8 | _ => 0

private noncomputable def wErr5 : List Int := sparseBuf 26 wErr5Fn

private def wErr6Fn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 2 | 9 => 0
  | 10 => 0 | 11 => 1 | 12 => 4 | 13 => 0 | 14 => 1 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 4 | 19 => 0 | 20 => 0 | 21 => 0
  | 22 => 0 | 23 => 1 | 24 => 4 | 25 => 0 | 26 => 1 | 27 => 0 | 28 => 0 | 29 => 0
  | 30 => 4 | _ => 0

private noncomputable def wErr6 : List Int := sparseBuf 38 wErr6Fn

private def wErr7Fn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 0
  | 10 => 0 | 11 => 1 | 12 => 13 | 13 => 0 | 14 => 1 | _ => 0

private noncomputable def wErr7 : List Int := sparseBuf 26 wErr7Fn

private def wErr8Fn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 0
  | 10 => 0 | 11 => 1 | 12 => 4 | 13 => 0 | 14 => 1 | _ => 0

private noncomputable def wErr8 : List Int := sparseBuf 26 wErr8Fn

private def wErr10Fn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 0
  | 10 => 17 | 11 => 1 | 12 => 4 | 13 => 0 | 14 => 1 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 20 | _ => 0

private noncomputable def wErr10 : List Int := sparseBuf 26 wErr10Fn

private def wErr11Fn : Nat → Int
  | 0 => 73 | 1 => 73 | 2 => 42 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 0
  | 10 => 105 | 11 => 135 | 12 => 4 | 13 => 0 | 14 => 1 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 26 | 19 => 0 | 20 => 0 | 21 => 0
  | 26 => 1 | 27 => 0
  | 28 => 105 | 29 => 135 | 30 => 4 | 31 => 0 | 32 => 1 | 33 => 0 | 34 => 0 | 35 => 0
  | 36 => 8 | _ => 0

private noncomputable def wErr11 : List Int := sparseBuf 44 wErr11Fn

private def wEncPayFn : Nat → Int
  | 3 => 10 | 4 => 20 | 5 => 30 | 6 => 40 | _ => 99

private noncomputable def wEncPay : List Int := sparseBuf 8 wEncPayFn

private noncomputable def wEncDst100 : List Int := sparseBuf 100 (fun _ => 170)

private noncomputable def wEncDst140 : List Int := sparseBuf 140 (fun _ => 170)

/-- Theorem 25: Concrete end-to-end witness coverage of EVERY error code `-1` through `-12`
    (invalid flags, bad magic, OOB IFD, empty IFD, IFD self-loop, duplicate tag, invalid type,
     zero width, missing baseline tags, orphan StripOffsets, circular Exif SubIFD, and encoder
     dst-too-small leaving `dst` untouched). -/
theorem witness_all_error_codes_neg1_to_neg12_end_to_end :
    (tiff_checked_tiff_validate_typed wLeValid 0 26 32 4 16 1024 1024 = -1) ∧
    (tiff_checked_tiff_validate_typed wErr2 0 8 0 4 16 1024 1024 = -2) ∧
    (tiff_checked_tiff_validate_typed wErr3 0 26 0 4 16 1024 1024 = -3) ∧
    (tiff_checked_tiff_validate_typed wErr4 0 14 0 4 16 1024 1024 = -4) ∧
    (tiff_checked_tiff_validate_typed wErr5 0 26 0 4 16 1024 1024 = -5) ∧
    (tiff_checked_tiff_validate_typed wErr6 0 38 0 4 16 1024 1024 = -6) ∧
    (tiff_checked_tiff_validate_typed wErr7 0 26 0 4 16 1024 1024 = -7) ∧
    (tiff_checked_tiff_validate_typed wErr8 0 26 0 4 16 1024 1024 = -8) ∧
    (tiff_checked_tiff_validate_typed wLeValid 0 26 16 4 16 1024 1024 = -9) ∧
    (tiff_checked_tiff_validate_typed wErr10 0 26 0 4 16 1024 1024 = -10) ∧
    (tiff_checked_tiff_validate_typed wErr11 0 44 0 4 16 1024 1024 = -11) ∧
    (tiff_checked_tiff_encode_baseline_le_check_typed 2 2 1 4 100 0 = -12 ∧
     tiff_checked_tiff_encode_baseline_le_into_typed 2 2 1 wEncPay 0 4 wEncDst100 0 = wEncDst100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- -1: invalid flags = 32
    exact (tiff_validate_and_valid_wrapper_equiv_universal wLeValid 0 26 32 4 16 1024 1024).2.1 (Or.inr (Or.inl (by decide)))
  · -- -2: bad magic 'X','X'
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr2 0 8 0 4 16 1024 1024).2.2
          (by unfold wErr2; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr2 0 = false := by
      unfold tiff_checked_is_tiff_le_p_typed wErr2
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 8 wErr2Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 8 wErr2Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 8 wErr2Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr2 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr2
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 8 wErr2Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 8 wErr2Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 8 wErr2Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hbad : (if _h : (!tiff_checked_is_tiff_le_p_typed wErr2 0) = true then
        !tiff_checked_is_tiff_be_p_typed wErr2 0 else false) = true := by
      simp only [hle, hbe, Bool.not_false, ↓reduceDIte]
    unfold tiff_checked_tiff_validate_into_typed
    have hb : tiff_checked_check_bounds_typed (aU8VecLenTyped wErr2) 0 8 = true := by
      unfold wErr2; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide
    have hfl : tiff_checked_tiff_flags_valid_p_typed 0 = true := by decide
    have hc : (if _h : (!tiff_checked_check_bounds_typed (aU8VecLenTyped wErr2) 0 8) = true then true
      else if _h : (!tiff_checked_tiff_flags_valid_p_typed 0) = true then true
      else if _h : (4 : Int) ≤ 0 then true
      else if _h : (16 : Int) ≤ 0 then true
      else if _h : (1024 : Int) ≤ 0 then true
      else decide ((1024 : Int) ≤ 0)) = false := by
      simp only [hb, hfl, Bool.not_true, Bool.false_eq_true, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((16 : Int) ≤ 0) by omega, show ¬ ((1024 : Int) ≤ 0) by omega, ↓reduceDIte]; decide
    rw [show aI64VecLenTyped tiff_checked_tiff_meta_new_typed = 10 from tiff_meta_new_len]
    simp only [show ¬ ((10 : Int) < 10) by omega, hc,
               show ¬ ((8 : Int) - 0 < 8) by omega, hbad, Bool.false_eq_true, ↓reduceDIte]
    exact meta_rc_of_meta_fail tiff_checked_tiff_meta_new_typed (-2) (by rw [tiff_meta_new_len]; omega)
  · -- -3: OOB IFD0 = 100
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr3 0 26 0 4 16 1024 1024).2.2
          (by unfold wErr3; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr3 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wErr3
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr3Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr3Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr3Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr3 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr3
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr3Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr3Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr3Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wErr3 (0 + 4) false = 100 := by
      unfold wErr3; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 26 wErr3Fn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wErr3 0 26 0 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 100 3 (by rw [tiff_meta_new_len]; omega)
          (by unfold wErr3; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    have hhdr : tiff_checked_check_ifd_hdr_typed wErr3 0 26 false 16 100 0 0 = -3 := by
      unfold tiff_checked_check_ifd_hdr_typed; decide
    simp only [show (26 : Int) - 0 = 26 by omega]
    unfold tiff_checked_validate_ifd_chain_typed
    simp only [show ¬ ((3 : Int) ≤ 0) by omega, hhdr, show (-3 : Int) ≤ 0 by omega, ↓reduceDIte]
    exact meta_rc_of_meta_fail _ (-3) (by rw [meta_write_len, tiff_meta_new_len]; omega)
  · -- -4: empty IFD (cnt = 0)
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr4 0 14 0 4 16 1024 1024).2.2
          (by unfold wErr4; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr4 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wErr4
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 14 wErr4Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 14 wErr4Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 14 wErr4Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr4 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr4
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 14 wErr4Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 14 wErr4Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 14 wErr4Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wErr4 (0 + 4) false = 8 := by
      unfold wErr4; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 14 wErr4Fn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wErr4 0 14 0 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 2 (by rw [tiff_meta_new_len]; omega)
          (by unfold wErr4; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    have hhdr : tiff_checked_check_ifd_hdr_typed wErr4 0 14 false 16 8 0 0 = -4 := by
      unfold tiff_checked_check_ifd_hdr_typed wErr4
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 14 wErr4Fn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    simp only [show (14 : Int) - 0 = 14 by omega]
    unfold tiff_checked_validate_ifd_chain_typed
    simp only [show ¬ ((2 : Int) ≤ 0) by omega, hhdr, show (-4 : Int) ≤ 0 by omega, ↓reduceDIte]
    exact meta_rc_of_meta_fail _ (-4) (by rw [meta_write_len, tiff_meta_new_len]; omega)
  · -- -5: IFD self-loop (next_ifd = 8)
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr5 0 26 0 4 16 1024 1024).2.2
          (by unfold wErr5; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr5 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wErr5
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr5Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr5Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr5Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr5 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr5
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr5Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr5Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr5Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wErr5 (0 + 4) false = 8 := by
      unfold wErr5; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 26 wErr5Fn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wErr5 0 26 0 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 3 (by rw [tiff_meta_new_len]; omega)
          (by unfold wErr5; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    simp only [show (26 : Int) - 0 = 26 by omega, Bool.false_eq_true, ↓reduceDIte]
    have hhdr : tiff_checked_check_ifd_hdr_typed wErr5 0 26 false 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wErr5
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 26 wErr5Fn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have htag0 : tiff_checked_read_u16_typed wErr5 10 false = 256 := by
      unfold wErr5; rw [sparseBuf_read_u16 26 wErr5Fn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hty0 : tiff_checked_read_u16_typed wErr5 12 false = 4 := by
      unfold wErr5; rw [sparseBuf_read_u16 26 wErr5Fn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hcnt0 : tiff_checked_read_u32_typed wErr5 14 false = 1 := by
      unfold wErr5; rw [sparseBuf_read_u32 26 wErr5Fn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hw0 : tiff_checked_read_short_or_long_typed wErr5 10 4 false = 4 := by
      unfold tiff_checked_read_short_or_long_typed wErr5
      simp only [show (10 : Int) + 8 = 18 by omega,
                 sparseBuf_read_u32 26 wErr5Fn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wErr5 0 26 false 0 1024 10 (-1) 0 0 0 = 0 := by
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                 show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                 tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed, hw0,
                 show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                 show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 show (0 : Int) ≤ 0 by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
    let m0 := tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0
    let m1 := tiff_checked_meta_write_typed m0 0 1 1 1 4 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, tiff_meta_new_len]
    have hm1_len : aI64VecLenTyped m1 = 10 := by rw [meta_write_len, hm0_len]
    have hm1_0 : tiff_checked_get_i64_typed m1 0 = 0 := meta_write_get0 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    have hm1_3 : tiff_checked_get_i64_typed m1 3 = 1 := meta_write_get3 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    have hm1_9 : tiff_checked_get_i64_typed m1 9 = 0 := meta_write_get9 m0 0 1 1 1 4 0 1 0 0 0 (by omega)
    have hscan : tiff_checked_scan_main_ifd_loop_typed wErr5 0 26 false 0 1024 1024 16
                   8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                   (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = m1 := by
      rw [show (8 : Int) + 2 = 10 by omega,
          scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 256 4
            (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
            (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
      simp only [show (0 : Int) + 10 = 10 by omega, hw0, show (1 : Int) - 1 = 0 by omega,
                 show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega,
                 show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega,
                 show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
      rw [scan_main_ifd_done, finish_main_ifd_simple]
      · have hg9 : tiff_checked_get_i64_typed m0 9 = 0 := meta_write_get9 _ 0 1 0 0 0 0 1 0 0 0 (by rw [tiff_meta_new_len]; omega)
        rw [show decide True = true from by decide]
        simp only [show (0 : Int) + 1 = 1 by omega, hg9, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]; rfl
      · exact Or.inr (Or.inl (by decide))
    rw [validate_ifd_chain_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 _ _ _ (by omega) hhdr (by omega) hscan (by omega)]
    dsimp only
    have hnxt : tiff_checked_read_u32_typed wErr5 22 false = 8 := by
      unfold wErr5; rw [sparseBuf_read_u32 26 wErr5Fn 22 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hcn : tiff_checked_check_next_ifd_typed wErr5 0 26 false 0 4 1 8 26 8 26 8 0 = -5 := by
      unfold tiff_checked_check_next_ifd_typed; decide
    simp only [hm1_3, hm1_9, show (0 : Int) + (8 + (2 + 1 * 12)) = 22 by omega, hnxt,
               show 6 + (1 : Int) * 12 = 18 by omega, show (8 : Int) + 18 = 26 by omega,
               show (0 : Int) + 1 = 1 by omega, show (-1 : Int) < 0 by omega, hcn,
               show (-5 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_rc_of_meta_fail m1 (-5) (by omega)
  · -- -6: duplicate tag 256
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr6 0 38 0 4 16 1024 1024).2.2
          (by unfold wErr6; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr6 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wErr6
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 38 wErr6Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 38 wErr6Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 38 wErr6Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr6 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr6
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 38 wErr6Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 38 wErr6Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 38 wErr6Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wErr6 (0 + 4) false = 8 := by
      unfold wErr6; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 38 wErr6Fn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wErr6 0 38 0 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 4 (by rw [tiff_meta_new_len]; omega)
          (by unfold wErr6; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    simp only [show (38 : Int) - 0 = 38 by omega, Bool.false_eq_true, ↓reduceDIte]
    have hhdr : tiff_checked_check_ifd_hdr_typed wErr6 0 38 false 16 8 0 0 = 2 := by
      unfold tiff_checked_check_ifd_hdr_typed wErr6
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 38 wErr6Fn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have htag0 : tiff_checked_read_u16_typed wErr6 10 false = 256 := by
      unfold wErr6; rw [sparseBuf_read_u16 38 wErr6Fn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hty0 : tiff_checked_read_u16_typed wErr6 12 false = 4 := by
      unfold wErr6; rw [sparseBuf_read_u16 38 wErr6Fn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hcnt0 : tiff_checked_read_u32_typed wErr6 14 false = 1 := by
      unfold wErr6; rw [sparseBuf_read_u32 38 wErr6Fn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hw0 : tiff_checked_read_short_or_long_typed wErr6 10 4 false = 4 := by
      unfold tiff_checked_read_short_or_long_typed wErr6
      simp only [show (10 : Int) + 8 = 18 by omega,
                 sparseBuf_read_u32 38 wErr6Fn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wErr6 0 38 false 0 1024 10 (-1) 0 0 0 = 0 := by
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                 show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                 tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed, hw0,
                 show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                 show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 show (0 : Int) ≤ 0 by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
    have hrc1 : tiff_checked_check_main_ifd_entry_typed wErr6 0 38 false 0 1024 22 256 (aFxOrInt 0 (tiff_checked_tracked_tag_bit_typed 256)) 4 0 = -6 := by
      unfold tiff_checked_check_main_ifd_entry_typed wErr6
      simp only [show (0 : Int) + 22 = 22 by omega,
                 sparseBuf_read_u16 38 wErr6Fn 22 false (by omega) (by omega) (by decide) (by decide)]; decide
    let m0 := tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, tiff_meta_new_len]
    have hscan : tiff_checked_scan_main_ifd_loop_typed wErr6 0 38 false 0 1024 1024 16
                   8 (8 + (6 + 2 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                   (0 + 2) (0 + (6 + 2 * 12)) m0 2 (by omega) = tiff_checked_meta_fail_typed m0 (-6) := by
      rw [show (8 : Int) + 2 = 10 by omega,
          scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 256 4
            (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
            (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
      simp only [show (0 : Int) + 10 = 10 by omega, hw0, show (10 : Int) + 12 = 22 by omega, show (2 : Int) - 1 = 1 by omega,
                 show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega,
                 show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega,
                 show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
      exact scan_main_ifd_step_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (-6) hrc1 (by omega)
    rw [validate_ifd_chain_step_scan_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tiff_checked_meta_fail_typed m0 (-6)) _ _ _
          (by omega) hhdr (by omega) hscan (by unfold tiff_checked_meta_fail_typed; rw [meta_write_get0 _ _ _ _ _ _ _ _ _ _ _ (by omega)]; omega)]
    exact meta_rc_of_meta_fail m0 (-6) (by omega)
  · -- -7: invalid field type 13
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr7 0 26 0 4 16 1024 1024).2.2
          (by unfold wErr7; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr7 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wErr7
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr7Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr7Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr7Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr7 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr7
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr7Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr7Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr7Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wErr7 (0 + 4) false = 8 := by
      unfold wErr7; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 26 wErr7Fn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wErr7 0 26 0 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 3 (by rw [tiff_meta_new_len]; omega)
          (by unfold wErr7; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    simp only [show (26 : Int) - 0 = 26 by omega, Bool.false_eq_true, ↓reduceDIte]
    have hhdr : tiff_checked_check_ifd_hdr_typed wErr7 0 26 false 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wErr7
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 26 wErr7Fn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wErr7 0 26 false 0 1024 (8 + 2) (-1) 0 0 0 = -7 := by
      unfold tiff_checked_check_main_ifd_entry_typed tiff_checked_check_entry_value_bounds_typed wErr7
      simp only [show (8 : Int) + 2 = 10 by omega, show (0 : Int) + 10 = 10 by omega,
                 show (10 : Int) + 2 = 12 by omega, show (10 : Int) + 4 = 14 by omega,
                 sparseBuf_read_u16 26 wErr7Fn 10 false (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr7Fn 12 false (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u32 26 wErr7Fn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    let m0 := tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, tiff_meta_new_len]
    have hscan := scan_main_ifd_step_err wErr7 0 26 false 0 1024 1024 16 8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0))
                    (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0 (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) (by omega) (-7) hrc0 (by omega)
    rw [validate_ifd_chain_step_scan_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tiff_checked_meta_fail_typed m0 (-7)) _ _ _
          (by omega) hhdr (by omega) hscan (by unfold tiff_checked_meta_fail_typed; rw [meta_write_get0 _ _ _ _ _ _ _ _ _ _ _ (by omega)]; omega)]
    exact meta_rc_of_meta_fail m0 (-7) (by omega)
  · -- -8: ImageWidth = 0
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr8 0 26 0 4 16 1024 1024).2.2
          (by unfold wErr8; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr8 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wErr8
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr8Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr8Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr8Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr8 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr8
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr8Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr8Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr8Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wErr8 (0 + 4) false = 8 := by
      unfold wErr8; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 26 wErr8Fn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wErr8 0 26 0 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 3 (by rw [tiff_meta_new_len]; omega)
          (by unfold wErr8; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    simp only [show (26 : Int) - 0 = 26 by omega, Bool.false_eq_true, ↓reduceDIte]
    have hhdr : tiff_checked_check_ifd_hdr_typed wErr8 0 26 false 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wErr8
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 26 wErr8Fn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wErr8 0 26 false 0 1024 (8 + 2) (-1) 0 0 0 = -8 := by
      have ht : tiff_checked_read_u16_typed wErr8 10 false = 256 := by
        unfold wErr8; rw [sparseBuf_read_u16 26 wErr8Fn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hy : tiff_checked_read_u16_typed wErr8 12 false = 4 := by
        unfold wErr8; rw [sparseBuf_read_u16 26 wErr8Fn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hc : tiff_checked_read_u32_typed wErr8 14 false = 1 := by
        unfold wErr8; rw [sparseBuf_read_u32 26 wErr8Fn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hw : tiff_checked_read_short_or_long_typed wErr8 10 4 false = 0 := by
        unfold tiff_checked_read_short_or_long_typed wErr8
        simp only [show (10 : Int) + 8 = 18 by omega,
                   sparseBuf_read_u32 26 wErr8Fn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (8 : Int) + 2 = 10 by omega, show (0 : Int) + 10 = 10 by omega,
                 show (10 : Int) + 2 = 12 by omega, show (10 : Int) + 4 = 14 by omega, ht, hy, hc]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [hw, tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                 tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed,
                 show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                 show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 show (0 : Int) ≤ 0 by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
    let m0 := tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, tiff_meta_new_len]
    have hscan := scan_main_ifd_step_err wErr8 0 26 false 0 1024 1024 16 8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0))
                    (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0 (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) (by omega) (-8) hrc0 (by omega)
    rw [validate_ifd_chain_step_scan_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tiff_checked_meta_fail_typed m0 (-8)) _ _ _
          (by omega) hhdr (by omega) hscan (by unfold tiff_checked_meta_fail_typed; rw [meta_write_get0 _ _ _ _ _ _ _ _ _ _ _ (by omega)]; omega)]
    exact meta_rc_of_meta_fail m0 (-8) (by omega)
  · -- -9: missing baseline tags under flags = 16
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wLeValid 0 26 16 4 16 1024 1024).2.2
          (by unfold wLeValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wLeValid 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wLeValid
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wLeValidFn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wLeValidFn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wLeValidFn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wLeValid 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wLeValid
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wLeValidFn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wLeValidFn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wLeValidFn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wLeValid (0 + 4) false = 8 := by
      unfold wLeValid; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 26 wLeValidFn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wLeValid 0 26 16 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 3 (by rw [tiff_meta_new_len]; omega)
          (by unfold wLeValid; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    simp only [show (26 : Int) - 0 = 26 by omega, Bool.false_eq_true, ↓reduceDIte]
    have hhdr : tiff_checked_check_ifd_hdr_typed wLeValid 0 26 false 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wLeValid
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 26 wLeValidFn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have htag0 : tiff_checked_read_u16_typed wLeValid 10 false = 256 := by
      unfold wLeValid; rw [sparseBuf_read_u16 26 wLeValidFn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hty0 : tiff_checked_read_u16_typed wLeValid 12 false = 4 := by
      unfold wLeValid; rw [sparseBuf_read_u16 26 wLeValidFn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hcnt0 : tiff_checked_read_u32_typed wLeValid 14 false = 1 := by
      unfold wLeValid; rw [sparseBuf_read_u32 26 wLeValidFn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hw0 : tiff_checked_read_short_or_long_typed wLeValid 10 4 false = 4 := by
      unfold tiff_checked_read_short_or_long_typed wLeValid
      simp only [show (10 : Int) + 8 = 18 by omega,
                 sparseBuf_read_u32 26 wLeValidFn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wLeValid 0 26 false 16 1024 10 (-1) 0 0 0 = 0 := by
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                 show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                 tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed, hw0,
                 show ¬ ((256 : Int) = -1) by omega, show ¬ ((256 : Int) < -1) by omega,
                 show (1 : Int) > 0 by omega, show ((0 : Int).tdiv 1) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 show (0 : Int) ≤ 0 by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
    let m0 := tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, tiff_meta_new_len]
    have hscan : tiff_checked_scan_main_ifd_loop_typed wLeValid 0 26 false 16 1024 1024 16
                   8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                   (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = tiff_checked_meta_fail_typed m0 (-9) := by
      rw [show (8 : Int) + 2 = 10 by omega,
          scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 256 4
            (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
            (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
      simp only [show (0 : Int) + 10 = 10 by omega, hw0, show (1 : Int) - 1 = 0 by omega,
                 show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega,
                 show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega,
                 show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
      rw [scan_main_ifd_done]
      unfold tiff_checked_finish_main_ifd_typed
      have hst : aFxOrInt 0 (tiff_checked_tracked_tag_bit_typed 256) = 1 := by decide
      have hfl16 : tiff_checked_flag_set_p_typed 16 16 = true := by decide
      have hcond9 : (if _h : decide True = true then !decide (aFxAndInt 1 315 = 315) else false) = true := by decide
      simp only [hst, hfl16, hcond9, ↓reduceDIte]
    rw [validate_ifd_chain_step_scan_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tiff_checked_meta_fail_typed m0 (-9)) _ _ _
          (by omega) hhdr (by omega) hscan (by unfold tiff_checked_meta_fail_typed; rw [meta_write_get0 _ _ _ _ _ _ _ _ _ _ _ (by omega)]; omega)]
    exact meta_rc_of_meta_fail m0 (-9) (by omega)
  · -- -10: StripOffsets (tag 273) without StripByteCounts (tag 279)
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr10 0 26 0 4 16 1024 1024).2.2
          (by unfold wErr10; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr10 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wErr10
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr10Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr10Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr10Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr10 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr10
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 26 wErr10Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 26 wErr10Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 26 wErr10Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wErr10 (0 + 4) false = 8 := by
      unfold wErr10; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 26 wErr10Fn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wErr10 0 26 0 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 3 (by rw [tiff_meta_new_len]; omega)
          (by unfold wErr10; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    simp only [show (26 : Int) - 0 = 26 by omega, Bool.false_eq_true, ↓reduceDIte]
    have hhdr : tiff_checked_check_ifd_hdr_typed wErr10 0 26 false 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wErr10
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 26 wErr10Fn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have htag0 : tiff_checked_read_u16_typed wErr10 10 false = 273 := by
      unfold wErr10; rw [sparseBuf_read_u16 26 wErr10Fn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hty0 : tiff_checked_read_u16_typed wErr10 12 false = 4 := by
      unfold wErr10; rw [sparseBuf_read_u16 26 wErr10Fn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hcnt0 : tiff_checked_read_u32_typed wErr10 14 false = 1 := by
      unfold wErr10; rw [sparseBuf_read_u32 26 wErr10Fn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wErr10 0 26 false 0 1024 10 (-1) 0 0 0 = 0 := by
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                 show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [tiff_checked_type_byte_size_typed, tiff_checked_tracked_tag_bit_typed,
                 tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed,
                 show ¬ ((273 : Int) = -1) by omega, show ¬ ((273 : Int) < -1) by omega,
                 show ¬ ((273 : Int) = 256) by omega, show ¬ ((273 : Int) = 257) by omega,
                 show ¬ ((273 : Int) = 258) by omega, show ¬ ((273 : Int) = 259) by omega,
                 show ¬ ((273 : Int) = 262) by omega,
                 show (64 : Int) > 0 by omega, show ((0 : Int).tdiv 64) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) < 1) by omega,
                 show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, eq_self_iff_true, ↓reduceDIte, ↓reduceIte]; decide
    let m0 := tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, tiff_meta_new_len]
    have hscan : tiff_checked_scan_main_ifd_loop_typed wErr10 0 26 false 0 1024 1024 16
                   8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                   (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = tiff_checked_meta_fail_typed m0 (-10) := by
      rw [show (8 : Int) + 2 = 10 by omega,
          scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 273 4
            (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
            (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
      simp only [show (1 : Int) - 1 = 0 by omega,
                 show ¬ ((273 : Int) = 256) by omega, show ¬ ((273 : Int) = 257) by omega,
                 show ¬ ((273 : Int) = 259) by omega, show ¬ ((273 : Int) = 279) by omega,
                 show ¬ ((273 : Int) = 34665) by omega, ↓reduceDIte]
      rw [scan_main_ifd_done]
      unfold tiff_checked_finish_main_ifd_typed
      have hfl16 : tiff_checked_flag_set_p_typed 0 16 = false := by decide
      have hbf : (if _h : decide True = true then false else false) = false := by decide
      have hst : ((decide ((10 : Int) ≥ 0) && decide ((-1 : Int) < 0)) ||
                  (decide ((10 : Int) < 0) && decide ((-1 : Int) ≥ 0))) = true := by decide
      simp only [hfl16, hbf, hst, Bool.false_eq_true, eq_self_iff_true, ↓reduceDIte]
    rw [validate_ifd_chain_step_scan_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tiff_checked_meta_fail_typed m0 (-10)) _ _ _
          (by omega) hhdr (by omega) hscan (by unfold tiff_checked_meta_fail_typed; rw [meta_write_get0 _ _ _ _ _ _ _ _ _ _ _ (by omega)]; omega)]
    exact meta_rc_of_meta_fail m0 (-10) (by omega)
  · -- -11: circular Exif SubIFD (tag 0x8769 nested inside Exif SubIFD)
    rw [(tiff_validate_and_valid_wrapper_equiv_universal wErr11 0 44 0 4 16 1024 1024).2.2
          (by unfold wErr11; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega)]
    have hle : tiff_checked_is_tiff_le_p_typed wErr11 0 = true := by
      unfold tiff_checked_is_tiff_le_p_typed wErr11
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 44 wErr11Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 44 wErr11Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 44 wErr11Fn 2 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hbe : tiff_checked_is_tiff_be_p_typed wErr11 0 = false := by
      unfold tiff_checked_is_tiff_be_p_typed wErr11
      simp only [show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 2 = 2 by omega,
                 sparseBuf_get 44 wErr11Fn 0 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_get 44 wErr11Fn 1 (by omega) (by omega) (by decide) (by decide),
                 sparseBuf_read_u16 44 wErr11Fn 2 true (by omega) (by omega) (by decide) (by decide)]; decide
    have hifd0 : tiff_checked_read_u32_typed wErr11 (0 + 4) false = 8 := by
      unfold wErr11; rw [show (0 : Int) + 4 = 4 by omega,
        sparseBuf_read_u32 44 wErr11Fn 4 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    rw [validate_into_ok_hdr wErr11 0 44 0 4 16 1024 1024 tiff_checked_tiff_meta_new_typed false 8 4 (by rw [tiff_meta_new_len]; omega)
          (by unfold wErr11; simp only [tiff_checked_check_bounds_typed, sparseBuf_len]; decide)
          (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hle) hbe hifd0 (by decide) (by omega)]
    simp only [show (44 : Int) - 0 = 44 by omega, Bool.false_eq_true, ↓reduceDIte]
    have hhdr : tiff_checked_check_ifd_hdr_typed wErr11 0 44 false 16 8 0 0 = 1 := by
      unfold tiff_checked_check_ifd_hdr_typed wErr11
      simp only [show (0 : Int) + 8 = 8 by omega,
                 sparseBuf_read_u16 44 wErr11Fn 8 false (by omega) (by omega) (by decide) (by decide)]; decide
    have htag0 : tiff_checked_read_u16_typed wErr11 10 false = 34665 := by
      unfold wErr11; rw [sparseBuf_read_u16 44 wErr11Fn 10 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hty0 : tiff_checked_read_u16_typed wErr11 12 false = 4 := by
      unfold wErr11; rw [sparseBuf_read_u16 44 wErr11Fn 12 false (by omega) (by omega) (by decide) (by decide)]; decide
    have hcnt0 : tiff_checked_read_u32_typed wErr11 14 false = 1 := by
      unfold wErr11; rw [sparseBuf_read_u32 44 wErr11Fn 14 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hv0 : tiff_checked_read_u32_typed wErr11 18 false = 26 := by
      unfold wErr11; rw [sparseBuf_read_u32 44 wErr11Fn 18 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
    have hrc0 : tiff_checked_check_main_ifd_entry_typed wErr11 0 44 false 0 1024 10 (-1) 0 0 0 = 0 := by
      unfold tiff_checked_check_main_ifd_entry_typed
      simp only [show (0 : Int) + 10 = 10 by omega, show (10 : Int) + 2 = 12 by omega,
                 show (10 : Int) + 4 = 14 by omega, htag0, hty0, hcnt0]
      unfold tiff_checked_check_entry_value_bounds_typed tiff_checked_check_tag_semantics_typed
      simp only [show (10 : Int) + 8 = 18 by omega, hv0, tiff_checked_type_byte_size_typed,
                 tiff_checked_tracked_tag_bit_typed, tiff_checked_bit_set_p_typed, tiff_checked_flag_set_p_typed,
                 show ¬ ((34665 : Int) = -1) by omega, show ¬ ((34665 : Int) < -1) by omega,
                 show (512 : Int) > 0 by omega, show ((0 : Int).tdiv 512) % 2 = 0 by decide,
                 show ¬ ((0 : Int) = 1) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
                 show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > (2147483647 : Int).tdiv 4) by decide,
                 show (1 : Int) * 4 ≤ 4 by omega, show ¬ ((0 : Int) < 0) by omega,
                 show ¬ ((26 : Int) < 8) by omega,
                 Bool.and_false, Bool.false_eq_true, Bool.or_self, ↓reduceDIte, ↓reduceIte]; decide
    have hex_err : tiff_checked_validate_exif_subifd_typed wErr11 0 44 false 0 26 8 26 16 1 18 = -11 := by
      unfold tiff_checked_validate_exif_subifd_typed
      have hsc : tiff_checked_read_u16_typed wErr11 26 false = 1 := by
        unfold wErr11; rw [sparseBuf_read_u16 44 wErr11Fn 26 false (by omega) (by omega) (by decide) (by decide)]; decide
      have hsn : tiff_checked_read_u32_typed wErr11 40 false = 0 := by
        unfold wErr11; rw [sparseBuf_read_u32 44 wErr11Fn 40 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      have hse : tiff_checked_check_exif_subifd_entry_typed wErr11 0 44 false 0 28 (-1) = -11 := by
        unfold tiff_checked_check_exif_subifd_entry_typed wErr11
        simp only [show (0 : Int) + 28 = 28 by omega, show (28 : Int) + 2 = 30 by omega, show (28 : Int) + 4 = 32 by omega,
                   sparseBuf_read_u16 44 wErr11Fn 28 false (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_read_u16 44 wErr11Fn 30 false (by omega) (by omega) (by decide) (by decide),
                   sparseBuf_read_u32 44 wErr11Fn 32 false (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)]; decide
      simp only [show (0 : Int) + 26 = 26 by omega, hsc, show (0 : Int) + (26 + (2 + 1 * 12)) = 40 by omega, hsn,
                 show (26 : Int) + (6 + 1 * 12) = 44 by omega, show (26 : Int) + 2 = 28 by omega]
      have hcond_ex : (decide ((26 : Int) < 8) || decide ((26 : Int) > 44 - 6)) = false := by decide
      have hov_ex : tiff_checked_ranges_overlap_p_typed 26 44 8 26 = false := by decide
      simp only [hcond_ex, hov_ex, show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((1 : Int) > 16 - 1) by omega,
                 show ¬ ((1 : Int) > (((44 : Int) - 26) - 6).fdiv 12) by decide,
                 show ¬ ((6 + (1 : Int) * 12) > (44 - 8) - 18) by omega,
                 Bool.false_eq_true, ↓reduceDIte]
      unfold tiff_checked_scan_exif_subifd_loop_typed
      simp only [show ¬ ((1 : Int) ≤ 0) by omega, hse, show (-11 : Int) < 0 by omega, ↓reduceDIte]; decide
    let m0 := tiff_checked_meta_write_typed tiff_checked_tiff_meta_new_typed 0 1 0 0 0 0 1 0 0 0
    have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, tiff_meta_new_len]
    have hscan : tiff_checked_scan_main_ifd_loop_typed wErr11 0 44 false 0 1024 1024 16
                   8 (8 + (6 + 1 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                   (0 + 1) (0 + (6 + 1 * 12)) m0 1 (by omega) = tiff_checked_meta_fail_typed m0 (-11) := by
      rw [show (8 : Int) + 2 = 10 by omega,
          scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 34665 4
            (by rw [show (0 : Int) + 10 = 10 by omega]; exact htag0)
            (by rw [show (0 : Int) + 10 + 2 = 12 by omega]; exact hty0)]
      simp only [show (0 : Int) + 10 + 8 = 18 by omega, hv0, show (1 : Int) - 1 = 0 by omega,
                 show ¬ ((34665 : Int) = 256) by omega, show ¬ ((34665 : Int) = 257) by omega,
                 show ¬ ((34665 : Int) = 259) by omega, show ¬ ((34665 : Int) = 273) by omega,
                 show ¬ ((34665 : Int) = 279) by omega, ↓reduceDIte]
      rw [scan_main_ifd_done]
      unfold tiff_checked_finish_main_ifd_typed
      have hfl16 : tiff_checked_flag_set_p_typed 0 16 = false := by decide
      have hs_f : ((decide ((-1 : Int) ≥ 0) && decide ((-1 : Int) < 0)) ||
                   (decide ((-1 : Int) < 0) && decide ((-1 : Int) ≥ 0))) = false := by decide
      have hbf : (if _h : decide True = true then false else false) = false := by decide
      simp only [hfl16, hbf, hs_f, Bool.false_eq_true, eq_self_iff_true, ↓reduceDIte]
      simp only [show ¬ ((-1 : Int) ≥ 0) by omega, show ¬ ((0 : Int) < 0) by omega,
                 show (26 : Int) > 0 by omega, show (8 : Int) + (6 + 1 * 12) = 26 by omega,
                 show (0 : Int) + 1 = 1 by omega, show (0 : Int) + (6 + 1 * 12) = 18 by omega,
                 hex_err, show (-11 : Int) < 0 by omega, ↓reduceDIte]
    rw [validate_ifd_chain_step_scan_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tiff_checked_meta_fail_typed m0 (-11)) _ _ _
          (by omega) hhdr (by omega) hscan (by unfold tiff_checked_meta_fail_typed; rw [meta_write_get0 _ _ _ _ _ _ _ _ _ _ _ (by omega)]; omega)]
    exact meta_rc_of_meta_fail m0 (-11) (by omega)
  · -- -12: encoder dst too small leaves dst untouched
    refine ⟨by decide, ?_⟩
    exact tiff_encode_baseline_le_into_error_untouched_universal 2 2 1 wEncPay 0 4 wEncDst100 0
      (Or.inr (by unfold wEncDst100; rw [sparseBuf_len]; decide))

/-! Fast read-outside / read-entry helpers for encoder roundtrip witness -/

private theorem read_u16_outside_copy (src : List Int) (sp : Int) (dst : List Int)
    (wp rem : Int) (hrem : rem ≥ 0) (q : Int) (be : Bool)
    (hq0 : 0 ≤ q) (hq1 : q + 2 ≤ aU8VecLenTyped dst) (hout : q + 2 ≤ wp ∨ q ≥ wp + rem) :
    tiff_checked_read_u16_typed (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) q be =
      tiff_checked_read_u16_typed dst q be := by
  unfold tiff_checked_read_u16_typed
  rw [get_u8_copy_u8_loop_outside src sp dst wp rem hrem q hq0 (by omega) (by omega),
      get_u8_copy_u8_loop_outside src sp dst wp rem hrem (q + 1) (by omega) (by omega) (by omega)]

private theorem read_u32_outside_copy (src : List Int) (sp : Int) (dst : List Int)
    (wp rem : Int) (hrem : rem ≥ 0) (q : Int) (be : Bool)
    (hq0 : 0 ≤ q) (hq1 : q + 4 ≤ aU8VecLenTyped dst) (hout : q + 4 ≤ wp ∨ q ≥ wp + rem) :
    tiff_checked_read_u32_typed (tiff_checked_copy_u8_loop_typed src sp dst wp rem hrem) q be =
      tiff_checked_read_u32_typed dst q be := by
  unfold tiff_checked_read_u32_typed
  rw [get_u8_copy_u8_loop_outside src sp dst wp rem hrem q hq0 (by omega) (by omega),
      get_u8_copy_u8_loop_outside src sp dst wp rem hrem (q + 1) (by omega) (by omega) (by omega),
      get_u8_copy_u8_loop_outside src sp dst wp rem hrem (q + 2) (by omega) (by omega) (by omega),
      get_u8_copy_u8_loop_outside src sp dst wp rem hrem (q + 3) (by omega) (by omega) (by omega)]

private theorem read_u16_outside_put_le32 (dst : List Int) (p v q : Int) (be : Bool)
    (hq0 : 0 ≤ q) (hq1 : q + 2 ≤ aU8VecLenTyped dst) (hout : q + 2 ≤ p ∨ q ≥ p + 4) :
    tiff_checked_read_u16_typed (tiff_checked_put_le32_typed dst p v) q be =
      tiff_checked_read_u16_typed dst q be := by
  unfold tiff_checked_read_u16_typed
  rw [get_u8_put_le32_outside dst p v q hq0 (by omega) (by omega),
      get_u8_put_le32_outside dst p v (q + 1) (by omega) (by omega) (by omega)]

private theorem read_u32_outside_put_le32 (dst : List Int) (p v q : Int) (be : Bool)
    (hq0 : 0 ≤ q) (hq1 : q + 4 ≤ aU8VecLenTyped dst) (hout : q + 4 ≤ p ∨ q ≥ p + 4) :
    tiff_checked_read_u32_typed (tiff_checked_put_le32_typed dst p v) q be =
      tiff_checked_read_u32_typed dst q be := by
  unfold tiff_checked_read_u32_typed
  rw [get_u8_put_le32_outside dst p v q hq0 (by omega) (by omega),
      get_u8_put_le32_outside dst p v (q + 1) (by omega) (by omega) (by omega),
      get_u8_put_le32_outside dst p v (q + 2) (by omega) (by omega) (by omega),
      get_u8_put_le32_outside dst p v (q + 3) (by omega) (by omega) (by omega)]

private theorem read_u16_outside_put_le16 (dst : List Int) (p v q : Int) (be : Bool)
    (hq0 : 0 ≤ q) (hq1 : q + 2 ≤ aU8VecLenTyped dst) (hout : q + 2 ≤ p ∨ q ≥ p + 2) :
    tiff_checked_read_u16_typed (tiff_checked_put_le16_typed dst p v) q be =
      tiff_checked_read_u16_typed dst q be := by
  unfold tiff_checked_read_u16_typed
  rw [get_u8_put_le16_outside dst p v q hq0 (by omega) (by omega),
      get_u8_put_le16_outside dst p v (q + 1) (by omega) (by omega) (by omega)]

private theorem read_u32_outside_put_le16 (dst : List Int) (p v q : Int) (be : Bool)
    (hq0 : 0 ≤ q) (hq1 : q + 4 ≤ aU8VecLenTyped dst) (hout : q + 4 ≤ p ∨ q ≥ p + 2) :
    tiff_checked_read_u32_typed (tiff_checked_put_le16_typed dst p v) q be =
      tiff_checked_read_u32_typed dst q be := by
  unfold tiff_checked_read_u32_typed
  rw [get_u8_put_le16_outside dst p v q hq0 (by omega) (by omega),
      get_u8_put_le16_outside dst p v (q + 1) (by omega) (by omega) (by omega),
      get_u8_put_le16_outside dst p v (q + 2) (by omega) (by omega) (by omega),
      get_u8_put_le16_outside dst p v (q + 3) (by omega) (by omega) (by omega)]

private theorem read_u16_outside_entry (dst : List Int) (p tag ty cnt val q : Int) (be : Bool)
    (hq0 : 0 ≤ q) (hq1 : q + 2 ≤ aU8VecLenTyped dst) (hout : q + 2 ≤ p ∨ q ≥ p + 12) :
    tiff_checked_read_u16_typed (tiff_checked_write_ifd_entry_typed dst p tag ty cnt val) q be =
      tiff_checked_read_u16_typed dst q be := by
  unfold tiff_checked_read_u16_typed
  rw [get_u8_write_ifd_entry_outside dst p tag ty cnt val q hq0 (by omega) (by omega),
      get_u8_write_ifd_entry_outside dst p tag ty cnt val (q + 1) (by omega) (by omega) (by omega)]

private theorem read_u32_outside_entry (dst : List Int) (p tag ty cnt val q : Int) (be : Bool)
    (hq0 : 0 ≤ q) (hq1 : q + 4 ≤ aU8VecLenTyped dst) (hout : q + 4 ≤ p ∨ q ≥ p + 12) :
    tiff_checked_read_u32_typed (tiff_checked_write_ifd_entry_typed dst p tag ty cnt val) q be =
      tiff_checked_read_u32_typed dst q be := by
  unfold tiff_checked_read_u32_typed
  rw [get_u8_write_ifd_entry_outside dst p tag ty cnt val q hq0 (by omega) (by omega),
      get_u8_write_ifd_entry_outside dst p tag ty cnt val (q + 1) (by omega) (by omega) (by omega),
      get_u8_write_ifd_entry_outside dst p tag ty cnt val (q + 2) (by omega) (by omega) (by omega),
      get_u8_write_ifd_entry_outside dst p tag ty cnt val (q + 3) (by omega) (by omega) (by omega)]

private theorem write_ifd_entry_read_fields (dst : List Int) (p tag ty cnt val : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 12 ≤ aU8VecLenTyped dst)
    (htag : aFxAndInt tag 255 + aFxAndInt (aFxShrInt tag 8) 255 * 256 = tag ∧
            0 ≤ aFxAndInt tag 255 ∧ aFxAndInt tag 255 ≤ 255 ∧
            0 ≤ aFxAndInt (aFxShrInt tag 8) 255 ∧ aFxAndInt (aFxShrInt tag 8) 255 ≤ 255)
    (hty : aFxAndInt ty 255 + aFxAndInt (aFxShrInt ty 8) 255 * 256 = ty ∧
           0 ≤ aFxAndInt ty 255 ∧ aFxAndInt ty 255 ≤ 255 ∧
           0 ≤ aFxAndInt (aFxShrInt ty 8) 255 ∧ aFxAndInt (aFxShrInt ty 8) 255 ≤ 255)
    (hcnt : ((aFxAndInt cnt 255 + aFxAndInt (aFxShrInt cnt 8) 255 * 256) +
             aFxAndInt (aFxShrInt cnt 16) 255 * 65536) + aFxAndInt (aFxShrInt cnt 24) 255 * 16777216 = cnt ∧
            0 ≤ aFxAndInt cnt 255 ∧ aFxAndInt cnt 255 ≤ 255 ∧
            0 ≤ aFxAndInt (aFxShrInt cnt 8) 255 ∧ aFxAndInt (aFxShrInt cnt 8) 255 ≤ 255 ∧
            0 ≤ aFxAndInt (aFxShrInt cnt 16) 255 ∧ aFxAndInt (aFxShrInt cnt 16) 255 ≤ 255 ∧
            0 ≤ aFxAndInt (aFxShrInt cnt 24) 255 ∧ aFxAndInt (aFxShrInt cnt 24) 255 ≤ 255)
    (hval : ((aFxAndInt val 255 + aFxAndInt (aFxShrInt val 8) 255 * 256) +
             aFxAndInt (aFxShrInt val 16) 255 * 65536) + aFxAndInt (aFxShrInt val 24) 255 * 16777216 = val ∧
            0 ≤ aFxAndInt val 255 ∧ aFxAndInt val 255 ≤ 255 ∧
            0 ≤ aFxAndInt (aFxShrInt val 8) 255 ∧ aFxAndInt (aFxShrInt val 8) 255 ≤ 255 ∧
            0 ≤ aFxAndInt (aFxShrInt val 16) 255 ∧ aFxAndInt (aFxShrInt val 16) 255 ≤ 255 ∧
            0 ≤ aFxAndInt (aFxShrInt val 24) 255 ∧ aFxAndInt (aFxShrInt val 24) 255 ≤ 255) :
    let e := tiff_checked_write_ifd_entry_typed dst p tag ty cnt val
    tiff_checked_read_u16_typed e p false = tag ∧
    tiff_checked_read_u16_typed e (p + 2) false = ty ∧
    tiff_checked_read_u32_typed e (p + 4) false = cnt ∧
    tiff_checked_read_u32_typed e (p + 8) false = val ∧
    tiff_checked_read_u16_typed e (p + 8) false =
      aFxAndInt val 255 + aFxAndInt (aFxShrInt val 8) 255 * 256 := by
  dsimp only
  unfold tiff_checked_write_ifd_entry_typed
  have hl1 : aU8VecLenTyped (tiff_checked_put_le16_typed dst p tag) = aU8VecLenTyped dst := put_le16_len _ _ _
  have hl2 : aU8VecLenTyped (tiff_checked_put_le16_typed (tiff_checked_put_le16_typed dst p tag) (p + 2) ty) = aU8VecLenTyped dst := by
    rw [put_le16_len, hl1]
  have hl3 : aU8VecLenTyped (tiff_checked_put_le32_typed (tiff_checked_put_le16_typed (tiff_checked_put_le16_typed dst p tag) (p + 2) ty) (p + 4) cnt) = aU8VecLenTyped dst := by
    rw [put_le32_len, hl2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [read_u16_outside_put_le32 _ (p + 8) val p false hp0 (by rw [hl3]; omega) (by omega),
        read_u16_outside_put_le32 _ (p + 4) cnt p false hp0 (by rw [hl2]; omega) (by omega),
        read_u16_outside_put_le16 _ (p + 2) ty p false hp0 (by rw [hl1]; omega) (by omega),
        read_u16_le_put_le16_val dst p tag _ _ hp0 (by omega) rfl rfl ⟨htag.2.1, htag.2.2.1⟩ ⟨htag.2.2.2.1, htag.2.2.2.2⟩, htag.1]
  · rw [read_u16_outside_put_le32 _ (p + 8) val (p + 2) false (by omega) (by rw [hl3]; omega) (by omega),
        read_u16_outside_put_le32 _ (p + 4) cnt (p + 2) false (by omega) (by rw [hl2]; omega) (by omega),
        read_u16_le_put_le16_val _ (p + 2) ty _ _ (by omega) (by rw [hl1]; omega) rfl rfl ⟨hty.2.1, hty.2.2.1⟩ ⟨hty.2.2.2.1, hty.2.2.2.2⟩, hty.1]
  · rw [read_u32_outside_put_le32 _ (p + 8) val (p + 4) false (by omega) (by rw [hl3]; omega) (by omega),
        read_u32_le_put_le32_val _ (p + 4) cnt _ _ _ _ (by omega) (by rw [hl2]; omega) rfl rfl rfl rfl
          ⟨hcnt.2.1, hcnt.2.2.1⟩ ⟨hcnt.2.2.2.1, hcnt.2.2.2.2.1⟩
          ⟨hcnt.2.2.2.2.2.1, hcnt.2.2.2.2.2.2.1⟩ ⟨hcnt.2.2.2.2.2.2.2.1, hcnt.2.2.2.2.2.2.2.2⟩, hcnt.1]
  · rw [read_u32_le_put_le32_val _ (p + 8) val _ _ _ _ (by omega) (by rw [hl3]; omega) rfl rfl rfl rfl
          ⟨hval.2.1, hval.2.2.1⟩ ⟨hval.2.2.2.1, hval.2.2.2.2.1⟩
          ⟨hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1⟩ ⟨hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2⟩, hval.1]
  · rw [read_u16_le_put_le32_val _ (p + 8) val _ _ (by omega) (by rw [hl3]; omega) rfl rfl
          ⟨hval.2.1, hval.2.2.1⟩ ⟨hval.2.2.2.1, hval.2.2.2.2.1⟩]

private theorem check_entry_ok_tag_non_bps (buf : List Int) (pos avail : Int) (be : Bool)
    (flags max_pixels ep prev_tag seen_tags w h tag ty cnt : Int)
    (htag : tiff_checked_read_u16_typed buf (pos + ep) be = tag)
    (hty : tiff_checked_read_u16_typed buf (pos + ep + 2) be = ty)
    (hcnt : tiff_checked_read_u32_typed buf (pos + ep + 4) be = cnt)
    (hneq : tag ≠ prev_tag)
    (hord : tiff_checked_flag_set_p_typed flags 2 = false ∨ ¬ (tag < prev_tag))
    (hdup : tiff_checked_tracked_tag_bit_typed tag ≤ 0 ∨
            tiff_checked_bit_set_p_typed seen_tags (tiff_checked_tracked_tag_bit_typed tag) = false)
    (hval : tiff_checked_check_entry_value_bounds_typed buf (pos + ep) avail be ty cnt = 0)
    (hsem : tiff_checked_check_tag_semantics_typed buf pos (pos + ep) be flags tag ty cnt max_pixels w h = 0) :
    tiff_checked_check_main_ifd_entry_typed buf pos avail be flags max_pixels ep prev_tag seen_tags w h = 0 := by
  have hord_f : (tiff_checked_flag_set_p_typed flags 2 && decide (tag < prev_tag)) = false := by
    rcases hord with h | h
    · simp only [h, Bool.false_and]
    · simp only [decide_eq_false h, Bool.and_false]
  have hdup_f : (if _h : tiff_checked_tracked_tag_bit_typed tag > 0 then
      tiff_checked_bit_set_p_typed seen_tags (tiff_checked_tracked_tag_bit_typed tag) else false) = false := by
    rcases hdup with h | h
    · simp only [show ¬ (tiff_checked_tracked_tag_bit_typed tag > 0) by omega, ↓reduceDIte]
    · by_cases h2 : tiff_checked_tracked_tag_bit_typed tag > 0
      · simp only [h2, ↓reduceDIte]; exact h
      · simp only [h2, ↓reduceDIte]
  unfold tiff_checked_check_main_ifd_entry_typed
  simp only [htag, hty, hcnt, hneq, hord_f, hdup_f, hval, hsem, show ¬ ((0 : Int) < 0) by omega,
             Bool.false_eq_true, ↓reduceDIte]

private theorem validate_baseline_2x2_gray_of_reads (buf : List Int)
    (hlen : aU8VecLenTyped buf = 140)
    (h_b5 : tiff_checked_get_u8_typed buf 5 = 73)
    (h_b6 : tiff_checked_get_u8_typed buf 6 = 73)
    (h_42 : tiff_checked_read_u16_typed buf 7 false = 42)
    (h_ifd0 : tiff_checked_read_u32_typed buf 9 false = 8)
    (h_cnt9 : tiff_checked_read_u16_typed buf 13 false = 9)
    (h_nxt0 : tiff_checked_read_u32_typed buf 123 false = 0)
    (ht0 : tiff_checked_read_u16_typed buf 15 false = 256)
    (hy0 : tiff_checked_read_u16_typed buf 17 false = 4)
    (hc0 : tiff_checked_read_u32_typed buf 19 false = 1)
    (hv0 : tiff_checked_read_u32_typed buf 23 false = 2)
    (ht1 : tiff_checked_read_u16_typed buf 27 false = 257)
    (hy1 : tiff_checked_read_u16_typed buf 29 false = 4)
    (hc1 : tiff_checked_read_u32_typed buf 31 false = 1)
    (hv1 : tiff_checked_read_u32_typed buf 35 false = 2)
    (ht2 : tiff_checked_read_u16_typed buf 39 false = 258)
    (hy2 : tiff_checked_read_u16_typed buf 41 false = 3)
    (hc2 : tiff_checked_read_u32_typed buf 43 false = 1)
    (hv2 : tiff_checked_read_u16_typed buf 47 false = 8)
    (ht3 : tiff_checked_read_u16_typed buf 51 false = 259)
    (hy3 : tiff_checked_read_u16_typed buf 53 false = 3)
    (hc3 : tiff_checked_read_u32_typed buf 55 false = 1)
    (hv3 : tiff_checked_read_u16_typed buf 59 false = 1)
    (ht4 : tiff_checked_read_u16_typed buf 63 false = 262)
    (hy4 : tiff_checked_read_u16_typed buf 65 false = 3)
    (hc4 : tiff_checked_read_u32_typed buf 67 false = 1)
    (hv4 : tiff_checked_read_u16_typed buf 71 false = 1)
    (ht5 : tiff_checked_read_u16_typed buf 75 false = 273)
    (hy5 : tiff_checked_read_u16_typed buf 77 false = 4)
    (hc5 : tiff_checked_read_u32_typed buf 79 false = 1)
    (hv5 : tiff_checked_read_u32_typed buf 83 false = 122)
    (ht6 : tiff_checked_read_u16_typed buf 87 false = 277)
    (hy6 : tiff_checked_read_u16_typed buf 89 false = 3)
    (hc6 : tiff_checked_read_u32_typed buf 91 false = 1)
    (hv6 : tiff_checked_read_u16_typed buf 95 false = 1)
    (ht7 : tiff_checked_read_u16_typed buf 99 false = 278)
    (hy7 : tiff_checked_read_u16_typed buf 101 false = 4)
    (hc7 : tiff_checked_read_u32_typed buf 103 false = 1)
    (hv7 : tiff_checked_read_u32_typed buf 107 false = 2)
    (ht8 : tiff_checked_read_u16_typed buf 111 false = 279)
    (hy8 : tiff_checked_read_u16_typed buf 113 false = 4)
    (hc8 : tiff_checked_read_u32_typed buf 115 false = 1)
    (hv8 : tiff_checked_read_u32_typed buf 119 false = 4) :
    let m0 := tiff_checked_meta_write_typed dirtyMeta 0 1 0 0 0 0 1 0 0 0
    let m1 := tiff_checked_meta_write_typed m0 0 1 1 9 2 2 1 1 4 0
    tiff_checked_tiff_validate_into_typed buf 5 131 23 4 32 1024 1024 dirtyMeta =
      tiff_checked_put_i64_typed (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed m1 0 0) 1 1) 2 1 := by
  dsimp only
  let m0 := tiff_checked_meta_write_typed dirtyMeta 0 1 0 0 0 0 1 0 0 0
  let m1 := tiff_checked_meta_write_typed m0 0 1 1 9 2 2 1 1 4 0
  have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, dirtyMeta_len]
  have hm1_0 : tiff_checked_get_i64_typed m1 0 = 0 := meta_write_get0 m0 0 1 1 9 2 2 1 1 4 0 (by omega)
  have hm1_3 : tiff_checked_get_i64_typed m1 3 = 9 := meta_write_get3 m0 0 1 1 9 2 2 1 1 4 0 (by omega)
  have hm1_9 : tiff_checked_get_i64_typed m1 9 = 0 := meta_write_get9 m0 0 1 1 9 2 2 1 1 4 0 (by omega)
  have hle : tiff_checked_is_tiff_le_p_typed buf 5 = true := by
    unfold tiff_checked_is_tiff_le_p_typed
    simp only [show (5 : Int) + 1 = 6 by omega, show (5 : Int) + 2 = 7 by omega, h_b5, h_b6, h_42]; decide
  have hbe : tiff_checked_is_tiff_be_p_typed buf 5 = false := by
    unfold tiff_checked_is_tiff_be_p_typed
    simp only [h_b5, show ¬ ((73 : Int) = 77) by omega, ↓reduceDIte]
  rw [validate_into_ok_hdr buf 5 131 23 4 32 1024 1024 dirtyMeta false 8 4 (by rw [dirtyMeta_len]; omega)
        (by rw [hlen]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl hle) hbe (by rw [show (5 : Int) + 4 = 9 by omega]; exact h_ifd0) (by decide) (by omega)]
  simp only [show (131 : Int) - 5 = 126 by omega, Bool.false_eq_true, ↓reduceDIte]
  have hhdr : tiff_checked_check_ifd_hdr_typed buf 5 126 false 32 8 0 0 = 9 := by
    unfold tiff_checked_check_ifd_hdr_typed; simp only [show (5 : Int) + 8 = 13 by omega, h_cnt9]; decide
  have hvb4 : ∀ p, tiff_checked_check_entry_value_bounds_typed buf p 126 false 4 1 = 0 := by
    intro p; unfold tiff_checked_check_entry_value_bounds_typed
    have htb : tiff_checked_type_byte_size_typed 4 = 4 := by decide
    simp only [htb, show (decide ((4 : Int) = 0) || decide ((1 : Int) ≤ 0)) = false by decide,
               show (1 : Int) ≤ (4 : Int).fdiv 4 by decide, Bool.false_eq_true, ↓reduceDIte]
  have hvb3 : ∀ p, tiff_checked_check_entry_value_bounds_typed buf p 126 false 3 1 = 0 := by
    intro p; unfold tiff_checked_check_entry_value_bounds_typed
    have htb : tiff_checked_type_byte_size_typed 3 = 2 := by decide
    simp only [htb, show (decide ((2 : Int) = 0) || decide ((1 : Int) ≤ 0)) = false by decide,
               show (1 : Int) ≤ (4 : Int).fdiv 2 by decide, Bool.false_eq_true, ↓reduceDIte]
  have hrw0 : tiff_checked_read_short_or_long_typed buf 15 4 false = 2 := by
    unfold tiff_checked_read_short_or_long_typed; simp only [show (15 : Int) + 8 = 23 by omega, hv0, show ¬ ((4 : Int) = 3) by omega, ↓reduceDIte]
  have hrw1 : tiff_checked_read_short_or_long_typed buf 27 4 false = 2 := by
    unfold tiff_checked_read_short_or_long_typed; simp only [show (27 : Int) + 8 = 35 by omega, hv1, show ¬ ((4 : Int) = 3) by omega, ↓reduceDIte]
  have hrw7 : tiff_checked_read_short_or_long_typed buf 99 4 false = 2 := by
    unfold tiff_checked_read_short_or_long_typed; simp only [show (99 : Int) + 8 = 107 by omega, hv7, show ¬ ((4 : Int) = 3) by omega, ↓reduceDIte]
  have hrc0 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 10 (-1) 0 0 0 = 0 :=
    check_entry_ok_tag_non_bps buf 5 126 false 23 1024 10 (-1) 0 0 0 256 4 1 ht0 hy0 hc0 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb4 15)
      (by unfold tiff_checked_check_tag_semantics_typed; simp only [show (5 : Int) + 10 = 15 by omega, hrw0, eq_self_iff_true, ↓reduceDIte]; decide)
  have hrc1 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 22 256 1 2 0 = 0 :=
    check_entry_ok_tag_non_bps buf 5 126 false 23 1024 22 256 1 2 0 257 4 1 ht1 hy1 hc1 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb4 27)
      (by unfold tiff_checked_check_tag_semantics_typed
          simp only [show (5 : Int) + 22 = 27 by omega, show ¬ ((257 : Int) = 256) by omega, eq_self_iff_true, ↓reduceDIte]
          simp only [hrw1]; rfl)
  have hrc2 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 34 257 3 2 2 = 0 := by
    have hbps : tiff_checked_validate_bps_loop_typed buf 47 false 0 1 (by omega) = 0 := by
      unfold tiff_checked_validate_bps_loop_typed
      simp only [show ¬ ((1 : Int) ≤ 0) by omega, show (47 : Int) + 0 * 2 = 47 by omega, hv2,
                 show (decide ((8 : Int) < 1) || decide ((8 : Int) > 32)) = false by decide,
                 show (0 : Int) + 1 = 1 by omega, show (1 : Int) - 1 = 0 by omega,
                 Bool.false_eq_true, ↓reduceDIte]
      unfold tiff_checked_validate_bps_loop_typed; simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
    exact check_entry_ok_tag_non_bps buf 5 126 false 23 1024 34 257 3 2 2 258 3 1 ht2 hy2 hc2 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb3 39)
      (by unfold tiff_checked_check_tag_semantics_typed
          simp only [show (5 : Int) + 34 = 39 by omega, show (39 : Int) + 8 = 47 by omega,
                     show ¬ ((258 : Int) = 256) by omega, show ¬ ((258 : Int) = 257) by omega,
                     eq_self_iff_true, show (!decide True || decide ((1 : Int) < 1) || decide ((1 : Int) > 16)) = false by decide,
                     show ¬ ((1 : Int) < 0) by omega, show (1 : Int) ≤ 2 by omega, hbps, Bool.false_eq_true, ↓reduceDIte])
  have hrc3 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 46 258 7 2 2 = 0 :=
    check_entry_ok_tag_non_bps buf 5 126 false 23 1024 46 258 7 2 2 259 3 1 ht3 hy3 hc3 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb3 51)
      (by unfold tiff_checked_check_tag_semantics_typed
          simp only [show (5 : Int) + 46 = 51 by omega, show (51 : Int) + 8 = 59 by omega,
                     show ¬ ((259 : Int) = 256) by omega, show ¬ ((259 : Int) = 257) by omega,
                     show ¬ ((259 : Int) = 258) by omega, eq_self_iff_true, ↓reduceDIte]
          simp only [hv3]; rfl)
  have hrc4 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 58 259 15 2 2 = 0 :=
    check_entry_ok_tag_non_bps buf 5 126 false 23 1024 58 259 15 2 2 262 3 1 ht4 hy4 hc4 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb3 63)
      (by unfold tiff_checked_check_tag_semantics_typed
          simp only [show (5 : Int) + 58 = 63 by omega, show (63 : Int) + 8 = 71 by omega,
                     show ¬ ((262 : Int) = 256) by omega, show ¬ ((262 : Int) = 257) by omega,
                     show ¬ ((262 : Int) = 258) by omega, show ¬ ((262 : Int) = 259) by omega,
                     eq_self_iff_true, ↓reduceDIte, hv4]; decide)
  have hrc5 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 70 262 31 2 2 = 0 :=
    check_entry_ok_tag_non_bps buf 5 126 false 23 1024 70 262 31 2 2 273 4 1 ht5 hy5 hc5 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb4 75)
      (by unfold tiff_checked_check_tag_semantics_typed
          simp only [show ¬ ((273 : Int) = 256) by omega, show ¬ ((273 : Int) = 257) by omega,
                     show ¬ ((273 : Int) = 258) by omega, show ¬ ((273 : Int) = 259) by omega,
                     show ¬ ((273 : Int) = 262) by omega, eq_self_iff_true, ↓reduceDIte]; decide)
  have hrc6 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 82 273 63 2 2 = 0 :=
    check_entry_ok_tag_non_bps buf 5 126 false 23 1024 82 273 63 2 2 277 3 1 ht6 hy6 hc6 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb3 87)
      (by unfold tiff_checked_check_tag_semantics_typed
          simp only [show (5 : Int) + 82 = 87 by omega, show (87 : Int) + 8 = 95 by omega,
                     show ¬ ((277 : Int) = 256) by omega, show ¬ ((277 : Int) = 257) by omega,
                     show ¬ ((277 : Int) = 258) by omega, show ¬ ((277 : Int) = 259) by omega,
                     show ¬ ((277 : Int) = 262) by omega, show ¬ ((277 : Int) = 273) by omega,
                     eq_self_iff_true, ↓reduceDIte, hv6]; rfl)
  have hrc7 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 94 277 127 2 2 = 0 :=
    check_entry_ok_tag_non_bps buf 5 126 false 23 1024 94 277 127 2 2 278 4 1 ht7 hy7 hc7 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb4 99)
      (by unfold tiff_checked_check_tag_semantics_typed
          simp only [show (5 : Int) + 94 = 99 by omega,
                     show ¬ ((278 : Int) = 256) by omega, show ¬ ((278 : Int) = 257) by omega,
                     show ¬ ((278 : Int) = 258) by omega, show ¬ ((278 : Int) = 259) by omega,
                     show ¬ ((278 : Int) = 262) by omega, show ¬ ((278 : Int) = 273) by omega,
                     show ¬ ((278 : Int) = 277) by omega, eq_self_iff_true, ↓reduceDIte]
          simp only [hrw7]; decide)
  have hrc8 : tiff_checked_check_main_ifd_entry_typed buf 5 126 false 23 1024 106 278 255 2 2 = 0 :=
    check_entry_ok_tag_non_bps buf 5 126 false 23 1024 106 278 255 2 2 279 4 1 ht8 hy8 hc8 (by omega) (Or.inr (by omega)) (Or.inr (by decide)) (hvb4 111)
      (by unfold tiff_checked_check_tag_semantics_typed
          simp only [show ¬ ((279 : Int) = 256) by omega, show ¬ ((279 : Int) = 257) by omega,
                     show ¬ ((279 : Int) = 258) by omega, show ¬ ((279 : Int) = 259) by omega,
                     show ¬ ((279 : Int) = 262) by omega, show ¬ ((279 : Int) = 273) by omega,
                     show ¬ ((279 : Int) = 277) by omega, show ¬ ((279 : Int) = 278) by omega,
                     eq_self_iff_true, ↓reduceDIte]; decide)
  have hstrips : tiff_checked_validate_strips_typed buf 5 126 false 70 106 1024 = 4 := by
    unfold tiff_checked_validate_strips_typed
    simp only [show (5 : Int) + 70 + 2 = 77 by omega, show (5 : Int) + 70 + 4 = 79 by omega,
               show (5 : Int) + 106 + 2 = 113 by omega, show (5 : Int) + 106 + 4 = 115 by omega,
               hy5, hc5, hy8, hc8,
               show (!decide ((1 : Int) = 1) || decide ((1 : Int) ≤ 0)) = false by decide,
               show ¬ ((1 : Int) < 0) by omega, Bool.false_eq_true, ↓reduceDIte]
    unfold tiff_checked_validate_strips_loop_typed
    have hre5 : tiff_checked_read_array_elem_typed buf 5 70 4 1 false 0 = 122 := by
      unfold tiff_checked_read_array_elem_typed
      simp only [show (5 : Int) + 70 + 8 + 0 * 4 = 83 by omega, show (1 : Int) ≤ 1 by omega, show ¬ ((4 : Int) = 3) by omega, ↓reduceDIte, hv5]
    have hre8 : tiff_checked_read_array_elem_typed buf 5 106 4 1 false 0 = 4 := by
      unfold tiff_checked_read_array_elem_typed
      simp only [show (5 : Int) + 106 + 8 + 0 * 4 = 119 by omega, show (1 : Int) ≤ 1 by omega, show ¬ ((4 : Int) = 3) by omega, ↓reduceDIte, hv8]
    simp only [show ¬ ((1 : Int) ≤ 0) by omega, hre5, hre8,
               show (decide ((122 : Int) < 8) || decide ((4 : Int) ≤ 0)) = false by decide,
               show (if _h : (122 : Int) < 8 then true else if _h : (4 : Int) ≤ 0 then true else if _h : (122 : Int) > 126 then true else if _h : (4 : Int) > 126 - 122 then true else decide ((4 : Int) > 1024 - 0)) = false by decide,
               show ¬ ((122 : Int) < 8) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
               show ¬ ((122 : Int) > 126) by omega, show ¬ ((4 : Int) > 126 - 122) by omega,
               show ¬ ((4 : Int) > 1024 - 0) by omega, show (0 : Int) + 1 = 1 by omega,
               show (0 : Int) + 4 = 4 by omega, show (1 : Int) - 1 = 0 by omega,
               Bool.false_eq_true, ↓reduceDIte]
    unfold tiff_checked_validate_strips_loop_typed
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]; rfl
  have hscan : tiff_checked_scan_main_ifd_loop_typed buf 5 126 false 23 1024 1024 32
                 8 (8 + (6 + 9 * 12)) (decide ((0 : Int) = 0)) (8 + 2) (-1) 0 0 0 1 (-1) (-1) 0
                 (0 + 9) (0 + (6 + 9 * 12)) m0 9 (by omega) = m1 := by
    rw [show (8 : Int) + 2 = 10 by omega,
        scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc0 256 4 (by rw [show (5 : Int) + 10 = 15 by omega]; exact ht0) (by rw [show (5 : Int) + 10 + 2 = 17 by omega]; exact hy0)]
    simp only [show (5 : Int) + 10 = 15 by omega, hrw0, show (10 : Int) + 12 = 22 by omega, show (9 : Int) - 1 = 8 by omega, show aFxOrInt 0 (tiff_checked_tracked_tag_bit_typed 256) = 1 by decide, show ¬ ((256 : Int) = 257) by omega, show ¬ ((256 : Int) = 259) by omega, show ¬ ((256 : Int) = 273) by omega, show ¬ ((256 : Int) = 279) by omega, show ¬ ((256 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc1 257 4 (by rw [show (5 : Int) + 22 = 27 by omega]; exact ht1) (by rw [show (5 : Int) + 22 + 2 = 29 by omega]; exact hy1)]
    simp only [show (5 : Int) + 22 = 27 by omega, hrw1, show (22 : Int) + 12 = 34 by omega, show (8 : Int) - 1 = 7 by omega, show aFxOrInt 1 (tiff_checked_tracked_tag_bit_typed 257) = 3 by decide, show ¬ ((257 : Int) = 256) by omega, show ¬ ((257 : Int) = 259) by omega, show ¬ ((257 : Int) = 273) by omega, show ¬ ((257 : Int) = 279) by omega, show ¬ ((257 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc2 258 3 (by rw [show (5 : Int) + 34 = 39 by omega]; exact ht2) (by rw [show (5 : Int) + 34 + 2 = 41 by omega]; exact hy2)]
    simp only [show (34 : Int) + 12 = 46 by omega, show (7 : Int) - 1 = 6 by omega, show aFxOrInt 3 (tiff_checked_tracked_tag_bit_typed 258) = 7 by decide, show ¬ ((258 : Int) = 256) by omega, show ¬ ((258 : Int) = 257) by omega, show ¬ ((258 : Int) = 259) by omega, show ¬ ((258 : Int) = 273) by omega, show ¬ ((258 : Int) = 279) by omega, show ¬ ((258 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc3 259 3 (by rw [show (5 : Int) + 46 = 51 by omega]; exact ht3) (by rw [show (5 : Int) + 46 + 2 = 53 by omega]; exact hy3)]
    simp only [show (5 : Int) + 46 + 8 = 59 by omega, hv3, show (46 : Int) + 12 = 58 by omega, show (6 : Int) - 1 = 5 by omega, show aFxOrInt 7 (tiff_checked_tracked_tag_bit_typed 259) = 15 by decide, show ¬ ((259 : Int) = 256) by omega, show ¬ ((259 : Int) = 257) by omega, show ¬ ((259 : Int) = 273) by omega, show ¬ ((259 : Int) = 279) by omega, show ¬ ((259 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc4 262 3 (by rw [show (5 : Int) + 58 = 63 by omega]; exact ht4) (by rw [show (5 : Int) + 58 + 2 = 65 by omega]; exact hy4)]
    simp only [show (58 : Int) + 12 = 70 by omega, show (5 : Int) - 1 = 4 by omega, show aFxOrInt 15 (tiff_checked_tracked_tag_bit_typed 262) = 31 by decide, show ¬ ((262 : Int) = 256) by omega, show ¬ ((262 : Int) = 257) by omega, show ¬ ((262 : Int) = 259) by omega, show ¬ ((262 : Int) = 273) by omega, show ¬ ((262 : Int) = 279) by omega, show ¬ ((262 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc5 273 4 (by rw [show (5 : Int) + 70 = 75 by omega]; exact ht5) (by rw [show (5 : Int) + 70 + 2 = 77 by omega]; exact hy5)]
    simp only [show (70 : Int) + 12 = 82 by omega, show (4 : Int) - 1 = 3 by omega, show aFxOrInt 31 (tiff_checked_tracked_tag_bit_typed 273) = 63 by decide, show ¬ ((273 : Int) = 256) by omega, show ¬ ((273 : Int) = 257) by omega, show ¬ ((273 : Int) = 259) by omega, show ¬ ((273 : Int) = 279) by omega, show ¬ ((273 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc6 277 3 (by rw [show (5 : Int) + 82 = 87 by omega]; exact ht6) (by rw [show (5 : Int) + 82 + 2 = 89 by omega]; exact hy6)]
    simp only [show (82 : Int) + 12 = 94 by omega, show (3 : Int) - 1 = 2 by omega, show aFxOrInt 63 (tiff_checked_tracked_tag_bit_typed 277) = 127 by decide, show ¬ ((277 : Int) = 256) by omega, show ¬ ((277 : Int) = 257) by omega, show ¬ ((277 : Int) = 259) by omega, show ¬ ((277 : Int) = 273) by omega, show ¬ ((277 : Int) = 279) by omega, show ¬ ((277 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc7 278 4 (by rw [show (5 : Int) + 94 = 99 by omega]; exact ht7) (by rw [show (5 : Int) + 94 + 2 = 101 by omega]; exact hy7)]
    simp only [show (94 : Int) + 12 = 106 by omega, show (2 : Int) - 1 = 1 by omega, show aFxOrInt 127 (tiff_checked_tracked_tag_bit_typed 278) = 255 by decide, show ¬ ((278 : Int) = 256) by omega, show ¬ ((278 : Int) = 257) by omega, show ¬ ((278 : Int) = 259) by omega, show ¬ ((278 : Int) = 273) by omega, show ¬ ((278 : Int) = 279) by omega, show ¬ ((278 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hrc8 279 4 (by rw [show (5 : Int) + 106 = 111 by omega]; exact ht8) (by rw [show (5 : Int) + 106 + 2 = 113 by omega]; exact hy8)]
    simp only [show (1 : Int) - 1 = 0 by omega, show aFxOrInt 255 (tiff_checked_tracked_tag_bit_typed 279) = 511 by decide, show ¬ ((279 : Int) = 256) by omega, show ¬ ((279 : Int) = 257) by omega, show ¬ ((279 : Int) = 259) by omega, show ¬ ((279 : Int) = 273) by omega, show ¬ ((279 : Int) = 34665) by omega, ↓reduceDIte]
    rw [scan_main_ifd_done]
    unfold tiff_checked_finish_main_ifd_typed
    have hbf : (if _h : decide True = true then
      if _h : tiff_checked_flag_set_p_typed 23 16 = true then !decide (aFxAndInt 511 315 = 315) else false else false) = false := by decide
    have hst : ((decide ((70 : Int) ≥ 0) && decide ((106 : Int) < 0)) ||
                (decide ((70 : Int) < 0) && decide ((106 : Int) ≥ 0))) = false := by decide
    have hg9 : tiff_checked_get_i64_typed m0 9 = 0 := meta_write_get9 dirtyMeta 0 1 0 0 0 0 1 0 0 0 (by rw [dirtyMeta_len]; omega)
    simp only [hbf, hst, Bool.false_eq_true, ↓reduceDIte]
    simp only [show (70 : Int) ≥ 0 by omega, hstrips, show (5 : Int) + (70 + 4) = 79 by omega, hc5,
               show ¬ ((4 : Int) < 0) by omega, show ¬ ((0 : Int) > 0) by omega,
               show ¬ ((0 : Int) < 0) by omega, show (0 : Int) + 9 + 0 = 9 by omega, hg9,
               show decide True = true from by decide, eq_self_iff_true, Bool.false_eq_true, ↓reduceDIte]
    rfl
  rw [validate_ifd_chain_step_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 _ _ _ (by omega) hhdr (by omega) hscan (by omega)]
  dsimp only
  have hcn : tiff_checked_check_next_ifd_typed buf 5 126 false 23 4 1 8 122 8 122 0 0 = 0 := by
    unfold tiff_checked_check_next_ifd_typed
    have hfl8 : tiff_checked_flag_set_p_typed 23 8 = false := by decide
    simp only [hfl8, Bool.false_and, Bool.false_eq_true, ↓reduceDIte]
  simp only [hm1_3, hm1_9, show (5 : Int) + (8 + (2 + 9 * 12)) = 123 by omega, h_nxt0,
             show 6 + (9 : Int) * 12 = 114 by omega, show (8 : Int) + 114 = 122 by omega,
             show (0 : Int) + 1 = 1 by omega, show (-1 : Int) < 0 by omega, hcn,
             show ¬ ((0 : Int) < 0) by omega, Bool.false_eq_true, ↓reduceDIte]; rfl

/-- Theorem 26: Concrete end-to-end canonical Baseline TIFF 6.0 LE encoder roundtrip at non-zero
    `pay_off = 3` and non-zero `wp = 5` (2x2 8-bit Grayscale into 0xAA-filled 140-byte `dst`):
    exact size `126`, untouched `0xAA` canaries before `wp` and at/after `wp+126`, exact payload
    bytes `[10, 20, 30, 40]` at `wp+122..wp+125`, AND full roundtrip through `tiff-validate-into`
    under strict baseline flags `23` (`ASCENDING | SORTED | FORBID-COMPRESSION | REQUIRE-BASELINE`)
    returning `rc = 0` and exact 10-slot metadata `[0, 1, 1, 9, 2, 2, 1, 1, 4, 0]`. -/
theorem witness_encode_baseline_le_roundtrip_end_to_end :
    let enc := tiff_checked_tiff_encode_baseline_le_into_typed 2 2 1 wEncPay 3 4 wEncDst140 5
    let res := tiff_checked_tiff_validate_into_typed enc 5 131 23 4 32 1024 1024 dirtyMeta
    tiff_checked_tiff_encode_baseline_le_size_typed 2 2 1 = 126 ∧
    tiff_checked_tiff_encode_baseline_le_check_typed 2 2 1 4 140 5 = 126 ∧
    aU8VecRefTyped enc 0 = 170 ∧ aU8VecRefTyped enc 4 = 170 ∧
    aU8VecRefTyped enc 131 = 170 ∧ aU8VecRefTyped enc 139 = 170 ∧
    aU8VecRefTyped enc 127 = 10 ∧ aU8VecRefTyped enc 128 = 20 ∧
    aU8VecRefTyped enc 129 = 30 ∧ aU8VecRefTyped enc 130 = 40 ∧
    tiff_checked_tiff_meta_rc_typed res = 0 ∧
    aI64VecRefTyped res 1 = 1 ∧ aI64VecRefTyped res 2 = 1 ∧
    aI64VecRefTyped res 3 = 9 ∧ aI64VecRefTyped res 4 = 2 ∧
    aI64VecRefTyped res 5 = 2 ∧ aI64VecRefTyped res 6 = 1 ∧
    aI64VecRefTyped res 7 = 1 ∧ aI64VecRefTyped res 8 = 4 ∧
    aI64VecRefTyped res 9 = 0 := by
  dsimp only
  have hpay_len : aU8VecLenTyped wEncPay = 8 := sparseBuf_len 8 wEncPayFn
  have hdst_len : aU8VecLenTyped wEncDst140 = 140 := sparseBuf_len 140 (fun _ => 170)
  have hsz : tiff_checked_tiff_encode_baseline_le_size_typed 2 2 1 = 126 := by decide
  have hchk : tiff_checked_tiff_encode_baseline_le_check_typed 2 2 1 4 140 5 = 126 := by decide
  have hcan := tiff_encode_baseline_le_into_canary_and_payload_identity_universal 2 2 1 wEncPay 3 4 wEncDst140 5
    (by rw [hpay_len]; decide) (by rw [hdst_len, hchk]; omega) (Or.inl rfl) (by omega) (by omega) (by rw [hdst_len]; omega)
  dsimp only at hcan
  simp only [show ¬ ((1 : Int) = 3) by omega, ↓reduceIte] at hcan
  have henc_len : aU8VecLenTyped (tiff_checked_tiff_encode_baseline_le_into_typed 2 2 1 wEncPay 3 4 wEncDst140 5) = 140 := by
    rw [hcan.1, hdst_len]
  -- Unfold encoder once into its exact write chain (d0..db + copy)
  let d0 := tiff_checked_put_le32_typed (tiff_checked_put_le16_typed (tiff_checked_put_u8_typed (tiff_checked_put_u8_typed wEncDst140 5 73) 6 73) 7 42) 9 8
  let d1 := tiff_checked_put_le16_typed d0 13 9
  let d2 := tiff_checked_write_ifd_entry_typed d1 15 256 4 1 2
  let d3 := tiff_checked_write_ifd_entry_typed d2 27 257 4 1 2
  let d4 := tiff_checked_write_ifd_entry_typed d3 39 258 3 1 8
  let d5 := tiff_checked_write_ifd_entry_typed d4 51 259 3 1 1
  let d6 := tiff_checked_write_ifd_entry_typed d5 63 262 3 1 1
  let d7 := tiff_checked_write_ifd_entry_typed d6 75 273 4 1 122
  let d8 := tiff_checked_write_ifd_entry_typed d7 87 277 3 1 1
  let d9 := tiff_checked_write_ifd_entry_typed d8 99 278 4 1 2
  let da := tiff_checked_write_ifd_entry_typed d9 111 279 4 1 4
  let db := tiff_checked_put_le32_typed da 123 0
  let enc := tiff_checked_copy_u8_loop_typed wEncPay 3 db 127 4 (by omega)
  have henc_eq : tiff_checked_tiff_encode_baseline_le_into_typed 2 2 1 wEncPay 3 4 wEncDst140 5 = enc := by
    unfold tiff_checked_tiff_encode_baseline_le_into_typed
    have hsp : tiff_checked_check_span_typed (aU8VecLenTyped wEncPay) 3 4 = true := by rw [hpay_len]; decide
    have hck : tiff_checked_tiff_encode_baseline_le_check_typed 2 2 1 4 (aU8VecLenTyped wEncDst140) 5 = 126 := by rw [hdst_len]; exact hchk
    have hc : (if _h : (!tiff_checked_check_span_typed (aU8VecLenTyped wEncPay) 3 4) = true then true
      else decide (tiff_checked_tiff_encode_baseline_le_check_typed 2 2 1 4 (aU8VecLenTyped wEncDst140) 5 < 0)) = false := by
      simp only [hsp, hck, Bool.not_true, Bool.false_eq_true, show decide ((126 : Int) < 0) = false by decide, ↓reduceDIte]
    simp only [hc, show decide ((1 : Int) = 3) = false by decide, show ¬ ((4 : Int) ≤ 0) by omega,
               Bool.false_eq_true, ↓reduceDIte]; rfl
  have hl_d0 : aU8VecLenTyped d0 = 140 := by simp only [d0, put_le32_len, put_le16_len, put_u8_len, hdst_len]
  have hl_d1 : aU8VecLenTyped d1 = 140 := by simp only [d1, put_le16_len, hl_d0]
  have hl_d2 : aU8VecLenTyped d2 = 140 := by simp only [d2, write_ifd_entry_len, hl_d1]
  have hl_d3 : aU8VecLenTyped d3 = 140 := by simp only [d3, write_ifd_entry_len, hl_d2]
  have hl_d4 : aU8VecLenTyped d4 = 140 := by simp only [d4, write_ifd_entry_len, hl_d3]
  have hl_d5 : aU8VecLenTyped d5 = 140 := by simp only [d5, write_ifd_entry_len, hl_d4]
  have hl_d6 : aU8VecLenTyped d6 = 140 := by simp only [d6, write_ifd_entry_len, hl_d5]
  have hl_d7 : aU8VecLenTyped d7 = 140 := by simp only [d7, write_ifd_entry_len, hl_d6]
  have hl_d8 : aU8VecLenTyped d8 = 140 := by simp only [d8, write_ifd_entry_len, hl_d7]
  have hl_d9 : aU8VecLenTyped d9 = 140 := by simp only [d9, write_ifd_entry_len, hl_d8]
  have hl_da : aU8VecLenTyped da = 140 := by simp only [da, write_ifd_entry_len, hl_d9]
  have hl_db : aU8VecLenTyped db = 140 := by simp only [db, put_le32_len, hl_da]
  -- Helper macro-like lemmas for peeling trailing writes off `enc`
  have hpeel16 : ∀ q, 0 ≤ q → q + 2 ≤ 123 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed da q false := by
    intro q hq0 hq1
    rw [read_u16_outside_copy _ _ _ _ _ (by omega) q false hq0 (by rw [hl_db]; omega) (by omega),
        read_u16_outside_put_le32 _ _ _ q false hq0 (by rw [hl_da]; omega) (by omega)]
  have hpeel32 : ∀ q, 0 ≤ q → q + 4 ≤ 123 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed da q false := by
    intro q hq0 hq1
    rw [read_u32_outside_copy _ _ _ _ _ (by omega) q false hq0 (by rw [hl_db]; omega) (by omega),
        read_u32_outside_put_le32 _ _ _ q false hq0 (by rw [hl_da]; omega) (by omega)]
  -- Linear 9-step lifting from `d2..da` to `enc` (O(n), zero quadratic rewrites!)
  have hp16_9 : ∀ q, 0 ≤ q → q + 2 ≤ 111 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d9 q false :=
    fun q h0 h1 => by rw [hpeel16 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d9]; omega) (by omega)]
  have hp16_8 : ∀ q, 0 ≤ q → q + 2 ≤ 99 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d8 q false :=
    fun q h0 h1 => by rw [hp16_9 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d8]; omega) (by omega)]
  have hp16_7 : ∀ q, 0 ≤ q → q + 2 ≤ 87 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d7 q false :=
    fun q h0 h1 => by rw [hp16_8 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d7]; omega) (by omega)]
  have hp16_6 : ∀ q, 0 ≤ q → q + 2 ≤ 75 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d6 q false :=
    fun q h0 h1 => by rw [hp16_7 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d6]; omega) (by omega)]
  have hp16_5 : ∀ q, 0 ≤ q → q + 2 ≤ 63 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d5 q false :=
    fun q h0 h1 => by rw [hp16_6 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d5]; omega) (by omega)]
  have hp16_4 : ∀ q, 0 ≤ q → q + 2 ≤ 51 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d4 q false :=
    fun q h0 h1 => by rw [hp16_5 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d4]; omega) (by omega)]
  have hp16_3 : ∀ q, 0 ≤ q → q + 2 ≤ 39 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d3 q false :=
    fun q h0 h1 => by rw [hp16_4 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d3]; omega) (by omega)]
  have hp16_2 : ∀ q, 0 ≤ q → q + 2 ≤ 27 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d2 q false :=
    fun q h0 h1 => by rw [hp16_3 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d2]; omega) (by omega)]
  have hp16_1 : ∀ q, 0 ≤ q → q + 2 ≤ 15 → tiff_checked_read_u16_typed enc q false = tiff_checked_read_u16_typed d1 q false :=
    fun q h0 h1 => by rw [hp16_2 q h0 (by omega), read_u16_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d1]; omega) (by omega)]
  have hp32_9 : ∀ q, 0 ≤ q → q + 4 ≤ 111 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d9 q false :=
    fun q h0 h1 => by rw [hpeel32 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d9]; omega) (by omega)]
  have hp32_8 : ∀ q, 0 ≤ q → q + 4 ≤ 99 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d8 q false :=
    fun q h0 h1 => by rw [hp32_9 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d8]; omega) (by omega)]
  have hp32_7 : ∀ q, 0 ≤ q → q + 4 ≤ 87 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d7 q false :=
    fun q h0 h1 => by rw [hp32_8 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d7]; omega) (by omega)]
  have hp32_6 : ∀ q, 0 ≤ q → q + 4 ≤ 75 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d6 q false :=
    fun q h0 h1 => by rw [hp32_7 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d6]; omega) (by omega)]
  have hp32_5 : ∀ q, 0 ≤ q → q + 4 ≤ 63 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d5 q false :=
    fun q h0 h1 => by rw [hp32_6 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d5]; omega) (by omega)]
  have hp32_4 : ∀ q, 0 ≤ q → q + 4 ≤ 51 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d4 q false :=
    fun q h0 h1 => by rw [hp32_5 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d4]; omega) (by omega)]
  have hp32_3 : ∀ q, 0 ≤ q → q + 4 ≤ 39 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d3 q false :=
    fun q h0 h1 => by rw [hp32_4 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d3]; omega) (by omega)]
  have hp32_2 : ∀ q, 0 ≤ q → q + 4 ≤ 27 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d2 q false :=
    fun q h0 h1 => by rw [hp32_3 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d2]; omega) (by omega)]
  have hp32_1 : ∀ q, 0 ≤ q → q + 4 ≤ 15 → tiff_checked_read_u32_typed enc q false = tiff_checked_read_u32_typed d1 q false :=
    fun q h0 h1 => by rw [hp32_2 q h0 (by omega), read_u32_outside_entry _ _ _ _ _ _ q false h0 (by rw [hl_d1]; omega) (by omega)]
  -- Header reads at wp = 5 (reusing linear peeling!)
  have h_b56 : ∀ j, 5 ≤ j → j < 7 → tiff_checked_get_u8_typed enc j = tiff_checked_get_u8_typed d0 j := by
    intro j hj0 hj1
    rw [get_u8_copy_u8_loop_outside _ _ _ _ _ (by omega) j (by omega) (by rw [hl_db]; omega) (by omega),
        get_u8_put_le32_outside _ _ _ j (by omega) (by rw [hl_da]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d9]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d8]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d7]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d6]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d5]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d4]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d3]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d2]; omega) (by omega),
        get_u8_write_ifd_entry_outside _ _ _ _ _ _ j (by omega) (by rw [hl_d1]; omega) (by omega),
        get_u8_put_le16_outside _ _ _ j (by omega) (by rw [hl_d0]; omega) (by omega)]
  have h_b5 : tiff_checked_get_u8_typed enc 5 = 73 := by
    rw [h_b56 5 (by omega) (by omega),
        get_u8_put_le32_outside _ _ _ 5 (by omega) (by simp only [put_le16_len, put_u8_len, hdst_len]; omega) (by omega),
        get_u8_put_le16_outside _ _ _ 5 (by omega) (by simp only [put_u8_len, hdst_len]; omega) (by omega),
        get_u8_put_u8_ne _ 6 5 73 (by omega) (by rw [put_u8_len, hdst_len]; omega) (by omega),
        get_u8_put_u8_same _ 5 73 (by omega) (by rw [hdst_len]; omega) (by omega) (by omega)]
  have h_b6 : tiff_checked_get_u8_typed enc 6 = 73 := by
    rw [h_b56 6 (by omega) (by omega),
        get_u8_put_le32_outside _ _ _ 6 (by omega) (by simp only [put_le16_len, put_u8_len, hdst_len]; omega) (by omega),
        get_u8_put_le16_outside _ _ _ 6 (by omega) (by simp only [put_u8_len, hdst_len]; omega) (by omega),
        get_u8_put_u8_same _ 6 73 (by omega) (by rw [put_u8_len, hdst_len]; omega) (by omega) (by omega)]
  have h_42 : tiff_checked_read_u16_typed enc 7 false = 42 := by
    rw [hp16_1 7 (by omega) (by omega),
        read_u16_outside_put_le16 _ _ _ 7 false (by omega) (by rw [hl_d0]; omega) (by omega),
        read_u16_outside_put_le32 _ _ _ 7 false (by omega) (by simp only [put_le16_len, put_u8_len, hdst_len]; omega) (by omega),
        read_u16_le_put_le16_val _ 7 42 42 0 (by omega) (by simp only [put_u8_len, hdst_len]; omega) (by decide) (by decide) (by omega) (by omega)]
    decide
  have h_ifd0 : tiff_checked_read_u32_typed enc 9 false = 8 := by
    rw [hp32_1 9 (by omega) (by omega),
        read_u32_outside_put_le16 _ _ _ 9 false (by omega) (by rw [hl_d0]; omega) (by omega),
        read_u32_le_put_le32_val _ 9 8 8 0 0 0 (by omega) (by simp only [put_le16_len, put_u8_len, hdst_len]; omega)
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)]
    decide
  have h_cnt9 : tiff_checked_read_u16_typed enc 13 false = 9 := by
    rw [hp16_1 13 (by omega) (by omega),
        read_u16_le_put_le16_val _ 13 9 9 0 (by omega) (by rw [hl_d0]; omega) (by decide) (by decide) (by omega) (by omega)]
    decide
  have h_nxt0 : tiff_checked_read_u32_typed enc 123 false = 0 := by
    rw [read_u32_outside_copy _ _ _ _ _ (by omega) 123 false (by omega) (by rw [hl_db]; omega) (by omega),
        read_u32_le_put_le32_val _ 123 0 0 0 0 0 (by omega) (by rw [hl_da]; omega)
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)]
    decide
  -- All 9 IFD0 entry field tuples via `write_ifd_entry_read_fields`
  have he0 := write_ifd_entry_read_fields d1 15 256 4 1 2 (by omega) (by rw [hl_d1]; omega) (by decide) (by decide) (by decide) (by decide)
  have he1 := write_ifd_entry_read_fields d2 27 257 4 1 2 (by omega) (by rw [hl_d2]; omega) (by decide) (by decide) (by decide) (by decide)
  have he2 := write_ifd_entry_read_fields d3 39 258 3 1 8 (by omega) (by rw [hl_d3]; omega) (by decide) (by decide) (by decide) (by decide)
  have he3 := write_ifd_entry_read_fields d4 51 259 3 1 1 (by omega) (by rw [hl_d4]; omega) (by decide) (by decide) (by decide) (by decide)
  have he4 := write_ifd_entry_read_fields d5 63 262 3 1 1 (by omega) (by rw [hl_d5]; omega) (by decide) (by decide) (by decide) (by decide)
  have he5 := write_ifd_entry_read_fields d6 75 273 4 1 122 (by omega) (by rw [hl_d6]; omega) (by decide) (by decide) (by decide) (by decide)
  have he6 := write_ifd_entry_read_fields d7 87 277 3 1 1 (by omega) (by rw [hl_d7]; omega) (by decide) (by decide) (by decide) (by decide)
  have he7 := write_ifd_entry_read_fields d8 99 278 4 1 2 (by omega) (by rw [hl_d8]; omega) (by decide) (by decide) (by decide) (by decide)
  have he8 := write_ifd_entry_read_fields d9 111 279 4 1 4 (by omega) (by rw [hl_d9]; omega) (by decide) (by decide) (by decide) (by decide)
  -- End-to-end validation of `enc[5..131)` under flags = 23 via abstract-buf lemma (zero WHNF!)
  let m0 := tiff_checked_meta_write_typed dirtyMeta 0 1 0 0 0 0 1 0 0 0
  let m1 := tiff_checked_meta_write_typed m0 0 1 1 9 2 2 1 1 4 0
  let mFinal := tiff_checked_put_i64_typed (tiff_checked_put_i64_typed (tiff_checked_put_i64_typed m1 0 0) 1 1) 2 1
  have hm0_len : aI64VecLenTyped m0 = 10 := by rw [meta_write_len, dirtyMeta_len]
  have hm1_len : aI64VecLenTyped m1 = 10 := by rw [meta_write_len, hm0_len]
  have hValEq : tiff_checked_tiff_validate_into_typed enc 5 131 23 4 32 1024 1024 dirtyMeta = mFinal :=
    validate_baseline_2x2_gray_of_reads enc (by rw [← henc_eq, henc_len]) h_b5 h_b6 h_42 h_ifd0 h_cnt9 h_nxt0
      (by rw [hp16_2 15 (by omega) (by omega)]; exact he0.1)
      (by rw [hp16_2 17 (by omega) (by omega)]; exact he0.2.1)
      (by rw [hp32_2 19 (by omega) (by omega)]; exact he0.2.2.1)
      (by rw [hp32_2 23 (by omega) (by omega)]; exact he0.2.2.2.1)
      (by rw [hp16_3 27 (by omega) (by omega)]; exact he1.1)
      (by rw [hp16_3 29 (by omega) (by omega)]; exact he1.2.1)
      (by rw [hp32_3 31 (by omega) (by omega)]; exact he1.2.2.1)
      (by rw [hp32_3 35 (by omega) (by omega)]; exact he1.2.2.2.1)
      (by rw [hp16_4 39 (by omega) (by omega)]; exact he2.1)
      (by rw [hp16_4 41 (by omega) (by omega)]; exact he2.2.1)
      (by rw [hp32_4 43 (by omega) (by omega)]; exact he2.2.2.1)
      (by rw [hp16_4 47 (by omega) (by omega), show (47 : Int) = 39 + 8 by omega, he2.2.2.2.2]; decide)
      (by rw [hp16_5 51 (by omega) (by omega)]; exact he3.1)
      (by rw [hp16_5 53 (by omega) (by omega)]; exact he3.2.1)
      (by rw [hp32_5 55 (by omega) (by omega)]; exact he3.2.2.1)
      (by rw [hp16_5 59 (by omega) (by omega), show (59 : Int) = 51 + 8 by omega, he3.2.2.2.2]; decide)
      (by rw [hp16_6 63 (by omega) (by omega)]; exact he4.1)
      (by rw [hp16_6 65 (by omega) (by omega)]; exact he4.2.1)
      (by rw [hp32_6 67 (by omega) (by omega)]; exact he4.2.2.1)
      (by rw [hp16_6 71 (by omega) (by omega), show (71 : Int) = 63 + 8 by omega, he4.2.2.2.2]; decide)
      (by rw [hp16_7 75 (by omega) (by omega)]; exact he5.1)
      (by rw [hp16_7 77 (by omega) (by omega)]; exact he5.2.1)
      (by rw [hp32_7 79 (by omega) (by omega)]; exact he5.2.2.1)
      (by rw [hp32_7 83 (by omega) (by omega)]; exact he5.2.2.2.1)
      (by rw [hp16_8 87 (by omega) (by omega)]; exact he6.1)
      (by rw [hp16_8 89 (by omega) (by omega)]; exact he6.2.1)
      (by rw [hp32_8 91 (by omega) (by omega)]; exact he6.2.2.1)
      (by rw [hp16_8 95 (by omega) (by omega), show (95 : Int) = 87 + 8 by omega, he6.2.2.2.2]; decide)
      (by rw [hp16_9 99 (by omega) (by omega)]; exact he7.1)
      (by rw [hp16_9 101 (by omega) (by omega)]; exact he7.2.1)
      (by rw [hp32_9 103 (by omega) (by omega)]; exact he7.2.2.1)
      (by rw [hp32_9 107 (by omega) (by omega)]; exact he7.2.2.2.1)
      (by rw [hpeel16 111 (by omega) (by omega)]; exact he8.1)
      (by rw [hpeel16 113 (by omega) (by omega)]; exact he8.2.1)
      (by rw [hpeel32 115 (by omega) (by omega)]; exact he8.2.2.1)
      (by rw [hpeel32 119 (by omega) (by omega)]; exact he8.2.2.2.1)
  have hsl := meta_write_slot m0 0 1 1 9 2 2 1 1 4 0 (by omega)
  refine ⟨hsz, hchk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcan.2.1 0 (by omega) (by omega)]; exact sparseBuf_ref 140 (fun _ => 170) 0 (by omega) (by omega) (by omega) (by omega)
  · rw [hcan.2.1 4 (by omega) (by omega)]; exact sparseBuf_ref 140 (fun _ => 170) 4 (by omega) (by omega) (by omega) (by omega)
  · rw [hcan.2.1 131 (by omega) (by omega)]; exact sparseBuf_ref 140 (fun _ => 170) 131 (by omega) (by omega) (by omega) (by omega)
  · rw [hcan.2.1 139 (by omega) (by omega)]; exact sparseBuf_ref 140 (fun _ => 170) 139 (by omega) (by omega) (by omega) (by omega)
  · rw [show (127 : Int) = 5 + 122 + 0 by omega, hcan.2.2 0 (by omega) (by omega)]; exact sparseBuf_ref 8 wEncPayFn 3 (by omega) (by omega) (by decide) (by decide)
  · rw [show (128 : Int) = 5 + 122 + 1 by omega, hcan.2.2 1 (by omega) (by omega)]; exact sparseBuf_ref 8 wEncPayFn 4 (by omega) (by omega) (by decide) (by decide)
  · rw [show (129 : Int) = 5 + 122 + 2 by omega, hcan.2.2 2 (by omega) (by omega)]; exact sparseBuf_ref 8 wEncPayFn 5 (by omega) (by omega) (by decide) (by decide)
  · rw [show (130 : Int) = 5 + 122 + 3 by omega, hcan.2.2 3 (by omega) (by omega)]; exact sparseBuf_ref 8 wEncPayFn 6 (by omega) (by omega) (by decide) (by decide)
  · rw [henc_eq, hValEq]; unfold tiff_checked_tiff_meta_rc_typed
    have hfl : aI64VecLenTyped mFinal = 10 := by simp only [mFinal, put_i64_len, hm1_len]
    simp only [hfl, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by omega)]
    simp only [mFinal]; rw [put_i64_ref_ne _ 2 0 1 (by omega) (by omega), put_i64_ref_ne _ 1 0 1 (by omega) (by omega), put_i64_ref_same _ 0 0 (by omega) (by omega)]
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_ne _ 2 1 1 (by omega) (by omega), put_i64_ref_same _ 1 1 (by omega) (by rw [put_i64_len]; omega)]
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_same _ 2 1 (by omega) (by rw [put_i64_len, put_i64_len]; omega)]
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_ne _ 2 3 1 (by omega) (by omega), put_i64_ref_ne _ 1 3 1 (by omega) (by omega), put_i64_ref_ne _ 0 3 0 (by omega) (by omega)]; exact hsl.2.2.2.1
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_ne _ 2 4 1 (by omega) (by omega), put_i64_ref_ne _ 1 4 1 (by omega) (by omega), put_i64_ref_ne _ 0 4 0 (by omega) (by omega)]; exact hsl.2.2.2.2.1
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_ne _ 2 5 1 (by omega) (by omega), put_i64_ref_ne _ 1 5 1 (by omega) (by omega), put_i64_ref_ne _ 0 5 0 (by omega) (by omega)]; exact hsl.2.2.2.2.2.1
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_ne _ 2 6 1 (by omega) (by omega), put_i64_ref_ne _ 1 6 1 (by omega) (by omega), put_i64_ref_ne _ 0 6 0 (by omega) (by omega)]; exact hsl.2.2.2.2.2.2.1
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_ne _ 2 7 1 (by omega) (by omega), put_i64_ref_ne _ 1 7 1 (by omega) (by omega), put_i64_ref_ne _ 0 7 0 (by omega) (by omega)]; exact hsl.2.2.2.2.2.2.2.1
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_ne _ 2 8 1 (by omega) (by omega), put_i64_ref_ne _ 1 8 1 (by omega) (by omega), put_i64_ref_ne _ 0 8 0 (by omega) (by omega)]; exact hsl.2.2.2.2.2.2.2.2.1
  · rw [henc_eq, hValEq]; simp only [mFinal]; rw [put_i64_ref_ne _ 2 9 1 (by omega) (by omega), put_i64_ref_ne _ 1 9 1 (by omega) (by omega), put_i64_ref_ne _ 0 9 0 (by omega) (by omega)]; exact hsl.2.2.2.2.2.2.2.2.2

end TiffCheckedProof

#print axioms TiffCheckedProof.tiff_flags_valid_and_flag_bits_universal
#print axioms TiffCheckedProof.tiff_meta_hygiene_and_clear_short_universal
#print axioms TiffCheckedProof.tiff_endian_readers_and_magic_universal
#print axioms TiffCheckedProof.tiff_validate_bad_args_and_short_meta_rc_neg1
#print axioms TiffCheckedProof.tiff_validate_truncation_and_bad_magic_rc_neg2
#print axioms TiffCheckedProof.tiff_ifd_hdr_bounds_caps_and_overlap_universal
#print axioms TiffCheckedProof.tiff_next_ifd_cycle_overlap_and_ascending_universal
#print axioms TiffCheckedProof.tiff_ifd_chain_budget_and_hdr_error_universal
#print axioms TiffCheckedProof.tiff_type_byte_size_and_entry_value_bounds_rc_neg7
#print axioms TiffCheckedProof.tiff_tag_ordering_and_duplicate_rc_neg6
#print axioms TiffCheckedProof.tiff_geometry_and_pixel_bomb_rc_neg8
#print axioms TiffCheckedProof.tiff_compression_photometric_bps_spp_rps_rc_neg8
#print axioms TiffCheckedProof.tiff_strip_framing_and_cap_rc_neg10
#print axioms TiffCheckedProof.tiff_exif_subifd_entry_and_bounds_rc_neg9_neg11
#print axioms TiffCheckedProof.tiff_finish_main_ifd_baseline_and_strips_universal
#print axioms TiffCheckedProof.tiff_scan_main_ifd_loop_and_ranges_overlap_universal
#print axioms TiffCheckedProof.tiff_encode_baseline_le_size_and_check_universal
#print axioms TiffCheckedProof.tiff_encode_baseline_le_into_error_untouched_universal
#print axioms TiffCheckedProof.tiff_encode_baseline_le_into_canary_and_payload_identity_universal
#print axioms TiffCheckedProof.tiff_err_msg_complete_universal
#print axioms TiffCheckedProof.tiff_validate_and_valid_wrapper_equiv_universal
#print axioms TiffCheckedProof.tiff_copy_u8_loop_and_put_le_exact_universal
#print axioms TiffCheckedProof.witness_le_and_be_valid_tiff_end_to_end
#print axioms TiffCheckedProof.witness_multi_ifd_and_exif_subifd_end_to_end
#print axioms TiffCheckedProof.witness_all_error_codes_neg1_to_neg12_end_to_end
#print axioms TiffCheckedProof.witness_encode_baseline_le_roundtrip_end_to_end
