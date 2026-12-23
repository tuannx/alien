-- @alien-proof: extracted
/-
  SnappyCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/snappy_checked.aln` (Snappy Raw Block
  and Snappy Framing Format v1.1 `0xFF 0x06 0x00 0x00 "sNaPpY"` anti-CVE validator,
  exact reflected CRC-32C Castagnoli `0x82F63B78` + Snappy masking, and canonical
  zero-alloc uncompressed framing encoder), extracted mechanically into
  `SnappyCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import SnappyCheckedExtracted

namespace SnappyCheckedProof
open AlienPrelude SnappyCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Private Vector, Arithmetic, LE, and CRC-32C Helpers -/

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
    aI64VecLenTyped (snappy_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold snappy_checked_put_i64_typed; split
  · exact i64Len_set mt i v
  · rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (snappy_checked_put_i64_typed mt i v) i = v := by
  unfold snappy_checked_put_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (snappy_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold snappy_checked_put_i64_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64Ref_set_ne mt i j v (by omega) hj hne
  · rfl

private theorem get_i64_in_bounds (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    snappy_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold snappy_checked_get_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem meta_rc_in_bounds (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    snappy_checked_snappy_meta_rc_typed mt = aI64VecRefTyped mt 0 := by
  unfold snappy_checked_snappy_meta_rc_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  exact get_i64_in_bounds mt 0 (by omega) (by omega)

private theorem clear_short_meta_loop_len (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (snappy_checked_clear_short_meta_loop_typed mt i rem hrem) = aI64VecLenTyped mt := by
  fun_induction snappy_checked_clear_short_meta_loop_typed mt i rem hrem
  · rfl
  · rfl
  · rename_i ih
    rw [ih, put_i64_len]

private theorem clear_short_meta_loop_ref (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) (j : Int)
    (hi0 : 0 ≤ i) (hj0 : i ≤ j) (hj1 : j < i + rem) (hjn : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (snappy_checked_clear_short_meta_loop_typed mt i rem hrem) j = -1 := by
  fun_induction snappy_checked_clear_short_meta_loop_typed mt i rem hrem generalizing j
  · omega
  · omega
  · rename_i mt1 i1 rem1 hrem1 _ _ ih
    by_cases hjeq : j = i1
    · subst hjeq
      have hne_loop : ∀ (m : List Int) (i2 r2 : Int) (hr2 : r2 ≥ 0) (k : Int),
          0 ≤ k → k < i2 →
          aI64VecRefTyped (snappy_checked_clear_short_meta_loop_typed m i2 r2 hr2) k =
            aI64VecRefTyped m k := by
        intro m i2 r2 hr2
        fun_induction snappy_checked_clear_short_meta_loop_typed m i2 r2 hr2
        · intro k _ _; rfl
        · intro k _ _; rfl
        · rename_i m3 i3 r3 hr3 _ _ ih3
          intro k hk0 hklt
          rw [ih3 k hk0 (by omega), put_i64_ref_ne _ _ _ _ hk0 (by omega)]
      rw [hne_loop _ _ _ _ j (by omega) (by omega)]
      exact put_i64_ref_same mt1 j (-1) (by omega) (by omega)
    · exact ih j (by omega) (by omega) (by omega) (by rw [put_i64_len]; omega)

private theorem clear_short_meta_len (mt : List Int) :
    aI64VecLenTyped (snappy_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt := by
  unfold snappy_checked_clear_short_meta_typed; dsimp only; split
  · rfl
  · exact clear_short_meta_loop_len mt 0 (aI64VecLenTyped mt) (by omega)

private theorem clear_short_meta_ref (mt : List Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (snappy_checked_clear_short_meta_typed mt) j = -1 := by
  unfold snappy_checked_clear_short_meta_typed; dsimp only
  simp only [show ¬ (aI64VecLenTyped mt ≤ 0) by omega, ↓reduceDIte]
  exact clear_short_meta_loop_ref mt 0 (aI64VecLenTyped mt) (by omega) j (by omega) hj0 (by omega) hj1

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (snappy_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold snappy_checked_meta_write_typed; split
  · exact clear_short_meta_len mt
  · repeat rw [put_i64_len]

private theorem meta_fail_len (mt : List Int) (e : Int) :
    aI64VecLenTyped (snappy_checked_meta_fail_typed mt e) = aI64VecLenTyped mt := by
  unfold snappy_checked_meta_fail_typed
  exact meta_write_len mt _ _ _ _ _ _ _ _ _ _

private theorem meta_write_ref (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int) (hi0 : 0 ≤ i) (hi1 : i < 10) :
    aI64VecRefTyped (snappy_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else s9 := by
  unfold snappy_checked_meta_write_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  have hcases : i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]
    rfl

private theorem meta_write_rc (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    snappy_checked_snappy_meta_rc_typed
      (snappy_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  rw [meta_rc_in_bounds _ (by rw [meta_write_len]; omega)]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 0 (by omega) (by omega)

private theorem meta_fail_rc_typed (mt : List Int) (e : Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    snappy_checked_snappy_meta_rc_typed (snappy_checked_meta_fail_typed mt e) = e := by
  unfold snappy_checked_meta_fail_typed
  exact meta_write_rc mt hm _ _ _ _ _ _ _ _ _ _

private theorem u8Len_nonneg (xs : List Int) : 0 ≤ aU8VecLenTyped xs := by
  unfold aU8VecLenTyped
  exact Int.natCast_nonneg _

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem put_u8_len (xs : List Int) (i v : Int) :
    aU8VecLenTyped (snappy_checked_put_u8_typed xs i v) = aU8VecLenTyped xs := by
  unfold snappy_checked_put_u8_typed; split
  · exact u8Len_set xs i v
  · rfl

private theorem get_u8_bounds (xs : List Int) (i : Int) :
    0 ≤ snappy_checked_get_u8_typed xs i ∧ snappy_checked_get_u8_typed xs i < 256 := by
  unfold snappy_checked_get_u8_typed; split
  · unfold aU8VecRefTyped aU8Wrap; dsimp only; split
    · omega
    · exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  · omega

private theorem get_u8_put_u8_same (xs : List Int) (i v : Int)
    (hi0 : 0 ≤ i) (hi1 : i < aU8VecLenTyped xs) (hv0 : 0 ≤ v) (hv1 : v ≤ 255) :
    snappy_checked_get_u8_typed (snappy_checked_put_u8_typed xs i v) i = v := by
  unfold snappy_checked_get_u8_typed snappy_checked_put_u8_typed
  have hcond : ((((decide (i ≥ 0)) && (decide (i < aU8VecLenTyped xs))) &&
                 (decide (v ≥ 0))) && (decide (v ≤ 255))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond, ↓reduceDIte]
  rw [u8Len_set]
  have hcond2 : ((decide (i ≥ 0)) && (decide (i < aU8VecLenTyped xs))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond2, ↓reduceDIte]
  rw [show aU8VecLenTyped xs = (xs.length : Int) from Int.ofNat_eq_natCast _] at hi1
  unfold aU8VecRefTyped aU8VecSetTyped aU8Wrap
  have hlt : i.toNat < xs.length := by omega
  simp only [show ¬ (i < 0) by omega, ↓reduceIte, List.getElem?_set_self hlt, Option.getD_some]
  omega

private theorem get_u8_put_u8_ne (xs : List Int) (i j v : Int) (hne : j ≠ i) :
    snappy_checked_get_u8_typed (snappy_checked_put_u8_typed xs i v) j = snappy_checked_get_u8_typed xs j := by
  unfold snappy_checked_put_u8_typed
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold snappy_checked_get_u8_typed
    rw [u8Len_set]
    split
    · rename_i hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      unfold aU8VecRefTyped aU8VecSetTyped
      simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
                 List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]
    · rfl
  · rfl

private theorem check_bounds_iff (n pos end_v : Int) :
    snappy_checked_check_bounds_typed n pos end_v = true ↔
      0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ end_v ∧ end_v ≤ n := by
  unfold snappy_checked_check_bounds_typed
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem check_span_iff (n pos k : Int) :
    snappy_checked_check_span_typed n pos k = true ↔
      0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ n ∧ 0 ≤ k ∧ k ≤ n - pos := by
  unfold snappy_checked_check_span_typed
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem fxWrap_of_nonneg (x : Int) (h0 : 0 ≤ x) (h1 : x < aFxHalf) :
    aFxWrap x = x := by
  unfold aFxWrap
  have hlt : x < aFxModVal := by unfold aFxModVal aFxHalf at *; omega
  have hmod : x.emod aFxModVal = x := Int.emod_eq_of_lt h0 hlt
  simp only [hmod, show ¬ (x ≥ aFxHalf) by omega, ↓reduceIte]

private theorem aFxAndInt_255_bounds (a : Int) :
    0 ≤ aFxAndInt a 255 ∧ aFxAndInt a 255 < 256 := by
  unfold aFxAndInt
  have h255 : (Int.emod (255 : Int) aFxModVal).toNat = 255 := by decide
  have hlt : ((Int.emod a aFxModVal).toNat &&& (Int.emod 255 aFxModVal).toNat) < 256 := by
    rw [h255]
    exact Nat.and_lt_two_pow _ (n := 8) (by decide)
  rw [Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

private theorem aFxAndInt_u32_bounds (a : Int) :
    0 ≤ aFxAndInt a 4294967295 ∧ aFxAndInt a 4294967295 < 4294967296 := by
  unfold aFxAndInt
  have hm : (Int.emod (4294967295 : Int) aFxModVal).toNat = 4294967295 := by decide
  have hlt : ((Int.emod a aFxModVal).toNat &&& (Int.emod 4294967295 aFxModVal).toNat) < 4294967296 := by
    rw [hm]
    exact Nat.and_lt_two_pow _ (n := 32) (by decide)
  rw [Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

/-- Reference 1-bit reflected CRC-32C Castagnoli step (`poly = 0x82F63B78 = 2197175160`). -/
private def crc32cBitStepRef (c : Nat) : Nat :=
  if c % 2 == 1 then (c / 2) ^^^ 2197175160 else c / 2

/-- Reference 8-bit reflected CRC-32C byte basis for `x ∈ 0..255`. -/
private def crc32cByteBasisRef (x : Nat) : Int :=
  let c0 := x % 256
  let c1 := crc32cBitStepRef c0
  let c2 := crc32cBitStepRef c1
  let c3 := crc32cBitStepRef c2
  let c4 := crc32cBitStepRef c3
  let c5 := crc32cBitStepRef c4
  let c6 := crc32cBitStepRef c5
  let c7 := crc32cBitStepRef c6
  Int.ofNat (crc32cBitStepRef c7)

/-- Extracted branchless GF(2) basis expression as a function of `x`. -/
private def crc32cBasisExtracted (x : Int) : Int :=
  let m0 := aFxAndInt (aFxSubInt 0 (aFxAndInt x 1)) 4067132163
  let m1 := aFxAndInt (aFxSubInt 0 (aFxAndInt (aFxShrInt x 1) 1)) 3778769143
  let m2 := aFxAndInt (aFxSubInt 0 (aFxAndInt (aFxShrInt x 2) 1)) 3348797215
  let m3 := aFxAndInt (aFxSubInt 0 (aFxAndInt (aFxShrInt x 3) 1)) 2329499855
  let m4 := aFxAndInt (aFxSubInt 0 (aFxAndInt (aFxShrInt x 4) 1)) 274646895
  let m5 := aFxAndInt (aFxSubInt 0 (aFxAndInt (aFxShrInt x 5) 1)) 549293790
  let m6 := aFxAndInt (aFxSubInt 0 (aFxAndInt (aFxShrInt x 6) 1)) 1098587580
  let m7 := aFxAndInt (aFxSubInt 0 (aFxShrInt x 7)) 2197175160
  let t0 := aFxXorInt (aFxXorInt m0 m1) (aFxXorInt m2 m3)
  let t1 := aFxXorInt (aFxXorInt m4 m5) (aFxXorInt m6 m7)
  aFxXorInt t0 t1

private theorem crc32cBasis_eq_ref_16 (hi lo : Fin 16) :
    crc32cBasisExtracted (Int.ofNat (hi.val * 16 + lo.val)) = crc32cByteBasisRef (hi.val * 16 + lo.val) := by
  revert hi lo; decide

private theorem crc32cBasis_eq_ref_nat (x : Nat) (hx : x < 256) :
    crc32cBasisExtracted (Int.ofNat x) = crc32cByteBasisRef x := by
  have h := crc32cBasis_eq_ref_16 ⟨x / 16, by omega⟩ ⟨x % 16, by omega⟩
  simpa [show x / 16 * 16 + x % 16 = x by omega] using h

private theorem sparseBuf_exists (n : Nat) (f : Nat → Int) :
    ∃ xs : List Int, xs.length = n ∧ ∀ k : Nat, k < n → xs[k]? = some (f k) :=
  ⟨List.ofFn (fun i : Fin n => f i.val), by simp, fun k hk => by simp [hk]⟩

private noncomputable def sparseBuf (n : Nat) (f : Nat → Int) : List Int :=
  Classical.choose (sparseBuf_exists n f)

private theorem sparseBuf_len (n : Nat) (f : Nat → Int) :
    aU8VecLenTyped (sparseBuf n f) = (n : Int) := by
  unfold aU8VecLenTyped sparseBuf
  rw [(Classical.choose_spec (sparseBuf_exists n f)).1]; rfl

private theorem sparseBuf_get (n : Nat) (f : Nat → Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < (n : Int)) (hf0 : 0 ≤ f j.toNat) (hf1 : f j.toNat < 256) :
    snappy_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  unfold snappy_checked_get_u8_typed sparseBuf aU8VecLenTyped aU8VecRefTyped aU8Wrap
  have hspec := Classical.choose_spec (sparseBuf_exists n f)
  have hcond : ((decide (j ≥ 0)) && (decide (j < Int.ofNat (Classical.choose (sparseBuf_exists n f)).length))) = true := by
    rw [hspec.1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
  simp only [hcond, ↓reduceDIte, show ¬ (j < 0) by omega, ↓reduceIte]
  rw [hspec.2 j.toNat (by omega)]
  simp only [Option.getD_some]
  omega

/-! ## Section 2: Core Predicates, Magic, CRC-32C & Metadata (Theorems 1-5) -/

/-- 1. Universal flag validity and single-bit flag decoding for `flags ∈ 0..15`. -/
theorem snappy_flags_valid_iff_universal (flags : Int) :
    (snappy_checked_snappy_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 15) ∧
    (snappy_checked_flag_set_p_typed flags 1 = true ↔ Int.fmod flags 2 = 1) ∧
    (snappy_checked_flag_set_p_typed flags 2 = true ↔ Int.fmod (Int.fdiv flags 2) 2 = 1) ∧
    (snappy_checked_flag_set_p_typed flags 4 = true ↔ Int.fmod (Int.fdiv flags 4) 2 = 1) ∧
    (snappy_checked_flag_set_p_typed flags 8 = true ↔ Int.fmod (Int.fdiv flags 8) 2 = 1) ∧
    (∀ bit : Int, bit ≠ 1 → bit ≠ 2 → bit ≠ 4 → bit ≠ 8 →
      snappy_checked_flag_set_p_typed flags bit = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold snappy_checked_snappy_flags_valid_p_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · simp
  · simp
  · simp
  · simp
  · intro bit h1 h2 h4 h8
    unfold snappy_checked_flag_set_p_typed
    simp only [h1, h2, h4, h8, ↓reduceDIte]

/-- 2. Universal characterization of the 10-byte Snappy Framing Stream Identifier
    `0xFF 0x06 0x00 0x00 "sNaPpY"`. -/
theorem snappy_has_frame_magic_iff_universal (buf : List Int) (pos end_v : Int) :
    snappy_checked_snappy_has_frame_magic_p_typed buf pos end_v = true ↔
      0 ≤ pos ∧ pos + 10 ≤ end_v ∧ end_v ≤ aU8VecLenTyped buf ∧
      snappy_checked_get_u8_typed buf pos = 255 ∧
      snappy_checked_get_u8_typed buf (pos + 1) = 6 ∧
      snappy_checked_get_u8_typed buf (pos + 2) = 0 ∧
      snappy_checked_get_u8_typed buf (pos + 3) = 0 ∧
      snappy_checked_get_u8_typed buf (pos + 4) = 115 ∧
      snappy_checked_get_u8_typed buf (pos + 5) = 78 ∧
      snappy_checked_get_u8_typed buf (pos + 6) = 97 ∧
      snappy_checked_get_u8_typed buf (pos + 7) = 80 ∧
      snappy_checked_get_u8_typed buf (pos + 8) = 112 ∧
      snappy_checked_get_u8_typed buf (pos + 9) = 89 := by
  have hlen := u8Len_nonneg buf
  unfold snappy_checked_snappy_has_frame_magic_p_typed snappy_checked_stream_id_at_p_typed
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i hnb
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq,
                 not_or] at hnb
      have hb := (check_bounds_iff (aU8VecLenTyped buf) pos end_v).mp hnb.1
      repeat (split at h <;> try contradiction)
      simp only [decide_eq_true_eq] at h
      exact ⟨hb.2.1, by omega, hb.2.2.2, by assumption, by assumption, by assumption,
             by assumption, by assumption, by assumption, by assumption, by assumption,
             by assumption, h⟩
  · rintro ⟨hp0, hp10, hend, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hcb : snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true :=
      (check_bounds_iff (aU8VecLenTyped buf) pos end_v).mpr ⟨hlen, hp0, by omega, hend⟩
    have hcond : ((!(snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) ||
                  (decide (end_v - pos < 10))) = false := by
      rw [hcb]; simp only [Bool.not_true, Bool.false_or, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceDIte, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
               decide_true]

/-- 3. Universal CRC-32C bad-span (`-1`), empty-span (`0`), and 32-bit masked CRC-32C bounds. -/
theorem snappy_crc32c_empty_bad_args_and_mask_universal (buf : List Int) (pos clen crc : Int) :
    (snappy_checked_check_span_typed (aU8VecLenTyped buf) pos clen = false →
      snappy_checked_snappy_crc32c_typed buf pos clen = -1) ∧
    (0 ≤ pos → pos ≤ aU8VecLenTyped buf →
      snappy_checked_snappy_crc32c_typed buf pos 0 = 0) ∧
    (0 ≤ snappy_checked_snappy_mask_crc32c_typed crc ∧
      snappy_checked_snappy_mask_crc32c_typed crc < 4294967296) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbad
    unfold snappy_checked_snappy_crc32c_typed
    simp only [hbad, Bool.not_false, ↓reduceDIte]
  · intro hp0 hp1
    have hlen := u8Len_nonneg buf
    have hsp : snappy_checked_check_span_typed (aU8VecLenTyped buf) pos 0 = true :=
      (check_span_iff (aU8VecLenTyped buf) pos 0).mpr ⟨hlen, hp0, hp1, by omega, by omega⟩
    unfold snappy_checked_snappy_crc32c_typed
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    unfold snappy_checked_crc32c_loop_typed
    simp only [show pos ≥ pos + 0 by omega, ↓reduceDIte]
    decide
  · unfold snappy_checked_snappy_mask_crc32c_typed
    exact aFxAndInt_u32_bounds _

/-- 4. Universal exactness of the extracted branchless GF(2) CRC-32C Castagnoli step
    (`0x82F63B78`) against the 8-bit reflected bitwise reference polynomial for all
    32-bit states and all 256 byte values. -/
theorem snappy_crc32c_step_exact_universal (c b : Int) :
    let c32 := aFxAndInt c 4294967295
    let x := aFxAndInt (aFxXorInt c32 b) 255
    snappy_checked_crc32c_step_typed c b =
      aFxXorInt (aFxShrInt c32 8) (crc32cByteBasisRef x.toNat) := by
  dsimp only
  have hx := aFxAndInt_255_bounds (aFxXorInt (aFxAndInt c 4294967295) b)
  have hbeq : crc32cBasisExtracted (aFxAndInt (aFxXorInt (aFxAndInt c 4294967295) b) 255) =
      crc32cByteBasisRef (aFxAndInt (aFxXorInt (aFxAndInt c 4294967295) b) 255).toNat := by
    have hnat := crc32cBasis_eq_ref_nat
      (aFxAndInt (aFxXorInt (aFxAndInt c 4294967295) b) 255).toNat (by omega)
    rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hx.1] at hnat
    exact hnat
  unfold snappy_checked_crc32c_step_typed
  dsimp only
  rw [← hbeq]
  rfl

/-- 5. Universal `snappy-meta-new`, `clear-short-meta`, and `meta-fail` invariants. -/
theorem snappy_meta_new_clear_short_and_fail_universal (mt : List Int) (e : Int) :
    (aI64VecLenTyped snappy_checked_snappy_meta_new_typed = 10 ∧
      snappy_checked_snappy_meta_rc_typed snappy_checked_snappy_meta_new_typed = -1 ∧
      ∀ j : Int, 0 ≤ j → j < 10 → aI64VecRefTyped snappy_checked_snappy_meta_new_typed j = -1) ∧
    (aI64VecLenTyped (snappy_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt ∧
      ∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt →
        aI64VecRefTyped (snappy_checked_clear_short_meta_typed mt) j = -1) ∧
    (aI64VecLenTyped (snappy_checked_meta_fail_typed mt e) = aI64VecLenTyped mt ∧
      (10 ≤ aI64VecLenTyped mt →
        snappy_checked_snappy_meta_rc_typed (snappy_checked_meta_fail_typed mt e) = e ∧
        ∀ j : Int, 1 ≤ j → j < 10 →
          aI64VecRefTyped (snappy_checked_meta_fail_typed mt e) j = -1) ∧
      (aI64VecLenTyped mt < 10 →
        ∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt →
          aI64VecRefTyped (snappy_checked_meta_fail_typed mt e) j = -1)) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨clear_short_meta_len mt, clear_short_meta_ref mt⟩,
          ⟨meta_fail_len mt e, ?_, ?_⟩⟩
  · intro j hj0 hj10
    have hc : j = 9 ∨ j = 8 ∨ j = 7 ∨ j = 6 ∨ j = 5 ∨ j = 4 ∨ j = 3 ∨ j = 2 ∨ j = 1 ∨ j = 0 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hm
    refine And.intro (meta_fail_rc_typed mt e hm) ?_
    intro j hj1 hj10
    unfold snappy_checked_meta_fail_typed
    rw [meta_write_ref mt hm e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) j (by omega) hj10]
    repeat (split <;> try omega) <;> rfl
  · intro hlt j hj0 hj1
    unfold snappy_checked_meta_fail_typed snappy_checked_meta_write_typed
    simp only [hlt, ↓reduceDIte]
    exact clear_short_meta_ref mt j hj0 hj1

/-! ## Section 3: Varint, Raw Literal/Copy Tags & Raw Block Validation (Theorems 6-10) -/

private theorem aFxAndInt_127_bounds (a : Int) :
    0 ≤ aFxAndInt a 127 ∧ aFxAndInt a 127 < 128 := by
  unfold aFxAndInt
  have hm : (Int.emod (127 : Int) aFxModVal).toNat = 127 := by decide
  have hlt : ((Int.emod a aFxModVal).toNat &&& (Int.emod 127 aFxModVal).toNat) < 128 := by
    rw [hm]
    exact Nat.and_lt_two_pow _ (n := 7) (by decide)
  rw [Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

/-- 6. Universal Snappy u32 LEB128 varint parser (`parse-varint-u32`):
    empty slice -> `-4`, 1-byte exact, 2-byte exact, truncated multi-byte -> `-4`,
    5-byte overflow (`b4 ≥ 16`) -> `-4`, and valid 5-byte (`b4 < 16`) fits strictly
    within `[0, 2^32)` (safe below `MAX_FIXNUM`). -/
theorem snappy_parse_varint_u32_universal (buf : List Int) (pos end_v : Int) :
    (pos ≥ end_v → snappy_checked_parse_varint_u32_typed buf pos end_v = -4) ∧
    (pos < end_v → snappy_checked_get_u8_typed buf pos < 128 →
      snappy_checked_parse_varint_u32_typed buf pos end_v =
        4294967296 + snappy_checked_get_u8_typed buf pos) ∧
    (pos + 1 = end_v → snappy_checked_get_u8_typed buf pos ≥ 128 →
      snappy_checked_parse_varint_u32_typed buf pos end_v = -4) ∧
    (pos + 2 ≤ end_v →
      snappy_checked_get_u8_typed buf pos ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 1) < 128 →
      snappy_checked_parse_varint_u32_typed buf pos end_v =
        2 * 4294967296 + (aFxAndInt (snappy_checked_get_u8_typed buf pos) 127 +
          snappy_checked_get_u8_typed buf (pos + 1) * 128)) ∧
    (pos + 5 ≤ end_v →
      snappy_checked_get_u8_typed buf pos ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 1) ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 2) ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 3) ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 4) ≥ 16 →
      snappy_checked_parse_varint_u32_typed buf pos end_v = -4) ∧
    (pos + 5 ≤ end_v →
      snappy_checked_get_u8_typed buf pos ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 1) ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 2) ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 3) ≥ 128 →
      snappy_checked_get_u8_typed buf (pos + 4) < 16 →
      let vp := snappy_checked_parse_varint_u32_typed buf pos end_v
      5 * 4294967296 ≤ vp ∧ vp < 6 * 4294967296) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hge
    unfold snappy_checked_parse_varint_u32_typed
    simp only [hge, ↓reduceDIte]
  · intro hlt hb0
    unfold snappy_checked_parse_varint_u32_typed
    simp only [show ¬ (pos ≥ end_v) by omega, ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 : Int) ≤ 0) by omega, show ¬ (pos ≥ end_v) by omega,
               show ¬ ((0 : Int) = 4) by omega, hb0, ↓reduceDIte]
    omega
  · intro heq hb0
    unfold snappy_checked_parse_varint_u32_typed
    simp only [show ¬ (pos ≥ end_v) by omega, ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 : Int) ≤ 0) by omega, show ¬ (pos ≥ end_v) by omega,
               show ¬ ((0 : Int) = 4) by omega, show ¬ (snappy_checked_get_u8_typed buf pos < 128) by omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 : Int) ≤ 0) by omega, show pos + 1 ≥ end_v by omega, ↓reduceDIte]
  · intro h2 hb0 hb1
    unfold snappy_checked_parse_varint_u32_typed
    simp only [show ¬ (pos ≥ end_v) by omega, ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 : Int) ≤ 0) by omega, show ¬ (pos ≥ end_v) by omega,
               show ¬ ((0 : Int) = 4) by omega, show ¬ (snappy_checked_get_u8_typed buf pos < 128) by omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 : Int) ≤ 0) by omega, show ¬ (pos + 1 ≥ end_v) by omega,
               show ¬ ((0 + 1 : Int) = 4) by omega, hb1, ↓reduceDIte]
    omega
  · intro h5 hb0 hb1 hb2 hb3 hb4
    unfold snappy_checked_parse_varint_u32_typed
    simp only [show ¬ (pos ≥ end_v) by omega, ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 : Int) ≤ 0) by omega, show ¬ (pos ≥ end_v) by omega,
               show ¬ ((0 : Int) = 4) by omega, show ¬ (snappy_checked_get_u8_typed buf pos < 128) by omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 : Int) ≤ 0) by omega, show ¬ (pos + 1 ≥ end_v) by omega,
               show ¬ ((0 + 1 : Int) = 4) by omega, show ¬ (snappy_checked_get_u8_typed buf (pos + 1) < 128) by omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 - 1 : Int) ≤ 0) by omega, show ¬ (pos + 1 + 1 ≥ end_v) by omega,
               show ¬ ((0 + 1 + 1 : Int) = 4) by omega,
               show ¬ (snappy_checked_get_u8_typed buf (pos + 1 + 1) < 128) by
                 rw [show pos + 1 + 1 = pos + 2 by omega]; omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 - 1 - 1 : Int) ≤ 0) by omega, show ¬ (pos + 1 + 1 + 1 ≥ end_v) by omega,
               show ¬ ((0 + 1 + 1 + 1 : Int) = 4) by omega,
               show ¬ (snappy_checked_get_u8_typed buf (pos + 1 + 1 + 1) < 128) by
                 rw [show pos + 1 + 1 + 1 = pos + 3 by omega]; omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 - 1 - 1 - 1 : Int) ≤ 0) by omega,
               show ¬ (pos + 1 + 1 + 1 + 1 ≥ end_v) by omega,
               show (0 + 1 + 1 + 1 + 1 : Int) = 4 by omega,
               show snappy_checked_get_u8_typed buf (pos + 1 + 1 + 1 + 1) ≥ 16 by
                 rw [show pos + 1 + 1 + 1 + 1 = pos + 4 by omega]; omega,
               ↓reduceDIte]
  · intro h5 hb0 hb1 hb2 hb3 hb4
    dsimp only
    unfold snappy_checked_parse_varint_u32_typed
    simp only [show ¬ (pos ≥ end_v) by omega, ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 : Int) ≤ 0) by omega, show ¬ (pos ≥ end_v) by omega,
               show ¬ ((0 : Int) = 4) by omega, show ¬ (snappy_checked_get_u8_typed buf pos < 128) by omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 : Int) ≤ 0) by omega, show ¬ (pos + 1 ≥ end_v) by omega,
               show ¬ ((0 + 1 : Int) = 4) by omega, show ¬ (snappy_checked_get_u8_typed buf (pos + 1) < 128) by omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 - 1 : Int) ≤ 0) by omega, show ¬ (pos + 1 + 1 ≥ end_v) by omega,
               show ¬ ((0 + 1 + 1 : Int) = 4) by omega,
               show ¬ (snappy_checked_get_u8_typed buf (pos + 1 + 1) < 128) by
                 rw [show pos + 1 + 1 = pos + 2 by omega]; omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 - 1 - 1 : Int) ≤ 0) by omega, show ¬ (pos + 1 + 1 + 1 ≥ end_v) by omega,
               show ¬ ((0 + 1 + 1 + 1 : Int) = 4) by omega,
               show ¬ (snappy_checked_get_u8_typed buf (pos + 1 + 1 + 1) < 128) by
                 rw [show pos + 1 + 1 + 1 = pos + 3 by omega]; omega,
               ↓reduceDIte]
    unfold snappy_checked_read_varint_loop_typed
    simp only [show ¬ ((5 - 1 - 1 - 1 - 1 : Int) ≤ 0) by omega,
               show ¬ (pos + 1 + 1 + 1 + 1 ≥ end_v) by omega,
               show (0 + 1 + 1 + 1 + 1 : Int) = 4 by omega,
               show ¬ (snappy_checked_get_u8_typed buf (pos + 1 + 1 + 1 + 1) ≥ 16) by
                 rw [show pos + 1 + 1 + 1 + 1 = pos + 4 by omega]; omega,
               ↓reduceDIte]
    have ha0 := aFxAndInt_127_bounds (snappy_checked_get_u8_typed buf pos)
    have ha1 := aFxAndInt_127_bounds (snappy_checked_get_u8_typed buf (pos + 1))
    have ha2 := aFxAndInt_127_bounds (snappy_checked_get_u8_typed buf (pos + 1 + 1))
    have ha3 := aFxAndInt_127_bounds (snappy_checked_get_u8_typed buf (pos + 1 + 1 + 1))
    have ha4 := get_u8_bounds buf (pos + 1 + 1 + 1 + 1)
    rw [show pos + 1 + 1 + 1 + 1 = pos + 4 by omega] at ha4 ⊢
    omega

/-- 7. Universal raw Snappy literal tag validator (`step-raw-lit`):
    covers short inline literals (`0..59`) and extended 1..4B length literals (`60..63`),
    returning `-5` on truncated length extension, truncated payload, or output overflow. -/
theorem snappy_step_raw_lit_universal (buf : List Int) (p1 end_v tag need : Int) :
    let c := aFxShrInt tag 2
    let avail := end_v - p1
    (c < 60 →
      (c + 1 > avail ∨ c + 1 > need → snappy_checked_step_raw_lit_typed buf p1 end_v tag need = -5) ∧
      (c + 1 ≤ avail → c + 1 ≤ need →
        snappy_checked_step_raw_lit_typed buf p1 end_v tag need = 3 * 4294967296 + (c + 1))) ∧
    (c ≥ 60 →
      let w := c - 59
      let lit_len := snappy_checked_get_le_width_typed buf p1 w + 1
      (w > avail → snappy_checked_step_raw_lit_typed buf p1 end_v tag need = -5) ∧
      (w ≤ avail → (lit_len > end_v - (p1 + w) ∨ lit_len > need) →
        snappy_checked_step_raw_lit_typed buf p1 end_v tag need = -5) ∧
      (w ≤ avail → lit_len ≤ end_v - (p1 + w) → lit_len ≤ need →
        snappy_checked_step_raw_lit_typed buf p1 end_v tag need =
          ((1 + w) * 2 + 1) * 4294967296 + lit_len)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hc
    refine ⟨?_, ?_⟩
    · intro hbad
      unfold snappy_checked_step_raw_lit_typed; dsimp only
      simp only [hc, ↓reduceDIte]
      have hcond : (decide (aFxShrInt tag 2 + 1 > end_v - p1) || decide (aFxShrInt tag 2 + 1 > need)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp only [hcond, ↓reduceDIte]
    · intro h1 h2
      unfold snappy_checked_step_raw_lit_typed; dsimp only
      simp only [hc, ↓reduceDIte]
      have hcond : (decide (aFxShrInt tag 2 + 1 > end_v - p1) || decide (aFxShrInt tag 2 + 1 > need)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  · intro hc
    refine ⟨?_, ?_, ?_⟩
    · intro hw
      unfold snappy_checked_step_raw_lit_typed; dsimp only
      simp only [show ¬ (aFxShrInt tag 2 < 60) by omega, hw, ↓reduceDIte]
    · intro hw hbad
      unfold snappy_checked_step_raw_lit_typed; dsimp only
      simp only [show ¬ (aFxShrInt tag 2 < 60) by omega,
                 show ¬ (aFxShrInt tag 2 - 59 > end_v - p1) by omega, ↓reduceDIte]
      have hcond : (decide (snappy_checked_get_le_width_typed buf p1 (aFxShrInt tag 2 - 59) + 1 >
                              end_v - (p1 + (aFxShrInt tag 2 - 59))) ||
                    decide (snappy_checked_get_le_width_typed buf p1 (aFxShrInt tag 2 - 59) + 1 > need)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp only [hcond, ↓reduceDIte]
    · intro hw h1 h2
      unfold snappy_checked_step_raw_lit_typed; dsimp only
      simp only [show ¬ (aFxShrInt tag 2 < 60) by omega,
                 show ¬ (aFxShrInt tag 2 - 59 > end_v - p1) by omega, ↓reduceDIte]
      have hcond : (decide (snappy_checked_get_le_width_typed buf p1 (aFxShrInt tag 2 - 59) + 1 >
                              end_v - (p1 + (aFxShrInt tag 2 - 59))) ||
                    decide (snappy_checked_get_le_width_typed buf p1 (aFxShrInt tag 2 - 59) + 1 > need)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceDIte]

/-- 8. Universal raw Snappy 1/2/4-byte copy tag validator (`step-raw-copy`):
    rejects truncated offset, `offset == 0`, OOB back-reference `offset > dec`,
    and output overflow `copy_len > need` with exact error code `-6`. -/
theorem snappy_step_raw_copy_universal (buf : List Int) (p1 end_v tag dec need : Int) :
    let avail := end_v - p1
    -- 1-byte copy (kind = 1)
    (let copy1 := 4 + aFxAndInt (aFxShrInt tag 2) 7
     let off1 := aFxAndInt tag 224 * 8 + snappy_checked_get_u8_typed buf p1
     (avail < 1 ∨ off1 = 0 ∨ off1 > dec ∨ copy1 > need →
       snappy_checked_step_raw_copy_typed buf p1 end_v tag 1 dec need = -6) ∧
     (avail ≥ 1 → off1 ≠ 0 → off1 ≤ dec → copy1 ≤ need →
       snappy_checked_step_raw_copy_typed buf p1 end_v tag 1 dec need = 4 * 4294967296 + copy1)) ∧
    -- 2-byte copy (kind = 2)
    (let copy2 := 1 + aFxShrInt tag 2
     let off2 := snappy_checked_get_le16_typed buf p1
     (avail < 2 ∨ off2 = 0 ∨ off2 > dec ∨ copy2 > need →
       snappy_checked_step_raw_copy_typed buf p1 end_v tag 2 dec need = -6) ∧
     (avail ≥ 2 → off2 ≠ 0 → off2 ≤ dec → copy2 ≤ need →
       snappy_checked_step_raw_copy_typed buf p1 end_v tag 2 dec need = 6 * 4294967296 + copy2)) ∧
    -- 4-byte copy (kind = 3)
    (let copy4 := 1 + aFxShrInt tag 2
     let off4 := snappy_checked_get_le32_typed buf p1
     (avail < 4 ∨ off4 = 0 ∨ off4 > dec ∨ copy4 > need →
       snappy_checked_step_raw_copy_typed buf p1 end_v tag 3 dec need = -6) ∧
     (avail ≥ 4 → off4 ≠ 0 → off4 ≤ dec → copy4 ≤ need →
       snappy_checked_step_raw_copy_typed buf p1 end_v tag 3 dec need = 10 * 4294967296 + copy4)) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hbad
    unfold snappy_checked_step_raw_copy_typed; dsimp only
    simp only [↓reduceDIte]
    by_cases ha : end_v - p1 < 1
    · simp only [ha, ↓reduceDIte]
    · simp only [ha, ↓reduceDIte]
      have hcond : ((decide (aFxAndInt tag 224 * 8 + snappy_checked_get_u8_typed buf p1 = 0) ||
                     decide (aFxAndInt tag 224 * 8 + snappy_checked_get_u8_typed buf p1 > dec)) ||
                    decide (4 + aFxAndInt (aFxShrInt tag 2) 7 > need)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; rcases hbad with h | h | h | h
        · exact False.elim (ha h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      simp only [hcond, ↓reduceDIte]
  · intro ha hnz hle hneed
    unfold snappy_checked_step_raw_copy_typed; dsimp only
    simp only [show ¬ (end_v - p1 < 1) by omega, ↓reduceDIte]
    have hcond : ((decide (aFxAndInt tag 224 * 8 + snappy_checked_get_u8_typed buf p1 = 0) ||
                   decide (aFxAndInt tag 224 * 8 + snappy_checked_get_u8_typed buf p1 > dec)) ||
                  decide (4 + aFxAndInt (aFxShrInt tag 2) 7 > need)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  · intro hbad
    unfold snappy_checked_step_raw_copy_typed; dsimp only
    simp only [show ¬ ((2 : Int) = 1) by omega, ↓reduceDIte]
    by_cases ha : end_v - p1 < 2
    · simp only [ha, ↓reduceDIte]
    · simp only [ha, ↓reduceDIte]
      have hcond : ((decide (snappy_checked_get_le16_typed buf p1 = 0) ||
                     decide (snappy_checked_get_le16_typed buf p1 > dec)) ||
                    decide (1 + aFxShrInt tag 2 > need)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; rcases hbad with h | h | h | h
        · exact False.elim (ha h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      simp only [hcond, ↓reduceDIte]
  · intro ha hnz hle hneed
    unfold snappy_checked_step_raw_copy_typed; dsimp only
    simp only [show ¬ ((2 : Int) = 1) by omega, show ¬ (end_v - p1 < 2) by omega, ↓reduceDIte]
    have hcond : ((decide (snappy_checked_get_le16_typed buf p1 = 0) ||
                   decide (snappy_checked_get_le16_typed buf p1 > dec)) ||
                  decide (1 + aFxShrInt tag 2 > need)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  · intro hbad
    unfold snappy_checked_step_raw_copy_typed; dsimp only
    simp only [show ¬ ((3 : Int) = 1) by omega, show ¬ ((3 : Int) = 2) by omega, ↓reduceDIte]
    by_cases ha : end_v - p1 < 4
    · simp only [ha, ↓reduceDIte]
    · simp only [ha, ↓reduceDIte]
      have hcond : ((decide (snappy_checked_get_le32_typed buf p1 = 0) ||
                     decide (snappy_checked_get_le32_typed buf p1 > dec)) ||
                    decide (1 + aFxShrInt tag 2 > need)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; rcases hbad with h | h | h | h
        · exact False.elim (ha h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      simp only [hcond, ↓reduceDIte]
  · intro ha hnz hle hneed
    unfold snappy_checked_step_raw_copy_typed; dsimp only
    simp only [show ¬ ((3 : Int) = 1) by omega, show ¬ ((3 : Int) = 2) by omega,
               show ¬ (end_v - p1 < 4) by omega, ↓reduceDIte]
    have hcond : ((decide (snappy_checked_get_le32_typed buf p1 = 0) ||
                   decide (snappy_checked_get_le32_typed buf p1 > dec)) ||
                  decide (1 + aFxShrInt tag 2 > need)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceDIte]

/-- 9. Universal `snappy-validate-raw-into` entry guards:
    undersized `meta` (`< 10` slots) clears all available slots to `-1`;
    bad bounds or `max_uncomp < 0` returns `-1`;
    invalid varint or `uncomp > max_uncomp` returns `-4`. -/
theorem snappy_validate_raw_into_guards_universal (buf mt : List Int)
    (pos end_v max_uncomp : Int) :
    (aI64VecLenTyped mt < 10 →
      let out := snappy_checked_snappy_validate_raw_into_typed buf pos end_v max_uncomp mt
      aI64VecLenTyped out = aI64VecLenTyped mt ∧
      ∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt → aI64VecRefTyped out j = -1) ∧
    (10 ≤ aI64VecLenTyped mt →
      (snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = false ∨ max_uncomp < 0 →
        snappy_checked_snappy_validate_raw_into_typed buf pos end_v max_uncomp mt =
          snappy_checked_meta_fail_typed mt (-1)) ∧
      (snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true →
        0 ≤ max_uncomp →
        (snappy_checked_parse_varint_u32_typed buf pos end_v < 0 →
          snappy_checked_snappy_validate_raw_into_typed buf pos end_v max_uncomp mt =
            snappy_checked_meta_fail_typed mt (-4)) ∧
        (0 ≤ snappy_checked_parse_varint_u32_typed buf pos end_v →
          Int.fmod (snappy_checked_parse_varint_u32_typed buf pos end_v) 4294967296 > max_uncomp →
          snappy_checked_snappy_validate_raw_into_typed buf pos end_v max_uncomp mt =
            snappy_checked_meta_fail_typed mt (-4)))) := by
  refine ⟨?_, ?_⟩
  · intro hlt
    dsimp only
    unfold snappy_checked_snappy_validate_raw_into_typed
    simp only [hlt, ↓reduceDIte]
    exact ⟨clear_short_meta_len mt, clear_short_meta_ref mt⟩
  · intro hm
    refine ⟨?_, ?_⟩
    · intro hbad
      unfold snappy_checked_snappy_validate_raw_into_typed
      simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
      have hcond : (!(snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) ||
                    decide (max_uncomp < 0)) = true := by
        rcases hbad with h | h
        · rw [h]; simp
        · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h
      simp only [hcond, ↓reduceDIte]
    · intro hcb hmu
      have hcond : (!(snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) ||
                    decide (max_uncomp < 0)) = false := by
        rw [hcb]; simp only [Bool.not_true, Bool.false_or, decide_eq_false_iff_not]; omega
      refine ⟨?_, ?_⟩
      · intro hvp
        unfold snappy_checked_snappy_validate_raw_into_typed
        simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hcond, Bool.false_eq_true,
                   hvp, ↓reduceDIte]
      · intro hvp hgt
        unfold snappy_checked_snappy_validate_raw_into_typed
        simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hcond, Bool.false_eq_true,
                   show ¬ (snappy_checked_parse_varint_u32_typed buf pos end_v < 0) by omega,
                   hgt, ↓reduceDIte]

/-- 10. Universal raw-block empty acceptance, trailing-byte rejection (`-7`),
    underflow rejection (`-7`), and literal/copy error propagation (`-5`/`-6`). -/
theorem snappy_validate_raw_into_empty_and_errors_universal (buf mt : List Int)
    (pos end_v max_uncomp : Int) :
    (10 ≤ aI64VecLenTyped mt →
      0 ≤ pos → pos + 1 = end_v → end_v ≤ aU8VecLenTyped buf → 0 ≤ max_uncomp →
      snappy_checked_get_u8_typed buf pos = 0 →
      snappy_checked_snappy_validate_raw_into_typed buf pos end_v max_uncomp mt =
        snappy_checked_meta_write_typed mt end_v 0 0 1 1 1 0 0 0 0) ∧
    (10 ≤ aI64VecLenTyped mt →
      0 ≤ pos → pos + 1 < end_v → end_v ≤ aU8VecLenTyped buf → 0 ≤ max_uncomp →
      snappy_checked_get_u8_typed buf pos = 0 →
      snappy_checked_snappy_validate_raw_into_typed buf pos end_v max_uncomp mt =
        snappy_checked_meta_fail_typed mt (-7)) ∧
    (∀ (p dec decl tags rem : Int) (hrem : rem ≥ 0),
      p ≥ end_v → dec ≠ decl →
      snappy_checked_scan_raw_tags_typed buf p end_v dec decl tags rem hrem = -7) ∧
    (∀ (p dec decl tags rem : Int) (hrem : rem ≥ 0),
      p < end_v → dec < decl → rem > 0 →
      let tag := snappy_checked_get_u8_typed buf p
      let kind := aFxAndInt tag 3
      let r := if kind = 0 then snappy_checked_step_raw_lit_typed buf (p + 1) end_v tag (decl - dec)
               else snappy_checked_step_raw_copy_typed buf (p + 1) end_v tag kind dec (decl - dec)
      r < 0 →
      snappy_checked_scan_raw_tags_typed buf p end_v dec decl tags rem hrem = r) := by
  have hlen := u8Len_nonneg buf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm hp0 heq hend hmu hb0
    have hcb : snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true :=
      (check_bounds_iff (aU8VecLenTyped buf) pos end_v).mpr ⟨hlen, hp0, by omega, hend⟩
    have hvp : snappy_checked_parse_varint_u32_typed buf pos end_v = 4294967296 := by
      have h := (snappy_parse_varint_u32_universal buf pos end_v).2.1 (by omega) (by omega)
      rw [hb0] at h; omega
    have hcond : (!(snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) ||
                  decide (max_uncomp < 0)) = false := by
      rw [hcb]; simp only [Bool.not_true, Bool.false_or, decide_eq_false_iff_not]; omega
    unfold snappy_checked_snappy_validate_raw_into_typed
    rw [hcond]
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, Bool.false_eq_true,
               hvp, show ¬ ((4294967296 : Int) < 0) by omega,
               show snappy_checked_div_pos_typed 4294967296 4294967296 = 1 by decide,
               show Int.fmod 4294967296 4294967296 = 0 by decide,
               show ¬ ((0 : Int) > max_uncomp) by omega,
               show ¬ (pos + 1 > end_v) by omega, ↓reduceDIte]
    unfold snappy_checked_scan_raw_tags_typed
    simp only [show pos + 1 ≥ end_v by omega, ↓reduceDIte, show ¬ ((0 : Int) < 0) by omega]
  · intro hm hp0 hlt hend hmu hb0
    have hcb : snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true :=
      (check_bounds_iff (aU8VecLenTyped buf) pos end_v).mpr ⟨hlen, hp0, by omega, hend⟩
    have hvp : snappy_checked_parse_varint_u32_typed buf pos end_v = 4294967296 := by
      have h := (snappy_parse_varint_u32_universal buf pos end_v).2.1 (by omega) (by omega)
      rw [hb0] at h; omega
    have hcond : (!(snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) ||
                  decide (max_uncomp < 0)) = false := by
      rw [hcb]; simp only [Bool.not_true, Bool.false_or, decide_eq_false_iff_not]; omega
    unfold snappy_checked_snappy_validate_raw_into_typed
    rw [hcond]
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, Bool.false_eq_true,
               hvp, show ¬ ((4294967296 : Int) < 0) by omega,
               show snappy_checked_div_pos_typed 4294967296 4294967296 = 1 by decide,
               show Int.fmod 4294967296 4294967296 = 0 by decide,
               show ¬ ((0 : Int) > max_uncomp) by omega,
               show ¬ (pos + 1 > end_v) by omega, ↓reduceDIte]
    unfold snappy_checked_scan_raw_tags_typed
    simp only [show ¬ (pos + 1 ≥ end_v) by omega, show (0 : Int) ≥ 0 by omega,
               show (-7 : Int) < 0 by omega, ↓reduceDIte]
  · intro p dec decl tags rem hrem hp hne
    unfold snappy_checked_scan_raw_tags_typed
    simp only [hp, hne, ↓reduceDIte]
  · intro p dec decl tags rem hrem hp hdec hremp
    dsimp only
    intro hr
    unfold snappy_checked_scan_raw_tags_typed
    simp only [show ¬ (p ≥ end_v) by omega, show ¬ (dec ≥ decl) by omega,
               show ¬ (rem ≤ 0) by omega, ↓reduceDIte]
    by_cases hk : aFxAndInt (snappy_checked_get_u8_typed buf p) 3 = 0
    · simp only [hk, ↓reduceDIte, ↓reduceIte] at hr ⊢
      simp only [hr, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte, ↓reduceIte] at hr ⊢
      simp only [hr, ↓reduceDIte]

/-! ## Section 4: Framed Snappy Chunk Validators & Top-Level Guards (Theorems 11-15) -/

/-- 11. Universal `0x00` Compressed Data chunk validator (`validate-comp-chunk`):
    `clen < 4` -> `-7`, `clen = 4` -> `-11`,
    and for any `clen >= 5` (including the full 24-bit wire range `clen - 4 <= 16777211`),
    invalid varint or `uncomp > 65536` -> `-4`, and `uncomp > max_uncomp - total_uncomp` -> `-7`. -/
theorem snappy_validate_comp_chunk_universal (buf : List Int)
    (body clen total_uncomp max_uncomp : Int) :
    (clen < 4 →
      snappy_checked_validate_comp_chunk_typed buf body clen total_uncomp max_uncomp = -7) ∧
    (4 ≤ clen → clen < 5 →
      snappy_checked_validate_comp_chunk_typed buf body clen total_uncomp max_uncomp = -11) ∧
    (5 ≤ clen →
      let vp := snappy_checked_parse_varint_u32_typed buf (body + 4) (body + clen)
      (vp < 0 →
        snappy_checked_validate_comp_chunk_typed buf body clen total_uncomp max_uncomp = -4) ∧
      (0 ≤ vp → Int.fmod vp 4294967296 > 65536 →
        snappy_checked_validate_comp_chunk_typed buf body clen total_uncomp max_uncomp = -4) ∧
      (0 ≤ vp → Int.fmod vp 4294967296 ≤ 65536 →
        Int.fmod vp 4294967296 > max_uncomp - total_uncomp →
        snappy_checked_validate_comp_chunk_typed buf body clen total_uncomp max_uncomp = -7)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    unfold snappy_checked_validate_comp_chunk_typed
    simp only [hlt, ↓reduceDIte]
  · intro h4 hlt5
    unfold snappy_checked_validate_comp_chunk_typed
    simp only [show ¬ (clen < 4) by omega, hlt5, ↓reduceDIte]
  · intro h5
    refine ⟨?_, ?_, ?_⟩
    · intro hvp
      unfold snappy_checked_validate_comp_chunk_typed
      simp only [show ¬ (clen < 4) by omega, show ¬ (clen < 5) by omega, hvp, ↓reduceDIte]
    · intro hvp hgt
      unfold snappy_checked_validate_comp_chunk_typed
      simp only [show ¬ (clen < 4) by omega, show ¬ (clen < 5) by omega,
                 show ¬ (snappy_checked_parse_varint_u32_typed buf (body + 4) (body + clen) < 0) by omega,
                 hgt, ↓reduceDIte]
    · intro hvp hle hgt
      unfold snappy_checked_validate_comp_chunk_typed
      simp only [show ¬ (clen < 4) by omega, show ¬ (clen < 5) by omega,
                 show ¬ (snappy_checked_parse_varint_u32_typed buf (body + 4) (body + clen) < 0) by omega,
                 show ¬ (Int.fmod (snappy_checked_parse_varint_u32_typed buf (body + 4) (body + clen)) 4294967296 > 65536) by omega,
                 hgt, ↓reduceDIte]

/-- 12. Universal `0x01` Uncompressed Data chunk validator (`validate-uncomp-chunk`):
    `clen < 4`, `clen - 4 > 65536`, or `clen - 4 > max_uncomp - total_uncomp` -> `-7`;
    masked CRC-32C mismatch when `FLAG-VERIFY-UNCOMP-CRC` (bit 2) is set -> `-8`;
    otherwise returns exact `clen - 4`. -/
theorem snappy_validate_uncomp_chunk_universal (buf : List Int)
    (body clen flags total_uncomp max_uncomp : Int) :
    (clen < 4 ∨ clen - 4 > 65536 ∨ clen - 4 > max_uncomp - total_uncomp →
      snappy_checked_validate_uncomp_chunk_typed buf body clen flags total_uncomp max_uncomp = -7) ∧
    (4 ≤ clen → clen - 4 ≤ 65536 → clen - 4 ≤ max_uncomp - total_uncomp →
      (snappy_checked_flag_set_p_typed flags 2 = true →
        snappy_checked_get_le32_typed buf body ≠
          snappy_checked_snappy_mask_crc32c_typed
            (snappy_checked_snappy_crc32c_typed buf (body + 4) (clen - 4)) →
        snappy_checked_validate_uncomp_chunk_typed buf body clen flags total_uncomp max_uncomp = -8) ∧
      ((snappy_checked_flag_set_p_typed flags 2 = false ∨
        snappy_checked_get_le32_typed buf body =
          snappy_checked_snappy_mask_crc32c_typed
            (snappy_checked_snappy_crc32c_typed buf (body + 4) (clen - 4))) →
        snappy_checked_validate_uncomp_chunk_typed buf body clen flags total_uncomp max_uncomp =
          clen - 4)) := by
  refine ⟨?_, ?_⟩
  · intro hbad
    unfold snappy_checked_validate_uncomp_chunk_typed
    rcases hbad with h | h | h
    · simp only [h, ↓reduceDIte]
    · by_cases h4 : clen < 4
      · simp only [h4, ↓reduceDIte]
      · simp only [h4, h, ↓reduceDIte]
    · by_cases h4 : clen < 4
      · simp only [h4, ↓reduceDIte]
      · by_cases h64 : clen - 4 > 65536
        · simp only [h4, h64, ↓reduceDIte]
        · simp only [h4, h64, h, ↓reduceDIte]
  · intro h4 h64 hcap
    refine ⟨?_, ?_⟩
    · intro hf hne
      unfold snappy_checked_validate_uncomp_chunk_typed
      simp only [show ¬ (clen < 4) by omega, show ¬ (clen - 4 > 65536) by omega,
                 show ¬ (clen - 4 > max_uncomp - total_uncomp) by omega,
                 hf, hne, decide_false, Bool.not_false, ↓reduceDIte]
    · intro hok
      unfold snappy_checked_validate_uncomp_chunk_typed
      simp only [show ¬ (clen < 4) by omega, show ¬ (clen - 4 > 65536) by omega,
                 show ¬ (clen - 4 > max_uncomp - total_uncomp) by omega, ↓reduceDIte]
      rcases hok with hnf | heq
      · simp only [hnf, Bool.false_eq_true, ↓reduceDIte]
      · by_cases hf : snappy_checked_flag_set_p_typed flags 2 = true
        · simp only [hf, heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
        · simp only [hf, Bool.false_eq_true, ↓reduceDIte]

/-- 13. Universal framing chunk dispatcher (`step-frame-chunk`):
    `0x00` -> compressed chunk, `0x01` -> uncompressed chunk,
    `0xFF` -> repeated Stream ID (`-3` unless bit 1 set, `clen = 6`, and valid magic),
    `0x80..0xFE` (skippable & padding) -> `-9` if bit 4 set else `0`,
    reserved unskippable `0x02..0x7F` (and `< 0`) -> `-3`. -/
theorem snappy_step_frame_chunk_dispatch_universal (buf : List Int)
    (cur ctype clen flags total_uncomp max_uncomp : Int) :
    (ctype = 0 →
      snappy_checked_step_frame_chunk_typed buf cur ctype clen flags total_uncomp max_uncomp =
        snappy_checked_validate_comp_chunk_typed buf (cur + 4) clen total_uncomp max_uncomp) ∧
    (ctype = 1 →
      snappy_checked_step_frame_chunk_typed buf cur ctype clen flags total_uncomp max_uncomp =
        snappy_checked_validate_uncomp_chunk_typed buf (cur + 4) clen flags total_uncomp max_uncomp) ∧
    (ctype = 255 →
      ((snappy_checked_flag_set_p_typed flags 1 = false ∨ clen ≠ 6 ∨
        snappy_checked_stream_id_at_p_typed buf cur = false) →
        snappy_checked_step_frame_chunk_typed buf cur ctype clen flags total_uncomp max_uncomp = -3) ∧
      (snappy_checked_flag_set_p_typed flags 1 = true → clen = 6 →
        snappy_checked_stream_id_at_p_typed buf cur = true →
        snappy_checked_step_frame_chunk_typed buf cur ctype clen flags total_uncomp max_uncomp = 0)) ∧
    (128 ≤ ctype → ctype < 255 →
      (snappy_checked_flag_set_p_typed flags 4 = true →
        snappy_checked_step_frame_chunk_typed buf cur ctype clen flags total_uncomp max_uncomp = -9) ∧
      (snappy_checked_flag_set_p_typed flags 4 = false →
        snappy_checked_step_frame_chunk_typed buf cur ctype clen flags total_uncomp max_uncomp = 0)) ∧
    (2 ≤ ctype → ctype < 128 →
      snappy_checked_step_frame_chunk_typed buf cur ctype clen flags total_uncomp max_uncomp = -3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0; subst h0
    unfold snappy_checked_step_frame_chunk_typed; simp
  · intro h1; subst h1
    unfold snappy_checked_step_frame_chunk_typed; simp
  · intro h255; subst h255
    refine ⟨?_, ?_⟩
    · intro hbad
      unfold snappy_checked_step_frame_chunk_typed
      simp only [show ¬ ((255 : Int) = 0) by omega, show ¬ ((255 : Int) = 1) by omega, ↓reduceDIte]
      rcases hbad with hf | hc | hs
      · simp only [hf, Bool.not_false, ↓reduceDIte]
      · by_cases hf1 : snappy_checked_flag_set_p_typed flags 1 = true
        · simp only [hf1, Bool.not_true, Bool.false_eq_true, hc, decide_false, Bool.not_false, ↓reduceDIte]
        · simp only [Bool.eq_false_iff.mpr hf1, Bool.not_false, ↓reduceDIte]
      · by_cases hf1 : snappy_checked_flag_set_p_typed flags 1 = true
        · by_cases hc6 : clen = 6
          · simp only [hf1, hc6, hs, Bool.not_true, Bool.false_eq_true, decide_true, Bool.not_false, ↓reduceDIte]
          · simp only [hf1, hc6, Bool.not_true, Bool.false_eq_true, decide_false, Bool.not_false, ↓reduceDIte]
        · simp only [Bool.eq_false_iff.mpr hf1, Bool.not_false, ↓reduceDIte]
    · intro hf1 hc6 hs
      unfold snappy_checked_step_frame_chunk_typed
      simp only [show ¬ ((255 : Int) = 0) by omega, show ¬ ((255 : Int) = 1) by omega,
                 hf1, hc6, hs, Bool.not_true, Bool.false_eq_true, decide_true, ↓reduceDIte]
  · intro h128 h255
    refine ⟨?_, ?_⟩
    · intro hf4
      unfold snappy_checked_step_frame_chunk_typed
      simp only [show ¬ (ctype = 0) by omega, show ¬ (ctype = 1) by omega,
                 show ¬ (ctype = 255) by omega, show ctype ≥ 128 by omega, hf4, ↓reduceDIte]
    · intro hf4
      unfold snappy_checked_step_frame_chunk_typed
      simp only [show ¬ (ctype = 0) by omega, show ¬ (ctype = 1) by omega,
                 show ¬ (ctype = 255) by omega, show ctype ≥ 128 by omega,
                 hf4, Bool.false_eq_true, ↓reduceDIte]
  · intro h2 h128
    unfold snappy_checked_step_frame_chunk_typed
    simp only [show ¬ (ctype = 0) by omega, show ¬ (ctype = 1) by omega,
               show ¬ (ctype = 255) by omega, show ¬ (ctype ≥ 128) by omega, ↓reduceDIte]

/-- 14. Universal `snappy-validate-frame-into` entry guards:
    undersized `meta` (`< 10` slots) clears all slots to `-1`;
    bad bounds, invalid flags (`∉ 0..15`), `max_uncomp < 0`, or `max_chunks ∉ 1..1000000` -> `-1`;
    missing/invalid 10-byte Stream Identifier magic -> `-2`. -/
theorem snappy_validate_frame_into_guards_universal (buf mt : List Int)
    (pos end_v flags max_uncomp max_chunks : Int) :
    (aI64VecLenTyped mt < 10 →
      let out := snappy_checked_snappy_validate_frame_into_typed
                   buf pos end_v flags max_uncomp max_chunks mt
      aI64VecLenTyped out = aI64VecLenTyped mt ∧
      ∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt → aI64VecRefTyped out j = -1) ∧
    (10 ≤ aI64VecLenTyped mt →
      ((snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = false ∨
        snappy_checked_snappy_flags_valid_p_typed flags = false ∨
        max_uncomp < 0 ∨ max_chunks < 1 ∨ max_chunks > 1000000) →
        snappy_checked_snappy_validate_frame_into_typed
          buf pos end_v flags max_uncomp max_chunks mt =
          snappy_checked_meta_fail_typed mt (-1)) ∧
      (snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true →
        snappy_checked_snappy_flags_valid_p_typed flags = true →
        0 ≤ max_uncomp → 1 ≤ max_chunks → max_chunks ≤ 1000000 →
        snappy_checked_snappy_has_frame_magic_p_typed buf pos end_v = false →
        snappy_checked_snappy_validate_frame_into_typed
          buf pos end_v flags max_uncomp max_chunks mt =
          snappy_checked_meta_fail_typed mt (-2))) := by
  refine ⟨?_, ?_⟩
  · intro hlt
    dsimp only
    unfold snappy_checked_snappy_validate_frame_into_typed
    simp only [hlt, ↓reduceDIte]
    exact ⟨clear_short_meta_len mt, clear_short_meta_ref mt⟩
  · intro hm
    refine ⟨?_, ?_⟩
    · intro hbad
      unfold snappy_checked_snappy_validate_frame_into_typed
      simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
      have hcond :
          (if _h : (!snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) = true then true
           else if _h : (!snappy_checked_snappy_flags_valid_p_typed flags) = true then true
           else if _h : max_uncomp < 0 then true
           else if _h : max_chunks < 1 then true
           else decide (max_chunks > 1000000)) = true := by
        rcases hbad with h | h | h | h | h
        · simp only [h, Bool.not_false, ↓reduceDIte]
        · by_cases h1 : snappy_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true
          · simp only [h1, h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceDIte]
          · simp only [Bool.eq_false_iff.mpr h1, Bool.not_false, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          simp only [h, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          simp only [h, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          simp only [decide_eq_true_eq]; exact h
      simp only [hcond, ↓reduceDIte]
    · intro hcb hf hmu hmc1 hmc2 hnm
      unfold snappy_checked_snappy_validate_frame_into_typed
      simp only [show ¬ (aI64VecLenTyped mt < 10) by omega,
                 hcb, hf, hnm, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                 show ¬ (max_uncomp < 0) by omega, show ¬ (max_chunks < 1) by omega,
                 show decide (max_chunks > 1000000) = false by simp; omega, ↓reduceDIte]

/-- 15. Universal `scan-frame-chunks` terminal, empty-stream (`-10`), truncated-header (`-3`),
    chunk-cap (`-7`), and truncated-body (`-3`) invariants. -/
theorem snappy_scan_frame_chunks_terminal_and_bounds_universal (buf mt : List Int)
    (cur end_v flags max_uncomp max_chunks total_uncomp chunks dchunks cchunks uchunks
      schunks sids tags rem : Int) (hrem : rem ≥ 0) :
    (cur ≥ end_v →
      (dchunks = 0 → snappy_checked_flag_set_p_typed flags 8 = true →
        snappy_checked_scan_frame_chunks_typed buf cur end_v flags max_uncomp max_chunks
          total_uncomp chunks dchunks cchunks uchunks schunks sids tags mt rem hrem =
          snappy_checked_meta_fail_typed mt (-10)) ∧
      ((dchunks ≠ 0 ∨ snappy_checked_flag_set_p_typed flags 8 = false) →
        snappy_checked_scan_frame_chunks_typed buf cur end_v flags max_uncomp max_chunks
          total_uncomp chunks dchunks cchunks uchunks schunks sids tags mt rem hrem =
          snappy_checked_meta_write_typed mt end_v 1 total_uncomp chunks dchunks cchunks
            uchunks schunks sids tags)) ∧
    (cur < end_v →
      (rem ≤ 0 →
        snappy_checked_scan_frame_chunks_typed buf cur end_v flags max_uncomp max_chunks
          total_uncomp chunks dchunks cchunks uchunks schunks sids tags mt rem hrem =
          snappy_checked_meta_fail_typed mt (-7)) ∧
      (rem > 0 → end_v - cur < 4 →
        snappy_checked_scan_frame_chunks_typed buf cur end_v flags max_uncomp max_chunks
          total_uncomp chunks dchunks cchunks uchunks schunks sids tags mt rem hrem =
          snappy_checked_meta_fail_typed mt (-3)) ∧
      (rem > 0 → 4 ≤ end_v - cur → chunks ≥ max_chunks →
        snappy_checked_scan_frame_chunks_typed buf cur end_v flags max_uncomp max_chunks
          total_uncomp chunks dchunks cchunks uchunks schunks sids tags mt rem hrem =
          snappy_checked_meta_fail_typed mt (-7)) ∧
      (rem > 0 → 4 ≤ end_v - cur → chunks < max_chunks →
        snappy_checked_get_le24_typed buf (cur + 1) > end_v - (cur + 4) →
        snappy_checked_scan_frame_chunks_typed buf cur end_v flags max_uncomp max_chunks
          total_uncomp chunks dchunks cchunks uchunks schunks sids tags mt rem hrem =
          snappy_checked_meta_fail_typed mt (-3))) := by
  refine ⟨?_, ?_⟩
  · intro hge
    refine ⟨?_, ?_⟩
    · intro hd hf8
      unfold snappy_checked_scan_frame_chunks_typed
      simp only [hge, hd, hf8, ↓reduceDIte]
    · intro hok
      unfold snappy_checked_scan_frame_chunks_typed
      simp only [hge, ↓reduceDIte]
      rcases hok with hne | hnf8
      · simp only [hne, Bool.false_eq_true, ↓reduceDIte]
      · by_cases hd : dchunks = 0
        · simp only [hd, hnf8, Bool.false_eq_true, ↓reduceDIte]
        · simp only [hd, Bool.false_eq_true, ↓reduceDIte]
  · intro hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hr0
      unfold snappy_checked_scan_frame_chunks_typed
      simp only [show ¬ (cur ≥ end_v) by omega, hr0, ↓reduceDIte]
    · intro hrp h4
      unfold snappy_checked_scan_frame_chunks_typed
      simp only [show ¬ (cur ≥ end_v) by omega, show ¬ (rem ≤ 0) by omega, h4, ↓reduceDIte]
    · intro hrp h4 hmc
      unfold snappy_checked_scan_frame_chunks_typed
      simp only [show ¬ (cur ≥ end_v) by omega, show ¬ (rem ≤ 0) by omega,
                 show ¬ (end_v - cur < 4) by omega, hmc, ↓reduceDIte]
    · intro hrp h4 hmc htrunc
      unfold snappy_checked_scan_frame_chunks_typed
      simp only [show ¬ (cur ≥ end_v) by omega, show ¬ (rem ≤ 0) by omega,
                 show ¬ (end_v - cur < 4) by omega, show ¬ (chunks ≥ max_chunks) by omega,
                 htrunc, ↓reduceDIte]

/-! ## Section 5: Canonical Framing Encoder, Round-Trip, Canary & Wrappers (Theorems 16-20) -/

private theorem aFxAndInt_255_eq_mod (v : Int) (hv0 : 0 ≤ v) (hv1 : v < 4294967296) :
    aFxAndInt v 255 = v % 256 := by
  unfold aFxAndInt
  have hvlt : v < aFxModVal := by unfold aFxModVal; omega
  have hmodv : Int.emod v aFxModVal = v := Int.emod_eq_of_lt hv0 hvlt
  have h255 : (Int.emod (255 : Int) aFxModVal).toNat = 255 := by decide
  rw [hmodv, h255]
  have hand : v.toNat &&& 255 = v.toNat % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod v.toNat 8
  rw [hand, Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

private theorem int_two_pow_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Int.pow_succ]; omega

private theorem aFxShrInt_eq_div (v : Int) (k : Nat) (hv0 : 0 ≤ v) (hv1 : v < 4294967296)
    (hk : k ≤ 24) :
    aFxShrInt v (k : Int) = v / (2 ^ k : Int) := by
  unfold aFxShrInt
  have hvlt : v < aFxHalf := by unfold aFxHalf; omega
  have hvw : aFxWrap v = v := fxWrap_of_nonneg v hv0 hvlt
  have hkw : aFxWrap (k : Int) = (k : Int) :=
    fxWrap_of_nonneg (k : Int) (by omega) (by unfold aFxHalf; omega)
  have hks : (Int.emod (k : Int) 64).toNat = k := by
    have : Int.emod (k : Int) 64 = (k : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]; omega
  rw [hvw, hkw, hks]; dsimp only
  have hpow_pos : (0 : Int) < (2 : Int) ^ k := int_two_pow_pos k
  simp only [Int.fdiv_eq_ediv, show (0 : Int) ≤ (2 : Int) ^ k ∨ (2 : Int) ^ k ∣ v from Or.inl (by omega),
             ↓reduceIte, Int.sub_zero]
  have hq0 : 0 ≤ v / (2 : Int) ^ k := Int.ediv_nonneg hv0 (by omega)
  have hq1 : v / (2 : Int) ^ k ≤ v := Int.ediv_le_self _ hv0
  exact fxWrap_of_nonneg _ hq0 (by unfold aFxHalf at *; omega)

private theorem put_le24_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (snappy_checked_put_le24_typed dst p v) = aU8VecLenTyped dst := by
  unfold snappy_checked_put_le24_typed
  repeat rw [put_u8_len]

private theorem put_le24_get_ne (dst : List Int) (p v j : Int) (h : j < p ∨ p + 3 ≤ j) :
    snappy_checked_get_u8_typed (snappy_checked_put_le24_typed dst p v) j =
      snappy_checked_get_u8_typed dst j := by
  unfold snappy_checked_put_le24_typed
  repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_le24_put_le24 (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp3 : p + 3 ≤ aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v < 16777216) :
    snappy_checked_get_le24_typed (snappy_checked_put_le24_typed dst p v) p = v := by
  have hb0 := aFxAndInt_255_bounds v
  have hb1 := aFxAndInt_255_bounds (aFxShrInt v 8)
  have hb2 := aFxAndInt_255_bounds (aFxShrInt v 16)
  have hv32 : v < 4294967296 := by omega
  have h0 : aFxAndInt v 255 = v % 256 := aFxAndInt_255_eq_mod v hv0 hv32
  have h1 : aFxAndInt (aFxShrInt v 8) 255 = (v / 256) % 256 := by
    rw [show (8 : Int) = ((8 : Nat) : Int) from rfl, aFxShrInt_eq_div v 8 hv0 hv32 (by omega)]
    exact aFxAndInt_255_eq_mod (v / 256) (by omega) (by omega)
  have h2 : aFxAndInt (aFxShrInt v 16) 255 = (v / 65536) % 256 := by
    rw [show (16 : Int) = ((16 : Nat) : Int) from rfl, aFxShrInt_eq_div v 16 hv0 hv32 (by omega)]
    exact aFxAndInt_255_eq_mod (v / 65536) (by omega) (by omega)
  unfold snappy_checked_get_le24_typed snappy_checked_put_le24_typed
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by omega) (by omega) (by omega)]
  rw [get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len]; omega) (by omega) (by omega)]
  rw [get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len]; omega) (by omega) (by omega)]
  rw [h0, h1, h2]; omega

private theorem put_le32_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (snappy_checked_put_le32_typed dst p v) = aU8VecLenTyped dst := by
  unfold snappy_checked_put_le32_typed
  repeat rw [put_u8_len]

private theorem put_le32_get_ne (dst : List Int) (p v j : Int) (h : j < p ∨ p + 4 ≤ j) :
    snappy_checked_get_u8_typed (snappy_checked_put_le32_typed dst p v) j =
      snappy_checked_get_u8_typed dst j := by
  unfold snappy_checked_put_le32_typed
  repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_le32_put_le32 (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp4 : p + 4 ≤ aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v < 4294967296) :
    snappy_checked_get_le32_typed (snappy_checked_put_le32_typed dst p v) p = v := by
  have hb0 := aFxAndInt_255_bounds v
  have hb1 := aFxAndInt_255_bounds (aFxShrInt v 8)
  have hb2 := aFxAndInt_255_bounds (aFxShrInt v 16)
  have hb3 := aFxAndInt_255_bounds (aFxShrInt v 24)
  have h0 : aFxAndInt v 255 = v % 256 := aFxAndInt_255_eq_mod v hv0 hv1
  have h1 : aFxAndInt (aFxShrInt v 8) 255 = (v / 256) % 256 := by
    rw [show (8 : Int) = ((8 : Nat) : Int) from rfl, aFxShrInt_eq_div v 8 hv0 hv1 (by omega)]
    exact aFxAndInt_255_eq_mod (v / 256) (by omega) (by omega)
  have h2 : aFxAndInt (aFxShrInt v 16) 255 = (v / 65536) % 256 := by
    rw [show (16 : Int) = ((16 : Nat) : Int) from rfl, aFxShrInt_eq_div v 16 hv0 hv1 (by omega)]
    exact aFxAndInt_255_eq_mod (v / 65536) (by omega) (by omega)
  have h3 : aFxAndInt (aFxShrInt v 24) 255 = (v / 16777216) % 256 := by
    rw [show (24 : Int) = ((24 : Nat) : Int) from rfl, aFxShrInt_eq_div v 24 hv0 hv1 (by omega)]
    exact aFxAndInt_255_eq_mod (v / 16777216) (by omega) (by omega)
  unfold snappy_checked_get_le32_typed snappy_checked_put_le32_typed
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by omega) (by omega) (by omega)]
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len]; omega) (by omega) (by omega)]
  rw [get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len]; omega) (by omega) (by omega)]
  rw [get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len, put_u8_len]; omega) (by omega) (by omega)]
  rw [h0, h1, h2, h3]; omega

private theorem write_stream_id_len (dst : List Int) (wp : Int) :
    aU8VecLenTyped (snappy_checked_write_stream_id_typed dst wp) = aU8VecLenTyped dst := by
  unfold snappy_checked_write_stream_id_typed
  repeat rw [put_u8_len]

private theorem write_stream_id_get_ne (dst : List Int) (wp j : Int) (h : j < wp ∨ wp + 10 ≤ j) :
    snappy_checked_get_u8_typed (snappy_checked_write_stream_id_typed dst wp) j =
      snappy_checked_get_u8_typed dst j := by
  unfold snappy_checked_write_stream_id_typed
  repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem write_stream_id_stream_id_at (dst : List Int) (wp : Int)
    (hwp0 : 0 ≤ wp) (hwp10 : wp + 10 ≤ aU8VecLenTyped dst) :
    snappy_checked_stream_id_at_p_typed (snappy_checked_write_stream_id_typed dst wp) wp = true := by
  unfold snappy_checked_stream_id_at_p_typed snappy_checked_write_stream_id_typed
  have h0 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      wp = 255 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by omega) (by omega) (by omega)
  have h1 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 1) = 6 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  have h2 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 2) = 0 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  have h3 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 3) = 0 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  have h4 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 4) = 115 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  have h5 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 5) = 78 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  have h6 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 6) = 97 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  have h7 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 7) = 80 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  have h8 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 8) = 112 := by
    repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  have h9 : snappy_checked_get_u8_typed
      (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
        (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
          (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed (snappy_checked_put_u8_typed
            (snappy_checked_put_u8_typed dst wp 255) (wp + 1) 6) (wp + 2) 0) (wp + 3) 0)
            (wp + 4) 115) (wp + 5) 78) (wp + 6) 97) (wp + 7) 80) (wp + 8) 112) (wp + 9) 89)
      (wp + 9) = 89 := by
    exact get_u8_put_u8_same _ _ _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, decide_true, ↓reduceDIte]

private theorem copy_u8_loop_len (dst : List Int) (doff : Int) (src : List Int)
    (soff i n rem : Int) (hrem : rem ≥ 0) :
    aU8VecLenTyped (snappy_checked_copy_u8_loop_typed dst doff src soff i n rem hrem) =
      aU8VecLenTyped dst := by
  fun_induction snappy_checked_copy_u8_loop_typed dst doff src soff i n rem hrem
  · rfl
  · rfl
  · rename_i ih; rw [ih, put_u8_len]

private theorem copy_u8_loop_get_ne (dst : List Int) (doff : Int) (src : List Int)
    (soff i n rem : Int) (hrem : rem ≥ 0) (j : Int) (hj : j < doff + i ∨ doff + n ≤ j) :
    snappy_checked_get_u8_typed (snappy_checked_copy_u8_loop_typed dst doff src soff i n rem hrem) j =
      snappy_checked_get_u8_typed dst j := by
  fun_induction snappy_checked_copy_u8_loop_typed dst doff src soff i n rem hrem
  · rfl
  · rfl
  · rename_i dst1 i1 rem1 hrem1 _ _ ih
    rw [ih (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem copy_u8_loop_get_in (dst : List Int) (doff : Int) (src : List Int)
    (soff i n rem : Int) (hrem : rem ≥ 0) (k : Int)
    (hrem_ge : n - i ≤ rem) (hk0 : i ≤ k) (hk1 : k < n)
    (hd0 : 0 ≤ doff + i) (hd1 : doff + n ≤ aU8VecLenTyped dst) :
    snappy_checked_get_u8_typed (snappy_checked_copy_u8_loop_typed dst doff src soff i n rem hrem)
      (doff + k) = snappy_checked_get_u8_typed src (soff + k) := by
  fun_induction snappy_checked_copy_u8_loop_typed dst doff src soff i n rem hrem
  · omega
  · omega
  · rename_i dst1 i1 rem1 hrem1 _ _ ih
    by_cases hkeq : k = i1
    · subst hkeq
      rw [copy_u8_loop_get_ne _ _ _ _ _ _ _ _ _ (Or.inl (by omega))]
      have hb := get_u8_bounds src (soff + k)
      exact get_u8_put_u8_same _ _ _ (by omega) (by omega) hb.1 (by omega)
    · exact ih (by omega) (by omega) (by omega) (by rw [put_u8_len]; omega)

private theorem crc32c_loop_congr (b1 b2 : List Int) (i1 i2 end1 end2 c rem : Int)
    (hrem : rem ≥ 0) (hlen : end1 - i1 = end2 - i2)
    (hagree : ∀ k : Int, 0 ≤ k → k < end1 - i1 →
      snappy_checked_get_u8_typed b1 (i1 + k) = snappy_checked_get_u8_typed b2 (i2 + k)) :
    snappy_checked_crc32c_loop_typed b1 i1 end1 c rem hrem =
      snappy_checked_crc32c_loop_typed b2 i2 end2 c rem hrem := by
  fun_induction snappy_checked_crc32c_loop_typed b1 i1 end1 c rem hrem generalizing i2 end2
  · rename_i i1_1 c1 rem1 hrem1 hge
    unfold snappy_checked_crc32c_loop_typed
    simp only [show i2 ≥ end2 by omega, ↓reduceDIte]
  · rename_i i1_1 c1 rem1 hrem1 hlt hr0
    unfold snappy_checked_crc32c_loop_typed
    simp only [show ¬ (i2 ≥ end2) by omega, hr0, ↓reduceDIte]
  · rename_i i1_1 c1 rem1 hrem1 hlt hrp ih
    have hrhs : snappy_checked_crc32c_loop_typed b2 i2 end2 c1 rem1 hrem1 =
        snappy_checked_crc32c_loop_typed b2 (i2 + 1) end2
          (snappy_checked_crc32c_step_typed c1 (snappy_checked_get_u8_typed b2 i2)) (rem1 - 1) (by omega) := by
      rw [snappy_checked_crc32c_loop_typed]
      simp only [show ¬ (i2 ≥ end2) by omega, show ¬ (rem1 ≤ 0) by omega, ↓reduceDIte]
    have h0 := hagree 0 (by omega) (by omega)
    rw [Int.add_zero, Int.add_zero] at h0
    rw [hrhs, ← h0]
    exact ih (i2 + 1) end2 (by omega) (fun k hk0 hk1 => by
      rw [show i1_1 + 1 + k = i1_1 + (k + 1) by omega,
          show i2 + 1 + k = i2 + (k + 1) by omega]
      exact hagree (k + 1) (by omega) (by omega))

/-- 16. Universal `snappy-encode-frame-size` and `snappy-encode-frame-check`
    characterization covering invalid args (`-1`), undersized `dst` (`-12`),
    empty payload (`10 B`), and single-chunk `1..65536 B` (`18 + src_len B`). -/
theorem snappy_encode_frame_size_and_check_universal (src_len dst_len wp : Int) :
    ((src_len < 0 ∨ src_len > 67108864) →
      snappy_checked_snappy_encode_frame_size_typed src_len = -1) ∧
    (snappy_checked_snappy_encode_frame_size_typed 0 = 10) ∧
    (1 ≤ src_len → src_len ≤ 65536 →
      snappy_checked_snappy_encode_frame_size_typed src_len = 18 + src_len) ∧
    ((snappy_checked_snappy_encode_frame_size_typed src_len < 0 ∨
      dst_len < 0 ∨ wp < 0 ∨ wp > dst_len) →
      snappy_checked_snappy_encode_frame_check_typed src_len dst_len wp = -1) ∧
    (0 ≤ snappy_checked_snappy_encode_frame_size_typed src_len →
      0 ≤ dst_len → 0 ≤ wp → wp ≤ dst_len →
      (dst_len - wp < snappy_checked_snappy_encode_frame_size_typed src_len →
        snappy_checked_snappy_encode_frame_check_typed src_len dst_len wp = -12) ∧
      (snappy_checked_snappy_encode_frame_size_typed src_len ≤ dst_len - wp →
        snappy_checked_snappy_encode_frame_check_typed src_len dst_len wp =
          snappy_checked_snappy_encode_frame_size_typed src_len)) := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro hbad
    unfold snappy_checked_snappy_encode_frame_size_typed
    have hcond : (decide (src_len < 0) || decide (src_len > 67108864)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
    simp only [hcond, ↓reduceDIte]
  · intro h1 h64
    unfold snappy_checked_snappy_encode_frame_size_typed
    have hcond : (decide (src_len < 0) || decide (src_len > 67108864)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, show ¬ (src_len = 0) by omega, ↓reduceDIte]
    unfold snappy_checked_div_pos_typed
    simp only [show ¬ ((65536 : Int) ≤ 0) by omega, ↓reduceDIte]
    have hdiv : Int.fdiv (src_len - 1) 65536 = 0 := by
      rw [Int.fdiv_eq_ediv]; omega
    rw [hdiv]; omega
  · intro hbad
    unfold snappy_checked_snappy_encode_frame_check_typed
    have hcond : (((decide (snappy_checked_snappy_encode_frame_size_typed src_len < 0) ||
                    decide (dst_len < 0)) || decide (wp < 0)) || decide (wp > dst_len)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hbad with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [hcond, ↓reduceDIte]
  · intro hsz hd hwp hle
    have hcond : (((decide (snappy_checked_snappy_encode_frame_size_typed src_len < 0) ||
                    decide (dst_len < 0)) || decide (wp < 0)) || decide (wp > dst_len)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    refine ⟨?_, ?_⟩
    · intro hlt
      unfold snappy_checked_snappy_encode_frame_check_typed
      simp only [hcond, Bool.false_eq_true, hlt, ↓reduceDIte]
    · intro hge
      unfold snappy_checked_snappy_encode_frame_check_typed
      simp only [hcond, Bool.false_eq_true,
                 show ¬ (dst_len - wp < snappy_checked_snappy_encode_frame_size_typed src_len) by omega,
                 ↓reduceDIte]

/-- 17. Universal untouched-destination guarantee: `snappy-encode-frame-into` leaves `dst`
    completely unmodified on any invalid span (`-1`) or undersized destination (`-12`). -/
theorem snappy_encode_frame_into_error_untouched_universal (src dst : List Int)
    (src_off src_len wp : Int) :
    (snappy_checked_check_span_typed (aU8VecLenTyped src) src_off src_len = false ∨
     snappy_checked_snappy_encode_frame_check_typed src_len (aU8VecLenTyped dst) wp < 0) →
    snappy_checked_snappy_encode_frame_into_typed src src_off src_len dst wp = dst := by
  intro hbad
  unfold snappy_checked_snappy_encode_frame_into_typed
  rcases hbad with hsp | hchk
  · simp only [hsp, Bool.not_false, ↓reduceDIte]
  · by_cases hsp : snappy_checked_check_span_typed (aU8VecLenTyped src) src_off src_len = true
    · simp only [hsp, Bool.not_true, Bool.false_eq_true, hchk, decide_true, ↓reduceDIte]
    · simp only [Bool.eq_false_iff.mpr hsp, Bool.not_false, ↓reduceDIte]

/-- 18. Universal empty-payload (`src_len = 0`) framing encoder round-trip and canary preservation:
    writes exact 10-byte Stream Identifier at `[wp..wp+10)`, leaves every byte outside
    `[wp..wp+10)` unchanged, and validates cleanly whenever `FLAG-FORBID-EMPTY-STREAM` is unset. -/
theorem snappy_encode_frame_into_empty_roundtrip_universal (src dst mt : List Int)
    (src_off wp flags max_uncomp max_chunks : Int)
    (hs0 : 0 ≤ src_off) (hs1 : src_off ≤ aU8VecLenTyped src)
    (hwp0 : 0 ≤ wp) (hwp10 : wp + 10 ≤ aU8VecLenTyped dst)
    (hm : 10 ≤ aI64VecLenTyped mt)
    (hf0 : 0 ≤ flags) (hf15 : flags ≤ 15) (hnf8 : snappy_checked_flag_set_p_typed flags 8 = false)
    (hmu : 0 ≤ max_uncomp) (hmc1 : 1 ≤ max_chunks) (hmc2 : max_chunks ≤ 1000000) :
    let out := snappy_checked_snappy_encode_frame_into_typed src src_off 0 dst wp
    aU8VecLenTyped out = aU8VecLenTyped dst ∧
    (∀ j : Int, j < wp ∨ wp + 10 ≤ j →
      snappy_checked_get_u8_typed out j = snappy_checked_get_u8_typed dst j) ∧
    snappy_checked_snappy_validate_frame_into_typed out wp (wp + 10) flags max_uncomp max_chunks mt =
      snappy_checked_meta_write_typed mt (wp + 10) 1 0 1 0 0 0 0 1 0 ∧
    snappy_checked_snappy_validate_typed out wp (wp + 10) flags max_uncomp max_chunks = wp + 10 ∧
    snappy_checked_snappy_valid_p_typed out wp (wp + 10) flags max_uncomp max_chunks = true := by
  have hslen := u8Len_nonneg src
  have hdlen := u8Len_nonneg dst
  have hsp : snappy_checked_check_span_typed (aU8VecLenTyped src) src_off 0 = true :=
    (check_span_iff (aU8VecLenTyped src) src_off 0).mpr ⟨hslen, hs0, hs1, by omega, by omega⟩
  have hchk : snappy_checked_snappy_encode_frame_check_typed 0 (aU8VecLenTyped dst) wp = 10 := by
    have h := (snappy_encode_frame_size_and_check_universal 0 (aU8VecLenTyped dst) wp).2.2.2.2
      (by decide) hdlen hwp0 (by omega)
    exact h.2 (by rw [(snappy_encode_frame_size_and_check_universal 0 (aU8VecLenTyped dst) wp).2.1]; omega)
  have hout : snappy_checked_snappy_encode_frame_into_typed src src_off 0 dst wp =
      snappy_checked_write_stream_id_typed dst wp := by
    unfold snappy_checked_snappy_encode_frame_into_typed
    simp only [hsp, hchk, Bool.not_true, Bool.false_eq_true,
               show decide ((10 : Int) < 0) = false by decide, ↓reduceDIte]
    unfold snappy_checked_write_uncomp_chunks_typed
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
  dsimp only
  rw [hout]
  have hlen_out : aU8VecLenTyped (snappy_checked_write_stream_id_typed dst wp) = aU8VecLenTyped dst :=
    write_stream_id_len dst wp
  have hcb : snappy_checked_check_bounds_typed
      (aU8VecLenTyped (snappy_checked_write_stream_id_typed dst wp)) wp (wp + 10) = true :=
    (check_bounds_iff _ _ _).mpr ⟨by rw [hlen_out]; omega, hwp0, by omega, by rw [hlen_out]; omega⟩
  have hfv : snappy_checked_snappy_flags_valid_p_typed flags = true :=
    (snappy_flags_valid_iff_universal flags).1.mpr ⟨hf0, hf15⟩
  have hmag : snappy_checked_snappy_has_frame_magic_p_typed
      (snappy_checked_write_stream_id_typed dst wp) wp (wp + 10) = true := by
    unfold snappy_checked_snappy_has_frame_magic_p_typed
    rw [hcb]
    simp only [Bool.not_true, Bool.false_or, show decide (wp + 10 - wp < 10) = false by simp; omega,
               Bool.false_eq_true, ↓reduceDIte]
    exact write_stream_id_stream_id_at dst wp hwp0 hwp10
  have hval : ∀ (m : List Int), 10 ≤ aI64VecLenTyped m →
      snappy_checked_snappy_validate_frame_into_typed
        (snappy_checked_write_stream_id_typed dst wp) wp (wp + 10) flags max_uncomp max_chunks m =
        snappy_checked_meta_write_typed m (wp + 10) 1 0 1 0 0 0 0 1 0 := by
    intro m hm'
    unfold snappy_checked_snappy_validate_frame_into_typed
    simp only [show ¬ (aI64VecLenTyped m < 10) by omega, hcb, hfv, hmag,
               Bool.not_true, Bool.false_eq_true, show ¬ (max_uncomp < 0) by omega,
               show ¬ (max_chunks < 1) by omega,
               show decide (max_chunks > 1000000) = false by simp; omega, ↓reduceDIte]
    exact (snappy_scan_frame_chunks_terminal_and_bounds_universal _ m (wp + 10) (wp + 10)
      flags max_uncomp max_chunks 0 1 0 0 0 0 1 0 max_chunks (by omega)).1 (by omega) |>.2 (Or.inr hnf8)
  have hrc : snappy_checked_snappy_validate_typed
      (snappy_checked_write_stream_id_typed dst wp) wp (wp + 10) flags max_uncomp max_chunks = wp + 10 := by
    unfold snappy_checked_snappy_validate_typed
    rw [hval snappy_checked_snappy_meta_new_typed (by decide)]
    exact meta_write_rc _ (by decide) _ _ _ _ _ _ _ _ _ _
  refine ⟨hlen_out, write_stream_id_get_ne dst wp, hval mt hm, hrc, ?_⟩
  unfold snappy_checked_snappy_valid_p_typed
  rw [hrc]; simp only [decide_eq_true_eq]; omega

/-- 19. Universal single-chunk (`1 ≤ src_len ≤ 65536`) framing encoder round-trip and canary
    preservation: preserves `len dst`, preserves every byte outside `[wp..wp+18+src_len)`,
    copies payload verbatim, and round-trips through `snappy-validate-frame-into` with ANY
    valid `flags ∈ 0..15` (including `FLAG-VERIFY-UNCOMP-CRC | FLAG-FORBID-SKIPPABLE |
    FLAG-FORBID-EMPTY-STREAM`). -/
theorem snappy_encode_frame_into_single_chunk_roundtrip_universal (src dst mt : List Int)
    (src_off src_len wp flags max_uncomp max_chunks : Int)
    (hs0 : 0 ≤ src_off) (hsrc1 : 1 ≤ src_len) (hsrc64 : src_len ≤ 65536)
    (hs1 : src_off + src_len ≤ aU8VecLenTyped src)
    (hwp0 : 0 ≤ wp) (hwp_end : wp + 18 + src_len ≤ aU8VecLenTyped dst)
    (hm : 10 ≤ aI64VecLenTyped mt)
    (hf0 : 0 ≤ flags) (hf15 : flags ≤ 15)
    (hmu : src_len ≤ max_uncomp) (hmc2 : 2 ≤ max_chunks) (hmc_cap : max_chunks ≤ 1000000) :
    let out := snappy_checked_snappy_encode_frame_into_typed src src_off src_len dst wp
    let end_v := wp + 18 + src_len
    aU8VecLenTyped out = aU8VecLenTyped dst ∧
    (∀ j : Int, j < wp ∨ end_v ≤ j →
      snappy_checked_get_u8_typed out j = snappy_checked_get_u8_typed dst j) ∧
    (∀ k : Int, 0 ≤ k → k < src_len →
      snappy_checked_get_u8_typed out (wp + 18 + k) = snappy_checked_get_u8_typed src (src_off + k)) ∧
    snappy_checked_snappy_validate_frame_into_typed out wp end_v flags max_uncomp max_chunks mt =
      snappy_checked_meta_write_typed mt end_v 1 src_len 2 1 0 1 0 1 0 ∧
    snappy_checked_snappy_validate_typed out wp end_v flags max_uncomp max_chunks = end_v ∧
    snappy_checked_snappy_valid_p_typed out wp end_v flags max_uncomp max_chunks = true := by
  have hslen := u8Len_nonneg src
  have hdlen := u8Len_nonneg dst
  have hsp : snappy_checked_check_span_typed (aU8VecLenTyped src) src_off src_len = true :=
    (check_span_iff (aU8VecLenTyped src) src_off src_len).mpr ⟨hslen, hs0, by omega, by omega, by omega⟩
  have hsz : snappy_checked_snappy_encode_frame_size_typed src_len = 18 + src_len :=
    (snappy_encode_frame_size_and_check_universal src_len (aU8VecLenTyped dst) wp).2.2.1 hsrc1 hsrc64
  have hchk : snappy_checked_snappy_encode_frame_check_typed src_len (aU8VecLenTyped dst) wp = 18 + src_len := by
    have h := (snappy_encode_frame_size_and_check_universal src_len (aU8VecLenTyped dst) wp).2.2.2.2
      (by rw [hsz]; omega) hdlen hwp0 (by omega)
    rw [h.2 (by rw [hsz]; omega), hsz]
  have hdiv : snappy_checked_div_pos_typed (src_len - 1) 65536 = 0 := by
    unfold snappy_checked_div_pos_typed
    simp only [show ¬ ((65536 : Int) ≤ 0) by omega, ↓reduceDIte]
    rw [Int.fdiv_eq_ediv]; omega
  let d0 := snappy_checked_write_stream_id_typed dst wp
  let mcrc := snappy_checked_snappy_mask_crc32c_typed (snappy_checked_snappy_crc32c_typed src src_off src_len)
  let d1 := snappy_checked_put_u8_typed d0 (wp + 10) 1
  let d2 := snappy_checked_put_le24_typed d1 (wp + 10 + 1) (src_len + 4)
  let d3 := snappy_checked_put_le32_typed d2 (wp + 10 + 4) mcrc
  let out := snappy_checked_copy_u8_loop_typed d3 (wp + 10 + 8) src src_off 0 src_len src_len (by omega)
  have hout_eq : snappy_checked_snappy_encode_frame_into_typed src src_off src_len dst wp = out := by
    unfold snappy_checked_snappy_encode_frame_into_typed
    simp only [hsp, hchk, Bool.not_true, Bool.false_eq_true,
               show decide (18 + src_len < 0) = false by simp; omega,
               show ¬ (src_len = 0) by omega, hdiv, ↓reduceDIte]
    unfold snappy_checked_write_uncomp_chunks_typed
    simp only [show ¬ (src_len ≤ 0) by omega, show ¬ ((0 + 1 : Int) ≤ 0) by omega,
               show ¬ (src_len > 65536) by omega, ↓reduceDIte]
    unfold snappy_checked_write_uncomp_chunks_typed
    simp only [show src_len - src_len ≤ 0 by omega, ↓reduceDIte]
    rfl
  have hd0_len : aU8VecLenTyped d0 = aU8VecLenTyped dst := write_stream_id_len dst wp
  have hd1_len : aU8VecLenTyped d1 = aU8VecLenTyped dst := by rw [put_u8_len, hd0_len]
  have hd2_len : aU8VecLenTyped d2 = aU8VecLenTyped dst := by rw [put_le24_len, hd1_len]
  have hd3_len : aU8VecLenTyped d3 = aU8VecLenTyped dst := by rw [put_le32_len, hd2_len]
  have hout_len : aU8VecLenTyped out = aU8VecLenTyped dst := by rw [copy_u8_loop_len, hd3_len]
  have hcanary : ∀ j : Int, j < wp ∨ wp + 18 + src_len ≤ j →
      snappy_checked_get_u8_typed out j = snappy_checked_get_u8_typed dst j := by
    intro j hj
    rw [copy_u8_loop_get_ne _ _ _ _ _ _ _ _ j (by omega),
        put_le32_get_ne _ _ _ j (by omega),
        put_le24_get_ne _ _ _ j (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega),
        write_stream_id_get_ne _ _ j (by omega)]
  have hcopy : ∀ k : Int, 0 ≤ k → k < src_len →
      snappy_checked_get_u8_typed out (wp + 18 + k) = snappy_checked_get_u8_typed src (src_off + k) := by
    intro k hk0 hk1
    rw [show wp + 18 + k = wp + 10 + 8 + k by omega]
    exact copy_u8_loop_get_in d3 (wp + 10 + 8) src src_off 0 src_len src_len (by omega) k
      (by omega) hk0 hk1 (by omega) (by rw [hd3_len]; omega)
  have hsid_out : snappy_checked_stream_id_at_p_typed out wp = true := by
    have hpre : ∀ k : Int, 0 ≤ k → k < 10 →
        snappy_checked_get_u8_typed out (wp + k) = snappy_checked_get_u8_typed d0 (wp + k) := by
      intro k hk0 hk10
      rw [copy_u8_loop_get_ne _ _ _ _ _ _ _ _ (wp + k) (Or.inl (by omega)),
          put_le32_get_ne _ _ _ (wp + k) (Or.inl (by omega)),
          put_le24_get_ne _ _ _ (wp + k) (Or.inl (by omega)),
          get_u8_put_u8_ne _ _ _ _ (by omega)]
    have hpre0 := hpre 0 (by omega) (by omega)
    rw [Int.add_zero] at hpre0
    have hsid0 := write_stream_id_stream_id_at dst wp hwp0 (by omega)
    unfold snappy_checked_stream_id_at_p_typed at hsid0 ⊢
    rw [hpre0,
        hpre 1 (by omega) (by omega), hpre 2 (by omega) (by omega),
        hpre 3 (by omega) (by omega), hpre 4 (by omega) (by omega),
        hpre 5 (by omega) (by omega), hpre 6 (by omega) (by omega),
        hpre 7 (by omega) (by omega), hpre 8 (by omega) (by omega),
        hpre 9 (by omega) (by omega)]
    exact hsid0
  have hctype : snappy_checked_get_u8_typed out (wp + 10) = 1 := by
    rw [copy_u8_loop_get_ne _ _ _ _ _ _ _ _ (wp + 10) (Or.inl (by omega)),
        put_le32_get_ne _ _ _ (wp + 10) (Or.inl (by omega)),
        put_le24_get_ne _ _ _ (wp + 10) (Or.inl (by omega))]
    exact get_u8_put_u8_same d0 (wp + 10) 1 (by omega) (by rw [hd0_len]; omega) (by omega) (by omega)
  have hclen : snappy_checked_get_le24_typed out (wp + 10 + 1) = src_len + 4 := by
    have h0 : snappy_checked_get_u8_typed out (wp + 10 + 1) = snappy_checked_get_u8_typed d2 (wp + 10 + 1) := by
      rw [copy_u8_loop_get_ne _ _ _ _ _ _ _ _ _ (Or.inl (by omega)),
          put_le32_get_ne _ _ _ _ (Or.inl (by omega))]
    have h1 : snappy_checked_get_u8_typed out (wp + 10 + 1 + 1) = snappy_checked_get_u8_typed d2 (wp + 10 + 1 + 1) := by
      rw [copy_u8_loop_get_ne _ _ _ _ _ _ _ _ _ (Or.inl (by omega)),
          put_le32_get_ne _ _ _ _ (Or.inl (by omega))]
    have h2 : snappy_checked_get_u8_typed out (wp + 10 + 1 + 2) = snappy_checked_get_u8_typed d2 (wp + 10 + 1 + 2) := by
      rw [copy_u8_loop_get_ne _ _ _ _ _ _ _ _ _ (Or.inl (by omega)),
          put_le32_get_ne _ _ _ _ (Or.inl (by omega))]
    unfold snappy_checked_get_le24_typed
    rw [h0, h1, h2]
    exact get_le24_put_le24 d1 (wp + 10 + 1) (src_len + 4) (by omega) (by rw [hd1_len]; omega) (by omega) (by omega)
  have hmcrc_bounds : 0 ≤ mcrc ∧ mcrc < 4294967296 :=
    (snappy_crc32c_empty_bad_args_and_mask_universal src src_off src_len _).2.2
  have hle32 : snappy_checked_get_le32_typed out (wp + 10 + 4) = mcrc := by
    have h0 : snappy_checked_get_u8_typed out (wp + 10 + 4) = snappy_checked_get_u8_typed d3 (wp + 10 + 4) :=
      copy_u8_loop_get_ne _ _ _ _ _ _ _ _ _ (Or.inl (by omega))
    have h1 : snappy_checked_get_u8_typed out (wp + 10 + 4 + 1) = snappy_checked_get_u8_typed d3 (wp + 10 + 4 + 1) :=
      copy_u8_loop_get_ne _ _ _ _ _ _ _ _ _ (Or.inl (by omega))
    have h2 : snappy_checked_get_u8_typed out (wp + 10 + 4 + 2) = snappy_checked_get_u8_typed d3 (wp + 10 + 4 + 2) :=
      copy_u8_loop_get_ne _ _ _ _ _ _ _ _ _ (Or.inl (by omega))
    have h3 : snappy_checked_get_u8_typed out (wp + 10 + 4 + 3) = snappy_checked_get_u8_typed d3 (wp + 10 + 4 + 3) :=
      copy_u8_loop_get_ne _ _ _ _ _ _ _ _ _ (Or.inl (by omega))
    unfold snappy_checked_get_le32_typed
    rw [h0, h1, h2, h3]
    exact get_le32_put_le32 d2 (wp + 10 + 4) mcrc (by omega) (by rw [hd2_len]; omega)
      hmcrc_bounds.1 hmcrc_bounds.2
  have hcrc_eq : snappy_checked_snappy_crc32c_typed out (wp + 10 + 4 + 4) src_len =
      snappy_checked_snappy_crc32c_typed src src_off src_len := by
    have hsp_out : snappy_checked_check_span_typed (aU8VecLenTyped out) (wp + 10 + 4 + 4) src_len = true :=
      (check_span_iff _ _ _).mpr ⟨by rw [hout_len]; omega, by omega, by rw [hout_len]; omega,
                                  by omega, by rw [hout_len]; omega⟩
    unfold snappy_checked_snappy_crc32c_typed
    simp only [hsp_out, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    exact crc32c_loop_congr out src (wp + 10 + 4 + 4) src_off (wp + 10 + 4 + 4 + src_len)
      (src_off + src_len) 4294967295 src_len (by omega) (by omega) (fun k hk0 hk1 => by
        rw [show wp + 10 + 4 + 4 + k = wp + 18 + k by omega]
        exact hcopy k hk0 (by omega))
  have hcb : snappy_checked_check_bounds_typed (aU8VecLenTyped out) wp (wp + 18 + src_len) = true :=
    (check_bounds_iff _ _ _).mpr ⟨by rw [hout_len]; omega, hwp0, by omega, by rw [hout_len]; omega⟩
  have hfv : snappy_checked_snappy_flags_valid_p_typed flags = true :=
    (snappy_flags_valid_iff_universal flags).1.mpr ⟨hf0, hf15⟩
  have hmag : snappy_checked_snappy_has_frame_magic_p_typed out wp (wp + 18 + src_len) = true := by
    unfold snappy_checked_snappy_has_frame_magic_p_typed
    rw [hcb]
    simp only [Bool.not_true, Bool.false_or,
               show decide (wp + 18 + src_len - wp < 10) = false by simp; omega,
               Bool.false_eq_true, ↓reduceDIte]
    exact hsid_out
  have hval : ∀ (m : List Int), 10 ≤ aI64VecLenTyped m →
      snappy_checked_snappy_validate_frame_into_typed
        out wp (wp + 18 + src_len) flags max_uncomp max_chunks m =
        snappy_checked_meta_write_typed m (wp + 18 + src_len) 1 src_len 2 1 0 1 0 1 0 := by
    intro m hm'
    unfold snappy_checked_snappy_validate_frame_into_typed
    simp only [show ¬ (aI64VecLenTyped m < 10) by omega, hcb, hfv, hmag,
               Bool.not_true, Bool.false_eq_true, show ¬ (max_uncomp < 0) by omega,
               show ¬ (max_chunks < 1) by omega,
               show decide (max_chunks > 1000000) = false by simp; omega, ↓reduceDIte]
    unfold snappy_checked_scan_frame_chunks_typed
    simp only [show ¬ (wp + 10 ≥ wp + 18 + src_len) by omega,
               show ¬ (max_chunks ≤ 0) by omega,
               show ¬ (wp + 18 + src_len - (wp + 10) < 4) by omega,
               show ¬ ((1 : Int) ≥ max_chunks) by omega,
               hctype, hclen,
               show ¬ (src_len + 4 > wp + 18 + src_len - (wp + 10 + 4)) by omega, ↓reduceDIte]
    have hstep : snappy_checked_step_frame_chunk_typed out (wp + 10) 1 (src_len + 4) flags 0 max_uncomp =
        src_len := by
      rw [(snappy_step_frame_chunk_dispatch_universal out (wp + 10) 1 (src_len + 4) flags 0 max_uncomp).2.1 rfl]
      have hu := (snappy_validate_uncomp_chunk_universal out (wp + 10 + 4) (src_len + 4) flags 0 max_uncomp).2
        (by omega) (by omega) (by omega) |>.2 (Or.inr (by rw [hle32, show src_len + 4 - 4 = src_len by omega, hcrc_eq]))
      omega
    simp only [hstep, show ¬ (src_len < 0) by omega,
               show ¬ ((1 : Int) = 0) by omega, show ¬ ((1 : Int) = 255) by omega,
               show ((decide ((1 : Int) = 0)) || (decide ((1 : Int) = 1))) = true by decide,
               show ((decide ((1 : Int) ≥ 128)) && (decide ((1 : Int) < 255))) = false by decide,
               Bool.false_eq_true, ↓reduceDIte]
    have hterm := (snappy_scan_frame_chunks_terminal_and_bounds_universal out m
      (wp + 10 + 4 + (src_len + 4)) (wp + 18 + src_len) flags max_uncomp max_chunks
      (0 + src_len) (1 + 1) (0 + 1) (0 + 0) (0 + 1) (0 + 0) (1 + 0) (0 + 0)
      (max_chunks - 1) (by omega)).1 (by omega) |>.2 (Or.inl (by omega))
    simpa [Int.zero_add, Int.add_zero] using hterm
  have hrc : snappy_checked_snappy_validate_typed out wp (wp + 18 + src_len) flags max_uncomp max_chunks =
      wp + 18 + src_len := by
    unfold snappy_checked_snappy_validate_typed
    rw [hval snappy_checked_snappy_meta_new_typed (by decide)]
    exact meta_write_rc _ (by decide) _ _ _ _ _ _ _ _ _ _
  dsimp only
  rw [hout_eq]
  refine ⟨hout_len, hcanary, hcopy, hval mt hm, hrc, ?_⟩
  unfold snappy_checked_snappy_valid_p_typed
  rw [hrc]; simp only [decide_eq_true_eq]; omega

/-- 20. Universal convenience wrapper identities (`snappy-validate`, `snappy-valid?`) and
    non-empty, pairwise-distinct diagnostic messages for all error codes `-1..-12` and `ok`. -/
theorem snappy_err_msg_and_wrappers_universal (buf : List Int)
    (pos end_v flags max_uncomp max_chunks : Int) :
    (snappy_checked_snappy_validate_typed buf pos end_v flags max_uncomp max_chunks =
      snappy_checked_snappy_meta_rc_typed
        (snappy_checked_snappy_validate_frame_into_typed buf pos end_v flags max_uncomp max_chunks
          snappy_checked_snappy_meta_new_typed)) ∧
    (snappy_checked_snappy_valid_p_typed buf pos end_v flags max_uncomp max_chunks = true ↔
      snappy_checked_snappy_validate_typed buf pos end_v flags max_uncomp max_chunks > 0) ∧
    (∀ c : Int, -12 ≤ c → c ≤ 0 → (snappy_checked_snappy_err_msg_typed c).length > 0) ∧
    (∀ c1 c2 : Int, -12 ≤ c1 → c1 ≤ 0 → -12 ≤ c2 → c2 ≤ 0 → c1 ≠ c2 →
      snappy_checked_snappy_err_msg_typed c1 ≠ snappy_checked_snappy_err_msg_typed c2) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold snappy_checked_snappy_valid_p_typed; simp
  · intro c hc0 hc1
    have hne : ∀ a : Fin 13, (snappy_checked_snappy_err_msg_typed (-(a.val : Int))).length > 0 := by
      decide
    have h := hne ⟨(-c).toNat, by omega⟩
    dsimp only at h
    rw [show -(((-c).toNat : Nat) : Int) = c by omega] at h
    exact h
  · intro c1 c2 h1a h1b h2a h2b hne
    have hinj : ∀ a b : Fin 13, a ≠ b →
        snappy_checked_snappy_err_msg_typed (-(a.val : Int)) ≠
          snappy_checked_snappy_err_msg_typed (-(b.val : Int)) := by
      decide
    have h := hinj ⟨(-c1).toNat, by omega⟩ ⟨(-c2).toNat, by omega⟩
      (by intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega)
    dsimp only at h
    rw [show -(((-c1).toNat : Nat) : Int) = c1 by omega,
        show -(((-c2).toNat : Nat) : Int) = c2 by omega] at h
    exact h

/-! ## Section 6: Concrete End-to-End Witness Theorems (Theorems 21-25) -/

private noncomputable def witness123456789Buf : List Int :=
  sparseBuf 9 (fun i => 49 + (i : Int))

/-- 21. Concrete witness: standard Castagnoli test vector `snappy-crc32c("123456789") = 0xE3069283`
    (`3808858755`) and exact Snappy masked CRC-32C `0xC78AB0E5` (`3347755237`). -/
theorem witness_crc32c_123456789_and_mask :
    snappy_checked_snappy_crc32c_typed witness123456789Buf 0 9 = 3808858755 ∧
    snappy_checked_snappy_mask_crc32c_typed 3808858755 = 3347755237 := by
  have hlen : aU8VecLenTyped witness123456789Buf = 9 := sparseBuf_len 9 _
  have hget : ∀ k : Int, 0 ≤ k → k < 9 →
      snappy_checked_get_u8_typed witness123456789Buf k = 49 + k := by
    intro k hk0 hk9
    have h := sparseBuf_get 9 (fun i => 49 + (i : Int)) k hk0 hk9 (by omega) (by omega)
    unfold witness123456789Buf
    rw [h]; omega
  refine ⟨?_, by decide⟩
  unfold snappy_checked_snappy_crc32c_typed
  simp only [hlen, show snappy_checked_check_span_typed 9 0 9 = true by decide,
             Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  have hstep : ∀ (i : Int) (c rem : Int) (hrem : rem ≥ 0) (hi : i < 9) (hr : rem > 0),
      snappy_checked_crc32c_loop_typed witness123456789Buf i 9 c rem hrem =
        snappy_checked_crc32c_loop_typed witness123456789Buf (i + 1) 9
          (snappy_checked_crc32c_step_typed c (snappy_checked_get_u8_typed witness123456789Buf i))
          (rem - 1) (by omega) := by
    intro i c rem hrem hi hr
    rw [snappy_checked_crc32c_loop_typed]
    simp only [show ¬ (i ≥ 9) by omega, show ¬ (rem ≤ 0) by omega, ↓reduceDIte]
  simp only [Int.zero_add]
  rw [hstep 0 _ 9 (by omega) (by omega) (by omega), hget 0 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 4294967295 (49 + 0) = 1862952476 by decide,
      show (0 + 1 : Int) = 1 from rfl]
  rw [hstep 1 _ (9 - 1) (by omega) (by omega) (by omega), hget 1 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 1862952476 (49 + 1) = 2359966623 by decide,
      show (1 + 1 : Int) = 2 from rfl]
  rw [hstep 2 _ (9 - 1 - 1) (by omega) (by omega) (by omega), hget 2 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 2359966623 (49 + 2) = 4018458701 by decide,
      show (2 + 1 : Int) = 3 from rfl]
  rw [hstep 3 _ (9 - 1 - 1 - 1) (by omega) (by omega) (by omega), hget 3 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 4018458701 (49 + 3) = 163908369 by decide,
      show (3 + 1 : Int) = 4 from rfl]
  rw [hstep 4 _ (9 - 1 - 1 - 1 - 1) (by omega) (by omega) (by omega), hget 4 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 163908369 (49 + 4) = 3878608074 by decide,
      show (4 + 1 : Int) = 5 from rfl]
  rw [hstep 5 _ (9 - 1 - 1 - 1 - 1 - 1) (by omega) (by omega) (by omega), hget 5 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 3878608074 (49 + 5) = 3200945785 by decide,
      show (5 + 1 : Int) = 6 from rfl]
  rw [hstep 6 _ (9 - 1 - 1 - 1 - 1 - 1 - 1) (by omega) (by omega) (by omega), hget 6 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 3200945785 (49 + 6) = 3988613141 by decide,
      show (6 + 1 : Int) = 7 from rfl]
  rw [hstep 7 _ (9 - 1 - 1 - 1 - 1 - 1 - 1 - 1) (by omega) (by omega) (by omega), hget 7 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 3988613141 (49 + 7) = 2675474277 by decide,
      show (7 + 1 : Int) = 8 from rfl]
  rw [hstep 8 _ (9 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1) (by omega) (by omega) (by omega), hget 8 (by omega) (by omega),
      show snappy_checked_crc32c_step_typed 2675474277 (49 + 8) = 486108540 by decide]
  rw [snappy_checked_crc32c_loop_typed]
  simp only [show (8 + 1 : Int) ≥ 9 by omega, ↓reduceDIte]
  decide

private def rawValidFn : Nat → Int
  | 0 => 8 | 1 => 12 | 2 => 65 | 3 => 66 | 4 => 67 | 5 => 68 | 6 => 1 | 7 => 4 | _ => 0

private noncomputable def witnessRawValidBuf : List Int := sparseBuf 8 rawValidFn

private def rawZeroOffFn : Nat → Int
  | 0 => 8 | 1 => 12 | 2 => 65 | 3 => 66 | 4 => 67 | 5 => 68 | 6 => 1 | 7 => 0 | _ => 0

private noncomputable def witnessRawZeroOffBuf : List Int := sparseBuf 8 rawZeroOffFn

private def rawOobOffFn : Nat → Int
  | 0 => 8 | 1 => 12 | 2 => 65 | 3 => 66 | 4 => 67 | 5 => 68 | 6 => 1 | 7 => 5 | _ => 0

private noncomputable def witnessRawOobOffBuf : List Int := sparseBuf 8 rawOobOffFn

private def rawTruncLitFn : Nat → Int
  | 0 => 4 | 1 => 12 | 2 => 65 | 3 => 66 | _ => 0

private noncomputable def witnessRawTruncLitBuf : List Int := sparseBuf 4 rawTruncLitFn

private def rawVarintOvfFn : Nat → Int
  | 0 => 128 | 1 => 128 | 2 => 128 | 3 => 128 | 4 => 16 | _ => 0

private noncomputable def witnessRawVarintOvfBuf : List Int := sparseBuf 5 rawVarintOvfFn

private noncomputable def witnessRawTrailBuf : List Int := sparseBuf 2 (fun _ => 0)

/-- 22. Concrete raw Snappy block witness: valid literal + 1-byte copy back-reference accepted
    with exact 10-slot metadata, and anti-CVE rejections (`-4` varint overflow, `-5` truncated
    literal, `-6` zero-offset and OOB back-reference, `-7` trailing byte). -/
theorem witness_raw_block_lit_and_copy_accepted_and_rejected :
    snappy_checked_snappy_validate_raw_into_typed
      witnessRawValidBuf 0 8 1024 snappy_checked_snappy_meta_new_typed =
      snappy_checked_meta_write_typed snappy_checked_snappy_meta_new_typed 8 0 8 1 1 1 0 0 0 2 ∧
    snappy_checked_snappy_meta_rc_typed
      (snappy_checked_snappy_validate_raw_into_typed
        witnessRawVarintOvfBuf 0 5 1024 snappy_checked_snappy_meta_new_typed) = -4 ∧
    snappy_checked_snappy_meta_rc_typed
      (snappy_checked_snappy_validate_raw_into_typed
        witnessRawTruncLitBuf 0 4 1024 snappy_checked_snappy_meta_new_typed) = -5 ∧
    snappy_checked_snappy_meta_rc_typed
      (snappy_checked_snappy_validate_raw_into_typed
        witnessRawZeroOffBuf 0 8 1024 snappy_checked_snappy_meta_new_typed) = -6 ∧
    snappy_checked_snappy_meta_rc_typed
      (snappy_checked_snappy_validate_raw_into_typed
        witnessRawOobOffBuf 0 8 1024 snappy_checked_snappy_meta_new_typed) = -6 ∧
    snappy_checked_snappy_meta_rc_typed
      (snappy_checked_snappy_validate_raw_into_typed
        witnessRawTrailBuf 0 2 1024 snappy_checked_snappy_meta_new_typed) = -7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- valid raw block [8, 12, 65, 66, 67, 68, 1, 4]
    have hl : aU8VecLenTyped witnessRawValidBuf = 8 := sparseBuf_len 8 rawValidFn
    have hb0 : snappy_checked_get_u8_typed witnessRawValidBuf 0 = 8 :=
      sparseBuf_get 8 rawValidFn 0 (by omega) (by omega) (by decide) (by decide)
    have hb1 : snappy_checked_get_u8_typed witnessRawValidBuf 1 = 12 :=
      sparseBuf_get 8 rawValidFn 1 (by omega) (by omega) (by decide) (by decide)
    have hb6 : snappy_checked_get_u8_typed witnessRawValidBuf 6 = 1 :=
      sparseBuf_get 8 rawValidFn 6 (by omega) (by omega) (by decide) (by decide)
    have hb7 : snappy_checked_get_u8_typed witnessRawValidBuf 7 = 4 :=
      sparseBuf_get 8 rawValidFn 7 (by omega) (by omega) (by decide) (by decide)
    have hvp : snappy_checked_parse_varint_u32_typed witnessRawValidBuf 0 8 = 4294967296 + 8 := by
      have h := (snappy_parse_varint_u32_universal witnessRawValidBuf 0 8).2.1 (by omega) (by omega)
      rw [hb0] at h; exact h
    unfold snappy_checked_snappy_validate_raw_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hvp,
               show (!(snappy_checked_check_bounds_typed 8 0 8) || decide ((1024 : Int) < 0)) = false by decide,
               Bool.false_eq_true, show ¬ ((4294967296 + 8 : Int) < 0) by omega,
               show snappy_checked_div_pos_typed (4294967296 + 8) 4294967296 = 1 by decide,
               show Int.fmod (4294967296 + 8) 4294967296 = 8 by decide,
               show ¬ ((8 : Int) > 1024) by omega, show ¬ ((0 + 1 : Int) > 8) by omega, ↓reduceDIte]
    have hscan : snappy_checked_scan_raw_tags_typed witnessRawValidBuf 1 8 0 8 0 7 (by omega) = 2 := by
      rw [snappy_checked_scan_raw_tags_typed]
      simp only [show ¬ ((1 : Int) ≥ 8) by omega, show ¬ ((0 : Int) ≥ 8) by omega,
                 show ¬ ((7 : Int) ≤ 0) by omega, hb1,
                 show aFxAndInt 12 3 = 0 by decide, ↓reduceDIte]
      have hlit : snappy_checked_step_raw_lit_typed witnessRawValidBuf 2 8 12 8 = 3 * 4294967296 + 4 := by
        have h := (snappy_step_raw_lit_universal witnessRawValidBuf 2 8 12 8).1 (by decide) |>.2 (by decide) (by decide)
        rw [show aFxShrInt 12 2 = 3 by decide] at h; exact h
      simp only [show (1 + 1 : Int) = 2 from rfl, show (8 - 0 : Int) = 8 from rfl, hlit,
                 show ¬ ((3 * 4294967296 + 4 : Int) < 0) by omega,
                 show Int.fmod (3 * 4294967296 + 4) 4294967296 = 4 by decide,
                 show snappy_checked_div_pos_typed (3 * 4294967296 + 4) 4294967296 = 3 by decide,
                 show snappy_checked_div_pos_typed 3 2 = 1 by decide,
                 show Int.fmod 3 2 = 1 by decide, ↓reduceDIte]
      rw [snappy_checked_scan_raw_tags_typed]
      simp only [show (1 + (1 + 4) : Int) = 6 from rfl, show (0 + 4 : Int) = 4 from rfl,
                 show (0 + 1 : Int) = 1 from rfl, show (7 - 1 : Int) = 6 from rfl,
                 show ¬ ((6 : Int) ≥ 8) by omega, show ¬ ((4 : Int) ≥ 8) by omega,
                 show ¬ ((6 : Int) ≤ 0) by omega, hb6,
                 show aFxAndInt 1 3 = 1 by decide, show ¬ ((1 : Int) = 0) by omega, ↓reduceDIte]
      have hcpy : snappy_checked_step_raw_copy_typed witnessRawValidBuf 7 8 1 1 4 4 = 4 * 4294967296 + 4 := by
        have h := (snappy_step_raw_copy_universal witnessRawValidBuf 7 8 1 4 4).1.2 (by omega)
          (by rw [hb7]; decide) (by rw [hb7]; decide) (by decide)
        rw [show aFxAndInt (aFxShrInt 1 2) 7 = 0 by decide] at h; exact h
      simp only [show (6 + 1 : Int) = 7 from rfl, show (8 - 4 : Int) = 4 from rfl, hcpy,
                 show ¬ ((4 * 4294967296 + 4 : Int) < 0) by omega,
                 show Int.fmod (4 * 4294967296 + 4) 4294967296 = 4 by decide,
                 show snappy_checked_div_pos_typed (4 * 4294967296 + 4) 4294967296 = 4 by decide,
                 show snappy_checked_div_pos_typed 4 2 = 2 by decide,
                 show ¬ (Int.fmod 4 2 = 1) by decide, ↓reduceDIte]
      rw [snappy_checked_scan_raw_tags_typed]
      simp only [show (6 + 2 : Int) = 8 from rfl, show (4 + 4 : Int) = 8 from rfl,
                 show (1 + 1 : Int) = 2 from rfl, show (8 : Int) ≥ 8 by omega, ↓reduceDIte]
    simp only [show (0 + 1 : Int) = 1 from rfl, show (8 - 1 : Int) = 7 from rfl, hscan,
               show ¬ ((2 : Int) < 0) by omega, ↓reduceDIte]
  · -- varint overflow -> -4
    have hl : aU8VecLenTyped witnessRawVarintOvfBuf = 5 := sparseBuf_len 5 rawVarintOvfFn
    have hv0 : snappy_checked_get_u8_typed witnessRawVarintOvfBuf 0 = 128 :=
      sparseBuf_get 5 rawVarintOvfFn 0 (by omega) (by omega) (by decide) (by decide)
    have hv1 : snappy_checked_get_u8_typed witnessRawVarintOvfBuf 1 = 128 :=
      sparseBuf_get 5 rawVarintOvfFn 1 (by omega) (by omega) (by decide) (by decide)
    have hv2 : snappy_checked_get_u8_typed witnessRawVarintOvfBuf 2 = 128 :=
      sparseBuf_get 5 rawVarintOvfFn 2 (by omega) (by omega) (by decide) (by decide)
    have hv3 : snappy_checked_get_u8_typed witnessRawVarintOvfBuf 3 = 128 :=
      sparseBuf_get 5 rawVarintOvfFn 3 (by omega) (by omega) (by decide) (by decide)
    have hv4 : snappy_checked_get_u8_typed witnessRawVarintOvfBuf 4 = 16 :=
      sparseBuf_get 5 rawVarintOvfFn 4 (by omega) (by omega) (by decide) (by decide)
    have hvp : snappy_checked_parse_varint_u32_typed witnessRawVarintOvfBuf 0 5 = -4 :=
      (snappy_parse_varint_u32_universal witnessRawVarintOvfBuf 0 5).2.2.2.2.1 (by omega)
        (by omega) (by rw [show (0 + 1 : Int) = 1 from rfl, hv1]; omega)
        (by rw [show (0 + 2 : Int) = 2 from rfl, hv2]; omega)
        (by rw [show (0 + 3 : Int) = 3 from rfl, hv3]; omega)
        (by rw [show (0 + 4 : Int) = 4 from rfl, hv4]; omega)
    rw [((snappy_validate_raw_into_guards_universal witnessRawVarintOvfBuf snappy_checked_snappy_meta_new_typed 0 5 1024).2
          (by decide)).2 (by rw [hl]; decide) (by omega) |>.1 (by rw [hvp]; omega)]
    exact meta_fail_rc_typed _ (-4) (by decide)
  · -- truncated literal -> -5
    have hl : aU8VecLenTyped witnessRawTruncLitBuf = 4 := sparseBuf_len 4 rawTruncLitFn
    have hb0 : snappy_checked_get_u8_typed witnessRawTruncLitBuf 0 = 4 :=
      sparseBuf_get 4 rawTruncLitFn 0 (by omega) (by omega) (by decide) (by decide)
    have hb1 : snappy_checked_get_u8_typed witnessRawTruncLitBuf 1 = 12 :=
      sparseBuf_get 4 rawTruncLitFn 1 (by omega) (by omega) (by decide) (by decide)
    have hvp : snappy_checked_parse_varint_u32_typed witnessRawTruncLitBuf 0 4 = 4294967296 + 4 := by
      have h := (snappy_parse_varint_u32_universal witnessRawTruncLitBuf 0 4).2.1 (by omega) (by omega)
      rw [hb0] at h; exact h
    unfold snappy_checked_snappy_validate_raw_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hvp,
               show (!(snappy_checked_check_bounds_typed 4 0 4) || decide ((1024 : Int) < 0)) = false by decide,
               Bool.false_eq_true, show ¬ ((4294967296 + 4 : Int) < 0) by omega,
               show snappy_checked_div_pos_typed (4294967296 + 4) 4294967296 = 1 by decide,
               show Int.fmod (4294967296 + 4) 4294967296 = 4 by decide,
               show ¬ ((4 : Int) > 1024) by omega, show ¬ ((0 + 1 : Int) > 4) by omega, ↓reduceDIte]
    have hlit : snappy_checked_step_raw_lit_typed witnessRawTruncLitBuf 2 4 12 4 = -5 :=
      (snappy_step_raw_lit_universal witnessRawTruncLitBuf 2 4 12 4).1 (by decide) |>.1 (Or.inl (by decide))
    have hscan : snappy_checked_scan_raw_tags_typed witnessRawTruncLitBuf 1 4 0 4 0 3 (by omega) = -5 := by
      have h := (snappy_validate_raw_into_empty_and_errors_universal witnessRawTruncLitBuf
                  snappy_checked_snappy_meta_new_typed 0 4 1024).2.2.2 1 0 4 0 3 (by omega)
                  (by omega) (by omega) (by omega)
      dsimp only at h
      simp only [hb1, show aFxAndInt 12 3 = 0 by decide, show (1 + 1 : Int) = 2 from rfl,
                 show (4 - 0 : Int) = 4 from rfl, hlit, ↓reduceIte] at h
      exact h (by omega)
    simp only [show (0 + 1 : Int) = 1 from rfl, show (4 - 1 : Int) = 3 from rfl, hscan,
               show (-5 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_fail_rc_typed _ (-5) (by decide)
  · -- zero-offset copy -> -6
    have hl : aU8VecLenTyped witnessRawZeroOffBuf = 8 := sparseBuf_len 8 rawZeroOffFn
    have hb0 : snappy_checked_get_u8_typed witnessRawZeroOffBuf 0 = 8 :=
      sparseBuf_get 8 rawZeroOffFn 0 (by omega) (by omega) (by decide) (by decide)
    have hb1 : snappy_checked_get_u8_typed witnessRawZeroOffBuf 1 = 12 :=
      sparseBuf_get 8 rawZeroOffFn 1 (by omega) (by omega) (by decide) (by decide)
    have hb6 : snappy_checked_get_u8_typed witnessRawZeroOffBuf 6 = 1 :=
      sparseBuf_get 8 rawZeroOffFn 6 (by omega) (by omega) (by decide) (by decide)
    have hb7 : snappy_checked_get_u8_typed witnessRawZeroOffBuf 7 = 0 :=
      sparseBuf_get 8 rawZeroOffFn 7 (by omega) (by omega) (by decide) (by decide)
    have hvp : snappy_checked_parse_varint_u32_typed witnessRawZeroOffBuf 0 8 = 4294967296 + 8 := by
      have h := (snappy_parse_varint_u32_universal witnessRawZeroOffBuf 0 8).2.1 (by omega) (by omega)
      rw [hb0] at h; exact h
    unfold snappy_checked_snappy_validate_raw_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hvp,
               show (!(snappy_checked_check_bounds_typed 8 0 8) || decide ((1024 : Int) < 0)) = false by decide,
               Bool.false_eq_true, show ¬ ((4294967296 + 8 : Int) < 0) by omega,
               show snappy_checked_div_pos_typed (4294967296 + 8) 4294967296 = 1 by decide,
               show Int.fmod (4294967296 + 8) 4294967296 = 8 by decide,
               show ¬ ((8 : Int) > 1024) by omega, show ¬ ((0 + 1 : Int) > 8) by omega, ↓reduceDIte]
    have hscan : snappy_checked_scan_raw_tags_typed witnessRawZeroOffBuf 1 8 0 8 0 7 (by omega) = -6 := by
      rw [snappy_checked_scan_raw_tags_typed]
      simp only [show ¬ ((1 : Int) ≥ 8) by omega, show ¬ ((0 : Int) ≥ 8) by omega,
                 show ¬ ((7 : Int) ≤ 0) by omega, hb1,
                 show aFxAndInt 12 3 = 0 by decide, ↓reduceDIte]
      have hlit : snappy_checked_step_raw_lit_typed witnessRawZeroOffBuf 2 8 12 8 = 3 * 4294967296 + 4 := by
        have h := (snappy_step_raw_lit_universal witnessRawZeroOffBuf 2 8 12 8).1 (by decide) |>.2 (by decide) (by decide)
        rw [show aFxShrInt 12 2 = 3 by decide] at h; exact h
      simp only [show (1 + 1 : Int) = 2 from rfl, show (8 - 0 : Int) = 8 from rfl, hlit,
                 show ¬ ((3 * 4294967296 + 4 : Int) < 0) by omega,
                 show Int.fmod (3 * 4294967296 + 4) 4294967296 = 4 by decide,
                 show snappy_checked_div_pos_typed (3 * 4294967296 + 4) 4294967296 = 3 by decide,
                 show snappy_checked_div_pos_typed 3 2 = 1 by decide,
                 show Int.fmod 3 2 = 1 by decide, ↓reduceDIte]
      have hcpy : snappy_checked_step_raw_copy_typed witnessRawZeroOffBuf 7 8 1 1 4 4 = -6 :=
        (snappy_step_raw_copy_universal witnessRawZeroOffBuf 7 8 1 4 4).1.1
          (Or.inr (Or.inl (by rw [hb7]; decide)))
      have h2 := (snappy_validate_raw_into_empty_and_errors_universal witnessRawZeroOffBuf
                   snappy_checked_snappy_meta_new_typed 0 8 1024).2.2.2 6 4 8 1 (7 - 1) (by omega)
                   (by omega) (by omega) (by omega)
      dsimp only at h2
      simp only [hb6, show aFxAndInt 1 3 = 1 by decide, show ¬ ((1 : Int) = 0) by omega,
                 show (6 + 1 : Int) = 7 from rfl, show (8 - 4 : Int) = 4 from rfl, hcpy, ↓reduceIte] at h2
      rw [show (1 + (1 + 4) : Int) = 6 from rfl, show (0 + 4 : Int) = 4 from rfl,
          show (0 + 1 : Int) = 1 from rfl]
      exact h2 (by omega)
    simp only [show (0 + 1 : Int) = 1 from rfl, show (8 - 1 : Int) = 7 from rfl, hscan,
               show (-6 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_fail_rc_typed _ (-6) (by decide)
  · -- OOB back-ref offset 5 > dec 4 -> -6
    have hl : aU8VecLenTyped witnessRawOobOffBuf = 8 := sparseBuf_len 8 rawOobOffFn
    have hb0 : snappy_checked_get_u8_typed witnessRawOobOffBuf 0 = 8 :=
      sparseBuf_get 8 rawOobOffFn 0 (by omega) (by omega) (by decide) (by decide)
    have hb1 : snappy_checked_get_u8_typed witnessRawOobOffBuf 1 = 12 :=
      sparseBuf_get 8 rawOobOffFn 1 (by omega) (by omega) (by decide) (by decide)
    have hb6 : snappy_checked_get_u8_typed witnessRawOobOffBuf 6 = 1 :=
      sparseBuf_get 8 rawOobOffFn 6 (by omega) (by omega) (by decide) (by decide)
    have hb7 : snappy_checked_get_u8_typed witnessRawOobOffBuf 7 = 5 :=
      sparseBuf_get 8 rawOobOffFn 7 (by omega) (by omega) (by decide) (by decide)
    have hvp : snappy_checked_parse_varint_u32_typed witnessRawOobOffBuf 0 8 = 4294967296 + 8 := by
      have h := (snappy_parse_varint_u32_universal witnessRawOobOffBuf 0 8).2.1 (by omega) (by omega)
      rw [hb0] at h; exact h
    unfold snappy_checked_snappy_validate_raw_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hvp,
               show (!(snappy_checked_check_bounds_typed 8 0 8) || decide ((1024 : Int) < 0)) = false by decide,
               Bool.false_eq_true, show ¬ ((4294967296 + 8 : Int) < 0) by omega,
               show snappy_checked_div_pos_typed (4294967296 + 8) 4294967296 = 1 by decide,
               show Int.fmod (4294967296 + 8) 4294967296 = 8 by decide,
               show ¬ ((8 : Int) > 1024) by omega, show ¬ ((0 + 1 : Int) > 8) by omega, ↓reduceDIte]
    have hscan : snappy_checked_scan_raw_tags_typed witnessRawOobOffBuf 1 8 0 8 0 7 (by omega) = -6 := by
      rw [snappy_checked_scan_raw_tags_typed]
      simp only [show ¬ ((1 : Int) ≥ 8) by omega, show ¬ ((0 : Int) ≥ 8) by omega,
                 show ¬ ((7 : Int) ≤ 0) by omega, hb1,
                 show aFxAndInt 12 3 = 0 by decide, ↓reduceDIte]
      have hlit : snappy_checked_step_raw_lit_typed witnessRawOobOffBuf 2 8 12 8 = 3 * 4294967296 + 4 := by
        have h := (snappy_step_raw_lit_universal witnessRawOobOffBuf 2 8 12 8).1 (by decide) |>.2 (by decide) (by decide)
        rw [show aFxShrInt 12 2 = 3 by decide] at h; exact h
      simp only [show (1 + 1 : Int) = 2 from rfl, show (8 - 0 : Int) = 8 from rfl, hlit,
                 show ¬ ((3 * 4294967296 + 4 : Int) < 0) by omega,
                 show Int.fmod (3 * 4294967296 + 4) 4294967296 = 4 by decide,
                 show snappy_checked_div_pos_typed (3 * 4294967296 + 4) 4294967296 = 3 by decide,
                 show snappy_checked_div_pos_typed 3 2 = 1 by decide,
                 show Int.fmod 3 2 = 1 by decide, ↓reduceDIte]
      have hcpy : snappy_checked_step_raw_copy_typed witnessRawOobOffBuf 7 8 1 1 4 4 = -6 :=
        (snappy_step_raw_copy_universal witnessRawOobOffBuf 7 8 1 4 4).1.1
          (Or.inr (Or.inr (Or.inl (by rw [hb7]; decide))))
      have h2 := (snappy_validate_raw_into_empty_and_errors_universal witnessRawOobOffBuf
                   snappy_checked_snappy_meta_new_typed 0 8 1024).2.2.2 6 4 8 1 (7 - 1) (by omega)
                   (by omega) (by omega) (by omega)
      dsimp only at h2
      simp only [hb6, show aFxAndInt 1 3 = 1 by decide, show ¬ ((1 : Int) = 0) by omega,
                 show (6 + 1 : Int) = 7 from rfl, show (8 - 4 : Int) = 4 from rfl, hcpy, ↓reduceIte] at h2
      rw [show (1 + (1 + 4) : Int) = 6 from rfl, show (0 + 4 : Int) = 4 from rfl,
          show (0 + 1 : Int) = 1 from rfl]
      exact h2 (by omega)
    simp only [show (0 + 1 : Int) = 1 from rfl, show (8 - 1 : Int) = 7 from rfl, hscan,
               show (-6 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_fail_rc_typed _ (-6) (by decide)
  · -- trailing byte after uncomp = 0 -> -7
    have hl : aU8VecLenTyped witnessRawTrailBuf = 2 := sparseBuf_len 2 _
    have hb0 : snappy_checked_get_u8_typed witnessRawTrailBuf 0 = 0 :=
      sparseBuf_get 2 (fun _ => 0) 0 (by omega) (by omega) (by omega) (by omega)
    rw [(snappy_validate_raw_into_empty_and_errors_universal witnessRawTrailBuf
          snappy_checked_snappy_meta_new_typed 0 2 1024).2.1 (by decide) (by omega) (by omega)
          (by rw [hl]; omega) (by omega) hb0]
    exact meta_fail_rc_typed _ (-7) (by decide)

private def framedMixedFn : Nat → Int
  -- [0..10): Stream Identifier 0xFF 0x06 0x00 0x00 "sNaPpY"
  | 0 => 255 | 1 => 6 | 2 => 0 | 3 => 0 | 4 => 115 | 5 => 78 | 6 => 97 | 7 => 80 | 8 => 112 | 9 => 89
  -- [10..26): 0x00 Compressed chunk, clen=12 (4B CRC + 8B raw block [8, 12, 65, 66, 67, 68, 1, 4])
  | 10 => 0 | 11 => 12 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 8 | 19 => 12 | 20 => 65 | 21 => 66 | 22 => 67 | 23 => 68 | 24 => 1 | 25 => 4
  -- [26..35): 0x01 Uncompressed chunk, clen=5 (4B exact masked CRC-32C of "A" + [65])
  | 26 => 1 | 27 => 5 | 28 => 0 | 29 => 0 | 30 => 179 | 31 => 173 | 32 => 96 | 33 => 62 | 34 => 65
  -- [35..39): 0xFE Padding chunk, clen=0
  | 35 => 254 | 36 => 0 | 37 => 0 | 38 => 0
  -- [39..43): 0x80 Skippable chunk, clen=0
  | 39 => 128 | 40 => 0 | 41 => 0 | 42 => 0
  | _ => 0

private noncomputable def witnessFramedMixedBuf : List Int := sparseBuf 43 framedMixedFn

private theorem framedMixed_get (j : Int) (hj0 : 0 ≤ j) (hj43 : j < 43) :
    snappy_checked_get_u8_typed witnessFramedMixedBuf j = framedMixedFn j.toNat := by
  have hb : 0 ≤ framedMixedFn j.toNat ∧ framedMixedFn j.toNat < 256 := by
    have hlt : j.toNat < 43 := by omega
    have hall : ∀ k : Fin 43, 0 ≤ framedMixedFn k.val ∧ framedMixedFn k.val < 256 := by decide
    exact hall ⟨j.toNat, hlt⟩
  exact sparseBuf_get 43 framedMixedFn j hj0 hj43 hb.1 hb.2

/-- 23. Concrete framed Snappy v1.1 witness: Stream ID + `0x00` Compressed chunk (literal + copy)
    + `0x01` Uncompressed chunk (verified masked CRC-32C) + `0xFE` padding + `0x80` skippable
    accepted under `FLAG-VERIFY-UNCOMP-CRC` (`flags = 2`) with exact 10-slot metadata
    `[43, 1, 9, 5, 2, 1, 1, 2, 1, 2]`. -/
theorem witness_framed_compressed_and_uncompressed_accepted :
    snappy_checked_snappy_validate_frame_into_typed
      witnessFramedMixedBuf 0 43 2 1024 16 snappy_checked_snappy_meta_new_typed =
      snappy_checked_meta_write_typed snappy_checked_snappy_meta_new_typed 43 1 9 5 2 1 1 2 1 2 := by
  have hl : aU8VecLenTyped witnessFramedMixedBuf = 43 := sparseBuf_len 43 framedMixedFn
  have hmag : snappy_checked_snappy_has_frame_magic_p_typed witnessFramedMixedBuf 0 43 = true :=
    (snappy_has_frame_magic_iff_universal witnessFramedMixedBuf 0 43).mpr
      ⟨by omega, by omega, by rw [hl]; omega,
       framedMixed_get 0 (by omega) (by omega), framedMixed_get 1 (by omega) (by omega),
       framedMixed_get 2 (by omega) (by omega), framedMixed_get 3 (by omega) (by omega),
       framedMixed_get 4 (by omega) (by omega), framedMixed_get 5 (by omega) (by omega),
       framedMixed_get 6 (by omega) (by omega), framedMixed_get 7 (by omega) (by omega),
       framedMixed_get 8 (by omega) (by omega), framedMixed_get 9 (by omega) (by omega)⟩
  unfold snappy_checked_snappy_validate_frame_into_typed
  simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
             hl, hmag,
             show snappy_checked_check_bounds_typed 43 0 43 = true by decide,
             show snappy_checked_snappy_flags_valid_p_typed 2 = true by decide,
             Bool.not_true, Bool.false_eq_true, show ¬ ((1024 : Int) < 0) by omega,
             show ¬ ((16 : Int) < 1) by omega, show decide ((16 : Int) > 1000000) = false by decide,
             Int.zero_add, ↓reduceDIte]
  -- Chunk 1: 0x00 Compressed chunk at [10..26), clen = 12
  have hc0_t : snappy_checked_get_u8_typed witnessFramedMixedBuf 10 = 0 := framedMixed_get 10 (by omega) (by omega)
  have hc0_l : snappy_checked_get_le24_typed witnessFramedMixedBuf 11 = 12 := by
    unfold snappy_checked_get_le24_typed
    rw [framedMixed_get 11 (by omega) (by omega), show (11 + 1 : Int) = 12 from rfl,
        framedMixed_get 12 (by omega) (by omega), show (11 + 2 : Int) = 13 from rfl,
        framedMixed_get 13 (by omega) (by omega)]; decide
  have hstep0 : snappy_checked_step_frame_chunk_typed witnessFramedMixedBuf 10 0 12 2 0 1024 = 2 * 131072 + 8 := by
    rw [(snappy_step_frame_chunk_dispatch_universal witnessFramedMixedBuf 10 0 12 2 0 1024).1 rfl]
    unfold snappy_checked_validate_comp_chunk_typed
    simp only [show ¬ ((12 : Int) < 4) by omega,
               show ¬ ((12 : Int) < 5) by omega,
               show (10 + 4 : Int) = 14 from rfl,
               show (14 + 4 : Int) = 18 from rfl, show (14 + 12 : Int) = 26 from rfl, ↓reduceDIte]
    have hb18 : snappy_checked_get_u8_typed witnessFramedMixedBuf 18 = 8 := framedMixed_get 18 (by omega) (by omega)
    have hb19 : snappy_checked_get_u8_typed witnessFramedMixedBuf 19 = 12 := framedMixed_get 19 (by omega) (by omega)
    have hb24 : snappy_checked_get_u8_typed witnessFramedMixedBuf 24 = 1 := framedMixed_get 24 (by omega) (by omega)
    have hb25 : snappy_checked_get_u8_typed witnessFramedMixedBuf 25 = 4 := framedMixed_get 25 (by omega) (by omega)
    have hvp : snappy_checked_parse_varint_u32_typed witnessFramedMixedBuf 18 26 = 4294967296 + 8 := by
      have h := (snappy_parse_varint_u32_universal witnessFramedMixedBuf 18 26).2.1 (by omega) (by omega)
      rw [hb18] at h; exact h
    simp only [hvp, show ¬ ((4294967296 + 8 : Int) < 0) by omega,
               show snappy_checked_div_pos_typed (4294967296 + 8) 4294967296 = 1 by decide,
               show Int.fmod (4294967296 + 8) 4294967296 = 8 by decide,
               show ¬ ((8 : Int) > 65536) by omega, show ¬ ((8 : Int) > 1024 - 0) by omega,
               show (18 + 1 : Int) = 19 from rfl, show ¬ ((19 : Int) > 26) by omega,
               show (26 - 19 : Int) = 7 from rfl, ↓reduceDIte]
    have hscan : snappy_checked_scan_raw_tags_typed witnessFramedMixedBuf 19 26 0 8 0 7 (by omega) = 2 := by
      rw [snappy_checked_scan_raw_tags_typed]
      simp only [show ¬ ((19 : Int) ≥ 26) by omega, show ¬ ((0 : Int) ≥ 8) by omega,
                 show ¬ ((7 : Int) ≤ 0) by omega, hb19, show aFxAndInt 12 3 = 0 by decide, ↓reduceDIte]
      have hlit : snappy_checked_step_raw_lit_typed witnessFramedMixedBuf 20 26 12 8 = 3 * 4294967296 + 4 := by
        have h := (snappy_step_raw_lit_universal witnessFramedMixedBuf 20 26 12 8).1 (by decide) |>.2 (by decide) (by decide)
        rw [show aFxShrInt 12 2 = 3 by decide] at h; exact h
      simp only [show (19 + 1 : Int) = 20 from rfl, show (8 - 0 : Int) = 8 from rfl, hlit,
                 show ¬ ((3 * 4294967296 + 4 : Int) < 0) by omega,
                 show Int.fmod (3 * 4294967296 + 4) 4294967296 = 4 by decide,
                 show snappy_checked_div_pos_typed (3 * 4294967296 + 4) 4294967296 = 3 by decide,
                 show snappy_checked_div_pos_typed 3 2 = 1 by decide,
                 show Int.fmod 3 2 = 1 by decide, ↓reduceDIte]
      rw [snappy_checked_scan_raw_tags_typed]
      simp only [show (19 + (1 + 4) : Int) = 24 from rfl, show (0 + 4 : Int) = 4 from rfl,
                 show (0 + 1 : Int) = 1 from rfl, show (7 - 1 : Int) = 6 from rfl,
                 show ¬ ((24 : Int) ≥ 26) by omega, show ¬ ((4 : Int) ≥ 8) by omega,
                 show ¬ ((6 : Int) ≤ 0) by omega, hb24,
                 show aFxAndInt 1 3 = 1 by decide, show ¬ ((1 : Int) = 0) by omega, ↓reduceDIte]
      have hcpy : snappy_checked_step_raw_copy_typed witnessFramedMixedBuf 25 26 1 1 4 4 = 4 * 4294967296 + 4 := by
        have h := (snappy_step_raw_copy_universal witnessFramedMixedBuf 25 26 1 4 4).1.2 (by omega)
          (by rw [hb25]; decide) (by rw [hb25]; decide) (by decide)
        rw [show aFxAndInt (aFxShrInt 1 2) 7 = 0 by decide] at h; exact h
      simp only [show (24 + 1 : Int) = 25 from rfl, show (8 - 4 : Int) = 4 from rfl, hcpy,
                 show ¬ ((4 * 4294967296 + 4 : Int) < 0) by omega,
                 show Int.fmod (4 * 4294967296 + 4) 4294967296 = 4 by decide,
                 show snappy_checked_div_pos_typed (4 * 4294967296 + 4) 4294967296 = 4 by decide,
                 show snappy_checked_div_pos_typed 4 2 = 2 by decide,
                 show ¬ (Int.fmod 4 2 = 1) by decide, ↓reduceDIte]
      rw [snappy_checked_scan_raw_tags_typed]
      simp only [show (24 + 2 : Int) = 26 from rfl, show (4 + 4 : Int) = 8 from rfl,
                 show (1 + 1 : Int) = 2 from rfl, show (26 : Int) ≥ 26 by omega, ↓reduceDIte]
    simp only [hscan, show ¬ ((2 : Int) < 0) by omega, ↓reduceDIte]
  rw [snappy_checked_scan_frame_chunks_typed]
  simp only [show ¬ ((10 : Int) ≥ 43) by omega, show ¬ ((16 : Int) ≤ 0) by omega,
             show ¬ ((43 - 10 : Int) < 4) by omega, show ¬ ((1 : Int) ≥ 16) by omega,
             hc0_t, show (10 + 1 : Int) = 11 from rfl, hc0_l,
             show ¬ ((12 : Int) > 43 - (10 + 4)) by omega, hstep0,
             show ¬ ((2 * 131072 + 8 : Int) < 0) by omega,
             show Int.fmod (2 * 131072 + 8) 131072 = 8 by decide,
             show snappy_checked_div_pos_typed (2 * 131072 + 8) 131072 = 2 by decide,
             show (decide ((0 : Int) = 0) || decide ((0 : Int) = 1)) = true by decide,
             show (decide ((0 : Int) ≥ 128) && decide ((0 : Int) < 255)) = false by decide,
             show ¬ ((0 : Int) = 1) by omega, show ¬ ((0 : Int) = 255) by omega,
             Bool.false_eq_true, ↓reduceDIte]
  -- Chunk 2: 0x01 Uncompressed chunk at [26..35), clen = 5, exact masked CRC-32C of "A"
  have hc1_t : snappy_checked_get_u8_typed witnessFramedMixedBuf 26 = 1 := framedMixed_get 26 (by omega) (by omega)
  have hc1_l : snappy_checked_get_le24_typed witnessFramedMixedBuf 27 = 5 := by
    unfold snappy_checked_get_le24_typed
    rw [framedMixed_get 27 (by omega) (by omega), show (27 + 1 : Int) = 28 from rfl,
        framedMixed_get 28 (by omega) (by omega), show (27 + 2 : Int) = 29 from rfl,
        framedMixed_get 29 (by omega) (by omega)]; decide
  have hc1_crc : snappy_checked_get_le32_typed witnessFramedMixedBuf 30 = 1046523315 := by
    unfold snappy_checked_get_le32_typed
    rw [framedMixed_get 30 (by omega) (by omega), show (30 + 1 : Int) = 31 from rfl,
        framedMixed_get 31 (by omega) (by omega), show (30 + 2 : Int) = 32 from rfl,
        framedMixed_get 32 (by omega) (by omega), show (30 + 3 : Int) = 33 from rfl,
        framedMixed_get 33 (by omega) (by omega)]; decide
  have hc1_calc : snappy_checked_snappy_mask_crc32c_typed
      (snappy_checked_snappy_crc32c_typed witnessFramedMixedBuf 34 1) = 1046523315 := by
    have h34 : snappy_checked_get_u8_typed witnessFramedMixedBuf 34 = 65 := framedMixed_get 34 (by omega) (by omega)
    have hcrc : snappy_checked_snappy_crc32c_typed witnessFramedMixedBuf 34 1 = 3782069742 := by
      unfold snappy_checked_snappy_crc32c_typed
      simp only [hl, show snappy_checked_check_span_typed 43 34 1 = true by decide,
                 Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      rw [snappy_checked_crc32c_loop_typed]
      simp only [show ¬ ((34 : Int) ≥ 34 + 1) by omega, show ¬ ((1 : Int) ≤ 0) by omega, h34, ↓reduceDIte]
      rw [snappy_checked_crc32c_loop_typed]
      simp only [show (34 + 1 : Int) ≥ 34 + 1 by omega, ↓reduceDIte]
      decide
    rw [hcrc]; decide
  have hstep1 : snappy_checked_step_frame_chunk_typed witnessFramedMixedBuf 26 1 5 2 8 1024 = 1 := by
    rw [(snappy_step_frame_chunk_dispatch_universal witnessFramedMixedBuf 26 1 5 2 8 1024).2.1 rfl]
    exact (snappy_validate_uncomp_chunk_universal witnessFramedMixedBuf 30 5 2 8 1024).2
      (by omega) (by omega) (by omega) |>.2 (Or.inr (by rw [hc1_crc, show (30 + 4 : Int) = 34 from rfl,
                                                             show (5 - 4 : Int) = 1 from rfl, hc1_calc]))
  rw [snappy_checked_scan_frame_chunks_typed]
  simp only [show (10 + 4 + 12 : Int) = 26 from rfl, show (0 + 8 : Int) = 8 from rfl,
             show (1 + 1 : Int) = 2 from rfl, show (0 + 1 : Int) = 1 from rfl,
             show (0 + 0 : Int) = 0 from rfl, show (1 + 0 : Int) = 1 from rfl,
             show (0 + 2 : Int) = 2 from rfl, show (16 - 1 : Int) = 15 from rfl,
             show ¬ ((26 : Int) ≥ 43) by omega, show ¬ ((15 : Int) ≤ 0) by omega,
             show ¬ ((43 - 26 : Int) < 4) by omega, show ¬ ((2 : Int) ≥ 16) by omega,
             hc1_t, show (26 + 1 : Int) = 27 from rfl, hc1_l,
             show ¬ ((5 : Int) > 43 - (26 + 4)) by omega, hstep1,
             show ¬ ((1 : Int) < 0) by omega, show ¬ ((1 : Int) = 0) by omega,
             show ¬ ((1 : Int) = 255) by omega,
             show (decide ((1 : Int) = 0) || decide ((1 : Int) = 1)) = true by decide,
             show (decide ((1 : Int) ≥ 128) && decide ((1 : Int) < 255)) = false by decide,
             Bool.false_eq_true, ↓reduceDIte]
  -- Chunk 3: 0xFE Padding chunk at [35..39), clen = 0
  have hc2_t : snappy_checked_get_u8_typed witnessFramedMixedBuf 35 = 254 := framedMixed_get 35 (by omega) (by omega)
  have hc2_l : snappy_checked_get_le24_typed witnessFramedMixedBuf 36 = 0 := by
    unfold snappy_checked_get_le24_typed
    rw [framedMixed_get 36 (by omega) (by omega), show (36 + 1 : Int) = 37 from rfl,
        framedMixed_get 37 (by omega) (by omega), show (36 + 2 : Int) = 38 from rfl,
        framedMixed_get 38 (by omega) (by omega)]; decide
  have hstep2 : snappy_checked_step_frame_chunk_typed witnessFramedMixedBuf 35 254 0 2 9 1024 = 0 :=
    (snappy_step_frame_chunk_dispatch_universal witnessFramedMixedBuf 35 254 0 2 9 1024).2.2.2.1
      (by omega) (by omega) |>.2 (by decide)
  rw [snappy_checked_scan_frame_chunks_typed]
  simp only [show (26 + 4 + 5 : Int) = 35 from rfl, show (8 + 1 : Int) = 9 from rfl,
             show (2 + 1 : Int) = 3 from rfl, show (1 + 1 : Int) = 2 from rfl,
             show (1 + 0 : Int) = 1 from rfl, show (0 + 1 : Int) = 1 from rfl,
             show (0 + 0 : Int) = 0 from rfl, show (2 + 0 : Int) = 2 from rfl,
             show (15 - 1 : Int) = 14 from rfl,
             show ¬ ((35 : Int) ≥ 43) by omega, show ¬ ((14 : Int) ≤ 0) by omega,
             show ¬ ((43 - 35 : Int) < 4) by omega, show ¬ ((3 : Int) ≥ 16) by omega,
             hc2_t, show (35 + 1 : Int) = 36 from rfl, hc2_l,
             show ¬ ((0 : Int) > 43 - (35 + 4)) by omega, hstep2,
             show ¬ ((0 : Int) < 0) by omega, show ¬ ((254 : Int) = 0) by omega,
             show ¬ ((254 : Int) = 1) by omega, show ¬ ((254 : Int) = 255) by omega,
             show (decide ((254 : Int) = 0) || decide ((254 : Int) = 1)) = false by decide,
             show (decide ((254 : Int) ≥ 128) && decide ((254 : Int) < 255)) = true by decide,
             Bool.false_eq_true, ↓reduceDIte]
  -- Chunk 4: 0x80 Skippable chunk at [39..43), clen = 0
  have hc3_t : snappy_checked_get_u8_typed witnessFramedMixedBuf 39 = 128 := framedMixed_get 39 (by omega) (by omega)
  have hc3_l : snappy_checked_get_le24_typed witnessFramedMixedBuf 40 = 0 := by
    unfold snappy_checked_get_le24_typed
    rw [framedMixed_get 40 (by omega) (by omega), show (40 + 1 : Int) = 41 from rfl,
        framedMixed_get 41 (by omega) (by omega), show (40 + 2 : Int) = 42 from rfl,
        framedMixed_get 42 (by omega) (by omega)]; decide
  have hstep3 : snappy_checked_step_frame_chunk_typed witnessFramedMixedBuf 39 128 0 2 9 1024 = 0 :=
    (snappy_step_frame_chunk_dispatch_universal witnessFramedMixedBuf 39 128 0 2 9 1024).2.2.2.1
      (by omega) (by omega) |>.2 (by decide)
  rw [snappy_checked_scan_frame_chunks_typed]
  simp only [show (35 + 4 + 0 : Int) = 39 from rfl, show (9 + 0 : Int) = 9 from rfl,
             show (3 + 1 : Int) = 4 from rfl, show (2 + 0 : Int) = 2 from rfl,
             show (1 + 0 : Int) = 1 from rfl, show (0 + 1 : Int) = 1 from rfl,
             show (14 - 1 : Int) = 13 from rfl,
             show ¬ ((39 : Int) ≥ 43) by omega, show ¬ ((13 : Int) ≤ 0) by omega,
             show ¬ ((43 - 39 : Int) < 4) by omega, show ¬ ((4 : Int) ≥ 16) by omega,
             hc3_t, show (39 + 1 : Int) = 40 from rfl, hc3_l,
             show ¬ ((0 : Int) > 43 - (39 + 4)) by omega, hstep3,
             show ¬ ((0 : Int) < 0) by omega, show ¬ ((128 : Int) = 0) by omega,
             show ¬ ((128 : Int) = 1) by omega, show ¬ ((128 : Int) = 255) by omega,
             show (decide ((128 : Int) = 0) || decide ((128 : Int) = 1)) = false by decide,
             show (decide ((128 : Int) ≥ 128) && decide ((128 : Int) < 255)) = true by decide,
             Bool.false_eq_true, ↓reduceDIte]
  exact (snappy_scan_frame_chunks_terminal_and_bounds_universal witnessFramedMixedBuf
    snappy_checked_snappy_meta_new_typed 43 43 2 1024 16 9 5 2 1 1 2 1 2 12 (by omega)).1
    (by omega) |>.2 (Or.inl (by omega))

private def streamIdByte : Nat → Int
  | 0 => 255 | 1 => 6 | 2 => 0 | 3 => 0 | 4 => 115 | 5 => 78 | 6 => 97 | 7 => 80 | 8 => 112 | 9 => 89
  | _ => 0

private noncomputable def witnessBadMagicBuf : List Int := sparseBuf 10 (fun _ => 0)
private noncomputable def witnessEmptyFrameBuf : List Int := sparseBuf 10 streamIdByte
private noncomputable def witnessUnskipBuf : List Int :=
  sparseBuf 14 (fun i => if i < 10 then streamIdByte i else if i == 10 then 2 else 0)
private noncomputable def witnessMissingCrcBuf : List Int :=
  sparseBuf 17 (fun i => if i < 10 then streamIdByte i else if i == 10 then 1 else if i == 11 then 3 else 0)
private noncomputable def witnessBadCrcBuf : List Int :=
  sparseBuf 19 (fun i => if i < 10 then streamIdByte i else if i == 10 then 1 else if i == 11 then 5
                          else if i == 18 then 65 else 0)
private noncomputable def witnessForbidPadBuf : List Int :=
  sparseBuf 14 (fun i => if i < 10 then streamIdByte i else if i == 10 then 254 else 0)
private noncomputable def witnessCompTooShortBuf : List Int :=
  sparseBuf 18 (fun i => if i < 10 then streamIdByte i else if i == 10 then 0 else if i == 11 then 4 else 0)

private theorem streamIdPrefix_magic (n : Nat) (hn : 10 ≤ n) (f : Nat → Int)
    (hf : ∀ k : Nat, k < 10 → f k = streamIdByte k) :
    snappy_checked_snappy_has_frame_magic_p_typed (sparseBuf n f) 0 (n : Int) = true := by
  have hget : ∀ k : Nat, k < 10 →
      snappy_checked_get_u8_typed (sparseBuf n f) (k : Int) = streamIdByte k := by
    intro k hk
    have hb : 0 ≤ streamIdByte k ∧ streamIdByte k < 256 := by
      have hall : ∀ x : Fin 10, 0 ≤ streamIdByte x.val ∧ streamIdByte x.val < 256 := by decide
      exact hall ⟨k, hk⟩
    have h := sparseBuf_get n f (k : Int) (by omega) (by omega)
      (by simp only [Int.toNat_natCast]; rw [hf k hk]; exact hb.1)
      (by simp only [Int.toNat_natCast]; rw [hf k hk]; exact hb.2)
    simpa [Int.toNat_natCast, hf k hk] using h
  exact (snappy_has_frame_magic_iff_universal (sparseBuf n f) 0 (n : Int)).mpr
    ⟨by omega, by omega, by rw [sparseBuf_len]; omega,
     hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
     hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
     hget 8 (by omega), hget 9 (by omega)⟩

/-- 24. Concrete framed Snappy & encoder anti-CVE rejection witnesses covering
    `-2` (bad magic), `-3` (reserved unskippable `0x02`), `-7` (missing 4-byte CRC),
    `-8` (bad masked CRC-32C under bit 2), `-9` (padding under bit 4),
    `-10` (empty stream under bit 8), `-11` (compressed chunk `clen = 4 < 5`),
    and `-12` (undersized encoder destination). -/
theorem witness_framed_anti_cve_rejections :
    snappy_checked_snappy_validate_typed witnessBadMagicBuf 0 10 0 1024 8 = -2 ∧
    snappy_checked_snappy_validate_typed witnessUnskipBuf 0 14 0 1024 8 = -3 ∧
    snappy_checked_snappy_validate_typed witnessMissingCrcBuf 0 17 0 1024 8 = -7 ∧
    snappy_checked_snappy_validate_typed witnessBadCrcBuf 0 19 2 1024 8 = -8 ∧
    snappy_checked_snappy_validate_typed witnessForbidPadBuf 0 14 4 1024 8 = -9 ∧
    snappy_checked_snappy_validate_typed witnessEmptyFrameBuf 0 10 8 1024 8 = -10 ∧
    snappy_checked_snappy_validate_typed witnessCompTooShortBuf 0 18 0 1024 8 = -11 ∧
    snappy_checked_snappy_encode_frame_check_typed 9 20 0 = -12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · -- -2 bad magic
    have hl : aU8VecLenTyped witnessBadMagicBuf = 10 := sparseBuf_len 10 _
    have hnm : snappy_checked_snappy_has_frame_magic_p_typed witnessBadMagicBuf 0 10 = false := by
      cases h : snappy_checked_snappy_has_frame_magic_p_typed witnessBadMagicBuf 0 10
      · rfl
      · have h0 := ((snappy_has_frame_magic_iff_universal witnessBadMagicBuf 0 10).mp h).2.2.2.1
        have hz : snappy_checked_get_u8_typed witnessBadMagicBuf 0 = 0 :=
          sparseBuf_get 10 (fun _ => 0) 0 (by omega) (by omega) (by omega) (by omega)
        omega
    unfold snappy_checked_snappy_validate_typed
    rw [((snappy_validate_frame_into_guards_universal witnessBadMagicBuf
          snappy_checked_snappy_meta_new_typed 0 10 0 1024 8).2 (by decide)).2
          (by rw [hl]; decide) (by decide) (by omega) (by omega) (by omega) hnm]
    exact meta_fail_rc_typed _ (-2) (by decide)
  · -- -3 reserved unskippable 0x02
    have hl : aU8VecLenTyped witnessUnskipBuf = 14 := sparseBuf_len 14 _
    have hmag : snappy_checked_snappy_has_frame_magic_p_typed witnessUnskipBuf 0 14 = true :=
      streamIdPrefix_magic 14 (by omega) _ (fun k hk => by simp [hk])
    unfold snappy_checked_snappy_validate_typed snappy_checked_snappy_validate_frame_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hmag, show snappy_checked_check_bounds_typed 14 0 14 = true by decide,
               show snappy_checked_snappy_flags_valid_p_typed 0 = true by decide,
               Bool.not_true, Bool.false_eq_true, show ¬ ((1024 : Int) < 0) by omega,
               show ¬ ((8 : Int) < 1) by omega, show decide ((8 : Int) > 1000000) = false by decide,
               Int.zero_add, ↓reduceDIte]
    have ht : snappy_checked_get_u8_typed witnessUnskipBuf 10 = 2 :=
      sparseBuf_get 14 _ 10 (by omega) (by omega) (by decide) (by decide)
    have hcl : snappy_checked_get_le24_typed witnessUnskipBuf 11 = 0 := by
      have h11 : snappy_checked_get_u8_typed witnessUnskipBuf 11 = 0 :=
        sparseBuf_get 14 _ 11 (by omega) (by omega) (by decide) (by decide)
      have h12 : snappy_checked_get_u8_typed witnessUnskipBuf 12 = 0 :=
        sparseBuf_get 14 _ 12 (by omega) (by omega) (by decide) (by decide)
      have h13 : snappy_checked_get_u8_typed witnessUnskipBuf 13 = 0 :=
        sparseBuf_get 14 _ 13 (by omega) (by omega) (by decide) (by decide)
      unfold snappy_checked_get_le24_typed
      rw [h11, show (11 + 1 : Int) = 12 from rfl, h12, show (11 + 2 : Int) = 13 from rfl, h13]; decide
    rw [snappy_checked_scan_frame_chunks_typed]
    simp only [show ¬ ((10 : Int) ≥ 14) by omega, show ¬ ((8 : Int) ≤ 0) by omega,
               show ¬ ((14 - 10 : Int) < 4) by omega, show ¬ ((1 : Int) ≥ 8) by omega,
               ht, show (10 + 1 : Int) = 11 from rfl, hcl,
               show ¬ ((0 : Int) > 14 - (10 + 4)) by omega,
               (snappy_step_frame_chunk_dispatch_universal witnessUnskipBuf 10 2 0 0 0 1024).2.2.2.2
                 (by omega) (by omega),
               show (-3 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_fail_rc_typed _ (-3) (by decide)
  · -- -7 missing 4-byte CRC (clen = 3)
    have hl : aU8VecLenTyped witnessMissingCrcBuf = 17 := sparseBuf_len 17 _
    have hmag : snappy_checked_snappy_has_frame_magic_p_typed witnessMissingCrcBuf 0 17 = true :=
      streamIdPrefix_magic 17 (by omega) _ (fun k hk => by simp [hk])
    unfold snappy_checked_snappy_validate_typed snappy_checked_snappy_validate_frame_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hmag, show snappy_checked_check_bounds_typed 17 0 17 = true by decide,
               show snappy_checked_snappy_flags_valid_p_typed 0 = true by decide,
               Bool.not_true, Bool.false_eq_true, show ¬ ((1024 : Int) < 0) by omega,
               show ¬ ((8 : Int) < 1) by omega, show decide ((8 : Int) > 1000000) = false by decide,
               Int.zero_add, ↓reduceDIte]
    have ht : snappy_checked_get_u8_typed witnessMissingCrcBuf 10 = 1 :=
      sparseBuf_get 17 _ 10 (by omega) (by omega) (by decide) (by decide)
    have hcl : snappy_checked_get_le24_typed witnessMissingCrcBuf 11 = 3 := by
      have h11 : snappy_checked_get_u8_typed witnessMissingCrcBuf 11 = 3 :=
        sparseBuf_get 17 _ 11 (by omega) (by omega) (by decide) (by decide)
      have h12 : snappy_checked_get_u8_typed witnessMissingCrcBuf 12 = 0 :=
        sparseBuf_get 17 _ 12 (by omega) (by omega) (by decide) (by decide)
      have h13 : snappy_checked_get_u8_typed witnessMissingCrcBuf 13 = 0 :=
        sparseBuf_get 17 _ 13 (by omega) (by omega) (by decide) (by decide)
      unfold snappy_checked_get_le24_typed
      rw [h11, show (11 + 1 : Int) = 12 from rfl, h12, show (11 + 2 : Int) = 13 from rfl, h13]; decide
    have hst : snappy_checked_step_frame_chunk_typed witnessMissingCrcBuf 10 1 3 0 0 1024 = -7 := by
      rw [(snappy_step_frame_chunk_dispatch_universal witnessMissingCrcBuf 10 1 3 0 0 1024).2.1 rfl]
      exact (snappy_validate_uncomp_chunk_universal witnessMissingCrcBuf 14 3 0 0 1024).1 (Or.inl (by omega))
    rw [snappy_checked_scan_frame_chunks_typed]
    simp only [show ¬ ((10 : Int) ≥ 17) by omega, show ¬ ((8 : Int) ≤ 0) by omega,
               show ¬ ((17 - 10 : Int) < 4) by omega, show ¬ ((1 : Int) ≥ 8) by omega,
               ht, show (10 + 1 : Int) = 11 from rfl, hcl,
               show ¬ ((3 : Int) > 17 - (10 + 4)) by omega, hst,
               show (-7 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_fail_rc_typed _ (-7) (by decide)
  · -- -8 bad masked CRC-32C on 0x01 with flags = 2
    have hl : aU8VecLenTyped witnessBadCrcBuf = 19 := sparseBuf_len 19 _
    have hmag : snappy_checked_snappy_has_frame_magic_p_typed witnessBadCrcBuf 0 19 = true :=
      streamIdPrefix_magic 19 (by omega) _ (fun k hk => by simp [hk])
    unfold snappy_checked_snappy_validate_typed snappy_checked_snappy_validate_frame_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hmag, show snappy_checked_check_bounds_typed 19 0 19 = true by decide,
               show snappy_checked_snappy_flags_valid_p_typed 2 = true by decide,
               Bool.not_true, Bool.false_eq_true, show ¬ ((1024 : Int) < 0) by omega,
               show ¬ ((8 : Int) < 1) by omega, show decide ((8 : Int) > 1000000) = false by decide,
               Int.zero_add, ↓reduceDIte]
    have ht : snappy_checked_get_u8_typed witnessBadCrcBuf 10 = 1 :=
      sparseBuf_get 19 _ 10 (by omega) (by omega) (by decide) (by decide)
    have hcl : snappy_checked_get_le24_typed witnessBadCrcBuf 11 = 5 := by
      have h11 : snappy_checked_get_u8_typed witnessBadCrcBuf 11 = 5 :=
        sparseBuf_get 19 _ 11 (by omega) (by omega) (by decide) (by decide)
      have h12 : snappy_checked_get_u8_typed witnessBadCrcBuf 12 = 0 :=
        sparseBuf_get 19 _ 12 (by omega) (by omega) (by decide) (by decide)
      have h13 : snappy_checked_get_u8_typed witnessBadCrcBuf 13 = 0 :=
        sparseBuf_get 19 _ 13 (by omega) (by omega) (by decide) (by decide)
      unfold snappy_checked_get_le24_typed
      rw [h11, show (11 + 1 : Int) = 12 from rfl, h12, show (11 + 2 : Int) = 13 from rfl, h13]; decide
    have hstored : snappy_checked_get_le32_typed witnessBadCrcBuf 14 = 0 := by
      have h14 : snappy_checked_get_u8_typed witnessBadCrcBuf 14 = 0 :=
        sparseBuf_get 19 _ 14 (by omega) (by omega) (by decide) (by decide)
      have h15 : snappy_checked_get_u8_typed witnessBadCrcBuf 15 = 0 :=
        sparseBuf_get 19 _ 15 (by omega) (by omega) (by decide) (by decide)
      have h16 : snappy_checked_get_u8_typed witnessBadCrcBuf 16 = 0 :=
        sparseBuf_get 19 _ 16 (by omega) (by omega) (by decide) (by decide)
      have h17 : snappy_checked_get_u8_typed witnessBadCrcBuf 17 = 0 :=
        sparseBuf_get 19 _ 17 (by omega) (by omega) (by decide) (by decide)
      unfold snappy_checked_get_le32_typed
      rw [h14, show (14 + 1 : Int) = 15 from rfl, h15, show (14 + 2 : Int) = 16 from rfl,
          h16, show (14 + 3 : Int) = 17 from rfl, h17]; decide
    have hcalc : snappy_checked_snappy_mask_crc32c_typed
        (snappy_checked_snappy_crc32c_typed witnessBadCrcBuf 18 1) = 1046523315 := by
      have h18 : snappy_checked_get_u8_typed witnessBadCrcBuf 18 = 65 :=
        sparseBuf_get 19 _ 18 (by omega) (by omega) (by decide) (by decide)
      have hcrc : snappy_checked_snappy_crc32c_typed witnessBadCrcBuf 18 1 = 3782069742 := by
        unfold snappy_checked_snappy_crc32c_typed
        simp only [hl, show snappy_checked_check_span_typed 19 18 1 = true by decide,
                   Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
        rw [snappy_checked_crc32c_loop_typed]
        simp only [show ¬ ((18 : Int) ≥ 18 + 1) by omega, show ¬ ((1 : Int) ≤ 0) by omega, h18, ↓reduceDIte]
        rw [snappy_checked_crc32c_loop_typed]
        simp only [show (18 + 1 : Int) ≥ 18 + 1 by omega, ↓reduceDIte]
        decide
      rw [hcrc]; decide
    have hst : snappy_checked_step_frame_chunk_typed witnessBadCrcBuf 10 1 5 2 0 1024 = -8 := by
      rw [(snappy_step_frame_chunk_dispatch_universal witnessBadCrcBuf 10 1 5 2 0 1024).2.1 rfl]
      exact (snappy_validate_uncomp_chunk_universal witnessBadCrcBuf 14 5 2 0 1024).2
        (by omega) (by omega) (by omega) |>.1 (by decide)
        (by rw [hstored, show (14 + 4 : Int) = 18 from rfl, show (5 - 4 : Int) = 1 from rfl, hcalc]; decide)
    rw [snappy_checked_scan_frame_chunks_typed]
    simp only [show ¬ ((10 : Int) ≥ 19) by omega, show ¬ ((8 : Int) ≤ 0) by omega,
               show ¬ ((19 - 10 : Int) < 4) by omega, show ¬ ((1 : Int) ≥ 8) by omega,
               ht, show (10 + 1 : Int) = 11 from rfl, hcl,
               show ¬ ((5 : Int) > 19 - (10 + 4)) by omega, hst,
               show (-8 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_fail_rc_typed _ (-8) (by decide)
  · -- -9 padding chunk forbidden under flags = 4
    have hl : aU8VecLenTyped witnessForbidPadBuf = 14 := sparseBuf_len 14 _
    have hmag : snappy_checked_snappy_has_frame_magic_p_typed witnessForbidPadBuf 0 14 = true :=
      streamIdPrefix_magic 14 (by omega) _ (fun k hk => by simp [hk])
    unfold snappy_checked_snappy_validate_typed snappy_checked_snappy_validate_frame_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hmag, show snappy_checked_check_bounds_typed 14 0 14 = true by decide,
               show snappy_checked_snappy_flags_valid_p_typed 4 = true by decide,
               Bool.not_true, Bool.false_eq_true, show ¬ ((1024 : Int) < 0) by omega,
               show ¬ ((8 : Int) < 1) by omega, show decide ((8 : Int) > 1000000) = false by decide,
               Int.zero_add, ↓reduceDIte]
    have ht : snappy_checked_get_u8_typed witnessForbidPadBuf 10 = 254 :=
      sparseBuf_get 14 _ 10 (by omega) (by omega) (by decide) (by decide)
    have hcl : snappy_checked_get_le24_typed witnessForbidPadBuf 11 = 0 := by
      have h11 : snappy_checked_get_u8_typed witnessForbidPadBuf 11 = 0 :=
        sparseBuf_get 14 _ 11 (by omega) (by omega) (by decide) (by decide)
      have h12 : snappy_checked_get_u8_typed witnessForbidPadBuf 12 = 0 :=
        sparseBuf_get 14 _ 12 (by omega) (by omega) (by decide) (by decide)
      have h13 : snappy_checked_get_u8_typed witnessForbidPadBuf 13 = 0 :=
        sparseBuf_get 14 _ 13 (by omega) (by omega) (by decide) (by decide)
      unfold snappy_checked_get_le24_typed
      rw [h11, show (11 + 1 : Int) = 12 from rfl, h12, show (11 + 2 : Int) = 13 from rfl, h13]; decide
    have hst : snappy_checked_step_frame_chunk_typed witnessForbidPadBuf 10 254 0 4 0 1024 = -9 :=
      (snappy_step_frame_chunk_dispatch_universal witnessForbidPadBuf 10 254 0 4 0 1024).2.2.2.1
        (by omega) (by omega) |>.1 (by decide)
    rw [snappy_checked_scan_frame_chunks_typed]
    simp only [show ¬ ((10 : Int) ≥ 14) by omega, show ¬ ((8 : Int) ≤ 0) by omega,
               show ¬ ((14 - 10 : Int) < 4) by omega, show ¬ ((1 : Int) ≥ 8) by omega,
               ht, show (10 + 1 : Int) = 11 from rfl, hcl,
               show ¬ ((0 : Int) > 14 - (10 + 4)) by omega, hst,
               show (-9 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_fail_rc_typed _ (-9) (by decide)
  · -- -10 empty framed stream forbidden under flags = 8
    have hl : aU8VecLenTyped witnessEmptyFrameBuf = 10 := sparseBuf_len 10 _
    have hmag : snappy_checked_snappy_has_frame_magic_p_typed witnessEmptyFrameBuf 0 10 = true :=
      streamIdPrefix_magic 10 (by omega) _ (fun _ _ => rfl)
    unfold snappy_checked_snappy_validate_typed snappy_checked_snappy_validate_frame_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hmag, show snappy_checked_check_bounds_typed 10 0 10 = true by decide,
               show snappy_checked_snappy_flags_valid_p_typed 8 = true by decide,
               Bool.not_true, Bool.false_eq_true, show ¬ ((1024 : Int) < 0) by omega,
               show ¬ ((8 : Int) < 1) by omega, show decide ((8 : Int) > 1000000) = false by decide,
               Int.zero_add, ↓reduceDIte]
    rw [(snappy_scan_frame_chunks_terminal_and_bounds_universal witnessEmptyFrameBuf
          snappy_checked_snappy_meta_new_typed 10 10 8 1024 8 0 1 0 0 0 0 1 0 8 (by omega)).1
          (by omega) |>.1 rfl (by decide)]
    exact meta_fail_rc_typed _ (-10) (by decide)
  · -- -11 compressed chunk payload too short (clen = 4 < 5)
    have hl : aU8VecLenTyped witnessCompTooShortBuf = 18 := sparseBuf_len 18 _
    have hmag : snappy_checked_snappy_has_frame_magic_p_typed witnessCompTooShortBuf 0 18 = true :=
      streamIdPrefix_magic 18 (by omega) _ (fun k hk => by simp [hk])
    unfold snappy_checked_snappy_validate_typed snappy_checked_snappy_validate_frame_into_typed
    simp only [show ¬ (aI64VecLenTyped snappy_checked_snappy_meta_new_typed < 10) by decide,
               hl, hmag, show snappy_checked_check_bounds_typed 18 0 18 = true by decide,
               show snappy_checked_snappy_flags_valid_p_typed 0 = true by decide,
               Bool.not_true, Bool.false_eq_true, show ¬ ((1024 : Int) < 0) by omega,
               show ¬ ((8 : Int) < 1) by omega, show decide ((8 : Int) > 1000000) = false by decide,
               Int.zero_add, ↓reduceDIte]
    have ht : snappy_checked_get_u8_typed witnessCompTooShortBuf 10 = 0 :=
      sparseBuf_get 18 _ 10 (by omega) (by omega) (by decide) (by decide)
    have hcl : snappy_checked_get_le24_typed witnessCompTooShortBuf 11 = 4 := by
      have h11 : snappy_checked_get_u8_typed witnessCompTooShortBuf 11 = 4 :=
        sparseBuf_get 18 _ 11 (by omega) (by omega) (by decide) (by decide)
      have h12 : snappy_checked_get_u8_typed witnessCompTooShortBuf 12 = 0 :=
        sparseBuf_get 18 _ 12 (by omega) (by omega) (by decide) (by decide)
      have h13 : snappy_checked_get_u8_typed witnessCompTooShortBuf 13 = 0 :=
        sparseBuf_get 18 _ 13 (by omega) (by omega) (by decide) (by decide)
      unfold snappy_checked_get_le24_typed
      rw [h11, show (11 + 1 : Int) = 12 from rfl, h12, show (11 + 2 : Int) = 13 from rfl, h13]; decide
    have hst : snappy_checked_step_frame_chunk_typed witnessCompTooShortBuf 10 0 4 0 0 1024 = -11 := by
      rw [(snappy_step_frame_chunk_dispatch_universal witnessCompTooShortBuf 10 0 4 0 0 1024).1 rfl]
      exact (snappy_validate_comp_chunk_universal witnessCompTooShortBuf 14 4 0 1024).2.1
        (by omega) (by omega)
    rw [snappy_checked_scan_frame_chunks_typed]
    simp only [show ¬ ((10 : Int) ≥ 18) by omega, show ¬ ((8 : Int) ≤ 0) by omega,
               show ¬ ((18 - 10 : Int) < 4) by omega, show ¬ ((1 : Int) ≥ 8) by omega,
               ht, show (10 + 1 : Int) = 11 from rfl, hcl,
               show ¬ ((4 : Int) > 18 - (10 + 4)) by omega, hst,
               show (-11 : Int) < 0 by omega, ↓reduceDIte]
    exact meta_fail_rc_typed _ (-11) (by decide)

private noncomputable def witnessDst31CanaryBuf : List Int :=
  sparseBuf 31 (fun _ => 170)

/-- 25. Concrete encoder round-trip & canary preservation witness:
    encoding `"123456789"` (9 bytes) at `wp = 2` into a 31-byte `0xAA` (`170`) canary buffer
    produces a 27-byte framed stream `[2..29)` that validates under strict `flags = 14`
    (`FLAG-VERIFY-UNCOMP-CRC | FLAG-FORBID-SKIPPABLE | FLAG-FORBID-EMPTY-STREAM`) with
    `rc = 29`, `snappy-valid? = true`, and untouched `0xAA` canaries at indices `0, 1, 29, 30`. -/
theorem witness_encode_frame_roundtrip_and_canary_preservation :
    let out := snappy_checked_snappy_encode_frame_into_typed
                 witness123456789Buf 0 9 witnessDst31CanaryBuf 2
    snappy_checked_snappy_encode_frame_check_typed 9 31 2 = 27 ∧
    snappy_checked_snappy_validate_typed out 2 29 14 1024 8 = 29 ∧
    snappy_checked_snappy_valid_p_typed out 2 29 14 1024 8 = true ∧
    snappy_checked_get_u8_typed out 0 = 170 ∧
    snappy_checked_get_u8_typed out 1 = 170 ∧
    snappy_checked_get_u8_typed out 29 = 170 ∧
    snappy_checked_get_u8_typed out 30 = 170 := by
  have hsl : aU8VecLenTyped witness123456789Buf = 9 := sparseBuf_len 9 _
  have hdl : aU8VecLenTyped witnessDst31CanaryBuf = 31 := sparseBuf_len 31 _
  have hrt := snappy_encode_frame_into_single_chunk_roundtrip_universal
    witness123456789Buf witnessDst31CanaryBuf snappy_checked_snappy_meta_new_typed
    0 9 2 14 1024 8 (by omega) (by omega) (by omega) (by rw [hsl]; omega)
    (by omega) (by rw [hdl]; omega) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨by decide, hrt.2.2.2.2.1, hrt.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [hrt.2.1 0 (Or.inl (by omega))]
    exact sparseBuf_get 31 (fun _ => 170) 0 (by omega) (by omega) (by omega) (by omega)
  · rw [hrt.2.1 1 (Or.inl (by omega))]
    exact sparseBuf_get 31 (fun _ => 170) 1 (by omega) (by omega) (by omega) (by omega)
  · rw [hrt.2.1 29 (Or.inr (by omega))]
    exact sparseBuf_get 31 (fun _ => 170) 29 (by omega) (by omega) (by omega) (by omega)
  · rw [hrt.2.1 30 (Or.inr (by omega))]
    exact sparseBuf_get 31 (fun _ => 170) 30 (by omega) (by omega) (by omega) (by omega)

end SnappyCheckedProof

#print axioms SnappyCheckedProof.snappy_flags_valid_iff_universal
#print axioms SnappyCheckedProof.snappy_has_frame_magic_iff_universal
#print axioms SnappyCheckedProof.snappy_crc32c_empty_bad_args_and_mask_universal
#print axioms SnappyCheckedProof.snappy_crc32c_step_exact_universal
#print axioms SnappyCheckedProof.snappy_meta_new_clear_short_and_fail_universal
#print axioms SnappyCheckedProof.snappy_parse_varint_u32_universal
#print axioms SnappyCheckedProof.snappy_step_raw_lit_universal
#print axioms SnappyCheckedProof.snappy_step_raw_copy_universal
#print axioms SnappyCheckedProof.snappy_validate_raw_into_guards_universal
#print axioms SnappyCheckedProof.snappy_validate_raw_into_empty_and_errors_universal
#print axioms SnappyCheckedProof.snappy_validate_comp_chunk_universal
#print axioms SnappyCheckedProof.snappy_validate_uncomp_chunk_universal
#print axioms SnappyCheckedProof.snappy_step_frame_chunk_dispatch_universal
#print axioms SnappyCheckedProof.snappy_validate_frame_into_guards_universal
#print axioms SnappyCheckedProof.snappy_scan_frame_chunks_terminal_and_bounds_universal
#print axioms SnappyCheckedProof.snappy_encode_frame_size_and_check_universal
#print axioms SnappyCheckedProof.snappy_encode_frame_into_error_untouched_universal
#print axioms SnappyCheckedProof.snappy_encode_frame_into_empty_roundtrip_universal
#print axioms SnappyCheckedProof.snappy_encode_frame_into_single_chunk_roundtrip_universal
#print axioms SnappyCheckedProof.snappy_err_msg_and_wrappers_universal
#print axioms SnappyCheckedProof.witness_crc32c_123456789_and_mask
#print axioms SnappyCheckedProof.witness_raw_block_lit_and_copy_accepted_and_rejected
#print axioms SnappyCheckedProof.witness_framed_compressed_and_uncompressed_accepted
#print axioms SnappyCheckedProof.witness_framed_anti_cve_rejections
#print axioms SnappyCheckedProof.witness_encode_frame_roundtrip_and_canary_preservation
