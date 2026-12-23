-- @alien-proof: extracted
/-
  EbmlCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/ebml_checked.aln` (EBML v1 RFC 8794
  and Matroska/WebM container anti-CVE validator and canonical single-track encoder),
  extracted mechanically into `EbmlCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import EbmlCheckedExtracted

namespace EbmlCheckedProof
open AlienPrelude EbmlCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Private Vector, Arithmetic, Bitwise, and Witness Buffer Helpers -/

private theorem i64Len_nonneg (xs : List Int) : 0 ≤ aI64VecLenTyped xs := by
  unfold aI64VecLenTyped
  exact Int.natCast_nonneg _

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
    aI64VecLenTyped (ebml_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold ebml_checked_put_i64_typed; split
  · exact i64Len_set mt i v
  · rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (ebml_checked_put_i64_typed mt i v) i = v := by
  unfold ebml_checked_put_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (ebml_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold ebml_checked_put_i64_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64Ref_set_ne mt i j v (by omega) hj hne
  · rfl

private theorem get_i64_in_bounds (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    ebml_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold ebml_checked_get_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem inc_i64_len (mt : List Int) (i : Int) :
    aI64VecLenTyped (ebml_checked_inc_i64_typed mt i) = aI64VecLenTyped mt := by
  unfold ebml_checked_inc_i64_typed; exact put_i64_len mt i _

private theorem inc_i64_ref_same (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (ebml_checked_inc_i64_typed mt i) i = aI64VecRefTyped mt i + 1 := by
  unfold ebml_checked_inc_i64_typed
  rw [put_i64_ref_same mt i _ h0 h1, get_i64_in_bounds mt i h0 h1]

private theorem inc_i64_ref_ne (mt : List Int) (i j : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (ebml_checked_inc_i64_typed mt i) j = aI64VecRefTyped mt j := by
  unfold ebml_checked_inc_i64_typed; exact put_i64_ref_ne mt i j _ hj hne

private theorem meta_rc_in_bounds (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    ebml_checked_ebml_meta_rc_typed mt = aI64VecRefTyped mt 0 := by
  unfold ebml_checked_ebml_meta_rc_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  exact get_i64_in_bounds mt 0 (by omega) (by omega)

private theorem clear_short_meta_loop_len (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (ebml_checked_clear_short_meta_loop_typed mt i rem hrem) = aI64VecLenTyped mt := by
  fun_induction ebml_checked_clear_short_meta_loop_typed mt i rem hrem
  · rfl
  · rfl
  · rename_i ih
    rw [ih, put_i64_len]

private theorem clear_short_meta_loop_ref (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) (j : Int)
    (hi0 : 0 ≤ i) (hj0 : i ≤ j) (hj1 : j < i + rem) (hjn : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (ebml_checked_clear_short_meta_loop_typed mt i rem hrem) j = -1 := by
  fun_induction ebml_checked_clear_short_meta_loop_typed mt i rem hrem generalizing j
  · omega
  · omega
  · rename_i mt1 i1 rem1 hrem1 _ _ ih
    by_cases hjeq : j = i1
    · subst hjeq
      have hne_loop : ∀ (m : List Int) (i2 r2 : Int) (hr2 : r2 ≥ 0) (k : Int),
          0 ≤ k → k < i2 →
          aI64VecRefTyped (ebml_checked_clear_short_meta_loop_typed m i2 r2 hr2) k =
            aI64VecRefTyped m k := by
        intro m i2 r2 hr2
        fun_induction ebml_checked_clear_short_meta_loop_typed m i2 r2 hr2
        · intro k _ _; rfl
        · intro k _ _; rfl
        · rename_i m3 i3 r3 hr3 _ _ ih3
          intro k hk0 hklt
          rw [ih3 k hk0 (by omega), put_i64_ref_ne _ _ _ _ hk0 (by omega)]
      rw [hne_loop _ _ _ _ j (by omega) (by omega)]
      exact put_i64_ref_same mt1 j (-1) (by omega) (by omega)
    · exact ih j (by omega) (by omega) (by omega) (by rw [put_i64_len]; omega)

private theorem clear_short_meta_len (mt : List Int) :
    aI64VecLenTyped (ebml_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt := by
  unfold ebml_checked_clear_short_meta_typed; dsimp only; split
  · rfl
  · exact clear_short_meta_loop_len mt 0 (aI64VecLenTyped mt) (by omega)

private theorem clear_short_meta_ref (mt : List Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (ebml_checked_clear_short_meta_typed mt) j = -1 := by
  unfold ebml_checked_clear_short_meta_typed; dsimp only
  simp only [show ¬ (aI64VecLenTyped mt ≤ 0) by omega, ↓reduceDIte]
  exact clear_short_meta_loop_ref mt 0 (aI64VecLenTyped mt) (by omega) j (by omega) hj0 (by omega) hj1

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (ebml_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold ebml_checked_meta_write_typed; split
  · exact clear_short_meta_len mt
  · repeat rw [put_i64_len]

private theorem meta_fail_len (mt : List Int) (e : Int) :
    aI64VecLenTyped (ebml_checked_meta_fail_typed mt e) = aI64VecLenTyped mt :=
  meta_write_len mt e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)

private theorem meta_write_ref (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int) (hi0 : 0 ≤ i) (hi1 : i < 10) :
    aI64VecRefTyped (ebml_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else s9 := by
  unfold ebml_checked_meta_write_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  have hcases : i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]
    rfl

private theorem meta_write_rc (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    ebml_checked_ebml_meta_rc_typed
      (ebml_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  rw [meta_rc_in_bounds _ (by rw [meta_write_len]; omega)]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 0 (by omega) (by omega)

private theorem meta_fail_rc (mt : List Int) (e : Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    ebml_checked_ebml_meta_rc_typed (ebml_checked_meta_fail_typed mt e) = e :=
  meta_write_rc mt hm e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)

private theorem meta_fail_ref_tail (mt : List Int) (e : Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (j : Int) (hj1 : 1 ≤ j) (hj10 : j < 10) :
    aI64VecRefTyped (ebml_checked_meta_fail_typed mt e) j = -1 := by
  unfold ebml_checked_meta_fail_typed
  rw [meta_write_ref mt hm e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) j (by omega) hj10]
  have hcases : j = 9 ∨ j = 8 ∨ j = 7 ∨ j = 6 ∨ j = 5 ∨ j = 4 ∨ j = 3 ∨ j = 2 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem u8Len_nonneg (xs : List Int) : 0 ≤ aU8VecLenTyped xs := by
  unfold aU8VecLenTyped
  exact Int.natCast_nonneg _

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem put_u8_len (xs : List Int) (i v : Int) :
    aU8VecLenTyped (ebml_checked_put_u8_typed xs i v) = aU8VecLenTyped xs := by
  unfold ebml_checked_put_u8_typed; split
  · exact u8Len_set xs i v
  · rfl

private theorem get_u8_bounds (xs : List Int) (i : Int) :
    0 ≤ ebml_checked_get_u8_typed xs i ∧ ebml_checked_get_u8_typed xs i < 256 := by
  unfold ebml_checked_get_u8_typed; split
  · unfold aU8VecRefTyped aU8Wrap; dsimp only; split
    · omega
    · exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  · omega

private theorem get_u8_put_u8_same (xs : List Int) (i v : Int)
    (hi0 : 0 ≤ i) (hi1 : i < aU8VecLenTyped xs) (hv0 : 0 ≤ v) (hv1 : v ≤ 255) :
    ebml_checked_get_u8_typed (ebml_checked_put_u8_typed xs i v) i = v := by
  unfold ebml_checked_get_u8_typed ebml_checked_put_u8_typed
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
    ebml_checked_get_u8_typed (ebml_checked_put_u8_typed xs i v) j = ebml_checked_get_u8_typed xs j := by
  unfold ebml_checked_put_u8_typed
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold ebml_checked_get_u8_typed
    rw [u8Len_set]
    split
    · rename_i hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      unfold aU8VecRefTyped aU8VecSetTyped
      simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
                 List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]
    · rfl
  · rfl

private theorem fxWrap_of_nonneg (x : Int) (h0 : 0 ≤ x) (h1 : x < aFxHalf) :
    aFxWrap x = x := by
  unfold aFxWrap
  have hlt : x < aFxModVal := by unfold aFxModVal aFxHalf at *; omega
  have hmod : x.emod aFxModVal = x := Int.emod_eq_of_lt h0 hlt
  simp only [hmod, show ¬ (x ≥ aFxHalf) by omega, ↓reduceIte]

private theorem fxAnd_255_bounds (a : Int) :
    0 ≤ aFxAndInt a 255 ∧ aFxAndInt a 255 < 256 := by
  unfold aFxAndInt
  have h255 : (Int.emod (255 : Int) aFxModVal).toNat = 255 := by decide
  have hlt : ((Int.emod a aFxModVal).toNat &&& (Int.emod 255 aFxModVal).toNat) < 256 := by
    rw [h255]
    exact Nat.and_lt_two_pow _ (n := 8) (by decide)
  rw [Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

private theorem fxAnd_byte_mask_bounds (b m : Int) (hb0 : 0 ≤ b) (hb1 : b < 256)
    (hm0 : 0 ≤ m) (hm1 : m < 256) :
    0 ≤ aFxAndInt b m ∧ aFxAndInt b m ≤ m := by
  unfold aFxAndInt
  have hmod_b : Int.emod b aFxModVal = b := Int.emod_eq_of_lt hb0 (by unfold aFxModVal; omega)
  have hmod_m : Int.emod m aFxModVal = m := Int.emod_eq_of_lt hm0 (by unfold aFxModVal; omega)
  rw [hmod_b, hmod_m]
  have hle : (b.toNat &&& m.toNat) ≤ m.toNat := Nat.and_le_right
  rw [Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

private theorem fxAnd_7_bounds (x : Int) : 0 ≤ aFxAndInt x 7 ∧ aFxAndInt x 7 ≤ 7 := by
  unfold aFxAndInt
  have h7 : (Int.emod (7 : Int) aFxModVal).toNat = 7 := by decide
  have hle : ((Int.emod x aFxModVal).toNat &&& (Int.emod 7 aFxModVal).toNat) ≤ 7 := by
    rw [h7]; exact Nat.and_le_right
  rw [Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

private theorem fxAnd_15_bounds (x : Int) : 0 ≤ aFxAndInt x 15 ∧ aFxAndInt x 15 ≤ 15 := by
  unfold aFxAndInt
  have h15 : (Int.emod (15 : Int) aFxModVal).toNat = 15 := by decide
  have hle : ((Int.emod x aFxModVal).toNat &&& (Int.emod 15 aFxModVal).toNat) ≤ 15 := by
    rw [h15]; exact Nat.and_le_right
  rw [Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

private theorem fxAnd_mul8_add_w (raw w : Int) (hr0 : 0 ≤ raw) (hr1 : raw < 2 ^ 32)
    (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    aFxAndInt (raw * 8 + w) 7 = w := by
  unfold aFxAndInt
  have hmod1 : Int.emod (raw * 8 + w) aFxModVal = raw * 8 + w :=
    Int.emod_eq_of_lt (by omega) (by unfold aFxModVal; omega)
  have hmod7 : (Int.emod (7 : Int) aFxModVal).toNat = 7 := by decide
  rw [hmod1, hmod7]
  have hnat : (raw * 8 + w).toNat = raw.toNat * 8 + w.toNat := by omega
  rw [hnat]
  have h7eq : (7 : Nat) = 2 ^ 3 - 1 := rfl
  rw [h7eq, Nat.and_two_pow_sub_one_eq_mod]
  have hmod_nat : (raw.toNat * 8 + w.toNat) % 2 ^ 3 = w.toNat := by omega
  rw [hmod_nat, Int.ofNat_eq_natCast, fxWrap_of_nonneg _ (by omega) (by unfold aFxHalf; omega)]
  omega

private theorem read_be_nonneg (buf : List Int) (p n acc : Int) (ha : 0 ≤ acc) :
    0 ≤ ebml_checked_read_be_typed buf p n acc := by
  have hb0 := get_u8_bounds buf p
  have hb1 := get_u8_bounds buf (p + 1)
  have hb2 := get_u8_bounds buf (p + 2)
  have hb3 := get_u8_bounds buf (p + 3)
  have hb4 := get_u8_bounds buf (p + 4)
  have hb5 := get_u8_bounds buf (p + 5)
  have hb6 := get_u8_bounds buf (p + 6)
  have hb7 := get_u8_bounds buf (p + 7)
  have hp5 : p + 4 + 1 = p + 5 := by omega
  have hp6 : p + 4 + 2 = p + 6 := by omega
  have hp7 : p + 4 + 3 = p + 7 := by omega
  unfold ebml_checked_read_be_typed ebml_checked_read_be4_typed
  rw [hp5, hp6, hp7]
  repeat (first | omega | split)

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
    ebml_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  unfold ebml_checked_get_u8_typed sparseBuf aU8VecLenTyped aU8VecRefTyped aU8Wrap
  have hspec := Classical.choose_spec (sparseBuf_exists n f)
  have hcond : ((decide (j ≥ 0)) && (decide (j < Int.ofNat (Classical.choose (sparseBuf_exists n f)).length))) = true := by
    rw [hspec.1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
  simp only [hcond, ↓reduceDIte, show ¬ (j < 0) by omega, ↓reduceIte]
  rw [hspec.2 j.toNat (by omega)]
  simp only [Option.getD_some]
  omega

/-! ## Section 2: Core Bounds, Flags, Metadata, VINT Tables, BE/Uint, Magic (Theorems 1-5) -/

/-- 1. Universal bounds/span checks, safe byte accessors, and total positive division/modulo. -/
theorem ebml_bounds_span_and_arith_universal
    (n pos end_v k num den : Int) (buf : List Int) (i j v : Int) :
    (ebml_checked_check_bounds_typed n pos end_v = true ↔
      0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ end_v ∧ end_v ≤ n) ∧
    (ebml_checked_check_span_typed n pos k = true ↔
      0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ n ∧ 0 ≤ k ∧ k ≤ n - pos) ∧
    (0 ≤ ebml_checked_get_u8_typed buf i ∧ ebml_checked_get_u8_typed buf i < 256) ∧
    (aU8VecLenTyped (ebml_checked_put_u8_typed buf i v) = aU8VecLenTyped buf) ∧
    (0 ≤ i → i < aU8VecLenTyped buf → 0 ≤ v → v ≤ 255 →
      ebml_checked_get_u8_typed (ebml_checked_put_u8_typed buf i v) i = v) ∧
    (j ≠ i → ebml_checked_get_u8_typed (ebml_checked_put_u8_typed buf i v) j =
      ebml_checked_get_u8_typed buf j) ∧
    (den ≤ 0 → ebml_checked_div_pos_typed num den = 0 ∧ ebml_checked_mod_pos_typed num den = 0) ∧
    (0 < den → ebml_checked_div_pos_typed num den = Int.fdiv num den ∧
      ebml_checked_mod_pos_typed num den = Int.fmod num den) := by
  refine ⟨?_, ?_, get_u8_bounds buf i, put_u8_len buf i v,
          fun h0 h1 hv0 hv1 => get_u8_put_u8_same buf i v h0 h1 hv0 hv1,
          fun hne => get_u8_put_u8_ne buf i j v hne, ?_, ?_⟩
  · unfold ebml_checked_check_bounds_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · unfold ebml_checked_check_span_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · intro hd; unfold ebml_checked_div_pos_typed ebml_checked_mod_pos_typed
    simp only [hd, ↓reduceDIte, and_self]
  · intro hd; unfold ebml_checked_div_pos_typed ebml_checked_mod_pos_typed
    simp only [show ¬ (den ≤ 0) by omega, ↓reduceDIte, and_self]

/-- 2. Universal policy flags (`0..31`), bit decoding, and 10-slot metadata hygiene
    (`ebml-meta-new`, `ebml-meta-rc`, `clear-short-meta`, `meta-write`, `meta-fail`, `inc-i64`). -/
theorem ebml_flags_and_meta_hygiene_universal
    (flags : Int) (mt : List Int) (e s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    (ebml_checked_ebml_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 31) ∧
    (0 ≤ flags → flags ≤ 31 →
      (ebml_checked_flag_set_p_typed flags 1 = true ↔ flags % 2 = 1) ∧
      (ebml_checked_flag_set_p_typed flags 2 = true ↔ (flags / 2) % 2 = 1) ∧
      (ebml_checked_flag_set_p_typed flags 4 = true ↔ (flags / 4) % 2 = 1) ∧
      (ebml_checked_flag_set_p_typed flags 8 = true ↔ (flags / 8) % 2 = 1) ∧
      (ebml_checked_flag_set_p_typed flags 16 = true ↔ (flags / 16) % 2 = 1)) ∧
    (aI64VecLenTyped ebml_checked_ebml_meta_new_typed = 10 ∧
      ebml_checked_ebml_meta_rc_typed ebml_checked_ebml_meta_new_typed = -1) ∧
    (aI64VecLenTyped mt < 10 →
      ebml_checked_ebml_meta_rc_typed mt = -1 ∧
      aI64VecLenTyped (ebml_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt ∧
      ∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt →
        aI64VecRefTyped (ebml_checked_clear_short_meta_typed mt) j = -1) ∧
    (10 ≤ aI64VecLenTyped mt →
      aI64VecLenTyped (ebml_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
        aI64VecLenTyped mt ∧
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 ∧
      ebml_checked_ebml_meta_rc_typed (ebml_checked_meta_fail_typed mt e) = e ∧
      (∀ j : Int, 1 ≤ j → j < 10 →
        aI64VecRefTyped (ebml_checked_meta_fail_typed mt e) j = -1) ∧
      aI64VecRefTyped (ebml_checked_inc_i64_typed mt 9) 9 = aI64VecRefTyped mt 9 + 1) := by
  refine ⟨?_, ?_, by decide, ?_, ?_⟩
  · unfold ebml_checked_ebml_flags_valid_p_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · intro hf0 hf31
    have hcases : flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3 ∨ flags = 4 ∨ flags = 5 ∨
        flags = 6 ∨ flags = 7 ∨ flags = 8 ∨ flags = 9 ∨ flags = 10 ∨ flags = 11 ∨ flags = 12 ∨
        flags = 13 ∨ flags = 14 ∨ flags = 15 ∨ flags = 16 ∨ flags = 17 ∨ flags = 18 ∨ flags = 19 ∨
        flags = 20 ∨ flags = 21 ∨ flags = 22 ∨ flags = 23 ∨ flags = 24 ∨ flags = 25 ∨ flags = 26 ∨
        flags = 27 ∨ flags = 28 ∨ flags = 29 ∨ flags = 30 ∨ flags = 31 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro hlt
    refine ⟨?_, clear_short_meta_len mt, fun j hj0 hj1 => clear_short_meta_ref mt j hj0 hj1⟩
    unfold ebml_checked_ebml_meta_rc_typed
    simp only [hlt, ↓reduceDIte]
  · intro hm
    exact ⟨meta_write_len mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9,
           meta_write_rc mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9,
           meta_fail_rc mt e hm,
           fun j hj1 hj10 => meta_fail_ref_tail mt e hm j hj1 hj10,
           inc_i64_ref_same mt 9 (by omega) (by omega)⟩

/-- 3. Universal RFC 8794 VINT width (`ebml-vint-width`) and lookup tables
    (`vint-all1`, `vint-id-min`, `vint-data-mask`, `vint-marker`, `vint-signed-bias`). -/
theorem ebml_vint_tables_and_width_universal (b0 w : Int) :
    ((b0 ≤ 0 ∨ b0 > 255) → ebml_checked_ebml_vint_width_typed b0 = 0) ∧
    (128 ≤ b0 → b0 ≤ 255 → ebml_checked_ebml_vint_width_typed b0 = 1) ∧
    (64 ≤ b0 → b0 < 128 → ebml_checked_ebml_vint_width_typed b0 = 2) ∧
    (32 ≤ b0 → b0 < 64 → ebml_checked_ebml_vint_width_typed b0 = 3) ∧
    (16 ≤ b0 → b0 < 32 → ebml_checked_ebml_vint_width_typed b0 = 4) ∧
    (8 ≤ b0 → b0 < 16 → ebml_checked_ebml_vint_width_typed b0 = 5) ∧
    (4 ≤ b0 → b0 < 8 → ebml_checked_ebml_vint_width_typed b0 = 6) ∧
    (2 ≤ b0 → b0 < 4 → ebml_checked_ebml_vint_width_typed b0 = 7) ∧
    (b0 = 1 → ebml_checked_ebml_vint_width_typed b0 = 8) ∧
    (0 ≤ ebml_checked_ebml_vint_width_typed b0 ∧ ebml_checked_ebml_vint_width_typed b0 ≤ 8) ∧
    (ebml_checked_vint_all1_typed 1 = 127 ∧ ebml_checked_vint_all1_typed 2 = 16383 ∧
     ebml_checked_vint_all1_typed 3 = 2097151 ∧ ebml_checked_vint_all1_typed 4 = 268435455 ∧
     ebml_checked_vint_all1_typed 8 = 72057594037927935) ∧
    (ebml_checked_vint_id_min_typed 1 = 1 ∧ ebml_checked_vint_id_min_typed 2 = 127 ∧
     ebml_checked_vint_id_min_typed 3 = 16383 ∧ ebml_checked_vint_id_min_typed 4 = 2097151) ∧
    (ebml_checked_vint_data_mask_typed 1 = 127 ∧ ebml_checked_vint_data_mask_typed 2 = 63 ∧
     ebml_checked_vint_data_mask_typed 3 = 31 ∧ ebml_checked_vint_data_mask_typed 4 = 15 ∧
     ebml_checked_vint_data_mask_typed 8 = 0) ∧
    (ebml_checked_vint_marker_typed 1 = 128 ∧ ebml_checked_vint_marker_typed 2 = 64 ∧
     ebml_checked_vint_marker_typed 3 = 32 ∧ ebml_checked_vint_marker_typed 4 = 16 ∧
     ebml_checked_vint_marker_typed 8 = 1) ∧
    (ebml_checked_vint_signed_bias_typed 1 = 63 ∧ ebml_checked_vint_signed_bias_typed 2 = 8191 ∧
     ebml_checked_vint_signed_bias_typed 3 = 1048575 ∧ ebml_checked_vint_signed_bias_typed 4 = 134217727 ∧
     ebml_checked_vint_signed_bias_typed 8 = 36028797018963967) ∧
    ((w < 1 ∨ w > 8) → ebml_checked_vint_all1_typed w = 0 ∧
      ebml_checked_vint_signed_bias_typed w = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by decide, by decide, by decide, by decide, by decide, ?_⟩
  · intro h; unfold ebml_checked_ebml_vint_width_typed
    have hc : ((decide (b0 ≤ 0)) || (decide (b0 > 255))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc, ↓reduceDIte]
  · intro h1 h2; unfold ebml_checked_ebml_vint_width_typed
    simp only [show ((decide (b0 ≤ 0)) || (decide (b0 > 255))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show b0 ≥ 128 by omega, ↓reduceDIte]
  · intro h1 h2; unfold ebml_checked_ebml_vint_width_typed
    simp only [show ((decide (b0 ≤ 0)) || (decide (b0 > 255))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show ¬ (b0 ≥ 128) by omega, show b0 ≥ 64 by omega, ↓reduceDIte]
  · intro h1 h2; unfold ebml_checked_ebml_vint_width_typed
    simp only [show ((decide (b0 ≤ 0)) || (decide (b0 > 255))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show ¬ (b0 ≥ 128) by omega, show ¬ (b0 ≥ 64) by omega,
               show b0 ≥ 32 by omega, ↓reduceDIte]
  · intro h1 h2; unfold ebml_checked_ebml_vint_width_typed
    simp only [show ((decide (b0 ≤ 0)) || (decide (b0 > 255))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show ¬ (b0 ≥ 128) by omega, show ¬ (b0 ≥ 64) by omega,
               show ¬ (b0 ≥ 32) by omega, show b0 ≥ 16 by omega, ↓reduceDIte]
  · intro h1 h2; unfold ebml_checked_ebml_vint_width_typed
    simp only [show ((decide (b0 ≤ 0)) || (decide (b0 > 255))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show ¬ (b0 ≥ 128) by omega, show ¬ (b0 ≥ 64) by omega,
               show ¬ (b0 ≥ 32) by omega, show ¬ (b0 ≥ 16) by omega, show b0 ≥ 8 by omega, ↓reduceDIte]
  · intro h1 h2; unfold ebml_checked_ebml_vint_width_typed
    simp only [show ((decide (b0 ≤ 0)) || (decide (b0 > 255))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show ¬ (b0 ≥ 128) by omega, show ¬ (b0 ≥ 64) by omega,
               show ¬ (b0 ≥ 32) by omega, show ¬ (b0 ≥ 16) by omega, show ¬ (b0 ≥ 8) by omega,
               show b0 ≥ 4 by omega, ↓reduceDIte]
  · intro h1 h2; unfold ebml_checked_ebml_vint_width_typed
    simp only [show ((decide (b0 ≤ 0)) || (decide (b0 > 255))) = false by
                 simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, show ¬ (b0 ≥ 128) by omega, show ¬ (b0 ≥ 64) by omega,
               show ¬ (b0 ≥ 32) by omega, show ¬ (b0 ≥ 16) by omega, show ¬ (b0 ≥ 8) by omega,
               show ¬ (b0 ≥ 4) by omega, show b0 ≥ 2 by omega, ↓reduceDIte]
  · intro h; subst h; decide
  · unfold ebml_checked_ebml_vint_width_typed; repeat (first | omega | split)
  · intro hw; unfold ebml_checked_vint_all1_typed ebml_checked_vint_signed_bias_typed
    simp only [show ¬ (w = 1) by omega, show ¬ (w = 2) by omega, show ¬ (w = 3) by omega,
               show ¬ (w = 4) by omega, show ¬ (w = 5) by omega, show ¬ (w = 6) by omega,
               show ¬ (w = 7) by omega, show ¬ (w = 8) by omega, ↓reduceDIte, and_self]

/-- 4. Universal big-endian integer readers (`read-be4`, `read-be`) and EBML unsigned integer
    reader (`read-ebml-uint`) including 60-bit fixnum overflow protection for 8-byte uints. -/
theorem ebml_read_be_and_uint_universal (buf : List Int) (p acc slen : Int) :
    (ebml_checked_read_be4_typed buf p acc =
      (((acc * 256 + ebml_checked_get_u8_typed buf p) * 256 +
        ebml_checked_get_u8_typed buf (p + 1)) * 256 +
        ebml_checked_get_u8_typed buf (p + 2)) * 256 +
        ebml_checked_get_u8_typed buf (p + 3)) ∧
    (ebml_checked_read_be_typed buf p 0 acc = acc) ∧
    (ebml_checked_read_be_typed buf p 1 acc = acc * 256 + ebml_checked_get_u8_typed buf p) ∧
    (ebml_checked_read_be_typed buf p 4 acc = ebml_checked_read_be4_typed buf p acc) ∧
    ((slen < 0 ∨ slen > 8) → ebml_checked_read_ebml_uint_typed buf p slen = -1) ∧
    (ebml_checked_read_ebml_uint_typed buf p 0 = 0) ∧
    (slen = 8 → ebml_checked_get_u8_typed buf p ≥ 16 →
      ebml_checked_read_ebml_uint_typed buf p slen = -1) ∧
    (0 ≤ slen → slen ≤ 7 → 0 ≤ ebml_checked_read_ebml_uint_typed buf p slen) := by
  refine ⟨rfl, by unfold ebml_checked_read_be_typed; rfl,
          by unfold ebml_checked_read_be_typed; simp only [show ¬ ((1 : Int) = 0) by omega, ↓reduceDIte],
          by unfold ebml_checked_read_be_typed
             simp only [show ¬ ((4 : Int) = 0) by omega, show ¬ ((4 : Int) = 1) by omega,
                        show ¬ ((4 : Int) = 2) by omega, show ¬ ((4 : Int) = 3) by omega, ↓reduceDIte],
          ?_, by unfold ebml_checked_read_ebml_uint_typed; rfl, ?_, ?_⟩
  · intro hs; unfold ebml_checked_read_ebml_uint_typed
    have hc : ((decide (slen < 0)) || (decide (slen > 8))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc, ↓reduceDIte]
  · intro hs hb; subst hs; unfold ebml_checked_read_ebml_uint_typed
    have hc : (decide (ebml_checked_get_u8_typed buf p ≥ 16)) = true := by
      simp only [decide_eq_true_eq]; omega
    simp only [show ((decide ((8 : Int) < 0)) || (decide ((8 : Int) > 8))) = false by decide,
               Bool.false_eq_true, show ¬ ((8 : Int) = 0) by omega, hc, ↓reduceDIte]
  · intro h0 h7
    have hb0 := get_u8_bounds buf p
    have hb1 := get_u8_bounds buf (p + 1)
    have hb2 := get_u8_bounds buf (p + 2)
    have hb3 := get_u8_bounds buf (p + 3)
    have hb4 := get_u8_bounds buf (p + 4)
    have hb5 := get_u8_bounds buf (p + 5)
    have hb6 := get_u8_bounds buf (p + 6)
    have hcases : slen = 0 ∨ slen = 1 ∨ slen = 2 ∨ slen = 3 ∨ slen = 4 ∨ slen = 5 ∨ slen = 6 ∨ slen = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold ebml_checked_read_ebml_uint_typed ebml_checked_read_be_typed ebml_checked_read_be4_typed
      simp only [Int.reduceEq, Int.reduceLT, decide_false, Bool.or_self, Bool.false_eq_true,
                 show decide ((0 : Int) > 8) = false by decide,
                 show decide ((1 : Int) > 8) = false by decide,
                 show decide ((2 : Int) > 8) = false by decide,
                 show decide ((3 : Int) > 8) = false by decide,
                 show decide ((4 : Int) > 8) = false by decide,
                 show decide ((5 : Int) > 8) = false by decide,
                 show decide ((6 : Int) > 8) = false by decide,
                 show decide ((7 : Int) > 8) = false by decide,
                 ↓reduceDIte]
      omega

/-- 5. Universal EBML Header magic (`0x1A 0x45 0xDF 0xA3`) predicate characterization. -/
theorem ebml_has_magic_iff_universal (buf : List Int) (pos end_v : Int) :
    ebml_checked_ebml_has_magic_p_typed buf pos end_v = true ↔
      0 ≤ pos ∧ pos + 4 ≤ end_v ∧ end_v ≤ aU8VecLenTyped buf ∧
      ebml_checked_get_u8_typed buf pos = 26 ∧
      ebml_checked_get_u8_typed buf (pos + 1) = 69 ∧
      ebml_checked_get_u8_typed buf (pos + 2) = 223 ∧
      ebml_checked_get_u8_typed buf (pos + 3) = 163 := by
  have hlen := u8Len_nonneg buf
  unfold ebml_checked_ebml_has_magic_p_typed ebml_checked_check_bounds_typed
  constructor
  · intro h
    repeat (first | (split at h <;> try contradiction))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hcb : ((((decide (aU8VecLenTyped buf ≥ 0)) && (decide (pos ≥ 0))) &&
                 (decide (pos ≤ end_v))) && (decide (end_v ≤ aU8VecLenTyped buf))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hcb, show end_v - pos ≥ 4 by omega, h4, h5, h6, h7, ↓reduceDIte, decide_true]

/-! ## Section 3: RFC 8794 VINT ID & Size Decoders, DocType, and EBML Header Scanner (Theorems 6-10) -/

/-- 6. Universal RFC 8794 s5 VINT Element ID decoder (`ebml-read-vint-id-at`):
    out-of-bounds/empty/truncated -> `-2`, leading `0x00` or width `> 4` -> `-3`,
    non-shortest/all-zero/all-one reserved data bits -> `-3`, and valid IDs return `raw * 8 + w > 0`. -/
theorem ebml_read_vint_id_at_universal (buf : List Int) (pos end_v : Int) :
    ((ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = false ∨ pos ≥ end_v) →
      ebml_checked_ebml_read_vint_id_at_typed buf pos end_v = -2) ∧
    (ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true → pos < end_v →
      let b0 := ebml_checked_get_u8_typed buf pos
      let w := ebml_checked_ebml_vint_width_typed b0
      ((w ≤ 0 ∨ w > 4) → ebml_checked_ebml_read_vint_id_at_typed buf pos end_v = -3) ∧
      (1 ≤ w → w ≤ 4 → end_v - pos < w →
        ebml_checked_ebml_read_vint_id_at_typed buf pos end_v = -2) ∧
      (1 ≤ w → w ≤ 4 → w ≤ end_v - pos →
        let data := ebml_checked_read_be_typed buf (pos + 1) (w - 1)
                      (aFxAndInt b0 (ebml_checked_vint_data_mask_typed w))
        let raw := ebml_checked_read_be_typed buf (pos + 1) (w - 1) b0
        ((data < ebml_checked_vint_id_min_typed w ∨ data ≥ ebml_checked_vint_all1_typed w) →
          ebml_checked_ebml_read_vint_id_at_typed buf pos end_v = -3) ∧
        (ebml_checked_vint_id_min_typed w ≤ data → data < ebml_checked_vint_all1_typed w →
          ebml_checked_ebml_read_vint_id_at_typed buf pos end_v = raw * 8 + w))) ∧
    (let r := ebml_checked_ebml_read_vint_id_at_typed buf pos end_v
     r = -2 ∨ r = -3 ∨ (0 < r ∧ 1 ≤ aFxAndInt r 7 ∧ aFxAndInt r 7 ≤ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold ebml_checked_ebml_read_vint_id_at_typed
    have hc : ((!(ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) ||
               (decide (pos ≥ end_v))) = true := by
      rcases h with h1 | h2
      · rw [h1]; rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h2
    simp only [hc, ↓reduceDIte]
  · intro hcb hlt
    have hc0 : ((!(ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) ||
                (decide (pos ≥ end_v))) = false := by
      simp only [hcb, Bool.not_true, Bool.false_or, decide_eq_false_iff_not]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro hw
      unfold ebml_checked_ebml_read_vint_id_at_typed
      have hwc : ((decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) ≤ 0)) ||
                  (decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) > 4))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      simp only [hc0, Bool.false_eq_true, hwc, ↓reduceDIte]
    · intro hw1 hw4 htr
      unfold ebml_checked_ebml_read_vint_id_at_typed
      have hwc : ((decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) ≤ 0)) ||
                  (decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) > 4))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hc0, Bool.false_eq_true, hwc, htr, ↓reduceDIte]
    · intro hw1 hw4 hlen
      have hwc : ((decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) ≤ 0)) ||
                  (decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) > 4))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      constructor
      · intro hbad
        unfold ebml_checked_ebml_read_vint_id_at_typed
        dsimp only
        simp only [hc0, Bool.false_eq_true, hwc, show ¬ (end_v - pos < ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)) by omega, ↓reduceDIte]
        rcases hbad with hlo | hhi
        · simp only [hlo, ↓reduceDIte]
        · split
          · rfl
          · have hd : decide (ebml_checked_read_be_typed buf (pos + 1)
                (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
                (aFxAndInt (ebml_checked_get_u8_typed buf pos)
                  (ebml_checked_vint_data_mask_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)))) ≥
                ebml_checked_vint_all1_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos))) = true := by
              simp only [decide_eq_true_eq]; exact hhi
            simp only [hd, ↓reduceDIte]
      · intro hlo hhi
        unfold ebml_checked_ebml_read_vint_id_at_typed
        dsimp only
        simp only [hc0, Bool.false_eq_true, hwc, show ¬ (end_v - pos < ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)) by omega, ↓reduceDIte]
        have h1 : ¬ (ebml_checked_read_be_typed buf (pos + 1)
            (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
            (aFxAndInt (ebml_checked_get_u8_typed buf pos)
              (ebml_checked_vint_data_mask_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)))) <
            ebml_checked_vint_id_min_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos))) := by omega
        have h2 : decide (ebml_checked_read_be_typed buf (pos + 1)
            (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
            (aFxAndInt (ebml_checked_get_u8_typed buf pos)
              (ebml_checked_vint_data_mask_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)))) ≥
            ebml_checked_vint_all1_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos))) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp only [h1, h2, Bool.false_eq_true, ↓reduceDIte]
  · dsimp only
    unfold ebml_checked_ebml_read_vint_id_at_typed
    split
    · exact Or.inl rfl
    · dsimp only; split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inr (Or.inl rfl)
          · rename_i _ hnw _ _
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hnw
            split
            · exact Or.inr (Or.inl rfl)
            · have hb0 := get_u8_bounds buf pos
              have hb1 := get_u8_bounds buf (pos + 1)
              have hb2 := get_u8_bounds buf (pos + 2)
              have hb3 := get_u8_bounds buf (pos + 3)
              have hw_cases : ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) = 1 ∨
                  ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) = 2 ∨
                  ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) = 3 ∨
                  ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) = 4 := by omega
              have hb0_pos : 1 ≤ ebml_checked_get_u8_typed buf pos := by
                by_cases h0 : ebml_checked_get_u8_typed buf pos ≤ 0
                · have := (ebml_vint_tables_and_width_universal (ebml_checked_get_u8_typed buf pos) 0).1 (Or.inl h0)
                  omega
                · omega
              have hraw_pos : 0 < ebml_checked_read_be_typed buf (pos + 1)
                  (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
                  (ebml_checked_get_u8_typed buf pos) ∧
                  ebml_checked_read_be_typed buf (pos + 1)
                  (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
                  (ebml_checked_get_u8_typed buf pos) < 2 ^ 32 := by
                rcases hw_cases with hw | hw | hw | hw
                all_goals
                  rw [hw]; unfold ebml_checked_read_be_typed
                  simp only [Int.reduceSub, Int.reduceEq, ↓reduceDIte]
                  have hp2 : pos + 1 + 1 = pos + 2 := by omega
                  have hp3 : pos + 1 + 2 = pos + 3 := by omega
                  try rw [hp2]
                  try rw [hp3]
                  omega
              have hr_pos : 0 < ebml_checked_read_be_typed buf (pos + 1)
                  (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
                  (ebml_checked_get_u8_typed buf pos) * 8 +
                  ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) := by omega
              have hr_and : aFxAndInt (ebml_checked_read_be_typed buf (pos + 1)
                  (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
                  (ebml_checked_get_u8_typed buf pos) * 8 +
                  ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)) 7 =
                  ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) :=
                fxAnd_mul8_add_w _ _ (by omega) hraw_pos.2 (by omega) (by omega)
              exact Or.inr (Or.inr ⟨hr_pos, by omega, by omega⟩)

/-- 7. Universal RFC 8794 s6 VINT Data Size decoder (`read-size-packed`, `ebml-read-vint-size-at`):
    bad bounds/max-size-len/width/truncation -> `-4`, all-ones unknown-size -> `-100 - w` (packed)
    and `-100` (unpacked), and bounded values return `val * 16 + w` (packed) and `val ≥ 0` (unpacked). -/
theorem ebml_read_vint_size_at_universal (buf : List Int) (pos end_v msl : Int) :
    ((ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = false ∨
      pos ≥ end_v ∨ msl < 1 ∨ msl > 8) →
      ebml_checked_read_size_packed_typed buf pos end_v msl = -4 ∧
      ebml_checked_ebml_read_vint_size_at_typed buf pos end_v msl = -4) ∧
    (ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true →
      pos < end_v → 1 ≤ msl → msl ≤ 8 →
      let b0 := ebml_checked_get_u8_typed buf pos
      let w := ebml_checked_ebml_vint_width_typed b0
      ((w ≤ 0 ∨ w > msl ∨ end_v - pos < w) →
        ebml_checked_read_size_packed_typed buf pos end_v msl = -4 ∧
        ebml_checked_ebml_read_vint_size_at_typed buf pos end_v msl = -4) ∧
      (1 ≤ w → w ≤ msl → w ≤ end_v - pos →
        let val := ebml_checked_read_be_typed buf (pos + 1) (w - 1)
                     (aFxAndInt b0 (ebml_checked_vint_data_mask_typed w))
        (val = ebml_checked_vint_all1_typed w →
          ebml_checked_read_size_packed_typed buf pos end_v msl = -100 - w ∧
          ebml_checked_ebml_read_vint_size_at_typed buf pos end_v msl = -100) ∧
        (val ≠ ebml_checked_vint_all1_typed w →
          ebml_checked_read_size_packed_typed buf pos end_v msl = val * 16 + w ∧
          ebml_checked_ebml_read_vint_size_at_typed buf pos end_v msl = val))) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hp : ebml_checked_read_size_packed_typed buf pos end_v msl = -4 := by
      unfold ebml_checked_read_size_packed_typed
      have hc : ((((!(ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) ||
                   (decide (pos ≥ end_v))) || (decide (msl < 1))) || (decide (msl > 8))) = true := by
        rcases h with h1 | h2 | h3 | h4
        · rw [h1]; rfl
        · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (Or.inl (Or.inr h2))
        · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (Or.inr h3)
        · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h4
      simp only [hc, ↓reduceDIte]
    refine ⟨hp, ?_⟩
    unfold ebml_checked_ebml_read_vint_size_at_typed; rw [hp]; rfl
  · intro hcb hlt hm1 hm8
    have hc0 : ((((!(ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) ||
                  (decide (pos ≥ end_v))) || (decide (msl < 1))) || (decide (msl > 8))) = false := by
      simp only [hcb, Bool.not_true, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    refine ⟨?_, ?_⟩
    · intro hbad
      have hp : ebml_checked_read_size_packed_typed buf pos end_v msl = -4 := by
        unfold ebml_checked_read_size_packed_typed
        have hwc : (((decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) ≤ 0)) ||
                     (decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) > msl))) ||
                    (decide (end_v - pos < ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        simp only [hc0, Bool.false_eq_true, hwc, ↓reduceDIte]
      exact ⟨hp, by unfold ebml_checked_ebml_read_vint_size_at_typed; rw [hp]; rfl⟩
    · intro hw1 hwm hlen
      have hwc : (((decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) ≤ 0)) ||
                   (decide (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) > msl))) ||
                  (decide (end_v - pos < ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      constructor
      · intro hall1
        have hp : ebml_checked_read_size_packed_typed buf pos end_v msl =
            -100 - ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) := by
          unfold ebml_checked_read_size_packed_typed
          simp only [hc0, Bool.false_eq_true, hwc, hall1, ↓reduceDIte]
        refine ⟨hp, ?_⟩
        unfold ebml_checked_ebml_read_vint_size_at_typed; rw [hp]
        simp only [show ¬ (-100 - ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) = -4) by omega,
                   show -100 - ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) < -100 by omega,
                   ↓reduceDIte]
      · intro hne
        have hp : ebml_checked_read_size_packed_typed buf pos end_v msl =
            ebml_checked_read_be_typed buf (pos + 1)
              (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
              (aFxAndInt (ebml_checked_get_u8_typed buf pos)
                (ebml_checked_vint_data_mask_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)))) * 16 +
            ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) := by
          unfold ebml_checked_read_size_packed_typed
          simp only [hc0, Bool.false_eq_true, hwc, hne, ↓reduceDIte]
        have hdm : 0 ≤ ebml_checked_vint_data_mask_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)) ∧
            ebml_checked_vint_data_mask_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)) < 256 := by
          unfold ebml_checked_vint_data_mask_typed; repeat (first | omega | split)
        have hb0 := get_u8_bounds buf pos
        have ha := fxAnd_byte_mask_bounds (ebml_checked_get_u8_typed buf pos) _ hb0.1 hb0.2 hdm.1 hdm.2
        have hval_nn : 0 ≤ ebml_checked_read_be_typed buf (pos + 1)
              (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos) - 1)
              (aFxAndInt (ebml_checked_get_u8_typed buf pos)
                (ebml_checked_vint_data_mask_typed (ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf pos)))) :=
          read_be_nonneg buf (pos + 1) _ _ ha.1
        refine ⟨hp, ?_⟩
        unfold ebml_checked_ebml_read_vint_size_at_typed
        have hpos_r : 0 < ebml_checked_read_size_packed_typed buf pos end_v msl := by omega
        simp only [show ¬ (ebml_checked_read_size_packed_typed buf pos end_v msl = -4) by omega,
                   show ¬ (ebml_checked_read_size_packed_typed buf pos end_v msl < -100) by omega,
                   ↓reduceDIte]
        rw [hp]
        unfold ebml_checked_div_pos_typed
        simp only [show ¬ ((16 : Int) ≤ 0) by omega, ↓reduceDIte]
        rw [Int.fdiv_eq_ediv]; omega

/-- 8. Universal ASCII printable check (`ascii-printable-loop`) and `DocType` classification
    (`classify-doctype`: `1` = `"webm"`, `2` = `"matroska"`, `3` = other printable, `-6` = empty/non-printable). -/
theorem ebml_doctype_and_ascii_printable_universal (buf : List Int) (pos slen : Int) :
    (∀ i n rem : Int, (hrem : rem ≥ 0) → 0 ≤ i → i ≤ n → n - i ≤ rem →
      (ebml_checked_ascii_printable_loop_typed buf pos i n rem hrem = true ↔
        ∀ k : Int, i ≤ k → k < n →
          32 ≤ ebml_checked_get_u8_typed buf (pos + k) ∧
          ebml_checked_get_u8_typed buf (pos + k) ≤ 126)) ∧
    (slen ≤ 0 → ebml_checked_classify_doctype_typed buf pos slen = -6) ∧
    (∀ hpos : 0 < slen, ebml_checked_ascii_printable_loop_typed buf pos 0 slen slen (by omega) = false →
      ebml_checked_classify_doctype_typed buf pos slen = -6) ∧
    (slen = 4 → ebml_checked_get_u8_typed buf pos = 119 →
      ebml_checked_get_u8_typed buf (pos + 1) = 101 →
      ebml_checked_get_u8_typed buf (pos + 2) = 98 →
      ebml_checked_get_u8_typed buf (pos + 3) = 109 →
      ebml_checked_classify_doctype_typed buf pos slen = 1) ∧
    (slen = 8 →
      ebml_checked_get_u8_typed buf pos = 109 → ebml_checked_get_u8_typed buf (pos + 1) = 97 →
      ebml_checked_get_u8_typed buf (pos + 2) = 116 → ebml_checked_get_u8_typed buf (pos + 3) = 114 →
      ebml_checked_get_u8_typed buf (pos + 4) = 111 → ebml_checked_get_u8_typed buf (pos + 5) = 115 →
      ebml_checked_get_u8_typed buf (pos + 6) = 107 → ebml_checked_get_u8_typed buf (pos + 7) = 97 →
      ebml_checked_classify_doctype_typed buf pos slen = 2) := by
  have hascii : ∀ i n rem : Int, (hrem : rem ≥ 0) → 0 ≤ i → i ≤ n → n - i ≤ rem →
      (ebml_checked_ascii_printable_loop_typed buf pos i n rem hrem = true ↔
        ∀ k : Int, i ≤ k → k < n →
          32 ≤ ebml_checked_get_u8_typed buf (pos + k) ∧
          ebml_checked_get_u8_typed buf (pos + k) ≤ 126) := by
    intro i n rem hrem
    fun_induction ebml_checked_ascii_printable_loop_typed buf pos i n rem hrem
    · intro hi0 hin hle; constructor
      · intro _ k hk1 hk2; omega
      · intro _; simp only [decide_eq_true_eq]; omega
    · intro hi0 hin hle; constructor
      · intro _ k hk1 hk2; omega
      · intro _; rfl
    · rename_i i1 rem1 hrem1 _ _ _ hbad
      intro hi0 hin hle; constructor
      · intro h; contradiction
      · intro hall
        have hc := hall i1 (by omega) (by omega)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
    · rename_i i1 rem1 hrem1 _ _ _ hok ih
      intro hi0 hin hle
      have hih := ih (by omega) (by omega) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
      rw [hih]; constructor
      · intro hall k hk1 hk2
        by_cases hkeq : k = i1
        · subst hkeq; omega
        · exact hall k (by omega) hk2
      · intro hall k hk1 hk2; exact hall k (by omega) hk2
  refine ⟨hascii, ?_, ?_, ?_, ?_⟩
  · intro hs; unfold ebml_checked_classify_doctype_typed; simp only [hs, ↓reduceDIte]
  · intro hs hnp; unfold ebml_checked_classify_doctype_typed
    simp only [show ¬ (slen ≤ 0) by omega, hnp, Bool.not_false, ↓reduceDIte]
  · intro hs hb0 hb1 hb2 hb3; subst hs
    have hp : ebml_checked_ascii_printable_loop_typed buf pos 0 4 4 (by omega) = true := by
      rw [hascii 0 4 4 (by omega) (by omega) (by omega) (by omega)]
      intro k hk0 hk4
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk with rfl | rfl | rfl | rfl
      · rw [Int.add_zero, hb0]; omega
      · rw [hb1]; omega
      · rw [hb2]; omega
      · rw [hb3]; omega
    have hbe : ebml_checked_read_be_typed buf pos 4 0 = 2003133037 := by
      unfold ebml_checked_read_be_typed ebml_checked_read_be4_typed
      simp only [Int.reduceEq, hb0, hb1, hb2, hb3, ↓reduceDIte]; rfl
    unfold ebml_checked_classify_doctype_typed
    simp only [show ¬ ((4 : Int) ≤ 0) by omega, hp, Bool.not_true, Bool.false_eq_true,
               hbe, decide_true, ↓reduceDIte]
  · intro hs hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7; subst hs
    have hp : ebml_checked_ascii_printable_loop_typed buf pos 0 8 8 (by omega) = true := by
      rw [hascii 0 8 8 (by omega) (by omega) (by omega) (by omega)]
      intro k hk0 hk8
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Int.add_zero, hb0]; omega
      · rw [hb1]; omega
      · rw [hb2]; omega
      · rw [hb3]; omega
      · rw [hb4]; omega
      · rw [hb5]; omega
      · rw [hb6]; omega
      · rw [hb7]; omega
    have hbe1 : ebml_checked_read_be_typed buf pos 4 0 = 1835103346 := by
      unfold ebml_checked_read_be_typed ebml_checked_read_be4_typed
      simp only [show ¬ ((4 : Int) = 0) by omega, show ¬ ((4 : Int) = 1) by omega,
                 show ¬ ((4 : Int) = 2) by omega, show ¬ ((4 : Int) = 3) by omega,
                 hb0, hb1, hb2, hb3, ↓reduceDIte]; rfl
    have hbe2 : ebml_checked_read_be_typed buf (pos + 4) 4 0 = 1869835105 := by
      unfold ebml_checked_read_be_typed ebml_checked_read_be4_typed
      have hp5 : pos + 4 + 1 = pos + 5 := by omega
      have hp6 : pos + 4 + 2 = pos + 6 := by omega
      have hp7 : pos + 4 + 3 = pos + 7 := by omega
      simp only [show ¬ ((4 : Int) = 0) by omega, show ¬ ((4 : Int) = 1) by omega,
                 show ¬ ((4 : Int) = 2) by omega, show ¬ ((4 : Int) = 3) by omega,
                 hp5, hp6, hp7, hb4, hb5, hb6, hb7, ↓reduceDIte]; rfl
    unfold ebml_checked_classify_doctype_typed
    simp only [show ¬ ((8 : Int) ≤ 0) by omega, hp, Bool.not_true, Bool.false_eq_true,
               show ¬ ((8 : Int) = 4) by omega, hbe1, hbe2, decide_true, ↓reduceDIte]

/-- 9. Universal EBML Header child bitmask (`hdr-child-bit`) and field validation
    (`hdr-child-bad?`: `EBMLVersion`/`EBMLReadVersion == 1`, `EBMLMaxIDLength == 4`,
    `EBMLMaxSizeLength ∈ 1..8`, `DocType >= 0`, `DocTypeVersion`/`DocTypeReadVersion > 0`, `CRC32 == 4`). -/
theorem ebml_header_child_predicates_universal (v dk sz : Int) :
    (ebml_checked_hdr_child_bit_typed 17030 = 1 ∧ ebml_checked_hdr_child_bit_typed 17143 = 2 ∧
     ebml_checked_hdr_child_bit_typed 17138 = 4 ∧ ebml_checked_hdr_child_bit_typed 17139 = 8 ∧
     ebml_checked_hdr_child_bit_typed 17026 = 16 ∧ ebml_checked_hdr_child_bit_typed 17031 = 32 ∧
     ebml_checked_hdr_child_bit_typed 17029 = 64 ∧ ebml_checked_hdr_child_bit_typed 191 = 0) ∧
    (ebml_checked_hdr_child_bad_p_typed 17030 v dk sz = true ↔ v ≠ 1) ∧
    (ebml_checked_hdr_child_bad_p_typed 17143 v dk sz = true ↔ v ≠ 1) ∧
    (ebml_checked_hdr_child_bad_p_typed 17138 v dk sz = true ↔ v ≠ 4) ∧
    (ebml_checked_hdr_child_bad_p_typed 17139 v dk sz = true ↔ v < 1 ∨ v > 8) ∧
    (ebml_checked_hdr_child_bad_p_typed 17026 v dk sz = true ↔ dk < 0) ∧
    (ebml_checked_hdr_child_bad_p_typed 17031 v dk sz = true ↔ v ≤ 0) ∧
    (ebml_checked_hdr_child_bad_p_typed 17029 v dk sz = true ↔ v ≤ 0) ∧
    (ebml_checked_hdr_child_bad_p_typed 191 v dk sz = true ↔ sz ≠ 4) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold ebml_checked_hdr_child_bad_p_typed
    simp only [Int.reduceEq, Bool.not_eq_true', Bool.or_eq_true, decide_eq_false_iff_not,
               decide_eq_true_eq, ↓reduceDIte]

/-- 10. Universal EBML Header scanner (`scan-ebml-header-loop`) terminal & guard invariants:
    missing `DocType`, invalid `DocTypeReadVersion > DocTypeVersion`, depth/element cap `-9`,
    unknown-size child `-5`, and valid completion populating all 10 metadata slots. -/
theorem ebml_scan_header_loop_universal
    (buf mt : List Int) (cur hend max_e max_d seen dk erv dtv dtrv msl ec rem : Int)
    (hrem : rem ≥ 0) (hm : 10 ≤ aI64VecLenTyped mt) :
    (cur ≥ hend →
      ((ebml_checked_flag_set_p_typed seen 16 = false ∨ dtv ≤ 0 ∨ dtrv ≤ 0 ∨ dtrv > dtv) →
        ebml_checked_ebml_meta_rc_typed
          (ebml_checked_scan_ebml_header_loop_typed buf cur hend max_e max_d seen dk erv dtv dtrv msl ec mt rem hrem) = -6) ∧
      (ebml_checked_flag_set_p_typed seen 16 = true → 0 < dtv → 0 < dtrv → dtrv ≤ dtv →
        let out := ebml_checked_scan_ebml_header_loop_typed buf cur hend max_e max_d seen dk erv dtv dtrv msl ec mt rem hrem
        ebml_checked_ebml_meta_rc_typed out = 0 ∧
        aI64VecRefTyped out 1 = dk ∧ aI64VecRefTyped out 2 = erv ∧
        aI64VecRefTyped out 3 = dtrv ∧ aI64VecRefTyped out 4 = msl ∧
        aI64VecRefTyped out 5 = hend ∧ aI64VecRefTyped out 9 = ec)) ∧
    (cur < hend → rem ≤ 0 →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_ebml_header_loop_typed buf cur hend max_e max_d seen dk erv dtv dtrv msl ec mt rem hrem) = -6) ∧
    (cur < hend → 0 < rem → (max_d < 2 ∨ ec ≥ max_e) →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_ebml_header_loop_typed buf cur hend max_e max_d seen dk erv dtv dtrv msl ec mt rem hrem) = -9) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hge
    constructor
    · intro hbad
      rw [ebml_checked_scan_ebml_header_loop_typed]
      have hc : ((((!(ebml_checked_flag_set_p_typed seen 16)) || (decide (dtv ≤ 0))) ||
                  (decide (dtrv ≤ 0))) || (decide (dtrv > dtv))) = true := by
        rcases hbad with h1 | h2 | h3 | h4
        · rw [h1]; rfl
        · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (Or.inl (Or.inr h2))
        · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (Or.inr h3)
        · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h4
      simp only [hge, hc, ↓reduceDIte]
      exact meta_fail_rc mt (-6) hm
    · intro hseen hdtv hdtrv hle
      rw [ebml_checked_scan_ebml_header_loop_typed]
      have hc : ((((!(ebml_checked_flag_set_p_typed seen 16)) || (decide (dtv ≤ 0))) ||
                  (decide (dtrv ≤ 0))) || (decide (dtrv > dtv))) = false := by
        simp only [hseen, Bool.not_true, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [hge, hc, Bool.false_eq_true, ↓reduceDIte]
      refine ⟨meta_write_rc mt hm 0 dk erv dtrv msl hend 0 0 0 ec, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact meta_write_ref mt hm 0 dk erv dtrv msl hend 0 0 0 ec 1 (by omega) (by omega)
      · exact meta_write_ref mt hm 0 dk erv dtrv msl hend 0 0 0 ec 2 (by omega) (by omega)
      · exact meta_write_ref mt hm 0 dk erv dtrv msl hend 0 0 0 ec 3 (by omega) (by omega)
      · exact meta_write_ref mt hm 0 dk erv dtrv msl hend 0 0 0 ec 4 (by omega) (by omega)
      · exact meta_write_ref mt hm 0 dk erv dtrv msl hend 0 0 0 ec 5 (by omega) (by omega)
      · exact meta_write_ref mt hm 0 dk erv dtrv msl hend 0 0 0 ec 9 (by omega) (by omega)
  · intro hlt hr
    rw [ebml_checked_scan_ebml_header_loop_typed]
    simp only [show ¬ (cur ≥ hend) by omega, hr, ↓reduceDIte]
    exact meta_fail_rc mt (-6) hm
  · intro hlt hr hcap
    rw [ebml_checked_scan_ebml_header_loop_typed]
    have hc : ((decide (max_d < 2)) || (decide (ec ≥ max_e))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [show ¬ (cur ≥ hend) by omega, show ¬ (rem ≤ 0) by omega, hc, ↓reduceDIte]
    exact meta_fail_rc mt (-9) hm

/-! ## Section 4: SimpleBlock / Block Framing & Lacing Modes 0/1/2/3 (Theorems 11-13) -/

/-- 11. Universal Xiph lacing scanner (`scan-xiph-lacing`):
    terminal bound check (`sum ≤ bend - cur ↔ 0`, else `-8`), fuel/EOF rejection (`-8`),
    byte overflow rejection (`-8`), and return value strictly in `{0, -8}`. -/
theorem ebml_xiph_lacing_universal (buf : List Int) (cur bend left sum rem : Int) (hrem : rem ≥ 0) :
    (left ≤ 0 →
      (sum ≤ bend - cur → ebml_checked_scan_xiph_lacing_typed buf cur bend left sum rem hrem = 0) ∧
      (sum > bend - cur → ebml_checked_scan_xiph_lacing_typed buf cur bend left sum rem hrem = -8)) ∧
    (0 < left → (rem ≤ 0 ∨ cur ≥ bend) →
      ebml_checked_scan_xiph_lacing_typed buf cur bend left sum rem hrem = -8) ∧
    (0 < left → 0 < rem → cur < bend →
      ebml_checked_get_u8_typed buf cur > (bend - (cur + 1)) - sum →
      ebml_checked_scan_xiph_lacing_typed buf cur bend left sum rem hrem = -8) ∧
    (ebml_checked_scan_xiph_lacing_typed buf cur bend left sum rem hrem = 0 ∨
      ebml_checked_scan_xiph_lacing_typed buf cur bend left sum rem hrem = -8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hl; constructor
    · intro hs; rw [ebml_checked_scan_xiph_lacing_typed]; simp only [hl, hs, ↓reduceDIte]
    · intro hs; rw [ebml_checked_scan_xiph_lacing_typed]
      simp only [hl, show ¬ (sum ≤ bend - cur) by omega, ↓reduceDIte]
  · intro hl hor; rw [ebml_checked_scan_xiph_lacing_typed]
    rcases hor with hr | hc
    · simp only [show ¬ (left ≤ 0) by omega, hr, ↓reduceDIte]
    · split
      · omega
      · split
        · rfl
        · simp only [hc, ↓reduceDIte]
  · intro hl hr hc hovf; rw [ebml_checked_scan_xiph_lacing_typed]
    simp only [show ¬ (left ≤ 0) by omega, show ¬ (rem ≤ 0) by omega, show ¬ (cur ≥ bend) by omega,
               hovf, ↓reduceDIte]
  · fun_induction ebml_checked_scan_xiph_lacing_typed buf cur bend left sum rem hrem
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · rename_i ih; exact ih

/-- 12. Universal EBML signed-delta lacing step (`ebml-lacing-step`) and scanner (`scan-ebml-lacing`):
    bad VINT -> `-8`, negative signed-delta frame size -> `-8`, terminal bound check (`0` vs `-8`),
    and return value strictly in `{0, -8}`. -/
theorem ebml_ebml_lacing_universal (buf : List Int) (cur bend left prev sum rem : Int)
    (first : Bool) (hrem : rem ≥ 0) :
    (ebml_checked_read_size_packed_typed buf cur bend 8 < 0 →
      ebml_checked_ebml_lacing_step_typed buf cur bend prev first = -8) ∧
    (0 ≤ ebml_checked_read_size_packed_typed buf cur bend 8 →
      let szr := ebml_checked_read_size_packed_typed buf cur bend 8
      let val := ebml_checked_div_pos_typed szr 16
      let w := aFxAndInt szr 15
      let fsize := if first then val else prev + (val - ebml_checked_vint_signed_bias_typed w)
      (fsize < 0 → ebml_checked_ebml_lacing_step_typed buf cur bend prev first = -8) ∧
      (0 ≤ fsize → ebml_checked_ebml_lacing_step_typed buf cur bend prev first = fsize * 16 + w)) ∧
    (left ≤ 0 →
      (sum ≤ bend - cur →
        ebml_checked_scan_ebml_lacing_typed buf cur bend left prev sum first rem hrem = 0) ∧
      (sum > bend - cur →
        ebml_checked_scan_ebml_lacing_typed buf cur bend left prev sum first rem hrem = -8)) ∧
    (0 < left → (rem ≤ 0 ∨ cur ≥ bend) →
      ebml_checked_scan_ebml_lacing_typed buf cur bend left prev sum first rem hrem = -8) ∧
    (ebml_checked_scan_ebml_lacing_typed buf cur bend left prev sum first rem hrem = 0 ∨
      ebml_checked_scan_ebml_lacing_typed buf cur bend left prev sum first rem hrem = -8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hneg; unfold ebml_checked_ebml_lacing_step_typed; simp only [hneg, ↓reduceDIte]
  · intro hnn
    constructor
    · intro hf; unfold ebml_checked_ebml_lacing_step_typed
      cases first
      · simp only [Bool.false_eq_true, ↓reduceIte] at hf
        simp only [show ¬ (ebml_checked_read_size_packed_typed buf cur bend 8 < 0) by omega,
                   Bool.false_eq_true, ↓reduceDIte, hf]
      · simp only [↓reduceIte] at hf
        simp only [show ¬ (ebml_checked_read_size_packed_typed buf cur bend 8 < 0) by omega,
                   ↓reduceDIte, hf]
    · intro hf; unfold ebml_checked_ebml_lacing_step_typed
      cases first
      · simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
        simp only [show ¬ (ebml_checked_read_size_packed_typed buf cur bend 8 < 0) by omega,
                   Bool.false_eq_true, ↓reduceDIte]
        split
        · omega
        · rfl
      · simp only [↓reduceIte] at hf ⊢
        simp only [show ¬ (ebml_checked_read_size_packed_typed buf cur bend 8 < 0) by omega,
                   ↓reduceDIte]
        split
        · omega
        · rfl
  · intro hl; constructor
    · intro hs; rw [ebml_checked_scan_ebml_lacing_typed]; simp only [hl, hs, ↓reduceDIte]
    · intro hs; rw [ebml_checked_scan_ebml_lacing_typed]
      simp only [hl, show ¬ (sum ≤ bend - cur) by omega, ↓reduceDIte]
  · intro hl hor; rw [ebml_checked_scan_ebml_lacing_typed]
    rcases hor with hr | hc
    · simp only [show ¬ (left ≤ 0) by omega, hr, ↓reduceDIte]
    · split
      · omega
      · split
        · rfl
        · simp only [hc, ↓reduceDIte]
  · fun_induction ebml_checked_scan_ebml_lacing_typed buf cur bend left prev sum first rem hrem
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · rename_i ih; exact ih

/-- 13. Universal SimpleBlock / Block framing & lacing validator (`validate-simpleblock-body`):
    short (`< 4`) or oversized (`> max-block-bytes`) -> `-8`, non-positive track VINT -> `-8`,
    header overflow -> `-8`, `lace = 0` -> `0`, `lace = 2` divisibility check, and return in `{0, -8}`. -/
theorem ebml_validate_simpleblock_body_universal (buf : List Int) (bstart bend max_bb : Int) :
    ((bend - bstart < 4 ∨ bend - bstart > max_bb) →
      ebml_checked_validate_simpleblock_body_typed buf bstart bend max_bb = -8) ∧
    (4 ≤ bend - bstart → bend - bstart ≤ max_bb →
      ebml_checked_ebml_read_vint_size_at_typed buf bstart bend 8 ≤ 0 →
      ebml_checked_validate_simpleblock_body_typed buf bstart bend max_bb = -8) ∧
    (4 ≤ bend - bstart → bend - bstart ≤ max_bb →
      0 < ebml_checked_ebml_read_vint_size_at_typed buf bstart bend 8 →
      let tw := ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf bstart)
      let he := bstart + tw + 3
      let lace := aFxAndInt (aFxShrInt (ebml_checked_get_u8_typed buf (bstart + tw + 2)) 1) 3
      (he > bend → ebml_checked_validate_simpleblock_body_typed buf bstart bend max_bb = -8) ∧
      (he ≤ bend → lace = 0 →
        ebml_checked_validate_simpleblock_body_typed buf bstart bend max_bb = 0) ∧
      (he < bend → lace = 2 →
        (ebml_checked_mod_pos_typed (bend - (he + 1)) (ebml_checked_get_u8_typed buf he + 1) = 0 ↔
          ebml_checked_validate_simpleblock_body_typed buf bstart bend max_bb = 0))) ∧
    (ebml_checked_validate_simpleblock_body_typed buf bstart bend max_bb = 0 ∨
      ebml_checked_validate_simpleblock_body_typed buf bstart bend max_bb = -8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; unfold ebml_checked_validate_simpleblock_body_typed
    have hc : ((decide (bend - bstart < 4)) || (decide (bend - bstart > max_bb))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc, ↓reduceDIte]
  · intro h4 hmax htn; unfold ebml_checked_validate_simpleblock_body_typed
    have hc : ((decide (bend - bstart < 4)) || (decide (bend - bstart > max_bb))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hc, Bool.false_eq_true, htn, ↓reduceDIte]
  · intro h4 hmax htn
    have hc : ((decide (bend - bstart < 4)) || (decide (bend - bstart > max_bb))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro hgt; unfold ebml_checked_validate_simpleblock_body_typed
      simp only [hc, Bool.false_eq_true, show ¬ (ebml_checked_ebml_read_vint_size_at_typed buf bstart bend 8 ≤ 0) by omega,
                 hgt, ↓reduceDIte]
    · intro hle hl0; unfold ebml_checked_validate_simpleblock_body_typed
      simp only [hc, Bool.false_eq_true, show ¬ (ebml_checked_ebml_read_vint_size_at_typed buf bstart bend 8 ≤ 0) by omega,
                 show ¬ (bstart + ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf bstart) + 3 > bend) by omega,
                 hl0, ↓reduceDIte]
    · intro hlt hl2; unfold ebml_checked_validate_simpleblock_body_typed
      simp only [hc, Bool.false_eq_true, show ¬ (ebml_checked_ebml_read_vint_size_at_typed buf bstart bend 8 ≤ 0) by omega,
                 show ¬ (bstart + ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf bstart) + 3 > bend) by omega,
                 hl2, Int.reduceEq, show ¬ (bstart + ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed buf bstart) + 3 ≥ bend) by omega,
                 ↓reduceDIte]
      split
      · rename_i hm; constructor
        · intro _; rfl
        · intro _; exact hm
      · rename_i hm; constructor
        · intro h0; exact absurd h0 hm
        · intro h; omega
  · unfold ebml_checked_validate_simpleblock_body_typed
    dsimp only
    split
    · exact Or.inr rfl
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inr rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inr rfl
            · split
              · exact (ebml_xiph_lacing_universal _ _ _ _ _ _ _).2.2.2
              · split
                · split
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · exact (ebml_ebml_lacing_universal _ _ _ _ _ _ _ _ _).2.2.2.2

/-! ## Section 5: Non-Mutual Container Scanners & Top-Level Validator (Theorems 14-20) -/

/-- 14. Universal `Info` child predicate (`info-child-bad?`) and scanner (`scan-info-loop`):
    `TimestampScale > 0`, `Duration` float width in `{0, 4, 8}`, `CRC32 == 4`, terminal identity,
    fuel `-11`, and depth/element limit `-9`. -/
theorem ebml_info_scanner_universal
    (buf mt : List Int) (dp sz cur iend msl max_e max_d rem : Int)
    (hrem : rem ≥ 0) (hm : 10 ≤ aI64VecLenTyped mt) :
    (ebml_checked_info_child_bad_p_typed buf 2807729 dp sz = true ↔
      ebml_checked_read_ebml_uint_typed buf dp sz ≤ 0) ∧
    (ebml_checked_info_child_bad_p_typed buf 17545 dp sz = true ↔ sz ≠ 0 ∧ sz ≠ 4 ∧ sz ≠ 8) ∧
    (ebml_checked_info_child_bad_p_typed buf 191 dp sz = true ↔ sz ≠ 4) ∧
    (cur ≥ iend →
      ebml_checked_scan_info_loop_typed buf cur iend msl max_e max_d mt rem hrem = mt) ∧
    (cur < iend → rem ≤ 0 →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_info_loop_typed buf cur iend msl max_e max_d mt rem hrem) = -11) ∧
    (cur < iend → 0 < rem → (max_d < 3 ∨ ebml_checked_get_i64_typed mt 9 ≥ max_e) →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_info_loop_typed buf cur iend msl max_e max_d mt rem hrem) = -9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ebml_checked_info_child_bad_p_typed
    simp only [Int.reduceEq, decide_eq_true_eq, ↓reduceDIte]
  · unfold ebml_checked_info_child_bad_p_typed
    simp only [Int.reduceEq, ↓reduceDIte]
    by_cases h0 : sz = 0
    · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      constructor
      · intro h; contradiction
      · intro h; exact False.elim (h.1 rfl)
    · by_cases h4 : sz = 4
      · simp only [h4, Int.reduceEq, decide_false, Bool.not_false, decide_true, Bool.not_true,
                   Bool.false_eq_true, ↓reduceDIte]
        constructor
        · intro h; contradiction
        · intro h; exact False.elim (h.2.1 rfl)
      · simp only [show ¬ (sz = 0) from h0, show ¬ (sz = 4) from h4, decide_false, Bool.not_false,
                   Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, ↓reduceDIte]
        constructor
        · intro h8; exact ⟨h0, h4, h8⟩
        · intro h; exact h.2.2
  · unfold ebml_checked_info_child_bad_p_typed
    simp only [Int.reduceEq, Bool.not_eq_true', decide_eq_false_iff_not, ↓reduceDIte]
  · intro hge; rw [ebml_checked_scan_info_loop_typed]; simp only [hge, ↓reduceDIte]
  · intro hlt hr; rw [ebml_checked_scan_info_loop_typed]
    simp only [show ¬ (cur ≥ iend) by omega, hr, ↓reduceDIte]
    exact meta_fail_rc mt (-11) hm
  · intro hlt hr hcap; rw [ebml_checked_scan_info_loop_typed]
    have hc : (if _h : max_d < 3 then true else decide (ebml_checked_get_i64_typed mt 9 ≥ max_e)) = true := by
      rcases hcap with h1 | h2
      · simp only [h1, ↓reduceDIte]
      · split
        · rfl
        · simp only [decide_eq_true_eq]; exact h2
    simp only [show ¬ (cur ≥ iend) by omega, show ¬ (rem ≤ 0) by omega, hc, ↓reduceDIte]
    exact meta_fail_rc mt (-9) hm

/-- 15. Universal `TrackEntry` child predicates (`te-child-bit`, `te-child-bad?`) and scanner
    (`scan-track-entry-loop`): `TrackNumber > 0` (unique), `TrackType ∈ 1..254`, non-empty `CodecID`,
    `TrackUID > 0`, `DefaultDuration >= 0`, `TrackTimestampScale ∈ {0,4,8}`, `CRC32 == 4`. -/
theorem ebml_track_entry_scanner_universal
    (buf mt : List Int) (seen v sz cur tend msl max_e max_d tn rem : Int)
    (hrem : rem ≥ 0) (hm : 10 ≤ aI64VecLenTyped mt) :
    (ebml_checked_te_child_bit_typed 215 = 1 ∧ ebml_checked_te_child_bit_typed 131 = 2 ∧
     ebml_checked_te_child_bit_typed 134 = 4 ∧ ebml_checked_te_child_bit_typed 191 = 0) ∧
    (ebml_checked_te_child_bad_p_typed 215 seen v sz = true ↔
      ebml_checked_flag_set_p_typed seen 1 = true ∨ sz = 0 ∨ v ≤ 0) ∧
    (ebml_checked_te_child_bad_p_typed 131 seen v sz = true ↔ sz = 0 ∨ v < 1 ∨ v > 254) ∧
    (ebml_checked_te_child_bad_p_typed 134 seen v sz = true ↔ sz ≤ 0) ∧
    (ebml_checked_te_child_bad_p_typed 29637 seen v sz = true ↔ sz = 0 ∨ v ≤ 0) ∧
    (ebml_checked_te_child_bad_p_typed 2352003 seen v sz = true ↔ v < 0) ∧
    (ebml_checked_te_child_bad_p_typed 191 seen v sz = true ↔ sz ≠ 4) ∧
    (cur ≥ tend →
      ((tn ≤ 0 ∨ ebml_checked_flag_set_p_typed seen 2 = false ∨ ebml_checked_flag_set_p_typed seen 4 = false) →
        ebml_checked_ebml_meta_rc_typed
          (ebml_checked_scan_track_entry_loop_typed buf cur tend msl max_e max_d seen tn mt rem hrem) = -7) ∧
      (0 < tn → ebml_checked_flag_set_p_typed seen 2 = true → ebml_checked_flag_set_p_typed seen 4 = true →
        aI64VecRefTyped
          (ebml_checked_scan_track_entry_loop_typed buf cur tend msl max_e max_d seen tn mt rem hrem) 5 = tn)) ∧
    (cur < tend → 0 < rem → (max_d < 4 ∨ ebml_checked_get_i64_typed mt 9 ≥ max_e) →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_track_entry_loop_typed buf cur tend msl max_e max_d seen tn mt rem hrem) = -9) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ebml_checked_te_child_bad_p_typed
    simp only [Int.reduceEq, Bool.or_eq_true, decide_eq_true_eq, ↓reduceDIte]
    constructor
    · rintro ((h1 | h2) | h3)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rintro (h1 | h2 | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
  · unfold ebml_checked_te_child_bad_p_typed
    simp only [Int.reduceEq, Bool.or_eq_true, decide_eq_true_eq, ↓reduceDIte]
    constructor
    · rintro ((h1 | h2) | h3)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rintro (h1 | h2 | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
  · unfold ebml_checked_te_child_bad_p_typed
    simp only [Int.reduceEq, decide_eq_true_eq, ↓reduceDIte]
  · unfold ebml_checked_te_child_bad_p_typed
    simp only [Int.reduceEq, Bool.or_eq_true, decide_eq_true_eq, ↓reduceDIte]
  · unfold ebml_checked_te_child_bad_p_typed
    simp only [Int.reduceEq, decide_eq_true_eq, ↓reduceDIte]
  · unfold ebml_checked_te_child_bad_p_typed
    simp only [Int.reduceEq, Bool.not_eq_true', decide_eq_false_iff_not, ↓reduceDIte]
  · intro hge; constructor
    · intro hbad; rw [ebml_checked_scan_track_entry_loop_typed]
      simp only [hge, ↓reduceDIte]
      rcases hbad with h1 | h2 | h3
      · simp only [h1, ↓reduceDIte]; exact meta_fail_rc mt (-7) hm
      · split
        · exact meta_fail_rc mt (-7) hm
        · simp only [h2, Bool.not_false, ↓reduceDIte]; exact meta_fail_rc mt (-7) hm
      · split
        · exact meta_fail_rc mt (-7) hm
        · split
          · exact meta_fail_rc mt (-7) hm
          · simp only [h3, Bool.not_false, ↓reduceDIte]; exact meta_fail_rc mt (-7) hm
    · intro htn hs2 hs4; rw [ebml_checked_scan_track_entry_loop_typed]
      simp only [hge, show ¬ (tn ≤ 0) by omega, hs2, hs4, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      exact put_i64_ref_same mt 5 tn (by omega) (by omega)
  · intro hlt hr hcap; rw [ebml_checked_scan_track_entry_loop_typed]
    have hc : (if _h : max_d < 4 then true else decide (ebml_checked_get_i64_typed mt 9 ≥ max_e)) = true := by
      rcases hcap with h1 | h2
      · simp only [h1, ↓reduceDIte]
      · split
        · rfl
        · simp only [decide_eq_true_eq]; exact h2
    simp only [show ¬ (cur ≥ tend) by omega, show ¬ (rem ≤ 0) by omega, hc, ↓reduceDIte]
    exact meta_fail_rc mt (-9) hm

/-- 16. Universal `Tracks` child dispatch (`step-tracks-child`) and scanner (`scan-tracks-loop`):
    `max-tracks` cap (`-9`), negative size (`-4`), bad `CRC32` (`-7`), terminal `seen-tracks` write,
    and depth/element cap (`-9`). -/
theorem ebml_tracks_scanner_universal
    (buf mt : List Int) (id dp nxt cur tend msl max_e max_t max_d seen_t sz rem : Int)
    (hrem : rem ≥ 0) (hm : 10 ≤ aI64VecLenTyped mt) :
    (id = 174 → sz < 0 →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_step_tracks_child_typed buf id dp nxt msl max_e max_t max_d seen_t mt sz) = -4) ∧
    (id = 174 → 0 ≤ sz → ebml_checked_get_i64_typed mt 6 ≥ max_t →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_step_tracks_child_typed buf id dp nxt msl max_e max_t max_d seen_t mt sz) = -9) ∧
    (id = 191 → sz ≠ 4 →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_step_tracks_child_typed buf id dp nxt msl max_e max_t max_d seen_t mt sz) = -7) ∧
    (id ≠ 174 → id ≠ 191 →
      aI64VecRefTyped
        (ebml_checked_step_tracks_child_typed buf id dp nxt msl max_e max_t max_d seen_t mt sz) 5 = seen_t) ∧
    (cur ≥ tend →
      aI64VecRefTyped
        (ebml_checked_scan_tracks_loop_typed buf cur tend msl max_e max_t max_d seen_t mt rem hrem) 5 = seen_t) ∧
    (cur < tend → 0 < rem → (max_d < 3 ∨ ebml_checked_get_i64_typed mt 9 ≥ max_e) →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_tracks_loop_typed buf cur tend msl max_e max_t max_d seen_t mt rem hrem) = -9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hid hsz; subst hid; unfold ebml_checked_step_tracks_child_typed
    simp only [↓reduceDIte]
    split
    · exact meta_fail_rc mt (-4) hm
    · rename_i hnot; exfalso
      exact hnot (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hsz)
  · intro hid hsz hcap; subst hid; unfold ebml_checked_step_tracks_child_typed
    simp only [↓reduceDIte]
    split
    · simp only [show ¬ (sz < 0) by omega, ↓reduceDIte]; exact meta_fail_rc mt (-9) hm
    · rename_i hnot; exfalso
      exact hnot (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl hcap)
  · intro hid hne; subst hid; unfold ebml_checked_step_tracks_child_typed
    simp only [Int.reduceEq, ↓reduceDIte]
    split
    · exact meta_fail_rc mt (-7) hm
    · rename_i hnot; exfalso
      exact hnot (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; exact ⟨trivial, hne⟩)
  · intro h1 h2; unfold ebml_checked_step_tracks_child_typed
    simp only [h1, ↓reduceDIte]
    split
    · rename_i hbad; exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad; exact h2 hbad.1
    · exact put_i64_ref_same mt 5 seen_t (by omega) (by omega)
  · intro hge; rw [ebml_checked_scan_tracks_loop_typed]
    simp only [hge, ↓reduceDIte]
    exact put_i64_ref_same mt 5 seen_t (by omega) (by omega)
  · intro hlt hr hcap; rw [ebml_checked_scan_tracks_loop_typed]
    have hc : (if _h : max_d < 3 then true else decide (ebml_checked_get_i64_typed mt 9 ≥ max_e)) = true := by
      rcases hcap with h1 | h2
      · simp only [h1, ↓reduceDIte]
      · split
        · rfl
        · simp only [decide_eq_true_eq]; exact h2
    simp only [show ¬ (cur ≥ tend) by omega, show ¬ (rem ≤ 0) by omega, hc, ↓reduceDIte]
    exact meta_fail_rc mt (-9) hm

/-- 17. Universal `BlockGroup` scanner (`scan-blockgroup-loop`):
    terminal identity, fuel exhaustion (`-11`), and depth/element limit (`-9`). -/
theorem ebml_blockgroup_scanner_universal
    (buf mt : List Int) (cur bg_end msl max_e max_d max_bb rem : Int)
    (hrem : rem ≥ 0) (hm : 10 ≤ aI64VecLenTyped mt) :
    (cur ≥ bg_end →
      ebml_checked_scan_blockgroup_loop_typed buf cur bg_end msl max_e max_d max_bb mt rem hrem = mt) ∧
    (cur < bg_end → rem ≤ 0 →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_blockgroup_loop_typed buf cur bg_end msl max_e max_d max_bb mt rem hrem) = -11) ∧
    (cur < bg_end → 0 < rem → (max_d < 4 ∨ ebml_checked_get_i64_typed mt 9 ≥ max_e) →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_blockgroup_loop_typed buf cur bg_end msl max_e max_d max_bb mt rem hrem) = -9) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hge; rw [ebml_checked_scan_blockgroup_loop_typed]; simp only [hge, ↓reduceDIte]
  · intro hlt hr; rw [ebml_checked_scan_blockgroup_loop_typed]
    simp only [show ¬ (cur ≥ bg_end) by omega, hr, ↓reduceDIte]
    exact meta_fail_rc mt (-11) hm
  · intro hlt hr hcap; rw [ebml_checked_scan_blockgroup_loop_typed]
    have hc : (if _h : max_d < 4 then true else decide (ebml_checked_get_i64_typed mt 9 ≥ max_e)) = true := by
      rcases hcap with h1 | h2
      · simp only [h1, ↓reduceDIte]
      · split
        · rfl
        · simp only [decide_eq_true_eq]; exact h2
    simp only [show ¬ (cur ≥ bg_end) by omega, show ¬ (rem ≤ 0) by omega, hc, ↓reduceDIte]
    exact meta_fail_rc mt (-9) hm

/-- 18. Universal Segment-level ID predicate (`seg-level-id?`) and `Cluster` scanner (`scan-cluster-loop`):
    all 8 Segment-level Matroska master IDs recognized, terminal offset write into slot 5,
    fuel exhaustion (`-11`), and unknown-size Cluster termination on next Segment-level element. -/
theorem ebml_cluster_scanner_universal
    (buf mt : List Int) (id cur cl_end msl max_e max_d max_bb rem : Int)
    (unk : Bool) (hrem : rem ≥ 0) (hm : 10 ≤ aI64VecLenTyped mt) :
    (ebml_checked_seg_level_id_p_typed id = true ↔
      id = 524531317 ∨ id = 357149030 ∨ id = 374648427 ∨ id = 475249515 ∨
      id = 290298740 ∨ id = 272869232 ∨ id = 307544935 ∨ id = 423732329) ∧
    (cur ≥ cl_end →
      aI64VecRefTyped
        (ebml_checked_scan_cluster_loop_typed buf cur cl_end msl max_e max_d max_bb unk mt rem hrem) 5 = cur) ∧
    (cur < cl_end → rem ≤ 0 →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_cluster_loop_typed buf cur cl_end msl max_e max_d max_bb unk mt rem hrem) = -11) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ebml_checked_seg_level_id_p_typed
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h; rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> simp [h]
    · intro h; rcases h with h | h | h | h | h | h | h | h <;> simp [h]
  · intro hge; rw [ebml_checked_scan_cluster_loop_typed]
    simp only [hge, ↓reduceDIte]
    exact put_i64_ref_same mt 5 cur (by omega) (by omega)
  · intro hlt hr; rw [ebml_checked_scan_cluster_loop_typed]
    simp only [show ¬ (cur ≥ cl_end) by omega, hr, ↓reduceDIte]
    exact meta_fail_rc mt (-11) hm

/-- 19. Universal `Segment` child dispatch (`step-segment-child`) and scanner (`scan-segment-loop`):
    `FLAG-REQUIRE-TRACKS` (`flags & 8` with `track_count == 0` -> `-9`),
    `FLAG-FORBID-TRAILING` (`flags & 16` with `seg_end < total_end` -> `-10`),
    clean terminal write (`rc = 0`, `slot[4] = sdata`, `slot[5] = seg_end`),
    depth/element cap (`-9`), and bad child bounds (`-4`, `-7`). -/
theorem ebml_segment_scanner_universal
    (buf mt : List Int) (id dp nxt sz cur sdata seg_end total_end flags msl max_e max_t max_d max_bb seen_t rem : Int)
    (unk : Bool) (hrem : rem ≥ 0) (hm : 10 ≤ aI64VecLenTyped mt) :
    (id = 524531317 → nxt < dp →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_step_segment_child_typed buf id dp nxt sz unk msl max_e max_t max_d max_bb seen_t mt) = -4) ∧
    (id ≠ 524531317 → sz < 0 →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_step_segment_child_typed buf id dp nxt sz unk msl max_e max_t max_d max_bb seen_t mt) = -4) ∧
    (id = 191 → 0 ≤ sz → sz ≠ 4 →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_step_segment_child_typed buf id dp nxt sz unk msl max_e max_t max_d max_bb seen_t mt) = -7) ∧
    (cur ≥ seg_end →
      (ebml_checked_flag_set_p_typed flags 8 = true → ebml_checked_get_i64_typed mt 6 = 0 →
        ebml_checked_ebml_meta_rc_typed
          (ebml_checked_scan_segment_loop_typed buf cur sdata seg_end total_end flags msl max_e max_t max_d max_bb seen_t mt rem hrem) = -9) ∧
      ((ebml_checked_flag_set_p_typed flags 8 = false ∨ ebml_checked_get_i64_typed mt 6 ≠ 0) →
        ebml_checked_flag_set_p_typed flags 16 = true → seg_end < total_end →
        ebml_checked_ebml_meta_rc_typed
          (ebml_checked_scan_segment_loop_typed buf cur sdata seg_end total_end flags msl max_e max_t max_d max_bb seen_t mt rem hrem) = -10) ∧
      ((ebml_checked_flag_set_p_typed flags 8 = false ∨ ebml_checked_get_i64_typed mt 6 ≠ 0) →
        (ebml_checked_flag_set_p_typed flags 16 = false ∨ total_end ≤ seg_end) →
        let out := ebml_checked_scan_segment_loop_typed buf cur sdata seg_end total_end flags msl max_e max_t max_d max_bb seen_t mt rem hrem
        ebml_checked_ebml_meta_rc_typed out = 0 ∧
        aI64VecRefTyped out 4 = sdata ∧ aI64VecRefTyped out 5 = seg_end)) ∧
    (cur < seg_end → 0 < rem → (max_d < 2 ∨ ebml_checked_get_i64_typed mt 9 ≥ max_e) →
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_scan_segment_loop_typed buf cur sdata seg_end total_end flags msl max_e max_t max_d max_bb seen_t mt rem hrem) = -9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hid hlt; subst hid; unfold ebml_checked_step_segment_child_typed
    simp only [hlt, ↓reduceDIte]; exact meta_fail_rc mt (-4) hm
  · intro hne hsz; unfold ebml_checked_step_segment_child_typed
    simp only [hne, hsz, ↓reduceDIte]; exact meta_fail_rc mt (-4) hm
  · intro hid hsz hne; subst hid; unfold ebml_checked_step_segment_child_typed
    simp only [Int.reduceEq, show ¬ (sz < 0) by omega, ↓reduceDIte]
    split
    · exact meta_fail_rc mt (-7) hm
    · rename_i hnot; exfalso
      exact hnot (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; exact ⟨trivial, hne⟩)
  · intro hge
    refine ⟨?_, ?_, ?_⟩
    · intro hf8 ht0; rw [ebml_checked_scan_segment_loop_typed]
      simp only [hge, hf8, ht0, decide_true, Bool.true_and, ↓reduceDIte]
      exact meta_fail_rc mt (-9) hm
    · intro hok8 hf16 htr; rw [ebml_checked_scan_segment_loop_typed]
      simp only [hge, ↓reduceDIte]
      have h8f : (if _h : ebml_checked_flag_set_p_typed flags 8 = true then
                    decide (ebml_checked_get_i64_typed mt 6 = 0) else false) = false := by
        rcases hok8 with h1 | h2
        · simp only [h1, Bool.false_eq_true, ↓reduceDIte]
        · split
          · simp only [decide_eq_false_iff_not]; exact h2
          · rfl
      have h16t : ((ebml_checked_flag_set_p_typed flags 16) && (decide (seg_end < total_end))) = true := by
        rw [hf16]; simp only [Bool.true_and, decide_eq_true_eq]; exact htr
      simp only [h8f, Bool.false_eq_true, h16t, ↓reduceDIte]
      exact meta_fail_rc mt (-10) hm
    · intro hok8 hok16; rw [ebml_checked_scan_segment_loop_typed]
      simp only [hge, ↓reduceDIte]
      have h8f : (if _h : ebml_checked_flag_set_p_typed flags 8 = true then
                    decide (ebml_checked_get_i64_typed mt 6 = 0) else false) = false := by
        rcases hok8 with h1 | h2
        · simp only [h1, Bool.false_eq_true, ↓reduceDIte]
        · split
          · simp only [decide_eq_false_iff_not]; exact h2
          · rfl
      have h16f : ((ebml_checked_flag_set_p_typed flags 16) && (decide (seg_end < total_end))) = false := by
        rcases hok16 with h1 | h2
        · rw [h1]; rfl
        · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact Or.inr (by omega)
      simp only [h8f, h16f, Bool.false_eq_true, ↓reduceDIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [meta_rc_in_bounds _ (by rw [put_i64_len, put_i64_len, put_i64_len]; omega)]
        rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
            put_i64_ref_ne _ _ _ _ (by omega) (by omega),
            put_i64_ref_same mt 0 0 (by omega) (by omega)]
      · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
            put_i64_ref_same _ 4 sdata (by omega) (by rw [put_i64_len]; omega)]
      · exact put_i64_ref_same _ 5 seg_end (by omega) (by rw [put_i64_len, put_i64_len]; omega)
  · intro hlt hr hcap; rw [ebml_checked_scan_segment_loop_typed]
    have hc : (if _h : max_d < 2 then true else decide (ebml_checked_get_i64_typed mt 9 ≥ max_e)) = true := by
      rcases hcap with h1 | h2
      · simp only [h1, ↓reduceDIte]
      · split
        · rfl
        · simp only [decide_eq_true_eq]; exact h2
    simp only [show ¬ (cur ≥ seg_end) by omega, show ¬ (rem ≤ 0) by omega, hc, ↓reduceDIte]
    exact meta_fail_rc mt (-9) hm

/-- 20. Universal top-level `ebml-validate-into` guards:
    short `meta` cleared to `-1`, bad bounds/flags/caps -> `-1`, missing/truncated magic -> `-2`,
    unknown-size EBML Header -> `-5`, bad/OOB Header size -> `-4`, and wrapper equivalence. -/
theorem ebml_validate_into_guards_and_policy_universal
    (buf mt : List Int) (pos end_v flags max_e max_t max_d max_bb : Int) :
    (aI64VecLenTyped mt < 10 →
      ebml_checked_ebml_validate_into_typed buf pos end_v flags max_e max_t max_d max_bb mt =
        ebml_checked_clear_short_meta_typed mt) ∧
    (10 ≤ aI64VecLenTyped mt →
      ((ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = false ∨
        ebml_checked_ebml_flags_valid_p_typed flags = false ∨
        max_e ≤ 0 ∨ max_t ≤ 0 ∨ max_d ≤ 0 ∨ max_bb ≤ 0) →
        ebml_checked_ebml_meta_rc_typed
          (ebml_checked_ebml_validate_into_typed buf pos end_v flags max_e max_t max_d max_bb mt) = -1) ∧
      (ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true →
        ebml_checked_ebml_flags_valid_p_typed flags = true →
        0 < max_e → 0 < max_t → 0 < max_d → 0 < max_bb →
        ((ebml_checked_ebml_has_magic_p_typed buf pos end_v = false ∨ pos + 4 ≥ end_v) →
          ebml_checked_ebml_meta_rc_typed
            (ebml_checked_ebml_validate_into_typed buf pos end_v flags max_e max_t max_d max_bb mt) = -2) ∧
        (ebml_checked_ebml_has_magic_p_typed buf pos end_v = true → pos + 4 < end_v →
          (ebml_checked_read_size_packed_typed buf (pos + 4) end_v 8 < -100 →
            ebml_checked_ebml_meta_rc_typed
              (ebml_checked_ebml_validate_into_typed buf pos end_v flags max_e max_t max_d max_bb mt) = -5) ∧
          (ebml_checked_read_size_packed_typed buf (pos + 4) end_v 8 = -4 →
            ebml_checked_ebml_meta_rc_typed
              (ebml_checked_ebml_validate_into_typed buf pos end_v flags max_e max_t max_d max_bb mt) = -4)))) ∧
    (ebml_checked_ebml_valid_p_typed buf pos end_v flags max_e max_t max_d max_bb = true ↔
      ebml_checked_ebml_validate_typed buf pos end_v flags max_e max_t max_d max_bb = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; unfold ebml_checked_ebml_validate_into_typed; simp only [hlt, ↓reduceDIte]
  · intro hm
    refine ⟨?_, ?_⟩
    · intro hbad; unfold ebml_checked_ebml_validate_into_typed
      rw [dite_eq_right (show ¬ (aI64VecLenTyped mt < 10) by omega)]
      have hc : (if _h : (!(ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) = true then true
                 else if _h : (!(ebml_checked_ebml_flags_valid_p_typed flags)) = true then true
                 else if _h : max_e ≤ 0 then true
                 else if _h : max_t ≤ 0 then true
                 else if _h : max_d ≤ 0 then true
                 else decide (max_bb ≤ 0)) = true := by
        rcases hbad with h1 | h2 | h3 | h4 | h5 | h6
        · rw [h1]; rfl
        · split; · rfl
          rw [h2]; rfl
        · split; · rfl
          split; · rfl
          simp only [h3, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          simp only [h4, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          simp only [h5, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          simp only [decide_eq_true_eq]; exact h6
      rw [dite_eq_left hc]
      exact meta_fail_rc mt (-1) hm
    · intro hcb hfl hme hmt hmd hmbb
      have hc1 : (if _h : (!(ebml_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) = true then true
                  else if _h : (!(ebml_checked_ebml_flags_valid_p_typed flags)) = true then true
                  else if _h : max_e ≤ 0 then true
                  else if _h : max_t ≤ 0 then true
                  else if _h : max_d ≤ 0 then true
                  else decide (max_bb ≤ 0)) = false := by
        rw [hcb, hfl]
        simp only [Bool.not_true, Bool.false_eq_true, show ¬ (max_e ≤ 0) by omega,
                   show ¬ (max_t ≤ 0) by omega, show ¬ (max_d ≤ 0) by omega, ↓reduceDIte]
        simp only [decide_eq_false_iff_not]; omega
      constructor
      · intro hmag; unfold ebml_checked_ebml_validate_into_typed
        have hc2 : ((!(ebml_checked_ebml_has_magic_p_typed buf pos end_v)) ||
                    (decide (pos + 4 ≥ end_v))) = true := by
          rcases hmag with h1 | h2
          · rw [h1]; rfl
          · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h2
        simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hc1, Bool.false_eq_true, hc2, ↓reduceDIte]
        exact meta_fail_rc mt (-2) hm
      · intro hmag hlt4
        have hc2 : ((!(ebml_checked_ebml_has_magic_p_typed buf pos end_v)) ||
                    (decide (pos + 4 ≥ end_v))) = false := by
          rw [hmag]; simp only [Bool.not_true, Bool.false_or, decide_eq_false_iff_not]; omega
        constructor
        · intro hunk; unfold ebml_checked_ebml_validate_into_typed
          simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hc1, hc2, Bool.false_eq_true,
                     hunk, ↓reduceDIte]
          exact meta_fail_rc mt (-5) hm
        · intro hbad; unfold ebml_checked_ebml_validate_into_typed
          simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hc1, hc2, Bool.false_eq_true,
                     hbad, show ¬ ((-4 : Int) < -100) by omega, show (-4 : Int) < 0 by omega, ↓reduceDIte]
          exact meta_fail_rc mt (-4) hm
  · unfold ebml_checked_ebml_valid_p_typed
    simp only [decide_eq_true_eq]

/-! ## Section 6: Canonical Encoder & Diagnostics Universal Theorems (Theorems 21-24) -/

private theorem put_be16_len (dst : List Int) (wp v : Int) :
    aU8VecLenTyped (ebml_checked_put_be16_typed dst wp v) = aU8VecLenTyped dst := by
  unfold ebml_checked_put_be16_typed; rw [put_u8_len, put_u8_len]

private theorem put_be16_outside (dst : List Int) (wp v j : Int) (hout : j < wp ∨ wp + 2 ≤ j) :
    ebml_checked_get_u8_typed (ebml_checked_put_be16_typed dst wp v) j =
      ebml_checked_get_u8_typed dst j := by
  unfold ebml_checked_put_be16_typed
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem put_be32_len (dst : List Int) (wp v : Int) :
    aU8VecLenTyped (ebml_checked_put_be32_typed dst wp v) = aU8VecLenTyped dst := by
  unfold ebml_checked_put_be32_typed; rw [put_u8_len, put_u8_len, put_u8_len, put_u8_len]

private theorem put_be32_outside (dst : List Int) (wp v j : Int) (hout : j < wp ∨ wp + 4 ≤ j) :
    ebml_checked_get_u8_typed (ebml_checked_put_be32_typed dst wp v) j =
      ebml_checked_get_u8_typed dst j := by
  unfold ebml_checked_put_be32_typed
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem write_be_loop_len (dst : List Int) (wp val i rem : Int) (hrem : rem ≥ 0) :
    aU8VecLenTyped (ebml_checked_write_be_loop_typed dst wp val i rem hrem) = aU8VecLenTyped dst := by
  fun_induction ebml_checked_write_be_loop_typed dst wp val i rem hrem
  · rfl
  · rfl
  · rename_i ih; rw [ih, put_u8_len]

private theorem write_be_loop_outside (dst : List Int) (wp val i rem j : Int) (hrem : rem ≥ 0)
    (hout : j < wp ∨ wp + i + 1 ≤ j) :
    ebml_checked_get_u8_typed (ebml_checked_write_be_loop_typed dst wp val i rem hrem) j =
      ebml_checked_get_u8_typed dst j := by
  fun_induction ebml_checked_write_be_loop_typed dst wp val i rem hrem
  · rfl
  · rfl
  · rename_i ih
    rw [ih (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem write_vint_size_len_eq (dst : List Int) (wp val : Int) :
    aU8VecLenTyped (ebml_checked_ebml_write_vint_size_typed dst wp val) = aU8VecLenTyped dst := by
  unfold ebml_checked_ebml_write_vint_size_typed; dsimp only; split
  · rfl
  · rw [put_u8_len, write_be_loop_len]

private theorem write_vint_size_outside (dst : List Int) (wp val j : Int)
    (hout : j < wp ∨ wp + ebml_checked_ebml_vint_size_len_typed val ≤ j) :
    ebml_checked_get_u8_typed (ebml_checked_ebml_write_vint_size_typed dst wp val) j =
      ebml_checked_get_u8_typed dst j := by
  unfold ebml_checked_ebml_write_vint_size_typed; dsimp only; split
  · rfl
  · rw [get_u8_put_u8_ne _ _ _ _ (by omega), write_be_loop_outside _ _ _ _ _ _ _ (by omega)]

private theorem copy_u8_loop_len (dst : List Int) (doff : Int) (src : List Int) (soff i n rem : Int)
    (hrem : rem ≥ 0) :
    aU8VecLenTyped (ebml_checked_copy_u8_loop_typed dst doff src soff i n rem hrem) =
      aU8VecLenTyped dst := by
  fun_induction ebml_checked_copy_u8_loop_typed dst doff src soff i n rem hrem
  · rfl
  · rfl
  · rename_i ih; rw [ih, put_u8_len]

private theorem copy_u8_loop_outside (dst : List Int) (doff : Int) (src : List Int)
    (soff i n rem j : Int) (hrem : rem ≥ 0) (hout : j < doff + i ∨ doff + n ≤ j) :
    ebml_checked_get_u8_typed (ebml_checked_copy_u8_loop_typed dst doff src soff i n rem hrem) j =
      ebml_checked_get_u8_typed dst j := by
  fun_induction ebml_checked_copy_u8_loop_typed dst doff src soff i n rem hrem
  · rfl
  · rfl
  · rename_i ih
    rw [ih (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem copy_u8_loop_inside (dst : List Int) (doff : Int) (src : List Int)
    (soff i n rem k : Int) (hrem : rem ≥ 0)
    (h0 : 0 ≤ doff) (hhi : doff + n ≤ aU8VecLenTyped dst)
    (hi : 0 ≤ i) (hk1 : i ≤ k) (hk2 : k < n) (hrem_ge : n - i ≤ rem) :
    ebml_checked_get_u8_typed (ebml_checked_copy_u8_loop_typed dst doff src soff i n rem hrem) (doff + k) =
      ebml_checked_get_u8_typed src (soff + k) := by
  fun_induction ebml_checked_copy_u8_loop_typed dst doff src soff i n rem hrem generalizing k
  · omega
  · omega
  · rename_i d1 i1 rem1 _ _ _ ih
    by_cases hkeq : k = i1
    · subst hkeq
      rw [copy_u8_loop_outside _ _ _ _ _ _ _ _ _ (Or.inl (by omega))]
      have hb := get_u8_bounds src (soff + k)
      exact get_u8_put_u8_same d1 (doff + k) _ (by omega) (by omega) hb.1 (by omega)
    · exact ih k (by rw [put_u8_len]; omega) (by omega) (by omega) hk2 (by omega)

private theorem write_ebml_header_len (dst : List Int) (wp dk : Int) :
    aU8VecLenTyped (ebml_checked_write_ebml_header_typed dst wp dk) = aU8VecLenTyped dst := by
  unfold ebml_checked_write_ebml_header_typed; dsimp only
  rw [put_be32_len, put_be32_len]
  split
  · rw [put_be32_len, put_u8_len, put_be16_len, put_be32_len, put_be32_len, put_be32_len,
        put_be32_len, write_vint_size_len_eq, put_be32_len]
  · rw [put_be32_len, put_be32_len, put_u8_len, put_be16_len, put_be32_len, put_be32_len,
        put_be32_len, put_be32_len, write_vint_size_len_eq, put_be32_len]

private theorem write_ebml_header_outside (dst : List Int) (wp dk j : Int)
    (hout : j < wp ∨ wp + (if dk = 1 then 36 else 40) ≤ j) :
    ebml_checked_get_u8_typed (ebml_checked_write_ebml_header_typed dst wp dk) j =
      ebml_checked_get_u8_typed dst j := by
  unfold ebml_checked_write_ebml_header_typed; dsimp only
  by_cases h1 : dk = 1
  · simp only [h1, ↓reduceIte, ↓reduceDIte] at hout ⊢
    rw [put_be32_outside _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        put_be16_outside _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega),
        write_vint_size_outside _ _ _ _ (by
          have : ebml_checked_ebml_vint_size_len_typed 31 = 1 := by decide
          omega),
        put_be32_outside _ _ _ _ (by omega)]
  · simp only [h1, ↓reduceIte, ↓reduceDIte] at hout ⊢
    rw [put_be32_outside _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega),
        put_be16_outside _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega),
        write_vint_size_outside _ _ _ _ (by
          have : ebml_checked_ebml_vint_size_len_typed 35 = 1 := by decide
          omega),
        put_be32_outside _ _ _ _ (by omega)]

private theorem write_info_tracks_len (dst : List Int) (wp ck : Int) :
    aU8VecLenTyped (ebml_checked_write_info_tracks_typed dst wp ck) = aU8VecLenTyped dst := by
  unfold ebml_checked_write_info_tracks_typed; dsimp only; split
  · rw [put_u8_len, put_be32_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len,
        put_be32_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len,
        put_be32_len, put_u8_len, put_u8_len, put_u8_len, put_be32_len, put_u8_len, put_be32_len]
  · rw [put_be16_len, put_be32_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len,
        put_be32_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len,
        put_be32_len, put_u8_len, put_u8_len, put_u8_len, put_be32_len, put_u8_len, put_be32_len]

private theorem write_info_tracks_outside (dst : List Int) (wp ck j : Int)
    (hout : j < wp ∨ wp + (12 + if ck = 1 then 24 else 25) ≤ j) :
    ebml_checked_get_u8_typed (ebml_checked_write_info_tracks_typed dst wp ck) j =
      ebml_checked_get_u8_typed dst j := by
  unfold ebml_checked_write_info_tracks_typed; dsimp only
  by_cases h1 : ck = 1
  · simp only [h1, ↓reduceIte, ↓reduceDIte] at hout ⊢
    rw [get_u8_put_u8_ne _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega)]
  · simp only [h1, ↓reduceIte, ↓reduceDIte] at hout ⊢
    rw [put_be16_outside _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), put_be32_outside _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        put_be32_outside _ _ _ _ (by omega)]

/-- 21. Universal VINT size encoder (`ebml-vint-size-len`, `write-be-loop`, `ebml-write-vint-size`)
    and big-endian writers (`put-be32`, `put-be16`): exact byte widths `1..8`, negative/overflow `-1`,
    length preservation, and out-of-window byte preservation. -/
theorem ebml_vint_size_len_and_write_vint_universal (dst : List Int) (wp val v j : Int) :
    ((val < 0 ∨ val > 72057594037927934) → ebml_checked_ebml_vint_size_len_typed val = -1) ∧
    (0 ≤ val → val ≤ 126 → ebml_checked_ebml_vint_size_len_typed val = 1) ∧
    (127 ≤ val → val ≤ 16382 → ebml_checked_ebml_vint_size_len_typed val = 2) ∧
    (16383 ≤ val → val ≤ 2097150 → ebml_checked_ebml_vint_size_len_typed val = 3) ∧
    (2097151 ≤ val → val ≤ 268435454 → ebml_checked_ebml_vint_size_len_typed val = 4) ∧
    (0 ≤ val → val ≤ 72057594037927934 →
      1 ≤ ebml_checked_ebml_vint_size_len_typed val ∧ ebml_checked_ebml_vint_size_len_typed val ≤ 8) ∧
    (aU8VecLenTyped (ebml_checked_ebml_write_vint_size_typed dst wp val) = aU8VecLenTyped dst) ∧
    ((j < wp ∨ wp + ebml_checked_ebml_vint_size_len_typed val ≤ j) →
      ebml_checked_get_u8_typed (ebml_checked_ebml_write_vint_size_typed dst wp val) j =
        ebml_checked_get_u8_typed dst j) ∧
    (aU8VecLenTyped (ebml_checked_put_be32_typed dst wp v) = aU8VecLenTyped dst ∧
     aU8VecLenTyped (ebml_checked_put_be16_typed dst wp v) = aU8VecLenTyped dst) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, write_vint_size_len_eq dst wp val,
          fun h => write_vint_size_outside dst wp val j h,
          ⟨put_be32_len dst wp v, put_be16_len dst wp v⟩⟩
  · intro h; unfold ebml_checked_ebml_vint_size_len_typed
    rcases h with h1 | h2
    · simp only [h1, ↓reduceDIte]
    · simp only [show ¬ (val < 0) by omega, show ¬ (val ≤ 126) by omega, show ¬ (val ≤ 16382) by omega,
                 show ¬ (val ≤ 2097150) by omega, show ¬ (val ≤ 268435454) by omega,
                 show ¬ (val ≤ 34359738366) by omega, show ¬ (val ≤ 4398046511102) by omega,
                 show ¬ (val ≤ 562949953421310) by omega, show ¬ (val ≤ 72057594037927934) by omega,
                 ↓reduceDIte]
  · intro h0 h1; unfold ebml_checked_ebml_vint_size_len_typed
    simp only [show ¬ (val < 0) by omega, h1, ↓reduceDIte]
  · intro h0 h1; unfold ebml_checked_ebml_vint_size_len_typed
    simp only [show ¬ (val < 0) by omega, show ¬ (val ≤ 126) by omega, h1, ↓reduceDIte]
  · intro h0 h1; unfold ebml_checked_ebml_vint_size_len_typed
    simp only [show ¬ (val < 0) by omega, show ¬ (val ≤ 126) by omega,
               show ¬ (val ≤ 16382) by omega, h1, ↓reduceDIte]
  · intro h0 h1; unfold ebml_checked_ebml_vint_size_len_typed
    simp only [show ¬ (val < 0) by omega, show ¬ (val ≤ 126) by omega,
               show ¬ (val ≤ 16382) by omega, show ¬ (val ≤ 2097150) by omega, h1, ↓reduceDIte]
  · intro h0 h1; unfold ebml_checked_ebml_vint_size_len_typed
    repeat (first | omega | split)

/-- 22. Universal encoder size/check (`ebml-encode-webm-single-block-size`,
    `ebml-encode-webm-single-block-check`) and error-untouched `dst` invariant
    (`ebml-encode-webm-single-block-into` returns `dst` identically on `-1` or `-12`). -/
theorem ebml_encode_webm_single_block_size_check_and_untouched_universal
    (dst pay : List Int) (wp dk ck pay_off pay_len : Int) :
    (((dk ≠ 1 ∧ dk ≠ 2) ∨ (ck ≠ 1 ∧ ck ≠ 2) ∨ pay_len < 0 ∨ pay_len > 67108864) →
      ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len = -1) ∧
    ((dk = 1 ∨ dk = 2) → (ck = 1 ∨ ck = 2) → 0 ≤ pay_len → pay_len ≤ 67108864 →
      0 < ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len) ∧
    (ebml_checked_ebml_encode_webm_single_block_check_typed
        (aU8VecLenTyped dst) wp dk ck (aU8VecLenTyped pay) pay_off pay_len < 0 →
      ebml_checked_ebml_encode_webm_single_block_into_typed dst wp dk ck pay pay_off pay_len = dst) ∧
    (0 ≤ ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len →
      0 ≤ aU8VecLenTyped dst → 0 ≤ wp → wp ≤ aU8VecLenTyped dst →
      ebml_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = true →
      ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len > aU8VecLenTyped dst - wp →
      ebml_checked_ebml_encode_webm_single_block_check_typed
        (aU8VecLenTyped dst) wp dk ck (aU8VecLenTyped pay) pay_off pay_len = -12 ∧
      ebml_checked_ebml_encode_webm_single_block_into_typed dst wp dk ck pay pay_off pay_len = dst) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hbad; unfold ebml_checked_ebml_encode_webm_single_block_size_typed
    split
    · rfl
    · rename_i hnot; exfalso
      rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4
      · exact hnot (by simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                                  decide_eq_false_iff_not]; exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩)))
      · exact hnot (by simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                                  decide_eq_false_iff_not]; exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
      · exact hnot (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (Or.inr h3))
      · exact hnot (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h4)
  · intro hdk hck h0 hmax
    unfold ebml_checked_ebml_encode_webm_single_block_size_typed
    have hnot : (((((!(decide (dk = 1))) && (!(decide (dk = 2)))) ||
                  ((!(decide (ck = 1))) && (!(decide (ck = 2))))) ||
                 (decide (pay_len < 0))) || (decide (pay_len > 67108864))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
                 decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨⟨⟨hdk, hck⟩, by omega⟩, by omega⟩
    simp only [hnot, Bool.false_eq_true, ↓reduceDIte]
    have h1 : 1 ≤ ebml_checked_ebml_vint_size_len_typed (4 + pay_len) :=
      ((ebml_vint_size_len_and_write_vint_universal dst wp (4 + pay_len) 0 0).2.2.2.2.2.1 (by omega) (by omega)).1
    have h1u : ebml_checked_ebml_vint_size_len_typed (4 + pay_len) ≤ 8 :=
      ((ebml_vint_size_len_and_write_vint_universal dst wp (4 + pay_len) 0 0).2.2.2.2.2.1 (by omega) (by omega)).2
    have h2 : 1 ≤ ebml_checked_ebml_vint_size_len_typed (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len)) :=
      ((ebml_vint_size_len_and_write_vint_universal dst wp _ 0 0).2.2.2.2.2.1 (by omega) (by omega)).1
    have h2u : ebml_checked_ebml_vint_size_len_typed (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len)) ≤ 8 :=
      ((ebml_vint_size_len_and_write_vint_universal dst wp _ 0 0).2.2.2.2.2.1 (by omega) (by omega)).2
    have h3_24 : 1 ≤ ebml_checked_ebml_vint_size_len_typed
        (16 + 24 + ebml_checked_ebml_vint_size_len_typed (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len)) +
         (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len))) :=
      ((ebml_vint_size_len_and_write_vint_universal dst wp _ 0 0).2.2.2.2.2.1 (by omega) (by omega)).1
    have h3_25 : 1 ≤ ebml_checked_ebml_vint_size_len_typed
        (16 + 25 + ebml_checked_ebml_vint_size_len_typed (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len)) +
         (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len))) :=
      ((ebml_vint_size_len_and_write_vint_universal dst wp _ 0 0).2.2.2.2.2.1 (by omega) (by omega)).1
    rcases hdk with rfl | rfl <;> rcases hck with rfl | rfl <;>
      (simp only [Int.reduceEq, ↓reduceDIte]; omega)
  · intro hneg; unfold ebml_checked_ebml_encode_webm_single_block_into_typed
    simp only [hneg, ↓reduceDIte]
  · intro hneed hdl hwp0 hwp1 hsp hsmall
    have hchk : ebml_checked_ebml_encode_webm_single_block_check_typed
        (aU8VecLenTyped dst) wp dk ck (aU8VecLenTyped pay) pay_off pay_len = -12 := by
      unfold ebml_checked_ebml_encode_webm_single_block_check_typed
      dsimp only
      simp only [show ¬ (ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len < 0) by omega,
                 show ¬ (aU8VecLenTyped dst < 0) by omega, show ¬ (wp < 0) by omega,
                 show ¬ (wp > aU8VecLenTyped dst) by omega, hsp, Bool.not_true, Bool.false_eq_true,
                 hsmall, ↓reduceDIte]
    refine ⟨hchk, ?_⟩
    unfold ebml_checked_ebml_encode_webm_single_block_into_typed
    simp only [hchk, show (-12 : Int) < 0 by omega, ↓reduceDIte]

/-- 23. Universal canonical WebM/Matroska single-block encoder (`ebml-encode-webm-single-block-into`)
    framing, canary preservation at arbitrary non-zero `wp`, AND exact byte-for-byte payload identity
    `out[wp + (need - pay_len) + i] = pay[pay_off + i]` at arbitrary non-zero `pay_off` and `wp`! -/
theorem ebml_encode_webm_single_block_payload_and_canary_universal
    (dst pay : List Int) (wp dk ck pay_off pay_len : Int)
    (hdk : dk = 1 ∨ dk = 2) (hck : ck = 1 ∨ ck = 2)
    (hp0 : 0 ≤ pay_len) (hpmax : pay_len ≤ 67108864)
    (hwp0 : 0 ≤ wp)
    (hspan : ebml_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = true)
    (hfit : ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len ≤ aU8VecLenTyped dst - wp) :
    let need := ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len
    let out := ebml_checked_ebml_encode_webm_single_block_into_typed dst wp dk ck pay pay_off pay_len
    aU8VecLenTyped out = aU8VecLenTyped dst ∧
    (∀ j : Int, (j < wp ∨ wp + need ≤ j) →
      ebml_checked_get_u8_typed out j = ebml_checked_get_u8_typed dst j) ∧
    (∀ i : Int, 0 ≤ i → i < pay_len →
      ebml_checked_get_u8_typed out (wp + (need - pay_len) + i) =
        ebml_checked_get_u8_typed pay (pay_off + i)) := by
  have hdl := u8Len_nonneg dst
  have hneed_pos : 0 < ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len :=
    (ebml_encode_webm_single_block_size_check_and_untouched_universal dst pay wp dk ck pay_off pay_len).2.1
      hdk hck hp0 hpmax
  have hchk_eq : ebml_checked_ebml_encode_webm_single_block_check_typed
      (aU8VecLenTyped dst) wp dk ck (aU8VecLenTyped pay) pay_off pay_len =
      ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len := by
    unfold ebml_checked_ebml_encode_webm_single_block_check_typed; dsimp only
    rw [hspan]
    simp only [show ¬ (ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len < 0) by omega,
               show ¬ (aU8VecLenTyped dst < 0) by omega, show ¬ (wp < 0) by omega,
               show ¬ (wp > aU8VecLenTyped dst) by omega, Bool.not_true, Bool.false_eq_true,
               show ¬ (ebml_checked_ebml_encode_webm_single_block_size_typed dk ck pay_len > aU8VecLenTyped dst - wp) by omega,
               ↓reduceDIte]
  have hchk_nn : ¬ (ebml_checked_ebml_encode_webm_single_block_check_typed
      (aU8VecLenTyped dst) wp dk ck (aU8VecLenTyped pay) pay_off pay_len < 0) := by
    rw [hchk_eq]; omega
  have hsb_w : 1 ≤ ebml_checked_ebml_vint_size_len_typed (4 + pay_len) ∧
      ebml_checked_ebml_vint_size_len_typed (4 + pay_len) ≤ 8 :=
    (ebml_vint_size_len_and_write_vint_universal dst wp (4 + pay_len) 0 0).2.2.2.2.2.1 (by omega) (by omega)
  have hcl_w : 1 ≤ ebml_checked_ebml_vint_size_len_typed
        (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len)) ∧
      ebml_checked_ebml_vint_size_len_typed
        (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len)) ≤ 8 :=
    (ebml_vint_size_len_and_write_vint_universal dst wp _ 0 0).2.2.2.2.2.1 (by omega) (by omega)
  have hseg_w : ∀ t : Int, (t = 24 ∨ t = 25) →
      1 ≤ ebml_checked_ebml_vint_size_len_typed
        (16 + t + ebml_checked_ebml_vint_size_len_typed (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len)) +
         (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len))) ∧
      ebml_checked_ebml_vint_size_len_typed
        (16 + t + ebml_checked_ebml_vint_size_len_typed (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len)) +
         (4 + ebml_checked_ebml_vint_size_len_typed (4 + pay_len) + (4 + pay_len))) ≤ 8 := fun t ht =>
    (ebml_vint_size_len_and_write_vint_universal dst wp _ 0 0).2.2.2.2.2.1 (by omega) (by omega)
  have hseg_w24 := hseg_w 24 (Or.inl rfl)
  have hseg_w25 := hseg_w 25 (Or.inr rfl)
  rcases hdk with rfl | rfl <;> rcases hck with rfl | rfl
  all_goals
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold ebml_checked_ebml_encode_webm_single_block_into_typed
      simp only [hchk_nn, ↓reduceDIte]
      rw [copy_u8_loop_len, put_be32_len, write_vint_size_len_eq, put_u8_len, put_u8_len,
          put_u8_len, put_u8_len, write_vint_size_len_eq, put_be32_len, write_info_tracks_len,
          write_vint_size_len_eq, put_be32_len, write_ebml_header_len]
    · intro j hout
      unfold ebml_checked_ebml_encode_webm_single_block_into_typed
      simp only [hchk_nn, Int.reduceEq, ↓reduceDIte]
      unfold ebml_checked_ebml_encode_webm_single_block_size_typed at hout
      simp only [Int.reduceEq, decide_true, decide_false, Bool.not_true, Bool.not_false,
                 Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or,
                 show decide (pay_len < 0) = false by simp only [decide_eq_false_iff_not]; omega,
                 show decide (pay_len > 67108864) = false by simp only [decide_eq_false_iff_not]; omega,
                 Bool.false_eq_true, ↓reduceDIte] at hout
      rw [copy_u8_loop_outside _ _ _ _ _ _ _ _ _ (by omega),
          put_be32_outside _ _ _ _ (by omega),
          write_vint_size_outside _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          write_vint_size_outside _ _ _ _ (by omega),
          put_be32_outside _ _ _ _ (by omega),
          write_info_tracks_outside _ _ _ _ (by simp only [Int.reduceEq, ↓reduceIte]; omega),
          write_vint_size_outside _ _ _ _ (by omega),
          put_be32_outside _ _ _ _ (by omega),
          write_ebml_header_outside _ _ _ _ (by simp only [Int.reduceEq, ↓reduceIte]; omega)]
    · intro i hi0 hilt
      unfold ebml_checked_ebml_encode_webm_single_block_into_typed
      simp only [hchk_nn, Int.reduceEq, ↓reduceDIte]
      unfold ebml_checked_ebml_encode_webm_single_block_size_typed at hfit ⊢
      simp only [Int.reduceEq, decide_true, decide_false, Bool.not_true, Bool.not_false,
                 Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or,
                 show decide (pay_len < 0) = false by simp only [decide_eq_false_iff_not]; omega,
                 show decide (pay_len > 67108864) = false by simp only [decide_eq_false_iff_not]; omega,
                 Bool.false_eq_true, ↓reduceDIte] at hfit ⊢
      refine Eq.trans (congrArg (ebml_checked_get_u8_typed _) ?_)
        (copy_u8_loop_inside _ _ pay pay_off 0 pay_len _ i _
          (by omega) ?_ (by omega) hi0 hilt
          (by simp only [show ¬ (pay_len < 0) by omega, ↓reduceDIte]; omega))
      · omega
      · rw [put_be32_len, write_vint_size_len_eq, put_u8_len, put_u8_len, put_u8_len, put_u8_len,
            write_vint_size_len_eq, put_be32_len, write_info_tracks_len, write_vint_size_len_eq,
            put_be32_len, write_ebml_header_len]
        omega

/-- 24. Universal diagnostic strings (`ebml-err-msg` for all 13 codes `0, -1..-12` + fallback)
    and top-level convenience wrappers (`ebml-validate`, `ebml-valid?`). -/
theorem ebml_err_msg_and_wrappers_universal
    (rc : Int) (buf : List Int) (pos end_v flags max_e max_t max_d max_bb : Int) :
    (ebml_checked_ebml_err_msg_typed 0 ≠ ebml_checked_ebml_err_msg_typed (-1) ∧
     ebml_checked_ebml_err_msg_typed (-1) ≠ ebml_checked_ebml_err_msg_typed (-2) ∧
     ebml_checked_ebml_err_msg_typed (-2) ≠ ebml_checked_ebml_err_msg_typed (-3) ∧
     ebml_checked_ebml_err_msg_typed (-3) ≠ ebml_checked_ebml_err_msg_typed (-4) ∧
     ebml_checked_ebml_err_msg_typed (-4) ≠ ebml_checked_ebml_err_msg_typed (-5) ∧
     ebml_checked_ebml_err_msg_typed (-5) ≠ ebml_checked_ebml_err_msg_typed (-6) ∧
     ebml_checked_ebml_err_msg_typed (-6) ≠ ebml_checked_ebml_err_msg_typed (-7) ∧
     ebml_checked_ebml_err_msg_typed (-7) ≠ ebml_checked_ebml_err_msg_typed (-8) ∧
     ebml_checked_ebml_err_msg_typed (-8) ≠ ebml_checked_ebml_err_msg_typed (-9) ∧
     ebml_checked_ebml_err_msg_typed (-9) ≠ ebml_checked_ebml_err_msg_typed (-10) ∧
     ebml_checked_ebml_err_msg_typed (-10) ≠ ebml_checked_ebml_err_msg_typed (-11) ∧
     ebml_checked_ebml_err_msg_typed (-11) ≠ ebml_checked_ebml_err_msg_typed (-12) ∧
     ebml_checked_ebml_err_msg_typed (-12) ≠ ebml_checked_ebml_err_msg_typed (-99)) ∧
    ((rc > 0 ∨ rc < -12) → ebml_checked_ebml_err_msg_typed rc = ebml_checked_ebml_err_msg_typed (-99)) ∧
    (ebml_checked_ebml_validate_typed buf pos end_v flags max_e max_t max_d max_bb =
      ebml_checked_ebml_meta_rc_typed
        (ebml_checked_ebml_validate_into_typed buf pos end_v flags max_e max_t max_d max_bb
          ebml_checked_ebml_meta_new_typed)) ∧
    (ebml_checked_ebml_valid_p_typed buf pos end_v flags max_e max_t max_d max_bb =
      decide (ebml_checked_ebml_validate_typed buf pos end_v flags max_e max_t max_d max_bb = 0)) := by
  refine ⟨by decide, ?_, rfl, rfl⟩
  intro h; unfold ebml_checked_ebml_err_msg_typed
  simp only [show ¬ (rc = 0) by omega, show ¬ (rc = -1) by omega, show ¬ (rc = -2) by omega,
             show ¬ (rc = -3) by omega, show ¬ (rc = -4) by omega, show ¬ (rc = -5) by omega,
             show ¬ (rc = -6) by omega, show ¬ (rc = -7) by omega, show ¬ (rc = -8) by omega,
             show ¬ (rc = -9) by omega, show ¬ (rc = -10) by omega, show ¬ (rc = -11) by omega,
             show ¬ (rc = -12) by omega, Int.reduceEq, ↓reduceDIte]

/-! ## Section 7: Concrete End-to-End Witnesses (Theorems 25-27) -/

private noncomputable def witnessDst105CanaryBuf : List Int :=
  sparseBuf 105 (fun _ => 170)

private noncomputable def witnessPay5Buf : List Int :=
  sparseBuf 5 (fun i => 64 + (i : Int))

private def witnessWebmMinBuf : List Int :=
  [26, 69, 223, 163, 135, 66, 130, 132, 119, 101, 98, 109, 24, 83, 128, 103, 128]

private def witnessMkvMinBuf : List Int :=
  [26, 69, 223, 163, 139, 66, 130, 136, 109, 97, 116, 114, 111, 115, 107, 97, 24, 83, 128, 103, 128]

private def witnessWebmHdrOnlyBuf : List Int :=
  [26, 69, 223, 163, 135, 66, 130, 132, 119, 101, 98, 109]

private def witnessMkvHdrOnlyBuf : List Int :=
  [26, 69, 223, 163, 139, 66, 130, 136, 109, 97, 116, 114, 111, 115, 107, 97]

private def witnessWebmTrailBuf : List Int :=
  [26, 69, 223, 163, 135, 66, 130, 132, 119, 101, 98, 109, 24, 83, 128, 103, 128, 0]

private theorem header_webm_step (b : List Int)
    (hid : ebml_checked_ebml_read_vint_id_at_typed b 5 12 = 136210)
    (hsz : ebml_checked_read_size_packed_typed b 7 12 8 = 65)
    (hdt : ebml_checked_classify_doctype_typed b 8 4 = 1) :
    ebml_checked_scan_ebml_header_loop_typed b 5 12 64 8 0 0 1 1 1 8 1
      ebml_checked_ebml_meta_new_typed 7 (by omega) =
    ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2 := by
  rw [ebml_checked_scan_ebml_header_loop_typed]
  simp only [show ¬ ((5 : Int) ≥ 12) by omega, show ¬ ((7 : Int) ≤ 0) by omega,
             show ((decide ((8 : Int) < 2)) || (decide ((1 : Int) ≥ 64))) = false by decide,
             hid, show ¬ ((136210 : Int) < 0) by omega,
             show ebml_checked_div_pos_typed 136210 8 = 17026 by decide,
             show (5 + aFxAndInt 136210 7 : Int) = 7 by decide,
             hsz, show ¬ ((65 : Int) < -100) by omega, show ¬ ((65 : Int) < 0) by omega,
             show (7 + aFxAndInt 65 15 : Int) = 8 by decide,
             show ebml_checked_div_pos_typed 65 16 = 4 by decide,
             show ¬ ((4 : Int) > 12 - 8) by omega,
             hdt, show ebml_checked_hdr_child_bit_typed 17026 = 16 by decide,
             show ebml_checked_flag_set_p_typed 0 16 = false by decide,
             show ebml_checked_hdr_child_bad_p_typed 17026 0 1 4 = false by decide,
             show aFxOrInt 0 16 = 16 by decide,
             Int.reduceEq, Bool.false_eq_true, ↓reduceDIte]
  rw [ebml_checked_scan_ebml_header_loop_typed]
  simp only [show (8 + 4 : Int) ≥ 12 by omega,
             show ((((!(ebml_checked_flag_set_p_typed 16 16)) || (decide ((1 : Int) ≤ 0))) ||
                    (decide ((1 : Int) ≤ 0))) || (decide ((1 : Int) > 1))) = false by decide,
             Bool.false_eq_true, ↓reduceDIte]
  rfl

private theorem header_mkv_step (b : List Int)
    (hid : ebml_checked_ebml_read_vint_id_at_typed b 5 16 = 136210)
    (hsz : ebml_checked_read_size_packed_typed b 7 16 8 = 129)
    (hdt : ebml_checked_classify_doctype_typed b 8 8 = 2) :
    ebml_checked_scan_ebml_header_loop_typed b 5 16 64 8 0 0 1 1 1 8 1
      ebml_checked_ebml_meta_new_typed 11 (by omega) =
    ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 2 1 1 8 16 0 0 0 2 := by
  rw [ebml_checked_scan_ebml_header_loop_typed]
  simp only [show ¬ ((5 : Int) ≥ 16) by omega, show ¬ ((11 : Int) ≤ 0) by omega,
             show ((decide ((8 : Int) < 2)) || (decide ((1 : Int) ≥ 64))) = false by decide,
             hid, show ¬ ((136210 : Int) < 0) by omega,
             show ebml_checked_div_pos_typed 136210 8 = 17026 by decide,
             show (5 + aFxAndInt 136210 7 : Int) = 7 by decide,
             hsz, show ¬ ((129 : Int) < -100) by omega, show ¬ ((129 : Int) < 0) by omega,
             show (7 + aFxAndInt 129 15 : Int) = 8 by decide,
             show ebml_checked_div_pos_typed 129 16 = 8 by decide,
             show ¬ ((8 : Int) > 16 - 8) by omega,
             hdt, show ebml_checked_hdr_child_bit_typed 17026 = 16 by decide,
             show ebml_checked_flag_set_p_typed 0 16 = false by decide,
             show ebml_checked_hdr_child_bad_p_typed 17026 0 2 8 = false by decide,
             show aFxOrInt 0 16 = 16 by decide,
             Int.reduceEq, Bool.false_eq_true, ↓reduceDIte]
  rw [ebml_checked_scan_ebml_header_loop_typed]
  simp only [show (8 + 8 : Int) ≥ 16 by omega,
             show ((((!(ebml_checked_flag_set_p_typed 16 16)) || (decide ((1 : Int) ≤ 0))) ||
                    (decide ((1 : Int) ≤ 0))) || (decide ((1 : Int) > 1))) = false by decide,
             Bool.false_eq_true, ↓reduceDIte]
  rfl

/-- 25. Concrete end-to-end encoder canary preservation, payload identity, and
    WebM/Matroska validation witness:
    encodes BOTH WebM/VP9 (`dk=1, ck=1`, 94 bytes) and Matroska/Opus (`dk=2, ck=2`, 99 bytes)
    at non-zero `wp = 2` and non-zero `pay_off = 1` (`pay_len = 3`, bytes `65, 66, 67`) into a
    105-byte `0xAA` (`170`) canary buffer, proving exact sizes, untouched `0xAA` prefix/suffix
    canaries, exact byte-for-byte payload identity, AND end-to-end `ebml-validate-into` acceptance
    of both WebM (`flags = 23`, `doc_type_kind = 1`) and Matroska (`flags = 22`, `doc_type_kind = 2`). -/
theorem witness_ebml_encode_roundtrip_webm_and_matroska :
    let outW := ebml_checked_ebml_encode_webm_single_block_into_typed
                  witnessDst105CanaryBuf 2 1 1 witnessPay5Buf 1 3
    let outM := ebml_checked_ebml_encode_webm_single_block_into_typed
                  witnessDst105CanaryBuf 2 2 2 witnessPay5Buf 1 3
    ebml_checked_ebml_encode_webm_single_block_size_typed 1 1 3 = 94 ∧
    ebml_checked_ebml_encode_webm_single_block_size_typed 2 2 3 = 99 ∧
    ebml_checked_get_u8_typed outW 0 = 170 ∧
    ebml_checked_get_u8_typed outW 1 = 170 ∧
    ebml_checked_get_u8_typed outW 96 = 170 ∧
    ebml_checked_get_u8_typed outW 104 = 170 ∧
    ebml_checked_get_u8_typed outW 93 = 65 ∧
    ebml_checked_get_u8_typed outW 94 = 66 ∧
    ebml_checked_get_u8_typed outW 95 = 67 ∧
    ebml_checked_get_u8_typed outM 0 = 170 ∧
    ebml_checked_get_u8_typed outM 101 = 170 ∧
    ebml_checked_get_u8_typed outM 98 = 65 ∧
    ebml_checked_get_u8_typed outM 99 = 66 ∧
    ebml_checked_get_u8_typed outM 100 = 67 ∧
    ebml_checked_ebml_valid_p_typed witnessWebmMinBuf 0 17 23 64 4 8 1024 = true ∧
    ebml_checked_ebml_valid_p_typed witnessMkvMinBuf 0 21 22 64 4 8 1024 = true := by
  have hdl : aU8VecLenTyped witnessDst105CanaryBuf = 105 := sparseBuf_len 105 _
  have hpl : aU8VecLenTyped witnessPay5Buf = 5 := sparseBuf_len 5 _
  have hszW : ebml_checked_ebml_encode_webm_single_block_size_typed 1 1 3 = 94 := by decide
  have hszM : ebml_checked_ebml_encode_webm_single_block_size_typed 2 2 3 = 99 := by decide
  have hsp : ebml_checked_check_span_typed (aU8VecLenTyped witnessPay5Buf) 1 3 = true := by
    rw [hpl]; decide
  have hW := ebml_encode_webm_single_block_payload_and_canary_universal
    witnessDst105CanaryBuf witnessPay5Buf 2 1 1 1 3 (Or.inl rfl) (Or.inl rfl)
    (by omega) (by omega) (by omega) hsp (by rw [hszW, hdl]; omega)
  have hM := ebml_encode_webm_single_block_payload_and_canary_universal
    witnessDst105CanaryBuf witnessPay5Buf 2 2 2 1 3 (Or.inr rfl) (Or.inr rfl)
    (by omega) (by omega) (by omega) hsp (by rw [hszM, hdl]; omega)
  have hp1 : ebml_checked_get_u8_typed witnessPay5Buf 1 = 65 :=
    sparseBuf_get 5 _ 1 (by omega) (by omega) (by decide) (by decide)
  have hp2 : ebml_checked_get_u8_typed witnessPay5Buf 2 = 66 :=
    sparseBuf_get 5 _ 2 (by omega) (by omega) (by decide) (by decide)
  have hp3 : ebml_checked_get_u8_typed witnessPay5Buf 3 = 67 :=
    sparseBuf_get 5 _ 3 (by omega) (by omega) (by decide) (by decide)
  refine ⟨hszW, hszM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW.2.1 0 (Or.inl (by omega))]
    exact sparseBuf_get 105 _ 0 (by omega) (by omega) (by omega) (by omega)
  · rw [hW.2.1 1 (Or.inl (by omega))]
    exact sparseBuf_get 105 _ 1 (by omega) (by omega) (by omega) (by omega)
  · rw [hW.2.1 96 (Or.inr (by rw [hszW]; omega))]
    exact sparseBuf_get 105 _ 96 (by omega) (by omega) (by omega) (by omega)
  · rw [hW.2.1 104 (Or.inr (by rw [hszW]; omega))]
    exact sparseBuf_get 105 _ 104 (by omega) (by omega) (by omega) (by omega)
  · have h := hW.2.2 0 (by omega) (by omega)
    rw [hszW] at h; rw [show (2 + (94 - 3) + 0 : Int) = 93 from rfl, show (1 + 0 : Int) = 1 from rfl, hp1] at h
    exact h
  · have h := hW.2.2 1 (by omega) (by omega)
    rw [hszW] at h; rw [show (2 + (94 - 3) + 1 : Int) = 94 from rfl, show (1 + 1 : Int) = 2 from rfl, hp2] at h
    exact h
  · have h := hW.2.2 2 (by omega) (by omega)
    rw [hszW] at h; rw [show (2 + (94 - 3) + 2 : Int) = 95 from rfl, show (1 + 2 : Int) = 3 from rfl, hp3] at h
    exact h
  · rw [hM.2.1 0 (Or.inl (by omega))]
    exact sparseBuf_get 105 _ 0 (by omega) (by omega) (by omega) (by omega)
  · rw [hM.2.1 101 (Or.inr (by rw [hszM]; omega))]
    exact sparseBuf_get 105 _ 101 (by omega) (by omega) (by omega) (by omega)
  · have h := hM.2.2 0 (by omega) (by omega)
    rw [hszM] at h; rw [show (2 + (99 - 3) + 0 : Int) = 98 from rfl, show (1 + 0 : Int) = 1 from rfl, hp1] at h
    exact h
  · have h := hM.2.2 1 (by omega) (by omega)
    rw [hszM] at h; rw [show (2 + (99 - 3) + 1 : Int) = 99 from rfl, show (1 + 1 : Int) = 2 from rfl, hp2] at h
    exact h
  · have h := hM.2.2 2 (by omega) (by omega)
    rw [hszM] at h; rw [show (2 + (99 - 3) + 2 : Int) = 100 from rfl, show (1 + 2 : Int) = 3 from rfl, hp3] at h
    exact h
  · -- WebM minimal document validation under flags = 23
    have hdt : ebml_checked_classify_doctype_typed witnessWebmMinBuf 8 4 = 1 :=
      (ebml_doctype_and_ascii_printable_universal witnessWebmMinBuf 8 4).2.2.2.1
        rfl (by decide) (by decide) (by decide) (by decide)
    have hhdr := header_webm_step witnessWebmMinBuf (by decide) (by decide) hdt
    unfold ebml_checked_ebml_valid_p_typed ebml_checked_ebml_validate_typed ebml_checked_ebml_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped ebml_checked_ebml_meta_new_typed < 10) by decide,
               show ebml_checked_check_bounds_typed (aU8VecLenTyped witnessWebmMinBuf) 0 17 = true by decide,
               show ebml_checked_ebml_flags_valid_p_typed 23 = true by decide,
               show ¬ ((64 : Int) ≤ 0) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
               show ¬ ((8 : Int) ≤ 0) by omega, show decide ((1024 : Int) ≤ 0) = false by decide,
               show ebml_checked_ebml_has_magic_p_typed witnessWebmMinBuf 0 17 = true by decide,
               show decide ((0 + 4 : Int) ≥ 17) = false by decide,
               show ebml_checked_read_size_packed_typed witnessWebmMinBuf (0 + 4) 17 8 = 113 by decide,
               show ¬ ((113 : Int) < -100) by omega, show ¬ ((113 : Int) < 0) by omega,
               show (0 + 4 + aFxAndInt 113 15 : Int) = 5 by decide,
               show ebml_checked_div_pos_typed 113 16 = 7 by decide,
               show ¬ ((7 : Int) > 17 - 5) by omega,
               show (5 + 7 : Int) = 12 from rfl, hhdr,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 0 = 0 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 1 = 1 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 4 = 8 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 9 = 2 by decide,
               show ebml_checked_ebml_read_vint_id_at_typed witnessWebmMinBuf 12 17 = 3265004348 by decide,
               show ebml_checked_div_pos_typed 3265004348 8 = 408125543 by decide,
               show (12 + aFxAndInt 3265004348 7 : Int) = 16 by decide,
               show ebml_checked_read_size_packed_typed witnessWebmMinBuf 16 17 8 = 1 by decide,
               show (16 + aFxAndInt 1 15 : Int) = 17 by decide,
               show ebml_checked_div_pos_typed 1 16 = 0 by decide,
               show ¬ ((0 : Int) < 0) by omega, show ¬ ((12 : Int) ≥ 17) by omega,
               show ¬ ((3265004348 : Int) < 0) by omega, show ¬ ((2 : Int) ≥ 64) by omega,
               show ¬ ((1 : Int) = -4) by omega, show ¬ ((1 : Int) < -100) by omega,
               show decide ((1 : Int) < -100) = false by decide,
               show decide ((0 : Int) > 17 - 17) = false by decide,
               show ¬ ((17 + 0 : Int) < 17) by omega,
               Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and,
               Bool.true_and, Bool.and_true, Bool.false_eq_true, decide_true, ↓reduceDIte]
    rw [decide_eq_true_eq]
    exact (((ebml_segment_scanner_universal witnessWebmMinBuf _ 0 0 0 0 17 17 (17 + 0) 17 23 8 64 4 8 1024 0 ((17 + 0) - 17) false (by omega) (by decide)).2.2.2.1 (by omega)).2.2 (Or.inl (by decide)) (Or.inr (by omega))).1
  · -- Matroska minimal document validation under flags = 22
    have hdt : ebml_checked_classify_doctype_typed witnessMkvMinBuf 8 8 = 2 :=
      (ebml_doctype_and_ascii_printable_universal witnessMkvMinBuf 8 8).2.2.2.2 rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hhdr := header_mkv_step witnessMkvMinBuf (by decide) (by decide) hdt
    unfold ebml_checked_ebml_valid_p_typed ebml_checked_ebml_validate_typed ebml_checked_ebml_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped ebml_checked_ebml_meta_new_typed < 10) by decide,
               show ebml_checked_check_bounds_typed (aU8VecLenTyped witnessMkvMinBuf) 0 21 = true by decide,
               show ebml_checked_ebml_flags_valid_p_typed 22 = true by decide,
               show ¬ ((64 : Int) ≤ 0) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
               show ¬ ((8 : Int) ≤ 0) by omega, show decide ((1024 : Int) ≤ 0) = false by decide,
               show ebml_checked_ebml_has_magic_p_typed witnessMkvMinBuf 0 21 = true by decide,
               show decide ((0 + 4 : Int) ≥ 21) = false by decide,
               show ebml_checked_read_size_packed_typed witnessMkvMinBuf (0 + 4) 21 8 = 177 by decide,
               show ¬ ((177 : Int) < -100) by omega, show ¬ ((177 : Int) < 0) by omega,
               show (0 + 4 + aFxAndInt 177 15 : Int) = 5 by decide,
               show ebml_checked_div_pos_typed 177 16 = 11 by decide,
               show ¬ ((11 : Int) > 21 - 5) by omega,
               show (5 + 11 : Int) = 16 from rfl, hhdr,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 2 1 1 8 16 0 0 0 2) 0 = 0 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 2 1 1 8 16 0 0 0 2) 1 = 2 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 2 1 1 8 16 0 0 0 2) 4 = 8 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 2 1 1 8 16 0 0 0 2) 9 = 2 by decide,
               show ebml_checked_flag_set_p_typed 22 1 = false by decide,
               show ebml_checked_ebml_read_vint_id_at_typed witnessMkvMinBuf 16 21 = 3265004348 by decide,
               show ebml_checked_div_pos_typed 3265004348 8 = 408125543 by decide,
               show (16 + aFxAndInt 3265004348 7 : Int) = 20 by decide,
               show ebml_checked_read_size_packed_typed witnessMkvMinBuf 20 21 8 = 1 by decide,
               show (20 + aFxAndInt 1 15 : Int) = 21 by decide,
               show ebml_checked_div_pos_typed 1 16 = 0 by decide,
               show ¬ ((0 : Int) < 0) by omega, show ¬ ((16 : Int) ≥ 21) by omega,
               show ¬ ((3265004348 : Int) < 0) by omega, show ¬ ((2 : Int) ≥ 64) by omega,
               show ¬ ((1 : Int) = -4) by omega, show ¬ ((1 : Int) < -100) by omega,
               show decide ((1 : Int) < -100) = false by decide,
               show decide ((0 : Int) > 21 - 21) = false by decide,
               show ¬ ((21 + 0 : Int) < 21) by omega,
               Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and,
               Bool.true_and, Bool.and_true, Bool.false_eq_true, decide_true, ↓reduceDIte]
    rw [decide_eq_true_eq]
    exact (((ebml_segment_scanner_universal witnessMkvMinBuf _ 0 0 0 0 21 21 (21 + 0) 21 22 8 64 4 8 1024 0 ((21 + 0) - 21) false (by omega) (by decide)).2.2.2.1 (by omega)).2.2 (Or.inl (by decide)) (Or.inr (by omega))).1

/-- 26. Concrete end-to-end SimpleBlock lacing modes witness (`lace = 0, 1, 2, 3`):
    exercises no-lacing (`0`), Xiph lacing (`1`, valid & overflow `-8`), fixed-size lacing (`2`,
    divisible & non-divisible `-8`), and EBML signed-delta lacing (`3`, valid & negative frame `-8`). -/
theorem witness_ebml_lacing_modes_and_blockgroup :
    ebml_checked_validate_simpleblock_body_typed [129, 0, 0, 128, 1, 2] 0 6 1024 = 0 ∧
    ebml_checked_validate_simpleblock_body_typed [129, 0, 0, 2, 1, 2, 10, 11, 12, 13] 0 10 1024 = 0 ∧
    ebml_checked_validate_simpleblock_body_typed [129, 0, 0, 2, 1, 99, 10, 11] 0 8 1024 = -8 ∧
    ebml_checked_validate_simpleblock_body_typed [129, 0, 0, 4, 1, 10, 11, 12, 13] 0 9 1024 = 0 ∧
    ebml_checked_validate_simpleblock_body_typed [129, 0, 0, 4, 1, 10, 11, 12] 0 8 1024 = -8 ∧
    ebml_checked_validate_simpleblock_body_typed [129, 0, 0, 6, 2, 130, 190, 1, 2, 3] 0 10 1024 = 0 ∧
    ebml_checked_validate_simpleblock_body_typed [129, 0, 0, 6, 2, 129, 128, 1, 2, 3] 0 10 1024 = -8 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · unfold ebml_checked_validate_simpleblock_body_typed
    simp only [show ((decide ((10 - 0 : Int) < 4)) || (decide ((10 - 0 : Int) > 1024))) = false by decide,
               show ebml_checked_ebml_read_vint_size_at_typed [129, 0, 0, 2, 1, 2, 10, 11, 12, 13] 0 10 8 = 1 by decide,
               show ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed [129, 0, 0, 2, 1, 2, 10, 11, 12, 13] 0) = 1 by decide,
               show aFxAndInt (aFxShrInt (ebml_checked_get_u8_typed [129, 0, 0, 2, 1, 2, 10, 11, 12, 13] (0 + 1 + 2)) 1) 3 = 1 by decide,
               show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((0 + 1 + 3 : Int) > 10) by omega,
               show ¬ ((0 + 1 + 3 : Int) ≥ 10) by omega, Int.reduceEq, Bool.false_eq_true, ↓reduceDIte]
    rw [ebml_checked_scan_xiph_lacing_typed]
    simp only [show ebml_checked_get_u8_typed [129, 0, 0, 2, 1, 2, 10, 11, 12, 13] (0 + 1 + 3) = 1 by decide,
               show ebml_checked_get_u8_typed [129, 0, 0, 2, 1, 2, 10, 11, 12, 13] (0 + 1 + 3 + 1) = 2 by decide,
               show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((10 - (0 + 1 + 3 + 1) : Int) ≤ 0) by omega,
               show ¬ ((0 + 1 + 3 + 1 : Int) ≥ 10) by omega,
               show ¬ ((2 : Int) > (10 - (0 + 1 + 3 + 1 + 1)) - 0) by omega,
               Int.reduceEq, ↓reduceDIte]
    rw [ebml_checked_scan_xiph_lacing_typed]; decide
  · unfold ebml_checked_validate_simpleblock_body_typed
    simp only [show ((decide ((8 - 0 : Int) < 4)) || (decide ((8 - 0 : Int) > 1024))) = false by decide,
               show ebml_checked_ebml_read_vint_size_at_typed [129, 0, 0, 2, 1, 99, 10, 11] 0 8 8 = 1 by decide,
               show ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed [129, 0, 0, 2, 1, 99, 10, 11] 0) = 1 by decide,
               show aFxAndInt (aFxShrInt (ebml_checked_get_u8_typed [129, 0, 0, 2, 1, 99, 10, 11] (0 + 1 + 2)) 1) 3 = 1 by decide,
               show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((0 + 1 + 3 : Int) > 8) by omega,
               show ¬ ((0 + 1 + 3 : Int) ≥ 8) by omega, Int.reduceEq, Bool.false_eq_true, ↓reduceDIte]
    rw [ebml_checked_scan_xiph_lacing_typed]; decide
  · unfold ebml_checked_validate_simpleblock_body_typed
    simp only [show ((decide ((10 - 0 : Int) < 4)) || (decide ((10 - 0 : Int) > 1024))) = false by decide,
               show ebml_checked_ebml_read_vint_size_at_typed [129, 0, 0, 6, 2, 130, 190, 1, 2, 3] 0 10 8 = 1 by decide,
               show ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed [129, 0, 0, 6, 2, 130, 190, 1, 2, 3] 0) = 1 by decide,
               show aFxAndInt (aFxShrInt (ebml_checked_get_u8_typed [129, 0, 0, 6, 2, 130, 190, 1, 2, 3] (0 + 1 + 2)) 1) 3 = 3 by decide,
               show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((0 + 1 + 3 : Int) > 10) by omega,
               show ¬ ((0 + 1 + 3 : Int) ≥ 10) by omega, Int.reduceEq, Bool.false_eq_true, ↓reduceDIte]
    rw [ebml_checked_scan_ebml_lacing_typed]
    simp only [show ebml_checked_get_u8_typed [129, 0, 0, 6, 2, 130, 190, 1, 2, 3] (0 + 1 + 3) = 2 by decide,
               show ebml_checked_ebml_lacing_step_typed [129, 0, 0, 6, 2, 130, 190, 1, 2, 3] (0 + 1 + 3 + 1) 10 0 true = 33 by decide,
               show ebml_checked_div_pos_typed 33 16 = 2 by decide,
               show ((0 + 1 + 3 + 1) + aFxAndInt 33 15 : Int) = 6 by decide,
               show ¬ ((2 : Int) ≤ 0) by omega, show ¬ ((10 - (0 + 1 + 3 + 1) : Int) ≤ 0) by omega,
               show ¬ ((0 + 1 + 3 + 1 : Int) ≥ 10) by omega, show ¬ ((33 : Int) < 0) by omega,
               show ¬ ((2 : Int) > (10 - 6) - 0) by omega, ↓reduceDIte]
    rw [ebml_checked_scan_ebml_lacing_typed]
    simp only [show ebml_checked_ebml_lacing_step_typed [129, 0, 0, 6, 2, 130, 190, 1, 2, 3] 6 10 2 false = 17 by decide,
               show ebml_checked_div_pos_typed 17 16 = 1 by decide,
               show (6 + aFxAndInt 17 15 : Int) = 7 by decide,
               show ¬ ((2 - 1 : Int) ≤ 0) by omega, show ¬ ((10 - (0 + 1 + 3 + 1) - 1 : Int) ≤ 0) by omega,
               show ¬ ((6 : Int) ≥ 10) by omega, show ¬ ((17 : Int) < 0) by omega,
               show ¬ ((1 : Int) > (10 - 7) - (0 + 2)) by omega, ↓reduceDIte]
    rw [ebml_checked_scan_ebml_lacing_typed]; decide
  · unfold ebml_checked_validate_simpleblock_body_typed
    simp only [show ((decide ((10 - 0 : Int) < 4)) || (decide ((10 - 0 : Int) > 1024))) = false by decide,
               show ebml_checked_ebml_read_vint_size_at_typed [129, 0, 0, 6, 2, 129, 128, 1, 2, 3] 0 10 8 = 1 by decide,
               show ebml_checked_ebml_vint_width_typed (ebml_checked_get_u8_typed [129, 0, 0, 6, 2, 129, 128, 1, 2, 3] 0) = 1 by decide,
               show aFxAndInt (aFxShrInt (ebml_checked_get_u8_typed [129, 0, 0, 6, 2, 129, 128, 1, 2, 3] (0 + 1 + 2)) 1) 3 = 3 by decide,
               show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((0 + 1 + 3 : Int) > 10) by omega,
               show ¬ ((0 + 1 + 3 : Int) ≥ 10) by omega, Int.reduceEq, Bool.false_eq_true, ↓reduceDIte]
    rw [ebml_checked_scan_ebml_lacing_typed]
    simp only [show ebml_checked_get_u8_typed [129, 0, 0, 6, 2, 129, 128, 1, 2, 3] (0 + 1 + 3) = 2 by decide,
               show ebml_checked_ebml_lacing_step_typed [129, 0, 0, 6, 2, 129, 128, 1, 2, 3] (0 + 1 + 3 + 1) 10 0 true = 17 by decide,
               show ebml_checked_div_pos_typed 17 16 = 1 by decide,
               show ((0 + 1 + 3 + 1) + aFxAndInt 17 15 : Int) = 6 by decide,
               show ¬ ((2 : Int) ≤ 0) by omega, show ¬ ((10 - (0 + 1 + 3 + 1) : Int) ≤ 0) by omega,
               show ¬ ((0 + 1 + 3 + 1 : Int) ≥ 10) by omega, show ¬ ((17 : Int) < 0) by omega,
               show ¬ ((1 : Int) > (10 - 6) - 0) by omega, ↓reduceDIte]
    rw [ebml_checked_scan_ebml_lacing_typed]; decide

/-- 27. Concrete anti-CVE rejection witness covering ALL 12 error codes (`-1` through `-12`):
    - `-1` invalid flags (`flags = 32`)
    - `-2` missing EBML header magic (`0x00 0x00 0x00 0x00 0x00`)
    - `-3` malformed VINT Element ID (leading `0x00` & non-canonical 2-byte `0x40 0x01`)
    - `-4` malformed / OOB Size VINT (leading `0x00`)
    - `-5` forbidden unknown-size EBML Header (`0x1A 0x45 0xDF 0xA3 0xFF`)
    - `-6` invalid EBML Header body (empty header missing `DocType`: `0x1A 0x45 0xDF 0xA3 0x80`)
    - `-7` missing Segment after valid EBML Header (valid header + EOF)
    - `-8` WebM DocType policy violation (`flags = 1` on Matroska stream)
    - `-9` element cap exceeded (`max-elements = 1` on valid WebM stream)
    - `-10` trailing byte after bounded Segment under `FLAG-FORBID-TRAILING` (`flags = 16`)
    - `-11` malformed Cluster child framing (`Timestamp` > 8 bytes in `scan-cluster-loop`)
    - `-12` encoder destination buffer too small (`dst_len = 10` < 94). -/
theorem witness_ebml_anti_cve_error_codes :
    ebml_checked_ebml_validate_typed [26, 69, 223, 163, 128] 0 5 32 64 4 8 1024 = -1 ∧
    ebml_checked_ebml_validate_typed [0, 0, 0, 0, 0] 0 5 0 64 4 8 1024 = -2 ∧
    ebml_checked_ebml_read_vint_id_at_typed [0] 0 1 = -3 ∧
    ebml_checked_ebml_read_vint_id_at_typed [64, 1] 0 2 = -3 ∧
    ebml_checked_ebml_read_vint_size_at_typed [0] 0 1 8 = -4 ∧
    ebml_checked_ebml_validate_typed [26, 69, 223, 163, 255] 0 5 0 64 4 8 1024 = -5 ∧
    ebml_checked_ebml_validate_typed [26, 69, 223, 163, 128] 0 5 0 64 4 8 1024 = -6 ∧
    ebml_checked_ebml_validate_typed witnessWebmHdrOnlyBuf 0 12 0 64 4 8 1024 = -7 ∧
    ebml_checked_ebml_validate_typed witnessMkvHdrOnlyBuf 0 16 1 64 4 8 1024 = -8 ∧
    ebml_checked_ebml_validate_typed witnessWebmHdrOnlyBuf 0 12 0 1 4 8 1024 = -9 ∧
    ebml_checked_ebml_validate_typed witnessWebmTrailBuf 0 18 16 64 4 8 1024 = -10 ∧
    ebml_checked_ebml_meta_rc_typed
      (ebml_checked_scan_cluster_loop_typed [231, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 11 8 64 8 1024 false
        ebml_checked_ebml_meta_new_typed 11 (by omega)) = -11 ∧
    ebml_checked_ebml_encode_webm_single_block_check_typed 10 0 1 1 3 0 3 = -12 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · -- -6 empty EBML Header missing DocType
    unfold ebml_checked_ebml_validate_typed ebml_checked_ebml_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped ebml_checked_ebml_meta_new_typed < 10) by decide,
               show ebml_checked_check_bounds_typed (aU8VecLenTyped [26, 69, 223, 163, 128]) 0 5 = true by decide,
               show ebml_checked_ebml_flags_valid_p_typed 0 = true by decide,
               show ¬ ((64 : Int) ≤ 0) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
               show ¬ ((8 : Int) ≤ 0) by omega, show decide ((1024 : Int) ≤ 0) = false by decide,
               show ebml_checked_ebml_has_magic_p_typed [26, 69, 223, 163, 128] 0 5 = true by decide,
               show decide ((0 + 4 : Int) ≥ 5) = false by decide,
               show ebml_checked_read_size_packed_typed [26, 69, 223, 163, 128] (0 + 4) 5 8 = 1 by decide,
               show ¬ ((1 : Int) < -100) by omega, show ¬ ((1 : Int) < 0) by omega,
               show (0 + 4 + aFxAndInt 1 15 : Int) = 5 by decide,
               show ebml_checked_div_pos_typed 1 16 = 0 by decide,
               show ¬ ((0 : Int) > 5 - 5) by omega,
               Bool.not_true, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]
    have hfail := ((ebml_scan_header_loop_universal [26, 69, 223, 163, 128] ebml_checked_ebml_meta_new_typed
      5 (5 + 0) 64 8 0 0 1 1 1 8 1 0 (by omega) (by decide)).1 (by omega)).1 (Or.inl (by decide))
    have hlt : ebml_checked_get_i64_typed
        (ebml_checked_scan_ebml_header_loop_typed [26, 69, 223, 163, 128] 5 (5 + 0) 64 8 0 0 1 1 1 8 1
          ebml_checked_ebml_meta_new_typed 0 (by omega)) 0 < 0 := by
      rw [ebml_checked_scan_ebml_header_loop_typed]; decide
    simp only [hlt, ↓reduceDIte]; exact hfail
  · -- -7 missing Segment after valid EBML Header
    have hdt : ebml_checked_classify_doctype_typed witnessWebmHdrOnlyBuf 8 4 = 1 :=
      (ebml_doctype_and_ascii_printable_universal witnessWebmHdrOnlyBuf 8 4).2.2.2.1
        rfl (by decide) (by decide) (by decide) (by decide)
    have hhdr := header_webm_step witnessWebmHdrOnlyBuf (by decide) (by decide) hdt
    unfold ebml_checked_ebml_validate_typed ebml_checked_ebml_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped ebml_checked_ebml_meta_new_typed < 10) by decide,
               show ebml_checked_check_bounds_typed (aU8VecLenTyped witnessWebmHdrOnlyBuf) 0 12 = true by decide,
               show ebml_checked_ebml_flags_valid_p_typed 0 = true by decide,
               show ¬ ((64 : Int) ≤ 0) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
               show ¬ ((8 : Int) ≤ 0) by omega, show decide ((1024 : Int) ≤ 0) = false by decide,
               show ebml_checked_ebml_has_magic_p_typed witnessWebmHdrOnlyBuf 0 12 = true by decide,
               show decide ((0 + 4 : Int) ≥ 12) = false by decide,
               show ebml_checked_read_size_packed_typed witnessWebmHdrOnlyBuf (0 + 4) 12 8 = 113 by decide,
               show ¬ ((113 : Int) < -100) by omega, show ¬ ((113 : Int) < 0) by omega,
               show (0 + 4 + aFxAndInt 113 15 : Int) = 5 by decide,
               show ebml_checked_div_pos_typed 113 16 = 7 by decide,
               show ¬ ((7 : Int) > 12 - 5) by omega,
               show (5 + 7 : Int) = 12 from rfl, hhdr,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 0 = 0 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 1 = 1 by decide,
               show ¬ ((0 : Int) < 0) by omega, show (12 : Int) ≥ 12 by omega,
               Bool.not_true, Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and,
               Bool.false_eq_true, decide_true, ↓reduceDIte]
    exact meta_fail_rc _ (-7) (by decide)
  · -- -8 WebM DocType policy violation (`flags = 1` on Matroska)
    have hdt : ebml_checked_classify_doctype_typed witnessMkvHdrOnlyBuf 8 8 = 2 :=
      (ebml_doctype_and_ascii_printable_universal witnessMkvHdrOnlyBuf 8 8).2.2.2.2 rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hhdr := header_mkv_step witnessMkvHdrOnlyBuf (by decide) (by decide) hdt
    unfold ebml_checked_ebml_validate_typed ebml_checked_ebml_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped ebml_checked_ebml_meta_new_typed < 10) by decide,
               show ebml_checked_check_bounds_typed (aU8VecLenTyped witnessMkvHdrOnlyBuf) 0 16 = true by decide,
               show ebml_checked_ebml_flags_valid_p_typed 1 = true by decide,
               show ¬ ((64 : Int) ≤ 0) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
               show ¬ ((8 : Int) ≤ 0) by omega, show decide ((1024 : Int) ≤ 0) = false by decide,
               show ebml_checked_ebml_has_magic_p_typed witnessMkvHdrOnlyBuf 0 16 = true by decide,
               show decide ((0 + 4 : Int) ≥ 16) = false by decide,
               show ebml_checked_read_size_packed_typed witnessMkvHdrOnlyBuf (0 + 4) 16 8 = 177 by decide,
               show ¬ ((177 : Int) < -100) by omega, show ¬ ((177 : Int) < 0) by omega,
               show (0 + 4 + aFxAndInt 177 15 : Int) = 5 by decide,
               show ebml_checked_div_pos_typed 177 16 = 11 by decide,
               show ¬ ((11 : Int) > 16 - 5) by omega,
               show (5 + 11 : Int) = 16 from rfl, hhdr,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 2 1 1 8 16 0 0 0 2) 0 = 0 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 2 1 1 8 16 0 0 0 2) 1 = 2 by decide,
               show ebml_checked_flag_set_p_typed 1 1 = true by decide,
               show ¬ ((0 : Int) < 0) by omega, Int.reduceEq,
               Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, Bool.true_and,
               Bool.false_eq_true, decide_false, ↓reduceDIte]
    exact meta_fail_rc _ (-8) (by decide)
  · -- -9 max-elements exceeded (`max-elements = 1`)
    unfold ebml_checked_ebml_validate_typed ebml_checked_ebml_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped ebml_checked_ebml_meta_new_typed < 10) by decide,
               show ebml_checked_check_bounds_typed (aU8VecLenTyped witnessWebmHdrOnlyBuf) 0 12 = true by decide,
               show ebml_checked_ebml_flags_valid_p_typed 0 = true by decide,
               show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
               show ¬ ((8 : Int) ≤ 0) by omega, show decide ((1024 : Int) ≤ 0) = false by decide,
               show ebml_checked_ebml_has_magic_p_typed witnessWebmHdrOnlyBuf 0 12 = true by decide,
               show decide ((0 + 4 : Int) ≥ 12) = false by decide,
               show ebml_checked_read_size_packed_typed witnessWebmHdrOnlyBuf (0 + 4) 12 8 = 113 by decide,
               show ¬ ((113 : Int) < -100) by omega, show ¬ ((113 : Int) < 0) by omega,
               show (0 + 4 + aFxAndInt 113 15 : Int) = 5 by decide,
               show ebml_checked_div_pos_typed 113 16 = 7 by decide,
               show ¬ ((7 : Int) > 12 - 5) by omega,
               Bool.not_true, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]
    have hfail := (ebml_scan_header_loop_universal witnessWebmHdrOnlyBuf ebml_checked_ebml_meta_new_typed
      5 (5 + 7) 1 8 0 0 1 1 1 8 1 7 (by omega) (by decide)).2.2 (by omega) (by omega) (Or.inr (by omega))
    have hlt : ebml_checked_get_i64_typed
        (ebml_checked_scan_ebml_header_loop_typed witnessWebmHdrOnlyBuf 5 (5 + 7) 1 8 0 0 1 1 1 8 1
          ebml_checked_ebml_meta_new_typed 7 (by omega)) 0 < 0 := by
      rw [ebml_checked_scan_ebml_header_loop_typed]; decide
    simp only [hlt, ↓reduceDIte]; exact hfail
  · -- -10 trailing byte under FLAG-FORBID-TRAILING (`flags = 16`)
    have hdt : ebml_checked_classify_doctype_typed witnessWebmTrailBuf 8 4 = 1 :=
      (ebml_doctype_and_ascii_printable_universal witnessWebmTrailBuf 8 4).2.2.2.1
        rfl (by decide) (by decide) (by decide) (by decide)
    have hhdr := header_webm_step witnessWebmTrailBuf (by decide) (by decide) hdt
    unfold ebml_checked_ebml_validate_typed ebml_checked_ebml_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped ebml_checked_ebml_meta_new_typed < 10) by decide,
               show ebml_checked_check_bounds_typed (aU8VecLenTyped witnessWebmTrailBuf) 0 18 = true by decide,
               show ebml_checked_ebml_flags_valid_p_typed 16 = true by decide,
               show ¬ ((64 : Int) ≤ 0) by omega, show ¬ ((4 : Int) ≤ 0) by omega,
               show ¬ ((8 : Int) ≤ 0) by omega, show decide ((1024 : Int) ≤ 0) = false by decide,
               show ebml_checked_ebml_has_magic_p_typed witnessWebmTrailBuf 0 18 = true by decide,
               show decide ((0 + 4 : Int) ≥ 18) = false by decide,
               show ebml_checked_read_size_packed_typed witnessWebmTrailBuf (0 + 4) 18 8 = 113 by decide,
               show ¬ ((113 : Int) < -100) by omega, show ¬ ((113 : Int) < 0) by omega,
               show (0 + 4 + aFxAndInt 113 15 : Int) = 5 by decide,
               show ebml_checked_div_pos_typed 113 16 = 7 by decide,
               show ¬ ((7 : Int) > 18 - 5) by omega,
               show (5 + 7 : Int) = 12 from rfl, hhdr,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 0 = 0 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 1 = 1 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 4 = 8 by decide,
               show ebml_checked_get_i64_typed (ebml_checked_meta_write_typed ebml_checked_ebml_meta_new_typed 0 1 1 1 8 12 0 0 0 2) 9 = 2 by decide,
               show ebml_checked_ebml_read_vint_id_at_typed witnessWebmTrailBuf 12 18 = 3265004348 by decide,
               show ebml_checked_div_pos_typed 3265004348 8 = 408125543 by decide,
               show (12 + aFxAndInt 3265004348 7 : Int) = 16 by decide,
               show ebml_checked_read_size_packed_typed witnessWebmTrailBuf 16 18 8 = 1 by decide,
               show (16 + aFxAndInt 1 15 : Int) = 17 by decide,
               show ebml_checked_div_pos_typed 1 16 = 0 by decide,
               show ¬ ((0 : Int) < 0) by omega, show ¬ ((12 : Int) ≥ 18) by omega,
               show ¬ ((3265004348 : Int) < 0) by omega, show ¬ ((2 : Int) ≥ 64) by omega,
               show ¬ ((1 : Int) = -4) by omega, show ¬ ((1 : Int) < -100) by omega,
               show decide ((1 : Int) < -100) = false by decide,
               show decide ((0 : Int) > 18 - 17) = false by decide,
               show ¬ ((17 + 0 : Int) < 17) by omega,
               Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, Bool.and_false, Bool.false_and,
               Bool.true_and, Bool.and_true, Bool.false_eq_true, decide_true, ↓reduceDIte]
    exact (((ebml_segment_scanner_universal witnessWebmTrailBuf _ 0 0 0 0 17 17 (17 + 0) 18 16 8 64 4 8 1024 0 ((17 + 0) - 17) false (by omega) (by decide)).2.2.2.1 (by omega)).2.1 (Or.inl (by decide)) (by decide) (by omega))
  · -- -11 malformed Cluster child framing (`Timestamp` > 8 bytes)
    rw [ebml_checked_scan_cluster_loop_typed]; decide

end EbmlCheckedProof

#print axioms EbmlCheckedProof.ebml_bounds_span_and_arith_universal
#print axioms EbmlCheckedProof.ebml_flags_and_meta_hygiene_universal
#print axioms EbmlCheckedProof.ebml_vint_tables_and_width_universal
#print axioms EbmlCheckedProof.ebml_read_be_and_uint_universal
#print axioms EbmlCheckedProof.ebml_has_magic_iff_universal
#print axioms EbmlCheckedProof.ebml_read_vint_id_at_universal
#print axioms EbmlCheckedProof.ebml_read_vint_size_at_universal
#print axioms EbmlCheckedProof.ebml_doctype_and_ascii_printable_universal
#print axioms EbmlCheckedProof.ebml_header_child_predicates_universal
#print axioms EbmlCheckedProof.ebml_scan_header_loop_universal
#print axioms EbmlCheckedProof.ebml_xiph_lacing_universal
#print axioms EbmlCheckedProof.ebml_ebml_lacing_universal
#print axioms EbmlCheckedProof.ebml_validate_simpleblock_body_universal
#print axioms EbmlCheckedProof.ebml_info_scanner_universal
#print axioms EbmlCheckedProof.ebml_track_entry_scanner_universal
#print axioms EbmlCheckedProof.ebml_tracks_scanner_universal
#print axioms EbmlCheckedProof.ebml_blockgroup_scanner_universal
#print axioms EbmlCheckedProof.ebml_cluster_scanner_universal
#print axioms EbmlCheckedProof.ebml_segment_scanner_universal
#print axioms EbmlCheckedProof.ebml_validate_into_guards_and_policy_universal
#print axioms EbmlCheckedProof.ebml_vint_size_len_and_write_vint_universal
#print axioms EbmlCheckedProof.ebml_encode_webm_single_block_size_check_and_untouched_universal
#print axioms EbmlCheckedProof.ebml_encode_webm_single_block_payload_and_canary_universal
#print axioms EbmlCheckedProof.ebml_err_msg_and_wrappers_universal
#print axioms EbmlCheckedProof.witness_ebml_encode_roundtrip_webm_and_matroska
#print axioms EbmlCheckedProof.witness_ebml_lacing_modes_and_blockgroup
#print axioms EbmlCheckedProof.witness_ebml_anti_cve_error_codes
