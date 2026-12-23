-- @alien-proof: extracted
/-
  PdfCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/pdf_checked.aln`
  (ISO 32000 PDF 1.0-2.0 Anti-CVE Checked Validator and Canonical Minimal PDF 1.4
  Checked Encoder), extracted mechanically into `PdfCheckedExtracted.lean` (92/92 typed roots).
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import PdfCheckedExtracted

namespace PdfCheckedProof
open AlienPrelude PdfCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Private Vector & Metadata Helpers (Pure Typed Extraction) -/

private theorem i64Len_nonneg (xs : List Int) : 0 ≤ aI64VecLenTyped xs := by
  unfold aI64VecLenTyped; exact Int.natCast_nonneg xs.length

private theorem u8Len_nonneg (xs : List Int) : 0 ≤ aU8VecLenTyped xs := by
  unfold aU8VecLenTyped; exact Int.natCast_nonneg xs.length

private theorem i64Len_set (xs : List Int) (i v : Int) :
    aI64VecLenTyped (aI64VecSetTyped xs i v) = aI64VecLenTyped xs := by
  unfold aI64VecLenTyped aI64VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem i64Len_make (n v : Int) (hn : 0 ≤ n) :
    aI64VecLenTyped (aI64VecMakeTyped n v) = n := by
  unfold aI64VecLenTyped aI64VecMakeTyped
  simp only [show ¬ (n < 0) by omega, ↓reduceIte, List.length_replicate, Int.ofNat_eq_natCast]; omega

private theorem i64Ref_make (n v i : Int) (hn : 0 ≤ n) (hi0 : 0 ≤ i) (hi1 : i < n) :
    aI64VecRefTyped (aI64VecMakeTyped n v) i = v := by
  unfold aI64VecRefTyped aI64VecMakeTyped
  have hlt : i.toNat < n.toNat := by omega
  simp only [show ¬ (n < 0) by omega, show ¬ (i < 0) by omega, ↓reduceIte,
             List.getElem?_replicate, hlt, ↓reduceIte, Option.getD_some]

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
    aI64VecLenTyped (pdf_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold pdf_checked_put_i64_typed; split
  · exact i64Len_set mt i v
  · rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (pdf_checked_put_i64_typed mt i v) i = v := by
  unfold pdf_checked_put_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (pdf_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold pdf_checked_put_i64_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64Ref_set_ne mt i j v (by omega) hj hne
  · rfl

private theorem get_i64_in_bounds (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    pdf_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold pdf_checked_get_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem meta_rc_in_bounds (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    pdf_checked_pdf_meta_rc_typed mt = aI64VecRefTyped mt 0 := by
  unfold pdf_checked_pdf_meta_rc_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  exact get_i64_in_bounds mt 0 (by omega) (by omega)

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (pdf_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold pdf_checked_meta_write_typed; split
  · rfl
  · repeat rw [put_i64_len]

private theorem meta_write_ref (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int) (hi0 : 0 ≤ i) (hi1 : i < 10) :
    aI64VecRefTyped (pdf_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else s9 := by
  unfold pdf_checked_meta_write_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  have hcases : i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]
    rfl

private theorem meta_write_rc (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    pdf_checked_pdf_meta_rc_typed (pdf_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  rw [meta_rc_in_bounds _ (by rw [meta_write_len]; exact hm)]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 0 (by omega) (by omega)

private theorem clear_short_meta_loop_props (n : Nat) :
    ∀ (mt : List Int) (hrem : (n : Int) ≤ aI64VecLenTyped mt),
      aI64VecLenTyped (pdf_checked_clear_short_meta_loop_typed mt (n : Int) (by omega)) =
        aI64VecLenTyped mt ∧
      (∀ i : Int, 0 ≤ i → i < (n : Int) →
        aI64VecRefTyped (pdf_checked_clear_short_meta_loop_typed mt (n : Int) (by omega)) i = -1) ∧
      (∀ j : Int, (n : Int) ≤ j → j < aI64VecLenTyped mt →
        aI64VecRefTyped (pdf_checked_clear_short_meta_loop_typed mt (n : Int) (by omega)) j =
          aI64VecRefTyped mt j) := by
  induction n with
  | zero =>
    intro mt _
    unfold pdf_checked_clear_short_meta_loop_typed
    simp only [show ((0 : Nat) : Int) ≤ 0 by omega, ↓reduceDIte]
    exact ⟨trivial, fun i hi0 hi1 => by omega, fun _ _ _ => trivial⟩
  | succ k ih =>
    intro mt hrem
    unfold pdf_checked_clear_short_meta_loop_typed
    simp only [show ¬ (((k + 1 : Nat) : Int) ≤ 0) by omega, ↓reduceDIte,
               show (((k + 1 : Nat) : Int) - 1) = (k : Int) by omega]
    have hlen1 : aI64VecLenTyped (pdf_checked_put_i64_typed mt (k : Int) (-1)) = aI64VecLenTyped mt :=
      put_i64_len mt (k : Int) (-1)
    have hrec := ih (pdf_checked_put_i64_typed mt (k : Int) (-1)) (by rw [hlen1]; omega)
    refine ⟨by rw [hrec.1, hlen1], ?_, ?_⟩
    · intro i hi0 hi1
      by_cases hik : i < (k : Int)
      · exact hrec.2.1 i hi0 hik
      · have heq : i = (k : Int) := by omega
        subst heq
        rw [hrec.2.2 (k : Int) (by omega) (by rw [hlen1]; omega)]
        exact put_i64_ref_same mt (k : Int) (-1) (by omega) (by omega)
    · intro j hj0 hj1
      rw [hrec.2.2 j (by omega) (by rw [hlen1]; omega)]
      exact put_i64_ref_ne mt (k : Int) j (-1) (by omega) (by omega)

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem put_u8_len (dst : List Int) (wp b : Int) :
    aU8VecLenTyped (pdf_checked_put_u8_typed dst wp b) = aU8VecLenTyped dst := by
  unfold pdf_checked_put_u8_typed; split
  · exact u8Len_set dst wp b
  · rfl

private theorem put_b8_len (dst : List Int) (wp b0 b1 b2 b3 b4 b5 b6 b7 : Int) :
    aU8VecLenTyped (pdf_checked_put_b8_typed dst wp b0 b1 b2 b3 b4 b5 b6 b7) =
      aU8VecLenTyped dst := by
  unfold pdf_checked_put_b8_typed; repeat rw [put_u8_len]

private theorem u8Ref_set_ne (xs : List Int) (i j v : Int) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (hne : j ≠ i) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) j = aU8VecRefTyped xs j := by
  unfold aU8VecRefTyped aU8VecSetTyped
  simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
             List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]

private theorem put_u8_ref_ne (dst : List Int) (wp j b : Int) (hj : 0 ≤ j) (hne : j ≠ wp) :
    aU8VecRefTyped (pdf_checked_put_u8_typed dst wp b) j = aU8VecRefTyped dst j := by
  unfold pdf_checked_put_u8_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact u8Ref_set_ne dst wp j b (by omega) hj hne
  · rfl

private theorem put_b8_ref_outside (dst : List Int) (wp j b0 b1 b2 b3 b4 b5 b6 b7 : Int)
    (hj : 0 ≤ j) (hout : j < wp ∨ wp + 8 ≤ j) :
    aU8VecRefTyped (pdf_checked_put_b8_typed dst wp b0 b1 b2 b3 b4 b5 b6 b7) j =
      aU8VecRefTyped dst j := by
  unfold pdf_checked_put_b8_typed
  repeat (rw [put_u8_ref_ne _ _ _ _ hj (by omega)])

/-! ## Section 2: Universal Theorems (19 Public Universal Theorems) -/

/-- Theorem 1: Exact `pdf-flags-valid?`, `check-bounds`, and `flag-set?` characterization over all flags 0..15. -/
theorem pdf_flags_valid_and_flag_bits_universal (flags n pos e bit : Int) :
    (pdf_checked_pdf_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 15) ∧
    (pdf_checked_check_bounds_typed n pos e = true ↔ 0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ e ∧ e ≤ n) ∧
    (bit ≠ 1 → bit ≠ 2 → bit ≠ 4 → bit ≠ 8 → pdf_checked_flag_set_p_typed flags bit = false) ∧
    (pdf_checked_flag_set_p_typed flags 1 = decide (Int.fmod flags 2 = 1)) ∧
    (pdf_checked_flag_set_p_typed flags 2 = decide (Int.fmod (Int.fdiv flags 2) 2 = 1)) ∧
    (pdf_checked_flag_set_p_typed flags 4 = decide (Int.fmod (Int.fdiv flags 4) 2 = 1)) ∧
    (pdf_checked_flag_set_p_typed flags 8 = decide (Int.fmod (Int.fdiv flags 8) 2 = 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pdf_checked_pdf_flags_valid_p_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · unfold pdf_checked_check_bounds_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · intro h1 h2 h4 h8
    unfold pdf_checked_flag_set_p_typed
    simp only [h1, h2, h4, h8, ↓reduceDIte]
  · unfold pdf_checked_flag_set_p_typed; rfl
  · unfold pdf_checked_flag_set_p_typed
    simp only [show ¬ ((2 : Int) = 1) by omega, ↓reduceDIte]
  · unfold pdf_checked_flag_set_p_typed
    simp only [show ¬ ((4 : Int) = 1) by omega, show ¬ ((4 : Int) = 2) by omega, ↓reduceDIte]
  · unfold pdf_checked_flag_set_p_typed
    simp only [show ¬ ((8 : Int) = 1) by omega, show ¬ ((8 : Int) = 2) by omega,
               show ¬ ((8 : Int) = 4) by omega, ↓reduceDIte]

/-- Theorem 2: Exact `pdf-has-header?` iff (%PDF-1.0..1.7 / %PDF-2.0 + CR/LF) and no-preamble `find-header`. -/
theorem pdf_has_header_iff_universal (buf : List Int) (pos e : Int) :
    (pdf_checked_pdf_has_header_p_typed buf pos e = true ↔
      (0 ≤ aU8VecLenTyped buf ∧ 0 ≤ pos ∧ pos ≤ e ∧ e ≤ aU8VecLenTyped buf) ∧
      9 ≤ e - pos ∧
      pdf_checked_get_u8_typed buf pos = 37 ∧
      pdf_checked_get_u8_typed buf (pos + 1) = 80 ∧
      pdf_checked_get_u8_typed buf (pos + 2) = 68 ∧
      pdf_checked_get_u8_typed buf (pos + 3) = 70 ∧
      pdf_checked_get_u8_typed buf (pos + 4) = 45 ∧
      pdf_checked_get_u8_typed buf (pos + 6) = 46 ∧
      ((pdf_checked_get_u8_typed buf (pos + 5) = 49 ∧
        48 ≤ pdf_checked_get_u8_typed buf (pos + 7) ∧
        pdf_checked_get_u8_typed buf (pos + 7) ≤ 55) ∨
       (pdf_checked_get_u8_typed buf (pos + 5) = 50 ∧
        pdf_checked_get_u8_typed buf (pos + 7) = 48)) ∧
      (pdf_checked_get_u8_typed buf (pos + 8) = 10 ∨
       pdf_checked_get_u8_typed buf (pos + 8) = 13)) ∧
    (pdf_checked_find_header_typed buf pos e false =
      if pdf_checked_header_at_p_typed buf pos e then pos else -1) := by
  constructor
  · unfold pdf_checked_pdf_has_header_p_typed pdf_checked_check_bounds_typed
      pdf_checked_header_at_p_typed pdf_checked_match_pdf_hdr_p_typed pdf_checked_match_b5_p_typed
    constructor
    · intro h
      repeat (split at h <;> try contradiction)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
      split at h
      · rename_i hvis
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by assumption, by assumption,
                by assumption, by assumption, by assumption, by assumption, ?_, h⟩
        rcases hvis with ⟨⟨hm, hlo⟩, hhi⟩ | ⟨hm, hlo⟩
        · exact Or.inl ⟨hm, hlo, hhi⟩
        · exact Or.inr ⟨hm, hlo⟩
      · contradiction
    · rintro ⟨⟨hb0, hb1, hb2, hb3⟩, h9, h0, h1, h2, h3, h4, h6, hvis, heol⟩
      have hcb : ((((decide (aU8VecLenTyped buf ≥ 0)) && (decide (pos ≥ 0))) &&
        (decide (pos ≤ e))) && (decide (e ≤ aU8VecLenTyped buf))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hcb, show ¬ (e - pos < 9) by omega, show (5 : Int) ≤ e - pos by omega,
                 h0, h1, h2, h3, h4, h6, decide_true, ↓reduceDIte]
      have hvb : ((((decide (pdf_checked_get_u8_typed buf (pos + 5) = 49)) &&
          (decide (pdf_checked_get_u8_typed buf (pos + 7) ≥ 48))) &&
          (decide (pdf_checked_get_u8_typed buf (pos + 7) ≤ 55))) ||
          ((decide (pdf_checked_get_u8_typed buf (pos + 5) = 50)) &&
          (decide (pdf_checked_get_u8_typed buf (pos + 7) = 48)))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
      have heb : (decide (pdf_checked_get_u8_typed buf (pos + 8) = 10) ||
          decide (pdf_checked_get_u8_typed buf (pos + 8) = 13)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      simp only [hvb, heb, ↓reduceDIte]
  · unfold pdf_checked_find_header_typed; rfl

/-- Theorem 3: Universal `clear-short-meta` inductive clearing, `meta-fail` slot hygiene, and `pdf-meta-new`. -/
theorem pdf_clear_short_meta_and_meta_fail_universal (mt : List Int) (rc : Int) :
    (aI64VecLenTyped mt < 10 →
      aI64VecLenTyped (pdf_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt ∧
      (∀ i : Int, 0 ≤ i → i < aI64VecLenTyped mt →
        aI64VecRefTyped (pdf_checked_clear_short_meta_typed mt) i = -1) ∧
      pdf_checked_pdf_meta_rc_typed (pdf_checked_clear_short_meta_typed mt) = -1) ∧
    (10 ≤ aI64VecLenTyped mt →
      aI64VecLenTyped (pdf_checked_meta_fail_typed mt rc) = aI64VecLenTyped mt ∧
      aI64VecRefTyped (pdf_checked_meta_fail_typed mt rc) 0 = rc ∧
      (∀ i : Int, 1 ≤ i → i < 10 →
        aI64VecRefTyped (pdf_checked_meta_fail_typed mt rc) i = -1) ∧
      pdf_checked_pdf_meta_rc_typed (pdf_checked_meta_fail_typed mt rc) = rc) ∧
    (aI64VecLenTyped pdf_checked_pdf_meta_new_typed = 10 ∧
      (∀ i : Int, 0 ≤ i → i < 10 → aI64VecRefTyped pdf_checked_pdf_meta_new_typed i = -1) ∧
      pdf_checked_pdf_meta_rc_typed pdf_checked_pdf_meta_new_typed = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hnonneg : 0 ≤ aI64VecLenTyped mt := i64Len_nonneg mt
    unfold pdf_checked_clear_short_meta_typed
    by_cases h0 : aI64VecLenTyped mt ≤ 0
    · simp only [h0, ↓reduceDIte]
      refine ⟨trivial, fun i hi0 hi1 => by omega, ?_⟩
      unfold pdf_checked_pdf_meta_rc_typed
      simp only [show aI64VecLenTyped mt < 10 by omega, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]
      have hlen_eq : aI64VecLenTyped mt = ((aI64VecLenTyped mt).toNat : Int) := by omega
      have hprops := clear_short_meta_loop_props (aI64VecLenTyped mt).toNat mt (by omega)
      have hcast : pdf_checked_clear_short_meta_loop_typed mt (aI64VecLenTyped mt) (by omega) =
          pdf_checked_clear_short_meta_loop_typed mt ((aI64VecLenTyped mt).toNat : Int) (by omega) := by
        congr 1
      rw [hcast]
      refine ⟨hprops.1, fun i hi0 hi1 => hprops.2.1 i hi0 (by omega), ?_⟩
      unfold pdf_checked_pdf_meta_rc_typed
      simp only [hprops.1, hlt, ↓reduceDIte]
  · intro hge
    unfold pdf_checked_meta_fail_typed
    refine ⟨meta_write_len mt rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1),
            meta_write_ref mt hge rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0 (by omega) (by omega),
            fun i hi1 hi10 => ?_,
            meta_write_rc mt hge rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)⟩
    rw [meta_write_ref mt hge rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) i (by omega) (by omega)]
    have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · unfold pdf_checked_pdf_meta_new_typed
    refine ⟨i64Len_make 10 (-1) (by omega),
            fun i hi0 hi1 => i64Ref_make 10 (-1) i (by omega) hi0 hi1, ?_⟩
    rw [meta_rc_in_bounds _ (by rw [i64Len_make 10 (-1) (by omega)]; omega)]
    exact i64Ref_make 10 (-1) 0 (by omega) (by omega) (by omega)

/-- Theorem 4: Universal bad args/bounds/flags/caps/short-meta `-1` rejection in `pdf-validate-into`. -/
theorem pdf_validate_bad_args_rc_neg1_universal (buf mt : List Int)
    (pos e flags mo ms mb : Int) :
    (aI64VecLenTyped mt < 10 →
      pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt =
        pdf_checked_clear_short_meta_typed mt ∧
      pdf_checked_pdf_meta_rc_typed
        (pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt) = -1) ∧
    (10 ≤ aI64VecLenTyped mt →
      (pos < 0 ∨ e < pos ∨ aU8VecLenTyped buf < e ∨
       flags < 0 ∨ 15 < flags ∨
       mo < 1 ∨ 1000000 < mo ∨
       ms < 1 ∨ 64 < ms ∨
       mb < 0) →
      pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt =
        pdf_checked_meta_fail_typed mt (-1) ∧
      pdf_checked_pdf_meta_rc_typed
        (pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt) = -1) := by
  constructor
  · intro hlt
    unfold pdf_checked_pdf_validate_into_typed
    simp only [hlt, ↓reduceDIte]
    exact ⟨trivial, ((pdf_clear_short_meta_and_meta_fail_universal mt (-1)).1 hlt).2.2⟩
  · intro hge hbad
    have hbl := u8Len_nonneg buf
    unfold pdf_checked_pdf_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
    have hcond : (if _h : !(pdf_checked_check_bounds_typed (aU8VecLenTyped buf) pos e) then true
      else if _h : !(pdf_checked_pdf_flags_valid_p_typed flags) then true
      else if _h : mo < 1 then true else if _h : mo > 1000000 then true
      else if _h : ms < 1 then true else if _h : ms > 64 then true
      else decide (mb < 0)) = true := by
      unfold pdf_checked_check_bounds_typed pdf_checked_pdf_flags_valid_p_typed
      rcases hbad with h | h | h | h | h | h | h | h | h | h
      all_goals repeat (first | (simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, ↓reduceDIte]; try omega) | split)
    simp only [hcond, ↓reduceDIte]
    exact ⟨trivial, ((pdf_clear_short_meta_and_meta_fail_universal mt (-1)).2.1 hge).2.2.2⟩

/-- Theorem 5: Universal truncated (< 64B), oversized (> max-bytes), and bad header `-2` rejection. -/
theorem pdf_validate_header_and_size_rc_neg2_universal (buf mt : List Int)
    (pos e flags mo ms mb : Int)
    (hge : 10 ≤ aI64VecLenTyped mt)
    (hpos : 0 ≤ pos) (hpe : pos ≤ e) (he : e ≤ aU8VecLenTyped buf)
    (hfl0 : 0 ≤ flags) (hfl1 : flags ≤ 15)
    (hmo0 : 1 ≤ mo) (hmo1 : mo ≤ 1000000)
    (hms0 : 1 ≤ ms) (hms1 : ms ≤ 64)
    (hmb : 0 ≤ mb) :
    ((e - pos < 64 ∨ mb < e - pos) →
      pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt =
        pdf_checked_meta_fail_typed mt (-2)) ∧
    (64 ≤ e - pos → e - pos ≤ mb →
      pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1) < 0 →
      pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt =
        pdf_checked_meta_fail_typed mt (-2)) := by
  have hbl := u8Len_nonneg buf
  have hcb : pdf_checked_check_bounds_typed (aU8VecLenTyped buf) pos e = true := by
    unfold pdf_checked_check_bounds_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hfl : pdf_checked_pdf_flags_valid_p_typed flags = true := by
    unfold pdf_checked_pdf_flags_valid_p_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hok_args : (if _h : !(pdf_checked_check_bounds_typed (aU8VecLenTyped buf) pos e) then true
      else if _h : !(pdf_checked_pdf_flags_valid_p_typed flags) then true
      else if _h : mo < 1 then true else if _h : mo > 1000000 then true
      else if _h : ms < 1 then true else if _h : ms > 64 then true
      else decide (mb < 0)) = false := by
    simp only [hcb, hfl, Bool.not_true, Bool.false_eq_true, show ¬ (mo < 1) by omega,
               show ¬ (mo > 1000000) by omega, show ¬ (ms < 1) by omega,
               show ¬ (ms > 64) by omega, show ¬ (mb < 0) by omega, decide_false, ↓reduceDIte]
  constructor
  · intro hsz
    unfold pdf_checked_pdf_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hok_args,
               Bool.false_eq_true, ↓reduceDIte]
    have hszb : (decide (e - pos < 64) || decide (e - pos > mb)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hszb, ↓reduceDIte]
  · intro h64 hle hhdr
    unfold pdf_checked_pdf_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hok_args,
               Bool.false_eq_true, ↓reduceDIte]
    have hszb : (decide (e - pos < 64) || decide (e - pos > mb)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hszb, Bool.false_eq_true, hhdr, ↓reduceDIte]

/-- Theorem 6: Universal missing `%%EOF` (`-3`), unexpected trailing bytes (`-11`), and strict `trailing-ok?` iff. -/
theorem pdf_validate_eof_and_trailing_rc_neg3_neg11_universal (buf mt : List Int)
    (pos e flags mo ms mb after_eof : Int)
    (hge : 10 ≤ aI64VecLenTyped mt)
    (hpos : 0 ≤ pos) (hpe : pos ≤ e) (he : e ≤ aU8VecLenTyped buf)
    (hfl0 : 0 ≤ flags) (hfl1 : flags ≤ 15)
    (hmo0 : 1 ≤ mo) (hmo1 : mo ≤ 1000000)
    (hms0 : 1 ≤ ms) (hms1 : ms ≤ 64)
    (hmb : 0 ≤ mb) (h64 : 64 ≤ e - pos) (hle : e - pos ≤ mb)
    (hhdr : 0 ≤ pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) :
    (pdf_checked_find_eof_typed buf
        (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) e < 0 →
      pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt =
        pdf_checked_meta_fail_typed mt (-3)) ∧
    (0 ≤ pdf_checked_find_eof_typed buf
        (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) e →
      pdf_checked_trailing_ok_p_typed buf
        (pdf_checked_find_eof_typed buf
          (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) e + 5)
        e (pdf_checked_flag_set_p_typed flags 1) = false →
      pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt =
        pdf_checked_meta_fail_typed mt (-11)) ∧
    (pdf_checked_trailing_ok_p_typed buf after_eof e false = true ↔
      (e - after_eof ≤ 0) ∨
      (e - after_eof = 1 ∧ (pdf_checked_get_u8_typed buf after_eof = 10 ∨
                            pdf_checked_get_u8_typed buf after_eof = 13)) ∨
      (e - after_eof = 2 ∧ pdf_checked_get_u8_typed buf after_eof = 13 ∧
                            pdf_checked_get_u8_typed buf (after_eof + 1) = 10)) := by
  have hbl := u8Len_nonneg buf
  have hcb : pdf_checked_check_bounds_typed (aU8VecLenTyped buf) pos e = true := by
    unfold pdf_checked_check_bounds_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hfl : pdf_checked_pdf_flags_valid_p_typed flags = true := by
    unfold pdf_checked_pdf_flags_valid_p_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hok_args : (if _h : !(pdf_checked_check_bounds_typed (aU8VecLenTyped buf) pos e) then true
      else if _h : !(pdf_checked_pdf_flags_valid_p_typed flags) then true
      else if _h : mo < 1 then true else if _h : mo > 1000000 then true
      else if _h : ms < 1 then true else if _h : ms > 64 then true
      else decide (mb < 0)) = false := by
    simp only [hcb, hfl, Bool.not_true, Bool.false_eq_true, show ¬ (mo < 1) by omega,
               show ¬ (mo > 1000000) by omega, show ¬ (ms < 1) by omega,
               show ¬ (ms > 64) by omega, show ¬ (mb < 0) by omega, decide_false, ↓reduceDIte]
  have hszb : (decide (e - pos < 64) || decide (e - pos > mb)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro heof
    unfold pdf_checked_pdf_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hok_args, hszb,
               Bool.false_eq_true, show ¬ (pdf_checked_find_header_typed buf pos e
                 (pdf_checked_flag_set_p_typed flags 1) < 0) by omega, heof, ↓reduceDIte]
  · intro heof htr
    unfold pdf_checked_pdf_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hok_args, hszb,
               Bool.false_eq_true, show ¬ (pdf_checked_find_header_typed buf pos e
                 (pdf_checked_flag_set_p_typed flags 1) < 0) by omega,
               show ¬ (pdf_checked_find_eof_typed buf
                 (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) e < 0) by omega,
               htr, Bool.not_false, ↓reduceDIte]
  · by_cases h0 : e - after_eof ≤ 0
    · have hval : pdf_checked_trailing_ok_p_typed buf after_eof e false = true := by
        unfold pdf_checked_trailing_ok_p_typed; simp only [h0, ↓reduceDIte]
      rw [hval]; exact ⟨fun _ => Or.inl h0, fun _ => rfl⟩
    · by_cases h1 : e - after_eof = 1
      · have hval : pdf_checked_trailing_ok_p_typed buf after_eof e false =
            (decide (pdf_checked_get_u8_typed buf after_eof = 10) ||
             decide (pdf_checked_get_u8_typed buf after_eof = 13)) := by
          unfold pdf_checked_trailing_ok_p_typed; dsimp only
          simp only [h0, h1, Bool.false_eq_true, ↓reduceDIte]; rfl
        rw [hval, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨fun h => Or.inr (Or.inl ⟨h1, h⟩),
               fun h => by rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | omega⟩
      · by_cases h2 : e - after_eof = 2
        · have hval : pdf_checked_trailing_ok_p_typed buf after_eof e false = true ↔
              (pdf_checked_get_u8_typed buf after_eof = 13 ∧
               pdf_checked_get_u8_typed buf (after_eof + 1) = 10) := by
            unfold pdf_checked_trailing_ok_p_typed
            simp [h0, h1, h2]
          rw [hval]
          exact ⟨fun h => Or.inr (Or.inr ⟨h2, h⟩),
                 fun h => by rcases h with h | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | omega⟩
        · have hval : pdf_checked_trailing_ok_p_typed buf after_eof e false = false := by
            unfold pdf_checked_trailing_ok_p_typed; dsimp only
            simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceDIte]
          rw [hval]
          exact ⟨fun h => (by cases h),
                 fun h => by rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

private theorem startxref_at_bad_eol (buf : List Int) (p hdr_abs eof_abs : Int)
    (h10 : pdf_checked_get_u8_typed buf (p + 9) ≠ 10)
    (h13 : pdf_checked_get_u8_typed buf (p + 9) ≠ 13) :
    pdf_checked_startxref_at_p_typed buf p hdr_abs eof_abs = false := by
  unfold pdf_checked_startxref_at_p_typed; dsimp only
  have h10f : (decide (pdf_checked_get_u8_typed buf (p + 9) = 10) || decide (pdf_checked_get_u8_typed buf (p + 9) = 13)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨h10, h13⟩
  rw [h10f]
  simp only [dite_eq_ite, ite_self]

/-- Theorem 7: Universal missing/invalid/OOB/non-line-framed `startxref` (`-4`) rejection in `pdf-validate-into`, `parse-startxref`, and `startxref-at?` (file-relative offsets). -/
theorem pdf_validate_startxref_rc_neg4_universal (buf mt : List Int)
    (pos e flags mo ms mb hdr_abs eof_abs p : Int)
    (hge : 10 ≤ aI64VecLenTyped mt)
    (hpos : 0 ≤ pos) (hpe : pos ≤ e) (he : e ≤ aU8VecLenTyped buf)
    (hfl0 : 0 ≤ flags) (hfl1 : flags ≤ 15)
    (hmo0 : 1 ≤ mo) (hmo1 : mo ≤ 1000000)
    (hms0 : 1 ≤ ms) (hms1 : ms ≤ 64)
    (hmb : 0 ≤ mb) (h64 : 64 ≤ e - pos) (hle : e - pos ≤ mb) :
    (0 ≤ pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1) →
     0 ≤ pdf_checked_find_eof_typed buf
           (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) e →
     pdf_checked_trailing_ok_p_typed buf
           (pdf_checked_find_eof_typed buf
             (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) e + 5)
           e (pdf_checked_flag_set_p_typed flags 1) = true →
     pdf_checked_parse_startxref_typed buf pos
           (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1))
           (pdf_checked_find_eof_typed buf
             (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) e) < 0 →
     pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb mt =
       pdf_checked_meta_fail_typed mt (-4)) ∧
    (eof_abs - hdr_abs < 9 →
      pdf_checked_parse_startxref_typed buf pos hdr_abs eof_abs = -4) ∧
    -- Line-framed tail: `startxref` MUST be followed by CR (13) or LF (10), never space (32)!
    (pdf_checked_get_u8_typed buf (p + 9) ≠ 10 →
      pdf_checked_get_u8_typed buf (p + 9) ≠ 13 →
      pdf_checked_startxref_at_p_typed buf p hdr_abs eof_abs = false) ∧
    -- File-relative offset bound: any accepted `startxref` offset satisfies `hdr_abs - pos + 9 ≤ off < eof_abs - pos`.
    (0 ≤ pdf_checked_parse_startxref_typed buf pos hdr_abs eof_abs →
      hdr_abs - pos + 9 ≤ pdf_checked_parse_startxref_typed buf pos hdr_abs eof_abs ∧
      pdf_checked_parse_startxref_typed buf pos hdr_abs eof_abs < eof_abs - pos) := by
  have hbl := u8Len_nonneg buf
  have hcb : pdf_checked_check_bounds_typed (aU8VecLenTyped buf) pos e = true := by
    unfold pdf_checked_check_bounds_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hfl : pdf_checked_pdf_flags_valid_p_typed flags = true := by
    unfold pdf_checked_pdf_flags_valid_p_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hok_args : (if _h : !(pdf_checked_check_bounds_typed (aU8VecLenTyped buf) pos e) then true
      else if _h : !(pdf_checked_pdf_flags_valid_p_typed flags) then true
      else if _h : mo < 1 then true else if _h : mo > 1000000 then true
      else if _h : ms < 1 then true else if _h : ms > 64 then true
      else decide (mb < 0)) = false := by
    simp only [hcb, hfl, Bool.not_true, Bool.false_eq_true, show ¬ (mo < 1) by omega,
               show ¬ (mo > 1000000) by omega, show ¬ (ms < 1) by omega,
               show ¬ (ms > 64) by omega, show ¬ (mb < 0) by omega, decide_false, ↓reduceDIte]
  have hszb : (decide (e - pos < 64) || decide (e - pos > mb)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hhdr heof htr hsx
    unfold pdf_checked_pdf_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hok_args, hszb,
               Bool.false_eq_true, show ¬ (pdf_checked_find_header_typed buf pos e
                 (pdf_checked_flag_set_p_typed flags 1) < 0) by omega,
               show ¬ (pdf_checked_find_eof_typed buf
                 (pdf_checked_find_header_typed buf pos e (pdf_checked_flag_set_p_typed flags 1)) e < 0) by omega,
               htr, Bool.not_true, hsx, ↓reduceDIte]
  · intro hshort
    unfold pdf_checked_parse_startxref_typed
    dsimp only
    by_cases hlo : eof_abs - 1024 < hdr_abs
    · simp only [hlo, show eof_abs - 9 < hdr_abs by omega, ↓reduceDIte]
    · simp only [hlo, show eof_abs - 9 < eof_abs - 1024 by omega, ↓reduceDIte]
  · exact startxref_at_bad_eol buf p hdr_abs eof_abs
  · unfold pdf_checked_parse_startxref_typed; dsimp only
    split <;> (
      split; · intro h; omega
      split; · intro h; omega
      split; · intro h; omega
      split; · intro h; omega
      split
      · rename_i hcond; intro _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨hcond.1.1, hcond.1.2⟩
      · intro h; omega)

/-- Theorem 8: Universal classic `xref` 20-byte entry syntax (`0 ≤ gen ≤ 65535`, file-relative `min_off ≤ off < cur_xref_rel`), non-overlapping subsections, cumulative `rem-entries` cap, hybrid `/XRefStm` rejection, and `-5` error. -/
theorem pdf_xref_entry_and_table_rc_neg5_universal (buf mt : List Int)
    (ep min_off cur_xref_rel q lim prev_end rem_entries pos avail hdr_abs eof_abs cur_lim flags mo ms primary_xref sec psize rn rg roff tot : Int) :
    (pdf_checked_check_xref_entry_typed buf ep min_off cur_xref_rel = true →
      0 ≤ pdf_checked_parse_digits_typed buf ep 10 ∧
      pdf_checked_get_u8_typed buf (ep + 10) = 32 ∧
      0 ≤ pdf_checked_parse_digits_typed buf (ep + 11) 5 ∧
      pdf_checked_parse_digits_typed buf (ep + 11) 5 ≤ 65535 ∧
      pdf_checked_get_u8_typed buf (ep + 16) = 32 ∧
      (pdf_checked_get_u8_typed buf (ep + 17) = 102 ∨
       (pdf_checked_get_u8_typed buf (ep + 17) = 110 ∧
        min_off ≤ pdf_checked_parse_digits_typed buf ep 10 ∧
        pdf_checked_parse_digits_typed buf ep 10 < cur_xref_rel)) ∧
      pdf_checked_xref_eol_ok_p_typed
        (pdf_checked_get_u8_typed buf (ep + 18))
        (pdf_checked_get_u8_typed buf (ep + 19)) = true) ∧
    -- Overlapping subsection (`first < prev_end`) or cumulative cap (`cnt > rem_entries`) rejected with `-5`:
    (let d1 := pdf_checked_count_digits_typed buf q lim
     let first := if (decide (d1 < 1) || decide (d1 > 15)) then -1 else pdf_checked_parse_digits_typed buf q d1
     let q1 := pdf_checked_skip_hsp_typed buf (q + d1) lim
     let d2 := pdf_checked_count_digits_typed buf q1 lim
     let cnt := if (decide (d2 < 1) || decide (d2 > 15)) then -1 else pdf_checked_parse_digits_typed buf q1 d2
     (first < prev_end ∨ rem_entries < cnt) →
     pdf_checked_scan_xref_sub_step_typed buf q lim min_off cur_xref_rel mo prev_end rem_entries = -5) ∧
    -- Invalid xref header rejected with `-5`:
    (pdf_checked_xref_header_after_typed buf (pos + cur_xref_rel) cur_lim < 0 →
      pdf_checked_validate_chain_step_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
        primary_xref cur_xref_rel sec psize rn rg roff tot mt =
        pdf_checked_meta_fail_typed mt (-5)) ∧
    -- Hybrid `/XRefStm` present in trailer dictionary rejected with `-5`:
    (∀ (hss : 0 ≤ pdf_checked_xref_header_after_typed buf (pos + cur_xref_rel) cur_lim)
       (hmo : 0 < mo),
     let subs_start := pdf_checked_xref_header_after_typed buf (pos + cur_xref_rel) cur_lim
     let tr_pos := pdf_checked_scan_xref_subs_loop_typed buf subs_start cur_lim (hdr_abs - pos + 9) cur_xref_rel mo 0 0 mo mo (by omega)
     0 ≤ tr_pos →
     let dict_open := pdf_checked_skip_ws_typed buf (tr_pos + 7) cur_lim
     let dstart := dict_open + 2
     pdf_checked_match_b2_p_typed buf dict_open cur_lim 60 60 = true →
     let dend := pdf_checked_find_dict_end_typed buf dstart cur_lim
     0 ≤ dend →
     (0 ≤ pdf_checked_find_trailer_key_typed buf dstart dend 5 ∨
      pdf_checked_find_trailer_key_typed buf dstart dend 5 = -3) →
     pdf_checked_validate_chain_step_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
       primary_xref cur_xref_rel sec psize rn rg roff tot mt =
       pdf_checked_meta_fail_typed mt (-5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    unfold pdf_checked_check_xref_entry_typed at h
    dsimp only at h
    repeat (split at h <;> try contradiction)
    rename_i h1 h2 h3 h4 h5 h6 h7
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h h6
    refine ⟨h1, h2, h3, h4, h5, ?_, h7⟩
    rcases h with h102 | ⟨hmin, hlt⟩
    · exact Or.inl h102
    · rcases h6 with h102' | h110
      · exact Or.inl h102'
      · exact Or.inr ⟨h110, hmin, hlt⟩
  · dsimp only; intro hbad
    unfold pdf_checked_scan_xref_sub_step_typed; dsimp only
    rcases hbad with hovlp | hcap
    · have hcond : (((((((decide ((if _h : (decide (pdf_checked_count_digits_typed buf q lim < 1) ||
          decide (pdf_checked_count_digits_typed buf q lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf q (pdf_checked_count_digits_typed buf q lim)) < 0) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf q lim < 1) ||
          decide (pdf_checked_count_digits_typed buf q lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf q (pdf_checked_count_digits_typed buf q lim)) < prev_end)) ||
        decide (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim ≤
          q + pdf_checked_count_digits_typed buf q lim)) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim < 1) ||
          decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim)
            (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim)) < 1)) ||
        decide (pdf_checked_skip_eol_typed buf (pdf_checked_skip_hsp_typed buf
          (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim +
           pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim) lim) lim < 0)) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf q lim < 1) ||
          decide (pdf_checked_count_digits_typed buf q lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf q (pdf_checked_count_digits_typed buf q lim)) > mo)) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim < 1) ||
          decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim)
            (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim)) >
          mo - (if _h : (decide (pdf_checked_count_digits_typed buf q lim < 1) ||
            decide (pdf_checked_count_digits_typed buf q lim > 15)) = true then (-1 : Int)
            else pdf_checked_parse_digits_typed buf q (pdf_checked_count_digits_typed buf q lim)))) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim < 1) ||
          decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim)
            (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim)) > rem_entries)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, dite_eq_ite] at hovlp ⊢
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hovlp))))))
      simp only [hcond, ↓reduceDIte]
    · have hcond : (((((((decide ((if _h : (decide (pdf_checked_count_digits_typed buf q lim < 1) ||
          decide (pdf_checked_count_digits_typed buf q lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf q (pdf_checked_count_digits_typed buf q lim)) < 0) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf q lim < 1) ||
          decide (pdf_checked_count_digits_typed buf q lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf q (pdf_checked_count_digits_typed buf q lim)) < prev_end)) ||
        decide (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim ≤
          q + pdf_checked_count_digits_typed buf q lim)) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim < 1) ||
          decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim)
            (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim)) < 1)) ||
        decide (pdf_checked_skip_eol_typed buf (pdf_checked_skip_hsp_typed buf
          (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim +
           pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim) lim) lim < 0)) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf q lim < 1) ||
          decide (pdf_checked_count_digits_typed buf q lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf q (pdf_checked_count_digits_typed buf q lim)) > mo)) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim < 1) ||
          decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim)
            (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim)) >
          mo - (if _h : (decide (pdf_checked_count_digits_typed buf q lim < 1) ||
            decide (pdf_checked_count_digits_typed buf q lim > 15)) = true then (-1 : Int)
            else pdf_checked_parse_digits_typed buf q (pdf_checked_count_digits_typed buf q lim)))) ||
        decide ((if _h : (decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim < 1) ||
          decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim > 15)) = true then (-1 : Int)
          else pdf_checked_parse_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim)
            (pdf_checked_count_digits_typed buf (pdf_checked_skip_hsp_typed buf (q + pdf_checked_count_digits_typed buf q lim) lim) lim)) > rem_entries)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, dite_eq_ite] at hcap ⊢
        exact Or.inr hcap
      simp only [hcond, ↓reduceDIte]
  · intro hbad
    unfold pdf_checked_validate_chain_step_typed
    simp only [hbad, ↓reduceDIte, show (-5 : Int) < 0 by omega]
  · intro hss hmo subs_start tr_pos htr dict_open dstart hdm dend hdend hxstm
    unfold pdf_checked_validate_chain_step_typed; dsimp only
    have hss' : ¬ (subs_start < 0) := by omega
    have hmo' : ¬ (mo ≤ 0) := by omega
    have htr' : ¬ (tr_pos < 0) := by omega
    have hdend' : ¬ (dend < 0) := by omega
    have hxstm' : (decide (pdf_checked_find_trailer_key_typed buf dstart dend 5 ≥ 0) ||
                   decide (pdf_checked_find_trailer_key_typed buf dstart dend 5 = -3)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    dsimp only [subs_start, tr_pos, dict_open, dstart, dend] at hss' hmo' htr' hdend' hdm hxstm'
    simp only [hss', hmo', htr', hdm, hdend', hxstm', ↓reduceDIte]

/-- Theorem 9: Universal `trailer` dictionary syntax, duplicate `/Size` or `/Root` key rejection, malformed `#HH` key rejection, `/Root` indirect ref bounds, and `-6` rejection. -/
theorem pdf_trailer_dict_size_root_rc_neg6_universal (buf mt : List Int)
    (p lim sz_arg pos avail hdr_abs eof_abs cur_lim flags mo ms primary_xref cur_xref sec psize rn rg roff tot : Int) :
    (pdf_checked_parse_indirect_ref_typed buf p lim sz_arg ≥ 0 →
      let p0 := pdf_checked_skip_ws_comments_typed buf p lim
      let d1 := pdf_checked_count_digits_typed buf p0 lim
      let n := if (decide (d1 < 1) || decide (d1 > 15)) then -1 else pdf_checked_parse_digits_typed buf p0 d1
      1 ≤ n ∧ n < sz_arg) ∧
    (∀ (hss : 0 ≤ pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim)
       (hmo : 0 < mo),
     let subs_start := pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim
     let tr_pos := pdf_checked_scan_xref_subs_loop_typed buf subs_start cur_lim (hdr_abs - pos + 9) cur_xref mo 0 0 mo mo (by omega)
     0 ≤ tr_pos →
     let dict_open := pdf_checked_skip_ws_typed buf (tr_pos + 7) cur_lim
     (pdf_checked_match_b2_p_typed buf dict_open cur_lim 60 60 = false ∨
      pdf_checked_find_dict_end_typed buf (dict_open + 2) cur_lim < 0) →
     pdf_checked_validate_chain_step_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
       primary_xref cur_xref sec psize rn rg roff tot mt =
       pdf_checked_meta_fail_typed mt (-6)) ∧
    -- Duplicate `/Size` or `/Root` (`-3`) or malformed dict/name (`-2`) rejected with `-6`:
    (∀ (hss : 0 ≤ pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim)
       (hmo : 0 < mo),
     let subs_start := pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim
     let tr_pos := pdf_checked_scan_xref_subs_loop_typed buf subs_start cur_lim (hdr_abs - pos + 9) cur_xref mo 0 0 mo mo (by omega)
     0 ≤ tr_pos →
     let dict_open := pdf_checked_skip_ws_typed buf (tr_pos + 7) cur_lim
     let dstart := dict_open + 2
     pdf_checked_match_b2_p_typed buf dict_open cur_lim 60 60 = true →
     let dend := pdf_checked_find_dict_end_typed buf dstart cur_lim
     0 ≤ dend →
     pdf_checked_find_trailer_key_typed buf dstart dend 5 = -1 →
     (pdf_checked_find_trailer_key_typed buf dstart dend 1 = -3 ∨
      pdf_checked_find_trailer_key_typed buf dstart dend 4 = -3) →
     pdf_checked_validate_chain_step_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
       primary_xref cur_xref sec psize rn rg roff tot mt =
       pdf_checked_meta_fail_typed mt (-6)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold pdf_checked_parse_indirect_ref_typed at h
    dsimp only at h ⊢
    simp only [dite_eq_ite] at h
    generalize (if (decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_ws_comments_typed buf p lim) lim < 1) ||
                    decide (pdf_checked_count_digits_typed buf (pdf_checked_skip_ws_comments_typed buf p lim) lim > 15))
                then (-1 : Int)
                else pdf_checked_parse_digits_typed buf (pdf_checked_skip_ws_comments_typed buf p lim)
                       (pdf_checked_count_digits_typed buf (pdf_checked_skip_ws_comments_typed buf p lim) lim)) = n at h ⊢
    by_cases h1 : n ≥ 1
    · by_cases h2 : n < sz_arg
      · exact ⟨h1, h2⟩
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h; omega
    · simp only [h1, ↓reduceIte, Bool.false_eq_true] at h; omega
  · intro hss hmo
    dsimp only
    intro htr hdend
    unfold pdf_checked_validate_chain_step_typed
    dsimp only
    have hss' : ¬ (pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim < 0) := by omega
    have hmo' : ¬ (mo ≤ 0) := by omega
    have htr' : ¬ (pdf_checked_scan_xref_subs_loop_typed buf
        (pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim)
        cur_lim (hdr_abs - pos + 9) cur_xref mo 0 0 mo mo (by omega) < 0) := by omega
    simp only [hss', hmo', htr', ↓reduceDIte]
    rcases hdend with hno | hlt
    · simp only [hno, Bool.false_eq_true, ↓reduceDIte, show (-1 : Int) < 0 by omega]
    · by_cases hm : pdf_checked_match_b2_p_typed buf
        (pdf_checked_skip_ws_typed buf
          (pdf_checked_scan_xref_subs_loop_typed buf
            (pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim)
            cur_lim (hdr_abs - pos + 9) cur_xref mo 0 0 mo mo (by omega) + 7) cur_lim) cur_lim 60 60 = true
      · simp only [hm, hlt, ↓reduceDIte]
      · simp only [show pdf_checked_match_b2_p_typed buf
          (pdf_checked_skip_ws_typed buf
            (pdf_checked_scan_xref_subs_loop_typed buf
              (pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim)
              cur_lim (hdr_abs - pos + 9) cur_xref mo 0 0 mo mo (by omega) + 7) cur_lim) cur_lim 60 60 = false from
            Bool.eq_false_iff.mpr hm,
          Bool.false_eq_true, ↓reduceDIte, show (-1 : Int) < 0 by omega]
  · intro hss hmo subs_start tr_pos htr dict_open dstart hdm dend hdend hxstm hdup
    unfold pdf_checked_validate_chain_step_typed; dsimp only
    have hss' : ¬ (subs_start < 0) := by omega
    have hmo' : ¬ (mo ≤ 0) := by omega
    have htr' : ¬ (tr_pos < 0) := by omega
    have hdend' : ¬ (dend < 0) := by omega
    have hx1 : (decide (pdf_checked_find_trailer_key_typed buf dstart dend 5 ≥ 0) ||
                decide (pdf_checked_find_trailer_key_typed buf dstart dend 5 = -3)) = false := by
      rw [hxstm]; decide
    have hx2 : ¬ (pdf_checked_find_trailer_key_typed buf dstart dend 5 = -2) := by rw [hxstm]; omega
    have hdup' : ((((((decide (pdf_checked_find_trailer_key_typed buf dstart dend 1 = -2) ||
                       decide (pdf_checked_find_trailer_key_typed buf dstart dend 1 = -3)) ||
                      decide (pdf_checked_find_trailer_key_typed buf dstart dend 4 = -2)) ||
                     decide (pdf_checked_find_trailer_key_typed buf dstart dend 4 = -3)) ||
                    decide ((if _h : pdf_checked_find_trailer_key_typed buf dstart dend 1 < 0 then (-1 : Int)
                      else pdf_checked_parse_uint_typed buf (pdf_checked_skip_ws_comments_typed buf (pdf_checked_find_trailer_key_typed buf dstart dend 1) dend) dend) < 1)) ||
                   decide ((if _h : pdf_checked_find_trailer_key_typed buf dstart dend 1 < 0 then (-1 : Int)
                      else pdf_checked_parse_uint_typed buf (pdf_checked_skip_ws_comments_typed buf (pdf_checked_find_trailer_key_typed buf dstart dend 1) dend) dend) > mo)) ||
                  decide (Int.fdiv (pdf_checked_xref_stats_loop_typed buf subs_start cur_lim 0 0 mo (by omega)) 1000001 >
                    (if _h : pdf_checked_find_trailer_key_typed buf dstart dend 1 < 0 then (-1 : Int)
                      else pdf_checked_parse_uint_typed buf (pdf_checked_skip_ws_comments_typed buf (pdf_checked_find_trailer_key_typed buf dstart dend 1) dend) dend))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hdup with hdsz | hdrt
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hdsz)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hdrt)))
    dsimp only [subs_start, tr_pos, dict_open, dstart, dend] at hss' hmo' htr' hdend' hdm hx1 hx2 hdup'
    simp only [hss', hmo', htr', hdm, hdend', hx1, hx2, Bool.false_eq_true, hdup', ↓reduceDIte]

/-- Theorem 10: Universal `/Root` object-header anchor (`<N> <G> obj`, file-relative `pos + roff`, zero leading whitespace skip) and missing/free `/Root` `-7` rejection. -/
theorem pdf_root_anchor_rc_neg7_universal (buf mt : List Int)
    (pos avail hdr_abs eof_abs flags primary_xref nsecs psize rn rg roff tot abs_off lim : Int) :
    (roff < 0 →
      pdf_checked_finish_chain_typed buf pos avail hdr_abs eof_abs flags primary_xref
        nsecs psize rn rg roff tot mt =
        pdf_checked_meta_fail_typed mt (-7)) ∧
    (0 ≤ roff →
      pdf_checked_check_obj_header_p_typed buf (pos + roff) eof_abs rn rg = false →
      pdf_checked_finish_chain_typed buf pos avail hdr_abs eof_abs flags primary_xref
        nsecs psize rn rg roff tot mt =
        pdf_checked_meta_fail_typed mt (-7)) ∧
    -- Zero leading whitespace skip: if `buf[abs_off]` is not an ASCII digit (e.g. space 32), `check-obj-header?` returns `false` for `want_n ≥ 0`.
    (0 ≤ rn →
      pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf abs_off) = false →
      pdf_checked_check_obj_header_p_typed buf abs_off lim rn rg = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    unfold pdf_checked_finish_chain_typed
    simp only [hlt, ↓reduceDIte]
  · intro hge hbad
    unfold pdf_checked_finish_chain_typed
    simp only [show ¬ (roff < 0) by omega, hbad, Bool.not_false, ↓reduceDIte]
  · intro hrn hnd
    have hloop0 : ∀ (cap : Int) (h : 0 ≤ cap),
        pdf_checked_count_digits_loop_typed buf abs_off lim 0 cap h = 0 := by
      intro cap h
      unfold pdf_checked_count_digits_loop_typed
      split
      · rfl
      · split
        · rfl
        · simp only [hnd, Bool.false_eq_true, ↓reduceDIte]
    have hcd0 : pdf_checked_count_digits_typed buf abs_off lim = 0 := by
      unfold pdf_checked_count_digits_typed; dsimp only
      by_cases h16 : lim - abs_off < 16 <;> simp only [h16, ↓reduceDIte] <;>
        (split <;> first | rfl | exact hloop0 _ _)
    unfold pdf_checked_check_obj_header_p_typed; dsimp only
    rw [hcd0]
    simp only [show (0 : Int) < 1 by omega, decide_true, Bool.true_or, ↓reduceDIte,
               show ¬ ((-1 : Int) = rn) by omega]

/-- Theorem 11: Universal `/Prev` incremental update chain rules (`FLAG-FORBID-INCREMENTAL`, duplicate `/Prev`, file-relative strictly decreasing acyclicity, `cur_limit = pos + cur_xref` single-pass bound, and `max-xref-sections` cap `-8`). -/
theorem pdf_prev_incremental_chain_rc_neg8_universal (buf mt : List Int)
    (pos avail hdr_abs eof_abs cur_lim flags mo ms primary_xref cur_xref sec psize rn rg roff tot : Int) :
    (pdf_checked_validate_chain_loop_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
        primary_xref cur_xref sec psize rn rg roff tot 0 mt (by omega) =
      pdf_checked_meta_fail_typed mt (-8)) ∧
    -- Single-pass O(N) `/Prev` bound: when `validate-chain-step` returns continuation (`st = 0`), `validate-chain-loop` bounds the older section strictly by `cur_limit = pos + cur_xref`!
    (∀ (rem : Int) (hrem : 0 < rem),
      let m1 := pdf_checked_validate_chain_step_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
                  primary_xref cur_xref sec psize rn rg roff tot mt
      pdf_checked_get_i64_typed m1 0 = 0 →
      pdf_checked_validate_chain_loop_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
        primary_xref cur_xref sec psize rn rg roff tot rem mt (by omega) =
      pdf_checked_validate_chain_loop_typed buf pos avail hdr_abs eof_abs (pos + cur_xref) flags mo ms
        primary_xref (pdf_checked_get_i64_typed m1 1) (sec + 1) (pdf_checked_get_i64_typed m1 2)
        (pdf_checked_get_i64_typed m1 3) (pdf_checked_get_i64_typed m1 4)
        (pdf_checked_get_i64_typed m1 5) (pdf_checked_get_i64_typed m1 6) (rem - 1) m1 (by omega)) ∧
    (∀ (hss : 0 ≤ pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim)
       (hmo : 0 < mo),
     let subs_start := pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim
     let tr_pos := pdf_checked_scan_xref_subs_loop_typed buf subs_start cur_lim (hdr_abs - pos + 9) cur_xref mo 0 0 mo mo (by omega)
     0 ≤ tr_pos →
     let stats := pdf_checked_xref_stats_loop_typed buf subs_start cur_lim 0 0 mo (by omega)
     let max_end := Int.fdiv stats 1000001
     let dict_open := pdf_checked_skip_ws_typed buf (tr_pos + 7) cur_lim
     let dstart := dict_open + 2
     pdf_checked_match_b2_p_typed buf dict_open cur_lim 60 60 = true →
     let dend := pdf_checked_find_dict_end_typed buf dstart cur_lim
     0 ≤ dend →
     pdf_checked_find_trailer_key_typed buf dstart dend 5 = -1 →
     let sz_pos := pdf_checked_find_trailer_key_typed buf dstart dend 1
     0 ≤ sz_pos →
     let sz := pdf_checked_parse_uint_typed buf (pdf_checked_skip_ws_comments_typed buf sz_pos dend) dend
     1 ≤ sz → sz ≤ mo → max_end ≤ sz →
     let root_pos := pdf_checked_find_trailer_key_typed buf dstart dend 4
     root_pos ≠ -2 → root_pos ≠ -3 →
     let prev_pos := pdf_checked_find_trailer_key_typed buf dstart dend 2
     0 ≤ prev_pos →
     (pdf_checked_flag_set_p_typed flags 2 = false ∨
      (pdf_checked_find_trailer_key_typed buf dstart dend 3 < 0 ∧
       pdf_checked_find_trailer_key_typed buf dstart dend 3 ≠ -3)) →
     let rpair := if sec = 0 then
                    if root_pos < 0 then -1 else pdf_checked_parse_indirect_ref_typed buf root_pos dend sz
                  else rn * 65536 + rg
     0 ≤ rpair →
     let lk := if roff < 0 then
                 pdf_checked_xref_lookup_loop_typed buf subs_start cur_lim (Int.fdiv rpair 65536) (Int.fmod rpair 65536) mo (by omega)
               else roff
     lk ≠ -7 →
     let prev_off := pdf_checked_parse_uint_typed buf (pdf_checked_skip_ws_comments_typed buf prev_pos dend) dend
     (pdf_checked_flag_set_p_typed flags 8 = true ∨
      prev_off < hdr_abs - pos + 9 ∨ cur_xref ≤ prev_off ∨ ms ≤ sec + 1) →
     pdf_checked_validate_chain_step_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
       primary_xref cur_xref sec psize rn rg roff tot mt =
       pdf_checked_meta_fail_typed mt (-8)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pdf_checked_validate_chain_loop_typed
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
  · intro rem hrem m1 hst0
    conv => lhs; unfold pdf_checked_validate_chain_loop_typed
    simp only [show ¬ (rem ≤ 0) by omega, ↓reduceDIte]
    have hst' : (!(decide (pdf_checked_get_i64_typed m1 0 = 0))) = false := by
      rw [hst0]; decide
    change (if _h : (!(decide (pdf_checked_get_i64_typed m1 0 = 0))) = true then m1 else _) = _
    rw [hst']; rfl
  · intro hss hmo subs_start tr_pos htr stats max_end dict_open dstart hdm dend hdend hxstm sz_pos hszp
      sz hsz1 hszm hme root_pos hrn2 hrn3 prev_pos hprev henc rpair hrp lk hlk prev_off hbad
    unfold pdf_checked_validate_chain_step_typed
    dsimp only
    let enc_pos := pdf_checked_find_trailer_key_typed buf dstart dend 3
    have hss' : ¬ (subs_start < 0) := by omega
    have hmo' : ¬ (mo ≤ 0) := by omega
    have htr' : ¬ (tr_pos < 0) := by omega
    have hdend' : ¬ (dend < 0) := by omega
    have hx1 : (decide (pdf_checked_find_trailer_key_typed buf dstart dend 5 ≥ 0) ||
                decide (pdf_checked_find_trailer_key_typed buf dstart dend 5 = -3)) = false := by
      rw [hxstm]; decide
    have hx2 : ¬ (pdf_checked_find_trailer_key_typed buf dstart dend 5 = -2) := by rw [hxstm]; omega
    have hszp' : ¬ (sz_pos < 0) := by omega
    have hprev' : decide (prev_pos ≥ 0) = true := by simp only [decide_eq_true_eq]; omega
    have hprev_n3 : ¬ (prev_pos = -3) := by omega
    have hsz_ok : ((((((decide (sz_pos = -2) || decide (sz_pos = -3)) || decide (root_pos = -2)) ||
        decide (root_pos = -3)) || decide (sz < 1)) || decide (sz > mo)) ||
        decide (Int.fdiv stats 1000001 > sz)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have henc_ok : ((pdf_checked_flag_set_p_typed flags 2) &&
        (decide (enc_pos ≥ 0) || decide (enc_pos = -3))) = false := by
      rcases henc with hf2 | ⟨hne1, hne2⟩
      · simp only [hf2, Bool.false_and]
      · simp only [show (decide (enc_pos ≥ 0) || decide (enc_pos = -3)) = false by
                     simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega, Bool.and_false]
    have hrp' : ¬ (rpair < 0) := by omega
    have hlk' : ¬ (lk = -7) := hlk
    dsimp only [subs_start, tr_pos, stats, max_end, dict_open, dstart, dend, sz_pos, sz, root_pos,
      prev_pos, enc_pos, rpair, lk, prev_off] at hss' hmo' htr' hdend' hx1 hx2 hszp' hprev' hprev_n3 hsz_ok henc_ok hrp' hlk' hdm
    simp only [hss', hmo', htr', hdm, hdend', hx1, hx2, hszp', hprev', hprev_n3, hsz_ok, Bool.not_true,
               Bool.and_false, Bool.false_and, henc_ok, Bool.false_eq_true, ↓reduceDIte]
    have hstep1 : ∀ (x : Int), ¬ (x < 0) →
        (if roff < 0 then
          pdf_checked_xref_lookup_loop_typed buf subs_start cur_lim (Int.fdiv x 65536) (Int.fmod x 65536) mo (by omega)
         else roff) ≠ -7 →
        (if _h : x < 0 then pdf_checked_meta_fail_typed mt (-6)
         else let lk0 := if _h : roff < 0 then
                pdf_checked_xref_lookup_loop_typed buf subs_start cur_lim (Int.fdiv x 65536) (Int.fmod x 65536) mo (by omega) else roff
              if _h : lk0 = -7 then pdf_checked_meta_fail_typed mt (-7)
              else if _h : pdf_checked_flag_set_p_typed flags 8 = true then pdf_checked_meta_fail_typed mt (-8)
              else if _h : (decide (prev_off < hdr_abs - pos + 9) || decide (prev_off ≥ cur_xref)) = true then pdf_checked_meta_fail_typed mt (-8)
              else if _h : sec + 1 ≥ ms then pdf_checked_meta_fail_typed mt (-8)
              else pdf_checked_meta_write_typed mt 0 prev_off (if _h : sec = 0 then sz else psize)
                     (Int.fdiv x 65536) (Int.fmod x 65536) (if _h : lk0 ≥ 0 then lk0 else roff)
                     (tot + Int.fmod stats 1000001) (-1) (-1) (-1)) =
        pdf_checked_meta_fail_typed mt (-8) := by
      intro x hx hlkx
      simp only [hx, hmo', ↓reduceDIte]
      have hlkx' : ¬ ((if _h : roff < 0 then
          pdf_checked_xref_lookup_loop_typed buf subs_start cur_lim (Int.fdiv x 65536) (Int.fmod x 65536) mo (by omega)
          else roff) = -7) := by
        simp only [dite_eq_ite]; exact hlkx
      simp only [hlkx', ↓reduceDIte]
      rcases hbad with hf8 | hlo | hhi | hcap
      · simp only [hf8, ↓reduceDIte]
      · by_cases hf8' : pdf_checked_flag_set_p_typed flags 8 = true
        · simp only [hf8', ↓reduceDIte]
        · simp only [show pdf_checked_flag_set_p_typed flags 8 = false from Bool.eq_false_iff.mpr hf8',
                     Bool.false_eq_true, show (decide (prev_off < hdr_abs - pos + 9) || decide (prev_off ≥ cur_xref)) = true by
                       simp only [Bool.or_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
      · by_cases hf8' : pdf_checked_flag_set_p_typed flags 8 = true
        · simp only [hf8', ↓reduceDIte]
        · simp only [show pdf_checked_flag_set_p_typed flags 8 = false from Bool.eq_false_iff.mpr hf8',
                     Bool.false_eq_true, show (decide (prev_off < hdr_abs - pos + 9) || decide (prev_off ≥ cur_xref)) = true by
                       simp only [Bool.or_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
      · by_cases hf8' : pdf_checked_flag_set_p_typed flags 8 = true
        · simp only [hf8', ↓reduceDIte]
        · by_cases hoob : (decide (prev_off < hdr_abs - pos + 9) || decide (prev_off ≥ cur_xref)) = true
          · simp only [show pdf_checked_flag_set_p_typed flags 8 = false from Bool.eq_false_iff.mpr hf8',
                       hoob, Bool.false_eq_true, ↓reduceDIte]
          · simp only [show pdf_checked_flag_set_p_typed flags 8 = false from Bool.eq_false_iff.mpr hf8',
                       show (decide (prev_off < hdr_abs - pos + 9) || decide (prev_off ≥ cur_xref)) = false from Bool.eq_false_iff.mpr hoob,
                       Bool.false_eq_true, show sec + 1 ≥ ms by omega, ↓reduceDIte]
    have hx_eq : (if _h : sec = 0 then (if _h : pdf_checked_find_trailer_key_typed buf dstart dend 4 < 0 then (-1 : Int)
        else pdf_checked_parse_indirect_ref_typed buf (pdf_checked_find_trailer_key_typed buf dstart dend 4) dend sz)
        else rn * 65536 + rg) = rpair := by
      simp only [rpair, root_pos, dite_eq_ite]
    simpa only [subs_start, tr_pos, stats, max_end, dict_open, dstart, dend, sz_pos, sz, root_pos,
      prev_pos, enc_pos, prev_off] using
      hstep1
        (if _h : sec = 0 then (if _h : pdf_checked_find_trailer_key_typed buf dstart dend 4 < 0 then (-1 : Int)
          else pdf_checked_parse_indirect_ref_typed buf (pdf_checked_find_trailer_key_typed buf dstart dend 4) dend sz)
          else rn * 65536 + rg)
        (by rw [hx_eq]; omega) (by rw [hx_eq]; exact hlk)

/-- Theorem 12: Universal `#HH` name hex-escape decoding (`#79 -> 'y'`, `#00` / invalid hex rejected), `/Encrypt` vs `/EncryptFoo` boundary, and `FLAG-FORBID-ENCRYPT` (`-9`) rejection. -/
theorem pdf_encrypt_policy_rc_neg9_universal (buf mt : List Int)
    (p lim pos avail hdr_abs eof_abs cur_lim flags mo ms primary_xref cur_xref sec psize rn rg roff tot : Int) :
    -- `#HH` hex-escape decoding: `#79` decodes to `'y'` (121), `#00` is rejected (`-1`), and invalid `#` is rejected (`-1`)!
    (p + 3 ≤ lim →
      pdf_checked_get_u8_typed buf p = 35 →
      pdf_checked_get_u8_typed buf (p + 1) = 55 →
      pdf_checked_get_u8_typed buf (p + 2) = 57 →
      pdf_checked_name_step_byte_typed buf p lim = 121 ∧
      pdf_checked_name_step_next_typed buf p = p + 3) ∧
    (p + 3 ≤ lim →
      pdf_checked_get_u8_typed buf p = 35 →
      pdf_checked_get_u8_typed buf (p + 1) = 48 →
      pdf_checked_get_u8_typed buf (p + 2) = 48 →
      pdf_checked_name_step_byte_typed buf p lim = -1) ∧
    -- Exact token boundary: `match-name-loop` at rem=0 returns `false` when next byte is non-separator (e.g. `/EncryptFoo`)!
    (p < lim →
      pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf p) = false →
      pdf_checked_match_name_loop_typed buf p lim 3 7 0 (by omega) = false) ∧
    (∀ (hss : 0 ≤ pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim)
       (hmo : 0 < mo),
     let subs_start := pdf_checked_xref_header_after_typed buf (pos + cur_xref) cur_lim
     let tr_pos := pdf_checked_scan_xref_subs_loop_typed buf subs_start cur_lim (hdr_abs - pos + 9) cur_xref mo 0 0 mo mo (by omega)
     0 ≤ tr_pos →
     let stats := pdf_checked_xref_stats_loop_typed buf subs_start cur_lim 0 0 mo (by omega)
     let max_end := Int.fdiv stats 1000001
     let dict_open := pdf_checked_skip_ws_typed buf (tr_pos + 7) cur_lim
     let dstart := dict_open + 2
     pdf_checked_match_b2_p_typed buf dict_open cur_lim 60 60 = true →
     let dend := pdf_checked_find_dict_end_typed buf dstart cur_lim
     0 ≤ dend →
     pdf_checked_find_trailer_key_typed buf dstart dend 5 = -1 →
     let sz_pos := pdf_checked_find_trailer_key_typed buf dstart dend 1
     0 ≤ sz_pos →
     let sz := pdf_checked_parse_uint_typed buf (pdf_checked_skip_ws_comments_typed buf sz_pos dend) dend
     1 ≤ sz → sz ≤ mo → max_end ≤ sz →
     let root_pos := pdf_checked_find_trailer_key_typed buf dstart dend 4
     root_pos ≠ -2 → root_pos ≠ -3 →
     let prev_pos := pdf_checked_find_trailer_key_typed buf dstart dend 2
     prev_pos ≠ -3 →
     (sec ≠ 0 ∨ 0 ≤ prev_pos ∨ max_end = sz) →
     pdf_checked_flag_set_p_typed flags 2 = true →
     (0 ≤ pdf_checked_find_trailer_key_typed buf dstart dend 3 ∨
      pdf_checked_find_trailer_key_typed buf dstart dend 3 = -3) →
     pdf_checked_validate_chain_step_typed buf pos avail hdr_abs eof_abs cur_lim flags mo ms
       primary_xref cur_xref sec psize rn rg roff tot mt =
       pdf_checked_meta_fail_typed mt (-9)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlim h35 h55 h57
    constructor
    · unfold pdf_checked_name_step_byte_typed; dsimp only
      simp only [show ¬ (p ≥ lim) by omega, h35, show pdf_checked_pdf_sep_p_typed 35 = false by decide,
                 Bool.false_eq_true, show ¬ (lim - p < 3) by omega, h55, h57,
                 show pdf_checked_hex_val_typed 55 = 7 by decide,
                 show pdf_checked_hex_val_typed 57 = 9 by decide, ↓reduceDIte]; decide
    · unfold pdf_checked_name_step_next_typed; simp only [h35, ↓reduceDIte]
  · intro hlim h35 h48a h48b
    unfold pdf_checked_name_step_byte_typed; dsimp only
    simp only [show ¬ (p ≥ lim) by omega, h35, show pdf_checked_pdf_sep_p_typed 35 = false by decide,
               Bool.false_eq_true, show ¬ (lim - p < 3) by omega, h48a, h48b,
               show pdf_checked_hex_val_typed 48 = 0 by decide, ↓reduceDIte]; decide
  · intro hlt hnosep
    unfold pdf_checked_match_name_loop_typed pdf_checked_sep_at_or_end_p_typed
    simp only [show (0 : Int) ≤ 0 by omega, show ¬ (p ≥ lim) by omega, hnosep, ↓reduceDIte]
  · intro hss hmo subs_start tr_pos htr stats max_end dict_open dstart hdm dend hdend hxstm sz_pos hszp
      sz hsz1 hszm hme root_pos hrn2 hrn3 prev_pos hpn3 hprim hf2 henc
    unfold pdf_checked_validate_chain_step_typed
    dsimp only
    let enc_pos := pdf_checked_find_trailer_key_typed buf dstart dend 3
    have hss' : ¬ (subs_start < 0) := by omega
    have hmo' : ¬ (mo ≤ 0) := by omega
    have htr' : ¬ (tr_pos < 0) := by omega
    have hdend' : ¬ (dend < 0) := by omega
    have hx1 : (decide (pdf_checked_find_trailer_key_typed buf dstart dend 5 ≥ 0) ||
                decide (pdf_checked_find_trailer_key_typed buf dstart dend 5 = -3)) = false := by
      rw [hxstm]; decide
    have hx2 : ¬ (pdf_checked_find_trailer_key_typed buf dstart dend 5 = -2) := by rw [hxstm]; omega
    have hszp' : ¬ (sz_pos < 0) := by omega
    have hsz_ok : ((((((decide (sz_pos = -2) || decide (sz_pos = -3)) || decide (root_pos = -2)) ||
        decide (root_pos = -3)) || decide (sz < 1)) || decide (sz > mo)) ||
        decide (Int.fdiv stats 1000001 > sz)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hprim_ok : (((decide (sec = 0)) && (!(decide (prev_pos ≥ 0)))) &&
        (!(decide (Int.fdiv stats 1000001 = sz)))) = false := by
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    have henc_hit : ((pdf_checked_flag_set_p_typed flags 2) &&
        (decide (enc_pos ≥ 0) || decide (enc_pos = -3))) = true := by
      simp only [hf2, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; omega
    dsimp only [subs_start, tr_pos, stats, max_end, dict_open, dstart, dend, sz_pos, sz, root_pos,
      prev_pos, enc_pos] at hss' hmo' htr' hdend' hx1 hx2 hszp' hpn3 hsz_ok hprim_ok henc_hit hdm
    simp only [hss', hmo', htr', hdm, hdend', hx1, hx2, hszp', hpn3, hsz_ok, hprim_ok, henc_hit,
               Bool.false_eq_true, ↓reduceDIte]

/-- Theorem 13: Universal active-content policy (`-10`) for ALL 9 tokens (`/JavaScript`, `/JS`, `/Launch`, `/OpenAction`, `/AA`, `/SubmitForm`, `/ImportData`, `/RichMedia`, `/EmbeddedFile`) with `#HH` decoding, `/JSTest` delimiter boundary, and lexical skipping (`%` comments, `(...)` strings, `<...>` hex strings). -/
theorem pdf_active_content_policy_rc_neg10_universal (buf mt : List Int)
    (p e pos avail hdr_abs eof_abs flags primary_xref nsecs psize rn rg roff tot : Int) :
    (0 ≤ roff →
      pdf_checked_check_obj_header_p_typed buf (pos + roff) eof_abs rn rg = true →
      pdf_checked_flag_set_p_typed flags 4 = true →
      pdf_checked_scan_active_typed buf hdr_abs (pos + avail) = true →
      pdf_checked_finish_chain_typed buf pos avail hdr_abs eof_abs flags primary_xref
        nsecs psize rn rg roff tot mt =
        pdf_checked_meta_fail_typed mt (-10)) ∧
    -- All 9 active tokens recognized by `active-name-at?` when `match-name-id?` succeeds:
    (pdf_checked_name_step_byte_typed buf p e = 74 →
      (pdf_checked_match_name_id_p_typed buf p e 10 = true ∨
       pdf_checked_match_name_id_p_typed buf p e 11 = true) →
      pdf_checked_active_name_at_p_typed buf p e = true) ∧
    (pdf_checked_name_step_byte_typed buf p e = 76 →
      pdf_checked_match_name_id_p_typed buf p e 12 = true →
      pdf_checked_active_name_at_p_typed buf p e = true) ∧
    (pdf_checked_name_step_byte_typed buf p e = 79 →
      pdf_checked_match_name_id_p_typed buf p e 13 = true →
      pdf_checked_active_name_at_p_typed buf p e = true) ∧
    (pdf_checked_name_step_byte_typed buf p e = 65 →
      pdf_checked_match_name_id_p_typed buf p e 14 = true →
      pdf_checked_active_name_at_p_typed buf p e = true) ∧
    (pdf_checked_name_step_byte_typed buf p e = 83 →
      pdf_checked_match_name_id_p_typed buf p e 15 = true →
      pdf_checked_active_name_at_p_typed buf p e = true) ∧
    (pdf_checked_name_step_byte_typed buf p e = 73 →
      pdf_checked_match_name_id_p_typed buf p e 16 = true →
      pdf_checked_active_name_at_p_typed buf p e = true) ∧
    (pdf_checked_name_step_byte_typed buf p e = 82 →
      pdf_checked_match_name_id_p_typed buf p e 17 = true →
      pdf_checked_active_name_at_p_typed buf p e = true) ∧
    (pdf_checked_name_step_byte_typed buf p e = 69 →
      pdf_checked_match_name_id_p_typed buf p e 18 = true →
      pdf_checked_active_name_at_p_typed buf p e = true) ∧
    -- All 9 target name tables exact (kills any byte typo in `name-target-byte` / `name-target-len`!):
    (pdf_checked_name_target_len_typed 10 = 10 ∧ pdf_checked_name_target_byte_typed 10 9 = 116 ∧
     pdf_checked_name_target_len_typed 11 = 2 ∧ pdf_checked_name_target_byte_typed 11 1 = 83 ∧
     pdf_checked_name_target_len_typed 12 = 6 ∧ pdf_checked_name_target_byte_typed 12 5 = 104 ∧
     pdf_checked_name_target_len_typed 13 = 10 ∧ pdf_checked_name_target_byte_typed 13 9 = 110 ∧
     pdf_checked_name_target_len_typed 14 = 2 ∧ pdf_checked_name_target_byte_typed 14 1 = 65 ∧
     pdf_checked_name_target_len_typed 15 = 10 ∧ pdf_checked_name_target_byte_typed 15 9 = 109 ∧
     pdf_checked_name_target_len_typed 16 = 10 ∧ pdf_checked_name_target_byte_typed 16 9 = 97 ∧
     pdf_checked_name_target_len_typed 17 = 9 ∧ pdf_checked_name_target_byte_typed 17 8 = 97 ∧
     pdf_checked_name_target_len_typed 18 = 12 ∧ pdf_checked_name_target_byte_typed 18 11 = 101) ∧
    -- Delimiter boundary: `/JSTest` (`p` at `'J'`, `p+1` at `'S'`, `p+2` non-sep) is NOT flagged!
    (p + 2 < e → pdf_checked_get_u8_typed buf p = 74 →
      pdf_checked_get_u8_typed buf (p + 1) = 83 →
      pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p + 2)) = false →
      pdf_checked_active_name_at_p_typed buf p e = false) ∧
    -- CR-terminated `%` comment: `skip-comment-loop` stops immediately at CR (13) or LF (10)!
    (∀ (rem : Int) (hr : 0 < rem),
      p < e → (pdf_checked_get_u8_typed buf p = 10 ∨ pdf_checked_get_u8_typed buf p = 13) →
      pdf_checked_skip_comment_loop_typed buf p e rem (by omega) = p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · intro hge hobj hf4 hact
    unfold pdf_checked_finish_chain_typed
    simp only [show ¬ (roff < 0) by omega, hobj, Bool.not_true, Bool.false_eq_true, hf4, hact, ↓reduceDIte]
  · intro hb0 hm
    unfold pdf_checked_active_name_at_p_typed; rw [hb0]
    simp only [show (74 : Int) = 74 by rfl, ↓reduceDIte]
    rcases hm with h10 | h11
    · simp only [h10, ↓reduceDIte]
    · by_cases h10 : pdf_checked_match_name_id_p_typed buf p e 10 = true
      · simp only [h10, ↓reduceDIte]
      · simp only [h10, h11, Bool.false_eq_true, ↓reduceDIte]
  · intro hb0 hm; unfold pdf_checked_active_name_at_p_typed; rw [hb0]; simp only [show ¬ ((76 : Int) = 74) by omega, show (76 : Int) = 76 by rfl, hm, ↓reduceDIte]
  · intro hb0 hm; unfold pdf_checked_active_name_at_p_typed; rw [hb0]; simp only [show ¬ ((79 : Int) = 74) by omega, show ¬ ((79 : Int) = 76) by omega, show (79 : Int) = 79 by rfl, hm, ↓reduceDIte]
  · intro hb0 hm; unfold pdf_checked_active_name_at_p_typed; rw [hb0]; simp only [show ¬ ((65 : Int) = 74) by omega, show ¬ ((65 : Int) = 76) by omega, show ¬ ((65 : Int) = 79) by omega, show (65 : Int) = 65 by rfl, hm, ↓reduceDIte]
  · intro hb0 hm; unfold pdf_checked_active_name_at_p_typed; rw [hb0]; simp only [show ¬ ((83 : Int) = 74) by omega, show ¬ ((83 : Int) = 76) by omega, show ¬ ((83 : Int) = 79) by omega, show ¬ ((83 : Int) = 65) by omega, show (83 : Int) = 83 by rfl, hm, ↓reduceDIte]
  · intro hb0 hm; unfold pdf_checked_active_name_at_p_typed; rw [hb0]; simp only [show ¬ ((73 : Int) = 74) by omega, show ¬ ((73 : Int) = 76) by omega, show ¬ ((73 : Int) = 79) by omega, show ¬ ((73 : Int) = 65) by omega, show ¬ ((73 : Int) = 83) by omega, show (73 : Int) = 73 by rfl, hm, ↓reduceDIte]
  · intro hb0 hm; unfold pdf_checked_active_name_at_p_typed; rw [hb0]; simp only [show ¬ ((82 : Int) = 74) by omega, show ¬ ((82 : Int) = 76) by omega, show ¬ ((82 : Int) = 79) by omega, show ¬ ((82 : Int) = 65) by omega, show ¬ ((82 : Int) = 83) by omega, show ¬ ((82 : Int) = 73) by omega, show (82 : Int) = 82 by rfl, hm, ↓reduceDIte]
  · intro hb0 hm; unfold pdf_checked_active_name_at_p_typed; rw [hb0]; simp only [show ¬ ((69 : Int) = 74) by omega, show ¬ ((69 : Int) = 76) by omega, show ¬ ((69 : Int) = 79) by omega, show ¬ ((69 : Int) = 65) by omega, show ¬ ((69 : Int) = 83) by omega, show ¬ ((69 : Int) = 73) by omega, show ¬ ((69 : Int) = 82) by omega, show (69 : Int) = 69 by rfl, hm, ↓reduceDIte]
  · intro hlt hb0 hb1 hnosep
    have hs0 : pdf_checked_name_step_byte_typed buf p e = 74 := by
      unfold pdf_checked_name_step_byte_typed; simp only [show ¬ (p ≥ e) by omega, hb0, show pdf_checked_pdf_sep_p_typed 74 = false by decide, show ¬ ((74 : Int) = 35) by omega, Bool.false_eq_true, ↓reduceDIte]
    have hn0 : pdf_checked_name_step_next_typed buf p = p + 1 := by
      unfold pdf_checked_name_step_next_typed; simp only [hb0, show ¬ ((74 : Int) = 35) by omega, ↓reduceDIte]
    have hs1 : pdf_checked_name_step_byte_typed buf (p + 1) e = 83 := by
      unfold pdf_checked_name_step_byte_typed; simp only [show ¬ (p + 1 ≥ e) by omega, hb1, show pdf_checked_pdf_sep_p_typed 83 = false by decide, show ¬ ((83 : Int) = 35) by omega, Bool.false_eq_true, ↓reduceDIte]
    have hn1 : pdf_checked_name_step_next_typed buf (p + 1) = p + 2 := by
      unfold pdf_checked_name_step_next_typed; simp only [hb1, show ¬ ((83 : Int) = 35) by omega, ↓reduceDIte]; omega
    have hm10 : pdf_checked_match_name_id_p_typed buf p e 10 = false := by
      unfold pdf_checked_match_name_id_p_typed
      simp only [show pdf_checked_name_target_len_typed 10 = 10 by decide, show ¬ ((10 : Int) ≤ 0) by omega, ↓reduceDIte]
      unfold pdf_checked_match_name_loop_typed
      simp only [show ¬ ((10 : Int) ≤ 0) by omega, hs0, show pdf_checked_name_target_byte_typed 10 0 = 74 by decide, hn0, ↓reduceDIte]
      unfold pdf_checked_match_name_loop_typed
      simp only [show ¬ ((10 : Int) - 1 ≤ 0) by omega, hs1, show pdf_checked_name_target_byte_typed 10 (0 + 1) = 97 by decide, show ¬ ((83 : Int) = 97) by omega, ↓reduceDIte]
    have hm11 : pdf_checked_match_name_id_p_typed buf p e 11 = false := by
      unfold pdf_checked_match_name_id_p_typed
      simp only [show pdf_checked_name_target_len_typed 11 = 2 by decide, show ¬ ((2 : Int) ≤ 0) by omega, ↓reduceDIte]
      unfold pdf_checked_match_name_loop_typed
      simp only [show ¬ ((2 : Int) ≤ 0) by omega, hs0, show pdf_checked_name_target_byte_typed 11 0 = 74 by decide, hn0, ↓reduceDIte]
      unfold pdf_checked_match_name_loop_typed
      simp only [show ¬ ((2 : Int) - 1 ≤ 0) by omega, hs1, show pdf_checked_name_target_byte_typed 11 (0 + 1) = 83 by decide, hn1, ↓reduceDIte]
      unfold pdf_checked_match_name_loop_typed pdf_checked_sep_at_or_end_p_typed
      simp only [show ((2 : Int) - 1 - 1) ≤ 0 by omega, show ¬ (p + 2 ≥ e) by omega, hnosep, ↓reduceDIte]
    unfold pdf_checked_active_name_at_p_typed
    simp only [hs0, show (74 : Int) = 74 by rfl, hm10, hm11, Bool.false_eq_true, ↓reduceDIte]
  · intro rem hr hpe heol
    unfold pdf_checked_skip_comment_loop_typed
    simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ e) by omega, ↓reduceDIte]
    rcases heol with h10 | h13
    · simp only [h10, decide_true, Bool.true_or, ↓reduceDIte]
    · simp only [h13, decide_true, Bool.or_true, ↓reduceDIte]

/-- Theorem 14: Universal `finish-chain` success path writes all 10 metadata slots cleanly regardless of dirty input `mt`. -/
theorem pdf_validate_into_success_slots_universal (buf mt : List Int)
    (pos avail hdr_abs eof_abs flags primary_xref nsecs psize rn rg roff tot : Int)
    (hge : 10 ≤ aI64VecLenTyped mt) (hroff : 0 ≤ roff)
    (hobj : pdf_checked_check_obj_header_p_typed buf (pos + roff) eof_abs rn rg = true)
    (hact : pdf_checked_flag_set_p_typed flags 4 = false ∨
            pdf_checked_scan_active_typed buf hdr_abs (pos + avail) = false) :
    let out := pdf_checked_finish_chain_typed buf pos avail hdr_abs eof_abs flags primary_xref
                 nsecs psize rn rg roff tot mt
    pdf_checked_pdf_meta_rc_typed out = avail ∧
    aI64VecRefTyped out 0 = avail ∧
    aI64VecRefTyped out 1 = pdf_checked_get_u8_typed buf (hdr_abs + 5) - 48 ∧
    aI64VecRefTyped out 2 = pdf_checked_get_u8_typed buf (hdr_abs + 7) - 48 ∧
    aI64VecRefTyped out 3 = hdr_abs - pos ∧
    aI64VecRefTyped out 4 = primary_xref ∧
    aI64VecRefTyped out 5 = nsecs ∧
    aI64VecRefTyped out 6 = psize ∧
    aI64VecRefTyped out 7 = rn ∧
    aI64VecRefTyped out 8 = tot ∧
    aI64VecRefTyped out 9 = flags := by
  have heq : pdf_checked_finish_chain_typed buf pos avail hdr_abs eof_abs flags primary_xref
      nsecs psize rn rg roff tot mt =
      pdf_checked_meta_write_typed mt avail
        (pdf_checked_get_u8_typed buf (hdr_abs + 5) - 48)
        (pdf_checked_get_u8_typed buf (hdr_abs + 7) - 48)
        (hdr_abs - pos) primary_xref nsecs psize rn tot flags := by
    unfold pdf_checked_finish_chain_typed
    simp only [show ¬ (roff < 0) by omega, hobj, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    rcases hact with hf4 | hsa
    · simp only [hf4, Bool.false_eq_true, ↓reduceDIte]
    · by_cases hf4 : pdf_checked_flag_set_p_typed flags 4 = true
      · simp only [hf4, hsa, Bool.false_eq_true, ↓reduceDIte]
      · simp only [hf4, Bool.false_eq_true, ↓reduceDIte]
  dsimp only
  rw [heq]
  refine ⟨meta_write_rc mt hge _ _ _ _ _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]; rfl

/-- Theorem 15: Universal `pdf-validate` and `pdf-valid?` wrapper equivalence. -/
theorem pdf_validate_and_valid_p_equivalence_universal (buf : List Int)
    (pos e flags mo ms mb : Int) :
    pdf_checked_pdf_validate_typed buf pos e flags mo ms mb =
      pdf_checked_pdf_meta_rc_typed
        (pdf_checked_pdf_validate_into_typed buf pos e flags mo ms mb
          pdf_checked_pdf_meta_new_typed) ∧
    pdf_checked_pdf_valid_p_typed buf pos e flags mo ms mb =
      decide (pdf_checked_pdf_validate_typed buf pos e flags mo ms mb > 0) ∧
    (pdf_checked_pdf_valid_p_typed buf pos e flags mo ms mb = true ↔
      0 < pdf_checked_pdf_validate_typed buf pos e flags mo ms mb) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold pdf_checked_pdf_valid_p_typed
  simp only [decide_eq_true_eq]

/-- Theorem 16: Complete `pdf-err-msg` mapping for all 12 error codes `-1..-12` plus universal fallback. -/
theorem pdf_err_msg_complete_universal (r : Int) :
    pdf_checked_pdf_err_msg_typed (-1) = ([112, 100, 102, 58, 32, 98, 97, 100, 32, 97, 114, 103, 115, 47, 98, 111, 117, 110, 100, 115, 47, 102, 108, 97, 103, 115, 47, 99, 97, 112, 115, 32, 111, 114, 32, 117, 110, 100, 101, 114, 115, 105, 122, 101, 100, 32, 109, 101, 116, 97] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-2) = ([112, 100, 102, 58, 32, 116, 114, 117, 110, 99, 97, 116, 101, 100, 44, 32, 111, 118, 101, 114, 115, 105, 122, 101, 100, 44, 32, 111, 114, 32, 105, 110, 118, 97, 108, 105, 100, 32, 37, 80, 68, 70, 45, 77, 46, 109, 32, 104, 101, 97, 100, 101, 114] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-3) = ([112, 100, 102, 58, 32, 109, 105, 115, 115, 105, 110, 103, 32, 111, 114, 32, 105, 110, 118, 97, 108, 105, 100, 32, 37, 37, 69, 79, 70, 32, 109, 97, 114, 107, 101, 114] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-4) = ([112, 100, 102, 58, 32, 109, 105, 115, 115, 105, 110, 103, 44, 32, 105, 110, 118, 97, 108, 105, 100, 44, 32, 111, 114, 32, 111, 117, 116, 45, 111, 102, 45, 114, 97, 110, 103, 101, 32, 115, 116, 97, 114, 116, 120, 114, 101, 102, 32, 111, 102, 102, 115, 101, 116] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-5) = ([112, 100, 102, 58, 32, 105, 110, 118, 97, 108, 105, 100, 32, 99, 108, 97, 115, 115, 105, 99, 32, 120, 114, 101, 102, 32, 116, 97, 98, 108, 101, 44, 32, 50, 48, 45, 98, 121, 116, 101, 32, 101, 110, 116, 114, 121, 44, 32, 111, 114, 32, 117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 47, 88, 82, 101, 102, 83, 116, 109] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-6) = ([112, 100, 102, 58, 32, 109, 105, 115, 115, 105, 110, 103, 32, 111, 114, 32, 109, 97, 108, 102, 111, 114, 109, 101, 100, 32, 116, 114, 97, 105, 108, 101, 114, 32, 100, 105, 99, 116, 105, 111, 110, 97, 114, 121, 44, 32, 47, 83, 105, 122, 101, 44, 32, 111, 114, 32, 47, 82, 111, 111, 116] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-7) = ([112, 100, 102, 58, 32, 47, 82, 111, 111, 116, 32, 120, 114, 101, 102, 32, 101, 110, 116, 114, 121, 32, 105, 110, 118, 97, 108, 105, 100, 32, 111, 114, 32, 111, 98, 106, 101, 99, 116, 32, 104, 101, 97, 100, 101, 114, 32, 109, 105, 115, 109, 97, 116, 99, 104] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-8) = ([112, 100, 102, 58, 32, 47, 80, 114, 101, 118, 32, 105, 110, 99, 114, 101, 109, 101, 110, 116, 97, 108, 32, 117, 112, 100, 97, 116, 101, 32, 99, 104, 97, 105, 110, 32, 118, 105, 111, 108, 97, 116, 105, 111, 110, 32, 111, 114, 32, 99, 121, 99, 108, 101] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-9) = ([112, 100, 102, 58, 32, 47, 69, 110, 99, 114, 121, 112, 116, 32, 100, 105, 99, 116, 105, 111, 110, 97, 114, 121, 32, 102, 111, 114, 98, 105, 100, 100, 101, 110, 32, 98, 121, 32, 112, 111, 108, 105, 99, 121] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-10) = ([112, 100, 102, 58, 32, 97, 99, 116, 105, 118, 101, 45, 99, 111, 110, 116, 101, 110, 116, 32, 110, 97, 109, 101, 32, 116, 111, 107, 101, 110, 32, 102, 111, 114, 98, 105, 100, 100, 101, 110, 32, 98, 121, 32, 112, 111, 108, 105, 99, 121] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-11) = ([112, 100, 102, 58, 32, 117, 110, 101, 120, 112, 101, 99, 116, 101, 100, 32, 116, 114, 97, 105, 108, 105, 110, 103, 32, 98, 121, 116, 101, 115, 32, 97, 102, 116, 101, 114, 32, 37, 37, 69, 79, 70] : List UInt8) ∧
    pdf_checked_pdf_err_msg_typed (-12) = ([112, 100, 102, 58, 32, 100, 101, 115, 116, 105, 110, 97, 116, 105, 111, 110, 32, 98, 117, 102, 102, 101, 114, 32, 116, 111, 111, 32, 115, 109, 97, 108, 108] : List UInt8) ∧
    ((r < -12 ∨ -1 < r) → pdf_checked_pdf_err_msg_typed r = ([112, 100, 102, 58, 32, 109, 97, 108, 102, 111, 114, 109, 101, 100] : List UInt8)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro hout
  unfold pdf_checked_pdf_err_msg_typed
  simp only [show ¬ (r = -1) by omega, show ¬ (r = -2) by omega, show ¬ (r = -3) by omega,
             show ¬ (r = -4) by omega, show ¬ (r = -5) by omega, show ¬ (r = -6) by omega,
             show ¬ (r = -7) by omega, show ¬ (r = -8) by omega, show ¬ (r = -9) by omega,
             show ¬ (r = -10) by omega, show ¬ (r = -11) by omega, show ¬ (r = -12) by omega,
             ↓reduceDIte]

/-- Theorem 17: Universal `pdf-encode-minimal-size` (329) and exact `pdf-encode-minimal-check` (`-1`, `-12`, `329`). -/
theorem pdf_encode_minimal_size_and_check_universal (dst_len dst_off : Int) :
    pdf_checked_pdf_encode_minimal_size_typed = 329 ∧
    (pdf_checked_pdf_encode_minimal_check_typed dst_len dst_off = -1 ↔
      dst_len < 0 ∨ dst_off < 0 ∨ dst_len < dst_off) ∧
    (pdf_checked_pdf_encode_minimal_check_typed dst_len dst_off = -12 ↔
      0 ≤ dst_len ∧ 0 ≤ dst_off ∧ dst_off ≤ dst_len ∧ dst_len - dst_off < 329) ∧
    (pdf_checked_pdf_encode_minimal_check_typed dst_len dst_off = 329 ↔
      0 ≤ dst_len ∧ 0 ≤ dst_off ∧ dst_off + 329 ≤ dst_len) := by
  by_cases h1 : dst_len < 0
  · have hv : pdf_checked_pdf_encode_minimal_check_typed dst_len dst_off = -1 := by
      unfold pdf_checked_pdf_encode_minimal_check_typed; simp only [h1, decide_true, Bool.true_or, ↓reduceDIte]
    rw [hv]; exact ⟨rfl, ⟨fun _ => Or.inl h1, fun _ => rfl⟩, ⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
  · by_cases h2 : dst_off < 0
    · have hv : pdf_checked_pdf_encode_minimal_check_typed dst_len dst_off = -1 := by
        unfold pdf_checked_pdf_encode_minimal_check_typed; simp only [h1, h2, decide_false, decide_true, Bool.false_or, Bool.true_or, ↓reduceDIte]
      rw [hv]; exact ⟨rfl, ⟨fun _ => Or.inr (Or.inl h2), fun _ => rfl⟩, ⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
    · by_cases h3 : dst_off > dst_len
      · have hv : pdf_checked_pdf_encode_minimal_check_typed dst_len dst_off = -1 := by
          unfold pdf_checked_pdf_encode_minimal_check_typed; simp only [h1, h2, h3, decide_false, decide_true, Bool.false_or, Bool.or_true, ↓reduceDIte]
        rw [hv]; exact ⟨rfl, ⟨fun _ => Or.inr (Or.inr (by omega)), fun _ => rfl⟩, ⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
      · by_cases h4 : dst_len - dst_off < 329
        · have hv : pdf_checked_pdf_encode_minimal_check_typed dst_len dst_off = -12 := by
            unfold pdf_checked_pdf_encode_minimal_check_typed; simp only [h1, h2, h3, h4, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]
          rw [hv]; exact ⟨rfl, ⟨fun h => by omega, fun h => by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
        · have hv : pdf_checked_pdf_encode_minimal_check_typed dst_len dst_off = 329 := by
            unfold pdf_checked_pdf_encode_minimal_check_typed; simp only [h1, h2, h3, h4, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]
          rw [hv]; exact ⟨rfl, ⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩

/-- Theorem 18: Universal `pdf-encode-minimal-into` leaves `dst` completely untouched on `-1` or `-12`. -/
theorem pdf_encode_minimal_into_error_leaves_dst_untouched_universal (dst : List Int)
    (dst_off : Int) :
    (dst_off < 0 ∨ aU8VecLenTyped dst < dst_off ∨ aU8VecLenTyped dst - dst_off < 329) →
    pdf_checked_pdf_encode_minimal_into_typed dst dst_off = dst := by
  intro herr
  have hbl := u8Len_nonneg dst
  have hchk : pdf_checked_pdf_encode_minimal_check_typed (aU8VecLenTyped dst) dst_off < 329 := by
    have h17 := pdf_encode_minimal_size_and_check_universal (aU8VecLenTyped dst) dst_off
    by_cases hbad : aU8VecLenTyped dst < 0 ∨ dst_off < 0 ∨ aU8VecLenTyped dst < dst_off
    · rw [h17.2.1.mpr hbad]; omega
    · rw [h17.2.2.1.mpr (by omega)]; omega
  unfold pdf_checked_pdf_encode_minimal_into_typed
  simp only [hchk, ↓reduceDIte]

/-- Theorem 19: Universal `pdf-encode-minimal-into` preserves length and leaves prefix/suffix bytes untouched. -/
theorem pdf_encode_minimal_into_preserves_len_and_prefix_suffix_universal (dst : List Int)
    (dst_off j : Int) :
    aU8VecLenTyped (pdf_checked_pdf_encode_minimal_into_typed dst dst_off) = aU8VecLenTyped dst ∧
    (0 ≤ j → (j < dst_off ∨ dst_off + 329 ≤ j) →
      aU8VecRefTyped (pdf_checked_pdf_encode_minimal_into_typed dst dst_off) j =
        aU8VecRefTyped dst j) := by
  constructor
  · unfold pdf_checked_pdf_encode_minimal_into_typed; split
    · rfl
    · dsimp only; rw [put_u8_len]; repeat rw [put_b8_len]
  · intro hj hout
    unfold pdf_checked_pdf_encode_minimal_into_typed; split
    · rfl
    · dsimp only
      rw [put_u8_ref_ne _ _ _ _ hj (by omega)]
      repeat (rw [put_b8_ref_outside _ _ _ _ _ _ _ _ _ _ _ hj (by omega)])

/-! ## Section 3: Concrete Witness Theorems (4 Public Witnesses via Opaque Classical.choose) -/

-- Fast O(n) lexical active-content safety checker for plain non-escaped PDF bodies `[p, eof)`.
private def byteAt (buf : List Int) (i : Nat) : Int :=
  match buf[i]? with | some v => v | none => 0

private def safePlainActiveByte (buf : List Int) (i : Nat) : Bool :=
  let b := byteAt buf i
  (0 ≤ b) && (b < 256) &&
  (b != 35) && (b != 37) && (b != 40) &&
  (b != 60 || byteAt buf (i + 1) == 60 || (i > 0 && byteAt buf (i - 1) == 60 && byteAt buf (i + 1) != 60)) &&
  !(b == 60 && byteAt buf (i + 1) == 60 && byteAt buf (i + 2) == 60) &&
  (if b == 47 then
     let b1 := byteAt buf (i + 1)
     let b2 := byteAt buf (i + 2)
     let b3 := byteAt buf (i + 3)
     if b1 == 74 then (b2 != 97) && (b2 != 83 || !pdf_checked_pdf_sep_p_typed b3)
     else if b1 == 76 then b2 != 97
     else if b1 == 79 then b2 != 112
     else if b1 == 65 then b2 != 65
     else if b1 == 83 then b2 != 117
     else if b1 == 73 then b2 != 109
     else if b1 == 82 then b2 != 105
     else if b1 == 69 then b2 != 109
     else true
   else true)

private theorem get_u8_nat_eq (buf : List Int) (p : Nat) (hp : p < buf.length)
    (h0 : 0 ≤ byteAt buf p) (h1 : byteAt buf p < 256) :
    pdf_checked_get_u8_typed buf (p : Int) = byteAt buf p := by
  unfold byteAt at h0 h1 ⊢
  unfold pdf_checked_get_u8_typed aU8VecLenTyped aU8VecRefTyped
  have hcond : ((decide ((p : Int) ≥ 0)) && (decide ((p : Int) < Int.ofNat buf.length))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
  simp only [hcond, show ¬ ((p : Int) < 0) by omega, ↓reduceDIte, ↓reduceIte, Int.toNat_natCast]
  rw [List.getElem?_eq_getElem hp] at h0 h1 ⊢
  exact Int.emod_eq_of_lt h0 h1

private theorem name_step_byte_no_hash (buf : List Int) (p lim : Int)
    (hlt : p < lim) (hnsep : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf p) = false)
    (hnh : pdf_checked_get_u8_typed buf p ≠ 35) :
    pdf_checked_name_step_byte_typed buf p lim = pdf_checked_get_u8_typed buf p := by
  unfold pdf_checked_name_step_byte_typed; dsimp only
  simp only [show ¬ (p ≥ lim) by omega, hnsep, hnh, Bool.false_eq_true, ↓reduceDIte]

private theorem name_step_next_no_hash (buf : List Int) (p : Int)
    (hnh : pdf_checked_get_u8_typed buf p ≠ 35) :
    pdf_checked_name_step_next_typed buf p = p + 1 := by
  unfold pdf_checked_name_step_next_typed
  simp only [hnh, ↓reduceDIte]

private theorem scan_name_end_loop_bounds (k : Nat) :
    ∀ (buf : List Int) (p eof e rem : Int) (hr : 0 ≤ rem),
      eof - p ≤ (k : Int) → p ≤ eof → eof ≤ e → eof - p ≤ rem →
      (∀ q : Int, p ≤ q → q < eof →
        0 ≤ pdf_checked_get_u8_typed buf q ∧ pdf_checked_get_u8_typed buf q ≠ 35) →
      (eof = e ∨ pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf eof) = true) →
      let r := pdf_checked_scan_name_end_loop_typed buf p e rem hr
      p ≤ r ∧ r ≤ eof ∧
      (∀ q : Int, p ≤ q → q < r → pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf q) = false) := by
  induction k with
  | zero =>
    intro buf p eof e rem hr hle hpe he hrem _ hstop
    have hpeq : p = eof := by omega
    subst hpeq
    dsimp only; unfold pdf_checked_scan_name_end_loop_typed
    by_cases h0 : rem ≤ 0
    · simp only [h0, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
    · rcases hstop with heq | hsep
      · by_cases hge : p ≥ e
        · simp only [h0, hge, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
        · exfalso; omega
      · by_cases hge : p ≥ e
        · simp only [h0, hge, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
        · simp only [h0, hge, hsep, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
  | succ m ih =>
    intro buf p eof e rem hr hle hpe he hrem hno hstop
    by_cases hpeq : p = eof
    · subst hpeq
      dsimp only; unfold pdf_checked_scan_name_end_loop_typed
      by_cases h0 : rem ≤ 0
      · simp only [h0, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
      · rcases hstop with heq | hsep
        · by_cases hge : p ≥ e
          · simp only [h0, hge, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
          · exfalso; omega
        · by_cases hge : p ≥ e
          · simp only [h0, hge, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
          · simp only [h0, hge, hsep, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
    · have hplt : p < eof := by omega
      have h0 : ¬ (rem ≤ 0) := by omega
      have hge : ¬ (p ≥ e) := by omega
      dsimp only; unfold pdf_checked_scan_name_end_loop_typed
      by_cases hsep : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf p) = true
      · simp only [h0, hge, hsep, ↓reduceDIte]; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩
      · have hsep_f : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf p) = false := by
          cases h : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf p)
          · rfl
          · exact absurd h hsep
        have hq := hno p (by omega) hplt
        have hsb := name_step_byte_no_hash buf p e (by omega) hsep_f hq.2
        have hsn := name_step_next_no_hash buf p hq.2
        simp only [h0, hge, hsep_f, Bool.false_eq_true, hsb, show ¬ (pdf_checked_get_u8_typed buf p < 0) by omega,
                   hsn, ↓reduceDIte]
        have hrec := ih buf (p + 1) eof e (rem - 1) (by omega) (by omega) (by omega) he (by omega)
          (fun q hq1 hq2 => hno q (by omega) hq2) hstop
        refine ⟨by omega, hrec.2.1, fun q hq1 hq2 => ?_⟩
        by_cases hqp : q = p
        · subst hqp; exact hsep_f
        · exact hrec.2.2 q (by omega) hq2

private theorem match_name_id_false_of_b1_ne_pos (buf : List Int) (p0 e id want0 want1 : Int)
    (hlt : p0 + 1 < e) (hw1 : 0 ≤ want1)
    (hnh0 : pdf_checked_get_u8_typed buf p0 ≠ 35)
    (hnh1 : pdf_checked_get_u8_typed buf (p0 + 1) ≠ 35)
    (htl : 2 ≤ pdf_checked_name_target_len_typed id)
    (ht0 : pdf_checked_name_target_byte_typed id 0 = want0)
    (ht1 : pdf_checked_name_target_byte_typed id 1 = want1)
    (hne : pdf_checked_get_u8_typed buf (p0 + 1) ≠ want1) :
    pdf_checked_match_name_id_p_typed buf p0 e id = false := by
  unfold pdf_checked_match_name_id_p_typed; dsimp only
  simp only [show ¬ (pdf_checked_name_target_len_typed id ≤ 0) by omega, ↓reduceDIte]
  unfold pdf_checked_match_name_loop_typed
  simp only [show ¬ (pdf_checked_name_target_len_typed id ≤ 0) by omega, ht0, ↓reduceDIte]
  by_cases heq0 : pdf_checked_name_step_byte_typed buf p0 e = want0
  · simp only [heq0, ↓reduceDIte, name_step_next_no_hash buf p0 hnh0]
    unfold pdf_checked_match_name_loop_typed
    simp only [show ¬ (pdf_checked_name_target_len_typed id - 1 ≤ 0) by omega,
               show (0 : Int) + 1 = 1 by rfl, ht1, ↓reduceDIte]
    have hne1 : pdf_checked_name_step_byte_typed buf (p0 + 1) e ≠ want1 := by
      by_cases hs : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p0 + 1)) = true
      · unfold pdf_checked_name_step_byte_typed; dsimp only
        simp only [show ¬ (p0 + 1 ≥ e) by omega, hs, ↓reduceDIte]; omega
      · have hsf : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p0 + 1)) = false := by
          cases h : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p0 + 1))
          · rfl
          · exact absurd h hs
        rw [name_step_byte_no_hash buf (p0 + 1) e hlt hsf hnh1]; exact hne
    simp only [hne1, ↓reduceDIte]
  · simp only [heq0, ↓reduceDIte]

private theorem match_name_id_js_false (buf : List Int) (p0 e : Int)
    (hlt : p0 + 2 < e)
    (hnh0 : pdf_checked_get_u8_typed buf p0 ≠ 35)
    (hnh1 : pdf_checked_get_u8_typed buf (p0 + 1) ≠ 35)
    (hc : pdf_checked_get_u8_typed buf (p0 + 1) ≠ 83 ∨
          pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p0 + 2)) = false) :
    pdf_checked_match_name_id_p_typed buf p0 e 11 = false := by
  rcases hc with hne83 | hnosep
  · exact match_name_id_false_of_b1_ne_pos buf p0 e 11 74 83 (by omega) (by decide) hnh0 hnh1
      (by decide) (by decide) (by decide) hne83
  · unfold pdf_checked_match_name_id_p_typed; dsimp only
    simp only [show pdf_checked_name_target_len_typed 11 = 2 by decide,
               show ¬ ((2 : Int) ≤ 0) by decide, ↓reduceDIte]
    unfold pdf_checked_match_name_loop_typed
    simp only [show ¬ ((2 : Int) ≤ 0) by decide, show pdf_checked_name_target_byte_typed 11 0 = 74 by decide, ↓reduceDIte]
    by_cases h0 : pdf_checked_name_step_byte_typed buf p0 e = 74
    · simp only [h0, name_step_next_no_hash buf p0 hnh0, show (0 : Int) + 1 = 1 by rfl,
                 show (2 : Int) - 1 = 1 by rfl, ↓reduceDIte]
      unfold pdf_checked_match_name_loop_typed
      simp only [show ¬ ((1 : Int) ≤ 0) by decide, show pdf_checked_name_target_byte_typed 11 1 = 83 by decide, ↓reduceDIte]
      by_cases h1 : pdf_checked_name_step_byte_typed buf (p0 + 1) e = 83
      · simp only [h1, name_step_next_no_hash buf (p0 + 1) hnh1, show (1 : Int) - 1 = 0 by rfl, ↓reduceDIte]
        unfold pdf_checked_match_name_loop_typed
        simp only [show (0 : Int) ≤ 0 by decide, ↓reduceDIte]
        unfold pdf_checked_sep_at_or_end_p_typed
        rw [show p0 + 1 + 1 = p0 + 2 by omega]
        simp only [show ¬ (p0 + 2 ≥ e) by omega, hnosep, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]
    · simp only [h0, ↓reduceDIte]

private theorem scan_active_loop_false_range (d : Nat) :
    ∀ (buf : List Int) (p eof : Nat) (rem : Int) (hr : 0 ≤ rem),
      eof - p ≤ d → p ≤ eof → eof + 3 ≤ buf.length →
      (byteAt buf p = 60 → byteAt buf (p + 1) = 60) →
      (∀ i : Nat, p ≤ i → i < eof → safePlainActiveByte buf i = true) →
      (∀ i : Nat, eof ≤ i → i < eof + 3 →
        0 ≤ byteAt buf i ∧ byteAt buf i < 256 ∧ byteAt buf i ≠ 35) →
      byteAt buf eof = 37 →
      (∀ (r : Int) (hr' : 0 ≤ r), pdf_checked_scan_active_loop_typed buf (eof : Int) (buf.length : Int) r hr' = false) →
      pdf_checked_scan_active_loop_typed buf (p : Int) (buf.length : Int) rem hr = false := by
  induction d with
  | zero =>
    intro buf p eof rem hr hd hpe _ _ _ _ _ hend
    have hpeq : p = eof := by omega
    subst hpeq; exact hend rem hr
  | succ m ih =>
    intro buf p eof rem hr hd hpe heof hlt60 hall htail h37 hend
    by_cases hpeq : p = eof
    · subst hpeq; exact hend rem hr
    · have hplt : p < eof := by omega
      unfold pdf_checked_scan_active_loop_typed
      by_cases h0 : rem ≤ 0
      · simp only [h0, ↓reduceDIte]
      · have hge : ¬ ((p : Int) ≥ (buf.length : Int)) := by omega
        have hsp := hall p (by omega) hplt
        have hsp' := hsp
        unfold safePlainActiveByte at hsp'
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hsp'
        have hbp : pdf_checked_get_u8_typed buf (p : Int) = byteAt buf p :=
          get_u8_nat_eq buf p (by omega) hsp'.1.1.1.1.1.1.1 hsp'.1.1.1.1.1.1.2
        simp only [h0, hge, hbp, hsp'.1.1.1.1.2, hsp'.1.1.1.2, ↓reduceDIte]
        by_cases h60 : byteAt buf p = 60
        · have h60b : byteAt buf (p + 1) = 60 := hlt60 h60
          have hp1_bounds : 0 ≤ byteAt buf (p + 1) ∧ byteAt buf (p + 1) < 256 := by omega
          have hbp1 : pdf_checked_get_u8_typed buf ((p : Int) + 1) = 60 := by
            rw [show (p : Int) + 1 = ((p + 1 : Nat) : Int) by omega,
                get_u8_nat_eq buf (p + 1) (by omega) hp1_bounds.1 hp1_bounds.2, h60b]
          have hp2le : p + 2 ≤ eof := by
            cases Nat.lt_or_ge eof (p + 2) with
            | inl hgt =>
              have : p + 1 = eof := by omega
              rw [this, h37] at h60b; omega
            | inr hle => exact hle
          have h60c : byteAt buf (p + 2) ≠ 60 := by
            have := hsp'.1.2
            simp only [h60, h60b, beq_self_eq_true, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at this
            exact this
          simp only [h60, show (p : Int) + 1 < (buf.length : Int) by omega, hbp1, decide_true, ↓reduceDIte]
          rw [show (p : Int) + 2 = ((p + 2 : Nat) : Int) by omega]
          exact ih buf (p + 2) eof (rem - 1) (by omega) (by omega) hp2le heof
            (fun h => absurd h h60c)
            (fun i hi1 hi2 => hall i (by omega) hi2) htail h37 hend
        · simp only [h60, Bool.false_eq_true, ↓reduceDIte]
          by_cases h47 : byteAt buf p = 47
          · simp only [h47, ↓reduceDIte]
            have hact : pdf_checked_active_name_at_p_typed buf ((p : Int) + 1) (buf.length : Int) = false := by
              have hget : ∀ j : Nat, j < eof + 3 → p < j →
                  0 ≤ byteAt buf j ∧ byteAt buf j < 256 ∧ byteAt buf j ≠ 35 := by
                intro j hj1 hj2
                by_cases hje : j < eof
                · have hj := hall j (by omega) hje
                  unfold safePlainActiveByte at hj
                  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hj
                  exact ⟨hj.1.1.1.1.1.1.1, hj.1.1.1.1.1.1.2, hj.1.1.1.1.1.2⟩
                · exact htail j (by omega) hj1
              have hg1 := hget (p + 1) (by omega) (by omega)
              have hg2 := hget (p + 2) (by omega) (by omega)
              have hg3 := hget (p + 3) (by omega) (by omega)
              have hb1 : pdf_checked_get_u8_typed buf ((p : Int) + 1) = byteAt buf (p + 1) := by
                rw [show (p : Int) + 1 = ((p + 1 : Nat) : Int) by omega]
                exact get_u8_nat_eq buf (p + 1) (by omega) hg1.1 hg1.2.1
              have hb2 : pdf_checked_get_u8_typed buf ((p : Int) + 2) = byteAt buf (p + 2) := by
                rw [show (p : Int) + 2 = ((p + 2 : Nat) : Int) by omega]
                exact get_u8_nat_eq buf (p + 2) (by omega) hg2.1 hg2.2.1
              have hb3 : pdf_checked_get_u8_typed buf ((p : Int) + 3) = byteAt buf (p + 3) := by
                rw [show (p : Int) + 3 = ((p + 3 : Nat) : Int) by omega]
                exact get_u8_nat_eq buf (p + 3) (by omega) hg3.1 hg3.2.1
              have hnh1 : pdf_checked_get_u8_typed buf ((p : Int) + 1) ≠ 35 := by rw [hb1]; exact hg1.2.2
              have hnh2 : pdf_checked_get_u8_typed buf ((p : Int) + 1 + 1) ≠ 35 := by
                rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hg2.2.2
              have hchk := hsp'.2
              simp only [h47, beq_self_eq_true, ↓reduceIte] at hchk
              unfold pdf_checked_active_name_at_p_typed; dsimp only
              by_cases hsep1 : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf ((p : Int) + 1)) = true
              · have hsb : pdf_checked_name_step_byte_typed buf ((p : Int) + 1) (buf.length : Int) = -1 := by
                  unfold pdf_checked_name_step_byte_typed; dsimp only
                  simp only [show ¬ ((p : Int) + 1 ≥ (buf.length : Int)) by omega, hsep1, ↓reduceDIte]
                simp only [hsb, show (-1 : Int) ≠ 74 by decide, show (-1 : Int) ≠ 76 by decide,
                           show (-1 : Int) ≠ 79 by decide, show (-1 : Int) ≠ 65 by decide,
                           show (-1 : Int) ≠ 83 by decide, show (-1 : Int) ≠ 73 by decide,
                           show (-1 : Int) ≠ 82 by decide, show (-1 : Int) ≠ 69 by decide, ↓reduceDIte]
              · have hsep1f : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf ((p : Int) + 1)) = false := by
                  cases h : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf ((p : Int) + 1))
                  · rfl
                  · exact absurd h hsep1
                have hsb : pdf_checked_name_step_byte_typed buf ((p : Int) + 1) (buf.length : Int) = byteAt buf (p + 1) := by
                  rw [name_step_byte_no_hash buf ((p : Int) + 1) (buf.length : Int) (by omega) hsep1f hnh1, hb1]
                rw [hsb]
                generalize byteAt buf (p + 1) = c1 at hchk hb1 ⊢
                generalize byteAt buf (p + 2) = c2 at hchk hb2 ⊢
                generalize byteAt buf (p + 3) = c3 at hchk hb3 ⊢
                by_cases h74 : c1 = 74
                · simp only [h74, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true'] at hchk ⊢
                  have h10 := match_name_id_false_of_b1_ne_pos buf ((p : Int) + 1) (buf.length : Int) 10 74 97
                    (by omega) (by decide) hnh1 hnh2 (by decide) (by decide) (by decide)
                    (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hchk.1)
                  have h11 := match_name_id_js_false buf ((p : Int) + 1) (buf.length : Int) (by omega) hnh1 hnh2
                    (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, show (p : Int) + 1 + 2 = (p : Int) + 3 by omega, hb2, hb3]; exact hchk.2)
                  simp only [h10, h11, Bool.false_eq_true, ↓reduceDIte]
                · simp only [h74, show (c1 == 74) = false from beq_false_of_ne h74, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hchk ⊢
                  by_cases h76 : c1 = 76
                  · simp only [h76, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk ⊢
                    simpa only [↓reduceDIte] using match_name_id_false_of_b1_ne_pos buf ((p : Int) + 1) (buf.length : Int) 12 76 97
                      (by omega) (by decide) hnh1 hnh2 (by decide) (by decide) (by decide)
                      (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hchk)
                  · simp only [h76, show (c1 == 76) = false from beq_false_of_ne h76, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hchk ⊢
                    by_cases h79 : c1 = 79
                    · simp only [h79, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk ⊢
                      simpa only [↓reduceDIte] using match_name_id_false_of_b1_ne_pos buf ((p : Int) + 1) (buf.length : Int) 13 79 112
                        (by omega) (by decide) hnh1 hnh2 (by decide) (by decide) (by decide)
                        (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hchk)
                    · simp only [h79, show (c1 == 79) = false from beq_false_of_ne h79, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hchk ⊢
                      by_cases h65 : c1 = 65
                      · simp only [h65, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk ⊢
                        simpa only [↓reduceDIte] using match_name_id_false_of_b1_ne_pos buf ((p : Int) + 1) (buf.length : Int) 14 65 65
                          (by omega) (by decide) hnh1 hnh2 (by decide) (by decide) (by decide)
                          (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hchk)
                      · simp only [h65, show (c1 == 65) = false from beq_false_of_ne h65, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hchk ⊢
                        by_cases h83 : c1 = 83
                        · simp only [h83, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk ⊢
                          simpa only [↓reduceDIte] using match_name_id_false_of_b1_ne_pos buf ((p : Int) + 1) (buf.length : Int) 15 83 117
                            (by omega) (by decide) hnh1 hnh2 (by decide) (by decide) (by decide)
                            (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hchk)
                        · simp only [h83, show (c1 == 83) = false from beq_false_of_ne h83, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hchk ⊢
                          by_cases h73 : c1 = 73
                          · simp only [h73, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk ⊢
                            simpa only [↓reduceDIte] using match_name_id_false_of_b1_ne_pos buf ((p : Int) + 1) (buf.length : Int) 16 73 109
                              (by omega) (by decide) hnh1 hnh2 (by decide) (by decide) (by decide)
                              (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hchk)
                          · simp only [h73, show (c1 == 73) = false from beq_false_of_ne h73, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hchk ⊢
                            by_cases h82 : c1 = 82
                            · simp only [h82, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk ⊢
                              simpa only [↓reduceDIte] using match_name_id_false_of_b1_ne_pos buf ((p : Int) + 1) (buf.length : Int) 17 82 105
                                (by omega) (by decide) hnh1 hnh2 (by decide) (by decide) (by decide)
                                (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hchk)
                            · simp only [h82, show (c1 == 82) = false from beq_false_of_ne h82, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hchk ⊢
                              by_cases h69 : c1 = 69
                              · simp only [h69, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk ⊢
                                simpa only [↓reduceDIte] using match_name_id_false_of_b1_ne_pos buf ((p : Int) + 1) (buf.length : Int) 18 69 109
                                  (by omega) (by decide) hnh1 hnh2 (by decide) (by decide) (by decide)
                                  (by rw [show (p : Int) + 1 + 1 = (p : Int) + 2 by omega, hb2]; exact hchk)
                              · simp only [h69, ↓reduceDIte]
            have hne_bnd : (p : Int) + 1 ≤ pdf_checked_scan_name_end_typed buf ((p : Int) + 1) (buf.length : Int) ∧
                pdf_checked_scan_name_end_typed buf ((p : Int) + 1) (buf.length : Int) ≤ (eof : Int) ∧
                (∀ q : Int, (p : Int) + 1 ≤ q → q < pdf_checked_scan_name_end_typed buf ((p : Int) + 1) (buf.length : Int) →
                  pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf q) = false) := by
              unfold pdf_checked_scan_name_end_typed; dsimp only
              simp only [show ¬ ((buf.length : Int) - ((p : Int) + 1) ≤ 0) by omega, ↓reduceDIte]
              apply scan_name_end_loop_bounds (eof - (p + 1)) buf ((p : Int) + 1) (eof : Int) (buf.length : Int)
                ((buf.length : Int) - ((p : Int) + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
              · intro q hq1 hq2
                have hqn : q = (q.toNat : Int) := by omega
                have hqlt : q.toNat < eof := by omega
                have hj := hall q.toNat (by omega) hqlt
                unfold safePlainActiveByte at hj
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hj
                rw [hqn, get_u8_nat_eq buf q.toNat (by omega) hj.1.1.1.1.1.1.1 hj.1.1.1.1.1.1.2]
                exact ⟨hj.1.1.1.1.1.1.1, hj.1.1.1.1.1.2⟩
              · right
                have hte := htail eof (by omega) (by omega)
                rw [get_u8_nat_eq buf eof (by omega) hte.1 hte.2.1, h37]; decide
            simp only [show ¬ (pdf_checked_scan_name_end_typed buf ((p : Int) + 1) (buf.length : Int) < 0) by omega,
                       hact, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]
            let nend := (pdf_checked_scan_name_end_typed buf ((p : Int) + 1) (buf.length : Int)).toNat
            have hnend_eq : pdf_checked_scan_name_end_typed buf ((p : Int) + 1) (buf.length : Int) = (nend : Int) := by
              omega
            have hnend_60 : byteAt buf nend = 60 → byteAt buf (nend + 1) = 60 := by
              intro hne60
              by_cases hne_lt : nend < eof
              · have hj := hall nend (by omega) hne_lt
                unfold safePlainActiveByte at hj
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hj
                have h60or := hj.1.1.2
                simp only [hne60, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
                           Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h60or
                rcases h60or with h1 | ⟨⟨_, hprev⟩, _⟩
                · exact h1
                · exfalso
                  by_cases hnp1 : nend = p + 1
                  · rw [hnp1] at hprev; simp only [Nat.add_sub_cancel] at hprev; omega
                  · have hprev_nsep := hne_bnd.2.2 ((nend - 1 : Nat) : Int) (by omega) (by omega)
                    have hprev_lt : nend - 1 < eof := by omega
                    have hjp := hall (nend - 1) (by omega) hprev_lt
                    unfold safePlainActiveByte at hjp
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hjp
                    rw [get_u8_nat_eq buf (nend - 1) (by omega) hjp.1.1.1.1.1.1.1 hjp.1.1.1.1.1.1.2, hprev] at hprev_nsep
                    exact absurd hprev_nsep (by decide)
              · have : nend = eof := by omega
                rw [this, h37] at hne60; omega
            have harg : ∀ (x y : Int), x = y →
                pdf_checked_scan_active_loop_typed buf x (buf.length : Int) (rem - 1) (by omega) =
                pdf_checked_scan_active_loop_typed buf y (buf.length : Int) (rem - 1) (by omega) := fun _ _ h => by subst h; rfl
            rw [harg _ _ hnend_eq]
            exact ih buf nend eof (rem - 1) (by omega) (by omega) (by omega) heof
              hnend_60 (fun i hi1 hi2 => hall i (by omega) hi2) htail h37 hend
          · simp only [h47, ↓reduceDIte]
            have hp1_60 : byteAt buf (p + 1) = 60 → byteAt buf (p + 1 + 1) = 60 := by
              intro h1
              by_cases hp1e : p + 1 < eof
              · have hj := hall (p + 1) (by omega) hp1e
                unfold safePlainActiveByte at hj
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hj
                have h60or := hj.1.1.2
                simp only [h1, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
                           Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Nat.add_sub_cancel] at h60or
                rcases h60or with h2 | ⟨⟨_, hprev⟩, _⟩
                · exact h2
                · exact absurd hprev h60
              · have : p + 1 = eof := by omega
                rw [this, h37] at h1; omega
            rw [show (p : Int) + 1 = ((p + 1 : Nat) : Int) by omega]
            exact ih buf (p + 1) eof (rem - 1) (by omega) (by omega) (by omega) heof
              hp1_60 (fun i hi1 hi2 => hall i (by omega) hi2) htail h37 hend

private theorem scan_active_false_pdf_classic (buf : List Int) (eof : Nat)
    (heof : eof + 6 = buf.length) (h9 : 9 ≤ eof)
    (h0_37 : pdf_checked_get_u8_typed buf 0 = 37)
    (hskip0 : pdf_checked_skip_comment_typed buf 1 (buf.length : Int) = 9)
    (hskip_eof : pdf_checked_skip_comment_typed buf ((eof : Int) + 1) (buf.length : Int) = (buf.length : Int))
    (hsafe : (List.range (eof - 9)).all (fun k => safePlainActiveByte buf (9 + k)) = true)
    (h9_60 : byteAt buf 9 ≠ 60)
    (heof37 : byteAt buf eof = 37)
    (htail : decide (0 ≤ byteAt buf eof ∧ byteAt buf eof < 256 ∧ byteAt buf eof ≠ 35 ∧
                     0 ≤ byteAt buf (eof + 1) ∧ byteAt buf (eof + 1) < 256 ∧ byteAt buf (eof + 1) ≠ 35 ∧
                     0 ≤ byteAt buf (eof + 2) ∧ byteAt buf (eof + 2) < 256 ∧ byteAt buf (eof + 2) ≠ 35) = true) :
    pdf_checked_scan_active_typed buf 0 (buf.length : Int) = false := by
  unfold pdf_checked_scan_active_typed
  simp only [show ¬ ((0 : Int) ≥ (buf.length : Int)) by omega,
             show (buf.length : Int) - 0 = (buf.length : Int) by omega, ↓reduceDIte]
  unfold pdf_checked_scan_active_loop_typed
  simp only [show ¬ ((buf.length : Int) ≤ 0) by omega, show ¬ ((0 : Int) ≥ (buf.length : Int)) by omega,
             h0_37, show (0 : Int) + 1 = 1 by rfl, hskip0, ↓reduceDIte]
  simp only [decide_eq_true_eq] at htail
  have htail' : ∀ i : Nat, eof ≤ i → i < eof + 3 →
      0 ≤ byteAt buf i ∧ byteAt buf i < 256 ∧ byteAt buf i ≠ 35 := by
    intro i hi1 hi2
    have : i = eof ∨ i = eof + 1 ∨ i = eof + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨htail.1, htail.2.1, htail.2.2.1⟩
    · exact ⟨htail.2.2.2.1, htail.2.2.2.2.1, htail.2.2.2.2.2.1⟩
    · exact ⟨htail.2.2.2.2.2.2.1, htail.2.2.2.2.2.2.2.1, htail.2.2.2.2.2.2.2.2⟩
  have heof_u8 : pdf_checked_get_u8_typed buf (eof : Int) = 37 := by
    rw [get_u8_nat_eq buf eof (by omega) htail.1 htail.2.1, heof37]
  have hend : ∀ (r : Int) (hr' : 0 ≤ r), pdf_checked_scan_active_loop_typed buf (eof : Int) (buf.length : Int) r hr' = false := by
    intro r hr'
    unfold pdf_checked_scan_active_loop_typed
    by_cases h0 : r ≤ 0
    · simp only [h0, ↓reduceDIte]
    · simp only [h0, show ¬ ((eof : Int) ≥ (buf.length : Int)) by omega, heof_u8, hskip_eof, ↓reduceDIte]
      unfold pdf_checked_scan_active_loop_typed
      by_cases h1 : r - 1 ≤ 0
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, show (buf.length : Int) ≥ (buf.length : Int) by omega, ↓reduceDIte]
  rw [show (9 : Int) = ((9 : Nat) : Int) by rfl]
  apply scan_active_loop_false_range (eof - 9) buf 9 eof ((buf.length : Int) - 1) (by omega)
    (by omega) (by omega) (by omega) (fun h => absurd h h9_60) _ htail' heof37 hend
  intro i hi1 hi2
  rw [List.all_eq_true] at hsafe
  have h1 := hsafe (i - 9) (List.mem_range.mpr (by omega))
  rwa [show 9 + (i - 9) = i by omega] at h1

private theorem scan_active_loop_true_of_plain_hit (k : Nat) :
    ∀ (buf : List Int) (p e rem : Int) (hr : 0 ≤ rem),
      (k : Int) < rem → p + (k : Int) < e →
      (∀ j : Nat, j < k →
        let b := pdf_checked_get_u8_typed buf (p + (j : Int))
        b ≠ 37 ∧ b ≠ 40 ∧ b ≠ 60 ∧ b ≠ 47) →
      pdf_checked_get_u8_typed buf (p + (k : Int)) = 47 →
      pdf_checked_active_name_at_p_typed buf (p + (k : Int) + 1) e = true →
      pdf_checked_scan_active_loop_typed buf p e rem hr = true := by
  induction k with
  | zero =>
    intro buf p e rem hr hkr hpe _ h47 hact
    unfold pdf_checked_scan_active_loop_typed
    simp only [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero] at hkr hpe h47 hact
    simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ e) by omega, h47,
               show ¬ ((47 : Int) = 37) by decide, show ¬ ((47 : Int) = 40) by decide,
               show ¬ ((47 : Int) = 60) by decide, Bool.false_eq_true, hact, ↓reduceDIte]
    split <;> simp only [↓reduceDIte]
  | succ m ih =>
    intro buf p e rem hr hkr hpe hall h47 hact
    unfold pdf_checked_scan_active_loop_typed
    have h0 := hall 0 (by omega)
    simp only [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero] at h0
    simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ e) by omega,
               h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, decide_false, Bool.false_and,
               Bool.false_eq_true, ↓reduceDIte]
    exact ih buf (p + 1) e (rem - 1) (by omega) (by omega) (by omega)
      (fun j hj => by
        have := hall (j + 1) (by omega)
        rwa [show p + 1 + (j : Int) = p + ((j + 1 : Nat) : Int) by omega])
      (by rwa [show p + 1 + (m : Int) = p + ((m + 1 : Nat) : Int) by omega])
      (by rwa [show p + 1 + (m : Int) + 1 = p + ((m + 1 : Nat) : Int) + 1 by omega])

private theorem find_dict_end_loop_plain (n : Nat) :
    ∀ (buf : List Int) (p lim rem : Int) (hr : 0 ≤ rem),
      (n : Int) < rem → p + (n : Int) + 1 < lim →
      (∀ k : Nat, k < n →
        let b := pdf_checked_get_u8_typed buf (p + (k : Int))
        b ≠ 40 ∧ b ≠ 37 ∧ b ≠ 60 ∧ b ≠ 62) →
      pdf_checked_get_u8_typed buf (p + (n : Int)) = 62 →
      pdf_checked_get_u8_typed buf (p + (n : Int) + 1) = 62 →
      pdf_checked_find_dict_end_loop_typed buf p lim 1 rem hr = p + (n : Int) := by
  induction n with
  | zero =>
    intro buf p lim rem hr hnr hlim _ h62a h62b
    unfold pdf_checked_find_dict_end_loop_typed
    simp only [Int.ofNat_zero, Int.add_zero] at hnr hlim h62a h62b ⊢
    simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega, h62a, h62b,
               show ¬ ((62 : Int) = 40) by omega, show ¬ ((62 : Int) = 37) by omega,
               show ¬ ((62 : Int) = 60) by omega, show p + 1 < lim by omega,
               show (1 : Int) ≤ 1 by omega, decide_true, Bool.false_eq_true, ↓reduceDIte]
  | succ m ih =>
    intro buf p lim rem hr hnr hlim hall h62a h62b
    unfold pdf_checked_find_dict_end_loop_typed
    have h0 := hall 0 (by omega)
    simp only [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero] at h0
    simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega,
               h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, Bool.false_eq_true, ↓reduceDIte]
    have hrec := ih buf (p + 1) lim (rem - 1) (by omega) (by omega) (by omega)
      (fun k hk => by
        have hk' := hall (k + 1) (by omega)
        rwa [show p + 1 + (k : Int) = p + ((k + 1 : Nat) : Int) by omega])
      (by rwa [show p + 1 + (m : Int) = p + ((m + 1 : Nat) : Int) by omega])
      (by rwa [show p + 1 + (m : Int) + 1 = p + ((m + 1 : Nat) : Int) + 1 by omega])
    rw [hrec]; omega

private theorem find_dict_end_of_all (buf : List Int) (p lim : Int) (n : Nat)
    (hlim : p + (n : Int) + 1 < lim)
    (hall : (List.range n).all (fun k =>
      let b := pdf_checked_get_u8_typed buf (p + (k : Int))
      !(b == 40) && !(b == 37) && !(b == 60) && !(b == 62)) = true)
    (h62a : pdf_checked_get_u8_typed buf (p + (n : Int)) = 62)
    (h62b : pdf_checked_get_u8_typed buf (p + (n : Int) + 1) = 62) :
    pdf_checked_find_dict_end_typed buf p lim = p + (n : Int) := by
  unfold pdf_checked_find_dict_end_typed
  simp only [show ¬ (p ≥ lim) by omega, ↓reduceDIte]
  apply find_dict_end_loop_plain n buf p lim (lim - p) (by omega) (by omega) hlim _ h62a h62b
  intro k hk
  rw [List.all_eq_true] at hall
  have h1 := hall k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

-- Stepping helpers for `skip_ws_comments` and `find_trailer_key` (2-3 steps per witness dict).
private theorem skip_ws_comments_step_stop (buf : List Int) (p lim rem : Int) (hr : 0 ≤ rem)
    (hnw : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = false)
    (hnc : pdf_checked_get_u8_typed buf p ≠ 37) :
    pdf_checked_skip_ws_comments_loop_typed buf p lim rem hr = p := by
  unfold pdf_checked_skip_ws_comments_loop_typed
  by_cases h0 : rem ≤ 0
  · simp only [h0, ↓reduceDIte]
  · by_cases h1 : p ≥ lim
    · simp only [h0, h1, ↓reduceDIte]
    · simp only [h0, h1, hnw, hnc, Bool.false_eq_true, ↓reduceDIte]

private theorem skip_ws_comments_step_ws (buf : List Int) (p lim rem : Int) (hr : 0 < rem)
    (hlt : p < lim) (hw : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = true) :
    pdf_checked_skip_ws_comments_loop_typed buf p lim rem (by omega) =
      pdf_checked_skip_ws_comments_loop_typed buf (p + 1) lim (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_skip_ws_comments_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega, hw, ↓reduceDIte]

private theorem skip_ws_comments_1 (buf : List Int) (p lim : Int) (hlt : p < lim)
    (h0 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = true)
    (h1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (p + 1)) = false)
    (hnc : pdf_checked_get_u8_typed buf (p + 1) ≠ 37) :
    pdf_checked_skip_ws_comments_typed buf p lim = p + 1 := by
  unfold pdf_checked_skip_ws_comments_typed; dsimp only
  simp only [show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
  rw [skip_ws_comments_step_ws buf p lim (lim - p) (by omega) hlt h0,
      skip_ws_comments_step_stop buf (p + 1) lim (lim - p - 1) (by omega) h1 hnc]

private theorem skip_ws_comments_end1 (buf : List Int) (p lim : Int) (heq : lim - p = 1)
    (h0 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = true) :
    pdf_checked_skip_ws_comments_typed buf p lim = lim := by
  unfold pdf_checked_skip_ws_comments_typed; dsimp only
  simp only [show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
  rw [skip_ws_comments_step_ws buf p lim (lim - p) (by omega) (by omega) h0]
  unfold pdf_checked_skip_ws_comments_loop_typed
  simp only [show lim - p - 1 ≤ 0 by omega, ↓reduceDIte]; omega

private theorem find_trailer_key_step_done (buf : List Int) (p dend kid found rem : Int)
    (hr : 0 ≤ rem) (hd : pdf_checked_skip_ws_comments_typed buf p dend ≥ dend) :
    pdf_checked_find_trailer_key_loop_typed buf p dend kid found rem hr = found := by
  unfold pdf_checked_find_trailer_key_loop_typed
  by_cases h0 : rem ≤ 0
  · simp only [h0, hd, ↓reduceDIte]
  · simp only [h0, hd, ↓reduceDIte]

private theorem find_trailer_key_step_go (buf : List Int) (p dend kid found rem : Int)
    (hr : 0 < rem)
    (p0 kend v0 v1 : Int) (hit : Bool)
    (hp0 : pdf_checked_skip_ws_comments_typed buf p dend = p0) (hp0lt : p0 < dend)
    (h47 : pdf_checked_get_u8_typed buf p0 = 47)
    (hkend : pdf_checked_scan_name_end_typed buf (p0 + 1) dend = kend) (hk0 : 0 ≤ kend)
    (hhit : pdf_checked_match_name_id_p_typed buf (p0 + 1) dend kid = hit)
    (hv0 : pdf_checked_skip_ws_comments_typed buf kend dend = v0) (hv0lt : v0 < dend)
    (hv1 : pdf_checked_skip_pdf_value_typed buf v0 dend = v1) (hv1gt : v0 < v1) (hv10 : 0 ≤ v1)
    (hndup : hit = false ∨ found < 0) :
    pdf_checked_find_trailer_key_loop_typed buf p dend kid found rem (by omega) =
      pdf_checked_find_trailer_key_loop_typed buf v1 dend kid (if hit = true then kend else found) (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_find_trailer_key_loop_typed; dsimp only
  have hdup_f : (hit && decide (found ≥ 0)) = false := by
    rcases hndup with hf | hlt
    · simp only [hf, Bool.false_and]
    · simp only [show decide (found ≥ 0) = false by simp only [decide_eq_false_iff_not]; omega, Bool.and_false]
  simp only [show ¬ (rem ≤ 0) by omega, hp0, show ¬ (p0 ≥ dend) by omega, h47,
             decide_true, Bool.not_true, Bool.false_eq_true, hkend, show ¬ (kend < 0) by omega,
             hhit, hv0, show ¬ (v0 ≥ dend) by omega, hv1,
             show ¬ (v1 < 0) by omega, show ¬ (v1 ≤ v0) by omega, decide_false, Bool.false_or,
             hdup_f, ↓reduceDIte]
  by_cases hh : hit = true <;> simp only [hh, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

-- Fast evaluators for short `termination_by` helpers used in concrete witness proofs.
private theorem skip_comment_loop_of_all (n : Nat) :
    ∀ (buf : List Int) (p lim rem : Int) (hr : 0 ≤ rem),
      (n : Int) < rem → p + (n : Int) < lim →
      (∀ k : Nat, k < n →
        let b := pdf_checked_get_u8_typed buf (p + (k : Int))
        b ≠ 10 ∧ b ≠ 13) →
      (pdf_checked_get_u8_typed buf (p + (n : Int)) = 10 ∨
       pdf_checked_get_u8_typed buf (p + (n : Int)) = 13) →
      pdf_checked_skip_comment_loop_typed buf p lim rem hr = p + (n : Int) + 1 := by
  induction n with
  | zero =>
    intro buf p lim rem hr hnr hlim _ heol
    unfold pdf_checked_skip_comment_loop_typed; dsimp only
    simp only [Int.ofNat_zero, Int.add_zero] at hnr hlim heol ⊢
    have hbo : (decide (pdf_checked_get_u8_typed buf p = 10) || decide (pdf_checked_get_u8_typed buf p = 13)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact heol
    simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega, hbo, ↓reduceDIte]
  | succ m ih =>
    intro buf p lim rem hr hnr hlim hall heol
    unfold pdf_checked_skip_comment_loop_typed; dsimp only
    have h0 := hall 0 (by omega)
    simp only [Int.ofNat_zero, Int.add_zero] at h0
    simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega,
               h0.1, h0.2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]
    have hrec := ih buf (p + 1) lim (rem - 1) (by omega) (by omega) (by omega)
      (fun k hk => by
        have := hall (k + 1) (by omega)
        rwa [show p + 1 + (k : Int) = p + ((k + 1 : Nat) : Int) by omega])
      (by rwa [show p + 1 + (m : Int) = p + ((m + 1 : Nat) : Int) by omega])
    rw [hrec]; omega

private theorem skip_comment_of_all (buf : List Int) (p lim : Int) (n : Nat)
    (hlim : p + (n : Int) < lim)
    (hall : (List.range n).all (fun k =>
      let b := pdf_checked_get_u8_typed buf (p + (k : Int))
      !(b == 10) && !(b == 13)) = true)
    (heol : (pdf_checked_get_u8_typed buf (p + (n : Int)) == 10 ||
             pdf_checked_get_u8_typed buf (p + (n : Int)) == 13) = true) :
    pdf_checked_skip_comment_typed buf p lim = p + (n : Int) + 1 := by
  unfold pdf_checked_skip_comment_typed; dsimp only
  simp only [show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
  apply skip_comment_loop_of_all n buf p lim (lim - p) (by omega) (by omega) hlim
  · intro k hk
    rw [List.all_eq_true] at hall
    have h1 := hall k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h1; exact h1
  · simp only [Bool.or_eq_true, beq_iff_eq] at heol; exact heol

private theorem scan_name_end_loop_plain (n : Nat) :
    ∀ (buf : List Int) (p lim rem : Int) (hr : 0 ≤ rem),
      (n : Int) ≤ rem → p + (n : Int) ≤ lim →
      (∀ k : Nat, k < n →
        let b := pdf_checked_get_u8_typed buf (p + (k : Int))
        pdf_checked_pdf_sep_p_typed b = false ∧ 0 ≤ b ∧ b ≠ 35) →
      (p + (n : Int) = lim ∨ pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p + (n : Int))) = true) →
      pdf_checked_scan_name_end_loop_typed buf p lim rem hr = p + (n : Int) := by
  induction n with
  | zero =>
    intro buf p lim rem hr _ _ _ hstop
    unfold pdf_checked_scan_name_end_loop_typed
    simp only [Int.ofNat_zero, Int.add_zero] at hstop ⊢
    by_cases h0 : rem ≤ 0
    · simp only [h0, ↓reduceDIte]
    · rcases hstop with hge | hsep
      · simp only [h0, show p ≥ lim by omega, ↓reduceDIte]
      · by_cases hge : p ≥ lim
        · simp only [h0, hge, ↓reduceDIte]
        · simp only [h0, hge, hsep, ↓reduceDIte]
  | succ m ih =>
    intro buf p lim rem hr hnr hlim hall hstop
    unfold pdf_checked_scan_name_end_loop_typed
    have h0 := hall 0 (by omega)
    simp only [Int.ofNat_zero, Int.add_zero] at h0
    have hsb := name_step_byte_no_hash buf p lim (by omega) h0.1 h0.2.2
    have hsn := name_step_next_no_hash buf p h0.2.2
    simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega,
               h0.1, Bool.false_eq_true, hsb, show ¬ (pdf_checked_get_u8_typed buf p < 0) by omega,
               hsn, ↓reduceDIte]
    have hrec := ih buf (p + 1) lim (rem - 1) (by omega) (by omega) (by omega)
      (fun k hk => by
        have := hall (k + 1) (by omega)
        rwa [show p + 1 + (k : Int) = p + ((k + 1 : Nat) : Int) by omega])
      (by rwa [show p + 1 + (m : Int) = p + ((m + 1 : Nat) : Int) by omega])
    rw [hrec]; omega

private theorem scan_name_end_of_all (buf : List Int) (p lim : Int) (n : Nat)
    (hlim : p + (n : Int) < lim)
    (hall : (List.range n).all (fun k =>
      let b := pdf_checked_get_u8_typed buf (p + (k : Int))
      !pdf_checked_pdf_sep_p_typed b && decide (0 ≤ b) && !(b == 35)) = true)
    (hsep : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p + (n : Int))) = true) :
    pdf_checked_scan_name_end_typed buf p lim = p + (n : Int) := by
  unfold pdf_checked_scan_name_end_typed; dsimp only
  simp only [show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
  apply scan_name_end_loop_plain n buf p lim (lim - p) (by omega) (by omega) (by omega) _ (Or.inr hsep)
  intro k hk
  rw [List.all_eq_true] at hall
  have h1 := hall k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem match_name_id_false_b0 (buf : List Int) (p lim kid : Int)
    (htl : 0 < pdf_checked_name_target_len_typed kid)
    (hne : pdf_checked_name_step_byte_typed buf p lim ≠ pdf_checked_name_target_byte_typed kid 0) :
    pdf_checked_match_name_id_p_typed buf p lim kid = false := by
  unfold pdf_checked_match_name_id_p_typed; dsimp only
  simp only [show ¬ (pdf_checked_name_target_len_typed kid ≤ 0) by omega, ↓reduceDIte]
  unfold pdf_checked_match_name_loop_typed
  simp only [show ¬ (pdf_checked_name_target_len_typed kid ≤ 0) by omega, hne, ↓reduceDIte]

private theorem match_name_loop_plain (n : Nat) :
    ∀ (buf : List Int) (p lim kid idx : Int),
      p + (n : Int) ≤ lim →
      (∀ k : Nat, k < n →
        let q := p + (k : Int)
        pdf_checked_name_step_byte_typed buf q lim = pdf_checked_name_target_byte_typed kid (idx + (k : Int)) ∧
        pdf_checked_get_u8_typed buf q ≠ 35) →
      pdf_checked_match_name_loop_typed buf p lim kid idx (n : Int) (by omega) =
        pdf_checked_sep_at_or_end_p_typed buf (p + (n : Int)) lim := by
  induction n with
  | zero =>
    intro buf p lim kid idx _ _
    unfold pdf_checked_match_name_loop_typed
    simp only [Int.ofNat_zero, Int.add_zero, show (0 : Int) ≤ 0 by decide, ↓reduceDIte]
  | succ m ih =>
    intro buf p lim kid idx hlim hall
    unfold pdf_checked_match_name_loop_typed
    have h0 := hall 0 (by omega)
    simp only [Int.ofNat_zero, Int.add_zero] at h0
    simp only [show ¬ (((m + 1 : Nat) : Int) ≤ 0) by omega, h0.1,
               name_step_next_no_hash buf p h0.2,
               show (((m + 1 : Nat) : Int) - 1) = (m : Int) by omega, ↓reduceDIte]
    have hrec := ih buf (p + 1) lim kid (idx + 1) (by omega) (fun k hk => by
      have := hall (k + 1) (by omega)
      rwa [show p + 1 + (k : Int) = p + ((k + 1 : Nat) : Int) by omega,
           show idx + 1 + (k : Int) = idx + ((k + 1 : Nat) : Int) by omega])
    rw [hrec, show p + 1 + (m : Int) = p + ((m + 1 : Nat) : Int) by omega]

private theorem match_name_id_plain_of_all (buf : List Int) (p lim kid : Int) (n : Nat)
    (htl : pdf_checked_name_target_len_typed kid = (n : Int)) (hpos : 0 < n)
    (hlim : p + (n : Int) ≤ lim)
    (hall : (List.range n).all (fun k =>
      let q := p + (k : Int)
      (pdf_checked_name_step_byte_typed buf q lim == pdf_checked_name_target_byte_typed kid (k : Int)) &&
      !(pdf_checked_get_u8_typed buf q == 35)) = true) :
    pdf_checked_match_name_id_p_typed buf p lim kid =
      pdf_checked_sep_at_or_end_p_typed buf (p + (n : Int)) lim := by
  unfold pdf_checked_match_name_id_p_typed; dsimp only
  simp only [htl, show ¬ ((n : Int) ≤ 0) by omega, ↓reduceDIte]
  apply match_name_loop_plain n buf p lim kid 0 hlim
  intro k hk
  rw [List.all_eq_true] at hall
  have h1 := hall k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
  rwa [Int.zero_add]

private theorem skip_reg_tok_1 (buf : List Int) (p lim : Int) (hlt : p + 1 < lim)
    (h0 : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf p) = false)
    (h1 : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p + 1)) = true) :
    pdf_checked_skip_reg_tok_typed buf p lim = p + 1 := by
  unfold pdf_checked_skip_reg_tok_typed; dsimp only
  simp only [show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
  unfold pdf_checked_skip_reg_tok_loop_typed
  simp only [show ¬ (lim - p ≤ 0) by omega, show ¬ (p ≥ lim) by omega, h0, Bool.false_eq_true, ↓reduceDIte]
  unfold pdf_checked_skip_reg_tok_loop_typed
  simp only [show ¬ (lim - p - 1 ≤ 0) by omega, show ¬ (p + 1 ≥ lim) by omega, h1, ↓reduceDIte]

private theorem skip_pdf_value_digit1 (buf : List Int) (p lim : Int) (hlt : p + 1 < lim)
    (hd : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf p) = true)
    (hsep1 : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p + 1)) = true)
    (hnd2 : pdf_checked_skip_ws_comments_typed buf (p + 1) lim ≥ lim ∨
            pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (pdf_checked_skip_ws_comments_typed buf (p + 1) lim)) = false) :
    pdf_checked_skip_pdf_value_typed buf p lim = p + 1 := by
  have hb_bounds : 48 ≤ pdf_checked_get_u8_typed buf p ∧ pdf_checked_get_u8_typed buf p ≤ 57 := by
    unfold pdf_checked_digit_p_typed at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd
  have hns0 : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf p) = false := by
    unfold pdf_checked_pdf_sep_p_typed pdf_checked_pdf_ws_p_typed pdf_checked_pdf_delim_p_typed
    simp only [show pdf_checked_get_u8_typed buf p ≠ 0 by omega, show pdf_checked_get_u8_typed buf p ≠ 9 by omega,
               show pdf_checked_get_u8_typed buf p ≠ 10 by omega, show pdf_checked_get_u8_typed buf p ≠ 12 by omega,
               show pdf_checked_get_u8_typed buf p ≠ 13 by omega, show pdf_checked_get_u8_typed buf p ≠ 32 by omega,
               show pdf_checked_get_u8_typed buf p ≠ 40 by omega, show pdf_checked_get_u8_typed buf p ≠ 41 by omega,
               show pdf_checked_get_u8_typed buf p ≠ 60 by omega, show pdf_checked_get_u8_typed buf p ≠ 62 by omega,
               show pdf_checked_get_u8_typed buf p ≠ 91 by omega, show pdf_checked_get_u8_typed buf p ≠ 93 by omega,
               show pdf_checked_get_u8_typed buf p ≠ 123 by omega, show pdf_checked_get_u8_typed buf p ≠ 125 by omega,
               show pdf_checked_get_u8_typed buf p ≠ 47 by omega, show pdf_checked_get_u8_typed buf p ≠ 37 by omega,
               decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]
  unfold pdf_checked_skip_pdf_value_typed; dsimp only
  simp only [show ¬ (p ≥ lim) by omega,
             show pdf_checked_get_u8_typed buf p ≠ 40 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 60 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 91 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 47 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 41 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 62 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 93 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 123 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 125 by omega,
             decide_false, Bool.false_and, Bool.false_or, Bool.false_eq_true,
             skip_reg_tok_1 buf p lim hlt hns0 hsep1,
             show ¬ (p + 1 ≤ p) by omega, hd, Bool.not_true, ↓reduceDIte]
  rcases hnd2 with hge | hnd
  · simp only [show ¬ (pdf_checked_skip_ws_comments_typed buf (p + 1) lim < lim) by omega,
               Bool.false_eq_true, ↓reduceDIte]
  · simp only [hnd, Bool.false_eq_true, ↓reduceDIte]; split <;> simp only [Bool.false_eq_true, ↓reduceDIte]

private theorem skip_pdf_value_ref1 (buf : List Int) (p lim : Int) (hlt : p + 5 < lim)
    (hd0 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf p) = true)
    (hsep1 : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p + 1)) = true)
    (hws1 : pdf_checked_skip_ws_comments_typed buf (p + 1) lim = p + 2)
    (hd2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (p + 2)) = true)
    (hsep3 : pdf_checked_pdf_sep_p_typed (pdf_checked_get_u8_typed buf (p + 3)) = true)
    (hws3 : pdf_checked_skip_ws_comments_typed buf (p + 3) lim = p + 4)
    (hR : pdf_checked_get_u8_typed buf (p + 4) = 82)
    (hsep5 : pdf_checked_sep_at_or_end_p_typed buf (p + 5) lim = true) :
    pdf_checked_skip_pdf_value_typed buf p lim = p + 5 := by
  have hns_of_dig : ∀ b, pdf_checked_digit_p_typed b = true →
      (48 ≤ b ∧ b ≤ 57) ∧ pdf_checked_pdf_sep_p_typed b = false := fun b hd => by
    have hb : 48 ≤ b ∧ b ≤ 57 := by
      unfold pdf_checked_digit_p_typed at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd
    refine ⟨hb, ?_⟩
    unfold pdf_checked_pdf_sep_p_typed pdf_checked_pdf_ws_p_typed pdf_checked_pdf_delim_p_typed
    simp only [show b ≠ 0 by omega, show b ≠ 9 by omega, show b ≠ 10 by omega, show b ≠ 12 by omega,
               show b ≠ 13 by omega, show b ≠ 32 by omega, show b ≠ 40 by omega, show b ≠ 41 by omega,
               show b ≠ 60 by omega, show b ≠ 62 by omega, show b ≠ 91 by omega, show b ≠ 93 by omega,
               show b ≠ 123 by omega, show b ≠ 125 by omega, show b ≠ 47 by omega, show b ≠ 37 by omega,
               decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]
  have ⟨hb0, hns0⟩ := hns_of_dig _ hd0
  have ⟨hb2, hns2⟩ := hns_of_dig _ hd2
  unfold pdf_checked_skip_pdf_value_typed; dsimp only
  simp only [show ¬ (p ≥ lim) by omega,
             show pdf_checked_get_u8_typed buf p ≠ 40 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 60 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 91 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 47 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 41 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 62 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 93 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 123 by omega,
             show pdf_checked_get_u8_typed buf p ≠ 125 by omega,
             decide_false, Bool.false_and, Bool.false_or, Bool.false_eq_true,
             skip_reg_tok_1 buf p lim (by omega) hns0 hsep1,
             show ¬ (p + 1 ≤ p) by omega, hd0, Bool.not_true, hws1,
             show p + 2 < lim by omega, hd2, decide_true, Bool.true_and,
             skip_reg_tok_1 buf (p + 2) lim (by omega) hns2 (by rwa [show p + 2 + 1 = p + 3 by omega]),
             show p + 2 + 1 = p + 3 by omega, hws3,
             show p + 4 < lim by omega, hR, show p + 4 + 1 = p + 5 by omega, hsep5,
             ↓reduceDIte]

-- Helper to evaluate a 2-key trailer dict ` /Size <d> /Root 1 0 R ` (21 bytes) for any kid ∈ {1,2,3,4,5}.
private theorem find_trailer_key_2entry (buf : List Int) (ds dend kid : Int)
    (hds0 : 0 ≤ ds) (hlen : dend - ds = 21)
    (hs0 : pdf_checked_skip_ws_comments_typed buf ds dend = ds + 1)
    (h47a : pdf_checked_get_u8_typed buf (ds + 1) = 47)
    (hke1 : pdf_checked_scan_name_end_typed buf (ds + 2) dend = ds + 6)
    (hv0a : pdf_checked_skip_ws_comments_typed buf (ds + 6) dend = ds + 7)
    (hv1a : pdf_checked_skip_pdf_value_typed buf (ds + 7) dend = ds + 8)
    (hs1 : pdf_checked_skip_ws_comments_typed buf (ds + 8) dend = ds + 9)
    (h47b : pdf_checked_get_u8_typed buf (ds + 9) = 47)
    (hke2 : pdf_checked_scan_name_end_typed buf (ds + 10) dend = ds + 14)
    (hv0b : pdf_checked_skip_ws_comments_typed buf (ds + 14) dend = ds + 15)
    (hv1b : pdf_checked_skip_pdf_value_typed buf (ds + 15) dend = ds + 20)
    (hs2 : pdf_checked_skip_ws_comments_typed buf (ds + 20) dend = dend)
    (hit1 hit2 : Bool)
    (hh1 : pdf_checked_match_name_id_p_typed buf (ds + 2) dend kid = hit1)
    (hh2 : pdf_checked_match_name_id_p_typed buf (ds + 10) dend kid = hit2)
    (hndup : hit1 = false ∨ hit2 = false) :
    pdf_checked_find_trailer_key_typed buf ds dend kid =
      if hit2 = true then ds + 14 else if hit1 = true then ds + 6 else -1 := by
  unfold pdf_checked_find_trailer_key_typed
  simp only [show ¬ (ds ≥ dend) by omega, ↓reduceDIte]
  rw [find_trailer_key_step_go buf ds dend kid (-1) (dend - ds) (by omega)
        (ds + 1) (ds + 6) (ds + 7) (ds + 8) hit1 hs0 (by omega) h47a
        (by rwa [show ds + 1 + 1 = ds + 2 by omega]) (by omega)
        (by rwa [show ds + 1 + 1 = ds + 2 by omega]) hv0a (by omega) hv1a (by omega) (by omega) (Or.inr (by omega)),
      find_trailer_key_step_go buf (ds + 8) dend kid (if hit1 = true then ds + 6 else -1) (dend - ds - 1) (by omega)
        (ds + 9) (ds + 14) (ds + 15) (ds + 20) hit2 hs1 (by omega) h47b
        (by rwa [show ds + 9 + 1 = ds + 10 by omega]) (by omega)
        (by rwa [show ds + 9 + 1 = ds + 10 by omega]) hv0b (by omega) hv1b (by omega) (by omega)
        (by rcases hndup with h1 | h2; exact Or.inr (by simp [h1]); exact Or.inl h2),
      find_trailer_key_step_done buf (ds + 20) dend kid _ _ (by omega) (by rw [hs2]; omega)]

-- Helper to evaluate a 3-key trailer dict ` /Size <d> /Root 1 0 R /<K3> <V3> ` for any kid.
private theorem find_trailer_key_3entry (buf : List Int) (ds dend kid ke3 v0c v1c : Int)
    (hds0 : 0 ≤ ds) (hlen : 22 ≤ dend - ds) (hk3 : ds + 22 ≤ ke3) (hv0 : ke3 < v0c) (hv0lt : v0c < dend)
    (hv1 : v0c < v1c) (hv1le : v1c ≤ dend)
    (hs0 : pdf_checked_skip_ws_comments_typed buf ds dend = ds + 1)
    (h47a : pdf_checked_get_u8_typed buf (ds + 1) = 47)
    (hke1 : pdf_checked_scan_name_end_typed buf (ds + 2) dend = ds + 6)
    (hv0a : pdf_checked_skip_ws_comments_typed buf (ds + 6) dend = ds + 7)
    (hv1a : pdf_checked_skip_pdf_value_typed buf (ds + 7) dend = ds + 8)
    (hs1 : pdf_checked_skip_ws_comments_typed buf (ds + 8) dend = ds + 9)
    (h47b : pdf_checked_get_u8_typed buf (ds + 9) = 47)
    (hke2 : pdf_checked_scan_name_end_typed buf (ds + 10) dend = ds + 14)
    (hv0b : pdf_checked_skip_ws_comments_typed buf (ds + 14) dend = ds + 15)
    (hv1b : pdf_checked_skip_pdf_value_typed buf (ds + 15) dend = ds + 20)
    (hs2 : pdf_checked_skip_ws_comments_typed buf (ds + 20) dend = ds + 21)
    (h47c : pdf_checked_get_u8_typed buf (ds + 21) = 47)
    (hke3 : pdf_checked_scan_name_end_typed buf (ds + 22) dend = ke3)
    (hv0c : pdf_checked_skip_ws_comments_typed buf ke3 dend = v0c)
    (hv1c : pdf_checked_skip_pdf_value_typed buf v0c dend = v1c)
    (hs3 : pdf_checked_skip_ws_comments_typed buf v1c dend = dend)
    (hit1 hit2 hit3 : Bool)
    (hh1 : pdf_checked_match_name_id_p_typed buf (ds + 2) dend kid = hit1)
    (hh2 : pdf_checked_match_name_id_p_typed buf (ds + 10) dend kid = hit2)
    (hh3 : pdf_checked_match_name_id_p_typed buf (ds + 22) dend kid = hit3)
    (hnd12 : hit1 = false ∨ hit2 = false)
    (hnd3 : hit3 = false ∨ (hit1 = false ∧ hit2 = false)) :
    pdf_checked_find_trailer_key_typed buf ds dend kid =
      if hit3 = true then ke3 else if hit2 = true then ds + 14 else if hit1 = true then ds + 6 else -1 := by
  unfold pdf_checked_find_trailer_key_typed
  simp only [show ¬ (ds ≥ dend) by omega, ↓reduceDIte]
  rw [find_trailer_key_step_go buf ds dend kid (-1) (dend - ds) (by omega)
        (ds + 1) (ds + 6) (ds + 7) (ds + 8) hit1 hs0 (by omega) h47a
        (by rwa [show ds + 1 + 1 = ds + 2 by omega]) (by omega)
        (by rwa [show ds + 1 + 1 = ds + 2 by omega]) hv0a (by omega) hv1a (by omega) (by omega) (Or.inr (by omega)),
      find_trailer_key_step_go buf (ds + 8) dend kid (if hit1 = true then ds + 6 else -1) (dend - ds - 1) (by omega)
        (ds + 9) (ds + 14) (ds + 15) (ds + 20) hit2 hs1 (by omega) h47b
        (by rwa [show ds + 9 + 1 = ds + 10 by omega]) (by omega)
        (by rwa [show ds + 9 + 1 = ds + 10 by omega]) hv0b (by omega) hv1b (by omega) (by omega)
        (by rcases hnd12 with h1 | h2; exact Or.inr (by simp [h1]); exact Or.inl h2),
      find_trailer_key_step_go buf (ds + 20) dend kid _ (dend - ds - 1 - 1) (by omega)
        (ds + 21) ke3 v0c v1c hit3 hs2 (by omega) h47c
        (by rwa [show ds + 21 + 1 = ds + 22 by omega]) (by omega)
        (by rwa [show ds + 21 + 1 = ds + 22 by omega]) hv0c hv0lt hv1c hv1 (by omega)
        (by rcases hnd3 with h3 | ⟨h1, h2⟩; exact Or.inl h3; exact Or.inr (by simp [h1, h2])),
      find_trailer_key_step_done buf v1c dend kid _ _ (by omega) (by rw [hs3]; omega)]

-- Instant evaluator for standard 21-byte trailer dict ` /Size <d> /Root 1 0 R `.
private theorem trailer_2key_standard (buf : List Int) (ds dend : Int)
    (hds0 : 0 ≤ ds) (hlen : dend - ds = 21)
    (hws : decide (
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf ds) = true ∧
      pdf_checked_get_u8_typed buf (ds + 1) = 47 ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 6)) = true ∧
      pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (ds + 7)) = true ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 8)) = true ∧
      pdf_checked_get_u8_typed buf (ds + 9) = 47 ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 14)) = true ∧
      pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (ds + 15)) = true ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 16)) = true ∧
      pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (ds + 17)) = true ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 18)) = true ∧
      pdf_checked_get_u8_typed buf (ds + 19) = 82 ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 20)) = true) = true)
    (hsz_all : (List.range 4).all (fun k =>
      let q := ds + 2 + (k : Int)
      let b := pdf_checked_get_u8_typed buf q
      !pdf_checked_pdf_sep_p_typed b && decide (0 ≤ b) && !(b == 35) &&
      (pdf_checked_name_step_byte_typed buf q dend == pdf_checked_name_target_byte_typed 1 (k : Int))) = true)
    (hrt_all : (List.range 4).all (fun k =>
      let q := ds + 10 + (k : Int)
      let b := pdf_checked_get_u8_typed buf q
      !pdf_checked_pdf_sep_p_typed b && decide (0 ≤ b) && !(b == 35) &&
      (pdf_checked_name_step_byte_typed buf q dend == pdf_checked_name_target_byte_typed 4 (k : Int))) = true) :
    pdf_checked_find_trailer_key_typed buf ds dend 5 = -1 ∧
    pdf_checked_find_trailer_key_typed buf ds dend 1 = ds + 6 ∧
    pdf_checked_find_trailer_key_typed buf ds dend 2 = -1 ∧
    pdf_checked_find_trailer_key_typed buf ds dend 3 = -1 ∧
    pdf_checked_find_trailer_key_typed buf ds dend 4 = ds + 14 := by
  simp only [decide_eq_true_eq] at hws
  rcases hws with ⟨hw0, h47a, hw6, hd7, hw8, h47b, hw14, hd15, hw16, hd17, hw18, hR19, hw20⟩
  have hsep_of_ws : ∀ b, pdf_checked_pdf_ws_p_typed b = true → pdf_checked_pdf_sep_p_typed b = true := fun b hw => by
    unfold pdf_checked_pdf_sep_p_typed; simp only [hw, ↓reduceDIte]
  have hnws_of_dig : ∀ b, pdf_checked_digit_p_typed b = true → pdf_checked_pdf_ws_p_typed b = false ∧ b ≠ 37 := fun b hd => by
    unfold pdf_checked_digit_p_typed at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    constructor
    · unfold pdf_checked_pdf_ws_p_typed
      simp only [show b ≠ 0 by omega, show b ≠ 9 by omega, show b ≠ 10 by omega, show b ≠ 12 by omega,
                 show b ≠ 13 by omega, show b ≠ 32 by omega, decide_false, Bool.false_or]
    · omega
  have hs0 : pdf_checked_skip_ws_comments_typed buf ds dend = ds + 1 :=
    skip_ws_comments_1 buf ds dend (by omega) hw0 (by rw [h47a]; decide) (by rw [h47a]; decide)
  have hv0a : pdf_checked_skip_ws_comments_typed buf (ds + 6) dend = ds + 7 := by
    rw [skip_ws_comments_1 buf (ds + 6) dend (by omega) hw6 (by rw [show ds + 6 + 1 = ds + 7 by omega]; exact (hnws_of_dig _ hd7).1)
      (by rw [show ds + 6 + 1 = ds + 7 by omega]; exact (hnws_of_dig _ hd7).2)]; omega
  have hs1 : pdf_checked_skip_ws_comments_typed buf (ds + 8) dend = ds + 9 := by
    rw [skip_ws_comments_1 buf (ds + 8) dend (by omega) hw8
      (by rw [show ds + 8 + 1 = ds + 9 by omega, h47b]; decide)
      (by rw [show ds + 8 + 1 = ds + 9 by omega, h47b]; decide)]; omega
  have hv1a : pdf_checked_skip_pdf_value_typed buf (ds + 7) dend = ds + 8 := by
    have := skip_pdf_value_digit1 buf (ds + 7) dend (by omega) hd7
      (by rw [show ds + 7 + 1 = ds + 8 by omega]; exact hsep_of_ws _ hw8)
      (Or.inr (by rw [show ds + 7 + 1 = ds + 8 by omega, hs1, h47b]; decide))
    omega
  have hv0b : pdf_checked_skip_ws_comments_typed buf (ds + 14) dend = ds + 15 := by
    rw [skip_ws_comments_1 buf (ds + 14) dend (by omega) hw14
      (by rw [show ds + 14 + 1 = ds + 15 by omega]; exact (hnws_of_dig _ hd15).1)
      (by rw [show ds + 14 + 1 = ds + 15 by omega]; exact (hnws_of_dig _ hd15).2)]; omega
  have hws16 : pdf_checked_skip_ws_comments_typed buf (ds + 16) dend = ds + 17 := by
    rw [skip_ws_comments_1 buf (ds + 16) dend (by omega) hw16
      (by rw [show ds + 16 + 1 = ds + 17 by omega]; exact (hnws_of_dig _ hd17).1)
      (by rw [show ds + 16 + 1 = ds + 17 by omega]; exact (hnws_of_dig _ hd17).2)]; omega
  have hws18 : pdf_checked_skip_ws_comments_typed buf (ds + 18) dend = ds + 19 := by
    rw [skip_ws_comments_1 buf (ds + 18) dend (by omega) hw18
      (by rw [show ds + 18 + 1 = ds + 19 by omega, hR19]; decide)
      (by rw [show ds + 18 + 1 = ds + 19 by omega, hR19]; decide)]; omega
  have hv1b : pdf_checked_skip_pdf_value_typed buf (ds + 15) dend = ds + 20 := by
    have := skip_pdf_value_ref1 buf (ds + 15) dend (by omega) hd15
      (by rw [show ds + 15 + 1 = ds + 16 by omega]; exact hsep_of_ws _ hw16)
      (by rw [show ds + 15 + 1 = ds + 16 by omega, show ds + 15 + 2 = ds + 17 by omega]; exact hws16)
      (by rw [show ds + 15 + 2 = ds + 17 by omega]; exact hd17)
      (by rw [show ds + 15 + 3 = ds + 18 by omega]; exact hsep_of_ws _ hw18)
      (by rw [show ds + 15 + 3 = ds + 18 by omega, show ds + 15 + 4 = ds + 19 by omega]; exact hws18)
      (by rw [show ds + 15 + 4 = ds + 19 by omega]; exact hR19)
      (by unfold pdf_checked_sep_at_or_end_p_typed; rw [show ds + 15 + 5 = ds + 20 by omega]; simp only [hsep_of_ws _ hw20]; split <;> rfl)
    omega
  have hs2 : pdf_checked_skip_ws_comments_typed buf (ds + 20) dend = dend :=
    skip_ws_comments_end1 buf (ds + 20) dend (by omega) hw20
  have hke1 : pdf_checked_scan_name_end_typed buf (ds + 2) dend = ds + 6 := by
    have := scan_name_end_of_all buf (ds + 2) dend 4 (by omega)
      (by rw [List.all_eq_true] at hsz_all ⊢; intro k hk; have h := hsz_all k hk; simp only [Bool.and_eq_true] at h ⊢; exact h.1)
      (by rw [show ds + 2 + (4 : Nat) = ds + 6 by omega]; exact hsep_of_ws _ hw6)
    omega
  have hke2 : pdf_checked_scan_name_end_typed buf (ds + 10) dend = ds + 14 := by
    have := scan_name_end_of_all buf (ds + 10) dend 4 (by omega)
      (by rw [List.all_eq_true] at hrt_all ⊢; intro k hk; have h := hrt_all k hk; simp only [Bool.and_eq_true] at h ⊢; exact h.1)
      (by rw [show ds + 10 + (4 : Nat) = ds + 14 by omega]; exact hsep_of_ws _ hw14)
    omega
  have hsz_b0 : pdf_checked_name_step_byte_typed buf (ds + 2) dend = 83 := by
    rw [List.all_eq_true] at hsz_all
    have h0 := hsz_all 0 (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, Int.ofNat_zero, Int.add_zero] at h0
    rw [h0.2]; decide
  have hrt_b0 : pdf_checked_name_step_byte_typed buf (ds + 10) dend = 82 := by
    rw [List.all_eq_true] at hrt_all
    have h0 := hrt_all 0 (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, Int.ofNat_zero, Int.add_zero] at h0
    rw [h0.2]; decide
  have hm1_1 : pdf_checked_match_name_id_p_typed buf (ds + 2) dend 1 = true := by
    rw [match_name_id_plain_of_all buf (ds + 2) dend 1 4 (by decide) (by omega) (by omega)
      (by rw [List.all_eq_true] at hsz_all ⊢; intro k hk; have h := hsz_all k hk; simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.2, h.1.2⟩)]
    unfold pdf_checked_sep_at_or_end_p_typed; rw [show ds + 2 + (4 : Nat) = ds + 6 by omega]; simp only [hsep_of_ws _ hw6]; split <;> rfl
  have hm2_4 : pdf_checked_match_name_id_p_typed buf (ds + 10) dend 4 = true := by
    rw [match_name_id_plain_of_all buf (ds + 10) dend 4 4 (by decide) (by omega) (by omega)
      (by rw [List.all_eq_true] at hrt_all ⊢; intro k hk; have h := hrt_all k hk; simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.2, h.1.2⟩)]
    unfold pdf_checked_sep_at_or_end_p_typed; rw [show ds + 10 + (4 : Nat) = ds + 14 by omega]; simp only [hsep_of_ws _ hw14]; split <;> rfl
  have hgo := fun kid hit1 hit2 hh1 hh2 hnd =>
    find_trailer_key_2entry buf ds dend kid hds0 hlen hs0 h47a hke1 hv0a hv1a hs1 h47b hke2 hv0b hv1b hs2 hit1 hit2 hh1 hh2 hnd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hgo 5 false false
      (match_name_id_false_b0 buf (ds + 2) dend 5 (by decide) (by rw [hsz_b0]; decide))
      (match_name_id_false_b0 buf (ds + 10) dend 5 (by decide) (by rw [hrt_b0]; decide)) (Or.inl rfl)
  · exact hgo 1 true false hm1_1
      (match_name_id_false_b0 buf (ds + 10) dend 1 (by decide) (by rw [hrt_b0]; decide)) (Or.inr rfl)
  · exact hgo 2 false false
      (match_name_id_false_b0 buf (ds + 2) dend 2 (by decide) (by rw [hsz_b0]; decide))
      (match_name_id_false_b0 buf (ds + 10) dend 2 (by decide) (by rw [hrt_b0]; decide)) (Or.inl rfl)
  · exact hgo 3 false false
      (match_name_id_false_b0 buf (ds + 2) dend 3 (by decide) (by rw [hsz_b0]; decide))
      (match_name_id_false_b0 buf (ds + 10) dend 3 (by decide) (by rw [hrt_b0]; decide)) (Or.inl rfl)
  · exact hgo 4 false true
      (match_name_id_false_b0 buf (ds + 2) dend 4 (by decide) (by rw [hsz_b0]; decide))
      hm2_4 (Or.inl rfl)

-- Instant evaluator for 3-key trailer dict ` /Size <d> /Root 1 0 R /<K3> <V3> ` where K3 starts with 'E' (69).
private theorem trailer_3key_encrypt (buf : List Int) (ds dend ke3 v0c v1c : Int) (k3len : Nat) (is_enc : Bool)
    (hds0 : 0 ≤ ds) (hlen : 22 ≤ dend - ds) (hk3_ge7 : 7 ≤ k3len) (hke3_eq : ke3 = ds + 22 + (k3len : Int))
    (hk3 : ds + 22 ≤ ke3) (hv0 : ke3 < v0c) (hv0lt : v0c < dend) (hv1 : v0c < v1c) (hv1le : v1c ≤ dend)
    (hws : decide (
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf ds) = true ∧
      pdf_checked_get_u8_typed buf (ds + 1) = 47 ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 6)) = true ∧
      pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (ds + 7)) = true ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 8)) = true ∧
      pdf_checked_get_u8_typed buf (ds + 9) = 47 ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 14)) = true ∧
      pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (ds + 15)) = true ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 16)) = true ∧
      pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (ds + 17)) = true ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 18)) = true ∧
      pdf_checked_get_u8_typed buf (ds + 19) = 82 ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (ds + 20)) = true ∧
      pdf_checked_get_u8_typed buf (ds + 21) = 47 ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf ke3) = true ∧
      pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf v1c) = true) = true)
    (hsz_all : (List.range 4).all (fun k =>
      let q := ds + 2 + (k : Int)
      let b := pdf_checked_get_u8_typed buf q
      !pdf_checked_pdf_sep_p_typed b && decide (0 ≤ b) && !(b == 35) &&
      (pdf_checked_name_step_byte_typed buf q dend == pdf_checked_name_target_byte_typed 1 (k : Int))) = true)
    (hrt_all : (List.range 4).all (fun k =>
      let q := ds + 10 + (k : Int)
      let b := pdf_checked_get_u8_typed buf q
      !pdf_checked_pdf_sep_p_typed b && decide (0 ≤ b) && !(b == 35) &&
      (pdf_checked_name_step_byte_typed buf q dend == pdf_checked_name_target_byte_typed 4 (k : Int))) = true)
    (hk3_all : (List.range k3len).all (fun k =>
      let b := pdf_checked_get_u8_typed buf (ds + 22 + (k : Int))
      !pdf_checked_pdf_sep_p_typed b && decide (0 ≤ b) && !(b == 35)) = true)
    (henc_all : (List.range 7).all (fun k =>
      let q := ds + 22 + (k : Int)
      (pdf_checked_name_step_byte_typed buf q dend == pdf_checked_name_target_byte_typed 3 (k : Int)) &&
      !(pdf_checked_get_u8_typed buf q == 35)) = true)
    (hsep_enc : pdf_checked_sep_at_or_end_p_typed buf (ds + 22 + 7) dend = is_enc)
    (hv0c : pdf_checked_skip_ws_comments_typed buf ke3 dend = v0c)
    (hv1c : pdf_checked_skip_pdf_value_typed buf v0c dend = v1c)
    (hs3 : pdf_checked_skip_ws_comments_typed buf v1c dend = dend) :
    pdf_checked_find_trailer_key_typed buf ds dend 5 = -1 ∧
    pdf_checked_find_trailer_key_typed buf ds dend 1 = ds + 6 ∧
    pdf_checked_find_trailer_key_typed buf ds dend 2 = -1 ∧
    pdf_checked_find_trailer_key_typed buf ds dend 3 = (if is_enc = true then ke3 else -1) ∧
    pdf_checked_find_trailer_key_typed buf ds dend 4 = ds + 14 := by
  have h4a : ds + 2 + (4 : Nat) ≤ dend := by omega
  have h4b : ds + 10 + (4 : Nat) ≤ dend := by omega
  have h7le : ds + 22 + (7 : Nat) ≤ dend := by omega
  have hlt_ke3 : ds + 22 + (k3len : Int) < dend := by omega
  simp only [decide_eq_true_eq] at hws
  rcases hws with ⟨hw0, h47a, hw6, hd7, hw8, h47b, hw14, hd15, hw16, hd17, hw18, hR19, hw20, h47c, hwke3, hwv1c⟩
  have hsep_of_ws : ∀ b, pdf_checked_pdf_ws_p_typed b = true → pdf_checked_pdf_sep_p_typed b = true := fun b hw => by
    unfold pdf_checked_pdf_sep_p_typed; simp only [hw, ↓reduceDIte]
  have hnws_of_dig : ∀ b, pdf_checked_digit_p_typed b = true → pdf_checked_pdf_ws_p_typed b = false ∧ b ≠ 37 := fun b hd => by
    unfold pdf_checked_digit_p_typed at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    constructor
    · unfold pdf_checked_pdf_ws_p_typed
      simp only [show b ≠ 0 by omega, show b ≠ 9 by omega, show b ≠ 10 by omega, show b ≠ 12 by omega,
                 show b ≠ 13 by omega, show b ≠ 32 by omega, decide_false, Bool.false_or]
    · omega
  have hs0 : pdf_checked_skip_ws_comments_typed buf ds dend = ds + 1 :=
    skip_ws_comments_1 buf ds dend (by omega) hw0 (by rw [h47a]; decide) (by rw [h47a]; decide)
  have hv0a : pdf_checked_skip_ws_comments_typed buf (ds + 6) dend = ds + 7 := by
    rw [skip_ws_comments_1 buf (ds + 6) dend (by omega) hw6 (by rw [show ds + 6 + 1 = ds + 7 by omega]; exact (hnws_of_dig _ hd7).1)
      (by rw [show ds + 6 + 1 = ds + 7 by omega]; exact (hnws_of_dig _ hd7).2)]; omega
  have hs1 : pdf_checked_skip_ws_comments_typed buf (ds + 8) dend = ds + 9 := by
    rw [skip_ws_comments_1 buf (ds + 8) dend (by omega) hw8
      (by rw [show ds + 8 + 1 = ds + 9 by omega, h47b]; decide)
      (by rw [show ds + 8 + 1 = ds + 9 by omega, h47b]; decide)]; omega
  have hv1a : pdf_checked_skip_pdf_value_typed buf (ds + 7) dend = ds + 8 := by
    have := skip_pdf_value_digit1 buf (ds + 7) dend (by omega) hd7
      (by rw [show ds + 7 + 1 = ds + 8 by omega]; exact hsep_of_ws _ hw8)
      (Or.inr (by rw [show ds + 7 + 1 = ds + 8 by omega, hs1, h47b]; decide))
    omega
  have hv0b : pdf_checked_skip_ws_comments_typed buf (ds + 14) dend = ds + 15 := by
    rw [skip_ws_comments_1 buf (ds + 14) dend (by omega) hw14
      (by rw [show ds + 14 + 1 = ds + 15 by omega]; exact (hnws_of_dig _ hd15).1)
      (by rw [show ds + 14 + 1 = ds + 15 by omega]; exact (hnws_of_dig _ hd15).2)]; omega
  have hws16 : pdf_checked_skip_ws_comments_typed buf (ds + 16) dend = ds + 17 := by
    rw [skip_ws_comments_1 buf (ds + 16) dend (by omega) hw16
      (by rw [show ds + 16 + 1 = ds + 17 by omega]; exact (hnws_of_dig _ hd17).1)
      (by rw [show ds + 16 + 1 = ds + 17 by omega]; exact (hnws_of_dig _ hd17).2)]; omega
  have hws18 : pdf_checked_skip_ws_comments_typed buf (ds + 18) dend = ds + 19 := by
    rw [skip_ws_comments_1 buf (ds + 18) dend (by omega) hw18
      (by rw [show ds + 18 + 1 = ds + 19 by omega, hR19]; decide)
      (by rw [show ds + 18 + 1 = ds + 19 by omega, hR19]; decide)]; omega
  have hv1b : pdf_checked_skip_pdf_value_typed buf (ds + 15) dend = ds + 20 := by
    have := skip_pdf_value_ref1 buf (ds + 15) dend (by omega) hd15
      (by rw [show ds + 15 + 1 = ds + 16 by omega]; exact hsep_of_ws _ hw16)
      (by rw [show ds + 15 + 1 = ds + 16 by omega, show ds + 15 + 2 = ds + 17 by omega]; exact hws16)
      (by rw [show ds + 15 + 2 = ds + 17 by omega]; exact hd17)
      (by rw [show ds + 15 + 3 = ds + 18 by omega]; exact hsep_of_ws _ hw18)
      (by rw [show ds + 15 + 3 = ds + 18 by omega, show ds + 15 + 4 = ds + 19 by omega]; exact hws18)
      (by rw [show ds + 15 + 4 = ds + 19 by omega]; exact hR19)
      (by unfold pdf_checked_sep_at_or_end_p_typed; rw [show ds + 15 + 5 = ds + 20 by omega]; simp only [hsep_of_ws _ hw20]; split <;> rfl)
    omega
  have hs2 : pdf_checked_skip_ws_comments_typed buf (ds + 20) dend = ds + 21 := by
    rw [skip_ws_comments_1 buf (ds + 20) dend (by omega) hw20
      (by rw [show ds + 20 + 1 = ds + 21 by omega, h47c]; decide)
      (by rw [show ds + 20 + 1 = ds + 21 by omega, h47c]; decide)]; omega
  have hke1 : pdf_checked_scan_name_end_typed buf (ds + 2) dend = ds + 6 := by
    have := scan_name_end_of_all buf (ds + 2) dend 4 (by omega)
      (by rw [List.all_eq_true] at hsz_all ⊢; intro k hk; have h := hsz_all k hk; simp only [Bool.and_eq_true] at h ⊢; exact h.1)
      (by rw [show ds + 2 + (4 : Nat) = ds + 6 by omega]; exact hsep_of_ws _ hw6)
    omega
  have hke2 : pdf_checked_scan_name_end_typed buf (ds + 10) dend = ds + 14 := by
    have := scan_name_end_of_all buf (ds + 10) dend 4 (by omega)
      (by rw [List.all_eq_true] at hrt_all ⊢; intro k hk; have h := hrt_all k hk; simp only [Bool.and_eq_true] at h ⊢; exact h.1)
      (by rw [show ds + 10 + (4 : Nat) = ds + 14 by omega]; exact hsep_of_ws _ hw14)
    omega
  have hke3 : pdf_checked_scan_name_end_typed buf (ds + 22) dend = ke3 := by
    rw [hke3_eq]
    exact scan_name_end_of_all buf (ds + 22) dend k3len hlt_ke3 hk3_all
      (by rw [← hke3_eq]; exact hsep_of_ws _ hwke3)
  have hsz_b0 : pdf_checked_name_step_byte_typed buf (ds + 2) dend = 83 := by
    rw [List.all_eq_true] at hsz_all
    have h0 := hsz_all 0 (List.mem_range.mpr (by decide))
    simp only [Bool.and_eq_true, beq_iff_eq, Int.ofNat_zero, Int.add_zero] at h0
    rw [h0.2]; decide
  have hrt_b0 : pdf_checked_name_step_byte_typed buf (ds + 10) dend = 82 := by
    rw [List.all_eq_true] at hrt_all
    have h0 := hrt_all 0 (List.mem_range.mpr (by decide))
    simp only [Bool.and_eq_true, beq_iff_eq, Int.ofNat_zero, Int.add_zero] at h0
    rw [h0.2]; decide
  have hk3_b0 : pdf_checked_name_step_byte_typed buf (ds + 22) dend = 69 := by
    rw [List.all_eq_true] at henc_all
    have h0 := henc_all 0 (List.mem_range.mpr (by decide))
    simp only [Bool.and_eq_true, beq_iff_eq, Int.ofNat_zero, Int.add_zero] at h0
    rw [h0.1]; decide
  have hm1_1 : pdf_checked_match_name_id_p_typed buf (ds + 2) dend 1 = true := by
    rw [match_name_id_plain_of_all buf (ds + 2) dend 1 4 (by decide) (by decide) h4a
      (by rw [List.all_eq_true] at hsz_all ⊢; intro k hk; have h := hsz_all k hk; simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.2, h.1.2⟩)]
    unfold pdf_checked_sep_at_or_end_p_typed; rw [show ds + 2 + (4 : Nat) = ds + 6 by rw [Int.add_assoc]; rfl]; simp only [hsep_of_ws _ hw6]; split <;> rfl
  have hm2_4 : pdf_checked_match_name_id_p_typed buf (ds + 10) dend 4 = true := by
    rw [match_name_id_plain_of_all buf (ds + 10) dend 4 4 (by decide) (by decide) h4b
      (by rw [List.all_eq_true] at hrt_all ⊢; intro k hk; have h := hrt_all k hk; simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.2, h.1.2⟩)]
    unfold pdf_checked_sep_at_or_end_p_typed; rw [show ds + 10 + (4 : Nat) = ds + 14 by rw [Int.add_assoc]; rfl]; simp only [hsep_of_ws _ hw14]; split <;> rfl
  have hm3_3 : pdf_checked_match_name_id_p_typed buf (ds + 22) dend 3 = is_enc := by
    rw [match_name_id_plain_of_all buf (ds + 22) dend 3 7 (by decide) (by decide) h7le henc_all]
    exact hsep_enc
  have hgo := fun kid hit1 hit2 hit3 hh1 hh2 hh3 hnd12 hnd3 =>
    find_trailer_key_3entry buf ds dend kid ke3 v0c v1c hds0 hlen hk3 hv0 hv0lt hv1 hv1le
      hs0 h47a hke1 hv0a hv1a hs1 h47b hke2 hv0b hv1b hs2 h47c hke3 hv0c hv1c hs3 hit1 hit2 hit3 hh1 hh2 hh3 hnd12 hnd3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hgo 5 false false false
      (match_name_id_false_b0 buf (ds + 2) dend 5 (by decide) (by rw [hsz_b0]; decide))
      (match_name_id_false_b0 buf (ds + 10) dend 5 (by decide) (by rw [hrt_b0]; decide))
      (match_name_id_false_b0 buf (ds + 22) dend 5 (by decide) (by rw [hk3_b0]; decide)) (Or.inl rfl) (Or.inl rfl)
  · exact hgo 1 true false false hm1_1
      (match_name_id_false_b0 buf (ds + 10) dend 1 (by decide) (by rw [hrt_b0]; decide))
      (match_name_id_false_b0 buf (ds + 22) dend 1 (by decide) (by rw [hk3_b0]; decide)) (Or.inr rfl) (Or.inl rfl)
  · exact hgo 2 false false false
      (match_name_id_false_b0 buf (ds + 2) dend 2 (by decide) (by rw [hsz_b0]; decide))
      (match_name_id_false_b0 buf (ds + 10) dend 2 (by decide) (by rw [hrt_b0]; decide))
      (match_name_id_false_b0 buf (ds + 22) dend 2 (by decide) (by rw [hk3_b0]; decide)) (Or.inl rfl) (Or.inl rfl)
  · exact hgo 3 false false is_enc
      (match_name_id_false_b0 buf (ds + 2) dend 3 (by decide) (by rw [hsz_b0]; decide))
      (match_name_id_false_b0 buf (ds + 10) dend 3 (by decide) (by rw [hrt_b0]; decide))
      hm3_3 (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)
  · exact hgo 4 false true false
      (match_name_id_false_b0 buf (ds + 2) dend 4 (by decide) (by rw [hsz_b0]; decide))
      hm2_4
      (match_name_id_false_b0 buf (ds + 22) dend 4 (by decide) (by rw [hk3_b0]; decide)) (Or.inl rfl) (Or.inl rfl)

-- Small stepping lemmas for short loops (1-10 steps) so concrete witnesses reduce instantaneously.
private theorem skip_ws_step_stop (buf : List Int) (p lim rem : Int) (hr : 0 ≤ rem)
    (h : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = false) :
    pdf_checked_skip_ws_loop_typed buf p lim rem hr = p := by
  unfold pdf_checked_skip_ws_loop_typed
  by_cases h0 : rem ≤ 0
  · simp only [h0, ↓reduceDIte]
  · by_cases h1 : p ≥ lim
    · simp only [h0, h1, ↓reduceDIte]
    · simp only [h0, h1, h, Bool.false_eq_true, ↓reduceDIte]

private theorem skip_ws_step_go (buf : List Int) (p lim rem : Int) (hr : 0 ≤ rem)
    (h0 : 0 < rem) (h1 : p < lim)
    (hw : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = true) :
    pdf_checked_skip_ws_loop_typed buf p lim rem hr =
      pdf_checked_skip_ws_loop_typed buf (p + 1) lim (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_skip_ws_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega, hw, ↓reduceDIte]

private theorem skip_hsp_step_stop (buf : List Int) (p lim rem : Int) (hr : 0 ≤ rem)
    (h32 : pdf_checked_get_u8_typed buf p ≠ 32) (h9 : pdf_checked_get_u8_typed buf p ≠ 9) :
    pdf_checked_skip_hsp_loop_typed buf p lim rem hr = p := by
  unfold pdf_checked_skip_hsp_loop_typed; dsimp only
  by_cases h0 : rem ≤ 0
  · simp only [h0, ↓reduceDIte]
  · by_cases h1 : p ≥ lim
    · simp only [h0, h1, ↓reduceDIte]
    · simp only [h0, h1, h32, h9, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte]

private theorem skip_hsp_step_go (buf : List Int) (p lim rem : Int) (hr : 0 ≤ rem)
    (h0 : 0 < rem) (h1 : p < lim)
    (hb : pdf_checked_get_u8_typed buf p = 32 ∨ pdf_checked_get_u8_typed buf p = 9) :
    pdf_checked_skip_hsp_loop_typed buf p lim rem hr =
      pdf_checked_skip_hsp_loop_typed buf (p + 1) lim (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_skip_hsp_loop_typed; dsimp only
  have hbo : (decide (pdf_checked_get_u8_typed buf p = 32) || decide (pdf_checked_get_u8_typed buf p = 9)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hb
  simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega, hbo, ↓reduceDIte]

private theorem count_digits_step_stop (buf : List Int) (p lim cnt rem : Int) (hr : 0 ≤ rem)
    (h : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf p) = false) :
    pdf_checked_count_digits_loop_typed buf p lim cnt rem hr = cnt := by
  unfold pdf_checked_count_digits_loop_typed
  by_cases h0 : rem ≤ 0
  · simp only [h0, ↓reduceDIte]
  · by_cases h1 : p ≥ lim
    · simp only [h0, h1, ↓reduceDIte]
    · simp only [h0, h1, h, Bool.false_eq_true, ↓reduceDIte]

private theorem count_digits_step_go (buf : List Int) (p lim cnt rem : Int) (hr : 0 ≤ rem)
    (h0 : 0 < rem) (h1 : p < lim)
    (hd : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf p) = true) :
    pdf_checked_count_digits_loop_typed buf p lim cnt rem hr =
      pdf_checked_count_digits_loop_typed buf (p + 1) lim (cnt + 1) (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_count_digits_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega, hd, ↓reduceDIte]

private theorem parse_digits_step_zero (buf : List Int) (p acc rem : Int) (hr : 0 ≤ rem) (hz : rem = 0) :
    pdf_checked_parse_digits_loop_typed buf p acc rem hr = acc := by
  unfold pdf_checked_parse_digits_loop_typed
  simp only [show rem ≤ 0 by omega, ↓reduceDIte]

private theorem parse_digits_step_go (buf : List Int) (p acc rem : Int) (hr : 0 < rem)
    (hd : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf p) = true) :
    pdf_checked_parse_digits_loop_typed buf p acc rem (by omega) =
      pdf_checked_parse_digits_loop_typed buf (p + 1)
        (acc * 10 + (pdf_checked_get_u8_typed buf p - 48)) (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_parse_digits_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, hd, ↓reduceDIte]

private theorem parse_digits_1 (buf : List Int) (p d0 : Int)
    (h0 : pdf_checked_get_u8_typed buf p = d0 + 48) (hr0 : 0 ≤ d0 ∧ d0 ≤ 9) :
    pdf_checked_parse_digits_typed buf p 1 = d0 := by
  unfold pdf_checked_parse_digits_typed
  simp only [show ¬ ((1 : Int) ≤ 0) by omega, ↓reduceDIte]
  rw [parse_digits_step_go buf p 0 1 (by omega)
        (by unfold pdf_checked_digit_p_typed; rw [h0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_zero _ _ _ _ _ (by omega), h0]; omega

private theorem parse_digits_2 (buf : List Int) (p d0 d1 : Int)
    (h0 : pdf_checked_get_u8_typed buf p = d0 + 48) (hr0 : 0 ≤ d0 ∧ d0 ≤ 9)
    (h1 : pdf_checked_get_u8_typed buf (p + 1) = d1 + 48) (hr1 : 0 ≤ d1 ∧ d1 ≤ 9) :
    pdf_checked_parse_digits_typed buf p 2 = d0 * 10 + d1 := by
  unfold pdf_checked_parse_digits_typed
  simp only [show ¬ ((2 : Int) ≤ 0) by omega, ↓reduceDIte]
  rw [parse_digits_step_go buf p 0 2 (by omega)
        (by unfold pdf_checked_digit_p_typed; rw [h0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1) _ _ (by omega)
        (by unfold pdf_checked_digit_p_typed; rw [h1]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_zero _ _ _ _ _ (by omega), h0, h1]; omega

private theorem parse_digits_3 (buf : List Int) (p d0 d1 d2 : Int)
    (h0 : pdf_checked_get_u8_typed buf p = d0 + 48) (hr0 : 0 ≤ d0 ∧ d0 ≤ 9)
    (h1 : pdf_checked_get_u8_typed buf (p + 1) = d1 + 48) (hr1 : 0 ≤ d1 ∧ d1 ≤ 9)
    (h2 : pdf_checked_get_u8_typed buf (p + 2) = d2 + 48) (hr2 : 0 ≤ d2 ∧ d2 ≤ 9) :
    pdf_checked_parse_digits_typed buf p 3 = d0 * 100 + d1 * 10 + d2 := by
  unfold pdf_checked_parse_digits_typed
  simp only [show ¬ ((3 : Int) ≤ 0) by omega, ↓reduceDIte]
  rw [parse_digits_step_go buf p 0 3 (by omega)
        (by unfold pdf_checked_digit_p_typed; rw [h0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1) _ _ (by omega)
        (by unfold pdf_checked_digit_p_typed; rw [h1]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1) _ _ (by omega)
        (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 = p + 2 by omega, h2]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_zero _ _ _ _ _ (by omega), show p + 1 + 1 = p + 2 by omega, h0, h1, h2]; omega

private theorem parse_digits_5 (buf : List Int) (p d0 d1 d2 d3 d4 : Int)
    (h0 : pdf_checked_get_u8_typed buf p = d0 + 48) (hr0 : 0 ≤ d0 ∧ d0 ≤ 9)
    (h1 : pdf_checked_get_u8_typed buf (p + 1) = d1 + 48) (hr1 : 0 ≤ d1 ∧ d1 ≤ 9)
    (h2 : pdf_checked_get_u8_typed buf (p + 2) = d2 + 48) (hr2 : 0 ≤ d2 ∧ d2 ≤ 9)
    (h3 : pdf_checked_get_u8_typed buf (p + 3) = d3 + 48) (hr3 : 0 ≤ d3 ∧ d3 ≤ 9)
    (h4 : pdf_checked_get_u8_typed buf (p + 4) = d4 + 48) (hr4 : 0 ≤ d4 ∧ d4 ≤ 9) :
    pdf_checked_parse_digits_typed buf p 5 = d0 * 10000 + d1 * 1000 + d2 * 100 + d3 * 10 + d4 := by
  unfold pdf_checked_parse_digits_typed
  simp only [show ¬ ((5 : Int) ≤ 0) by omega, ↓reduceDIte]
  rw [parse_digits_step_go buf p 0 5 (by omega) (by unfold pdf_checked_digit_p_typed; rw [h0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [h1]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 = p + 2 by omega, h2]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 = p + 3 by omega, h3]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 + 1 = p + 4 by omega, h4]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_zero _ _ _ _ _ (by omega),
      show p + 1 + 1 + 1 + 1 = p + 4 by omega, show p + 1 + 1 + 1 = p + 3 by omega,
      show p + 1 + 1 = p + 2 by omega, h0, h1, h2, h3, h4]; omega

private theorem parse_digits_10 (buf : List Int) (p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Int)
    (h0 : pdf_checked_get_u8_typed buf p = d0 + 48) (hr0 : 0 ≤ d0 ∧ d0 ≤ 9)
    (h1 : pdf_checked_get_u8_typed buf (p + 1) = d1 + 48) (hr1 : 0 ≤ d1 ∧ d1 ≤ 9)
    (h2 : pdf_checked_get_u8_typed buf (p + 2) = d2 + 48) (hr2 : 0 ≤ d2 ∧ d2 ≤ 9)
    (h3 : pdf_checked_get_u8_typed buf (p + 3) = d3 + 48) (hr3 : 0 ≤ d3 ∧ d3 ≤ 9)
    (h4 : pdf_checked_get_u8_typed buf (p + 4) = d4 + 48) (hr4 : 0 ≤ d4 ∧ d4 ≤ 9)
    (h5 : pdf_checked_get_u8_typed buf (p + 5) = d5 + 48) (hr5 : 0 ≤ d5 ∧ d5 ≤ 9)
    (h6 : pdf_checked_get_u8_typed buf (p + 6) = d6 + 48) (hr6 : 0 ≤ d6 ∧ d6 ≤ 9)
    (h7 : pdf_checked_get_u8_typed buf (p + 7) = d7 + 48) (hr7 : 0 ≤ d7 ∧ d7 ≤ 9)
    (h8 : pdf_checked_get_u8_typed buf (p + 8) = d8 + 48) (hr8 : 0 ≤ d8 ∧ d8 ≤ 9)
    (h9 : pdf_checked_get_u8_typed buf (p + 9) = d9 + 48) (hr9 : 0 ≤ d9 ∧ d9 ≤ 9) :
    pdf_checked_parse_digits_typed buf p 10 =
      d0 * 1000000000 + d1 * 100000000 + d2 * 10000000 + d3 * 1000000 + d4 * 100000 +
      d5 * 10000 + d6 * 1000 + d7 * 100 + d8 * 10 + d9 := by
  unfold pdf_checked_parse_digits_typed
  simp only [show ¬ ((10 : Int) ≤ 0) by omega, ↓reduceDIte]
  rw [parse_digits_step_go buf p 0 10 (by omega) (by unfold pdf_checked_digit_p_typed; rw [h0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [h1]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 = p + 2 by omega, h2]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 = p + 3 by omega, h3]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 + 1 = p + 4 by omega, h4]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 + 1 + 1 = p + 5 by omega, h5]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1 + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 + 1 + 1 + 1 = p + 6 by omega, h6]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1 + 1 + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 + 1 + 1 + 1 + 1 = p + 7 by omega, h7]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = p + 8 by omega, h8]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_go buf (p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) _ _ (by omega) (by unfold pdf_checked_digit_p_typed; rw [show p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = p + 9 by omega, h9]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      parse_digits_step_zero _ _ _ _ _ (by omega),
      show p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = p + 9 by omega,
      show p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = p + 8 by omega,
      show p + 1 + 1 + 1 + 1 + 1 + 1 + 1 = p + 7 by omega,
      show p + 1 + 1 + 1 + 1 + 1 + 1 = p + 6 by omega,
      show p + 1 + 1 + 1 + 1 + 1 = p + 5 by omega,
      show p + 1 + 1 + 1 + 1 = p + 4 by omega,
      show p + 1 + 1 + 1 = p + 3 by omega,
      show p + 1 + 1 = p + 2 by omega, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega

private theorem parse_digits_5_dec (buf : List Int) (p d0 d1 d2 d3 d4 : Int)
    (h : decide (pdf_checked_get_u8_typed buf p = d0 + 48 ∧ 0 ≤ d0 ∧ d0 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 1) = d1 + 48 ∧ 0 ≤ d1 ∧ d1 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 2) = d2 + 48 ∧ 0 ≤ d2 ∧ d2 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 3) = d3 + 48 ∧ 0 ≤ d3 ∧ d3 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 4) = d4 + 48 ∧ 0 ≤ d4 ∧ d4 ≤ 9) = true) :
    pdf_checked_parse_digits_typed buf p 5 = d0 * 10000 + d1 * 1000 + d2 * 100 + d3 * 10 + d4 := by
  simp only [decide_eq_true_eq] at h
  exact parse_digits_5 buf p d0 d1 d2 d3 d4 h.1 ⟨h.2.1, h.2.2.1⟩ h.2.2.2.1 ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    h.2.2.2.2.2.2.1 ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩ h.2.2.2.2.2.2.2.2.2.1
    ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩ h.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem parse_digits_10_dec (buf : List Int) (p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Int)
    (h : decide (pdf_checked_get_u8_typed buf p = d0 + 48 ∧ 0 ≤ d0 ∧ d0 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 1) = d1 + 48 ∧ 0 ≤ d1 ∧ d1 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 2) = d2 + 48 ∧ 0 ≤ d2 ∧ d2 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 3) = d3 + 48 ∧ 0 ≤ d3 ∧ d3 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 4) = d4 + 48 ∧ 0 ≤ d4 ∧ d4 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 5) = d5 + 48 ∧ 0 ≤ d5 ∧ d5 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 6) = d6 + 48 ∧ 0 ≤ d6 ∧ d6 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 7) = d7 + 48 ∧ 0 ≤ d7 ∧ d7 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 8) = d8 + 48 ∧ 0 ≤ d8 ∧ d8 ≤ 9 ∧
                 pdf_checked_get_u8_typed buf (p + 9) = d9 + 48 ∧ 0 ≤ d9 ∧ d9 ≤ 9) = true) :
    pdf_checked_parse_digits_typed buf p 10 =
      d0 * 1000000000 + d1 * 100000000 + d2 * 10000000 + d3 * 1000000 + d4 * 100000 +
      d5 * 10000 + d6 * 1000 + d7 * 100 + d8 * 10 + d9 := by
  simp only [decide_eq_true_eq] at h
  rcases h with ⟨h0, r0a, r0b, h1, r1a, r1b, h2, r2a, r2b, h3, r3a, r3b, h4, r4a, r4b,
                 h5, r5a, r5b, h6, r6a, r6b, h7, r7a, r7b, h8, r8a, r8b, h9, r9a, r9b⟩
  exact parse_digits_10 buf p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
    h0 ⟨r0a, r0b⟩ h1 ⟨r1a, r1b⟩ h2 ⟨r2a, r2b⟩ h3 ⟨r3a, r3b⟩ h4 ⟨r4a, r4b⟩
    h5 ⟨r5a, r5b⟩ h6 ⟨r6a, r6b⟩ h7 ⟨r7a, r7b⟩ h8 ⟨r8a, r8b⟩ h9 ⟨r9a, r9b⟩

private theorem check_xref_entry_free (buf : List Int) (ep min_off cur_xref : Int)
    (h0 : pdf_checked_parse_digits_typed buf ep 10 = 0)
    (hsp1 : pdf_checked_get_u8_typed buf (ep + 10) = 32)
    (hg : pdf_checked_parse_digits_typed buf (ep + 11) 5 = 65535)
    (hsp2 : pdf_checked_get_u8_typed buf (ep + 16) = 32)
    (htyp : pdf_checked_get_u8_typed buf (ep + 17) = 102)
    (heol : pdf_checked_xref_eol_ok_p_typed (pdf_checked_get_u8_typed buf (ep + 18))
              (pdf_checked_get_u8_typed buf (ep + 19)) = true) :
    pdf_checked_check_xref_entry_typed buf ep min_off cur_xref = true := by
  unfold pdf_checked_check_xref_entry_typed
  simp only [h0, hsp1, hg, hsp2, htyp, heol, show (0 : Int) ≥ 0 by omega,
             show (65535 : Int) ≥ 0 by omega, show (65535 : Int) ≤ 65535 by omega,
             decide_true, Bool.true_or, ↓reduceDIte]

private theorem check_xref_entry_inuse (buf : List Int) (ep min_off cur_xref off : Int)
    (hoff : pdf_checked_parse_digits_typed buf ep 10 = off)
    (hmin : min_off ≤ off) (hmin0 : 0 ≤ min_off) (hlt : off < cur_xref)
    (hsp1 : pdf_checked_get_u8_typed buf (ep + 10) = 32)
    (hg : pdf_checked_parse_digits_typed buf (ep + 11) 5 = 0)
    (hsp2 : pdf_checked_get_u8_typed buf (ep + 16) = 32)
    (htyp : pdf_checked_get_u8_typed buf (ep + 17) = 110)
    (heol : pdf_checked_xref_eol_ok_p_typed (pdf_checked_get_u8_typed buf (ep + 18))
              (pdf_checked_get_u8_typed buf (ep + 19)) = true) :
    pdf_checked_check_xref_entry_typed buf ep min_off cur_xref = true := by
  unfold pdf_checked_check_xref_entry_typed
  simp only [hoff, hsp1, hg, hsp2, htyp, heol, show off ≥ 0 by omega,
             show (0 : Int) ≥ 0 by omega, show (0 : Int) ≤ 65535 by omega,
             show off ≥ min_off by omega, hlt,
             decide_true, Bool.or_true, Bool.and_true, ↓reduceDIte]

private theorem check_xref_entries_2 (buf : List Int) (p min_off cur_xref : Int)
    (h0 : pdf_checked_check_xref_entry_typed buf p min_off cur_xref = true)
    (h1 : pdf_checked_check_xref_entry_typed buf (p + 20) min_off cur_xref = true) :
    pdf_checked_check_xref_entries_typed buf p min_off cur_xref 2 = true := by
  unfold pdf_checked_check_xref_entries_typed
  simp only [show ¬ ((2 : Int) ≤ 0) by omega, ↓reduceDIte]
  unfold pdf_checked_check_xref_entries_loop_typed
  simp only [show ¬ ((2 : Int) ≤ 0) by omega, h0, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  unfold pdf_checked_check_xref_entries_loop_typed
  simp only [show (2 : Int) - 1 = 1 by rfl, show ¬ ((1 : Int) ≤ 0) by omega, h1, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  unfold pdf_checked_check_xref_entries_loop_typed
  simp only [show (1 : Int) - 1 = 0 by rfl, show (0 : Int) ≤ 0 by omega, ↓reduceDIte]

private theorem check_xref_entries_4 (buf : List Int) (p min_off cur_xref : Int)
    (h0 : pdf_checked_check_xref_entry_typed buf p min_off cur_xref = true)
    (h1 : pdf_checked_check_xref_entry_typed buf (p + 20) min_off cur_xref = true)
    (h2 : pdf_checked_check_xref_entry_typed buf (p + 40) min_off cur_xref = true)
    (h3 : pdf_checked_check_xref_entry_typed buf (p + 60) min_off cur_xref = true) :
    pdf_checked_check_xref_entries_typed buf p min_off cur_xref 4 = true := by
  unfold pdf_checked_check_xref_entries_typed
  simp only [show ¬ ((4 : Int) ≤ 0) by omega, ↓reduceDIte]
  unfold pdf_checked_check_xref_entries_loop_typed
  simp only [show ¬ ((4 : Int) ≤ 0) by omega, h0, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  unfold pdf_checked_check_xref_entries_loop_typed
  simp only [show (4 : Int) - 1 = 3 by rfl, show ¬ ((3 : Int) ≤ 0) by omega, h1, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  unfold pdf_checked_check_xref_entries_loop_typed
  simp only [show (3 : Int) - 1 = 2 by rfl, show ¬ ((2 : Int) ≤ 0) by omega, show p + 20 + 20 = p + 40 by omega,
             h2, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  unfold pdf_checked_check_xref_entries_loop_typed
  simp only [show (2 : Int) - 1 = 1 by rfl, show ¬ ((1 : Int) ≤ 0) by omega, show p + 40 + 20 = p + 60 by omega,
             h3, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  unfold pdf_checked_check_xref_entries_loop_typed
  simp only [show (1 : Int) - 1 = 0 by rfl, show (0 : Int) ≤ 0 by omega, ↓reduceDIte]

private theorem rfind_eof_step_hit (buf : List Int) (p e rem : Int) (hr : 0 ≤ rem)
    (hm : pdf_checked_match_eof_p_typed buf p e = true) :
    pdf_checked_rfind_eof_loop_typed buf p e rem hr = p := by
  unfold pdf_checked_rfind_eof_loop_typed
  by_cases h0 : rem ≤ 0 <;> simp only [h0, hm, ↓reduceDIte]

private theorem rfind_eof_step_miss (buf : List Int) (p e rem : Int) (hr : 0 < rem)
    (hm : pdf_checked_match_eof_p_typed buf p e = false) :
    pdf_checked_rfind_eof_loop_typed buf p e rem (by omega) =
      pdf_checked_rfind_eof_loop_typed buf (p - 1) e (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_rfind_eof_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, hm, Bool.false_eq_true, ↓reduceDIte]

private theorem rfind_startxref_step_hit (buf : List Int) (p hdr eof rem : Int) (hr : 0 ≤ rem)
    (hm : pdf_checked_startxref_at_p_typed buf p hdr eof = true) :
    pdf_checked_rfind_startxref_loop_typed buf p hdr eof rem hr = p := by
  unfold pdf_checked_rfind_startxref_loop_typed
  by_cases h0 : rem ≤ 0 <;> simp only [h0, hm, ↓reduceDIte]

private theorem rfind_startxref_step_miss (buf : List Int) (p hdr eof rem : Int) (hr : 0 < rem)
    (hm : pdf_checked_startxref_at_p_typed buf p hdr eof = false) :
    pdf_checked_rfind_startxref_loop_typed buf p hdr eof rem (by omega) =
      pdf_checked_rfind_startxref_loop_typed buf (p - 1) hdr eof (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_rfind_startxref_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, hm, Bool.false_eq_true, ↓reduceDIte]

private theorem find_header_step_hit (buf : List Int) (p e rem : Int) (hr : 0 ≤ rem)
    (hm : pdf_checked_header_at_p_typed buf p e = true) :
    pdf_checked_find_header_loop_typed buf p e rem hr = p := by
  unfold pdf_checked_find_header_loop_typed
  by_cases h0 : rem ≤ 0 <;> simp only [h0, hm, ↓reduceDIte]

private theorem find_header_step_miss (buf : List Int) (p e rem : Int) (hr : 0 < rem)
    (hm : pdf_checked_header_at_p_typed buf p e = false) :
    pdf_checked_find_header_loop_typed buf p e rem (by omega) =
      pdf_checked_find_header_loop_typed buf (p + 1) e (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_find_header_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, hm, Bool.false_eq_true, ↓reduceDIte]

private theorem all_ws_step_go (buf : List Int) (p lim rem : Int) (hr : 0 < rem)
    (h1 : p < lim) (hw : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = true) :
    pdf_checked_all_ws_loop_typed buf p lim rem (by omega) =
      pdf_checked_all_ws_loop_typed buf (p + 1) lim (rem - 1) (by omega) := by
  conv => lhs; unfold pdf_checked_all_ws_loop_typed
  simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ lim) by omega, hw, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]

private theorem all_ws_step_zero (buf : List Int) (p lim : Int) :
    pdf_checked_all_ws_loop_typed buf p lim 0 (by omega) = true := by
  unfold pdf_checked_all_ws_loop_typed
  simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]

-- Master 1-section classic PDF helper: reduces `pdf-validate-into` on any concrete 1-section witness!
private theorem validate_1sec_dispatch (buf mt : List Int) (e flags hdr_abs eof_abs sxref : Int)
    (hge : 10 ≤ aI64VecLenTyped mt) (hlen : aU8VecLenTyped buf = e) (h64 : 64 ≤ e) (hmb : e ≤ 4096)
    (hfl0 : 0 ≤ flags) (hfl1 : flags ≤ 15)
    (hhdr : pdf_checked_find_header_typed buf 0 e (pdf_checked_flag_set_p_typed flags 1) = hdr_abs)
    (hhdr0 : 0 ≤ hdr_abs)
    (heof : pdf_checked_find_eof_typed buf hdr_abs e = eof_abs) (heof0 : 0 ≤ eof_abs)
    (htr : pdf_checked_trailing_ok_p_typed buf (eof_abs + 5) e (pdf_checked_flag_set_p_typed flags 1) = true)
    (hsx : pdf_checked_parse_startxref_typed buf 0 hdr_abs eof_abs = sxref) (hsx0 : 0 ≤ sxref)
    (m1 : List Int)
    (hstep : pdf_checked_validate_chain_step_typed buf 0 e hdr_abs eof_abs eof_abs flags 100 4
               sxref sxref 0 0 0 0 (-1) 0 mt = m1)
    (hst : pdf_checked_get_i64_typed m1 0 ≠ 0) :
    pdf_checked_pdf_validate_into_typed buf 0 e flags 100 4 4096 mt = m1 := by
  have hcb : pdf_checked_check_bounds_typed (aU8VecLenTyped buf) 0 e = true := by
    unfold pdf_checked_check_bounds_typed; rw [hlen]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hfl : pdf_checked_pdf_flags_valid_p_typed flags = true := by
    unfold pdf_checked_pdf_flags_valid_p_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold pdf_checked_pdf_validate_into_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hcb, hfl, Bool.not_true,
             show ¬ ((100 : Int) < 1) by omega, show ¬ ((100 : Int) > 1000000) by omega,
             show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 64) by omega,
             show ¬ ((4096 : Int) < 0) by omega, decide_false, Bool.false_eq_true,
             show e - 0 = e by omega, show ¬ (e < 64) by omega, show ¬ (e > 4096) by omega,
             Bool.false_or, hhdr, show ¬ (hdr_abs < 0) by omega,
             heof, show ¬ (eof_abs < 0) by omega, htr, hsx, show ¬ (sxref < 0) by omega, ↓reduceDIte]
  unfold pdf_checked_validate_chain_loop_typed
  simp only [show ¬ ((4 : Int) ≤ 0) by omega, hstep, hst, decide_false, Bool.not_false, ↓reduceDIte]

private theorem validate_1sec_step_eval (buf mt : List Int)
    (e flags hdr_abs eof_abs sxref subs_start tr_pos dstart dend sz_pos sz enc_pos rp_pos roff : Int)
    (hss : pdf_checked_xref_header_after_typed buf sxref eof_abs = subs_start) (hss0 : 0 ≤ subs_start)
    (htr : pdf_checked_scan_xref_subs_loop_typed buf subs_start eof_abs (hdr_abs + 9) sxref 100 0 0 100 100 (by omega) = tr_pos) (htr0 : 0 ≤ tr_pos)
    (hstats : pdf_checked_xref_stats_loop_typed buf subs_start eof_abs 0 0 100 (by omega) = sz * 1000001 + sz)
    (hdo : pdf_checked_skip_ws_typed buf (tr_pos + 7) eof_abs = dstart - 2)
    (hdm : pdf_checked_match_b2_p_typed buf (dstart - 2) eof_abs 60 60 = true)
    (hdend : pdf_checked_find_dict_end_typed buf dstart eof_abs = dend) (hdend0 : 0 ≤ dend)
    (hxstm : pdf_checked_find_trailer_key_typed buf dstart dend 5 = -1)
    (hszp : pdf_checked_find_trailer_key_typed buf dstart dend 1 = sz_pos) (hszp0 : 0 ≤ sz_pos)
    (hsz : pdf_checked_parse_uint_typed buf (pdf_checked_skip_ws_comments_typed buf sz_pos dend) dend = sz)
    (hsz1 : 1 ≤ sz) (hsz100 : sz ≤ 100)
    (hprev : pdf_checked_find_trailer_key_typed buf dstart dend 2 = -1)
    (henc : pdf_checked_find_trailer_key_typed buf dstart dend 3 = enc_pos)
    (hnoenc : pdf_checked_flag_set_p_typed flags 2 = false ∨ (enc_pos < 0 ∧ enc_pos ≠ -3))
    (hrp : pdf_checked_find_trailer_key_typed buf dstart dend 4 = rp_pos) (hrp0 : 0 ≤ rp_pos)
    (href : pdf_checked_parse_indirect_ref_typed buf rp_pos dend sz = 65536)
    (hlk : pdf_checked_xref_lookup_loop_typed buf subs_start eof_abs 1 0 100 (by omega) = roff) (hroff0 : 0 ≤ roff) :
    pdf_checked_validate_chain_step_typed buf 0 e hdr_abs eof_abs eof_abs flags 100 4
      sxref sxref 0 0 0 0 (-1) 0 mt =
    pdf_checked_finish_chain_typed buf 0 e hdr_abs eof_abs flags sxref 1 sz 1 0 roff sz mt := by
  unfold pdf_checked_validate_chain_step_typed
  have hdiv : Int.fdiv (sz * 1000001 + sz) 1000001 = sz := by
    rw [Int.fdiv_eq_ediv]; omega
  have hmod : Int.fmod (sz * 1000001 + sz) 1000001 = sz := by
    rw [Int.fmod_eq_emod]; omega
  have hencf : ((pdf_checked_flag_set_p_typed flags 2) && (decide (enc_pos ≥ 0) || decide (enc_pos = -3))) = false := by
    rcases hnoenc with hf | ⟨hlt, hne⟩
    · simp only [hf, Bool.false_and]
    · simp only [show decide (enc_pos ≥ 0) = false by simp only [decide_eq_false_iff_not]; omega,
                 show decide (enc_pos = -3) = false by simp only [decide_eq_false_iff_not]; omega,
                 Bool.false_or, Bool.and_false]
  simp only [show hdr_abs - 0 + 9 = hdr_abs + 9 by omega, show (0 : Int) + sxref = sxref by omega,
             hss, show ¬ (subs_start < 0) by omega, show ¬ ((100 : Int) ≤ 0) by omega,
             htr, show ¬ (tr_pos < 0) by omega, hstats, hdiv, hmod, Int.zero_add,
             hdo, show dstart - 2 + 2 = dstart by omega, hdm, hdend, show ¬ (dend < 0) by omega,
             hxstm, show ¬ ((-1 : Int) ≥ 0) by omega, show ¬ ((-1 : Int) = -3) by omega,
             show ¬ ((-1 : Int) = -2) by omega,
             hszp, show ¬ (sz_pos < 0) by omega, show ¬ (sz_pos = -2) by omega, show ¬ (sz_pos = -3) by omega,
             hsz, hprev, henc, hrp, show ¬ (rp_pos < 0) by omega, show ¬ (rp_pos = -2) by omega, show ¬ (rp_pos = -3) by omega,
             show ¬ (sz < 1) by omega, show ¬ (sz > 100) by omega, show ¬ (sz > sz) by omega,
             decide_false, decide_true,
             Bool.false_or, Bool.true_and, Bool.not_false, Bool.not_true, Bool.and_false,
             hencf, Bool.false_eq_true, href,
             show Int.fdiv 65536 65536 = 1 by decide, show Int.fmod 65536 65536 = 0 by decide,
             show ¬ ((65536 : Int) < 0) by omega, show (-1 : Int) < 0 by omega,
             hlk, show roff ≥ 0 by omega, show ¬ (roff = -7) by omega,
             show (0 : Int) + 1 = 1 by rfl, ↓reduceDIte]

private theorem put_u8_append_mid (a c : List Int) (x v : Int) (hv0 : 0 ≤ v) (hv1 : v ≤ 255) :
    pdf_checked_put_u8_typed (a ++ x :: c) (a.length : Int) v = a ++ v :: c := by
  unfold pdf_checked_put_u8_typed aU8VecLenTyped aU8VecSetTyped
  have hlt : (a.length : Int) < ((a ++ x :: c).length : Int) := by
    simp only [List.length_append, List.length_cons]; omega
  have hcond : ((((decide ((a.length : Int) ≥ 0)) && (decide ((a.length : Int) < Int.ofNat (a ++ x :: c).length))) &&
               (decide (v ≥ 0))) && (decide (v ≤ 255))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
  have hwrap : aU8Wrap v = v := by
    unfold aU8Wrap
    have hmod : v % 256 = v := Int.emod_eq_of_lt hv0 (by omega)
    simp only [hmod, show ¬ (v < 0) by omega, ↓reduceIte]
  simp only [hcond, show ¬ ((a.length : Int) < 0) by omega, ↓reduceDIte, ↓reduceIte,
             Int.toNat_natCast, hwrap]
  have hset : ∀ (xs : List Int), (xs ++ x :: c).set xs.length v = xs ++ v :: c := by
    intro xs; induction xs with
    | nil => rfl
    | cons hd tl ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]
  simpa only [Int.ofNat_eq_natCast, Int.toNat_natCast] using hset a

private theorem put_b8_append_chunk (a c : List Int) (b0 b1 b2 b3 b4 b5 b6 b7 : Int)
    (wp : Int) (hwp : wp = (a.length : Int))
    (h0 : 0 ≤ b0 ∧ b0 ≤ 255) (h1 : 0 ≤ b1 ∧ b1 ≤ 255) (h2 : 0 ≤ b2 ∧ b2 ≤ 255) (h3 : 0 ≤ b3 ∧ b3 ≤ 255)
    (h4 : 0 ≤ b4 ∧ b4 ≤ 255) (h5 : 0 ≤ b5 ∧ b5 ≤ 255) (h6 : 0 ≤ b6 ∧ b6 ≤ 255) (h7 : 0 ≤ b7 ∧ b7 ≤ 255) :
    pdf_checked_put_b8_typed (a ++ [0, 0, 0, 0, 0, 0, 0, 0] ++ c) wp b0 b1 b2 b3 b4 b5 b6 b7 =
      (a ++ [b0, b1, b2, b3, b4, b5, b6, b7]) ++ c := by
  subst hwp
  unfold pdf_checked_put_b8_typed
  have s0 : a ++ [0, 0, 0, 0, 0, 0, 0, 0] ++ c = a ++ 0 :: (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: c) := by simp
  rw [s0, put_u8_append_mid _ _ _ b0 h0.1 h0.2]
  have s1 : a ++ b0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: c = (a ++ [b0]) ++ 0 :: (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: c) := by simp
  have l1 : (a.length : Int) + 1 = ((a ++ [b0]).length : Int) := by simp
  rw [s1, l1, put_u8_append_mid _ _ _ b1 h1.1 h1.2]
  have s2 : (a ++ [b0]) ++ b1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: c = (a ++ [b0, b1]) ++ 0 :: (0 :: 0 :: 0 :: 0 :: 0 :: c) := by simp
  have l2 : (a.length : Int) + 2 = ((a ++ [b0, b1]).length : Int) := by simp
  rw [s2, l2, put_u8_append_mid _ _ _ b2 h2.1 h2.2]
  have s3 : (a ++ [b0, b1]) ++ b2 :: 0 :: 0 :: 0 :: 0 :: 0 :: c = (a ++ [b0, b1, b2]) ++ 0 :: (0 :: 0 :: 0 :: 0 :: c) := by simp
  have l3 : (a.length : Int) + 3 = ((a ++ [b0, b1, b2]).length : Int) := by simp
  rw [s3, l3, put_u8_append_mid _ _ _ b3 h3.1 h3.2]
  have s4 : (a ++ [b0, b1, b2]) ++ b3 :: 0 :: 0 :: 0 :: 0 :: c = (a ++ [b0, b1, b2, b3]) ++ 0 :: (0 :: 0 :: 0 :: c) := by simp
  have l4 : (a.length : Int) + 4 = ((a ++ [b0, b1, b2, b3]).length : Int) := by simp
  rw [s4, l4, put_u8_append_mid _ _ _ b4 h4.1 h4.2]
  have s5 : (a ++ [b0, b1, b2, b3]) ++ b4 :: 0 :: 0 :: 0 :: c = (a ++ [b0, b1, b2, b3, b4]) ++ 0 :: (0 :: 0 :: c) := by simp
  have l5 : (a.length : Int) + 5 = ((a ++ [b0, b1, b2, b3, b4]).length : Int) := by simp
  rw [s5, l5, put_u8_append_mid _ _ _ b5 h5.1 h5.2]
  have s6 : (a ++ [b0, b1, b2, b3, b4]) ++ b5 :: 0 :: 0 :: c = (a ++ [b0, b1, b2, b3, b4, b5]) ++ 0 :: (0 :: c) := by simp
  have l6 : (a.length : Int) + 6 = ((a ++ [b0, b1, b2, b3, b4, b5]).length : Int) := by simp
  rw [s6, l6, put_u8_append_mid _ _ _ b6 h6.1 h6.2]
  have s7 : (a ++ [b0, b1, b2, b3, b4, b5]) ++ b6 :: 0 :: c = (a ++ [b0, b1, b2, b3, b4, b5, b6]) ++ 0 :: c := by simp
  have l7 : (a.length : Int) + 7 = ((a ++ [b0, b1, b2, b3, b4, b5, b6]).length : Int) := by simp
  rw [s7, l7, put_u8_append_mid _ _ _ b7 h7.1 h7.2]
  simp

private theorem rep_split_eq (m k n : Nat) (h : m = k + n) :
    List.replicate m (0 : Int) = List.replicate k 0 ++ List.replicate n 0 := by
  subst h
  induction k with
  | zero => simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
  | succ j ih => rw [Nat.succ_add]; simp only [List.replicate_succ, List.cons_append, ih]

private theorem put_b8_rep (a : List Int) (m : Nat) (wp : Int)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Int)
    (hm : 8 ≤ m) (hwp : wp = (a.length : Int))
    (hb : decide (0 ≤ b0 ∧ b0 ≤ 255 ∧ 0 ≤ b1 ∧ b1 ≤ 255 ∧ 0 ≤ b2 ∧ b2 ≤ 255 ∧ 0 ≤ b3 ∧ b3 ≤ 255 ∧
                  0 ≤ b4 ∧ b4 ≤ 255 ∧ 0 ≤ b5 ∧ b5 ≤ 255 ∧ 0 ≤ b6 ∧ b6 ≤ 255 ∧ 0 ≤ b7 ∧ b7 ≤ 255) = true) :
    pdf_checked_put_b8_typed (a ++ List.replicate m 0) wp b0 b1 b2 b3 b4 b5 b6 b7 =
      (a ++ [b0, b1, b2, b3, b4, b5, b6, b7]) ++ List.replicate (m - 8) 0 := by
  simp only [decide_eq_true_eq] at hb
  rw [rep_split_eq m 8 (m - 8) (by omega), ← List.append_assoc]
  exact put_b8_append_chunk a (List.replicate (m - 8) 0) b0 b1 b2 b3 b4 b5 b6 b7 wp hwp
    ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2.1⟩ ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩ ⟨hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1⟩
    ⟨hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩ ⟨hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ ⟨hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private def rawMinimalPdf : List Int :=
  [37, 80, 68, 70, 45, 49, 46, 52, 10, 49, 32, 48, 32, 111, 98, 106, 10, 60, 60, 32, 47, 84, 121, 112, 101, 32, 47, 67, 97, 116, 97, 108, 111, 103, 32, 47, 80, 97, 103, 101, 115, 32, 50, 32, 48, 32, 82, 32, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 50, 32, 48, 32, 111, 98, 106, 10, 60, 60, 32, 47, 84, 121, 112, 101, 32, 47, 80, 97, 103, 101, 115, 32, 47, 75, 105, 100, 115, 32, 91, 51, 32, 48, 32, 82, 93, 32, 47, 67, 111, 117, 110, 116, 32, 49, 32, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 51, 32, 48, 32, 111, 98, 106, 10, 60, 60, 32, 47, 84, 121, 112, 101, 32, 47, 80, 97, 103, 101, 32, 47, 80, 97, 114, 101, 110, 116, 32, 50, 32, 48, 32, 82, 32, 47, 77, 101, 100, 105, 97, 66, 111, 120, 32, 91, 48, 32, 48, 32, 54, 49, 50, 32, 55, 57, 50, 93, 32, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 120, 114, 101, 102, 10, 48, 32, 52, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 32, 54, 53, 53, 51, 53, 32, 102, 13, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 57, 32, 48, 48, 48, 48, 48, 32, 110, 13, 10, 48, 48, 48, 48, 48, 48, 48, 48, 53, 56, 32, 48, 48, 48, 48, 48, 32, 110, 13, 10, 48, 48, 48, 48, 48, 48, 48, 49, 49, 53, 32, 48, 48, 48, 48, 48, 32, 110, 13, 10, 116, 114, 97, 105, 108, 101, 114, 10, 60, 60, 32, 47, 83, 105, 122, 101, 32, 52, 32, 47, 82, 111, 111, 116, 32, 49, 32, 48, 32, 82, 32, 62, 62, 10, 115, 116, 97, 114, 116, 120, 114, 101, 102, 10, 49, 56, 54, 10, 37, 37, 69, 79, 70, 10]

set_option maxRecDepth 2048 in
private theorem rawMinimalPdf_eq_encode :
    pdf_checked_pdf_encode_minimal_into_typed (List.replicate 329 0) 0 = rawMinimalPdf := by
  have hlen : aU8VecLenTyped (List.replicate 329 (0 : Int)) = 329 := by
    unfold aU8VecLenTyped; rw [List.length_replicate]; rfl
  unfold pdf_checked_pdf_encode_minimal_into_typed
  split
  · rename_i hlt; rw [hlen] at hlt; exfalso; exact absurd hlt (by decide)
  · dsimp only
    rw [show List.replicate 329 (0 : Int) = [] ++ List.replicate 329 0 from rfl]
    repeat (
      rw [put_b8_rep _ _ _ _ _ _ _ _ _ _ _ (by decide)
            (by simp only [List.length_append, List.length_cons, List.length_nil]; decide)
            (by decide)])
    have hput_last : ∀ (a : List Int) (m : Nat) (wp : Int), m = 1 → wp = (a.length : Int) →
        pdf_checked_put_u8_typed (a ++ List.replicate m 0) wp 10 = a ++ [10] := fun a m wp hm hwp => by
      subst hm; subst hwp; exact put_u8_append_mid a [] 0 10 (by decide) (by decide)
    rw [hput_last _ _ _ (by decide) (by simp only [List.length_append, List.length_cons, List.length_nil]; decide)]
    rfl

private theorem skip_ws_0 (buf : List Int) (p lim : Int)
    (h : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = false) :
    pdf_checked_skip_ws_typed buf p lim = p := by
  unfold pdf_checked_skip_ws_typed
  by_cases hle : lim - p ≤ 0
  · simp only [hle, ↓reduceDIte]
  · simp only [hle, ↓reduceDIte]; exact skip_ws_step_stop buf p lim (lim - p) (by omega) h

private theorem skip_ws_1 (buf : List Int) (p lim : Int) (hlt : p < lim)
    (h0 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = true)
    (h1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf (p + 1)) = false) :
    pdf_checked_skip_ws_typed buf p lim = p + 1 := by
  unfold pdf_checked_skip_ws_typed; dsimp only
  simp only [show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
  rw [skip_ws_step_go buf p lim (lim - p) (by omega) (by omega) hlt h0,
      skip_ws_step_stop buf (p + 1) lim (lim - p - 1) (by omega) h1]

private theorem skip_ws_end1 (buf : List Int) (p lim : Int) (heq : lim - p = 1)
    (h0 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed buf p) = true) :
    pdf_checked_skip_ws_typed buf p lim = lim := by
  unfold pdf_checked_skip_ws_typed; dsimp only
  simp only [show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
  rw [skip_ws_step_go buf p lim (lim - p) (by omega) (by omega) (by omega) h0]
  unfold pdf_checked_skip_ws_loop_typed
  simp only [show lim - p - 1 ≤ 0 by omega, ↓reduceDIte]; omega

private theorem skip_hsp_0 (buf : List Int) (p lim : Int)
    (h32 : pdf_checked_get_u8_typed buf p ≠ 32) (h9 : pdf_checked_get_u8_typed buf p ≠ 9) :
    pdf_checked_skip_hsp_typed buf p lim = p := by
  unfold pdf_checked_skip_hsp_typed; dsimp only
  by_cases hle : lim - p ≤ 0
  · simp only [hle, ↓reduceDIte]
  · simp only [hle, ↓reduceDIte]; exact skip_hsp_step_stop buf p lim (lim - p) (by omega) h32 h9

private theorem skip_hsp_1 (buf : List Int) (p lim : Int) (hlt : p < lim)
    (h0 : pdf_checked_get_u8_typed buf p = 32 ∨ pdf_checked_get_u8_typed buf p = 9)
    (h32 : pdf_checked_get_u8_typed buf (p + 1) ≠ 32) (h9 : pdf_checked_get_u8_typed buf (p + 1) ≠ 9) :
    pdf_checked_skip_hsp_typed buf p lim = p + 1 := by
  unfold pdf_checked_skip_hsp_typed; dsimp only
  simp only [show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
  rw [skip_hsp_step_go buf p lim (lim - p) (by omega) (by omega) hlt h0,
      skip_hsp_step_stop buf (p + 1) lim (lim - p - 1) (by omega) h32 h9]

private theorem count_digits_1 (buf : List Int) (p lim : Int) (hlt : p < lim)
    (h0 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf p) = true)
    (h1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (p + 1)) = false) :
    pdf_checked_count_digits_typed buf p lim = 1 := by
  unfold pdf_checked_count_digits_typed; dsimp only
  by_cases hc : lim - p < 16
  · simp only [hc, show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
    rw [count_digits_step_go buf p lim 0 (lim - p) (by omega) (by omega) hlt h0,
        count_digits_step_stop buf (p + 1) lim (0 + 1) (lim - p - 1) (by omega) h1]; omega
  · simp only [hc, show ¬ ((16 : Int) ≤ 0) by omega, ↓reduceDIte]
    rw [count_digits_step_go buf p lim 0 16 (by omega) (by omega) hlt h0,
        count_digits_step_stop buf (p + 1) lim (0 + 1) (16 - 1) (by omega) h1]; omega

private theorem count_digits_2 (buf : List Int) (p lim : Int) (hlt : p + 2 ≤ lim)
    (h0 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf p) = true)
    (h1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (p + 1)) = true)
    (h2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (p + 2)) = false) :
    pdf_checked_count_digits_typed buf p lim = 2 := by
  unfold pdf_checked_count_digits_typed; dsimp only
  by_cases hc : lim - p < 16
  · simp only [hc, show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
    rw [count_digits_step_go buf p lim 0 (lim - p) (by omega) (by omega) (by omega) h0,
        count_digits_step_go buf (p + 1) lim (0 + 1) (lim - p - 1) (by omega) (by omega) (by omega) h1,
        count_digits_step_stop buf (p + 1 + 1) lim (0 + 1 + 1) (lim - p - 1 - 1) (by omega) (by rwa [show p + 1 + 1 = p + 2 by omega])]; omega
  · simp only [hc, show ¬ ((16 : Int) ≤ 0) by omega, ↓reduceDIte]
    rw [count_digits_step_go buf p lim 0 16 (by omega) (by omega) (by omega) h0,
        count_digits_step_go buf (p + 1) lim (0 + 1) (16 - 1) (by omega) (by omega) (by omega) h1,
        count_digits_step_stop buf (p + 1 + 1) lim (0 + 1 + 1) (16 - 1 - 1) (by omega) (by rwa [show p + 1 + 1 = p + 2 by omega])]; omega

private theorem count_digits_3 (buf : List Int) (p lim : Int) (hlt : p + 3 ≤ lim)
    (h0 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf p) = true)
    (h1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (p + 1)) = true)
    (h2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (p + 2)) = true)
    (h3 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed buf (p + 3)) = false) :
    pdf_checked_count_digits_typed buf p lim = 3 := by
  unfold pdf_checked_count_digits_typed; dsimp only
  by_cases hc : lim - p < 16
  · simp only [hc, show ¬ (lim - p ≤ 0) by omega, ↓reduceDIte]
    rw [count_digits_step_go buf p lim 0 (lim - p) (by omega) (by omega) (by omega) h0,
        count_digits_step_go buf (p + 1) lim (0 + 1) (lim - p - 1) (by omega) (by omega) (by omega) h1,
        count_digits_step_go buf (p + 1 + 1) lim (0 + 1 + 1) (lim - p - 1 - 1) (by omega) (by omega) (by omega) (by rwa [show p + 1 + 1 = p + 2 by omega]),
        count_digits_step_stop buf (p + 1 + 1 + 1) lim (0 + 1 + 1 + 1) (lim - p - 1 - 1 - 1) (by omega) (by rwa [show p + 1 + 1 + 1 = p + 3 by omega])]; omega
  · simp only [hc, show ¬ ((16 : Int) ≤ 0) by omega, ↓reduceDIte]
    rw [count_digits_step_go buf p lim 0 16 (by omega) (by omega) (by omega) h0,
        count_digits_step_go buf (p + 1) lim (0 + 1) (16 - 1) (by omega) (by omega) (by omega) h1,
        count_digits_step_go buf (p + 1 + 1) lim (0 + 1 + 1) (16 - 1 - 1) (by omega) (by omega) (by omega) (by rwa [show p + 1 + 1 = p + 2 by omega]),
        count_digits_step_stop buf (p + 1 + 1 + 1) lim (0 + 1 + 1 + 1) (16 - 1 - 1 - 1) (by omega) (by rwa [show p + 1 + 1 + 1 = p + 3 by omega])]; omega

set_option maxRecDepth 2048 in
private theorem witness_minimal_buf_exists :
    ∃ buf : List Int,
      buf = pdf_checked_pdf_encode_minimal_into_typed (List.replicate 329 0) 0 ∧
      pdf_checked_pdf_validate_typed buf 0 329 14 100 4 4096 = 329 ∧
      pdf_checked_pdf_validate_into_typed buf 0 329 14 100 4 4096 pdf_checked_pdf_meta_new_typed =
        [329, 1, 4, 0, 186, 1, 4, 1, 4, 14] := by
  let b : List Int := rawMinimalPdf
  have hb_eq : b = pdf_checked_pdf_encode_minimal_into_typed (List.replicate 329 0) 0 :=
    rawMinimalPdf_eq_encode.symm
  have hlen : aU8VecLenTyped b = 329 := by decide
  have hhdr : pdf_checked_find_header_typed b 0 329 false = 0 := by decide
  have heof : pdf_checked_find_eof_typed b 0 329 = 323 := by
    unfold pdf_checked_find_eof_typed; dsimp only
    simp only [show (329 : Int) - 1024 < 0 by omega, show ¬ ((329 : Int) - 5 < 0) by omega, ↓reduceDIte]
    rw [rfind_eof_step_miss b (329 - 5) 329 (329 - 5 - 0) (by omega) (by decide),
        rfind_eof_step_hit b (329 - 5 - 1) 329 (329 - 5 - 0 - 1) (by omega) (by decide)]; rfl
  have htr : pdf_checked_trailing_ok_p_typed b 328 329 false = true := by decide
  have hsx : pdf_checked_parse_startxref_typed b 0 0 323 = 186 := by
    unfold pdf_checked_parse_startxref_typed; dsimp only
    simp only [show (323 : Int) - 1024 < 0 by omega, show ¬ ((323 : Int) - 9 < 0) by omega,
               show (323 : Int) - 9 = 314 by rfl, show (314 : Int) - 0 = 314 by rfl, ↓reduceDIte]
    have hkw : pdf_checked_rfind_startxref_loop_typed b 314 0 323 314 (by omega) = 309 := by
      rw [rfind_startxref_step_miss b 314 0 323 314 (by omega) (by decide),
          rfind_startxref_step_miss b (314 - 1) 0 323 (314 - 1) (by omega) (by decide),
          rfind_startxref_step_miss b (314 - 1 - 1) 0 323 (314 - 1 - 1) (by omega) (by decide),
          rfind_startxref_step_miss b (314 - 1 - 1 - 1) 0 323 (314 - 1 - 1 - 1) (by omega) (by decide),
          rfind_startxref_step_miss b (314 - 1 - 1 - 1 - 1) 0 323 (314 - 1 - 1 - 1 - 1) (by omega) (by decide),
          rfind_startxref_step_hit b (314 - 1 - 1 - 1 - 1 - 1) 0 323 (314 - 1 - 1 - 1 - 1 - 1) (by omega) (by decide)]; rfl
    have hcd : pdf_checked_count_digits_typed b 319 323 = 3 := count_digits_3 b 319 323 (by omega) (by decide) (by decide) (by decide) (by decide)
    have hpd : pdf_checked_parse_digits_typed b 319 3 = 186 :=
      parse_digits_3 b 319 1 8 6 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    simp only [hkw, show ¬ ((314 : Int) < 0) by omega, show ¬ ((309 : Int) < 0) by omega,
               show (309 : Int) + 9 = 318 by rfl,
               show pdf_checked_skip_eol_typed b 318 323 = 319 by decide,
               show ¬ ((319 : Int) < 0) by omega, hcd,
               show ¬ ((3 : Int) < 1) by omega, show ¬ ((3 : Int) > 15) by omega, decide_false,
               Bool.false_or, Bool.false_eq_true, hpd, show (319 : Int) + 3 = 322 by rfl,
               show pdf_checked_skip_eol_typed b 322 323 = 323 by decide,
               show (0 : Int) - 0 + 9 = 9 by rfl, show (323 : Int) - 0 = 323 by rfl,
               show (186 : Int) ≥ 9 by omega, show (186 : Int) < 323 by omega,
               decide_true, Bool.and_true, ↓reduceDIte]
  have hss : pdf_checked_xref_header_after_typed b 186 323 = 191 := by
    unfold pdf_checked_xref_header_after_typed
    simp only [show pdf_checked_match_xref_p_typed b 186 323 = true by decide,
               Bool.not_true, Bool.false_eq_true, show (186 : Int) + 4 = 190 by rfl,
               skip_hsp_0 b 190 323 (by decide) (by decide), ↓reduceDIte]; decide
  have hq0 : pdf_checked_skip_ws_typed b 191 323 = 191 := skip_ws_0 b 191 323 (by decide)
  have hd1 : pdf_checked_count_digits_typed b 191 323 = 1 := count_digits_1 b 191 323 (by omega) (by decide) (by decide)
  have hp1 : pdf_checked_parse_digits_typed b 191 1 = 0 := parse_digits_1 b 191 0 (by decide) (by omega)
  have hq1 : pdf_checked_skip_hsp_typed b 192 323 = 193 := skip_hsp_1 b 192 323 (by omega) (by decide) (by decide) (by decide)
  have hd2 : pdf_checked_count_digits_typed b 193 323 = 1 := count_digits_1 b 193 323 (by omega) (by decide) (by decide)
  have hp2 : pdf_checked_parse_digits_typed b 193 1 = 4 := parse_digits_1 b 193 4 (by decide) (by omega)
  have hq1b : pdf_checked_skip_hsp_typed b 194 323 = 194 := skip_hsp_0 b 194 323 (by decide) (by decide)
  have hent : pdf_checked_check_xref_entries_typed b 195 9 186 4 = true :=
    check_xref_entries_4 b 195 9 186
      (check_xref_entry_free b 195 9 186 (parse_digits_10_dec b 195 0 0 0 0 0 0 0 0 0 0 (by decide))
        (by decide) (parse_digits_5_dec b 206 6 5 5 3 5 (by decide)) (by decide) (by decide) (by decide))
      (check_xref_entry_inuse b 215 9 186 9 (parse_digits_10_dec b 215 0 0 0 0 0 0 0 0 0 9 (by decide))
        (by omega) (by omega) (by omega) (by decide) (parse_digits_5_dec b 226 0 0 0 0 0 (by decide)) (by decide) (by decide) (by decide))
      (check_xref_entry_inuse b 235 9 186 58 (parse_digits_10_dec b 235 0 0 0 0 0 0 0 0 5 8 (by decide))
        (by omega) (by omega) (by omega) (by decide) (parse_digits_5_dec b 246 0 0 0 0 0 (by decide)) (by decide) (by decide) (by decide))
      (check_xref_entry_inuse b 255 9 186 115 (parse_digits_10_dec b 255 0 0 0 0 0 0 0 1 1 5 (by decide))
        (by omega) (by omega) (by omega) (by decide) (parse_digits_5_dec b 266 0 0 0 0 0 (by decide)) (by decide) (by decide) (by decide))
  have hq_tr : pdf_checked_skip_ws_typed b 275 323 = 275 := skip_ws_0 b 275 323 (by decide)
  have hscan : pdf_checked_scan_xref_subs_loop_typed b 191 323 9 186 100 0 0 100 100 (by omega) = 275 := by
    unfold pdf_checked_scan_xref_subs_loop_typed
    have hstep1 : pdf_checked_scan_xref_sub_step_typed b 191 323 9 186 100 0 100 = 275 := by
      unfold pdf_checked_scan_xref_sub_step_typed; dsimp only
      simp only [hd1, hp1, show (191 : Int) + 1 = 192 by rfl, hq1, hd2, hp2,
                 show (193 : Int) + 1 = 194 by rfl, hq1b,
                 show pdf_checked_skip_eol_typed b 194 323 = 195 by decide, hent,
                 show ¬ ((1 : Int) < 1) by omega, show ¬ ((1 : Int) > 15) by omega,
                 show ¬ ((0 : Int) < 0) by omega, show ¬ ((193 : Int) ≤ 192) by omega,
                 show ¬ ((4 : Int) < 1) by omega, show ¬ ((195 : Int) < 0) by omega,
                 show ¬ ((0 : Int) > 100) by omega, show ¬ ((4 : Int) > 100 - 0) by omega,
                 show ¬ ((4 : Int) > 100) by omega,
                 show ¬ ((4 : Int) * 20 > 323 - 195) by omega,
                 decide_false, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]; rfl
    simp only [show ¬ ((100 : Int) ≤ 0) by omega, hq0,
               show pdf_checked_trailer_kw_at_p_typed b 191 323 = false by decide,
               show ¬ ((191 : Int) ≥ 323) by omega, hstep1, show ¬ ((275 : Int) < 0) by omega,
               Bool.false_eq_true, ↓reduceDIte]
    unfold pdf_checked_scan_xref_subs_loop_typed
    simp only [show (100 : Int) - 1 = 99 by rfl, show ¬ ((99 : Int) ≤ 0) by omega, hq_tr,
               show pdf_checked_trailer_kw_at_p_typed b 275 323 = true by decide,
               show (0 : Int) + 1 = 1 by rfl, show (1 : Int) > 0 by omega, ↓reduceDIte]
  have hstats : pdf_checked_xref_stats_loop_typed b 191 323 0 0 100 (by omega) = 4 * 1000001 + 4 := by
    unfold pdf_checked_xref_stats_loop_typed
    have hsn : pdf_checked_xref_sub_next_typed b 191 323 = 275 := by
      unfold pdf_checked_xref_sub_next_typed
      simp only [hd1, show (191 : Int) + 1 = 192 by rfl, hq1, hd2, hp2,
                 show (193 : Int) + 1 = 194 by rfl, hq1b,
                 show pdf_checked_skip_eol_typed b 194 323 = 195 by decide,
                 show ¬ ((195 : Int) < 0) by omega, ↓reduceDIte]; rfl
    have hse : pdf_checked_xref_sub_end_typed b 191 323 = 4 := by
      unfold pdf_checked_xref_sub_end_typed; simp only [hd1, hp1, show (191 : Int) + 1 = 192 by rfl, hq1, hd2, hp2]; rfl
    have hsc : pdf_checked_xref_sub_cnt_typed b 191 323 = 4 := by
      unfold pdf_checked_xref_sub_cnt_typed; simp only [hd1, show (191 : Int) + 1 = 192 by rfl, hq1, hd2, hp2]
    simp only [show ¬ ((100 : Int) ≤ 0) by omega, hq0, show ¬ ((191 : Int) ≥ 323) by omega,
               show pdf_checked_trailer_kw_at_p_typed b 191 323 = false by decide,
               hsn, show ¬ ((275 : Int) < 0) by omega, hse, hsc, show (4 : Int) > 0 by omega,
               Bool.false_eq_true, ↓reduceDIte]
    unfold pdf_checked_xref_stats_loop_typed
    simp only [show (100 : Int) - 1 = 99 by rfl, show ¬ ((99 : Int) ≤ 0) by omega, hq_tr,
               show ¬ ((275 : Int) ≥ 323) by omega,
               show pdf_checked_trailer_kw_at_p_typed b 275 323 = true by decide, ↓reduceDIte]; rfl
  have hdo : pdf_checked_skip_ws_typed b 282 323 = 283 := skip_ws_1 b 282 323 (by omega) (by decide) (by decide)
  have hdend : pdf_checked_find_dict_end_typed b 285 323 = 306 :=
    find_dict_end_of_all b 285 323 21 (by omega) (by decide) (by decide) (by decide)
  have ⟨hxstm, hszp, hprev, henc, hrp⟩ := trailer_2key_standard b 285 306 (by omega) (by omega) (by decide) (by decide) (by decide)
  have hsz : pdf_checked_parse_uint_typed b (pdf_checked_skip_ws_comments_typed b 291 306) 306 = 4 := by
    rw [skip_ws_comments_1 b 291 306 (by omega) (by decide) (by decide) (by decide)]
    rw [show (291 : Int) + 1 = 292 by rfl]
    unfold pdf_checked_parse_uint_typed
    simp only [count_digits_1 b 292 306 (by omega) (by decide) (by decide),
               show ¬ ((1 : Int) < 1) by omega, show ¬ ((1 : Int) > 15) by omega,
               show (292 : Int) + 1 = 293 by rfl,
               show pdf_checked_sep_at_or_end_p_typed b 293 306 = true by decide,
               Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    exact parse_digits_1 b 292 4 (by decide) (by omega)
  have href : pdf_checked_parse_indirect_ref_typed b 299 306 4 = 65536 := by
    unfold pdf_checked_parse_indirect_ref_typed
    simp only [skip_ws_comments_1 b 299 306 (by omega) (by decide) (by decide) (by decide),
               show (299 : Int) + 1 = 300 by rfl,
               count_digits_1 b 300 306 (by omega) (by decide) (by decide),
               show ¬ ((1 : Int) < 1) by omega, show ¬ ((1 : Int) > 15) by omega,
               decide_false, Bool.false_or, Bool.false_eq_true,
               parse_digits_1 b 300 1 (by decide) (by omega),
               show (300 : Int) + 1 = 301 by rfl,
               skip_ws_comments_1 b 301 306 (by omega) (by decide) (by decide) (by decide),
               show (301 : Int) + 1 = 302 by rfl,
               count_digits_1 b 302 306 (by omega) (by decide) (by decide),
               parse_digits_1 b 302 0 (by decide) (by omega),
               show (302 : Int) + 1 = 303 by rfl,
               skip_ws_comments_1 b 303 306 (by omega) (by decide) (by decide) (by decide),
               show (303 : Int) + 1 = 304 by rfl,
               show pdf_checked_get_u8_typed b 304 = 82 by decide,
               show pdf_checked_sep_at_or_end_p_typed b 305 306 = true by decide, ↓reduceDIte]; rfl
  have hlk : pdf_checked_xref_lookup_loop_typed b 191 323 1 0 100 (by omega) = 9 := by
    unfold pdf_checked_xref_lookup_loop_typed
    have hls : pdf_checked_xref_lookup_step_typed b 191 323 1 0 = 9 := by
      unfold pdf_checked_xref_lookup_step_typed
      simp only [hd1, hp1, show (191 : Int) + 1 = 192 by rfl, hq1, hd2, hp2,
                 show (193 : Int) + 1 = 194 by rfl, hq1b,
                 show pdf_checked_skip_eol_typed b 194 323 = 195 by decide,
                 show ¬ ((195 : Int) < 0) by omega, show (1 : Int) ≥ 0 by omega,
                 show (1 : Int) < 0 + 4 by omega, decide_true, Bool.and_true,
                 show (195 : Int) + (1 - 0) * 20 = 215 by rfl,
                 show (215 : Int) + 17 = 232 by rfl, show (215 : Int) + 11 = 226 by rfl,
                 show pdf_checked_get_u8_typed b 232 = 110 by decide,
                 parse_digits_5_dec b 226 0 0 0 0 0 (by decide),
                 parse_digits_10_dec b 215 0 0 0 0 0 0 0 0 0 9 (by decide),
                 ↓reduceDIte]; rfl
    simp only [show ¬ ((100 : Int) ≤ 0) by omega, hq0, show ¬ ((191 : Int) ≥ 323) by omega,
               show pdf_checked_trailer_kw_at_p_typed b 191 323 = false by decide,
               Bool.false_eq_true, hls, show (9 : Int) > -100 by omega, ↓reduceDIte]
  have hobj : pdf_checked_check_obj_header_p_typed b 9 323 1 0 = true := by
    unfold pdf_checked_check_obj_header_p_typed; dsimp only
    simp only [count_digits_1 b 9 323 (by omega) (by decide) (by decide),
               show ¬ ((1 : Int) < 1) by omega, show ¬ ((1 : Int) > 15) by omega,
               decide_false, Bool.false_or, Bool.false_eq_true,
               parse_digits_1 b 9 1 (by decide) (by omega),
               show (9 : Int) + 1 = 10 by rfl,
               skip_ws_1 b 10 323 (by omega) (by decide) (by decide),
               show (10 : Int) + 1 = 11 by rfl,
               count_digits_1 b 11 323 (by omega) (by decide) (by decide),
               parse_digits_1 b 11 0 (by decide) (by omega),
               show (11 : Int) + 1 = 12 by rfl,
               skip_ws_1 b 12 323 (by omega) (by decide) (by decide),
               show (12 : Int) + 1 = 13 by rfl,
               show (13 : Int) + 3 = 16 by rfl,
               show (11 : Int) > 10 by omega, show (13 : Int) > 12 by omega,
               show pdf_checked_match_obj_p_typed b 13 323 = true by decide,
               show pdf_checked_sep_at_or_end_p_typed b 16 323 = true by decide, ↓reduceDIte]
  have hact : pdf_checked_scan_active_typed b 0 329 = false := by
    have hbl : (329 : Int) = (b.length : Int) := by decide
    rw [hbl]
    exact scan_active_false_pdf_classic b 323 (by decide) (by decide) (by decide)
      (skip_comment_of_all b 1 (b.length : Int) 7 (by decide) (by decide) (by decide))
      (skip_comment_of_all b ((323 : Nat) + 1) (b.length : Int) 4 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have hfin : pdf_checked_finish_chain_typed b 0 329 0 323 14 186 1 4 1 0 9 4 pdf_checked_pdf_meta_new_typed =
      [329, 1, 4, 0, 186, 1, 4, 1, 4, 14] := by
    unfold pdf_checked_finish_chain_typed
    simp only [show ¬ ((9 : Int) < 0) by omega, show (0 : Int) + 9 = 9 by rfl, hobj,
               Bool.not_true, Bool.false_eq_true, show pdf_checked_flag_set_p_typed 14 4 = true by decide,
               show (0 : Int) + 329 = 329 by rfl, hact, ↓reduceDIte]
    decide
  have hval : pdf_checked_pdf_validate_into_typed b 0 329 14 100 4 4096 pdf_checked_pdf_meta_new_typed =
      [329, 1, 4, 0, 186, 1, 4, 1, 4, 14] := by
    have hstep : pdf_checked_validate_chain_step_typed b 0 329 0 323 323 14 100 4 186 186 0 0 0 0 (-1) 0
        pdf_checked_pdf_meta_new_typed = [329, 1, 4, 0, 186, 1, 4, 1, 4, 14] := by
      rw [validate_1sec_step_eval b pdf_checked_pdf_meta_new_typed 329 14 0 323 186 191 275 285 306 291 4 (-1) 299 9
            hss (by omega) hscan (by omega) hstats hdo (by decide) hdend (by omega) hxstm hszp (by omega)
            hsz (by omega) (by omega) hprev henc (Or.inr ⟨by omega, by omega⟩) hrp (by omega) href hlk (by omega)]
      exact hfin
    exact validate_1sec_dispatch b pdf_checked_pdf_meta_new_typed 329 14 0 323 186
      (by decide) hlen (by omega) (by omega) (by omega) (by omega)
      hhdr (by omega) heof (by omega) htr hsx (by omega)
      [329, 1, 4, 0, 186, 1, 4, 1, 4, 14] hstep (by decide)
  refine ⟨b, hb_eq, ?_, hval⟩
  unfold pdf_checked_pdf_validate_typed
  rw [hval]; decide

private noncomputable def witnessMinimalBuf : List Int :=
  Classical.choose witness_minimal_buf_exists

/-- Theorem 20 (Witness 1): Canonical minimal PDF 1.4 encoder round-trips through `pdf-validate-into` under `flags = 14`. -/
theorem witness_encode_minimal_roundtrip_flags14 :
    witnessMinimalBuf = pdf_checked_pdf_encode_minimal_into_typed (List.replicate 329 0) 0 ∧
    pdf_checked_pdf_validate_typed witnessMinimalBuf 0 329 14 100 4 4096 = 329 ∧
    pdf_checked_pdf_valid_p_typed witnessMinimalBuf 0 329 14 100 4 4096 = true ∧
    pdf_checked_pdf_validate_into_typed witnessMinimalBuf 0 329 14 100 4 4096
      pdf_checked_pdf_meta_new_typed = [329, 1, 4, 0, 186, 1, 4, 1, 4, 14] := by
  have hs : witnessMinimalBuf = pdf_checked_pdf_encode_minimal_into_typed (List.replicate 329 0) 0 ∧
      pdf_checked_pdf_validate_typed witnessMinimalBuf 0 329 14 100 4 4096 = 329 ∧
      pdf_checked_pdf_validate_into_typed witnessMinimalBuf 0 329 14 100 4 4096 pdf_checked_pdf_meta_new_typed =
        [329, 1, 4, 0, 186, 1, 4, 1, 4, 14] :=
    Classical.choose_spec witness_minimal_buf_exists
  refine ⟨hs.1, hs.2.1, ?_, hs.2.2⟩
  exact ((pdf_validate_and_valid_p_equivalence_universal witnessMinimalBuf 0 329 14 100 4 4096).2.2).mpr
    (by rw [hs.2.1]; omega)

private theorem scan_xref_sub_step_2 (b : List Int) (q lim min_off cur_xref : Int)
    (hd1 : pdf_checked_count_digits_typed b q lim = 1)
    (hp1 : pdf_checked_parse_digits_typed b q 1 = 0)
    (hq1 : pdf_checked_skip_hsp_typed b (q + 1) lim = q + 2)
    (hd2 : pdf_checked_count_digits_typed b (q + 2) lim = 1)
    (hp2 : pdf_checked_parse_digits_typed b (q + 2) 1 = 2)
    (hq1b : pdf_checked_skip_hsp_typed b (q + 3) lim = q + 3)
    (heol : pdf_checked_skip_eol_typed b (q + 3) lim = q + 4)
    (hent : pdf_checked_check_xref_entries_typed b (q + 4) min_off cur_xref 2 = true)
    (h0 : 0 ≤ q + 4) (hlim : q + 44 ≤ lim) :
    pdf_checked_scan_xref_sub_step_typed b q lim min_off cur_xref 100 0 100 = q + 44 := by
  unfold pdf_checked_scan_xref_sub_step_typed
  simp only [hd1, show ¬ ((1 : Int) < 1) by decide, show ¬ ((1 : Int) > 15) by decide,
             decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceDIte,
             hp1, hq1, hd2, hp2, show q + 2 + 1 = q + 3 by omega, hq1b, heol, hent,
             show ¬ ((0 : Int) < 0) by decide, show ¬ (q + 2 ≤ q + 1) by omega,
             show ¬ ((2 : Int) < 1) by decide, show ¬ (q + 4 < 0) by omega,
             show ¬ ((0 : Int) > 100) by decide, show ¬ ((2 : Int) > 100 - 0) by decide,
             show ¬ ((2 : Int) > 100) by decide,
             show ¬ ((2 : Int) * 20 > lim - (q + 4)) by omega, Bool.not_true]
  omega

private theorem scan_xref_subs_1sub (b : List Int) (p lim min_off cur_xref nxt : Int)
    (hq0 : pdf_checked_skip_ws_typed b p lim = p)
    (hntr : pdf_checked_trailer_kw_at_p_typed b p lim = false)
    (hlt : p < lim)
    (hstep : pdf_checked_scan_xref_sub_step_typed b p lim min_off cur_xref 100 0 100 = nxt)
    (hnxt0 : 0 ≤ nxt)
    (hq1 : pdf_checked_skip_ws_typed b nxt lim = nxt)
    (htr : pdf_checked_trailer_kw_at_p_typed b nxt lim = true) :
    pdf_checked_scan_xref_subs_loop_typed b p lim min_off cur_xref 100 0 0 100 100 (by omega) = nxt := by
  rw [pdf_checked_scan_xref_subs_loop_typed]
  simp only [show ¬ ((100 : Int) ≤ 0) by omega, hq0, hntr, show ¬ (p ≥ lim) by omega,
             hstep, show ¬ (nxt < 0) by omega, Bool.false_eq_true, ↓reduceDIte]
  rw [pdf_checked_scan_xref_subs_loop_typed]
  simp only [show ¬ ((100 : Int) - 1 ≤ 0) by omega, hq1, htr, show (0 : Int) + 1 > 0 by omega, ↓reduceDIte]

private theorem xref_stats_1sub (b : List Int) (p lim nxt se cnt : Int)
    (hq0 : pdf_checked_skip_ws_typed b p lim = p)
    (hlt : p < lim)
    (hntr : pdf_checked_trailer_kw_at_p_typed b p lim = false)
    (hsn : pdf_checked_xref_sub_next_typed b p lim = nxt)
    (hnxt0 : 0 ≤ nxt)
    (hse : pdf_checked_xref_sub_end_typed b p lim = se)
    (hse0 : 0 < se)
    (hsc : pdf_checked_xref_sub_cnt_typed b p lim = cnt)
    (hq1 : pdf_checked_skip_ws_typed b nxt lim = nxt)
    (htr : pdf_checked_trailer_kw_at_p_typed b nxt lim = true) :
    pdf_checked_xref_stats_loop_typed b p lim 0 0 100 (by omega) = se * 1000001 + cnt := by
  rw [pdf_checked_xref_stats_loop_typed]
  simp only [show ¬ ((100 : Int) ≤ 0) by omega, hq0, show ¬ (p ≥ lim) by omega, hntr,
             hsn, show ¬ (nxt < 0) by omega, hse, hsc, hse0, Bool.false_eq_true, ↓reduceDIte]
  rw [pdf_checked_xref_stats_loop_typed]
  simp only [show ¬ ((100 : Int) - 1 ≤ 0) by omega, hq1, htr, ↓reduceDIte, Int.zero_add]
  by_cases hge : nxt ≥ lim <;> simp only [hge, ↓reduceDIte]

private theorem compact_2obj_startxref (b : List Int) (hdr eof sxref hsx_d0 hsx_d1 : Int)
    (hhdr0 : 0 ≤ hdr) (hsx_eq : sxref = hsx_d0 * 10 + hsx_d1)
    (hsx_r0 : 0 ≤ hsx_d0 ∧ hsx_d0 ≤ 9) (hsx_r1 : 0 ≤ hsx_d1 ∧ hsx_d1 ≤ 9)
    (hsx_min : hdr + 9 ≤ sxref) (hsx_lt : sxref < eof)
    (heof_ge : hdr + 13 ≤ eof) (heof_lt : eof < hdr + 1024)
    (hsx_kw_miss0 : pdf_checked_startxref_at_p_typed b (eof - 9) hdr eof = false)
    (hsx_kw_miss1 : pdf_checked_startxref_at_p_typed b (eof - 10) hdr eof = false)
    (hsx_kw_miss2 : pdf_checked_startxref_at_p_typed b (eof - 11) hdr eof = false)
    (hsx_kw_miss3 : pdf_checked_startxref_at_p_typed b (eof - 12) hdr eof = false)
    (hsx_kw_hit : pdf_checked_startxref_at_p_typed b (eof - 13) hdr eof = true)
    (hsx_eol0 : pdf_checked_skip_eol_typed b (eof - 4) eof = eof - 3)
    (hsx_dg0 : pdf_checked_get_u8_typed b (eof - 3) = hsx_d0 + 48)
    (hsx_dg1 : pdf_checked_get_u8_typed b (eof - 2) = hsx_d1 + 48)
    (hsx_ndg : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (eof - 1)) = false)
    (hsx_eol1 : pdf_checked_skip_eol_typed b (eof - 1) eof = eof) :
    pdf_checked_parse_startxref_typed b 0 hdr eof = sxref := by
  unfold pdf_checked_parse_startxref_typed; dsimp only
  simp only [show eof - 1024 < hdr by omega, show ¬ (eof - 9 < hdr) by omega, ↓reduceDIte]
  have hkw : pdf_checked_rfind_startxref_loop_typed b (eof - 9) hdr eof (eof - 9 - hdr) (by omega) = eof - 13 := by
    rw [rfind_startxref_step_miss b (eof - 9) hdr eof (eof - 9 - hdr) (by omega) hsx_kw_miss0,
        rfind_startxref_step_miss b (eof - 9 - 1) hdr eof (eof - 9 - hdr - 1) (by omega) (by rwa [show eof - 9 - 1 = eof - 10 by omega]),
        rfind_startxref_step_miss b (eof - 9 - 1 - 1) hdr eof (eof - 9 - hdr - 1 - 1) (by omega) (by rwa [show eof - 9 - 1 - 1 = eof - 11 by omega]),
        rfind_startxref_step_miss b (eof - 9 - 1 - 1 - 1) hdr eof (eof - 9 - hdr - 1 - 1 - 1) (by omega) (by rwa [show eof - 9 - 1 - 1 - 1 = eof - 12 by omega]),
        rfind_startxref_step_hit b (eof - 9 - 1 - 1 - 1 - 1) hdr eof (eof - 9 - hdr - 1 - 1 - 1 - 1) (by omega) (by rwa [show eof - 9 - 1 - 1 - 1 - 1 = eof - 13 by omega])]
    omega
  have hcd : pdf_checked_count_digits_typed b (eof - 3) eof = 2 := by
    apply count_digits_2 b (eof - 3) eof (by omega)
    · unfold pdf_checked_digit_p_typed; rw [hsx_dg0]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · unfold pdf_checked_digit_p_typed; rw [show eof - 3 + 1 = eof - 2 by omega, hsx_dg1]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · rwa [show eof - 3 + 2 = eof - 1 by omega]
  have hpd : pdf_checked_parse_digits_typed b (eof - 3) 2 = sxref := by
    rw [hsx_eq]
    exact parse_digits_2 b (eof - 3) hsx_d0 hsx_d1 hsx_dg0 hsx_r0 (by rwa [show eof - 3 + 1 = eof - 2 by omega]) hsx_r1
  simp only [hkw, show ¬ (eof - 13 < 0) by omega, show eof - 13 + 9 = eof - 4 by omega,
             hsx_eol0, show ¬ (eof - 3 < 0) by omega, hcd,
             show ¬ ((2 : Int) < 1) by decide, show ¬ ((2 : Int) > 15) by decide,
             decide_false, Bool.false_or, Bool.false_eq_true, hpd,
             show eof - 3 + 2 = eof - 1 by omega, hsx_eol1,
             show hdr - 0 + 9 = hdr + 9 by omega, show eof - 0 = eof by omega,
             show sxref ≥ hdr + 9 by omega, hsx_lt,
             decide_true, Bool.and_true, ↓reduceDIte]

private theorem eval_2obj_xref (b : List Int) (hdr eof sxref : Int)
    (hhdr0 : 0 ≤ hdr) (hsx_min : hdr + 10 ≤ sxref) (hlim : sxref + 49 ≤ eof)
    (hxref_m : pdf_checked_match_xref_p_typed b sxref eof = true)
    (hxref_nh0 : pdf_checked_get_u8_typed b (sxref + 4) ≠ 32 ∧ pdf_checked_get_u8_typed b (sxref + 4) ≠ 9)
    (hxref_eol : pdf_checked_skip_eol_typed b (sxref + 4) eof = sxref + 5)
    (hsub_nws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 5)) = false)
    (hsub_ntr : pdf_checked_trailer_kw_at_p_typed b (sxref + 5) eof = false)
    (hsub_d1 : pdf_checked_get_u8_typed b (sxref + 5) = 48)
    (hsub_nd1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 6)) = false)
    (hsub_sp : pdf_checked_get_u8_typed b (sxref + 6) = 32)
    (hsub_d2 : pdf_checked_get_u8_typed b (sxref + 7) = 50)
    (hsub_nd2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 8)) = false)
    (hsub_nh2 : pdf_checked_get_u8_typed b (sxref + 8) ≠ 32 ∧ pdf_checked_get_u8_typed b (sxref + 8) ≠ 9)
    (hsub_eol : pdf_checked_skip_eol_typed b (sxref + 8) eof = sxref + 9)
    (he0 : pdf_checked_check_xref_entry_typed b (sxref + 9) (hdr + 9) sxref = true)
    (he1_off : pdf_checked_parse_digits_typed b (sxref + 29) 10 = hdr + 9)
    (he1_sp1 : pdf_checked_get_u8_typed b (sxref + 39) = 32)
    (he1_gen : pdf_checked_parse_digits_typed b (sxref + 40) 5 = 0)
    (he1_sp2 : pdf_checked_get_u8_typed b (sxref + 45) = 32)
    (he1_typ : pdf_checked_get_u8_typed b (sxref + 46) = 110)
    (he1_eol : pdf_checked_xref_eol_ok_p_typed (pdf_checked_get_u8_typed b (sxref + 47))
                 (pdf_checked_get_u8_typed b (sxref + 48)) = true)
    (htr_nws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 49)) = false)
    (htr_kw : pdf_checked_trailer_kw_at_p_typed b (sxref + 49) eof = true) :
    pdf_checked_xref_header_after_typed b sxref eof = sxref + 5 ∧
    pdf_checked_scan_xref_subs_loop_typed b (sxref + 5) eof (hdr + 9) sxref 100 0 0 100 100 (by decide) = sxref + 49 ∧
    pdf_checked_xref_stats_loop_typed b (sxref + 5) eof 0 0 100 (by decide) = 2 * 1000001 + 2 ∧
    pdf_checked_xref_lookup_loop_typed b (sxref + 5) eof 1 0 100 (by decide) = hdr + 9 := by
  have hss : pdf_checked_xref_header_after_typed b sxref eof = sxref + 5 := by
    unfold pdf_checked_xref_header_after_typed
    simp only [hxref_m, Bool.not_true, Bool.false_eq_true,
               skip_hsp_0 b (sxref + 4) eof hxref_nh0.1 hxref_nh0.2, hxref_eol, ↓reduceDIte]
  have hq0 : pdf_checked_skip_ws_typed b (sxref + 5) eof = sxref + 5 :=
    skip_ws_0 b (sxref + 5) eof hsub_nws
  have hd1 : pdf_checked_count_digits_typed b (sxref + 5) eof = 1 :=
    count_digits_1 b (sxref + 5) eof (by omega)
      (by unfold pdf_checked_digit_p_typed; rw [hsub_d1]; decide)
      (by rwa [show sxref + 5 + 1 = sxref + 6 by omega])
  have hp1 : pdf_checked_parse_digits_typed b (sxref + 5) 1 = 0 :=
    parse_digits_1 b (sxref + 5) 0 (by omega) (by omega)
  have hq1 : pdf_checked_skip_hsp_typed b (sxref + 6) eof = sxref + 7 := by
    have := skip_hsp_1 b (sxref + 6) eof (by omega) (Or.inl hsub_sp)
      (by rw [show sxref + 6 + 1 = sxref + 7 by omega, hsub_d2]; omega)
      (by rw [show sxref + 6 + 1 = sxref + 7 by omega, hsub_d2]; omega)
    omega
  have hd2 : pdf_checked_count_digits_typed b (sxref + 7) eof = 1 :=
    count_digits_1 b (sxref + 7) eof (by omega)
      (by unfold pdf_checked_digit_p_typed; rw [hsub_d2]; decide)
      (by rwa [show sxref + 7 + 1 = sxref + 8 by omega])
  have hp2 : pdf_checked_parse_digits_typed b (sxref + 7) 1 = 2 :=
    parse_digits_1 b (sxref + 7) 2 (by omega) (by omega)
  have hq1b : pdf_checked_skip_hsp_typed b (sxref + 8) eof = sxref + 8 :=
    skip_hsp_0 b (sxref + 8) eof hsub_nh2.1 hsub_nh2.2
  have he1 : pdf_checked_check_xref_entry_typed b (sxref + 9 + 20) (hdr + 9) sxref = true := by
    rw [show sxref + 9 + 20 = sxref + 29 by omega]
    exact check_xref_entry_inuse b (sxref + 29) (hdr + 9) sxref (hdr + 9) he1_off (by omega) (by omega) (by omega)
      (by rwa [show sxref + 29 + 10 = sxref + 39 by omega])
      (by rwa [show sxref + 29 + 11 = sxref + 40 by omega])
      (by rwa [show sxref + 29 + 16 = sxref + 45 by omega])
      (by rwa [show sxref + 29 + 17 = sxref + 46 by omega])
      (by rw [show sxref + 29 + 18 = sxref + 47 by omega,
              show sxref + 29 + 19 = sxref + 48 by omega]; exact he1_eol)
  have hent : pdf_checked_check_xref_entries_typed b (sxref + 9) (hdr + 9) sxref 2 = true :=
    check_xref_entries_2 b (sxref + 9) (hdr + 9) sxref he0 he1
  have hq_tr : pdf_checked_skip_ws_typed b (sxref + 49) eof = sxref + 49 :=
    skip_ws_0 b (sxref + 49) eof htr_nws
  have h51 : sxref + 5 + 1 = sxref + 6 := by rw [Int.add_assoc]; rfl
  have h52 : sxref + 5 + 2 = sxref + 7 := by rw [Int.add_assoc]; rfl
  have h53 : sxref + 5 + 3 = sxref + 8 := by rw [Int.add_assoc]; rfl
  have h54 : sxref + 5 + 4 = sxref + 9 := by rw [Int.add_assoc]; rfl
  have h544 : sxref + 5 + 44 = sxref + 49 := by rw [Int.add_assoc]; rfl
  have hscan : pdf_checked_scan_xref_subs_loop_typed b (sxref + 5) eof (hdr + 9) sxref 100 0 0 100 100 (by decide) = sxref + 49 := by
    have hstep1 : pdf_checked_scan_xref_sub_step_typed b (sxref + 5) eof (hdr + 9) sxref 100 0 100 = sxref + 49 := by
      rw [← h544]
      exact scan_xref_sub_step_2 b (sxref + 5) eof (hdr + 9) sxref hd1 hp1
        (by rw [h51, h52]; exact hq1) (by rw [h52]; exact hd2) (by rw [h52]; exact hp2)
        (by rw [h53]; exact hq1b) (by rw [h53, h54]; exact hsub_eol) (by rw [h54]; exact hent)
        (by omega) (by omega)
    exact scan_xref_subs_1sub b (sxref + 5) eof (hdr + 9) sxref (sxref + 49)
      hq0 hsub_ntr (by omega) hstep1 (by omega) hq_tr htr_kw
  have hstats : pdf_checked_xref_stats_loop_typed b (sxref + 5) eof 0 0 100 (by decide) = 2 * 1000001 + 2 := by
    have hsn : pdf_checked_xref_sub_next_typed b (sxref + 5) eof = sxref + 49 := by
      unfold pdf_checked_xref_sub_next_typed; dsimp only
      rw [hd1, h51, hq1, hd2, hp2, show sxref + 7 + 1 = sxref + 8 by omega, hq1b, hsub_eol]
      simp only [show ¬ (sxref + 9 < 0) by omega, ↓reduceDIte]; omega
    have hse : pdf_checked_xref_sub_end_typed b (sxref + 5) eof = 2 := by
      unfold pdf_checked_xref_sub_end_typed; dsimp only
      rw [hd1, hp1, h51, hq1, hd2, hp2]; rfl
    have hsc : pdf_checked_xref_sub_cnt_typed b (sxref + 5) eof = 2 := by
      unfold pdf_checked_xref_sub_cnt_typed; dsimp only
      rw [hd1, h51, hq1, hd2, hp2]
    exact xref_stats_1sub b (sxref + 5) eof (sxref + 49) 2 2
      hq0 (by omega) hsub_ntr hsn (by omega) hse (by decide) hsc hq_tr htr_kw
  have hlk : pdf_checked_xref_lookup_loop_typed b (sxref + 5) eof 1 0 100 (by decide) = hdr + 9 := by
    unfold pdf_checked_xref_lookup_loop_typed
    have hls : pdf_checked_xref_lookup_step_typed b (sxref + 5) eof 1 0 = hdr + 9 := by
      unfold pdf_checked_xref_lookup_step_typed; dsimp only
      rw [hd1, hp1, h51, hq1, hd2, hp2, show sxref + 7 + 1 = sxref + 8 by omega, hq1b, hsub_eol]
      simp only [show ¬ (sxref + 9 < 0) by omega, show (1 : Int) ≥ 0 by decide,
                 show (1 : Int) < 0 + 2 by decide, decide_true, Bool.and_true,
                 show sxref + 9 + (1 - 0) * 20 = sxref + 29 by omega,
                 show sxref + 29 + 17 = sxref + 46 by omega,
                 show sxref + 29 + 11 = sxref + 40 by omega,
                 he1_typ, he1_gen, he1_off, ↓reduceDIte]
    simp only [show ¬ ((100 : Int) ≤ 0) by decide, hq0, show ¬ (sxref + 5 ≥ eof) by omega,
               hsub_ntr, Bool.false_eq_true, hls, show hdr + 9 > -100 by omega, ↓reduceDIte]
  exact ⟨hss, hscan, hstats, hlk⟩

private theorem eval_2obj_trailer_obj (b : List Int) (hdr eof sxref dlen : Int)
    (hhdr0 : 0 ≤ hdr) (hsx_min : hdr + 10 ≤ sxref) (hdlen_ge : 21 ≤ dlen)
    (hsub_pos : sxref + 5 + 44 + 10 + dlen + 2 ≤ eof)
    (hdo_ws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 56)) = true)
    (hdo_nws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 57)) = false)
    (hsz_ws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 65)) = true)
    (hsz_nws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 66)) = false)
    (hsz_dg : pdf_checked_get_u8_typed b (sxref + 66) = 50)
    (hsz_ndg : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 67)) = false)
    (hsz_sep : pdf_checked_sep_at_or_end_p_typed b (sxref + 67) (sxref + 59 + dlen) = true)
    (hrp_ws0 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 73)) = true)
    (hrp_nws0 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 74)) = false)
    (hrp_d1 : pdf_checked_get_u8_typed b (sxref + 74) = 49)
    (hrp_nd1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 75)) = false)
    (hrp_ws1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 75)) = true)
    (hrp_nws1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 76)) = false)
    (hrp_d2 : pdf_checked_get_u8_typed b (sxref + 76) = 48)
    (hrp_nd2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 77)) = false)
    (hrp_ws2 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 77)) = true)
    (hrp_nws2 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 78)) = false)
    (hrp_R : pdf_checked_get_u8_typed b (sxref + 78) = 82)
    (hrp_sep : pdf_checked_sep_at_or_end_p_typed b (sxref + 79) (sxref + 59 + dlen) = true)
    (hobj_d1 : pdf_checked_get_u8_typed b (hdr + 9) = 49)
    (hobj_nd1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (hdr + 10)) = false)
    (hobj_ws1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (hdr + 10)) = true)
    (hobj_nws1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (hdr + 11)) = false)
    (hobj_d2 : pdf_checked_get_u8_typed b (hdr + 11) = 48)
    (hobj_nd2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (hdr + 12)) = false)
    (hobj_ws2 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (hdr + 12)) = true)
    (hobj_nws2 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (hdr + 13)) = false)
    (hobj_m : pdf_checked_match_obj_p_typed b (hdr + 13) eof = true)
    (hobj_sep : pdf_checked_sep_at_or_end_p_typed b (hdr + 16) eof = true) :
    pdf_checked_skip_ws_typed b (sxref + 49 + 7) eof = sxref + 57 ∧
    pdf_checked_parse_uint_typed b (pdf_checked_skip_ws_comments_typed b (sxref + 65) (sxref + 59 + dlen)) (sxref + 59 + dlen) = 2 ∧
    pdf_checked_parse_indirect_ref_typed b (sxref + 73) (sxref + 59 + dlen) 2 = 65536 ∧
    pdf_checked_check_obj_header_p_typed b (hdr + 9) eof 1 0 = true := by
  have hdo : pdf_checked_skip_ws_typed b (sxref + 49 + 7) eof = sxref + 57 := by
    rw [show sxref + 49 + 7 = sxref + 56 by omega]
    have := skip_ws_1 b (sxref + 56) eof (by omega) hdo_ws (by rwa [show sxref + 56 + 1 = sxref + 57 by omega])
    omega
  have hsz : pdf_checked_parse_uint_typed b (pdf_checked_skip_ws_comments_typed b (sxref + 65) (sxref + 59 + dlen)) (sxref + 59 + dlen) = 2 := by
    have hw := skip_ws_comments_1 b (sxref + 65) (sxref + 59 + dlen) (by omega) hsz_ws
      (by rwa [show sxref + 65 + 1 = sxref + 66 by omega])
      (by rw [show sxref + 65 + 1 = sxref + 66 by omega, hsz_dg]; decide)
    rw [hw, show sxref + 65 + 1 = sxref + 66 by omega]
    unfold pdf_checked_parse_uint_typed; dsimp only
    have hc := count_digits_1 b (sxref + 66) (sxref + 59 + dlen) (by omega)
      (by unfold pdf_checked_digit_p_typed; rw [hsz_dg]; decide)
      (by rwa [show sxref + 66 + 1 = sxref + 67 by omega])
    rw [hc, show sxref + 66 + 1 = sxref + 67 by omega, hsz_sep]
    simp only [show ¬ ((1 : Int) < 1) by decide, show ¬ ((1 : Int) > 15) by decide,
               Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    exact parse_digits_1 b (sxref + 66) 2 (by omega) (by omega)
  have href : pdf_checked_parse_indirect_ref_typed b (sxref + 73) (sxref + 59 + dlen) 2 = 65536 := by
    unfold pdf_checked_parse_indirect_ref_typed; dsimp only
    have hw0 := skip_ws_comments_1 b (sxref + 73) (sxref + 59 + dlen) (by omega) hrp_ws0
      (by rwa [show sxref + 73 + 1 = sxref + 74 by omega])
      (by rw [show sxref + 73 + 1 = sxref + 74 by omega, hrp_d1]; decide)
    have hc1 := count_digits_1 b (sxref + 74) (sxref + 59 + dlen) (by omega)
      (by unfold pdf_checked_digit_p_typed; rw [hrp_d1]; decide) (by rwa [show sxref + 74 + 1 = sxref + 75 by omega])
    have hw1 := skip_ws_comments_1 b (sxref + 75) (sxref + 59 + dlen) (by omega) hrp_ws1
      (by rwa [show sxref + 75 + 1 = sxref + 76 by omega])
      (by rw [show sxref + 75 + 1 = sxref + 76 by omega, hrp_d2]; decide)
    have hc2 := count_digits_1 b (sxref + 76) (sxref + 59 + dlen) (by omega)
      (by unfold pdf_checked_digit_p_typed; rw [hrp_d2]; decide) (by rwa [show sxref + 76 + 1 = sxref + 77 by omega])
    have hw2 := skip_ws_comments_1 b (sxref + 77) (sxref + 59 + dlen) (by omega) hrp_ws2
      (by rwa [show sxref + 77 + 1 = sxref + 78 by omega])
      (by rw [show sxref + 77 + 1 = sxref + 78 by omega, hrp_R]; decide)
    have hpd1 := parse_digits_1 b (sxref + 74) 1 (by omega) (by omega)
    have hpd2 := parse_digits_1 b (sxref + 76) 0 (by omega) (by omega)
    rw [hw0, show sxref + 73 + 1 = sxref + 74 by omega, hc1, hpd1,
        show sxref + 74 + 1 = sxref + 75 by omega, hw1,
        show sxref + 75 + 1 = sxref + 76 by omega, hc2, hpd2,
        show sxref + 76 + 1 = sxref + 77 by omega, hw2,
        show sxref + 77 + 1 = sxref + 78 by omega,
        show sxref + 78 + 1 = sxref + 79 by omega, hrp_R, hrp_sep]
    simp only [show ¬ ((1 : Int) < 1) by decide, show ¬ ((1 : Int) > 15) by decide,
               decide_false, Bool.false_or, Bool.false_eq_true,
               show (1 : Int) ≥ 1 by decide, show (1 : Int) < 2 by decide,
               show (0 : Int) ≥ 0 by decide, show (0 : Int) ≤ 65535 by decide,
               show sxref + 78 < sxref + 59 + dlen by omega,
               show sxref + 76 > sxref + 75 by omega,
               show sxref + 78 > sxref + 77 by omega, ↓reduceDIte]; rfl
  have hobj : pdf_checked_check_obj_header_p_typed b (hdr + 9) eof 1 0 = true := by
    unfold pdf_checked_check_obj_header_p_typed; dsimp only
    have hc1 := count_digits_1 b (hdr + 9) eof (by omega)
      (by unfold pdf_checked_digit_p_typed; rw [hobj_d1]; decide) (by rwa [show hdr + 9 + 1 = hdr + 10 by omega])
    have hw1 := skip_ws_1 b (hdr + 10) eof (by omega) hobj_ws1 (by rwa [show hdr + 10 + 1 = hdr + 11 by omega])
    have hc2 := count_digits_1 b (hdr + 11) eof (by omega)
      (by unfold pdf_checked_digit_p_typed; rw [hobj_d2]; decide) (by rwa [show hdr + 11 + 1 = hdr + 12 by omega])
    have hw2 := skip_ws_1 b (hdr + 12) eof (by omega) hobj_ws2 (by rwa [show hdr + 12 + 1 = hdr + 13 by omega])
    have hpd1 := parse_digits_1 b (hdr + 9) 1 (by omega) (by omega)
    have hpd2 := parse_digits_1 b (hdr + 11) 0 (by omega) (by omega)
    rw [hc1, hpd1, show hdr + 9 + 1 = hdr + 10 by omega, hw1,
        show hdr + 10 + 1 = hdr + 11 by omega, hc2, hpd2,
        show hdr + 11 + 1 = hdr + 12 by omega, hw2,
        show hdr + 12 + 1 = hdr + 13 by omega, show hdr + 13 + 3 = hdr + 16 by omega,
        hobj_m, hobj_sep]
    simp only [show ¬ ((1 : Int) < 1) by decide, show ¬ ((1 : Int) > 15) by decide,
               decide_false, Bool.false_or, Bool.false_eq_true,
               show hdr + 11 > hdr + 10 by omega, show hdr + 13 > hdr + 12 by omega, ↓reduceDIte]
  exact ⟨hdo, hsz, href, hobj⟩

-- Shared compact 2-object classic PDF evaluator for Witnesses 2, 3, 4 (zero duplicated loop proofs).
private theorem eval_compact_2obj_core (b : List Int) (e hdr eof sxref dlen : Int)
    (he64 : 64 ≤ e) (he4096 : e ≤ 4096) (hhdr0 : 0 ≤ hdr)
    (hsx_d0 hsx_d1 : Int) (hsx_eq : sxref = hsx_d0 * 10 + hsx_d1)
    (hsx_r0 : 0 ≤ hsx_d0 ∧ hsx_d0 ≤ 9) (hsx_r1 : 0 ≤ hsx_d1 ∧ hsx_d1 ≤ 9)
    (hsx_min : hdr + 10 ≤ sxref) (hsx_lt : sxref < eof)
    (heof_ge : hdr + 13 ≤ eof) (heof_lt : eof < hdr + 1024)
    (hsub_pos : sxref + 5 + 44 + 10 + dlen + 2 ≤ eof)
    (hsx_kw_miss0 : pdf_checked_startxref_at_p_typed b (eof - 9) hdr eof = false)
    (hsx_kw_miss1 : pdf_checked_startxref_at_p_typed b (eof - 10) hdr eof = false)
    (hsx_kw_miss2 : pdf_checked_startxref_at_p_typed b (eof - 11) hdr eof = false)
    (hsx_kw_miss3 : pdf_checked_startxref_at_p_typed b (eof - 12) hdr eof = false)
    (hsx_kw_hit : pdf_checked_startxref_at_p_typed b (eof - 13) hdr eof = true)
    (hsx_eol0 : pdf_checked_skip_eol_typed b (eof - 4) eof = eof - 3)
    (hsx_dg0 : pdf_checked_get_u8_typed b (eof - 3) = hsx_d0 + 48)
    (hsx_dg1 : pdf_checked_get_u8_typed b (eof - 2) = hsx_d1 + 48)
    (hsx_ndg : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (eof - 1)) = false)
    (hsx_eol1 : pdf_checked_skip_eol_typed b (eof - 1) eof = eof)
    (hxref_m : pdf_checked_match_xref_p_typed b sxref eof = true)
    (hxref_nh0 : pdf_checked_get_u8_typed b (sxref + 4) ≠ 32 ∧ pdf_checked_get_u8_typed b (sxref + 4) ≠ 9)
    (hxref_eol : pdf_checked_skip_eol_typed b (sxref + 4) eof = sxref + 5)
    (hsub_nws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 5)) = false)
    (hsub_ntr : pdf_checked_trailer_kw_at_p_typed b (sxref + 5) eof = false)
    (hsub_d1 : pdf_checked_get_u8_typed b (sxref + 5) = 48)
    (hsub_nd1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 6)) = false)
    (hsub_sp : pdf_checked_get_u8_typed b (sxref + 6) = 32)
    (hsub_d2 : pdf_checked_get_u8_typed b (sxref + 7) = 50)
    (hsub_nd2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 8)) = false)
    (hsub_nh2 : pdf_checked_get_u8_typed b (sxref + 8) ≠ 32 ∧ pdf_checked_get_u8_typed b (sxref + 8) ≠ 9)
    (hsub_eol : pdf_checked_skip_eol_typed b (sxref + 8) eof = sxref + 9)
    (he0 : pdf_checked_check_xref_entry_typed b (sxref + 9) (hdr + 9) sxref = true)
    (he1_off : pdf_checked_parse_digits_typed b (sxref + 29) 10 = hdr + 9)
    (he1_sp1 : pdf_checked_get_u8_typed b (sxref + 39) = 32)
    (he1_gen : pdf_checked_parse_digits_typed b (sxref + 40) 5 = 0)
    (he1_sp2 : pdf_checked_get_u8_typed b (sxref + 45) = 32)
    (he1_typ : pdf_checked_get_u8_typed b (sxref + 46) = 110)
    (he1_eol : pdf_checked_xref_eol_ok_p_typed (pdf_checked_get_u8_typed b (sxref + 47))
                 (pdf_checked_get_u8_typed b (sxref + 48)) = true)
    (htr_nws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 49)) = false)
    (htr_kw : pdf_checked_trailer_kw_at_p_typed b (sxref + 49) eof = true)
    (hdo_ws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 56)) = true)
    (hdo_nws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 57)) = false)
    (hdlen_ge : 21 ≤ dlen)
    (hsz_ws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 65)) = true)
    (hsz_nws : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 66)) = false)
    (hsz_dg : pdf_checked_get_u8_typed b (sxref + 66) = 50)
    (hsz_ndg : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 67)) = false)
    (hsz_sep : pdf_checked_sep_at_or_end_p_typed b (sxref + 67) (sxref + 59 + dlen) = true)
    (hrp_ws0 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 73)) = true)
    (hrp_nws0 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 74)) = false)
    (hrp_d1 : pdf_checked_get_u8_typed b (sxref + 74) = 49)
    (hrp_nd1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 75)) = false)
    (hrp_ws1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 75)) = true)
    (hrp_nws1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 76)) = false)
    (hrp_d2 : pdf_checked_get_u8_typed b (sxref + 76) = 48)
    (hrp_nd2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (sxref + 77)) = false)
    (hrp_ws2 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 77)) = true)
    (hrp_nws2 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (sxref + 78)) = false)
    (hrp_R : pdf_checked_get_u8_typed b (sxref + 78) = 82)
    (hrp_sep : pdf_checked_sep_at_or_end_p_typed b (sxref + 79) (sxref + 59 + dlen) = true)
    (hobj_d1 : pdf_checked_get_u8_typed b (hdr + 9) = 49)
    (hobj_nd1 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (hdr + 10)) = false)
    (hobj_ws1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (hdr + 10)) = true)
    (hobj_nws1 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (hdr + 11)) = false)
    (hobj_d2 : pdf_checked_get_u8_typed b (hdr + 11) = 48)
    (hobj_nd2 : pdf_checked_digit_p_typed (pdf_checked_get_u8_typed b (hdr + 12)) = false)
    (hobj_ws2 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (hdr + 12)) = true)
    (hobj_nws2 : pdf_checked_pdf_ws_p_typed (pdf_checked_get_u8_typed b (hdr + 13)) = false)
    (hobj_m : pdf_checked_match_obj_p_typed b (hdr + 13) eof = true)
    (hobj_sep : pdf_checked_sep_at_or_end_p_typed b (hdr + 16) eof = true) :
    pdf_checked_parse_startxref_typed b 0 hdr eof = sxref ∧
    pdf_checked_xref_header_after_typed b sxref eof = sxref + 5 ∧
    pdf_checked_scan_xref_subs_loop_typed b (sxref + 5) eof (hdr + 9) sxref 100 0 0 100 100 (by decide) = sxref + 49 ∧
    pdf_checked_xref_stats_loop_typed b (sxref + 5) eof 0 0 100 (by decide) = 2 * 1000001 + 2 ∧
    pdf_checked_skip_ws_typed b (sxref + 49 + 7) eof = sxref + 57 ∧
    pdf_checked_parse_uint_typed b (pdf_checked_skip_ws_comments_typed b (sxref + 65) (sxref + 59 + dlen)) (sxref + 59 + dlen) = 2 ∧
    pdf_checked_parse_indirect_ref_typed b (sxref + 73) (sxref + 59 + dlen) 2 = 65536 ∧
    pdf_checked_xref_lookup_loop_typed b (sxref + 5) eof 1 0 100 (by decide) = hdr + 9 ∧
    pdf_checked_check_obj_header_p_typed b (hdr + 9) eof 1 0 = true := by
  have hsx := compact_2obj_startxref b hdr eof sxref hsx_d0 hsx_d1 hhdr0 hsx_eq hsx_r0 hsx_r1 (by omega) hsx_lt
    heof_ge heof_lt hsx_kw_miss0 hsx_kw_miss1 hsx_kw_miss2 hsx_kw_miss3 hsx_kw_hit hsx_eol0
    hsx_dg0 hsx_dg1 hsx_ndg hsx_eol1
  have hlim49 : sxref + 49 ≤ eof := by omega
  have ⟨hss, hscan, hstats, hlk⟩ := eval_2obj_xref b hdr eof sxref hhdr0 hsx_min hlim49 hxref_m hxref_nh0
    hxref_eol hsub_nws hsub_ntr hsub_d1 hsub_nd1 hsub_sp hsub_d2 hsub_nd2 hsub_nh2 hsub_eol he0
    he1_off he1_sp1 he1_gen he1_sp2 he1_typ he1_eol htr_nws htr_kw
  have ⟨hdo, hsz, href, hobj⟩ := eval_2obj_trailer_obj b hdr eof sxref dlen hhdr0 hsx_min hdlen_ge
    hsub_pos hdo_ws hdo_nws hsz_ws hsz_nws hsz_dg hsz_ndg hsz_sep hrp_ws0 hrp_nws0 hrp_d1 hrp_nd1
    hrp_ws1 hrp_nws1 hrp_d2 hrp_nd2 hrp_ws2 hrp_nws2 hrp_R hrp_sep hobj_d1 hobj_nd1
    hobj_ws1 hobj_nws1 hobj_d2 hobj_nd2 hobj_ws2 hobj_nws2 hobj_m hobj_sep
  exact ⟨hsx, hss, hscan, hstats, hdo, hsz, href, hlk, hobj⟩

private def rawPdf20Preamble : List Int :=
  [74, 85, 78, 75, 37, 80, 68, 70, 45, 50, 46, 48, 10, 49, 32, 48, 32, 111, 98, 106, 10, 60, 60, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 120, 114, 101, 102, 10, 48, 32, 50, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 32, 54, 53, 53, 51, 53, 32, 102, 13, 10, 48, 48, 48, 48, 48, 48, 48, 48, 49, 51, 32, 48, 48, 48, 48, 48, 32, 110, 13, 10, 116, 114, 97, 105, 108, 101, 114, 10, 60, 60, 32, 47, 83, 105, 122, 101, 32, 50, 32, 47, 82, 111, 111, 116, 32, 49, 32, 48, 32, 82, 32, 62, 62, 10, 115, 116, 97, 114, 116, 120, 114, 101, 102, 10, 51, 51, 10, 37, 37, 69, 79, 70, 10, 32, 32]

private def rawEncFoo : List Int :=
  [37, 80, 68, 70, 45, 49, 46, 52, 10, 49, 32, 48, 32, 111, 98, 106, 10, 60, 60, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 120, 114, 101, 102, 10, 48, 32, 50, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 32, 54, 53, 53, 51, 53, 32, 102, 13, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 57, 32, 48, 48, 48, 48, 48, 32, 110, 13, 10, 116, 114, 97, 105, 108, 101, 114, 10, 60, 60, 32, 47, 83, 105, 122, 101, 32, 50, 32, 47, 82, 111, 111, 116, 32, 49, 32, 48, 32, 82, 32, 47, 69, 110, 99, 114, 121, 112, 116, 70, 111, 111, 32, 49, 32, 62, 62, 10, 115, 116, 97, 114, 116, 120, 114, 101, 102, 10, 50, 57, 10, 37, 37, 69, 79, 70, 10]

private def rawEncHit : List Int :=
  [37, 80, 68, 70, 45, 49, 46, 52, 10, 49, 32, 48, 32, 111, 98, 106, 10, 60, 60, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 120, 114, 101, 102, 10, 48, 32, 50, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 32, 54, 53, 53, 51, 53, 32, 102, 13, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 57, 32, 48, 48, 48, 48, 48, 32, 110, 13, 10, 116, 114, 97, 105, 108, 101, 114, 10, 60, 60, 32, 47, 83, 105, 122, 101, 32, 50, 32, 47, 82, 111, 111, 116, 32, 49, 32, 48, 32, 82, 32, 47, 69, 110, 99, 114, 121, 112, 116, 32, 49, 32, 48, 32, 82, 32, 62, 62, 10, 115, 116, 97, 114, 116, 120, 114, 101, 102, 10, 50, 57, 10, 37, 37, 69, 79, 70, 10]

private def rawJsOk : List Int :=
  [37, 80, 68, 70, 45, 49, 46, 52, 10, 49, 32, 48, 32, 111, 98, 106, 10, 60, 60, 47, 74, 83, 84, 101, 115, 116, 32, 49, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 120, 114, 101, 102, 10, 48, 32, 50, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 32, 54, 53, 53, 51, 53, 32, 102, 13, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 57, 32, 48, 48, 48, 48, 48, 32, 110, 13, 10, 116, 114, 97, 105, 108, 101, 114, 10, 60, 60, 32, 47, 83, 105, 122, 101, 32, 50, 32, 47, 82, 111, 111, 116, 32, 49, 32, 48, 32, 82, 32, 62, 62, 10, 115, 116, 97, 114, 116, 120, 114, 101, 102, 10, 51, 56, 10, 37, 37, 69, 79, 70, 10]

private def rawJsHit : List Int :=
  [37, 80, 68, 70, 45, 49, 46, 52, 10, 49, 32, 48, 32, 111, 98, 106, 10, 60, 60, 47, 74, 83, 32, 49, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 120, 114, 101, 102, 10, 48, 32, 50, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 32, 54, 53, 53, 51, 53, 32, 102, 13, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 57, 32, 48, 48, 48, 48, 48, 32, 110, 13, 10, 116, 114, 97, 105, 108, 101, 114, 10, 60, 60, 32, 47, 83, 105, 122, 101, 32, 50, 32, 47, 82, 111, 111, 116, 32, 49, 32, 48, 32, 82, 32, 62, 62, 10, 115, 116, 97, 114, 116, 120, 114, 101, 102, 10, 51, 52, 10, 37, 37, 69, 79, 70, 10]

set_option maxRecDepth 2048 in
private theorem witness_pdf20_preamble_exists :
    ∃ buf : List Int,
      aU8VecLenTyped buf = 137 ∧
      pdf_checked_pdf_validate_typed buf 0 137 1 100 4 4096 = 137 ∧
      pdf_checked_pdf_validate_into_typed buf 0 137 1 100 4 4096 pdf_checked_pdf_meta_new_typed =
        [137, 2, 0, 4, 33, 1, 2, 1, 2, 1] ∧
      pdf_checked_pdf_validate_typed buf 0 137 0 100 4 4096 = -2 := by
  let b : List Int := rawPdf20Preamble
  have hlen : aU8VecLenTyped b = 137 := by decide
  have hhdr1 : pdf_checked_find_header_typed b 0 137 true = 4 := by
    unfold pdf_checked_find_header_typed; dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, show ¬ ((137 : Int) - 0 - 9 < 0) by omega,
               show (137 : Int) - 0 - 9 < 1024 by omega, ↓reduceDIte]
    rw [find_header_step_miss b 0 137 (137 - 0 - 9) (by omega) (by decide),
        find_header_step_miss b (0 + 1) 137 (137 - 0 - 9 - 1) (by omega) (by decide),
        find_header_step_miss b (0 + 1 + 1) 137 (137 - 0 - 9 - 1 - 1) (by omega) (by decide),
        find_header_step_miss b (0 + 1 + 1 + 1) 137 (137 - 0 - 9 - 1 - 1 - 1) (by omega) (by decide),
        find_header_step_hit b (0 + 1 + 1 + 1 + 1) 137 (137 - 0 - 9 - 1 - 1 - 1 - 1) (by omega) (by decide)]; rfl
  have heof : pdf_checked_find_eof_typed b 4 137 = 129 := by
    unfold pdf_checked_find_eof_typed; dsimp only
    simp only [show (137 : Int) - 1024 < 4 by omega, show ¬ ((137 : Int) - 5 < 4) by omega, ↓reduceDIte]
    rw [rfind_eof_step_miss b (137 - 5) 137 (137 - 5 - 4) (by omega) (by decide),
        rfind_eof_step_miss b (137 - 5 - 1) 137 (137 - 5 - 4 - 1) (by omega) (by decide),
        rfind_eof_step_miss b (137 - 5 - 1 - 1) 137 (137 - 5 - 4 - 1 - 1) (by omega) (by decide),
        rfind_eof_step_hit b (137 - 5 - 1 - 1 - 1) 137 (137 - 5 - 4 - 1 - 1 - 1) (by omega) (by decide)]; rfl
  have htr : pdf_checked_trailing_ok_p_typed b 134 137 true = true := by
    unfold pdf_checked_trailing_ok_p_typed; dsimp only
    simp only [show ¬ ((137 : Int) - 134 ≤ 0) by omega, ↓reduceDIte]
    rw [all_ws_step_go b 134 137 (137 - 134) (by omega) (by omega) (by decide),
        all_ws_step_go b (134 + 1) 137 (137 - 134 - 1) (by omega) (by omega) (by decide),
        all_ws_step_go b (134 + 1 + 1) 137 (137 - 134 - 1 - 1) (by omega) (by omega) (by decide)]
    exact all_ws_step_zero b _ 137
  have hdend : pdf_checked_find_dict_end_typed b 92 129 = 113 :=
    find_dict_end_of_all b 92 129 21 (by omega) (by decide) (by decide) (by decide)
  have ⟨hxstm, hszp, hprev, henc, hrp⟩ := trailer_2key_standard b 92 113 (by omega) (by omega) (by decide) (by decide) (by decide)
  have he0 : pdf_checked_check_xref_entry_typed b 42 13 33 = true :=
    check_xref_entry_free b 42 13 33 (parse_digits_10_dec b 42 0 0 0 0 0 0 0 0 0 0 (by decide))
      (by decide) (parse_digits_5_dec b 53 6 5 5 3 5 (by decide)) (by decide) (by decide) (by decide)
  have hcore := eval_compact_2obj_core b 137 4 129 33 21 (by omega) (by omega) (by omega) 3 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ (by decide)
    he0 (parse_digits_10_dec b 62 0 0 0 0 0 0 0 0 1 3 (by decide)) (by decide)
    (parse_digits_5_dec b 73 0 0 0 0 0 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hval : pdf_checked_pdf_validate_into_typed b 0 137 1 100 4 4096 pdf_checked_pdf_meta_new_typed =
      [137, 2, 0, 4, 33, 1, 2, 1, 2, 1] := by
    have hfin : pdf_checked_finish_chain_typed b 0 137 4 129 1 33 1 2 1 0 13 2 pdf_checked_pdf_meta_new_typed =
        [137, 2, 0, 4, 33, 1, 2, 1, 2, 1] := by
      unfold pdf_checked_finish_chain_typed
      simp only [show ¬ ((13 : Int) < 0) by omega, show (0 : Int) + 13 = 4 + 9 by rfl, hcore.2.2.2.2.2.2.2.2,
                 Bool.not_true, Bool.false_eq_true, show pdf_checked_flag_set_p_typed 1 4 = false by decide,
                 ↓reduceDIte]; decide
    have hstep : pdf_checked_validate_chain_step_typed b 0 137 4 129 129 1 100 4 33 33 0 0 0 0 (-1) 0
        pdf_checked_pdf_meta_new_typed = [137, 2, 0, 4, 33, 1, 2, 1, 2, 1] := by
      rw [validate_1sec_step_eval b pdf_checked_pdf_meta_new_typed 137 1 4 129 33 38 82 92 113 98 2 (-1) 106 13
            hcore.2.1 (by omega) hcore.2.2.1 (by omega) hcore.2.2.2.1 hcore.2.2.2.2.1 (by decide) hdend (by omega)
            hxstm hszp (by omega) hcore.2.2.2.2.2.1 (by omega) (by omega) hprev henc (Or.inr ⟨by omega, by omega⟩) hrp (by omega)
            hcore.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.1 (by omega)]
      exact hfin
    exact validate_1sec_dispatch b pdf_checked_pdf_meta_new_typed 137 1 4 129 33
      (by decide) hlen (by omega) (by omega) (by omega) (by omega)
      hhdr1 (by omega) heof (by omega) htr hcore.1 (by omega)
      [137, 2, 0, 4, 33, 1, 2, 1, 2, 1] hstep (by decide)
  have hrej0 : pdf_checked_pdf_validate_typed b 0 137 0 100 4 4096 = -2 := by
    unfold pdf_checked_pdf_validate_typed
    have h2 := (pdf_validate_header_and_size_rc_neg2_universal b pdf_checked_pdf_meta_new_typed 0 137 0 100 4 4096
      (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2
      (by omega) (by omega) (by decide)
    rw [h2]; decide
  refine ⟨b, hlen, ?_, hval, hrej0⟩
  unfold pdf_checked_pdf_validate_typed; rw [hval]; decide

private noncomputable def witnessPdf20PreambleBuf : List Int :=
  Classical.choose witness_pdf20_preamble_exists

/-- Theorem 21 (Witness 2): PDF 2.0 with 4-byte preamble and trailing whitespace accepted under `flags = 1`, rejected `-2` under `flags = 0`. -/
theorem witness_pdf20_with_preamble_and_trailing_ws_accepted :
    aU8VecLenTyped witnessPdf20PreambleBuf = 137 ∧
    pdf_checked_pdf_validate_typed witnessPdf20PreambleBuf 0 137 1 100 4 4096 = 137 ∧
    pdf_checked_pdf_valid_p_typed witnessPdf20PreambleBuf 0 137 1 100 4 4096 = true ∧
    pdf_checked_pdf_validate_into_typed witnessPdf20PreambleBuf 0 137 1 100 4 4096
      pdf_checked_pdf_meta_new_typed = [137, 2, 0, 4, 33, 1, 2, 1, 2, 1] ∧
    pdf_checked_pdf_validate_typed witnessPdf20PreambleBuf 0 137 0 100 4 4096 = -2 := by
  have hs : aU8VecLenTyped witnessPdf20PreambleBuf = 137 ∧
      pdf_checked_pdf_validate_typed witnessPdf20PreambleBuf 0 137 1 100 4 4096 = 137 ∧
      pdf_checked_pdf_validate_into_typed witnessPdf20PreambleBuf 0 137 1 100 4 4096 pdf_checked_pdf_meta_new_typed =
        [137, 2, 0, 4, 33, 1, 2, 1, 2, 1] ∧
      pdf_checked_pdf_validate_typed witnessPdf20PreambleBuf 0 137 0 100 4 4096 = -2 :=
    Classical.choose_spec witness_pdf20_preamble_exists
  refine ⟨hs.1, hs.2.1, ?_, hs.2.2.1, hs.2.2.2⟩
  exact ((pdf_validate_and_valid_p_equivalence_universal witnessPdf20PreambleBuf 0 137 1 100 4 4096).2.2).mpr
    (by rw [hs.2.1]; omega)

set_option maxRecDepth 2048 in
private theorem witness_encrypt_pair_exists :
    ∃ p : List Int × List Int,
      aU8VecLenTyped p.1 = 145 ∧
      pdf_checked_pdf_validate_typed p.1 0 145 2 100 4 4096 = 145 ∧
      aU8VecLenTyped p.2 = 146 ∧
      pdf_checked_pdf_validate_typed p.2 0 146 2 100 4 4096 = -9 ∧
      pdf_checked_pdf_validate_typed p.2 0 146 0 100 4 4096 = 146 := by
  let b1 : List Int := rawEncFoo
  let b2 : List Int := rawEncHit
  have hlen1 : aU8VecLenTyped b1 = 145 := by decide
  have hlen2 : aU8VecLenTyped b2 = 146 := by decide
  have heof1 : pdf_checked_find_eof_typed b1 0 145 = 139 := by
    unfold pdf_checked_find_eof_typed; dsimp only
    simp only [show (145 : Int) - 1024 < 0 by omega, show ¬ ((145 : Int) - 5 < 0) by omega, ↓reduceDIte]
    rw [rfind_eof_step_miss b1 (145 - 5) 145 (145 - 5 - 0) (by omega) (by decide),
        rfind_eof_step_hit b1 (145 - 5 - 1) 145 (145 - 5 - 0 - 1) (by omega) (by decide)]; rfl
  have heof2 : pdf_checked_find_eof_typed b2 0 146 = 140 := by
    unfold pdf_checked_find_eof_typed; dsimp only
    simp only [show (146 : Int) - 1024 < 0 by omega, show ¬ ((146 : Int) - 5 < 0) by omega, ↓reduceDIte]
    rw [rfind_eof_step_miss b2 (146 - 5) 146 (146 - 5 - 0) (by omega) (by decide),
        rfind_eof_step_hit b2 (146 - 5 - 1) 146 (146 - 5 - 0 - 1) (by omega) (by decide)]; rfl
  have hdend1 : pdf_checked_find_dict_end_typed b1 88 139 = 123 :=
    find_dict_end_of_all b1 88 139 35 (by omega) (by decide) (by decide) (by decide)
  have hs3_1 : pdf_checked_skip_ws_comments_typed b1 122 123 = 123 :=
    skip_ws_comments_end1 b1 122 123 (by omega) (by decide)
  have ⟨hxstm1, hszp1, hprev1, henc1, hrp1⟩ := trailer_3key_encrypt b1 88 123 120 121 122 10 false
    (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (skip_ws_comments_1 b1 120 123 (by omega) (by decide) (by decide) (by decide))
    (skip_pdf_value_digit1 b1 121 123 (by omega) (by decide) (by decide)
      (Or.inl (by rw [show (121 : Int) + 1 = 122 by rfl, hs3_1]; omega)))
    hs3_1
  have he0_1 : pdf_checked_check_xref_entry_typed b1 38 9 29 = true :=
    check_xref_entry_free b1 38 9 29 (parse_digits_10_dec b1 38 0 0 0 0 0 0 0 0 0 0 (by decide))
      (by decide) (parse_digits_5_dec b1 49 6 5 5 3 5 (by decide)) (by decide) (by decide) (by decide)
  have hcore1 := eval_compact_2obj_core b1 145 0 139 29 35 (by omega) (by omega) (by omega) 2 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ (by decide)
    he0_1 (parse_digits_10_dec b1 58 0 0 0 0 0 0 0 0 0 9 (by decide)) (by decide)
    (parse_digits_5_dec b1 69 0 0 0 0 0 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hval1 : pdf_checked_pdf_validate_typed b1 0 145 2 100 4 4096 = 145 := by
    unfold pdf_checked_pdf_validate_typed
    have hfin : pdf_checked_finish_chain_typed b1 0 145 0 139 2 29 1 2 1 0 9 2 pdf_checked_pdf_meta_new_typed =
        [145, 1, 4, 0, 29, 1, 2, 1, 2, 2] := by
      unfold pdf_checked_finish_chain_typed
      simp only [show ¬ ((9 : Int) < 0) by omega, hcore1.2.2.2.2.2.2.2.2,
                 Bool.not_true, Bool.false_eq_true, show pdf_checked_flag_set_p_typed 2 4 = false by decide,
                 ↓reduceDIte]; decide
    have hstep : pdf_checked_validate_chain_step_typed b1 0 145 0 139 139 2 100 4 29 29 0 0 0 0 (-1) 0
        pdf_checked_pdf_meta_new_typed = [145, 1, 4, 0, 29, 1, 2, 1, 2, 2] := by
      rw [validate_1sec_step_eval b1 pdf_checked_pdf_meta_new_typed 145 2 0 139 29 34 78 88 123 94 2 (-1) 102 9
            hcore1.2.1 (by omega) hcore1.2.2.1 (by omega) hcore1.2.2.2.1 hcore1.2.2.2.2.1 (by decide) hdend1 (by omega)
            hxstm1 hszp1 (by omega) hcore1.2.2.2.2.2.1 (by omega) (by omega) hprev1 (by simpa using henc1) (Or.inr ⟨by omega, by omega⟩) hrp1 (by omega)
            hcore1.2.2.2.2.2.2.1 hcore1.2.2.2.2.2.2.2.1 (by omega)]
      exact hfin
    rw [validate_1sec_dispatch b1 pdf_checked_pdf_meta_new_typed 145 2 0 139 29
      (by decide) hlen1 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by omega) heof1 (by omega) (by decide) hcore1.1 (by omega)
      [145, 1, 4, 0, 29, 1, 2, 1, 2, 2] hstep (by decide)]; decide
  -- Buffer 2: contains /Encrypt 1 0 R
  have hdend2 : pdf_checked_find_dict_end_typed b2 88 140 = 124 :=
    find_dict_end_of_all b2 88 140 36 (by omega) (by decide) (by decide) (by decide)
  have ⟨hxstm2, hszp2, hprev2, henc2, hrp2⟩ := trailer_3key_encrypt b2 88 124 117 118 123 7 true
    (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (skip_ws_comments_1 b2 117 124 (by omega) (by decide) (by decide) (by decide))
    (skip_pdf_value_ref1 b2 118 124 (by omega) (by decide) (by decide)
      (skip_ws_comments_1 b2 119 124 (by omega) (by decide) (by decide) (by decide))
      (by decide) (by decide)
      (skip_ws_comments_1 b2 121 124 (by omega) (by decide) (by decide) (by decide))
      (by decide) (by decide))
    (skip_ws_comments_end1 b2 123 124 (by omega) (by decide))
  have he0_2 : pdf_checked_check_xref_entry_typed b2 38 9 29 = true :=
    check_xref_entry_free b2 38 9 29 (parse_digits_10_dec b2 38 0 0 0 0 0 0 0 0 0 0 (by decide))
      (by decide) (parse_digits_5_dec b2 49 6 5 5 3 5 (by decide)) (by decide) (by decide) (by decide)
  have hcore2 := eval_compact_2obj_core b2 146 0 140 29 36 (by omega) (by omega) (by omega) 2 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ (by decide)
    he0_2 (parse_digits_10_dec b2 58 0 0 0 0 0 0 0 0 0 9 (by decide)) (by decide)
    (parse_digits_5_dec b2 69 0 0 0 0 0 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hcore2 with ⟨hsx2, hss2, hscan2, hstats2, hdo2, hsz2, href2, hlk2, hobj2⟩
  have hval2_rej : pdf_checked_pdf_validate_typed b2 0 146 2 100 4 4096 = -9 := by
    unfold pdf_checked_pdf_validate_typed
    have hstep : pdf_checked_validate_chain_step_typed b2 0 146 0 140 140 2 100 4 29 29 0 0 0 0 (-1) 0
        pdf_checked_pdf_meta_new_typed = pdf_checked_meta_fail_typed pdf_checked_pdf_meta_new_typed (-9) := by
      have h9 := (pdf_encrypt_policy_rc_neg9_universal b2 pdf_checked_pdf_meta_new_typed 0 0 0 146 0 140 140 2 100 4 29 29 0 0 0 0 (-1) 0).2.2.2
      apply h9 (by rw [show (0 : Int) + 29 = 29 by rfl, hss2]; omega) (by omega)
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2]; omega
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]; decide
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2]; omega
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hxstm2]
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hszp2]; omega
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hszp2]
        rw [show (88 : Int) + 6 = 29 + 65 by rfl, show (124 : Int) = 29 + 59 + 36 by rfl, hsz2]; omega
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hszp2]
        rw [show (88 : Int) + 6 = 29 + 65 by rfl, show (124 : Int) = 29 + 59 + 36 by rfl, hsz2]; omega
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, hstats2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hszp2]
        rw [show (88 : Int) + 6 = 29 + 65 by rfl, show (124 : Int) = 29 + 59 + 36 by rfl, hsz2]; decide
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hrp2]; omega
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hrp2]; omega
      · rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hprev2]; omega
      · right; right
        rw [show (0 : Int) + 29 = 29 by rfl, hss2, hstats2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, hszp2]
        rw [show (88 : Int) + 6 = 29 + 65 by rfl, show (124 : Int) = 29 + 59 + 36 by rfl, hsz2]; decide
      · decide
      · left
        rw [show (0 : Int) + 29 = 29 by rfl, hss2, show (0 : Int) - 0 + 9 = 0 + 9 by rfl, hscan2, hdo2]
        rw [show (29 : Int) + 57 + 2 = 88 by rfl, hdend2, henc2]; decide
    rw [validate_1sec_dispatch b2 pdf_checked_pdf_meta_new_typed 146 2 0 140 29
      (by decide) hlen2 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by omega) heof2 (by omega) (by decide) hsx2 (by omega)
      (pdf_checked_meta_fail_typed pdf_checked_pdf_meta_new_typed (-9)) hstep (by decide)]; decide
  have hval2_ok : pdf_checked_pdf_validate_typed b2 0 146 0 100 4 4096 = 146 := by
    unfold pdf_checked_pdf_validate_typed
    have hfin : pdf_checked_finish_chain_typed b2 0 146 0 140 0 29 1 2 1 0 9 2 pdf_checked_pdf_meta_new_typed =
        [146, 1, 4, 0, 29, 1, 2, 1, 2, 0] := by
      unfold pdf_checked_finish_chain_typed
      simp only [show ¬ ((9 : Int) < 0) by omega, hobj2,
                 Bool.not_true, Bool.false_eq_true, show pdf_checked_flag_set_p_typed 0 4 = false by decide,
                 ↓reduceDIte]; decide
    have hstep : pdf_checked_validate_chain_step_typed b2 0 146 0 140 140 0 100 4 29 29 0 0 0 0 (-1) 0
        pdf_checked_pdf_meta_new_typed = [146, 1, 4, 0, 29, 1, 2, 1, 2, 0] := by
      rw [validate_1sec_step_eval b2 pdf_checked_pdf_meta_new_typed 146 0 0 140 29 34 78 88 124 94 2 117 102 9
            hss2 (by omega) hscan2 (by omega) hstats2 hdo2 (by decide) hdend2 (by omega)
            hxstm2 hszp2 (by omega) hsz2 (by omega) (by omega) hprev2 henc2 (Or.inl (by decide)) hrp2 (by omega)
            href2 hlk2 (by omega)]
      exact hfin
    rw [validate_1sec_dispatch b2 pdf_checked_pdf_meta_new_typed 146 0 0 140 29
      (by decide) hlen2 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by omega) heof2 (by omega) (by decide) hsx2 (by omega)
      [146, 1, 4, 0, 29, 1, 2, 1, 2, 0] hstep (by decide)]; decide
  exact ⟨(b1, b2), hlen1, hval1, hlen2, hval2_rej, hval2_ok⟩

private noncomputable def witnessEncryptPair : List Int × List Int :=
  Classical.choose witness_encrypt_pair_exists

/-- Theorem 22 (Witness 3): `/EncryptFoo` accepted under `FLAG-FORBID-ENCRYPT` (`flags = 2`), while `/Encrypt` is rejected `-9` under `flags = 2` and accepted under `flags = 0`. -/
theorem witness_encrypt_and_encryptfoo_boundary :
    pdf_checked_pdf_validate_typed witnessEncryptPair.1 0 145 2 100 4 4096 = 145 ∧
    pdf_checked_pdf_valid_p_typed witnessEncryptPair.1 0 145 2 100 4 4096 = true ∧
    pdf_checked_pdf_validate_typed witnessEncryptPair.2 0 146 2 100 4 4096 = -9 ∧
    pdf_checked_pdf_valid_p_typed witnessEncryptPair.2 0 146 2 100 4 4096 = false ∧
    pdf_checked_pdf_validate_typed witnessEncryptPair.2 0 146 0 100 4 4096 = 146 := by
  have hs : aU8VecLenTyped witnessEncryptPair.1 = 145 ∧
      pdf_checked_pdf_validate_typed witnessEncryptPair.1 0 145 2 100 4 4096 = 145 ∧
      aU8VecLenTyped witnessEncryptPair.2 = 146 ∧
      pdf_checked_pdf_validate_typed witnessEncryptPair.2 0 146 2 100 4 4096 = -9 ∧
      pdf_checked_pdf_validate_typed witnessEncryptPair.2 0 146 0 100 4 4096 = 146 :=
    Classical.choose_spec witness_encrypt_pair_exists
  refine ⟨hs.2.1, ?_, hs.2.2.2.1, ?_, hs.2.2.2.2⟩
  · exact ((pdf_validate_and_valid_p_equivalence_universal witnessEncryptPair.1 0 145 2 100 4 4096).2.2).mpr
      (by rw [hs.2.1]; omega)
  · rw [(pdf_validate_and_valid_p_equivalence_universal witnessEncryptPair.2 0 146 2 100 4 4096).2.1, hs.2.2.2.1]
    decide

set_option maxRecDepth 2048 in
private theorem witness_active_pair_exists :
    ∃ p : List Int × List Int,
      aU8VecLenTyped p.1 = 140 ∧
      pdf_checked_pdf_validate_typed p.1 0 140 4 100 4 4096 = 140 ∧
      aU8VecLenTyped p.2 = 136 ∧
      pdf_checked_pdf_validate_typed p.2 0 136 4 100 4 4096 = -10 ∧
      pdf_checked_pdf_validate_typed p.2 0 136 0 100 4 4096 = 136 := by
  let b1 : List Int := rawJsOk
  let b2 : List Int := rawJsHit
  have hlen1 : aU8VecLenTyped b1 = 140 := by decide
  have hlen2 : aU8VecLenTyped b2 = 136 := by decide
  have heof1 : pdf_checked_find_eof_typed b1 0 140 = 134 := by
    unfold pdf_checked_find_eof_typed; dsimp only
    simp only [show (140 : Int) - 1024 < 0 by omega, show ¬ ((140 : Int) - 5 < 0) by omega, ↓reduceDIte]
    rw [rfind_eof_step_miss b1 (140 - 5) 140 (140 - 5 - 0) (by omega) (by decide),
        rfind_eof_step_hit b1 (140 - 5 - 1) 140 (140 - 5 - 0 - 1) (by omega) (by decide)]; rfl
  have heof2 : pdf_checked_find_eof_typed b2 0 136 = 130 := by
    unfold pdf_checked_find_eof_typed; dsimp only
    simp only [show (136 : Int) - 1024 < 0 by omega, show ¬ ((136 : Int) - 5 < 0) by omega, ↓reduceDIte]
    rw [rfind_eof_step_miss b2 (136 - 5) 136 (136 - 5 - 0) (by omega) (by decide),
        rfind_eof_step_hit b2 (136 - 5 - 1) 136 (136 - 5 - 0 - 1) (by omega) (by decide)]; rfl
  have hdend1 : pdf_checked_find_dict_end_typed b1 97 134 = 118 :=
    find_dict_end_of_all b1 97 134 21 (by omega) (by decide) (by decide) (by decide)
  have ⟨hxstm1, hszp1, hprev1, henc1, hrp1⟩ := trailer_2key_standard b1 97 118 (by omega) (by omega) (by decide) (by decide) (by decide)
  have he0_1 : pdf_checked_check_xref_entry_typed b1 47 9 38 = true :=
    check_xref_entry_free b1 47 9 38 (parse_digits_10_dec b1 47 0 0 0 0 0 0 0 0 0 0 (by decide))
      (by decide) (parse_digits_5_dec b1 58 6 5 5 3 5 (by decide)) (by decide) (by decide) (by decide)
  have hcore1 := eval_compact_2obj_core b1 140 0 134 38 21 (by omega) (by omega) (by omega) 3 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ (by decide)
    he0_1 (parse_digits_10_dec b1 67 0 0 0 0 0 0 0 0 0 9 (by decide)) (by decide)
    (parse_digits_5_dec b1 78 0 0 0 0 0 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hval1 : pdf_checked_pdf_validate_typed b1 0 140 4 100 4 4096 = 140 := by
    unfold pdf_checked_pdf_validate_typed
    have hact1 : pdf_checked_scan_active_typed b1 0 140 = false := by
      have hbl : (140 : Int) = (b1.length : Int) := by decide
      rw [hbl]
      exact scan_active_false_pdf_classic b1 134 (by decide) (by decide) (by decide)
        (skip_comment_of_all b1 1 (b1.length : Int) 7 (by decide) (by decide) (by decide))
        (skip_comment_of_all b1 ((134 : Nat) + 1) (b1.length : Int) 4 (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    have hfin : pdf_checked_finish_chain_typed b1 0 140 0 134 4 38 1 2 1 0 9 2 pdf_checked_pdf_meta_new_typed =
        [140, 1, 4, 0, 38, 1, 2, 1, 2, 4] := by
      unfold pdf_checked_finish_chain_typed
      simp only [show ¬ ((9 : Int) < 0) by omega, hcore1.2.2.2.2.2.2.2.2,
                 Bool.not_true, Bool.false_eq_true, show pdf_checked_flag_set_p_typed 4 4 = true by decide,
                 show (0 : Int) + 140 = 140 by rfl, hact1, ↓reduceDIte]; decide
    have hstep : pdf_checked_validate_chain_step_typed b1 0 140 0 134 134 4 100 4 38 38 0 0 0 0 (-1) 0
        pdf_checked_pdf_meta_new_typed = [140, 1, 4, 0, 38, 1, 2, 1, 2, 4] := by
      rw [validate_1sec_step_eval b1 pdf_checked_pdf_meta_new_typed 140 4 0 134 38 43 87 97 118 103 2 (-1) 111 9
            hcore1.2.1 (by omega) hcore1.2.2.1 (by omega) hcore1.2.2.2.1 hcore1.2.2.2.2.1 (by decide) hdend1 (by omega)
            hxstm1 hszp1 (by omega) hcore1.2.2.2.2.2.1 (by omega) (by omega) hprev1 henc1 (Or.inr ⟨by omega, by omega⟩) hrp1 (by omega)
            hcore1.2.2.2.2.2.2.1 hcore1.2.2.2.2.2.2.2.1 (by omega)]
      exact hfin
    rw [validate_1sec_dispatch b1 pdf_checked_pdf_meta_new_typed 140 4 0 134 38
      (by decide) hlen1 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by omega) heof1 (by omega) (by decide) hcore1.1 (by omega)
      [140, 1, 4, 0, 38, 1, 2, 1, 2, 4] hstep (by decide)]; decide
  -- Buffer 2: contains /JS 1
  have hdend2 : pdf_checked_find_dict_end_typed b2 93 130 = 114 :=
    find_dict_end_of_all b2 93 130 21 (by omega) (by decide) (by decide) (by decide)
  have ⟨hxstm2, hszp2, hprev2, henc2, hrp2⟩ := trailer_2key_standard b2 93 114 (by omega) (by omega) (by decide) (by decide) (by decide)
  have he0_2 : pdf_checked_check_xref_entry_typed b2 43 9 34 = true :=
    check_xref_entry_free b2 43 9 34 (parse_digits_10_dec b2 43 0 0 0 0 0 0 0 0 0 0 (by decide))
      (by decide) (parse_digits_5_dec b2 54 6 5 5 3 5 (by decide)) (by decide) (by decide) (by decide)
  have hcore2 := eval_compact_2obj_core b2 136 0 130 34 21 (by omega) (by omega) (by omega) 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ (by decide)
    he0_2 (parse_digits_10_dec b2 63 0 0 0 0 0 0 0 0 0 9 (by decide)) (by decide)
    (parse_digits_5_dec b2 74 0 0 0 0 0 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hcore2 with ⟨hsx2, hss2, hscan2, hstats2, hdo2, hsz2, href2, hlk2, hobj2⟩
  have hval2_rej : pdf_checked_pdf_validate_typed b2 0 136 4 100 4 4096 = -10 := by
    unfold pdf_checked_pdf_validate_typed
    have hact2 : pdf_checked_scan_active_typed b2 0 136 = true := by
      unfold pdf_checked_scan_active_typed
      simp only [show ¬ ((0 : Int) ≥ 136) by omega, ↓reduceDIte]
      -- Step 1: skip `%PDF-1.4\n` comment at 0 -> 9
      unfold pdf_checked_scan_active_loop_typed
      have hsc0 : pdf_checked_skip_comment_typed b2 1 136 = 9 :=
        skip_comment_of_all b2 1 136 7 (by decide) (by decide) (by decide)
      simp only [show ¬ ((136 : Int) - 0 ≤ 0) by decide, show ¬ ((0 : Int) ≥ 136) by decide,
                 show pdf_checked_get_u8_typed b2 0 = 37 by decide,
                 show (0 : Int) + 1 = 1 by rfl, hsc0, ↓reduceDIte]
      -- Step 2: 9..17 (`1 0 obj\n`) plain -> 17 (`<<`) -> 19 (`/JS`)!
      have hact_js : pdf_checked_active_name_at_p_typed b2 (19 + (0 : Nat) + 1) 136 = true := by
        unfold pdf_checked_active_name_at_p_typed; dsimp only
        have hm11 : pdf_checked_match_name_id_p_typed b2 20 136 11 = true := by
          rw [match_name_id_plain_of_all b2 20 136 11 2 (by decide) (by decide) (by decide) (by decide)]
          decide
        simp only [show (19 : Int) + (0 : Nat) + 1 = 20 by rfl,
                   show pdf_checked_name_step_byte_typed b2 20 136 = 74 by decide,
                   hm11, ↓reduceDIte]
        split <;> rfl
      have h19 : pdf_checked_scan_active_loop_typed b2 19 136 (136 - 0 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1) (by decide) = true := by
        exact scan_active_loop_true_of_plain_hit 0 b2 19 136 _ (by decide) (by decide) (by decide)
          (fun _ hj => by omega) (by decide) hact_js
      -- Step 17: `<<` jumps 17 -> 19
      have h17 : pdf_checked_scan_active_loop_typed b2 17 136 (136 - 0 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1) (by decide) = true := by
        unfold pdf_checked_scan_active_loop_typed
        simp only [show ¬ ((136 : Int) - 0 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 ≤ 0) by decide,
                   show ¬ ((17 : Int) ≥ 136) by decide,
                   show pdf_checked_get_u8_typed b2 17 = 60 by decide,
                   show ¬ ((60 : Int) = 37) by decide, show ¬ ((60 : Int) = 40) by decide,
                   show (17 : Int) + 1 < 136 by decide,
                   show pdf_checked_get_u8_typed b2 (17 + 1) = 60 by decide,
                   decide_true, show (17 : Int) + 2 = 19 by rfl, ↓reduceDIte]
        exact h19
      -- Walk 9 -> 17 (8 plain bytes: `1 0 obj\n`)
      have hplain : ∀ (k : Nat) (p rem : Int) (hr : 0 ≤ rem) (hkr : (k : Int) < rem),
          p + (k : Int) = 17 →
          (∀ j : Nat, j < k →
            let b := pdf_checked_get_u8_typed b2 (p + (j : Int))
            b ≠ 37 ∧ b ≠ 40 ∧ b ≠ 60 ∧ b ≠ 47) →
          pdf_checked_scan_active_loop_typed b2 17 136 (rem - (k : Int)) (by omega) = true →
          pdf_checked_scan_active_loop_typed b2 p 136 rem hr = true := by
        intro k; induction k with
        | zero =>
          intro p rem hr _ hp _ h17'; simp only [Int.ofNat_zero, Int.add_zero, Int.sub_zero] at hp h17'
          subst hp; exact h17'
        | succ m ih =>
          intro p rem hr hkr hp hall h17'
          unfold pdf_checked_scan_active_loop_typed
          have h0 := hall 0 (by omega)
          simp only [Int.ofNat_zero, Int.add_zero] at h0
          simp only [show ¬ (rem ≤ 0) by omega, show ¬ (p ≥ 136) by omega,
                     h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, Bool.false_eq_true, ↓reduceDIte]
          exact ih (p + 1) (rem - 1) (by omega) (by omega) (by omega)
            (fun j hj => by
              have := hall (j + 1) (by omega)
              rwa [show p + 1 + (j : Int) = p + ((j + 1 : Nat) : Int) by omega])
            (by simpa only [show rem - 1 - (m : Int) = rem - ((m + 1 : Nat) : Int) by omega] using h17')
      apply hplain 8 9 (136 - 0 - 1) (by decide) (by decide) (by decide)
      · intro j hj
        have hlist : (List.range 8).all (fun k =>
          let b := pdf_checked_get_u8_typed b2 (9 + (k : Int))
          !(b == 37) && !(b == 40) && !(b == 60) && !(b == 47)) = true := by decide
        rw [List.all_eq_true] at hlist
        have h1 := hlist j (List.mem_range.mpr hj)
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
        exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
      · exact h17
    have hfin : pdf_checked_finish_chain_typed b2 0 136 0 130 4 34 1 2 1 0 9 2 pdf_checked_pdf_meta_new_typed =
        pdf_checked_meta_fail_typed pdf_checked_pdf_meta_new_typed (-10) := by
      exact (pdf_active_content_policy_rc_neg10_universal b2 pdf_checked_pdf_meta_new_typed 0 0 0 136 0 130 4 34 1 2 1 0 9 2).1
        (by omega) hobj2 (by decide) hact2
    have hstep : pdf_checked_validate_chain_step_typed b2 0 136 0 130 130 4 100 4 34 34 0 0 0 0 (-1) 0
        pdf_checked_pdf_meta_new_typed = pdf_checked_meta_fail_typed pdf_checked_pdf_meta_new_typed (-10) := by
      rw [validate_1sec_step_eval b2 pdf_checked_pdf_meta_new_typed 136 4 0 130 34 39 83 93 114 99 2 (-1) 107 9
            hss2 (by omega) hscan2 (by omega) hstats2 hdo2 (by decide) hdend2 (by omega)
            hxstm2 hszp2 (by omega) hsz2 (by omega) (by omega) hprev2 henc2 (Or.inr ⟨by omega, by omega⟩) hrp2 (by omega)
            href2 hlk2 (by omega)]
      exact hfin
    rw [validate_1sec_dispatch b2 pdf_checked_pdf_meta_new_typed 136 4 0 130 34
      (by decide) hlen2 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by omega) heof2 (by omega) (by decide) hsx2 (by omega)
      (pdf_checked_meta_fail_typed pdf_checked_pdf_meta_new_typed (-10)) hstep (by decide)]; decide
  have hval2_ok : pdf_checked_pdf_validate_typed b2 0 136 0 100 4 4096 = 136 := by
    unfold pdf_checked_pdf_validate_typed
    have hfin : pdf_checked_finish_chain_typed b2 0 136 0 130 0 34 1 2 1 0 9 2 pdf_checked_pdf_meta_new_typed =
        [136, 1, 4, 0, 34, 1, 2, 1, 2, 0] := by
      unfold pdf_checked_finish_chain_typed
      simp only [show ¬ ((9 : Int) < 0) by omega, hobj2,
                 Bool.not_true, Bool.false_eq_true, show pdf_checked_flag_set_p_typed 0 4 = false by decide,
                 ↓reduceDIte]; decide
    have hstep : pdf_checked_validate_chain_step_typed b2 0 136 0 130 130 0 100 4 34 34 0 0 0 0 (-1) 0
        pdf_checked_pdf_meta_new_typed = [136, 1, 4, 0, 34, 1, 2, 1, 2, 0] := by
      rw [validate_1sec_step_eval b2 pdf_checked_pdf_meta_new_typed 136 0 0 130 34 39 83 93 114 99 2 (-1) 107 9
            hss2 (by omega) hscan2 (by omega) hstats2 hdo2 (by decide) hdend2 (by omega)
            hxstm2 hszp2 (by omega) hsz2 (by omega) (by omega) hprev2 henc2 (Or.inr ⟨by omega, by omega⟩) hrp2 (by omega)
            href2 hlk2 (by omega)]
      exact hfin
    rw [validate_1sec_dispatch b2 pdf_checked_pdf_meta_new_typed 136 0 0 130 34
      (by decide) hlen2 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by omega) heof2 (by omega) (by decide) hsx2 (by omega)
      [136, 1, 4, 0, 34, 1, 2, 1, 2, 0] hstep (by decide)]; decide
  exact ⟨(b1, b2), hlen1, hval1, hlen2, hval2_rej, hval2_ok⟩

private noncomputable def witnessActivePair : List Int × List Int :=
  Classical.choose witness_active_pair_exists

/-- Theorem 23 (Witness 4): `/JSTest` accepted under `FLAG-FORBID-ACTIVE` (`flags = 4`), while `/JS` is rejected `-10` under `flags = 4` and accepted under `flags = 0`. -/
theorem witness_active_js_and_jstest_boundary :
    pdf_checked_pdf_validate_typed witnessActivePair.1 0 140 4 100 4 4096 = 140 ∧
    pdf_checked_pdf_valid_p_typed witnessActivePair.1 0 140 4 100 4 4096 = true ∧
    pdf_checked_pdf_validate_typed witnessActivePair.2 0 136 4 100 4 4096 = -10 ∧
    pdf_checked_pdf_valid_p_typed witnessActivePair.2 0 136 4 100 4 4096 = false ∧
    pdf_checked_pdf_validate_typed witnessActivePair.2 0 136 0 100 4 4096 = 136 := by
  have hs : aU8VecLenTyped witnessActivePair.1 = 140 ∧
      pdf_checked_pdf_validate_typed witnessActivePair.1 0 140 4 100 4 4096 = 140 ∧
      aU8VecLenTyped witnessActivePair.2 = 136 ∧
      pdf_checked_pdf_validate_typed witnessActivePair.2 0 136 4 100 4 4096 = -10 ∧
      pdf_checked_pdf_validate_typed witnessActivePair.2 0 136 0 100 4 4096 = 136 :=
    Classical.choose_spec witness_active_pair_exists
  refine ⟨hs.2.1, ?_, hs.2.2.2.1, ?_, hs.2.2.2.2⟩
  · exact ((pdf_validate_and_valid_p_equivalence_universal witnessActivePair.1 0 140 4 100 4 4096).2.2).mpr
      (by rw [hs.2.1]; omega)
  · rw [(pdf_validate_and_valid_p_equivalence_universal witnessActivePair.2 0 136 4 100 4 4096).2.1, hs.2.2.2.1]
    decide

end PdfCheckedProof

#print axioms PdfCheckedProof.pdf_flags_valid_and_flag_bits_universal
#print axioms PdfCheckedProof.pdf_has_header_iff_universal
#print axioms PdfCheckedProof.pdf_clear_short_meta_and_meta_fail_universal
#print axioms PdfCheckedProof.pdf_validate_bad_args_rc_neg1_universal
#print axioms PdfCheckedProof.pdf_validate_header_and_size_rc_neg2_universal
#print axioms PdfCheckedProof.pdf_validate_eof_and_trailing_rc_neg3_neg11_universal
#print axioms PdfCheckedProof.pdf_validate_startxref_rc_neg4_universal
#print axioms PdfCheckedProof.pdf_xref_entry_and_table_rc_neg5_universal
#print axioms PdfCheckedProof.pdf_trailer_dict_size_root_rc_neg6_universal
#print axioms PdfCheckedProof.pdf_root_anchor_rc_neg7_universal
#print axioms PdfCheckedProof.pdf_prev_incremental_chain_rc_neg8_universal
#print axioms PdfCheckedProof.pdf_encrypt_policy_rc_neg9_universal
#print axioms PdfCheckedProof.pdf_active_content_policy_rc_neg10_universal
#print axioms PdfCheckedProof.pdf_validate_into_success_slots_universal
#print axioms PdfCheckedProof.pdf_validate_and_valid_p_equivalence_universal
#print axioms PdfCheckedProof.pdf_err_msg_complete_universal
#print axioms PdfCheckedProof.pdf_encode_minimal_size_and_check_universal
#print axioms PdfCheckedProof.pdf_encode_minimal_into_error_leaves_dst_untouched_universal
#print axioms PdfCheckedProof.pdf_encode_minimal_into_preserves_len_and_prefix_suffix_universal
#print axioms PdfCheckedProof.witness_encode_minimal_roundtrip_flags14
#print axioms PdfCheckedProof.witness_pdf20_with_preamble_and_trailing_ws_accepted
#print axioms PdfCheckedProof.witness_encrypt_and_encryptfoo_boundary
#print axioms PdfCheckedProof.witness_active_js_and_jstest_boundary
