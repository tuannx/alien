-- @alien-proof: extracted
/-
  SqliteCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/sqlite_checked.aln` (SQLite3 File Format
  v3 100-byte database header, Page-1 B-tree header, freeblock-chain & cell-pointer
  non-overlap anti-CVE validator, and canonical 1-page empty SQLite3 encoder), extracted
  mechanically into `SqliteCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import SqliteCheckedExtracted

namespace SqliteCheckedProof
open AlienPrelude SqliteCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Private Vector, Byte-Encoding & Arithmetic Helpers -/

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
    aI64VecLenTyped (sqlite_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold sqlite_checked_put_i64_typed; split
  · exact i64Len_set mt i v
  · rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (sqlite_checked_put_i64_typed mt i v) i = v := by
  unfold sqlite_checked_put_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (sqlite_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold sqlite_checked_put_i64_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64Ref_set_ne mt i j v (by omega) hj hne
  · rfl

private theorem get_i64_in_bounds (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    sqlite_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold sqlite_checked_get_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem meta_rc_in_bounds (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    sqlite_checked_sqlite_meta_rc_typed mt = aI64VecRefTyped mt 0 := by
  unfold sqlite_checked_sqlite_meta_rc_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  exact get_i64_in_bounds mt 0 (by omega) (by omega)

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (sqlite_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold sqlite_checked_meta_write_typed; split
  · rfl
  · repeat rw [put_i64_len]

private theorem meta_fail_len (mt : List Int) (e : Int) :
    aI64VecLenTyped (sqlite_checked_meta_fail_typed mt e) = aI64VecLenTyped mt := by
  unfold sqlite_checked_meta_fail_typed
  exact meta_write_len mt _ _ _ _ _ _ _ _ _ _

private theorem meta_write_ref (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int) (hi0 : 0 ≤ i) (hi1 : i < 10) :
    aI64VecRefTyped (sqlite_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else s9 := by
  unfold sqlite_checked_meta_write_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  have hcases : i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]
    rfl

private theorem meta_write_rc (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    sqlite_checked_sqlite_meta_rc_typed
      (sqlite_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  rw [meta_rc_in_bounds _ (by rw [meta_write_len]; omega)]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 0 (by omega) (by omega)

private theorem clear_short_meta_loop_len (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (sqlite_checked_clear_short_meta_loop_typed mt i rem hrem) = aI64VecLenTyped mt := by
  fun_induction sqlite_checked_clear_short_meta_loop_typed mt i rem hrem
  · rfl
  · rfl
  · rename_i ih
    rw [ih, put_i64_len]

private theorem clear_short_meta_loop_ref (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) (j : Int)
    (hi0 : 0 ≤ i) (hj0 : i ≤ j) (hj1 : j < i + rem) (hjn : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (sqlite_checked_clear_short_meta_loop_typed mt i rem hrem) j = -1 := by
  fun_induction sqlite_checked_clear_short_meta_loop_typed mt i rem hrem generalizing j
  · omega
  · omega
  · rename_i mt1 i1 rem1 hrem1 _ _ ih
    by_cases hjeq : j = i1
    · subst hjeq
      have hne_loop : ∀ (m : List Int) (i2 r2 : Int) (hr2 : r2 ≥ 0) (k : Int),
          0 ≤ k → k < i2 →
          aI64VecRefTyped (sqlite_checked_clear_short_meta_loop_typed m i2 r2 hr2) k =
            aI64VecRefTyped m k := by
        intro m i2 r2 hr2
        fun_induction sqlite_checked_clear_short_meta_loop_typed m i2 r2 hr2
        · intro k _ _; rfl
        · intro k _ _; rfl
        · rename_i m3 i3 r3 hr3 _ _ ih3
          intro k hk0 hklt
          rw [ih3 k hk0 (by omega), put_i64_ref_ne _ _ _ _ hk0 (by omega)]
      rw [hne_loop _ _ _ _ j (by omega) (by omega)]
      exact put_i64_ref_same mt1 j (-1) (by omega) (by omega)
    · exact ih j (by omega) (by omega) (by omega) (by rw [put_i64_len]; omega)

private theorem clear_short_meta_len (mt : List Int) :
    aI64VecLenTyped (sqlite_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt := by
  unfold sqlite_checked_clear_short_meta_typed; dsimp only; split
  · rfl
  · exact clear_short_meta_loop_len mt 0 (aI64VecLenTyped mt) (by omega)

private theorem clear_short_meta_ref (mt : List Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (sqlite_checked_clear_short_meta_typed mt) j = -1 := by
  unfold sqlite_checked_clear_short_meta_typed; dsimp only
  simp only [show ¬ (aI64VecLenTyped mt ≤ 0) by omega, ↓reduceDIte]
  exact clear_short_meta_loop_ref mt 0 (aI64VecLenTyped mt) (by omega) j (by omega) hj0 (by omega) hj1

private theorem u8Len_nonneg (xs : List Int) : 0 ≤ aU8VecLenTyped xs := by
  unfold aU8VecLenTyped
  exact Int.natCast_nonneg _

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem put_u8_len (xs : List Int) (i v : Int) :
    aU8VecLenTyped (sqlite_checked_put_u8_typed xs i v) = aU8VecLenTyped xs := by
  unfold sqlite_checked_put_u8_typed; split
  · exact u8Len_set xs i v
  · rfl

private theorem get_u8_put_u8_same (xs : List Int) (i v : Int)
    (hi0 : 0 ≤ i) (hi1 : i < aU8VecLenTyped xs) (hv0 : 0 ≤ v) (hv1 : v ≤ 255) :
    sqlite_checked_get_u8_typed (sqlite_checked_put_u8_typed xs i v) i = v := by
  unfold sqlite_checked_get_u8_typed sqlite_checked_put_u8_typed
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
    sqlite_checked_get_u8_typed (sqlite_checked_put_u8_typed xs i v) j = sqlite_checked_get_u8_typed xs j := by
  unfold sqlite_checked_put_u8_typed
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold sqlite_checked_get_u8_typed
    rw [u8Len_set]
    split
    · rename_i hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      unfold aU8VecRefTyped aU8VecSetTyped
      simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
                 List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]
    · rfl
  · rfl

private theorem put_be16_len (xs : List Int) (wp v : Int) :
    aU8VecLenTyped (sqlite_checked_put_be16_typed xs wp v) = aU8VecLenTyped xs := by
  unfold sqlite_checked_put_be16_typed
  rw [put_u8_len, put_u8_len]

private theorem put_be32_len (xs : List Int) (wp v : Int) :
    aU8VecLenTyped (sqlite_checked_put_be32_typed xs wp v) = aU8VecLenTyped xs := by
  unfold sqlite_checked_put_be32_typed
  rw [put_u8_len, put_u8_len, put_u8_len, put_u8_len]

private theorem write_magic_len (xs : List Int) (wp : Int) :
    aU8VecLenTyped (sqlite_checked_write_magic_typed xs wp) = aU8VecLenTyped xs := by
  unfold sqlite_checked_write_magic_typed
  dsimp only
  repeat rw [put_u8_len]

private theorem zero_fill_loop_len (xs : List Int) (p rem : Int) (hrem : rem ≥ 0) :
    aU8VecLenTyped (sqlite_checked_zero_fill_loop_typed xs p rem hrem) = aU8VecLenTyped xs := by
  fun_induction sqlite_checked_zero_fill_loop_typed xs p rem hrem
  · rfl
  · rename_i ih
    rw [ih, put_u8_len]

private theorem check_bounds_iff (n pos end_v : Int) :
    sqlite_checked_check_bounds_typed n pos end_v = true ↔
      0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ end_v ∧ end_v ≤ n := by
  unfold sqlite_checked_check_bounds_typed
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-! ## Section 2: Universal Theorems (1..5) -/

/-- 1. `sqlite-flags-valid?` holds iff `0 <= flags <= 15`, and `flag-set?` decodes all
    flag values `0..15` across bits `1, 2, 4, 8` and rejects unknown bit selectors. -/
theorem sqlite_flags_valid_iff_universal (flags bit : Int) :
    (sqlite_checked_sqlite_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 15) ∧
    (bit ≠ 1 → bit ≠ 2 → bit ≠ 4 → bit ≠ 8 → sqlite_checked_flag_set_p_typed flags bit = false) ∧
    (∀ f : Fin 16,
      sqlite_checked_flag_set_p_typed (Int.ofNat f.val) 1 = decide (f.val % 2 = 1) ∧
      sqlite_checked_flag_set_p_typed (Int.ofNat f.val) 2 = decide ((f.val / 2) % 2 = 1) ∧
      sqlite_checked_flag_set_p_typed (Int.ofNat f.val) 4 = decide ((f.val / 4) % 2 = 1) ∧
      sqlite_checked_flag_set_p_typed (Int.ofNat f.val) 8 = decide ((f.val / 8) % 2 = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sqlite_checked_sqlite_flags_valid_p_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · intro h1 h2 h4 h8
    unfold sqlite_checked_flag_set_p_typed
    simp only [h1, h2, h4, h8, ↓reduceDIte]
  · intro f; revert f; decide

/-- 2. `valid-page-size?` holds iff `ps` is one of the 8 SQLite3 powers of two (`512..65536`),
    and `div-page-size` equals exact floor division `Int.fdiv avail ps` on valid page sizes
    (and `0` otherwise). -/
theorem sqlite_valid_page_size_and_div_universal (avail ps : Int) :
    (sqlite_checked_valid_page_size_p_typed ps = true ↔
      ps = 512 ∨ ps = 1024 ∨ ps = 2048 ∨ ps = 4096 ∨
      ps = 8192 ∨ ps = 16384 ∨ ps = 32768 ∨ ps = 65536) ∧
    (sqlite_checked_valid_page_size_p_typed ps = true →
      sqlite_checked_div_page_size_typed avail ps = Int.fdiv avail ps) ∧
    (sqlite_checked_valid_page_size_p_typed ps = false →
      sqlite_checked_div_page_size_typed avail ps = 0) := by
  have hiff : sqlite_checked_valid_page_size_p_typed ps = true ↔
      ps = 512 ∨ ps = 1024 ∨ ps = 2048 ∨ ps = 4096 ∨
      ps = 8192 ∨ ps = 16384 ∨ ps = 32768 ∨ ps = 65536 := by
    unfold sqlite_checked_valid_page_size_p_typed
    constructor
    · intro h
      repeat (split at h; · omega)
      cases h
    · intro h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨hiff, ?_, ?_⟩
  · intro h
    rcases hiff.mp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro h
    have hne : ¬ (ps = 512 ∨ ps = 1024 ∨ ps = 2048 ∨ ps = 4096 ∨
                  ps = 8192 ∨ ps = 16384 ∨ ps = 32768 ∨ ps = 65536) := by
      intro hor; exact absurd (hiff.mpr hor) (by rw [h]; decide)
    unfold sqlite_checked_div_page_size_typed
    simp only [show ps ≠ 512 by omega, show ps ≠ 1024 by omega, show ps ≠ 2048 by omega,
               show ps ≠ 4096 by omega, show ps ≠ 8192 by omega, show ps ≠ 16384 by omega,
               show ps ≠ 32768 by omega, show ps ≠ 65536 by omega, ↓reduceDIte]

/-- 3. `version-ok?` accepts version `1` always, accepts version `2` iff `FLAG-ALLOW-WAL`
    (bit 1) is set, and rejects all other version bytes. -/
theorem sqlite_version_ok_iff_universal (v flags : Int) :
    sqlite_checked_version_ok_p_typed v flags = true ↔
      (v = 1 ∨ (v = 2 ∧ sqlite_checked_flag_set_p_typed flags 1 = true)) := by
  unfold sqlite_checked_version_ok_p_typed
  cases h : sqlite_checked_flag_set_p_typed flags 1
  · simp only [Bool.false_eq_true, ↓reduceDIte, decide_eq_true_eq, and_false, or_false]
  · simp only [↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq, and_true]

/-- 4. `sqlite-has-magic?` holds iff bounds are valid, length >= 100, and bytes `pos..pos+15`
    equal `"SQLite format 3\0"`. -/
theorem sqlite_has_magic_iff_universal (buf : List Int) (pos end_v : Int) :
    sqlite_checked_sqlite_has_magic_p_typed buf pos end_v = true ↔
      0 ≤ pos ∧ pos ≤ end_v ∧ end_v ≤ aU8VecLenTyped buf ∧ 100 ≤ end_v - pos ∧
      sqlite_checked_get_u8_typed buf pos = 83 ∧
      sqlite_checked_get_u8_typed buf (pos + 1) = 81 ∧
      sqlite_checked_get_u8_typed buf (pos + 2) = 76 ∧
      sqlite_checked_get_u8_typed buf (pos + 3) = 105 ∧
      sqlite_checked_get_u8_typed buf (pos + 4) = 116 ∧
      sqlite_checked_get_u8_typed buf (pos + 5) = 101 ∧
      sqlite_checked_get_u8_typed buf (pos + 6) = 32 ∧
      sqlite_checked_get_u8_typed buf (pos + 7) = 102 ∧
      sqlite_checked_get_u8_typed buf (pos + 8) = 111 ∧
      sqlite_checked_get_u8_typed buf (pos + 9) = 114 ∧
      sqlite_checked_get_u8_typed buf (pos + 10) = 109 ∧
      sqlite_checked_get_u8_typed buf (pos + 11) = 97 ∧
      sqlite_checked_get_u8_typed buf (pos + 12) = 116 ∧
      sqlite_checked_get_u8_typed buf (pos + 13) = 32 ∧
      sqlite_checked_get_u8_typed buf (pos + 14) = 51 ∧
      sqlite_checked_get_u8_typed buf (pos + 15) = 0 := by
  have hn := u8Len_nonneg buf
  unfold sqlite_checked_sqlite_has_magic_p_typed
  constructor
  · intro h
    by_cases hok : (!sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v || decide (end_v - pos < 100)) = true
    · simp only [hok, ↓reduceDIte] at h; cases h
    · simp only [hok, ↓reduceDIte] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
      have hcb : sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true := by
        cases h' : sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v
        · exfalso; exact hok.1 (by rw [h']; rfl)
        · rfl
      have hb := (check_bounds_iff (aU8VecLenTyped buf) pos end_v).mp hcb
      have step : ∀ (P : Prop) [Decidable P] (b : Bool), (if _h : P then b else false) = true → P ∧ b = true := by
        intro P _ b hb'; by_cases hp : P
        · simp only [hp, ↓reduceDIte] at hb'; exact ⟨hp, hb'⟩
        · simp only [hp, ↓reduceDIte] at hb'; cases hb'
      obtain ⟨h0, h⟩ := step _ _ h
      obtain ⟨h1, h⟩ := step _ _ h
      obtain ⟨h2, h⟩ := step _ _ h
      obtain ⟨h3, h⟩ := step _ _ h
      obtain ⟨h4, h⟩ := step _ _ h
      obtain ⟨h5, h⟩ := step _ _ h
      obtain ⟨h6, h⟩ := step _ _ h
      obtain ⟨h7, h⟩ := step _ _ h
      obtain ⟨h8, h⟩ := step _ _ h
      obtain ⟨h9, h⟩ := step _ _ h
      obtain ⟨h10, h⟩ := step _ _ h
      obtain ⟨h11, h⟩ := step _ _ h
      obtain ⟨h12, h⟩ := step _ _ h
      obtain ⟨h13, h⟩ := step _ _ h
      obtain ⟨h14, h⟩ := step _ _ h
      simp only [decide_eq_true_eq] at h
      exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2, by omega,
             h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h⟩
  · rintro ⟨hp0, hpe, hen, h100, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    have hb : sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true :=
      (check_bounds_iff _ _ _).mpr ⟨hn, hp0, hpe, hen⟩
    simp only [hb, Bool.not_true, Bool.false_or, show ¬ (end_v - pos < 100) by omega,
               decide_false, Bool.false_eq_true,
               h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
               decide_true, ↓reduceDIte]

/-- 5. `sqlite-meta-new` allocates a 2058-slot `-1`-initialized metadata + scratch bitmap
    vector (`len = 2058`, `rc = -1`), and `sqlite-meta-rc` returns `-1` on `< 10` slots
    or `mt[0]` on `>= 10` slots. -/
theorem sqlite_meta_new_and_rc_universal (mt : List Int) (j : Int) :
    aI64VecLenTyped sqlite_checked_sqlite_meta_new_typed = 2058 ∧
    sqlite_checked_sqlite_meta_rc_typed sqlite_checked_sqlite_meta_new_typed = -1 ∧
    (0 ≤ j → j < 2058 → aI64VecRefTyped sqlite_checked_sqlite_meta_new_typed j = -1) ∧
    (aI64VecLenTyped mt < 10 → sqlite_checked_sqlite_meta_rc_typed mt = -1) ∧
    (10 ≤ aI64VecLenTyped mt → sqlite_checked_sqlite_meta_rc_typed mt = aI64VecRefTyped mt 0) := by
  have hlen : aI64VecLenTyped sqlite_checked_sqlite_meta_new_typed = 2058 := by
    unfold sqlite_checked_sqlite_meta_new_typed sqlite_checked_alloc_meta_buf_typed aI64VecLenTyped aI64VecMakeTyped
    simp only [show (0 : Int) <= 0 by omega, dite_true, show Not ((2058 : Int) < 0) by omega, ite_false,
               List.length_replicate, Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega : (0 : Int) <= 2058)]
  have href : ∀ k : Int, 0 ≤ k → k < 2058 →
      aI64VecRefTyped sqlite_checked_sqlite_meta_new_typed k = -1 := by
    intro k hk0 hk1
    unfold sqlite_checked_sqlite_meta_new_typed sqlite_checked_alloc_meta_buf_typed aI64VecRefTyped aI64VecMakeTyped
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte,
               show ¬ ((2058 : Int) < 0) by omega, show ¬ (k < 0) by omega, ↓reduceIte,
               List.getElem?_replicate, show k.toNat < (2058 : Int).toNat by omega, ↓reduceIte,
               Option.getD_some]
  refine ⟨hlen, ?_, href j, ?_, ?_⟩
  · rw [meta_rc_in_bounds _ (by rw [hlen]; omega)]
    exact href 0 (by omega) (by omega)
  · intro hlt
    unfold sqlite_checked_sqlite_meta_rc_typed
    simp only [hlt, ↓reduceDIte]
  · intro hge
    exact meta_rc_in_bounds mt hge

/-- 6. Universal inductive clearing of undersized `< 10`-slot `mt`: `sqlite-validate-into`
    preserves `len(mt)`, clears EVERY slot `0..len(mt)-1` to `-1`, and `sqlite-meta-rc = -1`. -/
theorem sqlite_clear_short_meta_universal (buf mt : List Int)
    (pos end_v flags max_page_size max_pages max_cells : Int)
    (hshort : aI64VecLenTyped mt < 10) :
    let res := sqlite_checked_sqlite_validate_into_typed buf pos end_v flags
                 max_page_size max_pages max_cells mt
    res = sqlite_checked_clear_short_meta_typed mt ∧
    aI64VecLenTyped res = aI64VecLenTyped mt ∧
    sqlite_checked_sqlite_meta_rc_typed res = -1 ∧
    ∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt → aI64VecRefTyped res j = -1 := by
  have hres : sqlite_checked_sqlite_validate_into_typed buf pos end_v flags
      max_page_size max_pages max_cells mt =
      sqlite_checked_clear_short_meta_typed mt := by
    unfold sqlite_checked_sqlite_validate_into_typed
    simp only [hshort, ↓reduceDIte]
  refine ⟨hres, ?_, ?_, ?_⟩
  · rw [hres]; exact clear_short_meta_len mt
  · rw [hres]
    unfold sqlite_checked_sqlite_meta_rc_typed
    rw [clear_short_meta_len]
    simp only [hshort, ↓reduceDIte]
  · intro j hj0 hj1
    rw [hres]; exact clear_short_meta_ref mt j hj0 hj1

/-- 7. Universal `meta-fail` hygiene: for any `mt` with `len(mt) >= 10` and any `rc`,
    `meta-fail mt rc` preserves length, writes `rc` to slot `0`, and clears slots `1..9` to `-1`. -/
theorem sqlite_meta_fail_universal (mt : List Int) (rc : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) :
    let res := sqlite_checked_meta_fail_typed mt rc
    aI64VecLenTyped res = aI64VecLenTyped mt ∧
    sqlite_checked_sqlite_meta_rc_typed res = rc ∧
    aI64VecRefTyped res 0 = rc ∧
    ∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = -1 := by
  have hrc : sqlite_checked_sqlite_meta_rc_typed (sqlite_checked_meta_fail_typed mt rc) = rc := by
    unfold sqlite_checked_meta_fail_typed
    rw [meta_rc_in_bounds _ (by rw [meta_write_len]; exact hm)]
    rw [meta_write_ref mt hm _ _ _ _ _ _ _ _ _ _ 0 (by omega) (by omega)]
    simp only [ite_true]
  refine And.intro (meta_fail_len mt rc) (And.intro hrc (And.intro ?_ ?_))
  · rw [← meta_rc_in_bounds _ (by rw [meta_fail_len]; exact hm)]
    exact hrc
  · intro j hj1 hj10
    unfold sqlite_checked_meta_fail_typed
    rw [meta_write_ref mt hm rc (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) j (by omega) hj10]
    repeat (split <;> try omega) <;> rfl

/-- 8. Universal bad-args `-1` rejection across EVERY argument check (`len(mt) < 2058`,
    `pos < 0`, `end < pos`, `end > len(buf)`, invalid `flags`, `max-page-size` not in
    `512..65536`, `max-pages` not in `1..1073741823`, `max-cells` not in `0..32768`). -/
theorem sqlite_validate_bad_args_universal (buf mt : List Int)
    (pos end_v flags max_page_size max_pages max_cells : Int)
    (hm : 10 ≤ aI64VecLenTyped mt)
    (hbad : aI64VecLenTyped mt < 2058 ∨
            pos < 0 ∨ end_v < pos ∨ end_v > aU8VecLenTyped buf ∨
            flags < 0 ∨ flags > 15 ∨
            max_page_size < 512 ∨ max_page_size > 65536 ∨
            max_pages < 1 ∨ max_pages > 1073741823 ∨
            max_cells < 0 ∨ max_cells > 32768) :
    let res := sqlite_checked_sqlite_validate_into_typed buf pos end_v flags
                 max_page_size max_pages max_cells mt
    res = sqlite_checked_meta_fail_typed mt (-1) ∧
    sqlite_checked_sqlite_meta_rc_typed res = -1 := by
  have hres : sqlite_checked_sqlite_validate_into_typed buf pos end_v flags
      max_page_size max_pages max_cells mt =
      sqlite_checked_meta_fail_typed mt (-1) := by
    unfold sqlite_checked_sqlite_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
    by_cases hmlt : aI64VecLenTyped mt < 2058
    · simp only [hmlt, ↓reduceDIte]
    · simp only [hmlt, ↓reduceDIte]
      have hn := u8Len_nonneg buf
      have hbad' : pos < 0 ∨ end_v < pos ∨ end_v > aU8VecLenTyped buf ∨
                   flags < 0 ∨ flags > 15 ∨
                   max_page_size < 512 ∨ max_page_size > 65536 ∨
                   max_pages < 1 ∨ max_pages > 1073741823 ∨
                   max_cells < 0 ∨ max_cells > 32768 := by
        rcases hbad with h | h
        · exact False.elim (hmlt h)
        · exact h
      have hcond : (if _h : (!(sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) then true
                    else if _h : (!(sqlite_checked_sqlite_flags_valid_p_typed flags)) then true
                    else if _h : max_page_size < 512 then true
                    else if _h : max_page_size > 65536 then true
                    else if _h : max_pages < 1 then true
                    else if _h : max_pages > 1073741823 then true
                    else if _h : max_cells < 0 then true
                    else decide (max_cells > 32768)) = true := by
        repeat (first | rfl | (split; · rfl))
        all_goals
          rename_i h1 h2 h3 h4 h5 h6 h7
          have hb : sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true := by
            cases h : sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v
            · exfalso; exact h1 (by rw [h]; rfl)
            · rfl
          have hf : sqlite_checked_sqlite_flags_valid_p_typed flags = true := by
            cases h : sqlite_checked_sqlite_flags_valid_p_typed flags
            · exfalso; exact h2 (by rw [h]; rfl)
            · rfl
          have hb' := (check_bounds_iff _ _ _).mp hb
          have hf' := (sqlite_flags_valid_iff_universal flags 0).1.mp hf
          simp only [decide_eq_true_eq]
          omega
      simp only [hcond, ↓reduceDIte]
  exact And.intro hres (by rw [hres]; exact (sqlite_meta_fail_universal mt (-1) hm).2.1)

/-- 9. Universal header rejections under valid args: bad/truncated `"SQLite format 3\0"` magic
    (`-2`), invalid power-of-two `page_size` (with `raw_ps = 1 -> 65536`), `ps > max-page-size`,
    `avail < ps`, or `usable = ps - resv < 480` (`-3`). -/
theorem sqlite_validate_bad_magic_and_page_size_universal (buf mt : List Int)
    (pos end_v flags max_page_size max_pages max_cells : Int)
    (hm : 2058 ≤ aI64VecLenTyped mt)
    (hp0 : 0 ≤ pos) (hpe : pos ≤ end_v) (hen : end_v ≤ aU8VecLenTyped buf)
    (hf0 : 0 ≤ flags) (hf15 : flags ≤ 15)
    (hps1 : 512 ≤ max_page_size) (hps2 : max_page_size ≤ 65536)
    (hpg1 : 1 ≤ max_pages) (hpg2 : max_pages ≤ 1073741823)
    (hc1 : 0 ≤ max_cells) (hc2 : max_cells ≤ 32768) :
    (sqlite_checked_sqlite_has_magic_p_typed buf pos end_v = false →
      sqlite_checked_sqlite_validate_into_typed buf pos end_v flags
        max_page_size max_pages max_cells mt =
        sqlite_checked_meta_fail_typed mt (-2)) ∧
    (sqlite_checked_sqlite_has_magic_p_typed buf pos end_v = true →
      let raw_ps := sqlite_checked_get_be16_typed buf (pos + 16)
      let ps := if raw_ps = 1 then 65536 else raw_ps
      let resv := sqlite_checked_get_u8_typed buf (pos + 20)
      (sqlite_checked_valid_page_size_p_typed ps = false ∨
       ps > max_page_size ∨ end_v - pos < ps ∨ ps - resv < 480) →
      sqlite_checked_sqlite_validate_into_typed buf pos end_v flags
        max_page_size max_pages max_cells mt =
        sqlite_checked_meta_fail_typed mt (-3)) := by
  have hn := u8Len_nonneg buf
  have hcb : sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true :=
    (check_bounds_iff _ _ _).mpr ⟨hn, hp0, hpe, hen⟩
  have hfv : sqlite_checked_sqlite_flags_valid_p_typed flags = true :=
    (sqlite_flags_valid_iff_universal flags 0).1.mpr ⟨hf0, hf15⟩
  have hargs : (if _h : (!(sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) then true
                else if _h : (!(sqlite_checked_sqlite_flags_valid_p_typed flags)) then true
                else if _h : max_page_size < 512 then true
                else if _h : max_page_size > 65536 then true
                else if _h : max_pages < 1 then true
                else if _h : max_pages > 1073741823 then true
                else if _h : max_cells < 0 then true
                else decide (max_cells > 32768)) = false := by
    simp only [hcb, hfv, Bool.not_true, Bool.false_eq_true,
               show ¬ (max_page_size < 512) by omega, show ¬ (max_page_size > 65536) by omega,
               show ¬ (max_pages < 1) by omega, show ¬ (max_pages > 1073741823) by omega,
               show ¬ (max_cells < 0) by omega, show ¬ (max_cells > 32768) by omega,
               decide_false, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · intro hnomag
    unfold sqlite_checked_sqlite_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega,
               show ¬ (aI64VecLenTyped mt < 2058) by omega, hargs, Bool.false_eq_true,
               hnomag, Bool.not_false, ↓reduceDIte]
  · intro hmag
    dsimp only
    intro hbadps
    unfold sqlite_checked_sqlite_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega,
               show ¬ (aI64VecLenTyped mt < 2058) by omega, hargs, Bool.false_eq_true,
               hmag, Bool.not_true, ↓reduceDIte]
    have hcond : (((!(sqlite_checked_valid_page_size_p_typed
                      (if _h : sqlite_checked_get_be16_typed buf (pos + 16) = 1 then 65536
                       else sqlite_checked_get_be16_typed buf (pos + 16))) ||
                    decide ((if _h : sqlite_checked_get_be16_typed buf (pos + 16) = 1 then 65536
                             else sqlite_checked_get_be16_typed buf (pos + 16)) > max_page_size)) ||
                   decide (end_v - pos <
                           (if _h : sqlite_checked_get_be16_typed buf (pos + 16) = 1 then 65536
                            else sqlite_checked_get_be16_typed buf (pos + 16)))) ||
                  decide ((if _h : sqlite_checked_get_be16_typed buf (pos + 16) = 1 then 65536
                           else sqlite_checked_get_be16_typed buf (pos + 16)) -
                          sqlite_checked_get_u8_typed buf (pos + 20) < 480)) = true := by
      simp only [dite_eq_ite, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rcases hbadps with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4
    simp only [hcond, ↓reduceDIte]

/-- 10. Universal format write/read version and payload fraction rejection (`-4`): under valid
    args, magic, page size, and usable size, invalid `wv` or `rv` (under `flags`) or payload
    fractions `!= (64, 32, 32)` return `-4`. -/
theorem sqlite_validate_bad_version_and_fractions_universal (buf mt : List Int)
    (pos end_v flags max_page_size max_pages max_cells : Int)
    (hm : 2058 ≤ aI64VecLenTyped mt)
    (hp0 : 0 ≤ pos) (hpe : pos ≤ end_v) (hen : end_v ≤ aU8VecLenTyped buf)
    (hf0 : 0 ≤ flags) (hf15 : flags ≤ 15)
    (hps1 : 512 ≤ max_page_size) (hps2 : max_page_size ≤ 65536)
    (hpg1 : 1 ≤ max_pages) (hpg2 : max_pages ≤ 1073741823)
    (hc1 : 0 ≤ max_cells) (hc2 : max_cells ≤ 32768)
    (hmag : sqlite_checked_sqlite_has_magic_p_typed buf pos end_v = true)
    (hps_ok : let raw_ps := sqlite_checked_get_be16_typed buf (pos + 16)
              let ps := if raw_ps = 1 then 65536 else raw_ps
              sqlite_checked_valid_page_size_p_typed ps = true ∧
              ps ≤ max_page_size ∧ ps ≤ end_v - pos ∧
              480 ≤ ps - sqlite_checked_get_u8_typed buf (pos + 20))
    (hbad4 : sqlite_checked_version_ok_p_typed (sqlite_checked_get_u8_typed buf (pos + 18)) flags = false ∨
             sqlite_checked_version_ok_p_typed (sqlite_checked_get_u8_typed buf (pos + 19)) flags = false ∨
             sqlite_checked_get_u8_typed buf (pos + 21) ≠ 64 ∨
             sqlite_checked_get_u8_typed buf (pos + 22) ≠ 32 ∨
             sqlite_checked_get_u8_typed buf (pos + 23) ≠ 32) :
    sqlite_checked_sqlite_validate_into_typed buf pos end_v flags
      max_page_size max_pages max_cells mt =
      sqlite_checked_meta_fail_typed mt (-4) := by
  have hn := u8Len_nonneg buf
  have hcb : sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true :=
    (check_bounds_iff _ _ _).mpr ⟨hn, hp0, hpe, hen⟩
  have hfv : sqlite_checked_sqlite_flags_valid_p_typed flags = true :=
    (sqlite_flags_valid_iff_universal flags 0).1.mpr ⟨hf0, hf15⟩
  have hargs : (if _h : (!(sqlite_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) then true
                else if _h : (!(sqlite_checked_sqlite_flags_valid_p_typed flags)) then true
                else if _h : max_page_size < 512 then true
                else if _h : max_page_size > 65536 then true
                else if _h : max_pages < 1 then true
                else if _h : max_pages > 1073741823 then true
                else if _h : max_cells < 0 then true
                else decide (max_cells > 32768)) = false := by
    simp only [hcb, hfv, Bool.not_true, Bool.false_eq_true,
               show ¬ (max_page_size < 512) by omega, show ¬ (max_page_size > 65536) by omega,
               show ¬ (max_pages < 1) by omega, show ¬ (max_pages > 1073741823) by omega,
               show ¬ (max_cells < 0) by omega, show ¬ (max_cells > 32768) by omega,
               decide_false, ↓reduceDIte]
  unfold sqlite_checked_sqlite_validate_into_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega,
             show ¬ (aI64VecLenTyped mt < 2058) by omega, hargs, Bool.false_eq_true,
             hmag, Bool.not_true, ↓reduceDIte]
  dsimp only at hps_ok ⊢
  obtain ⟨hvps, hle1, hle2, hu480⟩ := hps_ok
  have hps_false : (((!(sqlite_checked_valid_page_size_p_typed
                        (if _h : sqlite_checked_get_be16_typed buf (pos + 16) = 1 then 65536
                         else sqlite_checked_get_be16_typed buf (pos + 16))) ||
                      decide ((if _h : sqlite_checked_get_be16_typed buf (pos + 16) = 1 then 65536
                               else sqlite_checked_get_be16_typed buf (pos + 16)) > max_page_size)) ||
                     decide (end_v - pos <
                             (if _h : sqlite_checked_get_be16_typed buf (pos + 16) = 1 then 65536
                              else sqlite_checked_get_be16_typed buf (pos + 16)))) ||
                    decide ((if _h : sqlite_checked_get_be16_typed buf (pos + 16) = 1 then 65536
                             else sqlite_checked_get_be16_typed buf (pos + 16)) -
                            sqlite_checked_get_u8_typed buf (pos + 20) < 480)) = false := by
    simp only [dite_eq_ite, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not]
    exact ⟨⟨⟨hvps, by omega⟩, by omega⟩, by omega⟩
  simp only [hps_false, Bool.false_eq_true, ↓reduceDIte]
  have hcond4 : (if _h : (!(sqlite_checked_version_ok_p_typed (sqlite_checked_get_u8_typed buf (pos + 18)) flags)) then true
                 else if _h : (!(sqlite_checked_version_ok_p_typed (sqlite_checked_get_u8_typed buf (pos + 19)) flags)) then true
                 else if _h : (!(decide (sqlite_checked_get_u8_typed buf (pos + 21) = 64))) then true
                 else if _h : (!(decide (sqlite_checked_get_u8_typed buf (pos + 22) = 32))) then true
                 else !(decide (sqlite_checked_get_u8_typed buf (pos + 23) = 32))) = true := by
    repeat (first | rfl | (split; · rfl))
    all_goals
      rename_i h1 h2 h3 h4
      rcases hbad4 with hb1 | hb2 | hb3 | hb4 | hb5
      · exfalso; exact h1 (by rw [hb1]; rfl)
      · exfalso; exact h2 (by rw [hb2]; rfl)
      · exfalso; exact h3 (by simp only [decide_eq_false hb3, Bool.not_false])
      · exfalso; exact h4 (by simp only [decide_eq_false hb4, Bool.not_false])
      · simp only [decide_eq_false hb5, Bool.not_false]
  simp only [hcond4, ↓reduceDIte]

/-- 11. Universal inductive characterization of `all-zero-loop`: returns `true` iff every
    byte in `[p, p + rem)` is `0x00`. -/
theorem sqlite_all_zero_loop_iff_universal (buf : List Int) (p rem : Int) (hrem : rem ≥ 0) :
    sqlite_checked_all_zero_loop_typed buf p rem hrem = true ↔
      ∀ k : Int, 0 ≤ k → k < rem → sqlite_checked_get_u8_typed buf (p + k) = 0 := by
  fun_induction sqlite_checked_all_zero_loop_typed buf p rem hrem
  · constructor
    · intro _ k hk0 hklt; omega
    · intro _; rfl
  · rename_i hle hnz
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnz
    constructor
    · intro h; cases h
    · intro hall
      have h0 := hall 0 (by omega) (by omega)
      rw [Int.add_zero] at h0
      exact absurd h0 hnz
  · rename_i p1 rem1 hrem1 hle hnz ih
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hnz
    rw [ih]
    constructor
    · intro hall k hk0 hklt
      by_cases hk : k = 0
      · subst hk; rw [Int.add_zero]; exact hnz
      · have h := hall (k - 1) (by omega) (by omega)
        rw [show p1 + 1 + (k - 1) = p1 + k by omega] at h
        exact h
    · intro hall k hk0 hklt
      have h := hall (k + 1) (by omega) (by omega)
      rw [show p1 + (k + 1) = p1 + 1 + k by omega] at h
      exact h

/-- 12. Universal DB-header field rejection (`-5`) in `validate-db-fields`: rejects
    `schema_format > 4`, invalid `text_encoding` (not in `1..3` and not `(0, 0)`),
    `version_valid_for > 0` with `sqlite_version == 0`, or non-zero reserved byte in
    `[pos+72..pos+92)` under `FLAG-STRICT-ZERO-RESERVED`. -/
theorem sqlite_validate_db_fields_err5_universal (buf mt : List Int)
    (pos end_v flags page_size usable max_pages max_cells : Int)
    (hbad5 :
      let schema_fmt := sqlite_checked_get_be32_typed buf (pos + 44)
      let enc := sqlite_checked_get_be32_typed buf (pos + 56)
      let vvf := sqlite_checked_get_be32_typed buf (pos + 92)
      let sver := sqlite_checked_get_be32_typed buf (pos + 96)
      schema_fmt > 4 ∨
      (enc ≠ 1 ∧ enc ≠ 2 ∧ enc ≠ 3 ∧ ¬ (enc = 0 ∧ schema_fmt = 0)) ∨
      (vvf > 0 ∧ sver = 0) ∨
      (sqlite_checked_flag_set_p_typed flags 8 = true ∧
       ∃ k : Int, 0 ≤ k ∧ k < 20 ∧ sqlite_checked_get_u8_typed buf (pos + 72 + k) ≠ 0)) :
    sqlite_checked_validate_db_fields_typed buf pos end_v flags page_size usable
      max_pages max_cells mt = sqlite_checked_meta_fail_typed mt (-5) := by
  unfold sqlite_checked_validate_db_fields_typed
  dsimp only at hbad5 ⊢
  have hcond : (if _h : sqlite_checked_get_be32_typed buf (pos + 44) > 4 then true
                else if _h : ((((!(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 1)) &&
                                 !(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 2))) &&
                                !(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 3))) &&
                               !((decide (sqlite_checked_get_be32_typed buf (pos + 56) = 0)) &&
                                 (decide (sqlite_checked_get_be32_typed buf (pos + 44) = 0))))) then true
                else if _h : ((decide (sqlite_checked_get_be32_typed buf (pos + 92) > 0)) &&
                              (decide (sqlite_checked_get_be32_typed buf (pos + 96) = 0))) then true
                else if _h : sqlite_checked_flag_set_p_typed flags 8 then
                  !(sqlite_checked_all_zero_loop_typed buf (pos + 72) 20)
                else false) = true := by
    repeat (first | rfl | (split; · rfl))
    all_goals
      rename_i h1 h2 h3
      rcases hbad5 with hb1 | hb2 | hb3 | ⟨hf8, k, hk0, hk20, hknz⟩
      · exact absurd hb1 h1
      · exfalso; apply h2
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                   decide_eq_false_iff_not]
        refine ⟨⟨⟨hb2.1, hb2.2.1⟩, hb2.2.2.1⟩, ?_⟩
        by_cases he0 : sqlite_checked_get_be32_typed buf (pos + 56) = 0
        · right; intro hs0; exact hb2.2.2.2 ⟨he0, hs0⟩
        · left; exact he0
      · exfalso; apply h3
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hb3
      · simp only [hf8, ↓reduceDIte, Bool.not_eq_true']
        cases hz : sqlite_checked_all_zero_loop_typed buf (pos + 72) 20
        · rfl
        · exfalso
          have hall := (sqlite_all_zero_loop_iff_universal buf (pos + 72) 20 (by omega)).mp hz
          exact hknz (hall k hk0 hk20)
  simp only [hcond, ↓reduceDIte]

/-- 13. Universal SQLite spec 1.3.4 `in-header db_size` rule (use `db_size` ONLY when
    `db_size > 0 ∧ change_counter = version_valid_for`, otherwise derive `pages = avail / page_size`
    requiring `avail = avail_pages * page_size`), page-count/freelist (`-6`),
    `FLAG-FORBID-FREELIST` (`-8`), and trailing-bytes (`-11`) rejections in `validate-db-fields`. -/
theorem sqlite_validate_db_fields_err6_err8_err10_err11_universal (buf mt : List Int)
    (pos end_v flags page_size usable max_pages max_cells : Int)
    (hok5 :
      let schema_fmt := sqlite_checked_get_be32_typed buf (pos + 44)
      let enc := sqlite_checked_get_be32_typed buf (pos + 56)
      let vvf := sqlite_checked_get_be32_typed buf (pos + 92)
      let sver := sqlite_checked_get_be32_typed buf (pos + 96)
      schema_fmt ≤ 4 ∧
      (enc = 1 ∨ enc = 2 ∨ enc = 3 ∨ (enc = 0 ∧ schema_fmt = 0)) ∧
      (vvf ≤ 0 ∨ sver ≠ 0) ∧
      (sqlite_checked_flag_set_p_typed flags 8 = false ∨
       sqlite_checked_all_zero_loop_typed buf (pos + 72) 20 = true)) :
    let avail := end_v - pos
    let chg := sqlite_checked_get_be32_typed buf (pos + 24)
    let db_pages := sqlite_checked_get_be32_typed buf (pos + 28)
    let fl_trunk := sqlite_checked_get_be32_typed buf (pos + 32)
    let fl_cnt := sqlite_checked_get_be32_typed buf (pos + 36)
    let vvf := sqlite_checked_get_be32_typed buf (pos + 92)
    let avail_pages := sqlite_checked_div_page_size_typed avail page_size
    let use_hdr := db_pages > 0 ∧ chg = vvf
    let pages := if use_hdr then db_pages else avail_pages
    ((pages < 1 ∨ pages > max_pages ∨ pages > avail_pages ∨
      (¬ use_hdr ∧ avail ≠ avail_pages * page_size) ∨
      fl_trunk > pages ∨ fl_cnt ≥ pages ∨
      (fl_cnt = 0 ∧ fl_trunk ≠ 0) ∨ (fl_cnt > 0 ∧ fl_trunk < 2)) →
      sqlite_checked_validate_db_fields_typed buf pos end_v flags page_size usable
        max_pages max_cells mt = sqlite_checked_meta_fail_typed mt (-6)) ∧
    ((1 ≤ pages ∧ pages ≤ max_pages ∧ pages ≤ avail_pages ∧
      (use_hdr ∨ avail = avail_pages * page_size) ∧
      fl_trunk ≤ pages ∧ fl_cnt < pages ∧
      (fl_cnt ≠ 0 ∨ fl_trunk = 0) ∧ (fl_cnt ≤ 0 ∨ 2 ≤ fl_trunk)) →
      ((sqlite_checked_flag_set_p_typed flags 2 = true ∧ (fl_cnt > 0 ∨ fl_trunk > 0)) →
        sqlite_checked_validate_db_fields_typed buf pos end_v flags page_size usable
          max_pages max_cells mt = sqlite_checked_meta_fail_typed mt (-8)) ∧
      ((sqlite_checked_flag_set_p_typed flags 2 = false ∨ (fl_cnt ≤ 0 ∧ fl_trunk ≤ 0)) →
        (sqlite_checked_flag_set_p_typed flags 4 = true ∧ avail > pages * page_size) →
        sqlite_checked_validate_db_fields_typed buf pos end_v flags page_size usable
          max_pages max_cells mt = sqlite_checked_meta_fail_typed mt (-11))) := by
  dsimp only at hok5 ⊢
  obtain ⟨hsf, henc, hvvf, hresv⟩ := hok5
  have h5 : (if _h : sqlite_checked_get_be32_typed buf (pos + 44) > 4 then true
             else if _h : ((((!(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 1)) &&
                              !(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 2))) &&
                             !(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 3))) &&
                            !((decide (sqlite_checked_get_be32_typed buf (pos + 56) = 0)) &&
                              (decide (sqlite_checked_get_be32_typed buf (pos + 44) = 0))))) then true
             else if _h : ((decide (sqlite_checked_get_be32_typed buf (pos + 92) > 0)) &&
                           (decide (sqlite_checked_get_be32_typed buf (pos + 96) = 0))) then true
             else if _h : sqlite_checked_flag_set_p_typed flags 8 then
               !(sqlite_checked_all_zero_loop_typed buf (pos + 72) 20)
             else false) = false := by
    have henc_f : ((((!(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 1)) &&
                      !(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 2))) &&
                     !(decide (sqlite_checked_get_be32_typed buf (pos + 56) = 3))) &&
                    !((decide (sqlite_checked_get_be32_typed buf (pos + 56) = 0)) &&
                      (decide (sqlite_checked_get_be32_typed buf (pos + 44) = 0))))) = false := by
      rcases henc with h | h | h | ⟨h0, hs0⟩
      · simp only [h, decide_true, Bool.not_true, Bool.false_and]
      · simp only [h, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
      · simp only [h, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
      · simp only [h0, hs0, decide_true, Bool.and_true, Bool.not_true, Bool.and_false]
    have hvvf_f : ((decide (sqlite_checked_get_be32_typed buf (pos + 92) > 0)) &&
                   (decide (sqlite_checked_get_be32_typed buf (pos + 96) = 0))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hresv_f : (if _h : sqlite_checked_flag_set_p_typed flags 8 then
                      !(sqlite_checked_all_zero_loop_typed buf (pos + 72) 20)
                    else false) = false := by
      rcases hresv with hf8 | hz
      · simp only [hf8, Bool.false_eq_true, ↓reduceDIte]
      · split
        · simp only [hz, Bool.not_true]
        · rfl
    simp only [show ¬ (sqlite_checked_get_be32_typed buf (pos + 44) > 4) by omega,
               henc_f, hvvf_f, Bool.false_eq_true, ↓reduceDIte, hresv_f]
  let uh_b : Bool := decide (sqlite_checked_get_be32_typed buf (pos + 28) > 0) &&
                     decide (sqlite_checked_get_be32_typed buf (pos + 24) =
                             sqlite_checked_get_be32_typed buf (pos + 92))
  have huh_iff : uh_b = true ↔
      (sqlite_checked_get_be32_typed buf (pos + 28) > 0 ∧
       sqlite_checked_get_be32_typed buf (pos + 24) = sqlite_checked_get_be32_typed buf (pos + 92)) := by
    simp only [uh_b, Bool.and_eq_true, decide_eq_true_eq]
  have hpg_eq : (if _h : uh_b = true then sqlite_checked_get_be32_typed buf (pos + 28)
                 else sqlite_checked_div_page_size_typed (end_v - pos) page_size) =
                (if sqlite_checked_get_be32_typed buf (pos + 28) > 0 ∧
                    sqlite_checked_get_be32_typed buf (pos + 24) = sqlite_checked_get_be32_typed buf (pos + 92)
                 then sqlite_checked_get_be32_typed buf (pos + 28)
                 else sqlite_checked_div_page_size_typed (end_v - pos) page_size) := by
    by_cases h : uh_b = true
    · simp only [h, ↓reduceDIte, huh_iff.mp h, true_and, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceDIte, show ¬ (sqlite_checked_get_be32_typed buf (pos + 28) > 0 ∧
        sqlite_checked_get_be32_typed buf (pos + 24) = sqlite_checked_get_be32_typed buf (pos + 92)) by
        intro hc; exact h (huh_iff.mpr hc), ↓reduceIte]
  refine ⟨?_, ?_⟩
  · intro hbad6
    unfold sqlite_checked_validate_db_fields_typed
    dsimp only
    simp only [h5, Bool.false_eq_true, ↓reduceDIte]
    have h6 : (((((((decide ((if sqlite_checked_get_be32_typed buf (pos + 28) > 0 ∧
                                 sqlite_checked_get_be32_typed buf (pos + 24) = sqlite_checked_get_be32_typed buf (pos + 92)
                              then sqlite_checked_get_be32_typed buf (pos + 28)
                              else sqlite_checked_div_page_size_typed (end_v - pos) page_size) < 1) ||
                     decide ((if sqlite_checked_get_be32_typed buf (pos + 28) > 0 ∧
                                 sqlite_checked_get_be32_typed buf (pos + 24) = sqlite_checked_get_be32_typed buf (pos + 92)
                              then sqlite_checked_get_be32_typed buf (pos + 28)
                              else sqlite_checked_div_page_size_typed (end_v - pos) page_size) > max_pages)) ||
                    decide ((if sqlite_checked_get_be32_typed buf (pos + 28) > 0 ∧
                                sqlite_checked_get_be32_typed buf (pos + 24) = sqlite_checked_get_be32_typed buf (pos + 92)
                             then sqlite_checked_get_be32_typed buf (pos + 28)
                             else sqlite_checked_div_page_size_typed (end_v - pos) page_size) >
                            sqlite_checked_div_page_size_typed (end_v - pos) page_size)) ||
                   ((!uh_b) && !(decide (end_v - pos = sqlite_checked_div_page_size_typed (end_v - pos) page_size * page_size)))) ||
                  decide (sqlite_checked_get_be32_typed buf (pos + 32) >
                          (if sqlite_checked_get_be32_typed buf (pos + 28) > 0 ∧
                              sqlite_checked_get_be32_typed buf (pos + 24) = sqlite_checked_get_be32_typed buf (pos + 92)
                           then sqlite_checked_get_be32_typed buf (pos + 28)
                           else sqlite_checked_div_page_size_typed (end_v - pos) page_size))) ||
                 decide (sqlite_checked_get_be32_typed buf (pos + 36) ≥
                         (if sqlite_checked_get_be32_typed buf (pos + 28) > 0 ∧
                             sqlite_checked_get_be32_typed buf (pos + 24) = sqlite_checked_get_be32_typed buf (pos + 92)
                          then sqlite_checked_get_be32_typed buf (pos + 28)
                          else sqlite_checked_div_page_size_typed (end_v - pos) page_size))) ||
                ((decide (sqlite_checked_get_be32_typed buf (pos + 36) = 0)) &&
                 !(decide (sqlite_checked_get_be32_typed buf (pos + 32) = 0)))) ||
               ((decide (sqlite_checked_get_be32_typed buf (pos + 36) > 0)) &&
                (decide (sqlite_checked_get_be32_typed buf (pos + 32) < 2)))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                 decide_eq_true_eq, decide_eq_false_iff_not]
      rcases hbad6 with h | h | h | ⟨hnu, hne⟩ | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨?_, hne⟩))))
        cases hub : uh_b
        · rfl
        · exact False.elim (hnu (huh_iff.mp hub))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← hpg_eq] at h6
    dsimp only [uh_b] at h6
    simp only [h6, ↓reduceDIte]
  · intro hok6
    have h6f : (((((((decide ((if _h : uh_b = true then sqlite_checked_get_be32_typed buf (pos + 28)
                                else sqlite_checked_div_page_size_typed (end_v - pos) page_size) < 1) ||
                      decide ((if _h : uh_b = true then sqlite_checked_get_be32_typed buf (pos + 28)
                               else sqlite_checked_div_page_size_typed (end_v - pos) page_size) > max_pages)) ||
                     decide ((if _h : uh_b = true then sqlite_checked_get_be32_typed buf (pos + 28)
                              else sqlite_checked_div_page_size_typed (end_v - pos) page_size) >
                             sqlite_checked_div_page_size_typed (end_v - pos) page_size)) ||
                    ((!uh_b) && !(decide (end_v - pos = sqlite_checked_div_page_size_typed (end_v - pos) page_size * page_size)))) ||
                   decide (sqlite_checked_get_be32_typed buf (pos + 32) >
                           (if _h : uh_b = true then sqlite_checked_get_be32_typed buf (pos + 28)
                            else sqlite_checked_div_page_size_typed (end_v - pos) page_size))) ||
                  decide (sqlite_checked_get_be32_typed buf (pos + 36) ≥
                          (if _h : uh_b = true then sqlite_checked_get_be32_typed buf (pos + 28)
                           else sqlite_checked_div_page_size_typed (end_v - pos) page_size))) ||
                 ((decide (sqlite_checked_get_be32_typed buf (pos + 36) = 0)) &&
                  !(decide (sqlite_checked_get_be32_typed buf (pos + 32) = 0)))) ||
                ((decide (sqlite_checked_get_be32_typed buf (pos + 36) > 0)) &&
                 (decide (sqlite_checked_get_be32_typed buf (pos + 32) < 2)))) = false := by
      rw [hpg_eq]
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
                 decide_eq_false_iff_not, decide_eq_true_eq]
      obtain ⟨h1, h2, h3, hmult, h4, h5', h6', h7'⟩ := hok6
      refine ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, by omega⟩, by omega⟩, h6'⟩, by omega⟩
      rcases hmult with huh | heq
      · exact Or.inl (huh_iff.mpr huh)
      · exact Or.inr heq
    refine ⟨?_, ?_⟩
    · rintro ⟨hf2, hfl⟩
      unfold sqlite_checked_validate_db_fields_typed
      dsimp only
      simp only [h5, Bool.false_eq_true, ↓reduceDIte]
      have h6f' := h6f; dsimp only [uh_b] at h6f'
      simp only [h6f', Bool.false_eq_true, ↓reduceDIte]
      have h8 : (sqlite_checked_flag_set_p_typed flags 2 &&
                 (decide (sqlite_checked_get_be32_typed buf (pos + 36) > 0) ||
                  decide (sqlite_checked_get_be32_typed buf (pos + 32) > 0))) = true := by
        simp only [hf2, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; exact hfl
      simp only [h8, ↓reduceDIte]
    · intro hok8 hbad11
      have h8f : (sqlite_checked_flag_set_p_typed flags 2 &&
                  (decide (sqlite_checked_get_be32_typed buf (pos + 36) > 0) ||
                   decide (sqlite_checked_get_be32_typed buf (pos + 32) > 0))) = false := by
        rcases hok8 with hf2 | ⟨hfc, hft⟩
        · simp only [hf2, Bool.false_and]
        · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          right; omega
      unfold sqlite_checked_validate_db_fields_typed
      dsimp only
      simp only [h5, Bool.false_eq_true, ↓reduceDIte]
      have h6f' := h6f; dsimp only [uh_b] at h6f'
      simp only [h6f', h8f, Bool.false_eq_true, ↓reduceDIte]
      have h11 : (sqlite_checked_flag_set_p_typed flags 4 &&
                  decide (end_v - pos >
                          (if _h : uh_b = true then sqlite_checked_get_be32_typed buf (pos + 28)
                           else sqlite_checked_div_page_size_typed (end_v - pos) page_size) * page_size)) = true := by
        rw [hpg_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hbad11
      dsimp only [uh_b] at h11
      simp only [h11, ↓reduceDIte]

/-- 14. Universal Page-1 B-tree header rejection (`-7`) in `validate-page1`: rejects
    non-table page type (`!= 13, 5`), interior `rightmost_ptr` out of `2..pages`,
    `usable < 480`, `cells < 0`, `cells > max_cells`, `ptr_end > usable`, `ccs < ptr_end`,
    `ccs > usable` (with `raw_ccs = 0 -> 65536`), `frag > 60`, or non-zero `first_fb`
    outside `[ccs, usable - 4]`. -/
theorem sqlite_validate_page1_hdr_err7_universal (buf mt : List Int)
    (pos page_size usable pages enc schema_fmt fl_cnt max_cells : Int)
    (hbad7 :
      let ptype := sqlite_checked_get_u8_typed buf (pos + 100)
      let hdr_len := if ptype = 13 then 8 else 12
      let first_fb := sqlite_checked_get_be16_typed buf (pos + 101)
      let cells := sqlite_checked_get_be16_typed buf (pos + 103)
      let raw_ccs := sqlite_checked_get_be16_typed buf (pos + 105)
      let ccs := if raw_ccs = 0 then 65536 else raw_ccs
      let frag := sqlite_checked_get_u8_typed buf (pos + 107)
      let ptr_end := 100 + hdr_len + 2 * cells
      let rmost := if ptype = 5 then sqlite_checked_get_be32_typed buf (pos + 108) else 2
      (ptype ≠ 13 ∧ ptype ≠ 5) ∨
      (ptype = 5 ∧ (rmost < 2 ∨ rmost > pages)) ∨
      (usable < 480 ∨ cells < 0 ∨ cells > max_cells ∨ ptr_end > usable) ∨
      (ccs < ptr_end ∨ ccs > usable ∨ frag > 60) ∨
      (first_fb ≠ 0 ∧ (first_fb < ccs ∨ first_fb > usable - 4))) :
    sqlite_checked_validate_page1_typed buf pos page_size usable pages enc schema_fmt
      fl_cnt max_cells mt = sqlite_checked_meta_fail_typed mt (-7) := by
  unfold sqlite_checked_validate_page1_typed
  dsimp only at hbad7 ⊢
  simp only [dite_eq_ite]
  generalize hp : sqlite_checked_get_u8_typed buf (pos + 100) = ptype at hbad7 ⊢
  generalize hfb : sqlite_checked_get_be16_typed buf (pos + 101) = first_fb at hbad7 ⊢
  generalize hc : sqlite_checked_get_be16_typed buf (pos + 103) = cells at hbad7 ⊢
  generalize hrc : sqlite_checked_get_be16_typed buf (pos + 105) = raw_ccs at hbad7 ⊢
  generalize hfr : sqlite_checked_get_u8_typed buf (pos + 107) = frag at hbad7 ⊢
  by_cases h1 : (!decide (ptype = 13) && !decide (ptype = 5)) = true
  · simp only [h1, ↓reduceIte]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (decide (ptype = 5) &&
                 (decide ((if ptype = 5 then sqlite_checked_get_be32_typed buf (pos + 108) else 2) < 2) ||
                  decide ((if ptype = 5 then sqlite_checked_get_be32_typed buf (pos + 108) else 2) > pages))) = true
  · simp only [h2, ↓reduceIte]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (((decide (usable < 480) || decide (cells < 0)) || decide (cells > max_cells)) ||
                 decide ((100 + if ptype = 13 then 8 else 12) + 2 * cells > usable)) = true
  · simp only [h3, ↓reduceIte]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : ((decide ((if raw_ccs = 0 then 65536 else raw_ccs) <
                          (100 + if ptype = 13 then 8 else 12) + 2 * cells) ||
                  decide ((if raw_ccs = 0 then 65536 else raw_ccs) > usable)) ||
                 decide (frag > 60)) = true
  · simp only [h4, ↓reduceIte]
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : (!decide (first_fb = 0) &&
                 (decide (first_fb < if raw_ccs = 0 then 65536 else raw_ccs) ||
                  decide (first_fb > usable - 4))) = true
  · simp only [h5, ↓reduceIte]
  exfalso
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
             decide_eq_false_iff_not] at h1 h2 h3 h4 h5
  rcases hbad7 with hb | hb | hb | hb | hb
  · exact h1 hb
  · exact h2 hb
  · rcases hb with h | h | h | h
    · exact h3 (Or.inl (Or.inl (Or.inl h)))
    · exact h3 (Or.inl (Or.inl (Or.inr h)))
    · exact h3 (Or.inl (Or.inr h))
    · exact h3 (Or.inr h)
  · rcases hb with h | h | h
    · exact h4 (Or.inl (Or.inl h))
    · exact h4 (Or.inl (Or.inr h))
    · exact h4 (Or.inr h)
  · exact h5 hb

/-- Independent inductive specification of a valid SQLite3 Page-1 freeblock chain starting
    at `fb` within `[ccs, usable)` with fuel `n`: every reachable freeblock satisfies
    `ccs ≤ fb ≤ usable - 4`, `4 ≤ sz ≤ usable - fb`, and either `nxt = 0` or
    `fb + sz + 4 ≤ nxt ≤ usable - 4` with a valid tail chain. -/
def fbChainValid (buf : List Int) (pos usable ccs fb : Int) : Nat → Prop
  | 0 => False
  | n + 1 =>
      ccs ≤ fb ∧ fb ≤ usable - 4 ∧
      let nxt := sqlite_checked_get_be16_typed buf (pos + fb)
      let sz := sqlite_checked_get_be16_typed buf (pos + (fb + 2))
      4 ≤ sz ∧ sz ≤ usable - fb ∧
      (nxt = 0 ∨ (fb + sz + 4 ≤ nxt ∧ nxt ≤ usable - 4 ∧ fbChainValid buf pos usable ccs nxt n))

/-- Independent membership predicate: byte offset `k` lies inside some freeblock `[fb, fb + sz)`
    reachable along the freeblock chain starting at `fb` within fuel `n`. -/
def inFbChain (buf : List Int) (pos fb k : Int) : Nat → Prop
  | 0 => False
  | n + 1 =>
      let nxt := sqlite_checked_get_be16_typed buf (pos + fb)
      let sz := sqlite_checked_get_be16_typed buf (pos + (fb + 2))
      (fb ≤ k ∧ k < fb + sz) ∨ (nxt ≠ 0 ∧ inFbChain buf pos nxt k n)

private theorem pow2_pos_int (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

private theorem nat_add_pow2_div_mod_same (w r : Nat) (h0 : (w / 2 ^ r) % 2 = 0) :
    ((w + 2 ^ r) / 2 ^ r) % 2 = 1 := by
  have hp : 0 < 2 ^ r := Nat.pow_pos (by omega)
  rw [Nat.add_div_right w hp]
  omega

private theorem nat_add_pow2_div_mod_lt (w r1 r2 : Nat) (hlt : r2 < r1) :
    ((w + 2 ^ r1) / 2 ^ r2) % 2 = (w / 2 ^ r2) % 2 := by
  have hp2 : 0 < 2 ^ r2 := Nat.pow_pos (by omega)
  have hsplit : 2 ^ r1 = 2 ^ (r1 - r2) * 2 ^ r2 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
  have heven : 2 ^ (r1 - r2) % 2 = 0 := by
    have hge : 1 ≤ r1 - r2 := by omega
    rw [show r1 - r2 = (r1 - r2 - 1) + 1 by omega, Nat.pow_succ]
    omega
  rw [hsplit, Nat.add_mul_div_right w _ hp2]
  omega

private theorem nat_add_pow2_div_gt (w r1 r2 : Nat) (hgt : r1 < r2) (h0 : (w / 2 ^ r1) % 2 = 0) :
    (w + 2 ^ r1) / 2 ^ r2 = w / 2 ^ r2 := by
  have hp1 : 0 < 2 ^ r1 := Nat.pow_pos (by omega)
  have hp2 : 0 < 2 ^ r2 := Nat.pow_pos (by omega)
  have hdvd : 2 ^ (r1 + 1) ∣ 2 ^ r2 := by
    refine ⟨2 ^ (r2 - (r1 + 1)), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    cases k with
    | zero => simp at hk
    | succ _ => exact Nat.succ_pos _
  have hq : w = (w / 2 ^ r2) * 2 ^ r2 + w % 2 ^ r2 := (Nat.div_add_mod' w (2 ^ r2)).symm
  have hmul : 2 ^ r2 = (2 * k) * 2 ^ r1 := by
    rw [hk, Nat.pow_succ, Nat.mul_comm (2 ^ r1) 2, Nat.mul_assoc, Nat.mul_comm (2 ^ r1) k, ← Nat.mul_assoc]
  have hrem_bit : ((w % 2 ^ r2) / 2 ^ r1) % 2 = 0 := by
    have h1 : w / 2 ^ r1 = (w / 2 ^ r2) * (2 * k) + (w % 2 ^ r2) / 2 ^ r1 := by
      have hw' : w = w % 2 ^ r2 + (w / 2 ^ r2 * (2 * k)) * 2 ^ r1 := by
        calc w = (w / 2 ^ r2) * 2 ^ r2 + w % 2 ^ r2 := hq
          _ = (w / 2 ^ r2) * ((2 * k) * 2 ^ r1) + w % 2 ^ r2 := by rw [hmul]
          _ = w % 2 ^ r2 + (w / 2 ^ r2 * (2 * k)) * 2 ^ r1 := by rw [Nat.add_comm, ← Nat.mul_assoc]
      calc w / 2 ^ r1
          = (w % 2 ^ r2 + (w / 2 ^ r2 * (2 * k)) * 2 ^ r1) / 2 ^ r1 := by rw [← hw']
        _ = (w % 2 ^ r2) / 2 ^ r1 + (w / 2 ^ r2 * (2 * k)) := Nat.add_mul_div_right _ _ hp1
        _ = (w / 2 ^ r2) * (2 * k) + (w % 2 ^ r2) / 2 ^ r1 := Nat.add_comm _ _
    rw [h1, show w / 2 ^ r2 * (2 * k) = 2 * (w / 2 ^ r2 * k) by
          rw [Nat.mul_comm (w / 2 ^ r2), Nat.mul_assoc, Nat.mul_comm k], Nat.mul_add_mod] at h0
    exact h0
  have hrem_lt : w % 2 ^ r2 + 2 ^ r1 < 2 ^ r2 := by
    let rem := w % 2 ^ r2
    have hrem_bound : rem < 2 ^ r2 := Nat.mod_lt w hp2
    have hdiv_lt : rem / 2 ^ r1 < 2 * k := by
      have h1 : (rem / 2 ^ r1) * 2 ^ r1 ≤ rem := Nat.div_mul_le_self rem (2 ^ r1)
      apply Nat.lt_of_not_ge
      intro hge
      have h2 : (2 * k) * 2 ^ r1 ≤ (rem / 2 ^ r1) * 2 ^ r1 := Nat.mul_le_mul_right _ hge
      omega
    have hrem_even : (rem / 2 ^ r1) % 2 = 0 := hrem_bit
    have hdiv_le : rem / 2 ^ r1 + 1 ≤ 2 * k - 1 := by omega
    have hrem_eq : rem = (rem / 2 ^ r1) * 2 ^ r1 + rem % 2 ^ r1 := (Nat.div_add_mod' rem (2 ^ r1)).symm
    have hmod_lt : rem % 2 ^ r1 < 2 ^ r1 := Nat.mod_lt rem hp1
    have hstep : (rem / 2 ^ r1 + 1) * 2 ^ r1 ≤ (2 * k - 1) * 2 ^ r1 :=
      Nat.mul_le_mul_right _ hdiv_le
    have hmul2 : (2 * k - 1) * 2 ^ r1 + 2 ^ r1 = (2 * k) * 2 ^ r1 := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  have hcomb : w + 2 ^ r1 = (w / 2 ^ r2) * 2 ^ r2 + (w % 2 ^ r2 + 2 ^ r1) := by omega
  rw [hcomb, Nat.add_comm, Nat.add_mul_div_right _ _ hp2, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]

private theorem int_fdiv_nat (a b : Nat) :
    Int.fdiv (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a / b) := by
  rw [Int.fdiv_eq_ediv]
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, true_or, ↓reduceIte, Int.sub_zero, ← Int.natCast_ediv]

private theorem int_fmod_nat (a b : Nat) :
    Int.fmod (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a % b) := by
  rw [Int.fmod_eq_emod]
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, true_or, ↓reduceIte, Int.add_zero, ← Int.natCast_emod]

private theorem int_fdiv_fmod_nat (w m : Nat) (_hm : 0 < m) :
    Int.fmod (Int.fdiv (Int.ofNat w) (Int.ofNat m)) 2 = Int.ofNat ((w / m) % 2) := by
  rw [int_fdiv_nat, show (2 : Int) = Int.ofNat 2 from rfl, int_fmod_nat]

private theorem clear_bitmap_loop_len (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (sqlite_checked_clear_bitmap_loop_typed mt i rem hrem) = aI64VecLenTyped mt := by
  fun_induction sqlite_checked_clear_bitmap_loop_typed mt i rem hrem
  · rfl
  · rename_i ih; rw [ih, put_i64_len]

private theorem set_bit_i64_len (mt : List Int) (i mask : Int) :
    aI64VecLenTyped (sqlite_checked_set_bit_i64_typed mt i mask) = aI64VecLenTyped mt := by
  unfold sqlite_checked_set_bit_i64_typed
  split
  · dsimp only; split
    · rfl
    · exact put_i64_len mt i _
  · rfl

private theorem set_bit_i64_ref_ne (mt : List Int) (i j mask : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (sqlite_checked_set_bit_i64_typed mt i mask) j = aI64VecRefTyped mt j := by
  unfold sqlite_checked_set_bit_i64_typed
  split
  · dsimp only; split
    · rfl
    · exact put_i64_ref_ne mt i j _ hj hne
  · rfl

private theorem fb_bit_mark_len (mt : List Int) (idx : Int) :
    aI64VecLenTyped (sqlite_checked_fb_bit_mark_typed mt idx) = aI64VecLenTyped mt :=
  set_bit_i64_len mt _ _

private theorem fb_bit_mark_ref0 (mt : List Int) (idx : Int) (hidx : 0 ≤ idx) :
    aI64VecRefTyped (sqlite_checked_fb_bit_mark_typed mt idx) 0 = aI64VecRefTyped mt 0 := by
  unfold sqlite_checked_fb_bit_mark_typed
  have hdiv : 0 ≤ Int.fdiv idx 32 := by rw [Int.fdiv_eq_ediv]; omega
  exact set_bit_i64_ref_ne mt _ 0 _ (by omega) (by omega)

private theorem mark_fb_bits_loop_len (mt : List Int) (p rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (sqlite_checked_mark_fb_bits_loop_typed mt p rem hrem) = aI64VecLenTyped mt := by
  fun_induction sqlite_checked_mark_fb_bits_loop_typed mt p rem hrem
  · rfl
  · rename_i ih; rw [ih, fb_bit_mark_len]

private theorem mark_freeblocks_loop_len (buf : List Int) (pos usable ccs fb rem : Int)
    (mt : List Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem mt hrem) =
      aI64VecLenTyped mt := by
  fun_induction sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem mt hrem
  · exact put_i64_len _ _ _
  · exact put_i64_len _ _ _
  · exact put_i64_len _ _ _
  · rw [put_i64_len, mark_fb_bits_loop_len]
  · exact put_i64_len _ _ _
  · rename_i ih; rw [ih, mark_fb_bits_loop_len]

/-- 15. Universal inductive soundness & completeness of `mark-freeblocks-loop`:
    for any `mt` with `len(mt) >= 10` and `rem >= 0`, `get-i64 res 0 = 0` iff the entire
    reachable freeblock chain satisfies `fbChainValid` (`ccs <= fb <= usable - 4`,
    `4 <= sz <= usable - fb`, and `next == 0 ∨ fb + sz + 4 <= next <= usable - 4`),
    and every invalid chain writes `-9` into `res[0]`. -/
theorem sqlite_mark_freeblocks_chain_sound_universal (buf mt : List Int)
    (pos usable ccs fb rem : Int) (hrem : rem ≥ 0) (hm : 10 ≤ aI64VecLenTyped mt) :
    let res := sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem mt hrem
    aI64VecLenTyped res = aI64VecLenTyped mt ∧
    (sqlite_checked_get_i64_typed res 0 = 0 ↔ fbChainValid buf pos usable ccs fb rem.toNat) ∧
    (¬ fbChainValid buf pos usable ccs fb rem.toNat → sqlite_checked_get_i64_typed res 0 = -9) := by
  have hlen := mark_freeblocks_loop_len buf pos usable ccs fb rem mt hrem
  refine ⟨hlen, ?_⟩
  have hboth :
      (sqlite_checked_get_i64_typed
         (sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem mt hrem) 0 = 0 ↔
       fbChainValid buf pos usable ccs fb rem.toNat) ∧
      (¬ fbChainValid buf pos usable ccs fb rem.toNat →
       sqlite_checked_get_i64_typed
         (sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem mt hrem) 0 = -9) := by
    fun_induction sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem mt hrem with
    | case1 fb1 rem1 mt1 hrem1 hle =>
      have hr0 : rem1.toNat = 0 := by omega
      rw [hr0]; unfold fbChainValid
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len]; omega),
          put_i64_ref_same mt1 0 (-9) (by omega) (by omega)]
      exact ⟨by constructor <;> intro h <;> (try omega) <;> exact False.elim h, fun _ => rfl⟩
    | case2 fb1 rem1 mt1 hrem1 hgt hbad =>
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc]; unfold fbChainValid
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len]; omega),
          put_i64_ref_same mt1 0 (-9) (by omega) (by omega)]
      have hnot : ¬ (ccs ≤ fb1 ∧ fb1 ≤ usable - 4 ∧
                     4 ≤ sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) ∧
                     sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) ≤ usable - fb1 ∧
                     (sqlite_checked_get_be16_typed buf (pos + fb1) = 0 ∨
                      fb1 + sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) + 4 ≤
                        sqlite_checked_get_be16_typed buf (pos + fb1) ∧
                      sqlite_checked_get_be16_typed buf (pos + fb1) ≤ usable - 4 ∧
                      fbChainValid buf pos usable ccs (sqlite_checked_get_be16_typed buf (pos + fb1)) (rem1 - 1).toNat)) := by
        intro h; omega
      exact ⟨by constructor <;> intro h <;> (try omega) <;> exact False.elim (hnot h), fun _ => rfl⟩
    | case3 fb1 rem1 mt1 hrem1 hgt hfb_ok pb1 sz1 hbad_sz =>
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc]; unfold fbChainValid
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_sz
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len]; omega),
          put_i64_ref_same mt1 0 (-9) (by omega) (by omega)]
      have hnot : ¬ (ccs ≤ fb1 ∧ fb1 ≤ usable - 4 ∧
                     4 ≤ sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) ∧
                     sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) ≤ usable - fb1 ∧
                     (sqlite_checked_get_be16_typed buf (pos + fb1) = 0 ∨
                      fb1 + sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) + 4 ≤
                        sqlite_checked_get_be16_typed buf (pos + fb1) ∧
                      sqlite_checked_get_be16_typed buf (pos + fb1) ≤ usable - 4 ∧
                      fbChainValid buf pos usable ccs (sqlite_checked_get_be16_typed buf (pos + fb1)) (rem1 - 1).toNat)) := by
        intro h; omega
      exact ⟨by constructor <;> intro h <;> (try omega) <;> exact False.elim (hnot h), fun _ => rfl⟩
    | case4 fb1 rem1 mt1 hrem1 hgt hfb_ok pb0 pb1 nxt1 sz1 hsz_ok hnxt0 =>
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc]; unfold fbChainValid
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfb_ok hsz_ok
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len, mark_fb_bits_loop_len]; omega),
          put_i64_ref_same _ 0 0 (by omega) (by rw [mark_fb_bits_loop_len]; omega)]
      have hval : ccs ≤ fb1 ∧ fb1 ≤ usable - 4 ∧
                  4 ≤ sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) ∧
                  sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) ≤ usable - fb1 ∧
                  (sqlite_checked_get_be16_typed buf (pos + fb1) = 0 ∨
                   fb1 + sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) + 4 ≤
                     sqlite_checked_get_be16_typed buf (pos + fb1) ∧
                   sqlite_checked_get_be16_typed buf (pos + fb1) ≤ usable - 4 ∧
                   fbChainValid buf pos usable ccs (sqlite_checked_get_be16_typed buf (pos + fb1)) (rem1 - 1).toNat) :=
        ⟨by omega, by omega, by omega, by omega, Or.inl hnxt0⟩
      exact ⟨⟨fun _ => hval, fun _ => rfl⟩, fun hnot => False.elim (hnot hval)⟩
    | case5 fb1 rem1 mt1 hrem1 hgt hfb_ok pb0 pb1 nxt1 sz1 hsz_ok hnxt_nz hbad_nxt =>
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc]; unfold fbChainValid
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_nxt
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len]; omega),
          put_i64_ref_same mt1 0 (-9) (by omega) (by omega)]
      have hnot : ¬ (ccs ≤ fb1 ∧ fb1 ≤ usable - 4 ∧
                     4 ≤ sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) ∧
                     sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) ≤ usable - fb1 ∧
                     (sqlite_checked_get_be16_typed buf (pos + fb1) = 0 ∨
                      fb1 + sqlite_checked_get_be16_typed buf (pos + (fb1 + 2)) + 4 ≤
                        sqlite_checked_get_be16_typed buf (pos + fb1) ∧
                      sqlite_checked_get_be16_typed buf (pos + fb1) ≤ usable - 4 ∧
                      fbChainValid buf pos usable ccs (sqlite_checked_get_be16_typed buf (pos + fb1)) (rem1 - 1).toNat)) := by
        intro ⟨_, _, _, _, hdisj⟩
        rcases hdisj with h0 | ⟨h1, h2, _⟩
        · exact hnxt_nz h0
        · omega
      exact ⟨by constructor <;> intro h <;> (try omega) <;> exact False.elim (hnot h), fun _ => rfl⟩
    | case6 fb1 rem1 mt1 hrem1 hgt hfb_ok pb0 pb1 nxt1 sz1 hsz_ok hnxt_nz hnxt_ok ih =>
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc]; unfold fbChainValid
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfb_ok hsz_ok hnxt_ok
      have hrec := ih (by rw [mark_fb_bits_loop_len]; exact hm)
                      (mark_freeblocks_loop_len buf pos usable ccs nxt1 (rem1 - 1) _ (by omega))
      refine ⟨?_, ?_⟩
      · rw [hrec.1]
        constructor
        · intro ht
          exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨by omega, by omega, ht⟩⟩
        · intro ⟨_, _, _, _, hdisj⟩
          rcases hdisj with h0 | ⟨_, _, ht⟩
          · exact False.elim (hnxt_nz h0)
          · exact ht
      · intro hnot
        apply hrec.2
        intro ht
        exact hnot ⟨by omega, by omega, by omega, by omega, Or.inr ⟨by omega, by omega, ht⟩⟩
  exact hboth

/-- 16. Universal inductive characterization of `check-cells-loop`:
    returns `0` iff EVERY Page-1 cell pointer `k ∈ [0, rem)` at `ptr_base + 2 * (i + k)`
    satisfies `ccs ≤ cptr ≤ usable - 4` AND (`check_fb = false ∨ fb-bit-set? mt cptr = false`);
    otherwise returns `-9` (OOB cell pointer) or `-10` (`check_fb = true` and bitmap hit). -/
theorem sqlite_check_cells_loop_iff_universal (buf mt : List Int)
    (ptr_base ccs usable : Int) (check_fb : Bool) (i rem : Int) (hrem : rem ≥ 0) :
    (sqlite_checked_check_cells_loop_typed buf mt ptr_base ccs usable check_fb i rem hrem = 0 ↔
      ∀ k : Int, 0 ≤ k → k < rem →
        let c := sqlite_checked_get_be16_typed buf (ptr_base + 2 * (i + k))
        ccs ≤ c ∧ c ≤ usable - 4 ∧ (check_fb = false ∨ sqlite_checked_fb_bit_set_p_typed mt c 0 = false)) ∧
    (sqlite_checked_check_cells_loop_typed buf mt ptr_base ccs usable check_fb i rem hrem = 0 ∨
     sqlite_checked_check_cells_loop_typed buf mt ptr_base ccs usable check_fb i rem hrem = -9 ∨
     sqlite_checked_check_cells_loop_typed buf mt ptr_base ccs usable check_fb i rem hrem = -10) ∧
    (∀ k : Int, 0 ≤ k → k < rem →
      (∀ j : Int, 0 ≤ j → j < k →
        let cj := sqlite_checked_get_be16_typed buf (ptr_base + 2 * (i + j))
        ccs ≤ cj ∧ cj ≤ usable - 4 ∧ (check_fb = false ∨ sqlite_checked_fb_bit_set_p_typed mt cj 0 = false)) →
      let ck := sqlite_checked_get_be16_typed buf (ptr_base + 2 * (i + k))
      ((ck < ccs ∨ ck > usable - 4) →
        sqlite_checked_check_cells_loop_typed buf mt ptr_base ccs usable check_fb i rem hrem = -9) ∧
      (ccs ≤ ck → ck ≤ usable - 4 → check_fb = true → sqlite_checked_fb_bit_set_p_typed mt ck 0 = true →
        sqlite_checked_check_cells_loop_typed buf mt ptr_base ccs usable check_fb i rem hrem = -10)) := by
  fun_induction sqlite_checked_check_cells_loop_typed buf mt ptr_base ccs usable check_fb i rem hrem
  · refine ⟨⟨fun _ k hk0 hklt => by omega, fun _ => rfl⟩, Or.inl rfl, fun k hk0 hklt => by omega⟩
  · rename_i i1 rem1 hrem1 hgt cptr hbad
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    refine ⟨⟨fun h => by omega, fun hall => ?_⟩, Or.inr (Or.inl rfl), ?_⟩
    · have h0 := hall 0 (by omega) (by omega)
      dsimp only at h0; rw [Int.add_zero] at h0; omega
    · intro k hk0 hklt hprev
      refine ⟨fun _ => rfl, fun h1 h2 _ _ => ?_⟩
      by_cases hk : k = 0
      · subst hk; rw [Int.add_zero] at h1 h2; omega
      · have h0 := hprev 0 (by omega) (by omega)
        dsimp only at h0; rw [Int.add_zero] at h0; omega
  · rename_i i1 rem1 hrem1 hgt cptr hok hhit
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
    have hhit' : check_fb = true ∧ sqlite_checked_fb_bit_set_p_typed mt cptr 0 = true := by
      cases check_fb
      · simp at hhit
      · exact ⟨rfl, hhit⟩
    refine ⟨⟨fun h => by omega, fun hall => ?_⟩, Or.inr (Or.inr rfl), ?_⟩
    · have h0 := hall 0 (by omega) (by omega)
      dsimp only at h0; rw [Int.add_zero] at h0
      rcases h0.2.2 with hf | hb
      · rw [hhit'.1] at hf; cases hf
      · rw [hhit'.2] at hb; cases hb
    · intro k hk0 hklt hprev
      refine ⟨fun hbadk => ?_, fun _ _ _ _ => rfl⟩
      by_cases hk : k = 0
      · subst hk; rw [Int.add_zero] at hbadk; omega
      · have h0 := hprev 0 (by omega) (by omega)
        dsimp only at h0; rw [Int.add_zero] at h0
        rcases h0.2.2 with hf | hb
        · rw [hhit'.1] at hf; cases hf
        · rw [hhit'.2] at hb; cases hb
  · rename_i i1 rem1 hrem1 hgt cptr hok hnohit ih
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
    have hok0 : ccs ≤ cptr ∧ cptr ≤ usable - 4 ∧
        (check_fb = false ∨ sqlite_checked_fb_bit_set_p_typed mt cptr 0 = false) := by
      refine ⟨by omega, by omega, ?_⟩
      cases check_fb
      · exact Or.inl rfl
      · right
        cases hb : sqlite_checked_fb_bit_set_p_typed mt cptr 0
        · rfl
        · exfalso; exact hnohit (by simp [hb])
    refine ⟨?_, ih.2.1, ?_⟩
    · rw [ih.1]
      constructor
      · intro hall k hk0 hklt
        dsimp only
        by_cases hk : k = 0
        · subst hk; rw [Int.add_zero]; exact hok0
        · have h := hall (k - 1) (by omega) (by omega)
          dsimp only at h
          rw [show i1 + 1 + (k - 1) = i1 + k by omega] at h
          exact h
      · intro hall k hk0 hklt
        have h := hall (k + 1) (by omega) (by omega)
        dsimp only at h ⊢
        rw [show i1 + (k + 1) = i1 + 1 + k by omega] at h
        exact h
    · intro k hk0 hklt hprev
      by_cases hk : k = 0
      · subst hk
        dsimp only; rw [Int.add_zero]
        refine ⟨fun hbadk => by omega, fun _ _ hcf hbt => ?_⟩
        rcases hok0.2.2 with hf | hb
        · rw [hcf] at hf; cases hf
        · rw [hbt] at hb; cases hb
      · have hprev' : ∀ j : Int, 0 ≤ j → j < k - 1 →
            let cj := sqlite_checked_get_be16_typed buf (ptr_base + 2 * (i1 + 1 + j))
            ccs ≤ cj ∧ cj ≤ usable - 4 ∧
            (check_fb = false ∨ sqlite_checked_fb_bit_set_p_typed mt cj 0 = false) := by
          intro j hj0 hjlt
          have h := hprev (j + 1) (by omega) (by omega)
          dsimp only at h ⊢
          rw [show i1 + (j + 1) = i1 + 1 + j by omega] at h
          exact h
        have hrec := ih.2.2 (k - 1) (by omega) (by omega) hprev'
        dsimp only at hrec ⊢
        rw [show i1 + 1 + (k - 1) = i1 + k by omega] at hrec
        exact hrec

/-- 17. Universal exact equivalence between `fb-bit-set?` on the cleared & marked scratch
    bitmap `mark-freeblocks-loop ... (clear-bitmap-loop mt 0 ((usable + 31) / 32))` and the
    independently defined freeblock interval membership predicate `inFbChain`. -/
theorem sqlite_bitmap_freeblock_equiv_universal (buf mt : List Int)
    (pos usable ccs fb rem : Int) (hrem : rem ≥ 0)
    (hmlen : 2058 ≤ aI64VecLenTyped mt)
    (hu1 : 480 ≤ usable) (hu2 : usable ≤ 65536) (hccs0 : 0 ≤ ccs)
    (hval : fbChainValid buf pos usable ccs fb rem.toNat) :
    let m0 := sqlite_checked_clear_bitmap_loop_typed mt 0 (Int.fdiv (usable + 31) 32)
                (by rw [Int.fdiv_eq_ediv]; omega)
    let m1 := sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem m0 hrem
    sqlite_checked_get_i64_typed m1 0 = 0 ∧
    ∀ j : Int, 0 ≤ j → j < usable →
      (sqlite_checked_fb_bit_set_p_typed m1 j 0 = true ↔ inFbChain buf pos fb j rem.toNat) := by
  have bit_mask32_eq (r : Int) (hr0 : 0 ≤ r) (hr1 : r < 32) :
      sqlite_checked_bit_mask32_typed r = (2 : Int) ^ r.toNat := by
    have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
             r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
             r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨
             r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have clear_bitmap_loop_ref_in (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) (w : Int)
      (hi0 : 0 ≤ i) (hw0 : i ≤ w) (hw1 : w < i + rem) (hwn : 10 + w < aI64VecLenTyped mt) :
      aI64VecRefTyped (sqlite_checked_clear_bitmap_loop_typed mt i rem hrem) (10 + w) = 0 := by
    fun_induction sqlite_checked_clear_bitmap_loop_typed mt i rem hrem generalizing w
    · omega
    · rename_i mt1 i1 rem1 hrem1 _ ih
      by_cases hweq : w = i1
      · subst hweq
        have hne_loop : ∀ (m : List Int) (i2 r2 : Int) (hr2 : r2 ≥ 0) (k : Int),
            0 ≤ k → k < i2 →
            aI64VecRefTyped (sqlite_checked_clear_bitmap_loop_typed m i2 r2 hr2) (10 + k) =
              aI64VecRefTyped m (10 + k) := by
          intro m i2 r2 hr2
          fun_induction sqlite_checked_clear_bitmap_loop_typed m i2 r2 hr2
          · intro k _ _; rfl
          · rename_i m3 i3 r3 hr3 _ ih3
            intro k hk0 hklt
            rw [ih3 k hk0 (by omega), put_i64_ref_ne _ _ _ _ (by omega) (by omega)]
        rw [hne_loop _ _ _ _ w (by omega) (by omega)]
        exact put_i64_ref_same mt1 (10 + w) 0 (by omega) hwn
      · exact ih w (by omega) (by omega) (by omega) (by rw [put_i64_len]; omega)
  have fb_bit_mark_word_bounds (mt : List Int) (words idx : Int)
      (hmlen : 2058 ≤ aI64VecLenTyped mt) (hwords : 0 ≤ words ∧ words ≤ 2048)
      (hidx0 : 0 ≤ idx) (hidx1 : idx < 32 * words)
      (hwb : ∀ w : Int, 0 ≤ w → w < words →
        0 ≤ aI64VecRefTyped mt (10 + w) ∧ aI64VecRefTyped mt (10 + w) < (2 : Int) ^ 32) :
      (∀ w : Int, 0 ≤ w → w < words →
        0 ≤ aI64VecRefTyped (sqlite_checked_fb_bit_mark_typed mt idx) (10 + w) ∧
        aI64VecRefTyped (sqlite_checked_fb_bit_mark_typed mt idx) (10 + w) < (2 : Int) ^ 32) ∧
      (∀ j : Int, 0 ≤ j → j < 32 * words →
        (sqlite_checked_fb_bit_set_p_typed (sqlite_checked_fb_bit_mark_typed mt idx) j 0 = true ↔
         j = idx ∨ sqlite_checked_fb_bit_set_p_typed mt j 0 = true)) := by
    have hdiv_i : 0 ≤ Int.fdiv idx 32 ∧ Int.fdiv idx 32 < words := by
      rw [Int.fdiv_eq_ediv]; omega
    have hmod_i : 0 ≤ Int.fmod idx 32 ∧ Int.fmod idx 32 < 32 := by
      rw [Int.fmod_eq_emod]; omega
    have hmask_i : sqlite_checked_bit_mask32_typed (Int.fmod idx 32) = (2 : Int) ^ (Int.fmod idx 32).toNat :=
      bit_mask32_eq _ hmod_i.1 hmod_i.2
    have hmp : (0 : Int) < (2 : Int) ^ (Int.fmod idx 32).toNat := pow2_pos_int _
    have hslot_ok : 0 ≤ 10 + Int.fdiv idx 32 ∧ 10 + Int.fdiv idx 32 < aI64VecLenTyped mt := by omega
    have hw0 := hwb (Int.fdiv idx 32) hdiv_i.1 hdiv_i.2
    let wv : Nat := (aI64VecRefTyped mt (10 + Int.fdiv idx 32)).toNat
    let r1 : Nat := (Int.fmod idx 32).toNat
    have hwv_eq : aI64VecRefTyped mt (10 + Int.fdiv idx 32) = Int.ofNat wv :=
      (Int.toNat_of_nonneg hw0.1).symm
    have hr1_lt : r1 < 32 := by simp only [r1]; omega
    have hpw_eq : (2 : Int) ^ r1 = Int.ofNat (2 ^ r1) := by simp
    have hbit1_eq : Int.fmod (Int.fdiv (aI64VecRefTyped mt (10 + Int.fdiv idx 32)) ((2 : Int) ^ r1)) 2 =
        Int.ofNat ((wv / 2 ^ r1) % 2) := by
      rw [hwv_eq, hpw_eq]
      exact int_fdiv_fmod_nat wv (2 ^ r1) (Nat.pow_pos (by omega))
    have hwb_out : ∀ w : Int, 0 ≤ w → w < words →
        0 ≤ aI64VecRefTyped (sqlite_checked_fb_bit_mark_typed mt idx) (10 + w) ∧
        aI64VecRefTyped (sqlite_checked_fb_bit_mark_typed mt idx) (10 + w) < (2 : Int) ^ 32 := by
      intro w hw_lo hw_hi
      by_cases hweq : w = Int.fdiv idx 32
      · subst hweq
        unfold sqlite_checked_fb_bit_mark_typed sqlite_checked_set_bit_i64_typed
        rw [hmask_i]
        have hcond : (((decide (10 + Int.fdiv idx 32 ≥ 0)) &&
                       (decide (10 + Int.fdiv idx 32 < aI64VecLenTyped mt))) &&
                      (decide ((2 : Int) ^ (Int.fmod idx 32).toNat > 0))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by omega, by omega⟩, hmp⟩
        simp only [hcond, ↓reduceDIte]
        split
        · exact hw0
        · rename_i hne1
          rw [put_i64_ref_same mt _ _ hslot_ok.1 hslot_ok.2]
          have hzero : (wv / 2 ^ r1) % 2 = 0 := by
            rw [hbit1_eq] at hne1
            have : (wv / 2 ^ r1) % 2 ≠ 1 := by intro h; apply hne1; rw [h]; rfl
            omega
          have hlt32 : (wv + 2 ^ r1) / 2 ^ 32 = wv / 2 ^ 32 :=
            nat_add_pow2_div_gt wv r1 32 hr1_lt hzero
          have hwv_lt : wv < 2 ^ 32 := by omega
          have hdiv0 : (wv + 2 ^ r1) / 2 ^ 32 = 0 := by rw [hlt32, Nat.div_eq_of_lt hwv_lt]
          have hsum_lt : wv + 2 ^ r1 < 2 ^ 32 := by
            apply Nat.lt_of_not_ge
            intro hge
            have h1 : 1 ≤ (wv + 2 ^ r1) / 2 ^ 32 := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by omega)
            omega
          change 0 ≤ aI64VecRefTyped mt (10 + Int.fdiv idx 32) + (2 : Int) ^ r1 ∧
                 aI64VecRefTyped mt (10 + Int.fdiv idx 32) + (2 : Int) ^ r1 < (2 : Int) ^ 32
          rw [hwv_eq, hpw_eq]
          simp only [Int.ofNat_eq_natCast]
          constructor <;> omega
      · unfold sqlite_checked_fb_bit_mark_typed
        rw [set_bit_i64_ref_ne mt _ _ _ (by omega) (by omega)]
        exact hwb w hw_lo hw_hi
    refine ⟨hwb_out, ?_⟩
    intro j hj0 hj1
    have hdiv_j : 0 ≤ Int.fdiv j 32 ∧ Int.fdiv j 32 < words := by
      rw [Int.fdiv_eq_ediv]; omega
    have hmod_j : 0 ≤ Int.fmod j 32 ∧ Int.fmod j 32 < 32 := by
      rw [Int.fmod_eq_emod]; omega
    have hmask_j : sqlite_checked_bit_mask32_typed (Int.fmod j 32) = (2 : Int) ^ (Int.fmod j 32).toNat :=
      bit_mask32_eq _ hmod_j.1 hmod_j.2
    have hmp_j : (0 : Int) < (2 : Int) ^ (Int.fmod j 32).toNat := pow2_pos_int _
    by_cases hsame_w : Int.fdiv j 32 = Int.fdiv idx 32
    · let r2 : Nat := (Int.fmod j 32).toNat
      have hr2_lt : r2 < 32 := by simp only [r2]; omega
      have hpw2_eq : (2 : Int) ^ r2 = Int.ofNat (2 ^ r2) := by simp
      have hjeq_iff : j = idx ↔ r2 = r1 := by
        have hj_id : j = 32 * Int.fdiv j 32 + Int.fmod j 32 := by
          rw [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega
        have hi_id : idx = 32 * Int.fdiv idx 32 + Int.fmod idx 32 := by
          rw [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega
        simp only [r1, r2]; omega
      unfold sqlite_checked_fb_bit_set_p_typed
      simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
      rw [get_i64_in_bounds _ _ (by omega) (by rw [fb_bit_mark_len]; omega),
          get_i64_in_bounds _ _ (by omega) (by omega), hmask_j]
      have hnot_le : ¬ ((2 : Int) ^ (Int.fmod j 32).toNat ≤ 0) := Int.not_le.mpr hmp_j
      simp only [hnot_le, ↓reduceDIte, decide_eq_true_eq]
      rw [hsame_w]
      unfold sqlite_checked_fb_bit_mark_typed sqlite_checked_set_bit_i64_typed
      rw [hmask_i]
      have hcond : (((decide (10 + Int.fdiv idx 32 ≥ 0)) &&
                     (decide (10 + Int.fdiv idx 32 < aI64VecLenTyped mt))) &&
                    (decide ((2 : Int) ^ (Int.fmod idx 32).toNat > 0))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by omega, by omega⟩, hmp⟩
      simp only [hcond, ↓reduceDIte]
      split
      · rename_i halready
        constructor
        · intro h; exact Or.inr h
        · intro h; rcases h with rfl | h
          · exact halready
          · exact h
      · rename_i hne1
        rw [put_i64_ref_same mt _ _ hslot_ok.1 hslot_ok.2]
        have hzero : (wv / 2 ^ r1) % 2 = 0 := by
          rw [hbit1_eq] at hne1
          have : (wv / 2 ^ r1) % 2 ≠ 1 := by intro h; apply hne1; rw [h]; rfl
          omega
        have hsum_nat : aI64VecRefTyped mt (10 + Int.fdiv idx 32) + (2 : Int) ^ r1 = Int.ofNat (wv + 2 ^ r1) := by
          rw [hwv_eq, hpw_eq]; rfl
        rw [hsum_nat, hwv_eq, hpw2_eq,
            int_fdiv_fmod_nat (wv + 2 ^ r1) (2 ^ r2) (Nat.pow_pos (by omega)),
            int_fdiv_fmod_nat wv (2 ^ r2) (Nat.pow_pos (by omega))]
        rw [hjeq_iff]
        by_cases hrr : r2 = r1
        · rw [hrr, nat_add_pow2_div_mod_same wv r1 hzero]
          constructor
          · intro _; exact Or.inl rfl
          · intro _; rfl
        · have hmod_eq : ((wv + 2 ^ r1) / 2 ^ r2) % 2 = (wv / 2 ^ r2) % 2 := by
            by_cases hlt : r2 < r1
            · exact nat_add_pow2_div_mod_lt wv r1 r2 hlt
            · rw [nat_add_pow2_div_gt wv r1 r2 (by omega) hzero]
          rw [hmod_eq]
          constructor
          · intro h; exact Or.inr h
          · intro h; rcases h with h1 | h2
            · exact False.elim (hrr h1)
            · exact h2
    · have hjne : j ≠ idx := by intro h; subst h; exact hsame_w rfl
      unfold sqlite_checked_fb_bit_set_p_typed
      simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
      rw [get_i64_in_bounds _ _ (by omega) (by rw [fb_bit_mark_len]; omega),
          get_i64_in_bounds _ _ (by omega) (by omega)]
      unfold sqlite_checked_fb_bit_mark_typed
      rw [set_bit_i64_ref_ne mt _ _ _ (by omega) (by omega)]
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with h1 | h2
        · exact False.elim (hjne h1)
        · exact h2
  have mark_fb_bits_loop_spec_all (mt : List Int) (words p rem : Int) (hrem : rem ≥ 0)
      (hmlen : 2058 ≤ aI64VecLenTyped mt) (hwords : 0 ≤ words ∧ words ≤ 2048)
      (hp0 : 0 ≤ p) (hp1 : p + rem ≤ 32 * words)
      (hwb : ∀ w : Int, 0 ≤ w → w < words →
        0 ≤ aI64VecRefTyped mt (10 + w) ∧ aI64VecRefTyped mt (10 + w) < (2 : Int) ^ 32) :
      (∀ w : Int, 0 ≤ w → w < words →
        0 ≤ aI64VecRefTyped (sqlite_checked_mark_fb_bits_loop_typed mt p rem hrem) (10 + w) ∧
        aI64VecRefTyped (sqlite_checked_mark_fb_bits_loop_typed mt p rem hrem) (10 + w) < (2 : Int) ^ 32) ∧
      (∀ j : Int, 0 ≤ j → j < 32 * words →
        (sqlite_checked_fb_bit_set_p_typed (sqlite_checked_mark_fb_bits_loop_typed mt p rem hrem) j 0 = true ↔
         (p ≤ j ∧ j < p + rem) ∨ sqlite_checked_fb_bit_set_p_typed mt j 0 = true)) := by
    fun_induction sqlite_checked_mark_fb_bits_loop_typed mt p rem hrem
    · refine ⟨hwb, ?_⟩
      intro j _ _
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with ⟨h1, h2⟩ | h
        · omega
        · exact h
    · rename_i mt1 p1 rem1 hrem1 hgt ih
      have hstep := fb_bit_mark_word_bounds mt1 words p1 hmlen hwords hp0 (by omega) hwb
      have hrec := ih (by rw [fb_bit_mark_len]; exact hmlen) (by omega) (by omega) hstep.1
      refine ⟨hrec.1, ?_⟩
      intro j hj0 hj1
      rw [hrec.2 j hj0 hj1, hstep.2 j hj0 hj1]
      constructor
      · intro h
        rcases h with ⟨h1, h2⟩ | rfl | h0
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr h0
      · intro h
        rcases h with ⟨h1, h2⟩ | h0
        · by_cases heq : j = p1
          · exact Or.inr (Or.inl heq)
          · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr h0)
  have mark_freeblocks_bitmap_equiv (buf mt : List Int)
      (pos usable ccs fb rem words : Int) (hrem : rem ≥ 0)
      (hmlen : 2058 ≤ aI64VecLenTyped mt) (hwords : 0 ≤ words ∧ words ≤ 2048)
      (hccs0 : 0 ≤ ccs) (hu_le : usable ≤ 32 * words)
      (hwb : ∀ w : Int, 0 ≤ w → w < words →
        0 ≤ aI64VecRefTyped mt (10 + w) ∧ aI64VecRefTyped mt (10 + w) < (2 : Int) ^ 32) :
      fbChainValid buf pos usable ccs fb rem.toNat →
      ∀ j : Int, 0 ≤ j → j < usable →
        (sqlite_checked_fb_bit_set_p_typed
           (sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem mt hrem) j 0 = true ↔
         inFbChain buf pos fb j rem.toNat ∨ sqlite_checked_fb_bit_set_p_typed mt j 0 = true) := by
    fun_induction sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs fb rem mt hrem with
    | case1 fb1 rem1 mt1 hrem1 hle =>
      intro hval; have : rem1.toNat = 0 := by omega
      rw [this] at hval; exact False.elim hval
    | case2 fb1 rem1 mt1 hrem1 hgt hbad =>
      intro hval
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc] at hval; unfold fbChainValid at hval
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
    | case3 fb1 rem1 mt1 hrem1 hgt hfb_ok pb1 sz1 hbad_sz =>
      intro hval
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc] at hval; unfold fbChainValid at hval
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_sz; omega
    | case4 fb1 rem1 mt1 hrem1 hgt hfb_ok pb0 pb1 nxt1 sz1 hsz_ok hnxt0 =>
      intro _ j hj0 hj1
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc]; unfold inFbChain
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfb_ok hsz_ok
      have hbits := mark_fb_bits_loop_spec_all mt1 words fb1
        (sqlite_checked_get_be16_typed buf (pos + (fb1 + 2))) (by omega) hmlen hwords
        (by omega) (by omega) hwb
      have hbit_put0 : sqlite_checked_fb_bit_set_p_typed
          (sqlite_checked_put_i64_typed
             (sqlite_checked_mark_fb_bits_loop_typed mt1 fb1
                (sqlite_checked_get_be16_typed buf (pos + (fb1 + 2))) (by omega)) 0 0) j 0 =
          sqlite_checked_fb_bit_set_p_typed
            (sqlite_checked_mark_fb_bits_loop_typed mt1 fb1
               (sqlite_checked_get_be16_typed buf (pos + (fb1 + 2))) (by omega)) j 0 := by
        have hdiv_j : 0 ≤ Int.fdiv j 32 ∧ Int.fdiv j 32 < words := by
          rw [Int.fdiv_eq_ediv]; omega
        unfold sqlite_checked_fb_bit_set_p_typed
        simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
        rw [get_i64_in_bounds _ _ (by omega) (by rw [put_i64_len, mark_fb_bits_loop_len]; omega),
            get_i64_in_bounds _ _ (by omega) (by rw [mark_fb_bits_loop_len]; omega),
            put_i64_ref_ne _ 0 _ 0 (by omega) (by omega)]
      rw [hbit_put0, hbits.2 j hj0 (by omega)]
      dsimp only [nxt1, pb0] at hnxt0
      simp only [hnxt0, ne_eq, not_true_eq_false, false_and, or_false]
    | case5 fb1 rem1 mt1 hrem1 hgt hfb_ok pb0 pb1 nxt1 sz1 hsz_ok hnxt_nz hbad_nxt =>
      intro hval
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc] at hval; unfold fbChainValid at hval
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_nxt
      rcases hval.2.2.2.2 with h0 | ⟨h1, h2, _⟩
      · exact False.elim (hnxt_nz h0)
      · omega
    | case6 fb1 rem1 mt1 hrem1 hgt hfb_ok pb0 pb1 nxt1 sz1 hsz_ok hnxt_nz hnxt_ok ih =>
      intro hval j hj0 hj1
      have hsucc : rem1.toNat = (rem1 - 1).toNat + 1 := by omega
      rw [hsucc] at hval ⊢; unfold fbChainValid at hval; unfold inFbChain
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfb_ok hsz_ok hnxt_ok
      have htail : fbChainValid buf pos usable ccs (sqlite_checked_get_be16_typed buf (pos + fb1)) (rem1 - 1).toNat := by
        rcases hval.2.2.2.2 with h0 | ⟨_, _, ht⟩
        · exact False.elim (hnxt_nz h0)
        · exact ht
      have hbits := mark_fb_bits_loop_spec_all mt1 words fb1
        (sqlite_checked_get_be16_typed buf (pos + (fb1 + 2))) (by omega) hmlen hwords
        (by omega) (by omega) hwb
      have hrec := ih (by rw [mark_fb_bits_loop_len]; exact hmlen) hbits.1 htail j hj0 hj1
      rw [hrec, hbits.2 j hj0 (by omega)]
      dsimp only [nxt1, pb0] at hnxt_nz ⊢
      simp only [hnxt_nz, ne_eq, not_false_eq_true, true_and]
      constructor
      · intro h; rcases h with h1 | h2 | h3
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl h2)
        · exact Or.inr h3
      · intro h; rcases h with (h1 | h2) | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)
  dsimp only
  let words := Int.fdiv (usable + 31) 32
  have hwords : 0 ≤ words ∧ words ≤ 2048 := by
    simp only [words, Int.fdiv_eq_ediv]; omega
  have hu_le : usable ≤ 32 * words := by
    simp only [words, Int.fdiv_eq_ediv]; omega
  have hm0_len : aI64VecLenTyped (sqlite_checked_clear_bitmap_loop_typed mt 0 words (by omega)) =
      aI64VecLenTyped mt := clear_bitmap_loop_len mt 0 words (by omega)
  have hm0_zero : ∀ w : Int, 0 ≤ w → w < words →
      aI64VecRefTyped (sqlite_checked_clear_bitmap_loop_typed mt 0 words (by omega)) (10 + w) = 0 := by
    intro w hw0 hw1
    exact clear_bitmap_loop_ref_in mt 0 words (by omega) w (by omega) hw0 (by omega) (by omega)
  have hm0_wb : ∀ w : Int, 0 ≤ w → w < words →
      0 ≤ aI64VecRefTyped (sqlite_checked_clear_bitmap_loop_typed mt 0 words (by omega)) (10 + w) ∧
      aI64VecRefTyped (sqlite_checked_clear_bitmap_loop_typed mt 0 words (by omega)) (10 + w) < (2 : Int) ^ 32 := by
    intro w hw0 hw1
    rw [hm0_zero w hw0 hw1]; decide
  have hm0_bits_false : ∀ j : Int, 0 ≤ j → j < usable →
      sqlite_checked_fb_bit_set_p_typed (sqlite_checked_clear_bitmap_loop_typed mt 0 words (by omega)) j 0 = false := by
    intro j hj0 hj1
    have hdiv_j : 0 ≤ Int.fdiv j 32 ∧ Int.fdiv j 32 < words := by
      rw [Int.fdiv_eq_ediv]; omega
    have hmod_j : 0 ≤ Int.fmod j 32 ∧ Int.fmod j 32 < 32 := by
      rw [Int.fmod_eq_emod]; omega
    have hmask_j := bit_mask32_eq _ hmod_j.1 hmod_j.2
    have hmp_j := pow2_pos_int (Int.fmod j 32).toNat
    unfold sqlite_checked_fb_bit_set_p_typed
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ _ (by omega) (by rw [hm0_len]; omega),
        hm0_zero _ hdiv_j.1 hdiv_j.2, hmask_j]
    have hz : Int.fmod (Int.fdiv 0 ((2 : Int) ^ (Int.fmod j 32).toNat)) 2 = 0 := by
      have hp : (2 : Int) ^ (Int.fmod j 32).toNat = Int.ofNat (2 ^ (Int.fmod j 32).toNat) := by simp
      rw [show (0 : Int) = Int.ofNat 0 from rfl, hp,
          int_fdiv_fmod_nat 0 (2 ^ (Int.fmod j 32).toNat) (Nat.pow_pos (by omega))]
      simp
    simp only [show ¬ ((2 : Int) ^ (Int.fmod j 32).toNat ≤ 0) by omega, ↓reduceDIte, hz]
    decide
  refine ⟨?_, ?_⟩
  · exact (sqlite_mark_freeblocks_chain_sound_universal buf _ pos usable ccs fb rem hrem
      (by rw [hm0_len]; omega)).2.1.mpr hval
  · intro j hj0 hj1
    have heq := mark_freeblocks_bitmap_equiv buf
      (sqlite_checked_clear_bitmap_loop_typed mt 0 words (by omega))
      pos usable ccs fb rem words hrem (by rw [hm0_len]; exact hmlen) hwords hccs0 hu_le hm0_wb hval j hj0 hj1
    rw [heq, hm0_bits_false j hj0 hj1]
    simp

/-- 18. Universal exact characterization of `validate-page1-cells`:
    writes `-9` on bad args/undersized `mt` (`< 2058`), empty Page-1 with non-zero `first_fb`,
    invalid freeblock chain (`¬ fbChainValid`), or OOB cell pointer (`< ccs ∨ > usable - 4`);
    writes `-10` on any cell pointer hitting an interval in `inFbChain`; and writes `0` when
    the freeblock chain is valid (or absent), all cell pointers lie in `[ccs, usable - 4]`,
    and no cell pointer hits `inFbChain`. -/
theorem sqlite_validate_page1_cells_errors_and_ok_universal (buf mt : List Int)
    (pos ptr_base usable ccs first_fb cells fb_fuel : Int) :
    ((fb_fuel < 0 ∨ cells < 0 ∨ usable < 480 ∨ usable > 65536 ∨ aI64VecLenTyped mt < 2058) →
      10 ≤ aI64VecLenTyped mt →
      sqlite_checked_get_i64_typed
        (sqlite_checked_validate_page1_cells_typed buf pos ptr_base usable ccs first_fb cells fb_fuel mt) 0 = -9) ∧
    (∀ (hf : 0 ≤ fb_fuel) (hc : 0 ≤ cells) (hu1 : 480 ≤ usable) (hu2 : usable ≤ 65536)
       (hm : 2058 ≤ aI64VecLenTyped mt) (hccs0 : 0 ≤ ccs),
      let res := sqlite_checked_validate_page1_cells_typed buf pos ptr_base usable ccs first_fb cells fb_fuel mt
      aI64VecLenTyped res = aI64VecLenTyped mt ∧
      ((cells = 0 ∧ first_fb ≠ 0) → sqlite_checked_get_i64_typed res 0 = -9) ∧
      (first_fb = 0 →
        (sqlite_checked_get_i64_typed res 0 = 0 ↔
          ∀ k : Int, 0 ≤ k → k < cells →
            let c := sqlite_checked_get_be16_typed buf (ptr_base + 2 * k)
            ccs ≤ c ∧ c ≤ usable - 4)) ∧
      (first_fb ≠ 0 → cells > 0 →
        (¬ fbChainValid buf pos usable ccs first_fb fb_fuel.toNat →
          sqlite_checked_get_i64_typed res 0 = -9) ∧
        (fbChainValid buf pos usable ccs first_fb fb_fuel.toNat →
          (sqlite_checked_get_i64_typed res 0 = 0 ↔
            ∀ k : Int, 0 ≤ k → k < cells →
              let c := sqlite_checked_get_be16_typed buf (ptr_base + 2 * k)
              ccs ≤ c ∧ c ≤ usable - 4 ∧ ¬ inFbChain buf pos first_fb c fb_fuel.toNat) ∧
          (∀ k : Int, 0 ≤ k → k < cells →
            (∀ j : Int, 0 ≤ j → j < k →
              let cj := sqlite_checked_get_be16_typed buf (ptr_base + 2 * j)
              ccs ≤ cj ∧ cj ≤ usable - 4 ∧ ¬ inFbChain buf pos first_fb cj fb_fuel.toNat) →
            let ck := sqlite_checked_get_be16_typed buf (ptr_base + 2 * k)
            ccs ≤ ck → ck ≤ usable - 4 → inFbChain buf pos first_fb ck fb_fuel.toNat →
            sqlite_checked_get_i64_typed res 0 = -10)))) := by
  refine ⟨?_, ?_⟩
  · intro hbad hm10
    unfold sqlite_checked_validate_page1_cells_typed
    have hcond : (((((decide (fb_fuel < 0) || decide (cells < 0)) || decide (usable < 480)) ||
                    decide (usable > 65536)) || decide (aI64VecLenTyped mt < 2058))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hbad with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [hcond, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len]; omega),
        put_i64_ref_same mt 0 (-9) (by omega) (by omega)]
  · intro hf hc hu1 hu2 hm hccs0
    have hcond_f : (((((decide (fb_fuel < 0) || decide (cells < 0)) || decide (usable < 480)) ||
                      decide (usable > 65536)) || decide (aI64VecLenTyped mt < 2058))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hlen : aI64VecLenTyped
        (sqlite_checked_validate_page1_cells_typed buf pos ptr_base usable ccs first_fb cells fb_fuel mt) =
        aI64VecLenTyped mt := by
      unfold sqlite_checked_validate_page1_cells_typed
      simp only [hcond_f, Bool.false_eq_true, ↓reduceDIte]
      split
      · exact put_i64_len _ _ _
      · split
        · exact put_i64_len _ _ _
        · split
          · rw [mark_freeblocks_loop_len, clear_bitmap_loop_len]
          · rw [put_i64_len, mark_freeblocks_loop_len, clear_bitmap_loop_len]
    refine ⟨hlen, ?_, ?_, ?_⟩
    · rintro ⟨hc0, hfnz⟩
      unfold sqlite_checked_validate_page1_cells_typed
      simp only [hcond_f, Bool.false_eq_true, ↓reduceDIte]
      simp only [hc0, decide_true, Bool.true_and, decide_eq_false hfnz, Bool.not_false, ↓reduceDIte]
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len]; omega),
          put_i64_ref_same mt 0 (-9) (by omega) (by omega)]
    · intro hfb0
      unfold sqlite_checked_validate_page1_cells_typed
      simp only [hcond_f, hfb0, decide_true, Bool.not_true, Bool.and_false,
                 Bool.false_eq_true, ↓reduceDIte]
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len]; omega),
          put_i64_ref_same mt 0 _ (by omega) (by omega)]
      have hcc := (sqlite_check_cells_loop_iff_universal buf mt ptr_base ccs usable false 0 cells hc).1
      rw [hcc]
      constructor
      · intro hall k hk0 hklt
        have h := hall k hk0 hklt
        dsimp only at h ⊢; rw [Int.zero_add] at h; exact ⟨h.1, h.2.1⟩
      · intro hall k hk0 hklt
        have h := hall k hk0 hklt
        dsimp only at h ⊢; rw [Int.zero_add]; exact ⟨h.1, h.2, Or.inl rfl⟩
    · intro hfnz hcpos
      have hempty_f : (decide (cells = 0) && !decide (first_fb = 0)) = false := by
        simp only [show ¬ (cells = 0) by omega, decide_false, Bool.false_and]
      let m0 := sqlite_checked_clear_bitmap_loop_typed mt 0 (Int.fdiv (usable + 31) 32)
                  (by rw [Int.fdiv_eq_ediv]; omega)
      let m1 := sqlite_checked_mark_freeblocks_loop_typed buf pos usable ccs first_fb fb_fuel m0 hf
      have hm0_len : aI64VecLenTyped m0 = aI64VecLenTyped mt :=
        clear_bitmap_loop_len mt 0 _ (by rw [Int.fdiv_eq_ediv]; omega)
      have hm1_len : aI64VecLenTyped m1 = aI64VecLenTyped mt := by
        rw [mark_freeblocks_loop_len, hm0_len]
      refine ⟨?_, ?_⟩
      · intro hnotval
        have hm1_err : sqlite_checked_get_i64_typed m1 0 = -9 :=
          (sqlite_mark_freeblocks_chain_sound_universal buf m0 pos usable ccs first_fb fb_fuel hf
            (by rw [hm0_len]; omega)).2.2 hnotval
        unfold sqlite_checked_validate_page1_cells_typed
        simp only [hcond_f, hempty_f, Bool.false_eq_true, ↓reduceDIte]
        simp only [hfnz, ↓reduceDIte]
        change sqlite_checked_get_i64_typed (if _h : sqlite_checked_get_i64_typed m1 0 < 0 then m1 else _) 0 = -9
        simp only [hm1_err, show (-9 : Int) < 0 by omega, ↓reduceDIte]
      · intro hval
        have heq := sqlite_bitmap_freeblock_equiv_universal buf mt pos usable ccs first_fb fb_fuel hf
          hm hu1 hu2 hccs0 hval
        have hm1_ok : sqlite_checked_get_i64_typed m1 0 = 0 := heq.1
        have hstep : sqlite_checked_validate_page1_cells_typed buf pos ptr_base usable ccs first_fb
            cells fb_fuel mt =
            sqlite_checked_put_i64_typed m1 0
              (sqlite_checked_check_cells_loop_typed buf m1 ptr_base ccs usable true 0 cells hc) := by
          unfold sqlite_checked_validate_page1_cells_typed
          simp only [hcond_f, hempty_f, Bool.false_eq_true, ↓reduceDIte]
          simp only [hfnz, ↓reduceDIte]
          change (if _h : sqlite_checked_get_i64_typed m1 0 < 0 then m1 else _) = _
          simp only [hm1_ok, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
          rfl
        have hget_res : sqlite_checked_get_i64_typed
            (sqlite_checked_validate_page1_cells_typed buf pos ptr_base usable ccs first_fb cells fb_fuel mt) 0 =
            sqlite_checked_check_cells_loop_typed buf m1 ptr_base ccs usable true 0 cells hc := by
          rw [hstep, get_i64_in_bounds _ 0 (by omega) (by rw [put_i64_len, hm1_len]; omega),
              put_i64_ref_same m1 0 _ (by omega) (by rw [hm1_len]; omega)]
        rw [hget_res]
        have hcc := sqlite_check_cells_loop_iff_universal buf m1 ptr_base ccs usable true 0 cells hc
        refine ⟨?_, ?_⟩
        · rw [hcc.1]
          constructor
          · intro hall k hk0 hklt
            have h := hall k hk0 hklt
            dsimp only at h ⊢; rw [Int.zero_add] at h
            refine ⟨h.1, h.2.1, ?_⟩
            intro hin
            have hb : sqlite_checked_fb_bit_set_p_typed m1
                (sqlite_checked_get_be16_typed buf (ptr_base + 2 * k)) 0 = true :=
              (heq.2 _ (by omega) (by omega)).mpr hin
            rcases h.2.2 with hf' | hb'
            · cases hf'
            · rw [hb] at hb'; cases hb'
          · intro hall k hk0 hklt
            have h := hall k hk0 hklt
            dsimp only at h ⊢; rw [Int.zero_add]
            refine ⟨h.1, h.2.1, Or.inr ?_⟩
            cases hb : sqlite_checked_fb_bit_set_p_typed m1
                (sqlite_checked_get_be16_typed buf (ptr_base + 2 * k)) 0
            · rfl
            · exfalso; exact h.2.2 ((heq.2 _ (by omega) (by omega)).mp hb)
        · dsimp only
          intro k hk0 hklt hprev hck1 hck2 hin
          have hprev' : ∀ j : Int, 0 ≤ j → j < k →
              let cj := sqlite_checked_get_be16_typed buf (ptr_base + 2 * (0 + j))
              ccs ≤ cj ∧ cj ≤ usable - 4 ∧
              (true = false ∨ sqlite_checked_fb_bit_set_p_typed m1 cj 0 = false) := by
            intro j hj0 hjlt
            have h := hprev j hj0 hjlt
            dsimp only at h ⊢; rw [Int.zero_add]
            refine ⟨h.1, h.2.1, Or.inr ?_⟩
            cases hb : sqlite_checked_fb_bit_set_p_typed m1
                (sqlite_checked_get_be16_typed buf (ptr_base + 2 * j)) 0
            · rfl
            · exfalso; exact h.2.2 ((heq.2 _ (by omega) (by omega)).mp hb)
          have hrec := (hcc.2.2 k hk0 hklt hprev').2
          rw [Int.zero_add] at hrec
          exact hrec hck1 hck2 rfl ((heq.2 _ (by omega) (by omega)).mpr hin)

/-- 19. Universal Page-1 acceptance writing all 10 metadata slots cleanly
    `[pos + pages * page_size, page_size, usable, pages, enc, schema_fmt, ptype, cells, ccs, fl_cnt]`,
    plus `MAX_FIXNUM` overflow-safety bound for `pos + pages * page_size`. -/
theorem sqlite_validate_page1_accept_and_fixnum_cap_universal (buf mt : List Int)
    (pos page_size usable pages enc schema_fmt fl_cnt max_cells : Int)
    (hm : 2058 ≤ aI64VecLenTyped mt)
    (hpt : sqlite_checked_get_u8_typed buf (pos + 100) = 13 ∨
           sqlite_checked_get_u8_typed buf (pos + 100) = 5)
    (hrm : sqlite_checked_get_u8_typed buf (pos + 100) = 5 →
           2 ≤ sqlite_checked_get_be32_typed buf (pos + 108) ∧
           sqlite_checked_get_be32_typed buf (pos + 108) ≤ pages)
    (hu : 480 ≤ usable)
    (hc0 : 0 ≤ sqlite_checked_get_be16_typed buf (pos + 103))
    (hcm : sqlite_checked_get_be16_typed buf (pos + 103) ≤ max_cells)
    (hpe : 100 + (if sqlite_checked_get_u8_typed buf (pos + 100) = 13 then 8 else 12) +
           2 * sqlite_checked_get_be16_typed buf (pos + 103) ≤ usable)
    (hccs1 : 100 + (if sqlite_checked_get_u8_typed buf (pos + 100) = 13 then 8 else 12) +
             2 * sqlite_checked_get_be16_typed buf (pos + 103) ≤
             (if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
              else sqlite_checked_get_be16_typed buf (pos + 105)))
    (hccs2 : (if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
              else sqlite_checked_get_be16_typed buf (pos + 105)) ≤ usable)
    (hfr : sqlite_checked_get_u8_typed buf (pos + 107) ≤ 60)
    (hfb : sqlite_checked_get_be16_typed buf (pos + 101) = 0 ∨
           ((if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
             else sqlite_checked_get_be16_typed buf (pos + 105)) ≤
            sqlite_checked_get_be16_typed buf (pos + 101) ∧
            sqlite_checked_get_be16_typed buf (pos + 101) ≤ usable - 4))
    (hrc : sqlite_checked_get_i64_typed
             (sqlite_checked_validate_page1_cells_typed buf pos
               (pos + (100 + (if sqlite_checked_get_u8_typed buf (pos + 100) = 13 then 8 else 12)))
               usable
               (if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
                else sqlite_checked_get_be16_typed buf (pos + 105))
               (sqlite_checked_get_be16_typed buf (pos + 101))
               (sqlite_checked_get_be16_typed buf (pos + 103))
               (Int.fdiv usable 4) mt) 0 = 0)
    (hm1_len : 10 ≤ aI64VecLenTyped
             (sqlite_checked_validate_page1_cells_typed buf pos
               (pos + (100 + (if sqlite_checked_get_u8_typed buf (pos + 100) = 13 then 8 else 12)))
               usable
               (if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
                else sqlite_checked_get_be16_typed buf (pos + 105))
               (sqlite_checked_get_be16_typed buf (pos + 101))
               (sqlite_checked_get_be16_typed buf (pos + 103))
               (Int.fdiv usable 4) mt)) :
    let ptype := sqlite_checked_get_u8_typed buf (pos + 100)
    let cells := sqlite_checked_get_be16_typed buf (pos + 103)
    let ccs := if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
               else sqlite_checked_get_be16_typed buf (pos + 105)
    let m1 := sqlite_checked_validate_page1_cells_typed buf pos
                (pos + (100 + (if ptype = 13 then 8 else 12))) usable ccs
                (sqlite_checked_get_be16_typed buf (pos + 101)) cells (Int.fdiv usable 4) mt
    let res := sqlite_checked_validate_page1_typed buf pos page_size usable pages enc
                 schema_fmt fl_cnt max_cells mt
    res = sqlite_checked_meta_write_typed m1 (pos + pages * page_size) page_size usable pages
            enc schema_fmt ptype cells ccs fl_cnt ∧
    sqlite_checked_sqlite_meta_rc_typed res = pos + pages * page_size ∧
    aI64VecRefTyped res 1 = page_size ∧
    aI64VecRefTyped res 2 = usable ∧
    aI64VecRefTyped res 3 = pages ∧
    aI64VecRefTyped res 4 = enc ∧
    aI64VecRefTyped res 5 = schema_fmt ∧
    aI64VecRefTyped res 6 = ptype ∧
    aI64VecRefTyped res 7 = cells ∧
    aI64VecRefTyped res 8 = ccs ∧
    aI64VecRefTyped res 9 = fl_cnt ∧
    (0 ≤ pos → pos ≤ 1073741823 * 65536 → 1 ≤ pages → pages ≤ 1073741823 →
      512 ≤ page_size → page_size ≤ 65536 →
      0 ≤ pos + pages * page_size ∧ pos + pages * page_size < aFxHalf) := by
  let m1 := sqlite_checked_validate_page1_cells_typed buf pos
              (pos + (100 + (if sqlite_checked_get_u8_typed buf (pos + 100) = 13 then 8 else 12)))
              usable
              (if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
               else sqlite_checked_get_be16_typed buf (pos + 105))
              (sqlite_checked_get_be16_typed buf (pos + 101))
              (sqlite_checked_get_be16_typed buf (pos + 103))
              (Int.fdiv usable 4) mt
  have hres : sqlite_checked_validate_page1_typed buf pos page_size usable pages enc
      schema_fmt fl_cnt max_cells mt =
      sqlite_checked_meta_write_typed m1 (pos + pages * page_size) page_size usable pages
        enc schema_fmt (sqlite_checked_get_u8_typed buf (pos + 100))
        (sqlite_checked_get_be16_typed buf (pos + 103))
        (if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
         else sqlite_checked_get_be16_typed buf (pos + 105))
        fl_cnt := by
    unfold sqlite_checked_validate_page1_typed
    dsimp only
    simp only [dite_eq_ite]
    have hc1 : (!decide (sqlite_checked_get_u8_typed buf (pos + 100) = 13) &&
                !decide (sqlite_checked_get_u8_typed buf (pos + 100) = 5)) = false := by
      rcases hpt with h | h <;> simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
    have hc2 : (decide (sqlite_checked_get_u8_typed buf (pos + 100) = 5) &&
                (decide ((if sqlite_checked_get_u8_typed buf (pos + 100) = 5 then
                           sqlite_checked_get_be32_typed buf (pos + 108) else 2) < 2) ||
                 decide ((if sqlite_checked_get_u8_typed buf (pos + 100) = 5 then
                           sqlite_checked_get_be32_typed buf (pos + 108) else 2) > pages))) = false := by
      by_cases hp5 : sqlite_checked_get_u8_typed buf (pos + 100) = 5
      · have ⟨hr1, hr2⟩ := hrm hp5
        simp only [hp5, decide_true, Bool.true_and, ↓reduceIte, Bool.or_eq_false_iff,
                   decide_eq_false_iff_not]; omega
      · simp only [decide_eq_false hp5, Bool.false_and]
    have hc3 : (((decide (usable < 480) || decide (sqlite_checked_get_be16_typed buf (pos + 103) < 0)) ||
                 decide (sqlite_checked_get_be16_typed buf (pos + 103) > max_cells)) ||
                decide (100 + (if sqlite_checked_get_u8_typed buf (pos + 100) = 13 then 8 else 12) +
                        2 * sqlite_checked_get_be16_typed buf (pos + 103) > usable)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hc4 : ((decide ((if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
                          else sqlite_checked_get_be16_typed buf (pos + 105)) <
                         100 + (if sqlite_checked_get_u8_typed buf (pos + 100) = 13 then 8 else 12) +
                         2 * sqlite_checked_get_be16_typed buf (pos + 103)) ||
                 decide ((if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
                          else sqlite_checked_get_be16_typed buf (pos + 105)) > usable)) ||
                decide (sqlite_checked_get_u8_typed buf (pos + 107) > 60)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hc5 : (!decide (sqlite_checked_get_be16_typed buf (pos + 101) = 0) &&
                (decide (sqlite_checked_get_be16_typed buf (pos + 101) <
                         (if sqlite_checked_get_be16_typed buf (pos + 105) = 0 then 65536
                          else sqlite_checked_get_be16_typed buf (pos + 105))) ||
                 decide (sqlite_checked_get_be16_typed buf (pos + 101) > usable - 4))) = false := by
      rcases hfb with hf0 | ⟨h1, h2⟩
      · simp only [hf0, decide_true, Bool.not_true, Bool.false_and]
      · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        right; omega
    simp only [hc1, hc2, hc3, hc4, hc5, Bool.false_eq_true, ↓reduceIte]
    change (if sqlite_checked_get_i64_typed m1 0 < 0 then _ else _) = _
    rw [show sqlite_checked_get_i64_typed m1 0 = 0 from hrc]
    simp only [show ¬ ((0 : Int) < 0) by omega, ↓reduceIte]
    congr 1
  refine ⟨hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres]; exact meta_write_rc m1 hm1_len _ _ _ _ _ _ _ _ _ _
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 1 (by omega) (by omega)]; rfl
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 2 (by omega) (by omega)]; rfl
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 3 (by omega) (by omega)]; rfl
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 4 (by omega) (by omega)]; rfl
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 5 (by omega) (by omega)]; rfl
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 6 (by omega) (by omega)]; rfl
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 7 (by omega) (by omega)]; rfl
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 8 (by omega) (by omega)]; rfl
  · rw [hres, meta_write_ref m1 hm1_len _ _ _ _ _ _ _ _ _ _ 9 (by omega) (by omega)]; rfl
  · intro hp0 hpmax hpg1 hpg2 hps1 hps2
    have hmul_lo : 0 ≤ pages * page_size := Int.mul_nonneg (by omega) (by omega)
    have hmul_hi : pages * page_size ≤ 1073741823 * 65536 := by
      have h1 : pages * page_size ≤ pages * 65536 :=
        Int.mul_le_mul_of_nonneg_left hps2 (by omega)
      have h2 : pages * 65536 ≤ 1073741823 * 65536 :=
        Int.mul_le_mul_of_nonneg_right hpg2 (by omega)
      omega
    unfold aFxHalf
    omega

/-- 20. Universal encoder sizing, capacity pre-check (`page_size`, `-1`, `-12`), and
    `dst`-untouched guarantee on any `-1` or `-12` error. -/
theorem sqlite_encode_empty_size_and_check_universal (page_size dst_len wp : Int) (dst : List Int) :
    (sqlite_checked_valid_page_size_p_typed page_size = true →
      sqlite_checked_sqlite_encode_empty_size_typed page_size = page_size) ∧
    (sqlite_checked_valid_page_size_p_typed page_size = false →
      sqlite_checked_sqlite_encode_empty_size_typed page_size = -1) ∧
    ((sqlite_checked_valid_page_size_p_typed page_size = false ∨ dst_len < 0 ∨ wp < 0 ∨ wp > dst_len) →
      sqlite_checked_sqlite_encode_empty_check_typed page_size dst_len wp = -1) ∧
    (sqlite_checked_valid_page_size_p_typed page_size = true →
      0 ≤ dst_len → 0 ≤ wp → wp ≤ dst_len → dst_len - wp < page_size →
      sqlite_checked_sqlite_encode_empty_check_typed page_size dst_len wp = -12) ∧
    (sqlite_checked_valid_page_size_p_typed page_size = true →
      0 ≤ dst_len → 0 ≤ wp → wp ≤ dst_len → page_size ≤ dst_len - wp →
      sqlite_checked_sqlite_encode_empty_check_typed page_size dst_len wp = page_size) ∧
    (sqlite_checked_sqlite_encode_empty_check_typed page_size (aU8VecLenTyped dst) wp < 0 →
      sqlite_checked_sqlite_encode_empty_into_typed page_size dst wp = dst) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv
    unfold sqlite_checked_sqlite_encode_empty_size_typed
    simp only [hv, ↓reduceDIte]
  · intro hnv
    unfold sqlite_checked_sqlite_encode_empty_size_typed
    simp only [hnv, Bool.false_eq_true, ↓reduceDIte]
  · intro hbad
    unfold sqlite_checked_sqlite_encode_empty_check_typed
    have hcond : (((!(sqlite_checked_valid_page_size_p_typed page_size) || decide (dst_len < 0)) ||
                   decide (wp < 0)) || decide (wp > dst_len)) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rcases hbad with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [hcond, ↓reduceDIte]
  · intro hv hd0 hw0 hwd hsm
    unfold sqlite_checked_sqlite_encode_empty_check_typed
    simp only [hv, Bool.not_true, Bool.false_or, show ¬ (dst_len < 0) by omega,
               show ¬ (wp < 0) by omega, show ¬ (wp > dst_len) by omega,
               decide_false, Bool.false_eq_true, hsm, ↓reduceDIte]
  · intro hv hd0 hw0 hwd hbig
    unfold sqlite_checked_sqlite_encode_empty_check_typed
    simp only [hv, Bool.not_true, Bool.false_or, show ¬ (dst_len < 0) by omega,
               show ¬ (wp < 0) by omega, show ¬ (wp > dst_len) by omega,
               show ¬ (dst_len - wp < page_size) by omega,
               decide_false, Bool.false_eq_true, ↓reduceDIte]
  · intro hneg
    have hcond : (if _h : page_size < 0 then true
                  else decide (sqlite_checked_sqlite_encode_empty_check_typed page_size (aU8VecLenTyped dst) wp < 0)) = true := by
      by_cases hp : page_size < 0
      · simp only [hp, ↓reduceDIte]
      · simp only [hp, ↓reduceDIte, decide_eq_true_eq]; exact hneg
    unfold sqlite_checked_sqlite_encode_empty_into_typed
    simp only [hcond, ↓reduceDIte]

/-! ## Section 3: Private Encoder, Canary & Witness Helpers -/

private theorem zero_fill_loop_get_out (dst : List Int) (p rem : Int) (hrem : rem ≥ 0) (j : Int)
    (hout : j < p ∨ p + rem ≤ j) :
    sqlite_checked_get_u8_typed (sqlite_checked_zero_fill_loop_typed dst p rem hrem) j =
      sqlite_checked_get_u8_typed dst j := by
  fun_induction sqlite_checked_zero_fill_loop_typed dst p rem hrem
  · rfl
  · rename_i dst1 p1 rem1 hrem1 hle ih
    rw [ih (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem zero_fill_loop_get_in (dst : List Int) (p rem : Int) (hrem : rem ≥ 0) (j : Int)
    (hj0 : 0 ≤ j) (hjl : j < aU8VecLenTyped dst) (hjp : p ≤ j) (hjr : j < p + rem) :
    sqlite_checked_get_u8_typed (sqlite_checked_zero_fill_loop_typed dst p rem hrem) j = 0 := by
  fun_induction sqlite_checked_zero_fill_loop_typed dst p rem hrem
  · omega
  · rename_i dst1 p1 rem1 hrem1 hle ih
    by_cases heq : j = p1
    · subst heq
      rw [zero_fill_loop_get_out _ _ _ _ j (by omega)]
      exact get_u8_put_u8_same dst1 j 0 hj0 hjl (by omega) (by omega)
    · exact ih (by rw [put_u8_len]; exact hjl) (by omega) (by omega)

private theorem get_u8_put_be16_ne (xs : List Int) (wp v j : Int) (h0 : j ≠ wp) (h1 : j ≠ wp + 1) :
    sqlite_checked_get_u8_typed (sqlite_checked_put_be16_typed xs wp v) j =
      sqlite_checked_get_u8_typed xs j := by
  unfold sqlite_checked_put_be16_typed
  rw [get_u8_put_u8_ne _ _ _ _ h1, get_u8_put_u8_ne _ _ _ _ h0]

private theorem get_u8_put_be32_ne (xs : List Int) (wp v j : Int)
    (h0 : j ≠ wp) (h1 : j ≠ wp + 1) (h2 : j ≠ wp + 2) (h3 : j ≠ wp + 3) :
    sqlite_checked_get_u8_typed (sqlite_checked_put_be32_typed xs wp v) j =
      sqlite_checked_get_u8_typed xs j := by
  unfold sqlite_checked_put_be32_typed
  rw [get_u8_put_u8_ne _ _ _ _ h3, get_u8_put_u8_ne _ _ _ _ h2,
      get_u8_put_u8_ne _ _ _ _ h1, get_u8_put_u8_ne _ _ _ _ h0]

private theorem get_be16_put_u8_ne (xs : List Int) (i v p : Int) (h0 : p ≠ i) (h1 : p + 1 ≠ i) :
    sqlite_checked_get_be16_typed (sqlite_checked_put_u8_typed xs i v) p =
      sqlite_checked_get_be16_typed xs p := by
  unfold sqlite_checked_get_be16_typed
  rw [get_u8_put_u8_ne _ _ _ _ h0, get_u8_put_u8_ne _ _ _ _ h1]

private theorem get_be16_put_be16_ne (xs : List Int) (wp v p : Int) (hdisj : p + 2 ≤ wp ∨ wp + 2 ≤ p) :
    sqlite_checked_get_be16_typed (sqlite_checked_put_be16_typed xs wp v) p =
      sqlite_checked_get_be16_typed xs p := by
  unfold sqlite_checked_get_be16_typed
  rw [get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
      get_u8_put_be16_ne _ _ _ _ (by omega) (by omega)]

private theorem get_be16_put_be32_ne (xs : List Int) (wp v p : Int) (hdisj : p + 2 ≤ wp ∨ wp + 4 ≤ p) :
    sqlite_checked_get_be16_typed (sqlite_checked_put_be32_typed xs wp v) p =
      sqlite_checked_get_be16_typed xs p := by
  unfold sqlite_checked_get_be16_typed
  rw [get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]

private theorem get_be32_put_u8_ne (xs : List Int) (i v p : Int) (hdisj : i < p ∨ p + 4 ≤ i) :
    sqlite_checked_get_be32_typed (sqlite_checked_put_u8_typed xs i v) p =
      sqlite_checked_get_be32_typed xs p := by
  unfold sqlite_checked_get_be32_typed
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_be32_put_be16_ne (xs : List Int) (wp v p : Int) (hdisj : wp + 2 ≤ p ∨ p + 4 ≤ wp) :
    sqlite_checked_get_be32_typed (sqlite_checked_put_be16_typed xs wp v) p =
      sqlite_checked_get_be32_typed xs p := by
  unfold sqlite_checked_get_be32_typed
  rw [get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
      get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
      get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
      get_u8_put_be16_ne _ _ _ _ (by omega) (by omega)]

private theorem get_be32_put_be32_ne (xs : List Int) (wp v p : Int) (hdisj : wp + 4 ≤ p ∨ p + 4 ≤ wp) :
    sqlite_checked_get_be32_typed (sqlite_checked_put_be32_typed xs wp v) p =
      sqlite_checked_get_be32_typed xs p := by
  unfold sqlite_checked_get_be32_typed
  rw [get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]

private theorem get_be16_put_be16_same (xs : List Int) (wp v : Int)
    (hwp0 : 0 ≤ wp) (hwp1 : wp + 2 ≤ aU8VecLenTyped xs) (hv0 : 0 ≤ v) (hv1 : v < 65536) :
    sqlite_checked_get_be16_typed (sqlite_checked_put_be16_typed xs wp v) wp = v := by
  unfold sqlite_checked_get_be16_typed sqlite_checked_put_be16_typed
  have hb0 : 0 ≤ Int.fmod (Int.fdiv v 256) 256 ∧ Int.fmod (Int.fdiv v 256) 256 ≤ 255 := by
    simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega
  have hb1 : 0 ≤ Int.fmod v 256 ∧ Int.fmod v 256 ≤ 255 := by
    simp only [Int.fmod_eq_emod]; omega
  rw [get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by omega) hb0.1 hb0.2,
      get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len]; omega) hb1.1 hb1.2]
  simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega

private theorem get_be32_put_be32_same (xs : List Int) (wp v : Int)
    (hwp0 : 0 ≤ wp) (hwp1 : wp + 4 ≤ aU8VecLenTyped xs) (hv0 : 0 ≤ v) (hv1 : v < 4294967296) :
    sqlite_checked_get_be32_typed (sqlite_checked_put_be32_typed xs wp v) wp = v := by
  unfold sqlite_checked_get_be32_typed sqlite_checked_put_be32_typed
  have hb0 : 0 ≤ Int.fmod (Int.fdiv v 16777216) 256 ∧ Int.fmod (Int.fdiv v 16777216) 256 ≤ 255 := by
    simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega
  have hb1 : 0 ≤ Int.fmod (Int.fdiv v 65536) 256 ∧ Int.fmod (Int.fdiv v 65536) 256 ≤ 255 := by
    simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega
  have hb2 : 0 ≤ Int.fmod (Int.fdiv v 256) 256 ∧ Int.fmod (Int.fdiv v 256) 256 ≤ 255 := by
    simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega
  have hb3 : 0 ≤ Int.fmod v 256 ∧ Int.fmod v 256 ≤ 255 := by
    simp only [Int.fmod_eq_emod]; omega
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by omega) hb0.1 hb0.2,
      get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len]; omega) hb1.1 hb1.2,
      get_u8_put_u8_ne _ _ _ _ (by omega),
      get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len]; omega) hb2.1 hb2.2,
      get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len, put_u8_len]; omega) hb3.1 hb3.2]
  simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega

private theorem get_u8_write_magic_ne (xs : List Int) (wp j : Int) (hout : j < wp ∨ wp + 16 ≤ j) :
    sqlite_checked_get_u8_typed (sqlite_checked_write_magic_typed xs wp) j =
      sqlite_checked_get_u8_typed xs j := by
  unfold sqlite_checked_write_magic_typed
  dsimp only
  repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_write_magic_bytes (xs : List Int) (wp : Int)
    (hwp0 : 0 ≤ wp) (hwp1 : wp + 16 ≤ aU8VecLenTyped xs) :
    let m := sqlite_checked_write_magic_typed xs wp
    sqlite_checked_get_u8_typed m wp = 83 ∧
    sqlite_checked_get_u8_typed m (wp + 1) = 81 ∧
    sqlite_checked_get_u8_typed m (wp + 2) = 76 ∧
    sqlite_checked_get_u8_typed m (wp + 3) = 105 ∧
    sqlite_checked_get_u8_typed m (wp + 4) = 116 ∧
    sqlite_checked_get_u8_typed m (wp + 5) = 101 ∧
    sqlite_checked_get_u8_typed m (wp + 6) = 32 ∧
    sqlite_checked_get_u8_typed m (wp + 7) = 102 ∧
    sqlite_checked_get_u8_typed m (wp + 8) = 111 ∧
    sqlite_checked_get_u8_typed m (wp + 9) = 114 ∧
    sqlite_checked_get_u8_typed m (wp + 10) = 109 ∧
    sqlite_checked_get_u8_typed m (wp + 11) = 97 ∧
    sqlite_checked_get_u8_typed m (wp + 12) = 116 ∧
    sqlite_checked_get_u8_typed m (wp + 13) = 32 ∧
    sqlite_checked_get_u8_typed m (wp + 14) = 51 ∧
    sqlite_checked_get_u8_typed m (wp + 15) = 0 := by
  dsimp only
  unfold sqlite_checked_write_magic_typed
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    repeat (rw [get_u8_put_u8_ne _ _ _ _ (by omega)])
    rw [get_u8_put_u8_same _ _ _ (by omega) (by (try simp only [put_u8_len]); omega) (by omega) (by omega)]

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
    sqlite_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  unfold sqlite_checked_get_u8_typed sparseBuf aU8VecLenTyped aU8VecRefTyped aU8Wrap
  have hspec := Classical.choose_spec (sparseBuf_exists n f)
  rw [hspec.1]
  have hcond : ((decide (j ≥ 0)) && (decide (j < Int.ofNat n))) = true := by
    rw [Int.ofNat_eq_natCast]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond, ↓reduceDIte, show ¬ (j < 0) by omega, ↓reduceIte,
             hspec.2 j.toNat (by omega), Option.getD_some]
  omega

private theorem dirtyMeta_exists :
    ∃ xs : List Int, xs.length = 2058 := ⟨List.replicate 2058 99, List.length_replicate⟩

private noncomputable def dirtyMeta : List Int :=
  Classical.choose dirtyMeta_exists

private theorem dirtyMeta_len : aI64VecLenTyped dirtyMeta = 2058 := by
  unfold aI64VecLenTyped dirtyMeta
  rw [Classical.choose_spec dirtyMeta_exists]; rfl

/-! ## Section 4: Encoder Canary, Universal Round-Trip, Convenience & Witness Theorems (21..24) -/

/-- 21. Universal `sqlite-encode-empty-into` length preservation and canary preservation:
    for ANY valid power-of-two `page_size`, ANY `dst`, and ANY `wp` with `0 ≤ wp` and
    `wp + page_size ≤ len(dst)`, `sqlite-encode-empty-into` preserves `len(dst)` and leaves
    EVERY byte outside `[wp, wp + page_size)` completely untouched (including `0xAA` canaries). -/
theorem sqlite_encode_empty_canary_universal (page_size wp : Int) (dst : List Int)
    (hvps : sqlite_checked_valid_page_size_p_typed page_size = true)
    (hwp0 : 0 ≤ wp) (hcap : wp + page_size ≤ aU8VecLenTyped dst) :
    let out := sqlite_checked_sqlite_encode_empty_into_typed page_size dst wp
    aU8VecLenTyped out = aU8VecLenTyped dst ∧
    ∀ j : Int, (j < wp ∨ wp + page_size ≤ j) →
      sqlite_checked_get_u8_typed out j = sqlite_checked_get_u8_typed dst j := by
  have hps512 : 512 ≤ page_size := by
    rcases (sqlite_valid_page_size_and_div_universal 0 page_size).1.mp hvps with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hchk : sqlite_checked_sqlite_encode_empty_check_typed page_size (aU8VecLenTyped dst) wp = page_size :=
    (sqlite_encode_empty_size_and_check_universal page_size (aU8VecLenTyped dst) wp dst).2.2.2.2.1
      hvps (u8Len_nonneg dst) hwp0 (by omega) (by omega)
  have hout_eq : sqlite_checked_sqlite_encode_empty_into_typed page_size dst wp =
      (let d0 := sqlite_checked_zero_fill_loop_typed dst wp page_size (by omega)
       let d1 := sqlite_checked_write_magic_typed d0 wp
       let raw_ps := if _h : page_size = 65536 then 1 else page_size
       let raw_ccs := if _h : page_size = 65536 then 0 else page_size
       let d2 := sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed
                   (sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed
                     (sqlite_checked_put_be16_typed d1 (wp + 16) raw_ps)
                     (wp + 18) 1) (wp + 19) 1) (wp + 21) 64) (wp + 22) 32) (wp + 23) 32
       let d3 := sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed
                   (sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed
                     (sqlite_checked_put_be32_typed d2 (wp + 24) 1)
                     (wp + 28) 1) (wp + 44) 4) (wp + 56) 1) (wp + 92) 1) (wp + 96) 3045000
       sqlite_checked_put_be16_typed (sqlite_checked_put_u8_typed d3 (wp + 100) 13) (wp + 105) raw_ccs) := by
    unfold sqlite_checked_sqlite_encode_empty_into_typed
    simp only [show ¬ (page_size < 0) by omega, hchk, decide_eq_false (show ¬ (page_size < 0) by omega),
               decide_false, Bool.false_eq_true, ↓reduceDIte]
  dsimp only
  rw [hout_eq]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [put_be16_len, put_u8_len, put_be32_len, put_be32_len, put_be32_len, put_be32_len,
        put_be32_len, put_be32_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len,
        put_be16_len, write_magic_len, zero_fill_loop_len]
  · intro j hj
    rw [get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
        get_u8_write_magic_ne _ _ _ (by omega),
        zero_fill_loop_get_out _ _ _ _ j hj]

/-- 22. Universal canonical encoder round-trip: for ALL 8 valid power-of-two `page_size`
    values (`512..65536`, including `65536` encoded as `raw_ps = 1` and `raw_ccs = 0`),
    ANY `dst`, ANY `wp >= 0` with `wp + page_size ≤ len(dst)`, ANY `flags ∈ 0..15`,
    ANY `max_page_size ∈ [page_size, 65536]`, ANY `max_pages ∈ [1, 1073741823]`,
    ANY `max_cells ∈ [0, 32768]`, and ANY `mt` with `len(mt) >= 10`:
    `sqlite-validate-into` accepts `out[wp..wp+page_size)` with exact 10-slot metadata
    `[wp + page_size, page_size, page_size, 1, 1, 4, 13, 0, page_size, 0]`,
    `sqlite-validate = wp + page_size`, and `sqlite-valid? = true`. -/
theorem sqlite_encode_empty_roundtrip_universal (page_size wp flags max_page_size max_pages max_cells : Int)
    (dst mt : List Int)
    (hvps : sqlite_checked_valid_page_size_p_typed page_size = true)
    (hwp0 : 0 ≤ wp) (hcap : wp + page_size ≤ aU8VecLenTyped dst)
    (hf0 : 0 ≤ flags) (hf15 : flags ≤ 15)
    (hmps1 : page_size ≤ max_page_size) (hmps2 : max_page_size ≤ 65536)
    (hmpg1 : 1 ≤ max_pages) (hmpg2 : max_pages ≤ 1073741823)
    (hmc1 : 0 ≤ max_cells) (hmc2 : max_cells ≤ 32768)
    (hm : 2058 ≤ aI64VecLenTyped mt) :
    let out := sqlite_checked_sqlite_encode_empty_into_typed page_size dst wp
    let res := sqlite_checked_sqlite_validate_into_typed out wp (wp + page_size) flags
                 max_page_size max_pages max_cells mt
    sqlite_checked_sqlite_meta_rc_typed res = wp + page_size ∧
    aI64VecRefTyped res 1 = page_size ∧
    aI64VecRefTyped res 2 = page_size ∧
    aI64VecRefTyped res 3 = 1 ∧
    aI64VecRefTyped res 4 = 1 ∧
    aI64VecRefTyped res 5 = 4 ∧
    aI64VecRefTyped res 6 = 13 ∧
    aI64VecRefTyped res 7 = 0 ∧
    aI64VecRefTyped res 8 = page_size ∧
    aI64VecRefTyped res 9 = 0 ∧
    sqlite_checked_sqlite_validate_typed out wp (wp + page_size) flags
      max_page_size max_pages max_cells = wp + page_size ∧
    sqlite_checked_sqlite_valid_p_typed out wp (wp + page_size) flags
      max_page_size max_pages max_cells = true := by
  have hps_bounds : 512 ≤ page_size ∧ page_size ≤ 65536 := by
    rcases (sqlite_valid_page_size_and_div_universal 0 page_size).1.mp hvps with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hchk : sqlite_checked_sqlite_encode_empty_check_typed page_size (aU8VecLenTyped dst) wp = page_size :=
    (sqlite_encode_empty_size_and_check_universal page_size (aU8VecLenTyped dst) wp dst).2.2.2.2.1
      hvps (u8Len_nonneg dst) hwp0 (by omega) (by omega)
  let d0 := sqlite_checked_zero_fill_loop_typed dst wp page_size (by omega)
  let d1 := sqlite_checked_write_magic_typed d0 wp
  let raw_ps := if page_size = 65536 then 1 else page_size
  let raw_ccs := if page_size = 65536 then 0 else page_size
  let d2 := sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed
              (sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed
                (sqlite_checked_put_be16_typed d1 (wp + 16) raw_ps)
                (wp + 18) 1) (wp + 19) 1) (wp + 21) 64) (wp + 22) 32) (wp + 23) 32
  let d3 := sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed
              (sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed
                (sqlite_checked_put_be32_typed d2 (wp + 24) 1)
                (wp + 28) 1) (wp + 44) 4) (wp + 56) 1) (wp + 92) 1) (wp + 96) 3045000
  let out := sqlite_checked_put_be16_typed (sqlite_checked_put_u8_typed d3 (wp + 100) 13) (wp + 105) raw_ccs
  have hout_eq : sqlite_checked_sqlite_encode_empty_into_typed page_size dst wp = out := by
    unfold sqlite_checked_sqlite_encode_empty_into_typed
    simp only [show Not (page_size < 0) by omega, hchk, decide_eq_false (show Not (page_size < 0) by omega),
               decide_false, Bool.false_eq_true, ite_false, dite_false, dite_eq_ite, out, d3, d2, d1, d0, raw_ps, raw_ccs]
  have hlen_d0 : aU8VecLenTyped d0 = aU8VecLenTyped dst := zero_fill_loop_len dst wp page_size (by omega)
  have hlen_d1 : aU8VecLenTyped d1 = aU8VecLenTyped dst := by rw [write_magic_len, hlen_d0]
  have hlen_d2 : aU8VecLenTyped d2 = aU8VecLenTyped dst := by
    dsimp only [d2]; repeat rw [put_u8_len]
    rw [put_be16_len, hlen_d1]
  have hlen_d3 : aU8VecLenTyped d3 = aU8VecLenTyped dst := by
    dsimp only [d3]; repeat rw [put_be32_len]
    exact hlen_d2
  have hlen_out : aU8VecLenTyped out = aU8VecLenTyped dst := by
    dsimp only [out]; rw [put_be16_len, put_u8_len, hlen_d3]
  have h_out_to_d2 : ∀ j : Int,
      (j < wp + 24 ∨ (wp + 32 ≤ j ∧ j < wp + 44) ∨ (wp + 48 ≤ j ∧ j < wp + 56) ∨
       (wp + 60 ≤ j ∧ j < wp + 92) ∨ (wp + 101 ≤ j ∧ j < wp + 105) ∨ wp + 107 ≤ j) →
      sqlite_checked_get_u8_typed out j = sqlite_checked_get_u8_typed d2 j := by
    intro j hj
    dsimp only [out, d3]
    rw [get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        get_u8_put_be32_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  have hmagic : sqlite_checked_sqlite_has_magic_p_typed out wp (wp + page_size) = true := by
    rw [sqlite_has_magic_iff_universal]
    have hmb := get_u8_write_magic_bytes d0 wp hwp0 (by rw [hlen_d0]; omega)
    dsimp only at hmb
    have hpres : ∀ k : Int, 0 ≤ k → k < 16 →
        sqlite_checked_get_u8_typed out (wp + k) = sqlite_checked_get_u8_typed d1 (wp + k) := by
      intro k hk0 hk16
      rw [h_out_to_d2 (wp + k) (by omega)]
      dsimp only [d2]
      rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_be16_ne _ _ _ _ (by omega) (by omega)]
    have h0 := hpres 0 (by omega) (by omega); rw [Int.add_zero] at h0
    refine ⟨hwp0, by omega, by rw [hlen_out]; exact hcap, by omega,
            by rw [h0]; exact hmb.1,
            by rw [hpres 1 (by omega) (by omega)]; exact hmb.2.1,
            by rw [hpres 2 (by omega) (by omega)]; exact hmb.2.2.1,
            by rw [hpres 3 (by omega) (by omega)]; exact hmb.2.2.2.1,
            by rw [hpres 4 (by omega) (by omega)]; exact hmb.2.2.2.2.1,
            by rw [hpres 5 (by omega) (by omega)]; exact hmb.2.2.2.2.2.1,
            by rw [hpres 6 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.1,
            by rw [hpres 7 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.1,
            by rw [hpres 8 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.2.1,
            by rw [hpres 9 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.2.2.1,
            by rw [hpres 10 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hpres 11 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hpres 12 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hpres 13 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hpres 14 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hpres 15 (by omega) (by omega)]; exact hmb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hraw_ps_bounds : 0 ≤ raw_ps ∧ raw_ps < 65536 := by
    dsimp only [raw_ps]; split <;> omega
  have hraw_ccs_bounds : 0 ≤ raw_ccs ∧ raw_ccs < 65536 := by
    dsimp only [raw_ccs]; split <;> omega
  have hps_read : sqlite_checked_get_be16_typed out (wp + 16) = raw_ps := by
    dsimp only [out, d3, d2]
    rw [get_be16_put_be16_ne _ _ _ _ (by omega), get_be16_put_u8_ne _ _ _ _ (by omega) (by omega),
        get_be16_put_be32_ne _ _ _ _ (by omega), get_be16_put_be32_ne _ _ _ _ (by omega),
        get_be16_put_be32_ne _ _ _ _ (by omega), get_be16_put_be32_ne _ _ _ _ (by omega),
        get_be16_put_be32_ne _ _ _ _ (by omega), get_be16_put_be32_ne _ _ _ _ (by omega),
        get_be16_put_u8_ne _ _ _ _ (by omega) (by omega), get_be16_put_u8_ne _ _ _ _ (by omega) (by omega),
        get_be16_put_u8_ne _ _ _ _ (by omega) (by omega), get_be16_put_u8_ne _ _ _ _ (by omega) (by omega),
        get_be16_put_u8_ne _ _ _ _ (by omega) (by omega),
        get_be16_put_be16_same _ _ _ (by omega) (by rw [hlen_d1]; omega) hraw_ps_bounds.1 hraw_ps_bounds.2]
  have hps_dec : (if _h : raw_ps = 1 then 65536 else raw_ps) = page_size := by
    dsimp only [raw_ps]
    by_cases h64 : page_size = 65536
    · subst h64; decide
    · simp only [h64, ↓reduceIte, show page_size ≠ 1 by omega, ↓reduceDIte]
  have h_u8_out : ∀ (k : Int),
      (k = 18 → sqlite_checked_get_u8_typed out (wp + k) = 1) ∧
      (k = 19 → sqlite_checked_get_u8_typed out (wp + k) = 1) ∧
      (k = 20 → sqlite_checked_get_u8_typed out (wp + k) = 0) ∧
      (k = 21 → sqlite_checked_get_u8_typed out (wp + k) = 64) ∧
      (k = 22 → sqlite_checked_get_u8_typed out (wp + k) = 32) ∧
      (k = 23 → sqlite_checked_get_u8_typed out (wp + k) = 32) ∧
      (k = 100 → sqlite_checked_get_u8_typed out (wp + k) = 13) ∧
      (k = 107 → sqlite_checked_get_u8_typed out (wp + k) = 0) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hk; subst hk; rw [h_out_to_d2 _ (by omega)]; dsimp only [d2]
      rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_same _ _ _ (by omega) (by rw [put_be16_len, hlen_d1]; omega) (by omega) (by omega)]
    · intro hk; subst hk; rw [h_out_to_d2 _ (by omega)]; dsimp only [d2]
      rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_be16_len, hlen_d1]; omega) (by omega) (by omega)]
    · intro hk; subst hk; rw [h_out_to_d2 _ (by omega)]; dsimp only [d2, d1, d0]
      rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
          get_u8_write_magic_ne _ _ _ (by omega),
          zero_fill_loop_get_in _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    · intro hk; subst hk; rw [h_out_to_d2 _ (by omega)]; dsimp only [d2]
      rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len, put_be16_len, hlen_d1]; omega) (by omega) (by omega)]
    · intro hk; subst hk; rw [h_out_to_d2 _ (by omega)]; dsimp only [d2]
      rw [get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len, put_u8_len, put_be16_len, hlen_d1]; omega) (by omega) (by omega)]
    · intro hk; subst hk; rw [h_out_to_d2 _ (by omega)]; dsimp only [d2]
      rw [get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_be16_len, hlen_d1]; omega) (by omega) (by omega)]
    · intro hk; subst hk; dsimp only [out]
      rw [get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
          get_u8_put_u8_same _ _ _ (by omega) (by rw [hlen_d3]; omega) (by omega) (by omega)]
    · intro hk; subst hk; rw [h_out_to_d2 _ (by omega)]; dsimp only [d2, d1, d0]
      rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_u8_ne _ _ _ _ (by omega),
          get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
          get_u8_write_magic_ne _ _ _ (by omega),
          zero_fill_loop_get_in _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  have hchg : sqlite_checked_get_be32_typed out (wp + 24) = 1 := by
    dsimp only [out, d3]
    rw [get_be32_put_be16_ne _ _ _ _ (by omega), get_be32_put_u8_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega), get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega), get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_same _ _ _ (by omega) (by rw [hlen_d2]; omega) (by omega) (by omega)]
  have hdbp : sqlite_checked_get_be32_typed out (wp + 28) = 1 := by
    dsimp only [out, d3]
    rw [get_be32_put_be16_ne _ _ _ _ (by omega), get_be32_put_u8_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega), get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega), get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_same _ _ _ (by omega) (by rw [put_be32_len, hlen_d2]; omega) (by omega) (by omega)]
  have hzero_range : ∀ k : Int, (32 ≤ k ∧ k < 44) ∨ (72 ≤ k ∧ k < 92) ∨ (101 ≤ k ∧ k < 105) →
      sqlite_checked_get_u8_typed out (wp + k) = 0 := by
    intro k hk
    rw [h_out_to_d2 _ (by omega)]
    dsimp only [d2, d1, d0]
    rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_u8_ne _ _ _ _ (by omega),
        get_u8_put_be16_ne _ _ _ _ (by omega) (by omega),
        get_u8_write_magic_ne _ _ _ (by omega),
        zero_fill_loop_get_in _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  have hflt : sqlite_checked_get_be32_typed out (wp + 32) = 0 := by
    unfold sqlite_checked_get_be32_typed
    rw [hzero_range 32 (by omega),
        show wp + 32 + 1 = wp + 33 by omega, hzero_range 33 (by omega),
        show wp + 32 + 2 = wp + 34 by omega, hzero_range 34 (by omega),
        show wp + 32 + 3 = wp + 35 by omega, hzero_range 35 (by omega)]
    omega
  have hflc : sqlite_checked_get_be32_typed out (wp + 36) = 0 := by
    unfold sqlite_checked_get_be32_typed
    rw [hzero_range 36 (by omega),
        show wp + 36 + 1 = wp + 37 by omega, hzero_range 37 (by omega),
        show wp + 36 + 2 = wp + 38 by omega, hzero_range 38 (by omega),
        show wp + 36 + 3 = wp + 39 by omega, hzero_range 39 (by omega)]
    omega
  have hsf : sqlite_checked_get_be32_typed out (wp + 44) = 4 := by
    dsimp only [out, d3]
    rw [get_be32_put_be16_ne _ _ _ _ (by omega), get_be32_put_u8_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega), get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_same _ _ _ (by omega) (by rw [put_be32_len, put_be32_len, hlen_d2]; omega) (by omega) (by omega)]
  have henc : sqlite_checked_get_be32_typed out (wp + 56) = 1 := by
    dsimp only [out, d3]
    rw [get_be32_put_be16_ne _ _ _ _ (by omega), get_be32_put_u8_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega), get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_same _ _ _ (by omega) (by rw [put_be32_len, put_be32_len, put_be32_len, hlen_d2]; omega) (by omega) (by omega)]
  have hvvf : sqlite_checked_get_be32_typed out (wp + 92) = 1 := by
    dsimp only [out, d3]
    rw [get_be32_put_be16_ne _ _ _ _ (by omega), get_be32_put_u8_ne _ _ _ _ (by omega),
        get_be32_put_be32_ne _ _ _ _ (by omega),
        get_be32_put_be32_same _ _ _ (by omega) (by rw [put_be32_len, put_be32_len, put_be32_len, put_be32_len, hlen_d2]; omega) (by omega) (by omega)]
  have hsver : sqlite_checked_get_be32_typed out (wp + 96) = 3045000 := by
    dsimp only [out, d3]
    rw [get_be32_put_be16_ne _ _ _ _ (by omega), get_be32_put_u8_ne _ _ _ _ (by omega),
        get_be32_put_be32_same _ _ _ (by omega) (by rw [put_be32_len, put_be32_len, put_be32_len, put_be32_len, put_be32_len, hlen_d2]; omega) (by omega) (by omega)]
  have hfb : sqlite_checked_get_be16_typed out (wp + 101) = 0 := by
    unfold sqlite_checked_get_be16_typed
    rw [hzero_range 101 (by omega), show wp + 101 + 1 = wp + 102 by omega, hzero_range 102 (by omega)]
    omega
  have hcells : sqlite_checked_get_be16_typed out (wp + 103) = 0 := by
    unfold sqlite_checked_get_be16_typed
    rw [hzero_range 103 (by omega), show wp + 103 + 1 = wp + 104 by omega, hzero_range 104 (by omega)]
    omega
  have hccs_read : sqlite_checked_get_be16_typed out (wp + 105) = raw_ccs := by
    dsimp only [out]
    exact get_be16_put_be16_same _ _ _ (by omega) (by rw [put_u8_len, hlen_d3]; omega)
      hraw_ccs_bounds.1 hraw_ccs_bounds.2
  have hccs_dec : (if raw_ccs = 0 then 65536 else raw_ccs) = page_size := by
    dsimp only [raw_ccs]
    by_cases h64 : page_size = 65536
    · subst h64; decide
    · simp only [h64, ↓reduceIte, show page_size ≠ 0 by omega]
  have hall0 : sqlite_checked_all_zero_loop_typed out (wp + 72) 20 = true := by
    rw [sqlite_all_zero_loop_iff_universal]
    intro k hk0 hk20
    rw [show wp + 72 + k = wp + (72 + k) by omega]
    exact hzero_range (72 + k) (by omega)
  have hdiv1 : sqlite_checked_div_page_size_typed page_size page_size = 1 := by
    rcases (sqlite_valid_page_size_and_div_universal 0 page_size).1.mp hvps with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hvalidate_any : ∀ m : List Int, 2058 ≤ aI64VecLenTyped m →
      let res := sqlite_checked_sqlite_validate_into_typed out wp (wp + page_size) flags
                   max_page_size max_pages max_cells m
      sqlite_checked_sqlite_meta_rc_typed res = wp + page_size ∧
      aI64VecRefTyped res 1 = page_size ∧
      aI64VecRefTyped res 2 = page_size ∧
      aI64VecRefTyped res 3 = 1 ∧
      aI64VecRefTyped res 4 = 1 ∧
      aI64VecRefTyped res 5 = 4 ∧
      aI64VecRefTyped res 6 = 13 ∧
      aI64VecRefTyped res 7 = 0 ∧
      aI64VecRefTyped res 8 = page_size ∧
      aI64VecRefTyped res 9 = 0 := by
    intro m hm'
    have hcb : sqlite_checked_check_bounds_typed (aU8VecLenTyped out) wp (wp + page_size) = true :=
      (check_bounds_iff _ _ _).mpr ⟨u8Len_nonneg out, hwp0, by omega, by rw [hlen_out]; exact hcap⟩
    have hfv : sqlite_checked_sqlite_flags_valid_p_typed flags = true :=
      (sqlite_flags_valid_iff_universal flags 0).1.mpr ⟨hf0, hf15⟩
    have hv1 : sqlite_checked_version_ok_p_typed 1 flags = true :=
      (sqlite_version_ok_iff_universal 1 flags).mpr (Or.inl rfl)
    have hval_eq : sqlite_checked_sqlite_validate_into_typed out wp (wp + page_size) flags
        max_page_size max_pages max_cells m =
        sqlite_checked_validate_page1_typed out wp page_size page_size 1 1 4 0 max_cells m := by
      unfold sqlite_checked_sqlite_validate_into_typed
      simp only [show ¬ (aI64VecLenTyped m < 10) by omega,
                 show ¬ (aI64VecLenTyped m < 2058) by omega, hcb, hfv, hmagic,
                 Bool.not_true, Bool.false_eq_true,
                 show ¬ (max_page_size < 512) by omega, show ¬ (max_page_size > 65536) by omega,
                 show ¬ (max_pages < 1) by omega, show ¬ (max_pages > 1073741823) by omega,
                 show ¬ (max_cells < 0) by omega, show ¬ (max_cells > 32768) by omega,
                 decide_false, ↓reduceDIte]
      simp only [hps_read, hps_dec, (h_u8_out 20).2.2.1 rfl, (h_u8_out 18).1 rfl,
                 (h_u8_out 19).2.1 rfl, (h_u8_out 21).2.2.2.1 rfl,
                 (h_u8_out 22).2.2.2.2.1 rfl, (h_u8_out 23).2.2.2.2.2.1 rfl,
                 hvps, hv1, Int.sub_zero, show wp + page_size - wp = page_size by omega,
                 show ¬ (page_size > max_page_size) by omega, show ¬ (page_size < page_size) by omega,
                 show ¬ (page_size < 480) by omega,
                 Bool.not_true, Bool.false_or, decide_false, decide_true, Bool.false_eq_true, ↓reduceDIte]
      unfold sqlite_checked_validate_db_fields_typed
      simp only [show wp + page_size - wp = page_size by omega, hchg, hdbp, hflt, hflc, hsf, henc,
                 hvvf, hsver, hdiv1, hall0, show (1 : Int) > 0 by omega, show ¬ ((4 : Int) > 4) by omega,
                 show ¬ ((1 : Int) < 1) by omega, show ¬ ((1 : Int) > max_pages) by omega,
                 show ¬ ((1 : Int) > 1) by omega, show ¬ ((0 : Int) > 1) by omega,
                 show ¬ ((0 : Int) ≥ 1) by omega, show ¬ ((0 : Int) > 0) by omega,
                 show ¬ ((3045000 : Int) = 0) by omega,
                 show (1 : Int) * page_size = page_size by omega, show ¬ (page_size > page_size) by omega,
                 decide_true, decide_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false,
                 Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceDIte]
      have hfl8 : (if _h : sqlite_checked_flag_set_p_typed flags 8 = true then false else false) = false := by
        split <;> rfl
      simp only [hfl8, Bool.false_eq_true, ↓reduceDIte]
    dsimp only
    rw [hval_eq]
    have hf0' : 0 ≤ Int.fdiv page_size 4 := by simp only [Int.fdiv_eq_ediv]; omega
    have hcells_spec := (sqlite_validate_page1_cells_errors_and_ok_universal out m wp
      (wp + (100 + 8)) page_size page_size 0 0 (Int.fdiv page_size 4)).2
      hf0' (by omega) (by omega) (by omega) hm' (by omega)
    have hrc0 : sqlite_checked_get_i64_typed
        (sqlite_checked_validate_page1_cells_typed out wp (wp + (100 + 8)) page_size page_size 0 0
          (Int.fdiv page_size 4) m) 0 = 0 :=
      (hcells_spec.2.2.1 rfl).mpr (fun k hk0 hklt => by omega)
    have hm1_l : 10 ≤ aI64VecLenTyped
        (sqlite_checked_validate_page1_cells_typed out wp (wp + (100 + 8)) page_size page_size 0 0
          (Int.fdiv page_size 4) m) := by
      rw [hcells_spec.1]; omega
    have hacc := sqlite_validate_page1_accept_and_fixnum_cap_universal out m wp page_size page_size 1 1 4 0 max_cells hm'
      (Or.inl ((h_u8_out 100).2.2.2.2.2.2.1 rfl))
      (by intro h5; rw [(h_u8_out 100).2.2.2.2.2.2.1 rfl] at h5; omega)
      (by omega) (by rw [hcells]; omega) (by rw [hcells]; omega)
      (by rw [(h_u8_out 100).2.2.2.2.2.2.1 rfl, hcells]; simp only [↓reduceIte]; omega)
      (by rw [(h_u8_out 100).2.2.2.2.2.2.1 rfl, hcells, hccs_read, hccs_dec]; simp only [↓reduceIte]; omega)
      (by rw [hccs_read, hccs_dec]; omega)
      (by rw [(h_u8_out 107).2.2.2.2.2.2.2 rfl]; omega)
      (Or.inl hfb)
      (by rw [(h_u8_out 100).2.2.2.2.2.2.1 rfl, hcells, hccs_read, hccs_dec, hfb]; simp only [↓reduceIte]; exact hrc0)
      (by rw [(h_u8_out 100).2.2.2.2.2.2.1 rfl, hcells, hccs_read, hccs_dec, hfb]; simp only [↓reduceIte]; exact hm1_l)
    rw [(h_u8_out 100).2.2.2.2.2.2.1 rfl, hcells, hccs_read, hccs_dec, show 1 * page_size = page_size by omega] at hacc
    exact ⟨hacc.2.1, hacc.2.2.1, hacc.2.2.2.1, hacc.2.2.2.2.1, hacc.2.2.2.2.2.1,
           hacc.2.2.2.2.2.2.1, hacc.2.2.2.2.2.2.2.1, hacc.2.2.2.2.2.2.2.2.1,
           hacc.2.2.2.2.2.2.2.2.2.1, hacc.2.2.2.2.2.2.2.2.2.2.1⟩
  dsimp only
  rw [hout_eq]
  have h1 := hvalidate_any mt hm
  have hmnew_len : 2058 ≤ aI64VecLenTyped sqlite_checked_sqlite_meta_new_typed := by
    rw [(sqlite_meta_new_and_rc_universal mt 0).1]; omega
  have h2 : sqlite_checked_sqlite_validate_typed out wp (wp + page_size) flags
      max_page_size max_pages max_cells = wp + page_size :=
    (hvalidate_any sqlite_checked_sqlite_meta_new_typed hmnew_len).1
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
          h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2,
          h2, ?_⟩
  unfold sqlite_checked_sqlite_valid_p_typed
  rw [h2]; simp only [decide_eq_true_eq]; omega

/-- 23. Universal `sqlite-validate` / `sqlite-valid?` convenience equivalence and
    `sqlite-err-msg` distinct non-empty diagnostics for all `-1..-12` plus default fallback. -/
theorem sqlite_validate_convenience_and_err_msg_universal (buf : List Int)
    (pos end_v flags max_page_size max_pages max_cells r : Int) :
    (sqlite_checked_sqlite_validate_typed buf pos end_v flags max_page_size max_pages max_cells =
      sqlite_checked_sqlite_meta_rc_typed
        (sqlite_checked_sqlite_validate_into_typed buf pos end_v flags max_page_size max_pages max_cells
          sqlite_checked_sqlite_meta_new_typed)) ∧
    (sqlite_checked_sqlite_valid_p_typed buf pos end_v flags max_page_size max_pages max_cells = true ↔
      sqlite_checked_sqlite_validate_typed buf pos end_v flags max_page_size max_pages max_cells > 0) ∧
    (∀ k : Fin 12, (sqlite_checked_sqlite_err_msg_typed (-(Int.ofNat k.val + 1))).length > 0) ∧
    (∀ a b : Fin 12, a ≠ b →
      sqlite_checked_sqlite_err_msg_typed (-(Int.ofNat a.val + 1)) ≠
        sqlite_checked_sqlite_err_msg_typed (-(Int.ofNat b.val + 1))) ∧
    ((r < -12 ∨ r ≥ 0) →
      sqlite_checked_sqlite_err_msg_typed r = sqlite_checked_sqlite_err_msg_typed 0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold sqlite_checked_sqlite_valid_p_typed; simp only [decide_eq_true_eq]
  · intro k; revert k; decide
  · intro a b; revert a b; decide
  · intro hr
    unfold sqlite_checked_sqlite_err_msg_typed
    simp only [show r ≠ -1 by omega, show r ≠ -2 by omega, show r ≠ -3 by omega,
               show r ≠ -4 by omega, show r ≠ -5 by omega, show r ≠ -6 by omega,
               show r ≠ -7 by omega, show r ≠ -8 by omega, show r ≠ -9 by omega,
               show r ≠ -10 by omega, show r ≠ -11 by omega, show r ≠ -12 by omega,
               ↓reduceDIte]; rfl

/-- 24. Concrete end-to-end witness verification (using non-unfolding `Classical.choose` buffers):
    (a) 4096-B and 65536-B (`raw_ps = 1`, `raw_ccs = 0`) empty DBs encoded at `wp = 7` into
        `0xAA`-canary buffers round-trip with exact metadata AND preserve `0xAA` before `wp`
        and after `wp + page_size`;
    (b) Page-1 cell-pointer/freeblock overlap (`-10`) and cyclic freeblock chain (`-9`) are
        rejected on concrete Page-1 buffers. -/
theorem sqlite_concrete_witnesses_and_canary :
    let dst4k := sparseBuf 4112 (fun _ => 170)
    let out4k := sqlite_checked_sqlite_encode_empty_into_typed 4096 dst4k 7
    let dst64k := sparseBuf 65552 (fun _ => 170)
    let out64k := sqlite_checked_sqlite_encode_empty_into_typed 65536 dst64k 7
    let bufOvl := sparseBuf 512 (fun i =>
      if i = 108 then 1 else if i = 109 then 154 -- cptr = 410 at ptr_base=108
      else if i = 400 then 0 else if i = 401 then 0 -- next_fb = 0
      else if i = 402 then 0 else if i = 403 then 20 -- fb_size = 20 ([400..420))
      else 0)
    let bufCyc := sparseBuf 512 (fun i =>
      if i = 400 then 1 else if i = 401 then 144 -- next_fb = 400 (self-cycle!)
      else if i = 402 then 0 else if i = 403 then 20
      else 0)
    sqlite_checked_sqlite_validate_typed out4k 7 4103 15 65536 100 64 = 4103 ∧
    sqlite_checked_get_u8_typed out4k 0 = 170 ∧
    sqlite_checked_get_u8_typed out4k 6 = 170 ∧
    sqlite_checked_get_u8_typed out4k 4103 = 170 ∧
    sqlite_checked_sqlite_validate_typed out64k 7 65543 15 65536 100 64 = 65543 ∧
    sqlite_checked_get_u8_typed out64k 6 = 170 ∧
    sqlite_checked_get_u8_typed out64k 65543 = 170 ∧
    sqlite_checked_get_i64_typed
      (sqlite_checked_validate_page1_cells_typed bufOvl 0 108 512 300 400 1 128 dirtyMeta) 0 = -10 ∧
    sqlite_checked_get_i64_typed
      (sqlite_checked_validate_page1_cells_typed bufCyc 0 108 512 300 400 1 128 dirtyMeta) 0 = -9 := by
  dsimp only
  have hlen4 : aU8VecLenTyped (sparseBuf 4112 (fun _ => 170)) = 4112 := sparseBuf_len 4112 _
  have hlen64 : aU8VecLenTyped (sparseBuf 65552 (fun _ => 170)) = 65552 := sparseBuf_len 65552 _
  have hchk4 : sqlite_checked_sqlite_encode_empty_check_typed 4096 (aU8VecLenTyped (sparseBuf 4112 (fun _ => 170))) 7 = 4096 :=
    (sqlite_encode_empty_size_and_check_universal 4096 (aU8VecLenTyped (sparseBuf 4112 (fun _ => 170))) 7
      (sparseBuf 4112 (fun _ => 170))).2.2.2.2.1 (by decide) (u8Len_nonneg _) (by omega) (by rw [hlen4]; omega) (by rw [hlen4]; omega)
  have _henc4 : sqlite_checked_sqlite_encode_empty_into_typed 4096 (sparseBuf 4112 (fun _ => 170)) 7 =
      (let d0 := sqlite_checked_zero_fill_loop_typed (sparseBuf 4112 (fun _ => 170)) 7 4096 (by omega)
       let d1 := sqlite_checked_write_magic_typed d0 7
       let d2 := sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed
                   (sqlite_checked_put_u8_typed (sqlite_checked_put_u8_typed
                     (sqlite_checked_put_be16_typed d1 (7 + 16) 4096)
                     (7 + 18) 1) (7 + 19) 1) (7 + 21) 64) (7 + 22) 32) (7 + 23) 32
       let d3 := sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed
                   (sqlite_checked_put_be32_typed (sqlite_checked_put_be32_typed
                     (sqlite_checked_put_be32_typed d2 (7 + 24) 1)
                     (7 + 28) 1) (7 + 44) 4) (7 + 56) 1) (7 + 92) 1) (7 + 96) 3045000
       sqlite_checked_put_be16_typed (sqlite_checked_put_u8_typed d3 (7 + 100) 13) (7 + 105) 4096) := by
    unfold sqlite_checked_sqlite_encode_empty_into_typed
    simp only [show Not ((4096 : Int) < 0) by omega, hchk4, show Not ((4096 : Int) = 65536) by omega,
               decide_false, Bool.false_eq_true, ite_false, dite_false]
  have hrt4 := sqlite_encode_empty_roundtrip_universal 4096 7 15 65536 100 64
    (sparseBuf 4112 (fun _ => 170)) dirtyMeta (by decide) (by omega) (by rw [hlen4]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [dirtyMeta_len]; omega)
  have hcan4 := (sqlite_encode_empty_canary_universal 4096 7 (sparseBuf 4112 (fun _ => 170))
    (by decide) (by omega) (by rw [hlen4]; omega)).2
  have hrt64 := sqlite_encode_empty_roundtrip_universal 65536 7 15 65536 100 64
    (sparseBuf 65552 (fun _ => 170)) dirtyMeta (by decide) (by omega) (by rw [hlen64]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [dirtyMeta_len]; omega)
  have hcan64 := (sqlite_encode_empty_canary_universal 65536 7 (sparseBuf 65552 (fun _ => 170))
    (by decide) (by omega) (by rw [hlen64]; omega)).2
  refine ⟨hrt4.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, hrt64.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hcan4 0 (by omega)]; exact sparseBuf_get 4112 (fun _ => 170) 0 (by omega) (by omega) (by omega) (by omega)
  · rw [hcan4 6 (by omega)]; exact sparseBuf_get 4112 (fun _ => 170) 6 (by omega) (by omega) (by omega) (by omega)
  · rw [hcan4 4103 (by omega)]; exact sparseBuf_get 4112 (fun _ => 170) 4103 (by omega) (by omega) (by omega) (by omega)
  · rw [hcan64 6 (by omega)]; exact sparseBuf_get 65552 (fun _ => 170) 6 (by omega) (by omega) (by omega) (by omega)
  · rw [hcan64 65543 (by omega)]; exact sparseBuf_get 65552 (fun _ => 170) 65543 (by omega) (by omega) (by omega) (by omega)
  · let b := sparseBuf 512 (fun i =>
      if i = 108 then 1 else if i = 109 then 154
      else if i = 400 then 0 else if i = 401 then 0
      else if i = 402 then 0 else if i = 403 then 20 else 0)
    change sqlite_checked_get_i64_typed
      (sqlite_checked_validate_page1_cells_typed b 0 108 512 300 400 1 128 dirtyMeta) 0 = -10
    have hget : ∀ (j : Int), 0 ≤ j → j < 512 →
        sqlite_checked_get_u8_typed b j =
          (if j.toNat = 108 then 1 else if j.toNat = 109 then 154
           else if j.toNat = 400 then 0 else if j.toNat = 401 then 0
           else if j.toNat = 402 then 0 else if j.toNat = 403 then 20 else 0) := by
      intro j hj0 hj1
      exact sparseBuf_get 512 _ j hj0 hj1 (by repeat (split; · omega); omega) (by repeat (split; · omega); omega)
    have hcptr : sqlite_checked_get_be16_typed b 108 = 410 := by
      unfold sqlite_checked_get_be16_typed
      rw [hget 108 (by omega) (by omega), hget (108 + 1) (by omega) (by omega)]; decide
    have hnfb : sqlite_checked_get_be16_typed b 400 = 0 := by
      unfold sqlite_checked_get_be16_typed
      rw [hget 400 (by omega) (by omega), hget (400 + 1) (by omega) (by omega)]; decide
    have hfbs : sqlite_checked_get_be16_typed b 402 = 20 := by
      unfold sqlite_checked_get_be16_typed
      rw [hget 402 (by omega) (by omega), hget (402 + 1) (by omega) (by omega)]; decide
    have hval : fbChainValid b 0 512 300 400 (128 : Int).toNat := by
      change fbChainValid b 0 512 300 400 (127 + 1)
      unfold fbChainValid
      rw [show (0 : Int) + 400 = 400 by omega, show (0 : Int) + (400 + 2) = 402 by omega, hnfb, hfbs]
      exact ⟨by omega, by omega, by omega, by omega, Or.inl rfl⟩
    have hin : inFbChain b 0 400 410 (128 : Int).toNat := by
      change inFbChain b 0 400 410 (127 + 1)
      unfold inFbChain
      rw [show (0 : Int) + (400 + 2) = 402 by omega, hfbs]
      exact Or.inl ⟨by omega, by omega⟩
    have hspec := ((sqlite_validate_page1_cells_errors_and_ok_universal b dirtyMeta 0 108 512 300 400 1 128).2
      (by omega) (by omega) (by omega) (by omega) (by rw [dirtyMeta_len]; omega) (by omega)).2.2.2
      (by omega) (by omega) |>.2 hval |>.2 0 (by omega) (by omega) (fun j hj0 hjlt => by omega)
    dsimp only at hspec
    rw [show (108 : Int) + 2 * 0 = 108 by omega, hcptr] at hspec
    exact hspec (by omega) (by omega) hin
  · let b := sparseBuf 512 (fun i =>
      if i = 400 then 1 else if i = 401 then 144
      else if i = 402 then 0 else if i = 403 then 20 else 0)
    change sqlite_checked_get_i64_typed
      (sqlite_checked_validate_page1_cells_typed b 0 108 512 300 400 1 128 dirtyMeta) 0 = -9
    have hget : ∀ (j : Int), 0 ≤ j → j < 512 →
        sqlite_checked_get_u8_typed b j =
          (if j.toNat = 400 then 1 else if j.toNat = 401 then 144
           else if j.toNat = 402 then 0 else if j.toNat = 403 then 20 else 0) := by
      intro j hj0 hj1
      exact sparseBuf_get 512 _ j hj0 hj1 (by repeat (split; · omega); omega) (by repeat (split; · omega); omega)
    have hnfb : sqlite_checked_get_be16_typed b 400 = 400 := by
      unfold sqlite_checked_get_be16_typed
      rw [hget 400 (by omega) (by omega), hget (400 + 1) (by omega) (by omega)]; decide
    have hfbs : sqlite_checked_get_be16_typed b 402 = 20 := by
      unfold sqlite_checked_get_be16_typed
      rw [hget 402 (by omega) (by omega), hget (402 + 1) (by omega) (by omega)]; decide
    have hnotval : ¬ fbChainValid b 0 512 300 400 (128 : Int).toNat := by
      change ¬ fbChainValid b 0 512 300 400 (127 + 1)
      unfold fbChainValid
      rw [show (0 : Int) + 400 = 400 by omega, show (0 : Int) + (400 + 2) = 402 by omega, hnfb, hfbs]
      intro ⟨_, _, _, _, hdisj⟩
      rcases hdisj with h0 | ⟨h1, _, _⟩ <;> omega
    exact ((sqlite_validate_page1_cells_errors_and_ok_universal b dirtyMeta 0 108 512 300 400 1 128).2
      (by omega) (by omega) (by omega) (by omega) (by rw [dirtyMeta_len]; omega) (by omega)).2.2.2
      (by omega) (by omega) |>.1 hnotval

end SqliteCheckedProof

#print axioms SqliteCheckedProof.sqlite_flags_valid_iff_universal
#print axioms SqliteCheckedProof.sqlite_valid_page_size_and_div_universal
#print axioms SqliteCheckedProof.sqlite_version_ok_iff_universal
#print axioms SqliteCheckedProof.sqlite_has_magic_iff_universal
#print axioms SqliteCheckedProof.sqlite_meta_new_and_rc_universal
#print axioms SqliteCheckedProof.sqlite_clear_short_meta_universal
#print axioms SqliteCheckedProof.sqlite_meta_fail_universal
#print axioms SqliteCheckedProof.sqlite_validate_bad_args_universal
#print axioms SqliteCheckedProof.sqlite_validate_bad_magic_and_page_size_universal
#print axioms SqliteCheckedProof.sqlite_validate_bad_version_and_fractions_universal
#print axioms SqliteCheckedProof.sqlite_all_zero_loop_iff_universal
#print axioms SqliteCheckedProof.sqlite_validate_db_fields_err5_universal
#print axioms SqliteCheckedProof.sqlite_validate_db_fields_err6_err8_err10_err11_universal
#print axioms SqliteCheckedProof.sqlite_validate_page1_hdr_err7_universal
#print axioms SqliteCheckedProof.sqlite_mark_freeblocks_chain_sound_universal
#print axioms SqliteCheckedProof.sqlite_check_cells_loop_iff_universal
#print axioms SqliteCheckedProof.sqlite_bitmap_freeblock_equiv_universal
#print axioms SqliteCheckedProof.sqlite_validate_page1_cells_errors_and_ok_universal
#print axioms SqliteCheckedProof.sqlite_validate_page1_accept_and_fixnum_cap_universal
#print axioms SqliteCheckedProof.sqlite_encode_empty_size_and_check_universal
#print axioms SqliteCheckedProof.sqlite_encode_empty_canary_universal
#print axioms SqliteCheckedProof.sqlite_encode_empty_roundtrip_universal
#print axioms SqliteCheckedProof.sqlite_validate_convenience_and_err_msg_universal
#print axioms SqliteCheckedProof.sqlite_concrete_witnesses_and_canary
