-- @alien-proof: extracted
/-
  MachoCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/macho_checked.aln` (Apple Mach-O 64-Bit
  LE/BE & Universal Fat Binary Anti-CVE Validator and Minimal Canonical Mach-O 64 Encoder),
  extracted mechanically into `MachoCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import MachoCheckedExtracted

namespace MachoCheckedProof
open AlienPrelude MachoCheckedExtracted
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
    aI64VecLenTyped (macho_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold macho_checked_put_i64_typed; split
  · exact i64Len_set mt i v
  · rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (macho_checked_put_i64_typed mt i v) i = v := by
  unfold macho_checked_put_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (macho_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold macho_checked_put_i64_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64Ref_set_ne mt i j v (by omega) hj hne
  · rfl

private theorem get_i64_in_bounds (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    macho_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold macho_checked_get_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem clear_short_meta_loop_len (mt : List Int) (i rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (macho_checked_clear_short_meta_loop_typed mt i rem hrem) =
      aI64VecLenTyped mt := by
  fun_induction macho_checked_clear_short_meta_loop_typed mt i rem hrem
  · rfl
  · rfl
  · rename_i ih
    rw [ih, put_i64_len]

private theorem clear_short_meta_loop_ref_lt (mt : List Int) (i rem : Int) (hrem : rem ≥ 0)
    (j : Int) (hj0 : 0 ≤ j) (hjlt : j < i) :
    aI64VecRefTyped (macho_checked_clear_short_meta_loop_typed mt i rem hrem) j =
      aI64VecRefTyped mt j := by
  fun_induction macho_checked_clear_short_meta_loop_typed mt i rem hrem
  · rfl
  · rfl
  · rename_i ih
    rw [ih (by omega), put_i64_ref_ne _ _ _ _ hj0 (by omega)]

private theorem clear_short_meta_loop_ref_range (mt : List Int) (i rem : Int) (hrem : rem ≥ 0)
    (j : Int) (hi0 : 0 ≤ i) (hrem_ge : aI64VecLenTyped mt - i ≤ rem)
    (hj0 : i ≤ j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (macho_checked_clear_short_meta_loop_typed mt i rem hrem) j = -1 := by
  fun_induction macho_checked_clear_short_meta_loop_typed mt i rem hrem generalizing j
  · omega
  · omega
  · rename_i mt1 i1 rem1 hrem1 hpos hlt ih
    have hlen1 : aI64VecLenTyped (macho_checked_put_i64_typed mt1 i1 (-1)) = aI64VecLenTyped mt1 :=
      put_i64_len mt1 i1 (-1)
    by_cases hjeq : j = i1
    · rw [hjeq]
      rw [clear_short_meta_loop_ref_lt _ (i1 + 1) (rem1 - 1) (by omega) i1 (by omega) (by omega)]
      exact put_i64_ref_same mt1 i1 (-1) hi0 (by omega)
    · exact ih j (by omega) (by omega) (by omega) (by omega)

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (macho_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold macho_checked_meta_write_typed
  split
  · rfl
  · repeat rw [put_i64_len]

private theorem meta_write_slot (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int)
    (hlen : aI64VecLenTyped mt ≥ 10) :
    let r := macho_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    aI64VecRefTyped r 0 = s0 ∧ aI64VecRefTyped r 1 = s1 ∧ aI64VecRefTyped r 2 = s2 ∧
    aI64VecRefTyped r 3 = s3 ∧ aI64VecRefTyped r 4 = s4 ∧ aI64VecRefTyped r 5 = s5 ∧
    aI64VecRefTyped r 6 = s6 ∧ aI64VecRefTyped r 7 = s7 ∧ aI64VecRefTyped r 8 = s8 ∧
    aI64VecRefTyped r 9 = s9 := by
  dsimp only
  unfold macho_checked_meta_write_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  have l0 : aI64VecLenTyped (macho_checked_put_i64_typed mt 0 s0) = aI64VecLenTyped mt :=
    put_i64_len _ _ _
  have l1 : aI64VecLenTyped (macho_checked_put_i64_typed (macho_checked_put_i64_typed mt 0 s0) 1 s1) =
      aI64VecLenTyped mt := by rw [put_i64_len, l0]
  have l2 : aI64VecLenTyped (macho_checked_put_i64_typed (macho_checked_put_i64_typed
      (macho_checked_put_i64_typed mt 0 s0) 1 s1) 2 s2) = aI64VecLenTyped mt := by
    rw [put_i64_len, l1]
  have l3 : aI64VecLenTyped (macho_checked_put_i64_typed (macho_checked_put_i64_typed
      (macho_checked_put_i64_typed (macho_checked_put_i64_typed mt 0 s0) 1 s1) 2 s2) 3 s3) =
      aI64VecLenTyped mt := by rw [put_i64_len, l2]
  have l4 : aI64VecLenTyped (macho_checked_put_i64_typed (macho_checked_put_i64_typed
      (macho_checked_put_i64_typed (macho_checked_put_i64_typed
        (macho_checked_put_i64_typed mt 0 s0) 1 s1) 2 s2) 3 s3) 4 s4) =
      aI64VecLenTyped mt := by rw [put_i64_len, l3]
  have l5 : aI64VecLenTyped (macho_checked_put_i64_typed (macho_checked_put_i64_typed
      (macho_checked_put_i64_typed (macho_checked_put_i64_typed (macho_checked_put_i64_typed
        (macho_checked_put_i64_typed mt 0 s0) 1 s1) 2 s2) 3 s3) 4 s4) 5 s5) =
      aI64VecLenTyped mt := by rw [put_i64_len, l4]
  have l6 : aI64VecLenTyped (macho_checked_put_i64_typed (macho_checked_put_i64_typed
      (macho_checked_put_i64_typed (macho_checked_put_i64_typed (macho_checked_put_i64_typed
        (macho_checked_put_i64_typed (macho_checked_put_i64_typed mt 0 s0) 1 s1) 2 s2) 3 s3)
          4 s4) 5 s5) 6 s6) = aI64VecLenTyped mt := by rw [put_i64_len, l5]
  have l7 : aI64VecLenTyped (macho_checked_put_i64_typed (macho_checked_put_i64_typed
      (macho_checked_put_i64_typed (macho_checked_put_i64_typed (macho_checked_put_i64_typed
        (macho_checked_put_i64_typed (macho_checked_put_i64_typed
          (macho_checked_put_i64_typed mt 0 s0) 1 s1) 2 s2) 3 s3) 4 s4) 5 s5) 6 s6) 7 s7) =
      aI64VecLenTyped mt := by rw [put_i64_len, l6]
  have l8 : aI64VecLenTyped (macho_checked_put_i64_typed (macho_checked_put_i64_typed
      (macho_checked_put_i64_typed (macho_checked_put_i64_typed (macho_checked_put_i64_typed
        (macho_checked_put_i64_typed (macho_checked_put_i64_typed (macho_checked_put_i64_typed
          (macho_checked_put_i64_typed mt 0 s0) 1 s1) 2 s2) 3 s3) 4 s4) 5 s5) 6 s6) 7 s7) 8 s8) =
      aI64VecLenTyped mt := by rw [put_i64_len, l7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by omega)]
  · exact put_i64_ref_same _ _ _ (by omega) (by omega)

private theorem dite_true_or {P : Prop} [Decidable P] {b : Bool} (h : b = true) :
    (if _ : P then true else b) = true := by
  by_cases hp : P <;> simp only [hp, ↓reduceDIte, h]

private theorem dite_false_and {P : Prop} [Decidable P] {b : Bool} (h : b = false) :
    (if _ : P then b else false) = false := by
  by_cases hp : P <;> simp only [hp, ↓reduceDIte, h]

private theorem meta_fail_len (mt : List Int) (err : Int) :
    aI64VecLenTyped (macho_checked_meta_fail_typed mt err) = aI64VecLenTyped mt :=
  meta_write_len mt err (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)

private theorem scan_cmds_loop_len_aux (n : Nat) (buf : List Int) (pos slice_len hdr_end : Int) (be : Bool)
    (flags cputype filetype ncmds mh_flags max_nsects : Int) :
    ∀ (cur rem_bytes nsegs nsects feats seen prev_vm prev_file : Int) (mt : List Int)
      (rem : Int) (hrem : rem ≥ 0), rem.toNat = n →
      aI64VecLenTyped (macho_checked_scan_cmds_loop_typed buf pos slice_len hdr_end be flags cputype
        filetype ncmds mh_flags max_nsects cur rem_bytes nsegs nsects feats seen prev_vm prev_file mt rem hrem) =
        aI64VecLenTyped mt := by
  induction n with
  | zero =>
    intro cur rem_bytes nsegs nsects feats seen prev_vm prev_file mt rem hrem hn
    rw [macho_checked_scan_cmds_loop_typed]
    have h0 : rem ≤ 0 := by omega
    simp only [h0, ↓reduceDIte]
    split
    · exact meta_fail_len _ _
    · exact meta_write_len _ _ _ _ _ _ _ _ _ _ _
  | succ k ih =>
    intro cur rem_bytes nsegs nsects feats seen prev_vm prev_file mt rem hrem hn
    rw [macho_checked_scan_cmds_loop_typed]
    have hpos : ¬ (rem ≤ 0) := by omega
    simp only [hpos, ↓reduceDIte]
    split
    · exact meta_fail_len _ _
    · split
      · exact meta_fail_len _ _
      · split
        · split
          · exact meta_fail_len _ _
          · exact ih _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
        · split
          · exact meta_fail_len _ _
          · exact ih _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)

private theorem scan_cmds_loop_len (buf : List Int) (pos slice_len hdr_end : Int) (be : Bool)
    (flags cputype filetype ncmds mh_flags max_nsects cur rem_bytes nsegs nsects feats seen prev_vm prev_file : Int)
    (mt : List Int) (rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (macho_checked_scan_cmds_loop_typed buf pos slice_len hdr_end be flags cputype
      filetype ncmds mh_flags max_nsects cur rem_bytes nsegs nsects feats seen prev_vm prev_file mt rem hrem) =
      aI64VecLenTyped mt :=
  scan_cmds_loop_len_aux rem.toNat buf pos slice_len hdr_end be flags cputype filetype ncmds mh_flags
    max_nsects cur rem_bytes nsegs nsects feats seen prev_vm prev_file mt rem hrem rfl

private theorem validate_macho64_slice_len (buf : List Int) (pos slice_len flags maxC maxS : Int)
    (mt : List Int) :
    aI64VecLenTyped (macho_checked_validate_macho64_slice_typed buf pos slice_len flags maxC maxS mt) =
      aI64VecLenTyped mt := by
  unfold macho_checked_validate_macho64_slice_typed
  by_cases h1 : slice_len < 32
  · simp only [h1, ↓reduceDIte]; exact meta_fail_len _ _
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (if _h : (!macho_checked_is_macho64_le_p_typed buf pos) = true then
                     !macho_checked_is_macho64_be_p_typed buf pos else false) = true
    · simp only [h2, ↓reduceDIte]; exact meta_fail_len _ _
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : (if _h : macho_checked_read_u32_typed buf (pos + 12) (macho_checked_is_macho64_be_p_typed buf pos) < 1 then true
        else if _h : macho_checked_read_u32_typed buf (pos + 12) (macho_checked_is_macho64_be_p_typed buf pos) > 12 then true
        else if _h : (!decide (macho_checked_read_u32_typed buf (pos + 28) (macho_checked_is_macho64_be_p_typed buf pos) = 0)) = true then true
        else if _h : macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos) < 0 then true
        else if _h : macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos) > maxC then true
        else if _h : macho_checked_read_u32_typed buf (pos + 20) (macho_checked_is_macho64_be_p_typed buf pos) > slice_len - 32 then true
        else if _h : (!decide (Int.fmod (macho_checked_read_u32_typed buf (pos + 20) (macho_checked_is_macho64_be_p_typed buf pos)) 8 = 0)) = true then true
        else !macho_checked_cputype_allowed_p_typed (macho_checked_read_u32_typed buf (pos + 4) (macho_checked_is_macho64_be_p_typed buf pos)) flags) = true
      · simp only [h3, ↓reduceDIte]; exact meta_fail_len _ _
      · simp only [h3, ↓reduceDIte]
        by_cases h4 : (if _h : macho_checked_flag_set_p_typed flags 4 = true then
          if _h : macho_checked_read_u32_typed buf (pos + 12) (macho_checked_is_macho64_be_p_typed buf pos) = 2 then
            !macho_checked_pie_set_p_typed (macho_checked_read_u32_typed buf (pos + 24) (macho_checked_is_macho64_be_p_typed buf pos))
          else false else false) = true
        · simp only [h4, ↓reduceDIte]; exact meta_fail_len _ _
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos) < 0
          · simp only [h5, ↓reduceDIte]; exact meta_fail_len _ _
          · simp only [h5, ↓reduceDIte]
            exact scan_cmds_loop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem fat_validate_slices_loop_len_aux (n : Nat) (buf : List Int)
    (pos avail flags maxC maxS nfat : Int) :
    ∀ (i cpu0 ft0 mhf0 tc ts tsc tf : Int) (mt : List Int) (rem : Int) (hrem : rem ≥ 0),
      rem.toNat = n →
      aI64VecLenTyped (macho_checked_fat_validate_slices_loop_typed buf pos avail flags maxC maxS
        nfat i cpu0 ft0 mhf0 tc ts tsc tf mt rem hrem) = aI64VecLenTyped mt := by
  induction n with
  | zero =>
    intro i cpu0 ft0 mhf0 tc ts tsc tf mt rem hrem hn
    rw [macho_checked_fat_validate_slices_loop_typed]
    simp only [show rem ≤ 0 by omega, ↓reduceDIte]
    exact meta_write_len _ _ _ _ _ _ _ _ _ _ _
  | succ k ih =>
    intro i cpu0 ft0 mhf0 tc ts tsc tf mt rem hrem hn
    rw [macho_checked_fat_validate_slices_loop_typed]
    simp only [show ¬ (rem ≤ 0) by omega, ↓reduceDIte]
    split
    · exact validate_macho64_slice_len _ _ _ _ _ _ _
    · split
      · rw [meta_fail_len, validate_macho64_slice_len]
      · rw [ih _ _ _ _ _ _ _ _ _ _ (by omega) (by omega), validate_macho64_slice_len]

private theorem fat_validate_slices_loop_len (buf : List Int)
    (pos avail flags maxC maxS nfat i cpu0 ft0 mhf0 tc ts tsc tf : Int)
    (mt : List Int) (rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (macho_checked_fat_validate_slices_loop_typed buf pos avail flags maxC maxS
      nfat i cpu0 ft0 mhf0 tc ts tsc tf mt rem hrem) = aI64VecLenTyped mt :=
  fat_validate_slices_loop_len_aux rem.toNat buf pos avail flags maxC maxS nfat
    i cpu0 ft0 mhf0 tc ts tsc tf mt rem hrem rfl

private theorem validate_fat_len (buf : List Int) (pos avail flags maxC maxS maxF : Int)
    (mt : List Int) :
    aI64VecLenTyped (macho_checked_validate_fat_typed buf pos avail flags maxC maxS maxF mt) =
      aI64VecLenTyped mt := by
  unfold macho_checked_validate_fat_typed
  by_cases h1 : ((decide (macho_checked_read_u32_typed buf (pos + 4) true ≤ 0)) ||
                 (decide (macho_checked_read_u32_typed buf (pos + 4) true > maxF))) = true
  · simp only [h1, ↓reduceDIte]; exact meta_fail_len _ _
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : 8 + 20 * macho_checked_read_u32_typed buf (pos + 4) true > avail
    · simp only [h2, ↓reduceDIte]; exact meta_fail_len _ _
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : macho_checked_fat_check_arches_loop_typed buf pos avail
          (8 + 20 * macho_checked_read_u32_typed buf (pos + 4) true) 0
          (macho_checked_read_u32_typed buf (pos + 4) true) (by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega) < 0
      · simp only [h3, ↓reduceDIte]; exact meta_fail_len _ _
      · simp only [h3, ↓reduceDIte]
        exact fat_validate_slices_loop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## Section 2: Flags, Magic, Metadata Hygiene & Bad-Arg Proofs -/

/-- Theorem 1: Exact `macho-flags-valid?` iff (`0 <= flags <= 15`), exact bit checks for
    `flag-set?` (bits 1, 2, 4, 8 and false otherwise), and `cputype-allowed?` iff
    (when bit 8 is set, only x86-64 `16777223` or ARM64 `16777228` are allowed). -/
theorem macho_flags_valid_iff_and_bits (flags cpu bit : Int) :
    (macho_checked_macho_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 15) ∧
    (macho_checked_flag_set_p_typed flags 1 = true ↔ Int.fmod flags 2 = 1) ∧
    (macho_checked_flag_set_p_typed flags 2 = true ↔ Int.fmod (Int.fdiv flags 2) 2 = 1) ∧
    (macho_checked_flag_set_p_typed flags 4 = true ↔ Int.fmod (Int.fdiv flags 4) 2 = 1) ∧
    (macho_checked_flag_set_p_typed flags 8 = true ↔ Int.fmod (Int.fdiv flags 8) 2 = 1) ∧
    ((bit ≠ 1 ∧ bit ≠ 2 ∧ bit ≠ 4 ∧ bit ≠ 8) → macho_checked_flag_set_p_typed flags bit = false) ∧
    (macho_checked_cputype_allowed_p_typed cpu flags = true ↔
      (macho_checked_flag_set_p_typed flags 8 = false ∨ cpu = 16777223 ∨ cpu = 16777228)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold macho_checked_macho_flags_valid_p_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · unfold macho_checked_flag_set_p_typed; simp
  · unfold macho_checked_flag_set_p_typed; simp
  · unfold macho_checked_flag_set_p_typed; simp
  · unfold macho_checked_flag_set_p_typed; simp
  · intro hne
    unfold macho_checked_flag_set_p_typed
    simp only [show ¬ (bit = 1) by omega, show ¬ (bit = 2) by omega,
               show ¬ (bit = 4) by omega, show ¬ (bit = 8) by omega, ↓reduceDIte]
  · unfold macho_checked_cputype_allowed_p_typed
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, or_assoc]

/-- Theorem 2: Exact `macho-has-magic?` iff (`MH_MAGIC_64` LE `CF FA ED FE`,
    `MH_CIGAM_64` BE `FE ED FA CF`, or `FAT_MAGIC` `CA FE BA BE`) with valid bounds and >= 4 B. -/
theorem macho_has_magic_iff (buf : List Int) (pos end_v : Int) :
    macho_checked_macho_has_magic_p_typed buf pos end_v = true ↔
      (macho_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true ∧
       end_v - pos ≥ 4 ∧
       (macho_checked_is_macho64_le_p_typed buf pos = true ∨
        macho_checked_is_macho64_be_p_typed buf pos = true ∨
        macho_checked_is_fat_magic_p_typed buf pos = true)) := by
  unfold macho_checked_macho_has_magic_p_typed
  by_cases hb : macho_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true
  · simp only [hb, ↓reduceDIte, true_and]
    by_cases h4 : end_v - pos ≥ 4
    · simp only [h4, ↓reduceDIte, true_and]
      by_cases hle : macho_checked_is_macho64_le_p_typed buf pos = true
      · simp [hle]
      · by_cases hbe : macho_checked_is_macho64_be_p_typed buf pos = true
        · simp [hle, hbe]
        · simp [hle, hbe]
    · simp [h4]
  · simp [hb]

/-- Theorem 3: Universal inductive `clear-short-meta` proof: preserves length and clears EVERY
    slot `0 <= j < len mt` to `-1`; when `len mt < 10`, `macho-validate-into` clears all slots
    and `macho-meta-rc` returns `-1`. -/
theorem clear_short_meta_clears_all_slots (mt : List Int) :
    aI64VecLenTyped (macho_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt ∧
    (∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt →
      aI64VecRefTyped (macho_checked_clear_short_meta_typed mt) j = -1) ∧
    (∀ (buf : List Int) (pos end_v flags maxC maxS maxF : Int),
      aI64VecLenTyped mt < 10 →
      let r := macho_checked_macho_validate_into_typed buf pos end_v flags maxC maxS maxF mt
      r = macho_checked_clear_short_meta_typed mt ∧
      macho_checked_macho_meta_rc_typed r = -1) := by
  have hnn := i64Len_nonneg mt
  refine ⟨?_, ?_, ?_⟩
  · unfold macho_checked_clear_short_meta_typed; dsimp only
    split
    · rfl
    · exact clear_short_meta_loop_len mt 0 (aI64VecLenTyped mt) hnn
  · intro j hj0 hj1
    unfold macho_checked_clear_short_meta_typed; dsimp only
    have hpos : ¬ (aI64VecLenTyped mt ≤ 0) := by omega
    simp only [hpos, ↓reduceDIte]
    exact clear_short_meta_loop_ref_range mt 0 (aI64VecLenTyped mt) hnn j (by omega) (by omega) hj0 hj1
  · intro buf pos end_v flags maxC maxS maxF hshort
    dsimp only
    have hvi : macho_checked_macho_validate_into_typed buf pos end_v flags maxC maxS maxF mt =
        macho_checked_clear_short_meta_typed mt := by
      unfold macho_checked_macho_validate_into_typed
      simp only [hshort, ↓reduceDIte]
    refine ⟨hvi, ?_⟩
    rw [hvi]
    have hlen : aI64VecLenTyped (macho_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt := by
      unfold macho_checked_clear_short_meta_typed; dsimp only
      split
      · rfl
      · exact clear_short_meta_loop_len mt 0 (aI64VecLenTyped mt) hnn
    unfold macho_checked_macho_meta_rc_typed
    simp only [hlen, hshort, ↓reduceDIte]

/-- Theorem 4: Universal `meta-fail` and `macho-meta-new` hygiene: for `len mt >= 10`, `meta-fail`
    preserves length, writes `err` to slot `0` (`macho-meta-rc = err`), and resets all slots
    `1..9` to `-1`; `macho-meta-new` has length 10 with all slots `0..9` initialized to `-1`. -/
theorem meta_fail_clears_slots_1_to_9 (mt : List Int) (err : Int)
    (hlen : aI64VecLenTyped mt ≥ 10) :
    aI64VecLenTyped (macho_checked_meta_fail_typed mt err) = aI64VecLenTyped mt ∧
    macho_checked_macho_meta_rc_typed (macho_checked_meta_fail_typed mt err) = err ∧
    aI64VecRefTyped (macho_checked_meta_fail_typed mt err) 0 = err ∧
    (∀ j : Int, 1 ≤ j → j ≤ 9 →
      aI64VecRefTyped (macho_checked_meta_fail_typed mt err) j = -1) ∧
    aI64VecLenTyped macho_checked_macho_meta_new_typed = 10 ∧
    macho_checked_macho_meta_rc_typed macho_checked_macho_meta_new_typed = -1 := by
  have hmlen : aI64VecLenTyped (macho_checked_meta_fail_typed mt err) = aI64VecLenTyped mt :=
    meta_write_len mt err (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)
  have hslots := meta_write_slot mt err (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) hlen
  refine ⟨hmlen, ?_, hslots.1, ?_, by decide, by decide⟩
  · unfold macho_checked_macho_meta_rc_typed
    simp only [hmlen, show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by omega)]
    exact hslots.1
  · intro j hj1 hj9
    rcases hslots with ⟨_, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Theorem 5: Bad-args rejection `-1` covering EVERY argument and cap check (`pos`/`end` bounds,
    invalid `flags`, `max-ncmds` outside `1..4096`, `max-nsects` outside `1..4096`,
    `max-fat-arches` outside `1..16`). -/
theorem macho_validate_bad_args_rc_neg1 (buf : List Int) (pos end_v flags maxC maxS maxF : Int)
    (mt : List Int) (hlen : aI64VecLenTyped mt ≥ 10)
    (hbad : macho_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = false ∨
            macho_checked_macho_flags_valid_p_typed flags = false ∨
            maxC < 1 ∨ maxC > 4096 ∨ maxS < 1 ∨ maxS > 4096 ∨ maxF < 1 ∨ maxF > 16) :
    macho_checked_macho_validate_into_typed buf pos end_v flags maxC maxS maxF mt =
      macho_checked_meta_fail_typed mt (-1) ∧
    macho_checked_macho_validate_typed buf pos end_v flags maxC maxS maxF = -1 ∧
    macho_checked_macho_valid_p_typed buf pos end_v flags maxC maxS maxF = false := by
  have hcond :
      (if _h : (!(macho_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v)) then true
       else if _h : (!(macho_checked_macho_flags_valid_p_typed flags)) then true
       else if _h : maxC < 1 then true
       else if _h : maxC > 4096 then true
       else if _h : maxS < 1 then true
       else if _h : maxS > 4096 then true
       else if _h : maxF < 1 then true
       else decide (maxF > 16)) = true := by
    rcases hbad with h | h | h | h | h | h | h | h
    · simp only [h, Bool.not_false, ↓reduceDIte]
    · apply dite_true_or; simp only [h, Bool.not_false, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [decide_eq_true_eq]; exact h
  have hv : macho_checked_macho_validate_typed buf pos end_v flags maxC maxS maxF = -1 := by
    unfold macho_checked_macho_validate_typed
    simp only [hcond, ↓reduceDIte]
  refine ⟨?_, hv, ?_⟩
  · unfold macho_checked_macho_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte, hcond]
  · unfold macho_checked_macho_valid_p_typed
    rw [hv]; decide

/-- Theorem 6: Truncation & magic rejection `-2`, including `< 8 B` truncation, `FAT_MAGIC`
    rejected when `FLAG-ALLOW-FAT` (bit 1) is unset, unknown magic, and `< 32 B` Mach-O 64
    slice truncation. -/
theorem macho_validate_magic_and_truncation_rc_neg2
    (buf : List Int) (pos end_v flags maxC maxS maxF : Int) (mt : List Int)
    (hlen : aI64VecLenTyped mt ≥ 10)
    (hb : macho_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true)
    (hfl : macho_checked_macho_flags_valid_p_typed flags = true)
    (hc : 1 ≤ maxC ∧ maxC ≤ 4096) (hs : 1 ≤ maxS ∧ maxS ≤ 4096)
    (hf : 1 ≤ maxF ∧ maxF ≤ 16)
    (hbad : end_v - pos < 8 ∨
            (macho_checked_is_fat_magic_p_typed buf pos = true ∧
             macho_checked_flag_set_p_typed flags 1 = false) ∨
            (macho_checked_is_fat_magic_p_typed buf pos = false ∧
             macho_checked_is_macho64_le_p_typed buf pos = false ∧
             macho_checked_is_macho64_be_p_typed buf pos = false) ∨
            (macho_checked_is_fat_magic_p_typed buf pos = false ∧
             (macho_checked_is_macho64_le_p_typed buf pos = true ∨
              macho_checked_is_macho64_be_p_typed buf pos = true) ∧
             end_v - pos < 32)) :
    macho_checked_macho_validate_into_typed buf pos end_v flags maxC maxS maxF mt =
      macho_checked_meta_fail_typed mt (-2) := by
  unfold macho_checked_macho_validate_into_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte,
             hb, hfl, Bool.not_true, Bool.false_eq_true,
             show ¬ (maxC < 1) by omega, show ¬ (maxC > 4096) by omega,
             show ¬ (maxS < 1) by omega, show ¬ (maxS > 4096) by omega,
             show ¬ (maxF < 1) by omega, show ¬ (maxF > 16) by omega,
             decide_false]
  rcases hbad with h8 | ⟨hfat, hnofat⟩ | ⟨hfat, hle, hbe⟩ | ⟨hfat, hmag, h32⟩
  · simp only [h8, ↓reduceDIte]
  · by_cases h8 : end_v - pos < 8
    · simp only [h8, ↓reduceDIte]
    · simp only [h8, ↓reduceDIte, hfat, hnofat, Bool.false_eq_true]
  · by_cases h8 : end_v - pos < 8
    · simp only [h8, ↓reduceDIte]
    · simp only [h8, ↓reduceDIte, hfat, hle, hbe, Bool.false_eq_true]
  · by_cases h8 : end_v - pos < 8
    · simp only [h8, ↓reduceDIte]
    · have hcond : (if _h : macho_checked_is_macho64_le_p_typed buf pos = true then true
                    else macho_checked_is_macho64_be_p_typed buf pos) = true := by
        rcases hmag with hle | hbe
        · simp only [hle, ↓reduceDIte]
        · by_cases hle : macho_checked_is_macho64_le_p_typed buf pos = true
          · simp only [hle, ↓reduceDIte]
          · simp only [Bool.eq_false_iff.mpr hle, Bool.false_eq_true, ↓reduceDIte, hbe]
      simp only [h8, ↓reduceDIte, hfat, Bool.false_eq_true, hcond]
      unfold macho_checked_validate_macho64_slice_typed
      simp only [h32, ↓reduceDIte]

/-! ## Section 3: Universal Fat Header, Alignment & Overlap Proofs (`-3`) -/

/-- Theorem 7: Universal Fat header and arch-entry bounds (`-3`): `nfat <= 0`, `nfat > max-fat-arches`,
    arch table exceeding `avail`, `align > 30`, `off < hdr_end`, `sz < 32`, slice OOB, or
    unaligned `off % 2^align != 0`. -/
theorem macho_fat_header_bounds_rc_neg3
    (buf : List Int) (pos avail flags maxC maxS maxF : Int) (mt : List Int) :
    (let nfat := macho_checked_read_u32_typed buf (pos + 4) true
     (nfat ≤ 0 ∨ nfat > maxF ∨ 8 + 20 * nfat > avail) →
     macho_checked_validate_fat_typed buf pos avail flags maxC maxS maxF mt =
       macho_checked_meta_fail_typed mt (-3)) ∧
    (∀ (hdr_end i rem_j : Int),
      let ei := pos + (8 + 20 * i)
      let off := macho_checked_read_u32_typed buf (ei + 8) true
      let sz := macho_checked_read_u32_typed buf (ei + 12) true
      let aln := macho_checked_read_u32_typed buf (ei + 16) true
      let p2 := macho_checked_pow2_u32_typed aln
      (aln < 0 ∨ aln > 30 ∨ off < hdr_end ∨ sz < 32 ∨
       macho_checked_span_in_slice_p_typed off sz avail = false ∨
       p2 ≤ 0 ∨ Int.fmod off p2 ≠ 0) →
      macho_checked_fat_check_one_arch_typed buf pos avail hdr_end i rem_j = -3) := by
  constructor
  · dsimp only
    intro hbad
    unfold macho_checked_validate_fat_typed
    rcases hbad with hle | hgt | hhdr
    · simp only [show ((decide (macho_checked_read_u32_typed buf (pos + 4) true ≤ 0)) ||
                       (decide (macho_checked_read_u32_typed buf (pos + 4) true > maxF))) = true by
                   simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl hle, ↓reduceDIte]
    · simp only [show ((decide (macho_checked_read_u32_typed buf (pos + 4) true ≤ 0)) ||
                       (decide (macho_checked_read_u32_typed buf (pos + 4) true > maxF))) = true by
                   simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hgt, ↓reduceDIte]
    · by_cases hnf : ((decide (macho_checked_read_u32_typed buf (pos + 4) true ≤ 0)) ||
                      (decide (macho_checked_read_u32_typed buf (pos + 4) true > maxF))) = true
      · simp only [hnf, ↓reduceDIte]
      · simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceDIte, hhdr]
  · intro hdr_end i rem_j
    dsimp only
    intro hbad
    unfold macho_checked_fat_check_one_arch_typed
    have hfirst :
        (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true < 0 ∨
         macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true > 30 ∨
         macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true < hdr_end ∨
         macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 12) true < 32 ∨
         macho_checked_span_in_slice_p_typed
           (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true)
           (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 12) true) avail = false) →
        (if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true < 0 then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true > 30 then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true < hdr_end then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 12) true < 32 then true
         else !macho_checked_span_in_slice_p_typed
                (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true)
                (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 12) true) avail) = true := by
      rintro (h | h | h | h | h)
      · simp only [h, ↓reduceDIte]
      · apply dite_true_or; simp only [h, ↓reduceDIte]
      · apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
      · apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
      · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, Bool.not_false]
    rcases hbad with h | h | h | h | h | h | h
    · simp only [hfirst (Or.inl h), ↓reduceDIte]
    · simp only [hfirst (Or.inr (Or.inl h)), ↓reduceDIte]
    · simp only [hfirst (Or.inr (Or.inr (Or.inl h))), ↓reduceDIte]
    · simp only [hfirst (Or.inr (Or.inr (Or.inr (Or.inl h)))), ↓reduceDIte]
    · simp only [hfirst (Or.inr (Or.inr (Or.inr (Or.inr h)))), ↓reduceDIte]
    · by_cases hc1 : (if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true < 0 then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true > 30 then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true < hdr_end then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 12) true < 32 then true
         else !macho_checked_span_in_slice_p_typed
                (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true)
                (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 12) true) avail) = true
      · simp only [hc1, ↓reduceDIte]
      · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceDIte, h]
    · by_cases hc1 : (if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true < 0 then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true > 30 then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true < hdr_end then true
         else if _h : macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 12) true < 32 then true
         else !macho_checked_span_in_slice_p_typed
                (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true)
                (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 12) true) avail) = true
      · simp only [hc1, ↓reduceDIte]
      · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceDIte]
        by_cases hc2 : macho_checked_pow2_u32_typed (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true) ≤ 0
        · simp only [hc2, ↓reduceDIte]
        · simp only [hc2, ↓reduceDIte,
                     show (!decide (Int.fmod (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true)
                           (macho_checked_pow2_u32_typed (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 16) true)) = 0)) = true by
                       simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact h]

/-- Theorem 8: Universal pairwise Fat slice non-overlap (`-3`), `(cputype, cpusubtype)`
    uniqueness (`-4`), and outer-vs-inner `(cputype, cpusubtype)` consistency (`-4`):
    `fat-overlap-inner` returns `0`, `-3`, or `-4`, and returns `0` iff EVERY subsequent arch
    entry `j + k` (`0 <= k < rem`) is BOTH non-overlapping with `(off_i, sz_i)` AND has a
    distinct `(cputype, cpusubtype)` from `(cpu_i, sub_i)`; and `fat-validate-slices-loop`
    rejects outer-vs-inner `(cputype, cpusubtype)` mismatch with `-4`. -/
theorem macho_fat_overlap_soundness_rc_neg3
    (buf : List Int) (pos cpu_i sub_i off_i sz_i j rem : Int) (hrem : rem ≥ 0) :
    (macho_checked_fat_overlap_inner_typed buf pos cpu_i sub_i off_i sz_i j rem hrem = 0 ∨
     macho_checked_fat_overlap_inner_typed buf pos cpu_i sub_i off_i sz_i j rem hrem = -3 ∨
     macho_checked_fat_overlap_inner_typed buf pos cpu_i sub_i off_i sz_i j rem hrem = -4) ∧
    (macho_checked_fat_overlap_inner_typed buf pos cpu_i sub_i off_i sz_i j rem hrem = 0 ↔
      ∀ k : Int, 0 ≤ k → k < rem →
        let ek := pos + (8 + 20 * (j + k))
        macho_checked_ranges_overlap_p_typed off_i sz_i
          (macho_checked_read_u32_typed buf (ek + 8) true)
          (macho_checked_read_u32_typed buf (ek + 12) true) = false ∧
        ¬ (cpu_i = macho_checked_read_u32_typed buf ek true ∧
           sub_i = macho_checked_read_u32_typed buf (ek + 4) true)) ∧
    (∀ (avail flags maxC maxS nfat i cpu0 ft0 mhf0 tc ts tsc tf : Int) (mt : List Int),
      rem > 0 →
      let ei := pos + (8 + 20 * i)
      let fcpu := macho_checked_read_u32_typed buf ei true
      let fsub := macho_checked_read_u32_typed buf (ei + 4) true
      let off := macho_checked_read_u32_typed buf (ei + 8) true
      let sz := macho_checked_read_u32_typed buf (ei + 12) true
      let sp := pos + off
      let m1 := macho_checked_validate_macho64_slice_typed buf sp sz flags maxC maxS mt
      let sbe := macho_checked_is_macho64_be_p_typed buf sp
      let scpu := macho_checked_read_u32_typed buf (sp + 4) sbe
      let ssub := macho_checked_read_u32_typed buf (sp + 8) sbe
      ¬ (macho_checked_get_i64_typed m1 0 < 0) →
      (fcpu ≠ scpu ∨ fsub ≠ ssub) →
      macho_checked_fat_validate_slices_loop_typed buf pos avail flags maxC maxS nfat
        i cpu0 ft0 mhf0 tc ts tsc tf mt rem hrem = macho_checked_meta_fail_typed m1 (-4)) := by
  refine ⟨?_, ?_, ?_⟩
  · fun_induction macho_checked_fat_overlap_inner_typed buf pos cpu_i sub_i off_i sz_i j rem hrem
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · assumption
  · fun_induction macho_checked_fat_overlap_inner_typed buf pos cpu_i sub_i off_i sz_i j rem hrem
    · exact ⟨fun _ k hk0 hk1 => by omega, fun _ => rfl⟩
    · rename_i j1 rem1 hrem1 hpos hov
      refine ⟨fun h => by omega, fun hall => ?_⟩
      have h0 := (hall 0 (by omega) (by omega)).1
      simp only [Int.add_zero] at h0
      rw [hov] at h0
      exact Bool.noConfusion h0
    · rename_i j1 rem1 hrem1 hpos hnov hdup
      refine ⟨fun h => by omega, fun hall => ?_⟩
      have h0 := (hall 0 (by omega) (by omega)).2
      simp only [Int.add_zero] at h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdup
      exact False.elim (h0 hdup)
    · rename_i j1 rem1 hrem1 hpos hnov hndup ih
      rw [ih]
      constructor
      · intro hall k hk0 hk1
        by_cases hk : k = 0
        · subst hk; simp only [Int.add_zero]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hndup
          exact ⟨Bool.eq_false_iff.mpr hnov, hndup⟩
        · have hsub := hall (k - 1) (by omega) (by omega)
          simpa only [show ∀ a : Int, a + 1 + (k - 1) = a + k by intro a; omega] using hsub
      · intro hall k hk0 hk1
        have hsub := hall (k + 1) (by omega) (by omega)
        simpa only [show ∀ a : Int, a + (k + 1) = a + 1 + k by intro a; omega] using hsub
  · intro avail flags maxC maxS nfat i cpu0 ft0 mhf0 tc ts tsc tf mt hpos
    dsimp only
    intro hrc hmis
    rw [macho_checked_fat_validate_slices_loop_typed]
    simp only [show ¬ (rem ≤ 0) by omega, hrc, ↓reduceDIte]
    have hbad :
        ((!decide (macho_checked_read_u32_typed buf (pos + (8 + 20 * i)) true =
            macho_checked_read_u32_typed buf
              (pos + macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true + 4)
              (macho_checked_is_macho64_be_p_typed buf
                (pos + macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true)))) ||
         (!decide (macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 4) true =
            macho_checked_read_u32_typed buf
              (pos + macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true + 8)
              (macho_checked_is_macho64_be_p_typed buf
                (pos + macho_checked_read_u32_typed buf (pos + (8 + 20 * i) + 8) true))))) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact hmis
    simp only [hbad, ↓reduceDIte]

/-! ## Section 4: Mach-O 64 Header (`-4`), PIE (`-9`), Load Commands (`-5`), Segments/Sections (`-6`, `-8`, `-10`) & Aux (`-7`, `-11`) -/

/-- Theorem 9: Mach-O 64 header validation (`-4`): rejects invalid `filetype` (outside `1..12`),
    non-zero `reserved`, negative or over-cap `ncmds`, `sizeofcmds > slice_len - 32`, unaligned
    `sizeofcmds % 8 != 0`, or disallowed `cputype` under `FLAG-REQUIRE-AARCH64-OR-X64`. -/
theorem macho_header_validation_rc_neg4
    (buf : List Int) (pos slice_len flags maxC maxS : Int) (mt : List Int)
    (h32 : ¬ (slice_len < 32))
    (hmag : macho_checked_is_macho64_le_p_typed buf pos = true ∨
            macho_checked_is_macho64_be_p_typed buf pos = true)
    (hbad : let be := macho_checked_is_macho64_be_p_typed buf pos
            let cputype := macho_checked_read_u32_typed buf (pos + 4) be
            let filetype := macho_checked_read_u32_typed buf (pos + 12) be
            let ncmds := macho_checked_read_u32_typed buf (pos + 16) be
            let sizeofcmds := macho_checked_read_u32_typed buf (pos + 20) be
            let reserved := macho_checked_read_u32_typed buf (pos + 28) be
            filetype < 1 ∨ filetype > 12 ∨ reserved ≠ 0 ∨ ncmds < 0 ∨ ncmds > maxC ∨
            sizeofcmds > slice_len - 32 ∨ Int.fmod sizeofcmds 8 ≠ 0 ∨
            macho_checked_cputype_allowed_p_typed cputype flags = false) :
    macho_checked_validate_macho64_slice_typed buf pos slice_len flags maxC maxS mt =
      macho_checked_meta_fail_typed mt (-4) := by
  have hnotbadmag :
      (if _h : (!macho_checked_is_macho64_le_p_typed buf pos) = true then
         !macho_checked_is_macho64_be_p_typed buf pos
       else false) = false := by
    rcases hmag with hle | hbe
    · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    · by_cases hle : macho_checked_is_macho64_le_p_typed buf pos = true
      · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      · simp only [Bool.eq_false_iff.mpr hle, Bool.not_false, ↓reduceDIte, hbe, Bool.not_true]
  unfold macho_checked_validate_macho64_slice_typed
  simp only [h32, ↓reduceDIte, hnotbadmag, Bool.false_eq_true]
  have hhdr :
      (if _h : macho_checked_read_u32_typed buf (pos + 12) (macho_checked_is_macho64_be_p_typed buf pos) < 1 then true
       else if _h : macho_checked_read_u32_typed buf (pos + 12) (macho_checked_is_macho64_be_p_typed buf pos) > 12 then true
       else if _h : (!decide (macho_checked_read_u32_typed buf (pos + 28) (macho_checked_is_macho64_be_p_typed buf pos) = 0)) = true then true
       else if _h : macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos) < 0 then true
       else if _h : macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos) > maxC then true
       else if _h : macho_checked_read_u32_typed buf (pos + 20) (macho_checked_is_macho64_be_p_typed buf pos) > slice_len - 32 then true
       else if _h : (!decide (Int.fmod (macho_checked_read_u32_typed buf (pos + 20) (macho_checked_is_macho64_be_p_typed buf pos)) 8 = 0)) = true then true
       else !macho_checked_cputype_allowed_p_typed
              (macho_checked_read_u32_typed buf (pos + 4) (macho_checked_is_macho64_be_p_typed buf pos)) flags) = true := by
    dsimp only at hbad
    rcases hbad with h | h | h | h | h | h | h | h
    · simp only [h, ↓reduceDIte]
    · apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or
      simp only [show (!decide (macho_checked_read_u32_typed buf (pos + 28) (macho_checked_is_macho64_be_p_typed buf pos) = 0)) = true by
                   simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or
      simp only [show (!decide (Int.fmod (macho_checked_read_u32_typed buf (pos + 20) (macho_checked_is_macho64_be_p_typed buf pos)) 8 = 0)) = true by
                   simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact h, ↓reduceDIte]
    · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or
      simp only [h, Bool.not_false]
  simp only [hhdr, ↓reduceDIte]

/-- Theorem 10: PIE policy enforcement (`-9`, `FLAG-REQUIRE-PIE` bit 4): when header checks pass
    and `filetype = 2` (`MH_EXECUTE`) lacks `MH_PIE` (`0x200000`), `validate-macho64-slice` fails
    with `-9`. -/
theorem macho_pie_policy_rc_neg9
    (buf : List Int) (pos slice_len flags maxC maxS : Int) (mt : List Int)
    (h32 : ¬ (slice_len < 32))
    (hmag : macho_checked_is_macho64_le_p_typed buf pos = true ∨
            macho_checked_is_macho64_be_p_typed buf pos = true)
    (hft : macho_checked_read_u32_typed buf (pos + 12) (macho_checked_is_macho64_be_p_typed buf pos) = 2)
    (hres : macho_checked_read_u32_typed buf (pos + 28) (macho_checked_is_macho64_be_p_typed buf pos) = 0)
    (hnc0 : 0 ≤ macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos))
    (hnc1 : macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos) ≤ maxC)
    (hsz1 : macho_checked_read_u32_typed buf (pos + 20) (macho_checked_is_macho64_be_p_typed buf pos) ≤ slice_len - 32)
    (hsz8 : Int.fmod (macho_checked_read_u32_typed buf (pos + 20) (macho_checked_is_macho64_be_p_typed buf pos)) 8 = 0)
    (hcpu : macho_checked_cputype_allowed_p_typed
              (macho_checked_read_u32_typed buf (pos + 4) (macho_checked_is_macho64_be_p_typed buf pos)) flags = true)
    (hf4 : macho_checked_flag_set_p_typed flags 4 = true)
    (hnopie : macho_checked_pie_set_p_typed
                (macho_checked_read_u32_typed buf (pos + 24) (macho_checked_is_macho64_be_p_typed buf pos)) = false) :
    macho_checked_validate_macho64_slice_typed buf pos slice_len flags maxC maxS mt =
      macho_checked_meta_fail_typed mt (-9) := by
  have hnotbadmag :
      (if _h : (!macho_checked_is_macho64_le_p_typed buf pos) = true then
         !macho_checked_is_macho64_be_p_typed buf pos
       else false) = false := by
    rcases hmag with hle | hbe
    · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    · by_cases hle : macho_checked_is_macho64_le_p_typed buf pos = true
      · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      · simp only [Bool.eq_false_iff.mpr hle, Bool.not_false, ↓reduceDIte, hbe, Bool.not_true]
  unfold macho_checked_validate_macho64_slice_typed
  simp only [h32, ↓reduceDIte, hnotbadmag, Bool.false_eq_true]
  simp only [hft, hres, hsz8, hcpu, hf4, hnopie,
             show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
             show ¬ (macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos) < 0) by omega,
             show ¬ (macho_checked_read_u32_typed buf (pos + 16) (macho_checked_is_macho64_be_p_typed buf pos) > maxC) by omega,
             show ¬ (macho_checked_read_u32_typed buf (pos + 20) (macho_checked_is_macho64_be_p_typed buf pos) > slice_len - 32) by omega,
             decide_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceDIte]

/-- Theorem 11: Load command framing rejection (`-5`): trailing bytes at `rem = 0`, `< 8` remaining
    bytes when `rem > 0`, or `cmdsize < 8`, `cmdsize % 8 != 0`, or `cmdsize > rem_bytes`. -/
theorem macho_load_cmd_framing_rc_neg5
    (buf : List Int) (pos slice_len hdr_end : Int) (be : Bool)
    (flags cputype filetype ncmds mh_flags max_nsects cur rem_bytes nsegs nsects feats seen prev_vm prev_file : Int)
    (mt : List Int) (rem : Int) (hrem : rem ≥ 0)
    (hbad : (rem = 0 ∧ rem_bytes ≠ 0) ∨
            (rem > 0 ∧ rem_bytes < 8) ∨
            (rem > 0 ∧ rem_bytes ≥ 8 ∧
              let cmdsize := macho_checked_read_u32_typed buf (pos + cur + 4) be
              cmdsize < 8 ∨ Int.fmod cmdsize 8 ≠ 0 ∨ cmdsize > rem_bytes)) :
    macho_checked_scan_cmds_loop_typed buf pos slice_len hdr_end be flags cputype filetype ncmds mh_flags
      max_nsects cur rem_bytes nsegs nsects feats seen prev_vm prev_file mt rem hrem =
      macho_checked_meta_fail_typed mt (-5) := by
  rw [macho_checked_scan_cmds_loop_typed]
  rcases hbad with ⟨h0, hne⟩ | ⟨hpos, h8⟩ | ⟨hpos, h8, hcs⟩
  · simp only [show rem ≤ 0 by omega, ↓reduceDIte,
               show (!decide (rem_bytes = 0)) = true by simp [hne]]
  · simp only [show ¬ (rem ≤ 0) by omega, ↓reduceDIte, h8]
  · simp only [show ¬ (rem ≤ 0) by omega, show ¬ (rem_bytes < 8) by omega, ↓reduceDIte]
    dsimp only at hcs ⊢
    have hc : (((decide (macho_checked_read_u32_typed buf (pos + cur + 4) be < 8)) ||
                (!decide (Int.fmod (macho_checked_read_u32_typed buf (pos + cur + 4) be) 8 = 0))) ||
               (decide (macho_checked_read_u32_typed buf (pos + cur + 4) be > rem_bytes))) = true := by
      rcases hcs with h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
    simp only [hc, ↓reduceDIte]

/-- Theorem 12: `LC_SEGMENT_64` header, cap, `filesize <= vmsize`, 61-bit overflow, file-range
    & protection checks (`-6`). -/
theorem macho_segment64_bounds_prot_rc_neg6
    (buf : List Int) (pos slice_len : Int) (be : Bool)
    (flags cur cmdsize prev_vm prev_file max_nsects total_sects : Int)
    (hbad : cmdsize < 72 ∨
            let p := pos + cur
            let vmaddr := macho_checked_read_u64_at_typed buf (p + 24) be
            let vmsize := macho_checked_read_u64_at_typed buf (p + 32) be
            let fileoff := macho_checked_read_u64_at_typed buf (p + 40) be
            let filesize := macho_checked_read_u64_at_typed buf (p + 48) be
            let maxprot := macho_checked_read_u32_typed buf (p + 56) be
            let initprot := macho_checked_read_u32_typed buf (p + 60) be
            let nsects := macho_checked_read_u32_typed buf (p + 64) be
            nsects < 0 ∨ nsects > max_nsects ∨ nsects > max_nsects - total_sects ∨
            cmdsize ≠ 72 + 80 * nsects ∨
            vmaddr < 0 ∨ vmsize < 0 ∨ fileoff < 0 ∨ filesize < 0 ∨
            filesize > vmsize ∨
            vmsize > macho_checked_max_fixnum_typed - vmaddr ∨
            macho_checked_span_in_slice_p_typed fileoff filesize slice_len = false ∨
            maxprot > 7 ∨ initprot > 7 ∨ aFxAndInt initprot maxprot ≠ initprot) :
    macho_checked_validate_segment64_typed buf pos slice_len be flags cur cmdsize prev_vm prev_file
      max_nsects total_sects = -6 := by
  unfold macho_checked_validate_segment64_typed
  rcases hbad with h72 | hrest
  · simp only [h72, ↓reduceDIte]
  · by_cases h72 : cmdsize < 72
    · simp only [h72, ↓reduceDIte]
    · simp only [h72, ↓reduceDIte]
      dsimp only at hrest ⊢
      have hcond :
          (if _h : macho_checked_read_u32_typed buf (pos + cur + 64) be < 0 then true
           else if _h : macho_checked_read_u32_typed buf (pos + cur + 64) be > max_nsects then true
           else if _h : macho_checked_read_u32_typed buf (pos + cur + 64) be > max_nsects - total_sects then true
           else if _h : (!decide (cmdsize = 72 + 80 * macho_checked_read_u32_typed buf (pos + cur + 64) be)) = true then true
           else if _h : macho_checked_read_u64_at_typed buf (pos + cur + 24) be < 0 then true
           else if _h : macho_checked_read_u64_at_typed buf (pos + cur + 32) be < 0 then true
           else if _h : macho_checked_read_u64_at_typed buf (pos + cur + 40) be < 0 then true
           else if _h : macho_checked_read_u64_at_typed buf (pos + cur + 48) be < 0 then true
           else if _h : macho_checked_read_u64_at_typed buf (pos + cur + 48) be >
                          macho_checked_read_u64_at_typed buf (pos + cur + 32) be then true
           else if _h : macho_checked_read_u64_at_typed buf (pos + cur + 32) be >
                          macho_checked_max_fixnum_typed - macho_checked_read_u64_at_typed buf (pos + cur + 24) be then true
           else if _h : (!macho_checked_span_in_slice_p_typed
                          (macho_checked_read_u64_at_typed buf (pos + cur + 40) be)
                          (macho_checked_read_u64_at_typed buf (pos + cur + 48) be) slice_len) = true then true
           else if _h : macho_checked_read_u32_typed buf (pos + cur + 56) be > 7 then true
           else if _h : macho_checked_read_u32_typed buf (pos + cur + 60) be > 7 then true
           else !decide (aFxAndInt (macho_checked_read_u32_typed buf (pos + cur + 60) be)
                                   (macho_checked_read_u32_typed buf (pos + cur + 56) be) =
                         macho_checked_read_u32_typed buf (pos + cur + 60) be)) = true := by
        rcases hrest with h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · simp only [h, ↓reduceDIte]
        · apply dite_true_or; simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or
          simp only [show (!decide (cmdsize = 72 + 80 * macho_checked_read_u32_typed buf (pos + cur + 64) be)) = true by
                       simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or
          simp only [h, Bool.not_false, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or
          simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or
          simp only [h, ↓reduceDIte]
        · apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or; apply dite_true_or
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact h
      simp only [hcond, ↓reduceDIte]

/-- Theorem 13: Universal inductive `section_64` validator soundness (`-6`): `validate-sects-loop`
    returns `0` or `-6` always, and returns `0` -> EVERY section `0 <= k < rem` has non-negative
    60-bit `addr`/`sz` contained inside `[seg_vmaddr, seg_vmaddr + seg_vmsize]` and (when
    non-empty and not zerofill `S_ZEROFILL=1` / `S_GB_ZEROFILL=12` / `S_THREAD_LOCAL_ZEROFILL=18`)
    lies within both `[0, slice_len]` and `[fileoff, fileoff + filesize]`. -/
theorem macho_section64_bounds_rc_neg6
    (buf : List Int) (slice_len : Int) (be : Bool)
    (base seg_vmaddr seg_vmsize fileoff filesize rem : Int)
    (hrem : rem ≥ 0) :
    (macho_checked_zerofill_sect_p_typed 1 = true ∧
     macho_checked_zerofill_sect_p_typed 12 = true ∧
     macho_checked_zerofill_sect_p_typed 18 = true ∧
     macho_checked_zerofill_sect_p_typed 0 = false) ∧
    (macho_checked_validate_sects_loop_typed buf slice_len be base seg_vmaddr seg_vmsize fileoff filesize rem hrem = 0 ∨
     macho_checked_validate_sects_loop_typed buf slice_len be base seg_vmaddr seg_vmsize fileoff filesize rem hrem = -6) ∧
    (macho_checked_validate_sects_loop_typed buf slice_len be base seg_vmaddr seg_vmsize fileoff filesize rem hrem = 0 →
      ∀ k : Int, 0 ≤ k → k < rem →
        let bk := base + 80 * k
        let addr := macho_checked_read_u64_at_typed buf (bk + 32) be
        let sz := macho_checked_read_u64_at_typed buf (bk + 40) be
        let off := macho_checked_read_u32_typed buf (bk + 48) be
        let stype := aFxAndInt (macho_checked_read_u32_typed buf (bk + 64) be) 255
        0 ≤ addr ∧ 0 ≤ sz ∧
        seg_vmaddr ≤ addr ∧ addr ≤ seg_vmaddr + seg_vmsize ∧ sz ≤ seg_vmaddr + seg_vmsize - addr ∧
        (sz > 0 → stype ≠ 1 → stype ≠ 12 → stype ≠ 18 →
          macho_checked_span_in_slice_p_typed off sz slice_len = true ∧
          fileoff ≤ off ∧ off ≤ fileoff + filesize ∧ sz ≤ fileoff + filesize - off)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  fun_induction macho_checked_validate_sects_loop_typed buf slice_len be base seg_vmaddr seg_vmsize fileoff filesize rem hrem
  · refine ⟨Or.inl rfl, fun _ k hk0 hk1 => by omega⟩
  · refine ⟨Or.inr rfl, fun h => by omega⟩
  · refine ⟨Or.inr rfl, fun h => by omega⟩
  · rename_i base1 rem1 hrem1 hpos addr1 sz1 off1 sfl1 stype1 hvm hbad ih
    rcases ih with ⟨hdisj, hsound⟩
    refine ⟨hdisj, fun hok k hk0 hk1 => ?_⟩
    by_cases hk : k = 0
    · subst hk
      dsimp only
      simp only [Int.mul_zero, Int.add_zero]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hvm
      rcases hvm with ⟨⟨⟨⟨ha0, hsz0⟩, hlo⟩, hhi⟩, hfit⟩
      refine ⟨by omega, by omega, by omega, by omega, by omega, fun hsz hst1 hst12 hst18 => ?_⟩
      have hsz' : sz1 > 0 := hsz
      have hnz : (!macho_checked_zerofill_sect_p_typed stype1) = true := by
        unfold macho_checked_zerofill_sect_p_typed
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨hst1, hst12⟩, hst18⟩
      simp only [hsz', hnz, ↓reduceDIte,
                 Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hbad
      rcases hbad with ⟨⟨⟨hsp, hoff1⟩, hoff2⟩, hsz2⟩
      exact ⟨Bool.not_eq_false _ |>.mp hsp, by omega, by omega, by omega⟩
    · have hsub := hsound hok (k - 1) (by omega) (by omega)
      have heq : base1 + 80 + 80 * (k - 1) = base1 + 80 * k := by omega
      dsimp only at hsub ⊢
      rw [heq] at hsub
      exact hsub

/-- Theorem 14: W^X policy enforcement (`-8`, `FLAG-FORBID-WX` bit 2): exact `wx-prot?`
    characterization and `-8` rejection in `validate-segment64` whenever `-6` checks pass,
    bit 2 is set, and either `initprot` or `maxprot` has both WRITE (`2`) and EXECUTE (`4`). -/
theorem macho_wx_policy_rc_neg8
    (buf : List Int) (pos slice_len : Int) (be : Bool)
    (flags cur cmdsize prev_vm prev_file max_nsects total_sects : Int) :
    (∀ prot : Int, macho_checked_wx_prot_p_typed prot = true ↔ aFxAndInt prot 6 = 6) ∧
    (macho_checked_wx_prot_p_typed 5 = false ∧
     macho_checked_wx_prot_p_typed 6 = true ∧
     macho_checked_wx_prot_p_typed 7 = true) ∧
    (let p := pos + cur
     let vmaddr := macho_checked_read_u64_at_typed buf (p + 24) be
     let vmsize := macho_checked_read_u64_at_typed buf (p + 32) be
     let fileoff := macho_checked_read_u64_at_typed buf (p + 40) be
     let filesize := macho_checked_read_u64_at_typed buf (p + 48) be
     let maxprot := macho_checked_read_u32_typed buf (p + 56) be
     let initprot := macho_checked_read_u32_typed buf (p + 60) be
     let nsects := macho_checked_read_u32_typed buf (p + 64) be
     ¬ (cmdsize < 72) →
     0 ≤ nsects → nsects ≤ max_nsects → nsects ≤ max_nsects - total_sects →
     cmdsize = 72 + 80 * nsects →
     0 ≤ vmaddr → 0 ≤ vmsize → 0 ≤ fileoff → 0 ≤ filesize →
     filesize ≤ vmsize →
     vmsize ≤ macho_checked_max_fixnum_typed - vmaddr →
     macho_checked_span_in_slice_p_typed fileoff filesize slice_len = true →
     maxprot ≤ 7 → initprot ≤ 7 → aFxAndInt initprot maxprot = initprot →
     macho_checked_flag_set_p_typed flags 2 = true →
     (macho_checked_wx_prot_p_typed initprot = true ∨ macho_checked_wx_prot_p_typed maxprot = true) →
     macho_checked_validate_segment64_typed buf pos slice_len be flags cur cmdsize prev_vm prev_file
       max_nsects total_sects = -8) := by
  refine ⟨fun prot => by unfold macho_checked_wx_prot_p_typed; simp,
          ⟨by decide, by decide, by decide⟩, ?_⟩
  dsimp only
  intro h72 hn0 hn1 hn2 hcs hvm0 hvms0 hfo0 hfs0 hfsle hvmo hsp hmp hip hand hf2 hwx
  unfold macho_checked_validate_segment64_typed
  simp only [h72, ↓reduceDIte]
  simp only [show ¬ (macho_checked_read_u32_typed buf (pos + cur + 64) be < 0) by omega,
             show ¬ (macho_checked_read_u32_typed buf (pos + cur + 64) be > max_nsects) by omega,
             show ¬ (macho_checked_read_u32_typed buf (pos + cur + 64) be > max_nsects - total_sects) by omega,
             hcs, decide_true, Bool.not_true, Bool.false_eq_true,
             show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 24) be < 0) by omega,
             show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 32) be < 0) by omega,
             show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 40) be < 0) by omega,
             show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 48) be < 0) by omega,
             show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 48) be >
                     macho_checked_read_u64_at_typed buf (pos + cur + 32) be) by omega,
             show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 32) be >
                     macho_checked_max_fixnum_typed - macho_checked_read_u64_at_typed buf (pos + cur + 24) be) by omega,
             hsp,
             show ¬ (macho_checked_read_u32_typed buf (pos + cur + 56) be > 7) by omega,
             show ¬ (macho_checked_read_u32_typed buf (pos + cur + 60) be > 7) by omega,
             hand, hf2, ↓reduceDIte]
  rcases hwx with hi | hm
  · simp only [hi, ↓reduceDIte]
  · by_cases hi : macho_checked_wx_prot_p_typed (macho_checked_read_u32_typed buf (pos + cur + 60) be) = true
    · simp only [hi, ↓reduceDIte]
    · simp only [Bool.eq_false_iff.mpr hi, Bool.false_eq_true, ↓reduceDIte, hm]

/-- Theorem 15: Single-pass O(ncmds) monotonic `LC_SEGMENT_64` virtual & file non-overlap
    soundness (`-10`): (1) `validate-segment64` rejects with `-10` whenever `-6`/`-8`/section
    checks pass and either `(vmsize > 0 ∧ vmaddr < prev_vm)` OR `(filesize > 0 ∧ fileoff < prev_file)`;
    (2) any sequence of ranges obeying single-pass monotonicity (`start_k >= prev_end_k` when
    `size_k > 0`, updating `prev_end_{k+1} = start_k + size_k`) is pairwise disjoint across ALL
    prior segments `j < k`. -/
theorem macho_segment_overlap_soundness_rc_neg10
    (buf : List Int) (pos slice_len : Int) (be : Bool)
    (flags cur cmdsize prev_vm prev_file max_nsects total_sects : Int) :
    (let p := pos + cur
     let vmaddr := macho_checked_read_u64_at_typed buf (p + 24) be
     let vmsize := macho_checked_read_u64_at_typed buf (p + 32) be
     let fileoff := macho_checked_read_u64_at_typed buf (p + 40) be
     let filesize := macho_checked_read_u64_at_typed buf (p + 48) be
     let maxprot := macho_checked_read_u32_typed buf (p + 56) be
     let initprot := macho_checked_read_u32_typed buf (p + 60) be
     let nsects := macho_checked_read_u32_typed buf (p + 64) be
     ¬ (cmdsize < 72) →
     ∀ (hn0 : 0 ≤ nsects), nsects ≤ max_nsects → nsects ≤ max_nsects - total_sects →
     cmdsize = 72 + 80 * nsects →
     0 ≤ vmaddr → 0 ≤ vmsize → 0 ≤ fileoff → 0 ≤ filesize →
     filesize ≤ vmsize →
     vmsize ≤ macho_checked_max_fixnum_typed - vmaddr →
     macho_checked_span_in_slice_p_typed fileoff filesize slice_len = true →
     maxprot ≤ 7 → initprot ≤ 7 → aFxAndInt initprot maxprot = initprot →
     (macho_checked_flag_set_p_typed flags 2 = false ∨
       (macho_checked_wx_prot_p_typed initprot = false ∧ macho_checked_wx_prot_p_typed maxprot = false)) →
     macho_checked_validate_sects_loop_typed buf slice_len be (p + 72) vmaddr vmsize fileoff filesize nsects (by omega) = 0 →
     ((vmsize > 0 ∧ vmaddr < prev_vm) ∨ (filesize > 0 ∧ fileoff < prev_file)) →
     macho_checked_validate_segment64_typed buf pos slice_len be flags cur cmdsize prev_vm prev_file
       max_nsects total_sects = -10) ∧
    (∀ (starts sizes ends : Nat → Int),
      ends 0 = 0 →
      (∀ k, sizes k ≥ 0) →
      (∀ k, sizes k > 0 → starts k ≥ ends k) →
      (∀ k, ends (k + 1) = if sizes k > 0 then starts k + sizes k else ends k) →
      ∀ j k, j < k → sizes j > 0 → sizes k > 0 →
        macho_checked_ranges_overlap_p_typed (starts j) (sizes j) (starts k) (sizes k) = false) := by
  constructor
  · dsimp only
    intro h72 hn0 hn1 hn2 hcs hvm0 hvms0 hfo0 hfs0 hfsle hvmo hsp hmp hip hand hwx hsects hov
    unfold macho_checked_validate_segment64_typed
    simp only [h72, ↓reduceDIte]
    simp only [show ¬ (macho_checked_read_u32_typed buf (pos + cur + 64) be < 0) by omega,
               show ¬ (macho_checked_read_u32_typed buf (pos + cur + 64) be > max_nsects) by omega,
               show ¬ (macho_checked_read_u32_typed buf (pos + cur + 64) be > max_nsects - total_sects) by omega,
               hcs, decide_true, Bool.not_true, Bool.false_eq_true,
               show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 24) be < 0) by omega,
               show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 32) be < 0) by omega,
               show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 40) be < 0) by omega,
               show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 48) be < 0) by omega,
               show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 48) be >
                       macho_checked_read_u64_at_typed buf (pos + cur + 32) be) by omega,
               show ¬ (macho_checked_read_u64_at_typed buf (pos + cur + 32) be >
                       macho_checked_max_fixnum_typed - macho_checked_read_u64_at_typed buf (pos + cur + 24) be) by omega,
               hsp,
               show ¬ (macho_checked_read_u32_typed buf (pos + cur + 56) be > 7) by omega,
               show ¬ (macho_checked_read_u32_typed buf (pos + cur + 60) be > 7) by omega,
               hand, ↓reduceDIte]
    have hnowx :
        (if _h : macho_checked_flag_set_p_typed flags 2 = true then
          if _h : macho_checked_wx_prot_p_typed (macho_checked_read_u32_typed buf (pos + cur + 60) be) = true then true
          else macho_checked_wx_prot_p_typed (macho_checked_read_u32_typed buf (pos + cur + 56) be)
         else false) = false := by
      rcases hwx with hf2 | ⟨hi, hm⟩
      · simp only [hf2, Bool.false_eq_true, ↓reduceDIte]
      · by_cases hf2 : macho_checked_flag_set_p_typed flags 2 = true
        · simp only [hf2, hi, hm, Bool.false_eq_true, ↓reduceDIte]
        · simp only [hf2, Bool.false_eq_true, ↓reduceDIte]
    simp only [hnowx, Bool.false_eq_true, ↓reduceDIte, hsects, show ¬ ((0 : Int) < 0) by omega]
    have hmo :
        (((decide (macho_checked_read_u64_at_typed buf (pos + cur + 32) be > 0)) &&
          (decide (macho_checked_read_u64_at_typed buf (pos + cur + 24) be < prev_vm))) ||
         ((decide (macho_checked_read_u64_at_typed buf (pos + cur + 48) be > 0)) &&
          (decide (macho_checked_read_u64_at_typed buf (pos + cur + 40) be < prev_file)))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact hov
    simp only [hmo, ↓reduceDIte]
  · intro starts sizes ends h0 hsz hge hstep j k hjk hszj hszk
    have hmono : ∀ a b, a ≤ b → ends a ≤ ends b := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; exact Int.le_refl _
      | succ b ih =>
        by_cases hEq : a = b + 1
        · subst hEq; exact Int.le_refl _
        · have hle : a ≤ b := by omega
          have h1 := ih hle
          have h2 : ends b ≤ ends (b + 1) := by
            rw [hstep b]
            split
            · rename_i hpos; have := hge b hpos; omega
            · exact Int.le_refl _
          omega
    have hj1 : ends (j + 1) = starts j + sizes j := by
      rw [hstep j]; simp only [hszj, ↓reduceIte]
    have hle : ends (j + 1) ≤ ends k := hmono (j + 1) k (by omega)
    have hsk : starts k ≥ ends k := hge k hszk
    unfold macho_checked_ranges_overlap_p_typed
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

private def cmdCursor (buf : List Int) (pos : Int) (be : Bool) (cur : Int) : Nat → Int
  | 0 => cur
  | k + 1 =>
    let cmdsize := macho_checked_read_u32_typed buf (pos + cur + 4) be
    cmdCursor buf pos be (cur + cmdsize) k

private def scanVmWatermark (buf : List Int) (pos : Int) (be : Bool) (cur prev_vm : Int) : Nat → Int
  | 0 => prev_vm
  | k + 1 =>
    let p := pos + cur
    let cmd := macho_checked_read_u32_typed buf p be
    let cmdsize := macho_checked_read_u32_typed buf (p + 4) be
    let next_vm :=
      if cmd = 25 then
        let vmaddr := macho_checked_read_u64_at_typed buf (p + 24) be
        let vmsize := macho_checked_read_u64_at_typed buf (p + 32) be
        if vmsize > 0 then vmaddr + vmsize else prev_vm
      else prev_vm
    scanVmWatermark buf pos be (cur + cmdsize) next_vm k

private def scanFileWatermark (buf : List Int) (pos : Int) (be : Bool) (cur prev_file : Int) : Nat → Int
  | 0 => prev_file
  | k + 1 =>
    let p := pos + cur
    let cmd := macho_checked_read_u32_typed buf p be
    let cmdsize := macho_checked_read_u32_typed buf (p + 4) be
    let next_file :=
      if cmd = 25 then
        let fileoff := macho_checked_read_u64_at_typed buf (p + 40) be
        let filesize := macho_checked_read_u64_at_typed buf (p + 48) be
        if filesize > 0 then fileoff + filesize else prev_file
      else prev_file
    scanFileWatermark buf pos be (cur + cmdsize) next_file k

private theorem scanVmWatermark_succ (buf : List Int) (pos : Int) (be : Bool) :
    ∀ (k : Nat) (cur prev_vm : Int),
      scanVmWatermark buf pos be cur prev_vm (k + 1) =
        let p := pos + cmdCursor buf pos be cur k
        let cmd := macho_checked_read_u32_typed buf p be
        let vmaddr := macho_checked_read_u64_at_typed buf (p + 24) be
        let vmsize := macho_checked_read_u64_at_typed buf (p + 32) be
        if cmd = 25 then
          if vmsize > 0 then vmaddr + vmsize else scanVmWatermark buf pos be cur prev_vm k
        else scanVmWatermark buf pos be cur prev_vm k := by
  intro k
  induction k with
  | zero =>
    intro cur prev_vm
    rfl
  | succ k ih =>
    intro cur prev_vm
    dsimp only [scanVmWatermark, cmdCursor]
    exact ih _ _

private theorem scanFileWatermark_succ (buf : List Int) (pos : Int) (be : Bool) :
    ∀ (k : Nat) (cur prev_file : Int),
      scanFileWatermark buf pos be cur prev_file (k + 1) =
        let p := pos + cmdCursor buf pos be cur k
        let cmd := macho_checked_read_u32_typed buf p be
        let fileoff := macho_checked_read_u64_at_typed buf (p + 40) be
        let filesize := macho_checked_read_u64_at_typed buf (p + 48) be
        if cmd = 25 then
          if filesize > 0 then fileoff + filesize else scanFileWatermark buf pos be cur prev_file k
        else scanFileWatermark buf pos be cur prev_file k := by
  intro k
  induction k with
  | zero =>
    intro cur prev_file
    rfl
  | succ k ih =>
    intro cur prev_file
    dsimp only [scanFileWatermark, cmdCursor]
    exact ih _ _

private theorem dite_lt_zero {P : Prop} [Decidable P] {a : P → Int} {b : ¬P → Int}
    (ha : ∀ h, a h < 0) (hb : ∀ h, b h < 0) :
    (if h : P then a h else b h) < 0 := by
  by_cases hp : P
  · rw [dite_eq_left hp]; exact ha hp
  · rw [dite_eq_right hp]; exact hb hp

private theorem validate_segment64_nonneg_bounds
    (buf : List Int) (pos slice_len : Int) (be : Bool)
    (flags cur cmdsize prev_vm prev_file max_nsects total_sects : Int)
    (hok : ¬ (macho_checked_validate_segment64_typed buf pos slice_len be flags cur cmdsize
      prev_vm prev_file max_nsects total_sects < 0)) :
    let p := pos + cur
    let vmaddr := macho_checked_read_u64_at_typed buf (p + 24) be
    let vmsize := macho_checked_read_u64_at_typed buf (p + 32) be
    let fileoff := macho_checked_read_u64_at_typed buf (p + 40) be
    let filesize := macho_checked_read_u64_at_typed buf (p + 48) be
    0 ≤ vmsize ∧ (vmsize > 0 → vmaddr ≥ prev_vm) ∧
    0 ≤ filesize ∧ (filesize > 0 → fileoff ≥ prev_file) := by
  have hvms0 : 0 ≤ macho_checked_read_u64_at_typed buf (pos + cur + 32) be := by
    by_cases hlt : macho_checked_read_u64_at_typed buf (pos + cur + 32) be < 0
    · exfalso
      have h6 := macho_segment64_bounds_prot_rc_neg6 buf pos slice_len be flags cur cmdsize
        prev_vm prev_file max_nsects total_sects
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hlt)))))))
      rw [h6] at hok; omega
    · omega
  have hfs0 : 0 ≤ macho_checked_read_u64_at_typed buf (pos + cur + 48) be := by
    by_cases hlt : macho_checked_read_u64_at_typed buf (pos + cur + 48) be < 0
    · exfalso
      have h6 := macho_segment64_bounds_prot_rc_neg6 buf pos slice_len be flags cur cmdsize
        prev_vm prev_file max_nsects total_sects
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hlt)))))))))
      rw [h6] at hok; omega
    · omega
  have hov :
      ¬ ((macho_checked_read_u64_at_typed buf (pos + cur + 32) be > 0 ∧
          macho_checked_read_u64_at_typed buf (pos + cur + 24) be < prev_vm) ∨
         (macho_checked_read_u64_at_typed buf (pos + cur + 48) be > 0 ∧
          macho_checked_read_u64_at_typed buf (pos + cur + 40) be < prev_file)) := by
    intro hor
    apply hok
    unfold macho_checked_validate_segment64_typed
    apply dite_lt_zero (fun _ => by omega) (fun _ => ?_)
    extract_lets p vmaddr vmsize fileoff filesize maxprot initprot nsects
    apply dite_lt_zero (fun _ => by omega) (fun _ => ?_)
    apply dite_lt_zero (fun _ => by omega) (fun _ => ?_)
    extract_lets src
    apply dite_lt_zero (fun h => h) (fun _ => ?_)
    have hmo :
        (((decide (vmsize > 0)) && (decide (vmaddr < prev_vm))) ||
         ((decide (filesize > 0)) && (decide (fileoff < prev_file)))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact hor
    rw [dite_eq_left hmo]; omega
  refine ⟨hvms0, ?_, hfs0, ?_⟩
  · intro hpos
    by_cases hlt : macho_checked_read_u64_at_typed buf (pos + cur + 24) be < prev_vm
    · exact absurd (Or.inl ⟨hpos, hlt⟩) hov
    · omega
  · intro hpos
    by_cases hlt : macho_checked_read_u64_at_typed buf (pos + cur + 40) be < prev_file
    · exact absurd (Or.inr ⟨hpos, hlt⟩) hov
    · omega

/-- Theorem 15b: End-to-end inductive watermark recurrence & all-prior VM/file non-overlap
    directly over extracted `macho_checked_scan_cmds_loop_typed`:
    (1) At every `LC_SEGMENT_64` step where `scan_cmds_loop_typed` succeeds, `vmsize > 0 -> vmaddr >= prev_vm_end`
    with `next_vm_end = vmaddr + vmsize` (preserving `prev_vm_end` unchanged when `vmsize == 0`) and
    `filesize > 0 -> fileoff >= prev_file_end` with `next_file_end = fileoff + filesize` (preserving
    `prev_file_end` unchanged when `filesize == 0`);
    (2) Combining with the pairwise-disjoint watermark recurrence lemma, every pair of `LC_SEGMENT_64`
    commands `j < k < rem.toNat` accepted by `scan_cmds_loop_typed` from `(0, 0)` has pairwise-disjoint
    non-empty VM ranges and pairwise-disjoint non-empty file ranges. -/
theorem macho_scan_cmds_loop_watermark_non_overlap
    (buf : List Int) (pos slice_len hdr_end : Int) (be : Bool)
    (flags cputype filetype ncmds mh_flags max_nsects cur rem_bytes nsegs nsects feats seen : Int)
    (mt : List Int) (rem : Int) (hrem : rem ≥ 0)
    (hmt : aI64VecLenTyped mt ≥ 10)
    (hok : macho_checked_macho_meta_rc_typed
      (macho_checked_scan_cmds_loop_typed buf pos slice_len hdr_end be flags cputype filetype
        ncmds mh_flags max_nsects cur rem_bytes nsegs nsects feats seen 0 0 mt rem hrem) ≥ 0) :
    (∀ k, k < rem.toNat →
      let p := pos + cmdCursor buf pos be cur k
      let cmd := macho_checked_read_u32_typed buf p be
      let vmaddr := macho_checked_read_u64_at_typed buf (p + 24) be
      let vmsize := macho_checked_read_u64_at_typed buf (p + 32) be
      let fileoff := macho_checked_read_u64_at_typed buf (p + 40) be
      let filesize := macho_checked_read_u64_at_typed buf (p + 48) be
      cmd = 25 →
        0 ≤ vmsize ∧ (vmsize > 0 → vmaddr ≥ scanVmWatermark buf pos be cur 0 k) ∧
        scanVmWatermark buf pos be cur 0 (k + 1) =
          (if vmsize > 0 then vmaddr + vmsize else scanVmWatermark buf pos be cur 0 k) ∧
        0 ≤ filesize ∧ (filesize > 0 → fileoff ≥ scanFileWatermark buf pos be cur 0 k) ∧
        scanFileWatermark buf pos be cur 0 (k + 1) =
          (if filesize > 0 then fileoff + filesize else scanFileWatermark buf pos be cur 0 k)) ∧
    (∀ j k, j < k → k < rem.toNat →
      let pj := pos + cmdCursor buf pos be cur j
      let pk := pos + cmdCursor buf pos be cur k
      macho_checked_read_u32_typed buf pj be = 25 →
      macho_checked_read_u32_typed buf pk be = 25 →
        (macho_checked_read_u64_at_typed buf (pj + 32) be > 0 →
         macho_checked_read_u64_at_typed buf (pk + 32) be > 0 →
         macho_checked_ranges_overlap_p_typed
           (macho_checked_read_u64_at_typed buf (pj + 24) be)
           (macho_checked_read_u64_at_typed buf (pj + 32) be)
           (macho_checked_read_u64_at_typed buf (pk + 24) be)
           (macho_checked_read_u64_at_typed buf (pk + 32) be) = false) ∧
        (macho_checked_read_u64_at_typed buf (pj + 48) be > 0 →
         macho_checked_read_u64_at_typed buf (pk + 48) be > 0 →
         macho_checked_ranges_overlap_p_typed
           (macho_checked_read_u64_at_typed buf (pj + 40) be)
           (macho_checked_read_u64_at_typed buf (pj + 48) be)
           (macho_checked_read_u64_at_typed buf (pk + 40) be)
           (macho_checked_read_u64_at_typed buf (pk + 48) be) = false)) := by
  have haux_gen :
      ∀ (n : Nat) (cur' rem_bytes' nsegs' nsects' feats' seen' prev_vm prev_file : Int)
        (rem' : Int) (hrem' : rem' ≥ 0),
        rem'.toNat = n →
        macho_checked_macho_meta_rc_typed
          (macho_checked_scan_cmds_loop_typed buf pos slice_len hdr_end be flags cputype filetype
            ncmds mh_flags max_nsects cur' rem_bytes' nsegs' nsects' feats' seen' prev_vm prev_file mt rem' hrem') ≥ 0 →
        ∀ k, k < n →
          let p := pos + cmdCursor buf pos be cur' k
          let cmd := macho_checked_read_u32_typed buf p be
          let vmaddr := macho_checked_read_u64_at_typed buf (p + 24) be
          let vmsize := macho_checked_read_u64_at_typed buf (p + 32) be
          let fileoff := macho_checked_read_u64_at_typed buf (p + 40) be
          let filesize := macho_checked_read_u64_at_typed buf (p + 48) be
          cmd = 25 →
            0 ≤ vmsize ∧ (vmsize > 0 → vmaddr ≥ scanVmWatermark buf pos be cur' prev_vm k) ∧
            0 ≤ filesize ∧ (filesize > 0 → fileoff ≥ scanFileWatermark buf pos be cur' prev_file k) := by
    intro n
    induction n with
    | zero =>
      intro cur' rem_bytes' nsegs' nsects' feats' seen' prev_vm prev_file rem' hrem' hn hok' k hk
      omega
    | succ m ih =>
      intro cur' rem_bytes' nsegs' nsects' feats' seen' prev_vm prev_file rem' hrem' hn hok' k hk
      rw [macho_checked_scan_cmds_loop_typed] at hok'
      have hpos : ¬ (rem' ≤ 0) := by omega
      simp only [hpos, ↓reduceDIte] at hok'
      split at hok'
      · exfalso; rw [(meta_fail_clears_slots_1_to_9 mt (-5) hmt).2.1] at hok'; omega
      · split at hok'
        · exfalso; rw [(meta_fail_clears_slots_1_to_9 mt (-5) hmt).2.1] at hok'; omega
        · split at hok'
          · rename_i hcmd25
            split at hok'
            · rename_i hscneg
              exfalso; rw [(meta_fail_clears_slots_1_to_9 mt _ hmt).2.1] at hok'; omega
            · rename_i hscok
              cases k with
              | zero =>
                dsimp only [cmdCursor, scanVmWatermark, scanFileWatermark]
                intro _
                exact validate_segment64_nonneg_bounds buf pos slice_len be flags cur'
                  (macho_checked_read_u32_typed buf (pos + cur' + 4) be) prev_vm prev_file
                  max_nsects nsects' hscok
              | succ k' =>
                have hstep := ih _ _ _ _ _ _ _ _ (rem' - 1) (by omega) (by omega) hok' k' (by omega)
                dsimp only [cmdCursor, scanVmWatermark, scanFileWatermark]
                simp only [hcmd25, ↓reduceIte]
                exact hstep
          · rename_i hcmdne
            split at hok'
            · rename_i hrcneg
              exfalso; rw [(meta_fail_clears_slots_1_to_9 mt _ hmt).2.1] at hok'; omega
            · cases k with
              | zero =>
                dsimp only [cmdCursor]
                intro h25; exact absurd h25 hcmdne
              | succ k' =>
                have hstep := ih
                  (cur' + macho_checked_read_u32_typed buf (pos + cur' + 4) be)
                  (rem_bytes' - macho_checked_read_u32_typed buf (pos + cur' + 4) be)
                  nsegs' nsects'
                  (macho_checked_feat_or_typed feats' (macho_checked_cmd_feat_bit_typed (macho_checked_read_u32_typed buf (pos + cur') be)))
                  _
                  prev_vm prev_file (rem' - 1) (by omega) (by omega) hok' k' (by omega)
                dsimp only [cmdCursor, scanVmWatermark, scanFileWatermark]
                simp only [hcmdne, ↓reduceIte]
                exact hstep
  have haux := haux_gen rem.toNat cur rem_bytes nsegs nsects feats seen 0 0 rem hrem rfl hok
  constructor
  · intro k hk
    dsimp only
    intro hcmd25
    have ⟨hv0, hvge, hf0, hfge⟩ := haux k hk hcmd25
    refine ⟨hv0, hvge, ?_, hf0, hfge, ?_⟩
    · rw [scanVmWatermark_succ]; simp only [hcmd25, ↓reduceIte]
    · rw [scanFileWatermark_succ]; simp only [hcmd25, ↓reduceIte]
  · intro j k hjk hkn
    dsimp only
    intro hcj hck
    have hrec := (macho_segment_overlap_soundness_rc_neg10 buf pos slice_len be flags cur 0 0 0 0 0).2
    constructor
    · intro hvj hvk
      let starts : Nat → Int := fun i =>
        if i < rem.toNat ∧ macho_checked_read_u32_typed buf (pos + cmdCursor buf pos be cur i) be = 25 then
          macho_checked_read_u64_at_typed buf (pos + cmdCursor buf pos be cur i + 24) be
        else 0
      let sizes : Nat → Int := fun i =>
        if i < rem.toNat ∧ macho_checked_read_u32_typed buf (pos + cmdCursor buf pos be cur i) be = 25 then
          macho_checked_read_u64_at_typed buf (pos + cmdCursor buf pos be cur i + 32) be
        else 0
      let ends : Nat → Int := fun i =>
        if i ≤ rem.toNat then scanVmWatermark buf pos be cur 0 i
        else scanVmWatermark buf pos be cur 0 rem.toNat
      have hdisj := hrec starts sizes ends
        (by dsimp only [ends]; simp only [Nat.zero_le, ↓reduceIte]; rfl)
        (by
          intro i; dsimp only [sizes]
          split
          · rename_i hi; exact (haux i hi.1 hi.2).1
          · omega)
        (by
          intro i hpos; dsimp only [starts, sizes, ends] at hpos ⊢
          split at hpos
          · rename_i hi
            simp only [hi, show i ≤ rem.toNat by omega, ↓reduceIte]
            exact (haux i hi.1 hi.2).2.1 hpos
          · omega)
        (by
          intro i; dsimp only [starts, sizes, ends]
          by_cases hilt : i < rem.toNat
          · simp only [show i + 1 ≤ rem.toNat by omega, show i ≤ rem.toNat by omega, ↓reduceIte]
            rw [scanVmWatermark_succ]
            by_cases hc : macho_checked_read_u32_typed buf (pos + cmdCursor buf pos be cur i) be = 25
            · simp only [hilt, hc, and_self, ↓reduceIte]
            · simp only [hilt, hc, and_false, ↓reduceIte, show ¬ ((0 : Int) > 0) by omega]
          · simp only [show ¬ (i + 1 ≤ rem.toNat) by omega, hilt, false_and, ↓reduceIte,
                       show ¬ ((0 : Int) > 0) by omega]
            by_cases hieq : i = rem.toNat
            · subst hieq; simp only [Nat.le_refl, ↓reduceIte]
            · simp only [show ¬ (i ≤ rem.toNat) by omega, ↓reduceIte])
        j k hjk
        (by dsimp only [sizes]; simp only [show j < rem.toNat by omega, hcj, and_self, ↓reduceIte]; exact hvj)
        (by dsimp only [sizes]; simp only [hkn, hck, and_self, ↓reduceIte]; exact hvk)
      dsimp only [starts, sizes] at hdisj
      simp only [show j < rem.toNat by omega, hcj, hkn, hck, and_self, ↓reduceIte] at hdisj
      exact hdisj
    · intro hfj hfk
      let starts : Nat → Int := fun i =>
        if i < rem.toNat ∧ macho_checked_read_u32_typed buf (pos + cmdCursor buf pos be cur i) be = 25 then
          macho_checked_read_u64_at_typed buf (pos + cmdCursor buf pos be cur i + 40) be
        else 0
      let sizes : Nat → Int := fun i =>
        if i < rem.toNat ∧ macho_checked_read_u32_typed buf (pos + cmdCursor buf pos be cur i) be = 25 then
          macho_checked_read_u64_at_typed buf (pos + cmdCursor buf pos be cur i + 48) be
        else 0
      let ends : Nat → Int := fun i =>
        if i ≤ rem.toNat then scanFileWatermark buf pos be cur 0 i
        else scanFileWatermark buf pos be cur 0 rem.toNat
      have hdisj := hrec starts sizes ends
        (by dsimp only [ends]; simp only [Nat.zero_le, ↓reduceIte]; rfl)
        (by
          intro i; dsimp only [sizes]
          split
          · rename_i hi; exact (haux i hi.1 hi.2).2.2.1
          · omega)
        (by
          intro i hpos; dsimp only [starts, sizes, ends] at hpos ⊢
          split at hpos
          · rename_i hi
            simp only [hi, show i ≤ rem.toNat by omega, ↓reduceIte]
            exact (haux i hi.1 hi.2).2.2.2 hpos
          · omega)
        (by
          intro i; dsimp only [starts, sizes, ends]
          by_cases hilt : i < rem.toNat
          · simp only [show i + 1 ≤ rem.toNat by omega, show i ≤ rem.toNat by omega, ↓reduceIte]
            rw [scanFileWatermark_succ]
            by_cases hc : macho_checked_read_u32_typed buf (pos + cmdCursor buf pos be cur i) be = 25
            · simp only [hilt, hc, and_self, ↓reduceIte]
            · simp only [hilt, hc, and_false, ↓reduceIte, show ¬ ((0 : Int) > 0) by omega]
          · simp only [show ¬ (i + 1 ≤ rem.toNat) by omega, hilt, false_and, ↓reduceIte,
                       show ¬ ((0 : Int) > 0) by omega]
            by_cases hieq : i = rem.toNat
            · subst hieq; simp only [Nat.le_refl, ↓reduceIte]
            · simp only [show ¬ (i ≤ rem.toNat) by omega, ↓reduceIte])
        j k hjk
        (by dsimp only [sizes]; simp only [show j < rem.toNat by omega, hcj, and_self, ↓reduceIte]; exact hfj)
        (by dsimp only [sizes]; simp only [hkn, hck, and_self, ↓reduceIte]; exact hfk)
      dsimp only [starts, sizes] at hdisj
      simp only [show j < rem.toNat by omega, hcj, hkn, hck, and_self, ↓reduceIte] at hdisj
      exact hdisj

/-- Theorem 16: Auxiliary load commands (`-6`/`-7`): 32-bit `LC_SEGMENT` (`1`) rejection (`-6`),
    and exact `-7` rejection rules for `LC_SYMTAB` (`2`), linkedit data commands (`29`, `38`, `41`,
    `43` = `LC_DYLIB_CODE_SIGN_DRS`, `2147483699`, `2147483700`), `LC_MAIN` (`2147483688`,
    including `entryoff < hdr_end`), and `LC_DYLD_INFO` / `LC_DYLD_INFO_ONLY` (`34`, `2147483682`). -/
theorem macho_aux_cmds_rc_neg7
    (buf : List Int) (p slice_len hdr_end : Int) (be : Bool) (cmdsize : Int) :
    (∀ seen : Int, macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be 1 cmdsize seen = -6) ∧
    (macho_checked_linkedit_data_cmd_p_typed 43 = true) ∧
    ((cmdsize ≠ 24 ∨
      macho_checked_span_in_slice_p_typed
        (macho_checked_read_u32_typed buf (p + 8) be)
        (macho_checked_read_u32_typed buf (p + 12) be * 16) slice_len = false ∨
      macho_checked_span_in_slice_p_typed
        (macho_checked_read_u32_typed buf (p + 16) be)
        (macho_checked_read_u32_typed buf (p + 20) be) slice_len = false) →
     macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be 2 cmdsize 0 = -7) ∧
    (∀ cmd : Int, macho_checked_linkedit_data_cmd_p_typed cmd = true →
      (cmdsize ≠ 16 ∨
       macho_checked_span_in_slice_p_typed
         (macho_checked_read_u32_typed buf (p + 8) be)
         (macho_checked_read_u32_typed buf (p + 12) be) slice_len = false) →
      macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be cmd cmdsize 0 = -7) ∧
    ((cmdsize ≠ 24 ∨
      macho_checked_read_u64_at_typed buf (p + 8) be < hdr_end ∨
      macho_checked_read_u64_at_typed buf (p + 8) be ≥ slice_len) →
     macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be 2147483688 cmdsize 0 = -7) ∧
    (∀ cmd : Int, (cmd = 34 ∨ cmd = 2147483682) →
      (cmdsize ≠ 48 ∨
       macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 8) be)
         (macho_checked_read_u32_typed buf (p + 12) be) slice_len = false ∨
       macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 16) be)
         (macho_checked_read_u32_typed buf (p + 20) be) slice_len = false ∨
       macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 24) be)
         (macho_checked_read_u32_typed buf (p + 28) be) slice_len = false ∨
       macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 32) be)
         (macho_checked_read_u32_typed buf (p + 36) be) slice_len = false ∨
       macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 40) be)
         (macho_checked_read_u32_typed buf (p + 44) be) slice_len = false) →
      macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be cmd cmdsize 0 = -7) := by
  refine ⟨fun seen => by unfold macho_checked_validate_aux_cmd_typed; simp, by decide, ?_, ?_, ?_, ?_⟩
  · intro hbad
    unfold macho_checked_validate_aux_cmd_typed
    simp only [show ¬ ((2 : Int) = 1) by omega,
               show macho_checked_seen_bit_p_typed 0 1 = false by decide,
               Bool.false_eq_true, ↓reduceDIte]
    rcases hbad with hcs | h1 | h2
    · simp only [show (!decide (cmdsize = 24)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]
    · by_cases hcs : cmdsize = 24
      · simp only [hcs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, h1]
      · simp only [show (!decide (cmdsize = 24)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]
    · by_cases hcs : cmdsize = 24
      · by_cases h1 : macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 8) be)
          (macho_checked_read_u32_typed buf (p + 12) be * 16) slice_len = true
        · simp only [hcs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, h1, h2]
        · simp only [hcs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, h1]
      · simp only [show (!decide (cmdsize = 24)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]
  · intro cmd hld hbad
    have hne1 : cmd ≠ 1 := by
      unfold macho_checked_linkedit_data_cmd_p_typed at hld
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hld; omega
    have hne2 : cmd ≠ 2 := by
      unfold macho_checked_linkedit_data_cmd_p_typed at hld
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hld; omega
    have hne5 : cmd ≠ 5 := by
      unfold macho_checked_linkedit_data_cmd_p_typed at hld
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hld; omega
    unfold macho_checked_validate_aux_cmd_typed
    simp only [hne1, hne2, hne5, hld, ↓reduceDIte]
    rcases hbad with hcs | hsp
    · simp only [show (!decide (cmdsize = 16)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]
    · by_cases hcs : cmdsize = 16
      · simp only [hcs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, hsp]
      · simp only [show (!decide (cmdsize = 16)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]
  · intro hbad
    unfold macho_checked_validate_aux_cmd_typed
    simp only [show ¬ ((2147483688 : Int) = 1) by omega,
               show ¬ ((2147483688 : Int) = 2) by omega,
               show ¬ ((2147483688 : Int) = 5) by omega,
               show macho_checked_linkedit_data_cmd_p_typed 2147483688 = false by decide,
               show macho_checked_seen_bit_p_typed 0 2 = false by decide,
               show macho_checked_seen_bit_p_typed 0 4 = false by decide,
               Bool.false_eq_true, ↓reduceDIte]
    rcases hbad with hcs | hneg | hge
    · simp only [show (!decide (cmdsize = 24)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]
    · by_cases hcs : cmdsize = 24
      · simp only [hcs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                   show ((decide (macho_checked_read_u64_at_typed buf (p + 8) be < hdr_end)) ||
                         (decide (macho_checked_read_u64_at_typed buf (p + 8) be ≥ slice_len))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl hneg]
      · simp only [show (!decide (cmdsize = 24)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]
    · by_cases hcs : cmdsize = 24
      · simp only [hcs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                   show ((decide (macho_checked_read_u64_at_typed buf (p + 8) be < hdr_end)) ||
                         (decide (macho_checked_read_u64_at_typed buf (p + 8) be ≥ slice_len))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hge]
      · simp only [show (!decide (cmdsize = 24)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]
  · intro cmd hcmd hbad
    have hne1 : cmd ≠ 1 := by omega
    have hne2 : cmd ≠ 2 := by omega
    have hne5 : cmd ≠ 5 := by omega
    have hnotld : macho_checked_linkedit_data_cmd_p_typed cmd = false := by
      rcases hcmd with rfl | rfl <;> decide
    have hnemain : cmd ≠ 2147483688 := by omega
    have hdyld : ((decide (cmd = 34)) || (decide (cmd = 2147483682))) = true := by
      rcases hcmd with rfl | rfl <;> decide
    unfold macho_checked_validate_aux_cmd_typed macho_checked_validate_dyld_info_typed
    simp only [hne1, hne2, hne5, hnotld, hnemain, hdyld, Bool.false_eq_true, ↓reduceDIte]
    by_cases hcs : cmdsize = 48
    · simp only [hcs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      have hfalse :
          (if _h : macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 8) be)
              (macho_checked_read_u32_typed buf (p + 12) be) slice_len = true then
            if _h : macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 16) be)
                (macho_checked_read_u32_typed buf (p + 20) be) slice_len = true then
              if _h : macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 24) be)
                  (macho_checked_read_u32_typed buf (p + 28) be) slice_len = true then
                if _h : macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 32) be)
                    (macho_checked_read_u32_typed buf (p + 36) be) slice_len = true then
                  macho_checked_span_in_slice_p_typed (macho_checked_read_u32_typed buf (p + 40) be)
                    (macho_checked_read_u32_typed buf (p + 44) be) slice_len
                else false
              else false
            else false
          else false) = false := by
        rcases hbad with hne | h1 | h2 | h3 | h4 | h5
        · exact absurd hcs hne
        · simp only [h1, Bool.false_eq_true, ↓reduceDIte]
        · apply dite_false_and; simp only [h2, Bool.false_eq_true, ↓reduceDIte]
        · apply dite_false_and; apply dite_false_and; simp only [h3, Bool.false_eq_true, ↓reduceDIte]
        · apply dite_false_and; apply dite_false_and; apply dite_false_and; simp only [h4, Bool.false_eq_true, ↓reduceDIte]
        · apply dite_false_and; apply dite_false_and; apply dite_false_and; apply dite_false_and; exact h5
      simp only [hfalse, Bool.false_eq_true, ↓reduceDIte]
    · simp only [show (!decide (cmdsize = 48)) = true by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hcs, ↓reduceDIte]

/-- Theorem 17: Duplicate `LC_SYMTAB` (`2`, seen bit 1), duplicate `LC_MAIN` (`2147483688`,
    seen bit 2), conflicting `LC_UNIXTHREAD` (`5`) + `LC_MAIN` in either order (seen bits 2/4),
    and malformed `LC_UUID` (`cmd = 27`, `cmdsize != 24`) rejection (`-11`), with valid
    `LC_UUID` (`24`) -> `0` and `cmd-seen-bit` exactness. -/
theorem macho_dup_main_and_uuid_rc_neg11
    (buf : List Int) (p slice_len hdr_end : Int) (be : Bool) (cmdsize seen : Int) :
    (macho_checked_seen_bit_p_typed seen 1 = true →
      macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be 2 cmdsize seen = -11) ∧
    ((macho_checked_seen_bit_p_typed seen 2 = true ∨ macho_checked_seen_bit_p_typed seen 4 = true) →
      macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be 2147483688 cmdsize seen = -11) ∧
    (macho_checked_seen_bit_p_typed seen 2 = true →
      macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be 5 cmdsize seen = -11) ∧
    (cmdsize ≠ 24 → macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be 27 cmdsize seen = -11) ∧
    macho_checked_validate_aux_cmd_typed buf p slice_len hdr_end be 27 24 seen = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hs1
    unfold macho_checked_validate_aux_cmd_typed
    simp only [show ¬ ((2 : Int) = 1) by omega, hs1, ↓reduceDIte]
  · intro hs
    unfold macho_checked_validate_aux_cmd_typed
    have hor : (if _h : macho_checked_seen_bit_p_typed seen 2 = true then true else macho_checked_seen_bit_p_typed seen 4) = true := by
      rcases hs with h2 | h4
      · simp only [h2, ↓reduceDIte]
      · by_cases h2 : macho_checked_seen_bit_p_typed seen 2 = true
        · simp only [h2, ↓reduceDIte]
        · simp only [h2, h4, Bool.false_eq_true, ↓reduceDIte]
    simp only [show ¬ ((2147483688 : Int) = 1) by omega,
               show ¬ ((2147483688 : Int) = 2) by omega,
               show ¬ ((2147483688 : Int) = 5) by omega,
               show macho_checked_linkedit_data_cmd_p_typed 2147483688 = false by decide,
               hor, Bool.false_eq_true, ↓reduceDIte]
  · intro hs2
    unfold macho_checked_validate_aux_cmd_typed
    simp only [show ¬ ((5 : Int) = 1) by omega, show ¬ ((5 : Int) = 2) by omega, hs2, ↓reduceDIte]
  · intro hne
    unfold macho_checked_validate_aux_cmd_typed
    simp only [show ¬ ((27 : Int) = 1) by omega,
               show ¬ ((27 : Int) = 2) by omega,
               show ¬ ((27 : Int) = 5) by omega,
               show macho_checked_linkedit_data_cmd_p_typed 27 = false by decide,
               show ¬ ((27 : Int) = 2147483688) by omega,
               show ((decide ((27 : Int) = 34)) || (decide ((27 : Int) = 2147483682))) = false by decide,
               Bool.false_eq_true, ↓reduceDIte, hne]
  · unfold macho_checked_validate_aux_cmd_typed
    simp only [show ¬ ((27 : Int) = 1) by omega,
               show ¬ ((27 : Int) = 2) by omega,
               show ¬ ((27 : Int) = 5) by omega,
               show macho_checked_linkedit_data_cmd_p_typed 27 = false by decide,
               show ¬ ((27 : Int) = 2147483688) by omega,
               show ((decide ((27 : Int) = 34)) || (decide ((27 : Int) = 2147483682))) = false by decide,
               Bool.false_eq_true, ↓reduceDIte]

/-! ## Section 5: Encoder Checks (`-1`, `-12`), Error-Untouched Safety, Error Messages & Wrapper Equivalence -/

/-- Theorem 18: Exact `macho-encode-min64-size` and `macho-encode-min64-check` specifications
    covering `-1` (bad args/cputype/filetype/code_len/wp), `-12` (capacity too small), and
    exact `208 + code_len` on success. -/
theorem macho_encode_min64_size_and_check (cputype filetype code_len dst_len wp : Int) :
    (macho_checked_macho_encode_min64_size_typed code_len =
      if code_len < 0 ∨ code_len > 1048576 then -1 else 208 + code_len) ∧
    (((cputype ≠ 16777223 ∧ cputype ≠ 16777228) ∨
      (filetype ≠ 1 ∧ filetype ≠ 2) ∨
      code_len < 0 ∨ code_len > 1048576 ∨ dst_len < 0 ∨ wp < 0 ∨ wp > dst_len) →
     macho_checked_macho_encode_min64_check_typed cputype filetype code_len dst_len wp = -1) ∧
    ((cputype = 16777223 ∨ cputype = 16777228) →
     (filetype = 1 ∨ filetype = 2) →
     0 ≤ code_len → code_len ≤ 1048576 → 0 ≤ dst_len → 0 ≤ wp → wp ≤ dst_len →
     macho_checked_macho_encode_min64_check_typed cputype filetype code_len dst_len wp =
       if 208 + code_len > dst_len - wp then -12 else 208 + code_len) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold macho_checked_macho_encode_min64_size_typed
    by_cases h : code_len < 0 ∨ code_len > 1048576
    · have hb : ((decide (code_len < 0)) || (decide (code_len > 1048576))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h
      simp only [hb, h, ↓reduceDIte, ↓reduceIte]
    · have hb : ((decide (code_len < 0)) || (decide (code_len > 1048576))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp h
      simp only [hb, h, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
  · intro hbad
    unfold macho_checked_macho_encode_min64_check_typed
    have hb : (((((((!((decide (cputype = 16777223)) || (decide (cputype = 16777228)))) ||
                     (!((decide (filetype = 1)) || (decide (filetype = 2))))) ||
                    (decide (code_len < 0))) || (decide (code_len > 1048576))) ||
                  (decide (dst_len < 0))) || (decide (wp < 0))) || (decide (wp > dst_len))) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
                 decide_eq_true_eq, decide_eq_false_iff_not]
      rcases hbad with h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [hb, ↓reduceDIte]
  · intro hcpu hft hcl0 hcl1 hdl hwp0 hwp1
    unfold macho_checked_macho_encode_min64_check_typed
    have hok : (((((((!((decide (cputype = 16777223)) || (decide (cputype = 16777228)))) ||
                     (!((decide (filetype = 1)) || (decide (filetype = 2))))) ||
                    (decide (code_len < 0))) || (decide (code_len > 1048576))) ||
                  (decide (dst_len < 0))) || (decide (wp < 0))) || (decide (wp > dst_len))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true,
                 decide_eq_true_eq, decide_eq_false_iff_not]
      refine ⟨⟨⟨⟨⟨⟨hcpu, hft⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    simp only [hok, Bool.false_eq_true, ↓reduceDIte]
    by_cases hcap : 208 + code_len > dst_len - wp <;> simp only [hcap, ↓reduceDIte, ↓reduceIte]

/-- Theorem 19: Universal encoder error safety: whenever `code` span is invalid OR
    `macho-encode-min64-check` returns `< 0` (`-1` or `-12`), `macho-encode-min64-into` returns
    `dst` completely untouched (`= dst`). -/
theorem macho_encode_min64_into_error_untouched
    (cputype filetype : Int) (code : List Int) (code_pos code_len : Int)
    (dst : List Int) (wp : Int)
    (herr : macho_checked_check_span_typed (aU8VecLenTyped code) code_pos code_len = false ∨
            macho_checked_macho_encode_min64_check_typed cputype filetype code_len
              (aU8VecLenTyped dst) wp < 0) :
    macho_checked_macho_encode_min64_into_typed cputype filetype code code_pos code_len dst wp =
      dst := by
  unfold macho_checked_macho_encode_min64_into_typed
  have hc : (if _h : (!macho_checked_check_span_typed (aU8VecLenTyped code) code_pos code_len) = true
             then true
             else decide (macho_checked_macho_encode_min64_check_typed cputype filetype code_len
                            (aU8VecLenTyped dst) wp < 0)) = true := by
    rcases herr with h | h
    · simp only [h, Bool.not_false, ↓reduceDIte]
    · apply dite_true_or; simp only [decide_eq_true_eq]; exact h
  simp only [hc, ↓reduceDIte]

/-- Theorem 20: Complete `macho-err-msg` specification for all 12 error codes `-1..-12` (distinct
    non-empty diagnostics) plus fallback `"macho: malformed"` for every `rc < -12 ∨ rc >= 0`. -/
theorem macho_err_msg_complete (rc : Int) :
    (macho_checked_macho_err_msg_typed (-1) ≠ macho_checked_macho_err_msg_typed (-2) ∧
     macho_checked_macho_err_msg_typed (-2) ≠ macho_checked_macho_err_msg_typed (-3) ∧
     macho_checked_macho_err_msg_typed (-3) ≠ macho_checked_macho_err_msg_typed (-4) ∧
     macho_checked_macho_err_msg_typed (-4) ≠ macho_checked_macho_err_msg_typed (-5) ∧
     macho_checked_macho_err_msg_typed (-5) ≠ macho_checked_macho_err_msg_typed (-6) ∧
     macho_checked_macho_err_msg_typed (-6) ≠ macho_checked_macho_err_msg_typed (-7) ∧
     macho_checked_macho_err_msg_typed (-7) ≠ macho_checked_macho_err_msg_typed (-8) ∧
     macho_checked_macho_err_msg_typed (-8) ≠ macho_checked_macho_err_msg_typed (-9) ∧
     macho_checked_macho_err_msg_typed (-9) ≠ macho_checked_macho_err_msg_typed (-10) ∧
     macho_checked_macho_err_msg_typed (-10) ≠ macho_checked_macho_err_msg_typed (-11) ∧
     macho_checked_macho_err_msg_typed (-11) ≠ macho_checked_macho_err_msg_typed (-12) ∧
     macho_checked_macho_err_msg_typed (-12) ≠ macho_checked_macho_err_msg_typed 0) ∧
    (0 < (macho_checked_macho_err_msg_typed rc).length) ∧
    ((rc < -12 ∨ rc ≥ 0) →
      macho_checked_macho_err_msg_typed rc =
        ([109, 97, 99, 104, 111, 58, 32, 109, 97, 108, 102, 111, 114, 109, 101, 100] : List UInt8)) := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold macho_checked_macho_err_msg_typed
    by_cases h1 : rc = -1; · simp only [h1, ↓reduceDIte]; decide
    simp only [h1, ↓reduceDIte]
    by_cases h2 : rc = -2; · simp only [h2, ↓reduceDIte]; decide
    simp only [h2, ↓reduceDIte]
    by_cases h3 : rc = -3; · simp only [h3, ↓reduceDIte]; decide
    simp only [h3, ↓reduceDIte]
    by_cases h4 : rc = -4; · simp only [h4, ↓reduceDIte]; decide
    simp only [h4, ↓reduceDIte]
    by_cases h5 : rc = -5; · simp only [h5, ↓reduceDIte]; decide
    simp only [h5, ↓reduceDIte]
    by_cases h6 : rc = -6; · simp only [h6, ↓reduceDIte]; decide
    simp only [h6, ↓reduceDIte]
    by_cases h7 : rc = -7; · simp only [h7, ↓reduceDIte]; decide
    simp only [h7, ↓reduceDIte]
    by_cases h8 : rc = -8; · simp only [h8, ↓reduceDIte]; decide
    simp only [h8, ↓reduceDIte]
    by_cases h9 : rc = -9; · simp only [h9, ↓reduceDIte]; decide
    simp only [h9, ↓reduceDIte]
    by_cases h10 : rc = -10; · simp only [h10, ↓reduceDIte]; decide
    simp only [h10, ↓reduceDIte]
    by_cases h11 : rc = -11; · simp only [h11, ↓reduceDIte]; decide
    simp only [h11, ↓reduceDIte]
    by_cases h12 : rc = -12; · simp only [h12, ↓reduceDIte]; decide
    simp only [h12, ↓reduceDIte]; decide
  · intro hfb
    unfold macho_checked_macho_err_msg_typed
    simp only [show ¬ (rc = -1) by omega, show ¬ (rc = -2) by omega,
               show ¬ (rc = -3) by omega, show ¬ (rc = -4) by omega,
               show ¬ (rc = -5) by omega, show ¬ (rc = -6) by omega,
               show ¬ (rc = -7) by omega, show ¬ (rc = -8) by omega,
               show ¬ (rc = -9) by omega, show ¬ (rc = -10) by omega,
               show ¬ (rc = -11) by omega, show ¬ (rc = -12) by omega, ↓reduceDIte]

/-- Theorem 21: Universal wrapper equivalence & metadata length preservation:
    `macho-valid? = true ↔ macho-validate >= 0`, `macho-validate` equals
    `macho-meta-rc (macho-validate-into ... macho-meta-new)` on valid args, and
    `macho-validate-into` preserves `aI64VecLenTyped mt` across all code paths. -/
theorem macho_validate_valid_wrapper_equiv
    (buf : List Int) (pos end_v flags maxC maxS maxF : Int) (mt : List Int) :
    (macho_checked_macho_valid_p_typed buf pos end_v flags maxC maxS maxF = true ↔
      macho_checked_macho_validate_typed buf pos end_v flags maxC maxS maxF ≥ 0) ∧
    (macho_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v = true →
     macho_checked_macho_flags_valid_p_typed flags = true →
     1 ≤ maxC → maxC ≤ 4096 → 1 ≤ maxS → maxS ≤ 4096 → 1 ≤ maxF → maxF ≤ 16 →
     macho_checked_macho_validate_typed buf pos end_v flags maxC maxS maxF =
       macho_checked_macho_meta_rc_typed
         (macho_checked_macho_validate_into_typed buf pos end_v flags maxC maxS maxF
           macho_checked_macho_meta_new_typed)) ∧
    aI64VecLenTyped (macho_checked_macho_validate_into_typed buf pos end_v flags maxC maxS maxF mt) =
      aI64VecLenTyped mt := by
  refine ⟨by unfold macho_checked_macho_valid_p_typed; simp only [decide_eq_true_eq], ?_, ?_⟩
  · intro hb hfl hc0 hc1 hs0 hs1 hf0 hf1
    unfold macho_checked_macho_validate_typed
    simp only [hb, hfl, Bool.not_true, Bool.false_eq_true,
               show ¬ (maxC < 1) by omega, show ¬ (maxC > 4096) by omega,
               show ¬ (maxS < 1) by omega, show ¬ (maxS > 4096) by omega,
               show ¬ (maxF < 1) by omega, show ¬ (maxF > 16) by omega,
               decide_false, ↓reduceDIte]
  · unfold macho_checked_macho_validate_into_typed
    by_cases hshort : aI64VecLenTyped mt < 10
    · simp only [hshort, ↓reduceDIte]
      exact (clear_short_meta_clears_all_slots mt).1
    · simp only [hshort, ↓reduceDIte]
      by_cases hbad :
          (if _h : (!macho_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_v) = true then true
           else if _h : (!macho_checked_macho_flags_valid_p_typed flags) = true then true
           else if _h : maxC < 1 then true else if _h : maxC > 4096 then true
           else if _h : maxS < 1 then true else if _h : maxS > 4096 then true
           else if _h : maxF < 1 then true else decide (maxF > 16)) = true
      · simp only [hbad, ↓reduceDIte]; exact meta_fail_len _ _
      · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceDIte]
        by_cases h8 : end_v - pos < 8
        · simp only [h8, ↓reduceDIte]; exact meta_fail_len _ _
        · simp only [h8, ↓reduceDIte]
          by_cases hfat : macho_checked_is_fat_magic_p_typed buf pos = true
          · simp only [hfat, ↓reduceDIte]
            by_cases hf1 : macho_checked_flag_set_p_typed flags 1 = true
            · simp only [hf1, ↓reduceDIte]; exact validate_fat_len _ _ _ _ _ _ _ _
            · simp only [Bool.eq_false_iff.mpr hf1, Bool.false_eq_true, ↓reduceDIte]
              exact meta_fail_len _ _
          · simp only [Bool.eq_false_iff.mpr hfat, Bool.false_eq_true, ↓reduceDIte]
            by_cases hmag : (if _h : macho_checked_is_macho64_le_p_typed buf pos = true then true
                             else macho_checked_is_macho64_be_p_typed buf pos) = true
            · simp only [hmag, ↓reduceDIte]; exact validate_macho64_slice_len _ _ _ _ _ _ _
            · simp only [Bool.eq_false_iff.mpr hmag, Bool.false_eq_true, ↓reduceDIte]
              exact meta_fail_len _ _

/-! ## Section 6: Fast Opaque Buffer & Encoder Read-Back Infrastructure -/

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

private theorem sparseBuf_get (n : Nat) (f : Nat → Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < (n : Int)) (hf0 : 0 ≤ f j.toNat) (hf1 : f j.toNat < 256) :
    macho_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  have hspec := Classical.choose_spec (sparseBuf_exists n f)
  unfold macho_checked_get_u8_typed aU8VecLenTyped aU8VecRefTyped aU8Wrap sparseBuf
  have hlt : j.toNat < n := by omega
  simp only [hspec.1, Int.ofNat_eq_natCast,
             show ((decide (j ≥ 0)) && (decide (j < (n : Int)))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
             show ¬ (j < 0) by omega, ↓reduceDIte, ↓reduceIte,
             hspec.2 j.toNat hlt, Option.getD_some]
  exact Int.emod_eq_of_lt hf0 hf1

private theorem dirtyMeta_exists :
    ∃ l : List Int, l.length = 10 ∧ ∀ j : Nat, j < 10 → l[j]? = some 170 :=
  sparseBuf_exists 10 (fun _ => 170)

private noncomputable def dirtyMeta : List Int :=
  Classical.choose dirtyMeta_exists

private theorem dirtyMeta_len : aI64VecLenTyped dirtyMeta = 10 := by
  unfold aI64VecLenTyped dirtyMeta
  rw [(Classical.choose_spec dirtyMeta_exists).1]; rfl

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem put_u8_len (out : List Int) (wp b : Int) :
    aU8VecLenTyped (macho_checked_put_u8_typed out wp b) = aU8VecLenTyped out := by
  unfold macho_checked_put_u8_typed; split
  · exact u8Len_set out wp b
  · rfl

private theorem put_u8_get_same (out : List Int) (wp b : Int)
    (hw0 : 0 ≤ wp) (hw1 : wp < aU8VecLenTyped out) (hb0 : 0 ≤ b) (hb1 : b ≤ 255) :
    macho_checked_get_u8_typed (macho_checked_put_u8_typed out wp b) wp = b := by
  have hlen : aU8VecLenTyped out = (out.length : Int) := Int.ofNat_eq_natCast _
  have hlt : wp.toNat < out.length := by omega
  have hc : ((((decide (wp ≥ 0)) && (decide (wp < aU8VecLenTyped out))) &&
              (decide (b ≥ 0))) && (decide (b ≤ 255))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold macho_checked_put_u8_typed
  simp only [hc, ↓reduceDIte]
  unfold macho_checked_get_u8_typed aU8VecRefTyped aU8VecSetTyped aU8Wrap
  have hlen2 : aU8VecLenTyped (if (if wp < 0 then wp + Int.ofNat out.length else wp) < 0 then out
                               else out.set (if wp < 0 then wp + Int.ofNat out.length else wp).toNat (b % 256)) =
      aU8VecLenTyped out := u8Len_set out wp b
  simp only [show ¬ (wp < 0) by omega, ↓reduceIte] at hlen2 ⊢
  simp only [show ((decide (wp ≥ 0)) && (decide (wp < aU8VecLenTyped (out.set wp.toNat (b % 256))))) = true by
               rw [hlen2]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
             ↓reduceDIte, List.getElem?_set_self hlt, Option.getD_some]
  rw [Int.emod_eq_of_lt hb0 (by omega), Int.emod_eq_of_lt hb0 (by omega)]

private theorem put_u8_get_ne (out : List Int) (wp b j : Int) (hne : j ≠ wp) :
    macho_checked_get_u8_typed (macho_checked_put_u8_typed out wp b) j =
      macho_checked_get_u8_typed out j := by
  unfold macho_checked_put_u8_typed
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hlen : aU8VecLenTyped (aU8VecSetTyped out wp b) = aU8VecLenTyped out := u8Len_set out wp b
    unfold macho_checked_get_u8_typed
    rw [hlen]
    split
    · rename_i hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      unfold aU8VecRefTyped aU8VecSetTyped
      simp only [show ¬ (wp < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
                 List.getElem?_set_ne (show wp.toNat ≠ j.toNat by omega)]
    · rfl
  · rfl

private theorem put_le32_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (macho_checked_put_le32_typed dst p v) = aU8VecLenTyped dst := by
  unfold macho_checked_put_le32_typed; repeat rw [put_u8_len]

private theorem put_le64_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (macho_checked_put_le64_typed dst p v) = aU8VecLenTyped dst := by
  unfold macho_checked_put_le64_typed; dsimp only; repeat rw [put_le32_len]

private theorem put_le32_get_ne (dst : List Int) (p v j : Int) (hout : j < p ∨ j ≥ p + 4) :
    macho_checked_get_u8_typed (macho_checked_put_le32_typed dst p v) j =
      macho_checked_get_u8_typed dst j := by
  unfold macho_checked_put_le32_typed
  rw [put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega),
      put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega)]

private theorem put_le64_get_ne (dst : List Int) (p v j : Int) (hout : j < p ∨ j ≥ p + 8) :
    macho_checked_get_u8_typed (macho_checked_put_le64_typed dst p v) j =
      macho_checked_get_u8_typed dst j := by
  unfold macho_checked_put_le64_typed; dsimp only
  rw [put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega)]

private theorem write_seg_name_len (dst : List Int) (wp : Int) :
    aU8VecLenTyped (macho_checked_write_seg_name_text_typed dst wp) = aU8VecLenTyped dst := by
  unfold macho_checked_write_seg_name_text_typed; repeat rw [put_u8_len]

private theorem write_sect_name_len (dst : List Int) (wp : Int) :
    aU8VecLenTyped (macho_checked_write_sect_name_text_typed dst wp) = aU8VecLenTyped dst := by
  unfold macho_checked_write_sect_name_text_typed; repeat rw [put_u8_len]

private theorem write_seg_name_get_ne (dst : List Int) (wp j : Int) (hout : j < wp ∨ j ≥ wp + 6) :
    macho_checked_get_u8_typed (macho_checked_write_seg_name_text_typed dst wp) j =
      macho_checked_get_u8_typed dst j := by
  unfold macho_checked_write_seg_name_text_typed
  rw [put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega),
      put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega),
      put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega)]

private theorem write_sect_name_get_ne (dst : List Int) (wp j : Int) (hout : j < wp ∨ j ≥ wp + 6) :
    macho_checked_get_u8_typed (macho_checked_write_sect_name_text_typed dst wp) j =
      macho_checked_get_u8_typed dst j := by
  unfold macho_checked_write_sect_name_text_typed
  rw [put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega),
      put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega),
      put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega)]

private theorem zero_u8_loop_len (dst : List Int) (wp rem : Int) (hrem : rem ≥ 0) :
    aU8VecLenTyped (macho_checked_zero_u8_loop_typed dst wp rem hrem) = aU8VecLenTyped dst := by
  fun_induction macho_checked_zero_u8_loop_typed dst wp rem hrem
  · rfl
  · rename_i ih; rw [ih, put_u8_len]

private theorem zero_u8_loop_get_lt (dst : List Int) (wp rem : Int) (hrem : rem ≥ 0)
    (j : Int) (hj : j < wp) :
    macho_checked_get_u8_typed (macho_checked_zero_u8_loop_typed dst wp rem hrem) j =
      macho_checked_get_u8_typed dst j := by
  fun_induction macho_checked_zero_u8_loop_typed dst wp rem hrem
  · rfl
  · rename_i ih; rw [ih (by omega), put_u8_get_ne _ _ _ _ (by omega)]

private theorem zero_u8_loop_get_in (dst : List Int) (wp rem : Int) (hrem : rem ≥ 0) (j : Int)
    (hw0 : 0 ≤ wp) (hj0 : wp ≤ j) (hj1 : j < wp + rem) (hb : j < aU8VecLenTyped dst) :
    macho_checked_get_u8_typed (macho_checked_zero_u8_loop_typed dst wp rem hrem) j = 0 := by
  fun_induction macho_checked_zero_u8_loop_typed dst wp rem hrem generalizing j
  · omega
  · rename_i dst1 wp1 rem1 hrem1 hpos ih
    by_cases hjeq : j = wp1
    · rw [hjeq, zero_u8_loop_get_lt _ (wp1 + 1) (rem1 - 1) (by omega) wp1 (by omega)]
      exact put_u8_get_same dst1 wp1 0 hw0 (by omega) (by omega) (by omega)
    · have hlen1 : aU8VecLenTyped (macho_checked_put_u8_typed dst1 wp1 0) = aU8VecLenTyped dst1 :=
        put_u8_len dst1 wp1 0
      exact ih j (by omega) (by omega) (by omega) (by omega)

private theorem copy_u8_loop_len (src : List Int) (sp : Int) (dst : List Int) (wp rem : Int)
    (hrem : rem ≥ 0) :
    aU8VecLenTyped (macho_checked_copy_u8_loop_typed src sp dst wp rem hrem) = aU8VecLenTyped dst := by
  fun_induction macho_checked_copy_u8_loop_typed src sp dst wp rem hrem
  · rfl
  · rename_i ih; rw [ih, put_u8_len]

private theorem copy_u8_loop_get_lt (src : List Int) (sp : Int) (dst : List Int) (wp rem : Int)
    (hrem : rem ≥ 0) (j : Int) (hj : j < wp) :
    macho_checked_get_u8_typed (macho_checked_copy_u8_loop_typed src sp dst wp rem hrem) j =
      macho_checked_get_u8_typed dst j := by
  fun_induction macho_checked_copy_u8_loop_typed src sp dst wp rem hrem
  · rfl
  · rename_i ih; rw [ih (by omega), put_u8_get_ne _ _ _ _ (by omega)]

private theorem put_le32_bytes (dst : List Int) (p v b0 b1 b2 b3 : Int)
    (hp0 : 0 ≤ p) (hp4 : p + 4 ≤ aU8VecLenTyped dst)
    (h0 : aFxAndInt v 255 = b0) (h1 : aFxAndInt (aFxShrInt v 8) 255 = b1)
    (h2 : aFxAndInt (aFxShrInt v 16) 255 = b2) (h3 : aFxAndInt (aFxShrInt v 24) 255 = b3)
    (hb0 : 0 ≤ b0 ∧ b0 ≤ 255) (hb1 : 0 ≤ b1 ∧ b1 ≤ 255)
    (hb2 : 0 ≤ b2 ∧ b2 ≤ 255) (hb3 : 0 ≤ b3 ∧ b3 ≤ 255) :
    let d := macho_checked_put_le32_typed dst p v
    macho_checked_get_u8_typed d p = b0 ∧
    macho_checked_get_u8_typed d (p + 1) = b1 ∧
    macho_checked_get_u8_typed d (p + 2) = b2 ∧
    macho_checked_get_u8_typed d (p + 3) = b3 := by
  unfold macho_checked_put_le32_typed
  rw [h0, h1, h2, h3]
  have l0 : aU8VecLenTyped (macho_checked_put_u8_typed dst p b0) = aU8VecLenTyped dst := put_u8_len _ _ _
  have l1 : aU8VecLenTyped (macho_checked_put_u8_typed (macho_checked_put_u8_typed dst p b0) (p + 1) b1) =
      aU8VecLenTyped dst := by rw [put_u8_len, l0]
  have l2 : aU8VecLenTyped (macho_checked_put_u8_typed (macho_checked_put_u8_typed
      (macho_checked_put_u8_typed dst p b0) (p + 1) b1) (p + 2) b2) =
      aU8VecLenTyped dst := by rw [put_u8_len, l1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega),
        put_u8_get_ne _ _ _ _ (by omega), put_u8_get_same _ _ _ hp0 (by omega) hb0.1 hb0.2]
  · rw [put_u8_get_ne _ _ _ _ (by omega), put_u8_get_ne _ _ _ _ (by omega),
        put_u8_get_same _ _ _ (by omega) (by omega) hb1.1 hb1.2]
  · rw [put_u8_get_ne _ _ _ _ (by omega),
        put_u8_get_same _ _ _ (by omega) (by omega) hb2.1 hb2.2]
  · exact put_u8_get_same _ _ _ (by omega) (by omega) hb3.1 hb3.2

private theorem read_u32_put_le32_val (dst : List Int) (p v b0 b1 b2 b3 : Int)
    (hp0 : 0 ≤ p) (hp4 : p + 4 ≤ aU8VecLenTyped dst)
    (h0 : aFxAndInt v 255 = b0) (h1 : aFxAndInt (aFxShrInt v 8) 255 = b1)
    (h2 : aFxAndInt (aFxShrInt v 16) 255 = b2) (h3 : aFxAndInt (aFxShrInt v 24) 255 = b3)
    (hb0 : 0 ≤ b0 ∧ b0 ≤ 255) (hb1 : 0 ≤ b1 ∧ b1 ≤ 255)
    (hb2 : 0 ≤ b2 ∧ b2 ≤ 255) (hb3 : 0 ≤ b3 ∧ b3 ≤ 255)
    (hval : b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 = v) :
    macho_checked_read_u32_typed (macho_checked_put_le32_typed dst p v) p false = v := by
  have hb := put_le32_bytes dst p v b0 b1 b2 b3 hp0 hp4 h0 h1 h2 h3 hb0 hb1 hb2 hb3
  unfold macho_checked_read_u32_typed
  simp only [Bool.false_eq_true, ↓reduceDIte, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hval]

private theorem write_min64_hdr_len (dst : List Int) (wp cputype filetype : Int) :
    aU8VecLenTyped (macho_checked_write_min64_hdr_typed dst wp cputype filetype) = aU8VecLenTyped dst := by
  unfold macho_checked_write_min64_hdr_typed; dsimp only; repeat rw [put_le32_len]

private theorem write_min64_seg_len (dst : List Int) (wp filetype code_len : Int) :
    aU8VecLenTyped (macho_checked_write_min64_seg_typed dst wp filetype code_len) = aU8VecLenTyped dst := by
  unfold macho_checked_write_min64_seg_typed; dsimp only
  repeat first | rw [put_le32_len] | rw [put_le64_len] | rw [write_seg_name_len] | rw [write_sect_name_len]

private theorem write_min64_uuid_len (dst : List Int) (wp : Int) :
    aU8VecLenTyped (macho_checked_write_min64_uuid_typed dst wp) = aU8VecLenTyped dst := by
  unfold macho_checked_write_min64_uuid_typed; dsimp only; repeat rw [put_le32_len]

private theorem write_min64_uuid_get_lt (dst : List Int) (wp j : Int) (hj : j < wp) :
    macho_checked_get_u8_typed (macho_checked_write_min64_uuid_typed dst wp) j =
      macho_checked_get_u8_typed dst j := by
  unfold macho_checked_write_min64_uuid_typed; dsimp only
  repeat rw [put_le32_get_ne _ _ _ _ (by omega)]

private theorem write_min64_seg_get_lt (dst : List Int) (wp filetype code_len j : Int) (hj : j < wp) :
    macho_checked_get_u8_typed (macho_checked_write_min64_seg_typed dst wp filetype code_len) j =
      macho_checked_get_u8_typed dst j := by
  unfold macho_checked_write_min64_seg_typed; dsimp only
  repeat first
    | rw [put_le32_get_ne _ _ _ _ (by omega)]
    | rw [put_le64_get_ne _ _ _ _ (by omega)]
    | rw [write_seg_name_get_ne _ _ _ (by omega)]
    | rw [write_sect_name_get_ne _ _ _ (by omega)]

private theorem read_u32_le_of_eq (b1 b2 : List Int) (p : Int)
    (h0 : macho_checked_get_u8_typed b1 p = macho_checked_get_u8_typed b2 p)
    (h1 : macho_checked_get_u8_typed b1 (p + 1) = macho_checked_get_u8_typed b2 (p + 1))
    (h2 : macho_checked_get_u8_typed b1 (p + 2) = macho_checked_get_u8_typed b2 (p + 2))
    (h3 : macho_checked_get_u8_typed b1 (p + 3) = macho_checked_get_u8_typed b2 (p + 3)) :
    macho_checked_read_u32_typed b1 p false = macho_checked_read_u32_typed b2 p false := by
  unfold macho_checked_read_u32_typed; simp only [Bool.false_eq_true, ↓reduceDIte, h0, h1, h2, h3]

private theorem read_u64_le_of_eq (b1 b2 : List Int) (p : Int)
    (h0 : macho_checked_get_u8_typed b1 p = macho_checked_get_u8_typed b2 p)
    (h1 : macho_checked_get_u8_typed b1 (p + 1) = macho_checked_get_u8_typed b2 (p + 1))
    (h2 : macho_checked_get_u8_typed b1 (p + 2) = macho_checked_get_u8_typed b2 (p + 2))
    (h3 : macho_checked_get_u8_typed b1 (p + 3) = macho_checked_get_u8_typed b2 (p + 3))
    (h4 : macho_checked_get_u8_typed b1 (p + 4) = macho_checked_get_u8_typed b2 (p + 4))
    (h5 : macho_checked_get_u8_typed b1 (p + 5) = macho_checked_get_u8_typed b2 (p + 5))
    (h6 : macho_checked_get_u8_typed b1 (p + 6) = macho_checked_get_u8_typed b2 (p + 6))
    (h7 : macho_checked_get_u8_typed b1 (p + 7) = macho_checked_get_u8_typed b2 (p + 7)) :
    macho_checked_read_u64_at_typed b1 p false = macho_checked_read_u64_at_typed b2 p false := by
  unfold macho_checked_read_u64_at_typed; simp only [Bool.false_eq_true, ↓reduceDIte, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem read_u32_put_le32_skip (dst : List Int) (p q v : Int) (hout : q + 4 ≤ p ∨ q ≥ p + 4) :
    macho_checked_read_u32_typed (macho_checked_put_le32_typed dst p v) q false =
      macho_checked_read_u32_typed dst q false :=
  read_u32_le_of_eq _ _ _
    (put_le32_get_ne _ _ _ _ (by omega)) (put_le32_get_ne _ _ _ _ (by omega))
    (put_le32_get_ne _ _ _ _ (by omega)) (put_le32_get_ne _ _ _ _ (by omega))

private theorem read_u32_put_le64_skip (dst : List Int) (p q v : Int) (hout : q + 4 ≤ p ∨ q ≥ p + 8) :
    macho_checked_read_u32_typed (macho_checked_put_le64_typed dst p v) q false =
      macho_checked_read_u32_typed dst q false :=
  read_u32_le_of_eq _ _ _
    (put_le64_get_ne _ _ _ _ (by omega)) (put_le64_get_ne _ _ _ _ (by omega))
    (put_le64_get_ne _ _ _ _ (by omega)) (put_le64_get_ne _ _ _ _ (by omega))

private theorem read_u32_seg_name_skip (dst : List Int) (p q : Int) (hout : q + 4 ≤ p ∨ q ≥ p + 6) :
    macho_checked_read_u32_typed (macho_checked_write_seg_name_text_typed dst p) q false =
      macho_checked_read_u32_typed dst q false :=
  read_u32_le_of_eq _ _ _
    (write_seg_name_get_ne _ _ _ (by omega)) (write_seg_name_get_ne _ _ _ (by omega))
    (write_seg_name_get_ne _ _ _ (by omega)) (write_seg_name_get_ne _ _ _ (by omega))

private theorem read_u32_sect_name_skip (dst : List Int) (p q : Int) (hout : q + 4 ≤ p ∨ q ≥ p + 6) :
    macho_checked_read_u32_typed (macho_checked_write_sect_name_text_typed dst p) q false =
      macho_checked_read_u32_typed dst q false :=
  read_u32_le_of_eq _ _ _
    (write_sect_name_get_ne _ _ _ (by omega)) (write_sect_name_get_ne _ _ _ (by omega))
    (write_sect_name_get_ne _ _ _ (by omega)) (write_sect_name_get_ne _ _ _ (by omega))

private theorem read_u64_put_le32_skip (dst : List Int) (p q v : Int) (hout : q + 8 ≤ p ∨ q ≥ p + 4) :
    macho_checked_read_u64_at_typed (macho_checked_put_le32_typed dst p v) q false =
      macho_checked_read_u64_at_typed dst q false :=
  read_u64_le_of_eq _ _ _
    (put_le32_get_ne _ _ _ _ (by omega)) (put_le32_get_ne _ _ _ _ (by omega))
    (put_le32_get_ne _ _ _ _ (by omega)) (put_le32_get_ne _ _ _ _ (by omega))
    (put_le32_get_ne _ _ _ _ (by omega)) (put_le32_get_ne _ _ _ _ (by omega))
    (put_le32_get_ne _ _ _ _ (by omega)) (put_le32_get_ne _ _ _ _ (by omega))

private theorem read_u64_put_le64_skip (dst : List Int) (p q v : Int) (hout : q + 8 ≤ p ∨ q ≥ p + 8) :
    macho_checked_read_u64_at_typed (macho_checked_put_le64_typed dst p v) q false =
      macho_checked_read_u64_at_typed dst q false :=
  read_u64_le_of_eq _ _ _
    (put_le64_get_ne _ _ _ _ (by omega)) (put_le64_get_ne _ _ _ _ (by omega))
    (put_le64_get_ne _ _ _ _ (by omega)) (put_le64_get_ne _ _ _ _ (by omega))
    (put_le64_get_ne _ _ _ _ (by omega)) (put_le64_get_ne _ _ _ _ (by omega))
    (put_le64_get_ne _ _ _ _ (by omega)) (put_le64_get_ne _ _ _ _ (by omega))

private theorem read_u64_seg_name_skip (dst : List Int) (p q : Int) (hout : q + 8 ≤ p ∨ q ≥ p + 6) :
    macho_checked_read_u64_at_typed (macho_checked_write_seg_name_text_typed dst p) q false =
      macho_checked_read_u64_at_typed dst q false :=
  read_u64_le_of_eq _ _ _
    (write_seg_name_get_ne _ _ _ (by omega)) (write_seg_name_get_ne _ _ _ (by omega))
    (write_seg_name_get_ne _ _ _ (by omega)) (write_seg_name_get_ne _ _ _ (by omega))
    (write_seg_name_get_ne _ _ _ (by omega)) (write_seg_name_get_ne _ _ _ (by omega))
    (write_seg_name_get_ne _ _ _ (by omega)) (write_seg_name_get_ne _ _ _ (by omega))

private theorem read_u64_sect_name_skip (dst : List Int) (p q : Int) (hout : q + 8 ≤ p ∨ q ≥ p + 6) :
    macho_checked_read_u64_at_typed (macho_checked_write_sect_name_text_typed dst p) q false =
      macho_checked_read_u64_at_typed dst q false :=
  read_u64_le_of_eq _ _ _
    (write_sect_name_get_ne _ _ _ (by omega)) (write_sect_name_get_ne _ _ _ (by omega))
    (write_sect_name_get_ne _ _ _ (by omega)) (write_sect_name_get_ne _ _ _ (by omega))
    (write_sect_name_get_ne _ _ _ (by omega)) (write_sect_name_get_ne _ _ _ (by omega))
    (write_sect_name_get_ne _ _ _ (by omega)) (write_sect_name_get_ne _ _ _ (by omega))

private theorem read_u64_put_le64_val (dst : List Int) (p v lo hi b0 b1 b2 b3 b4 b5 b6 b7 : Int)
    (hp0 : 0 ≤ p) (hp8 : p + 8 ≤ aU8VecLenTyped dst)
    (hlo : Int.fmod v 4294967296 = lo) (hhi : Int.fdiv v 4294967296 = hi)
    (hl0 : aFxAndInt lo 255 = b0) (hl1 : aFxAndInt (aFxShrInt lo 8) 255 = b1)
    (hl2 : aFxAndInt (aFxShrInt lo 16) 255 = b2) (hl3 : aFxAndInt (aFxShrInt lo 24) 255 = b3)
    (hh0 : aFxAndInt hi 255 = b4) (hh1 : aFxAndInt (aFxShrInt hi 8) 255 = b5)
    (hh2 : aFxAndInt (aFxShrInt hi 16) 255 = b6) (hh3 : aFxAndInt (aFxShrInt hi 24) 255 = b7)
    (hr : 0 ≤ b0 ∧ b0 ≤ 255 ∧ 0 ≤ b1 ∧ b1 ≤ 255 ∧ 0 ≤ b2 ∧ b2 ≤ 255 ∧ 0 ≤ b3 ∧ b3 ≤ 255 ∧
          0 ≤ b4 ∧ b4 ≤ 255 ∧ 0 ≤ b5 ∧ b5 ≤ 255 ∧ 0 ≤ b6 ∧ b6 ≤ 255 ∧ 0 ≤ b7 ∧ b7 < 16)
    (hval : (b4 + b5 * 256 + b6 * 65536 + b7 * 16777216) * 4294967296 +
            (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216) = v) :
    macho_checked_read_u64_at_typed (macho_checked_put_le64_typed dst p v) p false = v := by
  unfold macho_checked_put_le64_typed
  dsimp only
  rw [hlo, hhi]
  have d1_len : aU8VecLenTyped (macho_checked_put_le32_typed dst p lo) = aU8VecLenTyped dst :=
    put_le32_len _ _ _
  have hb_lo := put_le32_bytes dst p lo b0 b1 b2 b3 hp0 (by omega) hl0 hl1 hl2 hl3
    ⟨hr.1, hr.2.1⟩ ⟨hr.2.2.1, hr.2.2.2.1⟩ ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.1⟩ ⟨hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1⟩
  have hb_hi := put_le32_bytes (macho_checked_put_le32_typed dst p lo) (p + 4) hi b4 b5 b6 b7
    (by omega) (by omega) hh0 hh1 hh2 hh3
    ⟨hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hr.2.2.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by omega⟩
  have g0 : macho_checked_get_u8_typed (macho_checked_put_le32_typed (macho_checked_put_le32_typed dst p lo) (p + 4) hi) p = b0 := by
    rw [put_le32_get_ne _ _ _ _ (by omega)]; exact hb_lo.1
  have g1 : macho_checked_get_u8_typed (macho_checked_put_le32_typed (macho_checked_put_le32_typed dst p lo) (p + 4) hi) (p + 1) = b1 := by
    rw [put_le32_get_ne _ _ _ _ (by omega)]; exact hb_lo.2.1
  have g2 : macho_checked_get_u8_typed (macho_checked_put_le32_typed (macho_checked_put_le32_typed dst p lo) (p + 4) hi) (p + 2) = b2 := by
    rw [put_le32_get_ne _ _ _ _ (by omega)]; exact hb_lo.2.2.1
  have g3 : macho_checked_get_u8_typed (macho_checked_put_le32_typed (macho_checked_put_le32_typed dst p lo) (p + 4) hi) (p + 3) = b3 := by
    rw [put_le32_get_ne _ _ _ _ (by omega)]; exact hb_lo.2.2.2
  have g4 : macho_checked_get_u8_typed (macho_checked_put_le32_typed (macho_checked_put_le32_typed dst p lo) (p + 4) hi) (p + 4) = b4 :=
    hb_hi.1
  have g5 : macho_checked_get_u8_typed (macho_checked_put_le32_typed (macho_checked_put_le32_typed dst p lo) (p + 4) hi) (p + 5) = b5 := by
    have := hb_hi.2.1; rwa [show p + 4 + 1 = p + 5 by omega] at this
  have g6 : macho_checked_get_u8_typed (macho_checked_put_le32_typed (macho_checked_put_le32_typed dst p lo) (p + 4) hi) (p + 6) = b6 := by
    have := hb_hi.2.2.1; rwa [show p + 4 + 2 = p + 6 by omega] at this
  have g7 : macho_checked_get_u8_typed (macho_checked_put_le32_typed (macho_checked_put_le32_typed dst p lo) (p + 4) hi) (p + 7) = b7 := by
    have := hb_hi.2.2.2; rwa [show p + 4 + 3 = p + 7 by omega] at this
  unfold macho_checked_read_u64_at_typed
  simp only [Bool.false_eq_true, ↓reduceDIte, g0, g1, g2, g3, g4, g5, g6, g7,
             show ¬ (b7 ≥ 16) by omega, hval]

private theorem aFxWrap_small (n : Int) (h0 : 0 ≤ n) (h1 : n < 256) : aFxWrap n = n := by
  unfold aFxWrap aFxModVal aFxHalf
  have hm : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt h0 (by omega)
  dsimp only; rw [hm]
  simp only [show ¬ (n ≥ 1152921504606846976) by omega, ↓reduceIte]

private theorem aFxAndInt_byte (v : Int) (h0 : 0 ≤ v) (h1 : v < 256) : aFxAndInt v 255 = v := by
  unfold aFxAndInt aFxModVal
  have hm1 : Int.emod v 2305843009213693952 = v := Int.emod_eq_of_lt h0 (by omega)
  have hm2 : Int.emod 255 2305843009213693952 = 255 := by decide
  rw [hm1, hm2]
  have hv : v.toNat < 256 := by omega
  have hand : v.toNat &&& (255 : Int).toNat = v.toNat := by
    have hmod : v.toNat % 2 ^ 8 = v.toNat := Nat.mod_eq_of_lt hv
    have h255 : (255 : Int).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod, hmod]
  rw [hand, Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0]
  exact aFxWrap_small v h0 h1

private theorem aFxShrInt_byte_zero (v s : Int) (h0 : 0 ≤ v) (h1 : v < 256) (hs : s = 8 ∨ s = 16 ∨ s = 24) :
    aFxShrInt v s = 0 := by
  unfold aFxShrInt
  rw [aFxWrap_small v h0 h1]
  rcases hs with rfl | rfl | rfl
  · have h8 : (Int.emod (aFxWrap 8) 64).toNat = 8 := by decide
    have hd : Int.fdiv v ((2 : Int) ^ 8) = 0 := by rw [Int.fdiv_eq_ediv]; omega
    dsimp only; rw [h8, hd]; exact aFxWrap_small 0 (by omega) (by omega)
  · have h16 : (Int.emod (aFxWrap 16) 64).toNat = 16 := by decide
    have hd : Int.fdiv v ((2 : Int) ^ 16) = 0 := by rw [Int.fdiv_eq_ediv]; omega
    dsimp only; rw [h16, hd]; exact aFxWrap_small 0 (by omega) (by omega)
  · have h24 : (Int.emod (aFxWrap 24) 64).toNat = 24 := by decide
    have hd : Int.fdiv v ((2 : Int) ^ 24) = 0 := by rw [Int.fdiv_eq_ediv]; omega
    dsimp only; rw [h24, hd]; exact aFxWrap_small 0 (by omega) (by omega)

private theorem read_u32_put_le32_byte (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp4 : p + 4 ≤ aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v < 256) :
    macho_checked_read_u32_typed (macho_checked_put_le32_typed dst p v) p false = v :=
  read_u32_put_le32_val dst p v v 0 0 0 hp0 hp4
    (aFxAndInt_byte v hv0 hv1)
    (by rw [aFxShrInt_byte_zero v 8 hv0 hv1 (Or.inl rfl)]; exact aFxAndInt_byte 0 (by omega) (by omega))
    (by rw [aFxShrInt_byte_zero v 16 hv0 hv1 (Or.inr (Or.inl rfl))]; exact aFxAndInt_byte 0 (by omega) (by omega))
    (by rw [aFxShrInt_byte_zero v 24 hv0 hv1 (Or.inr (Or.inr rfl))]; exact aFxAndInt_byte 0 (by omega) (by omega))
    ⟨hv0, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)

private theorem read_u64_put_le64_byte (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp8 : p + 8 ≤ aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v < 256) :
    macho_checked_read_u64_at_typed (macho_checked_put_le64_typed dst p v) p false = v :=
  read_u64_put_le64_val dst p v v 0 v 0 0 0 0 0 0 0 hp0 hp8
    (by rw [Int.fmod_eq_emod]; omega)
    (by rw [Int.fdiv_eq_ediv]; omega)
    (aFxAndInt_byte v hv0 hv1)
    (by rw [aFxShrInt_byte_zero v 8 hv0 hv1 (Or.inl rfl)]; exact aFxAndInt_byte 0 (by omega) (by omega))
    (by rw [aFxShrInt_byte_zero v 16 hv0 hv1 (Or.inr (Or.inl rfl))]; exact aFxAndInt_byte 0 (by omega) (by omega))
    (by rw [aFxShrInt_byte_zero v 24 hv0 hv1 (Or.inr (Or.inr rfl))]; exact aFxAndInt_byte 0 (by omega) (by omega))
    (aFxAndInt_byte 0 (by omega) (by omega))
    (by rw [aFxShrInt_byte_zero 0 8 (by omega) (by omega) (Or.inl rfl)]; exact aFxAndInt_byte 0 (by omega) (by omega))
    (by rw [aFxShrInt_byte_zero 0 16 (by omega) (by omega) (Or.inr (Or.inl rfl))]; exact aFxAndInt_byte 0 (by omega) (by omega))
    (by rw [aFxShrInt_byte_zero 0 24 (by omega) (by omega) (Or.inr (Or.inr rfl))]; exact aFxAndInt_byte 0 (by omega) (by omega))
    (by omega) (by omega)

/-! ## Section 7: Concrete Witness Buffers & End-to-End Proofs (Theorems 22-26) -/

private theorem read_u32_sparse (n : Nat) (f : Nat → Int) (p : Int) (be : Bool)
    (hp0 : 0 ≤ p) (hp4 : p + 4 ≤ (n : Int))
    (h0 : 0 ≤ f p.toNat ∧ f p.toNat < 256)
    (h1 : 0 ≤ f (p + 1).toNat ∧ f (p + 1).toNat < 256)
    (h2 : 0 ≤ f (p + 2).toNat ∧ f (p + 2).toNat < 256)
    (h3 : 0 ≤ f (p + 3).toNat ∧ f (p + 3).toNat < 256) :
    macho_checked_read_u32_typed (sparseBuf n f) p be =
      if be then
        (((f p.toNat * 16777216) + (f (p + 1).toNat * 65536)) + (f (p + 2).toNat * 256)) + f (p + 3).toNat
      else
        (((f p.toNat + (f (p + 1).toNat * 256)) + (f (p + 2).toNat * 65536)) + (f (p + 3).toNat * 16777216)) := by
  unfold macho_checked_read_u32_typed
  rw [sparseBuf_get n f p hp0 (by omega) h0.1 h0.2,
      sparseBuf_get n f (p + 1) (by omega) (by omega) h1.1 h1.2,
      sparseBuf_get n f (p + 2) (by omega) (by omega) h2.1 h2.2,
      sparseBuf_get n f (p + 3) (by omega) (by omega) h3.1 h3.2]
  cases be <;> rfl

private theorem read_u64_sparse_le (n : Nat) (f : Nat → Int) (p : Int)
    (hp0 : 0 ≤ p) (hp8 : p + 8 ≤ (n : Int))
    (h0 : 0 ≤ f p.toNat ∧ f p.toNat < 256)
    (h1 : 0 ≤ f (p + 1).toNat ∧ f (p + 1).toNat < 256)
    (h2 : 0 ≤ f (p + 2).toNat ∧ f (p + 2).toNat < 256)
    (h3 : 0 ≤ f (p + 3).toNat ∧ f (p + 3).toNat < 256)
    (h4 : 0 ≤ f (p + 4).toNat ∧ f (p + 4).toNat < 256)
    (h5 : 0 ≤ f (p + 5).toNat ∧ f (p + 5).toNat < 256)
    (h6 : 0 ≤ f (p + 6).toNat ∧ f (p + 6).toNat < 256)
    (h7 : 0 ≤ f (p + 7).toNat ∧ f (p + 7).toNat < 16) :
    macho_checked_read_u64_at_typed (sparseBuf n f) p false =
      ((f (p + 4).toNat + f (p + 5).toNat * 256 + f (p + 6).toNat * 65536 + f (p + 7).toNat * 16777216) *
        4294967296) +
      (f p.toNat + f (p + 1).toNat * 256 + f (p + 2).toNat * 65536 + f (p + 3).toNat * 16777216) := by
  unfold macho_checked_read_u64_at_typed
  simp only [Bool.false_eq_true, ↓reduceDIte]
  rw [sparseBuf_get n f p hp0 (by omega) h0.1 h0.2,
      sparseBuf_get n f (p + 1) (by omega) (by omega) h1.1 h1.2,
      sparseBuf_get n f (p + 2) (by omega) (by omega) h2.1 h2.2,
      sparseBuf_get n f (p + 3) (by omega) (by omega) h3.1 h3.2,
      sparseBuf_get n f (p + 4) (by omega) (by omega) h4.1 h4.2,
      sparseBuf_get n f (p + 5) (by omega) (by omega) h5.1 h5.2,
      sparseBuf_get n f (p + 6) (by omega) (by omega) h6.1 h6.2,
      sparseBuf_get n f (p + 7) (by omega) (by omega) h7.1 (by omega)]
  simp only [show ¬ (f (p + 7).toNat ≥ 16) by omega, ↓reduceDIte]

private theorem write_min64_hdr_reads (d0 : List Int) (cputype : Int)
    (hcpu : cputype = 16777228 ∨ cputype = 16777223) (hd0 : aU8VecLenTyped d0 ≥ 208) :
    let d1 := macho_checked_write_min64_hdr_typed d0 0 cputype 2
    macho_checked_get_u8_typed d1 0 = 207 ∧ macho_checked_get_u8_typed d1 1 = 250 ∧
    macho_checked_get_u8_typed d1 2 = 237 ∧ macho_checked_get_u8_typed d1 3 = 254 ∧
    macho_checked_read_u32_typed d1 4 false = cputype ∧
    macho_checked_read_u32_typed d1 12 false = 2 ∧
    macho_checked_read_u32_typed d1 16 false = 2 ∧
    macho_checked_read_u32_typed d1 20 false = 176 ∧
    macho_checked_read_u32_typed d1 24 false = 2097285 ∧
    macho_checked_read_u32_typed d1 28 false = 0 := by
  dsimp only [macho_checked_write_min64_hdr_typed]
  have hb := put_le32_bytes d0 0 4277009103 207 250 237 254 (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega)]; exact hb.1
  · rw [put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega)]; exact hb.2.1
  · rw [put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega)]; exact hb.2.2.1
  · rw [put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega), put_le32_get_ne _ _ _ _ (by omega),
        put_le32_get_ne _ _ _ _ (by omega)]; exact hb.2.2.2
  · repeat rw [read_u32_put_le32_skip _ _ _ _ (by decide)]
    rcases hcpu with rfl | rfl
    · exact read_u32_put_le32_val _ 4 16777228 12 0 0 1 (by omega) (by simp only [put_le32_len]; omega)
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact read_u32_put_le32_val _ 4 16777223 7 0 0 1 (by omega) (by simp only [put_le32_len]; omega)
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · repeat rw [read_u32_put_le32_skip _ _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 12 2 (by omega) (by simp only [put_le32_len]; omega) (by omega) (by omega)
  · repeat rw [read_u32_put_le32_skip _ _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 16 2 (by omega) (by simp only [put_le32_len]; omega) (by omega) (by omega)
  · repeat rw [read_u32_put_le32_skip _ _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 20 176 (by omega) (by simp only [put_le32_len]; omega) (by omega) (by omega)
  · repeat rw [read_u32_put_le32_skip _ _ _ _ (by decide)]
    exact read_u32_put_le32_val _ 24 2097285 133 0 32 0 (by omega) (by simp only [put_le32_len]; omega)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact read_u32_put_le32_byte _ 28 0 (by omega) (by simp only [put_le32_len]; omega) (by omega) (by omega)

private theorem write_min64_seg_reads (d1 : List Int) (code_len : Int)
    (hcl : code_len = 0 ∨ code_len = 4) (hd1 : aU8VecLenTyped d1 ≥ 208) :
    let d2 := macho_checked_write_min64_seg_typed d1 32 2 code_len
    macho_checked_read_u32_typed d2 32 false = 25 ∧
    macho_checked_read_u32_typed d2 36 false = 152 ∧
    macho_checked_read_u64_at_typed d2 56 false = 4294967296 ∧
    macho_checked_read_u64_at_typed d2 64 false = 208 + code_len ∧
    macho_checked_read_u64_at_typed d2 72 false = 0 ∧
    macho_checked_read_u64_at_typed d2 80 false = 208 + code_len ∧
    macho_checked_read_u32_typed d2 88 false = 5 ∧
    macho_checked_read_u32_typed d2 92 false = 5 ∧
    macho_checked_read_u32_typed d2 96 false = 1 ∧
    macho_checked_read_u64_at_typed d2 136 false = 4294967504 ∧
    macho_checked_read_u64_at_typed d2 144 false = code_len ∧
    macho_checked_read_u32_typed d2 152 false = (if _h : code_len > 0 then 208 else 0) ∧
    macho_checked_read_u32_typed d2 168 false = 2147484672 := by
  dsimp only [macho_checked_write_min64_seg_typed]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat first | rw [read_u32_put_le32_skip _ _ _ _ (by decide)] | rw [read_u32_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u32_seg_name_skip _ _ _ (by decide)] | rw [read_u32_sect_name_skip _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 32 25 (by omega) (by omega) (by omega) (by omega)
  · repeat first | rw [read_u32_put_le32_skip _ _ _ _ (by decide)] | rw [read_u32_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u32_seg_name_skip _ _ _ (by decide)] | rw [read_u32_sect_name_skip _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 36 152 (by omega) (by rw [put_le32_len]; omega) (by omega) (by omega)
  · repeat first | rw [read_u64_put_le32_skip _ _ _ _ (by decide)] | rw [read_u64_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u64_seg_name_skip _ _ _ (by decide)] | rw [read_u64_sect_name_skip _ _ _ (by decide)]
    exact read_u64_put_le64_val _ 56 4294967296 0 1 0 0 0 0 1 0 0 0 (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  · repeat first | rw [read_u64_put_le32_skip _ _ _ _ (by decide)] | rw [read_u64_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u64_seg_name_skip _ _ _ (by decide)] | rw [read_u64_sect_name_skip _ _ _ (by decide)]
    exact read_u64_put_le64_byte _ 64 (208 + code_len) (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega) (by omega) (by omega)
  · repeat first | rw [read_u64_put_le32_skip _ _ _ _ (by decide)] | rw [read_u64_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u64_seg_name_skip _ _ _ (by decide)] | rw [read_u64_sect_name_skip _ _ _ (by decide)]
    exact read_u64_put_le64_byte _ 72 0 (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega) (by omega) (by omega)
  · repeat first | rw [read_u64_put_le32_skip _ _ _ _ (by decide)] | rw [read_u64_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u64_seg_name_skip _ _ _ (by decide)] | rw [read_u64_sect_name_skip _ _ _ (by decide)]
    exact read_u64_put_le64_byte _ 80 (208 + code_len) (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega) (by omega) (by omega)
  · repeat first | rw [read_u32_put_le32_skip _ _ _ _ (by decide)] | rw [read_u32_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u32_seg_name_skip _ _ _ (by decide)] | rw [read_u32_sect_name_skip _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 88 5 (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega) (by omega) (by omega)
  · repeat first | rw [read_u32_put_le32_skip _ _ _ _ (by decide)] | rw [read_u32_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u32_seg_name_skip _ _ _ (by decide)] | rw [read_u32_sect_name_skip _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 92 5 (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega) (by omega) (by omega)
  · repeat first | rw [read_u32_put_le32_skip _ _ _ _ (by decide)] | rw [read_u32_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u32_seg_name_skip _ _ _ (by decide)] | rw [read_u32_sect_name_skip _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 96 1 (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega) (by omega) (by omega)
  · repeat first | rw [read_u64_put_le32_skip _ _ _ _ (by decide)] | rw [read_u64_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u64_seg_name_skip _ _ _ (by decide)] | rw [read_u64_sect_name_skip _ _ _ (by decide)]
    exact read_u64_put_le64_val _ 136 4294967504 208 1 208 0 0 0 1 0 0 0 (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  · repeat first | rw [read_u64_put_le32_skip _ _ _ _ (by decide)] | rw [read_u64_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u64_seg_name_skip _ _ _ (by decide)] | rw [read_u64_sect_name_skip _ _ _ (by decide)]
    exact read_u64_put_le64_byte _ 144 code_len (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega) (by omega) (by omega)
  · repeat first | rw [read_u32_put_le32_skip _ _ _ _ (by decide)] | rw [read_u32_put_le64_skip _ _ _ _ (by decide)]
                 | rw [read_u32_seg_name_skip _ _ _ (by decide)] | rw [read_u32_sect_name_skip _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 152 (if _h : code_len > 0 then 208 else 0) (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega)
      (by split <;> omega) (by split <;> omega)
  · exact read_u32_put_le32_val _ 168 2147484672 0 4 0 128 (by omega)
      (by simp only [put_le32_len, put_le64_len, write_seg_name_len, write_sect_name_len]; omega)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem write_min64_uuid_reads (d2 : List Int) (hd2 : aU8VecLenTyped d2 ≥ 208) :
    let d3 := macho_checked_write_min64_uuid_typed d2 184
    macho_checked_read_u32_typed d3 184 false = 27 ∧
    macho_checked_read_u32_typed d3 188 false = 24 := by
  dsimp only [macho_checked_write_min64_uuid_typed]
  constructor
  · repeat rw [read_u32_put_le32_skip _ _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 184 27 (by omega) (by omega) (by omega) (by omega)
  · repeat rw [read_u32_put_le32_skip _ _ _ _ (by decide)]
    exact read_u32_put_le32_byte _ 188 24 (by omega) (by rw [put_le32_len]; omega) (by omega) (by omega)

private theorem validate_min64_exe_of_fields
    (enc mt : List Int) (cputype code_len : Int)
    (hcpu : cputype = 16777228 ∨ cputype = 16777223)
    (hcl : code_len = 0 ∨ code_len = 4)
    (hmt : aI64VecLenTyped mt ≥ 10)
    (lenc : aU8VecLenTyped enc = 208 + code_len)
    (hle_mag : macho_checked_is_macho64_le_p_typed enc 0 = true)
    (hbe_mag : macho_checked_is_macho64_be_p_typed enc 0 = false)
    (hfat_mag : macho_checked_is_fat_magic_p_typed enc 0 = false)
    (hf_cpu : macho_checked_read_u32_typed enc 4 false = cputype)
    (hf_ft : macho_checked_read_u32_typed enc 12 false = 2)
    (hf_ncmds : macho_checked_read_u32_typed enc 16 false = 2)
    (hf_szcmds : macho_checked_read_u32_typed enc 20 false = 176)
    (hf_mhf : macho_checked_read_u32_typed enc 24 false = 2097285)
    (hf_res : macho_checked_read_u32_typed enc 28 false = 0)
    (hf_seg_cmd : macho_checked_read_u32_typed enc 32 false = 25)
    (hf_seg_sz : macho_checked_read_u32_typed enc 36 false = 152)
    (hf_vmaddr : macho_checked_read_u64_at_typed enc 56 false = 4294967296)
    (hf_vmsize : macho_checked_read_u64_at_typed enc 64 false = 208 + code_len)
    (hf_fileoff : macho_checked_read_u64_at_typed enc 72 false = 0)
    (hf_filesize : macho_checked_read_u64_at_typed enc 80 false = 208 + code_len)
    (hf_maxprot : macho_checked_read_u32_typed enc 88 false = 5)
    (hf_initprot : macho_checked_read_u32_typed enc 92 false = 5)
    (hf_nsects : macho_checked_read_u32_typed enc 96 false = 1)
    (hf_saddr : macho_checked_read_u64_at_typed enc 136 false = 4294967504)
    (hf_ssz : macho_checked_read_u64_at_typed enc 144 false = code_len)
    (hf_soff : macho_checked_read_u32_typed enc 152 false = (if _h : code_len > 0 then 208 else 0))
    (hf_sfl : macho_checked_read_u32_typed enc 168 false = 2147484672)
    (hf_ucmd : macho_checked_read_u32_typed enc 184 false = 27)
    (hf_usz : macho_checked_read_u32_typed enc 188 false = 24) :
    macho_checked_macho_validate_into_typed enc 0 (208 + code_len) 15 16 16 4 mt =
      macho_checked_meta_write_typed mt (208 + code_len) 0 1 cputype 2 2 1 1 2097285 72 := by
  have hseg_ok : macho_checked_validate_segment64_typed enc 0 (208 + code_len) false 15 32 152 0 0 16 0 = 1 := by
    unfold macho_checked_validate_segment64_typed
    simp only [show ¬ ((152 : Int) < 72) by omega, ↓reduceDIte, Int.zero_add,
               show (32 : Int) + 24 = 56 by omega, show (32 : Int) + 32 = 64 by omega,
               show (32 : Int) + 40 = 72 by omega, show (32 : Int) + 48 = 80 by omega,
               show (32 : Int) + 56 = 88 by omega, show (32 : Int) + 60 = 92 by omega,
               show (32 : Int) + 64 = 96 by omega, show (32 : Int) + 72 = 104 by omega,
               hf_vmaddr, hf_vmsize, hf_fileoff, hf_filesize, hf_maxprot, hf_initprot, hf_nsects]
    have hsp : macho_checked_span_in_slice_p_typed 0 (208 + code_len) (208 + code_len) = true := by
      rcases hcl with rfl | rfl <;> decide
    have hvmo : ¬ (208 + code_len > macho_checked_max_fixnum_typed - 4294967296) := by
      unfold macho_checked_max_fixnum_typed; omega
    simp only [hsp, hvmo,
               show ¬ ((1 : Int) < 0) by omega, show ¬ ((1 : Int) > 16) by omega,
               show ¬ ((1 : Int) > 16 - 0) by omega, show 72 + 80 * (1 : Int) = 152 by omega,
               show ¬ ((4294967296 : Int) < 0) by omega, show ¬ (208 + code_len < 0) by omega,
               show ¬ (208 + code_len > 208 + code_len) by omega,
               show ¬ ((0 : Int) < 0) by omega, show ¬ ((5 : Int) > 7) by omega,
               show aFxAndInt 5 5 = 5 by decide,
               show macho_checked_flag_set_p_typed 15 2 = true by decide,
               show macho_checked_wx_prot_p_typed 5 = false by decide,
               decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    have hsects : macho_checked_validate_sects_loop_typed enc (208 + code_len) false 104 4294967296 (208 + code_len) 0 (208 + code_len) 1 (by omega) = 0 := by
      rw [macho_checked_validate_sects_loop_typed]
      simp only [show ¬ ((1 : Int) ≤ 0) by omega, ↓reduceDIte,
                 show (104 : Int) + 32 = 136 by omega, show (104 : Int) + 40 = 144 by omega,
                 show (104 : Int) + 48 = 152 by omega, show (104 : Int) + 64 = 168 by omega,
                 show (104 : Int) + 80 = 184 by omega, show (1 : Int) - 1 = 0 by omega,
                 hf_saddr, hf_ssz, hf_soff, hf_sfl]
      rcases hcl with rfl | rfl
      · rw [macho_checked_validate_sects_loop_typed]
        simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]; decide
      · rw [macho_checked_validate_sects_loop_typed]
        simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte]; decide
    simp only [hsects, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
    rcases hcl with rfl | rfl <;> decide
  unfold macho_checked_macho_validate_into_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte,
             show macho_checked_check_bounds_typed (aU8VecLenTyped enc) 0 (208 + code_len) = true by
               rw [lenc]; rcases hcl with rfl | rfl <;> decide,
             show macho_checked_macho_flags_valid_p_typed 15 = true by decide,
             Bool.not_true, Bool.false_eq_true, decide_false,
             show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
             show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
             show ¬ ((208 + code_len) < 8) by omega,
             hfat_mag, hle_mag, Int.sub_zero]
  unfold macho_checked_validate_macho64_slice_typed
  simp only [show ¬ (208 + code_len < 32) by omega, hle_mag, hbe_mag,
             Bool.not_true, Bool.false_eq_true, ↓reduceDIte, Int.zero_add,
             hf_cpu, hf_ft, hf_ncmds, hf_szcmds, hf_mhf, hf_res]
  have hcpu_ok : macho_checked_cputype_allowed_p_typed cputype 15 = true := by
    rcases hcpu with rfl | rfl <;> decide
  have hpie_ok : macho_checked_pie_set_p_typed 2097285 = true := by decide
  simp only [hcpu_ok, hpie_ok,
             show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
             show ¬ ((2 : Int) < 0) by omega, show ¬ ((2 : Int) > 16) by omega,
             show ¬ ((176 : Int) > 208 + code_len - 32) by omega,
             show (!decide ((0 : Int) = 0)) = false by decide,
             show (!decide (Int.fmod 176 8 = 0)) = false by decide,
             show macho_checked_flag_set_p_typed 15 4 = true by decide,
             decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  simp only [show macho_checked_feat_or_typed 0 64 = 64 by decide]
  rw [macho_checked_scan_cmds_loop_typed]
  simp only [show ¬ ((2 : Int) ≤ 0) by omega, show ¬ ((176 : Int) < 8) by omega, ↓reduceDIte,
             Int.zero_add, show (32 : Int) + 4 = 36 by omega, hf_seg_cmd, hf_seg_sz,
             show ((decide ((152 : Int) < 8)) || (!decide (Int.fmod 152 8 = 0)) || decide ((152 : Int) > 176)) = false by decide,
             hseg_ok, show ¬ ((1 : Int) < 0) by omega,
             show (32 : Int) + 24 = 56 by omega, show (32 : Int) + 32 = 64 by omega,
             show (32 : Int) + 40 = 72 by omega, show (32 : Int) + 48 = 80 by omega,
             hf_vmaddr, hf_vmsize, hf_fileoff, hf_filesize,
             show (208 + code_len > 0) by omega,
             show (32 : Int) + 152 = 184 by omega, show (176 : Int) - 152 = 24 by omega,
             show (0 : Int) + 1 = 1 by omega, show (2 : Int) - 1 = 1 by omega, Bool.false_eq_true]
  rw [macho_checked_scan_cmds_loop_typed]
  simp only [show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((24 : Int) < 8) by omega, ↓reduceDIte,
             Int.zero_add, show (184 : Int) + 4 = 188 by omega, hf_ucmd, hf_usz]
  simp only [show (decide False || !decide (Int.fmod 24 8 = 0) || decide ((24 : Int) > 24)) = false by decide,
             show ¬ ((27 : Int) = 25) by omega,
             (macho_dup_main_and_uuid_rc_neg11 enc 184 (208 + code_len) (32 + 176) false 24 0).2.2.2.2,
             show ¬ ((0 : Int) < 0) by omega,
             show macho_checked_cmd_feat_bit_typed 27 = 8 by decide,
             show macho_checked_feat_or_typed 64 8 = 72 by decide,
             show macho_checked_cmd_seen_bit_typed 27 = 0 by decide,
             show macho_checked_feat_or_typed 0 0 = 0 by decide,
             show (184 : Int) + 24 = 208 by omega, show (24 : Int) - 24 = 0 by omega,
             show (1 : Int) - 1 = 0 by omega, Bool.false_eq_true, ↓reduceDIte]
  rw [macho_checked_scan_cmds_loop_typed]
  simp only [show (0 : Int) ≤ 0 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]

private theorem encode_min64_roundtrip_exe
    (cputype code_len total : Int) (code dst mt : List Int)
    (hcpu : cputype = 16777228 ∨ cputype = 16777223)
    (hcl : code_len = 0 ∨ code_len = 4)
    (htot : total = 208 + code_len)
    (hcode_len : aU8VecLenTyped code = code_len)
    (hdst_len : aU8VecLenTyped dst = total)
    (hmt_len : aI64VecLenTyped mt ≥ 10) :
    let enc := macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0
    aU8VecLenTyped enc = total ∧
    macho_checked_macho_validate_into_typed enc 0 total 15 16 16 4 mt =
      macho_checked_meta_write_typed mt total 0 1 cputype 2 2 1 1 2097285 72 := by
  subst htot
  have hspan : macho_checked_check_span_typed (aU8VecLenTyped code) 0 code_len = true := by
    rw [hcode_len]; rcases hcl with rfl | rfl <;> decide
  have hchk : macho_checked_macho_encode_min64_check_typed cputype 2 code_len (aU8VecLenTyped dst) 0 =
      208 + code_len := by
    rw [hdst_len]; rcases hcpu with rfl | rfl <;> rcases hcl with rfl | rfl <;> decide
  let d0 := macho_checked_zero_u8_loop_typed dst 0 208 (by omega)
  let d1 := macho_checked_write_min64_hdr_typed d0 0 cputype 2
  let d2 := macho_checked_write_min64_seg_typed d1 32 2 code_len
  let d3 := macho_checked_write_min64_uuid_typed d2 184
  have ld0 : aU8VecLenTyped d0 = 208 + code_len := by rw [zero_u8_loop_len, hdst_len]
  have ld1 : aU8VecLenTyped d1 = 208 + code_len := by rw [write_min64_hdr_len, ld0]
  have ld2 : aU8VecLenTyped d2 = 208 + code_len := by rw [write_min64_seg_len, ld1]
  have ld3 : aU8VecLenTyped d3 = 208 + code_len := by rw [write_min64_uuid_len, ld2]
  have henc_eq : macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0 =
      if _h : code_len ≤ 0 then d3 else macho_checked_copy_u8_loop_typed code 0 d3 208 code_len (by omega) := by
    unfold macho_checked_macho_encode_min64_into_typed
    simp only [hspan, hchk, Bool.not_true, Bool.false_eq_true, show ¬ (208 + code_len < 0) by omega,
               decide_false, ↓reduceDIte, Int.zero_add]
    rfl
  have lenc : aU8VecLenTyped (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) =
      208 + code_len := by
    rw [henc_eq]; split
    · exact ld3
    · rw [copy_u8_loop_len, ld3]
  have hget_lt208 : ∀ j : Int, j < 208 →
      macho_checked_get_u8_typed (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) j =
        macho_checked_get_u8_typed d3 j := by
    intro j hj; rw [henc_eq]; split
    · rfl
    · exact copy_u8_loop_get_lt _ _ _ _ _ _ j hj
  have hget_lt184 : ∀ j : Int, j < 184 →
      macho_checked_get_u8_typed (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) j =
        macho_checked_get_u8_typed d2 j := by
    intro j hj; rw [hget_lt208 j (by omega)]; exact write_min64_uuid_get_lt _ 184 j hj
  have hget_lt32 : ∀ j : Int, j < 32 →
      macho_checked_get_u8_typed (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) j =
        macho_checked_get_u8_typed d1 j := by
    intro j hj; rw [hget_lt184 j (by omega)]; exact write_min64_seg_get_lt _ 32 2 code_len j hj
  have h1 := write_min64_hdr_reads d0 cputype hcpu (by rw [ld0]; omega)
  have h2 := write_min64_seg_reads d1 code_len hcl (by rw [ld1]; omega)
  have h3 := write_min64_uuid_reads d2 (by rw [ld2]; omega)
  have hle_mag : macho_checked_is_macho64_le_p_typed
      (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) 0 = true := by
    unfold macho_checked_is_macho64_le_p_typed
    simp only [Int.zero_add]
    rw [hget_lt32 0 (by omega), hget_lt32 1 (by omega), hget_lt32 2 (by omega), hget_lt32 3 (by omega),
        h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1]; decide
  have hbe_mag : macho_checked_is_macho64_be_p_typed
      (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) 0 = false := by
    unfold macho_checked_is_macho64_be_p_typed
    rw [hget_lt32 0 (by omega), h1.1]; simp only [show ¬ ((207 : Int) = 254) by omega, ↓reduceDIte]
  have hfat_mag : macho_checked_is_fat_magic_p_typed
      (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) 0 = false := by
    unfold macho_checked_is_fat_magic_p_typed
    rw [hget_lt32 0 (by omega), h1.1]; simp only [show ¬ ((207 : Int) = 202) by omega, ↓reduceDIte]
  have r32_d1 : ∀ p : Int, p + 4 ≤ 32 →
      macho_checked_read_u32_typed (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) p false =
        macho_checked_read_u32_typed d1 p false := fun p hp =>
    read_u32_le_of_eq _ _ p (hget_lt32 p (by omega)) (hget_lt32 (p + 1) (by omega))
      (hget_lt32 (p + 2) (by omega)) (hget_lt32 (p + 3) (by omega))
  have r32_d2 : ∀ p : Int, p + 4 ≤ 184 →
      macho_checked_read_u32_typed (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) p false =
        macho_checked_read_u32_typed d2 p false := fun p hp =>
    read_u32_le_of_eq _ _ p (hget_lt184 p (by omega)) (hget_lt184 (p + 1) (by omega))
      (hget_lt184 (p + 2) (by omega)) (hget_lt184 (p + 3) (by omega))
  have r64_d2 : ∀ p : Int, p + 8 ≤ 184 →
      macho_checked_read_u64_at_typed (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) p false =
        macho_checked_read_u64_at_typed d2 p false := fun p hp =>
    read_u64_le_of_eq _ _ p (hget_lt184 p (by omega)) (hget_lt184 (p + 1) (by omega))
      (hget_lt184 (p + 2) (by omega)) (hget_lt184 (p + 3) (by omega))
      (hget_lt184 (p + 4) (by omega)) (hget_lt184 (p + 5) (by omega))
      (hget_lt184 (p + 6) (by omega)) (hget_lt184 (p + 7) (by omega))
  have r32_d3 : ∀ p : Int, p + 4 ≤ 208 →
      macho_checked_read_u32_typed (macho_checked_macho_encode_min64_into_typed cputype 2 code 0 code_len dst 0) p false =
        macho_checked_read_u32_typed d3 p false := fun p hp =>
    read_u32_le_of_eq _ _ p (hget_lt208 p (by omega)) (hget_lt208 (p + 1) (by omega))
      (hget_lt208 (p + 2) (by omega)) (hget_lt208 (p + 3) (by omega))
  refine ⟨lenc, validate_min64_exe_of_fields _ mt cputype code_len hcpu hcl hmt_len lenc hle_mag hbe_mag hfat_mag
    ((r32_d1 4 (by omega)).trans h1.2.2.2.2.1)
    ((r32_d1 12 (by omega)).trans h1.2.2.2.2.2.1)
    ((r32_d1 16 (by omega)).trans h1.2.2.2.2.2.2.1)
    ((r32_d1 20 (by omega)).trans h1.2.2.2.2.2.2.2.1)
    ((r32_d1 24 (by omega)).trans h1.2.2.2.2.2.2.2.2.1)
    ((r32_d1 28 (by omega)).trans h1.2.2.2.2.2.2.2.2.2)
    ((r32_d2 32 (by omega)).trans h2.1)
    ((r32_d2 36 (by omega)).trans h2.2.1)
    ((r64_d2 56 (by omega)).trans h2.2.2.1)
    ((r64_d2 64 (by omega)).trans h2.2.2.2.1)
    ((r64_d2 72 (by omega)).trans h2.2.2.2.2.1)
    ((r64_d2 80 (by omega)).trans h2.2.2.2.2.2.1)
    ((r32_d2 88 (by omega)).trans h2.2.2.2.2.2.2.1)
    ((r32_d2 92 (by omega)).trans h2.2.2.2.2.2.2.2.1)
    ((r32_d2 96 (by omega)).trans h2.2.2.2.2.2.2.2.2.1)
    ((r64_d2 136 (by omega)).trans h2.2.2.2.2.2.2.2.2.2.1)
    ((r64_d2 144 (by omega)).trans h2.2.2.2.2.2.2.2.2.2.2.1)
    ((r32_d2 152 (by omega)).trans h2.2.2.2.2.2.2.2.2.2.2.2.1)
    ((r32_d2 168 (by omega)).trans h2.2.2.2.2.2.2.2.2.2.2.2.2)
    ((r32_d3 184 (by omega)).trans h3.1)
    ((r32_d3 188 (by omega)).trans h3.2)⟩

private noncomputable def witnessCode4 : List Int :=
  sparseBuf 4 (fun i => match i with | 0 => 192 | 1 => 3 | 2 => 95 | _ => 214)

private noncomputable def witnessDst212 : List Int :=
  sparseBuf 212 (fun _ => 170)

private noncomputable def witnessCode0 : List Int :=
  sparseBuf 0 (fun _ => 0)

private noncomputable def witnessDst208 : List Int :=
  sparseBuf 208 (fun _ => 170)

/-- Witness Theorem 22: ARM64 (`cputype = 16777228`, `MH_EXECUTE`) canonical `macho-encode-min64-into`
    on a 4-byte code payload into `0xAA`-dirtied 212-byte `dst` round-trips through
    `macho-validate-into` under ALL flags (`flags = 15`) over `0xAA`-dirtied `mt`, returning
    exact 10-slot metadata `[212, 0, 1, 16777228, 2, 2, 1, 1, 2097285, 72]` and `macho-valid? = true`. -/
theorem witness_encode_roundtrip_arm64_flags15 :
    let enc := macho_checked_macho_encode_min64_into_typed 16777228 2 witnessCode4 0 4 witnessDst212 0
    let res := macho_checked_macho_validate_into_typed enc 0 212 15 16 16 4 dirtyMeta
    macho_checked_macho_encode_min64_size_typed 4 = 212 ∧
    macho_checked_macho_encode_min64_check_typed 16777228 2 4 (aU8VecLenTyped witnessDst212) 0 = 212 ∧
    macho_checked_macho_meta_rc_typed res = 212 ∧
    aI64VecRefTyped res 1 = 0 ∧ aI64VecRefTyped res 2 = 1 ∧
    aI64VecRefTyped res 3 = 16777228 ∧ aI64VecRefTyped res 4 = 2 ∧
    aI64VecRefTyped res 5 = 2 ∧ aI64VecRefTyped res 6 = 1 ∧
    aI64VecRefTyped res 7 = 1 ∧ aI64VecRefTyped res 8 = 2097285 ∧
    aI64VecRefTyped res 9 = 72 ∧
    macho_checked_macho_valid_p_typed enc 0 212 15 16 16 4 = true := by
  dsimp only
  have hrt := encode_min64_roundtrip_exe 16777228 4 212 witnessCode4 witnessDst212 dirtyMeta
    (Or.inl rfl) (Or.inr rfl) (by omega) (sparseBuf_len 4 _) (sparseBuf_len 212 _) (by rw [dirtyMeta_len]; omega)
  have hrt_new := encode_min64_roundtrip_exe 16777228 4 212 witnessCode4 witnessDst212 macho_checked_macho_meta_new_typed
    (Or.inl rfl) (Or.inr rfl) (by omega) (sparseBuf_len 4 _) (sparseBuf_len 212 _) (by decide)
  have hslots := meta_write_slot dirtyMeta 212 0 1 16777228 2 2 1 1 2097285 72 (by rw [dirtyMeta_len]; omega)
  have hmlen : aI64VecLenTyped (macho_checked_meta_write_typed dirtyMeta 212 0 1 16777228 2 2 1 1 2097285 72) = 10 := by
    rw [meta_write_len, dirtyMeta_len]
  have hrc : macho_checked_macho_meta_rc_typed
      (macho_checked_meta_write_typed dirtyMeta 212 0 1 16777228 2 2 1 1 2097285 72) = 212 := by
    unfold macho_checked_macho_meta_rc_typed
    simp only [hmlen, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by rw [hmlen]; omega)]
    exact hslots.1
  have hval : macho_checked_macho_validate_typed
      (macho_checked_macho_encode_min64_into_typed 16777228 2 witnessCode4 0 4 witnessDst212 0)
      0 212 15 16 16 4 = 212 := by
    have heq := (macho_validate_valid_wrapper_equiv
      (macho_checked_macho_encode_min64_into_typed 16777228 2 witnessCode4 0 4 witnessDst212 0)
      0 212 15 16 16 4 dirtyMeta).2.1
      (by rw [hrt.1]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq, hrt_new.2]
    have hsl2 := meta_write_slot macho_checked_macho_meta_new_typed 212 0 1 16777228 2 2 1 1 2097285 72 (by decide)
    have hml2 : aI64VecLenTyped (macho_checked_meta_write_typed macho_checked_macho_meta_new_typed 212 0 1 16777228 2 2 1 1 2097285 72) = 10 := by
      rw [meta_write_len]; decide
    unfold macho_checked_macho_meta_rc_typed
    simp only [hml2, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by rw [hml2]; omega)]
    exact hsl2.1
  refine ⟨by decide, by unfold witnessDst212; rw [sparseBuf_len]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrt.2]; exact hrc
  · rw [hrt.2]; exact hslots.2.1
  · rw [hrt.2]; exact hslots.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.2.2.2.2
  · unfold macho_checked_macho_valid_p_typed; rw [hval]; decide

/-- Witness Theorem 23: x86-64 (`cputype = 16777223`, `MH_EXECUTE`) canonical `macho-encode-min64-into`
    on an empty 0-byte code payload into `0xAA`-dirtied 208-byte `dst` round-trips through
    `macho-validate-into` under ALL flags (`flags = 15`) over `0xAA`-dirtied `mt`, returning
    exact 10-slot metadata `[208, 0, 1, 16777223, 2, 2, 1, 1, 2097285, 72]` and `macho-valid? = true`. -/
theorem witness_encode_roundtrip_x64_flags15 :
    let enc := macho_checked_macho_encode_min64_into_typed 16777223 2 witnessCode0 0 0 witnessDst208 0
    let res := macho_checked_macho_validate_into_typed enc 0 208 15 16 16 4 dirtyMeta
    macho_checked_macho_encode_min64_size_typed 0 = 208 ∧
    macho_checked_macho_encode_min64_check_typed 16777223 2 0 (aU8VecLenTyped witnessDst208) 0 = 208 ∧
    macho_checked_macho_meta_rc_typed res = 208 ∧
    aI64VecRefTyped res 3 = 16777223 ∧ aI64VecRefTyped res 4 = 2 ∧
    aI64VecRefTyped res 5 = 2 ∧ aI64VecRefTyped res 6 = 1 ∧
    aI64VecRefTyped res 7 = 1 ∧ aI64VecRefTyped res 9 = 72 ∧
    macho_checked_macho_valid_p_typed enc 0 208 15 16 16 4 = true := by
  dsimp only
  have hrt := encode_min64_roundtrip_exe 16777223 0 208 witnessCode0 witnessDst208 dirtyMeta
    (Or.inr rfl) (Or.inl rfl) (by omega) (sparseBuf_len 0 _) (sparseBuf_len 208 _) (by rw [dirtyMeta_len]; omega)
  have hrt_new := encode_min64_roundtrip_exe 16777223 0 208 witnessCode0 witnessDst208 macho_checked_macho_meta_new_typed
    (Or.inr rfl) (Or.inl rfl) (by omega) (sparseBuf_len 0 _) (sparseBuf_len 208 _) (by decide)
  have hslots := meta_write_slot dirtyMeta 208 0 1 16777223 2 2 1 1 2097285 72 (by rw [dirtyMeta_len]; omega)
  have hmlen : aI64VecLenTyped (macho_checked_meta_write_typed dirtyMeta 208 0 1 16777223 2 2 1 1 2097285 72) = 10 := by
    rw [meta_write_len, dirtyMeta_len]
  have hrc : macho_checked_macho_meta_rc_typed
      (macho_checked_meta_write_typed dirtyMeta 208 0 1 16777223 2 2 1 1 2097285 72) = 208 := by
    unfold macho_checked_macho_meta_rc_typed
    simp only [hmlen, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by rw [hmlen]; omega)]
    exact hslots.1
  have hval : macho_checked_macho_validate_typed
      (macho_checked_macho_encode_min64_into_typed 16777223 2 witnessCode0 0 0 witnessDst208 0)
      0 208 15 16 16 4 = 208 := by
    have heq := (macho_validate_valid_wrapper_equiv
      (macho_checked_macho_encode_min64_into_typed 16777223 2 witnessCode0 0 0 witnessDst208 0)
      0 208 15 16 16 4 dirtyMeta).2.1
      (by rw [hrt.1]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq, hrt_new.2]
    have hsl2 := meta_write_slot macho_checked_macho_meta_new_typed 208 0 1 16777223 2 2 1 1 2097285 72 (by decide)
    have hml2 : aI64VecLenTyped (macho_checked_meta_write_typed macho_checked_macho_meta_new_typed 208 0 1 16777223 2 2 1 1 2097285 72) = 10 := by
      rw [meta_write_len]; decide
    unfold macho_checked_macho_meta_rc_typed
    simp only [hml2, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by rw [hml2]; omega)]
    exact hsl2.1
  refine ⟨by decide, by unfold witnessDst208; rw [sparseBuf_len]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrt.2]; exact hrc
  · rw [hrt.2]; exact hslots.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.2.2.1
  · rw [hrt.2]; exact hslots.2.2.2.2.2.2.2.2.2
  · unfold macho_checked_macho_valid_p_typed; rw [hval]; decide

private def fatValidFn (i : Nat) : Int :=
  match i with
  | 0 => 202 | 1 => 254 | 2 => 186 | 3 => 190
  | 7 => 2
  | 8 => 1 | 11 => 12 | 19 => 64 | 23 => 32 | 27 => 4
  | 28 => 1 | 31 => 7 | 39 => 96 | 43 => 32 | 47 => 4
  | 64 => 207 | 65 => 250 | 66 => 237 | 67 => 254
  | 68 => 12 | 71 => 1 | 76 => 2 | 90 => 32
  | 96 => 207 | 97 => 250 | 98 => 237 | 99 => 254
  | 100 => 7 | 103 => 1 | 108 => 2 | 122 => 32
  | _ => 0

private def fatOverlapFn (i : Nat) : Int :=
  if i = 39 then 80 else fatValidFn i

private theorem fatValidFn_range (i : Nat) : 0 ≤ fatValidFn i ∧ fatValidFn i < 256 := by
  unfold fatValidFn; split <;> omega

private theorem fatOverlapFn_range (i : Nat) : 0 ≤ fatOverlapFn i ∧ fatOverlapFn i < 256 := by
  unfold fatOverlapFn; split <;> first | omega | exact fatValidFn_range i

private noncomputable def witnessFatValid : List Int := sparseBuf 128 fatValidFn
private noncomputable def witnessFatOverlap : List Int := sparseBuf 128 fatOverlapFn

private theorem fatValid_u32 (p : Int) (be : Bool) (v : Int)
    (hp0 : 0 ≤ p) (hp4 : p + 4 ≤ 128)
    (hv : (if be then
            (((fatValidFn p.toNat * 16777216) + (fatValidFn (p + 1).toNat * 65536)) +
             (fatValidFn (p + 2).toNat * 256)) + fatValidFn (p + 3).toNat
           else
            (((fatValidFn p.toNat + (fatValidFn (p + 1).toNat * 256)) +
              (fatValidFn (p + 2).toNat * 65536)) + (fatValidFn (p + 3).toNat * 16777216))) = v) :
    macho_checked_read_u32_typed witnessFatValid p be = v := by
  unfold witnessFatValid
  rw [read_u32_sparse 128 fatValidFn p be hp0 hp4 (fatValidFn_range _) (fatValidFn_range _) (fatValidFn_range _) (fatValidFn_range _), hv]

private theorem fatOverlap_u32 (p : Int) (be : Bool) (v : Int)
    (hp0 : 0 ≤ p) (hp4 : p + 4 ≤ 128)
    (hv : (if be then
            (((fatOverlapFn p.toNat * 16777216) + (fatOverlapFn (p + 1).toNat * 65536)) +
             (fatOverlapFn (p + 2).toNat * 256)) + fatOverlapFn (p + 3).toNat
           else
            (((fatOverlapFn p.toNat + (fatOverlapFn (p + 1).toNat * 256)) +
              (fatOverlapFn (p + 2).toNat * 65536)) + (fatOverlapFn (p + 3).toNat * 16777216))) = v) :
    macho_checked_read_u32_typed witnessFatOverlap p be = v := by
  unfold witnessFatOverlap
  rw [read_u32_sparse 128 fatOverlapFn p be hp0 hp4 (fatOverlapFn_range _) (fatOverlapFn_range _) (fatOverlapFn_range _) (fatOverlapFn_range _), hv]

/-- Witness Theorem 24: Universal Fat binary (`FAT_MAGIC`, 2 slices: ARM64 + x86-64) passes
    `macho-validate-into` under `flags = 15` (`rc = 128`, `is_fat = 1`, `slices = 2`), is
    rejected with `-2` when `FLAG-ALLOW-FAT` is unset (`flags = 14`), and overlapping Fat
    slices are rejected with `-3`. -/
theorem witness_universal_fat_valid_and_overlap_reject :
    macho_checked_macho_has_magic_p_typed witnessFatValid 0 128 = true ∧
    (let res := macho_checked_macho_validate_into_typed witnessFatValid 0 128 15 16 16 4 dirtyMeta
     macho_checked_macho_meta_rc_typed res = 128 ∧
     aI64VecRefTyped res 1 = 1 ∧ aI64VecRefTyped res 2 = 2 ∧
     aI64VecRefTyped res 3 = 16777228 ∧ aI64VecRefTyped res 4 = 2) ∧
    macho_checked_macho_validate_typed witnessFatValid 0 128 14 16 16 4 = -2 ∧
    macho_checked_macho_validate_typed witnessFatOverlap 0 128 15 16 16 4 = -3 := by
  have hlenV : aU8VecLenTyped witnessFatValid = 128 := sparseBuf_len 128 fatValidFn
  have hlenO : aU8VecLenTyped witnessFatOverlap = 128 := sparseBuf_len 128 fatOverlapFn
  have hfatV : macho_checked_is_fat_magic_p_typed witnessFatValid 0 = true := by
    unfold macho_checked_is_fat_magic_p_typed witnessFatValid
    simp only [Int.zero_add]
    rw [sparseBuf_get 128 fatValidFn 0 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 1 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 2 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 3 (by omega) (by omega) (by decide) (by decide)]
    decide
  have hfatO : macho_checked_is_fat_magic_p_typed witnessFatOverlap 0 = true := by
    unfold macho_checked_is_fat_magic_p_typed witnessFatOverlap
    simp only [Int.zero_add]
    rw [sparseBuf_get 128 fatOverlapFn 0 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatOverlapFn 1 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatOverlapFn 2 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatOverlapFn 3 (by omega) (by omega) (by decide) (by decide)]
    decide
  have hs0_le : macho_checked_is_macho64_le_p_typed witnessFatValid 64 = true := by
    unfold macho_checked_is_macho64_le_p_typed witnessFatValid
    simp only [show (64 : Int) + 1 = 65 by omega, show (64 : Int) + 2 = 66 by omega, show (64 : Int) + 3 = 67 by omega]
    rw [sparseBuf_get 128 fatValidFn 64 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 65 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 66 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 67 (by omega) (by omega) (by decide) (by decide)]
    decide
  have hs0_be : macho_checked_is_macho64_be_p_typed witnessFatValid 64 = false := by
    unfold macho_checked_is_macho64_be_p_typed witnessFatValid
    rw [sparseBuf_get 128 fatValidFn 64 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (fatValidFn (64 : Int).toNat = 254) by decide, ↓reduceDIte]
  have hs1_le : macho_checked_is_macho64_le_p_typed witnessFatValid 96 = true := by
    unfold macho_checked_is_macho64_le_p_typed witnessFatValid
    simp only [show (96 : Int) + 1 = 97 by omega, show (96 : Int) + 2 = 98 by omega, show (96 : Int) + 3 = 99 by omega]
    rw [sparseBuf_get 128 fatValidFn 96 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 97 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 98 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 128 fatValidFn 99 (by omega) (by omega) (by decide) (by decide)]
    decide
  have hs1_be : macho_checked_is_macho64_be_p_typed witnessFatValid 96 = false := by
    unfold macho_checked_is_macho64_be_p_typed witnessFatValid
    rw [sparseBuf_get 128 fatValidFn 96 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (fatValidFn (96 : Int).toNat = 254) by decide, ↓reduceDIte]
  have hresV : ∃ mt' : List Int, aI64VecLenTyped mt' = 10 ∧
      macho_checked_macho_validate_into_typed witnessFatValid 0 128 15 16 16 4 dirtyMeta =
      macho_checked_meta_write_typed mt' 128 1 2 16777228 2 0 0 0 2097152 64 := by
    let m1 := macho_checked_meta_write_typed dirtyMeta 32 0 1 16777228 2 0 0 0 2097152 64
    let m2 := macho_checked_meta_write_typed m1 32 0 1 16777223 2 0 0 0 2097152 64
    have lm1 : aI64VecLenTyped m1 = 10 := by rw [meta_write_len, dirtyMeta_len]
    have lm2 : aI64VecLenTyped m2 = 10 := by rw [meta_write_len, lm1]
    refine ⟨m2, lm2, ?_⟩
    unfold macho_checked_macho_validate_into_typed
    simp only [dirtyMeta_len, hlenV, hfatV,
               show ¬ ((10 : Int) < 10) by omega,
               show macho_checked_check_bounds_typed 128 0 128 = true by decide,
               show macho_checked_macho_flags_valid_p_typed 15 = true by decide,
               show macho_checked_flag_set_p_typed 15 1 = true by decide,
               show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
               show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
               show ¬ ((128 : Int) < 8) by omega,
               Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceDIte, Int.sub_zero]
    unfold macho_checked_validate_fat_typed
    simp only [Int.zero_add,
               fatValid_u32 4 true 2 (by omega) (by omega) (by decide),
               show ((decide ((2 : Int) ≤ 0)) || decide ((2 : Int) > 4)) = false by decide,
               show ¬ (8 + 20 * (2 : Int) > 128) by omega,
               Bool.false_eq_true, ↓reduceDIte]
    have harches : macho_checked_fat_check_arches_loop_typed witnessFatValid 0 128 (8 + 20 * 2) 0 2 (by omega) = 0 := by
      rw [macho_checked_fat_check_arches_loop_typed]
      simp only [show ¬ ((2 : Int) ≤ 0) by omega, ↓reduceDIte]
      have ha0 : macho_checked_fat_check_one_arch_typed witnessFatValid 0 128 (8 + 20 * 2) 0 (2 - 1) = 0 := by
        unfold macho_checked_fat_check_one_arch_typed; dsimp only
        rw [show (0 : Int) + (8 + 20 * 0) = 8 by omega,
            show (8 : Int) + 4 = 12 by omega,
            show (8 : Int) + 8 = 16 by omega,
            show (8 : Int) + 12 = 20 by omega,
            show (8 : Int) + 16 = 24 by omega,
            fatValid_u32 8 true 16777228 (by omega) (by omega) (by decide),
            fatValid_u32 12 true 0 (by omega) (by omega) (by decide),
            fatValid_u32 16 true 64 (by omega) (by omega) (by decide),
            fatValid_u32 20 true 32 (by omega) (by omega) (by decide),
            fatValid_u32 24 true 4 (by omega) (by omega) (by decide)]
        simp only [show macho_checked_pow2_u32_typed 4 = 16 by decide,
                   show macho_checked_span_in_slice_p_typed 64 32 128 = true by decide,
                   show ¬ ((4 : Int) < 0) by omega, show ¬ ((4 : Int) > 30) by omega,
                   show ¬ ((64 : Int) < 8 + 20 * 2) by omega, show ¬ ((32 : Int) < 32) by omega,
                   show ¬ ((16 : Int) ≤ 0) by omega, show Int.fmod 64 16 = 0 by decide,
                   show ¬ ((2 : Int) - 1 ≤ 0) by omega,
                   decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
        rw [macho_checked_fat_overlap_inner_typed]
        simp only [show ¬ ((2 : Int) - 1 ≤ 0) by omega, ↓reduceDIte,
                   show (0 : Int) + (8 + 20 * (0 + 1)) = 28 by omega,
                   show (28 : Int) + 4 = 32 by omega,
                   show (28 : Int) + 8 = 36 by omega,
                   show (28 : Int) + 12 = 40 by omega,
                   fatValid_u32 28 true 16777223 (by omega) (by omega) (by decide),
                   fatValid_u32 32 true 0 (by omega) (by omega) (by decide),
                   fatValid_u32 36 true 96 (by omega) (by omega) (by decide),
                   fatValid_u32 40 true 32 (by omega) (by omega) (by decide),
                   show macho_checked_ranges_overlap_p_typed 64 32 96 32 = false by decide,
                   show ((decide ((16777228 : Int) = 16777223)) && decide ((0 : Int) = 0)) = false by decide,
                   Bool.false_eq_true]
        rw [macho_checked_fat_overlap_inner_typed]
        simp only [show (2 : Int) - 1 - 1 ≤ 0 by omega, ↓reduceDIte]
        decide
      simp only [ha0, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
      rw [macho_checked_fat_check_arches_loop_typed]
      simp only [show ¬ ((2 : Int) - 1 ≤ 0) by omega, ↓reduceDIte]
      have ha1 : macho_checked_fat_check_one_arch_typed witnessFatValid 0 128 (8 + 20 * 2) (0 + 1) (2 - 1 - 1) = 0 := by
        unfold macho_checked_fat_check_one_arch_typed; dsimp only
        rw [show (0 : Int) + (8 + 20 * (0 + 1)) = 28 by omega,
            show (28 : Int) + 4 = 32 by omega,
            show (28 : Int) + 8 = 36 by omega,
            show (28 : Int) + 12 = 40 by omega,
            show (28 : Int) + 16 = 44 by omega,
            fatValid_u32 28 true 16777223 (by omega) (by omega) (by decide),
            fatValid_u32 32 true 0 (by omega) (by omega) (by decide),
            fatValid_u32 36 true 96 (by omega) (by omega) (by decide),
            fatValid_u32 40 true 32 (by omega) (by omega) (by decide),
            fatValid_u32 44 true 4 (by omega) (by omega) (by decide)]
        simp only [show macho_checked_pow2_u32_typed 4 = 16 by decide,
                   show macho_checked_span_in_slice_p_typed 96 32 128 = true by decide,
                   show ¬ ((4 : Int) < 0) by omega, show ¬ ((4 : Int) > 30) by omega,
                   show ¬ ((96 : Int) < 8 + 20 * 2) by omega, show ¬ ((32 : Int) < 32) by omega,
                   show ¬ ((16 : Int) ≤ 0) by omega, show Int.fmod 96 16 = 0 by decide,
                   show (2 : Int) - 1 - 1 ≤ 0 by omega,
                   decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      simp only [ha1, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
      rw [macho_checked_fat_check_arches_loop_typed]
      simp only [show (2 : Int) - 1 - 1 ≤ 0 by omega, ↓reduceDIte]
    simp only [harches, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
    have hslice0 : macho_checked_validate_macho64_slice_typed witnessFatValid 64 32 15 16 16 dirtyMeta = m1 := by
      unfold macho_checked_validate_macho64_slice_typed
      simp only [show ¬ ((32 : Int) < 32) by omega, hs0_le, hs0_be, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                 show (64 : Int) + 4 = 68 by omega, show (64 : Int) + 12 = 76 by omega,
                 show (64 : Int) + 16 = 80 by omega, show (64 : Int) + 20 = 84 by omega,
                 show (64 : Int) + 24 = 88 by omega, show (64 : Int) + 28 = 92 by omega,
                 fatValid_u32 68 false 16777228 (by omega) (by omega) (by decide),
                 fatValid_u32 76 false 2 (by omega) (by omega) (by decide),
                 fatValid_u32 80 false 0 (by omega) (by omega) (by decide),
                 fatValid_u32 84 false 0 (by omega) (by omega) (by decide),
                 fatValid_u32 88 false 2097152 (by omega) (by omega) (by decide),
                 fatValid_u32 92 false 0 (by omega) (by omega) (by decide),
                 show macho_checked_cputype_allowed_p_typed 16777228 15 = true by decide,
                 show macho_checked_pie_set_p_typed 2097152 = true by decide,
                 show macho_checked_flag_set_p_typed 15 4 = true by decide,
                 show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
                 show ¬ ((0 : Int) < 0) by omega, show ¬ ((0 : Int) > 16) by omega,
                 show ¬ ((0 : Int) > 32 - 32) by omega, show Int.fmod 0 8 = 0 by decide,
                 decide_true]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show (0 : Int) ≤ 0 by omega, show macho_checked_feat_or_typed 0 64 = 64 by decide,
                 decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      rfl
    have sm1 := meta_write_slot dirtyMeta 32 0 1 16777228 2 0 0 0 2097152 64 (by rw [dirtyMeta_len]; omega)
    dsimp only at sm1
    have hslice1 : macho_checked_validate_macho64_slice_typed witnessFatValid 96 32 15 16 16 m1 = m2 := by
      unfold macho_checked_validate_macho64_slice_typed
      simp only [show ¬ ((32 : Int) < 32) by omega, hs1_le, hs1_be, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                 show (96 : Int) + 4 = 100 by omega, show (96 : Int) + 12 = 108 by omega,
                 show (96 : Int) + 16 = 112 by omega, show (96 : Int) + 20 = 116 by omega,
                 show (96 : Int) + 24 = 120 by omega, show (96 : Int) + 28 = 124 by omega,
                 fatValid_u32 100 false 16777223 (by omega) (by omega) (by decide),
                 fatValid_u32 108 false 2 (by omega) (by omega) (by decide),
                 fatValid_u32 112 false 0 (by omega) (by omega) (by decide),
                 fatValid_u32 116 false 0 (by omega) (by omega) (by decide),
                 fatValid_u32 120 false 2097152 (by omega) (by omega) (by decide),
                 fatValid_u32 124 false 0 (by omega) (by omega) (by decide),
                 show macho_checked_cputype_allowed_p_typed 16777223 15 = true by decide,
                 show macho_checked_pie_set_p_typed 2097152 = true by decide,
                 show macho_checked_flag_set_p_typed 15 4 = true by decide,
                 show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
                 show ¬ ((0 : Int) < 0) by omega, show ¬ ((0 : Int) > 16) by omega,
                 show ¬ ((0 : Int) > 32 - 32) by omega, show Int.fmod 0 8 = 0 by decide,
                 decide_true]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show (0 : Int) ≤ 0 by omega, show macho_checked_feat_or_typed 0 64 = 64 by decide,
                 decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      rfl
    have sm2 := meta_write_slot m1 32 0 1 16777223 2 0 0 0 2097152 64 (by rw [lm1]; omega)
    dsimp only at sm2
    rw [macho_checked_fat_validate_slices_loop_typed]
    simp only [show ¬ ((2 : Int) ≤ 0) by omega, ↓reduceDIte,
               Int.zero_add,
               show (8 : Int) + 20 * 0 = 8 by omega,
               show (8 : Int) + 4 = 12 by omega,
               show (8 : Int) + 8 = 16 by omega,
               show (8 : Int) + 12 = 20 by omega,
               fatValid_u32 8 true 16777228 (by omega) (by omega) (by decide),
               fatValid_u32 12 true 0 (by omega) (by omega) (by decide),
               fatValid_u32 16 true 64 (by omega) (by omega) (by decide),
               fatValid_u32 20 true 32 (by omega) (by omega) (by decide),
               hslice0, hs0_be,
               show (64 : Int) + 4 = 68 by omega,
               show (64 : Int) + 8 = 72 by omega,
               fatValid_u32 68 false 16777228 (by omega) (by omega) (by decide),
               fatValid_u32 72 false 0 (by omega) (by omega) (by decide),
               get_i64_in_bounds m1 0 (by omega) (by rw [lm1]; omega),
               get_i64_in_bounds m1 3 (by omega) (by rw [lm1]; omega),
               get_i64_in_bounds m1 4 (by omega) (by rw [lm1]; omega),
               get_i64_in_bounds m1 5 (by omega) (by rw [lm1]; omega),
               get_i64_in_bounds m1 6 (by omega) (by rw [lm1]; omega),
               get_i64_in_bounds m1 7 (by omega) (by rw [lm1]; omega),
               get_i64_in_bounds m1 8 (by omega) (by rw [lm1]; omega),
               get_i64_in_bounds m1 9 (by omega) (by rw [lm1]; omega),
               sm1.1, sm1.2.2.2.1, sm1.2.2.2.2.1, sm1.2.2.2.2.2.1, sm1.2.2.2.2.2.2.1,
               sm1.2.2.2.2.2.2.2.1, sm1.2.2.2.2.2.2.2.2.1, sm1.2.2.2.2.2.2.2.2.2,
               show ¬ ((32 : Int) < 0) by omega,
               show ((!decide ((16777228 : Int) = 16777228)) || (!decide ((0 : Int) = 0))) = false by decide,
               Bool.false_eq_true, ↓reduceDIte,
               show macho_checked_feat_or_typed 0 64 = 64 by decide,
               show (0 : Int) + 0 = 0 by omega, show (0 : Int) + 1 = 1 by omega, show (2 : Int) - 1 = 1 by omega]
    rw [macho_checked_fat_validate_slices_loop_typed]
    simp only [show ¬ ((1 : Int) ≤ 0) by omega, ↓reduceDIte,
               Int.zero_add,
               show (8 : Int) + 20 * 1 = 28 by omega,
               show (28 : Int) + 4 = 32 by omega,
               show (28 : Int) + 8 = 36 by omega,
               show (28 : Int) + 12 = 40 by omega,
               fatValid_u32 28 true 16777223 (by omega) (by omega) (by decide),
               fatValid_u32 32 true 0 (by omega) (by omega) (by decide),
               fatValid_u32 36 true 96 (by omega) (by omega) (by decide),
               fatValid_u32 40 true 32 (by omega) (by omega) (by decide),
               hslice1, hs1_be,
               show (96 : Int) + 4 = 100 by omega,
               show (96 : Int) + 8 = 104 by omega,
               fatValid_u32 100 false 16777223 (by omega) (by omega) (by decide),
               fatValid_u32 104 false 0 (by omega) (by omega) (by decide),
               get_i64_in_bounds m2 0 (by omega) (by rw [lm2]; omega),
               get_i64_in_bounds m2 5 (by omega) (by rw [lm2]; omega),
               get_i64_in_bounds m2 6 (by omega) (by rw [lm2]; omega),
               get_i64_in_bounds m2 7 (by omega) (by rw [lm2]; omega),
               get_i64_in_bounds m2 9 (by omega) (by rw [lm2]; omega),
               sm2.1, sm2.2.2.2.2.2.1, sm2.2.2.2.2.2.2.1, sm2.2.2.2.2.2.2.2.1, sm2.2.2.2.2.2.2.2.2.2,
               show ¬ ((32 : Int) < 0) by omega, show ¬ ((1 : Int) = 0) by omega,
               show ((!decide ((16777223 : Int) = 16777223)) || (!decide ((0 : Int) = 0))) = false by decide,
               Bool.false_eq_true, ↓reduceDIte,
               show macho_checked_feat_or_typed 64 64 = 64 by decide,
               show (0 : Int) + 0 = 0 by omega, show (1 : Int) + 1 = 2 by omega, show (1 : Int) - 1 = 0 by omega]
    rw [macho_checked_fat_validate_slices_loop_typed]
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte,
               show aI64VecRefTyped m1 0 = 32 from sm1.1,
               show aI64VecRefTyped m1 3 = 16777228 from sm1.2.2.2.1,
               show aI64VecRefTyped m1 4 = 2 from sm1.2.2.2.2.1,
               show aI64VecRefTyped m1 5 = 0 from sm1.2.2.2.2.2.1,
               show aI64VecRefTyped m1 6 = 0 from sm1.2.2.2.2.2.2.1,
               show aI64VecRefTyped m1 7 = 0 from sm1.2.2.2.2.2.2.2.1,
               show aI64VecRefTyped m1 8 = 2097152 from sm1.2.2.2.2.2.2.2.2.1,
               show aI64VecRefTyped m1 9 = 64 from sm1.2.2.2.2.2.2.2.2.2,
               show aI64VecRefTyped m2 0 = 32 from sm2.1,
               show aI64VecRefTyped m2 5 = 0 from sm2.2.2.2.2.2.1,
               show aI64VecRefTyped m2 6 = 0 from sm2.2.2.2.2.2.2.1,
               show aI64VecRefTyped m2 7 = 0 from sm2.2.2.2.2.2.2.2.1,
               show aI64VecRefTyped m2 9 = 64 from sm2.2.2.2.2.2.2.2.2.2,
               show ¬ ((32 : Int) < 0) by omega,
               show (0 : Int) + 0 = 0 by omega,
               show macho_checked_feat_or_typed 0 64 = 64 by decide,
               show macho_checked_feat_or_typed 64 64 = 64 by decide,
               decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [macho_has_magic_iff]; exact ⟨by rw [hlenV]; decide, by omega, Or.inr (Or.inr hfatV)⟩
  · dsimp only
    rcases hresV with ⟨mt', hmt', hEq⟩
    have hsl := meta_write_slot mt' 128 1 2 16777228 2 0 0 0 2097152 64 (by rw [hmt']; omega)
    have hml : aI64VecLenTyped (macho_checked_meta_write_typed mt' 128 1 2 16777228 2 0 0 0 2097152 64) = 10 := by
      rw [meta_write_len, hmt']
    rw [hEq]
    refine ⟨?_, hsl.2.1, hsl.2.2.1, hsl.2.2.2.1, hsl.2.2.2.2.1⟩
    unfold macho_checked_macho_meta_rc_typed
    simp only [hml, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by rw [hml]; omega)]; exact hsl.1
  · have heq := (macho_validate_valid_wrapper_equiv witnessFatValid 0 128 14 16 16 4 dirtyMeta).2.1
      (by rw [hlenV]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq, macho_validate_magic_and_truncation_rc_neg2 witnessFatValid 0 128 14 16 16 4
          macho_checked_macho_meta_new_typed (by decide) (by rw [hlenV]; decide) (by decide)
          (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨hfatV, by decide⟩))]
    exact (meta_fail_clears_slots_1_to_9 macho_checked_macho_meta_new_typed (-2) (by decide)).2.1
  · have heq := (macho_validate_valid_wrapper_equiv witnessFatOverlap 0 128 15 16 16 4 dirtyMeta).2.1
      (by rw [hlenO]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq]
    have hfail : macho_checked_macho_validate_into_typed witnessFatOverlap 0 128 15 16 16 4
        macho_checked_macho_meta_new_typed = macho_checked_meta_fail_typed macho_checked_macho_meta_new_typed (-3) := by
      unfold macho_checked_macho_validate_into_typed
      simp only [hlenO, hfatO,
                 show ¬ (aI64VecLenTyped macho_checked_macho_meta_new_typed < 10) by decide,
                 show macho_checked_check_bounds_typed 128 0 128 = true by decide,
                 show macho_checked_macho_flags_valid_p_typed 15 = true by decide,
                 show macho_checked_flag_set_p_typed 15 1 = true by decide,
                 show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
                 show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
                 show ¬ ((128 : Int) < 8) by omega,
                 Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceDIte, Int.sub_zero]
      unfold macho_checked_validate_fat_typed
      simp only [Int.zero_add,
                 fatOverlap_u32 4 true 2 (by omega) (by omega) (by decide),
                 show ((decide ((2 : Int) ≤ 0)) || decide ((2 : Int) > 4)) = false by decide,
                 show ¬ (8 + 20 * (2 : Int) > 128) by omega, Bool.false_eq_true, ↓reduceDIte]
      have harc : macho_checked_fat_check_arches_loop_typed witnessFatOverlap 0 128 (8 + 20 * 2) 0 2 (by omega) = -3 := by
        rw [macho_checked_fat_check_arches_loop_typed]
        simp only [show ¬ ((2 : Int) ≤ 0) by omega, ↓reduceDIte]
        have ha0 : macho_checked_fat_check_one_arch_typed witnessFatOverlap 0 128 (8 + 20 * 2) 0 (2 - 1) = -3 := by
          unfold macho_checked_fat_check_one_arch_typed; dsimp only
          rw [show (0 : Int) + (8 + 20 * 0) = 8 by omega,
              show (8 : Int) + 4 = 12 by omega,
              show (8 : Int) + 8 = 16 by omega,
              show (8 : Int) + 12 = 20 by omega,
              show (8 : Int) + 16 = 24 by omega,
              fatOverlap_u32 8 true 16777228 (by omega) (by omega) (by decide),
              fatOverlap_u32 12 true 0 (by omega) (by omega) (by decide),
              fatOverlap_u32 16 true 64 (by omega) (by omega) (by decide),
              fatOverlap_u32 20 true 32 (by omega) (by omega) (by decide),
              fatOverlap_u32 24 true 4 (by omega) (by omega) (by decide)]
          simp only [show macho_checked_pow2_u32_typed 4 = 16 by decide,
                     show macho_checked_span_in_slice_p_typed 64 32 128 = true by decide,
                     show ¬ ((4 : Int) < 0) by omega, show ¬ ((4 : Int) > 30) by omega,
                     show ¬ ((64 : Int) < 8 + 20 * 2) by omega, show ¬ ((32 : Int) < 32) by omega,
                     show ¬ ((16 : Int) ≤ 0) by omega, show Int.fmod 64 16 = 0 by decide,
                     show ¬ ((2 : Int) - 1 ≤ 0) by omega,
                     decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
          rw [macho_checked_fat_overlap_inner_typed]
          simp only [show ¬ ((2 : Int) - 1 ≤ 0) by omega, ↓reduceDIte,
                     show (0 : Int) + (8 + 20 * (0 + 1)) = 28 by omega,
                     show (28 : Int) + 4 = 32 by omega,
                     show (28 : Int) + 8 = 36 by omega,
                     show (28 : Int) + 12 = 40 by omega,
                     fatOverlap_u32 28 true 16777223 (by omega) (by omega) (by decide),
                     fatOverlap_u32 32 true 0 (by omega) (by omega) (by decide),
                     fatOverlap_u32 36 true 80 (by omega) (by omega) (by decide),
                     fatOverlap_u32 40 true 32 (by omega) (by omega) (by decide),
                     show macho_checked_ranges_overlap_p_typed 64 32 80 32 = true by decide]
        simp only [ha0, show (-3 : Int) < 0 by omega, ↓reduceDIte]
      simp only [harc, show (-3 : Int) < 0 by omega, ↓reduceDIte]
    rw [hfail]
    exact (meta_fail_clears_slots_1_to_9 macho_checked_macho_meta_new_typed (-3) (by decide)).2.1

private def wxBufFn (i : Nat) : Int :=
  match i with
  | 0 => 207 | 1 => 250 | 2 => 237 | 3 => 254
  | 4 => 12 | 7 => 1 | 12 => 2 | 16 => 1 | 20 => 72 | 26 => 32
  | 32 => 25 | 36 => 72 | 88 => 7 | 92 => 7
  | _ => 0

private def noPieBufFn (i : Nat) : Int :=
  match i with
  | 0 => 207 | 1 => 250 | 2 => 237 | 3 => 254
  | 4 => 12 | 7 => 1 | 12 => 2
  | _ => 0

private noncomputable def witnessWxBuf : List Int := sparseBuf 104 wxBufFn
private noncomputable def witnessNoPieBuf : List Int := sparseBuf 32 noPieBufFn

/-- Witness Theorem 25: W^X (`-8`) and PIE (`-9`) policy enforcement on concrete Mach-O 64 binaries:
    a W+X segment passes under `flags = 0` (`rc = 104`) and is rejected with `-8` under `flags = 2`;
    a non-PIE `MH_EXECUTE` passes under `flags = 0` (`rc = 32`) and is rejected with `-9` under `flags = 4`. -/
theorem witness_wx_and_pie_policy_reject :
    macho_checked_macho_validate_typed witnessWxBuf 0 104 0 16 16 4 = 104 ∧
    macho_checked_macho_validate_typed witnessWxBuf 0 104 2 16 16 4 = -8 ∧
    macho_checked_macho_validate_typed witnessNoPieBuf 0 32 0 16 16 4 = 32 ∧
    macho_checked_macho_validate_typed witnessNoPieBuf 0 32 4 16 16 4 = -9 := by
  have hlenW : aU8VecLenTyped witnessWxBuf = 104 := sparseBuf_len 104 wxBufFn
  have hlenP : aU8VecLenTyped witnessNoPieBuf = 32 := sparseBuf_len 32 noPieBufFn
  have hw_le : macho_checked_is_macho64_le_p_typed witnessWxBuf 0 = true := by
    unfold macho_checked_is_macho64_le_p_typed witnessWxBuf
    simp only [Int.zero_add]
    rw [sparseBuf_get 104 wxBufFn 0 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 104 wxBufFn 1 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 104 wxBufFn 2 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 104 wxBufFn 3 (by omega) (by omega) (by decide) (by decide)]; decide
  have hw_be : macho_checked_is_macho64_be_p_typed witnessWxBuf 0 = false := by
    unfold macho_checked_is_macho64_be_p_typed witnessWxBuf
    rw [sparseBuf_get 104 wxBufFn 0 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (wxBufFn (0 : Int).toNat = 254) by decide, ↓reduceDIte]
  have hw_fat : macho_checked_is_fat_magic_p_typed witnessWxBuf 0 = false := by
    unfold macho_checked_is_fat_magic_p_typed witnessWxBuf
    rw [sparseBuf_get 104 wxBufFn 0 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (wxBufFn (0 : Int).toNat = 202) by decide, ↓reduceDIte]
  have hp_le : macho_checked_is_macho64_le_p_typed witnessNoPieBuf 0 = true := by
    unfold macho_checked_is_macho64_le_p_typed witnessNoPieBuf
    simp only [Int.zero_add]
    rw [sparseBuf_get 32 noPieBufFn 0 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 32 noPieBufFn 1 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 32 noPieBufFn 2 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 32 noPieBufFn 3 (by omega) (by omega) (by decide) (by decide)]; decide
  have hp_be : macho_checked_is_macho64_be_p_typed witnessNoPieBuf 0 = false := by
    unfold macho_checked_is_macho64_be_p_typed witnessNoPieBuf
    rw [sparseBuf_get 32 noPieBufFn 0 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (noPieBufFn (0 : Int).toNat = 254) by decide, ↓reduceDIte]
  have hp_fat : macho_checked_is_fat_magic_p_typed witnessNoPieBuf 0 = false := by
    unfold macho_checked_is_fat_magic_p_typed witnessNoPieBuf
    rw [sparseBuf_get 32 noPieBufFn 0 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (noPieBufFn (0 : Int).toNat = 202) by decide, ↓reduceDIte]
  have wx_rng : ∀ i : Nat, 0 ≤ wxBufFn i ∧ wxBufFn i < 256 := by intro i; unfold wxBufFn; split <;> omega
  have np_rng : ∀ i : Nat, 0 ≤ noPieBufFn i ∧ noPieBufFn i < 256 := by intro i; unfold noPieBufFn; split <;> omega
  have rw32 : ∀ (p v : Int), 0 ≤ p → p + 4 ≤ 104 →
      (((wxBufFn p.toNat + (wxBufFn (p + 1).toNat * 256)) + (wxBufFn (p + 2).toNat * 65536)) + (wxBufFn (p + 3).toNat * 16777216)) = v →
      macho_checked_read_u32_typed witnessWxBuf p false = v := fun p v h0 h4 hv => by
    unfold witnessWxBuf; rw [read_u32_sparse 104 wxBufFn p false h0 h4 (wx_rng _) (wx_rng _) (wx_rng _) (wx_rng _)]; exact hv
  have rw64_0 : ∀ p : Int, 0 ≤ p → p + 8 ≤ 104 →
      wxBufFn p.toNat = 0 → wxBufFn (p + 1).toNat = 0 → wxBufFn (p + 2).toNat = 0 → wxBufFn (p + 3).toNat = 0 →
      wxBufFn (p + 4).toNat = 0 → wxBufFn (p + 5).toNat = 0 → wxBufFn (p + 6).toNat = 0 → wxBufFn (p + 7).toNat = 0 →
      macho_checked_read_u64_at_typed witnessWxBuf p false = 0 := fun p h0 h8 c0 c1 c2 c3 c4 c5 c6 c7 => by
    unfold witnessWxBuf
    rw [read_u64_sparse_le 104 wxBufFn p h0 h8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    omega
  have rp32 : ∀ (p v : Int), 0 ≤ p → p + 4 ≤ 32 →
      (((noPieBufFn p.toNat + (noPieBufFn (p + 1).toNat * 256)) + (noPieBufFn (p + 2).toNat * 65536)) + (noPieBufFn (p + 3).toNat * 16777216)) = v →
      macho_checked_read_u32_typed witnessNoPieBuf p false = v := fun p v h0 h4 hv => by
    unfold witnessNoPieBuf; rw [read_u32_sparse 32 noPieBufFn p false h0 h4 (np_rng _) (np_rng _) (np_rng _) (np_rng _)]; exact hv
  have hseg0 : macho_checked_validate_segment64_typed witnessWxBuf 0 104 false 0 32 72 0 0 16 0 = 0 := by
    unfold macho_checked_validate_segment64_typed
    simp only [show ¬ ((72 : Int) < 72) by omega, ↓reduceDIte, Int.zero_add,
               show (32 : Int) + 24 = 56 by omega, show (32 : Int) + 32 = 64 by omega,
               show (32 : Int) + 40 = 72 by omega, show (32 : Int) + 48 = 80 by omega,
               show (32 : Int) + 56 = 88 by omega, show (32 : Int) + 60 = 92 by omega,
               show (32 : Int) + 64 = 96 by omega, show (32 : Int) + 72 = 104 by omega,
               rw64_0 56 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
               rw64_0 64 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
               rw64_0 72 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
               rw64_0 80 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
               rw32 88 7 (by omega) (by omega) (by decide),
               rw32 92 7 (by omega) (by omega) (by decide),
               rw32 96 0 (by omega) (by omega) (by decide),
               show macho_checked_span_in_slice_p_typed 0 0 104 = true by decide,
               show macho_checked_flag_set_p_typed 0 2 = false by decide,
               show aFxAndInt 7 7 = 7 by decide,
               show ¬ ((0 : Int) > macho_checked_max_fixnum_typed - 0) by unfold macho_checked_max_fixnum_typed; omega,
               show ¬ ((0 : Int) < 0) by omega, show ¬ ((0 : Int) > 0) by omega,
               show ¬ ((0 : Int) > 16) by omega,
               show ¬ ((0 : Int) > 16 - 0) by omega, show 72 + 80 * (0 : Int) = 72 by omega,
               show ¬ ((7 : Int) > 7) by omega,
               decide_true, Bool.not_true, Bool.false_eq_true]
    rw [macho_checked_validate_sects_loop_typed]
    simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte, show ¬ ((0 : Int) < 0) by omega,
               decide_false, Bool.and_false, Bool.or_false, Bool.false_eq_true]
  have hseg2 : macho_checked_validate_segment64_typed witnessWxBuf 0 104 false 2 32 72 0 0 16 0 = -8 := by
    apply (macho_wx_policy_rc_neg8 witnessWxBuf 0 104 false 2 32 72 0 0 16 0).2.2
    all_goals try simp only [Int.zero_add,
      show (32 : Int) + 24 = 56 by omega, show (32 : Int) + 32 = 64 by omega,
      show (32 : Int) + 40 = 72 by omega, show (32 : Int) + 48 = 80 by omega,
      show (32 : Int) + 56 = 88 by omega, show (32 : Int) + 60 = 92 by omega,
      show (32 : Int) + 64 = 96 by omega,
      rw64_0 56 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
      rw64_0 64 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
      rw64_0 72 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
      rw64_0 80 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
      rw32 88 7 (by omega) (by omega) (by decide),
      rw32 92 7 (by omega) (by omega) (by decide),
      rw32 96 0 (by omega) (by omega) (by decide)]
    all_goals first | omega | decide | (unfold macho_checked_max_fixnum_typed; omega) | exact Or.inl (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq := (macho_validate_valid_wrapper_equiv witnessWxBuf 0 104 0 16 16 4 dirtyMeta).2.1
      (by rw [hlenW]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq]
    have hvi : macho_checked_macho_validate_into_typed witnessWxBuf 0 104 0 16 16 4 macho_checked_macho_meta_new_typed =
        macho_checked_meta_write_typed macho_checked_macho_meta_new_typed 104 0 1 16777228 2 1 1 0 2097152 64 := by
      unfold macho_checked_macho_validate_into_typed
      simp only [hlenW, hw_fat, hw_le,
                 show ¬ (aI64VecLenTyped macho_checked_macho_meta_new_typed < 10) by decide,
                 show macho_checked_check_bounds_typed 104 0 104 = true by decide,
                 show macho_checked_macho_flags_valid_p_typed 0 = true by decide,
                 show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
                 show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
                 show ¬ ((104 : Int) < 8) by omega,
                 Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceDIte, Int.sub_zero]
      unfold macho_checked_validate_macho64_slice_typed
      simp only [show ¬ ((104 : Int) < 32) by omega, hw_le, hw_be, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, Int.zero_add,
                 rw32 4 16777228 (by omega) (by omega) (by decide),
                 rw32 12 2 (by omega) (by omega) (by decide),
                 rw32 16 1 (by omega) (by omega) (by decide),
                 rw32 20 72 (by omega) (by omega) (by decide),
                 rw32 24 2097152 (by omega) (by omega) (by decide),
                 rw32 28 0 (by omega) (by omega) (by decide),
                 show macho_checked_cputype_allowed_p_typed 16777228 0 = true by decide,
                 show macho_checked_pie_set_p_typed 2097152 = true by decide,
                 show macho_checked_flag_set_p_typed 0 4 = false by decide,
                 show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
                 show ¬ ((1 : Int) < 0) by omega, show ¬ ((1 : Int) > 16) by omega,
                 show ¬ ((72 : Int) > 104 - 32) by omega, show Int.fmod 72 8 = 0 by decide, decide_true]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((72 : Int) < 8) by omega, ↓reduceDIte, Int.zero_add,
                 show (32 : Int) + 4 = 36 by omega,
                 rw32 32 25 (by omega) (by omega) (by decide),
                 rw32 36 72 (by omega) (by omega) (by decide)]
      simp only [show (decide False || !decide (Int.fmod 72 8 = 0) || decide ((72 : Int) > 72)) = false by decide,
                 hseg0, show ¬ ((0 : Int) < 0) by omega, show macho_checked_feat_or_typed 0 64 = 64 by decide,
                 show (32 : Int) + 24 = 56 by omega, show (32 : Int) + 32 = 64 by omega,
                 show (32 : Int) + 40 = 72 by omega, show (32 : Int) + 48 = 80 by omega,
                 rw64_0 56 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
                 rw64_0 64 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
                 rw64_0 72 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
                 rw64_0 80 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl,
                 show (32 : Int) + 72 = 104 by omega, show (72 : Int) - 72 = 0 by omega,
                 show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 0 = 0 by omega, show (1 : Int) - 1 = 0 by omega,
                 Bool.false_eq_true, ↓reduceDIte]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show (0 : Int) ≤ 0 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    rw [hvi]
    have hsl := meta_write_slot macho_checked_macho_meta_new_typed 104 0 1 16777228 2 1 1 0 2097152 64 (by decide)
    have hml : aI64VecLenTyped (macho_checked_meta_write_typed macho_checked_macho_meta_new_typed 104 0 1 16777228 2 1 1 0 2097152 64) = 10 := by
      rw [meta_write_len]; decide
    unfold macho_checked_macho_meta_rc_typed
    simp only [hml, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by rw [hml]; omega)]; exact hsl.1
  · have heq := (macho_validate_valid_wrapper_equiv witnessWxBuf 0 104 2 16 16 4 dirtyMeta).2.1
      (by rw [hlenW]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq]
    have hvi : macho_checked_macho_validate_into_typed witnessWxBuf 0 104 2 16 16 4 macho_checked_macho_meta_new_typed =
        macho_checked_meta_fail_typed macho_checked_macho_meta_new_typed (-8) := by
      unfold macho_checked_macho_validate_into_typed
      simp only [hlenW, hw_fat, hw_le,
                 show ¬ (aI64VecLenTyped macho_checked_macho_meta_new_typed < 10) by decide,
                 show macho_checked_check_bounds_typed 104 0 104 = true by decide,
                 show macho_checked_macho_flags_valid_p_typed 2 = true by decide,
                 show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
                 show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
                 show ¬ ((104 : Int) < 8) by omega,
                 Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceDIte, Int.sub_zero]
      unfold macho_checked_validate_macho64_slice_typed
      simp only [show ¬ ((104 : Int) < 32) by omega, hw_le, hw_be, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, Int.zero_add,
                 rw32 4 16777228 (by omega) (by omega) (by decide),
                 rw32 12 2 (by omega) (by omega) (by decide),
                 rw32 16 1 (by omega) (by omega) (by decide),
                 rw32 20 72 (by omega) (by omega) (by decide),
                 rw32 24 2097152 (by omega) (by omega) (by decide),
                 rw32 28 0 (by omega) (by omega) (by decide),
                 show macho_checked_cputype_allowed_p_typed 16777228 2 = true by decide,
                 show macho_checked_pie_set_p_typed 2097152 = true by decide,
                 show macho_checked_flag_set_p_typed 2 4 = false by decide,
                 show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
                 show ¬ ((1 : Int) < 0) by omega, show ¬ ((1 : Int) > 16) by omega,
                 show ¬ ((72 : Int) > 104 - 32) by omega, show Int.fmod 72 8 = 0 by decide, decide_true]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((72 : Int) < 8) by omega, ↓reduceDIte, Int.zero_add,
                 show (32 : Int) + 4 = 36 by omega,
                 rw32 32 25 (by omega) (by omega) (by decide),
                 rw32 36 72 (by omega) (by omega) (by decide)]
      simp only [show (decide False || !decide (Int.fmod 72 8 = 0) || decide ((72 : Int) > 72)) = false by decide,
                 hseg2, show (-8 : Int) < 0 by omega, Bool.false_eq_true, ↓reduceDIte]
    rw [hvi]; exact (meta_fail_clears_slots_1_to_9 macho_checked_macho_meta_new_typed (-8) (by decide)).2.1
  · have heq := (macho_validate_valid_wrapper_equiv witnessNoPieBuf 0 32 0 16 16 4 dirtyMeta).2.1
      (by rw [hlenP]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq]
    have hvi : macho_checked_macho_validate_into_typed witnessNoPieBuf 0 32 0 16 16 4 macho_checked_macho_meta_new_typed =
        macho_checked_meta_write_typed macho_checked_macho_meta_new_typed 32 0 1 16777228 2 0 0 0 0 0 := by
      unfold macho_checked_macho_validate_into_typed
      simp only [hlenP, hp_fat, hp_le,
                 show ¬ (aI64VecLenTyped macho_checked_macho_meta_new_typed < 10) by decide,
                 show macho_checked_check_bounds_typed 32 0 32 = true by decide,
                 show macho_checked_macho_flags_valid_p_typed 0 = true by decide,
                 show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
                 show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
                 show ¬ ((32 : Int) < 8) by omega,
                 Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceDIte, Int.sub_zero]
      unfold macho_checked_validate_macho64_slice_typed
      simp only [show ¬ ((32 : Int) < 32) by omega, hp_le, hp_be, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, Int.zero_add,
                 rp32 4 16777228 (by omega) (by omega) (by decide),
                 rp32 12 2 (by omega) (by omega) (by decide),
                 rp32 16 0 (by omega) (by omega) (by decide),
                 rp32 20 0 (by omega) (by omega) (by decide),
                 rp32 24 0 (by omega) (by omega) (by decide),
                 rp32 28 0 (by omega) (by omega) (by decide),
                 show macho_checked_cputype_allowed_p_typed 16777228 0 = true by decide,
                 show macho_checked_pie_set_p_typed 0 = false by decide,
                 show macho_checked_flag_set_p_typed 0 4 = false by decide,
                 show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
                 show ¬ ((0 : Int) < 0) by omega, show ¬ ((0 : Int) > 16) by omega,
                 show ¬ ((0 : Int) > 32 - 32) by omega, show Int.fmod 0 8 = 0 by decide, decide_true]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show (0 : Int) ≤ 0 by omega, show macho_checked_feat_or_typed 0 0 = 0 by decide,
                 decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    rw [hvi]
    have hsl := meta_write_slot macho_checked_macho_meta_new_typed 32 0 1 16777228 2 0 0 0 0 0 (by decide)
    have hml : aI64VecLenTyped (macho_checked_meta_write_typed macho_checked_macho_meta_new_typed 32 0 1 16777228 2 0 0 0 0 0) = 10 := by
      rw [meta_write_len]; decide
    unfold macho_checked_macho_meta_rc_typed
    simp only [hml, show ¬ ((10 : Int) < 10) by omega, ↓reduceDIte]
    rw [get_i64_in_bounds _ 0 (by omega) (by rw [hml]; omega)]; exact hsl.1
  · have heq := (macho_validate_valid_wrapper_equiv witnessNoPieBuf 0 32 4 16 16 4 dirtyMeta).2.1
      (by rw [hlenP]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq]
    have hvi : macho_checked_macho_validate_into_typed witnessNoPieBuf 0 32 4 16 16 4 macho_checked_macho_meta_new_typed =
        macho_checked_meta_fail_typed macho_checked_macho_meta_new_typed (-9) := by
      unfold macho_checked_macho_validate_into_typed
      simp only [hlenP, hp_fat, hp_le,
                 show ¬ (aI64VecLenTyped macho_checked_macho_meta_new_typed < 10) by decide,
                 show macho_checked_check_bounds_typed 32 0 32 = true by decide,
                 show macho_checked_macho_flags_valid_p_typed 4 = true by decide,
                 show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
                 show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
                 show ¬ ((32 : Int) < 8) by omega,
                 Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceDIte, Int.sub_zero]
      apply macho_pie_policy_rc_neg9 witnessNoPieBuf 0 32 4 16 16 macho_checked_macho_meta_new_typed
        (by omega) (Or.inl hp_le)
      all_goals try simp only [hp_be, Int.zero_add,
        rp32 4 16777228 (by omega) (by omega) (by decide),
        rp32 12 2 (by omega) (by omega) (by decide),
        rp32 16 0 (by omega) (by omega) (by decide),
        rp32 20 0 (by omega) (by omega) (by decide),
        rp32 24 0 (by omega) (by omega) (by decide),
        rp32 28 0 (by omega) (by omega) (by decide)]
      all_goals first | rfl | omega | decide
    rw [hvi]; exact (meta_fail_clears_slots_1_to_9 macho_checked_macho_meta_new_typed (-9) (by decide)).2.1

private def segOverlapFn (i : Nat) : Int :=
  match i with
  | 0 => 207 | 1 => 250 | 2 => 237 | 3 => 254
  | 4 => 12 | 7 => 1 | 12 => 2 | 16 => 2 | 20 => 144 | 26 => 32
  | 32 => 25 | 36 => 72 | 64 => 32 | 80 => 32 | 88 => 5 | 92 => 5
  | 104 => 25 | 108 => 72 | 136 => 32 | 152 => 32 | 160 => 5 | 164 => 5
  | _ => 0

private def dupMainFn (i : Nat) : Int :=
  match i with
  | 0 => 207 | 1 => 250 | 2 => 237 | 3 => 254
  | 4 => 12 | 7 => 1 | 12 => 2 | 16 => 2 | 20 => 48 | 26 => 32
  | 32 => 40 | 35 => 128 | 36 => 24 | 40 => 80
  | 56 => 40 | 59 => 128 | 60 => 24
  | _ => 0

private noncomputable def witnessSegOverlapBuf : List Int := sparseBuf 176 segOverlapFn
private noncomputable def witnessDupMainBuf : List Int := sparseBuf 88 dupMainFn

/-- Witness Theorem 26: Overlapping `LC_SEGMENT_64` regions (`-10`) and duplicate
    `LC_MAIN` commands (`-11`) are rejected end-to-end by `macho-validate` under `flags = 15`. -/
theorem witness_seg_overlap_and_dup_main_reject :
    macho_checked_macho_validate_typed witnessSegOverlapBuf 0 176 15 16 16 4 = -10 ∧
    macho_checked_macho_validate_typed witnessDupMainBuf 0 88 15 16 16 4 = -11 := by
  have hlenS : aU8VecLenTyped witnessSegOverlapBuf = 176 := sparseBuf_len 176 segOverlapFn
  have hlenM : aU8VecLenTyped witnessDupMainBuf = 88 := sparseBuf_len 88 dupMainFn
  have hs_le : macho_checked_is_macho64_le_p_typed witnessSegOverlapBuf 0 = true := by
    unfold macho_checked_is_macho64_le_p_typed witnessSegOverlapBuf
    simp only [Int.zero_add]
    rw [sparseBuf_get 176 segOverlapFn 0 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 176 segOverlapFn 1 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 176 segOverlapFn 2 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 176 segOverlapFn 3 (by omega) (by omega) (by decide) (by decide)]; decide
  have hs_be : macho_checked_is_macho64_be_p_typed witnessSegOverlapBuf 0 = false := by
    unfold macho_checked_is_macho64_be_p_typed witnessSegOverlapBuf
    rw [sparseBuf_get 176 segOverlapFn 0 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (segOverlapFn (0 : Int).toNat = 254) by decide, ↓reduceDIte]
  have hs_fat : macho_checked_is_fat_magic_p_typed witnessSegOverlapBuf 0 = false := by
    unfold macho_checked_is_fat_magic_p_typed witnessSegOverlapBuf
    rw [sparseBuf_get 176 segOverlapFn 0 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (segOverlapFn (0 : Int).toNat = 202) by decide, ↓reduceDIte]
  have hm_le : macho_checked_is_macho64_le_p_typed witnessDupMainBuf 0 = true := by
    unfold macho_checked_is_macho64_le_p_typed witnessDupMainBuf
    simp only [Int.zero_add]
    rw [sparseBuf_get 88 dupMainFn 0 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 88 dupMainFn 1 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 88 dupMainFn 2 (by omega) (by omega) (by decide) (by decide),
        sparseBuf_get 88 dupMainFn 3 (by omega) (by omega) (by decide) (by decide)]; decide
  have hm_be : macho_checked_is_macho64_be_p_typed witnessDupMainBuf 0 = false := by
    unfold macho_checked_is_macho64_be_p_typed witnessDupMainBuf
    rw [sparseBuf_get 88 dupMainFn 0 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (dupMainFn (0 : Int).toNat = 254) by decide, ↓reduceDIte]
  have hm_fat : macho_checked_is_fat_magic_p_typed witnessDupMainBuf 0 = false := by
    unfold macho_checked_is_fat_magic_p_typed witnessDupMainBuf
    rw [sparseBuf_get 88 dupMainFn 0 (by omega) (by omega) (by decide) (by decide)]
    simp only [show ¬ (dupMainFn (0 : Int).toNat = 202) by decide, ↓reduceDIte]
  have so_rng : ∀ i : Nat, 0 ≤ segOverlapFn i ∧ segOverlapFn i < 256 := by intro i; unfold segOverlapFn; split <;> omega
  have dm_rng : ∀ i : Nat, 0 ≤ dupMainFn i ∧ dupMainFn i < 256 := by intro i; unfold dupMainFn; split <;> omega
  have rs32 : ∀ (p v : Int), 0 ≤ p → p + 4 ≤ 176 →
      (((segOverlapFn p.toNat + (segOverlapFn (p + 1).toNat * 256)) + (segOverlapFn (p + 2).toNat * 65536)) + (segOverlapFn (p + 3).toNat * 16777216)) = v →
      macho_checked_read_u32_typed witnessSegOverlapBuf p false = v := fun p v h0 h4 hv => by
    unfold witnessSegOverlapBuf; rw [read_u32_sparse 176 segOverlapFn p false h0 h4 (so_rng _) (so_rng _) (so_rng _) (so_rng _)]; exact hv
  have rs64 : ∀ (p v : Int), 0 ≤ p → p + 8 ≤ 176 →
      ((segOverlapFn (p + 4).toNat + segOverlapFn (p + 5).toNat * 256 + segOverlapFn (p + 6).toNat * 65536 + segOverlapFn (p + 7).toNat * 16777216) * 4294967296) +
      (segOverlapFn p.toNat + segOverlapFn (p + 1).toNat * 256 + segOverlapFn (p + 2).toNat * 65536 + segOverlapFn (p + 3).toNat * 16777216) = v →
      (0 ≤ segOverlapFn (p + 7).toNat ∧ segOverlapFn (p + 7).toNat < 16) →
      macho_checked_read_u64_at_typed witnessSegOverlapBuf p false = v := fun p v h0 h8 hv b7 => by
    unfold witnessSegOverlapBuf; rw [read_u64_sparse_le 176 segOverlapFn p h0 h8 (so_rng _) (so_rng _) (so_rng _) (so_rng _) (so_rng _) (so_rng _) (so_rng _) b7]; exact hv
  have rm32 : ∀ (p v : Int), 0 ≤ p → p + 4 ≤ 88 →
      (((dupMainFn p.toNat + (dupMainFn (p + 1).toNat * 256)) + (dupMainFn (p + 2).toNat * 65536)) + (dupMainFn (p + 3).toNat * 16777216)) = v →
      macho_checked_read_u32_typed witnessDupMainBuf p false = v := fun p v h0 h4 hv => by
    unfold witnessDupMainBuf; rw [read_u32_sparse 88 dupMainFn p false h0 h4 (dm_rng _) (dm_rng _) (dm_rng _) (dm_rng _)]; exact hv
  constructor
  · have heq := (macho_validate_valid_wrapper_equiv witnessSegOverlapBuf 0 176 15 16 16 4 dirtyMeta).2.1
      (by rw [hlenS]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq]
    have hseg0 : macho_checked_validate_segment64_typed witnessSegOverlapBuf 0 176 false 15 32 72 0 0 16 0 = 0 := by
      unfold macho_checked_validate_segment64_typed
      simp only [show ¬ ((72 : Int) < 72) by omega, ↓reduceDIte, Int.zero_add,
                 show (32 : Int) + 24 = 56 by omega, show (32 : Int) + 32 = 64 by omega,
                 show (32 : Int) + 40 = 72 by omega, show (32 : Int) + 48 = 80 by omega,
                 show (32 : Int) + 56 = 88 by omega, show (32 : Int) + 60 = 92 by omega,
                 show (32 : Int) + 64 = 96 by omega, show (32 : Int) + 72 = 104 by omega,
                 rs64 56 0 (by omega) (by omega) (by decide) (by decide),
                 rs64 64 32 (by omega) (by omega) (by decide) (by decide),
                 rs64 72 0 (by omega) (by omega) (by decide) (by decide),
                 rs64 80 32 (by omega) (by omega) (by decide) (by decide),
                 rs32 88 5 (by omega) (by omega) (by decide),
                 rs32 92 5 (by omega) (by omega) (by decide),
                 rs32 96 0 (by omega) (by omega) (by decide),
                 show macho_checked_span_in_slice_p_typed 0 32 176 = true by decide,
                 show macho_checked_flag_set_p_typed 15 2 = true by decide,
                 show macho_checked_wx_prot_p_typed 5 = false by decide,
                 show aFxAndInt 5 5 = 5 by decide,
                 show ¬ ((32 : Int) > macho_checked_max_fixnum_typed - 0) by unfold macho_checked_max_fixnum_typed; omega,
                 show ¬ ((0 : Int) < 0) by omega, show ¬ ((0 : Int) > 16) by omega,
                 show ¬ ((0 : Int) > 16 - 0) by omega, show 72 + 80 * (0 : Int) = 72 by omega,
                 show ¬ ((32 : Int) < 0) by omega, show ¬ ((32 : Int) > 32) by omega,
                 show ¬ ((5 : Int) > 7) by omega,
                 decide_true, Bool.not_true, Bool.false_eq_true]
      rw [macho_checked_validate_sects_loop_typed]
      simp only [show (0 : Int) ≤ 0 by omega, ↓reduceDIte, show ¬ ((0 : Int) < 0) by omega]
      decide
    have hseg1 : macho_checked_validate_segment64_typed witnessSegOverlapBuf 0 176 false 15 104 72 32 32 16 0 = -10 := by
      apply (macho_segment_overlap_soundness_rc_neg10 witnessSegOverlapBuf 0 176 false 15 104 72 32 32 16 0).1
      all_goals try simp only [Int.zero_add,
        show (104 : Int) + 24 = 128 by omega, show (104 : Int) + 32 = 136 by omega,
        show (104 : Int) + 40 = 144 by omega, show (104 : Int) + 48 = 152 by omega,
        show (104 : Int) + 56 = 160 by omega, show (104 : Int) + 60 = 164 by omega,
        show (104 : Int) + 64 = 168 by omega, show (104 : Int) + 72 = 176 by omega,
        rs64 128 0 (by omega) (by omega) (by decide) (by decide),
        rs64 136 32 (by omega) (by omega) (by decide) (by decide),
        rs64 144 0 (by omega) (by omega) (by decide) (by decide),
        rs64 152 32 (by omega) (by omega) (by decide) (by decide),
        rs32 160 5 (by omega) (by omega) (by decide),
        rs32 164 5 (by omega) (by omega) (by decide),
        rs32 168 0 (by omega) (by omega) (by decide)]
      all_goals first
        | omega
        | decide
        | (unfold macho_checked_max_fixnum_typed; omega)
        | exact Or.inr ⟨by decide, by decide⟩
        | (rw [macho_checked_validate_sects_loop_typed]; simp)
        | exact Or.inl ⟨by omega, by omega⟩
    have hvi : macho_checked_macho_validate_into_typed witnessSegOverlapBuf 0 176 15 16 16 4 macho_checked_macho_meta_new_typed =
        macho_checked_meta_fail_typed macho_checked_macho_meta_new_typed (-10) := by
      unfold macho_checked_macho_validate_into_typed
      simp only [hlenS, hs_fat, hs_le,
                 show ¬ (aI64VecLenTyped macho_checked_macho_meta_new_typed < 10) by decide,
                 show macho_checked_check_bounds_typed 176 0 176 = true by decide,
                 show macho_checked_macho_flags_valid_p_typed 15 = true by decide,
                 show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
                 show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
                 show ¬ ((176 : Int) < 8) by omega,
                 Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceDIte, Int.sub_zero]
      unfold macho_checked_validate_macho64_slice_typed
      simp only [show ¬ ((176 : Int) < 32) by omega, hs_le, hs_be, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, Int.zero_add,
                 rs32 4 16777228 (by omega) (by omega) (by decide),
                 rs32 12 2 (by omega) (by omega) (by decide),
                 rs32 16 2 (by omega) (by omega) (by decide),
                 rs32 20 144 (by omega) (by omega) (by decide),
                 rs32 24 2097152 (by omega) (by omega) (by decide),
                 rs32 28 0 (by omega) (by omega) (by decide),
                 show macho_checked_cputype_allowed_p_typed 16777228 15 = true by decide,
                 show macho_checked_pie_set_p_typed 2097152 = true by decide,
                 show macho_checked_flag_set_p_typed 15 4 = true by decide,
                 show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
                 show ¬ ((2 : Int) < 0) by omega, show ¬ ((2 : Int) > 16) by omega,
                 show ¬ ((144 : Int) > 176 - 32) by omega, show Int.fmod 144 8 = 0 by decide, decide_true]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show ¬ ((2 : Int) ≤ 0) by omega, show ¬ ((144 : Int) < 8) by omega, ↓reduceDIte, Int.zero_add,
                 show (32 : Int) + 4 = 36 by omega,
                 rs32 32 25 (by omega) (by omega) (by decide),
                 rs32 36 72 (by omega) (by omega) (by decide)]
      simp only [show ((decide ((72 : Int) < 8)) || (!decide (Int.fmod 72 8 = 0)) || decide ((72 : Int) > 144)) = false by decide,
                 hseg0, show ¬ ((0 : Int) < 0) by omega,
                 show (32 : Int) + 24 = 56 by omega, show (32 : Int) + 32 = 64 by omega,
                 show (32 : Int) + 40 = 72 by omega, show (32 : Int) + 48 = 80 by omega,
                 rs64 56 0 (by omega) (by omega) (by decide) (by decide),
                 rs64 64 32 (by omega) (by omega) (by decide) (by decide),
                 rs64 72 0 (by omega) (by omega) (by decide) (by decide),
                 rs64 80 32 (by omega) (by omega) (by decide) (by decide),
                 show (0 : Int) + 32 = 32 by omega, show (32 : Int) > 0 by omega,
                 show (32 : Int) + 72 = 104 by omega, show (144 : Int) - 72 = 72 by omega,
                 show (0 : Int) + 1 = 1 by omega, show (0 : Int) + 0 = 0 by omega, show (2 : Int) - 1 = 1 by omega,
                 Bool.false_eq_true, ↓reduceDIte]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((72 : Int) < 8) by omega, ↓reduceDIte, Int.zero_add,
                 show (104 : Int) + 4 = 108 by omega,
                 rs32 104 25 (by omega) (by omega) (by decide),
                 rs32 108 72 (by omega) (by omega) (by decide)]
      simp only [show (decide False || !decide (Int.fmod 72 8 = 0) || decide ((72 : Int) > 72)) = false by decide,
                 hseg1, show (-10 : Int) < 0 by omega, Bool.false_eq_true, ↓reduceDIte]
    rw [hvi]; exact (meta_fail_clears_slots_1_to_9 macho_checked_macho_meta_new_typed (-10) (by decide)).2.1
  · have heq := (macho_validate_valid_wrapper_equiv witnessDupMainBuf 0 88 15 16 16 4 dirtyMeta).2.1
      (by rw [hlenM]; decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq]
    have hm0 : macho_checked_validate_aux_cmd_typed witnessDupMainBuf 32 88 (32 + 48) false 2147483688 24 0 = 0 := by
      unfold macho_checked_validate_aux_cmd_typed
      have heoff : macho_checked_read_u64_at_typed witnessDupMainBuf 40 false = 80 := by
        unfold witnessDupMainBuf
        rw [read_u64_sparse_le 88 dupMainFn 40 (by omega) (by omega)
              (dm_rng _) (dm_rng _) (dm_rng _) (dm_rng _) (dm_rng _) (dm_rng _) (dm_rng _) (by decide)]
        decide
      simp only [show ¬ ((2147483688 : Int) = 1) by omega,
                 show ¬ ((2147483688 : Int) = 2) by omega,
                 show ¬ ((2147483688 : Int) = 5) by omega,
                 show macho_checked_linkedit_data_cmd_p_typed 2147483688 = false by decide,
                 show macho_checked_seen_bit_p_typed 0 2 = false by decide,
                 show macho_checked_seen_bit_p_typed 0 4 = false by decide,
                 show (32 : Int) + 8 = 40 by omega, heoff,
                 show ((decide ((80 : Int) < 32 + 48)) || decide ((80 : Int) ≥ 88)) = false by decide,
                 decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    have hvi : macho_checked_macho_validate_into_typed witnessDupMainBuf 0 88 15 16 16 4 macho_checked_macho_meta_new_typed =
        macho_checked_meta_fail_typed macho_checked_macho_meta_new_typed (-11) := by
      unfold macho_checked_macho_validate_into_typed
      simp only [hlenM, hm_fat, hm_le,
                 show ¬ (aI64VecLenTyped macho_checked_macho_meta_new_typed < 10) by decide,
                 show macho_checked_check_bounds_typed 88 0 88 = true by decide,
                 show macho_checked_macho_flags_valid_p_typed 15 = true by decide,
                 show ¬ ((16 : Int) < 1) by omega, show ¬ ((16 : Int) > 4096) by omega,
                 show ¬ ((4 : Int) < 1) by omega, show ¬ ((4 : Int) > 16) by omega,
                 show ¬ ((88 : Int) < 8) by omega,
                 Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceDIte, Int.sub_zero]
      unfold macho_checked_validate_macho64_slice_typed
      simp only [show ¬ ((88 : Int) < 32) by omega, hm_le, hm_be, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, Int.zero_add,
                 rm32 4 16777228 (by omega) (by omega) (by decide),
                 rm32 12 2 (by omega) (by omega) (by decide),
                 rm32 16 2 (by omega) (by omega) (by decide),
                 rm32 20 48 (by omega) (by omega) (by decide),
                 rm32 24 2097152 (by omega) (by omega) (by decide),
                 rm32 28 0 (by omega) (by omega) (by decide),
                 show macho_checked_cputype_allowed_p_typed 16777228 15 = true by decide,
                 show macho_checked_pie_set_p_typed 2097152 = true by decide,
                 show macho_checked_flag_set_p_typed 15 4 = true by decide,
                 show ¬ ((2 : Int) < 1) by omega, show ¬ ((2 : Int) > 12) by omega,
                 show ¬ ((2 : Int) < 0) by omega, show ¬ ((2 : Int) > 16) by omega,
                 show ¬ ((48 : Int) > 88 - 32) by omega, show Int.fmod 48 8 = 0 by decide, decide_true]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show ¬ ((2 : Int) ≤ 0) by omega, show ¬ ((48 : Int) < 8) by omega, ↓reduceDIte, Int.zero_add,
                 show (32 : Int) + 4 = 36 by omega,
                 rm32 32 2147483688 (by omega) (by omega) (by decide),
                 rm32 36 24 (by omega) (by omega) (by decide)]
      simp only [show ((decide ((24 : Int) < 8)) || (!decide (Int.fmod 24 8 = 0)) || decide ((24 : Int) > 48)) = false by decide,
                 show ¬ ((2147483688 : Int) = 25) by omega, hm0, show ¬ ((0 : Int) < 0) by omega,
                 show macho_checked_cmd_seen_bit_typed 2147483688 = 2 by decide,
                 show macho_checked_feat_or_typed 0 2 = 2 by decide,
                 show (32 : Int) + 24 = 56 by omega, show (48 : Int) - 24 = 24 by omega,
                 show (2 : Int) - 1 = 1 by omega, Bool.false_eq_true, ↓reduceDIte]
      rw [macho_checked_scan_cmds_loop_typed]
      simp only [show ¬ ((1 : Int) ≤ 0) by omega, show ¬ ((24 : Int) < 8) by omega, ↓reduceDIte, Int.zero_add,
                 show (56 : Int) + 4 = 60 by omega,
                 rm32 56 2147483688 (by omega) (by omega) (by decide),
                 rm32 60 24 (by omega) (by omega) (by decide)]
      simp only [show (decide False || !decide (Int.fmod 24 8 = 0) || decide ((24 : Int) > 24)) = false by decide,
                 show ¬ ((2147483688 : Int) = 25) by omega,
                 (macho_dup_main_and_uuid_rc_neg11 witnessDupMainBuf 56 88 (32 + 48) false 24 2).2.1 (Or.inl (by decide)),
                 show (-11 : Int) < 0 by omega, Bool.false_eq_true, ↓reduceDIte]
    rw [hvi]; exact (meta_fail_clears_slots_1_to_9 macho_checked_macho_meta_new_typed (-11) (by decide)).2.1

/-! ## Section 8: Complete Axiom Verification (100% of Public Theorems) -/

#print axioms macho_flags_valid_iff_and_bits
#print axioms macho_has_magic_iff
#print axioms clear_short_meta_clears_all_slots
#print axioms meta_fail_clears_slots_1_to_9
#print axioms macho_validate_bad_args_rc_neg1
#print axioms macho_validate_magic_and_truncation_rc_neg2
#print axioms macho_fat_header_bounds_rc_neg3
#print axioms macho_fat_overlap_soundness_rc_neg3
#print axioms macho_header_validation_rc_neg4
#print axioms macho_pie_policy_rc_neg9
#print axioms macho_load_cmd_framing_rc_neg5
#print axioms macho_segment64_bounds_prot_rc_neg6
#print axioms macho_section64_bounds_rc_neg6
#print axioms macho_wx_policy_rc_neg8
#print axioms macho_segment_overlap_soundness_rc_neg10
#print axioms macho_scan_cmds_loop_watermark_non_overlap
#print axioms macho_aux_cmds_rc_neg7
#print axioms macho_dup_main_and_uuid_rc_neg11
#print axioms macho_encode_min64_size_and_check
#print axioms macho_encode_min64_into_error_untouched
#print axioms macho_err_msg_complete
#print axioms macho_validate_valid_wrapper_equiv
#print axioms witness_encode_roundtrip_arm64_flags15
#print axioms witness_encode_roundtrip_x64_flags15
#print axioms witness_universal_fat_valid_and_overlap_reject
#print axioms witness_wx_and_pie_policy_reject
#print axioms witness_seg_overlap_and_dup_main_reject

end MachoCheckedProof
