-- @alien-proof: extracted
/-
  Mp4CheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero unverified axioms,
  pure typed extraction) formal proofs for `lib/mp4_checked.aln` (ISO/IEC 14496-12 ISO BMFF
  / MP4 / MOV / fMP4 / AVIF Anti-CVE Box-Tree Validator & Canonical Minimal MP4 Encoder),
  extracted mechanically into `Mp4CheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import Mp4CheckedExtracted

namespace Mp4CheckedProof
open AlienPrelude AlienTypedPrelude Mp4CheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Private Vector & Arithmetic Helpers -/

private theorem u8_len_nonneg (xs : List Int) : 0 <= aU8VecLenTyped xs :=
  Int.natCast_nonneg xs.length

private theorem i64_len_nonneg (xs : List Int) : 0 <= aI64VecLenTyped xs :=
  Int.natCast_nonneg xs.length

private theorem u8_wrap_bounds (v : Int) : 0 <= aU8Wrap v /\ aU8Wrap v <= 255 := by
  unfold aU8Wrap; omega

private theorem u8_ref_bounds (xs : List Int) (i : Int) :
    0 <= aU8VecRefTyped xs i /\ aU8VecRefTyped xs i <= 255 := by
  unfold aU8VecRefTyped; dsimp only; split <;> (try split)
  . omega
  . exact u8_wrap_bounds _
  . exact u8_wrap_bounds _

private theorem get_u8_bounds (buf : List Int) (i : Int) :
    0 <= mp4_checked_get_u8_typed buf i /\ mp4_checked_get_u8_typed buf i <= 255 := by
  unfold mp4_checked_get_u8_typed; split
  . exact u8_ref_bounds buf i
  . omega

private theorem get_be32_bounds (buf : List Int) (p : Int) :
    0 <= mp4_checked_get_be32_typed buf p /\ mp4_checked_get_be32_typed buf p <= 4294967295 := by
  have := get_u8_bounds buf p; have := get_u8_bounds buf (p + 1)
  have := get_u8_bounds buf (p + 2); have := get_u8_bounds buf (p + 3)
  unfold mp4_checked_get_be32_typed; omega

private theorem i64_len_set (xs : List Int) (i v : Int) :
    aI64VecLenTyped (aI64VecSetTyped xs i v) = aI64VecLenTyped xs := by
  unfold aI64VecLenTyped aI64VecSetTyped; dsimp only; split <;> (try split) <;> simp only [List.length_set]

private theorem u8_len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; split <;> (try split) <;> simp only [List.length_set]

private theorem i64_ref_set_same (xs : List Int) (i v : Int) (h0 : 0 <= i)
    (h1 : i < aI64VecLenTyped xs) :
    aI64VecRefTyped (aI64VecSetTyped xs i v) i = v := by
  unfold aI64VecRefTyped aI64VecSetTyped aI64VecLenTyped at *
  have hlt : Not (i < 0) := by omega
  have hnat : i.toNat < xs.length := by
    have h1' : i < (xs.length : Int) := h1
    omega
  simp only [hlt, ite_false, List.getElem?_set_self hnat, Option.getD_some]

private theorem i64_ref_set_ne (xs : List Int) (i j v : Int) (hi : 0 <= i)
    (hj : 0 <= j) (hne : Not (j = i)) :
    aI64VecRefTyped (aI64VecSetTyped xs i v) j = aI64VecRefTyped xs j := by
  unfold aI64VecRefTyped aI64VecSetTyped
  have hlti : Not (i < 0) := by omega
  have hltj : Not (j < 0) := by omega
  have hneN : i.toNat ≠ j.toNat := by omega
  simp only [hlti, hltj, ite_false, List.getElem?_set_ne hneN]

private theorem u8_ref_set_ne (xs : List Int) (i j v : Int) (hi : 0 <= i)
    (hj : 0 <= j) (hne : Not (j = i)) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) j = aU8VecRefTyped xs j := by
  unfold aU8VecRefTyped aU8VecSetTyped
  have hlti : Not (i < 0) := by omega
  have hltj : Not (j < 0) := by omega
  have hneN : i.toNat ≠ j.toNat := by omega
  simp only [hlti, hltj, ite_false, List.getElem?_set_ne hneN]

private theorem put_i64_len (mt : List Int) (i v : Int) :
    aI64VecLenTyped (mp4_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold mp4_checked_put_i64_typed; split
  . exact i64_len_set mt i v
  . rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 <= i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (mp4_checked_put_i64_typed mt i v) i = v := by
  unfold mp4_checked_put_i64_typed
  have hc : ((decide (i >= 0)) && (decide (i < aI64VecLenTyped mt))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc]
  exact i64_ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 <= j) (hne : Not (j = i)) :
    aI64VecRefTyped (mp4_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold mp4_checked_put_i64_typed; split
  . rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64_ref_set_ne mt i j v (by omega) hj hne
  . rfl

private theorem put_u8_len (dst : List Int) (wp b : Int) :
    aU8VecLenTyped (mp4_checked_put_u8_typed dst wp b) = aU8VecLenTyped dst := by
  unfold mp4_checked_put_u8_typed; split
  . exact u8_len_set dst wp b
  . rfl

private theorem u8_ref_set_same (xs : List Int) (i v : Int) (h0 : 0 <= i)
    (h1 : i < aU8VecLenTyped xs) (hv0 : 0 <= v) (hv1 : v <= 255) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) i = v := by
  unfold aU8VecRefTyped aU8VecSetTyped aU8VecLenTyped aU8Wrap at *
  have hlt : Not (i < 0) := by omega
  have hnat : i.toNat < xs.length := by
    have h1' : i < (xs.length : Int) := h1
    omega
  simp only [hlt, ite_false, List.getElem?_set_self hnat, Option.getD_some]
  omega

private theorem put_u8_ref_same (dst : List Int) (wp b : Int) (h0 : 0 <= wp)
    (h1 : wp < aU8VecLenTyped dst) (hb0 : 0 <= b) (hb1 : b <= 255) :
    aU8VecRefTyped (mp4_checked_put_u8_typed dst wp b) wp = b := by
  unfold mp4_checked_put_u8_typed
  have hc : (((decide (wp >= 0)) && (decide (wp < aU8VecLenTyped dst))) &&
      (decide (b >= 0)) && (decide (b <= 255))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc]
  exact u8_ref_set_same dst wp b h0 h1 hb0 hb1

private theorem put_u8_ref_ne (dst : List Int) (wp j b : Int) (hj : 0 <= j) (hne : Not (j = wp)) :
    aU8VecRefTyped (mp4_checked_put_u8_typed dst wp b) j = aU8VecRefTyped dst j := by
  unfold mp4_checked_put_u8_typed; split
  . rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact u8_ref_set_ne dst wp j b (by omega) hj hne
  . rfl

private theorem put_be32_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (mp4_checked_put_be32_typed dst p v) = aU8VecLenTyped dst := by
  unfold mp4_checked_put_be32_typed; simp only [put_u8_len]

private theorem put_be32_ref_outside (dst : List Int) (p j v : Int) (hj : 0 <= j)
    (hout : j < p \/ p + 4 <= j) :
    aU8VecRefTyped (mp4_checked_put_be32_typed dst p v) j = aU8VecRefTyped dst j := by
  unfold mp4_checked_put_be32_typed
  rw [put_u8_ref_ne _ _ j _ hj (by omega), put_u8_ref_ne _ _ j _ hj (by omega),
      put_u8_ref_ne _ _ j _ hj (by omega), put_u8_ref_ne _ _ j _ hj (by omega)]

private theorem get_be32_put_be32_one (dst : List Int) (p : Int) (hp0 : 0 <= p)
    (hp4 : p + 4 <= aU8VecLenTyped dst) :
    mp4_checked_get_be32_typed (mp4_checked_put_be32_typed dst p 1) p = 1 := by
  have hlen : aU8VecLenTyped (mp4_checked_put_be32_typed dst p 1) = aU8VecLenTyped dst :=
    put_be32_len dst p 1
  unfold mp4_checked_get_be32_typed mp4_checked_get_u8_typed
  rw [hlen]
  have h0 : ((decide (p >= 0)) && (decide (p < aU8VecLenTyped dst))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h1 : ((decide (p + 1 >= 0)) && (decide (p + 1 < aU8VecLenTyped dst))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h2 : ((decide (p + 2 >= 0)) && (decide (p + 2 < aU8VecLenTyped dst))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h3 : ((decide (p + 3 >= 0)) && (decide (p + 3 < aU8VecLenTyped dst))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
  unfold mp4_checked_put_be32_typed
  have hb0 : aU8VecRefTyped (mp4_checked_put_u8_typed (mp4_checked_put_u8_typed
      (mp4_checked_put_u8_typed (mp4_checked_put_u8_typed dst p (Int.fmod (Int.fdiv 1 16777216) 256))
        (p + 1) (Int.fmod (Int.fdiv 1 65536) 256)) (p + 2) (Int.fmod (Int.fdiv 1 256) 256))
      (p + 3) (Int.fmod 1 256)) p = 0 := by
    rw [put_u8_ref_ne _ _ p _ (by omega) (by omega), put_u8_ref_ne _ _ p _ (by omega) (by omega),
        put_u8_ref_ne _ _ p _ (by omega) (by omega),
        put_u8_ref_same dst p _ (by omega) (by omega) (by decide) (by decide)]; decide
  have hb1 : aU8VecRefTyped (mp4_checked_put_u8_typed (mp4_checked_put_u8_typed
      (mp4_checked_put_u8_typed (mp4_checked_put_u8_typed dst p (Int.fmod (Int.fdiv 1 16777216) 256))
        (p + 1) (Int.fmod (Int.fdiv 1 65536) 256)) (p + 2) (Int.fmod (Int.fdiv 1 256) 256))
      (p + 3) (Int.fmod 1 256)) (p + 1) = 0 := by
    rw [put_u8_ref_ne _ _ (p + 1) _ (by omega) (by omega), put_u8_ref_ne _ _ (p + 1) _ (by omega) (by omega),
        put_u8_ref_same _ (p + 1) _ (by omega) (by rw [put_u8_len]; omega) (by decide) (by decide)]; decide
  have hb2 : aU8VecRefTyped (mp4_checked_put_u8_typed (mp4_checked_put_u8_typed
      (mp4_checked_put_u8_typed (mp4_checked_put_u8_typed dst p (Int.fmod (Int.fdiv 1 16777216) 256))
        (p + 1) (Int.fmod (Int.fdiv 1 65536) 256)) (p + 2) (Int.fmod (Int.fdiv 1 256) 256))
      (p + 3) (Int.fmod 1 256)) (p + 2) = 0 := by
    rw [put_u8_ref_ne _ _ (p + 2) _ (by omega) (by omega),
        put_u8_ref_same _ (p + 2) _ (by omega) (by simp only [put_u8_len]; omega) (by decide) (by decide)]; decide
  have hb3 : aU8VecRefTyped (mp4_checked_put_u8_typed (mp4_checked_put_u8_typed
      (mp4_checked_put_u8_typed (mp4_checked_put_u8_typed dst p (Int.fmod (Int.fdiv 1 16777216) 256))
        (p + 1) (Int.fmod (Int.fdiv 1 65536) 256)) (p + 2) (Int.fmod (Int.fdiv 1 256) 256))
      (p + 3) (Int.fmod 1 256)) (p + 3) = 1 := by
    rw [put_u8_ref_same _ (p + 3) _ (by omega) (by simp only [put_u8_len]; omega) (by decide) (by decide)]; decide
  rw [hb0, hb1, hb2, hb3]; decide

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (mp4_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold mp4_checked_meta_write_typed; split <;> simp only [put_i64_len]

private theorem meta_write_ref (mt : List Int) (hm : 10 <= aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int) (hi0 : 0 <= i) (hi1 : i < 10) :
    aI64VecRefTyped (mp4_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else s9 := by
  unfold mp4_checked_meta_write_typed
  have hnot : Not (aI64VecLenTyped mt < 10) := by omega
  rw [dite_eq_right hnot]
  have hc : i = 9 \/ i = 8 \/ i = 7 \/ i = 6 \/ i = 5 \/ i = 4 \/ i = 3 \/ i = 2 \/ i = 1 \/ i = 0 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  . repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]; rfl

private theorem meta_fail_rc_typed (mt : List Int) (e : Int) (hm : 10 <= aI64VecLenTyped mt) :
    mp4_checked_mp4_meta_rc_typed (mp4_checked_meta_fail_typed mt e) = e := by
  have hlen := meta_write_len mt e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)
  unfold mp4_checked_mp4_meta_rc_typed mp4_checked_get_i64_typed mp4_checked_meta_fail_typed
  have hnot : Not (aI64VecLenTyped (mp4_checked_meta_write_typed mt e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)) < 10) := by omega
  rw [dite_eq_right hnot]
  have h0 : ((decide ((0 : Int) >= 0)) && (decide (0 < aI64VecLenTyped (mp4_checked_meta_write_typed mt e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1))))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left h0]
  exact meta_write_ref mt hm e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0 (by omega) (by omega)

/-! ## Section 2: Universal Invariant & Anti-CVE Theorems -/

/-- Universal Theorem 1: exact flag constants (`1, 2, 4, 8, 16, 32`), `mp4-flags-valid?` (`0..63`),
    `flag-set?`, `check-span`, `max-i64`, `get-u8`, `get-be32` bounds, and `MAX_FIXNUM` (`aFxHalf = 2^60`) cap safety. -/
theorem mp4_flags_span_word_ranges_and_fixnum_caps_universal
    (buf : List Int) (n pos k i p a b flags bit : Int) :
    mp4_checked_mp4_flag_require_ftyp_first_typed = 1 /\
    mp4_checked_mp4_flag_require_moov_typed = 2 /\
    mp4_checked_mp4_flag_forbid_uuid_typed = 4 /\
    mp4_checked_mp4_flag_forbid_size_zero_typed = 8 /\
    mp4_checked_mp4_flag_require_faststart_typed = 16 /\
    mp4_checked_mp4_flag_require_isom_brand_typed = 32 /\
    (mp4_checked_mp4_flags_valid_p_typed flags = true <-> 0 <= flags /\ flags <= 63) /\
    (Not (bit = 1) -> Not (bit = 2) -> Not (bit = 4) -> Not (bit = 8) ->
      Not (bit = 16) -> Not (bit = 32) ->
      mp4_checked_flag_set_p_typed flags bit = false) /\
    (mp4_checked_check_span_typed n pos k = true <->
      0 <= n /\ 0 <= pos /\ pos <= n /\ 0 <= k /\ k <= n - pos) /\
    mp4_checked_max_i64_typed a b = (if b <= a then a else b) /\
    (0 <= mp4_checked_get_u8_typed buf i /\ mp4_checked_get_u8_typed buf i <= 255) /\
    (0 <= mp4_checked_get_be32_typed buf p /\ mp4_checked_get_be32_typed buf p <= 4294967295) /\
    (forall hi lo : Int, 0 <= hi -> hi < 268435456 -> 0 <= lo -> lo <= 4294967295 ->
      hi * 4294967296 + lo < aFxHalf) /\
    (forall mdat_len : Int, 0 <= mdat_len -> mdat_len <= 4294967287 ->
      152 + mdat_len < aFxHalf) := by
  have hu8 := get_u8_bounds buf i
  have hbe := get_be32_bounds buf p
  and_intros
  . rfl
  . rfl
  . rfl
  . rfl
  . rfl
  . rfl
  . simp only [mp4_checked_mp4_flags_valid_p_typed, Bool.and_eq_true, decide_eq_true_eq]
  . intro h1 h2 h4 h8 h16 h32; unfold mp4_checked_flag_set_p_typed
    simp only [h1, h2, h4, h8, h16, h32, reduceDIte]
  . simp only [mp4_checked_check_span_typed, Bool.and_eq_true, decide_eq_true_eq]; omega
  . unfold mp4_checked_max_i64_typed; split <;> rfl
  . exact hu8.1
  . exact hu8.2
  . exact hbe.1
  . exact hbe.2
  . intro hi lo hhi0 hhi1 hlo0 hlo1; unfold aFxHalf; omega
  . intro mdat_len hm0 hm1; unfold aFxHalf; omega
#print axioms mp4_flags_span_word_ranges_and_fixnum_caps_universal

/-- Universal Theorem 2: exact 4CC printable ASCII specification (`32 <= b <= 126` for all 4 bytes). -/
theorem mp4_printable_ascii_and_fourcc_universal (buf : List Int) (b p : Int) :
    (mp4_checked_printable_ascii_p_typed b = true <-> 32 <= b /\ b <= 126) /\
    (mp4_checked_valid_fourcc_p_typed buf p = true <->
      (32 <= mp4_checked_get_u8_typed buf p /\ mp4_checked_get_u8_typed buf p <= 126) /\
      (32 <= mp4_checked_get_u8_typed buf (p + 1) /\ mp4_checked_get_u8_typed buf (p + 1) <= 126) /\
      (32 <= mp4_checked_get_u8_typed buf (p + 2) /\ mp4_checked_get_u8_typed buf (p + 2) <= 126) /\
      (32 <= mp4_checked_get_u8_typed buf (p + 3) /\ mp4_checked_get_u8_typed buf (p + 3) <= 126)) := by
  constructor
  . simp only [mp4_checked_printable_ascii_p_typed, Bool.and_eq_true, decide_eq_true_eq]
  . unfold mp4_checked_valid_fourcc_p_typed mp4_checked_printable_ascii_p_typed; grind
#print axioms mp4_printable_ascii_and_fourcc_universal

/-- Universal Theorem 3: metadata vector invariants (`mp4-meta-new`, `mp4-meta-rc`, `meta-write`,
    `meta-fail` slot hygiene, stale-meta independence, and undersized-meta safety). -/
theorem mp4_meta_hygiene_and_reuse_universal
    (mt : List Int) (err s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped mp4_checked_mp4_meta_new_typed = 10 /\
    mp4_checked_mp4_meta_rc_typed mp4_checked_mp4_meta_new_typed = -1 /\
    (aI64VecLenTyped mt < 10 ->
      mp4_checked_mp4_meta_rc_typed mt = -1 /\
      mp4_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 = mt /\
      mp4_checked_meta_fail_typed mt err = mt) /\
    aI64VecLenTyped (mp4_checked_meta_fail_typed mt err) = aI64VecLenTyped mt /\
    (10 <= aI64VecLenTyped mt ->
      mp4_checked_mp4_meta_rc_typed (mp4_checked_meta_fail_typed mt err) = err /\
      aI64VecRefTyped (mp4_checked_meta_fail_typed mt err) 0 = err /\
      (forall j : Int, 1 <= j -> j < 10 ->
        aI64VecRefTyped (mp4_checked_meta_fail_typed mt err) j = -1) /\
      (forall mt2 : List Int, 10 <= aI64VecLenTyped mt2 -> forall j : Int, 0 <= j -> j < 10 ->
        aI64VecRefTyped (mp4_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) j =
        aI64VecRefTyped (mp4_checked_meta_write_typed mt2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) j)) := by
  have hflen : aI64VecLenTyped (mp4_checked_meta_fail_typed mt err) = aI64VecLenTyped mt :=
    meta_write_len mt _ _ _ _ _ _ _ _ _ _
  and_intros
  . decide
  . decide
  . intro h; and_intros <;> simp only [mp4_checked_mp4_meta_rc_typed, mp4_checked_meta_write_typed,
      mp4_checked_meta_fail_typed, h, reduceDIte]
  . exact hflen
  . intro hge
    have href : forall j : Int, 0 <= j -> j < 10 ->
        aI64VecRefTyped (mp4_checked_meta_fail_typed mt err) j = if j = 0 then err else -1 := by
      intro j hj0 hj1; unfold mp4_checked_meta_fail_typed
      rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ j hj0 hj1]; repeat (first | rfl | split)
    refine And.intro (meta_fail_rc_typed mt err hge)
      (And.intro (by simpa using href 0 (by omega) (by omega))
      (And.intro (fun j hj1 hj10 => by simpa [show Not (j = 0) by omega] using href j (by omega) hj10) ?_))
    intro mt2 hge2 j hj0 hj10
    rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ j hj0 hj10,
        meta_write_ref mt2 hge2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10]
#print axioms mp4_meta_hygiene_and_reuse_universal

private theorem clear_short_meta_loop_spec (rem : Nat) :
    forall (mt : List Int) (i : Int), 0 <= i ->
      aI64VecLenTyped (mp4_checked_clear_short_meta_loop_typed mt i (rem : Int) (by omega)) =
        aI64VecLenTyped mt /\
      (forall j : Int, 0 <= j -> j < aI64VecLenTyped mt ->
        aI64VecRefTyped (mp4_checked_clear_short_meta_loop_typed mt i (rem : Int) (by omega)) j =
          if i <= j /\ j < i + (rem : Int) then -1 else aI64VecRefTyped mt j) := by
  induction rem with
  | zero =>
    intro mt i hi
    rw [mp4_checked_clear_short_meta_loop_typed.eq_def]
    rw [dite_eq_left (show ((0 : Nat) : Int) <= 0 by omega)]
    refine And.intro rfl ?_
    intro j hj0 hj1
    have hnot : Not (i <= j /\ j < i + ((0 : Nat) : Int)) := by omega
    simp only [hnot, ite_false]
  | succ k ih =>
    intro mt i hi
    rw [mp4_checked_clear_short_meta_loop_typed.eq_def]
    have hpos : Not (((Nat.succ k : Nat) : Int) <= 0) := by omega
    rw [dite_eq_right hpos]
    by_cases hge : i >= aI64VecLenTyped mt
    . rw [dite_eq_left hge]
      refine And.intro rfl ?_
      intro j hj0 hj1
      have hnot : Not (i <= j /\ j < i + ((Nat.succ k : Nat) : Int)) := by omega
      simp only [hnot, ite_false]
    . rw [dite_eq_right hge]
      have hstep := ih (mp4_checked_put_i64_typed mt i (-1)) (i + 1) (by omega)
      have hlen1 := put_i64_len mt i (-1)
      have hsub : ((Nat.succ k : Nat) : Int) - 1 = (k : Int) := by omega
      have hcall : mp4_checked_clear_short_meta_loop_typed (mp4_checked_put_i64_typed mt i (-1)) (i + 1)
          (((Nat.succ k : Nat) : Int) - 1) (by omega) =
          mp4_checked_clear_short_meta_loop_typed (mp4_checked_put_i64_typed mt i (-1)) (i + 1)
          (k : Int) (by omega) := by
        simp only [hsub]
      rw [hcall]
      refine And.intro (by rw [hstep.1, hlen1]) ?_
      intro j hj0 hj1
      rw [hstep.2 j hj0 (by rw [hlen1]; exact hj1)]
      by_cases hji : j = i
      . subst hji
        have hnot : Not (j + 1 <= j /\ j < j + 1 + (k : Int)) := by omega
        have hyes : j <= j /\ j < j + ((Nat.succ k : Nat) : Int) := by omega
        simp only [hnot, hyes, ite_false, ite_true]
        exact put_i64_ref_same mt j (-1) hj0 hj1
      . rw [put_i64_ref_ne mt i j (-1) hj0 hji]
        by_cases hin : i <= j /\ j < i + ((Nat.succ k : Nat) : Int)
        . have hin2 : i + 1 <= j /\ j < i + 1 + (k : Int) := by omega
          simp only [hin2, hin, ite_true]
        . have hin2 : Not (i + 1 <= j /\ j < i + 1 + (k : Int)) := by omega
          simp only [hin2, hin, ite_false]

/-- Universal Theorem 4: `clear-short-meta` preserves length and overwrites every slot `0..len-1`
    with `-1`; `mp4-validate-into` on any short `mt` (`len < 10`) clears every slot to `-1` and
    yields `mp4-meta-rc = -1`. -/
theorem mp4_clear_short_meta_universal
    (buf mt : List Int) (off len flags max_boxes max_depth : Int) :
    aI64VecLenTyped (mp4_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt /\
    (forall j : Int, 0 <= j -> j < aI64VecLenTyped mt ->
      aI64VecRefTyped (mp4_checked_clear_short_meta_typed mt) j = -1) /\
    (aI64VecLenTyped mt < 10 ->
      mp4_checked_mp4_validate_into_typed buf off len flags max_boxes max_depth mt =
        mp4_checked_clear_short_meta_typed mt /\
      mp4_checked_mp4_meta_rc_typed
        (mp4_checked_mp4_validate_into_typed buf off len flags max_boxes max_depth mt) = -1) := by
  have hnn := i64_len_nonneg mt
  have hcs : aI64VecLenTyped (mp4_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt /\
      (forall j : Int, 0 <= j -> j < aI64VecLenTyped mt ->
        aI64VecRefTyped (mp4_checked_clear_short_meta_typed mt) j = -1) := by
    unfold mp4_checked_clear_short_meta_typed; dsimp only
    by_cases hle : aI64VecLenTyped mt <= 0
    . rw [dite_eq_left hle]; exact And.intro rfl (fun j hj0 hj1 => by omega)
    . rw [dite_eq_right hle]
      have hspec := clear_short_meta_loop_spec (aI64VecLenTyped mt).toNat mt 0 (by omega)
      have heq : ((aI64VecLenTyped mt).toNat : Int) = aI64VecLenTyped mt := by omega
      have hcall : mp4_checked_clear_short_meta_loop_typed mt 0 (aI64VecLenTyped mt) (by omega) =
          mp4_checked_clear_short_meta_loop_typed mt 0 ((aI64VecLenTyped mt).toNat : Int) (by omega) := by
        simp only [heq]
      rw [hcall]
      refine And.intro hspec.1 ?_
      intro j hj0 hj1
      have hdom : (0 : Int) <= j /\ j < 0 + ((aI64VecLenTyped mt).toNat : Int) := by omega
      rw [hspec.2 j hj0 hj1]; simp only [hdom, and_self, ite_true]
  refine And.intro hcs.1 (And.intro hcs.2 ?_)
  intro hlt
  have hv : mp4_checked_mp4_validate_into_typed buf off len flags max_boxes max_depth mt =
      mp4_checked_clear_short_meta_typed mt := by
    unfold mp4_checked_mp4_validate_into_typed; rw [dite_eq_left hlt]
  refine And.intro hv ?_
  rw [hv]; unfold mp4_checked_mp4_meta_rc_typed
  rw [hcs.1, dite_eq_left hlt]
#print axioms mp4_clear_short_meta_universal

/-- Universal Theorem 5: `mp4-err-msg` returns exact distinct non-empty diagnostics for every
    error code `-1..-12` and `"mp4: ok"` (`[109, 112, 52, 58, 32, 111, 107]`) otherwise. -/
theorem mp4_err_msg_complete_universal (r : Int) :
    ((r < -12 \/ r >= 0) -> mp4_checked_mp4_err_msg_typed r = [109, 112, 52, 58, 32, 111, 107]) /\
    (mp4_checked_mp4_err_msg_typed (-1) ≠ mp4_checked_mp4_err_msg_typed (-2)) /\
    (mp4_checked_mp4_err_msg_typed (-3) ≠ mp4_checked_mp4_err_msg_typed (-4)) /\
    (mp4_checked_mp4_err_msg_typed (-5) ≠ mp4_checked_mp4_err_msg_typed (-6)) /\
    (mp4_checked_mp4_err_msg_typed (-7) ≠ mp4_checked_mp4_err_msg_typed (-8)) /\
    (mp4_checked_mp4_err_msg_typed (-9) ≠ mp4_checked_mp4_err_msg_typed (-10)) /\
    (mp4_checked_mp4_err_msg_typed (-11) ≠ mp4_checked_mp4_err_msg_typed (-12)) /\
    (forall e : Int, -12 <= e -> e <= -1 ->
      0 < (mp4_checked_mp4_err_msg_typed e).length /\
      mp4_checked_mp4_err_msg_typed e ≠ [109, 112, 52, 58, 32, 111, 107]) := by
  and_intros
  . intro h; unfold mp4_checked_mp4_err_msg_typed
    repeat (rw [dite_eq_right (by omega)])
  . decide
  . decide
  . decide
  . decide
  . decide
  . decide
  . intro e h1 h2
    have hc : e = -1 \/ e = -2 \/ e = -3 \/ e = -4 \/ e = -5 \/ e = -6 \/
              e = -7 \/ e = -8 \/ e = -9 \/ e = -10 \/ e = -11 \/ e = -12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
#print axioms mp4_err_msg_complete_universal

/-- Universal Theorem 6: `mp4-validate-into` rejects invalid spans, flags outside `0..63`,
    `max-boxes` outside `1..65536`, and `max-depth` outside `1..16` with `-1`; passes `avail = len`
    (not `off + len`) to `scan-top-loop`; `mp4-valid?` holds iff `mp4-validate >= 0`. -/
theorem mp4_validate_arg_guards_and_valid_iff_universal
    (buf mt : List Int) (off len flags max_boxes max_depth : Int) :
    (10 <= aI64VecLenTyped mt ->
      (off < 0 \/ off > aU8VecLenTyped buf \/ len < 0 \/ len > aU8VecLenTyped buf - off \/
       flags < 0 \/ flags > 63 \/ max_boxes < 1 \/ max_boxes > 65536 \/
       max_depth < 1 \/ max_depth > 16) ->
      mp4_checked_mp4_validate_into_typed buf off len flags max_boxes max_depth mt =
        mp4_checked_meta_fail_typed mt (-1) /\
      mp4_checked_mp4_meta_rc_typed
        (mp4_checked_mp4_validate_into_typed buf off len flags max_boxes max_depth mt) = -1) /\
    ((off < 0 \/ off > aU8VecLenTyped buf \/ len < 0 \/ len > aU8VecLenTyped buf - off \/
      flags < 0 \/ flags > 63 \/ max_boxes < 1 \/ max_boxes > 65536 \/
      max_depth < 1 \/ max_depth > 16) ->
      mp4_checked_mp4_validate_typed buf off len flags max_boxes max_depth = -1 /\
      mp4_checked_mp4_valid_p_typed buf off len flags max_boxes max_depth = false) /\
    (10 <= aI64VecLenTyped mt -> 0 <= off -> off <= aU8VecLenTyped buf ->
      forall (hl0 : 0 <= len), len <= aU8VecLenTyped buf - off ->
      0 <= flags -> flags <= 63 -> 1 <= max_boxes -> max_boxes <= 65536 ->
      1 <= max_depth -> max_depth <= 16 ->
      mp4_checked_mp4_validate_into_typed buf off len flags max_boxes max_depth mt =
        mp4_checked_scan_top_loop_typed buf off (off + len) len flags max_boxes max_depth 0
          (mp4_checked_meta_write_typed mt 0 0 0 0 0 0 0 0 0 0) len (by omega)) /\
    (mp4_checked_mp4_valid_p_typed buf off len flags max_boxes max_depth = true <->
      0 <= mp4_checked_mp4_validate_typed buf off len flags max_boxes max_depth) := by
  have hnn := u8_len_nonneg buf
  have hguard : forall (m : List Int), 10 <= aI64VecLenTyped m ->
      (off < 0 \/ off > aU8VecLenTyped buf \/ len < 0 \/ len > aU8VecLenTyped buf - off \/
       flags < 0 \/ flags > 63 \/ max_boxes < 1 \/ max_boxes > 65536 \/
       max_depth < 1 \/ max_depth > 16) ->
      mp4_checked_mp4_validate_into_typed buf off len flags max_boxes max_depth m =
        mp4_checked_meta_fail_typed m (-1) := by
    intro m hm hbad
    unfold mp4_checked_mp4_validate_into_typed mp4_checked_check_span_typed mp4_checked_mp4_flags_valid_p_typed
    dsimp only; grind
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro hm hbad
    have h1 := hguard mt hm hbad
    exact And.intro h1 (by rw [h1]; exact meta_fail_rc_typed mt (-1) hm)
  . intro hbad
    have hm0 : 10 <= aI64VecLenTyped mp4_checked_mp4_meta_new_typed := by decide
    have h1 := hguard mp4_checked_mp4_meta_new_typed hm0 hbad
    have hrc : mp4_checked_mp4_validate_typed buf off len flags max_boxes max_depth = -1 := by
      unfold mp4_checked_mp4_validate_typed; rw [h1]; exact meta_fail_rc_typed _ (-1) hm0
    exact And.intro hrc (by unfold mp4_checked_mp4_valid_p_typed; rw [hrc]; decide)
  . intro hm ho0 ho1 hl0 hl1 hf0 hf1 hb0 hb1 hd0 hd1
    unfold mp4_checked_mp4_validate_into_typed mp4_checked_check_span_typed mp4_checked_mp4_flags_valid_p_typed
    rw [dite_eq_right (by omega), dite_eq_right (by grind)]
  . unfold mp4_checked_mp4_valid_p_typed; simp only [decide_eq_true_eq]
#print axioms mp4_validate_arg_guards_and_valid_iff_universal

/-- Universal Theorem 7: `parse-box-hdr` framing for `< 8` bytes (`-9` nested, `-11` top trailing,
    `-2` top initial), invalid 4CC (`-2`), and standard 32-bit boxes (`-3` on `sz32 < 8` or `> rem`,
    `8` on valid non-uuid). -/
theorem mp4_parse_box_hdr_framing_32bit_universal
    (buf : List Int) (p c_end top_boxes flags : Int) (is_top : Bool) :
    (c_end - p < 8 -> is_top = false ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -9) /\
    (c_end - p < 8 -> is_top = true -> 0 < top_boxes ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -11) /\
    (c_end - p < 8 -> is_top = true -> top_boxes <= 0 ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -2) /\
    (8 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = false ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -2) /\
    (8 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      let sz32 := mp4_checked_get_be32_typed buf p
      sz32 ≠ 0 -> sz32 ≠ 1 -> (sz32 < 8 \/ sz32 > c_end - p) ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -3) /\
    (8 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      let sz32 := mp4_checked_get_be32_typed buf p
      let btype := mp4_checked_get_be32_typed buf (p + 4)
      8 <= sz32 -> sz32 <= c_end - p -> btype ≠ 1970628964 ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = 8) := by
  unfold mp4_checked_parse_box_hdr_typed; dsimp only; grind
#print axioms mp4_parse_box_hdr_framing_32bit_universal

/-- Universal Theorem 8: 64-bit `largesize` (`sz32 == 1`) header framing (`-2` if `< 16`, `-3` on
    `hi >= 268435456` fixnum cap or `lsz < 16` or `lsz > rem`, `16` on valid non-uuid), plus exact
    `box-size-checked` and `box-hdr-flags` specifications. -/
theorem mp4_parse_box_hdr_largesize_and_flags_universal
    (buf : List Int) (p c_end top_boxes flags : Int) (is_top : Bool) :
    (8 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf p = 1 -> c_end - p < 16 ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -2) /\
    (16 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf p = 1 ->
      268435456 <= mp4_checked_get_be32_typed buf (p + 8) ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -3) /\
    (16 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf p = 1 ->
      mp4_checked_get_be32_typed buf (p + 8) < 268435456 ->
      let lsz := mp4_checked_get_be32_typed buf (p + 8) * 4294967296 + mp4_checked_get_be32_typed buf (p + 12)
      (lsz < 16 \/ lsz > c_end - p) ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -3) /\
    (16 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf p = 1 ->
      mp4_checked_get_be32_typed buf (p + 8) < 268435456 ->
      let lsz := mp4_checked_get_be32_typed buf (p + 8) * 4294967296 + mp4_checked_get_be32_typed buf (p + 12)
      16 <= lsz -> lsz <= c_end - p ->
      mp4_checked_get_be32_typed buf (p + 4) ≠ 1970628964 ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = 16) /\
    (mp4_checked_box_size_checked_typed buf p c_end =
      if mp4_checked_get_be32_typed buf p = 0 then c_end - p
      else if mp4_checked_get_be32_typed buf p = 1 then
        mp4_checked_get_be32_typed buf (p + 8) * 4294967296 + mp4_checked_get_be32_typed buf (p + 12)
      else mp4_checked_get_be32_typed buf p) /\
    (mp4_checked_get_be32_typed buf p = 1 -> mp4_checked_get_be32_typed buf (p + 4) ≠ 1970628964 ->
      mp4_checked_box_hdr_flags_typed buf p = 32) /\
    (mp4_checked_get_be32_typed buf p = 0 -> mp4_checked_get_be32_typed buf (p + 4) ≠ 1970628964 ->
      mp4_checked_box_hdr_flags_typed buf p = 64) /\
    (mp4_checked_get_be32_typed buf p >= 8 -> mp4_checked_get_be32_typed buf (p + 4) = 1970628964 ->
      mp4_checked_box_hdr_flags_typed buf p = 128) := by
  and_intros
  all_goals try (unfold mp4_checked_parse_box_hdr_typed; dsimp only; grind)
  . unfold mp4_checked_box_size_checked_typed; dsimp only; grind
  . intro h1 h2; unfold mp4_checked_box_hdr_flags_typed; simp only [h1, h2, reduceDIte]; decide
  . intro h1 h2; unfold mp4_checked_box_hdr_flags_typed; simp only [h1, h2, reduceDIte]; decide
  . intro h1 h2; unfold mp4_checked_box_hdr_flags_typed
    have hne0 : Not (mp4_checked_get_be32_typed buf p = 0) := by omega
    have hne1 : Not (mp4_checked_get_be32_typed buf p = 1) := by omega
    simp only [hne0, hne1, h2, reduceDIte]; decide
#print axioms mp4_parse_box_hdr_largesize_and_flags_universal

/-- Universal Theorem 9: `size == 0` and `uuid` (`1970628964`) header framing: `size == 0` nested
    rejects with `-9`, `FORBID-SIZE-ZERO` (bit 8) rejects with `-3`, `FORBID-UUID` (bit 4) rejects
    with `-8`, truncated `uuid` rejects with `-2`, and valid `uuid` returns `24` or `32`. -/
theorem mp4_parse_box_hdr_size_zero_and_uuid_universal
    (buf : List Int) (p c_end top_boxes flags : Int) (is_top : Bool) :
    (8 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf p = 0 -> is_top = false ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -9) /\
    (8 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf p = 0 -> is_top = true ->
      mp4_checked_flag_set_p_typed flags 8 = true ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -3) /\
    (8 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf p = 0 -> is_top = true ->
      mp4_checked_flag_set_p_typed flags 8 = false ->
      mp4_checked_get_be32_typed buf (p + 4) ≠ 1970628964 ->
      mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = 8) /\
    (8 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf (p + 4) = 1970628964 ->
      let sz32 := mp4_checked_get_be32_typed buf p
      8 <= sz32 -> sz32 <= c_end - p ->
      (mp4_checked_flag_set_p_typed flags 4 = true ->
        mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -8) /\
      (mp4_checked_flag_set_p_typed flags 4 = false -> sz32 < 24 ->
        mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -2) /\
      (mp4_checked_flag_set_p_typed flags 4 = false -> 24 <= sz32 ->
        mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = 24)) /\
    (16 <= c_end - p -> mp4_checked_valid_fourcc_p_typed buf (p + 4) = true ->
      mp4_checked_get_be32_typed buf p = 1 ->
      mp4_checked_get_be32_typed buf (p + 4) = 1970628964 ->
      mp4_checked_get_be32_typed buf (p + 8) < 268435456 ->
      let lsz := mp4_checked_get_be32_typed buf (p + 8) * 4294967296 + mp4_checked_get_be32_typed buf (p + 12)
      16 <= lsz -> lsz <= c_end - p ->
      (mp4_checked_flag_set_p_typed flags 4 = true ->
        mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -8) /\
      (mp4_checked_flag_set_p_typed flags 4 = false -> lsz < 32 ->
        mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = -2) /\
      (mp4_checked_flag_set_p_typed flags 4 = false -> 32 <= lsz ->
        mp4_checked_parse_box_hdr_typed buf p c_end is_top top_boxes flags = 32)) := by
  unfold mp4_checked_parse_box_hdr_typed; dsimp only; grind
#print axioms mp4_parse_box_hdr_size_zero_and_uuid_universal

private theorem check_brands_loop_spec (rem : Nat) :
    forall (buf : List Int) (p : Int) (req_isom found_isom : Bool),
      (mp4_checked_check_brands_loop_typed buf p (rem : Int) req_isom found_isom (by omega) = 0 <->
        (forall k : Nat, k < rem -> mp4_checked_valid_fourcc_p_typed buf (p + 4 * (k : Int)) = true) /\
        (req_isom = true ->
          found_isom = true \/
          exists k : Nat, k < rem /\
            mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf (p + 4 * (k : Int))) = true)) /\
      (mp4_checked_check_brands_loop_typed buf p (rem : Int) req_isom found_isom (by omega) = 0 \/
       mp4_checked_check_brands_loop_typed buf p (rem : Int) req_isom found_isom (by omega) = -4) := by
  induction rem with
  | zero =>
    intro buf p req_isom found_isom
    rw [mp4_checked_check_brands_loop_typed.eq_def]
    rw [dite_eq_left (show ((0 : Nat) : Int) <= 0 by omega)]
    cases req_isom <;> cases found_isom
    . exact And.intro (Iff.intro (fun _ => And.intro (fun k hk => by omega) (fun h => by cases h)) (fun _ => rfl)) (Or.inl rfl)
    . exact And.intro (Iff.intro (fun _ => And.intro (fun k hk => by omega) (fun h => by cases h)) (fun _ => rfl)) (Or.inl rfl)
    . refine And.intro (Iff.intro (fun h => by cases h) (fun ⟨_, hr⟩ => ?_)) (Or.inr rfl)
      rcases hr rfl with hf | ⟨k, hk, _⟩
      . cases hf
      . omega
    . exact And.intro (Iff.intro (fun _ => And.intro (fun k hk => by omega) (fun _ => Or.inl rfl)) (fun _ => rfl)) (Or.inl rfl)
  | succ n ih =>
    intro buf p req_isom found_isom
    rw [mp4_checked_check_brands_loop_typed.eq_def]
    rw [dite_eq_right (show Not (((Nat.succ n : Nat) : Int) <= 0) by omega)]
    cases hcc : mp4_checked_valid_fourcc_p_typed buf p
    . rw [dite_eq_left (by decide)]
      refine And.intro (Iff.intro (fun h => by omega) (fun ⟨hall, _⟩ => ?_)) (Or.inr rfl)
      have h0 := hall 0 (by omega)
      rw [show p + 4 * ((0 : Nat) : Int) = p by omega] at h0
      rw [hcc] at h0; cases h0
    . rw [dite_eq_right (by decide)]
      have hsub : ((Nat.succ n : Nat) : Int) - 1 = (n : Int) := by omega
      have hfl : (if _h : found_isom = true then true else mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf p)) =
          (found_isom || mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf p)) := by
        cases found_isom <;> rfl
      have hcall : mp4_checked_check_brands_loop_typed buf (p + 4) (((Nat.succ n : Nat) : Int) - 1)
          req_isom (if _h : found_isom = true then true else mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf p)) (by omega) =
          mp4_checked_check_brands_loop_typed buf (p + 4) (n : Int)
          req_isom (found_isom || mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf p)) (by omega) := by
        simp only [hsub, hfl]
      rw [hcall]
      have hstep := ih buf (p + 4) req_isom (found_isom || mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf p))
      refine And.intro (Iff.intro ?_ ?_) hstep.2
      . intro hz
        have ⟨hall, hiso⟩ := hstep.1.mp hz
        refine And.intro ?_ ?_
        . intro k hk
          cases k with
          | zero => rw [show p + 4 * ((0 : Nat) : Int) = p by omega]; exact hcc
          | succ k' =>
            rw [show p + 4 * ((Nat.succ k' : Nat) : Int) = p + 4 + 4 * (k' : Int) by omega]
            exact hall k' (by omega)
        . intro hreq
          rcases hiso hreq with hor | ⟨k', hk', hbk⟩
          . cases found_isom
            . right; exact Exists.intro 0 (And.intro (by omega) (by rw [show p + 4 * ((0 : Nat) : Int) = p by omega]; simpa using hor))
            . left; rfl
          . right; exact Exists.intro (Nat.succ k') (And.intro (by omega)
              (by rw [show p + 4 * ((Nat.succ k' : Nat) : Int) = p + 4 + 4 * (k' : Int) by omega]; exact hbk))
      . intro ⟨hall, hiso⟩
        apply hstep.1.mpr
        refine And.intro ?_ ?_
        . intro k' hk'
          have := hall (Nat.succ k') (by omega)
          rw [show p + 4 * ((Nat.succ k' : Nat) : Int) = p + 4 + 4 * (k' : Int) by omega] at this
          exact this
        . intro hreq
          rcases hiso hreq with hf | ⟨k, hk, hbk⟩
          . left; simp only [hf, Bool.true_or]
          . cases k with
            | zero =>
              left; rw [show p + 4 * ((0 : Nat) : Int) = p by omega] at hbk
              simp only [hbk, Bool.or_true]
            | succ k' =>
              right; exact Exists.intro k' (And.intro (by omega)
                (by rw [show p + 4 * ((Nat.succ k' : Nat) : Int) = p + 4 + 4 * (k' : Int) by omega] at hbk; exact hbk))

/-- Universal Theorem 10: `validate-ftyp` rejects duplicate `ftyp`, `plen < 8`, `plen % 4 != 0`,
    non-4CC major/compatible brands, and (under `req_isom = true` / `MP4-FLAG-REQUIRE-ISOM-BRAND`)
    unrelated non-ISO-BMFF brands with `-4`, returning `0` iff all brands are printable 4CCs and
    (when required) at least one standard ISO BMFF brand is present. -/
theorem mp4_validate_ftyp_and_brands_universal
    (buf : List Int) (pay plen : Int) (seen_ftyp req_isom : Bool) :
    (seen_ftyp = true -> mp4_checked_validate_ftyp_typed buf pay plen seen_ftyp req_isom = -4) /\
    ((plen < 8 \/ Int.fmod plen 4 ≠ 0) ->
      mp4_checked_validate_ftyp_typed buf pay plen seen_ftyp req_isom = -4) /\
    (mp4_checked_valid_fourcc_p_typed buf pay = false ->
      mp4_checked_validate_ftyp_typed buf pay plen seen_ftyp req_isom = -4) /\
    (mp4_checked_isom_brand_p_typed 1769172845 = true /\
     mp4_checked_isom_brand_p_typed 1836069938 = true /\
     mp4_checked_isom_brand_p_typed 1903435808 = true /\
     mp4_checked_isom_brand_p_typed 1635150182 = false) /\
    (seen_ftyp = false -> 8 <= plen -> Int.fmod plen 4 = 0 ->
      mp4_checked_valid_fourcc_p_typed buf pay = true ->
      let n := (Int.fdiv (plen - 8) 4).toNat
      (mp4_checked_validate_ftyp_typed buf pay plen false req_isom = 0 <->
        (forall k : Nat, k < n -> mp4_checked_valid_fourcc_p_typed buf (pay + 8 + 4 * (k : Int)) = true) /\
        (req_isom = true ->
          mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf pay) = true \/
          exists k : Nat, k < n /\
            mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf (pay + 8 + 4 * (k : Int))) = true)) /\
      (mp4_checked_validate_ftyp_typed buf pay plen false req_isom = 0 \/
       mp4_checked_validate_ftyp_typed buf pay plen false req_isom = -4)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro hs; unfold mp4_checked_validate_ftyp_typed; rw [dite_eq_left hs]
  . intro hbad; unfold mp4_checked_validate_ftyp_typed
    cases seen_ftyp
    . rw [dite_eq_right (by decide), dite_eq_left]
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; exact hbad
    . rw [dite_eq_left rfl]
  . intro hcc; unfold mp4_checked_validate_ftyp_typed
    cases seen_ftyp
    . rw [dite_eq_right (by decide)]
      split
      . rfl
      . rw [dite_eq_left (by simp only [hcc]; rfl)]
    . rw [dite_eq_left rfl]
  . exact And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide)))
  . intro _ hplen hmod hcc
    unfold mp4_checked_validate_ftyp_typed
    rw [dite_eq_right (by decide)]
    rw [dite_eq_right (by simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega)]
    rw [dite_eq_right (by simp only [hcc]; decide)]
    have hdiv_nn : 0 <= Int.fdiv (plen - 8) 4 := by
      rw [Int.fdiv_eq_ediv]; omega
    have hcall : forall (q : Int) (hq : q >= 0),
        mp4_checked_check_brands_loop_typed buf (pay + 8) q req_isom
          (mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf pay)) hq =
        mp4_checked_check_brands_loop_typed buf (pay + 8) (q.toNat : Int) req_isom
          (mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf pay)) (by omega) := by
      intro q hq; cases q with
      | ofNat m => rfl
      | negSucc m => omega
    rw [hcall (Int.fdiv (plen - 8) 4) hdiv_nn]
    exact check_brands_loop_spec (Int.fdiv (plen - 8) 4).toNat buf (pay + 8) req_isom
      (mp4_checked_isom_brand_p_typed (mp4_checked_get_be32_typed buf pay))
#print axioms mp4_validate_ftyp_and_brands_universal

/-- Universal Theorem 11: `validate-mvhd`, `validate-tkhd`, `validate-mdhd`, and `validate-hdlr`
    exact version, minimum payload size, non-zero timescale, and printable 4CC handler_type specs. -/
theorem mp4_validate_mvhd_and_tkhd_universal (buf : List Int) (pay plen : Int) :
    (mp4_checked_validate_mvhd_typed buf pay plen = 0 <->
      4 <= plen /\
      ((mp4_checked_get_u8_typed buf pay = 0 /\ 100 <= plen /\
        mp4_checked_get_be32_typed buf (pay + 12) ≠ 0) \/
       (mp4_checked_get_u8_typed buf pay = 1 /\ 112 <= plen /\
        mp4_checked_get_be32_typed buf (pay + 20) ≠ 0))) /\
    (mp4_checked_validate_mvhd_typed buf pay plen = 0 \/
     mp4_checked_validate_mvhd_typed buf pay plen = -6) /\
    (plen < 4 -> mp4_checked_validate_tkhd_typed buf pay plen = -7) /\
    (4 <= plen -> mp4_checked_get_u8_typed buf pay = 0 ->
      mp4_checked_validate_tkhd_typed buf pay plen = if plen < 84 then -7 else 0) /\
    (4 <= plen -> mp4_checked_get_u8_typed buf pay = 1 ->
      mp4_checked_validate_tkhd_typed buf pay plen = if plen < 96 then -7 else 0) /\
    (4 <= plen -> 2 <= mp4_checked_get_u8_typed buf pay ->
      mp4_checked_validate_tkhd_typed buf pay plen = -6) /\
    (mp4_checked_validate_mdhd_typed buf pay plen = 0 <->
      4 <= plen /\
      ((mp4_checked_get_u8_typed buf pay = 0 /\ 24 <= plen /\
        mp4_checked_get_be32_typed buf (pay + 12) ≠ 0) \/
       (mp4_checked_get_u8_typed buf pay = 1 /\ 36 <= plen /\
        mp4_checked_get_be32_typed buf (pay + 20) ≠ 0))) /\
    (mp4_checked_validate_mdhd_typed buf pay plen = 0 \/
     mp4_checked_validate_mdhd_typed buf pay plen = -6) /\
    (mp4_checked_validate_hdlr_typed buf pay plen = 0 <->
      24 <= plen /\ mp4_checked_get_u8_typed buf pay = 0 /\
      mp4_checked_valid_fourcc_p_typed buf (pay + 8) = true) /\
    (mp4_checked_validate_hdlr_typed buf pay plen = 0 \/
     mp4_checked_validate_hdlr_typed buf pay plen = -6) := by
  have hv := get_u8_bounds buf pay
  unfold mp4_checked_validate_mvhd_typed mp4_checked_validate_tkhd_typed
         mp4_checked_validate_mdhd_typed mp4_checked_validate_hdlr_typed
  dsimp only; grind
#print axioms mp4_validate_mvhd_and_tkhd_universal

private theorem check_stsc_loop_spec (rem : Nat) :
    forall (buf : List Int) (p prev : Int),
      (mp4_checked_check_stsc_loop_typed buf p prev (rem : Int) (by omega) = 0 <->
        forall k : Nat, k < rem ->
          1 <= mp4_checked_get_be32_typed buf (p + 12 * (k : Int)) /\
          (match k with
           | 0 => prev < mp4_checked_get_be32_typed buf p
           | Nat.succ k' =>
             mp4_checked_get_be32_typed buf (p + 12 * (k' : Int)) <
               mp4_checked_get_be32_typed buf (p + 12 * ((Nat.succ k' : Nat) : Int))) /\
          1 <= mp4_checked_get_be32_typed buf (p + 12 * (k : Int) + 4) /\
          1 <= mp4_checked_get_be32_typed buf (p + 12 * (k : Int) + 8)) /\
      (mp4_checked_check_stsc_loop_typed buf p prev (rem : Int) (by omega) = 0 \/
       mp4_checked_check_stsc_loop_typed buf p prev (rem : Int) (by omega) = -7) := by
  induction rem with
  | zero =>
    intro buf p prev
    rw [mp4_checked_check_stsc_loop_typed.eq_def]
    rw [dite_eq_left (show ((0 : Nat) : Int) <= 0 by omega)]
    exact And.intro (Iff.intro (fun _ k hk => by omega) (fun _ => rfl)) (Or.inl rfl)
  | succ n ih =>
    intro buf p prev
    rw [mp4_checked_check_stsc_loop_typed.eq_def]
    rw [dite_eq_right (show Not (((Nat.succ n : Nat) : Int) <= 0) by omega)]
    dsimp only
    by_cases hbad : mp4_checked_get_be32_typed buf p < 1 \/
        mp4_checked_get_be32_typed buf p <= prev \/
        mp4_checked_get_be32_typed buf (p + 4) < 1 \/
        mp4_checked_get_be32_typed buf (p + 8) < 1
    . rw [dite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
      refine And.intro (Iff.intro (fun h => by omega) (fun hall => ?_)) (Or.inr rfl)
      have h0 := hall 0 (by omega)
      rw [show p + 12 * ((0 : Nat) : Int) = p by omega] at h0; omega
    . rw [dite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
      have hsub : ((Nat.succ n : Nat) : Int) - 1 = (n : Int) := by omega
      have hcall : mp4_checked_check_stsc_loop_typed buf (p + 12) (mp4_checked_get_be32_typed buf p)
          (((Nat.succ n : Nat) : Int) - 1) (by omega) =
          mp4_checked_check_stsc_loop_typed buf (p + 12) (mp4_checked_get_be32_typed buf p)
          (n : Int) (by omega) := by
        simp only [hsub]
      rw [hcall]
      have hstep := ih buf (p + 12) (mp4_checked_get_be32_typed buf p)
      refine And.intro (Iff.intro ?_ ?_) hstep.2
      . intro hz k hk
        cases k with
        | zero =>
          rw [show p + 12 * ((0 : Nat) : Int) = p by omega]; omega
        | succ k' =>
          have hk' := hstep.1.mp hz k' (by omega)
          cases k' with
          | zero =>
            have h0 : p + 12 * ((1 : Nat) : Int) = p + 12 := by omega
            have h1 : p + 12 + 12 * ((0 : Nat) : Int) = p + 12 := by omega
            have h2 : p + 12 * ((0 : Nat) : Int) = p := by omega
            simpa only [h0, h1, h2] using hk'
          | succ k'' =>
            have h0 : p + 12 * ((Nat.succ (Nat.succ k'') : Nat) : Int) = p + 12 + 12 * ((Nat.succ k'' : Nat) : Int) := by omega
            have h1 : p + 12 * ((Nat.succ k'' : Nat) : Int) = p + 12 + 12 * (k'' : Int) := by omega
            simpa only [h0, h1] using hk'
      . intro hall
        apply hstep.1.mpr
        intro k' hk'
        have hk := hall (Nat.succ k') (by omega)
        cases k' with
        | zero =>
          have h0 : p + 12 * ((1 : Nat) : Int) = p + 12 := by omega
          have h1 : p + 12 + 12 * ((0 : Nat) : Int) = p + 12 := by omega
          have h2 : p + 12 * ((0 : Nat) : Int) = p := by omega
          simpa only [h0, h1, h2] using hk
        | succ k'' =>
          have h0 : p + 12 * ((Nat.succ (Nat.succ k'') : Nat) : Int) = p + 12 + 12 * ((Nat.succ k'' : Nat) : Int) := by omega
          have h1 : p + 12 * ((Nat.succ k'' : Nat) : Int) = p + 12 + 12 * (k'' : Int) := by omega
          simpa only [h0, h1] using hk

/-- Universal Theorem 12: `check-table-v0`, `stsz` (`1937011578`), `stz2` (`1937013298`),
    `stsc` (`1937011555`, strictly ascending `first_chunk >= 1`, `spc >= 1`, `sdi >= 1`),
    `stts` (`1937011827`), `ctts` (`1668576371`), and unknown child boxes (`0`). -/
theorem mp4_check_table_v0_and_stbl_stsz_stsc_stts_universal
    (buf : List Int) (btype pay plen stride avail : Int) :
    (plen < 8 -> mp4_checked_check_table_v0_typed buf pay plen stride = -7) /\
    (8 <= plen -> 1 < mp4_checked_get_u8_typed buf pay ->
      mp4_checked_check_table_v0_typed buf pay plen stride = -6) /\
    (8 <= plen -> mp4_checked_get_u8_typed buf pay = 1 ->
      mp4_checked_check_table_v0_typed buf pay plen stride = -7) /\
    (8 <= plen -> mp4_checked_get_u8_typed buf pay = 0 ->
      mp4_checked_check_table_v0_typed buf pay plen stride =
        if 8 + mp4_checked_get_be32_typed buf (pay + 4) * stride = plen
        then mp4_checked_get_be32_typed buf (pay + 4) else -7) /\
    (plen < 12 -> mp4_checked_validate_stbl_child_typed buf 1937011578 pay plen avail = -7) /\
    (12 <= plen -> 1 < mp4_checked_get_u8_typed buf pay ->
      mp4_checked_validate_stbl_child_typed buf 1937011578 pay plen avail = -6) /\
    (12 <= plen -> mp4_checked_get_u8_typed buf pay = 1 ->
      mp4_checked_validate_stbl_child_typed buf 1937011578 pay plen avail = -7) /\
    (12 <= plen -> mp4_checked_get_u8_typed buf pay = 0 ->
      mp4_checked_validate_stbl_child_typed buf 1937011578 pay plen avail =
        if (if mp4_checked_get_be32_typed buf (pay + 4) = 0
            then 12 + mp4_checked_get_be32_typed buf (pay + 8) * 4 else 12) = plen
        then 0 else -7) /\
    (mp4_checked_validate_stbl_child_typed buf 1937013298 pay plen avail = 0 <->
      12 <= plen /\ mp4_checked_get_u8_typed buf pay = 0 /\
      ((mp4_checked_get_be32_typed buf (pay + 4) = 4 /\
        12 + Int.fdiv (mp4_checked_get_be32_typed buf (pay + 8) + 1) 2 = plen) \/
       (mp4_checked_get_be32_typed buf (pay + 4) = 8 /\
        12 + mp4_checked_get_be32_typed buf (pay + 8) = plen) \/
       (mp4_checked_get_be32_typed buf (pay + 4) = 16 /\
        12 + mp4_checked_get_be32_typed buf (pay + 8) * 2 = plen))) /\
    (mp4_checked_validate_stbl_child_typed buf 1937013298 pay plen avail = 0 \/
     mp4_checked_validate_stbl_child_typed buf 1937013298 pay plen avail = -7) /\
    (let cnt := mp4_checked_check_table_v0_typed buf pay plen 12
     (cnt < 0 -> mp4_checked_validate_stbl_child_typed buf 1937011555 pay plen avail = cnt) /\
     (0 <= cnt ->
       (mp4_checked_validate_stbl_child_typed buf 1937011555 pay plen avail = 0 <->
         forall k : Nat, k < cnt.toNat ->
           1 <= mp4_checked_get_be32_typed buf (pay + 8 + 12 * (k : Int)) /\
           (match k with
            | 0 => 0 < mp4_checked_get_be32_typed buf (pay + 8)
            | Nat.succ k' =>
              mp4_checked_get_be32_typed buf (pay + 8 + 12 * (k' : Int)) <
                mp4_checked_get_be32_typed buf (pay + 8 + 12 * ((Nat.succ k' : Nat) : Int))) /\
           1 <= mp4_checked_get_be32_typed buf (pay + 8 + 12 * (k : Int) + 4) /\
           1 <= mp4_checked_get_be32_typed buf (pay + 8 + 12 * (k : Int) + 8)) /\
       (mp4_checked_validate_stbl_child_typed buf 1937011555 pay plen avail = 0 \/
        mp4_checked_validate_stbl_child_typed buf 1937011555 pay plen avail = -7))) /\
    (mp4_checked_validate_stbl_child_typed buf 1937011827 pay plen avail =
      if mp4_checked_check_table_v0_typed buf pay plen 8 < 0
      then mp4_checked_check_table_v0_typed buf pay plen 8 else 0) /\
    (mp4_checked_validate_stbl_child_typed buf 1668576371 pay plen avail = 0 <->
      8 <= plen /\ mp4_checked_get_u8_typed buf pay <= 1 /\
      8 + mp4_checked_get_be32_typed buf (pay + 4) * 8 = plen) /\
    (mp4_checked_validate_stbl_child_typed buf 1668576371 pay plen avail = 0 \/
     mp4_checked_validate_stbl_child_typed buf 1668576371 pay plen avail = -7) /\
    (btype ≠ 1937007471 -> btype ≠ 1668232756 -> btype ≠ 1937011578 -> btype ≠ 1937013298 ->
      btype ≠ 1937011555 -> btype ≠ 1937011827 -> btype ≠ 1668576371 ->
      mp4_checked_validate_stbl_child_typed buf btype pay plen avail = 0) := by
  have hv := get_u8_bounds buf pay
  have hstsc : forall (q : Int) (hq : q >= 0),
      mp4_checked_check_stsc_loop_typed buf (pay + 8) 0 q hq =
      mp4_checked_check_stsc_loop_typed buf (pay + 8) 0 (q.toNat : Int) (by omega) := by
    intro q hq; cases q with | ofNat m => rfl | negSucc m => omega
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))))))
  . intro h; unfold mp4_checked_check_table_v0_typed; rw [dite_eq_left h]
  . intro h1 h2; unfold mp4_checked_check_table_v0_typed; rw [dite_eq_right (by omega)]; dsimp only; rw [dite_eq_left h2]
  . intro h1 h2; unfold mp4_checked_check_table_v0_typed; rw [dite_eq_right (by omega)]; dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by rw [h2]; decide)]
  . intro h1 h2; unfold mp4_checked_check_table_v0_typed; rw [dite_eq_right (by omega)]; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by rw [h2]; decide)]
    by_cases heq : 8 + mp4_checked_get_be32_typed buf (pay + 4) * stride = plen
    . rw [dite_eq_right (by simp only [heq]; decide)]; simp only [heq, ite_true]
    . rw [dite_eq_left (by simp only [heq]; rfl)]; simp only [heq, ite_false]
  . intro h; unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_stsz_typed
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left rfl, dite_eq_left h]
  . intro h1 h2; unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_stsz_typed
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left rfl, dite_eq_right (by omega)]
    dsimp only; rw [dite_eq_left h2]
  . intro h1 h2; unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_stsz_typed
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left rfl, dite_eq_right (by omega)]
    dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by rw [h2]; decide)]
  . intro h1 h2; unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_stsz_typed
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left rfl, dite_eq_right (by omega)]
    dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by rw [h2]; decide)]
    by_cases hs : mp4_checked_get_be32_typed buf (pay + 4) = 0
    . simp only [hs, ite_true, reduceDIte]
      by_cases heq : 12 + mp4_checked_get_be32_typed buf (pay + 8) * 4 = plen
      . rw [dite_eq_right (by simp only [heq]; decide)]; simp only [heq, ite_true]
      . rw [dite_eq_left (by simp only [heq]; rfl)]; simp only [heq, ite_false]
    . simp only [hs, ite_false, reduceDIte]
      by_cases heq : (12 : Int) = plen
      . rw [dite_eq_right (by simp only [heq]; decide)]; simp only [heq, ite_true]
      . rw [dite_eq_left (by simp only [heq]; rfl)]; simp only [heq, ite_false]
  . unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_stz2_typed; dsimp only; grind
  . unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_stz2_typed; dsimp only; grind
  . constructor
    . intro hlt; unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_stsc_typed
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_left rfl]
      dsimp only; rw [dite_eq_left hlt]
    . intro hge; unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_stsc_typed
      rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
          dite_eq_right (by decide), dite_eq_left rfl]
      dsimp only; rw [dite_eq_right (by omega), hstsc _ hge]
      exact check_stsc_loop_spec (mp4_checked_check_table_v0_typed buf pay plen 12).toNat buf (pay + 8) 0
  . unfold mp4_checked_validate_stbl_child_typed
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left rfl]
    dsimp only; split <;> rfl
  . unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_ctts_typed; dsimp only; grind
  . unfold mp4_checked_validate_stbl_child_typed mp4_checked_validate_ctts_typed; dsimp only; grind
  . intro h1 h2 h3 h4 h5 h6 h7; unfold mp4_checked_validate_stbl_child_typed
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
        dite_eq_right h5, dite_eq_right h6, dite_eq_right h7]
#print axioms mp4_check_table_v0_and_stbl_stsz_stsc_stts_universal

private theorem check_stco_loop_spec (rem : Nat) :
    forall (buf : List Int) (p avail : Int),
      (mp4_checked_check_stco_loop_typed buf p avail (rem : Int) (by omega) = 0 <->
        forall k : Nat, k < rem -> mp4_checked_get_be32_typed buf (p + 4 * (k : Int)) < avail) /\
      (mp4_checked_check_stco_loop_typed buf p avail (rem : Int) (by omega) = 0 \/
       mp4_checked_check_stco_loop_typed buf p avail (rem : Int) (by omega) = -10) := by
  induction rem with
  | zero =>
    intro buf p avail
    rw [mp4_checked_check_stco_loop_typed.eq_def]
    rw [dite_eq_left (show ((0 : Nat) : Int) <= 0 by omega)]
    exact And.intro (Iff.intro (fun _ k hk => by omega) (fun _ => rfl)) (Or.inl rfl)
  | succ n ih =>
    intro buf p avail
    rw [mp4_checked_check_stco_loop_typed.eq_def]
    rw [dite_eq_right (show Not (((Nat.succ n : Nat) : Int) <= 0) by omega)]
    by_cases hge : mp4_checked_get_be32_typed buf p >= avail
    . rw [dite_eq_left hge]
      refine And.intro (Iff.intro (fun h => by omega) (fun hall => ?_)) (Or.inr rfl)
      have h0 := hall 0 (by omega)
      rw [show p + 4 * ((0 : Nat) : Int) = p by omega] at h0; omega
    . rw [dite_eq_right hge]
      have hsub : ((Nat.succ n : Nat) : Int) - 1 = (n : Int) := by omega
      have hcall : mp4_checked_check_stco_loop_typed buf (p + 4) avail (((Nat.succ n : Nat) : Int) - 1) (by omega) =
          mp4_checked_check_stco_loop_typed buf (p + 4) avail (n : Int) (by omega) := by
        simp only [hsub]
      rw [hcall]
      have hstep := ih buf (p + 4) avail
      refine And.intro (Iff.intro ?_ ?_) hstep.2
      . intro hz k hk
        cases k with
        | zero => rw [show p + 4 * ((0 : Nat) : Int) = p by omega]; omega
        | succ k' =>
          rw [show p + 4 * ((Nat.succ k' : Nat) : Int) = p + 4 + 4 * (k' : Int) by omega]
          exact hstep.1.mp hz k' (by omega)
      . intro hall
        apply hstep.1.mpr
        intro k' hk'
        have := hall (Nat.succ k') (by omega)
        rw [show p + 4 * ((Nat.succ k' : Nat) : Int) = p + 4 + 4 * (k' : Int) by omega] at this
        exact this

private theorem check_co64_loop_spec (rem : Nat) :
    forall (buf : List Int) (p avail : Int),
      (mp4_checked_check_co64_loop_typed buf p avail (rem : Int) (by omega) = 0 <->
        forall k : Nat, k < rem ->
          mp4_checked_get_be32_typed buf (p + 8 * (k : Int)) < 268435456 /\
          mp4_checked_get_be32_typed buf (p + 8 * (k : Int)) * 4294967296 +
            mp4_checked_get_be32_typed buf (p + 8 * (k : Int) + 4) < avail) /\
      (mp4_checked_check_co64_loop_typed buf p avail (rem : Int) (by omega) = 0 \/
       mp4_checked_check_co64_loop_typed buf p avail (rem : Int) (by omega) = -10) := by
  induction rem with
  | zero =>
    intro buf p avail
    rw [mp4_checked_check_co64_loop_typed.eq_def]
    rw [dite_eq_left (show ((0 : Nat) : Int) <= 0 by omega)]
    exact And.intro (Iff.intro (fun _ k hk => by omega) (fun _ => rfl)) (Or.inl rfl)
  | succ n ih =>
    intro buf p avail
    rw [mp4_checked_check_co64_loop_typed.eq_def]
    rw [dite_eq_right (show Not (((Nat.succ n : Nat) : Int) <= 0) by omega)]
    dsimp only
    by_cases hbad : mp4_checked_get_be32_typed buf p >= 268435456 \/
        mp4_checked_get_be32_typed buf p * 4294967296 + mp4_checked_get_be32_typed buf (p + 4) >= avail
    . rw [dite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad)]
      refine And.intro (Iff.intro (fun h => by omega) (fun hall => ?_)) (Or.inr rfl)
      have h0 := hall 0 (by omega)
      rw [show p + 8 * ((0 : Nat) : Int) = p by omega] at h0; omega
    . rw [dite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad)]
      have hsub : ((Nat.succ n : Nat) : Int) - 1 = (n : Int) := by omega
      have hcall : mp4_checked_check_co64_loop_typed buf (p + 8) avail (((Nat.succ n : Nat) : Int) - 1) (by omega) =
          mp4_checked_check_co64_loop_typed buf (p + 8) avail (n : Int) (by omega) := by
        simp only [hsub]
      rw [hcall]
      have hstep := ih buf (p + 8) avail
      refine And.intro (Iff.intro ?_ ?_) hstep.2
      . intro hz k hk
        cases k with
        | zero => rw [show p + 8 * ((0 : Nat) : Int) = p by omega]; omega
        | succ k' =>
          rw [show p + 8 * ((Nat.succ k' : Nat) : Int) = p + 8 + 8 * (k' : Int) by omega]
          exact hstep.1.mp hz k' (by omega)
      . intro hall
        apply hstep.1.mpr
        intro k' hk'
        have := hall (Nat.succ k') (by omega)
        rw [show p + 8 * ((Nat.succ k' : Nat) : Int) = p + 8 + 8 * (k' : Int) by omega] at this
        exact this

/-- Universal Theorem 13: `stco` (`1937007471`) and `co64` (`1668232756`) chunk-offset validation
    returns `0` iff the v0 table length is exact AND every chunk offset is strictly `< avail`
    (with `hi < 268435456` for `co64`), rejecting any out-of-bounds offset with `-10`. -/
theorem mp4_stco_co64_chunk_offset_bounds_universal
    (buf : List Int) (pay plen avail : Int) :
    (let cnt := mp4_checked_check_table_v0_typed buf pay plen 4
     (cnt < 0 -> mp4_checked_validate_stbl_child_typed buf 1937007471 pay plen avail = cnt) /\
     (0 <= cnt ->
       (mp4_checked_validate_stbl_child_typed buf 1937007471 pay plen avail = 0 <->
         forall k : Nat, k < cnt.toNat -> mp4_checked_get_be32_typed buf (pay + 8 + 4 * (k : Int)) < avail) /\
       (mp4_checked_validate_stbl_child_typed buf 1937007471 pay plen avail = 0 \/
        mp4_checked_validate_stbl_child_typed buf 1937007471 pay plen avail = -10))) /\
    (let cnt := mp4_checked_check_table_v0_typed buf pay plen 8
     (cnt < 0 -> mp4_checked_validate_stbl_child_typed buf 1668232756 pay plen avail = cnt) /\
     (0 <= cnt ->
       (mp4_checked_validate_stbl_child_typed buf 1668232756 pay plen avail = 0 <->
         forall k : Nat, k < cnt.toNat ->
           mp4_checked_get_be32_typed buf (pay + 8 + 8 * (k : Int)) < 268435456 /\
           mp4_checked_get_be32_typed buf (pay + 8 + 8 * (k : Int)) * 4294967296 +
             mp4_checked_get_be32_typed buf (pay + 8 + 8 * (k : Int) + 4) < avail) /\
       (mp4_checked_validate_stbl_child_typed buf 1668232756 pay plen avail = 0 \/
        mp4_checked_validate_stbl_child_typed buf 1668232756 pay plen avail = -10))) := by
  have hstco : forall (q : Int) (hq : q >= 0),
      mp4_checked_check_stco_loop_typed buf (pay + 8) avail q hq =
      mp4_checked_check_stco_loop_typed buf (pay + 8) avail (q.toNat : Int) (by omega) := by
    intro q hq; cases q with | ofNat m => rfl | negSucc m => omega
  have hco64 : forall (q : Int) (hq : q >= 0),
      mp4_checked_check_co64_loop_typed buf (pay + 8) avail q hq =
      mp4_checked_check_co64_loop_typed buf (pay + 8) avail (q.toNat : Int) (by omega) := by
    intro q hq; cases q with | ofNat m => rfl | negSucc m => omega
  constructor
  . constructor
    . intro hlt; unfold mp4_checked_validate_stbl_child_typed
      rw [dite_eq_left rfl]; dsimp only; rw [dite_eq_left hlt]
    . intro hge; unfold mp4_checked_validate_stbl_child_typed
      rw [dite_eq_left rfl]; dsimp only; rw [dite_eq_right (by omega)]
      rw [hstco _ hge]
      exact check_stco_loop_spec (mp4_checked_check_table_v0_typed buf pay plen 4).toNat buf (pay + 8) avail
  . constructor
    . intro hlt; unfold mp4_checked_validate_stbl_child_typed
      rw [dite_eq_right (by decide), dite_eq_left rfl]; dsimp only; rw [dite_eq_left hlt]
    . intro hge; unfold mp4_checked_validate_stbl_child_typed
      rw [dite_eq_right (by decide), dite_eq_left rfl]; dsimp only; rw [dite_eq_right (by omega)]
      rw [hco64 _ hge]
      exact check_co64_loop_spec (mp4_checked_check_table_v0_typed buf pay plen 8).toNat buf (pay + 8) avail
#print axioms mp4_stco_co64_chunk_offset_bounds_universal

/-- Universal Theorem 14: `bump-box-meta` and `bump-top-meta` enforce `max-boxes` and `max-depth`
    caps with error code `-5`, preserve metadata vector length, and update exact counter slots. -/
theorem mp4_bump_meta_caps_and_slots_universal
    (mt : List Int) (depth top_idx max_boxes max_depth ef add_trak add_moov add_mdat add_mb brand : Int) :
    aI64VecLenTyped (mp4_checked_bump_box_meta_typed mt depth max_boxes max_depth ef add_trak) =
      aI64VecLenTyped mt /\
    aI64VecLenTyped (mp4_checked_bump_top_meta_typed mt top_idx max_boxes max_depth ef
        add_moov add_mdat add_mb brand) = aI64VecLenTyped mt /\
    ((mp4_checked_get_i64_typed mt 1 + 1 > max_boxes \/ depth > max_depth) ->
      mp4_checked_bump_box_meta_typed mt depth max_boxes max_depth ef add_trak =
        mp4_checked_meta_fail_typed mt (-5)) /\
    ((mp4_checked_get_i64_typed mt 1 + 1 > max_boxes \/ 1 > max_depth) ->
      mp4_checked_bump_top_meta_typed mt top_idx max_boxes max_depth ef add_moov add_mdat add_mb brand =
        mp4_checked_meta_fail_typed mt (-5)) /\
    (10 <= aI64VecLenTyped mt ->
      mp4_checked_get_i64_typed mt 1 + 1 <= max_boxes -> 1 <= max_depth ->
      let m1 := mp4_checked_bump_top_meta_typed mt top_idx max_boxes max_depth ef
                  add_moov add_mdat add_mb brand
      aI64VecRefTyped m1 0 = 0 /\
      aI64VecRefTyped m1 1 = mp4_checked_get_i64_typed mt 1 + 1 /\
      aI64VecRefTyped m1 2 = top_idx + 1 /\
      aI64VecRefTyped m1 3 = mp4_checked_get_i64_typed mt 3 + add_moov /\
      aI64VecRefTyped m1 5 = mp4_checked_get_i64_typed mt 5 + add_mdat /\
      aI64VecRefTyped m1 6 = mp4_checked_get_i64_typed mt 6 + add_mb) := by
  and_intros
  . unfold mp4_checked_bump_box_meta_typed; dsimp only; split
    . exact meta_write_len mt _ _ _ _ _ _ _ _ _ _
    . simp only [put_i64_len]
  . unfold mp4_checked_bump_top_meta_typed; dsimp only; split
    . exact meta_write_len mt _ _ _ _ _ _ _ _ _ _
    . exact meta_write_len mt _ _ _ _ _ _ _ _ _ _
  . intro hcap; unfold mp4_checked_bump_box_meta_typed; dsimp only
    rw [dite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hcap)]
  . intro hcap; unfold mp4_checked_bump_top_meta_typed; dsimp only
    rw [dite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hcap)]
  . intro hmt hnb hdp
    unfold mp4_checked_bump_top_meta_typed; dsimp only
    rw [dite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    and_intros <;>
      (rw [meta_write_ref mt hmt _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]; rfl)
#print axioms mp4_bump_meta_caps_and_slots_universal

/-- Universal Theorem 15: nested container step & loop guards propagate header errors, reject
    duplicate `stbl` tables / `mdhd` / `hdlr` / `tkhd` / `mdia` / `mvhd` with `-9`, reject missing
    `mvhd` in `moov` or missing `tkhd`/`mdia` in `trak` with `-6`, propagate `seen_mvhd`/`seen_tkhd`/`seen_mdia`
    across loop iterations, and fail closed with `-9` on `rem = 0` with `p < c-end`. -/
theorem mp4_container_step_and_scan_guards_universal
    (buf mt : List Int) (p c_end avail depth flags max_boxes max_depth seen_tbl seen_mdia : Int)
    (seen_tkhd seen_mdia_b seen_mvhd : Bool) :
    (mp4_checked_parse_box_hdr_typed buf p c_end false 0 flags < 0 ->
      let h := mp4_checked_parse_box_hdr_typed buf p c_end false 0 flags
      mp4_checked_step_leaf_box_typed buf p c_end depth flags max_boxes max_depth mt =
        mp4_checked_meta_fail_typed mt h /\
      mp4_checked_step_stbl_box_typed buf p c_end avail depth flags max_boxes max_depth seen_tbl mt =
        mp4_checked_meta_fail_typed mt h /\
      mp4_checked_step_minf_box_typed buf p c_end avail depth flags max_boxes max_depth mt =
        mp4_checked_meta_fail_typed mt h /\
      mp4_checked_step_mdia_box_typed buf p c_end avail depth flags max_boxes max_depth seen_mdia mt =
        mp4_checked_meta_fail_typed mt h /\
      mp4_checked_step_trak_box_typed buf p c_end avail depth flags max_boxes max_depth seen_tkhd seen_mdia_b mt =
        mp4_checked_meta_fail_typed mt h /\
      mp4_checked_step_moov_box_typed buf p c_end avail depth flags max_boxes max_depth seen_mvhd mt =
        mp4_checked_meta_fail_typed mt h /\
      mp4_checked_step_moof_box_typed buf p c_end depth flags max_boxes max_depth mt =
        mp4_checked_meta_fail_typed mt h) /\
    (mp4_checked_stbl_box_bit_typed 1937007471 = 1 /\ mp4_checked_stbl_box_bit_typed 1668232756 = 1 /\
     mp4_checked_stbl_box_bit_typed 1937011578 = 2 /\ mp4_checked_stbl_box_bit_typed 1937013298 = 2 /\
     mp4_checked_stbl_box_bit_typed 1937011555 = 4 /\ mp4_checked_stbl_box_bit_typed 1937011827 = 8 /\
     mp4_checked_stbl_box_bit_typed 1668576371 = 16 /\
     mp4_checked_mdia_box_bit_typed 1835296868 = 1 /\ mp4_checked_mdia_box_bit_typed 1751411826 = 2) /\
    (0 <= mp4_checked_parse_box_hdr_typed buf p c_end false 0 flags ->
      let bit := mp4_checked_stbl_box_bit_typed (mp4_checked_get_be32_typed buf (p + 4))
      let m1 := mp4_checked_bump_box_meta_typed mt depth max_boxes max_depth
                  (mp4_checked_box_hdr_flags_typed buf p) 0
      0 <= mp4_checked_get_i64_typed m1 0 -> 0 < bit ->
      mp4_checked_flag_set_p_typed seen_tbl bit = true ->
      mp4_checked_step_stbl_box_typed buf p c_end avail depth flags max_boxes max_depth seen_tbl mt =
        mp4_checked_meta_fail_typed m1 (-9)) /\
    (0 <= mp4_checked_parse_box_hdr_typed buf p c_end false 0 flags ->
      let bit := mp4_checked_mdia_box_bit_typed (mp4_checked_get_be32_typed buf (p + 4))
      let m1 := mp4_checked_bump_box_meta_typed mt depth max_boxes max_depth
                  (mp4_checked_box_hdr_flags_typed buf p) 0
      0 <= mp4_checked_get_i64_typed m1 0 -> 0 < bit ->
      mp4_checked_flag_set_p_typed seen_mdia bit = true ->
      mp4_checked_step_mdia_box_typed buf p c_end avail depth flags max_boxes max_depth seen_mdia mt =
        mp4_checked_meta_fail_typed m1 (-9)) /\
    (0 <= mp4_checked_parse_box_hdr_typed buf p c_end false 0 flags ->
      mp4_checked_get_be32_typed buf (p + 4) = 1953196132 ->
      let m1 := mp4_checked_bump_box_meta_typed mt depth max_boxes max_depth
                  (mp4_checked_box_hdr_flags_typed buf p) 0
      0 <= mp4_checked_get_i64_typed m1 0 ->
      mp4_checked_step_trak_box_typed buf p c_end avail depth flags max_boxes max_depth true seen_mdia_b mt =
        mp4_checked_meta_fail_typed m1 (-9)) /\
    (0 <= mp4_checked_parse_box_hdr_typed buf p c_end false 0 flags ->
      mp4_checked_get_be32_typed buf (p + 4) = 1835297121 ->
      let m1 := mp4_checked_bump_box_meta_typed mt depth max_boxes max_depth
                  (mp4_checked_box_hdr_flags_typed buf p) 0
      0 <= mp4_checked_get_i64_typed m1 0 ->
      mp4_checked_step_trak_box_typed buf p c_end avail depth flags max_boxes max_depth seen_tkhd true mt =
        mp4_checked_meta_fail_typed m1 (-9)) /\
    (0 <= mp4_checked_parse_box_hdr_typed buf p c_end false 0 flags ->
      mp4_checked_get_be32_typed buf (p + 4) = 1836476516 ->
      let m1 := mp4_checked_bump_box_meta_typed mt depth max_boxes max_depth
                  (aFxOrInt (mp4_checked_box_hdr_flags_typed buf p) (aFxOrInt 4 0)) 0
      0 <= mp4_checked_get_i64_typed m1 0 ->
      mp4_checked_step_moov_box_typed buf p c_end avail depth flags max_boxes max_depth true mt =
        mp4_checked_meta_fail_typed m1 (-9)) /\
    (c_end <= p ->
      mp4_checked_scan_moov_loop_typed buf p c_end avail depth flags max_boxes max_depth false mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-6) /\
      mp4_checked_scan_moov_loop_typed buf p c_end avail depth flags max_boxes max_depth true mt 0 (by omega) = mt /\
      ((seen_tkhd = false \/ seen_mdia_b = false) ->
        mp4_checked_scan_trak_loop_typed buf p c_end avail depth flags max_boxes max_depth seen_tkhd seen_mdia_b mt 0 (by omega) =
          mp4_checked_meta_fail_typed mt (-6)) /\
      mp4_checked_scan_trak_loop_typed buf p c_end avail depth flags max_boxes max_depth true true mt 0 (by omega) = mt) /\
    (forall (rem : Int) (hrem : 0 < rem), p < c_end ->
      (let m1 := mp4_checked_step_moov_box_typed buf p c_end avail depth flags max_boxes max_depth seen_mvhd mt
       0 <= mp4_checked_get_i64_typed m1 0 ->
       mp4_checked_scan_moov_loop_typed buf p c_end avail depth flags max_boxes max_depth seen_mvhd mt rem (by omega) =
         mp4_checked_scan_moov_loop_typed buf (p + mp4_checked_box_size_checked_typed buf p c_end) c_end avail depth flags
           max_boxes max_depth (seen_mvhd || decide (mp4_checked_get_be32_typed buf (p + 4) = 1836476516))
           m1 (rem - 1) (by omega)) /\
      (let m1 := mp4_checked_step_trak_box_typed buf p c_end avail depth flags max_boxes max_depth seen_tkhd seen_mdia_b mt
       0 <= mp4_checked_get_i64_typed m1 0 ->
       mp4_checked_scan_trak_loop_typed buf p c_end avail depth flags max_boxes max_depth seen_tkhd seen_mdia_b mt rem (by omega) =
         mp4_checked_scan_trak_loop_typed buf (p + mp4_checked_box_size_checked_typed buf p c_end) c_end avail depth flags
           max_boxes max_depth
           (seen_tkhd || decide (mp4_checked_get_be32_typed buf (p + 4) = 1953196132))
           (seen_mdia_b || decide (mp4_checked_get_be32_typed buf (p + 4) = 1835297121))
           m1 (rem - 1) (by omega))) /\
    (p < c_end ->
      mp4_checked_scan_leaf_ctr_loop_typed buf p c_end depth flags max_boxes max_depth mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-9) /\
      mp4_checked_scan_stbl_loop_typed buf p c_end avail depth flags max_boxes max_depth seen_tbl mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-9) /\
      mp4_checked_scan_minf_loop_typed buf p c_end avail depth flags max_boxes max_depth mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-9) /\
      mp4_checked_scan_mdia_loop_typed buf p c_end avail depth flags max_boxes max_depth seen_mdia mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-9) /\
      mp4_checked_scan_trak_loop_typed buf p c_end avail depth flags max_boxes max_depth seen_tkhd seen_mdia_b mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-9) /\
      mp4_checked_scan_moov_loop_typed buf p c_end avail depth flags max_boxes max_depth seen_mvhd mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-9) /\
      mp4_checked_scan_moof_loop_typed buf p c_end depth flags max_boxes max_depth mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-9)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  . intro hh; and_intros
    . unfold mp4_checked_step_leaf_box_typed; dsimp only; rw [dite_eq_left hh]
    . unfold mp4_checked_step_stbl_box_typed; dsimp only; rw [dite_eq_left hh]
    . unfold mp4_checked_step_minf_box_typed; dsimp only; rw [dite_eq_left hh]
    . unfold mp4_checked_step_mdia_box_typed; dsimp only; rw [dite_eq_left hh]
    . unfold mp4_checked_step_trak_box_typed; dsimp only; rw [dite_eq_left hh]
    . unfold mp4_checked_step_moov_box_typed; dsimp only; rw [dite_eq_left hh]
    . unfold mp4_checked_step_moof_box_typed; dsimp only; rw [dite_eq_left hh]
  . exact And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide))))))))
  . intro hh bit m1 hm1 hpos hdup; dsimp only [bit, m1] at hm1 hpos hdup ⊢
    unfold mp4_checked_step_stbl_box_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by simp only [hpos, hdup, reduceDIte])]
  . intro hh bit m1 hm1 hpos hdup; dsimp only [bit, m1] at hm1 hpos hdup ⊢
    unfold mp4_checked_step_mdia_box_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by simp only [hpos, hdup, reduceDIte])]
  . intro hh hty m1 hm1; dsimp only [m1] at hm1 ⊢; unfold mp4_checked_step_trak_box_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hty, dite_eq_left rfl]
  . intro hh hty m1 hm1; dsimp only [m1] at hm1 ⊢; unfold mp4_checked_step_trak_box_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left hty, dite_eq_left rfl]
  . intro hh hty m1 hm1; dsimp only [m1] at hm1 ⊢; unfold mp4_checked_step_moov_box_typed; dsimp only
    rw [dite_eq_right (by omega)]
    have hne : decide ((1836476516 : Int) = 1953653099) = false := by decide
    simp only [hty, hne, decide_true, Bool.false_eq_true, reduceDIte]
    rw [dite_eq_right (by omega)]
  . intro hge; and_intros
    . rw [mp4_checked_scan_moov_loop_typed.eq_def, dite_eq_left hge, dite_eq_right (by decide)]
    . rw [mp4_checked_scan_moov_loop_typed.eq_def, dite_eq_left hge, dite_eq_left rfl]
    . intro hmiss; rw [mp4_checked_scan_trak_loop_typed.eq_def, dite_eq_left hge, dite_eq_right]
      grind
    . rw [mp4_checked_scan_trak_loop_typed.eq_def, dite_eq_left hge, dite_eq_left (by decide)]
  . intro rem hrem hlt; constructor
    . intro m1 hm1; dsimp only [m1] at hm1 ⊢
      rw [mp4_checked_scan_moov_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_right (by omega)]
      dsimp only; rw [dite_eq_right (by omega)]
      cases seen_mvhd <;> rfl
    . intro m1 hm1; dsimp only [m1] at hm1 ⊢
      rw [mp4_checked_scan_trak_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_right (by omega)]
      dsimp only; rw [dite_eq_right (by omega)]
  . intro hlt; and_intros
    . rw [mp4_checked_scan_leaf_ctr_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_left (by omega)]
    . rw [mp4_checked_scan_stbl_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_left (by omega)]
    . rw [mp4_checked_scan_minf_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_left (by omega)]
    . rw [mp4_checked_scan_mdia_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_left (by omega)]
    . rw [mp4_checked_scan_trak_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_left (by omega)]
    . rw [mp4_checked_scan_moov_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_left (by omega)]
    . rw [mp4_checked_scan_moof_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_left (by omega)]
#print axioms mp4_container_step_and_scan_guards_universal

/-- Universal Theorem 16: `handle-top-box` enforces `REQUIRE-FTYP-FIRST` (`-4`), single `moov`
    (`-6`), non-empty `moov` (`-6`), and `REQUIRE-FASTSTART` (`mdat` before `moov` -> `-6`);
    `scan-top-loop` enforces EOF `REQUIRE-FTYP-FIRST`/`REQUIRE-ISOM-BRAND` (`-4`), `REQUIRE-MOOV`
    (`-6`), writes `meta[0] = end` on success, and rejects `rem = 0` with `p < end` as `-11`. -/
theorem mp4_handle_top_box_and_scan_top_loop_universal
    (buf mt : List Int) (p end_ avail flags max_boxes max_depth top_idx : Int) :
    (mp4_checked_parse_box_hdr_typed buf p end_ true top_idx flags < 0 ->
      mp4_checked_handle_top_box_typed buf p end_ avail flags max_boxes max_depth top_idx mt =
        mp4_checked_meta_fail_typed mt (mp4_checked_parse_box_hdr_typed buf p end_ true top_idx flags)) /\
    (0 <= mp4_checked_parse_box_hdr_typed buf p end_ true 0 flags ->
      mp4_checked_flag_set_p_typed flags 1 = true ->
      mp4_checked_get_be32_typed buf (p + 4) ≠ 1718909296 ->
      mp4_checked_handle_top_box_typed buf p end_ avail flags max_boxes max_depth 0 mt =
        mp4_checked_meta_fail_typed mt (-4)) /\
    (0 <= mp4_checked_parse_box_hdr_typed buf p end_ true top_idx flags ->
      (top_idx ≠ 0 \/ mp4_checked_flag_set_p_typed flags 1 = false) ->
      mp4_checked_get_be32_typed buf (p + 4) = 1836019574 ->
      0 < mp4_checked_get_i64_typed mt 3 ->
      mp4_checked_handle_top_box_typed buf p end_ avail flags max_boxes max_depth top_idx mt =
        mp4_checked_meta_fail_typed mt (-6)) /\
    (0 <= mp4_checked_parse_box_hdr_typed buf p end_ true top_idx flags ->
      (top_idx ≠ 0 \/ mp4_checked_flag_set_p_typed flags 1 = false) ->
      mp4_checked_get_be32_typed buf (p + 4) = 1835295092 ->
      mp4_checked_flag_set_p_typed flags 16 = true ->
      mp4_checked_get_i64_typed mt 3 = 0 ->
      mp4_checked_handle_top_box_typed buf p end_ avail flags max_boxes max_depth top_idx mt =
        mp4_checked_meta_fail_typed mt (-6)) /\
    (end_ <= p ->
      ((mp4_checked_flag_set_p_typed flags 1 = true \/ mp4_checked_flag_set_p_typed flags 32 = true) ->
        Int.fmod (mp4_checked_get_i64_typed mt 9) 2 = 0 ->
        mp4_checked_scan_top_loop_typed buf p end_ avail flags max_boxes max_depth top_idx mt 0 (by omega) =
          mp4_checked_meta_fail_typed mt (-4)) /\
      (((mp4_checked_flag_set_p_typed flags 1 = false /\ mp4_checked_flag_set_p_typed flags 32 = false) \/
        Int.fmod (mp4_checked_get_i64_typed mt 9) 2 ≠ 0) ->
        mp4_checked_flag_set_p_typed flags 2 = true ->
        mp4_checked_get_i64_typed mt 3 ≠ 1 ->
        mp4_checked_scan_top_loop_typed buf p end_ avail flags max_boxes max_depth top_idx mt 0 (by omega) =
          mp4_checked_meta_fail_typed mt (-6)) /\
      (((mp4_checked_flag_set_p_typed flags 1 = false /\ mp4_checked_flag_set_p_typed flags 32 = false) \/
        Int.fmod (mp4_checked_get_i64_typed mt 9) 2 ≠ 0) ->
        (mp4_checked_flag_set_p_typed flags 2 = false \/ mp4_checked_get_i64_typed mt 3 = 1) ->
        mp4_checked_scan_top_loop_typed buf p end_ avail flags max_boxes max_depth top_idx mt 0 (by omega) =
          mp4_checked_put_i64_typed mt 0 end_)) /\
    (p < end_ ->
      mp4_checked_scan_top_loop_typed buf p end_ avail flags max_boxes max_depth top_idx mt 0 (by omega) =
        mp4_checked_meta_fail_typed mt (-11)) := by
  and_intros
  . intro hh; unfold mp4_checked_handle_top_box_typed; dsimp only; rw [dite_eq_left hh]
  . intro hh hf1 hne; unfold mp4_checked_handle_top_box_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by simp only [hf1, hne, decide_true, decide_false, reduceDIte]; rfl)]
  . intro hh hok hmoov hdup; unfold mp4_checked_handle_top_box_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right, dite_eq_right (by omega), dite_eq_left hmoov, dite_eq_left hdup]
    rcases hok with h1 | h2
    . simp only [h1, reduceDIte]; decide
    . split
      . simp only [h2, Bool.false_eq_true, reduceDIte]; decide
      . decide
  . intro hh hok hmdat hf16 hno; unfold mp4_checked_handle_top_box_typed; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right, dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left hmdat, dite_eq_left (by simp only [hf16, hno, decide_true, reduceDIte])]
    rcases hok with h1 | h2
    . simp only [h1, reduceDIte]; decide
    . split
      . simp only [h2, Bool.false_eq_true, reduceDIte]; decide
      . decide
  . intro hge; refine And.intro ?_ (And.intro ?_ ?_)
    . intro hf hmod; rw [mp4_checked_scan_top_loop_typed.eq_def, dite_eq_left hge, dite_eq_left]
      grind
    . intro hok1 hf2 hne; rw [mp4_checked_scan_top_loop_typed.eq_def, dite_eq_left hge, dite_eq_right, dite_eq_left]
      . simp only [hf2, hne, decide_false, reduceDIte]; rfl
      . grind
    . intro hok1 hok2; rw [mp4_checked_scan_top_loop_typed.eq_def, dite_eq_left hge, dite_eq_right, dite_eq_right]
      . rcases hok2 with h1 | h2
        . simp only [h1, Bool.false_eq_true, reduceDIte]; decide
        . split <;> (try simp only [h2, decide_true]) <;> decide
      . grind
  . intro hlt; rw [mp4_checked_scan_top_loop_typed.eq_def, dite_eq_right (by omega), dite_eq_left (by omega)]
#print axioms mp4_handle_top_box_and_scan_top_loop_universal

/-- Universal Theorem 17: encoder sizing (`mp4-encode-min-size`, `mp4-encode-min-check`) and
    no-op / empty-output guards on `mp4-encode-min-into` and `mp4-encode-min` (`-12` on bad args). -/
theorem mp4_encode_min_size_check_and_guards_universal
    (src dst : List Int) (sp mdat_len dst_len wp : Int) :
    (mp4_checked_mp4_encode_min_size_typed mdat_len =
      if 0 <= mdat_len /\ mdat_len <= 4294967287 then 152 + mdat_len else -12) /\
    (mp4_checked_mp4_encode_min_check_typed mdat_len dst_len wp =
      if 0 <= mdat_len /\ mdat_len <= 4294967287 /\ 0 <= dst_len /\
         0 <= wp /\ wp <= dst_len /\ 152 + mdat_len <= dst_len - wp
      then 152 + mdat_len else -12) /\
    ((mp4_checked_check_span_typed (aU8VecLenTyped src) sp mdat_len = false \/
      mp4_checked_mp4_encode_min_check_typed mdat_len (aU8VecLenTyped dst) wp < 0) ->
      mp4_checked_mp4_encode_min_into_typed src sp mdat_len dst wp = dst) /\
    ((mdat_len < 0 \/ 152 + mdat_len > 268435456 \/
      mp4_checked_check_span_typed (aU8VecLenTyped src) sp mdat_len = false) ->
      mp4_checked_mp4_encode_min_typed src sp mdat_len = []) := by
  and_intros
  . unfold mp4_checked_mp4_encode_min_size_typed; grind
  . unfold mp4_checked_mp4_encode_min_check_typed; grind
  . intro hbad; unfold mp4_checked_mp4_encode_min_into_typed
    rw [dite_eq_left]
    rcases hbad with h1 | h2
    . simp only [h1]; rfl
    . split
      . rfl
      . simp only [decide_eq_true_eq]; exact h2
  . intro hbad; unfold mp4_checked_mp4_encode_min_typed mp4_checked_mp4_encode_min_size_typed; dsimp only
    rw [dite_eq_right]
    . rfl
    . grind
#print axioms mp4_encode_min_size_check_and_guards_universal

private theorem zero_range_loop_preserves (rem : Nat) :
    forall (dst : List Int) (wp i n : Int), 0 <= i ->
      aU8VecLenTyped (mp4_checked_zero_range_loop_typed dst wp i n (rem : Int) (by omega)) =
        aU8VecLenTyped dst /\
      (forall j : Int, 0 <= j -> (j < wp + i \/ wp + n <= j) ->
        aU8VecRefTyped (mp4_checked_zero_range_loop_typed dst wp i n (rem : Int) (by omega)) j =
          aU8VecRefTyped dst j) := by
  induction rem with
  | zero =>
    intro dst wp i n hi
    rw [mp4_checked_zero_range_loop_typed.eq_def]
    split
    . exact And.intro rfl (fun _ _ _ => rfl)
    . rw [dite_eq_left (show ((0 : Nat) : Int) <= 0 by omega)]
      exact And.intro rfl (fun _ _ _ => rfl)
  | succ k ih =>
    intro dst wp i n hi
    rw [mp4_checked_zero_range_loop_typed.eq_def]
    by_cases hge : i >= n
    . rw [dite_eq_left hge]; exact And.intro rfl (fun _ _ _ => rfl)
    . rw [dite_eq_right hge, dite_eq_right (show Not (((Nat.succ k : Nat) : Int) <= 0) by omega)]
      have hsub : ((Nat.succ k : Nat) : Int) - 1 = (k : Int) := by omega
      have hcall : mp4_checked_zero_range_loop_typed (mp4_checked_put_u8_typed dst (wp + i) 0)
          wp (i + 1) n (((Nat.succ k : Nat) : Int) - 1) (by omega) =
          mp4_checked_zero_range_loop_typed (mp4_checked_put_u8_typed dst (wp + i) 0)
          wp (i + 1) n (k : Int) (by omega) := by
        simp only [hsub]
      rw [hcall]
      have hstep := ih (mp4_checked_put_u8_typed dst (wp + i) 0) wp (i + 1) n (by omega)
      refine And.intro (by rw [hstep.1, put_u8_len]) ?_
      intro j hj0 hout
      rw [hstep.2 j hj0 (by omega), put_u8_ref_ne dst (wp + i) j 0 hj0 (by omega)]

private theorem copy_u8_loop_preserves (rem : Nat) :
    forall (dst src : List Int) (dp sp i n : Int), 0 <= i ->
      aU8VecLenTyped (mp4_checked_copy_u8_loop_typed dst dp src sp i n (rem : Int) (by omega)) =
        aU8VecLenTyped dst /\
      (forall j : Int, 0 <= j -> (j < dp + i \/ dp + n <= j) ->
        aU8VecRefTyped (mp4_checked_copy_u8_loop_typed dst dp src sp i n (rem : Int) (by omega)) j =
          aU8VecRefTyped dst j) /\
      (0 <= dp -> dp + n <= aU8VecLenTyped dst ->
        forall k : Int, i <= k -> k < n -> k < i + (rem : Int) ->
          aU8VecRefTyped (mp4_checked_copy_u8_loop_typed dst dp src sp i n (rem : Int) (by omega)) (dp + k) =
            mp4_checked_get_u8_typed src (sp + k)) := by
  induction rem with
  | zero =>
    intro dst src dp sp i n hi
    rw [mp4_checked_copy_u8_loop_typed.eq_def]
    split
    . exact And.intro rfl (And.intro (fun _ _ _ => rfl) (fun _ _ k _ _ hk => by omega))
    . rw [dite_eq_left (show ((0 : Nat) : Int) <= 0 by omega)]
      exact And.intro rfl (And.intro (fun _ _ _ => rfl) (fun _ _ k _ _ hk => by omega))
  | succ k ih =>
    intro dst src dp sp i n hi
    rw [mp4_checked_copy_u8_loop_typed.eq_def]
    by_cases hge : i >= n
    . rw [dite_eq_left hge]
      exact And.intro rfl (And.intro (fun _ _ _ => rfl) (fun _ _ m hm1 hm2 _ => by omega))
    . rw [dite_eq_right hge, dite_eq_right (show Not (((Nat.succ k : Nat) : Int) <= 0) by omega)]
      have hsub : ((Nat.succ k : Nat) : Int) - 1 = (k : Int) := by omega
      have hcall : mp4_checked_copy_u8_loop_typed
          (mp4_checked_put_u8_typed dst (dp + i) (mp4_checked_get_u8_typed src (sp + i)))
          dp src sp (i + 1) n (((Nat.succ k : Nat) : Int) - 1) (by omega) =
          mp4_checked_copy_u8_loop_typed
          (mp4_checked_put_u8_typed dst (dp + i) (mp4_checked_get_u8_typed src (sp + i)))
          dp src sp (i + 1) n (k : Int) (by omega) := by
        simp only [hsub]
      rw [hcall]
      have hstep := ih (mp4_checked_put_u8_typed dst (dp + i) (mp4_checked_get_u8_typed src (sp + i)))
        src dp sp (i + 1) n (by omega)
      refine And.intro (by rw [hstep.1, put_u8_len]) (And.intro ?_ ?_)
      . intro j hj0 hout
        rw [hstep.2.1 j hj0 (by omega), put_u8_ref_ne dst (dp + i) j _ hj0 (by omega)]
      . intro hdp0 hdpn m hm1 hm2 hm3
        by_cases hmi : m = i
        . subst hmi
          have hb := get_u8_bounds src (sp + m)
          rw [hstep.2.1 (dp + m) (by omega) (by omega),
              put_u8_ref_same dst (dp + m) _ (by omega) (by omega) hb.1 hb.2]
        . exact hstep.2.2 hdp0 (by rw [put_u8_len]; exact hdpn) m (by omega) hm2 (by omega)

/-- Universal Theorem 18: `zero-range-loop` and `copy-u8-loop` preserve destination length,
    leave every byte outside `[wp + i .. wp + n)` untouched, and `copy-u8-loop` copies exact
    source bytes `src[sp + k]` into `dst[dp + k]` for every `i <= k < min(n, i + rem)`. -/
theorem mp4_zero_range_and_copy_u8_preservation_universal
    (dst src : List Int) (wp dp sp i n : Int) (rem : Nat) (hi : 0 <= i) :
    aU8VecLenTyped (mp4_checked_zero_range_loop_typed dst wp i n (rem : Int) (by omega)) =
      aU8VecLenTyped dst /\
    (forall j : Int, 0 <= j -> (j < wp + i \/ wp + n <= j) ->
      aU8VecRefTyped (mp4_checked_zero_range_loop_typed dst wp i n (rem : Int) (by omega)) j =
        aU8VecRefTyped dst j) /\
    aU8VecLenTyped (mp4_checked_copy_u8_loop_typed dst dp src sp i n (rem : Int) (by omega)) =
      aU8VecLenTyped dst /\
    (forall j : Int, 0 <= j -> (j < dp + i \/ dp + n <= j) ->
      aU8VecRefTyped (mp4_checked_copy_u8_loop_typed dst dp src sp i n (rem : Int) (by omega)) j =
        aU8VecRefTyped dst j) /\
    (0 <= dp -> dp + n <= aU8VecLenTyped dst ->
      forall k : Int, i <= k -> k < n -> k < i + (rem : Int) ->
        aU8VecRefTyped (mp4_checked_copy_u8_loop_typed dst dp src sp i n (rem : Int) (by omega)) (dp + k) =
          mp4_checked_get_u8_typed src (sp + k)) :=
  And.intro (zero_range_loop_preserves rem dst wp i n hi).1
    (And.intro (zero_range_loop_preserves rem dst wp i n hi).2
      (copy_u8_loop_preserves rem dst src dp sp i n hi))
#print axioms mp4_zero_range_and_copy_u8_preservation_universal

/-- Universal Theorem 19: `mp4-encode-min-into` preserves `dst` length, leaves EVERY byte
    outside `[wp .. wp + 152 + mdat_len)` untouched (universal `0xAA` canary preservation),
    copies EVERY payload byte identically (`out[wp + 152 + i] = src[sp + i]` for all `0 <= i < mdat_len`),
    and writes `next_track_ID == 1` (`!= 0`) at `wp + 140`. -/
theorem mp4_encode_min_into_canary_preservation_universal
    (src dst : List Int) (sp mdat_len wp : Int) :
    aU8VecLenTyped (mp4_checked_mp4_encode_min_into_typed src sp mdat_len dst wp) =
      aU8VecLenTyped dst /\
    (forall j : Int, 0 <= j -> (j < wp \/ wp + 152 + mdat_len <= j) ->
      aU8VecRefTyped (mp4_checked_mp4_encode_min_into_typed src sp mdat_len dst wp) j =
        aU8VecRefTyped dst j) /\
    (mp4_checked_check_span_typed (aU8VecLenTyped src) sp mdat_len = true ->
      0 <= mp4_checked_mp4_encode_min_check_typed mdat_len (aU8VecLenTyped dst) wp ->
      (forall i : Int, 0 <= i -> i < mdat_len ->
        aU8VecRefTyped (mp4_checked_mp4_encode_min_into_typed src sp mdat_len dst wp) (wp + 152 + i) =
          mp4_checked_get_u8_typed src (sp + i)) /\
      mp4_checked_get_be32_typed (mp4_checked_mp4_encode_min_into_typed src sp mdat_len dst wp) (wp + 140) = 1) := by
  have hcopy_eq : forall (d : List Int) (q : Int) (hq : q >= 0),
      mp4_checked_copy_u8_loop_typed d (wp + 152) src sp 0 q q hq =
      mp4_checked_copy_u8_loop_typed d (wp + 152) src sp 0 q (q.toNat : Int) (by omega) := by
    intro d q hq; cases q with | ofNat m => rfl | negSucc m => omega
  have hftyp_len : forall d, aU8VecLenTyped (mp4_checked_write_min_ftyp_typed d wp) = aU8VecLenTyped d := by
    intro d; unfold mp4_checked_write_min_ftyp_typed; dsimp only; simp only [put_be32_len]
  have hmoov_len : forall d, aU8VecLenTyped (mp4_checked_write_min_moov_typed d wp) = aU8VecLenTyped d := by
    intro d; unfold mp4_checked_write_min_moov_typed; dsimp only; simp only [put_be32_len, put_u8_len]
  have hftyp_out : forall (d : List Int) (j : Int), 0 <= j -> (j < wp \/ wp + 152 <= j) ->
      aU8VecRefTyped (mp4_checked_write_min_ftyp_typed d wp) j = aU8VecRefTyped d j := by
    intro d j hj hout; unfold mp4_checked_write_min_ftyp_typed; dsimp only
    repeat rw [put_be32_ref_outside _ _ j _ hj (by omega)]
  have hmoov_out : forall (d : List Int) (j : Int), 0 <= j -> (j < wp \/ wp + 152 <= j) ->
      aU8VecRefTyped (mp4_checked_write_min_moov_typed d wp) j = aU8VecRefTyped d j := by
    intro d j hj hout; unfold mp4_checked_write_min_moov_typed; dsimp only
    rw [put_be32_ref_outside _ _ j _ hj (by omega), put_be32_ref_outside _ _ j _ hj (by omega),
        put_be32_ref_outside _ _ j _ hj (by omega), put_be32_ref_outside _ _ j _ hj (by omega),
        put_u8_ref_ne _ _ j _ hj (by omega), put_be32_ref_outside _ _ j _ hj (by omega),
        put_be32_ref_outside _ _ j _ hj (by omega), put_be32_ref_outside _ _ j _ hj (by omega),
        put_be32_ref_outside _ _ j _ hj (by omega), put_be32_ref_outside _ _ j _ hj (by omega),
        put_be32_ref_outside _ _ j _ hj (by omega)]
  unfold mp4_checked_mp4_encode_min_into_typed
  split
  . rename_i hbad
    refine And.intro rfl (And.intro (fun _ _ _ => rfl) ?_)
    intro hsp hchk; grind
  . rename_i hbad; dsimp only
    have hsp : mp4_checked_check_span_typed (aU8VecLenTyped src) sp mdat_len = true := by
      cases h : mp4_checked_check_span_typed (aU8VecLenTyped src) sp mdat_len
      . rw [h] at hbad; exfalso; exact hbad (by rfl)
      . rfl
    have hml : 0 <= mdat_len := by
      unfold mp4_checked_check_span_typed at hsp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp; omega
    split
    . refine And.intro rfl (And.intro (fun _ _ _ => rfl) (fun _ hchk => by grind))
    . rw [hcopy_eq _ mdat_len hml]
      have hc := copy_u8_loop_preserves mdat_len.toNat
        (mp4_checked_put_be32_typed (mp4_checked_put_be32_typed
          (mp4_checked_write_min_moov_typed (mp4_checked_write_min_ftyp_typed
            (mp4_checked_zero_range_loop_typed dst wp 0 152 152 (by omega)) wp) wp)
          (wp + 144) (8 + mdat_len)) (wp + 148) 1835295092)
        src (wp + 152) sp 0 mdat_len (by omega)
      have hz := zero_range_loop_preserves 152 dst wp 0 152 (by omega)
      have hz1 : aU8VecLenTyped (mp4_checked_zero_range_loop_typed dst wp 0 152 152 (by omega)) =
          aU8VecLenTyped dst := hz.1
      have hd3_len : aU8VecLenTyped (mp4_checked_put_be32_typed (mp4_checked_put_be32_typed
          (mp4_checked_write_min_moov_typed (mp4_checked_write_min_ftyp_typed
            (mp4_checked_zero_range_loop_typed dst wp 0 152 152 (by omega)) wp) wp)
          (wp + 144) (8 + mdat_len)) (wp + 148) 1835295092) = aU8VecLenTyped dst := by
        rw [put_be32_len, put_be32_len, hmoov_len, hftyp_len, hz1]
      refine And.intro (by rw [hc.1, hd3_len]) (And.intro ?_ ?_)
      . intro j hj hout
        rw [hc.2.1 j hj (by omega), put_be32_ref_outside _ _ j _ hj (by omega),
            put_be32_ref_outside _ _ j _ hj (by omega), hmoov_out _ j hj (by omega),
            hftyp_out _ j hj (by omega)]
        exact hz.2 j hj (by omega)
      . intro _ hchk
        have hbounds : 0 <= wp /\ wp + 152 + mdat_len <= aU8VecLenTyped dst := by
          unfold mp4_checked_mp4_encode_min_check_typed at hchk; grind
        refine And.intro ?_ ?_
        . intro i hi0 hi1
          exact hc.2.2 (by omega) (by rw [hd3_len]; omega) i hi0 hi1 (by omega)
        . have hout140 : forall d : Int, 0 <= d -> d < 4 ->
              mp4_checked_get_u8_typed (mp4_checked_copy_u8_loop_typed
                (mp4_checked_put_be32_typed (mp4_checked_put_be32_typed
                  (mp4_checked_write_min_moov_typed (mp4_checked_write_min_ftyp_typed
                    (mp4_checked_zero_range_loop_typed dst wp 0 152 152 (by omega)) wp) wp)
                  (wp + 144) (8 + mdat_len)) (wp + 148) 1835295092)
                (wp + 152) src sp 0 mdat_len (mdat_len.toNat : Int) (by omega)) (wp + 140 + d) =
              mp4_checked_get_u8_typed (mp4_checked_write_min_moov_typed (mp4_checked_write_min_ftyp_typed
                (mp4_checked_zero_range_loop_typed dst wp 0 152 152 (by omega)) wp) wp) (wp + 140 + d) := by
            intro d hd0 hd4
            unfold mp4_checked_get_u8_typed
            rw [hc.1, hd3_len, hmoov_len, hftyp_len, hz1]
            have hin : ((decide (wp + 140 + d >= 0)) && (decide (wp + 140 + d < aU8VecLenTyped dst))) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            rw [dite_eq_left hin, dite_eq_left hin,
                hc.2.1 (wp + 140 + d) (by omega) (by omega),
                put_be32_ref_outside _ _ (wp + 140 + d) _ (by omega) (by omega),
                put_be32_ref_outside _ _ (wp + 140 + d) _ (by omega) (by omega)]
          have hntid : mp4_checked_get_be32_typed (mp4_checked_copy_u8_loop_typed
                (mp4_checked_put_be32_typed (mp4_checked_put_be32_typed
                  (mp4_checked_write_min_moov_typed (mp4_checked_write_min_ftyp_typed
                    (mp4_checked_zero_range_loop_typed dst wp 0 152 152 (by omega)) wp) wp)
                  (wp + 144) (8 + mdat_len)) (wp + 148) 1835295092)
                (wp + 152) src sp 0 mdat_len (mdat_len.toNat : Int) (by omega)) (wp + 140) =
              mp4_checked_get_be32_typed (mp4_checked_write_min_moov_typed (mp4_checked_write_min_ftyp_typed
                (mp4_checked_zero_range_loop_typed dst wp 0 152 152 (by omega)) wp) wp) (wp + 140) := by
            unfold mp4_checked_get_be32_typed
            have h0 := hout140 0 (by omega) (by omega)
            have h1 := hout140 1 (by omega) (by omega)
            have h2 := hout140 2 (by omega) (by omega)
            have h3 := hout140 3 (by omega) (by omega)
            rw [show wp + 140 + 0 = wp + 140 by omega] at h0
            rw [h0, h1, h2, h3]
          rw [hntid]
          unfold mp4_checked_write_min_moov_typed; dsimp only
          rw [get_be32_put_be32_one _ (wp + 140) (by omega)
                (by simp only [put_be32_len, put_u8_len, hftyp_len, hz1]; omega)]
#print axioms mp4_encode_min_into_canary_preservation_universal

/-! ## Section 3: Concrete End-to-End Witness Theorems (Theorems 20..24) -/

-- Witness 1: Canonical `mp4-encode-min-into` round-trip (`mdat = "hi"`, `wp = 2`, `0xAA` canary dst).
private theorem witness_mp4_encode_rt_inputs_exists :
    exists p : Prod (List Int) (List Int),
      p = ([104, 105], List.replicate 158 170) := Exists.intro _ rfl

private noncomputable def witness_mp4_encode_rt_inputs : Prod (List Int) (List Int) :=
  Classical.choose witness_mp4_encode_rt_inputs_exists

/-- Concrete Witness Theorem 20: canonical `mp4-encode-min-into` (`mdat = "hi"`, `wp = 2` inside a
    `0xAA`-filled 158-byte buffer) round-trips through `mp4-validate-into` under ALL flags (`63`),
    yields exact 10 metadata slots (`rc = 156`, `major_brand = "isom"`), copies payload bytes
    `[104, 105]`, writes `next_track_ID = 1`, and preserves `0xAA` canaries outside `[2..156)`. -/
theorem witness_mp4_encode_min_roundtrip_and_canary :
    let (src, dst) := witness_mp4_encode_rt_inputs
    let sz := mp4_checked_mp4_encode_min_size_typed 2
    let enc := mp4_checked_mp4_encode_min_into_typed src 0 2 dst 2
    let mt := mp4_checked_mp4_validate_into_typed enc 2 sz 63 16 4 mp4_checked_mp4_meta_new_typed
    sz = 154 /\
    mp4_checked_mp4_meta_rc_typed mt = 156 /\
    mt = [156, 4, 3, 1, 0, 1, 2, 2, 1769172845, 23] /\
    aU8VecRefTyped enc 154 = 104 /\ aU8VecRefTyped enc 155 = 105 /\
    mp4_checked_get_be32_typed enc 142 = 1 /\
    aU8VecRefTyped enc 0 = 170 /\ aU8VecRefTyped enc 1 = 170 /\
    aU8VecRefTyped enc 156 = 170 /\ aU8VecRefTyped enc 157 = 170 := by
  rw [show witness_mp4_encode_rt_inputs = _ from Classical.choose_spec witness_mp4_encode_rt_inputs_exists]
  dsimp only
  have hall := mp4_encode_min_into_canary_preservation_universal [104, 105] (List.replicate 158 170) 0 2 2
  have hcan := hall.2.1
  have hpay := hall.2.2 (by decide +kernel) (by decide +kernel)
  have hmt : mp4_checked_mp4_validate_into_typed
      (mp4_checked_mp4_encode_min_into_typed [104, 105] 0 2 (List.replicate 158 170) 2)
      2 (mp4_checked_mp4_encode_min_size_typed 2) 63 16 4 mp4_checked_mp4_meta_new_typed =
      [156, 4, 3, 1, 0, 1, 2, 2, 1769172845, 23] := by decide +kernel
  have hrep : forall (j : Int), 0 <= j -> j < 158 -> aU8VecRefTyped (List.replicate 158 170) j = 170 := by
    intro j hj0 hj1; unfold aU8VecRefTyped
    have hlt : Not (j < 0) := by omega
    have hnat : j.toNat < 158 := by omega
    simp only [hlt, ite_false, List.getElem?_replicate, hnat, ite_true, Option.getD_some]; decide
  refine And.intro (by decide) (And.intro (by rw [hmt]; decide) (And.intro hmt ?_))
  refine And.intro (by simpa using hpay.1 0 (by omega) (by omega))
    (And.intro (by simpa using hpay.1 1 (by omega) (by omega))
    (And.intro (by simpa using hpay.2)
    (And.intro (by rw [hcan 0 (by omega) (by omega)]; exact hrep 0 (by omega) (by omega))
    (And.intro (by rw [hcan 1 (by omega) (by omega)]; exact hrep 1 (by omega) (by omega))
    (And.intro (by rw [hcan 156 (by omega) (by omega)]; exact hrep 156 (by omega) (by omega))
               (by rw [hcan 157 (by omega) (by omega)]; exact hrep 157 (by omega) (by omega)))))))
#print axioms witness_mp4_encode_min_roundtrip_and_canary

-- Witness 2: Full depth-6 ISO BMFF container tree (with required mvhd, tkhd, mdhd, hdlr, valid stsc,
-- ctts, stco) + non-zero-`off` stco OOB (`avail` vs `off + avail`, killing X2!) + co64 OOB (`-10`)
-- + duplicate `stco`+`co64` (`-9`).
private theorem witness_mp4_deep_tree_bytes_exists :
    exists t : Prod (List Int) (Prod (List Int) (Prod (List Int) (List Int))), t = (
      -- Deep depth-6 tree (444 B):
      -- ftyp(16) + moov(416){mvhd v0(108), trak(300){tkhd v0(92), edts(16){elst(8)},
      -- mdia(184){mdhd v0(32), hdlr v0(32), minf(112){dinf(16){dref(8)},
      -- stbl(88){stts(16), stsc(28: fc=1,spc=1,sdi=1), stsz(20), stco(20)? Wait 16+28+20+20=84, +8=92!
      -- Let's sum exact bytes: stbl hdr(8)+stts(16)+stsc(28)+stsz(20)+stco(20)+ctts(16)=108!
      -- minf=8+16+108=132; mdia=8+32+32+132=204; trak=8+92+16+204=320; moov=8+108+320=436;
      -- total = 16 + 436 + 12 = 464 B.
      ([0, 0, 0, 16, 102, 116, 121, 112, 105, 115, 111, 109, 0, 0, 0, 0,
        0, 0, 1, 180, 109, 111, 111, 118,
        0, 0, 0, 108, 109, 118, 104, 100] ++ List.replicate 12 0 ++ [0, 0, 3, 232] ++ List.replicate 84 0 ++
       [0, 0, 1, 64, 116, 114, 97, 107,
        0, 0, 0, 92, 116, 107, 104, 100] ++ List.replicate 84 0 ++
       [0, 0, 0, 16, 101, 100, 116, 115, 0, 0, 0, 8, 101, 108, 115, 116,
        0, 0, 0, 204, 109, 100, 105, 97,
        0, 0, 0, 32, 109, 100, 104, 100] ++ List.replicate 12 0 ++ [0, 0, 3, 232] ++ List.replicate 8 0 ++
       [0, 0, 0, 32, 104, 100, 108, 114, 0, 0, 0, 0, 0, 0, 0, 0, 118, 105, 100, 101] ++ List.replicate 12 0 ++
       [0, 0, 0, 132, 109, 105, 110, 102,
        0, 0, 0, 16, 100, 105, 110, 102, 0, 0, 0, 8, 100, 114, 101, 102,
        0, 0, 0, 108, 115, 116, 98, 108,
        0, 0, 0, 16, 115, 116, 116, 115, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 28, 115, 116, 115, 99, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1,
        0, 0, 0, 20, 115, 116, 115, 122, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1,
        0, 0, 0, 20, 115, 116, 99, 111, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
        0, 0, 0, 16, 99, 116, 116, 115, 1, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 12, 109, 100, 97, 116, 1, 2, 3, 4]),
      -- Non-zero-off stco OOB (16 B prefix + 60 B MP4 where stco off == 60 == avail < 76 == off + avail):
      (List.replicate 16 170 ++
       [0, 0, 0, 60, 109, 111, 111, 118,
        0, 0, 0, 52, 116, 114, 97, 107,
        0, 0, 0, 44, 109, 100, 105, 97,
        0, 0, 0, 36, 109, 105, 110, 102,
        0, 0, 0, 28, 115, 116, 98, 108,
        0, 0, 0, 20, 115, 116, 99, 111, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 60]),
      -- Compact co64 OOB (64 B): moov{trak{mdia{minf{stbl{co64(cnt=1, lo=64 >= avail)}}}}}
      [0, 0, 0, 64, 109, 111, 111, 118,
       0, 0, 0, 56, 116, 114, 97, 107,
       0, 0, 0, 48, 109, 100, 105, 97,
       0, 0, 0, 40, 109, 105, 110, 102,
       0, 0, 0, 32, 115, 116, 98, 108,
       0, 0, 0, 24, 99, 111, 54, 52, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 64],
      -- Compact duplicate stco + co64 in same stbl (84 B) -> -9
      [0, 0, 0, 84, 109, 111, 111, 118,
       0, 0, 0, 76, 116, 114, 97, 107,
       0, 0, 0, 68, 109, 100, 105, 97,
       0, 0, 0, 60, 109, 105, 110, 102,
       0, 0, 0, 52, 115, 116, 98, 108,
       0, 0, 0, 20, 115, 116, 99, 111, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
       0, 0, 0, 24, 99, 111, 54, 52, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    ) := Exists.intro _ rfl

private noncomputable def witness_mp4_deep_tree_bytes :
    Prod (List Int) (Prod (List Int) (Prod (List Int) (List Int))) :=
  Classical.choose witness_mp4_deep_tree_bytes_exists

/-- Concrete Witness Theorem 21: a full depth-6 ISO BMFF tree (`ftyp` + `moov{mvhd, trak{tkhd,
    edts{elst}, mdia{mdhd, hdlr, minf{dinf{dref}, stbl{stts, stsc, stsz, stco, ctts}}}}}` + `mdat`)
    validates under ALL flags (`63`) with exact 10 metadata slots (`rc = 464`, `max_depth = 6`),
    while `stco` at non-zero `off = 16` with offset `== avail < off + avail` rejects with `-10`,
    `co64` OOB rejects with `-10`, and duplicate `stco`+`co64` in one `stbl` rejects with `-9`. -/
theorem witness_mp4_deep_stbl_tree_and_chunk_oob :
    let (buf, bad_stco, bad_co64, dup_tbl) := witness_mp4_deep_tree_bytes
    let mt := mp4_checked_mp4_validate_into_typed buf 0 464 63 32 8 mp4_checked_mp4_meta_new_typed
    mp4_checked_mp4_meta_rc_typed mt = 464 /\
    mt = [464, 20, 3, 1, 1, 1, 4, 6, 1769172845, 543] /\
    mp4_checked_mp4_validate_typed bad_stco 16 60 0 16 8 = -10 /\
    mp4_checked_mp4_validate_typed bad_co64 0 64 0 16 8 = -10 /\
    mp4_checked_mp4_validate_typed dup_tbl 0 84 0 16 8 = -9 := by
  rw [show witness_mp4_deep_tree_bytes = _ from Classical.choose_spec witness_mp4_deep_tree_bytes_exists]
  dsimp only
  have hmt : mp4_checked_mp4_validate_into_typed
      ([0, 0, 0, 16, 102, 116, 121, 112, 105, 115, 111, 109, 0, 0, 0, 0,
        0, 0, 1, 180, 109, 111, 111, 118,
        0, 0, 0, 108, 109, 118, 104, 100] ++ List.replicate 12 0 ++ [0, 0, 3, 232] ++ List.replicate 84 0 ++
       [0, 0, 1, 64, 116, 114, 97, 107,
        0, 0, 0, 92, 116, 107, 104, 100] ++ List.replicate 84 0 ++
       [0, 0, 0, 16, 101, 100, 116, 115, 0, 0, 0, 8, 101, 108, 115, 116,
        0, 0, 0, 204, 109, 100, 105, 97,
        0, 0, 0, 32, 109, 100, 104, 100] ++ List.replicate 12 0 ++ [0, 0, 3, 232] ++ List.replicate 8 0 ++
       [0, 0, 0, 32, 104, 100, 108, 114, 0, 0, 0, 0, 0, 0, 0, 0, 118, 105, 100, 101] ++ List.replicate 12 0 ++
       [0, 0, 0, 132, 109, 105, 110, 102,
        0, 0, 0, 16, 100, 105, 110, 102, 0, 0, 0, 8, 100, 114, 101, 102,
        0, 0, 0, 108, 115, 116, 98, 108,
        0, 0, 0, 16, 115, 116, 116, 115, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 28, 115, 116, 115, 99, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1,
        0, 0, 0, 20, 115, 116, 115, 122, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1,
        0, 0, 0, 20, 115, 116, 99, 111, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
        0, 0, 0, 16, 99, 116, 116, 115, 1, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 12, 109, 100, 97, 116, 1, 2, 3, 4])
      0 464 63 32 8 mp4_checked_mp4_meta_new_typed =
      [464, 20, 3, 1, 1, 1, 4, 6, 1769172845, 543] := by decide +kernel
  exact And.intro (by rw [hmt]; decide)
    (And.intro hmt (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))
#print axioms witness_mp4_deep_stbl_tree_and_chunk_oob

-- Witness 3: Compact `ftyp` + `moof{traf{tfhd}}` + `largesize` `free` + `uuid` + `size == 0` `mdat` (92 B),
-- plus compact `moov{mvhd v1}` (128 B) and `moov{mvhd v0, trak{tkhd v1, mdia{minf{stbl{stz2}}}}}` (278 B) witnesses.
private theorem witness_mp4_v1_ext_bytes_exists :
    exists t : Prod (List Int) (Prod (List Int) (List Int)), t = (
      -- ftyp(16) + moof(24){traf(16){tfhd(8)}} + largesize free(16) + uuid(24) + size==0 mdat(12) = 92 B
      [0, 0, 0, 16, 102, 116, 121, 112, 105, 115, 111, 109, 0, 0, 0, 0,
       0, 0, 0, 24, 109, 111, 111, 102, 0, 0, 0, 16, 116, 114, 97, 102, 0, 0, 0, 8, 116, 102, 104, 100,
       0, 0, 0, 1, 102, 114, 101, 101, 0, 0, 0, 0, 0, 0, 0, 16,
       0, 0, 0, 24, 117, 117, 105, 100, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65,
       0, 0, 0, 0, 109, 100, 97, 116, 9, 8, 7, 6],
      -- moov(128){mvhd v1(120)}
      ([0, 0, 0, 128, 109, 111, 111, 118, 0, 0, 0, 120, 109, 118, 104, 100, 1] ++
        List.replicate 19 0 ++ [0, 0, 3, 232] ++ List.replicate 88 0),
      -- moov(274){mvhd v0(108), trak(158){tkhd v1(104), mdia(46){minf(38){stbl(30){stz2(22: fsz=4,cnt=3)}}}}}
      ([0, 0, 1, 18, 109, 111, 111, 118,
        0, 0, 0, 108, 109, 118, 104, 100] ++ List.replicate 12 0 ++ [0, 0, 3, 232] ++ List.replicate 84 0 ++
       [0, 0, 0, 158, 116, 114, 97, 107,
        0, 0, 0, 104, 116, 107, 104, 100, 1] ++ List.replicate 95 0 ++
       [0, 0, 0, 46, 109, 100, 105, 97,
        0, 0, 0, 38, 109, 105, 110, 102,
        0, 0, 0, 30, 115, 116, 98, 108,
        0, 0, 0, 22, 115, 116, 122, 50, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0])
    ) := Exists.intro _ rfl

private noncomputable def witness_mp4_v1_ext_bytes :
    Prod (List Int) (Prod (List Int) (List Int)) :=
  Classical.choose witness_mp4_v1_ext_bytes_exists

/-- Concrete Witness Theorem 22: `moof{traf{tfhd}}`, 64-bit `largesize`, `uuid`, and `size == 0`
    trailing `mdat` validate with exact 10 metadata slots (`rc = 92`), reject with `-8` under
    `FORBID-UUID` (`flags = 4`) and `-3` under `FORBID-SIZE-ZERO` (`flags = 8`), and both `mvhd v1`
    (120 B) and `tkhd v1` (104 B) + `stz2` (`field_size = 4, cnt = 3`) validate end-to-end. -/
theorem witness_mp4_v1_moof_largesize_size_zero_uuid :
    let (ext, mv1, tk1) := witness_mp4_v1_ext_bytes
    let mt := mp4_checked_mp4_validate_into_typed ext 0 92 1 32 8 mp4_checked_mp4_meta_new_typed
    mp4_checked_mp4_meta_rc_typed mt = 92 /\
    mt = [92, 7, 5, 0, 0, 1, 4, 3, 1769172845, 497] /\
    mp4_checked_mp4_validate_typed ext 0 92 5 32 8 = -8 /\
    mp4_checked_mp4_validate_typed ext 0 92 9 32 8 = -3 /\
    mp4_checked_mp4_validate_typed mv1 0 128 2 16 4 = 128 /\
    mp4_checked_mp4_validate_typed tk1 0 274 2 16 8 = 274 := by
  rw [show witness_mp4_v1_ext_bytes = _ from Classical.choose_spec witness_mp4_v1_ext_bytes_exists]
  dsimp only
  have hmt : mp4_checked_mp4_validate_into_typed
      [0, 0, 0, 16, 102, 116, 121, 112, 105, 115, 111, 109, 0, 0, 0, 0,
       0, 0, 0, 24, 109, 111, 111, 102, 0, 0, 0, 16, 116, 114, 97, 102, 0, 0, 0, 8, 116, 102, 104, 100,
       0, 0, 0, 1, 102, 114, 101, 101, 0, 0, 0, 0, 0, 0, 0, 16,
       0, 0, 0, 24, 117, 117, 105, 100, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65,
       0, 0, 0, 0, 109, 100, 97, 116, 9, 8, 7, 6]
      0 92 1 32 8 mp4_checked_mp4_meta_new_typed =
      [92, 7, 5, 0, 0, 1, 4, 3, 1769172845, 497] := by decide +kernel
  refine And.intro (by rw [hmt]; decide) (And.intro hmt ?_)
  refine And.intro (by decide +kernel) (And.intro (by decide +kernel)
    (And.intro (by decide +kernel) (by decide +kernel)))
#print axioms witness_mp4_v1_moof_largesize_size_zero_uuid

-- Witness 4: End-to-end negative witnesses for error codes `-1..-6` (including FASTSTART & ISOM brand).
private theorem witness_mp4_neg_1_6_exists :
    exists t : Prod (List Int) (Prod (List Int) (Prod (List Int) (Prod (List Int) (Prod (List Int) (List Int))))),
      t = (
        -- e2: 4-byte truncated box
        [0, 0, 0, 8],
        -- e3: 32-bit size 20 > avail 8
        [0, 0, 0, 20, 102, 114, 101, 101],
        -- e4: duplicate ftyp (32 B)
        [0, 0, 0, 16, 102, 116, 121, 112, 105, 115, 111, 109, 0, 0, 0, 0,
         0, 0, 0, 16, 102, 116, 121, 112, 105, 115, 111, 109, 0, 0, 0, 0],
        -- e5: 2 top-level free boxes (16 B) exceeding max_boxes = 1
        [0, 0, 0, 8, 102, 114, 101, 101, 0, 0, 0, 8, 102, 114, 101, 101],
        -- e6: empty moov (8 B) -> -6; also mdat before moov (16 B) -> -6 under flag 16
        [0, 0, 0, 8, 109, 100, 97, 116, 0, 0, 0, 8, 109, 111, 111, 118],
        -- e4_brand: ftyp("avif") -> -4 under flag 32 (MP4-FLAG-REQUIRE-ISOM-BRAND)
        [0, 0, 0, 16, 102, 116, 121, 112, 97, 118, 105, 102, 0, 0, 0, 0]
      ) := Exists.intro _ rfl

private noncomputable def witness_mp4_neg_1_6 :
    Prod (List Int) (Prod (List Int) (Prod (List Int) (Prod (List Int) (Prod (List Int) (List Int))))) :=
  Classical.choose witness_mp4_neg_1_6_exists

/-- Concrete Witness Theorem 23: end-to-end negative witnesses exercising error codes `-1` through `-6`,
    including `MP4-FLAG-REQUIRE-FASTSTART` (`16`) and `MP4-FLAG-REQUIRE-ISOM-BRAND` (`32`). -/
theorem witness_mp4_all_error_codes_1_to_6 :
    let (e2, e3, e4, e5, e6, e4b) := witness_mp4_neg_1_6
    mp4_checked_mp4_validate_typed e5 0 16 64 16 4 = -1 /\
    mp4_checked_mp4_validate_typed e2 0 4 0 16 4 = -2 /\
    mp4_checked_mp4_validate_typed e3 0 8 0 16 4 = -3 /\
    mp4_checked_mp4_validate_typed e4 0 32 0 16 4 = -4 /\
    mp4_checked_mp4_validate_typed e5 0 16 1 16 4 = -4 /\
    mp4_checked_mp4_validate_typed e4b 0 16 32 16 4 = -4 /\
    mp4_checked_mp4_validate_typed e5 0 16 0 1 4 = -5 /\
    mp4_checked_mp4_validate_typed e6 8 8 0 16 4 = -6 /\
    mp4_checked_mp4_validate_typed e6 0 16 16 16 4 = -6 /\
    mp4_checked_mp4_validate_typed e5 0 16 2 16 4 = -6 := by
  rw [show witness_mp4_neg_1_6 = _ from Classical.choose_spec witness_mp4_neg_1_6_exists]
  decide +kernel
#print axioms witness_mp4_all_error_codes_1_to_6

-- Witness 5: End-to-end negative witnesses for error codes `-7..-12` (including bad stsc & dup mvhd).
private theorem witness_mp4_neg_7_12_exists :
    exists t : Prod (List Int) (Prod (List Int) (Prod (List Int) (Prod (List Int) (List Int)))),
      t = (
        -- e7: moov{trak{tkhd(8 B, plen=0 < 4)}} -> -7
        [0, 0, 0, 24, 109, 111, 111, 118,
         0, 0, 0, 16, 116, 114, 97, 107,
         0, 0, 0, 8, 116, 107, 104, 100],
        -- e8: uuid (24 B) -> -8 under flag 4
        ([0, 0, 0, 24, 117, 117, 105, 100] ++ List.replicate 16 66),
        -- e9: moov{4 trailing bytes} -> -9
        [0, 0, 0, 12, 109, 111, 111, 118, 0, 0, 0, 0],
        -- e11: valid free (8 B) + 4 trailing garbage bytes -> -11
        [0, 0, 0, 8, 102, 114, 101, 101, 1, 2, 3, 4],
        -- e9_dup_mvhd: moov{mvhd v0, mvhd v0} -> -9 (proving seen_mvhd propagation end-to-end)
        ([0, 0, 0, 224, 109, 111, 111, 118,
          0, 0, 0, 108, 109, 118, 104, 100] ++ List.replicate 12 0 ++ [0, 0, 3, 232] ++ List.replicate 84 0 ++
         [0, 0, 0, 108, 109, 118, 104, 100] ++ List.replicate 12 0 ++ [0, 0, 3, 232] ++ List.replicate 84 0)
      ) := Exists.intro _ rfl

private noncomputable def witness_mp4_neg_7_12 :
    Prod (List Int) (Prod (List Int) (Prod (List Int) (Prod (List Int) (List Int)))) :=
  Classical.choose witness_mp4_neg_7_12_exists

/-- Concrete Witness Theorem 24: end-to-end negative witnesses exercising error codes `-7` through `-12`,
    plus duplicate `mvhd` (`-9`) proving end-to-end `seen_mvhd` propagation. -/
theorem witness_mp4_all_error_codes_7_to_12 :
    let (e7, e8, e9, e11, e9m) := witness_mp4_neg_7_12
    mp4_checked_mp4_validate_typed e7 0 24 0 16 4 = -7 /\
    mp4_checked_mp4_validate_typed e8 0 24 4 16 4 = -8 /\
    mp4_checked_mp4_validate_typed e9 0 12 0 16 4 = -9 /\
    mp4_checked_mp4_validate_typed e9m 0 224 0 16 4 = -9 /\
    mp4_checked_mp4_validate_typed e11 0 12 0 16 4 = -11 /\
    mp4_checked_mp4_encode_min_check_typed 10 100 0 = -12 /\
    mp4_checked_mp4_encode_min_size_typed (-1) = -12 := by
  rw [show witness_mp4_neg_7_12 = _ from Classical.choose_spec witness_mp4_neg_7_12_exists]
  decide +kernel
#print axioms witness_mp4_all_error_codes_7_to_12

end Mp4CheckedProof
