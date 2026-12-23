-- @alien-proof: extracted
/-
  WavCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/wav_checked.aln` (RIFF/WAVE PCM,
  IEEE-Float & WAVE_FORMAT_EXTENSIBLE Audio Validator and Checked Canonical
  PCM16 LE Encoder), extracted mechanically into `WavCheckedExtracted.lean` (41/41 typed roots).
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import AlienPrelude
import AlienTypedPrelude
import WavCheckedExtracted

namespace WavCheckedProof
open AlienPrelude AlienTypedPrelude WavCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 0: Linear `dite` Walkers (`rw` only) and Bool/`decide` Normalization -/

private theorem dT.{u} {c : Prop} [Decidable c] {a : Sort u} {t : c -> a} {e : Not c -> a} (hc : c) :
    dite c t e = t hc := dite_eq_left hc
private theorem dF.{u} {c : Prop} [Decidable c] {a : Sort u} {t : c -> a} {e : Not c -> a} (hc : Not c) :
    dite c t e = e hc := dite_eq_right hc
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

/-! ## Section 1: Private Vector, Arithmetic & Bitwise Helpers (Pure Typed Extraction) -/

private theorem put_i64_len (mt : List Int) (i v : Int) :
    aI64VecLenTyped (wav_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold wav_checked_put_i64_typed; split <;> simp only [alien_i64Len_set]

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 <= i) (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (wav_checked_put_i64_typed mt i v) i = v := by
  unfold wav_checked_put_i64_typed; rw [dT (by simp only [lB]; omega)]; exact alien_i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 <= j) (hne : Ne j i) :
    aI64VecRefTyped (wav_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold wav_checked_put_i64_typed; split
  . rename_i h; simp only [lB] at h; exact alien_i64Ref_set_ne mt i j v (by omega) hj hne
  . rfl

private theorem clear_short_meta_loop_len (mt : List Int) (rem : Int) (hrem : rem >= 0) :
    aI64VecLenTyped (wav_checked_clear_short_meta_loop_typed mt rem hrem) = aI64VecLenTyped mt := by
  fun_induction wav_checked_clear_short_meta_loop_typed mt rem hrem
  . rfl
  . rename_i ih; rw [ih, put_i64_len]

private theorem clear_short_meta_loop_ref (mt : List Int) (rem : Int) (hrem : rem >= 0) (j : Int)
    (hj0 : 0 <= j) (hj1 : j < rem) (hrem_le : rem <= aI64VecLenTyped mt) :
    aI64VecRefTyped (wav_checked_clear_short_meta_loop_typed mt rem hrem) j = -1 := by
  fun_induction wav_checked_clear_short_meta_loop_typed mt rem hrem generalizing j
  . omega
  . rename_i mt1 rem1 hrem1 hgt ih; by_cases hjeq : j = rem1 - 1
    . subst hjeq
      have hne_loop (m : List Int) (r : Int) (hr : r >= 0) (k : Int) (hk0 : 0 <= k) (hk1 : r <= k) :
          aI64VecRefTyped (wav_checked_clear_short_meta_loop_typed m r hr) k = aI64VecRefTyped m k := by
        fun_induction wav_checked_clear_short_meta_loop_typed m r hr
        . rfl
        . rename_i m2 r2 hr2 hgt2 ih2; rw [ih2 (by omega), put_i64_ref_ne _ _ _ _ hk0 (by omega)]
      rw [hne_loop _ _ _ (rem1 - 1) (by omega) (by omega)]; exact put_i64_ref_same mt1 (rem1 -
          1) (-1) (by omega) (by omega)
    . exact ih j hj0 (by omega) (by rw [put_i64_len]; omega)

private theorem clear_short_meta_len (mt : List Int) :
    aI64VecLenTyped (wav_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt := by
  unfold wav_checked_clear_short_meta_typed; dsimp only; split
  . rfl
  . exact clear_short_meta_loop_len mt (aI64VecLenTyped mt) (by omega)

private theorem clear_short_meta_ref (mt : List Int) (j : Int) (hj0 : 0 <= j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (wav_checked_clear_short_meta_typed mt) j = -1 := by
  unfold wav_checked_clear_short_meta_typed; dsimp only; rw [dF (by omega)]
  exact clear_short_meta_loop_ref mt (aI64VecLenTyped mt) (by omega) j hj0 hj1 (by omega)

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (wav_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = aI64VecLenTyped mt := by
  unfold wav_checked_meta_write_typed; split
  . rfl
  . repeat rw [put_i64_len]

private theorem meta_write_ref (mt : List Int) (hm : 10 <= aI64VecLenTyped mt) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int)
    (hi0 : 0 <= i) (hi1 : i < 10) :
    aI64VecRefTyped (wav_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i = if i = 0 then s0 else if i = 1
      then s1 else if i = 2 then s2 else if i = 3 then s3 else if i = 4 then s4 else if i = 5 then s5 else if i = 6
      then s6 else if i = 7 then s7 else if i = 8 then s8 else s9 := by
  unfold wav_checked_meta_write_typed; rw [dF (by omega)]
  have hcases : i = 9 \/ i = 8 \/ i = 7 \/ i = 6 \/ i = 5 \/ i = 4 \/ i = 3 \/ i = 2 \/ i = 1 \/ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]; rfl

private theorem meta_write_get_i64 (mt : List Int) (hm : 10 <= aI64VecLenTyped mt) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i :
    Int) (hi0 : 0 <= i) (hi1 : i < 10) :
    wav_checked_get_i64_typed (wav_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i = if i = 0 then s0
      else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3 else if i = 4 then s4 else if i = 5 then s5
      else if i = 6 then s6 else if i = 7 then s7 else if i = 8 then s8 else s9 := by
  unfold wav_checked_get_i64_typed; rw [meta_write_len, dT (by simp only [lB]; omega)]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i hi0 hi1

private theorem meta_write_rc (mt : List Int) (hm : 10 <= aI64VecLenTyped mt) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    wav_checked_wav_meta_rc_typed (wav_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  unfold wav_checked_wav_meta_rc_typed; rw [meta_write_len, dF (by omega)]
  exact meta_write_get_i64 mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 0 (by omega) (by omega)

private theorem meta_fail_rc_typed (mt : List Int) (e : Int) (hm : 10 <= aI64VecLenTyped mt) :
    wav_checked_wav_meta_rc_typed (wav_checked_meta_fail_typed mt e) = e := meta_write_rc mt hm _ _ _ _ _ _ _ _ _ _

private theorem put_u8_len (xs : List Int) (i v : Int) :
    aU8VecLenTyped (wav_checked_put_u8_typed xs i v) = aU8VecLenTyped xs := by
  unfold wav_checked_put_u8_typed; split <;> simp only [alien_u8Len_set]

private theorem put_le16_len (xs : List Int) (p v : Int) :
    aU8VecLenTyped (wav_checked_put_le16_typed xs p v) = aU8VecLenTyped xs := by
  unfold wav_checked_put_le16_typed; repeat rw [put_u8_len]

private theorem put_le32_len (xs : List Int) (p v : Int) :
    aU8VecLenTyped (wav_checked_put_le32_typed xs p v) = aU8VecLenTyped xs := by
  unfold wav_checked_put_le32_typed; repeat rw [put_u8_len]

private theorem write_pcm16_header_len (dst : List Int) (p ch rate db : Int) :
    aU8VecLenTyped (wav_checked_write_pcm16_header_typed dst p ch rate db) = aU8VecLenTyped dst := by
  unfold wav_checked_write_pcm16_header_typed; dsimp only; repeat (first | rw [put_le32_len] | rw [put_le16_len])

private theorem copy_pcm_loop_len (dst : List Int) (dp : Int) (src : List Int) (sp rem : Int) (hrem : rem >= 0) :
    aU8VecLenTyped (wav_checked_copy_pcm_loop_typed dst dp src sp rem hrem) = aU8VecLenTyped dst := by
  fun_induction wav_checked_copy_pcm_loop_typed dst dp src sp rem hrem
  . rfl
  . rename_i ih; rw [ih, put_u8_len]

private theorem get_u8_put_u8_same (xs : List Int) (i v : Int)
    (hi0 : 0 <= i) (hi1 : i < aU8VecLenTyped xs) (hv0 : 0 <= v) (hv1 : v <= 255) :
    wav_checked_get_u8_typed (wav_checked_put_u8_typed xs i v) i = v := by
  unfold wav_checked_put_u8_typed; rw [dT (by simp only [lB]; omega)]; unfold wav_checked_get_u8_typed
  rw [alien_u8Len_set, dT (by simp only [lB]; omega)]; exact alien_u8Ref_set_same xs i v hi0 hi1 hv0 hv1

private theorem get_u8_put_u8_ne (xs : List Int) (i j v : Int) (hne : Ne j i) :
    wav_checked_get_u8_typed (wav_checked_put_u8_typed xs i v) j = wav_checked_get_u8_typed xs j := by
  unfold wav_checked_put_u8_typed; split
  . rename_i h; simp only [lB] at h; unfold wav_checked_get_u8_typed; rw [alien_u8Len_set]; split
    . rename_i hj; simp only [lB] at hj; exact alien_u8Ref_set_ne xs i j v (by omega) (by omega) hne
    . rfl
  . rfl

private theorem get_u8_put_le16_disjoint (xs : List Int) (p j v : Int) (hdisj : j < p \/ p + 2 <= j) :
    wav_checked_get_u8_typed (wav_checked_put_le16_typed xs p v) j = wav_checked_get_u8_typed xs j := by
  unfold wav_checked_put_le16_typed; repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_put_le32_disjoint (xs : List Int) (p j v : Int) (hdisj : j < p \/ p + 4 <= j) :
    wav_checked_get_u8_typed (wav_checked_put_le32_typed xs p v) j = wav_checked_get_u8_typed xs j := by
  unfold wav_checked_put_le32_typed; repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_copy_pcm_loop_lt (dst : List Int) (dp : Int) (src : List Int) (sp rem j : Int)
    (hrem : rem >= 0) (hj : j < dp) :
    wav_checked_get_u8_typed (wav_checked_copy_pcm_loop_typed dst dp src sp rem hrem) j =
      wav_checked_get_u8_typed dst j := by
  fun_induction wav_checked_copy_pcm_loop_typed dst dp src sp rem hrem
  . rfl
  . rename_i ih; rw [ih (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_bounds (buf : List Int) (i : Int) :
    0 <= wav_checked_get_u8_typed buf i /\ wav_checked_get_u8_typed buf i <= 255 := by
  unfold wav_checked_get_u8_typed; split
  . exact alien_u8Ref_bounds buf i
  . omega

private theorem get_le16_bounds (buf : List Int) (p : Int) :
    0 <= wav_checked_get_le16_typed buf p /\ wav_checked_get_le16_typed buf p <= 65535 := by
  unfold wav_checked_get_le16_typed; have h0 := get_u8_bounds buf p; have h1 := get_u8_bounds buf (p + 1); omega

private theorem get_le32_bounds (buf : List Int) (p : Int) :
    0 <= wav_checked_get_le32_typed buf p /\ wav_checked_get_le32_typed buf p <= 4294967295 := by
  unfold wav_checked_get_le32_typed; have h0 := get_u8_bounds buf p; have h1 := get_u8_bounds buf (p + 1)
  have h2 := get_u8_bounds buf (p + 2); have h3 := get_u8_bounds buf (p + 3); omega

private theorem aFxAndInt_255_bounds (v : Int) :
    0 <= aFxAndInt v 255 /\ aFxAndInt v 255 <= 255 := by
  unfold aFxAndInt aFxWrap aFxModVal aFxHalf
  have h1 : (Int.emod 255 2305843009213693952).toNat = 255 := by decide
  have hle : (Int.emod v 2305843009213693952).toNat &&& (Int.emod 255 2305843009213693952).toNat <= 255 := by
    rw [h1]; exact Nat.and_le_right
  rw [Int.ofNat_eq_natCast]
  have hm : Int.emod (((Int.emod v 2305843009213693952).toNat &&& (Int.emod 255 2305843009213693952).toNat : Nat) : Int)
      2305843009213693952 =
      (((Int.emod v 2305843009213693952).toNat &&& (Int.emod 255 2305843009213693952).toNat : Nat) : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  dsimp only; rw [hm]; split <;> omega

/-! ## Section 2: Universal Structural & Anti-CVE Theorems (Theorems 1..18) -/

/-- Universal Theorem 1: exact specification of `wav-flags-valid?` (`0 <= flags <= 31`),
    `flag-set?` for bits `{1, 2, 4, 8, 16}`, overflow-free `check-bounds`/`check-span`,
    and total byte/LE16/LE32 load bounds. -/
theorem wav_flags_and_bounds_exact_universal (buf : List Int) (flags bit n pos end_ k i p : Int) :
    (wav_checked_wav_flags_valid_p_typed flags = true <-> 0 <= flags /\ flags <= 31) /\
    (wav_checked_flag_set_p_typed flags 1 = true <-> Int.fmod flags 2 = 1) /\
    (wav_checked_flag_set_p_typed flags 2 = true <-> Int.fmod (Int.fdiv flags 2) 2 = 1) /\
    (wav_checked_flag_set_p_typed flags 4 = true <-> Int.fmod (Int.fdiv flags 4) 2 = 1) /\
    (wav_checked_flag_set_p_typed flags 8 = true <-> Int.fmod (Int.fdiv flags 8) 2 = 1) /\
    (wav_checked_flag_set_p_typed flags 16 = true <-> Int.fmod (Int.fdiv flags 16) 2 = 1) /\
    (Ne bit 1 -> Ne bit 2 -> Ne bit 4 -> Ne bit 8 -> Ne bit 16 -> wav_checked_flag_set_p_typed flags bit = false) /\
    (wav_checked_check_bounds_typed n pos end_ = true <-> 0 <= n /\ 0 <= pos /\ pos <= end_ /\ end_ <= n) /\
    (wav_checked_check_span_typed n pos k = true <-> 0 <= n /\ 0 <= pos /\ pos <= n /\ 0 <= k /\ k <= n - pos) /\
    (0 <= wav_checked_get_u8_typed buf i /\ wav_checked_get_u8_typed buf i <= 255) /\
    (0 <= wav_checked_get_le16_typed buf p /\ wav_checked_get_le16_typed buf p <= 65535) /\
    (0 <= wav_checked_get_le32_typed buf p /\ wav_checked_get_le32_typed buf p <= 4294967295) := by
  have := get_u8_bounds buf i; have := get_le16_bounds buf p; have := get_le32_bounds buf p
  unfold wav_checked_flag_set_p_typed
  refine And.intro ?_ (And.intro (by simp) (And.intro (by simp) (And.intro (by simp) (And.intro (by simp) (And.intro
    (by simp) (And.intro (fun h1 h2 h4 h8 h16 => by rw [dF h1, dF h2, dF h4, dF h8, dF h16]) ?_))))))
  all_goals (simp only [wav_checked_wav_flags_valid_p_typed, wav_checked_check_bounds_typed, lB,
    wav_checked_check_span_typed] <;> omega)

/-- Universal Theorem 2: undersized `meta` (`len < 10`) safety across `wav-meta-rc`,
    `wav-parse-fmt-into`, and `wav-validate-into` (clearing all existing `0..len(meta)-1`
    slots to `-1` via `clear-short-meta`), `wav-meta-new` length 10, and reuse
    hygiene (`meta-fail` clears all slots `1..9` to `-1` and `meta-write` overwrites all 10
    slots independently of stale contents). -/
theorem wav_meta_undersized_and_reuse_hygiene_universal (mt : List Int) (err s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped wav_checked_wav_meta_new_typed = 10 /\
    wav_checked_wav_meta_rc_typed wav_checked_wav_meta_new_typed = -1 /\
    (aI64VecLenTyped mt < 10 -> wav_checked_wav_meta_rc_typed mt = -1 /\ aI64VecLenTyped
      (wav_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt /\ wav_checked_wav_meta_rc_typed
      (wav_checked_clear_short_meta_typed mt) = -1 /\ (forall j : Int, 0 <= j -> j < aI64VecLenTyped mt ->
      aI64VecRefTyped (wav_checked_clear_short_meta_typed mt) j = -1) /\ wav_checked_meta_write_typed mt s0 s1 s2 s3 s4
      s5 s6 s7 s8 s9 = mt /\ wav_checked_meta_fail_typed mt err = mt) /\
    (forall (buf : List Int) (off clen flags mch mr : Int), aI64VecLenTyped mt < 10 ->
      wav_checked_wav_parse_fmt_into_typed buf off clen flags mch mr mt = wav_checked_clear_short_meta_typed mt) /\
    (forall (buf : List Int) (pos end_ flags mch mr mf md mc : Int), aI64VecLenTyped mt < 10 ->
      wav_checked_wav_validate_into_typed buf pos end_ flags mch mr mf md mc mt = wav_checked_clear_short_meta_typed mt)
      /\
    aI64VecLenTyped (wav_checked_meta_fail_typed mt err) = aI64VecLenTyped mt /\
    (10 <= aI64VecLenTyped mt -> wav_checked_wav_meta_rc_typed (wav_checked_meta_fail_typed mt err) = err /\
      aI64VecRefTyped (wav_checked_meta_fail_typed mt err) 0 = err /\ (forall j : Int, 1 <= j -> j < 10 ->
      aI64VecRefTyped (wav_checked_meta_fail_typed mt err) j = -1) /\ (forall mt2 : List Int, 10 <= aI64VecLenTyped mt2
      -> forall j : Int, 0 <= j -> j < 10 -> aI64VecRefTyped (wav_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8
      s9) j = aI64VecRefTyped (wav_checked_meta_write_typed mt2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) j)) := by
  refine And.intro (by decide) (And.intro (by decide) (And.intro (fun hlt => ?_) (And.intro
    (fun buf off clen flags mch mr hlt => ?_) (And.intro (fun buf pos end_ flags mch mr mf md mc hlt => ?_)
    (And.intro (meta_write_len mt _ _ _ _ _ _ _ _ _ _) (fun hge => ?_))))))
  . refine And.intro (by unfold wav_checked_wav_meta_rc_typed; rw [dT hlt]) (And.intro (clear_short_meta_len mt)
      (And.intro (by unfold wav_checked_wav_meta_rc_typed; rw [clear_short_meta_len, dT hlt]) (And.intro
      (fun j hj0 hj1 => clear_short_meta_ref mt j hj0 hj1) (And.intro (by unfold wav_checked_meta_write_typed; rw [dT
                                                                            hlt])
      (by unfold wav_checked_meta_fail_typed wav_checked_meta_write_typed; rw [dT hlt])))))
  . unfold wav_checked_wav_parse_fmt_into_typed; rw [dT hlt]
  . unfold wav_checked_wav_validate_into_typed; rw [dT hlt]
  . have href (j : Int) (hj0 : 0 <= j) (hj1 : j < 10) :
        aI64VecRefTyped (wav_checked_meta_fail_typed mt err) j = if j = 0 then err else -1 := by
      unfold wav_checked_meta_fail_typed; rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ j hj0 hj1]
      repeat (first | rfl | split)
    refine And.intro (meta_fail_rc_typed mt err hge) (And.intro (by rw [href 0 (by omega) (by omega)]; rfl)
      (And.intro (fun j hj1 hj10 => by rw [href j (by omega) hj10, ite_eq_right (by omega)])
      (fun mt2 hge2 j hj0 hj10 => by rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ j hj0 hj10,
        meta_write_ref mt2 hge2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10])))

/-- Universal Theorem 3: invalid bounds/flags/caps fail closed with `-1` (`meta-fail`), and
    any missing/truncated/mismatched 12-byte RIFF/WAVE header (`< 12 B`, bad `"RIFF"` or
    `"WAVE"` magic, `riff_size < 4`, or `8 + riff_size > avail`) fails closed with `-2`. -/
theorem wav_validate_bad_args_and_header_universal (buf mt : List Int) (pos end_ flags mch mr mf md mc : Int) (hmt : 10
    <= aI64VecLenTyped mt) :
    ((pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ flags < 0 \/ flags > 31 \/ mch < 0 \/ mch > 64 \/ mr < 0 \/
      mr > 768000 \/ mf < 0 \/ md < 0 \/ mc < 0) -> wav_checked_wav_validate_into_typed buf pos end_ flags mch mr mf md
      mc mt = wav_checked_meta_fail_typed mt (-1)) /\
    (0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf -> 0 <= flags -> flags <= 31 -> 0 <= mch -> mch <= 64 -> 0 <=
      mr -> mr <= 768000 -> 0 <= mf -> 0 <= md -> 0 <= mc -> (end_ - pos < 12 \/ Ne (wav_checked_get_le32_typed buf pos)
      1179011410 \/ Ne (wav_checked_get_le32_typed buf (pos + 8)) 1163280727 \/ wav_checked_get_le32_typed buf (pos + 4)
      < 4 \/ 8 + wav_checked_get_le32_typed buf (pos + 4) > end_ - pos) -> wav_checked_wav_has_riff_wave_p_typed buf pos
      end_ = false /\ wav_checked_wav_validate_into_typed buf pos end_ flags mch mr mf md mc mt
      = wav_checked_meta_fail_typed mt (-2)) := by
  have hn := alien_u8Len_nonneg buf
  refine And.intro (fun hbad => ?_) (fun hp hpe he hf0 hf1 hmch0 hmch1 hmr0 hmr1 hmf hmd hmc hbad => ?_)
  . unfold wav_checked_wav_validate_into_typed wav_checked_check_bounds_typed wav_checked_wav_flags_valid_p_typed
    rw [dF (by omega), dT (by simp only [lB]; omega)]
  . have hriff : wav_checked_wav_has_riff_wave_p_typed buf pos end_ = false := by
      unfold wav_checked_wav_has_riff_wave_p_typed wav_checked_check_bounds_typed; dsimp only; simp only [lB]; omega
    refine And.intro hriff ?_
    unfold wav_checked_wav_validate_into_typed wav_checked_check_bounds_typed wav_checked_wav_flags_valid_p_typed
    rw [dF (by omega), dF (by simp only [lB]; omega), dT (by simp only [lB, hriff])]

/-- Universal Theorem 4: exact EOF finalization in `finish-scan`: missing `"fmt "` or `"data"`
    fails with `-4`, trailing bytes after `riff_end` without `FLAG-ALLOW-TRAILING` (`bit 1`)
    fail with `-12`, and otherwise all 10 metadata slots are populated with `riff_end`. -/
theorem wav_finish_scan_missing_and_trailing_universal (riff_end end_ flags fmt_tag ch rate bits align data_off
    data_size nframes : Int) (mt : List Int) :
    ((fmt_tag <= 0 \/ data_off < 0) -> wav_checked_finish_scan_typed riff_end end_ flags fmt_tag ch rate bits align
      data_off data_size nframes mt = wav_checked_meta_fail_typed mt (-4)) /\
    (fmt_tag > 0 -> data_off >= 0 -> riff_end < end_ -> wav_checked_flag_set_p_typed flags 1 = false ->
      wav_checked_finish_scan_typed riff_end end_ flags fmt_tag ch rate bits align data_off data_size nframes mt
      = wav_checked_meta_fail_typed mt (-12)) /\
    (fmt_tag > 0 -> data_off >= 0 -> (riff_end >= end_ \/ wav_checked_flag_set_p_typed flags 1 = true) ->
      wav_checked_finish_scan_typed riff_end end_ flags fmt_tag ch rate bits align data_off data_size nframes mt
      = wav_checked_meta_write_typed mt riff_end fmt_tag ch rate bits align data_off data_size nframes riff_end) := by
  refine And.intro (fun hmiss => ?_) (And.intro (fun hfmt hdata hlt hnoflag => ?_) (fun hfmt hdata htrail => ?_))
  all_goals unfold wav_checked_finish_scan_typed
  . rw [dT (by simp only [lB]; omega)]
  . rw [dF (by simp only [lB]; omega), dT (by simp only [lB, hnoflag]; omega)]
  . rw [dF (by simp only [lB]; omega), dF (by simp only [lB]; rcases htrail with h | h; omega; simp only [h, lB])]

/-- Universal Theorem 5: exact chunk framing in `check-chunk-next`: `< 8 B` header truncation
    (`-3`), payload exceeding `riff_end` (`-3`), even-size exact advance, odd-size 1-byte pad
    advance when `< riff_end`, and odd-size at exact EOF gated by `FLAG-ALLOW-UNPADDED-EOF`
    (`bit 2`, else `-3`). -/
theorem wav_chunk_framing_truncation_and_pad_universal (buf : List Int) (cur riff_end flags : Int) :
    let ck_size := wav_checked_get_le32_typed buf (cur + 4)
    let payload_end := cur + 8 + ck_size
    ((riff_end - cur < 8 \/ ck_size > riff_end - (cur + 8)) -> wav_checked_check_chunk_next_typed buf cur riff_end flags
    = -3) /\
    (riff_end - cur >= 8 -> ck_size <= riff_end - (cur + 8) -> aFxAndInt ck_size 1 = 0 ->
      wav_checked_check_chunk_next_typed buf cur riff_end flags = payload_end) /\
    (riff_end - cur >= 8 -> ck_size <= riff_end - (cur + 8) -> Ne (aFxAndInt ck_size 1) 0 -> payload_end < riff_end ->
      wav_checked_check_chunk_next_typed buf cur riff_end flags = payload_end + 1) /\
    (riff_end - cur >= 8 -> ck_size <= riff_end - (cur + 8) -> Ne (aFxAndInt ck_size 1) 0 -> payload_end = riff_end ->
      wav_checked_check_chunk_next_typed buf cur riff_end flags = if wav_checked_flag_set_p_typed flags 2 = true
      then payload_end else -3) := by
  dsimp only; refine And.intro (fun hbad => ?_) (And.intro (fun h1 h2 heven => ?_) (And.intro
    (fun h1 h2 hodd hlt => ?_) (fun h1 h2 hodd heq => ?_)))
  all_goals unfold wav_checked_check_chunk_next_typed
  . by_cases h1 : riff_end - cur < 8
    . rw [dT h1]
    . rw [dF h1]; dsimp only; rw [dT (by omega)]
  . rw [dF (by omega)]; dsimp only; rw [dF (by omega), dT heven]
  . rw [dF (by omega)]; dsimp only; rw [dF (by omega), dF hodd, dT hlt]
  . rw [dF (by omega)]; dsimp only; rw [dF (by omega), dF hodd, dF (by omega)]
    cases wav_checked_flag_set_p_typed flags 2 <;> simp

/-- Universal Theorem 6: chunk-count DoS storm cap (`-11`), cursor overshoot / zero fuel (`-3`),
    and negative `check-chunk-next` framing failure propagation (`-3`) in `scan-chunks-loop`. -/
theorem wav_chunk_storm_dos_cap_universal (buf mt : List Int) (cur riff_end end_ flags mch mr mf md mc chunks fmt_tag ch
    rate bits align data_off data_size nframes rem : Int) (hrem : rem >= 0) :
    (cur < riff_end -> rem > 0 -> chunks >= mc -> wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch mr
      mf md mc chunks fmt_tag ch rate bits align data_off data_size nframes mt rem hrem = wav_checked_meta_fail_typed mt
      (-11)) /\
    ((cur > riff_end \/ (cur < riff_end /\ rem <= 0)) -> wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags
      mch mr mf md mc chunks fmt_tag ch rate bits align data_off data_size nframes mt rem hrem
      = wav_checked_meta_fail_typed mt (-3)) /\
    (cur < riff_end -> rem > 0 -> chunks < mc -> wav_checked_check_chunk_next_typed buf cur riff_end flags < 0 ->
      wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch mr mf md mc chunks fmt_tag ch rate bits align
      data_off data_size nframes mt rem hrem = wav_checked_meta_fail_typed mt (wav_checked_check_chunk_next_typed buf
      cur riff_end flags)) := by
  refine And.intro (fun hlt hremp hcap => ?_) (And.intro (fun hbad => ?_) (fun hlt hremp hcap hneg => ?_))
  all_goals unfold wav_checked_scan_chunks_loop_typed
  . rw [dF (by omega), dF (by omega), dF (by omega), dT hcap]
  . rcases hbad with hgt | h
    . rw [dF (by omega), dT hgt]
    . rw [dF (by omega), dF (by omega), dT h.2]
  . rw [dF (by omega), dF (by omega), dF (by omega), dF (by omega)]; dsimp only; rw [dT hneg]

/-- Universal Theorem 7: strict `"fmt "` / `"data"` structural ordering (`-4`):
    duplicate `"fmt "`, `"fmt "` after `"data"`, `"data"` before `"fmt "`, duplicate `"data"`,
    and missing `"fmt "` or `"data"` at `cur = riff_end` all fail closed with `-4`. -/
theorem wav_fmt_data_ordering_universal (buf mt : List Int) (cur riff_end end_ flags mch mr mf md mc chunks fmt_tag ch
    rate bits align data_off data_size nframes rem : Int) (hrem : rem >= 0) :
    (cur < riff_end -> rem > 0 -> chunks < mc -> 0 <= wav_checked_check_chunk_next_typed buf cur riff_end flags ->
      wav_checked_get_le32_typed buf cur = 544501094 -> (fmt_tag > 0 \/ data_off >= 0) ->
      wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch mr mf md mc chunks fmt_tag ch rate bits align
      data_off data_size nframes mt rem hrem = wav_checked_meta_fail_typed mt (-4)) /\
    (cur < riff_end -> rem > 0 -> chunks < mc -> 0 <= wav_checked_check_chunk_next_typed buf cur riff_end flags ->
      wav_checked_get_le32_typed buf cur = 1635017060 -> (fmt_tag <= 0 \/ data_off >= 0) ->
      wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch mr mf md mc chunks fmt_tag ch rate bits align
      data_off data_size nframes mt rem hrem = wav_checked_meta_fail_typed mt (-4)) /\
    (cur = riff_end -> (fmt_tag <= 0 \/ data_off < 0) -> wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags
      mch mr mf md mc chunks fmt_tag ch rate bits align data_off data_size nframes mt rem hrem
      = wav_checked_meta_fail_typed mt (-4)) := by
  refine And.intro (fun hlt hremp hcap hnext hfmt_id hbad => ?_) (And.intro
    (fun hlt hremp hcap hnext hdata_id hbad => ?_) (fun heq hmiss => ?_))
  all_goals unfold wav_checked_scan_chunks_loop_typed
  . rw [dF (by omega), dF (by omega), dF (by omega), dF (by omega)]; dsimp only
    rw [dF (by omega), dT hfmt_id, dT (by simp only [lB]; omega)]
  . rw [dF (by omega), dF (by omega), dF (by omega), dF (by omega)]; dsimp only
    rw [dF (by omega), dF (by omega), dT hdata_id, dT (by simp only [lB]; omega)]
  . rw [dT heq]; exact (wav_finish_scan_missing_and_trailing_universal riff_end end_ flags fmt_tag ch rate bits align
      data_off data_size nframes mt).1 hmiss

/-- Universal Theorem 8: exact specification of `wav-bits-valid?` (PCM `{8,16,24,32}`,
    IEEE_FLOAT `{32,64}`, all other tags `false`) and `wav-extensible-subtype` (exact 16-byte
    KSDATAFORMAT_SUBTYPE PCM/IEEE_FLOAT GUID check). -/
theorem wav_bits_valid_and_extensible_guid_universal (buf : List Int) (base_tag bits guid_off : Int) :
    (wav_checked_wav_bits_valid_p_typed 1 bits = true <-> bits = 8 \/ bits = 16 \/ bits = 24 \/ bits = 32) /\
    (wav_checked_wav_bits_valid_p_typed 3 bits = true <-> bits = 32 \/ bits = 64) /\
    (Ne base_tag 1 -> Ne base_tag 3 -> wav_checked_wav_bits_valid_p_typed base_tag bits = false) /\
    (wav_checked_check_span_typed (aU8VecLenTyped buf) guid_off 16 = false -> wav_checked_wav_extensible_subtype_typed
      buf guid_off = 0) /\
    (wav_checked_check_span_typed (aU8VecLenTyped buf) guid_off 16 = true ->
      let w0 := wav_checked_get_le32_typed buf guid_off
      let w1 := wav_checked_get_le32_typed buf (guid_off + 4)
      let w2 := wav_checked_get_le32_typed buf (guid_off + 8)
      let w3 := wav_checked_get_le32_typed buf (guid_off + 12)
      wav_checked_wav_extensible_subtype_typed buf guid_off = if w1 = 1048576 /\
      w2 = 2852126848 /\
      w3 = 1905997824 then if w0 = 1 then 1 else if w0 = 3 then 3 else 0 else 0) := by
  refine And.intro ?_ (And.intro ?_ (And.intro (fun h1 h3 => ?_) (And.intro (fun hbad => ?_) (fun hok => ?_))))
  . unfold wav_checked_wav_bits_valid_p_typed; rw [dT rfl]; simp only [lB]; omega
  . unfold wav_checked_wav_bits_valid_p_typed; rw [dF (by decide), dT rfl]; simp only [lB]
  . unfold wav_checked_wav_bits_valid_p_typed; rw [dF h1, dF h3]
  . unfold wav_checked_wav_extensible_subtype_typed; rw [dT (by simp only [hbad, lB])]
  . dsimp only; unfold wav_checked_wav_extensible_subtype_typed; rw [dF (by simp only [hok, lB])]
    simp only [dite_eq_ite, lB, and_assoc]

/-- Universal Theorem 9: exact format-tag validation (`-5`) for PCM (`tag = 1`), IEEE_FLOAT
    (`tag = 3`), unknown format tags (`tag not in {1, 3, 65534}`), and truncated `< 16 B` fmt. -/
theorem wav_fmt_format_tags_pcm_float_universal (buf : List Int) (off clen flags tag bits mch mr : Int) :
    ((tag = 1 \/ tag = 3) -> (wav_checked_check_fmt_format_typed buf off clen flags tag bits = true <-> (clen = 16 \/
      (clen = 18 /\ wav_checked_get_le16_typed buf (off + 16) = 0)) /\ wav_checked_wav_bits_valid_p_typed tag bits
      = true)) /\
    (Ne tag 1 -> Ne tag 3 -> Ne tag 65534 -> wav_checked_check_fmt_format_typed buf off clen flags tag bits = false) /\
    (clen < 16 -> wav_checked_check_fmt_core_typed buf off clen flags mch mr = -5) /\
    (clen >= 16 -> Ne (wav_checked_get_le16_typed buf off) 1 -> Ne (wav_checked_get_le16_typed buf off) 3 ->
      Ne (wav_checked_get_le16_typed buf off) 65534 -> wav_checked_check_fmt_core_typed buf off clen flags mch mr = -5)
      := by
  refine And.intro (fun htag => ?_) (And.intro (fun h1 h3 hext => ?_) (And.intro (fun hlt => ?_)
    (fun hge h1 h3 hext => ?_)))
  . unfold wav_checked_check_fmt_format_typed; rw [dT (by simp only [lB]; omega)]; simp only [dite_eq_ite, lB]
  . unfold wav_checked_check_fmt_format_typed; rw [dF (by simp only [lB]; omega), dF hext]
  . unfold wav_checked_check_fmt_core_typed; rw [dT hlt]
  . unfold wav_checked_check_fmt_core_typed; rw [dF (by omega)]; dsimp only
    rw [dT (by simp only [lB]; unfold wav_checked_check_fmt_format_typed; rw [dF (by simp only [lB]; omega), dF hext])]

/-- Universal Theorem 10: exact `WAVE_FORMAT_EXTENSIBLE` (`0xFFFE = 65534`) validation (`-5`):
    requires `FLAG-FORBID-EXTENSIBLE` (`bit 16`) unset, `ck_size = 40`, `cbSize = 22`,
    valid PCM/IEEE_FLOAT KSDATAFORMAT_SUBTYPE GUID matching `bits`, and
    `1 <= valid_bits <= bits`. -/
theorem wav_fmt_extensible_rules_universal (buf : List Int) (off clen flags bits : Int) :
    wav_checked_check_fmt_format_typed buf off clen flags 65534 bits = true <-> wav_checked_flag_set_p_typed flags 16
      = false /\
    clen = 40 /\
    wav_checked_get_le16_typed buf (off + 16) = 22 /\
    wav_checked_wav_bits_valid_p_typed (wav_checked_wav_extensible_subtype_typed buf (off + 24)) bits = true /\
    1 <= wav_checked_get_le16_typed buf (off + 18) /\
    wav_checked_get_le16_typed buf (off + 18) <= bits := by
  unfold wav_checked_check_fmt_format_typed; rw [dF (by decide), dT rfl]; simp only [dite_eq_ite, lB, and_assoc,
      ge_iff_le]

/-- Universal Theorem 11: `fmt` arithmetic consistency (`-6`) in `check-fmt-core`
    and `wav-parse-fmt-into`: `1 <= ch <= max_channels`, `1 <= rate <= max_rate`,
    exact `nBlockAlign == ch * (bits / 8)`, and exact `nAvgBytesPerSec == rate * block_align`. -/
theorem wav_fmt_cve_consistency_universal (buf mt : List Int) (off clen flags mch mr : Int) (hmt : 10 <= aI64VecLenTyped
    mt) :
    let tag := wav_checked_get_le16_typed buf off
    let ch := wav_checked_get_le16_typed buf (off + 2)
    let rate := wav_checked_get_le32_typed buf (off + 4)
    let avg := wav_checked_get_le32_typed buf (off + 8)
    let align := wav_checked_get_le16_typed buf (off + 12)
    let bits := wav_checked_get_le16_typed buf (off + 14)
    let exp_align := ch * wav_checked_div_pos_typed bits 8
    let exp_avg := rate * exp_align
    (clen >= 16 -> wav_checked_check_fmt_format_typed buf off clen flags tag bits = true ->
    wav_checked_check_fmt_core_typed buf off clen flags mch mr = if 1 <= ch /\ ch <= mch /\ 1 <= rate /\ rate <= mr /\
      align = exp_align /\ avg = exp_avg then 0 else -6) /\
    (wav_checked_check_span_typed (aU8VecLenTyped buf) off clen = true -> wav_checked_wav_flags_valid_p_typed flags
      = true -> 0 <= mch -> mch <= 64 -> 0 <= mr -> mr <= 768000 -> wav_checked_wav_parse_fmt_into_typed buf off clen
      flags mch mr mt =
        let rc := wav_checked_check_fmt_core_typed buf off clen flags mch mr
        if rc < 0 then wav_checked_meta_fail_typed mt rc else wav_checked_meta_write_typed mt (off + clen) tag ch rate
        bits align 0 0 0 0) := by
  dsimp only; refine And.intro (fun hcl hfmt => ?_) (fun hsp hfl hmch0 hmch1 hmr0 hmr1 => ?_)
  . unfold wav_checked_check_fmt_core_typed; rw [dF (by omega)]; dsimp only; rw [dF (by simp only [lB, hfmt])]
    split <;> split <;> (try simp only [lB] at *) <;> omega
  . unfold wav_checked_wav_parse_fmt_into_typed wav_checked_parse_fmt_core_typed
    rw [dF (by omega), dF (by simp only [lB, hsp, hfl]; omega)]; dsimp only; simp only [dite_eq_ite]

/-- Universal Theorem 12: exact `"data"` chunk alignment & bomb-cap specification (`-7`/`-8`):
    empty data without `FLAG-ALLOW-EMPTY-DATA` (`bit 4`) -> `-7`, `block_align <= 0` or
    `data_size % block_align != 0` -> `-7`, `data_size > max_data_bytes` or
    `num_frames = data_size / block_align > max_frames` -> `-8`, else exact `num_frames`. -/
theorem wav_data_alignment_and_bomb_caps_universal (ck_size flags block_align max_frames max_data_bytes : Int) :
    ((ck_size = 0 /\ wav_checked_flag_set_p_typed flags 4 = false) -> wav_checked_check_data_chunk_typed ck_size flags
      block_align max_frames max_data_bytes = -7) /\
    ((block_align <= 0 \/ Ne (wav_checked_mod_pos_typed ck_size block_align) 0) -> wav_checked_check_data_chunk_typed
      ck_size flags block_align max_frames max_data_bytes = -7) /\
    ((Ne ck_size 0 \/ wav_checked_flag_set_p_typed flags 4 = true) -> block_align > 0 -> wav_checked_mod_pos_typed
      ck_size block_align = 0 ->
      let nf := wav_checked_div_pos_typed ck_size block_align
      wav_checked_check_data_chunk_typed ck_size flags block_align max_frames max_data_bytes = if ck_size >
      max_data_bytes \/ nf > max_frames then -8 else nf) := by
  refine And.intro (fun h => ?_) (And.intro (fun hbad => ?_) (fun hne hba hmod => ?_))
  all_goals unfold wav_checked_check_data_chunk_typed
  . rw [dT (by simp only [lB]; exact h)]
  . by_cases he : (if _h : ck_size = 0 then !(wav_checked_flag_set_p_typed flags 4) else false) = true
    . rw [dT he]
    . rw [dF he, dT (by simp only [lB]; exact hbad)]
  . rw [dF (by simp only [lB]; rcases hne with h | h; omega; simp only [h, lB])]
    rw [dF (by simp only [lB]; omega)]; dsimp only; simp only [dite_eq_ite, lB]

/-- Universal Theorem 13: unknown auxiliary chunks in `scan-chunks-loop` are rejected with `-9`
    under `FLAG-STRICT-CHUNKS` (`bit 8`) and skipped safely (advancing to `next_pos` and
    incrementing `chunks`) otherwise. -/
theorem wav_unknown_aux_chunk_strict_vs_skip_universal (buf mt : List Int) (cur riff_end end_ flags mch mr mf md mc
    chunks fmt_tag ch rate bits align data_off data_size nframes rem : Int) (hrem : rem >= 0) (hlt : cur < riff_end)
      (hremp : rem > 0) (hcap : chunks < mc) (hnext : 0 <= wav_checked_check_chunk_next_typed buf cur riff_end flags)
      (hne_fmt : Ne (wav_checked_get_le32_typed buf cur) 544501094) (hne_data : Ne (wav_checked_get_le32_typed buf cur)
      1635017060) :
    (wav_checked_flag_set_p_typed flags 8 = true -> wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch
      mr mf md mc chunks fmt_tag ch rate bits align data_off data_size nframes mt rem hrem = wav_checked_meta_fail_typed
      mt (-9)) /\
    (wav_checked_flag_set_p_typed flags 8 = false -> wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch
      mr mf md mc chunks fmt_tag ch rate bits align data_off data_size nframes mt rem hrem
      = wav_checked_scan_chunks_loop_typed buf (wav_checked_check_chunk_next_typed buf cur riff_end flags) riff_end end_
      flags mch mr mf md mc (chunks + 1) fmt_tag ch rate bits align data_off data_size nframes mt (rem - 1) (by omega))
      := by
  constructor <;> intro hf8
  . unfold wav_checked_scan_chunks_loop_typed; rw [dF (by omega), dF (by omega), dF (by omega), dF (by omega)]
    dsimp only; rw [dF (by omega), dF hne_fmt, dF hne_data, dT hf8]
  . conv => lhs; rw [wav_checked_scan_chunks_loop_typed]
    rw [dF (by omega), dF (by omega), dF (by omega), dF (by omega)]; dsimp only
    rw [dF (by omega), dF hne_fmt, dF hne_data, dF (by simp only [hf8, lB])]

private theorem scan_chunks_loop_invariants
    (buf : List Int) (cur riff_end end_ flags mch mr mf md mc chunks fmt_tag ch rate bits align
      data_off data_size nframes : Int) (mt : List Int) (rem : Int) (hrem : rem >= 0)
    (hriff : 0 <= riff_end) :
    let res := wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch mr mf md mc
      chunks fmt_tag ch rate bits align data_off data_size nframes mt rem hrem
    aI64VecLenTyped res = aI64VecLenTyped mt /\
    (10 <= aI64VecLenTyped mt -> (forall mt2 : List Int, 10 <= aI64VecLenTyped mt2 ->
        let res2 := wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch mr mf md mc
          chunks fmt_tag ch rate bits align data_off data_size nframes mt2 rem hrem
        forall j : Int, 0 <= j -> j < 10 -> aI64VecRefTyped res j = aI64VecRefTyped res2 j) /\
      (wav_checked_wav_meta_rc_typed res < 0 -> forall j : Int, 1 <= j -> j < 10 -> aI64VecRefTyped res j = -1) /\
      (wav_checked_wav_meta_rc_typed res >= 0 -> wav_checked_wav_meta_rc_typed res = riff_end)) := by
  have hfail : forall (e : Int), e < 0 ->
      aI64VecLenTyped (wav_checked_meta_fail_typed mt e) = aI64VecLenTyped mt /\
      (10 <= aI64VecLenTyped mt -> (forall mt2 : List Int, 10 <= aI64VecLenTyped mt2 ->
          forall j : Int, 0 <= j -> j < 10 ->
            aI64VecRefTyped (wav_checked_meta_fail_typed mt e) j =
            aI64VecRefTyped (wav_checked_meta_fail_typed mt2 e) j) /\
        (wav_checked_wav_meta_rc_typed (wav_checked_meta_fail_typed mt e) < 0 -> forall j : Int, 1 <= j -> j < 10 ->
            aI64VecRefTyped (wav_checked_meta_fail_typed mt e) j = -1) /\
        (wav_checked_wav_meta_rc_typed (wav_checked_meta_fail_typed mt e) >= 0 ->
          wav_checked_wav_meta_rc_typed (wav_checked_meta_fail_typed mt e) = riff_end)) := by
    intro e he
    refine (And.intro (meta_write_len mt _ _ _ _ _ _ _ _ _ _) (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_)
        (And.intro ?_ ?_))))
    . unfold wav_checked_meta_fail_typed
      rw [meta_write_ref mt hm _ _ _ _ _ _ _ _ _ _ j hj0 hj10, meta_write_ref mt2 hm2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10]
    . intro _ j hj1 hj10
      exact ((wav_meta_undersized_and_reuse_hygiene_universal mt e 0 0 0 0 0 0 0 0 0 0).2.2.2.2.2.2 hm).2.2.1 j hj1 hj10
    . intro hge; rw [meta_fail_rc_typed mt e hm] at hge; omega
  fun_induction wav_checked_scan_chunks_loop_typed buf cur riff_end end_ flags mch mr mf md mc
    chunks fmt_tag ch rate bits align data_off data_size nframes mt rem hrem
  . -- cur = riff_end -> finish_scan
    dsimp only
    unfold wav_checked_finish_scan_typed
    split
    . rename_i h1; have hf := hfail (-4) (by omega)
      refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
          hm).2.2)))))
      unfold wav_checked_scan_chunks_loop_typed
      simp only [reduceDIte]; unfold wav_checked_finish_scan_typed; simp only [h1, reduceDIte]
      exact (hf.2 hm).1 mt2 hm2 j hj0 hj10
    . rename_i h1
      by_cases h2 : (if _h : riff_end < end_ then !(wav_checked_flag_set_p_typed flags 1) else false) = true
      . simp only [h2, reduceDIte]; have hf := hfail (-12) (by omega)
        refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
            hm).2.2)))))
        unfold wav_checked_scan_chunks_loop_typed
        simp only [reduceDIte]; unfold wav_checked_finish_scan_typed; simp only [h1, h2, reduceDIte]
        exact (hf.2 hm).1 mt2 hm2 j hj0 hj10
      . simp only [h2, Bool.false_eq_true, reduceDIte]
        refine (And.intro (meta_write_len mt _ _ _ _ _ _ _ _ _ _) (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_)
            (And.intro ?_ ?_))))
        . unfold wav_checked_scan_chunks_loop_typed; simp only [reduceDIte]; unfold wav_checked_finish_scan_typed
          simp only [h1, h2, Bool.false_eq_true, reduceDIte]
          rw [meta_write_ref mt hm _ _ _ _ _ _ _ _ _ _ j hj0 hj10,
              meta_write_ref mt2 hm2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10]
        . intro hlt; rw [meta_write_rc mt hm] at hlt; omega
        . intro _; exact meta_write_rc mt hm _ _ _ _ _ _ _ _ _ _
  . -- cur > riff_end -> meta_fail -3
    rename_i h1 h2
    have hf := hfail (-3) (by omega)
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    unfold wav_checked_scan_chunks_loop_typed; simp only [h1, h2, reduceDIte]
    exact (hf.2 hm).1 mt2 hm2 j hj0 hj10
  . -- rem <= 0 -> meta_fail -3
    rename_i h1 h2 h3
    have hf := hfail (-3) (by omega)
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    unfold wav_checked_scan_chunks_loop_typed; simp only [h1, h2, h3, reduceDIte]
    exact (hf.2 hm).1 mt2 hm2 j hj0 hj10
  . -- chunks >= max_chunks -> meta_fail -11
    rename_i h1 h2 h3 h4
    have hf := hfail (-11) (by omega)
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    unfold wav_checked_scan_chunks_loop_typed; simp only [h1, h2, h3, h4, reduceDIte]
    exact (hf.2 hm).1 mt2 hm2 j hj0 hj10
  . -- next_pos < 0 -> meta_fail next_pos
    rename_i hneg
    have hf := hfail _ hneg
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    have hgoal := (hf.2 hm).1 mt2 hm2 j hj0 hj10
    unfold wav_checked_scan_chunks_loop_typed; simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]
  . -- fmt ordering error -> meta_fail -4
    have hf := hfail (-4) (by omega)
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    have hgoal := (hf.2 hm).1 mt2 hm2 j hj0 hj10
    unfold wav_checked_scan_chunks_loop_typed; simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]
  . -- fmt check_fmt_core < 0 -> meta_fail rc
    rename_i hrc
    have hf := hfail _ hrc
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    have hgoal := (hf.2 hm).1 mt2 hm2 j hj0 hj10
    unfold wav_checked_scan_chunks_loop_typed; simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]
  . -- fmt recursive step
    rename_i ih
    refine (And.intro ih.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((ih.2 hm).2.1) ((ih.2
        hm).2.2)))))
    have hstep := (ih.2 hm).1 mt2 hm2 j hj0 hj10
    conv => rhs; arg 1; rw [wav_checked_scan_chunks_loop_typed]
    simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]
  . -- data ordering error -> meta_fail -4
    have hf := hfail (-4) (by omega)
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    have hgoal := (hf.2 hm).1 mt2 hm2 j hj0 hj10
    unfold wav_checked_scan_chunks_loop_typed; simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]
  . -- data check_data_chunk < 0 -> meta_fail nf
    rename_i hnf
    have hf := hfail _ hnf
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    have hgoal := (hf.2 hm).1 mt2 hm2 j hj0 hj10
    unfold wav_checked_scan_chunks_loop_typed; simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]
  . -- data recursive step
    rename_i ih
    refine (And.intro ih.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((ih.2 hm).2.1) ((ih.2
        hm).2.2)))))
    have hstep := (ih.2 hm).1 mt2 hm2 j hj0 hj10
    conv => rhs; arg 1; rw [wav_checked_scan_chunks_loop_typed]
    simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]
  . -- aux strict chunks -> meta_fail -9
    have hf := hfail (-9) (by omega)
    refine (And.intro hf.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hf.2 hm).2.1) ((hf.2
        hm).2.2)))))
    have hgoal := (hf.2 hm).1 mt2 hm2 j hj0 hj10
    unfold wav_checked_scan_chunks_loop_typed; simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]
  . -- aux skip recursive step
    rename_i ih
    refine (And.intro ih.1 (fun hm => (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((ih.2 hm).2.1) ((ih.2
        hm).2.2)))))
    have hstep := (ih.2 hm).1 mt2 hm2 j hj0 hj10
    conv => rhs; arg 1; rw [wav_checked_scan_chunks_loop_typed]
    simp_all +zetaDelta only [Bool.false_eq_true, reduceDIte]

/-- Universal Theorem 14: end-to-end `wav-validate-into` error-clearing and reuse-hygiene
    invariant across ALL inputs and ALL full-size metadata buffers (`len >= 10`):
    length is always preserved, all 10 output slots are independent of stale input contents,
    every error (`rc < 0`) clears slots `1..9` to `-1`, and every non-negative `rc` satisfies
    `rc >= 12` (so `rc >= 0` iff `rc > 0`). -/
theorem wav_validate_into_error_hygiene_universal (buf mt : List Int) (pos end_ flags mch mr mf md mc : Int) (hmt : 10
    <= aI64VecLenTyped mt) :
    let res := wav_checked_wav_validate_into_typed buf pos end_ flags mch mr mf md mc mt
    aI64VecLenTyped res = aI64VecLenTyped mt /\
    (forall mt2 : List Int, 10 <= aI64VecLenTyped mt2 ->
      let res2 := wav_checked_wav_validate_into_typed buf pos end_ flags mch mr mf md mc mt2
      forall j : Int, 0 <= j -> j < 10 -> aI64VecRefTyped res j = aI64VecRefTyped res2 j) /\
      (wav_checked_wav_meta_rc_typed res < 0 -> forall j : Int, 1 <= j -> j < 10 -> aI64VecRefTyped res j = -1) /\
      (wav_checked_wav_meta_rc_typed res >= 0 -> wav_checked_wav_meta_rc_typed res >= 12) := by
  dsimp only
  unfold wav_checked_wav_validate_into_typed
  simp only [show Not (aI64VecLenTyped mt < 10) by omega, reduceDIte]
  by_cases hbad : (if _h : (!wav_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_) = true then true
    else if _h : (!wav_checked_wav_flags_valid_p_typed flags) = true then true
    else if _h : mch < 0 then true
    else if _h : mch > 64 then true
    else if _h : mr < 0 then true
    else if _h : mr > 768000 then true
    else if _h : mf < 0 then true
    else if _h : md < 0 then true
    else decide (mc < 0)) = true
  . simp only [hbad, reduceDIte]
    refine (And.intro (meta_write_len mt _ _ _ _ _ _ _ _ _ _) (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ?_
        ?_)))
    . simp only [show Not (aI64VecLenTyped mt2 < 10) by omega, hbad, reduceDIte]; unfold wav_checked_meta_fail_typed
      rw [meta_write_ref mt hmt _ _ _ _ _ _ _ _ _ _ j hj0 hj10, meta_write_ref mt2 hm2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10]
    . intro _ j hj1 hj10
      exact ((wav_meta_undersized_and_reuse_hygiene_universal mt _ 0 0 0 0 0 0 0 0 0 0).2.2.2.2.2.2
          hmt).2.2.1 j hj1 hj10
    . intro hge; rw [meta_fail_rc_typed mt _ hmt] at hge; omega
  . simp only [hbad, reduceDIte]; cases hriff : wav_checked_wav_has_riff_wave_p_typed buf pos end_
    . simp only [Bool.not_false, reduceDIte]
      refine (And.intro (meta_write_len mt _ _ _ _ _ _ _ _ _ _) (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ?_
          ?_)))
      . simp only [show Not (aI64VecLenTyped mt2 < 10) by omega, hbad, hriff, Bool.not_false,
                   Bool.false_eq_true, reduceDIte]
        unfold wav_checked_meta_fail_typed
        rw [meta_write_ref mt hmt _ _ _ _ _ _ _ _ _ _ j hj0 hj10, meta_write_ref mt2 hm2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10]
      . intro _ j hj1 hj10
        exact ((wav_meta_undersized_and_reuse_hygiene_universal mt _ 0 0 0 0 0 0 0 0 0 0).2.2.2.2.2.2
            hmt).2.2.1 j hj1 hj10
      . intro hge; simp only [Bool.false_eq_true, reduceDIte] at hge; rw [meta_fail_rc_typed mt _ hmt] at hge; omega
    . simp only [Bool.not_true, Bool.false_eq_true, reduceDIte]
      have hpos_rsize : 0 <= pos /\ 4 <= wav_checked_get_le32_typed buf (pos + 4) := by
        unfold wav_checked_wav_has_riff_wave_p_typed wav_checked_check_bounds_typed at hriff; dsimp only at hriff
        simp only [lB] at hriff; omega
      unfold wav_checked_scan_chunks_start_typed
      have hp0_ok : ((decide (pos + 12 < 0)) || (decide (pos + 12 > pos + 8 + wav_checked_get_le32_typed buf (pos +
          4))))
        = false := by simp only [lB]; omega
      simp only [hp0_ok, Bool.false_eq_true, reduceDIte]
      have hinv := scan_chunks_loop_invariants buf (pos + 12)
        (pos + 8 + wav_checked_get_le32_typed buf (pos + 4)) end_ flags mch mr mf md mc
        0 0 0 0 0 0 (-1) 0 0 mt (pos + 8 + wav_checked_get_le32_typed buf (pos + 4) - (pos + 12) + 1)
        (by omega) (by omega)
      refine (And.intro hinv.1 (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro ((hinv.2 hmt).2.1) (fun hge =>
          ?_))))
      . simp only [show Not (aI64VecLenTyped mt2 < 10) by omega, hbad, hriff, Bool.not_true,
                   Bool.false_eq_true, wav_checked_scan_chunks_start_typed, hp0_ok, reduceDIte]
        exact (hinv.2 hmt).1 mt2 hm2 j hj0 hj10
      . have heq := (hinv.2 hmt).2.2 hge; omega

/-- Universal Theorem 15: exact agreement between `wav-valid?`, `wav-validate`, and
    `wav-validate-into` for any full-size `meta` (`len >= 10`), and exact equivalence
    `wav-valid? = true <-> rc >= 0` (`<-> rc > 0`). -/
theorem wav_valid_iff_rc_nonneg_universal
    (buf mt : List Int) (pos end_ flags mch mr mf md mc : Int)
    (hmt : 10 <= aI64VecLenTyped mt) :
    let rc_into := wav_checked_wav_meta_rc_typed
      (wav_checked_wav_validate_into_typed buf pos end_ flags mch mr mf md mc mt)
    let rc := wav_checked_wav_validate_typed buf pos end_ flags mch mr mf md mc
    rc_into = rc /\
    (wav_checked_wav_valid_p_typed buf pos end_ flags mch mr mf md mc = true <-> rc > 0) /\
    (wav_checked_wav_valid_p_typed buf pos end_ flags mch mr mf md mc = true <-> rc >= 0) /\
    (wav_checked_wav_valid_p_typed buf pos end_ flags mch mr mf md mc = true <-> rc_into >= 0) := by
  dsimp only
  have hnew_len : 10 <= aI64VecLenTyped wav_checked_wav_meta_new_typed := by decide
  have hinv := wav_validate_into_error_hygiene_universal buf mt pos end_ flags mch mr mf md mc hmt
  have hinv_new := wav_validate_into_error_hygiene_universal buf _ pos end_ flags mch mr mf md mc hnew_len
  have hrc_eq : wav_checked_wav_meta_rc_typed (wav_checked_wav_validate_into_typed buf pos end_ flags mch mr mf md mc
      mt) = wav_checked_wav_validate_typed buf pos end_ flags mch mr mf md mc := by
    unfold wav_checked_wav_validate_typed wav_checked_wav_meta_rc_typed wav_checked_get_i64_typed
    rw [hinv.1, hinv_new.1, dF (by omega), dT (by simp only [lB]; omega), dF (by omega), dT (by simp only [lB]; omega)]
    exact hinv.2.1 _ hnew_len 0 (by omega) (by omega)
  have hgt_iff : wav_checked_wav_valid_p_typed buf pos end_ flags mch mr mf md mc = true <->
      wav_checked_wav_validate_typed buf pos end_ flags mch mr mf md mc > 0 := by
    unfold wav_checked_wav_valid_p_typed; simp only [decide_eq_true_eq]
  have hge_iff : wav_checked_wav_validate_typed buf pos end_ flags mch mr mf md mc > 0 <->
      wav_checked_wav_validate_typed buf pos end_ flags mch mr mf md mc >= 0 :=
    Iff.intro (fun h => by omega) (fun h => by have h12 := hinv_new.2.2.2 h; omega)
  exact And.intro hrc_eq (And.intro hgt_iff (And.intro (hgt_iff.trans hge_iff)
    (by rw [hrc_eq]; exact hgt_iff.trans hge_iff)))

/-- Universal Theorem 16: exact specification of `wav-encode-pcm16-size` (overflow-free u32
    `riff_size` check) and `wav-encode-pcm16-check` (`-1` on invalid args/src, `-10` on
    undersized `dst`, exact `total >= 44` otherwise). -/
theorem wav_encode_pcm16_size_and_check_universal (channels rate nframes src_len src_off dst_len dst_off : Int) :
    (wav_checked_wav_encode_pcm16_size_typed channels nframes = if channels < 1 \/ channels > 64 \/ nframes < 0 \/
      nframes > wav_checked_div_pos_typed 4294967259 (channels * 2) then -1 else 44 + nframes * (channels * 2)) /\
    (let total := wav_checked_wav_encode_pcm16_size_typed channels nframes
     ((total < 0 \/ rate < 1 \/ rate > 768000 \/ src_len < 0 \/ src_off < 0 \/ src_off > src_len \/ dst_len < 0 \/
     dst_off < 0 \/ dst_off > dst_len \/ total - 44 > src_len - src_off) -> wav_checked_wav_encode_pcm16_check_typed
       channels rate nframes src_len src_off dst_len dst_off = -1) /\
     (total >= 0 -> 1 <= rate -> rate <= 768000 -> 0 <= src_len -> 0 <= src_off -> src_off <= src_len -> 0 <= dst_len ->
       0 <= dst_off -> dst_off <= dst_len -> total - 44 <= src_len - src_off -> wav_checked_wav_encode_pcm16_check_typed
       channels rate nframes src_len src_off dst_len dst_off = if total > dst_len - dst_off then -10 else total)) := by
  refine And.intro ?_ (And.intro (fun hbad => ?_) (fun htot hr1 hr2 hsl hso hsol hdl hdo hdol hsrc => ?_))
  . unfold wav_checked_wav_encode_pcm16_size_typed; simp only [dite_eq_ite, lB, or_assoc]; repeat' split
    all_goals omega
  all_goals unfold wav_checked_wav_encode_pcm16_check_typed; dsimp only
  . split; . rfl
    rename_i h; simp only [lB] at h; rw [dT (by omega)]
  . rw [dF (by simp only [lB]; omega), dF (by omega)]; simp only [dite_eq_ite]

/-- Universal Theorem 17: `wav-encode-pcm16-into` leaves `dst` completely untouched on EVERY
    invalid-argument (`-1`) or destination-capacity (`-10`) error, and always preserves
    `aU8VecLenTyped dst`. -/
theorem wav_encode_pcm16_error_leaves_dst_untouched_universal (channels rate nframes : Int) (src : List Int) (src_off :
    Int) (dst : List Int) (dst_off : Int) :
    (wav_checked_wav_encode_pcm16_check_typed channels rate nframes (aU8VecLenTyped src) src_off (aU8VecLenTyped dst)
      dst_off < 0 -> wav_checked_wav_encode_pcm16_into_typed channels rate nframes src src_off dst dst_off = dst) /\
    aU8VecLenTyped (wav_checked_wav_encode_pcm16_into_typed channels rate nframes src src_off dst dst_off)
      = aU8VecLenTyped dst := by
  refine And.intro (fun herr => ?_) ?_ <;> unfold wav_checked_wav_encode_pcm16_into_typed <;> dsimp only
  . rw [dT (by omega)]
  . split
    . rfl
    . rw [copy_pcm_loop_len, write_pcm16_header_len]

/-- Universal Theorem 18: `wav-err-msg` returns a non-empty diagnostic message for every error
    code `-1..-12` and for the fallback branch. -/
theorem wav_err_msg_nonempty_universal (r : Int) :
    (wav_checked_wav_err_msg_typed r).length > 0 /\
    (r = -1 \/ r = -2 \/ r = -3 \/ r = -4 \/ r = -5 \/ r = -6 \/ r = -7 \/ r = -8 \/ r = -9 \/ r = -10 \/ r = -11 \/ r
      = -12 -> Ne (wav_checked_wav_err_msg_typed r) (wav_checked_wav_err_msg_typed 0)) := by
  refine And.intro ?_ (fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> decide)
  by_cases h : r = -1 \/ r = -2 \/ r = -3 \/ r = -4 \/ r = -5 \/ r = -6 \/ r = -7 \/ r = -8 \/ r = -9 \/ r = -10 \/
    r = -11 \/ r = -12
  . rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  . unfold wav_checked_wav_err_msg_typed; repeat rw [dF (by omega)]
    decide

/-! ## Section 3: Concrete End-to-End Witness Theorems (Theorems 19..22, `Classical.choose` Buffers) -/

private theorem sparseBuf_exists (n : Nat) (f : Nat -> Int) :
    exists l : List Int, l.length = n /\ forall j : Nat, j < n -> l[j]? = some (f j) :=
  Exists.intro ((List.range n).map f) (And.intro (by rw [List.length_map, List.length_range])
    (fun j hj => by rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]))

private noncomputable def sparseBuf (n : Nat) (f : Nat -> Int) : List Int :=
  Classical.choose (sparseBuf_exists n f)

private theorem sparseBuf_len (n : Nat) (f : Nat -> Int) :
    aU8VecLenTyped (sparseBuf n f) = (n : Int) := by
  unfold aU8VecLenTyped sparseBuf
  rw [(Classical.choose_spec (sparseBuf_exists n f)).1]; rfl

private theorem sparseBuf_get (n : Nat) (f : Nat -> Int) (j : Int) (hj0 : 0 <= j) (hj1 : j < (n : Int)) (hf0 : 0 <= f
    j.toNat) (hf1 : f j.toNat < 256) :
    wav_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  unfold wav_checked_get_u8_typed sparseBuf aU8VecLenTyped aU8VecRefTyped aU8Wrap
  have hspec := Classical.choose_spec (sparseBuf_exists n f); rw [hspec.1]; have hlt : j.toNat < n := by omega
  rw [dT (by simp only [lB, Int.ofNat_eq_natCast]; omega)]
  simp only [show Not (j < 0) by omega, reduceIte, hspec.2 j.toNat hlt, Option.getD_some]; omega

private theorem sparseBuf_getN (n : Nat) (f : Nat -> Int) (q : Nat) (hq : q < n) (hf : 0 <= f q /\ f q < 256) :
    wav_checked_get_u8_typed (sparseBuf n f) (q : Int) = f q := by
  have h := sparseBuf_get n f q (by omega) (by omega) (by rw [Int.toNat_natCast]; exact hf.1)
    (by rw [Int.toNat_natCast]; exact hf.2)
  rwa [Int.toNat_natCast] at h

private theorem sparseBuf_get_le16 (n : Nat) (f : Nat -> Int) (p : Nat) (hp : p + 2 <= n) (hf0 : 0 <= f p /\ f p < 256)
    (hf1 : 0 <= f (p + 1) /\ f (p + 1) < 256) :
    wav_checked_get_le16_typed (sparseBuf n f) (p : Int) = f p + f (p + 1) * 256 := by
  unfold wav_checked_get_le16_typed
  rw [show (p : Int) + 1 = ((p + 1 : Nat) : Int) by omega, sparseBuf_getN n f p (by omega) hf0,
    sparseBuf_getN n f (p + 1) (by omega) hf1]

private theorem sparseBuf_get_le32 (n : Nat) (f : Nat -> Int) (p : Nat) (hp : p + 4 <= n) (hf0 : 0 <= f p /\ f p < 256)
    (hf1 : 0 <= f (p + 1) /\ f (p + 1) < 256) (hf2 : 0 <= f (p + 2) /\ f (p + 2) < 256) (hf3 : 0 <= f (p + 3) /\ f (p +
      3) < 256) :
    wav_checked_get_le32_typed (sparseBuf n f) (p : Int) = (f p + f (p + 1) * 256) + (f (p + 2) * 65536 + f (p + 3) *
      16777216) := by
  unfold wav_checked_get_le32_typed
  rw [show (p : Int) + 1 = ((p + 1 : Nat) : Int) by omega, show (p : Int) + 2 = ((p + 2 : Nat) : Int) by omega,
    show (p : Int) + 3 = ((p + 3 : Nat) : Int) by omega, sparseBuf_getN n f p (by omega) hf0, sparseBuf_getN n f
    (p + 1) (by omega) hf1, sparseBuf_getN n f (p + 2) (by omega) hf2, sparseBuf_getN n f (p + 3) (by omega) hf3]

private theorem dirtyMeta_exists :
    exists l : List Int, l.length = 10 /\ forall j : Nat, j < 10 -> l[j]? = some 170 :=
  sparseBuf_exists 10 (fun _ => 170)

private noncomputable def dirtyMeta : List Int :=
  Classical.choose dirtyMeta_exists

private theorem dirtyMeta_len : aI64VecLenTyped dirtyMeta = 10 := by
  unfold aI64VecLenTyped dirtyMeta; rw [(Classical.choose_spec dirtyMeta_exists).1]; rfl

private theorem get_le16_put_le16_same (xs : List Int) (p v : Int) (hp0 : 0 <= p) (hp1 : p + 2 <= aU8VecLenTyped xs)
    (hv0 : 0 <= v) (hv1 : v < 65536) (hbyte : aFxAndInt v 255 + aFxAndInt (aFxShrInt v 8) 255 * 256 = v) :
    wav_checked_get_le16_typed (wav_checked_put_le16_typed xs p v) p = v := by
  unfold wav_checked_get_le16_typed wav_checked_put_le16_typed
  have hb0 := aFxAndInt_255_bounds v; have hb1 := aFxAndInt_255_bounds (aFxShrInt v 8)
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_same _ _ _ (by omega) (by omega) hb0.1 hb0.2,
    get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len]; omega) hb1.1 hb1.2]; exact hbyte

private theorem get_le32_put_le32_same (xs : List Int) (p v : Int) (hp0 : 0 <= p) (hp1 : p + 4 <= aU8VecLenTyped xs)
    (hbyte : aFxAndInt v 255 + aFxAndInt (aFxShrInt v 8) 255 * 256 + (aFxAndInt (aFxShrInt v 16) 255 * 65536 + aFxAndInt
      (aFxShrInt v 24) 255 * 16777216) = v) :
    wav_checked_get_le32_typed (wav_checked_put_le32_typed xs p v) p = v := by
  unfold wav_checked_get_le32_typed wav_checked_put_le32_typed
  have hb0 := aFxAndInt_255_bounds v; have hb1 := aFxAndInt_255_bounds (aFxShrInt v 8)
  have hb2 := aFxAndInt_255_bounds (aFxShrInt v 16); have hb3 := aFxAndInt_255_bounds (aFxShrInt v 24)
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
    get_u8_put_u8_same _ _ _ (by omega) (by omega) hb0.1 hb0.2, get_u8_put_u8_ne _ _ _ _ (by omega),
    get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len]; omega) hb1.1 hb1.2,
    get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len]; omega)
    hb2.1 hb2.2, get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len, put_u8_len]; omega) hb3.1 hb3.2]
  exact hbyte

private theorem get_le16_put_le16_disjoint (xs : List Int) (p q v : Int) (h : q + 2 <= p \/ p + 2 <= q) :
    wav_checked_get_le16_typed (wav_checked_put_le16_typed xs p v) q = wav_checked_get_le16_typed xs q := by
  unfold wav_checked_get_le16_typed; repeat rw [get_u8_put_le16_disjoint _ _ _ _ (by omega)]

private theorem get_le16_put_le32_disjoint (xs : List Int) (p q v : Int) (h : q + 2 <= p \/ p + 4 <= q) :
    wav_checked_get_le16_typed (wav_checked_put_le32_typed xs p v) q = wav_checked_get_le16_typed xs q := by
  unfold wav_checked_get_le16_typed; repeat rw [get_u8_put_le32_disjoint _ _ _ _ (by omega)]

private theorem get_le32_put_le16_disjoint (xs : List Int) (p q v : Int) (h : q + 4 <= p \/ p + 2 <= q) :
    wav_checked_get_le32_typed (wav_checked_put_le16_typed xs p v) q = wav_checked_get_le32_typed xs q := by
  unfold wav_checked_get_le32_typed; repeat rw [get_u8_put_le16_disjoint _ _ _ _ (by omega)]

private theorem get_le32_put_le32_disjoint (xs : List Int) (p q v : Int) (h : q + 4 <= p \/ p + 4 <= q) :
    wav_checked_get_le32_typed (wav_checked_put_le32_typed xs p v) q = wav_checked_get_le32_typed xs q := by
  unfold wav_checked_get_le32_typed; repeat rw [get_u8_put_le32_disjoint _ _ _ _ (by omega)]

private theorem get_le16_copy_pcm_loop_lt (dst : List Int) (dp : Int) (src : List Int) (sp rem q : Int)
    (hrem : rem >= 0) (hq : q + 2 <= dp) :
    wav_checked_get_le16_typed (wav_checked_copy_pcm_loop_typed dst dp src sp rem hrem) q =
      wav_checked_get_le16_typed dst q := by
  unfold wav_checked_get_le16_typed; repeat rw [get_u8_copy_pcm_loop_lt _ _ _ _ _ _ hrem (by omega)]

private theorem get_le32_copy_pcm_loop_lt (dst : List Int) (dp : Int) (src : List Int) (sp rem q : Int)
    (hrem : rem >= 0) (hq : q + 4 <= dp) :
    wav_checked_get_le32_typed (wav_checked_copy_pcm_loop_typed dst dp src sp rem hrem) q =
      wav_checked_get_le32_typed dst q := by
  unfold wav_checked_get_le32_typed; repeat rw [get_u8_copy_pcm_loop_lt _ _ _ _ _ _ hrem (by omega)]

private theorem validate_into_unfold_ok (buf mt : List Int) (pos end_ flags mch mr mf md mc : Int) (hmt : 10 <=
    aI64VecLenTyped mt) (hcb : wav_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_ = true) (hfl :
      wav_checked_wav_flags_valid_p_typed flags = true) (hmch0 : 0 <= mch) (hmch1 : mch <= 64) (hmr0 : 0 <= mr) (hmr1 :
      mr <= 768000) (hmf : 0 <= mf) (hmd : 0 <= md) (hmc : 0 <= mc) (hriff : wav_checked_wav_has_riff_wave_p_typed buf
      pos end_ = true) :
    wav_checked_wav_validate_into_typed buf pos end_ flags mch mr mf md mc mt = wav_checked_scan_chunks_start_typed buf
      (pos + 12) (pos + 8 + wav_checked_get_le32_typed buf (pos + 4)) end_ flags mch mr mf md mc mt := by
  unfold wav_checked_wav_validate_into_typed
  simp only [show Not (aI64VecLenTyped mt < 10) by omega, hcb, hfl, Bool.not_true,
             Bool.false_eq_true, show Not (mch < 0) by omega, show Not (mch > 64) by omega,
             show Not (mr < 0) by omega, show Not (mr > 768000) by omega,
             show Not (mf < 0) by omega, show Not (md < 0) by omega,
             show Not (mc < 0) by omega, decide_false, hriff, reduceDIte]

private noncomputable def witnessSrcPcm16 : List Int :=
  sparseBuf 4 (fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4)

private noncomputable def witnessDst48 : List Int :=
  sparseBuf 48 (fun _ => 170)

/-- Witness Theorem 19: canonical `wav-encode-pcm16-into` (1 ch, 44100 Hz, 2 frames -> 48 B)
    round-trips through `wav-validate-into` with `rc = 48`, exact 10-slot metadata
    `[48, 1, 1, 44100, 16, 2, 44, 4, 2, 48]` over a `0xAA`-dirtied `meta`, and `wav-valid? = true`. -/
theorem witness_encode_pcm16_roundtrip :
    let enc := wav_checked_wav_encode_pcm16_into_typed 1 44100 2 witnessSrcPcm16 0 witnessDst48 0
    let res := wav_checked_wav_validate_into_typed enc 0 48 0 64 768000 1000 10000 16 dirtyMeta
    wav_checked_wav_encode_pcm16_check_typed 1 44100 2
      (aU8VecLenTyped witnessSrcPcm16) 0 (aU8VecLenTyped witnessDst48) 0 = 48 /\
    aU8VecLenTyped enc = 48 /\
    wav_checked_wav_meta_rc_typed res = 48 /\
    aI64VecRefTyped res 0 = 48 /\
    aI64VecRefTyped res 1 = 1 /\
    aI64VecRefTyped res 2 = 1 /\
    aI64VecRefTyped res 3 = 44100 /\
    aI64VecRefTyped res 4 = 16 /\
    aI64VecRefTyped res 5 = 2 /\
    aI64VecRefTyped res 6 = 44 /\
    aI64VecRefTyped res 7 = 4 /\
    aI64VecRefTyped res 8 = 2 /\
    aI64VecRefTyped res 9 = 48 /\
    wav_checked_wav_valid_p_typed enc 0 48 0 64 768000 1000 10000 16 = true := by
  dsimp only
  have hsrc_len : aU8VecLenTyped witnessSrcPcm16 = 4 := sparseBuf_len 4 _
  have hdst_len : aU8VecLenTyped witnessDst48 = 48 := sparseBuf_len 48 _
  have hchk : wav_checked_wav_encode_pcm16_check_typed 1 44100 2 (aU8VecLenTyped witnessSrcPcm16) 0
      (aU8VecLenTyped witnessDst48) 0 = 48 := by
    unfold wav_checked_wav_encode_pcm16_check_typed; rw [hsrc_len, hdst_len]; decide
  have henc_eq : wav_checked_wav_encode_pcm16_into_typed 1 44100 2 witnessSrcPcm16 0 witnessDst48 0 =
      wav_checked_copy_pcm_loop_typed (wav_checked_write_pcm16_header_typed witnessDst48 0 1 44100 4) 44
        witnessSrcPcm16 0 4 (by omega) := by
    unfold wav_checked_wav_encode_pcm16_into_typed; simp only [hchk]; rw [dF (by omega)]; rfl
  generalize wav_checked_wav_encode_pcm16_into_typed 1 44100 2 witnessSrcPcm16 0 witnessDst48 0 = enc at henc_eq |-
  have henc_len : aU8VecLenTyped enc = 48 := by
    rw [henc_eq, copy_pcm_loop_len, write_pcm16_header_len, hdst_len]
  have hh : wav_checked_get_le32_typed enc 0 = 1179011410 /\ wav_checked_get_le32_typed enc 4 = 40 /\
      wav_checked_get_le32_typed enc 8 = 1163280727 /\ wav_checked_get_le32_typed enc 12 = 544501094 /\
      wav_checked_get_le32_typed enc 16 = 16 /\ wav_checked_get_le16_typed enc 20 = 1 /\
      wav_checked_get_le16_typed enc 22 = 1 /\ wav_checked_get_le32_typed enc 24 = 44100 /\
      wav_checked_get_le32_typed enc 28 = 88200 /\ wav_checked_get_le16_typed enc 32 = 2 /\
      wav_checked_get_le16_typed enc 34 = 16 /\ wav_checked_get_le32_typed enc 36 = 1635017060 /\
      wav_checked_get_le32_typed enc 40 = 4 := by
    rw [henc_eq]; repeat' apply And.intro
    all_goals first | rw [get_le32_copy_pcm_loop_lt _ _ _ _ _ _ _ (by omega)]
                    | rw [get_le16_copy_pcm_loop_lt _ _ _ _ _ _ _ (by omega)]
    all_goals unfold wav_checked_write_pcm16_header_typed; simp only [Int.zero_add]
    all_goals repeat (first | rw [get_le32_put_le32_disjoint _ _ _ _ (by omega)]
                            | rw [get_le32_put_le16_disjoint _ _ _ _ (by omega)]
                            | rw [get_le16_put_le32_disjoint _ _ _ _ (by omega)]
                            | rw [get_le16_put_le16_disjoint _ _ _ _ (by omega)])
    all_goals first | rw [get_le32_put_le32_same _ _ _ (by omega) ?_ (by decide)]
                    | rw [get_le16_put_le16_same _ _ _ (by omega) ?_ (by omega) (by omega) (by decide)]
    all_goals (try simp only [put_le32_len, put_le16_len, hdst_len]); omega
  have hres : wav_checked_wav_validate_into_typed enc 0 48 0 64 768000 1000 10000 16 dirtyMeta =
      wav_checked_meta_write_typed dirtyMeta 48 1 1 44100 16 2 44 4 2 48 := by
    have hriff : wav_checked_wav_has_riff_wave_p_typed enc 0 48 = true := by
      unfold wav_checked_wav_has_riff_wave_p_typed
      simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
          henc_len, hh]; decide
    have hnext1 : wav_checked_check_chunk_next_typed enc 12 48 0 = 36 := by
      unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hfmt1 : wav_checked_check_fmt_core_typed enc 20 16 0 64 768000 = 0 := by
      unfold wav_checked_check_fmt_core_typed wav_checked_check_fmt_format_typed
      simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
          hh]; rfl
    have hnext2 : wav_checked_check_chunk_next_typed enc 36 48 0 = 48 := by
      unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hdata2 : wav_checked_check_data_chunk_typed 4 0 2 1000 10000 = 2 := by decide
    rw [validate_into_unfold_ok enc dirtyMeta 0 48 0 64 768000 1000 10000 16
          (by rw [dirtyMeta_len]; omega) (by rw [henc_len]; decide) (by decide)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hriff]
    unfold wav_checked_scan_chunks_start_typed; unfold wav_checked_scan_chunks_loop_typed
    unfold wav_checked_scan_chunks_loop_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
        Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh, hnext1, hfmt1, hnext2, hdata2, reduceDIte]
    unfold wav_checked_scan_chunks_loop_typed wav_checked_finish_scan_typed; simp only [Int.reduceAdd, Int.reduceSub,
        Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, reduceDIte]
  have hge10 : 10 <= aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  have hrc : wav_checked_wav_meta_rc_typed
      (wav_checked_wav_validate_into_typed enc 0 48 0 64 768000 1000 10000 16 dirtyMeta) = 48 := by
    rw [hres]; exact meta_write_rc dirtyMeta hge10 48 1 1 44100 16 2 44 4 2 48
  have hvalid : wav_checked_wav_valid_p_typed enc 0 48 0 64 768000 1000 10000 16 = true := by
    have hiff := (wav_valid_iff_rc_nonneg_universal enc dirtyMeta 0 48 0 64 768000 1000 10000 16 hge10).2.2.2
    exact hiff.mpr (by rw [hrc]; omega)
  refine (And.intro hchk (And.intro henc_len (And.intro hrc (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ hvalid)))))))))))))
  all_goals
    rw [hres, meta_write_ref dirtyMeta hge10 48 1 1 44100 16 2 44 4 2 48 _ (by omega) (by omega)]
    rfl

private def ieeeFloat32Byte (i : Nat) : Int :=
  match i with
  | 0 => 82  | 1 => 73  | 2 => 70  | 3 => 70   -- "RIFF"
  | 4 => 44  | 5 => 0   | 6 => 0   | 7 => 0    -- riff_size = 44
  | 8 => 87  | 9 => 65  | 10 => 86 | 11 => 69  -- "WAVE"
  | 12 => 102 | 13 => 109 | 14 => 116 | 15 => 32 -- "fmt "
  | 16 => 16 | 17 => 0  | 18 => 0  | 19 => 0   -- ck_size = 16
  | 20 => 3  | 21 => 0                         -- IEEE_FLOAT (3)
  | 22 => 2  | 23 => 0                         -- 2 channels
  | 24 => 128 | 25 => 187 | 26 => 0 | 27 => 0  -- 48000 Hz
  | 28 => 0  | 29 => 220 | 30 => 5 | 31 => 0   -- 384000 B/s
  | 32 => 8  | 33 => 0                         -- block_align = 8
  | 34 => 32 | 35 => 0                         -- 32 bits
  | 36 => 100 | 37 => 97 | 38 => 116 | 39 => 97 -- "data"
  | 40 => 8  | 41 => 0  | 42 => 0  | 43 => 0   -- data_size = 8 (1 frame)
  | _ => 0

private noncomputable def witnessIeeeFloat32Buf : List Int :=
  sparseBuf 52 ieeeFloat32Byte

/-- Witness Theorem 20: valid IEEE_FLOAT 32-bit stereo 48000 Hz WAV (52 B) is accepted by
    `wav-validate-into` with `rc = 52`, exact 10-slot metadata
    `[52, 3, 2, 48000, 32, 8, 44, 8, 1, 52]`, and `wav-valid? = true`. -/
theorem witness_ieee_float32_accepted :
    let res := wav_checked_wav_validate_into_typed witnessIeeeFloat32Buf 0 52 0 64 768000 1000 10000 16 dirtyMeta
    wav_checked_wav_meta_rc_typed res = 52 /\
    aI64VecRefTyped res 0 = 52 /\
    aI64VecRefTyped res 1 = 3 /\
    aI64VecRefTyped res 2 = 2 /\
    aI64VecRefTyped res 3 = 48000 /\
    aI64VecRefTyped res 4 = 32 /\
    aI64VecRefTyped res 5 = 8 /\
    aI64VecRefTyped res 6 = 44 /\
    aI64VecRefTyped res 7 = 8 /\
    aI64VecRefTyped res 8 = 1 /\
    aI64VecRefTyped res 9 = 52 /\
    wav_checked_wav_valid_p_typed witnessIeeeFloat32Buf 0 52 0 64 768000 1000 10000 16 = true := by
  dsimp only
  have hlen : aU8VecLenTyped witnessIeeeFloat32Buf = 52 := sparseBuf_len 52 ieeeFloat32Byte
  have hh : wav_checked_get_le32_typed witnessIeeeFloat32Buf 0 = 1179011410 /\ wav_checked_get_le32_typed
      witnessIeeeFloat32Buf 4 = 44 /\ wav_checked_get_le32_typed witnessIeeeFloat32Buf 8 = 1163280727 /\
      wav_checked_get_le32_typed witnessIeeeFloat32Buf 12 = 544501094 /\ wav_checked_get_le32_typed
      witnessIeeeFloat32Buf 16 = 16 /\ wav_checked_get_le16_typed witnessIeeeFloat32Buf 20 = 3 /\
      wav_checked_get_le16_typed witnessIeeeFloat32Buf 22 = 2 /\ wav_checked_get_le32_typed witnessIeeeFloat32Buf 24 =
      48000 /\ wav_checked_get_le32_typed witnessIeeeFloat32Buf 28 = 384000 /\ wav_checked_get_le16_typed
      witnessIeeeFloat32Buf 32 = 8 /\ wav_checked_get_le16_typed witnessIeeeFloat32Buf 34 = 32 /\
      wav_checked_get_le32_typed witnessIeeeFloat32Buf 36 = 1635017060 /\ wav_checked_get_le32_typed
      witnessIeeeFloat32Buf 40 = 8 := by
    repeat' apply And.intro
    all_goals first | exact sparseBuf_get_le32 52 ieeeFloat32Byte _ (by decide) (by decide) (by decide) (by decide)
                        (by decide)
                    | exact sparseBuf_get_le16 52 ieeeFloat32Byte _ (by decide) (by decide) (by decide)
  have hres : wav_checked_wav_validate_into_typed witnessIeeeFloat32Buf 0 52 0 64 768000 1000 10000 16 dirtyMeta =
      wav_checked_meta_write_typed dirtyMeta 52 3 2 48000 32 8 44 8 1 52 := by
    have hriff : wav_checked_wav_has_riff_wave_p_typed witnessIeeeFloat32Buf 0 52 = true := by
      unfold wav_checked_wav_has_riff_wave_p_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hlen, hh]; decide
    have hnext1 : wav_checked_check_chunk_next_typed witnessIeeeFloat32Buf 12 52 0 = 36 := by
      unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hfmt1 : wav_checked_check_fmt_core_typed witnessIeeeFloat32Buf 20 16 0 64 768000 = 0 := by
      unfold wav_checked_check_fmt_core_typed wav_checked_check_fmt_format_typed; simp only [Int.reduceAdd,
          Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hnext2 : wav_checked_check_chunk_next_typed witnessIeeeFloat32Buf 36 52 0 = 52 := by
      unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hdata2 : wav_checked_check_data_chunk_typed 8 0 8 1000 10000 = 1 := by decide
    rw [validate_into_unfold_ok witnessIeeeFloat32Buf dirtyMeta 0 52 0 64 768000 1000 10000 16
          (by rw [dirtyMeta_len]; omega) (by rw [hlen]; decide) (by decide)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hriff]
    unfold wav_checked_scan_chunks_start_typed; unfold wav_checked_scan_chunks_loop_typed
    unfold wav_checked_scan_chunks_loop_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
        Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh, hnext1, hfmt1, hnext2, hdata2, reduceDIte]
    unfold wav_checked_scan_chunks_loop_typed wav_checked_finish_scan_typed; simp only [Int.reduceAdd, Int.reduceSub,
        Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, reduceDIte]
  have hge10 : 10 <= aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  have hrc : wav_checked_wav_meta_rc_typed
      (wav_checked_wav_validate_into_typed witnessIeeeFloat32Buf 0 52 0 64 768000 1000 10000 16 dirtyMeta) = 52 := by
    rw [hres]; exact meta_write_rc dirtyMeta hge10 52 3 2 48000 32 8 44 8 1 52
  have hvalid : wav_checked_wav_valid_p_typed witnessIeeeFloat32Buf 0 52 0 64 768000 1000 10000 16 = true := by
    have hiff := (wav_valid_iff_rc_nonneg_universal witnessIeeeFloat32Buf dirtyMeta 0 52 0 64 768000 1000 10000 16
        hge10).2.2.2
    exact hiff.mpr (by rw [hrc]; omega)
  refine (And.intro hrc (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro
      ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ hvalid)))))))))))
  all_goals
    rw [hres, meta_write_ref dirtyMeta hge10 52 3 2 48000 32 8 44 8 1 52 _ (by omega) (by omega)]
    rfl

private def extensiblePcmByte (i : Nat) : Int :=
  match i with
  | 0 => 82  | 1 => 73  | 2 => 70  | 3 => 70    -- "RIFF"
  | 4 => 66  | 5 => 0   | 6 => 0   | 7 => 0     -- riff_size = 66
  | 8 => 87  | 9 => 65  | 10 => 86 | 11 => 69   -- "WAVE"
  | 12 => 102 | 13 => 109 | 14 => 116 | 15 => 32 -- "fmt "
  | 16 => 40 | 17 => 0  | 18 => 0  | 19 => 0    -- ck_size = 40
  | 20 => 254 | 21 => 255                       -- WAVE_FORMAT_EXTENSIBLE (0xFFFE = 65534)
  | 22 => 2  | 23 => 0                          -- 2 channels
  | 24 => 128 | 25 => 187 | 26 => 0 | 27 => 0   -- 48000 Hz
  | 28 => 0  | 29 => 101 | 30 => 4 | 31 => 0    -- 288000 B/s (48000 * 6)
  | 32 => 6  | 33 => 0                          -- block_align = 6
  | 34 => 24 | 35 => 0                          -- 24 bits
  | 36 => 22 | 37 => 0                          -- cbSize = 22
  | 38 => 24 | 39 => 0                          -- wValidBitsPerSample = 24
  | 40 => 3  | 41 => 0  | 42 => 0  | 43 => 0    -- dwChannelMask = FL|FR
  | 44 => 1  | 45 => 0  | 46 => 0  | 47 => 0    -- PCM GUID w0 = 1
  | 48 => 0  | 49 => 0  | 50 => 16 | 51 => 0    -- PCM GUID w1 = 1048576
  | 52 => 128 | 53 => 0 | 54 => 0  | 55 => 170  -- PCM GUID w2 = 2852126848
  | 56 => 0  | 57 => 56 | 58 => 155 | 59 => 113 -- PCM GUID w3 = 1905997824
  | 60 => 100 | 61 => 97 | 62 => 116 | 63 => 97 -- "data"
  | 64 => 6  | 65 => 0  | 66 => 0  | 67 => 0    -- data_size = 6 (1 frame)
  | _ => 0

private noncomputable def witnessExtensiblePcmBuf : List Int :=
  sparseBuf 74 extensiblePcmByte

/-- Witness Theorem 21: valid `WAVE_FORMAT_EXTENSIBLE` (`0xFFFE`) 24-bit stereo 48000 Hz WAV
    with exact PCM KSDATAFORMAT_SUBTYPE 16-byte GUID (74 B) is accepted with `rc = 74`, exact
    10-slot metadata `[74, 65534, 2, 48000, 24, 6, 68, 6, 1, 74]`, and `wav-valid? = true`. -/
theorem witness_extensible_pcm_guid_accepted :
    let res := wav_checked_wav_validate_into_typed witnessExtensiblePcmBuf 0 74 0 64 768000 1000 10000 16 dirtyMeta
    wav_checked_wav_extensible_subtype_typed witnessExtensiblePcmBuf 44 = 1 /\
    wav_checked_wav_meta_rc_typed res = 74 /\
    aI64VecRefTyped res 0 = 74 /\
    aI64VecRefTyped res 1 = 65534 /\
    aI64VecRefTyped res 2 = 2 /\
    aI64VecRefTyped res 3 = 48000 /\
    aI64VecRefTyped res 4 = 24 /\
    aI64VecRefTyped res 5 = 6 /\
    aI64VecRefTyped res 6 = 68 /\
    aI64VecRefTyped res 7 = 6 /\
    aI64VecRefTyped res 8 = 1 /\
    aI64VecRefTyped res 9 = 74 /\
    wav_checked_wav_valid_p_typed witnessExtensiblePcmBuf 0 74 0 64 768000 1000 10000 16 = true := by
  dsimp only
  have hlen : aU8VecLenTyped witnessExtensiblePcmBuf = 74 := sparseBuf_len 74 extensiblePcmByte
  have hh : wav_checked_get_le32_typed witnessExtensiblePcmBuf 0 = 1179011410 /\ wav_checked_get_le32_typed
      witnessExtensiblePcmBuf 4 = 66 /\ wav_checked_get_le32_typed witnessExtensiblePcmBuf 8 = 1163280727 /\
      wav_checked_get_le32_typed witnessExtensiblePcmBuf 12 = 544501094 /\ wav_checked_get_le32_typed
      witnessExtensiblePcmBuf 16 = 40 /\ wav_checked_get_le16_typed witnessExtensiblePcmBuf 20 = 65534 /\
      wav_checked_get_le16_typed witnessExtensiblePcmBuf 22 = 2 /\ wav_checked_get_le32_typed witnessExtensiblePcmBuf 24
      = 48000 /\ wav_checked_get_le32_typed witnessExtensiblePcmBuf 28 = 288000 /\ wav_checked_get_le16_typed
      witnessExtensiblePcmBuf 32 = 6 /\ wav_checked_get_le16_typed witnessExtensiblePcmBuf 34 = 24 /\
      wav_checked_get_le16_typed witnessExtensiblePcmBuf 36 = 22 /\ wav_checked_get_le16_typed witnessExtensiblePcmBuf
      38 = 24 /\ wav_checked_get_le32_typed witnessExtensiblePcmBuf 44 = 1 /\ wav_checked_get_le32_typed
      witnessExtensiblePcmBuf 48 = 1048576 /\ wav_checked_get_le32_typed witnessExtensiblePcmBuf 52 = 2852126848 /\
      wav_checked_get_le32_typed witnessExtensiblePcmBuf 56 = 1905997824 /\ wav_checked_get_le32_typed
      witnessExtensiblePcmBuf 60 = 1635017060 /\ wav_checked_get_le32_typed witnessExtensiblePcmBuf 64 = 6 := by
    repeat' apply And.intro
    all_goals first | exact sparseBuf_get_le32 74 extensiblePcmByte _ (by decide) (by decide) (by decide) (by decide)
                        (by decide)
                    | exact sparseBuf_get_le16 74 extensiblePcmByte _ (by decide) (by decide) (by decide)
  have hsub : wav_checked_wav_extensible_subtype_typed witnessExtensiblePcmBuf 44 = 1 := by
    unfold wav_checked_wav_extensible_subtype_typed
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
        hlen, hh]; decide
  have hres : wav_checked_wav_validate_into_typed witnessExtensiblePcmBuf 0 74 0 64 768000 1000 10000 16 dirtyMeta =
      wav_checked_meta_write_typed dirtyMeta 74 65534 2 48000 24 6 68 6 1 74 := by
    have hriff : wav_checked_wav_has_riff_wave_p_typed witnessExtensiblePcmBuf 0 74 = true := by
      unfold wav_checked_wav_has_riff_wave_p_typed
      simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
          hlen, hh]; decide
    have hnext1 : wav_checked_check_chunk_next_typed witnessExtensiblePcmBuf 12 74 0 = 60 := by
      unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hfmt1 : wav_checked_check_fmt_core_typed witnessExtensiblePcmBuf 20 40 0 64 768000 = 0 := by
      unfold wav_checked_check_fmt_core_typed wav_checked_check_fmt_format_typed
      simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
          hsub, hh]; decide
    have hnext2 : wav_checked_check_chunk_next_typed witnessExtensiblePcmBuf 60 74 0 = 74 := by
      unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hdata2 : wav_checked_check_data_chunk_typed 6 0 6 1000 10000 = 1 := by decide
    rw [validate_into_unfold_ok witnessExtensiblePcmBuf dirtyMeta 0 74 0 64 768000 1000 10000 16
          (by rw [dirtyMeta_len]; omega) (by rw [hlen]; decide) (by decide)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hriff]
    unfold wav_checked_scan_chunks_start_typed; unfold wav_checked_scan_chunks_loop_typed
    unfold wav_checked_scan_chunks_loop_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
        Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh, hnext1, hfmt1, hnext2, hdata2, hsub, reduceDIte]
    unfold wav_checked_scan_chunks_loop_typed wav_checked_finish_scan_typed; simp only [Int.reduceAdd, Int.reduceSub,
        Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, reduceDIte]
  have hge10 : 10 <= aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  have hrc : wav_checked_wav_meta_rc_typed
      (wav_checked_wav_validate_into_typed witnessExtensiblePcmBuf 0 74 0 64 768000 1000 10000 16 dirtyMeta) = 74 := by
    rw [hres]; exact meta_write_rc dirtyMeta hge10 74 65534 2 48000 24 6 68 6 1 74
  have hvalid : wav_checked_wav_valid_p_typed witnessExtensiblePcmBuf 0 74 0 64 768000 1000 10000 16 = true := by
    have hiff := (wav_valid_iff_rc_nonneg_universal witnessExtensiblePcmBuf dirtyMeta 0 74 0 64 768000 1000 10000 16
        hge10).2.2.2
    exact hiff.mpr (by rw [hrc]; omega)
  refine (And.intro hsub (And.intro hrc (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro
      ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ hvalid))))))))))))
  all_goals
    rw [hres, meta_write_ref dirtyMeta hge10 74 65534 2 48000 24 6 68 6 1 74 _ (by omega) (by omega)]
    rfl

private def oddJunkPadByte (i : Nat) : Int :=
  match i with
  | 0 => 82  | 1 => 73  | 2 => 70  | 3 => 70    -- "RIFF"
  | 4 => 52  | 5 => 0   | 6 => 0   | 7 => 0     -- riff_size = 52
  | 8 => 87  | 9 => 65  | 10 => 86 | 11 => 69   -- "WAVE"
  | 12 => 74 | 13 => 85 | 14 => 78 | 15 => 75   -- "JUNK"
  | 16 => 3  | 17 => 0  | 18 => 0  | 19 => 0    -- odd ck_size = 3 (+ 1B pad -> next=24)
  | 24 => 102 | 25 => 109 | 26 => 116 | 27 => 32 -- "fmt "
  | 28 => 16 | 29 => 0  | 30 => 0  | 31 => 0    -- ck_size = 16
  | 32 => 1  | 33 => 0                          -- PCM (1)
  | 34 => 1  | 35 => 0                          -- 1 channel
  | 36 => 68 | 37 => 172 | 38 => 0 | 39 => 0    -- 44100 Hz
  | 40 => 136 | 41 => 88 | 42 => 1 | 43 => 0    -- 88200 B/s
  | 44 => 2  | 45 => 0                          -- block_align = 2
  | 46 => 16 | 47 => 0                          -- 16 bits
  | 48 => 100 | 49 => 97 | 50 => 116 | 51 => 97 -- "data"
  | 52 => 4  | 53 => 0  | 54 => 0  | 55 => 0    -- data_size = 4 (2 frames)
  | _ => 0

private noncomputable def witnessOddJunkPadBuf : List Int :=
  sparseBuf 60 oddJunkPadByte

/-- Witness Theorem 22: valid PCM16 WAV containing an odd-size `"JUNK"` auxiliary chunk (3 B
    payload + 1 B pad, 60 B total) is accepted under `flags = 0` with `rc = 60` and exact
    10-slot metadata `[60, 1, 1, 44100, 16, 2, 56, 4, 2, 60]`, and rejected with `-9` under
    `FLAG-STRICT-CHUNKS` (`flags = 8`). -/
theorem witness_odd_junk_pad_accepted :
    let res := wav_checked_wav_validate_into_typed witnessOddJunkPadBuf 0 60 0 64 768000 1000 10000 16 dirtyMeta
    let res_strict := wav_checked_wav_validate_into_typed witnessOddJunkPadBuf 0 60 8 64 768000 1000 10000 16 dirtyMeta
    wav_checked_wav_meta_rc_typed res = 60 /\
    aI64VecRefTyped res 0 = 60 /\
    aI64VecRefTyped res 1 = 1 /\
    aI64VecRefTyped res 2 = 1 /\
    aI64VecRefTyped res 3 = 44100 /\
    aI64VecRefTyped res 4 = 16 /\
    aI64VecRefTyped res 5 = 2 /\
    aI64VecRefTyped res 6 = 56 /\
    aI64VecRefTyped res 7 = 4 /\
    aI64VecRefTyped res 8 = 2 /\
    aI64VecRefTyped res 9 = 60 /\
    wav_checked_wav_valid_p_typed witnessOddJunkPadBuf 0 60 0 64 768000 1000 10000 16 = true /\
    wav_checked_wav_meta_rc_typed res_strict = -9 := by
  dsimp only
  have hlen : aU8VecLenTyped witnessOddJunkPadBuf = 60 := sparseBuf_len 60 oddJunkPadByte
  have hh : wav_checked_get_le32_typed witnessOddJunkPadBuf 0 = 1179011410 /\ wav_checked_get_le32_typed
      witnessOddJunkPadBuf 4 = 52 /\ wav_checked_get_le32_typed witnessOddJunkPadBuf 8 = 1163280727 /\
      wav_checked_get_le32_typed witnessOddJunkPadBuf 12 = 1263424842 /\ wav_checked_get_le32_typed witnessOddJunkPadBuf
      16 = 3 /\ wav_checked_get_le32_typed witnessOddJunkPadBuf 24 = 544501094 /\ wav_checked_get_le32_typed
      witnessOddJunkPadBuf 28 = 16 /\ wav_checked_get_le16_typed witnessOddJunkPadBuf 32 = 1 /\
      wav_checked_get_le16_typed witnessOddJunkPadBuf 34 = 1 /\ wav_checked_get_le32_typed witnessOddJunkPadBuf 36 =
      44100 /\ wav_checked_get_le32_typed witnessOddJunkPadBuf 40 = 88200 /\ wav_checked_get_le16_typed
      witnessOddJunkPadBuf 44 = 2 /\ wav_checked_get_le16_typed witnessOddJunkPadBuf 46 = 16 /\
      wav_checked_get_le32_typed witnessOddJunkPadBuf 48 = 1635017060 /\ wav_checked_get_le32_typed witnessOddJunkPadBuf
      52 = 4 := by
    repeat' apply And.intro
    all_goals first | exact sparseBuf_get_le32 60 oddJunkPadByte _ (by decide) (by decide) (by decide) (by decide)
                        (by decide)
                    | exact sparseBuf_get_le16 60 oddJunkPadByte _ (by decide) (by decide) (by decide)
  have hriff : wav_checked_wav_has_riff_wave_p_typed witnessOddJunkPadBuf 0 60 = true := by
    unfold wav_checked_wav_has_riff_wave_p_typed
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
        hlen, hh]; decide
  have hnext0_0 : wav_checked_check_chunk_next_typed witnessOddJunkPadBuf 12 60 0 = 24 := by
    unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
        Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
  have hnext0_8 : wav_checked_check_chunk_next_typed witnessOddJunkPadBuf 12 60 8 = 24 := by
    unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
        Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
  have hres : wav_checked_wav_validate_into_typed witnessOddJunkPadBuf 0 60 0 64 768000 1000 10000 16 dirtyMeta =
      wav_checked_meta_write_typed dirtyMeta 60 1 1 44100 16 2 56 4 2 60 := by
    have hnext1 : wav_checked_check_chunk_next_typed witnessOddJunkPadBuf 24 60 0 = 48 := by
      unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hfmt1 : wav_checked_check_fmt_core_typed witnessOddJunkPadBuf 32 16 0 64 768000 = 0 := by
      unfold wav_checked_check_fmt_core_typed wav_checked_check_fmt_format_typed
      simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
          hh]; decide
    have hnext2 : wav_checked_check_chunk_next_typed witnessOddJunkPadBuf 48 60 0 = 60 := by
      unfold wav_checked_check_chunk_next_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
          Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh]; decide
    have hdata2 : wav_checked_check_data_chunk_typed 4 0 2 1000 10000 = 2 := by decide
    rw [validate_into_unfold_ok witnessOddJunkPadBuf dirtyMeta 0 60 0 64 768000 1000 10000 16
          (by rw [dirtyMeta_len]; omega) (by rw [hlen]; decide) (by decide)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hriff]
    unfold wav_checked_scan_chunks_start_typed; unfold wav_checked_scan_chunks_loop_typed
    unfold wav_checked_scan_chunks_loop_typed
    unfold wav_checked_scan_chunks_loop_typed; simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
        Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, hh, hnext1, hfmt1, hnext2, hdata2, hnext0_0, show
        wav_checked_flag_set_p_typed 0 8 = false by decide, reduceDIte]
    unfold wav_checked_scan_chunks_loop_typed wav_checked_finish_scan_typed; simp only [Int.reduceAdd, Int.reduceSub,
        Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB, reduceDIte]
  have hstrict : wav_checked_wav_validate_into_typed witnessOddJunkPadBuf 0 60 8 64 768000 1000 10000 16 dirtyMeta =
      wav_checked_meta_fail_typed dirtyMeta (-9) := by
    rw [validate_into_unfold_ok witnessOddJunkPadBuf dirtyMeta 0 60 8 64 768000 1000 10000 16
          (by rw [dirtyMeta_len]; omega) (by rw [hlen]; decide) (by decide)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hriff]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
        hh]
    unfold wav_checked_scan_chunks_start_typed
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
        reduceDIte]
    unfold wav_checked_scan_chunks_loop_typed
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, lB,
        hnext0_8, hh, show wav_checked_flag_set_p_typed 8 8 = true by decide, reduceDIte]
  have hge10 : 10 <= aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  have hrc : wav_checked_wav_meta_rc_typed
      (wav_checked_wav_validate_into_typed witnessOddJunkPadBuf 0 60 0 64 768000 1000 10000 16 dirtyMeta) = 60 := by
    rw [hres]; exact meta_write_rc dirtyMeta hge10 60 1 1 44100 16 2 56 4 2 60
  have hrc_strict : wav_checked_wav_meta_rc_typed
      (wav_checked_wav_validate_into_typed witnessOddJunkPadBuf 0 60 8 64 768000 1000 10000 16 dirtyMeta) = -9 := by
    rw [hstrict]; exact meta_fail_rc_typed dirtyMeta (-9) hge10
  have hvalid : wav_checked_wav_valid_p_typed witnessOddJunkPadBuf 0 60 0 64 768000 1000 10000 16 = true := by
    have hiff := (wav_valid_iff_rc_nonneg_universal witnessOddJunkPadBuf dirtyMeta 0 60 0 64 768000 1000 10000 16
        hge10).2.2.2
    exact hiff.mpr (by rw [hrc]; omega)
  refine (And.intro hrc (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro
      ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro hvalid hrc_strict))))))))))))
  all_goals
    rw [hres, meta_write_ref dirtyMeta hge10 60 1 1 44100 16 2 56 4 2 60 _ (by omega) (by omega)]
    rfl

end WavCheckedProof

#print axioms WavCheckedProof.wav_flags_and_bounds_exact_universal
#print axioms WavCheckedProof.wav_meta_undersized_and_reuse_hygiene_universal
#print axioms WavCheckedProof.wav_validate_bad_args_and_header_universal
#print axioms WavCheckedProof.wav_finish_scan_missing_and_trailing_universal
#print axioms WavCheckedProof.wav_chunk_framing_truncation_and_pad_universal
#print axioms WavCheckedProof.wav_chunk_storm_dos_cap_universal
#print axioms WavCheckedProof.wav_fmt_data_ordering_universal
#print axioms WavCheckedProof.wav_bits_valid_and_extensible_guid_universal
#print axioms WavCheckedProof.wav_fmt_format_tags_pcm_float_universal
#print axioms WavCheckedProof.wav_fmt_extensible_rules_universal
#print axioms WavCheckedProof.wav_fmt_cve_consistency_universal
#print axioms WavCheckedProof.wav_data_alignment_and_bomb_caps_universal
#print axioms WavCheckedProof.wav_unknown_aux_chunk_strict_vs_skip_universal
#print axioms WavCheckedProof.wav_validate_into_error_hygiene_universal
#print axioms WavCheckedProof.wav_valid_iff_rc_nonneg_universal
#print axioms WavCheckedProof.wav_encode_pcm16_size_and_check_universal
#print axioms WavCheckedProof.wav_encode_pcm16_error_leaves_dst_untouched_universal
#print axioms WavCheckedProof.wav_err_msg_nonempty_universal
#print axioms WavCheckedProof.witness_encode_pcm16_roundtrip
#print axioms WavCheckedProof.witness_ieee_float32_accepted
#print axioms WavCheckedProof.witness_extensible_pcm_guid_accepted
#print axioms WavCheckedProof.witness_odd_junk_pad_accepted
