-- @alien-proof: extracted
/-
  ZstdCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero unverified axioms,
  pure typed extraction) formal proofs for `lib/zstd_checked.aln` (RFC 8878 Zstandard
  Frame Header, Window-Bomb Guard, Skippable Frames, Raw/RLE/Compressed Block-Chain
  Anti-CVE Validator & Canonical Raw-Block Encoder), extracted mechanically into
  `ZstdCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import AlienPrelude
import AlienTypedPrelude
import ZstdCheckedExtracted

namespace ZstdCheckedProof
open AlienPrelude AlienTypedPrelude ZstdCheckedExtracted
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

/-! ## Section 1: Private Vector, Arithmetic & Metadata Helpers -/

private theorem put_i64_len (mt : List Int) (i v : Int) :
    aI64VecLenTyped (zstd_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold zstd_checked_put_i64_typed; split <;> simp only [alien_i64Len_set]

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 <= i) (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (zstd_checked_put_i64_typed mt i v) i = v := by
  unfold zstd_checked_put_i64_typed; rw [dT (by simp only [lB]; omega)]; exact alien_i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 <= j) (hne : Ne j i) :
    aI64VecRefTyped (zstd_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold zstd_checked_put_i64_typed; split
  . rename_i h; simp only [lB] at h; exact alien_i64Ref_set_ne mt i j v (by omega) hj hne
  . rfl

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (zstd_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = aI64VecLenTyped mt := by
  unfold zstd_checked_meta_write_typed; split
  . rfl
  . repeat rw [put_i64_len]

private theorem meta_write_ref (mt : List Int) (hm : 10 <= aI64VecLenTyped mt) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int)
    (hi0 : 0 <= i) (hi1 : i < 10) :
    aI64VecRefTyped (zstd_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i = if i = 0 then s0 else if i = 1
      then s1 else if i = 2 then s2 else if i = 3 then s3 else if i = 4 then s4 else if i = 5 then s5 else if i = 6
      then s6 else if i = 7 then s7 else if i = 8 then s8 else s9 := by
  unfold zstd_checked_meta_write_typed; rw [dF (by omega)]
  have hcases : i = 9 \/ i = 8 \/ i = 7 \/ i = 6 \/ i = 5 \/ i = 4 \/ i = 3 \/ i = 2 \/ i = 1 \/ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]; rfl

private theorem meta_fail_len (mt : List Int) (e : Int) :
    aI64VecLenTyped (zstd_checked_meta_fail_typed mt e) = aI64VecLenTyped mt := meta_write_len mt _ _ _ _ _ _ _ _ _ _

private theorem meta_write_rc_typed (mt : List Int) (hm : 10 <= aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    zstd_checked_zstd_meta_rc_typed (zstd_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  unfold zstd_checked_zstd_meta_rc_typed zstd_checked_get_i64_typed
  rw [meta_write_len, dF (by omega), dT (by simp only [lB]; omega)]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 0 (by omega) (by omega)

private theorem meta_fail_rc_typed (mt : List Int) (e : Int) (hm : 10 <= aI64VecLenTyped mt) :
    zstd_checked_zstd_meta_rc_typed (zstd_checked_meta_fail_typed mt
        e) = e := meta_write_rc_typed mt hm _ _ _ _ _ _ _ _ _ _

private theorem clear_short_meta_loop_props_aux (n : Nat) :
    forall (mt : List Int) (i rem : Int) (hrem : rem >= 0), rem = (n : Int) -> 0 <= i -> aI64VecLenTyped
      (zstd_checked_clear_short_meta_loop_typed mt i rem hrem) = aI64VecLenTyped mt /\
    (forall j : Int, 0 <= j -> j < i -> aI64VecRefTyped (zstd_checked_clear_short_meta_loop_typed mt i rem hrem) j
      = aI64VecRefTyped mt j) /\
    (forall j : Int, i <= j -> j < i + rem -> j < aI64VecLenTyped mt -> aI64VecRefTyped
      (zstd_checked_clear_short_meta_loop_typed mt i rem hrem) j = -1) := by
  induction n with
  | zero =>
    intro mt i rem hrem hreq hi0; unfold zstd_checked_clear_short_meta_loop_typed
    simp only [show rem <= 0 by omega, reduceDIte]
    exact (And.intro trivial (And.intro (fun _ _ _ => trivial) (fun j hj1 hj2 _ => by omega)))
  | succ n ih =>
    intro mt i rem hrem hreq hi0; unfold zstd_checked_clear_short_meta_loop_typed
    simp only [show Not (rem <= 0) by omega, reduceDIte]; split
    . rename_i hge; exact (And.intro rfl (And.intro (fun _ _ _ => rfl) (fun j hj1 _ hj3 => by omega)))
    . rename_i hlt
      have hall := ih (zstd_checked_put_i64_typed mt i (-1)) (i + 1) (rem - 1)
        (by omega) (by omega) (by omega)
      have hlen := hall.1; have hpre := hall.2.1; have hclr := hall.2.2; rw [put_i64_len] at hlen hclr
      refine (And.intro hlen (And.intro ?_ ?_))
      . intro j hj0 hji; rw [hpre j hj0 (by omega), put_i64_ref_ne mt i j (-1) hj0 (by omega)]
      . intro j hj1 hj2 hj3; by_cases hjeq : j = i
        . subst hjeq; rw [hpre j hi0 (by omega), put_i64_ref_same mt j (-1) hi0 (by omega)]
        . exact hclr j (by omega) (by omega) hj3

private theorem clear_short_meta_loop_props (mt : List Int) (i rem : Int) (hrem : rem >= 0) (hi0 : 0 <= i) :
    aI64VecLenTyped (zstd_checked_clear_short_meta_loop_typed mt i rem hrem) = aI64VecLenTyped mt /\
    (forall j : Int, 0 <= j -> j < i -> aI64VecRefTyped (zstd_checked_clear_short_meta_loop_typed mt i rem hrem) j
      = aI64VecRefTyped mt j) /\
    (forall j : Int, i <= j -> j < i + rem -> j < aI64VecLenTyped mt -> aI64VecRefTyped
      (zstd_checked_clear_short_meta_loop_typed mt i rem hrem) j = -1) :=
  clear_short_meta_loop_props_aux rem.toNat mt i rem hrem (by omega) hi0

private theorem u8_len_nonneg (buf : List Int) : 0 <= aU8VecLenTyped buf := alien_u8Len_nonneg buf

private theorem get_u8_bounds (buf : List Int) (i : Int) :
    0 <= zstd_checked_get_u8_typed buf i /\ zstd_checked_get_u8_typed buf i <= 255 := by
  unfold zstd_checked_get_u8_typed; split
  . exact alien_u8Ref_bounds buf i
  . omega

private theorem get_le16_bounds (buf : List Int) (p : Int) :
    0 <= zstd_checked_get_le16_typed buf p /\ zstd_checked_get_le16_typed buf p <= 65535 := by
  unfold zstd_checked_get_le16_typed; have h0 := get_u8_bounds buf p; have h1 := get_u8_bounds buf (p + 1); omega

private theorem get_le24_bounds (buf : List Int) (p : Int) :
    0 <= zstd_checked_get_le24_typed buf p /\ zstd_checked_get_le24_typed buf p <= 16777215 := by
  unfold zstd_checked_get_le24_typed; have h0 := get_u8_bounds buf p; have h1 := get_u8_bounds buf (p + 1)
  have h2 := get_u8_bounds buf (p + 2); omega

private theorem get_le32_bounds (buf : List Int) (p : Int) :
    0 <= zstd_checked_get_le32_typed buf p /\ zstd_checked_get_le32_typed buf p <= 4294967295 := by
  unfold zstd_checked_get_le32_typed; have h0 := get_u8_bounds buf p; have h1 := get_u8_bounds buf (p + 1)
  have h2 := get_u8_bounds buf (p + 2); have h3 := get_u8_bounds buf (p + 3); omega

private theorem pow2_mul_exact_aux (n : Nat) :
    forall (acc k rem : Int) (hrem : rem >= 0), k = (n : Int) -> k <= rem ->
    zstd_checked_pow2_mul_typed acc k rem hrem = acc * (2 : Int) ^ n := by
  induction n with
  | zero =>
    intro acc k rem hrem hkeq _; unfold zstd_checked_pow2_mul_typed
    simp only [show k <= 0 by omega, reduceDIte, Int.pow_zero, Int.mul_one]
  | succ n ih =>
    intro acc k rem hrem hkeq hkrem; unfold zstd_checked_pow2_mul_typed
    simp only [show Not (k <= 0) by omega, show Not (rem <= 0) by omega, reduceDIte]
    rw [ih (acc * 2) (k - 1) (rem - 1) (by omega) (by omega) (by omega),
        Int.pow_succ, Int.mul_assoc, Int.mul_comm 2 ((2 : Int) ^ n), <- Int.mul_assoc]

private theorem pow2_mul_exact (acc k rem : Int) (hrem : rem >= 0) (hk0 : 0 <= k) (hk : k <= rem) :
    zstd_checked_pow2_mul_typed acc k rem hrem = acc * (2 : Int) ^ k.toNat :=
  pow2_mul_exact_aux k.toNat acc k rem hrem (by omega) hk

private theorem fdiv_pos_eq_ediv (a d : Int) (hd : 0 < d) : Int.fdiv a d = a / d := alien_fdiv_pos_eq a d (by omega)

private theorem fmod_pos_eq_emod (a d : Int) (hd : 0 < d) : Int.fmod a d = a % d := alien_fmod_pos_eq a d (by omega)

/-! ## Section 2: Universal Invariant & Anti-CVE Theorems (Theorems 1..18) -/

/-- Universal Theorem 1: exact specification of `zstd-flags-valid?` (`0 <= flags <= 15`),
    `flag-set?` for bits `{1, 2, 4, 8}`, overflow-free `check-bounds` / `check-span`,
    `div-pos`, and total bounds on `get-u8`, `get-le16`, `get-le24`, and `get-le32`. -/
theorem zstd_flags_bounds_and_word_ranges_universal (buf : List Int) (n pos end_ k i p flags bit num den : Int) :
    (zstd_checked_zstd_flags_valid_p_typed flags = true <-> 0 <= flags /\ flags <= 15) /\
    (Ne bit 1 -> Ne bit 2 -> Ne bit 4 -> Ne bit 8 -> zstd_checked_flag_set_p_typed flags bit = false) /\
    (zstd_checked_check_bounds_typed n pos end_ = true <-> 0 <= n /\ 0 <= pos /\ pos <= end_ /\ end_ <= n) /\
    (zstd_checked_check_span_typed n pos k = true <-> 0 <= n /\ 0 <= pos /\ pos <= n /\ 0 <= k /\ k <= n - pos) /\
    (den <= 0 -> zstd_checked_div_pos_typed num den = 0) /\
    (0 < den -> zstd_checked_div_pos_typed num den = num / den) /\
    (0 <= zstd_checked_get_u8_typed buf i /\ zstd_checked_get_u8_typed buf i <= 255) /\
    (0 <= zstd_checked_get_le16_typed buf p /\ zstd_checked_get_le16_typed buf p <= 65535) /\
    (0 <= zstd_checked_get_le24_typed buf p /\ zstd_checked_get_le24_typed buf p <= 16777215) /\
    (0 <= zstd_checked_get_le32_typed buf p /\ zstd_checked_get_le32_typed buf p <= 4294967295) := by
  have := get_u8_bounds buf i; have := get_le16_bounds buf p; have := get_le24_bounds buf p
  have := get_le32_bounds buf p
  refine And.intro ?_ (And.intro (fun h1 h2 h4 h8 => ?_) (And.intro ?_ (And.intro ?_ (And.intro (fun hle => ?_)
    (And.intro (fun hpos => ?_) ?_)))))
  . simp only [zstd_checked_zstd_flags_valid_p_typed, lB]
  . unfold zstd_checked_flag_set_p_typed; rw [dF h1, dF h2, dF h4, dF h8]
  . unfold zstd_checked_check_bounds_typed; simp only [lB]; omega
  . unfold zstd_checked_check_span_typed; simp only [lB]; omega
  . unfold zstd_checked_div_pos_typed; rw [dT hle]
  . unfold zstd_checked_div_pos_typed; rw [dF (by omega)]; exact fdiv_pos_eq_ediv num den hpos
  . omega
#print axioms zstd_flags_bounds_and_word_ranges_universal

/-- Universal Theorem 2: `zstd-meta-new` length 10, `zstd-meta-rc` threshold 10, undersized
    `0..9`-slot `clear-short-meta` clearing every available slot `0..len(mt)` to `-1` while
    preserving length, and 10-slot stale-reuse clearing on error (`meta-fail` / `meta-write`). -/
theorem zstd_meta_undersized_and_reuse_hygiene_universal (mt : List Int) (err s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped zstd_checked_zstd_meta_new_typed = 10 /\
    zstd_checked_zstd_meta_rc_typed zstd_checked_zstd_meta_new_typed = -1 /\
    (aI64VecLenTyped mt < 10 -> zstd_checked_zstd_meta_rc_typed mt = -1 /\ aI64VecLenTyped
      (zstd_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt /\ (forall j : Int, 0 <= j -> j < aI64VecLenTyped mt
      -> aI64VecRefTyped (zstd_checked_clear_short_meta_typed mt) j = -1)) /\
    (forall (buf : List Int) (pos end_ flags mw mf : Int), aI64VecLenTyped mt < 10 ->
      zstd_checked_zstd_parse_header_into_typed buf pos end_ flags mw mf mt = zstd_checked_clear_short_meta_typed mt) /\
    (forall (buf : List Int) (pos end_ flags mw mf mb : Int), aI64VecLenTyped mt < 10 ->
      zstd_checked_zstd_validate_into_typed buf pos end_ flags mw mf mb mt = zstd_checked_clear_short_meta_typed mt) /\
    aI64VecLenTyped (zstd_checked_meta_fail_typed mt err) = aI64VecLenTyped mt /\
    (10 <= aI64VecLenTyped mt -> zstd_checked_zstd_meta_rc_typed (zstd_checked_meta_fail_typed mt err) = err /\
      aI64VecRefTyped (zstd_checked_meta_fail_typed mt err) 0 = err /\ (forall j : Int, 1 <= j -> j < 10 ->
      aI64VecRefTyped (zstd_checked_meta_fail_typed mt err) j = -1) /\ (forall mt2 : List Int, 10 <= aI64VecLenTyped mt2
      -> forall j : Int, 0 <= j -> j < 10 -> aI64VecRefTyped (zstd_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7
      s8 s9) j = aI64VecRefTyped (zstd_checked_meta_write_typed mt2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) j)) := by
  refine And.intro (by decide) (And.intro (by decide) (And.intro (fun hlt => ?_) (And.intro
    (fun buf pos end_ flags mw mf hlt => ?_) (And.intro (fun buf pos end_ flags mw mf mb hlt => ?_)
    (And.intro (meta_fail_len mt err) (fun hge => ?_))))))
  . refine And.intro (by unfold zstd_checked_zstd_meta_rc_typed; rw [dT hlt]) (And.intro ?_ (fun j hj0 hjlt => ?_))
    all_goals unfold zstd_checked_clear_short_meta_typed; dsimp only; split
    . rfl
    . exact (clear_short_meta_loop_props mt 0 (aI64VecLenTyped mt) (by omega) (by omega)).1
    . omega
    . exact (clear_short_meta_loop_props mt 0 (aI64VecLenTyped mt) (by omega) (by omega)).2.2 j hj0 (by omega) hjlt
  . unfold zstd_checked_zstd_parse_header_into_typed; rw [dT hlt]
  . unfold zstd_checked_zstd_validate_into_typed; rw [dT hlt]
  . have href (j : Int) (hj0 : 0 <= j) (hj1 : j < 10) :
        aI64VecRefTyped (zstd_checked_meta_fail_typed mt err) j = if j = 0 then err else -1 := by
      unfold zstd_checked_meta_fail_typed; rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ j hj0 hj1]
      repeat (first | rfl | split)
    refine And.intro (meta_fail_rc_typed mt err hge) (And.intro (by rw [href 0 (by omega) (by omega)]; rfl)
      (And.intro (fun j hj1 hj10 => by rw [href j (by omega) hj10, ite_eq_right (by omega)])
      (fun mt2 hge2 j hj0 hj10 => by rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ j hj0 hj10,
        meta_write_ref mt2 hge2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10])))
#print axioms zstd_meta_undersized_and_reuse_hygiene_universal

/-- Universal Theorem 3: exact RFC 8878 Zstandard magic (`0xFD2FB528`, LE `40 181 47 253`)
    and skippable magic (`0x184D2A50..0x184D2A5F`, LE `80..95 42 77 24`) characterization,
    plus mutual exclusion between Zstd and skippable magic. -/
theorem zstd_magic_and_skippable_exact_universal (buf : List Int) (pos end_ : Int) :
    (zstd_checked_zstd_has_magic_p_typed buf pos end_ = true <-> 0 <= pos /\ pos <= end_ /\ end_ <= aU8VecLenTyped buf
      /\ 4 <= end_ - pos /\ zstd_checked_get_u8_typed buf pos = 40 /\ zstd_checked_get_u8_typed buf (pos + 1) = 181 /\
      zstd_checked_get_u8_typed buf (pos + 2) = 47 /\ zstd_checked_get_u8_typed buf (pos + 3) = 253) /\
    (zstd_checked_zstd_is_skippable_p_typed buf pos end_ = true <-> 0 <= pos /\ pos <= end_ /\ end_ <= aU8VecLenTyped
      buf /\ 4 <= end_ - pos /\ 80 <= zstd_checked_get_u8_typed buf pos /\ zstd_checked_get_u8_typed buf pos <= 95 /\
      zstd_checked_get_u8_typed buf (pos + 1) = 42 /\ zstd_checked_get_u8_typed buf (pos + 2) = 77 /\
      zstd_checked_get_u8_typed buf (pos + 3) = 24) /\
    (zstd_checked_zstd_has_magic_p_typed buf pos end_ = true -> zstd_checked_zstd_is_skippable_p_typed buf pos end_
      = false) := by
  have hnn := u8_len_nonneg buf
  have hm : zstd_checked_zstd_has_magic_p_typed buf pos end_ = true <->
      0 <= pos /\ pos <= end_ /\ end_ <= aU8VecLenTyped buf /\ 4 <= end_ - pos /\
      zstd_checked_get_u8_typed buf pos = 40 /\ zstd_checked_get_u8_typed buf (pos + 1) = 181 /\
      zstd_checked_get_u8_typed buf (pos + 2) = 47 /\ zstd_checked_get_u8_typed buf (pos + 3) = 253 := by
    unfold zstd_checked_zstd_has_magic_p_typed zstd_checked_check_bounds_typed; simp only [lB]; omega
  have hs : zstd_checked_zstd_is_skippable_p_typed buf pos end_ = true <->
      0 <= pos /\ pos <= end_ /\ end_ <= aU8VecLenTyped buf /\ 4 <= end_ - pos /\
      80 <= zstd_checked_get_u8_typed buf pos /\ zstd_checked_get_u8_typed buf pos <= 95 /\
      zstd_checked_get_u8_typed buf (pos + 1) = 42 /\ zstd_checked_get_u8_typed buf (pos + 2) = 77 /\
      zstd_checked_get_u8_typed buf (pos + 3) = 24 := by
    unfold zstd_checked_zstd_is_skippable_p_typed zstd_checked_check_bounds_typed; simp only [lB]; omega
  refine And.intro hm (And.intro hs (fun h => ?_))
  cases hsk : zstd_checked_zstd_is_skippable_p_typed buf pos end_
  . rfl
  . have h1 := hm.mp h; have h2 := hs.mp hsk; omega
#print axioms zstd_magic_and_skippable_exact_universal

/-- Universal Theorem 4: invalid bounds/flags/caps reject with `-1` (`meta-fail`), and
    `< 4 B` / `< 5 B` truncation or bad magic rejects with `-2` (`meta-fail`) across both
    `zstd-parse-header-into` and `zstd-validate-into`. -/
theorem zstd_invalid_args_and_truncation_universal (buf mt : List Int) (pos end_ flags mw mf mb : Int) (hmt : 10 <=
    aI64VecLenTyped mt) :
    ((pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ flags < 0 \/ flags > 15 \/ mw < 0 \/ mf < 0) ->
      zstd_checked_zstd_parse_header_into_typed buf pos end_ flags mw mf mt = zstd_checked_meta_fail_typed mt (-1)) /\
    ((pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ flags < 0 \/ flags > 15 \/ mw < 0 \/ mf < 0 \/ mb < 0) ->
      zstd_checked_zstd_validate_into_typed buf pos end_ flags mw mf mb mt = zstd_checked_meta_fail_typed mt (-1)) /\
    (0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf -> 0 <= flags -> flags <= 15 -> 0 <= mw -> 0 <= mf ->
      (zstd_checked_zstd_has_magic_p_typed buf pos end_ = false \/ end_ - pos < 5) ->
      zstd_checked_zstd_parse_header_into_typed buf pos end_ flags mw mf mt = zstd_checked_meta_fail_typed mt (-2)) /\
    (0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf -> 0 <= flags -> flags <= 15 -> 0 <= mw -> 0 <= mf -> 0 <= mb
      -> (end_ - pos < 4 \/ (zstd_checked_zstd_is_skippable_p_typed buf pos end_ = false /\
      (zstd_checked_zstd_has_magic_p_typed buf pos end_ = false \/ end_ - pos < 5))) ->
      zstd_checked_zstd_validate_into_typed buf pos end_ flags mw mf mb mt = zstd_checked_meta_fail_typed mt (-2)) := by
  have hnn := u8_len_nonneg buf
  refine And.intro (fun hbad => ?_) (And.intro (fun hbad => ?_) (And.intro (fun hp0 hpe heu hf0 hf15 hmw hmf hbad => ?_)
    (fun hp0 hpe heu hf0 hf15 hmw hmf hmb hbad => ?_)))
  all_goals first | unfold zstd_checked_zstd_parse_header_into_typed | unfold zstd_checked_zstd_validate_into_typed
  all_goals unfold zstd_checked_check_bounds_typed zstd_checked_zstd_flags_valid_p_typed
  . rw [dF (by omega), dT (by simp only [lB]; omega)]
  . rw [dF (by omega), dT (by simp only [lB]; omega)]
  . rw [dF (by omega), dF (by simp only [lB]; omega), dT (by simp only [lB]; exact hbad)]
  . rw [dF (by omega), dF (by simp only [lB]; omega)]; by_cases hlt4 : end_ - pos < 4
    . rw [dT hlt4]
    . rw [dF hlt4, dF (by rcases hbad with h | h; omega; simp only [h.1, lB])]
      rw [dT (by simp only [lB]; rcases hbad with h | h; omega; exact h.2)]
#print axioms zstd_invalid_args_and_truncation_universal

/-- Universal Theorem 5: `did-field-bytes` / `fcs-field-bytes` wire lengths, `Frame_Header_Descriptor`
    reserved bit 3 (`aFxAndInt fhd 8 != 0`) rejection (`-3`), and truncated `Window_Descriptor` /
    `DictID` / `FCS` rejection (`-3`) in `parse-zstd-header-core`. -/
theorem zstd_fhd_reserved_and_header_truncation_universal (buf mt : List Int) (pos end_ flags mw mf : Int) :
    (zstd_checked_did_field_bytes_typed 0 = 0 /\ zstd_checked_did_field_bytes_typed 1 = 1 /\
      zstd_checked_did_field_bytes_typed 2 = 2 /\ zstd_checked_did_field_bytes_typed 3 = 4) /\
    (zstd_checked_fcs_field_bytes_typed 0 0 = 0 /\ zstd_checked_fcs_field_bytes_typed 0 1 = 1 /\
      zstd_checked_fcs_field_bytes_typed 1 0 = 2 /\ zstd_checked_fcs_field_bytes_typed 1 1 = 2 /\
      zstd_checked_fcs_field_bytes_typed 2 0 = 4 /\ zstd_checked_fcs_field_bytes_typed 2 1 = 4 /\
      zstd_checked_fcs_field_bytes_typed 3 0 = 8 /\ zstd_checked_fcs_field_bytes_typed 3 1 = 8) /\
    (let fhd := zstd_checked_get_u8_typed buf (pos + 4)
     Ne (aFxAndInt fhd 8) 0 -> zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt
     = zstd_checked_meta_fail_typed mt (-3)) /\
    (let fhd := zstd_checked_get_u8_typed buf (pos + 4)
     let fcs_flag := aFxAndInt (aFxShrInt fhd 6) 3
     let single_seg := if aFxAndInt fhd 32 = 0 then 0 else 1
     let wd_bytes := if single_seg = 1 then 0 else 1
     let did_bytes := zstd_checked_did_field_bytes_typed (aFxAndInt fhd 3)
     let fcs_bytes := zstd_checked_fcs_field_bytes_typed fcs_flag single_seg
     let hdr_len := ((5 + wd_bytes) + did_bytes) + fcs_bytes
     end_ - pos < hdr_len -> zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt
     = zstd_checked_meta_fail_typed mt (-3)) := by
  refine (And.intro (by decide) (And.intro (by decide) (And.intro ?_ ?_)))
  . dsimp only; intro hres; unfold zstd_checked_parse_zstd_header_core_typed; dsimp only
    simp only [show (!(decide (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 8 = 0))) = true by
      simp only [hres, decide_false, Bool.not_false], reduceDIte]
  . dsimp only; intro hlt; unfold zstd_checked_parse_zstd_header_core_typed; dsimp only
    by_cases hres : aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 8 = 0
    . simp only [hres, decide_true, Bool.not_true, Bool.false_eq_true, reduceDIte, dite_eq_ite]
      simp only [hlt, reduceIte]
    . simp only [show (!(decide (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 8 = 0))) = true by
        simp only [hres, decide_false, Bool.not_false], reduceDIte]
#print axioms zstd_fhd_reserved_and_header_truncation_universal

/-- Universal Theorem 6: RFC 8878 s3.1.1.1.2 `Window_Size` formula exactness
    `(1 << (10 + exp)) + ((1 << (7 + exp)) * mantissa)` for all `0 <= wd <= 255`,
    with `zstd-window-size wd = -1` for out-of-range `wd`, plus exact boundary values
    (`wd = 0 -> 1024`, `wd = 1 -> 1152`, `wd = 16 -> 4096`, `wd = 175 -> 4026531840`). -/
theorem zstd_window_size_formula_universal (wd : Int) :
    ((wd < 0 \/ wd > 255) -> zstd_checked_zstd_window_size_typed wd = -1) /\
    (0 <= wd -> wd <= 255 ->
      let exp := (wd / 8).toNat
      let mant := wd % 8
      zstd_checked_zstd_window_size_typed wd = (2 : Int) ^ (10 + exp) + (2 : Int) ^ (7 + exp) * mant) /\
      zstd_checked_zstd_window_size_typed 0 = 1024 /\
      zstd_checked_zstd_window_size_typed 1 = 1152 /\
      zstd_checked_zstd_window_size_typed 16 = 4096 /\
      zstd_checked_zstd_window_size_typed 175 = 4026531840 := by
  have hform : forall w : Int, 0 <= w -> w <= 255 ->
      zstd_checked_zstd_window_size_typed w =
        (2 : Int) ^ (10 + (w / 8).toNat) + (2 : Int) ^ (7 + (w / 8).toNat) * (w % 8) := by
    intro w h0 h255
    unfold zstd_checked_zstd_window_size_typed
    have hcond : ((decide (w < 0)) || (decide (w > 255))) = false := by
      simp [show Not (w < 0) by omega, show Not (w > 255) by omega]
    simp only [hcond, Bool.false_eq_true, reduceDIte]
    rw [fdiv_pos_eq_ediv w 8 (by omega), fmod_pos_eq_emod w 8 (by omega),
        pow2_mul_exact 128 (w / 8) 31 (by omega) (by omega) (by omega)]
    have hpow7 : (128 : Int) * (2 : Int) ^ (w / 8).toNat = (2 : Int) ^ (7 + (w / 8).toNat) := by
      rw [Int.pow_add]; rfl
    have hpow10 : (2 : Int) ^ (7 + (w / 8).toNat) * 8 = (2 : Int) ^ (10 + (w / 8).toNat) := by
      rw [show (10 + (w / 8).toNat) = (7 + (w / 8).toNat) + 3 by omega, Int.pow_add 2 (7 + (w / 8).toNat) 3]; rfl
    rw [hpow7, Int.mul_add, hpow10]
  refine (And.intro ?_ (And.intro (hform wd) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  . intro hout; unfold zstd_checked_zstd_window_size_typed
    have hcond : ((decide (wd < 0)) || (decide (wd > 255))) = true := by
      rcases hout with h | h <;> simp [h]
    simp only [hcond, reduceDIte]
  . rw [hform 0 (by omega) (by omega)]; decide
  . rw [hform 1 (by omega) (by omega)]; decide
  . rw [hform 16 (by omega) (by omega)]; decide
  . rw [hform 175 (by omega) (by omega)]; decide
#print axioms zstd_window_size_formula_universal

/-- Universal Theorem 7: `FLAG-FORBID-DICT` (`-4`) and `Window_Size` bomb guard (`> max-window-bytes`
    or `> 4026531840` local reference-decoder `windowLog 31` 3.75 GiB policy ceiling -> `-4`;
    RFC 8878 s3.1.1.1.2 represents up to 3.75 TiB at `wd = 0xFF`) in `parse-zstd-header-core`. -/
theorem zstd_window_bomb_and_forbid_dict_universal (buf mt : List Int) (pos end_ flags mw mf : Int) :
    let fhd := zstd_checked_get_u8_typed buf (pos + 4)
    let fcs_flag := aFxAndInt (aFxShrInt fhd 6) 3
    let single_seg := if aFxAndInt fhd 32 = 0 then 0 else 1
    let wd_bytes := if single_seg = 1 then 0 else 1
    let did_bytes := zstd_checked_did_field_bytes_typed (aFxAndInt fhd 3)
    let fcs_bytes := zstd_checked_fcs_field_bytes_typed fcs_flag single_seg
    let hdr_len := ((5 + wd_bytes) + did_bytes) + fcs_bytes
    let fcs_pos := ((pos + 5) + wd_bytes) + did_bytes
    let fcs_val := zstd_checked_read_fcs_typed buf fcs_pos fcs_bytes
    let win_raw := zstd_checked_zstd_window_size_typed (zstd_checked_get_u8_typed buf (pos + 5))
    (aFxAndInt fhd 8 = 0 -> Not (end_ - pos < hdr_len) -> did_bytes > 0 -> zstd_checked_flag_set_p_typed flags 2 = true
    -> zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt = zstd_checked_meta_fail_typed mt (-4)) /\
    (aFxAndInt fhd 8 = 0 -> Not (end_ - pos < hdr_len) -> (did_bytes > 0 -> zstd_checked_flag_set_p_typed flags 2
      = false) -> aFxAndInt fhd 32 = 0 -> 0 <= fcs_val -> (fcs_bytes > 0 -> fcs_val <= mf) -> (win_raw > mw \/ win_raw >
      4026531840) -> zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt
      = zstd_checked_meta_fail_typed mt (-4)) := by
  dsimp only
  constructor
  . intro hres hlen hdid hflg; unfold zstd_checked_parse_zstd_header_core_typed; dsimp only
    simp only [dite_eq_ite, hres, decide_true, Bool.not_true, Bool.false_eq_true, hlen, hdid, hflg, reduceIte]
  . intro hres hlen hnodict hss0 hfcs0 hfcs_cap hbomb; unfold zstd_checked_parse_zstd_header_core_typed; dsimp only
    simp only [dite_eq_ite, hres, hss0, reduceIte, show Not ((0 : Int) = 1) by omega,
               decide_true, decide_false, Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.true_and] at *
    simp only [hlen, reduceIte]
    have hdict_f : (if zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3) > 0
        then zstd_checked_flag_set_p_typed flags 2 else false) = false := by
      by_cases hd : zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3) > 0
      . simp only [hd, reduceIte, hnodict hd]
      . simp only [hd, reduceIte]
    have hfcs_ok : ((decide ((if zstd_checked_fcs_field_bytes_typed
        (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3) 0 > 0 then (1 : Int) else 0) = 1)) &&
      (decide (zstd_checked_read_fcs_typed buf
        ((pos + 5 + 1) + zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3))
        (zstd_checked_fcs_field_bytes_typed (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3)
            0) > mf))) = false := by
      by_cases hfb : zstd_checked_fcs_field_bytes_typed (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4))
          6) 3) 0 > 0
      . have hle := hfcs_cap hfb; simp only [hfb, reduceIte, decide_true, Bool.true_and, decide_eq_false_iff_not]; omega
      . simp only [hfb, reduceIte, show Not ((0 : Int) = 1) by omega, decide_false, Bool.false_and]
    have hbomb_b : ((decide (zstd_checked_zstd_window_size_typed (zstd_checked_get_u8_typed buf (pos + 5)) > mw)) ||
        (decide (zstd_checked_zstd_window_size_typed (zstd_checked_get_u8_typed buf (pos + 5)) >
            4026531840))) = true := by
      rcases hbomb with h | h <;> simp only [h, decide_true, Bool.true_or, Bool.or_true]
    simp only [hdict_f, Bool.false_eq_true, show Not (zstd_checked_read_fcs_typed buf
        ((pos + 5 + 1) + zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3))
        (zstd_checked_fcs_field_bytes_typed (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3)
            0) < 0) by omega,
      hfcs_ok, hbomb_b, reduceIte]
#print axioms zstd_window_bomb_and_forbid_dict_universal

/-- Universal Theorem 8: `Frame_Content_Size` exact decoding across 0/1/2 (`+256`)/4/8-byte wire
    encodings in `read-fcs`, including 61-bit fixnum overflow protection (`hi >= 268435456 -> -5`,
    else exact `0 <= hi * 4294967296 + lo < 2^60`), and `-5` on invalid `fcs-bytes`. -/
theorem zstd_fcs_decoding_and_overflow_universal (buf : List Int) (p fcs_bytes : Int) :
    zstd_checked_read_fcs_typed buf p 0 = 0 /\
    zstd_checked_read_fcs_typed buf p 1 = zstd_checked_get_u8_typed buf p /\
    zstd_checked_read_fcs_typed buf p 2 = zstd_checked_get_le16_typed buf p + 256 /\
    zstd_checked_read_fcs_typed buf p 4 = zstd_checked_get_le32_typed buf p /\
    (zstd_checked_get_le32_typed buf (p + 4) >= 268435456 -> zstd_checked_read_fcs_typed buf p 8 = -5) /\
    (zstd_checked_get_le32_typed buf (p + 4) < 268435456 -> zstd_checked_read_fcs_typed buf p 8
      = zstd_checked_get_le32_typed buf (p + 4) * 4294967296 + zstd_checked_get_le32_typed buf p /\ 0 <=
      zstd_checked_read_fcs_typed buf p 8 /\ zstd_checked_read_fcs_typed buf p 8 < 1152921504606846976) /\
    (Ne fcs_bytes 0 -> Ne fcs_bytes 1 -> Ne fcs_bytes 2 -> Ne fcs_bytes 4 -> Ne fcs_bytes 8 ->
      zstd_checked_read_fcs_typed buf p fcs_bytes = -5) := by
  have hlo := get_le32_bounds buf p; have hhi := get_le32_bounds buf (p + 4); unfold zstd_checked_read_fcs_typed
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro (fun hge => ?_) (And.intro
    (fun hlt => ?_) (fun h0 h1 h2 h4 h8 => ?_))))))
  . rw [dF (by decide), dF (by decide), dF (by decide), dF (by decide), dT rfl]; dsimp only; rw [dT hge]
  . rw [dF (by decide), dF (by decide), dF (by decide), dF (by decide), dT rfl]; dsimp only; rw [dF (by omega)]
    exact And.intro rfl (And.intro (by omega) (by omega))
  . rw [dF h0, dF h1, dF h2, dF h4, dF h8]
#print axioms zstd_fcs_decoding_and_overflow_universal

/-- Universal Theorem 9: `Frame_Content_Size` overflow (`fcs < 0`), `max-content-size` cap
    (`has_fcs = 1 /\ fcs > mf`), and `Single_Segment` window cap (`single_seg = 1 /\ (fcs > mw \/
    fcs > 4026531840)` local reference-decoder `windowLog 31` 3.75 GiB policy ceiling)
    all reject with `-5` (`meta-fail`) in `parse-zstd-header-core`. -/
theorem zstd_fcs_cap_and_single_segment_window_universal (buf mt : List Int) (pos end_ flags mw mf : Int) :
    let fhd := zstd_checked_get_u8_typed buf (pos + 4)
    let fcs_flag := aFxAndInt (aFxShrInt fhd 6) 3
    let single_seg := if aFxAndInt fhd 32 = 0 then 0 else 1
    let wd_bytes := if single_seg = 1 then 0 else 1
    let did_bytes := zstd_checked_did_field_bytes_typed (aFxAndInt fhd 3)
    let fcs_bytes := zstd_checked_fcs_field_bytes_typed fcs_flag single_seg
    let hdr_len := ((5 + wd_bytes) + did_bytes) + fcs_bytes
    let fcs_pos := ((pos + 5) + wd_bytes) + did_bytes
    let fcs_val := zstd_checked_read_fcs_typed buf fcs_pos fcs_bytes
    aFxAndInt fhd 8 = 0 -> Not (end_ - pos < hdr_len) -> (did_bytes > 0 -> zstd_checked_flag_set_p_typed flags 2
    = false) -> (fcs_val < 0 \/ (fcs_bytes > 0 /\ fcs_val > mf) \/ (single_seg = 1 /\ (fcs_val > mw \/ fcs_val >
    4026531840))) -> zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt
    = zstd_checked_meta_fail_typed mt (-5) := by
  dsimp only
  intro hres hlen hnodict hbad
  unfold zstd_checked_parse_zstd_header_core_typed
  dsimp only
  by_cases h32 : aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 32 = 0 <;>
  . simp only [dite_eq_ite, hres, h32, reduceIte, show Not ((0 : Int) = 1) by omega,
               show Not ((1 : Int) = 0) by omega, decide_true, decide_false,
               Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.true_and] at *
    have hdict_f : (if zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3) > 0
        then zstd_checked_flag_set_p_typed flags 2 else false) = false := by
      by_cases hd : zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3) > 0
      . simp only [hd, reduceIte, hnodict hd]
      . simp only [hd, reduceIte]
    simp only [hlen, hdict_f, Bool.false_eq_true, reduceIte]
    rcases hbad with hneg | hfg | hsw
    . simp only [hneg, reduceIte]
    . split
      . rfl
      . simp only [hfg.1, reduceIte, decide_true, hfg.2, Bool.true_and]
    . have hss1 := hsw.1; have hwin := hsw.2; clear hsw
      first
      | contradiction
      | (rcases hwin with h | h <;> simp only [h, decide_true, Bool.true_or, Bool.or_true, reduceIte, ite_self])
#print axioms zstd_fcs_cap_and_single_segment_window_universal

/-- Universal Theorem 10: valid RFC 8878 Zstandard frame header writes exact metadata slots
    `[hdr_end, win_raw, has_fcs, fcs_val, has_cksum, has_dict, 0, 0, hdr_end, fseen]` into `meta`. -/
theorem zstd_header_success_metadata_universal
    (buf mt : List Int) (pos end_ flags mw mf : Int) :
    let fhd := zstd_checked_get_u8_typed buf (pos + 4)
    let fcs_flag := aFxAndInt (aFxShrInt fhd 6) 3
    let single_seg := if aFxAndInt fhd 32 = 0 then 0 else 1
    let has_cksum := if aFxAndInt fhd 4 = 0 then 0 else 1
    let wd_bytes := if single_seg = 1 then 0 else 1
    let did_bytes := zstd_checked_did_field_bytes_typed (aFxAndInt fhd 3)
    let fcs_bytes := zstd_checked_fcs_field_bytes_typed fcs_flag single_seg
    let hdr_len := ((5 + wd_bytes) + did_bytes) + fcs_bytes
    let has_dict := if did_bytes > 0 then 1 else 0
    let has_fcs := if fcs_bytes > 0 then 1 else 0
    let fcs_pos := ((pos + 5) + wd_bytes) + did_bytes
    let fcs_val := zstd_checked_read_fcs_typed buf fcs_pos fcs_bytes
    let win_raw := if single_seg = 1 then fcs_val else zstd_checked_zstd_window_size_typed (zstd_checked_get_u8_typed
        buf (pos + 5))
    let hdr_end := pos + hdr_len
    let fseen := ((single_seg * 2) + (has_cksum * 4)) + (has_dict * 8)
    aFxAndInt fhd 8 = 0 -> Not (end_ - pos < hdr_len) ->
    (did_bytes > 0 -> zstd_checked_flag_set_p_typed flags 2 = false) ->
    0 <= fcs_val -> (has_fcs = 1 -> fcs_val <= mf) ->
    (single_seg = 1 -> fcs_val <= mw /\ fcs_val <= 4026531840) ->
    (single_seg = 0 -> win_raw <= mw /\ win_raw <= 4026531840) ->
    zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt =
      zstd_checked_meta_write_typed mt hdr_end win_raw has_fcs fcs_val has_cksum has_dict 0 0 hdr_end fseen := by
  dsimp only
  intro hres hlen hnodict hfcs0 hfcs_cap hss1 hss0
  unfold zstd_checked_parse_zstd_header_core_typed
  dsimp only
  by_cases h32 : aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 32 = 0
  . simp only [dite_eq_ite, hres, h32, reduceIte, show Not ((0 : Int) = 1) by omega,
               decide_true, decide_false, Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.true_and] at *
    have hdict_f : (if zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3) > 0
        then zstd_checked_flag_set_p_typed flags 2 else false) = false := by
      by_cases hd : zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3) > 0
      . simp only [hd, reduceIte, hnodict hd]
      . simp only [hd, reduceIte]
    have hc1 : ((decide ((if zstd_checked_fcs_field_bytes_typed
        (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3) 0 > 0 then (1 : Int) else 0) = 1)) &&
      (decide (zstd_checked_read_fcs_typed buf
        ((pos + 5 + 1) + zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3))
        (zstd_checked_fcs_field_bytes_typed (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3)
            0) > mf))) = false := by
      by_cases hf : (if zstd_checked_fcs_field_bytes_typed
          (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3) 0 > 0 then (1 : Int) else 0) = 1
      . have hle := hfcs_cap hf; simp only [hf, decide_true, Bool.true_and, decide_eq_false_iff_not]; omega
      . simp only [hf, decide_false, Bool.false_and]
    have h1 := (hss0 trivial).1; have h2 := (hss0 trivial).2
    simp only [hlen, hdict_f, Bool.false_eq_true, Int.not_lt.mpr hfcs0, hc1,
               Int.not_lt.mpr h1, Int.not_lt.mpr h2, decide_false, Bool.or_self, reduceIte]
  . simp only [dite_eq_ite, hres, h32, reduceIte, show Not ((1 : Int) = 0) by omega,
               decide_true, decide_false, Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.true_and] at *
    have hdict_f : (if zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3) > 0
        then zstd_checked_flag_set_p_typed flags 2 else false) = false := by
      by_cases hd : zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3) > 0
      . simp only [hd, reduceIte, hnodict hd]
      . simp only [hd, reduceIte]
    have hc1 : ((decide ((if zstd_checked_fcs_field_bytes_typed
        (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3) 1 > 0 then (1 : Int) else 0) = 1)) &&
      (decide (zstd_checked_read_fcs_typed buf
        ((pos + 5 + 0) + zstd_checked_did_field_bytes_typed (aFxAndInt (zstd_checked_get_u8_typed buf (pos + 4)) 3))
        (zstd_checked_fcs_field_bytes_typed (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3)
            1) > mf))) = false := by
      by_cases hf : (if zstd_checked_fcs_field_bytes_typed
          (aFxAndInt (aFxShrInt (zstd_checked_get_u8_typed buf (pos + 4)) 6) 3) 1 > 0 then (1 : Int) else 0) = 1
      . have hle := hfcs_cap hf; simp only [hf, decide_true, Bool.true_and, decide_eq_false_iff_not]; omega
      . simp only [hf, decide_false, Bool.false_and]
    have h1 := (hss1 trivial).1; have h2 := (hss1 trivial).2
    simp only [hlen, hdict_f, Bool.false_eq_true, Int.not_lt.mpr hfcs0, hc1,
               Int.not_lt.mpr h1, Int.not_lt.mpr h2, decide_false, Bool.or_self, reduceIte]
#print axioms zstd_header_success_metadata_universal

/-- Universal Theorem 11: RFC 8878 block-header helpers (`bh-type`, `bh-wire-len`, `bh-regen-len`)
    and `block-step-err` exactness: reserved `Block_Type == 3` (`-6`), `Block_Type == 2` under
    `FLAG-FORBID-COMPRESSED` (`-10`), `Block_Size > bmax` (`-6`), truncated wire payload (`-6`),
    Raw/RLE decoded overflow (`-8`), and `0` on valid block step. -/
theorem zstd_block_header_helpers_and_step_err_universal (bh avail flags bmax max_fcs raw_rle : Int) :
    let btype := zstd_checked_bh_type_typed bh
    let bsize := bh / 8
    (btype = (bh / 2) % 4 /\ 0 <= btype /\ btype <= 3) /\
    (zstd_checked_bh_wire_len_typed bh = if btype = 1 then 1 else bsize) /\
    (zstd_checked_bh_regen_len_typed bh = if btype < 2 then bsize else 0) /\
    (btype = 3 -> zstd_checked_block_step_err_typed bh avail flags bmax max_fcs raw_rle = -6) /\
    (btype = 2 -> zstd_checked_flag_set_p_typed flags 8 = true -> zstd_checked_block_step_err_typed bh avail flags bmax
      max_fcs raw_rle = -10) /\
    (Ne btype 3 -> Not (btype = 2 /\ zstd_checked_flag_set_p_typed flags 8 = true) -> (bsize > bmax \/
      zstd_checked_bh_wire_len_typed bh > avail) -> zstd_checked_block_step_err_typed bh avail flags bmax max_fcs
      raw_rle = -6) /\
    (btype < 2 -> bsize <= bmax -> zstd_checked_bh_wire_len_typed bh <= avail -> bsize > max_fcs - raw_rle ->
      zstd_checked_block_step_err_typed bh avail flags bmax max_fcs raw_rle = -8) /\
    (Ne btype 3 -> Not (btype = 2 /\ zstd_checked_flag_set_p_typed flags 8 = true) -> bsize <= bmax ->
      zstd_checked_bh_wire_len_typed bh <= avail -> (btype < 2 -> bsize <= max_fcs - raw_rle) ->
      zstd_checked_block_step_err_typed bh avail flags bmax max_fcs raw_rle = 0) := by
  dsimp only
  have hbt : zstd_checked_bh_type_typed bh = (bh / 2) % 4 := by
    unfold zstd_checked_bh_type_typed; rw [fdiv_pos_eq_ediv bh 2 (by omega), fmod_pos_eq_emod (bh / 2) 4 (by omega)]
  have hfd8 : Int.fdiv bh 8 = bh / 8 := fdiv_pos_eq_ediv bh 8 (by omega)
  refine And.intro (And.intro hbt (by rw [hbt]; omega)) (And.intro ?_ (And.intro ?_ (And.intro (fun h3 => ?_)
    (And.intro (fun h2 hflg => ?_) (And.intro (fun hne3 hnc hbad => ?_) (And.intro (fun hlt2 hbm hav hov => ?_)
    (fun hne3 hnc hbm hav hrr => ?_)))))))
  . unfold zstd_checked_bh_wire_len_typed; rw [hfd8]; simp only [dite_eq_ite]
  . unfold zstd_checked_bh_regen_len_typed; rw [hfd8]; simp only [dite_eq_ite]
  all_goals unfold zstd_checked_block_step_err_typed; dsimp only
  . rw [dT h3]
  . rw [dF (by omega), dT (by simp only [lB]; exact And.intro h2 hflg)]
  . rw [hfd8, dF hne3]; cases hf : zstd_checked_flag_set_p_typed flags 8 <;> simp only [hf, lB] at hnc
    all_goals rw [dF (by simp only [lB, hf] <;> omega)]; by_cases h1 : bh / 8 > bmax
    all_goals first | rw [dT h1] | rw [dF h1, dT (by omega)]
  . rw [hfd8, dF (by omega), dF (by simp only [lB]; intro h; omega), dF (by omega), dF (by omega)]
    rw [dT (by simp only [lB]; omega)]
  . rw [hfd8, dF hne3]; cases hf : zstd_checked_flag_set_p_typed flags 8 <;> simp only [hf, lB] at hnc
    all_goals rw [dF (by simp only [lB, hf] <;> omega), dF (by omega), dF (by omega), dF (by simp only [lB]; omega)]
#print axioms zstd_block_header_helpers_and_step_err_universal

/-- Universal Theorem 12: `scan-blocks-loop` rejects exhausted fuel (`rem = 0 -> -6`),
    truncated `< 3 B` block header (`-6`), `max-blocks` DoS cap (`bcount >= max_blocks -> -7`),
    and any negative `block-step-err` (`meta-fail mt err`). -/
theorem zstd_scan_blocks_truncation_and_max_blocks_universal (buf mt : List Int) (cur end_ flags bmax max_fcs max_blocks
    bcount raw_rle rem : Int) (saw_comp saw_rr : Bool) (hrem : rem >= 0) :
    (rem = 0 -> zstd_checked_scan_blocks_loop_typed buf cur end_ flags bmax max_fcs max_blocks bcount raw_rle saw_comp
      saw_rr rem mt hrem = zstd_checked_meta_fail_typed mt (-6)) /\
    (0 < rem -> end_ - cur < 3 -> zstd_checked_scan_blocks_loop_typed buf cur end_ flags bmax max_fcs max_blocks bcount
      raw_rle saw_comp saw_rr rem mt hrem = zstd_checked_meta_fail_typed mt (-6)) /\
    (0 < rem -> 3 <= end_ - cur -> bcount >= max_blocks -> zstd_checked_scan_blocks_loop_typed buf cur end_ flags bmax
      max_fcs max_blocks bcount raw_rle saw_comp saw_rr rem mt hrem = zstd_checked_meta_fail_typed mt (-7)) /\
    (0 < rem -> 3 <= end_ - cur -> bcount < max_blocks ->
      let bh := zstd_checked_get_le24_typed buf cur
      let err := zstd_checked_block_step_err_typed bh (end_ - (cur + 3)) flags bmax max_fcs raw_rle
      err < 0 -> zstd_checked_scan_blocks_loop_typed buf cur end_ flags bmax max_fcs max_blocks bcount raw_rle saw_comp
      saw_rr rem mt hrem = zstd_checked_meta_fail_typed mt err) := by
  refine (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro h0; unfold zstd_checked_scan_blocks_loop_typed; simp only [show rem <= 0 by omega, reduceDIte]
  . intro hpos hlt3; unfold zstd_checked_scan_blocks_loop_typed
    simp only [show Not (rem <= 0) by omega, hlt3, reduceDIte]
  . intro hpos hge3 hmb; unfold zstd_checked_scan_blocks_loop_typed
    simp only [show Not (rem <= 0) by omega, show Not (end_ - cur < 3) by omega, hmb, reduceDIte]
  . intro hpos hge3 hltm; dsimp only; intro herr; unfold zstd_checked_scan_blocks_loop_typed
    simp only [show Not (rem <= 0) by omega, show Not (end_ - cur < 3) by omega,
               show Not (bcount >= max_blocks) by omega, herr, reduceDIte]
#print axioms zstd_scan_blocks_truncation_and_max_blocks_universal

/-- Universal Theorem 13: block-chain continuation and missing `Last_Block` (`-6`) in `scan-blocks-loop`.
    A valid `Last_Block == 1` block calls `finish-zstd-frame`; a valid non-last block (`bh % 2 != 1`)
    with `next_cur >= end_` rejects with `-6`, and with `next_cur < end_` advances `scan-blocks-loop`
    cleanly (updating `cur`, `bcount + 1`, `raw_rle + bh_regen_len`, `saw_comp`, `saw_rr`, `rem - 1`). -/
theorem zstd_scan_blocks_continuation_and_missing_last_universal (buf mt : List Int) (cur end_ flags bmax max_fcs
    max_blocks bcount raw_rle rem : Int) (saw_comp saw_rr : Bool) (hrem : rem >= 0) (hpos : 0 < rem) (hge3 : 3 <= end_
      - cur) (hltm : bcount < max_blocks) :
    let bh := zstd_checked_get_le24_typed buf cur
    let err := zstd_checked_block_step_err_typed bh (end_ - (cur + 3)) flags bmax max_fcs raw_rle
    let next_cur := (cur + 3) + zstd_checked_bh_wire_len_typed bh
    let nb := bcount + 1
    let nr := raw_rle + zstd_checked_bh_regen_len_typed bh
    let sc := if saw_comp then true else decide (zstd_checked_bh_type_typed bh = 2)
    let sr := if saw_rr then true else decide (zstd_checked_bh_type_typed bh < 2)
    (err = 0 -> bh % 2 = 1 -> zstd_checked_scan_blocks_loop_typed buf cur end_ flags bmax max_fcs max_blocks bcount
    raw_rle saw_comp saw_rr rem mt hrem = zstd_checked_finish_zstd_frame_typed end_ next_cur flags nb nr sc sr mt) /\
    (err = 0 -> Ne (bh % 2) 1 -> next_cur >= end_ -> zstd_checked_scan_blocks_loop_typed buf cur end_ flags bmax max_fcs
      max_blocks bcount raw_rle saw_comp saw_rr rem mt hrem = zstd_checked_meta_fail_typed mt (-6)) /\
    (err = 0 -> Ne (bh % 2) 1 -> next_cur < end_ -> zstd_checked_scan_blocks_loop_typed buf cur end_ flags bmax max_fcs
      max_blocks bcount raw_rle saw_comp saw_rr rem mt hrem = zstd_checked_scan_blocks_loop_typed buf next_cur end_
      flags bmax max_fcs max_blocks nb nr sc sr (rem - 1) mt (by omega)) := by
  dsimp only
  have hmod2 : Int.fmod (zstd_checked_get_le24_typed buf cur) 2 = zstd_checked_get_le24_typed buf cur % 2 :=
    fmod_pos_eq_emod _ 2 (by omega)
  refine (And.intro ?_ (And.intro ?_ ?_))
  . intro herr hlast; unfold zstd_checked_scan_blocks_loop_typed
    simp only [show Not (rem <= 0) by omega, show Not (end_ - cur < 3) by omega,
               show Not (bcount >= max_blocks) by omega, herr, show Not ((0 : Int) < 0) by omega,
               hmod2, hlast, reduceDIte, dite_eq_ite, reduceIte]
  . intro herr hnl hge; unfold zstd_checked_scan_blocks_loop_typed
    simp only [show Not (rem <= 0) by omega, show Not (end_ - cur < 3) by omega,
               show Not (bcount >= max_blocks) by omega, herr, show Not ((0 : Int) < 0) by omega,
               hmod2, hnl, hge, reduceDIte]
  . intro herr hnl hlt
    conv => lhs; rw [zstd_checked_scan_blocks_loop_typed]
    simp only [show Not (rem <= 0) by omega, show Not (end_ - cur < 3) by omega,
               show Not (bcount >= max_blocks) by omega, herr, show Not ((0 : Int) < 0) by omega,
               hmod2, hnl, show Not ((cur + 3) + zstd_checked_bh_wire_len_typed (zstd_checked_get_le24_typed buf cur) >=
                   end_) by omega,
               reduceDIte, dite_eq_ite, reduceIte]
#print axioms zstd_scan_blocks_continuation_and_missing_last_universal

/-- Universal Theorem 14: `finish-zstd-frame` exactness on mixed or Raw/RLE-only `raw_rle > fcs`
    bound (`-8`), Raw/RLE-only exact FCS mismatch (`-8`), truncated 4-byte `Content_Checksum`
    trailer (`-6`), trailing bytes unless `FLAG-ALLOW-TRAILING` (`-11`), and final success metadata
    (`rc = frame_end`, updated `flags_seen`). -/
theorem zstd_finish_frame_fcs_checksum_and_trailing_universal (mt : List Int) (end_ after_blocks flags bcount raw_rle :
    Int) (saw_comp saw_rr : Bool) :
    let win := zstd_checked_get_i64_typed mt 1
    let has_fcs := zstd_checked_get_i64_typed mt 2
    let fcs := zstd_checked_get_i64_typed mt 3
    let has_cksum := zstd_checked_get_i64_typed mt 4
    let has_dict := zstd_checked_get_i64_typed mt 5
    let base_fseen := zstd_checked_get_i64_typed mt 9
    let frame_end := if has_cksum = 1 then after_blocks + 4 else after_blocks
    let fseen := (base_fseen + if saw_comp then 16 else 0) + if saw_rr then 32 else 0
    (has_fcs = 1 -> raw_rle > fcs -> zstd_checked_finish_zstd_frame_typed end_ after_blocks flags bcount raw_rle
    saw_comp saw_rr mt = zstd_checked_meta_fail_typed mt (-8)) /\
    (saw_comp = false -> has_fcs = 1 -> Ne raw_rle fcs -> zstd_checked_finish_zstd_frame_typed end_ after_blocks flags
      bcount raw_rle saw_comp saw_rr mt = zstd_checked_meta_fail_typed mt (-8)) /\
    (Not (has_fcs = 1 /\ (raw_rle > fcs \/ (saw_comp = false /\ Ne raw_rle fcs))) -> has_cksum = 1 -> end_
      - after_blocks < 4 -> zstd_checked_finish_zstd_frame_typed end_ after_blocks flags bcount raw_rle saw_comp saw_rr
      mt = zstd_checked_meta_fail_typed mt (-6)) /\
    (Not (has_fcs = 1 /\ (raw_rle > fcs \/ (saw_comp = false /\ Ne raw_rle fcs))) -> (has_cksum = 1 -> 4 <= end_
      - after_blocks) -> frame_end < end_ -> zstd_checked_flag_set_p_typed flags 1 = false ->
      zstd_checked_finish_zstd_frame_typed end_ after_blocks flags bcount raw_rle saw_comp saw_rr mt
      = zstd_checked_meta_fail_typed mt (-11)) /\
    (Not (has_fcs = 1 /\ (raw_rle > fcs \/ (saw_comp = false /\ Ne raw_rle fcs))) -> (has_cksum = 1 -> 4 <= end_
      - after_blocks) -> (frame_end < end_ -> zstd_checked_flag_set_p_typed flags 1 = true) ->
      zstd_checked_finish_zstd_frame_typed end_ after_blocks flags bcount raw_rle saw_comp saw_rr mt
      = zstd_checked_meta_write_typed mt frame_end win has_fcs fcs has_cksum has_dict bcount raw_rle frame_end fseen) :=
      by
  dsimp only; unfold zstd_checked_finish_zstd_frame_typed; dsimp only
  refine And.intro (fun hf hgt => ?_) (And.intro (fun hsc hf hne => ?_) (And.intro (fun hn hck hlt4 => ?_)
    (And.intro (fun hn hck htr hnflg => ?_) (fun hn hck hok => ?_))))
  . rw [dT (by simp only [lB]; exact And.intro hf (Or.inl hgt))]
  . rw [dT (by simp only [lB, hsc]; omega)]
  all_goals rw [dF (by simp only [lB]; exact fun h => hn (And.intro h.1
    (h.2.imp_right fun h2 => And.intro h2.1 (Int.ne_of_lt h2.2))))]
  . rw [dT (by simp only [lB]; exact And.intro hck hlt4)]
  . rw [dF (by simp only [lB]; intro h; have := hck h.1; omega)]
    rw [dT (by simp only [lB, dite_eq_ite]; exact And.intro htr hnflg)]
  . rw [dF (by simp only [lB]; intro h; have := hck h.1; omega)]
    rw [dF (by simp only [lB, dite_eq_ite]; exact fun h => absurd (hok h.1) (by rw [h.2]; decide))]; rfl
#print axioms zstd_finish_frame_fcs_checksum_and_trailing_universal

/-- Universal Theorem 15: RFC 8878 s3.1.2 skippable frame (`0x184D2A50..5F`) validation:
    `FLAG-FORBID-SKIPPABLE` (`-9`), `< 8 B` truncation (`-9`), oversized `skip_size > avail` (`-9`),
    trailing bytes unless `FLAG-ALLOW-TRAILING` (`-11`), valid skippable metadata (`rc = next_pos`,
    `flags_seen = 1`), and direct dispatch from `zstd-validate-into`. -/
theorem zstd_skippable_frame_policy_and_bounds_universal (buf mt : List Int) (pos end_ flags mw mf mb : Int) :
    let skip_sz := zstd_checked_get_le32_typed buf (pos + 4)
    let avail := (end_ - pos) - 8
    let next_pos := (pos + 8) + skip_sz
    (zstd_checked_flag_set_p_typed flags 4 = true -> zstd_checked_validate_skippable_core_typed buf pos end_ flags mt
    = zstd_checked_meta_fail_typed mt (-9)) /\
    (zstd_checked_flag_set_p_typed flags 4 = false -> end_ - pos < 8 -> zstd_checked_validate_skippable_core_typed buf
      pos end_ flags mt = zstd_checked_meta_fail_typed mt (-9)) /\
    (zstd_checked_flag_set_p_typed flags 4 = false -> 8 <= end_ - pos -> skip_sz > avail ->
      zstd_checked_validate_skippable_core_typed buf pos end_ flags mt = zstd_checked_meta_fail_typed mt (-9)) /\
    (zstd_checked_flag_set_p_typed flags 4 = false -> 8 <= end_ - pos -> skip_sz <= avail -> next_pos < end_ ->
      zstd_checked_flag_set_p_typed flags 1 = false -> zstd_checked_validate_skippable_core_typed buf pos end_ flags mt
      = zstd_checked_meta_fail_typed mt (-11)) /\
    (zstd_checked_flag_set_p_typed flags 4 = false -> 8 <= end_ - pos -> skip_sz <= avail -> (next_pos < end_ ->
      zstd_checked_flag_set_p_typed flags 1 = true) -> zstd_checked_validate_skippable_core_typed buf pos end_ flags mt
      = zstd_checked_meta_write_typed mt next_pos 0 0 0 0 0 0 0 next_pos 1) /\
    (10 <= aI64VecLenTyped mt -> 0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf -> 0 <= flags -> flags <= 15 -> 0
      <= mw -> 0 <= mf -> 0 <= mb -> zstd_checked_zstd_is_skippable_p_typed buf pos end_ = true ->
      zstd_checked_zstd_validate_into_typed buf pos end_ flags mw mf mb mt = zstd_checked_validate_skippable_core_typed
      buf pos end_ flags mt) := by
  dsimp only
  have hnn := u8_len_nonneg buf
  refine And.intro (fun hf4 => ?_) (And.intro (fun hf4 hlt8 => ?_) (And.intro (fun hf4 hge8 hov => ?_) (And.intro
    (fun hf4 hge8 hle htr hnf1 => ?_) (And.intro (fun hf4 hge8 hle hok => ?_)
    (fun hmt hp0 hpe heu hf0 hf15 hmw hmf hmb hsk => ?_)))))
  all_goals try unfold zstd_checked_validate_skippable_core_typed; dsimp only
  . rw [dT hf4]
  . rw [dF (by simp only [hf4, lB]), dT hlt8]
  . rw [dF (by simp only [hf4, lB]), dF (by omega), dT hov]
  . rw [dF (by simp only [hf4, lB]), dF (by omega), dF (by omega), dT (by simp only [lB]; exact And.intro htr hnf1)]
  . rw [dF (by simp only [hf4, lB]), dF (by omega), dF (by omega)]
    rw [dF (by simp only [lB]; exact fun h => absurd (hok h.1) (by rw [h.2]; decide))]
  . have hge4 : 4 <= end_ - pos := ((zstd_magic_and_skippable_exact_universal buf pos end_).2.1.mp hsk).2.2.2.1
    unfold zstd_checked_zstd_validate_into_typed zstd_checked_check_bounds_typed zstd_checked_zstd_flags_valid_p_typed
    rw [dF (by omega), dF (by simp only [lB]; omega), dF (by omega), dT hsk]; rfl
#print axioms zstd_skippable_frame_policy_and_bounds_universal

private theorem i64_dite_len {P : Prop} [Decidable P] (a : P -> List Int) (b : Not P -> List Int) (k : Int)
    (ha : forall h, aI64VecLenTyped (a h) = k) (hb : forall h, aI64VecLenTyped (b h) = k) :
    aI64VecLenTyped (dite P a b) = k := by
  by_cases h : P
  . simp only [h, reduceDIte]; exact ha h
  . simp only [h, reduceDIte]; exact hb h

private theorem finish_zstd_frame_len (end_ ab flags bc rr : Int) (sc sr : Bool) (mt : List Int) :
    aI64VecLenTyped (zstd_checked_finish_zstd_frame_typed end_ ab flags bc rr sc sr mt) = aI64VecLenTyped mt := by
  unfold zstd_checked_finish_zstd_frame_typed; dsimp only
  apply i64_dite_len <;> intro _
  . exact meta_fail_len mt (-8)
  . apply i64_dite_len <;> intro _
    . exact meta_fail_len mt (-6)
    . apply i64_dite_len <;> intro _
      . exact meta_fail_len mt (-11)
      . exact meta_write_len mt _ _ _ _ _ _ _ _ _ _

private theorem scan_blocks_loop_len_aux (n : Nat) :
    forall (buf mt : List Int) (cur end_ flags bmax mf mb bc rr rem : Int) (sc sr : Bool) (hrem : rem >= 0), rem = (n :
      Int) -> aI64VecLenTyped (zstd_checked_scan_blocks_loop_typed buf cur end_ flags bmax mf mb bc rr sc sr rem mt
      hrem) = aI64VecLenTyped mt := by
  induction n with
  | zero =>
    intro buf mt cur end_ flags bmax mf mb bc rr rem sc sr hrem hreq; unfold zstd_checked_scan_blocks_loop_typed
    simp only [show rem <= 0 by omega, reduceDIte]; exact meta_fail_len mt (-6)
  | succ n ih =>
    intro buf mt cur end_ flags bmax mf mb bc rr rem sc sr hrem hreq; unfold zstd_checked_scan_blocks_loop_typed
    simp only [show Not (rem <= 0) by omega, reduceDIte]; apply i64_dite_len <;> intro _
    . exact meta_fail_len mt (-6)
    . apply i64_dite_len <;> intro _
      . exact meta_fail_len mt (-7)
      . apply i64_dite_len <;> intro _
        . exact meta_fail_len mt _
        . apply i64_dite_len <;> intro _
          . exact finish_zstd_frame_len _ _ _ _ _ _ _ mt
          . apply i64_dite_len <;> intro _
            . exact meta_fail_len mt (-6)
            . exact ih buf mt _ _ _ _ _ _ _ _ (rem - 1) _ _ (by omega) (by omega)

private theorem parse_zstd_header_core_len (buf mt : List Int) (pos end_ flags mw mf : Int) :
    aI64VecLenTyped (zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt) = aI64VecLenTyped mt := by
  unfold zstd_checked_parse_zstd_header_core_typed; dsimp only
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-3)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-3)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-4)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-5)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-5)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-5)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-4)
  exact meta_write_len mt _ _ _ _ _ _ _ _ _ _

private theorem validate_skippable_core_len (buf mt : List Int) (pos end_ flags : Int) :
    aI64VecLenTyped (zstd_checked_validate_skippable_core_typed buf pos end_ flags mt) = aI64VecLenTyped mt := by
  unfold zstd_checked_validate_skippable_core_typed; dsimp only
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-9)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-9)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-9)
  apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-11)
  exact meta_write_len mt _ _ _ _ _ _ _ _ _ _

/-- Universal Theorem 16: `zstd-validate-into` error hygiene (length always preserved, negative
    header errors propagated directly) and exact `zstd-valid?` iff `zstd-validate > 0`. -/
theorem zstd_validate_error_hygiene_and_valid_iff_universal (buf mt : List Int) (pos end_ flags mw mf mb : Int) :
    (zstd_checked_zstd_valid_p_typed buf pos end_ flags mw mf mb = true <-> zstd_checked_zstd_validate_typed buf pos
      end_ flags mw mf mb > 0) /\
    (zstd_checked_zstd_validate_typed buf pos end_ flags mw mf mb = zstd_checked_zstd_meta_rc_typed
      (zstd_checked_zstd_validate_into_typed buf pos end_ flags mw mf mb zstd_checked_zstd_meta_new_typed)) /\
    aI64VecLenTyped (zstd_checked_zstd_validate_into_typed buf pos end_ flags mw mf mb mt) = aI64VecLenTyped mt /\
    (10 <= aI64VecLenTyped mt -> 0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf -> 0 <= flags -> flags <= 15 -> 0
      <= mw -> 0 <= mf -> 0 <= mb -> zstd_checked_zstd_has_magic_p_typed buf pos end_ = true -> 5 <= end_ - pos ->
      let m1 := zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt
      zstd_checked_zstd_meta_rc_typed m1 < 0 -> zstd_checked_zstd_validate_into_typed buf pos end_ flags mw mf mb mt
      = m1) := by
  have hnn := u8_len_nonneg buf
  refine (And.intro ?_ (And.intro rfl (And.intro ?_ ?_)))
  . simp only [zstd_checked_zstd_valid_p_typed, decide_eq_true_eq]
  . unfold zstd_checked_zstd_validate_into_typed; apply i64_dite_len <;> intro h1
    . exact ((zstd_meta_undersized_and_reuse_hygiene_universal mt 0 0 0 0 0 0 0 0 0 0 0).2.2.1 h1).2.1
    apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-1)
    apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-2)
    apply i64_dite_len <;> intro _; . exact validate_skippable_core_len buf mt pos end_ flags
    apply i64_dite_len <;> intro _; . exact meta_fail_len mt (-2)
    apply i64_dite_len <;> intro _
    . exact parse_zstd_header_core_len buf mt pos end_ flags mw mf
    . rename_i hok
      rw [scan_blocks_loop_len_aux
            ((end_ - zstd_checked_zstd_meta_rc_typed (zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf
                mt) + 1).toNat)
            buf _ _ _ _ _ _ _ _ _ _ _ _ _ (by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
              have : zstd_checked_zstd_meta_rc_typed (zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf
                  mt) <= end_ := by omega
              omega)]
      exact parse_zstd_header_core_len buf mt pos end_ flags mw mf
  . intro hmt hp0 hpe heu hf0 hf15 hmw hmf hmb hm hge5; dsimp only; intro hneg
    have hnsk : zstd_checked_zstd_is_skippable_p_typed buf pos end_ = false :=
      (zstd_magic_and_skippable_exact_universal buf pos end_).2.2 hm
    unfold zstd_checked_zstd_validate_into_typed
    have hcb : zstd_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_ = true := by
      unfold zstd_checked_check_bounds_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hfv : zstd_checked_zstd_flags_valid_p_typed flags = true := by
      unfold zstd_checked_zstd_flags_valid_p_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [show Not (aI64VecLenTyped mt < 10) by omega, hcb, hfv, Bool.not_true, Bool.false_eq_true,
               show Not (mw < 0) by omega, show Not (mf < 0) by omega, show Not (mb < 0) by omega,
               decide_false, show Not (end_ - pos < 4) by omega, hnsk, hm,
               show Not (end_ - pos < 5) by omega, Bool.or_self, reduceDIte]
    simp only [show ((decide (zstd_checked_zstd_meta_rc_typed
      (zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt) < 0)) ||
      (decide (zstd_checked_zstd_meta_rc_typed
        (zstd_checked_parse_zstd_header_core_typed buf pos end_ flags mw mf mt) > end_))) = true by
      simp only [hneg, decide_true, Bool.true_or], reduceDIte]
#print axioms zstd_validate_error_hygiene_and_valid_iff_universal

/-- Universal Theorem 17: exactness of `zstd-encode-raw-size` across empty, 1-byte FCS (`1..255`),
    2-byte `+256` FCS (`256..65791`), 4-byte FCS (`65792..4026531840`, aligned with the validator's
    local reference-decoder `windowLog 31` 3.75 GiB policy ceiling), and out-of-range (`-1`),
    plus exactness of `zstd-encode-raw-check` (`-1` invalid args/bounds including `src_len > 4026531840`,
    `-12` undersized `dst`, exact encoded size otherwise). -/
theorem zstd_encode_raw_size_and_check_universal (src_len dst_len wp : Int) :
    ((src_len < 0 \/ src_len > 4026531840) -> zstd_checked_zstd_encode_raw_size_typed src_len = -1) /\
    (zstd_checked_zstd_encode_raw_size_typed 0 = 9) /\
    (1 <= src_len -> src_len <= 255 -> zstd_checked_zstd_encode_raw_size_typed src_len = 9 + src_len) /\
    (256 <= src_len -> src_len <= 65791 -> zstd_checked_zstd_encode_raw_size_typed src_len = 10 + src_len) /\
    (65792 <= src_len -> src_len <= 131072 -> zstd_checked_zstd_encode_raw_size_typed src_len = 12 + src_len) /\
    (0 <= src_len -> src_len <= 4026531840 -> 9 <= zstd_checked_zstd_encode_raw_size_typed src_len) /\
    ((src_len < 0 \/ src_len > 4026531840 \/ dst_len < 0 \/ wp < 0 \/ wp > dst_len) ->
      zstd_checked_zstd_encode_raw_check_typed src_len dst_len wp = -1) /\
    (0 <= src_len -> src_len <= 4026531840 -> 0 <= dst_len -> 0 <= wp -> wp <= dst_len -> dst_len - wp <
      zstd_checked_zstd_encode_raw_size_typed src_len -> zstd_checked_zstd_encode_raw_check_typed src_len dst_len wp
      = -12) /\
    (0 <= src_len -> src_len <= 4026531840 -> 0 <= dst_len -> 0 <= wp -> wp <= dst_len ->
      zstd_checked_zstd_encode_raw_size_typed src_len <= dst_len - wp -> zstd_checked_zstd_encode_raw_check_typed
      src_len dst_len wp = zstd_checked_zstd_encode_raw_size_typed src_len) := by
  have hdp : zstd_checked_div_pos_typed (src_len - 1) 131072 = (src_len - 1) / 131072 := by
    unfold zstd_checked_div_pos_typed; rw [dF (by omega)]; exact fdiv_pos_eq_ediv _ 131072 (by omega)
  have hsz : 0 <= src_len -> src_len <= 4026531840 -> zstd_checked_zstd_encode_raw_size_typed src_len =
      ((5 + (if src_len <= 255 then 1 else if src_len <= 65791 then 2 else 4)) +
      (if src_len = 0 then 1 else (src_len - 1) / 131072 + 1) * 3) + src_len := by
    intro h0 hm; unfold zstd_checked_zstd_encode_raw_size_typed; rw [dF (by simp only [lB]; omega), hdp]; rfl
  have h1 : (src_len < 0 \/ src_len > 4026531840) -> zstd_checked_zstd_encode_raw_size_typed src_len = -1 := by
    intro hout; unfold zstd_checked_zstd_encode_raw_size_typed; rw [dT (by simp only [lB]; omega)]
  have hge9 : 0 <= src_len -> src_len <= 4026531840 -> 9 <= zstd_checked_zstd_encode_raw_size_typed src_len := by
    intro h0 hm; rw [hsz h0 hm]; repeat' split
    all_goals omega
  refine And.intro h1 (And.intro (by decide) (And.intro (fun ha hb => ?_) (And.intro (fun ha hb => ?_)
    (And.intro (fun ha hb => ?_) (And.intro hge9 (And.intro (fun hbad => ?_) (And.intro
    (fun hs0 hsmax hd0 hwp0 hwple hlt => ?_) (fun hs0 hsmax hd0 hwp0 hwple hge => ?_))))))))
  . rw [hsz (by omega) (by omega)]; repeat' split
    all_goals omega
  . rw [hsz (by omega) (by omega)]; repeat' split
    all_goals omega
  . rw [hsz (by omega) (by omega)]; repeat' split
    all_goals omega
  all_goals unfold zstd_checked_zstd_encode_raw_check_typed; dsimp only
  . have : src_len < 0 \/ src_len > 4026531840 -> zstd_checked_zstd_encode_raw_size_typed src_len < 0 :=
      fun hs => by rw [h1 hs]; omega
    rw [dT (by simp only [lB]; omega)]
  . have := hge9 hs0 hsmax; rw [dF (by simp only [lB]; omega), dT hlt]
  . have := hge9 hs0 hsmax; rw [dF (by simp only [lB]; omega), dF (by omega)]
#print axioms zstd_encode_raw_size_and_check_universal

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem put_u8_len (dst : List Int) (wp b : Int) :
    aU8VecLenTyped (zstd_checked_put_u8_typed dst wp b) = aU8VecLenTyped dst := by
  unfold zstd_checked_put_u8_typed; split
  . exact u8Len_set dst wp b
  . rfl

private theorem put_le16_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (zstd_checked_put_le16_typed dst p v) = aU8VecLenTyped dst := by
  unfold zstd_checked_put_le16_typed; rw [put_u8_len, put_u8_len]

private theorem put_le24_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (zstd_checked_put_le24_typed dst p v) = aU8VecLenTyped dst := by
  unfold zstd_checked_put_le24_typed; rw [put_u8_len, put_u8_len, put_u8_len]

private theorem put_le32_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (zstd_checked_put_le32_typed dst p v) = aU8VecLenTyped dst := by
  unfold zstd_checked_put_le32_typed; rw [put_u8_len, put_u8_len, put_u8_len, put_u8_len]

private theorem write_raw_hdr_len (dst : List Int) (wp src_len : Int) :
    aU8VecLenTyped (zstd_checked_write_raw_hdr_typed dst wp src_len) = aU8VecLenTyped dst := by
  unfold zstd_checked_write_raw_hdr_typed; dsimp only
  split
  . rw [put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len]
  . split
    . rw [put_le16_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len]
    . rw [put_le32_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len, put_u8_len]

private theorem copy_u8_loop_len_aux (k : Nat) :
    forall (dst src : List Int) (doff soff i n rem : Int) (hrem : rem >= 0), rem = (k : Int) -> aU8VecLenTyped
      (zstd_checked_copy_u8_loop_typed dst doff src soff i n rem hrem) = aU8VecLenTyped dst := by
  induction k with
  | zero =>
    intro dst src doff soff i n rem hrem hreq; unfold zstd_checked_copy_u8_loop_typed; split
    . rfl
    . simp only [show rem <= 0 by omega, reduceDIte]
  | succ k ih =>
    intro dst src doff soff i n rem hrem hreq; unfold zstd_checked_copy_u8_loop_typed; split
    . rfl
    . simp only [show Not (rem <= 0) by omega, reduceDIte]
      rw [ih _ src doff soff (i + 1) n (rem - 1) (by omega) (by omega), put_u8_len]

private theorem u8_dite_len {P : Prop} [Decidable P] (a : P -> List Int) (b : Not P -> List Int) (k : Int)
    (ha : forall h, aU8VecLenTyped (a h) = k) (hb : forall h, aU8VecLenTyped (b h) = k) :
    aU8VecLenTyped (dite P a b) = k := by
  by_cases h : P
  . simp only [h, reduceDIte]; exact ha h
  . simp only [h, reduceDIte]; exact hb h

private theorem write_raw_blocks_loop_len_aux (k : Nat) :
    forall (dst src : List Int) (dp sp left rem : Int) (hrem : rem >= 0), rem = (k : Int) -> aU8VecLenTyped
      (zstd_checked_write_raw_blocks_loop_typed dst dp src sp left rem hrem) = aU8VecLenTyped dst := by
  induction k with
  | zero =>
    intro dst src dp sp left rem hrem hreq; unfold zstd_checked_write_raw_blocks_loop_typed
    apply u8_dite_len <;> intro _
    . rfl
    . simp only [show rem <= 0 by omega, reduceDIte]
  | succ k ih =>
    intro dst src dp sp left rem hrem hreq; unfold zstd_checked_write_raw_blocks_loop_typed
    apply u8_dite_len <;> intro hle
    . rfl
    . simp only [show Not (rem <= 0) by omega, reduceDIte]
      rw [ih _ src _ _ _ (rem - 1) (by omega) (by omega),
          copy_u8_loop_len_aux ((if _h : left > 131072 then (131072 : Int) else left).toNat)
            _ src _ _ _ _ _ _ (by split <;> omega),
          put_le24_len]

/-- Universal Theorem 18: `zstd-encode-raw-into` leaves `dst` completely untouched on any invalid
    `src` span or invalid/undersized `dst` (`-1`/`-12`), and always preserves `aU8VecLenTyped dst`. -/
theorem zstd_encode_raw_into_reject_untouched_universal (src dst : List Int) (src_off src_len wp : Int) :
    ((zstd_checked_check_span_typed (aU8VecLenTyped src) src_off src_len = false \/
      zstd_checked_zstd_encode_raw_check_typed src_len (aU8VecLenTyped dst) wp < 0) ->
      zstd_checked_zstd_encode_raw_into_typed src src_off src_len dst wp = dst) /\
    aU8VecLenTyped (zstd_checked_zstd_encode_raw_into_typed src src_off src_len dst wp) = aU8VecLenTyped dst := by
  refine (And.intro ?_ ?_)
  . intro hbad; unfold zstd_checked_zstd_encode_raw_into_typed
    have hc : (if _h : (!(zstd_checked_check_span_typed (aU8VecLenTyped src) src_off src_len)) then true
        else (decide (zstd_checked_zstd_encode_raw_check_typed src_len (aU8VecLenTyped dst) wp < 0))) = true := by
      rcases hbad with h1 | h2
      . simp only [h1, Bool.not_false, reduceDIte]
      . split
        . rfl
        . simp only [h2, decide_true]
    simp only [hc, reduceDIte]
  . unfold zstd_checked_zstd_encode_raw_into_typed; apply u8_dite_len <;> intro hok
    . rfl
    . apply u8_dite_len <;> intro h0
      . rw [put_le24_len, write_raw_hdr_len]
      . rw [write_raw_blocks_loop_len_aux ((zstd_checked_div_pos_typed (src_len - 1) 131072 + 1).toNat)
              _ src _ _ _ _ _ (by
                have hsp : zstd_checked_check_span_typed (aU8VecLenTyped src) src_off src_len = true := by
                  by_cases h : zstd_checked_check_span_typed (aU8VecLenTyped src) src_off src_len = true
                  . exact h
                  . exfalso; apply hok; have hf := Bool.eq_false_iff.mpr h; simp only [hf, Bool.not_false, reduceDIte]
                have hge0 : 0 <= src_len := ((zstd_flags_bounds_and_word_ranges_universal src (aU8VecLenTyped src)
                    src_off 0 src_len 0 0 0 0 0 0).2.2.2.1.mp hsp).2.2.2.1
                unfold zstd_checked_div_pos_typed
                simp only [show Not ((131072 : Int) <= 0) by omega, reduceDIte, fdiv_pos_eq_ediv _ 131072 (by omega)]
                omega),
            write_raw_hdr_len]
#print axioms zstd_encode_raw_into_reject_untouched_universal

/-! ## Section 3: Concrete End-to-End Witness Theorems (Theorems 19..22) -/

private theorem witness_rt_inputs_exists :
    exists p : Prod (List Int) (List Int), p = ([65, 66, 67], List.replicate 16 0) :=
  Exists.intro _ rfl

private noncomputable def witness_rt_inputs : Prod (List Int) (List Int) :=
  Classical.choose witness_rt_inputs_exists

private theorem witness_rt_inputs_eq :
    witness_rt_inputs = ([65, 66, 67], List.replicate 16 0) :=
  Classical.choose_spec witness_rt_inputs_exists

/-- Concrete Witness Theorem 19: canonical `zstd-encode-raw-into` -> `zstd-validate-into`
    round-trip on a 3-byte payload `[65, 66, 67]`, verifying exact encoded size `12`,
    exact wire bytes, `rc = 12 > 0`, `fcs = 3`, `raw_rle_decoded_bytes = 3`,
    `block_count = 1`, `flags_seen = 34`, and `zstd-valid? = true`. -/
theorem witness_zstd_encode_raw_roundtrip :
    let (src, dst) := witness_rt_inputs
    let sz := zstd_checked_zstd_encode_raw_size_typed 3
    let enc := zstd_checked_zstd_encode_raw_into_typed src 0 3 dst 0
    let m := zstd_checked_zstd_validate_into_typed enc 0 sz 0 1024 1024 16 zstd_checked_zstd_meta_new_typed
    sz = 12 /\
    zstd_checked_zstd_encode_raw_check_typed 3 (aU8VecLenTyped dst) 0 = 12 /\
    enc = [40, 181, 47, 253, 32, 3, 25, 0, 0, 65, 66, 67, 0, 0, 0, 0] /\
    zstd_checked_zstd_meta_rc_typed m = 12 /\
    aI64VecRefTyped m 1 = 3 /\
    aI64VecRefTyped m 2 = 1 /\
    aI64VecRefTyped m 3 = 3 /\
    aI64VecRefTyped m 6 = 1 /\
    aI64VecRefTyped m 7 = 3 /\
    aI64VecRefTyped m 8 = 12 /\
    aI64VecRefTyped m 9 = 34 /\
    zstd_checked_zstd_valid_p_typed enc 0 sz 0 1024 1024 16 = true := by
  dsimp only; rw [witness_rt_inputs_eq]; decide +kernel
#print axioms witness_zstd_encode_raw_roundtrip

private theorem witness_multiblock_bytes_exists :
    exists b : List Int, b = [40, 181, 47, 253, 96, 2, 0, 16, 0, 0, 65, 66, 3, 8, 0, 90] :=
  Exists.intro _ rfl

private noncomputable def witness_multiblock_bytes : List Int :=
  Classical.choose witness_multiblock_bytes_exists

private theorem witness_multiblock_bytes_eq :
    witness_multiblock_bytes = [40, 181, 47, 253, 96, 2, 0, 16, 0, 0, 65, 66, 3, 8, 0, 90] :=
  Classical.choose_spec witness_multiblock_bytes_exists

/-- Concrete Witness Theorem 20: valid 16-byte multi-block Raw (2 B) + RLE (256 B) Zstandard
    frame with 2-byte `+256` `Frame_Content_Size` (`fcs = 258`) is accepted with `rc = 16`,
    `window_size = 258`, `block_count = 2`, `raw_rle_decoded_bytes = 258`, `flags_seen = 34`,
    and `zstd-valid? = true`. -/
theorem witness_zstd_multiblock_raw_rle_fcs256_valid :
    let buf := witness_multiblock_bytes
    let m := zstd_checked_zstd_validate_into_typed buf 0 16 0 4096 4096 16 zstd_checked_zstd_meta_new_typed
    zstd_checked_zstd_meta_rc_typed m = 16 /\
    aI64VecRefTyped m 1 = 258 /\
    aI64VecRefTyped m 2 = 1 /\
    aI64VecRefTyped m 3 = 258 /\
    aI64VecRefTyped m 6 = 2 /\
    aI64VecRefTyped m 7 = 258 /\
    aI64VecRefTyped m 8 = 16 /\
    aI64VecRefTyped m 9 = 34 /\
    zstd_checked_zstd_valid_p_typed buf 0 16 0 4096 4096 16 = true := by
  dsimp only; rw [witness_multiblock_bytes_eq]; decide +kernel
#print axioms witness_zstd_multiblock_raw_rle_fcs256_valid

private theorem witness_compressed_bytes_exists :
    exists b : List Int, b = [40, 181, 47, 253, 4, 0, 29, 0, 0, 1, 2, 3, 17, 34, 51, 68] :=
  Exists.intro _ rfl

private noncomputable def witness_compressed_bytes : List Int :=
  Classical.choose witness_compressed_bytes_exists

private theorem witness_compressed_bytes_eq :
    witness_compressed_bytes = [40, 181, 47, 253, 4, 0, 29, 0, 0, 1, 2, 3, 17, 34, 51, 68] :=
  Classical.choose_spec witness_compressed_bytes_exists

/-- Concrete Witness Theorem 21: valid 16-byte compressed-block Zstandard frame with
    `Window_Descriptor` (`wd = 0 -> 1024 B`) and 4-byte `Content_Checksum` trailer is accepted
    under `flags = 0` (`rc = 16`, `has_cksum = 1`, `flags_seen = 20`), rejected with `-10` under
    `FLAG-FORBID-COMPRESSED` (`flags = 8`), and with 1 trailing byte rejected with `-11` under
    `flags = 0` vs accepted (`rc = 16`) under `FLAG-ALLOW-TRAILING` (`flags = 1`). -/
theorem witness_zstd_compressed_window_checksum_valid_and_forbid :
    let buf := witness_compressed_bytes
    let m := zstd_checked_zstd_validate_into_typed buf 0 16 0 4096 4096 16 zstd_checked_zstd_meta_new_typed
    zstd_checked_zstd_meta_rc_typed m = 16 /\
    aI64VecRefTyped m 1 = 1024 /\
    aI64VecRefTyped m 4 = 1 /\
    aI64VecRefTyped m 6 = 1 /\
    aI64VecRefTyped m 9 = 20 /\
    zstd_checked_zstd_valid_p_typed buf 0 16 0 4096 4096 16 = true /\
    zstd_checked_zstd_validate_typed buf 0 16 8 4096 4096 16 = -10 /\
    zstd_checked_zstd_validate_typed (buf ++ [99]) 0 17 0 4096 4096 16 = -11 /\
    zstd_checked_zstd_validate_typed (buf ++ [99]) 0 17 1 4096 4096 16 = 16 := by
  dsimp only; rw [witness_compressed_bytes_eq]; decide +kernel
#print axioms witness_zstd_compressed_window_checksum_valid_and_forbid

private theorem witness_skippable_bytes_exists :
    exists b : List Int, b = [80, 42, 77, 24, 4, 0, 0, 0, 10, 20, 30, 40] :=
  Exists.intro _ rfl

private noncomputable def witness_skippable_bytes : List Int :=
  Classical.choose witness_skippable_bytes_exists

private theorem witness_skippable_bytes_eq :
    witness_skippable_bytes = [80, 42, 77, 24, 4, 0, 0, 0, 10, 20, 30, 40] :=
  Classical.choose_spec witness_skippable_bytes_exists

/-- Concrete Witness Theorem 22: valid 12-byte RFC 8878 s3.1.2 skippable frame (`0x184D2A50`,
    `skip_size = 4`) is accepted under `flags = 0` (`rc = 12`, `flags_seen = 1`, `zstd-valid? = true`)
    and rejected with `-9` under `FLAG-FORBID-SKIPPABLE` (`flags = 4`). -/
theorem witness_zstd_skippable_valid_and_forbid :
    let buf := witness_skippable_bytes
    let m := zstd_checked_zstd_validate_into_typed buf 0 12 0 4096 4096 16 zstd_checked_zstd_meta_new_typed
    zstd_checked_zstd_meta_rc_typed m = 12 /\
    aI64VecRefTyped m 8 = 12 /\
    aI64VecRefTyped m 9 = 1 /\
    zstd_checked_zstd_valid_p_typed buf 0 12 0 4096 4096 16 = true /\
    zstd_checked_zstd_validate_typed buf 0 12 4 4096 4096 16 = -9 := by
  dsimp only; rw [witness_skippable_bytes_eq]; decide +kernel
#print axioms witness_zstd_skippable_valid_and_forbid

end ZstdCheckedProof
