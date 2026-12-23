-- @alien-proof: extracted
/-
  BmpCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/bmp_checked.aln` (Windows/OS2 BMP +
  RLE4/RLE8 Anti-CVE Validator and Canonical 24-Bit BI_RGB Encoder), extracted
  mechanically into `BmpCheckedExtracted.lean` (50/50 typed roots).
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import AlienPrelude
import AlienTypedPrelude
import BmpCheckedExtracted

namespace BmpCheckedProof
open AlienPrelude AlienTypedPrelude BmpCheckedExtracted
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
    True) = False) := by
  repeat' apply And.intro
  all_goals intros; first | simp [Decidable.imp_iff_not_or]; done | (split <;> simp_all)

/-! ## Section 1: Private Vector, Arithmetic & Bitwise Helpers (Pure Typed Extraction) -/

private theorem put_i64_len (mt : List Int) (i v : Int) :
    aI64VecLenTyped (bmp_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold bmp_checked_put_i64_typed; split <;> simp only [alien_i64Len_set]

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 <= i) (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (bmp_checked_put_i64_typed mt i v) i = v := by
  unfold bmp_checked_put_i64_typed; rw [dT (by simp only [lB]; omega)]; exact alien_i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 <= j) (hne : Ne j i) :
    aI64VecRefTyped (bmp_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold bmp_checked_put_i64_typed; split
  . rename_i h; simp only [lB] at h; exact alien_i64Ref_set_ne mt i j v (by omega) hj hne
  . rfl

private theorem clear_short_meta_loop_len (mt : List Int) (i rem : Int) (hrem : rem >= 0) :
    aI64VecLenTyped (bmp_checked_clear_short_meta_loop_typed mt i rem hrem) = aI64VecLenTyped mt := by
  induction hn : rem.toNat generalizing mt i rem with
  | zero => unfold bmp_checked_clear_short_meta_loop_typed; rw [dT (by omega)]
  | succ k ih =>
    unfold bmp_checked_clear_short_meta_loop_typed; rw [dF (by omega), ih _ _ _ (by omega) (by omega), put_i64_len]

private theorem clear_short_meta_loop_ref (mt : List Int) (i rem j : Int) (hrem : rem >= 0)
    (hi0 : 0 <= i) (hj0 : 0 <= j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (bmp_checked_clear_short_meta_loop_typed mt i rem hrem) j =
      if i <= j /\ j < i + rem then -1 else aI64VecRefTyped mt j := by
  induction hn : rem.toNat generalizing mt i rem with
  | zero =>
    unfold bmp_checked_clear_short_meta_loop_typed; rw [dT (by omega), ite_eq_right (by omega)]
  | succ k ih =>
    unfold bmp_checked_clear_short_meta_loop_typed
    rw [dF (by omega), ih _ _ _ (by omega) (by omega) (by rw [put_i64_len]; exact hj1) (by omega)]; by_cases hji : j = i
    . subst hji; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact put_i64_ref_same mt j (-1) hj0 hj1
    . by_cases hin : i + 1 <= j /\ j < i + 1 + (rem - 1)
      . rw [ite_eq_left hin, ite_eq_left (by omega)]
      . rw [ite_eq_right hin, ite_eq_right (by omega)]; exact put_i64_ref_ne mt i j (-1) hj0 hji

private theorem clear_short_meta_len (mt : List Int) :
    aI64VecLenTyped (bmp_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt := by
  unfold bmp_checked_clear_short_meta_typed; dsimp only
  split
  . rfl
  . exact clear_short_meta_loop_len mt 0 (aI64VecLenTyped mt) (by omega)

private theorem clear_short_meta_all_neg1 (mt : List Int) (j : Int) (hj0 : 0 <= j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (bmp_checked_clear_short_meta_typed mt) j = -1 := by
  unfold bmp_checked_clear_short_meta_typed; dsimp only
  rw [dF (by omega), clear_short_meta_loop_ref mt 0 _ j (by omega) (by omega) hj0 hj1, ite_eq_left (by omega)]

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (bmp_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = aI64VecLenTyped mt := by
  unfold bmp_checked_meta_write_typed; split
  . rfl
  . repeat rw [put_i64_len]

private theorem meta_write_ref (mt : List Int) (hm : 10 <= aI64VecLenTyped mt) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int)
    (hi0 : 0 <= i) (hi1 : i < 10) :
    aI64VecRefTyped (bmp_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i = if i = 0 then s0 else if i = 1
      then s1 else if i = 2 then s2 else if i = 3 then s3 else if i = 4 then s4 else if i = 5 then s5 else if i = 6
      then s6 else if i = 7 then s7 else if i = 8 then s8 else s9 := by
  unfold bmp_checked_meta_write_typed; rw [dF (by omega)]
  have hcases : i = 9 \/ i = 8 \/ i = 7 \/ i = 6 \/ i = 5 \/ i = 4 \/ i = 3 \/ i = 2 \/ i = 1 \/ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]; rfl

private theorem meta_write_get_i64 (mt : List Int) (hm : 10 <= aI64VecLenTyped mt) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i :
    Int) (hi0 : 0 <= i) (hi1 : i < 10) :
    bmp_checked_get_i64_typed (bmp_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i = if i = 0 then s0
      else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3 else if i = 4 then s4 else if i = 5 then s5
      else if i = 6 then s6 else if i = 7 then s7 else if i = 8 then s8 else s9 := by
  unfold bmp_checked_get_i64_typed; rw [meta_write_len, dT (by simp only [lB]; omega)]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i hi0 hi1

private theorem meta_write_rc (mt : List Int) (hm : 10 <= aI64VecLenTyped mt) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    bmp_checked_bmp_meta_rc_typed (bmp_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  unfold bmp_checked_bmp_meta_rc_typed; rw [meta_write_len, dF (by omega)]
  exact meta_write_get_i64 mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 0 (by omega) (by omega)

private theorem meta_fail_rc_typed (mt : List Int) (e : Int) (hm : 10 <= aI64VecLenTyped mt) :
    bmp_checked_bmp_meta_rc_typed (bmp_checked_meta_fail_typed mt e) = e := meta_write_rc mt hm _ _ _ _ _ _ _ _ _ _

private theorem put_u8_len (xs : List Int) (i v : Int) :
    aU8VecLenTyped (bmp_checked_put_u8_typed xs i v) = aU8VecLenTyped xs := by
  unfold bmp_checked_put_u8_typed; split <;> simp only [alien_u8Len_set]

private theorem put_u16le_len (xs : List Int) (p v : Int) :
    aU8VecLenTyped (bmp_checked_put_u16le_typed xs p v) = aU8VecLenTyped xs := by
  unfold bmp_checked_put_u16le_typed; repeat rw [put_u8_len]

private theorem put_u32le_len (xs : List Int) (p v : Int) :
    aU8VecLenTyped (bmp_checked_put_u32le_typed xs p v) = aU8VecLenTyped xs := by
  unfold bmp_checked_put_u32le_typed; repeat rw [put_u8_len]

private theorem write_bmp24_header_len (dst : List Int) (wp w h img total : Int) :
    aU8VecLenTyped (bmp_checked_write_bmp24_header_typed dst wp w h img total) = aU8VecLenTyped dst := by
  unfold bmp_checked_write_bmp24_header_typed; dsimp only
  repeat (first | rw [put_u32le_len] | rw [put_u16le_len] | rw [put_u8_len])

private theorem write_zero_pad_len (dst : List Int) (dp rem : Int) (hrem : rem >= 0) :
    aU8VecLenTyped (bmp_checked_write_zero_pad_typed dst dp rem hrem) = aU8VecLenTyped dst := by
  fun_induction bmp_checked_write_zero_pad_typed dst dp rem hrem
  . rfl
  . rename_i ih; rw [ih, put_u8_len]

private theorem write_bgr_row_len (rgb : List Int) (sp : Int) (dst : List Int) (dp rem : Int) (hrem : rem >= 0) :
    aU8VecLenTyped (bmp_checked_write_bgr_row_typed rgb sp dst dp rem hrem) = aU8VecLenTyped dst := by
  fun_induction bmp_checked_write_bgr_row_typed rgb sp dst dp rem hrem
  . rfl
  . rename_i ih; rw [ih, put_u8_len, put_u8_len, put_u8_len]

private theorem write_bmp24_rows_len (rgb : List Int) (rgb_off w row_bytes pad : Int)
    (dst : List Int) (dp rem : Int) (hrem : rem >= 0) :
    aU8VecLenTyped (bmp_checked_write_bmp24_rows_typed rgb rgb_off w row_bytes pad dst dp rem hrem) =
      aU8VecLenTyped dst := by
  fun_induction bmp_checked_write_bmp24_rows_typed rgb rgb_off w row_bytes pad dst dp rem hrem
  . rfl
  . rename_i ih; rw [ih, write_zero_pad_len, write_bgr_row_len]

private theorem get_u8_bounds (buf : List Int) (i : Int) :
    0 <= bmp_checked_get_u8_typed buf i /\ bmp_checked_get_u8_typed buf i <= 255 := by
  unfold bmp_checked_get_u8_typed; split
  . exact alien_u8Ref_bounds buf i
  . omega

private theorem get_u16le_bounds (buf : List Int) (p : Int) :
    0 <= bmp_checked_get_u16le_typed buf p /\ bmp_checked_get_u16le_typed buf p <= 65535 := by
  unfold bmp_checked_get_u16le_typed; have h0 := get_u8_bounds buf p; have h1 := get_u8_bounds buf (p + 1); omega

private theorem get_u32le_bounds (buf : List Int) (p : Int) :
    0 <= bmp_checked_get_u32le_typed buf p /\ bmp_checked_get_u32le_typed buf p <= 4294967295 := by
  unfold bmp_checked_get_u32le_typed; have h0 := get_u8_bounds buf p; have h1 := get_u8_bounds buf (p + 1)
  have h2 := get_u8_bounds buf (p + 2); have h3 := get_u8_bounds buf (p + 3); omega

private theorem get_i32le_bounds (buf : List Int) (p : Int) :
    -2147483648 <= bmp_checked_get_i32le_typed buf p /\ bmp_checked_get_i32le_typed buf p <= 2147483647 := by
  unfold bmp_checked_get_i32le_typed; dsimp only; have hu := get_u32le_bounds buf p; split <;> omega

/-! ## Section 2: Universal Structural & Anti-CVE Theorems (Theorems 1..18) -/

/-- Universal Theorem 1: exact specification of `bmp-flags-valid?` (`0 <= flags <= 3`),
    `flag-set?` for bits `{1, 2}`, overflow-free `check-bounds`/`check-span`,
    and total byte/U16LE/U32LE/I32LE load bounds. -/
theorem bmp_flags_and_bounds_exact_universal (buf : List Int) (flags bit n pos end_ k i p : Int) :
    (bmp_checked_bmp_flags_valid_p_typed flags = true <-> 0 <= flags /\ flags <= 3) /\
    (bmp_checked_flag_set_p_typed flags 1 = true <-> Int.fmod flags 2 = 1) /\
    (bmp_checked_flag_set_p_typed flags 2 = true <-> Int.fmod (Int.fdiv flags 2) 2 = 1) /\
    (Ne bit 1 -> Ne bit 2 -> bmp_checked_flag_set_p_typed flags bit = false) /\
    (bmp_checked_check_bounds_typed n pos end_ = true <-> 0 <= n /\ 0 <= pos /\ pos <= end_ /\ end_ <= n) /\
    (bmp_checked_check_span_typed n pos k = true <-> 0 <= n /\ 0 <= pos /\ pos <= n /\ 0 <= k /\ k <= n - pos) /\
    (0 <= bmp_checked_get_u8_typed buf i /\ bmp_checked_get_u8_typed buf i <= 255) /\
    (0 <= bmp_checked_get_u16le_typed buf p /\ bmp_checked_get_u16le_typed buf p <= 65535) /\
    (0 <= bmp_checked_get_u32le_typed buf p /\ bmp_checked_get_u32le_typed buf p <= 4294967295) /\
    (-2147483648 <= bmp_checked_get_i32le_typed buf p /\ bmp_checked_get_i32le_typed buf p <= 2147483647) := by
  have := get_u8_bounds buf i; have := get_u16le_bounds buf p; have := get_u32le_bounds buf p
  have := get_i32le_bounds buf p; unfold bmp_checked_flag_set_p_typed
  refine And.intro ?_ (And.intro (by simp) (And.intro (by simp) (And.intro (fun h1 h2 => by rw [dF h1, dF h2]) ?_)))
  all_goals (simp only [bmp_checked_bmp_flags_valid_p_typed, bmp_checked_check_bounds_typed, lB,
    bmp_checked_check_span_typed] <;> omega)

/-- Universal Theorem 2: undersized `meta` (`len < 10`) safety across `bmp-meta-rc`,
    `bmp-parse-header-into`, and `bmp-validate-into`, `bmp-meta-new` length 10, and reuse
    hygiene (`meta-fail` clears all slots `1..9` to `-1` and `meta-write` overwrites all 10
    slots independently of stale contents). -/
theorem bmp_meta_undersized_and_reuse_hygiene_universal (mt : List Int) (err s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped bmp_checked_bmp_meta_new_typed = 10 /\
    bmp_checked_bmp_meta_rc_typed bmp_checked_bmp_meta_new_typed = -1 /\
    (aI64VecLenTyped mt < 10 -> bmp_checked_bmp_meta_rc_typed mt = -1 /\ bmp_checked_meta_write_typed mt s0 s1 s2 s3 s4
      s5 s6 s7 s8 s9 = mt /\ bmp_checked_meta_fail_typed mt err = mt) /\
    (forall (buf : List Int) (pos end_ flags md mp mb : Int), aI64VecLenTyped mt < 10 ->
      bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt = bmp_checked_clear_short_meta_typed mt /\
      bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt = bmp_checked_clear_short_meta_typed mt /\
      aI64VecLenTyped (bmp_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt /\ bmp_checked_bmp_meta_rc_typed
      (bmp_checked_clear_short_meta_typed mt) = -1 /\ (forall j : Int, 0 <= j -> j < aI64VecLenTyped mt ->
      aI64VecRefTyped (bmp_checked_clear_short_meta_typed mt) j = -1)) /\
    aI64VecLenTyped (bmp_checked_meta_fail_typed mt err) = aI64VecLenTyped mt /\
    (10 <= aI64VecLenTyped mt -> bmp_checked_bmp_meta_rc_typed (bmp_checked_meta_fail_typed mt err) = err /\
      aI64VecRefTyped (bmp_checked_meta_fail_typed mt err) 0 = err /\ (forall j : Int, 1 <= j -> j < 10 ->
      aI64VecRefTyped (bmp_checked_meta_fail_typed mt err) j = -1) /\ (forall mt2 : List Int, 10 <= aI64VecLenTyped mt2
      -> forall j : Int, 0 <= j -> j < 10 -> aI64VecRefTyped (bmp_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8
      s9) j = aI64VecRefTyped (bmp_checked_meta_write_typed mt2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) j)) := by
  refine And.intro (by decide) (And.intro (by decide) (And.intro (fun hlt => ?_) (And.intro
    (fun buf pos end_ flags md mp mb hlt => ?_) (And.intro (meta_write_len mt _ _ _ _ _ _ _ _ _ _) (fun hge => ?_)))))
  . unfold bmp_checked_bmp_meta_rc_typed bmp_checked_meta_fail_typed bmp_checked_meta_write_typed
    exact And.intro (by rw [dT hlt]) (And.intro (by rw [dT hlt]) (by rw [dT hlt]))
  . have hp : bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt =
        bmp_checked_clear_short_meta_typed mt := by unfold bmp_checked_bmp_parse_header_into_typed; rw [dT hlt]
    have hrc : bmp_checked_bmp_meta_rc_typed (bmp_checked_clear_short_meta_typed mt) = -1 := by
      unfold bmp_checked_bmp_meta_rc_typed; rw [clear_short_meta_len, dT hlt]
    refine And.intro hp (And.intro ?_ (And.intro (clear_short_meta_len mt) (And.intro hrc
      (fun j hj0 hj1 => clear_short_meta_all_neg1 mt j hj0 hj1))))
    unfold bmp_checked_bmp_validate_into_typed; simp only [hp, hrc]; rw [dT (by omega)]
  . have href (j : Int) (hj0 : 0 <= j) (hj1 : j < 10) :
        aI64VecRefTyped (bmp_checked_meta_fail_typed mt err) j = if j = 0 then err else -1 := by
      unfold bmp_checked_meta_fail_typed; rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ j hj0 hj1]
      repeat (first | rfl | split)
    refine And.intro (meta_fail_rc_typed mt err hge) (And.intro (by rw [href 0 (by omega) (by omega)]; rfl)
      (And.intro (fun j hj1 hj10 => by rw [href j (by omega) hj10, ite_eq_right (by omega)])
      (fun mt2 hge2 j hj0 hj10 => by rw [meta_write_ref mt hge _ _ _ _ _ _ _ _ _ _ j hj0 hj10,
        meta_write_ref mt2 hge2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10])))

/-- Universal Theorem 3: invalid bounds/flags/caps fail closed with `-1` (`meta-fail`), and
    any missing/truncated/mismatched BITMAPFILEHEADER (`< 14 B`, bad `"BM"` magic, `< 26 B`,
    `bfSize < 26`, or `bfSize > avail`) fails closed with `-2` in both `bmp-parse-header-into`
    and `bmp-validate-into`. -/
theorem bmp_header_bad_args_magic_and_bfsize_universal (buf mt : List Int) (pos end_ flags md mp mb : Int) (hmt : 10 <=
    aI64VecLenTyped mt) :
    ((pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ flags < 0 \/ flags > 3 \/ md < 0 \/ mp < 0 \/ mb < 0) ->
      bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt = bmp_checked_meta_fail_typed mt (-1) /\
      bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt = bmp_checked_meta_fail_typed mt (-1)) /\
    (0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf -> 0 <= flags -> flags <= 3 -> 0 <= md -> 0 <= mp -> 0 <= mb
      -> (end_ - pos < 26 \/ Ne (bmp_checked_get_u8_typed buf pos) 66 \/ Ne (bmp_checked_get_u8_typed buf (pos + 1)) 77
      \/ bmp_checked_get_u32le_typed buf (pos + 2) < 26 \/ bmp_checked_get_u32le_typed buf (pos + 2) > end_ - pos) ->
      bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt = bmp_checked_meta_fail_typed mt (-2) /\
      bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt = bmp_checked_meta_fail_typed mt (-2)) := by
  have hprop (e : Int) (he : e < 0) (hp : bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt =
      bmp_checked_meta_fail_typed mt e) : bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt =
      bmp_checked_meta_fail_typed mt e := by
    unfold bmp_checked_bmp_validate_into_typed; simp only [hp, meta_fail_rc_typed mt e hmt]; rw [dT he]
  refine And.intro (fun hbad => ?_) (fun hp0 hpe he hf0 hf1 hmd hmp hmb hbad => ?_)
  . have hp : bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt =
        bmp_checked_meta_fail_typed mt (-1) := by
      unfold bmp_checked_bmp_parse_header_into_typed bmp_checked_check_bounds_typed bmp_checked_bmp_flags_valid_p_typed
      rw [dF (by omega), dT (by simp only [lB]; omega)]
    exact And.intro hp (hprop (-1) (by omega) hp)
  . have hp : bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt =
        bmp_checked_meta_fail_typed mt (-2) := by
      unfold bmp_checked_bmp_parse_header_into_typed bmp_checked_bmp_has_sig_p_typed bmp_checked_check_bounds_typed
        bmp_checked_bmp_flags_valid_p_typed
      rw [dF (by omega), dF (by simp only [lB]; omega)]
      by_cases h2 : end_ - pos < 14 \/ Not (bmp_checked_get_u8_typed buf pos = 66 /\
          bmp_checked_get_u8_typed buf (pos + 1) = 77)
      . rw [dT (by simp only [lB]; omega)]
      . rw [dF (by simp only [lB]; omega)]; dsimp only
        rw [dT (show (decide (bmp_checked_get_u32le_typed buf (pos + 2) < 26) || decide (bmp_checked_get_u32le_typed
          buf (pos + 2) > end_ - pos)) = true by simp only [lB]; omega)]
    exact And.intro hp (hprop (-2) (by omega) hp)

/-- Universal Theorem 4: exact DIB `biSize` membership `{12, 40, 52, 56, 108, 124}`,
    `FLAG-STRICT-RESERVED` non-zero `bfReserved1/2` rejection (`-3`), and unsupported or
    truncated DIB header (`14 + biSize > bfSize`) rejection (`-3`). -/
theorem bmp_strict_reserved_and_dib_size_universal (buf mt : List Int) (pos end_ flags md mp mb bi_size : Int) (hmt : 10
    <= aI64VecLenTyped mt) :
    (bmp_checked_bmp_dib_size_valid_p_typed bi_size = true <-> bi_size = 12 \/ bi_size = 40 \/ bi_size = 52 \/ bi_size
      = 56 \/ bi_size = 108 \/ bi_size = 124) /\
    (bmp_checked_check_bounds_typed (aU8VecLenTyped buf) pos end_ = true -> bmp_checked_bmp_flags_valid_p_typed flags
      = true -> 0 <= md -> 0 <= mp -> 0 <= mb -> end_ - pos >= 14 -> bmp_checked_bmp_has_sig_p_typed buf pos end_ = true
      -> 26 <= bmp_checked_get_u32le_typed buf (pos + 2) -> bmp_checked_get_u32le_typed buf (pos + 2) <= end_ - pos ->
      ((bmp_checked_flag_set_p_typed flags 2 = true /\ (Ne (bmp_checked_get_u16le_typed buf (pos + 6)) 0 \/
      Ne (bmp_checked_get_u16le_typed buf (pos + 8)) 0)) \/ bmp_checked_bmp_dib_size_valid_p_typed
      (bmp_checked_get_u32le_typed buf (pos + 14)) = false \/ 14 + bmp_checked_get_u32le_typed buf (pos + 14) >
      bmp_checked_get_u32le_typed buf (pos + 2)) -> bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb
      mt = bmp_checked_meta_fail_typed mt (-3) /\ bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt
      = bmp_checked_meta_fail_typed mt (-3)) := by
  refine And.intro (by unfold bmp_checked_bmp_dib_size_valid_p_typed; simp only [lB]; omega)
    (fun hcb hfl hmd hmp hmb h14 hsig hbf0 hbf1 hbad => ?_)
  have hp : bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt =
      bmp_checked_meta_fail_typed mt (-3) := by
    unfold bmp_checked_bmp_parse_header_into_typed
    rw [dF (by omega), dF (by simp only [lB, hcb, hfl]; omega), dF (by simp only [lB, hsig]; omega)]; dsimp only
    rw [dF (by simp only [lB]; omega)]
    by_cases hres : (bmp_checked_flag_set_p_typed flags 2 && (!decide (bmp_checked_get_u16le_typed buf (pos + 6) = 0)
        || !decide (bmp_checked_get_u16le_typed buf (pos + 8) = 0))) = true
    . rw [dT hres]
    . simp only [lB] at hres; rw [dF (by simp only [lB]; exact hres)]
      rw [dT (by simp only [lB]; rcases hbad with h | h | h; exact absurd h hres; exact Or.inl h; exact Or.inr h)]
  refine And.intro hp ?_
  unfold bmp_checked_bmp_validate_into_typed; simp only [hp, meta_fail_rc_typed mt (-3) hmt]; rw [dT (by omega)]

/-- Universal Theorem 5: dimensions and INT_MIN (`-2147483648`) negation-overflow CVE guard
    (`-4`): OS/2 `w < 1 \/ h < 1`, Windows `w <= 0 \/ h == 0 \/ h == -2147483648`, and
    `w > max-dim \/ abs_h > max-dim` all fail closed with `-4`. -/
theorem bmp_dimensions_and_int_min_cve_guard_universal (buf mt : List Int) (pos bf_size bf_off bi_size w abs_h top_down
    planes bpp comp img_size clr_used md mp mb : Int) :
    ((bmp_checked_get_u16le_typed buf (pos + 18) < 1 \/ bmp_checked_get_u16le_typed buf (pos + 20) < 1) ->
      bmp_checked_parse_dib_header_typed buf pos bf_size bf_off 12 md mp mb mt = bmp_checked_meta_fail_typed mt (-4)) /\
    (Ne bi_size 12 -> (bmp_checked_get_i32le_typed buf (pos + 18) <= 0 \/ bmp_checked_get_i32le_typed buf (pos + 22) = 0
      \/ bmp_checked_get_i32le_typed buf (pos + 22) = -2147483648) -> bmp_checked_parse_dib_header_typed buf pos bf_size
      bf_off bi_size md mp mb mt = bmp_checked_meta_fail_typed mt (-4)) /\
    ((w > md \/ abs_h > md) -> bmp_checked_parse_header_fields_typed buf pos bf_size bf_off bi_size w abs_h top_down
      planes bpp comp img_size clr_used md mp mb mt = bmp_checked_meta_fail_typed mt (-4)) := by
  refine And.intro (fun hbad => ?_) (And.intro (fun hne hbad => ?_) (fun hbad => ?_))
  . unfold bmp_checked_parse_dib_header_typed; rw [dT rfl]; dsimp only; rw [dT (by simp only [lB]; omega)]
  . unfold bmp_checked_parse_dib_header_typed; rw [dF hne]; dsimp only; rw [dT (by simp only [lB]; omega)]
  . unfold bmp_checked_parse_header_fields_typed; rw [dT (by simp only [lB]; omega)]

/-- Universal Theorem 6: exact format validation (`-5`): `bpp-valid?` for OS/2 (`12`) vs
    Windows (`>= 40`), `bitfields-masks-valid?` (non-zero, pairwise disjoint, 16-bit range
    when `bpp = 16`), and `check-format` across `planes`, `bpp`, `BI_RGB`, `BI_RLE8`,
    `BI_RLE4`, `BI_BITFIELDS`, and unknown compressions. -/
theorem bmp_format_planes_bpp_comp_bitfields_universal (buf : List Int) (pos bf_size bi_size planes bpp comp top_down :
    Int) :
    (bmp_checked_bpp_valid_p_typed 12 bpp = true <-> bpp = 1 \/ bpp = 4 \/ bpp = 8 \/ bpp = 24) /\
    (Ne bi_size 12 -> (bmp_checked_bpp_valid_p_typed bi_size bpp = true <-> bpp = 1 \/ bpp = 4 \/ bpp = 8 \/ bpp = 16 \/
      bpp = 24 \/ bpp = 32)) /\
    (forall m : Int, bmp_checked_mask_contiguous_p_typed m = true <-> m > 0 /\ aFxAndInt (aFxAddInt m (aFxAndInt m
      (aFxSubInt 0 m))) m = 0) /\
    (bmp_checked_bitfields_masks_valid_p_typed buf pos bf_size bi_size bpp = true <-> (if bi_size >= 56 then 70 else 66)
      <= bf_size /\
      let rm := bmp_checked_get_u32le_typed buf (pos + 54)
      let gm := bmp_checked_get_u32le_typed buf (pos + 58)
      let bm := bmp_checked_get_u32le_typed buf (pos + 62)
      let am := if bi_size >= 56 then bmp_checked_get_u32le_typed buf (pos + 66) else 0
      let max_m := if bpp = 32 then 4294967295 else 65535
      bmp_checked_mask_contiguous_p_typed rm = true /\
      bmp_checked_mask_contiguous_p_typed gm = true /\
      bmp_checked_mask_contiguous_p_typed bm = true /\
      rm <= max_m /\
      gm <= max_m /\
      bm <= max_m /\
      aFxAndInt rm gm = 0 /\
      aFxAndInt rm bm = 0 /\
      aFxAndInt gm bm = 0 /\
      (am = 0 \/ (bmp_checked_mask_contiguous_p_typed am = true /\ am <= max_m /\ aFxAndInt am (aFxOrInt (aFxOrInt rm
        gm) bm) = 0))) /\
      ((Ne planes 1 \/ bmp_checked_bpp_valid_p_typed bi_size bpp = false) -> bmp_checked_check_format_typed buf pos
        bf_size bi_size planes bpp comp top_down = -5) /\
      (planes = 1 -> bmp_checked_bpp_valid_p_typed bi_size bpp = true -> bmp_checked_check_format_typed buf pos bf_size
        bi_size planes bpp comp top_down = if comp = 0 then 0 else if comp = 1 then (if bpp = 8 /\ top_down = 0 then 0
        else -5) else if comp = 2 then (if bpp = 4 /\ top_down = 0 then 0 else -5) else if comp = 3 then (if bi_size >=
        40 /\ (bpp = 16 \/ bpp = 32) /\ bmp_checked_bitfields_masks_valid_p_typed buf pos bf_size bi_size bpp = true
        then 0 else -5) else -5) := by
  refine And.intro ?_ (And.intro (fun hne => ?_) (And.intro (fun m => ?_) (And.intro ?_ (And.intro (fun hbad => ?_)
    (fun hp hb => ?_)))))
  . unfold bmp_checked_bpp_valid_p_typed; rw [dT rfl]; simp only [lB]; omega
  . unfold bmp_checked_bpp_valid_p_typed; rw [dF hne]; simp only [lB]; omega
  . unfold bmp_checked_mask_contiguous_p_typed; simp only [lB]
  . dsimp only; unfold bmp_checked_bitfields_masks_valid_p_typed; dsimp only
    by_cases h56 : bi_size >= 56 <;> by_cases h32 : bpp = 32 <;>
      simp only [h56, h32, dite_true, dite_false, ite_true, ite_false, lB, Int.not_lt, and_assoc, true_or]
  . unfold bmp_checked_check_format_typed; rw [dT (by simp only [lB]; exact hbad)]
  . unfold bmp_checked_check_format_typed; rw [dF (by simp only [lB, hb]; omega)]
    simp only [dite_eq_ite, lB, and_assoc]

/-- Universal Theorem 7: exact palette entry cap and `bfOffBits` bounds (`-6`) in
    `max-palette-entries` and `check-palette-and-offset`. -/
theorem bmp_palette_and_bfoffbits_bounds_universal (bi_size bpp comp clr_used bf_off bf_size : Int) :
    (bmp_checked_max_palette_entries_typed bpp = if bpp = 1 then 2 else if bpp = 4 then 16 else if bpp = 8 then 256
      else 0) /\
    (let pal_entry_sz := if bi_size = 12 then 3 else 4
     let extra_masks := if bi_size = 40 /\ comp = 3 then 12 else 0
     let pal_off := 14 + bi_size + extra_masks
     let max_pal := bmp_checked_max_palette_entries_typed bpp
     let pal_entries := if bpp <= 8 /\ clr_used = 0 then max_pal else clr_used
     let min_off := pal_off + pal_entries * pal_entry_sz
     bmp_checked_check_palette_and_offset_typed bi_size bpp comp clr_used bf_off bf_size = if (bpp <= 8 /\ clr_used >
     max_pal) \/ (bpp > 8 /\ clr_used > 256) \/ bf_off < min_off \/ bf_off > bf_size then -6 else 0) := by
  refine And.intro (by unfold bmp_checked_max_palette_entries_typed; simp only [dite_eq_ite]) ?_
  dsimp only; unfold bmp_checked_check_palette_and_offset_typed; dsimp only; simp only [dite_eq_ite, lB]
  by_cases h1 : bpp <= 8 /\ clr_used > bmp_checked_max_palette_entries_typed bpp
  . rw [ite_eq_left h1, ite_eq_left (Or.inl h1)]
  rw [ite_eq_right h1]; by_cases h2 : bpp > 8 /\ clr_used > 256
  . rw [ite_eq_left h2, ite_eq_left (Or.inr (Or.inl h2))]
  rw [ite_eq_right h2]; split <;> split <;> first | rfl | omega

/-- Universal Theorem 8: 61-bit overflow-safe `bmp-row-stride` (`((w * bpp + 31) / 32) * 4`)
    and `bmp-decoded-bytes` (`w * h * 4 <= max_fixnum`). -/
theorem bmp_row_stride_and_decoded_bytes_overflow_safe_universal (w h bpp : Int) :
    (bmp_checked_bmp_row_stride_typed w bpp = if w < 1 \/ w > 2147483647 \/ bpp < 1 \/ bpp > 32 then -1 else Int.fdiv (w
      * bpp + 31) 32 * 4) /\
    (1 <= w -> w <= 2147483647 -> 1 <= bpp -> bpp <= 32 -> 4 <= bmp_checked_bmp_row_stride_typed w bpp /\
      bmp_checked_bmp_row_stride_typed w bpp % 4 = 0) /\
    (bmp_checked_bmp_decoded_bytes_typed w h = if w < 1 \/ w > 2147483647 \/ h < 1 \/ h > 2147483647 \/ h >
      bmp_checked_div_pos_typed (bmp_checked_div_pos_typed bmp_checked_max_fixnum_typed 4) w then -1 else w * h * 4) /\
    (bmp_checked_bmp_decoded_bytes_typed w h >= 0 -> 4 <= bmp_checked_bmp_decoded_bytes_typed w h /\
      bmp_checked_bmp_decoded_bytes_typed w h <= bmp_checked_max_fixnum_typed) := by
  unfold bmp_checked_bmp_row_stride_typed bmp_checked_bmp_decoded_bytes_typed
  refine And.intro (by simp only [dite_eq_ite, lB, or_assoc]) (And.intro (fun hw1 hw2 hb1 hb2 => ?_) (And.intro
    (by simp only [dite_eq_ite, lB, or_assoc]; repeat' split; all_goals omega) (fun hnn => ?_)))
  . rw [dF (by simp only [lB]; omega)]; have hmul : 1 <= w * bpp := Int.mul_pos (by omega) (by omega)
    have hdiv : 1 <= Int.fdiv (w * bpp + 31) 32 := by rw [Int.fdiv_eq_ediv]; omega
    omega
  . split at hnn
    . omega
    . rename_i h1; simp only [lB] at h1; split at hnn
      . omega
      . rename_i h2; rw [dF (by simp only [lB]; omega), dF h2]
        have hdiv_eq : bmp_checked_div_pos_typed (bmp_checked_div_pos_typed bmp_checked_max_fixnum_typed 4) w =
            (288230376151711743 : Int) / w := by
          unfold bmp_checked_div_pos_typed bmp_checked_max_fixnum_typed
          rw [dF (by omega), dF (by omega), show Int.fdiv 1152921504606846975 4 = 288230376151711743 by decide,
            alien_fdiv_pos_eq _ _ (by omega)]
        have hwh1 : 1 <= w * h := Int.mul_pos (by omega) (by omega)
        have h1' : w * h <= w * ((288230376151711743 : Int) / w) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hrem := Int.mul_ediv_add_emod 288230376151711743 w
        have hmod_nn : 0 <= (288230376151711743 : Int) % w := Int.emod_nonneg _ (by omega)
        unfold bmp_checked_max_fixnum_typed; omega

/-- Universal Theorem 9: bomb caps (`-7`), `biSizeImage` desync (`-10`), and exact 10-slot
    metadata write in `parse-header-fields`. -/
theorem bmp_bomb_caps_and_bisizeimage_desync_universal (buf mt : List Int) (pos bf_size bf_off bi_size w abs_h top_down
    planes bpp comp img_size clr_used md mp mb : Int) (hdim : w <= md /\ abs_h <= md) (hfmt : 0 <=
      bmp_checked_check_format_typed buf pos bf_size bi_size planes bpp comp top_down) (hpal : 0 <=
      bmp_checked_check_palette_and_offset_typed bi_size bpp comp clr_used bf_off bf_size) :
    let stride := bmp_checked_bmp_row_stride_typed w bpp
    let dec := bmp_checked_bmp_decoded_bytes_typed w abs_h
    ((stride < 4 \/ dec < 4 \/ abs_h > bmp_checked_div_pos_typed bmp_checked_max_fixnum_typed stride \/ abs_h >
    bmp_checked_div_pos_typed mp w \/ dec > mb) -> bmp_checked_parse_header_fields_typed buf pos bf_size bf_off bi_size
      w abs_h top_down planes bpp comp img_size clr_used md mp mb mt = bmp_checked_meta_fail_typed mt (-7)) /\
    (4 <= stride -> 4 <= dec -> abs_h <= bmp_checked_div_pos_typed bmp_checked_max_fixnum_typed stride -> abs_h <=
      bmp_checked_div_pos_typed mp w -> dec <= mb -> bmp_checked_parse_header_fields_typed buf pos bf_size bf_off
      bi_size w abs_h top_down planes bpp comp img_size clr_used md mp mb mt = if img_size > bf_size - bf_off \/ ((comp
      = 0 \/ comp = 3) /\ img_size > 0 /\ img_size < stride * abs_h) then bmp_checked_meta_fail_typed mt (-10)
      else bmp_checked_meta_write_typed mt (pos + bf_size) w abs_h bpp comp top_down bf_off stride dec (pos + bf_size))
      := by
  dsimp only; refine And.intro (fun hbomb => ?_) (fun hs4 hd4 hfix hpx hdec => ?_)
  all_goals unfold bmp_checked_parse_header_fields_typed; rw [dF (by simp only [lB]; omega), dF (by omega)]
  all_goals rw [dF (by omega)]; dsimp only
  . by_cases h4 : bmp_checked_bmp_row_stride_typed w bpp < 4 \/ bmp_checked_bmp_decoded_bytes_typed w abs_h < 4
    . rw [dT (by simp only [lB]; omega)]
    . rw [dF (by simp only [lB]; omega), dT (by simp only [lB]; omega)]
  . rw [dF (by simp only [lB]; omega), dF (by simp only [lB]; omega)]
    by_cases hdes : img_size > bf_size - bf_off \/ ((comp = 0 \/ comp = 3) /\ img_size > 0 /\
        img_size < bmp_checked_bmp_row_stride_typed w bpp * abs_h)
    . rw [dT (by simp only [lB]; omega), ite_eq_left hdes]
    . rw [dF (by simp only [lB]; omega), ite_eq_right hdes]

/-- Universal Theorem 10: post-header validation in `bmp-validate-into`: truncated
    uncompressed pixel array (`-8`), invalid RLE8/RLE4 stream (`-9`), trailing bytes without
    `FLAG-ALLOW-TRAILING` (`-12`), and acceptance when all checks pass. -/
theorem bmp_validate_uncompressed_truncation_and_trailing_universal (buf mt : List Int) (pos end_ flags md mp mb : Int)
    (hm1_ok : 0 <= bmp_checked_bmp_meta_rc_typed (bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb
      mt)) :
    let m1 := bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt
    let w := bmp_checked_get_i64_typed m1 1
    let abs_h := bmp_checked_get_i64_typed m1 2
    let bpp := bmp_checked_get_i64_typed m1 3
    let comp := bmp_checked_get_i64_typed m1 4
    let bf_off := bmp_checked_get_i64_typed m1 6
    let stride := bmp_checked_get_i64_typed m1 7
    let cend := bmp_checked_get_i64_typed m1 9
    let img_size := bmp_checked_get_u32le_typed buf (pos + 34)
    let clr_used := bmp_checked_get_u32le_typed buf (pos + 46)
    let rle_end := if img_size > 0 then pos + (bf_off + img_size) else cend
    let pal_entries := if clr_used > 0 then clr_used else if bpp = 8 then 256 else 16
    (((comp = 0 \/ comp = 3) /\ (cend - pos) - bf_off < stride * abs_h) -> bmp_checked_bmp_validate_into_typed buf pos
    end_ flags md mp mb mt = bmp_checked_meta_fail_typed m1 (-8)) /\
    (Not ((comp = 0 \/ comp = 3) /\ (cend - pos) - bf_off < stride * abs_h) -> ((comp = 1 \/ comp = 2) /\
      bmp_checked_rle_validate_typed buf (pos + bf_off) rle_end w abs_h (decide (comp = 2)) pal_entries < 0) ->
      bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt = bmp_checked_meta_fail_typed m1 (-9)) /\
    (Not ((comp = 0 \/ comp = 3) /\ (cend - pos) - bf_off < stride * abs_h) -> Not ((comp = 1 \/ comp = 2) /\
      bmp_checked_rle_validate_typed buf (pos + bf_off) rle_end w abs_h (decide (comp = 2)) pal_entries < 0) ->
      bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt = if bmp_checked_flag_set_p_typed flags 1
      = false /\ cend < end_ then bmp_checked_meta_fail_typed m1 (-12) else m1) := by
  dsimp only
  generalize hm1_def : bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md mp mb mt = m1 at *
  refine And.intro (fun h8 => ?_) (And.intro (fun hn8 h9 => ?_) (fun hn8 hn9 => ?_))
  all_goals unfold bmp_checked_bmp_validate_into_typed; dsimp only; rw [hm1_def, dF (by omega)]
  . rw [dT (by simp only [lB]; omega)]
  . rw [dF (by simp only [lB]; omega), dT (by simp only [lB, dite_eq_ite]; exact h9)]
  . rw [dF (by simp only [lB]; omega), dF (by simp only [lB, dite_eq_ite]; exact hn9)]; simp only [dite_eq_ite, lB]

/-- Universal Theorem 11: RLE8/RLE4 anti-CVE entry guard, missing EOB / truncated 2-byte
    command rejection (`-9`), and exact EOB (`0x00 0x01`) acceptance (`0`). -/
theorem bmp_rle_eob_and_truncation_universal (buf : List Int) (start p limit w h pal_entries x y rem : Int) (is_rle4 :
    Bool) (hrem : rem >= 0) :
    ((start < 0 \/ start > limit \/ pal_entries <= 0) -> bmp_checked_rle_validate_typed buf start limit w h is_rle4
      pal_entries = -9) /\
    ((rem <= 0 \/ p + 2 > limit) -> bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4 pal_entries x y rem hrem
      = -9) /\
    (rem > 0 -> p + 2 <= limit -> bmp_checked_get_u8_typed buf p = 0 -> bmp_checked_get_u8_typed buf (p + 1) = 1 ->
      bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4 pal_entries x y rem hrem = 0) := by
  refine And.intro (fun hbad => ?_) (And.intro (fun hbad => ?_) (fun hr hp hcnt hval => ?_))
  . unfold bmp_checked_rle_validate_typed; rw [dT (by simp only [lB]; omega)]
  . unfold bmp_checked_rle_validate_loop_typed; by_cases hr : rem <= 0
    . rw [dT hr]
    . rw [dF hr, dT (by omega)]
  . unfold bmp_checked_rle_validate_loop_typed; rw [dF (by omega), dF (by omega)]; dsimp only
    rw [dF (by omega), dT hval]

/-- Universal Theorem 12: RLE8/RLE4 encoded run (`cnt > 0`) and EOL (`0x00 0x00`) anti-CVE
    step invariants: OOB run (`y >= h \/ x + cnt > w`), OOB palette index (`hi >= pal_entries` or
    RLE4 `cnt > 1 /\ lo >= pal_entries`), and OOB EOL (`y >= h`) fail closed with `-9`, while
    in-bounds commands advance the cursor cleanly. -/
theorem bmp_rle_run_and_eol_oob_universal (buf : List Int) (p limit w h pal_entries x y rem : Int) (is_rle4 : Bool)
    (hrem : rem >= 0) (hremp : rem > 0) (hp : p + 2 <= limit) :
    let cnt := bmp_checked_get_u8_typed buf p
    let val := bmp_checked_get_u8_typed buf (p + 1)
    let hi := if is_rle4 = true then Int.fdiv val 16 else val
    let lo := if is_rle4 = true then Int.fmod val 16 else val
    (cnt > 0 -> (y >= h \/ x + cnt > w \/ hi >= pal_entries \/ (is_rle4 = true /\ cnt > 1 /\ lo >= pal_entries)) ->
    bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4 pal_entries x y rem hrem = -9) /\
    (cnt > 0 -> y < h -> x + cnt <= w -> hi < pal_entries -> Not (is_rle4 = true /\ cnt > 1 /\ lo >= pal_entries) ->
      bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4 pal_entries x y rem hrem
      = bmp_checked_rle_validate_loop_typed buf (p + 2) limit w h is_rle4 pal_entries (x + cnt) y (rem - 1) (by omega))
      /\
    (cnt = 0 -> val = 0 -> y >= h -> bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4 pal_entries x y rem
      hrem = -9) /\
    (cnt = 0 -> val = 0 -> y < h -> bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4 pal_entries x y rem hrem
      = bmp_checked_rle_validate_loop_typed buf (p + 2) limit w h is_rle4 pal_entries 0 (y + 1) (rem - 1) (by omega)) :=
      by
  dsimp only
  refine And.intro (fun hcnt hoob => ?_) (And.intro (fun hcnt hy hx hhi hlo => ?_) (And.intro (fun hcnt hval hy => ?_)
    (fun hcnt hval hy => ?_)))
  all_goals conv => lhs; rw [bmp_checked_rle_validate_loop_typed]
  all_goals rw [dF (by omega), dF (by omega)]; dsimp only
  . rw [dT hcnt]
    rw [dT (by cases is_rle4 <;> simp only [lB, dite_eq_ite, eq_self, ite_true, ite_false] at hoob |- <;> omega)]
  . rw [dT hcnt]
    rw [dF (by cases is_rle4 <;> simp only [lB, dite_eq_ite, eq_self, ite_true, ite_false] at hhi hlo |- <;> omega)]
  . rw [dF (by omega), dF (by omega), dT hval, dT hy]
  . rw [dF (by omega), dF (by omega), dT hval, dF (by omega)]

/-- Universal Theorem 13: RLE8/RLE4 delta escape (`0x00 0x02 dx dy`) anti-CVE step invariants:
    truncated delta (`p + 4 > limit`) or OOB target (`x + dx >= w \/ y + dy >= h`) fails closed
    with `-9`, while an in-bounds delta advances `(p + 4, x + dx, y + dy, rem - 1)`. -/
theorem bmp_rle_delta_escape_oob_universal (buf : List Int) (p limit w h pal_entries x y rem : Int) (is_rle4 : Bool)
    (hrem : rem >= 0) (hremp : rem > 0) (hp : p + 2 <= limit) (hcnt : bmp_checked_get_u8_typed buf p = 0) (hval :
      bmp_checked_get_u8_typed buf (p + 1) = 2) :
    let dx := bmp_checked_get_u8_typed buf (p + 2)
    let dy := bmp_checked_get_u8_typed buf (p + 3)
    ((p + 4 > limit \/ x + dx >= w \/ y + dy >= h) -> bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4
    pal_entries x y rem hrem = -9) /\
    (p + 4 <= limit -> x + dx < w -> y + dy < h -> bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4
      pal_entries x y rem hrem = bmp_checked_rle_validate_loop_typed buf (p + 4) limit w h is_rle4 pal_entries (x + dx)
      (y + dy) (rem - 1) (by omega)) := by
  dsimp only; refine And.intro (fun hbad => ?_) (fun h4 hdx hdy => ?_)
  all_goals conv => lhs; rw [bmp_checked_rle_validate_loop_typed]
  all_goals rw [dF (by omega), dF (by omega)]; dsimp only; rw [dF (by omega), dF (by omega), dF (by omega), dT hval]
  all_goals rw [show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega]
  . by_cases htr : p + 4 > limit
    . rw [dT htr]
    . rw [dF htr, dT (by simp only [lB]; omega)]
  . rw [dF (by omega), dF (by simp only [lB]; omega)]

private theorem rle_abs_pal_ok_oob_false (buf : List Int) (q i pal rem : Int) (is_rle4 : Bool) (hrem : rem >= 0) (k :
    Int) (hk0 : i <= k) (hk1 : k < i + rem) (hbad : (if is_rle4 = true then if Int.fmod k 2 = 0 then Int.fdiv
      (bmp_checked_get_u8_typed buf (q + Int.fdiv k 2)) 16 else Int.fmod (bmp_checked_get_u8_typed buf (q + Int.fdiv k
      2)) 16 else bmp_checked_get_u8_typed buf (q + k)) >= pal) :
    bmp_checked_rle_abs_pal_ok_p_typed buf q i is_rle4 pal rem hrem = false := by
  induction hn : rem.toNat generalizing i rem with
  | zero => omega
  | succ m ih =>
    unfold bmp_checked_rle_abs_pal_ok_p_typed; rw [dF (by omega)]; by_cases hki : k = i
    . subst hki
      cases is_rle4 <;> simp only [dite_eq_ite, ite_true, ite_false, Bool.false_eq_true, eq_self] at hbad |- <;>
        rw [ite_eq_right (by omega)]
    . rw [ih (i + 1) (rem - 1) (by omega) (by omega) (by omega) (by omega)]; simp only [dite_eq_ite, ite_self]

/-- Universal Theorem 14: RLE8/RLE4 absolute mode (`cnt = 0, val >= 3`) anti-CVE step
    invariants: truncated padded literal span (`p + 2 + padded > limit`), OOB horizontal /
    vertical cursor (`y >= h \/ x + val > w`), or OOB palette index at ANY literal index
    `0 <= k < val` (both RLE8 byte literals and RLE4 even/odd nibbles, proved universally
    by induction on `bmp_checked_rle_abs_pal_ok_p_typed`) fails closed with `-9`,
    while an in-bounds absolute run advances `(p + 2 + padded, x + val, y, rem - 1)`. -/
theorem bmp_rle_absolute_mode_oob_universal (buf : List Int) (p limit w h pal_entries x y rem : Int) (is_rle4 : Bool)
    (hrem : rem >= 0) (hremp : rem > 0) (hp : p + 2 <= limit) (hcnt : bmp_checked_get_u8_typed buf p = 0) (hval :
      bmp_checked_get_u8_typed buf (p + 1) >= 3) :
    let val := bmp_checked_get_u8_typed buf (p + 1)
    let raw := if is_rle4 = true then Int.fdiv (val + 1) 2 else val
    let padded := raw + Int.fmod raw 2
    let q2 := p + 2 + padded
    ((q2 > limit \/ y >= h \/ x + val > w \/ bmp_checked_rle_abs_pal_ok_p_typed buf (p + 2) 0 is_rle4 pal_entries val
    (by omega) = false) -> bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4 pal_entries x y rem hrem = -9) /\
    (q2 <= limit -> y < h -> x + val <= w -> bmp_checked_rle_abs_pal_ok_p_typed buf (p + 2) 0 is_rle4 pal_entries val
      (by omega) = true -> bmp_checked_rle_validate_loop_typed buf p limit w h is_rle4 pal_entries x y rem hrem
      = bmp_checked_rle_validate_loop_typed buf q2 limit w h is_rle4 pal_entries (x + val) y (rem - 1) (by omega)) /\
    (forall k : Int, 0 <= k -> k < val -> is_rle4 = false -> bmp_checked_get_u8_typed buf (p + 2 + k) >= pal_entries ->
      bmp_checked_rle_abs_pal_ok_p_typed buf (p + 2) 0 false pal_entries val (by omega) = false /\
      bmp_checked_rle_validate_loop_typed buf p limit w h false pal_entries x y rem hrem = -9) /\
    (forall k : Int, 0 <= k -> k < val -> is_rle4 = true ->
      (let b := bmp_checked_get_u8_typed buf (p + 2 + Int.fdiv k 2)
       (if Int.fmod k 2 = 0 then Int.fdiv b 16 else Int.fmod b 16) >= pal_entries) -> bmp_checked_rle_abs_pal_ok_p_typed
       buf (p + 2) 0 true pal_entries val (by omega) = false /\
       bmp_checked_rle_validate_loop_typed buf p limit w h true pal_entries x y rem hrem = -9) := by
  dsimp only
  refine And.intro (fun hbad => ?_) (And.intro (fun hq2 hy hx hbad => ?_) (And.intro (fun k hk0 hk1 hr hbad => ?_)
    (fun k hk0 hk1 hr hbad => ?_)))
  case' refine_3 =>
    subst hr; have hbad := rle_abs_pal_ok_oob_false buf (p + 2) 0 pal_entries (bmp_checked_get_u8_typed buf (p + 1))
      false (by omega) k hk0 (by omega) hbad
    refine And.intro hbad ?_
  case' refine_4 =>
    subst hr; have hbad := rle_abs_pal_ok_oob_false buf (p + 2) 0 pal_entries (bmp_checked_get_u8_typed buf (p + 1))
      true (by omega) k hk0 (by omega) hbad
    refine And.intro hbad ?_
  all_goals conv => lhs; rw [bmp_checked_rle_validate_loop_typed]
  all_goals simp only [show Not (rem <= 0) by omega, show Not (p + 2 > limit) by omega, hcnt, show Not ((0 : Int) > 0)
    by omega, show Not (bmp_checked_get_u8_typed buf (p + 1) = 1) by omega, show Not (bmp_checked_get_u8_typed buf
    (p + 1) = 0) by omega, show Not (bmp_checked_get_u8_typed buf (p + 1) = 2) by omega, show Not
    (bmp_checked_get_u8_typed buf (p + 1) < 0) by omega, dite_false, dite_eq_ite, lB, ite_false]
  case' refine_2 => simp only [hbad, lB, or_false]; rw [ite_eq_right (by cases is_rle4 <;> simp only [ite_true,
    ite_false, lB] at hq2 |- <;> omega)]
  all_goals first | rw [ite_eq_left hbad] | (simp only [hbad, eq_self, or_true, ite_true]; done)

private def ValidMetaSlots (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) : Prop :=
  (s0 < 0 -> s1 = -1 /\ s2 = -1 /\ s3 = -1 /\ s4 = -1 /\ s5 = -1 /\ s6 = -1 /\ s7 = -1 /\ s8 = -1 /\ s9 = -1) /\
  (s0 >= 0 -> s0 >= 26)

private theorem validMetaSlots_fail (e : Int) (he : e < 0) :
    ValidMetaSlots e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) :=
  And.intro (fun _ => by decide) (fun h => by omega)

private def fS (e : Int) : Nat -> Int := fun i => if i = 0 then e else -1

private theorem parse_header_fields_canonical (buf : List Int) (pos bf_size bf_off bi_size w abs_h top_down planes bpp
    comp img_size clr_used md mp mb : Int) (hpos : 0 <= pos) (hbf : 26 <= bf_size) :
    exists s : Nat -> Int, ValidMetaSlots (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) /\
    forall mt : List Int, bmp_checked_parse_header_fields_typed buf pos bf_size bf_off bi_size w abs_h top_down planes
      bpp comp img_size clr_used md mp mb mt = bmp_checked_meta_write_typed mt (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)
      (s 7) (s 8) (s 9) := by
  by_cases h1 : w > md \/ abs_h > md; refine Exists.intro (fS (-4)) (And.intro (validMetaSlots_fail (-4) (by omega)) ?_)
  rotate_left; by_cases h2 : bmp_checked_check_format_typed buf pos bf_size bi_size planes bpp comp top_down < 0
  refine Exists.intro (fS (-5)) (And.intro (validMetaSlots_fail (-5) (by omega)) ?_); rotate_left
  by_cases h3 : bmp_checked_check_palette_and_offset_typed bi_size bpp comp clr_used bf_off bf_size < 0
  refine Exists.intro (fS (-6)) (And.intro (validMetaSlots_fail (-6) (by omega)) ?_); rotate_left
  by_cases h4 : bmp_checked_bmp_row_stride_typed w bpp < 4 \/ bmp_checked_bmp_decoded_bytes_typed w abs_h < 4
  refine Exists.intro (fS (-7)) (And.intro (validMetaSlots_fail (-7) (by omega)) ?_); rotate_left
  by_cases h5 : abs_h > bmp_checked_div_pos_typed bmp_checked_max_fixnum_typed (bmp_checked_bmp_row_stride_typed w bpp)
    \/ abs_h > bmp_checked_div_pos_typed mp w \/ bmp_checked_bmp_decoded_bytes_typed w abs_h > mb
  refine Exists.intro (fS (-7)) (And.intro (validMetaSlots_fail (-7) (by omega)) ?_); rotate_left
  by_cases h6 : img_size > bf_size - bf_off \/ ((comp = 0 \/ comp = 3) /\ img_size > 0 /\
    img_size < bmp_checked_bmp_row_stride_typed w bpp * abs_h)
  refine Exists.intro (fS (-10)) (And.intro (validMetaSlots_fail (-10) (by omega)) ?_); rotate_left
  refine Exists.intro (fun i => [pos + bf_size, w, abs_h, bpp, comp, top_down, bf_off, bmp_checked_bmp_row_stride_typed
    w bpp, bmp_checked_bmp_decoded_bytes_typed w abs_h, pos + bf_size].getD i 0) (And.intro (And.intro
    (fun h => absurd h (by show Not (pos + bf_size < 0); omega)) (fun _ => by show pos + bf_size >= 26; omega)) ?_)
  all_goals intro mt; unfold bmp_checked_parse_header_fields_typed
  all_goals repeat (first | rw [dT (by first | assumption | omega | (simp only [lB]; omega))]
                          | rw [dF (by first | assumption | omega | (simp only [lB]; omega))] | dsimp only)
  all_goals rfl

private theorem parse_header_into_canonical (buf : List Int) (pos end_ flags md mp mb : Int) :
    exists s : Nat -> Int, ValidMetaSlots (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) /\
      forall mt : List Int, 10 <= aI64VecLenTyped mt -> bmp_checked_bmp_parse_header_into_typed buf pos end_ flags md
        mp mb mt = bmp_checked_meta_write_typed mt (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) := by
  have hn := alien_u8Len_nonneg buf
  by_cases h1 : pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ flags < 0 \/ flags > 3 \/ md < 0 \/ mp < 0 \/
    mb < 0
  refine Exists.intro (fS (-1)) (And.intro (validMetaSlots_fail (-1) (by omega)) ?_); rotate_left
  by_cases h2 : end_ - pos < 14 \/ Not (bmp_checked_get_u8_typed buf pos = 66 /\
    bmp_checked_get_u8_typed buf (pos + 1) = 77)
  refine Exists.intro (fS (-2)) (And.intro (validMetaSlots_fail (-2) (by omega)) ?_); rotate_left
  by_cases h3 : bmp_checked_get_u32le_typed buf (pos + 2) < 26 \/ bmp_checked_get_u32le_typed buf (pos + 2) > end_ - pos
  refine Exists.intro (fS (-2)) (And.intro (validMetaSlots_fail (-2) (by omega)) ?_); rotate_left
  by_cases h4 : (bmp_checked_flag_set_p_typed flags 2 && (!decide (bmp_checked_get_u16le_typed buf (pos + 6) = 0) ||
    !decide (bmp_checked_get_u16le_typed buf (pos + 8) = 0))) = true
  refine Exists.intro (fS (-3)) (And.intro (validMetaSlots_fail (-3) (by omega)) ?_); rotate_left
  by_cases h5 : (!bmp_checked_bmp_dib_size_valid_p_typed (bmp_checked_get_u32le_typed buf (pos + 14)) ||
    decide (14 + bmp_checked_get_u32le_typed buf (pos + 14) > bmp_checked_get_u32le_typed buf (pos + 2))) = true
  refine Exists.intro (fS (-3)) (And.intro (validMetaSlots_fail (-3) (by omega)) ?_); rotate_left
  by_cases h12 : bmp_checked_get_u32le_typed buf (pos + 14) = 12
  by_cases h6 : bmp_checked_get_u16le_typed buf (pos + 18) < 1 \/ bmp_checked_get_u16le_typed buf (pos + 20) < 1
  refine Exists.intro (fS (-4)) (And.intro (validMetaSlots_fail (-4) (by omega)) ?_); rotate_left
  refine Exists.elim (parse_header_fields_canonical buf pos (bmp_checked_get_u32le_typed buf (pos + 2))
    (bmp_checked_get_u32le_typed buf (pos + 10)) 12 (bmp_checked_get_u16le_typed buf (pos + 18))
    (bmp_checked_get_u16le_typed buf (pos + 20)) 0 (bmp_checked_get_u16le_typed buf (pos + 22))
    (bmp_checked_get_u16le_typed buf (pos + 24)) 0 0 0 md mp mb (by omega) (by omega))
    (fun s hs => Exists.intro s (And.intro hs.1 ?_)); rotate_left
  by_cases h7 : bmp_checked_get_i32le_typed buf (pos + 18) <= 0 \/ bmp_checked_get_i32le_typed buf (pos + 22) = 0 \/
    bmp_checked_get_i32le_typed buf (pos + 22) = -2147483648
  refine Exists.intro (fS (-4)) (And.intro (validMetaSlots_fail (-4) (by omega)) ?_); rotate_left
  refine Exists.elim (parse_header_fields_canonical buf pos (bmp_checked_get_u32le_typed buf (pos + 2))
    (bmp_checked_get_u32le_typed buf (pos + 10)) (bmp_checked_get_u32le_typed buf (pos + 14))
    (bmp_checked_get_i32le_typed buf (pos + 18)) (if _h : bmp_checked_get_i32le_typed buf (pos + 22) < 0 then
    0 - bmp_checked_get_i32le_typed buf (pos + 22) else bmp_checked_get_i32le_typed buf (pos + 22))
    (if _h : bmp_checked_get_i32le_typed buf (pos + 22) < 0 then 1 else 0) (bmp_checked_get_u16le_typed buf (pos + 26))
    (bmp_checked_get_u16le_typed buf (pos + 28)) (bmp_checked_get_u32le_typed buf (pos + 30))
    (bmp_checked_get_u32le_typed buf (pos + 34)) (bmp_checked_get_u32le_typed buf (pos + 46)) md mp mb (by omega)
    (by omega)) (fun s hs => Exists.intro s (And.intro hs.1 ?_))
  all_goals
    intro mt hm; unfold bmp_checked_bmp_parse_header_into_typed bmp_checked_bmp_has_sig_p_typed
      bmp_checked_check_bounds_typed bmp_checked_bmp_flags_valid_p_typed bmp_checked_parse_dib_header_typed
  all_goals repeat (first | rw [dT (by first | assumption | omega | (simp only [lB]; omega))]
                          | rw [dF (by first | assumption | omega | (simp only [lB]; omega))] | dsimp only)
  all_goals first | exact hs.2 mt | rfl

/-- Universal Theorem 15: end-to-end `bmp-validate-into` error-clearing and reuse-hygiene
    invariant across ALL inputs and ALL full-size metadata buffers (`len >= 10`):
    length is always preserved, all 10 output slots are independent of stale input contents,
    every error (`rc < 0`) clears slots `1..9` to `-1`, and every non-negative `rc` satisfies
    `rc >= 26` (so `rc >= 0` iff `rc > 0`). -/
theorem bmp_validate_into_error_hygiene_universal (buf mt : List Int) (pos end_ flags md mp mb : Int) (hmt : 10 <=
    aI64VecLenTyped mt) :
    let res := bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt
    aI64VecLenTyped res = aI64VecLenTyped mt /\
    (forall mt2 : List Int, 10 <= aI64VecLenTyped mt2 ->
      let res2 := bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt2
      forall j : Int, 0 <= j -> j < 10 -> aI64VecRefTyped res j = aI64VecRefTyped res2 j) /\
      (bmp_checked_bmp_meta_rc_typed res < 0 -> forall j : Int, 1 <= j -> j < 10 -> aI64VecRefTyped res j = -1) /\
      (bmp_checked_bmp_meta_rc_typed res >= 0 -> bmp_checked_bmp_meta_rc_typed res >= 26) := by
  dsimp only
  have hcan : exists s : Nat -> Int, ValidMetaSlots (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) /\
      forall m : List Int, 10 <= aI64VecLenTyped m ->
        aI64VecLenTyped (bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb m) = aI64VecLenTyped m /\
        bmp_checked_bmp_meta_rc_typed (bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb m) = s 0 /\
        forall j : Int, 0 <= j -> j < 10 -> aI64VecRefTyped (bmp_checked_bmp_validate_into_typed buf pos end_ flags
          md mp mb m) j = aI64VecRefTyped (bmp_checked_meta_write_typed m (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)
          (s 7) (s 8) (s 9)) j := by
    refine Exists.elim (parse_header_into_canonical buf pos end_ flags md mp mb) (fun s hs => ?_)
    have hok (t : Nat -> Int) (m : List Int) (hm : 10 <= aI64VecLenTyped m) :
        let r := bmp_checked_meta_write_typed m (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9)
        aI64VecLenTyped r = aI64VecLenTyped m /\ bmp_checked_bmp_meta_rc_typed r = t 0 /\ forall j : Int, 0 <= j ->
          j < 10 -> aI64VecRefTyped r j = aI64VecRefTyped r j :=
      And.intro (meta_write_len m _ _ _ _ _ _ _ _ _ _) (And.intro (meta_write_rc m hm _ _ _ _ _ _ _ _ _ _)
        (fun _ _ _ => rfl))
    have hfail (e : Int) (m : List Int) (hm : 10 <= aI64VecLenTyped m) :
        let r := bmp_checked_meta_fail_typed (bmp_checked_meta_write_typed m (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
          (s 6) (s 7) (s 8) (s 9)) e
        aI64VecLenTyped r = aI64VecLenTyped m /\ bmp_checked_bmp_meta_rc_typed r = fS e 0 /\ forall j : Int, 0 <= j ->
          j < 10 -> aI64VecRefTyped r j = aI64VecRefTyped (bmp_checked_meta_write_typed m (fS e 0) (fS e 1) (fS e 2)
          (fS e 3) (fS e 4) (fS e 5) (fS e 6) (fS e 7) (fS e 8) (fS e 9)) j := by
      have hm1 : 10 <= aI64VecLenTyped (bmp_checked_meta_write_typed m (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
        (s 8) (s 9)) := by rw [meta_write_len]; exact hm
      refine And.intro (by unfold bmp_checked_meta_fail_typed; rw [meta_write_len, meta_write_len])
        (And.intro (meta_fail_rc_typed _ e hm1) (fun j hj0 hj1 => ?_))
      unfold bmp_checked_meta_fail_typed
      rw [meta_write_ref _ hm1 _ _ _ _ _ _ _ _ _ _ j hj0 hj1, meta_write_ref m hm _ _ _ _ _ _ _ _ _ _ j hj0 hj1]; rfl
    by_cases hrc : s 0 < 0
    refine Exists.intro s (And.intro hs.1 ?_); rotate_left
    by_cases h8 : ((decide (s 4 = 0) || decide (s 4 = 3)) && decide (s 9 - pos - s 6 < s 7 * s 2)) = true
    refine Exists.intro (fS (-8)) (And.intro (validMetaSlots_fail (-8) (by omega)) ?_); rotate_left
    by_cases h9 : (s 4 = 1 \/ s 4 = 2) /\ bmp_checked_rle_validate_typed buf (pos + s 6) (if bmp_checked_get_u32le_typed
      buf (pos + 34) > 0 then pos + (s 6 + bmp_checked_get_u32le_typed buf (pos + 34)) else s 9) (s 1) (s 2)
      (decide (s 4 = 2)) (if bmp_checked_get_u32le_typed buf (pos + 46) > 0 then bmp_checked_get_u32le_typed buf
      (pos + 46) else if s 3 = 8 then 256 else 16) < 0
    refine Exists.intro (fS (-9)) (And.intro (validMetaSlots_fail (-9) (by omega)) ?_); rotate_left
    by_cases h12 : (!bmp_checked_flag_set_p_typed flags 1 && decide (s 9 < end_)) = true
    refine Exists.intro (fS (-12)) (And.intro (validMetaSlots_fail (-12) (by omega)) ?_); rotate_left
    refine Exists.intro s (And.intro hs.1 ?_)
    all_goals intro m hm; unfold bmp_checked_bmp_validate_into_typed; dsimp only; rw [hs.2 m hm]
    all_goals simp (disch := omega) only [meta_write_get_i64 m hm, meta_write_rc m hm, Int.reduceEq, ite_true,
      ite_false]
    all_goals repeat (first | rw [dT (by first | assumption | omega | (simp only [lB, dite_eq_ite]; omega))]
                            | rw [dF (by first | assumption | omega | (simp only [lB, dite_eq_ite]; omega))]
                            | dsimp only)
    all_goals first | with_reducible exact hok s m hm | with_reducible exact hfail _ m hm
  refine Exists.elim hcan (fun s hs => ?_)
  have hm := hs.2 mt hmt
  refine And.intro hm.1 (And.intro (fun mt2 hm2 j hj0 hj10 => ?_) (And.intro (fun hlt j hj1 hj10 => ?_)
    (fun hge => ?_)))
  . rw [hm.2.2 j hj0 hj10, (hs.2 mt2 hm2).2.2 j hj0 hj10, meta_write_ref mt hmt _ _ _ _ _ _ _ _ _ _ j hj0 hj10,
      meta_write_ref mt2 hm2 _ _ _ _ _ _ _ _ _ _ j hj0 hj10]
  . rw [hm.2.1] at hlt; have hv := hs.1.1 hlt
    rw [hm.2.2 j (by omega) hj10, meta_write_ref mt hmt _ _ _ _ _ _ _ _ _ _ j (by omega) hj10]
    have hcases : j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Int.reduceEq, ite_true, ite_false, hv]
  . rw [hm.2.1] at hge |-; exact hs.1.2 hge

/-- Universal Theorem 16: exact agreement between `bmp-valid?`, `bmp-validate`, and
    `bmp-validate-into` for any full-size `meta` (`len >= 10`), and exact equivalence
    `bmp-valid? = true <-> rc >= 0` (`<-> rc > 0`). -/
theorem bmp_valid_iff_rc_nonneg_universal
    (buf mt : List Int) (pos end_ flags md mp mb : Int)
    (hmt : 10 <= aI64VecLenTyped mt) :
    let rc_into := bmp_checked_bmp_meta_rc_typed
      (bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt)
    let rc := bmp_checked_bmp_validate_typed buf pos end_ flags md mp mb
    rc_into = rc /\
    (bmp_checked_bmp_valid_p_typed buf pos end_ flags md mp mb = true <-> rc > 0) /\
    (bmp_checked_bmp_valid_p_typed buf pos end_ flags md mp mb = true <-> rc >= 0) /\
    (bmp_checked_bmp_valid_p_typed buf pos end_ flags md mp mb = true <-> rc_into >= 0) := by
  dsimp only
  have hnew_len : 10 <= aI64VecLenTyped bmp_checked_bmp_meta_new_typed := by decide
  have hinv := bmp_validate_into_error_hygiene_universal buf mt pos end_ flags md mp mb hmt
  have hinv_new := bmp_validate_into_error_hygiene_universal buf _ pos end_ flags md mp mb hnew_len
  have hrc_eq : bmp_checked_bmp_meta_rc_typed (bmp_checked_bmp_validate_into_typed buf pos end_ flags md mp mb mt) =
      bmp_checked_bmp_validate_typed buf pos end_ flags md mp mb := by
    unfold bmp_checked_bmp_validate_typed bmp_checked_bmp_meta_rc_typed bmp_checked_get_i64_typed
    rw [hinv.1, hinv_new.1, dF (by omega), dT (by simp only [lB]; omega), dF (by omega), dT (by simp only [lB]; omega)]
    exact hinv.2.1 _ hnew_len 0 (by omega) (by omega)
  have hgt_iff : bmp_checked_bmp_valid_p_typed buf pos end_ flags md mp mb = true <->
      bmp_checked_bmp_validate_typed buf pos end_ flags md mp mb > 0 := by
    unfold bmp_checked_bmp_valid_p_typed; split <;> simp_all
  have hge_iff : bmp_checked_bmp_validate_typed buf pos end_ flags md mp mb > 0 <->
      bmp_checked_bmp_validate_typed buf pos end_ flags md mp mb >= 0 :=
    Iff.intro (fun h => by omega) (fun h => by have h26 := hinv_new.2.2.2 h; omega)
  exact And.intro hrc_eq (And.intro hgt_iff (And.intro (hgt_iff.trans hge_iff)
    (by rw [hrc_eq]; exact hgt_iff.trans hge_iff)))

/-- Universal Theorem 17: exact specification of `bmp-encode-rgb24-size` (overflow-free u32
    `bfSize` check) and `bmp-encode-rgb24-check` (`-1` on invalid args/src, `-11` on
    undersized `dst`, exact `total >= 58` otherwise). -/
theorem bmp_encode_rgb24_size_and_check_universal (w h : Int) (rgb : List Int) (rgb_off dst_len wp : Int) :
    (let stride := Int.fdiv (w * 3 + 3) 4 * 4
     bmp_checked_bmp_encode_rgb24_size_typed w h = if w < 1 \/ w > 2147483647 \/ h < 1 \/ h > 2147483647 \/ h >
     bmp_checked_div_pos_typed (4294967295 - 54) stride then -1 else 54 + stride * h) /\
    (let total := bmp_checked_bmp_encode_rgb24_size_typed w h
     ((total < 0 \/ bmp_checked_check_span_typed (aU8VecLenTyped rgb) rgb_off (w * h * 3) = false \/ dst_len < 0 \/ wp <
     0 \/ wp > dst_len) -> bmp_checked_bmp_encode_rgb24_check_typed w h rgb rgb_off dst_len wp = -1) /\
     (total >= 0 -> bmp_checked_check_span_typed (aU8VecLenTyped rgb) rgb_off (w * h * 3) = true -> 0 <= dst_len -> 0 <=
       wp -> wp <= dst_len -> bmp_checked_bmp_encode_rgb24_check_typed w h rgb rgb_off dst_len wp = if dst_len - wp <
       total then -11 else total)) := by
  dsimp only; refine And.intro ?_ (And.intro (fun hbad => ?_) (fun htot hsp hdl hwp hwd => ?_))
  . unfold bmp_checked_bmp_encode_rgb24_size_typed; simp only [dite_eq_ite, lB, or_assoc]; repeat' split
    all_goals omega
  all_goals unfold bmp_checked_bmp_encode_rgb24_check_typed; dsimp only
  . by_cases ht : bmp_checked_bmp_encode_rgb24_size_typed w h < 0
    . rw [dT ht]
    . rw [dF ht, dT (by simp only [bmp_checked_check_span_typed, lB] at hbad |-; omega)]
  . rw [dF (by omega), dF (by simp only [lB, hsp]; omega)]; simp only [dite_eq_ite]

/-- Universal Theorem 18: `bmp-encode-rgb24-into` leaves `dst` completely untouched on EVERY
    invalid-argument (`-1`) or destination-capacity (`-11`) error, and always preserves
    `aU8VecLenTyped dst`. -/
theorem bmp_encode_rgb24_error_leaves_dst_untouched_universal (w h : Int) (rgb : List Int) (rgb_off : Int) (dst : List
    Int) (wp : Int) :
    (bmp_checked_bmp_encode_rgb24_check_typed w h rgb rgb_off (aU8VecLenTyped dst) wp < 0 ->
      bmp_checked_bmp_encode_rgb24_into_typed w h rgb rgb_off dst wp = dst) /\
    aU8VecLenTyped (bmp_checked_bmp_encode_rgb24_into_typed w h rgb rgb_off dst wp) = aU8VecLenTyped dst := by
  refine And.intro (fun herr => ?_) ?_ <;> unfold bmp_checked_bmp_encode_rgb24_into_typed <;> dsimp only
  . rw [dT herr]
  . split
    . rfl
    . unfold bmp_checked_write_bmp24_rows_start_typed; split
      . exact write_bmp24_header_len dst wp w h _ _
      . rw [write_bmp24_rows_len, write_bmp24_header_len]

/-! ## Section 3: Concrete End-to-End Witness Theorems (Theorems 19..22, `Classical.choose` Buffers) -/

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

private theorem get_u8_put_u8_same (xs : List Int) (i v : Int)
    (hi0 : 0 <= i) (hi1 : i < aU8VecLenTyped xs) (hv0 : 0 <= v) (hv1 : v <= 255) :
    bmp_checked_get_u8_typed (bmp_checked_put_u8_typed xs i v) i = v := by
  unfold bmp_checked_put_u8_typed; rw [dT (by simp only [lB]; omega)]; unfold bmp_checked_get_u8_typed
  rw [alien_u8Len_set, dT (by simp only [lB]; omega)]; exact alien_u8Ref_set_same xs i v hi0 hi1 hv0 hv1

private theorem get_u8_put_u8_ne (xs : List Int) (i j v : Int) (hne : Ne j i) :
    bmp_checked_get_u8_typed (bmp_checked_put_u8_typed xs i v) j = bmp_checked_get_u8_typed xs j := by
  unfold bmp_checked_put_u8_typed; split
  . rename_i h; simp only [lB] at h; unfold bmp_checked_get_u8_typed; rw [alien_u8Len_set]; split
    . rename_i hj; simp only [lB] at hj; exact alien_u8Ref_set_ne xs i j v (by omega) (by omega) hne
    . rfl
  . rfl

private theorem get_u8_put_u16le_disjoint (xs : List Int) (p j v : Int) (hdisj : j < p \/ p + 2 <= j) :
    bmp_checked_get_u8_typed (bmp_checked_put_u16le_typed xs p v) j = bmp_checked_get_u8_typed xs j := by
  unfold bmp_checked_put_u16le_typed; rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_put_u32le_disjoint (xs : List Int) (p j v : Int) (hdisj : j < p \/ p + 4 <= j) :
    bmp_checked_get_u8_typed (bmp_checked_put_u32le_typed xs p v) j = bmp_checked_get_u8_typed xs j := by
  unfold bmp_checked_put_u32le_typed; repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_write_zero_pad_lt (dst : List Int) (dp rem j : Int) (hrem : rem >= 0) (hj : j < dp) :
    bmp_checked_get_u8_typed (bmp_checked_write_zero_pad_typed dst dp rem hrem) j = bmp_checked_get_u8_typed dst j := by
  fun_induction bmp_checked_write_zero_pad_typed dst dp rem hrem
  . rfl
  . rename_i ih; rw [ih (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_write_bgr_row_lt (rgb : List Int) (sp : Int) (dst : List Int)
    (dp rem j : Int) (hrem : rem >= 0) (hj : j < dp) :
    bmp_checked_get_u8_typed (bmp_checked_write_bgr_row_typed rgb sp dst dp rem hrem) j =
      bmp_checked_get_u8_typed dst j := by
  fun_induction bmp_checked_write_bgr_row_typed rgb sp dst dp rem hrem
  . rfl
  . rename_i ih; rw [ih (by omega)]; repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_write_bmp24_rows_lt (rgb : List Int) (rgb_off w row_bytes pad : Int) (dst : List Int) (dp rem j :
    Int) (hrem : rem >= 0) (hrb : 0 <= row_bytes) (hpad : 0 <= pad) (hj : j < dp) :
    bmp_checked_get_u8_typed (bmp_checked_write_bmp24_rows_typed rgb rgb_off w row_bytes pad dst dp rem hrem) j
      = bmp_checked_get_u8_typed dst j := by
  fun_induction bmp_checked_write_bmp24_rows_typed rgb rgb_off w row_bytes pad dst dp rem hrem
  . rfl
  . rename_i ih; rw [ih (by omega), get_u8_write_zero_pad_lt _ _ _ _ _ (by omega), get_u8_write_bgr_row_lt _ _ _ _ _ _ _
      (by omega)]

private theorem get_u16le_put_u16le_same (xs : List Int) (p v : Int) (hp0 : 0 <= p) (hp1 : p + 2 <= aU8VecLenTyped xs)
    (hbyte : aFxAndInt v 255 + aFxAndInt (aFxShrInt v 8) 255 * 256 = v) :
    bmp_checked_get_u16le_typed (bmp_checked_put_u16le_typed xs p v) p = v := by
  unfold bmp_checked_get_u16le_typed bmp_checked_put_u16le_typed
  have hb0 := aFxAndInt_255_bounds v; have hb1 := aFxAndInt_255_bounds (aFxShrInt v 8)
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_same _ _ _ (by omega) (by omega) hb0.1 hb0.2,
    get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len]; omega) hb1.1 hb1.2]; exact hbyte

private theorem get_u32le_put_u32le_same (xs : List Int) (p v : Int) (hp0 : 0 <= p) (hp1 : p + 4 <= aU8VecLenTyped xs)
    (hbyte : aFxAndInt v 255 + aFxAndInt (aFxShrInt v 8) 255 * 256 + (aFxAndInt (aFxShrInt v 16) 255 * 65536 + aFxAndInt
      (aFxShrInt v 24) 255 * 16777216) = v) :
    bmp_checked_get_u32le_typed (bmp_checked_put_u32le_typed xs p v) p = v := by
  unfold bmp_checked_get_u32le_typed bmp_checked_put_u32le_typed
  have hb0 := aFxAndInt_255_bounds v; have hb1 := aFxAndInt_255_bounds (aFxShrInt v 8)
  have hb2 := aFxAndInt_255_bounds (aFxShrInt v 16); have hb3 := aFxAndInt_255_bounds (aFxShrInt v 24)
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega),
    get_u8_put_u8_same _ _ _ (by omega) (by omega) hb0.1 hb0.2, get_u8_put_u8_ne _ _ _ _ (by omega),
    get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len]; omega) hb1.1 hb1.2,
    get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len]; omega)
    hb2.1 hb2.2, get_u8_put_u8_same _ _ _ (by omega) (by rw [put_u8_len, put_u8_len, put_u8_len]; omega) hb3.1 hb3.2]
  exact hbyte

private theorem get_u16le_put_u16le_disjoint (xs : List Int) (p q v : Int) (h : q + 2 <= p \/ p + 2 <= q) :
    bmp_checked_get_u16le_typed (bmp_checked_put_u16le_typed xs p v) q = bmp_checked_get_u16le_typed xs q := by
  unfold bmp_checked_get_u16le_typed; repeat rw [get_u8_put_u16le_disjoint _ _ _ _ (by omega)]

private theorem get_u16le_put_u32le_disjoint (xs : List Int) (p q v : Int) (h : q + 2 <= p \/ p + 4 <= q) :
    bmp_checked_get_u16le_typed (bmp_checked_put_u32le_typed xs p v) q = bmp_checked_get_u16le_typed xs q := by
  unfold bmp_checked_get_u16le_typed; repeat rw [get_u8_put_u32le_disjoint _ _ _ _ (by omega)]

private theorem get_u32le_put_u16le_disjoint (xs : List Int) (p q v : Int) (h : q + 4 <= p \/ p + 2 <= q) :
    bmp_checked_get_u32le_typed (bmp_checked_put_u16le_typed xs p v) q = bmp_checked_get_u32le_typed xs q := by
  unfold bmp_checked_get_u32le_typed; repeat rw [get_u8_put_u16le_disjoint _ _ _ _ (by omega)]

private theorem get_u32le_put_u32le_disjoint (xs : List Int) (p q v : Int) (h : q + 4 <= p \/ p + 4 <= q) :
    bmp_checked_get_u32le_typed (bmp_checked_put_u32le_typed xs p v) q = bmp_checked_get_u32le_typed xs q := by
  unfold bmp_checked_get_u32le_typed; repeat rw [get_u8_put_u32le_disjoint _ _ _ _ (by omega)]

private theorem get_u16le_write_bmp24_rows_lt (rgb : List Int) (rgb_off w row_bytes pad : Int) (dst : List Int) (dp rem
    q : Int) (hrem : rem >= 0) (hrb : 0 <= row_bytes) (hpad : 0 <= pad) (hq : q + 2 <= dp) :
    bmp_checked_get_u16le_typed (bmp_checked_write_bmp24_rows_typed rgb rgb_off w row_bytes pad dst dp rem hrem) q
      = bmp_checked_get_u16le_typed dst q := by
  unfold bmp_checked_get_u16le_typed; repeat rw [get_u8_write_bmp24_rows_lt _ _ _ _ _ _ _ _ _ hrem hrb hpad (by omega)]

private theorem get_u32le_write_bmp24_rows_lt (rgb : List Int) (rgb_off w row_bytes pad : Int) (dst : List Int) (dp rem
    q : Int) (hrem : rem >= 0) (hrb : 0 <= row_bytes) (hpad : 0 <= pad) (hq : q + 4 <= dp) :
    bmp_checked_get_u32le_typed (bmp_checked_write_bmp24_rows_typed rgb rgb_off w row_bytes pad dst dp rem hrem) q
      = bmp_checked_get_u32le_typed dst q := by
  unfold bmp_checked_get_u32le_typed; repeat rw [get_u8_write_bmp24_rows_lt _ _ _ _ _ _ _ _ _ hrem hrb hpad (by omega)]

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
    bmp_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  unfold bmp_checked_get_u8_typed sparseBuf aU8VecLenTyped aU8VecRefTyped aU8Wrap
  have hspec := Classical.choose_spec (sparseBuf_exists n f); rw [hspec.1]; have hlt : j.toNat < n := by omega
  rw [dT (by simp only [lB, Int.ofNat_eq_natCast]; omega)]
  simp only [show Not (j < 0) by omega, reduceIte, hspec.2 j.toNat hlt, Option.getD_some]; omega

private theorem sparseBuf_getN (n : Nat) (f : Nat -> Int) (q : Nat) (hq : q < n) (hf : 0 <= f q /\ f q < 256) :
    bmp_checked_get_u8_typed (sparseBuf n f) (q : Int) = f q := by
  have h := sparseBuf_get n f q (by omega) (by omega) (by rw [Int.toNat_natCast]; exact hf.1)
    (by rw [Int.toNat_natCast]; exact hf.2)
  rwa [Int.toNat_natCast] at h

private theorem sparseBuf_get_u16le (n : Nat) (f : Nat -> Int) (p : Nat) (hp : p + 2 <= n) (hf0 : 0 <= f p /\ f p < 256)
    (hf1 : 0 <= f (p + 1) /\ f (p + 1) < 256) :
    bmp_checked_get_u16le_typed (sparseBuf n f) (p : Int) = f p + f (p + 1) * 256 := by
  unfold bmp_checked_get_u16le_typed
  rw [show (p : Int) + 1 = ((p + 1 : Nat) : Int) by omega, sparseBuf_getN n f p (by omega) hf0,
    sparseBuf_getN n f (p + 1) (by omega) hf1]

private theorem sparseBuf_get_u32le (n : Nat) (f : Nat -> Int) (p : Nat) (hp : p + 4 <= n) (hf0 : 0 <= f p /\ f p < 256)
    (hf1 : 0 <= f (p + 1) /\ f (p + 1) < 256) (hf2 : 0 <= f (p + 2) /\ f (p + 2) < 256) (hf3 : 0 <= f (p + 3) /\ f (p +
      3) < 256) :
    bmp_checked_get_u32le_typed (sparseBuf n f) (p : Int) = (f p + f (p + 1) * 256) + (f (p + 2) * 65536 + f (p + 3) *
      16777216) := by
  unfold bmp_checked_get_u32le_typed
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

private noncomputable def witnessSrcRgb24 : List Int :=
  sparseBuf 6 (fun i => match i with | 0 => 10 | 1 => 20 | 2 => 30 | 3 => 40 | 4 => 50 | _ => 60)

private noncomputable def witnessDst62 : List Int :=
  sparseBuf 62 (fun _ => 170)

/-- Witness Theorem 19: canonical `bmp-encode-rgb24-into` (`w = 2, h = 1`, `stride = 8`,
    `total = 62 B`) round-trips through `bmp-validate-into` over a `0xAA`-dirtied `meta` with
    `rc = 62`, exact 10-slot metadata `[62, 2, 1, 24, 0, 0, 54, 8, 8, 62]`, and `bmp-valid? = true`. -/
theorem witness_encode_rgb24_roundtrip :
    let enc := bmp_checked_bmp_encode_rgb24_into_typed 2 1 witnessSrcRgb24 0 witnessDst62 0
    let res := bmp_checked_bmp_validate_into_typed enc 0 62 0 1024 1048576 4194304 dirtyMeta
    bmp_checked_bmp_encode_rgb24_check_typed 2 1 witnessSrcRgb24 0 (aU8VecLenTyped witnessDst62) 0 = 62 /\
    aU8VecLenTyped enc = 62 /\
    bmp_checked_bmp_meta_rc_typed res = 62 /\
    aI64VecRefTyped res 0 = 62 /\
    aI64VecRefTyped res 1 = 2 /\
    aI64VecRefTyped res 2 = 1 /\
    aI64VecRefTyped res 3 = 24 /\
    aI64VecRefTyped res 4 = 0 /\
    aI64VecRefTyped res 5 = 0 /\
    aI64VecRefTyped res 6 = 54 /\
    aI64VecRefTyped res 7 = 8 /\
    aI64VecRefTyped res 8 = 8 /\
    aI64VecRefTyped res 9 = 62 /\
    bmp_checked_bmp_valid_p_typed enc 0 62 0 1024 1048576 4194304 = true := by
  dsimp only
  have hdst_len : aU8VecLenTyped witnessDst62 = 62 := sparseBuf_len 62 _
  have hsrc_len : aU8VecLenTyped witnessSrcRgb24 = 6 := sparseBuf_len 6 _
  have hchk : bmp_checked_bmp_encode_rgb24_check_typed 2 1 witnessSrcRgb24 0 (aU8VecLenTyped witnessDst62) 0 = 62 := by
    unfold bmp_checked_bmp_encode_rgb24_check_typed; rw [hsrc_len, hdst_len]; decide
  have henc_eq : bmp_checked_bmp_encode_rgb24_into_typed 2 1 witnessSrcRgb24 0 witnessDst62 0 =
      bmp_checked_write_bmp24_rows_typed witnessSrcRgb24 0 2 6 2
        (bmp_checked_write_bmp24_header_typed witnessDst62 0 2 1 8 62) 54 1 (by omega) := by
    unfold bmp_checked_bmp_encode_rgb24_into_typed; simp only [hchk]; rw [dF (by omega)]; rfl
  generalize bmp_checked_bmp_encode_rgb24_into_typed 2 1 witnessSrcRgb24 0 witnessDst62 0 = enc at henc_eq |-
  have henc_len : aU8VecLenTyped enc = 62 := by rw [henc_eq, write_bmp24_rows_len, write_bmp24_header_len, hdst_len]
  have hh : bmp_checked_get_u8_typed enc 0 = 66 /\ bmp_checked_get_u8_typed enc 1 = 77 /\
      bmp_checked_get_u32le_typed enc 2 = 62 /\ bmp_checked_get_u32le_typed enc 10 = 54 /\
      bmp_checked_get_u32le_typed enc 14 = 40 /\ bmp_checked_get_u32le_typed enc 18 = 2 /\
      bmp_checked_get_u32le_typed enc 22 = 1 /\ bmp_checked_get_u16le_typed enc 26 = 1 /\
      bmp_checked_get_u16le_typed enc 28 = 24 /\ bmp_checked_get_u32le_typed enc 30 = 0 /\
      bmp_checked_get_u32le_typed enc 34 = 8 /\ bmp_checked_get_u32le_typed enc 46 = 0 := by
    rw [henc_eq]; repeat' apply And.intro
    all_goals first | rw [get_u8_write_bmp24_rows_lt _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
                    | rw [get_u16le_write_bmp24_rows_lt _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
                    | rw [get_u32le_write_bmp24_rows_lt _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    all_goals unfold bmp_checked_write_bmp24_header_typed; simp only [Int.zero_add]
    all_goals repeat (first | rw [get_u8_put_u32le_disjoint _ _ _ _ (by omega)]
                            | rw [get_u8_put_u16le_disjoint _ _ _ _ (by omega)]
                            | rw [get_u32le_put_u32le_disjoint _ _ _ _ (by omega)]
                            | rw [get_u32le_put_u16le_disjoint _ _ _ _ (by omega)]
                            | rw [get_u16le_put_u32le_disjoint _ _ _ _ (by omega)]
                            | rw [get_u16le_put_u16le_disjoint _ _ _ _ (by omega)]
                            | rw [get_u8_put_u8_ne _ _ _ _ (by omega)])
    all_goals first | rw [get_u8_put_u8_same _ _ _ (by omega) ?_ (by omega) (by omega)]
                    | rw [get_u32le_put_u32le_same _ _ _ (by omega) ?_ (by decide)]
                    | rw [get_u16le_put_u16le_same _ _ _ (by omega) ?_ (by decide)]
    all_goals simp only [put_u32le_len, put_u16le_len, put_u8_len, hdst_len]; omega
  have hge10 : 10 <= aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  have hhdr : bmp_checked_bmp_parse_header_into_typed enc 0 62 0 1024 1048576 4194304 dirtyMeta =
      bmp_checked_meta_write_typed dirtyMeta 62 2 1 24 0 0 54 8 8 62 := by
    unfold bmp_checked_bmp_parse_header_into_typed bmp_checked_parse_dib_header_typed bmp_checked_get_i32le_typed
      bmp_checked_parse_header_fields_typed bmp_checked_check_format_typed bmp_checked_check_palette_and_offset_typed
      bmp_checked_bmp_has_sig_p_typed
    simp only [Int.zero_add, dirtyMeta_len, henc_len, hh]; simp
  have hres : bmp_checked_bmp_validate_into_typed enc 0 62 0 1024 1048576 4194304 dirtyMeta =
      bmp_checked_meta_write_typed dirtyMeta 62 2 1 24 0 0 54 8 8 62 := by
    unfold bmp_checked_bmp_validate_into_typed; dsimp only
    rw [hhdr, meta_write_rc dirtyMeta hge10]
    repeat rw [meta_write_get_i64 dirtyMeta hge10 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    simp
  have hvalid := (bmp_valid_iff_rc_nonneg_universal enc dirtyMeta 0 62 0 1024 1048576 4194304 hge10).2.2.2.mpr
    (by rw [hres, meta_write_rc dirtyMeta hge10]; omega)
  refine And.intro hchk (And.intro henc_len ?_); rw [hres]
  simp (disch := omega) only [meta_write_rc dirtyMeta hge10, meta_write_ref dirtyMeta hge10, Int.reduceEq, ite_true,
    ite_false, true_and, hvalid]

private def bmp32V4Byte (i : Nat) : Int :=
  match i with
  | 0 => 66  | 1 => 77                          -- "BM"
  | 2 => 126 | 3 => 0   | 4 => 0   | 5 => 0     -- bfSize = 126
  | 10 => 122 | 11 => 0 | 12 => 0  | 13 => 0    -- bfOffBits = 122 (14 + 108)
  | 14 => 108 | 15 => 0 | 16 => 0  | 17 => 0    -- biSize = 108 (BITMAPV4HEADER)
  | 18 => 1  | 19 => 0  | 20 => 0  | 21 => 0    -- w = 1
  | 22 => 1  | 23 => 0  | 24 => 0  | 25 => 0    -- h = 1
  | 26 => 1  | 27 => 0                          -- planes = 1
  | 28 => 32 | 29 => 0                          -- bpp = 32
  | 30 => 3  | 31 => 0  | 32 => 0  | 33 => 0    -- comp = 3 (BI_BITFIELDS)
  | 34 => 4  | 35 => 0  | 36 => 0  | 37 => 0    -- biSizeImage = 4
  | 54 => 0  | 55 => 0  | 56 => 255 | 57 => 0   -- rm = 0x00FF0000
  | 58 => 0  | 59 => 255 | 60 => 0 | 61 => 0    -- gm = 0x0000FF00
  | 62 => 255 | 63 => 0 | 64 => 0  | 65 => 0    -- bm = 0x000000FF
  | _ => 0

private noncomputable def witnessBmp32V4Buf : List Int :=
  sparseBuf 126 bmp32V4Byte

/-- Witness Theorem 20: valid 32-bit V4 BMP (`biSize = 108`, `BI_BITFIELDS = 3`, disjoint
    RGB masks `0x00FF0000`/`0x0000FF00`/`0x000000FF`, `bfOffBits = 122`, `bfSize = 126`) is
    accepted under `FLAG-STRICT-RESERVED` (`flags = 2`) with `rc = 126`, exact 10-slot
    metadata `[126, 1, 1, 32, 3, 0, 122, 4, 4, 126]`, and `bmp-valid? = true`. -/
theorem witness_bmp32_v4_bitfields_accepted :
    let res := bmp_checked_bmp_validate_into_typed witnessBmp32V4Buf 0 126 2 1024 1048576 4194304 dirtyMeta
    bmp_checked_bmp_meta_rc_typed res = 126 /\
    aI64VecRefTyped res 0 = 126 /\
    aI64VecRefTyped res 1 = 1 /\
    aI64VecRefTyped res 2 = 1 /\
    aI64VecRefTyped res 3 = 32 /\
    aI64VecRefTyped res 4 = 3 /\
    aI64VecRefTyped res 5 = 0 /\
    aI64VecRefTyped res 6 = 122 /\
    aI64VecRefTyped res 7 = 4 /\
    aI64VecRefTyped res 8 = 4 /\
    aI64VecRefTyped res 9 = 126 /\
    bmp_checked_bmp_valid_p_typed witnessBmp32V4Buf 0 126 2 1024 1048576 4194304 = true := by
  dsimp only
  have hlen : aU8VecLenTyped witnessBmp32V4Buf = 126 := sparseBuf_len 126 bmp32V4Byte
  have hh : bmp_checked_get_u8_typed witnessBmp32V4Buf 0 = 66 /\ bmp_checked_get_u8_typed witnessBmp32V4Buf 1 = 77 /\
      bmp_checked_get_u32le_typed witnessBmp32V4Buf 2 = 126 /\ bmp_checked_get_u16le_typed witnessBmp32V4Buf 6 = 0 /\
      bmp_checked_get_u16le_typed witnessBmp32V4Buf 8 = 0 /\ bmp_checked_get_u32le_typed witnessBmp32V4Buf 10 = 122 /\
      bmp_checked_get_u32le_typed witnessBmp32V4Buf 14 = 108 /\ bmp_checked_get_u32le_typed witnessBmp32V4Buf 18 = 1 /\
      bmp_checked_get_u32le_typed witnessBmp32V4Buf 22 = 1 /\ bmp_checked_get_u16le_typed witnessBmp32V4Buf 26 = 1 /\
      bmp_checked_get_u16le_typed witnessBmp32V4Buf 28 = 32 /\ bmp_checked_get_u32le_typed witnessBmp32V4Buf 30 = 3 /\
      bmp_checked_get_u32le_typed witnessBmp32V4Buf 34 = 4 /\ bmp_checked_get_u32le_typed witnessBmp32V4Buf 46 = 0 /\
      bmp_checked_get_u32le_typed witnessBmp32V4Buf 54 = 16711680 /\
      bmp_checked_get_u32le_typed witnessBmp32V4Buf 58 = 65280 /\
      bmp_checked_get_u32le_typed witnessBmp32V4Buf 62 = 255 /\
      bmp_checked_get_u32le_typed witnessBmp32V4Buf 66 = 0 := by
    repeat' apply And.intro
    all_goals first | exact sparseBuf_getN 126 bmp32V4Byte _ (by decide) (by decide)
                    | exact sparseBuf_get_u16le 126 bmp32V4Byte _ (by decide) (by decide) (by decide)
                    | exact sparseBuf_get_u32le 126 bmp32V4Byte _ (by decide) (by decide) (by decide) (by decide)
                        (by decide)
  have hge10 : 10 <= aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  have hbfm : bmp_checked_bitfields_masks_valid_p_typed witnessBmp32V4Buf 0 126 108 32 = true := by
    unfold bmp_checked_bitfields_masks_valid_p_typed; simp only [Int.zero_add, hh]; decide
  have hhdr : bmp_checked_bmp_parse_header_into_typed witnessBmp32V4Buf 0 126 2 1024 1048576 4194304 dirtyMeta =
      bmp_checked_meta_write_typed dirtyMeta 126 1 1 32 3 0 122 4 4 126 := by
    unfold bmp_checked_bmp_parse_header_into_typed bmp_checked_parse_dib_header_typed bmp_checked_get_i32le_typed
      bmp_checked_parse_header_fields_typed bmp_checked_check_format_typed bmp_checked_check_palette_and_offset_typed
      bmp_checked_bmp_has_sig_p_typed
    simp only [Int.zero_add, dirtyMeta_len, hlen, hh, hbfm]; simp
  have hres : bmp_checked_bmp_validate_into_typed witnessBmp32V4Buf 0 126 2 1024 1048576 4194304 dirtyMeta =
      bmp_checked_meta_write_typed dirtyMeta 126 1 1 32 3 0 122 4 4 126 := by
    unfold bmp_checked_bmp_validate_into_typed; dsimp only; rw [hhdr, meta_write_rc dirtyMeta hge10]
    repeat rw [meta_write_get_i64 dirtyMeta hge10 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    simp
  have hvalid := (bmp_valid_iff_rc_nonneg_universal witnessBmp32V4Buf dirtyMeta 0 126 2 1024 1048576 4194304
    hge10).2.2.2.mpr (by rw [hres, meta_write_rc dirtyMeta hge10]; omega)
  rw [hres]; simp (disch := omega) only [meta_write_rc dirtyMeta hge10, meta_write_ref dirtyMeta hge10, Int.reduceEq,
    ite_true, ite_false, true_and, hvalid]

private def rle8Byte (i : Nat) : Int :=
  match i with
  | 0 => 66  | 1 => 77                          -- "BM"
  | 2 => 74  | 3 => 0   | 4 => 0   | 5 => 0     -- bfSize = 74
  | 10 => 62 | 11 => 0  | 12 => 0  | 13 => 0    -- bfOffBits = 62 (14 + 40 + 8)
  | 14 => 40 | 15 => 0  | 16 => 0  | 17 => 0    -- biSize = 40
  | 18 => 4  | 19 => 0  | 20 => 0  | 21 => 0    -- w = 4
  | 22 => 2  | 23 => 0  | 24 => 0  | 25 => 0    -- h = 2
  | 26 => 1  | 27 => 0                          -- planes = 1
  | 28 => 8  | 29 => 0                          -- bpp = 8
  | 30 => 1  | 31 => 0  | 32 => 0  | 33 => 0    -- comp = 1 (BI_RLE8)
  | 34 => 12 | 35 => 0  | 36 => 0  | 37 => 0    -- biSizeImage = 12
  | 46 => 2  | 47 => 0  | 48 => 0  | 49 => 0    -- clr_used = 2
  | 62 => 4  | 63 => 1                          -- RLE8 encoded run: 4 pixels of color 1
  | 64 => 0  | 65 => 0                          -- RLE8 EOL
  | 66 => 0  | 67 => 3                          -- RLE8 absolute mode: 3 pixels (padded to 4 B)
  | 68 => 0  | 69 => 1  | 70 => 0  | 71 => 0    -- 3 literals + 1 pad byte
  | 72 => 0  | 73 => 1                          -- RLE8 EOB
  | _ => 0

private noncomputable def witnessRle8Buf : List Int :=
  sparseBuf 74 rle8Byte

/-- Witness Theorem 21: valid 8-bit `BI_RLE8` BMP (`w = 4, h = 2`, 2-entry palette, encoded
    run + EOL + padded absolute mode + EOB, `74 B` total) is accepted with `rc = 74`, exact
    10-slot metadata `[74, 4, 2, 8, 1, 0, 62, 4, 32, 74]`, and `bmp-valid? = true`. -/
theorem witness_rle8_stream_accepted :
    let res := bmp_checked_bmp_validate_into_typed witnessRle8Buf 0 74 0 1024 1048576 4194304 dirtyMeta
    bmp_checked_rle_validate_typed witnessRle8Buf 62 74 4 2 false 2 = 0 /\
    bmp_checked_bmp_meta_rc_typed res = 74 /\
    aI64VecRefTyped res 0 = 74 /\
    aI64VecRefTyped res 1 = 4 /\
    aI64VecRefTyped res 2 = 2 /\
    aI64VecRefTyped res 3 = 8 /\
    aI64VecRefTyped res 4 = 1 /\
    aI64VecRefTyped res 5 = 0 /\
    aI64VecRefTyped res 6 = 62 /\
    aI64VecRefTyped res 7 = 4 /\
    aI64VecRefTyped res 8 = 32 /\
    aI64VecRefTyped res 9 = 74 /\
    bmp_checked_bmp_valid_p_typed witnessRle8Buf 0 74 0 1024 1048576 4194304 = true := by
  dsimp only
  have hlen : aU8VecLenTyped witnessRle8Buf = 74 := sparseBuf_len 74 rle8Byte
  have hh : bmp_checked_get_u8_typed witnessRle8Buf 0 = 66 /\ bmp_checked_get_u8_typed witnessRle8Buf 1 = 77 /\
      bmp_checked_get_u32le_typed witnessRle8Buf 2 = 74 /\ bmp_checked_get_u32le_typed witnessRle8Buf 10 = 62 /\
      bmp_checked_get_u32le_typed witnessRle8Buf 14 = 40 /\ bmp_checked_get_u32le_typed witnessRle8Buf 18 = 4 /\
      bmp_checked_get_u32le_typed witnessRle8Buf 22 = 2 /\ bmp_checked_get_u16le_typed witnessRle8Buf 26 = 1 /\
      bmp_checked_get_u16le_typed witnessRle8Buf 28 = 8 /\ bmp_checked_get_u32le_typed witnessRle8Buf 30 = 1 /\
      bmp_checked_get_u32le_typed witnessRle8Buf 34 = 12 /\ bmp_checked_get_u32le_typed witnessRle8Buf 46 = 2 /\
      bmp_checked_get_u8_typed witnessRle8Buf 62 = 4 /\ bmp_checked_get_u8_typed witnessRle8Buf 63 = 1 /\
      bmp_checked_get_u8_typed witnessRle8Buf 64 = 0 /\ bmp_checked_get_u8_typed witnessRle8Buf 65 = 0 /\
      bmp_checked_get_u8_typed witnessRle8Buf 66 = 0 /\ bmp_checked_get_u8_typed witnessRle8Buf 67 = 3 /\
      bmp_checked_get_u8_typed witnessRle8Buf 68 = 0 /\ bmp_checked_get_u8_typed witnessRle8Buf 69 = 1 /\
      bmp_checked_get_u8_typed witnessRle8Buf 70 = 0 /\ bmp_checked_get_u8_typed witnessRle8Buf 72 = 0 /\
      bmp_checked_get_u8_typed witnessRle8Buf 73 = 1 := by
    repeat' apply And.intro
    all_goals first | exact sparseBuf_getN 74 rle8Byte _ (by decide) (by decide)
                    | exact sparseBuf_get_u16le 74 rle8Byte _ (by decide) (by decide) (by decide)
                    | exact sparseBuf_get_u32le 74 rle8Byte _ (by decide) (by decide) (by decide) (by decide)
                        (by decide)
  have habs8 : bmp_checked_rle_abs_pal_ok_p_typed witnessRle8Buf 68 0 false 2 3 (by omega) = true := by
    repeat (rw [bmp_checked_rle_abs_pal_ok_p_typed]; simp only [hh, Int.reduceAdd, Int.reduceSub, Int.reduceLE,
      Int.reduceLT, Bool.false_eq_true, dite_true, dite_false])
  have hrle : bmp_checked_rle_validate_typed witnessRle8Buf 62 74 4 2 false 2 = 0 := by
    unfold bmp_checked_rle_validate_typed; rw [dF (by decide)]; simp only [Int.reduceAdd, Int.reduceSub]
    rw [(bmp_rle_run_and_eol_oob_universal witnessRle8Buf 62 74 4 2 2 0 0 13 false (by omega) (by omega)
      (by omega)).2.1 (by simp only [hh]; decide) (by omega) (by simp only [hh]; decide)
      (by simp only [hh, Int.reduceAdd]; decide) (by simp)]
    simp only [hh, Int.reduceAdd, Int.reduceSub]
    rw [(bmp_rle_run_and_eol_oob_universal witnessRle8Buf 64 74 4 2 2 4 0 12 false (by omega) (by omega)
      (by omega)).2.2.2 (by simp only [hh]) (by simp only [hh, Int.reduceAdd]) (by omega)]
    simp only [Int.reduceAdd, Int.reduceSub]
    rw [(bmp_rle_absolute_mode_oob_universal witnessRle8Buf 66 74 4 2 2 0 1 11 false (by omega) (by omega) (by omega)
      (by simp only [hh]) (by simp only [hh, Int.reduceAdd]; decide)).2.1 (by simp only [hh, Int.reduceAdd]; decide)
      (by omega) (by simp only [hh, Int.reduceAdd]; decide) (by simp only [hh, Int.reduceAdd]; exact habs8)]
    simp only [hh, Int.reduceAdd, Int.reduceSub, Int.reduceFMod, Bool.false_eq_true, ite_false]
    exact (bmp_rle_eob_and_truncation_universal witnessRle8Buf 62 72 74 4 2 2 3 1 10 false (by omega)).2.2
      (by omega) (by omega) (by simp only [hh]) (by simp only [hh, Int.reduceAdd])
  have hge10 : 10 <= aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  have hhdr : bmp_checked_bmp_parse_header_into_typed witnessRle8Buf 0 74 0 1024 1048576 4194304 dirtyMeta =
      bmp_checked_meta_write_typed dirtyMeta 74 4 2 8 1 0 62 4 32 74 := by
    unfold bmp_checked_bmp_parse_header_into_typed bmp_checked_parse_dib_header_typed bmp_checked_get_i32le_typed
      bmp_checked_parse_header_fields_typed bmp_checked_check_format_typed bmp_checked_check_palette_and_offset_typed
      bmp_checked_bmp_has_sig_p_typed
    simp only [Int.zero_add, dirtyMeta_len, hlen, hh]; simp
  have hres : bmp_checked_bmp_validate_into_typed witnessRle8Buf 0 74 0 1024 1048576 4194304 dirtyMeta =
      bmp_checked_meta_write_typed dirtyMeta 74 4 2 8 1 0 62 4 32 74 := by
    unfold bmp_checked_bmp_validate_into_typed; dsimp only; rw [hhdr, meta_write_rc dirtyMeta hge10]
    repeat rw [meta_write_get_i64 dirtyMeta hge10 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    simp only [Int.reduceEq, ite_true, ite_false, decide_false, decide_true, Int.zero_add, hh, Int.reduceAdd]
    simp only [show (12 : Int) > 0 by omega, show (2 : Int) > 0 by omega, dite_true]; rw [hrle]; simp
  have hvalid := (bmp_valid_iff_rc_nonneg_universal witnessRle8Buf dirtyMeta 0 74 0 1024 1048576 4194304
    hge10).2.2.2.mpr (by rw [hres, meta_write_rc dirtyMeta hge10]; omega)
  refine And.intro hrle ?_; rw [hres]; simp (disch := omega) only [meta_write_rc dirtyMeta hge10,
    meta_write_ref dirtyMeta hge10, Int.reduceEq, ite_true, ite_false, true_and, hvalid]

private def rle4Byte (i : Nat) : Int :=
  match i with
  | 0 => 66  | 1 => 77                          -- "BM"
  | 2 => 72  | 3 => 0   | 4 => 0   | 5 => 0     -- bfSize = 72
  | 10 => 62 | 11 => 0  | 12 => 0  | 13 => 0    -- bfOffBits = 62 (14 + 40 + 8)
  | 14 => 40 | 15 => 0  | 16 => 0  | 17 => 0    -- biSize = 40
  | 18 => 4  | 19 => 0  | 20 => 0  | 21 => 0    -- w = 4
  | 22 => 2  | 23 => 0  | 24 => 0  | 25 => 0    -- h = 2
  | 26 => 1  | 27 => 0                          -- planes = 1
  | 28 => 4  | 29 => 0                          -- bpp = 4
  | 30 => 2  | 31 => 0  | 32 => 0  | 33 => 0    -- comp = 2 (BI_RLE4)
  | 34 => 10 | 35 => 0  | 36 => 0  | 37 => 0    -- biSizeImage = 10
  | 46 => 2  | 47 => 0  | 48 => 0  | 49 => 0    -- clr_used = 2
  | 62 => 4  | 63 => 16                         -- RLE4 encoded run: 4 pixels (nibbles 1, 0)
  | 64 => 0  | 65 => 0                          -- RLE4 EOL
  | 66 => 0  | 67 => 3                          -- RLE4 absolute mode: 3 pixels (raw = 2, padded = 2 B)
  | 68 => 16 | 69 => 0                          -- 2 bytes carrying 3 nibble literals
  | 70 => 0  | 71 => 1                          -- RLE4 EOB
  | _ => 0

private noncomputable def witnessRle4Buf : List Int :=
  sparseBuf 72 rle4Byte

/-- Witness Theorem 22: valid 4-bit `BI_RLE4` BMP (`w = 4, h = 2`, 2-entry palette, encoded
    run + EOL + nibble-packed absolute mode + EOB, `72 B` total) is accepted with `rc = 72`,
    exact 10-slot metadata `[72, 4, 2, 4, 2, 0, 62, 4, 32, 72]`, and `bmp-valid? = true`. -/
theorem witness_rle4_stream_accepted :
    let res := bmp_checked_bmp_validate_into_typed witnessRle4Buf 0 72 0 1024 1048576 4194304 dirtyMeta
    bmp_checked_rle_validate_typed witnessRle4Buf 62 72 4 2 true 2 = 0 /\
    bmp_checked_bmp_meta_rc_typed res = 72 /\
    aI64VecRefTyped res 0 = 72 /\
    aI64VecRefTyped res 1 = 4 /\
    aI64VecRefTyped res 2 = 2 /\
    aI64VecRefTyped res 3 = 4 /\
    aI64VecRefTyped res 4 = 2 /\
    aI64VecRefTyped res 5 = 0 /\
    aI64VecRefTyped res 6 = 62 /\
    aI64VecRefTyped res 7 = 4 /\
    aI64VecRefTyped res 8 = 32 /\
    aI64VecRefTyped res 9 = 72 /\
    bmp_checked_bmp_valid_p_typed witnessRle4Buf 0 72 0 1024 1048576 4194304 = true := by
  dsimp only
  have hlen : aU8VecLenTyped witnessRle4Buf = 72 := sparseBuf_len 72 rle4Byte
  have hh : bmp_checked_get_u8_typed witnessRle4Buf 0 = 66 /\ bmp_checked_get_u8_typed witnessRle4Buf 1 = 77 /\
      bmp_checked_get_u32le_typed witnessRle4Buf 2 = 72 /\ bmp_checked_get_u32le_typed witnessRle4Buf 10 = 62 /\
      bmp_checked_get_u32le_typed witnessRle4Buf 14 = 40 /\ bmp_checked_get_u32le_typed witnessRle4Buf 18 = 4 /\
      bmp_checked_get_u32le_typed witnessRle4Buf 22 = 2 /\ bmp_checked_get_u16le_typed witnessRle4Buf 26 = 1 /\
      bmp_checked_get_u16le_typed witnessRle4Buf 28 = 4 /\ bmp_checked_get_u32le_typed witnessRle4Buf 30 = 2 /\
      bmp_checked_get_u32le_typed witnessRle4Buf 34 = 10 /\ bmp_checked_get_u32le_typed witnessRle4Buf 46 = 2 /\
      bmp_checked_get_u8_typed witnessRle4Buf 62 = 4 /\ bmp_checked_get_u8_typed witnessRle4Buf 63 = 16 /\
      bmp_checked_get_u8_typed witnessRle4Buf 64 = 0 /\ bmp_checked_get_u8_typed witnessRle4Buf 65 = 0 /\
      bmp_checked_get_u8_typed witnessRle4Buf 66 = 0 /\ bmp_checked_get_u8_typed witnessRle4Buf 67 = 3 /\
      bmp_checked_get_u8_typed witnessRle4Buf 68 = 16 /\ bmp_checked_get_u8_typed witnessRle4Buf 69 = 0 /\
      bmp_checked_get_u8_typed witnessRle4Buf 70 = 0 /\ bmp_checked_get_u8_typed witnessRle4Buf 71 = 1 := by
    repeat' apply And.intro
    all_goals first | exact sparseBuf_getN 72 rle4Byte _ (by decide) (by decide)
                    | exact sparseBuf_get_u16le 72 rle4Byte _ (by decide) (by decide) (by decide)
                    | exact sparseBuf_get_u32le 72 rle4Byte _ (by decide) (by decide) (by decide) (by decide)
                        (by decide)
  have habs4 : bmp_checked_rle_abs_pal_ok_p_typed witnessRle4Buf 68 0 true 2 3 (by omega) = true := by
    repeat (rw [bmp_checked_rle_abs_pal_ok_p_typed]; simp only [hh, Int.reduceAdd, Int.reduceSub, Int.reduceLE,
      Int.reduceLT, Int.reduceFDiv, Int.reduceFMod, Int.reduceEq, eq_self, dite_true, dite_false])
  have hrle : bmp_checked_rle_validate_typed witnessRle4Buf 62 72 4 2 true 2 = 0 := by
    unfold bmp_checked_rle_validate_typed; rw [dF (by decide)]; simp only [Int.reduceAdd, Int.reduceSub]
    rw [(bmp_rle_run_and_eol_oob_universal witnessRle4Buf 62 72 4 2 2 0 0 11 true (by omega) (by omega)
      (by omega)).2.1 (by simp only [hh]; decide) (by omega) (by simp only [hh]; decide)
      (by simp only [hh, Int.reduceAdd]; decide) (by simp only [hh, Int.reduceAdd]; decide)]
    simp only [hh, Int.reduceAdd, Int.reduceSub]
    rw [(bmp_rle_run_and_eol_oob_universal witnessRle4Buf 64 72 4 2 2 4 0 10 true (by omega) (by omega)
      (by omega)).2.2.2 (by simp only [hh]) (by simp only [hh, Int.reduceAdd]) (by omega)]
    simp only [Int.reduceAdd, Int.reduceSub]
    rw [(bmp_rle_absolute_mode_oob_universal witnessRle4Buf 66 72 4 2 2 0 1 9 true (by omega) (by omega) (by omega)
      (by simp only [hh]) (by simp only [hh, Int.reduceAdd]; decide)).2.1 (by simp only [hh, Int.reduceAdd]; decide)
      (by omega) (by simp only [hh, Int.reduceAdd]; decide) (by simp only [hh, Int.reduceAdd]; exact habs4)]
    simp only [hh, Int.reduceAdd, Int.reduceSub, Int.reduceFMod, Int.reduceFDiv, ite_true]
    exact (bmp_rle_eob_and_truncation_universal witnessRle4Buf 62 70 72 4 2 2 3 1 8 true (by omega)).2.2
      (by omega) (by omega) (by simp only [hh]) (by simp only [hh, Int.reduceAdd])
  have hge10 : 10 <= aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  have hhdr : bmp_checked_bmp_parse_header_into_typed witnessRle4Buf 0 72 0 1024 1048576 4194304 dirtyMeta =
      bmp_checked_meta_write_typed dirtyMeta 72 4 2 4 2 0 62 4 32 72 := by
    unfold bmp_checked_bmp_parse_header_into_typed bmp_checked_parse_dib_header_typed bmp_checked_get_i32le_typed
      bmp_checked_parse_header_fields_typed bmp_checked_check_format_typed bmp_checked_check_palette_and_offset_typed
      bmp_checked_bmp_has_sig_p_typed
    simp only [Int.zero_add, dirtyMeta_len, hlen, hh]; simp
  have hres : bmp_checked_bmp_validate_into_typed witnessRle4Buf 0 72 0 1024 1048576 4194304 dirtyMeta =
      bmp_checked_meta_write_typed dirtyMeta 72 4 2 4 2 0 62 4 32 72 := by
    unfold bmp_checked_bmp_validate_into_typed; dsimp only; rw [hhdr, meta_write_rc dirtyMeta hge10]
    repeat rw [meta_write_get_i64 dirtyMeta hge10 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    simp only [Int.reduceEq, ite_true, ite_false, decide_false, decide_true, Int.zero_add, hh, Int.reduceAdd]
    simp only [show (10 : Int) > 0 by omega, show (2 : Int) > 0 by omega, dite_true]; rw [hrle]; simp
  have hvalid := (bmp_valid_iff_rc_nonneg_universal witnessRle4Buf dirtyMeta 0 72 0 1024 1048576 4194304
    hge10).2.2.2.mpr (by rw [hres, meta_write_rc dirtyMeta hge10]; omega)
  refine And.intro hrle ?_; rw [hres]; simp (disch := omega) only [meta_write_rc dirtyMeta hge10,
    meta_write_ref dirtyMeta hge10, Int.reduceEq, ite_true, ite_false, true_and, hvalid]

end BmpCheckedProof

#print axioms BmpCheckedProof.bmp_flags_and_bounds_exact_universal
#print axioms BmpCheckedProof.bmp_meta_undersized_and_reuse_hygiene_universal
#print axioms BmpCheckedProof.bmp_header_bad_args_magic_and_bfsize_universal
#print axioms BmpCheckedProof.bmp_strict_reserved_and_dib_size_universal
#print axioms BmpCheckedProof.bmp_dimensions_and_int_min_cve_guard_universal
#print axioms BmpCheckedProof.bmp_format_planes_bpp_comp_bitfields_universal
#print axioms BmpCheckedProof.bmp_palette_and_bfoffbits_bounds_universal
#print axioms BmpCheckedProof.bmp_row_stride_and_decoded_bytes_overflow_safe_universal
#print axioms BmpCheckedProof.bmp_bomb_caps_and_bisizeimage_desync_universal
#print axioms BmpCheckedProof.bmp_validate_uncompressed_truncation_and_trailing_universal
#print axioms BmpCheckedProof.bmp_rle_eob_and_truncation_universal
#print axioms BmpCheckedProof.bmp_rle_run_and_eol_oob_universal
#print axioms BmpCheckedProof.bmp_rle_delta_escape_oob_universal
#print axioms BmpCheckedProof.bmp_rle_absolute_mode_oob_universal
#print axioms BmpCheckedProof.bmp_validate_into_error_hygiene_universal
#print axioms BmpCheckedProof.bmp_valid_iff_rc_nonneg_universal
#print axioms BmpCheckedProof.bmp_encode_rgb24_size_and_check_universal
#print axioms BmpCheckedProof.bmp_encode_rgb24_error_leaves_dst_untouched_universal
#print axioms BmpCheckedProof.witness_encode_rgb24_roundtrip
#print axioms BmpCheckedProof.witness_bmp32_v4_bitfields_accepted
#print axioms BmpCheckedProof.witness_rle8_stream_accepted
#print axioms BmpCheckedProof.witness_rle4_stream_accepted
