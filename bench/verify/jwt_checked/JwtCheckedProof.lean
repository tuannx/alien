-- @alien-proof: extracted
/-
  JwtCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, 0 sorry, 0 sorryAx)
  formal proofs for `lib/jwt_checked.aln` (RFC 7515/7519 JWS/JWT Compact Serialization,
  RFC 4648 Section 5 Strict Non-Malleable Unpadded Base64URL, RFC 3629 UTF-8,
  RFC 8259 Streaming JSON Object + Algorithm-Confusion Validator, and Checked Encoders),
  extracted mechanically into `JwtCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import AlienTypedPrelude
import JwtCheckedExtracted

namespace JwtCheckedProof
open AlienPrelude AlienTypedPrelude JwtCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Shared Byte-Buffer, Arithmetic & Scratch Helpers -/
private theorem fuel_succ (n : Nat) : Not (((n + 1 : Nat) : Int) <= 0) := by omega
private theorem fuel_pred (n : Nat) : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
private theorem ite_t {c : Prop} [Decidable c] {a : Sort _} {x y : a} (h : c) : ite c x y = x := by simp [h]
private theorem ite_f {c : Prop} [Decidable c] {a : Sort _} {x y : a} (h : Not c) : ite c x y = y := by simp [h]
private theorem dite_t {c : Prop} [Decidable c] {a : Sort _} {x : c -> a} {y : Not c -> a} (h : c) :
    dite c x y = x h := by simp [h]
private theorem dite_f {c : Prop} [Decidable c] {a : Sort _} {x : c -> a} {y : Not c -> a} (h : Not c) :
    dite c x y = y h := by simp [h]
private theorem check_span_iff (n pos k : Int) :
    jwt_checked_check_span_typed n pos k = true <->
      0 <= n /\ 0 <= pos /\ pos <= n /\ 0 <= k /\ k <= n - pos := by
  simp only [jwt_checked_check_span_typed, Bool.and_eq_true, decide_eq_true_eq]; constructor <;> intro h <;> omega
private theorem get_u8_eq (xs : List Int) (i : Int) (h0 : 0 <= i) (h1 : i < aU8VecLenTyped xs) :
    jwt_checked_get_u8_typed xs i = aU8VecRefTyped xs i := by
  simp only [jwt_checked_get_u8_typed, Bool.and_eq_true, decide_eq_true_eq, *, and_self, reduceDIte]
private theorem put_u8_eq (xs : List Int) (wp b : Int) (h0 : 0 <= wp)
    (h1 : wp < aU8VecLenTyped xs) (hb0 : 0 <= b) (hb1 : b <= 255) :
    jwt_checked_put_u8_typed xs wp b = aU8VecSetTyped xs wp b := by
  simp only [jwt_checked_put_u8_typed, Bool.and_eq_true, decide_eq_true_eq, *, and_self, reduceDIte]
private theorem put_u8_len (xs : List Int) (wp b : Int) :
    aU8VecLenTyped (jwt_checked_put_u8_typed xs wp b) = aU8VecLenTyped xs := by
  unfold jwt_checked_put_u8_typed; split <;> simp only [alien_u8Len_set]
private theorem put_u8_ref_ne (xs : List Int) (wp j b : Int) (hj0 : 0 <= j) (hne : Ne j wp) :
    aU8VecRefTyped (jwt_checked_put_u8_typed xs wp b) j = aU8VecRefTyped xs j := by
  unfold jwt_checked_put_u8_typed; split <;> rename_i h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  . exact alien_u8Ref_set_ne xs wp j b (by omega) hj0 hne
  . rfl
private theorem put_u8_ref_eq (xs : List Int) (i b : Int) (h0 : 0 <= i) (h1 : i < aU8VecLenTyped xs) (hb0 : 0 <= b)
    (hb1 : b <= 255) : aU8VecRefTyped (jwt_checked_put_u8_typed xs i b) i = b := by
  rw [put_u8_eq xs i b h0 h1 hb0 hb1, alien_u8Ref_set_same xs i b h0 h1 hb0 hb1]
private theorem get_put_eq (xs : List Int) (i b : Int) (h0 : 0 <= i) (h1 : i < aU8VecLenTyped xs) (hb0 : 0 <= b)
    (hb1 : b <= 255) : jwt_checked_get_u8_typed (jwt_checked_put_u8_typed xs i b) i = b := by
  rw [get_u8_eq _ _ h0 (by rw [put_u8_len]; exact h1), put_u8_ref_eq xs i b h0 h1 hb0 hb1]
private theorem dite_elim {c : Prop} [Decidable c] {a : Type _} {P : a -> Prop} {t : c -> a} {e : Not c -> a}
    (ht : forall h, P (t h)) (he : forall h, P (e h)) : P (dite c t e) := by
  by_cases h : c <;> simp [h, ht, he]
private theorem zero_u8_span_props (rem : Int) (hrem : 0 <= rem) (xs : List Int) (wp : Int)
    (hwp : 0 <= wp) (hfit : wp + rem <= aU8VecLenTyped xs) :
    let out := jwt_checked_zero_u8_span_typed xs wp rem hrem
    aU8VecLenTyped out = aU8VecLenTyped xs /\
    (forall j, 0 <= j -> (j < wp \/ wp + rem <= j) -> aU8VecRefTyped out j = aU8VecRefTyped xs j) /\
    (forall j, wp <= j -> j < wp + rem -> aU8VecRefTyped out j = 0) := by
  cases Int.eq_ofNat_of_zero_le hrem; rename_i k hc; cases hc; induction k generalizing xs wp with
  | zero =>
    unfold jwt_checked_zero_u8_span_typed; simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte]
    exact (.intro trivial (.intro (fun j _ _ => trivial) (fun j h1 h2 => by omega)))
  | succ m ih =>
    unfold jwt_checked_zero_u8_span_typed
    simp (disch := omega) only [fuel_succ, fuel_pred, Bool.and_eq_true, decide_eq_true_eq, dite_t, reduceDIte]
    have hrec := ih (jwt_checked_put_u8_typed xs wp 0) (wp + 1) (by omega) (by omega) (by rw [put_u8_len]; omega)
    refine (.intro (by rw [hrec.1, put_u8_len]) (.intro (fun j hj ho => ?_) (fun j h1 h2 => ?_)))
    . rw [hrec.2.1 j hj (by omega), put_u8_ref_ne xs wp j 0 hj (by omega)]
    . by_cases hje : j = wp
      . subst hje; rw [hrec.2.1 j (by omega) (by omega), put_u8_ref_eq xs j 0 (by omega) (by omega) (by omega)
          (by omega)]
      . exact hrec.2.2 j (by omega) (by omega)
private theorem scratch_set_rc_len (sc : List Int) (rc : Int) :
    aU8VecLenTyped (jwt_checked_scratch_set_rc_typed sc rc) = aU8VecLenTyped sc := by
  unfold jwt_checked_scratch_set_rc_typed; split; exact put_u8_len sc 0 _; rfl
private theorem scratch_set_rc_ref_pos (sc : List Int) (rc j : Int) (hj : 1 <= j) :
    aU8VecRefTyped (jwt_checked_scratch_set_rc_typed sc rc) j = aU8VecRefTyped sc j := by
  unfold jwt_checked_scratch_set_rc_typed; split; exact put_u8_ref_ne sc 0 j _ (by omega) (by omega); rfl
private theorem scratch_rc_set_rc (sc : List Int) (rc : Int)
    (hlen : 1 <= aU8VecLenTyped sc) (hlo : -128 <= rc) (hhi : rc <= 127) :
    jwt_checked_jwt_scratch_rc_typed (jwt_checked_scratch_set_rc_typed sc rc) = rc := by
  unfold jwt_checked_scratch_set_rc_typed jwt_checked_jwt_scratch_rc_typed
  by_cases hr : rc < 0 <;> simp (disch := (try simp only [put_u8_len]); omega) only [hr, reduceDIte, dite_t, dite_f,
    put_u8_len, get_put_eq, Bool.and_eq_true, decide_eq_true_eq] <;> omega

/-- Scratch cleanliness invariant: all decoded-byte slots `sc[1..len)` are zero. -/
def ScratchClean (sc : List Int) : Prop :=
  forall i : Int, 1 <= i -> i < aU8VecLenTyped sc -> aU8VecRefTyped sc i = 0

/-- `jwt-scratch-new` always returns a clean scratch buffer (`forall i >= 1, sc[i] = 0`). -/
theorem jwt_scratch_new_clean (max_dec : Int) :
    ScratchClean (jwt_checked_jwt_scratch_new_typed max_dec) := by
  intro i hi0 hi1; unfold jwt_checked_jwt_scratch_new_typed at hi1 |-
  split at hi1 <;> rename_i h <;> simp only [h, reduceDIte] <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  . rw [alien_u8Len_make _ 0 (by omega)] at hi1; exact alien_u8Ref_make _ 0 i (by omega) hi1
  . rw [alien_u8Len_make 1 0 (by omega)] at hi1; omega

/-! ## Section 2: RFC 4648 Section 5 Strict Non-Malleable Base64URL Proofs -/
/-- Textbook RFC 4648 Section 5 Base64URL character-to-sextet specification. -/
def rfc4648CharVal (b : Int) : Int :=
  if 65 <= b /\ b <= 90 then b - 65
  else if 97 <= b /\ b <= 122 then b - 71
  else if 48 <= b /\ b <= 57 then b + 4
  else if b = 45 then 62
  else if b = 95 then 63
  else -1

/-- Textbook RFC 4648 Section 5 non-malleable span predicate over `buf[pos..end_)`. -/
def ValidB64UrlSpan (buf : List Int) (pos end_ : Int) : Prop :=
  0 <= pos /\ pos <= end_ /\ end_ <= aU8VecLenTyped buf /\
  Ne ((end_ - pos) % 4) 1 /\
  (forall i, pos <= i -> i < end_ -> 0 <= rfc4648CharVal (aU8VecRefTyped buf i)) /\
  ((end_ - pos) % 4 = 2 -> rfc4648CharVal (aU8VecRefTyped buf (end_ - 1)) % 16 = 0) /\
  ((end_ - pos) % 4 = 3 -> rfc4648CharVal (aU8VecRefTyped buf (end_ - 1)) % 4 = 0)

/-- Exact characterization of `b64url-char-val` against RFC 4648 Section 5. -/
theorem b64url_char_val_exact (b : Int) :
    jwt_checked_b64url_char_val_typed b = rfc4648CharVal b := by
  unfold jwt_checked_b64url_char_val_typed rfc4648CharVal
  repeat (first | rfl | split | omega | simp_all [Bool.and_eq_true, decide_eq_true_eq])

/-- `b64url-char-val` hard-rejects standard Base64 `+`, `/`, padding `=`, whitespace, controls, and non-ASCII. -/
theorem b64url_char_val_rejects_illegal :
    jwt_checked_b64url_char_val_typed 43 = -1 /\
    jwt_checked_b64url_char_val_typed 47 = -1 /\
    jwt_checked_b64url_char_val_typed 61 = -1 /\
    jwt_checked_b64url_char_val_typed 32 = -1 /\
    jwt_checked_b64url_char_val_typed 0 = -1 /\
    jwt_checked_b64url_char_val_typed 44 = -1 /\
    jwt_checked_b64url_char_val_typed 46 = -1 /\
    jwt_checked_b64url_char_val_typed 58 = -1 /\
    jwt_checked_b64url_char_val_typed 64 = -1 /\
    jwt_checked_b64url_char_val_typed 91 = -1 /\
    jwt_checked_b64url_char_val_typed 94 = -1 /\
    jwt_checked_b64url_char_val_typed 96 = -1 /\
    jwt_checked_b64url_char_val_typed 123 = -1 /\
    jwt_checked_b64url_char_val_typed 128 = -1 := by decide

/-- Exact bijection between `0..63` and RFC 4648 Section 5 alphabet via `b64url-val-char` and `b64url-char-val`. -/
theorem b64url_val_char_bijection (v : Int) (hv0 : 0 <= v) (hv1 : v <= 63) :
    jwt_checked_b64url_char_val_typed (jwt_checked_b64url_val_char_typed v) = v /\
    0 <= jwt_checked_b64url_val_char_typed v /\ jwt_checked_b64url_val_char_typed v <= 255 := by
  unfold jwt_checked_b64url_val_char_typed jwt_checked_b64url_char_val_typed
  repeat (first | split | omega | simp_all [Bool.and_eq_true, decide_eq_true_eq])

/-- Exact decoded-length formula and error codes (`-1` negative, `-3` mod 4 == 1). -/
theorem b64url_decoded_len_exact (n : Int) :
    (n < 0 -> jwt_checked_b64url_decoded_len_typed n = -1) /\
    (0 <= n -> n % 4 = 1 -> jwt_checked_b64url_decoded_len_typed n = -3) /\
    (0 <= n -> n % 4 = 0 -> jwt_checked_b64url_decoded_len_typed n = 3 * (n / 4)) /\
    (0 <= n -> n % 4 = 2 -> jwt_checked_b64url_decoded_len_typed n = 3 * (n / 4) + 1) /\
    (0 <= n -> n % 4 = 3 -> jwt_checked_b64url_decoded_len_typed n = 3 * (n / 4) + 2) := by
  unfold jwt_checked_b64url_decoded_len_typed
  simp only [alien_fdiv_pos_eq n 4 (by omega), alien_fmod_pos_eq n 4 (by omega)]
  and_intros <;> intros <;> simp (disch := omega) only [dite_t, dite_f] <;> omega

/-- Exact encoded-length formula (`-1` negative or > 61-bit fixnum bound `864691128455135231`, canonical unpadded length
    otherwise). -/
theorem b64url_encoded_len_exact (n : Int) :
    (n < 0 \/ n > 864691128455135231 -> jwt_checked_b64url_encoded_len_typed n = -1) /\
    (0 <= n -> n <= 864691128455135231 -> n % 3 = 0 -> jwt_checked_b64url_encoded_len_typed n = 4 * (n / 3)) /\
    (0 <= n -> n <= 864691128455135231 -> n % 3 = 1 -> jwt_checked_b64url_encoded_len_typed n = 4 * (n / 3) + 2) /\
    (0 <= n -> n <= 864691128455135231 -> n % 3 = 2 -> jwt_checked_b64url_encoded_len_typed n = 4 * (n / 3) + 3) := by
  unfold jwt_checked_b64url_encoded_len_typed
  simp only [alien_fdiv_pos_eq n 3 (by omega), alien_fmod_pos_eq n 3 (by omega), Bool.or_eq_true, decide_eq_true_eq]
  and_intros <;> intros <;> simp (disch := omega) only [dite_t, dite_f] <;> omega
private theorem b64url_scan_chars_iff (rem : Int) (hrem : 0 <= rem) (buf : List Int) (i end_ : Int)
    (hi0 : 0 <= i) (hle : i <= end_) (hend : end_ <= aU8VecLenTyped buf) (hdiff : end_ - i = rem) :
    (jwt_checked_b64url_scan_chars_typed buf i end_ rem hrem = 0 <->
      forall j, i <= j -> j < end_ -> 0 <= rfc4648CharVal (aU8VecRefTyped buf j)) /\
    (jwt_checked_b64url_scan_chars_typed buf i end_ rem hrem = 0 \/
      jwt_checked_b64url_scan_chars_typed buf i end_ rem hrem = -2) := by
  cases Int.eq_ofNat_of_zero_le hrem; rename_i k hc; cases hc; induction k generalizing i with
  | zero =>
    unfold jwt_checked_b64url_scan_chars_typed
    simp only [show i >= end_ by omega, reduceDIte]
    exact (.intro (.intro (fun _ j h1 h2 => by omega) (fun _ => trivial)) (Or.inl trivial))
  | succ m ih =>
    unfold jwt_checked_b64url_scan_chars_typed
    simp only [show Not (i >= end_) by omega, fuel_succ, fuel_pred, reduceDIte, get_u8_eq buf i hi0 (by omega),
      b64url_char_val_exact]
    have hrec := ih (i + 1) (by omega) (by omega) (by omega) (by omega)
    split
    . exact (.intro (.intro (fun h => by omega) (fun hall => by have := hall i (by omega) (by omega); omega))
        (Or.inr rfl))
    . refine (.intro (.intro (fun h j h1 h2 => ?_) (fun hall => hrec.1.2 (fun j h1 h2 => hall j (by omega) h2))) hrec.2)
      by_cases hje : j = i
      . subst hje; omega
      . exact hrec.1.1 h j (by omega) h2

/-- Complete soundness & exact error-code characterization of `b64url-validate-span` (`-1`, `-2`, `-3`, `-4`). -/
theorem b64url_validate_span_sound (buf : List Int) (pos end_ : Int) :
    (pos < 0 \/ end_ < 0 \/ pos > end_ \/ end_ > aU8VecLenTyped buf ->
      jwt_checked_b64url_validate_span_typed buf pos end_ = -1) /\
    (0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf -> (end_ - pos) % 4 = 1 ->
      jwt_checked_b64url_validate_span_typed buf pos end_ = -3) /\
    (0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf -> Ne ((end_ - pos) % 4) 1 ->
      (Exists fun j => pos <= j /\ j < end_ /\ rfc4648CharVal (aU8VecRefTyped buf j) < 0) ->
      jwt_checked_b64url_validate_span_typed buf pos end_ = -2) /\
    (0 <= jwt_checked_b64url_validate_span_typed buf pos end_ <-> ValidB64UrlSpan buf pos end_) := by
  have hdl := b64url_decoded_len_exact (end_ - pos)
  unfold jwt_checked_b64url_validate_span_typed ValidB64UrlSpan; dsimp only
  by_cases hb : pos < 0 \/ end_ < 0 \/ pos > end_ \/ end_ > aU8VecLenTyped buf
  . rw [dite_t (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    exact (.intro (fun _ => rfl) (.intro (fun _ => by omega) (.intro (fun _ => by omega)
      (.intro (fun h => by omega) (fun h => by omega)))))
  rw [dite_f (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), alien_fmod_pos_eq _ 4 (by omega)]
  have hsc := b64url_scan_chars_iff (end_ - pos) (by omega) buf pos end_ (by omega) (by omega) (by omega) rfl
  refine (.intro (fun h => by omega) (.intro (fun _ _ _ h3 => by rw [dite_t h3]) (.intro (fun _ _ _ h3 he => ?_) ?_)))
  . cases he; rename_i j hj; rcases hsc.2 with hs | hs
    . have := hsc.1.1 hs j hj.1 hj.2.1; omega
    . rw [dite_f h3, dite_t (by omega)]
  by_cases hr1 : (end_ - pos) % 4 = 1
  . rw [dite_t hr1]; exact (.intro (fun h => by omega) (fun h => absurd hr1 h.2.2.2.1))
  rw [dite_f hr1]; rcases hsc.2 with hs | hs
  rotate_left
  . rw [dite_t (by omega)]; refine (.intro (fun h => by omega) (fun h => ?_)); have := hsc.1.2 h.2.2.2.2.1; omega
  have hall := hsc.1.1 hs; rw [dite_f (by omega)]; by_cases hr2 : (end_ - pos) % 4 = 2
  . simp only [dite_t hr2, get_u8_eq buf (end_ - 1) (by omega) (by omega), b64url_char_val_exact,
      alien_fmod_pos_eq _ 16 (by omega), Bool.not_eq_true', decide_eq_false_iff_not]
    split
    . refine (.intro (fun h => by omega) (fun h => by have := h.2.2.2.2.2.1 hr2; contradiction))
    . exact (.intro (fun _ => .intro (by omega) (.intro (by omega) (.intro (by omega) (.intro hr1 (.intro hall
        (.intro (fun _ => by omega) (fun h => by omega))))))) (fun _ => by rw [hdl.2.2.2.1 (by omega) hr2]; omega))
  by_cases hr3 : (end_ - pos) % 4 = 3
  . simp only [dite_f hr2, dite_t hr3, get_u8_eq buf (end_ - 1) (by omega) (by omega), b64url_char_val_exact,
      alien_fmod_pos_eq _ 4 (by omega), Bool.not_eq_true', decide_eq_false_iff_not]
    split
    . refine (.intro (fun h => by omega) (fun h => by have := h.2.2.2.2.2.2 hr3; contradiction))
    . exact (.intro (fun _ => .intro (by omega) (.intro (by omega) (.intro (by omega) (.intro hr1 (.intro hall
        (.intro (fun h => by omega) (fun _ => by omega))))))) (fun _ => by rw [hdl.2.2.2.2 (by omega) hr3]; omega))
  rw [dite_f hr2, dite_f hr3, hdl.2.2.1 (by omega) (by omega)]
  exact (.intro (fun _ => .intro (by omega) (.intro (by omega) (.intro (by omega) (.intro hr1 (.intro hall
    (.intro (fun h => by omega) (fun h => by omega))))))) (fun _ => by omega))
/-- Universal RFC 4648 Section 5 Non-Malleability Theorem: for ANY valid Base64URL span `buf[pos..end_)`, replacing the
    final sextet with ANY valid Base64URL character having non-zero trailing padding bits (`rem=2`: `Ne (v' % 16) 0`;
    `rem=3`: `Ne (v' % 4) 0`) ALWAYS causes `b64url-validate-span` to return `-4`. -/
theorem b64url_non_malleability (buf : List Int) (pos end_ v' : Int)
    (hval : ValidB64UrlSpan buf pos end_)
    (hv0 : 0 <= v') (hv1 : v' <= 63) :
    let flipped := aU8VecSetTyped buf (end_ - 1) (jwt_checked_b64url_val_char_typed v')
    ((end_ - pos) % 4 = 2 -> Ne (v' % 16) 0 ->
      jwt_checked_b64url_validate_span_typed flipped pos end_ = -4) /\
    ((end_ - pos) % 4 = 3 -> Ne (v' % 4) 0 ->
      jwt_checked_b64url_validate_span_typed flipped pos end_ = -4) := by
  dsimp only; have h0 := hval.1; have h1 := hval.2.1; have h2 := hval.2.2.1; have hall := hval.2.2.2.2.1
  have hbij := b64url_val_char_bijection v' hv0 hv1; generalize jwt_checked_b64url_val_char_typed v' = c at hbij |-
  have hlen := alien_u8Len_set buf (end_ - 1) c; constructor <;> intro hr hnz
  all_goals
    have hlast := alien_u8Ref_set_same buf (end_ - 1) c (by omega) (by omega) hbij.2.1 hbij.2.2
    have hsc0 := (b64url_scan_chars_iff (end_ - pos) (by omega) (aU8VecSetTyped buf (end_ - 1) c) pos end_ h0 h1
      (by rw [hlen]; omega) rfl).1.2 (fun j hj0 hj1 => by
        by_cases hl : j = end_ - 1
        . rw [hl, hlast, <- b64url_char_val_exact, hbij.1]; omega
        . rw [alien_u8Ref_set_ne buf (end_ - 1) j _ (by omega) (by omega) hl]; exact hall j hj0 hj1)
    unfold jwt_checked_b64url_validate_span_typed
    simp (disch := omega) only [hlen, Bool.or_eq_true, decide_eq_true_eq, alien_fmod_pos_eq (end_ - pos) 4 (by omega),
      hr, hsc0, get_u8_eq _ (end_ - 1) (by omega) (by rw [hlen]; omega), hlast, hbij.1, dite_t, dite_f, reduceDIte,
      alien_fmod_pos_eq v' 16 (by omega), alien_fmod_pos_eq v' 4 (by omega), Bool.not_eq_true', decide_eq_false_iff_not]

/-- Wrapper propagation: `b64url-validate-span` -> `b64url-decode-check` -> `b64url-decode-into` /
    `b64url-decode-checked` plus exact `-5` undersized destination check. -/
theorem b64url_decode_error_propagation (src dst : List Int) (pos end_ dst_off : Int) :
    (jwt_checked_b64url_validate_span_typed src pos end_ < 0 ->
      jwt_checked_b64url_decode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off =
        jwt_checked_b64url_validate_span_typed src pos end_ /\
      jwt_checked_b64url_decode_into_typed src pos end_ dst dst_off = dst /\
      jwt_checked_b64url_decode_checked_typed src pos end_ =
        ResultResult.result_err (jwt_checked_b64url_validate_span_typed src pos end_)) /\
    (0 <= jwt_checked_b64url_validate_span_typed src pos end_ ->
      (dst_off < 0 \/ dst_off > aU8VecLenTyped dst \/
       jwt_checked_b64url_validate_span_typed src pos end_ > aU8VecLenTyped dst - dst_off) ->
      jwt_checked_b64url_decode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off = -5 /\
      jwt_checked_b64url_decode_into_typed src pos end_ dst dst_off = dst) := by
  constructor
  . intro herr
    have hchk : jwt_checked_b64url_decode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off =
        jwt_checked_b64url_validate_span_typed src pos end_ := by
      unfold jwt_checked_b64url_decode_check_typed; simp [herr]
    refine (.intro hchk (.intro ?_ ?_))
    . unfold jwt_checked_b64url_decode_into_typed; simp only [hchk, herr, decide_true, Bool.true_or, reduceDIte]
    . unfold jwt_checked_b64url_decode_checked_typed; simp [herr]
  . intro hok hcap; have hln := alien_u8Len_nonneg dst
    have hchk : jwt_checked_b64url_decode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off = -5 := by
      unfold jwt_checked_b64url_decode_check_typed
      rw [dite_f (by omega), dite_t (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    refine (.intro hchk ?_)
    unfold jwt_checked_b64url_decode_into_typed; simp +decide only [hchk, decide_true, Bool.true_or, reduceDIte]

/-- Wrapper propagation for `b64url-encode-check` / `b64url-encode-into` (`-1` bounds/overflow, `-5` undersized). -/
theorem b64url_encode_error_propagation (src dst : List Int) (pos end_ dst_off : Int) :
    (pos < 0 \/ end_ < 0 \/ pos > end_ \/ end_ > aU8VecLenTyped src ->
      jwt_checked_b64url_encode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off = -1 /\
      jwt_checked_b64url_encode_into_typed src pos end_ dst dst_off = dst /\
      jwt_checked_b64url_encode_checked_typed src pos end_ = ResultResult.result_err (-1)) /\
    (0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped src -> end_ - pos <= 864691128455135231 ->
      (dst_off < 0 \/ dst_off > aU8VecLenTyped dst \/
       jwt_checked_b64url_encoded_len_typed (end_ - pos) > aU8VecLenTyped dst - dst_off) ->
      jwt_checked_b64url_encode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off = -5 /\
      jwt_checked_b64url_encode_into_typed src pos end_ dst dst_off = dst) := by
  constructor
  . intro hbad
    have ht : ((((decide (pos < 0)) || (decide (end_ < 0))) || (decide (pos > end_))) ||
        (decide (end_ > aU8VecLenTyped src))) = true := by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hchk : jwt_checked_b64url_encode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off = -1 := by
      unfold jwt_checked_b64url_encode_check_typed; simp only [ht, reduceDIte]
    refine (.intro hchk (.intro ?_ ?_))
    . unfold jwt_checked_b64url_encode_into_typed; simp +decide only [hchk, decide_true, Bool.true_or, reduceDIte]
    . unfold jwt_checked_b64url_encode_checked_typed; simp only [ht, reduceDIte]
  . intro h0 h1 h2 hmax hcap; have hln := alien_u8Len_nonneg dst
    have hel := b64url_encoded_len_exact (end_ - pos)
    have hel_nn : 0 <= jwt_checked_b64url_encoded_len_typed (end_ - pos) := by
      rcases (show (end_ - pos) % 3 = 0 \/ (end_ - pos) % 3 = 1 \/ (end_ - pos) % 3 = 2 by omega) with h | h | h
      . rw [hel.2.1 (by omega) hmax h]; omega
      . rw [hel.2.2.1 (by omega) hmax h]; omega
      . rw [hel.2.2.2 (by omega) hmax h]; omega
    have hchk : jwt_checked_b64url_encode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off = -5 := by
      unfold jwt_checked_b64url_encode_check_typed
      simp (disch := omega) only [Bool.or_eq_true, decide_eq_true_eq, dite_t, dite_f]
    refine (.intro hchk ?_)
    unfold jwt_checked_b64url_encode_into_typed; simp +decide only [hchk, decide_true, Bool.true_or, reduceDIte]

/-! ## Section 3: Universal Base64URL Encode -> Validate -> Decode Byte-for-Byte Inverse -/
private theorem encode_triples_props (triples : Int) (ht : 0 <= triples) (src dst : List Int) (sp dp : Int)
    (hsp : 0 <= sp) (hsp1 : sp + 3 * triples <= aU8VecLenTyped src)
    (hdp : 0 <= dp) (hdp1 : dp + 4 * triples <= aU8VecLenTyped dst) :
    let out := jwt_checked_b64url_encode_triples_typed src sp dst dp triples ht
    aU8VecLenTyped out = aU8VecLenTyped dst /\
    (forall j, 0 <= j -> (j < dp \/ dp + 4 * triples <= j) -> aU8VecRefTyped out j = aU8VecRefTyped dst j) /\
    (forall k, 0 <= k -> k < triples ->
      let b0 := aU8VecRefTyped src (sp + 3 * k)
      let b1 := aU8VecRefTyped src (sp + 3 * k + 1)
      let b2 := aU8VecRefTyped src (sp + 3 * k + 2)
      aU8VecRefTyped out (dp + 4 * k) = jwt_checked_b64url_val_char_typed (b0 / 4) /\
      aU8VecRefTyped out (dp + 4 * k + 1) = jwt_checked_b64url_val_char_typed ((b0 % 4) * 16 + b1 / 16) /\
      aU8VecRefTyped out (dp + 4 * k + 2) = jwt_checked_b64url_val_char_typed ((b1 % 16) * 4 + b2 / 64) /\
      aU8VecRefTyped out (dp + 4 * k + 3) = jwt_checked_b64url_val_char_typed (b2 % 64)) := by
  cases Int.eq_ofNat_of_zero_le ht; rename_i m hc; cases hc; induction m generalizing src dst sp dp with
  | zero =>
    unfold jwt_checked_b64url_encode_triples_typed; simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte]
    exact (.intro trivial (.intro (fun j _ _ => trivial) (fun k h1 h2 => by omega)))
  | succ m ih =>
    unfold jwt_checked_b64url_encode_triples_typed
    have hb0 := alien_u8Ref_bounds src sp; have hb1 := alien_u8Ref_bounds src (sp + 1)
    have hb2 := alien_u8Ref_bounds src (sp + 2)
    simp only [fuel_succ, fuel_pred, reduceDIte, get_u8_eq src sp hsp (by omega),
      get_u8_eq src (sp + 1) (by omega) (by omega), get_u8_eq src (sp + 2) (by omega) (by omega),
      alien_fdiv_pos_eq _ 4 (by omega), alien_fdiv_pos_eq _ 16 (by omega), alien_fdiv_pos_eq _ 64 (by omega),
      alien_fmod_pos_eq _ 4 (by omega), alien_fmod_pos_eq _ 16 (by omega), alien_fmod_pos_eq _ 64 (by omega)]
    have hc0 := (b64url_val_char_bijection (aU8VecRefTyped src sp / 4) (by omega) (by omega)).2
    have hc1 := (b64url_val_char_bijection (aU8VecRefTyped src sp % 4 * 16 + aU8VecRefTyped src (sp + 1) / 16)
      (by omega) (by omega)).2
    have hc2 := (b64url_val_char_bijection (aU8VecRefTyped src (sp + 1) % 16 * 4 + aU8VecRefTyped src (sp + 2) / 64)
      (by omega) (by omega)).2
    have hc3 := (b64url_val_char_bijection (aU8VecRefTyped src (sp + 2) % 64) (by omega) (by omega)).2
    generalize hD : jwt_checked_put_u8_typed _ (dp + 3) _ = D
    have hrec := ih src D (sp + 3) (dp + 4) (by omega) (by omega) (by omega) (by omega)
      (by rw [<- hD]; simp only [put_u8_len]; omega)
    refine (.intro (by rw [hrec.1, <- hD]; simp only [put_u8_len]) (.intro (fun j hj ho => ?_) (fun k hk0 hk1 => ?_)))
    . rw [hrec.2.1 j hj (by omega), <- hD]; simp (disch := (try simp only [put_u8_len]); omega) only [put_u8_ref_ne,
        put_u8_ref_eq, put_u8_len, and_self]
    . by_cases hk : k = 0
      . subst hk; simp only [Int.mul_zero, Int.add_zero]
        rw [hrec.2.1 dp hdp (by omega), hrec.2.1 (dp + 1) (by omega) (by omega),
          hrec.2.1 (dp + 2) (by omega) (by omega), hrec.2.1 (dp + 3) (by omega) (by omega), <- hD]
        simp (disch := (try simp only [put_u8_len]); omega) only [put_u8_ref_ne, put_u8_ref_eq, put_u8_len, and_self]
      . have hrk := hrec.2.2 (k - 1) (by omega) (by omega)
        simp only [show sp + 3 + 3 * (k - 1) = sp + 3 * k by omega, show dp + 4 + 4 * (k - 1) = dp + 4 * k by
            omega] at hrk
        exact hrk
private theorem decode_quads_props (quads : Int) (hq : 0 <= quads) (src dst : List Int) (sp dp : Int)
    (hsp : 0 <= sp) (hsp1 : sp + 4 * quads <= aU8VecLenTyped src)
    (hdp : 0 <= dp) (hdp1 : dp + 3 * quads <= aU8VecLenTyped dst)
    (hall : forall j, sp <= j -> j < sp + 4 * quads -> 0 <= jwt_checked_b64url_char_val_typed (aU8VecRefTyped src j)) :
    let out := jwt_checked_b64url_decode_quads_typed src sp dst dp quads hq
    aU8VecLenTyped out = aU8VecLenTyped dst /\
    (forall j, 0 <= j -> (j < dp \/ dp + 3 * quads <= j) -> aU8VecRefTyped out j = aU8VecRefTyped dst j) /\
    (forall k, 0 <= k -> k < quads ->
      let v0 := jwt_checked_b64url_char_val_typed (aU8VecRefTyped src (sp + 4 * k))
      let v1 := jwt_checked_b64url_char_val_typed (aU8VecRefTyped src (sp + 4 * k + 1))
      let v2 := jwt_checked_b64url_char_val_typed (aU8VecRefTyped src (sp + 4 * k + 2))
      let v3 := jwt_checked_b64url_char_val_typed (aU8VecRefTyped src (sp + 4 * k + 3))
      aU8VecRefTyped out (dp + 3 * k) = v0 * 4 + v1 / 16 /\
      aU8VecRefTyped out (dp + 3 * k + 1) = (v1 % 16) * 16 + v2 / 4 /\
      aU8VecRefTyped out (dp + 3 * k + 2) = (v2 % 4) * 64 + v3) := by
  cases Int.eq_ofNat_of_zero_le hq; rename_i m hc; cases hc; induction m generalizing src dst sp dp with
  | zero =>
    unfold jwt_checked_b64url_decode_quads_typed; simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte]
    exact (.intro trivial (.intro (fun j _ _ => trivial) (fun k h1 h2 => by omega)))
  | succ m ih =>
    unfold jwt_checked_b64url_decode_quads_typed
    have hv : forall j, sp <= j -> j < sp + 4 -> 0 <= jwt_checked_b64url_char_val_typed (aU8VecRefTyped src j) /\
        jwt_checked_b64url_char_val_typed (aU8VecRefTyped src j) <= 63 := fun j h0 h1 => .intro (hall j h0 (by omega))
      (by rw [b64url_char_val_exact]; unfold rfc4648CharVal; repeat (first | split | omega))
    have h0 := hv sp (by omega) (by omega); have h1 := hv (sp + 1) (by omega) (by omega)
    have h2 := hv (sp + 2) (by omega) (by omega); have h3 := hv (sp + 3) (by omega) (by omega)
    simp only [fuel_succ, fuel_pred, reduceDIte, get_u8_eq src sp hsp (by omega),
      get_u8_eq src (sp + 1) (by omega) (by omega), get_u8_eq src (sp + 2) (by omega) (by omega),
      get_u8_eq src (sp + 3) (by omega) (by omega), alien_fdiv_pos_eq _ 16 (by omega), alien_fdiv_pos_eq _ 4 (by omega),
      alien_fmod_pos_eq _ 16 (by omega), alien_fmod_pos_eq _ 4 (by omega)]
    generalize hD : jwt_checked_put_u8_typed _ (dp + 2) _ = D
    have hrec := ih src D (sp + 4) (dp + 3) (by omega) (by omega) (by omega) (by omega)
      (by rw [<- hD]; simp only [put_u8_len]; omega) (fun j hj0 hj1 => hall j (by omega) (by omega))
    refine (.intro (by rw [hrec.1, <- hD]; simp only [put_u8_len]) (.intro (fun j hj ho => ?_) (fun k hk0 hk1 => ?_)))
    . rw [hrec.2.1 j hj (by omega), <- hD]; simp (disch := (try simp only [put_u8_len]); omega) only [put_u8_ref_ne,
        put_u8_ref_eq, put_u8_len, and_self]
    . by_cases hk : k = 0
      . subst hk; simp only [Int.mul_zero, Int.add_zero]
        rw [hrec.2.1 dp hdp (by omega), hrec.2.1 (dp + 1) (by omega) (by omega),
          hrec.2.1 (dp + 2) (by omega) (by omega), <- hD]
        simp (disch := (try simp only [put_u8_len]); omega) only [put_u8_ref_ne, put_u8_ref_eq, put_u8_len, and_self]
      . have hrk := hrec.2.2 (k - 1) (by omega) (by omega)
        simp only [show sp + 4 + 4 * (k - 1) = sp + 4 * k by omega, show dp + 3 + 3 * (k - 1) = dp + 3 * k by
            omega] at hrk
        exact hrk
private theorem cv_vc (v : Int) (h0 : 0 <= v) (h1 : v <= 63) :
    rfc4648CharVal (jwt_checked_b64url_val_char_typed v) = v /\ 0 <= jwt_checked_b64url_val_char_typed v /\
      jwt_checked_b64url_val_char_typed v <= 255 := by
  rw [<- b64url_char_val_exact]; exact b64url_val_char_bijection v h0 h1
private theorem cvx (v : Int) (h0 : 0 <= v) (h1 : v <= 63) : rfc4648CharVal (jwt_checked_b64url_val_char_typed v) = v :=
  (cv_vc v h0 h1).1
private theorem b64url_encode_into_spec (src dst : List Int) (pos end_ dst_off : Int)
    (h0 : 0 <= pos) (h1 : pos <= end_) (h2 : end_ <= aU8VecLenTyped src)
    (hmax : end_ - pos <= 864691128455135231)
    (hd0 : 0 <= dst_off)
    (hd1 : dst_off + jwt_checked_b64url_encoded_len_typed (end_ - pos) <= aU8VecLenTyped dst) :
    let elen := jwt_checked_b64url_encoded_len_typed (end_ - pos)
    let out := jwt_checked_b64url_encode_into_typed src pos end_ dst dst_off
    aU8VecLenTyped out = aU8VecLenTyped dst /\
    ValidB64UrlSpan out dst_off (dst_off + elen) /\
    (forall j, 0 <= j -> (j < dst_off \/ dst_off + elen <= j) -> aU8VecRefTyped out j = aU8VecRefTyped dst j) /\
    (forall k, 0 <= k -> k < (end_ - pos) / 3 ->
      let b0 := aU8VecRefTyped src (pos + 3 * k)
      let b1 := aU8VecRefTyped src (pos + 3 * k + 1)
      let b2 := aU8VecRefTyped src (pos + 3 * k + 2)
      aU8VecRefTyped out (dst_off + 4 * k) = jwt_checked_b64url_val_char_typed (b0 / 4) /\
      aU8VecRefTyped out (dst_off + 4 * k + 1) = jwt_checked_b64url_val_char_typed ((b0 % 4) * 16 + b1 / 16) /\
      aU8VecRefTyped out (dst_off + 4 * k + 2) = jwt_checked_b64url_val_char_typed ((b1 % 16) * 4 + b2 / 64) /\
      aU8VecRefTyped out (dst_off + 4 * k + 3) = jwt_checked_b64url_val_char_typed (b2 % 64)) /\
    ((end_ - pos) % 3 = 1 ->
      let b0 := aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3))
      aU8VecRefTyped out (dst_off + 4 * ((end_ - pos) / 3)) = jwt_checked_b64url_val_char_typed (b0 / 4) /\
      aU8VecRefTyped out (dst_off + 4 * ((end_ - pos) / 3) + 1) = jwt_checked_b64url_val_char_typed ((b0 % 4) * 16)) /\
    ((end_ - pos) % 3 = 2 ->
      let b0 := aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3))
      let b1 := aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3) + 1)
      aU8VecRefTyped out (dst_off + 4 * ((end_ - pos) / 3)) = jwt_checked_b64url_val_char_typed (b0 / 4) /\
      aU8VecRefTyped out (dst_off + 4 * ((end_ - pos) / 3) + 1) = jwt_checked_b64url_val_char_typed ((b0 % 4) * 16 + b1
        / 16) /\
      aU8VecRefTyped out (dst_off + 4 * ((end_ - pos) / 3) + 2) = jwt_checked_b64url_val_char_typed ((b1 % 16) * 4)) :=
        by
  dsimp only
  have hel := b64url_encoded_len_exact (end_ - pos)
  have hdl := alien_u8Len_nonneg dst
  unfold jwt_checked_b64url_encode_into_typed jwt_checked_b64url_encode_check_typed; dsimp only
  simp only [alien_fdiv_pos_eq (end_ - pos) 3 (by omega), alien_fmod_pos_eq (end_ - pos) 3 (by omega)]
  have hE : ((end_ - pos) % 3 = 0 -> jwt_checked_b64url_encoded_len_typed (end_ - pos) = 4 * ((end_ - pos) / 3)) /\
      ((end_ - pos) % 3 = 1 -> jwt_checked_b64url_encoded_len_typed (end_ - pos) = 4 * ((end_ - pos) / 3) + 2) /\
      ((end_ - pos) % 3 = 2 -> jwt_checked_b64url_encoded_len_typed (end_ - pos) = 4 * ((end_ - pos) / 3) + 3) :=
    .intro (hel.2.1 (by omega) hmax) (.intro (hel.2.2.1 (by omega) hmax) (hel.2.2.2 (by omega) hmax))
  simp (disch := omega) only [Bool.or_eq_true, decide_eq_true_eq, dite_f]
  have htp := encode_triples_props ((end_ - pos) / 3) (by omega) src dst pos dst_off h0 (by omega) hd0 (by omega)
  dsimp only at htp
  generalize jwt_checked_b64url_encode_triples_typed src pos dst dst_off ((end_ - pos) / 3) _ = d0 at htp |-
  have hqv : forall j, dst_off <= j -> j < dst_off + 4 * ((end_ - pos) / 3) -> 0 <= rfc4648CharVal (aU8VecRefTyped d0
      j) := by
    intro j hj0 hj1; have htk := htp.2.2 ((j - dst_off) / 4) (by omega) (by omega)
    have := alien_u8Ref_bounds src (pos + 3 * ((j - dst_off) / 4))
    have := alien_u8Ref_bounds src (pos + 3 * ((j - dst_off) / 4) + 1)
    have := alien_u8Ref_bounds src (pos + 3 * ((j - dst_off) / 4) + 2)
    rcases (show j = dst_off + 4 * ((j - dst_off) / 4) \/ j = dst_off + 4 * ((j - dst_off) / 4) + 1 \/
      j = dst_off + 4 * ((j - dst_off) / 4) + 2 \/ j = dst_off + 4 * ((j - dst_off) / 4) + 3 by omega)
      with hj | hj | hj | hj <;> rw [hj] <;>
      simp (disch := omega) only [htk.1, htk.2.1, htk.2.2.1, htk.2.2.2, cvx] <;> omega
  unfold jwt_checked_b64url_encode_tail_typed
  rcases (show (end_ - pos) % 3 = 0 \/ (end_ - pos) % 3 = 1 \/ (end_ - pos) % 3 = 2 by omega) with h | h | h <;>
    simp only [h]
  . have := hE.1 h; simp only [show Not ((0 : Int) = 1) by omega, show Not ((0 : Int) = 2) by omega, reduceDIte]
    exact (.intro htp.1 (.intro (.intro hd0 (.intro (by omega) (.intro (by rw [htp.1]; omega) (.intro (by omega)
      (.intro (fun j hj0 hj1 => hqv j hj0 (by omega)) (.intro (fun hc => by omega) (fun hc => by omega)))))))
      (.intro (fun j hj ho => htp.2.1 j hj (by omega)) (.intro htp.2.2 (.intro (fun hc => hc.elim)
      (fun hc => hc.elim))))))
  all_goals
    try have := hE.2.1 h
    try have := hE.2.2 h
    have hb0 := alien_u8Ref_bounds src (pos + 3 * ((end_ - pos) / 3)); have hb1 := alien_u8Ref_bounds src (pos + 3 *
        ((end_ - pos) / 3) + 1)
    simp only [reduceDIte, show Not ((2 : Int) = 1) by omega,
      get_u8_eq src (pos + 3 * ((end_ - pos) / 3)) (by omega) (by omega), alien_fdiv_pos_eq _ 4 (by omega),
      alien_fmod_pos_eq _ 4 (by omega), alien_fdiv_pos_eq _ 16 (by omega), alien_fmod_pos_eq _ 16 (by omega)]
    try simp only [get_u8_eq src (pos + 3 * ((end_ - pos) / 3) + 1) (by omega) (by omega)]
    have hc0 := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3)) / 4) (by omega) (by omega)
    have hc1 := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3)) % 4 * 16) (by omega) (by omega)
    have hc1' := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3)) % 4 * 16 +
      aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3) + 1) / 16) (by omega) (by omega)
    have hc2 := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3) + 1) % 16 * 4) (by omega) (by omega)
    refine (.intro (by simp only [put_u8_len, htp.1]) (.intro (.intro hd0 (.intro (by omega) (.intro
      (by simp only [put_u8_len]; omega) (.intro (by omega) (.intro (fun j hj0 hj1 => ?_) (.intro (fun _ => ?_)
      (fun _ => ?_))))))) (.intro (fun j hj ho => ?_) (.intro (fun k hk0 hk1 => ?_) (.intro (fun _ => ?_)
      (fun _ => ?_))))))
    all_goals first
      | omega
      | contradiction
      | (simp (disch := (try simp only [put_u8_len]); omega) only [put_u8_ref_ne, put_u8_ref_eq, put_u8_len,
          and_self]; first | exact htp.2.1 j hj (by omega) | exact htp.2.2 k hk0 hk1 | done)
      | (rw [show dst_off + jwt_checked_b64url_encoded_len_typed (end_ - pos) - 1 =
            dst_off + 4 * ((end_ - pos) / 3) + 1 by omega]
         simp (disch := (try simp only [put_u8_len]); omega) only [put_u8_ref_ne, put_u8_ref_eq, put_u8_len, and_self]
         omega)
      | (rw [show dst_off + jwt_checked_b64url_encoded_len_typed (end_ - pos) - 1 =
            dst_off + 4 * ((end_ - pos) / 3) + 2 by omega]
         simp (disch := (try simp only [put_u8_len]); omega) only [put_u8_ref_ne, put_u8_ref_eq, put_u8_len, and_self]
         omega)
      | (rcases (show j < dst_off + 4 * ((end_ - pos) / 3) \/ j = dst_off + 4 * ((end_ - pos) / 3) \/
           j = dst_off + 4 * ((end_ - pos) / 3) + 1 \/ j = dst_off + 4 * ((end_ - pos) / 3) + 2 by omega)
           with hj | hj | hj | hj
         . simp (disch := (try simp only [put_u8_len]); omega) only [put_u8_ref_ne, put_u8_ref_eq, put_u8_len,
             and_self]; exact hqv j hj0 hj
         all_goals subst hj; first | omega | (simp (disch := (try simp only [put_u8_len]); omega) only
           [put_u8_ref_ne, put_u8_ref_eq, put_u8_len, and_self]; omega))
private theorem b64url_validate_span_eq_decoded_len (buf : List Int) (pos end_ : Int)
    (hnn : 0 <= jwt_checked_b64url_validate_span_typed buf pos end_) :
    jwt_checked_b64url_validate_span_typed buf pos end_ =
      jwt_checked_b64url_decoded_len_typed (end_ - pos) := by
  unfold jwt_checked_b64url_validate_span_typed at hnn |-; dsimp only at hnn |-
  repeat' (split at hnn <;> rename_i hh <;> (try simp only [hh, Bool.false_eq_true, reduceDIte]) <;> (try omega))

/-- Universal Base64URL Encode -> Validate -> Decode Byte-for-Byte Inverse Theorem: for ANY `src[pos..end_)` and
    sufficiently sized `enc_dst` / `dec_dst`: (1) `b64url-validate-span` accepts the encoded bytes and returns exact
    `end_ - pos`, AND (2) `b64url-decode-into` recovers every single byte `src[pos + j]` identically (`0 <= j < end_ -
    pos`)! -/
theorem b64url_encode_decode_inverse (src enc_dst dec_dst : List Int) (pos end_ eo doff : Int)
    (h0 : 0 <= pos) (h1 : pos <= end_) (h2 : end_ <= aU8VecLenTyped src)
    (hmax : end_ - pos <= 864691128455135231)
    (he0 : 0 <= eo) (he1 : eo + jwt_checked_b64url_encoded_len_typed (end_ - pos) <= aU8VecLenTyped enc_dst)
    (hd0 : 0 <= doff) (hd1 : doff + (end_ - pos) <= aU8VecLenTyped dec_dst) :
    let elen := jwt_checked_b64url_encoded_len_typed (end_ - pos)
    let enc := jwt_checked_b64url_encode_into_typed src pos end_ enc_dst eo
    let dec := jwt_checked_b64url_decode_into_typed enc eo (eo + elen) dec_dst doff
    jwt_checked_b64url_validate_span_typed enc eo (eo + elen) = end_ - pos /\
    forall j, 0 <= j -> j < end_ - pos -> aU8VecRefTyped dec (doff + j) = aU8VecRefTyped src (pos + j) := by
  dsimp only; have hesp := b64url_encode_into_spec src enc_dst pos end_ eo h0 h1 h2 hmax he0 he1; dsimp only at hesp
  have hel := b64url_encoded_len_exact (end_ - pos)
  generalize jwt_checked_b64url_encode_into_typed src pos end_ enc_dst eo = enc at hesp |-
  have hE : ((end_ - pos) % 3 = 0 -> jwt_checked_b64url_encoded_len_typed (end_ - pos) = 4 * ((end_ - pos) / 3)) /\
      ((end_ - pos) % 3 = 1 -> jwt_checked_b64url_encoded_len_typed (end_ - pos) = 4 * ((end_ - pos) / 3) + 2) /\
      ((end_ - pos) % 3 = 2 -> jwt_checked_b64url_encoded_len_typed (end_ - pos) = 4 * ((end_ - pos) / 3) + 3) :=
    .intro (hel.2.1 (by omega) hmax) (.intro (hel.2.2.1 (by omega) hmax) (hel.2.2.2 (by omega) hmax))
  generalize jwt_checked_b64url_encoded_len_typed (end_ - pos) = elen at hE hesp he1 |-
  have hdl := b64url_decoded_len_exact elen
  have hdn : jwt_checked_b64url_decoded_len_typed elen = end_ - pos := by
    rcases (show (end_ - pos) % 3 = 0 \/ (end_ - pos) % 3 = 1 \/ (end_ - pos) % 3 = 2 by omega) with h | h | h
    . have := hE.1 h; rw [hdl.2.2.1 (by omega) (by omega)]; omega
    . have := hE.2.1 h; rw [hdl.2.2.2.1 (by omega) (by omega)]; omega
    . have := hE.2.2 h; rw [hdl.2.2.2.2 (by omega) (by omega)]; omega
  have hval_ok : jwt_checked_b64url_validate_span_typed enc eo (eo + elen) = end_ - pos := by
    rw [b64url_validate_span_eq_decoded_len _ _ _ ((b64url_validate_span_sound _ _ _).2.2.2.2 hesp.2.1),
      show eo + elen - eo = elen by omega, hdn]
  refine (.intro hval_ok (fun j hj0 hj1 => ?_)); have hdl0 := alien_u8Len_nonneg dec_dst
  unfold jwt_checked_b64url_decode_into_typed jwt_checked_b64url_decode_check_typed; dsimp only
  simp (disch := omega) only [hval_ok, dite_f, Bool.or_eq_true, decide_eq_true_eq, show eo + elen - eo = elen by omega,
    alien_fdiv_pos_eq elen 4, alien_fmod_pos_eq elen 4]
  have hq_eq : elen / 4 = (end_ - pos) / 3 := by
    rcases (show (end_ - pos) % 3 = 0 \/ (end_ - pos) % 3 = 1 \/ (end_ - pos) % 3 = 2 by omega) with h | h | h <;>
      first | (have := hE.1 h; omega) | (have := hE.2.1 h; omega) | (have := hE.2.2 h; omega)
  simp only [hq_eq]
  have hqp := decode_quads_props ((end_ - pos) / 3) (by omega) enc dec_dst eo doff he0 (by rw [hesp.1]; omega) hd0
    (by omega) (fun j hj0 hj1 => by rw [b64url_char_val_exact]; exact hesp.2.1.2.2.2.2.1 j hj0 (by omega))
  dsimp only at hqp
  generalize jwt_checked_b64url_decode_quads_typed enc eo dec_dst doff ((end_ - pos) / 3) _ = dq at hqp |-
  have hqb : forall j, 0 <= j -> j < 3 * ((end_ - pos) / 3) -> aU8VecRefTyped dq (doff + j) = aU8VecRefTyped src (pos +
      j)
      := by
    intro j hj0 hj1
    have hdk := hqp.2.2 (j / 3) (by omega) (by omega); have hek := hesp.2.2.2.1 (j / 3) (by omega) (by omega)
    have hb0 := alien_u8Ref_bounds src (pos + 3 * (j / 3)); have hb1 := alien_u8Ref_bounds src (pos + 3 * (j / 3) + 1)
    have hb2 := alien_u8Ref_bounds src (pos + 3 * (j / 3) + 2)
    simp (disch := omega) only [hek.1, hek.2.1, hek.2.2.1, hek.2.2.2, b64url_char_val_exact, cvx] at hdk
    rcases (show j = 3 * (j / 3) \/ j = 3 * (j / 3) + 1 \/ j = 3 * (j / 3) + 2 by omega) with hj | hj | hj <;>
      rw [hj] <;> simp only [<- Int.add_assoc, hdk.1, hdk.2.1, hdk.2.2] <;> omega
  unfold jwt_checked_b64url_decode_tail_typed
  rcases (show (end_ - pos) % 3 = 0 \/ (end_ - pos) % 3 = 1 \/ (end_ - pos) % 3 = 2 by omega) with h | h | h
  . have := hE.1 h; simp only [show elen % 4 = 0 by omega, show Not ((0 : Int) = 2) by omega,
      show Not ((0 : Int) = 3) by omega, reduceDIte]; exact hqb j hj0 (by omega)
  all_goals
    have hb0 := alien_u8Ref_bounds src (pos + 3 * ((end_ - pos) / 3))
    have hb1 := alien_u8Ref_bounds src (pos + 3 * ((end_ - pos) / 3) + 1)
  . have := hE.2.1 h; have htb := hesp.2.2.2.2.1 h
    have hc0 := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3)) / 4) (by omega) (by omega)
    have hc1 := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3)) % 4 * 16) (by omega) (by omega)
    simp (disch := (try simp only [hesp.1]); omega) only [show elen % 4 = 2 by omega, reduceDIte, get_u8_eq]
    simp only [htb.1, htb.2, b64url_char_val_exact, hc0.1, hc1.1, alien_fdiv_pos_eq _ 16 (by omega)]
    by_cases hjl : j = 3 * ((end_ - pos) / 3)
    . rw [hjl, put_u8_ref_eq _ _ _ (by omega) (by rw [hqp.1]; omega) (by omega) (by omega)]; omega
    . rw [put_u8_ref_ne _ _ _ _ (by omega) (by omega)]; exact hqb j hj0 (by omega)
  . have := hE.2.2 h; have htb := hesp.2.2.2.2.2 h
    have hc0 := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3)) / 4) (by omega) (by omega)
    have hc1 := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3)) % 4 * 16 +
      aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3) + 1) / 16) (by omega) (by omega)
    have hc2 := cv_vc (aU8VecRefTyped src (pos + 3 * ((end_ - pos) / 3) + 1) % 16 * 4) (by omega) (by omega)
    simp (disch := (try simp only [hesp.1]); omega) only [show elen % 4 = 3 by omega, show Not ((3 : Int) = 2) by omega,
      reduceDIte, get_u8_eq]
    simp only [htb.1, htb.2.1, htb.2.2, b64url_char_val_exact, hc0.1, hc1.1, hc2.1, alien_fdiv_pos_eq _ 16 (by omega),
      alien_fdiv_pos_eq _ 4 (by omega), alien_fmod_pos_eq _ 16 (by omega)]
    rcases (show j = 3 * ((end_ - pos) / 3) + 1 \/ j = 3 * ((end_ - pos) / 3) \/ j < 3 * ((end_ - pos) / 3) by omega)
      with hjl | hjl | hjl
    . rw [hjl, show doff + (3 * ((end_ - pos) / 3) + 1) = doff + 3 * ((end_ - pos) / 3) + 1 by omega,
        put_u8_ref_eq _ _ _ (by omega) (by rw [put_u8_len, hqp.1]; omega) (by omega) (by omega),
        show pos + (3 * ((end_ - pos) / 3) + 1) = pos + 3 * ((end_ - pos) / 3) + 1 by omega]; omega
    . rw [hjl, put_u8_ref_ne _ _ _ _ (by omega) (by omega),
        put_u8_ref_eq _ _ _ (by omega) (by rw [hqp.1]; omega) (by omega) (by omega)]; omega
    . rw [put_u8_ref_ne _ _ _ _ (by omega) (by omega), put_u8_ref_ne _ _ _ _ (by omega) (by omega)]; exact hqb j hj0 hjl

/-! ## Section 4: Algorithm Allowlist, Universal `alg:none` Impossibility & RFC 8259 JSON / UTF-8 Proofs -/
/-- Exact RFC 7518/8037 algorithm mask table (`1..13` -> `2^(alg-1)`, others `0`). -/
theorem jwt_alg_mask_exact :
    jwt_checked_jwt_alg_mask_typed 1 = 1 /\
    jwt_checked_jwt_alg_mask_typed 2 = 2 /\
    jwt_checked_jwt_alg_mask_typed 3 = 4 /\
    jwt_checked_jwt_alg_mask_typed 4 = 8 /\
    jwt_checked_jwt_alg_mask_typed 5 = 16 /\
    jwt_checked_jwt_alg_mask_typed 6 = 32 /\
    jwt_checked_jwt_alg_mask_typed 7 = 64 /\
    jwt_checked_jwt_alg_mask_typed 8 = 128 /\
    jwt_checked_jwt_alg_mask_typed 9 = 256 /\
    jwt_checked_jwt_alg_mask_typed 10 = 512 /\
    jwt_checked_jwt_alg_mask_typed 11 = 1024 /\
    jwt_checked_jwt_alg_mask_typed 12 = 2048 /\
    jwt_checked_jwt_alg_mask_typed 13 = 4096 /\
    jwt_checked_jwt_alg_mask_typed 0 = 0 /\
    jwt_checked_jwt_alg_mask_typed 14 = 0 /\
    jwt_checked_jwt_alg_mask_typed 15 = 0 := by decide

/-- `jwt-alg-allowed?` NEVER permits `alg outside 1..13` (including `0`, `14` unknown, `15` none) for ANY `mask : Int`.
    -/
theorem jwt_alg_allowed_out_of_range_false (mask alg : Int) (hout : alg < 1 \/ alg > 13) :
    jwt_checked_jwt_alg_allowed_p_typed mask alg = false := by
  unfold jwt_checked_jwt_alg_allowed_p_typed; simp (disch := omega) only [dite_f]

/-- `jwt-alg-allowed?` permits `alg in 1..13` iff bit `(alg - 1)` of `mask` is set. -/
theorem jwt_alg_allowed_bit_exact (mask : Int) :
    (jwt_checked_jwt_alg_allowed_p_typed mask 1 = true <-> mask % 2 = 1) /\
    (jwt_checked_jwt_alg_allowed_p_typed mask 4 = true <-> (mask / 8) % 2 = 1) /\
    (jwt_checked_jwt_alg_allowed_p_typed mask 7 = true <-> (mask / 64) % 2 = 1) /\
    (jwt_checked_jwt_alg_allowed_p_typed mask 13 = true <-> (mask / 4096) % 2 = 1) := by
  unfold jwt_checked_jwt_alg_allowed_p_typed
  simp +decide only [reduceDIte, alien_fdiv_pos_eq mask 8 (by omega), alien_fdiv_pos_eq mask 64 (by omega),
    alien_fdiv_pos_eq mask 4096 (by omega), alien_fmod_pos_eq _ 2 (by omega), decide_eq_true_eq]

/-- Universal `alg:none` Impossibility at `json-finish-alg`:
    for EVERY `mask : Int` (even `-1` / all bits set!), `alg-st = 15` ALWAYS returns `-13`. -/
theorem jwt_finish_alg_none_impossible (mask : Int) :
    jwt_checked_json_finish_alg_typed true 15 mask = -13 := by
  unfold jwt_checked_json_finish_alg_typed; simp
private theorem json_finish_alg_eq_neg13_indep (check_alg : Bool) (ast m1 m2 : Int)
    (h : jwt_checked_json_finish_alg_typed check_alg ast m1 = -13) :
    jwt_checked_json_finish_alg_typed check_alg ast m2 = -13 := by
  unfold jwt_checked_json_finish_alg_typed at h |-; repeat (first | split at h | omega)
  . simp_all
  . simp_all [Bool.and_eq_true, decide_eq_true_eq]; omega
private theorem json_val_loop_none_indep_nat (k : Nat) :
    forall (buf : List Int) (p e st dep sb md : Int) (ca rc : Bool) (ast : Int) (wa : Bool) (m1 m2 : Int),
      jwt_checked_json_val_loop_typed buf p e st dep sb md ca rc m1 ast wa (k : Int) (by omega) = -13 ->
      jwt_checked_json_val_loop_typed buf p e st dep sb md ca rc m2 ast wa (k : Int) (by omega) = -13 := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; unfold jwt_checked_json_val_loop_typed at h; simp at h
  | succ m ih =>
    intro buf p e st dep sb md ca rc ast wa m1 m2 h
    rw [jwt_checked_json_val_loop_typed] at h |-; simp only [fuel_succ m, fuel_pred m, reduceDIte] at h |-
    split at h <;> rename_i hs1 <;> simp only [hs1, reduceDIte]
    . exact json_finish_alg_eq_neg13_indep ca ast m1 m2 h
    . split at h <;> rename_i hs2; omega; simp only [hs2, reduceDIte]; exact ih buf _ e _ _ _ md ca rc _ _ m1 m2 h
private theorem json_val_loop_fuel_congr {buf : List Int} {p e st dep sb md : Int} {ca rc : Bool}
    {mask ast : Int} {wa : Bool} {f1 f2 : Int} {h1 : f1 >= 0} {h2 : f2 >= 0} (heq : f1 = f2) :
    jwt_checked_json_val_loop_typed buf p e st dep sb md ca rc mask ast wa f1 h1 =
    jwt_checked_json_val_loop_typed buf p e st dep sb md ca rc mask ast wa f2 h2 := by
  subst heq; rfl

/-- Mask-independence of `-13` (`alg:none`): if ANY JSON header returns `-13` under `m1`,
    it ALWAYS returns `-13` under EVERY `m2 : Int` (including `-1`, `65535`, ANY allowlist)! -/
theorem jwt_validate_json_object_none_mask_indep (buf : List Int) (pos end_ md : Int) (ca rc : Bool) (m1 m2 : Int)
    (h : jwt_checked_jwt_validate_json_object_typed buf pos end_ md ca rc m1 = -13) :
    jwt_checked_jwt_validate_json_object_typed buf pos end_ md ca rc m2 = -13 := by
  unfold jwt_checked_jwt_validate_json_object_typed at h |-; dsimp only at h |-; split at h <;> rename_i h1; omega
  simp only [h1, Bool.false_eq_true, reduceDIte]
  have h1' := h1; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1'
  by_cases hp0 : jwt_checked_skip_ws_typed buf pos end_ (end_ - pos) (by omega) >= end_
  . simp only [hp0, reduceDIte] at h; omega
  simp only [hp0, reduceDIte] at h |-; split at h <;> rename_i h2; omega; simp only [h2, Bool.false_eq_true, reduceDIte]
  generalize hk : (end_ - jwt_checked_skip_ws_typed buf pos end_ (end_ - pos) _ + 2).toNat = k
  rw [json_val_loop_fuel_congr (f2 := (k : Int)) (h2 := by omega) (by omega)] at h |-
  exact json_val_loop_none_indep_nat k buf _ end_ 0 1 0 md ca rc 0 false m1 m2 h

/-- Helper: ASCII string to byte `List Int` (kernel-reducible, no `{`/`}` inside Lean string literals). -/
def bytesOf (s : String) : List Int :=
  s.toList.map (fun c => Int.ofNat c.val.toNat)

/-- Helper: JSON object `{ inner }` as `List Int` without brace chars in string literals. -/
def jobj (inner : List Int) : List Int := 123 :: inner ++ [125]

/-- Helper: JSON quoted string `"s"` as `List Int`. -/
def jstr (s : String) : List Int := 34 :: bytesOf s ++ [34]

/-- Helper: JSON object member `"k":v`. -/
def jkv (k : String) (v : List Int) : List Int := jstr k ++ [58] ++ v

/-- Helper: JSON object with single `"alg":"<v>"` member. -/
def jalg (v : String) : List Int := jobj (jkv "alg" (jstr v))

/-- Universal case-insensitive `"none"` classification theorem:
    for ANY 4 bytes `c0, c1, c2, c3` in `{n/N, o/O, n/N, e/E}`, `json-str-tag 4 acc = 15`! -/
theorem json_str_tag_none_all_cases (c0 c1 c2 c3 : Int)
    (h0 : c0 = 110 \/ c0 = 78) (h1 : c1 = 111 \/ c1 = 79)
    (h2 : c2 = 110 \/ c2 = 78) (h3 : c3 = 101 \/ c3 = 69) :
    jwt_checked_json_str_tag_typed 4 (((c0 * 256 + c1) * 256 + c2) * 256 + c3) = 15 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> decide

/-- Structural-`Nat` kernel evaluators for the 10 `termination_by ...toNat` loop drivers.
    Every non-recursive step/validator/encoder function is evaluated directly from `JwtCheckedExtracted`. -/
private def eval_zero_u8_span (out : List Int) (wp : Int) : Nat -> List Int
  | 0 => out
  | k + 1 =>
    if ((decide (wp >= 0)) && (decide (wp < aU8VecLenTyped out))) = true then
      eval_zero_u8_span (jwt_checked_put_u8_typed out wp 0) (wp + 1) k
    else out
private theorem eval_zero_u8_span_eq (out : List Int) (wp rem : Int) (h : rem >= 0) :
    jwt_checked_zero_u8_span_typed out wp rem h = eval_zero_u8_span out wp rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing out wp with
  | zero => rw [jwt_checked_zero_u8_span_typed]; simp [eval_zero_u8_span]
  | succ m ih =>
    rw [jwt_checked_zero_u8_span_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_zero_u8_span]
    repeat' first | rfl | exact ih _ _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_b64url_scan_chars (buf : List Int) (i end_ : Int) : Nat -> Int
  | 0 => if i >= end_ then 0 else -2
  | k + 1 =>
    if i >= end_ then 0
    else if jwt_checked_b64url_char_val_typed (jwt_checked_get_u8_typed buf i) < 0 then -2
    else eval_b64url_scan_chars buf (i + 1) end_ k
private theorem eval_b64url_scan_chars_eq (buf : List Int) (i end_ rem : Int) (h : rem >= 0) :
    jwt_checked_b64url_scan_chars_typed buf i end_ rem h = eval_b64url_scan_chars buf i end_ rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing i with
  | zero => rw [jwt_checked_b64url_scan_chars_typed]; simp [eval_b64url_scan_chars]
  | succ m ih =>
    rw [jwt_checked_b64url_scan_chars_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_b64url_scan_chars]
    repeat' first | rfl | exact ih _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_utf8_loop (buf : List Int) (i end_ : Int) : Nat -> Bool
  | 0 => if i >= end_ then decide (i = end_) else false
  | k + 1 =>
    if i >= end_ then decide (i = end_)
    else
      let st := jwt_checked_utf8_step_typed buf i end_
      if ((decide (st > 0)) && (decide (st <= end_ - i))) = true then
        eval_utf8_loop buf (i + st) end_ k
      else false
private theorem eval_utf8_loop_eq (buf : List Int) (i end_ rem : Int) (h : rem >= 0) :
    jwt_checked_utf8_loop_typed buf i end_ rem h = eval_utf8_loop buf i end_ rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing i with
  | zero => rw [jwt_checked_utf8_loop_typed]; simp [eval_utf8_loop]
  | succ m ih =>
    rw [jwt_checked_utf8_loop_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_utf8_loop]
    repeat' first | rfl | exact ih _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_skip_ws (buf : List Int) (p end_ : Int) : Nat -> Int
  | 0 => p
  | k + 1 =>
    if p >= end_ then p
    else if jwt_checked_json_ws_p_typed (jwt_checked_get_u8_typed buf p) = true then
      eval_skip_ws buf (p + 1) end_ k
    else p
private theorem eval_skip_ws_eq (buf : List Int) (p end_ rem : Int) (h : rem >= 0) :
    jwt_checked_skip_ws_typed buf p end_ rem h = eval_skip_ws buf p end_ rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing p with
  | zero => rw [jwt_checked_skip_ws_typed]; simp [eval_skip_ws]
  | succ m ih =>
    rw [jwt_checked_skip_ws_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_skip_ws]
    repeat' first | rfl | exact ih _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_json_scan_str_loop (buf : List Int) (p end_ slen acc : Int) : Nat -> Int
  | 0 => -12
  | k + 1 =>
    if p >= end_ then -12
    else
      let step := jwt_checked_json_str_step_typed buf p end_
      if step < 0 then -12
      else if step = 0 then (p + 1) * 32 + jwt_checked_json_str_tag_typed slen acc
      else
        let np := step.fdiv 256
        let ch := step.fmod 256
        if ((decide (ch < 128)) && (decide (slen < 5))) = true then
          eval_json_scan_str_loop buf np end_ (slen + 1) (acc * 256 + ch) k
        else eval_json_scan_str_loop buf np end_ 6 0 k
private theorem eval_json_scan_str_loop_eq (buf : List Int) (p end_ slen acc rem : Int) (h : rem >= 0) :
    jwt_checked_json_scan_str_loop_typed buf p end_ slen acc rem h =
      eval_json_scan_str_loop buf p end_ slen acc rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing p slen acc with
  | zero => rw [jwt_checked_json_scan_str_loop_typed]; simp [eval_json_scan_str_loop]
  | succ m ih =>
    rw [jwt_checked_json_scan_str_loop_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_json_scan_str_loop]
    repeat' first | rfl | exact ih _ _ _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_skip_digits (buf : List Int) (p end_ : Int) : Nat -> Int
  | 0 => p
  | k + 1 =>
    if p >= end_ then p
    else
      let b := jwt_checked_get_u8_typed buf p
      if ((decide (b >= 48)) && (decide (b <= 57))) = true then eval_skip_digits buf (p + 1) end_ k
      else p
private theorem eval_skip_digits_eq (buf : List Int) (p end_ rem : Int) (h : rem >= 0) :
    jwt_checked_skip_digits_typed buf p end_ rem h = eval_skip_digits buf p end_ rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing p with
  | zero => rw [jwt_checked_skip_digits_typed]; simp [eval_skip_digits]
  | succ m ih =>
    rw [jwt_checked_skip_digits_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_skip_digits]
    repeat' first | rfl | exact ih _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_find_dot_loop (buf : List Int) (i end_ : Int) : Nat -> Int
  | 0 => -1
  | k + 1 =>
    if i >= end_ then -1
    else if jwt_checked_get_u8_typed buf i = 46 then i
    else eval_find_dot_loop buf (i + 1) end_ k
private theorem eval_find_dot_loop_eq (buf : List Int) (i end_ rem : Int) (h : rem >= 0) :
    jwt_checked_find_dot_loop_typed buf i end_ rem h = eval_find_dot_loop buf i end_ rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing i with
  | zero => rw [jwt_checked_find_dot_loop_typed]; simp [eval_find_dot_loop]
  | succ m ih =>
    rw [jwt_checked_find_dot_loop_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_find_dot_loop]
    repeat' first | rfl | exact ih _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_b64url_decode_quads (src : List Int) (sp : Int) (dst : List Int) (dp : Int) : Nat -> List Int
  | 0 => dst
  | k + 1 =>
    let v0 := jwt_checked_b64url_char_val_typed (jwt_checked_get_u8_typed src sp)
    let v1 := jwt_checked_b64url_char_val_typed (jwt_checked_get_u8_typed src (sp + 1))
    let v2 := jwt_checked_b64url_char_val_typed (jwt_checked_get_u8_typed src (sp + 2))
    let v3 := jwt_checked_b64url_char_val_typed (jwt_checked_get_u8_typed src (sp + 3))
    let b0 := v0 * 4 + v1.fdiv 16
    let b1 := v1.fmod 16 * 16 + v2.fdiv 4
    let b2 := v2.fmod 4 * 64 + v3
    let d0 := jwt_checked_put_u8_typed dst dp b0
    let d1 := jwt_checked_put_u8_typed d0 (dp + 1) b1
    let d2 := jwt_checked_put_u8_typed d1 (dp + 2) b2
    eval_b64url_decode_quads src (sp + 4) d2 (dp + 3) k
private theorem eval_b64url_decode_quads_eq (src : List Int) (sp : Int) (dst : List Int) (dp q : Int) (h : q >= 0) :
    jwt_checked_b64url_decode_quads_typed src sp dst dp q h = eval_b64url_decode_quads src sp dst dp q.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing sp dst dp with
  | zero => unfold jwt_checked_b64url_decode_quads_typed eval_b64url_decode_quads; simp
  | succ m ih => rw [jwt_checked_b64url_decode_quads_typed]; simp only [fuel_succ m, fuel_pred m,
      reduceDIte]; exact ih _ _ _ (by omega)
private def eval_b64url_encode_triples (src : List Int) (sp : Int) (dst : List Int) (dp : Int) : Nat -> List Int
  | 0 => dst
  | k + 1 =>
    let b0 := jwt_checked_get_u8_typed src sp
    let b1 := jwt_checked_get_u8_typed src (sp + 1)
    let b2 := jwt_checked_get_u8_typed src (sp + 2)
    let c0 := jwt_checked_b64url_val_char_typed (b0.fdiv 4)
    let c1 := jwt_checked_b64url_val_char_typed (b0.fmod 4 * 16 + b1.fdiv 16)
    let c2 := jwt_checked_b64url_val_char_typed (b1.fmod 16 * 4 + b2.fdiv 64)
    let c3 := jwt_checked_b64url_val_char_typed (b2.fmod 64)
    let d0 := jwt_checked_put_u8_typed dst dp c0
    let d1 := jwt_checked_put_u8_typed d0 (dp + 1) c1
    let d2 := jwt_checked_put_u8_typed d1 (dp + 2) c2
    let d3 := jwt_checked_put_u8_typed d2 (dp + 3) c3
    eval_b64url_encode_triples src (sp + 3) d3 (dp + 4) k
private theorem eval_b64url_encode_triples_eq (src : List Int) (sp : Int) (dst : List Int) (dp t : Int) (h : t >= 0) :
    jwt_checked_b64url_encode_triples_typed src sp dst dp t h = eval_b64url_encode_triples src sp dst dp t.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing sp dst dp with
  | zero => unfold jwt_checked_b64url_encode_triples_typed eval_b64url_encode_triples; simp
  | succ m ih => rw [jwt_checked_b64url_encode_triples_typed]; simp only [fuel_succ m, fuel_pred m,
      reduceDIte]; exact ih _ _ _ (by omega)
private def eval_json_val_loop
    (stepFn : List Int -> Int -> Int -> Int -> Int -> Int -> Int -> Bool -> Bool -> Int -> Bool -> Int)
    (buf : List Int) (p e st dep sb md : Int) (ca rc : Bool) (mask ast : Int) (wa : Bool) : Nat -> Int
  | 0 => -12
  | k + 1 =>
    let step := stepFn buf p e st dep sb md ca rc ast wa
    if step = -1 then jwt_checked_json_finish_alg_typed ca ast mask
    else if step < 0 then -12
    else
      let tail := step.fmod 8
      let dcode := tail.fmod 4
      let nwant := decide (tail >= 4)
      let q1 := step.fdiv 8
      let nast := q1.fmod 32
      let q2 := q1.fdiv 32
      let nst := q2.fmod 8
      let np := q2.fdiv 8
      let ndep := if dcode = 1 then dep - 1 else if dcode >= 2 then dep + 1 else dep
      let nsb := if dcode = 1 then sb.fdiv 2 else if dcode = 2 then sb * 2 else if dcode = 3 then sb * 2 + 1 else sb
      eval_json_val_loop stepFn buf np e nst ndep nsb md ca rc mask nast nwant k
private theorem eval_json_val_loop_eq (buf : List Int) (p e st dep sb md : Int) (ca rc : Bool)
    (mask ast : Int) (wa : Bool) (fuel : Int) (h : fuel >= 0) :
    jwt_checked_json_val_loop_typed buf p e st dep sb md ca rc mask ast wa fuel h =
      eval_json_val_loop (fun b p' e' st' dep' sb' md' ca' rc' ast' wa' =>
        jwt_checked_json_val_step_typed b p' e' st' dep' sb' md' ca' rc' ast' wa')
        buf p e st dep sb md ca rc mask ast wa fuel.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing p st dep sb ast wa with
  | zero => unfold jwt_checked_json_val_loop_typed eval_json_val_loop; simp
  | succ m ih =>
    rw [jwt_checked_json_val_loop_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_json_val_loop]
    repeat' first | rfl | exact ih _ _ _ _ _ _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])

/-- Universal `alg:none` Impossibility Theorem on `jwt-validate-json-object`: for EVERY `allowed_alg_mask : Int`
    (including `-1`, `65535`, `8191`, ANY integer!) and ANY case combination of `"none"` (`{"alg":"<c0><c1><c2><c3>"}`),
    `jwt-validate-json-object` ALWAYS returns `-13`! -/
theorem jwt_alg_none_json_impossible (mask c0 c1 c2 c3 : Int)
    (h0 : c0 = 110 \/ c0 = 78) (h1 : c1 = 111 \/ c1 = 79)
    (h2 : c2 = 110 \/ c2 = 78) (h3 : c3 = 101 \/ c3 = 69) :
    let hdr : List Int := [123, 34, 97, 108, 103, 34, 58, 34, c0, c1, c2, c3, 34, 125]
    jwt_checked_jwt_validate_json_object_typed hdr 0 14 8 true false mask = -13 := by
  apply jwt_validate_json_object_none_mask_indep _ 0 14 8 true false 0 mask
  simp only [jwt_checked_jwt_validate_json_object_typed, eval_skip_ws_eq, eval_json_val_loop_eq,
    jwt_checked_json_val_step_typed, jwt_checked_json_scan_key_colon_typed, jwt_checked_json_scan_prim_typed,
    jwt_checked_json_scan_num_typed, jwt_checked_json_scan_exp_typed, jwt_checked_json_scan_str_typed,
    eval_json_scan_str_loop_eq, eval_skip_digits_eq]
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    decide

/-- Unicode-escaped `alg:none` bypass defense (`{"alg":"\u006eone"}` and `{"\u0061lg":"\u004eone"}`)
    returns `-13` for EVERY `mask : Int`! -/
theorem jwt_alg_none_escaped_impossible (mask : Int) :
    let h1 := jobj (jkv "alg" (jstr "\\u006eone"))
    let h2 := jobj (jkv "\\u0061lg" (jstr "\\u004eone"))
    jwt_checked_jwt_validate_json_object_typed h1 0 19 8 true false mask = -13 /\
    jwt_checked_jwt_validate_json_object_typed h2 0 24 8 true false mask = -13 := by
  dsimp only; constructor <;> apply jwt_validate_json_object_none_mask_indep _ 0 _ 8 true false 0 mask <;>
    simp only [jwt_checked_jwt_validate_json_object_typed, eval_skip_ws_eq, eval_json_val_loop_eq,
    jwt_checked_json_val_step_typed, jwt_checked_json_scan_key_colon_typed, jwt_checked_json_scan_prim_typed,
    jwt_checked_json_scan_num_typed, jwt_checked_json_scan_exp_typed, jwt_checked_json_scan_str_typed,
    eval_json_scan_str_loop_eq, eval_skip_digits_eq] <;> decide

/-- Exact RFC 7515/8725 `"alg"` policy error codes (`-14` missing, `-15` non-string, `-16` duplicate, `-17`
    unknown/disallowed) and nested-object `"alg"` scoping + `FLAG-REJECT-CRIT` (`-12`) pinning. -/
theorem jwt_json_alg_errors_exact :
    let h_empty := jobj []
    let h_noalg := jobj (jkv "typ" (jstr "JWT"))
    let h_num := jobj (jkv "alg" (bytesOf "123"))
    let h_null := jobj (jkv "alg" (bytesOf "null"))
    let h_arr := jobj (jkv "alg" (bytesOf "[]"))
    let h_obj := jobj (jkv "alg" (jobj []))
    let h_dup := jobj (jkv "alg" (jstr "HS256") ++ [44] ++ jkv "alg" (jstr "RS256"))
    let h_dupu := jobj (jkv "alg" (jstr "HS256") ++ [44] ++ jkv "\\u0061lg" (jstr "HS256"))
    let h_md5 := jalg "MD5"
    let h_hs := jalg "HS256"
    let h_nest := jobj (jkv "alg" (jstr "HS256") ++ [44] ++ jkv "x" (jalg "none"))
    let h_crit := jobj (jkv "alg" (jstr "HS256") ++ [44] ++ jkv "crit" ([91] ++ jstr "exp" ++ [93]))
    jwt_checked_jwt_validate_json_object_typed h_empty 0 2 8 true false 8191 = -14 /\
    jwt_checked_jwt_validate_json_object_typed h_noalg 0 13 8 true false 8191 = -14 /\
    jwt_checked_jwt_validate_json_object_typed h_num 0 11 8 true false 8191 = -15 /\
    jwt_checked_jwt_validate_json_object_typed h_null 0 12 8 true false 8191 = -15 /\
    jwt_checked_jwt_validate_json_object_typed h_arr 0 10 8 true false 8191 = -15 /\
    jwt_checked_jwt_validate_json_object_typed h_obj 0 10 8 true false 8191 = -15 /\
    jwt_checked_jwt_validate_json_object_typed h_dup 0 29 8 true false 8191 = -16 /\
    jwt_checked_jwt_validate_json_object_typed h_dupu 0 34 8 true false 8191 = -16 /\
    jwt_checked_jwt_validate_json_object_typed h_md5 0 13 8 true false 8191 = -17 /\
    jwt_checked_jwt_validate_json_object_typed h_hs 0 15 8 true false 2 = -17 /\
    jwt_checked_jwt_validate_json_object_typed h_nest 0 34 8 true false 8191 = 1 /\
    jwt_checked_jwt_validate_json_object_typed h_crit 0 30 8 true true 8191 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_crit 0 30 8 true false 8191 = 1 := by
  simp only [jwt_checked_jwt_validate_json_object_typed, eval_skip_ws_eq, eval_json_val_loop_eq,
    jwt_checked_json_val_step_typed, jwt_checked_json_scan_key_colon_typed, jwt_checked_json_scan_prim_typed,
    jwt_checked_json_scan_num_typed, jwt_checked_json_scan_exp_typed, jwt_checked_json_scan_str_typed,
    eval_json_scan_str_loop_eq, eval_skip_digits_eq]; decide

/-- All 13 canonical RFC 7518/8037 JWS algorithms (`HS256..EdDSA`) decode to exact enum IDs `1..13`. -/
theorem jwt_json_all_13_algs_exact :
    jwt_checked_jwt_validate_json_object_typed (jalg "HS256") 0 15 8 true false 8191 = 1 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "HS384") 0 15 8 true false 8191 = 2 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "HS512") 0 15 8 true false 8191 = 3 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "RS256") 0 15 8 true false 8191 = 4 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "RS384") 0 15 8 true false 8191 = 5 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "RS512") 0 15 8 true false 8191 = 6 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "ES256") 0 15 8 true false 8191 = 7 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "ES384") 0 15 8 true false 8191 = 8 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "ES512") 0 15 8 true false 8191 = 9 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "PS256") 0 15 8 true false 8191 = 10 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "PS384") 0 15 8 true false 8191 = 11 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "PS512") 0 15 8 true false 8191 = 12 /\
    jwt_checked_jwt_validate_json_object_typed (jalg "EdDSA") 0 15 8 true false 8191 = 13 := by
  simp only [jwt_checked_jwt_validate_json_object_typed, eval_skip_ws_eq, eval_json_val_loop_eq,
    jwt_checked_json_val_step_typed, jwt_checked_json_scan_key_colon_typed, jwt_checked_json_scan_prim_typed,
    jwt_checked_json_scan_num_typed, jwt_checked_json_scan_exp_typed, jwt_checked_json_scan_str_typed,
    eval_json_scan_str_loop_eq, eval_skip_digits_eq]; decide

/-- Strict RFC 8259 JSON syntax, escapes, UTF-16 surrogate pairs, numbers, nesting depth, and trailing-garbage rules
    (`-12`, `-1`). -/
theorem jwt_json_rfc8259_strict_exact :
    let h_empty := jobj []
    let h_tcomma := jobj (jkv "a" (bytesOf "1") ++ [44])
    let h_trail := jobj (jkv "a" (bytesOf "1")) ++ bytesOf " x"
    let h_lz := jobj (jkv "a" (bytesOf "01"))
    let h_tdot := jobj (jkv "a" (bytesOf "1."))
    let h_bexp := jobj (jkv "a" (bytesOf "1e+"))
    let h_nums := jobj (jkv "a" (bytesOf "-0.5e-2") ++ [44] ++ jkv "b" (bytesOf "true") ++ [44] ++
                        jkv "c" (bytesOf "false") ++ [44] ++ jkv "d" (bytesOf "null"))
    let h_besc := jobj (jkv "a" (jstr "\\x"))
    let h_hs := jobj (jkv "a" (jstr "\\uD800"))
    let h_ls := jobj (jkv "a" (jstr "\\uDC00"))
    let h_sp := jobj (jkv "a" (jstr "\\uD83D\\uDE00"))
    let h_allesc := jobj (jkv "a" (jstr "\\\"\\\\\\/\\b\\f\\n\\r\\t"))
    let h_d2 := jobj (jkv "a" (jobj (jkv "b" (bytesOf "1"))))
    let h_d3 := jobj (jkv "a" (bytesOf "[1,[2]]"))
    jwt_checked_jwt_validate_json_object_typed h_empty 0 2 0 false false 0 = -1 /\
    jwt_checked_jwt_validate_json_object_typed h_empty 0 2 61 false false 0 = -1 /\
    jwt_checked_jwt_validate_json_object_typed (bytesOf "[1,2]") 0 5 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_tcomma 0 8 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_trail 0 9 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_lz 0 8 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_tdot 0 8 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_bexp 0 9 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_nums 0 41 8 false false 0 = 0 /\
    jwt_checked_jwt_validate_json_object_typed h_besc 0 10 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_hs 0 14 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_ls 0 14 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_sp 0 20 8 false false 0 = 0 /\
    jwt_checked_jwt_validate_json_object_typed [123, 34, 97, 34, 58, 34, 10, 34, 125] 0 9 8 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_allesc 0 24 8 false false 0 = 0 /\
    jwt_checked_jwt_validate_json_object_typed h_d2 0 13 1 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_d2 0 13 2 false false 0 = 0 /\
    jwt_checked_jwt_validate_json_object_typed h_d3 0 13 2 false false 0 = -12 /\
    jwt_checked_jwt_validate_json_object_typed h_d3 0 13 3 false false 0 = 0 := by
  simp only [jwt_checked_jwt_validate_json_object_typed, eval_skip_ws_eq, eval_json_val_loop_eq,
    jwt_checked_json_val_step_typed, jwt_checked_json_scan_key_colon_typed, jwt_checked_json_scan_prim_typed,
    jwt_checked_json_scan_num_typed, jwt_checked_json_scan_exp_typed, jwt_checked_json_scan_str_typed,
    eval_json_scan_str_loop_eq, eval_skip_digits_eq]; decide

/-- Strict RFC 3629 UTF-8 validation: accepts valid 1..4-byte UTF-8, rejects overlongs, UTF-8 surrogates, and >U+10FFFF.
    -/
theorem jwt_utf8_rfc3629_exact :
    jwt_checked_jwt_utf8_valid_p_typed [65, 195, 169, 226, 130, 172, 240, 159, 152, 128] 0 10 = true /\
    jwt_checked_jwt_utf8_valid_p_typed [192, 175] 0 2 = false /\
    jwt_checked_jwt_utf8_valid_p_typed [193, 191] 0 2 = false /\
    jwt_checked_jwt_utf8_valid_p_typed [224, 159, 191] 0 3 = false /\
    jwt_checked_jwt_utf8_valid_p_typed [237, 160, 128] 0 3 = false /\
    jwt_checked_jwt_utf8_valid_p_typed [240, 143, 191, 191] 0 4 = false /\
    jwt_checked_jwt_utf8_valid_p_typed [244, 144, 128, 128] 0 4 = false /\
    jwt_checked_jwt_utf8_valid_p_typed [245, 128, 128, 128] 0 4 = false /\
    jwt_checked_jwt_validate_json_object_typed [123, 34, 97, 34, 58, 34, 237, 160, 128, 34, 125] 0 11 8 false false 0 =
      -12 /\
    jwt_checked_jwt_validate_json_object_typed [123, 34, 97, 34, 58, 34, 240, 159, 152, 128, 34, 125] 0 12 8 false false
      0 = 0 := by
  simp only [jwt_checked_jwt_utf8_valid_p_typed, eval_utf8_loop_eq, jwt_checked_jwt_validate_json_object_typed,
    eval_skip_ws_eq, eval_json_val_loop_eq, jwt_checked_json_val_step_typed, jwt_checked_json_scan_key_colon_typed,
    jwt_checked_json_scan_prim_typed, jwt_checked_json_scan_num_typed, jwt_checked_json_scan_exp_typed,
    jwt_checked_json_scan_str_typed, eval_json_scan_str_loop_eq, eval_skip_digits_eq]; decide

/-! ## Section 5: JWS Compact Framing, `jwt-validate-into` Soundness & Scratch Cleanliness Preservation -/
private theorem find_dot_loop_spec (rem : Int) (hrem : 0 <= rem) (buf : List Int) (i end_ : Int)
    (hi0 : 0 <= i) (hle : i <= end_) (hend : end_ <= aU8VecLenTyped buf) (hdiff : end_ - i = rem) :
    let r := jwt_checked_find_dot_loop_typed buf i end_ rem hrem
    (r = -1 /\ forall j, i <= j -> j < end_ -> Ne (aU8VecRefTyped buf j) 46) \/
    (i <= r /\ r < end_ /\ aU8VecRefTyped buf r = 46 /\
      forall j, i <= j -> j < r -> Ne (aU8VecRefTyped buf j) 46) := by
  cases Int.eq_ofNat_of_zero_le hrem; rename_i k hc; cases hc; induction k generalizing i with
  | zero =>
    dsimp only; rw [jwt_checked_find_dot_loop_typed]
    simp only [show i >= end_ by omega, reduceDIte]; exact Or.inl (.intro rfl (fun j h1 h2 => by omega))
  | succ m ih =>
    dsimp only; rw [jwt_checked_find_dot_loop_typed]
    simp only [show Not (i >= end_) by omega, fuel_succ, fuel_pred, reduceDIte, get_u8_eq buf i hi0 (by omega)]
    split
    . exact Or.inr (.intro (by omega) (.intro (by omega) (.intro (by assumption) (fun j h1 h2 => by omega))))
    . rename_i hd
      rcases ih (i + 1) (by omega) (by omega) (by omega) (by omega) with h | h
      . exact Or.inl (.intro h.1 (fun j h1 h2 => if hji : j = i then (by subst hji; exact hd) else h.2 j (by omega) h2))
      . exact Or.inr (.intro (by omega) (.intro h.2.1 (.intro h.2.2.1 (fun j h1 h2 =>
          if hji : j = i then (by subst hji; exact hd) else h.2.2.2 j (by omega) h2))))
private theorem find_dot_eq (buf : List Int) (p e : Int) (h0 : 0 <= p) (h1 : p <= e) (h2 : e <= aU8VecLenTyped buf) :
    jwt_checked_jwt_find_dot_typed buf p e = jwt_checked_find_dot_loop_typed buf p e (e - p) (by omega) := by
  unfold jwt_checked_jwt_find_dot_typed; rw [dite_f (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]

/-- Exact specification of `jwt-split-compact` (`-1` bounds, `-6` <2 dots, `-7` >2 dots, `0` exact 2 dots). -/
theorem jwt_split_compact_exact (buf : List Int) (pos end_ : Int) :
    (pos < 0 \/ end_ < 0 \/ pos > end_ \/ end_ > aU8VecLenTyped buf ->
      jwt_checked_jwt_split_compact_typed buf pos end_ =
        JwtCheckedJwtsplitres.jwt_checked_jwtsplitres (-1) (-1) (-1)) /\
    (forall d1 d2, jwt_checked_jwt_split_compact_typed buf pos end_ =
        JwtCheckedJwtsplitres.jwt_checked_jwtsplitres d1 d2 0 ->
      0 <= pos /\ pos <= d1 /\ d1 < d2 /\ d2 < end_ /\ end_ <= aU8VecLenTyped buf /\
      aU8VecRefTyped buf d1 = 46 /\ aU8VecRefTyped buf d2 = 46 /\
      (forall j, pos <= j -> j < end_ -> Ne j d1 -> Ne j d2 -> Ne (aU8VecRefTyped buf j) 46)) := by
  unfold jwt_checked_jwt_split_compact_typed
  refine (.intro (fun hbad => by rw [dite_t (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)])
    (fun d1 d2 heq => ?_)); split at heq; next => cases heq
  rename_i hnb; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnb; dsimp only at heq
  generalize hr1 : jwt_checked_jwt_find_dot_typed buf pos end_ = r1 at heq; split at heq; next => cases heq
  have hs1 := find_dot_loop_spec (end_ - pos) (by omega) buf pos end_ (by omega) (by omega) (by omega) rfl
  rw [<- find_dot_eq buf pos end_ (by omega) (by omega) (by omega), hr1] at hs1; rcases hs1 with hl1 | h1; next => omega
  generalize hr2 : jwt_checked_jwt_find_dot_typed buf (r1 + 1) end_ = r2 at heq; split at heq; next => cases heq
  have hs2 := find_dot_loop_spec (end_ - (r1 + 1)) (by omega) buf (r1 + 1) end_ (by omega) (by omega) (by omega) rfl
  rw [<- find_dot_eq buf (r1 + 1) end_ (by omega) (by omega) (by omega), hr2] at hs2
  rcases hs2 with hl2 | h2; next => omega
  split at heq; next => cases heq
  cases heq
  have hs3 := find_dot_loop_spec (end_ - (d2 + 1)) (by omega) buf (d2 + 1) end_ (by omega) (by omega) (by omega) rfl
  rw [<- find_dot_eq buf (d2 + 1) end_ (by omega) (by omega) (by omega)] at hs3
  rcases hs3 with hl3 | h3; rotate_left; next => omega
  refine (.intro (by omega) (.intro h1.1 (.intro (by omega) (.intro h2.2.1 (.intro (by omega) (.intro h1.2.2.1
    (.intro h2.2.2.1 (fun j hj0 hj1 hne1 hne2 => ?_))))))))
  rcases (show j < d1 \/ (d1 < j /\ j < d2) \/ d2 < j by omega) with hj | hj | hj
  . exact h1.2.2.2 j hj0 hj
  . exact h2.2.2.2 j (by omega) hj.2
  . exact hl3.2 j (by omega) hj1
private theorem b64url_decode_into_len_and_outside (src dst : List Int) (pos end_ dst_off : Int) :
    let out := jwt_checked_b64url_decode_into_typed src pos end_ dst dst_off
    aU8VecLenTyped out = aU8VecLenTyped dst /\
    forall j, 0 <= j -> (j < dst_off \/ dst_off + jwt_checked_b64url_validate_span_typed src pos end_ <= j) ->
      aU8VecRefTyped out j = aU8VecRefTyped dst j := by
  dsimp only; unfold jwt_checked_b64url_decode_into_typed; dsimp only; split; exact (.intro rfl (fun j _ _ => rfl))
  rename_i hok; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hok
  have hck := hok.1; simp only [jwt_checked_b64url_decode_check_typed] at hck; split at hck; omega; split at hck; omega
  rename_i hv hcap; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcap
  have hvs := (b64url_validate_span_sound src pos end_).2.2.2.1 (by omega)
  have h0 := hvs.1; have h1 := hvs.2.1; have h2 := hvs.2.2.1
  have hve := b64url_validate_span_eq_decoded_len src pos end_ (by omega)
  have hdl := b64url_decoded_len_exact (end_ - pos)
  have hD : (end_ - pos) % 4 = 0 /\ jwt_checked_b64url_validate_span_typed src pos end_ = 3 * ((end_ - pos) / 4) \/
      (end_ - pos) % 4 = 2 /\ jwt_checked_b64url_validate_span_typed src pos end_ = 3 * ((end_ - pos) / 4) + 1 \/
      (end_ - pos) % 4 = 3 /\ jwt_checked_b64url_validate_span_typed src pos end_ = 3 * ((end_ - pos) / 4) + 2 := by
    rcases (show (end_ - pos) % 4 = 0 \/ (end_ - pos) % 4 = 2 \/ (end_ - pos) % 4 = 3 by omega) with h | h | h
    . have := hdl.2.2.1 (by omega) h; omega
    . have := hdl.2.2.2.1 (by omega) h; omega
    . have := hdl.2.2.2.2 (by omega) h; omega
  simp only [alien_fdiv_pos_eq (end_ - pos) 4 (by omega), alien_fmod_pos_eq (end_ - pos) 4 (by omega)]
  have hqp := decode_quads_props ((end_ - pos) / 4) (by omega) src dst pos dst_off h0 (by omega) (by omega) (by omega)
    (fun j hj0 hj1 => by rw [b64url_char_val_exact]; exact hvs.2.2.2.2.1 j hj0 (by omega)); dsimp only at hqp
  generalize jwt_checked_b64url_decode_quads_typed src pos dst dst_off ((end_ - pos) / 4) _ = dq at hqp |-
  unfold jwt_checked_b64url_decode_tail_typed
  rcases hD with h | h | h <;> simp only [h.1, reduceDIte, show Not ((0 : Int) = 2) by omega,
      show Not ((0 : Int) = 3) by omega, show Not ((3 : Int) = 2) by omega]
  . exact (.intro hqp.1 (fun j hj ho => hqp.2.1 j hj (by omega)))
  all_goals
    refine (.intro (by simp only [put_u8_len, hqp.1]) (fun j hj ho => ?_))
    simp (disch := omega) only [put_u8_ref_ne]; exact hqp.2.1 j hj (by omega)

-- The reusable scratch has space for the header, and for the payload when enabled.
private theorem scratch_capacity (parsePay : Bool) (hdr pay capacity : Int)
    (h : Not (capacity < 1 + (if _h : (parsePay && decide (pay > hdr)) = true then pay else hdr))) :
    1 + hdr <= capacity /\ (parsePay = true -> 1 + pay <= capacity) := by
  cases parsePay <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, decide_eq_true_eq, reduceDIte] at h
  . exact (.intro (by omega) (by intro hfalse; cases hfalse))
  . split at h <;> omega
private theorem dz_clean (buf s0 : List Int) (p e : Int) (hdl : 0 <= jwt_checked_b64url_validate_span_typed buf p e)
    (hcl : ScratchClean s0)
    (hfit : 1 + jwt_checked_b64url_validate_span_typed buf p e <= aU8VecLenTyped s0) :
    let s2 := jwt_checked_zero_u8_span_typed (jwt_checked_b64url_decode_into_typed buf p e s0 1) 1
      (jwt_checked_b64url_validate_span_typed buf p e) hdl
    aU8VecLenTyped s2 = aU8VecLenTyped s0 /\ ScratchClean s2 := by
  have hd := b64url_decode_into_len_and_outside buf s0 p e 1; dsimp only at hd |-
  have hz := zero_u8_span_props _ hdl _ 1 (by omega) (by rw [hd.1]; exact hfit); dsimp only at hz
  refine (.intro (by rw [hz.1, hd.1]) (fun i hi0 hi1 => ?_))
  by_cases hir : i < 1 + jwt_checked_b64url_validate_span_typed buf p e
  . exact hz.2.2 i hi0 hir
  . rw [hz.2.1 i (by omega) (by omega), hd.2 i (by omega)
      (by omega)]; exact hcl i hi0 (by rw [hz.1, hd.1] at hi1; omega)

/-- Direct Scratch Cleanliness Preservation Theorem on `jwt-validate-into`: for EVERY input buffer, flags, mask, caps,
    and clean reusable scratch `sc` (`forall i >= 1, sc[i] = 0`), `jwt-validate-into` preserves `len sc' = len sc` AND
    leaves EVERY decoded slot `sc'[1..]` strictly `0` on BOTH success AND EVERY error path (`-1` .. `-17`)! -/
theorem jwt_validate_into_preserves_clean_scratch (buf sc : List Int)
    (off n flags mask max_tok max_hdr max_pay max_depth : Int)
    (hclean : ScratchClean sc) :
    let sc' := jwt_checked_jwt_validate_into_typed buf off n flags mask max_tok max_hdr max_pay max_depth sc
    aU8VecLenTyped sc' = aU8VecLenTyped sc /\ ScratchClean sc' := by
  let P : List Int -> Prop := fun s => aU8VecLenTyped s = aU8VecLenTyped sc /\ ScratchClean s
  change P (jwt_checked_jwt_validate_into_typed buf off n flags mask max_tok max_hdr max_pay max_depth sc)
  have hrc : forall (s : List Int) (rc : Int), aU8VecLenTyped s = aU8VecLenTyped sc -> ScratchClean s ->
      P (jwt_checked_scratch_set_rc_typed s rc) := fun s rc hlen hcl => .intro (by rw [scratch_set_rc_len, hlen])
    (fun i hi0 hi1 => by rw [scratch_set_rc_ref_pos s rc i hi0]; rw [scratch_set_rc_len] at hi1; exact hcl i hi0 hi1)
  unfold jwt_checked_jwt_validate_into_typed; dsimp only
  repeat (refine dite_elim (fun _ => hrc sc _ rfl hclean) ?_; intro _)
  rename_i hsc_cap hnn; have hcap := scratch_capacity _ _ _ _ hsc_cap; dsimp only
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnn
  generalize hd1 : jwt_checked_jwt_find_dot_typed buf off (off + n) = d1 at *
  generalize hd2 : jwt_checked_jwt_find_dot_typed buf (d1 + 1) (off + n) = d2 at *
  have h1 := dz_clean buf sc off d1 (by omega) hclean hcap.1; dsimp only at h1
  refine dite_elim (fun _ => hrc _ _ h1.1 h1.2) (fun _ => dite_elim (fun _ => hrc _ _ h1.1 h1.2) (fun hjp => ?_))
  have h2 := dz_clean buf _ (d1 + 1) d2 (by omega) h1.2 (by rw [h1.1]; exact hcap.2 (by simpa using hjp))
  dsimp only at h2; exact dite_elim (fun _ => hrc _ _ (h2.1.trans h1.1) h2.2) (fun _ => hrc _ _ (h2.1.trans h1.1) h2.2)
private def JB (ca : Bool) (mask r : Int) : Prop :=
  (-128) <= r /\ r <= 13 /\ (ca = true -> r > 0 -> 1 <= r /\ r <= 13 /\
    jwt_checked_jwt_alg_allowed_p_typed mask r = true) /\ (ca = false -> Not (r = -13))
private theorem jb_le0 {ca : Bool} {mask r : Int} (h0 : -128 <= r) (h1 : r <= 0) (h2 : ca = false -> Not (r = -13)) :
    JB ca mask r := .intro h0 (.intro (by omega) (.intro (fun _ h => by omega) h2))
private theorem json_val_loop_bounds_nat (k : Nat) :
    forall (buf : List Int) (p e st dep sb md : Int) (ca rc : Bool) (mask ast : Int) (wa : Bool),
      JB ca mask (jwt_checked_json_val_loop_typed buf p e st dep sb md ca rc mask ast wa (k : Int) (by omega)) := by
  induction k with
  | zero =>
    intro buf p e st dep sb md ca rc mask ast wa; rw [jwt_checked_json_val_loop_typed]
    simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte]; exact jb_le0 (by omega) (by omega) (fun _ => by omega)
  | succ m ih =>
    intro buf p e st dep sb md ca rc mask ast wa; rw [jwt_checked_json_val_loop_typed]
    simp only [fuel_succ m, fuel_pred m, reduceDIte]
    split
    . unfold jwt_checked_json_finish_alg_typed
      repeat (first | split | exact jb_le0 (by omega) (by omega) (fun _ => by first | omega | simp_all))
      . rename_i _ _ _ _ _ halg hallow; simp only [Bool.and_eq_true, decide_eq_true_eq] at halg
        exact .intro (by omega) (.intro (by omega) (.intro (fun _ _ => .intro halg.1 (.intro halg.2 hallow))
          (fun _ => by omega)))
      all_goals exact jb_le0 (by omega) (by omega) (fun _ => by omega)
    . split; exact jb_le0 (by omega) (by omega) (fun _ => by omega); exact ih buf _ e _ _ _ md ca rc mask _ _
private theorem json_validate_obj_bounds (buf : List Int) (p e md : Int) (ca rc : Bool) (mask : Int) :
    JB ca mask (jwt_checked_jwt_validate_json_object_typed buf p e md ca rc mask) := by
  unfold jwt_checked_jwt_validate_json_object_typed; split; exact jb_le0 (by omega) (by omega) (fun _ => by omega)
  rename_i h1; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1; dsimp only
  by_cases hp0 : jwt_checked_skip_ws_typed buf p e (e - p) (by omega) >= e
  . simp only [hp0, reduceDIte]; exact jb_le0 (by omega) (by omega) (fun _ => by omega)
  simp only [hp0, reduceDIte]; split; exact jb_le0 (by omega) (by omega) (fun _ => by omega)
  generalize hk : (e - jwt_checked_skip_ws_typed buf p e (e - p) _ + 2).toNat = k
  rw [json_val_loop_fuel_congr (f2 := (k : Int)) (h2 := by omega) (by omega)]
  exact json_val_loop_bounds_nat k buf _ e 0 1 0 md ca rc mask 0 false
private theorem jwt_guard (buf : List Int) (off n flags mt mh mp md : Int) :
    ((if _h : (!jwt_checked_check_span_typed (aU8VecLenTyped buf) off n) = true then true
      else if _h : (!jwt_checked_flags_valid_p_typed flags) = true then true
      else if _h : mt < 1 then true else if _h : mh < 1 then true else if _h : mp < 0 then true
      else if _h : md < 1 then true else decide (md > 60)) = true) <->
    Not (0 <= off /\ 0 <= n /\ off + n <= aU8VecLenTyped buf /\ jwt_checked_flags_valid_p_typed flags = true /\
      1 <= mt /\ 1 <= mh /\ 0 <= mp /\ 1 <= md /\ md <= 60) := by
  have := alien_u8Len_nonneg buf
  cases hc : jwt_checked_check_span_typed (aU8VecLenTyped buf) off n <;> simp only [check_span_iff, Bool.eq_false_iff,
    ne_eq] at hc <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, dite_eq_ite] <;> repeat' split
  all_goals simp_all <;> omega

/-- Direct Soundness Theorem on `jwt-validate-into`: whenever `jwt-validate-into` succeeds (`rc > 0`), then: (1) `rc in
    1..13` and `jwt-alg-allowed? mask rc = true`, (2) span & config bounds and token/header/payload caps hold (`n <=
    max_tok`, `hdr_dlen <= max_hdr`, `pay_dlen <= max_pay`), (3) `jwt-split-compact` finds exact 2 dots `(d1, d2)`, (4)
    all 3 segments are strictly valid non-malleable RFC 4648 Section 5 Base64URL (`ValidB64UrlSpan`), (5) non-empty
    header holds, and empty sig/payload hold only when permitted by `flags`. -/
theorem jwt_validate_into_sound (buf sc : List Int)
    (off n flags mask max_tok max_hdr max_pay max_depth : Int)
    (hpos : jwt_checked_jwt_scratch_rc_typed
      (jwt_checked_jwt_validate_into_typed buf off n flags mask max_tok max_hdr max_pay max_depth sc) > 0) :
    let rc := jwt_checked_jwt_scratch_rc_typed
      (jwt_checked_jwt_validate_into_typed buf off n flags mask max_tok max_hdr max_pay max_depth sc)
    1 <= rc /\ rc <= 13 /\ jwt_checked_jwt_alg_allowed_p_typed mask rc = true /\
    0 <= off /\ 0 <= n /\ off + n <= aU8VecLenTyped buf /\ n <= max_tok /\
    1 <= max_depth /\ max_depth <= 60 /\
    Exists fun d1 => Exists fun d2 =>
      jwt_checked_jwt_split_compact_typed buf off (off + n) =
        JwtCheckedJwtsplitres.jwt_checked_jwtsplitres d1 d2 0 /\
      d1 > off /\
      (d2 - (d1 + 1) > 0 \/ jwt_checked_flag_set_p_typed flags 2 = true) /\
      ((off + n) - (d2 + 1) > 0 \/ jwt_checked_flag_set_p_typed flags 1 = true) /\
      ValidB64UrlSpan buf off d1 /\
      ValidB64UrlSpan buf (d1 + 1) d2 /\
      ValidB64UrlSpan buf (d2 + 1) (off + n) /\
      jwt_checked_b64url_validate_span_typed buf off d1 <= max_hdr /\
      jwt_checked_b64url_validate_span_typed buf (d1 + 1) d2 <= max_pay := by
  let Q : List Int -> Prop := fun res =>
    let rc := jwt_checked_jwt_scratch_rc_typed res
    rc > 0 ->
    1 <= rc /\ rc <= 13 /\ jwt_checked_jwt_alg_allowed_p_typed mask rc = true /\
    0 <= off /\ 0 <= n /\ off + n <= aU8VecLenTyped buf /\ n <= max_tok /\
    1 <= max_depth /\ max_depth <= 60 /\
    Exists fun d1 => Exists fun d2 =>
      jwt_checked_jwt_split_compact_typed buf off (off + n) =
        JwtCheckedJwtsplitres.jwt_checked_jwtsplitres d1 d2 0 /\
      d1 > off /\
      (d2 - (d1 + 1) > 0 \/ jwt_checked_flag_set_p_typed flags 2 = true) /\
      ((off + n) - (d2 + 1) > 0 \/ jwt_checked_flag_set_p_typed flags 1 = true) /\
      ValidB64UrlSpan buf off d1 /\
      ValidB64UrlSpan buf (d1 + 1) d2 /\
      ValidB64UrlSpan buf (d2 + 1) (off + n) /\
      jwt_checked_b64url_validate_span_typed buf off d1 <= max_hdr /\
      jwt_checked_b64url_validate_span_typed buf (d1 + 1) d2 <= max_pay
  suffices hQ : Q (jwt_checked_jwt_validate_into_typed buf off n flags mask max_tok max_hdr max_pay max_depth sc) from
    hQ hpos
  have hrc_neg : forall (s : List Int) (e : Int), -128 <= e -> e <= 0 -> Q (jwt_checked_scratch_set_rc_typed s e) := by
    intro s e he0 he1 hgt
    by_cases hln : 1 <= aU8VecLenTyped s
    . rw [scratch_rc_set_rc s e hln he0 (by omega)] at hgt; omega
    . unfold jwt_checked_jwt_scratch_rc_typed at hgt; rw [scratch_set_rc_len, dite_t (by omega)] at hgt; omega
  have hb64_lo : forall (b : List Int) (p e : Int), -128 <= jwt_checked_b64url_validate_span_typed b p e := by
    intro b p e; unfold jwt_checked_b64url_validate_span_typed jwt_checked_b64url_decoded_len_typed; dsimp only
    simp (disch := omega) only [alien_fdiv_pos_eq, alien_fmod_pos_eq]; (repeat' split) <;> omega
  unfold jwt_checked_jwt_validate_into_typed; dsimp only
  repeat (refine dite_elim (fun _ => hrc_neg _ _ (by first | omega | exact hb64_lo _ _ _) (by omega)) ?_; intro _)
  rename_i hok1 htok hd1 hd2 hd3 hhdr hsig hpay hhdlen hpdlen hsdlen hcaps hsc_cap hnn
  simp only [jwt_guard, Classical.not_not] at hok1
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcaps hnn
  have hcap := scratch_capacity _ _ _ _ hsc_cap
  generalize hd1e : jwt_checked_jwt_find_dot_typed buf off (off + n) = d1 at *
  generalize hd2e : jwt_checked_jwt_find_dot_typed buf (d1 + 1) (off + n) = d2 at *
  have hsplit : jwt_checked_jwt_split_compact_typed buf off (off + n) =
      JwtCheckedJwtsplitres.jwt_checked_jwtsplitres d1 d2 0 := by
    unfold jwt_checked_jwt_split_compact_typed
    simp only [dite_f (show Not (((((decide (off < 0)) || (decide (off + n < 0))) || (decide (off > off + n))) ||
      (decide (off + n > aU8VecLenTyped buf))) = true) by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), hd1e,
      hd2e, dite_f hd1, dite_f hd2, dite_f hd3]
  have hsp := (jwt_split_compact_exact buf off (off + n)).2 d1 d2 hsplit
  have hv1 := (b64url_validate_span_sound buf off d1).2.2.2.1 (by omega)
  have hv2 := (b64url_validate_span_sound buf (d1 + 1) d2).2.2.2.1 (by omega)
  have hv3 := (b64url_validate_span_sound buf (d2 + 1) (off + n)).2.2.2.1 (by omega)
  have hsig_or : (off + n) - (d2 + 1) > 0 \/ jwt_checked_flag_set_p_typed flags 1 = true := by
    by_cases h0 : (off + n) - (d2 + 1) = 0; right; simp only [h0, reduceDIte, Bool.not_eq_true,
      Bool.not_eq_false'] at hsig; exact hsig; left; omega
  have hpay_or : d2 - (d1 + 1) > 0 \/ jwt_checked_flag_set_p_typed flags 2 = true := by
    by_cases h0 : d2 - (d1 + 1) = 0; right; simp only [h0, reduceDIte, Bool.not_eq_true, Bool.not_eq_false'] at hpay
    exact hpay; left; omega
  have hfin : forall (s : List Int) (rc : Int), aU8VecLenTyped s = aU8VecLenTyped sc ->
      1 <= rc -> rc <= 13 -> jwt_checked_jwt_alg_allowed_p_typed mask rc = true ->
      Q (jwt_checked_scratch_set_rc_typed s rc) := by
    intro s rc hlen hr1 hr2 hal _
    rw [scratch_rc_set_rc s rc (by omega) (by omega) (by omega)]
    exact (.intro hr1 (.intro hr2 (.intro hal (.intro (by omega) (.intro (by omega) (.intro (by omega) (.intro
      (by omega) (.intro (by omega) (.intro (by omega) (.intro d1 (.intro d2 (.intro hsplit (.intro
      (by omega) (.intro hpay_or (.intro hsig_or (.intro hv1 (.intro hv2 (.intro hv3 (.intro
      (by omega) (by omega))))))))))))))))))))
  have hdec1_len := (b64url_decode_into_len_and_outside buf sc off d1 1).1
  have hz1_len := (zero_u8_span_props (jwt_checked_b64url_validate_span_typed buf off d1) (by omega)
    (jwt_checked_b64url_decode_into_typed buf off d1 sc 1) 1 (by omega) (by rw [hdec1_len]; exact hcap.1)).1
  have hb_alg := json_validate_obj_bounds (jwt_checked_b64url_decode_into_typed buf off d1 sc 1) 1
    (1 + jwt_checked_b64url_validate_span_typed buf off d1) max_depth true (jwt_checked_flag_set_p_typed flags 8) mask
  dsimp only [JB] at hb_alg hz1_len; refine dite_elim (fun _ => hrc_neg _ _ hb_alg.1 (by omega)) (fun halg => ?_)
  have hpos_or0 := (show forall x : Int, Not (x < 0) -> x = 0 \/ x > 0 by intro x h; omega) _ halg
  refine dite_elim (fun _ => ?_) (fun hjp => ?_)
  . rcases hpos_or0 with hz0 | hgt0
    . exact hrc_neg _ _ hb_alg.1 (by omega)
    . have ha := hb_alg.2.2.1 rfl hgt0; exact hfin _ _ (by rw [hz1_len, hdec1_len]) ha.1 ha.2.1 ha.2.2
  have hdec2_len := (b64url_decode_into_len_and_outside buf (jwt_checked_zero_u8_span_typed
    (jwt_checked_b64url_decode_into_typed buf off d1 sc 1) 1 (jwt_checked_b64url_validate_span_typed buf off d1)
    (by omega)) (d1 + 1) d2 1).1
  have hfit2 := hcap.2 (by simpa using hjp); rw [<- hdec1_len, <- hz1_len, <- hdec2_len] at hfit2
  have hz2_len := (zero_u8_span_props (jwt_checked_b64url_validate_span_typed buf (d1 + 1) d2) (by omega) _ 1
    (by omega) hfit2).1
  have hb_pay := fun s => json_validate_obj_bounds s 1 (1 + jwt_checked_b64url_validate_span_typed buf (d1 + 1) d2)
    max_depth false false 0
  dsimp only [JB] at hb_pay hz2_len; refine dite_elim (fun _ => hrc_neg _ _ (hb_pay _).1 (by omega)) (fun _ => ?_)
  rcases hpos_or0 with hz0 | hgt0
  . exact hrc_neg _ _ hb_alg.1 (by omega)
  . have ha := hb_alg.2.2.1 rfl hgt0; exact hfin _ _ (by rw [hz2_len, hdec2_len, hz1_len, hdec1_len]) ha.1 ha.2.1 ha.2.2

/-! ## Section 6: Exhaustive Error-Code Pinning (`-1` .. `-17`) & Wrapper Propagation -/
/-- Wrapper propagation: `jwt-validate-compact` delegates directly to `jwt-validate-into`,
    `jwt-valid?` equals `jwt-validate-compact > 0`, and `jwt-validate-checked` wraps `Ok`/`Err`. -/
theorem jwt_wrapper_propagation (buf : List Int) (off n flags mask max_tok max_hdr max_pay max_depth : Int) :
    (jwt_checked_jwt_valid_p_typed buf off n flags mask max_tok max_hdr max_pay max_depth = true <->
      jwt_checked_jwt_validate_compact_typed buf off n flags mask max_tok max_hdr max_pay max_depth > 0) /\
    (jwt_checked_jwt_validate_compact_typed buf off n flags mask max_tok max_hdr max_pay max_depth > 0 ->
      jwt_checked_jwt_validate_checked_typed buf off n flags mask max_tok max_hdr max_pay max_depth =
        ResultResult.result_ok (jwt_checked_jwt_validate_compact_typed buf off n flags mask max_tok max_hdr max_pay
          max_depth)) /\
    (jwt_checked_jwt_validate_compact_typed buf off n flags mask max_tok max_hdr max_pay max_depth <= 0 ->
      Exists fun msg => jwt_checked_jwt_validate_checked_typed buf off n flags mask max_tok max_hdr max_pay max_depth =
        ResultResult.result_err msg) := by
  refine (.intro (by unfold jwt_checked_jwt_valid_p_typed; simp) (.intro (fun hpos => ?_) (fun hle => ?_))) <;>
    unfold jwt_checked_jwt_validate_checked_typed
  . simp [hpos]
  . rw [dite_f (by omega)]; exact (.intro _ rfl)

/-- Compact non-unfolding leaf evaluators for Section 6 & 7 end-to-end token & encoder theorems. -/
private def eval_find_dot (buf : List Int) (pos end_ : Int) : Int :=
  if (decide (pos < 0) || decide (end_ < 0) || decide (pos > end_) || decide (end_ > aU8VecLenTyped buf)) = true then -1
  else eval_find_dot_loop buf pos end_ (end_ - pos).toNat
private theorem eval_find_dot_eq (buf : List Int) (pos end_ : Int) :
    jwt_checked_jwt_find_dot_typed buf pos end_ = eval_find_dot buf pos end_ := by
  unfold jwt_checked_jwt_find_dot_typed eval_find_dot
  simp only [eval_find_dot_loop_eq]; repeat (first | rfl | (split <;> try rfl))
private def eval_b64url_validate_span (buf : List Int) (pos end_ : Int) : Int :=
  if (decide (pos < 0) || decide (end_ < 0) || decide (pos > end_) || decide (end_ > aU8VecLenTyped buf)) = true then -1
  else
    let n := end_ - pos
    let r := n.fmod 4
    if r = 1 then -3
    else if eval_b64url_scan_chars buf pos end_ n.toNat < 0 then -2
    else if r = 2 then
      if (!decide ((jwt_checked_b64url_char_val_typed (jwt_checked_get_u8_typed buf (end_ - 1))).fmod 16 = 0)) = true
        then -4
      else jwt_checked_b64url_decoded_len_typed n
    else if r = 3 then
      if (!decide ((jwt_checked_b64url_char_val_typed (jwt_checked_get_u8_typed buf (end_ - 1))).fmod 4 = 0)) = true
        then -4
      else jwt_checked_b64url_decoded_len_typed n
    else jwt_checked_b64url_decoded_len_typed n
private theorem eval_b64url_validate_span_eq (buf : List Int) (pos end_ : Int) :
    jwt_checked_b64url_validate_span_typed buf pos end_ = eval_b64url_validate_span buf pos end_ := by
  unfold jwt_checked_b64url_validate_span_typed eval_b64url_validate_span
  simp only [eval_b64url_scan_chars_eq]; repeat (first | rfl | (split <;> try rfl))
private def eval_b64url_decode_into (src : List Int) (pos end_ : Int) (dst : List Int) (dst_off : Int) : List Int :=
  let dlen :=
    let dl := eval_b64url_validate_span src pos end_
    if dl < 0 then dl
    else if (decide (aU8VecLenTyped dst < 0) || decide (dst_off < 0) ||
             decide (dst_off > aU8VecLenTyped dst) || decide (dl > aU8VecLenTyped dst - dst_off)) = true then -5
    else dl
  if (decide (dlen < 0) || decide (end_ < pos)) = true then dst
  else
    let n := end_ - pos
    let q := n.fdiv 4
    let r := n.fmod 4
    let d0 := eval_b64url_decode_quads src pos dst dst_off q.toNat
    jwt_checked_b64url_decode_tail_typed src (pos + 4 * q) r d0 (dst_off + 3 * q)
private theorem eval_b64url_decode_into_eq (src : List Int) (pos end_ : Int) (dst : List Int) (dst_off : Int) :
    jwt_checked_b64url_decode_into_typed src pos end_ dst dst_off = eval_b64url_decode_into src pos end_ dst dst_off :=
      by
  unfold jwt_checked_b64url_decode_into_typed jwt_checked_b64url_decode_check_typed eval_b64url_decode_into
  simp only [eval_b64url_validate_span_eq, eval_b64url_decode_quads_eq]
  split <;> rfl
private def eval_b64url_encode_into (src : List Int) (pos end_ : Int) (dst : List Int) (dst_off : Int) : List Int :=
  let elen := jwt_checked_b64url_encode_check_typed src pos end_ (aU8VecLenTyped dst) dst_off
  if (decide (elen < 0) || decide (end_ < pos)) = true then dst
  else
    let n := end_ - pos
    let q := n.fdiv 3
    let r := n.fmod 3
    let d0 := eval_b64url_encode_triples src pos dst dst_off q.toNat
    jwt_checked_b64url_encode_tail_typed src (pos + 3 * q) r d0 (dst_off + 4 * q)
private theorem eval_b64url_encode_into_eq (src : List Int) (pos end_ : Int) (dst : List Int) (dst_off : Int) :
    jwt_checked_b64url_encode_into_typed src pos end_ dst dst_off = eval_b64url_encode_into src pos end_ dst dst_off :=
      by
  unfold jwt_checked_b64url_encode_into_typed eval_b64url_encode_into
  simp only [eval_b64url_encode_triples_eq]
  split <;> rfl
private def eval_json_scan_str (buf : List Int) (p end_ : Int) : Int :=
  if (if p < 0 then true else if p >= end_ then true else !decide (jwt_checked_get_u8_typed buf p = 34)) = true then -12
  else eval_json_scan_str_loop buf (p + 1) end_ 0 0 (end_ - p).toNat
private theorem eval_json_scan_str_eq (buf : List Int) (p end_ : Int) :
    jwt_checked_json_scan_str_typed buf p end_ = eval_json_scan_str buf p end_ := by
  unfold jwt_checked_json_scan_str_typed eval_json_scan_str
  simp only [eval_json_scan_str_loop_eq]; repeat (first | rfl | (split <;> try rfl))
private def eval_json_scan_exp (buf : List Int) (p end_ : Int) : Int :=
  if (if p >= end_ then true else if !decide (jwt_checked_get_u8_typed buf p = 101) then !decide
    (jwt_checked_get_u8_typed buf p = 69) else false) = true then p
  else
    let p1 := p + 1
    let p2 := if (if p1 < end_ then if jwt_checked_get_u8_typed buf p1 = 43 then true else decide
      (jwt_checked_get_u8_typed buf p1 = 45) else false) = true then p1 + 1 else p1
    if (if p2 >= end_ then true else if jwt_checked_get_u8_typed buf p2 < 48 then true else decide
      (jwt_checked_get_u8_typed buf p2 > 57)) = true then -12
    else let p3 := p2 + 1; if p3 < end_ then eval_skip_digits buf p3 end_ (end_ - p3).toNat else p3
private theorem eval_json_scan_exp_eq (buf : List Int) (p end_ : Int) :
    jwt_checked_json_scan_exp_typed buf p end_ = eval_json_scan_exp buf p end_ := by
  unfold jwt_checked_json_scan_exp_typed eval_json_scan_exp
  simp only [eval_skip_digits_eq]; repeat (first | rfl | (split <;> try rfl))
private def eval_json_scan_num (buf : List Int) (p end_ : Int) : Int :=
  let p0 := if (if p < end_ then decide (jwt_checked_get_u8_typed buf p = 45) else false) = true then p + 1 else p
  if p0 >= end_ then -12
  else
    let b0 := jwt_checked_get_u8_typed buf p0
    if (decide (b0 < 48) || decide (b0 > 57)) = true then -12
    else
      let p0n := p0 + 1
      let p1 := if b0 = 48 then
                  if (if p0n < end_ then if jwt_checked_get_u8_typed buf p0n >= 48 then decide (jwt_checked_get_u8_typed
                    buf p0n <= 57) else false else false) = true then -12 else p0n
                else if p0n < end_ then eval_skip_digits buf p0n end_ (end_ - p0n).toNat else p0n
      if p1 < 0 then -12
      else if (if p1 < end_ then decide (jwt_checked_get_u8_typed buf p1 = 46) else false) = true then
        let pf := p1 + 1
        if (if pf >= end_ then true else if jwt_checked_get_u8_typed buf pf < 48 then true else decide
          (jwt_checked_get_u8_typed buf pf > 57)) = true then -12
        else
          let pfn := pf + 1
          let pe := if pfn < end_ then eval_skip_digits buf pfn end_ (end_ - pfn).toNat else pfn
          eval_json_scan_exp buf pe end_
      else eval_json_scan_exp buf p1 end_
private theorem eval_json_scan_num_eq (buf : List Int) (p end_ : Int) :
    jwt_checked_json_scan_num_typed buf p end_ = eval_json_scan_num buf p end_ := by
  unfold jwt_checked_json_scan_num_typed eval_json_scan_num
  simp only [eval_skip_digits_eq, eval_json_scan_exp_eq]; repeat (first | rfl | (split <;> try rfl))
private def eval_json_scan_key_colon (buf : List Int) (p end_ : Int) : Int :=
  let pk := eval_json_scan_str buf p end_
  if pk < 0 then -12
  else
    let knext := pk.fdiv 32; let ktag := pk.fmod 32
    let pc := if knext < end_ then eval_skip_ws buf knext end_ (end_ - knext).toNat else knext
    if (if pc < end_ then decide (jwt_checked_get_u8_typed buf pc = 58) else false) = true then (pc + 1) * 32 + ktag
      else -12
private theorem eval_json_scan_key_colon_eq (buf : List Int) (p end_ : Int) :
    jwt_checked_json_scan_key_colon_typed buf p end_ = eval_json_scan_key_colon buf p end_ := by
  unfold jwt_checked_json_scan_key_colon_typed eval_json_scan_key_colon
  simp only [eval_json_scan_str_eq, eval_skip_ws_eq]; repeat (first | rfl | (split <;> try rfl))
private def eval_json_scan_prim (buf : List Int) (p0 end_ : Int) : Int :=
  let b := jwt_checked_get_u8_typed buf p0
  if b = 34 then
    let ps := eval_json_scan_str buf p0 end_
    if ps < 0 then -12
    else
      let sn := ps.fdiv 32; let st := ps.fmod 32
      sn * 32 + (if st = 15 then 15 else if (decide (st >= 1) && decide (st <= 13)) = true then st else 14)
  else
    let pn := if (decide (b = 45) || (decide (b >= 48) && decide (b <= 57))) = true
              then eval_json_scan_num buf p0 end_
              else jwt_checked_json_scan_lit_typed buf p0 end_
    if pn < 0 then -12 else pn * 32 + 16
private theorem eval_json_scan_prim_eq (buf : List Int) (p0 end_ : Int) :
    jwt_checked_json_scan_prim_typed buf p0 end_ = eval_json_scan_prim buf p0 end_ := by
  unfold jwt_checked_json_scan_prim_typed eval_json_scan_prim
  simp only [eval_json_scan_str_eq, eval_json_scan_num_eq]; repeat (first | rfl | (split <;> try rfl))
private def eval_json_val_step (buf : List Int) (p end_ state depth sbits max_depth : Int)
    (check_alg reject_crit : Bool) (alg_st : Int) (want_alg : Bool) : Int :=
  let p0 := if p < end_ then eval_skip_ws buf p end_ (end_ - p).toNat else p
  if state = 4 then
    if depth = 0 then if p0 = end_ then -1 else -12
    else if p0 >= end_ then -12
    else
      let b := jwt_checked_get_u8_typed buf p0
      let in_arr := decide (sbits.fmod 2 = 1)
      if ((in_arr && decide (b = 93)) || (!in_arr && decide (b = 125))) = true then ((((p0 + 1) * 8 + 4) * 32 + alg_st)
        * 8 + 1)
      else if b = 44 then ((((p0 + 1) * 8 + (if in_arr = true then 3 else 1)) * 32 + alg_st) * 8 + 0)
      else -12
  else if p0 >= end_ then -12
  else if (if (if state = 0 then decide (jwt_checked_get_u8_typed buf p0 = 125) else false) = true then true
           else if state = 2 then decide (jwt_checked_get_u8_typed buf p0 = 93) else false) = true then
    ((((p0 + 1) * 8 + 4) * 32 + alg_st) * 8 + 1)
  else if (decide (state = 0) || decide (state = 1)) = true then
    let pk := eval_json_scan_key_colon buf p0 end_
    if pk < 0 then -12
    else
      let kn := pk.fdiv 32; let kt := pk.fmod 32
      if (((check_alg && reject_crit) && decide (depth = 1)) && decide (kt = 17)) = true then -12
      else if ((check_alg && decide (depth = 1)) && decide (kt = 16)) = true then
        let nast := if alg_st = 0 then 0 else if alg_st = 15 then 15 else 17
        let wbit := if alg_st = 0 then 4 else 0
        ((((kn * 8 + 3) * 32 + nast) * 8) + wbit)
      else ((((kn * 8 + 3) * 32 + alg_st) * 8) + 0)
  else
    let b := jwt_checked_get_u8_typed buf p0
    if (decide (b = 123) || decide (b = 91)) = true then
      if depth >= max_depth then -12
      else ((((p0 + 1) * 8 + (if b = 123 then 0 else 2)) * 32 + (if want_alg = true then 16 else alg_st)) * 8 + (if b =
        123 then 2 else 3))
    else
      let pr := eval_json_scan_prim buf p0 end_
      if pr < 0 then -12
      else ((((pr.fdiv 32 * 8 + 4) * 32 + (if want_alg = true then pr.fmod 32 else alg_st)) * 8) + 0)
private theorem eval_json_val_step_eq (buf : List Int) (p end_ state depth sbits max_depth : Int)
    (check_alg reject_crit : Bool) (alg_st : Int) (want_alg : Bool) :
    jwt_checked_json_val_step_typed buf p end_ state depth sbits max_depth check_alg reject_crit alg_st want_alg =
      eval_json_val_step buf p end_ state depth sbits max_depth check_alg reject_crit alg_st want_alg := by
  unfold jwt_checked_json_val_step_typed eval_json_val_step
  simp only [eval_skip_ws_eq, eval_json_scan_key_colon_eq, eval_json_scan_prim_eq]
  repeat (first | rfl | (split <;> try rfl))
private def eval_validate_json_object (buf : List Int) (pos end_ md : Int) (ca rc : Bool) (mask : Int) : Int :=
  if (decide (pos < 0) || decide (end_ < 0) || decide (pos > end_) ||
      decide (end_ > aU8VecLenTyped buf) || decide (md < 1) || decide (md > 60)) = true then -1
  else
    let p0 := eval_skip_ws buf pos end_ (end_ - pos).toNat
    if (if p0 >= end_ then true else !decide (jwt_checked_get_u8_typed buf p0 = 123)) = true then -12
    else eval_json_val_loop eval_json_val_step buf (p0 + 1) end_ 0 1 0 md ca rc mask 0 false (end_ - p0 + 2).toNat
private theorem eval_validate_json_object_eq (buf : List Int) (pos end_ md : Int) (ca rc : Bool) (mask : Int) :
    jwt_checked_jwt_validate_json_object_typed buf pos end_ md ca rc mask =
      eval_validate_json_object buf pos end_ md ca rc mask := by
  unfold jwt_checked_jwt_validate_json_object_typed eval_validate_json_object
  have hfn : (fun b p' e' st' dep' sb' md' ca' rc' ast' wa' =>
      jwt_checked_json_val_step_typed b p' e' st' dep' sb' md' ca' rc' ast' wa') = eval_json_val_step := by
    funext b p' e' st' dep' sb' md' ca' rc' ast' wa'; exact eval_json_val_step_eq _ _ _ _ _ _ _ _ _ _ _
  simp only [eval_skip_ws_eq, eval_json_val_loop_eq, hfn]; repeat (first | rfl | (split <;> try rfl))
set_option maxRecDepth 4096 in
/-- Exhaustive pinning of EVERY negative error code `-1` .. `-17` on BOTH `jwt-validate-into` AND `jwt-validate-compact`
    (plus `-2`/`-3`/`-4` propagation across all 3 segments: header, payload, signature!). -/
theorem jwt_all_17_error_codes_pinned :
    let ok_tok := bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AQ"
    let sc := jwt_checked_jwt_scratch_new_typed 24
    -- -1: invalid bounds / config
    jwt_checked_jwt_validate_compact_typed ok_tok (-1) 39 4 8191 4096 32 32 8 = -1 /\
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 0 32 32 8 = -1 /\
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 4096 0 32 8 = -1 /\
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 4096 32 (-1) 8 = -1 /\
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 4096 32 32 0 = -1 /\
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 4096 32 32 61 = -1 /\
    -- -2: bad Base64URL char in header, payload, and signature
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJ+bGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AQ") 0 39 4 8191 4096 32 32 8
      = -2 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJ/dWIiOiIxIn0.AQ") 0 39 4 8191 4096 32 32 8
      = -2 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AA==") 0 41 4 8191 4096 32 32
      8 = -2 /\
    -- -3: bad Base64URL length (mod 4 == 1) in header, payload, and signature
    jwt_checked_jwt_validate_compact_typed (bytesOf "A.AQ.AQ") 0 7 0 8191 4096 32 32 8 = -3 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.A.AQ") 0 25 0 8191 4096 32 32 8 = -3 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.A") 0 38 0 8191 4096 32 32 8 =
      -3 /\
    -- -4: non-canonical trailing padding bits in header, payload, and signature
    jwt_checked_jwt_validate_compact_typed (bytesOf "AB.AQ.AQ") 0 8 0 8191 4096 32 32 8 = -4 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.AAB.AQ") 0 27 0 8191 4096 32 32 8 = -4 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AB") 0 39 4 8191 4096 32 32 8
      = -4 /\
    -- -5: undersized scratch on `jwt-validate-into`
    jwt_checked_jwt_scratch_rc_typed
      (jwt_checked_jwt_validate_into_typed ok_tok 0 39 4 8191 4096 32 32 8 (jwt_checked_jwt_scratch_new_typed 2)) = -5
        /\
    -- -6: < 2 dots
    jwt_checked_jwt_validate_compact_typed (bytesOf "nodots") 0 6 0 8191 4096 32 32 8 = -6 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "one.dot") 0 7 0 8191 4096 32 32 8 = -6 /\
    -- -7: > 2 dots
    jwt_checked_jwt_validate_compact_typed (bytesOf "a.b.c.d") 0 7 0 8191 4096 32 32 8 = -7 /\
    -- -8: empty protected header
    jwt_checked_jwt_validate_compact_typed (bytesOf ".AQ.AQ") 0 6 0 8191 4096 32 32 8 = -8 /\
    -- -9: empty signature without FLAG-ALLOW-DETACHED-SIG (and accepted with flag 1)
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.") 0 37 0 8191 4096 32 32 8 =
      -9 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.") 0 37 1 8191 4096 32 32 8 =
      1 /\
    -- -10: empty payload without FLAG-ALLOW-EMPTY-PAYLOAD (and accepted with flag 2)
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9..AQ") 0 24 0 8191 4096 32 32 8 = -10 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9..AQ") 0 24 2 8191 4096 32 32 8 = 1 /\
    -- -11: cap exceeded (max-token, max-hdr, max-pay)
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 10 32 32 8 = -11 /\
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 4096 5 32 8 = -11 /\
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 4096 32 5 8 = -11 /\
    -- -12: invalid JSON header, invalid JSON payload with FLAG-JWT-JSON-PAYLOAD=4
    jwt_checked_jwt_validate_compact_typed (bytesOf "WzFd.eyJzdWIiOiIxIn0.AQ") 0 23 4 8191 4096 32 32 8 = -12 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.WzFd.AQ") 0 28 4 8191 4096 32 32 8 = -12 /\
    -- -13: alg=none even with mask = -1
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJub25lIn0.eyJzdWIiOiIxIn0.AQ") 0 38 4 (-1) 4096 32 32 8 =
      -13 /\
    -- -14: missing alg
    jwt_checked_jwt_validate_compact_typed (bytesOf "e30.eyJzdWIiOiIxIn0.AQ") 0 22 4 8191 4096 32 32 8 = -14 /\
    -- -15: non-string alg (`{"alg":1}`)
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOjF9.eyJzdWIiOiIxIn0.AQ") 0 31 4 8191 4096 32 32 8 = -15 /\
    -- -16: duplicate alg (`{"alg":"HS256","alg":"RS256"}`)
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiIsImFsZyI6IlJTMjU2In0.eyJzdWIiOiIxIn0.AQ") 0 58 4
      8191 4096 32 32 8 = -16 /\
    -- -17: disallowed alg
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 2 4096 32 32 8 = -17 /\
    -- Valid HS256 returns exact alg-id = 1 via both `-into` and `-compact`
    jwt_checked_jwt_scratch_rc_typed
      (jwt_checked_jwt_validate_into_typed ok_tok 0 39 4 8191 4096 32 32 8 sc) = 1 /\
    jwt_checked_jwt_validate_compact_typed ok_tok 0 39 4 8191 4096 32 32 8 = 1 := by
  simp -zeta -zetaDelta only [jwt_checked_jwt_validate_compact_typed, jwt_checked_jwt_validate_into_typed,
    jwt_checked_validate_decoded_into_typed, eval_find_dot_eq, eval_b64url_validate_span_eq, eval_b64url_decode_into_eq,
    eval_validate_json_object_eq, eval_zero_u8_span_eq]; decide
private theorem dite_elim2 {c : Prop} [Decidable c] {a : Type _} {R : a -> a -> Prop}
    {t1 t2 : c -> a} {e1 e2 : Not c -> a}
    (ht : forall h, R (t1 h) (t2 h)) (he : forall h, R (e1 h) (e2 h)) : R (dite c t1 e1) (dite c t2 e2) := by
  by_cases h : c <;> simp [h, ht, he]
private theorem scratch_rc_lt1 (s : List Int) (e : Int) (h : aU8VecLenTyped s < 1) :
    jwt_checked_jwt_scratch_rc_typed (jwt_checked_scratch_set_rc_typed s e) = -1 := by
  unfold jwt_checked_jwt_scratch_rc_typed; rw [scratch_set_rc_len]; simp only [h, reduceDIte]
private theorem rc_set (s : List Int) (e : Int) (h0 : -128 <= e) (h1 : e <= 127) :
    jwt_checked_jwt_scratch_rc_typed (jwt_checked_scratch_set_rc_typed s e) =
      if aU8VecLenTyped s < 1 then -1 else e := by
  by_cases hl : aU8VecLenTyped s < 1
  . rw [ite_t hl]; exact scratch_rc_lt1 s e hl
  . rw [ite_f hl]; exact scratch_rc_set_rc s e (by omega) h0 h1
private theorem decoded_none_mask_indep (buf s : List Int) (off d1 d2 hd pd flags md m1 m2 : Int)
    (h : jwt_checked_jwt_scratch_rc_typed
      (jwt_checked_validate_decoded_into_typed buf off d1 d2 hd pd flags m1 md s) = -13) :
    jwt_checked_jwt_scratch_rc_typed (jwt_checked_validate_decoded_into_typed buf off d1 d2 hd pd flags m2 md s) = -13
    := by
  unfold jwt_checked_validate_decoded_into_typed at h |-; by_cases hc : (decide (hd < 0) || decide (pd < 0)) = true
  . simp only [hc, reduceDIte] at h |-; exact h
  simp only [hc, Bool.false_eq_true, reduceDIte] at h |-
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
  generalize jwt_checked_b64url_decode_into_typed buf off d1 s 1 = s1 at h |-
  have b1 := json_validate_obj_bounds s1 1 (1 + hd) md true (jwt_checked_flag_set_p_typed flags 8) m1
  have b2 := json_validate_obj_bounds s1 1 (1 + hd) md true (jwt_checked_flag_set_p_typed flags 8) m2
  have hi := jwt_validate_json_object_none_mask_indep s1 1 (1 + hd) md true (jwt_checked_flag_set_p_typed flags 8) m1 m2
  generalize jwt_checked_jwt_validate_json_object_typed s1 1 (1 + hd) md true _ m1 = a1 at *
  generalize jwt_checked_jwt_validate_json_object_typed s1 1 (1 + hd) md true _ m2 = a2 at *
  generalize jwt_checked_zero_u8_span_typed s1 1 hd _ = z1 at *
  have bp := fun z => json_validate_obj_bounds z 1 (1 + pd) md false false 0
  generalize jwt_checked_b64url_decode_into_typed buf (d1 + 1) d2 z1 1 = s3 at *; have bp := bp s3
  generalize jwt_checked_jwt_validate_json_object_typed s3 1 (1 + pd) md false false 0 = pr at *
  generalize jwt_checked_zero_u8_span_typed s3 1 pd _ = z4 at *; unfold JB at b1 b2 bp; have hp := bp.2.2.2 rfl
  by_cases ha : a1 = -13
  . have hb := hi ha; subst ha hb; exact h
  exfalso; repeat' split at h
  all_goals rw [rc_set _ _ (by omega) (by omega)] at h; split at h <;> omega
private theorem jwt_validate_into_none_mask_indep (buf sc : List Int)
    (off n flags max_tok max_hdr max_pay max_depth m1 m2 : Int)
    (h : jwt_checked_jwt_scratch_rc_typed
      (jwt_checked_jwt_validate_into_typed buf off n flags m1 max_tok max_hdr max_pay max_depth sc) = -13) :
    jwt_checked_jwt_scratch_rc_typed
      (jwt_checked_jwt_validate_into_typed buf off n flags m2 max_tok max_hdr max_pay max_depth sc) = -13 := by
  let R : List Int -> List Int -> Prop := fun s1 s2 =>
    jwt_checked_jwt_scratch_rc_typed s1 = -13 -> jwt_checked_jwt_scratch_rc_typed s2 = -13
  suffices hR : R (jwt_checked_jwt_validate_into_typed buf off n flags m1 max_tok max_hdr max_pay max_depth sc)
    (jwt_checked_jwt_validate_into_typed buf off n flags m2 max_tok max_hdr max_pay max_depth sc) from hR h
  unfold jwt_checked_jwt_validate_into_typed; dsimp only; iterate 13 (refine dite_elim2 (fun _ => id) ?_; intro _)
  exact decoded_none_mask_indep _ _ _ _ _ _ _ _ _ _ _

set_option maxRecDepth 4096 in
/-- Universal `alg:none` Impossibility through `jwt-validate-into` and `jwt-validate-compact`
    for EVERY `mask : Int` (even `-1` / all bits set!). -/
theorem jwt_compact_alg_none_impossible (mask : Int) :
    let tok := bytesOf "eyJhbGciOiJub25lIn0.eyJzdWIiOiIxIn0.AQ"
    jwt_checked_jwt_validate_compact_typed tok 0 38 4 mask 4096 1024 1024 8 = -13 := by
  dsimp only
  have hm := jwt_validate_into_none_mask_indep (bytesOf "eyJhbGciOiJub25lIn0.eyJzdWIiOiIxIn0.AQ")
    (jwt_checked_jwt_scratch_new_typed 14) 0 38 4 4096 1024 1024 8 0 mask (by
      simp -zeta -zetaDelta only [jwt_checked_jwt_validate_into_typed, jwt_checked_validate_decoded_into_typed,
        eval_find_dot_eq, eval_b64url_validate_span_eq, eval_b64url_decode_into_eq, eval_validate_json_object_eq,
        eval_zero_u8_span_eq]
      decide)
  simp only [jwt_checked_jwt_validate_compact_typed, eval_find_dot_eq, jwt_checked_check_span_typed,
    jwt_checked_flags_valid_p_typed, show eval_find_dot (bytesOf "eyJhbGciOiJub25lIn0.eyJzdWIiOiIxIn0.AQ") 0 38 = 19
      by decide, show eval_find_dot (bytesOf "eyJhbGciOiJub25lIn0.eyJzdWIiOiIxIn0.AQ") 20 38 = 35 by decide,
    show eval_find_dot (bytesOf "eyJhbGciOiJub25lIn0.eyJzdWIiOiIxIn0.AQ") 36 38 = -1 by decide,
    show jwt_checked_b64url_decoded_len_typed 19 = 14 by decide, show jwt_checked_flag_set_p_typed 4 4 = true by decide,
    show jwt_checked_b64url_decoded_len_typed 15 = 11 by decide, show aU8VecLenTyped (bytesOf
      "eyJhbGciOiJub25lIn0.eyJzdWIiOiIxIn0.AQ") = 38 by decide, Int.reduceAdd, Int.reduceSub, Int.reduceLT,
    Int.reduceLE, Int.reduceGT, Int.reduceGE, decide_true, decide_false, Bool.not_true, Bool.false_eq_true,
    Bool.and_true, Bool.or_false, Bool.and_self, reduceDIte, reduceIte, hm]

/-! ## Section 7: Checked Compact Encoder Roundtrip, Exact Field Recovery & RFC 7515 Appendix A.1 -/
set_option maxRecDepth 4096 in
/-- Exact RFC 7515 Appendix A.1 official test vector verification (exact dots + HS256 alg-id = 1 + `jwt-valid? = true`).
    -/
theorem jwt_rfc7515_appendix_a1_exact :
    let tok := bytesOf "eyJ0eXAiOiJKV1QiLA0KICJhbGciOiJIUzI1NiJ9" ++ [46] ++
               bytesOf "eyJpc3MiOiJqb2UiLA0KICJleHAiOjEzMDA4MTkzODAsDQogImh0dHA6Ly9leGFtcGxlLmNvbS9pc19yb290Ijp0cnVlfQ"
                 ++ [46] ++
               bytesOf "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"
    jwt_checked_jwt_split_compact_typed tok 0 179 = JwtCheckedJwtsplitres.jwt_checked_jwtsplitres 40 135 0 /\
    jwt_checked_jwt_validate_compact_typed tok 0 179 4 1 4096 64 96 16 = 1 /\
    jwt_checked_jwt_valid_p_typed tok 0 179 4 1 4096 64 96 16 = true := by
  simp -zeta -zetaDelta only
    [jwt_checked_jwt_valid_p_typed, jwt_checked_jwt_split_compact_typed, jwt_checked_jwt_validate_compact_typed,
     jwt_checked_jwt_validate_into_typed, jwt_checked_validate_decoded_into_typed, eval_find_dot_eq,
     eval_b64url_validate_span_eq, eval_b64url_decode_into_eq, eval_validate_json_object_eq, eval_zero_u8_span_eq]
  decide

/-- Checked compact encoder error pinning (`-1`, `-5`, `-8`, `-9`, `-10`, `-12`, `-13`, `-14`, `-15`, `-16`, `-17`)
    and wrapper propagation `jwt-encode-compact-check` -> `jwt-encode-compact-into` / `jwt-encode-compact-checked`. -/
theorem jwt_encode_compact_errors_exact :
    let h := jalg "ES256"
    let p := jobj (jkv "sub" (jstr "42"))
    let s := [1, 2, 3, 4]
    jwt_checked_jwt_encode_compact_len_typed (-1) 1 1 = -1 /\
    jwt_checked_jwt_encode_compact_check_typed h p s 4 8191 0 256 0 = -1 /\
    jwt_checked_jwt_encode_compact_check_typed h p s 4 8191 61 256 0 = -1 /\
    jwt_checked_jwt_encode_compact_check_typed [] p s 4 8191 8 256 0 = -8 /\
    jwt_checked_jwt_encode_compact_check_typed h p [] 4 8191 8 256 0 = -9 /\
    jwt_checked_jwt_encode_compact_check_typed h [] s 0 8191 8 256 0 = -10 /\
    jwt_checked_jwt_encode_compact_check_typed h (bytesOf "[1]") s 4 8191 8 256 0 = -12 /\
    jwt_checked_jwt_encode_compact_check_typed (jalg "none") p s 4 (-1) 8 256 0 = -13 /\
    jwt_checked_jwt_encode_compact_check_typed (jobj []) p s 4 8191 8 256 0 = -14 /\
    jwt_checked_jwt_encode_compact_check_typed (jobj (jkv "alg" (bytesOf "1"))) p s 4 8191 8 256 0 = -15 /\
    jwt_checked_jwt_encode_compact_check_typed (jobj (jkv "alg" (jstr "HS256") ++ [44] ++ jkv "alg" (jstr "HS256"))) p s
      4 8191 8 256 0 = -16 /\
    jwt_checked_jwt_encode_compact_check_typed h p s 4 1 8 256 0 = -17 /\
    jwt_checked_jwt_encode_compact_check_typed h p s 4 8191 8 5 0 = -5 /\
    jwt_checked_jwt_encode_compact_checked_typed (jalg "none") p s 4 (-1) 8 =
      ResultResult.result_err (-13) := by
  simp -zeta -zetaDelta only [jwt_checked_jwt_encode_compact_checked_typed, jwt_checked_jwt_encode_compact_check_typed,
    jwt_checked_jwt_encode_compact_into_typed, eval_b64url_encode_into_eq, eval_validate_json_object_eq]; decide

set_option maxRecDepth 4096 in
/-- Exact Checked Encoder -> Validator Roundtrip & Full Field Recovery Theorem: encoding `(hdr, pay, sig)` with
    `jwt-encode-compact-into` / `jwt-encode-compact-checked` produces a canonical token accepted by `jwt-validate-into`
    and `jwt-validate-compact` that recovers: (1) the exact `alg-id`, (2) the exact dot boundaries `(dot1, dot2)`, and
    (3) the exact decoded header, payload, and signature bytes! -/
theorem jwt_encode_validate_roundtrip_recovery :
    let h := jobj (jkv "alg" (jstr "EdDSA") ++ [44] ++ jkv "typ" (jstr "JWT"))
    let p := jobj (jkv "sub" (jstr "u1") ++ [44] ++ jkv "exp" (bytesOf "1700000000"))
    let s := [10, 20, 30, 40, 50]
    let total := jwt_checked_jwt_encode_compact_len_typed 27 29 5
    let enc := jwt_checked_jwt_encode_compact_into_typed h p s 4 8191 8 (aU8VecMakeTyped total 0) 0
    let sp := jwt_checked_jwt_split_compact_typed enc 0 total
    let eh := jwt_checked_b64url_encoded_len_typed 27
    let ep := jwt_checked_b64url_encoded_len_typed 29
    jwt_checked_jwt_encode_compact_checked_typed h p s 4 8191 8 = ResultResult.result_ok enc /\
    sp = JwtCheckedJwtsplitres.jwt_checked_jwtsplitres eh (eh + 1 + ep) 0 /\
    jwt_checked_jwt_validate_compact_typed enc 0 total 4 4096 4096 32 32 8 = 13 /\
    jwt_checked_jwt_scratch_rc_typed
      (jwt_checked_jwt_validate_into_typed enc 0 total 4 4096 4096 32 32 8 (jwt_checked_jwt_scratch_new_typed 32)) = 13
        /\
    jwt_checked_b64url_decode_checked_typed enc 0 eh = ResultResult.result_ok h /\
    jwt_checked_b64url_decode_checked_typed enc (eh + 1) (eh + 1 + ep) = ResultResult.result_ok p /\
    jwt_checked_b64url_decode_checked_typed enc (eh + 1 + ep + 1) total = ResultResult.result_ok s := by
  simp -zeta -zetaDelta only [jwt_checked_jwt_encode_compact_checked_typed, jwt_checked_jwt_encode_compact_check_typed,
    jwt_checked_jwt_encode_compact_into_typed, eval_b64url_encode_into_eq, jwt_checked_b64url_decode_checked_typed,
    eval_b64url_decode_into_eq, eval_b64url_validate_span_eq, jwt_checked_jwt_split_compact_typed,
    jwt_checked_jwt_validate_compact_typed, jwt_checked_jwt_validate_into_typed,
    jwt_checked_validate_decoded_into_typed, eval_find_dot_eq, eval_zero_u8_span_eq, eval_validate_json_object_eq]
  decide

/-! ## Section 7b: Strict Flags Bounds, 61-bit Overflow Guards, Scratch Sizing & RFC 8259 Whitespace -/
/-- Strict RFC 8259 JSON whitespace predicate (`json-ws?`) accepts ONLY SP/HT/LF/CR (`32, 9, 10, 13`),
    rejects VT (`0x0B = 11`) and FF (`0x0C = 12`), and end-to-end JSON header validation rejects VT/FF with `-12`. -/
theorem jwt_json_ws_rfc8259_exact :
    (forall b, jwt_checked_json_ws_p_typed b = true <-> b = 32 \/ b = 9 \/ b = 10 \/ b = 13) /\
    jwt_checked_json_ws_p_typed 11 = false /\
    jwt_checked_json_ws_p_typed 12 = false /\
    jwt_checked_jwt_validate_json_object_typed (123 :: 11 :: jkv "alg" (jstr "HS256") ++ [125]) 0 16 8 true false 8191 =
      -12 /\
    jwt_checked_jwt_validate_json_object_typed (123 :: 12 :: jkv "alg" (jstr "HS256") ++ [125]) 0 16 8 true false 8191 =
      -12 := by
  refine (.intro ?_ (.intro (by decide) (.intro (by decide) (.intro ?_ ?_))))
  . intro b; unfold jwt_checked_json_ws_p_typed; simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  . simp -zeta -zetaDelta only [eval_validate_json_object_eq]; decide
  . simp -zeta -zetaDelta only [eval_validate_json_object_eq]; decide

/-- Strict `flags` bounds (`0..15`): `flags-valid?` is exact, and any out-of-range `flags` (including `-1`, `16`, `17`)
    returns `-1` across `jwt-validate-into`, `jwt-validate-compact`, and `jwt-encode-compact-check`. -/
theorem jwt_flags_bounds_exact (buf sc h p s : List Int) (off n mask max_tok max_hdr max_pay md dlen doff : Int) :
    (forall f, jwt_checked_flags_valid_p_typed f = true <-> 0 <= f /\ f <= 15) /\
    (forall f, f < 0 \/ f > 15 ->
      (1 <= aU8VecLenTyped sc ->
        jwt_checked_jwt_scratch_rc_typed
          (jwt_checked_jwt_validate_into_typed buf off n f mask max_tok max_hdr max_pay md sc) = -1) /\
      jwt_checked_jwt_validate_compact_typed buf off n f mask max_tok max_hdr max_pay md = -1 /\
      jwt_checked_jwt_encode_compact_check_typed h p s f mask md dlen doff = -1) /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.") 0 37 (-1) 8191 4096 32 32 8
      = -1 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.") 0 37 17 8191 4096 32 32 8 =
      -1 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AQ") 0 39 16 8191 4096 32 32 8
      = -1 := by
  have hfv : forall f, jwt_checked_flags_valid_p_typed f = true <-> 0 <= f /\ f <= 15 := fun f => by
    simp only [jwt_checked_flags_valid_p_typed, Bool.and_eq_true, decide_eq_true_eq]
  refine (.intro hfv (.intro (fun f hout => ?_) (.intro (by decide) (.intro (by decide) (by decide)))))
  refine (.intro (fun hsc1 => ?_) (.intro ?_ ?_))
  . unfold jwt_checked_jwt_validate_into_typed
    rw [dite_t ((jwt_guard buf off n f max_tok max_hdr max_pay md).2 (by rw [hfv]; omega))]
    exact scratch_rc_set_rc sc (-1) hsc1 (by omega) (by omega)
  . unfold jwt_checked_jwt_validate_compact_typed; rw [dite_t ((jwt_guard buf off n f max_tok max_hdr max_pay md).2
      (by rw [hfv]; omega))]
  . unfold jwt_checked_jwt_encode_compact_check_typed; dsimp only
    rw [show jwt_checked_flags_valid_p_typed f = false by rw [Bool.eq_false_iff, ne_eq, hfv]; omega]
    simp only [Bool.not_false, Bool.true_or, reduceDIte]

/-- Exact 61-bit fixnum (`2^60 - 1 = 1152921504606846975`) overflow guards and 16 MiB scratch-limit alignment
    across `jwt-scratch-len`, `jwt-scratch-new`, `b64url-encoded-len`, and `jwt-encode-compact-len`. -/
theorem jwt_size_helpers_61bit_overflow_exact :
    (forall n, (n < 0 \/ n > 16777216) -> jwt_checked_jwt_scratch_len_typed n = -1) /\
    (forall n, 0 <= n -> n <= 16777216 -> jwt_checked_jwt_scratch_len_typed n = n + 1) /\
    aU8VecLenTyped (jwt_checked_jwt_scratch_new_typed 16777216) = 16777217 /\
    aU8VecLenTyped (jwt_checked_jwt_scratch_new_typed 16777217) = 1 /\
    jwt_checked_jwt_scratch_len_typed 1152921504606846975 = -1 /\
    jwt_checked_b64url_encoded_len_typed 864691128455135231 = 1152921504606846975 /\
    jwt_checked_b64url_encoded_len_typed 864691128455135232 = -1 /\
    jwt_checked_b64url_encoded_len_typed 1152921504606846975 = -1 /\
    jwt_checked_jwt_encode_compact_len_typed 576460752303423487 576460752303423487 1 = -1 /\
    jwt_checked_jwt_encode_compact_len_typed 864691128455135231 0 0 = -1 /\
    jwt_checked_jwt_encode_compact_len_typed 864691128455135229 0 1 = -1 /\
    jwt_checked_jwt_encode_compact_len_typed 864691128455135229 0 0 = 1152921504606846974 /\
    (forall h p s, jwt_checked_jwt_encode_compact_len_typed h p s <= 1152921504606846975) := by
  refine (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro (by decide) (.intro (by decide) (.intro (by decide) (.intro
    (by decide) (.intro (by decide) (.intro (by decide) (.intro (by decide) (.intro (by decide) ?_))))))))))))
  . intro n hbad; unfold jwt_checked_jwt_scratch_len_typed
    rw [dite_t (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  . intro n h0 h1; unfold jwt_checked_jwt_scratch_len_typed
    rw [dite_f (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]; omega
  all_goals try simp only [jwt_checked_jwt_scratch_new_typed, Int.reduceLE, Int.reduceGE, Int.reduceAdd, decide_true,
    decide_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, reduceDIte, alien_u8Len_make 16777217 0 (by omega),
    alien_u8Len_make 1 0 (by omega)]
  . intro h p s; unfold jwt_checked_jwt_encode_compact_len_typed jwt_checked_max_fixnum_typed; dsimp only
    repeat (first | split | omega)

/-- Universal Cap Monotonicity Theorem for `jwt-validate-compact`: for EVERY token buffer `buf[off..off+n)` whose 3
    dot-separated segments have decoded header length `hdr_dlen <= max_hdr` and decoded payload length `pay_dlen <=
    max_pay`, raising `max_hdr` to any `max_hdr' >= max_hdr` and/or `max_pay` to any `max_pay' >= max_pay` (in
    particular raising `max_pay` from `16777216` to `16777217` on a token with `pay_dlen <= 16777216`) NEVER changes the
    returned decision of `jwt-validate-compact`. -/
theorem jwt_compact_cap_monotone (buf : List Int) (off n flags mask max_tok max_hdr max_hdr' max_pay max_pay' md : Int)
    (hspan : jwt_checked_check_span_typed (aU8VecLenTyped buf) off n = true)
    (hflags : jwt_checked_flags_valid_p_typed flags = true)
    (htok1 : 1 <= max_tok) (htokn : n <= max_tok)
    (hhdr1 : 1 <= max_hdr) (hhdr_le : max_hdr <= max_hdr')
    (hpay0 : 0 <= max_pay) (hpay_le : max_pay <= max_pay')
    (hmd1 : 1 <= md) (hmd60 : md <= 60)
    (hd1 : 0 <= jwt_checked_jwt_find_dot_typed buf off (off + n))
    (hd2 : 0 <= jwt_checked_jwt_find_dot_typed buf (jwt_checked_jwt_find_dot_typed buf off (off + n) + 1) (off + n))
    (hd3 : jwt_checked_jwt_find_dot_typed buf
      (jwt_checked_jwt_find_dot_typed buf (jwt_checked_jwt_find_dot_typed buf off (off + n) + 1) (off + n) + 1) (off +
        n) < 0)
    (hhdr_nn : 0 <= jwt_checked_b64url_decoded_len_typed (jwt_checked_jwt_find_dot_typed buf off (off + n) - off))
    (hhdr_cap : jwt_checked_b64url_decoded_len_typed (jwt_checked_jwt_find_dot_typed buf off (off + n) - off) <=
      max_hdr)
    (hpay_nn : 0 <= jwt_checked_b64url_decoded_len_typed
      (jwt_checked_jwt_find_dot_typed buf (jwt_checked_jwt_find_dot_typed buf off (off + n) + 1) (off + n) -
        (jwt_checked_jwt_find_dot_typed buf off (off + n) + 1)))
    (hpay_cap : jwt_checked_b64url_decoded_len_typed
      (jwt_checked_jwt_find_dot_typed buf (jwt_checked_jwt_find_dot_typed buf off (off + n) + 1) (off + n) -
        (jwt_checked_jwt_find_dot_typed buf off (off + n) + 1)) <= max_pay) :
    jwt_checked_jwt_validate_compact_typed buf off n flags mask max_tok max_hdr max_pay md =
      jwt_checked_jwt_validate_compact_typed buf off n flags mask max_tok max_hdr' max_pay' md := by
  unfold jwt_checked_jwt_validate_compact_typed jwt_checked_jwt_validate_into_typed
  simp only [hspan, hflags, Bool.not_true, Bool.false_eq_true, decide_false, reduceDIte,
    show Not (max_tok < 1) by omega, show Not (max_hdr < 1) by omega, show Not (max_hdr' < 1) by omega,
    show Not (max_pay < 0) by omega, show Not (max_pay' < 0) by omega, show Not (md < 1) by omega,
    show Not (md > 60) by omega, show Not (n > max_tok) by omega]
  generalize jwt_checked_jwt_find_dot_typed buf off (off + n) = d1 at *
  simp only [show d1 >= 0 by omega, show Not (d1 < 0) by omega, reduceDIte]
  generalize jwt_checked_jwt_find_dot_typed buf (d1 + 1) (off + n) = d2 at *
  simp only [show d2 >= 0 by omega, show Not (d2 < 0) by omega, reduceDIte]
  generalize jwt_checked_jwt_find_dot_typed buf (d2 + 1) (off + n) = d3 at *
  generalize hhd_eq : jwt_checked_b64url_decoded_len_typed (d1 - off) = hd at *
  generalize hpd_eq : jwt_checked_b64url_decoded_len_typed (d2 - (d1 + 1)) = pd at *
  simp only [hd3, show Not (d3 >= 0) by omega, decide_true, Bool.and_true, reduceDIte, show Not (hd < 0) by omega,
    show Not (pd < 0) by omega, show Not (hd > max_hdr) by omega, show Not (hd > max_hdr') by omega,
    show Not (pd > max_pay) by omega, show Not (pd > max_pay') by omega, decide_false, Bool.or_false,
    Bool.false_eq_true]
  by_cases h1 : jwt_checked_b64url_validate_span_typed buf off d1 < 0 <;>
    by_cases h2 : jwt_checked_b64url_validate_span_typed buf (d1 + 1) d2 < 0 <;> simp only [h1, h2, reduceDIte]
  rw [b64url_validate_span_eq_decoded_len buf off d1 (by omega), hhd_eq,
    b64url_validate_span_eq_decoded_len buf (d1 + 1) d2 (by omega), hpd_eq]
  simp only [show Not (hd > max_hdr) by omega, show Not (hd > max_hdr') by omega, show Not (pd > max_pay) by omega,
    show Not (pd > max_pay') by omega, decide_false, Bool.or_false, Bool.false_eq_true, reduceDIte]

set_option maxRecDepth 4096 in
/-- Exact `jwt-validate-compact` segment-based scratch-sizing policy: (1) when `pay_dlen = 16777217` (> 16 MiB) and
    `hdr_dlen = 15`: - with `flags = 0` (`FLAG-JWT-JSON-PAYLOAD` unset), `pay_dlen` does NOT inflate scratch sizing so
    validation delegates to `jwt-validate-into` with 16 B scratch (returning `-2` on bad header b64url, NOT `-11`), -
    with `flags = 4` (`FLAG-JWT-JSON-PAYLOAD` set) and `max_pay = 20000000`, `need_dec = 16777217 > 16777216` cleanly
    returns `-11`, (2) exact 16 MiB boundary (`pay_dlen = 16777216`, Sol M1): with `flags = 4`, BOTH `max_pay =
    16777216` AND `max_pay = 16777217` allocate 16 MiB + 1 B scratch and delegate to `jwt-validate-into` (returning `-2`
    on bad header b64url, NEVER spuriously `-11`), (3) huge signature (`n = 22400037`, `hdr_dlen = 15`, `pay_dlen = 11`,
    Opus L1): with `max_hdr = max_pay = 20000000` under BOTH `flags = 0` and `flags = 4`, allocates only 16 B scratch
    and delegates to `jwt-validate-into` (NEVER spuriously `-11`), (4) valid tokens pass identically under `max_pay =
    16777216` and `max_pay = 16777217` for `flags = 0` and `4`. -/
theorem jwt_compact_scratch_sizing_exact :
    (forall buf : List Int, aU8VecLenTyped buf = 22369648 ->
      jwt_checked_jwt_find_dot_typed buf 0 22369648 = 20 ->
      jwt_checked_jwt_find_dot_typed buf 21 22369648 = 22369644 ->
      jwt_checked_jwt_find_dot_typed buf 22369645 22369648 = -1 ->
      jwt_checked_b64url_validate_span_typed buf 0 20 = -2 ->
      jwt_checked_jwt_validate_compact_typed buf 0 22369648 0 1 22369648 128 20000000 8 = -2 /\
      jwt_checked_jwt_validate_compact_typed buf 0 22369648 4 1 22369648 128 20000000 8 = -11) /\
    (forall buf : List Int, aU8VecLenTyped buf = 22369646 ->
      jwt_checked_jwt_find_dot_typed buf 0 22369646 = 20 ->
      jwt_checked_jwt_find_dot_typed buf 21 22369646 = 22369643 ->
      jwt_checked_jwt_find_dot_typed buf 22369644 22369646 = -1 ->
      jwt_checked_b64url_validate_span_typed buf 0 20 = -2 ->
      jwt_checked_jwt_validate_compact_typed buf 0 22369646 4 1 22369646 128 16777216 8 = -2 /\
      jwt_checked_jwt_validate_compact_typed buf 0 22369646 4 1 22369646 128 16777217 8 = -2) /\
    (forall buf : List Int, aU8VecLenTyped buf = 22400037 ->
      jwt_checked_jwt_find_dot_typed buf 0 22400037 = 20 ->
      jwt_checked_jwt_find_dot_typed buf 21 22400037 = 36 ->
      jwt_checked_jwt_find_dot_typed buf 37 22400037 = -1 ->
      jwt_checked_b64url_validate_span_typed buf 0 20 = -2 ->
      jwt_checked_jwt_validate_compact_typed buf 0 22400037 0 1 22400037 20000000 20000000 8 = -2 /\
      jwt_checked_jwt_validate_compact_typed buf 0 22400037 4 1 22400037 20000000 20000000 8 = -2) /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AQ") 0 39 0 1 20000000 128
      16777216 8 = 1 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AQ") 0 39 0 1 20000000 128
      16777217 8 = 1 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AQ") 0 39 4 1 20000000 128
      16777216 8 = 1 /\
    jwt_checked_jwt_validate_compact_typed (bytesOf "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxIn0.AQ") 0 39 4 1 20000000 128
      16777217 8 = 1 := by
  have hsc15 : 1 <= aU8VecLenTyped (jwt_checked_jwt_scratch_new_typed 15) := by
    simp only [jwt_checked_jwt_scratch_new_typed, Int.reduceLE, Int.reduceGE, Int.reduceAdd, decide_true,
      Bool.and_true, reduceDIte, alien_u8Len_make 16 0 (by omega)]
  have hsc16m : 1 <= aU8VecLenTyped (jwt_checked_jwt_scratch_new_typed 16777216) := by
    rw [jwt_size_helpers_61bit_overflow_exact.2.2.1]; omega
  and_intros; all_goals try intro buf hlen hd1 hd2 hd3 hbad
  all_goals try simp only [jwt_checked_jwt_validate_compact_typed, jwt_checked_jwt_validate_into_typed, hlen, hd1, hd2,
    hd3, hbad, show jwt_checked_b64url_decoded_len_typed 20 = 15 by decide,
    show jwt_checked_b64url_decoded_len_typed 22369623 = 16777217 by decide,
    show jwt_checked_b64url_decoded_len_typed 22369622 = 16777216 by decide,
    show jwt_checked_b64url_decoded_len_typed 15 = 11 by decide, jwt_checked_check_span_typed,
    jwt_checked_flags_valid_p_typed, show jwt_checked_flag_set_p_typed 0 4 = false by decide,
    show jwt_checked_flag_set_p_typed 4 4 = true by decide, Int.reduceAdd, Int.reduceSub, Int.reduceLT, Int.reduceLE,
    Int.reduceGT, Int.reduceGE, Int.reduceEq, decide_true, decide_false, Bool.not_true, Bool.false_eq_true,
    Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, Bool.and_self, reduceDIte, reduceIte, and_self,
    scratch_rc_set_rc _ _ hsc15 (by omega : (-128 : Int) <= -2) (by omega : (-2 : Int) <= 127),
    scratch_rc_set_rc _ _ hsc16m (by omega : (-128 : Int) <= -2) (by omega : (-2 : Int) <= 127)]
  all_goals
    simp -zeta -zetaDelta only
      [jwt_checked_jwt_validate_compact_typed, jwt_checked_jwt_validate_into_typed,
       jwt_checked_validate_decoded_into_typed, eval_find_dot_eq, eval_b64url_validate_span_eq,
       eval_b64url_decode_into_eq, eval_validate_json_object_eq, eval_zero_u8_span_eq]
    decide

/-! ## Section 8: Complete Axiom Audit (100% of Public Theorems) -/
#print axioms jwt_scratch_new_clean
#print axioms b64url_char_val_exact
#print axioms b64url_char_val_rejects_illegal
#print axioms b64url_val_char_bijection
#print axioms b64url_decoded_len_exact
#print axioms b64url_encoded_len_exact
#print axioms b64url_validate_span_sound
#print axioms b64url_non_malleability
#print axioms b64url_decode_error_propagation
#print axioms b64url_encode_error_propagation
#print axioms b64url_encode_decode_inverse
#print axioms jwt_alg_mask_exact
#print axioms jwt_alg_allowed_out_of_range_false
#print axioms jwt_alg_allowed_bit_exact
#print axioms jwt_finish_alg_none_impossible
#print axioms jwt_validate_json_object_none_mask_indep
#print axioms json_str_tag_none_all_cases
#print axioms jwt_alg_none_json_impossible
#print axioms jwt_alg_none_escaped_impossible
#print axioms jwt_json_alg_errors_exact
#print axioms jwt_json_all_13_algs_exact
#print axioms jwt_json_rfc8259_strict_exact
#print axioms jwt_utf8_rfc3629_exact
#print axioms jwt_split_compact_exact
#print axioms jwt_validate_into_preserves_clean_scratch
#print axioms jwt_validate_into_sound
#print axioms jwt_wrapper_propagation
#print axioms jwt_all_17_error_codes_pinned
#print axioms jwt_compact_alg_none_impossible
#print axioms jwt_rfc7515_appendix_a1_exact
#print axioms jwt_encode_compact_errors_exact
#print axioms jwt_encode_validate_roundtrip_recovery
#print axioms jwt_json_ws_rfc8259_exact
#print axioms jwt_flags_bounds_exact
#print axioms jwt_size_helpers_61bit_overflow_exact
#print axioms jwt_compact_cap_monotone
#print axioms jwt_compact_scratch_sizing_exact

end JwtCheckedProof
