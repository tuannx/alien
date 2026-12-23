-- @alien-proof: extracted
/-
  MsgpackCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, 0 sorry, 0 custom axioms)
  formal proofs for `lib/msgpack_checked.aln` (MessagePack binary framing across all 256
  format bytes 0x00..0xff, strict RFC 3629 UTF-8 span validation, canonical minimal-encoding
  enforcement, IEEE-754 NaN filtering, iterative O(1)-stack zero-alloc validation with
  cleanliness preservation, and 11 canonical checked encoders), extracted mechanically into
  `MsgpackCheckedExtracted.lean`.
  All specifications (`Rfc3629Step`, `Rfc3629Valid`, `Ieee754F32NaN`, `Ieee754F64NaN`,
  canonical intervals, and big-endian decoders) are written directly from the MessagePack
  specification, RFC 3629, and IEEE 754 with zero circularity.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import AlienTypedPrelude
import MsgpackCheckedExtracted

namespace MsgpackCheckedProof
open AlienPrelude AlienTypedPrelude MsgpackCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-! ## Section 1: Shared Byte-Buffer, Stack & Big-Endian Helpers -/
private theorem fuel_succ (n : Nat) : Not (((n + 1 : Nat) : Int) <= 0) := by omega
private theorem fuel_pred (n : Nat) : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
private theorem ite_t {c : Prop} [Decidable c] {a : Sort _} {x y : a} (h : c) : ite c x y = x := by simp [h]
private theorem ite_f {c : Prop} [Decidable c] {a : Sort _} {x y : a} (h : Not c) : ite c x y = y := by simp [h]
private theorem dite_t {c : Prop} [Decidable c] {a : Sort _} {x : c -> a} {y : Not c -> a} (h : c) :
    dite c x y = x h := by simp [h]
private theorem dite_f {c : Prop} [Decidable c] {a : Sort _} {x : c -> a} {y : Not c -> a} (h : Not c) :
    dite c x y = y h := by simp [h]
private theorem add_sub_l (a b : Int) : a + b - a = b := by omega
private theorem dor (p : Prop) [Decidable p] (q : Bool) : ((if _h : p then true else q) = true) = (p \/ q = true) := by
  by_cases h : p <;> simp [h]
private theorem check_span_iff (blen pos n : Int) :
    msgpack_checked_check_span_typed blen pos n = true <->
      0 <= blen /\ 0 <= pos /\ pos <= blen /\ 0 <= n /\ n <= blen - pos := by
  simp only [msgpack_checked_check_span_typed, Bool.and_eq_true, decide_eq_true_eq]; constructor <;> intro h <;> omega
private theorem get_u8_eq (xs : List Int) (i : Int) (h0 : 0 <= i) (h1 : i < aU8VecLenTyped xs) :
    msgpack_checked_get_u8_typed xs i = aU8VecRefTyped xs i := by
  simp only [msgpack_checked_get_u8_typed, Bool.and_eq_true, decide_eq_true_eq, *, and_self, reduceDIte]
private theorem get_u8_bounds (xs : List Int) (i : Int) :
    0 <= msgpack_checked_get_u8_typed xs i /\ msgpack_checked_get_u8_typed xs i <= 255 := by
  unfold msgpack_checked_get_u8_typed; split; exact alien_u8Ref_bounds xs i; omega
private theorem put_u8_eq (xs : List Int) (wp b : Int) (h0 : 0 <= wp)
    (h1 : wp < aU8VecLenTyped xs) (hb0 : 0 <= b) (hb1 : b <= 255) :
    msgpack_checked_put_u8_typed xs wp b = aU8VecSetTyped xs wp b := by
  simp only [msgpack_checked_put_u8_typed, Bool.and_eq_true, decide_eq_true_eq, *, and_self, reduceDIte]
private theorem ref_set (xs : List Int) (i v j : Int) (hi0 : 0 <= i) (hj : 0 <= j) (hi1 : i < aU8VecLenTyped xs)
    (hv0 : 0 <= v) (hv1 : v <= 255) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) j = if j = i then v else aU8VecRefTyped xs j := by
  split; subst_vars; exact alien_u8Ref_set_same xs _ v hi0 hi1 hv0 hv1; exact alien_u8Ref_set_ne xs i j v hi0 hj (by
      assumption)
private theorem get_i64_eq (stk : List Int) (i : Int) (h0 : 0 <= i) (h1 : i < aI64VecLenTyped stk) :
    msgpack_checked_get_i64_typed stk i = aI64VecRefTyped stk i := by
  simp only [msgpack_checked_get_i64_typed, Bool.and_eq_true, decide_eq_true_eq, *, and_self, reduceDIte]
private theorem put_i64_eq (stk : List Int) (i v : Int) (h0 : 0 <= i) (h1 : i < aI64VecLenTyped stk) :
    msgpack_checked_put_i64_typed stk i v = aI64VecSetTyped stk i v := by
  simp only [msgpack_checked_put_i64_typed, Bool.and_eq_true, decide_eq_true_eq, *, and_self, reduceDIte]
private theorem put_i64_len (stk : List Int) (i v : Int) :
    aI64VecLenTyped (msgpack_checked_put_i64_typed stk i v) = aI64VecLenTyped stk := by
  unfold msgpack_checked_put_i64_typed; split <;> simp only [alien_i64Len_set]

/-- Textbook big-endian 16-bit unsigned decoder directly on `aU8VecRefTyped`. -/
def be16 (buf : List Int) (p : Int) : Int :=
  aU8VecRefTyped buf p * 256 + aU8VecRefTyped buf (p + 1)

/-- Textbook big-endian 32-bit unsigned decoder directly on `aU8VecRefTyped`. -/
def be32 (buf : List Int) (p : Int) : Int :=
  aU8VecRefTyped buf p * 16777216 + aU8VecRefTyped buf (p + 1) * 65536 +
    aU8VecRefTyped buf (p + 2) * 256 + aU8VecRefTyped buf (p + 3)
private theorem read_be16_eq (buf : List Int) (p : Int) (h0 : 0 <= p) (h1 : p + 2 <= aU8VecLenTyped buf) :
    msgpack_checked_read_be16_typed buf p = be16 buf p := by
  unfold msgpack_checked_read_be16_typed be16; simp (disch := omega) only [get_u8_eq]
private theorem read_be32_eq (buf : List Int) (p : Int) (h0 : 0 <= p) (h1 : p + 4 <= aU8VecLenTyped buf) :
    msgpack_checked_read_be32_typed buf p = be32 buf p := by
  unfold msgpack_checked_read_be32_typed be32; simp (disch := omega) only [get_u8_eq]
private theorem read_be_bounds (buf : List Int) (p : Int) :
    (0 <= msgpack_checked_read_be16_typed buf p /\ msgpack_checked_read_be16_typed buf p <= 65535) /\
    (0 <= msgpack_checked_read_be32_typed buf p /\ msgpack_checked_read_be32_typed buf p <= 4294967295) := by
  unfold msgpack_checked_read_be16_typed msgpack_checked_read_be32_typed
  have := get_u8_bounds buf p; have := get_u8_bounds buf (p + 1)
  have := get_u8_bounds buf (p + 2); have := get_u8_bounds buf (p + 3); omega
private theorem copy_u8_span_props (rem : Nat) :
    forall (out : List Int) (wp : Int) (src : List Int) (sp : Int),
      0 <= wp -> wp + (rem : Int) <= aU8VecLenTyped out ->
      0 <= sp -> sp + (rem : Int) <= aU8VecLenTyped src ->
      let w := msgpack_checked_copy_u8_span_typed out wp src sp (rem : Int) (by omega)
      aU8VecLenTyped w = aU8VecLenTyped out /\
      (forall j, 0 <= j -> (j < wp \/ wp + (rem : Int) <= j) -> aU8VecRefTyped w j = aU8VecRefTyped out j) /\
      (forall k, 0 <= k -> k < (rem : Int) -> aU8VecRefTyped w (wp + k) = aU8VecRefTyped src (sp + k)) := by
  induction rem with
  | zero =>
    intro out wp src sp _ _ _ _; rw [msgpack_checked_copy_u8_span_typed]
    simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte]; exact (.intro trivial (.intro (fun _ _ _ => trivial)
        (fun k _ _ => by omega)))
  | succ r ih =>
    intro out wp src sp hwp0 hwp1 hsp0 hsp1; rw [msgpack_checked_copy_u8_span_typed]
    have hb := alien_u8Ref_bounds src sp
    simp (disch := omega) only [fuel_succ, fuel_pred, Bool.and_eq_true, decide_eq_true_eq, put_u8_eq, dite_t,
        reduceDIte]
    have h := ih (aU8VecSetTyped out wp (aU8VecRefTyped src sp)) (wp + 1) src (sp + 1)
      (by omega) (by rw [alien_u8Len_set]; omega) (by omega) (by omega)
    refine (.intro (by rw [h.1, alien_u8Len_set]) (.intro (fun j hj ho => ?_) (fun k hk0 hk1 => ?_)))
    . rw [h.2.1 j hj (by omega), ref_set _ _ _ _ hwp0 hj (by omega) hb.1 hb.2, ite_f (by omega)]
    . by_cases hk : k = 0
      . subst hk; rw [Int.add_zero, Int.add_zero, h.2.1 _ hwp0 (by omega), ref_set _ _ _ _ hwp0 (by omega) (by omega)
          hb.1 hb.2]; simp
      . have := h.2.2 (k - 1) (by omega) (by omega)
        rwa [show wp + 1 + (k - 1) = wp + k by omega, show sp + 1 + (k - 1) = sp + k by omega] at this

/-! ## Section 2: Independent Textbook Specifications & Predicate Exactness -/
/-- Textbook IEEE 754 binary32 NaN predicate: exponent `0xFF` and non-zero 23-bit significand. -/
abbrev Ieee754F32NaN (bits : Int) : Prop :=
  0 <= bits /\ bits <= 4294967295 /\ (bits / 8388608) % 256 = 255 /\ bits % 8388608 > 0

/-- Textbook IEEE 754 binary64 NaN predicate on `(hi, lo)` 32-bit big-endian limbs. -/
abbrev Ieee754F64NaN (hi lo : Int) : Prop :=
  0 <= hi /\ hi <= 4294967295 /\ 0 <= lo /\ lo <= 4294967295 /\
  (hi / 1048576) % 2048 = 2047 /\ (hi % 1048576 > 0 \/ lo > 0)

/-- Textbook MessagePack canonical `ext8` length predicate: `0..255` excluding `fixext` sizes `{1,2,4,8,16}`. -/
abbrev MsgpackCanonExt8Len (n : Int) : Prop :=
  0 <= n /\ n <= 255 /\ Ne n 1 /\ Ne n 2 /\ Ne n 4 /\ Ne n 8 /\ Ne n 16

theorem msgpack_flags_exact :
    msgpack_checked_msgpack_flag_canonical_typed = 1 /\
    msgpack_checked_msgpack_flag_no_nan_typed = 2 /\
    msgpack_checked_msgpack_flag_utf8_strict_typed = 4 /\
    msgpack_checked_msgpack_flag_strict_typed = 7 /\
    (forall f, msgpack_checked_flags_valid_p_typed f = true <-> 0 <= f /\ f <= 7) /\
    (forall f, msgpack_checked_flag_canon_p_typed f = true <-> f % 2 = 1) /\
    (forall f, msgpack_checked_flag_no_nan_p_typed f = true <-> (f / 2) % 2 = 1) /\
    (forall f, msgpack_checked_flag_utf8_p_typed f = true <-> (f / 4) % 2 = 1) := by
  refine (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro (fun f => ?_) (.intro (fun f => ?_) (.intro (fun f =>
      ?_) (fun f => ?_)))))))) <;>
    simp only [msgpack_checked_flags_valid_p_typed, msgpack_checked_flag_canon_p_typed, Bool.and_eq_true,
      msgpack_checked_flag_no_nan_p_typed, msgpack_checked_flag_utf8_p_typed, decide_eq_true_eq,
      alien_fdiv_pos_eq _ 2 (by omega), alien_fdiv_pos_eq _ 4 (by omega), alien_fmod_pos_eq _ 2 (by omega)]

theorem msgpack_f32_nan_exact (bits : Int) :
    msgpack_checked_msgpack_f32_nan_p_typed bits = true <-> Ieee754F32NaN bits := by
  unfold msgpack_checked_msgpack_f32_nan_p_typed Ieee754F32NaN
  split <;> simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.false_eq_true,
    alien_fdiv_pos_eq bits 8388608 (by omega), alien_fmod_pos_eq _ 256 (by omega),
    alien_fmod_pos_eq bits 8388608 (by omega)] at * <;> constructor <;> intro <;> first | contradiction | omega

theorem msgpack_f64_nan_exact (hi lo : Int) :
    msgpack_checked_msgpack_f64_nan_p_typed hi lo = true <-> Ieee754F64NaN hi lo := by
  unfold msgpack_checked_msgpack_f64_nan_p_typed Ieee754F64NaN
  split <;> simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.false_eq_true,
    alien_fdiv_pos_eq hi 1048576 (by omega), alien_fmod_pos_eq _ 2048 (by omega),
    alien_fmod_pos_eq hi 1048576 (by omega)] at * <;> constructor <;> intro <;> first | contradiction | omega

theorem msgpack_ext8_len_canon_exact (n : Int) :
    msgpack_checked_msgpack_ext8_len_canon_p_typed n = true <-> MsgpackCanonExt8Len n := by
  unfold msgpack_checked_msgpack_ext8_len_canon_p_typed MsgpackCanonExt8Len
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega

theorem msgpack_stack_len_and_new_exact (d : Int) :
    msgpack_checked_msgpack_stack_len_typed d = (if 0 <= d /\ d <= 1024 then d + 1 else -1) /\
    (0 <= d -> d <= 1024 ->
      aI64VecLenTyped (msgpack_checked_msgpack_stack_new_typed d) = d + 1 /\
      forall i, 0 <= i -> i < d + 1 -> aI64VecRefTyped (msgpack_checked_msgpack_stack_new_typed d) i = 0) := by
  refine (.intro ?_ (fun hd0 hd1 => ?_)) <;> simp (disch := omega) only [msgpack_checked_msgpack_stack_new_typed,
    msgpack_checked_msgpack_stack_len_typed, Bool.and_eq_true, decide_eq_true_eq, dite_t, dite_eq_ite]
  try exact (.intro (alien_i64Len_make (d + 1) 0 (by omega)) (fun i hi0 hi1 => alien_i64Ref_make (d + 1) 0 i hi0 hi1))

/-! ## Section 3: Strict RFC 3629 UTF-8 Streaming Validator Soundness & Completeness -/
/-- Textbook RFC 3629 Section 4 byte-width classifier (`1..4` for valid codepoint, `0` otherwise). -/
def Rfc3629Step (buf : List Int) (i end_ : Int) : Int :=
  if 0 <= i /\ i < end_ /\ i < aU8VecLenTyped buf then
    let b0 := aU8VecRefTyped buf i
    if b0 < 128 then 1
    else if b0 < 194 then 0
    else if b0 < 224 then
      let b1 := aU8VecRefTyped buf (i + 1)
      if i + 2 <= end_ /\ i + 1 < aU8VecLenTyped buf /\ 128 <= b1 /\ b1 <= 191 then 2 else 0
    else if b0 < 240 then
      let b1 := aU8VecRefTyped buf (i + 1)
      let b2 := aU8VecRefTyped buf (i + 2)
      let lo1 := if b0 = 224 then 160 else 128
      let hi1 := if b0 = 237 then 159 else 191
      if i + 3 <= end_ /\ i + 2 < aU8VecLenTyped buf /\
         lo1 <= b1 /\ b1 <= hi1 /\ 128 <= b2 /\ b2 <= 191 then 3 else 0
    else if b0 < 245 then
      let b1 := aU8VecRefTyped buf (i + 1)
      let b2 := aU8VecRefTyped buf (i + 2)
      let b3 := aU8VecRefTyped buf (i + 3)
      let lo1 := if b0 = 240 then 144 else 128
      let hi1 := if b0 = 244 then 143 else 191
      if i + 4 <= end_ /\ i + 3 < aU8VecLenTyped buf /\
         lo1 <= b1 /\ b1 <= hi1 /\ 128 <= b2 /\ b2 <= 191 /\ 128 <= b3 /\ b3 <= 191 then 4 else 0
    else 0
  else 0

/-- Inductive RFC 3629 Section 4 well-formed UTF-8 span relation over `buf[i..end_)`. -/
inductive Rfc3629Valid (buf : List Int) : Int -> Int -> Prop where
  | empty (p : Int) : Rfc3629Valid buf p p
  | step (i end_ k : Int) :
      Rfc3629Step buf i end_ = k -> 1 <= k -> i + k <= end_ ->
      Rfc3629Valid buf (i + k) end_ -> Rfc3629Valid buf i end_
private theorem utf8_cont_iff (buf : List Int) (i end_ lo hi : Int) :
    msgpack_checked_utf8_cont_p_typed buf i end_ lo hi = true <->
      0 <= i /\ i < end_ /\ i < aU8VecLenTyped buf /\
      lo <= aU8VecRefTyped buf i /\ aU8VecRefTyped buf i <= hi := by
  unfold msgpack_checked_utf8_cont_p_typed
  split <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at * <;>
    constructor <;> intro <;> first | contradiction | omega

theorem msgpack_utf8_step_exact (buf : List Int) (i end_ : Int) :
    msgpack_checked_utf8_step_typed buf i end_ = Rfc3629Step buf i end_ := by
  unfold msgpack_checked_utf8_step_typed Rfc3629Step
  simp only [dite_eq_ite, Bool.ite_false_right_eq_true, utf8_cont_iff, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : 0 <= i /\ i < end_ /\ i < aU8VecLenTyped buf
  . rw [ite_f (by omega), ite_t h]; generalize aU8VecRefTyped buf i = b
    repeat' first | (apply ite_congr; (apply propext; omega)) | (intro _) | rfl
  . rw [ite_t (by omega), ite_f h]
private theorem utf8_loop_iff (rem : Nat) :
    forall (buf : List Int) (i end_ : Int),
      0 <= i -> i <= end_ -> end_ <= aU8VecLenTyped buf -> end_ - i <= (rem : Int) ->
      (msgpack_checked_utf8_loop_typed buf i end_ (rem : Int) (by omega) = true <-> Rfc3629Valid buf i end_) := by
  induction rem with
  | zero =>
    intro buf i end_ hi0 hle _ hrem; obtain rfl : i = end_ := by omega
    rw [msgpack_checked_utf8_loop_typed]
    simp only [show i >= i by omega, reduceDIte, decide_eq_true_eq]; exact (.intro (fun _ => .empty i) (fun _ =>
        trivial))
  | succ r ih =>
    intro buf i end_ hi0 hle hlen hrem; rw [msgpack_checked_utf8_loop_typed]
    by_cases heq : i >= end_
    . obtain rfl : i = end_ := by omega
      simp only [heq, reduceDIte, decide_eq_true_eq]; exact (.intro (fun _ => .empty i) (fun _ => trivial))
    simp only [heq, fuel_succ, fuel_pred, reduceDIte, msgpack_utf8_step_exact, Bool.and_eq_true, decide_eq_true_eq]
    split
    . rw [ih buf _ end_ (by omega) (by omega) hlen (by omega)]
      refine (.intro (fun hv => .step i end_ _ rfl (by omega) (by omega) hv) (fun hv => ?_))
      cases hv with | empty => omega | step _ _ k hk _ _ ht => subst hk; exact ht
    . refine (.intro (fun hc => by contradiction) (fun hv => ?_))
      cases hv with | empty => omega | step _ _ k hk hk1 hk2 _ => subst hk; omega

theorem msgpack_utf8_valid_span_iff (buf : List Int) (pos end_ : Int) :
    msgpack_checked_msgpack_utf8_valid_span_p_typed buf pos end_ = true <->
      0 <= pos /\ pos <= end_ /\ end_ <= aU8VecLenTyped buf /\ Rfc3629Valid buf pos end_ := by
  unfold msgpack_checked_msgpack_utf8_valid_span_p_typed
  split <;> rename_i h <;> simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  . exact (.intro (fun h => False.elim (Bool.false_ne_true h)) (fun h => by omega))
  . generalize hn0 : (end_ - pos).toNat = n; have hn : end_ - pos = (n : Int) := by omega
    simp only [hn]; rw [utf8_loop_iff n buf pos end_ (by omega) (by omega) (by omega) (by omega)]
    exact (.intro (fun hv => (.intro (by omega) (.intro (by omega) (.intro (by omega) hv)))) (fun h => h.2.2.2))
private theorem utf8_reject_step0 (buf : List Int) (pos end_ : Int) (hlt : pos < end_)
    (h0 : Rfc3629Step buf pos end_ = 0) :
    msgpack_checked_msgpack_utf8_valid_span_p_typed buf pos end_ = false := by
  rw [Bool.eq_false_iff]; intro h; rw [msgpack_utf8_valid_span_iff] at h
  cases h.2.2.2 with | empty => omega | step _ _ k hk hk1 _ _ => rw [h0] at hk; omega
private theorem utf8_accept_1step (buf : List Int) (pos end_ k : Int)
    (hpos : 0 <= pos) (hend : end_ <= aU8VecLenTyped buf)
    (hk : Rfc3629Step buf pos end_ = k) (hk1 : 1 <= k) (hkeq : pos + k = end_) :
    msgpack_checked_msgpack_utf8_valid_span_p_typed buf pos end_ = true :=
  (msgpack_utf8_valid_span_iff _ _ _).2 (.intro hpos (.intro (by omega) (.intro hend (.step pos end_ k hk hk1
      (by omega) (by rw [hkeq]; exact .empty _)))))

theorem msgpack_utf8_rejects_all_four_classes :
    msgpack_checked_msgpack_utf8_valid_span_p_typed [128] 0 1 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [193, 191] 0 2 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [245, 128, 128, 128] 0 4 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [192, 128] 0 2 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [224, 159, 191] 0 3 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [240, 143, 191, 191] 0 4 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [237, 160, 128] 0 3 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [237, 191, 191] 0 3 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [244, 144, 128, 128] 0 4 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [194, 127] 0 2 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [194, 192] 0 2 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [225, 128, 127] 0 3 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [241, 128, 128, 127] 0 4 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [194] 0 1 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [225, 128] 0 2 = false /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [241, 128, 128] 0 3 = false := by
  and_intros <;> apply utf8_reject_step0 <;> decide

theorem msgpack_utf8_accepts_valid_1_2_3_4_byte :
    msgpack_checked_msgpack_utf8_valid_span_p_typed [] 0 0 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [0] 0 1 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [127] 0 1 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [194, 128] 0 2 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [223, 191] 0 2 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [224, 160, 128] 0 3 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [237, 159, 191] 0 3 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [238, 128, 128] 0 3 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [239, 191, 191] 0 3 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [240, 144, 128, 128] 0 4 = true /\
    msgpack_checked_msgpack_utf8_valid_span_p_typed [244, 143, 191, 191] 0 4 = true := by
  and_intros
  . exact (msgpack_utf8_valid_span_iff [] 0 0).2
      (.intro (by decide) (.intro (by decide) (.intro (by decide) (Rfc3629Valid.empty 0))))
  all_goals apply utf8_accept_1step _ 0 _ _ <;> first | rfl | decide

/-! ## Section 4: Format Byte Classification (`0x00..0xff`), Canonical Rules & Scalar/Container Error Codes -/
/-- Textbook canonical interval checks for every MessagePack numeric, string, binary, ext, and container format. -/
def MsgpackContainerByte (b : Int) : Prop :=
  (128 <= b /\ b <= 159) \/ (220 <= b /\ b <= 223)

theorem msgpack_format_byte_partition (b : Int) (hb0 : 0 <= b) (hb1 : b <= 255) :
    (msgpack_checked_container_byte_p_typed b = true <-> MsgpackContainerByte b) /\
    (MsgpackContainerByte b ->
      msgpack_checked_container_hdr_len_typed b =
        if b <= 159 then 1 else if b = 220 \/ b = 222 then 3 else 5) := by
  unfold msgpack_checked_container_byte_p_typed MsgpackContainerByte msgpack_checked_container_hdr_len_typed
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, dite_eq_ite, true_and]; intro hc; repeat' split
  all_goals omega

theorem msgpack_err_0xc1_hard_reject (buf : List Int) (pos end_ flags : Int) :
    msgpack_checked_validate_scalar_typed buf pos end_ 193 flags = -3 := by
  rfl
private theorem canon_flag (flags : Int) : msgpack_checked_flag_canon_p_typed flags = decide (flags % 2 = 1) := by
  simp only [msgpack_checked_flag_canon_p_typed, alien_fmod_pos_eq _ 2 (by decide)]
private theorem if_decide_and (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then decide q else false) = true) <-> p /\ q := by
  by_cases h : p <;> simp [h]
private theorem f32_nan_decide (b : Int) : msgpack_checked_msgpack_f32_nan_p_typed b = decide (Ieee754F32NaN b) :=
  Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq]; exact msgpack_f32_nan_exact b)
private theorem f64_nan_decide (hi lo : Int) :
    msgpack_checked_msgpack_f64_nan_p_typed hi lo = decide (Ieee754F64NaN hi lo) :=
  Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq]; exact msgpack_f64_nan_exact hi lo)
private theorem ext8_canon_decide (n : Int) :
    msgpack_checked_msgpack_ext8_len_canon_p_typed n = decide (MsgpackCanonExt8Len n) :=
  Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq]; exact msgpack_ext8_len_canon_exact n)

theorem msgpack_err_uint_canon_exact (buf : List Int) (pos end_ flags : Int)
    (hpos : 0 <= pos) (hend : end_ <= aU8VecLenTyped buf) :
    msgpack_checked_validate_scalar_typed buf pos end_ 204 flags =
      (if end_ - pos < 2 then -2
       else if flags % 2 = 1 /\ aU8VecRefTyped buf (pos + 1) < 128 then -6 else pos + 2) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 205 flags =
      (if end_ - pos < 3 then -2
       else if flags % 2 = 1 /\ be16 buf (pos + 1) < 256 then -6 else pos + 3) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 206 flags =
      (if end_ - pos < 5 then -2
       else if flags % 2 = 1 /\ be32 buf (pos + 1) < 65536 then -6 else pos + 5) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 207 flags =
      (if end_ - pos < 9 then -2
       else if flags % 2 = 1 /\ be32 buf (pos + 1) = 0 then -6 else pos + 9) := by
  and_intros <;> simp +decide only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_hi_typed,
    canon_flag, reduceDIte, reduceIte]
  all_goals simp +contextual (disch := omega) only [get_u8_eq, read_be16_eq, read_be32_eq, Bool.and_eq_true,
      Bool.or_eq_true, alien_not_bang_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, dite_eq_ite]
  all_goals try simp only [if_decide_and, dite_eq_ite]
  all_goals repeat' first | rfl | (split <;> try simp only [*, reduceDIte, reduceIte])

theorem msgpack_err_sint_canon_exact (buf : List Int) (pos end_ flags : Int)
    (hpos : 0 <= pos) (hend : end_ <= aU8VecLenTyped buf) :
    msgpack_checked_validate_scalar_typed buf pos end_ 208 flags =
      (if end_ - pos < 2 then -2
       else if flags % 2 = 1 /\ (aU8VecRefTyped buf (pos + 1) < 128 \/ aU8VecRefTyped buf (pos + 1) > 223)
            then -6 else pos + 2) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 209 flags =
      (if end_ - pos < 3 then -2
       else if flags % 2 = 1 /\ (be16 buf (pos + 1) < 32768 \/ be16 buf (pos + 1) > 65407)
            then -6 else pos + 3) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 210 flags =
      (if end_ - pos < 5 then -2
       else if flags % 2 = 1 /\ (be32 buf (pos + 1) < 2147483648 \/ be32 buf (pos + 1) > 4294934527)
            then -6 else pos + 5) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 211 flags =
      (if end_ - pos < 9 then -2
       else if flags % 2 = 1 /\ (be32 buf (pos + 1) < 2147483648 \/
                                 (be32 buf (pos + 1) = 4294967295 /\ be32 buf (pos + 5) >= 2147483648))
            then -6 else pos + 9) := by
  and_intros <;> simp +decide only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_hi_typed,
    canon_flag, reduceDIte, reduceIte]
  all_goals simp +contextual (disch := omega) only [get_u8_eq, read_be16_eq, read_be32_eq, Bool.and_eq_true,
      Bool.or_eq_true, alien_not_bang_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, dite_eq_ite]
  all_goals try simp only [if_decide_and, dite_eq_ite]
  all_goals repeat' first | rfl | (split <;> try simp only [*, reduceDIte, reduceIte])

theorem msgpack_err_float_nan_exact (buf : List Int) (pos end_ flags : Int)
    (hpos : 0 <= pos) (hend : end_ <= aU8VecLenTyped buf) :
    msgpack_checked_validate_scalar_typed buf pos end_ 202 flags =
      (if end_ - pos < 5 then -2
       else if (flags / 2) % 2 = 1 /\ Ieee754F32NaN (be32 buf (pos + 1)) then -8 else pos + 5) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 203 flags =
      (if end_ - pos < 9 then -2
       else if (flags / 2) % 2 = 1 /\ Ieee754F64NaN (be32 buf (pos + 1)) (be32 buf (pos + 5)) then -8 else pos + 9) :=
         by
  and_intros <;>
    simp +decide only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_lo_typed,
      msgpack_checked_flag_no_nan_p_typed, f32_nan_decide, f64_nan_decide,
      alien_fdiv_pos_eq _ 2 (by decide), alien_fmod_pos_eq _ 2 (by decide), canon_flag, reduceDIte, reduceIte]
  all_goals simp +contextual (disch := omega) only [get_u8_eq, read_be16_eq, read_be32_eq, Bool.and_eq_true,
      Bool.or_eq_true, alien_not_bang_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, dite_eq_ite]
  all_goals try simp only [if_decide_and, dite_eq_ite]
  all_goals repeat' first | rfl | (split <;> try simp only [*, reduceDIte, reduceIte])

theorem msgpack_err_str_canon_and_utf8_exact (buf : List Int) (pos end_ flags : Int)
    (hpos : 0 <= pos) (hend : end_ <= aU8VecLenTyped buf) :
    (forall p slen,
      (slen > end_ - p -> msgpack_checked_validate_str_body_typed buf p end_ slen flags = -2) /\
      (slen <= end_ - p -> (flags / 4) % 2 = 1 ->
        Not (0 <= p /\ p <= p + slen /\ p + slen <= aU8VecLenTyped buf /\ Rfc3629Valid buf p (p + slen)) ->
        msgpack_checked_validate_str_body_typed buf p end_ slen flags = -7) /\
      (slen <= end_ - p ->
        (Ne ((flags / 4) % 2) 1 \/ (0 <= p /\ p <= p + slen /\ p + slen <= aU8VecLenTyped buf /\ Rfc3629Valid buf p (p +
          slen))) ->
        msgpack_checked_validate_str_body_typed buf p end_ slen flags = p + slen)) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 217 flags =
      (if end_ - pos < 2 then -2
       else if flags % 2 = 1 /\ aU8VecRefTyped buf (pos + 1) < 32 then -6
       else msgpack_checked_validate_str_body_typed buf (pos + 2) end_ (aU8VecRefTyped buf (pos + 1)) flags) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 218 flags =
      (if end_ - pos < 3 then -2
       else if flags % 2 = 1 /\ be16 buf (pos + 1) < 256 then -6
       else msgpack_checked_validate_str_body_typed buf (pos + 3) end_ (be16 buf (pos + 1)) flags) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 219 flags =
      (if end_ - pos < 5 then -2
       else if flags % 2 = 1 /\ be32 buf (pos + 1) < 65536 then -6
       else msgpack_checked_validate_str_body_typed buf (pos + 5) end_ (be32 buf (pos + 1)) flags) := by
  have hfu : msgpack_checked_flag_utf8_p_typed flags = decide ((flags / 4) % 2 = 1) := by
    unfold msgpack_checked_flag_utf8_p_typed; rw [alien_fdiv_pos_eq flags 4 (by omega), alien_fmod_pos_eq _ 2
      (by omega)]
  and_intros
  . intro p slen; refine (.intro ?_ (.intro ?_ ?_))
    . intro hgt; unfold msgpack_checked_validate_str_body_typed; simp only [hgt, reduceDIte]
    . intro hle hu hbad; unfold msgpack_checked_validate_str_body_typed
      have hbf : msgpack_checked_msgpack_utf8_valid_span_p_typed buf p (p + slen) = false := by
        rw [Bool.eq_false_iff]; intro ht; exact hbad ((msgpack_utf8_valid_span_iff _ _ _).1 ht)
      simp only [show Not (slen > end_ - p) by omega, hfu, hu, decide_true, hbf, Bool.not_false, reduceDIte]
    . intro hle hok; unfold msgpack_checked_validate_str_body_typed
      simp only [show Not (slen > end_ - p) by omega, hfu, reduceDIte]; rcases hok with hnu | hv
      . simp only [hnu, decide_false, Bool.false_eq_true, reduceDIte]
      . have hbt : msgpack_checked_msgpack_utf8_valid_span_p_typed buf p (p + slen) = true :=
          (msgpack_utf8_valid_span_iff _ _ _).2 hv
        by_cases hu : (flags / 4) % 2 = 1 <;>
          simp only [hu, decide_true, decide_false, hbt, Bool.not_true, Bool.false_eq_true, reduceDIte]
  all_goals
    simp +decide only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_hi_typed,
      canon_flag, reduceDIte, reduceIte]
    simp +contextual (disch := omega) only [get_u8_eq, read_be16_eq, read_be32_eq,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, dite_eq_ite]
    first | rfl | simp only [if_decide_and, dite_eq_ite]

theorem msgpack_err_bin_and_ext_canon_exact (buf : List Int) (pos end_ flags : Int)
    (hpos : 0 <= pos) (hend : end_ <= aU8VecLenTyped buf) :
    msgpack_checked_validate_scalar_typed buf pos end_ 196 flags =
      (if end_ - pos < 2 then -2
       else if aU8VecRefTyped buf (pos + 1) > end_ - (pos + 2) then -2
       else pos + 2 + aU8VecRefTyped buf (pos + 1)) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 197 flags =
      (if end_ - pos < 3 then -2
       else if flags % 2 = 1 /\ be16 buf (pos + 1) < 256 then -6
       else if be16 buf (pos + 1) > end_ - (pos + 3) then -2
       else pos + 3 + be16 buf (pos + 1)) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 198 flags =
      (if end_ - pos < 5 then -2
       else if flags % 2 = 1 /\ be32 buf (pos + 1) < 65536 then -6
       else if be32 buf (pos + 1) > end_ - (pos + 5) then -2
       else pos + 5 + be32 buf (pos + 1)) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 199 flags =
      (if end_ - pos < 3 then -2
       else if flags % 2 = 1 /\ Not (MsgpackCanonExt8Len (aU8VecRefTyped buf (pos + 1))) then -6
       else if aU8VecRefTyped buf (pos + 1) > end_ - (pos + 3) then -2
       else pos + 3 + aU8VecRefTyped buf (pos + 1)) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 200 flags =
      (if end_ - pos < 4 then -2
       else if flags % 2 = 1 /\ be16 buf (pos + 1) < 256 then -6
       else if be16 buf (pos + 1) > end_ - (pos + 4) then -2
       else pos + 4 + be16 buf (pos + 1)) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 201 flags =
      (if end_ - pos < 6 then -2
       else if flags % 2 = 1 /\ be32 buf (pos + 1) < 65536 then -6
       else if be32 buf (pos + 1) > end_ - (pos + 6) then -2
       else pos + 6 + be32 buf (pos + 1)) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 212 flags = (if end_ - pos < 3 then -2 else pos + 3) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 213 flags = (if end_ - pos < 4 then -2 else pos + 4) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 214 flags = (if end_ - pos < 6 then -2 else pos + 6) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 215 flags = (if end_ - pos < 10 then -2 else pos + 10) /\
    msgpack_checked_validate_scalar_typed buf pos end_ 216 flags = (if end_ - pos < 18 then -2 else pos + 18) := by
  and_intros <;> simp +decide only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_lo_typed,
    msgpack_checked_validate_scalar_hi_typed, ext8_canon_decide, canon_flag, reduceDIte, reduceIte]
  all_goals simp +contextual (disch := omega) only [get_u8_eq, read_be16_eq, read_be32_eq, Bool.and_eq_true,
      Bool.or_eq_true, alien_not_bang_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, dite_eq_ite]
  all_goals try simp only [if_decide_and, not_decide_eq_true, true_and, dite_eq_ite]
  all_goals repeat' first | rfl | (split <;> try simp only [*, reduceDIte, reduceIte])
  all_goals simp_all only [not_decide_eq_true, true_and, not_false_eq_true, not_true_eq_false]
  rename_i hguard _ hbad; rw [not_decide_eq_true] at hguard; exact False.elim (hguard hbad)

theorem msgpack_err_container_canon_and_eof_exact (buf : List Int) (pos end_ flags : Int)
    (hpos : 0 <= pos) (hend : end_ <= aU8VecLenTyped buf) :
    (forall b, 128 <= b -> b <= 143 -> msgpack_checked_container_children_typed buf pos end_ b flags = (b - 128) * 2) /\
    (forall b, 144 <= b -> b <= 159 -> msgpack_checked_container_children_typed buf pos end_ b flags = b - 144) /\
    msgpack_checked_container_children_typed buf pos end_ 220 flags =
      (if end_ - pos < 3 then -2 else if flags % 2 = 1 /\ be16 buf (pos + 1) < 16 then -6 else be16 buf (pos + 1)) /\
    msgpack_checked_container_children_typed buf pos end_ 221 flags =
      (if end_ - pos < 5 then -2 else if flags % 2 = 1 /\ be32 buf (pos + 1) < 65536 then -6 else be32 buf (pos + 1)) /\
    msgpack_checked_container_children_typed buf pos end_ 222 flags =
      (if end_ - pos < 3 then -2 else if flags % 2 = 1 /\ be16 buf (pos + 1) < 16 then -6 else be16 buf (pos + 1) * 2)
        /\
    msgpack_checked_container_children_typed buf pos end_ 223 flags =
      (if end_ - pos < 5 then -2 else if flags % 2 = 1 /\ be32 buf (pos + 1) < 65536 then -6 else be32 buf (pos + 1) *
        2) := by
  and_intros
  . intro b hb1 hb2; simp only [msgpack_checked_container_children_typed, hb2, reduceDIte]
  . intro b hb1 hb2; simp only [msgpack_checked_container_children_typed, show Not (b <= 143) by omega, hb2, reduceDIte]
  all_goals
    simp +decide only [msgpack_checked_container_children_typed, canon_flag, reduceDIte]
    simp +contextual (disch := omega) only [read_be16_eq, read_be32_eq, Bool.and_eq_true, decide_eq_true_eq,
      dite_eq_ite]
    repeat' first | rfl | (split <;> try simp only [*, reduceDIte, reduceIte])
private theorem dite_in_res {P : Prop} [Decidable P] {a : P -> Int} {b : Not P -> Int} {pos end_ : Int}
    (ha : forall h, (-8 <= a h /\ a h <= -2) \/ (pos < a h /\ a h <= end_))
    (hb : forall h, (-8 <= b h /\ b h <= -2) \/ (pos < b h /\ b h <= end_)) :
    (-8 <= dite P a b /\ dite P a b <= -2) \/ (pos < dite P a b /\ dite P a b <= end_) := by
  by_cases h : P; simpa [h] using ha h; simpa [h] using hb h

theorem msgpack_scalar_progress_and_bounds (buf : List Int) (pos end_ b flags : Int)
    (hpos : 0 <= pos) (hlt : pos < end_) (hb0 : 0 <= b) (hb1 : b <= 255) :
    let r := msgpack_checked_validate_scalar_typed buf pos end_ b flags
    (-8 <= r /\ r <= -2) \/ (pos < r /\ r <= end_) := by
  have hsb : forall p slen, pos < p -> p <= end_ -> 0 <= slen ->
      let r := msgpack_checked_validate_str_body_typed buf p end_ slen flags
      (-8 <= r /\ r <= -2) \/ (pos < r /\ r <= end_) := by
    intro p slen _ _ _; simp only [msgpack_checked_validate_str_body_typed]; (repeat' split) <;> omega
  have := get_u8_bounds buf (pos + 1); have := read_be_bounds buf (pos + 1)
  unfold msgpack_checked_validate_scalar_typed msgpack_checked_validate_scalar_lo_typed
    msgpack_checked_validate_scalar_hi_typed
  repeat' (first | (apply dite_in_res <;> intro) | (apply hsb <;> omega) | omega | intro)
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at *; first | omega | (apply hsb <;> omega)

/-! ## Section 5: Direct `msgpack-validate-into` Soundness, Cleanliness & All Wrapper Error Propagation -/
private theorem put_i64_ref (stk : List Int) (i v j : Int) (hj : 0 <= j) (hjl : j < aI64VecLenTyped stk) :
    aI64VecRefTyped (msgpack_checked_put_i64_typed stk i v) j = if j = i then v else aI64VecRefTyped stk j := by
  unfold msgpack_checked_put_i64_typed; split <;> rename_i h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  . split; subst_vars; exact alien_i64Ref_set_same _ _ v hj hjl; exact alien_i64Ref_set_ne _ _ _ v (by omega) hj (by
      assumption)
  . rw [ite_f (by omega)]
private theorem clear_stack_top_clean (sp : Nat) :
    forall (stk : List Int),
      let stk' := msgpack_checked_clear_stack_top_typed stk (sp : Int) (by omega)
      aI64VecLenTyped stk' = aI64VecLenTyped stk /\
      (forall i, 1 <= i -> i <= (sp : Int) -> i < aI64VecLenTyped stk -> aI64VecRefTyped stk' i = 0) /\
      (forall i, 0 <= i -> (i = 0 \/ (sp : Int) < i) -> i < aI64VecLenTyped stk ->
        aI64VecRefTyped stk' i = aI64VecRefTyped stk i) := by
  induction sp with
  | zero =>
    intro stk; rw [msgpack_checked_clear_stack_top_typed]
    simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte]; exact (.intro trivial (.intro (fun i _ _ _ => by
        omega) (fun _ _ _ _ => trivial)))
  | succ k ih =>
    intro stk; rw [msgpack_checked_clear_stack_top_typed]; simp only [fuel_succ, fuel_pred, reduceDIte]
    have h := ih (msgpack_checked_put_i64_typed stk ((k + 1 : Nat) : Int) 0); have hl := put_i64_len stk ((k + 1 : Nat)
        : Int) 0
    refine (.intro (by rw [h.1, hl]) (.intro (fun i hi1 hi2 hil => ?_) (fun i hi0 hio hil => ?_)))
    . by_cases hik : i <= k
      . exact h.2.1 i hi1 hik (by omega)
      . rw [h.2.2 i (by omega) (by omega) (by omega), put_i64_ref _ _ _ _ (by omega) hil, ite_t (by omega)]
    . rw [h.2.2 i hi0 (by omega) (by omega), put_i64_ref _ _ _ _ hi0 hil, ite_f (by omega)]
private theorem fail_clean_props (stk : List Int) (sp code : Int)
    (hlen1 : 1 <= aI64VecLenTyped stk)
    (hclean : forall i, 1 <= i -> sp < i -> i < aI64VecLenTyped stk -> aI64VecRefTyped stk i = 0) :
    let stk' := msgpack_checked_fail_clean_typed stk sp code
    aI64VecLenTyped stk' = aI64VecLenTyped stk /\
    aI64VecRefTyped stk' 0 = code /\
    (forall i, 1 <= i -> i < aI64VecLenTyped stk' -> aI64VecRefTyped stk' i = 0) := by
  dsimp only; unfold msgpack_checked_fail_clean_typed; generalize hn0 : (if _h : sp > 0 then sp else 0).toNat = n
  have hn : (if _h : sp > 0 then sp else 0) = (n : Int) := by rw [<- hn0, Int.toNat_of_nonneg (by split <;> omega)]
  have hcl := clear_stack_top_clean n stk; dsimp only at hcl; simp only [hn]
  rw [put_i64_eq _ 0 code (by omega) (by omega), alien_i64Len_set, hcl.1]
  refine (.intro rfl (.intro (alien_i64Ref_set_same _ 0 code (by omega) (by omega)) (fun i hi1 hil => ?_)))
  rw [alien_i64Ref_set_ne _ 0 i code (by omega) (by omega) (by omega)]; by_cases hisp : i <= (n : Int)
  . exact hcl.2.1 i hi1 hisp hil
  . rw [hcl.2.2 i (by omega) (by omega) hil]; exact hclean i hi1 (by split at hn <;> omega) hil
private theorem unwind_stack_clean (sp : Nat) :
    forall (stk : List Int),
      1 <= aI64VecLenTyped stk ->
      (sp : Int) < aI64VecLenTyped stk ->
      (forall i, 1 <= i -> (sp : Int) < i -> i < aI64VecLenTyped stk -> aI64VecRefTyped stk i = 0) ->
      let stk' := msgpack_checked_unwind_stack_typed stk (sp : Int) (by omega)
      let nsp := aI64VecRefTyped stk' 0
      aI64VecLenTyped stk' = aI64VecLenTyped stk /\
      0 <= nsp /\ nsp <= (sp : Int) /\
      (forall i, 1 <= i -> nsp < i -> i < aI64VecLenTyped stk' -> aI64VecRefTyped stk' i = 0) := by
  induction sp with
  | zero =>
    intro stk hlen1 _ hclean; rw [msgpack_checked_unwind_stack_typed]
    simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte, put_i64_len]
    rw [put_i64_ref _ _ _ _ (by omega) (by omega), ite_t rfl]
    refine (.intro trivial (.intro (by omega) (.intro (by omega) (fun i hi1 _ hil => ?_))))
    rw [put_i64_ref _ _ _ _ (by omega) hil, ite_f (by omega)]; exact hclean i hi1 (by omega) hil
  | succ k ih =>
    intro stk hlen1 hspb hclean; rw [msgpack_checked_unwind_stack_typed]
    simp only [fuel_succ, fuel_pred, reduceDIte, get_i64_eq stk _ (by omega) hspb]
    split
    . simp only [put_i64_len]; rw [put_i64_ref _ _ _ _ (by omega) (by rw [put_i64_len]; omega), ite_t rfl]
      refine (.intro trivial (.intro (by omega) (.intro (by omega) (fun i hi1 hi2 hil => ?_))))
      rw [put_i64_ref _ _ _ _ (by omega) (by rw [put_i64_len]; omega), ite_f (by omega),
        put_i64_ref _ _ _ _ (by omega) hil, ite_f (by omega)]; exact hclean i hi1 (by omega) hil
    . have h := ih (msgpack_checked_put_i64_typed stk ((k + 1 : Nat) : Int) 0)
        (by rw [put_i64_len]; omega) (by rw [put_i64_len]; omega) (fun i hi1 hi2 hil => by
          rw [put_i64_len] at hil; rw [put_i64_ref _ _ _ _ (by omega)
              hil]; split; rfl; exact hclean i hi1 (by omega) hil)
      exact (.intro (by rw [h.1, put_i64_len]) (.intro h.2.1 (.intro (by omega) h.2.2.2)))
private theorem val_item_next_bounds (buf : List Int) (pos end_ sp max_depth budget flags : Int)
    (hpos : 0 <= pos) (hlt : pos < end_) :
    let r := msgpack_checked_val_item_next_typed buf pos end_ sp max_depth budget flags
    (-8 <= r /\ r <= -2) \/ (pos < r /\ r <= end_) := by
  dsimp only; unfold msgpack_checked_val_item_next_typed; dsimp only; have hb := get_u8_bounds buf pos
  split
  . rename_i hc; have hcb := (msgpack_format_byte_partition _ hb.1 hb.2).1.1 hc
    have hhl := (msgpack_format_byte_partition _ hb.1 hb.2).2 hcb
    generalize msgpack_checked_get_u8_typed buf pos = B at *
    have hcc : let c := msgpack_checked_container_children_typed buf pos end_ B flags
        (-6 <= c /\ c <= -2) \/ (0 <= c /\ pos + 1 <= pos + msgpack_checked_container_hdr_len_typed B /\
          pos + msgpack_checked_container_hdr_len_typed B <= end_) := by
      have := read_be_bounds buf (pos + 1); unfold MsgpackContainerByte at hcb
      rw [hhl]; unfold msgpack_checked_container_children_typed; dsimp only
      by_cases h1 : B <= 143; simp only [h1, show B <= 159 by omega, reduceDIte, reduceIte]; omega
      by_cases h2 : B <= 159; simp only [h1, h2, reduceDIte, reduceIte]; omega
      rcases (show B = 220 \/ B = 221 \/ B = 222 \/ B = 223 by omega) with h | h | h | h <;> subst h <;>
        simp only [Int.reduceLE, Int.reduceEq, reduceDIte, reduceIte, Bool.and_eq_true, decide_eq_true_eq, true_or,
          false_or, or_false] <;> (repeat' split) <;> omega
    dsimp only at hcc; (repeat' split) <;> omega
  . exact msgpack_scalar_progress_and_bounds buf pos end_ _ flags hpos hlt hb.1 hb.2
private theorem pop_props (stk : List Int) (sp md : Int) (hsp0 : 0 <= sp) (hspmd : sp <= md)
    (hmdlen : md + 1 <= aI64VecLenTyped stk)
    (hclean : forall i, 1 <= i -> sp < i -> i < aI64VecLenTyped stk -> aI64VecRefTyped stk i = 0) :
    let stk1 := if _h : sp <= 0 then msgpack_checked_put_i64_typed stk 0 0
      else msgpack_checked_unwind_stack_typed stk sp (by omega)
    let nsp := msgpack_checked_get_i64_typed stk1 0
    aI64VecLenTyped stk1 = aI64VecLenTyped stk /\ 0 <= nsp /\ nsp <= md /\
    (forall i, 1 <= i -> nsp < i -> i < aI64VecLenTyped stk1 -> aI64VecRefTyped stk1 i = 0) := by
  dsimp only; split
  . simp only [put_i64_len]
    rw [get_i64_eq _ 0 (by omega) (by rw [put_i64_len]; omega), put_i64_ref _ _ _ _ (by omega) (by omega), ite_t rfl]
    refine (.intro trivial (.intro (by omega) (.intro (by omega) (fun i hi1 _ hil => ?_))))
    rw [put_i64_ref _ _ _ _ (by omega) hil, ite_f (by omega)]; exact hclean i hi1 (by omega) hil
  . generalize hn0 : sp.toNat = n; have hn : sp = (n : Int) := by omega
    subst hn; have hu := unwind_stack_clean n stk (by omega) (by omega) (fun i hi1 _ hil => hclean i hi1 (by omega) hil)
    rw [get_i64_eq _ 0 (by omega) (by rw [hu.1]; omega)]; exact (.intro hu.1 (.intro hu.2.1 (.intro (by omega)
        hu.2.2.2)))
private theorem val_step_stk_props (buf : List Int) (pos end_ sp max_depth budget flags : Int) (stk : List Int)
    (hsp0 : 0 <= sp) (hspmd : sp <= max_depth) (hmdlen : max_depth + 1 <= aI64VecLenTyped stk)
    (hclean : forall i, 1 <= i -> sp < i -> i < aI64VecLenTyped stk -> aI64VecRefTyped stk i = 0)
    (hok : 0 <= msgpack_checked_val_item_next_typed buf pos end_ sp max_depth budget flags) :
    let stk1 := msgpack_checked_val_step_stk_typed buf pos end_ sp flags stk
    let nsp := msgpack_checked_get_i64_typed stk1 0
    aI64VecLenTyped stk1 = aI64VecLenTyped stk /\
    0 <= nsp /\ nsp <= max_depth /\
    (forall i, 1 <= i -> nsp < i -> i < aI64VecLenTyped stk1 -> aI64VecRefTyped stk1 i = 0) := by
  dsimp only; unfold msgpack_checked_val_step_stk_typed; dsimp only
  have hpop := pop_props stk sp max_depth hsp0 hspmd hmdlen hclean; split
  . rename_i hc; split
    . have hlt : sp < max_depth := by
        unfold msgpack_checked_val_item_next_typed at hok; simp (disch := omega) only [hc, reduceDIte, dite_f] at hok
        split at hok <;> omega
      simp only [put_i64_len]
      rw [get_i64_eq _ 0 (by omega) (by simp only [put_i64_len]; omega),
        put_i64_ref _ _ _ _ (by omega) (by simp only [put_i64_len]; omega), ite_t rfl]
      refine (.intro trivial (.intro (by omega) (.intro (by omega) (fun i hi1 hi2 hil => ?_))))
      rw [put_i64_ref _ _ _ _ (by omega) (by simp only [put_i64_len]; omega), ite_f (by omega),
        put_i64_ref _ _ _ _ (by omega) hil, ite_f (by omega)]; exact hclean i hi1 (by omega) hil
    . exact hpop
  . exact hpop

theorem msgpack_val_loop_sound_and_clean (rem : Nat) :
    forall (buf : List Int) (pos end_ sp max_depth budget flags : Int) (is_stream : Bool) (stk : List Int),
      0 <= pos -> pos <= end_ -> end_ <= aU8VecLenTyped buf ->
      0 <= sp -> sp <= max_depth -> max_depth + 1 <= aI64VecLenTyped stk ->
      (forall i, 1 <= i -> sp < i -> i < aI64VecLenTyped stk -> aI64VecRefTyped stk i = 0) ->
      let stk' := msgpack_checked_val_loop_typed buf pos end_ sp max_depth budget flags is_stream stk (rem : Int)
        (by omega)
      aI64VecLenTyped stk' = aI64VecLenTyped stk /\
      (forall i, 1 <= i -> i < aI64VecLenTyped stk' -> aI64VecRefTyped stk' i = 0) /\
      ((-8 <= aI64VecRefTyped stk' 0 /\ aI64VecRefTyped stk' 0 <= -2) \/
       (pos < aI64VecRefTyped stk' 0 /\ aI64VecRefTyped stk' 0 <= end_)) := by
  induction rem with
  | zero =>
    intro buf pos end_ sp max_depth budget flags is_stream stk _ _ _ hsp0 hspmd hmdlen hclean
    have hf := fail_clean_props stk sp (-2) (by omega) hclean; rw [msgpack_checked_val_loop_typed]
    simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte, dite_eq_ite, ite_self]
    exact (.intro hf.1 (.intro hf.2.2 (Or.inl (by rw [hf.2.1]; omega))))
  | succ r ih =>
    intro buf pos end_ sp max_depth budget flags is_stream stk hpos hle hend hsp0 hspmd hmdlen hclean
    rw [msgpack_checked_val_loop_typed]; simp only [fuel_succ, fuel_pred, reduceDIte]
    split
    . have hf := fail_clean_props stk sp (-2) (by omega) hclean; exact (.intro hf.1 (.intro hf.2.2 (Or.inl
        (by rw [hf.2.1]; omega))))
    have hnb := val_item_next_bounds buf pos end_ sp max_depth budget flags hpos (by omega); dsimp only at hnb
    split
    . have hf := fail_clean_props stk sp (msgpack_checked_val_item_next_typed buf pos end_ sp max_depth budget flags)
        (by omega) hclean; exact (.intro hf.1 (.intro hf.2.2 (Or.inl (by rw [hf.2.1]; omega))))
    have hst := val_step_stk_props buf pos end_ sp max_depth budget flags stk hsp0 hspmd hmdlen hclean (by omega)
    dsimp only at hst
    split
    . have h := ih buf (msgpack_checked_val_item_next_typed buf pos end_ sp max_depth budget flags) end_ _ max_depth
        (msgpack_checked_val_next_budget_typed buf pos end_ budget flags) flags is_stream _ (by omega) (by omega) hend
        hst.2.1 hst.2.2.1 (by rw [hst.1]; omega) hst.2.2.2
      exact (.intro (by rw [h.1, hst.1]) (.intro h.2.1 (by omega)))
    have hput : forall X, ((-8 <= X /\ X <= -2) \/ (pos < X /\ X <= end_)) ->
        let s := msgpack_checked_put_i64_typed (msgpack_checked_val_step_stk_typed buf pos end_ sp flags stk) 0 X
        aI64VecLenTyped s = aI64VecLenTyped stk /\
        (forall i, 1 <= i -> i < aI64VecLenTyped s -> aI64VecRefTyped s i = 0) /\ ((-8 <= aI64VecRefTyped s 0 /\
          aI64VecRefTyped s 0 <= -2) \/
          (pos < aI64VecRefTyped s 0 /\ aI64VecRefTyped s 0 <= end_)) := by
      intro X hX; dsimp only; simp only [put_i64_len, hst.1]
      rw [put_i64_ref _ _ _ _ (by omega) (by rw [hst.1]; omega), ite_t rfl]
      refine (.intro trivial (.intro (fun i hi1 hil => ?_) hX))
      rw [put_i64_ref _ _ _ _ (by omega) (by rw [hst.1]; omega), ite_f (by omega)]
      exact hst.2.2.2 i hi1 (by omega) (by rw [hst.1]; omega)
    iterate 2 (split; exact hput _ (Or.inr (.intro (by omega) (by omega))))
    split; exact hput _ (Or.inl (.intro (by omega) (by omega)))
    have h := ih buf (msgpack_checked_val_item_next_typed buf pos end_ sp max_depth budget flags) end_ 0 max_depth
      (budget - 1) flags true _ (by omega) (by omega) hend (by omega) (by omega)
      (by rw [hst.1]; omega) (fun i hi1 _ hil => hst.2.2.2 i hi1 (by omega) hil)
    exact (.intro (by rw [h.1, hst.1]) (.intro h.2.1 (by omega)))
private theorem into_guard (buf stk : List Int) (pos end_ md mi flags : Int) :
    ((if _h : pos < 0 then true else if _h : end_ < pos then true else if _h : end_ > aU8VecLenTyped buf then true
      else if _h : msgpack_checked_msgpack_stack_len_typed md < 1 then true
      else if _h : aI64VecLenTyped stk < msgpack_checked_msgpack_stack_len_typed md then true
      else if _h : mi <= 0 then true else !msgpack_checked_flags_valid_p_typed flags) = true) <->
    (pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ md < 0 \/ md > 1024 \/ aI64VecLenTyped stk < md + 1 \/
      mi <= 0 \/ flags < 0 \/ flags > 7) := by
  simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, msgpack_flags_exact.2.2.2.2.1,
    (msgpack_stack_len_and_new_exact md).1]; split <;> omega
private theorem stream_guard (buf : List Int) (pos end_ md mi flags : Int) :
    ((if _h : pos < 0 then true else if _h : end_ < pos then true else if _h : end_ > aU8VecLenTyped buf then true
      else if _h : msgpack_checked_msgpack_stack_len_typed md < 1 then true
      else if _h : mi <= 0 then true else !msgpack_checked_flags_valid_p_typed flags) = true) <->
    (pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ md < 0 \/ md > 1024 \/ mi <= 0 \/ flags < 0 \/
      flags > 7) := by
  simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, msgpack_flags_exact.2.2.2.2.1,
    (msgpack_stack_len_and_new_exact md).1]; split <;> omega
private theorem item_fix (buf : List Int) (p end_ sp md bud flags : Int) (h0 : 0 <= p) (h1 : p < aU8VecLenTyped buf)
    (hb : aU8VecRefTyped buf p <= 127) :
    msgpack_checked_val_item_next_typed buf p end_ sp md bud flags = p + 1 /\
    forall stk, msgpack_checked_val_step_stk_typed buf p end_ 0 flags stk = msgpack_checked_put_i64_typed stk 0 0 := by
  have hc : Not (msgpack_checked_container_byte_p_typed (aU8VecRefTyped buf p) = true) := by
    simp only [msgpack_checked_container_byte_p_typed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold msgpack_checked_val_item_next_typed msgpack_checked_val_step_stk_typed; dsimp only
  rw [get_u8_eq _ _ h0 h1]; simp only [dite_f hc, msgpack_checked_validate_scalar_typed,
    dite_t (show aU8VecRefTyped buf p <= 203 by omega)]
  unfold msgpack_checked_validate_scalar_lo_typed
  simp only [dite_t hb, show (0 : Int) <= 0 from Int.le_refl 0, reduceDIte]; exact (.intro trivial (fun _ => trivial))
private theorem rc_put (stk : List Int) (c : Int) (h : 1 <= aI64VecLenTyped stk) :
    msgpack_checked_msgpack_stack_rc_typed (msgpack_checked_put_i64_typed stk 0 c) = c := by
  unfold msgpack_checked_msgpack_stack_rc_typed
  rw [dite_t (by rw [put_i64_len]; omega), put_i64_ref _ _ _ _ (by omega) (by omega), ite_t rfl]

/-- Direct soundness + stack-cleanliness preservation theorem on `msgpack-validate-into`. -/
theorem msgpack_validate_into_sound_and_clean (buf : List Int) (pos end_ max_depth max_items flags : Int)
    (stk : List Int)
    (hlen1 : 1 <= aI64VecLenTyped stk)
    (hclean : forall i, 1 <= i -> i < aI64VecLenTyped stk -> aI64VecRefTyped stk i = 0) :
    let stk' := msgpack_checked_msgpack_validate_into_typed buf pos end_ max_depth max_items flags stk
    let rc := msgpack_checked_msgpack_stack_rc_typed stk'
    aI64VecLenTyped stk' = aI64VecLenTyped stk /\
    (forall i, 1 <= i -> i < aI64VecLenTyped stk' -> aI64VecRefTyped stk' i = 0) /\
    ((-8 <= rc /\ rc <= -1) \/ (pos < rc /\ rc <= end_ /\ 0 <= pos /\ end_ <= aU8VecLenTyped buf)) := by
  dsimp only; unfold msgpack_checked_msgpack_validate_into_typed; dsimp only
  have hbad : forall c, -8 <= c -> c <= -1 -> let s := msgpack_checked_put_i64_typed stk 0 c
      aI64VecLenTyped s = aI64VecLenTyped stk /\ (forall i, 1 <= i -> i < aI64VecLenTyped s -> aI64VecRefTyped s i =
          0) /\
      ((-8 <= msgpack_checked_msgpack_stack_rc_typed s /\ msgpack_checked_msgpack_stack_rc_typed s <= -1) \/
        (pos < msgpack_checked_msgpack_stack_rc_typed s /\ msgpack_checked_msgpack_stack_rc_typed s <= end_ /\
          0 <= pos /\ end_ <= aU8VecLenTyped buf)) := by
    intro c hc1 hc2; simp only [put_i64_len, rc_put stk c hlen1]
    refine (.intro trivial (.intro (fun i hi1 hil => ?_) (Or.inl (.intro hc1 hc2))))
    rw [put_i64_ref _ _ _ _ (by omega) hil, ite_f (by omega)]; exact hclean i hi1 hil
  by_cases hg : pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ max_depth < 0 \/ max_depth > 1024 \/
      aI64VecLenTyped stk < max_depth + 1 \/ max_items <= 0 \/ flags < 0 \/ flags > 7
  . rw [dite_t ((into_guard ..).2 hg)]; exact hbad (-1) (by omega) (by omega)
  rw [dite_f (fun hc => hg ((into_guard ..).1 hc))]; by_cases he : pos = end_
  . rw [dite_t he]; exact hbad (-2) (by omega) (by omega)
  rw [dite_f he]; generalize hn0 : (end_ - pos).toNat = n; have hn : end_ - pos = (n : Int) := by omega
  simp only [hn]
  have hvl := msgpack_val_loop_sound_and_clean n buf pos end_ 0 max_depth (max_items - 1) flags false stk
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun i hi1 _ hil => hclean i hi1 hil)
  dsimp only at hvl; refine (.intro hvl.1 (.intro hvl.2.1 ?_))
  simp only [msgpack_checked_msgpack_stack_rc_typed, hvl.1, show aI64VecLenTyped stk >= 1 by omega, reduceDIte]; omega

/-- Exact `-1` on invalid bounds/limits/flags/stack and `-2` on empty span `pos = end_`. -/
theorem msgpack_err_into_bounds_and_eof (buf : List Int) (pos end_ max_depth max_items flags : Int) (stk : List Int)
    (hlen1 : 1 <= aI64VecLenTyped stk) :
    ((pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ max_depth < 0 \/ max_depth > 1024 \/
      aI64VecLenTyped stk < max_depth + 1 \/ max_items <= 0 \/ flags < 0 \/ flags > 7) ->
      msgpack_checked_msgpack_stack_rc_typed
        (msgpack_checked_msgpack_validate_into_typed buf pos end_ max_depth max_items flags stk) = -1) /\
    ((0 <= pos /\ pos = end_ /\ end_ <= aU8VecLenTyped buf /\ 0 <= max_depth /\ max_depth <= 1024 /\
      max_depth + 1 <= aI64VecLenTyped stk /\ 0 < max_items /\ 0 <= flags /\ flags <= 7) ->
      msgpack_checked_msgpack_stack_rc_typed
        (msgpack_checked_msgpack_validate_into_typed buf pos end_ max_depth max_items flags stk) = -2) := by
  unfold msgpack_checked_msgpack_validate_into_typed; dsimp only; refine (.intro (fun h => ?_) (fun h => ?_))
  . rw [dite_t ((into_guard ..).2 h), rc_put stk _ hlen1]
  . rw [dite_f (fun hc => by rw [into_guard] at hc; omega), dite_t h.2.1, rc_put stk _ hlen1]

/-- Exact `-4` max-depth rejection and `-5` max-item budget rejection (including O(1) `map32(0xffffffff)` /
    `array32(0xffffffff)` bombs). -/
theorem msgpack_err_depth_and_budget_exact (buf : List Int) (pos end_ sp max_depth budget flags : Int)
    (hpos : 0 <= pos) (hend : end_ <= aU8VecLenTyped buf) :
    (pos < end_ -> sp >= max_depth ->
      aU8VecRefTyped buf pos = 144 ->
      msgpack_checked_val_item_next_typed buf pos end_ sp max_depth budget flags = -4) /\
    (pos + 5 <= end_ -> sp < max_depth -> budget < 8589934590 ->
      aU8VecRefTyped buf pos = 223 -> be32 buf (pos + 1) = 4294967295 ->
      msgpack_checked_val_item_next_typed buf pos end_ sp max_depth budget flags = -5) /\
    (pos + 5 <= end_ -> sp < max_depth -> budget < 4294967295 ->
      aU8VecRefTyped buf pos = 221 -> be32 buf (pos + 1) = 4294967295 ->
      msgpack_checked_val_item_next_typed buf pos end_ sp max_depth budget flags = -5) /\
    (pos + 5 <= end_ -> 1 <= max_depth -> max_depth <= 1024 -> 1 <= budget -> budget < 8589934590 ->
      0 <= flags -> flags <= 7 ->
      aU8VecRefTyped buf pos = 223 -> be32 buf (pos + 1) = 4294967295 ->
      forall stk, max_depth + 1 <= aI64VecLenTyped stk ->
        msgpack_checked_msgpack_stack_rc_typed
          (msgpack_checked_msgpack_validate_into_typed buf pos end_ max_depth budget flags stk) = -5) := by
  have hcc := msgpack_err_container_canon_and_eof_exact buf pos end_ flags hpos hend
  have hitem : forall sp bud, pos + 5 <= end_ -> sp < max_depth -> bud < 8589934590 -> aU8VecRefTyped buf pos = 223 ->
      be32 buf (pos +
          1) = 4294967295 -> msgpack_checked_val_item_next_typed buf pos end_ sp max_depth bud flags = -5 := by
    intro sp bud h5 hsp hbud hb hbe; unfold msgpack_checked_val_item_next_typed
    simp +decide (disch := omega) only [get_u8_eq, hb, hcc.2.2.2.2.2, hbe, ite_f, dite_f, dite_t, and_false, reduceIte,
        reduceDIte]
  refine (.intro (fun hlt hsp hb => ?_) (.intro (hitem sp budget) (.intro (fun h5 hsp hbud hb hbe => ?_) (fun h5 hmd1
      hmd2 hb1 hb2 hf1 hf2 hb hbe
    stk hstk => ?_))))
  . unfold msgpack_checked_val_item_next_typed
    simp +decide (disch := omega) only [get_u8_eq, hb, hcc.2.1 144 (by omega) (by omega), dite_t, reduceDIte]
  . unfold msgpack_checked_val_item_next_typed
    simp +decide (disch := omega) only [get_u8_eq, hb, hcc.2.2.2.1, hbe, ite_f, dite_f, dite_t, and_false, reduceIte,
        reduceDIte]
  . unfold msgpack_checked_msgpack_validate_into_typed; dsimp only
    rw [dite_f (fun hc => by rw [into_guard] at hc; omega), dite_f (by omega), msgpack_checked_val_loop_typed]
    simp (disch := omega) only [dite_f, hitem 0 (budget - 1) h5 (by omega) (by omega) hb hbe, dite_t]
    unfold msgpack_checked_fail_clean_typed; simp +decide only [reduceDIte]
    rw [msgpack_checked_clear_stack_top_typed]; simp +decide only [reduceDIte]; rw [rc_put _ _ (by omega)]

/-- Exhaustive wrapper error propagation (`validate-exact`, `validate-strict`, `validate-checked`, `valid?`) and
    trailing-byte `-9` pinning. -/
theorem msgpack_err_exact_trailing_and_propagation (buf : List Int) (pos end_ max_depth max_items flags : Int) :
    (msgpack_checked_msgpack_validate_value_typed buf pos end_ max_depth max_items flags < 0 ->
      msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags =
        msgpack_checked_msgpack_validate_value_typed buf pos end_ max_depth max_items flags) /\
    (0 <= msgpack_checked_msgpack_validate_value_typed buf pos end_ max_depth max_items flags ->
      Ne (msgpack_checked_msgpack_validate_value_typed buf pos end_ max_depth max_items flags) end_ ->
      msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags = -9) /\
    (msgpack_checked_msgpack_validate_value_typed buf pos end_ max_depth max_items flags = end_ ->
      0 <= end_ ->
      msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags = end_) /\
    (msgpack_checked_msgpack_validate_strict_typed buf pos end_ max_depth max_items =
      msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items 7) /\
    (0 <= msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags ->
      msgpack_checked_msgpack_validate_checked_typed buf pos end_ max_depth max_items flags =
        ResultResult.result_ok (msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags)) /\
    (msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags < 0 ->
      Exists fun msg => msgpack_checked_msgpack_validate_checked_typed buf pos end_ max_depth max_items flags =
        ResultResult.result_err msg) := by
  refine (.intro (fun h => ?_) (.intro (fun h1 h2 => ?_) (.intro (fun h1 h2 => ?_) (.intro rfl (.intro (fun h => ?_)
      (fun h => ?_))))))
  all_goals first
    | unfold msgpack_checked_msgpack_validate_checked_typed
    | unfold msgpack_checked_msgpack_validate_exact_typed
  . simp only [h, reduceDIte]
  . simp only [show Not (msgpack_checked_msgpack_validate_value_typed buf pos end_ max_depth max_items flags < 0) by
      omega, h2, decide_false, Bool.not_false, reduceDIte]
  . simp only [h1, show Not (end_ < 0) by omega, decide_true, Bool.not_true, Bool.false_eq_true, reduceDIte]
  . simp only [show msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags >= 0 by omega,
      reduceDIte]
  . simp only [show Not (msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags >= 0) by
      omega, reduceDIte]; exact (.intro _ rfl)

/-- Fail-closed boolean iff and negative-bounds rejection for `msgpack-valid?`. -/
theorem msgpack_valid_iff_and_neg_bounds (buf : List Int) (pos end_ max_depth max_items flags : Int) :
    (msgpack_checked_msgpack_valid_p_typed buf pos end_ max_depth max_items flags = true <->
      0 <= pos /\ pos <= end_ /\ end_ <= aU8VecLenTyped buf /\
      msgpack_checked_msgpack_validate_exact_typed buf pos end_ max_depth max_items flags = end_) /\
    ((pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf) ->
      msgpack_checked_msgpack_valid_p_typed buf pos end_ max_depth max_items flags = false) := by
  simp only [msgpack_checked_msgpack_valid_p_typed]; refine (.intro ?_ (fun h => ?_))
  . repeat' split
    all_goals simp only [decide_eq_true_eq, Bool.false_eq_true]; constructor <;> intro <;> first | omega | contradiction
  . repeat' split
    all_goals first | rfl | omega

/-- `msgpack-validate-stream` bounds `-1`, empty `-2`, error propagation (`-3` on `0xc1`), budget `-5`, and 2-item
    acceptance. -/
theorem msgpack_validate_stream_sound_and_err_propagation (buf : List Int) (pos end_ max_depth max_items flags : Int) :
    ((pos < 0 \/ end_ < pos \/ end_ > aU8VecLenTyped buf \/ max_depth < 0 \/ max_depth > 1024 \/
      max_items <= 0 \/ flags < 0 \/ flags > 7) ->
      msgpack_checked_msgpack_validate_stream_typed buf pos end_ max_depth max_items flags = -1) /\
    ((0 <= pos /\ pos = end_ /\ end_ <= aU8VecLenTyped buf /\ 0 <= max_depth /\ max_depth <= 1024 /\
      0 < max_items /\ 0 <= flags /\ flags <= 7) ->
      msgpack_checked_msgpack_validate_stream_typed buf pos end_ max_depth max_items flags = -2) /\
    (0 <= pos -> pos + 2 <= end_ -> end_ <= aU8VecLenTyped buf -> 0 <= max_depth -> max_depth <= 1024 ->
      0 <= flags -> flags <= 7 ->
      aU8VecRefTyped buf pos = 1 -> aU8VecRefTyped buf (pos + 1) = 193 ->
      msgpack_checked_msgpack_validate_stream_typed buf pos end_ max_depth 10 flags = -3) /\
    (0 <= pos -> pos + 2 = end_ -> end_ <= aU8VecLenTyped buf -> 0 <= max_depth -> max_depth <= 1024 ->
      0 <= flags -> flags <= 7 ->
      aU8VecRefTyped buf pos = 1 -> aU8VecRefTyped buf (pos + 1) = 2 ->
      msgpack_checked_msgpack_validate_stream_typed buf pos end_ max_depth 1 flags = -5 /\
      msgpack_checked_msgpack_validate_stream_typed buf pos end_ max_depth 2 flags = end_) := by
  have hsn := msgpack_stack_len_and_new_exact max_depth
  refine (.intro (fun h => ?_) (.intro (fun h => ?_) (.intro (fun hp h2 he hm0 hm1 hf0 hf1 hb0 hb1 => ?_) (fun hp h2 he
      hm0 hm1 hf0 hf1 hb0 hb1 =>
    (.intro ?_ ?_))))); all_goals unfold msgpack_checked_msgpack_validate_stream_typed; dsimp only
  . rw [dite_t ((stream_guard ..).2 h)]
  . rw [dite_f (fun hc => by rw [stream_guard] at hc; omega), dite_t h.2.1]
  all_goals
    rw [dite_f (fun hc => by rw [stream_guard] at hc; omega), dite_f (by omega), msgpack_checked_val_loop_typed]
    have hl := (hsn.2 hm0 hm1).1; have hz := (hsn.2 hm0 hm1).2
    generalize msgpack_checked_msgpack_stack_new_typed max_depth = S at hl hz |-
    have hg : msgpack_checked_get_i64_typed (msgpack_checked_put_i64_typed S 0 0) 0 = 0 := by
      rw [get_i64_eq _ 0 (by omega) (by rw [put_i64_len]; omega), put_i64_ref S 0 0 0 (by omega) (by omega), ite_t rfl]
    simp (disch := omega) only [dite_f, (item_fix buf pos end_ 0 max_depth _ flags hp (by omega) (by omega)).1,
      (item_fix buf pos end_ 0 max_depth 0 flags hp (by omega) (by omega)).2 S, hg,
      Bool.not_true, Bool.false_eq_true, reduceDIte]
  . rw [msgpack_checked_val_loop_typed]
    have hc1 : msgpack_checked_val_item_next_typed buf (pos + 1) end_ 0 max_depth (10 - 1 - 1) flags = -3 := by
      unfold msgpack_checked_val_item_next_typed
      simp +decide (disch := omega) only [get_u8_eq, hb1, dite_f, msgpack_err_0xc1_hard_reject, reduceDIte]
    simp (disch := omega) only [dite_f, dite_t, hc1]
    have hfc := fail_clean_props (msgpack_checked_put_i64_typed S 0 0) 0 (-3) (by rw [put_i64_len]; omega)
      (fun i hi1 _ hil => by rw [put_i64_len] at hil; rw [put_i64_ref _ _ _ _ (by omega) hil, ite_f (by omega)]
                             exact hz i (by omega) (by omega))
    unfold msgpack_checked_msgpack_stack_rc_typed; rw [dite_t (by rw [hfc.1, put_i64_len]; omega), hfc.2.1]
  . have hput : forall c, msgpack_checked_msgpack_stack_rc_typed (msgpack_checked_put_i64_typed
        (msgpack_checked_put_i64_typed S 0 0) 0 c) = c := fun c => rc_put _ _ (by rw [put_i64_len]; omega)
    simp (disch := omega) only [dite_f, dite_t, hput]
  . rw [msgpack_checked_val_loop_typed]
    have hg2 : msgpack_checked_get_i64_typed (msgpack_checked_put_i64_typed (msgpack_checked_put_i64_typed S 0 0) 0 0)
        0 = 0 := by
      rw [get_i64_eq _ 0 (by omega) (by simp only [put_i64_len]; omega), put_i64_ref _ 0 0 0 (by omega)
        (by simp only [put_i64_len]; omega), ite_t rfl]
    simp (disch := omega) only [dite_f, dite_t, (item_fix buf (pos + 1) end_ 0 max_depth _ flags
      (by omega) (by omega) (by omega)).1, (item_fix buf (pos + 1) end_ 0 max_depth 0 flags (by omega) (by omega)
      (by omega)).2, hg2, Bool.not_true, Bool.false_eq_true, reduceDIte]
    rw [rc_put _ _ (by simp only [put_i64_len]; omega)]

/-! ## Section 6: Canonical Minimal-Width Size Helpers & 11 Checked Encoders -/
private theorem put_len (xs : List Int) (i b : Int) :
    aU8VecLenTyped (msgpack_checked_put_u8_typed xs i b) = aU8VecLenTyped xs := by
  unfold msgpack_checked_put_u8_typed; split <;> simp only [alien_u8Len_set]
private theorem w16_len (xs : List Int) (i v : Int) :
    aU8VecLenTyped (msgpack_checked_write_be16_typed xs i v) = aU8VecLenTyped xs := by
  simp only [msgpack_checked_write_be16_typed, put_len]
private theorem w32_len (xs : List Int) (i v : Int) :
    aU8VecLenTyped (msgpack_checked_write_be32_typed xs i v) = aU8VecLenTyped xs := by
  simp only [msgpack_checked_write_be32_typed, put_len]
private theorem ref_put_eq (xs : List Int) (i b : Int) (h0 : 0 <= i) (h1 : i < aU8VecLenTyped xs) (hb0 : 0 <= b)
    (hb1 : b <= 255) : aU8VecRefTyped (msgpack_checked_put_u8_typed xs i b) i = b := by
  rw [put_u8_eq xs i b h0 h1 hb0 hb1, alien_u8Ref_set_same xs i b h0 h1 hb0 hb1]
private theorem ref_put_ne (xs : List Int) (i b j : Int) (hj : 0 <= j) (hne : Not (j = i)) :
    aU8VecRefTyped (msgpack_checked_put_u8_typed xs i b) j = aU8VecRefTyped xs j := by
  unfold msgpack_checked_put_u8_typed; split <;> rename_i h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  . exact alien_u8Ref_set_ne xs i j b (by omega) hj hne
  . rfl
private theorem ref_w16_out (xs : List Int) (i v j : Int) (hj : 0 <= j) (ho : j < i \/ i + 2 <= j) :
    aU8VecRefTyped (msgpack_checked_write_be16_typed xs i v) j = aU8VecRefTyped xs j := by
  simp (disch := omega) only [msgpack_checked_write_be16_typed, ref_put_ne]
private theorem ref_w32_out (xs : List Int) (i v j : Int) (hj : 0 <= j) (ho : j < i \/ i + 4 <= j) :
    aU8VecRefTyped (msgpack_checked_write_be32_typed xs i v) j = aU8VecRefTyped xs j := by
  simp (disch := omega) only [msgpack_checked_write_be32_typed, ref_put_ne]
private theorem r16_w16 (xs : List Int) (i v : Int) (h0 : 0 <= i) (h1 : i + 2 <= aU8VecLenTyped xs) (hv0 : 0 <= v)
    (hv1 : v <= 65535) : msgpack_checked_read_be16_typed (msgpack_checked_write_be16_typed xs i v) i = v := by
  simp (disch := (try simp only [put_len]); omega) only [msgpack_checked_read_be16_typed, get_u8_eq,
    msgpack_checked_write_be16_typed, ref_put_eq, ref_put_ne, alien_fdiv_pos_eq, alien_fmod_pos_eq]; omega
private theorem r32_w32 (xs : List Int) (i v : Int) (h0 : 0 <= i) (h1 : i + 4 <= aU8VecLenTyped xs) (hv0 : 0 <= v)
    (hv1 : v <= 4294967295) : msgpack_checked_read_be32_typed (msgpack_checked_write_be32_typed xs i v) i = v := by
  simp (disch := (try simp only [put_len]); omega) only [msgpack_checked_read_be32_typed, get_u8_eq,
    msgpack_checked_write_be32_typed, ref_put_eq, ref_put_ne, alien_fdiv_pos_eq, alien_fmod_pos_eq]; omega
private theorem r32_w32_out (xs : List Int) (i v j : Int) (hj : 0 <= j) (ho : j + 4 <= i) :
    msgpack_checked_read_be32_typed (msgpack_checked_write_be32_typed xs i v) j =
      msgpack_checked_read_be32_typed xs j := by
  simp only [msgpack_checked_read_be32_typed, msgpack_checked_get_u8_typed, w32_len]
  simp (disch := omega) only [ref_w32_out]

private theorem neg_fixint {buf : List Int} {pos end_ b flags : Int} (h0 : 224 <= b) :
    msgpack_checked_validate_scalar_typed buf pos end_ b flags = pos + 1 := by
  rw [msgpack_checked_validate_scalar_typed, dite_f (by omega)]; unfold msgpack_checked_validate_scalar_hi_typed
  repeat rw [dite_f (by omega)]
private theorem be_put (xs : List Int) (i b p : Int) (hp : 0 <= p) :
    (p + 2 <= i -> be16 (msgpack_checked_put_u8_typed xs i b) p = be16 xs p) /\
    (p + 4 <= i -> be32 (msgpack_checked_put_u8_typed xs i b) p = be32 xs p) := by
  refine .intro (fun h => ?_) (fun h => ?_) <;> simp only [be16, be32] <;> simp (disch := omega) only [ref_put_ne]
private theorem enc_u8 (out : List Int) (wp t v : Int) (h0 : 0 <= wp) (h1 : wp + 2 <= aU8VecLenTyped out)
    (ht : 0 <= t /\ t <= 255) (hv : 0 <= v /\ v <= 255) :
    let w := msgpack_checked_put_u8_typed (msgpack_checked_put_u8_typed out wp t) (wp + 1) v
    aU8VecLenTyped w = aU8VecLenTyped out /\ aU8VecRefTyped w wp = t /\ aU8VecRefTyped w (wp + 1) = v :=
  .intro (by simp only [put_len]) (.intro (by rw [ref_put_ne _ _ _ _ h0 (by omega), ref_put_eq _ _ _ h0 (by omega)
    ht.1 ht.2]) (ref_put_eq _ _ _ (by omega) (by rw [put_len]; omega) hv.1 hv.2))
private theorem enc_16 (out : List Int) (wp t v : Int) (h0 : 0 <= wp) (h1 : wp + 3 <= aU8VecLenTyped out)
    (ht : 0 <= t /\ t <= 255) (hv : 0 <= v /\ v <= 65535) :
    let w := msgpack_checked_write_be16_typed (msgpack_checked_put_u8_typed out wp t) (wp + 1) v
    aU8VecLenTyped w = aU8VecLenTyped out /\ aU8VecRefTyped w wp = t /\ be16 w (wp + 1) = v :=
  .intro (by simp only [w16_len, put_len]) (.intro (by rw [ref_w16_out _ _ _ _ h0 (by omega), ref_put_eq _ _ _ h0
    (by omega) ht.1 ht.2]) (by rw [<- read_be16_eq _ _ (by omega) (by simp only [w16_len, put_len]; omega),
    r16_w16 _ _ _ (by omega) (by rw [put_len]; omega) hv.1 hv.2]))
private theorem enc_32 (out : List Int) (wp t v : Int) (h0 : 0 <= wp) (h1 : wp + 5 <= aU8VecLenTyped out)
    (ht : 0 <= t /\ t <= 255) (hv : 0 <= v /\ v <= 4294967295) :
    let w := msgpack_checked_write_be32_typed (msgpack_checked_put_u8_typed out wp t) (wp + 1) v
    aU8VecLenTyped w = aU8VecLenTyped out /\ aU8VecRefTyped w wp = t /\ be32 w (wp + 1) = v :=
  .intro (by simp only [w32_len, put_len]) (.intro (by rw [ref_w32_out _ _ _ _ h0 (by omega), ref_put_eq _ _ _ h0
    (by omega) ht.1 ht.2]) (by rw [<- read_be32_eq _ _ (by omega) (by simp only [w32_len, put_len]; omega),
    r32_w32 _ _ _ (by omega) (by rw [put_len]; omega) hv.1 hv.2]))
private theorem enc_64 (out : List Int) (wp t hi lo : Int) (h0 : 0 <= wp) (h1 : wp + 9 <= aU8VecLenTyped out)
    (ht : 0 <= t /\ t <= 255) (hh : 0 <= hi /\ hi <= 4294967295) (hl : 0 <= lo /\ lo <= 4294967295) :
    let w := msgpack_checked_write_be32_typed (msgpack_checked_write_be32_typed (msgpack_checked_put_u8_typed out wp t)
      (wp + 1) hi) (wp + 5) lo
    aU8VecLenTyped w = aU8VecLenTyped out /\ aU8VecRefTyped w wp = t /\ be32 w (wp + 1) = hi /\ be32 w (wp + 5) = lo :=
  have e := enc_32 out wp t hi h0 (by omega) ht hh
  .intro (by rw [w32_len, e.1]) (.intro (by rw [ref_w32_out _ _ _ _ h0 (by omega), e.2.1]) (.intro (by
    rw [<- read_be32_eq _ _ (by omega) (by rw [w32_len, e.1]; omega), r32_w32_out _ _ _ _ (by omega) (by omega),
    read_be32_eq _ _ (by omega) (by rw [e.1]; omega), e.2.2]) (by rw [<- read_be32_eq _ _ (by omega)
    (by rw [w32_len, e.1]; omega), r32_w32 _ _ _ (by omega) (by rw [e.1]; omega) hl.1 hl.2])))

/-- Exact piecewise byte-length formulas for all 7 canonical MessagePack size helpers. -/
theorem msgpack_encoder_sizes_exact :
    (forall hi lo, msgpack_checked_msgpack_uint_size_typed hi lo =
      if hi < 0 \/ hi > 4294967295 \/ lo < 0 \/ lo > 4294967295 then 0
      else if hi > 0 then 9
      else if lo < 128 then 1
      else if lo < 256 then 2
      else if lo < 65536 then 3 else 5) /\
    (forall v, msgpack_checked_msgpack_sint_size_typed v =
      if v < -1152921504606846976 \/ v > 1152921504606846975 then 0
      else if v >= 0 then
        if v >= 4294967296 then 9 else if v < 128 then 1 else if v < 256 then 2 else if v < 65536 then 3 else 5
      else if v >= -32 then 1 else if v >= -128 then 2 else if v >= -32768 then 3 else if v >= -2147483648 then 5 else
        9) /\
    (forall n, msgpack_checked_msgpack_str_hdr_size_typed n =
      if n < 0 \/ n > 4294967295 then 0 else if n < 32 then 1 else if n < 256 then 2 else if n < 65536 then 3 else 5) /\
    (forall n, msgpack_checked_msgpack_bin_hdr_size_typed n =
      if n < 0 \/ n > 4294967295 then 0 else if n < 256 then 2 else if n < 65536 then 3 else 5) /\
    (forall n, msgpack_checked_msgpack_array_hdr_size_typed n =
      if n < 0 \/ n > 4294967295 then 0 else if n < 16 then 1 else if n < 65536 then 3 else 5) /\
    (forall n, msgpack_checked_msgpack_map_hdr_size_typed n = msgpack_checked_msgpack_array_hdr_size_typed n) /\
    (forall n, msgpack_checked_msgpack_ext_hdr_size_typed n =
      if n < 0 \/ n > 4294967295 then 0
      else if n = 1 \/ n = 2 \/ n = 4 \/ n = 8 \/ n = 16 then 2
      else if n < 256 then 3 else if n < 65536 then 4 else 6) := by
  refine (.intro (fun hi lo => ?_) (.intro (fun v => ?_) (.intro (fun n => ?_) (.intro (fun n => ?_) (.intro
    (fun n => ?_) (.intro (fun _ => rfl) (fun n => ?_))))))) <;>
    simp only [msgpack_checked_msgpack_uint_size_typed, msgpack_checked_msgpack_sint_size_typed,
      msgpack_checked_msgpack_str_hdr_size_typed, msgpack_checked_msgpack_bin_hdr_size_typed,
      msgpack_checked_msgpack_array_hdr_size_typed, msgpack_checked_msgpack_ext_hdr_size_typed, Bool.or_eq_true,
      decide_eq_true_eq, dite_eq_ite, or_assoc, alien_fdiv_pos_eq _ 4294967296 (by omega),
      alien_fmod_pos_eq _ 4294967296 (by omega)]
  refine ite_congr rfl (fun _ => rfl) (fun hr => ite_congr rfl (fun hv => ?_) (fun _ => rfl))
  rw [ite_f (by omega)]; repeat' first | (apply ite_congr; (apply propext; omega)) | (intro _) | rfl

/-- Exact bounds guard, byte output, and strict roundtrip validation for `msgpack-encode-nil-into` and
    `msgpack-encode-bool-into`. -/
theorem msgpack_encode_nil_bool_roundtrip (out : List Int) (wp : Int) (v : Bool) :
    ((wp < 0 \/ wp + 1 > aU8VecLenTyped out) ->
      msgpack_checked_msgpack_encode_nil_into_typed out wp = out /\
      msgpack_checked_msgpack_encode_bool_into_typed out wp v = out) /\
    (0 <= wp -> wp + 1 <= aU8VecLenTyped out ->
      let w0 := msgpack_checked_msgpack_encode_nil_into_typed out wp
      let w1 := msgpack_checked_msgpack_encode_bool_into_typed out wp v
      aU8VecLenTyped w0 = aU8VecLenTyped out /\ aU8VecRefTyped w0 wp = 192 /\
      msgpack_checked_validate_scalar_typed w0 wp (wp + 1) (aU8VecRefTyped w0 wp) 7 = wp + 1 /\
      aU8VecLenTyped w1 = aU8VecLenTyped out /\ aU8VecRefTyped w1 wp = (if v then 195 else 194) /\
      msgpack_checked_validate_scalar_typed w1 wp (wp + 1) (aU8VecRefTyped w1 wp) 7 = wp + 1) := by
  have hlen := alien_u8Len_nonneg out
  refine (.intro (fun h => ?_) (fun hwp0 hfit => ?_)) <;>
    simp only [msgpack_checked_msgpack_encode_nil_into_typed, msgpack_checked_msgpack_encode_bool_into_typed]
  . rw [dite_f (by rw [check_span_iff]; omega), dite_f (by rw [check_span_iff]; omega)]; exact (.intro rfl rfl)
  . rw [dite_t ((check_span_iff ..).2 (by omega)), dite_t ((check_span_iff ..).2 (by omega))]
    cases v <;> simp only [Bool.false_eq_true, reduceDIte] <;> simp (disch := omega) only [put_len, ref_put_eq,
        true_and]
    all_goals simp +decide only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_lo_typed,
        msgpack_checked_validate_scalar_hi_typed, canon_flag, reduceDIte, reduceIte]

/-- Exact fail-closed bounds & strict canonical roundtrip validation for `msgpack-encode-uint-into`. -/
theorem msgpack_encode_uint_roundtrip (out : List Int) (wp hi lo : Int) :
    let sz := msgpack_checked_msgpack_uint_size_typed hi lo
    ((sz = 0 \/ wp < 0 \/ wp + sz > aU8VecLenTyped out) ->
      msgpack_checked_msgpack_encode_uint_into_typed out wp hi lo = out) /\
    (sz > 0 -> 0 <= wp -> wp + sz <= aU8VecLenTyped out ->
      let w := msgpack_checked_msgpack_encode_uint_into_typed out wp hi lo
      aU8VecLenTyped w = aU8VecLenTyped out /\
      msgpack_checked_validate_scalar_typed w wp (wp + sz) (aU8VecRefTyped w wp) 7 = wp + sz) := by
  have hlen := alien_u8Len_nonneg out; have hsz := msgpack_encoder_sizes_exact.1 hi lo
  have hv := msgpack_err_uint_canon_exact; unfold msgpack_checked_msgpack_encode_uint_into_typed; dsimp only
  refine (.intro (fun h => dite_t ?_) (fun hpos hw hfit => ?_))
  . simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]; omega
  rw [dite_f (by simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]; omega)]
  generalize msgpack_checked_msgpack_uint_size_typed hi lo = sz at hsz hpos hfit |-
  have hr : Not (hi < 0 \/ hi > 4294967295 \/ lo < 0 \/ lo > 4294967295) := fun h => by rw [ite_t h] at hsz; omega
  rw [ite_f hr] at hsz; by_cases h : hi > 0
  . rw [ite_t h] at hsz; subst hsz; simp only [Int.reduceEq, reduceDIte]
    have e := enc_64 out wp 207 hi lo hw hfit (by omega) (by omega) (by omega)
    rw [e.1, e.2.1, (hv _ wp _ 7 hw (by omega)).2.2.2, e.2.2.1, ite_f (by omega), ite_f (by omega)]
    exact .intro rfl rfl
  rw [ite_f h] at hsz; by_cases h : lo < 128
  . rw [ite_t h] at hsz; subst hsz; simp only [Int.reduceEq, reduceDIte]
    rw [put_len, ref_put_eq _ _ _ hw (by omega) (by omega) (by omega)]; refine .intro rfl ?_
    simp only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_lo_typed]
    rw [dite_t (by omega), dite_t (by omega)]
  rw [ite_f h] at hsz; by_cases h : lo < 256
  . rw [ite_t h] at hsz; subst hsz; simp only [Int.reduceEq, reduceDIte]
    have e := enc_u8 out wp 204 lo hw hfit (by omega) (by omega)
    rw [e.1, e.2.1, (hv _ wp _ 7 hw (by omega)).1, e.2.2, ite_f (by omega), ite_f (by omega)]; exact .intro rfl rfl
  rw [ite_f h] at hsz; by_cases h : lo < 65536 <;> simp only [h, reduceIte] at hsz <;> subst hsz <;>
    simp only [Int.reduceEq, reduceDIte]
  . have e := enc_16 out wp 205 lo hw hfit (by omega) (by omega)
    rw [e.1, e.2.1, (hv _ wp _ 7 hw (by omega)).2.1, e.2.2, ite_f (by omega), ite_f (by omega)]; exact .intro rfl rfl
  . have e := enc_32 out wp 206 lo hw hfit (by omega) (by omega)
    rw [e.1, e.2.1, (hv _ wp _ 7 hw (by omega)).2.2.1, e.2.2, ite_f (by omega), ite_f (by omega)]; exact .intro rfl rfl

/-- Exact fail-closed bounds & strict canonical roundtrip validation for `msgpack-encode-sint-into`. -/
theorem msgpack_encode_sint_roundtrip (out : List Int) (wp v : Int) :
    let sz := msgpack_checked_msgpack_sint_size_typed v
    ((sz = 0 \/ wp < 0 \/ wp + sz > aU8VecLenTyped out) ->
      msgpack_checked_msgpack_encode_sint_into_typed out wp v = out) /\
    (sz > 0 -> 0 <= wp -> wp + sz <= aU8VecLenTyped out ->
      let w := msgpack_checked_msgpack_encode_sint_into_typed out wp v
      aU8VecLenTyped w = aU8VecLenTyped out /\
      msgpack_checked_validate_scalar_typed w wp (wp + sz) (aU8VecRefTyped w wp) 7 = wp + sz) := by
  have hlen := alien_u8Len_nonneg out; have hsz := msgpack_encoder_sizes_exact.2.1 v
  unfold msgpack_checked_msgpack_encode_sint_into_typed; dsimp only
  refine (.intro (fun h => dite_t
      (by simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff];
          omega)) (fun hpos hw hfit => ?_))
  have hr : -1152921504606846976 <= v /\ v <= 1152921504606846975 := by rw [hsz] at hpos; split at hpos <;> omega
  by_cases hv : v >= 0
  . have hs : msgpack_checked_msgpack_sint_size_typed v = msgpack_checked_msgpack_uint_size_typed
        (Int.fdiv v 4294967296) (Int.fmod v 4294967296) := by
      simp only [msgpack_checked_msgpack_sint_size_typed, Bool.or_eq_true, decide_eq_true_eq]
      rw [dite_f (by omega), dite_t hv]
    rw [hs] at hpos hfit |-; rw [dite_f
        (by simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff];
            omega), dite_t hv]; exact (msgpack_encode_uint_roundtrip ..).2 hpos hw hfit
  rw [dite_f (by simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]; omega), dite_f hv]
  have hc := msgpack_err_sint_canon_exact
  generalize msgpack_checked_msgpack_sint_size_typed v = sz at hsz hpos hfit |-
  rw [ite_f (by omega), ite_f hv] at hsz; by_cases h : v >= -32
  . rw [ite_t h] at hsz; subst hsz; simp only [Int.reduceEq, reduceDIte]
    rw [put_len, ref_put_eq _ _ _ hw (by omega) (by omega) (by omega)]; exact .intro rfl (neg_fixint (by omega))
  rw [ite_f h] at hsz; by_cases h : v >= -128
  . rw [ite_t h] at hsz; subst hsz; simp only [Int.reduceEq, reduceDIte]
    have e := enc_u8 out wp 208 (256 + v) hw hfit (by omega) (by omega)
    rw [e.1, e.2.1, (hc _ wp _ 7 hw (by omega)).1, e.2.2, ite_f (by omega), ite_f (by omega)]; exact .intro rfl rfl
  rw [ite_f h] at hsz; by_cases h : v >= -32768
  . rw [ite_t h] at hsz; subst hsz; simp only [Int.reduceEq, reduceDIte]
    have e := enc_16 out wp 209 (65536 + v) hw hfit (by omega) (by omega)
    rw [e.1, e.2.1, (hc _ wp _ 7 hw (by omega)).2.1, e.2.2, ite_f (by omega), ite_f (by omega)]; exact .intro rfl rfl
  rw [ite_f h] at hsz; by_cases h : v >= -2147483648 <;> simp only [h, reduceIte] at hsz <;> subst hsz <;>
    simp only [Int.reduceEq, reduceDIte]
  . have e := enc_32 out wp 210 (4294967296 + v) hw hfit (by omega) (by omega)
    rw [e.1, e.2.1, (hc _ wp _ 7 hw (by omega)).2.2.1, e.2.2, ite_f (by omega), ite_f (by omega)]; exact .intro rfl rfl
  . simp only [alien_fdiv_pos_eq _ 4294967296 (by omega), alien_fmod_pos_eq _ 4294967296 (by omega)]
    have e := enc_64 out wp 211 (4294967295 - (-1 - v) / 4294967296) (4294967295 - (-1 - v) % 4294967296) hw hfit
      (by omega) (.intro (by omega) (by omega)) (.intro (by omega) (by omega))
    rw [e.1, e.2.1, (hc _ wp _ 7 hw (by omega)).2.2.2, e.2.2.1, e.2.2.2, ite_f (by omega), ite_f (by omega)]
    exact .intro rfl rfl
private theorem rfc3629_step_shift (src dst : List Int) (sp wp len : Int)
    (hsp0 : 0 <= sp) (hwp0 : 0 <= wp)
    (hsrc : sp + len <= aU8VecLenTyped src) (hdst : wp + len <= aU8VecLenTyped dst)
    (heq : forall k, 0 <= k -> k < len -> aU8VecRefTyped dst (wp + k) = aU8VecRefTyped src (sp + k)) :
    Rfc3629Step dst wp (wp + len) = Rfc3629Step src sp (sp + len) := by
  unfold Rfc3629Step; by_cases hpos : 0 < len
  . have e0 := heq 0 (by omega) hpos; rw [Int.add_zero, Int.add_zero] at e0
    have e1 := heq 1 (by omega); have e2 := heq 2 (by omega); have e3 := heq 3 (by omega)
    have l : forall k, 0 <= k -> k < len -> wp + k < aU8VecLenTyped dst := fun k _ _ => by omega
    have m : forall k, 0 <= k -> k < len -> sp + k < aU8VecLenTyped src := fun k _ _ => by omega
    simp only [e0, show 0 <= wp /\ wp < wp + len /\ wp < aU8VecLenTyped dst by omega,
      show 0 <= sp /\ sp < sp + len /\ sp < aU8VecLenTyped src by omega, reduceIte, Int.add_le_add_iff_left]
    rcases (show len = 1 \/ len = 2 \/ len = 3 \/ 4 <= len by omega) with h | h | h | h
    . subst h; simp only [Int.reduceLE, false_and, and_false, reduceIte]
    . subst h; simp only [e1 (by omega), show wp + 1 < aU8VecLenTyped dst by omega,
        show sp + 1 < aU8VecLenTyped src by omega, Int.reduceLE, true_and, false_and, reduceIte]
    . subst h; simp only [e1 (by omega), e2 (by omega), show wp + 1 < aU8VecLenTyped dst by omega,
        show sp + 1 < aU8VecLenTyped src by omega, show wp + 2 < aU8VecLenTyped dst by omega,
        show sp + 2 < aU8VecLenTyped src by omega, Int.reduceLE, true_and, false_and, reduceIte]
    . simp only [e1 (by omega), e2 (by omega), e3 (by omega), show wp + 1 < aU8VecLenTyped dst by omega,
        show sp + 1 < aU8VecLenTyped src by omega, show wp + 2 < aU8VecLenTyped dst by omega,
        show sp + 2 < aU8VecLenTyped src by omega, show wp + 3 < aU8VecLenTyped dst by omega,
        show sp + 3 < aU8VecLenTyped src by omega, show 2 <= len by omega, show 3 <= len by omega, h, true_and]
  . simp only [show Not (0 <= wp /\ wp < wp + len /\ wp < aU8VecLenTyped dst) by omega,
      show Not (0 <= sp /\ sp < sp + len /\ sp < aU8VecLenTyped src) by omega, reduceIte]
private theorem rfc3629_valid_shift {src : List Int} {sp send : Int} (hv : Rfc3629Valid src sp send) :
    forall (dst : List Int) (wp : Int),
      0 <= sp -> 0 <= wp -> send <= aU8VecLenTyped src -> wp + (send - sp) <= aU8VecLenTyped dst ->
      (forall k, 0 <= k -> k < send - sp -> aU8VecRefTyped dst (wp + k) = aU8VecRefTyped src (sp + k)) ->
      Rfc3629Valid dst wp (wp + (send - sp)) := by
  induction hv with
  | empty p =>
    intro dst wp _ _ _ _ _
    simp only [Int.sub_self, Int.add_zero]
    exact Rfc3629Valid.empty wp
  | step i end_ k hk hk1 hle hrest ih =>
    intro dst wp hi0 hwp0 hend hdst heq
    have hs := rfc3629_step_shift src dst i wp (end_ - i) hi0 hwp0 (by omega) hdst heq
    rw [show i + (end_ - i) = end_ by omega, hk] at hs
    have hnext := ih dst (wp + k) (by omega) (by omega) hend (by omega) (fun j hj0 hj1 => by
      have h := heq (k + j) (by omega) (by omega)
      rw [show wp + (k + j) = wp + k + j by omega, show i + (k + j) = i + k + j by omega] at h
      exact h)
    rw [show wp + k + (end_ - (i + k)) = wp + (end_ - i) by omega] at hnext
    exact Rfc3629Valid.step wp (wp + (end_ - i)) k hs hk1 (by omega) hnext
private theorem copy_facts (o1 src : List Int) (q sp n : Int) (h : n >= 0) (hq : 0 <= q)
    (hfit : q + n <= aU8VecLenTyped o1) (hsp0 : 0 <= sp) (hsp1 : sp + n <= aU8VecLenTyped src) :
    let w := msgpack_checked_copy_u8_span_typed o1 q src sp n h
    aU8VecLenTyped w = aU8VecLenTyped o1 /\ (forall j, 0 <= j -> j < q -> aU8VecRefTyped w j = aU8VecRefTyped o1 j) /\
    (Rfc3629Valid src sp (sp + n) -> Rfc3629Valid w q (q + n)) := by
  generalize hm0 : n.toNat = m; have hm : n = (m : Int) := by omega
  subst hm; have hcp := copy_u8_span_props m o1 q src sp hq hfit hsp0 hsp1
  refine (.intro hcp.1 (.intro (fun j hj0 hj => hcp.2.1 j hj0 (by omega)) (fun hv => ?_)))
  have := rfc3629_valid_shift hv _ q hsp0 hq hsp1 (by rw [hcp.1]; omega) (fun k hk0 hk1 => hcp.2.2 k hk0 (by omega))
  rwa [show sp + (m : Int) - sp = m by omega] at this
private theorem copy_len {o1 src : List Int} {q sp n : Int} {h : n >= 0} (hq : 0 <= q)
    (hfit : q + n <= aU8VecLenTyped o1) (hsp0 : 0 <= sp) (hsp1 : sp + n <= aU8VecLenTyped src) :
    aU8VecLenTyped (msgpack_checked_copy_u8_span_typed o1 q src sp n h) = aU8VecLenTyped o1 :=
  (copy_facts o1 src q sp n h hq hfit hsp0 hsp1).1
private theorem copy_ref {o1 src : List Int} {q sp n j : Int} {h : n >= 0} (hq : 0 <= q)
    (hfit : q + n <= aU8VecLenTyped o1) (hsp0 : 0 <= sp) (hsp1 : sp + n <= aU8VecLenTyped src) (hj0 : 0 <= j)
    (hj : j < q) : aU8VecRefTyped (msgpack_checked_copy_u8_span_typed o1 q src sp n h) j = aU8VecRefTyped o1 j :=
  (copy_facts o1 src q sp n h hq hfit hsp0 hsp1).2.1 j hj0 hj
private theorem copy_be {o1 src : List Int} {q sp n : Int} {h : n >= 0} (hq : 0 <= q)
    (hfit : q + n <= aU8VecLenTyped o1) (hsp0 : 0 <= sp) (hsp1 : sp + n <= aU8VecLenTyped src) {p : Int} (hp : 0 <= p) :
    (p + 2 <= q -> be16 (msgpack_checked_copy_u8_span_typed o1 q src sp n h) p = be16 o1 p) /\
    (p + 4 <= q -> be32 (msgpack_checked_copy_u8_span_typed o1 q src sp n h) p = be32 o1 p) := by
  refine .intro (fun hq2 => ?_) (fun hq4 => ?_) <;> simp only [be16, be32] <;>
    simp (disch := omega) only [copy_ref hq hfit hsp0 hsp1]
private theorem fixstr_scalar (buf : List Int) (pos end_ n flags : Int) (h0 : 0 <= n) (h1 : n < 32) :
    msgpack_checked_validate_scalar_typed buf pos end_ (160 + n) flags =
      msgpack_checked_validate_str_body_typed buf (pos + 1) end_ n flags := by
  simp only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_lo_typed, Bool.and_eq_true,
    decide_eq_true_eq]; simp (disch := omega) only [dite_t, dite_f, add_sub_l]
private theorem str_body_copy {src : List Int} {sp n : Int} (hv : Rfc3629Valid src sp (sp + n)) {o1 : List Int}
    {q e flags : Int} {h : n >= 0} (hq : 0 <= q) (hfit : q + n <= aU8VecLenTyped o1) (hsp0 : 0 <= sp)
    (hsp1 : sp + n <= aU8VecLenTyped src) (he : e = q + n) :
    msgpack_checked_validate_str_body_typed (msgpack_checked_copy_u8_span_typed o1 q src sp n h) q e n flags =
      q + n := by
  have hc := copy_facts o1 src q sp n h hq hfit hsp0 hsp1
  subst he; exact ((msgpack_err_str_canon_and_utf8_exact _ 0 (q + n) flags (by omega) (by omega)).1 q n).2.2
    (by omega) (Or.inr (.intro hq (.intro (by omega) (.intro (by rw [hc.1]; omega) (hc.2.2 hv)))))

/-- Exact UTF-8 fail-closed guard, bounds guard, and strict roundtrip for `msgpack-encode-str-into` &
    `msgpack-encode-bin-into`. -/
theorem msgpack_encode_str_bin_guarded_roundtrip (out src : List Int) (wp sp n : Int) :
    let sh := msgpack_checked_msgpack_str_hdr_size_typed n
    let bh := msgpack_checked_msgpack_bin_hdr_size_typed n
    ((sh = 0 \/ sp < 0 \/ sp + n > aU8VecLenTyped src \/ wp < 0 \/ wp + sh + n > aU8VecLenTyped out \/
      Not (Rfc3629Valid src sp (sp + n))) ->
      msgpack_checked_msgpack_encode_str_into_typed out wp src sp n = out) /\
    (sh > 0 -> 0 <= sp -> sp + n <= aU8VecLenTyped src -> 0 <= wp -> wp + sh + n <= aU8VecLenTyped out ->
      Rfc3629Valid src sp (sp + n) ->
      let w := msgpack_checked_msgpack_encode_str_into_typed out wp src sp n
      aU8VecLenTyped w = aU8VecLenTyped out /\
      msgpack_checked_validate_scalar_typed w wp (wp + sh + n) (aU8VecRefTyped w wp) 7 = wp + sh + n) /\
    ((bh = 0 \/ sp < 0 \/ sp + n > aU8VecLenTyped src \/ wp < 0 \/ wp + bh + n > aU8VecLenTyped out) ->
      msgpack_checked_msgpack_encode_bin_into_typed out wp src sp n = out) /\
    (bh > 0 -> 0 <= sp -> sp + n <= aU8VecLenTyped src -> 0 <= wp -> wp + bh + n <= aU8VecLenTyped out ->
      let w := msgpack_checked_msgpack_encode_bin_into_typed out wp src sp n
      aU8VecLenTyped w = aU8VecLenTyped out /\
      msgpack_checked_validate_scalar_typed w wp (wp + bh + n) (aU8VecRefTyped w wp) 7 = wp + bh + n) := by
  have hlo := alien_u8Len_nonneg out; have hls := alien_u8Len_nonneg src
  have hsh := msgpack_encoder_sizes_exact.2.2.1 n; have hbh := msgpack_encoder_sizes_exact.2.2.2.1 n
  unfold msgpack_checked_msgpack_encode_str_into_typed msgpack_checked_msgpack_encode_bin_into_typed; dsimp only
  refine (.intro (fun h => dite_t ?_) (.intro (fun hpos hsp0 hsp1 hw hfit hv => ?_) (.intro
    (fun h => dite_t (by simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]; omega)) (fun
        hpos hsp0 hsp1 hw hfit => ?_))))
  . simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]
    by_cases hz : msgpack_checked_msgpack_str_hdr_size_typed n = 0; exact Or.inl hz
    rw [hsh] at hz; refine Or.inr (Classical.byContradiction fun hc => ?_); simp only [not_or, Classical.not_not] at hc
    rcases h with h | h | h | h | h | h <;> first | omega | exact h ((msgpack_utf8_valid_span_iff ..).1 hc.2.2).2.2.2
  . have hu := (msgpack_utf8_valid_span_iff src sp (sp + n)).2 (.intro hsp0 (.intro (by omega) (.intro hsp1 hv)))
    have hr : Not (n < 0 \/ n > 4294967295) := fun h => by rw [hsh, ite_t h] at hpos; omega
    have hg : forall k : Int, 0 < k -> wp + k + n <= aU8VecLenTyped out -> Not ((if _h :
        (!msgpack_checked_check_span_typed (aU8VecLenTyped src) sp n) = true then true else if _h :
        (!msgpack_checked_check_span_typed (aU8VecLenTyped out) wp (k + n)) = true then true
        else !msgpack_checked_msgpack_utf8_valid_span_p_typed src sp (sp + n)) = true) := fun k hk0 hk => by
      simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff, hu, Bool.true_eq_false,
        not_true_eq_false, or_false]; omega
    have hs := msgpack_err_str_canon_and_utf8_exact; rw [ite_f hr] at hsh; by_cases h : n < 32
    . rw [ite_t h] at hsh; simp only [hsh, Int.reduceEq, reduceDIte] at hfit |-; rw [dite_f (hg _ (by omega) hfit)]
      rw [copy_len (by omega) (by rw [put_len]; omega) hsp0 hsp1, put_len, copy_ref (by omega) (by rw [put_len]; omega)
        hsp0 hsp1 hw (by omega), ref_put_eq _ _ _ hw (by omega) (by omega) (by omega), fixstr_scalar _ _ _ _ _
        (by omega) h, str_body_copy hv (by omega) (by rw [put_len]; omega) hsp0 hsp1 (by omega)]
      exact .intro rfl (by omega)
    rw [ite_f h] at hsh; by_cases h : n < 256
    . rw [ite_t h] at hsh; simp only [hsh, Int.reduceEq, reduceDIte] at hfit |-; rw [dite_f (hg _ (by omega) hfit)]
      have e := enc_u8 out wp 217 n hw (by omega) (by omega) (by omega)
      rw [copy_len (by omega) (by omega) hsp0 hsp1, e.1, copy_ref (by omega) (by omega) hsp0 hsp1 hw (by omega), e.2.1,
        (hs _ wp _ 7 hw (by rw [copy_len (by omega) (by omega) hsp0 hsp1]; omega)).2.1, copy_ref (by omega)
        (by omega) hsp0 hsp1 (by omega) (by omega), e.2.2, ite_f (by omega), ite_f (by omega), str_body_copy hv
        (by omega) (by omega) hsp0 hsp1 (by omega)]; exact .intro rfl (by omega)
    rw [ite_f h] at hsh; by_cases h : n < 65536 <;> simp only [h, reduceIte] at hsh <;>
      simp only [hsh, Int.reduceEq, reduceDIte] at hfit |- <;> rw [dite_f (hg _ (by omega) hfit)]
    . have e := enc_16 out wp 218 n hw (by omega) (by omega) (by omega)
      rw [copy_len (by omega) (by omega) hsp0 hsp1, e.1, copy_ref (by omega) (by omega) hsp0 hsp1 hw (by omega), e.2.1,
        (hs _ wp _ 7 hw (by rw [copy_len (by omega) (by omega) hsp0 hsp1]; omega)).2.2.1, (copy_be (by omega)
        (by omega) hsp0 hsp1 (by omega)).1 (by omega), e.2.2, ite_f (by omega), ite_f (by omega), str_body_copy hv
        (by omega) (by omega) hsp0 hsp1 (by omega)]; exact .intro rfl (by omega)
    . have e := enc_32 out wp 219 n hw (by omega) (by omega) (by omega)
      rw [copy_len (by omega) (by omega) hsp0 hsp1, e.1, copy_ref (by omega) (by omega) hsp0 hsp1 hw (by omega), e.2.1,
        (hs _ wp _ 7 hw (by rw [copy_len (by omega) (by omega) hsp0 hsp1]; omega)).2.2.2, (copy_be (by omega)
        (by omega) hsp0 hsp1 (by omega)).2 (by omega), e.2.2, ite_f (by omega), ite_f (by omega), str_body_copy hv
        (by omega) (by omega) hsp0 hsp1 (by omega)]; exact .intro rfl (by omega)
  . have hg : forall k : Int, 0 < k -> wp + k + n <= aU8VecLenTyped out -> Not ((if _h :
        (!msgpack_checked_check_span_typed (aU8VecLenTyped src) sp n) = true then true
        else (!msgpack_checked_check_span_typed (aU8VecLenTyped out) wp (k + n))) = true) := fun k hk0 hk => by
      simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]; omega
    have hb := msgpack_err_bin_and_ext_canon_exact
    have hr : Not (n < 0 \/ n > 4294967295) := fun h => by rw [hbh, ite_t h] at hpos; omega
    rw [ite_f hr] at hbh; by_cases h : n < 256
    . rw [ite_t h] at hbh; simp only [hbh, Int.reduceEq, reduceDIte] at hfit |-; rw [dite_f (hg _ (by omega) hfit)]
      have e := enc_u8 out wp 196 n hw (by omega) (by omega) (by omega)
      rw [copy_len (by omega) (by omega) hsp0 hsp1, e.1, copy_ref (by omega) (by omega) hsp0 hsp1 hw (by omega), e.2.1,
        (hb _ wp _ 7 hw (by rw [copy_len (by omega) (by omega) hsp0 hsp1]; omega)).1, copy_ref (by omega) (by omega)
        hsp0 hsp1 (by omega) (by omega), e.2.2, ite_f (by omega), ite_f (by omega)]; exact .intro rfl (by omega)
    rw [ite_f h] at hbh; by_cases h : n < 65536 <;> simp only [h, reduceIte] at hbh <;>
      simp only [hbh, Int.reduceEq, reduceDIte] at hfit |- <;> rw [dite_f (hg _ (by omega) hfit)]
    . have e := enc_16 out wp 197 n hw (by omega) (by omega) (by omega)
      rw [copy_len (by omega) (by omega) hsp0 hsp1, e.1, copy_ref (by omega) (by omega) hsp0 hsp1 hw (by omega), e.2.1,
        (hb _ wp _ 7 hw (by rw [copy_len (by omega) (by omega) hsp0 hsp1]; omega)).2.1, (copy_be (by omega)
        (by omega) hsp0 hsp1 (by omega)).1 (by omega), e.2.2, ite_f (by omega), ite_f (by omega), ite_f (by omega)]
      exact .intro rfl (by omega)
    . have e := enc_32 out wp 198 n hw (by omega) (by omega) (by omega)
      rw [copy_len (by omega) (by omega) hsp0 hsp1, e.1, copy_ref (by omega) (by omega) hsp0 hsp1 hw (by omega), e.2.1,
        (hb _ wp _ 7 hw (by rw [copy_len (by omega) (by omega) hsp0 hsp1]; omega)).2.2.1, (copy_be (by omega)
        (by omega) hsp0 hsp1 (by omega)).2 (by omega), e.2.2, ite_f (by omega), ite_f (by omega), ite_f (by omega)]
      exact .intro rfl (by omega)

/-- Exact fail-closed bounds & canonical header roundtrip for `array-hdr`, `map-hdr`, and `ext-hdr` encoders. -/
theorem msgpack_encode_container_ext_hdr_roundtrip (out : List Int) (wp cnt ext_type elen : Int) :
    let ah := msgpack_checked_msgpack_array_hdr_size_typed cnt
    let eh := msgpack_checked_msgpack_ext_hdr_size_typed elen
    ((ah = 0 \/ wp < 0 \/ wp + ah > aU8VecLenTyped out) ->
      msgpack_checked_msgpack_encode_array_hdr_into_typed out wp cnt = out /\
      msgpack_checked_msgpack_encode_map_hdr_into_typed out wp cnt = out) /\
    (ah > 0 -> 0 <= wp -> wp + ah <= aU8VecLenTyped out ->
      let wa := msgpack_checked_msgpack_encode_array_hdr_into_typed out wp cnt
      let wm := msgpack_checked_msgpack_encode_map_hdr_into_typed out wp cnt
      aU8VecLenTyped wa = aU8VecLenTyped out /\
      msgpack_checked_container_children_typed wa wp (wp + ah) (aU8VecRefTyped wa wp) 7 = cnt /\
      aU8VecLenTyped wm = aU8VecLenTyped out /\
      msgpack_checked_container_children_typed wm wp (wp + ah) (aU8VecRefTyped wm wp) 7 = 2 * cnt) /\
    ((eh = 0 \/ ext_type < -128 \/ ext_type > 127 \/ wp < 0 \/ wp + eh > aU8VecLenTyped out) ->
      msgpack_checked_msgpack_encode_ext_hdr_into_typed out wp ext_type elen = out) /\
    (eh > 0 -> -128 <= ext_type -> ext_type <= 127 -> 0 <= wp -> wp + eh + elen <= aU8VecLenTyped out ->
      let we := msgpack_checked_msgpack_encode_ext_hdr_into_typed out wp ext_type elen
      aU8VecLenTyped we = aU8VecLenTyped out /\
      msgpack_checked_validate_scalar_typed we wp (wp + eh + elen) (aU8VecRefTyped we wp) 7 = wp + eh + elen) := by
  have hlen := alien_u8Len_nonneg out; have hc := msgpack_err_container_canon_and_eof_exact
  have hah := msgpack_encoder_sizes_exact.2.2.2.2.1 cnt; have heh := msgpack_encoder_sizes_exact.2.2.2.2.2.2 elen
  unfold msgpack_checked_msgpack_encode_array_hdr_into_typed msgpack_checked_msgpack_encode_map_hdr_into_typed
    msgpack_checked_msgpack_encode_ext_hdr_into_typed; dsimp only [msgpack_checked_msgpack_map_hdr_size_typed]
  refine (.intro (fun h => .intro (dite_t ?g1) (dite_t ?g2)) (.intro (fun hpos hw hfit => ?_) (.intro
    (fun h => dite_t ?g3) (fun hpos het0 het1 hw hfit => ?_))))
  case g1 | g2 | g3 => simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]; omega
  . have hg : Not ((if _h : msgpack_checked_msgpack_array_hdr_size_typed cnt = 0 then true else
        (!msgpack_checked_check_span_typed (aU8VecLenTyped out) wp (msgpack_checked_msgpack_array_hdr_size_typed cnt)))
        = true) := by simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]; omega
    simp only [dite_f hg]
    generalize msgpack_checked_msgpack_array_hdr_size_typed cnt = sz at hah hpos hfit |-
    have hr : Not (cnt < 0 \/ cnt > 4294967295) := fun h => by rw [ite_t h] at hah; omega
    rw [ite_f hr] at hah; by_cases h : cnt < 16
    . rw [ite_t h] at hah; subst hah; simp only [Int.reduceEq, reduceDIte]
      rw [put_len, put_len, ref_put_eq _ _ _ hw (by omega) (by omega) (by omega), ref_put_eq _ _ _ hw (by omega)
        (by omega) (by omega), (hc _ wp _ 7 hw (by rw [put_len]; omega)).2.1 _ (by omega) (by omega),
        (hc _ wp _ 7 hw (by rw [put_len]; omega)).1 _ (by omega) (by omega)]; omega
    rw [ite_f h] at hah; by_cases h : cnt < 65536 <;> simp only [h, reduceIte] at hah <;> subst hah <;>
      simp only [Int.reduceEq, reduceDIte]
    . have e := enc_16 out wp 220 cnt hw (by omega) (by omega) (by omega)
      have m := enc_16 out wp 222 cnt hw (by omega) (by omega) (by omega)
      rw [e.1, e.2.1, m.1, m.2.1, (hc _ wp _ 7 hw (by omega)).2.2.1, (hc _ wp _ 7 hw (by omega)).2.2.2.2.1, e.2.2,
        m.2.2, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega)]; omega
    . have e := enc_32 out wp 221 cnt hw (by omega) (by omega) (by omega)
      have m := enc_32 out wp 223 cnt hw (by omega) (by omega) (by omega)
      rw [e.1, e.2.1, m.1, m.2.1, (hc _ wp _ 7 hw (by omega)).2.2.2.1, (hc _ wp _ 7 hw (by omega)).2.2.2.2.2, e.2.2,
        m.2.2, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega)]; omega
  . rw [dite_f (by simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]; omega)]
    have hb := msgpack_err_bin_and_ext_canon_exact
    have hr : Not (elen < 0 \/ elen > 4294967295) := fun h => by rw [heh, ite_t h] at hpos; omega
    have htb : 0 <= (if _h : ext_type < 0 then ext_type + 256 else ext_type) /\
      (if _h : ext_type < 0 then ext_type + 256 else ext_type) <= 255 := by split <;> omega
    generalize (if _h : ext_type < 0 then ext_type + 256 else ext_type) = tb at htb |-
    generalize msgpack_checked_msgpack_ext_hdr_size_typed elen = sz at heh hpos hfit |-
    rw [ite_f hr] at heh; by_cases hf : elen = 1 \/ elen = 2 \/ elen = 4 \/ elen = 8 \/ elen = 16
    . rw [ite_t hf] at heh; subst heh
      rcases hf with h | h | h | h | h <;> subst h <;> simp only [Int.reduceEq, reduceDIte] <;>
        rw [(enc_u8 out wp _ tb hw (by omega) (by omega) htb).1, (enc_u8 out wp _ tb hw (by omega) (by omega)
          htb).2.1] <;> refine .intro rfl ?_ <;>
        simp only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_hi_typed, Int.reduceLE,
          Int.reduceEq, reduceDIte] <;> split <;> omega
    rw [ite_f hf] at heh; rw [dite_f (by omega), dite_f (by omega), dite_f (by omega), dite_f (by omega),
      dite_f (by omega)]; by_cases h : elen < 256
    . rw [ite_t h] at heh; subst heh; rw [dite_t h]
      have e := enc_u8 out wp 199 elen hw (by omega) (by omega) (by omega)
      rw [put_len, e.1, ref_put_ne _ (wp + 2) tb wp hw (by omega), e.2.1,
        (hb _ wp _ 7 hw (by rw [put_len]; omega)).2.2.2.1, ref_put_ne _ (wp + 2) tb (wp + 1) (by omega) (by omega),
        e.2.2, ite_f (by omega), ite_f (by unfold MsgpackCanonExt8Len; omega), ite_f (by omega)]; exact .intro rfl rfl
    rw [ite_f h] at heh; by_cases h2 : elen < 65536 <;> simp only [h2, reduceIte] at heh <;> subst heh <;>
      rw [dite_f h] <;> simp only [h2, reduceDIte]
    . have e := enc_16 out wp 200 elen hw (by omega) (by omega) (by omega)
      rw [put_len, e.1, ref_put_ne _ (wp + 3) tb wp hw (by omega), e.2.1,
        (hb _ wp _ 7 hw (by rw [put_len]; omega)).2.2.2.2.1, (be_put _ _ _ _ (by omega)).1 (by omega), e.2.2,
        ite_f (by omega), ite_f (by omega), ite_f (by omega)]; exact .intro rfl rfl
    . have e := enc_32 out wp 201 elen hw (by omega) (by omega) (by omega)
      rw [put_len, e.1, ref_put_ne _ (wp + 5) tb wp hw (by omega), e.2.1,
        (hb _ wp _ 7 hw (by rw [put_len]; omega)).2.2.2.2.2.1, (be_put _ _ _ _ (by omega)).2 (by omega), e.2.2,
        ite_f (by omega), ite_f (by omega), ite_f (by omega)]; exact .intro rfl rfl

/-- Exact NaN fail-closed guard, bounds guard, and roundtrip validation for `f32-bits-into` and `f64-bits-into`. -/
theorem msgpack_encode_float_bits_nan_guarded_roundtrip (out : List Int) (wp bits hi lo : Int) (reject_nan : Bool) :
    ((bits < 0 \/ bits > 4294967295 \/ (reject_nan = true /\ Ieee754F32NaN bits) \/ wp < 0 \/ wp + 5 > aU8VecLenTyped
      out) ->
      msgpack_checked_msgpack_encode_f32_bits_into_typed out wp bits reject_nan = out) /\
    (0 <= bits -> bits <= 4294967295 -> Not (Ieee754F32NaN bits) -> 0 <= wp -> wp + 5 <= aU8VecLenTyped out ->
      let w := msgpack_checked_msgpack_encode_f32_bits_into_typed out wp bits reject_nan
      aU8VecLenTyped w = aU8VecLenTyped out /\
      msgpack_checked_validate_scalar_typed w wp (wp + 5) (aU8VecRefTyped w wp) 7 = wp + 5) /\
    ((hi < 0 \/ hi > 4294967295 \/ lo < 0 \/ lo > 4294967295 \/ (reject_nan = true /\ Ieee754F64NaN hi lo) \/
      wp < 0 \/ wp + 9 > aU8VecLenTyped out) ->
      msgpack_checked_msgpack_encode_f64_bits_into_typed out wp hi lo reject_nan = out) /\
    (0 <= hi -> hi <= 4294967295 -> 0 <= lo -> lo <= 4294967295 -> Not (Ieee754F64NaN hi lo) -> 0 <= wp -> wp + 9 <=
      aU8VecLenTyped out ->
      let w := msgpack_checked_msgpack_encode_f64_bits_into_typed out wp hi lo reject_nan
      aU8VecLenTyped w = aU8VecLenTyped out /\
      msgpack_checked_validate_scalar_typed w wp (wp + 9) (aU8VecRefTyped w wp) 7 = wp + 9) := by
  have hlen := alien_u8Len_nonneg out; simp only [msgpack_checked_msgpack_encode_f32_bits_into_typed]
  unfold msgpack_checked_msgpack_encode_f64_bits_into_typed
  refine (.intro (fun h => dite_t ?_) (.intro (fun hb0 hb1 hnn hwp0 hfit => ?_) (.intro (fun h => dite_t ?_) (fun hh0
      hh1 hl0 hl1 hnn hwp0 hfit => ?_))))
  all_goals simp only [dor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, check_span_iff]
  . rcases h with h | h | h | h | h <;> try omega
    exact Or.inr (Or.inr (Or.inl (by rw [dite_t h.1]; exact (msgpack_f32_nan_exact bits).2 h.2)))
  rotate_left
  . rcases h with h | h | h | h | h | h | h <;> try omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [dite_t h.1]; exact (msgpack_f64_nan_exact hi lo).2 h.2)))))
  all_goals
    rw [dite_f]; rotate_left
    . simp only [f32_nan_decide, f64_nan_decide, hnn, decide_false, Bool.false_eq_true, dite_eq_ite, ite_self, false_or]
      omega
    simp (disch := (try simp only [put_len, w16_len, w32_len]); omega) only [put_len, w16_len, w32_len, ref_put_eq,
        ref_put_ne, ref_w16_out, ref_w32_out, true_and]
    simp +decide only [msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_lo_typed,
      msgpack_checked_flag_no_nan_p_typed, f32_nan_decide, f64_nan_decide, alien_fdiv_pos_eq _ 2 (by decide),
      alien_fmod_pos_eq _ 2 (by decide), reduceDIte, reduceIte]
    simp (disch := (try simp only [put_len, w16_len, w32_len]); omega) only [r32_w32, r32_w32_out, hnn, decide_false,
      Bool.false_eq_true, ite_false, dite_eq_ite, ite_f]

/-- Container headers with positive child count `c` (`count` for arrays, `2 * count` for maps)
    push exact `c` onto `stk[sp + 1]` and set `stk[0] = sp + 1` in `val-step-stk`. -/
theorem msgpack_val_step_stk_pushes_exact_children
    (buf : List Int) (pos end_ sp flags : Int) (stk : List Int)
    (hpos : 0 <= pos) (hpos_lt : pos < aU8VecLenTyped buf)
    (hsp0 : 0 <= sp) (hstk : sp + 1 < aI64VecLenTyped stk)
    (hcont : MsgpackContainerByte (aU8VecRefTyped buf pos))
    (hc_pos : 0 < msgpack_checked_container_children_typed buf pos end_ (aU8VecRefTyped buf pos) flags) :
    let c := msgpack_checked_container_children_typed buf pos end_ (aU8VecRefTyped buf pos) flags
    let stk1 := msgpack_checked_val_step_stk_typed buf pos end_ sp flags stk
    aI64VecRefTyped stk1 0 = sp + 1 /\
    aI64VecRefTyped stk1 (sp + 1) = c := by
  dsimp only; unfold msgpack_checked_val_step_stk_typed; dsimp only; have hb := alien_u8Ref_bounds buf pos
  rw [get_u8_eq buf pos hpos hpos_lt, dite_t ((msgpack_format_byte_partition _ hb.1 hb.2).1.2 hcont), dite_t hc_pos,
    put_i64_ref _ _ _ _ (by omega) (by rw [put_i64_len]; omega), ite_t rfl,
    put_i64_ref _ _ _ _ (by omega) (by rw [put_i64_len]; omega), ite_f (by omega),
    put_i64_ref _ _ _ _ (by omega) hstk, ite_t rfl]; exact (.intro rfl rfl)
private def eval_clear_stack_top (stk : List Int) (sp : Int) : Nat -> List Int
  | 0 => stk
  | k + 1 =>
    if sp <= 0 then stk
    else eval_clear_stack_top (msgpack_checked_put_i64_typed stk sp 0) (sp - 1) k
private theorem eval_clear_stack_top_eq (stk : List Int) (sp : Int) (h : sp >= 0) :
    msgpack_checked_clear_stack_top_typed stk sp h = eval_clear_stack_top stk sp sp.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing stk with
  | zero => rw [msgpack_checked_clear_stack_top_typed]; simp [eval_clear_stack_top]
  | succ m ih =>
    rw [msgpack_checked_clear_stack_top_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_clear_stack_top]
    repeat' first | rfl | exact ih _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_fail_clean (stk : List Int) (sp code : Int) : List Int :=
  msgpack_checked_put_i64_typed
    (if sp > 0 then eval_clear_stack_top stk sp sp.toNat else eval_clear_stack_top stk 0 0) 0 code
private theorem eval_fail_clean_eq (stk : List Int) (sp code : Int) :
    msgpack_checked_fail_clean_typed stk sp code = eval_fail_clean stk sp code := by
  unfold msgpack_checked_fail_clean_typed eval_fail_clean
  by_cases h : sp > 0 <;> simp only [h, reduceDIte, reduceIte, eval_clear_stack_top_eq]; rfl
private def eval_unwind_stack (stk : List Int) (sp : Int) : Nat -> List Int
  | 0 => msgpack_checked_put_i64_typed stk 0 0
  | k + 1 =>
    if sp <= 0 then msgpack_checked_put_i64_typed stk 0 0
    else
      let r := msgpack_checked_get_i64_typed stk sp
      if r > 1 then msgpack_checked_put_i64_typed (msgpack_checked_put_i64_typed stk sp (r - 1)) 0 sp
      else eval_unwind_stack (msgpack_checked_put_i64_typed stk sp 0) (sp - 1) k
private theorem eval_unwind_stack_eq (stk : List Int) (sp : Int) (h : sp >= 0) :
    msgpack_checked_unwind_stack_typed stk sp h = eval_unwind_stack stk sp sp.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing stk with
  | zero => rw [msgpack_checked_unwind_stack_typed]; simp [eval_unwind_stack]
  | succ m ih =>
    rw [msgpack_checked_unwind_stack_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_unwind_stack]
    repeat' first | rfl | exact ih _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_utf8_loop (buf : List Int) (i end_ : Int) : Nat -> Bool
  | 0 => if i >= end_ then decide (i = end_) else false
  | k + 1 =>
    if i >= end_ then decide (i = end_)
    else
      let st := msgpack_checked_utf8_step_typed buf i end_
      if ((decide (st > 0)) && (decide (st <= end_ - i))) = true then
        eval_utf8_loop buf (i + st) end_ k
      else false
private theorem eval_utf8_loop_eq (buf : List Int) (i end_ rem : Int) (h : rem >= 0) :
    msgpack_checked_utf8_loop_typed buf i end_ rem h = eval_utf8_loop buf i end_ rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing i with
  | zero => rw [msgpack_checked_utf8_loop_typed]; simp [eval_utf8_loop]
  | succ m ih =>
    rw [msgpack_checked_utf8_loop_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_utf8_loop]
    repeat' first | rfl | exact ih _ (by omega) | (split <;> try simp only [*, reduceDIte, reduceIte])
private def eval_val_loop
    (itemFn : List Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int)
    (stepFn : List Int -> Int -> Int -> Int -> Int -> List Int -> List Int)
    (buf : List Int) (pos end_ sp max_depth budget flags : Int) (is_stream : Bool) (stk : List Int) : Nat -> List Int
  | 0 => eval_fail_clean stk sp (-2)
  | k + 1 =>
    if pos >= end_ then eval_fail_clean stk sp (-2)
    else
      let npos := itemFn buf pos end_ sp max_depth budget flags
      if npos < 0 then eval_fail_clean stk sp npos
      else
        let stk1 := stepFn buf pos end_ sp flags stk
        let nsp := msgpack_checked_get_i64_typed stk1 0
        if nsp > 0 then
          eval_val_loop itemFn stepFn buf npos end_ nsp max_depth
            (msgpack_checked_val_next_budget_typed buf pos end_ budget flags) flags is_stream stk1 k
        else if (!is_stream) = true then msgpack_checked_put_i64_typed stk1 0 npos
        else if npos = end_ then msgpack_checked_put_i64_typed stk1 0 end_
        else if budget <= 0 then msgpack_checked_put_i64_typed stk1 0 (-5)
        else eval_val_loop itemFn stepFn buf npos end_ 0 max_depth (budget - 1) flags true stk1 k
private theorem eval_val_loop_eq (buf : List Int) (pos end_ sp max_depth budget flags : Int)
    (is_stream : Bool) (stk : List Int) (rem : Int) (h : rem >= 0) :
    msgpack_checked_val_loop_typed buf pos end_ sp max_depth budget flags is_stream stk rem h =
      eval_val_loop (fun b p e s m bu fl => msgpack_checked_val_item_next_typed b p e s m bu fl)
        (fun b p e s fl st => msgpack_checked_val_step_stk_typed b p e s fl st)
        buf pos end_ sp max_depth budget flags is_stream stk rem.toNat := by
  cases Int.eq_ofNat_of_zero_le h; rename_i k hc; cases hc; simp only [Int.toNat_natCast]
  induction k generalizing pos sp budget is_stream stk with
  | zero =>
    rw [msgpack_checked_val_loop_typed]; unfold eval_val_loop
    split <;> simp only [show ((0 : Nat) : Int) <= 0 by omega, reduceDIte, eval_fail_clean_eq]
  | succ m ih =>
    rw [msgpack_checked_val_loop_typed]; simp only [fuel_succ m, fuel_pred m, reduceDIte, eval_val_loop]
    repeat' first | rfl | exact ih _ _ _ _ _ (by omega) |
      (split <;> try simp only [*, eval_fail_clean_eq, reduceDIte, reduceIte])
/-- Concrete end-to-end container child-count verification on `msgpack-validate-strict` and `msgpack-validate-value`:
    pins truncated 2-element array (`-2`), valid 2-element array (`3`), truncated 2-entry map (`-2`), valid 1-entry map
    (`4`), and nested array (`4`). -/
theorem msgpack_container_child_count_end_to_end :
    msgpack_checked_msgpack_validate_strict_typed [146, 0] 0 2 16 100 = -2 /\
    msgpack_checked_msgpack_validate_value_typed [146, 0] 0 2 16 100 7 = -2 /\
    msgpack_checked_msgpack_validate_strict_typed [146, 0, 1] 0 3 16 100 = 3 /\
    msgpack_checked_msgpack_validate_value_typed [146, 0, 1] 0 3 16 100 7 = 3 /\
    msgpack_checked_msgpack_validate_strict_typed [130, 0, 0] 0 3 16 100 = -2 /\
    msgpack_checked_msgpack_validate_strict_typed [129, 161, 97, 1] 0 4 16 100 = 4 /\
    msgpack_checked_msgpack_validate_strict_typed [145, 146, 0, 1] 0 4 16 100 = 4 := by
  simp only [msgpack_checked_msgpack_validate_strict_typed, msgpack_checked_msgpack_validate_exact_typed,
    msgpack_checked_msgpack_validate_value_typed, msgpack_checked_msgpack_validate_with_stack_typed,
    msgpack_checked_msgpack_validate_into_typed, eval_val_loop_eq, msgpack_checked_val_item_next_typed,
    msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_lo_typed,
    msgpack_checked_validate_scalar_hi_typed, msgpack_checked_validate_str_body_typed,
    msgpack_checked_msgpack_utf8_valid_span_p_typed, eval_utf8_loop_eq, eval_fail_clean_eq,
    msgpack_checked_val_step_stk_typed, eval_unwind_stack_eq]; decide

/-- Concrete end-to-end nested container item-budget `-5` verification on `msgpack-validate-strict`: `[0x91, 0x91, 0x91,
    0x90]` (4 total items) rejects `max-items = 2` and `3` with `-5` and accepts `4`, and `[0x92, 0x91, 0x01, 0x91,
    0xc0]` (5 total items) rejects `max-items = 4` with `-5` and accepts `5`. -/
theorem msgpack_nested_budget_end_to_end :
    msgpack_checked_msgpack_validate_strict_typed [145, 145, 145, 144] 0 4 16 2 = -5 /\
    msgpack_checked_msgpack_validate_strict_typed [145, 145, 145, 144] 0 4 16 3 = -5 /\
    msgpack_checked_msgpack_validate_strict_typed [145, 145, 145, 144] 0 4 16 4 = 4 /\
    msgpack_checked_msgpack_validate_strict_typed [146, 145, 1, 145, 192] 0 5 16 4 = -5 /\
    msgpack_checked_msgpack_validate_strict_typed [146, 145, 1, 145, 192] 0 5 16 5 = 5 := by
  simp only [msgpack_checked_msgpack_validate_strict_typed, msgpack_checked_msgpack_validate_exact_typed,
    msgpack_checked_msgpack_validate_value_typed, msgpack_checked_msgpack_validate_with_stack_typed,
    msgpack_checked_msgpack_validate_into_typed, eval_val_loop_eq, msgpack_checked_val_item_next_typed,
    msgpack_checked_validate_scalar_typed, msgpack_checked_validate_scalar_lo_typed,
    msgpack_checked_validate_scalar_hi_typed, msgpack_checked_validate_str_body_typed,
    msgpack_checked_msgpack_utf8_valid_span_p_typed, eval_utf8_loop_eq, eval_fail_clean_eq,
    msgpack_checked_val_step_stk_typed, eval_unwind_stack_eq]; decide

#print axioms msgpack_flags_exact
#print axioms msgpack_f32_nan_exact
#print axioms msgpack_f64_nan_exact
#print axioms msgpack_ext8_len_canon_exact
#print axioms msgpack_stack_len_and_new_exact
#print axioms msgpack_utf8_step_exact
#print axioms msgpack_utf8_valid_span_iff
#print axioms msgpack_utf8_rejects_all_four_classes
#print axioms msgpack_utf8_accepts_valid_1_2_3_4_byte
#print axioms msgpack_format_byte_partition
#print axioms msgpack_err_0xc1_hard_reject
#print axioms msgpack_err_uint_canon_exact
#print axioms msgpack_err_sint_canon_exact
#print axioms msgpack_err_float_nan_exact
#print axioms msgpack_err_str_canon_and_utf8_exact
#print axioms msgpack_err_bin_and_ext_canon_exact
#print axioms msgpack_err_container_canon_and_eof_exact
#print axioms msgpack_scalar_progress_and_bounds
#print axioms msgpack_val_loop_sound_and_clean
#print axioms msgpack_validate_into_sound_and_clean
#print axioms msgpack_err_into_bounds_and_eof
#print axioms msgpack_err_depth_and_budget_exact
#print axioms msgpack_err_exact_trailing_and_propagation
#print axioms msgpack_valid_iff_and_neg_bounds
#print axioms msgpack_validate_stream_sound_and_err_propagation
#print axioms msgpack_encoder_sizes_exact
#print axioms msgpack_encode_nil_bool_roundtrip
#print axioms msgpack_encode_uint_roundtrip
#print axioms msgpack_encode_sint_roundtrip
#print axioms msgpack_encode_str_bin_guarded_roundtrip
#print axioms msgpack_encode_container_ext_hdr_roundtrip
#print axioms msgpack_encode_float_bits_nan_guarded_roundtrip
#print axioms msgpack_val_step_stk_pushes_exact_children
#print axioms msgpack_container_child_count_end_to_end
#print axioms msgpack_nested_budget_end_to_end

end MsgpackCheckedProof
