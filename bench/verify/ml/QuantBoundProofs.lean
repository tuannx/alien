/- Range, exactness and offset invariants of the Alien-ML Q8_0 and Q4_G32/G64/G128
   weight quantizers: `rt_quant_compute_scale_f32`, `rt_quant_pack_worker`,
   `rt_quant_pack_q4_chunk_avx512` and `rt_op_quant_pack` in `ext/ml/rt_ops.h`,
   the q4 decode table of the QGEMM kernels, and `packed-row-bytes` /
   `quantize-weight!` in `lib/ml/quant.aln`.

   Pure Lean 4 `Init` only (no Mathlib). What is proved (0 sorry, 0 axiom, 0 admit):
   1. Clamp safety.  The packer's sequential clamps keep every rounded value in
      the symmetric int8 range `[-127, 127]` (so `(uint8_t)(int8_t)q` is
      lossless and `-q` never overflows) and every q4 value in `[-7, 7]`, for
      ANY int32 produced by `rt_rne_i32` (including its `INT32_MIN/MAX`
      saturation), so the range holds independently of float rounding.
   2. Nibble packing.  Every stored nibble `q + 8` lies in `[1, 15]`, the
      scalar `(lo & 0x0F) | ((hi & 0x0F) << 4)` byte equals the AVX-512
      `(qe + 8) + 16 * (qo + 8) = qe + 16 qo + 136` form (so the unsigned
      saturating narrow never saturates), and the QGEMM decode
      `nibble - 8 ∈ [-8, 7]` recovers both values exactly.
   3. Rounding.  An exact round-half-to-even integer division model `rneDiv`
      satisfies `2 |N - q M| ≤ M`, so with `scale = amax / qmax` the affine
      dequantisation error is `|x - q · scale| ≤ scale / 2` (stated both over
      integers and over `Rat`), and `|x| ≤ amax` implies `|q| ≤ qmax`: the
      clamp is a no-op on exactly rounded in-range data.  Clamping before
      rounding (the AVX-512 `rt_quant_round16_avx512` order) equals rounding
      then clamping (the scalar tail), so both paths emit identical bytes.
   4. Scale safety.  `amax` dominates every element, `amax = 0` iff the group
      is all zero, a non-finite element fails the scan closed, the chosen
      scale is strictly positive for every float division outcome (the
      `FLT_TRUE_MIN` underflow fallback), so no division by zero occurs, and an
      all-zero group quantizes and dequantizes exactly to zero.
   5. Offsets.  Every q8 and q4 source, packed-weight and scale index stays
      strictly below the `__builtin_mul_overflow`-checked element count, hence
      below `2^63`; the worker row partition is monotone, contiguous and
      covering (no two pool threads write one row); and the
      `packed-row-bytes` footprint equals the daemon's weight plus scale bytes.
-/

namespace AlienML.Quant

/-! ## 1. Clamp safety (`rt_quant_pack_worker`) -/

/-- First packer clamp `if (q < lo) q = lo;`. -/
def clampLo (lo q : Int) : Int := if q < lo then lo else q

/-- Second packer clamp `if (q > hi) q = hi;`. -/
def clampHi (hi q : Int) : Int := if q > hi then hi else q

/-- The packer's two sequential clamps, in source order. -/
def clampSeq (lo hi q : Int) : Int := clampHi hi (clampLo lo q)

theorem clampSeq_range (lo hi q : Int) (h : lo ≤ hi) :
    lo ≤ clampSeq lo hi q ∧ clampSeq lo hi q ≤ hi := by
  simp only [clampSeq, clampHi, clampLo]; (repeat' split) <;> omega

/-- Clamping is the identity on values already in range. -/
theorem clampSeq_id (lo hi q : Int) (h1 : lo ≤ q) (h2 : q ≤ hi) : clampSeq lo hi q = q := by
  simp only [clampSeq, clampHi, clampLo]; (repeat' split) <;> omega

/-- Clamping is monotone, so it preserves the ordering of quantized values. -/
theorem clampSeq_mono (lo hi a b : Int) (h : lo ≤ hi) (hab : a ≤ b) :
    clampSeq lo hi a ≤ clampSeq lo hi b := by
  simp only [clampSeq, clampHi, clampLo]; (repeat' split) <;> omega

/-- Symmetric clamping commutes with negation. -/
theorem clampSeq_neg (m q : Int) (hm : 0 ≤ m) : clampSeq (-m) m (-q) = -clampSeq (-m) m q := by
  simp only [clampSeq, clampHi, clampLo]; (repeat' split) <;> omega

def INT32_MIN : Int := -2147483648
def INT32_MAX : Int := 2147483647

/-- Q8_0 int8 range safety for any int32 rounding result. -/
theorem q8_range (q : Int) : -127 ≤ clampSeq (-127) 127 q ∧ clampSeq (-127) 127 q ≤ 127 :=
  clampSeq_range _ _ _ (by omega)

/-- The q8 value fits `int8_t` and never takes the asymmetric value `-128`,
    so `(uint8_t)(int8_t)q` round-trips and its negation stays in int8. -/
theorem q8_int8_symmetric (q : Int) :
    let c := clampSeq (-127) 127 q;
    -128 < c ∧ c ≤ 127 ∧ -128 < -c ∧ -c ≤ 127 := by
  have := q8_range q; simp only; omega

/-- The int8 byte encoding `(uint8_t)(int8_t)c` (two's complement) decodes back exactly. -/
theorem q8_byte_roundtrip (q : Int) :
    let c := clampSeq (-127) 127 q
    let b : Int := if c < 0 then c + 256 else c
    0 ≤ b ∧ b < 256 ∧ (if b ≥ 128 then b - 256 else b) = c := by
  have := q8_range q; simp only; split <;> split <;> omega

/-- `rt_rne_i32` saturates to `INT32_MIN` / `INT32_MAX`; even then the stored value is in range. -/
theorem q8_saturated_inputs :
    clampSeq (-127) 127 INT32_MIN = -127 ∧ clampSeq (-127) 127 INT32_MAX = 127 := by
  simp only [clampSeq, clampHi, clampLo, INT32_MIN, INT32_MAX]; decide

/-- Q4 symmetric range safety: the packer clamps to `[-7, 7]`. -/
theorem q4_range (q : Int) : -7 ≤ clampSeq (-7) 7 q ∧ clampSeq (-7) 7 q ≤ 7 :=
  clampSeq_range _ _ _ (by omega)

/-- The q4 packer range lies inside the signed int4 range `[-8, 7]`. -/
theorem q4_within_int4 (q : Int) : -8 ≤ clampSeq (-7) 7 q ∧ clampSeq (-7) 7 q ≤ 7 := by
  have := q4_range q; omega

/-! ## 2. Nibble packing and the q4 decode table -/

/-- Stored nibble `(uint8_t)(q + 8)` of a clamped q4 value lies in `[1, 15]`. -/
theorem q4_nibble_range (q : Int) :
    1 ≤ clampSeq (-7) 7 q + 8 ∧ clampSeq (-7) 7 q + 8 ≤ 15 := by
  have := q4_range q; omega

/-- Scalar packed byte `(lo & 0x0F) | ((hi & 0x0F) << 4)` over every pair of
    in-range nibbles (`a, b ∈ [0, 14]` encode `q = a - 7`, nibble `a + 1`):
    the bitwise form equals the arithmetic form, decodes back exactly, and fits a byte. -/
theorem q4_pack_bitwise_exact :
    ∀ a b : Fin 15,
      let lo := a.val + 1
      let hi := b.val + 1
      let byte := (lo &&& 15) ||| ((hi &&& 15) <<< 4)
      byte = lo + 16 * hi ∧ byte < 256 ∧ byte % 16 = lo ∧ byte / 16 = hi := by
  decide

/-- The AVX-512 packer's `qe + (qo << 4) + 136` equals the scalar byte
    `(qe + 8) + 16 (qo + 8)` and lies in `[17, 255]`, so `_mm512_cvtusepi32_epi8`
    never saturates. -/
theorem q4_avx_pack_eq_scalar (q0 q1 : Int) :
    let qe := clampSeq (-7) 7 q0
    let qo := clampSeq (-7) 7 q1
    qe + 16 * qo + 136 = (qe + 8) + 16 * (qo + 8) ∧
    17 ≤ qe + 16 * qo + 136 ∧ qe + 16 * qo + 136 ≤ 255 := by
  have := q4_range q0; have := q4_range q1; simp only; omega

/-- QGEMM decode (`_mm512_setr_ps(-8, ..., 7)` indexed by nibble): every byte's
    two nibbles decode into the signed int4 range `[-8, 7]`. -/
theorem q4_decode_range (byte : Nat) (h : byte < 256) :
    -8 ≤ (byte % 16 : Int) - 8 ∧ (byte % 16 : Int) - 8 ≤ 7 ∧
    -8 ≤ (byte / 16 : Int) - 8 ∧ (byte / 16 : Int) - 8 ≤ 7 := by
  omega

/-- Pack-then-decode round trip for every pair of clamped q4 values. -/
theorem q4_roundtrip (q0 q1 : Int) :
    let qe := clampSeq (-7) 7 q0
    let qo := clampSeq (-7) 7 q1
    let byte : Int := (qe + 8) + 16 * (qo + 8)
    byte % 16 - 8 = qe ∧ byte / 16 - 8 = qo := by
  have := q4_range q0; have := q4_range q1; simp only; omega

/-! ## 3. Exact round-half-to-even model and the dequantisation error bound -/

/-- Exact round-half-to-even of `N / M` for `M > 0`, the exact-arithmetic
    model of `rt_rne_i32(x / scale)`. -/
def rneDiv (N M : Int) : Int :=
  let f := N / M
  let r := N % M
  if 2 * r < M then f else if 2 * r > M then f + 1 else if f % 2 = 0 then f else f + 1

/-- The rounded quotient is the floor or the floor plus one. -/
theorem rneDiv_cases (N M : Int) : rneDiv N M = N / M ∨ rneDiv N M = N / M + 1 := by
  unfold rneDiv; simp only; (repeat' split) <;> first | exact .inl rfl | exact .inr rfl

/-- Nearest rounding: `2 |N - q M| ≤ M`. -/
theorem rneDiv_err (N M : Int) (hM : 0 < M) :
    -M ≤ 2 * (N - rneDiv N M * M) ∧ 2 * (N - rneDiv N M * M) ≤ M := by
  have := Int.emod_add_ediv_mul N M; have := Int.emod_nonneg N (Int.ne_of_gt hM); have := Int.emod_lt_of_pos N hM
  unfold rneDiv; simp only; (repeat' split) <;> (try rw [Int.add_mul, Int.one_mul]) <;> omega

/-- Ties go to the even neighbour (banker's rounding, as `rt_rne_i32`). -/
theorem rneDiv_tie_even (N M : Int) (htie : 2 * (N % M) = M) :
    rneDiv N M % 2 = 0 := by
  unfold rneDiv; simp only; (repeat' split) <;> omega

/-- Exact values are reproduced: `rneDiv (q M) M = q`. -/
theorem rneDiv_exact (q M : Int) (hM : 0 < M) : rneDiv (q * M) M = q := by
  have hd : q * M / M = q := Int.mul_ediv_cancel q (by omega)
  unfold rneDiv; simp only [hd, Int.mul_emod_left]; rw [ite_eq_left (by omega)]

/-- Range: `|N| ≤ Q M` implies `|rneDiv N M| ≤ Q`. -/
theorem rneDiv_range (N M Q : Int) (hM : 0 < M)
    (hlo : -(Q * M) ≤ N) (hhi : N ≤ Q * M) :
    -Q ≤ rneDiv N M ∧ rneDiv N M ≤ Q := by
  have := rneDiv_err N M hM
  refine .intro ?_ ?_ <;> refine Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_right ?_ (Int.le_of_lt hM)) <;>
    simp only [Int.add_mul, Int.one_mul, Int.neg_mul] <;> omega

/-- Lower bound: `L · M ≤ N` implies `L ≤ rneDiv N M`. -/
theorem rneDiv_ge (N M L : Int) (hM : 0 < M) (h : L * M ≤ N) : L ≤ rneDiv N M := by
  have := rneDiv_err N M hM
  exact Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_right (by rw [Int.add_mul, Int.one_mul]; omega) (Int.le_of_lt hM))

/-- Upper bound: `N ≤ H · M` implies `rneDiv N M ≤ H`. -/
theorem rneDiv_le (N M H : Int) (hM : 0 < M) (h : N ≤ H * M) : rneDiv N M ≤ H := by
  have := rneDiv_err N M hM
  exact Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_right (by rw [Int.add_mul, Int.one_mul]; omega) (Int.le_of_lt hM))

/-- `rt_quant_round16_avx512` clamps the quotient to `[lo, hi]` before rounding
    (`max(lo, min(hi, x / s))`, then `cvt_roundps`); the scalar tail rounds first
    and clamps after. -/
def roundClampFirst (N M lo hi : Int) : Int :=
  if N < lo * M then lo else if N > hi * M then hi else rneDiv N M

/-- Vector and scalar packers agree: for integral bounds, clamping before
    rounding equals rounding then clamping, so AVX-512 and scalar tails emit
    identical bytes. -/
theorem clamp_round_commute (N M lo hi : Int) (hM : 0 < M) (hlh : lo ≤ hi) :
    roundClampFirst N M lo hi = clampSeq lo hi (rneDiv N M) := by
  unfold roundClampFirst; split
  . have := rneDiv_le N M lo hM (by omega); simp only [clampSeq, clampHi, clampLo]; (repeat' split) <;> omega
  . split
    . have := rneDiv_ge N M hi hM (by omega); simp only [clampSeq, clampHi, clampLo]; (repeat' split) <;> omega
    . exact (clampSeq_id _ _ _ (rneDiv_ge N M lo hM (by omega)) (rneDiv_le N M hi hM (by omega))).symm

/-- Q8_0 on exactly rounded data: with `x, amax` as integers (fixed-point
    numerators) and `|x| ≤ amax`, `q = rne(127 x / amax)` lies in `[-127, 127]`
    and the clamp is the identity. -/
theorem q8_exact_in_range (x amax : Int) (ha : 0 < amax) (h1 : -amax ≤ x) (h2 : x ≤ amax) :
    let q := rneDiv (127 * x) amax;
    -127 ≤ q ∧ q ≤ 127 ∧ clampSeq (-127) 127 q = q := by
  have := rneDiv_range (127 * x) amax 127 ha (by omega) (by omega)
  exact .intro this.1 (.intro this.2 (clampSeq_id _ _ _ this.1 this.2))

/-- Q4 on exactly rounded data: `q = rne(7 x / amax) ∈ [-7, 7]` and the clamp is the identity. -/
theorem q4_exact_in_range (x amax : Int) (ha : 0 < amax) (h1 : -amax ≤ x) (h2 : x ≤ amax) :
    let q := rneDiv (7 * x) amax;
    -7 ≤ q ∧ q ≤ 7 ∧ clampSeq (-7) 7 q = q := by
  have := rneDiv_range (7 * x) amax 7 ha (by omega) (by omega)
  exact .intro this.1 (.intro this.2 (clampSeq_id _ _ _ this.1 this.2))

/-- Integer form of the dequantisation bound with `scale = amax / qmax`:
    `|qmax · x - q · amax| ≤ amax / 2`, i.e. `|x - q · scale| ≤ scale / 2`. -/
theorem dequant_err_int (x amax qmax : Int) (ha : 0 < amax) :
    let q := rneDiv (qmax * x) amax;
    -amax ≤ 2 * (qmax * x - q * amax) ∧ 2 * (qmax * x - q * amax) ≤ amax :=
  rneDiv_err (qmax * x) amax ha

/-- Rational affine dequantisation error bound: with `scale = amax / qmax`,
    `|x - dequant(quant(x))| ≤ scale / 2`. -/
theorem dequant_err_rat (x amax qmax : Int) (ha : 0 < amax) (hq : 0 < qmax) :
    let q := rneDiv (qmax * x) amax
    let s : Rat := (amax : Rat) / (qmax : Rat);
    -(s / 2) ≤ (x : Rat) - (q : Rat) * s ∧ (x : Rat) - (q : Rat) * s ≤ s / 2 := by
  have h := dequant_err_int x amax qmax ha; simp only at h |-; generalize rneDiv (qmax * x) amax = q at h |-
  have c1 := Rat.intCast_le_intCast.mpr h.1; have c2 := Rat.intCast_le_intCast.mpr h.2
  have hq' := Rat.intCast_lt_intCast.mpr hq
  have e1 : ((x : Rat) - q * (amax / qmax)) * qmax = qmax * x - q * amax := by grind
  have e2 : ((amax : Rat) / qmax / 2) * qmax = amax / 2 := by grind
  constructor <;> refine Rat.le_of_mul_le_mul_right ?_ hq' <;> simp only [e1, e2, Rat.neg_mul] <;> grind

/-! ## 4. Scale computation (`rt_quant_compute_scale_f32`) -/

/-- `(x < 0) ? -x : x`, as the scalar tail computes `ax`. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

/-- Running absolute maximum over finite inputs; a `none` element (NaN or
    ±Inf) fails the scan closed, as `rt_quant_compute_scale_f32` returns false. -/
def scanAmax : List (Option Int) → Int → Option Int
  | [], m => some m
  | none :: _, _ => none
  | some x :: xs, m => scanAmax xs (if iabs x > m then iabs x else m)

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by unfold iabs; split <;> omega

/-- Fail closed: the scan fails iff some element is non-finite. -/
theorem scanAmax_none_iff (xs : List (Option Int)) (m : Int) :
    scanAmax xs m = none ↔ none ∈ xs := by
  induction xs generalizing m with
  | nil => simp [scanAmax]
  | cons x xs ih => cases x <;> simp [scanAmax, ih]

/-- The running maximum never decreases. -/
theorem scanAmax_ge_init (xs : List (Option Int)) (m a : Int) (h : scanAmax xs m = some a) :
    m ≤ a := by
  induction xs generalizing m with
  | nil => simp [scanAmax] at h; omega
  | cons x xs ih =>
    cases x with
    | none => simp [scanAmax] at h
    | some v => simp only [scanAmax] at h; have := ih _ h; split at this <;> omega

/-- `amax` dominates every element: `|x| ≤ amax`. -/
theorem scanAmax_bound (xs : List (Option Int)) (m a : Int) (h : scanAmax xs m = some a) :
    ∀ x, some x ∈ xs → iabs x ≤ a := by
  induction xs generalizing m with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx; cases y with
    | none => simp [scanAmax] at h
    | some v =>
      simp only [scanAmax] at h; cases hx with
      | head => have := scanAmax_ge_init _ _ _ h; split at this <;> omega
      | tail _ hx' => exact ih _ h x hx'

/-- `amax` is attained by an element or is the initial `0`. -/
theorem scanAmax_attained (xs : List (Option Int)) (m a : Int) (h : scanAmax xs m = some a) :
    a = m ∨ ∃ x, some x ∈ xs ∧ iabs x = a := by
  induction xs generalizing m with
  | nil => simp [scanAmax] at h; exact Or.inl h.symm
  | cons y ys ih =>
    cases y with
    | none => simp [scanAmax] at h
    | some v =>
      simp only [scanAmax] at h; cases ih _ h with
      | inl h1 => split at h1 <;> first | exact .inl h1 | exact .inr (.intro v (.intro List.mem_cons_self h1.symm))
      | inr h1 => exact .inr (h1.elim fun x hx => .intro x (.intro (List.mem_cons_of_mem _ hx.1) hx.2))

theorem iabs_eq_zero (x : Int) : iabs x = 0 ↔ x = 0 := by unfold iabs; split <;> omega

/-- `out_all_zero`: `amax = 0` iff every element of the group is zero. -/
theorem amax_zero_iff_all_zero (xs : List (Option Int)) (a : Int) (h : scanAmax xs 0 = some a) :
    a = 0 ↔ ∀ x, some x ∈ xs → x = 0 := by
  constructor
  . intro ha x hx; have := scanAmax_bound xs 0 a h x hx; have := iabs_nonneg x; exact (iabs_eq_zero x).mp (by omega)
  . intro hall; cases scanAmax_attained xs 0 a h with
    | inl h1 => exact h1
    | inr h1 => exact h1.elim fun x hx => by rw [<- hx.2, iabs_eq_zero]; exact hall x hx.1

/-- Scale selection with an arbitrary float division `fdiv` (which may
    underflow to `0`): `amax = 0 → 1`, else `sc > 0 ? sc : FLT_TRUE_MIN`. -/
def chooseScale (fdiv : Int → Int → Int) (trueMin amax qmax : Int) : Int :=
  if amax = 0 then 1 else
    let sc := fdiv amax qmax
    if sc > 0 then sc else trueMin

/-- No division by zero: the chosen scale is strictly positive for every
    division outcome, including underflow. -/
theorem chooseScale_pos (fdiv : Int → Int → Int) (trueMin amax qmax : Int)
    (ht : 0 < trueMin) : 0 < chooseScale fdiv trueMin amax qmax := by
  unfold chooseScale; simp only; (repeat' split) <;> omega

/-- An all-zero group gets the exact scale `1.0f` (never `0 / qmax`). -/
theorem chooseScale_zero (fdiv : Int → Int → Int) (trueMin qmax : Int) :
    chooseScale fdiv trueMin 0 qmax = 1 := by
  simp [chooseScale]

/-- A nonzero group never gets the all-zero scale `1` by accident through
    underflow: the result is either the computed positive quotient or `FLT_TRUE_MIN`. -/
theorem chooseScale_nonzero_group (fdiv : Int → Int → Int) (trueMin amax qmax : Int)
    (ha : amax ≠ 0) :
    chooseScale fdiv trueMin amax qmax = fdiv amax qmax ∨
    chooseScale fdiv trueMin amax qmax = trueMin := by
  unfold chooseScale; rw [ite_eq_right ha]; simp only; split <;> first | exact .inl rfl | exact .inr rfl

/-- All-zero group exactness: every element quantizes to `0` (for any positive
    scale) and dequantizes to exactly `0 = x`. -/
theorem all_zero_group_exact (xs : List (Option Int)) (s : Int) (hs : 0 < s)
    (hall : ∀ x, some x ∈ xs → x = 0) :
    ∀ x, some x ∈ xs → clampSeq (-127) 127 (rneDiv x s) * s = x ∧
                        clampSeq (-7) 7 (rneDiv x s) * s = x := by
  intro x hx; cases hall x hx
  have := rneDiv_exact 0 s hs; rw [Int.zero_mul] at this; simp [this, clampSeq, clampHi, clampLo]

/-! ## 5. Index and footprint arithmetic -/

/-- Signed 64-bit bound for `int64_t` offsets. -/
def I64MAX : Nat := 9223372036854775807

/-- q8 packed row offset `row * k + j` stays below the checked `n * k`. -/
theorem q8_index_lt (n k row j : Nat) (hr : row < n) (hj : j < k) : row * k + j < n * k := by
  have : (row + 1) * k <= n * k := Nat.mul_le_mul_right k hr; rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- With `n * k ≤ INT64_MAX` (the `__builtin_mul_overflow` check), every q8
    source and packed index fits `int64_t`. -/
theorem q8_index_fits (n k row j : Nat) (hnk : n * k ≤ I64MAX) (hr : row < n) (hj : j < k) :
    row * k + j < I64MAX := by
  have := q8_index_lt n k row j hr hj; omega

/-- Index of element `i` of group `g`: `g * gsz + i < ng * gsz = k`. -/
theorem group_index_lt (ng gsz g i : Nat) (hg : g < ng) (hi : i < gsz) : g * gsz + i < ng * gsz := by
  exact q8_index_lt ng gsz g i hg hi

/-- q4 packed byte offset `row * half_k + g * half_g + i` (with `half_k = ng * half_g`)
    stays below the checked `n * half_k`. -/
theorem q4_packed_index_lt (n ng halfG row g i : Nat) (hr : row < n) (hg : g < ng) (hi : i < halfG) :
    row * (ng * halfG) + g * halfG + i < n * (ng * halfG) := by
  have := q8_index_lt n (ng * halfG) row (g * halfG + i) hr (group_index_lt ng halfG g i hg hi); omega

/-- q4 source reads `sg[2 i]` and `sg[2 i + 1]` with `sg = src + row * k + g * gsz`,
    `gsz = 2 half_g`, stay below `n * k`. -/
theorem q4_source_index_lt (n ng halfG row g i : Nat) (hr : row < n) (hg : g < ng) (hi : i < halfG) :
    row * (ng * (2 * halfG)) + g * (2 * halfG) + (2 * i + 1) < n * (ng * (2 * halfG)) := by
  exact q4_packed_index_lt n ng (2 * halfG) row g (2 * i + 1) hr hg (by omega)

/-- q4 scale index `row * ng + g` stays below the checked `n * ng`. -/
theorem q4_scale_index_lt (n ng row g : Nat) (hr : row < n) (hg : g < ng) : row * ng + g < n * ng :=
  q8_index_lt n ng row g hr hg

/-- `half_k = k / 2 = ng * half_g` for the even group sizes 32, 64 and 128. -/
theorem half_k_eq (ng halfG : Nat) : (ng * (2 * halfG)) / 2 = ng * halfG := by
  rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]

/-- With `n * (k / 2) ≤ INT64_MAX` checked, every q4 packed offset fits `int64_t`. -/
theorem q4_offset_fits (n ng halfG row g i : Nat) (hchk : n * (ng * halfG) ≤ I64MAX)
    (hr : row < n) (hg : g < ng) (hi : i < halfG) :
    row * (ng * halfG) + g * halfG + i < I64MAX := by
  have := q4_packed_index_lt n ng halfG row g i hr hg hi; omega

/-- Worker row partition `[n * t / T, n * (t + 1) / T)`. -/
def rowLo (n T t : Nat) : Nat := n * t / T

/-- Discrete intermediate value: a value between `f 0` and `f T` falls in some step `[f t, f (t+1))`. -/
theorem exists_step (f : Nat → Nat) (row : Nat) :
    ∀ T, f 0 ≤ row → row < f T → ∃ t, t < T ∧ f t ≤ row ∧ row < f (t + 1) := by
  intro T; induction T with
  | zero => omega
  | succ T ih =>
    intro h0 hT; by_cases hlt : row < f T
    . exact (ih h0 hlt).elim fun t h => .intro t (.intro (by omega) h.2)
    . exact .intro T (.intro (by omega) (.intro (by omega) hT))

/-- Each worker's range is well formed, and later workers start after earlier ones end. -/
theorem partition_monotone (n T t t' : Nat) (h : t ≤ t') : rowLo n T t ≤ rowLo n T t' :=
  Nat.div_le_div_right (Nat.mul_le_mul_left n h)

/-- The partition covers exactly `[0, n)`. -/
theorem partition_covers (n T : Nat) (hT : 0 < T) : rowLo n T 0 = 0 ∧ rowLo n T T = n := by
  exact .intro (by simp [rowLo]) (Nat.mul_div_cancel n hT)

/-- Coverage: every row `< n` is owned by some worker `t < T`, i.e. lies in
    `[rowLo t, rowLo (t + 1))`, so no row is skipped by the pool. -/
theorem partition_every_row_owned (n T row : Nat) (hT : 0 < T) (hr : row < n) :
    ∃ t, t < T ∧ rowLo n T t ≤ row ∧ row < rowLo n T (t + 1) := by
  have := partition_covers n T hT; exact exists_step (rowLo n T) row T (by omega) (by omega)

/-- Disjointness: a row owned by worker `t` is not owned by any later worker `t' > t`. -/
theorem partition_disjoint (n T t t' row : Nat) (h : t < t')
    (h1 : row < rowLo n T (t + 1)) : ¬ (rowLo n T t' ≤ row) := by
  have := partition_monotone n T (t + 1) t' (by omega); omega

/-- `packed-row-bytes` in `quant.aln` (q8: `k + 4`; q4: `k/2 + (k/gsz)·4`). -/
def packedRowBytes (k gsz : Nat) : Nat := if gsz = 0 then k + 4 else k / 2 + (k / gsz) * 4

/-- Q8_0 footprint: `n · packed-row-bytes = n·k` int8 weights `+ 4·n` f32 scale bytes. -/
theorem q8_footprint (n k : Nat) : n * packedRowBytes k 0 = n * k + 4 * n := by
  unfold packedRowBytes; simp; rw [Nat.mul_add, Nat.mul_comm n 4]

/-- Q4 footprint: `n · packed-row-bytes = n·(k/2)` packed bytes `+ 4·(n·ng)` scale bytes. -/
theorem q4_footprint (n k gsz : Nat) (hg : gsz ≠ 0) :
    n * packedRowBytes k gsz = n * (k / 2) + 4 * (n * (k / gsz)) := by
  unfold packedRowBytes; rw [ite_eq_right hg, Nat.mul_add, Nat.mul_comm (k / gsz) 4, Nat.mul_left_comm]

/-- The `quantize-weight!` guard `w-bytes ≤ 2^60 - 1` bounds both daemon
    element counts, so the daemon's `__builtin_mul_overflow` checks cannot trip
    for admitted q4 shapes. -/
theorem q4_guard_bounds_daemon (n k gsz : Nat) (hg : gsz ≠ 0)
    (hguard : n * packedRowBytes k gsz ≤ 1152921504606846975) :
    n * (k / 2) ≤ I64MAX ∧ n * (k / gsz) ≤ I64MAX := by
  rw [q4_footprint n k gsz hg] at hguard; unfold I64MAX; omega

/-- Same for q8: the guard bounds `n * k` and the scale count `n`. -/
theorem q8_guard_bounds_daemon (n k : Nat)
    (hguard : n * packedRowBytes k 0 ≤ 1152921504606846975) :
    n * k ≤ I64MAX ∧ n ≤ I64MAX := by
  rw [q8_footprint n k] at hguard; unfold I64MAX; omega

end AlienML.Quant
