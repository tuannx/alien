-- Alien E-Graph Optimizer Built-In Rewrite Rules -- Kernel-Checked Lean 4.36.0 Proofs
-- Self-contained using Lean 4 Init ONLY: zero Mathlib, zero custom axioms, zero sorry / sorryAx.
--
-- Kernel-checked results for the 53 active rules in `tools/xa_opt.aln` and
-- supporting lemmas under the following model of Alien evaluation:
--   * 61-bit signed low-tagged fixnums (`BitVec 61` <-> `UInt64` low-tag `0` machine words)
--   * Arbitrary-precision canonical bignums (`Int` outside `[-2^60, 2^60 - 1]`)
--   * Dynamic truthiness (`nil` is the sole falsy value)
--   * Partial evaluation with multi-value returns and explicit runtime traps (`EvalRes := ok | mv | trap`)
--   * Strict left-to-right call-by-value effect traces (`TraceRes`)
--   * Structural list semantics for `reverse`, `append`, `cons`, `car`, and `cdr`
--   * Explicit counterexamples certifying why removed/hardened rules are unsound unguarded

/- Each line records the compiled patterns and directional guards inspected
   alongside the proofs. make verify compares them against the native optimizer.

BEGIN BUILTIN LAW DEFINITIONS
(add-zero-r nil (x) (papp + ((pvar . x) (plit . 0))) (pvar . x) nil nil ((x . fix)) nil)
(add-zero-l nil (x) (papp + ((plit . 0) (pvar . x))) (pvar . x) nil nil ((x . fix)) nil)
(sub-zero-r nil (x) (papp - ((pvar . x) (plit . 0))) (pvar . x) nil nil ((x . fix)) nil)
(sub-self nil (x) (papp - ((pvar . x) (pvar . x))) (plit . 0) (x) nil ((x . total-int)) nil)
(mul-one-r nil (x) (papp * ((pvar . x) (plit . 1))) (pvar . x) nil nil ((x . fix)) nil)
(mul-one-l nil (x) (papp * ((plit . 1) (pvar . x))) (pvar . x) nil nil ((x . fix)) nil)
(mul-zero-r nil (x) (papp * ((pvar . x) (plit . 0))) (plit . 0) (x) nil ((x . total-int)) nil)
(mul-zero-l nil (x) (papp * ((plit . 0) (pvar . x))) (plit . 0) (x) nil ((x . total-int)) nil)
(add-sub-cancel nil (x y) (papp + ((papp - ((pvar . x) (pvar . y))) (pvar . y))) (pvar . x) (y) nil ((x . fix) (y . total-int)) nil)
(sub-add-cancel nil (x y) (papp - ((papp + ((pvar . x) (pvar . y))) (pvar . y))) (pvar . x) (y) nil ((x . fix) (y . total-int)) nil)
(fxadd-zero-r nil (x) (papp fx+ ((pvar . x) (plit . 0))) (pvar . x) nil nil ((x . fix)) nil)
(fxadd-zero-l nil (x) (papp fx+ ((plit . 0) (pvar . x))) (pvar . x) nil nil ((x . fix)) nil)
(fxsub-zero-r nil (x) (papp fx- ((pvar . x) (plit . 0))) (pvar . x) nil nil ((x . fix)) nil)
(fxsub-self nil (x) (papp fx- ((pvar . x) (pvar . x))) (plit . 0) (x) nil ((x . total-fix)) nil)
(fxadd-sub-cancel nil (x y) (papp fx+ ((papp fx- ((pvar . x) (pvar . y))) (pvar . y))) (pvar . x) (y) nil ((x . fix) (y . total-fix)) nil)
(fxsub-add-cancel nil (x y) (papp fx- ((papp fx+ ((pvar . x) (pvar . y))) (pvar . y))) (pvar . x) (y) nil ((x . fix) (y . total-fix)) nil)
(fxmul-one-r nil (x) (papp fx* ((pvar . x) (plit . 1))) (pvar . x) nil nil ((x . fix)) nil)
(fxmul-one-l nil (x) (papp fx* ((plit . 1) (pvar . x))) (pvar . x) nil nil ((x . fix)) nil)
(fxmul-zero-r nil (x) (papp fx* ((pvar . x) (plit . 0))) (plit . 0) (x) nil ((x . total-fix)) nil)
(fxmul-zero-l nil (x) (papp fx* ((plit . 0) (pvar . x))) (plit . 0) (x) nil ((x . total-fix)) nil)
(fxmul-2-r nil (x) (papp fx* ((pvar . x) (plit . 2))) (papp fxshl ((pvar . x) (plit . 1))) nil nil nil nil)
(fxmul-4-r nil (x) (papp fx* ((pvar . x) (plit . 4))) (papp fxshl ((pvar . x) (plit . 2))) nil nil nil nil)
(fxmul-8-r nil (x) (papp fx* ((pvar . x) (plit . 8))) (papp fxshl ((pvar . x) (plit . 3))) nil nil nil nil)
(fxmul-2-l nil (x) (papp fx* ((plit . 2) (pvar . x))) (papp fxshl ((pvar . x) (plit . 1))) nil nil nil nil)
(fxmul-4-l nil (x) (papp fx* ((plit . 4) (pvar . x))) (papp fxshl ((pvar . x) (plit . 2))) nil nil nil nil)
(fxmul-8-l nil (x) (papp fx* ((plit . 8) (pvar . x))) (papp fxshl ((pvar . x) (plit . 3))) nil nil nil nil)
(fxand-zero-r nil (x) (papp fxand ((pvar . x) (plit . 0))) (plit . 0) (x) nil ((x . total-fix)) nil)
(fxand-zero-l nil (x) (papp fxand ((plit . 0) (pvar . x))) (plit . 0) (x) nil ((x . total-fix)) nil)
(fxor-zero-r nil (x) (papp fxor ((pvar . x) (plit . 0))) (pvar . x) nil nil ((x . fix)) nil)
(fxor-zero-l nil (x) (papp fxor ((plit . 0) (pvar . x))) (pvar . x) nil nil ((x . fix)) nil)
(fxxor-zero-r nil (x) (papp fxxor ((pvar . x) (plit . 0))) (pvar . x) nil nil ((x . fix)) nil)
(fxxor-zero-l nil (x) (papp fxxor ((plit . 0) (pvar . x))) (pvar . x) nil nil ((x . fix)) nil)
(fxxor-self nil (x) (papp fxxor ((pvar . x) (pvar . x))) (plit . 0) (x) nil ((x . total-fix)) nil)
(fxshl-zero nil (x) (papp fxshl ((pvar . x) (plit . 0))) (pvar . x) nil nil ((x . fix)) nil)
(fxshr-zero nil (x) (papp fxshr ((pvar . x) (plit . 0))) (pvar . x) nil nil ((x . fix)) nil)
(add-comm t (x y) (papp + ((pvar . x) (pvar . y))) (papp + ((pvar . y) (pvar . x))) (x y) (x y) ((x . total-int) (y . total-int)) ((x . total-int) (y . total-int)))
(add-assoc t (x y z) (papp + ((papp + ((pvar . x) (pvar . y))) (pvar . z))) (papp + ((pvar . x) (papp + ((pvar . y) (pvar . z))))) (x y z) (x y z) ((x . total-int) (y . total-int) (z . total-int)) ((x . total-int) (y . total-int) (z . total-int)))
(mul-comm t (x y) (papp * ((pvar . x) (pvar . y))) (papp * ((pvar . y) (pvar . x))) (x y) (x y) ((x . total-int) (y . total-int)) ((x . total-int) (y . total-int)))
(mul-distrib t (x y z) (papp * ((pvar . x) (papp + ((pvar . y) (pvar . z))))) (papp + ((papp * ((pvar . x) (pvar . y))) (papp * ((pvar . x) (pvar . z))))) (x y z) (x y z) ((x . total-int) (y . total-int) (z . total-int)) ((x . total-int) (y . total-int) (z . total-int)))
(fxadd-comm t (x y) (papp fx+ ((pvar . x) (pvar . y))) (papp fx+ ((pvar . y) (pvar . x))) (x y) (x y) ((x . total-fix) (y . total-fix)) ((x . total-fix) (y . total-fix)))
(fxadd-assoc t (x y z) (papp fx+ ((papp fx+ ((pvar . x) (pvar . y))) (pvar . z))) (papp fx+ ((pvar . x) (papp fx+ ((pvar . y) (pvar . z))))) (x y z) (x y z) ((x . total-fix) (y . total-fix) (z . total-fix)) ((x . total-fix) (y . total-fix) (z . total-fix)))
(fxmul-comm t (x y) (papp fx* ((pvar . x) (pvar . y))) (papp fx* ((pvar . y) (pvar . x))) (x y) (x y) ((x . total-fix) (y . total-fix)) ((x . total-fix) (y . total-fix)))
(fxmul-distrib t (x y z) (papp fx* ((pvar . x) (papp fx+ ((pvar . y) (pvar . z))))) (papp fx+ ((papp fx* ((pvar . x) (pvar . y))) (papp fx* ((pvar . x) (pvar . z))))) (x y z) (x y z) ((x . total-fix) (y . total-fix) (z . total-fix)) ((x . total-fix) (y . total-fix) (z . total-fix)))
(if-true nil (a b) (papp if ((plit . t) (pvar . a) (pvar . b))) (pvar . a) nil nil nil nil)
(if-false nil (a b) (papp if ((plit) (pvar . a) (pvar . b))) (pvar . b) nil nil nil nil)
(if-same nil (c a) (papp if ((pvar . c) (pvar . a) (pvar . a))) (pvar . a) (c a) nil ((c . total)) nil)
(and-true nil (x) (papp and ((plit . t) (pvar . x))) (pvar . x) nil nil nil nil)
(and-false nil (x) (papp and ((plit) (pvar . x))) (plit) nil nil nil nil)
(or-false nil (x) (papp or ((plit) (pvar . x))) (pvar . x) nil nil nil nil)
(or-true nil (x) (papp or ((plit . t) (pvar . x))) (plit . t) nil nil nil nil)
(append-nil-l nil (xs) (papp append ((plit) (pvar . xs))) (pvar . xs) nil nil ((xs . total)) nil)
(car-cons nil (a b) (papp car ((papp cons ((pvar . a) (pvar . b))))) (pvar . a) (b) nil ((a . total) (b . total)) nil)
(cdr-cons nil (a b) (papp cdr ((papp cons ((pvar . a) (pvar . b))))) (pvar . b) (a) nil ((a . total) (b . total)) nil)
END BUILTIN LAW DEFINITIONS
-/

namespace AlienOptRules

/-! ============================================================================
    Section 1: 61-Bit Signed Fixnum Representation & UInt64 Low-Tag Bijection
    ============================================================================ -/

/-- `2^61` (modulus of Alien's 61-bit signed fixnums). -/
abbrev FX_MOD  : Int := 2305843009213693952

/-- `2^60` (half-range of Alien's 61-bit signed fixnums: `[-2^60, 2^60 - 1]`). -/
abbrev FX_HALF : Int := 1152921504606846976

/-- Alien's 61-bit signed wrap function over mathematical integers. -/
@[simp] def fxWrap61 (n : Int) : Int :=
  let m := n % FX_MOD
  if m ≥ FX_HALF then m - FX_MOD else m

/-- Predicate: integer `n` fits in Alien's 61-bit signed fixnum range `[-2^60, 2^60 - 1]`. -/
@[simp] def isFixnumInt (n : Int) : Prop :=
  -FX_HALF ≤ n ∧ n < FX_HALF

instance (n : Int) : Decidable (isFixnumInt n) :=
  inferInstanceAs (Decidable (-FX_HALF ≤ n ∧ n < FX_HALF))

/-- Low 3-bit value tag (`0` = fixnum, `1..6` = heap pointer, `7` = nil). -/
@[simp] def tagOf (w : UInt64) : UInt64 := w &&& 7

/-- Machine word `w` is a valid low-tagged fixnum iff its bottom 3 bits are zero. -/
@[simp] def isFixnumWord (w : UInt64) : Prop := tagOf w = 0

/-- 64-bit arithmetic right shift modeling x86-64 `sar r64, cl`. -/
@[simp] def sar64 (w : UInt64) (s : UInt64) : UInt64 :=
  UInt64.ofBitVec (BitVec.sshiftRight w.toBitVec (s.toNat % 64))

/-- Encode a 61-bit fixnum into a 64-bit low-tag-`0` machine word (`v <<< 3`). -/
@[simp] def encodeFixBV (v : BitVec 61) : UInt64 :=
  UInt64.ofBitVec ((BitVec.setWidth 64 v) <<< 3)

/-- Decode a 64-bit low-tag-`0` machine word into its 61-bit fixnum payload. -/
@[simp] def decodeFixBV (w : UInt64) : BitVec 61 :=
  BitVec.setWidth 61 (w.toBitVec >>> 3)

/-- Exact x86-64 low-tagged machine operations from `src/xa_air_rt_w1_num.aln`. -/
@[simp] def rawFxAdd (a b : UInt64) : UInt64 := a + b
@[simp] def rawFxSub (a b : UInt64) : UInt64 := a - b
@[simp] def rawFxMul (a b : UInt64) : UInt64 := (sar64 a 3) * b
@[simp] def rawFxAnd (a b : UInt64) : UInt64 := a &&& b
@[simp] def rawFxOr  (a b : UInt64) : UInt64 := a ||| b
@[simp] def rawFxXor (a b : UInt64) : UInt64 := a ^^^ b
@[simp] def rawFxShl (a b : UInt64) : UInt64 := a <<< ((sar64 b 3) &&& 63)
@[simp] def rawFxShr (a b : UInt64) : UInt64 := (sar64 (sar64 a 3) ((sar64 b 3) &&& 63)) <<< 3

/-- 61-bit left shift matching x86-64 `shl rax, cl` (`cl = (sar b, 3) & 63`). -/
@[simp] def fxShl61 (v s : BitVec 61) : BitVec 61 :=
  v <<< (s.toNat % 64)

/-- 61-bit arithmetic right shift matching x86-64 `sar rax, cl`. -/
@[simp] def fxShr61 (v s : BitVec 61) : BitVec 61 :=
  BitVec.sshiftRight v (s.toNat % 64)

private theorem isFixnumWord_iff_low3 (w : UInt64) :
    isFixnumWord w ↔ ∀ i : Nat, i < 3 → w.toBitVec.getLsbD i = false := by
  constructor
  · intro h i hi
    have hbv : w.toBitVec &&& (7 : UInt64).toBitVec = 0#64 := congrArg UInt64.toBitVec h
    have hbit := congrArg (fun x => x.getLsbD i) hbv; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
    have h7i : ((7 : UInt64).toBitVec).getLsbD i = true := by
      have : i = 0 \/ i = 1 \/ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [h7i, Bool.and_true] at hbit; exact hbit
  · intro h
    apply UInt64.toBitVec_inj.mp; change w.toBitVec &&& (7 : UInt64).toBitVec = 0#64; apply BitVec.eq_of_getLsbD_eq
    intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]; by_cases h3 : i < 3
    . rw [h i h3, Bool.false_and]
    · have h7i : ((7 : UInt64).toBitVec).getLsbD i = false := by
        rw [show ((7 : UInt64).toBitVec) = 7#64 from rfl, BitVec.getLsbD_ofNat]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 8 ≤ 2 ^ i := by
          have : 2 ^ 3 <= 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); simpa using this
        have hdiv : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega); rw [hdiv]
        simp
      rw [h7i, Bool.and_false]

/-- Every encoded 61-bit fixnum has low 3-bit tag `0`. -/
theorem encodeFixBV_isFixnumWord (v : BitVec 61) : isFixnumWord (encodeFixBV v) := by
  rw [isFixnumWord_iff_low3]; intro i hi; simp only [encodeFixBV, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_shiftLeft]
  have hge : Not (3 <= i) := by omega
  simp [hge]

/-- Bijection (left inverse): decoding an encoded 61-bit fixnum recovers the exact `BitVec 61`. -/
theorem decodeFixBV_encodeFixBV (v : BitVec 61) : decodeFixBV (encodeFixBV v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [decodeFixBV, encodeFixBV, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have h1 : Not (3 + i < 3) := by omega
  have h2 : 3 + i < 64 := by omega
  have h3 : 3 + i - 3 = i := by omega
  have h4 : i < 64 := by omega
  simp [hi, h1, h2, h3, h4]

/-- Bijection (right inverse): encoding a decoded low-tag-`0` word recovers the exact `UInt64`. -/
theorem encodeFixBV_decodeFixBV (w : UInt64) (hw : isFixnumWord w) :
    encodeFixBV (decodeFixBV w) = w := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeFixBV, decodeFixBV, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h3 : i < 3; . have hlow := (isFixnumWord_iff_low3 w).mp hw i h3; simp [h3, hlow]
  · have hsub : i - 3 < 61 := by omega
    have hsub64 : i - 3 < 64 := by omega
    have hadd : 3 + (i - 3) = i := by omega
    simp [hi, h3, hsub, hsub64, hadd]

/-- Every `BitVec 61` signed integer lies strictly inside `[-2^60, 2^60 - 1]`. -/
theorem bv61_toInt_fits (v : BitVec 61) : isFixnumInt v.toInt := by
  unfold isFixnumInt; have hlo : -(2 : Int) ^ (61 - 1) <= v.toInt := BitVec.le_toInt v
  have hhi : v.toInt < (2 : Int) ^ (61 - 1) := BitVec.toInt_lt (x := v)
  have hpow : (2 : Int) ^ (61 - 1) = FX_HALF := by decide
  rw [hpow] at hlo hhi; exact .intro hlo hhi

/-- `BitVec.toInt` of `BitVec.ofInt 61 n` agrees exactly with `fxWrap61 n`. -/
theorem bv61_ofInt_toInt_eq_fxWrap61 (n : Int) :
    (BitVec.ofInt 61 n).toInt = fxWrap61 n := by
  rw [BitVec.toInt_ofInt]; unfold fxWrap61 Int.bmod; dsimp only [FX_MOD, FX_HALF]
  have hpow : ((2 ^ 61 : Nat) : Int) = 2305843009213693952 := by decide
  rw [hpow]; have hnonneg : 0 <= n % (2305843009213693952 : Int) := Int.emod_nonneg n (by decide)
  have hlt : n % (2305843009213693952 : Int) < 2305843009213693952 := Int.emod_lt_of_pos n (by decide)
  split <;> split <;> omega

/-- `fxWrap61` is the identity on any integer in `[-2^60, 2^60 - 1]`. -/
theorem fxWrap61_of_fits {n : Int} (hn : isFixnumInt n) : fxWrap61 n = n := by
  unfold isFixnumInt at hn; unfold fxWrap61; dsimp only [FX_HALF, FX_MOD] at hn |-; by_cases h0 : 0 <= n
  · have hmod : n % (2305843009213693952 : Int) = n :=
      Int.emod_eq_of_lt h0 (by omega)
    rw [hmod]
    split <;> omega
  · have h1 : (n + 2305843009213693952) % (2305843009213693952 : Int) =
              n + 2305843009213693952 := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (n + 2305843009213693952) % (2305843009213693952 : Int) =
              n % (2305843009213693952 : Int) := Int.add_emod_right n 2305843009213693952
    have hmod : n % (2305843009213693952 : Int) = n + 2305843009213693952 := by omega
    rw [hmod]
    split <;> omega

private theorem signExtend64_toNat_mod (a : BitVec 61) :
    (BitVec.signExtend 64 a).toNat % 2 ^ 61 = a.toNat := by
  have htr : BitVec.setWidth 61 (BitVec.signExtend 64 a) = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
               show i < 64 by omega, decide_true, Bool.true_and, ite_true]
  have h := congrArg BitVec.toNat htr; simpa [BitVec.toNat_setWidth] using h

/-- Encoding is a ring & bitwise homomorphism from `BitVec 61` into low-tag-`0` `UInt64` machine words. -/
private theorem sar64_encodeFixBV_eq_signExtend (v : BitVec 61) :
    (sar64 (encodeFixBV v) 3).toBitVec = BitVec.signExtend 64 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sar64, encodeFixBV, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_sshiftRight,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
  rw [h3]; have hnot64 : Not (64 <= i) := by omega
  by_cases hlt : i < 61
  · have hsum : 3 + i < 64 := by omega
    have hnot3 : Not (3 + i < 3) := by omega
    have hsub : 3 + i - 3 = i := by omega
    simp [hi, hlt, hsum, hsub, hnot64, hnot3]
  · have hnot : ¬ (3 + i < 64) := by omega
    have hmsb : ((BitVec.setWidth 64 v) <<< 3).msb = v.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]; simp
    simp [hi, hlt, hnot, hnot64, hmsb]

theorem rawFxAdd_faithful (a b : BitVec 61) :
    rawFxAdd (encodeFixBV a) (encodeFixBV b) = encodeFixBV (a + b) := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  simp only [rawFxAdd, encodeFixBV, UInt64.toBitVec_add, UInt64.toBitVec_ofBitVec,
             BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 61 := a.isLt; have hb : b.toNat < 2 ^ 61 := b.isLt; have h1 : a.toNat < 2 ^ 64 := by omega
  have h2 : b.toNat < 2 ^ 64 := by omega
  have h3 : (a.toNat + b.toNat) % 2 ^ 61 < 2 ^ 64 := by
    have := Nat.mod_lt (a.toNat + b.toNat) (by decide : 0 < 2 ^ 61)
    omega
  simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  have h64 : (2 : Nat) ^ 64 = 2 ^ 61 * 8 := by decide
  have h8 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h64, h8]; omega

theorem rawFxSub_faithful (a b : BitVec 61) :
    rawFxSub (encodeFixBV a) (encodeFixBV b) = encodeFixBV (a - b) := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  simp only [rawFxSub, encodeFixBV, UInt64.toBitVec_sub, UInt64.toBitVec_ofBitVec,
             BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 61 := a.isLt; have hb : b.toNat < 2 ^ 61 := b.isLt; have h1 : a.toNat < 2 ^ 64 := by omega
  have h2 : b.toNat < 2 ^ 64 := by omega
  have h3 : (2 ^ 61 - b.toNat + a.toNat) % 2 ^ 61 < 2 ^ 64 := by
    have := Nat.mod_lt (2 ^ 61 - b.toNat + a.toNat) (by decide : 0 < 2 ^ 61); omega
  simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  have h64 : (2 : Nat) ^ 64 = 2 ^ 61 * 8 := by decide
  have h8 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h64, h8]; omega

theorem rawFxMul_faithful (a b : BitVec 61) :
    rawFxMul (encodeFixBV a) (encodeFixBV b) = encodeFixBV (a * b) := by
  apply UInt64.toBitVec_inj.mp
  change (sar64 (encodeFixBV a) 3).toBitVec * ((BitVec.setWidth 64 b) <<< 3) = (BitVec.setWidth 64 (a * b)) <<< 3
  rw [sar64_encodeFixBV_eq_signExtend]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]; have hb : b.toNat < 2 ^ 61 := b.isLt
  have hb64 : b.toNat < 2 ^ 64 := by omega
  have hab64 : a.toNat * b.toNat % 2 ^ 61 < 2 ^ 64 := by
    have := Nat.mod_lt (a.toNat * b.toNat) (by decide : 0 < 2 ^ 61); omega
  simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hab64]; have h8 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h8]; have hmul8 : (b.toNat * 8) % 2 ^ 64 = b.toNat * 8 := Nat.mod_eq_of_lt (by omega); rw [hmul8]
  have hgoal : ∀ x y : Nat,
      (x * (y * 8)) % 2 ^ 64 = (((x % 2 ^ 61) * y) % 2 ^ 61) * 8 % 2 ^ 64 := by
    intro x y; have h64 : (2 : Nat) ^ 64 = 2 ^ 61 * 8 := by decide
    rw [h64, <- Nat.mul_assoc, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]; congr 1
    rw [Nat.mod_mod, Nat.mul_mod x y, Nat.mul_mod (x % 2 ^ 61) y, Nat.mod_mod]
  rw [hgoal (BitVec.signExtend 64 a).toNat b.toNat, signExtend64_toNat_mod]

theorem rawFxAnd_faithful (a b : BitVec 61) :
    rawFxAnd (encodeFixBV a) (encodeFixBV b) = encodeFixBV (a &&& b) := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rawFxAnd, encodeFixBV, UInt64.toBitVec_and, UInt64.toBitVec_ofBitVec,
             BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h3 : i < 3; . simp [h3]
  · have hsub : i - 3 < 61 := by omega
    have hsub64 : i - 3 < 64 := by omega
    simp [hi, h3, hsub, hsub64]

theorem rawFxOr_faithful (a b : BitVec 61) :
    rawFxOr (encodeFixBV a) (encodeFixBV b) = encodeFixBV (a ||| b) := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rawFxOr, encodeFixBV, UInt64.toBitVec_or, UInt64.toBitVec_ofBitVec,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h3 : i < 3; . simp [h3]
  · have hsub : i - 3 < 61 := by omega
    have hsub64 : i - 3 < 64 := by omega
    simp [hi, h3, hsub, hsub64]

theorem rawFxXor_faithful (a b : BitVec 61) :
    rawFxXor (encodeFixBV a) (encodeFixBV b) = encodeFixBV (a ^^^ b) := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rawFxXor, encodeFixBV, UInt64.toBitVec_xor, UInt64.toBitVec_ofBitVec,
             BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h3 : i < 3; . simp [h3]
  · have hsub : i - 3 < 61 := by omega
    have hsub64 : i - 3 < 64 := by omega
    simp [hi, h3, hsub, hsub64]

private theorem shiftMask63_encodeFixBV (s : BitVec 61) :
    ((sar64 (encodeFixBV s) 3) &&& 63).toNat = s.toNat % 64 := by
  have h1 : ((sar64 (encodeFixBV s) 3) &&& 63).toBitVec =
      (BitVec.signExtend 64 s) &&& (63 : UInt64).toBitVec := by
    rw [UInt64.toBitVec_and, sar64_encodeFixBV_eq_signExtend]
  have h2 : ((sar64 (encodeFixBV s) 3) &&& 63).toNat =
      ((BitVec.signExtend 64 s) &&& (63 : UInt64).toBitVec).toNat :=
    congrArg BitVec.toNat h1
  rw [h2, BitVec.toNat_and]; have h63 : ((63 : UInt64).toBitVec).toNat = 2 ^ 6 - 1 := by decide
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  have hdvd : 64 ∣ 2 ^ 61 := by decide
  rw [<- signExtend64_toNat_mod s, Nat.mod_mod_of_dvd _ hdvd]

theorem rawFxShl_faithful (a s : BitVec 61) :
    rawFxShl (encodeFixBV a) (encodeFixBV s) = encodeFixBV (fxShl61 a s) := by
  apply UInt64.toBitVec_inj.mp
  change ((BitVec.setWidth 64 a) <<< 3) <<< (((sar64 (encodeFixBV s) 3) &&& 63).toNat % 64) =
         (BitVec.setWidth 64 (a <<< (s.toNat % 64))) <<< 3
  rw [shiftMask63_encodeFixBV, Nat.mod_mod]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]; by_cases hlt1 : i < s.toNat % 64
  · by_cases hlt3 : i < 3
    . simp [hlt1, hlt3]
    · have hlt2 : i - 3 < s.toNat % 64 := by omega
      simp [hlt1, hlt3, hlt2]
  · by_cases hlt3 : i < 3
    · have hlt4 : i - s.toNat % 64 < 3 := by omega
      simp [hlt1, hlt3, hlt4]
    · by_cases hlt2 : i - 3 < s.toNat % 64
      · have hlt4 : i - s.toNat % 64 < 3 := by omega
        simp [hlt1, hlt3, hlt2, hlt4]
      · have hnot4 : ¬ (i - s.toNat % 64 < 3) := by omega
        have hsub64a : i - s.toNat % 64 < 64 := by omega
        have hsub64d : i - 3 - s.toNat % 64 < 64 := by omega
        have hsub61b : i - 3 < 61 := by omega
        have hsub64c : i - 3 < 64 := by omega
        have heq : i - s.toNat % 64 - 3 = i - 3 - s.toNat % 64 := by omega
        simp [hlt1, hlt3, hlt2, hnot4, hsub64a, hsub64d, hsub61b, hsub64c, heq]

theorem rawFxShr_faithful (a s : BitVec 61) :
    rawFxShr (encodeFixBV a) (encodeFixBV s) = encodeFixBV (fxShr61 a s) := by
  apply UInt64.toBitVec_inj.mp
  change (BitVec.sshiftRight (sar64 (encodeFixBV a) 3).toBitVec
           (((sar64 (encodeFixBV s) 3) &&& 63).toNat % 64)) <<< ((3 : UInt64).toNat % 64) =
         (BitVec.setWidth 64 (BitVec.sshiftRight a (s.toNat % 64))) <<< 3
  rw [sar64_encodeFixBV_eq_signExtend, shiftMask63_encodeFixBV, Nat.mod_mod]
  have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
  rw [h3]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  by_cases hlt3 : i < 3; . simp [hlt3]
  · have hsub64 : i - 3 < 64 := by omega
    have hnot64 : Not (64 <= i - 3) := by omega
    have hnot61 : Not (61 <= i - 3) := by omega
    have hmsb : (BitVec.signExtend 64 a).msb = a.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]; simp
    by_cases hlt : s.toNat % 64 + (i - 3) < 61
    · have hlt64 : s.toNat % 64 + (i - 3) < 64 := by omega
      simp [hlt3, hsub64, hnot64, hnot61, hlt, hlt64]
    · by_cases hlt64 : s.toNat % 64 + (i - 3) < 64
      (. simp [hlt3, hsub64, hnot64, hnot61, hlt, hlt64]); . simp [hlt3, hsub64, hnot64, hnot61, hlt, hlt64, hmsb]


/-! ============================================================================
    Section 2: Dynamic Value Domain (`OptVal`) & Partial Evaluation (`EvalRes`)
    ============================================================================ -/

/-- Alien dynamic runtime values modeled for optimizer soundness certification. -/
inductive OptVal where
  | fix   : BitVec 61 → OptVal
  | big   : Int → OptVal
  | nil   : OptVal
  | tVal  : OptVal
  | pair  : OptVal → OptVal → OptVal
  | other : Nat → OptVal
  deriving DecidableEq, Repr

/-- Convenience constructor for a 61-bit fixnum literal. -/
def ofFix (n : Int) : OptVal := .fix (BitVec.ofInt 61 n)

/-- Canonical Alien integer boxing (`fix` when in `[-2^60, 2^60 - 1]`, else `big`). -/
def ofInt (n : Int) : OptVal :=
  if isFixnumInt n then .fix (BitVec.ofInt 61 n) else .big n

/-- Extract mathematical integer from an integer value (`fix` or `big`). -/
def asInt? : OptVal → Option Int
  | .fix v => some v.toInt
  | .big n => some n
  | _      => none

/-- Partial evaluation result:
    * `.ok v`          -- normal single-value return `v`
    * `.mv v1 v2 rest` -- normal multi-value return `[v1, v2, ...rest]` (`≥ 2` values)
    * `.trap`          -- runtime trap -/
inductive EvalRes where
  | ok   : OptVal → EvalRes
  | mv   : OptVal → OptVal → List OptVal → EvalRes
  | trap : EvalRes
  deriving DecidableEq, Repr

/-- Primary value of a non-trapping `EvalRes` (strict call-argument truncation). -/
@[simp] def EvalRes.primary? : EvalRes → Option OptVal
  | .ok v     => some v
  | .mv v _ _ => some v
  | .trap     => none

/-- Value predicates matching `tools/xa_opt.aln` type/totality guards. -/
@[simp] def isFixVal : OptVal → Prop
  | .fix _ => True
  | _      => False

/-- Canonical Alien integer: any 61-bit fixnum or normalized out-of-range bignum. -/
@[simp] def isIntVal : OptVal → Prop
  | .fix _ => True
  | .big n => ¬ isFixnumInt n
  | _      => False

/-- Proper nil-terminated cons list (`nil` or `(pair a tail)` where `tail` is proper). -/
inductive isProperList : OptVal → Prop where
  | nil  : isProperList .nil
  | cons : ∀ (a d : OptVal), isProperList d → isProperList (.pair a d)

/-- Partial-result guard predicates corresponding 1-to-1 to `xao-expr-satisfies-req-p`.
    Multi-value `.mv` results are excluded from every single-value guard predicate. -/
@[simp] def isIntRes : EvalRes → Prop
  | .ok v     => isIntVal v
  | .mv _ _ _ => False
  | .trap     => True

@[simp] def isFixRes : EvalRes → Prop
  | .ok v     => isFixVal v
  | .mv _ _ _ => False
  | .trap     => True

@[simp] def isTotalIntRes (r : EvalRes) : Prop :=
  ∃ v, r = .ok v ∧ isIntVal v

@[simp] def isTotalFixRes (r : EvalRes) : Prop :=
  ∃ v : BitVec 61, r = .ok (.fix v)

@[simp] def isListRes : EvalRes → Prop
  | .ok v     => isProperList v
  | .mv _ _ _ => False
  | .trap     => True

@[simp] def isTotalRes (r : EvalRes) : Prop :=
  ∃ v, r = .ok v

/-- Alien truthiness: every value except `nil` is truthy. -/
@[simp] def isTruthyBool : OptVal → Bool
  | .nil => false
  | _    => true

/-- Exact Alien `not` primitive (`nil -> t`, anything else -> `nil`, truncates multi-value arg). -/
@[simp] def evalNot (r : EvalRes) : EvalRes :=
  match r.primary? with
  | none => .trap
  | some v => .ok (if isTruthyBool v then .nil else .tVal)

/-- Exact arbitrary-precision integer operators `+`, `-`, `*` (`rt_add2`/`rt_sub2`/`rt_mul2`). -/
@[simp] def evalAdd (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b =>
    match asInt? a, asInt? b with
    | some x, some y => .ok (ofInt (x + y))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalSub (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b =>
    match asInt? a, asInt? b with
    | some x, some y => .ok (ofInt (x - y))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalMul (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b =>
    match asInt? a, asInt? b with
    | some x, some y => .ok (ofInt (x * y))
    | _, _ => .trap
  | _, _ => .trap

/-- Exact 61-bit wrapping fixnum operators (`rt_b_fx_*`, trapping on non-fixnums incl. bignums). -/
@[simp] def evalFxAdd (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (.fix (a + b))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxSub (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (.fix (a - b))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxMul (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (.fix (a * b))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxAnd (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (.fix (a &&& b))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxOr (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (.fix (a ||| b))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxXor (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (.fix (a ^^^ b))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxShl (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (.fix (fxShl61 a b))
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxShr (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (.fix (fxShr61 a b))
    | _, _ => .trap
  | _, _ => .trap

/-- Lazy short-circuit control & boolean forms (`if`, `and`, `or`), preserving multi-value returns. -/
@[simp] def evalIf (c tBranch eBranch : EvalRes) : EvalRes :=
  match c with
  | .trap => .trap
  | .ok v => if isTruthyBool v then tBranch else eBranch
  | .mv v _ _ => if isTruthyBool v then tBranch else eBranch

@[simp] def evalAnd (a b : EvalRes) : EvalRes :=
  match a with
  | .trap => .trap
  | .ok v => if isTruthyBool v then b else .ok .nil
  | .mv v _ _ => if isTruthyBool v then b else .ok .nil

@[simp] def evalOr (a b : EvalRes) : EvalRes :=
  match a with
  | .trap => .trap
  | .ok v => if isTruthyBool v then .ok v else b
  | .mv v v2 rest => if isTruthyBool v then .mv v v2 rest else b

/-- Exact list primitives matching `src/xa_air_rt_w1_data.aln` (`rt_b_cons`/`car`/`cdr`/`reverse`/`append`).
    Strict call arguments truncate multi-value inputs to their primary value. -/
@[simp] def evalCons (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b => .ok (.pair a b)
  | _, _ => .trap

@[simp] def evalCar (r : EvalRes) : EvalRes :=
  match r.primary? with
  | some v =>
    match v with
    | .nil => .ok .nil
    | .pair a _ => .ok a
    | _ => .trap
  | none => .trap

@[simp] def evalCdr (r : EvalRes) : EvalRes :=
  match r.primary? with
  | some v =>
    match v with
    | .nil => .ok .nil
    | .pair _ b => .ok b
    | _ => .trap
  | none => .trap

/-- Exact `rt_b_reverse` loop: walks pairs pushing `car` onto `acc`, stops on any non-pair. -/
def valRevAppend : OptVal → OptVal → OptVal
  | .pair a d, acc => valRevAppend d (.pair a acc)
  | _, acc         => acc

@[simp] def valReverse (xs : OptVal) : OptVal :=
  valRevAppend xs .nil

/-- Exact 2-arg `rt_b_append`: `valRevAppend (valReverse a) b`. -/
@[simp] def valAppend (a b : OptVal) : OptVal :=
  valRevAppend (valReverse a) b

@[simp] def evalReverse (r : EvalRes) : EvalRes :=
  match r.primary? with
  | none => .trap
  | some xs => .ok (valReverse xs)

@[simp] def evalAppend (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b => .ok (valAppend a b)
  | _, _ => .trap


/-! ============================================================================
    Section 3: Core Algebraic, BitVec-61 & List Helper Lemmas
    ============================================================================ -/

private theorem bv61_ofInt_toInt (v : BitVec 61) : BitVec.ofInt 61 v.toInt = v := by exact BitVec.ofInt_toInt

private theorem ofInt_asInt_id {v : OptVal} (hv : isIntVal v) :
    ∃ n : Int, asInt? v = some n ∧ ofInt n = v := by
  cases v with
  | fix bv => refine .intro bv.toInt (.intro rfl ?_); simp only [ofInt, bv61_toInt_fits bv, reduceIte, bv61_ofInt_toInt]
  | big n => simp only [isIntVal] at hv; refine .intro n (.intro rfl ?_); simp only [ofInt, hv, reduceIte]
  | nil => simp [isIntVal] at hv
  | tVal => simp [isIntVal] at hv
  | pair _ _ => simp [isIntVal] at hv
  | other _ => simp [isIntVal] at hv

private theorem asInt_ofInt (n : Int) : asInt? (ofInt n) = some n := by
  unfold ofInt; split; (. rename_i h; simp only [asInt?, bv61_ofInt_toInt_eq_fxWrap61, fxWrap61_of_fits h]); . rfl

private theorem ofInt_zero : ofInt 0 = ofFix 0 := by
  have h : isFixnumInt 0 := by decide
  simp only [ofInt, ofFix, h, reduceIte]

private theorem asInt_ofFix0 : asInt? (ofFix 0) = some 0 := by decide
private theorem asInt_ofFix1 : asInt? (ofFix 1) = some 1 := by decide

private theorem bv61_sub_add_cancel (a b : BitVec 61) : a - b + b = a := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub]; have ha : a.toNat < 2 ^ 61 := a.isLt
  have hb : b.toNat < 2 ^ 61 := b.isLt; omega

private theorem bv61_add_sub_cancel (a b : BitVec 61) : a + b - b = a := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]; have ha : a.toNat < 2 ^ 61 := a.isLt
  have hb : b.toNat < 2 ^ 61 := b.isLt; omega

private theorem bv61_mul_2 (v : BitVec 61) : v * BitVec.ofInt 61 2 = fxShl61 v (BitVec.ofInt 61 1) := by
  apply BitVec.eq_of_toNat_eq; have h2 : (BitVec.ofInt 61 2).toNat = 2 := by decide
  have h1 : (BitVec.ofInt 61 1).toNat % 64 = 1 := by decide
  simp only [fxShl61, BitVec.toNat_mul, BitVec.toNat_shiftLeft, h2, h1, Nat.shiftLeft_eq]

private theorem bv61_mul_4 (v : BitVec 61) : v * BitVec.ofInt 61 4 = fxShl61 v (BitVec.ofInt 61 2) := by
  apply BitVec.eq_of_toNat_eq; have h4 : (BitVec.ofInt 61 4).toNat = 4 := by decide
  have h2 : (BitVec.ofInt 61 2).toNat % 64 = 2 := by decide
  simp only [fxShl61, BitVec.toNat_mul, BitVec.toNat_shiftLeft, h4, h2, Nat.shiftLeft_eq]

private theorem bv61_mul_8 (v : BitVec 61) : v * BitVec.ofInt 61 8 = fxShl61 v (BitVec.ofInt 61 3) := by
  apply BitVec.eq_of_toNat_eq; have h8 : (BitVec.ofInt 61 8).toNat = 8 := by decide
  have h3 : (BitVec.ofInt 61 3).toNat % 64 = 3 := by decide
  simp only [fxShl61, BitVec.toNat_mul, BitVec.toNat_shiftLeft, h8, h3, Nat.shiftLeft_eq]

private theorem valRevAppend_revAppend (xs acc : OptVal) (hxs : isProperList xs) :
    valRevAppend (valRevAppend xs acc) .nil = valRevAppend acc xs := by
  induction hxs generalizing acc with
  | nil => rfl
  | cons a d _ ih => simpa [valRevAppend] using ih (.pair a acc)

private theorem valReverse_reverse_proper {xs : OptVal} (hxs : isProperList xs) :
    valReverse (valReverse xs) = xs := by simp only [valReverse]; rw [valRevAppend_revAppend xs .nil hxs]; rfl


/-! ============================================================================
    Section 4: Exact Integer Arithmetic Laws (1 - 10)
    ============================================================================ -/

theorem isIntRes_of_isFixRes {r : EvalRes} (h : isFixRes r) : isIntRes r := by
  cases r with
  | trap => trivial
  | mv _ _ _ => exact False.elim h
  | ok v => cases v <;> simp [isFixRes, isFixVal, isIntRes, isIntVal] at h |-

/-- Law 1 (`add-zero-r`): `(+ x 0) -> x` when `x : fix`. -/
theorem law_add_zero_r_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalAdd rx (.ok (ofFix 0)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    rcases ofInt_asInt_id (isIntRes_of_isFixRes hx) with ⟨n, has, hof⟩
    simp only [evalAdd, EvalRes.primary?, has, asInt_ofFix0, Int.add_zero, hof]

/-- Law 2 (`add-zero-l`): `(+ 0 x) -> x` when `x : fix`. -/
theorem law_add_zero_l_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalAdd (.ok (ofFix 0)) rx = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    rcases ofInt_asInt_id (isIntRes_of_isFixRes hx) with ⟨n, has, hof⟩
    simp only [evalAdd, EvalRes.primary?, has, asInt_ofFix0, Int.zero_add, hof]

/-- Law 3 (`sub-zero-r`): `(- x 0) -> x` when `x : fix`. -/
theorem law_sub_zero_r_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalSub rx (.ok (ofFix 0)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    rcases ofInt_asInt_id (isIntRes_of_isFixRes hx) with ⟨n, has, hof⟩
    simp only [evalSub, EvalRes.primary?, has, asInt_ofFix0, Int.sub_zero, hof]

/-- Law 4 (`sub-self`): `(- x x) -> 0` when `x` is pure & `total-int`. -/
theorem law_sub_self_sound (rx : EvalRes) (hx : isTotalIntRes rx) :
    evalSub rx rx = .ok (ofFix 0) := by
  rcases hx with ⟨v, rfl, hv⟩
  rcases ofInt_asInt_id hv with ⟨n, has, _⟩
  simp only [evalSub, EvalRes.primary?, has, Int.sub_self, ofInt_zero]

/-- Law 5 (`mul-one-r`): `(* x 1) -> x` when `x : fix`. -/
theorem law_mul_one_r_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalMul rx (.ok (ofFix 1)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    rcases ofInt_asInt_id (isIntRes_of_isFixRes hx) with ⟨n, has, hof⟩
    simp only [evalMul, EvalRes.primary?, has, asInt_ofFix1, Int.mul_one, hof]

/-- Law 6 (`mul-one-l`): `(* 1 x) -> x` when `x : fix`. -/
theorem law_mul_one_l_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalMul (.ok (ofFix 1)) rx = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    rcases ofInt_asInt_id (isIntRes_of_isFixRes hx) with ⟨n, has, hof⟩
    simp only [evalMul, EvalRes.primary?, has, asInt_ofFix1, Int.one_mul, hof]

/-- Law 7 (`mul-zero-r`): `(* x 0) -> 0` when `x` is pure & `total-int`. -/
theorem law_mul_zero_r_sound (rx : EvalRes) (hx : isTotalIntRes rx) :
    evalMul rx (.ok (ofFix 0)) = .ok (ofFix 0) := by
  rcases hx with ⟨v, rfl, hv⟩
  rcases ofInt_asInt_id hv with ⟨n, has, _⟩
  simp only [evalMul, EvalRes.primary?, has, asInt_ofFix0, Int.mul_zero, ofInt_zero]

/-- Law 8 (`mul-zero-l`): `(* 0 x) -> 0` when `x` is pure & `total-int`. -/
theorem law_mul_zero_l_sound (rx : EvalRes) (hx : isTotalIntRes rx) :
    evalMul (.ok (ofFix 0)) rx = .ok (ofFix 0) := by
  rcases hx with ⟨v, rfl, hv⟩
  rcases ofInt_asInt_id hv with ⟨n, has, _⟩
  simp only [evalMul, EvalRes.primary?, has, asInt_ofFix0, Int.zero_mul, ofInt_zero]

/-- Law 9 (`add-sub-cancel`): `(+ (- x y) y) -> x` when `x : fix` and `y` is pure & `total-int`. -/
theorem law_add_sub_cancel_sound (rx ry : EvalRes) (hx : isFixRes rx) (hy : isTotalIntRes ry) :
    evalAdd (evalSub rx ry) ry = rx := by
  rcases hy with ⟨vy, rfl, hvy⟩
  rcases ofInt_asInt_id hvy with ⟨ny, hasy, _⟩
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok vx =>
    rcases ofInt_asInt_id (isIntRes_of_isFixRes hx) with ⟨nx, hasx, hofx⟩
    simp only [evalSub, evalAdd, EvalRes.primary?, hasx, hasy, asInt_ofInt]
    have hcancel : nx - ny + ny = nx := by omega
    rw [hcancel, hofx]

/-- Law 10 (`sub-add-cancel`): `(- (+ x y) y) -> x` when `x : fix` and `y` is pure & `total-int`. -/
theorem law_sub_add_cancel_sound (rx ry : EvalRes) (hx : isFixRes rx) (hy : isTotalIntRes ry) :
    evalSub (evalAdd rx ry) ry = rx := by
  rcases hy with ⟨vy, rfl, hvy⟩
  rcases ofInt_asInt_id hvy with ⟨ny, hasy, _⟩
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok vx =>
    rcases ofInt_asInt_id (isIntRes_of_isFixRes hx) with ⟨nx, hasx, hofx⟩
    simp only [evalSub, evalAdd, EvalRes.primary?, hasx, hasy, asInt_ofInt]
    have hcancel : nx + ny - ny = nx := by omega
    rw [hcancel, hofx]


/-! ============================================================================
    Section 5: 61-Bit Fixnum Arithmetic, Strength Reduction & Bitwise Laws (11 - 35)
    ============================================================================ -/

/-- Law 11 (`fxadd-zero-r`): `(fx+ x 0) -> x` when `x : fix`. -/
theorem law_fxadd_zero_r_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxAdd rx (.ok (ofFix 0)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxAdd, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 12 (`fxadd-zero-l`): `(fx+ 0 x) -> x` when `x : fix`. -/
theorem law_fxadd_zero_l_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxAdd (.ok (ofFix 0)) rx = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxAdd, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 13 (`fxsub-zero-r`): `(fx- x 0) -> x` when `x : fix`. -/
theorem law_fxsub_zero_r_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxSub rx (.ok (ofFix 0)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxSub, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 14 (`fxsub-self`): `(fx- x x) -> 0` when `x` is pure & `total-fix`. -/
theorem law_fxsub_self_sound (rx : EvalRes) (hx : isTotalFixRes rx) :
    evalFxSub rx rx = .ok (ofFix 0) := by
  rcases hx with ⟨bv, rfl⟩
  simp [evalFxSub, ofFix]

/-- Law 15 (`fxadd-sub-cancel`): `(fx+ (fx- x y) y) -> x` when `x : fix`, `y` pure & `total-fix`. -/
theorem law_fxadd_sub_cancel_sound (rx ry : EvalRes) (hx : isFixRes rx) (hy : isTotalFixRes ry) :
    evalFxAdd (evalFxSub rx ry) ry = rx := by
  rcases hy with ⟨byv, rfl⟩
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok vx =>
    cases vx with
    | fix bx => simp only [evalFxSub, evalFxAdd, EvalRes.primary?, bv61_sub_add_cancel]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 16 (`fxsub-add-cancel`): `(fx- (fx+ x y) y) -> x` when `x : fix`, `y` pure & `total-fix`. -/
theorem law_fxsub_add_cancel_sound (rx ry : EvalRes) (hx : isFixRes rx) (hy : isTotalFixRes ry) :
    evalFxSub (evalFxAdd rx ry) ry = rx := by
  rcases hy with ⟨byv, rfl⟩
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok vx =>
    cases vx with
    | fix bx => simp only [evalFxAdd, evalFxSub, EvalRes.primary?, bv61_add_sub_cancel]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 17 (`fxmul-one-r`): `(fx* x 1) -> x` when `x : fix`. -/
theorem law_fxmul_one_r_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxMul rx (.ok (ofFix 1)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxMul, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 18 (`fxmul-one-l`): `(fx* 1 x) -> x` when `x : fix`. -/
theorem law_fxmul_one_l_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxMul (.ok (ofFix 1)) rx = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxMul, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 19 (`fxmul-zero-r`): `(fx* x 0) -> 0` when `x` is pure & `total-fix`. -/
theorem law_fxmul_zero_r_sound (rx : EvalRes) (hx : isTotalFixRes rx) :
    evalFxMul rx (.ok (ofFix 0)) = .ok (ofFix 0) := by
  rcases hx with ⟨bv, rfl⟩
  simp [evalFxMul, ofFix]

/-- Law 20 (`fxmul-zero-l`): `(fx* 0 x) -> 0` when `x` is pure & `total-fix`. -/
theorem law_fxmul_zero_l_sound (rx : EvalRes) (hx : isTotalFixRes rx) :
    evalFxMul (.ok (ofFix 0)) rx = .ok (ofFix 0) := by
  rcases hx with ⟨bv, rfl⟩
  simp [evalFxMul, ofFix]

/-- Law 21 (`fxmul-2-r`): `(fx* x 2) -> (fxshl x 1)` unconditionally for ALL `EvalRes`. -/
theorem law_fxmul_2_r_sound (rx : EvalRes) :
    evalFxMul rx (.ok (ofFix 2)) = evalFxShl rx (.ok (ofFix 1)) := by
  cases rx with
  | trap => rfl
  | ok v =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix, bv61_mul_2]
    | _ => rfl
  | mv v _ _ =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix, bv61_mul_2]
    | _ => rfl

/-- Law 22 (`fxmul-4-r`): `(fx* x 4) -> (fxshl x 2)` unconditionally for ALL `EvalRes`. -/
theorem law_fxmul_4_r_sound (rx : EvalRes) :
    evalFxMul rx (.ok (ofFix 4)) = evalFxShl rx (.ok (ofFix 2)) := by
  cases rx with
  | trap => rfl
  | ok v =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix, bv61_mul_4]
    | _ => rfl
  | mv v _ _ =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix, bv61_mul_4]
    | _ => rfl

/-- Law 23 (`fxmul-8-r`): `(fx* x 8) -> (fxshl x 3)` unconditionally for ALL `EvalRes`. -/
theorem law_fxmul_8_r_sound (rx : EvalRes) :
    evalFxMul rx (.ok (ofFix 8)) = evalFxShl rx (.ok (ofFix 3)) := by
  cases rx with
  | trap => rfl
  | ok v =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix, bv61_mul_8]
    | _ => rfl
  | mv v _ _ =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix, bv61_mul_8]
    | _ => rfl

/-- Law 24 (`fxmul-2-l`): `(fx* 2 x) -> (fxshl x 1)` unconditionally for ALL `EvalRes`. -/
theorem law_fxmul_2_l_sound (rx : EvalRes) :
    evalFxMul (.ok (ofFix 2)) rx = evalFxShl rx (.ok (ofFix 1)) := by
  cases rx with
  | trap => rfl
  | ok v =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix]; rw [BitVec.mul_comm, bv61_mul_2]
    | _ => rfl
  | mv v _ _ =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix]; rw [BitVec.mul_comm, bv61_mul_2]
    | _ => rfl

/-- Law 25 (`fxmul-4-l`): `(fx* 4 x) -> (fxshl x 2)` unconditionally for ALL `EvalRes`. -/
theorem law_fxmul_4_l_sound (rx : EvalRes) :
    evalFxMul (.ok (ofFix 4)) rx = evalFxShl rx (.ok (ofFix 2)) := by
  cases rx with
  | trap => rfl
  | ok v =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix]; rw [BitVec.mul_comm, bv61_mul_4]
    | _ => rfl
  | mv v _ _ =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix]; rw [BitVec.mul_comm, bv61_mul_4]
    | _ => rfl

/-- Law 26 (`fxmul-8-l`): `(fx* 8 x) -> (fxshl x 3)` unconditionally for ALL `EvalRes`. -/
theorem law_fxmul_8_l_sound (rx : EvalRes) :
    evalFxMul (.ok (ofFix 8)) rx = evalFxShl rx (.ok (ofFix 3)) := by
  cases rx with
  | trap => rfl
  | ok v =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix]; rw [BitVec.mul_comm, bv61_mul_8]
    | _ => rfl
  | mv v _ _ =>
    cases v with
    | fix bv => simp only [evalFxMul, evalFxShl, EvalRes.primary?, ofFix]; rw [BitVec.mul_comm, bv61_mul_8]
    | _ => rfl

/-- Law 27 (`fxand-zero-r`): `(fxand x 0) -> 0` when `x` is pure & `total-fix`. -/
theorem law_fxand_zero_r_sound (rx : EvalRes) (hx : isTotalFixRes rx) :
    evalFxAnd rx (.ok (ofFix 0)) = .ok (ofFix 0) := by
  rcases hx with ⟨bv, rfl⟩
  simp [evalFxAnd, ofFix]

/-- Law 28 (`fxand-zero-l`): `(fxand 0 x) -> 0` when `x` is pure & `total-fix`. -/
theorem law_fxand_zero_l_sound (rx : EvalRes) (hx : isTotalFixRes rx) :
    evalFxAnd (.ok (ofFix 0)) rx = .ok (ofFix 0) := by
  rcases hx with ⟨bv, rfl⟩
  simp [evalFxAnd, ofFix]

/-- Law 29 (`fxor-zero-r`): `(fxor x 0) -> x` when `x : fix`. -/
theorem law_fxor_zero_r_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxOr rx (.ok (ofFix 0)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxOr, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 30 (`fxor-zero-l`): `(fxor 0 x) -> x` when `x : fix`. -/
theorem law_fxor_zero_l_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxOr (.ok (ofFix 0)) rx = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxOr, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 31 (`fxxor-zero-r`): `(fxxor x 0) -> x` when `x : fix`. -/
theorem law_fxxor_zero_r_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxXor rx (.ok (ofFix 0)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxXor, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 32 (`fxxor-zero-l`): `(fxxor 0 x) -> x` when `x : fix`. -/
theorem law_fxxor_zero_l_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxXor (.ok (ofFix 0)) rx = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv => simp [evalFxXor, ofFix]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 33 (`fxxor-self`): `(fxxor x x) -> 0` when `x` is pure & `total-fix`. -/
theorem law_fxxor_self_sound (rx : EvalRes) (hx : isTotalFixRes rx) :
    evalFxXor rx rx = .ok (ofFix 0) := by
  rcases hx with ⟨bv, rfl⟩
  simp [evalFxXor, ofFix]

/-- Law 34 (`fxshl-zero`): `(fxshl x 0) -> x` when `x : fix`. -/
theorem law_fxshl_zero_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxShl rx (.ok (ofFix 0)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv =>
      have h0 : (BitVec.ofInt 61 0).toNat % 64 = 0 := by decide
      simp only [evalFxShl, EvalRes.primary?, fxShl61, ofFix, h0, BitVec.shiftLeft_zero]
    | _ => simp [isFixRes, isFixVal] at hx

/-- Law 35 (`fxshr-zero`): `(fxshr x 0) -> x` when `x : fix`. -/
theorem law_fxshr_zero_sound (rx : EvalRes) (hx : isFixRes rx) :
    evalFxShr rx (.ok (ofFix 0)) = rx := by
  cases rx with
  | trap => rfl
  | mv _ _ _ => exact False.elim hx
  | ok v =>
    cases v with
    | fix bv =>
      have h0 : (BitVec.ofInt 61 0).toNat % 64 = 0 := by decide
      simp only [evalFxShr, EvalRes.primary?, fxShr61, ofFix, h0, BitVec.sshiftRight_zero]
    | _ => simp [isFixRes, isFixVal] at hx


/-! ============================================================================
    Section 6: Bidirectional Algebraic Laws (36 - 43, strict `lhs = rhs`)
    ============================================================================ -/

/-- Law 36 (`add-comm`, bidi): `(+ x y) = (+ y x)` when `x, y` are pure & `total-int` (`rxy-tint`). -/
theorem law_add_comm_sound (rx ry : EvalRes) (hx : isTotalIntRes rx) (hy : isTotalIntRes ry) :
    evalAdd rx ry = evalAdd ry rx := by
  rcases hx with ⟨vx, rfl, hvx⟩
  rcases hy with ⟨vy, rfl, hvy⟩
  rcases ofInt_asInt_id hvx with ⟨nx, hasx, _⟩
  rcases ofInt_asInt_id hvy with ⟨ny, hasy, _⟩
  simp [evalAdd, hasx, hasy, Int.add_comm]

/-- Law 37 (`add-assoc`, bidi): `(+ (+ x y) z) = (+ x (+ y z))` when `x, y, z` are pure & `total-int`. -/
theorem law_add_assoc_sound (rx ry rz : EvalRes)
    (hx : isTotalIntRes rx) (hy : isTotalIntRes ry) (hz : isTotalIntRes rz) :
    evalAdd (evalAdd rx ry) rz = evalAdd rx (evalAdd ry rz) := by
  rcases hx with ⟨vx, rfl, hvx⟩
  rcases hy with ⟨vy, rfl, hvy⟩
  rcases hz with ⟨vz, rfl, hvz⟩
  rcases ofInt_asInt_id hvx with ⟨nx, hasx, _⟩
  rcases ofInt_asInt_id hvy with ⟨ny, hasy, _⟩
  rcases ofInt_asInt_id hvz with ⟨nz, hasz, _⟩
  simp [evalAdd, hasx, hasy, hasz, asInt_ofInt, Int.add_assoc]

/-- Law 38 (`mul-comm`, bidi): `(* x y) = (* y x)` when `x, y` are pure & `total-int` (`rxy-tint`). -/
theorem law_mul_comm_sound (rx ry : EvalRes) (hx : isTotalIntRes rx) (hy : isTotalIntRes ry) :
    evalMul rx ry = evalMul ry rx := by
  rcases hx with ⟨vx, rfl, hvx⟩
  rcases hy with ⟨vy, rfl, hvy⟩
  rcases ofInt_asInt_id hvx with ⟨nx, hasx, _⟩
  rcases ofInt_asInt_id hvy with ⟨ny, hasy, _⟩
  simp [evalMul, hasx, hasy, Int.mul_comm]

/-- Law 39 (`mul-distrib`, bidi): `(* x (+ y z)) = (+ (* x y) (* x z))` when `x, y, z` pure & `total-int`. -/
theorem law_mul_distrib_sound (rx ry rz : EvalRes)
    (hx : isTotalIntRes rx) (hy : isTotalIntRes ry) (hz : isTotalIntRes rz) :
    evalMul rx (evalAdd ry rz) = evalAdd (evalMul rx ry) (evalMul rx rz) := by
  rcases hx with ⟨vx, rfl, hvx⟩
  rcases hy with ⟨vy, rfl, hvy⟩
  rcases hz with ⟨vz, rfl, hvz⟩
  rcases ofInt_asInt_id hvx with ⟨nx, hasx, _⟩
  rcases ofInt_asInt_id hvy with ⟨ny, hasy, _⟩
  rcases ofInt_asInt_id hvz with ⟨nz, hasz, _⟩
  simp [evalAdd, evalMul, hasx, hasy, hasz, asInt_ofInt, Int.mul_add]

/-- Law 40 (`fxadd-comm`, bidi): `(fx+ x y) = (fx+ y x)` when `x, y` are pure & `total-fix` (`rxy-tfix`). -/
theorem law_fxadd_comm_sound (rx ry : EvalRes) (hx : isTotalFixRes rx) (hy : isTotalFixRes ry) :
    evalFxAdd rx ry = evalFxAdd ry rx := by
  rcases hx with ⟨bx, rfl⟩
  rcases hy with ⟨byv, rfl⟩
  simp [evalFxAdd, BitVec.add_comm]

/-- Law 41 (`fxadd-assoc`, bidi): `(fx+ (fx+ x y) z) = (fx+ x (fx+ y z))` when `x, y, z` pure & `total-fix`. -/
theorem law_fxadd_assoc_sound (rx ry rz : EvalRes)
    (hx : isTotalFixRes rx) (hy : isTotalFixRes ry) (hz : isTotalFixRes rz) :
    evalFxAdd (evalFxAdd rx ry) rz = evalFxAdd rx (evalFxAdd ry rz) := by
  rcases hx with ⟨bx, rfl⟩
  rcases hy with ⟨byv, rfl⟩
  rcases hz with ⟨bz, rfl⟩
  simp [evalFxAdd, BitVec.add_assoc]

/-- Law 42 (`fxmul-comm`, bidi): `(fx* x y) = (fx* y x)` when `x, y` are pure & `total-fix` (`rxy-tfix`). -/
theorem law_fxmul_comm_sound (rx ry : EvalRes) (hx : isTotalFixRes rx) (hy : isTotalFixRes ry) :
    evalFxMul rx ry = evalFxMul ry rx := by
  rcases hx with ⟨bx, rfl⟩
  rcases hy with ⟨byv, rfl⟩
  simp [evalFxMul, BitVec.mul_comm]

/-- Law 43 (`fxmul-distrib`, bidi): `(fx* x (fx+ y z)) = (fx+ (fx* x y) (fx* x z))` when `x, y, z` pure & `total-fix`. -/
theorem law_fxmul_distrib_sound (rx ry rz : EvalRes)
    (hx : isTotalFixRes rx) (hy : isTotalFixRes ry) (hz : isTotalFixRes rz) :
    evalFxMul rx (evalFxAdd ry rz) = evalFxAdd (evalFxMul rx ry) (evalFxMul rx rz) := by
  rcases hx with ⟨bx, rfl⟩
  rcases hy with ⟨byv, rfl⟩
  rcases hz with ⟨bz, rfl⟩
  simp [evalFxAdd, evalFxMul, BitVec.mul_add]


/-! ============================================================================
    Section 7: Boolean & Dead-Branch Elimination Laws (44 - 50)
    ============================================================================ -/

/-- Law 44 (`if-true`): `(if t a b) -> a` unconditionally (even for trapping/impure `a`, `b`). -/
theorem law_if_true_sound (ra rb : EvalRes) :
    evalIf (.ok .tVal) ra rb = ra := by rfl

/-- Law 45 (`if-false`): `(if nil a b) -> b` unconditionally (even for trapping/impure `a`, `b`). -/
theorem law_if_false_sound (ra rb : EvalRes) :
    evalIf (.ok .nil) ra rb = rb := by rfl

/-- Law 46 (`if-same`): `(if c a a) -> a` when `c` is pure & `total`. -/
theorem law_if_same_sound (rc ra : EvalRes) (hc : isTotalRes rc) :
    evalIf rc ra ra = ra := by
  rcases hc with ⟨vc, rfl⟩
  cases vc <;> rfl

/-- Law 47 (`and-true`): `(and t x) -> x` unconditionally. -/
theorem law_and_true_sound (rx : EvalRes) :
    evalAnd (.ok .tVal) rx = rx := by rfl

/-- Law 48 (`and-false`): `(and nil x) -> nil` unconditionally (short-circuit never evaluates `x`). -/
theorem law_and_false_sound (rx : EvalRes) :
    evalAnd (.ok .nil) rx = .ok .nil := by rfl

/-- Law 49 (`or-false`): `(or nil x) -> x` unconditionally. -/
theorem law_or_false_sound (rx : EvalRes) :
    evalOr (.ok .nil) rx = rx := by rfl

/-- Law 50 (`or-true`): `(or t x) -> t` unconditionally (short-circuit never evaluates `x`). -/
theorem law_or_true_sound (rx : EvalRes) :
    evalOr (.ok .tVal) rx = .ok .tVal := by rfl


/-! ============================================================================
    Section 8: Pure List & Stream Fusion Laws (51 - 53 + Structural Lemmas)
    ============================================================================ -/

/-- A proper list is structurally equal to its double-reversed copy. The
    structural value model omits the fresh spine observed by native `eq`. -/
theorem reverse_reverse_structural (rxs : EvalRes) (hxs : isListRes rxs) :
    evalReverse (evalReverse rxs) = rxs := by
  cases rxs with
  | trap => rfl
  | mv _ _ _ => exact False.elim hxs
  | ok xs => simp only [evalReverse, EvalRes.primary?, valReverse_reverse_proper hxs]

/-- Appending nil preserves structural equality and allocates a fresh
    spine for a nonempty list. This lemma supports the structural model. -/
theorem append_nil_right_structural (rxs : EvalRes) (hxs : isListRes rxs) :
    evalAppend rxs (.ok .nil) = rxs := by
  cases rxs with
  | trap => rfl
  | mv _ _ _ => exact False.elim hxs
  | ok xs => simp only [evalAppend, EvalRes.primary?,
      valAppend]; exact congrArg EvalRes.ok (valReverse_reverse_proper hxs)

/-- Law 51 (`append-nil-l`): `(append nil xs) -> xs` when `xs` is `total` (single-value). -/
theorem law_append_nil_l_sound (rxs : EvalRes) (hxs : isTotalRes rxs) :
    evalAppend (.ok .nil) rxs = rxs := by
  rcases hxs with ⟨vxs, rfl⟩
  rfl

/-- Law 52 (`car-cons`): `(car (cons a b)) -> a` when `a` is `total` (single-value) and `b` is pure & `total`. -/
theorem law_car_cons_sound (ra rb : EvalRes) (ha : isTotalRes ra) (hb : isTotalRes rb) :
    evalCar (evalCons ra rb) = ra := by
  rcases ha with ⟨va, rfl⟩
  rcases hb with ⟨vb, rfl⟩
  rfl

/-- Law 53 (`cdr-cons`): `(cdr (cons a b)) -> b` when `a` is pure & `total` and `b` is `total` (single-value). -/
theorem law_cdr_cons_sound (ra rb : EvalRes) (ha : isTotalRes ra) (hb : isTotalRes rb) :
    evalCdr (evalCons ra rb) = rb := by
  rcases ha with ⟨va, rfl⟩
  rcases hb with ⟨vb, rfl⟩
  rfl


/-! ============================================================================
    Section 9: Explicit Counterexamples (Why Unguarded / Removed Rules Fail!)
    ============================================================================ -/

/-- Strict left-to-right effectful evaluation trace modeling observable I/O + traps. -/
abbrev EffectTrace := List Nat

structure TraceRes where
  trace : EffectTrace
  res   : EvalRes
  deriving DecidableEq, Repr

/-- Strict left-to-right evaluation of binary `fx+` with observable effect traces. -/
@[simp] def evalTraceFxAdd (a b : TraceRes) : TraceRes :=
  match a.res.primary? with
  | none => { trace := a.trace, res := .trap }
  | some va =>
    match b.res.primary? with
    | none => { trace := a.trace ++ b.trace, res := .trap }
    | some vb =>
      { trace := a.trace ++ b.trace, res := evalFxAdd (.ok va) (.ok vb) }

/-- Counterexample 1: `(not (not x)) -> x` is UNSOUND because `(not (not 42)) = t ≠ 42`. -/
theorem counterexample_not_not_unsound :
    evalNot (evalNot (.ok (ofFix 42))) ≠ .ok (ofFix 42) := by
  decide

/-- Counterexample 2: `(and x t) -> x` is UNSOUND because `(and 42 t) = t ≠ 42`. -/
theorem counterexample_and_x_t_unsound :
    evalAnd (.ok (ofFix 42)) (.ok .tVal) ≠ .ok (ofFix 42) := by
  decide

/-- Counterexample 3: `(reverse (reverse x)) -> x` is UNSOUND for non-lists (`42`) AND improper
    dotted pairs (`'(1 . 2)`): `(reverse (reverse 42)) = nil ≠ 42`. -/
theorem counterexample_rev_rev_nonlist_unsound :
    evalReverse (evalReverse (.ok (ofFix 42))) ≠ .ok (ofFix 42) ∧
    evalReverse (evalReverse (.ok (.pair (ofFix 1) (ofFix 2)))) ≠ .ok (.pair (ofFix 1) (ofFix 2)) := by
  decide

/-- Counterexample 4: `(append x nil) -> x` is UNSOUND for non-lists (`42`) AND improper
    dotted pairs (`'(1 . 2)`): `(append 42 nil) = nil ≠ 42`. -/
theorem counterexample_append_nil_r_nonlist_unsound :
    evalAppend (.ok (ofFix 42)) (.ok .nil) ≠ .ok (ofFix 42) ∧
    evalAppend (.ok (.pair (ofFix 1) (ofFix 2))) (.ok .nil) ≠ .ok (.pair (ofFix 1) (ofFix 2)) := by
  decide

/-- Counterexample 5: Unguarded `fxadd-assoc` (`(fx+ (fx+ x y) z) <-> (fx+ x (fx+ y z))`) is UNSOUND
    under Alien's strict left-to-right call-by-value semantics: when `x = "bad"` (non-fixnum), `y = 1`,
    and `z = (print 99)`, LHS traps BEFORE executing `(print 99)` (trace `[]`), whereas RHS executes
    `(print 99)` BEFORE trapping (trace `[99]`)! -/
theorem counterexample_fxadd_assoc_trap_order_unsound :
    let x : TraceRes := { trace := [],   res := .ok (.other 0) }
    let y : TraceRes := { trace := [],   res := .ok (ofFix 1) }
    let z : TraceRes := { trace := [99], res := .ok (ofFix 99) }
    evalTraceFxAdd (evalTraceFxAdd x y) z ≠ evalTraceFxAdd x (evalTraceFxAdd y z) := by
  decide

/-- Bonus Counterexample 6: Bignum in `(fx* bignum 0)` traps (`rt_fx_chk2`) instead of returning `0`,
    certifying why fixnum-annihilation rules require `total-fix` rather than `total-int`. -/
theorem counterexample_fxmul_zero_bignum_unsound :
    evalFxMul (.ok (.big FX_HALF)) (.ok (ofFix 0)) ≠ .ok (ofFix 0) := by
  decide

/-- Bonus Counterexample 7: Unguarded commutativity `(fx+ x y) <-> (fx+ y x)` is UNSOUND under
    strict left-to-right call-by-value when operands can trap with distinct observable traces/errors:
    when `x` traps before emitting trace `[99]` and `y` emits `[99]`, LHS has trace `[]` while RHS has `[99]`,
    certifying why `fxadd-comm`/`fxmul-comm` require `rxy-tfix` and `add-comm`/`mul-comm` require `rxy-tint`. -/
theorem counterexample_comm_trap_order_unsound :
    let x : TraceRes := { trace := [],   res := .trap }
    let y : TraceRes := { trace := [99], res := .ok (ofFix 1) }
    evalTraceFxAdd x y ≠ evalTraceFxAdd y x := by
  decide

/-- Counterexample 8 (R5-5): Unguarded `(append nil xs) -> xs` is UNSOUND on multi-value returns
    `(values 10 20)`: `append` truncates its argument to primary value `10`, whereas `xs` returns `(10, 20)`. -/
theorem counterexample_append_nil_l_mv_unsound :
    evalAppend (.ok .nil) (.mv (ofFix 10) (ofFix 20) []) ≠ .mv (ofFix 10) (ofFix 20) [] := by
  decide

/-- Counterexample 9 (R5-5): Unguarded `(car (cons a b)) -> a` is UNSOUND when `a` returns multiple values
    `(values 10 20)`: `cons` truncates `a` to primary value `10`, whereas `a` returns `(10, 20)`. -/
theorem counterexample_car_cons_mv_unsound :
    evalCar (evalCons (.mv (ofFix 10) (ofFix 20) []) (.ok (ofFix 1))) ≠ .mv (ofFix 10) (ofFix 20) [] := by
  decide

/-- Counterexample 10 (R5-5): Unguarded `(cdr (cons a b)) -> b` is UNSOUND when `b` returns multiple values
    `(values 10 20)`: `cons` truncates `b` to primary value `10`, whereas `b` returns `(10, 20)`. -/
theorem counterexample_cdr_cons_mv_unsound :
    evalCdr (evalCons (.ok (ofFix 1)) (.mv (ofFix 10) (ofFix 20) [])) ≠ .mv (ofFix 10) (ofFix 20) [] := by
  decide


/-! ============================================================================
    Section 9b: Proof-Carrying Certificate Helpers & Certified 53-Law Manifest
    ============================================================================ -/

/-- Exact comparison and type-predicate evaluators on `EvalRes` for proof-carrying certificates. -/
@[simp] def evalFxLt (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (if a.toInt < b.toInt then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxGt (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (if a.toInt > b.toInt then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxLe (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (if a.toInt ≤ b.toInt then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxGe (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (if a.toInt ≥ b.toInt then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalFxEq (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some va, some vb =>
    match va, vb with
    | .fix a, .fix b => .ok (if a = b then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalLt (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b =>
    match asInt? a, asInt? b with
    | some x, some y => .ok (if x < y then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalGt (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b =>
    match asInt? a, asInt? b with
    | some x, some y => .ok (if x > y then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalLe (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b =>
    match asInt? a, asInt? b with
    | some x, some y => .ok (if x ≤ y then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalGe (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b =>
    match asInt? a, asInt? b with
    | some x, some y => .ok (if x ≥ y then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalNumEq (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b =>
    match asInt? a, asInt? b with
    | some x, some y => .ok (if x = y then .tVal else .nil)
    | _, _ => .trap
  | _, _ => .trap

@[simp] def evalNull (r : EvalRes) : EvalRes :=
  match r.primary? with
  | some .nil => .ok .tVal
  | some _ => .ok .nil
  | none => .trap

@[simp] def evalPairp (r : EvalRes) : EvalRes :=
  match r.primary? with
  | some (.pair _ _) => .ok .tVal
  | some _ => .ok .nil
  | none => .trap

@[simp] def evalNumberp (r : EvalRes) : EvalRes :=
  match r.primary? with
  | some (.fix _) => .ok .tVal
  | some (.big _) => .ok .tVal
  | some _ => .ok .nil
  | none => .trap

@[simp] def evalEqual (ra rb : EvalRes) : EvalRes :=
  match ra.primary?, rb.primary? with
  | some a, some b => .ok (if a = b then .tVal else .nil)
  | _, _ => .trap

/-- Strict call-by-value `let` combinator for exact first-order congruence in proof certificates.
    Truncates a multi-value RHS to its primary value, matching compiled Alien `let`/`let*`. -/
def evalLet : EvalRes → (OptVal → EvalRes) → EvalRes
  | .trap, _ => .trap
  | .ok v, k => k v
  | .mv v _ _, k => k v

/-- Strictness of `evalLet`: a trapping RHS traps immediately without invoking the body `k`. -/
theorem evalLet_trap_strict : ∀ k, evalLet .trap k = .trap :=
  fun _ => rfl

/-- Guard predicates that exclude multi-value `.mv` results (hold only on `.ok` or `.trap`). -/
class SingleValPred (P : EvalRes → Prop) : Prop where
  no_mv : ∀ v v2 rest, ¬ P (.mv v v2 rest)

instance : SingleValPred isFixRes where no_mv _ _ _ h := h
instance : SingleValPred isIntRes where no_mv _ _ _ h := h
instance : SingleValPred isListRes where no_mv _ _ _ h := h
instance : SingleValPred isTotalFixRes where no_mv _ _ _ h := by rcases h with ⟨_, heq⟩; cases heq
instance : SingleValPred isTotalIntRes where no_mv _ _ _ h := by rcases h with ⟨_, heq, _⟩; cases heq
instance : SingleValPred isTotalRes where no_mv _ _ _ h := by rcases h with ⟨_, heq⟩; cases heq

/-- Congruence helpers for strict CBV `let` / `let*` bindings in proof-carrying optimizer certificates. -/
theorem evalLet_congr {a a' : EvalRes} {f f' : OptVal → EvalRes}
    (ha : a = a') (hf : ∀ v, f v = f' v) :
    evalLet a f = evalLet a' f' := by
  subst ha; cases a with
  | trap => rfl
  | ok v => exact hf v
  | mv v _ _ => exact hf v

theorem evalLet_congr_pred {P : EvalRes → Prop} [hP : SingleValPred P]
    {a a' : EvalRes} {f f' : OptVal → EvalRes}
    (ha : a = a') (hp : P a') (hf : ∀ v, P (.ok v) → f v = f' v) :
    evalLet a f = evalLet a' f' := by
  subst ha; cases a with
  | trap => rfl
  | ok v => exact hf v hp
  | mv v v2 rest => exact False.elim (hP.no_mv v v2 rest hp)

-- Strict CBV `.ok` promotion lemmas (inside `evalLet` body, any bound value is non-trapping)
theorem isTotalFixRes_of_ok_isFixRes {v : OptVal} (h : isFixRes (.ok v)) : isTotalFixRes (.ok v) := by
  cases v <;> simp [isFixRes, isFixVal] at h; exact .intro _ rfl

theorem isTotalIntRes_of_ok_isIntRes {v : OptVal} (h : isIntRes (.ok v)) : isTotalIntRes (.ok v) :=
  ⟨v, rfl, h⟩

-- Closure lemmas for `isTotalFixRes` and `isFixRes`
theorem isTotalFixRes_fix (v : BitVec 61) : isTotalFixRes (.ok (.fix v)) := ⟨v, rfl⟩
theorem isTotalFixRes_ofFix (n : Int) : isTotalFixRes (.ok (ofFix n)) := ⟨BitVec.ofInt 61 n, rfl⟩

theorem isTotalFixRes_evalFxAdd {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalFxAdd a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨va + vb, rfl⟩

theorem isTotalFixRes_evalFxSub {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalFxSub a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨va - vb, rfl⟩

theorem isTotalFixRes_evalFxMul {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalFxMul a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨va * vb, rfl⟩

theorem isTotalFixRes_evalFxAnd {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalFxAnd a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨va &&& vb, rfl⟩

theorem isTotalFixRes_evalFxOr {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalFxOr a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨va ||| vb, rfl⟩

theorem isTotalFixRes_evalFxXor {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalFxXor a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨va ^^^ vb, rfl⟩

theorem isTotalFixRes_evalFxShl {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalFxShl a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨fxShl61 va vb, rfl⟩

theorem isTotalFixRes_evalFxShr {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalFxShr a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨fxShr61 va vb, rfl⟩

theorem isTotalFixRes_evalIf {c a b : EvalRes}
    (hc : isTotalRes c) (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalFixRes (evalIf c a b) := by
  rcases hc with ⟨vc, rfl⟩; cases vc <;> simp [evalIf] <;> assumption

theorem isFixRes_of_isTotalFixRes {r : EvalRes} (h : isTotalFixRes r) : isFixRes r := by
  rcases h with ⟨v, rfl⟩; trivial

theorem isFixRes_evalFxAdd (a b : EvalRes) : isFixRes (evalFxAdd a b) := by
  simp only [evalFxAdd]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb => cases va <;> cases vb <;> trivial

theorem isFixRes_evalFxSub (a b : EvalRes) : isFixRes (evalFxSub a b) := by
  simp only [evalFxSub]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb => cases va <;> cases vb <;> trivial

theorem isFixRes_evalFxMul (a b : EvalRes) : isFixRes (evalFxMul a b) := by
  simp only [evalFxMul]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb => cases va <;> cases vb <;> trivial

theorem isFixRes_evalFxAnd (a b : EvalRes) : isFixRes (evalFxAnd a b) := by
  simp only [evalFxAnd]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb => cases va <;> cases vb <;> trivial

theorem isFixRes_evalFxOr (a b : EvalRes) : isFixRes (evalFxOr a b) := by
  simp only [evalFxOr]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb => cases va <;> cases vb <;> trivial

theorem isFixRes_evalFxXor (a b : EvalRes) : isFixRes (evalFxXor a b) := by
  simp only [evalFxXor]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb => cases va <;> cases vb <;> trivial

theorem isFixRes_evalFxShl (a b : EvalRes) : isFixRes (evalFxShl a b) := by
  simp only [evalFxShl]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb => cases va <;> cases vb <;> trivial

theorem isFixRes_evalFxShr (a b : EvalRes) : isFixRes (evalFxShr a b) := by
  simp only [evalFxShr]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb => cases va <;> cases vb <;> trivial

theorem isFixRes_evalIf (c : EvalRes) {a b : EvalRes} (ha : isFixRes a) (hb : isFixRes b) :
    isFixRes (evalIf c a b) := by
  cases c with
  | trap => trivial
  | ok vc => cases vc <;> simp [evalIf] <;> assumption
  | mv vc _ _ => cases vc <;> simp [evalIf] <;> assumption

-- Closure lemmas for `isTotalIntRes` and `isIntRes`
private theorem isIntVal_ofInt (n : Int) : isIntVal (ofInt n) := by unfold ofInt; split <;> simp_all [isIntVal]

theorem isTotalIntRes_ofInt (n : Int) : isTotalIntRes (.ok (ofInt n)) :=
  ⟨ofInt n, rfl, isIntVal_ofInt n⟩

theorem isTotalIntRes_ofFix (n : Int) : isTotalIntRes (.ok (ofFix n)) :=
  ⟨ofFix n, rfl, trivial⟩

theorem isTotalIntRes_fix (v : BitVec 61) : isTotalIntRes (.ok (.fix v)) :=
  ⟨.fix v, rfl, trivial⟩

theorem isTotalIntRes_of_isTotalFixRes {r : EvalRes} (h : isTotalFixRes r) : isTotalIntRes r := by
  rcases h with ⟨v, rfl⟩; exact ⟨.fix v, rfl, trivial⟩

theorem isTotalIntRes_evalAdd {a b : EvalRes} (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalIntRes (evalAdd a b) := by
  rcases ha with ⟨va, rfl, hva⟩; rcases hb with ⟨vb, rfl, hvb⟩
  rcases ofInt_asInt_id hva with ⟨na, hasa, _⟩; rcases ofInt_asInt_id hvb with ⟨nb, hasb, _⟩
  simp only [evalAdd, EvalRes.primary?, hasa, hasb]; exact isTotalIntRes_ofInt (na + nb)

theorem isTotalIntRes_evalSub {a b : EvalRes} (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalIntRes (evalSub a b) := by
  rcases ha with ⟨va, rfl, hva⟩; rcases hb with ⟨vb, rfl, hvb⟩
  rcases ofInt_asInt_id hva with ⟨na, hasa, _⟩; rcases ofInt_asInt_id hvb with ⟨nb, hasb, _⟩
  simp only [evalSub, EvalRes.primary?, hasa, hasb]; exact isTotalIntRes_ofInt (na - nb)

theorem isTotalIntRes_evalMul {a b : EvalRes} (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalIntRes (evalMul a b) := by
  rcases ha with ⟨va, rfl, hva⟩; rcases hb with ⟨vb, rfl, hvb⟩
  rcases ofInt_asInt_id hva with ⟨na, hasa, _⟩; rcases ofInt_asInt_id hvb with ⟨nb, hasb, _⟩
  simp only [evalMul, EvalRes.primary?, hasa, hasb]; exact isTotalIntRes_ofInt (na * nb)

theorem isTotalIntRes_evalIf {c a b : EvalRes}
    (hc : isTotalRes c) (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalIntRes (evalIf c a b) := by
  rcases hc with ⟨vc, rfl⟩
  cases vc <;> simp only [evalIf, isTruthyBool, reduceIte, Bool.false_eq_true] <;> assumption

theorem isIntRes_of_isTotalIntRes {r : EvalRes} (h : isTotalIntRes r) : isIntRes r := by
  rcases h with ⟨v, rfl, hv⟩; exact hv

theorem isIntRes_evalAdd (a b : EvalRes) : isIntRes (evalAdd a b) := by
  simp only [evalAdd]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb =>
      dsimp only; cases asInt? va with
      | none => trivial
      | some x =>
        cases asInt? vb with
        | none => trivial
        | some y => exact isIntVal_ofInt (x + y)

theorem isIntRes_evalSub (a b : EvalRes) : isIntRes (evalSub a b) := by
  simp only [evalSub]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb =>
      dsimp only; cases asInt? va with
      | none => trivial
      | some x =>
        cases asInt? vb with
        | none => trivial
        | some y => exact isIntVal_ofInt (x - y)

theorem isIntRes_evalMul (a b : EvalRes) : isIntRes (evalMul a b) := by
  simp only [evalMul]; cases a.primary? with
  | none => trivial
  | some va =>
    cases b.primary? with
    | none => trivial
    | some vb =>
      dsimp only; cases asInt? va with
      | none => trivial
      | some x =>
        cases asInt? vb with
        | none => trivial
        | some y => exact isIntVal_ofInt (x * y)

theorem isIntRes_evalIf (c : EvalRes) {a b : EvalRes} (ha : isIntRes a) (hb : isIntRes b) :
    isIntRes (evalIf c a b) := by
  cases c with
  | trap => trivial
  | ok vc => cases vc <;> simp only [evalIf, isTruthyBool, reduceIte, Bool.false_eq_true] <;> assumption
  | mv vc _ _ => cases vc <;> simp only [evalIf, isTruthyBool, reduceIte, Bool.false_eq_true] <;> assumption

-- Closure lemmas for `isListRes`
private theorem valRevAppend_proper (xs acc : OptVal) (hacc : isProperList acc) :
    isProperList (valRevAppend xs acc) := by
  induction xs generalizing acc with
  | pair a d _ ihd => simpa [valRevAppend] using ihd (.pair a acc) (isProperList.cons a acc hacc)
  | nil | fix _ | big _ | tVal | other _ => exact hacc

theorem isListRes_nil : isListRes (.ok .nil) := isProperList.nil

theorem isListRes_evalCons (a : EvalRes) {d : EvalRes} (hd : isListRes d) :
    isListRes (evalCons a d) := by
  cases d with
  | trap => cases a <;> trivial
  | mv _ _ _ => exact False.elim hd
  | ok vd =>
    cases a with
    | trap => trivial
    | ok va => exact isProperList.cons va vd hd
    | mv va _ _ => exact isProperList.cons va vd hd

theorem isListRes_evalReverse (xs : EvalRes) : isListRes (evalReverse xs) := by
  cases xs with
  | trap => trivial
  | ok v => exact valRevAppend_proper v .nil isProperList.nil
  | mv v _ _ => exact valRevAppend_proper v .nil isProperList.nil

theorem isListRes_evalAppend (a : EvalRes) {b : EvalRes} (hb : isListRes b) :
    isListRes (evalAppend a b) := by
  cases b with
  | trap => cases a <;> trivial
  | mv _ _ _ => exact False.elim hb
  | ok vb =>
    cases a with
    | trap => trivial
    | ok va => exact valRevAppend_proper (valReverse va) vb hb
    | mv va _ _ => exact valRevAppend_proper (valReverse va) vb hb

theorem isListRes_evalIf (c : EvalRes) {a b : EvalRes} (ha : isListRes a) (hb : isListRes b) :
    isListRes (evalIf c a b) := by
  cases c with
  | trap => trivial
  | ok vc => cases vc <;> simp [evalIf] <;> assumption
  | mv vc _ _ => cases vc <;> simp [evalIf] <;> assumption

@[simp] def isTotalListRes (r : EvalRes) : Prop :=
  ∃ v, r = .ok v ∧ isProperList v

instance : SingleValPred isTotalListRes where no_mv _ _ _ h := by rcases h with ⟨_, heq, _⟩; cases heq

theorem isTotalListRes_of_ok_isListRes {v : OptVal} (h : isListRes (.ok v)) : isTotalListRes (.ok v) :=
  ⟨v, rfl, h⟩

theorem isTotalListRes_nil : isTotalListRes (.ok .nil) := ⟨.nil, rfl, isProperList.nil⟩

theorem isTotalListRes_evalCons {a d : EvalRes} (ha : isTotalRes a) (hd : isTotalListRes d) :
    isTotalListRes (evalCons a d) := by
  rcases ha with ⟨va, rfl⟩; rcases hd with ⟨vd, rfl, hvd⟩
  exact .intro (.pair va vd) (.intro rfl (isProperList.cons va vd hvd))

theorem isTotalListRes_evalReverse {xs : EvalRes} (hxs : isTotalRes xs) :
    isTotalListRes (evalReverse xs) := by
  rcases hxs with ⟨v, rfl⟩
  exact .intro (valReverse v) (.intro rfl (valRevAppend_proper v .nil isProperList.nil))

theorem isTotalListRes_evalAppend {a b : EvalRes} (ha : isTotalRes a) (hb : isTotalListRes b) :
    isTotalListRes (evalAppend a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl, hvb⟩
  exact .intro (valAppend va vb) (.intro rfl (valRevAppend_proper (valReverse va) vb hvb))

theorem isTotalListRes_evalIf {c a b : EvalRes}
    (hc : isTotalRes c) (ha : isTotalListRes a) (hb : isTotalListRes b) :
    isTotalListRes (evalIf c a b) := by
  rcases hc with ⟨vc, rfl⟩; cases vc <;> simp [evalIf] <;> assumption

theorem isListRes_of_isTotalListRes {r : EvalRes} (h : isTotalListRes r) : isListRes r := by
  rcases h with ⟨v, rfl, hv⟩; exact hv

theorem isTotalRes_of_isTotalListRes {r : EvalRes} (h : isTotalListRes r) : isTotalRes r := by
  rcases h with ⟨v, rfl, _⟩; exact ⟨v, rfl⟩

-- Closure lemmas for `isTotalRes`
theorem isTotalRes_ok (v : OptVal) : isTotalRes (.ok v) := ⟨v, rfl⟩

theorem isTotalRes_of_isTotalIntRes {r : EvalRes} (h : isTotalIntRes r) : isTotalRes r := by
  rcases h with ⟨v, rfl, _⟩; exact ⟨v, rfl⟩

theorem isTotalRes_of_isTotalFixRes {r : EvalRes} (h : isTotalFixRes r) : isTotalRes r := by
  rcases h with ⟨v, rfl⟩; exact ⟨.fix v, rfl⟩

theorem isTotalRes_evalCons {a b : EvalRes} (ha : isTotalRes a) (hb : isTotalRes b) :
    isTotalRes (evalCons a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨.pair va vb, rfl⟩

theorem isTotalRes_evalReverse {a : EvalRes} (ha : isTotalRes a) :
    isTotalRes (evalReverse a) := by
  rcases ha with ⟨va, rfl⟩; exact ⟨valReverse va, rfl⟩

theorem isTotalRes_evalAppend {a b : EvalRes} (ha : isTotalRes a) (hb : isTotalRes b) :
    isTotalRes (evalAppend a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨valAppend va vb, rfl⟩

theorem isTotalRes_evalNot {a : EvalRes} (ha : isTotalRes a) :
    isTotalRes (evalNot a) := by
  rcases ha with ⟨va, rfl⟩; exact ⟨if isTruthyBool va then .nil else .tVal, rfl⟩

theorem isTotalRes_evalAnd {a b : EvalRes} (ha : isTotalRes a) (hb : isTotalRes b) :
    isTotalRes (evalAnd a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩
  cases va <;> simp [evalAnd] <;> exact .intro _ rfl

theorem isTotalRes_evalOr {a b : EvalRes} (ha : isTotalRes a) (hb : isTotalRes b) :
    isTotalRes (evalOr a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩
  cases va <;> simp [evalOr] <;> exact .intro _ rfl

theorem isTotalRes_evalIf {c a b : EvalRes}
    (hc : isTotalRes c) (ha : isTotalRes a) (hb : isTotalRes b) :
    isTotalRes (evalIf c a b) := by
  rcases hc with ⟨vc, rfl⟩; cases vc <;> simp [evalIf] <;> assumption

theorem isTotalRes_evalNull {a : EvalRes} (ha : isTotalRes a) : isTotalRes (evalNull a) := by
  rcases ha with ⟨va, rfl⟩; cases va <;> exact ⟨_, rfl⟩

theorem isTotalRes_evalPairp {a : EvalRes} (ha : isTotalRes a) : isTotalRes (evalPairp a) := by
  rcases ha with ⟨va, rfl⟩; cases va <;> exact ⟨_, rfl⟩

theorem isTotalRes_evalNumberp {a : EvalRes} (ha : isTotalRes a) : isTotalRes (evalNumberp a) := by
  rcases ha with ⟨va, rfl⟩; cases va <;> exact ⟨_, rfl⟩

theorem isTotalRes_evalEqual {a b : EvalRes} (ha : isTotalRes a) (hb : isTotalRes b) :
    isTotalRes (evalEqual a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨_, rfl⟩

theorem isTotalRes_evalFxLt {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalRes (evalFxLt a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨_, rfl⟩

theorem isTotalRes_evalFxGt {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalRes (evalFxGt a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨_, rfl⟩

theorem isTotalRes_evalFxLe {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalRes (evalFxLe a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨_, rfl⟩

theorem isTotalRes_evalFxGe {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalRes (evalFxGe a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨_, rfl⟩

theorem isTotalRes_evalFxEq {a b : EvalRes} (ha : isTotalFixRes a) (hb : isTotalFixRes b) :
    isTotalRes (evalFxEq a b) := by
  rcases ha with ⟨va, rfl⟩; rcases hb with ⟨vb, rfl⟩; exact ⟨_, rfl⟩

theorem isTotalRes_evalLt {a b : EvalRes} (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalRes (evalLt a b) := by
  rcases ha with ⟨va, rfl, hva⟩; rcases hb with ⟨vb, rfl, hvb⟩
  rcases ofInt_asInt_id hva with ⟨na, hasa, _⟩; rcases ofInt_asInt_id hvb with ⟨nb, hasb, _⟩
  simp only [evalLt, EvalRes.primary?, hasa, hasb]; exact .intro _ rfl

theorem isTotalRes_evalGt {a b : EvalRes} (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalRes (evalGt a b) := by
  rcases ha with ⟨va, rfl, hva⟩; rcases hb with ⟨vb, rfl, hvb⟩
  rcases ofInt_asInt_id hva with ⟨na, hasa, _⟩; rcases ofInt_asInt_id hvb with ⟨nb, hasb, _⟩
  simp only [evalGt, EvalRes.primary?, hasa, hasb]; exact .intro _ rfl

theorem isTotalRes_evalLe {a b : EvalRes} (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalRes (evalLe a b) := by
  rcases ha with ⟨va, rfl, hva⟩; rcases hb with ⟨vb, rfl, hvb⟩
  rcases ofInt_asInt_id hva with ⟨na, hasa, _⟩; rcases ofInt_asInt_id hvb with ⟨nb, hasb, _⟩
  simp only [evalLe, EvalRes.primary?, hasa, hasb]; exact .intro _ rfl

theorem isTotalRes_evalGe {a b : EvalRes} (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalRes (evalGe a b) := by
  rcases ha with ⟨va, rfl, hva⟩; rcases hb with ⟨vb, rfl, hvb⟩
  rcases ofInt_asInt_id hva with ⟨na, hasa, _⟩; rcases ofInt_asInt_id hvb with ⟨nb, hasb, _⟩
  simp only [evalGe, EvalRes.primary?, hasa, hasb]; exact .intro _ rfl

theorem isTotalRes_evalNumEq {a b : EvalRes} (ha : isTotalIntRes a) (hb : isTotalIntRes b) :
    isTotalRes (evalNumEq a b) := by
  rcases ha with ⟨va, rfl, hva⟩; rcases hb with ⟨vb, rfl, hvb⟩
  rcases ofInt_asInt_id hva with ⟨na, hasa, _⟩; rcases ofInt_asInt_id hvb with ⟨nb, hasb, _⟩
  simp only [evalNumEq, EvalRes.primary?, hasa, hasb]; exact .intro _ rfl

/-- Complete manifest of all 53 built-in e-graph rewrite law names in `tools/xa_opt.aln`
    (`xao-builtin-laws`), each paired 1-to-1 with a kernel-checked `law_<name>_sound` theorem. -/
def certifiedBuiltinLaws : List String :=
  [ "add-zero-r", "add-zero-l", "sub-zero-r", "sub-self",
    "mul-one-r", "mul-one-l", "mul-zero-r", "mul-zero-l",
    "add-sub-cancel", "sub-add-cancel",
    "fxadd-zero-r", "fxadd-zero-l", "fxsub-zero-r", "fxsub-self",
    "fxadd-sub-cancel", "fxsub-add-cancel",
    "fxmul-one-r", "fxmul-one-l", "fxmul-zero-r", "fxmul-zero-l",
    "fxmul-2-r", "fxmul-4-r", "fxmul-8-r",
    "fxmul-2-l", "fxmul-4-l", "fxmul-8-l",
    "fxand-zero-r", "fxand-zero-l",
    "fxor-zero-r", "fxor-zero-l",
    "fxxor-zero-r", "fxxor-zero-l", "fxxor-self",
    "fxshl-zero", "fxshr-zero",
    "add-comm", "add-assoc", "mul-comm", "mul-distrib",
    "fxadd-comm", "fxadd-assoc", "fxmul-comm", "fxmul-distrib",
    "if-true", "if-false", "if-same",
    "and-true", "and-false", "or-false", "or-true",
    "append-nil-l", "car-cons", "cdr-cons" ]

@[simp] def isCertifiedLaw (name : String) : Bool :=
  name ∈ certifiedBuiltinLaws

@[simp] def isCertifiedRuleOrFold (name : String) : Bool :=
  name == "const-fold" || isCertifiedLaw name

@[simp] def allLawsCertified (used : List String) : Bool :=
  used.all isCertifiedLaw

@[simp] def allStepsCertified (used : List String) : Bool :=
  used.all isCertifiedRuleOrFold

theorem certifiedBuiltinLaws_length : certifiedBuiltinLaws.length = 53 := by decide

theorem allLawsCertified_iff (used : List String) :
    allLawsCertified used = true ↔ ∀ s ∈ used, s ∈ certifiedBuiltinLaws := by
  simp [allLawsCertified, isCertifiedLaw, List.all_eq_true]

theorem allStepsCertified_iff (used : List String) :
    allStepsCertified used = true ↔ ∀ s ∈ used, s = "const-fold" ∨ s ∈ certifiedBuiltinLaws := by
  simp [allStepsCertified, isCertifiedRuleOrFold, isCertifiedLaw, List.all_eq_true]

/-- Deterministic backtracking guard-discharge tactic for proof-carrying `alien-opt` certificates. -/
macro "opt_guard" : tactic =>
  `(tactic| solve_by_elim (maxDepth := 64) [
      isTotalFixRes_fix, isTotalFixRes_ofFix, isTotalFixRes_of_ok_isFixRes,
      isTotalFixRes_evalFxAdd, isTotalFixRes_evalFxSub, isTotalFixRes_evalFxMul,
      isTotalFixRes_evalFxAnd, isTotalFixRes_evalFxOr, isTotalFixRes_evalFxXor,
      isTotalFixRes_evalFxShl, isTotalFixRes_evalFxShr, isTotalFixRes_evalIf,
      isFixRes_of_isTotalFixRes,
      isFixRes_evalFxAdd, isFixRes_evalFxSub, isFixRes_evalFxMul,
      isFixRes_evalFxAnd, isFixRes_evalFxOr, isFixRes_evalFxXor,
      isFixRes_evalFxShl, isFixRes_evalFxShr, isFixRes_evalIf,
      isTotalIntRes_ofInt, isTotalIntRes_ofFix, isTotalIntRes_fix,
      isTotalIntRes_of_isTotalFixRes, isTotalIntRes_of_ok_isIntRes,
      isTotalIntRes_evalAdd, isTotalIntRes_evalSub, isTotalIntRes_evalMul,
      isTotalIntRes_evalIf,
      isIntRes_of_isTotalIntRes, isIntRes_of_isFixRes,
      isIntRes_evalAdd, isIntRes_evalSub, isIntRes_evalMul, isIntRes_evalIf,
      isListRes_nil, isListRes_evalCons, isListRes_evalReverse,
      isListRes_evalAppend, isListRes_evalIf, isListRes_of_isTotalListRes,
      isTotalListRes_nil, isTotalListRes_evalCons, isTotalListRes_evalReverse,
      isTotalListRes_evalAppend, isTotalListRes_evalIf, isTotalListRes_of_ok_isListRes,
      isTotalRes_ok, isTotalRes_of_isTotalIntRes, isTotalRes_of_isTotalFixRes,
      isTotalRes_of_isTotalListRes,
      isTotalRes_evalCons, isTotalRes_evalReverse, isTotalRes_evalAppend,
      isTotalRes_evalNot, isTotalRes_evalAnd, isTotalRes_evalOr, isTotalRes_evalIf,
      isTotalRes_evalNull, isTotalRes_evalPairp, isTotalRes_evalNumberp, isTotalRes_evalEqual,
      isTotalRes_evalFxLt, isTotalRes_evalFxGt, isTotalRes_evalFxLe,
      isTotalRes_evalFxGe, isTotalRes_evalFxEq,
      isTotalRes_evalLt, isTotalRes_evalGt, isTotalRes_evalLe,
      isTotalRes_evalGe, isTotalRes_evalNumEq])


/-! ============================================================================
    Section 10: Axiom Footprint Certification (ALL 53 Laws + All Counterexamples)
    ============================================================================ -/

-- Machine-word low-tag bijection & faithfulness axioms
#print axioms bv61_toInt_fits
#print axioms fxWrap61_of_fits
#print axioms encodeFixBV_isFixnumWord
#print axioms decodeFixBV_encodeFixBV
#print axioms encodeFixBV_decodeFixBV
#print axioms bv61_ofInt_toInt_eq_fxWrap61
#print axioms rawFxAdd_faithful
#print axioms rawFxSub_faithful
#print axioms rawFxMul_faithful
#print axioms rawFxAnd_faithful
#print axioms rawFxOr_faithful
#print axioms rawFxXor_faithful
#print axioms rawFxShl_faithful
#print axioms rawFxShr_faithful

-- All 53 built-in rewrite law soundness theorems + 2 structural list lemmas
#print axioms law_add_zero_r_sound
#print axioms law_add_zero_l_sound
#print axioms law_sub_zero_r_sound
#print axioms law_sub_self_sound
#print axioms law_mul_one_r_sound
#print axioms law_mul_one_l_sound
#print axioms law_mul_zero_r_sound
#print axioms law_mul_zero_l_sound
#print axioms law_add_sub_cancel_sound
#print axioms law_sub_add_cancel_sound
#print axioms law_fxadd_zero_r_sound
#print axioms law_fxadd_zero_l_sound
#print axioms law_fxsub_zero_r_sound
#print axioms law_fxsub_self_sound
#print axioms law_fxadd_sub_cancel_sound
#print axioms law_fxsub_add_cancel_sound
#print axioms law_fxmul_one_r_sound
#print axioms law_fxmul_one_l_sound
#print axioms law_fxmul_zero_r_sound
#print axioms law_fxmul_zero_l_sound
#print axioms law_fxmul_2_r_sound
#print axioms law_fxmul_4_r_sound
#print axioms law_fxmul_8_r_sound
#print axioms law_fxmul_2_l_sound
#print axioms law_fxmul_4_l_sound
#print axioms law_fxmul_8_l_sound
#print axioms law_fxand_zero_r_sound
#print axioms law_fxand_zero_l_sound
#print axioms law_fxor_zero_r_sound
#print axioms law_fxor_zero_l_sound
#print axioms law_fxxor_zero_r_sound
#print axioms law_fxxor_zero_l_sound
#print axioms law_fxxor_self_sound
#print axioms law_fxshl_zero_sound
#print axioms law_fxshr_zero_sound
#print axioms law_add_comm_sound
#print axioms law_add_assoc_sound
#print axioms law_mul_comm_sound
#print axioms law_mul_distrib_sound
#print axioms law_fxadd_comm_sound
#print axioms law_fxadd_assoc_sound
#print axioms law_fxmul_comm_sound
#print axioms law_fxmul_distrib_sound
#print axioms law_if_true_sound
#print axioms law_if_false_sound
#print axioms law_if_same_sound
#print axioms law_and_true_sound
#print axioms law_and_false_sound
#print axioms law_or_false_sound
#print axioms law_or_true_sound
#print axioms reverse_reverse_structural
#print axioms append_nil_right_structural
#print axioms law_append_nil_l_sound
#print axioms law_car_cons_sound
#print axioms law_cdr_cons_sound

-- All counterexample theorems
#print axioms counterexample_not_not_unsound
#print axioms counterexample_and_x_t_unsound
#print axioms counterexample_rev_rev_nonlist_unsound
#print axioms counterexample_append_nil_r_nonlist_unsound
#print axioms counterexample_fxadd_assoc_trap_order_unsound
#print axioms counterexample_fxmul_zero_bignum_unsound
#print axioms counterexample_comm_trap_order_unsound
#print axioms counterexample_append_nil_l_mv_unsound
#print axioms counterexample_car_cons_mv_unsound
#print axioms counterexample_cdr_cons_mv_unsound

-- Proof-carrying certificate congruence, guard-closure & manifest theorems
#print axioms evalLet_trap_strict
#print axioms evalLet_congr
#print axioms evalLet_congr_pred
#print axioms isTotalFixRes_of_ok_isFixRes
#print axioms isTotalIntRes_of_ok_isIntRes
#print axioms isTotalListRes_of_ok_isListRes
#print axioms isTotalFixRes_fix
#print axioms isTotalFixRes_ofFix
#print axioms isTotalFixRes_evalFxAdd
#print axioms isTotalFixRes_evalFxSub
#print axioms isTotalFixRes_evalFxMul
#print axioms isTotalFixRes_evalFxAnd
#print axioms isTotalFixRes_evalFxOr
#print axioms isTotalFixRes_evalFxXor
#print axioms isTotalFixRes_evalFxShl
#print axioms isTotalFixRes_evalFxShr
#print axioms isTotalFixRes_evalIf
#print axioms isFixRes_of_isTotalFixRes
#print axioms isFixRes_evalFxAdd
#print axioms isFixRes_evalFxSub
#print axioms isFixRes_evalFxMul
#print axioms isFixRes_evalFxAnd
#print axioms isFixRes_evalFxOr
#print axioms isFixRes_evalFxXor
#print axioms isFixRes_evalFxShl
#print axioms isFixRes_evalFxShr
#print axioms isFixRes_evalIf
#print axioms isTotalIntRes_ofInt
#print axioms isTotalIntRes_ofFix
#print axioms isTotalIntRes_fix
#print axioms isTotalIntRes_of_isTotalFixRes
#print axioms isTotalIntRes_evalAdd
#print axioms isTotalIntRes_evalSub
#print axioms isTotalIntRes_evalMul
#print axioms isTotalIntRes_evalIf
#print axioms isIntRes_of_isTotalIntRes
#print axioms isIntRes_of_isFixRes
#print axioms isIntRes_evalAdd
#print axioms isIntRes_evalSub
#print axioms isIntRes_evalMul
#print axioms isIntRes_evalIf
#print axioms isListRes_nil
#print axioms isListRes_evalCons
#print axioms isListRes_evalReverse
#print axioms isListRes_evalAppend
#print axioms isListRes_evalIf
#print axioms isTotalListRes_nil
#print axioms isTotalListRes_evalCons
#print axioms isTotalListRes_evalReverse
#print axioms isTotalListRes_evalAppend
#print axioms isTotalListRes_evalIf
#print axioms isListRes_of_isTotalListRes
#print axioms isTotalRes_of_isTotalListRes
#print axioms isTotalRes_ok
#print axioms isTotalRes_of_isTotalIntRes
#print axioms isTotalRes_of_isTotalFixRes
#print axioms isTotalRes_evalCons
#print axioms isTotalRes_evalReverse
#print axioms isTotalRes_evalAppend
#print axioms isTotalRes_evalNot
#print axioms isTotalRes_evalAnd
#print axioms isTotalRes_evalOr
#print axioms isTotalRes_evalIf
#print axioms isTotalRes_evalNull
#print axioms isTotalRes_evalPairp
#print axioms isTotalRes_evalNumberp
#print axioms isTotalRes_evalEqual
#print axioms isTotalRes_evalFxLt
#print axioms isTotalRes_evalFxGt
#print axioms isTotalRes_evalFxLe
#print axioms isTotalRes_evalFxGe
#print axioms isTotalRes_evalFxEq
#print axioms isTotalRes_evalLt
#print axioms isTotalRes_evalGt
#print axioms isTotalRes_evalLe
#print axioms isTotalRes_evalGe
#print axioms isTotalRes_evalNumEq
#print axioms certifiedBuiltinLaws_length
#print axioms allLawsCertified_iff
#print axioms allStepsCertified_iff

end AlienOptRules
