-- Alien Core Security Invariants -- Kernel-Checked Lean 4.36.0 Formal Proofs
-- Self-contained using Lean 4 Init only: zero Mathlib, zero custom axioms, zero sorry / sorryAx.
--
-- Proves fourteen foundational security invariants of the Alien runtime & compiler:
--   1. Tagged-word fixnum safety (guard preservation & unguarded tag-forgery counterexample)
--   2. Box header subtag disjointness & safe `vec-ref` dispatch (no raw-payload pointer confusion)
--   3. Capability lattice monotonicity & `--caps none` non-interference
--   4. `-O2` FBIP recursive spine-freshness preservation (& shallow-rule aliasing counterexample)
--   5. E-graph algebraic rewrite soundness (& `(not (not x))` / `(and x t)` counterexamples)
--   6. Flat-vector FBIP linear-ownership, separate consLin/vecLin tables, axpy aliasing & nursery-guard soundness
--   7. HAMT FBIP linear-ownership & nursery-guard soundness (& exported-alias counterexample)
--   8. AVX2+FMA3 vs SSE2/Scalar lane-partition, CPUID/OSXSAVE/XGETBV gating & runtime `--caps`/`gs:[504]` stack guard
--   9. Untrusted-code JIT safety (Tier 1 evac/arity/MV-root scrubbing & Tier 2 35-insn `seccomp-bpf` W^X/anon lockdown)
--  10. FBIP in-place list reversal (`rt_fbip_reverse`) & 8-byte SWAR ASCII lowercase invariance (`rt_hash_lower`)
--  11. `symcase` 3-byte perfect-hash verify soundness & flow-sensitive BCE range soundness
--  12. `with-arena` scoped pure arena bump reset, evacuation, dirty-flag/FBIP write barrier & TLS slot disjointness
--  13. Explicit uniqueness `!` affine ownership & transitive per-function `!caps` / `!pure` enforcement
--  14. 8-wide (`f32`/`i32`) & 32-wide (`u8`) AVX2 partition equivalence, wrapping `i32-vec-add`, `u8-vec-find`, & path-safe module names

namespace AlienSecurityInvariants

/-! ============================================================================
    Invariant 1: Tagged-Word Fixnum Safety (3-Bit Low-Tag Representation)
    ============================================================================ -/

/-- Low 3-bit value tag (`0` = 61-bit signed fixnum, `1..6` = heap pointers, `7` = nil). -/
@[simp] def tagOf (w : UInt64) : UInt64 := w &&& 7

/-- A machine word is a valid tagged fixnum iff its bottom 3 bits are zero. -/
@[simp] def isFixnum (w : UInt64) : Prop := tagOf w = 0

/-- Non-fixnum tags (`1` = pair, `2` = str, `3` = sym, `4` = clo, `5` = box, `6` = big, `7` = nil). -/
@[simp] def isPointerOrNilTag (t : UInt64) : Prop := 1 ≤ t ∧ t ≤ 7

/-- Alien's 61-bit signed wrap (`[-2^60, 2^60 - 1]`). -/
abbrev FX_MOD  : Int := 2305843009213693952  -- 2^61
abbrev FX_HALF : Int := 1152921504606846976  -- 2^60
@[simp] def fxWrap61 (n : Int) : Int :=
  let m := Int.emod n FX_MOD
  if m ≥ FX_HALF then m - FX_MOD else m

/-- Encode a signed integer as a 64-bit low-tagged fixnum (`(n mod 2^61) <<< 3`). -/
@[simp] def encodeFix (n : Int) : UInt64 :=
  (UInt64.ofNat (Int.emod n FX_MOD).toNat) <<< 3

/-- Decode a 64-bit low-tagged fixnum word into its signed 61-bit integer value. -/
@[simp] def decodeFix (w : UInt64) : Int :=
  let u : Nat := (w >>> 3).toNat
  if (Int.ofNat u) ≥ FX_HALF then Int.ofNat u - FX_MOD else Int.ofNat u

/-- 64-bit arithmetic right shift modeling x86-64 `sar r64, cl` (shift count masked `& 63`). -/
@[simp] def sar64 (w : UInt64) (s : UInt64) : UInt64 :=
  UInt64.ofBitVec (BitVec.sshiftRight w.toBitVec (s.toNat % 64))

/-- Exact unguarded x86-64 machine operations from `src/xa_air_rt_w1_num.aln`. -/
@[simp] def rawFxAdd (a b : UInt64) : UInt64 := a + b
@[simp] def rawFxSub (a b : UInt64) : UInt64 := a - b
@[simp] def rawFxMul (a b : UInt64) : UInt64 := (sar64 a 3) * b
@[simp] def rawFxAnd (a b : UInt64) : UInt64 := a &&& b
@[simp] def rawFxOr  (a b : UInt64) : UInt64 := a ||| b
@[simp] def rawFxXor (a b : UInt64) : UInt64 := a ^^^ b
@[simp] def rawFxShl (a b : UInt64) : UInt64 := a <<< ((sar64 b 3) &&& 63)
@[simp] def rawFxShr (a b : UInt64) : UInt64 := (sar64 (sar64 a 3) ((sar64 b 3) &&& 63)) <<< 3

/-- Runtime tag guard `rt_fx_chk2`: `((a ||| b) &&& 7) == 0`. -/
@[simp] def fxGuard2 (a b : UInt64) (op : UInt64 → UInt64 → UInt64) : Option UInt64 :=
  if ((a ||| b) &&& 7) == 0 then some (op a b) else none

inductive FxOp where
  | add | sub | mul | band | bor | bxor | shl | shr
  deriving DecidableEq, Repr
@[simp] def evalRawFxOp : FxOp → UInt64 → UInt64 → UInt64
  | .add  => rawFxAdd
  | .sub  => rawFxSub
  | .mul  => rawFxMul
  | .band => rawFxAnd
  | .bor  => rawFxOr
  | .bxor => rawFxXor
  | .shl  => rawFxShl
  | .shr  => rawFxShr
@[simp] def guardedFxOp (op : FxOp) (a b : UInt64) : Option UInt64 :=
  fxGuard2 a b (evalRawFxOp op)
private theorem uint64_and7_toNat (w : UInt64) : (w &&& 7).toNat = w.toNat % 8 := by
  change (w.toBitVec &&& (7 : UInt64).toBitVec).toNat = w.toBitVec.toNat % 8; rw [BitVec.toNat_and]
  (have h7 : ((7 : UInt64).toBitVec).toNat = 2 ^ 3 - 1 := by decide +kernel); rw [h7, Nat.and_two_pow_sub_one_eq_mod]
theorem isFixnum_iff_mod8 (w : UInt64) : isFixnum w ↔ w.toNat % 8 = 0 := by
  constructor
  . intro h; have hn : (w &&& 7).toNat = (0 : UInt64).toNat := congrArg UInt64.toNat h; rw [uint64_and7_toNat] at hn
    exact hn
  . intro h; apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; change (w &&& 7).toNat = 0
    rw [uint64_and7_toNat]; exact h
private theorem isFixnum_iff_low3_false (w : UInt64) :
    isFixnum w ↔ ∀ i : Nat, i < 3 → w.toBitVec.getLsbD i = false := by
  constructor
  . intro h i hi; have hbv : w.toBitVec &&& (7 : UInt64).toBitVec = 0#64 := congrArg UInt64.toBitVec h
    (have hbit := congrArg (fun x => x.getLsbD i) hbv); simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
    have h7i : ((7 : UInt64).toBitVec).getLsbD i = true := by
      (have : i = 0 \/ i = 1 \/ i = 2 := by omega); rcases this with rfl | rfl | rfl <;> decide +kernel
    rw [h7i, Bool.and_true] at hbit; exact hbit
  . intro h; apply UInt64.toBitVec_inj.mp; change w.toBitVec &&& (7 : UInt64).toBitVec = 0#64
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]; by_cases h3 : i < 3
    . rw [h i h3, Bool.false_and]
    · have h7i : ((7 : UInt64).toBitVec).getLsbD i = false := by
        rw [show ((7 : UInt64).toBitVec) = 7#64 from rfl, BitVec.getLsbD_ofNat]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]; have hpow : 8 <= 2 ^ i := by
          (have : 2 ^ 3 <= 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)); simpa using this
        (have hdiv : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)); rw [hdiv]; simp
      rw [h7i, Bool.and_false]
private theorem shiftLeft3_isFixnum (x : UInt64) : isFixnum (x <<< 3) := by
  rw [isFixnum_iff_low3_false]; intro i hi; change (x.toBitVec <<< ((3 : UInt64).toNat % 64)).getLsbD i = false
  (have h3 : (3 : UInt64).toNat % 64 = 3 := by decide +kernel); rw [h3, BitVec.getLsbD_shiftLeft]
  (have : Not (3 <= i) := by omega); simp [this]
theorem encodeFix_isFixnum (n : Int) : isFixnum (encodeFix n) :=
  shiftLeft3_isFixnum _
theorem decodeFix_encodeFix (n : Int) : decodeFix (encodeFix n) = fxWrap61 n := by
  unfold decodeFix encodeFix fxWrap61; have hnonneg : 0 <= Int.emod n FX_MOD := Int.emod_nonneg n (by decide)
  have hltInt : Int.emod n FX_MOD < FX_MOD := Int.emod_lt_of_pos n (by decide +kernel)
  have hcast : Int.ofNat (Int.emod n FX_MOD).toNat = Int.emod n FX_MOD := Int.toNat_of_nonneg hnonneg
  have hlt : (Int.emod n FX_MOD).toNat < 2 ^ 61 := by simp_all
  have hsh : ((UInt64.ofNat (Int.emod n FX_MOD).toNat <<< 3) >>> 3).toNat = (Int.emod n FX_MOD).toNat := by grind
  dsimp only; rw [hsh, hcast]
theorem fxGuard2_implies_both_fixnum (a b : UInt64) (h : ((a ||| b) &&& 7) == 0) :
    isFixnum a ∧ isFixnum b := by
  have heq : (a ||| b) &&& 7 = 0 := beq_iff_eq.mp h; have hlow := (isFixnum_iff_low3_false (a ||| b)).mp heq
  constructor
  . rw [isFixnum_iff_low3_false]; intro i hi; have hor := hlow i hi
    change (a.toBitVec ||| b.toBitVec).getLsbD i = false at hor; rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hor
    exact hor.1
  . rw [isFixnum_iff_low3_false]; intro i hi; have hor := hlow i hi
    change (a.toBitVec ||| b.toBitVec).getLsbD i = false at hor; rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hor
    exact hor.2
theorem rawFxAdd_preserves_fixnum (a b : UInt64) (ha : isFixnum a) (hb : isFixnum b) :
    isFixnum (rawFxAdd a b) := by
  rw [isFixnum_iff_mod8] at *; have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  rw [rawFxAdd, hadd, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  omega
theorem rawFxSub_preserves_fixnum (a b : UInt64) (ha : isFixnum a) (hb : isFixnum b) :
    isFixnum (rawFxSub a b) := by
  rw [isFixnum_iff_mod8] at *; have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by grind
  rw [rawFxSub, hsub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  have hblt : b.toNat < 2 ^ 64 := b.toBitVec.isLt; omega
theorem rawFxMul_preserves_fixnum (a b : UInt64) (hb : isFixnum b) :
    isFixnum (rawFxMul a b) := by
  rw [isFixnum_iff_mod8] at *
  have hmul : ((sar64 a 3) * b).toNat = ((sar64 a 3).toNat * b.toNat) % 2 ^ 64 := UInt64.toNat_mul _ _
  rw [rawFxMul, hmul, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.mul_mod, hb]
  simp
theorem rawFxAnd_preserves_fixnum (a b : UInt64) (ha : isFixnum a) :
    isFixnum (rawFxAnd a b) := by
  rw [isFixnum_iff_low3_false] at *; intro i hi; change (a.toBitVec &&& b.toBitVec).getLsbD i = false
  rw [BitVec.getLsbD_and, ha i hi, Bool.false_and]
theorem rawFxOr_preserves_fixnum (a b : UInt64) (ha : isFixnum a) (hb : isFixnum b) :
    isFixnum (rawFxOr a b) := by
  rw [isFixnum_iff_low3_false] at *; intro i hi; change (a.toBitVec ||| b.toBitVec).getLsbD i = false
  rw [BitVec.getLsbD_or, ha i hi, hb i hi]; rfl
theorem rawFxXor_preserves_fixnum (a b : UInt64) (ha : isFixnum a) (hb : isFixnum b) :
    isFixnum (rawFxXor a b) := by
  rw [isFixnum_iff_low3_false] at *; intro i hi; change (a.toBitVec ^^^ b.toBitVec).getLsbD i = false
  rw [BitVec.getLsbD_xor, ha i hi, hb i hi]; rfl
theorem rawFxShl_preserves_fixnum (a b : UInt64) (ha : isFixnum a) :
    isFixnum (rawFxShl a b) := by
  rw [isFixnum_iff_low3_false] at *; intro i hi
  change (a.toBitVec <<< (((sar64 b 3) &&& 63).toNat % 64)).getLsbD i = false; rw [BitVec.getLsbD_shiftLeft]
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]
  by_cases hlt : i < (((sar64 b 3) &&& 63).toNat % 64); . exact Or.inl (Or.inr hlt)
  . exact Or.inr (ha _ (by omega))
theorem rawFxShr_preserves_fixnum (a b : UInt64) :
    isFixnum (rawFxShr a b) :=
  shiftLeft3_isFixnum _

/-- Unified theorem: EVERY tag-guarded `fx*` op preserves `isFixnum` and can NEVER forge
    any pointer or nil tag (`1..7`). -/
theorem guarded_fx_never_forges_pointer (op : FxOp) (a b r : UInt64)
    (hres : guardedFxOp op a b = some r) :
    isFixnum r ∧ ∀ t : UInt64, isPointerOrNilTag t → tagOf r ≠ t := by
  unfold guardedFxOp fxGuard2 at hres; split at hres
  . rename_i hguard; cases (fxGuard2_implies_both_fixnum a b hguard); rename_i ha hb
    have hr : r = evalRawFxOp op a b := Option.some.inj hres.symm; subst hr
    have hfix : isFixnum (evalRawFxOp op a b) := by
      cases op with
      | add  => exact rawFxAdd_preserves_fixnum a b ha hb | sub  => exact rawFxSub_preserves_fixnum a b ha hb
      | mul  => exact rawFxMul_preserves_fixnum a b hb | band => exact rawFxAnd_preserves_fixnum a b ha
      | bor  => exact rawFxOr_preserves_fixnum a b ha hb | bxor => exact rawFxXor_preserves_fixnum a b ha hb
      | shl  => exact rawFxShl_preserves_fixnum a b ha | shr  => exact rawFxShr_preserves_fixnum a b
    refine .intro hfix ?_; intro t ht htag; unfold isFixnum at hfix; rw [hfix] at htag
    have h0 : (0 : UInt64) = t := htag; subst h0; have h1 : (1 : UInt64) <= 0 := ht.1
    exact absurd h1 (by decide +kernel)
  . cases hres

/-- Counterexample: an UNGUARDED `fx+` on a cons-pair pointer (`tag = 1`) forges a
    String pointer (`tag = 2`), Symbol (`tag = 3`), Closure (`tag = 4`), Box (`tag = 5`),
    BigInt (`tag = 6`), or Nil (`tag = 7`)! -/
theorem unguarded_fxAdd_forges_pointer_tag :
    let pairPtr : UInt64 := 0x1001
    tagOf pairPtr = 1 ∧
    tagOf (rawFxAdd pairPtr pairPtr) = 2 ∧
    tagOf (rawFxAdd (rawFxAdd pairPtr pairPtr) pairPtr) = 3 ∧
    tagOf (rawFxAdd pairPtr 0x1004) = 5 := by
  decide +kernel


/-! ============================================================================
    Invariant 2: Box Subtag Disjointness & Safe `vec-ref` Dispatch
    ============================================================================ -/

/-- Exact 5-bit box subtags masked by `hdr &&& 248` (`0xF8`) in `src/xa_air_rt*.aln`. -/
abbrev SUBTAG_MASK           : UInt64 := 248  -- 0xF8 = 0b11111000
abbrev SUBTAG_PID            : UInt64 := 72   -- 9  << 3
abbrev SUBTAG_VEC            : UInt64 := 104  -- 13 << 3
abbrev SUBTAG_RAW_F64_STRUCT : UInt64 := 120  -- 15 << 3
abbrev SUBTAG_I64_VEC        : UInt64 := 136  -- 17 << 3
abbrev SUBTAG_RAW_I64_STRUCT : UInt64 := 152  -- 19 << 3
abbrev SUBTAG_MAP            : UInt64 := 168  -- 21 << 3
abbrev SUBTAG_SLICE          : UInt64 := 200  -- 25 << 3
abbrev SUBTAG_F64            : UInt64 := 216  -- 27 << 3
abbrev SUBTAG_HNODE          : UInt64 := 232  -- 29 << 3

inductive BoxKind where
  | pid
  | vec
  | rawF64Struct
  | i64Vec
  | rawI64Struct
  | map
  | slice
  | f64
  | hnode
  deriving DecidableEq, Repr
@[simp] def boxSubtag : BoxKind → UInt64
  | .pid          => SUBTAG_PID
  | .vec          => SUBTAG_VEC
  | .rawF64Struct => SUBTAG_RAW_F64_STRUCT
  | .i64Vec       => SUBTAG_I64_VEC
  | .rawI64Struct => SUBTAG_RAW_I64_STRUCT
  | .map          => SUBTAG_MAP
  | .slice        => SUBTAG_SLICE
  | .f64          => SUBTAG_F64
  | .hnode        => SUBTAG_HNODE

/-- Extract the 5-bit subtag from a 64-bit box header (`hdr &&& 248`). -/
@[simp] def subtagOf (hdr : UInt64) : UInt64 := hdr &&& SUBTAG_MASK

/-- Construct a box header word: byte size in bits `63..8`, subtag in bits `7..3`. -/
@[simp] def makeBoxHeader (sizeBytes : UInt64) (kind : BoxKind) : UInt64 :=
  (sizeBytes <<< 8) ||| boxSubtag kind

/-- Box kinds whose payload words are raw unboxed bits (NOT tagged GC pointers). -/
@[simp] def hasRawUnboxedPayload : BoxKind → Bool
  | .rawF64Struct => true
  | .i64Vec       => true
  | .rawI64Struct => true
  | .f64          => true
  | .pid          => true
  | .vec          => false
  | .map          => false
  | .slice        => false
  | .hnode        => false

/-- Pairwise disjointness: all 9 box subtag constants are strictly injective. -/
theorem boxSubtag_injective (k1 k2 : BoxKind) (h : boxSubtag k1 = boxSubtag k2) :
    k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | exact absurd h (by decide +kernel)
theorem boxSubtag_pairwise_disjoint (k1 k2 : BoxKind) (hne : k1 ≠ k2) :
    boxSubtag k1 ≠ boxSubtag k2 := by
  intro h; exact hne (boxSubtag_injective k1 k2 h)

/-- Size bits shifted left by 8 never interfere with `subtagOf (hdr &&& 248)`. -/
theorem subtagOf_makeBoxHeader (sz : UInt64) (k : BoxKind) :
    subtagOf (makeBoxHeader sz k) = boxSubtag k := by
  unfold subtagOf makeBoxHeader; apply UInt64.toBitVec_inj.mp
  change ((sz.toBitVec <<< ((8 : UInt64).toNat % 64)) ||| (boxSubtag k).toBitVec) &&&
         (SUBTAG_MASK).toBitVec = (boxSubtag k).toBitVec
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  (have h8 : (8 : UInt64).toNat % 64 = 8 := by decide +kernel); rw [h8, BitVec.getLsbD_shiftLeft]; by_cases hlt : i < 8
  . simp only [hlt, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or]
    have hmask : ((boxSubtag k).toBitVec &&& SUBTAG_MASK.toBitVec) = (boxSubtag k).toBitVec := by
      cases k <;> decide +kernel
    (have hbit := congrArg (fun x => x.getLsbD i) hmask); simpa [BitVec.getLsbD_and] using hbit
  · have hmask0 : (SUBTAG_MASK.toBitVec).getLsbD i = false := by
      rw [show SUBTAG_MASK.toBitVec = 248#64 from rfl, BitVec.getLsbD_ofNat]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]; have hpow : 256 <= 2 ^ i := by
        (have : 2 ^ 8 <= 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)); simpa using this
      (have hdiv : 248 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)); rw [hdiv]; simp
    have hsub0 : ((boxSubtag k).toBitVec).getLsbD i = false := by
      have hmask : ((boxSubtag k).toBitVec &&& SUBTAG_MASK.toBitVec) = (boxSubtag k).toBitVec := by
        cases k <;> decide +kernel
      (have hbit := congrArg (fun x => x.getLsbD i) hmask); rw [BitVec.getLsbD_and, hmask0, Bool.and_false] at hbit
      exact hbit.symm
    rw [hmask0, Bool.and_false, hsub0]

structure BoxObj where
  kind      : BoxKind
  sizeBytes : UInt64
  payload   : List UInt64
  deriving Repr
@[simp] def BoxObj.header (obj : BoxObj) : UInt64 :=
  makeBoxHeader obj.sizeBytes obj.kind

/-- Typed result of Alien's actual `rt_b_vec_ref` (`src/xa_air_rt_w1_data.aln`):
    - `boxedVal w`   : tagged GC value read from a boxed vector (`subtag 104`)
    - `structTag w`  : tagged struct-type symbol at slot 0 of a raw struct (`subtag 120` / `152`)
    - `reboxedF64 b` : raw f64 field (`idx ≥ 1`) freshly wrapped via `rt_f64vec_box_r2` (`subtag 216`)
    - `reboxedI64 b` : raw i64 field (`idx ≥ 1`) safely re-encoded via `rt_i64_to_val` (fixnum / BigInt) -/
inductive VecRefResult where
  | boxedVal   (w : UInt64)
  | structTag  (symTag : UInt64)
  | reboxedF64 (rawBits : UInt64)
  | reboxedI64 (rawBits : UInt64)
  deriving DecidableEq, Repr

/-- True iff `VecRefResult` returns a payload word directly as a tagged value without re-boxing. -/
@[simp] def VecRefResult.isDirectTaggedWord : VecRefResult → Bool
  | .boxedVal _   => true
  | .structTag _  => true
  | .reboxedF64 _ => false
  | .reboxedI64 _ => false

/-- Faithful `rt_b_vec_ref` runtime dispatch (`src/xa_air_rt_w1_data.aln`):
    - `subtag 104` (`SUBTAG_VEC`)            -> `boxedVal` at `payload[idx]`
    - `subtag 120` (`SUBTAG_RAW_F64_STRUCT`) -> `structTag` at slot 0, or `reboxedF64` at `idx > 0`
    - `subtag 152` (`SUBTAG_RAW_I64_STRUCT`) -> `structTag` at slot 0, or `reboxedI64` at `idx > 0`
    - ALL other subtags (`pid`, `i64Vec`, `map`, `slice`, `f64`, `hnode`) -> `none` (`rt_prim_oob`). -/
@[simp] def vecRefDispatch (obj : BoxObj) (idx : Nat) : Option VecRefResult :=
  let st := subtagOf obj.header
  if st == SUBTAG_VEC then
    (obj.payload[idx]?).map .boxedVal
  else if st == SUBTAG_RAW_F64_STRUCT then
    match obj.payload[idx]? with
    | none   => none
    | some w => if idx == 0 then some (.structTag w) else some (.reboxedF64 w)
  else if st == SUBTAG_RAW_I64_STRUCT then
    match obj.payload[idx]? with
    | none   => none
    | some w => if idx == 0 then some (.structTag w) else some (.reboxedI64 w)
  else
    none
private theorem vecRefDispatch_eq_none_of_other (obj : BoxObj) (idx : Nat) (hk : obj.kind = .pid \/ obj.kind = .i64Vec
    \/ obj.kind = .f64 \/ obj.kind = .map \/ obj.kind = .slice \/ obj.kind = .hnode) : vecRefDispatch obj idx = none :=
    by
  unfold vecRefDispatch BoxObj.header; rw [subtagOf_makeBoxHeader]; dsimp only
  rcases hk with h | h | h | h | h | h <;> rw [h] <;> rfl
theorem vecRefDispatch_implies_vec (obj : BoxObj) (idx : Nat) (w : UInt64)
    (h : vecRefDispatch obj idx = some (.boxedVal w)) :
    obj.kind = BoxKind.vec := by
  cases hk : obj.kind with
  | vec => rfl | pid => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inl hk)] at h; cases h
  | i64Vec => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inr (Or.inl hk))] at h; cases h
  | f64 => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inr (Or.inr (Or.inl hk)))] at h; cases h
  | map => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inr (Or.inr (Or.inr (Or.inl hk))))] at h; cases h
  | slice => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))] at h; cases h
  | hnode => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk)))))] at h; cases h
  | rawF64Struct =>
    unfold vecRefDispatch BoxObj.header at h; rw [subtagOf_makeBoxHeader, hk] at h; dsimp only at h
    have h1 : (boxSubtag .rawF64Struct == SUBTAG_VEC) = false := by decide +kernel
    (have h2 : (boxSubtag .rawF64Struct == SUBTAG_RAW_F64_STRUCT) = true := by decide +kernel); rw [h1, h2] at h
    simp only [Bool.false_eq_true, reduceIte] at h; cases hget : obj.payload[idx]? with
    | none => rw [hget] at h; cases h | some v =>
      rw [hget] at h; by_cases h0 : idx = 0; . subst h0; simp at h
      . have hb : (idx == 0) = false := beq_false_of_ne h0; rw [hb] at h; simp at h
  | rawI64Struct =>
    unfold vecRefDispatch BoxObj.header at h; rw [subtagOf_makeBoxHeader, hk] at h; dsimp only at h
    have h1 : (boxSubtag .rawI64Struct == SUBTAG_VEC) = false := by decide +kernel
    have h2 : (boxSubtag .rawI64Struct == SUBTAG_RAW_F64_STRUCT) = false := by decide +kernel
    (have h3 : (boxSubtag .rawI64Struct == SUBTAG_RAW_I64_STRUCT) = true := by decide +kernel); rw [h1, h2, h3] at h
    simp only [Bool.false_eq_true, reduceIte] at h; cases hget : obj.payload[idx]? with
    | none => rw [hget] at h; cases h | some v =>
      rw [hget] at h; by_cases h0 : idx = 0; . subst h0; simp at h
      . have hb : (idx == 0) = false := beq_false_of_ne h0; rw [hb] at h; simp at h

/-- Non-struct raw boxes (`i64Vec`, `f64`, `pid`) and non-vector boxes (`map`, `slice`, `hnode`)
    are unconditionally rejected (`= none`) by `rt_b_vec_ref`. -/
theorem vecRefDispatch_never_reads_raw_payload (obj : BoxObj) (idx : Nat)
    (hkind : obj.kind = .pid ∨ obj.kind = .i64Vec ∨ obj.kind = .f64 ∨
             obj.kind = .map ∨ obj.kind = .slice ∨ obj.kind = .hnode) :
    vecRefDispatch obj idx = none :=
  vecRefDispatch_eq_none_of_other obj idx hkind

/-- Faithful `rt_b_vec_ref` memory-safety theorem (A3-M2):
    For EVERY box with raw unboxed payload (`rawF64Struct`, `rawI64Struct`, `i64Vec`, `f64`, `pid`),
    `vecRefDispatch` NEVER returns raw unboxed payload bits (`idx > 0`) as a raw tagged pointer:
    - `pid`, `i64Vec`, `f64` always return `none`,
    - `rawF64Struct` returns `structTag` at slot 0 or freshly re-boxed `reboxedF64` at `idx > 0`,
    - `rawI64Struct` returns `structTag` at slot 0 or safely re-encoded `reboxedI64` at `idx > 0`,
    - and NEVER returns `.boxedVal _`. -/
theorem vecRefDispatch_never_exposes_raw_bits_as_ptr (obj : BoxObj) (idx : Nat)
    (res : VecRefResult)
    (hraw : hasRawUnboxedPayload obj.kind = true)
    (hres : vecRefDispatch obj idx = some res) :
    (∀ w, res ≠ .boxedVal w) ∧
    (idx > 0 → res.isDirectTaggedWord = false) ∧
    ((obj.kind = .rawF64Struct ∧
      ((idx = 0 ∧ ∃ w, res = .structTag w) ∨ (idx > 0 ∧ ∃ w, res = .reboxedF64 w))) ∨
     (obj.kind = .rawI64Struct ∧
      ((idx = 0 ∧ ∃ w, res = .structTag w) ∨ (idx > 0 ∧ ∃ w, res = .reboxedI64 w)))) := by
  cases hk : obj.kind with
  | vec | map | slice | hnode => rw [hk] at hraw; cases hraw
  | pid => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inl hk)] at hres; cases hres
  | i64Vec => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inr (Or.inl hk))] at hres; cases hres
  | f64 => rw [vecRefDispatch_eq_none_of_other obj idx (Or.inr (Or.inr (Or.inl hk)))] at hres; cases hres
  | rawF64Struct =>
    unfold vecRefDispatch BoxObj.header at hres; rw [subtagOf_makeBoxHeader, hk] at hres; dsimp only at hres
    have h1 : (boxSubtag .rawF64Struct == SUBTAG_VEC) = false := by decide +kernel
    (have h2 : (boxSubtag .rawF64Struct == SUBTAG_RAW_F64_STRUCT) = true := by decide +kernel); rw [h1, h2] at hres
    simp only [Bool.false_eq_true, reduceIte] at hres; cases hget : obj.payload[idx]? with
    | none => rw [hget] at hres; cases hres | some w =>
      rw [hget] at hres; by_cases h0 : idx = 0
      . subst h0; simp only [beq_self_eq_true, reduceIte, Option.some.injEq] at hres; subst hres
        exact ⟨(fun _ h => by cases h), (fun hlt => by omega), Or.inl ⟨rfl, Or.inl ⟨rfl, w, rfl⟩⟩⟩
      . have hb : (idx == 0) = false := beq_false_of_ne h0; rw [hb] at hres
        simp only [Bool.false_eq_true, reduceIte, Option.some.injEq] at hres; subst hres
        exact ⟨(fun _ h => by cases h), (fun _ => rfl), Or.inl ⟨rfl, Or.inr ⟨by omega, w, rfl⟩⟩⟩
  | rawI64Struct =>
    unfold vecRefDispatch BoxObj.header at hres; rw [subtagOf_makeBoxHeader, hk] at hres; dsimp only at hres
    have h1 : (boxSubtag .rawI64Struct == SUBTAG_VEC) = false := by decide +kernel
    have h2 : (boxSubtag .rawI64Struct == SUBTAG_RAW_F64_STRUCT) = false := by decide +kernel
    (have h3 : (boxSubtag .rawI64Struct == SUBTAG_RAW_I64_STRUCT) = true := by decide +kernel); rw [h1, h2, h3] at hres
    simp only [Bool.false_eq_true, reduceIte] at hres; cases hget : obj.payload[idx]? with
    | none => rw [hget] at hres; cases hres | some w =>
      rw [hget] at hres; by_cases h0 : idx = 0
      . subst h0; simp only [beq_self_eq_true, reduceIte, Option.some.injEq] at hres; subst hres
        exact ⟨(fun _ h => by cases h), (fun hlt => by omega), Or.inr ⟨rfl, Or.inl ⟨rfl, w, rfl⟩⟩⟩
      . have hb : (idx == 0) = false := beq_false_of_ne h0; rw [hb] at hres
        simp only [Bool.false_eq_true, reduceIte, Option.some.injEq] at hres; subst hres
        exact ⟨(fun _ h => by cases h), (fun _ => rfl), Or.inr ⟨rfl, Or.inr ⟨by omega, w, rfl⟩⟩⟩


/-! ============================================================================
    Invariant 3: Capability Lattice Monotonicity & `--caps none` Non-Interference
    ============================================================================ -/

/-- Alien capability atoms (matching `src/xa_comp_traits.aln` `xa-op-required-cap`). -/
inductive Cap where
  | io | fsRo | fs | net | exec | actors | jit | tryCap
  deriving DecidableEq, Repr

/-- A granted capability set represented as a characteristic predicate `Cap → Bool`. -/
abbrev CapSet := Cap → Bool
@[simp] def capNone : CapSet := fun _ => false
@[simp] def capAll  : CapSet := fun _ => true
@[simp] def capSub (s1 s2 : CapSet) : Prop := ∀ c : Cap, s1 c = true → s2 c = true

/-- Exact capability implication rule (`fs-ro ⊆ fs`, matching `xa-cap-allowed-p`). -/
@[simp] def capAllowed (granted : CapSet) (req : Cap) : Bool :=
  granted req || (decide (req = .fsRo) && granted .fs)

/-- Complete enumeration of effectful Alien operations in `xa-op-required-cap`. -/
inductive EffectOp where
  -- io
  | print | printErr | readLine | sysArgv | cliArgs | sysTimeNs
  -- fs-ro
  | readFile | mmapFile | sysStat | sysReaddir
  -- fs
  | writeFile | bytesWriteFile | xaWriteElfRaw | sysMkdir | sysRename | sysUnlink
  -- net
  | nodeListen | nodeConnect | makePid
  | unixListen | unixAccept | unixConnect | unixReadLine | unixWrite | unixClose
  -- exec
  | sysExec
  -- actors
  | spawn | pmap | self | send | recv | recvTimeout | monitor
  -- jit
  | xaJitCall | xaJitSandbox | xaJitSandboxStats
  -- try
  | xaTry
  deriving DecidableEq, Repr
@[simp] def requiredCap : EffectOp → Cap
  | .print | .printErr | .readLine | .sysArgv | .cliArgs | .sysTimeNs => .io
  | .readFile | .mmapFile | .sysStat | .sysReaddir => .fsRo
  | .writeFile | .bytesWriteFile | .xaWriteElfRaw | .sysMkdir | .sysRename | .sysUnlink => .fs
  | .nodeListen | .nodeConnect | .makePid
  | .unixListen | .unixAccept | .unixConnect | .unixReadLine | .unixWrite | .unixClose => .net
  | .sysExec => .exec
  | .spawn | .pmap | .self | .send | .recv | .recvTimeout | .monitor => .actors
  | .xaJitCall | .xaJitSandbox | .xaJitSandboxStats => .jit
  | .xaTry => .tryCap   -- own capability (`try`): granting `jit` no longer implies `xa-try` and vice versa

inductive LangOp where
  | pure   (name : String)
  | effect (op : EffectOp)
  deriving DecidableEq, Repr
@[simp] def opPermitted (granted : CapSet) : LangOp → Bool
  | .pure _   => true
  | .effect e => capAllowed granted (requiredCap e)

/-- `fs` subsumes `fs-ro` (`fs-ro ⊆ fs`). -/
theorem fs_implies_fsRo (granted : CapSet) (hfs : granted .fs = true) :
    capAllowed granted .fsRo = true := by
  simp [hfs]

/-- `fs-ro` does NOT grant `fs` write privileges (`write-file`, `xa-write-elf-raw`, etc.). -/
theorem fsRo_denies_fs_write :
    let onlyFsRo : CapSet := fun c => decide (c = .fsRo)
    opPermitted onlyFsRo (.effect .readFile) = true ∧
    opPermitted onlyFsRo (.effect .mmapFile) = true ∧
    opPermitted onlyFsRo (.effect .writeFile) = false ∧
    opPermitted onlyFsRo (.effect .xaWriteElfRaw) = false := by
  decide +kernel

/-- Capability lattice monotonicity: shrinking granted capabilities (`s1 ⊆ s2`)
    NEVER enables any operation not already permitted in `s2`. -/
theorem cap_monotone (s1 s2 : CapSet) (op : LangOp)
    (hsub : capSub s1 s2) (hperm : opPermitted s1 op = true) :
    opPermitted s2 op = true := by
  cases op with
  | pure _ => rfl | effect e =>
    simp only [opPermitted, capAllowed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with h1 | ⟨heq, hfs⟩
    (. exact Or.inl (hsub (requiredCap e) h1)); . exact Or.inr (.intro heq (hsub .fs hfs))

/-- `--caps none` non-interference: under `--caps none`, ZERO external I/O / effectful
    operations are permitted (including `xa-write-elf-raw`, `mmap-file`, `unix-*`,
    `sys-argv`, `read-line`, `sys-time-ns`, `self`, `xa-try`).
    Note: this models `--caps none` (zero external I/O effect ops), which is distinct from
    `--pure` (which additionally forbids mutable state such as `defvar`/`setq` mutation). -/
theorem pure_noninterference (e : EffectOp) :
    opPermitted capNone (.effect e) = false := by
  cases e <;> rfl

/-- Sandbox capability grants (`xa-jit-compile-sandbox` / `xa-sandbox-caps-spec`): the `jit` capability is
    ALWAYS stripped from a sandbox's granted set (derived JIT compilation would escape caps/pure/fuel;
    `xa-jit-call` and nested `xa-jit-sandbox` are additionally refused at runtime while `gs:[320] = 2`). -/
@[simp] def sandboxCaps (granted : CapSet) : CapSet := fun c => granted c && decide (c ≠ .jit)

/-- No grant, not even `capAll`, lets sandboxed code use `xa-jit-call` / `xa-jit-sandbox(-stats)`. -/
theorem sandbox_never_permits_jit (granted : CapSet) :
    opPermitted (sandboxCaps granted) (.effect .xaJitCall) = false ∧
    opPermitted (sandboxCaps granted) (.effect .xaJitSandbox) = false ∧
    opPermitted (sandboxCaps granted) (.effect .xaJitSandboxStats) = false := by
  simp [sandboxCaps, opPermitted, capAllowed, requiredCap]

/-- `xa-try` has its own capability: granting only `jit` never permits `xa-try` (no `jit` -> `try`
    confusion), and granting only `try` never permits any JIT operation. -/
theorem jit_and_try_caps_independent :
    let onlyJit : CapSet := fun c => decide (c = .jit)
    let onlyTry : CapSet := fun c => decide (c = .tryCap)
    opPermitted onlyJit (.effect .xaTry) = false ∧
    opPermitted onlyTry (.effect .xaTry) = true ∧
    opPermitted onlyTry (.effect .xaJitCall) = false ∧
    opPermitted onlyTry (.effect .xaJitSandbox) = false := by
  decide +kernel

/-- Program-level `--caps none` non-interference: every operation in a program accepted
    under `--caps none` is statically free of external I/O effect ops (distinct from
    `--pure`, which separately restricts mutable state). -/
theorem pure_program_noninterference (prog : List LangOp)
    (hcheck : ∀ op ∈ prog, opPermitted capNone op = true) :
    ∀ op ∈ prog, ∃ name : String, op = .pure name := by
  intro op hmem; have hok := hcheck op hmem
  cases op with | pure name => exact .intro name rfl | effect e => rw [pure_noninterference e] at hok; cases hok


/-! ============================================================================
    Invariant 4: `-O2` FBIP Recursive Spine-Freshness Preservation
    ============================================================================ -/

abbrev Addr := Nat

inductive HVal where
  | nil : HVal
  | int : Int → HVal
  | ptr : Addr → HVal
  deriving DecidableEq, Repr

structure Heap where
  cells : List (HVal × HVal)
  deriving DecidableEq, Repr
@[simp] def Heap.size (h : Heap) : Nat := h.cells.length
@[simp] def Heap.lookup (h : Heap) (a : Addr) : Option (HVal × HVal) := h.cells[a]?
@[simp] def Heap.allocCons (h : Heap) (hd tl : HVal) : HVal × Heap :=
  (.ptr h.cells.length, { cells := h.cells ++ [(hd, tl)] })

/-- Heap extension relation: `h'` preserves all pre-existing cells of `h`. -/
def Heap.Extends (h h' : Heap) : Prop :=
  h.size ≤ h'.size ∧ ∀ a < h.size, h'.lookup a = h.lookup a
theorem Heap.extends_refl (h : Heap) : h.Extends h :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem Heap.extends_trans {h1 h2 h3 : Heap} (h12 : h1.Extends h2) (h23 : h2.Extends h3) :
    h1.Extends h3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun a ha => by rw [h23.2 a (Nat.lt_of_lt_of_le ha h12.1), h12.2 a ha]⟩
theorem Heap.allocCons_extends (h : Heap) (hd tl : HVal) :
    h.Extends (h.allocCons hd tl).2 := by
  refine .intro ?_ ?_; . simp [Heap.size, Heap.allocCons]
  . intro a ha; simp only [Heap.lookup, Heap.allocCons]; exact List.getElem?_append_left ha
theorem Heap.allocCons_lookup_new (h : Heap) (hd tl : HVal) :
    (h.allocCons hd tl).2.lookup h.size = some (hd, tl) := by
  simp [Heap.lookup, Heap.size, Heap.allocCons]

/-- Inductive reachability along the cons spine (`cdr` chain) of a value in heap `h`. -/
inductive InSpine (h : Heap) : HVal → Addr → Prop where
  | head {a : Addr} {hd tl : HVal} :
      h.lookup a = some (hd, tl) → InSpine h (.ptr a) a
  | tail {a b : Addr} {hd tl : HVal} :
      h.lookup a = some (hd, tl) → InSpine h tl b → InSpine h (.ptr a) b
theorem InSpine.lookup_lt {h : Heap} {a : Addr} {cell : HVal × HVal}
    (hl : h.lookup a = some cell) : a < h.size := by
  simp only [Heap.lookup, Heap.size] at hl |-; (rcases Nat.lt_or_ge a h.cells.length with hlt | hge); . exact hlt
  . have hnone : h.cells[a]? = none := List.getElem?_eq_none hge; rw [hnone] at hl; cases hl

/-- Allocating a fresh cons cell `(hd, tl)` at `h.size ≥ base` preserves any lower bound `base`
    on spine addresses whenever every address in `tl`'s spine in `h` is already `≥ base`. -/
theorem InSpine.mono_addr_bound {h : Heap} {hd tl : HVal} {base b : Addr}
    (hge : base ≤ h.size)
    (htl : ∀ x, InSpine h tl x → x ≥ base)
    (hnew : InSpine (h.allocCons hd tl).2 (.ptr h.size) b) :
    b ≥ base := by
  cases hnew with
  | head _ => exact hge | tail hl hrest =>
    rw [Heap.allocCons_lookup_new] at hl; cases hl
    have haux : ∀ (v : HVal) (x : Addr), InSpine (h.allocCons hd tl).2 v x →
        (∀ y, InSpine h v y → y ≥ base) → x ≥ base := by
      intro v x hx
      induction hx with
      | @head a hd' tl' hlu =>
        intro hv; by_cases halt : a < h.size
        · have hlu0 : h.lookup a = some (hd', tl') := by
            have heq := (Heap.allocCons_extends h hd tl).2 a halt; rw [heq] at hlu; exact hlu
          exact hv a (InSpine.head hlu0)
        . exact Nat.le_trans hge (Nat.le_of_not_lt halt)
      | @tail a c hd' tl' hlu _ ih =>
        intro hv; by_cases halt : a < h.size
        · have hlu0 : h.lookup a = some (hd', tl') := by
            have heq := (Heap.allocCons_extends h hd tl).2 a halt; rw [heq] at hlu; exact hlu
          apply ih; intro y hy; exact hv y (InSpine.tail hlu0 hy)
        · have halt1 : a < h.cells.length + 1 := by
            have hlt := InSpine.lookup_lt hlu; simpa [Heap.size, Heap.allocCons] using hlt
          have hage : h.cells.length ≤ a := Nat.le_of_not_lt halt
          have haeq : a = h.size := Nat.le_antisymm (Nat.le_of_lt_succ halt1) hage; subst haeq
          rw [Heap.allocCons_lookup_new] at hlu; cases hlu; exact ih htl
    exact haux tl b hrest htl

/-- AST expressions relevant to `-O2` FBIP spine freshness (`xa-o2-fresh-spine-p`). -/
inductive SpineExpr where
  | nil  : SpineExpr
  | int  : Int → SpineExpr
  | var  : String → SpineExpr
  | cons : SpineExpr → SpineExpr → SpineExpr
  | list : List SpineExpr → SpineExpr
  deriving Repr

/-- Fixed recursive spine-freshness predicate (matches `xa-o2-fresh-spine-p` in `src/xa_comp_o2.aln`). -/
@[simp] def freshSpine : SpineExpr → Bool
  | .nil      => true
  | .list _   => true
  | .cons _ d => freshSpine d
  | .int _    => false
  | .var _    => false

/-- Old buggy shallow rule that accepted `(cons a d)` without checking `freshSpine d`. -/
@[simp] def oldShallowFreshSpine : SpineExpr → Bool
  | .nil      => true
  | .list _   => true
  | .cons _ _ => true
  | .int _    => false
  | .var _    => false

/-- Build a fresh cons spine on heap `h` from an evaluated list of element values. -/
@[simp] def allocListSpine (h : Heap) : List HVal → HVal × Heap
  | []      => (.nil, h)
  | v :: vs =>
    let (tl, h1) := allocListSpine h vs
    h1.allocCons v tl

mutual
def evalSpine (env : String → HVal) (h : Heap) : SpineExpr → HVal × Heap
  | .nil      => (.nil, h)
  | .int n    => (.int n, h)
  | .var x    => (env x, h)
  | .cons a d =>
    let (va, h1) := evalSpine env h a
    let (vd, h2) := evalSpine env h1 d
    h2.allocCons va vd
  | .list es  =>
    let (vs, h1) := evalSpineList env h es
    allocListSpine h1 vs
def evalSpineList (env : String → HVal) (h : Heap) : List SpineExpr → List HVal × Heap
  | []      => ([], h)
  | e :: es =>
    let (v, h1) := evalSpine env h e
    let (vs, h2) := evalSpineList env h1 es
    (v :: vs, h2)
end
theorem allocListSpine_extends (h : Heap) (vs : List HVal) :
    h.Extends (allocListSpine h vs).2 := by
  induction vs with
  | nil => exact Heap.extends_refl h
  | cons v vs ih => simp only [allocListSpine]; exact Heap.extends_trans ih (Heap.allocCons_extends _ _ _)
theorem allocListSpine_fresh (h : Heap) (vs : List HVal) :
    ∀ b, InSpine (allocListSpine h vs).2 (allocListSpine h vs).1 b → b ≥ h.size := by
  induction vs with
  | nil => intro b hb; cases hb | cons v vs ih =>
    intro b hb; simp only [allocListSpine] at hb; exact InSpine.mono_addr_bound (allocListSpine_extends h vs).1 ih hb

mutual
theorem evalSpine_extends (env : String → HVal) (h : Heap) (e : SpineExpr) :
    h.Extends (evalSpine env h e).2 := by
  cases e with
  | nil   => exact Heap.extends_refl h | int _ => exact Heap.extends_refl h
  | var _ => exact Heap.extends_refl h | cons a d =>
    simp only [evalSpine]; have h1 := evalSpine_extends env h a
    have h2 := evalSpine_extends env (evalSpine env h a).2 d
    have h3 := Heap.allocCons_extends (evalSpine env (evalSpine env h a).2 d).2
                 (evalSpine env h a).1 (evalSpine env (evalSpine env h a).2 d).1
    exact Heap.extends_trans h1 (Heap.extends_trans h2 h3)
  | list es =>
    simp only [evalSpine]; have h1 := evalSpineList_extends env h es
    have h2 := allocListSpine_extends (evalSpineList env h es).2 (evalSpineList env h es).1
    exact Heap.extends_trans h1 h2
theorem evalSpineList_extends (env : String → HVal) (h : Heap) (es : List SpineExpr) :
    h.Extends (evalSpineList env h es).2 := by
  cases es with
  | nil => exact Heap.extends_refl h | cons e es' =>
    simp only [evalSpineList]; have h1 := evalSpine_extends env h e
    have h2 := evalSpineList_extends env (evalSpine env h e).2 es'; exact Heap.extends_trans h1 h2
end

/-- Main FBIP soundness theorem: if `freshSpine e = true`, EVERY cons spine cell produced by
    evaluating `e` on heap `h` has address `≥ h.size` (strictly disjoint from all pre-existing
    heap cells `0 .. h.size - 1`), making in-place FBIP spine reuse memory-safe! -/
theorem freshSpine_disjoint_from_old_heap
    (env : String → HVal) (h : Heap) (e : SpineExpr)
    (hfresh : freshSpine e = true) :
    ∀ a, InSpine (evalSpine env h e).2 (evalSpine env h e).1 a → a ≥ h.size := by
  cases e with
  | nil => intro a ha; cases ha | int _ => cases hfresh
  | var _ => cases hfresh | list es =>
    intro a ha; simp only [evalSpine] at ha; have h1 := evalSpineList_extends env h es
    have h2 := allocListSpine_fresh (evalSpineList env h es).2 (evalSpineList env h es).1 a ha
    exact Nat.le_trans h1.1 h2
  | cons a d =>
    simp only [freshSpine] at hfresh; intro x hx; simp only [evalSpine] at hx; have h1 := evalSpine_extends env h a
    have h2 := evalSpine_extends env (evalSpine env h a).2 d
    have ihd := freshSpine_disjoint_from_old_heap env (evalSpine env h a).2 d hfresh
    have hd_fresh : ∀ y, InSpine (evalSpine env (evalSpine env h a).2 d).2
                          (evalSpine env (evalSpine env h a).2 d).1 y → y ≥ h.size := by
      intro y hy
      exact Nat.le_trans h1.1 (ihd y hy)
    exact InSpine.mono_addr_bound (Nat.le_trans h1.1 h2.1) hd_fresh hx

/-- Explicit counterexample proving why the old shallow rule (`(cons a var)` treated as fresh)
    is UNSOUND: it aliases a pre-existing shared tail cell (`sharedAddr = 0 < h.size`),
    whereas the fixed recursive `freshSpine` predicate rejects it. -/
theorem oldShallowFreshSpine_aliases_shared_tail :
    ∃ (env : String → HVal) (h : Heap) (e : SpineExpr) (sharedAddr : Addr),
      sharedAddr < h.size ∧
      oldShallowFreshSpine e = true ∧
      freshSpine e = false ∧
      InSpine (evalSpine env h e).2 (evalSpine env h e).1 sharedAddr := by
  let h0 : Heap := { cells := [(.int 42, .nil)] }; let env : String -> HVal := fun _ => .ptr 0
  let e : SpineExpr := .cons (.int 1) (.var "xs")
  refine ⟨env, h0, e, 0, by decide, rfl, rfl, ?_⟩
  -- Evaluating `(cons 1 xs)` allocates cell 1 pointing to pre-existing cell 0!
  have hcell1 : (evalSpine env h0 e).2.lookup 1 = some (.int 1, .ptr 0) := by rfl
  have hcell0 : (evalSpine env h0 e).2.lookup 0 = some (.int 42, .nil) := by rfl
  exact InSpine.tail hcell1 (InSpine.head hcell0)


/-! ============================================================================
    Invariant 5: E-Graph Algebraic Rewrite Soundness & Counterexamples
    ============================================================================ -/

/-- Dynamic Alien value domain for e-graph rewrite soundness analysis. -/
inductive AVal where
  | nil  : AVal
  | int  : Int → AVal
  | str  : String → AVal
  | sym  : String → AVal
  | pair : AVal → AVal → AVal
  deriving DecidableEq, Repr
abbrev aTrue : AVal := .sym "t"

/-- Alien truthiness: every value except `nil` is truthy (`0`, `42`, `""`, `'foo`, etc.). -/
@[simp] def isTruthy (v : AVal) : Prop := v ≠ AVal.nil
@[simp] def isTruthyBool : AVal → Bool | .nil => false | _ => true
@[simp] def aNot (v : AVal) : AVal := if isTruthyBool v then .nil else aTrue
@[simp] def aAnd (a b : AVal) : AVal := if isTruthyBool a then b else .nil
@[simp] def aOr  (a b : AVal) : AVal := if isTruthyBool a then a else b
@[simp] def aAdd : AVal → AVal → AVal | .int a, .int b => .int (a + b) | _, _ => .nil
@[simp] def aSub : AVal → AVal → AVal | .int a, .int b => .int (a - b) | _, _ => .nil
@[simp] def aMul : AVal → AVal → AVal | .int a, .int b => .int (a * b) | _, _ => .nil

-- Sound total algebraic rewrites on Int
theorem aAdd_zero_right (n : Int) : aAdd (.int n) (.int 0) = .int n := by
  simp
theorem aAdd_zero_left (n : Int) : aAdd (.int 0) (.int n) = .int n := by
  simp
theorem aMul_one_right (n : Int) : aMul (.int n) (.int 1) = .int n := by
  simp
theorem aMul_one_left (n : Int) : aMul (.int 1) (.int n) = .int n := by
  simp
theorem aMul_distrib (a b c : Int) :
    aMul (.int a) (aAdd (.int b) (.int c)) = aAdd (aMul (.int a) (.int b)) (aMul (.int a) (.int c)) := by
  simp [Int.mul_add]
theorem aSub_add_cancel (x y : Int) :
    aSub (aAdd (.int x) (.int y)) (.int y) = .int x := by
  simp

-- Sound boolean/short-circuit rewrites for ALL AVal
theorem aAnd_true_left (x : AVal) : aAnd aTrue x = x := by
  simp
theorem aAnd_nil_left (x : AVal) : aAnd .nil x = .nil := by
  simp
theorem aNot_not_not (x : AVal) : aNot (aNot (aNot x)) = aNot x := by
  cases x <;> rfl

/-- `(not (not x))` preserves ONLY truthiness (`isTruthy`), NOT value identity! -/
theorem aNot_not_preserves_truthiness (x : AVal) :
    isTruthy (aNot (aNot x)) ↔ isTruthy x := by
  cases x <;> simp

/-- Explicit counterexample: `(not (not x)) -> x` is UNSOUND in Alien because
    `aNot (aNot (.int 42)) = .sym "t" ≠ .int 42`! -/
theorem not_not_unsound : aNot (aNot (AVal.int 42)) ≠ AVal.int 42 := by
  decide +kernel

/-- Generalized counterexample: `(not (not x)) -> x` fails for EVERY integer `n`. -/
theorem not_not_unsound_all_ints (n : Int) : aNot (aNot (AVal.int n)) ≠ AVal.int n := by
  intro h; cases h

/-- Explicit counterexample: `(and x t) -> x` is UNSOUND in Alien because
    `aAnd (.int 42) aTrue = aTrue = .sym "t" ≠ .int 42`! -/
theorem and_true_unsound : aAnd (AVal.int 42) aTrue ≠ AVal.int 42 := by
  decide +kernel

/-- Generalized counterexample: `(and x t) -> x` fails for EVERY integer `n`. -/
theorem and_true_unsound_all_ints (n : Int) : aAnd (AVal.int n) aTrue ≠ AVal.int n := by
  intro h; cases h


/-! ============================================================================
    Invariant 6: Flat-Vector FBIP Linear-Ownership & Nursery-Guard Soundness
    ============================================================================ -/

/-- Flat unboxed / boxed vector representation tags in Alien. -/
inductive FlatVecKind where
  | i64Vec
  | f64Vec
  | boxedVec
  deriving DecidableEq, Repr

/-- Memory region tags governing whether in-place FBIP mutation is safe. -/
inductive MemRegion where
  | nursery
  | oldGen
  | constFrozen
  | mmapRo
  deriving DecidableEq, Repr
abbrev VecPtr := Nat

/-- Flat-vector heap entry with element storage modeled as 64-bit slots. -/
structure FlatVecEntry where
  kind   : FlatVecKind
  region : MemRegion
  elems  : List UInt64
  deriving DecidableEq, Repr

/-- Heap of flat-vector entries indexed by `VecPtr`. -/
structure FlatHeap where
  entries : List FlatVecEntry
  deriving DecidableEq, Repr
def FlatHeap.size (h : FlatHeap) : Nat := h.entries.length
def FlatHeap.lookup (h : FlatHeap) (p : VecPtr) : Option FlatVecEntry := h.entries[p]?
@[simp] def FlatVecEntry.setElem (e : FlatVecEntry) (idx : Nat) (v : UInt64) : FlatVecEntry :=
  { e with elems := e.elems.set idx v }

/-- Runtime nursery guard: ONLY `nursery` allocations may ever be mutated in place. -/
@[simp] def nurseryCheck : MemRegion → Bool
  | .nursery     => true
  | .oldGen      => false
  | .constFrozen => false
  | .mmapRo      => false

/-- In-place mutation of entry `p` at slot `idx`, leaving all other entries untouched. -/
def FlatHeap.mutateEntry (h : FlatHeap) (p : VecPtr) (idx : Nat) (v : UInt64) : FlatHeap :=
  match h.lookup p with
  | none   => h
  | some e => { entries := h.entries.set p (e.setElem idx v) }

/-- Functional copy allocation in the nursery, preserving every pre-existing entry. -/
def FlatHeap.allocCopy (h : FlatHeap) (e : FlatVecEntry) (idx : Nat) (v : UInt64) :
    VecPtr × FlatHeap :=
  let newEntry : FlatVecEntry :=
    { kind := e.kind, region := .nursery, elems := e.elems.set idx v }
  (h.entries.length, { entries := h.entries ++ [newEntry] })

/-- Pure functional copy-on-write vector update specification. -/
def functionalVecUpdate (h : FlatHeap) (p : VecPtr) (idx : Nat) (v : UInt64) :
    Option (VecPtr × FlatHeap) :=
  match h.lookup p with
  | none   => none
  | some e =>
    if idx < e.elems.length then some (h.allocCopy e idx v) else none

/-- Guarded FBIP flat-vector update: mutates in-place ONLY when `linearlyOwned = true` AND
    `nurseryCheck e.region = true`; otherwise falls back to functional copy allocation. -/
def fbipVecUpdate (h : FlatHeap) (p : VecPtr) (linearlyOwned : Bool)
    (idx : Nat) (v : UInt64) : Option (VecPtr × FlatHeap) :=
  match h.lookup p with
  | none   => none
  | some e =>
    if idx < e.elems.length then
      if linearlyOwned && nurseryCheck e.region then
        some (p, h.mutateEntry p idx v)
      else
        some (h.allocCopy e idx v)
    else
      none
private theorem flatHeap_lookup_lt {h : FlatHeap} {p : VecPtr} {e : FlatVecEntry}
    (hl : h.lookup p = some e) : p < h.entries.length := by
  unfold FlatHeap.lookup at hl; (rcases Nat.lt_or_ge p h.entries.length with hlt | hge); . exact hlt
  . rw [List.getElem?_eq_none hge] at hl; cases hl
theorem nurseryCheck_iff_nursery (r : MemRegion) :
    nurseryCheck r = true ↔ r = .nursery := by
  cases r <;> simp
theorem nurseryCheck_non_nursery_false (r : MemRegion) (hne : r ≠ .nursery) :
    nurseryCheck r = false := by
  cases r <;> simp_all
theorem FlatHeap.mutateEntry_lookup_self {h : FlatHeap} {p : VecPtr} {e : FlatVecEntry}
    (hl : h.lookup p = some e) (idx : Nat) (v : UInt64) :
    (h.mutateEntry p idx v).lookup p = some (e.setElem idx v) := by
  have hlt := flatHeap_lookup_lt hl; unfold FlatHeap.mutateEntry; rw [hl]; exact List.getElem?_set_self hlt
theorem FlatHeap.mutateEntry_lookup_ne {h : FlatHeap} {p q : VecPtr}
    (hne : q ≠ p) (idx : Nat) (v : UInt64) :
    (h.mutateEntry p idx v).lookup q = h.lookup q := by
  unfold FlatHeap.mutateEntry
  cases hl : h.lookup p with | none   => rfl | some _ => exact List.getElem?_set_ne (Ne.symm hne)
theorem FlatHeap.allocCopy_lookup_old {h : FlatHeap} {q : VecPtr}
    (hlt : q < h.size) (e : FlatVecEntry) (idx : Nat) (v : UInt64) :
    (h.allocCopy e idx v).2.lookup q = h.lookup q := by
  unfold FlatHeap.allocCopy FlatHeap.lookup; exact List.getElem?_append_left hlt
theorem FlatHeap.allocCopy_lookup_new (h : FlatHeap) (e : FlatVecEntry) (idx : Nat) (v : UInt64) :
    (h.allocCopy e idx v).2.lookup h.size =
      some { kind := e.kind, region := .nursery, elems := e.elems.set idx v } := by
  simp [FlatHeap.allocCopy, FlatHeap.lookup, FlatHeap.size]

/-- In-place FBIP nursery update modifies ONLY slot `idx` of `p`, preserving `kind`, `region`,
    length, and every other slot `j ≠ idx`. -/
theorem fbip_vec_updates_only_idx
    {h : FlatHeap} {p : VecPtr} {e : FlatVecEntry} {idx : Nat} {v : UInt64}
    {p' : VecPtr} {h' : FlatHeap}
    (hl : h.lookup p = some e)
    (hreg : e.region = .nursery)
    (hidx : idx < e.elems.length)
    (hupd : fbipVecUpdate h p true idx v = some (p', h')) :
    p' = p ∧
    ∃ e' : FlatVecEntry,
      h'.lookup p' = some e' ∧
      e'.kind = e.kind ∧
      e'.region = .nursery ∧
      e'.elems.length = e.elems.length ∧
      e'.elems[idx]? = some v ∧
      (∀ j : Nat, j ≠ idx → e'.elems[j]? = e.elems[j]?) := by
  unfold fbipVecUpdate at hupd; rw [hl] at hupd; simp only [hidx, hreg, nurseryCheck, Bool.and_true, reduceIte] at hupd
  cases hupd
  refine ⟨rfl, e.setElem idx v, FlatHeap.mutateEntry_lookup_self hl idx v, rfl, hreg, ?_, ?_, ?_⟩
  (. simp [FlatVecEntry.setElem, List.length_set]); . simp [FlatVecEntry.setElem, List.getElem?_set_self hidx]
  . intro j hj; simp only [FlatVecEntry.setElem]; exact List.getElem?_set_ne (Ne.symm hj)

/-- Non-aliasing preservation: when `p` is in `nursery` and linearly owned (disjoint from all
    other live external roots `roots`), in-place FBIP update modifies ONLY `p` and preserves
    every live root `r ∈ roots` (and in fact every heap entry `q ≠ p`). -/
theorem non_aliasing_preservation
    {h : FlatHeap} {p : VecPtr} {e : FlatVecEntry} {idx : Nat} {v : UInt64}
    (hl : h.lookup p = some e)
    (hreg : e.region = .nursery)
    (hidx : idx < e.elems.length)
    (roots : List VecPtr)
    (hdisj : ∀ r ∈ roots, r ≠ p) :
    fbipVecUpdate h p true idx v = some (p, h.mutateEntry p idx v) ∧
    (∀ r ∈ roots, (h.mutateEntry p idx v).lookup r = h.lookup r) ∧
    (∀ q : VecPtr, q ≠ p → (h.mutateEntry p idx v).lookup q = h.lookup q) := by
  refine .intro ?_ (.intro ?_ ?_); . unfold fbipVecUpdate; rw [hl]; simp [hidx, hreg]
  . intro r hr; exact FlatHeap.mutateEntry_lookup_ne (hdisj r hr) idx v
  . intro q hq; exact FlatHeap.mutateEntry_lookup_ne hq idx v

/-- Observational equivalence with functional copy-on-write: across both the linearly-owned
    nursery fast path and the fallback copy path, `fbipVecUpdate` yields the exact same vector
    entry at its returned pointer AND the exact same heap contents at every live external root
    `r ∈ roots` as `functionalVecUpdate`. -/
theorem fbip_vec_matches_functional_copy
    {h : FlatHeap} {p : VecPtr} {e : FlatVecEntry}
    (linearlyOwned : Bool) {idx : Nat} {v : UInt64}
    (hl : h.lookup p = some e)
    (hidx : idx < e.elems.length)
    (roots : List VecPtr)
    (hlive : ∀ r ∈ roots, r < h.size)
    (hdisj : linearlyOwned = true → ∀ r ∈ roots, r ≠ p) :
    ∃ (p_fbip : VecPtr) (h_fbip : FlatHeap) (p_cow : VecPtr) (h_cow : FlatHeap),
      fbipVecUpdate h p linearlyOwned idx v = some (p_fbip, h_fbip) ∧
      functionalVecUpdate h p idx v = some (p_cow, h_cow) ∧
      (∀ r ∈ roots, h_fbip.lookup r = h_cow.lookup r) ∧
      (e.region = .nursery → h_fbip.lookup p_fbip = h_cow.lookup p_cow) ∧
      (∀ ep ec, h_fbip.lookup p_fbip = some ep → h_cow.lookup p_cow = some ec →
        ep.kind = ec.kind ∧ ep.elems = ec.elems) := by
  by_cases hfast : linearlyOwned = true ∧ e.region = .nursery
  . cases hfast; rename_i hlin hreg; subst hlin
    refine ⟨p, h.mutateEntry p idx v, h.size, (h.allocCopy e idx v).2, ?_, ?_, ?_, ?_, ?_⟩
    (. unfold fbipVecUpdate; rw [hl]; simp [hidx, hreg]); . unfold functionalVecUpdate; rw [hl]; simp [hidx]; rfl
    . intro r hr; have hne : Ne r p := hdisj rfl r hr; rw [FlatHeap.mutateEntry_lookup_ne hne idx v]
      rw [FlatHeap.allocCopy_lookup_old (hlive r hr) e idx v]
    . intro _; rw [FlatHeap.mutateEntry_lookup_self hl idx v]; rw [FlatHeap.allocCopy_lookup_new]; cases e
      simp_all [FlatVecEntry.setElem]
    . intro ep ec hep hec; rw [FlatHeap.mutateEntry_lookup_self hl idx v] at hep
      rw [FlatHeap.allocCopy_lookup_new] at hec; (injection hep with hep'); (injection hec with hec'); subst hep'
      subst hec'; exact .intro rfl rfl
  · have hguard : (linearlyOwned && nurseryCheck e.region) = false := by
      cases linearlyOwned; . rfl
      . have hner : Ne e.region (.nursery) := fun hr => hfast (.intro rfl hr)
        rw [nurseryCheck_non_nursery_false e.region hner]; rfl
    refine ⟨h.size, (h.allocCopy e idx v).2, h.size, (h.allocCopy e idx v).2, ?_, ?_, ?_, ?_, ?_⟩
    . unfold fbipVecUpdate; rw [hl]; simp only [hidx, hguard, Bool.false_eq_true, reduceIte]; rfl
    (. unfold functionalVecUpdate; rw [hl]; simp only [hidx, reduceIte]; rfl); (. intro r _; rfl); . intro _; rfl
    . intro ep ec hep hec; rw [hep] at hec; (injection hec with heq); subst heq; exact .intro rfl rfl

/-- Non-nursery immutability: if `p` is in `oldGen`, `constFrozen`, or `mmapRo`, `nurseryCheck`
    returns `false` and `fbipVecUpdate` falls back to functional copy allocation, NEVER mutating
    any `oldGen`, `constFrozen`, or `mmapRo` entry in the heap. -/
theorem fbip_vec_never_mutates_readonly_or_oldgen
    {h : FlatHeap} {p : VecPtr} (linearlyOwned : Bool) {idx : Nat} {v : UInt64}
    {p' : VecPtr} {h' : FlatHeap}
    (hupd : fbipVecUpdate h p linearlyOwned idx v = some (p', h'))
    {q : VecPtr} {e0 : FlatVecEntry}
    (hlq : h.lookup q = some e0)
    (hnon : e0.region = .oldGen ∨ e0.region = .constFrozen ∨ e0.region = .mmapRo) :
    h'.lookup q = some e0 := by
  unfold fbipVecUpdate at hupd; cases hlp : h.lookup p with
  | none => rw [hlp] at hupd; cases hupd | some ep =>
    rw [hlp] at hupd; by_cases hidx : idx < ep.elems.length
    . by_cases hfast : linearlyOwned = true /\ ep.region = .nursery
      . cases hfast; rename_i hlin hreg; subst hlin
        simp only [hidx, hreg, nurseryCheck, Bool.and_true, reduceIte] at hupd; cases hupd
        (have hne : Ne q p := by grind); rw [FlatHeap.mutateEntry_lookup_ne hne idx v, hlq]
      · have hguard : (linearlyOwned && nurseryCheck ep.region) = false := by
          cases linearlyOwned; . rfl
          . have hner : Ne ep.region (.nursery) := fun hr => hfast (.intro rfl hr)
            rw [nurseryCheck_non_nursery_false ep.region hner]; rfl
        simp only [hidx, hguard, Bool.false_eq_true, reduceIte] at hupd; cases hupd
        have hlt : q < h.size := flatHeap_lookup_lt hlq; change (h.allocCopy ep idx v).2.lookup q = some e0
        rw [FlatHeap.allocCopy_lookup_old hlt ep idx v, hlq]
    . simp only [hidx, reduceIte] at hupd; cases hupd

/-- Flat-vector expression language modeling literal allocations, variables, and external calls. -/
inductive VecExpr where
  | vecLit  : FlatVecKind → List UInt64 → VecExpr
  | var     : String → VecExpr
  | extCall : String → VecExpr → VecExpr
  deriving DecidableEq, Repr

/-- Sound static freshness predicate (`freshVec`): ONLY newly allocated vector literals are
    guaranteed linearly owned; variables and external-call results may alias shared bindings. -/
@[simp] def freshVec : VecExpr → Bool
  | .vecLit _ _  => true
  | .var _       => false
  | .extCall _ _ => false

/-- Buggy rule omitting the `freshVec` external-call / shared-variable ownership check. -/
@[simp] def uncheckedFreshVec : VecExpr → Bool
  | .vecLit _ _  => true
  | .var _       => true
  | .extCall _ _ => true

/-- Operational evaluator for `VecExpr` parameterized by variable bindings and external calls. -/
@[simp] def evalVecExpr (env : String → VecPtr)
    (extSem : String → FlatHeap → VecPtr → VecPtr × FlatHeap)
    (h : FlatHeap) : VecExpr → VecPtr × FlatHeap
  | .vecLit k xs =>
    (h.entries.length, { entries := h.entries ++ [{ kind := k, region := .nursery, elems := xs }] })
  | .var name => (env name, h)
  | .extCall fn arg =>
    let (p, h1) := evalVecExpr env extSem h arg
    extSem fn h1 p

/-- Explicit counterexample proving why omitting the `freshVec` external-call ownership check
    (passing a shared variable) breaks referential transparency:
    with shared aliases `x = y = 0` pointing to `#[10, 20]` in the nursery, passing `x` through
    an external identity call and mutating slot `0` to `99` under `uncheckedFreshVec` clobbers `y`
    in place (`#[99, 20]`), disagreeing with functional copy-on-write (`#[10, 20]`), whereas
    enforcing `freshVec` forces a copy allocation and preserves referential transparency for `y`. -/
theorem fbip_vec_aliased_unsound_counterexample :
    ∃ (h0 : FlatHeap) (env : String → VecPtr)
      (extSem : String → FlatHeap → VecPtr → VecPtr × FlatHeap)
      (e : VecExpr) (idx : Nat) (v : UInt64)
      (p_buggy : VecPtr) (h_buggy : FlatHeap)
      (p_sound : VecPtr) (h_sound : FlatHeap)
      (p_cow : VecPtr) (h_cow : FlatHeap),
      let (p_eval, h_eval) := evalVecExpr env extSem h0 e
      freshVec e = false ∧
      uncheckedFreshVec e = true ∧
      fbipVecUpdate h_eval p_eval (uncheckedFreshVec e) idx v = some (p_buggy, h_buggy) ∧
      fbipVecUpdate h_eval p_eval (freshVec e) idx v = some (p_sound, h_sound) ∧
      functionalVecUpdate h_eval p_eval idx v = some (p_cow, h_cow) ∧
      h_buggy.lookup (env "y") ≠ h_cow.lookup (env "y") ∧
      h_sound.lookup (env "y") = h_cow.lookup (env "y") := by
  let entry0 : FlatVecEntry := { kind := .i64Vec, region := .nursery, elems := [10, 20] }
  let h0 : FlatHeap := { entries := [entry0] }; let env : String -> VecPtr := fun _ => 0
  let extSem : String → FlatHeap → VecPtr → VecPtr × FlatHeap := fun _ h p => (p, h)
  let e : VecExpr := .extCall "id" (.var "x"); let h_buggy : FlatHeap := h0.mutateEntry 0 0 99
  let h_cow : FlatHeap := (h0.allocCopy entry0 0 99).2
  refine ⟨h0, env, extSem, e, 0, 99, 0, h_buggy, 1, h_cow, 1, h_cow,
    rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  decide +kernel

/-! --- Invariant 6b: Separate `consLin`/`vecLin` Tables, AXPY Aliasing & Boxed-Vec Nursery Guard (B-F6) --- -/

/-- Separate linear-ownership analysis tables (`consLin` vs `vecLin`), replacing the old
    single string-prefixed table so cons-linear and vector-linear namespaces are strictly disjoint. -/
structure LinTables where
  consLin : List String
  vecLin  : List String
  deriving DecidableEq, Repr
@[simp] def LinTables.empty : LinTables := { consLin := [], vecLin := [] }
@[simp] def LinTables.markConsLin (t : LinTables) (fn : String) : LinTables :=
  { t with consLin := fn :: t.consLin }
@[simp] def LinTables.markVecLin (t : LinTables) (fn : String) : LinTables :=
  { t with vecLin := fn :: t.vecLin }
@[simp] def LinTables.isConsLin (t : LinTables) (fn : String) : Bool :=
  decide (fn ∈ t.consLin)
@[simp] def LinTables.isVecLin (t : LinTables) (fn : String) : Bool :=
  decide (fn ∈ t.vecLin)

/-- Non-interference between separate `consLin` and `vecLin` tables:
    a function literally named `"__vlin:" ++ fn` in `consLin` NEVER grants `vecLin`
    ownership to `fn`, and marking `fn` in `vecLin` NEVER alters `consLin`! -/
theorem consLin_vecLin_noninterference (t : LinTables) (fn : String) :
    (t.markConsLin ("__vlin:" ++ fn)).isVecLin fn = t.isVecLin fn ∧
    (t.markVecLin fn).isConsLin ("__vlin:" ++ fn) = t.isConsLin ("__vlin:" ++ fn) := by
  exact ⟨rfl, rfl⟩

/-- Counterexample showing why the legacy single shared table with `"__vlin:"` key prefixing
    was unsound: marking a user function named `"__vlin:foo"` as cons-linear falsely grants
    `vecLin` ownership to `"foo"`! -/
theorem legacy_prefixed_lin_table_collision :
    let sharedConsMark : List String := ["__vlin:foo"]
    decide (("__vlin:" ++ "foo") ∈ sharedConsMark) = true ∧
    (LinTables.empty.markConsLin "__vlin:foo").isVecLin "foo" = false := by
  decide +kernel

/-- Faithful 3-arg FBIP `rt_fbip_f64_vec_axpy (a, x, y)` (`src/xa_air_rt_w1_data.aln`):
    takes scalar `a`, source vector `xPtr`, and accumulator vector `yPtr`.
    When `yPtr` is linearly owned (`yLinear = true`, guaranteed disjoint from any other live root
    including any live `xPtr ≠ yPtr`) AND resides in `.nursery`, mutates `yPtr` in-place to
    `y[i] := axpyElem a x[i] y[i]` and returns `yPtr`; otherwise falls back to `rt_b_f64_vec_axpy`,
    allocating a fresh `.nursery` vector and leaving both `xPtr` and `yPtr` untouched. -/
def fbipAxpyUpdate (h : FlatHeap) (axpyElem : UInt64 → UInt64 → UInt64 → UInt64)
    (a : UInt64) (xPtr yPtr : VecPtr) (yLinear : Bool) :
    Option (VecPtr × FlatHeap) :=
  match h.lookup xPtr, h.lookup yPtr with
  | some ex, some ey =>
    if ex.kind == .f64Vec && ey.kind == .f64Vec && ex.elems.length == ey.elems.length then
      let newElems := List.zipWith (fun x y => axpyElem a x y) ex.elems ey.elems
      if yLinear && nurseryCheck ey.region then
        some (yPtr, { entries := h.entries.set yPtr { ey with elems := newElems } })
      else
        let newEntry : FlatVecEntry := { kind := .f64Vec, region := .nursery, elems := newElems }
        some (h.entries.length, { entries := h.entries ++ [newEntry] })
    else
      none
  | _, _ => none

/-- Functional copy-on-write reference `rt_b_f64_vec_axpy (a, x, y)` (always allocates fresh). -/
def functionalAxpyUpdate (h : FlatHeap) (axpyElem : UInt64 → UInt64 → UInt64 → UInt64)
    (a : UInt64) (xPtr yPtr : VecPtr) :
    Option (VecPtr × FlatHeap) :=
  fbipAxpyUpdate h axpyElem a xPtr yPtr false

/-- Faithful 3-arg `rt_fbip_f64_vec_axpy (a, x, y)` preservation & nursery-guard soundness:
    - Whenever `xPtr ≠ yPtr` (or `yLinear = false` or `y` is non-nursery), `xPtr` is strictly
      preserved unchanged in `h'`.
    - Whenever `yLinear = false` or `y` is non-nursery (`oldGen`/`constFrozen`/`mmapRo`),
      `yPtr` is also strictly preserved unchanged in `h'`.
    - The returned vector `p'` always resides in `.nursery` and holds the exact element-wise
      AXPY result `List.zipWith (fun x y => axpyElem a x y) ex.elems ey.elems`. -/
theorem fbip_axpy_preserves_inputs
    {h : FlatHeap} {axpyElem : UInt64 → UInt64 → UInt64 → UInt64} {a : UInt64}
    {xPtr yPtr : VecPtr} {yLinear : Bool} {p' : VecPtr} {h' : FlatHeap}
    {ex ey : FlatVecEntry}
    (hlx : h.lookup xPtr = some ex)
    (hly : h.lookup yPtr = some ey)
    (hupd : fbipAxpyUpdate h axpyElem a xPtr yPtr yLinear = some (p', h')) :
    (xPtr ≠ yPtr → h'.lookup xPtr = some ex) ∧
    ((yLinear = false ∨ ey.region ≠ .nursery) → h'.lookup yPtr = some ey) ∧
    ∃ eres : FlatVecEntry,
      h'.lookup p' = some eres ∧
      eres.kind = .f64Vec ∧
      eres.region = .nursery ∧
      eres.elems = List.zipWith (fun x y => axpyElem a x y) ex.elems ey.elems := by
  unfold fbipAxpyUpdate at hupd; rw [hlx, hly] at hupd; dsimp only at hupd; split at hupd
  . rename_i hshape; (have hyk : ey.kind = .f64Vec := by simp_all); split at hupd
    . rename_i hfast; simp only [Bool.and_eq_true] at hfast; cases hfast; rename_i hlin hnur
      have hreg : ey.region = .nursery := (nurseryCheck_iff_nursery ey.region).mp hnur; cases hupd
      have hltY : yPtr < h.entries.length := flatHeap_lookup_lt hly
      refine ⟨?_, ?_, { ey with elems := List.zipWith (fun x y => axpyElem a x y) ex.elems ey.elems }, ?_, hyk, hreg, rfl⟩
      . intro hxy; unfold FlatHeap.lookup; rw [List.getElem?_set_ne (Ne.symm hxy)]; exact hlx
      . intro hno; (rcases hno with hfl | hnr); (. rw [hlin] at hfl; cases hfl); . exact absurd hreg hnr
      . unfold FlatHeap.lookup; exact List.getElem?_set_self hltY
    . cases hupd; have hltX : xPtr < h.entries.length := flatHeap_lookup_lt hlx
      have hltY : yPtr < h.entries.length := flatHeap_lookup_lt hly
      refine ⟨?_, ?_, { kind := .f64Vec, region := .nursery, elems := List.zipWith (fun x y => axpyElem a x y) ex.elems ey.elems }, ?_, rfl, rfl, rfl⟩
      . intro _; unfold FlatHeap.lookup; rw [List.getElem?_append_left hltX]; exact hlx
      (. intro _; unfold FlatHeap.lookup; rw [List.getElem?_append_left hltY]; exact hly); . simp [FlatHeap.lookup]
  . cases hupd

/-- Observational equivalence of `fbipAxpyUpdate` under linear `vecLin` ownership:
    when `t.isVecLin yVar = true` guarantees `yPtr` is disjoint from every live external root
    `r ∈ roots` (including any live `xPtr ≠ yPtr`), `fbipAxpyUpdate` preserves all live roots
    identically to `functionalAxpyUpdate` and computes the exact same result elements. -/
theorem fbip_axpy_linear_matches_functional
    {t : LinTables} {yVar : String}
    {h : FlatHeap} {axpyElem : UInt64 → UInt64 → UInt64 → UInt64} {a : UInt64}
    {xPtr yPtr : VecPtr} {p_fbip p_cow : VecPtr} {h_fbip h_cow : FlatHeap}
    (roots : List VecPtr)
    (hlive : ∀ r ∈ roots, r < h.size)
    (hdisj : t.isVecLin yVar = true → ∀ r ∈ roots, r ≠ yPtr)
    (hfb : fbipAxpyUpdate h axpyElem a xPtr yPtr (t.isVecLin yVar) = some (p_fbip, h_fbip))
    (hcw : functionalAxpyUpdate h axpyElem a xPtr yPtr = some (p_cow, h_cow)) :
    (∀ r ∈ roots, h_fbip.lookup r = h_cow.lookup r) ∧
    (∀ ef ec, h_fbip.lookup p_fbip = some ef → h_cow.lookup p_cow = some ec →
      ef.kind = ec.kind ∧ ef.elems = ec.elems) := by
  unfold functionalAxpyUpdate at hcw; unfold fbipAxpyUpdate at hfb hcw; cases hlx : h.lookup xPtr with
  | none => rw [hlx] at hfb; cases hfb | some ex =>
    cases hly : h.lookup yPtr with
    | none => rw [hlx, hly] at hfb; cases hfb | some ey =>
      rw [hlx, hly] at hfb hcw; dsimp only at hfb hcw; split at hfb
      . rename_i hshape; simp only [hshape, reduceIte] at hcw; have hyk : ey.kind = .f64Vec := by simp_all
        split at hfb
        . rename_i hfast; simp only [Bool.and_eq_true] at hfast; cases hfast; rename_i hlin _; cases hfb; cases hcw
          have hltY : yPtr < h.entries.length := flatHeap_lookup_lt hly; refine .intro ?_ ?_
          . intro r hr; have hne : Ne r yPtr := hdisj hlin r hr; unfold FlatHeap.lookup
            rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_append_left (hlive r hr)]
          . intro ef ec hef hec; unfold FlatHeap.lookup at hef hec; rw [List.getElem?_set_self hltY] at hef; simp at hec
            (injection hef with hef'); subst hef'; subst hec; exact .intro hyk rfl
        . cases hfb; cases hcw
          exact ⟨fun _ _ => rfl, fun ef ec hef hec => by rw [hef] at hec; cases hec; exact ⟨rfl, rfl⟩⟩
      . cases hfb

/-- Nursery residency predicate for boxed-vector FBIP write-barrier elimination. -/
@[simp] def inNursery (e : FlatVecEntry) : Bool := nurseryCheck e.region

/-- Cross-generational old-to-young pointer edge that would require a GC write barrier. -/
@[simp] def createsOldToYoungEdge (dstRegion childRegion : MemRegion) : Prop :=
  dstRegion ≠ .nursery ∧ childRegion = .nursery

/-- Boxed-vector FBIP nursery-only guard soundness:
    - When `inNursery e = true` and `linearlyOwned = true`, in-place mutation targets a `.nursery`
      vector, so storing ANY child (even a `.nursery` pointer) NEVER creates a missing old-to-young
      write-barrier edge.
    - When `inNursery e = false` (`oldGen` / `constFrozen` / `mmapRo`), `fbipVecUpdate` ALWAYS
      allocates a fresh `.nursery` copy (`p' = h.size`) and leaves the original entry untouched! -/
theorem boxed_vec_fbip_nursery_guard_sound
    {h : FlatHeap} {p : VecPtr} {e : FlatVecEntry} (lin : Bool)
    {idx : Nat} {v : UInt64} {p' : VecPtr} {h' : FlatHeap}
    (hl : h.lookup p = some e)
    (hboxed : e.kind = .boxedVec)
    (hupd : fbipVecUpdate h p lin idx v = some (p', h')) :
    (∃ e', h'.lookup p' = some e' ∧ e'.kind = .boxedVec ∧ e'.region = .nursery ∧
      ∀ childRegion : MemRegion, ¬ createsOldToYoungEdge e'.region childRegion) ∧
    (inNursery e = false → p' = h.size ∧ h'.lookup p = some e) := by
  unfold fbipVecUpdate at hupd; rw [hl] at hupd; by_cases hidx : idx < e.elems.length
  . by_cases hfast : lin = true /\ e.region = .nursery
    . cases hfast; rename_i hT1 hreg; subst hT1; simp only [hidx, hreg, nurseryCheck, Bool.and_true, reduceIte] at hupd
      cases hupd
      refine ⟨⟨e.setElem idx v, FlatHeap.mutateEntry_lookup_self hl idx v, hboxed, hreg, ?_⟩, ?_⟩
      (. intro child hc; exact hc.1 hreg); . intro hnot; simp [inNursery, hreg] at hnot
    · have hguard : (lin && nurseryCheck e.region) = false := by
        cases lin; . rfl
        . have hne : Ne e.region (.nursery) := fun hr => hfast (.intro rfl hr)
          rw [nurseryCheck_non_nursery_false e.region hne]; rfl
      simp only [hidx, hguard, Bool.false_eq_true, reduceIte] at hupd; cases hupd
      have hlt : p < h.size := flatHeap_lookup_lt hl
      refine ⟨⟨{ kind := e.kind, region := .nursery, elems := e.elems.set idx v },
        FlatHeap.allocCopy_lookup_new h e idx v, hboxed, rfl, ?_⟩, ?_⟩
      . intro child hc; exact hc.1 rfl
      . intro _; refine .intro rfl ?_; change (h.allocCopy e idx v).2.lookup p = some e
        rw [FlatHeap.allocCopy_lookup_old hlt e idx v, hl]
  . simp only [hidx, reduceIte] at hupd; cases hupd


/-! ============================================================================
    Invariant 7: AVX2+FMA3 vs SSE2/Scalar Lane-Partition & CPUID/OSXSAVE/XGETBV
    ============================================================================ -/

/-- Exact CPUID / XGETBV feature bitmasks matching `rt_detect_cpu_features` (`src/xa_air_rt*.aln`). -/
abbrev CPUID1_AVX_OSXSAVE_FMA_MASK : Nat := 0x18001000  -- 402657280: AVX (28) | OSXSAVE (27) | FMA3 (12)
abbrev CPUID1_OSXSAVE_BIT          : Nat := 0x08000000  -- bit 27
abbrev CPUID1_AVX_BIT              : Nat := 0x10000000  -- bit 28
abbrev CPUID1_FMA_BIT              : Nat := 0x00001000  -- bit 12
abbrev XCR0_XMM_YMM_MASK           : Nat := 6           -- XMM (bit 1) | YMM (bit 2)
abbrev CPUID7_AVX2_BIT             : Nat := 32          -- bit 5 (AVX2)

/-- Exact CPUID + OSXSAVE + XGETBV(0) feature gate matching `rt_detect_cpu_features`. -/
@[simp] def cpuSupportsAVX2FMA (maxLeaf ecx1 xcr0 ebx7 : Nat) : Bool :=
  decide (maxLeaf ≥ 7) &&
  ((ecx1 &&& CPUID1_AVX_OSXSAVE_FMA_MASK) == CPUID1_AVX_OSXSAVE_FMA_MASK) &&
  ((xcr0 &&& XCR0_XMM_YMM_MASK) == XCR0_XMM_YMM_MASK) &&
  ((ebx7 &&& CPUID7_AVX2_BIT) == CPUID7_AVX2_BIT)

/-- `rt_detect_cpu_features` ONLY enables AVX2+FMA3 when `maxLeaf ≥ 7`, CPUID.1 ECX has
    AVX + OSXSAVE + FMA3, OS `XGETBV(0)` enables both XMM & YMM state (`xcr0 &&& 6 = 6`),
    and CPUID.7 EBX has AVX2 (`ebx7 &&& 32 = 32`). -/
theorem avx2_requires_osxsave_and_xgetbv_ymm
    (maxLeaf ecx1 xcr0 ebx7 : Nat)
    (hok : cpuSupportsAVX2FMA maxLeaf ecx1 xcr0 ebx7 = true) :
    maxLeaf ≥ 7 ∧
    (ecx1 &&& CPUID1_AVX_OSXSAVE_FMA_MASK) = CPUID1_AVX_OSXSAVE_FMA_MASK ∧
    (xcr0 &&& XCR0_XMM_YMM_MASK) = XCR0_XMM_YMM_MASK ∧
    (ebx7 &&& CPUID7_AVX2_BIT) = CPUID7_AVX2_BIT := by
  simp only [cpuSupportsAVX2FMA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

/-- Negative CPUID/OSXSAVE/XGETBV rejection checks: missing OSXSAVE, disabled YMM state in XCR0,
    missing FMA3, missing AVX2, or insufficient `maxLeaf` ALL force safe SSE2 fallback (`false`). -/
theorem avx2_rejects_missing_osxsave_or_xcr0_ymm :
    cpuSupportsAVX2FMA 6  0x18001000 6 32 = false ∧
    cpuSupportsAVX2FMA 7  0x10001000 6 32 = false ∧
    cpuSupportsAVX2FMA 7  0x18000000 6 32 = false ∧
    cpuSupportsAVX2FMA 7  0x18001000 2 32 = false ∧
    cpuSupportsAVX2FMA 7  0x18001000 6 0  = false ∧
    cpuSupportsAVX2FMA 7  0x18001000 6 32 = true := by
  decide +kernel

/-- 4-wide AVX2 main loop index emitter: `[0, 1, 2, 3, ..., 4*k - 1]`. -/
def avx2MainIndices : Nat → List Nat
  | 0     => []
  | k + 1 => avx2MainIndices k ++ [4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3]

/-- 2-wide SSE2 tail index emitter starting at `base = 4 * (n / 4)`. -/
@[simp] def sse2TailIndices (base rem : Nat) : List Nat :=
  if rem ≥ 2 then [base, base + 1] else []

/-- 1-wide scalar tail index emitter after the 4-wide AVX2 and 2-wide SSE2 loops. -/
@[simp] def scalarTailIndices (base rem : Nat) : List Nat :=
  if rem % 2 == 1 then [base + (if rem ≥ 2 then 2 else 0)] else []

/-- Complete 4-wide AVX2 + 2-wide SSE2 + 1-wide scalar lane-index partition for length `n`. -/
def avx2PartitionIndices (n : Nat) : List Nat :=
  let base := 4 * (n / 4)
  let rem  := n % 4
  avx2MainIndices (n / 4) ++ sse2TailIndices base rem ++ scalarTailIndices base rem
private theorem avx2MainIndices_eq_range (k : Nat) : avx2MainIndices k = List.range (4 * k) := by
  induction k with
  | zero => rfl | succ m ih =>
    unfold avx2MainIndices; rw [ih]; have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4, List.range_succ, List.range_succ, List.range_succ, List.range_succ]; simp [List.append_assoc]

/-- Universal exact lane-partition theorem: for EVERY vector length `n : Nat`,
    the 4-wide AVX2 loop + 2-wide SSE2 tail + 1-wide scalar tail visits the EXACT
    index sequence `List.range n` — zero out-of-bounds, zero missed lanes, zero duplicates! -/
theorem avx2_partition_exact_forall_n (n : Nat) :
    avx2PartitionIndices n = List.range n := by
  unfold avx2PartitionIndices; dsimp only; rw [avx2MainIndices_eq_range]
  (have hrem : n % 4 = 0 \/ n % 4 = 1 \/ n % 4 = 2 \/ n % 4 = 3 := by omega); generalize hq : n / 4 = q
  (rcases hrem with hr | hr | hr | hr); . (have hn : n = 4 * q := by omega); rw [hr, hn]; simp
  . (have hn : n = 4 * q + 1 := by omega); rw [hr, hn, List.range_succ]; simp
  . (have hn : n = 4 * q + 2 := by omega); rw [hr, hn, List.range_succ, List.range_succ]; simp [List.append_assoc]
  . (have hn : n = 4 * q + 3 := by omega); rw [hr, hn, List.range_succ, List.range_succ, List.range_succ]
    simp [List.append_assoc]

/-- Lane-wise scalar map over `[0, ..., n - 1]`. -/
def scalarMap {α : Type} (f : Nat → α) (n : Nat) : List α :=
  (List.range n).map f

/-- Lane-wise 4-wide AVX2 + 2-wide SSE2 + 1-wide scalar partitioned map. -/
def avx2Map {α : Type} (f : Nat → α) (n : Nat) : List α :=
  (avx2PartitionIndices n).map f

/-- Lane-wise equivalence: 4-wide AVX2 + 2-wide SSE2 + 1-wide scalar partitioning of ANY fixed
    elementwise lane operator `f` produces a bit-exact array equal to the scalar loop for EVERY
    length `n : Nat`.
    For `axpy`, this establishes bit-exactness between 4-wide AVX2+FMA3 (`vfmadd231pd`), 2-wide
    SSE2+FMA3, and 1-wide scalar FMA3 (`vfmadd231sd`). Note: IEEE-754 single-rounded FMA3 differs
    from double-rounded SSE2 `mulpd + addpd` fallback by ≤ 0.5 ULP on non-exact inputs. -/
theorem avx2_map_eq_scalar {α : Type} (f : Nat → α) (n : Nat) :
    avx2Map f n = scalarMap f n := by
  unfold avx2Map scalarMap; rw [avx2_partition_exact_forall_n n]

/-- Chunked 4-wide AVX2 + 2-wide SSE2 + 1-wide scalar binary vector kernel (`add`/`mul`/`axpy`). -/
def avx2ZipWith {α β γ : Type} (op : α → β → γ) : List α → List β → List γ
  | a0 :: a1 :: a2 :: a3 :: as, b0 :: b1 :: b2 :: b3 :: bs =>
      op a0 b0 :: op a1 b1 :: op a2 b2 :: op a3 b3 :: avx2ZipWith op as bs
  | a0 :: a1 :: as, b0 :: b1 :: bs =>
      op a0 b0 :: op a1 b1 :: avx2ZipWith op as bs
  | a0 :: as, b0 :: bs =>
      op a0 b0 :: avx2ZipWith op as bs
  | _, _ => []

/-- Direct chunked equivalence: 4-wide AVX2 + 2-wide SSE2 + 1-wide scalar `avx2ZipWith` is
    bit-for-bit identical to scalar `List.zipWith` for ANY fixed elementwise operator `op`
    (in particular bit-exact for IEEE-754 `add`/`mul` and between AVX2+FMA3 `vfmadd231pd` and
    scalar FMA3 `vfmadd231sd`; IEEE-754 single-rounded FMA3 differs from double-rounded SSE2
    `mulpd + addpd` by ≤ 0.5 ULP on non-exact floating-point inputs). -/
theorem avx2_zipWith_eq_scalar {α β γ : Type} (op : α → β → γ)
    (xs : List α) (ys : List β) :
    avx2ZipWith op xs ys = List.zipWith op xs ys := by
  unfold avx2ZipWith; split; . simp only [List.zipWith_cons_cons]; rw [avx2_zipWith_eq_scalar op]
  . simp only [List.zipWith_cons_cons]; rw [avx2_zipWith_eq_scalar op]
  . simp only [List.zipWith_cons_cons]; rw [avx2_zipWith_eq_scalar op]
  . rename_i h4; cases xs with
    | nil => rfl | cons a as => cases ys with | nil => rfl | cons b bs => exact False.elim (h4 a as b bs rfl rfl)

/-- Exact algebraic equivalence of 4+2+1 AVX2-partitioned AXPY (`a * x + y`) over exact `Int`
    against scalar `List.zipWith (fun x y => Int.add (Int.mul a x) y)` (no rounding discrepancy). -/
theorem avx2_axpy_int_exact (a : Int) (xs ys : List Int) :
    avx2ZipWith (fun x y => a * x + y) xs ys =
      List.zipWith (fun x y => Int.add (Int.mul a x) y) xs ys :=
  avx2_zipWith_eq_scalar (fun x y => a * x + y) xs ys


/-! ============================================================================
    Invariant 8: Defense-in-Depth Runtime `--caps` Bitmask (`gs:[496]`) &
                 Stack Red-Zone Guard (`gs:[504]`)
    ============================================================================ -/

/-- Exact TLS `gs:[320]` (`sbMode`) values in `src/xa_air_rt*.aln`:
    `0` = normal host execution, `2` = `xa-jit-sandbox`, `3` = host `xa-try`. -/
abbrev SB_MODE_NORMAL  : Nat := 0
abbrev SB_MODE_SANDBOX : Nat := 2
abbrev SB_MODE_TRY     : Nat := 3

/-- Host-only operations unconditionally denied inside `xa-jit-sandbox` (`sbMode = 2`)
    regardless of `capMask` (`node-listen`, `node-connect`, `unix-*`, `xa-jit-call`). -/
inductive SandboxHostOnlyOp where
  | nodeListen | nodeConnect | unixListen | unixAccept | unixConnect
  | unixReadLine | unixWrite | unixClose | xaJitCall
  deriving DecidableEq, Repr

/-- Exact runtime capability bitmask check matching `rt_sb_chk_cap` (`gs:[320]` & `gs:[496]`):
    - Only sandbox mode (`sbMode == 2`) enforces `capMask`; normal host (`sbMode == 0`) and
      host `xa-try` (`sbMode == 3`) are unrestricted.
    - In sandbox mode (`sbMode == 2`), EVERY required nonzero capability bitmask `reqBit` MUST
      be present in `capMask` (`(capMask &&& reqBit) == reqBit`). -/
@[simp] def rtCapAllowed (sbMode capMask reqBit : Nat) : Bool :=
  if sbMode == SB_MODE_SANDBOX then
    decide (reqBit > 0) && ((capMask &&& reqBit) == reqBit)
  else
    true

/-- Unconditional sandbox-deny predicate for `SandboxHostOnlyOp`: whenever `sbMode == 2`,
    host-only networking/IPC/JIT-call ops are unconditionally blocked regardless of `capMask`. -/
@[simp] def rtSandboxOpAllowed (sbMode _capMask : Nat) (_op : SandboxHostOnlyOp) : Bool :=
  !(sbMode == SB_MODE_SANDBOX)

/-- Host mode (`sbMode = 0`) leaves host capability dispatch unrestricted. -/
theorem host_mode_unrestricted (capMask reqBit : Nat) :
    rtCapAllowed SB_MODE_NORMAL capMask reqBit = true := by
  rfl

/-- Host `xa-try` mode (`sbMode = 3`) is distinct from sandbox mode (`2`) and leaves host
    capability dispatch unrestricted. -/
theorem try_mode_unrestricted (capMask reqBit : Nat) :
    rtCapAllowed SB_MODE_TRY capMask reqBit = true := by
  rfl

/-- Sandbox runtime capability enforcement: in sandbox mode (`sbMode = 2`), whenever `reqBit`
    is not granted in `capMask` (`(capMask &&& reqBit) ≠ reqBit`), `rtCapAllowed` MUST reject (`false`). -/
theorem sandbox_runtime_cap_blocks_ungranted (capMask reqBit : Nat)
    (hun : (capMask &&& reqBit) ≠ reqBit) :
    rtCapAllowed SB_MODE_SANDBOX capMask reqBit = false := by
  unfold rtCapAllowed; have hne : ((capMask &&& reqBit) == reqBit) = false := beq_false_of_ne hun; simp [hne]

/-- Zero capability mask (`--caps none`, `capMask = 0`) blocks EVERY capability request in sandbox mode (`2`). -/
theorem sandbox_cap_zero_blocks_all (reqBit : Nat) :
    rtCapAllowed SB_MODE_SANDBOX 0 reqBit = false := by
  unfold rtCapAllowed; by_cases hpos : reqBit > 0; (. simp [hpos, Nat.zero_and]; omega); . simp [hpos]

/-- In sandbox mode (`sbMode = 2`), host-only operations (`node-listen`, `node-connect`, `unix-*`,
    `xa-jit-call`) are unconditionally denied for ALL capability bitmasks `capMask`! -/
theorem sandbox_unconditionally_denies_host_only_ops (capMask : Nat) (op : SandboxHostOnlyOp) :
    rtSandboxOpAllowed SB_MODE_SANDBOX capMask op = false := by
  rfl

/-- Stack red-zone guard matching TLS `gs:[504]` (`stack_floor`, x86-64 `cmp rsp, floor; jbe`):
    when `floor = 0` (guard disabled), always safe; when `floor > 0`, execution may continue
    ONLY while `rsp > floor` (trapping BEFORE crossing into the red zone `rsp ≤ floor`). -/
@[simp] def stackGuardSafe (floor rsp : Nat) : Bool :=
  if floor == 0 then true else decide (rsp > floor)

/-- Exact 64-bit unsigned machine-word stack red-zone guard matching x86-64 `cmp rsp, floor; jbe`. -/
@[simp] def stackGuardSafeU64 (floor rsp : UInt64) : Bool :=
  if floor == 0 then true else decide (rsp > floor)

/-- Non-underflowing signed `Int` stack guard (avoids `Nat` truncating subtraction when `frameBytes > rsp`). -/
@[simp] def stackGuardSafeInt (floor rsp : Int) : Bool :=
  if floor ≤ 0 then true else decide (rsp > floor)

/-- Stack red-zone guard traps (`= false`) strictly before stack overflow whenever `floor > 0`
    and `rsp ≤ floor`. -/
theorem stack_guard_traps_before_overflow (floor rsp : Nat)
    (hact : floor > 0) (hovf : rsp ≤ floor) :
    stackGuardSafe floor rsp = false := by
  unfold stackGuardSafe; have hf : (floor == 0) = false := beq_false_of_ne (by omega)
  (have hng : Not (rsp > floor) := by omega); simp [hf, hng]

/-- When `rsp > floor`, the stack guard permits execution (`= true`). -/
theorem stack_guard_allows_headroom (floor rsp : Nat) (hroom : rsp > floor) :
    stackGuardSafe floor rsp = true := by
  unfold stackGuardSafe; split; (. rfl); . simp [hroom]

/-- Any prologue frame allocation of `frameBytes` that would push `rsp` to or below `floor`
    is caught and trapped immediately by `stackGuardSafe`. -/
theorem stack_frame_push_traps_at_redzone (floor rsp frameBytes : Nat)
    (hact : floor > 0) (hnext : rsp - frameBytes ≤ floor) :
    stackGuardSafe floor (rsp - frameBytes) = false :=
  stack_guard_traps_before_overflow floor (rsp - frameBytes) hact hnext

/-- Exact 64-bit unsigned word variant (`cmp rsp, floor; jbe`): traps whenever `floor ≠ 0` and `rsp ≤ floor`. -/
theorem stack_guard_u64_traps_at_or_below_floor (floor rsp : UInt64)
    (hact : floor ≠ 0) (hovf : rsp ≤ floor) :
    stackGuardSafeU64 floor rsp = false := by
  unfold stackGuardSafeU64; have hf : (floor == 0) = false := beq_false_of_ne hact
  (have hng : Not (rsp > floor) := by simp_all); simp [hf, hng]

/-- Non-underflowing `Int` stack-frame-push guard: even when `frameBytes > rsp` (where `Nat`
    subtraction would saturate to `0`), exact `Int` subtraction `rsp - frameBytes ≤ floor`
    is guaranteed to trap (`= false`) whenever `floor > 0`. -/
theorem stack_guard_int_traps_without_underflow (floor rsp frameBytes : Int)
    (hact : floor > 0) (hnext : rsp - frameBytes ≤ floor) :
    stackGuardSafeInt floor (rsp - frameBytes) = false := by
  unfold stackGuardSafeInt; have h1 : Not (floor <= 0) := by omega
  (have h2 : Not (rsp - frameBytes > floor) := by omega); simp [h1, h2]


/-! ============================================================================
    INVARIANT 7: HAMT FBIP Linear-Ownership & Nursery-Guard Soundness
    Models `rt_fbip_map_put` / `rt_fbip_hnode_put` (`src/xa_air_rt_w1_data.aln`) and
    the `-O2` linear map analysis `xa-o2-mlin-*` / `xa-fp-can-seed-p`
    (`src/xa_comp_o2.aln`, `src/xa_comp_traits.aln`, `src/xa_air_lower.aln`).
    Every object kind (`MAP` wrapper, `HNODE`, leaf `(k . v)` cons cell) carries
    its own `MemRegion`; in-place mutation occurs ONLY when linearly owned AND
    `nurseryCheck` holds AFTER any intervening allocating call / minor GC.
    ============================================================================ -/

abbrev HPtr := Nat

structure HamtLeafObj where
  region : MemRegion
  key    : Nat
  val    : Nat
  deriving DecidableEq, Repr

structure HamtNodeObj where
  region : MemRegion
  slots  : List (Nat × HPtr)
  deriving DecidableEq, Repr

structure HamtMapObj where
  region : MemRegion
  count  : Nat
  root   : Option HPtr
  deriving DecidableEq, Repr

structure HamtHeap where
  maps   : List HamtMapObj
  nodes  : List HamtNodeObj
  leaves : List HamtLeafObj
  deriving DecidableEq, Repr
@[simp] def slotLookup (slots : List (Nat × HPtr)) (k : Nat) : Option HPtr :=
  match slots with
  | [] => none
  | (k0, lp) :: rest => if k0 == k then some lp else slotLookup rest k
@[simp] def slotReplace (slots : List (Nat × HPtr)) (k : Nat) (lpNew : HPtr) : List (Nat × HPtr) :=
  match slots with
  | [] => []
  | (k0, lp) :: rest =>
    if k0 == k then (k0, lpNew) :: rest else (k0, lp) :: slotReplace rest k lpNew
@[simp] def slotInsert (slots : List (Nat × HPtr)) (k : Nat) (lpNew : HPtr) : List (Nat × HPtr) :=
  (k, lpNew) :: slots
def HamtHeap.getMap (h : HamtHeap) (mp : HPtr) : Option HamtMapObj := h.maps[mp]?
def HamtHeap.getNode (h : HamtHeap) (np : HPtr) : Option HamtNodeObj := h.nodes[np]?
def HamtHeap.getLeaf (h : HamtHeap) (lp : HPtr) : Option HamtLeafObj := h.leaves[lp]?
def HamtHeap.allocLeaf (h : HamtHeap) (k v : Nat) : HPtr × HamtHeap :=
  (h.leaves.length, { h with leaves := h.leaves ++ [{ region := .nursery, key := k, val := v }] })
def HamtHeap.mutateLeaf (h : HamtHeap) (lp : HPtr) (v : Nat) : HamtHeap :=
  match h.leaves[lp]? with
  | none => h
  | some lf => { h with leaves := h.leaves.set lp { lf with val := v } }
def HamtHeap.allocNode (h : HamtHeap) (slots : List (Nat × HPtr)) : HPtr × HamtHeap :=
  (h.nodes.length, { h with nodes := h.nodes ++ [{ region := .nursery, slots := slots }] })
def HamtHeap.mutateNode (h : HamtHeap) (np : HPtr) (slots : List (Nat × HPtr)) : HamtHeap :=
  match h.nodes[np]? with
  | none => h
  | some nd => { h with nodes := h.nodes.set np { nd with slots := slots } }
def HamtHeap.allocMap (h : HamtHeap) (cnt : Nat) (rt : Option HPtr) : HPtr × HamtHeap :=
  (h.maps.length, { h with maps := h.maps ++ [{ region := .nursery, count := cnt, root := rt }] })
def HamtHeap.mutateMap (h : HamtHeap) (mp : HPtr) (cnt : Nat) (rt : Option HPtr) : HamtHeap :=
  match h.maps[mp]? with
  | none => h
  | some m => { h with maps := h.maps.set mp { m with count := cnt, root := rt } }

/-- Logical key-value lookup on a HAMT map pointer in `h`. -/
def hamtGet (h : HamtHeap) (mp : HPtr) (k : Nat) : Option Nat :=
  match h.getMap mp with
  | none => none
  | some m =>
    match m.root with
    | none => none
    | some np =>
      match h.getNode np with
      | none => none
      | some nd =>
        match slotLookup nd.slots k with
        | none => none
        | some lp =>
          match h.getLeaf lp with
          | none => none
          | some lf => some lf.val

/-- Minor GC promotion: promotes every `.nursery` object to `.oldGen`, leaving
    `.oldGen`, `.constFrozen`, and `.mmapRo` objects untouched and preserving all pointers. -/
@[simp] def promoteRegion : MemRegion → MemRegion
  | .nursery     => .oldGen
  | .oldGen      => .oldGen
  | .constFrozen => .constFrozen
  | .mmapRo      => .mmapRo
def gcPromote (h : HamtHeap) : HamtHeap :=
  { maps   := h.maps.map (fun m => { m with region := promoteRegion m.region }),
    nodes  := h.nodes.map (fun nd => { nd with region := promoteRegion nd.region }),
    leaves := h.leaves.map (fun lf => { lf with region := promoteRegion lf.region }) }

/-- Finish a HAMT map-wrapper update after `newRoot` has been computed (and possibly after an
    intervening minor GC). Mutates `mp` in place iff `lin && nurseryCheck m.region`; otherwise
    allocates a fresh `MAP` wrapper in `.nursery`. -/
def finishMapUpdate (h : HamtHeap) (mp : HPtr) (lin : Bool) (newCnt : Nat) (newRoot : HPtr) :
    Option (HPtr × HamtHeap) :=
  match h.getMap mp with
  | none => none
  | some m =>
    if lin && nurseryCheck m.region then
      some (mp, h.mutateMap mp newCnt (some newRoot))
    else
      some (h.allocMap newCnt (some newRoot))

/-- Finish a HAMT node slot replacement after `newLp` has been allocated (and possibly after an
    intervening minor GC). Mutates `np` in place iff `lin && nurseryCheck nd.region`; otherwise
    allocates a copy-on-write node (`rt_hnode_replace`) in `.nursery`. -/
def finishNodeReplace (h : HamtHeap) (np : HPtr) (lin : Bool) (k : Nat) (newLp : HPtr) :
    Option (HPtr × HamtHeap) :=
  match h.getNode np with
  | none => none
  | some nd =>
    let newSlots := slotReplace nd.slots k newLp
    if lin && nurseryCheck nd.region then
      some (np, h.mutateNode np newSlots)
    else
      some (h.allocNode newSlots)

/-- Guarded HAMT FBIP update (`rt_fbip_map_put` + `rt_fbip_hnode_put`).
    When `lin = false`, every step falls back to pure copy-on-write `persistentMapPut`. -/
def fbipMapPut (h : HamtHeap) (mp : HPtr) (lin : Bool) (k v : Nat) :
    Option (HPtr × HamtHeap) :=
  match h.getMap mp with
  | none => none
  | some m =>
    match m.root with
    | none =>
      let (lp, h1) := h.allocLeaf k v
      let (np, h2) := h1.allocNode [(k, lp)]
      finishMapUpdate h2 mp lin (m.count + 1) np
    | some np =>
      match h.getNode np with
      | none => none
      | some nd =>
        match slotLookup nd.slots k with
        | none =>
          let (lp, h1) := h.allocLeaf k v
          let (np', h2) := h1.allocNode (slotInsert nd.slots k lp)
          finishMapUpdate h2 mp lin (m.count + 1) np'
        | some lp =>
          match h.getLeaf lp with
          | none => none
          | some lf =>
            if lf.val == v then
              some (mp, h)
            else if lin && nurseryCheck lf.region then
              some (mp, h.mutateLeaf lp v)
            else
              let (lp', h1) := h.allocLeaf k v
              match finishNodeReplace h1 np lin k lp' with
              | none => none
              | some (np', h2) =>
                if np' == np then some (mp, h2)
                else finishMapUpdate h2 mp lin m.count np'

/-- Pure persistent copy-on-write HAMT update (`rt_b_map_put`) is `fbipMapPut` with `lin = false`. -/
abbrev persistentMapPut (h : HamtHeap) (mp : HPtr) (k v : Nat) : Option (HPtr × HamtHeap) :=
  fbipMapPut h mp false k v

/-- Well-formedness of a map pointer's internal slot indices. -/
def MapWf (h : HamtHeap) (mp : HPtr) : Prop :=
  ∃ m, h.getMap mp = some m ∧
    (∀ np, m.root = some np →
      ∃ nd, h.getNode np = some nd ∧
        (∀ k lp, slotLookup nd.slots k = some lp →
          ∃ lf, h.getLeaf lp = some lf))

/-- Disjointness predicate for linear ownership: external map `q` shares no `MAP` wrapper,
    no `HNODE`, and no leaf pointer with map `p`. -/
def HamtDisjoint (h : HamtHeap) (p q : HPtr) : Prop :=
  q ≠ p ∧
  ∀ mp mq, h.getMap p = some mp → h.getMap q = some mq →
    (∀ np nq, mp.root = some np → mq.root = some nq →
      nq ≠ np ∧
      ∀ ndp ndq, h.getNode np = some ndp → h.getNode nq = some ndq →
        ∀ kp kq lpp lpq, slotLookup ndp.slots kp = some lpp →
          slotLookup ndq.slots kq = some lpq → lpq ≠ lpp)
private theorem list_getElem?_lt {α : Type} {xs : List α} {i : Nat} {a : α}
    (hl : xs[i]? = some a) : i < xs.length := by
  (rcases Nat.lt_or_ge i xs.length with hlt | hge); (. exact hlt); . rw [List.getElem?_eq_none hge] at hl; cases hl
private theorem getMap_lt {h : HamtHeap} {mp : HPtr} {m : HamtMapObj}
    (hm : h.getMap mp = some m) : mp < h.maps.length := list_getElem?_lt hm
private theorem getNode_lt {h : HamtHeap} {np : HPtr} {nd : HamtNodeObj}
    (hnd : h.getNode np = some nd) : np < h.nodes.length := list_getElem?_lt hnd
private theorem getLeaf_lt {h : HamtHeap} {lp : HPtr} {lf : HamtLeafObj}
    (hlf : h.getLeaf lp = some lf) : lp < h.leaves.length := list_getElem?_lt hlf
private theorem allocLeaf_getMap (h : HamtHeap) (k v q : Nat) :
    (h.allocLeaf k v).2.getMap q = h.getMap q := rfl
private theorem allocLeaf_getNode (h : HamtHeap) (k v q : Nat) :
    (h.allocLeaf k v).2.getNode q = h.getNode q := rfl
private theorem allocLeaf_getLeaf_self (h : HamtHeap) (k v : Nat) :
    (h.allocLeaf k v).2.getLeaf (h.allocLeaf k v).1 = some { region := .nursery, key := k, val := v } := by
  simp [HamtHeap.allocLeaf, HamtHeap.getLeaf]
private theorem allocLeaf_getLeaf_old {h : HamtHeap} {q : HPtr} (hlt : q < h.leaves.length) (k v : Nat) :
    (h.allocLeaf k v).2.getLeaf q = h.getLeaf q := by
  simp only [HamtHeap.allocLeaf, HamtHeap.getLeaf]; exact List.getElem?_append_left hlt
private theorem mutateLeaf_getMap {h : HamtHeap} {lp : HPtr} {lf : HamtLeafObj}
    (hlf : h.getLeaf lp = some lf) (v q : Nat) :
    (h.mutateLeaf lp v).getMap q = h.getMap q := by
  unfold HamtHeap.mutateLeaf; rw [show h.leaves[lp]? = some lf from hlf]; rfl
private theorem mutateLeaf_getNode {h : HamtHeap} {lp : HPtr} {lf : HamtLeafObj}
    (hlf : h.getLeaf lp = some lf) (v q : Nat) :
    (h.mutateLeaf lp v).getNode q = h.getNode q := by
  unfold HamtHeap.mutateLeaf; rw [show h.leaves[lp]? = some lf from hlf]; rfl
private theorem mutateLeaf_getLeaf_self {h : HamtHeap} {lp : HPtr} {lf : HamtLeafObj}
    (hlf : h.getLeaf lp = some lf) (v : Nat) :
    (h.mutateLeaf lp v).getLeaf lp = some { lf with val := v } := by
  have hlt := getLeaf_lt hlf; unfold HamtHeap.mutateLeaf HamtHeap.getLeaf; rw [show h.leaves[lp]? = some lf from hlf]
  exact List.getElem?_set_self hlt
private theorem mutateLeaf_getLeaf_ne {h : HamtHeap} {lp q : HPtr} (hne : q ≠ lp) (v : Nat) :
    (h.mutateLeaf lp v).getLeaf q = h.getLeaf q := by
  unfold HamtHeap.mutateLeaf HamtHeap.getLeaf
  cases h.leaves[lp]? with | none => rfl | some _ => exact List.getElem?_set_ne (Ne.symm hne)
private theorem allocNode_getMap (h : HamtHeap) (slots : List (Nat × HPtr)) (q : Nat) :
    (h.allocNode slots).2.getMap q = h.getMap q := rfl
private theorem allocNode_getLeaf (h : HamtHeap) (slots : List (Nat × HPtr)) (q : Nat) :
    (h.allocNode slots).2.getLeaf q = h.getLeaf q := rfl
private theorem allocNode_getNode_self (h : HamtHeap) (slots : List (Nat × HPtr)) :
    (h.allocNode slots).2.getNode (h.allocNode slots).1 = some { region := .nursery, slots := slots } := by
  simp [HamtHeap.allocNode, HamtHeap.getNode]
private theorem allocNode_getNode_old {h : HamtHeap} {q : HPtr} (hlt : q < h.nodes.length) (slots : List (Nat × HPtr)) :
    (h.allocNode slots).2.getNode q = h.getNode q := by
  simp only [HamtHeap.allocNode, HamtHeap.getNode]; exact List.getElem?_append_left hlt
private theorem mutateNode_getMap {h : HamtHeap} {np : HPtr} {nd : HamtNodeObj}
    (hnd : h.getNode np = some nd) (slots : List (Nat × HPtr)) (q : Nat) :
    (h.mutateNode np slots).getMap q = h.getMap q := by
  unfold HamtHeap.mutateNode; rw [show h.nodes[np]? = some nd from hnd]; rfl
private theorem mutateNode_getLeaf {h : HamtHeap} {np : HPtr} {nd : HamtNodeObj}
    (hnd : h.getNode np = some nd) (slots : List (Nat × HPtr)) (q : Nat) :
    (h.mutateNode np slots).getLeaf q = h.getLeaf q := by
  unfold HamtHeap.mutateNode; rw [show h.nodes[np]? = some nd from hnd]; rfl
private theorem mutateNode_getNode_self {h : HamtHeap} {np : HPtr} {nd : HamtNodeObj}
    (hnd : h.getNode np = some nd) (slots : List (Nat × HPtr)) :
    (h.mutateNode np slots).getNode np = some { nd with slots := slots } := by
  have hlt := getNode_lt hnd; unfold HamtHeap.mutateNode HamtHeap.getNode; rw [show h.nodes[np]? = some nd from hnd]
  exact List.getElem?_set_self hlt
private theorem mutateNode_getNode_ne {h : HamtHeap} {np q : HPtr} (hne : q ≠ np) (slots : List (Nat × HPtr)) :
    (h.mutateNode np slots).getNode q = h.getNode q := by
  unfold HamtHeap.mutateNode HamtHeap.getNode
  cases h.nodes[np]? with | none => rfl | some _ => exact List.getElem?_set_ne (Ne.symm hne)
private theorem allocMap_getNode (h : HamtHeap) (cnt : Nat) (rt : Option HPtr) (q : Nat) :
    (h.allocMap cnt rt).2.getNode q = h.getNode q := rfl
private theorem allocMap_getLeaf (h : HamtHeap) (cnt : Nat) (rt : Option HPtr) (q : Nat) :
    (h.allocMap cnt rt).2.getLeaf q = h.getLeaf q := rfl
private theorem allocMap_getMap_self (h : HamtHeap) (cnt : Nat) (rt : Option HPtr) :
    (h.allocMap cnt rt).2.getMap (h.allocMap cnt rt).1 = some { region := .nursery, count := cnt, root := rt } := by
  simp [HamtHeap.allocMap, HamtHeap.getMap]
private theorem allocMap_getMap_old {h : HamtHeap} {q : HPtr} (hlt : q < h.maps.length) (cnt : Nat) (rt : Option HPtr) :
    (h.allocMap cnt rt).2.getMap q = h.getMap q := by
  simp only [HamtHeap.allocMap, HamtHeap.getMap]; exact List.getElem?_append_left hlt
private theorem mutateMap_getNode {h : HamtHeap} {mp : HPtr} {m : HamtMapObj}
    (hm : h.getMap mp = some m) (cnt : Nat) (rt : Option HPtr) (q : Nat) :
    (h.mutateMap mp cnt rt).getNode q = h.getNode q := by
  unfold HamtHeap.mutateMap; rw [show h.maps[mp]? = some m from hm]; rfl
private theorem mutateMap_getLeaf {h : HamtHeap} {mp : HPtr} {m : HamtMapObj}
    (hm : h.getMap mp = some m) (cnt : Nat) (rt : Option HPtr) (q : Nat) :
    (h.mutateMap mp cnt rt).getLeaf q = h.getLeaf q := by
  unfold HamtHeap.mutateMap; rw [show h.maps[mp]? = some m from hm]; rfl
private theorem mutateMap_getMap_self {h : HamtHeap} {mp : HPtr} {m : HamtMapObj}
    (hm : h.getMap mp = some m) (cnt : Nat) (rt : Option HPtr) :
    (h.mutateMap mp cnt rt).getMap mp = some { m with count := cnt, root := rt } := by
  have hlt := getMap_lt hm; unfold HamtHeap.mutateMap HamtHeap.getMap; rw [show h.maps[mp]? = some m from hm]
  exact List.getElem?_set_self hlt
private theorem mutateMap_getMap_ne {h : HamtHeap} {mp q : HPtr} (hne : q ≠ mp) (cnt : Nat) (rt : Option HPtr) :
    (h.mutateMap mp cnt rt).getMap q = h.getMap q := by
  unfold HamtHeap.mutateMap HamtHeap.getMap
  cases h.maps[mp]? with | none => rfl | some _ => exact List.getElem?_set_ne (Ne.symm hne)
private theorem slotLookup_replace_self {slots : List (Nat × HPtr)} {k lp lp' : Nat}
    (hs : slotLookup slots k = some lp) :
    slotLookup (slotReplace slots k lp') k = some lp' := by
  induction slots with
  | nil => simp at hs | cons hd tl ih =>
    cases hd; rename_i k0 l0; cases heq : (k0 == k)
    . simp only [slotLookup, heq, Bool.false_eq_true, reduceIte] at hs
      simp only [slotReplace, slotLookup, heq, Bool.false_eq_true, reduceIte]; exact ih hs
    . simp [slotReplace, slotLookup, heq]
private theorem slotLookup_replace_ne {slots : List (Nat × HPtr)} {k k' lp' : Nat}
    (hne : k' ≠ k) :
    slotLookup (slotReplace slots k lp') k' = slotLookup slots k' := by
  induction slots with
  | nil => rfl | cons hd tl ih =>
    cases hd; rename_i k0 l0; cases h1 : (k0 == k)
    . cases h2 : (k0 == k'); . simp only [slotReplace, slotLookup, h1, h2, Bool.false_eq_true, reduceIte]; exact ih
      . simp [slotReplace, slotLookup, h1, h2]
    . have hk0 : k0 = k := beq_iff_eq.mp h1
      have hne' : (k0 == k') = false := beq_false_of_ne (fun h => hne (h.symm.trans hk0))
      simp [slotReplace, slotLookup, h1, hne']
private theorem finishMapUpdate_preserves_non_nursery_map
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {cnt np mp' : Nat} {h' : HamtHeap}
    (hf : finishMapUpdate h mp lin cnt np = some (mp', h'))
    {q : HPtr} {m0 : HamtMapObj} (hq : h.getMap q = some m0)
    (hnon : m0.region = .oldGen ∨ m0.region = .constFrozen ∨ m0.region = .mmapRo) :
    h'.getMap q = some m0 := by
  unfold finishMapUpdate at hf; cases hm : h.getMap mp with
  | none => simp only [hm] at hf; cases hf | some m =>
    simp only [hm] at hf; by_cases hfast : lin = true /\ m.region = .nursery
    . cases hfast; rename_i hT1 hreg; subst hT1; simp only [hreg, nurseryCheck, Bool.and_true, reduceIte] at hf
      cases hf; have hne : Ne q mp := by intro heq; subst heq; rw [hm] at hq; cases hq; simp [hreg] at hnon
      rw [mutateMap_getMap_ne hne, hq]
    · have hguard : (lin && nurseryCheck m.region) = false := by
        cases lin; (. rfl); . rw [nurseryCheck_non_nursery_false m.region (fun hr => hfast (.intro rfl hr))]; rfl
      simp only [hguard, Bool.false_eq_true, reduceIte] at hf; cases hf
      change (h.allocMap cnt (some np)).2.getMap q = some m0; rw [allocMap_getMap_old (getMap_lt hq), hq]
private theorem finishMapUpdate_preserves_nodes_leaves
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {cnt np mp' : Nat} {h' : HamtHeap}
    (hf : finishMapUpdate h mp lin cnt np = some (mp', h')) :
    (∀ q, h'.getNode q = h.getNode q) ∧ (∀ q, h'.getLeaf q = h.getLeaf q) := by
  unfold finishMapUpdate at hf; cases hm : h.getMap mp with
  | none => simp only [hm] at hf; cases hf | some m =>
    simp only [hm] at hf; cases hg : (lin && nurseryCheck m.region)
    . simp only [hg, Bool.false_eq_true, reduceIte] at hf; cases hf
      exact ⟨allocMap_getNode h cnt (some np), allocMap_getLeaf h cnt (some np)⟩
    . simp only [hg, reduceIte] at hf; cases hf
      exact ⟨mutateMap_getNode hm cnt (some np), mutateMap_getLeaf hm cnt (some np)⟩
private theorem finishNodeReplace_preserves_non_nursery_node
    {h : HamtHeap} {np : HPtr} {lin : Bool} {k lp' np' : Nat} {h' : HamtHeap}
    (hf : finishNodeReplace h np lin k lp' = some (np', h'))
    {q : HPtr} {nd0 : HamtNodeObj} (hq : h.getNode q = some nd0)
    (hnon : nd0.region = .oldGen ∨ nd0.region = .constFrozen ∨ nd0.region = .mmapRo) :
    h'.getNode q = some nd0 := by
  unfold finishNodeReplace at hf; cases hnd : h.getNode np with
  | none => simp only [hnd] at hf; cases hf | some nd =>
    simp only [hnd] at hf; by_cases hfast : lin = true /\ nd.region = .nursery
    . cases hfast; rename_i hT1 hreg; subst hT1; simp only [hreg, nurseryCheck, Bool.and_true, reduceIte] at hf
      cases hf; have hne : Ne q np := by intro heq; subst heq; rw [hnd] at hq; cases hq; simp [hreg] at hnon
      rw [mutateNode_getNode_ne hne, hq]
    · have hguard : (lin && nurseryCheck nd.region) = false := by
        cases lin; (. rfl); . rw [nurseryCheck_non_nursery_false nd.region (fun hr => hfast (.intro rfl hr))]; rfl
      simp only [hguard, Bool.false_eq_true, reduceIte] at hf; cases hf
      change (h.allocNode (slotReplace nd.slots k lp')).2.getNode q = some nd0
      rw [allocNode_getNode_old (getNode_lt hq), hq]
private theorem finishNodeReplace_preserves_maps_leaves
    {h : HamtHeap} {np : HPtr} {lin : Bool} {k lp' np' : Nat} {h' : HamtHeap}
    (hf : finishNodeReplace h np lin k lp' = some (np', h')) :
    (∀ q, h'.getMap q = h.getMap q) ∧ (∀ q, h'.getLeaf q = h.getLeaf q) ∧ h'.maps.length = h.maps.length := by
  unfold finishNodeReplace at hf; cases hnd : h.getNode np with
  | none => simp only [hnd] at hf; cases hf | some nd =>
    simp only [hnd] at hf; cases hg : (lin && nurseryCheck nd.region)
    . simp only [hg, Bool.false_eq_true, reduceIte] at hf; cases hf
      exact ⟨allocNode_getMap h _, allocNode_getLeaf h _, rfl⟩
    . simp only [hg, reduceIte] at hf; cases hf
      refine ⟨mutateNode_getMap hnd _, mutateNode_getLeaf hnd _, ?_⟩
      unfold HamtHeap.mutateNode; rw [show h.nodes[np]? = some nd from hnd]
private theorem finishMapUpdate_getMap_self
    {h : HamtHeap} {mp : HPtr} {m : HamtMapObj} (hm : h.getMap mp = some m)
    (lin : Bool) (cnt np : Nat) :
    ∃ mp' h', finishMapUpdate h mp lin cnt np = some (mp', h') ∧
      ∃ m', h'.getMap mp' = some m' ∧ m'.count = cnt ∧ m'.root = some np := by
  unfold finishMapUpdate; simp only [hm]; cases (lin && nurseryCheck m.region)
  · exact ⟨(h.allocMap cnt (some np)).1, (h.allocMap cnt (some np)).2,
      by simp only [Bool.false_eq_true, ↓reduceIte],
      { region := .nursery, count := cnt, root := some np },
      allocMap_getMap_self h cnt (some np), rfl, rfl⟩
  · exact ⟨mp, h.mutateMap mp cnt (some np),
      by simp only [↓reduceIte],
      { m with count := cnt, root := some np },
      mutateMap_getMap_self hm cnt (some np), rfl, rfl⟩
private theorem finishNodeReplace_getNode_self
    {h : HamtHeap} {np : HPtr} {nd : HamtNodeObj} (hnd : h.getNode np = some nd)
    (lin : Bool) (k lp' : Nat) :
    ∃ np' h', finishNodeReplace h np lin k lp' = some (np', h') ∧
      ∃ nd', h'.getNode np' = some nd' ∧ nd'.slots = slotReplace nd.slots k lp' := by
  unfold finishNodeReplace; simp only [hnd]; cases (lin && nurseryCheck nd.region)
  · exact ⟨(h.allocNode (slotReplace nd.slots k lp')).1, (h.allocNode (slotReplace nd.slots k lp')).2,
      by simp only [Bool.false_eq_true, ↓reduceIte],
      { region := .nursery, slots := slotReplace nd.slots k lp' },
      allocNode_getNode_self h _, rfl⟩
  · exact ⟨np, h.mutateNode np (slotReplace nd.slots k lp'),
      by simp only [↓reduceIte],
      { nd with slots := slotReplace nd.slots k lp' },
      mutateNode_getNode_self hnd _, rfl⟩

/-- `finishMapUpdate` success always yields the updated wrapper with the requested count and root. -/
private theorem finishMapUpdate_self'
    {H : HamtHeap} {mp : HPtr} {m : HamtMapObj} {lin : Bool} {cnt np mp' : Nat} {h' : HamtHeap}
    (hf : finishMapUpdate H mp lin cnt np = some (mp', h')) (hm : H.getMap mp = some m) :
    exists m', h'.getMap mp' = some m' /\ m'.count = cnt /\ m'.root = some np := by
  have he := finishMapUpdate_getMap_self hm lin cnt np; cases he; rename_i a he; cases he; rename_i b he
  rw [hf] at he; cases he.1; exact he.2

/-- `finishNodeReplace` success always yields a node whose slots are the requested replacement. -/
private theorem finishNodeReplace_self'
    {H : HamtHeap} {np : HPtr} {nd : HamtNodeObj} {lin : Bool} {k lp np2 : Nat} {h2 : HamtHeap}
    (hf : finishNodeReplace H np lin k lp = some (np2, h2)) (hnd : H.getNode np = some nd) :
    exists nd', h2.getNode np2 = some nd' /\ nd'.slots = slotReplace nd.slots k lp := by
  have he := finishNodeReplace_getNode_self hnd lin k lp; cases he; rename_i a he; cases he; rename_i b he
  rw [hf] at he; cases he.1; exact he.2

/-- Case analysis on a successful `fbipMapPut`: every result arises from exactly one of six paths
    (fresh root, fresh slot, unchanged value, in-place leaf mutation, or copy-on-write leaf whose
    node replacement either keeps the root pointer or re-roots the map wrapper). -/
private theorem fbipMapPut_cases {P : HPtr -> HamtHeap -> Prop} {h h' : HamtHeap} {mp mp' : HPtr} {lin : Bool}
    {k v : Nat} (hupd : fbipMapPut h mp lin k v = some (mp', h'))
    (c1 : forall m, h.getMap mp = some m -> m.root = none ->
      finishMapUpdate ((h.allocLeaf k v).2.allocNode [(k, (h.allocLeaf k v).1)]).2 mp lin (m.count + 1)
        ((h.allocLeaf k v).2.allocNode [(k, (h.allocLeaf k v).1)]).1 = some (mp', h') -> P mp' h')
    (c2 : forall m np nd, h.getMap mp = some m -> m.root = some np -> h.getNode np = some nd ->
      slotLookup nd.slots k = none -> finishMapUpdate
        ((h.allocLeaf k v).2.allocNode (slotInsert nd.slots k (h.allocLeaf k v).1)).2 mp lin (m.count + 1)
        ((h.allocLeaf k v).2.allocNode (slotInsert nd.slots k (h.allocLeaf k v).1)).1 = some (mp', h') ->
      P mp' h')
    (c3 : forall m np nd lp lf, h.getMap mp = some m -> m.root = some np -> h.getNode np = some nd ->
      slotLookup nd.slots k = some lp -> h.getLeaf lp = some lf -> lf.val = v -> P mp h)
    (c4 : forall m np nd lp lf, h.getMap mp = some m -> m.root = some np -> h.getNode np = some nd ->
      slotLookup nd.slots k = some lp -> h.getLeaf lp = some lf -> (lin && nurseryCheck lf.region) = true ->
      P mp (h.mutateLeaf lp v))
    (c5 : forall m np nd lp lf h2, h.getMap mp = some m -> m.root = some np -> h.getNode np = some nd ->
      slotLookup nd.slots k = some lp -> h.getLeaf lp = some lf -> (lin && nurseryCheck lf.region) = false ->
      finishNodeReplace (h.allocLeaf k v).2 np lin k (h.allocLeaf k v).1 = some (np, h2) -> P mp h2)
    (c6 : forall m np nd lp lf np2 h2, h.getMap mp = some m -> m.root = some np -> h.getNode np = some nd ->
      slotLookup nd.slots k = some lp -> h.getLeaf lp = some lf -> (lin && nurseryCheck lf.region) = false ->
      finishNodeReplace (h.allocLeaf k v).2 np lin k (h.allocLeaf k v).1 = some (np2, h2) -> Not (np2 = np) ->
      finishMapUpdate h2 mp lin m.count np2 = some (mp', h') -> P mp' h') :
    P mp' h' := by
  unfold fbipMapPut at hupd; cases hm : h.getMap mp with
  | none => simp [hm] at hupd | some m =>
    simp only [hm] at hupd; cases hrt : m.root with
    | none => simp only [hrt] at hupd; exact c1 m hm hrt hupd | some np =>
      simp only [hrt] at hupd; cases hnd : h.getNode np with
      | none => simp [hnd] at hupd | some nd =>
        simp only [hnd] at hupd; cases hsl : slotLookup nd.slots k with
        | none => simp only [hsl] at hupd; exact c2 m np nd hm hrt hnd hsl hupd | some lp =>
          simp only [hsl] at hupd; cases hlf : h.getLeaf lp with
          | none => simp [hlf] at hupd | some lf =>
            simp only [hlf] at hupd; by_cases hv : lf.val = v
            . simp only [hv, beq_self_eq_true, reduceIte, Option.some.injEq, Prod.mk.injEq] at hupd
              rw [<- hupd.1, <- hupd.2]; exact c3 m np nd lp lf hm hrt hnd hsl hlf hv
            . simp only [beq_false_of_ne hv, Bool.false_eq_true, reduceIte] at hupd
              cases hfl : (lin && nurseryCheck lf.region)
              . simp only [hfl, Bool.false_eq_true, reduceIte] at hupd
                cases hnr : finishNodeReplace (h.allocLeaf k v).2 np lin k (h.allocLeaf k v).1 with
                | none => simp [hnr] at hupd | some pair =>
                  cases pair; rename_i np2 h2; simp only [hnr] at hupd; by_cases he : np2 = np
                  . rw [he] at hnr hupd
                    simp only [beq_self_eq_true, reduceIte, Option.some.injEq, Prod.mk.injEq] at hupd
                    rw [<- hupd.1, <- hupd.2]; exact c5 m np nd lp lf h2 hm hrt hnd hsl hlf hfl hnr
                  . simp only [beq_false_of_ne he, Bool.false_eq_true, reduceIte] at hupd
                    exact c6 m np nd lp lf np2 h2 hm hrt hnd hsl hlf hfl hnr he hupd
              . simp only [hfl, reduceIte, Option.some.injEq, Prod.mk.injEq] at hupd
                rw [<- hupd.1, <- hupd.2]; exact c4 m np nd lp lf hm hrt hnd hsl hlf hfl
private theorem finishMapUpdate_preserves_ne_map
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {cnt np mp' : Nat} {h' : HamtHeap}
    (hf : finishMapUpdate h mp lin cnt np = some (mp', h'))
    {q : HPtr} (hne : q ≠ mp) (hlt : q < h.maps.length) :
    h'.getMap q = h.getMap q := by
  unfold finishMapUpdate at hf; cases hm : h.getMap mp with
  | none => simp only [hm] at hf; cases hf | some m =>
    simp only [hm] at hf; cases hg : (lin && nurseryCheck m.region)
    . simp only [hg, Bool.false_eq_true, reduceIte] at hf; cases hf; exact allocMap_getMap_old hlt cnt (some np)
    . simp only [hg, reduceIte] at hf; cases hf; exact mutateMap_getMap_ne hne cnt (some np)
private theorem finishNodeReplace_preserves_ne_node
    {h : HamtHeap} {np : HPtr} {lin : Bool} {k lp' np' : Nat} {h' : HamtHeap}
    (hf : finishNodeReplace h np lin k lp' = some (np', h'))
    {q : HPtr} (hne : q ≠ np) (hlt : q < h.nodes.length) :
    h'.getNode q = h.getNode q := by
  unfold finishNodeReplace at hf; cases hnd : h.getNode np with
  | none => simp only [hnd] at hf; cases hf | some nd =>
    simp only [hnd] at hf; cases hg : (lin && nurseryCheck nd.region)
    . simp only [hg, Bool.false_eq_true, reduceIte] at hf; cases hf; exact allocNode_getNode_old hlt _
    . simp only [hg, reduceIte] at hf; cases hf; exact mutateNode_getNode_ne hne _

/-- Theorem 7.1: `fbipMapPut` NEVER mutates any `.oldGen`, `.constFrozen`, or `.mmapRo`
    `MAP` wrapper (preventing const-frozen SIGSEGV and old-gen -> nursery edges). -/
theorem hamt_fbip_never_mutates_const_or_oldgen_maps
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {k v : Nat} {mp' : HPtr} {h' : HamtHeap}
    (hupd : fbipMapPut h mp lin k v = some (mp', h'))
    {q : HPtr} {m0 : HamtMapObj} (hq : h.getMap q = some m0)
    (hnon : m0.region = .oldGen ∨ m0.region = .constFrozen ∨ m0.region = .mmapRo) :
    h'.getMap q = some m0 := by
  refine fbipMapPut_cases (P := fun _ h2 => h2.getMap q = some m0) hupd ?_ ?_ ?_ ?_ ?_ ?_
  . intro _ _ _ hf; exact finishMapUpdate_preserves_non_nursery_map hf hq hnon
  (. intro _ _ _ _ _ _ _ hf; exact finishMapUpdate_preserves_non_nursery_map hf hq hnon); . intros; exact hq
  . intro _ _ _ _ _ _ _ _ _ hlf _; rw [mutateLeaf_getMap hlf, hq]
  . intro _ _ _ _ _ _ _ _ _ _ _ _ hnr; rw [(finishNodeReplace_preserves_maps_leaves hnr).1 q]; exact hq
  . intro _ _ _ _ _ _ _ _ _ _ _ _ _ hnr _ hf; exact finishMapUpdate_preserves_non_nursery_map hf
      (by rw [(finishNodeReplace_preserves_maps_leaves hnr).1 q]; exact hq) hnon


/-- Theorem 7.2: `fbipMapPut` NEVER mutates any `.oldGen`, `.constFrozen`, or `.mmapRo`
    `HNODE` (preventing old-gen -> nursery spine writes without remembered-set entries). -/
theorem hamt_fbip_never_mutates_const_or_oldgen_nodes
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {k v : Nat} {mp' : HPtr} {h' : HamtHeap}
    (hupd : fbipMapPut h mp lin k v = some (mp', h'))
    {q : HPtr} {nd0 : HamtNodeObj} (hq : h.getNode q = some nd0)
    (hnon : nd0.region = .oldGen ∨ nd0.region = .constFrozen ∨ nd0.region = .mmapRo) :
    h'.getNode q = some nd0 := by
  have hlt := getNode_lt hq; refine fbipMapPut_cases (P := fun _ h2 => h2.getNode q = some nd0) hupd ?_ ?_ ?_ ?_ ?_ ?_
  . intro _ _ _ hf
    rw [(finishMapUpdate_preserves_nodes_leaves hf).1 q, allocNode_getNode_old (h := (h.allocLeaf k v).2) hlt,
      allocLeaf_getNode, hq]
  . intro _ _ _ _ _ _ _ hf
    rw [(finishMapUpdate_preserves_nodes_leaves hf).1 q, allocNode_getNode_old (h := (h.allocLeaf k v).2) hlt,
      allocLeaf_getNode, hq]
  (. intros; exact hq); . intro _ _ _ _ _ _ _ _ _ hlf _; rw [mutateLeaf_getNode hlf, hq]
  . intro _ _ _ _ _ _ _ _ _ _ _ _ hnr; exact finishNodeReplace_preserves_non_nursery_node hnr hq hnon
  . intro _ _ _ _ _ _ _ _ _ _ _ _ _ hnr _ hf
    rw [(finishMapUpdate_preserves_nodes_leaves hf).1 q, finishNodeReplace_preserves_non_nursery_node hnr hq hnon]


/-- Theorem 7.3: `fbipMapPut` NEVER mutates any `.oldGen`, `.constFrozen`, or `.mmapRo`
    leaf `(k . v)` cons cell. -/
theorem hamt_fbip_never_mutates_const_or_oldgen_leaves
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {k v : Nat} {mp' : HPtr} {h' : HamtHeap}
    (hupd : fbipMapPut h mp lin k v = some (mp', h'))
    {q : HPtr} {lf0 : HamtLeafObj} (hq : h.getLeaf q = some lf0)
    (hnon : lf0.region = .oldGen ∨ lf0.region = .constFrozen ∨ lf0.region = .mmapRo) :
    h'.getLeaf q = some lf0 := by
  have hlt := getLeaf_lt hq; refine fbipMapPut_cases (P := fun _ h2 => h2.getLeaf q = some lf0) hupd ?_ ?_ ?_ ?_ ?_ ?_
  . intro _ _ _ hf
    rw [(finishMapUpdate_preserves_nodes_leaves hf).2 q, allocNode_getLeaf, allocLeaf_getLeaf_old hlt, hq]
  . intro _ _ _ _ _ _ _ hf
    rw [(finishMapUpdate_preserves_nodes_leaves hf).2 q, allocNode_getLeaf, allocLeaf_getLeaf_old hlt, hq]
  . intros; exact hq
  . intro _ _ _ lp lf _ _ _ _ hlf hfl
    have hreg : lf.region = .nursery := by cases lin <;> cases hlf_r : lf.region <;> simp_all [nurseryCheck]
    have hne : Not (q = lp) := by intro heq; subst heq; rw [hlf] at hq; cases hq; simp [hreg] at hnon
    rw [mutateLeaf_getLeaf_ne hne, hq]
  . intro _ _ _ _ _ _ _ _ _ _ _ _ hnr
    rw [(finishNodeReplace_preserves_maps_leaves hnr).2.1 q, allocLeaf_getLeaf_old hlt, hq]
  . intro _ _ _ _ _ _ _ _ _ _ _ _ _ hnr _ hf
    rw [(finishMapUpdate_preserves_nodes_leaves hf).2 q, (finishNodeReplace_preserves_maps_leaves hnr).2.1 q,
      allocLeaf_getLeaf_old hlt, hq]


/-- Theorem 7.4: Inserting into `.constFrozen` `rt_val_empty_map` ALWAYS allocates a fresh
    `MAP` wrapper (`mp' ≠ mp`) in `.nursery` and leaves `rt_val_empty_map` untouched. -/
theorem hamt_fbip_empty_map_preserved
    {h : HamtHeap} {mp : HPtr} (lin : Bool) (k v : Nat)
    (hm : h.getMap mp = some { region := .constFrozen, count := 0, root := none }) :
    ∃ mp' h',
      fbipMapPut h mp lin k v = some (mp', h') ∧
      mp' ≠ mp ∧
      h'.getMap mp = some { region := .constFrozen, count := 0, root := none } ∧
      hamtGet h' mp' k = some v := by
  have hlt := getMap_lt hm; let lp := (h.allocLeaf k v).1; let h1 := (h.allocLeaf k v).2
  let np := (h1.allocNode [(k, lp)]).1; let h2 := (h1.allocNode [(k, lp)]).2; let mp' := (h2.allocMap 1 (some np)).1
  let h3 := (h2.allocMap 1 (some np)).2
  have hchk : (lin && nurseryCheck MemRegion.constFrozen) = false := by cases lin <;> rfl
  have hf : finishMapUpdate h2 mp lin 1 np = some (mp', h3) := by
    unfold finishMapUpdate; have hm2 : h2.getMap mp = some { region := .constFrozen, count := 0, root := none } := hm
    rw [hm2]; simp only [hchk, Bool.false_eq_true, ↓reduceIte]; rfl
  refine ⟨mp', h3, ?_, Nat.ne_of_gt hlt, ?_, ?_⟩
  (. unfold fbipMapPut; rw [hm]; exact hf); . exact allocMap_getMap_old hlt 1 (some np) |>.trans hm
  . dsimp only [mp', h3, np, h2, lp, h1]
    simp only [hamtGet, allocMap_getMap_self,
      allocMap_getNode, allocNode_getNode_self,
      slotLookup, beq_self_eq_true, ↓reduceIte,
      allocMap_getLeaf, allocNode_getLeaf, allocLeaf_getLeaf_self]

/-- Theorem 7.5: Exact post-update lookup for the updated key (`get (fbipPut m k v) k = some v`). -/
theorem hamt_fbip_get_self
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {k v : Nat} {mp' : HPtr} {h' : HamtHeap}
    (hupd : fbipMapPut h mp lin k v = some (mp', h')) :
    hamtGet h' mp' k = some v := by
  refine fbipMapPut_cases (P := fun mp2 h2 => hamtGet h2 mp2 k = some v) hupd ?_ ?_ ?_ ?_ ?_ ?_
  . intro m hm _ hf; have hm1 := finishMapUpdate_self' hf hm; cases hm1; rename_i m1 hm1
    have hpn := finishMapUpdate_preserves_nodes_leaves hf
    simp only [hamtGet, hm1.1, hm1.2.2, hpn.1, allocNode_getNode_self, slotLookup, beq_self_eq_true, reduceIte,
      hpn.2, allocNode_getLeaf, allocLeaf_getLeaf_self]
  . intro m _ _ hm _ _ _ hf; have hm1 := finishMapUpdate_self' hf hm; cases hm1; rename_i m1 hm1
    have hpn := finishMapUpdate_preserves_nodes_leaves hf
    simp only [hamtGet, hm1.1, hm1.2.2, hpn.1, allocNode_getNode_self, slotInsert, slotLookup, beq_self_eq_true,
      reduceIte, hpn.2, allocNode_getLeaf, allocLeaf_getLeaf_self]
  . intro _ _ _ _ _ hm hrt hnd hsl hlf hv; simp only [hamtGet, hm, hrt, hnd, hsl, hlf, hv]
  . intro _ _ _ _ _ hm hrt hnd hsl hlf _
    simp only [hamtGet, mutateLeaf_getMap hlf, hm, hrt, mutateLeaf_getNode hlf, hnd, hsl, mutateLeaf_getLeaf_self hlf]
  . intro _ _ _ _ _ _ hm hrt hnd hsl _ _ hnr; have hn := finishNodeReplace_self' hnr hnd; cases hn; rename_i nd1 hn
    have hml := finishNodeReplace_preserves_maps_leaves hnr
    simp only [hamtGet, hml.1 mp, allocLeaf_getMap, hm, hrt, hn.1, hn.2, slotLookup_replace_self hsl, hml.2.1,
      allocLeaf_getLeaf_self]
  . intro _ _ _ _ _ _ _ hm _ hnd hsl _ _ hnr _ hf; have hn := finishNodeReplace_self' hnr hnd; cases hn; rename_i nd1 hn
    have hml := finishNodeReplace_preserves_maps_leaves hnr; have hm1 := finishMapUpdate_self' hf ((hml.1 mp).trans hm)
    cases hm1; rename_i m1 hm1; have hpn := finishMapUpdate_preserves_nodes_leaves hf
    simp only [hamtGet, hm1.1, hm1.2.2, hpn.1, hn.1, hn.2, slotLookup_replace_self hsl, hpn.2, hml.2.1,
      allocLeaf_getLeaf_self]


/-- Theorem 7.6: Exact post-update lookup for any other key (`k' ≠ k → get (fbipPut m k v) k' = get m k'`). -/
theorem hamt_fbip_get_other
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {k k' v : Nat} {mp' : HPtr} {h' : HamtHeap}
    (hne : k' ≠ k)
    (hwf : MapWf h mp)
    (hnodup : ∀ m np nd lp1 lp2, h.getMap mp = some m → m.root = some np →
      h.getNode np = some nd → slotLookup nd.slots k = some lp1 →
      slotLookup nd.slots k' = some lp2 → lp2 ≠ lp1)
    (hupd : fbipMapPut h mp lin k v = some (mp', h')) :
    hamtGet h' mp' k' = hamtGet h mp k' := by
  cases hwf; rename_i mw hwf
  have key : forall m np nd, h.getMap mp = some m -> m.root = some np -> h.getNode np = some nd ->
      forall k lp, slotLookup nd.slots k = some lp -> exists lf, h.getLeaf lp = some lf := by
    intro m np nd hm hrt hnd
    have hmw : mw = m := Option.some.inj (hwf.1.symm.trans hm)
    subst hmw
    have hr := hwf.2 np hrt
    cases hr; rename_i nd' hr
    have hnd' : nd' = nd := Option.some.inj (hr.1.symm.trans hnd)
    subst hnd'
    exact hr.2
  have hkf : (k == k') = false := beq_false_of_ne (Ne.symm hne)
  refine fbipMapPut_cases (P := fun mp2 h2 => hamtGet h2 mp2 k' = hamtGet h mp k') hupd ?_ ?_ ?_ ?_ ?_ ?_
  . intro m hm hrt hf; have hm1 := finishMapUpdate_self' hf hm; cases hm1; rename_i m1 hm1
    have hpn := finishMapUpdate_preserves_nodes_leaves hf
    simp only [hamtGet, hm, hrt, hm1.1, hm1.2.2, hpn.1, allocNode_getNode_self, slotLookup, hkf, Bool.false_eq_true,
      reduceIte]
  . intro m np nd hm hrt hnd _ hf; have hm1 := finishMapUpdate_self' hf hm; cases hm1; rename_i m1 hm1
    have hpn := finishMapUpdate_preserves_nodes_leaves hf
    simp only [hamtGet, hm, hrt, hnd, hm1.1, hm1.2.2, hpn.1, allocNode_getNode_self, slotInsert, slotLookup, hkf,
      Bool.false_eq_true, reduceIte]
    cases hsl' : slotLookup nd.slots k' with
    | none => rfl | some lp' =>
      have hlf' := key m np nd hm hrt hnd k' lp' hsl'; cases hlf'; rename_i lf' hlf'
      simp only [hpn.2, allocNode_getLeaf, allocLeaf_getLeaf_old (getLeaf_lt hlf'), hlf']
  . intros; rfl
  . intro m np nd lp _ hm hrt hnd hsl hlf _
    simp only [hamtGet, mutateLeaf_getMap hlf, hm, hrt, mutateLeaf_getNode hlf, hnd]
    cases hsl' : slotLookup nd.slots k' with
    | none => rfl | some lp' => simp only [mutateLeaf_getLeaf_ne (hnodup m np nd lp lp' hm hrt hnd hsl hsl')]
  . intro m np nd _ _ _ hm hrt hnd _ _ _ hnr; have hn := finishNodeReplace_self' hnr hnd; cases hn; rename_i nd1 hn
    have hml := finishNodeReplace_preserves_maps_leaves hnr
    simp only [hamtGet, hml.1 mp, allocLeaf_getMap, hm, hrt, hnd, hn.1, hn.2, slotLookup_replace_ne hne]
    cases hsl' : slotLookup nd.slots k' with
    | none => rfl | some lp' =>
      have hlf' := key m np nd hm hrt hnd k' lp' hsl'; cases hlf'; rename_i lf' hlf'
      simp only [hml.2.1, allocLeaf_getLeaf_old (getLeaf_lt hlf'), hlf']
  . intro m np nd _ _ _ _ hm hrt hnd _ _ _ hnr _ hf; have hn := finishNodeReplace_self' hnr hnd
    cases hn; rename_i nd1 hn; have hml := finishNodeReplace_preserves_maps_leaves hnr
    have hm1 := finishMapUpdate_self' hf ((hml.1 mp).trans hm); cases hm1; rename_i m1 hm1
    have hpn := finishMapUpdate_preserves_nodes_leaves hf
    simp only [hamtGet, hm, hrt, hnd, hm1.1, hm1.2.2, hpn.1, hn.1, hn.2, slotLookup_replace_ne hne]
    cases hsl' : slotLookup nd.slots k' with
    | none => rfl | some lp' =>
      have hlf' := key m np nd hm hrt hnd k' lp' hsl'; cases hlf'; rename_i lf' hlf'
      simp only [hpn.2, hml.2.1, allocLeaf_getLeaf_old (getLeaf_lt hlf'), hlf']


/-- Theorem 7.7: Exact `MAP.count` accounting (`count + 1` on fresh insert, `count` on overwrite/noop). -/
theorem hamt_fbip_count_accounting
    {h : HamtHeap} {mp : HPtr} {lin : Bool} {k v : Nat} {mp' : HPtr} {h' : HamtHeap}
    {m : HamtMapObj} (hm : h.getMap mp = some m)
    (hupd : fbipMapPut h mp lin k v = some (mp', h')) :
    ∃ m', h'.getMap mp' = some m' ∧
      m'.count = if (hamtGet h mp k).isNone then m.count + 1 else m.count := by
  refine fbipMapPut_cases (P := fun mp2 h2 => exists m', h2.getMap mp2 = some m' /\
    m'.count = if (hamtGet h mp k).isNone then m.count + 1 else m.count) hupd ?_ ?_ ?_ ?_ ?_ ?_
  . intro m0 hm0 hrt hf; have hmm : m0 = m := Option.some.inj (hm0.symm.trans hm); subst hmm
    have hm1 := finishMapUpdate_self' hf hm0; cases hm1; rename_i m1 hm1
    exact .intro m1 (And.intro hm1.1 (by simp [hm1.2.1, hamtGet, hm0, hrt]))
  . intro m0 _ _ hm0 hrt hnd hsl hf; have hmm : m0 = m := Option.some.inj (hm0.symm.trans hm); subst hmm
    have hm1 := finishMapUpdate_self' hf hm0; cases hm1; rename_i m1 hm1
    exact .intro m1 (And.intro hm1.1 (by simp [hm1.2.1, hamtGet, hm0, hrt, hnd, hsl]))
  (all_goals intro m0 np nd lp lf); all_goals intros
  all_goals have hmm : m0 = m := Option.some.inj ((by assumption : h.getMap mp = some m0).symm.trans hm)
  (all_goals subst hmm); all_goals have hget : hamtGet h mp k = some lf.val := by simp [hamtGet, *]
  . exact .intro m0 (And.intro hm (by simp [hget]))
  . exact .intro m0 (And.intro ((mutateLeaf_getMap (by assumption) v mp).trans hm) (by simp [hget]))
  . rename_i hnr
    exact .intro m0 (And.intro (((finishNodeReplace_preserves_maps_leaves hnr).1 mp).trans hm) (by simp [hget]))
  . rename_i hnr _ hf
    have hm1 := finishMapUpdate_self' hf (((finishNodeReplace_preserves_maps_leaves hnr).1 mp).trans hm)
    cases hm1; rename_i m1 hm1; exact .intro m1 (And.intro hm1.1 (by simp [hm1.2.1, hget]))


private theorem fbipMapPut_some_of_wf
    {h : HamtHeap} {mp : HPtr} (hwf : MapWf h mp) (lin : Bool) (k v : Nat) :
    ∃ mp' h', fbipMapPut h mp lin k v = some (mp', h') := by
  cases hwf; rename_i m hwf; have fin : forall {H : HamtHeap} {cnt np : Nat}, H.getMap mp = some m ->
      exists mp' h', finishMapUpdate H mp lin cnt np = some (mp', h') := fun {_} {cnt} {np} hm' => by
    have he := finishMapUpdate_getMap_self hm' lin cnt np
    cases he; rename_i a he; cases he; rename_i b he
    exact .intro a (.intro b he.1)
  unfold fbipMapPut; simp only [hwf.1]; cases hrt : m.root with
  | none => exact fin hwf.1 | some np =>
    have hr := hwf.2 np hrt; cases hr; rename_i nd hr; simp only [hr.1]; cases hsl : slotLookup nd.slots k with
    | none => exact fin hwf.1 | some lp =>
      have hl := hr.2 k lp hsl; cases hl; rename_i lf hlf; simp only [hlf]; split; . exact .intro _ (.intro _ rfl)
      split; . exact .intro _ (.intro _ rfl)
      have hg := finishNodeReplace_getNode_self (h := (h.allocLeaf k v).2) hr.1 lin k (h.allocLeaf k v).1
      cases hg; rename_i np1 hg; cases hg; rename_i h2 hg; simp only [hg.1]; split; . exact .intro _ (.intro _ rfl)
      exact fin ((finishNodeReplace_preserves_maps_leaves hg.1).1 mp |>.trans hwf.1)


/-- Theorem 7.8: Full observational equivalence between `fbipMapPut` and pure copy-on-write
    `persistentMapPut` across ALL regions (`.nursery`, `.oldGen`, `.constFrozen`, `.mmapRo`):
    every key lookup AND `MAP.count` match bit-for-bit. -/
theorem hamt_fbip_matches_persistent
    {h : HamtHeap} {mp : HPtr} (lin : Bool) (k v : Nat)
    (hwf : MapWf h mp)
    (hnodup : ∀ m np nd k' lp1 lp2, k' ≠ k → h.getMap mp = some m → m.root = some np →
      h.getNode np = some nd → slotLookup nd.slots k = some lp1 →
      slotLookup nd.slots k' = some lp2 → lp2 ≠ lp1) :
    ∃ mp_fbip h_fbip mp_cow h_cow,
      fbipMapPut h mp lin k v = some (mp_fbip, h_fbip) ∧
      persistentMapPut h mp k v = some (mp_cow, h_cow) ∧
      (∀ k', hamtGet h_fbip mp_fbip k' = hamtGet h_cow mp_cow k') ∧
      (∀ mf mc, h_fbip.getMap mp_fbip = some mf → h_cow.getMap mp_cow = some mc →
        mf.count = mc.count) := by
  cases hwf; rename_i m hT1; cases hT1; rename_i hm hwf_root; have hwf' : MapWf h mp := (.intro m (.intro hm hwf_root))
  rcases fbipMapPut_some_of_wf hwf' lin k v with ⟨mp_f, h_f, hf⟩
  rcases fbipMapPut_some_of_wf hwf' false k v with ⟨mp_c, h_c, hc⟩
  refine ⟨mp_f, h_f, mp_c, h_c, hf, hc, ?_, ?_⟩
  . intro k'; by_cases heq : k' = k; . subst heq; rw [hamt_fbip_get_self hf, hamt_fbip_get_self hc]
    · rw [hamt_fbip_get_other heq hwf' (fun m np nd lp1 lp2 => hnodup m np nd k' lp1 lp2 heq) hf,
          hamt_fbip_get_other heq hwf' (fun m np nd lp1 lp2 => hnodup m np nd k' lp1 lp2 heq) hc]
  . intro mf mc hmf hmc; cases (hamt_fbip_count_accounting hm hf); rename_i mf' hT1; cases hT1; rename_i hmf' hcf
    rcases hamt_fbip_count_accounting hm hc with ⟨mc', hmc', hcc⟩
    rw [hmf] at hmf'; cases hmf'; rw [hmc] at hmc'; cases hmc'; rw [hcf, hcc]

/-- Theorem 7.9: Frame isolation — for any external well-formed live map `other` disjoint from
    the linearly-owned map `mp`, `fbipMapPut` leaves `other`'s `MAP` wrapper and every lookup
    `hamtGet h' other k'` completely unchanged. -/
theorem hamt_fbip_frame_isolation
    {h : HamtHeap} {mp other : HPtr} {lin : Bool} {k v : Nat} {mp' : HPtr} {h' : HamtHeap}
    (hwf_o : MapWf h other)
    (hdisj : HamtDisjoint h mp other)
    (hupd : fbipMapPut h mp lin k v = some (mp', h')) :
    h'.getMap other = h.getMap other ∧
    (∀ k', hamtGet h' other k' = hamtGet h other k') := by
  cases hwf_o; rename_i mo hwf_o; have hmo := hwf_o.1; have hlto := getMap_lt hmo
  -- Any heap keeping `other`'s wrapper, root node and reachable leaves keeps every lookup through `other`.
  have key : forall h2 : HamtHeap, h2.getMap other = h.getMap other ->
      (forall nq, mo.root = some nq -> h2.getNode nq = h.getNode nq) ->
      (forall nq nd k2 lp, mo.root = some nq -> h.getNode nq = some nd -> slotLookup nd.slots k2 = some lp ->
        h2.getLeaf lp = h.getLeaf lp) ->
      h2.getMap other = h.getMap other /\ forall k2, hamtGet h2 other k2 = hamtGet h other k2 := by
    intro h2 hmap hnode hleaf
    refine And.intro hmap fun k2 => ?_
    simp only [hamtGet, hmap, hmo]
    cases hro : mo.root with
    | none => rfl
    | some nqo =>
      dsimp only; rw [hnode nqo hro]; cases hndo : h.getNode nqo with
      | none => rfl | some ndo =>
        simp only []; cases hso : slotLookup ndo.slots k2 with
        | none => rfl | some lpo => simp only [hleaf nqo ndo k2 lpo hro hndo hso]
  -- Leaves under `other`'s root survive any heap that only appends (`allocLeaf`).
  have hleafA : forall nq nd k2 lp, mo.root = some nq -> h.getNode nq = some nd -> slotLookup nd.slots k2 = some lp ->
      (h.allocLeaf k v).2.getLeaf lp = h.getLeaf lp := fun nq nd k2 lp hro hn hs => by
    have hw := hwf_o.2 nq hro
    cases hw; rename_i ndo hw
    rw [hw.1] at hn; cases hn
    have hl := hw.2 k2 lp hs
    cases hl; rename_i lfo hlfo
    exact allocLeaf_getLeaf_old (getLeaf_lt hlfo) k v
  have hnodeA : forall nq, mo.root = some nq ->
      ((h.allocLeaf k v).2.allocNode [(k, (h.allocLeaf k v).1)]).2.getNode nq = h.getNode nq := fun nq hro => by
    have hw := hwf_o.2 nq hro
    cases hw; rename_i ndo hw
    rw [allocNode_getNode_old (h := (h.allocLeaf k v).2) (getNode_lt hw.1), allocLeaf_getNode]
  have hnodeR : forall m np h2 np2, h.getMap mp = some m -> m.root = some np ->
      finishNodeReplace (h.allocLeaf k v).2 np lin k (h.allocLeaf k v).1 = some (np2, h2) ->
      forall nq, mo.root = some nq -> h2.getNode nq = h.getNode nq := fun m np h2 np2 hm hrt hnr nq hro => by
    have hw := hwf_o.2 nq hro
    cases hw; rename_i ndo hw
    exact (finishNodeReplace_preserves_ne_node hnr (hdisj.2 m mo hm hmo np nq hrt hro).1 (getNode_lt hw.1)).trans
      (allocLeaf_getNode h k v nq)
  refine fbipMapPut_cases (P := fun _ h2 => h2.getMap other = h.getMap other /\
    forall k2, hamtGet h2 other k2 = hamtGet h other k2) hupd ?_ ?_ ?_ ?_ ?_ ?_
  . intro _ _ _ hf; have hpn := finishMapUpdate_preserves_nodes_leaves hf
    exact key _ (finishMapUpdate_preserves_ne_map hf hdisj.1 hlto) (fun nq hro => (hpn.1 nq).trans (hnodeA nq hro))
      (fun nq nd k2 lp hro hn hs => by rw [hpn.2 lp, allocNode_getLeaf, hleafA nq nd k2 lp hro hn hs])
  . intro _ _ nd _ _ _ _ hf; have hpn := finishMapUpdate_preserves_nodes_leaves hf
    refine key _ (finishMapUpdate_preserves_ne_map hf hdisj.1 hlto) (fun nq hro => ?_)
      (fun nq nd k2 lp hro hn hs => by rw [hpn.2 lp, allocNode_getLeaf, hleafA nq nd k2 lp hro hn hs])
    have hw := hwf_o.2 nq hro; cases hw; rename_i ndo hw
    rw [hpn.1 nq, allocNode_getNode_old (h := (h.allocLeaf k v).2) (getNode_lt hw.1), allocLeaf_getNode]
  . intros; exact And.intro rfl fun _ => rfl
  . intro m np nd lp _ hm hrt hnd hsl hlf _
    refine key _ (mutateLeaf_getMap hlf v other) (fun nq _ => mutateLeaf_getNode hlf v nq) ?_
    intro nq ndo k2 lpo hro hndo hso
    exact mutateLeaf_getLeaf_ne ((hdisj.2 m mo hm hmo np nq hrt hro).2 nd ndo hnd hndo k k2 lp lpo hsl hso) v
  . intro m np _ _ _ h2 hm hrt _ _ _ _ hnr; have hml := finishNodeReplace_preserves_maps_leaves hnr
    exact key _ (hml.1 other) (hnodeR m np h2 np hm hrt hnr)
      (fun nq nd k2 lp hro hn hs => (hml.2.1 lp).trans (hleafA nq nd k2 lp hro hn hs))
  . intro m np _ _ _ np2 h2 hm hrt _ _ _ _ hnr _ hf; have hml := finishNodeReplace_preserves_maps_leaves hnr
    have hpn := finishMapUpdate_preserves_nodes_leaves hf
    exact key _ ((finishMapUpdate_preserves_ne_map hf hdisj.1 (by rw [hml.2.2]; exact hlto)).trans (hml.1 other))
      (fun nq hro => (hpn.1 nq).trans (hnodeR m np h2 np2 hm hrt hnr nq hro))
      (fun nq nd k2 lp hro hn hs => (hpn.2 lp).trans ((hml.2.1 lp).trans (hleafA nq nd k2 lp hro hn hs)))


/-- Theorem 7.10: Minor GC promotion (`gcPromote`) preserves logical `hamtGet` for every map
    and key, AND promotes every object out of `.nursery` (`nurseryCheck = false`), forcing
    `fbipMapPut` on any promoted object to fall back to copy-on-write with zero old-gen mutation. -/
theorem hamt_gc_promote_preserves_get
    (h : HamtHeap) (mp : HPtr) (k : Nat) :
    hamtGet (gcPromote h) mp k = hamtGet h mp k ∧
    (∀ m, (gcPromote h).getMap mp = some m → nurseryCheck m.region = false) ∧
    (∀ np nd, (gcPromote h).getNode np = some nd → nurseryCheck nd.region = false) ∧
    (∀ lp lf, (gcPromote h).getLeaf lp = some lf → nurseryCheck lf.region = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  . unfold hamtGet gcPromote HamtHeap.getMap HamtHeap.getNode HamtHeap.getLeaf; simp only [List.getElem?_map]
    cases h.maps[mp]? with
    | none => rfl | some m =>
      simp only [Option.map_some]; cases m.root with
      | none => rfl | some np =>
        dsimp only; cases h.nodes[np]? with
        | none => rfl | some nd =>
          simp only [Option.map_some]; cases slotLookup nd.slots k with
          | none => rfl | some lp => dsimp only; cases h.leaves[lp]? with | none => rfl | some lf => rfl
  . intro m hm; unfold gcPromote HamtHeap.getMap at hm; simp only [List.getElem?_map] at hm; cases h0 : h.maps[mp]? with
    | none => rw [h0] at hm; cases hm
    | some m0 => rw [h0] at hm; simp only [Option.map_some, Option.some.injEq] at hm; subst hm; cases m0.region <;> rfl
  . intro np nd hnd; unfold gcPromote HamtHeap.getNode at hnd; simp only [List.getElem?_map] at hnd
    cases h0 : h.nodes[np]? with
    | none => rw [h0] at hnd; cases hnd | some nd0 =>
      rw [h0] at hnd; simp only [Option.map_some, Option.some.injEq] at hnd; subst hnd; cases nd0.region <;> rfl
  . intro lp lf hlf; unfold gcPromote HamtHeap.getLeaf at hlf; simp only [List.getElem?_map] at hlf
    cases h0 : h.leaves[lp]? with
    | none => rw [h0] at hlf; cases hlf | some lf0 =>
      rw [h0] at hlf; simp only [Option.map_some, Option.some.injEq] at hlf; subst hlf; cases lf0.region <;> rfl

/-- Theorem 7.11: Post-allocation minor-GC re-check soundness — even if a minor GC (`gcPromote`)
    fires immediately after an allocating child call (promoting parent `HNODE` and `MAP` wrapper
    to `.oldGen`), re-checking `nurseryCheck` inside `finishNodeReplace` / `finishMapUpdate`
    forces fresh nursery allocation (`np' ≠ np`, `mp' ≠ mp`) and leaves the promoted old-gen
    parent `HNODE` and `MAP` wrapper completely untouched. -/
theorem hamt_fbip_post_alloc_gc_recheck_sound
    {h : HamtHeap} {mp np : HPtr} {m : HamtMapObj} {nd : HamtNodeObj}
    (hm : h.getMap mp = some m) (hnd : h.getNode np = some nd)
    (k newLp newCnt : Nat) :
    let hGC := gcPromote h
    (∃ np' h1,
      finishNodeReplace hGC np true k newLp = some (np', h1) ∧
      np' ≠ np ∧
      h1.getNode np = hGC.getNode np) ∧
    (∃ mp' h2,
      finishMapUpdate hGC mp true newCnt np = some (mp', h2) ∧
      mp' ≠ mp ∧
      h2.getMap mp = hGC.getMap mp) := by
  intro hGC; have hlt_m : mp < hGC.maps.length := by
    have hlt := getMap_lt hm; simp only [hGC, gcPromote, List.length_map]; exact hlt
  have hlt_n : np < hGC.nodes.length := by
    have hlt := getNode_lt hnd; simp only [hGC, gcPromote, List.length_map]; exact hlt
  have hm_gc : hGC.getMap mp = some { m with region := promoteRegion m.region } := by
    unfold HamtHeap.getMap at hm |-; simp only [hGC, gcPromote, List.getElem?_map, hm, Option.map_some]
  have hnd_gc : hGC.getNode np = some { nd with region := promoteRegion nd.region } := by
    unfold HamtHeap.getNode at hnd |-; simp only [hGC, gcPromote, List.getElem?_map, hnd, Option.map_some]
  have hchk_m : nurseryCheck (promoteRegion m.region) = false := by cases m.region <;> rfl
  (have hchk_n : nurseryCheck (promoteRegion nd.region) = false := by cases nd.region <;> rfl); constructor
  · refine ⟨(hGC.allocNode (slotReplace nd.slots k newLp)).1,
      (hGC.allocNode (slotReplace nd.slots k newLp)).2, ?_, Nat.ne_of_gt hlt_n, ?_⟩
    . unfold finishNodeReplace; rw [hnd_gc]; simp only [hchk_n, Bool.and_false, Bool.false_eq_true, reduceIte]
    . exact allocNode_getNode_old hlt_n _
  · refine ⟨(hGC.allocMap newCnt (some np)).1,
      (hGC.allocMap newCnt (some np)).2, ?_, Nat.ne_of_gt hlt_m, ?_⟩
    . unfold finishMapUpdate; rw [hm_gc]; simp only [hchk_m, Bool.and_false, Bool.false_eq_true, reduceIte]
    . exact allocMap_getMap_old hlt_m _ _

/-- HAMT expression language modeling `(map)`/`(make-map)`, shared variables, and exported calls. -/
inductive MapExpr where
  | emptyMap     : MapExpr
  | var          : String → MapExpr
  | exportedCall : String → MapExpr → MapExpr
  deriving DecidableEq, Repr

/-- Sound static freshness gate (`xa-o2-fresh-map-p` + `xa-fp-can-seed-p`):
    ONLY freshly constructed empty maps (`(map)`/`(make-map)`) are linearly owned;
    variables and exported-function calls (even on `def-` helpers in `(export ...)`) are NOT. -/
@[simp] def freshMap : MapExpr → Bool
  | .emptyMap         => true
  | .var _            => false
  | .exportedCall _ _ => false

/-- Buggy rule omitting the `freshMap` / export exclusion check. -/
@[simp] def uncheckedFreshMap : MapExpr → Bool
  | .emptyMap         => true
  | .var _            => true
  | .exportedCall _ _ => true

/-- Theorem 7.12: Explicit aliasing counterexample proving WHY static linear-ownership
    (`xa-o2-mlin-*` + `xa-fp-can-seed-p` export gate) is required for HAMT FBIP:
    with two nursery aliases `x = y = 0` pointing to `{1 ↦ 10}`, mutating `1 ↦ 99` via
    `uncheckedFreshMap` clobbers `y` in place (`hamtGet = some 99`), disagreeing with
    persistent `rt_b_map_put` (`some 10`), whereas `freshMap` preserves `y` (`some 10`). -/
theorem hamt_fbip_aliased_unsound_counterexample :
    ∃ (h0 : HamtHeap) (e : MapExpr) (mp_bug mp_ok mp_cow : HPtr)
      (h_bug h_ok h_cow : HamtHeap),
      freshMap e = false ∧
      uncheckedFreshMap e = true ∧
      fbipMapPut h0 0 (uncheckedFreshMap e) 1 99 = some (mp_bug, h_bug) ∧
      fbipMapPut h0 0 (freshMap e) 1 99 = some (mp_ok, h_ok) ∧
      persistentMapPut h0 0 1 99 = some (mp_cow, h_cow) ∧
      hamtGet h_bug 0 1 ≠ hamtGet h_cow 0 1 ∧
      hamtGet h_ok 0 1 = hamtGet h_cow 0 1 := by
  let h0 : HamtHeap :=
    { maps   := [{ region := .nursery, count := 1, root := some 0 }],
      nodes  := [{ region := .nursery, slots := [(1, 0)] }],
      leaves := [{ region := .nursery, key := 1, val := 10 }] }
  let e : MapExpr := .exportedCall "helper" (.var "x"); let h_bug : HamtHeap := h0.mutateLeaf 0 99
  let h_cow : HamtHeap :=
    { maps   := h0.maps ++ [{ region := .nursery, count := 1, root := some 1 }],
      nodes  := h0.nodes ++ [{ region := .nursery, slots := [(1, 1)] }],
      leaves := h0.leaves ++ [{ region := .nursery, key := 1, val := 99 }] }
  refine ⟨h0, e, 0, 1, 1, h_bug, h_cow, h_cow, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  decide +kernel


/-! ============================================================================
    Invariant 9: Untrusted-Code JIT Safety & OS-Isolated `seccomp-bpf` Lockdown
    Models Tier 2 OS-isolated `seccomp-bpf` filter (`rt_sandbox_worker_main`)
    and Tier 1 sandbox safety invariants (evacuation byte budget D3, direct-call
    arity check E1, and TLS MultiVal GC-root scrubbing H2).
    ============================================================================ -/

/-- Linux x86-64 `struct seccomp_data` fields inspected by Alien's `seccomp-bpf` filter:
    - offset  0: `nr`     (syscall number)
    - offset  4: `arch`   (`AUDIT_ARCH_X86_64`)
    - offset 16: `arg0Lo` (low 32 bits of `args[0]`, e.g. `fd` for `read`/`write`)
    - offset 20: `arg0Hi` (high 32 bits of `args[0]`)
    - offset 32: `arg2Lo` (low 32 bits of `args[2]`, e.g. `prot` for `mmap`/`mprotect`)
    - offset 36: `arg2Hi` (high 32 bits of `args[2]`)
    - offset 40: `arg3Lo` (low 32 bits of `args[3]`, e.g. `flags` for `mmap`)
    - offset 48: `arg4Lo` (low 32 bits of `args[4]`, e.g. `fd` low word for `mmap`)
    - offset 52: `arg4Hi` (high 32 bits of `args[4]`, e.g. `fd` high word for `mmap`) -/
structure SeccompData where
  nr     : Nat
  arch   : Nat
  arg0Lo : Nat
  arg0Hi : Nat
  arg2Lo : Nat
  arg2Hi : Nat
  arg3Lo : Nat
  arg4Lo : Nat
  arg4Hi : Nat
  deriving DecidableEq, Repr
abbrev AUDIT_ARCH_X86_64        : Nat := 0xc000003e
abbrev SECCOMP_RET_ALLOW        : Nat := 0x7fff0000
abbrev SECCOMP_RET_KILL_PROCESS : Nat := 0x80000000
abbrev SYS_READ                 : Nat := 0
abbrev SYS_WRITE                : Nat := 1
abbrev SYS_MMAP                 : Nat := 9
abbrev SYS_MPROTECT             : Nat := 10
abbrev SYS_MUNMAP               : Nat := 11
abbrev SYS_EXIT                 : Nat := 60
abbrev SYS_EXIT_GROUP           : Nat := 231
abbrev PROT_WRITE               : Nat := 2
abbrev PROT_EXEC                : Nat := 4
abbrev MAP_ANONYMOUS            : Nat := 0x20
abbrev MMAP_NO_FD_WORD          : Nat := 0xffffffff

/-- Classic BPF (cBPF) instruction subset executed by the Linux kernel seccomp filter VM
    (exactly the 4 opcodes emitted by `rt_build_seccomp_bpf` in `src/xa_air_rt_w2_sb.aln`):
    - `ldW off`       : `BPF_LD | BPF_W | BPF_ABS` (`0x20` = 32) — load 32-bit word at `off` into `A`
    - `jeqK k jt jf`  : `BPF_JMP | BPF_JEQ | BPF_K` (`0x15` = 21) — if `A == k` jump `+1+jt` else `+1+jf`
    - `jsetK k jt jf` : `BPF_JMP | BPF_JSET | BPF_K` (`0x45` = 69) — if `(A &&& k) ≠ 0` jump `+1+jt` else `+1+jf`
    - `retK k`        : `BPF_RET | BPF_K` (`0x06` = 6) — return seccomp verdict `k` -/
inductive BpfInsn where
  | ldW   (off : Nat)
  | jeqK  (k : Nat) (jt : Nat) (jf : Nat)
  | jsetK (k : Nat) (jt : Nat) (jf : Nat)
  | retK  (k : Nat)
  deriving DecidableEq, Repr

/-- Load a 32-bit word from `SeccompData` at Linux ABI byte offset `off`. -/
@[simp] def loadSeccompWord (d : SeccompData) : Nat → Nat
  | 0  => d.nr
  | 4  => d.arch
  | 16 => d.arg0Lo
  | 20 => d.arg0Hi
  | 32 => d.arg2Lo
  | 36 => d.arg2Hi
  | 40 => d.arg3Lo
  | 48 => d.arg4Lo
  | 52 => d.arg4Hi
  | _  => 0

/-- Total fuel-bounded cBPF evaluator matching Linux kernel `bpf_prog_run` (fails closed
    with `SECCOMP_RET_KILL_PROCESS` on out-of-bounds PC or exhausted fuel). -/
def evalBpfStep (prog : List BpfInsn) (d : SeccompData) : Nat → Nat → Nat → Nat
  | 0, _, _ => SECCOMP_RET_KILL_PROCESS
  | fuel + 1, pc, acc =>
    match prog[pc]? with
    | none => SECCOMP_RET_KILL_PROCESS
    | some insn =>
      match insn with
      | .ldW off       => evalBpfStep prog d fuel (pc + 1) (loadSeccompWord d off)
      | .jeqK k jt jf  =>
        let nextPc := if acc == k then pc + 1 + jt else pc + 1 + jf
        evalBpfStep prog d fuel nextPc acc
      | .jsetK k jt jf =>
        let nextPc := if (acc &&& k) != 0 then pc + 1 + jt else pc + 1 + jf
        evalBpfStep prog d fuel nextPc acc
      | .retK verdict  => verdict

/-- Execute a cBPF program starting at `pc = 0`, `A = 0`, with `fuel = prog.length`. -/
def evalBpf (prog : List BpfInsn) (d : SeccompData) : Nat :=
  evalBpfStep prog d prog.length 0 0

/-- Concrete 35-instruction Linux x86-64 `seccomp-bpf` filter — bit-for-bit identical to
    `rt_build_seccomp_bpf` in `src/xa_air_rt_w2_sb.aln` (enforced by automated parity gate in
    `bench/verify/run_verify.aln`):
    1. Enforce `arch == AUDIT_ARCH_X86_64` (blocks x32 / ia32 syscall-table confusion).
    2. Allow `read (0)` ONLY on stdin (`arg0Hi == 0 ∧ arg0Lo == 0`).
    3. Allow `write (1)` ONLY on stdout (`arg0Hi == 0 ∧ arg0Lo == 1`).
    4. Allow `mmap (9)` ONLY anonymous without `PROT_EXEC` and with `fd == -1`
       (`arg2Hi == 0 ∧ (arg2Lo &&& 4) == 0 ∧ (arg3Lo &&& 0x20) != 0 ∧ arg4Hi == 0xffffffff ∧ arg4Lo == 0xffffffff`).
    5. Allow `mprotect (10)` ONLY under W^X (`arg2Hi == 0 ∧ !((arg2Lo &&& 2) != 0 ∧ (arg2Lo &&& 4) != 0)`).
    6. Allow `munmap (11)`, `exit (60)`, `exit_group (231)`.
    7. Default-deny ALL other syscalls (including x32 `nr | 0x40000000`) with `SECCOMP_RET_KILL_PROCESS`. -/
def alienSeccompBpf : List BpfInsn :=
  [ -- [0..1] Architecture check
    .ldW 4,
    .jeqK AUDIT_ARCH_X86_64 0 32,
    -- [2..9] Syscall number dispatch
    .ldW 0,
    .jeqK SYS_READ 6 0,
    .jeqK SYS_WRITE 9 0,
    .jeqK SYS_MMAP 12 0,
    .jeqK SYS_MPROTECT 21 0,
    .jeqK SYS_MUNMAP 25 0,
    .jeqK SYS_EXIT 24 0,
    .jeqK SYS_EXIT_GROUP 23 24,
    -- [10..13] SYS_READ (0): arg0Hi == 0 && arg0Lo == 0
    .ldW 20,
    .jeqK 0 0 22,
    .ldW 16,
    .jeqK 0 19 20,
    -- [14..17] SYS_WRITE (1): arg0Hi == 0 && arg0Lo == 1
    .ldW 20,
    .jeqK 0 0 18,
    .ldW 16,
    .jeqK 1 15 16,
    -- [18..27] SYS_MMAP (9): arg2Hi == 0 && !(prot & PROT_EXEC) && (flags & MAP_ANONYMOUS) && fd == -1
    .ldW 36,
    .jeqK 0 0 14,
    .ldW 32,
    .jsetK PROT_EXEC 12 0,
    .ldW 40,
    .jsetK MAP_ANONYMOUS 0 10,
    .ldW 52,
    .jeqK MMAP_NO_FD_WORD 0 8,
    .ldW 48,
    .jeqK MMAP_NO_FD_WORD 5 6,
    -- [28..32] SYS_MPROTECT (10): arg2Hi == 0 && !((prot & PROT_WRITE) && (prot & PROT_EXEC))
    .ldW 36,
    .jeqK 0 0 4,
    .ldW 32,
    .jsetK PROT_WRITE 0 1,
    .jsetK PROT_EXEC 1 0,
    -- [33..34] Verdicts
    .retK SECCOMP_RET_ALLOW,
    .retK SECCOMP_RET_KILL_PROCESS
  ]

/-- High-level declarative specification of Alien's Tier 2 `seccomp-bpf` W^X + anonymous-mmap policy. -/
@[simp] def seccompSpec (d : SeccompData) : Nat :=
  if d.arch != AUDIT_ARCH_X86_64 then
    SECCOMP_RET_KILL_PROCESS
  else if d.nr == SYS_READ then
    if d.arg0Hi == 0 && d.arg0Lo == 0 then SECCOMP_RET_ALLOW else SECCOMP_RET_KILL_PROCESS
  else if d.nr == SYS_WRITE then
    if d.arg0Hi == 0 && d.arg0Lo == 1 then SECCOMP_RET_ALLOW else SECCOMP_RET_KILL_PROCESS
  else if d.nr == SYS_MMAP then
    if d.arg2Hi == 0 && (d.arg2Lo &&& PROT_EXEC) == 0 &&
       (d.arg3Lo &&& MAP_ANONYMOUS) != 0 &&
       d.arg4Hi == MMAP_NO_FD_WORD && d.arg4Lo == MMAP_NO_FD_WORD
    then SECCOMP_RET_ALLOW else SECCOMP_RET_KILL_PROCESS
  else if d.nr == SYS_MPROTECT then
    if d.arg2Hi == 0 && ((d.arg2Lo &&& PROT_WRITE) == 0 || (d.arg2Lo &&& PROT_EXEC) == 0)
    then SECCOMP_RET_ALLOW else SECCOMP_RET_KILL_PROCESS
  else if d.nr == SYS_MUNMAP || d.nr == SYS_EXIT || d.nr == SYS_EXIT_GROUP then
    SECCOMP_RET_ALLOW
  else
    SECCOMP_RET_KILL_PROCESS

/-- Theorem 9.1: Exact equivalence between the concrete 35-instruction cBPF filter
    `alienSeccompBpf` and the high-level policy specification `seccompSpec` for ALL inputs `d`. -/
theorem seccomp_bpf_eq_spec (d : SeccompData) :
    evalBpf alienSeccompBpf d = seccompSpec d := by
  unfold evalBpf alienSeccompBpf seccompSpec; simp only [List.length_cons, List.length_nil]
  unfold evalBpfStep; simp only [List.getElem?_cons_zero, loadSeccompWord]
  unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
  cases harch : (d.arch == AUDIT_ARCH_X86_64)
  . simp only [bne, harch, Bool.not_false, Bool.false_eq_true, reduceIte]; rfl
  . simp only [bne, harch, Bool.not_true, Bool.false_eq_true, reduceIte]
    unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
    unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; cases h0 : (d.nr == SYS_READ)
    . simp only [Bool.false_eq_true, reduceIte]
      unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; cases h1 : (d.nr == SYS_WRITE)
      . simp only [Bool.false_eq_true, reduceIte]
        unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; cases h9 : (d.nr == SYS_MMAP)
        . simp only [Bool.false_eq_true, reduceIte]
          unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
          cases h10 : (d.nr == SYS_MPROTECT)
          . simp only [Bool.false_eq_true, reduceIte]
            unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
            cases h11 : (d.nr == SYS_MUNMAP)
            . simp only [Bool.false_eq_true, Bool.false_or, reduceIte]
              unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
              cases h60 : (d.nr == SYS_EXIT)
              . simp only [Bool.false_eq_true, Bool.false_or, reduceIte]
                unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
                cases h231 : (d.nr == SYS_EXIT_GROUP); . simp only [Bool.false_eq_true, reduceIte]; rfl
                . simp only [reduceIte]; rfl
              . simp only [Bool.true_or, reduceIte]; rfl
            . simp only [Bool.true_or, reduceIte]; rfl
          . simp only [reduceIte]
            unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
            unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
            cases ha2h : (d.arg2Hi == 0); . simp only [Bool.false_eq_true, Bool.false_and, reduceIte]; rfl
            . simp only [Bool.true_and, reduceIte]
              unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
              unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
              cases hw : ((d.arg2Lo &&& PROT_WRITE) == 0)
              . simp only [bne, hw, Bool.not_false, Bool.false_or, reduceIte]
                unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
                cases hx : ((d.arg2Lo &&& PROT_EXEC) == 0)
                . simp only [bne, hx, Bool.not_false, Bool.false_eq_true, reduceIte]; rfl
                . simp only [bne, hx, Bool.not_true, Bool.false_eq_true, reduceIte]; rfl
              . simp only [bne, hw, Bool.not_true, Bool.true_or, Bool.false_eq_true, reduceIte]; rfl
        . simp only [reduceIte]
          unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
          unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; cases ha2h : (d.arg2Hi == 0)
          . simp only [Bool.false_eq_true, Bool.false_and, reduceIte]; rfl
          . simp only [Bool.true_and, reduceIte]
            unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
            unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
            cases hex : ((d.arg2Lo &&& PROT_EXEC) == 0)
            . simp only [bne, hex, Bool.not_false, Bool.false_and, Bool.false_eq_true, reduceIte]; rfl
            . simp only [bne, hex, Bool.not_true, Bool.true_and, Bool.false_eq_true, reduceIte]
              unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
              unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
              cases hanon : ((d.arg3Lo &&& MAP_ANONYMOUS) == 0)
              . simp only [bne, hanon, Bool.not_false, Bool.true_and, reduceIte]
                unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
                unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
                cases hfdh : (d.arg4Hi == MMAP_NO_FD_WORD)
                . simp only [Bool.false_and, Bool.false_eq_true, reduceIte]; rfl
                . simp only [Bool.true_and, reduceIte]
                  unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
                  unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
                  cases hfdl : (d.arg4Lo == MMAP_NO_FD_WORD); . simp only [Bool.false_eq_true, reduceIte]; rfl
                  . simp only [reduceIte]; rfl
              . simp only [bne, hanon, Bool.not_true, Bool.false_and, Bool.false_eq_true, reduceIte]; rfl
      . simp only [reduceIte]
        unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
        unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; cases ha0h : (d.arg0Hi == 0)
        . simp only [Bool.false_eq_true, Bool.false_and, reduceIte]; rfl
        . simp only [Bool.true_and, reduceIte]
          unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
          unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; cases ha0l : (d.arg0Lo == 1)
          (. simp only [Bool.false_eq_true, reduceIte]; rfl); . simp only [reduceIte]; rfl
    . simp only [reduceIte]
      unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
      unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; cases ha0h : (d.arg0Hi == 0)
      . simp only [Bool.false_eq_true, Bool.false_and, reduceIte]; rfl
      . simp only [Bool.true_and, reduceIte]
        unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, loadSeccompWord]
        unfold evalBpfStep; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; cases ha0l : (d.arg0Lo == 0)
        (. simp only [Bool.false_eq_true, reduceIte]; rfl); . simp only [reduceIte]; rfl

/-- Theorem 9.2: Non-x86-64 architecture (`d.arch ≠ AUDIT_ARCH_X86_64`) is unconditionally killed. -/
theorem seccomp_rejects_non_x86_64 (d : SeccompData) (h : d.arch ≠ AUDIT_ARCH_X86_64) :
    seccompSpec d = SECCOMP_RET_KILL_PROCESS := by
  unfold seccompSpec; have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr h; simp [hne]

/-- Theorem 9.3: `mmap` with `PROT_EXEC` set (`(d.arg2Lo &&& PROT_EXEC) ≠ 0`) is unconditionally killed. -/
theorem seccomp_forbids_exec_mmap (d : SeccompData)
    (hnr : d.nr = SYS_MMAP) (hex : (d.arg2Lo &&& PROT_EXEC) ≠ 0) :
    seccompSpec d = SECCOMP_RET_KILL_PROCESS := by
  unfold seccompSpec; rw [hnr]; have hf : ((d.arg2Lo &&& PROT_EXEC) == 0) = false := beq_false_of_ne hex
  by_cases ha : d.arch = AUDIT_ARCH_X86_64; . rw [ha]; simp [hf, SYS_MMAP, SYS_READ, SYS_WRITE]
  . have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr ha; simp [hne]

/-- Theorem 9.4: `mprotect` enforces W^X — any simultaneous `PROT_WRITE` and `PROT_EXEC`
    request is unconditionally killed. -/
theorem seccomp_enforces_wx_mprotect (d : SeccompData)
    (hnr : d.nr = SYS_MPROTECT)
    (hw : (d.arg2Lo &&& PROT_WRITE) ≠ 0)
    (hx : (d.arg2Lo &&& PROT_EXEC) ≠ 0) :
    seccompSpec d = SECCOMP_RET_KILL_PROCESS := by
  unfold seccompSpec; rw [hnr]; have hwf : ((d.arg2Lo &&& PROT_WRITE) == 0) = false := beq_false_of_ne hw
  have hxf : ((d.arg2Lo &&& PROT_EXEC) == 0) = false := beq_false_of_ne hx; by_cases ha : d.arch = AUDIT_ARCH_X86_64
  . rw [ha]; simp [hwf, hxf, SYS_MPROTECT, SYS_MMAP, SYS_READ, SYS_WRITE]
  . have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr ha; simp [hne]

/-- Theorem 9.5: `read` is allowed ONLY on stdin (`fd == 0`, i.e., `arg0Hi = 0 ∧ arg0Lo = 0`). -/
theorem seccomp_read_only_stdin (d : SeccompData)
    (hnr : d.nr = SYS_READ) (hallow : seccompSpec d = SECCOMP_RET_ALLOW) :
    d.arg0Hi = 0 ∧ d.arg0Lo = 0 := by
  unfold seccompSpec at hallow; rw [hnr] at hallow; by_cases ha : d.arch = AUDIT_ARCH_X86_64
  . rw [ha] at hallow; simp only [bne_self_eq_false, Bool.false_eq_true, reduceIte, beq_self_eq_true] at hallow
    split at hallow; . rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond
    . exact absurd hallow (by decide)
  . have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr ha; simp only [hne, reduceIte] at hallow
    exact absurd hallow (by decide +kernel)

/-- Theorem 9.6: `write` is allowed ONLY on stdout (`fd == 1`, i.e., `arg0Hi = 0 ∧ arg0Lo = 1`). -/
theorem seccomp_write_only_stdout (d : SeccompData)
    (hnr : d.nr = SYS_WRITE) (hallow : seccompSpec d = SECCOMP_RET_ALLOW) :
    d.arg0Hi = 0 ∧ d.arg0Lo = 1 := by
  unfold seccompSpec at hallow; rw [hnr] at hallow; by_cases ha : d.arch = AUDIT_ARCH_X86_64
  . rw [ha] at hallow
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      show (SYS_WRITE == SYS_READ) = false from rfl, beq_self_eq_true] at hallow
    split at hallow; . rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond
    . exact absurd hallow (by decide)
  . have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr ha; simp only [hne, reduceIte] at hallow
    exact absurd hallow (by decide +kernel)

/-- Theorem 9.7: All dangerous filesystem, network, process, and debugging syscalls
    (`open=2`, `openat=257`, `socket=41`, `connect=42`, `execve=59`, `fork=57`,
     `clone=56`, `ptrace=101`, `unlink=87`) unconditionally return `SECCOMP_RET_KILL_PROCESS`. -/
theorem seccomp_denies_dangerous_syscalls (d : SeccompData)
    (hnr : d.nr = 2 ∨ d.nr = 257 ∨ d.nr = 41 ∨ d.nr = 42 ∨
           d.nr = 59 ∨ d.nr = 57 ∨ d.nr = 56 ∨ d.nr = 101 ∨ d.nr = 87) :
    seccompSpec d = SECCOMP_RET_KILL_PROCESS := by
  unfold seccompSpec; by_cases ha : d.arch = AUDIT_ARCH_X86_64
  . rw [ha]; rcases hnr with h | h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
  . have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr ha; simp [hne]

/-- Corollary 9.7b: Concrete `alienSeccompBpf` bytecode directly forbids `PROT_EXEC` `mmap`. -/
theorem seccomp_bpf_forbids_exec_mmap (d : SeccompData)
    (hnr : d.nr = SYS_MMAP) (hex : (d.arg2Lo &&& PROT_EXEC) ≠ 0) :
    evalBpf alienSeccompBpf d = SECCOMP_RET_KILL_PROCESS := by
  rw [seccomp_bpf_eq_spec]; exact seccomp_forbids_exec_mmap d hnr hex

/-- Corollary 9.7c: Concrete `alienSeccompBpf` bytecode directly enforces W^X on `mprotect`. -/
theorem seccomp_bpf_enforces_wx_mprotect (d : SeccompData)
    (hnr : d.nr = SYS_MPROTECT)
    (hw : (d.arg2Lo &&& PROT_WRITE) ≠ 0)
    (hx : (d.arg2Lo &&& PROT_EXEC) ≠ 0) :
    evalBpf alienSeccompBpf d = SECCOMP_RET_KILL_PROCESS := by
  rw [seccomp_bpf_eq_spec]; exact seccomp_enforces_wx_mprotect d hnr hw hx

/-- Theorem 9.7d: Concrete `alienSeccompBpf` bytecode allows `mmap` ONLY when `MAP_ANONYMOUS`
    (`0x20`) is set in `arg3Lo` AND `fd = -1` (`arg4Hi = 0xffffffff ∧ arg4Lo = 0xffffffff`),
    forbidding file-backed mappings of any descriptor. -/
theorem seccomp_mmap_requires_anon_and_no_fd (d : SeccompData)
    (hnr : d.nr = SYS_MMAP)
    (hallow : evalBpf alienSeccompBpf d = SECCOMP_RET_ALLOW) :
    (d.arg3Lo &&& 0x20) ≠ 0 ∧ d.arg4Hi = 0xffffffff ∧ d.arg4Lo = 0xffffffff := by
  rw [seccomp_bpf_eq_spec] at hallow; unfold seccompSpec at hallow; rw [hnr] at hallow
  by_cases ha : d.arch = AUDIT_ARCH_X86_64
  . rw [ha] at hallow
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      show (SYS_MMAP == SYS_READ) = false from rfl,
      show (SYS_MMAP == SYS_WRITE) = false from rfl,
      beq_self_eq_true] at hallow
    split at hallow
    . rename_i hcond; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
      exact ⟨hcond.1.1.2, hcond.1.2, hcond.2⟩
    . exact absurd hallow (by decide)
  . have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr ha; simp only [hne, reduceIte] at hallow
    exact absurd hallow (by decide +kernel)

/-- Theorem 9.7e (Universal Default-Deny Allowlist): For EVERY possible `SeccompData` input `d`,
    `alienSeccompBpf` returns `SECCOMP_RET_ALLOW` ONLY if `d.arch = AUDIT_ARCH_X86_64` AND
    `d.nr ∈ {0, 1, 9, 10, 11, 60, 231}` — ruling out ALL unlisted syscalls. -/
theorem seccomp_allow_characterization (d : SeccompData)
    (hallow : evalBpf alienSeccompBpf d = SECCOMP_RET_ALLOW) :
    d.arch = AUDIT_ARCH_X86_64 ∧
    (d.nr = 0 ∨ d.nr = 1 ∨ d.nr = 9 ∨ d.nr = 10 ∨ d.nr = 11 ∨ d.nr = 60 ∨ d.nr = 231) := by
  rw [seccomp_bpf_eq_spec] at hallow; unfold seccompSpec at hallow; by_cases ha : d.arch = AUDIT_ARCH_X86_64
  . refine .intro ha ?_; rw [ha] at hallow; simp only [bne_self_eq_false, Bool.false_eq_true, reduceIte] at hallow
    by_cases h0 : d.nr = 0; . exact Or.inl h0
    . by_cases h1 : d.nr = 1; . exact Or.inr (Or.inl h1)
      . by_cases h9 : d.nr = 9; . exact Or.inr (Or.inr (Or.inl h9))
        . by_cases h10 : d.nr = 10; . exact Or.inr (Or.inr (Or.inr (Or.inl h10)))
          . by_cases h11 : d.nr = 11; . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
            . by_cases h60 : d.nr = 60; . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60)))))
              . by_cases h231 : d.nr = 231; . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h231)))))
                . have b0 : (d.nr == SYS_READ) = false := beq_false_of_ne h0
                  have b1 : (d.nr == SYS_WRITE) = false := beq_false_of_ne h1
                  have b9 : (d.nr == SYS_MMAP) = false := beq_false_of_ne h9
                  have b10 : (d.nr == SYS_MPROTECT) = false := beq_false_of_ne h10
                  have b11 : (d.nr == SYS_MUNMAP) = false := beq_false_of_ne h11
                  have b60 : (d.nr == SYS_EXIT) = false := beq_false_of_ne h60
                  have b231 : (d.nr == SYS_EXIT_GROUP) = false := beq_false_of_ne h231
                  simp only [b0, b1, b9, b10, b11, b60, b231, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hallow
                  exact absurd hallow (by decide +kernel)
  . have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr ha; simp only [hne, reduceIte] at hallow
    exact absurd hallow (by decide +kernel)

/-- Theorem 9.7f: Any x32 ABI syscall (`d.nr = rawNr ||| 0x40000000`) is unconditionally killed
    by `alienSeccompBpf` because bit 30 is set and no allowlisted syscall has bit 30 set. -/
theorem seccomp_kills_x32_syscalls (d : SeccompData) (rawNr : Nat)
    (hx32 : d.nr = rawNr ||| 0x40000000) :
    evalBpf alienSeccompBpf d = SECCOMP_RET_KILL_PROCESS := by
  have hbit30 : d.nr.testBit 30 = true := by grind
  have hne_all : forall k : Nat, k.testBit 30 = false -> Ne d.nr k := by grind
  have b0 : (d.nr == SYS_READ) = false := beq_false_of_ne (hne_all 0 (by decide +kernel))
  have b1 : (d.nr == SYS_WRITE) = false := beq_false_of_ne (hne_all 1 (by decide +kernel))
  have b9 : (d.nr == SYS_MMAP) = false := beq_false_of_ne (hne_all 9 (by decide +kernel))
  have b10 : (d.nr == SYS_MPROTECT) = false := beq_false_of_ne (hne_all 10 (by decide +kernel))
  have b11 : (d.nr == SYS_MUNMAP) = false := beq_false_of_ne (hne_all 11 (by decide +kernel))
  have b60 : (d.nr == SYS_EXIT) = false := beq_false_of_ne (hne_all 60 (by decide +kernel))
  have b231 : (d.nr == SYS_EXIT_GROUP) = false := beq_false_of_ne (hne_all 231 (by decide +kernel))
  rw [seccomp_bpf_eq_spec]; unfold seccompSpec; by_cases ha : d.arch = AUDIT_ARCH_X86_64
  . rw [ha]
    simp only [bne_self_eq_false, b0, b1, b9, b10, b11, b60, b231, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  . have hne : (d.arch != AUDIT_ARCH_X86_64) = true := bne_iff_ne.mpr ha; simp only [hne, reduceIte]


/-! --- Tier 1 Sandbox Hardening Invariants (D3, E1, H2) --- -/

/-- Byte-budgeted evacuation trace modeling `rt_jit_evacuate_val`:
    starts with remaining byte budget `rem` and cumulative evacuated byte count `total`,
    charging each copied object's size `sz` before allocating in host heap, and trapping
    (`none` = `rt_sandbox_mem_err`) immediately whenever `sz > rem`. -/
@[simp] def evacRun : Nat → Nat → List Nat → Option (Nat × Nat)
  | rem, total, [] => some (rem, total)
  | rem, total, sz :: rest =>
    if sz ≤ rem then evacRun (rem - sz) (total + sz) rest else none
private theorem evacRun_conserves_budget (rem total : Nat) (sizes : List Nat) (rem' total' : Nat)
    (hrun : evacRun rem total sizes = some (rem', total')) : rem' + total' = rem + total := by
  induction sizes generalizing rem total with
  | nil =>
    simp only [evacRun, Option.some.injEq, Prod.mk.injEq] at hrun; cases hrun; rename_i hT1 hT2; subst hT1; subst hT2
    rfl
  | cons sz rest ih =>
    simp only [evacRun] at hrun; split at hrun; . rename_i hle; have hrec := ih (rem - sz) (total + sz) hrun; omega
    . cases hrun

/-- Theorem 9.8 (D3): Byte-budget tracking `rem` in `rt_jit_evacuate_val` guarantees that
    for ANY evacuation sequence `sizes` completing from initial budget `maxMem`, the total
    evacuated bytes `total'` satisfy `total' ≤ maxMem` (ruling out 360B -> 4 GiB DAG amplification). -/
theorem evac_budget_sound (maxMem : Nat) (sizes : List Nat) (rem' total' : Nat)
    (hrun : evacRun maxMem 0 sizes = some (rem', total')) :
    total' ≤ maxMem := by
  have hcons := evacRun_conserves_budget maxMem 0 sizes rem' total' hrun; omega

/-- Theorem 9.8b (D3 trap): Any evacuation sequence whose total size exceeds `maxMem`
    MUST trap (`evacRun maxMem 0 sizes = none`). -/
theorem evac_budget_traps_oversize (maxMem : Nat) (sizes : List Nat)
    (hover : sizes.sum > maxMem) :
    evacRun maxMem 0 sizes = none := by
  have haux : ∀ (rem total : Nat) (xs : List Nat), xs.sum > rem → evacRun rem total xs = none := by
    intro rem total xs; induction xs generalizing rem total with
    | nil => intro h; simp at h | cons sz rest ih =>
      intro hgt; simp only [List.sum_cons] at hgt; simp only [evacRun]; split
      (. rename_i hle; exact ih (rem - sz) (total + sz) (by omega)); . rfl
  exact haux maxMem 0 sizes hover

/-- Argument register bank state at a direct call site:
    the caller populates slots `0 .. passedArgs - 1` (`some v`), while every slot `≥ passedArgs`
    remains uninitialized (`none` = stale host register value). -/
structure CallRegs where
  passedArgs    : Nat
  expectedArity : Nat
  regVal        : Nat → Option Nat
  initSpec      : ∀ i : Nat, i < passedArgs ↔ (regVal i).isSome = true

/-- Direct-call arity check matching compiler/runtime validation before entering callee prologue
    (forbids under-application that would read uninitialized argument registers `rsi..r9`). -/
@[simp] def directCallAllowed (passedArgs expectedArity : Nat) : Bool :=
  passedArgs == expectedArity

/-- Theorem 9.9 (E1): When `directCallAllowed cr.passedArgs cr.expectedArity = true`,
    `cr.passedArgs = cr.expectedArity` AND every callee parameter index `i < cr.expectedArity`
    reads an initialized passed argument (`∃ v, cr.regVal i = some v`, zero uninitialized
    register capture); conversely, any under-application (`passedArgs < expectedArity`) has an
    uninitialized register slot and is rejected (`directCallAllowed = false`). -/
theorem arity_check_sound (cr : CallRegs) :
    (directCallAllowed cr.passedArgs cr.expectedArity = true →
      cr.passedArgs = cr.expectedArity ∧
      ∀ i : Nat, i < cr.expectedArity → ∃ v : Nat, cr.regVal i = some v) ∧
    (cr.passedArgs < cr.expectedArity →
      directCallAllowed cr.passedArgs cr.expectedArity = false ∧
      cr.regVal cr.passedArgs = none) := by
  constructor
  . intro hall; have heq : cr.passedArgs = cr.expectedArity := beq_iff_eq.mp hall; refine .intro heq (fun i hi => ?_)
    have hlt : i < cr.passedArgs := heq ▸ hi
    have hsome : (cr.regVal i).isSome = true := (cr.initSpec i).mp hlt
    cases hreg : cr.regVal i with | none => rw [hreg] at hsome; cases hsome | some v => exact .intro v rfl
  . intro hlt; refine .intro (beq_false_of_ne (Nat.ne_of_lt hlt)) ?_; cases hreg : cr.regVal cr.passedArgs with
    | none => rfl | some v =>
      have hsome : (cr.regVal cr.passedArgs).isSome = true := by rw [hreg]; rfl
      have hbad : cr.passedArgs < cr.passedArgs := (cr.initSpec cr.passedArgs).mpr hsome
      exact absurd hbad (Nat.lt_irrefl _)

/-- Immediate `nil` tagged word (`7` = `0b111`), which is never a heap or JIT-arena pointer. -/
abbrev TAG_NIL : Nat := 7

/-- Predicate identifying an address residing inside a JIT sandbox arena `[arenaLo, arenaHi)`. -/
@[simp] def inJitArena (arenaLo arenaHi w : Nat) : Prop :=
  arenaLo ≤ w ∧ w < arenaHi

/-- TLS MultiVal state scanned by the copying GC:
    - `mvCount` (`gs:[216]`): extra return-value count (integer, scrubbed to `0`)
    - `slot232..slot256` (`gs:[232..256]`): the 4 MultiVal GC root slots (scrubbed to `TAG_NIL = 7`). -/
structure TlsMvRoots where
  mvCount : Nat
  slot232 : Nat
  slot240 : Nat
  slot248 : Nat
  slot256 : Nat
  deriving DecidableEq, Repr
@[simp] def TlsMvRoots.gcRootSlots (r : TlsMvRoots) : List Nat :=
  [r.slot232, r.slot240, r.slot248, r.slot256]

/-- Scrub TLS MultiVal state before `munmap` of the sandbox JIT arena:
    zeroes `mvCount` (`gs:[216] := 0`) and sets all 4 GC root slots (`gs:[232..256]`)
    to immediate `nil` (`TAG_NIL = 7`). -/
@[simp] def scrubMvRoots (_r : TlsMvRoots) : TlsMvRoots :=
  { mvCount := 0
    slot232 := TAG_NIL
    slot240 := TAG_NIL
    slot248 := TAG_NIL
    slot256 := TAG_NIL }

/-- Theorem 9.10 (H2): Scrubbing TLS MultiVal state zeroes `mvCount` (`gs:[216] = 0`) and
    scrubs all 4 GC root slots (`gs:[232..256]`) to immediate `nil` (`7`), guaranteeing that
    for EVERY valid mmap'd JIT arena `[arenaLo, arenaHi)` (`arenaLo > 7`), `mvCount = 0` AND
    ZERO JIT-arena pointers remain in ANY MultiVal GC root slot after `munmap` (every root
    carries immediate low-tag `7`, never a heap pointer tag `1..6`). -/
theorem mv_roots_scrub_sound (r : TlsMvRoots) (arenaLo arenaHi : Nat)
    (hlo : arenaLo > TAG_NIL) :
    (scrubMvRoots r).mvCount = 0 ∧
    ∀ w ∈ (scrubMvRoots r).gcRootSlots,
      ¬ inJitArena arenaLo arenaHi w ∧ w % 8 = TAG_NIL := by
  refine .intro rfl ?_; intro w hw
  simp only [scrubMvRoots, TlsMvRoots.gcRootSlots, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact .intro (fun (.intro hle _) => by omega) rfl


/-! ============================================================================
    Invariant 10: FBIP In-Place List Reversal (`rt_fbip_reverse`) &
                  8-Byte SWAR ASCII Lowercase Invariance (`rt_hash_lower`)
    ============================================================================ -/

/-! --- Invariant 10a: Hybrid Nursery In-Place / OldGen Suffix-Copy List Reversal --- -/

abbrev RAddr := Nat

inductive RVal where
  | nil : RVal
  | int : Int → RVal
  | ptr : RAddr → RVal
  deriving DecidableEq, Repr

structure RCell where
  hd : RVal
  tl : RVal
  deriving DecidableEq, Repr

/-- Cons-cell heap mapping addresses to optional `(hd, tl)` cells with nursery bump pointer `bump`. -/
structure RHeap where
  cells : Nat → Option RCell
  bump  : Nat
@[simp] def RHeap.read (h : RHeap) (a : Nat) : Option RCell := h.cells a
@[simp] def RHeap.writeCell (h : RHeap) (a : Nat) (c : RCell) : RHeap :=
  { h with cells := fun x => if x == a then some c else h.cells x }
@[simp] def RHeap.allocCell (h : RHeap) (hd tl : RVal) : RVal × RHeap :=
  (.ptr h.bump,
   { cells := fun x => if x == h.bump then some ⟨hd, tl⟩ else h.cells x,
     bump  := h.bump + 1 })

/-- Nursery address interval predicate `[lo, hi)`. -/
@[simp] def inNurseryRange (lo hi a : Nat) : Bool :=
  decide (lo ≤ a ∧ a < hi)

/-- Fresh-nursery suffix-copy loop used once an oldgen/const cell outside `[lo, hi)` is reached
    (and as the pure copy reference `revCopy` when invoked from the start). -/
def revCopyLoop (hi : Nat) (fuel : Nat) (h : RHeap) (cur acc : RVal) : Option (RVal × RHeap) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match cur with
    | .nil => some (acc, h)
    | .int _ => none
    | .ptr a =>
      match h.read a with
      | none => none
      | some c =>
        if h.bump < hi then
          let (p, h1) := h.allocCell c.hd acc
          revCopyLoop hi fuel' h1 c.tl p
        else
          none

/-- Hybrid FBIP list reversal (`rt_fbip_reverse`):
    flips `cdr` pointers in-place while `addr ∈ [lo, hi)`, and switches to allocating fresh
    nursery conses via `revCopyLoop` for the remaining suffix once an address outside `[lo, hi)`
    is encountered. -/
def fbipRevLoop (lo hi : Nat) (fuel : Nat) (h : RHeap) (cur acc : RVal) : Option (RVal × RHeap) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match cur with
    | .nil => some (acc, h)
    | .int _ => none
    | .ptr a =>
      match h.read a with
      | none => none
      | some c =>
        if inNurseryRange lo hi a then
          let h1 := h.writeCell a ⟨c.hd, acc⟩
          fbipRevLoop lo hi fuel' h1 c.tl (.ptr a)
        else
          revCopyLoop hi fuel h cur acc
@[simp] def fbipRev (lo hi : Nat) (fuel : Nat) (h : RHeap) (xs : RVal) : Option (RVal × RHeap) :=
  fbipRevLoop lo hi fuel h xs .nil
@[simp] def revCopy (hi : Nat) (fuel : Nat) (h : RHeap) (xs : RVal) : Option (RVal × RHeap) :=
  revCopyLoop hi fuel h xs .nil

/-- Fuel-bounded list reader for concrete observation and equivalence statements. -/
def readList (h : RHeap) (fuel : Nat) (v : RVal) : Option (List RVal) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match v with
    | .nil => some []
    | .int _ => none
    | .ptr a =>
      match h.read a with
      | none => none
      | some c =>
        match readList h fuel' c.tl with
        | none => none
        | some xs => some (c.hd :: xs)

/-- Acyclic cons spine in heap `h` starting at `v`, visiting distinct addresses `addrs`,
    and yielding element values `xs`. -/
inductive HasList (h : RHeap) : RVal → List Nat → List RVal → Prop where
  | nil : HasList h .nil [] []
  | cons {a : Nat} {hd tl : RVal} {addrs : List Nat} {xs : List RVal} :
      h.read a = some ⟨hd, tl⟩ →
      a ∉ addrs →
      HasList h tl addrs xs →
      HasList h (.ptr a) (a :: addrs) (hd :: xs)

/-- Nursery bump-pointer invariant: `lo ≤ h.bump`, and every nursery address `≥ h.bump`
    within `[lo, hi)` is unallocated (`none`). -/
def NurseryBumpValid (lo hi : Nat) (h : RHeap) : Prop :=
  lo ≤ h.bump ∧ ∀ a : Nat, lo ≤ a → a < hi → h.bump ≤ a → h.read a = none

/-- Exact number of suffix cons cells allocated once an address outside `[lo, hi)` is hit. -/
@[simp] def suffixCopyLen (lo hi : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => if inNurseryRange lo hi a then suffixCopyLen lo hi rest else rest.length + 1
private theorem RHeap.read_writeCell_self (h : RHeap) (a : Nat) (c : RCell) : (h.writeCell a c).read a = some c := by
  simp [RHeap.read, RHeap.writeCell]
private theorem RHeap.read_writeCell_ne (h : RHeap) {a b : Nat} (hne : b ≠ a) (c : RCell) :
    (h.writeCell a c).read b = h.read b := by
  simp only [RHeap.read, RHeap.writeCell]; split; (. rename_i heq; exact absurd (beq_iff_eq.mp heq) hne); . rfl
private theorem RHeap.read_allocCell_self (h : RHeap) (hd tl : RVal) :
    (h.allocCell hd tl).2.read h.bump = some ⟨hd, tl⟩ := by
  simp [RHeap.read, RHeap.allocCell]
private theorem RHeap.read_allocCell_ne (h : RHeap) {b : Nat} (hne : b ≠ h.bump) (hd tl : RVal) :
    (h.allocCell hd tl).2.read b = h.read b := by
  simp only [RHeap.read, RHeap.allocCell]; split; (. rename_i heq; exact absurd (beq_iff_eq.mp heq) hne); . rfl
private theorem HasList.length_eq {h : RHeap} {v : RVal} {addrs : List Nat} {xs : List RVal}
    (hl : HasList h v addrs xs) : addrs.length = xs.length := by
  induction hl with | nil => rfl | cons _ _ _ ih => simp [ih]
private theorem HasList.read_some_of_mem {h : RHeap} {v : RVal} {addrs : List Nat} {xs : List RVal}
    (hl : HasList h v addrs xs) {x : Nat} (hx : x ∈ addrs) :
    ∃ c, h.read x = some c := by
  induction hl with
  | nil => simp at hx | cons ha _ _ ih =>
    simp only [List.mem_cons] at hx; (rcases hx with rfl | hrest); (. exact .intro _ ha); . exact ih hrest
private theorem HasList.mono_writeCell {h : RHeap} {v : RVal} {addrs : List Nat} {xs : List RVal}
    (hl : HasList h v addrs xs) {a : Nat} (hnotin : a ∉ addrs) (c : RCell) :
    HasList (h.writeCell a c) v addrs xs := by
  induction hl with
  | nil => exact HasList.nil | @cons a' hd' tl' restAddrs restXs ha hno htl ih =>
    have hne : a' ≠ a := fun heq => hnotin (heq ▸ List.mem_cons_self)
    have hnot_tl : a ∉ restAddrs := fun hm => hnotin (List.mem_cons_of_mem _ hm)
    exact HasList.cons ((RHeap.read_writeCell_ne h hne c).trans ha) hno (ih hnot_tl)
private theorem HasList.mono_allocCell {h : RHeap} {v : RVal} {addrs : List Nat} {xs : List RVal}
    (hl : HasList h v addrs xs) (hunalloc : h.read h.bump = none) (hd tl : RVal) :
    HasList (h.allocCell hd tl).2 v addrs xs := by
  induction hl with
  | nil => exact HasList.nil | @cons a' hd' tl' restAddrs restXs ha hno htl ih =>
    (have hne : Ne a' h.bump := by grind); exact HasList.cons ((RHeap.read_allocCell_ne h hne hd tl).trans ha) hno ih
private theorem HasList.readList_eq {h : RHeap} {v : RVal} {addrs : List Nat} {xs : List RVal}
    (hl : HasList h v addrs xs) :
    ∀ fuel, fuel ≥ addrs.length + 1 → readList h fuel v = some xs := by
  induction hl with
  | nil => intro fuel hf; cases fuel with | zero => omega | succ f => rfl
  | @cons a' hd' tl' restAddrs restXs ha _ _ ih =>
    intro fuel hf; cases fuel with
    | zero => omega | succ f =>
      have hlen : (a' :: restAddrs).length = restAddrs.length + 1 := rfl; rw [hlen] at hf
      (have hf' : f >= restAddrs.length + 1 := by omega); simp only [readList, ha, ih f hf']
private theorem revCopyLoop_correct (lo hi : Nat) :
    ∀ (fuel : Nat) {h : RHeap} {cur : RVal} {curAddrs : List Nat} {curXs : List RVal}
      {acc : RVal} {accAddrs : List Nat} {accXs : List RVal},
      HasList h cur curAddrs curXs →
      HasList h acc accAddrs accXs →
      NurseryBumpValid lo hi h →
      h.bump + curAddrs.length ≤ hi →
      fuel ≥ curAddrs.length + 1 →
      ∃ res h' resAddrs,
        revCopyLoop hi fuel h cur acc = some (res, h') ∧
        HasList h' res resAddrs (curXs.reverse ++ accXs) ∧
        NurseryBumpValid lo hi h'
  | 0, _, _, _, _, _, _, _, _, _, _, _, hf => by omega
  | f + 1, h, cur, curAddrs, curXs, acc, accAddrs, accXs, hcur, hacc, hnur, hcap, hf => by
    cases hcur with
    | nil =>
      exact ⟨acc, h, accAddrs, rfl, by simpa using hacc, hnur⟩
    | @cons a hd tl restAddrs restXs ha _ htl =>
      have hlen : (a :: restAddrs).length = restAddrs.length + 1 := rfl
      rw [hlen] at hcap hf
      have hblt : h.bump < hi := by omega
      have hf' : f ≥ restAddrs.length + 1 := by omega
      have hcap' : h.bump + 1 + restAddrs.length ≤ hi := by omega
      have hunalloc : h.read h.bump = none := hnur.2 h.bump hnur.1 hblt (Nat.le_refl _)
      have hnot_acc : h.bump ∉ accAddrs := by
        intro hm
        rcases HasList.read_some_of_mem hacc hm with ⟨c, hc⟩
        rw [hunalloc] at hc; cases hc
      let h1 := (h.allocCell hd acc).2
      have h1bump : h1.bump = h.bump + 1 := rfl
      have htl1 : HasList h1 tl restAddrs restXs := HasList.mono_allocCell htl hunalloc hd acc
      have hacc1 : HasList h1 (.ptr h.bump) (h.bump :: accAddrs) (hd :: accXs) :=
        HasList.cons (RHeap.read_allocCell_self h hd acc) hnot_acc (HasList.mono_allocCell hacc hunalloc hd acc)
      have hnur1 : NurseryBumpValid lo hi h1 := by
        refine ⟨by rw [h1bump]; have := hnur.1; omega, fun x hxlo hxhi hxge => ?_⟩
        rw [h1bump] at hxge; (have hxb : Ne x h.bump := by omega); rw [RHeap.read_allocCell_ne h hxb hd acc]
        exact hnur.2 x hxlo hxhi (by omega)
      have hcap1 : h1.bump + restAddrs.length ≤ hi := by rw [h1bump]; exact hcap'
      rcases revCopyLoop_correct lo hi f htl1 hacc1 hnur1 hcap1 hf' with
        ⟨res, h', resAddrs, hrun, hres, hnur'⟩
      refine ⟨res, h', resAddrs, ?_, ?_, hnur'⟩
      . simp only [revCopyLoop, ha, hblt, reduceIte]; exact hrun
      . simpa [List.reverse_cons, List.append_assoc] using hres
private theorem fbipRevLoop_correct (lo hi : Nat) :
    ∀ (fuel : Nat) {h : RHeap} {cur : RVal} {curAddrs : List Nat} {curXs : List RVal}
      {acc : RVal} {accAddrs : List Nat} {accXs : List RVal},
      HasList h cur curAddrs curXs →
      HasList h acc accAddrs accXs →
      (∀ x ∈ curAddrs, x ∉ accAddrs) →
      NurseryBumpValid lo hi h →
      h.bump + suffixCopyLen lo hi curAddrs ≤ hi →
      fuel ≥ curAddrs.length + 1 →
      ∃ res h' resAddrs,
        fbipRevLoop lo hi fuel h cur acc = some (res, h') ∧
        HasList h' res resAddrs (curXs.reverse ++ accXs)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hf => by omega
  | f + 1, h, cur, curAddrs, curXs, acc, accAddrs, accXs, hcur, hacc, hdisj, hnur, hcap, hf => by
    cases hcur with
    | nil =>
      exact ⟨acc, h, accAddrs, rfl, by simpa using hacc⟩
    | @cons a hd tl restAddrs restXs ha hnotin htl =>
      have hlen : (a :: restAddrs).length = restAddrs.length + 1 := rfl
      rw [hlen] at hf
      by_cases hin : inNurseryRange lo hi a = true
      · have hnot_acc : a ∉ accAddrs := hdisj a List.mem_cons_self
        let h1 := h.writeCell a ⟨hd, acc⟩
        have h1bump : h1.bump = h.bump := rfl
        have htl1 : HasList h1 tl restAddrs restXs :=
          HasList.mono_writeCell htl hnotin ⟨hd, acc⟩
        have hacc1 : HasList h1 (.ptr a) (a :: accAddrs) (hd :: accXs) :=
          HasList.cons (RHeap.read_writeCell_self h a ⟨hd, acc⟩) hnot_acc
            (HasList.mono_writeCell hacc hnot_acc ⟨hd, acc⟩)
        have hdisj1 : ∀ x ∈ restAddrs, x ∉ a :: accAddrs := by
          intro x hx; simp only [List.mem_cons, not_or]
          exact ⟨fun heq => hnotin (heq ▸ hx), hdisj x (List.mem_cons_of_mem _ hx)⟩
        have hnur1 : NurseryBumpValid lo hi h1 := by
          have halo : lo <= a := (decide_eq_true_eq.mp hin).1; have hahi : a < hi := (decide_eq_true_eq.mp hin).2
          have hab : a < h.bump := by
            (rcases Nat.lt_or_ge a h.bump with hlt | hge); . exact hlt
            . have hnone := hnur.2 a halo hahi hge; rw [hnone] at ha; cases ha
          refine ⟨hnur.1, fun x hxlo hxhi hxge => ?_⟩
          have hxa : x ≠ a := by omega
          rw [RHeap.read_writeCell_ne h hxa ⟨hd, acc⟩]
          exact hnur.2 x hxlo hxhi hxge
        have hcap1 : h1.bump + suffixCopyLen lo hi restAddrs ≤ hi := by
          simp only [suffixCopyLen, hin, reduceIte] at hcap; rw [h1bump]; exact hcap
        have hf' : f ≥ restAddrs.length + 1 := by omega
        rcases fbipRevLoop_correct lo hi f htl1 hacc1 hdisj1 hnur1 hcap1 hf' with
          ⟨res, h', resAddrs, hrun, hres⟩
        refine ⟨res, h', resAddrs, ?_, ?_⟩
        . simp only [fbipRevLoop, ha, hin, reduceIte]; exact hrun
        . simpa [List.reverse_cons, List.append_assoc] using hres
      . have hinf : inNurseryRange lo hi a = false := Bool.eq_false_iff.mpr hin
        simp only [suffixCopyLen, hinf, Bool.false_eq_true, ↓reduceIte] at hcap
        have hcap_suf : h.bump + (a :: restAddrs).length <= hi := by rw [hlen]; exact hcap
        have hcur' : HasList h (.ptr a) (a :: restAddrs) (hd :: restXs) := HasList.cons ha hnotin htl
        have hf' : f + 1 ≥ (a :: restAddrs).length + 1 := by rw [hlen]; exact hf
        rcases revCopyLoop_correct lo hi (f + 1) hcur' hacc hnur hcap_suf hf' with
          ⟨res, h', resAddrs, hrun, hres, _⟩
        refine ⟨res, h', resAddrs, ?_, hres⟩
        simp only [fbipRevLoop, ha, hinf, Bool.false_eq_true, reduceIte]; exact hrun

/-- Theorem 10.1: Functional equivalence of `rt_fbip_reverse` — for ALL acyclic lists and ALL
    nursery/oldgen address splits, hybrid nursery in-place flipping + oldgen suffix copy
    produces a valid acyclic spine whose read-back list equals `xs.reverse`. -/
theorem fbip_reverse_eq_list_reverse
    {lo hi fuel : Nat} {h : RHeap} {v : RVal} {addrs : List Nat} {xs : List RVal}
    (hl : HasList h v addrs xs)
    (hnur : NurseryBumpValid lo hi h)
    (hcap : h.bump + suffixCopyLen lo hi addrs ≤ hi)
    (hf : fuel ≥ addrs.length + 1) :
    ∃ res h' resAddrs,
      fbipRev lo hi fuel h v = some (res, h') ∧
      HasList h' res resAddrs xs.reverse ∧
      (∀ f ≥ xs.length + 1, readList h' f res = some xs.reverse) := by
  rcases fbipRevLoop_correct lo hi fuel hl HasList.nil (fun _ _ => by simp) hnur hcap hf with
    ⟨res, h', resAddrs, hrun, hres⟩
  rw [List.append_nil] at hres; have hlen : resAddrs.length = xs.reverse.length := HasList.length_eq hres
  refine ⟨res, h', resAddrs, hrun, hres, fun f hff => ?_⟩
  apply HasList.readList_eq hres; rw [hlen, List.length_reverse]; exact hff
private theorem revCopyLoop_preserves_non_nursery (lo hi : Nat) :
    ∀ (fuel : Nat) {h : RHeap} {cur acc res : RVal} {h' : RHeap},
      lo ≤ h.bump →
      revCopyLoop hi fuel h cur acc = some (res, h') →
      lo ≤ h'.bump ∧
      (∀ a : Nat, ¬ (lo ≤ a ∧ a < hi) → h'.read a = h.read a) ∧
      (∀ a : Nat, a < h.bump → h'.read a = h.read a)
  | 0, _, _, _, _, _, _, hrun => by cases hrun
  | f + 1, h, cur, acc, res, h', hlo, hrun => by
    cases cur with
    | nil =>
      simp only [revCopyLoop] at hrun
      cases hrun
      exact ⟨hlo, fun _ _ => rfl, fun _ _ => rfl⟩
    | int _ => simp only [revCopyLoop] at hrun; cases hrun
    | ptr a =>
      simp only [revCopyLoop] at hrun
      cases ha : h.read a with
      | none => simp only [ha] at hrun; cases hrun
      | some c =>
        simp only [ha] at hrun
        by_cases hlt : h.bump < hi
        · simp only [hlt, ↓reduceIte] at hrun
          let h1 := (h.allocCell c.hd acc).2
          have h1bump : h1.bump = h.bump + 1 := rfl
          have hlo1 : lo ≤ h1.bump := by rw [h1bump]; omega
          rcases revCopyLoop_preserves_non_nursery lo hi f hlo1 hrun with ⟨hlo', hnon', hpre'⟩
          refine ⟨hlo', fun x hx => ?_, fun x hx => ?_⟩
          · have hx1 := hnon' x hx
            have hxb : x ≠ h.bump := fun heq => hx ⟨heq ▸ hlo, heq ▸ hlt⟩
            exact hx1.trans (RHeap.read_allocCell_ne h hxb c.hd acc)
          · have hx1 := hpre' x (by rw [h1bump]; omega)
            have hxb : x ≠ h.bump := by omega
            exact hx1.trans (RHeap.read_allocCell_ne h hxb c.hd acc)
        · simp only [hlt, ↓reduceIte] at hrun; cases hrun
private theorem fbipRevLoop_preserves_non_nursery (lo hi : Nat) :
    ∀ (fuel : Nat) {h : RHeap} {cur acc res : RVal} {h' : RHeap},
      lo ≤ h.bump →
      fbipRevLoop lo hi fuel h cur acc = some (res, h') →
      ∀ a : Nat, ¬ (lo ≤ a ∧ a < hi) → h'.read a = h.read a
  | 0, _, _, _, _, _, _, hrun => by cases hrun
  | f + 1, h, cur, acc, res, h', hlo, hrun => by
    cases cur with
    | nil => simp only [fbipRevLoop] at hrun; cases hrun; exact fun _ _ => rfl
    | int _ => simp only [fbipRevLoop] at hrun; cases hrun
    | ptr a =>
      simp only [fbipRevLoop] at hrun
      cases ha : h.read a with
      | none => simp only [ha] at hrun; cases hrun
      | some c =>
        simp only [ha] at hrun
        by_cases hin : inNurseryRange lo hi a = true
        · simp only [hin, ↓reduceIte] at hrun
          let h1 := h.writeCell a ⟨c.hd, acc⟩
          have hlo1 : lo ≤ h1.bump := hlo
          intro x hx
          have hax : x ≠ a := by
            have halo : lo ≤ a := (decide_eq_true_eq.mp hin).1
            have hahi : a < hi := (decide_eq_true_eq.mp hin).2
            intro heq; subst heq; exact hx ⟨halo, hahi⟩
          exact (fbipRevLoop_preserves_non_nursery lo hi f hlo1 hrun x hx).trans
            (RHeap.read_writeCell_ne h hax ⟨c.hd, acc⟩)
        . have hinf : inNurseryRange lo hi a = false := Bool.eq_false_iff.mpr hin
          simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hrun
          exact (revCopyLoop_preserves_non_nursery lo hi (f + 1) hlo hrun).2.1
private theorem fbipRevLoop_preserves_addrs (lo hi : Nat) :
    ∀ (fuel : Nat) {h : RHeap} {cur acc res : RVal} {h' : RHeap}
      {curAddrs : List Nat} {curXs : List RVal},
      HasList h cur curAddrs curXs →
      lo ≤ h.bump →
      fbipRevLoop lo hi fuel h cur acc = some (res, h') →
      (∀ a : Nat, ¬ (lo ≤ a ∧ a < hi) → h'.read a = h.read a) ∧
      (∀ a : Nat, (a < h.bump ∨ ¬ (lo ≤ a ∧ a < hi)) →
        (inNurseryRange lo hi a = true → a ∉ curAddrs) →
        h'.read a = h.read a)
  | 0, _, _, _, _, _, _, _, _, _, hrun => by cases hrun
  | f + 1, h, cur, acc, res, h', curAddrs, curXs, hcur, hlo, hrun => by
    cases hcur with
    | nil =>
      simp only [fbipRevLoop] at hrun; cases hrun
      exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    | @cons x hd tl restAddrs restXs hx hnotin htl =>
      simp only [fbipRevLoop, hx] at hrun
      by_cases hin : inNurseryRange lo hi x = true
      · simp only [hin, ↓reduceIte] at hrun
        let h1 := h.writeCell x ⟨hd, acc⟩
        have htl1 : HasList h1 tl restAddrs restXs :=
          HasList.mono_writeCell htl hnotin ⟨hd, acc⟩
        have hlo1 : lo ≤ h1.bump := hlo
        rcases fbipRevLoop_preserves_addrs lo hi f htl1 hlo1 hrun with ⟨hnon', hframe'⟩
        refine ⟨fun a ha => ?_, fun a ha hdisj => ?_⟩
        . have hxlo : lo <= x := (decide_eq_true_eq.mp hin).1; have hxhi : x < hi := (decide_eq_true_eq.mp hin).2
          have hax : a ≠ x := fun heq => ha ⟨heq ▸ hxlo, heq ▸ hxhi⟩
          exact (hnon' a ha).trans (RHeap.read_writeCell_ne h hax ⟨hd, acc⟩)
        . have hax : Ne a x := by intro heq; subst heq; exact hdisj hin List.mem_cons_self
          have hdisj1 : inNurseryRange lo hi a = true → a ∉ restAddrs :=
            fun hna hm => hdisj hna (List.mem_cons_of_mem _ hm)
          exact (hframe' a ha hdisj1).trans (RHeap.read_writeCell_ne h hax ⟨hd, acc⟩)
      . have hinf : inNurseryRange lo hi x = false := Bool.eq_false_iff.mpr hin
        simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hrun
        rcases revCopyLoop_preserves_non_nursery lo hi (f + 1) hlo hrun with ⟨_, hnon', hpre'⟩
        (refine .intro hnon' (fun a ha _ => ?_)); (rcases ha with halt | hout); . exact hpre' a halt
        . exact hnon' a hout

/-- Theorem 10.2: Oldgen/constant immutability — for every address `a` outside `[lo, hi)`,
    `fbipRev` leaves heap contents at `a` strictly unchanged! -/
theorem fbip_reverse_never_mutates_oldgen_or_const
    {lo hi fuel : Nat} {h : RHeap} {v res : RVal} {h' : RHeap}
    (hlo : lo ≤ h.bump)
    (hrun : fbipRev lo hi fuel h v = some (res, h')) :
    ∀ a : Nat, ¬ (lo ≤ a ∧ a < hi) → h'.read a = h.read a :=
  fbipRevLoop_preserves_non_nursery lo hi fuel hlo hrun

/-- Theorem 10.3: Frame isolation — for every pre-existing address `a` disjoint from the
    linear spine's nursery addresses (any live allocated cell `h.read a ≠ none`, any nursery
    cell `< h.bump`, or any address outside `[lo, hi)`), heap contents at `a` are strictly
    unchanged! -/
theorem fbip_reverse_frame_isolation
    {lo hi fuel : Nat} {h : RHeap} {v res : RVal} {h' : RHeap}
    {addrs : List Nat} {xs : List RVal}
    (hl : HasList h v addrs xs)
    (hnur : NurseryBumpValid lo hi h)
    (hrun : fbipRev lo hi fuel h v = some (res, h'))
    {a : Nat}
    (hlive : h.read a ≠ none ∨ a < h.bump ∨ ¬ (lo ≤ a ∧ a < hi))
    (hdisj : inNurseryRange lo hi a = true → a ∉ addrs) :
    h'.read a = h.read a := by
  have hlo : lo <= h.bump := hnur.1; have ha_loc : a < h.bump \/ Not (lo <= a /\ a < hi) := by
    rcases hlive with hsome | halt | hout
    . by_cases hin : lo <= a /\ a < hi
      . left; (rcases Nat.lt_or_ge a h.bump with hlt | hge); . exact hlt
        . exact absurd (hnur.2 a hin.1 hin.2 hge) hsome
      . right; exact hin
    (. exact Or.inl halt); . exact Or.inr hout
  exact (fbipRevLoop_preserves_addrs lo hi fuel hl hlo hrun).2 a ha_loc hdisj

/-- Theorem 10.4: Explicit aliasing counterexample showing that WITHOUT static linearity (`rlin`),
    in-place `fbipRev` on an aliased nursery spine `xs` corrupts a sibling reference `ys`'s
    observable list (`[1]` instead of `[1, 2]`), whereas functional copy (`revCopy`) preserves `ys`. -/
theorem fbip_reverse_aliased_unsound_counterexample :
    ∃ (h0 h_fbip h_copy : RHeap) (xs ys res_fbip res_copy : RVal),
      readList h0 10 xs = some [.int 1, .int 2] ∧
      readList h0 10 ys = some [.int 1, .int 2] ∧
      fbipRev 0 16 10 h0 xs = some (res_fbip, h_fbip) ∧
      revCopy 16 10 h0 xs = some (res_copy, h_copy) ∧
      readList h_fbip 10 res_fbip = some [.int 2, .int 1] ∧
      readList h_copy 10 res_copy = some [.int 2, .int 1] ∧
      readList h_fbip 10 ys ≠ readList h0 10 ys ∧
      readList h_copy 10 ys = readList h0 10 ys := by
  let h0 : RHeap :=
    { cells := fun a =>
        if a == 0 then some ⟨.int 2, .nil⟩
        else if a == 1 then some ⟨.int 1, .ptr 0⟩
        else none,
      bump := 2 }
  let xs : RVal := .ptr 1; let ys : RVal := .ptr 1
  let h_fbip : RHeap := (h0.writeCell 1 ⟨.int 1, .nil⟩).writeCell 0 ⟨.int 2, .ptr 1⟩
  let h_copy : RHeap := ((h0.allocCell (.int 1) .nil).2.allocCell (.int 2) (.ptr 2)).2
  refine ⟨h0, h_fbip, h_copy, xs, ys, .ptr 0, .ptr 3, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  decide +kernel


/-! --- Invariant 10b: 8-Byte SWAR ASCII Lowercase Bit-Trick (`rt_hash_lower`) --- -/

/-- Branchless single-byte SWAR ASCII lowercase formula (`rt_hash_lower`):
    `b ||| ((((b + 63) ^^^ (b + 37)) &&& 0x80) >>> 2)`. -/
@[simp] def swarLowerByte (b : UInt8) : UInt8 :=
  b ||| ((((b + 63) ^^^ (b + 37)) &&& 0x80) >>> 2)

/-- Specification reference for ASCII lowercase conversion (`'A'..'Z'` -> `'a'..'z'`). -/
@[simp] def refAsciiLower (b : UInt8) : UInt8 :=
  if 65 ≤ b.toNat && b.toNat ≤ 90 then b + 32 else b
private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b :=
  UInt8.ofNat_toNat
private theorem swar_exact_fin128 : forall i : Fin 128, swarLowerByte (UInt8.ofNat i.val) = refAsciiLower
    (UInt8.ofNat i.val) := by decide +kernel

/-- Theorem 10.5: Exactness — for every 7-bit ASCII byte (`b < 128`), `swarLowerByte b` equals
    the branchy reference `refAsciiLower b`. -/
theorem swar_ascii_lower_byte_exact (b : UInt8) (hb : b.toNat < 128) :
    swarLowerByte b = refAsciiLower b := by
  have h := swar_exact_fin128 ⟨b.toNat, hb⟩
  simpa [uint8_ofNat_toNat] using h

/-- Theorem 10.6: Zero cross-byte carry — for every 7-bit ASCII byte (`b < 128`), adding `63`
    (`0x3f`) or `37` (`0x25`) NEVER reaches `256`, proving all 8 byte lanes of a 64-bit word
    remain strictly isolated without carry propagation. -/
theorem swar_ascii_lower_no_carry (b : UInt8) (hb : b.toNat < 128) :
    b.toNat + 63 < 256 ∧ b.toNat + 37 < 256 := by
  omega

/-- Theorem 10.7: Idempotence — applying `swarLowerByte` twice equals applying it once for every
    ASCII byte (`b < 128`). -/
theorem swar_ascii_lower_idempotent (b : UInt8) (hb : b.toNat < 128) :
    swarLowerByte (swarLowerByte b) = swarLowerByte b := by
  have hid : ∀ i : Fin 128,
      swarLowerByte (swarLowerByte (UInt8.ofNat i.val)) = swarLowerByte (UInt8.ofNat i.val) := by
    decide +kernel
  have h := hid ⟨b.toNat, hb⟩
  simpa [uint8_ofNat_toNat] using h

/-- Theorem 10.8: Case invariance — every uppercase ASCII letter `'A'..'Z'` (`65 ≤ b ≤ 90`)
    hashes identically under `swarLowerByte` to its lowercase counterpart `b + 32`. -/
theorem swar_ascii_lower_case_invariant (b : UInt8) (hlo : 65 ≤ b.toNat) (hhi : b.toNat ≤ 90) :
    swarLowerByte b = swarLowerByte (b + 32) := by
  (have hlt : b.toNat < 128 := by omega); have hlt2 : (b + 32).toNat < 128 := by grind
  rw [swar_ascii_lower_byte_exact b hlt, swar_ascii_lower_byte_exact (b + 32) hlt2]; simp only [refAsciiLower]
  have h1 : (65 ≤ b.toNat && b.toNat ≤ 90) = true := by simp [hlo, hhi]
  have hb32 : (b + 32).toNat = (b.toNat + 32) % 256 := rfl
  have h2 : (65 ≤ (b + 32).toNat && (b + 32).toNat ≤ 90) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [h1, h2]; rfl


/-! ============================================================================
    Invariant 11: `symcase` 3-Byte Perfect-Hash Collision Soundness &
                  Flow BCE Range Soundness
    ============================================================================ -/

/-- Exact 3-byte mixed key matching `xa-symcase-key3`:
    `k3(n, b1, b2, b3) = (n <<< 18) ^^^ (b1 <<< 11) ^^^ (b2 <<< 5) ^^^ b3`. -/
@[simp] def symcaseKey3 (n b1 b2 b3 : Nat) : Nat :=
  (n <<< 18) ^^^ (b1 <<< 11) ^^^ (b2 <<< 5) ^^^ b3

/-- Slot computation matching `xa-symcase-try-slots`: `((key * mult) >>> sh) &&& mask`. -/
@[simp] def symcaseSlot (key mult sh mask : Nat) : Nat :=
  ((key * mult) >>> sh) &&& mask

/-- Checked table dispatch matching `symcase`: requires exact symbol identity at the
    hashed table slot, returning the target arm only when `probe == expected`. -/
@[simp] def symcaseDispatch (table : List (Option (String × Nat))) (slot : Nat) (probe : String) : Option Nat :=
  match table[slot]? with
  | some (some (expected, arm)) =>
      if probe == expected then some arm else none
  | _ => none

/-- Runtime verify guard prevents any perfect-hash slot collision from misdispatching:
    even when `probe` hashes to the same `slot` as `expected`, if `probe ≠ expected`,
    `symcaseDispatch` rejects with `none` (falling through to default arm). -/
theorem symcase_verify_prevents_collision
    (table : List (Option (String × Nat))) (slot : Nat) (expected probe : String) (arm : Nat)
    (htbl : table[slot]? = some (some (expected, arm)))
    (hne : probe ≠ expected) :
    symcaseDispatch table slot probe = none := by
  have hbeq : (probe == expected) = false := beq_false_of_ne hne; simp [symcaseDispatch, htbl, hbeq]
private theorem xor_lt_pow2 {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k :=
  Nat.xor_lt_two_pow ha hb

/-- Fixnum range safety for `symcaseKey3`: for symbol lengths `n < 512`, arbitrary bytes
    `b1, b2, b3 < 256`, and multiplier `mult < 2^31`, `key3 < 2^27` so `key3 * mult < 2^58 < FX_HALF`,
    fitting inside a positive 61-bit tagged fixnum with zero overflow or tag collision. -/
theorem symcase_key3_fits_fixnum
    (n b1 b2 b3 mult : Nat)
    (hn : n < 512) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hmult : mult < 2 ^ 31) :
    symcaseKey3 n b1 b2 b3 * mult < 2 ^ 58 ∧
    symcaseKey3 n b1 b2 b3 * mult < FX_HALF.toNat := by
  (have h1 : n <<< 18 < 2 ^ 27 := by omega); have h2 : b1 <<< 11 < 2 ^ 27 := by omega
  (have h3 : b2 <<< 5 < 2 ^ 27 := by omega); have h4 : b3 < 2 ^ 27 := by omega
  have hkey : symcaseKey3 n b1 b2 b3 < 2 ^ 27 := by
    unfold symcaseKey3; exact xor_lt_pow2 (xor_lt_pow2 (xor_lt_pow2 h1 h2) h3) h4
  have hprod : symcaseKey3 n b1 b2 b3 * mult < 2 ^ 27 * 2 ^ 31 := Nat.mul_lt_mul_of_lt_of_lt hkey hmult
  have h58 : symcaseKey3 n b1 b2 b3 * mult < 2 ^ 58 := by simpa [Nat.pow_add] using hprod
  (have hhalf : 2 ^ 58 < FX_HALF.toNat := by decide +kernel); exact .intro h58 (Nat.lt_trans h58 hhalf)

/-- Symbolic Flow-Sensitive Bounds-Check Elimination (BCE) fact environment:
    tracks dominating integer lower/upper bounds learned from guarded branches (`i ≥ 0`, `i < vlen`). -/
inductive BceFact where
  | nonneg (var : String)
  | ltLen  (var vec : String)
  deriving DecidableEq, Repr
@[simp] def bceFactsSound (envInt : String → Int) (envLen : String → Nat) (facts : List BceFact) : Prop :=
  ∀ f ∈ facts, match f with
    | .nonneg x => 0 ≤ envInt x
    | .ltLen x v => envInt x < Int.ofNat (envLen v)
@[simp] def bceAllowsElision (facts : List BceFact) (idxVar vecVar : String) : Bool :=
  facts.contains (.nonneg idxVar) && facts.contains (.ltLen idxVar vecVar)

/-- Guarded Flow BCE soundness: whenever `bceAllowsElision` holds under sound dominating branch facts
    (both `0 ≤ idx` and `idx < len(v)` established in scope), vector access at `idx` is provably in bounds. -/
theorem bce_guard_implies_in_bounds
    (envInt : String → Int) (envLen : String → Nat) (facts : List BceFact)
    (idxVar vecVar : String)
    (hsound : bceFactsSound envInt envLen facts)
    (helide : bceAllowsElision facts idxVar vecVar = true) :
    0 ≤ envInt idxVar ∧ envInt idxVar < Int.ofNat (envLen vecVar) := by
  simp only [bceAllowsElision, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at helide
  exact ⟨hsound (.nonneg idxVar) helide.1, hsound (.ltLen idxVar vecVar) helide.2⟩

/-- Counterexample showing why BOTH bounds are mandatory: dropping either the non-negativity guard (`i = -1`)
    or the upper length guard (`i = len`) allows out-of-bounds vector indexing on a 4-element vector. -/
theorem bce_unchecked_requires_counterexample :
    ∃ (len : Nat) (iNeg iOob : Int),
      len = 4 ∧
      (iNeg < Int.ofNat len ∧ ¬ (0 ≤ iNeg ∧ iNeg < Int.ofNat len)) ∧
      (0 ≤ iOob ∧ ¬ (0 ≤ iOob ∧ iOob < Int.ofNat len)) :=
  ⟨4, -1, 4, rfl, by decide, by decide⟩


/-! ============================================================================
    Invariant 12: `with-arena` Scoped Pure Arena & Evacuation Soundness
    ============================================================================ -/

inductive ArenaLoc where
  | outer (addr : Nat)
  | arena (depth : Nat) (slot : Nat)
  deriving DecidableEq, Repr

inductive ArenaVal where
  | imm (n : Int)
  | ptr (loc : ArenaLoc)
  | pair (fst snd : ArenaVal)
  deriving DecidableEq, Repr
@[simp] def noArenaDepth (d : Nat) : ArenaVal → Bool
  | .imm _ => true
  | .ptr (.outer _) => true
  | .ptr (.arena d' _) => decide (d' < d)
  | .pair a b => noArenaDepth d a && noArenaDepth d b

/-- `with-arena` fast-path reset: when the arena at depth `d` is clean (`dirty = false`)
    and the returned value holds no pointers into depth `≥ d`, resetting the arena bump pointer
    performs zero outer writes and preserves every pre-existing outer heap object unchanged. -/
theorem arena_fast_reset_preserves_outer_objects
    (outerHeap : Nat → Option ArenaVal)
    (d : Nat) (dirty : Bool) (hclean : dirty = false)
    (retVal : ArenaVal) (hret : noArenaDepth d retVal = true)
    (outerWriteLog : List (Nat × ArenaVal))
    (hnolog : dirty = false → outerWriteLog = []) :
    (∀ addr v, outerHeap addr = some v →
      (outerWriteLog.foldl (fun h p => fun k => if k == p.1 then some p.2 else h k) outerHeap) addr = some v) ∧
    (noArenaDepth d retVal = true ∧ dirty = false) := by
  have hnil := hnolog hclean; rw [hnil]; exact .intro (fun addr v hv => hv) (.intro hret hclean)

/-- Arena evacuation copying: deep-copies any `ArenaVal` referencing depth `≥ d` into fresh
    `outer` addresses in the surviving heap, returning an evacuated value with zero dangling
    arena pointers at depth `≥ d`. -/
def evacuateVal (d : Nat) (arenaRead : Nat → ArenaVal) :
    Nat → Nat → ArenaVal → (ArenaVal × Nat)
  | 0, nextOuter, _ => (.imm 0, nextOuter)
  | _ + 1, nextOuter, .imm n => (.imm n, nextOuter)
  | _ + 1, nextOuter, .ptr (.outer a) => (.ptr (.outer a), nextOuter)
  | fuel + 1, nextOuter, .ptr (.arena d' s) =>
      if d' ≥ d then
        let (evChild, nxt1) := evacuateVal d arenaRead fuel nextOuter (arenaRead s)
        (.pair evChild (.ptr (.outer nxt1)), nxt1 + 1)
      else
        (.ptr (.arena d' s), nextOuter)
  | fuel + 1, nextOuter, .pair a b =>
      let (ea, nxt1) := evacuateVal d arenaRead fuel nextOuter a
      let (eb, nxt2) := evacuateVal d arenaRead fuel nxt1 b
      (.pair ea eb, nxt2)

/-- Evacuation eliminates every arena pointer at depth `≥ d` for arbitrary finite depth `fuel`. -/
theorem arena_evacuate_no_dangling_arena_ptrs
    (d : Nat) (arenaRead : Nat → ArenaVal) (fuel nextOuter : Nat) (v : ArenaVal) :
    noArenaDepth d (evacuateVal d arenaRead fuel nextOuter v).1 = true := by
  induction fuel generalizing nextOuter v with
  | zero => simp [evacuateVal, noArenaDepth] | succ f ih =>
    cases v with
    | imm n => simp [evacuateVal, noArenaDepth] | ptr loc =>
      cases loc with
      | outer a => simp [evacuateVal, noArenaDepth] | arena d' s =>
        unfold evacuateVal; by_cases hge : d' >= d; . simp only [hge, reduceIte, noArenaDepth, Bool.and_true, ih]
        . (have hlt : d' < d := by omega); simp [hge, noArenaDepth, hlt]
    | pair a b =>
      simp only [evacuateVal, noArenaDepth, Bool.and_eq_true]
      exact ⟨ih nextOuter a, ih (evacuateVal d arenaRead f nextOuter a).2 b⟩

/-- Arena dirty-flag safety matching `xa-cg-emit-arena-dirty-if-active` (`flags ||| 1`):
    setting bit 0 guarantees `(newFlags &&& 1) = 1`, preventing the clean fast-reset path
    from reclaiming arena storage while outer references exist. -/
theorem arena_dirty_flag_prevents_unsafe_reset (flags : Nat) :
    let newFlags := flags ||| 1
    (newFlags &&& 1) = 1 ∧ (decide ((newFlags &&& 1) == 0)) = false := by
  dsimp only; (have hbit : ((flags ||| 1) &&& 1) = 1 := by simp_all); refine .intro hbit ?_; simp [hbit]

/-- FBIP write-barrier check under active `with-arena` (`gs:[65496]`): an outer-heap cell
    cannot retain a pointer to an ephemeral arena object unless the dirty bit (`dirtyMarked`)
    forces evacuation instead of fast bump reset. -/
@[simp] def arenaFbipWriteAllowed (dstArena srcArena dirtyMarked : Bool) : Bool :=
  if (!dstArena) && srcArena then dirtyMarked else true
theorem arena_fbip_mark_prevents_outer_to_arena_write
    (dirtyMarked : Bool)
    (hallow : arenaFbipWriteAllowed false true dirtyMarked = true) :
    dirtyMarked = true := by
  simp [arenaFbipWriteAllowed] at hallow; exact hallow

/-- Exact TLS slot layout invariant matching `src/xa_be_x64.aln` & `src/xa_air_rt*.aln`:
    catch-stack offsets remain strictly below `63392`, while all 64 active `with-arena`
    32-byte descriptors at `63424 + d * 32` remain strictly below `65472 < 65480` (`arenaDepth`/`flags` block). -/
@[simp] def tlsArenaSlotOffset (d : Nat) : Nat := 63424 + d * 32
theorem arena_catch_tls_disjoint
    (catchOff : Nat) (d : Nat)
    (hcatch : catchOff < 63392)
    (hd : d < 64) :
    catchOff < tlsArenaSlotOffset d ∧
    tlsArenaSlotOffset d + 32 ≤ 65472 ∧
    65472 < 65480 := by
  unfold tlsArenaSlotOffset; omega


/-! ============================================================================
    Invariant 13: Explicit Uniqueness `!` Ownership & Per-Function `!caps` Transitivity
    ============================================================================ -/

inductive LinUse where
  | borrow
  | consume
  deriving DecidableEq, Repr
@[simp] def countConsumes : List LinUse → Nat
  | [] => 0
  | .borrow :: xs => countConsumes xs
  | .consume :: xs => 1 + countConsumes xs
@[simp] def checkUniqueUses (consumed : Bool) : List LinUse → Bool
  | [] => true
  | .borrow :: xs => if consumed then false else checkUniqueUses false xs
  | .consume :: xs => if consumed then false else checkUniqueUses true xs
private theorem checkUniqueUses_false_count (ops : List LinUse) :
    checkUniqueUses false ops = true → countConsumes ops ≤ 1 := by
  induction ops with
  | nil => intro _; simp [countConsumes] | cons op rest ih =>
    intro h; cases op with
    | borrow => simp only [checkUniqueUses] at h; simpa [countConsumes] using ih h | consume =>
      simp only [checkUniqueUses] at h
      have hnone : ∀ l, checkUniqueUses true l = true → countConsumes l = 0 := by
        intro l hl; cases l with | nil => rfl | cons x _ => cases x <;> simp [checkUniqueUses] at hl
      have := hnone rest h; simp [countConsumes, this]

/-- Explicit `!` affine checker soundness: any accepted linear trace consumes the `!`-owned
    binding AT MOST ONCE (`countConsumes ops ≤ 1`), forbidding use-after-consume and double-free. -/
theorem unique_affine_at_most_once_consume (ops : List LinUse)
    (hok : checkUniqueUses false ops = true) :
    countConsumes ops ≤ 1 :=
  checkUniqueUses_false_count ops hok

/-- Safe borrowing before consumption: any sequence of `k` borrows followed by a single consume
    passes `checkUniqueUses false` cleanly. -/
theorem unique_borrow_before_consume_safe (k : Nat) :
    checkUniqueUses false (List.replicate k .borrow ++ [.consume]) = true := by
  induction k with
  | zero => simp [checkUniqueUses] | succ m ih => simpa [List.replicate, List.cons_append, checkUniqueUses] using ih
@[simp] def uniqueJoinConsumed (cThen cElse : Bool) : Bool := cThen || cElse

/-- Conservative branch-join soundness for affine `!` values: joining branch consumption flags with `||`
    guarantees any subsequent suffix permitted after the join is permitted on BOTH concrete branch states. -/
theorem unique_branch_join_sound (cThen cElse : Bool) (afterOps : List LinUse)
    (hok : checkUniqueUses (uniqueJoinConsumed cThen cElse) afterOps = true) :
    checkUniqueUses cThen afterOps = true ∧ checkUniqueUses cElse afterOps = true := by
  cases cThen <;> cases cElse; . exact .intro hok hok
  . have ht : checkUniqueUses true afterOps = true := by simpa [uniqueJoinConsumed] using hok
    have hnil : afterOps = [] := by
      cases afterOps with | nil => rfl | cons op _ => cases op <;> simp [checkUniqueUses] at ht
    subst hnil; exact .intro rfl rfl
  . have ht : checkUniqueUses true afterOps = true := by simpa [uniqueJoinConsumed] using hok
    have hnil : afterOps = [] := by
      cases afterOps with | nil => rfl | cons op _ => cases op <;> simp [checkUniqueUses] at ht
    subst hnil; exact .intro rfl rfl
  . exact .intro hok hok

/-- Static function capability summary checker: a caller annotated with `callerCaps` may only call
    callees whose transitive required effects are permitted by `callerCaps` (where `!pure` = `capNone`). -/
@[simp] def fnCallCapsValid (callerCaps calleeCaps : CapSet) : Prop :=
  capSub calleeCaps callerCaps

/-- Transitivity of static `!caps` checking across call chains `f → g → h`. -/
theorem fn_caps_transitive_subset_sound (cF cG cH : CapSet)
    (hfg : fnCallCapsValid cF cG) (hgh : fnCallCapsValid cG cH) :
    fnCallCapsValid cF cH :=
  fun cap hc => hfg cap (hgh cap hc)

/-- Pure-annotation enforcement: a function annotated `!pure` (`capNone`) CANNOT require or call
    any effectful capability (`calleeCaps cap = true` yields immediate contradiction). -/
theorem fn_caps_pure_forbids_effect (calleeCaps : CapSet) (cap : Cap)
    (hpure : fnCallCapsValid capNone calleeCaps)
    (heff : calleeCaps cap = true) :
    False := by
  have := hpure cap heff; simp [capNone] at this


/-! ============================================================================
    Invariant 14: 8-Wide/32-Wide AVX2 Vector Partition & Path-Safe Module Validation
    ============================================================================ -/

/-- Monotone contiguous range `[start, start + count)`. -/
def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => start :: rangeFrom (start + 1) m
private theorem rangeFrom_succ_end (a b : Nat) : rangeFrom a (b + 1) = rangeFrom a b ++ [a + b] := by
  induction b generalizing a with
  | zero => rfl
  | succ m ih => unfold rangeFrom; rw [ih (a + 1)]; (have hadd : a + 1 + m = a + (m + 1) := by omega); rw [hadd]; rfl
private theorem list_range_add (a b : Nat) : List.range (a + b) = List.range a ++ rangeFrom a b := by
  induction b with
  | zero => simp [rangeFrom]
  | succ m ih => rw [<- Nat.add_assoc, List.range_succ, ih, rangeFrom_succ_end, List.append_assoc]

/-- 16-wide AVX2 (`f32-vec` / `i32-vec` 2×`ymm`) + 8-wide `ymm` + 1-wide scalar index partition
    matching `xa-rt-emit-pvec-add32-onto` (`_avx64` 16-lane, `_avx32` 8-lane, `_tail` 1-lane). -/
def avx2Main16Indices : Nat → List Nat
  | 0 => []
  | k + 1 => avx2Main16Indices k ++ rangeFrom (16 * k) 16
@[simp] def avx2Tail8Indices (base rem : Nat) : List Nat :=
  if rem ≥ 8 then rangeFrom base 8 else []
@[simp] def scalarTail16Indices (base rem : Nat) : List Nat :=
  rangeFrom (base + if rem ≥ 8 then 8 else 0) (rem % 8)
def avx2Partition16_8_1Indices (n : Nat) : List Nat :=
  let base := 16 * (n / 16)
  let rem := n % 16
  avx2Main16Indices (n / 16) ++ avx2Tail8Indices base rem ++ scalarTail16Indices base rem
private theorem avx2Main16Indices_eq_range (k : Nat) : avx2Main16Indices k = List.range (16 * k) := by
  induction k with
  | zero => rfl
  | succ m ih => unfold avx2Main16Indices; rw [ih, show 16 * (m + 1) = 16 * m + 16 by omega, list_range_add]
theorem avx2_8wide_partition_exact (n : Nat) :
    avx2Partition16_8_1Indices n = List.range n := by
  unfold avx2Partition16_8_1Indices; dsimp only; rw [avx2Main16Indices_eq_range]
  (have hn : n = 16 * (n / 16) + n % 16 := by omega); have hmod8 : (n % 16) % 8 = n % 8 := by omega
  by_cases h8 : n % 16 ≥ 8
  . simp only [avx2Tail8Indices, scalarTail16Indices, h8, reduceIte, hmod8]; have hs : n % 16 = 8 + n % 8 := by omega
    rw [← list_range_add, ← list_range_add, Nat.add_assoc, ← hs, ← hn]
  . have hlt8 : n % 16 = n % 8 := by omega
    simp only [avx2Tail8Indices, scalarTail16Indices, h8, ↓reduceIte, List.append_nil, Nat.add_zero, hmod8]
    rw [← list_range_add, ← hlt8, ← hn]

/-- 32-wide AVX2 (`u8-vec` `ymm`) + 1-wide scalar index partition matching `rt_b_u8_vec_find`. -/
def avx2Main32Indices : Nat → List Nat
  | 0 => []
  | k + 1 => avx2Main32Indices k ++ rangeFrom (32 * k) 32
@[simp] def scalarTail32Indices (base rem : Nat) : List Nat :=
  rangeFrom base rem
def avx2Partition32Indices (n : Nat) : List Nat :=
  let base := 32 * (n / 32)
  let rem := n % 32
  avx2Main32Indices (n / 32) ++ scalarTail32Indices base rem
private theorem avx2Main32Indices_eq_range (k : Nat) : avx2Main32Indices k = List.range (32 * k) := by
  induction k with
  | zero => rfl
  | succ m ih => unfold avx2Main32Indices; rw [ih, show 32 * (m + 1) = 32 * m + 32 by omega, list_range_add]
theorem avx2_32wide_partition_exact (n : Nat) :
    avx2Partition32Indices n = List.range n := by
  unfold avx2Partition32Indices; dsimp only; rw [avx2Main32Indices_eq_range]
  (have hn : n = 32 * (n / 32) + n % 32 := by omega); simp only [scalarTail32Indices]; rw [<- list_range_add, <- hn]

/-- 16-wide 2×`ymm` AVX2 (`vpaddd`) + 8-wide `ymm` + 1-wide scalar wrapping `i32` addition. -/
abbrev I32_MOD : Int := 4294967296
@[simp] def u32WrapLane (x : Int) : UInt32 :=
  UInt32.ofNat (x % I32_MOD).toNat
@[simp] def i32WrapAdd (a b : Int) : Nat :=
  (u32WrapLane a + u32WrapLane b).toNat
def avx2ZipWith16 {α β γ : Type} (op : α → β → γ) : List α → List β → List γ
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
    a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: as,
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: bs =>
      op a0 b0 :: op a1 b1 :: op a2 b2 :: op a3 b3 ::
      op a4 b4 :: op a5 b5 :: op a6 b6 :: op a7 b7 ::
      op a8 b8 :: op a9 b9 :: op a10 b10 :: op a11 b11 ::
      op a12 b12 :: op a13 b13 :: op a14 b14 :: op a15 b15 :: avx2ZipWith16 op as bs
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: as,
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs =>
      op a0 b0 :: op a1 b1 :: op a2 b2 :: op a3 b3 ::
      op a4 b4 :: op a5 b5 :: op a6 b6 :: op a7 b7 :: avx2ZipWith16 op as bs
  | a0 :: as, b0 :: bs =>
      op a0 b0 :: avx2ZipWith16 op as bs
  | _, _ => []
private theorem avx2ZipWith16_eq_zipWith {α β γ : Type} (op : α → β → γ)
    (xs : List α) (ys : List β) :
    avx2ZipWith16 op xs ys = List.zipWith op xs ys := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs ys with
  | ind n ih =>
    (iterate 16 (all_goals (try (cases xs with | nil => ?_ | cons a xs => ?_)))); rotate_right
    . iterate 16 (all_goals (try (cases ys with | nil => ?_ | cons b ys => ?_)))
      all_goals (repeat (apply congrArg (List.cons _)))
      all_goals first | rfl | exact ih _ (by simp only [List.length_cons] at hn |-; omega) _ _ rfl
    (iterate 8 (any_goals (cases ys with | nil => ?_ | cons b ys => ?_))); all_goals (try rfl)
    (iterate 7 (any_goals (cases ys with | nil => ?_ | cons b ys => ?_))); all_goals rfl
private theorem i32WrapAdd_eq_scalar (a b : Int) : i32WrapAdd a b = ((a + b) % I32_MOD).toNat := by
  unfold i32WrapAdd u32WrapLane; rw [UInt32.toNat_add]; have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide +kernel
  rw [hpow]; have ha0 : 0 <= a % I32_MOD := Int.emod_nonneg a (by decide)
  have hb0 : 0 ≤ b % I32_MOD := Int.emod_nonneg b (by decide)
  have ham : a % I32_MOD < I32_MOD := Int.emod_lt_of_pos a (by decide +kernel)
  have hbm : b % I32_MOD < I32_MOD := Int.emod_lt_of_pos b (by decide +kernel)
  dsimp only [I32_MOD] at ha0 hb0 ham hbm ⊢
  have hua : (UInt32.ofNat (a % 4294967296).toNat).toNat = (a % 4294967296).toNat := by simp_all
  have hub : (UInt32.ofNat (b % 4294967296).toNat).toNat = (b % 4294967296).toNat := by simp_all
  rw [hua, hub, Int.add_emod a b 4294967296]
  have haux : ∀ x y : Int, 0 ≤ x → x < 4294967296 → 0 ≤ y → y < 4294967296 →
      (x.toNat + y.toNat) % 4294967296 = ((x + y) % 4294967296).toNat := by
    intro x y hx0 hxm hy0 hym
    omega
  exact haux (a % 4294967296) (b % 4294967296) ha0 ham hb0 hbm

/-- Exact 16+8+1 AVX2 `i32-vec-add` (`vpaddd`) wrapping equivalence against scalar `(a + b) % 2^32`. -/
theorem i32_vec_wrap_add_eq_scalar (xs ys : List Int) :
    avx2ZipWith16 i32WrapAdd xs ys =
      List.zipWith (fun a b => ((a + b) % I32_MOD).toNat) xs ys := by
  rw [avx2ZipWith16_eq_zipWith]; congr 1; funext a b; exact i32WrapAdd_eq_scalar a b

/-- Scalar byte scan (`u8-vec-find`) from index `idx`. -/
def u8FindScalar (needle : UInt8) : List UInt8 → Nat → Option Nat
  | [], _ => none
  | x :: xs, idx => if x == needle then some idx else u8FindScalar needle xs (idx + 1)

/-- 32-byte AVX2-chunked byte scan (`vpcmpeqb` + `vpmovmskb` skipping whole 32-byte zero-mask chunks). -/
@[simp] def chunkHasByte (needle : UInt8) : List UInt8 → Bool
  | [] => false
  | x :: xs => (x == needle) || chunkHasByte needle xs
def u8FindChunk32Fuel (needle : UInt8) : Nat → List UInt8 → Nat → Option Nat
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | f + 1, x :: rest, idx =>
    let xs := x :: rest
    let front := xs.take 32
    let tail := xs.drop 32
    if chunkHasByte needle front then
      u8FindScalar needle front idx
    else
      u8FindChunk32Fuel needle f tail (idx + front.length)
@[simp] def u8FindChunk32 (needle : UInt8) (xs : List UInt8) (idx : Nat) : Option Nat :=
  u8FindChunk32Fuel needle xs.length xs idx
private theorem u8FindScalar_append_miss (needle : UInt8) (front rest : List UInt8) (idx : Nat)
    (hmiss : chunkHasByte needle front = false) :
    u8FindScalar needle (front ++ rest) idx = u8FindScalar needle rest (idx + front.length) := by
  induction front generalizing idx with
  | nil => simp | cons x xs ih =>
    simp only [chunkHasByte, Bool.or_eq_false_iff] at hmiss
    simp only [List.cons_append, u8FindScalar, hmiss.1, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [ih (idx + 1) hmiss.2, Nat.add_assoc, Nat.add_comm 1 xs.length]
private theorem u8FindScalar_append_hit (needle : UInt8) (front rest : List UInt8) (idx : Nat)
    (hhit : chunkHasByte needle front = true) :
    u8FindScalar needle (front ++ rest) idx = u8FindScalar needle front idx := by
  induction front generalizing idx with
  | nil => simp [chunkHasByte] at hhit | cons x xs ih =>
    simp only [chunkHasByte, Bool.or_eq_true] at hhit; by_cases heq : (x == needle) = true
    . simp [List.cons_append, u8FindScalar, heq]
    · have hxs : chunkHasByte needle xs = true := by
        cases hhit with | inl h => exact False.elim (heq h) | inr h => exact h
      simp [List.cons_append, u8FindScalar, heq, ih (idx + 1) hxs]
private theorem u8FindChunk32Fuel_eq (needle : UInt8) (fuel : Nat) : forall (xs : List UInt8) (idx : Nat), xs.length <=
    fuel -> u8FindChunk32Fuel needle fuel xs idx = u8FindScalar needle xs idx := by
  induction fuel with
  | zero => intro xs idx hle; cases xs with | nil => rfl | cons _ _ => simp at hle
  | succ f ih =>
    intro xs idx hle; cases xs with
    | nil => rfl | cons x rest =>
      unfold u8FindChunk32Fuel; dsimp only
      have hsplit : (x :: rest).take 32 ++ (x :: rest).drop 32 = x :: rest := List.take_append_drop 32 (x :: rest)
      by_cases hhit : chunkHasByte needle ((x :: rest).take 32) = true
      . simp only [hhit, reduceIte]
        have hr := u8FindScalar_append_hit needle ((x :: rest).take 32) ((x :: rest).drop 32) idx hhit
        exact Eq.trans hr.symm (congrArg (fun l => u8FindScalar needle l idx) hsplit)
      . have hmiss : chunkHasByte needle ((x :: rest).take 32) = false := Bool.eq_false_iff.mpr hhit
        simp only [hmiss, Bool.false_eq_true, reduceIte]; have hdrop : ((x :: rest).drop 32).length <= f := by grind
        rw [ih ((x :: rest).drop 32) (idx + ((x :: rest).take 32).length) hdrop]
        have hr := u8FindScalar_append_miss needle ((x :: rest).take 32) ((x :: rest).drop 32) idx hmiss
        exact Eq.trans hr.symm (congrArg (fun l => u8FindScalar needle l idx) hsplit)

/-- Exact 32-byte AVX2 `u8-vec-find` equivalence: skipping whole zero-mask 32-byte chunks
    returns the exact least matching byte index returned by the scalar scan. -/
theorem u8_vec_find_first_exact (needle : UInt8) (xs : List UInt8) (idx : Nat) :
    u8FindChunk32 needle xs idx = u8FindScalar needle xs idx :=
  u8FindChunk32Fuel_eq needle xs.length xs idx (Nat.le_refl _)

/-- Path-safe module identifier validation matching `xa-mod-valid-name-p` in `src/xa_comp_mac.aln`:
    1..64 bytes, 1..8 `.`-separated segments, each segment starting with `[A-Za-z_]` and continuing with `[A-Za-z0-9_-]`. -/
def modAlphaChar (c : Char) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || (n == 95)
def modRestChar (c : Char) : Bool :=
  modAlphaChar c || ((48 ≤ c.toNat && c.toNat ≤ 57) || (c.toNat == 45))
def modValidCharsLoop (segStart : Bool) (segCnt : Nat) : List Char → Bool
  | [] => !segStart && decide (segCnt ≤ 8)
  | c :: cs =>
    if c == '.' then
      if segStart || decide (segCnt ≥ 8) then false else modValidCharsLoop true (segCnt + 1) cs
    else if segStart then
      if modAlphaChar c then modValidCharsLoop false segCnt cs else false
    else
      if modRestChar c then modValidCharsLoop false segCnt cs else false
@[simp] def modValidName (s : String) : Bool :=
  let cs := s.toList
  (1 ≤ cs.length && cs.length ≤ 64) && modValidCharsLoop true 1 cs
private theorem modAlpha_not_bad (c : Char) (h : modAlphaChar c = true) :
    c ≠ '.' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ ' ' := by
  simp only [modAlphaChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
private theorem modRest_not_bad (c : Char) (h : modRestChar c = true) :
    c ≠ '.' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ ' ' := by
  simp only [modRestChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  (rcases h with ha | hnum); . exact modAlpha_not_bad c ha
  . refine (.intro ?_ (.intro ?_ (.intro ?_ ?_))) <;> intro heq <;> subst heq <;> simp at hnum
private theorem modValidLoop_safe (cs : List Char) :
    ∀ segStart segCnt, modValidCharsLoop segStart segCnt cs = true →
      segCnt + cs.count '.' ≤ 8 ∧
      '/' ∉ cs ∧ '\\' ∉ cs ∧ ' ' ∉ cs ∧
      (∀ rest, cs = '.' :: rest → segStart = false) ∧
      (∀ pre rest, cs = pre ++ '.' :: '.' :: rest → False) := by
  induction cs with
  | nil =>
    intro segStart segCnt hok; unfold modValidCharsLoop at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨by simp [hok.2], by simp, by simp, by simp, ?_, ?_⟩
    (. intro rest h; cases h); . intro pre rest h; cases pre with | nil => cases h | cons _ _ => cases h
  | cons c rest ih =>
    intro segStart segCnt hok; unfold modValidCharsLoop at hok; by_cases hdot : c == '.'
    . have hcd : c = '.' := beq_iff_eq.mp hdot; subst hcd
      have hguard : (segStart || decide (segCnt >= 8)) = false := by simp_all
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard; have hssF : segStart = false := hguard.1
      simp only [hdot, hssF, Bool.false_or, decide_eq_false_iff_not.mpr hguard.2, ↓reduceIte] at hok
      have hrec := ih true (segCnt + 1) hok
      have hcnt : segCnt + ('.' :: rest).count '.' ≤ 8 := by
        grind
      refine ⟨hcnt, by simp [hrec.2.1], by simp [hrec.2.2.1], by simp [hrec.2.2.2.1], ?_, ?_⟩
      . intro _ _; exact hssF
      . intro pre xs hpe; cases pre with
        | nil => cases (List.cons.inj hpe); rename_i _ htail; have hf := hrec.2.2.2.2.1 xs htail; cases hf
        | cons _ ps => cases (List.cons.inj hpe); rename_i _ htail; exact hrec.2.2.2.2.2 ps xs htail
    · have hne_dot : c ≠ '.' := fun h => hdot (beq_iff_eq.mpr h)
      have hdotF : (c == '.') = false := Bool.eq_false_iff.mpr hdot; cases hss : segStart with
      | true =>
        simp only [hdotF, hss, Bool.false_eq_true, reduceIte] at hok; cases ha : modAlphaChar c with
        | false => rw [ha] at hok; simp at hok | true =>
          simp only [ha, reduceIte] at hok; have hbad := modAlpha_not_bad c ha; have hrec := ih false segCnt hok
          have hcnt : segCnt + (c :: rest).count '.' ≤ 8 := by
            simp_all
          refine ⟨hcnt, by simp [hbad.2.1.symm, hrec.2.1], by simp [hbad.2.2.1.symm, hrec.2.2.1], by simp [hbad.2.2.2.symm, hrec.2.2.2.1], ?_, ?_⟩
          . intro _ hc; exact False.elim (hne_dot (List.cons.inj hc).1)
          . intro pre xs hpe; cases pre with
            | nil => exact False.elim (hbad.1 (List.cons.inj hpe).1)
            | cons _ ps => exact hrec.2.2.2.2.2 ps xs (List.cons.inj hpe).2
      | false =>
        simp only [hdotF, hss, Bool.false_eq_true, reduceIte] at hok; cases hr : modRestChar c with
        | false => rw [hr] at hok; simp at hok | true =>
          simp only [hr, reduceIte] at hok; have hbad := modRest_not_bad c hr; have hrec := ih false segCnt hok
          have hcnt : segCnt + (c :: rest).count '.' ≤ 8 := by
            simp_all
          refine ⟨hcnt, by simp [hbad.2.1.symm, hrec.2.1], by simp [hbad.2.2.1.symm, hrec.2.2.1], by simp [hbad.2.2.2.symm, hrec.2.2.2.1], ?_, ?_⟩
          . intro _ hc; exact False.elim (hne_dot (List.cons.inj hc).1)
          . intro pre xs hpe; cases pre with
            | nil => exact False.elim (hbad.1 (List.cons.inj hpe).1)
            | cons _ ps => exact hrec.2.2.2.2.2 ps xs (List.cons.inj hpe).2

/-- Soundness of path-safe module validation: any accepted module name has length `1..64`,
    at most 8 `.`-separated segments (`1 + count '.' ≤ 8`), contains no path separators
    (`'/'`, `'\\'`), no whitespace (`' '`), no leading `'.'`, no `..` directory traversal
    sequences, and explicitly rejects canonical traversal and >8-segment attacks. -/
theorem module_name_validator_rejects_traversal :
    (∀ s : String, modValidName s = true →
      1 ≤ s.toList.length ∧ s.toList.length ≤ 64 ∧
      1 + s.toList.count '.' ≤ 8 ∧
      '/' ∉ s.toList ∧ '\\' ∉ s.toList ∧ ' ' ∉ s.toList ∧
      (∀ rest, s.toList = '.' :: rest → False) ∧
      (∀ pre rest, s.toList = pre ++ '.' :: '.' :: rest → False)) ∧
    (modValidName "../evil" = false ∧
     modValidName "..\\evil" = false ∧
     modValidName "a/../b" = false ∧
     modValidName "a..b" = false ∧
     modValidName "/etc/passwd" = false ∧
     modValidName ".hidden" = false ∧
     modValidName "a." = false ∧
     modValidName "" = false ∧
     modValidName "a.b.c.d.e.f.g.h" = true ∧
     modValidName "a.b.c.d.e.f.g.h.i" = false ∧
     modValidName "math.vec" = true) := by
  (refine .intro ?_ (by decide)); intro s hs; simp only [modValidName, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hs1 := modValidLoop_safe s.toList true 1 hs.2
  refine ⟨hs.1.1, hs.1.2, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, ?_, hs1.2.2.2.2.2⟩
  intro rest hhd; cases hs1.2.2.2.2.1 rest hhd


/-! ============================================================================
    Axiom Footprint Certification (must contain ZERO sorryAx, ZERO custom axioms)
    ============================================================================ -/


#print axioms isFixnum_iff_mod8
#print axioms encodeFix_isFixnum
#print axioms decodeFix_encodeFix
#print axioms fxGuard2_implies_both_fixnum
#print axioms rawFxAdd_preserves_fixnum
#print axioms rawFxSub_preserves_fixnum
#print axioms rawFxMul_preserves_fixnum
#print axioms rawFxAnd_preserves_fixnum
#print axioms rawFxOr_preserves_fixnum
#print axioms rawFxXor_preserves_fixnum
#print axioms rawFxShl_preserves_fixnum
#print axioms rawFxShr_preserves_fixnum
#print axioms guarded_fx_never_forges_pointer
#print axioms unguarded_fxAdd_forges_pointer_tag
#print axioms boxSubtag_injective
#print axioms boxSubtag_pairwise_disjoint
#print axioms subtagOf_makeBoxHeader
#print axioms vecRefDispatch_implies_vec
#print axioms vecRefDispatch_never_reads_raw_payload
#print axioms vecRefDispatch_never_exposes_raw_bits_as_ptr
#print axioms fs_implies_fsRo
#print axioms fsRo_denies_fs_write
#print axioms cap_monotone
#print axioms pure_noninterference
#print axioms sandbox_never_permits_jit
#print axioms jit_and_try_caps_independent
#print axioms pure_program_noninterference
#print axioms Heap.extends_refl
#print axioms Heap.extends_trans
#print axioms Heap.allocCons_extends
#print axioms Heap.allocCons_lookup_new
#print axioms InSpine.lookup_lt
#print axioms InSpine.mono_addr_bound
#print axioms allocListSpine_extends
#print axioms allocListSpine_fresh
#print axioms evalSpine_extends
#print axioms evalSpineList_extends
#print axioms freshSpine_disjoint_from_old_heap
#print axioms oldShallowFreshSpine_aliases_shared_tail
#print axioms aAdd_zero_right
#print axioms aAdd_zero_left
#print axioms aMul_one_right
#print axioms aMul_one_left
#print axioms aMul_distrib
#print axioms aSub_add_cancel
#print axioms aAnd_true_left
#print axioms aAnd_nil_left
#print axioms aNot_not_not
#print axioms aNot_not_preserves_truthiness
#print axioms not_not_unsound
#print axioms not_not_unsound_all_ints
#print axioms and_true_unsound
#print axioms and_true_unsound_all_ints
#print axioms nurseryCheck_iff_nursery
#print axioms nurseryCheck_non_nursery_false
#print axioms FlatHeap.mutateEntry_lookup_self
#print axioms FlatHeap.mutateEntry_lookup_ne
#print axioms FlatHeap.allocCopy_lookup_old
#print axioms FlatHeap.allocCopy_lookup_new
#print axioms fbip_vec_updates_only_idx
#print axioms non_aliasing_preservation
#print axioms fbip_vec_matches_functional_copy
#print axioms fbip_vec_never_mutates_readonly_or_oldgen
#print axioms fbip_vec_aliased_unsound_counterexample
#print axioms hamt_fbip_never_mutates_const_or_oldgen_maps
#print axioms hamt_fbip_never_mutates_const_or_oldgen_nodes
#print axioms hamt_fbip_never_mutates_const_or_oldgen_leaves
#print axioms hamt_fbip_empty_map_preserved
#print axioms hamt_fbip_get_self
#print axioms hamt_fbip_get_other
#print axioms hamt_fbip_count_accounting
#print axioms hamt_fbip_matches_persistent
#print axioms hamt_fbip_frame_isolation
#print axioms hamt_gc_promote_preserves_get
#print axioms hamt_fbip_post_alloc_gc_recheck_sound
#print axioms hamt_fbip_aliased_unsound_counterexample
#print axioms consLin_vecLin_noninterference
#print axioms legacy_prefixed_lin_table_collision
#print axioms fbip_axpy_preserves_inputs
#print axioms fbip_axpy_linear_matches_functional
#print axioms boxed_vec_fbip_nursery_guard_sound
#print axioms avx2_requires_osxsave_and_xgetbv_ymm
#print axioms avx2_rejects_missing_osxsave_or_xcr0_ymm
#print axioms avx2_partition_exact_forall_n
#print axioms avx2_map_eq_scalar
#print axioms avx2_zipWith_eq_scalar
#print axioms avx2_axpy_int_exact
#print axioms host_mode_unrestricted
#print axioms try_mode_unrestricted
#print axioms sandbox_runtime_cap_blocks_ungranted
#print axioms sandbox_cap_zero_blocks_all
#print axioms sandbox_unconditionally_denies_host_only_ops
#print axioms stack_guard_traps_before_overflow
#print axioms stack_guard_allows_headroom
#print axioms stack_frame_push_traps_at_redzone
#print axioms stack_guard_u64_traps_at_or_below_floor
#print axioms stack_guard_int_traps_without_underflow
#print axioms seccomp_bpf_eq_spec
#print axioms seccomp_rejects_non_x86_64
#print axioms seccomp_forbids_exec_mmap
#print axioms seccomp_enforces_wx_mprotect
#print axioms seccomp_read_only_stdin
#print axioms seccomp_write_only_stdout
#print axioms seccomp_denies_dangerous_syscalls
#print axioms seccomp_bpf_forbids_exec_mmap
#print axioms seccomp_bpf_enforces_wx_mprotect
#print axioms seccomp_mmap_requires_anon_and_no_fd
#print axioms seccomp_allow_characterization
#print axioms seccomp_kills_x32_syscalls
#print axioms evac_budget_sound
#print axioms evac_budget_traps_oversize
#print axioms arity_check_sound
#print axioms mv_roots_scrub_sound
#print axioms fbip_reverse_eq_list_reverse
#print axioms fbip_reverse_never_mutates_oldgen_or_const
#print axioms fbip_reverse_frame_isolation
#print axioms fbip_reverse_aliased_unsound_counterexample
#print axioms swar_ascii_lower_byte_exact
#print axioms swar_ascii_lower_no_carry
#print axioms swar_ascii_lower_idempotent
#print axioms swar_ascii_lower_case_invariant
#print axioms symcase_verify_prevents_collision
#print axioms symcase_key3_fits_fixnum
#print axioms bce_guard_implies_in_bounds
#print axioms bce_unchecked_requires_counterexample
#print axioms arena_fast_reset_preserves_outer_objects
#print axioms arena_evacuate_no_dangling_arena_ptrs
#print axioms arena_dirty_flag_prevents_unsafe_reset
#print axioms arena_fbip_mark_prevents_outer_to_arena_write
#print axioms arena_catch_tls_disjoint
#print axioms unique_affine_at_most_once_consume
#print axioms unique_borrow_before_consume_safe
#print axioms unique_branch_join_sound
#print axioms fn_caps_transitive_subset_sound
#print axioms fn_caps_pure_forbids_effect
#print axioms avx2_8wide_partition_exact
#print axioms avx2_32wide_partition_exact
#print axioms i32_vec_wrap_add_eq_scalar
#print axioms u8_vec_find_first_exact
#print axioms module_name_validator_rejects_traversal


end AlienSecurityInvariants
