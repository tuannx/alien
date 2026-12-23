-- @alien-proof: extracted
-- Lean 4.36.0 (Init-only, axiom-audited) proofs for live --typed extracted
-- AlienFS wire geometry, profile caps, superblock stride, alignment, padding,
-- and emergency security reserve in `lib/os/fs_wire.aln` (`OsFsWireTypedExtracted`).
import Init
import AlienPrelude
import AlienTypedPrelude
import AlienSimp
import OsFsWireTypedExtracted

namespace OsFsWireTypedProofs

open AlienPrelude AlienTypedPrelude AlienSimp OsFsWireTypedExtracted

/-! ## Section 1: Private Fix61 Arithmetic, Bitmask & List-Sum Helpers -/

private theorem fw_i64_lit {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    (Int64.ofInt n).toInt = n :=
  alien_i64_ofInt_toInt (by alien_bounds) (by alien_bounds)

private theorem fw_in61_lit {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    alienInFix61I64 (Int64.ofInt n) :=
  alien_inFix61I64_ofInt n h0 h1

private theorem fw_aOfI64_lit {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    AVal.int n = aOfI64 (Int64.ofInt n) := by
  rw [aOfI64, fw_i64_lit h0 h1]

private theorem fw_fx61Add {a b : Int64}
    (ha : alienInFix61I64 a) (hb : alienInFix61I64 b)
    (hs : alienInFix61 (a.toInt + b.toInt)) :
    (aFx61Add a b).toInt = a.toInt + b.toInt := by
  simp only [aFx61Add, aFx61OfInt_toInt, aFxAddInt,
    alien_fxWrap_of_bounds ha, alien_fxWrap_of_bounds hb, alien_fxWrap_of_bounds hs]

private theorem fw_fx61Sub {a b : Int64}
    (ha : alienInFix61I64 a) (hb : alienInFix61I64 b)
    (hs : alienInFix61 (a.toInt - b.toInt)) :
    (aFx61Sub a b).toInt = a.toInt - b.toInt := by
  simp only [aFx61Sub, aFx61OfInt_toInt, aFxSubInt,
    alien_fxWrap_of_bounds ha, alien_fxWrap_of_bounds hb, alien_fxWrap_of_bounds hs]

private theorem fw_fx61Mul {a b : Int64}
    (ha : alienInFix61I64 a) (hb : alienInFix61I64 b)
    (hp : alienInFix61 (a.toInt * b.toInt)) :
    (aFx61Mul a b).toInt = a.toInt * b.toInt := by
  simp only [aFx61Mul, aFx61OfInt_toInt, aFxMulInt,
    alien_fxWrap_of_bounds ha, alien_fxWrap_of_bounds hb, alien_fxWrap_of_bounds hp]

private theorem fw_fx61Div_nonneg {a b : Int64}
    (ha0 : 0 <= a.toInt) (ha1 : a.toInt < aFxHalf) (hb0 : 0 < b.toInt) :
    (aFx61Div a b).toInt = a.toInt / b.toInt := by
  have hdiv := alien_fdiv_nonneg ha0 hb0
  have hq : alienInFix61 (a.toInt / b.toInt) := by
    unfold alienInFix61 aFxHalf at *; omega
  simp only [aFx61Div, aFx61OfInt_toInt, hdiv.1, alien_fxWrap_of_bounds hq]

private theorem fw_fx61Mod_nonneg {a b : Int64}
    (hb0 : 0 < b.toInt) (hb1 : b.toInt < aFxHalf) :
    (aFx61Mod a b).toInt = a.toInt % b.toInt := by
  have hmod := alien_fmod_pos_eq a.toInt b.toInt (by omega)
  have hrem : 0 <= a.toInt % b.toInt /\ a.toInt % b.toInt < b.toInt :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hb0⟩
  have hq : alienInFix61 (a.toInt % b.toInt) := by
    unfold alienInFix61 aFxHalf at *; omega
  simp only [aFx61Mod, aFx61OfInt_toInt, hmod, alien_fxWrap_of_bounds hq]

private theorem fw_fx61ShlLit {a : Int64} {k : Nat}
    (ha0 : 0 <= a.toInt) (ha1 : a.toInt < aFxHalf)
    (hk : k < 61) (hp : alienInFix61 (a.toInt * ((2 ^ k : Nat) : Int))) :
    (aFx61ShlLit a (k : Int)).toInt = a.toInt * ((2 ^ k : Nat) : Int) := by
  have hmod : Int.emod a.toInt aFxModVal = a.toInt :=
    Int.emod_eq_of_lt ha0 (by unfold aFxModVal aFxHalf at *; omega)
  have hk_fx : alienInFix61 (k : Int) := by unfold alienInFix61 aFxHalf; omega
  have hwk : aFxWrap (k : Int) = (k : Int) := alien_fxWrap_of_bounds hk_fx
  have hkm : Int.emod (k : Int) 64 = (k : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  have hsh : ((a.toInt.toNat <<< k : Nat) : Int) = a.toInt * ((2 ^ k : Nat) : Int) := by
    rw [Nat.shiftLeft_eq, Int.natCast_mul]
    have ha_eq : ((a.toInt.toNat : Nat) : Int) = a.toInt := by omega
    rw [ha_eq]
  simp only [aFx61ShlLit, aFx61OfInt_toInt, aFxShlInt, hmod, hwk, hkm,
    Int.toNat_natCast, Int.ofNat_eq_natCast, hsh, alien_fxWrap_of_bounds hp]

private theorem fw_pow2_bounds {k : Nat} (hk : k <= 59) :
    (1 : Int) <= ((2 ^ k : Nat) : Int) /\ ((2 ^ k : Nat) : Int) < aFxHalf := by
  have hpos : 1 <= (2 ^ k : Nat) := Nat.pow_pos (by decide)
  have h1 : (2 ^ k : Nat) <= 2 ^ 59 := Nat.pow_le_pow_right (by decide) hk
  have h2 : (2 ^ 59 : Nat) < 1152921504606846976 := by decide
  unfold aFxHalf; omega

private theorem fw_pow2_and_sub1 (k : Nat) : (2 ^ k &&& (2 ^ k - 1)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

private theorem fw_fx61And_nonneg {a b : Int64}
    (ha0 : 0 <= a.toInt) (ha1 : a.toInt < aFxHalf)
    (hb0 : 0 <= b.toInt) (hb1 : b.toInt < aFxHalf) :
    (aFx61And a b).toInt = ((a.toInt.toNat &&& b.toInt.toNat : Nat) : Int) := by
  have hma : Int.emod a.toInt aFxModVal = a.toInt :=
    Int.emod_eq_of_lt ha0 (by unfold aFxModVal aFxHalf at *; omega)
  have hmb : Int.emod b.toInt aFxModVal = b.toInt :=
    Int.emod_eq_of_lt hb0 (by unfold aFxModVal aFxHalf at *; omega)
  have hle : (a.toInt.toNat &&& b.toInt.toNat) <= a.toInt.toNat := Nat.and_le_left
  have hr : alienInFix61 ((a.toInt.toNat &&& b.toInt.toNat : Nat) : Int) := by
    unfold alienInFix61 aFxHalf at *; omega
  simp only [aFx61And, aFx61OfInt_toInt, aFxAndInt, hma, hmb,
    Int.ofNat_eq_natCast, alien_fxWrap_of_bounds hr]

private theorem fw_nat_and_neg_pow2_exact {x k : Nat} (hk : k <= 59) (hx : x < 2 ^ 60) :
    (x &&& (2 ^ 61 - 2 ^ k)) = (x / 2 ^ k) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hrhs : ((x / 2 ^ k) * 2 ^ k).testBit i = (if i < k then false else x.testBit i) := by
    have hmul : (x / 2 ^ k) * 2 ^ k = (x >>> k) <<< k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [hmul, Nat.testBit_shiftLeft]
    by_cases hlt : i < k
    · have hge : ¬(k <= i) := by omega
      simp [hlt, hge]
    · have hge : k <= i := by omega
      simp [hlt, hge, Nat.testBit_shiftRight, Nat.add_sub_cancel' hge]
  rw [hrhs]
  have hmask : (2 ^ 61 - 2 ^ k).testBit i = (decide (k <= i) && decide (i < 61)) := by
    have heq : 2 ^ 61 - 2 ^ k = (2 ^ (61 - k) - 1) * 2 ^ k := by
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [heq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h1 : k <= i <;> by_cases h2 : i < 61 <;> simp [h1, h2] <;> omega
  rw [hmask]
  by_cases hlt : i < k
  · have hge : ¬(k <= i) := by omega
    simp [hlt, hge]
  · have hge : k <= i := by omega
    by_cases h61 : i < 61
    · simp [hlt, hge, h61]
    · have hzero : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hlt, hge, h61, hzero]

private theorem fw_fx61And_neg_pow2 {x : Int64} {k : Nat}
    (hk : k <= 59) (hx0 : 0 <= x.toInt) (hx1 : x.toInt < aFxHalf) :
    (aFx61And x (aFx61Sub (Int64.ofInt 0) (Int64.ofInt ((2 ^ k : Nat) : Int)))).toInt =
      (((x.toInt.toNat / 2 ^ k) * 2 ^ k : Nat) : Int) := by
  have hp := fw_pow2_bounds hk
  have hp1 : (1 : Int) <= ((2 ^ k : Nat) : Int) := hp.1
  have hp2 : ((2 ^ k : Nat) : Int) < aFxHalf := hp.2
  have h0_lit := fw_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have hp_lit := fw_i64_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf at *; omega) hp2
  have hsub : (aFx61Sub (Int64.ofInt 0) (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt =
      -((2 ^ k : Nat) : Int) := by
    rw [fw_fx61Sub (fw_in61_lit (by alien_bounds) (by alien_bounds))
          (fw_in61_lit (by unfold aFxHalf at *; omega) hp2)
          (by rw [h0_lit, hp_lit]; unfold alienInFix61 aFxHalf at *; omega), h0_lit, hp_lit]
    omega
  have hmx : Int.emod x.toInt aFxModVal = x.toInt :=
    Int.emod_eq_of_lt hx0 (by unfold aFxModVal aFxHalf at *; omega)
  have hmp : Int.emod (-((2 ^ k : Nat) : Int)) aFxModVal = (aFxModVal - ((2 ^ k : Nat) : Int)) := by
    have h1 : Int.emod (-((2 ^ k : Nat) : Int) + aFxModVal) aFxModVal =
        Int.emod (-((2 ^ k : Nat) : Int)) aFxModVal := Int.add_emod_right _ _
    have h2 : Int.emod (-((2 ^ k : Nat) : Int) + aFxModVal) aFxModVal =
        -((2 ^ k : Nat) : Int) + aFxModVal :=
      Int.emod_eq_of_lt (by unfold aFxModVal aFxHalf at *; omega)
        (by unfold aFxModVal aFxHalf at *; omega)
    omega
  have hmod_nat : (aFxModVal - ((2 ^ k : Nat) : Int)).toNat = 2 ^ 61 - 2 ^ k := by
    unfold aFxModVal; omega
  have hx_lt60 : x.toInt.toNat < 2 ^ 60 := by unfold aFxHalf at hx1; omega
  have hand := fw_nat_and_neg_pow2_exact hk hx_lt60
  have hle : (x.toInt.toNat / 2 ^ k) * 2 ^ k <= x.toInt.toNat := Nat.div_mul_le_self _ _
  have hr : alienInFix61 (((x.toInt.toNat / 2 ^ k) * 2 ^ k : Nat) : Int) := by
    unfold alienInFix61 aFxHalf at *; omega
  simp only [aFx61And, aFx61OfInt_toInt, aFxAndInt, hsub, hmx, hmp, hmod_nat, hand,
    Int.ofNat_eq_natCast, alien_fxWrap_of_bounds hr]

private theorem fw_aval_div_nonneg {a b : Int64}
    (ha0 : 0 <= a.toInt) (ha1 : a.toInt < aFxHalf)
    (hb0 : 0 < b.toInt) (hb1 : b.toInt < aFxHalf) :
    aFxDiv (aOfI64 a) (aOfI64 b) = aOfI64 (aFx61Div a b) := by
  have hf1 : aIsFix a.toInt = true := alien_isFix_of_bounds ⟨by unfold aFxHalf; omega, ha1⟩
  have hf2 : aIsFix b.toInt = true := alien_isFix_of_bounds ⟨by unfold aFxHalf; omega, hb1⟩
  have hbeq : (b.toInt == 0) = false := beq_false_of_ne (by omega)
  have hdiv := alien_fdiv_nonneg ha0 hb0
  have hq : alienInFix61 (a.toInt / b.toInt) := by
    unfold alienInFix61 aFxHalf at *; omega
  simp only [aFxDiv, aOfI64, hf1, hf2, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ite_false, hbeq, aFx61Div, aFx61OfInt_toInt, hdiv.1, alien_fxWrap_of_bounds hq]

private theorem fw_aval_mod_nonneg {a b : Int64}
    (ha0 : 0 <= a.toInt) (ha1 : a.toInt < aFxHalf)
    (hb0 : 0 < b.toInt) (hb1 : b.toInt < aFxHalf) :
    aFxMod (aOfI64 a) (aOfI64 b) = aOfI64 (aFx61Mod a b) := by
  have hf1 : aIsFix a.toInt = true := alien_isFix_of_bounds ⟨by unfold aFxHalf; omega, ha1⟩
  have hf2 : aIsFix b.toInt = true := alien_isFix_of_bounds ⟨by unfold aFxHalf; omega, hb1⟩
  have hbeq : (b.toInt == 0) = false := beq_false_of_ne (by omega)
  simp only [aFxMod, aOfI64, hf1, hf2, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ite_false, hbeq, aFx61Mod, aFx61OfInt_toInt]

private def listIntSum : List Int -> Int
  | [] => 0
  | x :: xs => x + listIntSum xs

private theorem listIntSum_append (xs ys : List Int) :
    listIntSum (xs ++ ys) = listIntSum xs + listIntSum ys := by
  induction xs with
  | nil => simp [listIntSum]
  | cons x xs ih => simp [listIntSum, ih]; omega

private theorem listIntSum_reverse (xs : List Int) :
    listIntSum xs.reverse = listIntSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listIntSum, listIntSum_append, ih]; omega

private def aOfIntList : List Int -> AVal
  | [] => AVal.nil
  | x :: xs => AVal.pair (AVal.int x) (aOfIntList xs)

private theorem aIsList_aOfIntList (xs : List Int) : aIsList (aOfIntList xs) = true := by
  cases xs <;> rfl

private theorem aReverse_aOfIntList_aux (xs acc : List Int) :
    aRevAcc (aOfIntList xs) (aOfIntList acc) = aOfIntList (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [aOfIntList, aRevAcc, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (x :: acc)

private theorem aReverse_aOfIntList (xs : List Int) :
    aReverse (aOfIntList xs) = aOfIntList xs.reverse := by
  simpa [aReverse, aOfIntList] using aReverse_aOfIntList_aux xs []

private theorem fw_aFx_arith_int {a b : Int}
    (ha : alienInFix61 a) (hb : alienInFix61 b) :
    (aFxLe (AVal.int a) (AVal.int b) = aBool (decide (a <= b))) /\
    (aFxLt (AVal.int a) (AVal.int b) = aBool (decide (a < b))) /\
    (aFxGt (AVal.int a) (AVal.int b) = aBool (decide (a > b))) /\
    (aFxGe (AVal.int a) (AVal.int b) = aBool (decide (a >= b))) /\
    (aFxEq (AVal.int a) (AVal.int b) = aBool (decide (a = b))) := by
  have h1 : aIsFix a = true := alien_isFix_of_bounds ha
  have h2 : aIsFix b = true := alien_isFix_of_bounds hb
  simp only [aFxLe, aFxLt, aFxGt, aFxGe, aFxEq, h1, h2, Bool.and_self, ite_true, and_self]

private theorem fw_aFxSub_int {a b : Int}
    (ha : alienInFix61 a) (hb : alienInFix61 b) (hs : alienInFix61 (a - b)) :
    aFxSub (AVal.int a) (AVal.int b) = AVal.int (a - b) := by
  have h1 : aIsFix a = true := alien_isFix_of_bounds ha
  have h2 : aIsFix b = true := alien_isFix_of_bounds hb
  simp only [aFxSub, h1, h2, Bool.and_self, ite_true, aFxSubInt,
    alien_fxWrap_of_bounds ha, alien_fxWrap_of_bounds hb, alien_fxWrap_of_bounds hs]

private theorem fw_aFxAdd_int {a b : Int}
    (ha : alienInFix61 a) (hb : alienInFix61 b) (hs : alienInFix61 (a + b)) :
    aFxAdd (AVal.int a) (AVal.int b) = AVal.int (a + b) := by
  have h1 : aIsFix a = true := alien_isFix_of_bounds ha
  have h2 : aIsFix b = true := alien_isFix_of_bounds hb
  simp only [aFxAdd, h1, h2, Bool.and_self, ite_true, aFxAddInt,
    alien_fxWrap_of_bounds ha, alien_fxWrap_of_bounds hb, alien_fxWrap_of_bounds hs]

private theorem fw_aFxShl1_int {a : Int}
    (ha0 : 0 <= a) (ha1 : a < aFxHalf) (hs : alienInFix61 (2 * a)) :
    aFxShl (AVal.int a) (AVal.int 1) = AVal.int (2 * a) := by
  have ha : alienInFix61 a := by unfold alienInFix61 aFxHalf at *; omega
  have h1 : aIsFix a = true := alien_isFix_of_bounds ha
  have h2 : aIsFix 1 = true := by decide
  have hmod : Int.emod a aFxModVal = a :=
    Int.emod_eq_of_lt ha0 (by unfold aFxModVal aFxHalf at *; omega)
  have hw1 : aFxWrap 1 = 1 := by decide
  have hm1 : Int.emod 1 64 = 1 := by decide
  have ht1 : Int.toNat 1 = 1 := rfl
  have hsh : ((a.toNat <<< 1 : Nat) : Int) = 2 * a := by
    rw [Nat.shiftLeft_eq]; omega
  simp only [aFxShl, h1, h2, Bool.and_self, ite_true, aFxShlInt, hmod, hw1, hm1, ht1,
    Int.ofNat_eq_natCast, hsh, alien_fxWrap_of_bounds hs]

private theorem fw_aFxMod_int {a b : Int}
    (ha0 : 0 <= a) (ha1 : a < aFxHalf) (hb0 : 0 < b) (hb1 : b < aFxHalf) :
    aFxMod (AVal.int a) (AVal.int b) = AVal.int (a % b) := by
  have h1 : aIsFix a = true := alien_isFix_of_bounds ⟨by unfold aFxHalf; omega, ha1⟩
  have h2 : aIsFix b = true := alien_isFix_of_bounds ⟨by unfold aFxHalf; omega, hb1⟩
  have hbeq : (b == 0) = false := beq_false_of_ne (by omega)
  have hmod := alien_fmod_pos_eq a b (by omega)
  have hrem : 0 <= a % b /\ a % b < b :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hb0⟩
  have hq : alienInFix61 (a % b) := by unfold alienInFix61 aFxHalf at *; omega
  simp only [aFxMod, h1, h2, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ite_false, hbeq, hmod, alien_fxWrap_of_bounds hq]

/-! ## Section 2: Normative Constants, Profile Caps & Security Reserve (FSW1-FSW3) -/

/-- FSW1: All 15 extracted tier, outcome, superblock-class, and mount-row constants match
    Appendix A.1 exactly in both `AlienNative` and `AVal` (via `*_aval_bridge`), and each
    enumeration group is pairwise distinct. -/
theorem FSW1_constants_and_enums_disjoint [AValModel] :
    (AlienNative.fs_tier_t1.toInt = 1 /\ AlienNative.fs_tier_t2.toInt = 2 /\
     AlienNative.fs_tier_t3.toInt = 3 /\
     AlienNative.fs_outcome_ok.toInt = 0 /\ AlienNative.fs_outcome_err_clean.toInt = 1 /\
     AlienNative.fs_outcome_committed_repair.toInt = 2 /\ AlienNative.fs_outcome_indeterminate.toInt = 3 /\
     AlienNative.fs_sb_blank.toInt = 0 /\ AlienNative.fs_sb_invalid_header.toInt = 1 /\
     AlienNative.fs_sb_valid.toInt = 2 /\ AlienNative.fs_sb_torn.toInt = 3 /\
     AlienNative.fs_row_corrupt.toInt = 1 /\ AlienNative.fs_row_clean.toInt = 2 /\
     AlienNative.fs_row_repair.toInt = 3 /\ AlienNative.fs_row_fallback_quarantine.toInt = 4) /\
    (fs_tier_t1 = AVal.int 1 /\ fs_tier_t2 = AVal.int 2 /\ fs_tier_t3 = AVal.int 3 /\
     fs_outcome_ok = AVal.int 0 /\ fs_outcome_err_clean = AVal.int 1 /\
     fs_outcome_committed_repair = AVal.int 2 /\ fs_outcome_indeterminate = AVal.int 3 /\
     fs_sb_blank = AVal.int 0 /\ fs_sb_invalid_header = AVal.int 1 /\
     fs_sb_valid = AVal.int 2 /\ fs_sb_torn = AVal.int 3 /\
     fs_row_corrupt = AVal.int 1 /\ fs_row_clean = AVal.int 2 /\
     fs_row_repair = AVal.int 3 /\ fs_row_fallback_quarantine = AVal.int 4) := by
  have h : AlienNative.fs_tier_t1.toInt = 1 /\ AlienNative.fs_tier_t2.toInt = 2 /\
      AlienNative.fs_tier_t3.toInt = 3 /\
      AlienNative.fs_outcome_ok.toInt = 0 /\ AlienNative.fs_outcome_err_clean.toInt = 1 /\
      AlienNative.fs_outcome_committed_repair.toInt = 2 /\ AlienNative.fs_outcome_indeterminate.toInt = 3 /\
      AlienNative.fs_sb_blank.toInt = 0 /\ AlienNative.fs_sb_invalid_header.toInt = 1 /\
      AlienNative.fs_sb_valid.toInt = 2 /\ AlienNative.fs_sb_torn.toInt = 3 /\
      AlienNative.fs_row_corrupt.toInt = 1 /\ AlienNative.fs_row_clean.toInt = 2 /\
      AlienNative.fs_row_repair.toInt = 3 /\ AlienNative.fs_row_fallback_quarantine.toInt = 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  refine ⟨h, ?_⟩
  rw [AlienNative.fs_tier_t1_aval_bridge, AlienNative.fs_tier_t2_aval_bridge,
      AlienNative.fs_tier_t3_aval_bridge, AlienNative.fs_outcome_ok_aval_bridge,
      AlienNative.fs_outcome_err_clean_aval_bridge, AlienNative.fs_outcome_committed_repair_aval_bridge,
      AlienNative.fs_outcome_indeterminate_aval_bridge, AlienNative.fs_sb_blank_aval_bridge,
      AlienNative.fs_sb_invalid_header_aval_bridge, AlienNative.fs_sb_valid_aval_bridge,
      AlienNative.fs_sb_torn_aval_bridge, AlienNative.fs_row_corrupt_aval_bridge,
      AlienNative.fs_row_clean_aval_bridge, AlienNative.fs_row_repair_aval_bridge,
      AlienNative.fs_row_fallback_quarantine_aval_bridge]
  simp only [aOfI64, h, and_self]

/-- FSW2: All 6 `os_fs_profile_max_*` roots return exact T1 vs T2/T3 profile ceilings in both
    `AlienNative` and `AVal` (via `*_aval_bridge`), with strict `T1 < T2/T3` monotonicity. -/
theorem FSW2_profile_caps_tier1_vs_tier23_ordered [AValModel]
    (tier : Int64) (ht : alienInFix61I64 tier) :
    ((AlienNative.os_fs_profile_max_chunk tier).toInt = (if tier.toInt = 1 then 4096 else 65536) /\
     (AlienNative.os_fs_profile_max_ckpt tier).toInt = (if tier.toInt = 1 then 32768 else 4194304) /\
     (AlienNative.os_fs_profile_max_snapshots tier).toInt = (if tier.toInt = 1 then 4 else 32) /\
     (AlienNative.os_fs_profile_max_blobs tier).toInt = (if tier.toInt = 1 then 512 else 1048576) /\
     (AlienNative.os_fs_profile_max_rec_payload tier).toInt = (if tier.toInt = 1 then 16384 else 4194304) /\
     (AlienNative.os_fs_profile_max_spaces tier).toInt = (if tier.toInt = 1 then 19 else 31)) /\
    (os_fs_profile_max_chunk (aOfI64 tier) = aOfI64 (AlienNative.os_fs_profile_max_chunk tier) /\
     os_fs_profile_max_ckpt (aOfI64 tier) = aOfI64 (AlienNative.os_fs_profile_max_ckpt tier) /\
     os_fs_profile_max_snapshots (aOfI64 tier) = aOfI64 (AlienNative.os_fs_profile_max_snapshots tier) /\
     os_fs_profile_max_blobs (aOfI64 tier) = aOfI64 (AlienNative.os_fs_profile_max_blobs tier) /\
     os_fs_profile_max_rec_payload (aOfI64 tier) = aOfI64 (AlienNative.os_fs_profile_max_rec_payload tier) /\
     os_fs_profile_max_spaces (aOfI64 tier) = aOfI64 (AlienNative.os_fs_profile_max_spaces tier)) := by
  have h1 : (Int64.ofInt 1).toInt = 1 := fw_i64_lit (by alien_bounds) (by alien_bounds)
  refine ⟨?_,
    AlienNative.os_fs_profile_max_chunk_aval_bridge tier ht,
    AlienNative.os_fs_profile_max_ckpt_aval_bridge tier ht,
    AlienNative.os_fs_profile_max_snapshots_aval_bridge tier ht,
    AlienNative.os_fs_profile_max_blobs_aval_bridge tier ht,
    AlienNative.os_fs_profile_max_rec_payload_aval_bridge tier ht,
    AlienNative.os_fs_profile_max_spaces_aval_bridge tier ht⟩
  by_cases heq : tier.toInt = 1
  · simp only [AlienNative.os_fs_profile_max_chunk, AlienNative.os_fs_profile_max_ckpt,
      AlienNative.os_fs_profile_max_snapshots, AlienNative.os_fs_profile_max_blobs,
      AlienNative.os_fs_profile_max_rec_payload, AlienNative.os_fs_profile_max_spaces,
      aFx61Eq, h1, heq, decide_true, ite_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · simp only [AlienNative.os_fs_profile_max_chunk, AlienNative.os_fs_profile_max_ckpt,
      AlienNative.os_fs_profile_max_snapshots, AlienNative.os_fs_profile_max_blobs,
      AlienNative.os_fs_profile_max_rec_payload, AlienNative.os_fs_profile_max_spaces,
      aFx61Eq, h1, heq, decide_false, ite_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- FSW3: `os_fs_security_reserve_min` equals `max_spaces * 89 + 264` in both `AlienNative` and
    `AVal`, and leaves strict positive checkpoint headroom on both T1 (1955 < 32768) and
    T2/T3 (3023 < 4194304). -/
theorem FSW3_security_reserve_min_exact_and_within_ckpt [AValModel]
    (ms : Int64) (h0 : 0 <= ms.toInt) (h1 : ms.toInt <= 1000) :
    (AlienNative.os_fs_security_reserve_min ms).toInt = ms.toInt * 89 + 264 /\
    os_fs_security_reserve_min (aOfI64 ms) = AVal.int (ms.toInt * 89 + 264) /\
    (AlienNative.os_fs_security_reserve_min (AlienNative.os_fs_profile_max_spaces (Int64.ofInt 1))).toInt <
      (AlienNative.os_fs_profile_max_ckpt (Int64.ofInt 1)).toInt /\
    (AlienNative.os_fs_security_reserve_min (AlienNative.os_fs_profile_max_spaces (Int64.ofInt 2))).toInt <
      (AlienNative.os_fs_profile_max_ckpt (Int64.ofInt 2)).toInt := by
  have hms : alienInFix61I64 ms := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have h89 := fw_i64_lit (n := 89) (by alien_bounds) (by alien_bounds)
  have hmul1 : (aFx61Mul ms (Int64.ofInt 89)).toInt = ms.toInt * 89 := by
    rw [fw_fx61Mul hms (fw_in61_lit (by alien_bounds) (by alien_bounds))
          (by rw [h89]; unfold alienInFix61 aFxHalf; omega), h89]
  have hadd1 : (aFx61Add (Int64.ofInt 16) (aFx61Mul (Int64.ofInt 8) (Int64.ofInt 31))).toInt = 264 := by decide
  have hexact : (AlienNative.os_fs_security_reserve_min ms).toInt = ms.toInt * 89 + 264 := by
    unfold AlienNative.os_fs_security_reserve_min
    rw [fw_fx61Add (aFx61Mul_inFix61 _ _) (aFx61Add_inFix61 _ _)
          (by rw [hmul1, hadd1]; unfold alienInFix61 aFxHalf; omega), hmul1, hadd1]
  refine ⟨hexact, ?_, by decide, by decide⟩
  rw [AlienNative.os_fs_security_reserve_min_aval_bridge ms hms, aOfI64, hexact]

/-! ## Section 3: Power-of-2 Predicate & Superblock Stride / Slots (FSW4-FSW8) -/

/-- FSW4: `os_fs_pow2_p` characterizes positive integers with `(n &&& (n - 1)) = 0` in both
    `AlienNative` and `AVal` (via `os_fs_pow2_p_aval_bridge`). -/
theorem FSW4_pow2_p_exact_nat_bit_characterization [AValModel]
    (n : Int64) (hn : alienInFix61I64 n) :
    (AlienNative.os_fs_pow2_p n = true <->
      (0 < n.toInt /\ (n.toInt.toNat &&& (n.toInt.toNat - 1)) = 0)) /\
    os_fs_pow2_p (aOfI64 n) = aOfBool (AlienNative.os_fs_pow2_p n) := by
  refine ⟨?_, AlienNative.os_fs_pow2_p_aval_bridge n hn⟩
  unfold AlienNative.os_fs_pow2_p
  have h0 := fw_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have h1 := fw_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)
  have hn_hi : n.toInt < aFxHalf := hn.2
  by_cases hpos : 0 < n.toInt
  · have hsub : (aFx61Sub n (Int64.ofInt 1)).toInt = n.toInt - 1 := by
      rw [fw_fx61Sub hn (fw_in61_lit (by alien_bounds) (by alien_bounds))
            (by rw [h1]; unfold alienInFix61 aFxHalf at *; omega), h1]
    have hand : (aFx61And n (aFx61Sub n (Int64.ofInt 1))).toInt =
        ((n.toInt.toNat &&& (n.toInt.toNat - 1) : Nat) : Int) := by
      rw [fw_fx61And_nonneg (by omega) hn_hi (by rw [hsub]; omega) (by rw [hsub]; omega)]
      have ht : (aFx61Sub n (Int64.ofInt 1)).toInt.toNat = n.toInt.toNat - 1 := by
        rw [hsub]; omega
      rw [ht]
    simp only [aFx61Gt, aFx61Eq, h0, hpos, decide_true, Bool.true_and, hand,
      decide_eq_true_eq, true_and]
    omega
  · simp only [aFx61Gt, h0, hpos, decide_false, Bool.false_and, Bool.false_eq_true, false_and]

/-- FSW5: Every representable power of two `2^k` (`k <= 59`) satisfies `os_fs_pow2_p = true`
    in both `AlienNative` and `AVal`. -/
theorem FSW5_pow2_p_accepts_all_valid_2pow [AValModel] (k : Nat) (hk : k <= 59) :
    AlienNative.os_fs_pow2_p (Int64.ofInt ((2 ^ k : Nat) : Int)) = true /\
    os_fs_pow2_p (AVal.int ((2 ^ k : Nat) : Int)) = aOfBool true := by
  have hp := fw_pow2_bounds hk
  have hfx := fw_in61_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf; omega) hp.2
  have hlit := fw_i64_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf; omega) hp.2
  have hchar := FSW4_pow2_p_exact_nat_bit_characterization (Int64.ofInt ((2 ^ k : Nat) : Int)) hfx
  have hnat : (Int64.ofInt ((2 ^ k : Nat) : Int)).toInt.toNat = 2 ^ k := by rw [hlit]; omega
  have htrue : AlienNative.os_fs_pow2_p (Int64.ofInt ((2 ^ k : Nat) : Int)) = true :=
    hchar.1.mpr ⟨by rw [hlit]; omega, by rw [hnat]; exact fw_pow2_and_sub1 k⟩
  refine ⟨htrue, ?_⟩
  rw [fw_aOfI64_lit (by unfold aFxHalf; omega) hp.2, hchar.2, htrue]

/-- FSW6: For every valid power-of-two `prog_unit = 2^k` (`k <= 31`), `os_fs_slot_stride`'s
    zero-idiv bitmask fast path `(99 + pu) & (-pu)` equals the exact ceiling multiple
    `((99 + 2^k) / 2^k) * 2^k` (`>= 100`, `< 100 + 2^k`, divisible by `2^k`), and bridges to `AVal`. -/
theorem FSW6_slot_stride_bitmask_equals_div_for_all_valid_pow2 [AValModel]
    (k : Nat) (hk : k <= 31) :
    let pu := Int64.ofInt ((2 ^ k : Nat) : Int)
    let stride : Int := ((((99 + 2 ^ k) / 2 ^ k) * 2 ^ k : Nat) : Int)
    (AlienNative.os_fs_slot_stride pu).toInt = stride /\
    100 <= stride /\ stride < 100 + ((2 ^ k : Nat) : Int) /\ stride % ((2 ^ k : Nat) : Int) = 0 /\
    os_fs_slot_stride (aOfI64 pu) = aOfI64 (AlienNative.os_fs_slot_stride pu) := by
  dsimp only
  have hpk_le : (2 ^ k : Nat) <= 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  have hpk_pos : 0 < (2 ^ k : Nat) := Nat.pow_pos (by decide)
  have hp := fw_pow2_bounds (by omega : k <= 59)
  have hfx_pu := fw_in61_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf; omega) hp.2
  have hlit_pu := fw_i64_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf; omega) hp.2
  have hpow := FSW5_pow2_p_accepts_all_valid_2pow k (by omega)
  have h99 := fw_i64_lit (n := 99) (by alien_bounds) (by alien_bounds)
  have hadd : (aFx61Add (Int64.ofInt 99) (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt =
      99 + ((2 ^ k : Nat) : Int) := by
    rw [fw_fx61Add (fw_in61_lit (by alien_bounds) (by alien_bounds)) hfx_pu
          (by rw [h99, hlit_pu]; unfold alienInFix61 aFxHalf; omega), h99, hlit_pu]
  have hadd_nat : (aFx61Add (Int64.ofInt 99) (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt.toNat =
      99 + 2 ^ k := by rw [hadd]; omega
  have hstride : (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt =
      ((((99 + 2 ^ k) / 2 ^ k) * 2 ^ k : Nat) : Int) := by
    unfold AlienNative.os_fs_slot_stride
    simp only [hpow.1, ite_true]
    rw [fw_fx61And_neg_pow2 (by omega) (by rw [hadd]; omega)
          (by rw [hadd]; unfold aFxHalf; omega), hadd_nat]
  have hge100 : (100 : Int) <= ((((99 + 2 ^ k) / 2 ^ k) * 2 ^ k : Nat) : Int) := by
    have hq : 99 + 2 ^ k = ((99 + 2 ^ k) / 2 ^ k) * 2 ^ k + (99 + 2 ^ k) % 2 ^ k := by
      have := Nat.div_add_mod (99 + 2 ^ k) (2 ^ k)
      rw [Nat.mul_comm] at this; exact this.symm
    have hrem : (99 + 2 ^ k) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpk_pos
    omega
  have hlt100 : ((((99 + 2 ^ k) / 2 ^ k) * 2 ^ k : Nat) : Int) < 100 + ((2 ^ k : Nat) : Int) := by
    have hle : ((99 + 2 ^ k) / 2 ^ k) * 2 ^ k <= 99 + 2 ^ k := Nat.div_mul_le_self _ _
    omega
  have hdiv : ((((99 + 2 ^ k) / 2 ^ k) * 2 ^ k : Nat) : Int) % ((2 ^ k : Nat) : Int) = 0 := by
    rw [← Int.natCast_emod, Nat.mul_mod_left]; rfl
  refine ⟨hstride, hge100, hlt100, hdiv, ?_⟩
  unfold os_fs_slot_stride AlienNative.os_fs_slot_stride
  rw [aIn61_aOfI64 hfx_pu, alien_aGuard_true,
      AlienNative.os_fs_pow2_p_aval_bridge _ hfx_pu, hpow.1, aTruth_aOfBool]
  simp only [ite_true]
  rw [fw_aOfI64_lit (n := 99) (by alien_bounds) (by alien_bounds),
      fw_aOfI64_lit (n := 0) (by alien_bounds) (by alien_bounds),
      aFxAdd_aOfI64 _ _ (fw_in61_lit (by alien_bounds) (by alien_bounds)) hfx_pu,
      aFxSub_aOfI64 _ _ (fw_in61_lit (by alien_bounds) (by alien_bounds)) hfx_pu,
      aFxAnd_aOfI64 _ _ (aFx61Add_inFix61 _ _) (aFx61Sub_inFix61 _ _),
      aRet61_aOfI64 (aFx61And_inFix61 _ _)]

/-- FSW7: For any non-power-of-two `1 <= pu <= 2^31`, `os_fs_slot_stride` equals
    `((99 + pu) / pu) * pu` (`>= 100`, `< 100 + pu`, divisible by `pu`) in both `AlienNative` and `AVal`. -/
theorem FSW7_slot_stride_non_pow2_exact [AValModel]
    (pu : Int64) (hlo : 1 <= pu.toInt) (hhi : pu.toInt <= 2147483648)
    (hnp : AlienNative.os_fs_pow2_p pu = false) :
    let stride : Int := ((99 + pu.toInt) / pu.toInt) * pu.toInt
    (AlienNative.os_fs_slot_stride pu).toInt = stride /\
    100 <= stride /\ stride < 100 + pu.toInt /\ stride % pu.toInt = 0 /\
    os_fs_slot_stride (aOfI64 pu) = aOfI64 (AlienNative.os_fs_slot_stride pu) := by
  dsimp only
  have hfx_pu : alienInFix61I64 pu := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have h99 := fw_i64_lit (n := 99) (by alien_bounds) (by alien_bounds)
  have hadd : (aFx61Add (Int64.ofInt 99) pu).toInt = 99 + pu.toInt := by
    rw [fw_fx61Add (fw_in61_lit (by alien_bounds) (by alien_bounds)) hfx_pu
          (by rw [h99]; unfold alienInFix61 aFxHalf; omega), h99]
  have hdiv_eq : (aFx61Div (aFx61Add (Int64.ofInt 99) pu) pu).toInt = (99 + pu.toInt) / pu.toInt := by
    rw [fw_fx61Div_nonneg (by rw [hadd]; omega) (by rw [hadd]; unfold aFxHalf; omega) (by omega), hadd]
  have hq_bounds : 0 <= (99 + pu.toInt) / pu.toInt /\ (99 + pu.toInt) / pu.toInt <= 100 := by
    have h1 := Int.ediv_nonneg (by omega : (0 : Int) <= 99 + pu.toInt) (by omega : (0 : Int) <= pu.toInt)
    have h2 : (99 + pu.toInt) / pu.toInt <= 100 := by
      have : 99 + pu.toInt < 101 * pu.toInt := by omega
      exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by omega) (by omega))
    exact ⟨h1, h2⟩
  have hmul_b : alienInFix61 (((99 + pu.toInt) / pu.toInt) * pu.toInt) := by
    have h1 : 0 <= (99 + pu.toInt) / pu.toInt * pu.toInt := Int.mul_nonneg hq_bounds.1 (by omega)
    have h2 : (99 + pu.toInt) / pu.toInt * pu.toInt <= 100 * 2147483648 :=
      Int.mul_le_mul hq_bounds.2 hhi (by omega) (by omega)
    unfold alienInFix61 aFxHalf; omega
  have hmul : (aFx61Mul (aFx61Div (aFx61Add (Int64.ofInt 99) pu) pu) pu).toInt =
      ((99 + pu.toInt) / pu.toInt) * pu.toInt := by
    rw [fw_fx61Mul (aFx61Div_inFix61 _ _) hfx_pu (by rw [hdiv_eq]; exact hmul_b), hdiv_eq]
  have hstride : (AlienNative.os_fs_slot_stride pu).toInt = ((99 + pu.toInt) / pu.toInt) * pu.toInt := by
    unfold AlienNative.os_fs_slot_stride; simp only [hnp, Bool.false_eq_true, ite_false]; exact hmul
  have hed : pu.toInt * ((99 + pu.toInt) / pu.toInt) + (99 + pu.toInt) % pu.toInt = 99 + pu.toInt :=
    Int.mul_ediv_add_emod (99 + pu.toInt) pu.toInt
  have hrem_lt : (99 + pu.toInt) % pu.toInt < pu.toInt := Int.emod_lt_of_pos _ (by omega)
  have hrem_ge : 0 <= (99 + pu.toInt) % pu.toInt := Int.emod_nonneg _ (by omega)
  have hcomm : pu.toInt * ((99 + pu.toInt) / pu.toInt) = ((99 + pu.toInt) / pu.toInt) * pu.toInt :=
    Int.mul_comm _ _
  have hge100 : 100 <= ((99 + pu.toInt) / pu.toInt) * pu.toInt := by omega
  have hlt100 : ((99 + pu.toInt) / pu.toInt) * pu.toInt < 100 + pu.toInt := by omega
  have hmod0 : (((99 + pu.toInt) / pu.toInt) * pu.toInt) % pu.toInt = 0 := Int.mul_emod_left _ _
  refine ⟨hstride, hge100, hlt100, hmod0, ?_⟩
  unfold os_fs_slot_stride AlienNative.os_fs_slot_stride
  rw [aIn61_aOfI64 hfx_pu, alien_aGuard_true,
      AlienNative.os_fs_pow2_p_aval_bridge pu hfx_pu, hnp, aTruth_aOfBool]
  simp only [Bool.false_eq_true, ite_false]
  rw [fw_aOfI64_lit (n := 99) (by alien_bounds) (by alien_bounds),
      aFxAdd_aOfI64 _ _ (fw_in61_lit (by alien_bounds) (by alien_bounds)) hfx_pu,
      fw_aval_div_nonneg (by rw [hadd]; omega) (by rw [hadd]; unfold aFxHalf; omega) (by omega) hfx_pu.2,
      aFxMul_aOfI64 _ _ (aFx61Div_inFix61 _ _) hfx_pu,
      aRet61_aOfI64 (aFx61Mul_inFix61 _ _)]

/-- FSW8: The `(4096, 16) -> 36` fast path in `os_fs_slots_per_block` matches `4096 / slot_stride(16)`
    exactly, and any valid backend geometry (`eb >= 2 * slot_stride(pu)`, `pu = 2^k`, `k <= 31`) yields
    `os_fs_slots_per_block eb pu >= 2` in both `AlienNative` and `AVal`. -/
theorem FSW8_slots_per_block_fast_path_parity_and_ge2 [AValModel]
    (eb : Int64) (k : Nat) (hk : k <= 31)
    (heb_hi : eb.toInt <= 2147483648)
    (heb_ge : 2 * (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt <= eb.toInt) :
    let pu := Int64.ofInt ((2 ^ k : Nat) : Int)
    (AlienNative.os_fs_slots_per_block (Int64.ofInt 4096) (Int64.ofInt 16)).toInt =
      4096 / (AlienNative.os_fs_slot_stride (Int64.ofInt 16)).toInt /\
    (AlienNative.os_fs_slots_per_block eb pu).toInt =
      eb.toInt / (AlienNative.os_fs_slot_stride pu).toInt /\
    2 <= (AlienNative.os_fs_slots_per_block eb pu).toInt /\
    os_fs_slots_per_block (aOfI64 eb) (aOfI64 pu) =
      aOfI64 (AlienNative.os_fs_slots_per_block eb pu) := by
  dsimp only
  have hst := FSW6_slot_stride_bitmask_equals_div_for_all_valid_pow2 k hk
  dsimp only at hst
  have hst_pos : 100 <= (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt := by
    rw [hst.1]; exact hst.2.1
  have hp := fw_pow2_bounds (by omega : k <= 59)
  have hst_hi : (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt < aFxHalf := by
    rw [hst.1]; have := hst.2.2.1; unfold aFxHalf at *; omega
  have hfx_eb : alienInFix61I64 eb := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hfx_pu := fw_in61_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf; omega) hp.2
  have hdiv_val : (aFx61Div eb (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int)))).toInt =
      eb.toInt / (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt :=
    fw_fx61Div_nonneg (by omega) hfx_eb.2 (by omega)
  have hge2 : 2 <= eb.toInt / (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt :=
    Int.le_ediv_of_mul_le (by omega) heb_ge
  have hle_eb : eb.toInt / (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt <= eb.toInt :=
    Int.ediv_le_self _ (by omega)
  have h4096 := fw_i64_lit (n := 4096) (by alien_bounds) (by alien_bounds)
  have h16 := fw_i64_lit (n := 16) (by alien_bounds) (by alien_bounds)
  have hval : (AlienNative.os_fs_slots_per_block eb (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt =
      eb.toInt / (AlienNative.os_fs_slot_stride (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt := by
    unfold AlienNative.os_fs_slots_per_block
    by_cases hfp : eb.toInt = 4096 /\ (Int64.ofInt ((2 ^ k : Nat) : Int)).toInt = 16
    · have hpu16 : Int64.ofInt ((2 ^ k : Nat) : Int) = Int64.ofInt 16 :=
        Int64.toInt_inj.mp (by rw [hfp.2, h16])
      simp only [aFx61Eq, h4096, h16, hfp.1, hfp.2, decide_true, Bool.and_self, ite_true]
      rw [hpu16]; decide
    · have hcond : (aFx61Eq eb (Int64.ofInt 4096) &&
          aFx61Eq (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 16)) = false := by
        simp only [aFx61Eq, h4096, h16, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : eb.toInt = 4096
        · right; intro h2; exact hfp ⟨h1, h2⟩
        · left; exact h1
      simp only [hcond, Bool.false_eq_true, ite_false, hdiv_val]
      exact fw_i64_lit (by unfold aFxHalf; omega) (by unfold aFxHalf; omega)
  refine ⟨by decide, hval, by omega, ?_⟩
  unfold os_fs_slots_per_block AlienNative.os_fs_slots_per_block
  rw [aIn61_aOfI64 hfx_eb, aIn61_aOfI64 hfx_pu, alien_aGuard_true, alien_aGuard_true,
      fw_aOfI64_lit (n := 4096) (by alien_bounds) (by alien_bounds),
      fw_aOfI64_lit (n := 16) (by alien_bounds) (by alien_bounds),
      aFxEq_aOfI64 _ _ hfx_eb (fw_in61_lit (by alien_bounds) (by alien_bounds)),
      aFxEq_aOfI64 _ _ hfx_pu (fw_in61_lit (by alien_bounds) (by alien_bounds))]
  by_cases h1 : aFx61Eq eb (Int64.ofInt 4096) = true
  · by_cases h2 : aFx61Eq (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 16) = true
    · simp only [h1, h2, aTruth_aOfBool, ite_true, Bool.and_self]
      rw [fw_aOfI64_lit (n := 36) (by alien_bounds) (by alien_bounds),
          aRet61_aOfI64 (fw_in61_lit (by alien_bounds) (by alien_bounds))]
    · simp only [h1, h2, Bool.false_eq_true, aTruth_aOfBool, ite_true, ite_false, Bool.and_false]
      rw [hst.2.2.2.2, fw_aval_div_nonneg (by omega) hfx_eb.2 (by omega) hst_hi,
          aRet61_aOfI64 (aFx61Div_inFix61 _ _), aOfI64, aOfI64,
          fw_i64_lit (by rw [hdiv_val]; unfold aFxHalf; omega) (by rw [hdiv_val]; unfold aFxHalf; omega)]
  · simp only [h1, Bool.false_eq_true, aTruth_aOfBool, ite_false, Bool.false_and]
    rw [show aTruth AVal.nil = false from rfl]
    simp only [Bool.false_eq_true, ite_false]
    rw [hst.2.2.2.2, fw_aval_div_nonneg (by omega) hfx_eb.2 (by omega) hst_hi,
        aRet61_aOfI64 (aFx61Div_inFix61 _ _), aOfI64, aOfI64,
        fw_i64_lit (by rw [hdiv_val]; unfold aFxHalf; omega) (by rw [hdiv_val]; unfold aFxHalf; omega)]

/-! ## Section 4: Physical Alignment & Emergency Security Reserve (FSW9-FSW11) -/

/-- FSW9: For any `0 <= r <= 2^31` and power-of-two `prog_unit = 2^k` (`k <= 31`),
    `s = os_fs_planned_aligned_size r pu` satisfies `r <= s`, `s % 2^k = 0`,
    `(s = r \/ s - r >= 32)` (room for a canonical `0:PAD` frame), `s < r + 32 + 2^k`,
    and exact `AVal` parity. -/
theorem FSW9_planned_aligned_size_pow2_sound [AValModel]
    (r : Int64) (hr0 : 0 <= r.toInt) (hr1 : r.toInt <= 2147483648)
    (k : Nat) (hk : k <= 31) :
    let pu := Int64.ofInt ((2 ^ k : Nat) : Int)
    let s := (AlienNative.os_fs_planned_aligned_size r pu).toInt
    r.toInt <= s /\ s % ((2 ^ k : Nat) : Int) = 0 /\
    (s = r.toInt \/ 32 <= s - r.toInt) /\ s < r.toInt + 32 + ((2 ^ k : Nat) : Int) /\
    os_fs_planned_aligned_size (aOfI64 r) (aOfI64 pu) =
      aOfI64 (AlienNative.os_fs_planned_aligned_size r pu) := by
  dsimp only
  have hpk_le : (2 ^ k : Nat) <= 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  have hpk_pos : 0 < (2 ^ k : Nat) := Nat.pow_pos (by decide)
  have hp := fw_pow2_bounds (by omega : k <= 59)
  have hfx_r : alienInFix61I64 r := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hfx_pu := fw_in61_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf; omega) hp.2
  have hlit_pu := fw_i64_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf; omega) hp.2
  have hpow := FSW5_pow2_p_accepts_all_valid_2pow k (by omega)
  have h0 := fw_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have h1 := fw_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)
  have h32 := fw_i64_lit (n := 32) (by alien_bounds) (by alien_bounds)
  have hm_val : (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)).toInt =
      ((2 ^ k : Nat) : Int) - 1 := by
    rw [fw_fx61Sub hfx_pu (fw_in61_lit (by alien_bounds) (by alien_bounds))
          (by rw [hlit_pu, h1]; unfold alienInFix61 aFxHalf; omega), hlit_pu, h1]
  have hrem_val : (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))).toInt =
      ((r.toInt.toNat % 2 ^ k : Nat) : Int) := by
    rw [fw_fx61And_nonneg hr0 hfx_r.2 (by rw [hm_val]; omega)
          (by rw [hm_val]; unfold aFxHalf; omega)]
    have hmn : (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)).toInt.toNat =
        2 ^ k - 1 := by rw [hm_val]; omega
    rw [hmn, Nat.and_two_pow_sub_one_eq_mod]
  have hrem_lt : r.toInt.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpk_pos
  have hbridge : os_fs_planned_aligned_size (aOfI64 r) (aOfI64 (Int64.ofInt ((2 ^ k : Nat) : Int))) =
      aOfI64 (AlienNative.os_fs_planned_aligned_size r (Int64.ofInt ((2 ^ k : Nat) : Int))) := by
    unfold os_fs_planned_aligned_size AlienNative.os_fs_planned_aligned_size
    rw [aIn61_aOfI64 hfx_r, aIn61_aOfI64 hfx_pu, alien_aGuard_true, alien_aGuard_true,
        AlienNative.os_fs_pow2_p_aval_bridge _ hfx_pu, hpow.1, aTruth_aOfBool]
    simp only [ite_true]
    rw [fw_aOfI64_lit (n := 1) (by alien_bounds) (by alien_bounds),
        aFxSub_aOfI64 _ _ hfx_pu (fw_in61_lit (by alien_bounds) (by alien_bounds)),
        aFxAnd_aOfI64 _ _ hfx_r (aFx61Sub_inFix61 _ _),
        fw_aOfI64_lit (n := 0) (by alien_bounds) (by alien_bounds),
        aFxEq_aOfI64 _ _ (aFx61And_inFix61 _ _) (fw_in61_lit (by alien_bounds) (by alien_bounds))]
    by_cases hrem0 : aFx61Eq (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))) (Int64.ofInt 0) = true
    · simp only [hrem0, aTruth_aOfBool, ite_true, aRet61_aOfI64 hfx_r]
    · simp only [hrem0, Bool.false_eq_true, aTruth_aOfBool, ite_false]
      rw [aFxSub_aOfI64 _ _ hfx_pu (aFx61And_inFix61 _ _),
          fw_aOfI64_lit (n := 32) (by alien_bounds) (by alien_bounds),
          aFxGe_aOfI64 _ _ (aFx61Sub_inFix61 _ _) (fw_in61_lit (by alien_bounds) (by alien_bounds))]
      by_cases hge : aFx61Ge (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
          (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))) (Int64.ofInt 32) = true
      · simp only [hge, aTruth_aOfBool, ite_true,
          aFxAdd_aOfI64 _ _ hfx_r (aFx61Sub_inFix61 _ _), aRet61_aOfI64 (aFx61Add_inFix61 _ _)]
      · simp only [hge, Bool.false_eq_true, aTruth_aOfBool, ite_false]
        rw [aFxSub_aOfI64 _ _ (fw_in61_lit (by alien_bounds) (by alien_bounds)) (aFx61Sub_inFix61 _ _),
            aFxAdd_aOfI64 _ _ (aFx61Sub_inFix61 _ _) (aFx61Sub_inFix61 _ _),
            aFxSub_aOfI64 _ _ (fw_in61_lit (by alien_bounds) (by alien_bounds)) hfx_pu,
            aFxAnd_aOfI64 _ _ (aFx61Add_inFix61 _ _) (aFx61Sub_inFix61 _ _),
            aFxAdd_aOfI64 _ _ (aFx61Sub_inFix61 _ _) (aFx61And_inFix61 _ _),
            aFxAdd_aOfI64 _ _ hfx_r (aFx61Add_inFix61 _ _),
            aRet61_aOfI64 (aFx61Add_inFix61 _ _)]
  have hs_props :
      r.toInt <= (AlienNative.os_fs_planned_aligned_size r (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt /\
      (AlienNative.os_fs_planned_aligned_size r (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt % ((2 ^ k : Nat) : Int) = 0 /\
      ((AlienNative.os_fs_planned_aligned_size r (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt = r.toInt \/
       32 <= (AlienNative.os_fs_planned_aligned_size r (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt - r.toInt) /\
      (AlienNative.os_fs_planned_aligned_size r (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt <
        r.toInt + 32 + ((2 ^ k : Nat) : Int) := by
    unfold AlienNative.os_fs_planned_aligned_size
    simp only [hpow.1, ite_true]
    by_cases hrm0 : r.toInt.toNat % 2 ^ k = 0
    · have heq : aFx61Eq (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))) (Int64.ofInt 0) = true := by
        simp only [aFx61Eq, hrem_val, h0, hrm0, decide_eq_true_eq]; rfl
      simp only [heq, ite_true]
      have hmod0 : r.toInt % ((2 ^ k : Nat) : Int) = 0 := by
        have : r.toInt = (r.toInt.toNat : Int) := by omega
        rw [this, ← Int.natCast_emod, hrm0]; rfl
      exact ⟨Int.le_refl _, hmod0, Or.inl trivial, by omega⟩
    · have hneq : aFx61Eq (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))) (Int64.ofInt 0) = false := by
        simp only [aFx61Eq, hrem_val, h0, decide_eq_false_iff_not]; omega
      simp only [hneq, Bool.false_eq_true, ite_false]
      have hgap : (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
          (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))).toInt =
          ((2 ^ k - r.toInt.toNat % 2 ^ k : Nat) : Int) := by
        rw [fw_fx61Sub hfx_pu (aFx61And_inFix61 _ _)
              (by rw [hlit_pu, hrem_val]; unfold alienInFix61 aFxHalf; omega), hlit_pu, hrem_val]
        omega
      have hr_plus_gap_mod : (r.toInt + ((2 ^ k - r.toInt.toNat % 2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) = 0 := by
        have hnat : r.toInt.toNat + (2 ^ k - r.toInt.toNat % 2 ^ k) =
            (r.toInt.toNat / 2 ^ k + 1) * 2 ^ k := by
          have := Nat.div_add_mod r.toInt.toNat (2 ^ k)
          rw [Nat.mul_comm] at this; rw [Nat.add_mul, Nat.one_mul]; omega
        have heq_int : r.toInt + ((2 ^ k - r.toInt.toNat % 2 ^ k : Nat) : Int) =
            (((r.toInt.toNat / 2 ^ k + 1) * 2 ^ k : Nat) : Int) := by omega
        rw [heq_int, ← Int.natCast_emod, Nat.mul_mod_left]; rfl
      by_cases hge32 : 32 <= 2 ^ k - r.toInt.toNat % 2 ^ k
      · have hg : aFx61Ge (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
            (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))) (Int64.ofInt 32) = true := by
          simp only [aFx61Ge, hgap, h32, decide_eq_true_eq]; omega
        simp only [hg, ite_true]
        rw [fw_fx61Add hfx_r (aFx61Sub_inFix61 _ _)
              (by rw [hgap]; unfold alienInFix61 aFxHalf; omega), hgap]
        exact ⟨by omega, hr_plus_gap_mod, Or.inr (by omega), by omega⟩
      · have hg : aFx61Ge (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
            (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))) (Int64.ofInt 32) = false := by
          simp only [aFx61Ge, hgap, h32, decide_eq_false_iff_not]; omega
        simp only [hg, Bool.false_eq_true, ite_false]
        let g : Nat := 2 ^ k - r.toInt.toNat % 2 ^ k
        have hsub32 : (aFx61Sub (Int64.ofInt 32) (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
            (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))))).toInt =
            (32 - (g : Int)) := by
          rw [fw_fx61Sub (fw_in61_lit (by alien_bounds) (by alien_bounds)) (aFx61Sub_inFix61 _ _)
                (by rw [h32, hgap]; unfold alienInFix61 aFxHalf; omega), h32, hgap]
        have hnum : (aFx61Add (aFx61Sub (Int64.ofInt 32) (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
            (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))))
            (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))).toInt =
            (32 - (g : Int) + ((2 ^ k : Nat) : Int) - 1) := by
          rw [fw_fx61Add (aFx61Sub_inFix61 _ _) (aFx61Sub_inFix61 _ _)
                (by rw [hsub32, hm_val]; unfold alienInFix61 aFxHalf; omega), hsub32, hm_val]; omega
        have hnum_nat : (aFx61Add (aFx61Sub (Int64.ofInt 32) (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
            (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))))
            (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))).toInt.toNat =
            (32 - g) + (2 ^ k - 1) := by rw [hnum]; omega
        have hextra : (aFx61And (aFx61Add (aFx61Sub (Int64.ofInt 32)
            (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
              (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))))
            (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))
            (aFx61Sub (Int64.ofInt 0) (Int64.ofInt ((2 ^ k : Nat) : Int)))).toInt =
            (((((32 - g) + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k : Nat) : Int) := by
          rw [fw_fx61And_neg_pow2 (by omega) (by rw [hnum]; omega)
                (by rw [hnum]; unfold aFxHalf; omega), hnum_nat]
        let extra : Nat := (((32 - g) + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k
        have hextra_ge : 32 - g <= extra := by
          have hq := Nat.div_add_mod ((32 - g) + (2 ^ k - 1)) (2 ^ k)
          rw [Nat.mul_comm] at hq
          have hrm := Nat.mod_lt ((32 - g) + (2 ^ k - 1)) hpk_pos
          omega
        have hextra_le : extra <= (32 - g) + (2 ^ k - 1) := Nat.div_mul_le_self _ _
        have hpad : (aFx61Add (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
            (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))))
            (aFx61And (aFx61Add (aFx61Sub (Int64.ofInt 32)
              (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
                (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))))
              (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))
              (aFx61Sub (Int64.ofInt 0) (Int64.ofInt ((2 ^ k : Nat) : Int))))).toInt =
            (g : Int) + (extra : Int) := by
          rw [fw_fx61Add (aFx61Sub_inFix61 _ _) (aFx61And_inFix61 _ _)
                (by rw [hgap, hextra]; unfold alienInFix61 aFxHalf; omega), hgap, hextra]
        have htot : (aFx61Add r (aFx61Add (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
            (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1))))
            (aFx61And (aFx61Add (aFx61Sub (Int64.ofInt 32)
              (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int))
                (aFx61And r (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))))
              (aFx61Sub (Int64.ofInt ((2 ^ k : Nat) : Int)) (Int64.ofInt 1)))
              (aFx61Sub (Int64.ofInt 0) (Int64.ofInt ((2 ^ k : Nat) : Int)))))).toInt =
            r.toInt + ((g : Int) + (extra : Int)) := by
          rw [fw_fx61Add hfx_r (aFx61Add_inFix61 _ _)
                (by rw [hpad]; unfold alienInFix61 aFxHalf; omega), hpad]
        rw [htot]
        have hmod_tot : (r.toInt + ((g : Int) + (extra : Int))) % ((2 ^ k : Nat) : Int) = 0 := by
          have hassoc : r.toInt + ((g : Int) + (extra : Int)) = (r.toInt + (g : Int)) + (extra : Int) := by omega
          rw [hassoc, Int.add_emod, hr_plus_gap_mod, Int.zero_add]
          have hex_mod : (extra : Int) % ((2 ^ k : Nat) : Int) = 0 := by
            show ((((((32 - g) + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k) : Nat) : Int) % ((2 ^ k : Nat) : Int) = 0
            rw [← Int.natCast_emod, Nat.mul_mod_left]; rfl
          rw [Int.emod_emod, hex_mod]
        exact ⟨by omega, hmod_tot, Or.inr (by omega), by omega⟩
  exact ⟨hs_props.1, hs_props.2.1, hs_props.2.2.1, hs_props.2.2.2, hbridge⟩

/-- FSW10: For any non-power-of-two `1 <= pu <= 2^31` and `0 <= r <= 2^31`,
    `s = os_fs_planned_aligned_size r pu` satisfies `r <= s`, `s % pu = 0`,
    `(s = r \/ s - r >= 32)`, `s < r + 32 + pu`, and exact `AVal` parity. -/
theorem FSW10_planned_aligned_size_general_sound [AValModel]
    (r pu : Int64) (hr0 : 0 <= r.toInt) (hr1 : r.toInt <= 2147483648)
    (hpu0 : 1 <= pu.toInt) (hpu1 : pu.toInt <= 2147483648)
    (hnp : AlienNative.os_fs_pow2_p pu = false) :
    let s := (AlienNative.os_fs_planned_aligned_size r pu).toInt
    r.toInt <= s /\ s % pu.toInt = 0 /\
    (s = r.toInt \/ 32 <= s - r.toInt) /\ s < r.toInt + 32 + pu.toInt /\
    os_fs_planned_aligned_size (aOfI64 r) (aOfI64 pu) =
      aOfI64 (AlienNative.os_fs_planned_aligned_size r pu) := by
  dsimp only
  have hfx_r : alienInFix61I64 r := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hfx_pu : alienInFix61I64 pu := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have h0 := fw_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have h1 := fw_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)
  have h32 := fw_i64_lit (n := 32) (by alien_bounds) (by alien_bounds)
  have hrmod : (aFx61Mod r pu).toInt = r.toInt % pu.toInt :=
    fw_fx61Mod_nonneg (by omega) hfx_pu.2
  have hrmod_b : 0 <= r.toInt % pu.toInt /\ r.toInt % pu.toInt < pu.toInt :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hsub_gap : (aFx61Sub pu (aFx61Mod r pu)).toInt = pu.toInt - r.toInt % pu.toInt := by
    rw [fw_fx61Sub hfx_pu (aFx61Mod_inFix61 _ _)
          (by rw [hrmod]; unfold alienInFix61 aFxHalf; omega), hrmod]
  have hgap : (aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu).toInt =
      (pu.toInt - r.toInt % pu.toInt) % pu.toInt := by
    rw [fw_fx61Mod_nonneg (by omega) hfx_pu.2, hsub_gap]
  have hgap_b : 0 <= (pu.toInt - r.toInt % pu.toInt) % pu.toInt /\
      (pu.toInt - r.toInt % pu.toInt) % pu.toInt < pu.toInt :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hbridge : os_fs_planned_aligned_size (aOfI64 r) (aOfI64 pu) =
      aOfI64 (AlienNative.os_fs_planned_aligned_size r pu) := by
    unfold os_fs_planned_aligned_size AlienNative.os_fs_planned_aligned_size
    rw [aIn61_aOfI64 hfx_r, aIn61_aOfI64 hfx_pu, alien_aGuard_true, alien_aGuard_true,
        AlienNative.os_fs_pow2_p_aval_bridge pu hfx_pu, hnp, aTruth_aOfBool]
    simp only [Bool.false_eq_true, ite_false]
    rw [fw_aval_mod_nonneg hr0 hfx_r.2 (by omega) hfx_pu.2,
        aFxSub_aOfI64 _ _ hfx_pu (aFx61Mod_inFix61 _ _),
        fw_aval_mod_nonneg (by rw [hsub_gap]; omega) (by rw [hsub_gap]; unfold aFxHalf; omega)
          (by omega) hfx_pu.2,
        fw_aOfI64_lit (n := 0) (by alien_bounds) (by alien_bounds),
        aFxEq_aOfI64 _ _ (aFx61Mod_inFix61 _ _) (fw_in61_lit (by alien_bounds) (by alien_bounds))]
    by_cases hg0 : aFx61Eq (aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu) (Int64.ofInt 0) = true
    · simp only [hg0, aTruth_aOfBool, ite_true, aRet61_aOfI64 hfx_r]
    · simp only [hg0, Bool.false_eq_true, aTruth_aOfBool, ite_false]
      let rg := aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu
      have hrg_val : rg.toInt = (pu.toInt - r.toInt % pu.toInt) % pu.toInt := hgap
      have hnum_ge0 : 0 <= (aFx61Add (aFx61Sub (Int64.ofInt 32) rg) (aFx61Sub pu (Int64.ofInt 1))).toInt := by
        have h1s : (aFx61Sub (Int64.ofInt 32) rg).toInt = 32 - rg.toInt := by
          rw [fw_fx61Sub (fw_in61_lit (by alien_bounds) (by alien_bounds)) (aFx61Mod_inFix61 _ _)
                (by rw [h32, hrg_val]; unfold alienInFix61 aFxHalf; omega), h32]
        have h2s : (aFx61Sub pu (Int64.ofInt 1)).toInt = pu.toInt - 1 := by
          rw [fw_fx61Sub hfx_pu (fw_in61_lit (by alien_bounds) (by alien_bounds))
                (by rw [h1]; unfold alienInFix61 aFxHalf; omega), h1]
        rw [fw_fx61Add (aFx61Sub_inFix61 _ _) (aFx61Sub_inFix61 _ _)
              (by rw [h1s, h2s, hrg_val]; unfold alienInFix61 aFxHalf; omega), h1s, h2s]
        omega
      have hnum_lt : (aFx61Add (aFx61Sub (Int64.ofInt 32) rg) (aFx61Sub pu (Int64.ofInt 1))).toInt < aFxHalf :=
        (aFx61Add_inFix61 _ _).2
      rw [fw_aOfI64_lit (n := 32) (by alien_bounds) (by alien_bounds),
          fw_aOfI64_lit (n := 1) (by alien_bounds) (by alien_bounds),
          aFxSub_aOfI64 _ _ (fw_in61_lit (by alien_bounds) (by alien_bounds)) (aFx61Mod_inFix61 _ _),
          aFxSub_aOfI64 _ _ hfx_pu (fw_in61_lit (by alien_bounds) (by alien_bounds)),
          aFxAdd_aOfI64 _ _ (aFx61Sub_inFix61 _ _) (aFx61Sub_inFix61 _ _),
          fw_aval_div_nonneg hnum_ge0 hnum_lt (by omega) hfx_pu.2,
          aFxLt_aOfI64 _ _ (aFx61Div_inFix61 _ _) (fw_in61_lit (by alien_bounds) (by alien_bounds))]
      let kq := aFx61Div (aFx61Add (aFx61Sub (Int64.ofInt 32) rg) (aFx61Sub pu (Int64.ofInt 1))) pu
      have hkq_nonneg : 0 <= kq.toInt := by
        rw [fw_fx61Div_nonneg hnum_ge0 hnum_lt (by omega)]
        exact Int.ediv_nonneg hnum_ge0 (by omega)
      have hklt : aFx61Lt (aFx61Div (aFx61Add (aFx61Sub (Int64.ofInt 32)
          (aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu)) (aFx61Sub pu (Int64.ofInt 1))) pu) (Int64.ofInt 0) = false := by
        simp only [aFx61Lt, h0, decide_eq_false_iff_not]; exact Int.not_lt.mpr hkq_nonneg
      have hkq_ofInt : Int64.ofInt (aFx61Div (aFx61Add (aFx61Sub (Int64.ofInt 32)
          (aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu)) (aFx61Sub pu (Int64.ofInt 1))) pu).toInt =
          aFx61Div (aFx61Add (aFx61Sub (Int64.ofInt 32)
            (aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu)) (aFx61Sub pu (Int64.ofInt 1))) pu :=
        Int64.toInt_inj.mp (fw_i64_lit (aFx61Div_inFix61 _ _).1 (aFx61Div_inFix61 _ _).2)
      simp only [aTruth_aOfBool]
      rw [show rg = aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu from rfl]
      simp only [hklt, Bool.false_eq_true, ite_false, hkq_ofInt]
      rw [aFxMul_aOfI64 _ _ (aFx61Div_inFix61 _ _) hfx_pu,
          aFxAdd_aOfI64 _ _ (aFx61Mod_inFix61 _ _) (aFx61Mul_inFix61 _ _),
          aFxAdd_aOfI64 _ _ hfx_r (aFx61Add_inFix61 _ _),
          aRet61_aOfI64 (aFx61Add_inFix61 _ _)]
  have hs_props :
      r.toInt <= (AlienNative.os_fs_planned_aligned_size r pu).toInt /\
      (AlienNative.os_fs_planned_aligned_size r pu).toInt % pu.toInt = 0 /\
      ((AlienNative.os_fs_planned_aligned_size r pu).toInt = r.toInt \/
       32 <= (AlienNative.os_fs_planned_aligned_size r pu).toInt - r.toInt) /\
      (AlienNative.os_fs_planned_aligned_size r pu).toInt < r.toInt + 32 + pu.toInt := by
    unfold AlienNative.os_fs_planned_aligned_size
    simp only [hnp, Bool.false_eq_true, ite_false]
    by_cases hrm0 : r.toInt % pu.toInt = 0
    · have hg0_val : (pu.toInt - r.toInt % pu.toInt) % pu.toInt = 0 := by
        rw [hrm0, Int.sub_zero, Int.emod_self]
      have heq : aFx61Eq (aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu) (Int64.ofInt 0) = true := by
        simp only [aFx61Eq, hgap, hg0_val, h0, decide_true]
      simp only [heq, ite_true]
      exact ⟨Int.le_refl _, hrm0, Or.inl trivial, by omega⟩
    · have hg_val : (pu.toInt - r.toInt % pu.toInt) % pu.toInt = pu.toInt - r.toInt % pu.toInt :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hneq : aFx61Eq (aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu) (Int64.ofInt 0) = false := by
        simp only [aFx61Eq, hgap, hg_val, h0, decide_eq_false_iff_not]; omega
      simp only [hneq, Bool.false_eq_true, ite_false]
      let rg := aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu
      have hrg : rg.toInt = pu.toInt - r.toInt % pu.toInt := by rw [hgap, hg_val]
      have h1s : (aFx61Sub (Int64.ofInt 32) rg).toInt = 32 - rg.toInt := by
        rw [fw_fx61Sub (fw_in61_lit (by alien_bounds) (by alien_bounds)) (aFx61Mod_inFix61 _ _)
              (by rw [h32, hrg]; unfold alienInFix61 aFxHalf; omega), h32]
      have h2s : (aFx61Sub pu (Int64.ofInt 1)).toInt = pu.toInt - 1 := by
        rw [fw_fx61Sub hfx_pu (fw_in61_lit (by alien_bounds) (by alien_bounds))
              (by rw [h1]; unfold alienInFix61 aFxHalf; omega), h1]
      have hnum : (aFx61Add (aFx61Sub (Int64.ofInt 32) rg) (aFx61Sub pu (Int64.ofInt 1))).toInt =
          (32 - rg.toInt) + (pu.toInt - 1) := by
        rw [fw_fx61Add (aFx61Sub_inFix61 _ _) (aFx61Sub_inFix61 _ _)
              (by rw [h1s, h2s, hrg]; unfold alienInFix61 aFxHalf; omega), h1s, h2s]
      have hnum_ge0 : 0 <= (32 - rg.toInt) + (pu.toInt - 1) := by omega
      let kq := aFx61Div (aFx61Add (aFx61Sub (Int64.ofInt 32) rg) (aFx61Sub pu (Int64.ofInt 1))) pu
      have hkq : kq.toInt = ((32 - rg.toInt) + (pu.toInt - 1)) / pu.toInt := by
        rw [fw_fx61Div_nonneg (by rw [hnum]; omega) (by rw [hnum]; unfold aFxHalf; omega) (by omega), hnum]
      have hkq_b : 0 <= kq.toInt /\ kq.toInt <= 32 := by
        rw [hkq]
        refine ⟨Int.ediv_nonneg hnum_ge0 (by omega), ?_⟩
        have hlt33 : (32 - rg.toInt) + (pu.toInt - 1) < 33 * pu.toInt := by omega
        exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by omega) (by omega))
      have hklt : aFx61Lt (aFx61Div (aFx61Add (aFx61Sub (Int64.ofInt 32)
          (aFx61Mod (aFx61Sub pu (aFx61Mod r pu)) pu)) (aFx61Sub pu (Int64.ofInt 1))) pu) (Int64.ofInt 0) = false := by
        simp only [aFx61Lt, h0, decide_eq_false_iff_not]; exact Int.not_lt.mpr hkq_b.1
      simp only [hklt, Bool.false_eq_true, ite_false]
      have hkq_ofInt : (Int64.ofInt kq.toInt).toInt = kq.toInt :=
        fw_i64_lit (by unfold aFxHalf; omega) (by unfold aFxHalf; omega)
      have hkp_le : kq.toInt * pu.toInt <= 32 * 2147483648 :=
        Int.mul_le_mul hkq_b.2 hpu1 (by omega) (by omega)
      have hkp_ge : 0 <= kq.toInt * pu.toInt := Int.mul_nonneg hkq_b.1 (by omega)
      have hmul : (aFx61Mul (Int64.ofInt kq.toInt) pu).toInt = kq.toInt * pu.toInt := by
        rw [fw_fx61Mul (fw_in61_lit (by unfold aFxHalf; omega) (by unfold aFxHalf; omega)) hfx_pu
              (by rw [hkq_ofInt]; unfold alienInFix61 aFxHalf; omega), hkq_ofInt]
      have hadd1 : (aFx61Add rg (aFx61Mul (Int64.ofInt kq.toInt) pu)).toInt =
          rg.toInt + kq.toInt * pu.toInt := by
        rw [fw_fx61Add (aFx61Mod_inFix61 _ _) (aFx61Mul_inFix61 _ _)
              (by rw [hrg, hmul]; unfold alienInFix61 aFxHalf; omega), hmul]
      have hadd2 : (aFx61Add r (aFx61Add rg (aFx61Mul (Int64.ofInt kq.toInt) pu))).toInt =
          r.toInt + (rg.toInt + kq.toInt * pu.toInt) := by
        rw [fw_fx61Add hfx_r (aFx61Add_inFix61 _ _)
              (by rw [hadd1, hrg]; unfold alienInFix61 aFxHalf; omega), hadd1]
      rw [hadd2]
      have hed : pu.toInt * (((32 - rg.toInt) + (pu.toInt - 1)) / pu.toInt) +
          ((32 - rg.toInt) + (pu.toInt - 1)) % pu.toInt = (32 - rg.toInt) + (pu.toInt - 1) :=
        Int.mul_ediv_add_emod ((32 - rg.toInt) + (pu.toInt - 1)) pu.toInt
      have hmod_lt : ((32 - rg.toInt) + (pu.toInt - 1)) % pu.toInt < pu.toInt :=
        Int.emod_lt_of_pos _ (by omega)
      have hmod_ge : 0 <= ((32 - rg.toInt) + (pu.toInt - 1)) % pu.toInt :=
        Int.emod_nonneg _ (by omega)
      have hcomm : pu.toInt * kq.toInt = kq.toInt * pu.toInt := Int.mul_comm _ _
      have hge32 : 32 <= rg.toInt + kq.toInt * pu.toInt := by rw [hkq] at hcomm ⊢; omega
      have hlt_pad : rg.toInt + kq.toInt * pu.toInt < 32 + pu.toInt := by
        by_cases hrg32 : 32 <= rg.toInt
        · have hkq0 : kq.toInt = 0 := by
            rw [hkq]; exact Int.ediv_eq_zero_of_lt hnum_ge0 (by omega)
          rw [hkq0, Int.zero_mul, Int.add_zero]; omega
        · rw [hkq] at hcomm ⊢; omega
      have hmod0 : (r.toInt + (rg.toInt + kq.toInt * pu.toInt)) % pu.toInt = 0 := by
        have h1m : r.toInt + (rg.toInt + kq.toInt * pu.toInt) =
            (r.toInt / pu.toInt + 1 + kq.toInt) * pu.toInt := by
          have hed_r := Int.mul_ediv_add_emod r.toInt pu.toInt
          rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_comm (r.toInt / pu.toInt) pu.toInt]
          omega
        rw [h1m, Int.mul_emod_left]
      exact ⟨by omega, hmod0, Or.inr (by omega), by omega⟩
  exact ⟨hs_props.1, hs_props.2.1, hs_props.2.2.1, hs_props.2.2.2, hbridge⟩

/-- FSW11: For any valid `4096 <= eb <= 2^31` and power-of-two `pu = 2^k` (`k <= 31`),
    `os_fs_emergency_sec_reserve eb pu` equals `max (2 * eb) (8 * aligned(229, pu) + eb)` in both
    `AlienNative` and `AVal`, guaranteeing `>= 2 * eb` and `>= 8 * aligned(229, pu) + eb`. -/
theorem FSW11_emergency_sec_reserve_lower_bounds [AValModel]
    (eb : Int64) (heb0 : 4096 <= eb.toInt) (heb1 : eb.toInt <= 2147483648)
    (k : Nat) (hk : k <= 31) :
    let pu := Int64.ofInt ((2 ^ k : Nat) : Int)
    let al := (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) pu).toInt
    let res := (AlienNative.os_fs_emergency_sec_reserve eb pu).toInt
    res = (if 2 * eb.toInt > 8 * al + eb.toInt then 2 * eb.toInt else 8 * al + eb.toInt) /\
    2 * eb.toInt <= res /\ 8 * al + eb.toInt <= res /\
    os_fs_emergency_sec_reserve (aOfI64 eb) (aOfI64 pu) =
      aOfI64 (AlienNative.os_fs_emergency_sec_reserve eb pu) := by
  dsimp only
  have hp := fw_pow2_bounds (by omega : k <= 59)
  have hfx_eb : alienInFix61I64 eb := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hfx_pu := fw_in61_lit (n := ((2 ^ k : Nat) : Int)) (by unfold aFxHalf; omega) hp.2
  have h229 := fw_i64_lit (n := 229) (by alien_bounds) (by alien_bounds)
  have hpk_le : (2 ^ k : Nat) <= 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  have hal := FSW9_planned_aligned_size_pow2_sound (Int64.ofInt 229)
    (by rw [h229]; omega) (by rw [h229]; omega) k hk
  dsimp only at hal
  have hal_lo : 229 <= (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt := by rw [h229] at hal; exact hal.1
  have hal_hi : (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt < 261 + ((2 ^ k : Nat) : Int) := by
    rw [h229] at hal; omega
  have ha_val : (aFx61ShlLit eb 1).toInt = 2 * eb.toInt := by
    have h := fw_fx61ShlLit (a := eb) (k := 1) (by omega) hfx_eb.2 (by omega)
      (by unfold alienInFix61 aFxHalf; omega)
    rw [show ((1 : Nat) : Int) = 1 from rfl, show ((2 ^ 1 : Nat) : Int) = 2 from rfl] at h
    omega
  have h8al_val : (aFx61ShlLit (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))) 3).toInt =
      8 * (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt := by
    have h := fw_fx61ShlLit
      (a := AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) (Int64.ofInt ((2 ^ k : Nat) : Int)))
      (k := 3) (by omega) (by unfold aFxHalf; omega) (by omega) (by unfold alienInFix61 aFxHalf; omega)
    rw [show ((3 : Nat) : Int) = 3 from rfl, show ((2 ^ 3 : Nat) : Int) = 8 from rfl] at h
    omega
  have hb_val : (aFx61Add (aFx61ShlLit (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))) 3) eb).toInt =
      8 * (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt + eb.toInt := by
    rw [fw_fx61Add (aFx61ShlLit_inFix61 _ _) hfx_eb
          (by rw [h8al_val]; unfold alienInFix61 aFxHalf; omega), h8al_val]
  have hres_eq : (AlienNative.os_fs_emergency_sec_reserve eb (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt =
      (if 2 * eb.toInt > 8 * (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
            (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt + eb.toInt
       then 2 * eb.toInt
       else 8 * (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
            (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt + eb.toInt) := by
    unfold AlienNative.os_fs_emergency_sec_reserve; dsimp only
    by_cases hgt : 2 * eb.toInt > 8 * (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
          (Int64.ofInt ((2 ^ k : Nat) : Int))).toInt + eb.toInt
    · have hc : aFx61Gt (aFx61ShlLit eb 1)
          (aFx61Add (aFx61ShlLit (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
            (Int64.ofInt ((2 ^ k : Nat) : Int))) 3) eb) = true := by
        simp only [aFx61Gt, ha_val, hb_val, hgt, decide_true]
      simp only [hc, ite_true, ha_val, hgt]
    · have hc : aFx61Gt (aFx61ShlLit eb 1)
          (aFx61Add (aFx61ShlLit (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
            (Int64.ofInt ((2 ^ k : Nat) : Int))) 3) eb) = false := by
        simp only [aFx61Gt, ha_val, hb_val, hgt, decide_false]
      simp only [hc, Bool.false_eq_true, ite_false, hb_val, hgt]
  refine ⟨hres_eq, by rw [hres_eq]; split <;> omega, by rw [hres_eq]; split <;> omega, ?_⟩
  unfold os_fs_emergency_sec_reserve AlienNative.os_fs_emergency_sec_reserve
  rw [aIn61_aOfI64 hfx_eb, aIn61_aOfI64 hfx_pu, alien_aGuard_true, alien_aGuard_true]
  dsimp only
  have hal_fx : alienInFix61I64 (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))) := by
    unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hsh1 : aFx61Shl eb (Int64.ofInt 1) = aFx61ShlLit eb 1 := by
    simp only [aFx61Shl, aFx61ShlLit, fw_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]
  have hsh3 : aFx61Shl (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))) (Int64.ofInt 3) =
      aFx61ShlLit (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
      (Int64.ofInt ((2 ^ k : Nat) : Int))) 3 := by
    simp only [aFx61Shl, aFx61ShlLit, fw_i64_lit (n := 3) (by alien_bounds) (by alien_bounds)]
  rw [fw_aOfI64_lit (n := 229) (by alien_bounds) (by alien_bounds), hal.2.2.2.2,
      fw_aOfI64_lit (n := 1) (by alien_bounds) (by alien_bounds),
      fw_aOfI64_lit (n := 3) (by alien_bounds) (by alien_bounds),
      aFxShl_aOfI64 _ _ hfx_eb (fw_in61_lit (by alien_bounds) (by alien_bounds)),
      aFxShl_aOfI64 _ _ hal_fx (fw_in61_lit (by alien_bounds) (by alien_bounds)),
      hsh1, hsh3,
      aFxAdd_aOfI64 _ _ (aFx61ShlLit_inFix61 _ _) hfx_eb,
      aFxGt_aOfI64 _ _ (aFx61ShlLit_inFix61 _ _) (aFx61Add_inFix61 _ _)]
  by_cases hgt : aFx61Gt (aFx61ShlLit eb 1)
      (aFx61Add (aFx61ShlLit (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229)
        (Int64.ofInt ((2 ^ k : Nat) : Int))) 3) eb) = true
  · simp only [hgt, aTruth_aOfBool, ite_true, aRet61_aOfI64 (aFx61ShlLit_inFix61 _ _)]
  · simp only [hgt, Bool.false_eq_true, aTruth_aOfBool, ite_false, aRet61_aOfI64 (aFx61Add_inFix61 _ _)]

/-! ## Section 5: Canonical 0:PAD Frame Splitter & Wrap Planner (FSW12-FSW14) -/

/-- FSW12: `split_pad_loop` conserves exact byte count (`sum(xs) = rem + sum(acc)`) and emits
    every `0:PAD` frame strictly within `[32, m]` whenever `rem >= 32`, `m >= 64`, and fuel suffices. -/
theorem FSW12_split_pad_loop_conserves_bytes_and_frame_bounds [AValModel]
    (fuel : Nat) (rem m : Int) (acc : List Int)
    (hrem0 : 32 <= rem) (hrem1 : rem <= 1099511627776)
    (hm0 : 64 <= m) (hm1 : m <= 1099511627776)
    (hacc : ∀ x ∈ acc, 32 <= x /\ x <= m)
    (hfuel : rem.toNat / m.toNat + 2 <= fuel) :
    ∃ xs : List Int,
      split_pad_loop fuel (AVal.int rem) (AVal.int m) (aOfIntList acc) = aOfIntList xs /\
      listIntSum xs = rem + listIntSum acc /\
      (∀ x ∈ xs, 32 <= x /\ x <= m) := by
  induction fuel generalizing rem acc with
  | zero => exact absurd hfuel (Nat.not_le_of_lt (Nat.succ_pos _))
  | succ f ih =>
    have hrem_fx : alienInFix61 rem := by unfold alienInFix61 aFxHalf; omega
    have hm_fx : alienInFix61 m := by unfold alienInFix61 aFxHalf; omega
    have h0_fx : alienInFix61 0 := by alien_bounds
    have h32_fx : alienInFix61 32 := by alien_bounds
    unfold split_pad_loop
    rw [alien_in61_of_bounds hrem_fx, alien_in61_of_bounds hm_fx,
        alien_aGuard_true, alien_aGuard_true, aIsList_aOfIntList, alien_aGuardTy_true]
    rw [(fw_aFx_arith_int hrem_fx h0_fx).1,
        show decide (rem <= 0) = false from by simp; omega, aTruth_aBool]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hle : rem <= m
    · rw [(fw_aFx_arith_int hrem_fx hm_fx).1,
          show decide (rem <= m) = true from by simp [hle], aTruth_aBool]
      simp only [ite_true]
      rw [show aCons (AVal.int rem) (aOfIntList acc) = aOfIntList (rem :: acc) from rfl,
          aReverse_aOfIntList, aIsList_aOfIntList, alien_aGuardTy_true]
      refine ⟨(rem :: acc).reverse, rfl, ?_, ?_⟩
      · rw [listIntSum_reverse]; simp [listIntSum]
      · intro x hx
        rw [List.mem_reverse, List.mem_cons] at hx
        rcases hx with rfl | hm'
        · exact ⟨hrem0, hle⟩
        · exact hacc x hm'
    · rw [(fw_aFx_arith_int hrem_fx hm_fx).1,
          show decide (rem <= m) = false from by simp [hle], aTruth_aBool]
      simp only [Bool.false_eq_true, ite_false]
      rw [fw_aFxMod_int (by omega) hrem_fx.2 (by omega) hm_fx.2]
      let r : Int := rem % m
      have hr_b : 0 <= r /\ r < m := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      have hr_fx : alienInFix61 r := by unfold alienInFix61 aFxHalf; omega
      by_cases hsplit : 0 < r /\ r < 32 /\ rem <= 2 * m
      · rw [(fw_aFx_arith_int hr_fx h0_fx).2.2.1,
            show decide (r > 0) = true from by simp; omega, aTruth_aBool]
        simp only [ite_true]
        rw [(fw_aFx_arith_int hr_fx h32_fx).2.1,
            show decide (r < 32) = true from by simp; omega, aTruth_aBool]
        simp only [ite_true]
        rw [fw_aFxShl1_int (by omega) hm_fx.2 (by unfold alienInFix61 aFxHalf; omega),
            (fw_aFx_arith_int hrem_fx (by unfold alienInFix61 aFxHalf; omega)).1,
            show decide (rem <= 2 * m) = true from by simp; omega, aTruth_aBool]
        simp only [ite_true]
        rw [fw_aFxSub_int hrem_fx h32_fx (by unfold alienInFix61 aFxHalf; omega),
            show aCons (AVal.int (rem - 32)) (aOfIntList acc) = aOfIntList ((rem - 32) :: acc) from rfl,
            show aCons (AVal.int 32) (aOfIntList ((rem - 32) :: acc)) = aOfIntList (32 :: (rem - 32) :: acc) from rfl,
            aReverse_aOfIntList, aIsList_aOfIntList, alien_aGuardTy_true]
        have hrem_le_m32 : rem - 32 <= m := by
          have hed := Int.mul_ediv_add_emod rem m
          have hq1 : rem / m = 1 := by
            have h1 : 1 <= rem / m := Int.le_ediv_of_mul_le (by omega) (by omega)
            have h2 : rem / m < 2 := Int.ediv_lt_of_lt_mul (by omega) (by
              have hne : rem ≠ 2 * m := by
                intro he; have : r = 0 := by show rem % m = 0; rw [he, Int.mul_emod_left]
                omega
              omega)
            omega
          rw [hq1, Int.mul_one] at hed
          change rem - 32 <= m; omega
        refine ⟨(32 :: (rem - 32) :: acc).reverse, rfl, ?_, ?_⟩
        · rw [listIntSum_reverse]; simp [listIntSum]; omega
        · intro x hx
          rw [List.mem_reverse, List.mem_cons] at hx
          rcases hx with rfl | hx1
          · omega
          · rw [List.mem_cons] at hx1
            rcases hx1 with rfl | hx2
            · omega
            · exact hacc x hx2
      · have hcond_false : aTruth (if aTruth (aFxGt (AVal.int r) (AVal.int 0)) then
            if aTruth (aFxLt (AVal.int r) (AVal.int 32)) then
              aFxLe (AVal.int rem) (aFxShl (AVal.int m) (AVal.int 1))
            else AVal.nil else AVal.nil) = false := by
          rw [(fw_aFx_arith_int hr_fx h0_fx).2.2.1]
          by_cases h1 : 0 < r
          · rw [show decide (r > 0) = true from by simp; omega, aTruth_aBool]
            simp only [ite_true]
            rw [(fw_aFx_arith_int hr_fx h32_fx).2.1]
            by_cases h2 : r < 32
            · rw [show decide (r < 32) = true from by simp; omega, aTruth_aBool]
              simp only [ite_true]
              rw [fw_aFxShl1_int (by omega) hm_fx.2 (by unfold alienInFix61 aFxHalf; omega),
                  (fw_aFx_arith_int hrem_fx (by unfold alienInFix61 aFxHalf; omega)).1]
              have h3 : ¬(rem <= 2 * m) := fun hc => hsplit ⟨h1, h2, hc⟩
              rw [show decide (rem <= 2 * m) = false from by simp [h3], aTruth_aBool]
            · rw [show decide (r < 32) = false from by simp [h2], aTruth_aBool]
              simp only [Bool.false_eq_true, ite_false]; rfl
          · rw [show decide (r > 0) = false from by simp; omega, aTruth_aBool]
            simp only [Bool.false_eq_true, ite_false]; rfl
        rw [hcond_false]
        simp only [Bool.false_eq_true, ite_false]
        rw [fw_aFxSub_int hrem_fx hm_fx (by unfold alienInFix61 aFxHalf; omega),
            show aCons (AVal.int m) (aOfIntList acc) = aOfIntList (m :: acc) from rfl]
        have hnext_ge32 : 32 <= rem - m := by
          by_cases hge2m : 2 * m < rem
          · omega
          · have hed := Int.mul_ediv_add_emod rem m
            have hq1 : rem / m = 1 \/ rem = 2 * m := by
              by_cases he : rem = 2 * m
              · exact Or.inr he
              · left
                have h1 : 1 <= rem / m := Int.le_ediv_of_mul_le (by omega) (by omega)
                have h2 : rem / m < 2 := Int.ediv_lt_of_lt_mul (by omega) (by omega)
                omega
            rcases hq1 with hq1 | he
            · rw [hq1, Int.mul_one] at hed
              by_cases hr0 : r = 0
              · change rem % m = 0 at hr0; omega
              · have hr32 : 32 <= r :=
                  if h : 32 <= r then h else False.elim (hsplit ⟨by omega, by omega, by omega⟩)
                change 32 <= rem % m at hr32; omega
            · omega
        have hdiv_dec : (rem - m).toNat / m.toNat + 1 = rem.toNat / m.toNat := by
          have hsub_nat : (rem - m).toNat = rem.toNat - m.toNat := by omega
          rw [hsub_nat, ← Nat.div_eq_sub_div (by omega) (by omega)]
        have ⟨xs, hxs_eq, hxs_sum, hxs_b⟩ := ih (rem - m) (m :: acc)
          hnext_ge32 (by omega)
          (fun x hx => by
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact ⟨by omega, Int.le_refl _⟩
            · exact hacc x hx')
          (by omega)
        rw [hxs_eq, aIsList_aOfIntList, alien_aGuardTy_true]
        refine ⟨xs, rfl, ?_, hxs_b⟩
        rw [hxs_sum]; simp [listIntSum]; omega

/-- FSW13: `os_fs_plan_wrap_pad_sizes` returns `nil` when `cur_off >= log_end`, and for
    `32 <= log_end - cur_off <= 2^40`, `32 <= max_pad <= 2^30`, emits valid `0:PAD` frames
    in `[32, 32 + max_pad]` summing to exactly `log_end - cur_off`. -/
theorem FSW13_plan_wrap_pad_sizes_exact_conservation [AValModel]
    (fuel : Nat) (curOff logEnd maxPad : Int)
    (hc0 : 0 <= curOff) (hle0 : 0 <= logEnd) (hle1 : logEnd <= 1099511627776)
    (hc1 : curOff <= 1099511627776)
    (hp0 : 32 <= maxPad) (hp1 : maxPad <= 1073741824) :
    (curOff >= logEnd ->
      os_fs_plan_wrap_pad_sizes fuel (AVal.int curOff) (AVal.int logEnd) (AVal.int maxPad) = AVal.nil) /\
    (32 <= logEnd - curOff -> (logEnd - curOff).toNat / (32 + maxPad).toNat + 2 <= fuel ->
      ∃ xs : List Int,
        os_fs_plan_wrap_pad_sizes fuel (AVal.int curOff) (AVal.int logEnd) (AVal.int maxPad) = aOfIntList xs /\
        listIntSum xs = logEnd - curOff /\
        (∀ x ∈ xs, 32 <= x /\ x <= 32 + maxPad)) := by
  have hc_fx : alienInFix61 curOff := by unfold alienInFix61 aFxHalf; omega
  have hl_fx : alienInFix61 logEnd := by unfold alienInFix61 aFxHalf; omega
  have hp_fx : alienInFix61 maxPad := by unfold alienInFix61 aFxHalf; omega
  constructor
  · intro hge
    unfold os_fs_plan_wrap_pad_sizes
    rw [alien_in61_of_bounds hc_fx, alien_in61_of_bounds hl_fx,
        alien_in61_of_bounds hp_fx, alien_aGuard_true, alien_aGuard_true, alien_aGuard_true,
        (fw_aFx_arith_int hc_fx hl_fx).2.2.2.1,
        show decide (curOff >= logEnd) = true from by simp; omega, aTruth_aBool]
    rfl
  · intro hgap hfuel
    unfold os_fs_plan_wrap_pad_sizes
    rw [alien_in61_of_bounds hc_fx, alien_in61_of_bounds hl_fx,
        alien_in61_of_bounds hp_fx, alien_aGuard_true, alien_aGuard_true, alien_aGuard_true,
        (fw_aFx_arith_int hc_fx hl_fx).2.2.2.1,
        show decide (curOff >= logEnd) = false from by simp; omega, aTruth_aBool]
    simp only [Bool.false_eq_true, ite_false]
    rw [fw_aFxSub_int hl_fx hc_fx (by unfold alienInFix61 aFxHalf; omega),
        fw_aFxAdd_int (by alien_bounds) hp_fx (by unfold alienInFix61 aFxHalf; omega)]
    have ⟨xs, heq, hsum, hb⟩ := FSW12_split_pad_loop_conserves_bytes_and_frame_bounds
      fuel (logEnd - curOff) (32 + maxPad) [] (by omega) (by omega) (by omega) (by omega)
      (by intro _ h; cases h) hfuel
    rw [show AVal.nil = aOfIntList [] from rfl, heq, aIsList_aOfIntList, alien_aGuardTy_true]
    exact ⟨xs, rfl, by simpa [listIntSum] using hsum, hb⟩

/-- FSW14: `os_fs_plan_pad_sizes` emits zero padding (`nil`) on an already `prog_unit`-aligned
    offset with `log_end - cur_off >= 32` (or `cur_off = log_end`), plus constructive concrete
    witnesses for standard NOR (4096/16) and RAM (65536/256) geometries confirming non-vacuity. -/
theorem FSW14_plan_pad_sizes_aligned_zero_and_concrete_witnesses [AValModel]
    (fuel : Nat) (curOff logEnd pu maxPad : Int)
    (hc0 : 0 <= curOff) (hc1 : curOff <= 1099511627776)
    (hl0 : curOff <= logEnd) (hl1 : logEnd <= 1099511627776)
    (hpu0 : 1 <= pu) (hpu1 : pu <= 2147483648)
    (hp0 : 0 <= maxPad) (hp1 : maxPad <= 1073741824)
    (haligned : curOff % pu = 0)
    (hroom : curOff = logEnd \/ 32 <= logEnd - curOff) :
    os_fs_plan_pad_sizes fuel (AVal.int curOff) (AVal.int logEnd) (AVal.int pu) (AVal.int maxPad) = AVal.nil /\
    (AlienNative.os_fs_slot_stride (Int64.ofInt 16)).toInt = 112 /\
    (AlienNative.os_fs_slots_per_block (Int64.ofInt 4096) (Int64.ofInt 16)).toInt = 36 /\
    (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) (Int64.ofInt 16)).toInt = 272 /\
    (AlienNative.os_fs_emergency_sec_reserve (Int64.ofInt 4096) (Int64.ofInt 16)).toInt = 8192 /\
    (AlienNative.os_fs_slot_stride (Int64.ofInt 256)).toInt = 256 /\
    (AlienNative.os_fs_slots_per_block (Int64.ofInt 65536) (Int64.ofInt 256)).toInt = 256 := by
  have hc_fx : alienInFix61 curOff := by unfold alienInFix61 aFxHalf; omega
  have hl_fx : alienInFix61 logEnd := by unfold alienInFix61 aFxHalf; omega
  have hpu_fx : alienInFix61 pu := by unfold alienInFix61 aFxHalf; omega
  have hp_fx : alienInFix61 maxPad := by unfold alienInFix61 aFxHalf; omega
  have h0_fx : alienInFix61 0 := by alien_bounds
  have h32_fx : alienInFix61 32 := by alien_bounds
  have hrg : aFxMod (aFxSub (AVal.int pu) (aFxMod (AVal.int curOff) (AVal.int pu))) (AVal.int pu) =
      AVal.int 0 := by
    rw [fw_aFxMod_int hc0 hc_fx.2 (by omega) hpu_fx.2, haligned,
        fw_aFxSub_int hpu_fx h0_fx (by unfold alienInFix61 aFxHalf; omega), Int.sub_zero,
        fw_aFxMod_int (by omega) hpu_fx.2 (by omega) hpu_fx.2, Int.emod_self]
  have hzero : os_fs_plan_pad_sizes fuel (AVal.int curOff) (AVal.int logEnd) (AVal.int pu) (AVal.int maxPad) = AVal.nil := by
    unfold os_fs_plan_pad_sizes
    rw [alien_in61_of_bounds hc_fx, alien_in61_of_bounds hl_fx,
        alien_in61_of_bounds hpu_fx, alien_in61_of_bounds hp_fx,
        alien_aGuard_true, alien_aGuard_true, alien_aGuard_true, alien_aGuard_true]
    have h0eq0 : aTruth (aFxEq (AVal.int 0) (AVal.int 0)) = true := rfl
    have hsub : aFxSub (AVal.int logEnd) (AVal.int curOff) = AVal.int (logEnd - curOff) :=
      fw_aFxSub_int hl_fx hc_fx (by unfold alienInFix61 aFxHalf; omega)
    have hg_small : aTruth (if aTruth (aFxGt (AVal.int (logEnd - curOff)) (AVal.int 0)) then
        aFxLt (AVal.int (logEnd - curOff)) (AVal.int 32) else AVal.nil) = false := by
      have hd_fx : alienInFix61 (logEnd - curOff) := by unfold alienInFix61 aFxHalf; omega
      rw [(fw_aFx_arith_int hd_fx h0_fx).2.2.1]
      rcases hroom with heq | hge32
      · rw [heq, Int.sub_self, show decide ((0 : Int) > 0) = false from rfl, aTruth_aBool]
        simp only [Bool.false_eq_true, ite_false]; rfl
      · rw [show decide (logEnd - curOff > 0) = true from by simp; omega, aTruth_aBool]
        simp only [ite_true]
        rw [(fw_aFx_arith_int hd_fx h32_fx).2.1,
            show decide (logEnd - curOff < 32) = false from by simp; omega, aTruth_aBool]
    rw [hrg]
    have hstep1 :
        (let __xal_var_raw_45_gap := AVal.int 0;
         let __xal_var_g0 :=
           if aTruth (aFxEq __xal_var_raw_45_gap (AVal.int 0)) = true then AVal.int 0
           else
             let __xal_var_k := aFxDiv (aFxAdd (aFxSub (AVal.int 32) __xal_var_raw_45_gap) (aFxSub (AVal.int pu) (AVal.int 1))) (AVal.int pu);
             aFxAdd __xal_var_raw_45_gap (aFxMul (if aTruth (aFxLt __xal_var_k (AVal.int 0)) = true then AVal.int 0 else __xal_var_k) (AVal.int pu));
         let __xal_var_rem_45_after := aFxSub (AVal.int logEnd) (aFxAdd (AVal.int curOff) __xal_var_g0);
         let __xal_var_g :=
           if aTruth (aFxEq __xal_var_g0 (AVal.int 0)) = true then
             if aTruth (if aTruth (aFxGt (aFxSub (AVal.int logEnd) (AVal.int curOff)) (AVal.int 0)) = true then
               aFxLt (aFxSub (AVal.int logEnd) (AVal.int curOff)) (AVal.int 32) else AVal.nil) = true then
               aFxSub (AVal.int logEnd) (AVal.int curOff)
             else AVal.int 0
           else
             if aTruth (let __xal_or := aFxLt __xal_var_rem_45_after (AVal.int 0);
               if aTruth __xal_or = true then __xal_or
               else if aTruth (aFxGt __xal_var_rem_45_after (AVal.int 0)) = true then aFxLt __xal_var_rem_45_after (AVal.int 32) else AVal.nil) = true then
               aFxSub (AVal.int logEnd) (AVal.int curOff)
             else __xal_var_g0;
         if aTruth (aFxEq __xal_var_g (AVal.int 0)) = true then AVal.nil
         else split_pad_loop fuel __xal_var_g (aFxAdd (AVal.int 32) (AVal.int maxPad)) AVal.nil) = AVal.nil := by
      have hg0_eq : (if aTruth (aFxEq (AVal.int 0) (AVal.int 0)) = true then AVal.int 0
        else let __xal_var_k := aFxDiv (aFxAdd (aFxSub (AVal.int 32) (AVal.int 0)) (aFxSub (AVal.int pu) (AVal.int 1))) (AVal.int pu);
             aFxAdd (AVal.int 0) (aFxMul (if aTruth (aFxLt __xal_var_k (AVal.int 0)) = true then AVal.int 0 else __xal_var_k) (AVal.int pu))) = AVal.int 0 := by
        rw [h0eq0]; rfl
      have hlet : ∀ (g0 : AVal), g0 = AVal.int 0 ->
          (let rem_after := aFxSub (AVal.int logEnd) (aFxAdd (AVal.int curOff) g0);
           let g :=
             if aTruth (aFxEq g0 (AVal.int 0)) = true then
               if aTruth (if aTruth (aFxGt (aFxSub (AVal.int logEnd) (AVal.int curOff)) (AVal.int 0)) = true then
                 aFxLt (aFxSub (AVal.int logEnd) (AVal.int curOff)) (AVal.int 32) else AVal.nil) = true then
                 aFxSub (AVal.int logEnd) (AVal.int curOff)
               else AVal.int 0
             else
               if aTruth (let __xal_or := aFxLt rem_after (AVal.int 0);
                 if aTruth __xal_or = true then __xal_or
                 else if aTruth (aFxGt rem_after (AVal.int 0)) = true then aFxLt rem_after (AVal.int 32) else AVal.nil) = true then
                 aFxSub (AVal.int logEnd) (AVal.int curOff)
               else g0;
           if aTruth (aFxEq g (AVal.int 0)) = true then AVal.nil
           else split_pad_loop fuel g (aFxAdd (AVal.int 32) (AVal.int maxPad)) AVal.nil) = AVal.nil := by
        intro g0 hg0; subst hg0
        have hg_eq : (if aTruth (aFxEq (AVal.int 0) (AVal.int 0)) = true then
            if aTruth (if aTruth (aFxGt (aFxSub (AVal.int logEnd) (AVal.int curOff)) (AVal.int 0)) = true then
              aFxLt (aFxSub (AVal.int logEnd) (AVal.int curOff)) (AVal.int 32) else AVal.nil) = true then
              aFxSub (AVal.int logEnd) (AVal.int curOff)
            else AVal.int 0
          else
            if aTruth (let __xal_or := aFxLt (aFxSub (AVal.int logEnd) (aFxAdd (AVal.int curOff) (AVal.int 0))) (AVal.int 0);
              if aTruth __xal_or = true then __xal_or
              else if aTruth (aFxGt (aFxSub (AVal.int logEnd) (aFxAdd (AVal.int curOff) (AVal.int 0))) (AVal.int 0)) = true then
                aFxLt (aFxSub (AVal.int logEnd) (aFxAdd (AVal.int curOff) (AVal.int 0))) (AVal.int 32) else AVal.nil) = true then
              aFxSub (AVal.int logEnd) (AVal.int curOff)
            else AVal.int 0) = AVal.int 0 := by
          rw [h0eq0]; simp only [ite_true, hsub, hg_small, Bool.false_eq_true, ite_false]
        have hfin : ∀ (g : AVal), g = AVal.int 0 ->
            (if aTruth (aFxEq g (AVal.int 0)) = true then AVal.nil
             else split_pad_loop fuel g (aFxAdd (AVal.int 32) (AVal.int maxPad)) AVal.nil) = AVal.nil := by
          intro g hg; subst hg; rw [h0eq0]; rfl
        exact hfin _ hg_eq
      exact hlet _ hg0_eq
    have hwrap : ∀ (ret : AVal), ret = AVal.nil -> aGuardTy (aIsList ret) ret ret = AVal.nil := by
      intro ret hr; subst hr; rfl
    exact hwrap _ hstep1
  have h16 := FSW6_slot_stride_bitmask_equals_div_for_all_valid_pow2 4 (by omega)
  have h256 := FSW6_slot_stride_bitmask_equals_div_for_all_valid_pow2 8 (by omega)
  have hs16 : (AlienNative.os_fs_slot_stride (Int64.ofInt 16)).toInt = 112 := by
    simpa using h16.1
  have hs256 : (AlienNative.os_fs_slot_stride (Int64.ofInt 256)).toInt = 256 := by
    simpa using h256.1
  have hspb16 := FSW8_slots_per_block_fast_path_parity_and_ge2 (Int64.ofInt 4096) 4 (by omega)
    (by decide) (by rw [show ((2 ^ 4 : Nat) : Int) = 16 from rfl, hs16]; decide)
  have hspb256 := FSW8_slots_per_block_fast_path_parity_and_ge2 (Int64.ofInt 65536) 8 (by omega)
    (by decide) (by rw [show ((2 ^ 8 : Nat) : Int) = 256 from rfl, hs256]; decide)
  have h36 : (AlienNative.os_fs_slots_per_block (Int64.ofInt 4096) (Int64.ofInt 16)).toInt = 36 := by
    have := hspb16.2.1; rw [show ((2 ^ 4 : Nat) : Int) = 16 from rfl, hs16] at this; rw [this]; decide
  have h256b : (AlienNative.os_fs_slots_per_block (Int64.ofInt 65536) (Int64.ofInt 256)).toInt = 256 := by
    have := hspb256.2.1; rw [show ((2 ^ 8 : Nat) : Int) = 256 from rfl, hs256] at this; rw [this]; decide
  have hal229 := FSW9_planned_aligned_size_pow2_sound (Int64.ofInt 229) (by decide) (by decide) 4 (by omega)
  have h272 : (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) (Int64.ofInt 16)).toInt = 272 := by
    have h229_v : (Int64.ofInt 229).toInt = 229 := by decide
    have hlo : 229 <= (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) (Int64.ofInt 16)).toInt := by
      simpa [h229_v] using hal229.1
    have hmod : (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) (Int64.ofInt 16)).toInt % 16 = 0 := by
      simpa using hal229.2.1
    have hgap : (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) (Int64.ofInt 16)).toInt = 229 \/
        32 <= (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) (Int64.ofInt 16)).toInt - 229 := by
      simpa [h229_v] using hal229.2.2.1
    have hhi : (AlienNative.os_fs_planned_aligned_size (Int64.ofInt 229) (Int64.ofInt 16)).toInt < 229 + 32 + 16 := by
      simpa [h229_v] using hal229.2.2.2.1
    omega
  have hem := FSW11_emergency_sec_reserve_lower_bounds (Int64.ofInt 4096) (by decide) (by decide) 4 (by omega)
  have h8192 : (AlienNative.os_fs_emergency_sec_reserve (Int64.ofInt 4096) (Int64.ofInt 16)).toInt = 8192 := by
    have := hem.1
    rw [show ((2 ^ 4 : Nat) : Int) = 16 from rfl, h272, show (Int64.ofInt 4096).toInt = 4096 from by decide] at this
    omega
  exact ⟨hzero, hs16, h36, h272, h8192, hs256, h256b⟩

end OsFsWireTypedProofs

#print axioms OsFsWireTypedProofs.FSW1_constants_and_enums_disjoint
#print axioms OsFsWireTypedProofs.FSW2_profile_caps_tier1_vs_tier23_ordered
#print axioms OsFsWireTypedProofs.FSW3_security_reserve_min_exact_and_within_ckpt
#print axioms OsFsWireTypedProofs.FSW4_pow2_p_exact_nat_bit_characterization
#print axioms OsFsWireTypedProofs.FSW5_pow2_p_accepts_all_valid_2pow
#print axioms OsFsWireTypedProofs.FSW6_slot_stride_bitmask_equals_div_for_all_valid_pow2
#print axioms OsFsWireTypedProofs.FSW7_slot_stride_non_pow2_exact
#print axioms OsFsWireTypedProofs.FSW8_slots_per_block_fast_path_parity_and_ge2
#print axioms OsFsWireTypedProofs.FSW9_planned_aligned_size_pow2_sound
#print axioms OsFsWireTypedProofs.FSW10_planned_aligned_size_general_sound
#print axioms OsFsWireTypedProofs.FSW11_emergency_sec_reserve_lower_bounds
#print axioms OsFsWireTypedProofs.FSW12_split_pad_loop_conserves_bytes_and_frame_bounds
#print axioms OsFsWireTypedProofs.FSW13_plan_wrap_pad_sizes_exact_conservation
#print axioms OsFsWireTypedProofs.FSW14_plan_pad_sizes_aligned_zero_and_concrete_witnesses
