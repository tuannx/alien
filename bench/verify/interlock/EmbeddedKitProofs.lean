/- Zero-drift mechanized Lean 4 safety proofs over the `alien-lean`-extracted definitions
   of all 4 modules in the embedded safety-critical reference kit:
     * examples/wasm_embedded/dsp_signal.aln     -> DspSignalExtracted
     * examples/wasm_embedded/interlock_fsm.aln  -> InterlockExtracted
     * examples/wasm_embedded/crc8_frame.aln     -> Crc8FrameExtracted
     * examples/wasm_embedded/power_budget.aln   -> PowerBudgetExtracted

   Every theorem is proved directly against the machine-extracted Alien definitions
   in Init-only Lean 4 using only the standard kernel foundations. -/

import AlienPrelude
import InterlockFsm
import DspSignalExtracted
import InterlockExtracted
import Crc8FrameExtracted
import PowerBudgetExtracted

namespace EmbeddedKitProofs

open AlienPrelude

/-- Helper: `aFxWrap x = x` for in-range 61-bit signed integers. -/
private theorem fxWrap_small (x : Int) (hlo : -(2 ^ 60) ≤ x) (hhi : x < 2 ^ 60) :
    aFxWrap x = x := by
  dsimp only [aFxWrap, aFxModVal, aFxHalf]
  change (if x % 2305843009213693952 ≥ 1152921504606846976 then
            x % 2305843009213693952 - 2305843009213693952
          else x % 2305843009213693952) = x
  omega

/-- Helper: `aIsFix x = true` for in-range 61-bit signed integers. -/
private theorem isFix_small (x : Int) (hlo : -(2 ^ 60) ≤ x) (hhi : x < 2 ^ 60) :
    aIsFix x = true := by
  unfold aIsFix aFxHalf; change (decide (-(1152921504606846976 : Int) <= x) && decide (x < 1152921504606846976)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- Helper: `aIn61 (AVal.int x) = true` for in-range 61-bit signed integers. -/
private theorem in61_small (x : Int) (hlo : -(2 ^ 60) ≤ x) (hhi : x < 2 ^ 60) :
    aIn61 (AVal.int x) = true := by simp only [aIn61, decide_eq_true_eq]; omega

/-- Helper: for positive `k : Nat`, `Int.fdiv x k = x / k` (`Int.ediv`), which `omega` decides directly. -/
private theorem fdiv_eq_ediv_pos (x : Int) (k : Nat) (hk : 0 < k) :
    Int.fdiv x (Int.ofNat k) = x / (Int.ofNat k) := by
  have h1 : Int.fdiv x (Int.ofNat k) = Int.fdiv x (k : Int) := rfl; have h2 : x / (Int.ofNat k) = x / (k : Int) := rfl
  rw [h1, h2]; exact Int.fdiv_eq_ediv_of_nonneg x (by omega : (0 : Int) <= (k : Int))

/-- Helper: `aFxShrInt x 1 = x / 2` for small `x`. -/
private theorem fxShr1_small (x : Int) (hlo : -(2 ^ 60) ≤ x) (hhi : x < 2 ^ 60) :
    aFxShrInt x 1 = x / 2 := by
  unfold aFxShrInt; have h1w : aFxWrap 1 = 1 := by decide
  have h1m : (Int.emod (1 : Int) 64).toNat = 1 := by decide
  rw [h1w, h1m, fxWrap_small x hlo hhi]; dsimp only
  have hfd : Int.fdiv x ((2 : Int) ^ 1) = x / 2 := fdiv_eq_ediv_pos x 2 (by omega); rw [hfd]
  exact fxWrap_small (x / 2) (by omega) (by omega)

/-- Helper: `aFxShrInt x 3 = x / 8` for small `x`. -/
private theorem fxShr3_small (x : Int) (hlo : -(2 ^ 60) ≤ x) (hhi : x < 2 ^ 60) :
    aFxShrInt x 3 = x / 8 := by
  unfold aFxShrInt; have h3w : aFxWrap 3 = 3 := by decide
  have h3m : (Int.emod (3 : Int) 64).toNat = 3 := by decide
  rw [h3w, h3m, fxWrap_small x hlo hhi]; dsimp only
  have hfd : Int.fdiv x ((2 : Int) ^ 3) = x / 8 := fdiv_eq_ediv_pos x 8 (by omega); rw [hfd]
  exact fxWrap_small (x / 8) (by omega) (by omega)

/-- Balanced binary range checker (`O(log n)` recursion depth): checks `p i = true` for `i ∈ [lo, lo + 2^d)`. -/
private def checkPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => checkPow2 d lo p && checkPow2 d (lo + 2 ^ d) p

private theorem checkPow2_imp :
    ∀ (d lo : Nat) (p : Nat → Bool), checkPow2 d lo p = true →
      ∀ i : Nat, lo ≤ i → i < lo + 2 ^ d → p i = true
  | 0, lo, p, h, i, hlo, hhi => by
      have : i = lo := by omega
      subst this; exact h
  | d + 1, lo, p, h, i, hlo, hhi => by
      simp only [checkPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      by_cases hlt : i < lo + 2 ^ d
      · exact checkPow2_imp d lo p h.1 i hlo hlt
      · exact checkPow2_imp d (lo + 2 ^ d) p h.2 i (by omega) (by omega)

/-- Convenience checker for `[0, n)` via `checkPow2`. -/
private def checkBound (d n : Nat) (p : Nat → Bool) : Bool :=
  checkPow2 d 0 (fun i => if i < n then p i else true)

private theorem checkBound_imp (d n : Nat) (hn : n ≤ 2 ^ d) (p : Nat → Bool)
    (h : checkBound d n p = true) (i : Nat) (hi : i < n) : p i = true := by
  have h1 := checkPow2_imp d 0 _ h i (Nat.zero_le i) (by omega); simpa [hi] using h1

/-- 1. Extracted `interlock-step` matches the formal `InterlockFsm.step` specification bit-for-bit
       across all 32 packed states and all 9 actions (288/288 transitions). -/
theorem extracted_interlock_matches_spec :
    ∀ st : Fin 32, ∀ act : Fin 9,
      InterlockExtracted.interlock_step_typed (Int.ofNat st.val) (Int.ofNat act.val) =
      Int.ofNat (InterlockFsm.packState
        (InterlockFsm.step (InterlockFsm.unpackState st.val) (InterlockFsm.actionOfNat act.val))) := by decide

/-- 2. Extracted `interlock-step` preserves extracted `interlock-is-safe` across all 288 transitions. -/
theorem extracted_interlock_preserves_safe_inv :
    ∀ st : Fin 32, ∀ act : Fin 9,
      InterlockExtracted.interlock_is_safe_typed (Int.ofNat st.val) = 1 →
      InterlockExtracted.interlock_is_safe_typed
        (InterlockExtracted.interlock_step_typed (Int.ofNat st.val) (Int.ofNat act.val)) = 1 := by
  have h : checkBound 5 32 (fun s =>
      checkBound 4 9 (fun a =>
        !(InterlockExtracted.interlock_is_safe_typed (Int.ofNat s) == 1) ||
        (InterlockExtracted.interlock_is_safe_typed
          (InterlockExtracted.interlock_step_typed (Int.ofNat s) (Int.ofNat a)) == 1))) = true := by
    decide
  intro st act hsafe; have hs := checkBound_imp 5 32 (by omega) _ h st.val st.isLt
  have ha := checkBound_imp 4 9 (by omega) _ hs act.val act.isLt
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at ha
  exact ha.resolve_left (fun hne => hne hsafe)

/-- 3. Extracted hardware fault (`act = 7`) unconditionally clears both sensorActive (bit 1)
       and indicatorOn (bit 0) and latches faultLatched (bit 3) for every state. -/
theorem extracted_interlock_fault_disarms :
    ∀ st : Fin 32,
      let nxt := InterlockExtracted.interlock_step_typed (Int.ofNat st.val) 7
      aFxAndInt nxt 1 = 0 ∧ aFxAndInt (aFxShrInt nxt 1) 1 = 0 ∧ aFxAndInt (aFxShrInt nxt 3) 1 = 1 := by
  decide

/-- 4. Extracted thermal trip (`act = 6`) unconditionally clears sensorActive (bit 1) and
       revokes consentToken (bit 4) while latching thermalTripped (bit 2). -/
theorem extracted_interlock_thermal_trip_disarms :
    ∀ st : Fin 32,
      let nxt := InterlockExtracted.interlock_step_typed (Int.ofNat st.val) 6
      aFxAndInt (aFxShrInt nxt 1) 1 = 0 ∧
      aFxAndInt (aFxShrInt nxt 2) 1 = 1 ∧
      aFxAndInt (aFxShrInt nxt 4) 1 = 0 := by decide

/-- 5. Extracted unprivileged sensor request (`act = 2`) consumes the one-shot consent token
       whenever the sensor activates. -/
theorem extracted_interlock_consent_oneshot :
    ∀ st : Fin 32,
      let nxt := InterlockExtracted.interlock_step_typed (Int.ofNat st.val) 2
      aFxAndInt (aFxShrInt nxt 1) 1 = 1 →
      aFxAndInt (aFxShrInt st.val 4) 1 = 1 ∧ aFxAndInt (aFxShrInt nxt 4) 1 = 0 := by
  decide

/-- Helper: `crc8_bit_typed` on `[0, 255]` equals the closed-form SMBUS bit-step and is injective. -/
private theorem crc8_bit_inj (a b : Nat) (ha : a < 256) (hb : b < 256)
    (heq : Crc8FrameExtracted.crc8_bit_typed (Int.ofNat a) = Crc8FrameExtracted.crc8_bit_typed (Int.ofNat b)) :
    a = b := by
  have h : checkBound 8 256 (fun x =>
      let y := Crc8FrameExtracted.crc8_bit_typed (Int.ofNat x)
      let want : Int := if x < 128 then Int.ofNat (2 * x) else Int.ofNat (((2 * x) % 256) ^^^ 7)
      y == want) = true := by
    decide
  have hax := checkBound_imp 8 256 (by omega) _ h a ha; have hbx := checkBound_imp 8 256 (by omega) _ h b hb
  simp only [beq_iff_eq] at hax hbx; rw [hax, hbx] at heq
  by_cases ha1 : a < 128 <;> by_cases hb1 : b < 128 <;> simp only [ha1, hb1, reduceIte] at heq
  . have hnat := Int.ofNat.inj heq; omega
  · have hnat := Int.ofNat.inj heq
    have h2 : checkBound 8 256 (fun x => (((2 * x) % 256) ^^^ 7) % 2 == 1) = true := by decide
    have hodd := checkBound_imp 8 256 (by omega) _ h2 b hb; simp only [beq_iff_eq] at hodd; omega
  · have hnat := Int.ofNat.inj heq
    have h2 : checkBound 8 256 (fun x => (((2 * x) % 256) ^^^ 7) % 2 == 1) = true := by decide
    have hodd := checkBound_imp 8 256 (by omega) _ h2 a ha; simp only [beq_iff_eq] at hodd; omega
  · have hnat := Int.ofNat.inj heq
    have hinj : checkBound 7 128 (fun u => let x := u + 128; (((2 * x) % 256) ^^^ 7) / 2 == u ^^^ 3) = true := by decide
    have hu := checkBound_imp 7 128 (by omega) _ hinj (a - 128) (by omega)
    have hv := checkBound_imp 7 128 (by omega) _ hinj (b - 128) (by omega); simp only [beq_iff_eq] at hu hv
    have hae : a - 128 + 128 = a := by omega
    have hbe : b - 128 + 128 = b := by omega
    rw [hae] at hu; rw [hbe] at hv
    have hdiv : (((2 * a) % 256) ^^^ 7) / 2 = (((2 * b) % 256) ^^^ 7) / 2 := congrArg (· / 2) hnat
    rw [hu, hv] at hdiv
    have hxor : ((a - 128) ^^^ 3) ^^^ 3 = ((b - 128) ^^^ 3) ^^^ 3 := congrArg (· ^^^ 3) hdiv
    have hcancel : checkBound 7 128 (fun u => ((u ^^^ 3) ^^^ 3) == u) = true := by decide
    have hc1 := checkBound_imp 7 128 (by omega) _ hcancel (a - 128) (by omega)
    have hc2 := checkBound_imp 7 128 (by omega) _ hcancel (b - 128) (by omega); simp only [beq_iff_eq] at hc1 hc2; omega

private theorem crc8_bit_lt256 (x : Nat) (hx : x < 256) :
    ∃ y : Nat, y < 256 ∧ Crc8FrameExtracted.crc8_bit_typed (Int.ofNat x) = Int.ofNat y := by
  have h : checkBound 8 256 (fun k =>
      let y := Crc8FrameExtracted.crc8_bit_typed (Int.ofNat k); decide (0 <= y) && decide (y < 256)) = true := by decide
  have hk := checkBound_imp 8 256 (by omega) _ h x hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  refine .intro ((Crc8FrameExtracted.crc8_bit_typed (Int.ofNat x)).toNat) (.intro (by omega) ?_)
  have h0 : 0 <= Crc8FrameExtracted.crc8_bit_typed (Int.ofNat x) := hk.1; exact (Int.toNat_of_nonneg h0).symm

private theorem crc8_bit_iter_inj :
    ∀ (k a b : Nat), a < 256 → b < 256 →
      Nat.repeat Crc8FrameExtracted.crc8_bit_typed k (Int.ofNat a) =
      Nat.repeat Crc8FrameExtracted.crc8_bit_typed k (Int.ofNat b) →
      a = b
  | 0, _, _, _, _, h => Int.ofNat.inj h
  | k + 1, a, b, ha, hb, h => by
      obtain ⟨a1, ha1, eq1⟩ := crc8_bit_lt256 a ha
      obtain ⟨b1, hb1, eq2⟩ := crc8_bit_lt256 b hb
      simp only [Nat.repeat] at h
      have hcomm : ∀ (m : Nat) (v : Int),
          Crc8FrameExtracted.crc8_bit_typed (Nat.repeat Crc8FrameExtracted.crc8_bit_typed m v) =
          Nat.repeat Crc8FrameExtracted.crc8_bit_typed m (Crc8FrameExtracted.crc8_bit_typed v) := by
        intro m
        induction m with
        | zero => intro v; rfl
        | succ m ih => intro v; simp only [Nat.repeat]; rw [ih]
      rw [hcomm k (Int.ofNat a), hcomm k (Int.ofNat b), eq1, eq2] at h
      have h1 : a1 = b1 := crc8_bit_iter_inj k a1 b1 ha1 hb1 h
      rw [h1] at eq1
      exact crc8_bit_inj a b ha hb (eq1.trans eq2.symm)

/-- 6. Single-byte CRC-8/SMBUS (`poly = 0x07`) injectivity: distinct bytes in `0..255` always
       produce distinct CRC-8 outputs from init `0`. -/
theorem extracted_crc8_detects_any_byte_corruption :
    ∀ a b : Fin 256, a ≠ b →
      Crc8FrameExtracted.crc8_byte_typed 0 (Int.ofNat a.val) ≠
      Crc8FrameExtracted.crc8_byte_typed 0 (Int.ofNat b.val) := by
  intro a b hne heq
  have hxor0 : ∀ x : Nat, x < 256 →
      aFxXorInt (aFxAndInt 0 255) (aFxAndInt (Int.ofNat x) 255) = Int.ofNat x := by
    have h : checkBound 8 256 (fun k =>
        aFxXorInt (aFxAndInt 0 255) (aFxAndInt (Int.ofNat k) 255) == Int.ofNat k) = true := by
      decide
    intro x hx; simpa [beq_iff_eq] using checkBound_imp 8 256 (by omega) _ h x hx
  simp only [Crc8FrameExtracted.crc8_byte_typed, hxor0 a.val a.isLt, hxor0 b.val b.isLt] at heq
  have h8 := crc8_bit_iter_inj 8 a.val b.val a.isLt b.isLt heq; exact hne (Fin.ext h8)

/-- Helper: `aFxWrap (Int.ofNat n) = Int.ofNat n` for `n < 2^60`. -/
private theorem fxWrap_ofNat (n : Nat) (hn : n < 2 ^ 60) :
    aFxWrap (Int.ofNat n) = Int.ofNat n := by
  rw [Int.ofNat_eq_natCast]; exact fxWrap_small (n : Int) (by omega) (by omega)

/-- Helper: `Int.emod (Int.ofNat n) aFxModVal = Int.ofNat n` for `n < 2^60`. -/
private theorem emod_ofNat_small (n : Nat) (hn : n < 2 ^ 60) :
    Int.emod (Int.ofNat n) aFxModVal = Int.ofNat n := by
  rw [Int.ofNat_eq_natCast]; exact Int.emod_eq_of_lt (Int.natCast_nonneg n) (by unfold aFxModVal; omega)

/-- Helper: `aFxAndInt x 255` always yields a byte `Int.ofNat n` with `n < 256`. -/
private theorem fxAnd_255_lt256 (x : Int) :
    ∃ n : Nat, n < 256 ∧ aFxAndInt x 255 = Int.ofNat n := by
  unfold aFxAndInt; have h255 : (Int.emod (255 : Int) aFxModVal).toNat = 255 := by decide
  rw [h255]; have hk : ((Int.emod x aFxModVal).toNat &&& 255) < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  exact .intro ((Int.emod x aFxModVal).toNat &&& 255) (.intro hk (fxWrap_ofNat _ (by omega)))

/-- Helper: `aFxXorInt` on two bytes `< 256` equals `Int.ofNat (u ^^^ v)` and stays `< 256`. -/
private theorem fxXor_lt256 (u v : Nat) (hu : u < 256) (hv : v < 256) :
    aFxXorInt (Int.ofNat u) (Int.ofNat v) = Int.ofNat (u ^^^ v) ∧ (u ^^^ v) < 256 := by
  have hlt : u ^^^ v < 256 := Nat.xor_lt_two_pow (n := 8) hu hv; refine .intro ?_ hlt; unfold aFxXorInt
  rw [emod_ofNat_small u (by omega), emod_ofNat_small v (by omega)]; exact fxWrap_ofNat (u ^^^ v) (by omega)

/-- Helper: `crc8_byte_typed` output always lies in `[0, 255]` for any `crc, b`. -/
private theorem crc8_byte_lt256 (crc b : Int) :
    ∃ y : Nat, y < 256 ∧ Crc8FrameExtracted.crc8_byte_typed crc b = Int.ofNat y := by
  obtain ⟨u, hu, equ⟩ := fxAnd_255_lt256 crc
  obtain ⟨v, hv, eqv⟩ := fxAnd_255_lt256 b
  obtain ⟨eqx, hlt⟩ := fxXor_lt256 u v hu hv
  simp only [Crc8FrameExtracted.crc8_byte_typed, equ, eqv, eqx]
  obtain ⟨x1, hx1, eq1⟩ := crc8_bit_lt256 (u ^^^ v) hlt; rw [eq1]
  obtain ⟨x2, hx2, eq2⟩ := crc8_bit_lt256 x1 hx1; rw [eq2]
  obtain ⟨x3, hx3, eq3⟩ := crc8_bit_lt256 x2 hx2; rw [eq3]
  obtain ⟨x4, hx4, eq4⟩ := crc8_bit_lt256 x3 hx3; rw [eq4]
  obtain ⟨x5, hx5, eq5⟩ := crc8_bit_lt256 x4 hx4; rw [eq5]
  obtain ⟨x6, hx6, eq6⟩ := crc8_bit_lt256 x5 hx5; rw [eq6]
  obtain ⟨x7, hx7, eq7⟩ := crc8_bit_lt256 x6 hx6; rw [eq7]
  exact crc8_bit_lt256 x7 hx7

/-- Helper: `(Int.emod (Int.ofNat s) 64).toNat = s` for `s < 64`. -/
private theorem emod64_ofNat (s : Nat) (hs : s < 64) :
    (Int.emod (Int.ofNat s) 64).toNat = s := by
  have h : Int.emod (Int.ofNat s) 64 = Int.ofNat s := by
    rw [Int.ofNat_eq_natCast]; exact Int.emod_eq_of_lt (Int.natCast_nonneg s) (by omega)
  rw [h]; rfl

/-- Helper: `aFxShlInt (Int.ofNat x) (Int.ofNat s) = Int.ofNat (x <<< s)` for `x < 256`, `s ≤ 24`. -/
private theorem fxShl_byte (x s : Nat) (hx : x < 256) (hs : s ≤ 24) :
    aFxShlInt (Int.ofNat x) (Int.ofNat s) = Int.ofNat (x <<< s) := by
  unfold aFxShlInt
  have hlt : x <<< s < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]; have hp : 2 ^ s <= 2 ^ 24 := Nat.pow_le_pow_right (by omega) hs
    have hm : x * 2 ^ s <= 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) hp; omega
  rw [fxWrap_ofNat s (by omega), emod64_ofNat s (by omega), emod_ofNat_small x (by omega)]
  exact fxWrap_ofNat (x <<< s) (by omega)

/-- Helper: `aFxOrInt (Int.ofNat u) (Int.ofNat v) = Int.ofNat (u ||| v)` for `u, v < 2^32`. -/
private theorem fxOr_u32 (u v : Nat) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    aFxOrInt (Int.ofNat u) (Int.ofNat v) = Int.ofNat (u ||| v) := by
  unfold aFxOrInt; have hlt : u ||| v < 2 ^ 32 := Nat.or_lt_two_pow hu hv
  rw [emod_ofNat_small u (by omega), emod_ofNat_small v (by omega)]; exact fxWrap_ofNat (u ||| v) (by omega)

/-- Helper: `aFxAndInt (Int.ofNat u) 255 = Int.ofNat (u &&& 255)` for `u < 2^32`. -/
private theorem fxAnd_u32_255 (u : Nat) (hu : u < 2 ^ 32) :
    aFxAndInt (Int.ofNat u) 255 = Int.ofNat (u &&& 255) := by
  unfold aFxAndInt; have h255 : (Int.emod (255 : Int) aFxModVal).toNat = 255 := by decide
  have hlt : u &&& 255 < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega); rw [emod_ofNat_small u (by omega), h255]
  exact fxWrap_ofNat (u &&& 255) (by omega)

/-- Helper: `aFxShrInt (Int.ofNat u) (Int.ofNat s) = Int.ofNat (u >>> s)` for `u < 2^32`, `s ≤ 31`. -/
private theorem fxShr_u32 (u s : Nat) (hu : u < 2 ^ 32) (hs : s ≤ 31) :
    aFxShrInt (Int.ofNat u) (Int.ofNat s) = Int.ofNat (u >>> s) := by
  unfold aFxShrInt; have hlt : u >>> s < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le u s) hu
  rw [fxWrap_ofNat s (by omega), emod64_ofNat s (by omega), fxWrap_ofNat u (by omega)]; dsimp only
  have hpow : ((2 : Int) ^ s) = Int.ofNat (2 ^ s) := by rfl
  have hfdiv : Int.fdiv (Int.ofNat u) (Int.ofNat (2 ^ s)) = Int.ofNat (u / 2 ^ s) := by
    cases u with
    | zero => simp [Int.fdiv]
    | succ k => rfl
  rw [hpow, hfdiv, <- Nat.shiftRight_eq_div_pow]; exact fxWrap_ofNat (u >>> s) (by omega)

/-- Helper: `testBit x k = false` whenever `x < 256` and `8 ≤ k`. -/
private theorem byte_testBit_ge8 (x k : Nat) (hx : x < 256) (hk : 8 ≤ k) :
    x.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 0 < 2) hk))

/-- Helper: packing 4 bytes `(b0, b1, b2, b3)` via `aFxOrInt`/`aFxShlInt` and extracting each byte recovers them verbatim. -/
private theorem pack4_unpack_bytes (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    let w := aFxOrInt (Int.ofNat b0) (aFxOrInt (aFxShlInt (Int.ofNat b1) 8)
               (aFxOrInt (aFxShlInt (Int.ofNat b2) 16) (aFxShlInt (Int.ofNat b3) 24)))
    aFxAndInt w 255 = Int.ofNat b0 ∧
    aFxAndInt (aFxShrInt w 8) 255 = Int.ofNat b1 ∧
    aFxAndInt (aFxShrInt w 16) 255 = Int.ofNat b2 ∧
    aFxAndInt (aFxShrInt w 24) 255 = Int.ofNat b3 := by
  have hb1 : b1 <<< 8 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have hb2 : b2 <<< 16 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have hb3 : b3 <<< 24 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have hb23 : (b2 <<< 16) ||| (b3 <<< 24) < 2 ^ 32 := Nat.or_lt_two_pow hb2 hb3
  have hb123 : (b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)) < 2 ^ 32 := Nat.or_lt_two_pow hb1 hb23
  have hlt : b0 ||| ((b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24))) < 2 ^ 32 := Nat.or_lt_two_pow (by omega) hb123
  have h8 : (8 : Int) = Int.ofNat 8 := rfl; have h16 : (16 : Int) = Int.ofNat 16 := rfl
  have h24 : (24 : Int) = Int.ofNat 24 := rfl
  have hw : aFxOrInt (Int.ofNat b0) (aFxOrInt (aFxShlInt (Int.ofNat b1) 8)
              (aFxOrInt (aFxShlInt (Int.ofNat b2) 16) (aFxShlInt (Int.ofNat b3) 24))) =
            Int.ofNat (b0 ||| ((b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)))) := by
    rw [h8, h16, h24, fxShl_byte b1 8 h1 (by omega), fxShl_byte b2 16 h2 (by omega), fxShl_byte b3 24 h3 (by omega),
        fxOr_u32 _ _ hb2 hb3, fxOr_u32 _ _ hb1 hb23, fxOr_u32 _ _ (by omega) hb123]
  have h255_lt8 : ∀ k : Nat, k < 8 → (255 : Nat).testBit k = true := by
    have h' : checkBound 3 8 (fun j => (255 : Nat).testBit j) = true := by decide
    intro k hk; exact checkBound_imp 3 8 (by omega) _ h' k hk
  dsimp only; rw [hw]
  have hb0 : ((b0 ||| ((b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)))) &&& 255) = b0 := by
    apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 8
    . simp [h255_lt8 k hk, show Not (8 <= k) by omega, show Not (16 <= k) by omega, show Not (24 <= k) by omega]
    . simp [byte_testBit_ge8 255 k (by omega) (by omega), byte_testBit_ge8 b0 k h0 (by omega)]
  have hb1e : (((b0 ||| ((b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)))) >>> 8) &&& 255) = b1 := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]; by_cases hk : k < 8
    · simp [h255_lt8 k hk, byte_testBit_ge8 b0 (8 + k) h0 (by omega),
            show 8 ≤ 8 + k by omega, show 8 + k - 8 = k by omega, show ¬ (16 ≤ 8 + k) by omega, show ¬ (24 ≤ 8 + k) by omega]
    . simp [byte_testBit_ge8 255 k (by omega) (by omega), byte_testBit_ge8 b1 k h1 (by omega)]
  have hb2e : (((b0 ||| ((b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)))) >>> 16) &&& 255) = b2 := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]; by_cases hk : k < 8
    · simp [h255_lt8 k hk, byte_testBit_ge8 b0 (16 + k) h0 (by omega), byte_testBit_ge8 b1 (16 + k - 8) h1 (by omega),
            show 8 ≤ 16 + k by omega, show 16 ≤ 16 + k by omega, show 16 + k - 16 = k by omega, show ¬ (24 ≤ 16 + k) by omega]
    . simp [byte_testBit_ge8 255 k (by omega) (by omega), byte_testBit_ge8 b2 k h2 (by omega)]
  have hb3e : (((b0 ||| ((b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)))) >>> 24) &&& 255) = b3 := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]; by_cases hk : k < 8
    · simp [h255_lt8 k hk, byte_testBit_ge8 b0 (24 + k) h0 (by omega), byte_testBit_ge8 b1 (24 + k - 8) h1 (by omega),
            byte_testBit_ge8 b2 (24 + k - 16) h2 (by omega),
            show 8 ≤ 24 + k by omega, show 16 ≤ 24 + k by omega, show 24 ≤ 24 + k by omega, show 24 + k - 24 = k by omega]
    . simp [byte_testBit_ge8 255 k (by omega) (by omega), byte_testBit_ge8 b3 k h3 (by omega)]
  refine .intro ?_ (.intro ?_ (.intro ?_ ?_)); . rw [fxAnd_u32_255 _ hlt, hb0]
  . rw [h8, fxShr_u32 _ 8 hlt (by omega), fxAnd_u32_255 _ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ 8) hlt), hb1e]
  . rw [h16, fxShr_u32 _ 16 hlt (by omega), fxAnd_u32_255 _ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ 16) hlt), hb2e]
  . rw [h24, fxShr_u32 _ 24 hlt (by omega), fxAnd_u32_255 _ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ 24) hlt), hb3e]

/-- 7. Universal frame header roundtrip: for EVERY `(msg_type, seq, plen)` across all `2^24` headers,
       packing via extracted `frame-pack-hdr` and verifying via extracted `frame-verify-hdr` returns `1`. -/
theorem extracted_frame_hdr_universal_roundtrip (mt seq plen : Int) :
    Crc8FrameExtracted.frame_verify_hdr_typed
      (Crc8FrameExtracted.frame_pack_hdr_typed mt seq plen) = 1 := by
  obtain ⟨n0, hn0, eq0⟩ := fxAnd_255_lt256 mt
  obtain ⟨n1, hn1, eq1⟩ := fxAnd_255_lt256 seq
  obtain ⟨n2, hn2, eq2⟩ := fxAnd_255_lt256 plen
  obtain ⟨nc, hnc, eqc⟩ := crc8_byte_lt256
    (Crc8FrameExtracted.crc8_byte_typed (Crc8FrameExtracted.crc8_byte_typed 0 (Int.ofNat n0)) (Int.ofNat n1))
    (Int.ofNat n2)
  have hpk : Crc8FrameExtracted.frame_pack_hdr_typed mt seq plen =
      aFxOrInt (Int.ofNat n0) (aFxOrInt (aFxShlInt (Int.ofNat n1) 8)
        (aFxOrInt (aFxShlInt (Int.ofNat n2) 16) (aFxShlInt (Int.ofNat nc) 24))) := by
    simp only [Crc8FrameExtracted.frame_pack_hdr_typed, Crc8FrameExtracted.crc8_hdr24_typed, eq0, eq1, eq2, eqc]
  rw [hpk]
  obtain ⟨u0, u1, u2, u3⟩ := pack4_unpack_bytes n0 n1 n2 nc hn0 hn1 hn2 hnc
  simp only [Crc8FrameExtracted.frame_verify_hdr_typed, Crc8FrameExtracted.crc8_hdr24_typed, u0, u1, u2, u3, eqc, ↓reduceDIte]

/-- 8. Extracted anti-replay sliding window strictly fails closed (`0`) on negative inputs and
       rejects every stale packet (`hw - seq > 31`) across the ENTIRE 61-bit signed fixnum domain. -/
theorem extracted_replay_rejects_stale_and_negative
    (hw mask seq : Int)
    (hhw : -(2 ^ 60) ≤ hw ∧ hw < 2 ^ 60)
    (hseq : -(2 ^ 60) ≤ seq ∧ seq < 2 ^ 60)
    (hbad : hw < 0 ∨ seq < 0 ∨ hw - seq > 31) :
    Crc8FrameExtracted.replay_window_accept_typed hw mask seq = 0 := by
  have h0 : aFxWrap 0 = 0 := fxWrap_small 0 (by omega) (by omega)
  have h31 : aFxWrap 31 = 31 := fxWrap_small 31 (by omega) (by omega)
  have hhw' : aFxWrap hw = hw := fxWrap_small hw hhw.1 hhw.2
  have hseq' : aFxWrap seq = seq := fxWrap_small seq hseq.1 hseq.2; unfold Crc8FrameExtracted.replay_window_accept_typed
  simp only [h0, hhw', hseq']; by_cases hneg : (decide (hw < 0) || decide (seq < 0)) = true
  . simp only [hneg, reduceDIte]
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hneg
    have hstale : hw - seq > 31 := by omega
    have hnotgt : Not (seq > hw) := by omega
    have hsub : aFxSubInt hw seq = hw - seq := by
      unfold aFxSubInt; rw [hhw', hseq']; exact fxWrap_small (hw - seq) (by omega) (by omega)
    have hdiff : aFxWrap (hw - seq) = hw - seq := fxWrap_small (hw - seq) (by omega) (by omega)
    have hneg_f : (decide (hw < 0) || decide (seq < 0)) = false := by
      simp [show Not (hw < 0) by omega, show Not (seq < 0) by omega]
    simp only [hneg_f, Bool.false_eq_true, reduceDIte, hnotgt, hsub, hdiff, h31, hstale]

/-- 9. Extracted anti-replay sliding window unconditionally accepts every strictly newer
       non-negative sequence number (`0 ≤ hw < seq < 2^60`). -/
theorem extracted_replay_accepts_strictly_fresh
    (hw mask seq : Int)
    (hhw : 0 ≤ hw ∧ hw < 2 ^ 60)
    (hseq : hw < seq ∧ seq < 2 ^ 60) :
    Crc8FrameExtracted.replay_window_accept_typed hw mask seq = 1 := by
  simp only [Crc8FrameExtracted.replay_window_accept_typed]
  have h0 : aFxWrap 0 = 0 := fxWrap_small 0 (by omega) (by omega)
  have hhw' : aFxWrap hw = hw := fxWrap_small hw (by omega) hhw.2
  have hseq' : aFxWrap seq = seq := fxWrap_small seq (by omega) hseq.2
  have hneg_f : (decide (hw < 0) || decide (seq < 0)) = false := by
    simp [show Not (hw < 0) by omega, show Not (seq < 0) by omega]
  have hgt : seq > hw := by omega
  simp only [h0, hhw', hseq', hneg_f, Bool.false_eq_true, reduceDIte, hgt]

/-- Closed-form mathematical specification of `power-duty-limit`. -/
private def dutySpec (temp_c peak_mw : Int) : Int :=
  let tDuty : Int := if temp_c ≥ 85 then 0 else if temp_c ≤ 55 then 1000 else (85 - temp_c) * 33
  let pDuty : Int := if peak_mw ≥ 3000 then 0 else if peak_mw ≤ 1000 then 1000 else (3000 - peak_mw) / 2
  if tDuty < pDuty then tDuty else pDuty

/-- Helper: `aTruth (aBool b) = b`. -/
private theorem truth_of_aBool (b : Bool) : aTruth (aBool b) = b := by cases b <;> rfl

/-- Helper: extracted `PowerBudgetExtracted.power_duty_limit` equals `AVal.int (dutySpec temp_c peak_mw)`
    universally across the ENTIRE 61-bit signed fixnum domain (proving zero runtime overflow/guard errors). -/
private theorem power_duty_limit_eq_spec
    (temp_c peak_mw : Int)
    (ht : -(2 ^ 60) ≤ temp_c ∧ temp_c < 2 ^ 60)
    (hp : -(2 ^ 60) ≤ peak_mw ∧ peak_mw < 2 ^ 60) :
    PowerBudgetExtracted.power_duty_limit (AVal.int temp_c) (AVal.int peak_mw) =
      AVal.int (dutySpec temp_c peak_mw) := by
  have h_in_t : aIn61 (AVal.int temp_c) = true := in61_small temp_c ht.1 ht.2
  have h_in_p : aIn61 (AVal.int peak_mw) = true := in61_small peak_mw hp.1 hp.2
  have h_fix_t : aIsFix temp_c = true := isFix_small temp_c ht.1 ht.2
  have h_fix_p : aIsFix peak_mw = true := isFix_small peak_mw hp.1 hp.2; have h_fix_85 : aIsFix 85 = true := by decide
  have h_fix_55 : aIsFix 55 = true := by decide
  have h_fix_33 : aIsFix 33 = true := by decide
  have h_fix_3000 : aIsFix 3000 = true := by decide
  have h_fix_1000 : aIsFix 1000 = true := by decide
  have h_fix_1 : aIsFix 1 = true := by decide
  have h_t_eval :
      (if aTruth (aFxGe (AVal.int temp_c) (AVal.int 85)) then AVal.int 0
       else if aTruth (aFxLe (AVal.int temp_c) (AVal.int 55)) then AVal.int 1000
       else aFxMul (aFxSub (AVal.int 85) (AVal.int temp_c)) (AVal.int 33)) =
      AVal.int (if temp_c ≥ 85 then 0 else if temp_c ≤ 55 then 1000 else (85 - temp_c) * 33) := by
    simp only [aFxGe, aFxLe, aFxSub, aFxMul, h_fix_t, h_fix_85, h_fix_55, h_fix_33,
               Bool.and_self, ↓reduceIte, truth_of_aBool, decide_eq_true_eq]
    by_cases h1 : temp_c >= 85; . simp only [h1, reduceIte]
    · by_cases h2 : temp_c ≤ 55
      . simp only [h1, h2, reduceIte]
      · have hsub : aFxSubInt 85 temp_c = 85 - temp_c := by
          unfold aFxSubInt; rw [fxWrap_small 85 (by omega) (by omega), fxWrap_small temp_c ht.1 ht.2]
          exact fxWrap_small (85 - temp_c) (by omega) (by omega)
        have hfix_sub : aIsFix (85 - temp_c) = true := isFix_small (85 - temp_c) (by omega) (by omega)
        have hmul : aFxMulInt (85 - temp_c) 33 = (85 - temp_c) * 33 := by
          unfold aFxMulInt; rw [fxWrap_small (85 - temp_c) (by omega) (by omega), fxWrap_small 33 (by omega) (by omega)]
          exact fxWrap_small ((85 - temp_c) * 33) (by omega) (by omega)
        simp only [h1, h2, reduceIte, hsub, hfix_sub, Bool.and_self, hmul]
  have h_p_eval :
      (if aTruth (aFxGe (AVal.int peak_mw) (AVal.int 3000)) then AVal.int 0
       else if aTruth (aFxLe (AVal.int peak_mw) (AVal.int 1000)) then AVal.int 1000
       else aFxShr (aFxSub (AVal.int 3000) (AVal.int peak_mw)) (AVal.int 1)) =
      AVal.int (if peak_mw ≥ 3000 then 0 else if peak_mw ≤ 1000 then 1000 else (3000 - peak_mw) / 2) := by
    simp only [aFxGe, aFxLe, aFxSub, aFxShr, h_fix_p, h_fix_3000, h_fix_1000, h_fix_1,
               Bool.and_self, ↓reduceIte, truth_of_aBool, decide_eq_true_eq]
    by_cases h1 : peak_mw >= 3000; . simp only [h1, reduceIte]
    · by_cases h2 : peak_mw ≤ 1000
      . simp only [h1, h2, reduceIte]
      · have hsub : aFxSubInt 3000 peak_mw = 3000 - peak_mw := by
          unfold aFxSubInt; rw [fxWrap_small 3000 (by omega) (by omega), fxWrap_small peak_mw hp.1 hp.2]
          exact fxWrap_small (3000 - peak_mw) (by omega) (by omega)
        have hfix_sub : aIsFix (3000 - peak_mw) = true := isFix_small (3000 - peak_mw) (by omega) (by omega)
        have hshr : aFxShrInt (3000 - peak_mw) 1 = (3000 - peak_mw) / 2 :=
          fxShr1_small (3000 - peak_mw) (by omega) (by omega)
        simp only [h1, h2, reduceIte, hsub, hfix_sub, Bool.and_self, hshr]
  let td : Int := if temp_c >= 85 then 0 else if temp_c <= 55 then 1000 else (85 - temp_c) * 33
  let pd : Int := if peak_mw >= 3000 then 0 else if peak_mw <= 1000 then 1000 else (3000 - peak_mw) / 2
  have htd_rng : 0 ≤ td ∧ td ≤ 1000 := by
    dsimp only [td]; split; (. omega); . split <;> omega
  have hpd_rng : 0 ≤ pd ∧ pd ≤ 1000 := by
    dsimp only [pd]; split; (. omega); . split <;> omega
  have hfix_td : aIsFix td = true := isFix_small td (by omega) (by omega)
  have hfix_pd : aIsFix pd = true := isFix_small pd (by omega) (by omega)
  unfold PowerBudgetExtracted.power_duty_limit dutySpec; dsimp only; rw [h_in_t, h_in_p]; simp only [aGuard, reduceIte]
  rw [h_t_eval, h_p_eval]
  change (aRet61 (if aTruth (aFxLt (AVal.int td) (AVal.int pd)) = true then AVal.int td else AVal.int pd)) =
         AVal.int (if td < pd then td else pd)
  simp only [aFxLt, hfix_td, hfix_pd, Bool.and_self, reduceIte, truth_of_aBool, decide_eq_true_eq]
  by_cases hlt : td < pd; . simp only [hlt, reduceIte, aRet61, in61_small td (by omega) (by omega)]
  . simp only [hlt, reduceIte, aRet61, in61_small pd (by omega) (by omega)]

/-- 10. Universal safety & 2D monotonicity of extracted `power-duty-limit` across the ENTIRE
        61-bit signed fixnum domain (`-(2^60) ≤ temp_c, peak_mw < 2^60`):
        (a) hard fail-safe `0` cutoff whenever `temp_c ≥ 85` or `peak_mw ≥ 3000`,
        (b) output always in `[0, 1000]` with zero guard/overflow errors,
        (c) monotonically non-increasing in both temperature and peak power. -/
theorem extracted_power_duty_universal_safety_and_monotone :
    (∀ temp_c peak_mw : Int,
      -(2 ^ 60) ≤ temp_c → temp_c < 2 ^ 60 → -(2 ^ 60) ≤ peak_mw → peak_mw < 2 ^ 60 →
      (temp_c ≥ 85 ∨ peak_mw ≥ 3000) →
      PowerBudgetExtracted.power_duty_limit (AVal.int temp_c) (AVal.int peak_mw) = AVal.int 0) ∧
    (∀ temp_c peak_mw : Int,
      -(2 ^ 60) ≤ temp_c → temp_c < 2 ^ 60 → -(2 ^ 60) ≤ peak_mw → peak_mw < 2 ^ 60 →
      ∃ d : Int, PowerBudgetExtracted.power_duty_limit (AVal.int temp_c) (AVal.int peak_mw) = AVal.int d ∧
        0 ≤ d ∧ d ≤ 1000) ∧
    (∀ t1 t2 p1 p2 : Int,
      -(2 ^ 60) ≤ t1 → t1 ≤ t2 → t2 < 2 ^ 60 →
      -(2 ^ 60) ≤ p1 → p1 ≤ p2 → p2 < 2 ^ 60 →
      ∃ d1 d2 : Int,
        PowerBudgetExtracted.power_duty_limit (AVal.int t1) (AVal.int p1) = AVal.int d1 ∧
        PowerBudgetExtracted.power_duty_limit (AVal.int t2) (AVal.int p2) = AVal.int d2 ∧
        d2 ≤ d1) := by
  refine .intro ?_ (.intro ?_ ?_)
  · intro t p ht1 ht2 hp1 hp2 hcut
    rw [power_duty_limit_eq_spec t p (.intro ht1 ht2) (.intro hp1 hp2)]; unfold dutySpec; dsimp only
    rcases hcut with ht85 | hp3000
    · have htd : (if t ≥ 85 then (0 : Int) else if t ≤ 55 then 1000 else (85 - t) * 33) = 0 := by simp [ht85]
      have hpd0 : 0 ≤ (if p ≥ 3000 then (0 : Int) else if p ≤ 1000 then 1000 else (3000 - p) / 2) := by
        split; (. omega); . split <;> omega
      rw [htd]; split; (. rfl); . congr 1; omega
    · have hpd : (if p ≥ 3000 then (0 : Int) else if p ≤ 1000 then 1000 else (3000 - p) / 2) = 0 := by simp [hp3000]
      let td : Int := if t >= 85 then 0 else if t <= 55 then 1000 else (85 - t) * 33
      have htd0 : 0 ≤ td := by
        dsimp only [td]; split; (. omega); . split <;> omega
      rw [hpd]; change AVal.int (if td < 0 then td else 0) = AVal.int 0; have hnotlt : Not (td < 0) := by omega
      simp only [hnotlt, reduceIte]
  · intro t p ht1 ht2 hp1 hp2
    refine .intro (dutySpec t p) (.intro (power_duty_limit_eq_spec t p (.intro ht1 ht2) (.intro hp1 hp2)) ?_)
    unfold dutySpec; dsimp only
    have htd : 0 ≤ (if t ≥ 85 then (0 : Int) else if t ≤ 55 then 1000 else (85 - t) * 33) ∧
               (if t ≥ 85 then (0 : Int) else if t ≤ 55 then 1000 else (85 - t) * 33) ≤ 1000 := by
      split; (. omega); . split <;> omega
    have hpd : 0 ≤ (if p ≥ 3000 then (0 : Int) else if p ≤ 1000 then 1000 else (3000 - p) / 2) ∧
               (if p ≥ 3000 then (0 : Int) else if p ≤ 1000 then 1000 else (3000 - p) / 2) ≤ 1000 := by
      split; (. omega); . split <;> omega
    split <;> omega
  · intro t1 t2 p1 p2 ht1 htle ht2 hp1 hple hp2
    refine ⟨dutySpec t1 p1, dutySpec t2 p2,
            power_duty_limit_eq_spec t1 p1 ⟨ht1, by omega⟩ ⟨hp1, by omega⟩,
            power_duty_limit_eq_spec t2 p2 ⟨by omega, ht2⟩ ⟨by omega, hp2⟩, ?_⟩
    unfold dutySpec; dsimp only
    have ht_mono :
        (if t2 ≥ 85 then (0 : Int) else if t2 ≤ 55 then 1000 else (85 - t2) * 33) ≤
        (if t1 ≥ 85 then (0 : Int) else if t1 ≤ 55 then 1000 else (85 - t1) * 33) := by
      by_cases h1 : t1 ≥ 85 <;> by_cases h2 : t2 ≥ 85 <;>
      by_cases l1 : t1 ≤ 55 <;> by_cases l2 : t2 ≤ 55 <;> simp [h1, h2, l1, l2] <;> omega
    have hp_mono :
        (if p2 ≥ 3000 then (0 : Int) else if p2 ≤ 1000 then 1000 else (3000 - p2) / 2) ≤
        (if p1 ≥ 3000 then (0 : Int) else if p1 ≤ 1000 then 1000 else (3000 - p1) / 2) := by
      by_cases h1 : p1 >= 3000 <;> by_cases h2 : p2 >= 3000 <;>
      by_cases l1 : p1 <= 1000 <;> by_cases l2 : p2 <= 1000 <;> simp [h1, h2, l1, l2] <;> omega
    split <;> split <;> omega

/-- 11. Extracted `power-budget-admit` is universally sound AND complete (`= 1 ↔ 0 ≤ used ∧ 0 ≤ req ∧ 0 ≤ cap ∧ used + req ≤ cap`)
        with zero overflow across the ENTIRE 61-bit signed fixnum domain. -/
theorem extracted_power_budget_admit_iff
    (used req cap : Int)
    (hu : -(2 ^ 60) ≤ used ∧ used < 2 ^ 60)
    (hr : -(2 ^ 60) ≤ req ∧ req < 2 ^ 60)
    (hc : -(2 ^ 60) ≤ cap ∧ cap < 2 ^ 60) :
    PowerBudgetExtracted.power_budget_admit_typed used req cap = 1 ↔
      0 ≤ used ∧ 0 ≤ req ∧ 0 ≤ cap ∧ used + req ≤ cap := by
  have h0 : aFxWrap 0 = 0 := fxWrap_small 0 (by omega) (by omega)
  have huw : aFxWrap used = used := fxWrap_small used hu.1 hu.2
  have hrw : aFxWrap req = req := fxWrap_small req hr.1 hr.2; have hcw : aFxWrap cap = cap := fxWrap_small cap hc.1 hc.2
  unfold PowerBudgetExtracted.power_budget_admit_typed aFxSubInt; simp only [h0, huw, hrw, hcw]; constructor
  · intro hadmit
    split at hadmit
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hdiff : aFxWrap (cap - used) = cap - used := fxWrap_small (cap - used) (by omega) (by omega)
      rw [hdiff, hdiff] at h; omega
    . omega
  · intro ⟨h1, h2, h3, h4⟩
    have hdiff : aFxWrap (cap - used) = cap - used := fxWrap_small (cap - used) (by omega) (by omega); rw [hdiff, hdiff]
    have hcond : (((((decide (used ≥ 0) && decide (req ≥ 0)) && decide (cap ≥ 0)) &&
                     decide (used ≤ cap)) && decide (req ≤ cap - used)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hcond, reduceDIte]

/-- 12. Extracted `power-ewma-step` always outputs a bounded milliwatt reading in `[0, 10000]`
        for EVERY 61-bit input pair `(prev_mw, cur_mw)`. -/
theorem extracted_power_ewma_preserves_bounds
    (prev cur : Int)
    (hp : -(2 ^ 60) ≤ prev ∧ prev < 2 ^ 60)
    (hc : -(2 ^ 60) ≤ cur ∧ cur < 2 ^ 60) :
    0 ≤ PowerBudgetExtracted.power_ewma_step_typed prev cur ∧
    PowerBudgetExtracted.power_ewma_step_typed prev cur ≤ 10000 := by
  have hclamp : ∀ x : Int, -(2 ^ 60) ≤ x → x < 2 ^ 60 →
      0 ≤ PowerBudgetExtracted.power_clamp_typed x 0 10000 ∧
      PowerBudgetExtracted.power_clamp_typed x 0 10000 ≤ 10000 := by
    intro x hx1 hx2
    simp only [PowerBudgetExtracted.power_clamp_typed,
      fxWrap_small x hx1 hx2, fxWrap_small 0 (by omega) (by omega), fxWrap_small 10000 (by omega) (by omega)]
    split; (. omega); . split <;> omega
  obtain ⟨hp0, hp1⟩ := hclamp prev hp.1 hp.2
  obtain ⟨hc0, hc1⟩ := hclamp cur hc.1 hc.2
  simp only [PowerBudgetExtracted.power_ewma_step_typed]; let p := PowerBudgetExtracted.power_clamp_typed prev 0 10000
  let c := PowerBudgetExtracted.power_clamp_typed cur 0 10000
  have hmul : aFxMulInt p 7 = p * 7 := by
    unfold aFxMulInt; rw [fxWrap_small p (by omega) (by omega), fxWrap_small 7 (by omega) (by omega)]
    exact fxWrap_small (p * 7) (by omega) (by omega)
  have hadd : aFxAddInt (p * 7) c = p * 7 + c := by
    unfold aFxAddInt; rw [fxWrap_small (p * 7) (by omega) (by omega), fxWrap_small c (by omega) (by omega)]
    exact fxWrap_small (p * 7 + c) (by omega) (by omega)
  have hshr : aFxShrInt (p * 7 + c) 3 = (p * 7 + c) / 8 := fxShr3_small (p * 7 + c) (by omega) (by omega)
  change 0 <= aFxShrInt (aFxAddInt (aFxMulInt p 7) c) 3 /\ aFxShrInt (aFxAddInt (aFxMulInt p 7) c) 3 <= 10000
  rw [hmul, hadd, hshr]; omega

/-- 13. Extracted `dsp-clamp` (from `examples/wasm_embedded/dsp_signal.aln`) universally keeps outputs
        within `[lo, hi]` and is idempotent across the ENTIRE 61-bit signed fixnum domain. -/
theorem extracted_dsp_clamp_bounds_and_idempotent
    (v lo hi : Int)
    (hv : -(2 ^ 60) ≤ v ∧ v < 2 ^ 60)
    (hlo : -(2 ^ 60) ≤ lo ∧ lo < 2 ^ 60)
    (hhi : -(2 ^ 60) ≤ hi ∧ hi < 2 ^ 60)
    (hord : lo ≤ hi) :
    (lo ≤ DspSignalExtracted.dsp_clamp_typed v lo hi ∧
     DspSignalExtracted.dsp_clamp_typed v lo hi ≤ hi) ∧
    DspSignalExtracted.dsp_clamp_typed (DspSignalExtracted.dsp_clamp_typed v lo hi) lo hi =
      DspSignalExtracted.dsp_clamp_typed v lo hi := by
  have hvw : aFxWrap v = v := fxWrap_small v hv.1 hv.2; have hlow : aFxWrap lo = lo := fxWrap_small lo hlo.1 hlo.2
  have hhiw : aFxWrap hi = hi := fxWrap_small hi hhi.1 hhi.2
  have hbnd : lo ≤ DspSignalExtracted.dsp_clamp_typed v lo hi ∧
              DspSignalExtracted.dsp_clamp_typed v lo hi ≤ hi := by
    simp only [DspSignalExtracted.dsp_clamp_typed, hvw, hlow, hhiw]; split; (. omega); . split <;> omega
  refine .intro hbnd ?_; let y := DspSignalExtracted.dsp_clamp_typed v lo hi
  have hyw : aFxWrap y = y := fxWrap_small y (by omega) (by omega)
  change DspSignalExtracted.dsp_clamp_typed y lo hi = y; simp only [DspSignalExtracted.dsp_clamp_typed, hyw, hlow, hhiw]
  have hnlt : Not (y < lo) := by omega
  have hngt : Not (y > hi) := by omega
  simp [hnlt, hngt]

/-- 14. Extracted `dsp-ema-step` (from `examples/wasm_embedded/dsp_signal.aln`) preserves sensor
        interval bounds `[lo, hi]` without overshoot and is monotonically non-decreasing in both
        `prev` and `cur` across all `[-2^56, 2^56]` fixed-point Q0 samples. -/
theorem extracted_dsp_ema_preserves_bounds_and_monotone :
    (∀ lo hi prev cur : Int,
      -(2 ^ 56) ≤ lo → lo ≤ prev → prev ≤ hi → lo ≤ cur → cur ≤ hi → hi ≤ 2 ^ 56 →
      lo ≤ DspSignalExtracted.dsp_ema_step_typed prev cur ∧
      DspSignalExtracted.dsp_ema_step_typed prev cur ≤ hi) ∧
    (∀ p1 p2 c1 c2 : Int,
      -(2 ^ 56) ≤ p1 → p1 ≤ p2 → p2 ≤ 2 ^ 56 →
      -(2 ^ 56) ≤ c1 → c1 ≤ c2 → c2 ≤ 2 ^ 56 →
      DspSignalExtracted.dsp_ema_step_typed p1 c1 ≤ DspSignalExtracted.dsp_ema_step_typed p2 c2) := by
  have heval : ∀ p c : Int, -(2 ^ 56) ≤ p → p ≤ 2 ^ 56 → -(2 ^ 56) ≤ c → c ≤ 2 ^ 56 →
      DspSignalExtracted.dsp_ema_step_typed p c = (p * 7 + c) / 8 := by
    intro p c hp1 hp2 hc1 hc2; simp only [DspSignalExtracted.dsp_ema_step_typed]
    have hmul : aFxMulInt p 7 = p * 7 := by
      unfold aFxMulInt; rw [fxWrap_small p (by omega) (by omega), fxWrap_small 7 (by omega) (by omega)]
      exact fxWrap_small (p * 7) (by omega) (by omega)
    have hadd : aFxAddInt (p * 7) c = p * 7 + c := by
      unfold aFxAddInt; rw [fxWrap_small (p * 7) (by omega) (by omega), fxWrap_small c (by omega) (by omega)]
      exact fxWrap_small (p * 7 + c) (by omega) (by omega)
    have hshr : aFxShrInt (p * 7 + c) 3 = (p * 7 + c) / 8 := fxShr3_small (p * 7 + c) (by omega) (by omega)
    rw [hmul, hadd, hshr]
  refine .intro ?_ ?_
  . intro lo hi prev cur h1 h2 h3 h4 h5 h6; rw [heval prev cur (by omega) (by omega) (by omega) (by omega)]; omega
  . intro p1 p2 c1 c2 hp1 hple hp2 hc1 hcle hc2; rw [heval p1 c1 hp1 (by omega) hc1 (by omega),
      heval p2 c2 (by omega) hp2 (by omega) hc2]; omega

/-- Helper: `aFxXorInt (Int.ofNat u) (Int.ofNat v) = Int.ofNat (u ^^^ v)` for `u, v < 2^32`. -/
private theorem fxXor_u32 (u v : Nat) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    aFxXorInt (Int.ofNat u) (Int.ofNat v) = Int.ofNat (u ^^^ v) := by
  unfold aFxXorInt; have hlt : u ^^^ v < 2 ^ 32 := Nat.xor_lt_two_pow hu hv
  rw [emod_ofNat_small u (by omega), emod_ofNat_small v (by omega)]; exact fxWrap_ofNat (u ^^^ v) (by omega)

/-- Helper: `aFxShlInt 1 (Int.ofNat s) = Int.ofNat (1 <<< s)` for `s < 32`. -/
private theorem fxShl_one_u32 (s : Nat) (hs : s < 32) :
    aFxShlInt 1 (Int.ofNat s) = Int.ofNat (1 <<< s) := by
  unfold aFxShlInt
  have hlt : 1 <<< s < 2 ^ 32 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hs
  have h1 : (1 : Int) = Int.ofNat 1 := rfl
  rw [h1, fxWrap_ofNat s (by omega), emod64_ofNat s (by omega), emod_ofNat_small 1 (by omega)]
  exact fxWrap_ofNat (1 <<< s) (by omega)

/-- Helper: closed-form `Nat` CRC-8/SMBUS single-bit step matching `Crc8FrameExtracted.crc8_bit_typed`. -/
private def crc8BitNat (x : Nat) : Nat :=
  ((x <<< 1) &&& 255) ^^^ (if x.testBit 7 then 7 else 0)

private theorem crc8BitNat_lt256 (x : Nat) : crc8BitNat x < 256 := by
  unfold crc8BitNat; have h1 : (x <<< 1) &&& 255 < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h2 : (if x.testBit 7 then 7 else 0) < 256 := by split <;> omega
  exact Nat.xor_lt_two_pow (n := 8) h1 h2

private theorem crc8_bit_eq_nat (x : Nat) (hx : x < 256) :
    Crc8FrameExtracted.crc8_bit_typed (Int.ofNat x) = Int.ofNat (crc8BitNat x) := by
  have h : checkBound 8 256 (fun k =>
      Crc8FrameExtracted.crc8_bit_typed (Int.ofNat k) == Int.ofNat (crc8BitNat k)) = true := by
    decide
  simpa [beq_iff_eq] using checkBound_imp 8 256 (by omega) _ h x hx

/-- Helper: GF(2) linearity of `crc8BitNat`. -/
private theorem crc8BitNat_xor (x y : Nat) :
    crc8BitNat (x ^^^ y) = crc8BitNat x ^^^ crc8BitNat y := by
  unfold crc8BitNat; apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
  have hif : (if (x.testBit 7 ^^ y.testBit 7) = true then (7 : Nat) else 0).testBit k =
             ((if x.testBit 7 = true then (7 : Nat) else 0).testBit k ^^
              (if y.testBit 7 = true then (7 : Nat) else 0).testBit k) := by
    cases hx7 : x.testBit 7 <;> cases hy7 : y.testBit 7 <;> simp
  rw [hif]; by_cases hk : 1 <= k
  · simp only [hk, decide_true, Bool.true_and]
    cases (x.testBit (k - 1)) <;> cases (y.testBit (k - 1)) <;> cases ((255 : Nat).testBit k) <;>
    cases ((if x.testBit 7 = true then (7 : Nat) else 0).testBit k) <;>
    cases ((if y.testBit 7 = true then (7 : Nat) else 0).testBit k) <;> rfl
  . simp only [hk, decide_false, Bool.false_and, Bool.false_xor]

/-- Helper: 8-bit `Nat` CRC-8/SMBUS byte update. -/
private def crc8ByteNat (crc b : Nat) : Nat :=
  Nat.repeat crc8BitNat 8 ((crc &&& 255) ^^^ (b &&& 255))

private theorem crc8ByteNat_lt256 (crc b : Nat) : crc8ByteNat crc b < 256 := by
  unfold crc8ByteNat; exact crc8BitNat_lt256 _

private theorem crc8_bit_repeat_xor :
    ∀ (m x y : Nat),
      Nat.repeat crc8BitNat m (x ^^^ y) = Nat.repeat crc8BitNat m x ^^^ Nat.repeat crc8BitNat m y
  | 0, _, _ => rfl
  | m + 1, x, y => by
      simp only [Nat.repeat]
      rw [crc8_bit_repeat_xor m x y, crc8BitNat_xor]

private theorem crc8ByteNat_xor (c1 c2 b1 b2 : Nat) :
    crc8ByteNat (c1 ^^^ c2) (b1 ^^^ b2) = crc8ByteNat c1 b1 ^^^ crc8ByteNat c2 b2 := by
  unfold crc8ByteNat
  have harg : (((c1 ^^^ c2) &&& 255) ^^^ ((b1 ^^^ b2) &&& 255)) =
              (((c1 &&& 255) ^^^ (b1 &&& 255)) ^^^ ((c2 &&& 255) ^^^ (b2 &&& 255))) := by
    apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor, Nat.testBit_and]
    cases c1.testBit k <;> cases c2.testBit k <;> cases b1.testBit k <;> cases b2.testBit k <;>
    cases (255 : Nat).testBit k <;> rfl
  rw [harg, crc8_bit_repeat_xor]

private theorem crc8_byte_eq_nat (c b : Nat) (hc : c < 256) (hb : b < 256) :
    Crc8FrameExtracted.crc8_byte_typed (Int.ofNat c) (Int.ofNat b) = Int.ofNat (crc8ByteNat c b) := by
  have hcc : c &&& 255 = c := by
    apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]; by_cases hk : k < 8
    · have h255 : (255 : Nat).testBit k = true := by
        have h' : checkBound 3 8 (fun j => (255 : Nat).testBit j) = true := by decide
        exact checkBound_imp 3 8 (by omega) _ h' k hk
      simp [h255]
    . simp [byte_testBit_ge8 c k hc (by omega)]
  have hbb : b &&& 255 = b := by
    apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]; by_cases hk : k < 8
    · have h255 : (255 : Nat).testBit k = true := by
        have h' : checkBound 3 8 (fun j => (255 : Nat).testBit j) = true := by decide
        exact checkBound_imp 3 8 (by omega) _ h' k hk
      simp [h255]
    . simp [byte_testBit_ge8 b k hb (by omega)]
  have h0 : aFxAndInt (Int.ofNat c) 255 = Int.ofNat c := by rw [fxAnd_u32_255 c (by omega), hcc]
  have h1 : aFxAndInt (Int.ofNat b) 255 = Int.ofNat b := by rw [fxAnd_u32_255 b (by omega), hbb]
  obtain ⟨hxor, hlt0⟩ := fxXor_lt256 c b hc hb
  simp only [Crc8FrameExtracted.crc8_byte_typed, h0, h1, hxor]; unfold crc8ByteNat; rw [hcc, hbb]
  simp only [Nat.repeat]
  rw [crc8_bit_eq_nat _ hlt0, crc8_bit_eq_nat _ (crc8BitNat_lt256 _), crc8_bit_eq_nat _ (crc8BitNat_lt256 _),
      crc8_bit_eq_nat _ (crc8BitNat_lt256 _), crc8_bit_eq_nat _ (crc8BitNat_lt256 _),
      crc8_bit_eq_nat _ (crc8BitNat_lt256 _), crc8_bit_eq_nat _ (crc8BitNat_lt256 _),
      crc8_bit_eq_nat _ (crc8BitNat_lt256 _)]

/-- Helper: 3-byte header CRC-8/SMBUS in `Nat`. -/
private def crc8Hdr24Nat (b0 b1 b2 : Nat) : Nat :=
  crc8ByteNat (crc8ByteNat (crc8ByteNat 0 b0) b1) b2

private theorem crc8Hdr24Nat_xor (b0 b1 b2 d0 d1 d2 : Nat) :
    crc8Hdr24Nat (b0 ^^^ d0) (b1 ^^^ d1) (b2 ^^^ d2) =
      crc8Hdr24Nat b0 b1 b2 ^^^ crc8Hdr24Nat d0 d1 d2 := by
  unfold crc8Hdr24Nat
  have h0 : crc8ByteNat (0 ^^^ 0) (b0 ^^^ d0) = crc8ByteNat 0 b0 ^^^ crc8ByteNat 0 d0 := crc8ByteNat_xor 0 0 b0 d0
  have hz : (0 ^^^ 0 : Nat) = 0 := rfl; rw [hz] at h0; rw [h0, crc8ByteNat_xor, crc8ByteNat_xor]

private theorem crc8_hdr24_eq_nat (b0 b1 b2 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) :
    Crc8FrameExtracted.crc8_hdr24_typed (Int.ofNat b0) (Int.ofNat b1) (Int.ofNat b2) =
      Int.ofNat (crc8Hdr24Nat b0 b1 b2) := by
  unfold Crc8FrameExtracted.crc8_hdr24_typed crc8Hdr24Nat; have hz : (0 : Int) = Int.ofNat 0 := rfl
  rw [hz, crc8_byte_eq_nat 0 b0 (by omega) h0, crc8_byte_eq_nat _ b1 (crc8ByteNat_lt256 _ _) h1,
      crc8_byte_eq_nat _ b2 (crc8ByteNat_lt256 _ _) h2]

private theorem pack4_nat_eq (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    aFxOrInt (Int.ofNat b0) (aFxOrInt (aFxShlInt (Int.ofNat b1) 8)
      (aFxOrInt (aFxShlInt (Int.ofNat b2) 16) (aFxShlInt (Int.ofNat b3) 24))) =
    Int.ofNat (b0 ||| ((b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)))) := by
  have hb1 : b1 <<< 8 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have hb2 : b2 <<< 16 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have hb3 : b3 <<< 24 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have hb23 : (b2 <<< 16) ||| (b3 <<< 24) < 2 ^ 32 := Nat.or_lt_two_pow hb2 hb3
  have hb123 : (b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)) < 2 ^ 32 := Nat.or_lt_two_pow hb1 hb23
  have h8 : (8 : Int) = Int.ofNat 8 := rfl; have h16 : (16 : Int) = Int.ofNat 16 := rfl
  have h24 : (24 : Int) = Int.ofNat 24 := rfl
  rw [h8, h16, h24, fxShl_byte b1 8 h1 (by omega), fxShl_byte b2 16 h2 (by omega), fxShl_byte b3 24 h3 (by omega),
      fxOr_u32 _ _ hb2 hb3, fxOr_u32 _ _ hb1 hb23, fxOr_u32 _ _ (by omega) hb123]

private theorem testBit_one (n : Nat) : (1 : Nat).testBit n = decide (n = 0) := by
  cases n with
  | zero => rfl
  | succ m =>
    have hlt : 1 < 2 ^ (m + 1) :=
      Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem one_shl_lt256 (m : Nat) (hm : m < 8) : 1 <<< m < 256 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega : 1 < 2) hm

private theorem pack4_xor_bit (b0 b1 b2 b3 k : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (_h3 : b3 < 256) (hk : k < 32) :
    let w := b0 ||| ((b1 <<< 8) ||| ((b2 <<< 16) ||| (b3 <<< 24)))
    let d0 := if k < 8 then 1 <<< k else 0
    let d1 := if 8 ≤ k ∧ k < 16 then 1 <<< (k - 8) else 0
    let d2 := if 16 ≤ k ∧ k < 24 then 1 <<< (k - 16) else 0
    let d3 := if 24 ≤ k then 1 <<< (k - 24) else 0
    (w ^^^ (1 <<< k)) =
      (b0 ^^^ d0) ||| (((b1 ^^^ d1) <<< 8) ||| (((b2 ^^^ d2) <<< 16) ||| ((b3 ^^^ d3) <<< 24))) := by
  dsimp only; apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one]; by_cases hj8 : j < 8
  · have h_not8 : ¬ (8 ≤ j) := by omega
    have h_not16 : Not (16 <= j) := by omega
    have h_not24 : Not (24 <= j) := by omega
    by_cases hk8 : k < 8; . simp [h_not8, h_not16, h_not24, hk8, testBit_one]
    · have h_notk : ¬ (k ≤ j) := by omega
      simp [h_not8, h_not16, h_not24, hk8, h_notk]
  · by_cases hj16 : j < 16
    · have h_8 : 8 ≤ j := by omega
      have h_not16 : Not (16 <= j) := by omega
      have h_not24 : Not (24 <= j) := by omega
      have hb0j : b0.testBit j = false := byte_testBit_ge8 b0 j h0 h_8
      have hd0j : (if k < 8 then 1 <<< k else 0).testBit j = false := by
        split; (. rename_i hk8; exact byte_testBit_ge8 _ j (one_shl_lt256 k hk8) h_8); . simp
      by_cases hk16 : 8 <= k /\ k < 16
      · have hkj : decide (k ≤ j) = decide (k - 8 ≤ j - 8) := by
          by_cases h : k <= j <;> simp [h, show k - 8 <= j - 8 <-> k <= j by omega]
        have hsub : decide (j - k = 0) = decide (j - 8 - (k - 8) = 0) := by
          by_cases h : j - k = 0 <;> simp [h, show j - 8 - (k - 8) = 0 <-> j - k = 0 by omega]
        simp [h_8, h_not16, h_not24, hb0j, hd0j, hk16, testBit_one, hkj, hsub]
      · have hzero : (decide (k ≤ j) && decide (j - k = 0)) = false := by
          by_cases h1 : k <= j; (. simp [h1, show Not (j - k = 0) by omega]); . simp [h1]
        simp [h_8, h_not16, h_not24, hb0j, hd0j, hk16, hzero]
    · by_cases hj24 : j < 24
      · have h_8 : 8 ≤ j := by omega
        have h_16 : 16 <= j := by omega
        have h_not24 : Not (24 <= j) := by omega
        have hb0j : b0.testBit j = false := byte_testBit_ge8 b0 j h0 h_8
        have hb1j : b1.testBit (j - 8) = false := byte_testBit_ge8 b1 (j - 8) h1 (by omega)
        have hd0j : (if k < 8 then 1 <<< k else 0).testBit j = false := by
          split; (. rename_i hk8; exact byte_testBit_ge8 _ j (one_shl_lt256 k hk8) h_8); . simp
        have hd1j : (if 8 ≤ k ∧ k < 16 then 1 <<< (k - 8) else 0).testBit (j - 8) = false := by
          split; . rename_i hk16; exact byte_testBit_ge8 _ (j - 8) (one_shl_lt256 (k - 8) (by omega)) (by omega)
          . simp
        by_cases hk24 : 16 <= k /\ k < 24
        · have hkj : decide (k ≤ j) = decide (k - 16 ≤ j - 16) := by
            by_cases h : k <= j <;> simp [h, show k - 16 <= j - 16 <-> k <= j by omega]
          have hsub : decide (j - k = 0) = decide (j - 16 - (k - 16) = 0) := by
            by_cases h : j - k = 0 <;> simp [h, show j - 16 - (k - 16) = 0 <-> j - k = 0 by omega]
          simp [h_8, h_16, h_not24, hb0j, hb1j, hd0j, hd1j, hk24, testBit_one, hkj, hsub]
        · have hzero : (decide (k ≤ j) && decide (j - k = 0)) = false := by
            by_cases h1 : k <= j; (. simp [h1, show Not (j - k = 0) by omega]); . simp [h1]
          simp [h_8, h_16, h_not24, hb0j, hb1j, hd0j, hd1j, hk24, hzero]
      · have h_8 : 8 ≤ j := by omega
        have h_16 : 16 <= j := by omega
        have h_24 : 24 <= j := by omega
        have hb0j : b0.testBit j = false := byte_testBit_ge8 b0 j h0 h_8
        have hb1j : b1.testBit (j - 8) = false := byte_testBit_ge8 b1 (j - 8) h1 (by omega)
        have hb2j : b2.testBit (j - 16) = false := byte_testBit_ge8 b2 (j - 16) h2 (by omega)
        have hd0j : (if k < 8 then 1 <<< k else 0).testBit j = false := by
          split; (. rename_i hk8; exact byte_testBit_ge8 _ j (one_shl_lt256 k hk8) h_8); . simp
        have hd1j : (if 8 ≤ k ∧ k < 16 then 1 <<< (k - 8) else 0).testBit (j - 8) = false := by
          split; . rename_i hk16; exact byte_testBit_ge8 _ (j - 8) (one_shl_lt256 (k - 8) (by omega)) (by omega)
          . simp
        have hd2j : (if 16 ≤ k ∧ k < 24 then 1 <<< (k - 16) else 0).testBit (j - 16) = false := by
          split; . rename_i hk24; exact byte_testBit_ge8 _ (j - 16) (one_shl_lt256 (k - 16) (by omega)) (by omega)
          . simp
        by_cases hk32 : 24 <= k
        · have hkj : decide (k ≤ j) = decide (k - 24 ≤ j - 24) := by
            by_cases h : k <= j <;> simp [h, show k - 24 <= j - 24 <-> k <= j by omega]
          have hsub : decide (j - k = 0) = decide (j - 24 - (k - 24) = 0) := by
            by_cases h : j - k = 0 <;> simp [h, show j - 24 - (k - 24) = 0 <-> j - k = 0 by omega]
          simp [h_8, h_16, h_24, hb0j, hb1j, hb2j, hd0j, hd1j, hd2j, hk32, testBit_one, hkj, hsub]
        · have hzero : (decide (k ≤ j) && decide (j - k = 0)) = false := by
            by_cases h1 : k <= j; (. simp [h1, show Not (j - k = 0) by omega]); . simp [h1]
          simp [h_8, h_16, h_24, hb0j, hb1j, hb2j, hd0j, hd1j, hd2j, hk32, hzero]

/-- Helper: `x ^^^ y = x → y = 0`. -/
private theorem nat_xor_self_eq_zero (x y : Nat) (h : x ^^^ y = x) : y = 0 := by
  apply Nat.eq_of_testBit_eq; intro k; have hk := congrArg (fun n => n.testBit k) h; simp only [Nat.testBit_xor] at hk
  rw [Nat.zero_testBit]; cases hx : x.testBit k <;> cases hy : y.testBit k <;> simp [hx, hy] at hk |-

/-- 15. Extracted anti-replay sliding window in-window soundness & completeness:
        for EVERY `0 ≤ seq ≤ hw < 2^60` within the 32-slot window (`hw - seq ≤ 31`)
        and EVERY 32-bit seen bitmap `0 ≤ mask < 2^32`, `replay-window-accept` returns `1`
        iff bit `(hw - seq)` of `mask` is clear (`false`), unconditionally rejecting every
        duplicate packet whose bit is set (`testBit = true` -> `0`). -/
theorem extracted_replay_in_window_iff
    (hw mask seq : Int)
    (hhw : 0 ≤ hw ∧ hw < 2 ^ 60)
    (hseq : 0 ≤ seq ∧ seq ≤ hw)
    (hwin : hw - seq ≤ 31)
    (hmask : 0 ≤ mask ∧ mask < 2 ^ 32) :
    Crc8FrameExtracted.replay_window_accept_typed hw mask seq = 1 ↔
      mask.toNat.testBit (hw - seq).toNat = false := by
  have h0 : aFxWrap 0 = 0 := fxWrap_small 0 (by omega) (by omega)
  have h31 : aFxWrap 31 = 31 := fxWrap_small 31 (by omega) (by omega)
  have hhw' : aFxWrap hw = hw := fxWrap_small hw (by omega) hhw.2
  have hseq' : aFxWrap seq = seq := fxWrap_small seq (by omega) (by omega)
  have hneg_f : (decide (hw < 0) || decide (seq < 0)) = false := by
    simp [show Not (hw < 0) by omega, show Not (seq < 0) by omega]
  have hnotgt : Not (seq > hw) := by omega
  have hsub : aFxSubInt hw seq = hw - seq := by
    unfold aFxSubInt; rw [hhw', hseq']; exact fxWrap_small (hw - seq) (by omega) (by omega)
  have hdiff : aFxWrap (hw - seq) = hw - seq := fxWrap_small (hw - seq) (by omega) (by omega)
  have hnotstale : Not (hw - seq > 31) := by omega
  have hm_eq : mask = Int.ofNat mask.toNat := (Int.toNat_of_nonneg hmask.1).symm
  have hd_eq : hw - seq = Int.ofNat (hw - seq).toNat := (Int.toNat_of_nonneg (by omega : 0 <= hw - seq)).symm
  have hm_lt : mask.toNat < 2 ^ 32 := by omega
  have hd_le : (hw - seq).toNat <= 31 := by omega
  have hshr : aFxShrInt mask (hw - seq) = Int.ofNat (mask.toNat >>> (hw - seq).toNat) := by
    rw [hm_eq, hd_eq]; exact fxShr_u32 mask.toNat (hw - seq).toNat hm_lt hd_le
  have hand : aFxAndInt (Int.ofNat (mask.toNat >>> (hw - seq).toNat)) 1 =
              Int.ofNat ((mask.toNat >>> (hw - seq).toNat) &&& 1) := by
    unfold aFxAndInt; have h1m : (Int.emod (1 : Int) aFxModVal).toNat = 1 := by decide
    have hlt_s : mask.toNat >>> (hw - seq).toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hm_lt
    have hlt_a : ((mask.toNat >>> (hw - seq).toNat) &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    rw [emod_ofNat_small _ (by omega), h1m]; exact fxWrap_ofNat _ (Nat.lt_trans hlt_a (by decide))
  have hbit_eq : ((mask.toNat >>> (hw - seq).toNat) &&& 1) =
                 (if mask.toNat.testBit (hw - seq).toNat then 1 else 0) := by
    rw [Nat.and_one_is_mod]
    have htb0 : (mask.toNat >>> (hw - seq).toNat).testBit 0 = mask.toNat.testBit (hw - seq).toNat := by
      rw [Nat.testBit_shiftRight, Nat.add_zero]
    rw [<- htb0, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (mask.toNat >>> (hw - seq).toNat) with hmod | hmod <;> simp [hmod]
  have h0w : aFxWrap (Int.ofNat 0) = 0 := by decide
  have h1w : aFxWrap (Int.ofNat 1) = 1 := by decide
  unfold Crc8FrameExtracted.replay_window_accept_typed
  simp only [h0, h31, hhw', hseq', hneg_f, Bool.false_eq_true, ↓reduceDIte, hnotgt, hsub, hdiff, hnotstale, hshr, hand, hbit_eq]
  cases htb : mask.toNat.testBit (hw - seq).toNat; . simp only [Bool.false_eq_true, reduceIte, h0w, reduceDIte]
  · simp only [↓reduceIte, h1w, show ¬ ((1 : Int) = 0) by omega, ↓reduceDIte,
               show ¬ ((0 : Int) = 1) by omega, Bool.true_eq_false]

/-- 16. Universal frame-level single-bit corruption detection: for EVERY `(msg_type, seq, plen)`
        across all `2^24` headers and EVERY single-bit flip `k ∈ [0, 31]`, corrupting bit `k`
        of `frame-pack-hdr` is unconditionally rejected (`= 0`) by `frame-verify-hdr`. -/
theorem extracted_frame_hdr_detects_any_single_bit_flip
    (mt seq plen : Int) (k : Fin 32) :
    Crc8FrameExtracted.frame_verify_hdr_typed
      (aFxXorInt (Crc8FrameExtracted.frame_pack_hdr_typed mt seq plen)
                 (aFxShlInt 1 (Int.ofNat k.val))) = 0 := by
  obtain ⟨n0, hn0, eq0⟩ := fxAnd_255_lt256 mt
  obtain ⟨n1, hn1, eq1⟩ := fxAnd_255_lt256 seq
  obtain ⟨n2, hn2, eq2⟩ := fxAnd_255_lt256 plen
  let nc := crc8Hdr24Nat n0 n1 n2; have hnc : nc < 256 := crc8ByteNat_lt256 _ _
  have eqc : Crc8FrameExtracted.crc8_hdr24_typed (Int.ofNat n0) (Int.ofNat n1) (Int.ofNat n2) = Int.ofNat nc :=
    crc8_hdr24_eq_nat n0 n1 n2 hn0 hn1 hn2
  have hpk : Crc8FrameExtracted.frame_pack_hdr_typed mt seq plen =
      Int.ofNat (n0 ||| ((n1 <<< 8) ||| ((n2 <<< 16) ||| (nc <<< 24)))) := by
    simp only [Crc8FrameExtracted.frame_pack_hdr_typed, eq0, eq1, eq2, eqc]
    exact pack4_nat_eq n0 n1 n2 nc hn0 hn1 hn2 hnc
  have hw_lt : (n0 ||| ((n1 <<< 8) ||| ((n2 <<< 16) ||| (nc <<< 24)))) < 2 ^ 32 := by
    have hb1 : n1 <<< 8 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
    have hb2 : n2 <<< 16 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
    have hb3 : nc <<< 24 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
    exact Nat.or_lt_two_pow (by omega) (Nat.or_lt_two_pow hb1 (Nat.or_lt_two_pow hb2 hb3))
  have hbit_lt : (1 <<< k.val) < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) k.isLt
  rw [hpk, fxShl_one_u32 k.val k.isLt, fxXor_u32 _ _ hw_lt hbit_lt]; let d0 := if k.val < 8 then 1 <<< k.val else 0
  let d1 := if 8 <= k.val /\ k.val < 16 then 1 <<< (k.val - 8) else 0
  let d2 := if 16 <= k.val /\ k.val < 24 then 1 <<< (k.val - 16) else 0
  let d3 := if 24 <= k.val then 1 <<< (k.val - 24) else 0
  have hd0 : d0 < 256 := by
    dsimp only [d0]; split; (. rename_i h; exact one_shl_lt256 k.val h); . omega
  have hd1 : d1 < 256 := by
    dsimp only [d1]; split; (. rename_i h; exact one_shl_lt256 (k.val - 8) (by omega)); . omega
  have hd2 : d2 < 256 := by
    dsimp only [d2]; split; (. rename_i h; exact one_shl_lt256 (k.val - 16) (by omega)); . omega
  have hd3 : d3 < 256 := by
    dsimp only [d3]; split; (. rename_i h; exact one_shl_lt256 (k.val - 24) (by have := k.isLt; omega)); . omega
  have hm0 : n0 ^^^ d0 < 256 := Nat.xor_lt_two_pow (n := 8) hn0 hd0
  have hm1 : n1 ^^^ d1 < 256 := Nat.xor_lt_two_pow (n := 8) hn1 hd1
  have hm2 : n2 ^^^ d2 < 256 := Nat.xor_lt_two_pow (n := 8) hn2 hd2
  have hm3 : nc ^^^ d3 < 256 := Nat.xor_lt_two_pow (n := 8) hnc hd3
  have hd_crc_lt : crc8Hdr24Nat d0 d1 d2 < 256 := crc8ByteNat_lt256 _ _
  have hnc_xor_lt : nc ^^^ crc8Hdr24Nat d0 d1 d2 < 256 := Nat.xor_lt_two_pow (n := 8) hnc hd_crc_lt
  have hflip := pack4_xor_bit n0 n1 n2 nc k.val hn0 hn1 hn2 hnc k.isLt; dsimp only at hflip
  rw [hflip, <- pack4_nat_eq (n0 ^^^ d0) (n1 ^^^ d1) (n2 ^^^ d2) (nc ^^^ d3) hm0 hm1 hm2 hm3]
  obtain ⟨u0, u1, u2, u3⟩ := pack4_unpack_bytes (n0 ^^^ d0) (n1 ^^^ d1) (n2 ^^^ d2) (nc ^^^ d3) hm0 hm1 hm2 hm3
  have hw_got : aFxWrap (Int.ofNat (nc ^^^ d3)) = Int.ofNat (nc ^^^ d3) :=
    fxWrap_ofNat (nc ^^^ d3) (Nat.lt_trans hm3 (by decide))
  have hw_want : aFxWrap (Int.ofNat (crc8Hdr24Nat n0 n1 n2 ^^^ crc8Hdr24Nat d0 d1 d2)) =
                 Int.ofNat (crc8Hdr24Nat n0 n1 n2 ^^^ crc8Hdr24Nat d0 d1 d2) :=
    fxWrap_ofNat _ (Nat.lt_trans hnc_xor_lt (by decide))
  simp only [Crc8FrameExtracted.frame_verify_hdr_typed, u0, u1, u2, u3,
             crc8_hdr24_eq_nat _ _ _ hm0 hm1 hm2, crc8Hdr24Nat_xor, hw_got, hw_want]
  have hsynd : crc8Hdr24Nat d0 d1 d2 ≠ d3 := by
    have hchk : checkBound 5 32 (fun j =>
        let e0 := if j < 8 then 1 <<< j else 0
        let e1 := if 8 ≤ j ∧ j < 16 then 1 <<< (j - 8) else 0
        let e2 := if 16 ≤ j ∧ j < 24 then 1 <<< (j - 16) else 0
        let e3 := if 24 ≤ j then 1 <<< (j - 24) else 0
        crc8Hdr24Nat e0 e1 e2 != e3) = true := by
      decide
    have hj := checkBound_imp 5 32 (by omega) _ hchk k.val k.isLt; simpa [d0, d1, d2, d3, bne_iff_ne] using hj
  have hne : Int.ofNat (nc ^^^ d3) ≠ Int.ofNat (crc8Hdr24Nat n0 n1 n2 ^^^ crc8Hdr24Nat d0 d1 d2) := by
    intro heq; have hnat : nc ^^^ d3 = nc ^^^ crc8Hdr24Nat d0 d1 d2 := Int.ofNat.inj heq
    have hxz : nc ^^^ (d3 ^^^ crc8Hdr24Nat d0 d1 d2) = nc := by
      apply Nat.eq_of_testBit_eq; intro j; have hj := congrArg (fun n => n.testBit j) hnat
      simp only [Nat.testBit_xor] at hj |-
      cases h1 : nc.testBit j <;> cases h2 : d3.testBit j <;> cases h3 : (crc8Hdr24Nat d0 d1 d2).testBit j
      all_goals (simp only [h1, h2, h3] at hj; first | rfl | exact False.elim (Bool.noConfusion hj))
    have hz : d3 ^^^ crc8Hdr24Nat d0 d1 d2 = 0 := nat_xor_self_eq_zero nc _ hxz
    have heq2 : crc8Hdr24Nat d0 d1 d2 = d3 := by
      apply Nat.eq_of_testBit_eq; intro j; have hj := congrArg (fun n => n.testBit j) hz
      simp only [Nat.testBit_xor, Nat.zero_testBit] at hj
      cases h2 : d3.testBit j <;> cases h3 : (crc8Hdr24Nat d0 d1 d2).testBit j
      all_goals (simp only [h2, h3] at hj; first | rfl | exact False.elim (Bool.noConfusion hj))
    exact hsynd heq2
  simp only [hne, reduceDIte]

#print axioms extracted_interlock_matches_spec
#print axioms extracted_interlock_preserves_safe_inv
#print axioms extracted_interlock_fault_disarms
#print axioms extracted_interlock_thermal_trip_disarms
#print axioms extracted_interlock_consent_oneshot
#print axioms extracted_crc8_detects_any_byte_corruption
#print axioms extracted_frame_hdr_universal_roundtrip
#print axioms extracted_replay_rejects_stale_and_negative
#print axioms extracted_replay_accepts_strictly_fresh
#print axioms extracted_power_duty_universal_safety_and_monotone
#print axioms extracted_power_budget_admit_iff
#print axioms extracted_power_ewma_preserves_bounds
#print axioms extracted_dsp_clamp_bounds_and_idempotent
#print axioms extracted_dsp_ema_preserves_bounds_and_monotone
#print axioms extracted_replay_in_window_iff
#print axioms extracted_frame_hdr_detects_any_single_bit_flip

end EmbeddedKitProofs
