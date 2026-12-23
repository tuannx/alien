-- End-to-end Init-only Lean 4.36.0 functional correctness & bounds-safety proofs over
-- ExtractedRuntimeLeaves.lean:
--   1. rt_w1d_eq_bytes_raw (portable / AArch64 Typed Alien-S leaf; note: x86-64 dispatches to a
--      hand-assembled SSE2 fast path rt_w1x_eq_bytes, validated differentially rather than via Lean extraction)
--   2. rt_w1d_cmp_bytes (8-byte SWAR fast path + 4-byte/scalar tail)
--   3. rt_w1d_find_byte_raw (8-byte SWAR zero-lane loop + scalar byte tail)
--   4. rt_w1n_scan_dec_exp (ASCII decimal exponent scanner with 10^14 threshold freeze <= 10^15 + 9)
-- Zero sorry, zero sorryAx, zero bv_decide, zero native_decide, zero custom axioms.

import AlienSModel
import ExtractedRuntimeLeaves

namespace AlienRuntime.RuntimeLeavesProofs

open AlienSModel
open AlienRuntime.ExtractedLeaves

-- =============================================================================
-- Section 0: Core BitVec / Slice / Fuel / Little-Endian Bridge Helpers
-- =============================================================================

private theorem ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp only [h, ite_true]

private theorem ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp only [h, ite_false]

private theorem dite_pos {α : Type} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : c) :
    (dite c t e) = t h := by
  simp only [h, dite_true]

private theorem dite_neg {α : Type} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : ¬c) :
    (dite c t e) = e h := by
  simp only [h, dite_false]

private theorem sWord_toInt_small (n : Int) (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < 2 ^ 63) :
    (sWord n).toInt = n := by
  unfold sWord; rw [BitVec.toInt_ofInt, Int.bmod_def]; have hcast : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
  rw [hcast]; omega

private theorem slt_iff_toInt_lt (a b : Word) :
    BitVec.slt a b = true ↔ a.toInt < b.toInt := by
  simp [BitVec.slt]

private theorem sle_iff_toInt_le (a b : Word) :
    BitVec.sle a b = true ↔ a.toInt ≤ b.toInt := by
  simp [BitVec.sle]

private theorem ult_iff_toNat_lt (a b : Word) :
    BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

private theorem slt_false_iff (a b : Word) :
    BitVec.slt a b = false ↔ b.toInt ≤ a.toInt := by
  constructor
  · intro h
    by_cases hlt : a.toInt < b.toInt
    · have := (slt_iff_toInt_lt a b).mpr hlt; rw [h] at this; cases this
    · omega
  · intro h
    cases hst : BitVec.slt a b with
    | false => rfl
    | true => have := (slt_iff_toInt_lt a b).mp hst; omega

private theorem sle_false_iff (a b : Word) :
    BitVec.sle a b = false ↔ b.toInt < a.toInt := by
  constructor
  · intro h
    by_cases hle : a.toInt ≤ b.toInt
    · have := (sle_iff_toInt_le a b).mpr hle; rw [h] at this; cases this
    · omega
  · intro h
    cases hst : BitVec.sle a b with
    | false => rfl
    | true => have := (sle_iff_toInt_le a b).mp hst; omega

private theorem ult_false_iff (a b : Word) :
    BitVec.ult a b = false ↔ b.toNat ≤ a.toNat := by
  constructor
  · intro h
    by_cases hlt : a.toNat < b.toNat
    · have := (ult_iff_toNat_lt a b).mpr hlt; rw [h] at this; cases this
    · omega
  · intro h
    cases hst : BitVec.ult a b with
    | false => rfl
    | true => have := (ult_iff_toNat_lt a b).mp hst; omega

private theorem toNat_eq_toInt_of_nonneg (x : Word) (h : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at h |-; split at h
  · rename_i hlt; simp [hlt]
  · rename_i hge; have hx := x.isLt; omega

private theorem toNat_lt_2pow63_of_nonneg (x : Word) (h : 0 ≤ x.toInt) :
    x.toNat < 2 ^ 63 := by
  have heq := toNat_eq_toInt_of_nonneg x h; have hlt : x.toInt < 2 ^ (64 - 1) := BitVec.toInt_lt; omega

private theorem toInt_nonneg_of_toNat_lt (x : Word) (h : x.toNat < 2 ^ 63) :
    0 ≤ x.toInt ∧ x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; have h2 : 2 * x.toNat < 2 ^ 64 := by omega
  simp [h2]

private theorem ofNat_toNat_lt (n : Nat) (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

private theorem ofNat_toInt_lt (n : Nat) (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  have h1 := ofNat_toNat_lt n (by omega); have .intro _ h2 := toInt_nonneg_of_toNat_lt (BitVec.ofNat 64 n) (by omega)
  omega

private theorem ofNat_add_const (n c : Nat) (h : n + c < 2 ^ 64) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 c = BitVec.ofNat 64 (n + c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ofNat_toNat_lt n (by omega), ofNat_toNat_lt c (by omega),
      ofNat_toNat_lt (n + c) h, Nat.mod_eq_of_lt h]

private theorem ofNat_add_sWord1 (n : Nat) (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + sWord 1 = BitVec.ofNat 64 (n + 1) :=
  ofNat_add_const n 1 h

private theorem ofNat_add_sWord8 (n : Nat) (h : n + 8 < 2 ^ 64) :
    BitVec.ofNat 64 n + sWord 8 = BitVec.ofNat 64 (n + 8) :=
  ofNat_add_const n 8 h

private theorem uint8_ofNat_toNat_lt (n : Nat) (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  change (BitVec.ofNat 8 n).toNat = n; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

private theorem ofNat_sub_const (n c : Nat) (hle : c ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 c = BitVec.ofNat 64 (n - c) := by
  apply BitVec.eq_of_toNat_eq
  have hcn : (BitVec.ofNat 64 c).toNat ≤ (BitVec.ofNat 64 n).toNat := by
    rw [ofNat_toNat_lt c (by omega), ofNat_toNat_lt n hlt]; exact hle
  rw [BitVec.toNat_sub_of_le hcn, ofNat_toNat_lt n hlt, ofNat_toNat_lt c (by omega), ofNat_toNat_lt (n - c) (by omega)]

private theorem word_sub_sWord (x : Word) (c : Nat) (hle : c ≤ x.toNat) (hc : c < 2 ^ 63) :
    x - sWord (c : Int) = BitVec.ofNat 64 (x.toNat - c) := by
  have hsw : sWord (c : Int) = BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq; unfold sWord; rw [BitVec.toNat_ofInt, ofNat_toNat_lt c (by omega)]
    have hcast : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
    rw [hcast, Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  rw [hsw]; have h1 := ofNat_sub_const x.toNat c hle x.isLt
  have h2 : BitVec.ofNat 64 x.toNat = x := BitVec.eq_of_toNat_eq (ofNat_toNat_lt x.toNat x.isLt); rwa [h2] at h1

private theorem word_eq_ofNat_toNat (x : Word) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (ofNat_toNat_lt x.toNat x.isLt)

private theorem xor_neg1_eq_not (x : Word) : x ^^^ sWord (-1) = ~~~x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (sWord (-1)).getLsbD i = true := by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]; have : (sWord (-1)).toNat = 2 ^ 64 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, hm]; simp [hi]

private theorem rt_pow256_eq_pow2 (k : Nat) : 256 ^ k = 2 ^ (8 * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, ih, show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]

private theorem rt_div256_pow_succ (x k : Nat) : (x / 256) / 256 ^ k = x / 256 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]

private theorem readLE_bound (data : Nat → UInt8) (pos : Nat) :
    ∀ k, Slice.readLE data pos k < 256 ^ k
  | 0 => by simp [Slice.readLE]
  | k + 1 => by
    unfold Slice.readLE; have hb : (data pos).toNat < 256 := (data pos).toBitVec.isLt
    have ih := readLE_bound data (pos + 1) k; have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := Nat.pow_succ'; omega

private theorem readLE_div_mod (data : Nat → UInt8) :
    ∀ w pos k, k < w → (Slice.readLE data pos w / 256 ^ k) % 256 = (data (pos + k)).toNat
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | w + 1, pos, 0, _ => by
    unfold Slice.readLE; simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero]; rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (data pos).toBitVec.isLt
  | w + 1, pos, k + 1, hk => by
    unfold Slice.readLE; rw [<- rt_div256_pow_succ]
    have hdiv : ((data pos).toNat + 256 * Slice.readLE data (pos + 1) w) / 256 =
        Slice.readLE data (pos + 1) w := by have hb : (data pos).toNat < 256 := (data pos).toBitVec.isLt; omega
    rw [hdiv, readLE_div_mod data w (pos + 1) k (Nat.lt_of_succ_lt_succ hk)]; congr 2; omega

private theorem byteAt_readLE_eq (data : Nat → UInt8) (pos k : Nat) (hk : k < 8) :
    byteAt (BitVec.ofNat 64 (Slice.readLE data pos 8)) k = (data (pos + k)).toBitVec := by
  apply BitVec.eq_of_toNat_eq; rw [byteAt_toNat]
  have hlt : Slice.readLE data pos 8 < 2 ^ 64 := by
    have := readLE_bound data pos 8; rw [rt_pow256_eq_pow2] at this; exact this
  rw [ofNat_toNat_lt _ hlt, <- rt_pow256_eq_pow2, readLE_div_mod data 8 pos k hk]; rfl

private theorem readLE_eq_of_bytes_eq (da db : Nat → UInt8) :
    ∀ w pos, (∀ j < w, da (pos + j) = db (pos + j)) →
      Slice.readLE da pos w = Slice.readLE db pos w
  | 0, _, _ => rfl
  | w + 1, pos, h => by
    unfold Slice.readLE; have h0 : da pos = db pos := by simpa using h 0 (Nat.zero_lt_succ w)
    have hrest : Slice.readLE da (pos + 1) w = Slice.readLE db (pos + 1) w :=
      readLE_eq_of_bytes_eq da db w (pos + 1) (fun j hj => by
        have := h (j + 1) (Nat.succ_lt_succ hj); rwa [show pos + (j + 1) = pos + 1 + j by omega] at this)
    rw [h0, hrest]

private theorem readLE_eq_iff (da db : Nat → UInt8) (pos w : Nat) (hw : w ≤ 8) :
    BitVec.ofNat 64 (Slice.readLE da pos w) = BitVec.ofNat 64 (Slice.readLE db pos w) ↔
      ∀ j < w, da (pos + j) = db (pos + j) := by
  constructor
  · intro heq j hj
    have hpow : 256 ^ w <= 2 ^ 64 := by rw [rt_pow256_eq_pow2]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have ha : Slice.readLE da pos w < 2 ^ 64 := Nat.lt_of_lt_of_le (readLE_bound da pos w) hpow
    have hb : Slice.readLE db pos w < 2 ^ 64 := Nat.lt_of_lt_of_le (readLE_bound db pos w) hpow
    have hnat : Slice.readLE da pos w = Slice.readLE db pos w := by
      have h1 := congrArg BitVec.toNat heq; rw [ofNat_toNat_lt _ ha, ofNat_toNat_lt _ hb] at h1; exact h1
    have hbyte : (da (pos + j)).toNat = (db (pos + j)).toNat := by
      rw [← readLE_div_mod da w pos j hj, ← readLE_div_mod db w pos j hj, hnat]
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hbyte)
  . intro h; rw [readLE_eq_of_bytes_eq da db w pos h]

private theorem slice_load_some (w : Nat) (s : Slice) (pos : Nat)
    (hpos : pos + w ≤ s.len.toNat) (hlen : 0 ≤ s.len.toInt) :
    Slice.load w s (BitVec.ofNat 64 pos) = some (BitVec.ofNat 64 (Slice.readLE s.data pos w)) := by
  have hlen_lt : s.len.toNat < 2 ^ 63 := toNat_lt_2pow63_of_nonneg s.len hlen
  have hlen_eq : (s.len.toNat : Int) = s.len.toInt := toNat_eq_toInt_of_nonneg s.len hlen
  have hpi := ofNat_toInt_lt pos (by omega); have hpn := ofNat_toNat_lt pos (by omega)
  have hb : s.inBoundsProp (BitVec.ofNat 64 pos) w := by unfold Slice.inBoundsProp; omega
  unfold Slice.load; rw [ite_pos hb, hpn]

theorem slice_load_oob_traps (w : Nat) (s : Slice) (off : Word)
    (hoob : off.toInt < 0 ∨ s.len.toInt < (w : Int) ∨ s.len.toInt - (w : Int) < off.toInt) :
    Slice.load w s off = none := by
  unfold Slice.load
  have hnb : ¬s.inBoundsProp off w := by unfold Slice.inBoundsProp; omega
  rw [ite_neg hnb]

-- =============================================================================
-- Section 1: Init-Only SWAR Lane Soundness Lemmas (find_byte & cmp_bytes)
-- =============================================================================

theorem find_byte_lane_iff (b : BitVec 8) :
    (((b - 1#8) &&& ~~~b &&& 0x80#8) != 0#8) = true ↔ b = 0#8 := by
  have h := forall_byte_of_checkBytes (fun b => decide ((((b - 1#8) &&& ~~~b &&& 0x80#8) != 0#8) = (b == 0#8))) rfl b
  have heq := of_decide_eq_true h; rw [heq]; simp

private theorem find_byte_lane_nonzero (b : BitVec 8) (hne : b ≠ 0#8) :
    ((b - 1#8) &&& ~~~b &&& 0x80#8) = 0#8 := by
  have h := forall_byte_of_checkBytes (fun b => (b == 0#8) || (((b - 1#8) &&& ~~~b &&& 0x80#8) == 0#8)) rfl b
  simp only [Bool.or_eq_true, beq_iff_eq] at h; cases h with
  | inl h0 => exact absurd h0 hne
  | inr h1 => exact h1

theorem find_byte_swar_no_zero (x : Word)
    (hnz : ∀ i < 8, byteAt x i ≠ 0#8) :
    ((x - BitVec.ofNat 64 0x0101010101010101) &&& ~~~x &&& BitVec.ofNat 64 0x8080808080808080) = 0#64 := by
  let ones := BitVec.ofNat 64 0x0101010101010101; let highs := BitVec.ofNat 64 0x8080808080808080
  have hge : ∀ i < 8, (byteAt ones i).toNat ≤ (byteAt x i).toNat := by
    intro i hi; rw [byteAt_ones i hi]; have hne := hnz i hi
    have hpos : (byteAt x i).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    simp; omega
  have hsub := word_sub_bytes x ones hge; apply word_eq_of_byteAt_eq; intro i hi
  rw [byteAt_and, byteAt_and, hsub i hi, byteAt_not x i hi, byteAt_ones i hi, byteAt_highs i hi]
  rw [find_byte_lane_nonzero (byteAt x i) (hnz i hi)]; simp [byteAt]

private theorem ctzLoop_eq (w : Word) (pos : Nat) (hpos : pos < 64)
    (hset : w.getLsbD pos = true)
    (hlow : ∀ j < pos, w.getLsbD j = false) :
    ctzLoop w 64 = pos := by
  have go : ∀ m : Nat, m ≤ 64 → 64 - m ≤ pos → ctzLoop w m = pos := by
    intro m hm hle; induction m with
    | zero => omega
    | succ m ih =>
      unfold ctzLoop; by_cases heq : 63 - m = pos
      · simp [heq, hset]
      · have hlt : 63 - m < pos := by omega
        simp [hlow (63 - m) hlt]; exact ih (by omega) (by omega)
  exact go 64 (Nat.le_refl 64) (by omega)

private theorem nat_sub_prefix_mod :
    ∀ n k a b, a < 256 ^ n → b < 256 ^ n → k < n →
      (∀ j < k, (b / 256 ^ j) % 256 ≤ (a / 256 ^ j) % 256) →
      ∀ i ≤ k, (((a + 256 ^ n - b) % 256 ^ n) / 256 ^ i) % 256 =
        ((a / 256 ^ i) % 256 + 256 - (b / 256 ^ i) % 256) % 256
  | 0, _, _, _, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, a, b, ha, hb, hk, hle, i, hi => by
    have hpowS : 256 ^ (n + 1) = 256 * 256 ^ n := Nat.pow_succ'
    have hmod256 : ∀ x, (x % 256 ^ (n + 1)) % 256 = x % 256 := fun x =>
      Nat.mod_mod_of_dvd x (by rw [hpowS]; exact Nat.dvd_mul_right 256 (256 ^ n))
    have hdiv256_mod : ∀ x, (x % 256 ^ (n + 1)) / 256 = (x / 256) % 256 ^ n := fun x => by
      rw [hpowS, Nat.mul_comm, Nat.mod_mul_left_div_self]
    cases k with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; simp only [Nat.pow_zero, Nat.div_one]; rw [hmod256]
      have h1 : a + 256 ^ (n + 1) - b =
          256 * (a / 256 + 256 ^ n - 1 - b / 256) + (a % 256 + 256 - b % 256) := by
        have hpos : 1 <= 256 ^ n := Nat.pow_pos (by omega); have hltb : b / 256 < 256 ^ n := by omega
        omega
      rw [h1, Nat.mul_add_mod]
    | succ k' =>
      have h0 : b % 256 ≤ a % 256 := by simpa using hle 0 (Nat.zero_lt_succ k')
      have ha' : a / 256 < 256 ^ n := by omega
      have hb' : b / 256 < 256 ^ n := by omega
      have hdecomp : a + 256 ^ (n + 1) - b = 256 * (a / 256 + 256 ^ n - b / 256) + (a % 256 - b % 256) := by omega
      cases i with
      | zero => simp only [Nat.pow_zero, Nat.div_one]; rw [hmod256, hdecomp, Nat.mul_add_mod]; omega
      | succ i' =>
        have hi' : i' ≤ k' := by omega
        have hk' : k' < n := by omega
        have hrest : ∀ j < k', ((b / 256) / 256 ^ j) % 256 ≤ ((a / 256) / 256 ^ j) % 256 := by
          intro j hj; rw [rt_div256_pow_succ, rt_div256_pow_succ]; exact hle (j + 1) (Nat.succ_lt_succ hj)
        rw [← rt_div256_pow_succ, ← rt_div256_pow_succ, ← rt_div256_pow_succ,
            hdiv256_mod, hdecomp, Nat.mul_add_div (by omega)]
        have hq0 : (a % 256 - b % 256) / 256 = 0 := Nat.div_eq_of_lt (by omega); rw [hq0, Nat.add_zero]
        exact nat_sub_prefix_mod n k' (a / 256) (b / 256) ha' hb' hk' hrest i' hi'

theorem find_byte_swar_first_zero (x : Word) (k : Nat) (hk : k < 8)
    (hz : byteAt x k = 0#8)
    (hprev : ∀ i < k, byteAt x i ≠ 0#8) :
    let hit := (x - BitVec.ofNat 64 0x0101010101010101) &&& ~~~x &&& BitVec.ofNat 64 0x8080808080808080
    hit ≠ 0#64 ∧ (sCtz hit).toNat / 8 = k := by
  let ones := BitVec.ofNat 64 0x0101010101010101; let highs := BitVec.ofNat 64 0x8080808080808080
  let hit := (x - ones) &&& ~~~x &&& highs
  have hge : ∀ j < k, (ones.toNat / 256 ^ j) % 256 ≤ (x.toNat / 256 ^ j) % 256 := by
    intro j hj; have hj8 : j < 8 := by omega
    have h1 : (ones.toNat / 256 ^ j) % 256 = 1 := by rw [rt_pow256_eq_pow2, <- byteAt_toNat, byteAt_ones j hj8]; rfl
    have hne := hprev j hj
    have hpos : (byteAt x j).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [byteAt_toNat, ← rt_pow256_eq_pow2] at hpos; omega
  have hsub_byte : ∀ i ≤ k, byteAt (x - ones) i = byteAt x i - 1#8 := by
    intro i hi; have hx : x.toNat < 256 ^ 8 := by simpa [rt_pow256_eq_pow2] using x.isLt
    have ho : ones.toNat < 256 ^ 8 := by simpa [rt_pow256_eq_pow2] using ones.isLt
    have hpref := nat_sub_prefix_mod 8 k x.toNat ones.toNat hx ho hk hge i hi; apply BitVec.eq_of_toNat_eq
    rw [byteAt_toNat, BitVec.toNat_sub, BitVec.toNat_sub]; have hpow : 2 ^ 64 = 256 ^ 8 := by rw [rt_pow256_eq_pow2]
    have h1 : (1#8).toNat = 1 := rfl
    have hoi : (ones.toNat / 256 ^ i) % 256 = 1 := by
      rw [rt_pow256_eq_pow2, ← byteAt_toNat, byteAt_ones i (by omega)]; rfl
    have hcomm1 : 256 ^ 8 - ones.toNat + x.toNat = x.toNat + 256 ^ 8 - ones.toNat := by omega
    have hcomm2 : 2 ^ 8 - 1 + (byteAt x i).toNat = (byteAt x i).toNat + 256 - 1 := by have := (byteAt x i).isLt; omega
    rw [← rt_pow256_eq_pow2, hpow, hcomm1, hpref, hoi, h1, hcomm2, byteAt_toNat, ← rt_pow256_eq_pow2]
  have hhit_lt : ∀ i < k, byteAt hit i = 0#8 := by
    intro i hi; change byteAt ((x - ones) &&& ~~~x &&& highs) i = 0#8
    rw [byteAt_and, byteAt_and, hsub_byte i (by omega), byteAt_not x i (by omega), byteAt_highs i (by omega)]
    exact find_byte_lane_nonzero (byteAt x i) (hprev i hi)
  have hhit_k : byteAt hit k = 0x80#8 := by
    change byteAt ((x - ones) &&& ~~~x &&& highs) k = 0x80#8
    rw [byteAt_and, byteAt_and, hsub_byte k (Nat.le_refl k), byteAt_not x k hk, byteAt_highs k hk, hz]; rfl
  have hbit_set : hit.getLsbD (8 * k + 7) = true := by rw [<- byteAt_getLsbD hit k 7 (by omega), hhit_k]; rfl
  have hbit_low : ∀ j < 8 * k + 7, hit.getLsbD j = false := by
    intro j hj; have hr : j % 8 < 8 := Nat.mod_lt j (by omega); have hdecomp : 8 * (j / 8) + j % 8 = j := by omega
    rw [<- hdecomp, <- byteAt_getLsbD hit (j / 8) (j % 8) hr]; by_cases hlt : j / 8 < k
    · rw [hhit_lt (j / 8) hlt]; simp
    · have heq : j / 8 = k := by omega
      rw [heq, hhit_k]; have hrm : j % 8 < 7 := by omega
      match h : j % 8 with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | _ + 7 => omega
  have hne : hit ≠ 0#64 := fun h0 => by rw [h0] at hbit_set; simp at hbit_set
  have hctz : ctzLoop hit 64 = 8 * k + 7 := ctzLoop_eq hit (8 * k + 7) (by omega) hbit_set hbit_low
  refine .intro hne ?_; change (BitVec.ofNat 64 (ctzLoop hit 64)).toNat / 8 = k; rw [hctz, BitVec.toNat_ofNat]; omega

theorem cmp_byte_flag (b : BitVec 8) :
    ((((b &&& 0x7f#8) + 0x7f#8) ||| b) &&& 0x80#8) = (if b == 0#8 then 0#8 else 0x80#8) := by
  have h := forall_byte_of_checkBytes
    (fun b => decide (((((b &&& 0x7f#8) + 0x7f#8) ||| b) &&& 0x80#8) = (if b == 0#8 then 0#8 else 0x80#8))) rfl b
  exact of_decide_eq_true h

private theorem cmp_byte_nocarry (b : BitVec 8) :
    (b &&& 0x7f#8).toNat + (0x7f#8).toNat < 256 :=
  of_decide_eq_true (forall_byte_of_checkBytes
    (fun b => decide ((b &&& 0x7f#8).toNat + (0x7f#8).toNat < 256)) rfl b)

private theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by omega)

private theorem lowest_set_bit_eq (y : Word) (p : Nat) (hp : p < 64)
    (hset : y.getLsbD p = true) (hlow : ∀ j < p, y.getLsbD j = false) :
    y &&& (-y) = 1#64 <<< p := by
  have hmul : y.toNat % 2 ^ p = 0 := by
    have h0 : (y.setWidth p) = BitVec.ofNat p 0 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, hlow i hi]
    have h1 := congrArg BitVec.toNat h0; simpa [BitVec.toNat_setWidth] using h1
  have hodd : (y.toNat / 2 ^ p) % 2 = 1 := by
    have h := hset
    rw [BitVec.getLsbD_eq_getElem hp, BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at h
    exact of_decide_eq_true h
  have hypos : 0 < y.toNat := by
    have hd := Nat.div_add_mod y.toNat (2 ^ p)
    have hqpos : 1 ≤ y.toNat / 2 ^ p := by
      cases hq : y.toNat / 2 ^ p with | zero => simp [hq] at hodd | succ _ => omega
    have h2p : 1 ≤ 2 ^ p := two_pow_pos p
    have hge : 2 ^ p <= 2 ^ p * (y.toNat / 2 ^ p) := Nat.le_mul_of_pos_right (2 ^ p) hqpos; omega
  have hneg : (-y).toNat = 2 ^ 64 - y.toNat := by
    rw [BitVec.toNat_neg]; have hy := y.isLt; exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  have hneg_bit : (-y).getLsbD i = if i < p then false else if i = p then true else !(y.getLsbD i) := by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hneg]; have hy := y.isLt; by_cases hlt : i < p
    · simp only [hlt, ite_true]
      have hd1 : 2 ^ (i + 1) ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
      have hd2 : 2 ^ (i + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      have hdy : 2 ^ (i + 1) ∣ y.toNat := Nat.dvd_trans hd1 (Nat.dvd_of_mod_eq_zero hmul)
      have hdny : 2 ^ (i + 1) ∣ (2 ^ 64 - y.toNat) := Nat.dvd_sub hd2 hdy
      rw [Nat.testBit_eq_decide_div_mod_eq]; obtain ⟨c, hc⟩ := hdny; rw [hc]
      have h2s : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
      rw [h2s, Nat.mul_assoc, Nat.mul_div_cancel_left _ (two_pow_pos i)]; have hmod : 2 * c % 2 = 0 := by omega
      simp [hmod]
    · by_cases heq : i = p
      · subst i; simp only [Nat.lt_irrefl, ite_false, ite_true]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd1 : 2 ^ p ∣ y.toNat := Nat.dvd_of_mod_eq_zero hmul
        obtain ⟨q, hq⟩ := hd1
        have hqodd : q % 2 = 1 := by rw [hq, Nat.mul_div_cancel_left _ (two_pow_pos p)] at hodd; exact hodd
        have hpow : 2 ^ 64 = 2 ^ p * 2 ^ (64 - p) := by rw [← Nat.pow_add]; congr 1; omega
        have heven : 2 ^ (64 - p) % 2 = 0 := by
          have : 64 - p = (63 - p) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        have hdiv : (2 ^ 64 - y.toNat) / 2 ^ p = 2 ^ (64 - p) - q := by
          rw [hq, hpow, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ (two_pow_pos p)]
        rw [hdiv]; have hqle : q <= 2 ^ (64 - p) := by rw [hq, hpow] at hy; have := Nat.lt_of_mul_lt_mul_left hy; omega
        simp; omega
      · simp only [hlt, heq, ite_false]
        have hgt : p < i := by omega
        have hmodpos : 0 < y.toNat % 2 ^ i := by
          have hle : p + 1 ≤ i := by omega
          have hd : 2 ^ (p + 1) ∣ 2 ^ i := Nat.pow_dvd_pow 2 hle
          have hdiv : (y.toNat % 2 ^ i) % 2 ^ (p + 1) = y.toNat % 2 ^ (p + 1) := Nat.mod_mod_of_dvd y.toNat hd
          have hrem : y.toNat % 2 ^ (p + 1) = 2 ^ p := by
            have h1 := Nat.div_add_mod y.toNat (2 ^ p); have hq := Nat.div_add_mod (y.toNat / 2 ^ p) 2
            have h2s : 2 ^ (p + 1) = 2 ^ p * 2 := by rw [Nat.pow_succ]
            have h2p := two_pow_pos p
            have hsub : y.toNat = 2 ^ (p + 1) * (y.toNat / 2 ^ p / 2) + 2 ^ p := by
              rw [h2s]
              calc y.toNat = 2 ^ p * (y.toNat / 2 ^ p) + y.toNat % 2 ^ p := h1.symm
                _ = 2 ^ p * (2 * (y.toNat / 2 ^ p / 2) + (y.toNat / 2 ^ p) % 2) + 0 := by rw [hq, hmul]
                _ = 2 ^ p * 2 * (y.toNat / 2 ^ p / 2) + 2 ^ p := by rw [hodd, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.add_zero]
            rw [hsub, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by rw [h2s]; omega)
          have hge1 : 2 ^ p ≤ y.toNat % 2 ^ i := by have := Nat.mod_le (y.toNat % 2 ^ i) (2 ^ (p + 1)); omega
          have := two_pow_pos p; omega
        have hpow : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add]; congr 1; omega
        have hqlt : y.toNat / 2 ^ i < 2 ^ (64 - i) := by
          rw [hpow] at hy; have h1 := Nat.div_add_mod y.toNat (2 ^ i)
          have : 2 ^ i * (y.toNat / 2 ^ i) < 2 ^ i * 2 ^ (64 - i) := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hdiv_sum : (2 ^ 64 - y.toNat) / 2 ^ i = 2 ^ (64 - i) - 1 - y.toNat / 2 ^ i := by
          have h1 := Nat.div_add_mod y.toNat (2 ^ i); have h2 := Nat.mod_lt y.toNat (two_pow_pos i)
          have hge1 : 1 ≤ 2 ^ (64 - i) := two_pow_pos (64 - i)
          have h3 : 2 ^ 64 - y.toNat = 2 ^ i * (2 ^ (64 - i) - 1 - y.toNat / 2 ^ i) + (2 ^ i - y.toNat % 2 ^ i) := by
            have hexp : 2 ^ i * (2 ^ (64 - i) - 1 - y.toNat / 2 ^ i) =
                2 ^ i * 2 ^ (64 - i) - 2 ^ i - 2 ^ i * (y.toNat / 2 ^ i) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one]
            have hle1 : 2 ^ i ≤ 2 ^ i * 2 ^ (64 - i) := Nat.le_mul_of_pos_right (2 ^ i) hge1
            have hle2 : 2 ^ i * (y.toNat / 2 ^ i) + 2 ^ i ≤ 2 ^ i * 2 ^ (64 - i) := by
              have : y.toNat / 2 ^ i + 1 ≤ 2 ^ (64 - i) := by omega
              have hmul_le := Nat.mul_le_mul_left (2 ^ i) this; rwa [Nat.mul_add, Nat.mul_one] at hmul_le
            rw [hpow, hexp]; omega
          rw [h3, Nat.mul_add_div (two_pow_pos i)]
          have hsmall : (2 ^ i - y.toNat % 2 ^ i) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega); rw [hsmall, Nat.add_zero]
        have heven : 2 ^ (64 - i) % 2 = 0 := by
          have : 64 - i = (63 - i) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        rw [Nat.testBit_eq_decide_div_mod_eq, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq, hdiv_sum]
        have hge1 : 1 <= 2 ^ (64 - i) := two_pow_pos (64 - i); cases hmod : (y.toNat / 2 ^ i) % 2 with
        | zero => simp; omega
        | succ r =>
          have hr0 : r = 0 := by omega
          subst hr0; simp; omega
  rw [hneg_bit]; by_cases hlt : i < p
  · simp [hlt, hlow i hlt]
  · by_cases heq : i = p
    · subst i; simp [hset, hp]
    · have hgt : p < i := by omega
      have h1 : (1#64).getLsbD (i - p) = false := by
        have hsub : i - p < 64 := by omega
        rw [BitVec.getLsbD_eq_getElem hsub, BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have h2ge : 2 ≤ 2 ^ (i - p) := by
          have : i - p = (i - p - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; have := two_pow_pos (i - p - 1); omega
        have hq0 : 1 / 2 ^ (i - p) = 0 := Nat.div_eq_of_lt (by omega); simp [hq0]
      simp [hlt, heq, h1, Bool.and_not_self]

private theorem mask_byte_val (k i : Nat) (hk : k < 8) (hi : i < 8) :
    byteAt (((1#64 <<< (8 * k + 7)) <<< 1) - 1#64) i = if i ≤ k then 0xff#8 else 0#8 := by
  match k with
  | 0 => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 8 => omega
  | 1 => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 8 => omega
  | 2 => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 8 => omega
  | 3 => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 8 => omega
  | 4 => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 8 => omega
  | 5 => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 8 => omega
  | 6 => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 8 => omega
  | 7 => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 8 => omega
  | _ + 8 => omega

private theorem nat_lt_of_unique_diff_byte :
    ∀ n k a b, a < 256 ^ n → b < 256 ^ n → k < n →
      (∀ i < n, i ≠ k → (a / 256 ^ i) % 256 = (b / 256 ^ i) % 256) →
      (a < b ↔ (a / 256 ^ k) % 256 < (b / 256 ^ k) % 256)
  | 0, _, _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, a, b, ha, hb, hk, heq => by
    have hpowS : 256 ^ (n + 1) = 256 ^ n * 256 := Nat.pow_succ 256 n; have ha' : a / 256 < 256 ^ n := by omega
    have hb' : b / 256 < 256 ^ n := by omega
    cases k with
    | zero =>
      have hdiv_eq : a / 256 = b / 256 := by
        have go : ∀ m x y, x < 256 ^ m → y < 256 ^ m →
            (∀ j < m, (x / 256 ^ j) % 256 = (y / 256 ^ j) % 256) → x = y := by
          intro m; induction m with
          | zero =>
            intro x y hx hy _; have hx0 : x = 0 := by simpa using hx
            have hy0 : y = 0 := by simpa using hy
            omega
          | succ m ih =>
            intro x y hx hy h; have hpow : 256 ^ (m + 1) = 256 ^ m * 256 := Nat.pow_succ 256 m
            have h0 : x % 256 = y % 256 := by simpa using h 0 (Nat.zero_lt_succ m)
            have hrest : ∀ j < m, ((x / 256) / 256 ^ j) % 256 = ((y / 256) / 256 ^ j) % 256 := by
              intro j hj; rw [rt_div256_pow_succ, rt_div256_pow_succ]; exact h (j + 1) (Nat.succ_lt_succ hj)
            have hd := ih (x / 256) (y / 256) (by omega) (by omega) hrest; omega
        apply go n (a / 256) (b / 256) ha' hb'
        intro j hj; rw [rt_div256_pow_succ, rt_div256_pow_succ]; exact heq (j + 1) (Nat.succ_lt_succ hj) (by omega)
      simp only [Nat.pow_zero, Nat.div_one]; omega
    | succ k' =>
      have h0 : a % 256 = b % 256 := by simpa using heq 0 (Nat.zero_lt_succ n) (by omega)
      have hk' : k' < n := by omega
      have hrest : ∀ i < n, i ≠ k' → ((a / 256) / 256 ^ i) % 256 = ((b / 256) / 256 ^ i) % 256 := by
        intro i hi hne; rw [rt_div256_pow_succ, rt_div256_pow_succ]; exact heq (i + 1) (Nat.succ_lt_succ hi) (by omega)
      have ih := nat_lt_of_unique_diff_byte n k' (a / 256) (b / 256) ha' hb' hk' hrest
      rw [← rt_div256_pow_succ, ← rt_div256_pow_succ, ← ih]; omega

theorem cmp_bytes_swar_sound (wa wb : Word) (k : Nat) (hk : k < 8)
    (hdiff : byteAt wa k ≠ byteAt wb k)
    (hprev : ∀ i < k, byteAt wa i = byteAt wb i) :
    let x := wa ^^^ wb
    let low7 := BitVec.ofNat 64 0x7f7f7f7f7f7f7f7f
    let y := (((x &&& low7) + low7) ||| x) &&& (~~~low7)
    let f := y &&& (-y)
    let m := (f <<< 1) - 1#64
    (BitVec.ult (wa &&& m) (wb &&& m)) = decide ((byteAt wa k).toNat < (byteAt wb k).toNat) := by
  let x := wa ^^^ wb; let low7 := BitVec.ofNat 64 0x7f7f7f7f7f7f7f7f
  let y := (((x &&& low7) + low7) ||| x) &&& (~~~low7); let f := y &&& (-y); let m := (f <<< 1) - 1#64
  have hx_byte : ∀ i < 8, byteAt x i = byteAt wa i ^^^ byteAt wb i := fun i _ => byteAt_xor wa wb i
  have hxl : forall i, i < 8 -> byteAt (x &&& low7) i = byteAt x i &&& 0x7f#8 := fun i hi => by rw [byteAt_and,
      byteAt_low7 i hi]
  have hadd : ∀ i < 8, byteAt ((x &&& low7) + low7) i = (byteAt x i &&& 0x7f#8) + 0x7f#8 := by
    have ha := word_add_bytes (x &&& low7) low7 (fun i hi => by rw [hxl i hi, byteAt_low7 i hi]; exact cmp_byte_nocarry _)
    intro i hi; rw [ha i hi, hxl i hi, byteAt_low7 i hi]
  have hy_byte : ∀ i < 8, byteAt y i = if byteAt x i == 0#8 then 0#8 else 0x80#8 := by
    intro i hi; change byteAt ((((x &&& low7) + low7) ||| x) &&& (~~~low7)) i = _
    rw [byteAt_and, byteAt_or, hadd i hi, byteAt_not low7 i hi, byteAt_low7 i hi]
    have h80 : ~~~(0x7f#8) = 0x80#8 := rfl; rw [h80]; exact cmp_byte_flag (byteAt x i)
  have hxk_ne : byteAt x k ≠ 0#8 := by
    rw [hx_byte k hk]; intro h0; apply hdiff
    have := congrArg (· ^^^ byteAt wb k) h0; simpa [BitVec.xor_assoc] using this
  have hxi_eq : forall i, i < k -> byteAt x i = 0#8 := fun i hi => by rw [hx_byte i (by omega), hprev i hi,
      BitVec.xor_self]
  have hy_set : y.getLsbD (8 * k + 7) = true := by
    rw [← byteAt_getLsbD y k 7 (by omega), hy_byte k hk]
    have hbe : (byteAt x k == 0#8) = false := by
      cases h : (byteAt x k == 0#8); rfl; exfalso; exact hxk_ne (by simpa using h)
    simp [hbe]
  have hy_low : ∀ j < 8 * k + 7, y.getLsbD j = false := by
    intro j hj; have hr : j % 8 < 8 := Nat.mod_lt j (by omega); have hdecomp : 8 * (j / 8) + j % 8 = j := by omega
    rw [<- hdecomp, <- byteAt_getLsbD y (j / 8) (j % 8) hr, hy_byte (j / 8) (by omega)]; by_cases hlt : j / 8 < k
    · rw [hxi_eq (j / 8) hlt]; simp
    · have hrm : j % 8 < 7 := by omega
      split
      · simp
      · match h : j % 8 with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | _ + 7 => omega
  have hf : f = 1#64 <<< (8 * k + 7) := lowest_set_bit_eq y (8 * k + 7) (by omega) hy_set hy_low
  have hm_byte : ∀ i < 8, byteAt m i = if i ≤ k then 0xff#8 else 0#8 := by
    intro i hi; have hm_val : m = ((1#64 <<< (8 * k + 7)) <<< 1) - 1#64 := by simp [m, hf]
    rw [hm_val]; exact mask_byte_val k i hk hi
  have hff_id : ∀ b : BitVec 8, b &&& 0xff#8 = b := fun b =>
    of_decide_eq_true (forall_byte_of_checkBytes (fun x => decide ((x &&& 0xff#8) = x)) rfl b)
  have hwa_m : ∀ i < 8, byteAt (wa &&& m) i = if i ≤ k then byteAt wa i else 0#8 := by
    intro i hi; rw [byteAt_and, hm_byte i hi]; split; exact hff_id _; simp
  have hwb_m : ∀ i < 8, byteAt (wb &&& m) i = if i ≤ k then byteAt wb i else 0#8 := by
    intro i hi; rw [byteAt_and, hm_byte i hi]; split; exact hff_id _; simp
  have huniq : ∀ i < 8, i ≠ k → ((wa &&& m).toNat / 256 ^ i) % 256 = ((wb &&& m).toNat / 256 ^ i) % 256 := by
    intro i hi hne; rw [rt_pow256_eq_pow2, ← byteAt_toNat, ← byteAt_toNat, hwa_m i hi, hwb_m i hi]
    by_cases hle : i ≤ k
    · have hlt : i < k := by omega
      simp only [hle, ite_true, hprev i hlt]
    · simp only [hle, ite_false]
  have ha_lt : (wa &&& m).toNat < 256 ^ 8 := by simpa [rt_pow256_eq_pow2] using (wa &&& m).isLt
  have hb_lt : (wb &&& m).toNat < 256 ^ 8 := by simpa [rt_pow256_eq_pow2] using (wb &&& m).isLt
  have hiff := nat_lt_of_unique_diff_byte 8 k (wa &&& m).toNat (wb &&& m).toNat ha_lt hb_lt hk huniq
  rw [rt_pow256_eq_pow2, ← byteAt_toNat, ← byteAt_toNat, hwa_m k hk, hwb_m k hk] at hiff
  simp only [Nat.le_refl, ite_true] at hiff
  change BitVec.ult (wa &&& m) (wb &&& m) = decide ((byteAt wa k).toNat < (byteAt wb k).toNat)
  simp only [BitVec.ult]; exact decide_eq_decide.mpr hiff

-- =============================================================================
-- Section 2: rt_w1d_eq_bytes_raw (Portable / AArch64 Typed Alien-S Leaf)
-- =============================================================================

private theorem eq_bytes_loop0_spec (a b : Slice) (hlen : a.len = b.len) (h8 : 8 ≤ a.len.toInt) :
    ∀ (rem fuel i : Nat),
      a.len.toNat - 8 ≤ i + 8 * rem → rem < fuel →
      i < 2 ^ 63 →
      (∃ i', rt_w1d_eq_bytes_raw_loop_0 fuel (a.len - sWord 8) a b (BitVec.ofNat 64 i) = SRes.ok (Flow.next i') () ∧
        ∀ j, i ≤ j → j < a.len.toNat - 8 → a.data j = b.data j) ∨
      (rt_w1d_eq_bytes_raw_loop_0 fuel (a.len - sWord 8) a b (BitVec.ofNat 64 i) = SRes.ok (Flow.ret 0#64) () ∧
        ∃ j, i ≤ j ∧ j < a.len.toNat ∧ a.data j ≠ b.data j) := by
  intro rem; induction rem with
  | zero =>
    intro fuel i hrem hfuel hi; cases fuel with
    | zero => omega
    | succ f' =>
      have hn_lt : a.len.toNat < 2 ^ 63 := toNat_lt_2pow63_of_nonneg a.len (by omega)
      have hn_eq : (a.len.toNat : Int) = a.len.toInt := toNat_eq_toInt_of_nonneg a.len (by omega)
      have hlast : a.len - sWord 8 = BitVec.ofNat 64 (a.len.toNat - 8) := word_sub_sWord a.len 8 (by omega) (by omega)
      have hlast_i : (a.len - sWord 8).toInt = ((a.len.toNat - 8 : Nat) : Int) := by
        rw [hlast]; exact ofNat_toInt_lt (a.len.toNat - 8) (by omega)
      have hi_i : (BitVec.ofNat 64 i).toInt = (i : Int) := ofNat_toInt_lt i hi
      have hge : BitVec.slt (BitVec.ofNat 64 i) (a.len - sWord 8) = false := (slt_false_iff _ _).mpr (by omega)
      unfold rt_w1d_eq_bytes_raw_loop_0; rw [ite_pos (by rw [hge]; decide)]
      exact Or.inl ⟨BitVec.ofNat 64 i, rfl, fun j h1 h2 => by omega⟩
  | succ rem ih =>
    intro fuel i hrem hfuel hi; cases fuel with
    | zero => omega
    | succ f' =>
      have hn_lt : a.len.toNat < 2 ^ 63 := toNat_lt_2pow63_of_nonneg a.len (by omega)
      have hn_eq : (a.len.toNat : Int) = a.len.toInt := toNat_eq_toInt_of_nonneg a.len (by omega)
      have hlast : a.len - sWord 8 = BitVec.ofNat 64 (a.len.toNat - 8) := word_sub_sWord a.len 8 (by omega) (by omega)
      have hlast_i : (a.len - sWord 8).toInt = ((a.len.toNat - 8 : Nat) : Int) := by
        rw [hlast]; exact ofNat_toInt_lt (a.len.toNat - 8) (by omega)
      have hi_i : (BitVec.ofNat 64 i).toInt = (i : Int) := ofNat_toInt_lt i hi; unfold rt_w1d_eq_bytes_raw_loop_0
      by_cases hlt : i < a.len.toNat - 8
      · have hst : BitVec.slt (BitVec.ofNat 64 i) (a.len - sWord 8) = true := (slt_iff_toInt_lt _ _).mpr (by omega)
        rw [ite_neg (by rw [hst]; decide)]; rw [slice_load_some 8 a i (by omega) (by omega)]
        rw [slice_load_some 8 b i (by rw [<- hlen]; omega) (by rw [<- hlen]; omega)]; dsimp only []
        by_cases heq : BitVec.ofNat 64 (Slice.readLE a.data i 8) = BitVec.ofNat 64 (Slice.readLE b.data i 8)
        · have hall8 : ∀ j < 8, a.data (i + j) = b.data (i + j) := (readLE_eq_iff a.data b.data i 8 (by omega)).mp heq
          rw [ite_neg (by rw [heq]; simp)]; rw [ofNat_add_sWord8 i (by omega)]
          rcases ih f' (i + 8) (by omega) (by omega) (by omega) with ⟨i', hv', hall⟩ | ⟨hv', j, hj1, hj2, hne⟩
          · refine Or.inl ⟨i', hv', fun j hj1 hj2 => ?_⟩
            by_cases hj8 : j < i + 8
            . have := hall8 (j - i) (by omega); rwa [show i + (j - i) = j by omega] at this
            · exact hall j (by omega) hj2
          · exact Or.inr ⟨hv', j, by omega, hj2, hne⟩
        · have hne_b : (BitVec.ofNat 64 (Slice.readLE a.data i 8) != BitVec.ofNat 64 (Slice.readLE b.data i 8)) = true := by
            cases h : (BitVec.ofNat 64 (Slice.readLE a.data i 8) != BitVec.ofNat 64 (Slice.readLE b.data i 8))
            · exfalso; exact heq (by simpa using h)
            · rfl
          rw [ite_pos hne_b]
          have hex : ∃ j < 8, a.data (i + j) ≠ b.data (i + j) := by
            by_cases h0 : a.data (i + 0) ≠ b.data (i + 0); exact ⟨0, by omega, h0⟩
            by_cases h1 : a.data (i + 1) ≠ b.data (i + 1); exact ⟨1, by omega, h1⟩
            by_cases h2 : a.data (i + 2) ≠ b.data (i + 2); exact ⟨2, by omega, h2⟩
            by_cases h3 : a.data (i + 3) ≠ b.data (i + 3); exact ⟨3, by omega, h3⟩
            by_cases h4 : a.data (i + 4) ≠ b.data (i + 4); exact ⟨4, by omega, h4⟩
            by_cases h5 : a.data (i + 5) ≠ b.data (i + 5); exact ⟨5, by omega, h5⟩
            by_cases h6 : a.data (i + 6) ≠ b.data (i + 6); exact ⟨6, by omega, h6⟩
            by_cases h7 : a.data (i + 7) ≠ b.data (i + 7); exact ⟨7, by omega, h7⟩
            exfalso; apply heq
            exact (readLE_eq_iff a.data b.data i 8 (by omega)).mpr (fun j hj => by
              match j with
              | 0 => exact Classical.byContradiction h0 | 1 => exact Classical.byContradiction h1
              | 2 => exact Classical.byContradiction h2 | 3 => exact Classical.byContradiction h3
              | 4 => exact Classical.byContradiction h4 | 5 => exact Classical.byContradiction h5
              | 6 => exact Classical.byContradiction h6 | 7 => exact Classical.byContradiction h7
              | _ + 8 => omega)
          obtain ⟨j, hj, hne⟩ := hex
          exact Or.inr ⟨rfl, i + j, by omega, by omega, hne⟩
      · have hge : BitVec.slt (BitVec.ofNat 64 i) (a.len - sWord 8) = false := (slt_false_iff _ _).mpr (by omega)
        rw [ite_pos (by rw [hge]; decide)]
        exact Or.inl ⟨BitVec.ofNat 64 i, rfl, fun j h1 h2 => by omega⟩

theorem eq_bytes_raw_len_mismatch (a b : Slice) (hne : a.len ≠ b.len) :
    rt_w1d_eq_bytes_raw a b = SRes.ok 0#64 () := by
  unfold rt_w1d_eq_bytes_raw; dsimp only []
  have hb : (a.len != b.len) = true := by cases h : (a.len != b.len); exfalso; exact hne (by simpa using h); rfl
  rw [ite_pos hb]; rfl

-- Shared 2/4-byte overlapping prefix/suffix tail of `rt_w1d_eq_bytes_raw` for `W <= len <= 2 * W`.
private theorem eq_bytes_overlap (a b : Slice) (W : Nat) (hlen : a.len = b.len) (ha : 0 <= a.len.toInt)
    (hb : 0 <= b.len.toInt) (hW : W <= 4) (hle : W <= a.len.toNat) (hle2 : a.len.toNat <= 2 * W) :
    (match (match (match Slice.load W a (sWord 0) with
      | none => SRes.trap ()
      | some t_15 =>
        match Slice.load W b (sWord 0) with
        | none => SRes.trap ()
        | some t_16 =>
          if !((t_15 == t_16)) then SRes.ok false ()
          else
            match Slice.load W a (a.len - sWord (W : Int)) with
            | none => SRes.trap ()
            | some t_17 =>
              match Slice.load W b (a.len - sWord (W : Int)) with
              | none => SRes.trap ()
              | some t_18 => SRes.ok (t_17 == t_18) ()) with
      | SRes.trap ms_t => SRes.trap ms_t
      | SRes.outOfFuel ms_o => SRes.outOfFuel ms_o
      | SRes.ok t_19 _ => if t_19 then SRes.ok (sWord 1) () else SRes.ok (sWord 0) ()) with
    | SRes.trap ms_t => SRes.trap ms_t
    | SRes.outOfFuel ms_o => SRes.outOfFuel ms_o
    | SRes.ok t_20 _ => SRes.ok t_20 ()) =
      SRes.ok (if a.len = b.len /\ forall j, j < a.len.toNat -> a.data j = b.data j then 1#64 else 0#64) () := by
  have hn_lt : a.len.toNat < 2 ^ 63 := toNat_lt_2pow63_of_nonneg a.len ha
  have hlast : a.len - sWord (W : Int) = BitVec.ofNat 64 (a.len.toNat - W) := word_sub_sWord a.len W hle (by omega)
  rw [show sWord 0 = BitVec.ofNat 64 0 from rfl, slice_load_some W a 0 (by omega) ha,
    slice_load_some W b 0 (by rw [<- hlen]; omega) hb]; dsimp only []
  by_cases hpre : BitVec.ofNat 64 (Slice.readLE a.data 0 W) = BitVec.ofNat 64 (Slice.readLE b.data 0 W)
  . rw [ite_neg (by rw [hpre]; simp), hlast, slice_load_some W a (a.len.toNat - W) (by omega) ha,
      slice_load_some W b (a.len.toNat - W) (by rw [<- hlen]; omega) hb]; dsimp only []
    by_cases hsuf : BitVec.ofNat 64 (Slice.readLE a.data (a.len.toNat - W) W) =
        BitVec.ofNat 64 (Slice.readLE b.data (a.len.toNat - W) W)
    . rw [ite_pos (by rw [hsuf]; exact beq_self_eq_true _)]
      have hp := (readLE_eq_iff a.data b.data 0 W (by omega)).mp hpre
      have hs := (readLE_eq_iff a.data b.data (a.len.toNat - W) W (by omega)).mp hsuf
      refine (ite_pos (.intro hlen (fun j hj => ?_))).symm.subst (motive := fun x => _ = SRes.ok x ()) rfl
      by_cases hjW : j < W
      . simpa using hp j hjW
      . have := hs (j - (a.len.toNat - W)) (by omega)
        rwa [show a.len.toNat - W + (j - (a.len.toNat - W)) = j by omega] at this
    . rw [ite_neg (by rw [beq_false_of_ne hsuf]; decide)]
      rw [ite_neg (fun h => hsuf ((readLE_eq_iff a.data b.data (a.len.toNat - W) W (by omega)).mpr
        (fun j hj => h.2 _ (by omega))))]
  . rw [ite_pos (by rw [beq_false_of_ne hpre]; decide)]; dsimp only []; rw [ite_neg (by decide)]
    rw [ite_neg (fun h => hpre ((readLE_eq_iff a.data b.data 0 W (by omega)).mpr (fun j hj => h.2 _ (by omega))))]

theorem eq_bytes_raw_spec (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt) :
    rt_w1d_eq_bytes_raw a b = SRes.ok (if a.len = b.len ∧ ∀ j < a.len.toNat, a.data j = b.data j then 1#64 else 0#64) () := by
  by_cases hlen : a.len = b.len
  · unfold rt_w1d_eq_bytes_raw; dsimp only []
    rw [ite_neg (by rw [hlen]; simp)]; have hn_lt : a.len.toNat < 2 ^ 63 := toNat_lt_2pow63_of_nonneg a.len ha
    have hn_eq : (a.len.toNat : Int) = a.len.toInt := toNat_eq_toInt_of_nonneg a.len ha
    have h8i : (sWord 8).toInt = 8 := rfl; have h4i : (sWord 4).toInt = 4 := rfl
    have h2i : (sWord 2).toInt = 2 := rfl; by_cases h8 : 8 <= a.len.toInt
    · rw [ite_pos ((sle_iff_toInt_le _ _).mpr (by omega))]
      have hrem_fuel : a.len.toNat < defaultFuel := by unfold defaultFuel; omega
      have hs0 : (sWord 0) = BitVec.ofNat 64 0 := rfl; rw [hs0]
      rcases eq_bytes_loop0_spec a b hlen h8 a.len.toNat defaultFuel 0 (by omega) hrem_fuel (by omega) with
        ⟨i', hlp_eq, hall_pre⟩ | ⟨hlp_eq, j, _, hj2, hne⟩
      · rw [hlp_eq]; dsimp only []
        have hlast : a.len - sWord 8 = BitVec.ofNat 64 (a.len.toNat - 8) := word_sub_sWord a.len 8 (by omega) (by omega)
        rw [hlast]; rw [slice_load_some 8 a (a.len.toNat - 8) (by omega) ha]
        rw [slice_load_some 8 b (a.len.toNat - 8) (by rw [<- hlen]; omega) hb]; dsimp only []
        by_cases htail : BitVec.ofNat 64 (Slice.readLE a.data (a.len.toNat - 8) 8) =
            BitVec.ofNat 64 (Slice.readLE b.data (a.len.toNat - 8) 8)
        · rw [ite_pos (by rw [htail]; exact beq_self_eq_true _)]
          have hall_tail := (readLE_eq_iff a.data b.data (a.len.toNat - 8) 8 (by omega)).mp htail
          have hall : ∀ j < a.len.toNat, a.data j = b.data j := by
            intro j hj; by_cases hlt : j < a.len.toNat - 8
            · exact hall_pre j (Nat.zero_le _) hlt
            · have := hall_tail (j - (a.len.toNat - 8)) (by omega)
              rwa [show a.len.toNat - 8 + (j - (a.len.toNat - 8)) = j by omega] at this
          rw [ite_pos ⟨hlen, hall⟩]; rfl
        · have hbf : (BitVec.ofNat 64 (Slice.readLE a.data (a.len.toNat - 8) 8) ==
              BitVec.ofNat 64 (Slice.readLE b.data (a.len.toNat - 8) 8)) = false := by
            cases h : (BitVec.ofNat 64 (Slice.readLE a.data (a.len.toNat - 8) 8) ==
                BitVec.ofNat 64 (Slice.readLE b.data (a.len.toNat - 8) 8))
            · rfl
            · exfalso; exact htail (beq_iff_eq.mp h)
          rw [ite_neg (by rw [hbf]; decide)]
          rw [ite_neg (fun ⟨_, hall⟩ => htail ((readLE_eq_iff a.data b.data (a.len.toNat - 8) 8 (by omega)).mpr
            (fun j hj => hall _ (by omega))))]
      . rw [hlp_eq]; dsimp only []; rw [ite_neg (fun (.intro _ hall) => hne (hall j hj2))]
    · rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
      by_cases h4 : 4 ≤ a.len.toInt
      · rw [ite_pos ((sle_iff_toInt_le _ _).mpr (by omega))]
        exact eq_bytes_overlap a b 4 hlen ha hb (by omega) (by omega) (by omega)
      · rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
        by_cases h2 : 2 ≤ a.len.toInt
        · rw [ite_pos ((sle_iff_toInt_le _ _).mpr (by omega))]
          exact eq_bytes_overlap a b 2 hlen ha hb (by omega) (by omega) (by omega)
        · rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
          by_cases h1 : a.len = sWord 1
          · rw [ite_pos (by rw [h1]; exact beq_self_eq_true _)]
            have hn1 : a.len.toNat = 1 := by rw [h1]; rfl
            have hs0 : sWord 0 = BitVec.ofNat 64 0 := rfl
            rw [hs0, slice_load_some 1 a 0 (by omega) ha, slice_load_some 1 b 0 (by rw [← hlen]; omega) hb]
            dsimp only []
            by_cases h0 : BitVec.ofNat 64 (Slice.readLE a.data 0 1) = BitVec.ofNat 64 (Slice.readLE b.data 0 1)
            · rw [ite_pos (by rw [h0]; exact beq_self_eq_true _)]
              have hp := (readLE_eq_iff a.data b.data 0 1 (by omega)).mp h0
              have hall : ∀ j < a.len.toNat, a.data j = b.data j := fun j hj => by
                have hj0 : j = 0 := by omega
                subst hj0; simpa using hp 0 (by omega)
              rw [ite_pos ⟨hlen, hall⟩]; rfl
            . have hbf : (BitVec.ofNat 64 (Slice.readLE a.data 0 1) == BitVec.ofNat 64
                (Slice.readLE b.data 0 1)) = false := beq_false_of_ne h0
              rw [ite_neg (by rw [hbf]; decide)]
              rw [ite_neg (fun ⟨_, hall⟩ => h0 ((readLE_eq_iff a.data b.data 0 1 (by omega)).mpr
                (fun j hj => hall _ (by omega))))]
          . have hbf : (a.len == sWord 1) = false := beq_false_of_ne h1
            rw [ite_neg (by rw [hbf]; decide)]
            have hn0 : a.len.toNat = 0 := by
              by_cases hz : a.len.toNat = 0
              · exact hz
              . exfalso; apply h1; apply BitVec.eq_of_toNat_eq; have : (sWord 1).toNat = 1 := rfl; omega
            rw [ite_pos ⟨hlen, fun j hj => by omega⟩]; rfl
  · rw [eq_bytes_raw_len_mismatch a b hlen, ite_neg (fun ⟨h, _⟩ => hlen h)]

theorem eq_bytes_raw_never_traps (a b : Slice) :
    ∃ v, rt_w1d_eq_bytes_raw a b = SRes.ok v () ∧ (v = 0#64 ∨ v = 1#64) := by
  by_cases hlen : a.len = b.len
  · by_cases ha : 0 ≤ a.len.toInt
    · rw [eq_bytes_raw_spec a b ha (by rw [← hlen]; exact ha)]
      split
      · exact ⟨1#64, rfl, Or.inr rfl⟩
      · exact ⟨0#64, rfl, Or.inl rfl⟩
    · unfold rt_w1d_eq_bytes_raw; dsimp only []
      rw [ite_neg (by rw [hlen]; simp)]; have h8i : (sWord 8).toInt = 8 := rfl; have h4i : (sWord 4).toInt = 4 := rfl
      have h2i : (sWord 2).toInt = 2 := rfl; have h1i : (sWord 1).toInt = 1 := rfl
      have hne1 : (a.len == sWord 1) = false := by
        cases h : (a.len == sWord 1); rfl; exfalso; have := beq_iff_eq.mp h; rw [this] at ha; omega
      rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
      rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
      rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]; rw [ite_neg (by rw [hne1]; decide)]
      exact ⟨1#64, rfl, Or.inr rfl⟩
  · exact ⟨0#64, eq_bytes_raw_len_mismatch a b hlen, Or.inl rfl⟩

theorem eq_bytes_raw_refl (a : Slice) :
    rt_w1d_eq_bytes_raw a a = SRes.ok 1#64 () := by
  by_cases ha : 0 ≤ a.len.toInt
  · rw [eq_bytes_raw_spec a a ha ha, ite_pos ⟨rfl, fun _ _ => rfl⟩]
  · unfold rt_w1d_eq_bytes_raw; dsimp only []
    rw [ite_neg (by simp)]; have h8i : (sWord 8).toInt = 8 := rfl; have h4i : (sWord 4).toInt = 4 := rfl
    have h2i : (sWord 2).toInt = 2 := rfl; have h1i : (sWord 1).toInt = 1 := rfl
    have hne1 : (a.len == sWord 1) = false := by
      cases h : (a.len == sWord 1); rfl; exfalso; have := beq_iff_eq.mp h; rw [this] at ha; omega
    rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
    rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
    rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]; rw [ite_neg (by rw [hne1]; decide)]; rfl

theorem eq_bytes_raw_symm (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt) :
    rt_w1d_eq_bytes_raw a b = rt_w1d_eq_bytes_raw b a := by
  rw [eq_bytes_raw_spec a b ha hb, eq_bytes_raw_spec b a hb ha]
  by_cases h : a.len = b.len ∧ ∀ j < a.len.toNat, a.data j = b.data j
  · rw [ite_pos h, ite_pos ⟨h.1.symm, fun j hj => (h.2 j (by rw [h.1]; exact hj)).symm⟩]
  · rw [ite_neg h, ite_neg (fun ⟨h1, h2⟩ => h ⟨h1.symm, fun j hj => (h2 j (by rw [h1]; exact hj)).symm⟩)]

theorem eq_bytes_raw_equal_negative_len_returns_one (a b : Slice)
    (hlen : a.len = b.len) (hneg : a.len.toInt < 0) :
    rt_w1d_eq_bytes_raw a b = SRes.ok 1#64 () := by
  unfold rt_w1d_eq_bytes_raw; dsimp only []; rw [ite_neg (by rw [hlen]; simp)]; have h8i : (sWord 8).toInt = 8 := rfl
  have h4i : (sWord 4).toInt = 4 := rfl; have h2i : (sWord 2).toInt = 2 := rfl; have h1i : (sWord 1).toInt = 1 := rfl
  have hne1 : (a.len == sWord 1) = false := by
    cases h : (a.len == sWord 1); rfl; exfalso; have := beq_iff_eq.mp h; rw [this] at hneg; omega
  rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
  rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
  rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]; rw [ite_neg (by rw [hne1]; decide)]; rfl

-- =============================================================================
-- Section 3: rt_w1d_cmp_bytes (8-Byte SWAR + 4-Byte/Scalar Tail)
-- =============================================================================

def lexCmpFrom (da db : Nat → UInt8) (pos : Nat) : Nat → Word
  | 0 => 0#64
  | n + 1 =>
    if da pos ≠ db pos then
      if (da pos).toNat < (db pos).toNat then sWord (-1) else sWord 1
    else
      lexCmpFrom da db (pos + 1) n

def lexCmpSpec (a b : Slice) : Word :=
  let lim := min a.len.toNat b.len.toNat
  let c := lexCmpFrom a.data b.data 0 lim
  if c != 0#64 then c
  else if BitVec.slt a.len b.len then sWord (-1)
  else if BitVec.slt b.len a.len then sWord 1
  else 0#64

private theorem lexCmpFrom_eq_zero_of_all_eq (da db : Nat → UInt8) :
    ∀ n pos, (∀ j < n, da (pos + j) = db (pos + j)) → lexCmpFrom da db pos n = 0#64
  | 0, _, _ => rfl
  | n + 1, pos, h => by
    unfold lexCmpFrom; have h0 : da pos = db pos := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [ite_neg (fun hc => hc h0)]
    exact lexCmpFrom_eq_zero_of_all_eq da db n (pos + 1) (fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj); rwa [show pos + (j + 1) = pos + 1 + j by omega] at this)

private theorem lexCmpFrom_shift (da db : Nat → UInt8) :
    ∀ k n pos, (∀ j < k, da (pos + j) = db (pos + j)) →
      lexCmpFrom da db pos (k + n) = lexCmpFrom da db (pos + k) n
  | 0, n, pos, _ => by simp
  | k + 1, n, pos, h => by
    have hstep : k + 1 + n = (k + n) + 1 := by omega
    rw [hstep]; conv => lhs; unfold lexCmpFrom
    have h0 : da pos = db pos := by simpa using h 0 (Nat.zero_lt_succ k)
    rw [ite_neg (fun hc => hc h0)]
    rw [lexCmpFrom_shift da db k n (pos + 1) (fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj); rwa [show pos + (j + 1) = pos + 1 + j by omega] at this)]
    rw [show pos + 1 + k = pos + (k + 1) by omega]

private theorem lexCmpFrom_first_diff (da db : Nat → UInt8) (pos k n : Nat)
    (hk : k < n) (hdiff : da (pos + k) ≠ db (pos + k))
    (hprev : ∀ j < k, da (pos + j) = db (pos + j)) :
    lexCmpFrom da db pos n = if (da (pos + k)).toNat < (db (pos + k)).toNat then sWord (-1) else sWord 1 := by
  have hsplit : n = k + (n - k) := by omega
  rw [hsplit, lexCmpFrom_shift da db k (n - k) pos hprev]; have hpos : n - k = (n - k - 1) + 1 := by omega
  rw [hpos]; unfold lexCmpFrom; rw [ite_pos hdiff]

private theorem exists_first_diff_u8 (da db : Nat → UInt8) (pos : Nat) :
    ∀ w, (∃ j < w, da (pos + j) ≠ db (pos + j)) →
      ∃ k < w, da (pos + k) ≠ db (pos + k) ∧ ∀ j < k, da (pos + j) = db (pos + j)
  | 0, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | w + 1, hex => by
    by_cases h0 : da pos ≠ db pos
    . exact .intro 0 (.intro (Nat.zero_lt_succ w) (.intro (by simpa using h0) (fun _ hj => absurd hj
        (Nat.not_lt_zero _))))
    · have heq0 : da pos = db pos := Classical.byContradiction h0
      obtain ⟨j, hj, hne⟩ := hex
      have hjpos : j ≠ 0 := fun h => by subst h; exact hne (by simpa using heq0)
      have hex' : ∃ j' < w, da ((pos + 1) + j') ≠ db ((pos + 1) + j') :=
        ⟨j - 1, by omega, by rwa [show pos + 1 + (j - 1) = pos + j by omega]⟩
      obtain ⟨k', hk', hne', hprev'⟩ := exists_first_diff_u8 da db (pos + 1) w hex'
      refine .intro (k' + 1) (.intro (Nat.succ_lt_succ hk') (.intro (by rwa [show pos +
          (k' + 1) = pos + 1 + k' by omega]) (fun i hi => ?_)))
      cases i with
      | zero => simpa using heq0
      | succ i' =>
        have := hprev' i' (Nat.lt_of_succ_lt_succ hi); rwa [show pos + 1 + i' = pos + (i' + 1) by omega] at this

private theorem cmp_bytes_loop0_spec (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt)
    (h8 : 8 ≤ min a.len.toNat b.len.toNat) :
    let lim := min a.len.toNat b.len.toNat
    ∀ (rem fuel i : Nat),
      lim - 8 ≤ i + 8 * rem → rem < fuel → i < 2 ^ 63 →
      ∃ i' : Nat,
        i' < 2 ^ 63 ∧
        rt_w1d_cmp_bytes_loop_0 fuel (BitVec.ofNat 64 (lim - 8)) a b (BitVec.ofNat 64 i) =
          SRes.ok (Flow.next (BitVec.ofNat 64 i')) () ∧
        (∀ j, i ≤ j → j < i' → a.data j = b.data j) ∧
        (lim - 8 ≤ i' ∨ (i' < lim - 8 ∧ BitVec.ofNat 64 (Slice.readLE a.data i' 8) ≠ BitVec.ofNat 64 (Slice.readLE b.data i' 8))) := by
  intro lim rem; induction rem with
  | zero =>
    intro fuel i hrem hfuel hi; cases fuel with
    | zero => omega
    | succ f' =>
      have hlim_lt : lim < 2 ^ 63 := by have := toNat_lt_2pow63_of_nonneg a.len ha; omega
      have hli := ofNat_toInt_lt (lim - 8) (by omega); have hii := ofNat_toInt_lt i hi
      have hge : BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 (lim - 8)) = false :=
        (slt_false_iff _ _).mpr (by omega)
      unfold rt_w1d_cmp_bytes_loop_0; rw [ite_pos (by rw [hge]; decide)]
      exact ⟨i, hi, rfl, fun _ h1 h2 => by omega, Or.inl (by omega)⟩
  | succ rem ih =>
    intro fuel i hrem hfuel hi; cases fuel with
    | zero => omega
    | succ f' =>
      have hlim_lt : lim < 2 ^ 63 := by have := toNat_lt_2pow63_of_nonneg a.len ha; omega
      have hli := ofNat_toInt_lt (lim - 8) (by omega); have hii := ofNat_toInt_lt i hi; unfold rt_w1d_cmp_bytes_loop_0
      by_cases hlt : i < lim - 8
      · have hst : BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 (lim - 8)) = true :=
          (slt_iff_toInt_lt _ _).mpr (by omega)
        rw [ite_neg (by rw [hst]; decide)]
        rw [slice_load_some 8 a i (by omega) ha, slice_load_some 8 b i (by omega) hb]; dsimp only []
        by_cases heq : BitVec.ofNat 64 (Slice.readLE a.data i 8) = BitVec.ofNat 64 (Slice.readLE b.data i 8)
        · have hall8 := (readLE_eq_iff a.data b.data i 8 (by omega)).mp heq
          rw [ite_neg (by rw [heq]; simp)]; rw [ofNat_add_sWord8 i (by omega)]
          have .intro i' (.intro hi'lt (.intro hrec (.intro hall' hpost))) := ih f' (i + 8) (by omega) (by omega)
              (by omega)
          refine .intro i' (.intro hi'lt (.intro hrec (.intro (fun j hj1 hj2 => ?_) hpost))); by_cases hj8 : j < i + 8
          · have := hall8 (j - i) (by omega); rwa [show i + (j - i) = j by omega] at this
          · exact hall' j (by omega) hj2
        · have hne_b : (BitVec.ofNat 64 (Slice.readLE a.data i 8) != BitVec.ofNat 64 (Slice.readLE b.data i 8)) = true := by
            cases h : (BitVec.ofNat 64 (Slice.readLE a.data i 8) != BitVec.ofNat 64 (Slice.readLE b.data i 8))
            · exfalso; exact heq (by simpa using h)
            · rfl
          rw [ite_pos hne_b]
          exact ⟨i, hi, rfl, fun _ h1 h2 => by omega, Or.inr ⟨hlt, heq⟩⟩
      · have hge : BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 (lim - 8)) = false :=
          (slt_false_iff _ _).mpr (by omega)
        rw [ite_pos (by rw [hge]; decide)]
        exact ⟨i, hi, rfl, fun _ h1 h2 => by omega, Or.inl (by omega)⟩

private theorem cmp_bytes_loop1_spec (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt)
    (lim : Nat) (hlim : lim ≤ min a.len.toNat b.len.toNat) :
    ∀ (rem fuel i : Nat),
      i + rem = lim → rem < fuel →
      rt_w1d_cmp_bytes_loop_1 fuel (BitVec.ofNat 64 lim) a b (BitVec.ofNat 64 i) =
        let c := lexCmpFrom a.data b.data i rem
        if c != 0#64 then SRes.ok (Flow.ret c) () else SRes.ok (Flow.next (BitVec.ofNat 64 lim)) ()
  | 0, fuel, i, hsum, hfuel => by
    cases fuel with
    | zero => omega
    | succ f' =>
      have heq : i = lim := by omega
      subst i; have hlim_lt : lim < 2 ^ 63 := by have := toNat_lt_2pow63_of_nonneg a.len ha; omega
      have hli := ofNat_toInt_lt lim hlim_lt
      have hge : BitVec.slt (BitVec.ofNat 64 lim) (BitVec.ofNat 64 lim) = false := (slt_false_iff _ _).mpr (by omega)
      unfold rt_w1d_cmp_bytes_loop_1; rw [ite_pos (by rw [hge]; decide)]; rfl
  | rem + 1, fuel, i, hsum, hfuel => by
    cases fuel with
    | zero => omega
    | succ f' =>
      have hlim_lt : lim < 2 ^ 63 := by have := toNat_lt_2pow63_of_nonneg a.len ha; omega
      have hli := ofNat_toInt_lt lim hlim_lt; have hii := ofNat_toInt_lt i (by omega)
      have hlt : BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 lim) = true := (slt_iff_toInt_lt _ _).mpr (by omega)
      unfold rt_w1d_cmp_bytes_loop_1; rw [ite_neg (by rw [hlt]; decide)]
      rw [slice_load_some 1 a i (by omega) ha, slice_load_some 1 b i (by omega) hb]; dsimp only []
      have hr1a : Slice.readLE a.data i 1 = (a.data i).toNat := by simp [Slice.readLE]
      have hr1b : Slice.readLE b.data i 1 = (b.data i).toNat := by simp [Slice.readLE]
      rw [hr1a, hr1b]; have hba_lt : (a.data i).toNat < 256 := (a.data i).toBitVec.isLt
      have hbb_lt : (b.data i).toNat < 256 := (b.data i).toBitVec.isLt
      have hba_i := ofNat_toInt_lt (a.data i).toNat (by omega); have hbb_i := ofNat_toInt_lt (b.data i).toNat (by omega)
      unfold lexCmpFrom
      by_cases hne : a.data i ≠ b.data i
      · have hbv_ne : (BitVec.ofNat 64 (a.data i).toNat != BitVec.ofNat 64 (b.data i).toNat) = true := by
          cases h : (BitVec.ofNat 64 (a.data i).toNat != BitVec.ofNat 64 (b.data i).toNat)
          · exfalso; apply hne
            have heq : BitVec.ofNat 64 (a.data i).toNat = BitVec.ofNat 64 (b.data i).toNat := by simpa using h
            have hnat := congrArg BitVec.toNat heq
            rw [ofNat_toNat_lt _ (by omega), ofNat_toNat_lt _ (by omega)] at hnat
            exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
          · rfl
        rw [ite_pos hbv_ne, ite_pos hne]; by_cases hblt : (a.data i).toNat < (b.data i).toNat
        · rw [ite_pos ((slt_iff_toInt_lt _ _).mpr (by omega)), ite_pos hblt, ite_pos (by decide)]
        · rw [ite_neg (by rw [(slt_false_iff _ _).mpr (by omega)]; decide), ite_neg hblt, ite_pos (by decide)]
      · have heq : a.data i = b.data i := Classical.byContradiction hne
        rw [heq, ite_neg (by simp), ite_neg (show ¬(b.data i ≠ b.data i) from fun h => h rfl)]
        rw [ofNat_add_sWord1 i (by omega)]
        exact cmp_bytes_loop1_spec a b ha hb lim hlim rem f' (i + 1) (by omega) (by omega)

theorem cmp_bytes_eq_spec (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt) :
    rt_w1d_cmp_bytes a b = SRes.ok (lexCmpSpec a b) () := by
  have ha_lt := toNat_lt_2pow63_of_nonneg a.len ha; have hb_lt := toNat_lt_2pow63_of_nonneg b.len hb
  have ha_eq := toNat_eq_toInt_of_nonneg a.len ha; have hb_eq := toNat_eq_toInt_of_nonneg b.len hb
  let lim := min a.len.toNat b.len.toNat
  have hlim_word : (if BitVec.slt a.len b.len then a.len else b.len) = BitVec.ofNat 64 lim := by
    by_cases hlt : a.len.toInt < b.len.toInt
    · rw [ite_pos ((slt_iff_toInt_lt _ _).mpr hlt)]
      have hmin : lim = a.len.toNat := by omega
      rw [hmin, word_eq_ofNat_toNat]
    · rw [ite_neg (by rw [(slt_false_iff _ _).mpr (by omega)]; decide)]
      have hmin : lim = b.len.toNat := by omega
      rw [hmin, word_eq_ofNat_toNat]
  have hlim_i := ofNat_toInt_lt lim (by omega); have h8i : (sWord 8).toInt = 8 := rfl
  have h4i : (sWord 4).toInt = 4 := rfl; unfold rt_w1d_cmp_bytes; dsimp only []; rw [hlim_word]; by_cases h8 : 8 <= lim
  · rw [ite_pos ((sle_iff_toInt_le _ _).mpr (by omega))]
    have hlast : BitVec.ofNat 64 lim - sWord 8 = BitVec.ofNat 64 (lim - 8) := ofNat_sub_const lim 8 h8 (by omega)
    rw [hlast]; have hfuel : lim < defaultFuel := by unfold defaultFuel; omega
    have hs0 : sWord 0 = BitVec.ofNat 64 0 := rfl; rw [hs0]
    have .intro i' (.intro hi'lt (.intro hloop
        (.intro hall_pre hpost))) := cmp_bytes_loop0_spec a b ha hb h8 lim defaultFuel 0 (by omega) hfuel (by omega)
    rw [hloop]; dsimp only []; have hlast_i := ofNat_toInt_lt (lim - 8) (by omega)
    have hi'_i := ofNat_toInt_lt i' hi'lt
    -- Compute effective index j0 := min i' (lim - 8)
    let j0 := if lim - 8 < i' then lim - 8 else i'
    have hj0_eq : (if BitVec.slt (BitVec.ofNat 64 (lim - 8)) (BitVec.ofNat 64 i') then
        @SRes.ok (Flow Word Word) Unit (Flow.next (BitVec.ofNat 64 (lim - 8))) ()
      else @SRes.ok (Flow Word Word) Unit (Flow.next (BitVec.ofNat 64 i')) ()) =
        @SRes.ok (Flow Word Word) Unit (Flow.next (BitVec.ofNat 64 j0)) () := by
      by_cases hgt : lim - 8 < i'
      · rw [ite_pos ((slt_iff_toInt_lt _ _).mpr (by omega))]; dsimp only [j0]; rw [ite_pos hgt]
      · rw [ite_neg (by rw [(slt_false_iff _ _).mpr (by omega)]; decide)]; dsimp only [j0]; rw [ite_neg hgt]
    rw [hj0_eq]; dsimp only []; have hj0_le : j0 <= lim - 8 := by dsimp only [j0]; split <;> omega
    have hj0_pre : forall j, j < j0 -> a.data j = b.data j := fun j hj => hall_pre j (Nat.zero_le _)
        (by dsimp only [j0] at hj; split at hj <;> omega)
    rw [slice_load_some 8 a j0 (by omega) ha, slice_load_some 8 b j0 (by omega) hb]; dsimp only []
    let wa := BitVec.ofNat 64 (Slice.readLE a.data j0 8); let wb := BitVec.ofNat 64 (Slice.readLE b.data j0 8)
    by_cases hweq : wa = wb
    · have hxor0 : wa ^^^ wb = 0#64 := by rw [hweq, BitVec.xor_self]
      rw [hxor0, ite_neg (by decide)]; have h8eq := (readLE_eq_iff a.data b.data j0 8 (by omega)).mp hweq
      have hj0_is_last : j0 = lim - 8 := by
        rcases hpost with hge | ⟨hlt, hne⟩
        · dsimp only [j0]; split <;> omega
        · exfalso
          have hj_eq : j0 = i' := by dsimp only [j0]; rw [ite_neg (by omega)]
          dsimp only [wa, wb] at hweq; rw [hj_eq] at hweq; exact hne hweq
      have hall_lim : ∀ j < lim, a.data j = b.data j := by
        intro j hj; by_cases hjlt : j < j0
        · exact hj0_pre j hjlt
        · have := h8eq (j - j0) (by omega); rwa [show j0 + (j - j0) = j by omega] at this
      unfold lexCmpSpec
      have hzero : lexCmpFrom a.data b.data 0 lim = 0#64 :=
        lexCmpFrom_eq_zero_of_all_eq a.data b.data lim 0 (fun j hj => by simpa using hall_lim j hj)
      dsimp only []; rw [show min a.len.toNat b.len.toNat = lim from rfl, hzero]
      rw [ite_neg (show ¬((0#64 != 0#64) = true) by decide)]
    · have hxor_ne : (wa ^^^ wb != 0#64) = true := by
        cases h : (wa ^^^ wb != 0#64)
        · exfalso; apply hweq
          have h0 : wa ^^^ wb = 0#64 := by simpa using h
          have := congrArg (· ^^^ wb) h0
          simpa [BitVec.xor_assoc] using this
        · rfl
      rw [ite_pos hxor_ne]
      have hex8 : ∃ j < 8, a.data (j0 + j) ≠ b.data (j0 + j) := by
        by_cases h0 : a.data (j0 + 0) ≠ b.data (j0 + 0); exact ⟨0, by omega, h0⟩
        by_cases h1 : a.data (j0 + 1) ≠ b.data (j0 + 1); exact ⟨1, by omega, h1⟩
        by_cases h2 : a.data (j0 + 2) ≠ b.data (j0 + 2); exact ⟨2, by omega, h2⟩
        by_cases h3 : a.data (j0 + 3) ≠ b.data (j0 + 3); exact ⟨3, by omega, h3⟩
        by_cases h4 : a.data (j0 + 4) ≠ b.data (j0 + 4); exact ⟨4, by omega, h4⟩
        by_cases h5 : a.data (j0 + 5) ≠ b.data (j0 + 5); exact ⟨5, by omega, h5⟩
        by_cases h6 : a.data (j0 + 6) ≠ b.data (j0 + 6); exact ⟨6, by omega, h6⟩
        by_cases h7 : a.data (j0 + 7) ≠ b.data (j0 + 7); exact ⟨7, by omega, h7⟩
        exfalso; apply hweq
        exact (readLE_eq_iff a.data b.data j0 8 (by omega)).mpr (fun j hj => by
          match j with
          | 0 => exact Classical.byContradiction h0 | 1 => exact Classical.byContradiction h1
          | 2 => exact Classical.byContradiction h2 | 3 => exact Classical.byContradiction h3
          | 4 => exact Classical.byContradiction h4 | 5 => exact Classical.byContradiction h5
          | 6 => exact Classical.byContradiction h6 | 7 => exact Classical.byContradiction h7
          | _ + 8 => omega)
      obtain ⟨k, hk, hdiff, hprev⟩ := exists_first_diff_u8 a.data b.data j0 8 hex8
      have hba_diff : byteAt wa k ≠ byteAt wb k := by
        rw [byteAt_readLE_eq a.data j0 k hk, byteAt_readLE_eq b.data j0 k hk]
        intro h; exact hdiff (UInt8.eq_of_toBitVec_eq h)
      have hba_prev : ∀ i < k, byteAt wa i = byteAt wb i := fun i hi => by
        rw [byteAt_readLE_eq a.data j0 i (by omega), byteAt_readLE_eq b.data j0 i (by omega), hprev i hi]
      have hswar := cmp_bytes_swar_sound wa wb k hk hba_diff hba_prev; dsimp only [] at hswar
      rw [byteAt_readLE_eq a.data j0 k hk, byteAt_readLE_eq b.data j0 k hk] at hswar
      have hlow7 : sWord 9187201950435737471 = BitVec.ofNat 64 0x7f7f7f7f7f7f7f7f := rfl
      have hnot : (BitVec.ofNat 64 0x7f7f7f7f7f7f7f7f) ^^^ sWord (-1) = ~~~(BitVec.ofNat 64 0x7f7f7f7f7f7f7f7f) :=
        xor_neg1_eq_not _
      have hsub0 : ∀ z : Word, BitVec.ofNat 64 0 - z = -z := fun z => BitVec.zero_sub z
      have hshl1 : ∀ z : Word, sShl z (sWord 1) = z <<< 1 := fun z => rfl
      have h1s : sWord 1 = 1#64 := rfl; rw [hlow7, hnot, hsub0, hshl1, h1s]
      have hall_before : ∀ j < j0 + k, a.data j = b.data j := by
        intro j hj; by_cases hlt : j < j0
        · exact hj0_pre j hlt
        · have := hprev (j - j0) (by omega); rwa [show j0 + (j - j0) = j by omega] at this
      have hspec : lexCmpFrom a.data b.data 0 lim =
          if (a.data (j0 + k)).toNat < (b.data (j0 + k)).toNat then sWord (-1) else sWord 1 := by
        simpa using lexCmpFrom_first_diff a.data b.data 0 (j0 + k) lim (by omega)
          (by simpa using hdiff) (fun j hj => by simpa using hall_before j hj)
      unfold lexCmpSpec; dsimp only []; rw [show min a.len.toNat b.len.toNat = lim from rfl, hspec]
      change SRes.ok (if BitVec.ult (wa &&& _) (wb &&& _) = true then sWord (-1) else 1#64) () = _; rw [hswar]
      by_cases hblt : (a.data (j0 + k)).toNat < (b.data (j0 + k)).toNat
      · simp [hblt, sWord]
      · simp [hblt, sWord]
  · rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
    have hfuel : lim < defaultFuel := by unfold defaultFuel; omega
    have hs0 : sWord 0 = BitVec.ofNat 64 0 := rfl; have hs4 : sWord 4 = BitVec.ofNat 64 4 := rfl; by_cases h4 : 4 <= lim
    · rw [ite_neg (by rw [(sle_iff_toInt_le _ _).mpr (by omega)]; decide)]
      rw [hs0, slice_load_some 4 a 0 (by omega) ha, slice_load_some 4 b 0 (by omega) hb]; dsimp only []
      by_cases h4eq : BitVec.ofNat 64 (Slice.readLE a.data 0 4) = BitVec.ofNat 64 (Slice.readLE b.data 0 4)
      · rw [ite_pos (by rw [h4eq]; exact beq_self_eq_true _)]; dsimp only []
        rw [hs4, cmp_bytes_loop1_spec a b ha hb lim (Nat.le_refl _) (lim - 4) defaultFuel 4 (by omega) (by omega)]
        have hall4 := (readLE_eq_iff a.data b.data 0 4 (by omega)).mp h4eq
        have hshift : lexCmpFrom a.data b.data 0 lim = lexCmpFrom a.data b.data 4 (lim - 4) := by
          have hsp : lim = 4 + (lim - 4) := by omega
          rw [hsp]; simpa using lexCmpFrom_shift a.data b.data 4 (lim - 4) 0 hall4
        unfold lexCmpSpec; dsimp only []; rw [show min a.len.toNat b.len.toNat = lim from rfl, hshift]
        cases hne : (lexCmpFrom a.data b.data 4 (lim - 4) != 0#64)
        · simp [sWord]
        · simp
      . have hbf : (BitVec.ofNat 64 (Slice.readLE a.data 0 4) == BitVec.ofNat 64
          (Slice.readLE b.data 0 4)) = false := beq_false_of_ne h4eq
        rw [ite_neg (by rw [hbf]; decide)]; dsimp only []
        rw [cmp_bytes_loop1_spec a b ha hb lim (Nat.le_refl _) lim defaultFuel 0 (by omega) hfuel]
        unfold lexCmpSpec; dsimp only []; rw [show min a.len.toNat b.len.toNat = lim from rfl]
        cases hne : (lexCmpFrom a.data b.data 0 lim != 0#64)
        · simp [sWord]
        · simp
    · rw [ite_pos (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
      dsimp only []; rw [ite_neg (by decide)]; dsimp only []
      rw [hs0, cmp_bytes_loop1_spec a b ha hb lim (Nat.le_refl _) lim defaultFuel 0 (by omega) hfuel]
      unfold lexCmpSpec; dsimp only []; rw [show min a.len.toNat b.len.toNat = lim from rfl]
      cases hne : (lexCmpFrom a.data b.data 0 lim != 0#64)
      · simp [sWord]
      · simp

theorem cmp_bytes_never_traps (a b : Slice) :
    ∃ v, rt_w1d_cmp_bytes a b = SRes.ok v () ∧ (v = sWord (-1) ∨ v = 0#64 ∨ v = 1#64) := by
  by_cases hnn : 0 ≤ a.len.toInt ∧ 0 ≤ b.len.toInt
  · rw [cmp_bytes_eq_spec a b hnn.1 hnn.2]
    refine ⟨lexCmpSpec a b, rfl, ?_⟩
    have hlex : ∀ n pos, lexCmpFrom a.data b.data pos n = sWord (-1) ∨
        lexCmpFrom a.data b.data pos n = 0#64 ∨ lexCmpFrom a.data b.data pos n = 1#64 := by
      intro n; induction n with
      | zero => intro _; exact Or.inr (Or.inl rfl)
      | succ n ih =>
        intro pos; unfold lexCmpFrom; split
        · split
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · exact ih (pos + 1)
    unfold lexCmpSpec; dsimp only []; split
    · exact hlex _ 0
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
  · unfold rt_w1d_cmp_bytes; dsimp only []
    have hlim_neg : (if BitVec.slt a.len b.len then a.len else b.len).toInt < 0 := by
      by_cases hlt : a.len.toInt < b.len.toInt
      · rw [ite_pos ((slt_iff_toInt_lt _ _).mpr hlt)]; omega
      · rw [ite_neg (by rw [(slt_false_iff _ _).mpr (by omega)]; decide)]; omega
    have h8i : (sWord 8).toInt = 8 := rfl; have h4i : (sWord 4).toInt = 4 := rfl; have h0i : (sWord 0).toInt = 0 := rfl
    rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
    rw [ite_pos (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]; dsimp only []
    rw [ite_neg (by decide)]; dsimp only []
    have hdf : defaultFuel = (defaultFuel - 1) + 1 := by unfold defaultFuel; omega
    rw [hdf]; unfold rt_w1d_cmp_bytes_loop_1; rw [ite_pos (by rw [(slt_false_iff _ _).mpr (by omega)]; decide)]
    dsimp only []; split
    · exact ⟨sWord (-1), rfl, Or.inl rfl⟩
    · split
      · exact ⟨1#64, rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨0#64, rfl, Or.inr (Or.inl rfl)⟩

theorem cmp_bytes_refl (a : Slice) :
    rt_w1d_cmp_bytes a a = SRes.ok 0#64 () := by
  have hlt_self : BitVec.slt a.len a.len = false := (slt_false_iff _ _).mpr (by omega); by_cases ha : 0 <= a.len.toInt
  · rw [cmp_bytes_eq_spec a a ha ha]
    unfold lexCmpSpec; dsimp only []; rw [lexCmpFrom_eq_zero_of_all_eq a.data a.data _ 0 (fun _ _ => rfl), hlt_self]
    rfl
  · unfold rt_w1d_cmp_bytes; dsimp only []
    have h8i : (sWord 8).toInt = 8 := rfl; have h4i : (sWord 4).toInt = 4 := rfl; have h0i : (sWord 0).toInt = 0 := rfl
    rw [hlt_self]; simp only [Bool.false_eq_true, ite_false]
    rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
    rw [ite_pos (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]; dsimp only []
    rw [ite_neg (by decide)]; dsimp only []
    have hdf : defaultFuel = (defaultFuel - 1) + 1 := by unfold defaultFuel; omega
    rw [hdf]; unfold rt_w1d_cmp_bytes_loop_1; rw [ite_pos (by rw [(slt_false_iff _ _).mpr (by omega)]; decide)]; rfl

private theorem lexCmpFrom_antisym (da db : Nat → UInt8) :
    ∀ n pos, lexCmpFrom db da pos n = -(lexCmpFrom da db pos n)
  | 0, _ => by unfold lexCmpFrom; decide
  | n + 1, pos => by
    unfold lexCmpFrom
    by_cases hne : da pos ≠ db pos
    · have hne' : db pos ≠ da pos := fun h => hne h.symm
      rw [ite_pos hne, ite_pos hne']
      have hnat_ne : Not ((da pos).toNat = (db pos).toNat) := fun h => hne (UInt8.eq_of_toBitVec_eq
          (BitVec.eq_of_toNat_eq h))
      by_cases hlt : (da pos).toNat < (db pos).toNat
      · rw [ite_pos hlt, ite_neg (by omega)]; decide
      · rw [ite_neg hlt, ite_pos (by omega)]; decide
    · have heq : da pos = db pos := Classical.byContradiction hne
      rw [heq, ite_neg (fun h => h rfl), ite_neg (fun h => h rfl)]; exact lexCmpFrom_antisym da db n (pos + 1)

theorem cmp_bytes_antisym (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt) :
    rt_w1d_cmp_bytes b a = SRes.ok (-(lexCmpSpec a b)) () := by
  rw [cmp_bytes_eq_spec b a hb ha]; congr 1; unfold lexCmpSpec; dsimp only []
  rw [Nat.min_comm, lexCmpFrom_antisym a.data b.data]
  by_cases h0 : lexCmpFrom a.data b.data 0 (min a.len.toNat b.len.toNat) = 0#64
  · rw [h0, show -(0#64 : Word) = 0#64 from rfl,
        ite_neg (show ¬((0#64 != 0#64) = true) by decide),
        ite_neg (show ¬((0#64 != 0#64) = true) by decide)]
    by_cases hlt : a.len.toInt < b.len.toInt
    · have hab : BitVec.slt a.len b.len = true := (slt_iff_toInt_lt _ _).mpr hlt
      have hba : BitVec.slt b.len a.len = false := (slt_false_iff _ _).mpr (by omega); simp only [hab, hba]; decide
    · by_cases hgt : b.len.toInt < a.len.toInt
      · have hba : BitVec.slt b.len a.len = true := (slt_iff_toInt_lt _ _).mpr hgt
        have hab : BitVec.slt a.len b.len = false := (slt_false_iff _ _).mpr (by omega); simp only [hab, hba]; decide
      · have hab : BitVec.slt a.len b.len = false := (slt_false_iff _ _).mpr (by omega)
        have hba : BitVec.slt b.len a.len = false := (slt_false_iff _ _).mpr (by omega); simp only [hab, hba]; decide
  · have hne1 : (lexCmpFrom a.data b.data 0 (min a.len.toNat b.len.toNat) != 0#64) = true := by
      cases h : (lexCmpFrom a.data b.data 0 (min a.len.toNat b.len.toNat) != 0#64)
      · exfalso; exact h0 (by simpa using h)
      · rfl
    have hne2 : (-(lexCmpFrom a.data b.data 0 (min a.len.toNat b.len.toNat)) != 0#64) = true := by
      cases h : (-(lexCmpFrom a.data b.data 0 (min a.len.toNat b.len.toNat)) != 0#64)
      · exfalso; apply h0
        have hneg0 : -(lexCmpFrom a.data b.data 0 (min a.len.toNat b.len.toNat)) = 0#64 := by simpa using h
        have := congrArg (fun x => -x) hneg0; simpa using this
      · rfl
    rw [ite_pos hne1, ite_pos hne2]

theorem cmp_bytes_prefix_tiebreak (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt)
    (hpre : ∀ j < min a.len.toNat b.len.toNat, a.data j = b.data j) :
    rt_w1d_cmp_bytes a b =
      SRes.ok (if BitVec.slt a.len b.len then sWord (-1) else if BitVec.slt b.len a.len then 1#64 else 0#64) () := by
  rw [cmp_bytes_eq_spec a b ha hb]; unfold lexCmpSpec; dsimp only []
  rw [lexCmpFrom_eq_zero_of_all_eq a.data b.data _ 0 (fun j hj => by simpa using hpre j hj)]
  rw [ite_neg (by decide)]; rfl

theorem cmp_bytes_unsigned_high_bytes (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt)
    (k : Nat) (hk : k < min a.len.toNat b.len.toNat)
    (hprev : ∀ j < k, a.data j = b.data j)
    (h7f : a.data k = UInt8.ofNat 0x7f) (h80 : b.data k = UInt8.ofNat 0x80) :
    rt_w1d_cmp_bytes a b = SRes.ok (sWord (-1)) () := by
  rw [cmp_bytes_eq_spec a b ha hb]; unfold lexCmpSpec; dsimp only []
  have hdiff : a.data k ≠ b.data k := by rw [h7f, h80]; decide
  have hlt : (a.data k).toNat < (b.data k).toNat := by rw [h7f, h80]; decide
  rw [lexCmpFrom_first_diff a.data b.data 0 k _ hk (by simpa using hdiff) (fun j hj => by simpa using hprev j hj)]
  simp [hlt, sWord]

theorem cmp_bytes_unsigned_high_bytes_80_lt_ff (a b : Slice) (ha : 0 ≤ a.len.toInt) (hb : 0 ≤ b.len.toInt)
    (k : Nat) (hk : k < min a.len.toNat b.len.toNat)
    (hprev : ∀ j < k, a.data j = b.data j)
    (h80 : a.data k = UInt8.ofNat 0x80) (hff : b.data k = UInt8.ofNat 0xff) :
    rt_w1d_cmp_bytes a b = SRes.ok (sWord (-1)) () := by
  rw [cmp_bytes_eq_spec a b ha hb]; unfold lexCmpSpec; dsimp only []
  have hdiff : a.data k ≠ b.data k := by rw [h80, hff]; decide
  have hlt : (a.data k).toNat < (b.data k).toNat := by rw [h80, hff]; decide
  rw [lexCmpFrom_first_diff a.data b.data 0 k _ hk (by simpa using hdiff) (fun j hj => by simpa using hprev j hj)]
  simp [hlt, sWord]

-- =============================================================================
-- Section 4: rt_w1d_find_byte_raw (8-Byte SWAR Zero-Lane Loop + Scalar Tail)
-- =============================================================================

def findByteSpec (data : Nat → UInt8) (pos limit : Nat) (target : UInt8) : Word :=
  if h : pos < limit then
    if data pos = target then BitVec.ofNat 64 pos
    else findByteSpec data (pos + 1) limit target
  else sWord (-1)
termination_by limit - pos

private theorem findByteSpec_ge (data : Nat → UInt8) (pos limit : Nat) (target : UInt8) (h : limit ≤ pos) :
    findByteSpec data pos limit target = sWord (-1) := by
  unfold findByteSpec; rw [dite_neg (by omega)]

private theorem findByteSpec_step_hit (data : Nat → UInt8) (pos limit : Nat) (target : UInt8)
    (hlt : pos < limit) (hhit : data pos = target) :
    findByteSpec data pos limit target = BitVec.ofNat 64 pos := by
  unfold findByteSpec; rw [dite_pos hlt, ite_pos hhit]

private theorem findByteSpec_step_miss (data : Nat → UInt8) (pos limit : Nat) (target : UInt8)
    (hlt : pos < limit) (hmiss : data pos ≠ target) :
    findByteSpec data pos limit target = findByteSpec data (pos + 1) limit target := by
  conv => lhs; unfold findByteSpec
  rw [dite_pos hlt, ite_neg hmiss]

private theorem findByteSpec_skip (data : Nat → UInt8) (limit : Nat) (target : UInt8) :
    ∀ k pos, pos + k ≤ limit → (∀ j < k, data (pos + j) ≠ target) →
      findByteSpec data pos limit target = findByteSpec data (pos + k) limit target
  | 0, pos, _, _ => by simp
  | k + 1, pos, hle, hmiss => by
    rw [findByteSpec_step_miss data pos limit target (by omega) (by simpa using hmiss 0 (Nat.zero_lt_succ k))]
    rw [findByteSpec_skip data limit target k (pos + 1) (by omega) (fun j hj => by
      have := hmiss (j + 1) (Nat.succ_lt_succ hj); rwa [show pos + (j + 1) = pos + 1 + j by omega] at this)]
    congr 1; omega

private theorem byteAt_pat_broadcast_b (b : BitVec 8) (k : Nat) (hk : k < 8) :
    byteAt (b.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) k = b := by
  have hall : ∀ x : BitVec 8,
      (byteAt (x.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) 0 == x &&
       byteAt (x.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) 1 == x &&
       byteAt (x.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) 2 == x &&
       byteAt (x.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) 3 == x &&
       byteAt (x.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) 4 == x &&
       byteAt (x.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) 5 == x &&
       byteAt (x.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) 6 == x &&
       byteAt (x.zeroExtend 64 * BitVec.ofNat 64 0x0101010101010101) 7 == x) = true :=
    forall_byte_of_checkBytes _ rfl
  have hb := hall b; simp only [Bool.and_eq_true, beq_iff_eq] at hb; match k with
  | 0 => exact hb.1.1.1.1.1.1.1
  | 1 => exact hb.1.1.1.1.1.1.2
  | 2 => exact hb.1.1.1.1.1.2
  | 3 => exact hb.1.1.1.1.2
  | 4 => exact hb.1.1.1.2
  | 5 => exact hb.1.1.2
  | 6 => exact hb.1.2
  | 7 => exact hb.2
  | _ + 8 => omega

private theorem byteAt_pat_broadcast (target : Word) (ht : target.toNat ≤ 255) (k : Nat) (hk : k < 8) :
    byteAt (target * sWord 72340172838076673) k = target.setWidth 8 := by
  have h1s : sWord 72340172838076673 = BitVec.ofNat 64 0x0101010101010101 := rfl
  have hze : (target.setWidth 8).zeroExtend 64 = target := by
    apply BitVec.eq_of_toNat_eq; change (BitVec.setWidth 64 (target.setWidth 8)).toNat = target.toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  conv => lhs; rw [h1s, ← hze]
  exact byteAt_pat_broadcast_b (target.setWidth 8) k hk

private theorem find_byte_loop1_spec (bytes : Slice) (hlen : 0 ≤ bytes.len.toInt) (target : Word) (ht : target.toNat ≤ 255) :
    ∀ (rem fuel i : Nat),
      bytes.len.toNat ≤ i + rem → rem < fuel → i < 2 ^ 63 →
      rt_w1d_find_byte_raw_loop_1 fuel bytes.len target bytes (BitVec.ofNat 64 i) =
        let res := findByteSpec bytes.data i bytes.len.toNat (UInt8.ofNat target.toNat)
        if res != sWord (-1) then SRes.ok (Flow.ret res) () else SRes.ok (Flow.next (BitVec.ofNat 64 (max i bytes.len.toNat))) ()
  | 0, fuel, i, hrem, hfuel, hi => by
    cases fuel with
    | zero => omega
    | succ f' =>
      have hn_eq := toNat_eq_toInt_of_nonneg bytes.len hlen; have hi_i := ofNat_toInt_lt i hi
      have hge : BitVec.slt (BitVec.ofNat 64 i) bytes.len = false := (slt_false_iff _ _).mpr (by omega)
      unfold rt_w1d_find_byte_raw_loop_1; rw [ite_pos (by rw [hge]; decide)]
      rw [findByteSpec_ge bytes.data i bytes.len.toNat _ (by omega)]; rw [ite_neg (by decide)]
      have hmax : max i bytes.len.toNat = i := by omega
      rw [hmax]
  | rem + 1, fuel, i, hrem, hfuel, hi => by
    cases fuel with
    | zero => omega
    | succ f' =>
      have hn_lt := toNat_lt_2pow63_of_nonneg bytes.len hlen; have hn_eq := toNat_eq_toInt_of_nonneg bytes.len hlen
      have hi_i := ofNat_toInt_lt i hi; unfold rt_w1d_find_byte_raw_loop_1; by_cases hlt : i < bytes.len.toNat
      · have hst : BitVec.slt (BitVec.ofNat 64 i) bytes.len = true := (slt_iff_toInt_lt _ _).mpr (by omega)
        rw [ite_neg (by rw [hst]; decide)]; rw [slice_load_some 1 bytes i (by omega) hlen]; dsimp only []
        have hr1 : Slice.readLE bytes.data i 1 = (bytes.data i).toNat := by simp [Slice.readLE]
        rw [hr1]; have hbi_lt : (bytes.data i).toNat < 256 := (bytes.data i).toBitVec.isLt
        by_cases hhit : bytes.data i = UInt8.ofNat target.toNat
        · have heq : BitVec.ofNat 64 (bytes.data i).toNat = target := by
            apply BitVec.eq_of_toNat_eq; rw [ofNat_toNat_lt _ (by omega), hhit, uint8_ofNat_toNat_lt _ (by omega)]
          rw [ite_pos (by rw [heq]; exact beq_self_eq_true _)]
          rw [findByteSpec_step_hit bytes.data i bytes.len.toNat _ hlt hhit]
          have hne_m1 : (BitVec.ofNat 64 i != sWord (-1)) = true := by
            cases h : (BitVec.ofNat 64 i != sWord (-1))
            · exfalso
              have he : BitVec.ofNat 64 i = sWord (-1) := by simpa using h
              have := congrArg BitVec.toNat he; rw [ofNat_toNat_lt i (by omega)] at this
              have hm1 : (sWord (-1)).toNat = 2 ^ 64 - 1 := rfl; omega
            · rfl
          rw [ite_pos hne_m1]
        · have hne : (BitVec.ofNat 64 (bytes.data i).toNat == target) = false := by
            cases h : (BitVec.ofNat 64 (bytes.data i).toNat == target)
            · rfl
            · exfalso; apply hhit
              have heq := beq_iff_eq.mp h; have hnat := congrArg BitVec.toNat heq
              rw [ofNat_toNat_lt _ (by omega)] at hnat; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              change (bytes.data i).toNat = (UInt8.ofNat target.toNat).toNat
              rw [hnat, uint8_ofNat_toNat_lt _ (by omega)]
          rw [ite_neg (by rw [hne]; decide)]; rw [ofNat_add_sWord1 i (by omega)]
          rw [findByteSpec_step_miss bytes.data i bytes.len.toNat _ hlt hhit]
          rw [find_byte_loop1_spec bytes hlen target ht rem f' (i + 1) (by omega) (by omega) (by omega)]
          have hmax : max (i + 1) bytes.len.toNat = max i bytes.len.toNat := by omega
          rw [hmax]
      · have hge : BitVec.slt (BitVec.ofNat 64 i) bytes.len = false := (slt_false_iff _ _).mpr (by omega)
        rw [ite_pos (by rw [hge]; decide)]; rw [findByteSpec_ge bytes.data i bytes.len.toNat _ (by omega)]
        rw [ite_neg (by decide)]; have hmax : max i bytes.len.toNat = i := by omega
        rw [hmax]

private theorem find_byte_loop0_spec (bytes : Slice) (h8 : 8 ≤ bytes.len.toInt) (target : Word) (ht : target.toNat ≤ 255) :
    let ones := sWord 72340172838076673
    let highs := sWord (-9187201950435737472)
    let last := bytes.len - sWord 8
    let pat := target * ones
    ∀ (rem fuel i : Nat),
      bytes.len.toNat ≤ i + 8 * rem → rem < fuel → i < 2 ^ 63 →
      (∃ i' : Nat, i' < 2 ^ 63 ∧
        rt_w1d_find_byte_raw_loop_0 fuel highs last ones pat bytes (BitVec.ofNat 64 i) =
          SRes.ok (Flow.next (BitVec.ofNat 64 i')) () ∧
        findByteSpec bytes.data i bytes.len.toNat (UInt8.ofNat target.toNat) =
          findByteSpec bytes.data i' bytes.len.toNat (UInt8.ofNat target.toNat)) ∨
      (rt_w1d_find_byte_raw_loop_0 fuel highs last ones pat bytes (BitVec.ofNat 64 i) =
        SRes.ok (Flow.ret (findByteSpec bytes.data i bytes.len.toNat (UInt8.ofNat target.toNat))) () ∧
       findByteSpec bytes.data i bytes.len.toNat (UInt8.ofNat target.toNat) ≠ sWord (-1)) := by
  intro ones highs last pat rem; induction rem with
  | zero =>
    intro fuel i hrem hfuel hi; cases fuel with
    | zero => omega
    | succ f' =>
      have hn_lt := toNat_lt_2pow63_of_nonneg bytes.len (by omega)
      have hn_eq := toNat_eq_toInt_of_nonneg bytes.len (by omega)
      have hlast : last = BitVec.ofNat 64 (bytes.len.toNat - 8) := word_sub_sWord bytes.len 8 (by omega) (by omega)
      have hli : last.toInt = ((bytes.len.toNat - 8 : Nat) : Int) := by rw [hlast]; exact ofNat_toInt_lt _ (by omega)
      have hii := ofNat_toInt_lt i hi
      have hgt : BitVec.sle (BitVec.ofNat 64 i) last = false := (sle_false_iff _ _).mpr (by omega)
      unfold rt_w1d_find_byte_raw_loop_0; rw [ite_pos (by rw [hgt]; decide)]
      exact Or.inl ⟨i, hi, rfl, rfl⟩
  | succ rem ih =>
    intro fuel i hrem hfuel hi; cases fuel with
    | zero => omega
    | succ f' =>
      have hn_lt := toNat_lt_2pow63_of_nonneg bytes.len (by omega)
      have hn_eq := toNat_eq_toInt_of_nonneg bytes.len (by omega)
      have hlast : last = BitVec.ofNat 64 (bytes.len.toNat - 8) := word_sub_sWord bytes.len 8 (by omega) (by omega)
      have hli : last.toInt = ((bytes.len.toNat - 8 : Nat) : Int) := by rw [hlast]; exact ofNat_toInt_lt _ (by omega)
      have hii := ofNat_toInt_lt i hi; unfold rt_w1d_find_byte_raw_loop_0; by_cases hle : i <= bytes.len.toNat - 8
      · have hst : BitVec.sle (BitVec.ofNat 64 i) last = true := (sle_iff_toInt_le _ _).mpr (by omega)
        rw [ite_neg (by rw [hst]; decide)]; rw [slice_load_some 8 bytes i (by omega) (by omega)]; dsimp only []
        let w := BitVec.ofNat 64 (Slice.readLE bytes.data i 8); let x := w ^^^ pat
        have hx_byte : ∀ k < 8, byteAt x k = (bytes.data (i + k)).toBitVec ^^^ target.setWidth 8 := fun k hk => by
          dsimp only [x, w, pat]
          rw [byteAt_xor, byteAt_readLE_eq bytes.data i k hk, byteAt_pat_broadcast target ht k hk]
        have hx_zero_iff : ∀ k < 8, byteAt x k = 0#8 ↔ bytes.data (i + k) = UInt8.ofNat target.toNat := by
          intro k hk; rw [hx_byte k hk]; constructor
          · intro hz
            have heq : (bytes.data (i + k)).toBitVec = target.setWidth 8 := by
              have := congrArg (· ^^^ target.setWidth 8) hz
              simpa [BitVec.xor_assoc] using this
            apply UInt8.eq_of_toBitVec_eq; rw [heq]; apply BitVec.eq_of_toNat_eq
            change (target.setWidth 8).toNat = (UInt8.ofNat target.toNat).toNat
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), uint8_ofNat_toNat_lt _ (by omega)]
          · intro heq
            have hbv : (bytes.data (i + k)).toBitVec = target.setWidth 8 := by
              apply BitVec.eq_of_toNat_eq; change (bytes.data (i + k)).toNat = (target.setWidth 8).toNat
              rw [heq, uint8_ofNat_toNat_lt _ (by omega), BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            rw [hbv, BitVec.xor_self]
        have hones : ones = BitVec.ofNat 64 0x0101010101010101 := rfl
        have hhighs : highs = BitVec.ofNat 64 0x8080808080808080 := rfl
        have hnotx : x ^^^ sWord (-1) = ~~~x := xor_neg1_eq_not x; rw [hnotx]
        by_cases hex : ∃ j < 8, bytes.data (i + j) = UInt8.ofNat target.toNat
        · -- Find minimum index k < 8 with bytes.data (i + k) = target
          have hmin : ∃ k < 8, bytes.data (i + k) = UInt8.ofNat target.toNat ∧
              ∀ j < k, bytes.data (i + j) ≠ UInt8.ofNat target.toNat := by
            by_cases h0 : bytes.data (i + 0) = UInt8.ofNat target.toNat
            exact .intro 0 (.intro (by omega) (.intro h0 (fun _ h => by omega)))
            by_cases h1 : bytes.data (i + 1) = UInt8.ofNat target.toNat
            exact .intro 1 (.intro (by omega) (.intro h1 (fun j h => by match j with | 0 => exact h0 | _ + 1 => omega)))
            by_cases h2 : bytes.data (i + 2) = UInt8.ofNat target.toNat
            exact .intro 2 (.intro (by omega) (.intro h2
                (fun j h => by match j with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega)))
            by_cases h3 : bytes.data (i + 3) = UInt8.ofNat target.toNat
            exact .intro 3 (.intro (by omega) (.intro h3
                (fun j h => by match j with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega)))
            by_cases h4 : bytes.data (i + 4) = UInt8.ofNat target.toNat
            exact .intro 4 (.intro (by omega) (.intro h4
                (fun j h => by match j with
                  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => omega)))
            by_cases h5 : bytes.data (i + 5) = UInt8.ofNat target.toNat
            exact .intro 5 (.intro (by omega) (.intro h5
                (fun j h => by match j with
                  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | _ + 5 => omega)))
            by_cases h6 : bytes.data (i + 6) = UInt8.ofNat target.toNat
            exact .intro 6 (.intro (by omega) (.intro h6
                (fun j h => by match j with
                  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
                  | _ + 6 => omega)))
            obtain ⟨j, hj, hh⟩ := hex
            have h7 : bytes.data (i + 7) = UInt8.ofNat target.toNat := by
              match j with | 0 => exact absurd hh h0 | 1 => exact absurd hh h1 | 2 => exact absurd hh h2 | 3 => exact absurd hh h3 | 4 => exact absurd hh h4 | 5 => exact absurd hh h5 | 6 => exact absurd hh h6 | 7 => exact hh | _ + 8 => omega
            exact .intro 7 (.intro (by omega) (.intro h7
                (fun j h => by match j with
                  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
                  | 6 => exact h6 | _ + 7 => omega)))
          obtain ⟨k, hk, hhit_k, hprev_k⟩ := hmin
          have ⟨hne_hit, hctz_k⟩ := find_byte_swar_first_zero x k hk ((hx_zero_iff k hk).mpr hhit_k)
            (fun j hj hz => hprev_k j hj ((hx_zero_iff j (by omega)).mp hz))
          have hhit_b : (((x - ones) &&& ~~~x &&& highs) != sWord 0) = true := by
            cases h : (((x - ones) &&& ~~~x &&& highs) != sWord 0)
            · exfalso; exact hne_hit (by simpa [hones, hhighs, sWord] using h)
            · rfl
          rw [ite_pos hhit_b]
          have hshr : sShr (sCtz ((x - ones) &&& ~~~x &&& highs)) (sWord 3) = BitVec.ofNat 64 k := by
            apply BitVec.eq_of_toNat_eq; unfold sShr; have h3 : (sWord 3).toNat % 64 = 3 := rfl
            rw [h3, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ofNat_toNat_lt k (by omega)]
            simpa [hones, hhighs] using hctz_k
          rw [hshr, ofNat_add_const i k (by omega)]
          have hspec : findByteSpec bytes.data i bytes.len.toNat (UInt8.ofNat target.toNat) = BitVec.ofNat 64 (i + k) := by
            rw [findByteSpec_skip bytes.data bytes.len.toNat _ k i (by omega) hprev_k]
            exact findByteSpec_step_hit bytes.data (i + k) bytes.len.toNat _ (by omega) hhit_k
          rw [hspec]; refine Or.inr (.intro rfl (fun h => ?_)); have := congrArg BitVec.toNat h
          rw [ofNat_toNat_lt (i + k) (by omega)] at this; have hm1 : (sWord (-1)).toNat = 2 ^ 64 - 1 := rfl; omega
        · have hall_miss : ∀ j < 8, bytes.data (i + j) ≠ UInt8.ofNat target.toNat := fun j hj h => hex ⟨j, hj, h⟩
          have hhit0 : (x - ones) &&& ~~~x &&& highs = 0#64 :=
            find_byte_swar_no_zero x (fun j hj hz => hall_miss j hj ((hx_zero_iff j hj).mp hz))
          rw [hhit0, ite_neg (by decide)]; rw [ofNat_add_sWord8 i (by omega)]
          have hskip := findByteSpec_skip bytes.data bytes.len.toNat (UInt8.ofNat target.toNat) 8 i (by omega) hall_miss
          rw [hskip]; exact ih f' (i + 8) (by omega) (by omega) (by omega)
      · have hgt : BitVec.sle (BitVec.ofNat 64 i) last = false := (sle_false_iff _ _).mpr (by omega)
        rw [ite_pos (by rw [hgt]; decide)]; exact Or.inl (.intro i (.intro hi (.intro rfl rfl)))

theorem find_byte_raw_rejects_invalid_target (bytes : Slice) (start target : Word)
    (hbad : 255 < target.toNat) :
    rt_w1d_find_byte_raw bytes start target = SRes.ok (sWord (-1)) () := by
  unfold rt_w1d_find_byte_raw; have h255 : (sWord 255).toNat = 255 := rfl
  have hc : BitVec.ult (sWord 255) target = true := (ult_iff_toNat_lt _ _).mpr (by omega); rw [ite_pos hc]

theorem find_byte_raw_clamps_negative_start (bytes : Slice) (start target : Word)
    (hneg : start.toInt < 0) :
    rt_w1d_find_byte_raw bytes start target = rt_w1d_find_byte_raw bytes 0#64 target := by
  unfold rt_w1d_find_byte_raw; dsimp only []; have h0 : (sWord 0).toInt = 0 := rfl
  have ht : BitVec.slt start (sWord 0) = true := (slt_iff_toInt_lt _ _).mpr (by omega)
  have hf : BitVec.slt 0#64 (sWord 0) = false := by decide
  rw [ht, hf]; rfl

theorem find_byte_raw_eq_spec (bytes : Slice) (start target : Word)
    (hlen : 0 ≤ bytes.len.toInt) (ht : target.toNat ≤ 255) :
    let s0 := if start.toInt < 0 then 0 else start.toNat
    rt_w1d_find_byte_raw bytes start target =
      SRes.ok (findByteSpec bytes.data s0 bytes.len.toNat (UInt8.ofNat target.toNat)) () := by
  dsimp only []; unfold rt_w1d_find_byte_raw; dsimp only []; have h255 : (sWord 255).toNat = 255 := rfl
  have hok : BitVec.ult (sWord 255) target = false := (ult_false_iff _ _).mpr (by omega)
  rw [ite_neg (by rw [hok]; decide)]; let s0 := if start.toInt < 0 then 0 else start.toNat
  have hs0_lt : s0 < 2 ^ 63 := by
    dsimp only [s0]; split
    · omega
    · rename_i hge; exact toNat_lt_2pow63_of_nonneg start (by omega)
  have hs0_word : (if BitVec.slt start (sWord 0) then sWord 0 else start) = BitVec.ofNat 64 s0 := by
    have h0 : (sWord 0).toInt = 0 := rfl; dsimp only [s0]; by_cases hneg : start.toInt < 0
    · rw [ite_pos ((slt_iff_toInt_lt _ _).mpr (by omega)), ite_pos hneg]; rfl
    · rw [ite_neg (by rw [(slt_false_iff _ _).mpr (by omega)]; decide), ite_neg hneg, word_eq_ofNat_toNat]
  rw [hs0_word]; have hn_lt := toNat_lt_2pow63_of_nonneg bytes.len hlen
  have hfuel : bytes.len.toNat < defaultFuel := by unfold defaultFuel; omega
  have h8i : (sWord 8).toInt = 8 := rfl; by_cases h8 : 8 <= bytes.len.toInt
  · rw [ite_pos ((sle_iff_toInt_le _ _).mpr (by omega))]
    rcases find_byte_loop0_spec bytes h8 target ht bytes.len.toNat defaultFuel s0 (by omega) hfuel hs0_lt with
      ⟨i', hi'lt, hloop, hsame⟩ | ⟨hloop, _⟩
    · rw [hloop]; dsimp only []
      rw [find_byte_loop1_spec bytes hlen target ht bytes.len.toNat defaultFuel i' (by omega) hfuel hi'lt]
      dsimp only []; rw [<- hsame]
      cases hne : (findByteSpec bytes.data s0 bytes.len.toNat (UInt8.ofNat target.toNat) != sWord (-1))
      · have heq : findByteSpec bytes.data s0 bytes.len.toNat (UInt8.ofNat target.toNat) = sWord (-1) := by simpa using hne
        change SRes.ok (sWord (-1)) () = SRes.ok (findByteSpec bytes.data s0 bytes.len.toNat (UInt8.ofNat target.toNat)) ()
        rw [heq]
      · rfl
    · rw [hloop]
  · rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]
    dsimp only []; rw [find_byte_loop1_spec bytes hlen target ht bytes.len.toNat defaultFuel s0 (by omega) hfuel hs0_lt]
    dsimp only []; cases hne : (findByteSpec bytes.data s0 bytes.len.toNat (UInt8.ofNat target.toNat) != sWord (-1))
    · have heq : findByteSpec bytes.data s0 bytes.len.toNat (UInt8.ofNat target.toNat) = sWord (-1) := by simpa using hne
      change SRes.ok (sWord (-1)) () = SRes.ok (findByteSpec bytes.data s0 bytes.len.toNat (UInt8.ofNat target.toNat)) ()
      rw [heq]
    · rfl

theorem find_byte_raw_never_traps (bytes : Slice) (start target : Word) :
    ∃ v, rt_w1d_find_byte_raw bytes start target = SRes.ok v () := by
  by_cases hbad : 255 < target.toNat
  · exact ⟨sWord (-1), find_byte_raw_rejects_invalid_target bytes start target hbad⟩
  · by_cases hlen : 0 ≤ bytes.len.toInt
    · exact ⟨_, find_byte_raw_eq_spec bytes start target hlen (by omega)⟩
    · unfold rt_w1d_find_byte_raw
      have h255 : (sWord 255).toNat = 255 := rfl
      have hok : BitVec.ult (sWord 255) target = false := (ult_false_iff _ _).mpr (by omega)
      rw [ite_neg (by rw [hok]; decide)]; have h8i : (sWord 8).toInt = 8 := rfl; have h0i : (sWord 0).toInt = 0 := rfl
      rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]; dsimp only []
      have hdf : defaultFuel = (defaultFuel - 1) + 1 := by unfold defaultFuel; omega
      rw [hdf]; unfold rt_w1d_find_byte_raw_loop_1
      have hs0_nn : 0 ≤ (if BitVec.slt start (sWord 0) then sWord 0 else start).toInt := by
        by_cases hneg : start.toInt < 0
        · rw [ite_pos ((slt_iff_toInt_lt _ _).mpr (by omega))]; omega
        · rw [ite_neg (by rw [(slt_false_iff _ _).mpr (by omega)]; decide)]; omega
      rw [ite_pos (by rw [(slt_false_iff _ _).mpr (by omega)]; decide)]; exact .intro (sWord (-1)) rfl

private theorem findByteSpec_char (data : Nat → UInt8) (limit : Nat) (target : UInt8) (hlim : limit < 2 ^ 63) :
    ∀ pos,
      (findByteSpec data pos limit target = sWord (-1) ↔ ∀ j, pos ≤ j → j < limit → data j ≠ target) ∧
      (∀ idx, idx ≠ sWord (-1) →
        (findByteSpec data pos limit target = idx ↔
          pos ≤ idx.toNat ∧ idx.toNat < limit ∧ data idx.toNat = target ∧
          ∀ j, pos ≤ j → j < idx.toNat → data j ≠ target)) := by
  intro pos; induction h : limit - pos generalizing pos with
  | zero =>
    rw [findByteSpec_ge data pos limit target (by omega)]
    refine ⟨⟨fun _ j h1 h2 => by omega, fun _ => rfl⟩, fun idx hne => ?_⟩
    exact ⟨fun heq => absurd heq.symm hne, fun ⟨h1, h2, _, _⟩ => by omega⟩
  | succ d ih =>
    have hlt : pos < limit := by omega
    by_cases hhit : data pos = target
    · rw [findByteSpec_step_hit data pos limit target hlt hhit]
      have hne_m1 : BitVec.ofNat 64 pos ≠ sWord (-1) := fun he => by
        have := congrArg BitVec.toNat he; rw [ofNat_toNat_lt pos (by omega)] at this
        have hm1 : (sWord (-1)).toNat = 2 ^ 64 - 1 := rfl; omega
      refine .intro (.intro (fun he => absurd he hne_m1) (fun hall => absurd hhit (hall pos (Nat.le_refl _) hlt)))
          (fun idx _ => ?_)
      constructor
      · intro heq; subst heq
        rw [ofNat_toNat_lt pos (by omega)]
        exact ⟨Nat.le_refl _, hlt, hhit, fun j h1 h2 => by omega⟩
      · intro ⟨h1, _, _, hprev⟩
        have heq_pos : idx.toNat = pos := by
          by_cases hgt : pos < idx.toNat
          · exact absurd hhit (hprev pos (Nat.le_refl _) hgt)
          · omega
        rw [← heq_pos, word_eq_ofNat_toNat]
    · rw [findByteSpec_step_miss data pos limit target hlt hhit]
      have .intro h1 h2 := ih (pos + 1) (by omega); refine .intro ?_ (fun idx hne => ?_)
      · rw [h1]; constructor
        · intro hall j hj1 hj2
          by_cases hjp : j = pos
          · subst hjp; exact hhit
          · exact hall j (by omega) hj2
        · intro hall j hj1 hj2; exact hall j (by omega) hj2
      · rw [h2 idx hne]; constructor
        · intro ⟨hi1, hi2, hd, hp⟩
          refine .intro (by omega) (.intro hi2 (.intro hd (fun j hj1 hj2 => ?_))); by_cases hjp : j = pos
          · subst hjp; exact hhit
          · exact hp j (by omega) hj2
        · intro ⟨hi1, hi2, hd, hp⟩
          have hne_p : idx.toNat ≠ pos := fun h => by rw [h] at hd; exact hhit hd
          exact ⟨by omega, hi2, hd, fun j hj1 hj2 => hp j (by omega) hj2⟩

theorem find_byte_raw_found_iff (bytes : Slice) (start target idx : Word)
    (hlen : 0 ≤ bytes.len.toInt) (ht : target.toNat ≤ 255) (hne : idx ≠ sWord (-1)) :
    let s0 := if start.toInt < 0 then 0 else start.toNat
    rt_w1d_find_byte_raw bytes start target = SRes.ok idx () ↔
      s0 ≤ idx.toNat ∧ idx.toNat < bytes.len.toNat ∧
      bytes.data idx.toNat = UInt8.ofNat target.toNat ∧
      ∀ j, s0 ≤ j → j < idx.toNat → bytes.data j ≠ UInt8.ofNat target.toNat := by
  dsimp only []; rw [find_byte_raw_eq_spec bytes start target hlen ht]
  have hn_lt := toNat_lt_2pow63_of_nonneg bytes.len hlen
  have hch := (findByteSpec_char bytes.data bytes.len.toNat (UInt8.ofNat target.toNat) hn_lt
    (if start.toInt < 0 then 0 else start.toNat)).2 idx hne
  constructor
  · intro h; injection h with heq; exact hch.mp heq
  · intro h; rw [hch.mpr h]

theorem find_byte_raw_not_found_iff (bytes : Slice) (start target : Word)
    (hlen : 0 ≤ bytes.len.toInt) (ht : target.toNat ≤ 255) :
    let s0 := if start.toInt < 0 then 0 else start.toNat
    rt_w1d_find_byte_raw bytes start target = SRes.ok (sWord (-1)) () ↔
      ∀ j, s0 ≤ j → j < bytes.len.toNat → bytes.data j ≠ UInt8.ofNat target.toNat := by
  dsimp only []; rw [find_byte_raw_eq_spec bytes start target hlen ht]
  have hn_lt := toNat_lt_2pow63_of_nonneg bytes.len hlen
  have hch := (findByteSpec_char bytes.data bytes.len.toNat (UInt8.ofNat target.toNat) hn_lt
    (if start.toInt < 0 then 0 else start.toNat)).1
  constructor
  · intro h; injection h with heq; exact hch.mp heq
  · intro h; rw [hch.mpr h]

-- =============================================================================
-- Section 5: rt_w1n_scan_dec_exp (Decimal Exponent Scanner & 10^14 Freeze Cap)
-- =============================================================================

def scanDecDigitsAux (data : Nat → UInt8) (pos : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc =>
    let b := (data pos).toNat
    if 48 ≤ b ∧ b ≤ 57 then
      let acc' := if acc ≤ 100000000000000 then acc * 10 + (b - 48) else acc
      scanDecDigitsAux data (pos + 1) rem acc'
    else acc

def scanDecDigitsSpec (data : Nat → UInt8) (pos limit acc : Nat) : Nat :=
  scanDecDigitsAux data pos (limit - pos) acc

def scanDecExpSpec (s : Slice) (pos : Word) : Word :=
  if pos.toInt < 0 ∨ s.len.toInt ≤ pos.toInt then 0#64
  else
    let ce := (s.data pos.toNat).toNat
    if ce ≠ 101 ∧ ce ≠ 69 then 0#64
    else
      let i1 := pos.toNat + 1
      let (neg, i2) :=
        if i1 < s.len.toNat then
          if (s.data i1).toNat = 45 then (true, i1 + 1)
          else if (s.data i1).toNat = 43 then (false, i1 + 1)
          else (false, i1)
        else (false, i1)
      let mag := scanDecDigitsSpec s.data i2 s.len.toNat 0
      if neg then -(BitVec.ofNat 64 mag) else BitVec.ofNat 64 mag

private theorem scanDecDigitsAux_bound (data : Nat → UInt8) :
    ∀ rem pos acc, acc ≤ 1000000000000009 → scanDecDigitsAux data pos rem acc ≤ 1000000000000009
  | 0, _, acc, hacc => hacc
  | rem + 1, pos, acc, hacc => by
    unfold scanDecDigitsAux; dsimp only []; by_cases hdig : 48 <= (data pos).toNat /\ (data pos).toNat <= 57
    · rw [ite_pos hdig]
      have hacc' : (if acc ≤ 100000000000000 then acc * 10 + ((data pos).toNat - 48) else acc) ≤ 1000000000000009 := by
        split <;> omega
      exact scanDecDigitsAux_bound data rem (pos + 1) _ hacc'
    · rw [ite_neg hdig]; exact hacc

private theorem scanDecDigitsSpec_bound (data : Nat → UInt8) (limit pos acc : Nat)
    (hacc : acc ≤ 1000000000000009) : scanDecDigitsSpec data pos limit acc ≤ 1000000000000009 :=
  scanDecDigitsAux_bound data (limit - pos) pos acc hacc

theorem scan_dec_digits_freeze (data : Nat → UInt8) (limit : Nat) :
    ∀ pos acc, 100000000000000 < acc → scanDecDigitsSpec data pos limit acc = acc := by
  have go : ∀ rem pos acc, 100000000000000 < acc → scanDecDigitsAux data pos rem acc = acc := by
    intro rem; induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro pos acc hgt; unfold scanDecDigitsAux; dsimp only []
      by_cases hdig : 48 ≤ (data pos).toNat ∧ (data pos).toNat ≤ 57
      · rw [ite_pos hdig, ite_neg (by omega)]; exact ih (pos + 1) acc hgt
      · rw [ite_neg hdig]
  intro pos acc hgt; exact go (limit - pos) pos acc hgt

private theorem scan_dec_exp_loop0_spec (s : Slice) (hlen : 0 ≤ s.len.toInt) (neg : Word) :
    ∀ (rem fuel i acc : Nat),
      i + rem = s.len.toNat → rem < fuel → acc ≤ 1000000000000009 →
      let mag := scanDecDigitsSpec s.data i s.len.toNat acc
      let res := if neg != 0#64 then -(BitVec.ofNat 64 mag) else BitVec.ofNat 64 mag
      (rt_w1n_scan_dec_exp_loop_0 fuel neg s.len s (BitVec.ofNat 64 acc) (BitVec.ofNat 64 i) =
        SRes.ok (Flow.ret res) () ∨
       ∃ j, rt_w1n_scan_dec_exp_loop_0 fuel neg s.len s (BitVec.ofNat 64 acc) (BitVec.ofNat 64 i) =
        SRes.ok (Flow.next (BitVec.ofNat 64 mag, j)) ())
  | 0, fuel, i, acc, hsum, hfuel, hacc => by
    cases fuel with
    | zero => omega
    | succ f' =>
      have hi_eq : i = s.len.toNat := by omega
      subst hi_eq; have hn_lt := toNat_lt_2pow63_of_nonneg s.len hlen; have hn_eq := toNat_eq_toInt_of_nonneg s.len hlen
      have hi_i := ofNat_toInt_lt s.len.toNat hn_lt
      have hge : BitVec.slt (BitVec.ofNat 64 s.len.toNat) s.len = false := (slt_false_iff _ _).mpr (by omega)
      unfold rt_w1n_scan_dec_exp_loop_0; rw [ite_pos (by rw [hge]; decide)]
      have hdig0 : scanDecDigitsSpec s.data s.len.toNat s.len.toNat acc = acc := by
        unfold scanDecDigitsSpec; rw [Nat.sub_self]; rfl
      rw [hdig0]; exact Or.inr (.intro (BitVec.ofNat 64 s.len.toNat) rfl)
  | rem + 1, fuel, i, acc, hsum, hfuel, hacc => by
    cases fuel with
    | zero => omega
    | succ f' =>
      have hn_lt := toNat_lt_2pow63_of_nonneg s.len hlen; have hn_eq := toNat_eq_toInt_of_nonneg s.len hlen
      have hi_i := ofNat_toInt_lt i (by omega)
      have hlt : BitVec.slt (BitVec.ofNat 64 i) s.len = true := (slt_iff_toInt_lt _ _).mpr (by omega)
      unfold rt_w1n_scan_dec_exp_loop_0; rw [ite_neg (by rw [hlt]; decide)]; rw [slice_load_some 1 s i (by omega) hlen]
      dsimp only []; have hr1 : Slice.readLE s.data i 1 = (s.data i).toNat := by simp [Slice.readLE]
      rw [hr1]; have hbi_lt : (s.data i).toNat < 256 := (s.data i).toBitVec.isLt
      have hsub : (BitVec.ofNat 64 (s.data i).toNat - sWord 48).toNat =
          if 48 ≤ (s.data i).toNat then (s.data i).toNat - 48 else 2 ^ 64 - 48 + (s.data i).toNat := by
        rw [BitVec.toNat_sub, ofNat_toNat_lt _ (by omega)]; have h48 : (sWord 48).toNat = 48 := rfl; rw [h48]
        by_cases h48le : 48 ≤ (s.data i).toNat
        · rw [ite_pos h48le]; omega
        · rw [ite_neg h48le]; omega
      have h9 : (sWord 9).toNat = 9 := rfl; by_cases hdig : 48 <= (s.data i).toNat /\ (s.data i).toNat <= 57
      · have hult_f : BitVec.ult (sWord 9) (BitVec.ofNat 64 (s.data i).toNat - sWord 48) = false :=
          (ult_false_iff _ _).mpr (by rw [h9, hsub, ite_pos hdig.1]; omega)
        rw [ite_neg (by rw [hult_f]; decide)]; have hacc_i := ofNat_toInt_lt acc (by omega)
        have hcap_i : (sWord 100000000000000).toInt = 100000000000000 :=
          sWord_toInt_small 100000000000000 (by omega) (by omega)
        let acc' := if acc ≤ 100000000000000 then acc * 10 + ((s.data i).toNat - 48) else acc
        have hacc'_step : (if BitVec.sle (BitVec.ofNat 64 acc) (sWord 100000000000000) then
            @SRes.ok (Flow Word Word) Unit (Flow.next (BitVec.ofNat 64 acc * sWord 10 + (BitVec.ofNat 64 (s.data i).toNat - sWord 48))) ()
          else @SRes.ok (Flow Word Word) Unit (Flow.next (BitVec.ofNat 64 acc)) ()) =
            @SRes.ok (Flow Word Word) Unit (Flow.next (BitVec.ofNat 64 acc')) () := by
          by_cases hle : acc ≤ 100000000000000
          · rw [ite_pos ((sle_iff_toInt_le _ _).mpr (by omega))]
            dsimp only [acc']; rw [ite_pos hle]; congr 2; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_mul, ofNat_toNat_lt acc (by omega), hsub, ite_pos hdig.1,
                ofNat_toNat_lt _ (by omega)]
            have h10 : (sWord 10).toNat = 10 := rfl; rw [h10]
            have hm1 : acc * 10 % 2 ^ 64 = acc * 10 := Nat.mod_eq_of_lt (by omega)
            rw [hm1]; exact Nat.mod_eq_of_lt (by omega)
          . rw [ite_neg (by rw [(sle_false_iff _ _).mpr (by omega)]; decide)]; dsimp only [acc']; rw [ite_neg hle]
        rw [hacc'_step]; dsimp only []; rw [ofNat_add_sWord1 i (by omega)]
        have hacc'_le : acc' ≤ 1000000000000009 := by dsimp only [acc']; split <;> omega
        have hspec_step : scanDecDigitsSpec s.data i s.len.toNat acc =
            scanDecDigitsSpec s.data (i + 1) s.len.toNat acc' := by
          unfold scanDecDigitsSpec; rw [show s.len.toNat - i = (s.len.toNat - (i + 1)) + 1 by omega]
          conv => lhs; unfold scanDecDigitsAux
          dsimp only []; rw [ite_pos hdig]
        rw [hspec_step]; exact scan_dec_exp_loop0_spec s hlen neg rem f' (i + 1) acc' (by omega) (by omega) hacc'_le
      · have hult_t : BitVec.ult (sWord 9) (BitVec.ofNat 64 (s.data i).toNat - sWord 48) = true :=
          (ult_iff_toNat_lt _ _).mpr (by
            rw [h9, hsub]; by_cases h48le : 48 <= (s.data i).toNat
            · rw [ite_pos h48le]; omega
            · rw [ite_neg h48le]; omega)
        rw [ite_pos hult_t]
        have hspec_stop : scanDecDigitsSpec s.data i s.len.toNat acc = acc := by
          unfold scanDecDigitsSpec; rw [show s.len.toNat - i = (s.len.toNat - (i + 1)) + 1 by omega]
          unfold scanDecDigitsAux; dsimp only []; rw [ite_neg hdig]
        rw [hspec_stop]; have h0s : forall x : Word, sWord 0 - x = -x := fun x => BitVec.zero_sub x
        rw [h0s]; exact Or.inl rfl

theorem scan_dec_exp_oob_returns_zero (s : Slice) (pos : Word)
    (hoob : pos.toInt < 0 ∨ s.len.toInt ≤ pos.toInt) :
    rt_w1n_scan_dec_exp s pos = SRes.ok 0#64 () := by
  unfold rt_w1n_scan_dec_exp; have h0i : (sWord 0).toInt = 0 := rfl
  have hc : (BitVec.slt pos (sWord 0) || BitVec.sle s.len pos) = true := by
    rcases hoob with h1 | h2
    · have ht := (slt_iff_toInt_lt pos (sWord 0)).mpr (by omega); simp [ht]
    · have ht := (sle_iff_toInt_le s.len pos).mpr (by omega); simp [ht]
  rw [ite_pos hc]; rfl

theorem scan_dec_exp_non_e_returns_zero (s : Slice) (pos : Word)
    (hlo : 0 ≤ pos.toInt) (hhi : pos.toInt < s.len.toInt)
    (hne : (s.data pos.toNat).toNat ≠ 101 ∧ (s.data pos.toNat).toNat ≠ 69) :
    rt_w1n_scan_dec_exp s pos = SRes.ok 0#64 () := by
  unfold rt_w1n_scan_dec_exp; have h0i : (sWord 0).toInt = 0 := rfl
  have hc1 : BitVec.slt pos (sWord 0) = false := (slt_false_iff _ _).mpr (by omega)
  have hc2 : BitVec.sle s.len pos = false := (sle_false_iff _ _).mpr (by omega); rw [ite_neg (by rw [hc1, hc2]; decide)]
  have hlen : 0 ≤ s.len.toInt := by omega
  have hpn := toNat_eq_toInt_of_nonneg pos hlo; have hln := toNat_eq_toInt_of_nonneg s.len hlen
  rw [<- word_eq_ofNat_toNat pos, slice_load_some 1 s pos.toNat (by omega) hlen]; dsimp only []
  have hr1 : Slice.readLE s.data pos.toNat 1 = (s.data pos.toNat).toNat := by simp [Slice.readLE]
  rw [hr1]; have hb_lt : (s.data pos.toNat).toNat < 256 := (s.data pos.toNat).toBitVec.isLt
  have hne101 : (BitVec.ofNat 64 (s.data pos.toNat).toNat != sWord 101) = true := by
    cases h : (BitVec.ofNat 64 (s.data pos.toNat).toNat != sWord 101)
    · exfalso; apply hne.1
      have heq : BitVec.ofNat 64 (s.data pos.toNat).toNat = sWord 101 := by simpa using h
      have := congrArg BitVec.toNat heq; rw [ofNat_toNat_lt _ (by omega)] at this; exact this
    · rfl
  have hne69 : (BitVec.ofNat 64 (s.data pos.toNat).toNat != sWord 69) = true := by
    cases h : (BitVec.ofNat 64 (s.data pos.toNat).toNat != sWord 69)
    · exfalso; apply hne.2
      have heq : BitVec.ofNat 64 (s.data pos.toNat).toNat = sWord 69 := by simpa using h
      have := congrArg BitVec.toNat heq; rw [ofNat_toNat_lt _ (by omega)] at this; exact this
    · rfl
  rw [ite_pos (by rw [hne101, hne69]; decide)]; rfl

theorem scan_dec_exp_eq_spec (s : Slice) (pos : Word) :
    rt_w1n_scan_dec_exp s pos = SRes.ok (scanDecExpSpec s pos) () := by
  by_cases hoob : pos.toInt < 0 ∨ s.len.toInt ≤ pos.toInt
  . rw [scan_dec_exp_oob_returns_zero s pos hoob]; unfold scanDecExpSpec; rw [ite_pos hoob]
  · have hlo : 0 ≤ pos.toInt := by omega
    have hhi : pos.toInt < s.len.toInt := by omega
    have hlen : 0 ≤ s.len.toInt := by omega
    have hpn := toNat_eq_toInt_of_nonneg pos hlo; have hln := toNat_eq_toInt_of_nonneg s.len hlen
    have hn_lt := toNat_lt_2pow63_of_nonneg s.len hlen
    by_cases hne : (s.data pos.toNat).toNat ≠ 101 ∧ (s.data pos.toNat).toNat ≠ 69
    . rw [scan_dec_exp_non_e_returns_zero s pos hlo hhi hne]; unfold scanDecExpSpec; rw [ite_neg hoob, ite_pos hne]
    · unfold rt_w1n_scan_dec_exp scanDecExpSpec
      rw [ite_neg hoob, ite_neg hne]; have h0i : (sWord 0).toInt = 0 := rfl
      have hc1 : BitVec.slt pos (sWord 0) = false := (slt_false_iff _ _).mpr (by omega)
      have hc2 : BitVec.sle s.len pos = false := (sle_false_iff _ _).mpr (by omega)
      rw [ite_neg (by rw [hc1, hc2]; decide)]
      rw [<- word_eq_ofNat_toNat pos, slice_load_some 1 s pos.toNat (by omega) hlen]; dsimp only []
      have hr1 : Slice.readLE s.data pos.toNat 1 = (s.data pos.toNat).toNat := by simp [Slice.readLE]
      rw [hr1]; have hise : (s.data pos.toNat).toNat = 101 \/ (s.data pos.toNat).toNat = 69 := by omega
      have hne_f : ((BitVec.ofNat 64 (s.data pos.toNat).toNat != sWord 101) &&
          (BitVec.ofNat 64 (s.data pos.toNat).toNat != sWord 69)) = false := by
        rcases hise with h101 | h69
        · rw [h101]; decide
        · rw [h69]; decide
      rw [ite_neg (by rw [hne_f]; decide)]; rw [ofNat_add_sWord1 pos.toNat (by omega)]
      have hi1_i := ofNat_toInt_lt (pos.toNat + 1) (by omega)
      -- Helper to finish loop0 from any (neg_w, i2)
      have finish_loop : ∀ (neg_b : Bool) (neg_w : Word) (i2 : Nat),
          (neg_w != 0#64) = neg_b → i2 ≤ s.len.toNat →
          (match rt_w1n_scan_dec_exp_loop_0 defaultFuel neg_w s.len s (sWord 0) (BitVec.ofNat 64 i2) with
            | SRes.trap ms_t => SRes.trap ms_t
            | SRes.outOfFuel ms_o => SRes.outOfFuel ms_o
            | SRes.ok (Flow.ret rv_w) ms_w => SRes.ok rv_w ms_w
            | SRes.ok (Flow.next (lv_27, _)) _ => SRes.ok (if neg_w != sWord 0 then sWord 0 - lv_27 else lv_27) ()) =
          SRes.ok (if neg_b then -(BitVec.ofNat 64 (scanDecDigitsSpec s.data i2 s.len.toNat 0))
                   else BitVec.ofNat 64 (scanDecDigitsSpec s.data i2 s.len.toNat 0)) () := by
        intro neg_b neg_w i2 hneg_eq hi2; have hfuel : s.len.toNat - i2 < defaultFuel := by unfold defaultFuel; omega
        have hs0 : sWord 0 = BitVec.ofNat 64 0 := rfl; rw [hs0]
        rcases scan_dec_exp_loop0_spec s hlen neg_w (s.len.toNat - i2) defaultFuel i2 0 (by omega) hfuel (by omega) with
          hret | ⟨j, hnext⟩
        · rw [hret]; dsimp only []; rw [hneg_eq]
        · rw [hnext]; dsimp only []
          have h0sub : ∀ x : Word, BitVec.ofNat 64 0 - x = -x := fun x => BitVec.zero_sub x
          rw [h0sub, hneg_eq]
      rw [ofNat_toNat_lt pos.toNat (by omega)]; by_cases hi1 : pos.toNat + 1 < s.len.toNat
      · rw [ite_pos ((slt_iff_toInt_lt _ _).mpr (by omega)), ite_pos hi1]
        rw [slice_load_some 1 s (pos.toNat + 1) (by omega) hlen]; dsimp only []
        have hr1' : Slice.readLE s.data (pos.toNat + 1) 1 = (s.data (pos.toNat + 1)).toNat := by simp [Slice.readLE]
        rw [hr1']; have hb1_lt : (s.data (pos.toNat + 1)).toNat < 256 := (s.data (pos.toNat + 1)).toBitVec.isLt
        by_cases hminus : (s.data (pos.toNat + 1)).toNat = 45
        · rw [hminus, ite_pos (by decide), ite_pos rfl]
          dsimp only []; rw [ofNat_add_sWord1 (pos.toNat + 1) (by omega)]
          exact finish_loop true (sWord 1) (pos.toNat + 1 + 1) rfl (by omega)
        · have hm_f : (BitVec.ofNat 64 (s.data (pos.toNat + 1)).toNat == sWord 45) = false := by
            cases h : (BitVec.ofNat 64 (s.data (pos.toNat + 1)).toNat == sWord 45)
            · rfl
            · exfalso; apply hminus
              have heq := beq_iff_eq.mp h; have := congrArg BitVec.toNat heq; rw [ofNat_toNat_lt _ (by omega)] at this; exact this
          rw [ite_neg (by rw [hm_f]; decide), ite_neg hminus]; by_cases hplus : (s.data (pos.toNat + 1)).toNat = 43
          · rw [hplus, ite_pos (by decide), ite_pos rfl]
            dsimp only []; rw [ofNat_add_sWord1 (pos.toNat + 1) (by omega)]
            exact finish_loop false (sWord 0) (pos.toNat + 1 + 1) rfl (by omega)
          · have hp_f : (BitVec.ofNat 64 (s.data (pos.toNat + 1)).toNat == sWord 43) = false := by
              cases h : (BitVec.ofNat 64 (s.data (pos.toNat + 1)).toNat == sWord 43)
              · rfl
              · exfalso; apply hplus
                have heq := beq_iff_eq.mp h; have := congrArg BitVec.toNat heq; rw [ofNat_toNat_lt _ (by omega)] at this; exact this
            rw [ite_neg (by rw [hp_f]; decide), ite_neg hplus]; dsimp only []
            exact finish_loop false (sWord 0) (pos.toNat + 1) rfl (by omega)
      · rw [ite_neg (by rw [(slt_false_iff _ _).mpr (by omega)]; decide), ite_neg hi1]
        dsimp only []; exact finish_loop false (sWord 0) (pos.toNat + 1) rfl (by omega)

theorem scan_dec_exp_never_traps (s : Slice) (pos : Word) :
    ∃ v, rt_w1n_scan_dec_exp s pos = SRes.ok v () :=
  ⟨scanDecExpSpec s pos, scan_dec_exp_eq_spec s pos⟩

theorem scan_dec_exp_non_overflowing_bound (s : Slice) (pos : Word) :
    let v := scanDecExpSpec s pos
    rt_w1n_scan_dec_exp s pos = SRes.ok v () ∧
    (-1000000000000009 : Int) ≤ v.toInt ∧ v.toInt ≤ 1000000000000009 := by
  refine .intro (scan_dec_exp_eq_spec s pos) ?_; unfold scanDecExpSpec; dsimp only []; split
  · have : (0#64 : Word).toInt = 0 := rfl; omega
  · split
    · have : (0#64 : Word).toInt = 0 := rfl; omega
    · have hbd : ∀ i2, scanDecDigitsSpec s.data i2 s.len.toNat 0 ≤ 1000000000000009 :=
        fun i2 => scanDecDigitsSpec_bound s.data s.len.toNat i2 0 (by omega)
      have hpos_bd : ∀ m : Nat, m ≤ 1000000000000009 →
          (-1000000000000009 : Int) ≤ (BitVec.ofNat 64 m).toInt ∧ (BitVec.ofNat 64 m).toInt ≤ 1000000000000009 := by
        intro m hm; have hi := ofNat_toInt_lt m (by omega); omega
      have hneg_bd : ∀ m : Nat, m ≤ 1000000000000009 →
          (-1000000000000009 : Int) ≤ (-(BitVec.ofNat 64 m)).toInt ∧ (-(BitVec.ofNat 64 m)).toInt ≤ 1000000000000009 := by
        intro m hm
        have hneg_eq : -(BitVec.ofNat 64 m) = sWord (-(m : Int)) := by
          apply BitVec.eq_of_toNat_eq; unfold sWord
          rw [BitVec.toNat_neg, ofNat_toNat_lt m (by omega), BitVec.toNat_ofInt]
          have hcast : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl; by_cases hm0 : m = 0
          · subst hm0; rfl
          · have : (-(m : Int) % (2 ^ 64 : Nat)).toNat = 2 ^ 64 - m := by
              have h1 : -(m : Int) % (18446744073709551616 : Int) = 18446744073709551616 - (m : Int) := by
                have h2 : (18446744073709551616 - (m : Int)) % 18446744073709551616 = -(m : Int) % 18446744073709551616 := by
                  rw [Int.sub_eq_add_neg, Int.add_emod_left]
                rw [← h2]; exact Int.emod_eq_of_lt (by omega) (by omega)
              rw [hcast, h1]; omega
            rw [this]; omega
        rw [hneg_eq, sWord_toInt_small (-(m : Int)) (by omega) (by omega)]; omega
      split
      · split
        · dsimp only []; exact hneg_bd _ (hbd _)
        · split
          · dsimp only []; exact hpos_bd _ (hbd _)
          · dsimp only []; exact hpos_bd _ (hbd _)
      · dsimp only []; exact hpos_bd _ (hbd _)

-- Concrete kernel replay vectors matching native x86-64 & qemu-aarch64
private def mkSlice (bs : List UInt8) : Slice :=
  { base := 0x1000#64, len := BitVec.ofNat 64 bs.length, data := fun i => bs.getD i 0 }

theorem scan_dec_exp_kernel_witnesses :
    rt_w1n_scan_dec_exp (mkSlice [101, 49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48]) 0#64 =
      SRes.ok (sWord 1000000000000000) () ∧
    rt_w1n_scan_dec_exp (mkSlice [101, 49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 57, 57]) 0#64 =
      SRes.ok (sWord 1000000000000009) () ∧
    rt_w1n_scan_dec_exp (mkSlice [69, 45, 52, 50, 120, 57]) 0#64 = SRes.ok (sWord (-42)) () ∧
    rt_w1n_scan_dec_exp (mkSlice [101, 43, 49, 50, 51]) 0#64 = SRes.ok (sWord 123) () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scan_dec_exp_eq_spec]; exact congrArg (fun x => SRes.ok x ()) (by decide)
  · rw [scan_dec_exp_eq_spec]; exact congrArg (fun x => SRes.ok x ()) (by decide)
  · rw [scan_dec_exp_eq_spec]; exact congrArg (fun x => SRes.ok x ()) (by decide)
  · rw [scan_dec_exp_eq_spec]; exact congrArg (fun x => SRes.ok x ()) (by decide)

-- =============================================================================
-- Section 6: 1-to-1 Axiom Audits (100% of Public Theorems)
-- =============================================================================

#print axioms AlienRuntime.RuntimeLeavesProofs.slice_load_oob_traps
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_lane_iff
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_swar_no_zero
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_swar_first_zero
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_byte_flag
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_bytes_swar_sound
#print axioms AlienRuntime.RuntimeLeavesProofs.eq_bytes_raw_len_mismatch
#print axioms AlienRuntime.RuntimeLeavesProofs.eq_bytes_raw_spec
#print axioms AlienRuntime.RuntimeLeavesProofs.eq_bytes_raw_never_traps
#print axioms AlienRuntime.RuntimeLeavesProofs.eq_bytes_raw_refl
#print axioms AlienRuntime.RuntimeLeavesProofs.eq_bytes_raw_symm
#print axioms AlienRuntime.RuntimeLeavesProofs.eq_bytes_raw_equal_negative_len_returns_one
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_bytes_eq_spec
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_bytes_never_traps
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_bytes_refl
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_bytes_antisym
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_bytes_prefix_tiebreak
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_bytes_unsigned_high_bytes
#print axioms AlienRuntime.RuntimeLeavesProofs.cmp_bytes_unsigned_high_bytes_80_lt_ff
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_raw_rejects_invalid_target
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_raw_clamps_negative_start
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_raw_eq_spec
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_raw_never_traps
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_raw_found_iff
#print axioms AlienRuntime.RuntimeLeavesProofs.find_byte_raw_not_found_iff
#print axioms AlienRuntime.RuntimeLeavesProofs.scan_dec_digits_freeze
#print axioms AlienRuntime.RuntimeLeavesProofs.scan_dec_exp_oob_returns_zero
#print axioms AlienRuntime.RuntimeLeavesProofs.scan_dec_exp_non_e_returns_zero
#print axioms AlienRuntime.RuntimeLeavesProofs.scan_dec_exp_eq_spec
#print axioms AlienRuntime.RuntimeLeavesProofs.scan_dec_exp_never_traps
#print axioms AlienRuntime.RuntimeLeavesProofs.scan_dec_exp_non_overflowing_bound
#print axioms AlienRuntime.RuntimeLeavesProofs.scan_dec_exp_kernel_witnesses

end AlienRuntime.RuntimeLeavesProofs
