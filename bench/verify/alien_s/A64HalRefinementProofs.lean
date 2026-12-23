-- End-to-end Init-only Lean 4.36.0 refinement proofs over ExtractedA64Hal.lean
-- Covers all 13 extracted AArch64 HW-HAL leaves (4 unprivileged GICv3, 4 unprivileged VirtIO-MMIO,
-- 5 privileged EL1 GICv3 CPU-interface/MPIDR leaves) plus MMIO/atomic alignment-trap safety.
-- Zero sorry, zero sorryAx, zero bv_decide, zero native_decide, zero custom axioms.

import AlienSModel
import ExtractedA64Hal

namespace AlienOS.A64HalRefinementProofs

open AlienSModel
open AlienOS.ExtractedA64Hal

-- =============================================================================
-- Section 0: Internal BitVec / Slice / Fuel arithmetic helpers
-- =============================================================================

private theorem ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp only [h, ite_true]

private theorem ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp only [h, ite_false]

private theorem iteT {a : Type} {b : Bool} {x y : a} (h : b = true) : (if b = true then x else y) = x := by simp [h]

private theorem iteF {a : Type} {b : Bool} {x y : a} (h : b = false) : (if b = true then x else y) = y := by simp [h]

private theorem sWord_toInt_small (n : Int) (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < 2 ^ 63) :
    (sWord n).toInt = n := by
  unfold sWord; rw [BitVec.toInt_ofInt, Int.bmod_def]; have hcast : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
  rw [hcast]; omega

private theorem defaultFuel_ge_2m : 2000000 <= defaultFuel := by unfold defaultFuel; decide

private theorem df1 : defaultFuel = (defaultFuel - 1) + 1 := by unfold defaultFuel; decide

private theorem df2 : defaultFuel = (defaultFuel - 2) + 2 := by unfold defaultFuel; decide

private theorem slt_iff_toInt_lt (a b : Word) :
    BitVec.slt a b = true ↔ a.toInt < b.toInt := by
  simp [BitVec.slt]

private theorem sle_iff_toInt_le (a b : Word) :
    BitVec.sle a b = true ↔ a.toInt ≤ b.toInt := by
  simp [BitVec.sle]

private theorem slt_false_iff (a b : Word) :
    BitVec.slt a b = false ↔ b.toInt ≤ a.toInt := by
  simp [BitVec.slt]

private theorem sle_false_iff (a b : Word) :
    BitVec.sle a b = false ↔ b.toInt < a.toInt := by
  simp [BitVec.sle]

-- Signed compares against an in-range literal `sWord n` (bounds discharged by `decide`).
private theorem sltT {a : Word} (n : Int) (h : a.toInt < n) (h1 : -(2 ^ 63 : Int) <= n := by decide)
    (h2 : n < 2 ^ 63 := by decide) : BitVec.slt a (sWord n) = true := by
  simp [BitVec.slt, sWord_toInt_small n h1 h2, h]

private theorem sltF {a : Word} (n : Int) (h : n <= a.toInt) (h1 : -(2 ^ 63 : Int) <= n := by decide)
    (h2 : n < 2 ^ 63 := by decide) : BitVec.slt a (sWord n) = false := by
  simp [BitVec.slt, sWord_toInt_small n h1 h2]; omega

private theorem sleT {a : Word} (n : Int) (h : n <= a.toInt) (h1 : -(2 ^ 63 : Int) <= n := by decide)
    (h2 : n < 2 ^ 63 := by decide) : BitVec.sle (sWord n) a = true := by
  simp [BitVec.sle, sWord_toInt_small n h1 h2, h]

private theorem sleF {a : Word} (n : Int) (h : a.toInt < n) (h1 : -(2 ^ 63 : Int) <= n := by decide)
    (h2 : n < 2 ^ 63 := by decide) : BitVec.sle (sWord n) a = false := by
  simp [BitVec.sle, sWord_toInt_small n h1 h2]; omega

private theorem toNat_eq_toInt_of_nonneg (x : Word) (h : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at h |-; split at h
  · rename_i hlt; simp [hlt]
  . rename_i hge; have hx : x.toNat < 2 ^ 64 := x.isLt; omega

private theorem toInt_nonneg_of_toNat_lt (x : Word) (h : x.toNat < 2 ^ 63) :
    0 ≤ x.toInt ∧ x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; have h2 : 2 * x.toNat < 2 ^ 64 := by omega
  simp [h2]

-- 4-byte in-bounds fact for an offset whose value is at most `L`.
private theorem inb4 {s : Slice} {off : Word} (L : Nat) (ho : off.toNat <= L) (hL : (L : Int) + 4 <= s.len.toInt)
    (hL2 : L < 2 ^ 62 := by decide) : s.inBoundsProp off 4 := by
  have h := toInt_nonneg_of_toNat_lt off (by omega); unfold Slice.inBoundsProp; omega

private theorem ofNat_add_one (n : Nat) (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + sWord 1 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (sWord 1).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]

-- Facts about a loop counter `BitVec.ofNat 64 spins` below the 1,000,000 spin bound.
private theorem spins_lt (spins : Nat) (h : spins < 1000000) :
    BitVec.slt (BitVec.ofNat 64 spins) (sWord 1000000) = true := by
  have hn : (BitVec.ofNat 64 spins).toNat = spins := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 := (toInt_nonneg_of_toNat_lt (BitVec.ofNat 64 spins) (by omega)).2; exact sltT 1000000 (by omega)

private theorem byte_and_ff (b : BitVec 8) : b &&& 0xff#8 = b :=
  of_decide_eq_true (forall_byte_of_checkBytes (fun x => decide ((x &&& 0xff#8) = x)) rfl b)

private theorem readLE_bound (data : Nat → UInt8) (pos : Nat) :
    ∀ k, Slice.readLE data pos k < 256 ^ k
  | 0 => by simp [Slice.readLE]
  | k + 1 => by
    unfold Slice.readLE; have hb : (data pos).toNat < 256 := (data pos).toBitVec.isLt
    have ih := readLE_bound data (pos + 1) k; have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := Nat.pow_succ'; omega

private theorem readLE_writeLE_eq (data : Nat → UInt8) (pos : Nat) (v : Word) :
    Slice.readLE (Slice.writeLE data pos 8 v) pos 8 = v.toNat := by
  have hbyte : ∀ j < 8, (Slice.writeLE data pos 8 v (pos + j)).toNat = (v.toNat / 2 ^ (8 * j)) % 256 := by
    intro j hj; unfold Slice.writeLE; have hin : pos <= pos + j /\ pos + j < pos + 8 := by omega
    simp only [hin, and_self, ite_true, show pos + j - pos = j by omega]; simp [Nat.shiftRight_eq_div_pow]
  have hb0 := hbyte 0 (by omega); have hb1 := hbyte 1 (by omega); have hb2 := hbyte 2 (by omega)
  have hb3 := hbyte 3 (by omega); have hb4 := hbyte 4 (by omega); have hb5 := hbyte 5 (by omega)
  have hb6 := hbyte 6 (by omega); have hb7 := hbyte 7 (by omega); simp only [Nat.add_zero] at hb0
  simp only [Slice.readLE, Nat.add_assoc]; rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hv : v.toNat < 2 ^ 64 := v.isLt; omega

-- Reading back an 8-byte little-endian value just written at the same aligned offset.
private theorem acq_after_write (s : Slice) (off v : Word) (hb : s.inBoundsProp off 8) (ha : s.isAligned off 8) :
    Slice.atomicLoadAcq { s with data := Slice.writeLE s.data off.toNat 8 v } off = some v := by
  unfold Slice.atomicLoadAcq; rw [ite_pos (And.intro hb ha), readLE_writeLE_eq]
  exact congrArg some (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.isLt))

private theorem writeLE_disj (data : Nat -> UInt8) (o idx : Nat) (v : Word) (h : idx < o \/ o + 8 <= idx) :
    Slice.writeLE data o 8 v idx = data idx := by
  unfold Slice.writeLE; rw [ite_neg (by omega)]

private theorem rd4_toInt (d : Nat -> UInt8) (p : Nat) :
    (BitVec.ofNat 64 (Slice.readLE d p 4)).toInt = Slice.readLE d p 4 := by
  have hb := readLE_bound d p 4
  have hn : (BitVec.ofNat 64 (Slice.readLE d p 4)).toNat = Slice.readLE d p 4 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [(toInt_nonneg_of_toNat_lt _ (by omega)).2, hn]

-- =============================================================================
-- Section 1: General MMIO & Checked Atomic Bounds/Alignment Trap Safety
-- =============================================================================

theorem mmioLoad_traps_on_oob {σ : Type} (w : Nat) (oracle : σ → IoOp → IoReply × σ)
    (s : Slice) (off : Word) (io : IoEnv σ) (hoob : ¬s.inBoundsProp off w) :
    Slice.mmioLoad w oracle s off io = none := by
  unfold Slice.mmioLoad; rw [ite_neg (fun h => hoob h.1)]

theorem mmioLoad_traps_on_misaligned {σ : Type} (w : Nat) (oracle : σ → IoOp → IoReply × σ)
    (s : Slice) (off : Word) (io : IoEnv σ)
    (hmis : s.base.toNat % w ≠ 0 ∨ off.toNat % w ≠ 0) :
    Slice.mmioLoad w oracle s off io = none := by
  unfold Slice.mmioLoad; exact ite_neg (fun h => by unfold Slice.isAligned at h; omega)

theorem mmioStore_traps_on_invalid {σ : Type} (w : Nat) (oracle : σ → IoOp → IoReply × σ)
    (s : Slice) (off v : Word) (io : IoEnv σ)
    (hbad : ¬s.inBoundsProp off w ∨ ¬s.isAligned off w ∨ ¬valFits w v) :
    Slice.mmioStore w oracle s off v io = none := by
  unfold Slice.mmioStore
  exact ite_neg (fun h => hbad.elim (fun h' => h' h.1) (fun h' => h'.elim (fun g => g h.2.1) (fun g => g h.2.2)))

theorem mmioLoad4_aligned_step {σ : Type} (oracle : σ → IoOp → IoReply × σ)
    (s : Slice) (off : Word) (io : IoEnv σ)
    (hb : s.inBoundsProp off 4) (ha : s.isAligned off 4) :
    let (raw, st') := oracle io.state (.mmioLoad s.base 4 off)
    let val := raw.wordVal &&& 0xffffffff#64
    Slice.mmioLoad 4 oracle s off io =
      some (val, { state := st', events := io.events ++ [.mmioLoad s.base 4 off val] }) := by
  unfold Slice.mmioLoad; rw [ite_pos (And.intro hb ha)]; rfl

theorem mmioStore4_aligned_step {σ : Type} (oracle : σ → IoOp → IoReply × σ)
    (s : Slice) (off v : Word) (io : IoEnv σ)
    (hb : s.inBoundsProp off 4) (ha : s.isAligned off 4) (hfit : v.toNat < 2 ^ 32) :
    let (_, st') := oracle io.state (.mmioStore s.base 4 off v)
    Slice.mmioStore 4 oracle s off v io =
      some { state := st', events := io.events ++ [.mmioStore s.base 4 off v] } := by
  unfold Slice.mmioStore; rw [ite_pos (And.intro hb (And.intro ha (Or.inr hfit)))]; rfl

theorem atomic_traps_on_base1_off7 (len : Word) (data : Nat → UInt8) (v e d : Word) :
    let s : Slice := { base := 1#64, len := len, data := data }
    Slice.atomicLoadAcq s 7#64 = none ∧
    Slice.atomicStoreRel s 7#64 v = none ∧
    Slice.atomicCas s 7#64 e d = none ∧
    Slice.atomicXadd s 7#64 d = none := by
  have hna : Not ((1#64 : Word).toNat % 8 = 0) := by decide
  exact .intro (ite_neg (fun h => hna h.2.1)) (.intro (ite_neg (fun h => hna h.2.1))
    (.intro (ite_neg (fun h => hna h.2.1)) (ite_neg (fun h => hna h.2.1))))

theorem atomic_cas_spinlock_spec (s : Slice) (off expected desired : Word)
    (hb : s.inBoundsProp off 8) (ha : s.isAligned off 8) :
    let old := BitVec.ofNat 64 (Slice.readLE s.data off.toNat 8)
    ∃ s', Slice.atomicCas s off expected desired = some (old, s') ∧
      (old = expected → Slice.atomicLoadAcq s' off = some desired) ∧
      (old ≠ expected → s' = s) ∧
      (∀ idx, idx < off.toNat ∨ off.toNat + 8 ≤ idx → s'.data idx = s.data idx) := by
  refine .intro _ (.intro (by unfold Slice.atomicCas; rw [ite_pos (And.intro hb ha)]) (.intro ?_ (.intro ?_ ?_)))
  . intro heq; rw [iteT (beq_iff_eq.mpr heq)]; exact acq_after_write s off desired hb ha
  . intro hne; rw [iteF (beq_false_of_ne hne)]
  . intro idx hdisj; split
    . exact writeLE_disj _ _ _ _ hdisj
    · rfl

theorem atomic_xadd_wraps_and_isolates (s : Slice) (off delta : Word)
    (hb : s.inBoundsProp off 8) (ha : s.isAligned off 8) :
    let old := BitVec.ofNat 64 (Slice.readLE s.data off.toNat 8)
    ∃ s', Slice.atomicXadd s off delta = some (old, s') ∧
      Slice.atomicLoadAcq s' off = some (old + delta) ∧
      (∀ idx, idx < off.toNat ∨ off.toNat + 8 ≤ idx → s'.data idx = s.data idx) := by
  refine .intro _ (.intro (by unfold Slice.atomicXadd; rw [ite_pos (And.intro hb ha)]) (.intro ?_ ?_))
  . exact acq_after_write s off _ hb ha
  . exact fun idx hdisj => writeLE_disj _ _ _ _ hdisj

-- =============================================================================
-- Section 2: Unprivileged GICv3 Leaves
-- =============================================================================

theorem gic_intid_allowed_rejects_invalid_args (owners : Slice) (caller_slot intid : Word)
    (hbad : intid.toInt < 0 ∨ 96 ≤ intid.toInt ∨ caller_slot.toInt < 0 ∨ owners.len.toInt < 384) :
    hal_a64_gic_intid_allowed owners caller_slot intid = SRes.ok 0#64 () := by
  unfold hal_a64_gic_intid_allowed
  rw [iteT (by rcases hbad with h | h | h | h <;> first | simp [sltT 0 h] | simp [sleT 96 h] | simp [sltT 384 h])]; rfl

private theorem gic_intid_mul4_inBounds (owners : Slice) (intid : Word)
    (hlo : 0 ≤ intid.toInt) (hhi : intid.toInt < 96) (hlen : 384 ≤ owners.len.toInt) :
    owners.inBoundsProp (intid * sWord 4) 4 ∧ (intid * sWord 4).toNat = intid.toNat * 4 := by
  have hint_nat : (intid.toNat : Int) = intid.toInt := toNat_eq_toInt_of_nonneg intid hlo
  have hmul_nat : (intid * sWord 4).toNat = intid.toNat * 4 := by
    rw [BitVec.toNat_mul, show (sWord 4).toNat = 4 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  exact .intro (inb4 380 (by omega) (by omega)) hmul_nat

-- Unfolds `hal_a64_gic_intid_allowed` past its argument guards and the owner-table load.
private theorem intid_valid_unfold (owners : Slice) (caller_slot intid : Word) (hlo : 0 <= intid.toInt)
    (hhi : intid.toInt < 96) (hcs : 0 <= caller_slot.toInt) (hlen : 384 <= owners.len.toInt) :
    hal_a64_gic_intid_allowed owners caller_slot intid =
      if BitVec.sle (sWord 2147483648) (BitVec.ofNat 64 (Slice.readLE owners.data (intid.toNat * 4) 4)) = true
      then SRes.ok (sWord 0) ()
      else if (BitVec.ofNat 64 (Slice.readLE owners.data (intid.toNat * 4) 4) == caller_slot) = true
      then SRes.ok (sWord 1) () else SRes.ok (sWord 0) () := by
  have hm := gic_intid_mul4_inBounds owners intid hlo hhi hlen; unfold hal_a64_gic_intid_allowed Slice.load
  simp only [sltF 0 hlo, sleF 96 hhi, sltF 0 hcs, sltF 384 hlen, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [ite_pos hm.1, hm.2]

theorem gic_intid_allowed_total (owners : Slice) (caller_slot intid : Word) :
    ∃ v, hal_a64_gic_intid_allowed owners caller_slot intid = SRes.ok v () ∧ (v = 0#64 ∨ v = 1#64) := by
  by_cases hbad : intid.toInt < 0 ∨ 96 ≤ intid.toInt ∨ caller_slot.toInt < 0 ∨ owners.len.toInt < 384
  · exact ⟨0#64, gic_intid_allowed_rejects_invalid_args owners caller_slot intid hbad, Or.inl rfl⟩
  . rw [intid_valid_unfold owners caller_slot intid (by omega) (by omega) (by omega) (by omega)]
    split
    . exact .intro _ (.intro rfl (Or.inl rfl))
    · split
      . exact .intro _ (.intro rfl (Or.inr rfl))
      . exact .intro _ (.intro rfl (Or.inl rfl))

theorem gic_intid_allowed_rejects_negative_owner (owners : Slice) (caller_slot intid : Word)
    (hlo : 0 ≤ intid.toInt) (hhi : intid.toInt < 96) (hlen : 384 ≤ owners.len.toInt)
    (hneg : 2147483648 ≤ Slice.readLE owners.data (intid.toNat * 4) 4) :
    hal_a64_gic_intid_allowed owners caller_slot intid = SRes.ok 0#64 () := by
  by_cases hcs : caller_slot.toInt < 0
  · exact gic_intid_allowed_rejects_invalid_args owners caller_slot intid (Or.inr (Or.inr (Or.inl hcs)))
  . rw [intid_valid_unfold owners caller_slot intid hlo hhi (by omega) hlen, iteT (sleT _ (by rw [rd4_toInt]; omega))]
    rfl

theorem gic_intid_allowed_iff (owners : Slice) (caller_slot intid : Word) :
    hal_a64_gic_intid_allowed owners caller_slot intid = SRes.ok 1#64 () ↔
      0 ≤ intid.toInt ∧ intid.toInt < 96 ∧ 0 ≤ caller_slot.toInt ∧ 384 ≤ owners.len.toInt ∧
      Slice.readLE owners.data (intid.toNat * 4) 4 < 2147483648 ∧
      BitVec.ofNat 64 (Slice.readLE owners.data (intid.toNat * 4) 4) = caller_slot := by
  by_cases hbad : intid.toInt < 0 ∨ 96 ≤ intid.toInt ∨ caller_slot.toInt < 0 ∨ owners.len.toInt < 384
  · rw [gic_intid_allowed_rejects_invalid_args owners caller_slot intid hbad]
    exact .intro (fun h => by cases h) (fun h => by omega)
  . rw [intid_valid_unfold owners caller_slot intid (by omega) (by omega) (by omega) (by omega)]
    by_cases hneg : 2147483648 ≤ Slice.readLE owners.data (intid.toNat * 4) 4
    . rw [iteT (sleT _ (by rw [rd4_toInt]; omega))]; exact .intro (fun h => by cases h) (fun h => by omega)
    . rw [iteF (sleF _ (by rw [rd4_toInt]; omega))]
      by_cases heq : BitVec.ofNat 64 (Slice.readLE owners.data (intid.toNat * 4) 4) = caller_slot
      . rw [iteT (beq_iff_eq.mpr heq)]
        exact .intro (fun _ => .intro (by omega) (.intro (by omega) (.intro (by omega) (.intro (by omega)
          (.intro (by omega) heq))))) (fun _ => rfl)
      . rw [iteF (beq_false_of_ne heq)]; exact .intro (fun h => by cases h) (fun h => absurd h.2.2.2.2.2 heq)

theorem gic_spi_enable_rejects_invalid_intid {σ : Type} (gicd : Slice) (intid : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hbad : intid.toInt < 32 ∨ 96 ≤ intid.toInt) :
    hal_a64_gic_spi_enable gicd intid oracle io = SRes.ok (sWord (-1)) io := by
  unfold hal_a64_gic_spi_enable; rw [iteT (by rcases hbad with h | h <;> first | simp [sltT 32 h] | simp [sleT 96 h])]

private theorem and_mask32_lt (x : Word) : (x &&& 0xffffffff#64).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_and]; have hm : (0xffffffff#64 : Word).toNat = 0xffffffff := rfl
  rw [hm]; have := Nat.and_le_right (n := x.toNat) (m := 0xffffffff); omega

private theorem and_lt_2pow32 (a m : Word) (hm : m.toNat < 2 ^ 32) : (a &&& m).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_and]; have := Nat.and_le_right (n := a.toNat) (m := m.toNat); omega

private theorem or_lt_2pow32 (a b : Word) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| b).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow ha hb

private theorem sFence_eq {s : Type} (oracle : s -> IoOp -> Prod IoReply s) (k : FenceKind) (io : IoEnv s) :
    sFence oracle k io = { state := (oracle io.state (.fence k)).2, events := io.events ++ [.fence k] } := rfl

private theorem spi_enable_offsets (intid : Word) (hlo : 32 ≤ intid.toInt) (hhi : intid.toInt < 96) :
    let reg_idx := sShr intid (sWord 5)
    let bit := sShl (sWord 1) (intid &&& sWord 31)
    let igroupr := sWord 128 + reg_idx * sWord 4
    let isenabler := sWord 256 + reg_idx * sWord 4
    (reg_idx.toNat = intid.toNat / 32) ∧
    (igroupr.toNat = 128 + (intid.toNat / 32) * 4) ∧
    (isenabler.toNat = 256 + (intid.toNat / 32) * 4) ∧
    (igroupr.toNat % 4 = 0) ∧
    (isenabler.toNat % 4 = 0) ∧
    (bit.toNat < 2 ^ 32) ∧
    (igroupr.toInt = (igroupr.toNat : Int)) ∧
    (isenabler.toInt = (isenabler.toNat : Int)) ∧
    ((isenabler + sWord 4).toInt = (isenabler.toNat : Int) + 4) := by
  have hint_nat : (intid.toNat : Int) = intid.toInt := toNat_eq_toInt_of_nonneg intid (by omega)
  have hreg : (sShr intid (sWord 5)).toNat = intid.toNat / 32 := by
    unfold sShr; rw [show (sWord 5).toNat % 64 = 5 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hmul : ((sShr intid (sWord 5)) * sWord 4).toNat = (intid.toNat / 32) * 4 := by
    rw [BitVec.toNat_mul, hreg, show (sWord 4).toNat = 4 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hig : (sWord 128 + (sShr intid (sWord 5)) * sWord 4).toNat = 128 + (intid.toNat / 32) * 4 := by
    rw [BitVec.toNat_add, hmul, show (sWord 128).toNat = 128 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have his : (sWord 256 + (sShr intid (sWord 5)) * sWord 4).toNat = 256 + (intid.toNat / 32) * 4 := by
    rw [BitVec.toNat_add, hmul, show (sWord 256).toNat = 256 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have his4 : ((sWord 256 + (sShr intid (sWord 5)) * sWord 4) + sWord 4).toNat =
      256 + (intid.toNat / 32) * 4 + 4 := by
    rw [BitVec.toNat_add, his, show (sWord 4).toNat = 4 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hmask : (intid &&& sWord 31).toNat < 32 := by
    have := Nat.and_le_right (n := intid.toNat) (m := 31)
    rw [BitVec.toNat_and, show (sWord 31).toNat = 31 from rfl]; omega
  have hbit : (sShl (sWord 1) (intid &&& sWord 31)).toNat < 2 ^ 32 := by
    have hpow : 2 ^ ((intid &&& sWord 31).toNat % 64) < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    unfold sShl
    rw [BitVec.toNat_shiftLeft, show (sWord 1).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (by omega)]
    exact hpow
  have h1 := (toInt_nonneg_of_toNat_lt (sWord 128 + (sShr intid (sWord 5)) * sWord 4) (by omega)).2
  have h2 := (toInt_nonneg_of_toNat_lt (sWord 256 + (sShr intid (sWord 5)) * sWord 4) (by omega)).2
  have h3 := (toInt_nonneg_of_toNat_lt ((sWord 256 + (sShr intid (sWord 5)) * sWord 4) + sWord 4) (by omega)).2
  exact .intro hreg <| .intro hig <| .intro his <| .intro (by omega) <| .intro (by omega) <| .intro hbit <|
    .intro h1 <| .intro h2 (by omega)

theorem gic_spi_enable_rejects_short_slice {σ : Type} (gicd : Slice) (intid : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlo : 32 ≤ intid.toInt) (hhi : intid.toInt < 96)
    (hshort : gicd.len.toInt < (256 + (intid.toNat / 32) * 4 + 4 : Int)) :
    hal_a64_gic_spi_enable gicd intid oracle io = SRes.ok (sWord (-1)) io := by
  have h := spi_enable_offsets intid hlo hhi; dsimp only at h; unfold hal_a64_gic_spi_enable
  simp only [sltF 32 hlo, sleF 96 hhi, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [iteT ((slt_iff_toInt_lt gicd.len ((sWord 256 + sShr intid (sWord 5) * sWord 4) + sWord 4)).mpr
    (by have := h.2.2.1; have := h.2.2.2.2.2.2.2.2; omega))]

theorem gic_spi_enable_traps_misaligned {σ : Type} (gicd : Slice) (intid : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlo : 32 ≤ intid.toInt) (hhi : intid.toInt < 96)
    (hlen : (256 + (intid.toNat / 32) * 4 + 4 : Int) ≤ gicd.len.toInt)
    (hmis : gicd.base.toNat % 4 ≠ 0) :
    hal_a64_gic_spi_enable gicd intid oracle io = SRes.trap io := by
  have h := spi_enable_offsets intid hlo hhi; dsimp only at h; unfold hal_a64_gic_spi_enable
  simp only [sltF 32 hlo, sleF 96 hhi, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [iteF ((slt_false_iff gicd.len ((sWord 256 + sShr intid (sWord 5) * sWord 4) + sWord 4)).mpr
    (by have := h.2.2.1; have := h.2.2.2.2.2.2.2.2; omega)), mmioLoad_traps_on_misaligned 4 oracle gicd _ io
        (Or.inl hmis)]

theorem gic_spi_enable_exact_trace {σ : Type} (gicd : Slice) (intid : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlo : 32 ≤ intid.toInt) (hhi : intid.toInt < 96)
    (hlen : (256 + (intid.toNat / 32) * 4 + 4 : Int) ≤ gicd.len.toInt)
    (halign : gicd.base.toNat % 4 = 0) :
    let reg_idx := sShr intid (sWord 5)
    let bit := sShl (sWord 1) (intid &&& sWord 31)
    let igroupr := sWord 128 + reg_idx * sWord 4
    let isenabler := sWord 256 + reg_idx * sWord 4
    let (r1, st1) := oracle io.state (.mmioLoad gicd.base 4 igroupr)
    let cur := r1.wordVal &&& 0xffffffff#64
    let (_, st2) := oracle st1 (.mmioStore gicd.base 4 igroupr (cur ||| bit))
    let (_, st3) := oracle st2 (.mmioStore gicd.base 4 isenabler bit)
    hal_a64_gic_spi_enable gicd intid oracle io =
      SRes.ok 0#64 {
        state := st3,
        events := io.events ++ [
          .mmioLoad gicd.base 4 igroupr cur,
          .mmioStore gicd.base 4 igroupr (cur ||| bit),
          .mmioStore gicd.base 4 isenabler bit
        ]
      } := by
  have h := spi_enable_offsets intid hlo hhi; dsimp only at h
  have hig := h.2.1; have his := h.2.2.1; have hig_i := h.2.2.2.2.2.2.1; have his_i := h.2.2.2.2.2.2.2.1
  unfold hal_a64_gic_spi_enable; simp only [sltF 32 hlo, sleF 96 hhi, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [iteF ((slt_false_iff gicd.len ((sWord 256 + sShr intid (sWord 5) * sWord 4) + sWord 4)).mpr
    (by have := h.2.2.2.2.2.2.2.2; omega))]
  have hbin_ig : gicd.inBoundsProp (sWord 128 + sShr intid (sWord 5) * sWord 4) 4 := by unfold Slice.inBoundsProp; omega
  have hbin_is : gicd.inBoundsProp (sWord 256 + sShr intid (sWord 5) * sWord 4) 4 := by unfold Slice.inBoundsProp; omega
  have hal_ig : gicd.isAligned (sWord 128 + sShr intid (sWord 5) * sWord 4) 4 := .intro halign h.2.2.2.1
  have hal_is : gicd.isAligned (sWord 256 + sShr intid (sWord 5) * sWord 4) 4 := .intro halign h.2.2.2.2.1
  rw [mmioLoad4_aligned_step oracle gicd _ io hbin_ig hal_ig]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicd _ _ _ hbin_ig hal_ig
    (by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (and_mask32_lt _) h.2.2.2.2.2.1)]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicd _ _ _ hbin_is hal_is h.2.2.2.2.2.1]; dsimp only []
  simp only [List.append_assoc]; exact rfl

theorem gic_dist_enable_rejects_short_slice {σ : Type} (gicd : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hshort : gicd.len.toInt < 4) :
    hal_a64_gic_dist_enable gicd oracle io = SRes.ok (sWord (-1)) io := by
  unfold hal_a64_gic_dist_enable; rw [iteT (sltT 4 hshort)]

theorem gic_dist_enable_traps_misaligned {σ : Type} (gicd : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 4 ≤ gicd.len.toInt) (hmis : gicd.base.toNat % 4 ≠ 0) :
    hal_a64_gic_dist_enable gicd oracle io = SRes.trap io := by
  unfold hal_a64_gic_dist_enable
  rw [iteF (sltF 4 hlen), mmioLoad_traps_on_misaligned 4 oracle gicd (sWord 0) io (Or.inl hmis)]

theorem gic_dist_enable_loop0_clear_immediate {σ : Type} (f : Nat)
    (oracle : σ → IoOp → IoReply × σ) (gicd : Slice) (io : IoEnv σ)
    (hlen : 4 ≤ gicd.len.toInt) (halign : gicd.base.toNat % 4 = 0)
    (hclr : (((oracle io.state (.mmioLoad gicd.base 4 0#64)).1.wordVal &&& 0xffffffff#64) &&& sWord 2147483648) = 0#64) :
    let (raw, st') := oracle io.state (.mmioLoad gicd.base 4 0#64)
    let val := raw.wordVal &&& 0xffffffff#64
    hal_a64_gic_dist_enable_loop_0 (f + 2) oracle gicd 0#64 0#64 io =
      SRes.ok (Flow.next (1#64, 0#64)) { state := st', events := io.events ++ [.mmioLoad gicd.base 4 0#64 val] } := by
  unfold hal_a64_gic_dist_enable_loop_0
  simp only [show BitVec.slt 0#64 (sWord 1000000) = true by decide, show (0#64 == sWord 0) = true from rfl,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [show sWord 0 = 0#64 from rfl, mmioLoad4_aligned_step oracle gicd 0#64 io (inb4 0 (by decide) (by omega))
    (.intro halign rfl)]
  dsimp only []; rw [iteT (by rw [hclr]; rfl)]; unfold hal_a64_gic_dist_enable_loop_0
  simp only [show (sWord 1 == sWord 0) = false from rfl, Bool.and_false, Bool.not_false, ite_true]; rfl

private theorem gic_dist_loop0_timeout_aux {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (gicd : Slice)
    (hlen : 4 ≤ gicd.len.toInt) (halign : gicd.base.toNat % 4 = 0)
    (hbusy : ∀ st, (((oracle st (.mmioLoad gicd.base 4 0#64)).1.wordVal &&& 0xffffffff#64) &&& sWord 2147483648) ≠ 0#64) :
    ∀ k f (spins : Nat) (io : IoEnv σ),
      spins + k = 1000000 → k < f →
      ∃ (st' : σ) (polls : List IoEvent),
        polls.length = k ∧
        (∀ e ∈ polls, ∃ v, e = .mmioLoad gicd.base 4 0#64 v) ∧
        hal_a64_gic_dist_enable_loop_0 f oracle gicd 0#64 (BitVec.ofNat 64 spins) io =
          SRes.ok (Flow.next (0#64, BitVec.ofNat 64 1000000)) { state := st', events := io.events ++ polls }
  | 0, f, spins, io, hsum, hf => by
    cases f with
    | zero => omega
    | succ f' =>
      have hsp : spins = 1000000 := by omega
      subst hsp; unfold hal_a64_gic_dist_enable_loop_0
      exact .intro io.state (.intro [] (.intro rfl (.intro (fun _ h => by simp at h)
        (by simp [show BitVec.slt (BitVec.ofNat 64 1000000) (sWord 1000000) = false by decide]))))
  | k + 1, f, spins, io, hsum, hf => by
    cases f with
    | zero => omega
    | succ f' =>
      unfold hal_a64_gic_dist_enable_loop_0
      simp only [spins_lt spins (by omega), show (0#64 == sWord 0) = true from rfl, Bool.and_self, Bool.not_true,
        Bool.false_eq_true, ite_false]
      rw [show sWord 0 = 0#64 from rfl, mmioLoad4_aligned_step oracle gicd 0#64 io (inb4 0 (by decide) (by omega))
        (.intro halign rfl)]
      dsimp only []; rw [iteF (beq_false_of_ne (hbusy io.state)), ofNat_add_one spins (by omega)]
      have .intro st' (.intro polls' (.intro hplen (.intro hpall hrec))) :=
        gic_dist_loop0_timeout_aux oracle gicd hlen halign hbusy k f' (spins + 1)
          { state := (oracle io.state (.mmioLoad gicd.base 4 0#64)).2,
            events := io.events ++ [.mmioLoad gicd.base 4 0#64
              ((oracle io.state (.mmioLoad gicd.base 4 0#64)).1.wordVal &&& 0xffffffff#64)] }
          (by omega) (by omega)
      refine .intro st' (.intro (.mmioLoad gicd.base 4 0#64
        ((oracle io.state (.mmioLoad gicd.base 4 0#64)).1.wordVal &&& 0xffffffff#64) :: polls')
        (.intro (by simp [hplen]) (.intro ?_ ?_)))
      · intro e he
        cases he with
        | head => exact .intro _ rfl
        | tail _ hm => exact hpall e hm
      · rw [hrec]; simp [List.append_assoc]

theorem gic_dist_enable_timeout_returns_neg2 {σ : Type} (gicd : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 4 ≤ gicd.len.toInt) (halign : gicd.base.toNat % 4 = 0)
    (hbusy : ∀ st, (((oracle st (.mmioLoad gicd.base 4 0#64)).1.wordVal &&& 0xffffffff#64) &&& sWord 2147483648) ≠ 0#64) :
    let cur := (oracle io.state (.mmioLoad gicd.base 4 0#64)).1.wordVal &&& 0xffffffff#64
    ∃ (st' : σ) (polls : List IoEvent),
      polls.length = 1000000 ∧
      (∀ e ∈ polls, ∃ v, e = .mmioLoad gicd.base 4 0#64 v) ∧
      hal_a64_gic_dist_enable gicd oracle io =
        SRes.ok (sWord (-2)) {
          state := st',
          events := io.events ++ [
            .mmioLoad gicd.base 4 0#64 cur,
            .mmioStore gicd.base 4 0#64 (cur &&& sWord 4294967288),
            .fence .seq
          ] ++ polls
        } := by
  have hb : gicd.inBoundsProp 0#64 4 := inb4 0 (by decide) (by omega); unfold hal_a64_gic_dist_enable
  rw [iteF (sltF 4 hlen), show sWord 0 = 0#64 from rfl,
      mmioLoad4_aligned_step oracle gicd 0#64 io hb (.intro halign rfl)]
  dsimp only []
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb (.intro halign rfl) (and_lt_2pow32 _ _ (by decide))]
  dsimp only []; let cur := (oracle io.state (.mmioLoad gicd.base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st2 := (oracle (oracle io.state (.mmioLoad gicd.base 4 0#64)).2 (.mmioStore gicd.base 4 0#64
      (cur &&& sWord 4294967288))).2
  obtain ⟨st', polls, hplen, hpall, hloop⟩ :=
    gic_dist_loop0_timeout_aux oracle gicd hlen halign hbusy 1000000 defaultFuel 0
      { state := (oracle st2 (.fence .seq)).2,
        events := io.events ++ [.mmioLoad gicd.base 4 0#64 cur] ++ [.mmioStore gicd.base 4 0#64
            (cur &&& sWord 4294967288)]
          ++ [.fence .seq] } rfl (by have := defaultFuel_ge_2m; omega)
  rw [show (BitVec.ofNat 64 0) = 0#64 from rfl] at hloop; rw [sFence_eq]; erw [hloop]
  refine .intro st' (.intro polls (.intro hplen (.intro hpall ?_)))
  simp only [List.append_assoc, List.singleton_append]; rfl

-- Simple latching GICD_CTLR oracle (stores update the 32-bit register immediately, RWP = 0)
private def gicdLatchOracle (st : Word) (op : IoOp) : IoReply × Word :=
  match op with
  | .mmioLoad _ 4 _ => (.word st, st)
  | .mmioStore _ 4 _ v => (.unit, v &&& 0xffffffff#64)
  | _ => (.unit, st)

private theorem mask32_id (x : Word) (hx : x.toNat < 2 ^ 32) : x &&& 0xffffffff#64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffff#64 : Word).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hx

private theorem rwp0_of_lt_2pow31 (x : Word) (hx : x.toNat < 2 ^ 31) :
    x &&& sWord 2147483648 = 0#64 := by
  have h : x = x &&& 0x7fffffff#64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, show (0x7fffffff#64 : Word).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_eq_of_lt hx).symm)
  rw [h, BitVec.and_assoc, show (0x7fffffff#64 : Word) &&& sWord 2147483648 = 0#64 from rfl, BitVec.and_zero]

private theorem and_or_absorb (x m : Word) : (x &&& m) ||| m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases m.getLsbD i <;> simp

-- The three GICD_CTLR RWP poll loops have identical bodies.
private theorem dist_loop1_eq {s : Type} : forall (f : Nat) (o : s -> IoOp -> Prod IoReply s) (g : Slice) (a b : Word)
    (io : IoEnv s), hal_a64_gic_dist_enable_loop_1 f o g a b io = hal_a64_gic_dist_enable_loop_0 f o g a b io
  | 0, _, _, _, _, _ => rfl
  | f + 1, o, g, a, b, io => by
    unfold hal_a64_gic_dist_enable_loop_1 hal_a64_gic_dist_enable_loop_0; simp only [dist_loop1_eq f]

private theorem dist_loop2_eq {s : Type} : forall (f : Nat) (o : s -> IoOp -> Prod IoReply s) (g : Slice) (a b : Word)
    (io : IoEnv s), hal_a64_gic_dist_enable_loop_2 f o g a b io = hal_a64_gic_dist_enable_loop_0 f o g a b io
  | 0, _, _, _, _, _ => rfl
  | f + 1, o, g, a, b, io => by
    unfold hal_a64_gic_dist_enable_loop_2 hal_a64_gic_dist_enable_loop_0; simp only [dist_loop2_eq f]

theorem gic_dist_enable_latch_exact_trace (gicd : Slice) (init_ctlr : Word) (events : List IoEvent)
    (hlen : 4 ≤ gicd.len.toInt) (halign : gicd.base.toNat % 4 = 0)
    (hinit : init_ctlr.toNat < 2 ^ 31) :
    let v1 := init_ctlr &&& sWord 4294967288
    let v2 := v1 ||| sWord 16
    let v3 := v2 ||| sWord 2
    hal_a64_gic_dist_enable gicd gicdLatchOracle { state := init_ctlr, events := events } =
      SRes.ok 0#64 {
        state := v3,
        events := events ++ [
          .mmioLoad gicd.base 4 0#64 init_ctlr,
          .mmioStore gicd.base 4 0#64 v1,
          .fence .seq,
          .mmioLoad gicd.base 4 0#64 v1,
          .mmioLoad gicd.base 4 0#64 v1,
          .mmioStore gicd.base 4 0#64 v2,
          .fence .seq,
          .mmioLoad gicd.base 4 0#64 v2,
          .mmioLoad gicd.base 4 0#64 v2,
          .mmioStore gicd.base 4 0#64 v3,
          .fence .seq,
          .mmioLoad gicd.base 4 0#64 v3,
          .mmioLoad gicd.base 4 0#64 v3,
          .fence .seq
        ]
      } := by
  let v1 := init_ctlr &&& sWord 4294967288; let v2 := v1 ||| sWord 16; let v3 := v2 ||| sWord 2
  have hv1_lt : v1.toNat < 2 ^ 31 := by
    rw [BitVec.toNat_and]; have := Nat.and_le_left (n := init_ctlr.toNat) (m := (sWord 4294967288).toNat); omega
  have hv2_lt : v2.toNat < 2 ^ 31 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow hv1_lt (by decide)
  have hv3_lt : v3.toNat < 2 ^ 31 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow hv2_lt (by decide)
  have hv1_7 : v1 &&& sWord 7 = 0#64 := by
    show init_ctlr &&& sWord 4294967288 &&& sWord 7 = 0#64
    rw [BitVec.and_assoc, show sWord 4294967288 &&& sWord 7 = 0#64 from rfl, BitVec.and_zero]
  have hv2_7 : v2 &&& sWord 7 = 0#64 := by
    show (v1 ||| sWord 16) &&& sWord 7 = 0#64
    rw [BitVec.and_or_distrib_right, hv1_7, show sWord 16 &&& sWord 7 = 0#64 from rfl, BitVec.zero_or]
  have hv2_16 : v2 &&& sWord 16 = sWord 16 := by
    show (init_ctlr &&& sWord 4294967288 ||| sWord 16) &&& sWord 16 = sWord 16
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc, show sWord 4294967288 &&& sWord 16 = sWord 16 from rfl,
      BitVec.and_self, and_or_absorb]
  have hv3_18 : v3 &&& sWord 18 = sWord 18 := by
    show (init_ctlr &&& sWord 4294967288 ||| sWord 16 ||| sWord 2) &&& sWord 18 = sWord 18
    rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_assoc,
      show sWord 4294967288 &&& sWord 18 = sWord 16 from rfl, show sWord 16 &&& sWord 18 = sWord 16 from rfl,
      show sWord 2 &&& sWord 18 = sWord 2 from rfl, and_or_absorb]; rfl
  have hb : gicd.inBoundsProp 0#64 4 := inb4 0 (by decide) (by omega)
  have ha : gicd.isAligned 0#64 4 := ⟨halign, rfl⟩
  have hf : forall (v : Word) evs, sFence gicdLatchOracle FenceKind.seq { state := v, events := evs } =
      { state := v, events := evs ++ [.fence .seq] } := fun _ _ => rfl
  have hclr : forall v : Word, v.toNat < 2 ^ 31 -> (v &&& 0xffffffff#64) &&& sWord 2147483648 = 0#64 :=
    fun v hv => by rw [mask32_id v (by omega)]; exact rwp0_of_lt_2pow31 v hv
  unfold hal_a64_gic_dist_enable
  rw [iteF (sltF 4 hlen), show sWord 0 = 0#64 from rfl, mmioLoad4_aligned_step gicdLatchOracle gicd 0#64 _ hb ha]
  dsimp only [gicdLatchOracle, IoReply.wordVal]
  rw [mask32_id init_ctlr (by omega), mmioStore4_aligned_step gicdLatchOracle gicd 0#64 v1 _ hb ha (by omega)]
  dsimp only [gicdLatchOracle]
  rw [mask32_id v1 (by omega), hf, df2, gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) gicdLatchOracle gicd _
    hlen halign (by exact hclr v1 hv1_lt)]
  dsimp only [gicdLatchOracle, IoReply.wordVal]
  rw [mask32_id v1 (by omega), ite_neg (by decide), mmioLoad4_aligned_step gicdLatchOracle gicd 0#64 _ hb ha]
  dsimp only [gicdLatchOracle, IoReply.wordVal]; rw [mask32_id v1 (by omega), hv1_7, ite_neg (by decide)]
  rw [mmioStore4_aligned_step gicdLatchOracle gicd 0#64 v2 _ hb ha (by omega)]; dsimp only [gicdLatchOracle]
  rw [mask32_id v2 (by omega), hf, dist_loop1_eq, gic_dist_enable_loop0_clear_immediate (defaultFuel - 2)
    gicdLatchOracle gicd _ hlen halign (by exact hclr v2 hv2_lt)]
  dsimp only [gicdLatchOracle, IoReply.wordVal]
  rw [mask32_id v2 (by omega), ite_neg (by decide), mmioLoad4_aligned_step gicdLatchOracle gicd 0#64 _ hb ha]
  dsimp only [gicdLatchOracle, IoReply.wordVal]; rw [mask32_id v2 (by omega), hv2_16, hv2_7, ite_neg (by decide)]
  rw [mmioStore4_aligned_step gicdLatchOracle gicd 0#64 v3 _ hb ha (by omega)]; dsimp only [gicdLatchOracle]
  rw [mask32_id v3 (by omega), hf, dist_loop2_eq, gic_dist_enable_loop0_clear_immediate (defaultFuel - 2)
    gicdLatchOracle gicd _ hlen halign (by exact hclr v3 hv3_lt)]
  dsimp only [gicdLatchOracle, IoReply.wordVal]
  rw [mask32_id v3 (by omega), ite_neg (by decide), mmioLoad4_aligned_step gicdLatchOracle gicd 0#64 _ hb ha]
  dsimp only [gicdLatchOracle, IoReply.wordVal]; rw [mask32_id v3 (by omega), hv3_18, ite_neg (by decide), hf]
  simp only [List.append_assoc]; rfl

-- Helper: step a single 32-bit MMIO load on any conforming oracle
private abbrev stepLoad4 {σ : Type} (oracle : σ → IoOp → IoReply × σ) (base off : Word) (st : σ) : Word × σ :=
  ((oracle st (.mmioLoad base 4 off)).1.wordVal &&& 0xffffffff#64, (oracle st (.mmioLoad base 4 off)).2)

-- Helper: step a single 32-bit MMIO store on any conforming oracle
private abbrev stepStore4 {σ : Type} (oracle : σ → IoOp → IoReply × σ) (base off v : Word) (st : σ) : σ :=
  (oracle st (.mmioStore base 4 off v)).2

-- Helper: step a fence on any conforming oracle
private abbrev stepFence {σ : Type} (oracle : σ → IoOp → IoReply × σ) (k : FenceKind) (st : σ) : σ :=
  (oracle st (.fence k)).2

-- Compact sequential oracle-trace record for GICD_CTLR 3-phase enable (avoids nested term duplication).
structure GicdTrace (σ : Type) where
  cur : Word
  st1 : σ
  w1 : Word
  st2 : σ
  st3 : σ
  p1 : Word
  st4 : σ
  v1 : Word
  st5 : σ
  w2 : Word
  st6 : σ
  st7 : σ
  p2 : Word
  st8 : σ
  v2 : Word
  st9 : σ
  w3 : Word
  st10 : σ
  st11 : σ
  p3 : Word
  st12 : σ
  v3 : Word
  st13 : σ
  st14 : σ

def mkGicdTrace {σ : Type} (oracle : σ → IoOp → IoReply × σ) (base : Word) (st0 : σ) : GicdTrace σ :=
  let cur := (oracle st0 (.mmioLoad base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st1 := (oracle st0 (.mmioLoad base 4 0#64)).2
  let w1 := cur &&& sWord 4294967288
  let st2 := (oracle st1 (.mmioStore base 4 0#64 w1)).2
  let st3 := (oracle st2 (.fence .seq)).2
  let p1 := (oracle st3 (.mmioLoad base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st4 := (oracle st3 (.mmioLoad base 4 0#64)).2
  let v1 := (oracle st4 (.mmioLoad base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st5 := (oracle st4 (.mmioLoad base 4 0#64)).2
  let w2 := v1 ||| sWord 16
  let st6 := (oracle st5 (.mmioStore base 4 0#64 w2)).2
  let st7 := (oracle st6 (.fence .seq)).2
  let p2 := (oracle st7 (.mmioLoad base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st8 := (oracle st7 (.mmioLoad base 4 0#64)).2
  let v2 := (oracle st8 (.mmioLoad base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st9 := (oracle st8 (.mmioLoad base 4 0#64)).2
  let w3 := v2 ||| sWord 2
  let st10 := (oracle st9 (.mmioStore base 4 0#64 w3)).2
  let st11 := (oracle st10 (.fence .seq)).2
  let p3 := (oracle st11 (.mmioLoad base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st12 := (oracle st11 (.mmioLoad base 4 0#64)).2
  let v3 := (oracle st12 (.mmioLoad base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st13 := (oracle st12 (.mmioLoad base 4 0#64)).2
  let st14 := (oracle st13 (.fence .seq)).2
  { cur, st1, w1, st2, st3, p1, st4, v1, st5, w2, st6, st7, p2, st8, v2, st9, w3, st10, st11, p3, st12, v3, st13, st14 }

theorem gic_dist_enable_readback1_mismatch {σ : Type} (gicd : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 4 ≤ gicd.len.toInt) (halign : gicd.base.toNat % 4 = 0)
    (hrwp1 : ((mkGicdTrace oracle gicd.base io.state).p1 &&& sWord 2147483648) = 0#64)
    (hbad1 : ((mkGicdTrace oracle gicd.base io.state).v1 &&& sWord 7) ≠ 0#64) :
    let tr := mkGicdTrace oracle gicd.base io.state
    hal_a64_gic_dist_enable gicd oracle io =
      SRes.ok (sWord (-3)) {
        state := tr.st5,
        events := io.events ++ [
          .mmioLoad gicd.base 4 0#64 tr.cur,
          .mmioStore gicd.base 4 0#64 tr.w1,
          .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p1,
          .mmioLoad gicd.base 4 0#64 tr.v1
        ]
      } := by
  have hb : gicd.inBoundsProp 0#64 4 := inb4 0 (by decide) (by omega)
  have ha : gicd.isAligned 0#64 4 := .intro halign rfl; unfold hal_a64_gic_dist_enable
  rw [iteF (sltF 4 hlen), show sWord 0 = 0#64 from rfl, mmioLoad4_aligned_step oracle gicd 0#64 io hb ha]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (and_lt_2pow32 _ _ (by decide))]; dsimp only []
  rw [sFence_eq, df2,
      gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen halign (by exact hrwp1)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteT (by exact bne_iff_ne.mpr hbad1)]; simp only [List.append_assoc]; exact rfl

theorem gic_dist_enable_readback2_mismatch {σ : Type} (gicd : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 4 ≤ gicd.len.toInt) (halign : gicd.base.toNat % 4 = 0)
    (hrwp1 : ((mkGicdTrace oracle gicd.base io.state).p1 &&& sWord 2147483648) = 0#64)
    (hok1 : ((mkGicdTrace oracle gicd.base io.state).v1 &&& sWord 7) = 0#64)
    (hrwp2 : ((mkGicdTrace oracle gicd.base io.state).p2 &&& sWord 2147483648) = 0#64)
    (hbad2 : ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 16) ≠ sWord 16 ∨
             ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 7) ≠ 0#64) :
    let tr := mkGicdTrace oracle gicd.base io.state
    hal_a64_gic_dist_enable gicd oracle io =
      SRes.ok (sWord (-3)) {
        state := tr.st9,
        events := io.events ++ [
          .mmioLoad gicd.base 4 0#64 tr.cur, .mmioStore gicd.base 4 0#64 tr.w1, .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p1, .mmioLoad gicd.base 4 0#64 tr.v1,
          .mmioStore gicd.base 4 0#64 tr.w2, .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p2, .mmioLoad gicd.base 4 0#64 tr.v2
        ]
      } := by
  have hb : gicd.inBoundsProp 0#64 4 := inb4 0 (by decide) (by omega)
  have ha : gicd.isAligned 0#64 4 := .intro halign rfl; unfold hal_a64_gic_dist_enable
  rw [iteF (sltF 4 hlen), show sWord 0 = 0#64 from rfl, mmioLoad4_aligned_step oracle gicd 0#64 io hb ha]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (and_lt_2pow32 _ _ (by decide))]; dsimp only []
  rw [sFence_eq, df2,
      gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen halign (by exact hrwp1)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteF (by change ((mkGicdTrace oracle gicd.base io.state).v1 &&& sWord 7 != 0#64) = false; rw [hok1]; rfl)]
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (or_lt_2pow32 _ _ (and_mask32_lt _) (by decide))]
  dsimp only []
  rw [sFence_eq, dist_loop1_eq, gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen
    halign (by exact hrwp2)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteT (by
    change (((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 16 != sWord 16) ||
      ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 7 != 0#64)) = true
    rcases hbad2 with h | h <;> simp [bne_iff_ne.mpr h])]
  simp only [List.append_assoc]; exact rfl

theorem gic_dist_enable_readback3_mismatch {σ : Type} (gicd : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 4 ≤ gicd.len.toInt) (halign : gicd.base.toNat % 4 = 0)
    (hrwp1 : ((mkGicdTrace oracle gicd.base io.state).p1 &&& sWord 2147483648) = 0#64)
    (hok1 : ((mkGicdTrace oracle gicd.base io.state).v1 &&& sWord 7) = 0#64)
    (hrwp2 : ((mkGicdTrace oracle gicd.base io.state).p2 &&& sWord 2147483648) = 0#64)
    (hok2 : ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 16) = sWord 16 ∧
            ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 7) = 0#64)
    (hrwp3 : ((mkGicdTrace oracle gicd.base io.state).p3 &&& sWord 2147483648) = 0#64)
    (hbad3 : ((mkGicdTrace oracle gicd.base io.state).v3 &&& sWord 18) ≠ sWord 18) :
    let tr := mkGicdTrace oracle gicd.base io.state
    hal_a64_gic_dist_enable gicd oracle io =
      SRes.ok (sWord (-3)) {
        state := tr.st13,
        events := io.events ++ [
          .mmioLoad gicd.base 4 0#64 tr.cur, .mmioStore gicd.base 4 0#64 tr.w1, .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p1, .mmioLoad gicd.base 4 0#64 tr.v1,
          .mmioStore gicd.base 4 0#64 tr.w2, .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p2, .mmioLoad gicd.base 4 0#64 tr.v2,
          .mmioStore gicd.base 4 0#64 tr.w3, .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p3, .mmioLoad gicd.base 4 0#64 tr.v3
        ]
      } := by
  have hb : gicd.inBoundsProp 0#64 4 := inb4 0 (by decide) (by omega)
  have ha : gicd.isAligned 0#64 4 := .intro halign rfl; unfold hal_a64_gic_dist_enable
  rw [iteF (sltF 4 hlen), show sWord 0 = 0#64 from rfl, mmioLoad4_aligned_step oracle gicd 0#64 io hb ha]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (and_lt_2pow32 _ _ (by decide))]; dsimp only []
  rw [sFence_eq, df2,
      gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen halign (by exact hrwp1)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteF (by change ((mkGicdTrace oracle gicd.base io.state).v1 &&& sWord 7 != 0#64) = false; rw [hok1]; rfl)]
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (or_lt_2pow32 _ _ (and_mask32_lt _) (by decide))]
  dsimp only []
  rw [sFence_eq, dist_loop1_eq, gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen
    halign (by exact hrwp2)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteF (by change (((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 16 != sWord 16) ||
      ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 7 != 0#64)) = false; rw [hok2.1, hok2.2]; rfl)]
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (or_lt_2pow32 _ _ (and_mask32_lt _) (by decide))]
  dsimp only []
  rw [sFence_eq, dist_loop2_eq, gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen
    halign (by exact hrwp3)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteT (by exact bne_iff_ne.mpr hbad3)]; simp only [List.append_assoc]; exact rfl

-- Generalized arbitrary-oracle GICD enable theorem: works for ANY initial cur (including bit 31 RWP set!)
theorem gic_dist_enable_any_oracle_exact_trace {σ : Type} (gicd : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 4 ≤ gicd.len.toInt) (halign : gicd.base.toNat % 4 = 0)
    (hrwp1 : ((mkGicdTrace oracle gicd.base io.state).p1 &&& sWord 2147483648) = 0#64)
    (hok1 : ((mkGicdTrace oracle gicd.base io.state).v1 &&& sWord 7) = 0#64)
    (hrwp2 : ((mkGicdTrace oracle gicd.base io.state).p2 &&& sWord 2147483648) = 0#64)
    (hok2 : ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 16) = sWord 16 ∧
            ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 7) = 0#64)
    (hrwp3 : ((mkGicdTrace oracle gicd.base io.state).p3 &&& sWord 2147483648) = 0#64)
    (hok3 : ((mkGicdTrace oracle gicd.base io.state).v3 &&& sWord 18) = sWord 18) :
    let tr := mkGicdTrace oracle gicd.base io.state
    hal_a64_gic_dist_enable gicd oracle io =
      SRes.ok 0#64 {
        state := tr.st14,
        events := io.events ++ [
          .mmioLoad gicd.base 4 0#64 tr.cur, .mmioStore gicd.base 4 0#64 tr.w1, .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p1, .mmioLoad gicd.base 4 0#64 tr.v1,
          .mmioStore gicd.base 4 0#64 tr.w2, .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p2, .mmioLoad gicd.base 4 0#64 tr.v2,
          .mmioStore gicd.base 4 0#64 tr.w3, .fence .seq,
          .mmioLoad gicd.base 4 0#64 tr.p3, .mmioLoad gicd.base 4 0#64 tr.v3, .fence .seq
        ]
      } := by
  have hb : gicd.inBoundsProp 0#64 4 := inb4 0 (by decide) (by omega)
  have ha : gicd.isAligned 0#64 4 := .intro halign rfl; unfold hal_a64_gic_dist_enable
  rw [iteF (sltF 4 hlen), show sWord 0 = 0#64 from rfl, mmioLoad4_aligned_step oracle gicd 0#64 io hb ha]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (and_lt_2pow32 _ _ (by decide))]; dsimp only []
  rw [sFence_eq, df2,
      gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen halign (by exact hrwp1)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteF (by change ((mkGicdTrace oracle gicd.base io.state).v1 &&& sWord 7 != 0#64) = false; rw [hok1]; rfl)]
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (or_lt_2pow32 _ _ (and_mask32_lt _) (by decide))]
  dsimp only []
  rw [sFence_eq, dist_loop1_eq, gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen
    halign (by exact hrwp2)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteF (by change (((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 16 != sWord 16) ||
      ((mkGicdTrace oracle gicd.base io.state).v2 &&& sWord 7 != 0#64)) = false; rw [hok2.1, hok2.2]; rfl)]
  rw [mmioStore4_aligned_step oracle gicd 0#64 _ _ hb ha (or_lt_2pow32 _ _ (and_mask32_lt _) (by decide))]
  dsimp only []
  rw [sFence_eq, dist_loop2_eq, gic_dist_enable_loop0_clear_immediate (defaultFuel - 2) oracle gicd _ hlen
    halign (by exact hrwp3)]
  dsimp only []; rw [ite_neg (by decide), mmioLoad4_aligned_step oracle gicd 0#64 _ hb ha]; dsimp only []
  rw [iteF (by change ((mkGicdTrace oracle gicd.base io.state).v3 &&& sWord 18 != sWord 18) = false; rw [hok3]; rfl)]
  rw [sFence_eq]; simp only [List.append_assoc]; exact rfl

theorem gic_redist_wake_rejects_short_slice {σ : Type} (gicr : Slice) (aff32 : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hshort : gicr.len.toInt < 131072) :
    hal_a64_gic_redist_wake gicr aff32 oracle io = SRes.ok (sWord (-1)) io := by
  unfold hal_a64_gic_redist_wake; rw [iteT (sltT 131072 hshort)]

theorem gic_redist_wake_traps_misaligned {σ : Type} (gicr : Slice) (aff32 : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 131072 ≤ gicr.len.toInt) (hmis : gicr.base.toNat % 4 ≠ 0) :
    hal_a64_gic_redist_wake gicr aff32 oracle io = SRes.trap io := by
  unfold hal_a64_gic_redist_wake; rw [iteF (sltF 131072 hlen), df1]; dsimp only [hal_a64_gic_redist_wake_loop_0]
  rw [iteF (by rw [show sWord 0 + sWord 131072 = sWord 131072 from rfl, sleT 131072 hlen]; rfl),
    mmioLoad_traps_on_misaligned 4 oracle gicr _ io (Or.inl hmis)]

theorem gic_redist_wake_last_frame_not_found {σ : Type} (gicr : Slice) (aff32 : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 131072 ≤ gicr.len.toInt) (halign : gicr.base.toNat % 4 = 0)
    (hne : ((oracle (oracle io.state (.mmioLoad gicr.base 4 8#64)).2 (.mmioLoad gicr.base 4 12#64)).1.wordVal &&& 0xffffffff#64) ≠
      (aff32 &&& sWord 4294967295))
    (hlast : (((oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64) &&& sWord 16) ≠ 0#64) :
    let (r1, st1) := oracle io.state (.mmioLoad gicr.base 4 8#64)
    let lo := r1.wordVal &&& 0xffffffff#64
    let (r2, st2) := oracle st1 (.mmioLoad gicr.base 4 12#64)
    let hi := r2.wordVal &&& 0xffffffff#64
    hal_a64_gic_redist_wake gicr aff32 oracle io =
      SRes.ok (sWord (-4)) {
        state := st2,
        events := io.events ++ [.mmioLoad gicr.base 4 8#64 lo, .mmioLoad gicr.base 4 12#64 hi]
      } := by
  unfold hal_a64_gic_redist_wake; rw [iteF (sltF 131072 hlen), df1]; dsimp only [hal_a64_gic_redist_wake_loop_0]
  rw [iteF (by rw [show sWord 0 + sWord 131072 = sWord 131072 from rfl, sleT 131072 hlen]; rfl),
    show sWord 0 + sWord 8 = 8#64 from rfl, show sWord 0 + sWord 12 = 12#64 from rfl]
  rw [mmioLoad4_aligned_step oracle gicr 8#64 io (inb4 8 (by decide) (by omega)) (.intro halign rfl)]; dsimp only []
  rw [mmioLoad4_aligned_step oracle gicr 12#64 _ (inb4 12 (by decide) (by omega)) (.intro halign rfl)]; dsimp only []
  rw [iteF (beq_false_of_ne hne), iteT (by exact bne_iff_ne.mpr hlast)]; simp only [List.append_assoc]; rfl

private theorem gic_redist_loop1_timeout_aux {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (gicr : Slice) (frame : Word)
    (hb : gicr.inBoundsProp (frame + sWord 20) 4) (ha : gicr.isAligned (frame + sWord 20) 4)
    (hasleep : ∀ st, (((oracle st (.mmioLoad gicr.base 4 (frame + sWord 20))).1.wordVal &&& 0xffffffff#64) &&& sWord 4) ≠ 0#64) :
    ∀ k f (spins : Nat) (io : IoEnv σ),
      spins + k = 1000000 → k < f →
      ∃ (st' : σ) (polls : List IoEvent),
        polls.length = k ∧
        (∀ e ∈ polls, ∃ v, e = .mmioLoad gicr.base 4 (frame + sWord 20) v) ∧
        hal_a64_gic_redist_wake_loop_1 f oracle frame gicr 0#64 (BitVec.ofNat 64 spins) io =
          SRes.ok (Flow.next (0#64, BitVec.ofNat 64 1000000)) { state := st', events := io.events ++ polls }
  | 0, f, spins, io, hsum, hf => by
    cases f with
    | zero => omega
    | succ f' =>
      have hsp : spins = 1000000 := by omega
      subst hsp; unfold hal_a64_gic_redist_wake_loop_1
      exact .intro io.state (.intro [] (.intro rfl (.intro (fun _ h => by simp at h)
        (by simp [show BitVec.slt (BitVec.ofNat 64 1000000) (sWord 1000000) = false by decide]))))
  | k + 1, f, spins, io, hsum, hf => by
    cases f with
    | zero => omega
    | succ f' =>
      unfold hal_a64_gic_redist_wake_loop_1
      simp only [spins_lt spins (by omega), show (0#64 == sWord 0) = true from rfl, Bool.and_self, Bool.not_true,
        Bool.false_eq_true, ite_false]
      rw [mmioLoad4_aligned_step oracle gicr (frame + sWord 20) io hb ha]; dsimp only []
      rw [iteF (by exact beq_false_of_ne (hasleep io.state)), ofNat_add_one spins (by omega)]
      have .intro st' (.intro polls' (.intro hplen (.intro hpall hrec))) :=
        gic_redist_loop1_timeout_aux oracle gicr frame hb ha hasleep k f' (spins + 1)
          { state := (oracle io.state (.mmioLoad gicr.base 4 (frame + sWord 20))).2,
            events := io.events ++ [.mmioLoad gicr.base 4 (frame + sWord 20)
              ((oracle io.state (.mmioLoad gicr.base 4 (frame + sWord 20))).1.wordVal &&& 0xffffffff#64)] }
          (by omega) (by omega)
      refine .intro st' (.intro (.mmioLoad gicr.base 4 (frame + sWord 20)
        ((oracle io.state (.mmioLoad gicr.base 4 (frame + sWord 20))).1.wordVal &&& 0xffffffff#64) :: polls')
        (.intro (by simp [hplen]) (.intro ?_ ?_)))
      · intro e he
        cases he with
        | head => exact .intro _ rfl
        | tail _ hm => exact hpall e hm
      · rw [hrec]; simp [List.append_assoc]

theorem gic_redist_wake_asleep_timeout {σ : Type} (gicr : Slice) (aff32 : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 131072 ≤ gicr.len.toInt) (halign : gicr.base.toNat % 4 = 0)
    (hmatch : ((oracle (oracle io.state (.mmioLoad gicr.base 4 8#64)).2 (.mmioLoad gicr.base 4 12#64)).1.wordVal &&& 0xffffffff#64) =
      (aff32 &&& sWord 4294967295))
    (hasleep : ∀ st, (((oracle st (.mmioLoad gicr.base 4 20#64)).1.wordVal &&& 0xffffffff#64) &&& sWord 4) ≠ 0#64) :
    let (lo, st1) := stepLoad4 oracle gicr.base 8#64 io.state
    let (hi, st2) := stepLoad4 oracle gicr.base 12#64 st1
    let (waker, _) := stepLoad4 oracle gicr.base 20#64 st2
    ∃ (st' : σ) (polls : List IoEvent),
      polls.length = 1000000 ∧
      (∀ e ∈ polls, ∃ v, e = .mmioLoad gicr.base 4 20#64 v) ∧
      hal_a64_gic_redist_wake gicr aff32 oracle io =
        SRes.ok (sWord (-2)) {
          state := st',
          events := io.events ++ [
            .mmioLoad gicr.base 4 8#64 lo,
            .mmioLoad gicr.base 4 12#64 hi,
            .mmioLoad gicr.base 4 20#64 waker,
            .mmioStore gicr.base 4 20#64 (waker &&& sWord 4294967293),
            .fence .seq
          ] ++ polls
        } := by
  have hb20 : gicr.inBoundsProp 20#64 4 := inb4 20 (by decide) (by omega); unfold hal_a64_gic_redist_wake
  rw [iteF (sltF 131072 hlen), df1]; dsimp only [hal_a64_gic_redist_wake_loop_0]
  rw [iteF (by rw [show sWord 0 + sWord 131072 = sWord 131072 from rfl, sleT 131072 hlen]; rfl),
    show sWord 0 + sWord 8 = 8#64 from rfl, show sWord 0 + sWord 12 = 12#64 from rfl,
    show sWord 0 + sWord 20 = 20#64 from rfl]
  rw [mmioLoad4_aligned_step oracle gicr 8#64 io (inb4 8 (by decide) (by omega)) (.intro halign rfl)]; dsimp only []
  rw [mmioLoad4_aligned_step oracle gicr 12#64 _ (inb4 12 (by decide) (by omega)) (.intro halign rfl)]; dsimp only []
  rw [iteT (beq_iff_eq.mpr hmatch), mmioLoad4_aligned_step oracle gicr 20#64 _ hb20 (.intro halign rfl)]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicr 20#64 _ _ hb20 (.intro halign rfl) (and_lt_2pow32 _ _ (by decide))]
  dsimp only []; let st2 := (oracle (oracle io.state (.mmioLoad gicr.base 4 8#64)).2 (.mmioLoad gicr.base 4 12#64)).2
  let waker := (oracle st2 (.mmioLoad gicr.base 4 20#64)).1.wordVal &&& 0xffffffff#64
  have .intro st' (.intro polls (.intro hplen (.intro hpall hloop))) := gic_redist_loop1_timeout_aux oracle gicr
    (sWord 0) hb20 (.intro halign rfl) hasleep 1000000 defaultFuel 0
    { state := (oracle (oracle (oracle st2 (.mmioLoad gicr.base 4 20#64)).2
        (.mmioStore gicr.base 4 20#64 (waker &&& sWord 4294967293))).2 (.fence .seq)).2,
      events := io.events ++ [.mmioLoad gicr.base 4 8#64 ((oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal
        &&& 0xffffffff#64)] ++ [.mmioLoad gicr.base 4 12#64 ((oracle (oracle io.state (.mmioLoad gicr.base 4 8#64)).2
        (.mmioLoad gicr.base 4 12#64)).1.wordVal &&& 0xffffffff#64)] ++ [.mmioLoad gicr.base 4 20#64 waker] ++
        [.mmioStore gicr.base 4 20#64 (waker &&& sWord 4294967293)] ++ [.fence .seq] }
    rfl (by have := defaultFuel_ge_2m; omega)
  rw [show (BitVec.ofNat 64 0) = sWord 0 from rfl] at hloop; rw [sFence_eq]; erw [hloop]
  refine .intro st' (.intro polls (.intro hplen (.intro hpall ?_)))
  simp only [List.append_assoc, List.singleton_append]; rfl

-- Simple conforming GICR frame-0 wake oracle
private def gicrReadyOracle (want_aff : Word) (_st : Unit) (op : IoOp) : IoReply × Unit :=
  match op with
  | .mmioLoad _ 4 off =>
    if off == 8#64 then (.word 0#64, ())
    else if off == 12#64 then (.word (want_aff &&& 0xffffffff#64), ())
    else if off == 20#64 then (.word 0#64, ())
    else if off == 65664#64 then (.word 1#64, ())
    else if off == 68864#64 then (.word 0#64, ())
    else if off == 66560#64 then (.word 128#64, ())
    else if off == 65792#64 then (.word 1#64, ())
    else if off == 0#64 then (.word 0#64, ())
    else (.word 0#64, ())
  | _ => (.unit, ())

private theorem gic_redist_loop1_ready_immediate (gicr : Slice) (aff32 : Word) (events : List IoEvent)
    (hlen : 131072 ≤ gicr.len.toInt) (halign : gicr.base.toNat % 4 = 0) :
    hal_a64_gic_redist_wake_loop_1 defaultFuel (gicrReadyOracle aff32) (sWord 0) gicr (sWord 0) (sWord 0)
      { state := (), events := events } =
      SRes.ok (Flow.next (sWord 1, sWord 0))
        { state := (), events := events ++ [.mmioLoad gicr.base 4 (sWord 20) 0#64] } := by
  rw [df2]; unfold hal_a64_gic_redist_wake_loop_1
  simp only [show BitVec.slt (sWord 0) (sWord 1000000) = true by decide, beq_self_eq_true,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, show sWord 0 + sWord 20 = sWord 20 from rfl]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 20) _ (inb4 20 (by decide) (by omega))
    (.intro halign rfl)]
  dsimp only [gicrReadyOracle, IoReply.wordVal]
  rw [ite_pos (show ((0#64 &&& 0xffffffff#64) &&& sWord 4 == sWord 0) = true from rfl)]
  unfold hal_a64_gic_redist_wake_loop_1
  simp only [show (sWord 1 == sWord 0) = false from rfl, Bool.and_false, Bool.not_false, ite_true]; rfl

private theorem gic_redist_loop2_ready_immediate (gicr : Slice) (aff32 : Word) (events : List IoEvent)
    (hlen : 131072 ≤ gicr.len.toInt) (halign : gicr.base.toNat % 4 = 0) :
    hal_a64_gic_redist_wake_loop_2 defaultFuel (gicrReadyOracle aff32) (sWord 0) gicr (sWord 0) (sWord 0)
      { state := (), events := events } =
      SRes.ok (Flow.next (sWord 1, sWord 0))
        { state := (), events := events ++ [.mmioLoad gicr.base 4 (sWord 0) 0#64] } := by
  rw [df2]; unfold hal_a64_gic_redist_wake_loop_2
  simp only [show BitVec.slt (sWord 0) (sWord 1000000) = true by decide, beq_self_eq_true,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 0) _ (inb4 0 (by decide) (by omega))
    (.intro halign rfl)]
  dsimp only [gicrReadyOracle, IoReply.wordVal]
  rw [ite_pos (show ((0#64 &&& 0xffffffff#64) &&& sWord 8 == sWord 0) = true from rfl)]
  unfold hal_a64_gic_redist_wake_loop_2
  simp only [show (sWord 1 == sWord 0) = false from rfl, Bool.and_false, Bool.not_false, ite_true]; rfl

theorem gic_redist_wake_matching_frame_succeeds (gicr : Slice) (aff32 : Word) (events : List IoEvent)
    (hlen : 131072 ≤ gicr.len.toInt) (halign : gicr.base.toNat % 4 = 0) :
    ∃ io', hal_a64_gic_redist_wake gicr aff32 (gicrReadyOracle aff32) { state := (), events := events } =
      SRes.ok 0#64 io' ∧ io'.events.length = events.length + 19 := by
  have hb : forall off : Word, off.toNat <= 68864 -> gicr.inBoundsProp off 4 := fun off ho => inb4 68864 ho (by omega)
  have ha : forall off : Word, off.toNat % 4 = 0 -> gicr.isAligned off 4 := fun _ ho => .intro halign ho
  have hadd0 : ∀ k : Int, sWord 0 + sWord k = sWord k := fun k => by
    rw [show sWord 0 = 0#64 from rfl, BitVec.zero_add]
  have hf : forall evs, sFence (gicrReadyOracle aff32) FenceKind.seq { state := (), events := evs } =
      { state := (), events := evs ++ [.fence .seq] } := fun _ => rfl
  unfold hal_a64_gic_redist_wake; rw [iteF (sltF 131072 hlen), df1]; dsimp only [hal_a64_gic_redist_wake_loop_0]
  rw [iteF (by rw [show sWord 0 + sWord 131072 = sWord 131072 from rfl, sleT 131072 hlen]; rfl)]; simp only [hadd0]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 8) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 12) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]
  rw [iteT (by
    change ((aff32 &&& 0xffffffff#64) &&& 0xffffffff#64 == aff32 &&& sWord 4294967295) = true
    rw [BitVec.and_assoc]; exact beq_self_eq_true _)]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 20) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]
  rw [mmioStore4_aligned_step (gicrReadyOracle aff32) gicr (sWord 20) _ _ (hb _ (by decide)) (ha _ (by decide))
    (by decide)]
  dsimp only []; rw [hf, gic_redist_loop1_ready_immediate gicr aff32 _ hlen halign]; dsimp only []
  rw [ite_neg (by decide)]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 65664) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]
  rw [mmioStore4_aligned_step (gicrReadyOracle aff32) gicr (sWord 65664) _ _ (hb _ (by decide)) (ha _ (by decide))
    (by decide)]
  dsimp only []
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 68864) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]
  rw [mmioStore4_aligned_step (gicrReadyOracle aff32) gicr (sWord 68864) _ _ (hb _ (by decide)) (ha _ (by decide))
    (by decide)]
  dsimp only []
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 66560) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]
  rw [mmioStore4_aligned_step (gicrReadyOracle aff32) gicr (sWord 66560) _ _ (hb _ (by decide)) (ha _ (by decide))
    (by decide)]
  dsimp only []
  rw [mmioStore4_aligned_step (gicrReadyOracle aff32) gicr (sWord 65792) _ _ (hb _ (by decide)) (ha _ (by decide))
    (by decide)]
  dsimp only []; rw [hf, gic_redist_loop2_ready_immediate gicr aff32 _ hlen halign]; dsimp only []
  rw [ite_neg (by decide)]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 65664) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]; rw [ite_neg (by decide)]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 68864) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]; rw [ite_neg (by decide)]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 66560) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]; rw [ite_neg (by decide)]
  rw [mmioLoad4_aligned_step (gicrReadyOracle aff32) gicr (sWord 65792) _ (hb _ (by decide)) (ha _ (by decide))]
  dsimp only [gicrReadyOracle, IoReply.wordVal]; rw [ite_neg (by decide)]; refine .intro _ (.intro rfl ?_)
  simp only [List.length_append, List.length_singleton]

private theorem gic_redist_loop1_any_clear {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (gicr : Slice) (io : IoEnv σ)
    (hlen : 131072 ≤ gicr.len.toInt) (halign : gicr.base.toNat % 4 = 0)
    (hclr : ((stepLoad4 oracle gicr.base (sWord 20) io.state).1 &&& sWord 4) = 0#64) :
    let (v, st') := stepLoad4 oracle gicr.base (sWord 20) io.state
    hal_a64_gic_redist_wake_loop_1 defaultFuel oracle (sWord 0) gicr (sWord 0) (sWord 0) io =
      SRes.ok (Flow.next (sWord 1, sWord 0))
        { state := st', events := io.events ++ [.mmioLoad gicr.base 4 (sWord 20) v] } := by
  rw [df2]; unfold hal_a64_gic_redist_wake_loop_1
  simp only [show BitVec.slt (sWord 0) (sWord 1000000) = true by decide, beq_self_eq_true,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, show sWord 0 + sWord 20 = sWord 20 from rfl]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 20) io (inb4 20 (by decide) (by omega)) (.intro halign rfl)]
  dsimp only []
  rw [iteT (by change ((stepLoad4 oracle gicr.base
      (sWord 20) io.state).1 &&& sWord 4 == sWord 0) = true; rw [hclr]; rfl)]
  unfold hal_a64_gic_redist_wake_loop_1
  simp only [show (sWord 1 == sWord 0) = false from rfl, Bool.and_false, Bool.not_false, ite_true]

private theorem gic_redist_loop2_any_clear {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (gicr : Slice) (io : IoEnv σ)
    (hlen : 131072 ≤ gicr.len.toInt) (halign : gicr.base.toNat % 4 = 0)
    (hclr : ((stepLoad4 oracle gicr.base (sWord 0) io.state).1 &&& sWord 8) = 0#64) :
    let (v, st') := stepLoad4 oracle gicr.base (sWord 0) io.state
    hal_a64_gic_redist_wake_loop_2 defaultFuel oracle (sWord 0) gicr (sWord 0) (sWord 0) io =
      SRes.ok (Flow.next (sWord 1, sWord 0))
        { state := st', events := io.events ++ [.mmioLoad gicr.base 4 (sWord 0) v] } := by
  rw [df2]; unfold hal_a64_gic_redist_wake_loop_2
  simp only [show BitVec.slt (sWord 0) (sWord 1000000) = true by decide, beq_self_eq_true,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 0) io (inb4 0 (by decide) (by omega)) (.intro halign rfl)]
  dsimp only []
  rw [iteT (by change ((stepLoad4 oracle gicr.base
      (sWord 0) io.state).1 &&& sWord 8 == sWord 0) = true; rw [hclr]; rfl)]
  unfold hal_a64_gic_redist_wake_loop_2
  simp only [show (sWord 1 == sWord 0) = false from rfl, Bool.and_false, Bool.not_false, ite_true]

-- Compact sequential oracle-trace record for GICR frame-0 wake + SGI0 enable (19 events).
structure GicrWakeTrace (σ : Type) where
  lo : Word
  st1 : σ
  hi : Word
  st2 : σ
  waker : Word
  st3 : σ
  st4 : σ
  st5 : σ
  wp : Word
  st6 : σ
  ig : Word
  st7 : σ
  st8 : σ
  im : Word
  st9 : σ
  st10 : σ
  ip : Word
  st11 : σ
  st12 : σ
  st13 : σ
  st14 : σ
  rp : Word
  st15 : σ
  rb1 : Word
  st16 : σ
  rb2 : Word
  st17 : σ
  rb3 : Word
  st18 : σ
  rb4 : Word
  st19 : σ

def mkGicrWakeTrace {σ : Type} (oracle : σ → IoOp → IoReply × σ) (base : Word) (st0 : σ) : GicrWakeTrace σ :=
  let lo := (oracle st0 (.mmioLoad base 4 8#64)).1.wordVal &&& 0xffffffff#64
  let st1 := (oracle st0 (.mmioLoad base 4 8#64)).2
  let hi := (oracle st1 (.mmioLoad base 4 12#64)).1.wordVal &&& 0xffffffff#64
  let st2 := (oracle st1 (.mmioLoad base 4 12#64)).2
  let waker := (oracle st2 (.mmioLoad base 4 20#64)).1.wordVal &&& 0xffffffff#64
  let st3 := (oracle st2 (.mmioLoad base 4 20#64)).2
  let st4 := (oracle st3 (.mmioStore base 4 20#64 (waker &&& sWord 4294967293))).2
  let st5 := (oracle st4 (.fence .seq)).2
  let wp := (oracle st5 (.mmioLoad base 4 20#64)).1.wordVal &&& 0xffffffff#64
  let st6 := (oracle st5 (.mmioLoad base 4 20#64)).2
  let ig := (oracle st6 (.mmioLoad base 4 65664#64)).1.wordVal &&& 0xffffffff#64
  let st7 := (oracle st6 (.mmioLoad base 4 65664#64)).2
  let st8 := (oracle st7 (.mmioStore base 4 65664#64 (ig ||| sWord 1))).2
  let im := (oracle st8 (.mmioLoad base 4 68864#64)).1.wordVal &&& 0xffffffff#64
  let st9 := (oracle st8 (.mmioLoad base 4 68864#64)).2
  let st10 := (oracle st9 (.mmioStore base 4 68864#64 (im &&& sWord 4294967294))).2
  let ip := (oracle st10 (.mmioLoad base 4 66560#64)).1.wordVal &&& 0xffffffff#64
  let st11 := (oracle st10 (.mmioLoad base 4 66560#64)).2
  let st12 := (oracle st11 (.mmioStore base 4 66560#64 ((ip &&& sWord 4294967040) ||| sWord 128))).2
  let st13 := (oracle st12 (.mmioStore base 4 65792#64 (sWord 1))).2
  let st14 := (oracle st13 (.fence .seq)).2
  let rp := (oracle st14 (.mmioLoad base 4 0#64)).1.wordVal &&& 0xffffffff#64
  let st15 := (oracle st14 (.mmioLoad base 4 0#64)).2
  let rb1 := (oracle st15 (.mmioLoad base 4 65664#64)).1.wordVal &&& 0xffffffff#64
  let st16 := (oracle st15 (.mmioLoad base 4 65664#64)).2
  let rb2 := (oracle st16 (.mmioLoad base 4 68864#64)).1.wordVal &&& 0xffffffff#64
  let st17 := (oracle st16 (.mmioLoad base 4 68864#64)).2
  let rb3 := (oracle st17 (.mmioLoad base 4 66560#64)).1.wordVal &&& 0xffffffff#64
  let st18 := (oracle st17 (.mmioLoad base 4 66560#64)).2
  let rb4 := (oracle st18 (.mmioLoad base 4 65792#64)).1.wordVal &&& 0xffffffff#64
  let st19 := (oracle st18 (.mmioLoad base 4 65792#64)).2
  { lo, st1, hi, st2, waker, st3, st4, st5, wp, st6, ig, st7, st8, im, st9, st10,
    ip, st11, st12, st13, st14, rp, st15, rb1, st16, rb2, st17, rb3, st18, rb4, st19 }

-- Exact 19-event chronological trace proof for hal_a64_gic_redist_wake over ANY conforming oracle
-- (pinning GICR_TYPER, GICR_WAKER, fence, IGROUPR0, IGRPMODR0, IPRIORITYR0, ISENABLER0, RWP, and 4 readbacks).
theorem gic_redist_wake_matching_frame_exact_trace {σ : Type} (gicr : Slice) (aff32 : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 131072 ≤ gicr.len.toInt) (halign : gicr.base.toNat % 4 = 0)
    (hmatch : (mkGicrWakeTrace oracle gicr.base io.state).hi = (aff32 &&& sWord 4294967295))
    (hawake : ((mkGicrWakeTrace oracle gicr.base io.state).wp &&& sWord 4) = 0#64)
    (hrwp : ((mkGicrWakeTrace oracle gicr.base io.state).rp &&& sWord 8) = 0#64)
    (hrb : ((mkGicrWakeTrace oracle gicr.base io.state).rb1 &&& sWord 1) ≠ 0#64 ∧
           ((mkGicrWakeTrace oracle gicr.base io.state).rb2 &&& sWord 1) = 0#64 ∧
           ((mkGicrWakeTrace oracle gicr.base io.state).rb3 &&& sWord 255) = sWord 128 ∧
           ((mkGicrWakeTrace oracle gicr.base io.state).rb4 &&& sWord 1) ≠ 0#64) :
    let tr := mkGicrWakeTrace oracle gicr.base io.state
    hal_a64_gic_redist_wake gicr aff32 oracle io =
      SRes.ok 0#64 {
        state := tr.st19,
        events := io.events ++ [
          .mmioLoad gicr.base 4 8#64 tr.lo,
          .mmioLoad gicr.base 4 12#64 tr.hi,
          .mmioLoad gicr.base 4 20#64 tr.waker,
          .mmioStore gicr.base 4 20#64 (tr.waker &&& sWord 4294967293),
          .fence .seq,
          .mmioLoad gicr.base 4 20#64 tr.wp,
          .mmioLoad gicr.base 4 65664#64 tr.ig,
          .mmioStore gicr.base 4 65664#64 (tr.ig ||| sWord 1),
          .mmioLoad gicr.base 4 68864#64 tr.im,
          .mmioStore gicr.base 4 68864#64 (tr.im &&& sWord 4294967294),
          .mmioLoad gicr.base 4 66560#64 tr.ip,
          .mmioStore gicr.base 4 66560#64 ((tr.ip &&& sWord 4294967040) ||| sWord 128),
          .mmioStore gicr.base 4 65792#64 (sWord 1),
          .fence .seq,
          .mmioLoad gicr.base 4 0#64 tr.rp,
          .mmioLoad gicr.base 4 65664#64 tr.rb1,
          .mmioLoad gicr.base 4 68864#64 tr.rb2,
          .mmioLoad gicr.base 4 66560#64 tr.rb3,
          .mmioLoad gicr.base 4 65792#64 tr.rb4
        ]
      } := by
  have hb : forall off : Word, off.toNat <= 68864 -> gicr.inBoundsProp off 4 := fun off ho => inb4 68864 ho (by omega)
  have ha : forall off : Word, off.toNat % 4 = 0 -> gicr.isAligned off 4 := fun _ ho => .intro halign ho
  have hadd0 : ∀ k : Int, sWord 0 + sWord k = sWord k := fun k => by
    rw [show sWord 0 = 0#64 from rfl, BitVec.zero_add]
  unfold hal_a64_gic_redist_wake; rw [iteF (sltF 131072 hlen), df1]; dsimp only [hal_a64_gic_redist_wake_loop_0]
  rw [iteF (by rw [show sWord 0 + sWord 131072 = sWord 131072 from rfl, sleT 131072 hlen]; rfl)]; simp only [hadd0]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 8) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [mmioLoad4_aligned_step oracle gicr (sWord 12) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [iteT (by exact beq_iff_eq.mpr hmatch)]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 20) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicr (sWord 20) _ _ (hb _ (by decide)) (ha _ (by decide))
    (and_lt_2pow32 _ _ (by decide))]; dsimp only []
  rw [sFence_eq, gic_redist_loop1_any_clear oracle gicr _ hlen halign (by exact hawake)]; dsimp only []
  rw [ite_neg (by decide)]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 65664) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicr (sWord 65664) _ _ (hb _ (by decide)) (ha _ (by decide))
    (or_lt_2pow32 _ _ (and_mask32_lt _) (by decide))]; dsimp only []
  rw [mmioLoad4_aligned_step oracle gicr (sWord 68864) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicr (sWord 68864) _ _ (hb _ (by decide)) (ha _ (by decide))
    (and_lt_2pow32 _ _ (by decide))]; dsimp only []
  rw [mmioLoad4_aligned_step oracle gicr (sWord 66560) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicr (sWord 66560) _ _ (hb _ (by decide)) (ha _ (by decide))
    (or_lt_2pow32 _ _ (and_lt_2pow32 _ _ (by decide)) (by decide))]; dsimp only []
  rw [mmioStore4_aligned_step oracle gicr (sWord 65792) _ _ (hb _ (by decide)) (ha _ (by decide)) (by decide)]
  dsimp only []; rw [sFence_eq, gic_redist_loop2_any_clear oracle gicr _ hlen halign (by exact hrwp)]; dsimp only []
  rw [ite_neg (by decide)]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 65664) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [iteF (by exact beq_false_of_ne hrb.1)]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 68864) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [iteF (by
    change ((mkGicrWakeTrace oracle gicr.base io.state).rb2 &&& sWord 1 != sWord 0) = false; rw [hrb.2.1]; rfl)]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 66560) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [iteF (by
    change ((mkGicrWakeTrace oracle gicr.base io.state).rb3 &&& sWord 255 != sWord 128) = false; rw [hrb.2.2.1]; rfl)]
  rw [mmioLoad4_aligned_step oracle gicr (sWord 65792) _ (hb _ (by decide)) (ha _ (by decide))]; dsimp only []
  rw [iteF (by exact beq_false_of_ne hrb.2.2.2)]; simp only [List.append_assoc]; exact rfl

-- Helpers: final-frame step at concrete 128 KiB and 256 KiB strides (keeps kernel recursion shallow).
private theorem gic_redist_loop0_last_128k {σ : Type} (fuel : Nat) (gicr : Slice) (want_aff lo hi : Word)
    (oracle : σ → IoOp → IoReply × σ) (io io1 io2 : IoEnv σ)
    (hle : BitVec.sle (sWord 131072 + sWord 131072) gicr.len = true)
    (h8 : Slice.mmioLoad 4 oracle gicr (sWord 131072 + sWord 8) io = some (lo, io1))
    (h12 : Slice.mmioLoad 4 oracle gicr (sWord 131072 + sWord 12) io1 = some (hi, io2))
    (hne : (hi == want_aff) = false)
    (hlast : ((lo &&& sWord 16) != sWord 0) = true) :
    hal_a64_gic_redist_wake_loop_0 (fuel + 1) oracle want_aff gicr (sWord 131072) io =
      SRes.ok (Flow.ret (sWord (-4))) io2 := by
  dsimp only [hal_a64_gic_redist_wake_loop_0]; rw [ite_neg (by rw [hle]; decide)]; rw [h8]; dsimp only []
  rw [h12]; dsimp only []; rw [ite_neg (by rw [hne]; decide)]; rw [ite_pos hlast]

private theorem gic_redist_loop0_last_256k {σ : Type} (fuel : Nat) (gicr : Slice) (want_aff lo hi : Word)
    (oracle : σ → IoOp → IoReply × σ) (io io1 io2 : IoEnv σ)
    (hle : BitVec.sle (sWord 262144 + sWord 131072) gicr.len = true)
    (h8 : Slice.mmioLoad 4 oracle gicr (sWord 262144 + sWord 8) io = some (lo, io1))
    (h12 : Slice.mmioLoad 4 oracle gicr (sWord 262144 + sWord 12) io1 = some (hi, io2))
    (hne : (hi == want_aff) = false)
    (hlast : ((lo &&& sWord 16) != sWord 0) = true) :
    hal_a64_gic_redist_wake_loop_0 (fuel + 1) oracle want_aff gicr (sWord 262144) io =
      SRes.ok (Flow.ret (sWord (-4))) io2 := by
  dsimp only [hal_a64_gic_redist_wake_loop_0]; rw [ite_neg (by rw [hle]; decide)]; rw [h8]; dsimp only []
  rw [h12]; dsimp only []; rw [ite_neg (by rw [hne]; decide)]; rw [ite_pos hlast]

private theorem gic_redist_loop0_advance_0 {s : Type} (fuel : Nat) (gicr : Slice) (want_aff lo hi t : Word)
    (oracle : s -> IoOp -> Prod IoReply s) (io io1 io2 : IoEnv s)
    (hle : BitVec.sle (sWord 0 + sWord 131072) gicr.len = true)
    (h8 : Slice.mmioLoad 4 oracle gicr (sWord 0 + sWord 8) io = some (lo, io1))
    (h12 : Slice.mmioLoad 4 oracle gicr (sWord 0 + sWord 12) io1 = some (hi, io2))
    (hne : (hi == want_aff) = false) (hnotlast : ((lo &&& sWord 16) != sWord 0) = false)
    (ht : (if ((lo &&& sWord 2) != sWord 0) then sWord 262144 else sWord 131072) = t)
    (hstride_ok : BitVec.slt gicr.len (sWord 0 + t) = false) :
    hal_a64_gic_redist_wake_loop_0 (fuel + 1) oracle want_aff gicr (sWord 0) io =
      hal_a64_gic_redist_wake_loop_0 fuel oracle want_aff gicr (sWord 0 + t) io2 := by
  dsimp only [hal_a64_gic_redist_wake_loop_0]; rw [iteF (by rw [hle]; rfl), h8]; dsimp only []; rw [h12]; dsimp only []
  rw [iteF hne, iteF hnotlast, ht, iteF hstride_ok]

-- Projection-form 4-byte MMIO load step (all results are explicit terms, so they unify directly).
private theorem ld4 {s : Type} (oracle : s -> IoOp -> Prod IoReply s) (g : Slice) (off : Word) (io : IoEnv s)
    (hb : g.inBoundsProp off 4) (ha : g.isAligned off 4) :
    Slice.mmioLoad 4 oracle g off io = some ((oracle io.state (.mmioLoad g.base 4 off)).1.wordVal &&& 0xffffffff#64,
      { state := (oracle io.state (.mmioLoad g.base 4 off)).2, events := io.events ++ [.mmioLoad g.base 4 off
        ((oracle io.state (.mmioLoad g.base 4 off)).1.wordVal &&& 0xffffffff#64)] }) :=
  mmioLoad4_aligned_step oracle g off io hb ha

-- Frame-walk stride proof for hal_a64_gic_redist_wake: covers both 128 KiB (VLPIS=0) and 256 KiB (VLPIS=1) strides.
theorem gic_redist_wake_stride_walk_not_found {σ : Type} (gicr : Slice) (aff32 : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (halign : gicr.base.toNat % 4 = 0)
    (hmiss0 : ((oracle (oracle io.state (.mmioLoad gicr.base 4 8#64)).2 (.mmioLoad gicr.base 4 12#64)).1.wordVal &&& 0xffffffff#64) ≠
      (aff32 &&& sWord 4294967295))
    (hnotlast0 : (((oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64) &&& sWord 16) = 0#64)
    (hlen :
      let lo0 := (oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64
      let stride : Int := if (lo0 &&& sWord 2) ≠ 0#64 then 262144 else 131072
      stride + 131072 ≤ gicr.len.toInt)
    (hmiss1 :
      let lo0 := (oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64
      let st2 := (oracle (oracle io.state (.mmioLoad gicr.base 4 8#64)).2 (.mmioLoad gicr.base 4 12#64)).2
      let stride : Word := if (lo0 &&& sWord 2) != sWord 0 then sWord 262144 else sWord 131072
      let st3 := (oracle st2 (.mmioLoad gicr.base 4 (stride + sWord 8))).2
      ((oracle st3 (.mmioLoad gicr.base 4 (stride + sWord 12))).1.wordVal &&& 0xffffffff#64) ≠ (aff32 &&& sWord 4294967295))
    (hlast1 :
      let lo0 := (oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64
      let st2 := (oracle (oracle io.state (.mmioLoad gicr.base 4 8#64)).2 (.mmioLoad gicr.base 4 12#64)).2
      let stride : Word := if (lo0 &&& sWord 2) != sWord 0 then sWord 262144 else sWord 131072
      (((oracle st2 (.mmioLoad gicr.base 4 (stride + sWord 8))).1.wordVal &&& 0xffffffff#64) &&& sWord 16) ≠ 0#64) :
    let lo0 := (oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64
    let st1 := (oracle io.state (.mmioLoad gicr.base 4 8#64)).2
    let hi0 := (oracle st1 (.mmioLoad gicr.base 4 12#64)).1.wordVal &&& 0xffffffff#64
    let st2 := (oracle st1 (.mmioLoad gicr.base 4 12#64)).2
    let stride : Word := if (lo0 &&& sWord 2) != sWord 0 then sWord 262144 else sWord 131072
    let lo1 := (oracle st2 (.mmioLoad gicr.base 4 (stride + sWord 8))).1.wordVal &&& 0xffffffff#64
    let st3 := (oracle st2 (.mmioLoad gicr.base 4 (stride + sWord 8))).2
    let hi1 := (oracle st3 (.mmioLoad gicr.base 4 (stride + sWord 12))).1.wordVal &&& 0xffffffff#64
    let st4 := (oracle st3 (.mmioLoad gicr.base 4 (stride + sWord 12))).2
    hal_a64_gic_redist_wake gicr aff32 oracle io =
      SRes.ok (sWord (-4)) {
        state := st4,
        events := io.events ++ [
          .mmioLoad gicr.base 4 8#64 lo0,
          .mmioLoad gicr.base 4 12#64 hi0,
          .mmioLoad gicr.base 4 (stride + sWord 8) lo1,
          .mmioLoad gicr.base 4 (stride + sWord 12) hi1
        ]
      } := by
  dsimp only at hlen hmiss1 hlast1; have hlen128 : 131072 <= gicr.len.toInt := by split at hlen <;> omega
  have hSlen0 : (if ((oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64 &&& sWord 2
      != sWord 0) = true then sWord 262144 else sWord 131072).toInt + 131072 <= gicr.len.toInt := by
    by_cases hv : (oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64 &&& sWord 2 = 0#64
    . rw [iteF (by rw [hv]; rfl), show (sWord 131072).toInt = 131072 from rfl]
      rw [ite_neg (by simp [hv])] at hlen; omega
    . rw [iteT (by exact bne_iff_ne.mpr hv), show (sWord 262144).toInt = 262144 from rfl]
      rw [ite_pos hv] at hlen; omega
  have hSc : forall c : Bool, (if c = true then sWord 262144 else sWord 131072) = sWord 262144 \/
      (if c = true then sWord 262144 else sWord 131072) = sWord 131072 := fun c => by cases c <;> simp
  have hSc := hSc ((oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64 &&& sWord 2 != sWord 0)
  unfold hal_a64_gic_redist_wake; dsimp only []
  generalize hSd : (if ((oracle io.state (.mmioLoad gicr.base 4 8#64)).1.wordVal &&& 0xffffffff#64 &&& sWord 2
      != sWord 0) = true then sWord 262144 else sWord 131072) = S at hSlen0 hSc hmiss1 hlast1 |-
  have hS0 : 0 <= S.toInt /\ S.toInt <= 262144 := by rcases hSc with h | h <;> rw [h] <;> decide
  have h8i : (S + sWord 8).toInt = S.toInt + 8 := by rcases hSc with h | h <;> rw [h] <;> rfl
  have h12i : (S + sWord 12).toInt = S.toInt + 12 := by rcases hSc with h | h <;> rw [h] <;> rfl
  have hsum : (S + sWord 131072).toInt = S.toInt + 131072 := by rcases hSc with h | h <;> rw [h] <;> rfl
  have ha8 : (S + sWord 8).toNat % 4 = 0 := by rcases hSc with h | h <;> rw [h] <;> rfl
  have ha12 : (S + sWord 12).toNat % 4 = 0 := by rcases hSc with h | h <;> rw [h] <;> rfl
  have hadd0 : sWord 0 + S = S := by rw [show sWord 0 = 0#64 from rfl, BitVec.zero_add]
  rw [iteF (sltF 131072 hlen128), df2]; generalize defaultFuel - 2 = f2
  rw [gic_redist_loop0_advance_0 (f2 + 1) gicr (aff32 &&& sWord 4294967295) _ _ S oracle io _ _
    (by rw [show sWord 0 + sWord 131072 = sWord 131072 from rfl, sleT 131072 hlen128])
    (ld4 oracle gicr 8#64 io (inb4 8 (by decide) (by omega)) (.intro halign rfl))
    (ld4 oracle gicr 12#64 _ (inb4 12 (by decide) (by omega)) (.intro halign rfl))
    (beq_false_of_ne hmiss0) (by rw [hnotlast0]; rfl) hSd ((slt_false_iff _ _).mpr (by rw [hadd0]; omega)), hadd0]
  have hb8 : gicr.inBoundsProp (S + sWord 8) 4 := by unfold Slice.inBoundsProp; omega
  have hb12 : gicr.inBoundsProp (S + sWord 12) 4 := by unfold Slice.inBoundsProp; omega
  have hle : BitVec.sle (S + sWord 131072) gicr.len = true := (sle_iff_toInt_le _ _).mpr (by omega)
  rcases hSc with h | h <;> subst h
  . rw [gic_redist_loop0_last_256k f2 gicr _ _ _ oracle _ _ _ hle (ld4 oracle gicr _ _ hb8 (.intro halign ha8))
      (ld4 oracle gicr _ _ hb12 (.intro halign ha12)) (beq_false_of_ne hmiss1) (by exact bne_iff_ne.mpr hlast1)]
    simp only [List.append_assoc]; exact rfl
  . rw [gic_redist_loop0_last_128k f2 gicr _ _ _ oracle _ _ _ hle (ld4 oracle gicr _ _ hb8 (.intro halign ha8))
      (ld4 oracle gicr _ _ hb12 (.intro halign ha12)) (beq_false_of_ne hmiss1) (by exact bne_iff_ne.mpr hlast1)]
    simp only [List.append_assoc]; exact rfl

-- =============================================================================
-- Section 3: Unprivileged VirtIO-MMIO Leaves
-- =============================================================================

theorem virtio_io_admit_exact_spec (caller_slot op mmio_base owner_slot dma_quarantined : Word) :
    let opValid := (1 ≤ op.toInt ∧ op.toInt ≤ 5) ∨ op = 7#64 ∨ op = 8#64
    (¬opValid → hal_a64_virtio_io_admit caller_slot op mmio_base owner_slot dma_quarantined = SRes.ok (sWord (-22)) ()) ∧
    (opValid → mmio_base = 0#64 → hal_a64_virtio_io_admit caller_slot op mmio_base owner_slot dma_quarantined = SRes.ok (sWord (-116)) ()) ∧
    (opValid → mmio_base ≠ 0#64 → (owner_slot.toInt < 0 ∨ owner_slot ≠ caller_slot) →
      hal_a64_virtio_io_admit caller_slot op mmio_base owner_slot dma_quarantined = SRes.ok (sWord (-1)) ()) ∧
    (opValid → mmio_base ≠ 0#64 → 0 ≤ owner_slot.toInt → owner_slot = caller_slot → dma_quarantined ≠ 0#64 →
      hal_a64_virtio_io_admit caller_slot op mmio_base owner_slot dma_quarantined = SRes.ok (sWord (-116)) ()) ∧
    (hal_a64_virtio_io_admit caller_slot op mmio_base owner_slot dma_quarantined = SRes.ok 0#64 () ↔
      opValid ∧ mmio_base ≠ 0#64 ∧ 0 ≤ owner_slot.toInt ∧ owner_slot = caller_slot ∧ dma_quarantined = 0#64) := by
  have hop_iff : (((BitVec.sle (sWord 1) op && BitVec.sle op (sWord 5)) || (op == sWord 7) || (op == sWord 8)) = true)
      <-> ((1 <= op.toInt /\ op.toInt <= 5) \/ op = 7#64 \/ op = 8#64) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, sle_iff_toInt_le, beq_iff_eq, or_assoc,
      show (sWord 1).toInt = 1 from rfl, show (sWord 5).toInt = 5 from rfl]; rfl
  have hown_t : owner_slot.toInt < 0 \/ Not (owner_slot = caller_slot) ->
      (BitVec.slt owner_slot (sWord 0) || (owner_slot != caller_slot)) = true := fun h => by
    rcases h with h | h
    . simp [sltT 0 h]
    . simp [bne_iff_ne.mpr h]
  have hown_f : 0 <= owner_slot.toInt -> owner_slot = caller_slot ->
      (BitVec.slt owner_slot (sWord 0) || (owner_slot != caller_slot)) = false := fun h1 h2 => by
    rw [sltF 0 h1, h2]; simp
  refine .intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_))) <;> unfold hal_a64_virtio_io_admit
  . intro hno; rw [iteT (by rw [Bool.eq_false_iff.mpr (mt hop_iff.mp hno)]; rfl)]
  . intro hop hm0; rw [iteF (by rw [hop_iff.mpr hop]; rfl), iteT (by rw [hm0]; rfl)]
  . intro hop hmn hbad
    rw [iteF (by rw [hop_iff.mpr hop]; rfl), iteF (by exact beq_false_of_ne hmn), iteT (hown_t hbad)]
  . intro hop hmn hown0 heq hq
    rw [iteF (by rw [hop_iff.mpr hop]; rfl), iteF (by exact beq_false_of_ne hmn), iteF (hown_f hown0 heq),
      iteT (by exact bne_iff_ne.mpr hq)]
  . by_cases hop : (1 <= op.toInt /\ op.toInt <= 5) \/ op = 7#64 \/ op = 8#64
    . rw [iteF (by rw [hop_iff.mpr hop]; rfl)]
      by_cases hm0 : mmio_base = 0#64
      . rw [iteT (by rw [hm0]; rfl)]; exact .intro (fun h => by cases h) (fun h => absurd hm0 h.2.1)
      . rw [iteF (by exact beq_false_of_ne hm0)]
        by_cases hown : owner_slot.toInt < 0 \/ Not (owner_slot = caller_slot)
        . rw [iteT (hown_t hown)]
          exact .intro (fun h => by cases h) (fun h => hown.elim (fun h' => by omega) (fun h' => (h' h.2.2.2.1).elim))
        . have heq : owner_slot = caller_slot := Classical.byContradiction (fun h => hown (Or.inr h))
          rw [iteF (hown_f (by omega) heq)]; by_cases hq : dma_quarantined = 0#64
          . rw [iteF (by rw [hq]; rfl)]
            exact .intro (fun _ => .intro hop (.intro hm0 (.intro (by omega) (.intro heq hq)))) (fun _ => rfl)
          . rw [iteT (by exact bne_iff_ne.mpr hq)]; exact .intro (fun h => by cases h) (fun h => absurd h.2.2.2.2 hq)
    . rw [iteT (by rw [Bool.eq_false_iff.mpr (mt hop_iff.mp hop)]; rfl)]
      exact .intro (fun h => by cases h) (fun h => absurd h.1 hop)

theorem virtio_role_classify_exact_spec (magic : Word) :
    ((magic &&& sWord 4294967295) = sWord 1129533249 →
      hal_a64_virtio_role_classify magic = SRes.ok 0#64 ()) ∧
    ((magic &&& sWord 4294967295) ≠ sWord 1129533249 → magic = sWord 13882761409679169 →
      hal_a64_virtio_role_classify magic = SRes.ok 2#64 ()) ∧
    ((magic &&& sWord 4294967295) ≠ sWord 1129533249 → magic ≠ sWord 13882761409679169 →
      hal_a64_virtio_role_classify magic = SRes.ok (sWord (-2)) ()) := by
  refine .intro ?_ (.intro ?_ ?_) <;> unfold hal_a64_virtio_role_classify
  . intro h; rw [iteT (beq_iff_eq.mpr h)]; rfl
  . intro h1 h2; rw [iteF (beq_false_of_ne h1), iteT (beq_iff_eq.mpr h2)]; rfl
  . intro h1 h2; rw [iteF (beq_false_of_ne h1), iteF (beq_false_of_ne h2)]

theorem virtio_probe_slot_rejects_short_slice {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hshort : mmio.len.toInt < 16) :
    hal_a64_virtio_probe_slot mmio oracle io = SRes.ok (sWord (-1)) io := by
  unfold hal_a64_virtio_probe_slot; rw [iteT (sltT 16 hshort)]

theorem virtio_probe_slot_traps_misaligned {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 16 ≤ mmio.len.toInt) (hmis : mmio.base.toNat % 4 ≠ 0) :
    hal_a64_virtio_probe_slot mmio oracle io = SRes.trap io := by
  unfold hal_a64_virtio_probe_slot
  rw [iteF (sltF 16 hlen), mmioLoad_traps_on_misaligned 4 oracle mmio (sWord 0) io (Or.inl hmis)]

theorem virtio_probe_slot_bad_magic {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 16 ≤ mmio.len.toInt) (halign : mmio.base.toNat % 4 = 0)
    (hbad : ((oracle io.state (.mmioLoad mmio.base 4 0#64)).1.wordVal &&& 0xffffffff#64) ≠ sWord 1953655158) :
    let (r0, st1) := oracle io.state (.mmioLoad mmio.base 4 0#64)
    let m0 := r0.wordVal &&& 0xffffffff#64
    hal_a64_virtio_probe_slot mmio oracle io =
      SRes.ok 0#64 { state := st1, events := io.events ++ [.mmioLoad mmio.base 4 0#64 m0] } := by
  unfold hal_a64_virtio_probe_slot
  rw [iteF (sltF 16 hlen), show sWord 0 = 0#64 from rfl,
    mmioLoad4_aligned_step oracle mmio 0#64 io (inb4 0 (by decide) (by omega)) (.intro halign rfl)]
  dsimp only []; rw [iteT (bne_iff_ne.mpr hbad)]

theorem virtio_probe_slot_v1_rejected {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 16 ≤ mmio.len.toInt) (halign : mmio.base.toNat % 4 = 0)
    (hmag : ((oracle io.state (.mmioLoad mmio.base 4 0#64)).1.wordVal &&& 0xffffffff#64) = sWord 1953655158)
    (hdev : let st1 := (oracle io.state (.mmioLoad mmio.base 4 0#64)).2
            let d := (oracle st1 (.mmioLoad mmio.base 4 8#64)).1.wordVal &&& 0xffffffff#64
            d = 1#64 ∨ d = 2#64)
    (hver : let st1 := (oracle io.state (.mmioLoad mmio.base 4 0#64)).2
            let st2 := (oracle st1 (.mmioLoad mmio.base 4 8#64)).2
            ((oracle st2 (.mmioLoad mmio.base 4 4#64)).1.wordVal &&& 0xffffffff#64) ≠ 2#64) :
    let (_, st1) := oracle io.state (.mmioLoad mmio.base 4 0#64)
    let (r2, st2) := oracle st1 (.mmioLoad mmio.base 4 8#64)
    let dev := r2.wordVal &&& 0xffffffff#64
    let (r3, st3) := oracle st2 (.mmioLoad mmio.base 4 4#64)
    let ver := r3.wordVal &&& 0xffffffff#64
    hal_a64_virtio_probe_slot mmio oracle io =
      SRes.ok (sWord (-2)) {
        state := st3,
        events := io.events ++ [
          .mmioLoad mmio.base 4 0#64 (sWord 1953655158),
          .mmioLoad mmio.base 4 8#64 dev,
          .mmioLoad mmio.base 4 4#64 ver
        ]
      } := by
  unfold hal_a64_virtio_probe_slot
  rw [iteF (sltF 16 hlen), show sWord 0 = 0#64 from rfl, show sWord 8 = 8#64 from rfl, show sWord 4 = 4#64 from rfl,
    mmioLoad4_aligned_step oracle mmio 0#64 io (inb4 0 (by decide) (by omega)) (.intro halign rfl)]
  dsimp only []
  rw [hmag, ite_neg (by decide), mmioLoad4_aligned_step oracle mmio 8#64 _ (inb4 8 (by decide) (by omega))
    (.intro halign rfl)]
  dsimp only []
  rw [iteF (by rcases hdev with h | h <;> rw [h] <;> decide), mmioLoad4_aligned_step oracle mmio 4#64 _
    (inb4 4 (by decide) (by omega)) (.intro halign rfl)]
  dsimp only []; rw [iteT (by exact bne_iff_ne.mpr hver)]; simp only [List.append_assoc]; rfl

theorem virtio_probe_slot_v2_match {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 16 ≤ mmio.len.toInt) (halign : mmio.base.toNat % 4 = 0)
    (hmag : ((oracle io.state (.mmioLoad mmio.base 4 0#64)).1.wordVal &&& 0xffffffff#64) = sWord 1953655158)
    (hdev : let st1 := (oracle io.state (.mmioLoad mmio.base 4 0#64)).2
            let d := (oracle st1 (.mmioLoad mmio.base 4 8#64)).1.wordVal &&& 0xffffffff#64
            d = 1#64 ∨ d = 2#64)
    (hver : let st1 := (oracle io.state (.mmioLoad mmio.base 4 0#64)).2
            let st2 := (oracle st1 (.mmioLoad mmio.base 4 8#64)).2
            ((oracle st2 (.mmioLoad mmio.base 4 4#64)).1.wordVal &&& 0xffffffff#64) = 2#64) :
    let (_, st1) := oracle io.state (.mmioLoad mmio.base 4 0#64)
    let (r2, st2) := oracle st1 (.mmioLoad mmio.base 4 8#64)
    let dev := r2.wordVal &&& 0xffffffff#64
    let (_, st3) := oracle st2 (.mmioLoad mmio.base 4 4#64)
    hal_a64_virtio_probe_slot mmio oracle io =
      SRes.ok dev {
        state := st3,
        events := io.events ++ [
          .mmioLoad mmio.base 4 0#64 (sWord 1953655158),
          .mmioLoad mmio.base 4 8#64 dev,
          .mmioLoad mmio.base 4 4#64 2#64
        ]
      } := by
  unfold hal_a64_virtio_probe_slot
  rw [iteF (sltF 16 hlen), show sWord 0 = 0#64 from rfl, show sWord 8 = 8#64 from rfl, show sWord 4 = 4#64 from rfl,
    mmioLoad4_aligned_step oracle mmio 0#64 io (inb4 0 (by decide) (by omega)) (.intro halign rfl)]
  dsimp only []
  rw [hmag, ite_neg (by decide), mmioLoad4_aligned_step oracle mmio 8#64 _ (inb4 8 (by decide) (by omega))
    (.intro halign rfl)]
  dsimp only []
  rw [iteF (by rcases hdev with h | h <;> rw [h] <;> decide), mmioLoad4_aligned_step oracle mmio 4#64 _
    (inb4 4 (by decide) (by omega)) (.intro halign rfl)]
  dsimp only []; rw [hver, ite_neg (by decide)]; simp only [List.append_assoc]; rfl

theorem virtio_reset_slot_rejects_short_slice {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hshort : mmio.len.toInt < 116) :
    hal_a64_virtio_reset_slot mmio oracle io = SRes.ok (sWord (-1)) io := by
  unfold hal_a64_virtio_reset_slot; rw [iteT (sltT 116 hshort)]

theorem virtio_reset_slot_traps_misaligned {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 116 ≤ mmio.len.toInt) (hmis : mmio.base.toNat % 4 ≠ 0) :
    hal_a64_virtio_reset_slot mmio oracle io = SRes.trap io := by
  unfold hal_a64_virtio_reset_slot
  rw [iteF (sltF 116 hlen), mmioStore_traps_on_invalid 4 oracle mmio (sWord 112) (sWord 0) io
    (Or.inr (Or.inl (by unfold Slice.isAligned; omega)))]

-- Helper: iterate oracle on status poll at offset 112
def virtioPollState {σ : Type} (oracle : σ → IoOp → IoReply × σ) (base : Word) : Nat → σ → σ
  | 0, st => st
  | k + 1, st => virtioPollState oracle base k (oracle st (.mmioLoad base 4 112#64)).2

private theorem virtio_reset_loop_succeeds_aux {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (mmio : Slice)
    (hlen : 116 ≤ mmio.len.toInt) (halign : mmio.base.toNat % 4 = 0) :
    ∀ k f (spins : Nat) (io : IoEnv σ),
      spins + k < 1000000 → k < f →
      (∀ j < k, ((oracle (virtioPollState oracle mmio.base j io.state) (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64) ≠ 0#64) →
      ((oracle (virtioPollState oracle mmio.base k io.state) (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64) = 0#64 →
      ∃ polls : List IoEvent,
        polls.length = k + 1 ∧
        (∀ e ∈ polls, ∃ v, e = .mmioLoad mmio.base 4 112#64 v) ∧
        hal_a64_virtio_reset_slot_loop_0 f oracle mmio (BitVec.ofNat 64 spins) io =
          SRes.ok (Flow.ret 0#64) {
            state := virtioPollState oracle mmio.base (k + 1) io.state,
            events := io.events ++ polls
          }
  | 0, f, spins, io, hbd, hf, _, hzero => by
    cases f with
    | zero => omega
    | succ f' =>
      unfold hal_a64_virtio_reset_slot_loop_0
      rw [iteF (by rw [spins_lt spins (by omega)]; rfl), show sWord 112 = 112#64 from rfl,
        mmioLoad4_aligned_step oracle mmio 112#64 io (inb4 112 (by decide) (by omega)) (.intro halign rfl)]
      dsimp only []; simp only [virtioPollState] at hzero; rw [hzero, ite_pos (show (0#64 == sWord 0) = true from rfl)]
      refine .intro [.mmioLoad mmio.base 4 112#64 0#64] (.intro rfl (.intro ?_ rfl))
      intro e he; simp at he; exact .intro 0#64 he
  | k + 1, f, spins, io, hbd, hf, hnz, hzero => by
    cases f with
    | zero => omega
    | succ f' =>
      unfold hal_a64_virtio_reset_slot_loop_0
      rw [iteF (by rw [spins_lt spins (by omega)]; rfl), show sWord 112 = 112#64 from rfl,
        mmioLoad4_aligned_step oracle mmio 112#64 io (inb4 112 (by decide) (by omega)) (.intro halign rfl)]
      dsimp only []; rw [iteF (by exact beq_false_of_ne (hnz 0 (Nat.zero_lt_succ k))), ofNat_add_one spins (by omega)]
      have .intro polls' (.intro hlen' (.intro hall' hrec)) := virtio_reset_loop_succeeds_aux oracle mmio hlen halign k
        f' (spins + 1)
        { state := (oracle io.state (.mmioLoad mmio.base 4 112#64)).2,
          events := io.events ++ [.mmioLoad mmio.base 4 112#64
            ((oracle io.state (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64)] }
        (by omega) (by omega) (fun j hj => hnz (j + 1) (Nat.succ_lt_succ hj)) hzero
      refine .intro (.mmioLoad mmio.base 4 112#64
        ((oracle io.state (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64) :: polls')
        (.intro (by simp [hlen']) (.intro ?_ ?_))
      · intro e he
        cases he with
        | head => exact .intro _ rfl
        | tail _ hm => exact hall' e hm
      . rw [hrec]; simp [virtioPollState, List.append_assoc]

theorem virtio_reset_slot_succeeds_within_bound {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ) (k : Nat)
    (hlen : 116 ≤ mmio.len.toInt) (halign : mmio.base.toNat % 4 = 0)
    (hk : k < 1000000)
    (hnz : let st0 := (oracle (oracle io.state (.mmioStore mmio.base 4 112#64 0#64)).2 (.fence .seq)).2
           ∀ j < k, ((oracle (virtioPollState oracle mmio.base j st0) (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64) ≠ 0#64)
    (hzero : let st0 := (oracle (oracle io.state (.mmioStore mmio.base 4 112#64 0#64)).2 (.fence .seq)).2
             ((oracle (virtioPollState oracle mmio.base k st0) (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64) = 0#64) :
    let st0 := (oracle (oracle io.state (.mmioStore mmio.base 4 112#64 0#64)).2 (.fence .seq)).2
    ∃ polls : List IoEvent,
      polls.length = k + 1 ∧
      (∀ e ∈ polls, ∃ v, e = .mmioLoad mmio.base 4 112#64 v) ∧
      hal_a64_virtio_reset_slot mmio oracle io =
        SRes.ok 0#64 {
          state := virtioPollState oracle mmio.base (k + 1) st0,
          events := io.events ++ [.mmioStore mmio.base 4 112#64 0#64, .fence .seq] ++ polls
        } := by
  unfold hal_a64_virtio_reset_slot
  rw [iteF (sltF 116 hlen), show sWord 112 = 112#64 from rfl, show sWord 0 = 0#64 from rfl,
    mmioStore4_aligned_step oracle mmio 112#64 0#64 io (inb4 112 (by decide) (by omega)) (.intro halign rfl)
        (by decide)]
  dsimp only []
  have .intro polls (.intro hplen (.intro hpall hloop)) := virtio_reset_loop_succeeds_aux oracle mmio hlen halign k
    defaultFuel 0
    { state := (oracle (oracle io.state (.mmioStore mmio.base 4 112#64 0#64)).2 (.fence .seq)).2,
      events := io.events ++ [.mmioStore mmio.base 4 112#64 0#64] ++ [.fence .seq] } (by omega)
    (by have := defaultFuel_ge_2m; omega) hnz hzero
  rw [show (BitVec.ofNat 64 0) = 0#64 from rfl] at hloop; rw [sFence_eq]; erw [hloop]
  refine .intro polls (.intro hplen (.intro hpall ?_)); simp only [List.append_assoc, List.singleton_append]

private theorem virtio_reset_loop_timeout_aux {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (mmio : Slice)
    (hlen : 116 ≤ mmio.len.toInt) (halign : mmio.base.toNat % 4 = 0)
    (hnz : ∀ st, ((oracle st (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64) ≠ 0#64) :
    ∀ k f (spins : Nat) (io : IoEnv σ),
      spins + k = 1000000 → k < f →
      ∃ polls : List IoEvent,
        polls.length = k ∧
        (∀ e ∈ polls, ∃ v, e = .mmioLoad mmio.base 4 112#64 v) ∧
        hal_a64_virtio_reset_slot_loop_0 f oracle mmio (BitVec.ofNat 64 spins) io =
          SRes.ok (Flow.next (BitVec.ofNat 64 1000000)) {
            state := virtioPollState oracle mmio.base k io.state,
            events := io.events ++ polls
          }
  | 0, f, spins, io, hsum, hf => by
    cases f with
    | zero => omega
    | succ f' =>
      have hsp : spins = 1000000 := by omega
      subst hsp; unfold hal_a64_virtio_reset_slot_loop_0
      simp [show BitVec.slt (BitVec.ofNat 64 1000000) (sWord 1000000) = false by decide, virtioPollState]
  | k + 1, f, spins, io, hsum, hf => by
    cases f with
    | zero => omega
    | succ f' =>
      unfold hal_a64_virtio_reset_slot_loop_0
      rw [iteF (by rw [spins_lt spins (by omega)]; rfl), show sWord 112 = 112#64 from rfl,
        mmioLoad4_aligned_step oracle mmio 112#64 io (inb4 112 (by decide) (by omega)) (.intro halign rfl)]
      dsimp only []; rw [iteF (by exact beq_false_of_ne (hnz io.state)), ofNat_add_one spins (by omega)]
      have .intro polls' (.intro hlen' (.intro hall' hrec)) := virtio_reset_loop_timeout_aux oracle mmio hlen halign hnz
        k f' (spins + 1)
        { state := (oracle io.state (.mmioLoad mmio.base 4 112#64)).2,
          events := io.events ++ [.mmioLoad mmio.base 4 112#64
            ((oracle io.state (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64)] }
        (by omega) (by omega)
      refine .intro (.mmioLoad mmio.base 4 112#64
        ((oracle io.state (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64) :: polls')
        (.intro (by simp [hlen']) (.intro ?_ ?_))
      · intro e he
        cases he with
        | head => exact .intro _ rfl
        | tail _ hm => exact hall' e hm
      . rw [hrec]; simp [virtioPollState, List.append_assoc]

theorem virtio_reset_slot_timeout {σ : Type} (mmio : Slice)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlen : 116 ≤ mmio.len.toInt) (halign : mmio.base.toNat % 4 = 0)
    (hnz : ∀ st, ((oracle st (.mmioLoad mmio.base 4 112#64)).1.wordVal &&& 0xffffffff#64) ≠ 0#64) :
    let st0 := (oracle (oracle io.state (.mmioStore mmio.base 4 112#64 0#64)).2 (.fence .seq)).2
    ∃ polls : List IoEvent,
      polls.length = 1000000 ∧
      (∀ e ∈ polls, ∃ v, e = .mmioLoad mmio.base 4 112#64 v) ∧
      hal_a64_virtio_reset_slot mmio oracle io =
        SRes.ok (sWord (-2)) {
          state := virtioPollState oracle mmio.base 1000000 st0,
          events := io.events ++ [.mmioStore mmio.base 4 112#64 0#64, .fence .seq] ++ polls
        } := by
  unfold hal_a64_virtio_reset_slot
  rw [iteF (sltF 116 hlen), show sWord 112 = 112#64 from rfl, show sWord 0 = 0#64 from rfl,
    mmioStore4_aligned_step oracle mmio 112#64 0#64 io (inb4 112 (by decide) (by omega)) (.intro halign rfl)
        (by decide)]
  dsimp only []
  have .intro polls (.intro hplen (.intro hpall hloop)) := virtio_reset_loop_timeout_aux oracle mmio hlen halign hnz
    1000000 defaultFuel 0
    { state := (oracle (oracle io.state (.mmioStore mmio.base 4 112#64 0#64)).2 (.fence .seq)).2,
      events := io.events ++ [.mmioStore mmio.base 4 112#64 0#64] ++ [.fence .seq] } rfl
    (by have := defaultFuel_ge_2m; omega)
  rw [show (BitVec.ofNat 64 0) = 0#64 from rfl] at hloop; rw [sFence_eq]; erw [hloop]
  refine .intro polls (.intro hplen (.intro hpall ?_)); simp only [List.append_assoc, List.singleton_append]

-- =============================================================================
-- Section 4: Privileged D4a AArch64 EL1 Leaves
-- =============================================================================

theorem gic_mpidr_aff_exact_trace_and_pack {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ) :
    let (r, st') := oracle io.state (.a64Mrs "MPIDR_EL1")
    let m := r.wordVal
    let aff := (m &&& sWord 16777215) ||| ((sShr m (sWord 8)) &&& sWord 4278190080)
    hal_a64_gic_mpidr_aff oracle io =
      SRes.ok aff { state := st', events := io.events ++ [.a64Mrs "MPIDR_EL1" m] } ∧
    aff.toNat < 2 ^ 32 ∧
    byteAt aff 0 = byteAt m 0 ∧
    byteAt aff 1 = byteAt m 1 ∧
    byteAt aff 2 = byteAt m 2 ∧
    byteAt aff 3 = byteAt m 4 := by
  let m := (oracle io.state (.a64Mrs "MPIDR_EL1")).1.wordVal
  have hlt1 : (m &&& sWord 16777215).toNat < 2 ^ 32 := and_lt_2pow32 _ _ (by decide)
  have hlt2 : ((sShr m (sWord 8)) &&& sWord 4278190080).toNat < 2 ^ 32 := and_lt_2pow32 _ _ (by decide)
  refine .intro rfl (.intro (by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow hlt1 hlt2) ?_)
  simp only [byteAt_or, byteAt_and]; refine .intro ?_ (.intro ?_ (.intro ?_ ?_))
  . rw [show byteAt (sWord 16777215) 0 = 0xff#8 from rfl, show byteAt (sWord 4278190080) 0 = 0x00#8 from rfl,
      byte_and_ff]; simp
  . rw [show byteAt (sWord 16777215) 1 = 0xff#8 from rfl, show byteAt (sWord 4278190080) 1 = 0x00#8 from rfl,
      byte_and_ff]; simp
  . rw [show byteAt (sWord 16777215) 2 = 0xff#8 from rfl, show byteAt (sWord 4278190080) 2 = 0x00#8 from rfl,
      byte_and_ff]; simp
  . rw [show byteAt (sWord 16777215) 3 = 0x00#8 from rfl, show byteAt (sWord 4278190080) 3 = 0xff#8 from rfl,
      byte_and_ff]; simp only [BitVec.and_zero, BitVec.zero_or]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; unfold sShr
    rw [show (sWord 8).toNat % 64 = 8 from rfl, byteAt_getLsbD (m >>> 8) 3 i hi, byteAt_getLsbD m 4 i hi,
      BitVec.getLsbD_ushiftRight]
    congr 1; omega

theorem gic_ack_exact_trace_and_mask {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ) :
    let (r, st') := oracle io.state (.a64Mrs "ICC_IAR1_EL1")
    let raw := r.wordVal
    let intid := raw &&& sWord 16777215
    hal_a64_gic_ack oracle io =
      SRes.ok intid { state := st', events := io.events ++ [.a64Mrs "ICC_IAR1_EL1" raw] } ∧
    intid.toNat < 2 ^ 24 := by
  refine ⟨rfl, ?_⟩
  have := Nat.and_le_right (n := ((oracle io.state (.a64Mrs "ICC_IAR1_EL1")).1.wordVal).toNat) (m := 16777215)
  rw [BitVec.toNat_and, show (sWord 16777215).toNat = 16777215 from rfl]; omega

theorem gic_eoi_spurious_noop {σ : Type} (intid : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hskip : intid.toInt < 0 ∨ (1020 ≤ intid.toInt ∧ intid.toInt ≤ 1023) ∨ 16777216 ≤ intid.toInt) :
    hal_a64_gic_eoi intid oracle io = SRes.ok 0#64 io := by
  unfold hal_a64_gic_eoi
  rw [iteT (by
    rcases hskip with h | h | h
    . simp [sltT 0 h]
    . simp [sleT 1020 h.1, show BitVec.sle intid (sWord 1023) = true from (sle_iff_toInt_le _ _).mpr
        (by rw [sWord_toInt_small 1023 (by decide) (by decide)]; exact h.2)]
    . simp [sleT 16777216 h])]
  rfl

theorem gic_eoi_valid_exact_trace {σ : Type} (intid : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hlo : 0 ≤ intid.toInt) (hhi : intid.toInt < 16777216)
    (hnospur : ¬(1020 ≤ intid.toInt ∧ intid.toInt ≤ 1023)) :
    let v := intid &&& sWord 16777215
    let (_, st1) := oracle io.state (.a64Msr "ICC_EOIR1_EL1" v)
    let (_, st2) := oracle st1 .a64Isb
    hal_a64_gic_eoi intid oracle io =
      SRes.ok 0#64 {
        state := st2,
        events := io.events ++ [.a64Msr "ICC_EOIR1_EL1" v, .a64Isb]
      } := by
  unfold hal_a64_gic_eoi
  have hc2 : (BitVec.sle (sWord 1020) intid && BitVec.sle intid (sWord 1023)) = false := by
    by_cases hlt : intid.toInt < 1020
    . simp [sleF 1020 hlt]
    . simp [show BitVec.sle intid (sWord 1023) = false from (sle_false_iff _ _).mpr
        (by rw [sWord_toInt_small 1023 (by decide) (by decide)]; omega)]
  rw [iteF (by rw [sltF 0 hlo, hc2, sleF 16777216 hhi]; rfl)]
  unfold sIsaVoid IoEnv.step IoOp.normalize normalizeReply mkEvent; simp only [List.append_assoc]; rfl

theorem gic_send_sgi0_exact_trace {σ : Type} (target_mask : Word)
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ) :
    let m := target_mask &&& sWord 65535
    let (_, st1) := oracle io.state .a64DsbIshst
    let (_, st2) := oracle st1 (.a64Msr "ICC_SGI1R_EL1" m)
    let (_, st3) := oracle st2 .a64Isb
    hal_a64_gic_send_sgi0 target_mask oracle io =
      SRes.ok 0#64 {
        state := st3,
        events := io.events ++ [.a64DsbIshst, .a64Msr "ICC_SGI1R_EL1" m, .a64Isb]
      } := by
  unfold hal_a64_gic_send_sgi0 sIsaVoid IoEnv.step IoOp.normalize normalizeReply mkEvent; simp only [List.append_assoc]
  rfl

theorem gic_cpu_init_sre_readback_abort {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (habort :
      let (r1, st1) := oracle io.state (.a64Mrs "ICC_SRE_EL1")
      let (_, st2) := oracle st1 (.a64Msr "ICC_SRE_EL1" (r1.wordVal ||| sWord 1))
      let (_, st3) := oracle st2 .a64Isb
      let (r4, _) := oracle st3 (.a64Mrs "ICC_SRE_EL1")
      (r4.wordVal &&& sWord 1) = 0#64) :
    let (r1, st1) := oracle io.state (.a64Mrs "ICC_SRE_EL1")
    let (_, st2) := oracle st1 (.a64Msr "ICC_SRE_EL1" (r1.wordVal ||| sWord 1))
    let (_, st3) := oracle st2 .a64Isb
    let (r4, st4) := oracle st3 (.a64Mrs "ICC_SRE_EL1")
    hal_a64_gic_cpu_init oracle io =
      SRes.ok (sWord (-2)) {
        state := st4,
        events := io.events ++ [
          .a64Mrs "ICC_SRE_EL1" r1.wordVal,
          .a64Msr "ICC_SRE_EL1" (r1.wordVal ||| sWord 1),
          .a64Isb,
          .a64Mrs "ICC_SRE_EL1" r4.wordVal
        ]
      } := by
  unfold hal_a64_gic_cpu_init sIsaWord sIsaVoid IoEnv.step IoOp.normalize normalizeReply mkEvent
  dsimp only [] at habort ⊢
  change (if ((oracle (oracle (oracle (oracle io.state (.a64Mrs "ICC_SRE_EL1")).2
      (.a64Msr "ICC_SRE_EL1" ((oracle io.state (.a64Mrs "ICC_SRE_EL1")).1.wordVal ||| sWord 1))).2
      .a64Isb).2 (.a64Mrs "ICC_SRE_EL1")).1.wordVal &&& sWord 1) == sWord 0 then _ else _) = _
  rw [habort, ite_pos (show (0#64 == sWord 0) = true from rfl)]; simp only [List.append_assoc]; rfl

theorem gic_cpu_init_success_exact_trace {σ : Type}
    (oracle : σ → IoOp → IoReply × σ) (io : IoEnv σ)
    (hok :
      let (r1, st1) := oracle io.state (.a64Mrs "ICC_SRE_EL1")
      let (_, st2) := oracle st1 (.a64Msr "ICC_SRE_EL1" (r1.wordVal ||| sWord 1))
      let (_, st3) := oracle st2 .a64Isb
      let (r4, _) := oracle st3 (.a64Mrs "ICC_SRE_EL1")
      (r4.wordVal &&& sWord 1) ≠ 0#64) :
    let (r1, st1) := oracle io.state (.a64Mrs "ICC_SRE_EL1")
    let (_, st2) := oracle st1 (.a64Msr "ICC_SRE_EL1" (r1.wordVal ||| sWord 1))
    let (_, st3) := oracle st2 .a64Isb
    let (r4, st4) := oracle st3 (.a64Mrs "ICC_SRE_EL1")
    let (_, st5) := oracle st4 (.a64Msr "ICC_BPR1_EL1" (sWord 0))
    let (r6, st6) := oracle st5 (.a64Mrs "ICC_CTLR_EL1")
    let (_, st7) := oracle st6 (.a64Msr "ICC_CTLR_EL1" (r6.wordVal &&& sWord (-3)))
    let (_, st8) := oracle st7 (.a64Msr "ICC_PMR_EL1" (sWord 255))
    let (_, st9) := oracle st8 (.a64Msr "ICC_IGRPEN1_EL1" (sWord 1))
    let (_, st10) := oracle st9 .a64Isb
    hal_a64_gic_cpu_init oracle io =
      SRes.ok 0#64 {
        state := st10,
        events := io.events ++ [
          .a64Mrs "ICC_SRE_EL1" r1.wordVal,
          .a64Msr "ICC_SRE_EL1" (r1.wordVal ||| sWord 1),
          .a64Isb,
          .a64Mrs "ICC_SRE_EL1" r4.wordVal,
          .a64Msr "ICC_BPR1_EL1" (sWord 0),
          .a64Mrs "ICC_CTLR_EL1" r6.wordVal,
          .a64Msr "ICC_CTLR_EL1" (r6.wordVal &&& sWord (-3)),
          .a64Msr "ICC_PMR_EL1" (sWord 255),
          .a64Msr "ICC_IGRPEN1_EL1" (sWord 1),
          .a64Isb
        ]
      } := by
  unfold hal_a64_gic_cpu_init sIsaWord sIsaVoid IoEnv.step IoOp.normalize normalizeReply mkEvent
  dsimp only [] at hok ⊢
  change (if ((oracle (oracle (oracle (oracle io.state (.a64Mrs "ICC_SRE_EL1")).2
      (.a64Msr "ICC_SRE_EL1" ((oracle io.state (.a64Mrs "ICC_SRE_EL1")).1.wordVal ||| sWord 1))).2
      .a64Isb).2 (.a64Mrs "ICC_SRE_EL1")).1.wordVal &&& sWord 1) == sWord 0 then _ else _) = _
  rw [iteF (by exact beq_false_of_ne hok)]; simp only [List.append_assoc]; rfl


-- =============================================================================
-- Section 5: 1-to-1 Axiom Audits (100% of Public Theorems)
-- =============================================================================

#print axioms AlienOS.A64HalRefinementProofs.mmioLoad_traps_on_oob
#print axioms AlienOS.A64HalRefinementProofs.mmioLoad_traps_on_misaligned
#print axioms AlienOS.A64HalRefinementProofs.mmioStore_traps_on_invalid
#print axioms AlienOS.A64HalRefinementProofs.mmioLoad4_aligned_step
#print axioms AlienOS.A64HalRefinementProofs.mmioStore4_aligned_step
#print axioms AlienOS.A64HalRefinementProofs.atomic_traps_on_base1_off7
#print axioms AlienOS.A64HalRefinementProofs.atomic_cas_spinlock_spec
#print axioms AlienOS.A64HalRefinementProofs.atomic_xadd_wraps_and_isolates
#print axioms AlienOS.A64HalRefinementProofs.gic_intid_allowed_rejects_invalid_args
#print axioms AlienOS.A64HalRefinementProofs.gic_intid_allowed_total
#print axioms AlienOS.A64HalRefinementProofs.gic_intid_allowed_rejects_negative_owner
#print axioms AlienOS.A64HalRefinementProofs.gic_intid_allowed_iff
#print axioms AlienOS.A64HalRefinementProofs.gic_spi_enable_rejects_invalid_intid
#print axioms AlienOS.A64HalRefinementProofs.gic_spi_enable_rejects_short_slice
#print axioms AlienOS.A64HalRefinementProofs.gic_spi_enable_traps_misaligned
#print axioms AlienOS.A64HalRefinementProofs.gic_spi_enable_exact_trace
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_rejects_short_slice
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_traps_misaligned
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_loop0_clear_immediate
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_timeout_returns_neg2
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_latch_exact_trace
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_readback1_mismatch
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_readback2_mismatch
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_readback3_mismatch
#print axioms AlienOS.A64HalRefinementProofs.gic_dist_enable_any_oracle_exact_trace
#print axioms AlienOS.A64HalRefinementProofs.gic_redist_wake_rejects_short_slice
#print axioms AlienOS.A64HalRefinementProofs.gic_redist_wake_traps_misaligned
#print axioms AlienOS.A64HalRefinementProofs.gic_redist_wake_last_frame_not_found
#print axioms AlienOS.A64HalRefinementProofs.gic_redist_wake_asleep_timeout
#print axioms AlienOS.A64HalRefinementProofs.gic_redist_wake_matching_frame_succeeds
#print axioms AlienOS.A64HalRefinementProofs.gic_redist_wake_matching_frame_exact_trace
#print axioms AlienOS.A64HalRefinementProofs.gic_redist_wake_stride_walk_not_found
#print axioms AlienOS.A64HalRefinementProofs.virtio_io_admit_exact_spec
#print axioms AlienOS.A64HalRefinementProofs.virtio_role_classify_exact_spec
#print axioms AlienOS.A64HalRefinementProofs.virtio_probe_slot_rejects_short_slice
#print axioms AlienOS.A64HalRefinementProofs.virtio_probe_slot_traps_misaligned
#print axioms AlienOS.A64HalRefinementProofs.virtio_probe_slot_bad_magic
#print axioms AlienOS.A64HalRefinementProofs.virtio_probe_slot_v1_rejected
#print axioms AlienOS.A64HalRefinementProofs.virtio_probe_slot_v2_match
#print axioms AlienOS.A64HalRefinementProofs.virtio_reset_slot_rejects_short_slice
#print axioms AlienOS.A64HalRefinementProofs.virtio_reset_slot_traps_misaligned
#print axioms AlienOS.A64HalRefinementProofs.virtio_reset_slot_succeeds_within_bound
#print axioms AlienOS.A64HalRefinementProofs.virtio_reset_slot_timeout
#print axioms AlienOS.A64HalRefinementProofs.gic_mpidr_aff_exact_trace_and_pack
#print axioms AlienOS.A64HalRefinementProofs.gic_ack_exact_trace_and_mask
#print axioms AlienOS.A64HalRefinementProofs.gic_eoi_spurious_noop
#print axioms AlienOS.A64HalRefinementProofs.gic_eoi_valid_exact_trace
#print axioms AlienOS.A64HalRefinementProofs.gic_send_sgi0_exact_trace
#print axioms AlienOS.A64HalRefinementProofs.gic_cpu_init_sre_readback_abort
#print axioms AlienOS.A64HalRefinementProofs.gic_cpu_init_success_exact_trace

end AlienOS.A64HalRefinementProofs
