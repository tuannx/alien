-- Init-only Lean 4.36.0 safety and functional-correctness proofs over ExtractedAlienFsS2.lean.
-- Covers all 7 extracted AlienFS Typed Alien-S S2 data-plane leaves:
--   os_acc_fs_allowed_s2, crc32c_tbl_init_s2, crc32c_s2, aoslog_frame_verify_s2,
--   hot_log_append_s2, hot_log_read_4k_s2, cow_snapshot_pin_s2
-- Proves:
--   1. Universal short-slice and bounds fail-closed safety across all 7 leaves;
--   2. Universal Proven Access lifecycle/epoch/boot/owner/space/lease-expiry denials plus positive READ
--      and negative op/sink/sealed-WRITE witnesses;
--   3. Exhaustive 256/256 Castagnoli inner-loop refinement (crc32c_tbl_init_s2_loop_1), RFC 3720
--      crc32c("123456789") = 0xE3069283 check value, universal AOSLOG1 header guards, valid 48 B COMMIT
--      and 36 B PAD witnesses, 1-bit payload CRC tamper rejection, and non-zero PAD rejection;
--   4. Universal hot_log_append_s2 non-pow2/negative-eoff/non-positive-elen/INT64_MIN/seq-ceiling
--      non-mutation safety plus full-payload-copy, full-ring (-2), and quota (-3) witnesses;
--   5. Universal hot_log_read_4k_s2 bounds guards, zero-byte FNV-1a seed writeback, and 12-byte
--      nonzero payload copy + exact word/byte FNV-1a digest witness;
--   6. Universal cow_snapshot_pin_s2 zero-CID/stale-gen/quota denial plus full 32-byte CID + header
--      slot-pin witness.
-- Zero sorry, zero sorryAx, zero bv_decide, zero native_decide, zero custom axioms.

import AlienSModel
import ExtractedAlienFsS2

namespace AlienOS.AlienFsS2Proofs

open AlienSModel
open AlienOS.ExtractedAlienFsS2

-- =============================================================================
-- Section 0: Core Arithmetic, BitVec & Slice Helper Lemmas
-- =============================================================================

private theorem afs_ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp only [h, ite_true]

private theorem afs_sWord_toInt_small (n : Int) (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < 2 ^ 63) :
    (sWord n).toInt = n := by
  unfold sWord; rw [BitVec.toInt_ofInt, Int.bmod_def]; have hcast : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
  rw [hcast]; omega

private theorem afs_sWord_toNat_small (k : Nat) (hk : k < 2 ^ 63) :
    (sWord (Int.ofNat k)).toNat = k := by
  unfold sWord; rw [BitVec.toNat_ofInt]; have hcast : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
  have hk_int : (k : Int) < 2 ^ 63 := by omega
  have hmod : (k : Int) % ((2 ^ 64 : Nat) : Int) = (k : Int) := by rw [hcast]; omega
  change Int.toNat ((k : Int) % ((2 ^ 64 : Nat) : Int)) = k; rw [hmod]; rfl

private theorem afs_slt_iff (a b : Word) : BitVec.slt a b = true ↔ a.toInt < b.toInt := by
  simp [BitVec.slt]

private theorem afs_slt_false_iff (a b : Word) : BitVec.slt a b = false ↔ b.toInt ≤ a.toInt := by
  constructor
  · intro h
    by_cases hlt : a.toInt < b.toInt
    · have := (afs_slt_iff a b).mpr hlt; rw [h] at this; cases this
    · omega
  · intro h
    cases hst : BitVec.slt a b with
    | false => rfl
    | true => have := (afs_slt_iff a b).mp hst; omega

private theorem afs_sle_iff (a b : Word) : BitVec.sle a b = true ↔ a.toInt ≤ b.toInt := by
  simp [BitVec.sle]

private theorem afs_ule_iff (a b : Word) : BitVec.ule a b = true ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

private theorem afs_sWord0_eq : sWord 0 = 0#64 := rfl

private theorem afs_or_eq_zero_left {a b : Word} (h : (a ||| b) = sWord 0) : a = sWord 0 := by
  rw [afs_sWord0_eq] at h |-; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 : (a ||| b).getLsbD i = (0#64).getLsbD i := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0 |-; cases ha : a.getLsbD i with
  | false => rfl
  | true => simp [ha] at h0

private theorem afs_or_eq_zero_right {a b : Word} (h : (a ||| b) = sWord 0) : b = sWord 0 := by
  rw [afs_sWord0_eq] at h |-; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 : (a ||| b).getLsbD i = (0#64).getLsbD i := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0 |-; cases hb : b.getLsbD i with
  | false => rfl
  | true => simp [hb] at h0

private theorem afs_or_ne_zero_left {a b : Word} (h : a ≠ sWord 0) : (a ||| b) ≠ sWord 0 :=
  fun heq => h (afs_or_eq_zero_left heq)

private theorem afs_sub_one_ne_zero {a : Word} (h : a ≠ sWord 1) : (a - sWord 1) ≠ sWord 0 := by
  intro heq; apply h
  have h2 := congrArg (· + sWord 1) heq
  simp only [BitVec.sub_add_cancel] at h2; rw [afs_sWord0_eq] at h2; simpa using h2

private theorem afs_xor_ne_zero {a b : Word} (h : a ≠ b) : (a ^^^ b) ≠ sWord 0 := by
  intro heq; rw [afs_sWord0_eq] at heq; apply h; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 : (a ^^^ b).getLsbD i = (0#64).getLsbD i := congrArg (fun x => x.getLsbD i) heq
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h0
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at h0 ⊢

private theorem afs_bne_true_of_ne {a b : Word} (h : a ≠ b) : (a != b) = true := by
  simp [bne, h]

private theorem afs_load_some_of_inBounds (w : Nat) (s : Slice) (off : Word)
    (hin : s.inBoundsProp off w) :
    Slice.load w s off = some (BitVec.ofNat 64 (Slice.readLE s.data off.toNat w)) := by
  unfold Slice.load; exact afs_ite_pos hin

private theorem afs_load8_const (s : Slice) (k : Int) (kn : Nat) (hkn : k = Int.ofNat kn)
    (hk : kn < 2 ^ 63) (hlen : k + 8 ≤ s.len.toInt) :
    Slice.load 8 s (sWord k) = some (BitVec.ofNat 64 (Slice.readLE s.data kn 8)) := by
  subst hkn
  have hin : s.inBoundsProp (sWord (Int.ofNat kn)) 8 := by
    unfold Slice.inBoundsProp; have hlo : -(2 ^ 63 : Int) <= (kn : Int) := by omega
    have hhi : (kn : Int) < 2 ^ 63 := by omega
    have ht := afs_sWord_toInt_small (kn : Int) hlo hhi
    change 0 ≤ (sWord (kn : Int)).toInt ∧ (8 : Int) ≤ s.len.toInt ∧ (sWord (kn : Int)).toInt ≤ s.len.toInt - 8
    change (kn : Int) + 8 <= s.len.toInt at hlen; omega
  rw [afs_load_some_of_inBounds 8 s (sWord (Int.ofNat kn)) hin, afs_sWord_toNat_small kn hk]

private theorem afs_sWord_len_le_of_not_slt (s : Slice) (k : Int)
    (hlo : -(2 ^ 63 : Int) ≤ k) (hhi : k < 2 ^ 63)
    (hge : k ≤ s.len.toInt) : BitVec.slt s.len (sWord k) = false := by
  rw [afs_slt_false_iff, afs_sWord_toInt_small k hlo hhi]; exact hge

-- Signed compares against an in-range literal `sWord n` (bounds discharged by `decide`).
private theorem afs_sltT {a : Word} (n : Int) (h : a.toInt < n) (h1 : -(2 ^ 63 : Int) <= n := by decide)
    (h2 : n < 2 ^ 63 := by decide) : BitVec.slt a (sWord n) = true := (afs_slt_iff _ _).mpr (by
  rw [afs_sWord_toInt_small n h1 h2]; exact h)

private theorem afs_sltT' {a : Word} (n : Int) (h : n < a.toInt) (h1 : -(2 ^ 63 : Int) <= n := by decide)
    (h2 : n < 2 ^ 63 := by decide) : BitVec.slt (sWord n) a = true := (afs_slt_iff _ _).mpr (by
  rw [afs_sWord_toInt_small n h1 h2]; exact h)

private theorem afs_sub32_toInt (x : Word) (h : 32 <= x.toInt) : (x - sWord 32).toInt = x.toInt - 32 := by
  have hlt := BitVec.toInt_lt (x := x); have hge := BitVec.le_toInt (x := x)
  rw [BitVec.toInt_sub, afs_sWord_toInt_small 32 (by omega) (by omega), Int.bmod_def]
  have hcast : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl; rw [hcast]; omega

-- Shared cow_snapshot_pin_s2 source-root facts: bounds, 4 field loads, and 52-bit ceiling shifts.
private theorem afs_snap_hb (src : Slice) (roff : Word)
    (hsrc : (BitVec.slt roff (sWord 0) || BitVec.slt src.len (sWord 32) || BitVec.slt
        (src.len - sWord 32) roff) = false) :
    0 <= roff.toInt /\ 32 <= src.len.toInt /\ roff.toInt <= src.len.toInt - 32 := by
  simp only [Bool.or_eq_false_iff] at hsrc; have h0 := (afs_slt_false_iff roff (sWord 0)).mp hsrc.1.1
  have h32 := (afs_slt_false_iff src.len (sWord 32)).mp hsrc.1.2
  have hr := (afs_slt_false_iff (src.len - sWord 32) roff).mp hsrc.2
  rw [afs_sWord_toInt_small 0 (by omega) (by omega)] at h0; rw [afs_sWord_toInt_small 32 (by omega) (by omega)] at h32
  rw [afs_sub32_toInt src.len h32] at hr; exact .intro h0 (.intro h32 hr)

private theorem afs_snap_fl0 (src : Slice) (roff : Word)
    (hb : 0 <= roff.toInt /\ 32 <= src.len.toInt /\ roff.toInt <= src.len.toInt - 32) :
    Slice.fieldLoad 0 8 src roff = some (BitVec.ofNat 64 (Slice.readLE src.data roff.toNat 8)) := by
  unfold Slice.fieldLoad; rw [afs_ite_pos (show src.inBoundsProp roff 8 by unfold Slice.inBoundsProp; omega)]
  simp only [Nat.add_zero]

private theorem afs_snap_flk (src : Slice) (roff : Word)
    (hb : 0 <= roff.toInt /\ 32 <= src.len.toInt /\ roff.toInt <= src.len.toInt - 32)
    (k : Int) (kn : Nat) (hkn : k = Int.ofNat kn) (hk : kn <= 24) :
    Slice.fieldLoad kn 8 src roff = some (BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord k).toNat 8)) := by
  subst hkn; unfold Slice.fieldLoad
  rw [afs_ite_pos (show src.inBoundsProp roff (kn + 8) by unfold Slice.inBoundsProp; omega)]
  have htoNat : (roff + sWord (Int.ofNat kn)).toNat = roff.toNat + kn := by
    have hlt := BitVec.toInt_lt (x := src.len)
    have hrn : roff.toNat < 2 ^ 63 - 32 := by rw [BitVec.toInt_eq_toNat_cond] at hb; split at hb <;> omega
    have hks : (sWord (Int.ofNat kn)).toNat = kn := afs_sWord_toNat_small kn (by omega); rw [BitVec.toNat_add, hks]
    have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl; have hp63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
    omega
  rw [htoNat]

private theorem afs_shr52_zero {x : Word} (hx : x.toNat < 2 ^ 52) : sShr x (sWord 52) = sWord 0 := by
  unfold sShr; rw [afs_sWord0_eq]; apply BitVec.eq_of_toNat_eq
  have h52 : ((sWord 52).toNat % 64) = 52 := rfl; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, h52]
  have hp : (2 ^ 52 : Nat) = 4503599627370496 := rfl; omega

private theorem afs_ult_false_le {a b : Word} (h : BitVec.ult a b = false) : b.toNat <= a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h; omega

private theorem afs_snap_cur0 (cur : Word) (h : BitVec.ult (sWord 4503599627370494) (cur - sWord 1) = false) :
    sShr (cur ||| (cur - sWord 1)) (sWord 52) = sWord 0 := by
  have hle := afs_ult_false_le h; rw [show (sWord 4503599627370494).toNat = 4503599627370494 from rfl] at hle
  have hsub : (cur - sWord 1).toNat = (2 ^ 64 - 1 + cur.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, show (sWord 1).toNat = 1 from rfl]
  have hlt := BitVec.isLt cur; have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hp52 : (2 ^ 52 : Nat) = 4503599627370496 := rfl
  exact afs_shr52_zero (by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (by omega) (by omega))

private theorem afs_snap_nid0 (nid : Word) (h : BitVec.ult (sWord 4503599627370493) (nid - sWord 1) = false) :
    sShr ((nid + sWord 1) ||| (nid - sWord 1)) (sWord 52) = sWord 0 := by
  have hle := afs_ult_false_le h; rw [show (sWord 4503599627370493).toNat = 4503599627370493 from rfl] at hle
  have hsub : (nid - sWord 1).toNat = (2 ^ 64 - 1 + nid.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, show (sWord 1).toNat = 1 from rfl]
  have hadd : (nid + sWord 1).toNat = (nid.toNat + 1) % 2 ^ 64 := by rw [BitVec.toNat_add,
      show (sWord 1).toNat = 1 from rfl]
  have hlt := BitVec.isLt nid; have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hp52 : (2 ^ 52 : Nat) = 4503599627370496 := rfl
  exact afs_shr52_zero (by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (by omega) (by omega))

-- Helper: pack a constant 64-bit word array from a Nat -> Word table into a byte Slice.
private def packWords (nWords : Nat) (wfn : Nat → Word) : Slice :=
  { base := sWord 4096
    len := sWord (Int.ofNat (8 * nWords))
    data := fun idx =>
      let wi := idx / 8
      let bi := idx % 8
      if wi < nWords then
        UInt8.ofNat (((wfn wi).toNat >>> (8 * bi)) % 256)
      else 0 }

-- =============================================================================
-- Section 1: Short-Slice & Bounds Safety Across All 7 Extracted S2 Leaves
-- =============================================================================

theorem afs_s2_access_rejects_short (f : Slice) (hshort : f.len.toInt < 344) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord (-1)) () := by
  unfold os_acc_fs_allowed_s2; rw [afs_ite_pos (afs_sltT 344 hshort)]

theorem afs_s2_crc_init_rejects_short (tbl : Slice) (hshort : tbl.len.toInt < 8192) :
    crc32c_tbl_init_s2 tbl = SRes.ok (sWord (-1)) tbl := by
  unfold crc32c_tbl_init_s2; rw [afs_ite_pos (afs_sltT 8192 hshort)]

theorem afs_s2_crc_rejects_short_tbl (tbl buf : Slice) (off n : Word)
    (hshort : tbl.len.toInt < 8192) :
    crc32c_s2 tbl buf off n = SRes.ok (sWord (-1)) () := by
  unfold crc32c_s2; simp only [afs_sltT 8192 hshort, Bool.true_or, ite_true]

theorem afs_s2_crc_rejects_neg_off_or_len (tbl buf : Slice) (off n : Word)
    (hneg : off.toInt < 0 ∨ n.toInt < 0) :
    crc32c_s2 tbl buf off n = SRes.ok (sWord (-1)) () := by
  unfold crc32c_s2; rcases hneg with ho | hn
  . simp only [afs_sltT 0 ho, Bool.or_true, Bool.true_or, ite_true]
  . simp only [afs_sltT 0 hn, Bool.or_true, Bool.true_or, ite_true]

theorem afs_s2_frame_verify_rejects_short_or_neg (buf tbl : Slice) (off max_pl : Word)
    (hbad : tbl.len.toInt < 8192 ∨ buf.len.toInt < 32 ∨ off.toInt < 0 ∨ max_pl.toInt < 0) :
    aoslog_frame_verify_s2 buf tbl off max_pl = SRes.ok (sWord (-1)) () := by
  unfold aoslog_frame_verify_s2; rcases hbad with h1 | h2 | h3 | h4
  . simp only [afs_sltT 8192 h1, Bool.true_or, ite_true]
  . simp only [afs_sltT 32 h2, Bool.or_true, Bool.true_or, ite_true]
  . simp only [afs_sltT 0 h3, Bool.or_true, Bool.true_or, ite_true]
  . simp only [afs_sltT 0 h4, Bool.or_true, ite_true]

theorem afs_s2_append_rejects_short_ring (ring src : Slice) (eoff elen : Word)
    (hshort : ring.len.toInt < 64) :
    hot_log_append_s2 ring src eoff elen = SRes.ok (sWord (-1)) ring := by
  unfold hot_log_append_s2; simp only [afs_sltT 64 hshort, Bool.true_or, ite_true]

theorem afs_s2_read_rejects_short (ring out : Slice) (start maxn : Word)
    (hshort : ring.len.toInt < 64 ∨ out.len.toInt < 8) :
    hot_log_read_4k_s2 ring out start maxn = SRes.ok (sWord (-1)) out := by
  unfold hot_log_read_4k_s2; rcases hshort with h1 | h2
  . simp only [afs_sltT 64 h1, Bool.true_or, ite_true]
  . simp only [afs_sltT 8 h2, Bool.or_true, ite_true]

theorem afs_s2_snap_pin_rejects_short_tbl (tbl src : Slice) (roff gen : Word)
    (hshort : tbl.len.toInt < 64) :
    cow_snapshot_pin_s2 tbl src roff gen = SRes.ok (sWord (-1)) tbl := by
  unfold cow_snapshot_pin_s2; simp only [afs_sltT 64 hshort, Bool.true_or, ite_true]

-- =============================================================================
-- Section 2: os_acc_fs_allowed_s2 Proven Access Fail-Closed & Witness Proofs
-- =============================================================================

private theorem afs_s2_access_group1_denies (f : Slice) (hlen : 344 ≤ f.len.toInt)
    (heq_nz :
      let w := fun k : Nat => BitVec.ofNat 64 (Slice.readLE f.data k 8)
      let e0 := (((w 0 - sWord 1) ||| w 8) ||| ((w 16 - sWord 1) ||| (w 312 - sWord 1)))
      let e1 := e0 ||| (w 24 ^^^ w 32)
      let e2 := e1 ||| (w 40 ^^^ w 48)
      let e3 := e2 ||| (w 56 ^^^ w 64)
      let e4 := e3 ||| (w 72 ^^^ w 80)
      let e5 := e4 ||| (w 88 ^^^ w 96)
      (e5 ||| (w 104 ^^^ w 112)) ≠ sWord 0) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord 0) () := by
  unfold os_acc_fs_allowed_s2; rw [afs_sWord_len_le_of_not_slt f 344 (by omega) (by omega) hlen]
  have hL : forall k : Int, 0 <= k -> k + 8 <= 344 ->
      Slice.load 8 f (sWord k) = some (BitVec.ofNat 64 (Slice.readLE f.data k.toNat 8)) :=
    fun k h0 hk => afs_load8_const f k k.toNat (Int.toNat_of_nonneg h0).symm (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false]
  rw [afs_load8_const f 0 0 rfl (by omega) (by omega), hL 8 (by decide) (by decide), hL 16 (by decide) (by decide),
      hL 312 (by decide) (by decide),
    hL 24 (by decide) (by decide), hL 32 (by decide) (by decide), hL 40 (by decide) (by decide), hL 48 (by decide)
        (by decide), hL 56 (by decide) (by decide), hL 64 (by decide) (by decide),
    hL 72 (by decide) (by decide), hL 80 (by decide) (by decide), hL 88 (by decide) (by decide), hL 96 (by decide)
        (by decide), hL 104 (by decide) (by decide), hL 112 (by decide) (by decide),
    hL 136 (by decide) (by decide), hL 144 (by decide) (by decide), hL 152 (by decide) (by decide), hL 296
        (by decide) (by decide), hL 328 (by decide) (by decide), hL 336 (by decide) (by decide)]
  simp only [Int.reduceToNat]; rw [afs_bne_true_of_ne (afs_or_ne_zero_left heq_nz)]; rfl

theorem afs_s2_access_denies_inactive (f : Slice) (hlen : 344 ≤ f.len.toInt)
    (hinact : BitVec.ofNat 64 (Slice.readLE f.data 0 8) ≠ sWord 1) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord 0) () := by
  apply afs_s2_access_group1_denies f hlen; dsimp only; intro heq; have h1 := afs_or_eq_zero_left heq
  have h2 := afs_or_eq_zero_left h1; have h3 := afs_or_eq_zero_left h2; have h4 := afs_or_eq_zero_left h3
  have h5 := afs_or_eq_zero_left h4; have h6 := afs_or_eq_zero_left h5; have h7 := afs_or_eq_zero_left h6
  exact afs_sub_one_ne_zero hinact (afs_or_eq_zero_left h7)

theorem afs_s2_access_denies_erased (f : Slice) (hlen : 344 ≤ f.len.toInt)
    (her : BitVec.ofNat 64 (Slice.readLE f.data 8 8) ≠ sWord 0) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord 0) () := by
  apply afs_s2_access_group1_denies f hlen; dsimp only; intro heq; have h1 := afs_or_eq_zero_left heq
  have h2 := afs_or_eq_zero_left h1; have h3 := afs_or_eq_zero_left h2; have h4 := afs_or_eq_zero_left h3
  have h5 := afs_or_eq_zero_left h4; have h6 := afs_or_eq_zero_left h5; have h7 := afs_or_eq_zero_left h6
  exact her (afs_or_eq_zero_right h7)

theorem afs_s2_access_denies_dead_anc (f : Slice) (hlen : 344 ≤ f.len.toInt)
    (hdead : BitVec.ofNat 64 (Slice.readLE f.data 16 8) ≠ sWord 1) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord 0) () := by
  apply afs_s2_access_group1_denies f hlen; dsimp only; intro heq; have h1 := afs_or_eq_zero_left heq
  have h2 := afs_or_eq_zero_left h1; have h3 := afs_or_eq_zero_left h2; have h4 := afs_or_eq_zero_left h3
  have h5 := afs_or_eq_zero_left h4; have h6 := afs_or_eq_zero_left h5; have h7 := afs_or_eq_zero_right h6
  exact afs_sub_one_ne_zero hdead (afs_or_eq_zero_left h7)

theorem afs_s2_access_denies_boot_mismatch (f : Slice) (hlen : 344 ≤ f.len.toInt)
    (hmis : BitVec.ofNat 64 (Slice.readLE f.data 24 8) ≠ BitVec.ofNat 64 (Slice.readLE f.data 32 8)) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord 0) () := by
  apply afs_s2_access_group1_denies f hlen; dsimp only; intro heq; have h1 := afs_or_eq_zero_left heq
  have h2 := afs_or_eq_zero_left h1; have h3 := afs_or_eq_zero_left h2; have h4 := afs_or_eq_zero_left h3
  have h5 := afs_or_eq_zero_left h4; exact afs_xor_ne_zero hmis (afs_or_eq_zero_right h5)

theorem afs_s2_access_denies_owner_mismatch (f : Slice) (hlen : 344 ≤ f.len.toInt)
    (hmis : BitVec.ofNat 64 (Slice.readLE f.data 40 8) ≠ BitVec.ofNat 64 (Slice.readLE f.data 48 8)) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord 0) () := by
  apply afs_s2_access_group1_denies f hlen; dsimp only; intro heq; have h1 := afs_or_eq_zero_left heq
  have h2 := afs_or_eq_zero_left h1; have h3 := afs_or_eq_zero_left h2; have h4 := afs_or_eq_zero_left h3
  exact afs_xor_ne_zero hmis (afs_or_eq_zero_right h4)

theorem afs_s2_access_denies_space_mismatch (f : Slice) (hlen : 344 ≤ f.len.toInt)
    (hmis : BitVec.ofNat 64 (Slice.readLE f.data 104 8) ≠ BitVec.ofNat 64 (Slice.readLE f.data 112 8)) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord 0) () := by
  apply afs_s2_access_group1_denies f hlen; dsimp only; intro heq; exact afs_xor_ne_zero hmis (afs_or_eq_zero_right heq)

theorem afs_s2_access_denies_expired_lease (f : Slice) (hlen : 344 ≤ f.len.toInt)
    (hlexp : BitVec.ofNat 64 (Slice.readLE f.data 336 8) ≠ sWord 0)
    (hexp : (BitVec.ofNat 64 (Slice.readLE f.data 336 8) - sWord 1).toNat <
            (BitVec.ofNat 64 (Slice.readLE f.data 328 8) - sWord 1).toNat) :
    os_acc_fs_allowed_s2 f = SRes.ok (sWord 0) () := by
  unfold os_acc_fs_allowed_s2; rw [afs_sWord_len_le_of_not_slt f 344 (by omega) (by omega) hlen]
  have hL : forall k : Int, 0 <= k -> k + 8 <= 344 ->
      Slice.load 8 f (sWord k) = some (BitVec.ofNat 64 (Slice.readLE f.data k.toNat 8)) :=
    fun k h0 hk => afs_load8_const f k k.toNat (Int.toNat_of_nonneg h0).symm (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false]
  rw [afs_load8_const f 0 0 rfl (by omega) (by omega), hL 8 (by decide) (by decide), hL 16 (by decide) (by decide),
      hL 312 (by decide) (by decide),
    hL 24 (by decide) (by decide), hL 32 (by decide) (by decide), hL 40 (by decide) (by decide), hL 48 (by decide)
        (by decide), hL 56 (by decide) (by decide), hL 64 (by decide) (by decide),
    hL 72 (by decide) (by decide), hL 80 (by decide) (by decide), hL 88 (by decide) (by decide), hL 96 (by decide)
        (by decide), hL 104 (by decide) (by decide), hL 112 (by decide) (by decide),
    hL 136 (by decide) (by decide), hL 144 (by decide) (by decide), hL 152 (by decide) (by decide), hL 296
        (by decide) (by decide), hL 328 (by decide) (by decide), hL 336 (by decide) (by decide)]
  simp only [Int.reduceToNat]
  have hult : BitVec.ult (BitVec.ofNat 64 (Slice.readLE f.data 336 8) - sWord 1)
      (BitVec.ofNat 64 (Slice.readLE f.data 328 8) - sWord 1) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; exact hexp
  simp only [afs_bne_true_of_ne hlexp, hult, Bool.true_and, ite_true, ite_self]

-- Constructive positive witness (matching s2-acc-fields in bench/alien_os/alienfs_bench.aln):
-- proves os_acc_fs_allowed_s2 is non-vacuous and returns SRes.ok (sWord 1) () on an authorized READ.
private def validAccessField (i : Nat) : Word :=
  match i with
  | 0 => sWord 1 | 1 => sWord 0 | 2 => sWord 1
  | 3 => sWord 7 | 4 => sWord 7 | 5 => sWord 3 | 6 => sWord 3
  | 7 => sWord 1 | 8 => sWord 1 | 9 => sWord 1 | 10 => sWord 1
  | 11 => sWord 1 | 12 => sWord 1 | 13 => sWord 1 | 14 => sWord 1
  | 15 => sWord 0 | 16 => sWord 1 | 17 => sWord 1 | 18 => sWord 1 | 19 => sWord 1
  | 20 => sWord 63 | 21 => sWord 4095 | 22 => sWord 63 | 23 => sWord 0 | 24 => sWord 3
  | 25 => sWord 0 | 26 => sWord 0 | 27 => sWord 0 | 28 => sWord 0
  | 29 => sWord 63 | 30 => sWord 63 | 31 => sWord 0 | 32 => sWord 0 | 33 => sWord 0
  | 34 => sWord 0 | 35 => sWord 0 | 36 => sWord 63 | 37 => sWord 3 | 38 => sWord 2
  | 39 => sWord 1 | 40 => sWord 1 | 41 => sWord 100 | 42 => sWord 0
  | _ => sWord 0

private def accessFieldWith (idx : Nat) (v : Word) (i : Nat) : Word :=
  if i == idx then v else validAccessField i

theorem afs_s2_access_positive_read_witness :
    (match os_acc_fs_allowed_s2 (packWords 43 validAccessField) with
     | SRes.ok rv () => rv == sWord 1
     | _ => false) = true := by
  decide

-- Group-2 negative witnesses: op outside cap_ops, sink outside cap_sinks, and WRITE on sealed=1 all deny (0).
theorem afs_s2_access_denies_op_sink_sealed_witnesses :
    (match os_acc_fs_allowed_s2 (packWords 43 (accessFieldWith 20 (sWord 2))) with
     | SRes.ok rv () => rv == sWord 0 | _ => false) = true ∧
    (match os_acc_fs_allowed_s2 (packWords 43 (accessFieldWith 22 (sWord 0))) with
     | SRes.ok rv () => rv == sWord 0 | _ => false) = true ∧
    (match os_acc_fs_allowed_s2 (packWords 43 (fun i =>
       if i == 26 then sWord 1 else if i == 40 then sWord 2 else validAccessField i)) with
     | SRes.ok rv () => rv == sWord 0 | _ => false) = true := by
  refine ⟨by decide, by decide, by decide⟩

-- =============================================================================
-- Section 3: aoslog_frame_verify_s2 Header & Framing Fail-Closed Proofs
-- =============================================================================

private theorem afs_s2_frame_header_denies (buf tbl : Slice) (off max_pl : Word)
    (htbl : 8192 ≤ tbl.len.toInt) (hbuf : 32 ≤ buf.len.toInt)
    (hoff0 : 0 ≤ off.toInt) (hoff1 : off.toInt ≤ buf.len.toInt - 32) (hmp : 0 ≤ max_pl.toInt)
    (hoff8 : (off + sWord 8).toInt = off.toInt + 8)
    (hoff16 : (off + sWord 16).toInt = off.toInt + 16)
    (hoff24 : (off + sWord 24).toInt = off.toInt + 24)
    (hbad :
      let hdr0 := BitVec.ofNat 64 (Slice.readLE buf.data off.toNat 8)
      let rt := (sShr hdr0 (sWord 40)) &&& (sWord 255)
      let fl := sShr hdr0 (sWord 48)
      let seq := BitVec.ofNat 64 (Slice.readLE buf.data (off + sWord 8).toNat 8)
      let sid := BitVec.ofNat 64 (Slice.readLE buf.data (off + sWord 16).toNat 8)
      let plen := BitVec.ofNat 64 (Slice.readLE buf.data (off + sWord 24).toNat 4)
      (((hdr0 &&& sWord 1099511627775) != sWord 5575495489) ||
       BitVec.slt (sWord 6) rt || BitVec.slt (sWord 3) fl ||
       (sShr (seq ||| sid) (sWord 52) != sWord 0) ||
       BitVec.slt max_pl plen || BitVec.slt ((buf.len - off) - sWord 32) plen) = true) :
    aoslog_frame_verify_s2 buf tbl off max_pl = SRes.ok (sWord (-1)) () := by
  unfold aoslog_frame_verify_s2
  have h1 : BitVec.slt tbl.len (sWord 8192) = false := afs_sWord_len_le_of_not_slt tbl 8192 (by omega) (by omega) htbl
  have h2 : BitVec.slt buf.len (sWord 32) = false := afs_sWord_len_le_of_not_slt buf 32 (by omega) (by omega) hbuf
  have h3 : BitVec.slt off (sWord 0) = false := by
    rw [afs_slt_false_iff, afs_sWord_toInt_small 0 (by omega) (by omega)]; exact hoff0
  have hsub32 : (buf.len - sWord 32).toInt = buf.len.toInt - 32 := by
    have hlt := BitVec.toInt_lt (x := buf.len); have hge := BitVec.le_toInt (x := buf.len)
    have h32s := afs_sWord_toInt_small 32 (by omega) (by omega); rw [BitVec.toInt_sub, h32s, Int.bmod_def]
    have hcast : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl; rw [hcast]; omega
  have h4 : BitVec.slt (buf.len - sWord 32) off = false := by rw [afs_slt_false_iff, hsub32]; exact hoff1
  have h5 : BitVec.slt max_pl (sWord 0) = false := by
    rw [afs_slt_false_iff, afs_sWord_toInt_small 0 (by omega) (by omega)]; exact hmp
  simp only [h1, h2, h3, h4, h5, Bool.false_or, Bool.false_eq_true, ite_false]
  have ib0 : buf.inBoundsProp off 8 := by unfold Slice.inBoundsProp; omega
  have ib8 : buf.inBoundsProp (off + sWord 8) 8 := by unfold Slice.inBoundsProp; omega
  have ib16 : buf.inBoundsProp (off + sWord 16) 8 := by unfold Slice.inBoundsProp; omega
  have ib24 : buf.inBoundsProp (off + sWord 24) 4 := by unfold Slice.inBoundsProp; omega
  rw [afs_load_some_of_inBounds 8 buf off ib0]; rw [afs_load_some_of_inBounds 8 buf (off + sWord 8) ib8]
  rw [afs_load_some_of_inBounds 8 buf (off + sWord 16) ib16]; rw [afs_load_some_of_inBounds 4 buf (off + sWord 24) ib24]
  simp only []; rw [hbad]; rfl

theorem afs_s2_frame_verify_rejects_bad_magic_or_ver (buf tbl : Slice) (off max_pl : Word)
    (htbl : 8192 ≤ tbl.len.toInt) (hbuf : 32 ≤ buf.len.toInt)
    (hoff0 : 0 ≤ off.toInt) (hoff1 : off.toInt ≤ buf.len.toInt - 32) (hmp : 0 ≤ max_pl.toInt)
    (hoff8 : (off + sWord 8).toInt = off.toInt + 8)
    (hoff16 : (off + sWord 16).toInt = off.toInt + 16)
    (hoff24 : (off + sWord 24).toInt = off.toInt + 24)
    (hbad : (BitVec.ofNat 64 (Slice.readLE buf.data off.toNat 8) &&& sWord 1099511627775) ≠ sWord 5575495489) :
    aoslog_frame_verify_s2 buf tbl off max_pl = SRes.ok (sWord (-1)) () := by
  apply afs_s2_frame_header_denies buf tbl off max_pl htbl hbuf hoff0 hoff1 hmp hoff8 hoff16 hoff24
  have hne := afs_bne_true_of_ne hbad; simp only [hne, Bool.true_or]

theorem afs_s2_frame_verify_rejects_bad_rt (buf tbl : Slice) (off max_pl : Word)
    (htbl : 8192 ≤ tbl.len.toInt) (hbuf : 32 ≤ buf.len.toInt)
    (hoff0 : 0 ≤ off.toInt) (hoff1 : off.toInt ≤ buf.len.toInt - 32) (hmp : 0 ≤ max_pl.toInt)
    (hoff8 : (off + sWord 8).toInt = off.toInt + 8)
    (hoff16 : (off + sWord 16).toInt = off.toInt + 16)
    (hoff24 : (off + sWord 24).toInt = off.toInt + 24)
    (hrt : 6 < ((sShr (BitVec.ofNat 64 (Slice.readLE buf.data off.toNat 8)) (sWord 40)) &&& sWord 255).toInt) :
    aoslog_frame_verify_s2 buf tbl off max_pl = SRes.ok (sWord (-1)) () := by
  apply afs_s2_frame_header_denies buf tbl off max_pl htbl hbuf hoff0 hoff1 hmp hoff8 hoff16 hoff24
  simp only [afs_sltT' 6 hrt, Bool.or_true, Bool.true_or]

theorem afs_s2_frame_verify_rejects_bad_flags (buf tbl : Slice) (off max_pl : Word)
    (htbl : 8192 ≤ tbl.len.toInt) (hbuf : 32 ≤ buf.len.toInt)
    (hoff0 : 0 ≤ off.toInt) (hoff1 : off.toInt ≤ buf.len.toInt - 32) (hmp : 0 ≤ max_pl.toInt)
    (hoff8 : (off + sWord 8).toInt = off.toInt + 8)
    (hoff16 : (off + sWord 16).toInt = off.toInt + 16)
    (hoff24 : (off + sWord 24).toInt = off.toInt + 24)
    (hfl : 3 < (sShr (BitVec.ofNat 64 (Slice.readLE buf.data off.toNat 8)) (sWord 48)).toInt) :
    aoslog_frame_verify_s2 buf tbl off max_pl = SRes.ok (sWord (-1)) () := by
  apply afs_s2_frame_header_denies buf tbl off max_pl htbl hbuf hoff0 hoff1 hmp hoff8 hoff16 hoff24
  simp only [afs_sltT' 3 hfl, Bool.or_true, Bool.true_or]

theorem afs_s2_frame_verify_rejects_seq_sid_over_52bit (buf tbl : Slice) (off max_pl : Word)
    (htbl : 8192 ≤ tbl.len.toInt) (hbuf : 32 ≤ buf.len.toInt)
    (hoff0 : 0 ≤ off.toInt) (hoff1 : off.toInt ≤ buf.len.toInt - 32) (hmp : 0 ≤ max_pl.toInt)
    (hoff8 : (off + sWord 8).toInt = off.toInt + 8)
    (hoff16 : (off + sWord 16).toInt = off.toInt + 16)
    (hoff24 : (off + sWord 24).toInt = off.toInt + 24)
    (h52 : sShr (BitVec.ofNat 64 (Slice.readLE buf.data (off + sWord 8).toNat 8) |||
                 BitVec.ofNat 64 (Slice.readLE buf.data (off + sWord 16).toNat 8)) (sWord 52) ≠ sWord 0) :
    aoslog_frame_verify_s2 buf tbl off max_pl = SRes.ok (sWord (-1)) () := by
  apply afs_s2_frame_header_denies buf tbl off max_pl htbl hbuf hoff0 hoff1 hmp hoff8 hoff16 hoff24
  have hne := afs_bne_true_of_ne h52; simp only [hne, Bool.or_true, Bool.true_or]

theorem afs_s2_frame_verify_rejects_plen_exceeds_max_pl (buf tbl : Slice) (off max_pl : Word)
    (htbl : 8192 ≤ tbl.len.toInt) (hbuf : 32 ≤ buf.len.toInt)
    (hoff0 : 0 ≤ off.toInt) (hoff1 : off.toInt ≤ buf.len.toInt - 32) (hmp : 0 ≤ max_pl.toInt)
    (hoff8 : (off + sWord 8).toInt = off.toInt + 8)
    (hoff16 : (off + sWord 16).toInt = off.toInt + 16)
    (hoff24 : (off + sWord 24).toInt = off.toInt + 24)
    (hpl : max_pl.toInt < (BitVec.ofNat 64 (Slice.readLE buf.data (off + sWord 24).toNat 4)).toInt) :
    aoslog_frame_verify_s2 buf tbl off max_pl = SRes.ok (sWord (-1)) () := by
  apply afs_s2_frame_header_denies buf tbl off max_pl htbl hbuf hoff0 hoff1 hmp hoff8 hoff16 hoff24
  have hlt : BitVec.slt max_pl (BitVec.ofNat 64 (Slice.readLE buf.data (off + sWord 24).toNat 4)) = true :=
    (afs_slt_iff _ _).mpr hpl
  simp only [hlt, Bool.or_true, Bool.true_or]

-- Castagnoli CRC-32C specification (poly 0x82F63B78 = 2197175160) for slice-by-8 functional witnesses.
private def castagnoliStep (k : Nat) (c : Nat) : Nat :=
  match k with
  | 0 => c
  | k' + 1 =>
    let c' := if c &&& 1 == 1 then (c >>> 1) ^^^ 2197175160 else c >>> 1
    castagnoliStep k' c'

private def castagnoli0 (i : Nat) : Nat := castagnoliStep 8 i

private def castagnoliEntry (tb idx : Nat) : Nat :=
  match tb with
  | 0 => castagnoli0 idx
  | tb' + 1 =>
    let prev := castagnoliEntry tb' idx
    (prev >>> 8) ^^^ castagnoli0 (prev &&& 255)

private def castagnoliTbl : Slice :=
  { base := sWord 0
    len := sWord 8192
    data := fun a =>
      let row := a / 32
      let col := (a % 32) / 4
      let bi := a % 4
      UInt8.ofNat (if row < 256 then ((castagnoliEntry col row) >>> (bi * 8)) &&& 255 else 0) }

private def packBytes (bs : List Nat) : Slice :=
  { base := sWord 0
    len := sWord bs.length
    data := fun a => UInt8.ofNat (bs.getD a 0) }

private def emptySlice : Slice := { base := sWord 0, len := sWord 0, data := fun _ => 0 }

private def checkRange (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => p (lo + n) && checkRange p lo n

private theorem checkRange_sound (p : Nat → Bool) (lo : Nat) :
    ∀ n i, checkRange p lo n = true → lo ≤ i → i < lo + n → p i = true
  | 0, _, _, hlo, hhi => by omega
  | n + 1, i, h, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h; by_cases heq : i = lo + n
    · subst heq; exact h.1
    · exact checkRange_sound p lo n i h.2 hlo (by omega)

-- Exhaustive 256/256 refinement of the extracted Castagnoli inner bit-loop crc32c_tbl_init_s2_loop_1.
theorem afs_s2_crc_tbl_init_inner_256 :
    ∀ i : Fin 256,
      (match crc32c_tbl_init_s2_loop_1 9 (sWord i.val) (sWord 0) emptySlice with
       | SRes.ok (Flow.next (c, k)) _ => c == sWord (castagnoli0 i.val) && k == sWord 8
       | _ => false) = true := by
  let p : Nat → Bool := fun i =>
    match crc32c_tbl_init_s2_loop_1 9 (sWord i) (sWord 0) emptySlice with
    | SRes.ok (Flow.next (c, k)) _ => c == sWord (castagnoli0 i) && k == sWord 8
    | _ => false
  have h0 : checkRange p 0 64 = true := by decide
  have h1 : checkRange p 64 64 = true := by decide
  have h2 : checkRange p 128 64 = true := by decide
  have h3 : checkRange p 192 64 = true := by decide
  intro i; by_cases c0 : i.val < 64
  · exact checkRange_sound p 0 64 i.val h0 (by omega) c0
  · by_cases c1 : i.val < 128
    · exact checkRange_sound p 64 64 i.val h1 (by omega) c1
    · by_cases c2 : i.val < 192
      · exact checkRange_sound p 128 64 i.val h2 (by omega) c2
      · exact checkRange_sound p 192 64 i.val h3 (by omega) i.isLt

-- Exact RFC 3720 / Castagnoli check value: crc32c("123456789") = 0xE3069283 (3808858755),
-- exercising BOTH the 8-byte slice-by-8 fast loop and the 1-byte tail loop.
theorem afs_s2_crc32c_rfc3720_check_value :
    (match crc32c_s2 castagnoliTbl (packBytes [49, 50, 51, 52, 53, 54, 55, 56, 57]) (sWord 0) (sWord 9) with
     | SRes.ok rv () => rv == sWord 3808858755
     | _ => false) = true := by
  decide

-- Valid 48 B AOSLOG1 COMMIT frame (plen=16, "0123456789ABCDEF", exact Castagnoli CRC 0x54194d3d),
-- 1-bit tampered payload copy, valid 36 B zero PAD frame, and non-zero PAD with valid recomputed CRC.
private def validCommitFrameBytes : List Nat :=
  [65, 79, 83, 76, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70, 61, 77, 25, 84]

private def tamperedCommitFrameBytes : List Nat :=
  [65, 79, 83, 76, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0,
   49, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70, 61, 77, 25, 84]

private def validPadFrameBytes : List Nat :=
  [65, 79, 83, 76, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
   0, 0, 0, 0, 202, 171, 114, 200]

private def nonzeroPadFrameBytes : List Nat :=
  [65, 79, 83, 76, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
   0, 1, 0, 0, 180, 57, 51, 109]

theorem afs_s2_frame_verify_valid_and_tamper_witnesses :
    (match aoslog_frame_verify_s2 (packBytes validCommitFrameBytes) castagnoliTbl (sWord 0) (sWord 64) with
     | SRes.ok rv () => rv == sWord 48 | _ => false) = true ∧
    (match aoslog_frame_verify_s2 (packBytes tamperedCommitFrameBytes) castagnoliTbl (sWord 0) (sWord 64) with
     | SRes.ok rv () => rv == sWord (-1) | _ => false) = true ∧
    (match aoslog_frame_verify_s2 (packBytes validPadFrameBytes) castagnoliTbl (sWord 0) (sWord 64) with
     | SRes.ok rv () => rv == sWord 36 | _ => false) = true ∧
    (match aoslog_frame_verify_s2 (packBytes nonzeroPadFrameBytes) castagnoliTbl (sWord 0) (sWord 64) with
     | SRes.ok rv () => rv == sWord (-1) | _ => false) = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

-- =============================================================================
-- Section 4: hot_log_append_s2 Non-Mutation, Bounds & INT64_MIN Safety Proofs
-- =============================================================================

theorem afs_s2_append_rejects_nonpow2_cap (ring src : Slice) (eoff elen : Word)
    (hlen : 64 ≤ ring.len.toInt)
    (hnp : let cap := BitVec.ofNat 64 (Slice.readLE ring.data 8 8)
           (cap &&& (cap - sWord 1)) ≠ sWord 0) :
    hot_log_append_s2 ring src eoff elen = SRes.ok (sWord (-1)) ring := by
  unfold hot_log_append_s2; dsimp only; split
  · rfl
  · rw [afs_load8_const ring 0 0 rfl (by omega) (by omega)]
    rw [afs_load8_const ring 8 8 rfl (by omega) (by omega)]; simp only []; have hne := afs_bne_true_of_ne hnp
    simp only [hne, ite_true, ite_self]

theorem afs_s2_append_rejects_neg_eoff (ring src : Slice) (eoff elen : Word)
    (hlen : 64 ≤ ring.len.toInt) (heoff : eoff.toInt < 0) :
    hot_log_append_s2 ring src eoff elen = SRes.ok (sWord (-1)) ring := by
  unfold hot_log_append_s2; have _ := hlen; simp only [afs_sltT 0 heoff, Bool.or_true, Bool.true_or, ite_true]

theorem afs_s2_append_rejects_nonpos_elen (ring src : Slice) (eoff elen : Word)
    (hlen : 64 ≤ ring.len.toInt) (helen : elen.toInt ≤ 0) :
    hot_log_append_s2 ring src eoff elen = SRes.ok (sWord (-1)) ring := by
  unfold hot_log_append_s2; have _ := hlen; have h0 := afs_sWord_toInt_small 0 (by omega) (by omega)
  have hle : BitVec.sle elen (sWord 0) = true := (afs_sle_iff _ _).mpr (by omega)
  simp only [hle, Bool.or_true, Bool.true_or, ite_true]

-- Explicit theorem sealing the INT64_MIN elen underflow case: ring is untouched and -1 is returned.
theorem afs_s2_append_rejects_int64_min_elen (ring src : Slice) (eoff : Word)
    (hlen : 64 ≤ ring.len.toInt) :
    hot_log_append_s2 ring src eoff (sWord (-9223372036854775808)) = SRes.ok (sWord (-1)) ring := by
  apply afs_s2_append_rejects_nonpos_elen ring src eoff (sWord (-9223372036854775808)) hlen
  have hmin : (sWord (-9223372036854775808)).toInt = -9223372036854775808 :=
    afs_sWord_toInt_small (-9223372036854775808) (by omega) (by omega)
  omega

theorem afs_s2_append_rejects_seq_ceiling (ring src : Slice) (eoff elen : Word)
    (hlen : 64 ≤ ring.len.toInt)
    (hseq : 4503599627370495 ≤ (BitVec.ofNat 64 (Slice.readLE ring.data 32 8)).toNat) :
    hot_log_append_s2 ring src eoff elen = SRes.ok (sWord (-1)) ring := by
  unfold hot_log_append_s2; dsimp only; split
  · rfl
  · rw [afs_load8_const ring 0 0 rfl (by omega) (by omega)]
    rw [afs_load8_const ring 8 8 rfl (by omega) (by omega)]; rw [afs_load8_const ring 32 32 rfl (by omega) (by omega)]
    simp only []; have hc : (sWord 4503599627370495).toNat = 4503599627370495 := rfl
    have hule : BitVec.ule (sWord 4503599627370495) (BitVec.ofNat 64 (Slice.readLE ring.data 32 8)) = true :=
      (afs_ule_iff _ _).mpr (by omega)
    simp only [hule, ite_true, ite_self]

-- Constructive positive witness for hot_log_append_s2 (16-byte entry into 128-byte ring):
-- proves non-vacuity and exact return value base + used + 4 + elen = 8192 + 20 = 8212.
private def validRingHdr (used cap base maxb seq : Word) (i : Nat) : Word :=
  match i with
  | 0 => used | 1 => cap | 2 => base | 3 => maxb | 4 => seq
  | _ => sWord 0

private def sampleSrcWords (i : Nat) : Word := sWord (Int.ofNat (100 + i))

theorem afs_s2_append_positive_witness :
    (match hot_log_append_s2 (packWords 24 (validRingHdr (sWord 0) (sWord 128) (sWord 8192) (sWord 65536) (sWord 0)))
             (packWords 4 sampleSrcWords) (sWord 0) (sWord 16) with
     | SRes.ok rv ring' =>
       rv == sWord 8212 &&
       Slice.load 8 ring' (sWord 0) == some (sWord 20) &&
       Slice.load 8 ring' (sWord 32) == some (sWord 1) &&
       Slice.load 4 ring' (sWord 64) == some (sWord 16) &&
       Slice.load 8 ring' (sWord 68) == some (sampleSrcWords 0) &&
       Slice.load 8 ring' (sWord 76) == some (sampleSrcWords 1)
     | _ => false) = true := by
  decide

-- Constructive full-segment (-2) and quota-exceeded (-3) witnesses on hot_log_append_s2
-- (verifying both the exact return code and unchanged ring header used/seq).
theorem afs_s2_append_full_and_quota_witnesses :
    (match hot_log_append_s2 (packWords 24 (validRingHdr (sWord 120) (sWord 128) (sWord 8192) (sWord 65536) (sWord 0)))
             (packWords 4 sampleSrcWords) (sWord 0) (sWord 16) with
     | SRes.ok rv ring' =>
       rv == sWord (-2) && Slice.load 8 ring' (sWord 0) == some (sWord 120) && Slice.load 8 ring' (sWord 32) == some (sWord 0)
     | _ => false) = true ∧
    (match hot_log_append_s2 (packWords 24 (validRingHdr (sWord 0) (sWord 128) (sWord 8192) (sWord 8319) (sWord 0)))
             (packWords 4 sampleSrcWords) (sWord 0) (sWord 16) with
     | SRes.ok rv ring' =>
       rv == sWord (-3) && Slice.load 8 ring' (sWord 0) == some (sWord 0) && Slice.load 8 ring' (sWord 32) == some (sWord 0)
     | _ => false) = true := by
  constructor <;> decide

-- =============================================================================
-- Section 5: hot_log_read_4k_s2 Bounds Safety & Exact FNV-1a Seed Preservation
-- =============================================================================

theorem afs_s2_read_rejects_bad_header (ring out : Slice) (start maxn : Word)
    (hr : 64 ≤ ring.len.toInt) (ho : 8 ≤ out.len.toInt)
    (hbad :
      let used := BitVec.ofNat 64 (Slice.readLE ring.data 0 8)
      let cap := BitVec.ofNat 64 (Slice.readLE ring.data 8 8)
      (BitVec.slt cap (sWord 8) || BitVec.slt (ring.len - sWord 64) cap || BitVec.ult cap used) = true) :
    hot_log_read_4k_s2 ring out start maxn = SRes.ok (sWord (-1)) out := by
  unfold hot_log_read_4k_s2; have h1 := afs_sWord_len_le_of_not_slt ring 64 (by omega) (by omega) hr
  have h2 := afs_sWord_len_le_of_not_slt out 8 (by omega) (by omega) ho
  simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [afs_load8_const ring 0 0 rfl (by omega) (by omega)]; rw [afs_load8_const ring 8 8 rfl (by omega) (by omega)]
  simp only []; rw [hbad]; rfl

theorem afs_s2_read_rejects_neg_start_or_maxn (ring out : Slice) (start maxn : Word)
    (hr : 64 ≤ ring.len.toInt) (ho : 8 ≤ out.len.toInt)
    (hneg : (start ||| maxn).toInt < 0) :
    hot_log_read_4k_s2 ring out start maxn = SRes.ok (sWord (-1)) out := by
  unfold hot_log_read_4k_s2; have h1 := afs_sWord_len_le_of_not_slt ring 64 (by omega) (by omega) hr
  have h2 := afs_sWord_len_le_of_not_slt out 8 (by omega) (by omega) ho
  simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [afs_load8_const ring 0 0 rfl (by omega) (by omega)]; rw [afs_load8_const ring 8 8 rfl (by omega) (by omega)]
  simp only []; split
  · rfl
  · have h0 := afs_sWord_toInt_small 0 (by omega) (by omega)
    have hlt : BitVec.slt (start ||| maxn) (sWord 0) = true := (afs_slt_iff _ _).mpr (by omega)
    simp only [hlt, Bool.true_or, ite_true]

-- Constructive positive witness: zero-byte read writes exact FNV-1a offset basis and returns 0.
theorem afs_s2_read_zero_writes_fnv1a_seed_witness :
    (match hot_log_read_4k_s2
             (packWords 24 (validRingHdr (sWord 32) (sWord 128) (sWord 0) (sWord 65536) (sWord 1)))
             (packWords 18 (fun _ => sWord 0)) (sWord 32) (sWord 64) with
     | SRes.ok rv out' =>
       rv == sWord 0 && Slice.load 8 out' (sWord 0) == some (sWord (-3750763034362895579))
     | _ => false) = true := by
  decide

-- Constructive nonzero read witness: 12-byte read across BOTH the 8-byte word loop and 4-byte tail loop,
-- verifying return count 12, exact copied payload bytes in out'[8..20], and exact FNV-1a digest in out'[0..8].
private def sampleReadRing (i : Nat) : Word :=
  match i with
  | 0 => sWord 12 | 1 => sWord 128 | 2 => sWord 0 | 3 => sWord 65536 | 4 => sWord 1
  | 8 => sWord 578437695752307201
  | 9 => sWord 1145258561
  | _ => sWord 0

theorem afs_s2_read_nonzero_payload_and_digest_witness :
    (match hot_log_read_4k_s2 (packWords 24 sampleReadRing) (packWords 18 (fun _ => sWord 0)) (sWord 0) (sWord 12) with
     | SRes.ok rv out' =>
       rv == sWord 12 &&
       Slice.load 8 out' (sWord 0) == some (sWord (-5450805044113350688)) &&
       Slice.load 8 out' (sWord 8) == some (sWord 578437695752307201) &&
       Slice.load 4 out' (sWord 16) == some (sWord 1145258561)
     | _ => false) = true := by
  decide

-- =============================================================================
-- Section 6: cow_snapshot_pin_s2 Zero-CID, Stale-Gen, Quota & Positive Pin Proofs
-- =============================================================================

theorem afs_s2_snap_pin_rejects_zero_root_cid (tbl src : Slice) (roff gen : Word)
    (htbl : 64 ≤ tbl.len.toInt)
    (hcnt : let cnt := BitVec.ofNat 64 (Slice.readLE tbl.data 0 8)
            let maxs := BitVec.ofNat 64 (Slice.readLE tbl.data 8 8)
            let cur := BitVec.ofNat 64 (Slice.readLE tbl.data 16 8)
            let nid := BitVec.ofNat 64 (Slice.readLE tbl.data 24 8)
            (BitVec.slt maxs (sWord 1) || BitVec.slt (sSar (tbl.len - sWord 64) (sWord 6)) maxs ||
             BitVec.ult maxs cnt || BitVec.ult (sWord 4503599627370493) (nid - sWord 1) ||
             BitVec.ult (sWord 4503599627370494) (cur - sWord 1)) = false)
    (hsrc : (BitVec.slt roff (sWord 0) || BitVec.slt src.len (sWord 32) || BitVec.slt (src.len - sWord 32) roff) = false)
    (ib0 : src.inBoundsProp roff 8) (ib8 : src.inBoundsProp (roff + sWord 8) 8)
    (ib16 : src.inBoundsProp (roff + sWord 16) 8) (ib24 : src.inBoundsProp (roff + sWord 24) 8)
    (hzero : ((BitVec.ofNat 64 (Slice.readLE src.data roff.toNat 8) |||
               BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 8).toNat 8)) |||
              (BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 16).toNat 8) |||
               BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 24).toNat 8))) = sWord 0) :
    cow_snapshot_pin_s2 tbl src roff gen = SRes.ok (sWord (-1)) tbl := by
  have _ := hcnt; have _ := ib0; have _ := ib8; have _ := ib16; have _ := ib24; have hb := afs_snap_hb src roff hsrc
  unfold cow_snapshot_pin_s2; simp only [Bool.or_eq_false_iff] at hsrc
  simp only [afs_sWord_len_le_of_not_slt tbl 64 (by omega) (by omega) htbl, hsrc.1.1, hsrc.1.2, hsrc.2, Bool.false_or,
    Bool.false_eq_true, ite_false]
  rw [afs_snap_fl0 src roff hb, afs_snap_flk src roff hb 8 8 rfl (by omega),
      afs_snap_flk src roff hb 16 16 rfl (by omega),
    afs_snap_flk src roff hb 24 24 rfl (by omega)]; dsimp only
  simp only [hzero, beq_self_eq_true, ite_true]

theorem afs_s2_snap_pin_rejects_stale_gen (tbl src : Slice) (roff gen : Word)
    (htbl : 64 ≤ tbl.len.toInt)
    (hcnt : let cnt := BitVec.ofNat 64 (Slice.readLE tbl.data 0 8)
            let maxs := BitVec.ofNat 64 (Slice.readLE tbl.data 8 8)
            let cur := BitVec.ofNat 64 (Slice.readLE tbl.data 16 8)
            let nid := BitVec.ofNat 64 (Slice.readLE tbl.data 24 8)
            (BitVec.slt maxs (sWord 1) || BitVec.slt (sSar (tbl.len - sWord 64) (sWord 6)) maxs ||
             BitVec.ult maxs cnt || BitVec.ult (sWord 4503599627370493) (nid - sWord 1) ||
             BitVec.ult (sWord 4503599627370494) (cur - sWord 1)) = false)
    (hsrc : (BitVec.slt roff (sWord 0) || BitVec.slt src.len (sWord 32) || BitVec.slt (src.len - sWord 32) roff) = false)
    (ib0 : src.inBoundsProp roff 8) (ib8 : src.inBoundsProp (roff + sWord 8) 8)
    (ib16 : src.inBoundsProp (roff + sWord 16) 8) (ib24 : src.inBoundsProp (roff + sWord 24) 8)
    (hnz : ((BitVec.ofNat 64 (Slice.readLE src.data roff.toNat 8) |||
             BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 8).toNat 8)) |||
            (BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 16).toNat 8) |||
             BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 24).toNat 8))) ≠ sWord 0)
    (hstale : gen ≠ BitVec.ofNat 64 (Slice.readLE tbl.data 16 8)) :
    cow_snapshot_pin_s2 tbl src roff gen = SRes.ok (sWord (-2)) tbl := by
  have _ := ib0; have _ := ib8; have _ := ib16; have _ := ib24; have hb := afs_snap_hb src roff hsrc
  unfold cow_snapshot_pin_s2; simp only [Bool.or_eq_false_iff] at hsrc hcnt
  simp only [afs_sWord_len_le_of_not_slt tbl 64 (by omega) (by omega) htbl, hsrc.1.1, hsrc.1.2, hsrc.2, Bool.false_or,
    Bool.false_eq_true, ite_false]
  rw [afs_snap_fl0 src roff hb, afs_snap_flk src roff hb 8 8 rfl (by omega),
      afs_snap_flk src roff hb 16 16 rfl (by omega),
    afs_snap_flk src roff hb 24 24 rfl (by omega)]; dsimp only
  simp only [beq_iff_eq, hnz, ite_false]
  rw [afs_load8_const tbl 16 16 rfl (by omega) (by omega), afs_load8_const tbl 24 24 rfl (by omega) (by omega),
    afs_load8_const tbl 8 8 rfl (by omega) (by omega), afs_load8_const tbl 0 0 rfl (by omega) (by omega)]; dsimp only
  simp only [afs_snap_cur0 _ hcnt.2, afs_snap_nid0 _ hcnt.1.2, bne_self_eq_false, hcnt.1.1.1.1, hcnt.1.1.1.2,
      hcnt.1.1.2,
    Bool.false_or, Bool.false_eq_true, ite_false]
  rw [afs_bne_true_of_ne hstale]; rfl

theorem afs_s2_snap_pin_rejects_quota_full (tbl src : Slice) (roff gen : Word)
    (htbl : 64 ≤ tbl.len.toInt)
    (hcnt : let cnt := BitVec.ofNat 64 (Slice.readLE tbl.data 0 8)
            let maxs := BitVec.ofNat 64 (Slice.readLE tbl.data 8 8)
            let cur := BitVec.ofNat 64 (Slice.readLE tbl.data 16 8)
            let nid := BitVec.ofNat 64 (Slice.readLE tbl.data 24 8)
            (BitVec.slt maxs (sWord 1) || BitVec.slt (sSar (tbl.len - sWord 64) (sWord 6)) maxs ||
             BitVec.ult maxs cnt || BitVec.ult (sWord 4503599627370493) (nid - sWord 1) ||
             BitVec.ult (sWord 4503599627370494) (cur - sWord 1)) = false)
    (hsrc : (BitVec.slt roff (sWord 0) || BitVec.slt src.len (sWord 32) || BitVec.slt (src.len - sWord 32) roff) = false)
    (ib0 : src.inBoundsProp roff 8) (ib8 : src.inBoundsProp (roff + sWord 8) 8)
    (ib16 : src.inBoundsProp (roff + sWord 16) 8) (ib24 : src.inBoundsProp (roff + sWord 24) 8)
    (hnz : ((BitVec.ofNat 64 (Slice.readLE src.data roff.toNat 8) |||
             BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 8).toNat 8)) |||
            (BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 16).toNat 8) |||
             BitVec.ofNat 64 (Slice.readLE src.data (roff + sWord 24).toNat 8))) ≠ sWord 0)
    (hgen : gen = BitVec.ofNat 64 (Slice.readLE tbl.data 16 8))
    (hfull : (BitVec.ofNat 64 (Slice.readLE tbl.data 8 8)).toInt ≤ (BitVec.ofNat 64 (Slice.readLE tbl.data 0 8)).toInt) :
    cow_snapshot_pin_s2 tbl src roff gen = SRes.ok (sWord (-3)) tbl := by
  have _ := ib0; have _ := ib8; have _ := ib16; have _ := ib24; have hb := afs_snap_hb src roff hsrc
  unfold cow_snapshot_pin_s2; simp only [Bool.or_eq_false_iff] at hsrc hcnt
  simp only [afs_sWord_len_le_of_not_slt tbl 64 (by omega) (by omega) htbl, hsrc.1.1, hsrc.1.2, hsrc.2, Bool.false_or,
    Bool.false_eq_true, ite_false]
  rw [afs_snap_fl0 src roff hb, afs_snap_flk src roff hb 8 8 rfl (by omega),
      afs_snap_flk src roff hb 16 16 rfl (by omega),
    afs_snap_flk src roff hb 24 24 rfl (by omega)]; dsimp only
  simp only [beq_iff_eq, hnz, ite_false]
  rw [afs_load8_const tbl 16 16 rfl (by omega) (by omega), afs_load8_const tbl 24 24 rfl (by omega) (by omega),
    afs_load8_const tbl 8 8 rfl (by omega) (by omega), afs_load8_const tbl 0 0 rfl (by omega) (by omega)]; dsimp only
  simp only [afs_snap_cur0 _ hcnt.2, afs_snap_nid0 _ hcnt.1.2, bne_self_eq_false, hcnt.1.1.1.1, hcnt.1.1.1.2,
      hcnt.1.1.2,
    Bool.false_or, Bool.false_eq_true, ite_false, hgen]
  rw [afs_ite_pos ((afs_sle_iff _ _).mpr hfull)]

-- Constructive positive witness for cow_snapshot_pin_s2: verifies return nid=1, slot 1 contents,
-- cnt 0->1, and nid 1->2.
private def validSnapTbl (cnt maxs cur nid : Word) (i : Nat) : Word :=
  match i with
  | 0 => cnt | 1 => maxs | 2 => cur | 3 => nid
  | _ => sWord 0

private def sampleCidWords (i : Nat) : Word :=
  match i with
  | 0 => sWord 11 | 1 => sWord 22 | 2 => sWord 33 | 3 => sWord 44
  | _ => sWord 0

theorem afs_s2_snap_pin_positive_witness :
    (match cow_snapshot_pin_s2 (packWords 24 (validSnapTbl (sWord 0) (sWord 2) (sWord 5) (sWord 1)))
             (packWords 4 sampleCidWords) (sWord 0) (sWord 5) with
     | SRes.ok rv tbl' =>
       rv == sWord 1 &&
       Slice.load 8 tbl' (sWord 0) == some (sWord 1) &&
       Slice.load 8 tbl' (sWord 24) == some (sWord 2) &&
       Slice.load 8 tbl' (sWord 64) == some (sWord 1) &&
       Slice.load 8 tbl' (sWord 72) == some (sWord 5) &&
       Slice.load 8 tbl' (sWord 80) == some (sWord 11) &&
       Slice.load 8 tbl' (sWord 88) == some (sWord 22) &&
       Slice.load 8 tbl' (sWord 96) == some (sWord 33) &&
       Slice.load 8 tbl' (sWord 104) == some (sWord 44) &&
       Slice.load 8 tbl' (sWord 112) == some (sWord 1)
     | _ => false) = true := by
  decide

-- =============================================================================
-- Section 7: 100% Public Theorem Axiom Audit (propext / Classical.choice / Quot.sound only)
-- =============================================================================

#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_rejects_short
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_crc_init_rejects_short
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_crc_rejects_short_tbl
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_crc_rejects_neg_off_or_len
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_frame_verify_rejects_short_or_neg
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_append_rejects_short_ring
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_read_rejects_short
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_snap_pin_rejects_short_tbl
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_denies_inactive
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_denies_erased
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_denies_dead_anc
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_denies_boot_mismatch
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_denies_owner_mismatch
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_denies_space_mismatch
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_denies_expired_lease
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_positive_read_witness
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_access_denies_op_sink_sealed_witnesses
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_frame_verify_rejects_bad_magic_or_ver
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_frame_verify_rejects_bad_rt
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_frame_verify_rejects_bad_flags
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_frame_verify_rejects_seq_sid_over_52bit
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_frame_verify_rejects_plen_exceeds_max_pl
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_crc_tbl_init_inner_256
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_crc32c_rfc3720_check_value
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_frame_verify_valid_and_tamper_witnesses
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_append_rejects_nonpow2_cap
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_append_rejects_neg_eoff
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_append_rejects_nonpos_elen
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_append_rejects_int64_min_elen
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_append_rejects_seq_ceiling
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_append_positive_witness
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_append_full_and_quota_witnesses
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_read_rejects_bad_header
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_read_rejects_neg_start_or_maxn
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_read_zero_writes_fnv1a_seed_witness
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_read_nonzero_payload_and_digest_witness
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_snap_pin_rejects_zero_root_cid
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_snap_pin_rejects_stale_gen
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_snap_pin_rejects_quota_full
#print axioms AlienOS.AlienFsS2Proofs.afs_s2_snap_pin_positive_witness

end AlienOS.AlienFsS2Proofs
