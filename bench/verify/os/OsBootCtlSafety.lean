-- @alien-proof: extracted
/-
  OsBootCtlSafety: universal & multi-step inductive Lean 4 safety proofs for the AlienOS Boot Control
  (lib/os/boot_ctl.aln) A/B dual-mirror steering, trial countdown, bcb_write_frozen preservation,
  monotonic sequence advance, and anchor-copy exclusion state machine.
  Proved directly over the mechanically extracted kernel OsBootSmExtracted (generated from
  lib/os/boot_sm.aln by build/alien-lean).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsBootSmExtracted

open AlienPrelude
open OsBootSmExtracted

namespace OsBootCtlSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

def SM_MAX_ID : Int := 4503599627370495

private theorem aFxWrap_of_inFix61 {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h; unfold aFxWrap aFxModVal aFxHalf; dsimp only
  by_cases hge : 0 <= n
  . have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]; split <;> omega
  . have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 = n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [<- h1]; exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]; split <;> omega

private theorem aFxAddInt_eq {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hs : inFix61 (a + b)) :
    aFxAddInt a b = a + b := by
  unfold aFxAddInt; rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hs]

private theorem aFxSubInt_eq {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hd : inFix61 (a - b)) :
    aFxSubInt a b = a - b := by
  unfold aFxSubInt; rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hd]

-- 1. Dual-mirror steering: both invalid => 0 (recovery).
theorem ctl_mirror_both_invalid (sa sb eqb : Int)
    (hsa : 0 <= sa /\ sa <= SM_MAX_ID) (hsb : 0 <= sb /\ sb <= SM_MAX_ID) (he : 0 <= eqb /\ eqb <= 1) :
    os_boot_sm_sm_ctl_mirror_winner_typed 0 sa 0 sb eqb = 0 := by
  unfold os_boot_sm_sm_ctl_mirror_winner_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hsa.1, hsa.2, hsb.1, hsb.2, he.1, he.2]

-- 2. Mirror A only valid => selects Mirror A (1).
theorem ctl_mirror_only_a_valid (sa sb eqb : Int)
    (hsa : 0 <= sa /\ sa <= SM_MAX_ID) (hsb : 0 <= sb /\ sb <= SM_MAX_ID) (he : 0 <= eqb /\ eqb <= 1) :
    os_boot_sm_sm_ctl_mirror_winner_typed 1 sa 0 sb eqb = 1 := by
  unfold os_boot_sm_sm_ctl_mirror_winner_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hsa.1, hsa.2, hsb.1, hsb.2, he.1, he.2]

-- 3. Mirror B only valid => failover selects Mirror B (2).
theorem ctl_mirror_only_b_valid (sa sb eqb : Int)
    (hsa : 0 <= sa /\ sa <= SM_MAX_ID) (hsb : 0 <= sb /\ sb <= SM_MAX_ID) (he : 0 <= eqb /\ eqb <= 1) :
    os_boot_sm_sm_ctl_mirror_winner_typed 0 sa 1 sb eqb = 2 := by
  unfold os_boot_sm_sm_ctl_mirror_winner_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hsa.1, hsa.2, hsb.1, hsb.2, he.1, he.2]

-- 4. Both valid with strictly newer Mirror A => selects Mirror A (1).
theorem ctl_mirror_higher_a_wins (sa sb eqb : Int)
    (hsa : 0 <= sa /\ sa <= SM_MAX_ID) (hsb : 0 <= sb /\ sb <= SM_MAX_ID)
    (he : 0 <= eqb /\ eqb <= 1) (hgt : sa > sb) :
    os_boot_sm_sm_ctl_mirror_winner_typed 1 sa 1 sb eqb = 1 := by
  unfold os_boot_sm_sm_ctl_mirror_winner_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hsa.1, hsa.2, hsb.1, hsb.2, he.1, he.2, show sa > sb from hgt]

-- 5. Both valid with strictly newer Mirror B => selects Mirror B (2).
theorem ctl_mirror_higher_b_wins (sa sb eqb : Int)
    (hsa : 0 <= sa /\ sa <= SM_MAX_ID) (hsb : 0 <= sb /\ sb <= SM_MAX_ID)
    (he : 0 <= eqb /\ eqb <= 1) (hgt : sb > sa) :
    os_boot_sm_sm_ctl_mirror_winner_typed 1 sa 1 sb eqb = 2 := by
  unfold os_boot_sm_sm_ctl_mirror_winner_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have hng : ¬ (sa > sb) := by omega
  simp [hsa.1, hsa.2, hsb.1, hsb.2, he.1, he.2, hng, show sb > sa from hgt]

-- 6. Equal bcb_seq with differing bytes => conflict (-1 -> BCB-RESET).
theorem ctl_mirror_equal_seq_conflict (s : Int) (hs : 0 <= s /\ s <= SM_MAX_ID) :
    os_boot_sm_sm_ctl_mirror_winner_typed 1 s 1 s 0 = -1 := by
  unfold os_boot_sm_sm_ctl_mirror_winner_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hs.1, hs.2]

-- 7. Equal bcb_seq with identical bytes => deterministic Mirror A (1).
theorem ctl_mirror_equal_seq_match (s : Int) (hs : 0 <= s /\ s <= SM_MAX_ID) :
    os_boot_sm_sm_ctl_mirror_winner_typed 1 s 1 s 1 = 1 := by
  unfold os_boot_sm_sm_ctl_mirror_winner_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hs.1, hs.2]

-- 8. bcb_write_frozen = 1 preserves slot state identically for every valid tuple.
theorem ctl_frozen_preserves_state (st tr : Int) (hst : 0 <= st /\ st <= 3) (htr : 0 <= tr /\ tr <= 7) :
    os_boot_sm_sm_ctl_trial_next_state_typed st tr 1 = st := by
  unfold os_boot_sm_sm_ctl_trial_next_state_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [show 0 <= st from hst.1, show st <= 3 from hst.2, show 0 <= tr from htr.1, show tr <= 7 from htr.2]

-- 9. bcb_write_frozen = 1 preserves tries identically for every valid tuple.
theorem ctl_frozen_preserves_tries (st tr : Int) (hst : 0 <= st /\ st <= 3) (htr : 0 <= tr /\ tr <= 7) :
    os_boot_sm_sm_ctl_trial_next_tries_typed st tr 1 = tr := by
  unfold os_boot_sm_sm_ctl_trial_next_tries_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [show 0 <= st from hst.1, show st <= 3 from hst.2, show 0 <= tr from htr.1, show tr <= 7 from htr.2]

-- 10. Unfrozen PENDING slot on its final try (tr = 1) publishes PENDING (1) with tr = 0 (allowing C2 on final attempt!).
theorem ctl_pending_final_try_stays_pending_zero :
    os_boot_sm_sm_ctl_trial_next_state_typed 1 1 0 = 1 /\
    os_boot_sm_sm_ctl_trial_next_tries_typed 1 1 0 = 0 := by
  constructor
  . unfold os_boot_sm_sm_ctl_trial_next_state_typed
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    simp
  . unfold os_boot_sm_sm_ctl_trial_next_tries_typed
    rw [aFxSubInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    simp

-- 11. Unfrozen exhausted PENDING slot (tr = 0) retires strictly to BAD (3) with 0 tries on next boot.
theorem ctl_pending_exhausted_retires_bad :
    os_boot_sm_sm_ctl_trial_next_state_typed 1 0 0 = 3 /\
    os_boot_sm_sm_ctl_trial_next_tries_typed 1 0 0 = 0 := by
  constructor
  . unfold os_boot_sm_sm_ctl_trial_next_state_typed
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    simp
  . unfold os_boot_sm_sm_ctl_trial_next_tries_typed
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    simp

-- 12. Unfrozen PENDING slot with tr >= 1 stays PENDING (1) and strictly decrements tries by 1.
theorem ctl_pending_step_decrements (tr : Int) (htr : 1 <= tr /\ tr <= 7) :
    os_boot_sm_sm_ctl_trial_next_state_typed 1 tr 0 = 1 /\
    os_boot_sm_sm_ctl_trial_next_tries_typed 1 tr 0 = tr - 1 := by
  constructor
  . unfold os_boot_sm_sm_ctl_trial_next_state_typed
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    have h1 : 0 <= tr := by omega
    have h2 : tr <= 7 := by omega
    have h3 : tr ≠ 0 := by omega
    simp [h1, h2, h3]
  . unfold os_boot_sm_sm_ctl_trial_next_tries_typed
    rw [aFxSubInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    have h1 : 0 <= tr := by omega
    have h2 : tr <= 7 := by omega
    have h3 : 1 <= tr := by omega
    simp [h1, h2, h3]

-- 13. Multi-step induction: k unfrozen trial decrements reach PENDING(0), and the (k+1)-th step retires to BAD(3)!
def ctlTrialIter : Nat -> Int -> Int -> Int × Int
  | 0, st, tr => (st, tr)
  | n + 1, st, tr =>
      ctlTrialIter n (os_boot_sm_sm_ctl_trial_next_state_typed st tr 0)
                     (os_boot_sm_sm_ctl_trial_next_tries_typed st tr 0)

theorem ctl_trial_terminates_bad : ∀ (k : Nat), k <= 7 ->
    ctlTrialIter (k + 1) 1 (k : Int) = (3, 0) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [ctlTrialIter]
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0]
      have h := ctl_pending_exhausted_retires_bad
      rw [h.1, h.2]
  | succ m ih =>
      intro hhi
      simp only [ctlTrialIter]
      have htr : 1 <= ((m + 1 : Nat) : Int) /\ ((m + 1 : Nat) : Int) <= 7 := by omega
      have hstep := ctl_pending_step_decrements ((m + 1 : Nat) : Int) htr
      rw [hstep.1, hstep.2]
      have heq : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
      rw [heq]
      exact ih (by omega)

-- 13. Unfrozen sequence advance is strictly monotonic below SM_MAX_ID and refuses overflow at SM_MAX_ID.
theorem ctl_seq_strict_monotone (seq : Int) (h : 1 <= seq /\ seq < SM_MAX_ID) :
    os_boot_sm_sm_ctl_seq_next_typed seq 0 = seq + 1 /\
    os_boot_sm_sm_ctl_seq_next_typed seq 0 > seq := by
  have heq : os_boot_sm_sm_ctl_seq_next_typed seq 0 = seq + 1 := by
    unfold os_boot_sm_sm_ctl_seq_next_typed SM_MAX_ID at *
    rw [aFxAddInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    have h1 : 1 <= seq := by omega
    have h2 : seq <= 4503599627370495 := by omega
    have h3 : seq < 4503599627370495 := by omega
    simp [h1, h2, h3]
  rw [heq]
  omega

theorem ctl_seq_overflow_refused :
    os_boot_sm_sm_ctl_seq_next_typed SM_MAX_ID 0 = -1 := by
  unfold os_boot_sm_sm_ctl_seq_next_typed SM_MAX_ID
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ctl_seq_frozen_preserved (seq : Int) (h : 1 <= seq /\ seq <= SM_MAX_ID) :
    os_boot_sm_sm_ctl_seq_next_typed seq 1 = seq := by
  unfold os_boot_sm_sm_ctl_seq_next_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [show 1 <= seq from h.1, show seq <= 4503599627370495 from h.2]

-- 15. Section 7.4 R0 anchor-copy repair exclusion: R0 writes ONLY FREE (0) copies, NEVER MATCH (1) or RESERVED (2).
theorem ctl_anchor_copy_free_allowed :
    os_boot_sm_sm_ctl_anchor_copy_safe_typed 0 = 1 := by
  unfold os_boot_sm_sm_ctl_anchor_copy_safe_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ctl_anchor_copy_never_clobbers_match :
    os_boot_sm_sm_ctl_anchor_copy_safe_typed 1 = 0 := by
  unfold os_boot_sm_sm_ctl_anchor_copy_safe_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ctl_anchor_copy_never_clobbers_reserved :
    os_boot_sm_sm_ctl_anchor_copy_safe_typed 2 = 0 := by
  unfold os_boot_sm_sm_ctl_anchor_copy_safe_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

#print axioms ctl_mirror_both_invalid
#print axioms ctl_mirror_only_a_valid
#print axioms ctl_mirror_only_b_valid
#print axioms ctl_mirror_higher_a_wins
#print axioms ctl_mirror_higher_b_wins
#print axioms ctl_mirror_equal_seq_conflict
#print axioms ctl_mirror_equal_seq_match
#print axioms ctl_frozen_preserves_state
#print axioms ctl_frozen_preserves_tries
#print axioms ctl_pending_final_try_stays_pending_zero
#print axioms ctl_pending_exhausted_retires_bad
#print axioms ctl_pending_step_decrements
#print axioms ctl_trial_terminates_bad
#print axioms ctl_seq_strict_monotone
#print axioms ctl_seq_overflow_refused
#print axioms ctl_seq_frozen_preserved
#print axioms ctl_anchor_copy_free_allowed
#print axioms ctl_anchor_copy_never_clobbers_match
#print axioms ctl_anchor_copy_never_clobbers_reserved

end OsBootCtlSafety
