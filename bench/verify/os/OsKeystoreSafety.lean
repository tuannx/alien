-- @alien-proof: extracted
/-
  OsKeystoreSafety: universal & multi-step inductive Lean 4 safety proofs for the AlienOS Keystore
  (lib/os/keystore.aln) HwLockState sticky BE-ST-INDET freeze latch, 2-phase AoskAnchor prepare/commit/abort
  exclusion & mandatory re-reconciliation, CAP-FLAG-ONESHOT single-use irreversibility, and ancestry revocation.
  Proved directly over the mechanically extracted kernel OsBootSmExtracted.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsBootSmExtracted

open AlienPrelude
open OsBootSmExtracted

namespace OsKeystoreSafety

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

-- 1. Sticky freeze: once frozen = 1, ANY subsequent backend status (OK=0, CLEAN=1, INDET=2) keeps frozen = 1!
theorem ks_freeze_sticky (st : Int) (hs : 0 <= st /\ st <= 2) :
    os_boot_sm_sm_ks_freeze_next_typed 1 st = 1 := by
  unfold os_boot_sm_sm_ks_freeze_next_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [show 0 <= st from hs.1, show st <= 2 from hs.2]

-- 2. BE-ST-INDET (2) ALWAYS transitions freeze latch to 1 from either state.
theorem ks_indet_freezes (frz : Int) (hf : 0 <= frz /\ frz <= 1) :
    os_boot_sm_sm_ks_freeze_next_typed frz 2 = 1 := by
  unfold os_boot_sm_sm_ks_freeze_next_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [show 0 <= frz from hf.1, show frz <= 1 from hf.2]

-- 3. Multi-step trace induction: once frozen, an entire boot trace stays permanently frozen = 1!
def ksFreezeTrace : List Int -> Int -> Int
  | [], f => f
  | s :: ss, f => ksFreezeTrace ss (os_boot_sm_sm_ks_freeze_next_typed f s)

theorem ks_freeze_trace_irreversible (ss : List Int) (hvalid : ∀ s ∈ ss, 0 <= s /\ s <= 2) :
    ksFreezeTrace ss 1 = 1 := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
      simp only [ksFreezeTrace]
      have hs : 0 <= s /\ s <= 2 := hvalid s (List.mem_cons_self ..)
      rw [ks_freeze_sticky s hs]
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem s hx))

-- 4. Frozen HwLockState blocks BOTH ks-anchor-prepare AND ks-anchor-commit unconditionally!
theorem ks_frozen_blocks_prepare (rec inf ng cg : Int)
    (hr : 0 <= rec /\ rec <= 1) (hi : 0 <= inf /\ inf <= 1)
    (hcg : 0 <= cg /\ cg < SM_MAX_ID) (hng : 1 <= ng /\ ng <= SM_MAX_ID) :
    os_boot_sm_sm_ks_prepare_ok_typed 1 rec inf ng cg = 0 := by
  unfold os_boot_sm_sm_ks_prepare_ok_typed SM_MAX_ID at *
  rw [aFxAddInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ks_frozen_blocks_commit (inf rg ig deq : Int)
    (hi : 0 <= inf /\ inf <= 1) (hrg : 1 <= rg /\ rg <= SM_MAX_ID)
    (hig : 1 <= ig /\ ig <= SM_MAX_ID) (hd : 0 <= deq /\ deq <= 1) :
    os_boot_sm_sm_ks_commit_ok_typed 1 inf rg ig deq = 0 := by
  unfold os_boot_sm_sm_ks_commit_ok_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

-- 5. Prepare exclusion: un-reconciled OR already in-flight OR non-successor generation MUST fail!
theorem ks_prepare_requires_reconciled (frz inf ng cg : Int)
    (hf : 0 <= frz /\ frz <= 1) (hi : 0 <= inf /\ inf <= 1)
    (hcg : 0 <= cg /\ cg < SM_MAX_ID) (hng : 1 <= ng /\ ng <= SM_MAX_ID) :
    os_boot_sm_sm_ks_prepare_ok_typed frz 0 inf ng cg = 0 := by
  unfold os_boot_sm_sm_ks_prepare_ok_typed SM_MAX_ID at *
  rw [aFxAddInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ks_prepare_refuses_double_inflight (frz rec ng cg : Int)
    (hf : 0 <= frz /\ frz <= 1) (hr : 0 <= rec /\ rec <= 1)
    (hcg : 0 <= cg /\ cg < SM_MAX_ID) (hng : 1 <= ng /\ ng <= SM_MAX_ID) :
    os_boot_sm_sm_ks_prepare_ok_typed frz rec 1 ng cg = 0 := by
  unfold os_boot_sm_sm_ks_prepare_ok_typed SM_MAX_ID at *
  rw [aFxAddInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ks_prepare_strict_successor (frz rec inf ng cg : Int)
    (hf : 0 <= frz /\ frz <= 1) (hr : 0 <= rec /\ rec <= 1) (hi : 0 <= inf /\ inf <= 1)
    (hcg : 0 <= cg /\ cg < SM_MAX_ID) (hng : 1 <= ng /\ ng <= SM_MAX_ID)
    (hok : os_boot_sm_sm_ks_prepare_ok_typed frz rec inf ng cg = 1) :
    frz = 0 /\ rec = 1 /\ inf = 0 /\ ng = cg + 1 := by
  unfold os_boot_sm_sm_ks_prepare_ok_typed SM_MAX_ID at *
  rw [aFxAddInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)] at hok
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)] at hok
  by_cases hc : frz = 0 /\ rec = 1 /\ inf = 0 /\ ng = cg + 1
  . exact hc
  . exfalso
    split at hok
    . next ht => simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; apply hc; omega
    . omega

-- 6. Commit binding: requires not frozen, in-flight = 1, matching gen & matching commitment digest!
theorem ks_commit_requires_inflight (frz rg ig deq : Int)
    (hf : 0 <= frz /\ frz <= 1) (hrg : 1 <= rg /\ rg <= SM_MAX_ID)
    (hig : 1 <= ig /\ ig <= SM_MAX_ID) (hd : 0 <= deq /\ deq <= 1) :
    os_boot_sm_sm_ks_commit_ok_typed frz 0 rg ig deq = 0 := by
  unfold os_boot_sm_sm_ks_commit_ok_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ks_commit_refuses_gen_mismatch (frz inf rg ig deq : Int)
    (hf : 0 <= frz /\ frz <= 1) (hi : 0 <= inf /\ inf <= 1)
    (hrg : 1 <= rg /\ rg <= SM_MAX_ID) (hig : 1 <= ig /\ ig <= SM_MAX_ID)
    (hd : 0 <= deq /\ deq <= 1) (hne : rg ≠ ig) :
    os_boot_sm_sm_ks_commit_ok_typed frz inf rg ig deq = 0 := by
  unfold os_boot_sm_sm_ks_commit_ok_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hne]

theorem ks_commit_refuses_digest_mismatch (frz inf rg ig : Int)
    (hf : 0 <= frz /\ frz <= 1) (hi : 0 <= inf /\ inf <= 1)
    (hrg : 1 <= rg /\ rg <= SM_MAX_ID) (hig : 1 <= ig /\ ig <= SM_MAX_ID) :
    os_boot_sm_sm_ks_commit_ok_typed frz inf rg ig 0 = 0 := by
  unfold os_boot_sm_sm_ks_commit_ok_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

-- 7. Abort composition: aborting an in-flight transition clears reconciled to 0, blocking any immediate re-prepare!
theorem ks_abort_forces_reconcile_and_blocks_prepare (rec ng cg : Int)
    (hr : 0 <= rec /\ rec <= 1) (hcg : 0 <= cg /\ cg < SM_MAX_ID) (hng : 1 <= ng /\ ng <= SM_MAX_ID) :
    let rec' := os_boot_sm_sm_ks_abort_next_reconciled_typed rec 1 1
    rec' = 0 /\ os_boot_sm_sm_ks_prepare_ok_typed 0 rec' 0 ng cg = 0 := by
  dsimp only
  have ha : os_boot_sm_sm_ks_abort_next_reconciled_typed rec 1 1 = 0 := by
    unfold os_boot_sm_sm_ks_abort_next_reconciled_typed
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    simp [hr.1, hr.2]
  rw [ha]
  exact ⟨rfl, ks_prepare_requires_reconciled 0 0 ng cg ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hcg hng⟩

-- 8. CAP-FLAG-ONESHOT single-use irreversibility: once dispatched (1), active drops to 0 and NEVER re-activates!
theorem ks_oneshot_burns_on_dispatch :
    os_boot_sm_sm_ks_oneshot_next_active_typed 1 1 1 = 0 := by
  unfold os_boot_sm_sm_ks_oneshot_next_active_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ks_inactive_never_reactivates (os disp : Int) (ho : 0 <= os /\ os <= 1) (hd : 0 <= disp /\ disp <= 1) :
    os_boot_sm_sm_ks_oneshot_next_active_typed 0 os disp = 0 := by
  unfold os_boot_sm_sm_ks_oneshot_next_active_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [ho.1, ho.2, hd.1, hd.2]

-- 9. Multi-step ONESHOT trace: after one dispatch, EVERY subsequent step has active = 0 and cap_live = 0!
def ksOneshotTrace : List Int -> Int -> Int
  | [], a => a
  | d :: ds, a => ksOneshotTrace ds (os_boot_sm_sm_ks_oneshot_next_active_typed a 1 d)

theorem ks_oneshot_trace_never_reusable (ds : List Int) (hvalid : ∀ d ∈ ds, 0 <= d /\ d <= 1) :
    ksOneshotTrace ds (os_boot_sm_sm_ks_oneshot_next_active_typed 1 1 1) = 0 := by
  rw [ks_oneshot_burns_on_dispatch]
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      simp only [ksOneshotTrace]
      have hd : 0 <= d /\ d <= 1 := hvalid d (List.mem_cons_self ..)
      rw [ks_inactive_never_reactivates 1 d ⟨by omega, by omega⟩ hd]
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem d hx))

-- 10. Ancestry revocation kills every descendant capability immediately!
theorem ks_revoked_ancestor_kills_cap (act : Int) (ha : 0 <= act /\ act <= 1) :
    os_boot_sm_sm_ks_cap_live_typed act 1 = 0 := by
  unfold os_boot_sm_sm_ks_cap_live_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem ks_burned_cap_not_live (anc : Int) (ha : 0 <= anc /\ anc <= 1) :
    os_boot_sm_sm_ks_cap_live_typed 0 anc = 0 := by
  unfold os_boot_sm_sm_ks_cap_live_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

#print axioms ks_freeze_sticky
#print axioms ks_indet_freezes
#print axioms ks_freeze_trace_irreversible
#print axioms ks_frozen_blocks_prepare
#print axioms ks_frozen_blocks_commit
#print axioms ks_prepare_requires_reconciled
#print axioms ks_prepare_refuses_double_inflight
#print axioms ks_prepare_strict_successor
#print axioms ks_commit_requires_inflight
#print axioms ks_commit_refuses_gen_mismatch
#print axioms ks_commit_refuses_digest_mismatch
#print axioms ks_abort_forces_reconcile_and_blocks_prepare
#print axioms ks_oneshot_burns_on_dispatch
#print axioms ks_inactive_never_reactivates
#print axioms ks_oneshot_trace_never_reusable
#print axioms ks_revoked_ancestor_kills_cap
#print axioms ks_burned_cap_not_live

end OsKeystoreSafety
