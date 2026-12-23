-- @alien-proof: extracted
-- Mechanically extracted constant and behavioral refinement proofs connecting
-- OsNetWlV4SmExtracted (from lib/os/net_wl_abi_v4.aln, lib/os/net_ble_v4.aln,
-- and lib/os/net_wl_failover.aln) to the protocol model definitions in OsNetWlV4SmSafety.lean.
import AlienPrelude
import OsNetWlV4SmExtracted
import OsNetWlV4SmSafety

namespace OsNetWlV4SmExtractionProofs

open AlienPrelude
open OsNetWlV4SmExtracted
open OsNetWlV4SmSafety

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

private theorem aIsFix_true {x : Int} (hlo : -1152921504606846976 <= x)
    (hhi : x <= 1152921504606846975) : aIsFix x = true := by
  simp only [aIsFix, aFxHalf, decide_eq_true_eq]
  omega

private theorem aIn61_true {x : Int} (hlo : -1152921504606846976 <= x)
    (hhi : x <= 1152921504606846975) : aIn61 (AVal.int x) = true := by
  simp_all

private theorem aRet61_eq {x : Int} (hlo : -1152921504606846976 <= x)
    (hhi : x <= 1152921504606846975) : aRet61 (AVal.int x) = AVal.int x := by
  simp only [aRet61, aIn61_true hlo hhi, ↓reduceIte]

/-- Encode `OsNetWlV4SmSafety.IfcLifecycle` into the live `FO-IFC-*` ABI integers. -/
def encodeIfcLifecycle : IfcLifecycle -> Int
  | .up => fo_ifc_up_int
  | .fencing => fo_ifc_fencing_int
  | .down => fo_ifc_down_int
  | .starting => fo_ifc_starting_int
  | .dead => fo_ifc_dead_int

/-- Spec transition predicate on `OsNetWlV4SmSafety.IfcLifecycle`: `dead` is terminal,
    every non-dead state may fail-close to `dead`, `starting -> {up, down}`,
    `up -> fencing`, `fencing -> down`, `down -> {starting, up}`. -/
def specIfcTransition (oldSt newSt : IfcLifecycle) : Bool :=
  match oldSt, newSt with
  | .dead, _ => false
  | _, .dead => true
  | .starting, .up => true
  | .starting, .down => true
  | .up, .fencing => true
  | .fencing, .down => true
  | .down, .starting => true
  | .down, .up => true
  | _, _ => false

/-- WSM4E1: All 21 mechanically extracted wireless v4 ABI, BLE multi-peripheral slot,
    vault lock, bond ownership/durability, and failover lifecycle constants match their
    exact specification values (100% of extracted v4 constant roots). -/
theorem WSM4E1_extracted_constants_exact :
    aoswl1_version_v2_int = 2 ∧
    max_ble_conns_v4_int = 4 ∧
    vlt_kind_os_ble_bond_int = 12 ∧
    ble_v4_slot_free_int = 0 ∧
    ble_v4_slot_active_int = 1 ∧
    ble_v4_slot_retiring_int = 2 ∧
    vlt_lock_unlocked_int = 0 ∧
    vlt_lock_locking_int = 1 ∧
    vlt_lock_locked_int = 2 ∧
    vlt_lock_terminal_int = 3 ∧
    bond_owner_none_int = 0 ∧
    bond_owner_save_int = 1 ∧
    bond_owner_revoke_int = 2 ∧
    bond_dur_empty_int = 0 ∧
    bond_dur_active_int = 1 ∧
    bond_dur_revoked_int = 2 ∧
    fo_ifc_up_int = 0 ∧
    fo_ifc_fencing_int = 1 ∧
    fo_ifc_down_int = 2 ∧
    fo_ifc_starting_int = 3 ∧
    fo_ifc_dead_int = 4 := by
  decide

/-- WSM4E2: Extracted `valid_transition_p_typed` from `lib/os/net_wl_failover.aln`
    matches `specIfcTransition` identically across all 25 `(oldSt, newSt)` pairs of
    `OsNetWlV4SmSafety.IfcLifecycle` (in particular, `dead` is absorbing and `up` cannot
    bypass `fencing` to `down`). -/
theorem WSM4E2_extracted_valid_transition_complete (oldSt newSt : IfcLifecycle) :
    valid_transition_p_typed (encodeIfcLifecycle oldSt) (encodeIfcLifecycle newSt) =
      specIfcTransition oldSt newSt := by
  cases oldSt <;> cases newSt <;> rfl

/-- WSM4E3: Extracted `compute_active_id` from `lib/os/net_wl_failover.aln` universally
    refines `OsNetWlV4SmSafety.computeActiveIfc` for every `FailoverBroker` within 61-bit range. -/
theorem WSM4E3_extracted_compute_active_id_refines_model [AValModel]
    (b : FailoverBroker)
    (hpIdHi : b.primaryId <= 1152921504606846975)
    (hbIdHi : b.backupId <= 1152921504606846975)
    (pEp bEp pLk bLk pPfx bPfx pRx bRx pDr bDr : Int)
    (pOwe bOwe : Bool)
    (pIp bIp pGw bGw pMac bMac : List UInt8)
    (hpEpLo : -1152921504606846976 <= pEp) (hpEpHi : pEp <= 1152921504606846975)
    (hbEpLo : -1152921504606846976 <= bEp) (hbEpHi : bEp <= 1152921504606846975)
    (hpLkLo : -1152921504606846976 <= pLk) (hpLkHi : pLk <= 1152921504606846975)
    (hbLkLo : -1152921504606846976 <= bLk) (hbLkHi : bLk <= 1152921504606846975)
    (hpPfxLo : -1152921504606846976 <= pPfx) (hpPfxHi : pPfx <= 1152921504606846975)
    (hbPfxLo : -1152921504606846976 <= bPfx) (hbPfxHi : bPfx <= 1152921504606846975)
    (hpRxLo : -1152921504606846976 <= pRx) (hpRxHi : pRx <= 1152921504606846975)
    (hbRxLo : -1152921504606846976 <= bRx) (hbRxHi : bRx <= 1152921504606846975)
    (hpDrLo : -1152921504606846976 <= pDr) (hpDrHi : pDr <= 1152921504606846975)
    (hbDrLo : -1152921504606846976 <= bDr) (hbDrHi : bDr <= 1152921504606846975) :
    let bval (x : Bool) : AVal := if x then aTrue else AVal.nil
    let p := make_dualstackifcctx (AVal.int (b.primaryId : Int)) (AVal.int pEp)
      (AVal.int (encodeIfcLifecycle b.primaryState)) (AVal.int pLk) (bval pOwe)
      (AVal.str pIp) (AVal.int pPfx) (AVal.str pGw) (AVal.str pMac)
      (AVal.int pRx) (AVal.int pDr)
    let bk := make_dualstackifcctx (AVal.int (b.backupId : Int)) (AVal.int bEp)
      (AVal.int (encodeIfcLifecycle b.backupState)) (AVal.int bLk) (bval bOwe)
      (AVal.str bIp) (AVal.int bPfx) (AVal.str bGw) (AVal.str bMac)
      (AVal.int bRx) (AVal.int bDr)
    compute_active_id p bk = AVal.int (computeActiveIfc b : Int) := by
  dsimp only
  have hpIdLo : (-1152921504606846976 : Int) <= (b.primaryId : Int) := by omega
  have hpIdHi' : (b.primaryId : Int) <= 1152921504606846975 := by omega
  have hbIdLo : (-1152921504606846976 : Int) <= (b.backupId : Int) := by omega
  have hbIdHi' : (b.backupId : Int) <= 1152921504606846975 := by omega
  have hps : aIn61 (AVal.int (encodeIfcLifecycle b.primaryState)) = true := by
    cases b.primaryState <;> rfl
  have hbs : aIn61 (AVal.int (encodeIfcLifecycle b.backupState)) = true := by
    cases b.backupState <;> rfl
  have hupRet : fo_ifc_up = AVal.int 0 := rfl
  unfold compute_active_id computeActiveIfc
  rw [hupRet]
  simp only [make_dualstackifcctx, aGuard, aGuardTy, aIsStr, aIsBoxedStruct,
    aIn61_true hpIdLo hpIdHi', aIn61_true hbIdLo hbIdHi',
    aIn61_true hpEpLo hpEpHi, aIn61_true hbEpLo hbEpHi,
    aIn61_true hpLkLo hpLkHi, aIn61_true hbLkLo hbLkHi,
    aIn61_true hpPfxLo hpPfxHi, aIn61_true hbPfxLo hbPfxHi,
    aIn61_true hpRxLo hpRxHi, aIn61_true hbRxLo hbRxHi,
    aIn61_true hpDrLo hpDrHi, aIn61_true hbDrLo hbDrHi,
    hps, hbs, ↓reduceIte,
    dualstackifcctx_state, dualstackifcctx_ifc_id, aVecRef]
  cases b.primaryState <;> cases b.backupState <;>
    simp [encodeIfcLifecycle, fo_ifc_up_int, fo_ifc_fencing_int, fo_ifc_down_int,
      fo_ifc_starting_int, fo_ifc_dead_int, aFxEq, aIsFix, aFxHalf, aBool, aTruth,
      aRet61, aIn61, hpIdHi', hbIdHi']

/-- WSM4E4: Extracted `ctx_is_unauth_p` from `lib/os/net_wl_failover.aln` characterizes
    unauthenticated interfaces iff `link_kind == 2` (WWAN) or `owe_unauth_ap == true`. -/
theorem WSM4E4_extracted_ctx_is_unauth_exact [AValModel]
    (ifcId ifcEp st lk pfx rx dr : Int)
    (owe : Bool)
    (ip gw mac : List UInt8)
    (hIdLo : -1152921504606846976 <= ifcId) (hIdHi : ifcId <= 1152921504606846975)
    (hEpLo : -1152921504606846976 <= ifcEp) (hEpHi : ifcEp <= 1152921504606846975)
    (hStLo : -1152921504606846976 <= st) (hStHi : st <= 1152921504606846975)
    (hLkLo : -1152921504606846976 <= lk) (hLkHi : lk <= 1152921504606846975)
    (hPfxLo : -1152921504606846976 <= pfx) (hPfxHi : pfx <= 1152921504606846975)
    (hRxLo : -1152921504606846976 <= rx) (hRxHi : rx <= 1152921504606846975)
    (hDrLo : -1152921504606846976 <= dr) (hDrHi : dr <= 1152921504606846975) :
    let c := make_dualstackifcctx (AVal.int ifcId) (AVal.int ifcEp) (AVal.int st)
      (AVal.int lk) (if owe then aTrue else AVal.nil)
      (AVal.str ip) (AVal.int pfx) (AVal.str gw) (AVal.str mac)
      (AVal.int rx) (AVal.int dr)
    aTruth (ctx_is_unauth_p c) = (decide (lk = 2) || owe) := by
  dsimp only
  unfold ctx_is_unauth_p
  simp only [make_dualstackifcctx, aGuard, aGuardTy, aIsStr, aIsBoxedStruct,
    aIn61_true hIdLo hIdHi, aIn61_true hEpLo hEpHi, aIn61_true hStLo hStHi,
    aIn61_true hLkLo hLkHi, aIn61_true hPfxLo hPfxHi,
    aIn61_true hRxLo hRxHi, aIn61_true hDrLo hDrHi, ↓reduceIte,
    dualstackifcctx_link_kind, dualstackifcctx_owe_unauth_ap, aVecRef, aFxEq]
  have hLkLt : lk < 1152921504606846976 := by omega
  by_cases hlk : lk = 2 <;> cases owe <;>
    simp [hlk, aBool, aTruth, aRet61, aIn61, aIsFix, aFxHalf, hLkLo, hLkHi, hLkLt]

end OsNetWlV4SmExtractionProofs

#print axioms OsNetWlV4SmExtractionProofs.WSM4E1_extracted_constants_exact
#print axioms OsNetWlV4SmExtractionProofs.WSM4E2_extracted_valid_transition_complete
#print axioms OsNetWlV4SmExtractionProofs.WSM4E3_extracted_compute_active_id_refines_model
#print axioms OsNetWlV4SmExtractionProofs.WSM4E4_extracted_ctx_is_unauth_exact
