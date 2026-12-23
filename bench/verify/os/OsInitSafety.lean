-- @alien-proof: extracted
/-
  OsInitSafety: universal & multi-step inductive Lean 4 safety proofs for the AlienOS declarative
  os_init supervisor (lib/os/init.aln & lib/os/init_pkg.aln): live service state IDs (0=STOPPED,
  1=STARTING, 2=READY, 3=BACKOFF, 4=QUARANTINED, 6=STOPPING), QUARANTINED(4) absorption over all
  non-release traces (ev in 1..5), authorized RELEASE (ev=6) leaving quarantine, restart-budget
  exhaustion quarantine, Root-8-aligned health snapshot guards (1..4096), X19-M13 hydration
  runnable-publication cut subguard, and Kahn scalar countdown measure termination.
  Proved directly over the mechanically extracted kernel OsBootSmExtracted.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsBootSmExtracted

open AlienPrelude
open OsBootSmExtracted

namespace OsInitSafety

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

private theorem aFxSubInt_eq {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hd : inFix61 (a - b)) :
    aFxSubInt a b = a - b := by
  unfold aFxSubInt; rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hd]

-- 1. QUARANTINED (4) is strictly absorbing under EVERY non-release/non-kfailed Root-16 event (ev in 1..5)!
theorem init_quarantined_absorbing_without_release (ev r b : Int)
    (he : 1 <= ev /\ ev <= 5) (hr : 0 <= r /\ r <= 1024) (hb : 0 <= b /\ b <= 1024) :
    os_boot_sm_sm_init_svc_next_typed 4 ev r b = 4 := by
  unfold os_boot_sm_sm_init_svc_next_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have h6 : ev ≠ 6 := by omega
  have h7 : ev ≠ 7 := by omega
  have hle : ev <= 7 := by omega
  simp [he.1, hle, hr.1, hr.2, hb.1, hb.2, h6, h7]

-- 2. Authorized RELEASE (ev = 6) exits QUARANTINED (4) -> STOPPED (0); KFAILED (ev = 7) moves any valid state -> FAILED (5).
theorem init_quarantined_authorized_release (r b : Int)
    (hr : 0 <= r /\ r <= 1024) (hb : 0 <= b /\ b <= 1024) :
    os_boot_sm_sm_init_svc_next_typed 4 6 r b = 0 /\
    os_boot_sm_sm_init_svc_next_typed 4 7 r b = 5 := by
  unfold os_boot_sm_sm_init_svc_next_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hr.1, hr.2, hb.1, hb.2]

-- 3. Multi-step trace induction: over ANY trace without an authorized RELEASE (ev in 1..5), QUARANTINED(4) never escapes!
def svcTrace : List (Int × Int × Int) -> Int -> Int
  | [], st => st
  | (ev, r, b) :: rest, st => svcTrace rest (os_boot_sm_sm_init_svc_next_typed st ev r b)

theorem init_quarantined_trace_absorbing (tr : List (Int × Int × Int))
    (hvalid : ∀ t ∈ tr, 1 <= t.1 /\ t.1 <= 5 /\ 0 <= t.2.1 /\ t.2.1 <= 1024 /\ 0 <= t.2.2 /\ t.2.2 <= 1024) :
    svcTrace tr 4 = 4 := by
  induction tr with
  | nil => rfl
  | cons t rest ih =>
      rcases t with ⟨ev, r, b⟩
      simp only [svcTrace]
      have ht := hvalid (ev, r, b) (List.mem_cons_self ..)
      rw [init_quarantined_absorbing_without_release ev r b ⟨ht.1, ht.2.1⟩ ⟨ht.2.2.1, ht.2.2.2.1⟩ ⟨ht.2.2.2.2.1, ht.2.2.2.2.2⟩]
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem (ev, r, b) hx))

-- 4. Crash (ev = 3) from STARTING(1) or READY(2) with exhausted budget (r >= b) quarantines strictly to 4!
theorem init_crash_exhausted_quarantines (st r b : Int)
    (hst : st = 1 \/ st = 2) (hr : 0 <= r /\ r <= 1024) (hb : 0 <= b /\ b <= 1024) (hexh : r >= b) :
    os_boot_sm_sm_init_svc_next_typed st 3 r b = 4 := by
  unfold os_boot_sm_sm_init_svc_next_typed
  have hsb : 0 <= st /\ st <= 6 := by omega
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  rcases hst with rfl | rfl <;> simp [hr.1, hr.2, hb.1, hb.2, show r >= b from hexh]

-- 5. Crash with remaining budget (r < b) transitions to BACKOFF (3) matching live lib/os/init.aln & Root 16/17!
theorem init_crash_with_budget_backoff (st r b : Int)
    (hst : st = 1 \/ st = 2) (hr : 0 <= r /\ r <= 1024) (hb : 0 <= b /\ b <= 1024) (hrem : r < b) :
    os_boot_sm_sm_init_svc_next_typed st 3 r b = 3 := by
  unfold os_boot_sm_sm_init_svc_next_typed
  have hsb : 0 <= st /\ st <= 6 := by omega
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have hng : ¬ (r >= b) := by omega
  rcases hst with rfl | rfl <;> simp [hr.1, hr.2, hb.1, hb.2, hng]

-- 6. Clean Root-16 live lifecycle: 0-START(1)->1, 1-READY(2)->2, 2-STOP(5)->6, 6-EXIT(3)->0, 3-TIMER(4)->1, 3-STOP(5)->0.
theorem init_clean_lifecycle (r b : Int) (hr : 0 <= r /\ r <= 1024) (hb : 0 <= b /\ b <= 1024) :
    os_boot_sm_sm_init_svc_next_typed 0 1 r b = 1 /\
    os_boot_sm_sm_init_svc_next_typed 1 2 r b = 2 /\
    os_boot_sm_sm_init_svc_next_typed 2 5 r b = 6 /\
    os_boot_sm_sm_init_svc_next_typed 6 3 r b = 0 /\
    os_boot_sm_sm_init_svc_next_typed 3 4 r b = 1 /\
    os_boot_sm_sm_init_svc_next_typed 3 5 r b = 0 := by
  unfold os_boot_sm_sm_init_svc_next_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hr.1, hr.2, hb.1, hb.2]

-- 7. Health-set snapshot (Root 8 bounds 1..4096): ANY exit since ready-since (ex >= 1) invalidates confirmation!
theorem init_health_refuses_any_exit (nc nr ex now rs setl : Int)
    (hnc : 1 <= nc /\ nc <= 4096) (hnr : 0 <= nr /\ nr <= 4096)
    (hex : 1 <= ex /\ ex <= 65535) (hnow : 1 <= now /\ now <= SM_MAX_ID)
    (hrs : 1 <= rs /\ rs <= SM_MAX_ID) (hs : 0 <= setl /\ setl <= 4294967295) :
    os_boot_sm_sm_init_health_ok_typed nc nr ex now rs setl = 0 := by
  unfold os_boot_sm_sm_init_health_ok_typed SM_MAX_ID at *
  rw [aFxSubInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have hne : ex ≠ 0 := by omega
  simp [hne]

-- 8. Health-set requires ALL critical services ready (nr != nc => 0).
theorem init_health_refuses_incomplete_ready (nc nr ex now rs setl : Int)
    (hnc : 1 <= nc /\ nc <= 4096) (hnr : 0 <= nr /\ nr <= 4096) (hmiss : nr ≠ nc)
    (hex : 0 <= ex /\ ex <= 65535) (hnow : 1 <= now /\ now <= SM_MAX_ID)
    (hrs : 1 <= rs /\ rs <= SM_MAX_ID) (hs : 0 <= setl /\ setl <= 4294967295) :
    os_boot_sm_sm_init_health_ok_typed nc nr ex now rs setl = 0 := by
  unfold os_boot_sm_sm_init_health_ok_typed SM_MAX_ID at *
  rw [aFxSubInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [hmiss]

-- 9. Health-set requires settled dwell window (now - rs < setl => 0).
theorem init_health_refuses_unsettled (nc nr ex now rs setl : Int)
    (hnc : 1 <= nc /\ nc <= 4096) (hnr : 0 <= nr /\ nr <= 4096)
    (hex : 0 <= ex /\ ex <= 65535) (hnow : 1 <= now /\ now <= SM_MAX_ID)
    (hrs : 1 <= rs /\ rs <= SM_MAX_ID) (hs : 0 <= setl /\ setl <= 4294967295)
    (hshort : now - rs < setl) :
    os_boot_sm_sm_init_health_ok_typed nc nr ex now rs setl = 0 := by
  unfold os_boot_sm_sm_init_health_ok_typed SM_MAX_ID at *
  rw [aFxSubInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have hng : ¬ (now - rs >= setl) := by omega
  simp [hng]

-- 10. X19-M13 hydration runnable-publication cut subguard: blocks unpublished companions, retired PrepSlot, or wrong state!
theorem init_x19_m13_blocks_unpublished (im ret st : Int)
    (hi : 0 <= im /\ im <= 1) (hr : 0 <= ret /\ ret <= 1) (hs : 0 <= st /\ st <= 6) :
    os_boot_sm_sm_init_launch_cut_ok_typed im 0 ret st = 0 := by
  unfold os_boot_sm_sm_init_launch_cut_ok_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem init_x19_m13_blocks_retired_slot (im pub st : Int)
    (hi : 0 <= im /\ im <= 1) (hp : 0 <= pub /\ pub <= 1) (hs : 0 <= st /\ st <= 6) :
    os_boot_sm_sm_init_launch_cut_ok_typed im pub 1 st = 0 := by
  unfold os_boot_sm_sm_init_launch_cut_ok_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem init_x19_m13_blocks_quarantined_or_mismatched (pub ret : Int)
    (hp : 0 <= pub /\ pub <= 1) (hr : 0 <= ret /\ ret <= 1) :
    os_boot_sm_sm_init_launch_cut_ok_typed 1 pub ret 4 = 0 /\
    os_boot_sm_sm_init_launch_cut_ok_typed 0 pub ret 1 = 0 := by
  unfold os_boot_sm_sm_init_launch_cut_ok_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

-- 11. Kahn emission guard: non-zero in-degree node can NEVER be emitted!
theorem init_kahn_refuses_nonzero_indeg (rem deg : Int)
    (hrem : 1 <= rem /\ rem <= 65535) (hdeg : 1 <= deg /\ deg <= 65535) :
    os_boot_sm_sm_init_kahn_step_ok_typed rem deg = 0 := by
  unfold os_boot_sm_sm_init_kahn_step_ok_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have hne : deg ≠ 0 := by omega
  simp [hne]

-- 12. Kahn scalar countdown measure: every legal emission strictly decreases rem by 1 (and stays >= 0)!
theorem init_kahn_step_strict_decrease (rem : Int) (hrem : 1 <= rem /\ rem <= 65535) :
    os_boot_sm_sm_init_kahn_next_rem_typed rem 0 = rem - 1 /\
    0 <= os_boot_sm_sm_init_kahn_next_rem_typed rem 0 /\
    os_boot_sm_sm_init_kahn_next_rem_typed rem 0 < rem := by
  have hs : os_boot_sm_sm_init_kahn_step_ok_typed rem 0 = 1 := by
    unfold os_boot_sm_sm_init_kahn_step_ok_typed
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    simp [hrem.1, hrem.2]
  have hnext : os_boot_sm_sm_init_kahn_next_rem_typed rem 0 = rem - 1 := by
    unfold os_boot_sm_sm_init_kahn_next_rem_typed
    rw [hs, aFxSubInt_eq (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
    repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
    simp
  rw [hnext]
  omega

-- 13. Multi-step induction: k legal scalar emissions from rem = k reach 0 in exactly k steps!
def kahnRun : Nat -> Int -> Int
  | 0, rem => rem
  | n + 1, rem => kahnRun n (os_boot_sm_sm_init_kahn_next_rem_typed rem 0)

theorem init_kahn_terminates_exact : ∀ (k : Nat), k <= 65535 ->
    kahnRun k (k : Int) = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
      intro hhi
      simp only [kahnRun]
      have hrem : 1 <= ((m + 1 : Nat) : Int) /\ ((m + 1 : Nat) : Int) <= 65535 := by omega
      have hstep := init_kahn_step_strict_decrease ((m + 1 : Nat) : Int) hrem
      rw [hstep.1]
      have heq : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
      rw [heq]
      exact ih (by omega)

#print axioms init_quarantined_absorbing_without_release
#print axioms init_quarantined_authorized_release
#print axioms init_quarantined_trace_absorbing
#print axioms init_crash_exhausted_quarantines
#print axioms init_crash_with_budget_backoff
#print axioms init_clean_lifecycle
#print axioms init_health_refuses_any_exit
#print axioms init_health_refuses_incomplete_ready
#print axioms init_health_refuses_unsettled
#print axioms init_x19_m13_blocks_unpublished
#print axioms init_x19_m13_blocks_retired_slot
#print axioms init_x19_m13_blocks_quarantined_or_mismatched
#print axioms init_kahn_refuses_nonzero_indeg
#print axioms init_kahn_step_strict_decrease
#print axioms init_kahn_terminates_exact

end OsInitSafety
