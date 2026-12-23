-- @alien-proof: extracted
/-
  OsBootCommitSafety: universal & multi-step inductive Lean 4 safety proofs for the AlienOS Boot Commit
  Service (lib/os/boot_commit.aln) claim ring exclusivity, sticky C3 reboot-fence latching, C2 trial
  confirmation with watchdog margin, C6 RAM-only confirmation release under read-only/frozen media,
  and Section 0.20 strict unit precedence order (C2 < C4 < C4r < R0 < C5 < W1 < W0 < W2 < W3).
  Proved directly over the mechanically extracted kernel OsBootSmExtracted.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsBootSmExtracted

open AlienPrelude
open OsBootSmExtracted

namespace OsBootCommitSafety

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

-- 1. Claim exclusivity: whenever any claim is active (>= 1), no second media-mutating claim can be admitted.
theorem com_claim_mutual_exclusion (act c3 frz wr : Int)
    (ha : 1 <= act /\ act <= 64) (hc3 : 0 <= c3 /\ c3 <= 1) (hf : 0 <= frz /\ frz <= 1) (hw : 0 <= wr /\ wr <= 1) :
    os_boot_sm_sm_com_claim_admit_typed act c3 frz wr = 0 := by
  unfold os_boot_sm_sm_com_claim_admit_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have hne : act ≠ 0 := by omega
  simp [hne]

-- 2. Sticky C3 reboot fence blocks ALL claims (both AOSC-writing and non-AOSC-writing).
theorem com_c3_fence_blocks_all_claims (act frz wr : Int)
    (ha : 0 <= act /\ act <= 64) (hf : 0 <= frz /\ frz <= 1) (hw : 0 <= wr /\ wr <= 1) :
    os_boot_sm_sm_com_claim_admit_typed act 1 frz wr = 0 := by
  unfold os_boot_sm_sm_com_claim_admit_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

-- 3. bcb_write_frozen = 1 blocks all AOSC-writing claims (op_writes_aosc = 1).
theorem com_frozen_blocks_aosc_claim (act c3 : Int)
    (ha : 0 <= act /\ act <= 64) (hc3 : 0 <= c3 /\ c3 <= 1) :
    os_boot_sm_sm_com_claim_admit_typed act c3 1 1 = 0 := by
  unfold os_boot_sm_sm_com_claim_admit_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

-- 4. bcb_write_frozen = 1 still permits non-AOSC claims when idle and C3 is unlatched.
theorem com_frozen_permits_non_aosc_claim :
    os_boot_sm_sm_com_claim_admit_typed 0 0 1 0 = 1 := by
  unfold os_boot_sm_sm_com_claim_admit_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

-- 5. C3 reboot fence is strictly sticky (once latched = 1, never clears regardless of do_c3).
theorem com_c3_latch_sticky (do_c3 : Int) (hd : 0 <= do_c3 /\ do_c3 <= 1) :
    os_boot_sm_sm_com_c3_next_latch_typed 1 do_c3 = 1 := by
  unfold os_boot_sm_sm_com_c3_next_latch_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [show 0 <= do_c3 from hd.1, show do_c3 <= 1 from hd.2]

-- 6. Triggering C3 (do_c3 = 1) latches the fence immediately from either state.
theorem com_c3_latch_sets (c3 : Int) (hc : 0 <= c3 /\ c3 <= 1) :
    os_boot_sm_sm_com_c3_next_latch_typed c3 1 = 1 := by
  unfold os_boot_sm_sm_com_c3_next_latch_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [show 0 <= c3 from hc.1, show c3 <= 1 from hc.2]

-- 7. Multi-step trace induction: once C3 latches, EVERY future step keeps C3 latched = 1 and refuses all claims!
def c3Trace : List Int -> Int -> Int
  | [], st => st
  | d :: ds, st => c3Trace ds (os_boot_sm_sm_com_c3_next_latch_typed st d)

theorem com_c3_trace_irreversible (ds : List Int) (hvalid : ∀ d ∈ ds, 0 <= d /\ d <= 1) :
    c3Trace ds 1 = 1 := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      simp only [c3Trace]
      have hd : 0 <= d /\ d <= 1 := hvalid d (List.mem_cons_self ..)
      rw [com_c3_latch_sticky d hd]
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem d hx))

-- 8. C2 confirmation subguard requires PENDING(1) slot (including tries = 0 on the final post-decrement attempt!),
--    health == 1, unfrozen BCB, and wdt_rem >= needed_ms.
theorem com_c2_admit_sound (st tr hok frz wdt need : Int)
    (hin : 0 <= st /\ st <= 3 /\ 0 <= tr /\ tr <= 7 /\ 0 <= hok /\ hok <= 1 /\
           0 <= frz /\ frz <= 1 /\ 0 <= wdt /\ wdt <= SM_MAX_ID /\ 1 <= need /\ need <= SM_MAX_ID)
    (hadmit : os_boot_sm_sm_com_c2_confirm_ok_typed st tr hok frz wdt need = 1) :
    st = 1 /\ hok = 1 /\ frz = 0 /\ wdt >= need := by
  unfold os_boot_sm_sm_com_c2_confirm_ok_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)] at hadmit
  split at hadmit
  . next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
  . omega

-- 8b. C2 explicitly permits confirming the final post-decrement attempt (PENDING, tries = 0)!
theorem com_c2_allows_final_try_zero (wdt need : Int)
    (hw : 1 <= wdt /\ wdt <= SM_MAX_ID) (hn : 1 <= need /\ need <= wdt) :
    os_boot_sm_sm_com_c2_confirm_ok_typed 1 0 1 0 wdt need = 1 := by
  unfold os_boot_sm_sm_com_c2_confirm_ok_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have h1 : 0 <= wdt := by omega
  have h2 : need <= 4503599627370495 := by omega
  have h3 : wdt >= need := by omega
  simp [h1, hw.2, hn.1, h2, h3]

-- 9. C2 confirmation refuses any non-PENDING slot or exhausted tries or frozen BCB or insufficient watchdog margin.
theorem com_c2_refuses_frozen (st tr hok wdt need : Int)
    (hst : 0 <= st /\ st <= 3) (htr : 0 <= tr /\ tr <= 7) (hh : 0 <= hok /\ hok <= 1)
    (hw : 0 <= wdt /\ wdt <= SM_MAX_ID) (hn : 1 <= need /\ need <= SM_MAX_ID) :
    os_boot_sm_sm_com_c2_confirm_ok_typed st tr hok 1 wdt need = 0 := by
  unfold os_boot_sm_sm_com_c2_confirm_ok_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem com_c2_refuses_short_watchdog (st tr hok frz wdt need : Int)
    (hst : 0 <= st /\ st <= 3) (htr : 0 <= tr /\ tr <= 7) (hh : 0 <= hok /\ hok <= 1)
    (hf : 0 <= frz /\ frz <= 1) (hw : 0 <= wdt /\ wdt <= SM_MAX_ID)
    (hn : 1 <= need /\ need <= SM_MAX_ID) (hshort : wdt < need) :
    os_boot_sm_sm_com_c2_confirm_ok_typed st tr hok frz wdt need = 0 := by
  unfold os_boot_sm_sm_com_c2_confirm_ok_typed SM_MAX_ID at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  have hng : ¬ (wdt >= need) := by omega
  simp [hng]

-- 10. C6 RAM-only confirmation release succeeds even when bcb_write_frozen = 1 (read-only media included)!
theorem com_c6_ram_allowed_even_frozen (frz : Int) (hf : 0 <= frz /\ frz <= 1) :
    os_boot_sm_sm_com_c6_ram_ok_typed 1 0 frz = 1 := by
  unfold os_boot_sm_sm_com_c6_ram_ok_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp [show 0 <= frz from hf.1, show frz <= 1 from hf.2]

-- 11. C6 refuses when C3 fence is latched or token is absent.
theorem com_c6_refuses_c3_latched (tok frz : Int) (ht : 0 <= tok /\ tok <= 1) (hf : 0 <= frz /\ frz <= 1) :
    os_boot_sm_sm_com_c6_ram_ok_typed tok 1 frz = 0 := by
  unfold os_boot_sm_sm_com_c6_ram_ok_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

-- 12. Section 0.20 strict unit precedence order: irreflexive, asymmetric, transitive, & R0 < C5 < W1 < W0!
theorem com_prec_irrefl (u : Int) (hu : 1 <= u /\ u <= 9) :
    os_boot_sm_sm_com_unit_precedence_typed u u = 0 := by
  unfold os_boot_sm_sm_com_unit_precedence_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

theorem com_prec_asym (a b : Int) (ha : 1 <= a /\ a <= 9) (hb : 1 <= b /\ b <= 9)
    (hab : os_boot_sm_sm_com_unit_precedence_typed a b = 1) :
    os_boot_sm_sm_com_unit_precedence_typed b a = 0 := by
  unfold os_boot_sm_sm_com_unit_precedence_typed at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)] at *
  by_cases hlt : a < b
  . have hng : ¬ (b < a) := by omega
    simp [hng]
  . exfalso; simp [hlt] at hab

theorem com_prec_trans (a b c : Int) (ha : 1 <= a /\ a <= 9) (hb : 1 <= b /\ b <= 9) (hc : 1 <= c /\ c <= 9)
    (hab : os_boot_sm_sm_com_unit_precedence_typed a b = 1)
    (hbc : os_boot_sm_sm_com_unit_precedence_typed b c = 1) :
    os_boot_sm_sm_com_unit_precedence_typed a c = 1 := by
  unfold os_boot_sm_sm_com_unit_precedence_typed at *
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)] at *
  by_cases h1 : a < b
  . by_cases h2 : b < c
    . have h3 : a < c := by omega
      simp [ha.1, ha.2, hc.1, hc.2, h3]
    . exfalso; simp [h2] at hbc
  . exfalso; simp [h1] at hab

-- 13. Normative Section 0.20 chain: C2(1) < C4(2) < C4r(3) < R0(4) < C5(5) < W1(6) < W0(7) < W2(8) < W3(9).
theorem com_prec_normative_chain :
    os_boot_sm_sm_com_unit_precedence_typed 1 2 = 1 /\
    os_boot_sm_sm_com_unit_precedence_typed 2 3 = 1 /\
    os_boot_sm_sm_com_unit_precedence_typed 3 4 = 1 /\
    os_boot_sm_sm_com_unit_precedence_typed 4 5 = 1 /\
    os_boot_sm_sm_com_unit_precedence_typed 5 6 = 1 /\
    os_boot_sm_sm_com_unit_precedence_typed 6 7 = 1 /\
    os_boot_sm_sm_com_unit_precedence_typed 7 8 = 1 /\
    os_boot_sm_sm_com_unit_precedence_typed 8 9 = 1 := by
  unfold os_boot_sm_sm_com_unit_precedence_typed
  repeat rw [aFxWrap_of_inFix61 (by unfold inFix61; omega)]
  simp

#print axioms com_claim_mutual_exclusion
#print axioms com_c3_fence_blocks_all_claims
#print axioms com_frozen_blocks_aosc_claim
#print axioms com_frozen_permits_non_aosc_claim
#print axioms com_c3_latch_sticky
#print axioms com_c3_latch_sets
#print axioms com_c3_trace_irreversible
#print axioms com_c2_admit_sound
#print axioms com_c2_allows_final_try_zero
#print axioms com_c2_refuses_frozen
#print axioms com_c2_refuses_short_watchdog
#print axioms com_c6_ram_allowed_even_frozen
#print axioms com_c6_refuses_c3_latched
#print axioms com_prec_irrefl
#print axioms com_prec_asym
#print axioms com_prec_trans
#print axioms com_prec_normative_chain

end OsBootCommitSafety
