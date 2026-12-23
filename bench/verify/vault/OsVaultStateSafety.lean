-- @alien-proof: extracted
/-
  OsVaultStateSafety: universal & multi-step inductive Lean 4.36.0 safety proofs over the
  mechanically extracted stateful transition kernel OsVaultSmExtracted (generated from
  lib/os/vault_sm.aln by build/alien-lean).

  Proves S1..S6:
    - S1/S3: Single-use receipt burn & VLT5-M1 stale-base/mismatch latching (once consumed,
             any replay or retry is permanently rejected; multi-step absorbing used=1).
    - S2:    Phase-3 publication commit strictly requires PREPARED(1) + verified TCB custody(1)
             + Root 17(1); PUBLISHED(2) and CANCELLED(3) are strictly terminal/absorbing across
             arbitrary multi-step traces (at-most-one publication per token).
    - S4:    Single-flight unlock attempt state machine NONE(0) -> OPEN(1) -> VERIFIED(2) -> 0;
             OPEN cannot install VMK, concurrent OPEN cannot overwrite OPEN, lock/void resets
             to 0, and lock fence strictly advances lock_ep or latches TERMINAL(4).
    - S5:    STORE-UNCERTAIN(2) blocks all mutations/unlocks until digest-only reconciliation(4)
             (without VMK); CORRUPT(3) is absorbing.
    - S6:    Burn-before-decrypt lease quota invariant (0 <= used <= max_uses <= 8, active=0 at
             exhaustion or revocation across arbitrary k-step traces) and strictly monotonic
             Passkey sign_count failing closed at 0xffffffff.

  Init-only Lean 4.36.0, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsVaultSmExtracted

open AlienPrelude
open OsVaultSmExtracted

namespace OsVaultStateSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

def VLT_MAX_ID : Int := 4503599627370495
def VLT_MAX_SIGN_COUNT : Int := 4294967295

private theorem W {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  by_cases hge : 0 <= n
  · have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]; split <;> omega
  · have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 = n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [← h1]; exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]; split <;> omega

private theorem W_add {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hs : inFix61 (a + b)) :
    aFxAddInt a b = a + b := by
  unfold aFxAddInt; rw [W ha, W hb, W hs]

-- ===========================================================================
-- S1 & S3: Single-Use Burned Receipt Consumption & VLT5-M1 Stale-Base Latch
-- ===========================================================================

/-- S1.1: Receipt consumption succeeds iff unused=0, unlocked=1, base_ok=1, recip_ok=1, ep_ok=1. -/
theorem S1_receipt_consume_exact (u unl bok rok eok : Int)
    (hu : inFix61 u) (hunl : inFix61 unl) (hb : inFix61 bok) (hr : inFix61 rok) (he : inFix61 eok) :
    os_vault_sm_os_vlt_sm_receipt_consume_allow_typed u unl bok rok eok = 1 <->
    (u = 0 /\ unl = 1 /\ bok = 1 /\ rok = 1 /\ eok = 1) := by
  unfold os_vault_sm_os_vlt_sm_receipt_consume_allow_typed
  rw [W hu, W hunl, W hb, W hr, W he]
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  rw [w0, w1]
  by_cases h : u = 0 /\ unl = 1 /\ bok = 1 /\ rok = 1 /\ eok = 1
  · rcases h with ⟨h1, h2, h3, h4, h5⟩; simp [h1, h2, h3, h4, h5]
  · simp [h]

/-- S1.2: A consumed receipt (used=1) is NEVER allowed on replay regardless of live flags. -/
theorem S1_receipt_replay_denied (unl bok rok eok : Int)
    (hunl : inFix61 unl) (hb : inFix61 bok) (hr : inFix61 rok) (he : inFix61 eok) :
    os_vault_sm_os_vlt_sm_receipt_consume_allow_typed 1 unl bok rok eok = 0 := by
  unfold os_vault_sm_os_vlt_sm_receipt_consume_allow_typed
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  rw [w1, w0]; simp

/-- S3 (VLT5-M1): Consuming an existing unused token ALWAYS latches used=1 (even on mismatch), and used=1 is absorbing. -/
theorem S3_vlt5m1_receipt_latch_and_absorbing (tex : Int) (ht : inFix61 tex) :
    os_vault_sm_os_vlt_sm_receipt_consume_next_used_typed 0 1 = 1 /\
    os_vault_sm_os_vlt_sm_receipt_consume_next_used_typed 1 tex = 1 := by
  unfold os_vault_sm_os_vlt_sm_receipt_consume_next_used_typed
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  rw [W ht, w0, w1]; simp

/-- S1.3 (Multi-step): Once used=1, any finite sequence of consumption attempts preserves used=1. -/
def runReceiptTrace (u : Int) : List Int -> Int
  | [] => u
  | tex :: rest => runReceiptTrace (os_vault_sm_os_vlt_sm_receipt_consume_next_used_typed u tex) rest

theorem S1_receipt_used_absorbing_trace (xs : List Int) (hxs : ∀ x ∈ xs, inFix61 x) :
    runReceiptTrace 1 xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [runReceiptTrace]
    have hx : inFix61 x := hxs x (List.mem_cons_self ..)
    have hstep := (S3_vlt5m1_receipt_latch_and_absorbing x hx).2
    rw [hstep]
    exact ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))

-- ===========================================================================
-- S2: Phase-3 Publication Custody Binding & Terminal Token States
-- ===========================================================================

/-- S2.1: Publication commits ONLY from PREPARED(1) with verified TCB custody(1) and Root 17(1). -/
theorem S2_pub_commit_requires_prepared_custody_root17 (st cust r17 : Int)
    (hst : inFix61 st) (hc : inFix61 cust) (hr : inFix61 r17) :
    os_vault_sm_os_vlt_sm_pub_allow_typed st cust r17 = 1 <->
    (st = 1 /\ cust = 1 /\ r17 = 1) := by
  unfold os_vault_sm_os_vlt_sm_pub_allow_typed
  rw [W hst, W hc, W hr]
  have w1 : aFxWrap 1 = 1 := rfl
  rw [w1]
  by_cases h : st = 1 /\ cust = 1 /\ r17 = 1
  · rcases h with ⟨h1, h2, h3⟩; simp [h1, h2, h3]
  · simp [h]

/-- S2.2: Missing/mismatched TCB custody (cust != 1) forces PREPARED(1) -> CANCELLED(3) and denies commit. -/
theorem S2_pub_bad_custody_cancels (cust r17 : Int)
    (hc : inFix61 cust) (hr : inFix61 r17) (hbad : cust ≠ 1) :
    os_vault_sm_os_vlt_sm_pub_allow_typed 1 cust r17 = 0 /\
    os_vault_sm_os_vlt_sm_pub_next_state_typed 1 cust r17 = 3 := by
  unfold os_vault_sm_os_vlt_sm_pub_allow_typed os_vault_sm_os_vlt_sm_pub_next_state_typed
  rw [W hc, W hr]
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w3 : aFxWrap 3 = 3 := rfl
  rw [w1, w2, w3]; simp [hbad]

/-- S2.3: Both PUBLISHED(2) and CANCELLED(3) are strictly terminal/absorbing states and reject replays! -/
theorem S2_pub_terminal_absorbing (cust r17 : Int) (hc : inFix61 cust) (hr : inFix61 r17) :
    os_vault_sm_os_vlt_sm_pub_next_state_typed 2 cust r17 = 2 /\
    os_vault_sm_os_vlt_sm_pub_next_state_typed 3 cust r17 = 3 /\
    os_vault_sm_os_vlt_sm_pub_allow_typed 2 cust r17 = 0 /\
    os_vault_sm_os_vlt_sm_pub_allow_typed 3 cust r17 = 0 := by
  unfold os_vault_sm_os_vlt_sm_pub_next_state_typed os_vault_sm_os_vlt_sm_pub_allow_typed
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w3 : aFxWrap 3 = 3 := rfl
  rw [w1, w2, w3]; simp

/-- S2.4 (Multi-step at-most-once publication): Any trace starting at PREPARED(1) commits at most ONCE! -/
def countPubCommits (st : Int) : List (Int × Int) -> Nat
  | [] => 0
  | (c, r) :: rest =>
    let hit := if os_vault_sm_os_vlt_sm_pub_allow_typed st c r = 1 then 1 else 0
    hit + countPubCommits (os_vault_sm_os_vlt_sm_pub_next_state_typed st c r) rest

private theorem countPubCommits_terminal_zero (st : Int) (ht : st = 2 \/ st = 3)
    (xs : List (Int × Int)) (hxs : ∀ p ∈ xs, inFix61 p.1 /\ inFix61 p.2) :
    countPubCommits st xs = 0 := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, r⟩
    simp only [countPubCommits]
    have hp := hxs (c, r) (List.mem_cons_self ..)
    have hterm := S2_pub_terminal_absorbing c r hp.1 hp.2
    rcases ht with rfl | rfl
    · rw [hterm.2.2.1, hterm.1]; simp
      exact ih (fun q hq => hxs q (List.mem_cons_of_mem (c, r) hq))
    · rw [hterm.2.2.2, hterm.2.1]; simp
      exact ih (fun q hq => hxs q (List.mem_cons_of_mem (c, r) hq))

theorem S2_pub_at_most_once_trace (xs : List (Int × Int))
    (hxs : ∀ p ∈ xs, inFix61 p.1 /\ inFix61 p.2) :
    countPubCommits 1 xs <= 1 := by
  cases xs with
  | nil => simp [countPubCommits]
  | cons p rest =>
    rcases p with ⟨c, r⟩
    simp only [countPubCommits]
    have hp := hxs (c, r) (List.mem_cons_self ..)
    have hnext : os_vault_sm_os_vlt_sm_pub_next_state_typed 1 c r = 2 \/
                 os_vault_sm_os_vlt_sm_pub_next_state_typed 1 c r = 3 := by
      unfold os_vault_sm_os_vlt_sm_pub_next_state_typed
      have w1 : aFxWrap 1 = 1 := rfl
      have w2 : aFxWrap 2 = 2 := rfl
      have w3 : aFxWrap 3 = 3 := rfl
      rw [W hp.1, W hp.2, w1, w2, w3]
      by_cases hc : c = 1 /\ r = 1
      · rcases hc with ⟨rfl, rfl⟩; simp
      · simp [hc]
    have hrest := countPubCommits_terminal_zero _ hnext rest
      (fun q hq => hxs q (List.mem_cons_of_mem (c, r) hq))
    rw [hrest]; split <;> omega

-- ===========================================================================
-- S4: Single-Flight Unlock Attempt Fence & Monotone Lock-Epoch Saturation
-- ===========================================================================

/-- S4.1: Unlock installation strictly requires VERIFIED(2); NONE(0) and OPEN(1) are rejected! -/
theorem S4_unlock_install_requires_verified (st beq leq deq : Int)
    (hst : inFix61 st) (hb : inFix61 beq) (hl : inFix61 leq) (hd : inFix61 deq) :
    os_vault_sm_os_vlt_sm_unlock_install_allow_typed st beq leq deq = 1 <->
    (st = 2 /\ beq = 1 /\ leq = 1 /\ deq = 1) := by
  unfold os_vault_sm_os_vlt_sm_unlock_install_allow_typed
  rw [W hst, W hb, W hl, W hd]
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  rw [w1, w2]
  by_cases h : st = 2 /\ beq = 1 /\ leq = 1 /\ deq = 1
  · rcases h with ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]
  · simp [h]

/-- S4.2: Single-flight unlock transitions: NONE(0)->OPEN(1)->VERIFIED(2)->0; OPEN ignores concurrent open(1) & install(3); lock/void(4) always clears to 0! -/
theorem S4_unlock_single_flight_and_void (st : Int) (hst : inFix61 st) :
    os_vault_sm_os_vlt_sm_unlock_next_state_typed 0 1 = 1 /\
    os_vault_sm_os_vlt_sm_unlock_next_state_typed 1 1 = 1 /\
    os_vault_sm_os_vlt_sm_unlock_next_state_typed 1 3 = 1 /\
    os_vault_sm_os_vlt_sm_unlock_next_state_typed 1 2 = 2 /\
    os_vault_sm_os_vlt_sm_unlock_next_state_typed 2 3 = 0 /\
    os_vault_sm_os_vlt_sm_unlock_next_state_typed st 4 = 0 := by
  unfold os_vault_sm_os_vlt_sm_unlock_next_state_typed
  rw [W hst]
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w3 : aFxWrap 3 = 3 := rfl
  have w4 : aFxWrap 4 = 4 := rfl
  rw [w0, w1, w2, w3, w4]; simp

/-- S4.3: Lock fence strictly advances lock_ep when < VLT_MAX_ID and latches TERMINAL(4) at VLT_MAX_ID; TERMINAL(4) is sticky! -/
theorem S4_lock_fence_advances_or_terminal (st lep : Int)
    (hst : inFix61 st) (hlep : 1 <= lep /\ lep <= VLT_MAX_ID) :
    (lep < VLT_MAX_ID -> os_vault_sm_os_vlt_sm_lock_next_ep_typed lep = lep + 1) /\
    (lep = VLT_MAX_ID -> os_vault_sm_os_vlt_sm_lock_next_state_typed st lep = 4 /\
                         os_vault_sm_os_vlt_sm_lock_next_ep_typed lep = VLT_MAX_ID) /\
    (st = 4 -> os_vault_sm_os_vlt_sm_lock_next_state_typed st lep = 4) := by
  have hlep61 : inFix61 lep := by unfold inFix61 VLT_MAX_ID at *; omega
  have w1 : aFxWrap 1 = 1 := rfl
  have w4 : aFxWrap 4 = 4 := rfl
  have wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    unfold os_vault_sm_os_vlt_sm_lock_next_ep_typed VLT_MAX_ID at *
    rw [W hlep61, w1, wmax]
    have hcond : (decide (lep >= 1) && decide (lep < 4503599627370495)) = true := by
      simp [show 1 <= lep from hlep.1, show lep < 4503599627370495 from hlt]
    simp [hcond]
    exact W_add hlep61 (by unfold inFix61; omega) (by unfold inFix61; omega)
  · intro heq
    subst heq
    unfold os_vault_sm_os_vlt_sm_lock_next_state_typed os_vault_sm_os_vlt_sm_lock_next_ep_typed VLT_MAX_ID
    rw [W hst, w4, wmax, w1]; simp
  · intro h4
    subst h4
    unfold os_vault_sm_os_vlt_sm_lock_next_state_typed
    rw [W hlep61, w4, wmax]; simp

-- ===========================================================================
-- S5: STORE-UNCERTAIN Fail-Closed Blocking & Digest-Only Recovery (No VMK)
-- ===========================================================================

/-- S5.1: STORE-UNCERTAIN(2), ABSENT(0), and CORRUPT(3) all block mutations/unlocks; ONLY READY(1) admits them! -/
theorem S5_store_mut_requires_ready (st : Int) (hst : inFix61 st) :
    os_vault_sm_os_vlt_sm_store_mut_allow_typed st = 1 <-> st = 1 := by
  unfold os_vault_sm_os_vlt_sm_store_mut_allow_typed
  have w1 : aFxWrap 1 = 1 := rfl
  rw [W hst, w1]; by_cases h : st = 1 <;> simp [h]

/-- S5.2: Indeterminate CAS(3) latches UNCERTAIN(2), which blocks mutations until digest-only reconcile(4) restores READY(1); CORRUPT(3) is absorbing! -/
theorem S5_store_uncertain_recovery_and_corrupt_absorbing (ev : Int) (hev : inFix61 ev) :
    os_vault_sm_os_vlt_sm_store_next_status_typed 1 3 = 2 /\
    os_vault_sm_os_vlt_sm_store_mut_allow_typed 2 = 0 /\
    os_vault_sm_os_vlt_sm_store_next_status_typed 2 2 = 2 /\
    os_vault_sm_os_vlt_sm_store_next_status_typed 2 4 = 1 /\
    os_vault_sm_os_vlt_sm_store_next_status_typed 3 ev = 3 := by
  unfold os_vault_sm_os_vlt_sm_store_next_status_typed os_vault_sm_os_vlt_sm_store_mut_allow_typed
  rw [W hev]
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w3 : aFxWrap 3 = 3 := rfl
  have w4 : aFxWrap 4 = 4 := rfl
  have w5 : aFxWrap 5 = 5 := rfl
  rw [w0, w1, w2, w3, w4, w5]; by_cases h5 : ev = 5 <;> simp [h5]

-- ===========================================================================
-- S6: Burn-Before-Decrypt Lease Quota Bound & Monotonic Passkey sign_count
-- ===========================================================================

/-- S6.1: Every lease debit preserves 0 <= used <= max_uses <= 8, deactivates on final use, and revoked forces active=0! -/
theorem S6_lease_debit_quota_invariant (act rev used maxu : Int)
    (hact : inFix61 act) (hrev : inFix61 rev)
    (hu : 0 <= used /\ used <= maxu) (hm : 1 <= maxu /\ maxu <= 8) :
    let used' := os_vault_sm_os_vlt_sm_lease_debit_used_typed act rev used maxu
    let act' := os_vault_sm_os_vlt_sm_lease_debit_active_typed act rev used maxu
    0 <= used' /\ used' <= maxu /\
    (rev ≠ 0 -> act' = 0 /\ used' = used) /\
    (used' = maxu -> act' = 0) := by
  dsimp only
  have hu61 : inFix61 used := by unfold inFix61; omega
  have hm61 : inFix61 maxu := by unfold inFix61; omega
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w8 : aFxWrap 8 = 8 := rfl
  unfold os_vault_sm_os_vlt_sm_lease_debit_used_typed os_vault_sm_os_vlt_sm_lease_debit_active_typed
  rw [W hact, W hrev, W hu61, W hm61, w0, w1, w8]
  by_cases hcond : act = 1 /\ rev = 0 /\ used < maxu
  · rcases hcond with ⟨ha1, hr0, hlt⟩
    have hadd : aFxAddInt used 1 = used + 1 := W_add hu61 (by unfold inFix61; omega) (by unfold inFix61; omega)
    have haddW : aFxWrap (used + 1) = used + 1 := W (by unfold inFix61; omega)
    rw [hadd, haddW]
    simp [ha1, hr0, hlt, hu.1, hm.1, hm.2]
    omega
  · have hfa : (decide (act = 1) && decide (rev = 0) && decide (used >= 0) && decide (maxu >= 1) && decide (maxu <= 8) && decide (used < maxu)) = false := by
      simp [hu.1, hm.1, hm.2]; omega
    simp only [hfa, Bool.false_eq_true, ↓reduceDIte]
    refine ⟨hu.1, hu.2, ?_, ?_⟩
    · intro hr; simp [hr]
    · intro heq
      by_cases hr : rev = 0
      · simp [hr, heq, hu.1, hm.1, hm.2]
      · simp [hr]

/-- S6.2 (Multi-step inductive quota ceiling): Over ANY k debits, a lease NEVER exceeds max_uses! -/
def runLeaseDebits (maxu : Int) : Nat -> (Int × Int × Int) -> (Int × Int × Int)
  | 0, st => st
  | k + 1, (act, rev, used) =>
    let u' := os_vault_sm_os_vlt_sm_lease_debit_used_typed act rev used maxu
    let a' := os_vault_sm_os_vlt_sm_lease_debit_active_typed act rev used maxu
    runLeaseDebits maxu k (a', rev, u')

theorem S6_lease_multi_step_never_exceeds_max (maxu : Int) (hm : 1 <= maxu /\ maxu <= 8) :
    ∀ k act rev used, (act = 0 \/ act = 1) -> (rev = 0 \/ rev = 1) -> (0 <= used /\ used <= maxu) ->
      let (_, _, u') := runLeaseDebits maxu k (act, rev, used)
      0 <= u' /\ u' <= maxu := by
  intro k
  induction k with
  | zero =>
    intro act rev used _ _ hu; exact hu
  | succ k ih =>
    intro act rev used hact hrev hu
    simp only [runLeaseDebits]
    have ha61 : inFix61 act := by unfold inFix61; rcases hact with rfl | rfl <;> omega
    have hr61 : inFix61 rev := by unfold inFix61; rcases hrev with rfl | rfl <;> omega
    have hstep := S6_lease_debit_quota_invariant act rev used maxu ha61 hr61 hu hm
    have ha' : os_vault_sm_os_vlt_sm_lease_debit_active_typed act rev used maxu = 0 \/
               os_vault_sm_os_vlt_sm_lease_debit_active_typed act rev used maxu = 1 := by
      unfold os_vault_sm_os_vlt_sm_lease_debit_active_typed
      split
      · exact Or.inl rfl
      · split
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exact Or.inl rfl
    exact ih _ rev _ ha' hrev ⟨hstep.1, hstep.2.1⟩

/-- S6.3: Passkey sign_count strictly increments when < 0xffffffff and fails closed (-1) at 0xffffffff! -/
theorem S6_passkey_sign_count_monotonic_and_bounded (sc : Int) (hsc : inFix61 sc) :
    (0 <= sc /\ sc < VLT_MAX_SIGN_COUNT -> os_vault_sm_os_vlt_sm_passkey_next_sc_typed sc = sc + 1) /\
    (sc = VLT_MAX_SIGN_COUNT -> os_vault_sm_os_vlt_sm_passkey_next_sc_typed sc = -1) /\
    (sc < 0 -> os_vault_sm_os_vlt_sm_passkey_next_sc_typed sc = -1) := by
  unfold os_vault_sm_os_vlt_sm_passkey_next_sc_typed VLT_MAX_SIGN_COUNT at *
  have w0 : aFxWrap 0 = 0 := rfl
  have wmax : aFxWrap 4294967295 = 4294967295 := rfl
  rw [W hsc, w0, wmax]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc : (decide (sc >= 0) && decide (sc < 4294967295)) = true := by
      simp [show 0 <= sc from h.1, show sc < 4294967295 from h.2]
    simp only [hc, ↓reduceDIte]
    exact W_add hsc (by unfold inFix61; omega) (by unfold inFix61; omega)
  · intro heq; subst heq; simp
  · intro hneg
    have hng : ¬ (sc >= 0) := by omega
    have hfc : (decide (sc >= 0) && decide (sc < 4294967295)) = false := by simp [hng]
    rw [hfc]; rfl

end OsVaultStateSafety
