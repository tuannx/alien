-- @alien-proof: extracted
/-
  OsUiHwSmSafety: universal Lean 4 safety, monotonicity, disjointness, and multi-step composition
  theorems for the R1+R2 AlienOS Desktop Shell wrapper state machines (P3 scanout & vblank custody,
  P7 EV-L input activation & truncation floor, P6 sensor power-epoch & speaker flush, and Lock-Fence
  handle disjointness & permanent dom=17 confinement).
  Proved directly over the mechanically extracted kernel OsUiHwSmExtracted (generated from
  lib/os/ui_hw_sm.aln by build/alien-lean).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsUiHwSmExtracted

open AlienPrelude
open OsUiHwSmExtracted

namespace OsUiHwSmSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- 61-bit signed fixnum range matching Alien runtime tagged fixnums.
def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

def SM_MAX_ID : Int := 4503599627370495
def SM_HANDLE_EVEN_MASK : Int := 4503599627370494
def SM_REV_HANDLE_BASE : Int := 1099511627776

private theorem aFxWrap_of_inFix61 {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  by_cases hge : 0 <= n
  . have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]
    split <;> omega
  . have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 =
          n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [<- h1]
      exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]
    split <;> omega

private theorem aFxWrap_inFix61 (n : Int) : inFix61 (aFxWrap n) := by
  unfold inFix61 aFxWrap aFxModVal aFxHalf
  dsimp only
  have hlo : 0 <= Int.emod n 2305843009213693952 := Int.emod_nonneg n (by omega)
  have hhi : Int.emod n 2305843009213693952 < 2305843009213693952 := Int.emod_lt_of_pos n (by omega)
  split <;> omega

private theorem aFxAddInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a + b)) :
    aFxAddInt a b = a + b := by
  unfold aFxAddInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem aFxSubInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a - b)) :
    aFxSubInt a b = a - b := by
  unfold aFxSubInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem aFxMulInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a * b)) :
    aFxMulInt a b = a * b := by
  unfold aFxMulInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem fdiv_two_eq_ediv {x : Int} (hx : 0 <= x) : Int.fdiv x 2 = x / 2 :=
  Int.fdiv_eq_ediv_of_nonneg x (by omega)

private theorem aFxDivInt_two_of_range (n : Int)
    (hlo : 2 <= aFxWrap n) (hhi : aFxWrap n <= 4503599627370495) :
    aFxDivInt n 2 = (aFxWrap n) / 2 /\
    1 <= (aFxWrap n) / 2 /\
    (aFxWrap n) / 2 <= 2251799813685247 := by
  have hf_eq : Int.fdiv (aFxWrap n) 2 = (aFxWrap n) / 2 := fdiv_two_eq_ediv (by omega)
  have hf_lo : 1 <= (aFxWrap n) / 2 := by omega
  have hf_hi : (aFxWrap n) / 2 <= 2251799813685247 := by omega
  have hf_in : inFix61 ((aFxWrap n) / 2) := by unfold inFix61; omega
  have hdiv : aFxDivInt n 2 = (aFxWrap n) / 2 := by
    unfold aFxDivInt
    have h2 : aFxWrap 2 = 2 := rfl
    rw [h2]
    dsimp only
    rw [hf_eq]
    have hne : ((2 : Int) == 0) = false := rfl
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    exact aFxWrap_of_inFix61 hf_in
  exact And.intro hdiv (And.intro hf_lo hf_hi)

private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w7 : aFxWrap 7 = 7 := rfl
private theorem w8 : aFxWrap 8 = 8 := rfl
private theorem w11 : aFxWrap 11 = 11 := rfl
private theorem w17 : aFxWrap 17 = 17 := rfl
private theorem w31 : aFxWrap 31 = 31 := rfl
private theorem w100 : aFxWrap 100 = 100 := rfl
private theorem w2000 : aFxWrap 2000 = 2000 := rfl
private theorem wrev : aFxWrap 1099511627776 = 1099511627776 := rfl
private theorem wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl

private theorem aFxAndInt_of_mask5 {a b : Int}
    (ha : 0 <= a /\ a <= 31) (hb : 0 <= b /\ b <= 31) :
    aFxAndInt a b = Int.ofNat (a.toNat &&& b.toNat) /\
    inFix61 (Int.ofNat (a.toNat &&& b.toNat)) := by
  have hma : Int.emod a aFxModVal = a := by
    unfold aFxModVal; exact Int.emod_eq_of_lt ha.1 (by omega)
  have hmb : Int.emod b aFxModVal = b := by
    unfold aFxModVal; exact Int.emod_eq_of_lt hb.1 (by omega)
  have hle : (a.toNat &&& b.toNat) <= a.toNat := Nat.and_le_left
  have ha_nat : a.toNat <= 31 := by omega
  have hle31 : (a.toNat &&& b.toNat) <= 31 := Nat.le_trans hle ha_nat
  have h0 : 0 <= Int.ofNat (a.toNat &&& b.toNat) := Int.natCast_nonneg _
  have h31 : Int.ofNat (a.toNat &&& b.toNat) <= 31 := Int.ofNat_le.mpr hle31
  have hin : inFix61 (Int.ofNat (a.toNat &&& b.toNat)) := by
    unfold inFix61; omega
  have heq : aFxAndInt a b = Int.ofNat (a.toNat &&& b.toNat) := by
    unfold aFxAndInt
    rw [hma, hmb]
    exact aFxWrap_of_inFix61 hin
  exact And.intro heq hin

-- ===========================================================================
-- Family 1: P3 Scanout & Vblank-Gap Custody (9 public theorems)
-- ===========================================================================

-- Exact characterization of the necessary P3 physical-custody precondition.
-- Full retirement in live os_ui_hw also requires retirable-subs membership and identity match.
theorem p3_release_sub_iff (sub_id last_hw pinned : Int)
    (h1 : inFix61 sub_id) (h2 : inFix61 last_hw) (h3 : inFix61 pinned) :
    os_ui_hw_sm_os_ui_sm_p3_can_release_sub_typed sub_id last_hw pinned = 1 <->
    (sub_id > 0 /\ Ne sub_id last_hw /\ pinned = 0) := by
  simp only [os_ui_hw_sm_os_ui_sm_p3_can_release_sub_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w0]
  split <;> simp_all <;> omega

-- Necessary physical-custody precondition: if sub_id is non-positive, hardware-latched, or
-- custody-pinned, release is refused (returns 0). Custody passing alone is not sufficient for retirement.
theorem p3_custody_required_for_release (sub_id last_hw pinned : Int)
    (h1 : inFix61 sub_id) (h2 : inFix61 last_hw) (h3 : inFix61 pinned)
    (hblock : sub_id <= 0 \/ sub_id = last_hw \/ Ne pinned 0) :
    os_ui_hw_sm_os_ui_sm_p3_can_release_sub_typed sub_id last_hw pinned = 0 := by
  simp only [os_ui_hw_sm_os_ui_sm_p3_can_release_sub_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w0]
  split <;> simp_all <;> omega

theorem p3_next_lock_latched_gen_resets_on_fault_or_quarantine
    (cur_gen ev_kind ev_gen fence_gen : Int)
    (h1 : inFix61 ev_kind)
    (hfault : ev_kind = 1 \/ ev_kind = 2) :
    os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen ev_kind ev_gen fence_gen = 0 := by
  simp only [os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed,
    aFxWrap_of_inFix61 h1, w1, w2]
  rcases hfault with rfl | rfl <;> simp

theorem p3_next_lock_latched_gen_latches_exact_fence
    (cur_gen ev_gen fence_gen : Int)
    (h1 : inFix61 ev_gen) (h2 : inFix61 fence_gen) :
    (ev_gen = fence_gen /\ fence_gen > 0 ->
      os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen 3 ev_gen fence_gen = fence_gen) /\
    ((Ne ev_gen fence_gen \/ fence_gen <= 0) ->
      os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen 3 ev_gen fence_gen = cur_gen) := by
  unfold os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w0, w1, w2, w3]
  constructor
  . intro hpair
    split
    . rename_i h12
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h12
      omega
    . split
      . rfl
      . rename_i h34
        exfalso; apply h34
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact And.intro (And.intro True.intro hpair.1) hpair.2
  . intro hbad
    split
    . rename_i h12
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h12
      omega
    . split
      . rename_i h34
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h34
        rcases hbad with hne | hle
        . exact absurd h34.1.2 hne
        . omega
      . rfl

theorem p3_complete_lock_iff (sess_st fence_gen latched_gen ks_gen : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 fence_gen)
    (h3 : inFix61 latched_gen) (h4 : inFix61 ks_gen) :
    os_ui_hw_sm_os_ui_sm_p3_can_complete_lock_typed sess_st fence_gen latched_gen ks_gen = 1 <->
    (sess_st = 3 /\ fence_gen > 0 /\ latched_gen = fence_gen /\ ks_gen = fence_gen) := by
  simp only [os_ui_hw_sm_os_ui_sm_p3_can_complete_lock_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
    w0, w3]
  split <;> simp_all <;> omega

theorem p3_fault_blocks_lock_completion_until_fresh_latch
    (sess_st cur_gen ev_kind ev_gen fence_gen ks_gen : Int)
    (hs : inFix61 sess_st) (hk : inFix61 ev_kind) (hf : inFix61 fence_gen) (hks : inFix61 ks_gen)
    (hfault : ev_kind = 1 \/ ev_kind = 2) (hpos : fence_gen > 0) :
    let after_fault :=
      os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen ev_kind ev_gen fence_gen
    os_ui_hw_sm_os_ui_sm_p3_can_complete_lock_typed sess_st fence_gen after_fault ks_gen = 0 /\
    (sess_st = 3 -> ks_gen = fence_gen ->
      let after_fresh :=
        os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed after_fault 3 fence_gen fence_gen
      os_ui_hw_sm_os_ui_sm_p3_can_complete_lock_typed sess_st fence_gen after_fresh ks_gen = 1) := by
  dsimp only
  have hzero :
      os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen ev_kind ev_gen fence_gen = 0 :=
    p3_next_lock_latched_gen_resets_on_fault_or_quarantine cur_gen ev_kind ev_gen fence_gen hk hfault
  rw [hzero]
  constructor
  . simp only [os_ui_hw_sm_os_ui_sm_p3_can_complete_lock_typed,
      aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hf, aFxWrap_of_inFix61 hks, w0, w3]
    split <;> simp_all <;> omega
  . intro hs3 hksf
    have hlatch :=
      (p3_next_lock_latched_gen_latches_exact_fence 0 fence_gen fence_gen hf hf).1 (And.intro rfl hpos)
    rw [hlatch]
    exact (p3_complete_lock_iff sess_st fence_gen fence_gen ks_gen hs hf hf hks).2
      (And.intro hs3 (And.intro hpos (And.intro rfl hksf)))

theorem p3_quarantine_gen_bumps_only_on_entry (qstate qgen enter_quar : Int)
    (h1 : inFix61 qstate) (h2 : inFix61 qgen) (h3 : inFix61 enter_quar) :
    ((enter_quar = 1 /\ Ne qstate 2 /\ Ne qstate 3 /\ 0 <= qgen /\ qgen < SM_MAX_ID) ->
      os_ui_hw_sm_os_ui_sm_p3_next_quarantine_gen_typed qstate qgen enter_quar = qgen + 1) /\
    ((enter_quar = 1 /\ Ne qstate 2 /\ Ne qstate 3 /\ (qgen < 0 \/ qgen >= SM_MAX_ID)) ->
      os_ui_hw_sm_os_ui_sm_p3_next_quarantine_gen_typed qstate qgen enter_quar = 0) /\
    ((Ne enter_quar 1 \/ qstate = 2 \/ qstate = 3) ->
      os_ui_hw_sm_os_ui_sm_p3_next_quarantine_gen_typed qstate qgen enter_quar = qgen) := by
  unfold os_ui_hw_sm_os_ui_sm_p3_next_quarantine_gen_typed SM_MAX_ID
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      w0, w1, w2, w3, wmax]
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hc
    have h1in : inFix61 1 := by unfold inFix61; omega
    have hnext : inFix61 (qgen + 1) := by unfold inFix61; omega
    have hadd : aFxAddInt qgen 1 = qgen + 1 := aFxAddInt_of_inFix61 h2 h1in hnext
    split
    . split
      . exact hadd
      . rename_i hr
        exfalso; apply hr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
    . rename_i ho
      exfalso; apply ho
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact And.intro (And.intro hc.1 hc.2.1) hc.2.2.1
  . intro hc
    split
    . split
      . rename_i hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        omega
      . rfl
    . rename_i ho
      exfalso; apply ho
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact And.intro (And.intro hc.1 hc.2.1) hc.2.2.1
  . intro hno
    split
    . rename_i ho
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at ho
      rcases hno with he | hq2 | hq3
      . exact absurd ho.1.1 he
      . exact absurd hq2 ho.1.2
      . exact absurd hq3 ho.2
    . rfl

theorem p3_quarantine_gen_monotonic_in_range (qstate qgen enter_quar : Int)
    (h1 : inFix61 qstate) (h2 : inFix61 qgen) (h3 : inFix61 enter_quar)
    (hrange : 0 <= qgen /\ qgen < SM_MAX_ID) :
    os_ui_hw_sm_os_ui_sm_p3_next_quarantine_gen_typed qstate qgen enter_quar >= qgen /\
    os_ui_hw_sm_os_ui_sm_p3_next_quarantine_gen_typed qstate qgen enter_quar <= SM_MAX_ID := by
  have h := p3_quarantine_gen_bumps_only_on_entry qstate qgen enter_quar h1 h2 h3
  by_cases hcond : enter_quar = 1 /\ Ne qstate 2 /\ Ne qstate 3
  . rw [h.1 (And.intro hcond.1 (And.intro hcond.2.1 (And.intro hcond.2.2 hrange)))]
    unfold SM_MAX_ID at hrange |-; omega
  . have hno : Ne enter_quar 1 \/ qstate = 2 \/ qstate = 3 := by
      by_cases he : enter_quar = 1
      . by_cases hq2 : qstate = 2
        . exact Or.inr (Or.inl hq2)
        . by_cases hq3 : qstate = 3
          . exact Or.inr (Or.inr hq3)
          . exact absurd (And.intro he (And.intro hq2 hq3)) hcond
      . exact Or.inl he
    rw [h.2.2 hno]
    unfold SM_MAX_ID at hrange |-; omega

theorem p3_recovery_allowed_iff (target_cls latched_cls qstate rec_tok exp_tok now_ms deadline_ms : Int)
    (h1 : inFix61 target_cls) (h2 : inFix61 latched_cls) (h3 : inFix61 qstate)
    (h4 : inFix61 rec_tok) (h5 : inFix61 exp_tok) (h6 : inFix61 now_ms) (h7 : inFix61 deadline_ms) :
    os_ui_hw_sm_os_ui_sm_p3_recovery_allowed_typed target_cls latched_cls qstate rec_tok exp_tok
      now_ms deadline_ms = 1 <->
    (qstate = 3 /\ target_cls > 0 /\ latched_cls = target_cls /\
     rec_tok > 0 /\ rec_tok = exp_tok /\
     0 <= now_ms /\ now_ms <= SM_MAX_ID /\
     0 <= deadline_ms /\ deadline_ms <= SM_MAX_ID /\
     now_ms <= deadline_ms) := by
  unfold SM_MAX_ID
  simp only [os_ui_hw_sm_os_ui_sm_p3_recovery_allowed_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
    aFxWrap_of_inFix61 h7, w0, w3, wmax]
  split <;> simp_all <;> omega

-- ===========================================================================
-- Family 2: P7 Input Activation & Observation-Interval Monotonicity (8 public theorems)
-- ===========================================================================

theorem p7_ev_kind_activating_iff (ev_kind : Int) (h : inFix61 ev_kind) :
    os_ui_hw_sm_os_ui_sm_p7_ev_kind_activating_typed ev_kind = 1 <->
    (ev_kind = 1 \/ ev_kind = 3 \/ ev_kind = 8) := by
  simp only [os_ui_hw_sm_os_ui_sm_p7_ev_kind_activating_typed,
    aFxWrap_of_inFix61 h, w1, w3, w8]
  split <;> simp_all <;> omega

-- Rejects live KEY-UP (2), PTR-UP (4), PTR-MOVE (5), PTR-WHEEL (6), TOUCH-UP (9), and all non-press kinds.
theorem p7_non_activating_kinds_never_activate (ev_kind lock_state t_lo t_hi delay_us floor wm_ok
    auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq : Int)
    (he : inFix61 ev_kind)
    (hbad : Ne ev_kind 1 /\ Ne ev_kind 3 /\ Ne ev_kind 8) :
    os_ui_hw_sm_os_ui_sm_p7_can_activate_typed ev_kind lock_state t_lo t_hi delay_us floor wm_ok
      auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq = 0 := by
  unfold os_ui_hw_sm_os_ui_sm_p7_can_activate_typed
  have hact0 : os_ui_hw_sm_os_ui_sm_p7_ev_kind_activating_typed ev_kind = 0 := by
    unfold os_ui_hw_sm_os_ui_sm_p7_ev_kind_activating_typed
    rw [aFxWrap_of_inFix61 he, w1, w3, w8]
    split
    . rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      omega
    . rfl
  rw [hact0, w0, w1]
  split
  . rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  . rfl

theorem p7_can_activate_iff (ev_kind lock_state t_lo t_hi delay_us floor wm_ok
    auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq : Int)
    (h1 : inFix61 ev_kind) (h2 : inFix61 lock_state) (h3 : inFix61 t_lo) (h4 : inFix61 t_hi)
    (h5 : inFix61 delay_us) (h6 : inFix61 floor) (h7 : inFix61 wm_ok) (h8 : inFix61 auth_ok)
    (h9 : inFix61 auth_gen_ok) (h10 : inFix61 att_ep) (h11 : inFix61 active_ep)
    (h12 : inFix61 held_mask) (h13 : inFix61 act_seq) (h14 : inFix61 bound_seq)
    (hwin : inFix61 (t_lo - delay_us)) :
    os_ui_hw_sm_os_ui_sm_p7_can_activate_typed ev_kind lock_state t_lo t_hi delay_us floor wm_ok
      auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq = 1 <->
    ((ev_kind = 1 \/ ev_kind = 3 \/ ev_kind = 8) /\
     lock_state = 1 /\ t_lo <= t_hi /\ delay_us >= 0 /\
     (floor <= 0 \/ t_lo - delay_us > floor) /\
     wm_ok = 1 /\ auth_ok = 1 /\ auth_gen_ok = 1 /\
     att_ep > 0 /\ att_ep = active_ep /\ held_mask = 0 /\
     act_seq > 0 /\ act_seq = bound_seq) := by
  unfold os_ui_hw_sm_os_ui_sm_p7_can_activate_typed
  unfold os_ui_hw_sm_os_ui_sm_p7_ev_kind_activating_typed
  have hsub : aFxSubInt t_lo delay_us = t_lo - delay_us := aFxSubInt_of_inFix61 h3 h5 hwin
  rw [hsub, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9,
      aFxWrap_of_inFix61 h10, aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 h12,
      aFxWrap_of_inFix61 h13, aFxWrap_of_inFix61 h14, aFxWrap_of_inFix61 hwin,
      w0, w1, w3, w8]
  by_cases hk : ev_kind = 1 \/ ev_kind = 3 \/ ev_kind = 8
  . have hkt :
        (if _h : (((decide (ev_kind = 1) || decide (ev_kind = 3)) || decide (ev_kind = 8)) = true)
         then (1 : Int) else 0) = 1 := by
      split
      . rfl
      . rename_i hno; exfalso; apply hno
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases hk with h1e | h3e | h8e
        . exact Or.inl (Or.inl h1e)
        . exact Or.inl (Or.inr h3e)
        . exact Or.inr h8e
    rw [hkt, w1]
    split
    . rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      constructor
      . intro _
        refine And.intro hk (And.intro hc.1.1.1.1.1.1.1.1.1.1.1.2
          (And.intro hc.1.1.1.1.1.1.1.1.1.1.2 (And.intro hc.1.1.1.1.1.1.1.1.1.2
          (And.intro hc.1.1.1.1.1.1.1.1.2 (And.intro hc.1.1.1.1.1.1.1.2
          (And.intro hc.1.1.1.1.1.1.2 (And.intro hc.1.1.1.1.1.2
          (And.intro hc.1.1.1.1.2 (And.intro hc.1.1.1.2 (And.intro hc.1.1.2
          (And.intro hc.1.2 hc.2)))))))))))
      . intro _; rfl
    . rename_i hno
      constructor
      . intro h01; omega
      . intro hall; exfalso; apply hno
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
          (And.intro (And.intro (And.intro (And.intro True.intro hall.2.1) hall.2.2.1)
          hall.2.2.2.1) hall.2.2.2.2.1) hall.2.2.2.2.2.1) hall.2.2.2.2.2.2.1)
          hall.2.2.2.2.2.2.2.1) hall.2.2.2.2.2.2.2.2.1) hall.2.2.2.2.2.2.2.2.2.1)
          hall.2.2.2.2.2.2.2.2.2.2.1) hall.2.2.2.2.2.2.2.2.2.2.2.1) hall.2.2.2.2.2.2.2.2.2.2.2.2
  . have hkf :
        (if _h : (((decide (ev_kind = 1) || decide (ev_kind = 3)) || decide (ev_kind = 8)) = true)
         then (1 : Int) else 0) = 0 := by
      split
      . rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        exfalso; apply hk
        rcases hc with (h1e | h3e) | h8e
        . exact Or.inl h1e
        . exact Or.inr (Or.inl h3e)
        . exact Or.inr (Or.inr h8e)
      . rfl
    rw [hkf, w0]
    split
    . rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    . constructor
      . intro h01; omega
      . intro hall; exact absurd hall.1 hk

theorem p7_can_activate_requires_lock_watermark_quiet_auth_epoch_seq
    (ev_kind lock_state t_lo t_hi delay_us floor wm_ok auth_ok auth_gen_ok att_ep
     active_ep held_mask act_seq bound_seq : Int)
    (h1 : inFix61 ev_kind) (h2 : inFix61 lock_state) (h3 : inFix61 t_lo) (h4 : inFix61 t_hi)
    (h5 : inFix61 delay_us) (h6 : inFix61 floor) (h7 : inFix61 wm_ok) (h8 : inFix61 auth_ok)
    (h9 : inFix61 auth_gen_ok) (h10 : inFix61 att_ep) (h11 : inFix61 active_ep)
    (h12 : inFix61 held_mask) (h13 : inFix61 act_seq) (h14 : inFix61 bound_seq)
    (hwin : inFix61 (t_lo - delay_us))
    (hfail : Ne lock_state 1 \/ t_lo > t_hi \/ delay_us < 0 \/ Ne wm_ok 1 \/
             Ne auth_ok 1 \/ Ne auth_gen_ok 1 \/ att_ep <= 0 \/ Ne att_ep active_ep \/
             Ne held_mask 0 \/ act_seq <= 0 \/ Ne act_seq bound_seq) :
    os_ui_hw_sm_os_ui_sm_p7_can_activate_typed ev_kind lock_state t_lo t_hi delay_us floor wm_ok
      auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq = 0 := by
  have hiff := p7_can_activate_iff ev_kind lock_state t_lo t_hi delay_us floor wm_ok
    auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hwin
  have hne1 : Ne (os_ui_hw_sm_os_ui_sm_p7_can_activate_typed ev_kind lock_state t_lo t_hi delay_us
      floor wm_ok auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq) 1 := by
    intro heq
    have hcond := hiff.1 heq
    rcases hfail with hls | hti | hdl | hwm | ha | hag | hae | hne | hhm | has | hsb
    . exact hls hcond.2.1
    . omega
    . omega
    . exact hwm hcond.2.2.2.2.2.1
    . exact ha hcond.2.2.2.2.2.2.1
    . exact hag hcond.2.2.2.2.2.2.2.1
    . omega
    . exact hne hcond.2.2.2.2.2.2.2.2.2.1
    . exact hhm hcond.2.2.2.2.2.2.2.2.2.2.1
    . omega
    . exact hsb hcond.2.2.2.2.2.2.2.2.2.2.2.2
  unfold os_ui_hw_sm_os_ui_sm_p7_can_activate_typed at hne1 |-
  split
  . exfalso; exact hne1 (by split <;> simp_all)
  . rfl

-- Live SAK states 0..7: terminal states {1, 2, 4, 5, 6, 7} clear active; PENDING (0), UNCLAIMED (3),
-- and out-of-range states preserve cur_active.
theorem p7_sak_reclaim_terminal_only (cur_active sak_state : Int) (h : inFix61 sak_state) :
    ((1 <= sak_state /\ sak_state <= 7 /\ Ne sak_state 3) ->
      os_ui_hw_sm_os_ui_sm_p7_sak_reclaim_active_typed cur_active sak_state = 0) /\
    ((sak_state < 1 \/ sak_state > 7 \/ sak_state = 3) ->
      os_ui_hw_sm_os_ui_sm_p7_sak_reclaim_active_typed cur_active sak_state = cur_active) := by
  unfold os_ui_hw_sm_os_ui_sm_p7_sak_reclaim_active_typed
  rw [aFxWrap_of_inFix61 h, w1, w3, w7]
  constructor
  . intro hterm
    split
    . rfl
    . rename_i hno
      exfalso; apply hno
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact And.intro (And.intro (by omega) (by omega)) hterm.2.2
  . intro hnon
    split
    . rename_i hyes
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hyes
      omega
    . rfl

theorem p7_trunc_floor_monotonic (cur_floor evicted_t_lo : Int)
    (h1 : inFix61 cur_floor) (h2 : inFix61 evicted_t_lo) :
    os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor evicted_t_lo >= cur_floor /\
    os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor evicted_t_lo >= evicted_t_lo := by
  simp only [os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2]
  split <;> omega

theorem p7_trunc_floor_two_step_monotonic (cur_floor ev1 ev2 : Int)
    (h1 : inFix61 cur_floor) (h2 : inFix61 ev1) (h3 : inFix61 ev2) :
    let f1 := os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor ev1
    let f2 := os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed f1 ev2
    f2 >= cur_floor /\ f2 >= ev1 /\ f2 >= ev2 := by
  dsimp only
  have hf1_in : inFix61 (os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor ev1) := by
    simp only [os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed,
      aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2]
    split
    . exact h2
    . exact h1
  have hm1 := p7_trunc_floor_monotonic cur_floor ev1 h1 h2
  have hm2 := p7_trunc_floor_monotonic
    (os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor ev1) ev2 hf1_in h3
  omega

-- Multi-step composition: evicting a positive timestamp (or holding a positive floor) whose quiet
-- window overlaps t_lo - delay_us <= floor blocks activation.
theorem p7_eviction_blocks_pre_floor_activation
    (ev_kind lock_state t_lo t_hi delay_us cur_floor evicted_t_lo wm_ok auth_ok auth_gen_ok
     att_ep active_ep held_mask act_seq bound_seq : Int)
    (h1 : inFix61 ev_kind) (h2 : inFix61 lock_state) (h3 : inFix61 t_lo) (h4 : inFix61 t_hi)
    (h5 : inFix61 delay_us) (h6 : inFix61 cur_floor) (h7 : inFix61 evicted_t_lo)
    (h8 : inFix61 wm_ok) (h9 : inFix61 auth_ok) (h10 : inFix61 auth_gen_ok)
    (h11 : inFix61 att_ep) (h12 : inFix61 active_ep) (h13 : inFix61 held_mask)
    (h14 : inFix61 act_seq) (h15 : inFix61 bound_seq) (hwin : inFix61 (t_lo - delay_us))
    (hpre : (evicted_t_lo > 0 /\ t_lo - delay_us <= evicted_t_lo) \/
            (cur_floor > 0 /\ t_lo - delay_us <= cur_floor)) :
    let new_floor := os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor evicted_t_lo
    os_ui_hw_sm_os_ui_sm_p7_can_activate_typed ev_kind lock_state t_lo t_hi delay_us new_floor
      wm_ok auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq = 0 := by
  dsimp only
  have hnf_in : inFix61 (os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor evicted_t_lo) := by
    simp only [os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed,
      aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7]
    split
    . exact h7
    . exact h6
  have hm := p7_trunc_floor_monotonic cur_floor evicted_t_lo h6 h7
  have hpos_le :
      os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor evicted_t_lo > 0 /\
      t_lo - delay_us <= os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor evicted_t_lo := by
    omega
  have hiff := p7_can_activate_iff ev_kind lock_state t_lo t_hi delay_us
    (os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor evicted_t_lo)
    wm_ok auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq
    h1 h2 h3 h4 h5 hnf_in h8 h9 h10 h11 h12 h13 h14 h15 hwin
  have hne1 : Ne (os_ui_hw_sm_os_ui_sm_p7_can_activate_typed ev_kind lock_state t_lo t_hi delay_us
      (os_ui_hw_sm_os_ui_sm_p7_next_trunc_floor_typed cur_floor evicted_t_lo)
      wm_ok auth_ok auth_gen_ok att_ep active_ep held_mask act_seq bound_seq) 1 := by
    intro heq
    have hcond := hiff.1 heq
    have hfl := hcond.2.2.2.2.1
    omega
  unfold os_ui_hw_sm_os_ui_sm_p7_can_activate_typed at hne1 |-
  split
  . exfalso; exact hne1 (by split <;> simp_all)
  . rfl

-- ===========================================================================
-- Family 3: P6 Sensor Power-Epoch, Permit Renewal & Speaker Flush (10 public theorems)
-- ===========================================================================

theorem p6_power_loss_epoch_checked_successor (cur_ep : Int) (h1 : inFix61 cur_ep) :
    ((0 <= cur_ep /\ cur_ep < SM_MAX_ID) ->
      os_ui_hw_sm_os_ui_sm_p6_on_power_loss_epoch_typed cur_ep = cur_ep + 1 /\
      os_ui_hw_sm_os_ui_sm_p6_on_power_loss_epoch_typed cur_ep > cur_ep) /\
    ((cur_ep < 0 \/ cur_ep >= SM_MAX_ID) ->
      os_ui_hw_sm_os_ui_sm_p6_on_power_loss_epoch_typed cur_ep = 0) := by
  unfold os_ui_hw_sm_os_ui_sm_p6_on_power_loss_epoch_typed SM_MAX_ID
  rw [aFxWrap_of_inFix61 h1, w0, wmax]
  constructor
  . intro hok
    have h1in : inFix61 1 := by unfold inFix61; omega
    have hnext : inFix61 (cur_ep + 1) := by unfold inFix61; omega
    have hadd := aFxAddInt_of_inFix61 h1 h1in hnext
    split
    . rw [hadd]; omega
    . rename_i hno
      exfalso; apply hno
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  . intro hbad
    split
    . rename_i hyes
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hyes
      omega
    . rfl

-- Broker os_media power-state resync enum: closed range 0..3.
theorem p6_resync_valid_state_iff (reported_state : Int) (h : inFix61 reported_state) :
    os_ui_hw_sm_os_ui_sm_p6_resync_valid_state_typed reported_state = 1 <->
    (0 <= reported_state /\ reported_state <= 3) := by
  simp only [os_ui_hw_sm_os_ui_sm_p6_resync_valid_state_typed,
    aFxWrap_of_inFix61 h, w0, w3]
  split <;> simp_all <;> omega

-- HW os_ui_hw / os_hal_sensor PowerStateMsg wire enum: closed range 0..2.
theorem p6_hw_power_state_valid_iff (reported_state : Int) (h : inFix61 reported_state) :
    os_ui_hw_sm_os_ui_sm_p6_hw_power_state_valid_typed reported_state = 1 <->
    (0 <= reported_state /\ reported_state <= 2) := by
  simp only [os_ui_hw_sm_os_ui_sm_p6_hw_power_state_valid_typed,
    aFxWrap_of_inFix61 h, w0, w2]
  split <;> simp_all <;> omega

theorem p6_can_renew_permit_iff (qstate ren_en latched_ind pow_ep perm_ep hb_fresh
    rev_gen_ok pow_res led_fresh : Int)
    (h1 : inFix61 qstate) (h2 : inFix61 ren_en) (h3 : inFix61 latched_ind)
    (h4 : inFix61 pow_ep) (h5 : inFix61 perm_ep) (h6 : inFix61 hb_fresh)
    (h7 : inFix61 rev_gen_ok) (h8 : inFix61 pow_res) (h9 : inFix61 led_fresh) :
    os_ui_hw_sm_os_ui_sm_p6_can_renew_permit_typed qstate ren_en latched_ind pow_ep perm_ep
      hb_fresh rev_gen_ok pow_res led_fresh = 1 <->
    (qstate = 0 /\ ren_en = 1 /\ latched_ind = 1 /\ pow_ep > 0 /\ perm_ep = pow_ep /\
     hb_fresh = 1 /\ rev_gen_ok = 1 /\ pow_res = 1 /\ led_fresh = 1) := by
  unfold os_ui_hw_sm_os_ui_sm_p6_can_renew_permit_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9, w0, w1]
  split <;> simp_all <;> omega

theorem p6_renew_permit_blocked_by_guard_failure
    (qstate ren_en latched_ind pow_ep perm_ep hb_fresh rev_gen_ok pow_res led_fresh : Int)
    (h1 : inFix61 qstate) (h2 : inFix61 ren_en) (h3 : inFix61 latched_ind)
    (h4 : inFix61 pow_ep) (h5 : inFix61 perm_ep) (h6 : inFix61 hb_fresh)
    (h7 : inFix61 rev_gen_ok) (h8 : inFix61 pow_res) (h9 : inFix61 led_fresh)
    (hfail : Ne qstate 0 \/ Ne ren_en 1 \/ Ne latched_ind 1 \/ pow_ep <= 0 \/
             Ne perm_ep pow_ep \/ Ne hb_fresh 1 \/ Ne rev_gen_ok 1 \/
             Ne pow_res 1 \/ Ne led_fresh 1) :
    os_ui_hw_sm_os_ui_sm_p6_can_renew_permit_typed qstate ren_en latched_ind pow_ep perm_ep
      hb_fresh rev_gen_ok pow_res led_fresh = 0 := by
  unfold os_ui_hw_sm_os_ui_sm_p6_can_renew_permit_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9, w0, w1]
  split <;> simp_all <;> omega

-- Multi-step composition: power loss blocks stale permit renewal both on normal +1 bump AND on 52-bit exhaustion (0).
theorem p6_power_loss_blocks_stale_permit_renewal
    (qstate ren_en latched_ind cur_ep hb_fresh rev_gen_ok pow_res led_fresh : Int)
    (h1 : inFix61 qstate) (h2 : inFix61 ren_en) (h3 : inFix61 latched_ind)
    (h4 : inFix61 cur_ep) (h5 : inFix61 hb_fresh)
    (h6 : inFix61 rev_gen_ok) (h7 : inFix61 pow_res) (h8 : inFix61 led_fresh) :
    let new_ep := os_ui_hw_sm_os_ui_sm_p6_on_power_loss_epoch_typed cur_ep
    os_ui_hw_sm_os_ui_sm_p6_can_renew_permit_typed qstate ren_en latched_ind new_ep cur_ep
      hb_fresh rev_gen_ok pow_res led_fresh = 0 := by
  dsimp only
  have hsucc := p6_power_loss_epoch_checked_successor cur_ep h4
  by_cases hok : 0 <= cur_ep /\ cur_ep < SM_MAX_ID
  . have hinc := (hsucc.1 hok).1
    have h4n : inFix61 (cur_ep + 1) := by unfold SM_MAX_ID at hok; unfold inFix61; omega
    rw [hinc]
    exact p6_renew_permit_blocked_by_guard_failure
      qstate ren_en latched_ind (cur_ep + 1) cur_ep hb_fresh rev_gen_ok pow_res led_fresh
      h1 h2 h3 h4n h4 h5 h6 h7 h8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  . have hbad : cur_ep < 0 \/ cur_ep >= SM_MAX_ID := by omega
    have hzero := hsucc.2 hbad
    have h0in : inFix61 0 := by unfold inFix61; omega
    rw [hzero]
    exact p6_renew_permit_blocked_by_guard_failure
      qstate ren_en latched_ind 0 cur_ep hb_fresh rev_gen_ok pow_res led_fresh
      h1 h2 h3 h0in h4 h5 h6 h7 h8 (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

theorem p6_can_deliver_sample_iff (del_en sample_ep cur_ep perm_act pow_res : Int)
    (h1 : inFix61 del_en) (h2 : inFix61 sample_ep) (h3 : inFix61 cur_ep)
    (h4 : inFix61 perm_act) (h5 : inFix61 pow_res) :
    os_ui_hw_sm_os_ui_sm_p6_can_deliver_sample_typed del_en sample_ep cur_ep perm_act pow_res = 1 <->
    (del_en = 1 /\ perm_act = 1 /\ pow_res = 1 /\ cur_ep > 0 /\ sample_ep = cur_ep) := by
  simp only [os_ui_hw_sm_os_ui_sm_p6_can_deliver_sample_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1]
  split <;> simp_all <;> omega

-- Multi-step composition: power loss blocks stale sample delivery on both normal bump AND exhaustion.
theorem p6_power_loss_blocks_stale_sample_delivery (del_en cur_ep perm_act pow_res : Int)
    (h1 : inFix61 del_en) (h2 : inFix61 cur_ep) (h3 : inFix61 perm_act) (h4 : inFix61 pow_res) :
    let new_ep := os_ui_hw_sm_os_ui_sm_p6_on_power_loss_epoch_typed cur_ep
    os_ui_hw_sm_os_ui_sm_p6_can_deliver_sample_typed del_en cur_ep new_ep perm_act pow_res = 0 := by
  dsimp only
  have hsucc := p6_power_loss_epoch_checked_successor cur_ep h2
  by_cases hok : 0 <= cur_ep /\ cur_ep < SM_MAX_ID
  . have hinc := (hsucc.1 hok).1
    have h2n : inFix61 (cur_ep + 1) := by unfold SM_MAX_ID at hok; unfold inFix61; omega
    rw [hinc]
    unfold os_ui_hw_sm_os_ui_sm_p6_can_deliver_sample_typed
    rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h2n,
        aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, w0, w1]
    split
    . rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    . rfl
  . have hbad : cur_ep < 0 \/ cur_ep >= SM_MAX_ID := by omega
    have hzero := hsucc.2 hbad
    rw [hzero]
    unfold os_ui_hw_sm_os_ui_sm_p6_can_deliver_sample_typed
    rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
        aFxWrap_of_inFix61 h4, w0, w1]
    split
    . rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    . rfl

theorem p6_can_enqueue_speaker_iff (sess_st flush_act framed_ro spk_quar out_conf
    spk_gen cur_spk_gen : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 flush_act) (h3 : inFix61 framed_ro)
    (h4 : inFix61 spk_quar) (h5 : inFix61 out_conf)
    (h6 : inFix61 spk_gen) (h7 : inFix61 cur_spk_gen) :
    os_ui_hw_sm_os_ui_sm_p6_can_enqueue_speaker_typed sess_st flush_act framed_ro spk_quar
      out_conf spk_gen cur_spk_gen = 1 <->
    (sess_st = 1 /\ flush_act = 0 /\ framed_ro = 0 /\ spk_quar = 0 /\ out_conf = 1 /\
     cur_spk_gen > 0 /\ spk_gen = cur_spk_gen) := by
  simp only [os_ui_hw_sm_os_ui_sm_p6_can_enqueue_speaker_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
    aFxWrap_of_inFix61 h7, w0, w1]
  split <;> simp_all <;> omega

theorem p6_speaker_blocked_when_fenced_flushing_unconfined_or_stale
    (sess_st flush_act framed_ro spk_quar out_conf spk_gen cur_spk_gen : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 flush_act) (h3 : inFix61 framed_ro)
    (h4 : inFix61 spk_quar) (h5 : inFix61 out_conf)
    (h6 : inFix61 spk_gen) (h7 : inFix61 cur_spk_gen)
    (hfail : Ne sess_st 1 \/ Ne flush_act 0 \/ Ne framed_ro 0 \/ Ne spk_quar 0 \/
             Ne out_conf 1 \/ cur_spk_gen <= 0 \/ Ne spk_gen cur_spk_gen) :
    os_ui_hw_sm_os_ui_sm_p6_can_enqueue_speaker_typed sess_st flush_act framed_ro spk_quar
      out_conf spk_gen cur_spk_gen = 0 := by
  simp only [os_ui_hw_sm_os_ui_sm_p6_can_enqueue_speaker_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
    aFxWrap_of_inFix61 h7, w0, w1]
  split <;> simp_all <;> omega

-- ===========================================================================
-- Family 4: Lock-Fence DAG, Disjoint Handle Namespaces & Confinement (12 public theorems)
-- ===========================================================================

theorem lf_supervised_rev_handle_range (seq : Int) (h1 : inFix61 seq) :
    ((0 <= seq /\ seq < SM_REV_HANDLE_BASE) ->
      os_ui_hw_sm_os_ui_sm_lf_supervised_rev_handle_typed seq = SM_REV_HANDLE_BASE + seq /\
      SM_REV_HANDLE_BASE <= os_ui_hw_sm_os_ui_sm_lf_supervised_rev_handle_typed seq /\
      os_ui_hw_sm_os_ui_sm_lf_supervised_rev_handle_typed seq < 2 * SM_REV_HANDLE_BASE) /\
    ((seq < 0 \/ seq >= SM_REV_HANDLE_BASE) ->
      os_ui_hw_sm_os_ui_sm_lf_supervised_rev_handle_typed seq = 0) := by
  unfold os_ui_hw_sm_os_ui_sm_lf_supervised_rev_handle_typed SM_REV_HANDLE_BASE
  rw [aFxWrap_of_inFix61 h1, w0, wrev]
  constructor
  . intro hok
    have hbase : inFix61 1099511627776 := by unfold inFix61; omega
    have hsum : inFix61 (1099511627776 + seq) := by unfold inFix61; omega
    have hadd : aFxAddInt 1099511627776 seq = 1099511627776 + seq :=
      aFxAddInt_of_inFix61 hbase h1 hsum
    split
    . rw [hadd]; omega
    . rename_i hno
      exfalso; apply hno
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  . intro hbad
    split
    . rename_i hyes
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hyes
      omega
    . rfl

theorem lf_cap_handle_valid_iff (h : Int) (hh : inFix61 h) :
    os_ui_hw_sm_os_ui_sm_lf_cap_handle_valid_typed h = 1 <->
    (1 <= h /\ h < SM_REV_HANDLE_BASE) := by
  simp only [os_ui_hw_sm_os_ui_sm_lf_cap_handle_valid_typed,
    aFxWrap_of_inFix61 hh, w1, wrev, SM_REV_HANDLE_BASE]
  split <;> simp_all <;> omega

theorem lf_rev_handle_disjoint_from_cap_handle (seq h : Int)
    (hs : inFix61 seq) (hh : inFix61 h) :
    os_ui_hw_sm_os_ui_sm_lf_cap_handle_valid_typed
      (os_ui_hw_sm_os_ui_sm_lf_supervised_rev_handle_typed seq) = 0 /\
    (os_ui_hw_sm_os_ui_sm_lf_cap_handle_valid_typed h = 1 ->
      Ne (os_ui_hw_sm_os_ui_sm_lf_supervised_rev_handle_typed seq) h) := by
  have hrev := lf_supervised_rev_handle_range seq hs
  have hcap := lf_cap_handle_valid_iff h hh
  by_cases hok : 0 <= seq /\ seq < SM_REV_HANDLE_BASE
  . have hval := (hrev.1 hok).1
    have hlo := (hrev.1 hok).2.1
    have hhi := (hrev.1 hok).2.2
    rw [hval]
    have hsum_in : inFix61 (SM_REV_HANDLE_BASE + seq) := by
      unfold inFix61 SM_REV_HANDLE_BASE at hok |-; omega
    have hcap0 :
        os_ui_hw_sm_os_ui_sm_lf_cap_handle_valid_typed (SM_REV_HANDLE_BASE + seq) = 0 := by
      unfold os_ui_hw_sm_os_ui_sm_lf_cap_handle_valid_typed
      rw [aFxWrap_of_inFix61 hsum_in, w1, wrev]
      unfold SM_REV_HANDLE_BASE at hok |-
      split
      . rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        omega
      . rfl
    refine And.intro hcap0 ?_
    intro hvalid
    have hrange := hcap.1 hvalid
    unfold SM_REV_HANDLE_BASE at hrange hlo |-
    omega
  . have hbad : seq < 0 \/ seq >= SM_REV_HANDLE_BASE := by omega
    have hval := hrev.2 hbad
    rw [hval]
    refine And.intro (by decide) ?_
    intro hvalid
    have hrange := hcap.1 hvalid
    omega

-- Unconditional exact range & parity bounds for desktop_wasm MAC handles:
-- host handles are always odd in [3, 2^52 - 1]; app handles are always even in [2, 2^52 - 2].
theorem lf_mac_handle_ranges (raw : Int) :
    (3 <= os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed raw /\
     os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed raw <= SM_MAX_ID /\
     (os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed raw) % 2 = 1) /\
    (2 <= os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed raw /\
     os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed raw <= SM_HANDLE_EVEN_MASK /\
     (os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed raw) % 2 = 0) := by
  unfold SM_MAX_ID SM_HANDLE_EVEN_MASK
  constructor
  . unfold os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed
    rw [w2, wmax]
    split
    . omega
    . split
      . omega
      . rename_i hge hle
        have hdiv := aFxDivInt_two_of_range raw (by omega) (by omega)
        rw [hdiv.1]
        have h2in : inFix61 2 := by unfold inFix61; omega
        have h1in : inFix61 1 := by unfold inFix61; omega
        have hqin : inFix61 ((aFxWrap raw) / 2) := by unfold inFix61; omega
        have h2qin : inFix61 (2 * ((aFxWrap raw) / 2)) := by unfold inFix61; omega
        have h2q1in : inFix61 (2 * ((aFxWrap raw) / 2) + 1) := by unfold inFix61; omega
        rw [aFxMulInt_of_inFix61 h2in hqin h2qin, aFxAddInt_of_inFix61 h2qin h1in h2q1in]
        omega
  . unfold os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed
    rw [w2, wmax]
    split
    . omega
    . split
      . omega
      . rename_i hge hle
        have hdiv := aFxDivInt_two_of_range raw (by omega) (by omega)
        rw [hdiv.1]
        have h2in : inFix61 2 := by unfold inFix61; omega
        have hqin : inFix61 ((aFxWrap raw) / 2) := by unfold inFix61; omega
        have h2qin : inFix61 (2 * ((aFxWrap raw) / 2)) := by unfold inFix61; omega
        rw [aFxMulInt_of_inFix61 h2in hqin h2qin]
        omega

-- Unconditional disjointness: no host MAC handle can ever equal any app MAC handle.
theorem lf_host_app_mac_handles_disjoint (a b : Int) :
    Ne (os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed a)
       (os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed b) := by
  have ha := (lf_mac_handle_ranges a).1.2.2
  have hb := (lf_mac_handle_ranges b).2.2.2
  omega

-- Injectivity on non-clamped even indices k in [1, 2^51 - 1] (k = 0 intentionally clamps to {3, 2}).
theorem lf_mac_handles_injective_non_clamped (k1 k2 : Int)
    (h1 : 1 <= k1 /\ k1 <= 2251799813685247)
    (h2 : 1 <= k2 /\ k2 <= 2251799813685247) :
    (os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed (2 * k1) =
      os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed (2 * k2) -> k1 = k2) /\
    (os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed (2 * k1) =
      os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed (2 * k2) -> k1 = k2) := by
  have eval_both : forall k : Int, 1 <= k /\ k <= 2251799813685247 ->
      os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed (2 * k) = 2 * k + 1 /\
      os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed (2 * k) = 2 * k := by
    intro k hk
    have h2k_in : inFix61 (2 * k) := by unfold inFix61; omega
    have hw2k : aFxWrap (2 * k) = 2 * k := aFxWrap_of_inFix61 h2k_in
    have hdiv := aFxDivInt_two_of_range (2 * k) (by omega) (by omega)
    have hq : (aFxWrap (2 * k)) / 2 = k := by rw [hw2k]; omega
    have h2in : inFix61 2 := by unfold inFix61; omega
    have h1in : inFix61 1 := by unfold inFix61; omega
    have hkin : inFix61 k := by unfold inFix61; omega
    have h2k1_in : inFix61 (2 * k + 1) := by unfold inFix61; omega
    constructor
    . unfold os_ui_hw_sm_os_ui_sm_lf_mac_host_handle_typed
      rw [hw2k, w2, wmax]
      split
      . omega
      . split
        . omega
        . rw [hdiv.1, hq, aFxMulInt_of_inFix61 h2in hkin h2k_in,
              aFxAddInt_of_inFix61 h2k_in h1in h2k1_in]
    . unfold os_ui_hw_sm_os_ui_sm_lf_mac_app_handle_typed
      rw [hw2k, w2, wmax]
      split
      . omega
      . split
        . omega
        . rw [hdiv.1, hq, aFxMulInt_of_inFix61 h2in hkin h2k_in]
  have e1 := eval_both k1 h1
  have e2 := eval_both k2 h2
  rw [e1.1, e2.1, e1.2, e2.2]
  constructor <;> omega

-- Exact preliminary fence gate for receipt burn (live os_ui_hw also checks P8 STABLE/version/value).
theorem lf_can_burn_receipt_iff (sess_st qstate framed_ro receipt_valid : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 qstate)
    (h3 : inFix61 framed_ro) (h4 : inFix61 receipt_valid) :
    os_ui_hw_sm_os_ui_sm_lf_can_burn_receipt_typed sess_st qstate framed_ro receipt_valid = 1 <->
    (sess_st = 1 /\ qstate = 0 /\ framed_ro = 0 /\ receipt_valid = 1) := by
  simp only [os_ui_hw_sm_os_ui_sm_lf_can_burn_receipt_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, w0, w1]
  split <;> simp_all <;> omega

-- Exact preliminary fence gate for ui_result_read outcome materialization.
theorem lf_can_materialize_outcome_iff (sess_st qstate framed_ro owner_match gen_match dom_id : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 qstate) (h3 : inFix61 framed_ro)
    (h4 : inFix61 owner_match) (h5 : inFix61 gen_match) (h6 : inFix61 dom_id) :
    os_ui_hw_sm_os_ui_sm_lf_can_materialize_outcome_typed sess_st qstate framed_ro
      owner_match gen_match dom_id = 1 <->
    (sess_st = 1 /\ qstate = 0 /\ framed_ro = 0 /\ owner_match = 1 /\ gen_match = 1 /\ Ne dom_id 17) := by
  simp only [os_ui_hw_sm_os_ui_sm_lf_can_materialize_outcome_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, w0, w1, w17]
  split <;> simp_all <;> omega

theorem lf_decode_dom17_never_reads_result (sess_st qstate framed_ro owner_match gen_match : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 qstate) (h3 : inFix61 framed_ro)
    (h4 : inFix61 owner_match) (h5 : inFix61 gen_match) :
    os_ui_hw_sm_os_ui_sm_lf_can_materialize_outcome_typed sess_st qstate framed_ro
      owner_match gen_match 17 = 0 := by
  simp only [os_ui_hw_sm_os_ui_sm_lf_can_materialize_outcome_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1, w17]
  simp only [decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, dite_false]

theorem lf_locked_or_quarantined_never_burns_receipt_or_materializes
    (sess_st qstate framed_ro receipt_valid owner_match gen_match dom_id : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 qstate) (h3 : inFix61 framed_ro)
    (h4 : inFix61 receipt_valid) (h5 : inFix61 owner_match)
    (h6 : inFix61 gen_match) (h7 : inFix61 dom_id)
    (hfenced : Ne sess_st 1 \/ Ne qstate 0 \/ Ne framed_ro 0) :
    os_ui_hw_sm_os_ui_sm_lf_can_burn_receipt_typed sess_st qstate framed_ro receipt_valid = 0 /\
    os_ui_hw_sm_os_ui_sm_lf_can_materialize_outcome_typed sess_st qstate framed_ro
      owner_match gen_match dom_id = 0 := by
  constructor
  . simp only [os_ui_hw_sm_os_ui_sm_lf_can_burn_receipt_typed,
      aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, w0, w1]
    split <;> simp_all <;> omega
  . simp only [os_ui_hw_sm_os_ui_sm_lf_can_materialize_outcome_typed,
      aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, w0, w1, w17]
    split <;> simp_all <;> omega

-- Exact preliminary fence gate for ui_focus_request (live os_ui_svc also enforces Root 9).
theorem lf_can_focus_request_iff (sess_st qstate secure_mode target_vis gesture_ok : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 qstate) (h3 : inFix61 secure_mode)
    (h4 : inFix61 target_vis) (h5 : inFix61 gesture_ok) :
    os_ui_hw_sm_os_ui_sm_lf_can_focus_request_typed sess_st qstate secure_mode target_vis gesture_ok = 1 <->
    (sess_st = 1 /\ qstate = 0 /\ secure_mode = 0 /\ target_vis = 1 /\ gesture_ok = 1) := by
  simp only [os_ui_hw_sm_os_ui_sm_lf_can_focus_request_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1]
  split <;> simp_all <;> omega

theorem lf_secure_mode_or_locked_or_hidden_blocks_focus_request
    (sess_st qstate secure_mode target_vis gesture_ok : Int)
    (h1 : inFix61 sess_st) (h2 : inFix61 qstate) (h3 : inFix61 secure_mode)
    (h4 : inFix61 target_vis) (h5 : inFix61 gesture_ok)
    (hfail : Ne sess_st 1 \/ Ne qstate 0 \/ Ne secure_mode 0 \/ Ne target_vis 1 \/ Ne gesture_ok 1) :
    os_ui_hw_sm_os_ui_sm_lf_can_focus_request_typed sess_st qstate secure_mode target_vis gesture_ok = 0 := by
  simp only [os_ui_hw_sm_os_ui_sm_lf_can_focus_request_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1]
  split <;> simp_all <;> omega

-- ===========================================================================
-- Family 5: Hardening Invariants (scanout bounds, tick-reset, att-epochs,
-- monotonic last-loss, stale sub_rev & KIND-SUB parent binding; 12 theorems)
-- ===========================================================================

theorem p3_can_submit_time_iff (sub_id now_ms baselined strip_ok : Int)
    (h1 : inFix61 sub_id) (h2 : inFix61 now_ms) (h3 : inFix61 baselined) (h4 : inFix61 strip_ok) :
    os_ui_hw_sm_os_ui_sm_p3_can_submit_time_typed sub_id now_ms baselined strip_ok = 1 <->
    (baselined = 1 /\ 1 <= sub_id /\ sub_id <= SM_MAX_ID /\ 0 <= now_ms /\ now_ms <= SM_MAX_ID /\ strip_ok = 1) := by
  unfold SM_MAX_ID
  simp only [os_ui_hw_sm_os_ui_sm_p3_can_submit_time_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
    w0, w1, wmax]
  split <;> simp_all <;> omega

theorem p3_can_blank_complete_iff (qstate req_id live_req_id blank_serial last_latch_serial : Int)
    (h1 : inFix61 qstate) (h2 : inFix61 req_id) (h3 : inFix61 live_req_id)
    (h4 : inFix61 blank_serial) (h5 : inFix61 last_latch_serial) :
    os_ui_hw_sm_os_ui_sm_p3_can_blank_complete_typed qstate req_id live_req_id blank_serial last_latch_serial = 1 <->
    (qstate = 2 /\ Ne live_req_id 0 /\ req_id = live_req_id /\
     1 <= blank_serial /\ blank_serial <= SM_MAX_ID /\ blank_serial > last_latch_serial) := by
  unfold SM_MAX_ID
  simp only [os_ui_hw_sm_os_ui_sm_p3_can_blank_complete_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1, w2, wmax]
  split <;> simp_all <;> omega

theorem p3_blank_complete_requires_positive_monotonic_serial
    (qstate req_id live_req_id blank_serial last_latch_serial : Int)
    (h1 : inFix61 qstate) (h2 : inFix61 req_id) (h3 : inFix61 live_req_id)
    (h4 : inFix61 blank_serial) (h5 : inFix61 last_latch_serial)
    (hbad : blank_serial <= 0 \/ blank_serial > SM_MAX_ID \/ blank_serial <= last_latch_serial) :
    os_ui_hw_sm_os_ui_sm_p3_can_blank_complete_typed qstate req_id live_req_id blank_serial last_latch_serial = 0 := by
  unfold SM_MAX_ID at hbad
  simp only [os_ui_hw_sm_os_ui_sm_p3_can_blank_complete_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1, w2, wmax]
  split <;> simp_all <;> omega

theorem p3_tick_reset_retries_no_premature_clear
    (qstate retries since_ms now_ms frontiers_usable : Int)
    (hq : inFix61 qstate) (hs : inFix61 since_ms) (hn : inFix61 now_ms) (hf : inFix61 frontiers_usable)
    (hno : Ne qstate 0 \/ now_ms < 1 \/ now_ms > SM_MAX_ID \/ Ne frontiers_usable 1 \/
           since_ms = 0 \/ now_ms < since_ms \/ (since_ms >= 0 /\ now_ms - since_ms < 2000)) :
    os_ui_hw_sm_os_ui_sm_p3_tick_reset_retries_typed qstate retries since_ms now_ms frontiers_usable = retries := by
  unfold SM_MAX_ID at hno
  unfold os_ui_hw_sm_os_ui_sm_p3_tick_reset_retries_typed
  rw [aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hn,
      aFxWrap_of_inFix61 hf, w0, w1, w2000, wmax]
  split
  . rfl
  . rename_i hrun
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_or] at hrun
    split
    . rfl
    . rename_i hfu
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfu
      split
      . rfl
      . rename_i hsz
        split
        . rfl
        . rename_i hge
          have hsub_in : inFix61 (now_ms - since_ms) := by
            unfold inFix61 at hs hn
            unfold inFix61
            rcases hno with h | h | h | h | h | h | h <;> omega
          rw [aFxSubInt_of_inFix61 hn hs hsub_in, aFxWrap_of_inFix61 hsub_in]
          split
          . rename_i h2000
            rcases hno with h | h | h | h | h | h | h <;> omega
          . rfl

theorem p3_tick_reset_retries_clears_after_window
    (retries since_ms now_ms : Int)
    (hs : 1 <= since_ms /\ since_ms <= SM_MAX_ID)
    (hn : 1 <= now_ms /\ now_ms <= SM_MAX_ID)
    (hw : now_ms - since_ms >= 2000) :
    os_ui_hw_sm_os_ui_sm_p3_tick_reset_retries_typed 0 retries since_ms now_ms 1 = 0 /\
    os_ui_hw_sm_os_ui_sm_p3_tick_reset_since_typed 0 since_ms now_ms 1 = 0 := by
  unfold SM_MAX_ID at hs hn
  have hsi : inFix61 since_ms := by unfold inFix61; omega
  have hni : inFix61 now_ms := by unfold inFix61; omega
  have hsub : inFix61 (now_ms - since_ms) := by unfold inFix61; omega
  constructor
  . unfold os_ui_hw_sm_os_ui_sm_p3_tick_reset_retries_typed
    rw [w0, w1, w2000, wmax, aFxWrap_of_inFix61 hsi, aFxWrap_of_inFix61 hni,
        aFxSubInt_of_inFix61 hni hsi hsub, aFxWrap_of_inFix61 hsub]
    split
    . rename_i h
      simp at h
      omega
    . split
      . rename_i h; simp at h
      . split
        . rename_i h; omega
        . split
          . rename_i h; omega
          . rfl
  . unfold os_ui_hw_sm_os_ui_sm_p3_tick_reset_since_typed
    rw [w0, w1, w2000, wmax, aFxWrap_of_inFix61 hsi, aFxWrap_of_inFix61 hni,
        aFxSubInt_of_inFix61 hni hsi hsub, aFxWrap_of_inFix61 hsub]
    split
    . rename_i h
      simp at h
      omega
    . split
      . rename_i h; simp at h
      . split
        . rename_i h; omega
        . split
          . rename_i h; omega
          . rfl

theorem p3_can_begin_recovery_iff (qstate takeover_ok retries rec_tok now_ms : Int)
    (h1 : inFix61 qstate) (h2 : inFix61 takeover_ok) (h3 : inFix61 retries)
    (h4 : inFix61 rec_tok) (h5 : inFix61 now_ms) :
    os_ui_hw_sm_os_ui_sm_p3_can_begin_recovery_typed qstate takeover_ok retries rec_tok now_ms = 1 <->
    (qstate = 2 /\ takeover_ok = 1 /\ retries < 3 /\
     1 <= rec_tok /\ rec_tok <= SM_MAX_ID /\ 0 <= now_ms /\ now_ms <= SM_MAX_ID) := by
  unfold SM_MAX_ID
  simp only [os_ui_hw_sm_os_ui_sm_p3_can_begin_recovery_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
    aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1, w2, w3, wmax]
  split <;> simp_all <;> omega

theorem p7_rec_event_authorized_iff (att_present rec_ep live_ep live_ag rec_authed t_lo t_hi : Int)
    (h0 : inFix61 att_present) (h1 : inFix61 rec_ep) (h2 : inFix61 live_ep) (h3 : inFix61 live_ag)
    (h4 : inFix61 rec_authed) (h5 : inFix61 t_lo) (h6 : inFix61 t_hi) :
    os_ui_hw_sm_os_ui_sm_p7_rec_event_authorized_typed att_present rec_ep live_ep live_ag rec_authed t_lo t_hi = 1 <->
    (att_present = 1 /\ rec_ep = live_ep /\ live_ag > 0 /\ rec_authed = 1 /\
     0 <= t_lo /\ t_lo <= SM_MAX_ID /\ 0 <= t_hi /\ t_hi <= SM_MAX_ID /\ t_lo <= t_hi) := by
  unfold SM_MAX_ID
  unfold os_ui_hw_sm_os_ui_sm_p7_rec_event_authorized_typed
  rw [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, w0, w1, wmax]
  split <;> simp_all <;> omega

theorem p7_rec_event_rejects_stale_att_epoch (att_present rec_ep live_ep live_ag rec_authed t_lo t_hi : Int)
    (h0 : inFix61 att_present) (h1 : inFix61 rec_ep) (h2 : inFix61 live_ep) (h3 : inFix61 live_ag)
    (h4 : inFix61 rec_authed) (h5 : inFix61 t_lo) (h6 : inFix61 t_hi)
    (hstale : Ne att_present 1 \/ Ne rec_ep live_ep) :
    os_ui_hw_sm_os_ui_sm_p7_rec_event_authorized_typed att_present rec_ep live_ep live_ag rec_authed t_lo t_hi = 0 := by
  unfold os_ui_hw_sm_os_ui_sm_p7_rec_event_authorized_typed
  rw [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, w0, w1, wmax]
  split <;> simp_all <;> omega

theorem p7_next_last_loss_monotonic (cur_loss cut_us : Int)
    (h1 : inFix61 cur_loss) (h2 : inFix61 cut_us) :
    cur_loss <= os_ui_hw_sm_os_ui_sm_p7_next_last_loss_typed cur_loss cut_us /\
    cut_us <= os_ui_hw_sm_os_ui_sm_p7_next_last_loss_typed cur_loss cut_us := by
  simp only [os_ui_hw_sm_os_ui_sm_p7_next_last_loss_typed,
    aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2]
  split <;> omega

theorem lf_sub_revoke_stale_gen_no_bump (live_gen revoked_gen : Int)
    (h1 : inFix61 live_gen) (h2 : inFix61 revoked_gen) :
    (Ne revoked_gen live_gen ->
      os_ui_hw_sm_os_ui_sm_lf_sub_revoke_next_gen_typed live_gen revoked_gen = live_gen) /\
    (revoked_gen = live_gen -> 0 <= live_gen -> live_gen < SM_MAX_ID ->
      os_ui_hw_sm_os_ui_sm_lf_sub_revoke_next_gen_typed live_gen revoked_gen = live_gen + 1) := by
  unfold SM_MAX_ID
  constructor
  . intro hne
    simp only [os_ui_hw_sm_os_ui_sm_lf_sub_revoke_next_gen_typed,
      aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w0, wmax]
    split
    . rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact absurd hcond.1.1.symm hne
    . rfl
  . intro heq hge hlt
    have h1i : inFix61 1 := by unfold inFix61; omega
    have hadd : inFix61 (live_gen + 1) := by unfold inFix61; omega
    simp only [os_ui_hw_sm_os_ui_sm_lf_sub_revoke_next_gen_typed,
      aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w0, wmax]
    split
    . exact aFxAddInt_of_inFix61 h1 h1i hadd
    . rename_i hcond
      exfalso; apply hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact And.intro (And.intro heq.symm hge) hlt

theorem lf_can_derive_sub_iff
    (parent_live to_dom sup_dom caller_dom sup_gen caller_gen net_ok to_untrusted p_in c_in : Int)
    (h1 : inFix61 parent_live) (h2 : inFix61 to_dom) (h3 : inFix61 sup_dom)
    (h4 : inFix61 caller_dom) (h5 : inFix61 sup_gen) (h6 : inFix61 caller_gen)
    (h7 : inFix61 net_ok) (h8 : inFix61 to_untrusted) (h9 : inFix61 p_in) (h10 : inFix61 c_in) :
    os_ui_hw_sm_os_ui_sm_lf_can_derive_sub_typed parent_live to_dom sup_dom caller_dom
      sup_gen caller_gen net_ok to_untrusted p_in c_in = 1 <->
    (parent_live = 1 /\ to_dom >= 1 /\ Ne to_dom 11 /\ Ne to_dom 17 /\
     0 <= p_in /\ p_in <= 31 /\ 0 <= c_in /\ c_in <= 31 /\
     Int.ofNat (c_in.toNat &&& p_in.toNat) = c_in /\
     ((to_untrusted = 1 /\ to_dom >= 100 /\ sup_dom = caller_dom /\ sup_gen = caller_gen /\
       net_ok = 0 /\ c_in = 0) \/
      to_untrusted = 0)) := by
  unfold os_ui_hw_sm_os_ui_sm_lf_can_derive_sub_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9,
      aFxWrap_of_inFix61 h10, w0, w1, w11, w17, w31, w100]
  by_cases hu : to_untrusted = 1
  . rw [dite_eq_left_of_eq_true (eq_true hu)]
    constructor
    . intro hret
      split at hret
      . rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hc
        have hp5 : 0 <= p_in /\ p_in <= 31 := And.intro hc.1.1.1.1.1.2 hc.1.1.1.1.2
        have hc5 : 0 <= c_in /\ c_in <= 31 := And.intro hc.1.1.1.2 hc.1.1.2
        have hand := aFxAndInt_of_mask5 hc5 hp5
        have hsub : Int.ofNat (c_in.toNat &&& p_in.toNat) = c_in := by
          have h1e := hc.1.2
          rw [hand.1, aFxWrap_of_inFix61 hand.2] at h1e
          exact h1e
        have hb := hc.2
        exact And.intro hc.1.1.1.1.1.1.1.1.1 (And.intro hc.1.1.1.1.1.1.1.1.2
          (And.intro hc.1.1.1.1.1.1.1.2 (And.intro hc.1.1.1.1.1.1.2
          (And.intro hp5.1 (And.intro hp5.2 (And.intro hc5.1 (And.intro hc5.2
          (And.intro hsub (Or.inl (And.intro hu (And.intro hb.1.1.1.1 (And.intro hb.1.1.1.2
            (And.intro hb.1.1.2 (And.intro hb.1.2 hb.2))))))))))))))
      . omega
    . intro hall
      have hpl := hall.1; have hd1 := hall.2.1; have hd11 := hall.2.2.1
      have hd17 := hall.2.2.2.1; have hp0 := hall.2.2.2.2.1; have hp31 := hall.2.2.2.2.2.1
      have hc0 := hall.2.2.2.2.2.2.1; have hc31 := hall.2.2.2.2.2.2.2.1
      have hsub := hall.2.2.2.2.2.2.2.2.1; have hbr := hall.2.2.2.2.2.2.2.2.2
      have hand := aFxAndInt_of_mask5 (And.intro hc0 hc31) (And.intro hp0 hp31)
      have hand_eq : aFxWrap (aFxAndInt c_in p_in) = c_in := by
        rw [hand.1, aFxWrap_of_inFix61 hand.2]; exact hsub
      rcases hbr with hbr1 | hu0
      . have hd100 := hbr1.2.1; have hsd := hbr1.2.2.1; have hsg := hbr1.2.2.2.1
        have hnet := hbr1.2.2.2.2.1; have hcz := hbr1.2.2.2.2.2
        split
        . rfl
        . rename_i hno
          exfalso; apply hno
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
          exact And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
            (And.intro (And.intro hpl hd1) hd11) hd17) hp0) hp31) hc0) hc31) hand_eq)
            (And.intro (And.intro (And.intro (And.intro hd100 hsd) hsg) hnet) hcz)
      . omega
  . rw [dite_eq_right_of_eq_false (eq_false hu)]
    constructor
    . intro hret
      split at hret
      . rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hc
        have hp5 : 0 <= p_in /\ p_in <= 31 := And.intro hc.1.1.1.1.1.2 hc.1.1.1.1.2
        have hc5 : 0 <= c_in /\ c_in <= 31 := And.intro hc.1.1.1.2 hc.1.1.2
        have hand := aFxAndInt_of_mask5 hc5 hp5
        have hsub : Int.ofNat (c_in.toNat &&& p_in.toNat) = c_in := by
          have h1e := hc.1.2
          rw [hand.1, aFxWrap_of_inFix61 hand.2] at h1e
          exact h1e
        exact And.intro hc.1.1.1.1.1.1.1.1.1 (And.intro hc.1.1.1.1.1.1.1.1.2
          (And.intro hc.1.1.1.1.1.1.1.2 (And.intro hc.1.1.1.1.1.1.2
          (And.intro hp5.1 (And.intro hp5.2 (And.intro hc5.1 (And.intro hc5.2
          (And.intro hsub (Or.inr hc.2)))))))))
      . omega
    . intro hall
      have hpl := hall.1; have hd1 := hall.2.1; have hd11 := hall.2.2.1
      have hd17 := hall.2.2.2.1; have hp0 := hall.2.2.2.2.1; have hp31 := hall.2.2.2.2.2.1
      have hc0 := hall.2.2.2.2.2.2.1; have hc31 := hall.2.2.2.2.2.2.2.1
      have hsub := hall.2.2.2.2.2.2.2.2.1; have hbr := hall.2.2.2.2.2.2.2.2.2
      have hand := aFxAndInt_of_mask5 (And.intro hc0 hc31) (And.intro hp0 hp31)
      have hand_eq : aFxWrap (aFxAndInt c_in p_in) = c_in := by
        rw [hand.1, aFxWrap_of_inFix61 hand.2]; exact hsub
      rcases hbr with hbr1 | hu0
      . exact absurd hbr1.1 hu
      . split
        . rfl
        . rename_i hno
          exfalso; apply hno
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
          exact And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
            (And.intro (And.intro hpl hd1) hd11) hd17) hp0) hp31) hc0) hc31) hand_eq) hu0

theorem lf_derive_sub_requires_parent_binding_and_zero_input
    (parent_live to_dom sup_dom caller_dom sup_gen caller_gen net_ok to_untrusted p_in c_in : Int)
    (h1 : inFix61 parent_live) (h2 : inFix61 to_dom) (h3 : inFix61 sup_dom)
    (h4 : inFix61 caller_dom) (h5 : inFix61 sup_gen) (h6 : inFix61 caller_gen)
    (h7 : inFix61 net_ok) (h8 : inFix61 to_untrusted) (h9 : inFix61 p_in) (h10 : inFix61 c_in)
    (hfail : Ne parent_live 1 \/ to_dom < 1 \/ to_dom = 11 \/ to_dom = 17 \/
             (to_untrusted = 1 /\ (to_dom < 100 \/ Ne sup_dom caller_dom \/ Ne sup_gen caller_gen \/
                                   Ne net_ok 0 \/ Ne c_in 0))) :
    os_ui_hw_sm_os_ui_sm_lf_can_derive_sub_typed parent_live to_dom sup_dom caller_dom
      sup_gen caller_gen net_ok to_untrusted p_in c_in = 0 := by
  have hiff := lf_can_derive_sub_iff parent_live to_dom sup_dom caller_dom
    sup_gen caller_gen net_ok to_untrusted p_in c_in h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hne1 : Ne (os_ui_hw_sm_os_ui_sm_lf_can_derive_sub_typed parent_live to_dom sup_dom caller_dom
      sup_gen caller_gen net_ok to_untrusted p_in c_in) 1 := by
    intro heq
    have hall := hiff.1 heq
    have hpl := hall.1; have hd1 := hall.2.1; have hd11 := hall.2.2.1
    have hd17 := hall.2.2.2.1; have hbr := hall.2.2.2.2.2.2.2.2.2
    rcases hfail with hnp | hlt | h11 | h17 | hufp
    . exact hnp hpl
    . omega
    . exact hd11 h11
    . exact hd17 h17
    . have hu1 := hufp.1; have huf := hufp.2
      rcases hbr with hbr1 | hu0
      . have hd100 := hbr1.2.1; have hsd := hbr1.2.2.1; have hsg := hbr1.2.2.2.1
        have hnet := hbr1.2.2.2.2.1; have hcz := hbr1.2.2.2.2.2
        rcases huf with h100 | hnd | hng | hnn | hnc
        . omega
        . exact hnd hsd
        . exact hng hsg
        . exact hnn hnet
        . exact hnc hcz
      . omega
  unfold os_ui_hw_sm_os_ui_sm_lf_can_derive_sub_typed at hne1 |-
  by_cases hcond :
      (decide (aFxWrap parent_live = aFxWrap 1) && decide (aFxWrap to_dom >= aFxWrap 1) &&
        !decide (aFxWrap to_dom = aFxWrap 11) && !decide (aFxWrap to_dom = aFxWrap 17) &&
        decide (aFxWrap p_in >= aFxWrap 0) && decide (aFxWrap p_in <= aFxWrap 31) &&
        decide (aFxWrap c_in >= aFxWrap 0) && decide (aFxWrap c_in <= aFxWrap 31) &&
        decide (aFxWrap (aFxAndInt c_in p_in) = aFxWrap c_in) &&
        if _h : aFxWrap to_untrusted = aFxWrap 1 then
          decide (aFxWrap to_dom >= aFxWrap 100) && decide (aFxWrap sup_dom = aFxWrap caller_dom) &&
          decide (aFxWrap sup_gen = aFxWrap caller_gen) && decide (aFxWrap net_ok = aFxWrap 0) &&
          decide (aFxWrap c_in = aFxWrap 0)
        else decide (aFxWrap to_untrusted = aFxWrap 0)) = true
  . rw [dite_eq_left_of_eq_true (eq_true hcond)] at hne1
    exact absurd rfl hne1
  . rw [dite_eq_right_of_eq_false (eq_false hcond)]

-- Browser/commit-only corollary: whenever parent holds zero input mask (p_in = 0), any permitted
-- sub-surface derivation forces c_in = 0 (zero input capability minted).
theorem lf_derive_sub_zero_parent_input_forces_zero_child
    (parent_live to_dom sup_dom caller_dom sup_gen caller_gen net_ok to_untrusted c_in : Int)
    (h1 : inFix61 parent_live) (h2 : inFix61 to_dom) (h3 : inFix61 sup_dom)
    (h4 : inFix61 caller_dom) (h5 : inFix61 sup_gen) (h6 : inFix61 caller_gen)
    (h7 : inFix61 net_ok) (h8 : inFix61 to_untrusted) (h10 : inFix61 c_in)
    (hok : os_ui_hw_sm_os_ui_sm_lf_can_derive_sub_typed parent_live to_dom sup_dom caller_dom
      sup_gen caller_gen net_ok to_untrusted 0 c_in = 1) :
    c_in = 0 := by
  have h0in : inFix61 0 := by unfold inFix61; omega
  have hiff := lf_can_derive_sub_iff parent_live to_dom sup_dom caller_dom
    sup_gen caller_gen net_ok to_untrusted 0 c_in h1 h2 h3 h4 h5 h6 h7 h8 h0in h10
  have hsub := (hiff.1 hok).2.2.2.2.2.2.2.2.1
  have hzero : Int.ofNat (c_in.toNat &&& (0 : Int).toNat) = 0 := by
    have h0 : (0 : Int).toNat = 0 := rfl
    rw [h0, Nat.and_zero]
    rfl
  rw [hzero] at hsub
  exact hsub.symm

-- ===========================================================================
-- Family 6: Multi-Step Inductive Trace Theorems (3 public theorems)
-- ===========================================================================

structure P3RetryState where
  qstate : Int
  retries : Int
  since_ms : Int

inductive P3RetryStep where
  | Tick (now_ms : Int) (frontiers_usable : Int)
  | Vblank (now_ms : Int) (recovery_complete : Int)
  | Submit (now_ms : Int)
  | Fault (now_ms : Int) (triggers_quarantine : Int)
  | Quarantine (now_ms : Int)
  | BeginRecovery (now_ms : Int) (takeover_ok : Int)

def stepP3Retry (st : P3RetryState) : P3RetryStep -> P3RetryState
  | .Tick now_ms frontiers_usable =>
    { qstate := os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed st.qstate st.retries 3 now_ms frontiers_usable,
      retries := os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed st.qstate st.retries st.since_ms 3 now_ms frontiers_usable,
      since_ms := os_ui_hw_sm_os_ui_sm_p3_tick_reset_since_typed st.qstate st.since_ms now_ms frontiers_usable }
  | .Vblank now_ms recovery_complete =>
    let nq := os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed st.qstate st.retries 2 now_ms recovery_complete
    let nr := os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed st.qstate st.retries st.since_ms 2 now_ms recovery_complete
    let ns := if st.qstate = 0 then st.since_ms else 0
    { qstate := nq, retries := nr, since_ms := ns }
  | .Submit now_ms =>
    let nq := os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed st.qstate st.retries 4 now_ms 0
    let nr := os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed st.qstate st.retries st.since_ms 4 now_ms 0
    let ns := if st.qstate = 0 then st.since_ms else 0
    { qstate := nq, retries := nr, since_ms := ns }
  | .Fault now_ms triggers_quarantine =>
    let sk := if triggers_quarantine = 1 then 0 else 4
    let nq := os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed st.qstate st.retries sk now_ms 0
    let nr := os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed st.qstate st.retries st.since_ms sk now_ms 0
    { qstate := nq, retries := nr, since_ms := 0 }
  | .Quarantine now_ms =>
    { qstate := os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed st.qstate st.retries 0 now_ms 0,
      retries := os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed st.qstate st.retries st.since_ms 0 now_ms 0,
      since_ms := 0 }
  | .BeginRecovery now_ms takeover_ok =>
    { qstate := os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed st.qstate st.retries 1 now_ms takeover_ok,
      retries := os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed st.qstate st.retries st.since_ms 1 now_ms takeover_ok,
      since_ms := 0 }

def execP3RetryTrace (st : P3RetryState) : List P3RetryStep -> P3RetryState
  | [] => st
  | ev :: rest => execP3RetryTrace (stepP3Retry st ev) rest

def p3RetryStateValid (st : P3RetryState) : Prop :=
  inFix61 st.qstate /\ 0 <= st.retries /\ st.retries <= 3 /\
  (st.since_ms = 0 \/ (1 <= st.since_ms /\ st.since_ms <= SM_MAX_ID))

def p3RetryStepValid : P3RetryStep -> Prop
  | .Tick now_ms fu => inFix61 now_ms /\ inFix61 fu
  | .Vblank now_ms rc => inFix61 now_ms /\ inFix61 rc
  | .Submit now_ms => inFix61 now_ms
  | .Fault now_ms tq => inFix61 now_ms /\ inFix61 tq
  | .Quarantine now_ms => inFix61 now_ms
  | .BeginRecovery now_ms tk => inFix61 now_ms /\ inFix61 tk

def noQualifyingResetWindow (st : P3RetryState) : P3RetryStep -> Prop
  | .Tick now_ms fu =>
    Not (st.qstate = 0 /\ 1 <= now_ms /\ now_ms <= SM_MAX_ID /\
      fu = 1 /\ Ne st.since_ms 0 /\ st.since_ms <= now_ms /\ now_ms - st.since_ms >= 2000)
  | _ => True

def traceHasNoQualifyingReset (st : P3RetryState) : List P3RetryStep -> Prop
  | [] => True
  | ev :: rest =>
    p3RetryStepValid ev /\ noQualifyingResetWindow st ev /\
    traceHasNoQualifyingReset (stepP3Retry st ev) rest

private theorem w4 : aFxWrap 4 = 4 := rfl

private theorem stepP3Retry_preserves_and_monotonic (st : P3RetryState) (ev : P3RetryStep)
    (hsv : p3RetryStateValid st) (hev : p3RetryStepValid ev) (hnq : noQualifyingResetWindow st ev) :
    p3RetryStateValid (stepP3Retry st ev) /\ st.retries <= (stepP3Retry st ev).retries := by
  have hq := hsv.1
  have hr0 := hsv.2.1
  have hr3 := hsv.2.2.1
  have hs_range := hsv.2.2.2
  have hri : inFix61 st.retries := by unfold inFix61; omega
  have hsi : inFix61 st.since_ms := by
    unfold inFix61
    unfold SM_MAX_ID at hs_range
    rcases hs_range with hs0 | hsb
    . omega
    . have h1 := hsb.1; have h2 := hsb.2; omega
  cases ev with
  | Tick now_ms fu =>
    have hn := hev.1
    have ha := hev.2
    have hno : Ne st.qstate 0 \/ now_ms < 1 \/ now_ms > SM_MAX_ID \/ Ne fu 1 \/
               st.since_ms = 0 \/ now_ms < st.since_ms \/
               (st.since_ms >= 0 /\ now_ms - st.since_ms < 2000) := by
      unfold noQualifyingResetWindow SM_MAX_ID at hnq hs_range
      unfold SM_MAX_ID
      by_cases h0 : st.qstate = 0
      . by_cases h1 : 1 <= now_ms
        . by_cases h2 : now_ms <= 4503599627370495
          . by_cases h3 : fu = 1
            . by_cases h4 : st.since_ms = 0
              . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
              . by_cases h5 : now_ms < st.since_ms
                . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
                . apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
                  constructor
                  . rcases hs_range with hs0 | hsb
                    . omega
                    . have hs1 := hsb.1; omega
                  . by_cases hlt2000 : now_ms - st.since_ms < 2000
                    . exact hlt2000
                    . exfalso; apply hnq
                      exact And.intro h0 (And.intro h1 (And.intro h2
                        (And.intro h3 (And.intro h4 (And.intro (by omega) (by omega))))))
            . exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          . exact Or.inr (Or.inr (Or.inl (by omega)))
        . exact Or.inr (Or.inl (by omega))
      . exact Or.inl h0
    have hnq_eq : (stepP3Retry st (.Tick now_ms fu)).qstate = st.qstate := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
      dsimp only
      rw [w0, w1, w2, w3]
      simp
    have hnr_eq : (stepP3Retry st (.Tick now_ms fu)).retries = st.retries := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed
      dsimp only
      rw [w1, w3]
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, dite_false, decide_true, dite_true]
      exact p3_tick_reset_retries_no_premature_clear st.qstate st.retries st.since_ms now_ms fu hq hsi hn ha hno
    have hns_range : (stepP3Retry st (.Tick now_ms fu)).since_ms = 0 \/
        (1 <= (stepP3Retry st (.Tick now_ms fu)).since_ms /\
         (stepP3Retry st (.Tick now_ms fu)).since_ms <= SM_MAX_ID) := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_tick_reset_since_typed
      dsimp only
      rw [aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 hsi, aFxWrap_of_inFix61 hn,
          aFxWrap_of_inFix61 ha, w0, w1, w2000, wmax]
      split
      . exact hs_range
      . rename_i hrun
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_or] at hrun
        split
        . exact Or.inl rfl
        . split
          . apply Or.inr; unfold SM_MAX_ID; omega
          . split
            . exact hs_range
            . split
              . exact Or.inl rfl
              . exact hs_range
    unfold p3RetryStateValid
    rw [hnq_eq, hnr_eq]
    exact And.intro (And.intro hq (And.intro hr0 (And.intro hr3 hns_range))) (Int.le_refl st.retries)
  | Vblank now_ms rc =>
    have hn := hev.1
    have ha := hev.2
    have hnq_in : inFix61 (stepP3Retry st (.Vblank now_ms rc)).qstate := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
      dsimp only
      rw [aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 ha, w0, w1, w2, w3]
      split
      . omega
      . split
        . omega
        . split
          . split
            . unfold inFix61; omega
            . exact hq
          . exact hq
    have hnr_eq : (stepP3Retry st (.Vblank now_ms rc)).retries = st.retries := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed
      dsimp only
      rw [w1, w2, w3]
      simp
    have hns_range : (stepP3Retry st (.Vblank now_ms rc)).since_ms = 0 \/
        (1 <= (stepP3Retry st (.Vblank now_ms rc)).since_ms /\
         (stepP3Retry st (.Vblank now_ms rc)).since_ms <= SM_MAX_ID) := by
      unfold stepP3Retry
      dsimp only
      split
      . exact hs_range
      . exact Or.inl rfl
    rw [hnr_eq]
    exact And.intro (And.intro hnq_in (And.intro hr0 (And.intro hr3 hns_range))) (Int.le_refl st.retries)
  | Submit now_ms =>
    have hnq_eq : (stepP3Retry st (.Submit now_ms)).qstate = st.qstate := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
      dsimp only
      rw [w0, w1, w2, w4]
      simp
    have hnr_eq : (stepP3Retry st (.Submit now_ms)).retries = st.retries := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed
      dsimp only
      rw [w1, w3, w4]
      simp
    have hns_range : (stepP3Retry st (.Submit now_ms)).since_ms = 0 \/
        (1 <= (stepP3Retry st (.Submit now_ms)).since_ms /\
         (stepP3Retry st (.Submit now_ms)).since_ms <= SM_MAX_ID) := by
      unfold stepP3Retry
      dsimp only
      split
      . exact hs_range
      . exact Or.inl rfl
    unfold p3RetryStateValid
    rw [hnq_eq, hnr_eq]
    exact And.intro (And.intro hq (And.intro hr0 (And.intro hr3 hns_range))) (Int.le_refl st.retries)
  | Fault now_ms tq =>
    by_cases htq : tq = 1
    . have hnq_eq : (stepP3Retry st (.Fault now_ms tq)).qstate = 2 := by
        unfold stepP3Retry
        dsimp only
        simp only [htq, ite_true]
        unfold os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
        rw [w0]; simp
      have hnr_eq : (stepP3Retry st (.Fault now_ms tq)).retries = st.retries := by
        unfold stepP3Retry
        dsimp only
        simp only [htq, ite_true]
        unfold os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed
        rw [w0, w1, w3]; simp
      have hns_eq : (stepP3Retry st (.Fault now_ms tq)).since_ms = 0 := rfl
      unfold p3RetryStateValid
      rw [hnq_eq, hnr_eq, hns_eq]
      exact And.intro (And.intro (by unfold inFix61; omega)
        (And.intro hr0 (And.intro hr3 (Or.inl rfl)))) (Int.le_refl st.retries)
    . have hnq_eq : (stepP3Retry st (.Fault now_ms tq)).qstate = st.qstate := by
        unfold stepP3Retry
        dsimp only
        simp only [htq, ite_false]
        unfold os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
        rw [w0, w1, w2, w4]; simp
      have hnr_eq : (stepP3Retry st (.Fault now_ms tq)).retries = st.retries := by
        unfold stepP3Retry
        dsimp only
        simp only [htq, ite_false]
        unfold os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed
        rw [w1, w3, w4]; simp
      have hns_eq : (stepP3Retry st (.Fault now_ms tq)).since_ms = 0 := rfl
      unfold p3RetryStateValid
      rw [hnq_eq, hnr_eq, hns_eq]
      exact And.intro (And.intro hq (And.intro hr0 (And.intro hr3 (Or.inl rfl)))) (Int.le_refl st.retries)
  | Quarantine now_ms =>
    have hnq_eq : (stepP3Retry st (.Quarantine now_ms)).qstate = 2 := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
      dsimp only
      rw [w0]; simp
    have hnr_eq : (stepP3Retry st (.Quarantine now_ms)).retries = st.retries := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed
      dsimp only
      rw [w0, w1, w3]; simp
    have hns_eq : (stepP3Retry st (.Quarantine now_ms)).since_ms = 0 := rfl
    unfold p3RetryStateValid
    rw [hnq_eq, hnr_eq, hns_eq]
    exact And.intro (And.intro (by unfold inFix61; omega)
      (And.intro hr0 (And.intro hr3 (Or.inl rfl)))) (Int.le_refl st.retries)
  | BeginRecovery now_ms tk =>
    have hn := hev.1
    have ha := hev.2
    have hnq_in : inFix61 (stepP3Retry st (.BeginRecovery now_ms tk)).qstate := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
      dsimp only
      rw [aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 hri, aFxWrap_of_inFix61 hn,
          aFxWrap_of_inFix61 ha, w0, w1, w2, w3, wmax]
      split
      . omega
      . split
        . split
          . unfold inFix61; omega
          . exact hq
        . exact hq
    have hnr_bounds : st.retries <= (stepP3Retry st (.BeginRecovery now_ms tk)).retries /\
        (stepP3Retry st (.BeginRecovery now_ms tk)).retries <= 3 := by
      unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_recovery_retries_typed
      dsimp only
      rw [aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 hri, aFxWrap_of_inFix61 hn,
          aFxWrap_of_inFix61 ha, w0, w1, w2, w3, wmax]
      split
      . split
        . rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have h1i : inFix61 1 := by unfold inFix61; omega
          have hadd : inFix61 (st.retries + 1) := by unfold inFix61; omega
          rw [aFxAddInt_of_inFix61 hri h1i hadd]
          omega
        . omega
      . omega
    have hns_eq : (stepP3Retry st (.BeginRecovery now_ms tk)).since_ms = 0 := rfl
    unfold p3RetryStateValid
    rw [hns_eq]
    exact And.intro (And.intro hnq_in (And.intro (by omega)
      (And.intro hnr_bounds.2 (Or.inl rfl)))) hnr_bounds.1

-- Multi-step inductive trace theorem 1: across an arbitrary sequence of Tick, Vblank, Submit,
-- Fault, Quarantine, and BeginRecovery steps (with Vblank/Submit preserving since_ms in RUNNING),
-- recovery_retries never decreases without a qualifying >= 2,000 ms continuous RUNNING window,
-- and stays within [0, 3].
theorem p3_trace_retries_never_decrease_without_reset_window
    (trace : List P3RetryStep) (st : P3RetryState)
    (hsv : p3RetryStateValid st) (ht : traceHasNoQualifyingReset st trace) :
    st.retries <= (execP3RetryTrace st trace).retries /\
    (execP3RetryTrace st trace).retries <= 3 := by
  induction trace generalizing st with
  | nil =>
    unfold execP3RetryTrace
    exact And.intro (Int.le_refl st.retries) hsv.2.2.1
  | cons ev rest ih =>
    unfold execP3RetryTrace
    have hev := ht.1
    have hnq := ht.2.1
    have hrest := ht.2.2
    have hstep := stepP3Retry_preserves_and_monotonic st ev hsv hev hnq
    have hrec := ih (stepP3Retry st ev) hstep.1 hrest
    exact And.intro (Int.le_trans hstep.2 hrec.1) hrec.2

-- Multi-step inductive trace theorem 2: once recovery_retries >= HW-RECOVERY-MAX-RETRIES (3)
-- outside RECOVERING, no arbitrary sequence of Tick, Vblank, Submit, Fault, Quarantine, and
-- BeginRecovery steps without a qualifying >= 2,000 ms reset window can ever re-enter RECOVERING (3).
theorem p3_trace_exhausted_retries_never_reenters_recovering
    (trace : List P3RetryStep) (st : P3RetryState)
    (hsv : p3RetryStateValid st) (hexh : st.retries >= 3) (hnotrec : Ne st.qstate 3)
    (ht : traceHasNoQualifyingReset st trace) :
    (execP3RetryTrace st trace).retries >= 3 /\ Ne (execP3RetryTrace st trace).qstate 3 := by
  induction trace generalizing st with
  | nil =>
    unfold execP3RetryTrace
    exact And.intro hexh hnotrec
  | cons ev rest ih =>
    unfold execP3RetryTrace
    have hev := ht.1
    have hnq := ht.2.1
    have hrest := ht.2.2
    have hstep := stepP3Retry_preserves_and_monotonic st ev hsv hev hnq
    have hq_ne3 : Ne (stepP3Retry st ev).qstate 3 := by
      have hq := hsv.1
      have hr0 := hsv.2.1
      have hr3 := hsv.2.2.1
      have hri : inFix61 st.retries := by unfold inFix61; omega
      cases ev with
      | Tick now_ms fu =>
        unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
        dsimp only; rw [w0, w1, w2, w3]; simp; exact hnotrec
      | Vblank now_ms rc =>
        have ha := hev.2
        unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
        dsimp only
        rw [aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 ha, w0, w1, w2, w3]
        split
        . omega
        . split
          . omega
          . split
            . split
              . omega
              . exact hnotrec
            . exact hnotrec
      | Submit now_ms =>
        unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
        dsimp only; rw [w0, w1, w2, w4]; simp; exact hnotrec
      | Fault now_ms tq =>
        by_cases htq : tq = 1
        . unfold stepP3Retry; dsimp only; simp only [htq, ite_true]
          unfold os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed; rw [w0]; simp
        . unfold stepP3Retry; dsimp only; simp only [htq, ite_false]
          unfold os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed; rw [w0, w1, w2, w4]; simp; exact hnotrec
      | Quarantine now_ms =>
        unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
        dsimp only; rw [w0]; simp
      | BeginRecovery now_ms tk =>
        have hn := hev.1
        have ha := hev.2
        unfold stepP3Retry os_ui_hw_sm_os_ui_sm_p3_next_qstate_typed
        dsimp only
        rw [aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 hri, aFxWrap_of_inFix61 hn,
            aFxWrap_of_inFix61 ha, w0, w1, w2, w3, wmax]
        split
        . omega
        . split
          . split
            . rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              omega
            . exact hnotrec
          . exact hnotrec
    exact ih (stepP3Retry st ev) hstep.1 (by omega) hq_ne3 hrest

structure P3LockState where
  lock_latched_gen : Int
  fence_gen : Int

inductive LockStep where
  | Fault (ev_gen : Int)
  | Quarantine (ev_gen : Int)
  | NewFence
  | Latch (ev_kind : Int) (ev_gen : Int)

def stepLockFence (st : P3LockState) : LockStep -> P3LockState
  | .Fault ev_gen =>
    { lock_latched_gen :=
        os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed st.lock_latched_gen 1 ev_gen st.fence_gen,
      fence_gen := st.fence_gen }
  | .Quarantine ev_gen =>
    { lock_latched_gen :=
        os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed st.lock_latched_gen 2 ev_gen st.fence_gen,
      fence_gen := st.fence_gen }
  | .NewFence =>
    let nfg := if 0 <= st.fence_gen && st.fence_gen < SM_MAX_ID then st.fence_gen + 1 else st.fence_gen
    { lock_latched_gen := 0,
      fence_gen := nfg }
  | .Latch ev_kind ev_gen =>
    { lock_latched_gen :=
        os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed st.lock_latched_gen ev_kind ev_gen st.fence_gen,
      fence_gen := st.fence_gen }

def execP3LockTrace (st : P3LockState) : List LockStep -> P3LockState
  | [] => st
  | ev :: rest => execP3LockTrace (stepLockFence st ev) rest

def noFreshTrustedLockLatch (st : P3LockState) : List LockStep -> Prop
  | [] => True
  | ev :: rest =>
    (match ev with
     | .Fault ev_gen => inFix61 ev_gen
     | .Quarantine ev_gen => inFix61 ev_gen
     | .NewFence => True
     | .Latch ev_kind ev_gen =>
       inFix61 ev_kind /\ inFix61 ev_gen /\
       Not (ev_kind = 3 /\ ev_gen = st.fence_gen /\ st.fence_gen > 0)) /\
    noFreshTrustedLockLatch (stepLockFence st ev) rest

private theorem execP3LockTrace_stays_zero (trace : List LockStep) (st : P3LockState)
    (hz : st.lock_latched_gen = 0)
    (hfg : 1 <= st.fence_gen /\ st.fence_gen <= SM_MAX_ID)
    (ht : noFreshTrustedLockLatch st trace) :
    (execP3LockTrace st trace).lock_latched_gen = 0 /\
    st.fence_gen <= (execP3LockTrace st trace).fence_gen /\
    (execP3LockTrace st trace).fence_gen <= SM_MAX_ID := by
  induction trace generalizing st with
  | nil =>
    unfold execP3LockTrace
    exact And.intro hz (And.intro (Int.le_refl st.fence_gen) hfg.2)
  | cons ev rest ih =>
    unfold execP3LockTrace
    have hev := ht.1
    have hrest := ht.2
    have hfi : inFix61 st.fence_gen := by
      unfold SM_MAX_ID at hfg; unfold inFix61; omega
    have hstep : (stepLockFence st ev).lock_latched_gen = 0 /\
        st.fence_gen <= (stepLockFence st ev).fence_gen /\
        (stepLockFence st ev).fence_gen <= SM_MAX_ID := by
      cases ev with
      | Fault ev_gen =>
        have h0 := p3_next_lock_latched_gen_resets_on_fault_or_quarantine
          st.lock_latched_gen 1 ev_gen st.fence_gen (by unfold inFix61; omega) (Or.inl rfl)
        unfold stepLockFence; dsimp only; rw [h0]
        exact And.intro rfl (And.intro (Int.le_refl st.fence_gen) hfg.2)
      | Quarantine ev_gen =>
        have h0 := p3_next_lock_latched_gen_resets_on_fault_or_quarantine
          st.lock_latched_gen 2 ev_gen st.fence_gen (by unfold inFix61; omega) (Or.inr rfl)
        unfold stepLockFence; dsimp only; rw [h0]
        exact And.intro rfl (And.intro (Int.le_refl st.fence_gen) hfg.2)
      | NewFence =>
        unfold stepLockFence; dsimp only
        unfold SM_MAX_ID at hfg |-
        split
        . rename_i hlt
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
          exact And.intro rfl (And.intro (by omega) (by omega))
        . exact And.intro rfl (And.intro (Int.le_refl st.fence_gen) hfg.2)
      | Latch ev_kind ev_gen =>
        have hk := hev.1
        have hg := hev.2.1
        have hno := hev.2.2
        have hstep0 :
            os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed 0 ev_kind ev_gen st.fence_gen = 0 := by
          unfold os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed
          rw [aFxWrap_of_inFix61 hk, aFxWrap_of_inFix61 hg, aFxWrap_of_inFix61 hfi, w0, w1, w2, w3]
          split
          . rfl
          . split
            . rename_i h34
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h34
              exact absurd (And.intro h34.1.1 (And.intro h34.1.2 h34.2)) hno
            . rfl
        unfold stepLockFence; dsimp only
        rw [hz, hstep0]
        exact And.intro rfl (And.intro (Int.le_refl st.fence_gen) hfg.2)
    have hrec := ih (stepLockFence st ev) hstep.1 (And.intro (by omega) hstep.2.2) hrest
    exact And.intro hrec.1 (And.intro (Int.le_trans hstep.2.1 hrec.2.1) hrec.2.2)

-- Multi-step inductive trace theorem 3: after any fault (1) or quarantine (2), across an arbitrary
-- sequence of Fault, Quarantine, NewFence (advancing fence_gen), and Latch steps with no subsequent
-- trusted lock latch matching the active fence_gen, lock_latched_gen stays 0 and can_complete_lock
-- is ALWAYS 0 for the active fence_gen.
theorem p3_trace_post_fault_never_completes_lock_without_fresh_latch
    (trace : List LockStep) (sess_st cur_gen fault_kind fault_ev_gen fence_gen ks_gen : Int)
    (hs : inFix61 sess_st) (hk : inFix61 fault_kind) (hks : inFix61 ks_gen)
    (hfault : fault_kind = 1 \/ fault_kind = 2)
    (hfg : 1 <= fence_gen /\ fence_gen <= SM_MAX_ID)
    (ht : noFreshTrustedLockLatch
      { lock_latched_gen :=
          os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen fault_kind fault_ev_gen fence_gen,
        fence_gen := fence_gen } trace) :
    let after_fault : P3LockState :=
      { lock_latched_gen :=
          os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen fault_kind fault_ev_gen fence_gen,
        fence_gen := fence_gen }
    let final_st := execP3LockTrace after_fault trace
    final_st.lock_latched_gen = 0 /\
    fence_gen <= final_st.fence_gen /\
    os_ui_hw_sm_os_ui_sm_p3_can_complete_lock_typed sess_st final_st.fence_gen final_st.lock_latched_gen ks_gen = 0 := by
  dsimp only
  have hzero :
      os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen fault_kind fault_ev_gen fence_gen = 0 :=
    p3_next_lock_latched_gen_resets_on_fault_or_quarantine cur_gen fault_kind fault_ev_gen fence_gen hk hfault
  have htr := execP3LockTrace_stays_zero trace
    { lock_latched_gen :=
        os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen fault_kind fault_ev_gen fence_gen,
      fence_gen := fence_gen } hzero hfg ht
  dsimp only at htr
  have hfin_i : inFix61 (execP3LockTrace
    { lock_latched_gen :=
        os_ui_hw_sm_os_ui_sm_p3_next_lock_latched_gen_typed cur_gen fault_kind fault_ev_gen fence_gen,
      fence_gen := fence_gen } trace).fence_gen := by
    unfold SM_MAX_ID at hfg htr; unfold inFix61; omega
  refine And.intro htr.1 (And.intro htr.2.1 ?_)
  rw [htr.1]
  unfold os_ui_hw_sm_os_ui_sm_p3_can_complete_lock_typed
  rw [aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hfin_i, aFxWrap_of_inFix61 hks, w0, w3]
  split
  . rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  . rfl

end OsUiHwSmSafety

-- ===========================================================================
-- Mandatory #print axioms audit for every public theorem (55 theorems)
-- ===========================================================================
#print axioms OsUiHwSmSafety.p3_release_sub_iff
#print axioms OsUiHwSmSafety.p3_custody_required_for_release
#print axioms OsUiHwSmSafety.p3_next_lock_latched_gen_resets_on_fault_or_quarantine
#print axioms OsUiHwSmSafety.p3_next_lock_latched_gen_latches_exact_fence
#print axioms OsUiHwSmSafety.p3_complete_lock_iff
#print axioms OsUiHwSmSafety.p3_fault_blocks_lock_completion_until_fresh_latch
#print axioms OsUiHwSmSafety.p3_quarantine_gen_bumps_only_on_entry
#print axioms OsUiHwSmSafety.p3_quarantine_gen_monotonic_in_range
#print axioms OsUiHwSmSafety.p3_recovery_allowed_iff
#print axioms OsUiHwSmSafety.p7_ev_kind_activating_iff
#print axioms OsUiHwSmSafety.p7_non_activating_kinds_never_activate
#print axioms OsUiHwSmSafety.p7_can_activate_iff
#print axioms OsUiHwSmSafety.p7_can_activate_requires_lock_watermark_quiet_auth_epoch_seq
#print axioms OsUiHwSmSafety.p7_sak_reclaim_terminal_only
#print axioms OsUiHwSmSafety.p7_trunc_floor_monotonic
#print axioms OsUiHwSmSafety.p7_trunc_floor_two_step_monotonic
#print axioms OsUiHwSmSafety.p7_eviction_blocks_pre_floor_activation
#print axioms OsUiHwSmSafety.p6_power_loss_epoch_checked_successor
#print axioms OsUiHwSmSafety.p6_resync_valid_state_iff
#print axioms OsUiHwSmSafety.p6_hw_power_state_valid_iff
#print axioms OsUiHwSmSafety.p6_can_renew_permit_iff
#print axioms OsUiHwSmSafety.p6_renew_permit_blocked_by_guard_failure
#print axioms OsUiHwSmSafety.p6_power_loss_blocks_stale_permit_renewal
#print axioms OsUiHwSmSafety.p6_can_deliver_sample_iff
#print axioms OsUiHwSmSafety.p6_power_loss_blocks_stale_sample_delivery
#print axioms OsUiHwSmSafety.p6_can_enqueue_speaker_iff
#print axioms OsUiHwSmSafety.p6_speaker_blocked_when_fenced_flushing_unconfined_or_stale
#print axioms OsUiHwSmSafety.lf_supervised_rev_handle_range
#print axioms OsUiHwSmSafety.lf_cap_handle_valid_iff
#print axioms OsUiHwSmSafety.lf_rev_handle_disjoint_from_cap_handle
#print axioms OsUiHwSmSafety.lf_mac_handle_ranges
#print axioms OsUiHwSmSafety.lf_host_app_mac_handles_disjoint
#print axioms OsUiHwSmSafety.lf_mac_handles_injective_non_clamped
#print axioms OsUiHwSmSafety.lf_can_burn_receipt_iff
#print axioms OsUiHwSmSafety.lf_can_materialize_outcome_iff
#print axioms OsUiHwSmSafety.lf_decode_dom17_never_reads_result
#print axioms OsUiHwSmSafety.lf_locked_or_quarantined_never_burns_receipt_or_materializes
#print axioms OsUiHwSmSafety.lf_can_focus_request_iff
#print axioms OsUiHwSmSafety.lf_secure_mode_or_locked_or_hidden_blocks_focus_request
#print axioms OsUiHwSmSafety.p3_can_submit_time_iff
#print axioms OsUiHwSmSafety.p3_can_blank_complete_iff
#print axioms OsUiHwSmSafety.p3_blank_complete_requires_positive_monotonic_serial
#print axioms OsUiHwSmSafety.p3_tick_reset_retries_no_premature_clear
#print axioms OsUiHwSmSafety.p3_tick_reset_retries_clears_after_window
#print axioms OsUiHwSmSafety.p3_can_begin_recovery_iff
#print axioms OsUiHwSmSafety.p7_rec_event_authorized_iff
#print axioms OsUiHwSmSafety.p7_rec_event_rejects_stale_att_epoch
#print axioms OsUiHwSmSafety.p7_next_last_loss_monotonic
#print axioms OsUiHwSmSafety.lf_sub_revoke_stale_gen_no_bump
#print axioms OsUiHwSmSafety.lf_can_derive_sub_iff
#print axioms OsUiHwSmSafety.lf_derive_sub_requires_parent_binding_and_zero_input
#print axioms OsUiHwSmSafety.lf_derive_sub_zero_parent_input_forces_zero_child
#print axioms OsUiHwSmSafety.p3_trace_retries_never_decrease_without_reset_window
#print axioms OsUiHwSmSafety.p3_trace_exhausted_retries_never_reenters_recovering
#print axioms OsUiHwSmSafety.p3_trace_post_fault_never_completes_lock_without_fresh_latch
