-- @alien-proof: extracted
/-
  OsUiAccessSafety: universal Lean 4 safety theorems (U0..U16) and literal witnesses (UW1..UW11) proved
  directly over the mechanically extracted desktop decision kernel OsUiAccessExtracted (generated from
  lib/os/ui_access.aln by build/alien-lean; docs/ALIEN-OS-DESKTOP-SHELL-DESIGN.md Sections 4.3-4.4, Appendix D).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide.
-/

import AlienPrelude
import OsUiAccessExtracted
import OsAccessExtracted
open AlienPrelude

namespace OsUiAccessSafety

open OsUiAccessExtracted
open OsAccessExtracted

-- 61-bit fixnum range and the wrap lemmas the proofs need (restated locally, so this module imports only the
-- exact local extraction and the byte-pinned OsAccessExtracted, Section 4.5).
def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

theorem aFxWrap_of_inFix61 {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  by_cases hge : 0 <= n
  . have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]
    split
    . omega
    . rfl
  . have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 = n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [<- h1]
      exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]
    split
    . omega
    . omega

theorem aFxAndInt_inFix61 (a b : Int) : inFix61 (aFxAndInt a b) := by
  unfold aFxAndInt aFxWrap aFxModVal aFxHalf inFix61
  dsimp only
  have h1 : 0 <= Int.emod (Int.ofNat ((Int.emod a 2305843009213693952).toNat &&&
      (Int.emod b 2305843009213693952).toNat)) 2305843009213693952 :=
    Int.emod_nonneg _ (by decide)
  have h2 : Int.emod (Int.ofNat ((Int.emod a 2305843009213693952).toNat &&&
      (Int.emod b 2305843009213693952).toNat)) 2305843009213693952 < 2305843009213693952 :=
    Int.emod_lt_of_pos _ (by decide)
  split <;> omega

theorem aFxWrap_aFxAndInt (a b : Int) : aFxWrap (aFxAndInt a b) = aFxAndInt a b :=
  aFxWrap_of_inFix61 (aFxAndInt_inFix61 a b)

-- The range predicate, stated by its literal bounds (pinned again in OsUiAccessObligations).
theorem inFix61_pin : inFix61 = fun n => -1152921504606846976 <= n /\ n <= 1152921504606846975 := rfl

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def UI_MAX_ID : Int := 4503599627370495

-- ===========================================================================
-- 1. Literal wraps and Bool-shape rewriting
-- ===========================================================================

theorem w0 : aFxWrap 0 = 0 := rfl
theorem w1 : aFxWrap 1 = 1 := rfl
theorem w2 : aFxWrap 2 = 2 := rfl
theorem w3 : aFxWrap 3 = 3 := rfl
theorem w4 : aFxWrap 4 = 4 := rfl
theorem w5 : aFxWrap 5 = 5 := rfl
theorem w6 : aFxWrap 6 = 6 := rfl
theorem w7 : aFxWrap 7 = 7 := rfl
theorem w8 : aFxWrap 8 = 8 := rfl
theorem w14 : aFxWrap 14 = 14 := rfl
theorem w15 : aFxWrap 15 = 15 := rfl
theorem w16 : aFxWrap 16 = 16 := rfl
theorem w31 : aFxWrap 31 = 31 := rfl
theorem w32 : aFxWrap 32 = 32 := rfl
theorem w60 : aFxWrap 60 = 60 := rfl
theorem w63 : aFxWrap 63 = 63 := rfl
theorem w100 : aFxWrap 100 = 100 := rfl
theorem w128 : aFxWrap 128 = 128 := rfl
theorem w1000 : aFxWrap 1000 = 1000 := rfl
theorem w3000 : aFxWrap 3000 = 3000 := rfl
theorem w5000 : aFxWrap 5000 = 5000 := rfl
theorem w30000 : aFxWrap 30000 = 30000 := rfl
theorem w60000 : aFxWrap 60000 = 60000 := rfl
theorem w100000 : aFxWrap 100000 = 100000 := rfl
theorem w400000 : aFxWrap 400000 = 400000 := rfl
theorem w2000000 : aFxWrap 2000000 = 2000000 := rfl
theorem w33177600 : aFxWrap 33177600 = 33177600 := rfl
theorem wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl
theorem wmax4 : aFxWrap 4503599623370495 = 4503599623370495 := rfl
theorem wmax30 : aFxWrap 4503599627340495 = 4503599627340495 := rfl

theorem ite_else_false_eq_true {P : Prop} [Decidable P] (t : Bool) :
    ((if P then t else false) = true) ↔ (P ∧ t = true) := by
  by_cases h : P <;> simp [h]

theorem ite_then_true_eq_true {P : Prop} [Decidable P] (r : Bool) :
    ((if P then true else r) = true) ↔ (P ∨ r = true) := by
  by_cases h : P <;> simp [h]

theorem ite_bool_eq_true {P : Prop} [Decidable P] (a b : Bool) :
    ((if P then a else b) = true) ↔ ((P ∧ a = true) ∨ (¬P ∧ b = true)) := by
  by_cases h : P <;> simp [h]

theorem ite_bool_eq_false {P : Prop} [Decidable P] (a b : Bool) :
    ((if P then a else b) = false) ↔ ((P ∧ a = false) ∨ (¬P ∧ b = false)) := by
  by_cases h : P <;> simp [h]

theorem ite_int_eq {P : Prop} [Decidable P] (a b v : Int) :
    ((if P then a else b) = v) ↔ ((P ∧ a = v) ∨ (¬P ∧ b = v)) := by
  by_cases h : P <;> simp [h]

theorem dite_peel {P : Prop} [Decidable P] {t : Bool} (h : (if _h : P then t else false) = true) :
    P ∧ t = true := by
  by_cases hp : P <;> simp_all

theorem flag_true {x : Int} (h : inFix61 x) (v : x = 0 ∨ x = 1) : os_ui_access_os_ui_flag_p_typed x = true := by
  simp only [os_ui_access_os_ui_flag_p_typed, Bool.or_eq_true, decide_eq_true_eq, aFxWrap_of_inFix61 h, w0, w1]
  exact v

theorem ts_true {x : Int} (h : inFix61 x) (v : 0 ≤ x ∧ x ≤ 4503599627370495) : os_ui_access_os_ui_valid_ts_p_typed x = true := by
  simp only [os_ui_access_os_ui_valid_ts_p_typed, Bool.and_eq_true, decide_eq_true_eq, aFxWrap_of_inFix61 h, w0, wmax]
  omega

-- ===========================================================================
-- 2. U0: the desktop lifecycle check is AlienFS Root 8, pointwise
-- ===========================================================================

theorem U0_lifecycle_equiv_alienfs
    (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom
     cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep : Int) :
    os_ui_access_os_ui_lifecycle_ok_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep =
    os_acc_lifecycle_ok_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep := by
  rfl

-- ===========================================================================
-- 3. U1: layer confinement (Root 5)
-- ===========================================================================

theorem U1_layer_confinement (kind layer holder quarantined : Int)
    (hk : inFix61 kind) (hl : inFix61 layer) (hh : inFix61 holder) (hq : inFix61 quarantined)
    (hok : os_ui_access_os_ui_layer_allowed_core_typed kind layer holder quarantined = true) :
    layer ≠ 4 ∧ kind ≠ 2 ∧ holder ≠ 1 ∧
    (layer = 3 ↔ (holder = 0 ∧ kind = 4)) ∧
    ((layer = 0 ∨ layer = 2) ↔ (holder = 0 ∧ kind = 5)) ∧
    (holder = 4 → kind = 1 ∧ layer = 1) ∧
    (kind = 3 → holder = 2) ∧
    (quarantined = 1 → holder = 0) := by
  simp only [os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_flag_p_typed,
    dite_eq_ite, ite_else_false_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, aFxWrap_of_inFix61 hk, aFxWrap_of_inFix61 hl, aFxWrap_of_inFix61 hh,
    aFxWrap_of_inFix61 hq, w0, w1, w2, w3, w4, w5] at hok
  omega

-- ===========================================================================
-- 4. Elimination lemmas for the large pure helpers
-- ===========================================================================

theorem act_dom_elim (presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth : Int)
    (h_presented : inFix61 presented) (h_presented_us : inFix61 presented_us) (h_presented_input_seq : inFix61 presented_input_seq) (h_delay_us : inFix61 delay_us) (h_geom_ep : inFix61 geom_ep) (h_live_geom_ep : inFix61 live_geom_ep) (h_content_ep : inFix61 content_ep) (h_live_content_ep : inFix61 live_content_ep) (h_visible : inFix61 visible) (h_evidence_ok : inFix61 evidence_ok) (h_ev_kind : inFix61 ev_kind) (h_ev_us : inFix61 ev_us) (h_ev_seq : inFix61 ev_seq) (h_ev_lag_us : inFix61 ev_lag_us) (h_press_us : inFix61 press_us) (h_press_seq : inFix61 press_seq) (h_entered_us : inFix61 entered_us) (h_entered_seq : inFix61 entered_seq) (h_same_target : inFix61 same_target) (h_quiet_ok : inFix61 quiet_ok) (h_need_auth_dev : inFix61 need_auth_dev) (h_ev_dev_auth : inFix61 ev_dev_auth)
    (hok : os_ui_access_os_ui_activation_domain_p_typed presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth = true) :
    (presented = 0 ∨ presented = 1) ∧ (visible = 0 ∨ visible = 1) ∧ (evidence_ok = 0 ∨ evidence_ok = 1) ∧ (same_target = 0 ∨ same_target = 1) ∧ (quiet_ok = 0 ∨ quiet_ok = 1) ∧ (need_auth_dev = 0 ∨ need_auth_dev = 1) ∧ (ev_dev_auth = 0 ∨ ev_dev_auth = 1) ∧
    0 ≤ presented_us ∧ presented_us ≤ 4503599623370495 ∧ 0 ≤ presented_input_seq ∧ presented_input_seq ≤ 4503599627370495 ∧ 400000 ≤ delay_us ∧ delay_us ≤ 2000000 ∧
    1 ≤ geom_ep ∧ geom_ep ≤ 4503599627370495 ∧ 1 ≤ live_geom_ep ∧ live_geom_ep ≤ 4503599627370495 ∧ 1 ≤ content_ep ∧ content_ep ≤ 4503599627370495 ∧ 1 ≤ live_content_ep ∧ live_content_ep ≤ 4503599627370495 ∧
    (ev_kind = 3 ∨ ev_kind = 6) ∧ 0 ≤ ev_us ∧ ev_us ≤ 4503599627370495 ∧ 1 ≤ ev_seq ∧ ev_seq ≤ 4503599627370495 ∧ 0 ≤ ev_lag_us ∧ ev_lag_us ≤ 4503599627370495 ∧
    (ev_kind = 3 → (0 ≤ press_us ∧ press_us ≤ 4503599627370495 ∧ 0 ≤ entered_us ∧ entered_us ≤ 4503599627370495 ∧ 1 ≤ press_seq ∧ press_seq ≤ 4503599627370495 ∧ 1 ≤ entered_seq ∧ entered_seq ≤ 4503599627370495 ∧ need_auth_dev = 0)) ∧
    (ev_kind ≠ 3 → (press_us = 0 ∧ press_seq = 0 ∧ entered_us = 0 ∧ entered_seq = 0 ∧ same_target = 0)) := by
  unfold os_ui_access_os_ui_activation_domain_p_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_presented, aFxWrap_of_inFix61 h_presented_us, aFxWrap_of_inFix61 h_presented_input_seq, aFxWrap_of_inFix61 h_delay_us, aFxWrap_of_inFix61 h_geom_ep, aFxWrap_of_inFix61 h_live_geom_ep, aFxWrap_of_inFix61 h_content_ep, aFxWrap_of_inFix61 h_live_content_ep, aFxWrap_of_inFix61 h_visible, aFxWrap_of_inFix61 h_evidence_ok, aFxWrap_of_inFix61 h_ev_kind, aFxWrap_of_inFix61 h_ev_us, aFxWrap_of_inFix61 h_ev_seq, aFxWrap_of_inFix61 h_ev_lag_us, aFxWrap_of_inFix61 h_press_us, aFxWrap_of_inFix61 h_press_seq, aFxWrap_of_inFix61 h_entered_us, aFxWrap_of_inFix61 h_entered_seq, aFxWrap_of_inFix61 h_same_target, aFxWrap_of_inFix61 h_quiet_ok, aFxWrap_of_inFix61 h_need_auth_dev, aFxWrap_of_inFix61 h_ev_dev_auth] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 hok
  omega

theorem complete_dom_elim (caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined : Int)
    (h_caller_dom : inFix61 caller_dom) (h_owner_dom : inFix61 owner_dom) (h_req_dom : inFix61 req_dom) (h_kind : inFix61 kind) (h_state : inFix61 state) (h_decision : inFix61 decision) (h_req_live : inFix61 req_live) (h_req_gen : inFix61 req_gen) (h_live_req_gen : inFix61 live_req_gen) (h_req_boot : inFix61 req_boot) (h_live_boot : inFix61 live_boot) (h_owner_gen : inFix61 owner_gen) (h_live_owner_gen : inFix61 live_owner_gen) (h_req_win_live : inFix61 req_win_live) (h_obj_id : inFix61 obj_id) (h_bound_match : inFix61 bound_match) (h_eligible : inFix61 eligible) (h_now_ms : inFix61 now_ms) (h_deadline_ms : inFix61 deadline_ms) (h_confirm_ms : inFix61 confirm_ms) (h_owner_limit_ms : inFix61 owner_limit_ms) (h_page_visible : inFix61 page_visible) (h_framed_ro : inFix61 framed_ro) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_complete_domain_p_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined = true) :
    1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ owner_dom ∧ owner_dom ≤ 4503599627370495 ∧ 1 ≤ req_dom ∧ req_dom ≤ 4503599627370495 ∧
    (kind = 1 ∨ kind = 2 ∨ kind = 4) ∧ 0 ≤ state ∧ state ≤ 4 ∧ 1 ≤ decision ∧ decision ≤ 2 ∧
    (req_live = 0 ∨ req_live = 1) ∧ 1 ≤ req_gen ∧ req_gen ≤ 4503599627370495 ∧ 1 ≤ live_req_gen ∧ live_req_gen ≤ 4503599627370495 ∧ 1 ≤ req_boot ∧ req_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ owner_gen ∧ owner_gen ≤ 4503599627370495 ∧ 1 ≤ live_owner_gen ∧ live_owner_gen ≤ 4503599627370495 ∧
    (req_win_live = 0 ∨ req_win_live = 1) ∧ 0 ≤ obj_id ∧ obj_id ≤ 4503599627370495 ∧ (kind = 1 ∨ obj_id = 0) ∧ (bound_match = 0 ∨ bound_match = 1) ∧ (eligible = 0 ∨ eligible = 1) ∧
    0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ deadline_ms ∧ deadline_ms ≤ 4503599627370495 ∧ 0 ≤ confirm_ms ∧ confirm_ms ≤ 4503599627370495 ∧ 1 ≤ owner_limit_ms ∧ owner_limit_ms ≤ 60000 ∧
    (page_visible = 0 ∨ page_visible = 1) ∧ (framed_ro = 0 ∨ framed_ro = 1) ∧ (quarantined = 0 ∨ quarantined = 1) := by
  unfold os_ui_access_os_ui_complete_domain_p_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  obtain ⟨c22, hok⟩ := dite_peel hok
  obtain ⟨c23, hok⟩ := dite_peel hok
  obtain ⟨c24, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_owner_dom, aFxWrap_of_inFix61 h_req_dom, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_state, aFxWrap_of_inFix61 h_decision, aFxWrap_of_inFix61 h_req_live, aFxWrap_of_inFix61 h_req_gen, aFxWrap_of_inFix61 h_live_req_gen, aFxWrap_of_inFix61 h_req_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_owner_gen, aFxWrap_of_inFix61 h_live_owner_gen, aFxWrap_of_inFix61 h_req_win_live, aFxWrap_of_inFix61 h_obj_id, aFxWrap_of_inFix61 h_bound_match, aFxWrap_of_inFix61 h_eligible, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_deadline_ms, aFxWrap_of_inFix61 h_confirm_ms, aFxWrap_of_inFix61 h_owner_limit_ms, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_framed_ro, aFxWrap_of_inFix61 h_quarantined] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 hok
  omega

theorem media_live_elim (sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined : Int)
    (h_sess_state : inFix61 sess_state) (h_latest_ind : inFix61 latest_ind) (h_ind_seq : inFix61 ind_seq) (h_presented_frame_seq : inFix61 presented_frame_seq) (h_ind_ep : inFix61 ind_ep) (h_sess_ep : inFix61 sess_ep) (h_last_present_ms : inFix61 last_present_ms) (h_now_ms : inFix61 now_ms) (h_stall_ms : inFix61 stall_ms) (h_win_shown : inFix61 win_shown) (h_page_visible : inFix61 page_visible) (h_evidence_ok : inFix61 evidence_ok) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_media_live_p_typed sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined = true) :
    0 ≤ sess_state ∧ sess_state ≤ 3 ∧ (latest_ind = 0 ∨ latest_ind = 1) ∧ 0 ≤ ind_seq ∧ ind_seq ≤ 4503599627370495 ∧ 0 ≤ presented_frame_seq ∧ presented_frame_seq ≤ 4503599627370495 ∧
    1 ≤ ind_ep ∧ ind_ep ≤ 4503599627370495 ∧ 1 ≤ sess_ep ∧ sess_ep ≤ 4503599627370495 ∧ 0 ≤ last_present_ms ∧ last_present_ms ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 100 ≤ stall_ms ∧ stall_ms ≤ 1000 ∧
    (win_shown = 0 ∨ win_shown = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (evidence_ok = 0 ∨ evidence_ok = 1) ∧ (quarantined = 0 ∨ quarantined = 1) ∧
    sess_state = 2 ∧ latest_ind = 1 ∧ 1 ≤ ind_seq ∧ ind_seq ≤ presented_frame_seq ∧ ind_ep = sess_ep ∧
    last_present_ms ≤ now_ms ∧ now_ms ≤ last_present_ms + stall_ms ∧
    win_shown = 1 ∧ page_visible = 1 ∧ evidence_ok = 1 ∧ quarantined = 0 := by
  unfold os_ui_access_os_ui_media_live_p_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  obtain ⟨c22, hok⟩ := dite_peel hok
  obtain ⟨c23, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_sess_state, aFxWrap_of_inFix61 h_latest_ind, aFxWrap_of_inFix61 h_ind_seq, aFxWrap_of_inFix61 h_presented_frame_seq, aFxWrap_of_inFix61 h_ind_ep, aFxWrap_of_inFix61 h_sess_ep, aFxWrap_of_inFix61 h_last_present_ms, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_stall_ms, aFxWrap_of_inFix61 h_win_shown, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_evidence_ok, aFxWrap_of_inFix61 h_quarantined] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 hok
  have hs_lastpresentmsstallms : aFxWrap (last_present_ms + stall_ms) = last_present_ms + stall_ms := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [hs_lastpresentmsstallms] at *
  omega

theorem derive_shape_elim (p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots quarantined : Int)
    (h_p_cap_kind : inFix61 p_cap_kind) (h_p_kind : inFix61 p_kind) (h_p_rights : inFix61 p_rights) (h_p_in_mask : inFix61 p_in_mask) (h_p_depth : inFix61 p_depth) (h_p_flags : inFix61 p_flags) (h_p_lease : inFix61 p_lease) (h_c_rights : inFix61 c_rights) (h_c_in_mask : inFix61 c_in_mask) (h_c_depth : inFix61 c_depth) (h_c_flags : inFix61 c_flags) (h_c_lease : inFix61 c_lease) (h_tgt_holder : inFix61 tgt_holder) (h_tgt_untrusted : inFix61 tgt_untrusted) (h_tgt_live : inFix61 tgt_live) (h_tgt_allowed : inFix61 tgt_allowed) (h_dom_slots : inFix61 dom_slots) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_derive_shape_ok_p_typed p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots quarantined = true) :
    0 ≤ p_cap_kind ∧ p_cap_kind ≤ 5 ∧ 0 ≤ p_kind ∧ p_kind ≤ 5 ∧ 0 ≤ p_rights ∧ p_rights ≤ 15 ∧ 0 ≤ c_rights ∧ c_rights ≤ 15 ∧
    0 ≤ p_in_mask ∧ p_in_mask ≤ 31 ∧ 0 ≤ c_in_mask ∧ c_in_mask ≤ 31 ∧ 0 ≤ p_depth ∧ p_depth ≤ 2 ∧ 0 ≤ c_depth ∧ c_depth ≤ 2 ∧
    0 ≤ p_flags ∧ p_flags ≤ 7 ∧ 0 ≤ c_flags ∧ c_flags ≤ 7 ∧ 0 ≤ p_lease ∧ p_lease ≤ 4503599627370495 ∧ 0 ≤ c_lease ∧ c_lease ≤ 4503599627370495 ∧
    0 ≤ tgt_holder ∧ tgt_holder ≤ 4 ∧ (tgt_untrusted = 0 ∨ tgt_untrusted = 1) ∧ (tgt_live = 0 ∨ tgt_live = 1) ∧ (tgt_allowed = 0 ∨ tgt_allowed = 1) ∧ (quarantined = 0 ∨ quarantined = 1) ∧ 0 ≤ dom_slots ∧ dom_slots ≤ 4503599627370495 ∧
    p_cap_kind = 1 ∧ (p_kind = 0 ∨ p_kind = 1) ∧ aFxAndInt p_rights 2 = 2 ∧ p_flags = 0 ∧
    aFxAndInt c_rights p_rights = c_rights ∧ aFxAndInt c_in_mask p_in_mask = c_in_mask ∧
    p_depth ≤ 1 ∧ c_depth = p_depth + 1 ∧ (p_lease = 0 ∨ (1 ≤ c_lease ∧ c_lease ≤ p_lease)) ∧
    (tgt_holder = 3 ∨ tgt_holder = 4) ∧ (tgt_untrusted = 1 ↔ tgt_holder = 4) ∧
    tgt_live = 1 ∧ tgt_allowed = 1 ∧ dom_slots < 128 ∧ quarantined = 0 ∧ aFxAndInt c_flags 3 = 0 ∧
    (tgt_untrusted = 1 → (aFxAndInt c_rights 14 = 0 ∧ c_in_mask = 0 ∧ aFxAndInt c_flags 4 = 4)) ∧
    (tgt_untrusted ≠ 1 → c_flags = 0) := by
  unfold os_ui_access_os_ui_derive_shape_ok_p_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  obtain ⟨c22, hok⟩ := dite_peel hok
  obtain ⟨c23, hok⟩ := dite_peel hok
  obtain ⟨c24, hok⟩ := dite_peel hok
  obtain ⟨c25, hok⟩ := dite_peel hok
  obtain ⟨c26, hok⟩ := dite_peel hok
  obtain ⟨c27, hok⟩ := dite_peel hok
  obtain ⟨c28, hok⟩ := dite_peel hok
  obtain ⟨c29, hok⟩ := dite_peel hok
  obtain ⟨c30, hok⟩ := dite_peel hok
  obtain ⟨c31, hok⟩ := dite_peel hok
  obtain ⟨c32, hok⟩ := dite_peel hok
  obtain ⟨c33, hok⟩ := dite_peel hok
  obtain ⟨c34, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_p_cap_kind, aFxWrap_of_inFix61 h_p_kind, aFxWrap_of_inFix61 h_p_rights, aFxWrap_of_inFix61 h_p_in_mask, aFxWrap_of_inFix61 h_p_depth, aFxWrap_of_inFix61 h_p_flags, aFxWrap_of_inFix61 h_p_lease, aFxWrap_of_inFix61 h_c_rights, aFxWrap_of_inFix61 h_c_in_mask, aFxWrap_of_inFix61 h_c_depth, aFxWrap_of_inFix61 h_c_flags, aFxWrap_of_inFix61 h_c_lease, aFxWrap_of_inFix61 h_tgt_holder, aFxWrap_of_inFix61 h_tgt_untrusted, aFxWrap_of_inFix61 h_tgt_live, aFxWrap_of_inFix61 h_tgt_allowed, aFxWrap_of_inFix61 h_dom_slots, aFxWrap_of_inFix61 h_quarantined] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 hok
  have hs_pdepth1 : aFxWrap (p_depth + 1) = p_depth + 1 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [hs_pdepth1] at *
  omega

-- ===========================================================================
-- 5. Root soundness: U2, U5, U6, U7, U8, U10, U11, U13, U16
-- ===========================================================================

private theorem fxMod_toNat_lt (a : Int) :
    (Int.emod a 2305843009213693952).toNat < 2305843009213693952 := by
  have h0 : 0 ≤ Int.emod a 2305843009213693952 := Int.emod_nonneg a (by decide)
  have h1 : Int.emod a 2305843009213693952 < 2305843009213693952 := Int.emod_lt_of_pos a (by decide)
  omega

private theorem fxWrap_ofNat_eq_zero {n : Nat} (hn : n < 2305843009213693952)
    (h : aFxWrap (Int.ofNat n) = 0) : n = 0 := by
  unfold aFxWrap aFxModVal aFxHalf at h
  dsimp only at h
  have hof : Int.ofNat n = (n : Int) := rfl
  rw [hof] at h
  have hmod : Int.emod (n : Int) 2305843009213693952 = (n : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod] at h
  split at h <;> omega

private theorem fxWrap_ofNat_eq_val {n v : Nat} (hn : n < 2305843009213693952) (hv : v < 1152921504606846976)
    (h : aFxWrap (Int.ofNat n) = (v : Int)) : n = v := by
  unfold aFxWrap aFxModVal aFxHalf at h
  dsimp only at h
  have hof : Int.ofNat n = (n : Int) := rfl
  rw [hof] at h
  have hmod : Int.emod (n : Int) 2305843009213693952 = (n : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod] at h
  split at h <;> omega

private theorem fxWrap_ofNat_nonneg {n : Nat} (hn : n < 2305843009213693952)
    (h : aFxWrap (Int.ofNat n) ≥ 0) : n < 1152921504606846976 := by
  unfold aFxWrap aFxModVal aFxHalf at h
  dsimp only at h
  have hof : Int.ofNat n = (n : Int) := rfl
  rw [hof] at h
  have hmod : Int.emod (n : Int) 2305843009213693952 = (n : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod] at h
  split at h <;> omega

private theorem fxWrap_ofNat_inFix61 {n : Nat} (hn : n < 2305843009213693952) :
    inFix61 (aFxWrap (Int.ofNat n)) := by
  unfold aFxWrap aFxModVal aFxHalf inFix61
  dsimp only
  have hof : Int.ofNat n = (n : Int) := rfl
  rw [hof]
  have hmod : Int.emod (n : Int) 2305843009213693952 = (n : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  split <;> omega

private theorem fxWrap_eq_zero_of_toNat {a : Int} (h : (Int.emod a 2305843009213693952).toNat = 0) :
    aFxWrap a = 0 := by
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  have h0 : 0 ≤ Int.emod a 2305843009213693952 := Int.emod_nonneg a (by decide)
  have hm : Int.emod a 2305843009213693952 = 0 := by omega
  rw [hm]
  decide

private theorem nat_or_eq_zero {a b : Nat} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    have hb := congrArg (fun n => Nat.testBit n i) h
    simp [Nat.testBit_or] at hb
    simp [hb.1]
  · apply Nat.eq_of_testBit_eq; intro i
    have hb := congrArg (fun n => Nat.testBit n i) h
    simp [Nat.testBit_or] at hb
    simp [hb.2]

private theorem nat_xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hb := congrArg (fun n => Nat.testBit n i) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hb
  cases ha : a.testBit i <;> cases hbb : b.testBit i <;> simp [ha, hbb] at hb ⊢

private theorem fxOr_eq_zero {a b : Int} (h : aFxWrap (aFxOrInt a b) = 0) :
    aFxWrap a = 0 ∧ aFxWrap b = 0 := by
  unfold aFxOrInt aFxModVal at h
  have hor_lt : (Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat < 2305843009213693952 :=
    Nat.or_lt_two_pow (n := 61) (fxMod_toNat_lt a) (fxMod_toNat_lt b)
  rw [aFxWrap_of_inFix61 (fxWrap_ofNat_inFix61 hor_lt)] at h
  have h0 := nat_or_eq_zero (fxWrap_ofNat_eq_zero hor_lt h)
  exact ⟨fxWrap_eq_zero_of_toNat h0.1, fxWrap_eq_zero_of_toNat h0.2⟩

private theorem fxXor_eq_zero {a b : Int} (h : aFxWrap (aFxXorInt a b) = 0) :
    aFxWrap a = aFxWrap b := by
  unfold aFxXorInt aFxModVal at h
  have hlt : (Int.emod a 2305843009213693952).toNat ^^^ (Int.emod b 2305843009213693952).toNat < 2305843009213693952 :=
    Nat.xor_lt_two_pow (n := 61) (fxMod_toNat_lt a) (fxMod_toNat_lt b)
  rw [aFxWrap_of_inFix61 (fxWrap_ofNat_inFix61 hlt)] at h
  have hxeq := nat_xor_eq_zero (fxWrap_ofNat_eq_zero hlt h)
  have ha0 : 0 ≤ Int.emod a 2305843009213693952 := Int.emod_nonneg a (by decide)
  have hb0 : 0 ≤ Int.emod b 2305843009213693952 := Int.emod_nonneg b (by decide)
  have hmeq : Int.emod a 2305843009213693952 = Int.emod b 2305843009213693952 := by omega
  unfold aFxWrap aFxModVal
  rw [hmeq]

private theorem nat_lt_half_of_bit60_false {n : Nat} (hn : n < 2305843009213693952)
    (hb : n.testBit 60 = false) : n < 1152921504606846976 := by
  match Nat.lt_or_ge n 1152921504606846976 with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have hdiv : n / 2 ^ 60 = 1 := by omega
    have ht : n.testBit 60 = true := by simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hb] at ht; contradiction

private theorem fxOr_nonneg {a b : Int} (h : aFxWrap (aFxOrInt a b) ≥ 0) :
    aFxWrap a ≥ 0 ∧ aFxWrap b ≥ 0 := by
  unfold aFxOrInt aFxModVal at h
  have ha := fxMod_toNat_lt a
  have hb := fxMod_toNat_lt b
  have hor_lt : (Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat < 2305843009213693952 :=
    Nat.or_lt_two_pow (n := 61) ha hb
  rw [aFxWrap_of_inFix61 (fxWrap_ofNat_inFix61 hor_lt)] at h
  have hlt60 := fxWrap_ofNat_nonneg hor_lt h
  have hbit60 : (((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat).testBit 60) = false :=
    Nat.testBit_lt_two_pow hlt60
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hbit60
  have hlt_a := nat_lt_half_of_bit60_false ha hbit60.1
  have hlt_b := nat_lt_half_of_bit60_false hb hbit60.2
  have ha0 : 0 ≤ Int.emod a 2305843009213693952 := Int.emod_nonneg a (by decide)
  have hb0 : 0 ≤ Int.emod b 2305843009213693952 := Int.emod_nonneg b (by decide)
  constructor <;> (unfold aFxWrap aFxModVal aFxHalf; dsimp only; split <;> omega)

private theorem nat_and_high_zero_lt {u k : Nat} (hk : k ≤ 60) (hu : u < 2 ^ 61)
    (h0 : u &&& (2 ^ 61 - 2 ^ k) = 0) : u < 2 ^ k := by
  have heq : u = u % 2 ^ k := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp [hi]
    · simp only [hi, decide_false, Bool.false_and]
      by_cases hi61 : i < 61
      · have hmask_bit : (2 ^ 61 - 2 ^ k).testBit i = true := by
          have hmul : 2 ^ 61 - 2 ^ k = (2 ^ (61 - k) - 1) * 2 ^ k := by
            rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [hmul]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv2 : ((2 ^ (61 - k) - 1) * 2 ^ k) / 2 ^ i = 2 ^ (61 - i) - 1 := by
            have hp : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
            rw [hp, Nat.mul_comm (2 ^ (61 - k) - 1), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k)]
            have hsub : 2 ^ (61 - k) - 1 = 2 ^ (i - k) * (2 ^ (61 - i) - 1) + (2 ^ (i - k) - 1) := by
              have h1 : 2 ^ (i - k) * 2 ^ (61 - i) = 2 ^ (61 - k) := by rw [← Nat.pow_add]; congr 1; omega
              have h2 : 1 ≤ 2 ^ (i - k) := Nat.one_le_two_pow
              have h3 : 1 ≤ 2 ^ (61 - i) := Nat.one_le_two_pow
              have hle : 2 ^ (i - k) ≤ 2 ^ (61 - k) := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.mul_sub_left_distrib, Nat.mul_one, h1]; omega
            rw [hsub, Nat.mul_add_div (Nat.two_pow_pos (i - k)),
                Nat.div_eq_of_lt (by have := @Nat.one_le_two_pow (i - k); omega), Nat.add_zero]
          rw [hdiv2]
          have hpos : 2 ≤ 2 ^ (61 - i) :=
            Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          have heven : 2 ^ (61 - i) % 2 = 0 := by
            have : 61 - i = (60 - i) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          have hodd : (2 ^ (61 - i) - 1) % 2 = 1 := by omega
          simp [Nat.and_one_is_mod, hodd]
          omega
        have h0b := congrArg (fun n => Nat.testBit n i) h0
        simp [Nat.testBit_and, hmask_bit] at h0b
        exact h0b
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [heq]
  exact Nat.mod_lt u (Nat.two_pow_pos k)

private theorem fxAnd_high_zero {x : Int} {k : Nat} (hk : k ≤ 60)
    (hx : inFix61 x)
    (h : aFxWrap (aFxAndInt x (-(Int.ofNat (2 ^ k)))) = 0) :
    0 ≤ x ∧ x < (2 ^ k : Int) := by
  rw [aFxWrap_aFxAndInt] at h
  unfold aFxAndInt aFxModVal at h
  have hxn := fxMod_toNat_lt x
  have hand_lt : (Int.emod x 2305843009213693952).toNat &&& (Int.emod (-(Int.ofNat (2 ^ k))) 2305843009213693952).toNat < 2305843009213693952 :=
    Nat.lt_of_le_of_lt Nat.and_le_left hxn
  have h0 := fxWrap_ofNat_eq_zero hand_lt h
  have hpow : (2 : Nat) ^ k ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hk
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h260 : 2 ^ 60 = 1152921504606846976 := by decide
  have h261 : 2 ^ 61 = 2305843009213693952 := by decide
  have hm_val : (Int.emod (-(Int.ofNat (2 ^ k))) 2305843009213693952).toNat = 2 ^ 61 - 2 ^ k := by
    have hof : Int.ofNat (2 ^ k) = ((2 ^ k : Nat) : Int) := rfl
    rw [hof]
    have hlo : (1 : Int) ≤ ((2 ^ k : Nat) : Int) := by omega
    have hhi : ((2 ^ k : Nat) : Int) ≤ 1152921504606846976 := by omega
    have h1 : Int.emod (-((2 ^ k : Nat) : Int)) 2305843009213693952 = 2305843009213693952 - ((2 ^ k : Nat) : Int) := by
      have h2 : Int.emod (-((2 ^ k : Nat) : Int) + 2305843009213693952) 2305843009213693952 =
          2305843009213693952 - ((2 ^ k : Nat) : Int) := by
        have hlt : Int.emod (-((2 ^ k : Nat) : Int) + 2305843009213693952) 2305843009213693952 =
            -((2 ^ k : Nat) : Int) + 2305843009213693952 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        omega
      have h3 : (-((2 ^ k : Nat) : Int) + 2305843009213693952).emod 2305843009213693952 =
          (-((2 ^ k : Nat) : Int)).emod 2305843009213693952 := Int.add_emod_right _ _
      omega
    rw [h1]; omega
  rw [hm_val] at h0
  have hlt_k : (Int.emod x 2305843009213693952).toNat < 2 ^ k :=
    nat_and_high_zero_lt hk (by omega) h0
  unfold inFix61 at hx
  have hpow_int : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
  by_cases hge0 : 0 ≤ x
  · have hmod : Int.emod x 2305843009213693952 = x := Int.emod_eq_of_lt hge0 (by omega)
    rw [hmod] at hlt_k; omega
  · have hmod : Int.emod x 2305843009213693952 = x + 2305843009213693952 := by
      have h1 : Int.emod (x + 2305843009213693952) 2305843009213693952 = x + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [← h1]; exact (Int.add_emod_right x _).symm
    rw [hmod] at hlt_k; omega

private theorem fxOr_high_zero {a b m : Int}
    (h : aFxWrap (aFxAndInt (aFxOrInt a b) m) = 0) :
    aFxWrap (aFxAndInt a m) = 0 ∧ aFxWrap (aFxAndInt b m) = 0 := by
  rw [aFxWrap_aFxAndInt] at h ⊢
  unfold aFxAndInt aFxOrInt aFxModVal at h
  have hor_lt : (Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat < 2305843009213693952 :=
    Nat.or_lt_two_pow (n := 61) (fxMod_toNat_lt a) (fxMod_toNat_lt b)
  have hmod_or : (Int.emod (aFxWrap (Int.ofNat ((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat))) 2305843009213693952).toNat =
      (Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat := by
    unfold aFxWrap aFxModVal aFxHalf
    dsimp only
    have hof : Int.ofNat ((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat) =
        (((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) := rfl
    rw [hof]
    have hm : Int.emod (((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) 2305843009213693952 =
        (((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]
    split
    · have h1 : Int.emod ((((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) - 2305843009213693952) 2305843009213693952 =
          (((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) := by
        have hadd : (((((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) - 2305843009213693952) + 2305843009213693952).emod 2305843009213693952 =
            ((((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) - 2305843009213693952).emod 2305843009213693952 :=
          Int.add_emod_right _ _
        have hcancel : ((((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) - 2305843009213693952) + 2305843009213693952 =
            (((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat : Nat) : Int) := by omega
        rw [hcancel, hm] at hadd; exact hadd.symm
      rw [h1]; omega
    · rw [hm]; omega
  rw [hmod_or] at h
  have hlt : (((Int.emod a 2305843009213693952).toNat ||| (Int.emod b 2305843009213693952).toNat) &&&
      (Int.emod m 2305843009213693952).toNat) < 2305843009213693952 :=
    Nat.lt_of_le_of_lt Nat.and_le_left hor_lt
  have h0 := fxWrap_ofNat_eq_zero hlt h
  have hdist : (((Int.emod a 2305843009213693952).toNat &&& (Int.emod m 2305843009213693952).toNat) |||
      ((Int.emod b 2305843009213693952).toNat &&& (Int.emod m 2305843009213693952).toNat)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hb := congrArg (fun n => Nat.testBit n i) h0
    simp [Nat.testBit_or, Nat.testBit_and] at hb ⊢
    exact ⟨fun h1 => hb (Or.inl h1), fun h2 => hb (Or.inr h2)⟩
  obtain ⟨ha0, hb0⟩ := nat_or_eq_zero hdist
  constructor
  · unfold aFxAndInt aFxModVal; rw [ha0]; decide
  · rw [aFxWrap_aFxAndInt]; unfold aFxAndInt aFxModVal; rw [hb0]; decide

private theorem fxAnd_sinks_ok {x : Int} (hx : inFix61 x)
    (h : aFxWrap (aFxAndInt x (-62)) = 2) :
    0 ≤ x ∧ x ≤ 63 ∧ aFxAndInt x 2 = 2 := by
  rw [aFxWrap_aFxAndInt] at h
  have hv : (Int.emod x 2305843009213693952).toNat &&& 2305843009213693890 = 2 := by
    unfold aFxAndInt aFxModVal at h
    have hm62 : (Int.emod (-62) 2305843009213693952).toNat = 2305843009213693890 := by decide
    rw [hm62] at h
    exact fxWrap_ofNat_eq_val (Nat.lt_of_le_of_lt Nat.and_le_left (fxMod_toNat_lt x)) (by decide) h
  have hhigh : aFxWrap (aFxAndInt x (-(Int.ofNat (2 ^ 6)))) = 0 := by
    rw [aFxWrap_aFxAndInt]; unfold aFxAndInt aFxModVal
    have hm64 : (Int.emod (-(Int.ofNat (2 ^ 6))) 2305843009213693952).toNat = 2305843009213693888 := by decide
    rw [hm64]
    have hsub : (Int.emod x 2305843009213693952).toNat &&& 2305843009213693888 = 0 := by
      have hmask : 2305843009213693888 = 2305843009213693890 &&& 2305843009213693888 := by decide
      rw [hmask, ← Nat.and_assoc, hv]; decide
    rw [hsub]; decide
  have hr := fxAnd_high_zero (k := 6) (by decide) hx hhigh
  have hb2 : aFxAndInt x 2 = 2 := by
    unfold aFxAndInt aFxModVal
    have hm2 : (Int.emod 2 2305843009213693952).toNat = 2 := by decide
    rw [hm2]
    have h2 : (Int.emod x 2305843009213693952).toNat &&& 2 = 2 := by
      have hm : (2 : Nat) = 2305843009213693890 &&& 2 := by decide
      conv => lhs; rw [hm]
      rw [← Nat.and_assoc, hv]; decide
    rw [h2]; decide
  exact ⟨hr.1, by omega, hb2⟩

private theorem fxAnd_rights_ok {x : Int} (hx : inFix61 x)
    (h : aFxWrap (aFxAndInt x (-15)) = 1) :
    0 ≤ x ∧ x ≤ 15 ∧ aFxAndInt x 1 = 1 := by
  rw [aFxWrap_aFxAndInt] at h
  have hv : (Int.emod x 2305843009213693952).toNat &&& 2305843009213693937 = 1 := by
    unfold aFxAndInt aFxModVal at h
    have hm15 : (Int.emod (-15) 2305843009213693952).toNat = 2305843009213693937 := by decide
    rw [hm15] at h
    exact fxWrap_ofNat_eq_val (Nat.lt_of_le_of_lt Nat.and_le_left (fxMod_toNat_lt x)) (by decide) h
  have hhigh : aFxWrap (aFxAndInt x (-(Int.ofNat (2 ^ 4)))) = 0 := by
    rw [aFxWrap_aFxAndInt]; unfold aFxAndInt aFxModVal
    have hm16 : (Int.emod (-(Int.ofNat (2 ^ 4))) 2305843009213693952).toNat = 2305843009213693936 := by decide
    rw [hm16]
    have hsub : (Int.emod x 2305843009213693952).toNat &&& 2305843009213693936 = 0 := by
      have hmask : 2305843009213693936 = 2305843009213693937 &&& 2305843009213693936 := by decide
      rw [hmask, ← Nat.and_assoc, hv]; decide
    rw [hsub]; decide
  have hr := fxAnd_high_zero (k := 4) (by decide) hx hhigh
  have hb1 : aFxAndInt x 1 = 1 := by
    unfold aFxAndInt aFxModVal
    have hm1 : (Int.emod 1 2305843009213693952).toNat = 1 := by decide
    rw [hm1]
    have h1 : (Int.emod x 2305843009213693952).toNat &&& 1 = 1 := by
      have hm : (1 : Nat) = 2305843009213693937 &&& 1 := by decide
      conv => lhs; rw [hm]
      rw [← Nat.and_assoc, hv]; decide
    rw [h1]; decide
  exact ⟨hr.1, by omega, hb1⟩

private theorem fxSub_unwrap {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hd : inFix61 (a - b)) :
    aFxWrap (aFxSubInt a b) = a - b := by
  unfold aFxSubInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hd, aFxWrap_of_inFix61 hd]

set_option maxHeartbeats 4000000 in
theorem U2_commit_sound (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_rights : inFix61 rights) (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder : inFix61 holder) (h_frame_seq : inFix61 frame_seq) (h_last_seq : inFix61 last_seq) (h_frame_bytes : inFix61 frame_bytes) (h_max_frame_bytes : inFix61 max_frame_bytes) (h_cap_sinks : inFix61 cap_sinks) (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks_ceil : inFix61 dom_sinks_ceil) (h_quarantined : inFix61 quarantined) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp)
    (hok : os_ui_access_os_ui_commit_allowed_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp = true) :
    cap_active = 1 ∧ tgt_dead = 0 ∧ anc_alive = 1 ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ cap_boot = live_boot ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ cap_owner = caller_dom ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ cap_gen = caller_gen ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ cap_tgt_ep = live_tgt_ep ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ cap_slot_ep = live_slot_ep ∧
    0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 ∧ (lease_exp = 0 ∨ (1 ≤ now_ms ∧ now_ms ≤ lease_exp)) ∧
    0 ≤ cap_kind ∧ cap_kind ≤ 5 ∧ 0 ≤ rights ∧ rights ≤ 15 ∧ 0 ≤ kind ∧ kind ≤ 5 ∧ 0 ≤ layer ∧ layer ≤ 4 ∧ 0 ≤ holder ∧ holder ≤ 4 ∧ (quarantined = 0 ∨ quarantined = 1) ∧
    1 ≤ frame_seq ∧ frame_seq ≤ 4503599627370495 ∧ 0 ≤ last_seq ∧ last_seq ≤ 4503599627370495 ∧ 1 ≤ max_frame_bytes ∧ max_frame_bytes ≤ 33177600 ∧ 0 ≤ frame_bytes ∧ frame_bytes ≤ 4503599627370495 ∧
    0 ≤ cap_sinks ∧ cap_sinks ≤ 63 ∧ 0 ≤ dom_sinks_ceil ∧ dom_sinks_ceil ≤ 63 ∧ 0 ≤ dom_hwm ∧ dom_hwm ≤ 4 ∧ 0 ≤ dom_fhwm ∧ dom_fhwm ≤ 4 ∧
    cap_kind = 1 ∧ aFxAndInt rights 1 = 1 ∧ ((kind = 0 ∧ layer = 1 ∧ holder = 3) ∨ (kind = 1 ∧ layer = 1 ∧ (holder = 3 ∨ holder = 4)) ∨ (kind = 3 ∧ layer = 1 ∧ holder = 2) ∨ (kind = 4 ∧ layer = 3 ∧ holder = 0) ∨ (kind = 5 ∧ (layer = 0 ∨ layer = 2) ∧ holder = 0)) ∧ quarantined = 0 ∧
    frame_seq > last_seq ∧ 1 ≤ frame_bytes ∧ frame_bytes ≤ max_frame_bytes ∧ aFxAndInt cap_sinks 2 = 2 ∧ aFxAndInt dom_sinks_ceil 2 = 2 := by
  unfold os_ui_access_os_ui_commit_allowed_core_typed at hok
  rw [Bool.and_eq_true] at hok; obtain ⟨hok, hlayer⟩ := hok
  rw [Bool.and_eq_true] at hok; obtain ⟨hok, hlease⟩ := hok
  rw [Bool.and_eq_true] at hok; obtain ⟨hok, hge0⟩ := hok
  rw [Bool.and_eq_true] at hok; obtain ⟨hok, hzero⟩ := hok
  rw [Bool.and_eq_true] at hok; obtain ⟨hq0, hcs_raw⟩ := hok
  rw [decide_eq_true_eq, w0, aFxWrap_of_inFix61 h_quarantined] at hq0
  rw [decide_eq_true_eq, w2] at hcs_raw
  rw [decide_eq_true_eq, w0] at hzero
  rw [decide_eq_true_eq, w0] at hge0
  obtain ⟨hcs0, hcs63, hcs2⟩ := fxAnd_sinks_ok h_cap_sinks hcs_raw
  -- Unpack balanced zero-folded bitwise OR tree
  obtain ⟨hzL, hzR⟩ := fxOr_eq_zero hzero
  obtain ⟨hzL1, hzL2⟩ := fxOr_eq_zero hzL
  obtain ⟨hdsc_x, hr_x⟩ := fxOr_eq_zero hzL1
  obtain ⟨hzL2a, hzL2b⟩ := fxOr_eq_zero hzL2
  obtain ⟨hca_x, htd⟩ := fxOr_eq_zero hzL2a
  obtain ⟨haa_x, hck_x⟩ := fxOr_eq_zero hzL2b
  obtain ⟨hzR1, hzR2⟩ := fxOr_eq_zero hzR
  obtain ⟨hzR1a, hzR1b⟩ := fxOr_eq_zero hzR1
  obtain ⟨hcb_x, hco_x⟩ := fxOr_eq_zero hzR1a
  obtain ⟨hcg_x, hzR1b2⟩ := fxOr_eq_zero hzR1b
  obtain ⟨hct_x, hcsl_x⟩ := fxOr_eq_zero hzR1b2
  obtain ⟨hzR2a, hid_hi⟩ := fxOr_eq_zero hzR2
  obtain ⟨hhwm_hi, hfb_hi⟩ := fxOr_eq_zero hzR2a
  have hdsc_raw := fxXor_eq_zero hdsc_x; rw [w2] at hdsc_raw
  obtain ⟨hdsc0, hdsc63, hdsc2⟩ := fxAnd_sinks_ok h_dom_sinks_ceil hdsc_raw
  have hr_raw := fxXor_eq_zero hr_x; rw [w1] at hr_raw
  obtain ⟨hr0, hr15, hr1⟩ := fxAnd_rights_ok h_rights hr_raw
  have hca : cap_active = 1 := by have h := fxXor_eq_zero hca_x; rw [aFxWrap_of_inFix61 h_cap_active, w1] at h; exact h
  rw [aFxWrap_of_inFix61 h_tgt_dead] at htd
  have haa : anc_alive = 1 := by have h := fxXor_eq_zero haa_x; rw [aFxWrap_of_inFix61 h_anc_alive, w1] at h; exact h
  have hck : cap_kind = 1 := by have h := fxXor_eq_zero hck_x; rw [aFxWrap_of_inFix61 h_cap_kind, w1] at h; exact h
  have hcb : cap_boot = live_boot := by have h := fxXor_eq_zero hcb_x; rw [aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot] at h; exact h
  have hco : cap_owner = caller_dom := by have h := fxXor_eq_zero hco_x; rw [aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom] at h; exact h
  have hcg : cap_gen = caller_gen := by have h := fxXor_eq_zero hcg_x; rw [aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen] at h; exact h
  have hct : cap_tgt_ep = live_tgt_ep := by have h := fxXor_eq_zero hct_x; rw [aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep] at h; exact h
  have hcsl : cap_slot_ep = live_slot_ep := by have h := fxXor_eq_zero hcsl_x; rw [aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep] at h; exact h
  -- Unpack high-bit masks
  obtain ⟨hdh_hi, hdf_hi⟩ := fxOr_high_zero hhwm_hi
  obtain ⟨hdh0, hdh_lt⟩ := fxAnd_high_zero (k := 3) (by decide) h_dom_hwm hdh_hi
  obtain ⟨hdf0, hdf_lt⟩ := fxAnd_high_zero (k := 3) (by decide) h_dom_fhwm hdf_hi
  obtain ⟨hfb_h, hmfb_h⟩ := fxOr_high_zero hfb_hi
  obtain ⟨hfb0, hfb_lt⟩ := fxAnd_high_zero (k := 26) (by decide) h_frame_bytes hfb_h
  obtain ⟨hmfb0, hmfb_lt⟩ := fxAnd_high_zero (k := 26) (by decide) h_max_frame_bytes hmfb_h
  obtain ⟨hiL, hiR⟩ := fxOr_high_zero hid_hi
  obtain ⟨hiL1, hiL2⟩ := fxOr_high_zero hiL
  obtain ⟨h1, h2⟩ := fxOr_high_zero hiL1
  obtain ⟨h3, h4⟩ := fxOr_high_zero hiL2
  obtain ⟨hiR1, hiR2⟩ := fxOr_high_zero hiR
  obtain ⟨h5, h6⟩ := fxOr_high_zero hiR1
  obtain ⟨h7, hiR2b⟩ := fxOr_high_zero hiR2
  obtain ⟨h8, h9⟩ := fxOr_high_zero hiR2b
  obtain ⟨hcb0, hcb_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_cap_boot h1
  obtain ⟨hco0, hco_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_cap_owner h2
  obtain ⟨hcg0, hcg_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_cap_gen h3
  obtain ⟨hct0, hct_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_cap_tgt_ep h4
  obtain ⟨hcsl0, hcsl_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_cap_slot_ep h5
  obtain ⟨hfs0, hfs_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_frame_seq h6
  obtain ⟨hls0, hls_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_last_seq h7
  obtain ⟨hnow0, hnow_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_now_ms h8
  obtain ⟨hle0, hle_lt⟩ := fxAnd_high_zero (k := 52) (by decide) h_lease_exp h9
  -- Unpack balanced non-negative difference tree
  obtain ⟨ggL, ggR⟩ := fxOr_nonneg hge0
  obtain ⟨ggL1, ggL2⟩ := fxOr_nonneg ggL
  obtain ⟨g1, g2⟩ := fxOr_nonneg ggL1
  obtain ⟨g3, ggL2b⟩ := fxOr_nonneg ggL2
  obtain ⟨g4, g5⟩ := fxOr_nonneg ggL2b
  obtain ⟨ggR1, ggR2⟩ := fxOr_nonneg ggR
  obtain ⟨g6, g7⟩ := fxOr_nonneg ggR1
  obtain ⟨ggR2a, ggR2b⟩ := fxOr_nonneg ggR2
  obtain ⟨g8, g9⟩ := fxOr_nonneg ggR2a
  obtain ⟨g10, g11⟩ := fxOr_nonneg ggR2b
  have h1f : inFix61 1 := by unfold inFix61; omega
  have h4f : inFix61 4 := by unfold inFix61; omega
  have h33f : inFix61 33177600 := by unfold inFix61; omega
  rw [fxSub_unwrap h_cap_boot h1f (by unfold inFix61; omega)] at g1
  rw [fxSub_unwrap h_cap_owner h1f (by unfold inFix61; omega)] at g2
  rw [fxSub_unwrap h_cap_gen h1f (by unfold inFix61; omega)] at g3
  rw [fxSub_unwrap h_cap_tgt_ep h1f (by unfold inFix61; omega)] at g4
  rw [fxSub_unwrap h_cap_slot_ep h1f (by unfold inFix61; omega)] at g5
  rw [fxSub_unwrap h4f h_dom_hwm (by unfold inFix61; omega)] at g6
  rw [fxSub_unwrap h4f h_dom_fhwm (by unfold inFix61; omega)] at g7
  have hfs_ls : inFix61 (frame_seq - last_seq) := by unfold inFix61; omega
  have hfs_sub : aFxSubInt frame_seq last_seq = frame_seq - last_seq := by
    unfold aFxSubInt; rw [aFxWrap_of_inFix61 h_frame_seq, aFxWrap_of_inFix61 h_last_seq, aFxWrap_of_inFix61 hfs_ls]
  rw [hfs_sub, fxSub_unwrap hfs_ls h1f (by unfold inFix61; omega)] at g8
  rw [fxSub_unwrap h_frame_bytes h1f (by unfold inFix61; omega)] at g9
  rw [fxSub_unwrap h_max_frame_bytes h_frame_bytes (by unfold inFix61; omega)] at g10
  rw [fxSub_unwrap h33f h_max_frame_bytes (by unfold inFix61; omega)] at g11
  -- Unpack lease condition
  have hlease' : lease_exp = 0 ∨ (1 ≤ now_ms ∧ now_ms ≤ lease_exp) := by
    rw [Bool.or_eq_true] at hlease
    rcases hlease with hle0' | hle_ge
    · rw [decide_eq_true_eq, w0, aFxWrap_of_inFix61 h_lease_exp] at hle0'
      exact Or.inl hle0'
    · rw [decide_eq_true_eq, w0] at hle_ge
      obtain ⟨gn1, gn2⟩ := fxOr_nonneg hle_ge
      rw [fxSub_unwrap h_now_ms h1f (by unfold inFix61; omega)] at gn1
      rw [fxSub_unwrap h_lease_exp h_now_ms (by unfold inFix61; omega)] at gn2
      exact Or.inr ⟨by omega, by omega⟩
  -- Unpack layer condition
  simp only [dite_eq_ite, ite_bool_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    w0, w1, w2, w3, w4, w5,
    aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_layer, aFxWrap_of_inFix61 h_holder] at hlayer
  have hlayer' : 0 ≤ kind ∧ kind ≤ 5 ∧ 0 ≤ layer ∧ layer ≤ 4 ∧ 0 ≤ holder ∧ holder ≤ 4 ∧
      ((kind = 0 ∧ layer = 1 ∧ holder = 3) ∨ (kind = 1 ∧ layer = 1 ∧ (holder = 3 ∨ holder = 4)) ∨
       (kind = 3 ∧ layer = 1 ∧ holder = 2) ∨ (kind = 4 ∧ layer = 3 ∧ holder = 0) ∨
       (kind = 5 ∧ (layer = 0 ∨ layer = 2) ∧ holder = 0)) := by
    rcases hlayer with ⟨hl1, (⟨hh3, hk01⟩ | ⟨hk1, hh4⟩) | ⟨hk3, hh2⟩⟩ | ⟨hl1, hh0, ⟨hk4, hl3⟩ | ⟨hk5, hl0 | hl2⟩⟩
    · have hk := fxAnd_high_zero (k := 1) (by decide) h_kind (decide_eq_true_eq.mp hk01); omega
    · omega
    · omega
    · omega
    · omega
    · omega
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩ := hlayer'
  exact ⟨hca, htd, haa, by omega, by omega, hcb, by omega, by omega, hco, by omega, by omega, hcg,
    by omega, by omega, hct, by omega, by omega, hcsl,
    hnow0, by omega, hle0, by omega, hlease',
    by omega, by omega, hr0, hr15, hy1, hy2, hy3, hy4, hy5, hy6, Or.inl hq0,
    by omega, by omega, hls0, by omega, by omega, by omega, hfb0, by omega,
    hcs0, hcs63, hdsc0, hdsc63, hdh0, by omega, hdf0, by omega,
    hck, hr1, hy7, hq0,
    by omega, by omega, by omega, hcs2, hdsc2⟩

set_option maxHeartbeats 4000000 in
theorem U5_no_focus_steal (origin secure_mode tgt_live tgt_visible tgt_owner requester req_has_focus gesture_ok gesture_latest grant_ok : Int)
    (h_origin : inFix61 origin) (h_secure_mode : inFix61 secure_mode) (h_tgt_live : inFix61 tgt_live) (h_tgt_visible : inFix61 tgt_visible) (h_tgt_owner : inFix61 tgt_owner) (h_requester : inFix61 requester) (h_req_has_focus : inFix61 req_has_focus) (h_gesture_ok : inFix61 gesture_ok) (h_gesture_latest : inFix61 gesture_latest) (h_grant_ok : inFix61 grant_ok)
    (hok : os_ui_access_os_ui_focus_allowed_core_typed origin secure_mode tgt_live tgt_visible tgt_owner requester req_has_focus gesture_ok gesture_latest grant_ok = true) :
    0 ≤ origin ∧ origin ≤ 3 ∧ (secure_mode = 0 ∨ secure_mode = 1) ∧ (tgt_live = 0 ∨ tgt_live = 1) ∧ (tgt_visible = 0 ∨ tgt_visible = 1) ∧ (req_has_focus = 0 ∨ req_has_focus = 1) ∧ (gesture_ok = 0 ∨ gesture_ok = 1) ∧ (gesture_latest = 0 ∨ gesture_latest = 1) ∧ (grant_ok = 0 ∨ grant_ok = 1) ∧ 1 ≤ tgt_owner ∧ tgt_owner ≤ 4503599627370495 ∧ 0 ≤ requester ∧ requester ≤ 4503599627370495 ∧
    tgt_live = 1 ∧ tgt_visible = 1 ∧ (secure_mode = 1 → origin = 1) ∧
    (origin = 3 → requester ≥ 1 ∧ tgt_owner = requester ∧ req_has_focus = 1 ∧ gesture_ok = 1) ∧
    (origin = 2 → grant_ok = 1 ∧ gesture_latest = 1 ∧ requester ≥ 1 ∧ tgt_owner = requester) := by
  unfold os_ui_access_os_ui_focus_allowed_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_origin, aFxWrap_of_inFix61 h_secure_mode, aFxWrap_of_inFix61 h_tgt_live, aFxWrap_of_inFix61 h_tgt_visible, aFxWrap_of_inFix61 h_tgt_owner, aFxWrap_of_inFix61 h_requester, aFxWrap_of_inFix61 h_req_has_focus, aFxWrap_of_inFix61 h_gesture_ok, aFxWrap_of_inFix61 h_gesture_latest, aFxWrap_of_inFix61 h_grant_ok] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 hok
  omega

set_option maxHeartbeats 4000000 in
theorem U6_gesture_fresh_bound (tok_boot live_boot tok_dom caller_dom tok_gen caller_gen tok_fep live_fep tok_dep live_dep tok_ms now_ms ttl_ms consumed : Int)
    (h_tok_boot : inFix61 tok_boot) (h_live_boot : inFix61 live_boot) (h_tok_dom : inFix61 tok_dom) (h_caller_dom : inFix61 caller_dom) (h_tok_gen : inFix61 tok_gen) (h_caller_gen : inFix61 caller_gen) (h_tok_fep : inFix61 tok_fep) (h_live_fep : inFix61 live_fep) (h_tok_dep : inFix61 tok_dep) (h_live_dep : inFix61 live_dep) (h_tok_ms : inFix61 tok_ms) (h_now_ms : inFix61 now_ms) (h_ttl_ms : inFix61 ttl_ms) (h_consumed : inFix61 consumed)
    (hok : os_ui_access_os_ui_gesture_ok_core_typed tok_boot live_boot tok_dom caller_dom tok_gen caller_gen tok_fep live_fep tok_dep live_dep tok_ms now_ms ttl_ms consumed = true) :
    1 ≤ tok_boot ∧ tok_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ tok_dom ∧ tok_dom ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ tok_gen ∧ tok_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ tok_fep ∧ tok_fep ≤ 4503599627370495 ∧ 1 ≤ live_fep ∧ live_fep ≤ 4503599627370495 ∧ 1 ≤ tok_dep ∧ tok_dep ≤ 4503599627370495 ∧ 1 ≤ live_dep ∧ live_dep ≤ 4503599627370495 ∧
    0 ≤ tok_ms ∧ tok_ms ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 1 ≤ ttl_ms ∧ ttl_ms ≤ 5000 ∧ (consumed = 0 ∨ consumed = 1) ∧
    tok_boot = live_boot ∧ tok_dom = caller_dom ∧ tok_gen = caller_gen ∧ tok_fep = live_fep ∧ tok_dep = live_dep ∧
    consumed = 0 ∧ 0 ≤ now_ms - tok_ms ∧ now_ms - tok_ms ≤ ttl_ms ∧ ttl_ms ≤ 5000 := by
  unfold os_ui_access_os_ui_gesture_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_tok_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_tok_dom, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_tok_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_tok_fep, aFxWrap_of_inFix61 h_live_fep, aFxWrap_of_inFix61 h_tok_dep, aFxWrap_of_inFix61 h_live_dep, aFxWrap_of_inFix61 h_tok_ms, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_ttl_ms, aFxWrap_of_inFix61 h_consumed] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 hok
  have hs_nowmsmtokms : aFxWrap (now_ms - tok_ms) = now_ms - tok_ms := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [hs_nowmsmtokms] at *
  omega

set_option maxHeartbeats 4000000 in
theorem U7_activation_after_enable (presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth : Int)
    (h_presented : inFix61 presented) (h_presented_us : inFix61 presented_us) (h_presented_input_seq : inFix61 presented_input_seq) (h_delay_us : inFix61 delay_us) (h_geom_ep : inFix61 geom_ep) (h_live_geom_ep : inFix61 live_geom_ep) (h_content_ep : inFix61 content_ep) (h_live_content_ep : inFix61 live_content_ep) (h_visible : inFix61 visible) (h_evidence_ok : inFix61 evidence_ok) (h_ev_kind : inFix61 ev_kind) (h_ev_us : inFix61 ev_us) (h_ev_seq : inFix61 ev_seq) (h_ev_lag_us : inFix61 ev_lag_us) (h_press_us : inFix61 press_us) (h_press_seq : inFix61 press_seq) (h_entered_us : inFix61 entered_us) (h_entered_seq : inFix61 entered_seq) (h_same_target : inFix61 same_target) (h_quiet_ok : inFix61 quiet_ok) (h_need_auth_dev : inFix61 need_auth_dev) (h_ev_dev_auth : inFix61 ev_dev_auth)
    (hok : os_ui_access_os_ui_activation_ok_core_typed presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth = true) :
    (ev_kind = 3 ∨ ev_kind = 6) ∧ presented = 1 ∧ visible = 1 ∧ evidence_ok = 1 ∧ quiet_ok = 1 ∧
    geom_ep = live_geom_ep ∧ content_ep = live_content_ep ∧ delay_us ≥ 400000 ∧ delay_us ≤ 2000000 ∧ ev_lag_us ≤ 100000 ∧
    ev_seq > presented_input_seq ∧ ev_us ≥ presented_us + delay_us ∧ 0 ≤ presented_us ∧ presented_us ≤ 4503599623370495 ∧
    (ev_kind = 3 → presented_us + delay_us ≤ entered_us ∧ entered_us ≤ press_us ∧ press_us ≤ ev_us ∧ ev_us ≤ press_us + 2000000 ∧
      presented_input_seq < entered_seq ∧ entered_seq ≤ press_seq ∧ press_seq < ev_seq ∧ same_target = 1) ∧
    (need_auth_dev = 1 → ev_kind = 6 ∧ ev_dev_auth = 1) := by
  unfold os_ui_access_os_ui_activation_ok_core_typed at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hok
  have e1 := act_dom_elim presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth h_presented h_presented_us h_presented_input_seq h_delay_us h_geom_ep h_live_geom_ep h_content_ep h_live_content_ep h_visible h_evidence_ok h_ev_kind h_ev_us h_ev_seq h_ev_lag_us h_press_us h_press_seq h_entered_us h_entered_seq h_same_target h_quiet_ok h_need_auth_dev h_ev_dev_auth h1
  clear h1
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_presented, aFxWrap_of_inFix61 h_presented_us, aFxWrap_of_inFix61 h_presented_input_seq, aFxWrap_of_inFix61 h_delay_us, aFxWrap_of_inFix61 h_geom_ep, aFxWrap_of_inFix61 h_live_geom_ep, aFxWrap_of_inFix61 h_content_ep, aFxWrap_of_inFix61 h_live_content_ep, aFxWrap_of_inFix61 h_visible, aFxWrap_of_inFix61 h_evidence_ok, aFxWrap_of_inFix61 h_ev_kind, aFxWrap_of_inFix61 h_ev_us, aFxWrap_of_inFix61 h_ev_seq, aFxWrap_of_inFix61 h_ev_lag_us, aFxWrap_of_inFix61 h_press_us, aFxWrap_of_inFix61 h_press_seq, aFxWrap_of_inFix61 h_entered_us, aFxWrap_of_inFix61 h_entered_seq, aFxWrap_of_inFix61 h_same_target, aFxWrap_of_inFix61 h_quiet_ok, aFxWrap_of_inFix61 h_need_auth_dev, aFxWrap_of_inFix61 h_ev_dev_auth] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hs_presenteduspdelayus : aFxWrap (presented_us + delay_us) = presented_us + delay_us := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [hs_presenteduspdelayus] at *
  have hs_pressusp2000000 : aFxWrap (press_us + 2000000) = press_us + 2000000 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [hs_pressusp2000000] at *
  omega

set_option maxHeartbeats 4000000 in
theorem U8_consent_admission (req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined : Int)
    (h_req_class : inFix61 req_class) (h_req_live : inFix61 req_live) (h_req_holder : inFix61 req_holder) (h_req_untrusted : inFix61 req_untrusted) (h_req_focused : inFix61 req_focused) (h_gesture_ok : inFix61 gesture_ok) (h_kind : inFix61 kind) (h_consent_mask : inFix61 consent_mask) (h_owner_role_ok : inFix61 owner_role_ok) (h_pending : inFix61 pending) (h_global_recent : inFix61 global_recent) (h_global_max : inFix61 global_max) (h_cooldown_until : inFix61 cooldown_until) (h_now_ms : inFix61 now_ms) (h_framed_ro : inFix61 framed_ro) (h_page_visible : inFix61 page_visible) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_consent_admit_core_typed req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined = true) :
    (req_class = 0 ∨ req_class = 1) ∧ 0 ≤ req_holder ∧ req_holder ≤ 4 ∧ (kind = 1 ∨ kind = 2 ∨ kind = 4 ∨ kind = 8 ∨ kind = 16) ∧ 0 ≤ consent_mask ∧ consent_mask ≤ 31 ∧
    0 ≤ global_recent ∧ global_recent ≤ 4503599627370495 ∧ 1 ≤ global_max ∧ global_max ≤ 60 ∧ 0 ≤ cooldown_until ∧ cooldown_until ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧
    (req_live = 0 ∨ req_live = 1) ∧ (req_untrusted = 0 ∨ req_untrusted = 1) ∧ (req_focused = 0 ∨ req_focused = 1) ∧ (gesture_ok = 0 ∨ gesture_ok = 1) ∧ (owner_role_ok = 0 ∨ owner_role_ok = 1) ∧ (pending = 0 ∨ pending = 1) ∧ (framed_ro = 0 ∨ framed_ro = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (quarantined = 0 ∨ quarantined = 1) ∧
    owner_role_ok = 1 ∧ pending = 0 ∧ framed_ro = 0 ∧ page_visible = 1 ∧ quarantined = 0 ∧
    (req_class = 0 → req_live = 1 ∧ req_holder = 3 ∧ req_untrusted = 0 ∧ req_focused = 1 ∧ gesture_ok = 1 ∧
      (kind = 1 ∨ kind = 2 ∨ kind = 4) ∧ aFxAndInt consent_mask kind = kind ∧ global_recent < global_max ∧ now_ms ≥ cooldown_until) ∧
    (req_class = 1 → (kind = 8 ∨ kind = 16)) := by
  unfold os_ui_access_os_ui_consent_admit_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  obtain ⟨c22, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_req_class, aFxWrap_of_inFix61 h_req_live, aFxWrap_of_inFix61 h_req_holder, aFxWrap_of_inFix61 h_req_untrusted, aFxWrap_of_inFix61 h_req_focused, aFxWrap_of_inFix61 h_gesture_ok, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_consent_mask, aFxWrap_of_inFix61 h_owner_role_ok, aFxWrap_of_inFix61 h_pending, aFxWrap_of_inFix61 h_global_recent, aFxWrap_of_inFix61 h_global_max, aFxWrap_of_inFix61 h_cooldown_until, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_framed_ro, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_quarantined] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 hok
  omega

set_option maxHeartbeats 4000000 in
theorem U10_indicator_before_data (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_rights : inFix61 rights) (h_sess_state : inFix61 sess_state) (h_latest_ind : inFix61 latest_ind) (h_ind_seq : inFix61 ind_seq) (h_presented_frame_seq : inFix61 presented_frame_seq) (h_ind_ep : inFix61 ind_ep) (h_sess_ep : inFix61 sess_ep) (h_last_present_ms : inFix61 last_present_ms) (h_now_ms : inFix61 now_ms) (h_stall_ms : inFix61 stall_ms) (h_win_shown : inFix61 win_shown) (h_page_visible : inFix61 page_visible) (h_evidence_ok : inFix61 evidence_ok) (h_permit_ok : inFix61 permit_ok) (h_items_left : inFix61 items_left) (h_quarantined : inFix61 quarantined) (h_lease_exp : inFix61 lease_exp)
    (hok : os_ui_access_os_ui_media_deliver_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp = true) :
    cap_active = 1 ∧ tgt_dead = 0 ∧ anc_alive = 1 ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ cap_boot = live_boot ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ cap_owner = caller_dom ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ cap_gen = caller_gen ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ cap_tgt_ep = live_tgt_ep ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ cap_slot_ep = live_slot_ep ∧
    0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 ∧ (lease_exp = 0 ∨ (1 ≤ now_ms ∧ now_ms ≤ lease_exp)) ∧
    0 ≤ cap_kind ∧ cap_kind ≤ 5 ∧ 0 ≤ rights ∧ rights ≤ 3 ∧ (permit_ok = 0 ∨ permit_ok = 1) ∧ 0 ≤ items_left ∧ items_left ≤ 4503599627370495 ∧
    ((cap_kind = 3 ∧ aFxAndInt rights 2 = 2) ∨ (cap_kind = 4 ∧ aFxAndInt rights 1 = 1)) ∧
    sess_state = 2 ∧ latest_ind = 1 ∧ 1 ≤ ind_seq ∧ ind_seq ≤ presented_frame_seq ∧ ind_ep = sess_ep ∧
    0 ≤ now_ms - last_present_ms ∧ now_ms - last_present_ms ≤ stall_ms ∧ stall_ms ≤ 1000 ∧ 100 ≤ stall_ms ∧
    win_shown = 1 ∧ page_visible = 1 ∧ evidence_ok = 1 ∧ quarantined = 0 ∧
    permit_ok = 1 ∧ items_left ≥ 1 := by
  unfold os_ui_access_os_ui_media_deliver_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  have e8 := media_live_elim sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_quarantined c8
  clear c8
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_tgt_dead, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_rights, aFxWrap_of_inFix61 h_sess_state, aFxWrap_of_inFix61 h_latest_ind, aFxWrap_of_inFix61 h_ind_seq, aFxWrap_of_inFix61 h_presented_frame_seq, aFxWrap_of_inFix61 h_ind_ep, aFxWrap_of_inFix61 h_sess_ep, aFxWrap_of_inFix61 h_last_present_ms, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_stall_ms, aFxWrap_of_inFix61 h_win_shown, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_evidence_ok, aFxWrap_of_inFix61 h_permit_ok, aFxWrap_of_inFix61 h_items_left, aFxWrap_of_inFix61 h_quarantined, aFxWrap_of_inFix61 h_lease_exp] at c1 c2 c3 c4 c5 c6 c7 c9 hok
  omega

set_option maxHeartbeats 4000000 in
theorem U11_power_follows_indicator (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_sess_state : inFix61 sess_state) (h_latest_ind : inFix61 latest_ind) (h_ind_seq : inFix61 ind_seq) (h_presented_frame_seq : inFix61 presented_frame_seq) (h_ind_ep : inFix61 ind_ep) (h_sess_ep : inFix61 sess_ep) (h_last_present_ms : inFix61 last_present_ms) (h_now_ms : inFix61 now_ms) (h_stall_ms : inFix61 stall_ms) (h_win_shown : inFix61 win_shown) (h_page_visible : inFix61 page_visible) (h_evidence_ok : inFix61 evidence_ok) (h_quarantined : inFix61 quarantined) (h_lease_exp : inFix61 lease_exp)
    (hok : os_ui_access_os_ui_sensor_power_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp = true) :
    cap_active = 1 ∧ tgt_dead = 0 ∧ anc_alive = 1 ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ cap_boot = live_boot ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ cap_owner = caller_dom ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ cap_gen = caller_gen ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ cap_tgt_ep = live_tgt_ep ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ cap_slot_ep = live_slot_ep ∧
    0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 ∧ (lease_exp = 0 ∨ (1 ≤ now_ms ∧ now_ms ≤ lease_exp)) ∧
    (cap_kind = 3 ∨ cap_kind = 4) ∧
    sess_state = 2 ∧ latest_ind = 1 ∧ 1 ≤ ind_seq ∧ ind_seq ≤ presented_frame_seq ∧ ind_ep = sess_ep ∧
    0 ≤ now_ms - last_present_ms ∧ now_ms - last_present_ms ≤ stall_ms ∧ stall_ms ≤ 1000 ∧ 100 ≤ stall_ms ∧
    win_shown = 1 ∧ page_visible = 1 ∧ evidence_ok = 1 ∧ quarantined = 0 := by
  unfold os_ui_access_os_ui_sensor_power_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  have et := media_live_elim sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_quarantined hok
  clear hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_tgt_dead, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_sess_state, aFxWrap_of_inFix61 h_latest_ind, aFxWrap_of_inFix61 h_ind_seq, aFxWrap_of_inFix61 h_presented_frame_seq, aFxWrap_of_inFix61 h_ind_ep, aFxWrap_of_inFix61 h_sess_ep, aFxWrap_of_inFix61 h_last_present_ms, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_stall_ms, aFxWrap_of_inFix61 h_win_shown, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_evidence_ok, aFxWrap_of_inFix61 h_quarantined, aFxWrap_of_inFix61 h_lease_exp] at c1 c2 c3
  omega

set_option maxHeartbeats 4000000 in
theorem U13_derive_monotonic_confined (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_p_cap_kind : inFix61 p_cap_kind) (h_p_kind : inFix61 p_kind) (h_p_rights : inFix61 p_rights) (h_p_in_mask : inFix61 p_in_mask) (h_p_depth : inFix61 p_depth) (h_p_flags : inFix61 p_flags) (h_p_lease : inFix61 p_lease) (h_c_rights : inFix61 c_rights) (h_c_in_mask : inFix61 c_in_mask) (h_c_depth : inFix61 c_depth) (h_c_flags : inFix61 c_flags) (h_c_lease : inFix61 c_lease) (h_tgt_holder : inFix61 tgt_holder) (h_tgt_untrusted : inFix61 tgt_untrusted) (h_tgt_live : inFix61 tgt_live) (h_tgt_allowed : inFix61 tgt_allowed) (h_dom_slots : inFix61 dom_slots) (h_now_ms : inFix61 now_ms) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_derive_sub_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined = true) :
    cap_active = 1 ∧ tgt_dead = 0 ∧ anc_alive = 1 ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ cap_boot = live_boot ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ cap_owner = caller_dom ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ cap_gen = caller_gen ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ cap_tgt_ep = live_tgt_ep ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ cap_slot_ep = live_slot_ep ∧
    0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ p_lease ∧ p_lease ≤ 4503599627370495 ∧ (p_lease = 0 ∨ (1 ≤ now_ms ∧ now_ms ≤ p_lease)) ∧
    0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ c_lease ∧ c_lease ≤ 4503599627370495 ∧ (c_lease = 0 ∨ (1 ≤ now_ms ∧ now_ms ≤ c_lease)) ∧
    p_cap_kind = 1 ∧ (p_kind = 0 ∨ p_kind = 1) ∧ aFxAndInt p_rights 2 = 2 ∧ p_flags = 0 ∧
    aFxAndInt c_rights p_rights = c_rights ∧ aFxAndInt c_in_mask p_in_mask = c_in_mask ∧ (p_lease = 0 ∨ (1 ≤ c_lease ∧ c_lease ≤ p_lease)) ∧
    c_depth = p_depth + 1 ∧ c_depth ≤ 2 ∧ tgt_live = 1 ∧ tgt_allowed = 1 ∧ dom_slots < 128 ∧ quarantined = 0 ∧
    0 ≤ p_rights ∧ p_rights ≤ 15 ∧ 0 ≤ c_rights ∧ c_rights ≤ 15 ∧ 0 ≤ p_in_mask ∧ p_in_mask ≤ 31 ∧ 0 ≤ c_in_mask ∧ c_in_mask ≤ 31 ∧ 0 ≤ c_flags ∧ c_flags ≤ 7 ∧ 0 ≤ tgt_holder ∧ tgt_holder ≤ 4 ∧
    (tgt_holder = 3 ∨ tgt_holder = 4) ∧ (tgt_untrusted = 1 ↔ tgt_holder = 4) ∧ aFxAndInt c_flags 3 = 0 ∧
    (tgt_untrusted = 1 → tgt_holder = 4 ∧ aFxAndInt c_rights 14 = 0 ∧ c_in_mask = 0 ∧ aFxAndInt c_flags 4 = 4) ∧
    (tgt_untrusted ≠ 1 → c_flags = 0) := by
  unfold os_ui_access_os_ui_derive_sub_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  have e2 := derive_shape_elim p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots quarantined h_p_cap_kind h_p_kind h_p_rights h_p_in_mask h_p_depth h_p_flags h_p_lease h_c_rights h_c_in_mask h_c_depth h_c_flags h_c_lease h_tgt_holder h_tgt_untrusted h_tgt_live h_tgt_allowed h_dom_slots h_quarantined c2
  clear c2
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_tgt_dead, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_p_cap_kind, aFxWrap_of_inFix61 h_p_kind, aFxWrap_of_inFix61 h_p_rights, aFxWrap_of_inFix61 h_p_in_mask, aFxWrap_of_inFix61 h_p_depth, aFxWrap_of_inFix61 h_p_flags, aFxWrap_of_inFix61 h_p_lease, aFxWrap_of_inFix61 h_c_rights, aFxWrap_of_inFix61 h_c_in_mask, aFxWrap_of_inFix61 h_c_depth, aFxWrap_of_inFix61 h_c_flags, aFxWrap_of_inFix61 h_c_lease, aFxWrap_of_inFix61 h_tgt_holder, aFxWrap_of_inFix61 h_tgt_untrusted, aFxWrap_of_inFix61 h_tgt_live, aFxWrap_of_inFix61 h_tgt_allowed, aFxWrap_of_inFix61 h_dom_slots, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_quarantined] at c1 c3 c4 hok
  omega

set_option maxHeartbeats 4000000 in
theorem U16_system_decision (kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined : Int)
    (h_kind : inFix61 kind) (h_state : inFix61 state) (h_source_ok : inFix61 source_ok) (h_args_match : inFix61 args_match) (h_presented_match : inFix61 presented_match) (h_target_ok : inFix61 target_ok) (h_consumer_ok : inFix61 consumer_ok) (h_now_ms : inFix61 now_ms) (h_deadline_ms : inFix61 deadline_ms) (h_framed_ro : inFix61 framed_ro) (h_page_visible : inFix61 page_visible) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_sys_decide_ok_core_typed kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined = true) :
    (kind = 8 ∨ kind = 16) ∧ 0 ≤ state ∧ state ≤ 4 ∧ (source_ok = 0 ∨ source_ok = 1) ∧ (args_match = 0 ∨ args_match = 1) ∧ (presented_match = 0 ∨ presented_match = 1) ∧ (target_ok = 0 ∨ target_ok = 1) ∧ (consumer_ok = 0 ∨ consumer_ok = 1) ∧ (framed_ro = 0 ∨ framed_ro = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (quarantined = 0 ∨ quarantined = 1) ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ deadline_ms ∧ deadline_ms ≤ 4503599627370495 ∧
    state = 3 ∧ source_ok = 1 ∧ args_match = 1 ∧ presented_match = 1 ∧ target_ok = 1 ∧ consumer_ok = 1 ∧
    now_ms ≤ deadline_ms ∧ framed_ro = 0 ∧ page_visible = 1 ∧ quarantined = 0 := by
  unfold os_ui_access_os_ui_sys_decide_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_state, aFxWrap_of_inFix61 h_source_ok, aFxWrap_of_inFix61 h_args_match, aFxWrap_of_inFix61 h_presented_match, aFxWrap_of_inFix61 h_target_ok, aFxWrap_of_inFix61 h_consumer_ok, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_deadline_ms, aFxWrap_of_inFix61 h_framed_ro, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_quarantined] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 hok
  omega

-- ===========================================================================
-- 6. Routing and completion codes: U3, U4, U9
-- ===========================================================================

set_option maxHeartbeats 4000000 in
theorem U3_pointer_route (dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb : Int)
    (h_dev_auth : inFix61 dev_auth) (h_in_strip : inFix61 in_strip) (h_secure_mode : inFix61 secure_mode) (h_in_decor : inFix61 in_decor) (h_grab_match : inFix61 grab_match) (h_grab_live : inFix61 grab_live) (h_hit_found : inFix61 hit_found) (h_hit_input_ok : inFix61 hit_input_ok) (h_hit_stable : inFix61 hit_stable) (h_hit_is_tcb : inFix61 hit_is_tcb)
    (v_dev_auth : dev_auth = 0 ∨ dev_auth = 1) (v_in_strip : in_strip = 0 ∨ in_strip = 1) (v_secure_mode : secure_mode = 0 ∨ secure_mode = 1) (v_in_decor : in_decor = 0 ∨ in_decor = 1) (v_grab_match : grab_match = 0 ∨ grab_match = 1) (v_grab_live : grab_live = 0 ∨ grab_live = 1) (v_hit_found : hit_found = 0 ∨ hit_found = 1) (v_hit_input_ok : hit_input_ok = 0 ∨ hit_input_ok = 1) (v_hit_stable : hit_stable = 0 ∨ hit_stable = 1) (v_hit_is_tcb : hit_is_tcb = 0 ∨ hit_is_tcb = 1) :
    (dev_auth = 0 → os_ui_access_os_ui_ptr_route_core_typed dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb = 0) ∧
    (dev_auth = 1 → in_strip = 1 → os_ui_access_os_ui_ptr_route_core_typed dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb = 1) ∧
    (dev_auth = 1 → secure_mode = 1 → os_ui_access_os_ui_ptr_route_core_typed dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb = 1) ∧
    (os_ui_access_os_ui_ptr_route_core_typed dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb = 2 → dev_auth = 1 ∧ in_strip = 0 ∧ secure_mode = 0 ∧
      ((grab_match = 1 ∧ grab_live = 1) ∨
       (grab_match = 0 ∧ in_decor = 0 ∧ hit_found = 1 ∧ hit_is_tcb = 0 ∧ hit_input_ok = 1 ∧ hit_stable = 1))) := by
  have f_dev_auth : os_ui_access_os_ui_flag_p_typed dev_auth = true := flag_true h_dev_auth v_dev_auth
  have f_in_strip : os_ui_access_os_ui_flag_p_typed in_strip = true := flag_true h_in_strip v_in_strip
  have f_secure_mode : os_ui_access_os_ui_flag_p_typed secure_mode = true := flag_true h_secure_mode v_secure_mode
  have f_in_decor : os_ui_access_os_ui_flag_p_typed in_decor = true := flag_true h_in_decor v_in_decor
  have f_grab_match : os_ui_access_os_ui_flag_p_typed grab_match = true := flag_true h_grab_match v_grab_match
  have f_grab_live : os_ui_access_os_ui_flag_p_typed grab_live = true := flag_true h_grab_live v_grab_live
  have f_hit_found : os_ui_access_os_ui_flag_p_typed hit_found = true := flag_true h_hit_found v_hit_found
  have f_hit_input_ok : os_ui_access_os_ui_flag_p_typed hit_input_ok = true := flag_true h_hit_input_ok v_hit_input_ok
  have f_hit_stable : os_ui_access_os_ui_flag_p_typed hit_stable = true := flag_true h_hit_stable v_hit_stable
  have f_hit_is_tcb : os_ui_access_os_ui_flag_p_typed hit_is_tcb = true := flag_true h_hit_is_tcb v_hit_is_tcb
  simp only [os_ui_access_os_ui_ptr_route_core_typed, os_ui_access_os_ui_ptr_flags_p_typed, dite_eq_ite]
  simp only [f_dev_auth, f_in_strip, f_secure_mode, f_in_decor, f_grab_match, f_grab_live, f_hit_found, f_hit_input_ok, f_hit_stable, f_hit_is_tcb,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_dev_auth, aFxWrap_of_inFix61 h_in_strip, aFxWrap_of_inFix61 h_secure_mode, aFxWrap_of_inFix61 h_in_decor, aFxWrap_of_inFix61 h_grab_match, aFxWrap_of_inFix61 h_grab_live, aFxWrap_of_inFix61 h_hit_found, aFxWrap_of_inFix61 h_hit_input_ok, aFxWrap_of_inFix61 h_hit_stable, aFxWrap_of_inFix61 h_hit_is_tcb]
  omega

set_option maxHeartbeats 4000000 in
theorem U4_key_route (dev_auth lock_bootstrap is_sak secure_mode focus_live focus_key_ok focus_shown label_ok ev_lag_us : Int)
    (h_dev_auth : inFix61 dev_auth) (h_lock_bootstrap : inFix61 lock_bootstrap) (h_is_sak : inFix61 is_sak) (h_secure_mode : inFix61 secure_mode) (h_focus_live : inFix61 focus_live) (h_focus_key_ok : inFix61 focus_key_ok) (h_focus_shown : inFix61 focus_shown) (h_label_ok : inFix61 label_ok) (h_ev_lag_us : inFix61 ev_lag_us)
    (v_dev_auth : dev_auth = 0 ∨ dev_auth = 1) (v_lock_bootstrap : lock_bootstrap = 0 ∨ lock_bootstrap = 1) (v_is_sak : is_sak = 0 ∨ is_sak = 1) (v_secure_mode : secure_mode = 0 ∨ secure_mode = 1) (v_focus_live : focus_live = 0 ∨ focus_live = 1) (v_focus_key_ok : focus_key_ok = 0 ∨ focus_key_ok = 1) (v_focus_shown : focus_shown = 0 ∨ focus_shown = 1) (v_label_ok : label_ok = 0 ∨ label_ok = 1) (v_ev_lag_us : 0 ≤ ev_lag_us ∧ ev_lag_us ≤ 4503599627370495) :
    (dev_auth = 0 → os_ui_access_os_ui_key_route_core_typed dev_auth lock_bootstrap is_sak secure_mode focus_live focus_key_ok focus_shown label_ok ev_lag_us ≠ 2) ∧
    (dev_auth = 0 → os_ui_access_os_ui_key_route_core_typed dev_auth lock_bootstrap is_sak secure_mode focus_live focus_key_ok focus_shown label_ok ev_lag_us = 1 → lock_bootstrap = 1 ∧ secure_mode = 1 ∧ is_sak = 0) ∧
    (dev_auth = 1 → is_sak = 1 → os_ui_access_os_ui_key_route_core_typed dev_auth lock_bootstrap is_sak secure_mode focus_live focus_key_ok focus_shown label_ok ev_lag_us = 1) ∧
    (dev_auth = 1 → secure_mode = 1 → os_ui_access_os_ui_key_route_core_typed dev_auth lock_bootstrap is_sak secure_mode focus_live focus_key_ok focus_shown label_ok ev_lag_us = 1) ∧
    (os_ui_access_os_ui_key_route_core_typed dev_auth lock_bootstrap is_sak secure_mode focus_live focus_key_ok focus_shown label_ok ev_lag_us = 2 → dev_auth = 1 ∧ is_sak = 0 ∧ secure_mode = 0 ∧ focus_live = 1 ∧ focus_key_ok = 1 ∧
      focus_shown = 1 ∧ label_ok = 1 ∧ ev_lag_us ≤ 100000) := by
  have f_dev_auth : os_ui_access_os_ui_flag_p_typed dev_auth = true := flag_true h_dev_auth v_dev_auth
  have f_lock_bootstrap : os_ui_access_os_ui_flag_p_typed lock_bootstrap = true := flag_true h_lock_bootstrap v_lock_bootstrap
  have f_is_sak : os_ui_access_os_ui_flag_p_typed is_sak = true := flag_true h_is_sak v_is_sak
  have f_secure_mode : os_ui_access_os_ui_flag_p_typed secure_mode = true := flag_true h_secure_mode v_secure_mode
  have f_focus_live : os_ui_access_os_ui_flag_p_typed focus_live = true := flag_true h_focus_live v_focus_live
  have f_focus_key_ok : os_ui_access_os_ui_flag_p_typed focus_key_ok = true := flag_true h_focus_key_ok v_focus_key_ok
  have f_focus_shown : os_ui_access_os_ui_flag_p_typed focus_shown = true := flag_true h_focus_shown v_focus_shown
  have f_label_ok : os_ui_access_os_ui_flag_p_typed label_ok = true := flag_true h_label_ok v_label_ok
  have f_ev_lag_us : os_ui_access_os_ui_valid_ts_p_typed ev_lag_us = true := ts_true h_ev_lag_us v_ev_lag_us
  simp only [os_ui_access_os_ui_key_route_core_typed, dite_eq_ite]
  simp only [f_dev_auth, f_lock_bootstrap, f_is_sak, f_secure_mode, f_focus_live, f_focus_key_ok, f_focus_shown, f_label_ok, f_ev_lag_us,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_dev_auth, aFxWrap_of_inFix61 h_lock_bootstrap, aFxWrap_of_inFix61 h_is_sak, aFxWrap_of_inFix61 h_secure_mode, aFxWrap_of_inFix61 h_focus_live, aFxWrap_of_inFix61 h_focus_key_ok, aFxWrap_of_inFix61 h_focus_shown, aFxWrap_of_inFix61 h_label_ok, aFxWrap_of_inFix61 h_ev_lag_us]
  omega

set_option maxHeartbeats 4000000 in
theorem U9_completion_bound (caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined : Int)
    (h_caller_dom : inFix61 caller_dom) (h_owner_dom : inFix61 owner_dom) (h_req_dom : inFix61 req_dom) (h_kind : inFix61 kind) (h_state : inFix61 state) (h_decision : inFix61 decision) (h_req_live : inFix61 req_live) (h_req_gen : inFix61 req_gen) (h_live_req_gen : inFix61 live_req_gen) (h_req_boot : inFix61 req_boot) (h_live_boot : inFix61 live_boot) (h_owner_gen : inFix61 owner_gen) (h_live_owner_gen : inFix61 live_owner_gen) (h_req_win_live : inFix61 req_win_live) (h_obj_id : inFix61 obj_id) (h_bound_match : inFix61 bound_match) (h_eligible : inFix61 eligible) (h_now_ms : inFix61 now_ms) (h_deadline_ms : inFix61 deadline_ms) (h_confirm_ms : inFix61 confirm_ms) (h_owner_limit_ms : inFix61 owner_limit_ms) (h_page_visible : inFix61 page_visible) (h_framed_ro : inFix61 framed_ro) (h_quarantined : inFix61 quarantined) :
    (os_ui_access_os_ui_consent_complete_ok_core_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined ≠ 0 → caller_dom = owner_dom ∧ caller_dom ≠ req_dom ∧ 1 ≤ state ∧ state ≤ 3) ∧
    (os_ui_access_os_ui_consent_complete_ok_core_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined = 1 → decision = 1 ∧ state = 3 ∧ req_live = 1 ∧ req_gen = live_req_gen ∧ req_boot = live_boot ∧
      owner_gen = live_owner_gen ∧ req_win_live = 1 ∧ now_ms ≤ deadline_ms ∧ confirm_ms ≤ now_ms ∧
      now_ms ≤ confirm_ms + owner_limit_ms ∧ page_visible = 1 ∧ framed_ro = 0 ∧ quarantined = 0 ∧
      (kind = 1 → obj_id ≥ 1 ∧ bound_match = 1 ∧ eligible = 1) ∧ (kind ≠ 1 → obj_id = 0)) := by
  cases hd : os_ui_access_os_ui_complete_domain_p_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined
  · simp only [os_ui_access_os_ui_consent_complete_ok_core_typed, dite_eq_ite]
    simp only [hd, os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
      Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
      aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_owner_dom, aFxWrap_of_inFix61 h_req_dom, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_state, aFxWrap_of_inFix61 h_decision, aFxWrap_of_inFix61 h_req_live, aFxWrap_of_inFix61 h_req_gen, aFxWrap_of_inFix61 h_live_req_gen, aFxWrap_of_inFix61 h_req_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_owner_gen, aFxWrap_of_inFix61 h_live_owner_gen, aFxWrap_of_inFix61 h_req_win_live, aFxWrap_of_inFix61 h_obj_id, aFxWrap_of_inFix61 h_bound_match, aFxWrap_of_inFix61 h_eligible, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_deadline_ms, aFxWrap_of_inFix61 h_confirm_ms, aFxWrap_of_inFix61 h_owner_limit_ms, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_framed_ro, aFxWrap_of_inFix61 h_quarantined] <;> omega
  · have e := complete_dom_elim caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined h_caller_dom h_owner_dom h_req_dom h_kind h_state h_decision h_req_live h_req_gen h_live_req_gen h_req_boot h_live_boot h_owner_gen h_live_owner_gen h_req_win_live h_obj_id h_bound_match h_eligible h_now_ms h_deadline_ms h_confirm_ms h_owner_limit_ms h_page_visible h_framed_ro h_quarantined hd
    have hs : aFxWrap (confirm_ms + owner_limit_ms) = confirm_ms + owner_limit_ms :=
      aFxWrap_of_inFix61 (by unfold inFix61; omega)
    simp only [os_ui_access_os_ui_consent_complete_ok_core_typed, dite_eq_ite]
    simp only [hd, os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
      Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
      aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_owner_dom, aFxWrap_of_inFix61 h_req_dom, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_state, aFxWrap_of_inFix61 h_decision, aFxWrap_of_inFix61 h_req_live, aFxWrap_of_inFix61 h_req_gen, aFxWrap_of_inFix61 h_live_req_gen, aFxWrap_of_inFix61 h_req_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_owner_gen, aFxWrap_of_inFix61 h_live_owner_gen, aFxWrap_of_inFix61 h_req_win_live, aFxWrap_of_inFix61 h_obj_id, aFxWrap_of_inFix61 h_bound_match, aFxWrap_of_inFix61 h_eligible, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_deadline_ms, aFxWrap_of_inFix61 h_confirm_ms, aFxWrap_of_inFix61 h_owner_limit_ms, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_framed_ro, aFxWrap_of_inFix61 h_quarantined, hs]
    omega

-- ===========================================================================
-- 7. U12 indicator linger (Root 16)
-- ===========================================================================

set_option maxHeartbeats 4000000 in
theorem r16_malformed (sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms : Int)
    (h_sensor_state : inFix61 sensor_state) (h_sess_state : inFix61 sess_state) (h_now_ms : inFix61 now_ms) (h_last_capture_ms : inFix61 last_capture_ms) (h_off_ack_ms : inFix61 off_ack_ms) (h_linger_ms : inFix61 linger_ms)
    (hbad : ¬(0 ≤ sensor_state ∧ sensor_state ≤ 3 ∧ 0 ≤ sess_state ∧ sess_state ≤ 3 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧
      0 ≤ last_capture_ms ∧ last_capture_ms ≤ 4503599627370495 ∧ 0 ≤ off_ack_ms ∧ off_ack_ms ≤ 4503599627370495 ∧
      last_capture_ms ≤ now_ms ∧ off_ack_ms ≤ now_ms ∧ now_ms ≤ 4503599627340495 ∧ 3000 ≤ linger_ms ∧ linger_ms ≤ 30000)) :
    os_ui_access_os_ui_indicator_on_core_typed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms = true := by
  simp only [os_ui_access_os_ui_indicator_on_core_typed, dite_eq_ite]
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_sensor_state, aFxWrap_of_inFix61 h_sess_state, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_last_capture_ms, aFxWrap_of_inFix61 h_off_ack_ms, aFxWrap_of_inFix61 h_linger_ms]
  omega

set_option maxHeartbeats 4000000 in
theorem r16_valid (sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms : Int)
    (h_sensor_state : inFix61 sensor_state) (h_sess_state : inFix61 sess_state) (h_now_ms : inFix61 now_ms) (h_last_capture_ms : inFix61 last_capture_ms) (h_off_ack_ms : inFix61 off_ack_ms) (h_linger_ms : inFix61 linger_ms)
    (hdom : (0 ≤ sensor_state ∧ sensor_state ≤ 3 ∧ 0 ≤ sess_state ∧ sess_state ≤ 3 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧
      0 ≤ last_capture_ms ∧ last_capture_ms ≤ 4503599627370495 ∧ 0 ≤ off_ack_ms ∧ off_ack_ms ≤ 4503599627370495 ∧
      last_capture_ms ≤ now_ms ∧ off_ack_ms ≤ now_ms ∧ now_ms ≤ 4503599627340495 ∧ 3000 ≤ linger_ms ∧ linger_ms ≤ 30000)) :
    os_ui_access_os_ui_indicator_on_core_typed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms = true ↔ (sensor_state ≠ 0 ∨ sess_state = 1 ∨ sess_state = 2 ∨ now_ms < (if last_capture_ms ≥ off_ack_ms then last_capture_ms else off_ack_ms) + linger_ms) := by
  have hw : aFxWrap (if last_capture_ms ≥ off_ack_ms then last_capture_ms else off_ack_ms) = (if last_capture_ms ≥ off_ack_ms then last_capture_ms else off_ack_ms) := by
    split
    · exact aFxWrap_of_inFix61 h_last_capture_ms
    · exact aFxWrap_of_inFix61 h_off_ack_ms
  have hs : aFxWrap ((if last_capture_ms ≥ off_ack_ms then last_capture_ms else off_ack_ms) + linger_ms) = (if last_capture_ms ≥ off_ack_ms then last_capture_ms else off_ack_ms) + linger_ms :=
    aFxWrap_of_inFix61 (by unfold inFix61; split <;> omega)
  simp only [os_ui_access_os_ui_indicator_on_core_typed, dite_eq_ite]
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_sensor_state, aFxWrap_of_inFix61 h_sess_state, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_last_capture_ms, aFxWrap_of_inFix61 h_off_ack_ms, aFxWrap_of_inFix61 h_linger_ms, hw, hs]
  by_cases hc : last_capture_ms ≥ off_ack_ms
  · simp only [hc, ite_true]
    omega
  · simp only [hc, ite_false]
    omega

set_option maxHeartbeats 4000000 in
theorem U12_indicator_linger (sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms : Int)
    (h_sensor_state : inFix61 sensor_state) (h_sess_state : inFix61 sess_state) (h_now_ms : inFix61 now_ms) (h_last_capture_ms : inFix61 last_capture_ms) (h_off_ack_ms : inFix61 off_ack_ms) (h_linger_ms : inFix61 linger_ms) :
    (sensor_state ≠ 0 → os_ui_access_os_ui_indicator_on_core_typed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms = true) ∧
    (sess_state = 1 ∨ sess_state = 2 → os_ui_access_os_ui_indicator_on_core_typed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms = true) ∧
    (now_ms < (if last_capture_ms ≥ off_ack_ms then last_capture_ms else off_ack_ms) + linger_ms → os_ui_access_os_ui_indicator_on_core_typed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms = true) ∧
    (¬(0 ≤ sensor_state ∧ sensor_state ≤ 3 ∧ 0 ≤ sess_state ∧ sess_state ≤ 3 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧
      0 ≤ last_capture_ms ∧ last_capture_ms ≤ 4503599627370495 ∧ 0 ≤ off_ack_ms ∧ off_ack_ms ≤ 4503599627370495 ∧
      last_capture_ms ≤ now_ms ∧ off_ack_ms ≤ now_ms ∧ now_ms ≤ 4503599627340495 ∧ 3000 ≤ linger_ms ∧ linger_ms ≤ 30000) → os_ui_access_os_ui_indicator_on_core_typed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms = true) ∧
    (os_ui_access_os_ui_indicator_on_core_typed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms = false → sensor_state = 0 ∧ (sess_state = 0 ∨ sess_state = 3) ∧ linger_ms ≥ 3000 ∧
      now_ms ≥ (if last_capture_ms ≥ off_ack_ms then last_capture_ms else off_ack_ms) + linger_ms) := by
  by_cases hdom : (0 ≤ sensor_state ∧ sensor_state ≤ 3 ∧ 0 ≤ sess_state ∧ sess_state ≤ 3 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧
      0 ≤ last_capture_ms ∧ last_capture_ms ≤ 4503599627370495 ∧ 0 ≤ off_ack_ms ∧ off_ack_ms ≤ 4503599627370495 ∧
      last_capture_ms ≤ now_ms ∧ off_ack_ms ≤ now_ms ∧ now_ms ≤ 4503599627340495 ∧ 3000 ≤ linger_ms ∧ linger_ms ≤ 30000)
  · have hv := r16_valid sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms h_sensor_state h_sess_state h_now_ms h_last_capture_ms h_off_ack_ms h_linger_ms hdom
    cases hR : os_ui_access_os_ui_indicator_on_core_typed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms
    · simp only [hR, Bool.false_eq_true, false_iff] at hv
      by_cases hc : last_capture_ms ≥ off_ack_ms
      · simp only [hc, ite_true] at hv ⊢
        omega
      · simp only [hc, ite_false] at hv ⊢
        omega
    · simp only [implies_true, true_and, Bool.true_eq_false, false_implies, and_true]
  · have hm := r16_malformed sensor_state sess_state now_ms last_capture_ms off_ack_ms linger_ms h_sensor_state h_sess_state h_now_ms h_last_capture_ms h_off_ack_ms h_linger_ms hdom
    simp only [hm, implies_true, true_and, Bool.true_eq_false, false_implies, and_true]

-- ===========================================================================
-- 8. U2b, U14, U15 and the Appendix D witnesses
-- ===========================================================================

set_option maxHeartbeats 4000000 in
theorem U2b_commit_implies_alienfs_egress (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_rights : inFix61 rights) (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder : inFix61 holder) (h_frame_seq : inFix61 frame_seq) (h_last_seq : inFix61 last_seq) (h_frame_bytes : inFix61 frame_bytes) (h_max_frame_bytes : inFix61 max_frame_bytes) (h_cap_sinks : inFix61 cap_sinks) (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks_ceil : inFix61 dom_sinks_ceil) (h_quarantined : inFix61 quarantined) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp)
    (hok : os_ui_access_os_ui_commit_allowed_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp = true) :
    os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil 2 now_ms lease_exp = true := by
  have u := U2_commit_sound cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_cap_sinks h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_quarantined h_now_ms h_lease_exp hok
  obtain ⟨hca, _, haa, hcb1, hcbm, hcb, hco1, hcom, hco, hcg1, hcgm, hcg, hct1, hctm, hct, hcs1, hcsm, hcs,
    hnm0, hnmm, hle0, hlem, hlease, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hcs0, hcs63, hdsc0, hdsc63, hdh0, hdh4, hdf0, hdf4,
    _, _, _, _, _, _, _, hcs2, hdsc2⟩ := u
  clear hok
  simp only [os_acc_egress_allowed_core_typed, os_acc_lifecycle_ok_typed, os_acc_lease_ok_typed, os_acc_sink_gate_ok_typed,
    dite_eq_ite]
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_tgt_dead, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_rights, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_layer, aFxWrap_of_inFix61 h_holder, aFxWrap_of_inFix61 h_frame_seq, aFxWrap_of_inFix61 h_last_seq, aFxWrap_of_inFix61 h_frame_bytes, aFxWrap_of_inFix61 h_max_frame_bytes, aFxWrap_of_inFix61 h_cap_sinks, aFxWrap_of_inFix61 h_dom_hwm, aFxWrap_of_inFix61 h_dom_fhwm, aFxWrap_of_inFix61 h_dom_sinks_ceil, aFxWrap_of_inFix61 h_quarantined, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_lease_exp]
  omega

set_option maxHeartbeats 4000000 in
theorem r6_dom (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_rights : inFix61 rights) (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder : inFix61 holder) (h_frame_seq : inFix61 frame_seq) (h_last_seq : inFix61 last_seq) (h_frame_bytes : inFix61 frame_bytes) (h_max_frame_bytes : inFix61 max_frame_bytes) (h_cap_sinks : inFix61 cap_sinks) (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks_ceil : inFix61 dom_sinks_ceil) (h_quarantined : inFix61 quarantined) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp)
    (hok : os_ui_access_os_ui_commit_allowed_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp = true) :
    (cap_active = 0 ∨ cap_active = 1) ∧ (tgt_dead = 0 ∨ tgt_dead = 1) ∧ (anc_alive = 0 ∨ anc_alive = 1) ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ live_tgt_ep ∧ live_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ 1 ≤ live_slot_ep ∧ live_slot_ep ≤ 4503599627370495 ∧
    0 ≤ cap_kind ∧ cap_kind ≤ 5 ∧ 0 ≤ rights ∧ rights ≤ 15 ∧ 0 ≤ kind ∧ kind ≤ 5 ∧ 0 ≤ layer ∧ layer ≤ 4 ∧ 0 ≤ holder ∧ holder ≤ 4 ∧
    1 ≤ frame_seq ∧ frame_seq ≤ 4503599627370495 ∧ 0 ≤ last_seq ∧ last_seq ≤ 4503599627370495 ∧ 0 ≤ frame_bytes ∧ frame_bytes ≤ 4503599627370495 ∧ 1 ≤ max_frame_bytes ∧ max_frame_bytes ≤ 33177600 ∧
    0 ≤ cap_sinks ∧ cap_sinks ≤ 63 ∧ 0 ≤ dom_hwm ∧ dom_hwm ≤ 4 ∧ 0 ≤ dom_fhwm ∧ dom_fhwm ≤ 4 ∧ 0 ≤ dom_sinks_ceil ∧ dom_sinks_ceil ≤ 63 ∧
    (quarantined = 0 ∨ quarantined = 1) ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 := by
  have u := U2_commit_sound cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_cap_sinks h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_quarantined h_now_ms h_lease_exp hok
  obtain ⟨hca, htd, haa, hcb1, hcbm, hcb, hco1, hcom, hco, hcg1, hcgm, hcg, hct1, hctm, hct, hcs1, hcsm, hcs,
    hnm0, hnmm, hle0, hlem, _, hck0, hck5, hr0, hr15, hk0, hk5, hl0, hl4, hh0, hh4, hq01,
    hfs1, hfsm, hls0, hlsm, hmfb1, hmfbm, hfb0, hfbm, hcs0, hcs63, hdsc0, hdsc63, hdh0, hdh4, hdf0, hdf4, _⟩ := u
  exact ⟨Or.inr hca, Or.inl htd, Or.inr haa, hcb1, hcbm, by omega, by omega, hco1, hcom, by omega, by omega,
    hcg1, hcgm, by omega, by omega, hct1, hctm, by omega, by omega, hcs1, hcsm, by omega, by omega,
    hck0, hck5, hr0, hr15, hk0, hk5, hl0, hl4, hh0, hh4, hfs1, hfsm, hls0, hlsm, hfb0, hfbm, hmfb1, hmfbm,
    hcs0, hcs63, hdh0, hdh4, hdf0, hdf4, hdsc0, hdsc63, hq01, hnm0, hnmm, hle0, hlem⟩

set_option maxHeartbeats 4000000 in
theorem r9_dom (origin secure_mode tgt_live tgt_visible tgt_owner requester req_has_focus gesture_ok gesture_latest grant_ok : Int)
    (h_origin : inFix61 origin) (h_secure_mode : inFix61 secure_mode) (h_tgt_live : inFix61 tgt_live) (h_tgt_visible : inFix61 tgt_visible) (h_tgt_owner : inFix61 tgt_owner) (h_requester : inFix61 requester) (h_req_has_focus : inFix61 req_has_focus) (h_gesture_ok : inFix61 gesture_ok) (h_gesture_latest : inFix61 gesture_latest) (h_grant_ok : inFix61 grant_ok)
    (hok : os_ui_access_os_ui_focus_allowed_core_typed origin secure_mode tgt_live tgt_visible tgt_owner requester req_has_focus gesture_ok gesture_latest grant_ok = true) :
    0 ≤ origin ∧ origin ≤ 3 ∧ (secure_mode = 0 ∨ secure_mode = 1) ∧ (tgt_live = 0 ∨ tgt_live = 1) ∧ (tgt_visible = 0 ∨ tgt_visible = 1) ∧ (req_has_focus = 0 ∨ req_has_focus = 1) ∧ (gesture_ok = 0 ∨ gesture_ok = 1) ∧ (gesture_latest = 0 ∨ gesture_latest = 1) ∧ (grant_ok = 0 ∨ grant_ok = 1) ∧ 1 ≤ tgt_owner ∧ tgt_owner ≤ 4503599627370495 ∧ 0 ≤ requester ∧ requester ≤ 4503599627370495 := by
  unfold os_ui_access_os_ui_focus_allowed_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_origin, aFxWrap_of_inFix61 h_secure_mode, aFxWrap_of_inFix61 h_tgt_live, aFxWrap_of_inFix61 h_tgt_visible, aFxWrap_of_inFix61 h_tgt_owner, aFxWrap_of_inFix61 h_requester, aFxWrap_of_inFix61 h_req_has_focus, aFxWrap_of_inFix61 h_gesture_ok, aFxWrap_of_inFix61 h_gesture_latest, aFxWrap_of_inFix61 h_grant_ok] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 hok
  omega

set_option maxHeartbeats 4000000 in
theorem r10_dom (tok_boot live_boot tok_dom caller_dom tok_gen caller_gen tok_fep live_fep tok_dep live_dep tok_ms now_ms ttl_ms consumed : Int)
    (h_tok_boot : inFix61 tok_boot) (h_live_boot : inFix61 live_boot) (h_tok_dom : inFix61 tok_dom) (h_caller_dom : inFix61 caller_dom) (h_tok_gen : inFix61 tok_gen) (h_caller_gen : inFix61 caller_gen) (h_tok_fep : inFix61 tok_fep) (h_live_fep : inFix61 live_fep) (h_tok_dep : inFix61 tok_dep) (h_live_dep : inFix61 live_dep) (h_tok_ms : inFix61 tok_ms) (h_now_ms : inFix61 now_ms) (h_ttl_ms : inFix61 ttl_ms) (h_consumed : inFix61 consumed)
    (hok : os_ui_access_os_ui_gesture_ok_core_typed tok_boot live_boot tok_dom caller_dom tok_gen caller_gen tok_fep live_fep tok_dep live_dep tok_ms now_ms ttl_ms consumed = true) :
    1 ≤ tok_boot ∧ tok_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ tok_dom ∧ tok_dom ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ tok_gen ∧ tok_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ tok_fep ∧ tok_fep ≤ 4503599627370495 ∧ 1 ≤ live_fep ∧ live_fep ≤ 4503599627370495 ∧ 1 ≤ tok_dep ∧ tok_dep ≤ 4503599627370495 ∧ 1 ≤ live_dep ∧ live_dep ≤ 4503599627370495 ∧
    0 ≤ tok_ms ∧ tok_ms ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 1 ≤ ttl_ms ∧ ttl_ms ≤ 5000 ∧ (consumed = 0 ∨ consumed = 1) := by
  unfold os_ui_access_os_ui_gesture_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_tok_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_tok_dom, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_tok_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_tok_fep, aFxWrap_of_inFix61 h_live_fep, aFxWrap_of_inFix61 h_tok_dep, aFxWrap_of_inFix61 h_live_dep, aFxWrap_of_inFix61 h_tok_ms, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_ttl_ms, aFxWrap_of_inFix61 h_consumed] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 hok
  omega

set_option maxHeartbeats 4000000 in
theorem r12_dom (req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined : Int)
    (h_req_class : inFix61 req_class) (h_req_live : inFix61 req_live) (h_req_holder : inFix61 req_holder) (h_req_untrusted : inFix61 req_untrusted) (h_req_focused : inFix61 req_focused) (h_gesture_ok : inFix61 gesture_ok) (h_kind : inFix61 kind) (h_consent_mask : inFix61 consent_mask) (h_owner_role_ok : inFix61 owner_role_ok) (h_pending : inFix61 pending) (h_global_recent : inFix61 global_recent) (h_global_max : inFix61 global_max) (h_cooldown_until : inFix61 cooldown_until) (h_now_ms : inFix61 now_ms) (h_framed_ro : inFix61 framed_ro) (h_page_visible : inFix61 page_visible) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_consent_admit_core_typed req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined = true) :
    (req_class = 0 ∨ req_class = 1) ∧ 0 ≤ req_holder ∧ req_holder ≤ 4 ∧ (kind = 1 ∨ kind = 2 ∨ kind = 4 ∨ kind = 8 ∨ kind = 16) ∧ 0 ≤ consent_mask ∧ consent_mask ≤ 31 ∧
    0 ≤ global_recent ∧ global_recent ≤ 4503599627370495 ∧ 1 ≤ global_max ∧ global_max ≤ 60 ∧ 0 ≤ cooldown_until ∧ cooldown_until ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧
    (req_live = 0 ∨ req_live = 1) ∧ (req_untrusted = 0 ∨ req_untrusted = 1) ∧ (req_focused = 0 ∨ req_focused = 1) ∧ (gesture_ok = 0 ∨ gesture_ok = 1) ∧ (owner_role_ok = 0 ∨ owner_role_ok = 1) ∧ (pending = 0 ∨ pending = 1) ∧ (framed_ro = 0 ∨ framed_ro = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (quarantined = 0 ∨ quarantined = 1) := by
  unfold os_ui_access_os_ui_consent_admit_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  obtain ⟨c22, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_req_class, aFxWrap_of_inFix61 h_req_live, aFxWrap_of_inFix61 h_req_holder, aFxWrap_of_inFix61 h_req_untrusted, aFxWrap_of_inFix61 h_req_focused, aFxWrap_of_inFix61 h_gesture_ok, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_consent_mask, aFxWrap_of_inFix61 h_owner_role_ok, aFxWrap_of_inFix61 h_pending, aFxWrap_of_inFix61 h_global_recent, aFxWrap_of_inFix61 h_global_max, aFxWrap_of_inFix61 h_cooldown_until, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_framed_ro, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_quarantined] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 hok
  omega

set_option maxHeartbeats 4000000 in
theorem r14_dom (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_rights : inFix61 rights) (h_sess_state : inFix61 sess_state) (h_latest_ind : inFix61 latest_ind) (h_ind_seq : inFix61 ind_seq) (h_presented_frame_seq : inFix61 presented_frame_seq) (h_ind_ep : inFix61 ind_ep) (h_sess_ep : inFix61 sess_ep) (h_last_present_ms : inFix61 last_present_ms) (h_now_ms : inFix61 now_ms) (h_stall_ms : inFix61 stall_ms) (h_win_shown : inFix61 win_shown) (h_page_visible : inFix61 page_visible) (h_evidence_ok : inFix61 evidence_ok) (h_permit_ok : inFix61 permit_ok) (h_items_left : inFix61 items_left) (h_quarantined : inFix61 quarantined) (h_lease_exp : inFix61 lease_exp)
    (hok : os_ui_access_os_ui_media_deliver_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp = true) :
    (cap_active = 0 ∨ cap_active = 1) ∧ (tgt_dead = 0 ∨ tgt_dead = 1) ∧ (anc_alive = 0 ∨ anc_alive = 1) ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ live_tgt_ep ∧ live_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ 1 ≤ live_slot_ep ∧ live_slot_ep ≤ 4503599627370495 ∧
    0 ≤ cap_kind ∧ cap_kind ≤ 5 ∧ 0 ≤ rights ∧ rights ≤ 3 ∧ (permit_ok = 0 ∨ permit_ok = 1) ∧ 0 ≤ items_left ∧ items_left ≤ 4503599627370495 ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 ∧
    0 ≤ sess_state ∧ sess_state ≤ 3 ∧ (latest_ind = 0 ∨ latest_ind = 1) ∧ 0 ≤ ind_seq ∧ ind_seq ≤ 4503599627370495 ∧ 0 ≤ presented_frame_seq ∧ presented_frame_seq ≤ 4503599627370495 ∧ 1 ≤ ind_ep ∧ ind_ep ≤ 4503599627370495 ∧ 1 ≤ sess_ep ∧ sess_ep ≤ 4503599627370495 ∧
    0 ≤ last_present_ms ∧ last_present_ms ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 100 ≤ stall_ms ∧ stall_ms ≤ 1000 ∧ (win_shown = 0 ∨ win_shown = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (evidence_ok = 0 ∨ evidence_ok = 1) ∧ (quarantined = 0 ∨ quarantined = 1) := by
  unfold os_ui_access_os_ui_media_deliver_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  have e8 := media_live_elim sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_quarantined c8
  clear c8
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_tgt_dead, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_rights, aFxWrap_of_inFix61 h_sess_state, aFxWrap_of_inFix61 h_latest_ind, aFxWrap_of_inFix61 h_ind_seq, aFxWrap_of_inFix61 h_presented_frame_seq, aFxWrap_of_inFix61 h_ind_ep, aFxWrap_of_inFix61 h_sess_ep, aFxWrap_of_inFix61 h_last_present_ms, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_stall_ms, aFxWrap_of_inFix61 h_win_shown, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_evidence_ok, aFxWrap_of_inFix61 h_permit_ok, aFxWrap_of_inFix61 h_items_left, aFxWrap_of_inFix61 h_quarantined, aFxWrap_of_inFix61 h_lease_exp] at c1 c2 c3 c4 c5 c6 c7 c9 hok
  omega

set_option maxHeartbeats 4000000 in
theorem r15_dom (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_sess_state : inFix61 sess_state) (h_latest_ind : inFix61 latest_ind) (h_ind_seq : inFix61 ind_seq) (h_presented_frame_seq : inFix61 presented_frame_seq) (h_ind_ep : inFix61 ind_ep) (h_sess_ep : inFix61 sess_ep) (h_last_present_ms : inFix61 last_present_ms) (h_now_ms : inFix61 now_ms) (h_stall_ms : inFix61 stall_ms) (h_win_shown : inFix61 win_shown) (h_page_visible : inFix61 page_visible) (h_evidence_ok : inFix61 evidence_ok) (h_quarantined : inFix61 quarantined) (h_lease_exp : inFix61 lease_exp)
    (hok : os_ui_access_os_ui_sensor_power_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp = true) :
    (cap_active = 0 ∨ cap_active = 1) ∧ (tgt_dead = 0 ∨ tgt_dead = 1) ∧ (anc_alive = 0 ∨ anc_alive = 1) ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ live_tgt_ep ∧ live_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ 1 ≤ live_slot_ep ∧ live_slot_ep ≤ 4503599627370495 ∧
    (cap_kind = 3 ∨ cap_kind = 4) ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 ∧
    0 ≤ sess_state ∧ sess_state ≤ 3 ∧ (latest_ind = 0 ∨ latest_ind = 1) ∧ 0 ≤ ind_seq ∧ ind_seq ≤ 4503599627370495 ∧ 0 ≤ presented_frame_seq ∧ presented_frame_seq ≤ 4503599627370495 ∧ 1 ≤ ind_ep ∧ ind_ep ≤ 4503599627370495 ∧ 1 ≤ sess_ep ∧ sess_ep ≤ 4503599627370495 ∧
    0 ≤ last_present_ms ∧ last_present_ms ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 100 ≤ stall_ms ∧ stall_ms ≤ 1000 ∧ (win_shown = 0 ∨ win_shown = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (evidence_ok = 0 ∨ evidence_ok = 1) ∧ (quarantined = 0 ∨ quarantined = 1) := by
  unfold os_ui_access_os_ui_sensor_power_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  have et := media_live_elim sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_quarantined hok
  clear hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_tgt_dead, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_sess_state, aFxWrap_of_inFix61 h_latest_ind, aFxWrap_of_inFix61 h_ind_seq, aFxWrap_of_inFix61 h_presented_frame_seq, aFxWrap_of_inFix61 h_ind_ep, aFxWrap_of_inFix61 h_sess_ep, aFxWrap_of_inFix61 h_last_present_ms, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_stall_ms, aFxWrap_of_inFix61 h_win_shown, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_evidence_ok, aFxWrap_of_inFix61 h_quarantined, aFxWrap_of_inFix61 h_lease_exp] at c1 c2 c3
  omega

set_option maxHeartbeats 4000000 in
theorem r17_dom (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_p_cap_kind : inFix61 p_cap_kind) (h_p_kind : inFix61 p_kind) (h_p_rights : inFix61 p_rights) (h_p_in_mask : inFix61 p_in_mask) (h_p_depth : inFix61 p_depth) (h_p_flags : inFix61 p_flags) (h_p_lease : inFix61 p_lease) (h_c_rights : inFix61 c_rights) (h_c_in_mask : inFix61 c_in_mask) (h_c_depth : inFix61 c_depth) (h_c_flags : inFix61 c_flags) (h_c_lease : inFix61 c_lease) (h_tgt_holder : inFix61 tgt_holder) (h_tgt_untrusted : inFix61 tgt_untrusted) (h_tgt_live : inFix61 tgt_live) (h_tgt_allowed : inFix61 tgt_allowed) (h_dom_slots : inFix61 dom_slots) (h_now_ms : inFix61 now_ms) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_derive_sub_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined = true) :
    (cap_active = 0 ∨ cap_active = 1) ∧ (tgt_dead = 0 ∨ tgt_dead = 1) ∧ (anc_alive = 0 ∨ anc_alive = 1) ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ live_tgt_ep ∧ live_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ 1 ≤ live_slot_ep ∧ live_slot_ep ≤ 4503599627370495 ∧
    0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ p_cap_kind ∧ p_cap_kind ≤ 5 ∧ 0 ≤ p_kind ∧ p_kind ≤ 5 ∧ 0 ≤ p_rights ∧ p_rights ≤ 15 ∧ 0 ≤ c_rights ∧ c_rights ≤ 15 ∧
    0 ≤ p_in_mask ∧ p_in_mask ≤ 31 ∧ 0 ≤ c_in_mask ∧ c_in_mask ≤ 31 ∧ 0 ≤ p_depth ∧ p_depth ≤ 2 ∧ 0 ≤ c_depth ∧ c_depth ≤ 2 ∧ 0 ≤ p_flags ∧ p_flags ≤ 7 ∧ 0 ≤ c_flags ∧ c_flags ≤ 7 ∧
    0 ≤ p_lease ∧ p_lease ≤ 4503599627370495 ∧ 0 ≤ c_lease ∧ c_lease ≤ 4503599627370495 ∧ 0 ≤ tgt_holder ∧ tgt_holder ≤ 4 ∧ (tgt_untrusted = 0 ∨ tgt_untrusted = 1) ∧ (tgt_live = 0 ∨ tgt_live = 1) ∧ (tgt_allowed = 0 ∨ tgt_allowed = 1) ∧ (quarantined = 0 ∨ quarantined = 1) ∧ 0 ≤ dom_slots ∧ dom_slots ≤ 4503599627370495 := by
  unfold os_ui_access_os_ui_derive_sub_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  have e2 := derive_shape_elim p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots quarantined h_p_cap_kind h_p_kind h_p_rights h_p_in_mask h_p_depth h_p_flags h_p_lease h_c_rights h_c_in_mask h_c_depth h_c_flags h_c_lease h_tgt_holder h_tgt_untrusted h_tgt_live h_tgt_allowed h_dom_slots h_quarantined c2
  clear c2
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_tgt_dead, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_p_cap_kind, aFxWrap_of_inFix61 h_p_kind, aFxWrap_of_inFix61 h_p_rights, aFxWrap_of_inFix61 h_p_in_mask, aFxWrap_of_inFix61 h_p_depth, aFxWrap_of_inFix61 h_p_flags, aFxWrap_of_inFix61 h_p_lease, aFxWrap_of_inFix61 h_c_rights, aFxWrap_of_inFix61 h_c_in_mask, aFxWrap_of_inFix61 h_c_depth, aFxWrap_of_inFix61 h_c_flags, aFxWrap_of_inFix61 h_c_lease, aFxWrap_of_inFix61 h_tgt_holder, aFxWrap_of_inFix61 h_tgt_untrusted, aFxWrap_of_inFix61 h_tgt_live, aFxWrap_of_inFix61 h_tgt_allowed, aFxWrap_of_inFix61 h_dom_slots, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_quarantined] at c1 c3 c4 hok
  omega

set_option maxHeartbeats 4000000 in
theorem r18_dom (kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined : Int)
    (h_kind : inFix61 kind) (h_state : inFix61 state) (h_source_ok : inFix61 source_ok) (h_args_match : inFix61 args_match) (h_presented_match : inFix61 presented_match) (h_target_ok : inFix61 target_ok) (h_consumer_ok : inFix61 consumer_ok) (h_now_ms : inFix61 now_ms) (h_deadline_ms : inFix61 deadline_ms) (h_framed_ro : inFix61 framed_ro) (h_page_visible : inFix61 page_visible) (h_quarantined : inFix61 quarantined)
    (hok : os_ui_access_os_ui_sys_decide_ok_core_typed kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined = true) :
    (kind = 8 ∨ kind = 16) ∧ 0 ≤ state ∧ state ≤ 4 ∧ (source_ok = 0 ∨ source_ok = 1) ∧ (args_match = 0 ∨ args_match = 1) ∧ (presented_match = 0 ∨ presented_match = 1) ∧ (target_ok = 0 ∨ target_ok = 1) ∧ (consumer_ok = 0 ∨ consumer_ok = 1) ∧ (framed_ro = 0 ∨ framed_ro = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (quarantined = 0 ∨ quarantined = 1) ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ deadline_ms ∧ deadline_ms ≤ 4503599627370495 := by
  unfold os_ui_access_os_ui_sys_decide_ok_core_typed at hok
  obtain ⟨c1, hok⟩ := dite_peel hok
  obtain ⟨c2, hok⟩ := dite_peel hok
  obtain ⟨c3, hok⟩ := dite_peel hok
  obtain ⟨c4, hok⟩ := dite_peel hok
  obtain ⟨c5, hok⟩ := dite_peel hok
  obtain ⟨c6, hok⟩ := dite_peel hok
  obtain ⟨c7, hok⟩ := dite_peel hok
  obtain ⟨c8, hok⟩ := dite_peel hok
  obtain ⟨c9, hok⟩ := dite_peel hok
  obtain ⟨c10, hok⟩ := dite_peel hok
  obtain ⟨c11, hok⟩ := dite_peel hok
  obtain ⟨c12, hok⟩ := dite_peel hok
  obtain ⟨c13, hok⟩ := dite_peel hok
  obtain ⟨c14, hok⟩ := dite_peel hok
  obtain ⟨c15, hok⟩ := dite_peel hok
  obtain ⟨c16, hok⟩ := dite_peel hok
  obtain ⟨c17, hok⟩ := dite_peel hok
  obtain ⟨c18, hok⟩ := dite_peel hok
  obtain ⟨c19, hok⟩ := dite_peel hok
  obtain ⟨c20, hok⟩ := dite_peel hok
  obtain ⟨c21, hok⟩ := dite_peel hok
  simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30,
    aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_state, aFxWrap_of_inFix61 h_source_ok, aFxWrap_of_inFix61 h_args_match, aFxWrap_of_inFix61 h_presented_match, aFxWrap_of_inFix61 h_target_ok, aFxWrap_of_inFix61 h_consumer_ok, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_deadline_ms, aFxWrap_of_inFix61 h_framed_ro, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_quarantined] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 hok
  omega

set_option maxHeartbeats 4000000 in
theorem r11_dom (presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth : Int)
    (h_presented : inFix61 presented) (h_presented_us : inFix61 presented_us) (h_presented_input_seq : inFix61 presented_input_seq) (h_delay_us : inFix61 delay_us) (h_geom_ep : inFix61 geom_ep) (h_live_geom_ep : inFix61 live_geom_ep) (h_content_ep : inFix61 content_ep) (h_live_content_ep : inFix61 live_content_ep) (h_visible : inFix61 visible) (h_evidence_ok : inFix61 evidence_ok) (h_ev_kind : inFix61 ev_kind) (h_ev_us : inFix61 ev_us) (h_ev_seq : inFix61 ev_seq) (h_ev_lag_us : inFix61 ev_lag_us) (h_press_us : inFix61 press_us) (h_press_seq : inFix61 press_seq) (h_entered_us : inFix61 entered_us) (h_entered_seq : inFix61 entered_seq) (h_same_target : inFix61 same_target) (h_quiet_ok : inFix61 quiet_ok) (h_need_auth_dev : inFix61 need_auth_dev) (h_ev_dev_auth : inFix61 ev_dev_auth)
    (hok : os_ui_access_os_ui_activation_ok_core_typed presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth = true) :
    os_ui_access_os_ui_activation_domain_p_typed presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth = true := by
  unfold os_ui_access_os_ui_activation_ok_core_typed at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hok
  exact h1

theorem U15_r6_deny (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_rights : inFix61 rights) (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder : inFix61 holder) (h_frame_seq : inFix61 frame_seq) (h_last_seq : inFix61 last_seq) (h_frame_bytes : inFix61 frame_bytes) (h_max_frame_bytes : inFix61 max_frame_bytes) (h_cap_sinks : inFix61 cap_sinks) (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks_ceil : inFix61 dom_sinks_ceil) (h_quarantined : inFix61 quarantined) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp)
    (hbad : ¬((cap_active = 0 ∨ cap_active = 1) ∧ (tgt_dead = 0 ∨ tgt_dead = 1) ∧ (anc_alive = 0 ∨ anc_alive = 1) ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ live_tgt_ep ∧ live_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ 1 ≤ live_slot_ep ∧ live_slot_ep ≤ 4503599627370495 ∧
    0 ≤ cap_kind ∧ cap_kind ≤ 5 ∧ 0 ≤ rights ∧ rights ≤ 15 ∧ 0 ≤ kind ∧ kind ≤ 5 ∧ 0 ≤ layer ∧ layer ≤ 4 ∧ 0 ≤ holder ∧ holder ≤ 4 ∧
    1 ≤ frame_seq ∧ frame_seq ≤ 4503599627370495 ∧ 0 ≤ last_seq ∧ last_seq ≤ 4503599627370495 ∧ 0 ≤ frame_bytes ∧ frame_bytes ≤ 4503599627370495 ∧ 1 ≤ max_frame_bytes ∧ max_frame_bytes ≤ 33177600 ∧
    0 ≤ cap_sinks ∧ cap_sinks ≤ 63 ∧ 0 ≤ dom_hwm ∧ dom_hwm ≤ 4 ∧ 0 ≤ dom_fhwm ∧ dom_fhwm ≤ 4 ∧ 0 ≤ dom_sinks_ceil ∧ dom_sinks_ceil ≤ 63 ∧
    (quarantined = 0 ∨ quarantined = 1) ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495)) :
    os_ui_access_os_ui_commit_allowed_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp = false := by
  cases h : os_ui_access_os_ui_commit_allowed_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp
  · rfl
  · exact absurd (r6_dom cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_cap_sinks h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_quarantined h_now_ms h_lease_exp h) hbad

theorem U15_r9_deny (origin secure_mode tgt_live tgt_visible tgt_owner requester req_has_focus gesture_ok gesture_latest grant_ok : Int)
    (h_origin : inFix61 origin) (h_secure_mode : inFix61 secure_mode) (h_tgt_live : inFix61 tgt_live) (h_tgt_visible : inFix61 tgt_visible) (h_tgt_owner : inFix61 tgt_owner) (h_requester : inFix61 requester) (h_req_has_focus : inFix61 req_has_focus) (h_gesture_ok : inFix61 gesture_ok) (h_gesture_latest : inFix61 gesture_latest) (h_grant_ok : inFix61 grant_ok)
    (hbad : ¬(0 ≤ origin ∧ origin ≤ 3 ∧ (secure_mode = 0 ∨ secure_mode = 1) ∧ (tgt_live = 0 ∨ tgt_live = 1) ∧ (tgt_visible = 0 ∨ tgt_visible = 1) ∧ (req_has_focus = 0 ∨ req_has_focus = 1) ∧ (gesture_ok = 0 ∨ gesture_ok = 1) ∧ (gesture_latest = 0 ∨ gesture_latest = 1) ∧ (grant_ok = 0 ∨ grant_ok = 1) ∧ 1 ≤ tgt_owner ∧ tgt_owner ≤ 4503599627370495 ∧ 0 ≤ requester ∧ requester ≤ 4503599627370495)) :
    os_ui_access_os_ui_focus_allowed_core_typed origin secure_mode tgt_live tgt_visible tgt_owner requester req_has_focus gesture_ok gesture_latest grant_ok = false := by
  cases h : os_ui_access_os_ui_focus_allowed_core_typed origin secure_mode tgt_live tgt_visible tgt_owner requester req_has_focus gesture_ok gesture_latest grant_ok
  · rfl
  · exact absurd (r9_dom origin secure_mode tgt_live tgt_visible tgt_owner requester req_has_focus gesture_ok gesture_latest grant_ok h_origin h_secure_mode h_tgt_live h_tgt_visible h_tgt_owner h_requester h_req_has_focus h_gesture_ok h_gesture_latest h_grant_ok h) hbad

theorem U15_r10_deny (tok_boot live_boot tok_dom caller_dom tok_gen caller_gen tok_fep live_fep tok_dep live_dep tok_ms now_ms ttl_ms consumed : Int)
    (h_tok_boot : inFix61 tok_boot) (h_live_boot : inFix61 live_boot) (h_tok_dom : inFix61 tok_dom) (h_caller_dom : inFix61 caller_dom) (h_tok_gen : inFix61 tok_gen) (h_caller_gen : inFix61 caller_gen) (h_tok_fep : inFix61 tok_fep) (h_live_fep : inFix61 live_fep) (h_tok_dep : inFix61 tok_dep) (h_live_dep : inFix61 live_dep) (h_tok_ms : inFix61 tok_ms) (h_now_ms : inFix61 now_ms) (h_ttl_ms : inFix61 ttl_ms) (h_consumed : inFix61 consumed)
    (hbad : ¬(1 ≤ tok_boot ∧ tok_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ tok_dom ∧ tok_dom ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ tok_gen ∧ tok_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ tok_fep ∧ tok_fep ≤ 4503599627370495 ∧ 1 ≤ live_fep ∧ live_fep ≤ 4503599627370495 ∧ 1 ≤ tok_dep ∧ tok_dep ≤ 4503599627370495 ∧ 1 ≤ live_dep ∧ live_dep ≤ 4503599627370495 ∧
    0 ≤ tok_ms ∧ tok_ms ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 1 ≤ ttl_ms ∧ ttl_ms ≤ 5000 ∧ (consumed = 0 ∨ consumed = 1))) :
    os_ui_access_os_ui_gesture_ok_core_typed tok_boot live_boot tok_dom caller_dom tok_gen caller_gen tok_fep live_fep tok_dep live_dep tok_ms now_ms ttl_ms consumed = false := by
  cases h : os_ui_access_os_ui_gesture_ok_core_typed tok_boot live_boot tok_dom caller_dom tok_gen caller_gen tok_fep live_fep tok_dep live_dep tok_ms now_ms ttl_ms consumed
  · rfl
  · exact absurd (r10_dom tok_boot live_boot tok_dom caller_dom tok_gen caller_gen tok_fep live_fep tok_dep live_dep tok_ms now_ms ttl_ms consumed h_tok_boot h_live_boot h_tok_dom h_caller_dom h_tok_gen h_caller_gen h_tok_fep h_live_fep h_tok_dep h_live_dep h_tok_ms h_now_ms h_ttl_ms h_consumed h) hbad

theorem U15_r12_deny (req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined : Int)
    (h_req_class : inFix61 req_class) (h_req_live : inFix61 req_live) (h_req_holder : inFix61 req_holder) (h_req_untrusted : inFix61 req_untrusted) (h_req_focused : inFix61 req_focused) (h_gesture_ok : inFix61 gesture_ok) (h_kind : inFix61 kind) (h_consent_mask : inFix61 consent_mask) (h_owner_role_ok : inFix61 owner_role_ok) (h_pending : inFix61 pending) (h_global_recent : inFix61 global_recent) (h_global_max : inFix61 global_max) (h_cooldown_until : inFix61 cooldown_until) (h_now_ms : inFix61 now_ms) (h_framed_ro : inFix61 framed_ro) (h_page_visible : inFix61 page_visible) (h_quarantined : inFix61 quarantined)
    (hbad : ¬((req_class = 0 ∨ req_class = 1) ∧ 0 ≤ req_holder ∧ req_holder ≤ 4 ∧ (kind = 1 ∨ kind = 2 ∨ kind = 4 ∨ kind = 8 ∨ kind = 16) ∧ 0 ≤ consent_mask ∧ consent_mask ≤ 31 ∧
    0 ≤ global_recent ∧ global_recent ≤ 4503599627370495 ∧ 1 ≤ global_max ∧ global_max ≤ 60 ∧ 0 ≤ cooldown_until ∧ cooldown_until ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧
    (req_live = 0 ∨ req_live = 1) ∧ (req_untrusted = 0 ∨ req_untrusted = 1) ∧ (req_focused = 0 ∨ req_focused = 1) ∧ (gesture_ok = 0 ∨ gesture_ok = 1) ∧ (owner_role_ok = 0 ∨ owner_role_ok = 1) ∧ (pending = 0 ∨ pending = 1) ∧ (framed_ro = 0 ∨ framed_ro = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (quarantined = 0 ∨ quarantined = 1))) :
    os_ui_access_os_ui_consent_admit_core_typed req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined = false := by
  cases h : os_ui_access_os_ui_consent_admit_core_typed req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined
  · rfl
  · exact absurd (r12_dom req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined h_req_class h_req_live h_req_holder h_req_untrusted h_req_focused h_gesture_ok h_kind h_consent_mask h_owner_role_ok h_pending h_global_recent h_global_max h_cooldown_until h_now_ms h_framed_ro h_page_visible h_quarantined h) hbad

theorem U15_r14_deny (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_rights : inFix61 rights) (h_sess_state : inFix61 sess_state) (h_latest_ind : inFix61 latest_ind) (h_ind_seq : inFix61 ind_seq) (h_presented_frame_seq : inFix61 presented_frame_seq) (h_ind_ep : inFix61 ind_ep) (h_sess_ep : inFix61 sess_ep) (h_last_present_ms : inFix61 last_present_ms) (h_now_ms : inFix61 now_ms) (h_stall_ms : inFix61 stall_ms) (h_win_shown : inFix61 win_shown) (h_page_visible : inFix61 page_visible) (h_evidence_ok : inFix61 evidence_ok) (h_permit_ok : inFix61 permit_ok) (h_items_left : inFix61 items_left) (h_quarantined : inFix61 quarantined) (h_lease_exp : inFix61 lease_exp)
    (hbad : ¬((cap_active = 0 ∨ cap_active = 1) ∧ (tgt_dead = 0 ∨ tgt_dead = 1) ∧ (anc_alive = 0 ∨ anc_alive = 1) ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ live_tgt_ep ∧ live_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ 1 ≤ live_slot_ep ∧ live_slot_ep ≤ 4503599627370495 ∧
    0 ≤ cap_kind ∧ cap_kind ≤ 5 ∧ 0 ≤ rights ∧ rights ≤ 3 ∧ (permit_ok = 0 ∨ permit_ok = 1) ∧ 0 ≤ items_left ∧ items_left ≤ 4503599627370495 ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 ∧
    0 ≤ sess_state ∧ sess_state ≤ 3 ∧ (latest_ind = 0 ∨ latest_ind = 1) ∧ 0 ≤ ind_seq ∧ ind_seq ≤ 4503599627370495 ∧ 0 ≤ presented_frame_seq ∧ presented_frame_seq ≤ 4503599627370495 ∧ 1 ≤ ind_ep ∧ ind_ep ≤ 4503599627370495 ∧ 1 ≤ sess_ep ∧ sess_ep ≤ 4503599627370495 ∧
    0 ≤ last_present_ms ∧ last_present_ms ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 100 ≤ stall_ms ∧ stall_ms ≤ 1000 ∧ (win_shown = 0 ∨ win_shown = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (evidence_ok = 0 ∨ evidence_ok = 1) ∧ (quarantined = 0 ∨ quarantined = 1))) :
    os_ui_access_os_ui_media_deliver_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp = false := by
  cases h : os_ui_access_os_ui_media_deliver_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp
  · rfl
  · exact absurd (r14_dom cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_permit_ok h_items_left h_quarantined h_lease_exp h) hbad

theorem U15_r15_deny (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_sess_state : inFix61 sess_state) (h_latest_ind : inFix61 latest_ind) (h_ind_seq : inFix61 ind_seq) (h_presented_frame_seq : inFix61 presented_frame_seq) (h_ind_ep : inFix61 ind_ep) (h_sess_ep : inFix61 sess_ep) (h_last_present_ms : inFix61 last_present_ms) (h_now_ms : inFix61 now_ms) (h_stall_ms : inFix61 stall_ms) (h_win_shown : inFix61 win_shown) (h_page_visible : inFix61 page_visible) (h_evidence_ok : inFix61 evidence_ok) (h_quarantined : inFix61 quarantined) (h_lease_exp : inFix61 lease_exp)
    (hbad : ¬((cap_active = 0 ∨ cap_active = 1) ∧ (tgt_dead = 0 ∨ tgt_dead = 1) ∧ (anc_alive = 0 ∨ anc_alive = 1) ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ live_tgt_ep ∧ live_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ 1 ≤ live_slot_ep ∧ live_slot_ep ≤ 4503599627370495 ∧
    (cap_kind = 3 ∨ cap_kind = 4) ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 ∧
    0 ≤ sess_state ∧ sess_state ≤ 3 ∧ (latest_ind = 0 ∨ latest_ind = 1) ∧ 0 ≤ ind_seq ∧ ind_seq ≤ 4503599627370495 ∧ 0 ≤ presented_frame_seq ∧ presented_frame_seq ≤ 4503599627370495 ∧ 1 ≤ ind_ep ∧ ind_ep ≤ 4503599627370495 ∧ 1 ≤ sess_ep ∧ sess_ep ≤ 4503599627370495 ∧
    0 ≤ last_present_ms ∧ last_present_ms ≤ 4503599627370495 ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 100 ≤ stall_ms ∧ stall_ms ≤ 1000 ∧ (win_shown = 0 ∨ win_shown = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (evidence_ok = 0 ∨ evidence_ok = 1) ∧ (quarantined = 0 ∨ quarantined = 1))) :
    os_ui_access_os_ui_sensor_power_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp = false := by
  cases h : os_ui_access_os_ui_sensor_power_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp
  · rfl
  · exact absurd (r15_dom cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_quarantined h_lease_exp h) hbad

theorem U15_r17_deny (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_p_cap_kind : inFix61 p_cap_kind) (h_p_kind : inFix61 p_kind) (h_p_rights : inFix61 p_rights) (h_p_in_mask : inFix61 p_in_mask) (h_p_depth : inFix61 p_depth) (h_p_flags : inFix61 p_flags) (h_p_lease : inFix61 p_lease) (h_c_rights : inFix61 c_rights) (h_c_in_mask : inFix61 c_in_mask) (h_c_depth : inFix61 c_depth) (h_c_flags : inFix61 c_flags) (h_c_lease : inFix61 c_lease) (h_tgt_holder : inFix61 tgt_holder) (h_tgt_untrusted : inFix61 tgt_untrusted) (h_tgt_live : inFix61 tgt_live) (h_tgt_allowed : inFix61 tgt_allowed) (h_dom_slots : inFix61 dom_slots) (h_now_ms : inFix61 now_ms) (h_quarantined : inFix61 quarantined)
    (hbad : ¬((cap_active = 0 ∨ cap_active = 1) ∧ (tgt_dead = 0 ∨ tgt_dead = 1) ∧ (anc_alive = 0 ∨ anc_alive = 1) ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ 1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ 1 ≤ caller_gen ∧ caller_gen ≤ 4503599627370495 ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ live_tgt_ep ∧ live_tgt_ep ≤ 4503599627370495 ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ 1 ≤ live_slot_ep ∧ live_slot_ep ≤ 4503599627370495 ∧
    0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ p_cap_kind ∧ p_cap_kind ≤ 5 ∧ 0 ≤ p_kind ∧ p_kind ≤ 5 ∧ 0 ≤ p_rights ∧ p_rights ≤ 15 ∧ 0 ≤ c_rights ∧ c_rights ≤ 15 ∧
    0 ≤ p_in_mask ∧ p_in_mask ≤ 31 ∧ 0 ≤ c_in_mask ∧ c_in_mask ≤ 31 ∧ 0 ≤ p_depth ∧ p_depth ≤ 2 ∧ 0 ≤ c_depth ∧ c_depth ≤ 2 ∧ 0 ≤ p_flags ∧ p_flags ≤ 7 ∧ 0 ≤ c_flags ∧ c_flags ≤ 7 ∧
    0 ≤ p_lease ∧ p_lease ≤ 4503599627370495 ∧ 0 ≤ c_lease ∧ c_lease ≤ 4503599627370495 ∧ 0 ≤ tgt_holder ∧ tgt_holder ≤ 4 ∧ (tgt_untrusted = 0 ∨ tgt_untrusted = 1) ∧ (tgt_live = 0 ∨ tgt_live = 1) ∧ (tgt_allowed = 0 ∨ tgt_allowed = 1) ∧ (quarantined = 0 ∨ quarantined = 1) ∧ 0 ≤ dom_slots ∧ dom_slots ≤ 4503599627370495)) :
    os_ui_access_os_ui_derive_sub_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined = false := by
  cases h : os_ui_access_os_ui_derive_sub_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined
  · rfl
  · exact absurd (r17_dom cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_p_cap_kind h_p_kind h_p_rights h_p_in_mask h_p_depth h_p_flags h_p_lease h_c_rights h_c_in_mask h_c_depth h_c_flags h_c_lease h_tgt_holder h_tgt_untrusted h_tgt_live h_tgt_allowed h_dom_slots h_now_ms h_quarantined h) hbad

theorem U15_r18_deny (kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined : Int)
    (h_kind : inFix61 kind) (h_state : inFix61 state) (h_source_ok : inFix61 source_ok) (h_args_match : inFix61 args_match) (h_presented_match : inFix61 presented_match) (h_target_ok : inFix61 target_ok) (h_consumer_ok : inFix61 consumer_ok) (h_now_ms : inFix61 now_ms) (h_deadline_ms : inFix61 deadline_ms) (h_framed_ro : inFix61 framed_ro) (h_page_visible : inFix61 page_visible) (h_quarantined : inFix61 quarantined)
    (hbad : ¬((kind = 8 ∨ kind = 16) ∧ 0 ≤ state ∧ state ≤ 4 ∧ (source_ok = 0 ∨ source_ok = 1) ∧ (args_match = 0 ∨ args_match = 1) ∧ (presented_match = 0 ∨ presented_match = 1) ∧ (target_ok = 0 ∨ target_ok = 1) ∧ (consumer_ok = 0 ∨ consumer_ok = 1) ∧ (framed_ro = 0 ∨ framed_ro = 1) ∧ (page_visible = 0 ∨ page_visible = 1) ∧ (quarantined = 0 ∨ quarantined = 1) ∧ 0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ deadline_ms ∧ deadline_ms ≤ 4503599627370495)) :
    os_ui_access_os_ui_sys_decide_ok_core_typed kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined = false := by
  cases h : os_ui_access_os_ui_sys_decide_ok_core_typed kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined
  · rfl
  · exact absurd (r18_dom kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined h_kind h_state h_source_ok h_args_match h_presented_match h_target_ok h_consumer_ok h_now_ms h_deadline_ms h_framed_ro h_page_visible h_quarantined h) hbad

theorem U15_r11_deny (presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth : Int)
    (h_presented : inFix61 presented) (h_presented_us : inFix61 presented_us) (h_presented_input_seq : inFix61 presented_input_seq) (h_delay_us : inFix61 delay_us) (h_geom_ep : inFix61 geom_ep) (h_live_geom_ep : inFix61 live_geom_ep) (h_content_ep : inFix61 content_ep) (h_live_content_ep : inFix61 live_content_ep) (h_visible : inFix61 visible) (h_evidence_ok : inFix61 evidence_ok) (h_ev_kind : inFix61 ev_kind) (h_ev_us : inFix61 ev_us) (h_ev_seq : inFix61 ev_seq) (h_ev_lag_us : inFix61 ev_lag_us) (h_press_us : inFix61 press_us) (h_press_seq : inFix61 press_seq) (h_entered_us : inFix61 entered_us) (h_entered_seq : inFix61 entered_seq) (h_same_target : inFix61 same_target) (h_quiet_ok : inFix61 quiet_ok) (h_need_auth_dev : inFix61 need_auth_dev) (h_ev_dev_auth : inFix61 ev_dev_auth)
    (hbad : ¬((presented = 0 ∨ presented = 1) ∧ (visible = 0 ∨ visible = 1) ∧ (evidence_ok = 0 ∨ evidence_ok = 1) ∧ (same_target = 0 ∨ same_target = 1) ∧ (quiet_ok = 0 ∨ quiet_ok = 1) ∧ (need_auth_dev = 0 ∨ need_auth_dev = 1) ∧ (ev_dev_auth = 0 ∨ ev_dev_auth = 1) ∧     0 ≤ presented_us ∧ presented_us ≤ 4503599623370495 ∧ 0 ≤ presented_input_seq ∧ presented_input_seq ≤ 4503599627370495 ∧ 400000 ≤ delay_us ∧ delay_us ≤ 2000000 ∧     1 ≤ geom_ep ∧ geom_ep ≤ 4503599627370495 ∧ 1 ≤ live_geom_ep ∧ live_geom_ep ≤ 4503599627370495 ∧ 1 ≤ content_ep ∧ content_ep ≤ 4503599627370495 ∧ 1 ≤ live_content_ep ∧ live_content_ep ≤ 4503599627370495 ∧     (ev_kind = 3 ∨ ev_kind = 6) ∧ 0 ≤ ev_us ∧ ev_us ≤ 4503599627370495 ∧ 1 ≤ ev_seq ∧ ev_seq ≤ 4503599627370495 ∧ 0 ≤ ev_lag_us ∧ ev_lag_us ≤ 4503599627370495 ∧     (ev_kind = 3 → (0 ≤ press_us ∧ press_us ≤ 4503599627370495 ∧ 0 ≤ entered_us ∧ entered_us ≤ 4503599627370495 ∧ 1 ≤ press_seq ∧ press_seq ≤ 4503599627370495 ∧ 1 ≤ entered_seq ∧ entered_seq ≤ 4503599627370495 ∧ need_auth_dev = 0)) ∧     (ev_kind ≠ 3 → (press_us = 0 ∧ press_seq = 0 ∧ entered_us = 0 ∧ entered_seq = 0 ∧ same_target = 0)))) :
    os_ui_access_os_ui_activation_ok_core_typed presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth = false := by
  cases h : os_ui_access_os_ui_activation_ok_core_typed presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth
  · rfl
  · have e := r11_dom presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth h_presented h_presented_us h_presented_input_seq h_delay_us h_geom_ep h_live_geom_ep h_content_ep h_live_content_ep h_visible h_evidence_ok h_ev_kind h_ev_us h_ev_seq h_ev_lag_us h_press_us h_press_seq h_entered_us h_entered_seq h_same_target h_quiet_ok h_need_auth_dev h_ev_dev_auth h
    exact absurd (act_dom_elim presented presented_us presented_input_seq delay_us geom_ep live_geom_ep content_ep live_content_ep visible evidence_ok ev_kind ev_us ev_seq ev_lag_us press_us press_seq entered_us entered_seq same_target quiet_ok need_auth_dev ev_dev_auth h_presented h_presented_us h_presented_input_seq h_delay_us h_geom_ep h_live_geom_ep h_content_ep h_live_content_ep h_visible h_evidence_ok h_ev_kind h_ev_us h_ev_seq h_ev_lag_us h_press_us h_press_seq h_entered_us h_entered_seq h_same_target h_quiet_ok h_need_auth_dev h_ev_dev_auth e) hbad

theorem U15_r5_deny (kind layer holder quarantined : Int)
    (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder : inFix61 holder) (h_quarantined : inFix61 quarantined)
    (hbad : ¬(0 ≤ kind ∧ kind ≤ 5 ∧ 0 ≤ layer ∧ layer ≤ 4 ∧ 0 ≤ holder ∧ holder ≤ 4 ∧ (quarantined = 0 ∨ quarantined = 1))) :
    os_ui_access_os_ui_layer_allowed_core_typed kind layer holder quarantined = false := by
  cases h : os_ui_access_os_ui_layer_allowed_core_typed kind layer holder quarantined
  · rfl
  · simp only [os_ui_access_os_ui_layer_allowed_core_typed, dite_eq_ite] at h
    simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_layer, aFxWrap_of_inFix61 h_holder, aFxWrap_of_inFix61 h_quarantined] at h
    omega

set_option maxHeartbeats 4000000 in
theorem U15_r7_deny (dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb : Int)
    (h_dev_auth : inFix61 dev_auth) (h_in_strip : inFix61 in_strip) (h_secure_mode : inFix61 secure_mode) (h_in_decor : inFix61 in_decor) (h_grab_match : inFix61 grab_match) (h_grab_live : inFix61 grab_live) (h_hit_found : inFix61 hit_found) (h_hit_input_ok : inFix61 hit_input_ok) (h_hit_stable : inFix61 hit_stable) (h_hit_is_tcb : inFix61 hit_is_tcb)
    (hbad : ¬((dev_auth = 0 ∨ dev_auth = 1) ∧ (in_strip = 0 ∨ in_strip = 1) ∧ (secure_mode = 0 ∨ secure_mode = 1) ∧ (in_decor = 0 ∨ in_decor = 1) ∧ (grab_match = 0 ∨ grab_match = 1) ∧ (grab_live = 0 ∨ grab_live = 1) ∧ (hit_found = 0 ∨ hit_found = 1) ∧ (hit_input_ok = 0 ∨ hit_input_ok = 1) ∧ (hit_stable = 0 ∨ hit_stable = 1) ∧ (hit_is_tcb = 0 ∨ hit_is_tcb = 1))) :
    os_ui_access_os_ui_ptr_route_core_typed dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb = 0 := by
  have hfalse : os_ui_access_os_ui_ptr_flags_p_typed dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb = false := by
    cases hf : os_ui_access_os_ui_ptr_flags_p_typed dev_auth in_strip secure_mode in_decor grab_match grab_live hit_found hit_input_ok hit_stable hit_is_tcb
    · rfl
    · unfold os_ui_access_os_ui_ptr_flags_p_typed at hf
      obtain ⟨h1, hf⟩ := dite_peel hf
      obtain ⟨h2, hf⟩ := dite_peel hf
      obtain ⟨h3, hf⟩ := dite_peel hf
      obtain ⟨h4, hf⟩ := dite_peel hf
      obtain ⟨h5, hf⟩ := dite_peel hf
      obtain ⟨h6, hf⟩ := dite_peel hf
      obtain ⟨h7, hf⟩ := dite_peel hf
      obtain ⟨h8, hf⟩ := dite_peel hf
      obtain ⟨h9, h10⟩ := dite_peel hf
      simp only [os_ui_access_os_ui_flag_p_typed, Bool.or_eq_true, decide_eq_true_eq, w0, w1,
        aFxWrap_of_inFix61 h_dev_auth, aFxWrap_of_inFix61 h_in_strip, aFxWrap_of_inFix61 h_secure_mode, aFxWrap_of_inFix61 h_in_decor, aFxWrap_of_inFix61 h_grab_match, aFxWrap_of_inFix61 h_grab_live, aFxWrap_of_inFix61 h_hit_found, aFxWrap_of_inFix61 h_hit_input_ok, aFxWrap_of_inFix61 h_hit_stable, aFxWrap_of_inFix61 h_hit_is_tcb] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ hbad
  unfold os_ui_access_os_ui_ptr_route_core_typed
  simp [hfalse]

set_option maxHeartbeats 4000000 in
theorem U15_r8_deny (dev_auth lock_bootstrap is_sak secure_mode focus_live focus_key_ok focus_shown label_ok ev_lag_us : Int)
    (h_dev_auth : inFix61 dev_auth) (h_lock_bootstrap : inFix61 lock_bootstrap) (h_is_sak : inFix61 is_sak) (h_secure_mode : inFix61 secure_mode) (h_focus_live : inFix61 focus_live) (h_focus_key_ok : inFix61 focus_key_ok) (h_focus_shown : inFix61 focus_shown) (h_label_ok : inFix61 label_ok) (h_ev_lag_us : inFix61 ev_lag_us)
    (hbad : ¬((dev_auth = 0 ∨ dev_auth = 1) ∧ (lock_bootstrap = 0 ∨ lock_bootstrap = 1) ∧ (is_sak = 0 ∨ is_sak = 1) ∧ (secure_mode = 0 ∨ secure_mode = 1) ∧ (focus_live = 0 ∨ focus_live = 1) ∧ (focus_key_ok = 0 ∨ focus_key_ok = 1) ∧ (focus_shown = 0 ∨ focus_shown = 1) ∧ (label_ok = 0 ∨ label_ok = 1) ∧ 0 ≤ ev_lag_us ∧ ev_lag_us ≤ 4503599627370495)) :
    os_ui_access_os_ui_key_route_core_typed dev_auth lock_bootstrap is_sak secure_mode focus_live focus_key_ok focus_shown label_ok ev_lag_us = 0 := by
  have hfalse : (if _h : os_ui_access_os_ui_flag_p_typed dev_auth then if _h : os_ui_access_os_ui_flag_p_typed lock_bootstrap then if _h : os_ui_access_os_ui_flag_p_typed is_sak then if _h : os_ui_access_os_ui_flag_p_typed secure_mode then if _h : os_ui_access_os_ui_flag_p_typed focus_live then if _h : os_ui_access_os_ui_flag_p_typed focus_key_ok then if _h : os_ui_access_os_ui_flag_p_typed focus_shown then if _h : os_ui_access_os_ui_flag_p_typed label_ok then os_ui_access_os_ui_valid_ts_p_typed ev_lag_us else false else false else false else false else false else false else false else false) = false := by
    cases hf : (if _h : os_ui_access_os_ui_flag_p_typed dev_auth then if _h : os_ui_access_os_ui_flag_p_typed lock_bootstrap then if _h : os_ui_access_os_ui_flag_p_typed is_sak then if _h : os_ui_access_os_ui_flag_p_typed secure_mode then if _h : os_ui_access_os_ui_flag_p_typed focus_live then if _h : os_ui_access_os_ui_flag_p_typed focus_key_ok then if _h : os_ui_access_os_ui_flag_p_typed focus_shown then if _h : os_ui_access_os_ui_flag_p_typed label_ok then os_ui_access_os_ui_valid_ts_p_typed ev_lag_us else false else false else false else false else false else false else false else false)
    · rfl
    · obtain ⟨h1, hf⟩ := dite_peel hf
      obtain ⟨h2, hf⟩ := dite_peel hf
      obtain ⟨h3, hf⟩ := dite_peel hf
      obtain ⟨h4, hf⟩ := dite_peel hf
      obtain ⟨h5, hf⟩ := dite_peel hf
      obtain ⟨h6, hf⟩ := dite_peel hf
      obtain ⟨h7, hf⟩ := dite_peel hf
      obtain ⟨h8, h9⟩ := dite_peel hf
      simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_valid_ts_p_typed,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, w0, w1, wmax,
        aFxWrap_of_inFix61 h_dev_auth, aFxWrap_of_inFix61 h_lock_bootstrap, aFxWrap_of_inFix61 h_is_sak, aFxWrap_of_inFix61 h_secure_mode, aFxWrap_of_inFix61 h_focus_live, aFxWrap_of_inFix61 h_focus_key_ok, aFxWrap_of_inFix61 h_focus_shown, aFxWrap_of_inFix61 h_label_ok, aFxWrap_of_inFix61 h_ev_lag_us] at h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.1, h9.2⟩ hbad
  unfold os_ui_access_os_ui_key_route_core_typed
  rw [hfalse]
  rfl

set_option maxHeartbeats 4000000 in
theorem U15_r13_deny (caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined : Int)
    (h_caller_dom : inFix61 caller_dom) (h_owner_dom : inFix61 owner_dom) (h_req_dom : inFix61 req_dom) (h_kind : inFix61 kind) (h_state : inFix61 state) (h_decision : inFix61 decision) (h_req_live : inFix61 req_live) (h_req_gen : inFix61 req_gen) (h_live_req_gen : inFix61 live_req_gen) (h_req_boot : inFix61 req_boot) (h_live_boot : inFix61 live_boot) (h_owner_gen : inFix61 owner_gen) (h_live_owner_gen : inFix61 live_owner_gen) (h_req_win_live : inFix61 req_win_live) (h_obj_id : inFix61 obj_id) (h_bound_match : inFix61 bound_match) (h_eligible : inFix61 eligible) (h_now_ms : inFix61 now_ms) (h_deadline_ms : inFix61 deadline_ms) (h_confirm_ms : inFix61 confirm_ms) (h_owner_limit_ms : inFix61 owner_limit_ms) (h_page_visible : inFix61 page_visible) (h_framed_ro : inFix61 framed_ro) (h_quarantined : inFix61 quarantined)
    (hbad : ¬(1 ≤ caller_dom ∧ caller_dom ≤ 4503599627370495 ∧ 1 ≤ owner_dom ∧ owner_dom ≤ 4503599627370495 ∧ 1 ≤ req_dom ∧ req_dom ≤ 4503599627370495 ∧     (kind = 1 ∨ kind = 2 ∨ kind = 4) ∧ 0 ≤ state ∧ state ≤ 4 ∧ 1 ≤ decision ∧ decision ≤ 2 ∧     (req_live = 0 ∨ req_live = 1) ∧ 1 ≤ req_gen ∧ req_gen ≤ 4503599627370495 ∧ 1 ≤ live_req_gen ∧ live_req_gen ≤ 4503599627370495 ∧ 1 ≤ req_boot ∧ req_boot ≤ 4503599627370495 ∧ 1 ≤ live_boot ∧ live_boot ≤ 4503599627370495 ∧ 1 ≤ owner_gen ∧ owner_gen ≤ 4503599627370495 ∧ 1 ≤ live_owner_gen ∧ live_owner_gen ≤ 4503599627370495 ∧     (req_win_live = 0 ∨ req_win_live = 1) ∧ 0 ≤ obj_id ∧ obj_id ≤ 4503599627370495 ∧ (kind = 1 ∨ obj_id = 0) ∧ (bound_match = 0 ∨ bound_match = 1) ∧ (eligible = 0 ∨ eligible = 1) ∧     0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ deadline_ms ∧ deadline_ms ≤ 4503599627370495 ∧ 0 ≤ confirm_ms ∧ confirm_ms ≤ 4503599627370495 ∧ 1 ≤ owner_limit_ms ∧ owner_limit_ms ≤ 60000 ∧     (page_visible = 0 ∨ page_visible = 1) ∧ (framed_ro = 0 ∨ framed_ro = 1) ∧ (quarantined = 0 ∨ quarantined = 1))) :
    os_ui_access_os_ui_consent_complete_ok_core_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined = 0 := by
  cases hd : os_ui_access_os_ui_complete_domain_p_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined
  · simp only [os_ui_access_os_ui_consent_complete_ok_core_typed, dite_eq_ite]
    simp only [hd, os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_owner_dom, aFxWrap_of_inFix61 h_req_dom, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_state, aFxWrap_of_inFix61 h_decision, aFxWrap_of_inFix61 h_req_live, aFxWrap_of_inFix61 h_req_gen, aFxWrap_of_inFix61 h_live_req_gen, aFxWrap_of_inFix61 h_req_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_owner_gen, aFxWrap_of_inFix61 h_live_owner_gen, aFxWrap_of_inFix61 h_req_win_live, aFxWrap_of_inFix61 h_obj_id, aFxWrap_of_inFix61 h_bound_match, aFxWrap_of_inFix61 h_eligible, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_deadline_ms, aFxWrap_of_inFix61 h_confirm_ms, aFxWrap_of_inFix61 h_owner_limit_ms, aFxWrap_of_inFix61 h_page_visible, aFxWrap_of_inFix61 h_framed_ro, aFxWrap_of_inFix61 h_quarantined]
  · exact absurd (complete_dom_elim caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined h_caller_dom h_owner_dom h_req_dom h_kind h_state h_decision h_req_live h_req_gen h_live_req_gen h_req_boot h_live_boot h_owner_gen h_live_owner_gen h_req_win_live h_obj_id h_bound_match h_eligible h_now_ms h_deadline_ms h_confirm_ms h_owner_limit_ms h_page_visible h_framed_ro h_quarantined hd) hbad

theorem U15_r1_deny (id : Int) (h_id : inFix61 id) (hbad : id < 1 ∨ id > 4503599627370495) :
    os_ui_access_os_ui_valid_id_p_typed id = false := by
  cases h : os_ui_access_os_ui_valid_id_p_typed id
  · rfl
  · simp only [os_ui_access_os_ui_valid_id_p_typed, Bool.and_eq_true, decide_eq_true_eq, aFxWrap_of_inFix61 h_id, w1, wmax] at h
    omega

theorem U15_r2_deny (ts : Int) (h_ts : inFix61 ts) (hbad : ts < 0 ∨ ts > 4503599627370495) :
    os_ui_access_os_ui_valid_ts_p_typed ts = false := by
  cases h : os_ui_access_os_ui_valid_ts_p_typed ts
  · rfl
  · simp only [os_ui_access_os_ui_valid_ts_p_typed, Bool.and_eq_true, decide_eq_true_eq, aFxWrap_of_inFix61 h_ts, w0, wmax] at h
    omega

theorem U15_r3_deny (now_ms lease_exp : Int) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp)
    (hbad : ¬(0 ≤ now_ms ∧ now_ms ≤ 4503599627370495 ∧ 0 ≤ lease_exp ∧ lease_exp ≤ 4503599627370495 ∧ (lease_exp = 0 ∨ (1 ≤ now_ms ∧ now_ms ≤ lease_exp)))) :
    os_ui_access_os_ui_lease_ok_typed now_ms lease_exp = false := by
  cases h : os_ui_access_os_ui_lease_ok_typed now_ms lease_exp
  · rfl
  · simp only [os_ui_access_os_ui_lease_ok_typed, dite_eq_ite] at h
    simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_lease_exp] at h
    omega

theorem U15_r4_deny (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (hbad : ¬(cap_active = 1 ∧ tgt_dead = 0 ∧ anc_alive = 1 ∧ 1 ≤ cap_boot ∧ cap_boot ≤ 4503599627370495 ∧ cap_boot = live_boot ∧ 1 ≤ cap_owner ∧ cap_owner ≤ 4503599627370495 ∧ cap_owner = caller_dom ∧ 1 ≤ cap_gen ∧ cap_gen ≤ 4503599627370495 ∧ cap_gen = caller_gen ∧ 1 ≤ cap_tgt_ep ∧ cap_tgt_ep ≤ 4503599627370495 ∧ cap_tgt_ep = live_tgt_ep ∧ 1 ≤ cap_slot_ep ∧ cap_slot_ep ≤ 4503599627370495 ∧ cap_slot_ep = live_slot_ep)) :
    os_ui_access_os_ui_lifecycle_ok_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep = false := by
  cases h : os_ui_access_os_ui_lifecycle_ok_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep
  · rfl
  · simp only [os_ui_access_os_ui_lifecycle_ok_typed] at h
    simp only [os_ui_access_os_ui_flag_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_valid_id_p_typed, os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_lease_ok_typed, os_ui_access_os_ui_lifecycle_ok_typed, os_ui_access_os_ui_layer_table_p_typed, os_ui_access_os_ui_layer_allowed_core_typed, os_ui_access_os_ui_ptr_flags_p_typed,
    Int.reduceEq, Int.reduceLE, Int.reduceLT, decide_true, decide_false, false_implies, implies_true, true_implies, ne_eq, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_not, eq_self_iff_true, dite_eq_ite, ite_bool_eq_true, ite_bool_eq_false, ite_int_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false, false_or, and_true, true_and, not_false_eq_true, not_true_eq_false, aFxAddInt, aFxSubInt, aFxWrap_aFxAndInt, w0, w1, w2, w3, w4, w5, w6, w7, w8, w14, w15, w16, w31, w32, w60, w63, w100, w128, w1000, w3000, w5000, w30000, w60000, w100000, w400000, w2000000, w33177600, wmax, wmax4, wmax30, ite_true, ite_false, dite_true, dite_false, Bool.not_true, Bool.not_false,
    aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_tgt_dead, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_tgt_ep, aFxWrap_of_inFix61 h_live_tgt_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep] at h
    omega

set_option maxHeartbeats 4000000 in
theorem U14_quarantine_dominance :
    (∀ cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp : Int, inFix61 cap_active → inFix61 tgt_dead → inFix61 anc_alive → inFix61 cap_boot → inFix61 live_boot → inFix61 cap_owner → inFix61 caller_dom → inFix61 cap_gen → inFix61 caller_gen → inFix61 cap_tgt_ep → inFix61 live_tgt_ep → inFix61 cap_slot_ep → inFix61 live_slot_ep → inFix61 cap_kind → inFix61 rights → inFix61 kind → inFix61 layer → inFix61 holder → inFix61 frame_seq → inFix61 last_seq → inFix61 frame_bytes → inFix61 max_frame_bytes → inFix61 cap_sinks → inFix61 dom_hwm → inFix61 dom_fhwm → inFix61 dom_sinks_ceil → inFix61 quarantined → inFix61 now_ms → inFix61 lease_exp → quarantined = 1 → os_ui_access_os_ui_commit_allowed_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp = false) ∧
    (∀ req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined : Int, inFix61 req_class → inFix61 req_live → inFix61 req_holder → inFix61 req_untrusted → inFix61 req_focused → inFix61 gesture_ok → inFix61 kind → inFix61 consent_mask → inFix61 owner_role_ok → inFix61 pending → inFix61 global_recent → inFix61 global_max → inFix61 cooldown_until → inFix61 now_ms → inFix61 framed_ro → inFix61 page_visible → inFix61 quarantined → quarantined = 1 → os_ui_access_os_ui_consent_admit_core_typed req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined = false) ∧
    (∀ cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp : Int, inFix61 cap_active → inFix61 tgt_dead → inFix61 anc_alive → inFix61 cap_boot → inFix61 live_boot → inFix61 cap_owner → inFix61 caller_dom → inFix61 cap_gen → inFix61 caller_gen → inFix61 cap_tgt_ep → inFix61 live_tgt_ep → inFix61 cap_slot_ep → inFix61 live_slot_ep → inFix61 cap_kind → inFix61 rights → inFix61 sess_state → inFix61 latest_ind → inFix61 ind_seq → inFix61 presented_frame_seq → inFix61 ind_ep → inFix61 sess_ep → inFix61 last_present_ms → inFix61 now_ms → inFix61 stall_ms → inFix61 win_shown → inFix61 page_visible → inFix61 evidence_ok → inFix61 permit_ok → inFix61 items_left → inFix61 quarantined → inFix61 lease_exp → quarantined = 1 → os_ui_access_os_ui_media_deliver_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp = false) ∧
    (∀ cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp : Int, inFix61 cap_active → inFix61 tgt_dead → inFix61 anc_alive → inFix61 cap_boot → inFix61 live_boot → inFix61 cap_owner → inFix61 caller_dom → inFix61 cap_gen → inFix61 caller_gen → inFix61 cap_tgt_ep → inFix61 live_tgt_ep → inFix61 cap_slot_ep → inFix61 live_slot_ep → inFix61 cap_kind → inFix61 sess_state → inFix61 latest_ind → inFix61 ind_seq → inFix61 presented_frame_seq → inFix61 ind_ep → inFix61 sess_ep → inFix61 last_present_ms → inFix61 now_ms → inFix61 stall_ms → inFix61 win_shown → inFix61 page_visible → inFix61 evidence_ok → inFix61 quarantined → inFix61 lease_exp → quarantined = 1 → os_ui_access_os_ui_sensor_power_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp = false) ∧
    (∀ cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined : Int, inFix61 cap_active → inFix61 tgt_dead → inFix61 anc_alive → inFix61 cap_boot → inFix61 live_boot → inFix61 cap_owner → inFix61 caller_dom → inFix61 cap_gen → inFix61 caller_gen → inFix61 cap_tgt_ep → inFix61 live_tgt_ep → inFix61 cap_slot_ep → inFix61 live_slot_ep → inFix61 p_cap_kind → inFix61 p_kind → inFix61 p_rights → inFix61 p_in_mask → inFix61 p_depth → inFix61 p_flags → inFix61 p_lease → inFix61 c_rights → inFix61 c_in_mask → inFix61 c_depth → inFix61 c_flags → inFix61 c_lease → inFix61 tgt_holder → inFix61 tgt_untrusted → inFix61 tgt_live → inFix61 tgt_allowed → inFix61 dom_slots → inFix61 now_ms → inFix61 quarantined → quarantined = 1 → os_ui_access_os_ui_derive_sub_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined = false) ∧
    (∀ kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined : Int, inFix61 kind → inFix61 state → inFix61 source_ok → inFix61 args_match → inFix61 presented_match → inFix61 target_ok → inFix61 consumer_ok → inFix61 now_ms → inFix61 deadline_ms → inFix61 framed_ro → inFix61 page_visible → inFix61 quarantined → quarantined = 1 → os_ui_access_os_ui_sys_decide_ok_core_typed kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined = false) ∧
    (∀ caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined : Int, inFix61 caller_dom → inFix61 owner_dom → inFix61 req_dom → inFix61 kind → inFix61 state → inFix61 decision → inFix61 req_live → inFix61 req_gen → inFix61 live_req_gen → inFix61 req_boot → inFix61 live_boot → inFix61 owner_gen → inFix61 live_owner_gen → inFix61 req_win_live → inFix61 obj_id → inFix61 bound_match → inFix61 eligible → inFix61 now_ms → inFix61 deadline_ms → inFix61 confirm_ms → inFix61 owner_limit_ms → inFix61 page_visible → inFix61 framed_ro → inFix61 quarantined → quarantined = 1 → os_ui_access_os_ui_consent_complete_ok_core_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined ≠ 1) ∧
    (∀ kind layer holder quarantined : Int, inFix61 kind → inFix61 layer → inFix61 holder → inFix61 quarantined → quarantined = 1 → os_ui_access_os_ui_layer_allowed_core_typed kind layer holder quarantined = true → holder = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_cap_sinks h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_quarantined h_now_ms h_lease_exp hq
    cases h : os_ui_access_os_ui_commit_allowed_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp
    · rfl
    · have u := U2_commit_sound cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_cap_sinks h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_quarantined h_now_ms h_lease_exp h
      have hq0 : quarantined = 0 := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact absurd (hq0.symm.trans hq) (by decide)
  · intro req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined h_req_class h_req_live h_req_holder h_req_untrusted h_req_focused h_gesture_ok h_kind h_consent_mask h_owner_role_ok h_pending h_global_recent h_global_max h_cooldown_until h_now_ms h_framed_ro h_page_visible h_quarantined hq
    cases h : os_ui_access_os_ui_consent_admit_core_typed req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined
    · rfl
    · have u := U8_consent_admission req_class req_live req_holder req_untrusted req_focused gesture_ok kind consent_mask owner_role_ok pending global_recent global_max cooldown_until now_ms framed_ro page_visible quarantined h_req_class h_req_live h_req_holder h_req_untrusted h_req_focused h_gesture_ok h_kind h_consent_mask h_owner_role_ok h_pending h_global_recent h_global_max h_cooldown_until h_now_ms h_framed_ro h_page_visible h_quarantined h
      omega
  · intro cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_permit_ok h_items_left h_quarantined h_lease_exp hq
    cases h : os_ui_access_os_ui_media_deliver_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp
    · rfl
    · have u := U10_indicator_before_data cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok permit_ok items_left quarantined lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_permit_ok h_items_left h_quarantined h_lease_exp h
      omega
  · intro cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_quarantined h_lease_exp hq
    cases h : os_ui_access_os_ui_sensor_power_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp
    · rfl
    · have u := U11_power_follows_indicator cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind sess_state latest_ind ind_seq presented_frame_seq ind_ep sess_ep last_present_ms now_ms stall_ms win_shown page_visible evidence_ok quarantined lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_sess_state h_latest_ind h_ind_seq h_presented_frame_seq h_ind_ep h_sess_ep h_last_present_ms h_now_ms h_stall_ms h_win_shown h_page_visible h_evidence_ok h_quarantined h_lease_exp h
      omega
  · intro cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_p_cap_kind h_p_kind h_p_rights h_p_in_mask h_p_depth h_p_flags h_p_lease h_c_rights h_c_in_mask h_c_depth h_c_flags h_c_lease h_tgt_holder h_tgt_untrusted h_tgt_live h_tgt_allowed h_dom_slots h_now_ms h_quarantined hq
    cases h : os_ui_access_os_ui_derive_sub_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined
    · rfl
    · have u := U13_derive_monotonic_confined cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_p_cap_kind h_p_kind h_p_rights h_p_in_mask h_p_depth h_p_flags h_p_lease h_c_rights h_c_in_mask h_c_depth h_c_flags h_c_lease h_tgt_holder h_tgt_untrusted h_tgt_live h_tgt_allowed h_dom_slots h_now_ms h_quarantined h
      omega
  · intro kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined h_kind h_state h_source_ok h_args_match h_presented_match h_target_ok h_consumer_ok h_now_ms h_deadline_ms h_framed_ro h_page_visible h_quarantined hq
    cases h : os_ui_access_os_ui_sys_decide_ok_core_typed kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined
    · rfl
    · have u := U16_system_decision kind state source_ok args_match presented_match target_ok consumer_ok now_ms deadline_ms framed_ro page_visible quarantined h_kind h_state h_source_ok h_args_match h_presented_match h_target_ok h_consumer_ok h_now_ms h_deadline_ms h_framed_ro h_page_visible h_quarantined h
      omega
  · intro caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined h_caller_dom h_owner_dom h_req_dom h_kind h_state h_decision h_req_live h_req_gen h_live_req_gen h_req_boot h_live_boot h_owner_gen h_live_owner_gen h_req_win_live h_obj_id h_bound_match h_eligible h_now_ms h_deadline_ms h_confirm_ms h_owner_limit_ms h_page_visible h_framed_ro h_quarantined hq h1
    have u := (U9_completion_bound caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined h_caller_dom h_owner_dom h_req_dom h_kind h_state h_decision h_req_live h_req_gen h_live_req_gen h_req_boot h_live_boot h_owner_gen h_live_owner_gen h_req_win_live h_obj_id h_bound_match h_eligible h_now_ms h_deadline_ms h_confirm_ms h_owner_limit_ms h_page_visible h_framed_ro h_quarantined).2 h1
    omega
  · intro kind layer holder quarantined h_kind h_layer h_holder h_quarantined hq h1
    have u := U1_layer_confinement kind layer holder quarantined h_kind h_layer h_holder h_quarantined h1
    omega

theorem UW1a_commit_accepted : os_ui_access_os_ui_commit_allowed_core_typed 1 0 1 7 7 6 6 2 2 3 3 1 1 1 1 0 1 3 5 4 4096000 4096000 2 1 0 27 0 1000 0 = true := by decide
theorem UW1b_commit_no_bit2_rejected : os_ui_access_os_ui_commit_allowed_core_typed 1 0 1 7 7 6 6 2 2 3 3 1 1 1 1 0 1 3 5 4 4096000 4096000 2 1 0 25 0 1000 0 = false := by decide
theorem UW2a_owner_routing : os_ui_access_os_ui_ptr_route_core_typed 1 0 0 0 0 0 1 1 1 0 = 2 := by decide
theorem UW2b_secure_mode_display : os_ui_access_os_ui_ptr_route_core_typed 1 0 1 0 0 0 1 1 1 0 = 1 := by decide
theorem UW2c_unauthorized_dropped : os_ui_access_os_ui_ptr_route_core_typed 0 0 0 0 0 0 1 1 1 0 = 0 := by decide
theorem UW3a_key_delivered : os_ui_access_os_ui_key_route_core_typed 1 0 0 0 1 1 1 1 10000 = 2 := by decide
theorem UW3b_label_dropped : os_ui_access_os_ui_key_route_core_typed 1 0 0 0 1 1 1 0 10000 = 0 := by decide
theorem UW3c_unauthorized_dropped : os_ui_access_os_ui_key_route_core_typed 0 0 0 0 1 1 1 1 10000 = 0 := by decide
theorem UW3d_lock_bootstrap_tcb : os_ui_access_os_ui_key_route_core_typed 0 1 0 1 1 1 1 1 10000 = 1 := by decide
theorem UW4a_pointer_at_enable : os_ui_access_os_ui_activation_ok_core_typed 1 10000000 50 400000 3 3 2 2 1 1 3 10450000 60 5000 10400000 58 10400000 55 1 1 0 0 = true := by decide
theorem UW4b_press_before_enable : os_ui_access_os_ui_activation_ok_core_typed 1 10000000 50 400000 3 3 2 2 1 1 3 10450000 60 5000 10399999 58 10399999 55 1 1 0 0 = false := by decide
theorem UW4c_entry_before_enable : os_ui_access_os_ui_activation_ok_core_typed 1 10000000 50 400000 3 3 2 2 1 1 3 10450000 60 5000 10400000 58 10399999 55 1 1 0 0 = false := by decide
theorem UW4d_entry_after_press : os_ui_access_os_ui_activation_ok_core_typed 1 10000000 50 400000 3 3 2 2 1 1 3 10450000 60 5000 10410000 58 10420000 55 1 1 0 0 = false := by decide
theorem UW4e_not_quiet : os_ui_access_os_ui_activation_ok_core_typed 1 10000000 50 400000 3 3 2 2 1 1 3 10450000 60 5000 10400000 58 10400000 55 1 0 0 0 = false := by decide
theorem UW4f_press_held_too_long : os_ui_access_os_ui_activation_ok_core_typed 1 10000000 50 400000 3 3 2 2 1 1 3 12400001 60 5000 10400000 58 10400000 55 1 1 0 0 = false := by decide
theorem UW5a_completion_mints : os_ui_access_os_ui_consent_complete_ok_core_typed 3 3 6 1 3 1 1 2 2 7 7 1 1 1 7 1 1 20000 130000 19000 5000 1 0 0 = 1 := by decide
theorem UW5b_generation_change_closes : os_ui_access_os_ui_consent_complete_ok_core_typed 3 3 6 1 3 1 1 2 3 7 7 1 1 1 7 1 1 20000 130000 19000 5000 1 0 0 = 2 := by decide
theorem UW5c_self_owner_rejected : os_ui_access_os_ui_consent_complete_ok_core_typed 3 3 3 1 3 1 1 2 2 7 7 1 1 1 7 1 1 20000 130000 19000 5000 1 0 0 = 0 := by decide
theorem UW5d_minting_rejected : os_ui_access_os_ui_consent_complete_ok_core_typed 3 3 6 1 4 1 1 2 2 7 7 1 1 1 7 1 1 20000 130000 19000 5000 1 0 0 = 0 := by decide
theorem UW6a_delivery_at_stall : os_ui_access_os_ui_media_deliver_ok_core_typed 1 0 1 7 7 6 6 2 2 3 3 1 1 3 3 2 1 10 12 4 4 30000 31000 1000 1 1 1 1 5 0 300000 = true := by decide
theorem UW6b_delivery_past_stall : os_ui_access_os_ui_media_deliver_ok_core_typed 1 0 1 7 7 6 6 2 2 3 3 1 1 3 3 2 1 10 12 4 4 30000 31001 1000 1 1 1 1 5 0 300000 = false := by decide
theorem UW6c_delivery_without_permit : os_ui_access_os_ui_media_deliver_ok_core_typed 1 0 1 7 7 6 6 2 2 3 3 1 1 3 3 2 1 10 12 4 4 30000 31000 1000 1 1 1 0 5 0 300000 = false := by decide
theorem UW7a_indicator_lingers : os_ui_access_os_ui_indicator_on_core_typed 0 3 44999 40000 42000 3000 = true := by decide
theorem UW7b_indicator_off : os_ui_access_os_ui_indicator_on_core_typed 0 3 45000 40000 42000 3000 = false := by decide
theorem UW8a_tab_derive_accepted : os_ui_access_os_ui_derive_sub_ok_core_typed 1 0 1 7 7 5 5 1 1 2 2 1 1 1 0 3 15 0 0 0 1 0 1 4 0 4 1 1 1 0 5000 0 = true := by decide
theorem UW8b_tab_derive_mask_rejected : os_ui_access_os_ui_derive_sub_ok_core_typed 1 0 1 7 7 5 5 1 1 2 2 1 1 1 0 3 15 0 0 0 1 1 1 4 0 4 1 1 1 0 5000 0 = false := by decide
theorem UW8c_trusted_derive_accepted : os_ui_access_os_ui_derive_sub_ok_core_typed 1 0 1 7 7 5 5 1 1 2 2 1 1 1 0 3 1 0 0 0 1 1 1 0 0 3 0 1 1 0 5000 0 = true := by decide
theorem UW8d_trusted_derive_mask_rejected : os_ui_access_os_ui_derive_sub_ok_core_typed 1 0 1 7 7 5 5 1 1 2 2 1 1 1 0 3 0 0 0 0 1 1 1 0 0 3 0 1 1 0 5000 0 = false := by decide
theorem UW9a_launch_grant_focus : os_ui_access_os_ui_focus_allowed_core_typed 2 0 1 1 6 6 0 0 1 1 = true := by decide
theorem UW9b_launch_grant_stale : os_ui_access_os_ui_focus_allowed_core_typed 2 0 1 1 6 6 0 0 0 1 = false := by decide
theorem UW10a_keyboard_authorized : os_ui_access_os_ui_activation_ok_core_typed 1 10000000 50 400000 3 3 2 2 1 1 6 10500000 70 3000 0 0 0 0 0 1 1 1 = true := by decide
theorem UW10b_keyboard_unauthorized : os_ui_access_os_ui_activation_ok_core_typed 1 10000000 50 400000 3 3 2 2 1 1 6 10500000 70 3000 0 0 0 0 0 1 1 0 = false := by decide
theorem UW11a_system_decision : os_ui_access_os_ui_sys_decide_ok_core_typed 16 3 1 1 1 1 1 5000 125000 0 1 0 = true := by decide
theorem UW11b_system_args_mismatch : os_ui_access_os_ui_sys_decide_ok_core_typed 16 3 1 0 1 1 1 5000 125000 0 1 0 = false := by decide

end OsUiAccessSafety

#print axioms OsUiAccessSafety.aFxWrap_of_inFix61
#print axioms OsUiAccessSafety.inFix61_pin
#print axioms OsUiAccessSafety.aFxAndInt_inFix61
#print axioms OsUiAccessSafety.aFxWrap_aFxAndInt
#print axioms OsUiAccessSafety.w0
#print axioms OsUiAccessSafety.w1
#print axioms OsUiAccessSafety.w2
#print axioms OsUiAccessSafety.w3
#print axioms OsUiAccessSafety.w4
#print axioms OsUiAccessSafety.w5
#print axioms OsUiAccessSafety.w6
#print axioms OsUiAccessSafety.w7
#print axioms OsUiAccessSafety.w8
#print axioms OsUiAccessSafety.w14
#print axioms OsUiAccessSafety.w15
#print axioms OsUiAccessSafety.w16
#print axioms OsUiAccessSafety.w31
#print axioms OsUiAccessSafety.w32
#print axioms OsUiAccessSafety.w60
#print axioms OsUiAccessSafety.w63
#print axioms OsUiAccessSafety.w100
#print axioms OsUiAccessSafety.w128
#print axioms OsUiAccessSafety.w1000
#print axioms OsUiAccessSafety.w3000
#print axioms OsUiAccessSafety.w5000
#print axioms OsUiAccessSafety.w30000
#print axioms OsUiAccessSafety.w60000
#print axioms OsUiAccessSafety.w100000
#print axioms OsUiAccessSafety.w400000
#print axioms OsUiAccessSafety.w2000000
#print axioms OsUiAccessSafety.w33177600
#print axioms OsUiAccessSafety.wmax
#print axioms OsUiAccessSafety.wmax4
#print axioms OsUiAccessSafety.wmax30
#print axioms OsUiAccessSafety.ite_else_false_eq_true
#print axioms OsUiAccessSafety.ite_then_true_eq_true
#print axioms OsUiAccessSafety.ite_bool_eq_true
#print axioms OsUiAccessSafety.ite_bool_eq_false
#print axioms OsUiAccessSafety.ite_int_eq
#print axioms OsUiAccessSafety.dite_peel
#print axioms OsUiAccessSafety.flag_true
#print axioms OsUiAccessSafety.ts_true
#print axioms OsUiAccessSafety.U0_lifecycle_equiv_alienfs
#print axioms OsUiAccessSafety.U1_layer_confinement
#print axioms OsUiAccessSafety.act_dom_elim
#print axioms OsUiAccessSafety.complete_dom_elim
#print axioms OsUiAccessSafety.media_live_elim
#print axioms OsUiAccessSafety.derive_shape_elim
#print axioms OsUiAccessSafety.U2_commit_sound
#print axioms OsUiAccessSafety.U5_no_focus_steal
#print axioms OsUiAccessSafety.U6_gesture_fresh_bound
#print axioms OsUiAccessSafety.U7_activation_after_enable
#print axioms OsUiAccessSafety.U8_consent_admission
#print axioms OsUiAccessSafety.U10_indicator_before_data
#print axioms OsUiAccessSafety.U11_power_follows_indicator
#print axioms OsUiAccessSafety.U13_derive_monotonic_confined
#print axioms OsUiAccessSafety.U16_system_decision
#print axioms OsUiAccessSafety.U3_pointer_route
#print axioms OsUiAccessSafety.U4_key_route
#print axioms OsUiAccessSafety.U9_completion_bound
#print axioms OsUiAccessSafety.r16_malformed
#print axioms OsUiAccessSafety.r16_valid
#print axioms OsUiAccessSafety.U12_indicator_linger
#print axioms OsUiAccessSafety.U2b_commit_implies_alienfs_egress
#print axioms OsUiAccessSafety.r6_dom
#print axioms OsUiAccessSafety.r9_dom
#print axioms OsUiAccessSafety.r10_dom
#print axioms OsUiAccessSafety.r12_dom
#print axioms OsUiAccessSafety.r14_dom
#print axioms OsUiAccessSafety.r15_dom
#print axioms OsUiAccessSafety.r17_dom
#print axioms OsUiAccessSafety.r18_dom
#print axioms OsUiAccessSafety.r11_dom
#print axioms OsUiAccessSafety.U15_r6_deny
#print axioms OsUiAccessSafety.U15_r9_deny
#print axioms OsUiAccessSafety.U15_r10_deny
#print axioms OsUiAccessSafety.U15_r12_deny
#print axioms OsUiAccessSafety.U15_r14_deny
#print axioms OsUiAccessSafety.U15_r15_deny
#print axioms OsUiAccessSafety.U15_r17_deny
#print axioms OsUiAccessSafety.U15_r18_deny
#print axioms OsUiAccessSafety.U15_r11_deny
#print axioms OsUiAccessSafety.U15_r5_deny
#print axioms OsUiAccessSafety.U15_r7_deny
#print axioms OsUiAccessSafety.U15_r8_deny
#print axioms OsUiAccessSafety.U15_r13_deny
#print axioms OsUiAccessSafety.U15_r1_deny
#print axioms OsUiAccessSafety.U15_r2_deny
#print axioms OsUiAccessSafety.U15_r3_deny
#print axioms OsUiAccessSafety.U15_r4_deny
#print axioms OsUiAccessSafety.U14_quarantine_dominance
#print axioms OsUiAccessSafety.UW1a_commit_accepted
#print axioms OsUiAccessSafety.UW1b_commit_no_bit2_rejected
#print axioms OsUiAccessSafety.UW2a_owner_routing
#print axioms OsUiAccessSafety.UW2b_secure_mode_display
#print axioms OsUiAccessSafety.UW2c_unauthorized_dropped
#print axioms OsUiAccessSafety.UW3a_key_delivered
#print axioms OsUiAccessSafety.UW3b_label_dropped
#print axioms OsUiAccessSafety.UW3c_unauthorized_dropped
#print axioms OsUiAccessSafety.UW3d_lock_bootstrap_tcb
#print axioms OsUiAccessSafety.UW4a_pointer_at_enable
#print axioms OsUiAccessSafety.UW4b_press_before_enable
#print axioms OsUiAccessSafety.UW4c_entry_before_enable
#print axioms OsUiAccessSafety.UW4d_entry_after_press
#print axioms OsUiAccessSafety.UW4e_not_quiet
#print axioms OsUiAccessSafety.UW4f_press_held_too_long
#print axioms OsUiAccessSafety.UW5a_completion_mints
#print axioms OsUiAccessSafety.UW5b_generation_change_closes
#print axioms OsUiAccessSafety.UW5c_self_owner_rejected
#print axioms OsUiAccessSafety.UW5d_minting_rejected
#print axioms OsUiAccessSafety.UW6a_delivery_at_stall
#print axioms OsUiAccessSafety.UW6b_delivery_past_stall
#print axioms OsUiAccessSafety.UW6c_delivery_without_permit
#print axioms OsUiAccessSafety.UW7a_indicator_lingers
#print axioms OsUiAccessSafety.UW7b_indicator_off
#print axioms OsUiAccessSafety.UW8a_tab_derive_accepted
#print axioms OsUiAccessSafety.UW8b_tab_derive_mask_rejected
#print axioms OsUiAccessSafety.UW8c_trusted_derive_accepted
#print axioms OsUiAccessSafety.UW8d_trusted_derive_mask_rejected
#print axioms OsUiAccessSafety.UW9a_launch_grant_focus
#print axioms OsUiAccessSafety.UW9b_launch_grant_stale
#print axioms OsUiAccessSafety.UW10a_keyboard_authorized
#print axioms OsUiAccessSafety.UW10b_keyboard_unauthorized
#print axioms OsUiAccessSafety.UW11a_system_decision
#print axioms OsUiAccessSafety.UW11b_system_args_mismatch
