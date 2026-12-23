-- @alien-proof: extracted
/-
  OsBootAccessSafety: Lean 4 safety theorems B0..B22 of the AlienOS boot, package and keystore design
  (docs/ALIEN-OS-BOOT-PKG-KEYSTORE-DESIGN.md Section 3.3), every Appendix D witness tuple, and the root 6
  branch witness set, proved directly over the mechanically extracted decision roots OsBootAccessExtracted
  (generated from lib/os/boot_access.aln by build/alien-lean).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsBootAccessExtracted
open AlienPrelude

namespace OsBootAccessSafety

set_option linter.unusedSimpArgs false

open OsBootAccessExtracted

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

theorem aFxWrap_inFix61 (n : Int) : inFix61 (aFxWrap n) := by
  unfold aFxWrap aFxModVal aFxHalf inFix61
  dsimp only
  have h1 : 0 <= Int.emod n 2305843009213693952 := Int.emod_nonneg _ (by decide)
  have h2 : Int.emod n 2305843009213693952 < 2305843009213693952 := Int.emod_lt_of_pos _ (by decide)
  split <;> omega

theorem wrap_and (a b : Int) : aFxWrap (aFxAndInt a b) = aFxAndInt a b := by
  unfold aFxAndInt
  exact aFxWrap_of_inFix61 (aFxWrap_inFix61 _)

theorem wrap_add (a b : Int) : aFxWrap (aFxAddInt a b) = aFxAddInt a b := by
  unfold aFxAddInt
  exact aFxWrap_of_inFix61 (aFxWrap_inFix61 _)

theorem wrap_sub (a b : Int) : aFxWrap (aFxSubInt a b) = aFxSubInt a b := by
  unfold aFxSubInt
  exact aFxWrap_of_inFix61 (aFxWrap_inFix61 _)

theorem wrap_mul (a b : Int) : aFxWrap (aFxMulInt a b) = aFxMulInt a b := by
  unfold aFxMulInt
  exact aFxWrap_of_inFix61 (aFxWrap_inFix61 _)

theorem add_exact {a b : Int} (ha : inFix61 a) (hb : inFix61 b)
    (h1 : -1152921504606846976 <= a + b) (h2 : a + b <= 1152921504606846975) :
    aFxAddInt a b = a + b := by
  unfold aFxAddInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb]
  exact aFxWrap_of_inFix61 (And.intro h1 h2)

theorem sub_exact {a b : Int} (ha : inFix61 a) (hb : inFix61 b)
    (h1 : -1152921504606846976 <= a - b) (h2 : a - b <= 1152921504606846975) :
    aFxSubInt a b = a - b := by
  unfold aFxSubInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb]
  exact aFxWrap_of_inFix61 (And.intro h1 h2)

theorem mul_exact {a b : Int} (ha : inFix61 a) (hb : inFix61 b)
    (h1 : -1152921504606846976 <= a * b) (h2 : a * b <= 1152921504606846975) :
    aFxMulInt a b = a * b := by
  unfold aFxMulInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb]
  exact aFxWrap_of_inFix61 (And.intro h1 h2)

theorem dite_false_true {c : Prop} [Decidable c] {x : Bool} :
    ((if _h : c then x else false) = true) <-> (c /\ x = true) := by
  by_cases hc : c <;> simp [hc]

theorem dite_true_else {c : Prop} [Decidable c] {x : Bool} :
    ((if _h : c then true else x) = true) <-> (c \/ x = true) := by
  by_cases hc : c <;> simp [hc]

theorem wrap_0 : aFxWrap 0 = 0 := rfl
theorem wrap_1 : aFxWrap 1 = 1 := rfl
theorem wrap_2 : aFxWrap 2 = 2 := rfl
theorem wrap_3 : aFxWrap 3 = 3 := rfl
theorem wrap_4 : aFxWrap 4 = 4 := rfl
theorem wrap_5 : aFxWrap 5 = 5 := rfl
theorem wrap_6 : aFxWrap 6 = 6 := rfl
theorem wrap_7 : aFxWrap 7 = 7 := rfl
theorem wrap_8 : aFxWrap 8 = 8 := rfl
theorem wrap_9 : aFxWrap 9 = 9 := rfl
theorem wrap_10 : aFxWrap 10 = 10 := rfl
theorem wrap_15 : aFxWrap 15 = 15 := rfl
theorem wrap_16 : aFxWrap 16 = 16 := rfl
theorem wrap_31 : aFxWrap 31 = 31 := rfl
theorem wrap_32 : aFxWrap 32 = 32 := rfl
theorem wrap_63 : aFxWrap 63 = 63 := rfl
theorem wrap_127 : aFxWrap 127 = 127 := rfl
theorem wrap_1000 : aFxWrap 1000 = 1000 := rfl
theorem wrap_1024 : aFxWrap 1024 = 1024 := rfl
theorem wrap_4095 : aFxWrap 4095 = 4095 := rfl
theorem wrap_4096 : aFxWrap 4096 = 4096 := rfl
theorem wrap_65535 : aFxWrap 65535 = 65535 := rfl
theorem wrap_1048574 : aFxWrap 1048574 = 1048574 := rfl
theorem wrap_4294967295 : aFxWrap 4294967295 = 4294967295 := rfl
theorem wrap_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl


theorem B0_r1 (x : Int)
    (h0 : inFix61 x)
    (hbad : x < 1 \/ x > 4503599627370495) :
    os_boot_access_os_ba_valid_id_p_typed x = false := by
  revert hbad
  cases h : os_boot_access_os_ba_valid_id_p_typed x
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r2 (x : Int)
    (h0 : inFix61 x)
    (hbad : x < 0 \/ x > 4503599627370495) :
    os_boot_access_os_ba_valid_ctr_p_typed x = false := by
  revert hbad
  cases h : os_boot_access_os_ba_valid_ctr_p_typed x
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r3 (n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn
    rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver : Int)
    (h0 : inFix61 n_valid) (h1 : inFix61 thr) (h2 : inFix61 rotating) (h3 : inFix61 n_cur) (h4 : inFix61 thr_cur)
    (h5 : inFix61 rel_kind) (h6 : inFix61 want_kind) (h7 : inFix61 rel_epoch) (h8 : inFix61 eff_epoch)
    (h9 : inFix61 rel_svn) (h10 : inFix61 floor) (h11 : inFix61 max_svn) (h12 : inFix61 rel_class)
    (h13 : inFix61 dev_class) (h14 : inFix61 rel_tier) (h15 : inFix61 dev_tier) (h16 : inFix61 rel_min_s1)
    (h17 : inFix61 s1_ver)
    (hbad : n_valid < 0 \/ n_valid > 16 \/ thr < 0 \/ thr > 8 \/ rotating < 0 \/ rotating > 1 \/ n_cur < 0 \/
      n_cur > 16 \/ thr_cur < 0 \/ thr_cur > 8 \/ rel_kind < 1 \/ rel_kind > 2 \/ want_kind < 1 \/ want_kind > 2 \/
      rel_epoch < 1 \/ rel_epoch > 4294967295 \/ eff_epoch < 1 \/ eff_epoch > 4294967295 \/ rel_svn < 1 \/
      rel_svn > 4294967295 \/ floor < 0 \/ floor > 4294967295 \/ max_svn < 1 \/ max_svn > 4294967295 \/
      rel_class < 1 \/ rel_class > 4294967295 \/ dev_class < 1 \/ dev_class > 4294967295 \/ rel_tier < 0 \/
      rel_tier > 6 \/ dev_tier < 0 \/ dev_tier > 6 \/ rel_min_s1 < 0 \/ rel_min_s1 > 4294967295 \/ s1_ver < 0 \/
      s1_ver > 4294967295) :
    os_boot_access_os_ba_release_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn
      floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver = false := by
  revert hbad
  cases h : os_boot_access_os_ba_release_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch
      rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r4 (n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn
    rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema : Int)
    (h0 : inFix61 n_valid) (h1 : inFix61 thr) (h2 : inFix61 rotating) (h3 : inFix61 n_cur) (h4 : inFix61 thr_cur)
    (h5 : inFix61 rel_kind) (h6 : inFix61 want_kind) (h7 : inFix61 rel_epoch) (h8 : inFix61 eff_epoch)
    (h9 : inFix61 rel_svn) (h10 : inFix61 floor) (h11 : inFix61 max_svn) (h12 : inFix61 rel_class)
    (h13 : inFix61 dev_class) (h14 : inFix61 rel_tier) (h15 : inFix61 dev_tier) (h16 : inFix61 rel_min_s1)
    (h17 : inFix61 s1_ver) (h18 : inFix61 rel_seq) (h19 : inFix61 run_seq) (h20 : inFix61 run_svn)
    (h21 : inFix61 rel_schema) (h22 : inFix61 run_schema)
    (hbad : n_valid < 0 \/ n_valid > 16 \/ thr < 0 \/ thr > 8 \/ rotating < 0 \/ rotating > 1 \/ n_cur < 0 \/
      n_cur > 16 \/ thr_cur < 0 \/ thr_cur > 8 \/ rel_kind < 1 \/ rel_kind > 2 \/ want_kind < 1 \/ want_kind > 2 \/
      rel_epoch < 1 \/ rel_epoch > 4294967295 \/ eff_epoch < 1 \/ eff_epoch > 4294967295 \/ rel_svn < 1 \/
      rel_svn > 4294967295 \/ floor < 0 \/ floor > 4294967295 \/ max_svn < 1 \/ max_svn > 4294967295 \/
      rel_class < 1 \/ rel_class > 4294967295 \/ dev_class < 1 \/ dev_class > 4294967295 \/ rel_tier < 0 \/
      rel_tier > 6 \/ dev_tier < 0 \/ dev_tier > 6 \/ rel_min_s1 < 0 \/ rel_min_s1 > 4294967295 \/ s1_ver < 0 \/
      s1_ver > 4294967295 \/ rel_seq < 1 \/ rel_seq > 4503599627370495 \/ run_seq < 1 \/
      run_seq > 4503599627370495 \/ run_svn < 1 \/ run_svn > 4294967295 \/ rel_schema < 0 \/
      rel_schema > 4294967295 \/ run_schema < 0 \/ run_schema > 4294967295) :
    os_boot_access_os_ba_update_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn
      floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema
      run_schema = false := by
  revert hbad
  cases h : os_boot_access_os_ba_update_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch
      rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn
      rel_schema run_schema
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r5 (st tr ok : Int)
    (h0 : inFix61 st) (h1 : inFix61 tr) (h2 : inFix61 ok)
    (hbad : st < 0 \/ st > 3 \/ tr < 0 \/ tr > 7 \/ ok < 0 \/ ok > 1) :
    os_boot_access_os_ba_slot_bootable_typed st tr ok = false := by
  revert hbad
  cases h : os_boot_access_os_ba_slot_bootable_typed st tr ok
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r6 (force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b : Int)
    (h0 : inFix61 force_rec) (h1 : inFix61 active) (h2 : inFix61 st_a) (h3 : inFix61 tr_a) (h4 : inFix61 ok_a)
    (h5 : inFix61 st_b) (h6 : inFix61 tr_b) (h7 : inFix61 ok_b) (h8 : inFix61 rec_pref) (h9 : inFix61 rok_a)
    (h10 : inFix61 rok_b)
    (hbad : force_rec < 0 \/ force_rec > 1 \/ active < 0 \/ active > 1 \/ st_a < 0 \/ st_a > 3 \/ tr_a < 0 \/
      tr_a > 7 \/ ok_a < 0 \/ ok_a > 1 \/ st_b < 0 \/ st_b > 3 \/ tr_b < 0 \/ tr_b > 7 \/ ok_b < 0 \/ ok_b > 1 \/
      rec_pref < 0 \/ rec_pref > 1 \/ rok_a < 0 \/ rok_a > 1 \/ rok_b < 0 \/ rok_b > 1) :
    os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_slot_choice_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r7 (st tr ok : Int)
    (h0 : inFix61 st) (h1 : inFix61 tr) (h2 : inFix61 ok)
    (hbad : st < 0 \/ st > 3 \/ tr < 0 \/ tr > 7 \/ ok < 0 \/ ok > 1) :
    os_boot_access_os_ba_slot_mark_bad_typed st tr ok = false := by
  revert hbad
  cases h : os_boot_access_os_ba_slot_mark_bad_typed st tr ok
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r8 (st_run n_crit n_ready exits_since now ready_since settle_ms : Int)
    (h0 : inFix61 st_run) (h1 : inFix61 n_crit) (h2 : inFix61 n_ready) (h3 : inFix61 exits_since) (h4 : inFix61 now)
    (h5 : inFix61 ready_since) (h6 : inFix61 settle_ms)
    (hbad : st_run < 0 \/ st_run > 3 \/ n_crit < 1 \/ n_crit > 4096 \/ n_ready < 0 \/ n_ready > 4096 \/
      exits_since < 0 \/ exits_since > 65535 \/ now < 1 \/ now > 4503599627370495 \/ ready_since < 1 \/
      ready_since > 4503599627370495 \/ settle_ms < 0 \/ settle_ms > 4294967295) :
    os_boot_access_os_ba_confirm_ok_typed st_run n_crit n_ready exits_since now ready_since settle_ms = false := by
  revert hbad
  cases h : os_boot_access_os_ba_confirm_ok_typed st_run n_crit n_ready exits_since now ready_since settle_ms
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r9 (floor healthy writable run_svn max_svn : Int)
    (h0 : inFix61 floor) (h1 : inFix61 healthy) (h2 : inFix61 writable) (h3 : inFix61 run_svn)
    (h4 : inFix61 max_svn)
    (hbad : floor < 0 \/ floor > 4294967295 \/ healthy < 0 \/ healthy > 1 \/ writable < 0 \/ writable > 1 \/
      run_svn < 1 \/ run_svn > 4294967295 \/ max_svn < 1 \/ max_svn > 4294967295 \/ floor > max_svn \/
      run_svn > max_svn) :
    os_boot_access_os_ba_floor_next_typed floor healthy writable run_svn max_svn = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_floor_next_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r10 (n_old thr_old n_new thr_new new_epoch hw_epoch max_epoch new_class dev_class bind_ok pin_eq : Int)
    (h0 : inFix61 n_old) (h1 : inFix61 thr_old) (h2 : inFix61 n_new) (h3 : inFix61 thr_new) (h4 : inFix61 new_epoch)
    (h5 : inFix61 hw_epoch) (h6 : inFix61 max_epoch) (h7 : inFix61 new_class) (h8 : inFix61 dev_class)
    (h9 : inFix61 bind_ok) (h10 : inFix61 pin_eq)
    (hbad : n_old < 0 \/ n_old > 16 \/ thr_old < 0 \/ thr_old > 8 \/ n_new < 0 \/ n_new > 16 \/ thr_new < 0 \/
      thr_new > 8 \/ new_epoch < 1 \/ new_epoch > 4294967295 \/ hw_epoch < 1 \/ hw_epoch > 4294967295 \/
      max_epoch < 1 \/ max_epoch > 4294967295 \/ new_class < 1 \/ new_class > 4294967295 \/ dev_class < 1 \/
      dev_class > 4294967295 \/ bind_ok < 0 \/ bind_ok > 1 \/ pin_eq < 0 \/ pin_eq > 1) :
    os_boot_access_os_ba_rotate_ok_typed n_old thr_old n_new thr_new new_epoch hw_epoch max_epoch new_class dev_class bind_ok
      pin_eq = false := by
  revert hbad
  cases h : os_boot_access_os_ba_rotate_ok_typed n_old thr_old n_new thr_new new_epoch hw_epoch max_epoch new_class dev_class
      bind_ok pin_eq
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r11 (role req_kind req_ops req_types req_sinks req_meta req_max_cls ceil_kinds ceil_ops ceil_types
    ceil_sinks ceil_meta ceil_max_cls consent_ops consent_sinks granted_ops granted_sinks untrusted : Int)
    (h0 : inFix61 role) (h1 : inFix61 req_kind) (h2 : inFix61 req_ops) (h3 : inFix61 req_types)
    (h4 : inFix61 req_sinks) (h5 : inFix61 req_meta) (h6 : inFix61 req_max_cls) (h7 : inFix61 ceil_kinds)
    (h8 : inFix61 ceil_ops) (h9 : inFix61 ceil_types) (h10 : inFix61 ceil_sinks) (h11 : inFix61 ceil_meta)
    (h12 : inFix61 ceil_max_cls) (h13 : inFix61 consent_ops) (h14 : inFix61 consent_sinks)
    (h15 : inFix61 granted_ops) (h16 : inFix61 granted_sinks) (h17 : inFix61 untrusted)
    (hbad : role < 1 \/ role > 2 \/ req_kind < 0 \/ req_kind > 1 \/ req_ops < 0 \/ req_ops > 63 \/ req_types < 1 \/
      req_types > 4095 \/ req_sinks < 0 \/ req_sinks > 63 \/ req_meta < 0 \/ req_meta > 7 \/ req_max_cls < 0 \/
      req_max_cls > 3 \/ ceil_kinds < 0 \/ ceil_kinds > 3 \/ ceil_ops < 0 \/ ceil_ops > 63 \/ ceil_types < 0 \/
      ceil_types > 4095 \/ ceil_sinks < 0 \/ ceil_sinks > 63 \/ ceil_meta < 0 \/ ceil_meta > 7 \/
      ceil_max_cls < 0 \/ ceil_max_cls > 3 \/ consent_ops < 0 \/ consent_ops > 63 \/ consent_sinks < 0 \/
      consent_sinks > 63 \/ granted_ops < 0 \/ granted_ops > 63 \/ granted_sinks < 0 \/ granted_sinks > 63 \/
      untrusted < 0 \/ untrusted > 1) :
    os_boot_access_os_ba_fs_grant_ok_typed role req_kind req_ops req_types req_sinks req_meta req_max_cls ceil_kinds ceil_ops
      ceil_types ceil_sinks ceil_meta ceil_max_cls consent_ops consent_sinks granted_ops granted_sinks untrusted
      = false := by
  revert hbad
  cases h : os_boot_access_os_ba_fs_grant_ok_typed role req_kind req_ops req_types req_sinks req_meta req_max_cls ceil_kinds
      ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls consent_ops consent_sinks granted_ops granted_sinks
      untrusted
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r12 (req_ops req_sinks req_zones req_schemes req_tls req_kex req_pmin req_pmax req_conns req_redir
    req_req req_resp req_flow ceil_ops ceil_sinks ceil_zones ceil_schemes ceil_tls ceil_kex ceil_pmin ceil_pmax
    ceil_conns ceil_redir ceil_req ceil_resp ceil_flow ceil_meta str_ok exact_host consent_needed consented
    untrusted : Int)
    (h0 : inFix61 req_ops) (h1 : inFix61 req_sinks) (h2 : inFix61 req_zones) (h3 : inFix61 req_schemes)
    (h4 : inFix61 req_tls) (h5 : inFix61 req_kex) (h6 : inFix61 req_pmin) (h7 : inFix61 req_pmax)
    (h8 : inFix61 req_conns) (h9 : inFix61 req_redir) (h10 : inFix61 req_req) (h11 : inFix61 req_resp)
    (h12 : inFix61 req_flow) (h13 : inFix61 ceil_ops) (h14 : inFix61 ceil_sinks) (h15 : inFix61 ceil_zones)
    (h16 : inFix61 ceil_schemes) (h17 : inFix61 ceil_tls) (h18 : inFix61 ceil_kex) (h19 : inFix61 ceil_pmin)
    (h20 : inFix61 ceil_pmax) (h21 : inFix61 ceil_conns) (h22 : inFix61 ceil_redir) (h23 : inFix61 ceil_req)
    (h24 : inFix61 ceil_resp) (h25 : inFix61 ceil_flow) (h26 : inFix61 ceil_meta) (h27 : inFix61 str_ok)
    (h28 : inFix61 exact_host) (h29 : inFix61 consent_needed) (h30 : inFix61 consented) (h31 : inFix61 untrusted)
    (hbad : req_ops < 1 \/ req_ops > 3 \/ req_sinks < 16 \/ req_sinks > 16 \/ req_zones < 1 \/ req_zones > 7 \/
      req_schemes < 1 \/ req_schemes > 63 \/ req_tls < 0 \/ req_tls > 3 \/ req_kex < 0 \/ req_kex > 1 \/
      req_pmin < 1 \/ req_pmin > 65535 \/ req_pmax < 1 \/ req_pmax > 65535 \/ req_conns < 1 \/ req_conns > 65535 \/
      req_redir < 0 \/ req_redir > 5 \/ req_req < 0 \/ req_req > 4503599627370495 \/ req_resp < 0 \/
      req_resp > 4503599627370495 \/ req_flow < 0 \/ req_flow > 2 \/ ceil_ops < 1 \/ ceil_ops > 3 \/
      ceil_sinks < 16 \/ ceil_sinks > 16 \/ ceil_zones < 1 \/ ceil_zones > 7 \/ ceil_schemes < 1 \/
      ceil_schemes > 63 \/ ceil_tls < 0 \/ ceil_tls > 3 \/ ceil_kex < 0 \/ ceil_kex > 1 \/ ceil_pmin < 1 \/
      ceil_pmin > 65535 \/ ceil_pmax < 1 \/ ceil_pmax > 65535 \/ ceil_conns < 1 \/ ceil_conns > 65535 \/
      ceil_redir < 0 \/ ceil_redir > 5 \/ ceil_req < 0 \/ ceil_req > 4503599627370495 \/ ceil_resp < 0 \/
      ceil_resp > 4503599627370495 \/ ceil_flow < 0 \/ ceil_flow > 2 \/ ceil_meta < 0 \/ ceil_meta > 3 \/
      str_ok < 0 \/ str_ok > 1 \/ exact_host < 0 \/ exact_host > 1 \/ consent_needed < 0 \/ consent_needed > 1 \/
      consented < 0 \/ consented > 1 \/ untrusted < 0 \/ untrusted > 1) :
    os_boot_access_os_ba_net_grant_ok_typed req_ops req_sinks req_zones req_schemes req_tls req_kex req_pmin req_pmax req_conns
      req_redir req_req req_resp req_flow ceil_ops ceil_sinks ceil_zones ceil_schemes ceil_tls ceil_kex ceil_pmin
      ceil_pmax ceil_conns ceil_redir ceil_req ceil_resp ceil_flow ceil_meta str_ok exact_host consent_needed
      consented untrusted = false := by
  revert hbad
  cases h : os_boot_access_os_ba_net_grant_ok_typed req_ops req_sinks req_zones req_schemes req_tls req_kex req_pmin req_pmax
      req_conns req_redir req_req req_resp req_flow ceil_ops ceil_sinks ceil_zones ceil_schemes ceil_tls ceil_kex
      ceil_pmin ceil_pmax ceil_conns ceil_redir ceil_req ceil_resp ceil_flow ceil_meta str_ok exact_host
      consent_needed consented untrusted
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r13 (sig_pol n_store thr_store n_pub thr_pub has_row row_state row_class pin_present pub_present
    pub_equal rotation_ok app_svn app_floor max_app_svn min_os_svn os_svn tier_code tier_mask arch_bit entry_mask
    ceil_ok trust_class install_classes : Int)
    (h0 : inFix61 sig_pol) (h1 : inFix61 n_store) (h2 : inFix61 thr_store) (h3 : inFix61 n_pub)
    (h4 : inFix61 thr_pub) (h5 : inFix61 has_row) (h6 : inFix61 row_state) (h7 : inFix61 row_class)
    (h8 : inFix61 pin_present) (h9 : inFix61 pub_present) (h10 : inFix61 pub_equal) (h11 : inFix61 rotation_ok)
    (h12 : inFix61 app_svn) (h13 : inFix61 app_floor) (h14 : inFix61 max_app_svn) (h15 : inFix61 min_os_svn)
    (h16 : inFix61 os_svn) (h17 : inFix61 tier_code) (h18 : inFix61 tier_mask) (h19 : inFix61 arch_bit)
    (h20 : inFix61 entry_mask) (h21 : inFix61 ceil_ok) (h22 : inFix61 trust_class) (h23 : inFix61 install_classes)
    (hbad : sig_pol < 1 \/ sig_pol > 3 \/ n_store < 0 \/ n_store > 16 \/ thr_store < 0 \/ thr_store > 8 \/
      n_pub < 0 \/ n_pub > 16 \/ thr_pub < 0 \/ thr_pub > 8 \/ has_row < 0 \/ has_row > 1 \/ row_state < 0 \/
      row_state > 5 \/ row_class < 0 \/ row_class > 8 \/ pin_present < 0 \/ pin_present > 1 \/ pub_present < 0 \/
      pub_present > 1 \/ pub_equal < 0 \/ pub_equal > 1 \/ rotation_ok < 0 \/ rotation_ok > 1 \/ app_svn < 1 \/
      app_svn > 4294967295 \/ app_floor < 0 \/ app_floor > 4294967295 \/ max_app_svn < 1 \/
      max_app_svn > 4294967295 \/ min_os_svn < 0 \/ min_os_svn > 4294967295 \/ os_svn < 0 \/ os_svn > 4294967295 \/
      tier_code < 0 \/ tier_code > 6 \/ tier_mask < 0 \/ tier_mask > 127 \/ arch_bit < 1 \/ arch_bit > 16 \/
      entry_mask < 0 \/ entry_mask > 31 \/ ceil_ok < 0 \/ ceil_ok > 1 \/ trust_class < 2 \/ trust_class > 8 \/
      install_classes < 0 \/ install_classes > 15) :
    os_boot_access_os_ba_install_admit_core_typed sig_pol n_store thr_store n_pub thr_pub has_row row_state row_class pin_present
      pub_present pub_equal rotation_ok app_svn app_floor max_app_svn min_os_svn os_svn tier_code tier_mask arch_bit
      entry_mask ceil_ok trust_class install_classes = false := by
  revert hbad
  cases h : os_boot_access_os_ba_install_admit_core_typed sig_pol n_store thr_store n_pub thr_pub has_row row_state row_class
      pin_present pub_present pub_equal rotation_ok app_svn app_floor max_app_svn min_os_svn os_svn tier_code
      tier_mask arch_bit entry_mask ceil_ok trust_class install_classes
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r14 (digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso
    sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes : Int)
    (h0 : inFix61 digest_ok) (h1 : inFix61 cid_ok) (h2 : inFix61 signer_ok) (h3 : inFix61 reg_state)
    (h4 : inFix61 app_svn) (h5 : inFix61 app_floor) (h6 : inFix61 min_os_svn) (h7 : inFix61 os_svn)
    (h8 : inFix61 arch_bit) (h9 : inFix61 entry_mask) (h10 : inFix61 iso) (h11 : inFix61 sip_verified)
    (h12 : inFix61 quarantined) (h13 : inFix61 scope) (h14 : inFix61 lock_state) (h15 : inFix61 tier_code)
    (h16 : inFix61 tier_mask) (h17 : inFix61 trust_class) (h18 : inFix61 install_classes)
    (hbad : digest_ok < 0 \/ digest_ok > 1 \/ cid_ok < 0 \/ cid_ok > 1 \/ signer_ok < 0 \/ signer_ok > 1 \/
      reg_state < 0 \/ reg_state > 5 \/ app_svn < 1 \/ app_svn > 4294967295 \/ app_floor < 0 \/
      app_floor > 4294967295 \/ min_os_svn < 0 \/ min_os_svn > 4294967295 \/ os_svn < 0 \/ os_svn > 4294967295 \/
      arch_bit < 1 \/ arch_bit > 16 \/ entry_mask < 0 \/ entry_mask > 31 \/ iso < 0 \/ iso > 2 \/
      sip_verified < 0 \/ sip_verified > 1 \/ quarantined < 0 \/ quarantined > 1 \/ scope < 0 \/ scope > 1 \/
      lock_state < 0 \/ lock_state > 4 \/ tier_code < 0 \/ tier_code > 6 \/ tier_mask < 0 \/ tier_mask > 127 \/
      trust_class < 1 \/ trust_class > 8 \/ install_classes < 0 \/ install_classes > 15) :
    os_boot_access_os_ba_launch_ok_typed digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit
      entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes
      = false := by
  revert hbad
  cases h : os_boot_access_os_ba_launch_ok_typed digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit
      entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r15 (cand hwm : Int)
    (h0 : inFix61 cand) (h1 : inFix61 hwm)
    (hbad : cand < 0 \/ cand > 4503599627370495 \/ hwm < 63 \/ hwm > 1048574) :
    os_boot_access_os_ba_dom_alloc_ok_typed cand hwm = false := by
  revert hbad
  cases h : os_boot_access_os_ba_dom_alloc_ok_typed cand hwm
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r16 (state event act : Int)
    (h0 : inFix61 state) (h1 : inFix61 event) (h2 : inFix61 act)
    (hbad : state < 0 \/ state > 6 \/ event < 1 \/ event > 7 \/ act < 0 \/ act > 3) :
    os_boot_access_os_ba_svc_step_typed state event act = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_svc_step_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r17 (policy exit_kind crit trial n_after max_restarts : Int)
    (h0 : inFix61 policy) (h1 : inFix61 exit_kind) (h2 : inFix61 crit) (h3 : inFix61 trial) (h4 : inFix61 n_after)
    (h5 : inFix61 max_restarts)
    (hbad : policy < 0 \/ policy > 2 \/ exit_kind < 0 \/ exit_kind > 4 \/ crit < 0 \/ crit > 1 \/ trial < 0 \/
      trial > 1 \/ n_after < 1 \/ n_after > 65535 \/ max_restarts < 0 \/ max_restarts > 1000) :
    os_boot_access_os_ba_restart_action_typed policy exit_kind crit trial n_after max_restarts = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_restart_action_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r18 (n start now win : Int)
    (h0 : inFix61 n) (h1 : inFix61 start) (h2 : inFix61 now) (h3 : inFix61 win)
    (hbad : n < 0 \/ n > 65535 \/ start < 0 \/ start > 4503599627370495 \/ now < 1 \/ now > 4503599627370495 \/
      win < 1 \/ win > 4294967295 \/ start > now) :
    os_boot_access_os_ba_win_count_next_typed n start now win = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_win_count_next_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r19 (n start now win : Int)
    (h0 : inFix61 n) (h1 : inFix61 start) (h2 : inFix61 now) (h3 : inFix61 win)
    (hbad : n < 0 \/ n > 65535 \/ start < 0 \/ start > 4503599627370495 \/ now < 1 \/ now > 4503599627370495 \/
      win < 1 \/ win > 4294967295 \/ start > now) :
    os_boot_access_os_ba_win_start_next_typed n start now win = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_win_start_next_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r20 (attempt base cap : Int)
    (h0 : inFix61 attempt) (h1 : inFix61 base) (h2 : inFix61 cap)
    (hbad : attempt < 0 \/ attempt > 65535 \/ base < 1 \/ base > 4294967295 \/ cap < 1 \/ cap > 4294967295 \/
      base > cap) :
    os_boot_access_os_ba_backoff_ms_typed attempt base cap = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_backoff_ms_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r21 (key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot
    cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence : Int)
    (h0 : inFix61 key_class) (h1 : inFix61 lock_state) (h2 : inFix61 afu) (h3 : inFix61 auth_ok)
    (h4 : inFix61 caller_dom) (h5 : inFix61 key_owner) (h6 : inFix61 cap_active) (h7 : inFix61 anc_alive)
    (h8 : inFix61 cap_boot) (h9 : inFix61 live_boot) (h10 : inFix61 cap_owner) (h11 : inFix61 cap_gen)
    (h12 : inFix61 caller_gen) (h13 : inFix61 cap_slot_ep) (h14 : inFix61 live_slot_ep) (h15 : inFix61 cap_classes)
    (h16 : inFix61 cap_ops) (h17 : inFix61 req_op) (h18 : inFix61 presence)
    (hbad : key_class < 1 \/ key_class > 4 \/ lock_state < 0 \/ lock_state > 4 \/ afu < 0 \/ afu > 1 \/
      auth_ok < 0 \/ auth_ok > 1 \/ caller_dom < 1 \/ caller_dom > 4503599627370495 \/ key_owner < 0 \/
      key_owner > 4503599627370495 \/ cap_active < 0 \/ cap_active > 1 \/ anc_alive < 0 \/ anc_alive > 1 \/
      cap_boot < 1 \/ cap_boot > 4503599627370495 \/ live_boot < 1 \/ live_boot > 4503599627370495 \/
      cap_owner < 1 \/ cap_owner > 4503599627370495 \/ cap_gen < 1 \/ cap_gen > 4503599627370495 \/
      caller_gen < 1 \/ caller_gen > 4503599627370495 \/ cap_slot_ep < 1 \/ cap_slot_ep > 4503599627370495 \/
      live_slot_ep < 1 \/ live_slot_ep > 4503599627370495 \/ cap_classes < 0 \/ cap_classes > 7 \/ cap_ops < 0 \/
      cap_ops > 63 \/ req_op < 1 \/ req_op > 32 \/ presence < 0 \/ presence > 1) :
    os_boot_access_os_ba_ks_use_ok_typed key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot
      live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence = false := by
  revert hbad
  cases h : os_boot_access_os_ba_ks_use_ok_typed key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive
      cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence
  . intro _
    rfl
  . simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r22 (fails max_fails now last_fail base cap wipe : Int)
    (h0 : inFix61 fails) (h1 : inFix61 max_fails) (h2 : inFix61 now) (h3 : inFix61 last_fail) (h4 : inFix61 base)
    (h5 : inFix61 cap) (h6 : inFix61 wipe)
    (hbad : fails < 0 \/ fails > 4503599627370495 \/ max_fails < 1 \/ max_fails > 1024 \/ now < 1 \/
      now > 4503599627370495 \/ last_fail < 0 \/ last_fail > 4503599627370495 \/ base < 1 \/ base > 4294967295 \/
      cap < 1 \/ cap > 4294967295 \/ wipe < 0 \/ wipe > 1 \/ last_fail > now \/ (fails >= 1 /\ last_fail < 1) \/
      base > cap) :
    os_boot_access_os_ba_unlock_gate_typed fails max_fails now last_fail base cap wipe = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_unlock_gate_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


theorem B0_r23 (rec_gen cur_eq pend_eq hw_gen : Int)
    (h0 : inFix61 rec_gen) (h1 : inFix61 cur_eq) (h2 : inFix61 pend_eq) (h3 : inFix61 hw_gen)
    (hbad : rec_gen < 0 \/ rec_gen > 4503599627370495 \/ cur_eq < 0 \/ cur_eq > 1 \/ pend_eq < 0 \/ pend_eq > 1 \/
      hw_gen < 0 \/ hw_gen > 4503599627370495) :
    os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = -1 := by
  revert hbad
  unfold os_boot_access_os_ba_fresh_accept_typed
  split
  . intro _
    rfl
  . intro hbad
    exfalso
    revert hbad
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    intro hbad
    omega


-- ===========================================================================
-- Integer helper results lie in the 61-bit range
-- ===========================================================================

theorem tier_bit_cases (c : Int) :
    os_boot_access_os_ba_tier_bit_typed c = -1 \/ os_boot_access_os_ba_tier_bit_typed c = 1 \/ os_boot_access_os_ba_tier_bit_typed c = 2 \/
    os_boot_access_os_ba_tier_bit_typed c = 4 \/ os_boot_access_os_ba_tier_bit_typed c = 8 \/ os_boot_access_os_ba_tier_bit_typed c = 16 \/
    os_boot_access_os_ba_tier_bit_typed c = 32 \/ os_boot_access_os_ba_tier_bit_typed c = 64 := by
  unfold os_boot_access_os_ba_tier_bit_typed
  repeat (first | split | omega)

theorem wrap_tier (c : Int) : aFxWrap (os_boot_access_os_ba_tier_bit_typed c) = os_boot_access_os_ba_tier_bit_typed c := by
  apply aFxWrap_of_inFix61
  unfold inFix61
  rcases tier_bit_cases c with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem pow2_cases (a : Int) :
    os_boot_access_os_ba_pow2_capped_typed a = 1 \/ os_boot_access_os_ba_pow2_capped_typed a = 2 \/ os_boot_access_os_ba_pow2_capped_typed a = 4 \/
    os_boot_access_os_ba_pow2_capped_typed a = 8 \/ os_boot_access_os_ba_pow2_capped_typed a = 16 \/ os_boot_access_os_ba_pow2_capped_typed a = 32 \/
    os_boot_access_os_ba_pow2_capped_typed a = 64 \/ os_boot_access_os_ba_pow2_capped_typed a = 128 \/ os_boot_access_os_ba_pow2_capped_typed a = 256 \/
    os_boot_access_os_ba_pow2_capped_typed a = 512 \/ os_boot_access_os_ba_pow2_capped_typed a = 1024 := by
  unfold os_boot_access_os_ba_pow2_capped_typed
  repeat (first | split | omega)

theorem recovery_choice_cases (p a b : Int) :
    os_boot_access_os_ba_recovery_choice_typed p a b = 2 \/ os_boot_access_os_ba_recovery_choice_typed p a b = 3 \/
    os_boot_access_os_ba_recovery_choice_typed p a b = 4 := by
  unfold os_boot_access_os_ba_recovery_choice_typed
  repeat (first | split | omega)

theorem exit_state_cases (a : Int) :
    os_boot_access_os_ba_exit_state_typed a = 3 \/ os_boot_access_os_ba_exit_state_typed a = 0 \/ os_boot_access_os_ba_exit_state_typed a = 4 \/
    os_boot_access_os_ba_exit_state_typed a = 5 := by
  unfold os_boot_access_os_ba_exit_state_typed
  repeat (first | split | omega)


theorem pow2_spec {a : Int} (h : inFix61 a) :
    os_boot_access_os_ba_pow2_capped_typed a =
      if a >= 10 then 1024 else if a = 9 then 512 else if a = 8 then 256 else if a = 7 then 128 else
      if a = 6 then 64 else if a = 5 then 32 else if a = 4 then 16 else if a = 3 then 8 else
      if a = 2 then 4 else if a = 1 then 2 else 1 := by
  unfold os_boot_access_os_ba_pow2_capped_typed
  rw [aFxWrap_of_inFix61 h, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9, wrap_10]
  rfl

theorem pow2_ge10 {a : Int} (h : inFix61 a) (h10 : a >= 10) : os_boot_access_os_ba_pow2_capped_typed a = 1024 := by
  rw [pow2_spec h, ite_eq_left h10]

theorem pow2_fin_mono : forall i j : Fin 11, i.val <= j.val ->
    os_boot_access_os_ba_pow2_capped_typed (i.val : Int) <= os_boot_access_os_ba_pow2_capped_typed (j.val : Int) := by
  decide

theorem pow2_min10 {a : Int} (h : inFix61 a) :
    os_boot_access_os_ba_pow2_capped_typed a = os_boot_access_os_ba_pow2_capped_typed (if a >= 10 then 10 else a) := by
  split
  . rename_i h10
    rw [pow2_ge10 h h10]
    decide
  . rfl

theorem pow2_mono {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (h0 : 0 <= a) (hab : a <= b) :
    os_boot_access_os_ba_pow2_capped_typed a <= os_boot_access_os_ba_pow2_capped_typed b := by
  rw [pow2_min10 ha, pow2_min10 hb]
  generalize ea : (if a >= 10 then 10 else a) = a2
  generalize eb : (if b >= 10 then 10 else b) = b2
  have ha2 : 0 <= a2 /\ a2 <= 10 := by subst ea; split <;> omega
  have hb2 : 0 <= b2 /\ b2 <= 10 := by subst eb; split <;> omega
  have hle : a2 <= b2 := by subst ea; subst eb; split <;> split <;> omega
  have key := pow2_fin_mono (Fin.mk a2.toNat (by omega)) (Fin.mk b2.toNat (by omega)) (by simp only []; omega)
  simp only [] at key
  rw [Int.toNat_of_nonneg ha2.1, Int.toNat_of_nonneg hb2.1] at key
  exact key

theorem pow2_zero : os_boot_access_os_ba_pow2_capped_typed 0 = 1 := by decide

theorem pow2_bounds (a : Int) : 1 <= os_boot_access_os_ba_pow2_capped_typed a /\ os_boot_access_os_ba_pow2_capped_typed a <= 1024 := by
  rcases pow2_cases a with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> omega

theorem backoff_spec {attempt base cap : Int} (h0 : inFix61 attempt) (h1 : inFix61 base) (h2 : inFix61 cap)
    (hv : 0 <= attempt /\ attempt <= 65535 /\ 1 <= base /\ base <= cap /\ cap <= 4294967295) :
    os_boot_access_os_ba_backoff_ms_typed attempt base cap =
      if base * os_boot_access_os_ba_pow2_capped_typed attempt <= cap then base * os_boot_access_os_ba_pow2_capped_typed attempt else cap := by
  have hp := pow2_bounds attempt
  have hpf : inFix61 (os_boot_access_os_ba_pow2_capped_typed attempt) := by unfold inFix61; omega
  have hm1 : base * os_boot_access_os_ba_pow2_capped_typed attempt <= base * 1024 :=
    Int.mul_le_mul_of_nonneg_left hp.2 (by omega)
  have hm2 : base * 1 <= base * os_boot_access_os_ba_pow2_capped_typed attempt :=
    Int.mul_le_mul_of_nonneg_left hp.1 (by omega)
  have hmul : aFxMulInt base (os_boot_access_os_ba_pow2_capped_typed attempt) = base * os_boot_access_os_ba_pow2_capped_typed attempt :=
    mul_exact h1 hpf (by omega) (by omega)
  unfold os_boot_access_os_ba_backoff_ms_typed
  simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, wrap_0, wrap_1, wrap_65535,
    wrap_4294967295, hmul, dite_eq_ite]
  rw [ite_eq_right]
  . have hw : aFxWrap (base * os_boot_access_os_ba_pow2_capped_typed attempt) = base * os_boot_access_os_ba_pow2_capped_typed attempt :=
      aFxWrap_of_inFix61 (by unfold inFix61; omega)
    rw [hw]
  . simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

theorem B17_backoff (attempt base cap : Int) (h0 : inFix61 attempt) (h1 : inFix61 base) (h2 : inFix61 cap)
    (hv : 0 <= attempt /\ attempt <= 65535 /\ 1 <= base /\ base <= cap /\ cap <= 4294967295) :
    base <= os_boot_access_os_ba_backoff_ms_typed attempt base cap /\ os_boot_access_os_ba_backoff_ms_typed attempt base cap <= cap /\
    os_boot_access_os_ba_backoff_ms_typed 0 base cap = base /\
    (forall a2 : Int, inFix61 a2 -> attempt <= a2 -> a2 <= 65535 ->
       os_boot_access_os_ba_backoff_ms_typed attempt base cap <= os_boot_access_os_ba_backoff_ms_typed a2 base cap) := by
  have hp := pow2_bounds attempt
  have hm2 : base * 1 <= base * os_boot_access_os_ba_pow2_capped_typed attempt :=
    Int.mul_le_mul_of_nonneg_left hp.1 (by omega)
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [backoff_spec h0 h1 h2 hv]
    split <;> omega
  . rw [backoff_spec h0 h1 h2 hv]
    split <;> omega
  . have hz : inFix61 (0 : Int) := by unfold inFix61; omega
    rw [backoff_spec hz h1 h2 (by omega), pow2_zero]
    split <;> omega
  . intro a2 ha2 hle hle2
    have hmono := pow2_mono h0 ha2 hv.1 hle
    have hmm : base * os_boot_access_os_ba_pow2_capped_typed attempt <= base * os_boot_access_os_ba_pow2_capped_typed a2 :=
      Int.mul_le_mul_of_nonneg_left hmono (by omega)
    rw [backoff_spec h0 h1 h2 hv, backoff_spec ha2 h1 h2 (by omega)]
    split <;> split <;> omega

theorem backoff_neg_or_bounds (attempt base cap : Int) (h0 : inFix61 attempt) (h1 : inFix61 base)
    (h2 : inFix61 cap) :
    os_boot_access_os_ba_backoff_ms_typed attempt base cap = -1 \/
    ((0 <= attempt /\ attempt <= 65535 /\ 1 <= base /\ base <= cap /\ cap <= 4294967295) /\
     base <= os_boot_access_os_ba_backoff_ms_typed attempt base cap /\ os_boot_access_os_ba_backoff_ms_typed attempt base cap <= cap) := by
  by_cases hv : 0 <= attempt /\ attempt <= 65535 /\ 1 <= base /\ base <= cap /\ cap <= 4294967295
  . right
    have hb := B17_backoff attempt base cap h0 h1 h2 hv
    exact And.intro hv (And.intro hb.1 hb.2.1)
  . left
    unfold os_boot_access_os_ba_backoff_ms_typed
    rw [dite_eq_left]
    simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, wrap_0, wrap_1, wrap_65535,
      wrap_4294967295, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

theorem wrap_backoff (attempt base cap : Int) (h0 : inFix61 attempt) (h1 : inFix61 base) (h2 : inFix61 cap) :
    aFxWrap (os_boot_access_os_ba_backoff_ms_typed attempt base cap) = os_boot_access_os_ba_backoff_ms_typed attempt base cap := by
  apply aFxWrap_of_inFix61
  unfold inFix61
  rcases backoff_neg_or_bounds attempt base cap h0 h1 h2 with h | h
  . rw [h]; omega
  . omega


-- ===========================================================================
-- Root 24 (tier ladder)
-- ===========================================================================

theorem tier_bit_spec {c : Int} (h : inFix61 c) :
    os_boot_access_os_ba_tier_bit_typed c =
      if c = 0 then 1 else if c = 1 then 2 else if c = 2 then 4 else if c = 3 then 8 else
      if c = 4 then 16 else if c = 5 then 32 else if c = 6 then 64 else -1 := by
  unfold os_boot_access_os_ba_tier_bit_typed
  rw [aFxWrap_of_inFix61 h, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6]
  rfl

theorem B0_r24 (code : Int) (h0 : inFix61 code) (hbad : code < 0 \/ code > 6) :
    os_boot_access_os_ba_tier_bit_typed code = -1 := by
  have hs := tier_bit_spec h0
  generalize os_boot_access_os_ba_tier_bit_typed code = r at hs ⊢
  repeat' (split at hs)
  all_goals omega

theorem tier_fin_inj : forall i j : Fin 7,
    os_boot_access_os_ba_tier_bit_typed (i.val : Int) = os_boot_access_os_ba_tier_bit_typed (j.val : Int) -> i = j := by
  decide

theorem tier_fin_vals : forall i : Fin 7,
    os_boot_access_os_ba_tier_bit_typed (i.val : Int) = 1 \/ os_boot_access_os_ba_tier_bit_typed (i.val : Int) = 2 \/
    os_boot_access_os_ba_tier_bit_typed (i.val : Int) = 4 \/ os_boot_access_os_ba_tier_bit_typed (i.val : Int) = 8 \/
    os_boot_access_os_ba_tier_bit_typed (i.val : Int) = 16 \/ os_boot_access_os_ba_tier_bit_typed (i.val : Int) = 32 \/
    os_boot_access_os_ba_tier_bit_typed (i.val : Int) = 64 := by
  decide

theorem B21_tier_bit :
    (forall c : Int, 0 <= c -> c <= 6 ->
      os_boot_access_os_ba_tier_bit_typed c = 1 \/ os_boot_access_os_ba_tier_bit_typed c = 2 \/ os_boot_access_os_ba_tier_bit_typed c = 4 \/
      os_boot_access_os_ba_tier_bit_typed c = 8 \/ os_boot_access_os_ba_tier_bit_typed c = 16 \/ os_boot_access_os_ba_tier_bit_typed c = 32 \/
      os_boot_access_os_ba_tier_bit_typed c = 64) /\
    (forall c1 c2 : Int, 0 <= c1 -> c1 <= 6 -> 0 <= c2 -> c2 <= 6 ->
      os_boot_access_os_ba_tier_bit_typed c1 = os_boot_access_os_ba_tier_bit_typed c2 -> c1 = c2) /\
    (forall v : Int, (v = 1 \/ v = 2 \/ v = 4 \/ v = 8 \/ v = 16 \/ v = 32 \/ v = 64) ->
      exists c : Int, 0 <= c /\ c <= 6 /\ os_boot_access_os_ba_tier_bit_typed c = v) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro c hc0 hc6
    have key := tier_fin_vals (Fin.mk c.toNat (by omega))
    simp only [] at key
    rw [Int.toNat_of_nonneg hc0] at key
    exact key
  . intro c1 c2 h10 h16 h20 h26 heq
    have key := tier_fin_inj (Fin.mk c1.toNat (by omega)) (Fin.mk c2.toNat (by omega))
    simp only [] at key
    rw [Int.toNat_of_nonneg h10, Int.toNat_of_nonneg h20] at key
    have hf := key heq
    have hv := congrArg Fin.val hf
    simp only [] at hv
    omega
  . intro v hv
    rcases hv with h | h | h | h | h | h | h
    . exact Exists.intro 0 (And.intro (by omega) (And.intro (by omega) (by rw [h]; decide)))
    . exact Exists.intro 1 (And.intro (by omega) (And.intro (by omega) (by rw [h]; decide)))
    . exact Exists.intro 2 (And.intro (by omega) (And.intro (by omega) (by rw [h]; decide)))
    . exact Exists.intro 3 (And.intro (by omega) (And.intro (by omega) (by rw [h]; decide)))
    . exact Exists.intro 4 (And.intro (by omega) (And.intro (by omega) (by rw [h]; decide)))
    . exact Exists.intro 5 (And.intro (by omega) (And.intro (by omega) (by rw [h]; decide)))
    . exact Exists.intro 6 (And.intro (by omega) (And.intro (by omega) (by rw [h]; decide)))

-- ===========================================================================
-- Root 22 (unlock gate)
-- ===========================================================================

theorem inFix61_zero : inFix61 (0 : Int) := by
  unfold inFix61
  omega

theorem unlock_spec (fails max_fails now last_fail base cap wipe : Int)
    (h0 : inFix61 fails) (h1 : inFix61 max_fails) (h2 : inFix61 now) (h3 : inFix61 last_fail)
    (h4 : inFix61 base) (h5 : inFix61 cap) (h6 : inFix61 wipe)
    (hv : 0 <= fails /\ fails <= 4503599627370495 /\ 1 <= max_fails /\ max_fails <= 1024 /\ 1 <= now /\
      now <= 4503599627370495 /\ 0 <= last_fail /\ last_fail <= now /\ 1 <= base /\ base <= cap /\
      cap <= 4294967295 /\ 0 <= wipe /\ wipe <= 1 /\ (fails >= 1 -> last_fail >= 1)) :
    os_boot_access_os_ba_unlock_gate_typed fails max_fails now last_fail base cap wipe =
      if fails >= max_fails then (if wipe = 1 then 3 else 2)
      else if fails = 0 then 0
      else if now - last_fail >= os_boot_access_os_ba_backoff_ms_typed (fails - 1) base cap then 0 else 1 := by
  have hf1 : inFix61 (fails - 1) := by unfold inFix61 at *; omega
  have hsub1 : aFxSubInt fails 1 = fails - 1 := sub_exact h0 (by unfold inFix61; omega) (by omega) (by omega)
  have hsub2 : aFxSubInt now last_fail = now - last_fail := sub_exact h2 h3 (by omega) (by omega)
  have hwb2 := wrap_backoff (fails - 1) base cap hf1 h4 h5
  unfold os_boot_access_os_ba_unlock_gate_typed
  split
  . rename_i hc
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    omega
  . rw [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h6, wrap_0, wrap_1, wrap_sub, hsub1,
      hsub2, hwb2]
    rfl

theorem B19_unlock_gate (fails max_fails now last_fail base cap wipe : Int)
    (h0 : inFix61 fails) (h1 : inFix61 max_fails) (h2 : inFix61 now) (h3 : inFix61 last_fail)
    (h4 : inFix61 base) (h5 : inFix61 cap) (h6 : inFix61 wipe)
    (hv : 0 <= fails /\ fails <= 4503599627370495 /\ 1 <= max_fails /\ max_fails <= 1024 /\ 1 <= now /\
      now <= 4503599627370495 /\ 0 <= last_fail /\ last_fail <= now /\ 1 <= base /\ base <= cap /\
      cap <= 4294967295 /\ 0 <= wipe /\ wipe <= 1 /\ (fails >= 1 -> last_fail >= 1)) :
    (os_boot_access_os_ba_unlock_gate_typed fails max_fails now last_fail base cap wipe = 0 ->
      fails < max_fails /\ (fails >= 1 -> now - last_fail >= os_boot_access_os_ba_backoff_ms_typed (fails - 1) base cap)) /\
    (fails >= max_fails ->
      ((wipe = 1 /\ os_boot_access_os_ba_unlock_gate_typed fails max_fails now last_fail base cap wipe = 3) \/
       (wipe = 0 /\ os_boot_access_os_ba_unlock_gate_typed fails max_fails now last_fail base cap wipe = 2))) := by
  have hs := unlock_spec fails max_fails now last_fail base cap wipe h0 h1 h2 h3 h4 h5 h6 hv
  generalize os_boot_access_os_ba_unlock_gate_typed fails max_fails now last_fail base cap wipe = r at hs ⊢
  generalize os_boot_access_os_ba_backoff_ms_typed (fails - 1) base cap = bk at hs ⊢
  repeat' (split at hs)
  all_goals omega


-- ===========================================================================
-- Semantic theorems B1..B22
-- ===========================================================================


theorem B1_release_admission
    (n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class
     dev_class rel_tier dev_tier rel_min_s1 s1_ver : Int)
    (h1 : inFix61 n_valid) (h2 : inFix61 thr) (h3 : inFix61 rotating) (h4 : inFix61 n_cur) (h5 : inFix61 thr_cur)
    (h6 : inFix61 rel_kind) (h7 : inFix61 want_kind) (h8 : inFix61 rel_epoch) (h9 : inFix61 eff_epoch)
    (h10 : inFix61 rel_svn) (h11 : inFix61 floor) (h12 : inFix61 max_svn) (h13 : inFix61 rel_class)
    (h14 : inFix61 dev_class) (h15 : inFix61 rel_tier) (h16 : inFix61 dev_tier) (h17 : inFix61 rel_min_s1)
    (h18 : inFix61 s1_ver)
    (hok : os_boot_access_os_ba_release_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch
             eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver = true) :
    1 <= thr /\ thr <= n_valid /\
    ((rotating = 1 /\ 1 <= thr_cur /\ thr_cur <= n_cur) \/ (rotating = 0 /\ n_cur = 0 /\ thr_cur = 0)) /\
    rel_kind = want_kind /\ rel_epoch = eff_epoch /\ eff_epoch >= 1 /\ floor <= rel_svn /\ rel_svn <= max_svn /\
    rel_class = dev_class /\ rel_tier = dev_tier /\ rel_min_s1 <= s1_ver := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  omega

theorem B2_update_newer_and_schema
    (n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class
     dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema : Int)
    (h1 : inFix61 n_valid) (h2 : inFix61 thr) (h3 : inFix61 rotating) (h4 : inFix61 n_cur) (h5 : inFix61 thr_cur)
    (h6 : inFix61 rel_kind) (h7 : inFix61 want_kind) (h8 : inFix61 rel_epoch) (h9 : inFix61 eff_epoch)
    (h10 : inFix61 rel_svn) (h11 : inFix61 floor) (h12 : inFix61 max_svn) (h13 : inFix61 rel_class)
    (h14 : inFix61 dev_class) (h15 : inFix61 rel_tier) (h16 : inFix61 dev_tier) (h17 : inFix61 rel_min_s1)
    (h18 : inFix61 s1_ver) (h19 : inFix61 rel_seq) (h20 : inFix61 run_seq) (h21 : inFix61 run_svn)
    (h22 : inFix61 rel_schema) (h23 : inFix61 run_schema)
    (hok : os_boot_access_os_ba_update_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch
             eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver
             rel_seq run_seq run_svn rel_schema run_schema = true) :
    os_boot_access_os_ba_release_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch
      eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver = true /\
    run_seq < rel_seq /\ run_svn <= rel_svn /\ run_schema <= rel_schema /\
    (rel_schema > run_schema -> rel_svn > run_svn) := by
  simp only [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
      aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8,
      aFxWrap_of_inFix61 h9, aFxWrap_of_inFix61 h10, aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 h12,
      aFxWrap_of_inFix61 h13, aFxWrap_of_inFix61 h14, aFxWrap_of_inFix61 h15, aFxWrap_of_inFix61 h16,
      aFxWrap_of_inFix61 h17, aFxWrap_of_inFix61 h18, aFxWrap_of_inFix61 h19, aFxWrap_of_inFix61 h20,
      aFxWrap_of_inFix61 h21, aFxWrap_of_inFix61 h22, aFxWrap_of_inFix61 h23, os_boot_access_os_ba_valid_id_p_typed,
      os_boot_access_os_ba_valid_ctr_p_typed, os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed, os_boot_access_os_ba_net_row_dom_ok_typed,
      os_boot_access_os_ba_net_flag_dom_ok_typed, os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed, os_boot_access_os_ba_net_flow_shape_ok_typed,
      os_boot_access_os_ba_net_final_ok_typed, os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed, os_boot_access_os_ba_arch_ok_typed,
      os_boot_access_os_ba_image_ok_typed, os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed, os_boot_access_os_ba_install_admit_core_typed,
      os_boot_access_os_ba_launch_ok_typed, os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_ks_use_ok_typed,
      dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and, and_true,
      false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, wrap_tier, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9,
      wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  omega

theorem B3_choice_sound
    (force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b : Int)
    (h0 : inFix61 force_rec) (h1 : inFix61 active) (h2 : inFix61 st_a) (h3 : inFix61 tr_a) (h4 : inFix61 ok_a)
    (h5 : inFix61 st_b) (h6 : inFix61 tr_b) (h7 : inFix61 ok_b) (h8 : inFix61 rec_pref) (h9 : inFix61 rok_a)
    (h10 : inFix61 rok_b) :
    (os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 0 ->
      force_rec = 0 /\ os_boot_access_os_ba_slot_bootable_typed st_a tr_a ok_a = true) /\
    (os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 1 ->
      force_rec = 0 /\ os_boot_access_os_ba_slot_bootable_typed st_b tr_b ok_b = true) /\
    (os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 2 ->
      rok_a = 1) /\
    (os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 3 ->
      rok_b = 1) /\
    (os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 4 ->
      rok_a = 0 /\ rok_b = 0) := by
  generalize hr : os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = r
  unfold os_boot_access_os_ba_slot_choice_typed at hr
  repeat' (split at hr)
  all_goals (try unfold os_boot_access_os_ba_recovery_choice_typed at hr)
  repeat' (split at hr)
  all_goals ((try simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7,
      aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9, aFxWrap_of_inFix61 h10, os_boot_access_os_ba_valid_id_p_typed,
      os_boot_access_os_ba_valid_ctr_p_typed, os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed, os_boot_access_os_ba_net_row_dom_ok_typed,
      os_boot_access_os_ba_net_flag_dom_ok_typed, os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed, os_boot_access_os_ba_net_flow_shape_ok_typed,
      os_boot_access_os_ba_net_final_ok_typed, os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed, os_boot_access_os_ba_arch_ok_typed,
      os_boot_access_os_ba_image_ok_typed, os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed, os_boot_access_os_ba_install_admit_core_typed,
      os_boot_access_os_ba_launch_ok_typed, os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_ks_use_ok_typed,
      dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and, and_true,
      false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, wrap_tier, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9,
      wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *); omega)


theorem B5_active_preferred
    (force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b : Int)
    (h0 : inFix61 force_rec) (h1 : inFix61 active) (h2 : inFix61 st_a) (h3 : inFix61 tr_a) (h4 : inFix61 ok_a)
    (h5 : inFix61 st_b) (h6 : inFix61 tr_b) (h7 : inFix61 ok_b) (h8 : inFix61 rec_pref) (h9 : inFix61 rok_a)
    (h10 : inFix61 rok_b)
    (hv : 0 <= force_rec /\ force_rec <= 1 /\ 0 <= active /\ active <= 1 /\ 0 <= st_a /\ st_a <= 3 /\
      0 <= tr_a /\ tr_a <= 7 /\ 0 <= ok_a /\ ok_a <= 1 /\ 0 <= st_b /\ st_b <= 3 /\ 0 <= tr_b /\ tr_b <= 7 /\
      0 <= ok_b /\ ok_b <= 1 /\ 0 <= rec_pref /\ rec_pref <= 1 /\ 0 <= rok_a /\ rok_a <= 1 /\
      0 <= rok_b /\ rok_b <= 1)
    (hf : force_rec = 0) :
    (active = 0 -> os_boot_access_os_ba_slot_bootable_typed st_a tr_a ok_a = true ->
      os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 0) /\
    (active = 1 -> os_boot_access_os_ba_slot_bootable_typed st_b tr_b ok_b = true ->
      os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 1) := by
  generalize hr : os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = r
  unfold os_boot_access_os_ba_slot_choice_typed at hr
  repeat' (split at hr)
  all_goals (try unfold os_boot_access_os_ba_recovery_choice_typed at hr)
  repeat' (split at hr)
  all_goals ((try simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7,
      aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9, aFxWrap_of_inFix61 h10, os_boot_access_os_ba_valid_id_p_typed,
      os_boot_access_os_ba_valid_ctr_p_typed, os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed, os_boot_access_os_ba_net_row_dom_ok_typed,
      os_boot_access_os_ba_net_flag_dom_ok_typed, os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed, os_boot_access_os_ba_net_flow_shape_ok_typed,
      os_boot_access_os_ba_net_final_ok_typed, os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed, os_boot_access_os_ba_arch_ok_typed,
      os_boot_access_os_ba_image_ok_typed, os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed, os_boot_access_os_ba_install_admit_core_typed,
      os_boot_access_os_ba_launch_ok_typed, os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_ks_use_ok_typed,
      dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and, and_true,
      false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, wrap_tier, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9,
      wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *); omega)

theorem B6_fallback_complete
    (force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b : Int)
    (h0 : inFix61 force_rec) (h1 : inFix61 active) (h2 : inFix61 st_a) (h3 : inFix61 tr_a) (h4 : inFix61 ok_a)
    (h5 : inFix61 st_b) (h6 : inFix61 tr_b) (h7 : inFix61 ok_b) (h8 : inFix61 rec_pref) (h9 : inFix61 rok_a)
    (h10 : inFix61 rok_b)
    (hv : 0 <= force_rec /\ force_rec <= 1 /\ 0 <= active /\ active <= 1 /\ 0 <= st_a /\ st_a <= 3 /\
      0 <= tr_a /\ tr_a <= 7 /\ 0 <= ok_a /\ ok_a <= 1 /\ 0 <= st_b /\ st_b <= 3 /\ 0 <= tr_b /\ tr_b <= 7 /\
      0 <= ok_b /\ ok_b <= 1 /\ 0 <= rec_pref /\ rec_pref <= 1 /\ 0 <= rok_a /\ rok_a <= 1 /\
      0 <= rok_b /\ rok_b <= 1) :
    (force_rec = 0 -> active = 0 -> os_boot_access_os_ba_slot_bootable_typed st_a tr_a ok_a = false ->
      os_boot_access_os_ba_slot_bootable_typed st_b tr_b ok_b = true ->
      os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 1) /\
    (force_rec = 0 -> active = 1 -> os_boot_access_os_ba_slot_bootable_typed st_b tr_b ok_b = false ->
      os_boot_access_os_ba_slot_bootable_typed st_a tr_a ok_a = true ->
      os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 0) /\
    ((force_rec = 1 \/ (os_boot_access_os_ba_slot_bootable_typed st_a tr_a ok_a = false /\
        os_boot_access_os_ba_slot_bootable_typed st_b tr_b ok_b = false)) ->
      (rec_pref = 0 -> rok_a = 1 ->
        os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 2) /\
      (rec_pref = 0 -> rok_a = 0 -> rok_b = 1 ->
        os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 3) /\
      (rec_pref = 1 -> rok_b = 1 ->
        os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 3) /\
      (rec_pref = 1 -> rok_b = 0 -> rok_a = 1 ->
        os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 2) /\
      (rok_a = 0 -> rok_b = 0 ->
        os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = 4)) := by
  generalize hr : os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = r
  unfold os_boot_access_os_ba_slot_choice_typed at hr
  repeat' (split at hr)
  all_goals (try unfold os_boot_access_os_ba_recovery_choice_typed at hr)
  repeat' (split at hr)
  all_goals ((try simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7,
      aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9, aFxWrap_of_inFix61 h10, os_boot_access_os_ba_valid_id_p_typed,
      os_boot_access_os_ba_valid_ctr_p_typed, os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed, os_boot_access_os_ba_net_row_dom_ok_typed,
      os_boot_access_os_ba_net_flag_dom_ok_typed, os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed, os_boot_access_os_ba_net_flow_shape_ok_typed,
      os_boot_access_os_ba_net_final_ok_typed, os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed, os_boot_access_os_ba_arch_ok_typed,
      os_boot_access_os_ba_image_ok_typed, os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed, os_boot_access_os_ba_install_admit_core_typed,
      os_boot_access_os_ba_launch_ok_typed, os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_ks_use_ok_typed,
      dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and, and_true,
      false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, wrap_tier, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9,
      wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *); omega)

theorem B7_bad_only_failed_trial (st tr ok : Int) (h0 : inFix61 st) (h1 : inFix61 tr) (h2 : inFix61 ok) :
    (os_boot_access_os_ba_slot_mark_bad_typed st tr ok = true ->
      st = 1 /\ os_boot_access_os_ba_slot_bootable_typed st tr ok = false) /\
    (st = 2 -> os_boot_access_os_ba_slot_mark_bad_typed st tr ok = false) := by
  refine And.intro ?_ ?_
  . intro hok
    have hb : os_boot_access_os_ba_slot_bootable_typed st tr ok = false := by
      cases hb : os_boot_access_os_ba_slot_bootable_typed st tr ok
      . rfl
      . unfold os_boot_access_os_ba_slot_mark_bad_typed at hok
        rw [hb] at hok
        simp only [dite_false_true, Bool.not_true, Bool.false_eq_true, and_false] at hok
    refine And.intro ?_ hb
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    omega
  . intro hst
    cases h : os_boot_access_os_ba_slot_mark_bad_typed st tr ok
    . rfl
    . exfalso
      simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
          os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
          os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
          os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
          os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
          os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
          os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
          os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
          os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
          os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
          os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
          os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
          os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
          os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
          os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
          os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
          os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
          os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
          os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
          os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false,
          Bool.and_eq_false_iff, Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false,
          true_or, or_true, true_and, and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not,
          wrap_and, wrap_add, wrap_sub, wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4,
          wrap_5, wrap_6, wrap_7, wrap_8, wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127,
          wrap_1000, wrap_1024, wrap_4095, wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295,
          wrap_4503599627370495] at *
      omega

theorem B8_health (st_run n_crit n_ready exits_since now ready_since settle_ms : Int)
    (h0 : inFix61 st_run) (h1 : inFix61 n_crit) (h2 : inFix61 n_ready) (h3 : inFix61 exits_since)
    (h4 : inFix61 now) (h5 : inFix61 ready_since) (h6 : inFix61 settle_ms)
    (hok : os_boot_access_os_ba_confirm_ok_typed st_run n_crit n_ready exits_since now ready_since settle_ms = true) :
    n_crit >= 1 /\ n_ready = n_crit /\ exits_since = 0 /\ now - ready_since >= settle_ms := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  have hs := sub_exact h4 h5 (by omega) (by omega)
  omega

theorem B9_floor (floor healthy writable run_svn max_svn : Int)
    (h0 : inFix61 floor) (h1 : inFix61 healthy) (h2 : inFix61 writable) (h3 : inFix61 run_svn)
    (h4 : inFix61 max_svn)
    (hv : 0 <= floor /\ floor <= max_svn /\ 1 <= max_svn /\ max_svn <= 4294967295 /\ 1 <= run_svn /\
      run_svn <= max_svn /\ 0 <= healthy /\ healthy <= 1 /\ 0 <= writable /\ writable <= 1) :
    os_boot_access_os_ba_floor_next_typed floor healthy writable run_svn max_svn >= floor /\
    (os_boot_access_os_ba_floor_next_typed floor healthy writable run_svn max_svn > floor ->
      healthy = 1 /\ writable = 1 /\ os_boot_access_os_ba_floor_next_typed floor healthy writable run_svn max_svn = run_svn /\
      run_svn <= max_svn) := by
  generalize hr : os_boot_access_os_ba_floor_next_typed floor healthy writable run_svn max_svn = r
  unfold os_boot_access_os_ba_floor_next_typed at hr
  repeat' (split at hr)
  all_goals ((try simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed, os_boot_access_os_ba_slot_bootable_typed,
      os_boot_access_os_ba_recovery_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed, os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_rotate_ok_typed,
      os_boot_access_os_ba_fs_grant_ok_typed, os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed, os_boot_access_os_ba_net_limits_ok_typed,
      os_boot_access_os_ba_net_flow_coupled_ok_typed, os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed, os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed, os_boot_access_os_ba_launch_dom_ok_typed,
      os_boot_access_os_ba_launch_sem_ok_typed, os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_ks_use_ok_typed, dite_false_true,
      dite_true_else, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false',
      Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff, Bool.or_eq_false_iff, not_true_eq_false,
      not_false_eq_true, false_or, or_false, true_or, or_true, true_and, and_true, false_and, and_false,
      decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub, wrap_mul, wrap_tier, wrap_0,
      wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9, wrap_10, wrap_15, wrap_16,
      wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095, wrap_4096, wrap_65535,
      wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *); omega)

theorem inFix61_one : inFix61 (1 : Int) := by
  unfold inFix61
  omega

theorem B10_rotation (n_old thr_old n_new thr_new new_epoch hw_epoch max_epoch new_class dev_class bind_ok
     pin_eq : Int)
    (h0 : inFix61 n_old) (h1 : inFix61 thr_old) (h2 : inFix61 n_new) (h3 : inFix61 thr_new)
    (h4 : inFix61 new_epoch) (h5 : inFix61 hw_epoch) (h6 : inFix61 max_epoch) (h7 : inFix61 new_class)
    (h8 : inFix61 dev_class) (h9 : inFix61 bind_ok) (h10 : inFix61 pin_eq)
    (hok : os_boot_access_os_ba_rotate_ok_typed n_old thr_old n_new thr_new new_epoch hw_epoch max_epoch new_class dev_class
             bind_ok pin_eq = true) :
    1 <= thr_old /\ thr_old <= n_old /\ 1 <= thr_new /\ thr_new <= n_new /\ new_epoch = hw_epoch + 1 /\
    new_epoch <= max_epoch /\ new_class = dev_class /\ bind_ok = 1 /\ pin_eq = 1 := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  have hs := add_exact h5 inFix61_one (by omega) (by omega)
  omega


theorem and_small {a b : Int} (ha0 : 0 <= a) (ha1 : a <= 1152921504606846975)
    (hb0 : 0 <= b) (hb1 : b <= 1152921504606846975) :
    aFxAndInt a b = Int.ofNat (a.toNat &&& b.toNat) := by
  unfold aFxAndInt aFxWrap aFxModVal aFxHalf
  dsimp only
  have hma : Int.emod a 2305843009213693952 = a := Int.emod_eq_of_lt ha0 (by omega)
  have hmb : Int.emod b 2305843009213693952 = b := Int.emod_eq_of_lt hb0 (by omega)
  rw [hma, hmb]
  have hle : (a.toNat &&& b.toNat) <= a.toNat := Nat.and_le_left
  have hle_i : Int.ofNat (a.toNat &&& b.toNat) <= Int.ofNat a.toNat := Int.ofNat_le.mpr hle
  have hat : Int.ofNat a.toNat = a := Int.toNat_of_nonneg ha0
  have hlt : Int.ofNat (a.toNat &&& b.toNat) < 1152921504606846976 := by omega
  have hge : 0 <= Int.ofNat (a.toNat &&& b.toNat) := Int.natCast_nonneg _
  have hm : Int.emod (Int.ofNat (a.toNat &&& b.toNat)) 2305843009213693952 =
      Int.ofNat (a.toNat &&& b.toNat) := Int.emod_eq_of_lt hge (by omega)
  rw [hm]
  split
  . omega
  . rfl

/-- Bitwise subset transitivity over 6-bit masks: `r` inside `c` and `c` disjoint from `m` make `r` disjoint
  from `m`. -/
theorem and_sub_zero {r c m : Int} (hr0 : 0 <= r) (hr1 : r <= 63) (hc0 : 0 <= c) (hc1 : c <= 63)
    (hm0 : 0 <= m) (hm1 : m <= 63) (h1 : aFxAndInt r c = r) (h2 : aFxAndInt c m = 0) : aFxAndInt r m = 0 := by
  rw [and_small hr0 (by omega) hc0 (by omega), Int.ofNat_eq_natCast] at h1
  rw [and_small hc0 (by omega) hm0 (by omega), Int.ofNat_eq_natCast] at h2
  rw [and_small hr0 (by omega) hm0 (by omega), Int.ofNat_eq_natCast]
  have e1 : r.toNat &&& c.toNat = r.toNat := by omega
  have e2 : c.toNat &&& m.toNat = 0 := by omega
  have e3 : r.toNat &&& m.toNat = 0 := by
    rw [<- e1, Nat.and_assoc, e2, Nat.and_zero]
  omega

theorem B11_fs_grant (role req_kind req_ops req_types req_sinks req_meta req_max_cls ceil_kinds ceil_ops
     ceil_types ceil_sinks ceil_meta ceil_max_cls consent_ops consent_sinks granted_ops granted_sinks
     untrusted : Int)
    (h0 : inFix61 role) (h1 : inFix61 req_kind) (h2 : inFix61 req_ops) (h3 : inFix61 req_types)
    (h4 : inFix61 req_sinks) (h5 : inFix61 req_meta) (h6 : inFix61 req_max_cls) (h7 : inFix61 ceil_kinds)
    (h8 : inFix61 ceil_ops) (h9 : inFix61 ceil_types) (h10 : inFix61 ceil_sinks) (h11 : inFix61 ceil_meta)
    (h12 : inFix61 ceil_max_cls) (h13 : inFix61 consent_ops) (h14 : inFix61 consent_sinks)
    (h15 : inFix61 granted_ops) (h16 : inFix61 granted_sinks) (h17 : inFix61 untrusted)
    (hok : os_boot_access_os_ba_fs_grant_ok_typed role req_kind req_ops req_types req_sinks req_meta req_max_cls ceil_kinds
             ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls consent_ops consent_sinks granted_ops
             granted_sinks untrusted = true) :
    ((req_kind = 0 /\ aFxAndInt ceil_kinds 1 = 1) \/ (req_kind = 1 /\ aFxAndInt ceil_kinds 2 = 2)) /\
    aFxAndInt req_ops ceil_ops = req_ops /\ aFxAndInt req_types ceil_types = req_types /\
    aFxAndInt req_sinks ceil_sinks = req_sinks /\ aFxAndInt req_meta ceil_meta = req_meta /\
    req_max_cls <= ceil_max_cls /\ aFxAndInt req_meta 4 = 0 /\
    (aFxAndInt req_meta 1 = 1 -> role = 1) /\
    aFxAndInt (aFxAndInt req_ops consent_ops) granted_ops = aFxAndInt req_ops consent_ops /\
    aFxAndInt (aFxAndInt req_sinks consent_sinks) granted_sinks = aFxAndInt req_sinks consent_sinks /\
    (untrusted = 1 ->
      role = 2 /\ req_meta = 0 /\ aFxAndInt req_sinks 48 = 0 /\ aFxAndInt req_ops 14 = 0) := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  omega

theorem B12_net_grant (req_ops req_sinks req_zones req_schemes req_tls req_kex req_pmin req_pmax req_conns
     req_redir req_req req_resp req_flow ceil_ops ceil_sinks ceil_zones ceil_schemes ceil_tls ceil_kex ceil_pmin
     ceil_pmax ceil_conns ceil_redir ceil_req ceil_resp ceil_flow ceil_meta str_ok exact_host consent_needed
     consented untrusted : Int)
    (h0 : inFix61 req_ops) (h1 : inFix61 req_sinks) (h2 : inFix61 req_zones) (h3 : inFix61 req_schemes)
    (h4 : inFix61 req_tls) (h5 : inFix61 req_kex) (h6 : inFix61 req_pmin) (h7 : inFix61 req_pmax)
    (h8 : inFix61 req_conns) (h9 : inFix61 req_redir) (h10 : inFix61 req_req) (h11 : inFix61 req_resp)
    (h12 : inFix61 req_flow) (h13 : inFix61 ceil_ops) (h14 : inFix61 ceil_sinks) (h15 : inFix61 ceil_zones)
    (h16 : inFix61 ceil_schemes) (h17 : inFix61 ceil_tls) (h18 : inFix61 ceil_kex) (h19 : inFix61 ceil_pmin)
    (h20 : inFix61 ceil_pmax) (h21 : inFix61 ceil_conns) (h22 : inFix61 ceil_redir) (h23 : inFix61 ceil_req)
    (h24 : inFix61 ceil_resp) (h25 : inFix61 ceil_flow) (h26 : inFix61 ceil_meta) (h27 : inFix61 str_ok)
    (h28 : inFix61 exact_host) (h29 : inFix61 consent_needed) (h30 : inFix61 consented) (h31 : inFix61 untrusted)
    (hok : os_boot_access_os_ba_net_grant_ok_typed req_ops req_sinks req_zones req_schemes req_tls req_kex req_pmin req_pmax
             req_conns req_redir req_req req_resp req_flow ceil_ops ceil_sinks ceil_zones ceil_schemes ceil_tls
             ceil_kex ceil_pmin ceil_pmax ceil_conns ceil_redir ceil_req ceil_resp ceil_flow ceil_meta str_ok
             exact_host consent_needed consented untrusted = true) :
    (aFxAndInt req_ops ceil_ops = req_ops /\ aFxAndInt req_zones ceil_zones = req_zones /\
     aFxAndInt req_schemes ceil_schemes = req_schemes /\ req_sinks = 16 /\ ceil_sinks = 16 /\
     ceil_pmin <= req_pmin /\ req_pmin <= req_pmax /\ req_pmax <= ceil_pmax /\ req_conns <= ceil_conns /\
     req_redir <= ceil_redir /\ req_req <= ceil_req /\ req_resp <= ceil_resp) /\
    (aFxAndInt ceil_zones 1 = 0 /\ aFxAndInt ceil_schemes 6 = 0 /\
     (ceil_tls = 0 -> aFxAndInt ceil_schemes 7 = 0 /\ aFxAndInt ceil_zones 4 = 0 /\ ceil_kex = 0) /\
     (ceil_tls >= 1 -> aFxAndInt ceil_schemes 56 = 0) /\
     (ceil_flow = 0 <-> aFxAndInt ceil_ops 2 = 0) /\
     (aFxAndInt ceil_ops 2 = 2 -> ceil_schemes = 1 /\ ceil_redir = 0 /\ ceil_zones = 4)) /\
    (1 <= req_schemes /\ req_schemes <= 63 /\ 0 <= req_tls /\ req_tls <= 3 /\
     (req_tls = 0 -> aFxAndInt req_schemes 7 = 0) /\ (req_tls >= 1 -> aFxAndInt req_schemes 56 = 0) /\
     (aFxAndInt req_schemes 56 = 0 \/ aFxAndInt req_zones 4 = 0)) /\
    (req_tls = ceil_tls /\ req_kex = ceil_kex /\ req_flow = ceil_flow /\ str_ok = 1) /\
    ((req_flow = 0 <-> aFxAndInt req_ops 2 = 0) /\
     (aFxAndInt req_ops 2 = 2 -> req_schemes = 1 /\ req_redir = 0 /\ req_zones = 4)) /\
    exact_host = 1 /\ aFxAndInt ceil_meta 1 = 1 /\ (consent_needed = 1 -> consented = 1) /\
    (untrusted = 1 -> req_ops = 1 /\ req_zones = 4 /\ req_sinks = 16 /\ req_tls >= 1) := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  have t1 : aFxAndInt req_schemes 7 = 0 \/ Not (ceil_tls = 0) := by
    by_cases ht : ceil_tls = 0
    . exact Or.inl (and_sub_zero (c := ceil_schemes) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    . exact Or.inr ht
  have t2 : aFxAndInt req_schemes 56 = 0 \/ ceil_tls < 1 := by
    by_cases ht : ceil_tls >= 1
    . exact Or.inl (and_sub_zero (c := ceil_schemes) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    . exact Or.inr (by omega)
  have t3 : aFxAndInt req_zones 4 = 0 \/ Not (ceil_tls = 0) := by
    by_cases ht : ceil_tls = 0
    . exact Or.inl (and_sub_zero (c := ceil_zones) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    . exact Or.inr ht
  omega

theorem B13_install_policy (sig_pol n_store thr_store n_pub thr_pub has_row row_state row_class pin_present
     pub_present pub_equal rotation_ok app_svn app_floor max_app_svn min_os_svn os_svn tier_code tier_mask
     arch_bit entry_mask ceil_ok trust_class install_classes : Int)
    (h0 : inFix61 sig_pol) (h1 : inFix61 n_store) (h2 : inFix61 thr_store) (h3 : inFix61 n_pub)
    (h4 : inFix61 thr_pub) (h5 : inFix61 has_row) (h6 : inFix61 row_state) (h7 : inFix61 row_class)
    (h8 : inFix61 pin_present) (h9 : inFix61 pub_present) (h10 : inFix61 pub_equal) (h11 : inFix61 rotation_ok)
    (h12 : inFix61 app_svn) (h13 : inFix61 app_floor) (h14 : inFix61 max_app_svn) (h15 : inFix61 min_os_svn)
    (h16 : inFix61 os_svn) (h17 : inFix61 tier_code) (h18 : inFix61 tier_mask) (h19 : inFix61 arch_bit)
    (h20 : inFix61 entry_mask) (h21 : inFix61 ceil_ok) (h22 : inFix61 trust_class)
    (h23 : inFix61 install_classes)
    (hok : os_boot_access_os_ba_install_admit_core_typed sig_pol n_store thr_store n_pub thr_pub has_row row_state row_class
             pin_present pub_present pub_equal rotation_ok app_svn app_floor max_app_svn min_os_svn os_svn
             tier_code tier_mask arch_bit entry_mask ceil_ok trust_class install_classes = true) :
    (sig_pol = 1 \/ sig_pol = 3) /\ 1 <= thr_store /\ thr_store <= n_store /\
    (aFxAndInt sig_pol 2 = 2 -> 1 <= thr_pub /\ thr_pub <= n_pub) /\
    (trust_class = 2 \/ trust_class = 8) /\ aFxAndInt trust_class install_classes = trust_class /\
    (has_row = 1 ->
      (row_state = 2 \/ row_state = 5) /\ row_class = trust_class /\
      (pin_present = 1 -> pub_present = 1 /\ (pub_equal = 1 \/ rotation_ok = 1)) /\ app_floor <= app_svn) := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  omega

theorem B14_launch (digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit
     entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class
     install_classes : Int)
    (h0 : inFix61 digest_ok) (h1 : inFix61 cid_ok) (h2 : inFix61 signer_ok) (h3 : inFix61 reg_state)
    (h4 : inFix61 app_svn) (h5 : inFix61 app_floor) (h6 : inFix61 min_os_svn) (h7 : inFix61 os_svn)
    (h8 : inFix61 arch_bit) (h9 : inFix61 entry_mask) (h10 : inFix61 iso) (h11 : inFix61 sip_verified)
    (h12 : inFix61 quarantined) (h13 : inFix61 scope) (h14 : inFix61 lock_state) (h15 : inFix61 tier_code)
    (h16 : inFix61 tier_mask) (h17 : inFix61 trust_class) (h18 : inFix61 install_classes)
    (hok : os_boot_access_os_ba_launch_ok_typed digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn
             arch_bit entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class
             install_classes = true) :
    digest_ok = 1 /\ cid_ok = 1 /\ signer_ok = 1 /\ reg_state = 2 /\ app_floor <= app_svn /\
    min_os_svn <= os_svn /\ quarantined = 0 /\ (iso = 2 -> sip_verified = 1) /\ (scope = 1 -> lock_state = 1) /\
    os_boot_access_os_ba_tier_bit_typed tier_code > 0 /\ Not (aFxAndInt tier_mask (os_boot_access_os_ba_tier_bit_typed tier_code) = 0) /\
    (arch_bit = 1 \/ arch_bit = 2 \/ arch_bit = 4 \/ arch_bit = 8 \/ arch_bit = 16) /\
    aFxAndInt arch_bit entry_mask = arch_bit /\
    (Not (trust_class = 1) -> aFxAndInt trust_class install_classes = trust_class) := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  simp only [wrap_tier] at hok
  omega

theorem B18_keystore_gate (key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot
     live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence : Int)
    (h0 : inFix61 key_class) (h1 : inFix61 lock_state) (h2 : inFix61 afu) (h3 : inFix61 auth_ok)
    (h4 : inFix61 caller_dom) (h5 : inFix61 key_owner) (h6 : inFix61 cap_active) (h7 : inFix61 anc_alive)
    (h8 : inFix61 cap_boot) (h9 : inFix61 live_boot) (h10 : inFix61 cap_owner) (h11 : inFix61 cap_gen)
    (h12 : inFix61 caller_gen) (h13 : inFix61 cap_slot_ep) (h14 : inFix61 live_slot_ep)
    (h15 : inFix61 cap_classes) (h16 : inFix61 cap_ops) (h17 : inFix61 req_op) (h18 : inFix61 presence)
    (hok : os_boot_access_os_ba_ks_use_ok_typed key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive
             cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op
             presence = true) :
    cap_active = 1 /\ anc_alive = 1 /\ auth_ok = 1 /\ cap_boot = live_boot /\ cap_owner = caller_dom /\
    cap_gen = caller_gen /\ cap_slot_ep = live_slot_ep /\
    (key_class = 1 \/ key_class = 2 \/ key_class = 4) /\ aFxAndInt key_class cap_classes = key_class /\
    (req_op = 1 \/ req_op = 2 \/ req_op = 4 \/ req_op = 8 \/ req_op = 16 \/ req_op = 32) /\
    aFxAndInt req_op cap_ops = req_op /\ (key_class = 2 -> afu = 1) /\ (key_class = 4 -> lock_state = 1) /\
    (key_owner = caller_dom \/ (key_owner = 0 /\ (caller_dom = 1 \/ caller_dom = 2))) /\
    ((req_op = 8 \/ req_op = 16) -> (caller_dom = 1 \/ caller_dom = 2)) /\
    (req_op = 32 -> caller_dom = 1 /\ presence = 1) := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  omega

theorem B20_freshness (rec_gen cur_eq pend_eq hw_gen : Int)
    (h0 : inFix61 rec_gen) (h1 : inFix61 cur_eq) (h2 : inFix61 pend_eq) (h3 : inFix61 hw_gen) :
    (os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = 0 -> rec_gen = hw_gen /\ cur_eq = 1) /\
    (os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = 1 ->
      hw_gen < 4503599627370495 /\ rec_gen = hw_gen + 1 /\ pend_eq = 1) /\
    (rec_gen < hw_gen -> os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = -1) /\
    (rec_gen = hw_gen -> cur_eq = 0 -> os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = -1) /\
    (rec_gen = hw_gen + 1 -> pend_eq = 0 -> os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = -1) /\
    (rec_gen >= hw_gen + 2 -> os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = -1) := by
  generalize hr : os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = r
  unfold os_boot_access_os_ba_fresh_accept_typed at hr
  split at hr
  . omega
  . rename_i hc
    simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
        os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
        os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
        os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
        os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
        os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
        os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
        os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
        os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
        os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
        os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
        os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
        os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
        os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
        os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
        os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
        os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
        os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
        os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
        os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
        and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
        wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
        wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
        wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
    have hs := add_exact h3 inFix61_one (by omega) (by omega)
    repeat' (split at hr)
    all_goals ((try simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed, os_boot_access_os_ba_release_admit_core_typed,
      os_boot_access_os_ba_update_admit_core_typed, os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_mark_bad_typed, os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed, os_boot_access_os_ba_net_mask_ok_typed,
      os_boot_access_os_ba_net_ceil_shape_ok_typed, os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed, os_boot_access_os_ba_net_grant_ok_typed,
      os_boot_access_os_ba_tier_in_mask_typed, os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed, os_boot_access_os_ba_install_dom_ok_typed,
      os_boot_access_os_ba_install_sem_ok_typed, os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed, os_boot_access_os_ba_dom_alloc_ok_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_ks_use_ok_typed, dite_false_true, dite_true_else, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false,
      true_or, or_true, true_and, and_true, false_and, and_false, decide_eq_true_eq,
      decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub, wrap_mul, wrap_tier, wrap_0, wrap_1, wrap_2,
      wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32,
      wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095, wrap_4096, wrap_65535, wrap_1048574,
      wrap_4294967295, wrap_4503599627370495] at *); omega)


-- ===========================================================================
-- Threaded sequence models: B15 (app ids), B4 (tries), B22 (Stage 1 loop), B16 (restart windows)
-- ===========================================================================

theorem inFix61_of_range {x : Int} (h0 : -1152921504606846976 <= x) (h1 : x <= 1152921504606846975) :
    inFix61 x := And.intro h0 h1

theorem dom_alloc_elim {cand hwm : Int} (h0 : inFix61 cand) (h1 : inFix61 hwm)
    (hok : os_boot_access_os_ba_dom_alloc_ok_typed cand hwm = true) :
    63 <= hwm /\ hwm <= 1048574 /\ cand = hwm + 1 := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  have hs := add_exact h1 inFix61_one (by omega) (by omega)
  omega

/-- One allocation attempt of the threaded model: an accepted candidate becomes the high-water mark and is
  prepended to the accepted list (newest first). -/
def allocStep (st : Int × List Int) (cand : Int) : Int × List Int :=
  if os_boot_access_os_ba_dom_alloc_ok_typed cand st.1 = true then (cand, cand :: st.2) else st

/-- Invariant of the allocation model. -/
def AllocInv (st : Int × List Int) : Prop :=
  63 <= st.1 /\ st.1 <= 1048575 /\ List.Pairwise (fun a b => a > b) st.2 /\
  (forall x, x ∈ st.2 -> 64 <= x /\ x <= st.1)

theorem alloc_step_inv (st : Int × List Int) (cand : Int) (hc : inFix61 cand) (hi : AllocInv st) :
    AllocInv (allocStep st cand) := by
  obtain ⟨hwm, acc⟩ := st
  unfold AllocInv at hi
  simp only [] at hi
  unfold allocStep
  simp only []
  split
  . rename_i hok
    have e := dom_alloc_elim hc (inFix61_of_range (by omega) (by omega)) hok
    unfold AllocInv
    simp only []
    refine And.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_))
    . rw [List.pairwise_cons]
      refine And.intro ?_ hi.2.2.1
      intro x hx
      have := hi.2.2.2 x hx
      omega
    . intro x hx
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      . omega
      . have := hi.2.2.2 x hx
        omega
  . unfold AllocInv
    exact hi

theorem alloc_fold_inv (cands : List Int) (hc : forall c, c ∈ cands -> inFix61 c) (st : Int × List Int)
    (hi : AllocInv st) : AllocInv (cands.foldl allocStep st) := by
  induction cands generalizing st with
  | nil => exact hi
  | cons c cs ih =>
    rw [List.foldl_cons]
    apply ih
    . intro x hx
      exact hc x (List.mem_cons_of_mem c hx)
    . exact alloc_step_inv st c (hc c (List.mem_cons_self)) hi

theorem B15_app_ids_never_reused (cands : List Int) (hwm0 : Int) (h0 : 63 <= hwm0) (h1 : hwm0 <= 1048574)
    (hc : forall c, c ∈ cands -> inFix61 c) :
    List.Pairwise (fun a b => a > b) (cands.foldl allocStep (hwm0, [])).2 /\
    (forall x, x ∈ (cands.foldl allocStep (hwm0, [])).2 -> 64 <= x /\ x <= 1048575) := by
  have hi : AllocInv (hwm0, []) := by
    unfold AllocInv
    simp only []
    refine And.intro (by omega) (And.intro (by omega) (And.intro List.Pairwise.nil ?_))
    intro x hx
    simp at hx
  have hf := alloc_fold_inv cands hc (hwm0, []) hi
  unfold AllocInv at hf
  refine And.intro hf.2.2.1 ?_
  intro x hx
  have := hf.2.2.2 x hx
  omega


theorem bootable_elim {st tr ok : Int} (h0 : inFix61 st) (h1 : inFix61 tr) (h2 : inFix61 ok)
    (hok : os_boot_access_os_ba_slot_bootable_typed st tr ok = true) :
    ok = 1 /\ (st = 1 \/ st = 2) /\ 1 <= tr /\ tr <= 7 := by
  simp only [os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed,
      os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed,
      os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_floor_next_typed,
      os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed,
      os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed,
      os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed,
      os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_exit_state_typed,
      os_boot_access_os_ba_svc_step_typed, os_boot_access_os_ba_restart_action_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_win_count_next_typed,
      os_boot_access_os_ba_win_start_next_typed, os_boot_access_os_ba_ks_use_ok_typed,
      os_boot_access_os_ba_fresh_accept_typed, dite_false_true, dite_true_else, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and,
      and_true, false_and, and_false, decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub,
      wrap_mul, aFxWrap_of_inFix61, *, wrap_0, wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8,
      wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095,
      wrap_4096, wrap_65535, wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *
  omega

/-- One boot of the faithful steering history (B4 model, Section 6.2 steps 6 and 7). The environment supplies
  Stage 1's request and recovery inputs, each system slot's result in this boot (`fk` 0 a candidate, 1 excluded
  this boot without a proven failure: a read error (skip-this-boot) or a remaining-ledger clear of an underfunded
  `PENDING` candidate; 2 a proven envelope or payload failure; excluded candidates are removed and root 6 is called
  again, so the final choice is root 6 over the surviving candidates), and the outcome of the boot's one `AOSC`
  publication: 0 a cut before it, 1 the publication with commit evidence and then the handoff of the choice, 2 the
  publication of the choice's decrement without its handoff (a cut before the handoff, or a `PUB-SINGLE` publication:
  a committed first-mirror decrement whose second mirror is `UNKNOWN`, after which Stage 1 keeps the decrement,
  clears the `PENDING` choice and continues to recovery selection or a halt, neither of which this model counts); a publication without commit evidence is outcome 0 or 2
  according to the record left on the media, since no `PENDING` choice is handed off after it. Scope (Section 3.3): no confirmation, `BCB-RESET`, re-arm or
  steering replacement occurs, and every system handoff follows a durable decrement; a boot latched by
  `bcb_write_frozen` that then hands off a `GOOD` system slot in restricted mode without any decrement is outside
  this model (it would charge that slot a decrement). -/
structure BootEnv where
  force_rec : Int
  rec_pref : Int
  rok_a : Int
  rok_b : Int
  fk_a : Int
  fk_b : Int
  outcome : Int

/-- The durable steering state of slots A and B (state, tries), the active selector, and the handoff counters. -/
structure TrSt where
  st_a : Int
  tr_a : Int
  st_b : Int
  tr_b : Int
  active : Int
  ha : Int
  hb : Int

/-- The candidate bit root 6 sees for a slot result: only a slot that was read and passed is a candidate. -/
def candBit (fk : Int) : Int :=
  if fk = 0 then 1 else 0

/-- The candidate bit root 7 sees for a slot result: a slot excluded without a proven failure is never treated as
  failed. -/
def badBit (fk : Int) : Int :=
  if fk = 2 then 0 else 1

/-- The final root 6 choice of one boot over the candidates that survive verification. -/
def trChoice (s : TrSt) (e : BootEnv) : Int :=
  os_boot_access_os_ba_slot_choice_typed e.force_rec s.active s.st_a s.tr_a (candBit e.fk_a) s.st_b s.tr_b (candBit e.fk_b)
    e.rec_pref e.rok_a e.rok_b

/-- A slot state after the publication's BAD marking (root 7). -/
def markBad (st tr fk : Int) : Int :=
  if os_boot_access_os_ba_slot_mark_bad_typed st tr (badBit fk) = true then 3 else st

/-- The boot step of the B4 sequence model: the one publication marks BAD every slot root 7 selects, and for a
  system choice also makes it active and decrements its tries; the handoff follows only that publication. -/
def trStep (s : TrSt) (e : BootEnv) : TrSt :=
  if e.outcome = 0 then s
  else if trChoice s e = 0 then
    TrSt.mk (markBad s.st_a s.tr_a e.fk_a) (s.tr_a - 1) (markBad s.st_b s.tr_b e.fk_b) s.tr_b 0
      (s.ha + (if e.outcome = 1 then 1 else 0)) s.hb
  else if trChoice s e = 1 then
    TrSt.mk (markBad s.st_a s.tr_a e.fk_a) s.tr_a (markBad s.st_b s.tr_b e.fk_b) (s.tr_b - 1) 1 s.ha
      (s.hb + (if e.outcome = 1 then 1 else 0))
  else
    TrSt.mk (markBad s.st_a s.tr_a e.fk_a) s.tr_a (markBad s.st_b s.tr_b e.fk_b) s.tr_b s.active s.ha s.hb

/-- Environment inputs are 61-bit integers. -/
def EnvOk (e : BootEnv) : Prop :=
  inFix61 e.force_rec /\ inFix61 e.rec_pref /\ inFix61 e.rok_a /\ inFix61 e.rok_b

/-- Invariant of the B4 model: every handoff consumed one published try, and states, tries and the selector stay
  in range. -/
def TrInv (a0 b0 : Int) (s : TrSt) : Prop :=
  0 <= s.st_a /\ s.st_a <= 3 /\ 0 <= s.st_b /\ s.st_b <= 3 /\ 0 <= s.active /\ s.active <= 1 /\
  0 <= s.tr_a /\ s.tr_a <= 7 /\ 0 <= s.tr_b /\ s.tr_b <= 7 /\ s.ha + s.tr_a <= a0 /\ s.hb + s.tr_b <= b0 /\
  0 <= s.ha /\ 0 <= s.hb

theorem candBit_range (fk : Int) : 0 <= candBit fk /\ candBit fk <= 1 := by
  unfold candBit
  split <;> omega

theorem markBad_range (st tr fk : Int) (h0 : 0 <= st) (h1 : st <= 3) :
    0 <= markBad st tr fk /\ markBad st tr fk <= 3 := by
  unfold markBad
  split <;> omega

theorem tr_step_inv (a0 b0 : Int) (s : TrSt) (e : BootEnv) (he : EnvOk e) (hi : TrInv a0 b0 s) :
    TrInv a0 b0 (trStep s e) := by
  obtain ⟨st_a, tr_a, st_b, tr_b, active, ha, hb⟩ := s
  obtain ⟨force_rec, rec_pref, rok_a, rok_b, fk_a, fk_b, outcome⟩ := e
  unfold EnvOk at he
  unfold TrInv at hi
  simp only [] at he hi
  have ca := candBit_range fk_a
  have cb := candBit_range fk_b
  have ma := markBad_range st_a tr_a fk_a (by omega) (by omega)
  have mb := markBad_range st_b tr_b fk_b (by omega) (by omega)
  have b3 := B3_choice_sound force_rec active st_a tr_a (candBit fk_a) st_b tr_b (candBit fk_b) rec_pref rok_a
    rok_b he.1 (inFix61_of_range (by omega) (by omega)) (inFix61_of_range (by omega) (by omega))
    (inFix61_of_range (by omega) (by omega)) (inFix61_of_range (by omega) (by omega))
    (inFix61_of_range (by omega) (by omega)) (inFix61_of_range (by omega) (by omega))
    (inFix61_of_range (by omega) (by omega)) he.2.1 he.2.2.1 he.2.2.2
  unfold trStep trChoice
  simp only []
  generalize candBit fk_a = oa at ca b3 ⊢
  generalize candBit fk_b = ob at cb b3 ⊢
  generalize markBad st_a tr_a fk_a = sa at ma ⊢
  generalize markBad st_b tr_b fk_b = sb at mb ⊢
  split
  . unfold TrInv
    simp only []
    omega
  . split
    . rename_i _ hc
      have e5 := bootable_elim (inFix61_of_range (by omega) (by omega)) (inFix61_of_range (by omega) (by omega))
        (inFix61_of_range (by omega) (by omega)) (b3.1 hc).2
      unfold TrInv
      simp only []
      split <;> omega
    . split
      . rename_i _ _ hc
        have e5 := bootable_elim (inFix61_of_range (by omega) (by omega)) (inFix61_of_range (by omega) (by omega))
          (inFix61_of_range (by omega) (by omega)) (b3.2.1 hc).2
        unfold TrInv
        simp only []
        split <;> omega
      . unfold TrInv
        simp only []
        omega

theorem tr_fold_inv (a0 b0 : Int) (envs : List BootEnv) (he : forall e, e ∈ envs -> EnvOk e) (s : TrSt)
    (hi : TrInv a0 b0 s) : TrInv a0 b0 (envs.foldl trStep s) := by
  induction envs generalizing s with
  | nil => exact hi
  | cons e es ih =>
    rw [List.foldl_cons]
    apply ih
    . intro x hx
      exact he x (List.mem_cons_of_mem e hx)
    . exact tr_step_inv a0 b0 s e (he e List.mem_cons_self) hi

/-- B4: over a faithful steering history with durable decrements and no confirmation, `BCB-RESET`, re-arm or
  steering replacement, each system slot is handed off at most its initial `tries` times, whatever candidates are
  skipped or fail (and are marked `BAD`), whichever slot becomes active, and wherever a boot is cut. -/
theorem B4_tries_bounded (st_a tr_a st_b tr_b active : Int) (envs : List BootEnv)
    (hs : 0 <= st_a /\ st_a <= 3 /\ 0 <= st_b /\ st_b <= 3 /\ 0 <= active /\ active <= 1)
    (ha : 0 <= tr_a /\ tr_a <= 7) (hb : 0 <= tr_b /\ tr_b <= 7) (he : forall e, e ∈ envs -> EnvOk e) :
    (envs.foldl trStep (TrSt.mk st_a tr_a st_b tr_b active 0 0)).ha <= tr_a /\
    (envs.foldl trStep (TrSt.mk st_a tr_a st_b tr_b active 0 0)).hb <= tr_b := by
  have hi : TrInv tr_a tr_b (TrSt.mk st_a tr_a st_b tr_b active 0 0) := by
    unfold TrInv
    simp only []
    omega
  have hf := tr_fold_inv tr_a tr_b envs he _ hi
  unfold TrInv at hf
  omega

/-- One environment response to a returned candidate in Stage 1 steps 6 and 7: usable (the loop ends), or a
  failure that removes the returned candidate and possibly more. -/
structure LoopEnv where
  usable : Bool
  drop_a : Bool
  drop_b : Bool
  drop_ra : Bool
  drop_rb : Bool

/-- The fold model of Stage 1 steps 6 and 7 over the candidate bits (A, B, RECOVERY-A, RECOVERY-B): returns
  (calls of root 6, payload verifications). -/
def loopRun (fr ac sa ta sb tb rp : Int) : Int -> Int -> Int -> Int -> List LoopEnv -> Nat × Nat
  | a, b, ra, rb, envs =>
    if os_boot_access_os_ba_slot_choice_typed fr ac sa ta a sb tb b rp ra rb = 4 \/
       os_boot_access_os_ba_slot_choice_typed fr ac sa ta a sb tb b rp ra rb < 0 then (1, 0)
    else match envs with
      | [] => (1, 1)
      | e :: es =>
        if e.usable = true then (1, 1)
        else
          let c := os_boot_access_os_ba_slot_choice_typed fr ac sa ta a sb tb b rp ra rb
          let r := loopRun fr ac sa ta sb tb rp (if c = 0 \/ e.drop_a = true then 0 else a)
            (if c = 1 \/ e.drop_b = true then 0 else b) (if c = 2 \/ e.drop_ra = true then 0 else ra)
            (if c = 3 \/ e.drop_rb = true then 0 else rb) es
          (r.1 + 1, r.2 + 1)

theorem bit01 {x : Int} (h0 : 0 <= x) (h1 : x <= 1) : inFix61 x := inFix61_of_range (by omega) (by omega)

theorem choice_range (force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b : Int) :
    -1 <= os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b /\
    os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b <= 4 := by
  generalize hr : os_boot_access_os_ba_slot_choice_typed force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = r
  unfold os_boot_access_os_ba_slot_choice_typed at hr
  repeat' (split at hr)
  all_goals (try unfold os_boot_access_os_ba_recovery_choice_typed at hr)
  repeat' (split at hr)
  all_goals omega

theorem drop_bit (p : Prop) [Decidable p] (x : Int) (h0 : 0 <= x) :
    0 <= (if p then 0 else x) /\ (if p then 0 else x) <= x /\ (p -> (if p then 0 else x) = 0) := by
  split
  . rename_i hp
    exact And.intro (by omega) (And.intro (by omega) (fun _ => rfl))
  . rename_i hp
    exact And.intro h0 (And.intro (by omega) (fun h => absurd h hp))

theorem loop_bound (fr ac sa ta sb tb rp : Int) (h0 : inFix61 fr) (h1 : inFix61 ac) (h2 : inFix61 sa)
    (h3 : inFix61 ta) (h4 : inFix61 sb) (h5 : inFix61 tb) (h6 : inFix61 rp) (envs : List LoopEnv) :
    forall a b ra rb : Int, 0 <= a -> a <= 1 -> 0 <= b -> b <= 1 -> 0 <= ra -> ra <= 1 -> 0 <= rb -> rb <= 1 ->
      ((loopRun fr ac sa ta sb tb rp a b ra rb envs).1 : Int) <= a + b + ra + rb + 1 /\
      ((loopRun fr ac sa ta sb tb rp a b ra rb envs).2 : Int) <= a + b + ra + rb := by
  induction envs with
  | nil =>
    intro a b ra rb ha0 ha1 hb0 hb1 hra0 hra1 hrb0 hrb1
    have b3 := B3_choice_sound fr ac sa ta a sb tb b rp ra rb h0 h1 h2 h3 (bit01 ha0 ha1) h4 h5 (bit01 hb0 hb1)
      h6 (bit01 hra0 hra1) (bit01 hrb0 hrb1)
    have hcr := choice_range fr ac sa ta a sb tb b rp ra rb
    have hbA : os_boot_access_os_ba_slot_bootable_typed sa ta a = true -> a = 1 :=
      fun h => (bootable_elim h2 h3 (bit01 ha0 ha1) h).1
    have hbB : os_boot_access_os_ba_slot_bootable_typed sb tb b = true -> b = 1 :=
      fun h => (bootable_elim h4 h5 (bit01 hb0 hb1) h).1
    unfold loopRun
    generalize os_boot_access_os_ba_slot_choice_typed fr ac sa ta a sb tb b rp ra rb = c at b3 hcr
    split
    . simp only []
      omega
    . simp only []
      have hc : c = 0 \/ c = 1 \/ c = 2 \/ c = 3 := by omega
      rcases hc with hc | hc | hc | hc
      . have := hbA (b3.1 hc).2
        omega
      . have := hbB (b3.2.1 hc).2
        omega
      . have := b3.2.2.1 hc
        omega
      . have := b3.2.2.2.1 hc
        omega
  | cons e es ih =>
    intro a b ra rb ha0 ha1 hb0 hb1 hra0 hra1 hrb0 hrb1
    have b3 := B3_choice_sound fr ac sa ta a sb tb b rp ra rb h0 h1 h2 h3 (bit01 ha0 ha1) h4 h5 (bit01 hb0 hb1)
      h6 (bit01 hra0 hra1) (bit01 hrb0 hrb1)
    have hcr := choice_range fr ac sa ta a sb tb b rp ra rb
    have hbA : os_boot_access_os_ba_slot_bootable_typed sa ta a = true -> a = 1 :=
      fun h => (bootable_elim h2 h3 (bit01 ha0 ha1) h).1
    have hbB : os_boot_access_os_ba_slot_bootable_typed sb tb b = true -> b = 1 :=
      fun h => (bootable_elim h4 h5 (bit01 hb0 hb1) h).1
    unfold loopRun
    generalize os_boot_access_os_ba_slot_choice_typed fr ac sa ta a sb tb b rp ra rb = c at b3 hcr
    split
    . simp only []
      omega
    . have hcand : (c = 0 /\ a = 1) \/ (c = 1 /\ b = 1) \/ (c = 2 /\ ra = 1) \/ (c = 3 /\ rb = 1) := by
        have hc : c = 0 \/ c = 1 \/ c = 2 \/ c = 3 := by omega
        rcases hc with hc | hc | hc | hc
        . exact Or.inl (And.intro hc (hbA (b3.1 hc).2))
        . exact Or.inr (Or.inl (And.intro hc (hbB (b3.2.1 hc).2)))
        . exact Or.inr (Or.inr (Or.inl (And.intro hc (b3.2.2.1 hc))))
        . exact Or.inr (Or.inr (Or.inr (And.intro hc (b3.2.2.2.1 hc))))
      simp only []
      split
      . simp only []
        omega
      . have da := drop_bit (c = 0 \/ e.drop_a = true) a ha0
        have db := drop_bit (c = 1 \/ e.drop_b = true) b hb0
        have dra := drop_bit (c = 2 \/ e.drop_ra = true) ra hra0
        have drb := drop_bit (c = 3 \/ e.drop_rb = true) rb hrb0
        generalize (if c = 0 \/ e.drop_a = true then 0 else a) = a2 at da ⊢
        generalize (if c = 1 \/ e.drop_b = true then 0 else b) = b2 at db ⊢
        generalize (if c = 2 \/ e.drop_ra = true then 0 else ra) = ra2 at dra ⊢
        generalize (if c = 3 \/ e.drop_rb = true then 0 else rb) = rb2 at drb ⊢
        have ihr := ih a2 b2 ra2 rb2 da.1 (by omega) db.1 (by omega) dra.1 (by omega) drb.1 (by omega)
        generalize loopRun fr ac sa ta sb tb rp a2 b2 ra2 rb2 es = r at ihr ⊢
        have ea : c = 0 -> a2 = 0 := fun h => da.2.2 (Or.inl h)
        have eb : c = 1 -> b2 = 0 := fun h => db.2.2 (Or.inl h)
        have era : c = 2 -> ra2 = 0 := fun h => dra.2.2 (Or.inl h)
        have erb : c = 3 -> rb2 = 0 := fun h => drb.2.2 (Or.inl h)
        omega

/-- B22: in the fold model of Stage 1 steps 6 and 7, the loop makes at most 5 calls of root 6 and at most
  4 payload verifications, for every sequence of environment responses. -/
theorem B22_choice_calls_bounded (fr ac sa ta sb tb rp a b ra rb : Int) (envs : List LoopEnv)
    (h0 : inFix61 fr) (h1 : inFix61 ac) (h2 : inFix61 sa) (h3 : inFix61 ta) (h4 : inFix61 sb)
    (h5 : inFix61 tb) (h6 : inFix61 rp) (ha : 0 <= a /\ a <= 1) (hb : 0 <= b /\ b <= 1)
    (hra : 0 <= ra /\ ra <= 1) (hrb : 0 <= rb /\ rb <= 1) :
    (loopRun fr ac sa ta sb tb rp a b ra rb envs).1 <= 5 /\
    (loopRun fr ac sa ta sb tb rp a b ra rb envs).2 <= 4 := by
  have hl := loop_bound fr ac sa ta sb tb rp h0 h1 h2 h3 h4 h5 h6 envs a b ra rb ha.1 ha.2 hb.1 hb.2 hra.1 hra.2
    hrb.1 hrb.2
  omega


theorem win_facts (n start now win : Int) (h0 : inFix61 n) (h1 : inFix61 start) (h2 : inFix61 now)
    (h3 : inFix61 win)
    (hv : 0 <= n /\ n <= 65535 /\ 0 <= start /\ start <= now /\ 1 <= now /\ now <= 4503599627370495 /\
      1 <= win /\ win <= 4294967295) :
    ((start = 0 \/ now - start >= win) ->
      os_boot_access_os_ba_win_count_next_typed n start now win = 1 /\ os_boot_access_os_ba_win_start_next_typed n start now win = now) /\
    (Not (start = 0 \/ now - start >= win) ->
      os_boot_access_os_ba_win_start_next_typed n start now win = start /\
      (n < 65535 -> os_boot_access_os_ba_win_count_next_typed n start now win = n + 1) /\
      (n >= 65535 -> os_boot_access_os_ba_win_count_next_typed n start now win = 65535)) := by
  have hsub := sub_exact h2 h1 (by omega) (by omega)
  have hadd := add_exact h0 inFix61_one (by omega) (by omega)
  generalize hc : os_boot_access_os_ba_win_count_next_typed n start now win = cnt
  generalize hs : os_boot_access_os_ba_win_start_next_typed n start now win = st
  unfold os_boot_access_os_ba_win_count_next_typed at hc
  unfold os_boot_access_os_ba_win_start_next_typed at hs
  repeat' (split at hc)
  all_goals (repeat' (split at hs))
  all_goals ((try simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed, os_boot_access_os_ba_release_admit_core_typed,
      os_boot_access_os_ba_update_admit_core_typed, os_boot_access_os_ba_slot_bootable_typed, os_boot_access_os_ba_recovery_choice_typed,
      os_boot_access_os_ba_slot_mark_bad_typed, os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_rotate_ok_typed, os_boot_access_os_ba_fs_grant_ok_typed,
      os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed, os_boot_access_os_ba_net_mask_ok_typed,
      os_boot_access_os_ba_net_ceil_shape_ok_typed, os_boot_access_os_ba_net_limits_ok_typed, os_boot_access_os_ba_net_flow_coupled_ok_typed,
      os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed, os_boot_access_os_ba_net_grant_ok_typed,
      os_boot_access_os_ba_tier_in_mask_typed, os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed, os_boot_access_os_ba_install_dom_ok_typed,
      os_boot_access_os_ba_install_sem_ok_typed, os_boot_access_os_ba_launch_dom_ok_typed, os_boot_access_os_ba_launch_sem_ok_typed,
      os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed, os_boot_access_os_ba_dom_alloc_ok_typed,
      os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_ks_use_ok_typed, dite_false_true, dite_true_else, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, not_true_eq_false, not_false_eq_true, false_or, or_false,
      true_or, or_true, true_and, and_true, false_and, and_false, decide_eq_true_eq,
      decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub, wrap_mul, wrap_tier, wrap_0, wrap_1, wrap_2,
      wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9, wrap_10, wrap_15, wrap_16, wrap_31, wrap_32,
      wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095, wrap_4096, wrap_65535, wrap_1048574,
      wrap_4294967295, wrap_4503599627370495] at *); omega)

theorem restart_facts (policy exit_kind crit trial n_after max_restarts : Int)
    (h0 : inFix61 policy) (h1 : inFix61 exit_kind) (h2 : inFix61 crit) (h3 : inFix61 trial) (h4 : inFix61 n_after)
    (h5 : inFix61 max_restarts) :
    (os_boot_access_os_ba_restart_action_typed policy exit_kind crit trial n_after max_restarts = 0 ->
      n_after <= max_restarts) /\
    ((0 <= policy /\ policy <= 2 /\ 0 <= exit_kind /\ exit_kind <= 4 /\ 0 <= crit /\ crit <= 1 /\ 0 <= trial /\
      trial <= 1 /\ 1 <= n_after /\ n_after <= 65535 /\ 0 <= max_restarts /\ max_restarts <= 1000) ->
      (policy = 1 \/ policy = 2) -> Not (exit_kind = 0) -> n_after > max_restarts ->
      (os_boot_access_os_ba_restart_action_typed policy exit_kind crit trial n_after max_restarts = 2 \/
       os_boot_access_os_ba_restart_action_typed policy exit_kind crit trial n_after max_restarts = 3)) := by
  generalize hr : os_boot_access_os_ba_restart_action_typed policy exit_kind crit trial n_after max_restarts = a
  unfold os_boot_access_os_ba_restart_action_typed at hr
  repeat' (split at hr)
  all_goals ((try simp only [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
      os_boot_access_os_ba_release_admit_core_typed, os_boot_access_os_ba_update_admit_core_typed, os_boot_access_os_ba_slot_bootable_typed,
      os_boot_access_os_ba_recovery_choice_typed, os_boot_access_os_ba_slot_mark_bad_typed, os_boot_access_os_ba_confirm_ok_typed, os_boot_access_os_ba_rotate_ok_typed,
      os_boot_access_os_ba_fs_grant_ok_typed, os_boot_access_os_ba_net_row_dom_ok_typed, os_boot_access_os_ba_net_flag_dom_ok_typed,
      os_boot_access_os_ba_net_mask_ok_typed, os_boot_access_os_ba_net_ceil_shape_ok_typed, os_boot_access_os_ba_net_limits_ok_typed,
      os_boot_access_os_ba_net_flow_coupled_ok_typed, os_boot_access_os_ba_net_flow_shape_ok_typed, os_boot_access_os_ba_net_final_ok_typed,
      os_boot_access_os_ba_net_grant_ok_typed, os_boot_access_os_ba_tier_in_mask_typed, os_boot_access_os_ba_arch_ok_typed, os_boot_access_os_ba_image_ok_typed,
      os_boot_access_os_ba_install_dom_ok_typed, os_boot_access_os_ba_install_sem_ok_typed, os_boot_access_os_ba_launch_dom_ok_typed,
      os_boot_access_os_ba_launch_sem_ok_typed, os_boot_access_os_ba_install_admit_core_typed, os_boot_access_os_ba_launch_ok_typed,
      os_boot_access_os_ba_dom_alloc_ok_typed, os_boot_access_os_ba_win_valid_typed, os_boot_access_os_ba_ks_use_ok_typed, dite_false_true,
      dite_true_else, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false',
      Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_false_iff, Bool.or_eq_false_iff, not_true_eq_false,
      not_false_eq_true, false_or, or_false, true_or, or_true, true_and, and_true, false_and, and_false,
      decide_eq_true_eq, decide_eq_false_iff_not, wrap_and, wrap_add, wrap_sub, wrap_mul, wrap_tier, wrap_0,
      wrap_1, wrap_2, wrap_3, wrap_4, wrap_5, wrap_6, wrap_7, wrap_8, wrap_9, wrap_10, wrap_15, wrap_16,
      wrap_31, wrap_32, wrap_63, wrap_127, wrap_1000, wrap_1024, wrap_4095, wrap_4096, wrap_65535,
      wrap_1048574, wrap_4294967295, wrap_4503599627370495] at *); omega)

theorem svc_fin1 : forall i : Fin 7, forall j : Fin 7, forall l : Fin 4,
    ((i.val : Int) = 4 -> Not (os_boot_access_os_ba_svc_step_typed (i.val : Int) ((j.val : Int) + 1) (l.val : Int) = -1) ->
      Not (os_boot_access_os_ba_svc_step_typed (i.val : Int) ((j.val : Int) + 1) (l.val : Int) = 4) ->
      ((j.val : Int) + 1 = 6 /\ os_boot_access_os_ba_svc_step_typed (i.val : Int) ((j.val : Int) + 1) (l.val : Int) = 0) \/
      ((j.val : Int) + 1 = 7 /\ os_boot_access_os_ba_svc_step_typed (i.val : Int) ((j.val : Int) + 1) (l.val : Int) = 5)) := by
  decide

theorem svc_fin2 : forall i : Fin 7, forall j : Fin 7, forall l : Fin 4,
    ((i.val : Int) = 5 -> os_boot_access_os_ba_svc_step_typed (i.val : Int) ((j.val : Int) + 1) (l.val : Int) = 5) := by
  decide

theorem svc_fin3 : forall i : Fin 7, forall j : Fin 7, forall l : Fin 4,
    (os_boot_access_os_ba_svc_step_typed (i.val : Int) ((j.val : Int) + 1) (l.val : Int) = 2 -> Not ((i.val : Int) = 2) ->
      (i.val : Int) = 1 /\ (j.val : Int) + 1 = 2) := by
  decide

theorem svc_facts (state event act : Int) (h0 : inFix61 state) (h1 : inFix61 event) (h2 : inFix61 act) :
    (state = 4 -> Not (os_boot_access_os_ba_svc_step_typed state event act = -1) ->
      Not (os_boot_access_os_ba_svc_step_typed state event act = 4) ->
      (event = 6 /\ os_boot_access_os_ba_svc_step_typed state event act = 0) \/
      (event = 7 /\ os_boot_access_os_ba_svc_step_typed state event act = 5)) /\
    (state = 5 -> 1 <= event -> event <= 7 -> 0 <= act -> act <= 3 -> os_boot_access_os_ba_svc_step_typed state event act = 5) /\
    (os_boot_access_os_ba_svc_step_typed state event act = 2 -> Not (state = 2) -> state = 1 /\ event = 2) := by
  by_cases hv : 0 <= state /\ state <= 6 /\ 1 <= event /\ event <= 7 /\ 0 <= act /\ act <= 3
  . have e1 : ((state.toNat : Nat) : Int) = state := Int.toNat_of_nonneg (by omega)
    have e2 : (((event - 1).toNat : Nat) : Int) + 1 = event := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have e3 : ((act.toNat : Nat) : Int) = act := Int.toNat_of_nonneg (by omega)
    have k1 := svc_fin1 (Fin.mk state.toNat (by omega)) (Fin.mk (event - 1).toNat (by omega))
      (Fin.mk act.toNat (by omega))
    have k2 := svc_fin2 (Fin.mk state.toNat (by omega)) (Fin.mk (event - 1).toNat (by omega))
      (Fin.mk act.toNat (by omega))
    have k3 := svc_fin3 (Fin.mk state.toNat (by omega)) (Fin.mk (event - 1).toNat (by omega))
      (Fin.mk act.toNat (by omega))
    simp only [] at k1 k2 k3
    rw [e1, e2, e3] at k1 k2 k3
    exact And.intro k1 (And.intro (fun h _ _ _ _ => k2 h) k3)
  . have hneg := B0_r16 state event act h0 h1 h2 (by omega)
    rw [hneg]
    omega

/-- Restart-window model state: exits in the current window, its start, RESTART actions in the current window,
  RESTART actions inside the observed interval `[t0, t0 + win)`, rolls inside that interval, and the last time. -/
structure RwSt where
  n : Int
  start : Int
  r : Int
  c : Int
  k : Int
  last : Int

/-- One exit event `(now, exit_kind)` threaded through roots 18, 19 and 17 for one service. -/
def rwStep (policy crit trial win maxr t0 : Int) (s : RwSt) (e : Int × Int) : RwSt :=
  RwSt.mk (os_boot_access_os_ba_win_count_next_typed s.n s.start e.1 win) (os_boot_access_os_ba_win_start_next_typed s.n s.start e.1 win)
    ((if os_boot_access_os_ba_win_start_next_typed s.n s.start e.1 win = s.start then s.r else 0) +
     (if os_boot_access_os_ba_restart_action_typed policy e.2 crit trial (os_boot_access_os_ba_win_count_next_typed s.n s.start e.1 win) maxr = 0
      then 1 else 0))
    (s.c + (if t0 <= e.1 /\ e.1 < t0 + win /\
        os_boot_access_os_ba_restart_action_typed policy e.2 crit trial (os_boot_access_os_ba_win_count_next_typed s.n s.start e.1 win) maxr = 0
      then 1 else 0))
    (s.k + (if t0 <= e.1 /\ e.1 < t0 + win /\ Not (os_boot_access_os_ba_win_start_next_typed s.n s.start e.1 win = s.start)
      then 1 else 0))
    e.1

/-- Admitted exit events: nondecreasing times in `1..BA-MAX-ID` and exit kinds in `0..4`. -/
def EvsOk : Int -> List (Int × Int) -> Prop
  | _, [] => True
  | t, e :: es => t <= e.1 /\ e.1 <= 4503599627370495 /\ 0 <= e.2 /\ e.2 <= 4 /\ EvsOk e.1 es

/-- Invariant of the restart-window model. -/
def RwInv (win maxr t0 : Int) (s : RwSt) : Prop :=
  0 <= s.n /\ s.n <= 65535 /\ 0 <= s.start /\ s.start <= s.last /\ 1 <= s.last /\ s.last <= 4503599627370495 /\
  0 <= s.r /\ s.r <= s.n /\ s.r <= maxr /\ 0 <= s.k /\ s.k <= 1 /\ (s.k = 1 -> t0 <= s.start /\ 1 <= s.start) /\
  (s.last < t0 -> s.c = 0) /\ (s.last < t0 + win -> s.k = 0 -> s.c <= s.r) /\
  (s.last < t0 + win -> s.k = 1 -> s.c <= s.r + maxr) /\ (s.last >= t0 + win -> s.c <= 2 * maxr) /\ 0 <= s.c

theorem rw_step_inv (policy crit trial win maxr t0 : Int) (hp : 0 <= policy /\ policy <= 2)
    (hcr : 0 <= crit /\ crit <= 1) (htr : 0 <= trial /\ trial <= 1) (hw : 1 <= win /\ win <= 4294967295)
    (hm : 0 <= maxr /\ maxr <= 1000) (s : RwSt) (now kind : Int) (hi : RwInv win maxr t0 s)
    (he : s.last <= now /\ now <= 4503599627370495 /\ 0 <= kind /\ kind <= 4) :
    RwInv win maxr t0 (rwStep policy crit trial win maxr t0 s (now, kind)) := by
  obtain ⟨n, start, r, c, k, last⟩ := s
  unfold RwInv at hi
  simp only [] at hi he
  have i0 : inFix61 n := inFix61_of_range (by omega) (by omega)
  have i1 : inFix61 start := inFix61_of_range (by omega) (by omega)
  have i2 : inFix61 now := inFix61_of_range (by omega) (by omega)
  have i3 : inFix61 win := inFix61_of_range (by omega) (by omega)
  have wf := win_facts n start now win i0 i1 i2 i3 (by omega)
  unfold rwStep
  simp only []
  generalize os_boot_access_os_ba_win_count_next_typed n start now win = n2 at wf ⊢
  generalize os_boot_access_os_ba_win_start_next_typed n start now win = st2 at wf ⊢
  have hn2 : 1 <= n2 /\ n2 <= 65535 := by
    by_cases hroll : start = 0 \/ now - start >= win
    . have := wf.1 hroll
      omega
    . have := wf.2 hroll
      by_cases hn : n < 65535
      . have := this.2.1 hn
        omega
      . have := this.2.2 (by omega)
        omega
  have rf := restart_facts policy kind crit trial n2 maxr (inFix61_of_range (by omega) (by omega))
    (inFix61_of_range (by omega) (by omega)) (inFix61_of_range (by omega) (by omega))
    (inFix61_of_range (by omega) (by omega)) (inFix61_of_range (by omega) (by omega))
    (inFix61_of_range (by omega) (by omega))
  generalize os_boot_access_os_ba_restart_action_typed policy kind crit trial n2 maxr = a at rf ⊢
  have hrf := rf.1
  unfold RwInv
  simp only []
  by_cases hroll : start = 0 \/ now - start >= win
  . have w := wf.1 hroll
    have hne : Not (st2 = start) := by omega
    rw [ite_eq_right hne]
    clear rf wf i0 i1 i2 i3 hp hcr htr
    split <;> split <;> split <;> omega
  . have w := wf.2 hroll
    have heq : st2 = start := w.1
    rw [ite_eq_left heq]
    have hn2' : n <= n2 := by
      by_cases hn : n < 65535
      . have := w.2.1 hn
        omega
      . have := w.2.2 (by omega)
        omega
    clear rf wf i0 i1 i2 i3 hp hcr htr
    split <;> split <;> split <;> omega

theorem rw_fold_inv (policy crit trial win maxr t0 : Int) (hp : 0 <= policy /\ policy <= 2)
    (hcr : 0 <= crit /\ crit <= 1) (htr : 0 <= trial /\ trial <= 1) (hw : 1 <= win /\ win <= 4294967295)
    (hm : 0 <= maxr /\ maxr <= 1000) (evs : List (Int × Int)) :
    forall s : RwSt, RwInv win maxr t0 s -> EvsOk s.last evs ->
      RwInv win maxr t0 (evs.foldl (rwStep policy crit trial win maxr t0) s) := by
  induction evs with
  | nil =>
    intro s hi _
    exact hi
  | cons e es ih =>
    intro s hi hok
    obtain ⟨now, kind⟩ := e
    unfold EvsOk at hok
    simp only [] at hok
    rw [List.foldl_cons]
    apply ih
    . exact rw_step_inv policy crit trial win maxr t0 hp hcr htr hw hm s now kind hi
        (And.intro hok.1 (And.intro hok.2.1 (And.intro hok.2.2.1 hok.2.2.2.1)))
    . unfold rwStep
      simp only []
      exact hok.2.2.2.2

/-- B16: (a) within one tumbling window at most `max_restarts` exits map to RESTART, and at most
  `2 * max_restarts` do over any interval `[t0, t0 + win)`; (b) an over-budget non-clean exit under policy
  ON-FAILURE or ALWAYS maps to QUARANTINE or FAIL-SYSTEM; (c) QUARANTINED is left only through RELEASE or
  KFAILED, FAILED is absorbing, and READY is entered from another state only by STARTING + READY. -/
theorem B16_restart_and_quarantine (policy crit trial win maxr t0 : Int) (evs : List (Int × Int))
    (hp : 0 <= policy /\ policy <= 2) (hcr : 0 <= crit /\ crit <= 1) (htr : 0 <= trial /\ trial <= 1)
    (hw : 1 <= win /\ win <= 4294967295) (hm : 0 <= maxr /\ maxr <= 1000) (hok : EvsOk 1 evs) :
    ((evs.foldl (rwStep policy crit trial win maxr t0) (RwSt.mk 0 0 0 0 0 1)).r <= maxr /\
     (evs.foldl (rwStep policy crit trial win maxr t0) (RwSt.mk 0 0 0 0 0 1)).c <= 2 * maxr) /\
    (forall exit_kind n_after : Int, inFix61 exit_kind -> inFix61 n_after -> 0 <= exit_kind -> exit_kind <= 4 ->
      1 <= n_after -> n_after <= 65535 -> (policy = 1 \/ policy = 2) -> Not (exit_kind = 0) -> n_after > maxr ->
      (os_boot_access_os_ba_restart_action_typed policy exit_kind crit trial n_after maxr = 2 \/
       os_boot_access_os_ba_restart_action_typed policy exit_kind crit trial n_after maxr = 3)) /\
    (forall state event act : Int, inFix61 state -> inFix61 event -> inFix61 act ->
      (state = 4 -> Not (os_boot_access_os_ba_svc_step_typed state event act = -1) ->
        Not (os_boot_access_os_ba_svc_step_typed state event act = 4) ->
        (event = 6 /\ os_boot_access_os_ba_svc_step_typed state event act = 0) \/
        (event = 7 /\ os_boot_access_os_ba_svc_step_typed state event act = 5)) /\
      (state = 5 -> 1 <= event -> event <= 7 -> 0 <= act -> act <= 3 ->
        os_boot_access_os_ba_svc_step_typed state event act = 5) /\
      (os_boot_access_os_ba_svc_step_typed state event act = 2 -> Not (state = 2) -> state = 1 /\ event = 2)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . have hi : RwInv win maxr t0 (RwSt.mk 0 0 0 0 0 1) := by
      unfold RwInv
      dsimp only
      omega
    have hf := rw_fold_inv policy crit trial win maxr t0 hp hcr htr hw hm evs (RwSt.mk 0 0 0 0 0 1) hi hok
    unfold RwInv at hf
    by_cases hl : (evs.foldl (rwStep policy crit trial win maxr t0) (RwSt.mk 0 0 0 0 0 1)).last < t0 + win
    . omega
    . omega
  . intro exit_kind n_after hk hn hk0 hk4 hn1 hn2 hpol hnz hgt
    have rf := restart_facts policy exit_kind crit trial n_after maxr
      (inFix61_of_range (by omega) (by omega)) hk (inFix61_of_range (by omega) (by omega))
      (inFix61_of_range (by omega) (by omega)) hn (inFix61_of_range (by omega) (by omega))
    exact rf.2 (by omega) hpol hnz hgt
  . intro state event act h0 h1 h2
    exact svc_facts state event act h0 h1 h2


/-- B0: every argument outside its stated domain, and every violated cross-argument condition, makes a
  Boolean root `false` and an integer root `-1` (one conjunct per root; one disjunct per argument bound and
  per cross-argument condition). -/
theorem B0_deny_by_default :
   (forall x : Int, inFix61 x -> (x < 1 \/ x > 4503599627370495) -> os_boot_access_os_ba_valid_id_p_typed x
    = false) /\ (forall x : Int, inFix61 x -> (x < 0 \/ x > 4503599627370495) ->
    os_boot_access_os_ba_valid_ctr_p_typed x = false) /\ (forall n_valid thr rotating n_cur thr_cur rel_kind
    want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1
    s1_ver : Int, inFix61 n_valid -> inFix61 thr -> inFix61 rotating -> inFix61 n_cur -> inFix61 thr_cur ->
    inFix61 rel_kind -> inFix61 want_kind -> inFix61 rel_epoch -> inFix61 eff_epoch -> inFix61 rel_svn ->
    inFix61 floor -> inFix61 max_svn -> inFix61 rel_class -> inFix61 dev_class -> inFix61 rel_tier ->
    inFix61 dev_tier -> inFix61 rel_min_s1 -> inFix61 s1_ver -> (n_valid < 0 \/ n_valid > 16 \/ thr < 0 \/ thr > 8
    \/ rotating < 0 \/ rotating > 1 \/ n_cur < 0 \/ n_cur > 16 \/ thr_cur < 0 \/ thr_cur > 8 \/ rel_kind < 1
    \/ rel_kind > 2 \/ want_kind < 1 \/ want_kind > 2 \/ rel_epoch < 1 \/ rel_epoch > 4294967295 \/ eff_epoch < 1
    \/ eff_epoch > 4294967295 \/ rel_svn < 1 \/ rel_svn > 4294967295 \/ floor < 0 \/ floor > 4294967295
    \/ max_svn < 1 \/ max_svn > 4294967295 \/ rel_class < 1 \/ rel_class > 4294967295 \/ dev_class < 1
    \/ dev_class > 4294967295 \/ rel_tier < 0 \/ rel_tier > 6 \/ dev_tier < 0 \/ dev_tier > 6 \/ rel_min_s1 < 0
    \/ rel_min_s1 > 4294967295 \/ s1_ver < 0 \/ s1_ver > 4294967295) ->
    os_boot_access_os_ba_release_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch
    eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver = false) /\ (forall
    n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class
    dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema : Int,
    inFix61 n_valid -> inFix61 thr -> inFix61 rotating -> inFix61 n_cur -> inFix61 thr_cur -> inFix61 rel_kind ->
    inFix61 want_kind -> inFix61 rel_epoch -> inFix61 eff_epoch -> inFix61 rel_svn -> inFix61 floor ->
    inFix61 max_svn -> inFix61 rel_class -> inFix61 dev_class -> inFix61 rel_tier -> inFix61 dev_tier ->
    inFix61 rel_min_s1 -> inFix61 s1_ver -> inFix61 rel_seq -> inFix61 run_seq -> inFix61 run_svn ->
    inFix61 rel_schema -> inFix61 run_schema -> (n_valid < 0 \/ n_valid > 16 \/ thr < 0 \/ thr > 8 \/ rotating < 0
    \/ rotating > 1 \/ n_cur < 0 \/ n_cur > 16 \/ thr_cur < 0 \/ thr_cur > 8 \/ rel_kind < 1 \/ rel_kind > 2
    \/ want_kind < 1 \/ want_kind > 2 \/ rel_epoch < 1 \/ rel_epoch > 4294967295 \/ eff_epoch < 1
    \/ eff_epoch > 4294967295 \/ rel_svn < 1 \/ rel_svn > 4294967295 \/ floor < 0 \/ floor > 4294967295
    \/ max_svn < 1 \/ max_svn > 4294967295 \/ rel_class < 1 \/ rel_class > 4294967295 \/ dev_class < 1
    \/ dev_class > 4294967295 \/ rel_tier < 0 \/ rel_tier > 6 \/ dev_tier < 0 \/ dev_tier > 6 \/ rel_min_s1 < 0
    \/ rel_min_s1 > 4294967295 \/ s1_ver < 0 \/ s1_ver > 4294967295 \/ rel_seq < 1 \/ rel_seq > 4503599627370495
    \/ run_seq < 1 \/ run_seq > 4503599627370495 \/ run_svn < 1 \/ run_svn > 4294967295 \/ rel_schema < 0
    \/ rel_schema > 4294967295 \/ run_schema < 0 \/ run_schema > 4294967295) ->
    os_boot_access_os_ba_update_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch
    eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn
    rel_schema run_schema = false) /\ (forall st tr ok : Int, inFix61 st -> inFix61 tr -> inFix61 ok -> (st < 0
    \/ st > 3 \/ tr < 0 \/ tr > 7 \/ ok < 0 \/ ok > 1) -> os_boot_access_os_ba_slot_bootable_typed st tr ok
    = false) /\ (forall force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b : Int,
    inFix61 force_rec -> inFix61 active -> inFix61 st_a -> inFix61 tr_a -> inFix61 ok_a -> inFix61 st_b ->
    inFix61 tr_b -> inFix61 ok_b -> inFix61 rec_pref -> inFix61 rok_a -> inFix61 rok_b -> (force_rec < 0
    \/ force_rec > 1 \/ active < 0 \/ active > 1 \/ st_a < 0 \/ st_a > 3 \/ tr_a < 0 \/ tr_a > 7 \/ ok_a < 0
    \/ ok_a > 1 \/ st_b < 0 \/ st_b > 3 \/ tr_b < 0 \/ tr_b > 7 \/ ok_b < 0 \/ ok_b > 1 \/ rec_pref < 0
    \/ rec_pref > 1 \/ rok_a < 0 \/ rok_a > 1 \/ rok_b < 0 \/ rok_b > 1) -> os_boot_access_os_ba_slot_choice_typed
    force_rec active st_a tr_a ok_a st_b tr_b ok_b rec_pref rok_a rok_b = -1) /\ (forall st tr ok : Int,
    inFix61 st -> inFix61 tr -> inFix61 ok -> (st < 0 \/ st > 3 \/ tr < 0 \/ tr > 7 \/ ok < 0 \/ ok > 1) ->
    os_boot_access_os_ba_slot_mark_bad_typed st tr ok = false) /\ (forall st_run n_crit n_ready exits_since now
    ready_since settle_ms : Int, inFix61 st_run -> inFix61 n_crit -> inFix61 n_ready -> inFix61 exits_since ->
    inFix61 now -> inFix61 ready_since -> inFix61 settle_ms -> (st_run < 0 \/ st_run > 3 \/ n_crit < 1
    \/ n_crit > 4096 \/ n_ready < 0 \/ n_ready > 4096 \/ exits_since < 0 \/ exits_since > 65535 \/ now < 1
    \/ now > 4503599627370495 \/ ready_since < 1 \/ ready_since > 4503599627370495 \/ settle_ms < 0
    \/ settle_ms > 4294967295) -> os_boot_access_os_ba_confirm_ok_typed st_run n_crit n_ready exits_since now
    ready_since settle_ms = false) /\ (forall floor healthy writable run_svn max_svn : Int, inFix61 floor ->
    inFix61 healthy -> inFix61 writable -> inFix61 run_svn -> inFix61 max_svn -> (floor < 0 \/ floor > 4294967295
    \/ healthy < 0 \/ healthy > 1 \/ writable < 0 \/ writable > 1 \/ run_svn < 1 \/ run_svn > 4294967295
    \/ max_svn < 1 \/ max_svn > 4294967295 \/ floor > max_svn \/ run_svn > max_svn) ->
    os_boot_access_os_ba_floor_next_typed floor healthy writable run_svn max_svn = -1) /\ (forall n_old thr_old
    n_new thr_new new_epoch hw_epoch max_epoch new_class dev_class bind_ok pin_eq : Int, inFix61 n_old ->
    inFix61 thr_old -> inFix61 n_new -> inFix61 thr_new -> inFix61 new_epoch -> inFix61 hw_epoch ->
    inFix61 max_epoch -> inFix61 new_class -> inFix61 dev_class -> inFix61 bind_ok -> inFix61 pin_eq -> (n_old < 0
    \/ n_old > 16 \/ thr_old < 0 \/ thr_old > 8 \/ n_new < 0 \/ n_new > 16 \/ thr_new < 0 \/ thr_new > 8
    \/ new_epoch < 1 \/ new_epoch > 4294967295 \/ hw_epoch < 1 \/ hw_epoch > 4294967295 \/ max_epoch < 1
    \/ max_epoch > 4294967295 \/ new_class < 1 \/ new_class > 4294967295 \/ dev_class < 1 \/ dev_class > 4294967295
    \/ bind_ok < 0 \/ bind_ok > 1 \/ pin_eq < 0 \/ pin_eq > 1) -> os_boot_access_os_ba_rotate_ok_typed n_old thr_old
    n_new thr_new new_epoch hw_epoch max_epoch new_class dev_class bind_ok pin_eq = false) /\ (forall role req_kind
    req_ops req_types req_sinks req_meta req_max_cls ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta
    ceil_max_cls consent_ops consent_sinks granted_ops granted_sinks untrusted : Int, inFix61 role ->
    inFix61 req_kind -> inFix61 req_ops -> inFix61 req_types -> inFix61 req_sinks -> inFix61 req_meta ->
    inFix61 req_max_cls -> inFix61 ceil_kinds -> inFix61 ceil_ops -> inFix61 ceil_types -> inFix61 ceil_sinks ->
    inFix61 ceil_meta -> inFix61 ceil_max_cls -> inFix61 consent_ops -> inFix61 consent_sinks ->
    inFix61 granted_ops -> inFix61 granted_sinks -> inFix61 untrusted -> (role < 1 \/ role > 2 \/ req_kind < 0
    \/ req_kind > 1 \/ req_ops < 0 \/ req_ops > 63 \/ req_types < 1 \/ req_types > 4095 \/ req_sinks < 0
    \/ req_sinks > 63 \/ req_meta < 0 \/ req_meta > 7 \/ req_max_cls < 0 \/ req_max_cls > 3 \/ ceil_kinds < 0
    \/ ceil_kinds > 3 \/ ceil_ops < 0 \/ ceil_ops > 63 \/ ceil_types < 0 \/ ceil_types > 4095 \/ ceil_sinks < 0
    \/ ceil_sinks > 63 \/ ceil_meta < 0 \/ ceil_meta > 7 \/ ceil_max_cls < 0 \/ ceil_max_cls > 3 \/ consent_ops < 0
    \/ consent_ops > 63 \/ consent_sinks < 0 \/ consent_sinks > 63 \/ granted_ops < 0 \/ granted_ops > 63
    \/ granted_sinks < 0 \/ granted_sinks > 63 \/ untrusted < 0 \/ untrusted > 1) ->
    os_boot_access_os_ba_fs_grant_ok_typed role req_kind req_ops req_types req_sinks req_meta req_max_cls ceil_kinds
    ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls consent_ops consent_sinks granted_ops granted_sinks
    untrusted = false) /\ (forall req_ops req_sinks req_zones req_schemes req_tls req_kex req_pmin req_pmax
    req_conns req_redir req_req req_resp req_flow ceil_ops ceil_sinks ceil_zones ceil_schemes ceil_tls ceil_kex
    ceil_pmin ceil_pmax ceil_conns ceil_redir ceil_req ceil_resp ceil_flow ceil_meta str_ok exact_host
    consent_needed consented untrusted : Int, inFix61 req_ops -> inFix61 req_sinks -> inFix61 req_zones ->
    inFix61 req_schemes -> inFix61 req_tls -> inFix61 req_kex -> inFix61 req_pmin -> inFix61 req_pmax ->
    inFix61 req_conns -> inFix61 req_redir -> inFix61 req_req -> inFix61 req_resp -> inFix61 req_flow ->
    inFix61 ceil_ops -> inFix61 ceil_sinks -> inFix61 ceil_zones -> inFix61 ceil_schemes -> inFix61 ceil_tls ->
    inFix61 ceil_kex -> inFix61 ceil_pmin -> inFix61 ceil_pmax -> inFix61 ceil_conns -> inFix61 ceil_redir ->
    inFix61 ceil_req -> inFix61 ceil_resp -> inFix61 ceil_flow -> inFix61 ceil_meta -> inFix61 str_ok ->
    inFix61 exact_host -> inFix61 consent_needed -> inFix61 consented -> inFix61 untrusted -> (req_ops < 1
    \/ req_ops > 3 \/ req_sinks < 16 \/ req_sinks > 16 \/ req_zones < 1 \/ req_zones > 7 \/ req_schemes < 1
    \/ req_schemes > 63 \/ req_tls < 0 \/ req_tls > 3 \/ req_kex < 0 \/ req_kex > 1 \/ req_pmin < 1
    \/ req_pmin > 65535 \/ req_pmax < 1 \/ req_pmax > 65535 \/ req_conns < 1 \/ req_conns > 65535 \/ req_redir < 0
    \/ req_redir > 5 \/ req_req < 0 \/ req_req > 4503599627370495 \/ req_resp < 0 \/ req_resp > 4503599627370495
    \/ req_flow < 0 \/ req_flow > 2 \/ ceil_ops < 1 \/ ceil_ops > 3 \/ ceil_sinks < 16 \/ ceil_sinks > 16
    \/ ceil_zones < 1 \/ ceil_zones > 7 \/ ceil_schemes < 1 \/ ceil_schemes > 63 \/ ceil_tls < 0 \/ ceil_tls > 3
    \/ ceil_kex < 0 \/ ceil_kex > 1 \/ ceil_pmin < 1 \/ ceil_pmin > 65535 \/ ceil_pmax < 1 \/ ceil_pmax > 65535
    \/ ceil_conns < 1 \/ ceil_conns > 65535 \/ ceil_redir < 0 \/ ceil_redir > 5 \/ ceil_req < 0
    \/ ceil_req > 4503599627370495 \/ ceil_resp < 0 \/ ceil_resp > 4503599627370495 \/ ceil_flow < 0
    \/ ceil_flow > 2 \/ ceil_meta < 0 \/ ceil_meta > 3 \/ str_ok < 0 \/ str_ok > 1 \/ exact_host < 0
    \/ exact_host > 1 \/ consent_needed < 0 \/ consent_needed > 1 \/ consented < 0 \/ consented > 1 \/ untrusted < 0
    \/ untrusted > 1) -> os_boot_access_os_ba_net_grant_ok_typed req_ops req_sinks req_zones req_schemes req_tls
    req_kex req_pmin req_pmax req_conns req_redir req_req req_resp req_flow ceil_ops ceil_sinks ceil_zones
    ceil_schemes ceil_tls ceil_kex ceil_pmin ceil_pmax ceil_conns ceil_redir ceil_req ceil_resp ceil_flow ceil_meta
    str_ok exact_host consent_needed consented untrusted = false) /\ (forall sig_pol n_store thr_store n_pub thr_pub
    has_row row_state row_class pin_present pub_present pub_equal rotation_ok app_svn app_floor max_app_svn
    min_os_svn os_svn tier_code tier_mask arch_bit entry_mask ceil_ok trust_class install_classes : Int,
    inFix61 sig_pol -> inFix61 n_store -> inFix61 thr_store -> inFix61 n_pub -> inFix61 thr_pub ->
    inFix61 has_row -> inFix61 row_state -> inFix61 row_class -> inFix61 pin_present -> inFix61 pub_present ->
    inFix61 pub_equal -> inFix61 rotation_ok -> inFix61 app_svn -> inFix61 app_floor -> inFix61 max_app_svn ->
    inFix61 min_os_svn -> inFix61 os_svn -> inFix61 tier_code -> inFix61 tier_mask -> inFix61 arch_bit ->
    inFix61 entry_mask -> inFix61 ceil_ok -> inFix61 trust_class -> inFix61 install_classes -> (sig_pol < 1
    \/ sig_pol > 3 \/ n_store < 0 \/ n_store > 16 \/ thr_store < 0 \/ thr_store > 8 \/ n_pub < 0 \/ n_pub > 16
    \/ thr_pub < 0 \/ thr_pub > 8 \/ has_row < 0 \/ has_row > 1 \/ row_state < 0 \/ row_state > 5 \/ row_class < 0
    \/ row_class > 8 \/ pin_present < 0 \/ pin_present > 1 \/ pub_present < 0 \/ pub_present > 1 \/ pub_equal < 0
    \/ pub_equal > 1 \/ rotation_ok < 0 \/ rotation_ok > 1 \/ app_svn < 1 \/ app_svn > 4294967295 \/ app_floor < 0
    \/ app_floor > 4294967295 \/ max_app_svn < 1 \/ max_app_svn > 4294967295 \/ min_os_svn < 0
    \/ min_os_svn > 4294967295 \/ os_svn < 0 \/ os_svn > 4294967295 \/ tier_code < 0 \/ tier_code > 6
    \/ tier_mask < 0 \/ tier_mask > 127 \/ arch_bit < 1 \/ arch_bit > 16 \/ entry_mask < 0 \/ entry_mask > 31
    \/ ceil_ok < 0 \/ ceil_ok > 1 \/ trust_class < 2 \/ trust_class > 8 \/ install_classes < 0
    \/ install_classes > 15) -> os_boot_access_os_ba_install_admit_core_typed sig_pol n_store thr_store n_pub
    thr_pub has_row row_state row_class pin_present pub_present pub_equal rotation_ok app_svn app_floor max_app_svn
    min_os_svn os_svn tier_code tier_mask arch_bit entry_mask ceil_ok trust_class install_classes = false) /\
    (forall digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso
    sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes : Int,
    inFix61 digest_ok -> inFix61 cid_ok -> inFix61 signer_ok -> inFix61 reg_state -> inFix61 app_svn ->
    inFix61 app_floor -> inFix61 min_os_svn -> inFix61 os_svn -> inFix61 arch_bit -> inFix61 entry_mask ->
    inFix61 iso -> inFix61 sip_verified -> inFix61 quarantined -> inFix61 scope -> inFix61 lock_state ->
    inFix61 tier_code -> inFix61 tier_mask -> inFix61 trust_class -> inFix61 install_classes -> (digest_ok < 0
    \/ digest_ok > 1 \/ cid_ok < 0 \/ cid_ok > 1 \/ signer_ok < 0 \/ signer_ok > 1 \/ reg_state < 0 \/ reg_state > 5
    \/ app_svn < 1 \/ app_svn > 4294967295 \/ app_floor < 0 \/ app_floor > 4294967295 \/ min_os_svn < 0
    \/ min_os_svn > 4294967295 \/ os_svn < 0 \/ os_svn > 4294967295 \/ arch_bit < 1 \/ arch_bit > 16
    \/ entry_mask < 0 \/ entry_mask > 31 \/ iso < 0 \/ iso > 2 \/ sip_verified < 0 \/ sip_verified > 1
    \/ quarantined < 0 \/ quarantined > 1 \/ scope < 0 \/ scope > 1 \/ lock_state < 0 \/ lock_state > 4
    \/ tier_code < 0 \/ tier_code > 6 \/ tier_mask < 0 \/ tier_mask > 127 \/ trust_class < 1 \/ trust_class > 8
    \/ install_classes < 0 \/ install_classes > 15) -> os_boot_access_os_ba_launch_ok_typed digest_ok cid_ok
    signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso sip_verified quarantined scope
    lock_state tier_code tier_mask trust_class install_classes = false) /\ (forall cand hwm : Int, inFix61 cand ->
    inFix61 hwm -> (cand < 0 \/ cand > 4503599627370495 \/ hwm < 63 \/ hwm > 1048574) ->
    os_boot_access_os_ba_dom_alloc_ok_typed cand hwm = false) /\ (forall state event act : Int, inFix61 state ->
    inFix61 event -> inFix61 act -> (state < 0 \/ state > 6 \/ event < 1 \/ event > 7 \/ act < 0 \/ act > 3) ->
    os_boot_access_os_ba_svc_step_typed state event act = -1) /\ (forall policy exit_kind crit trial n_after
    max_restarts : Int, inFix61 policy -> inFix61 exit_kind -> inFix61 crit -> inFix61 trial -> inFix61 n_after ->
    inFix61 max_restarts -> (policy < 0 \/ policy > 2 \/ exit_kind < 0 \/ exit_kind > 4 \/ crit < 0 \/ crit > 1
    \/ trial < 0 \/ trial > 1 \/ n_after < 1 \/ n_after > 65535 \/ max_restarts < 0 \/ max_restarts > 1000) ->
    os_boot_access_os_ba_restart_action_typed policy exit_kind crit trial n_after max_restarts = -1) /\ (forall n
    start now win : Int, inFix61 n -> inFix61 start -> inFix61 now -> inFix61 win -> (n < 0 \/ n > 65535
    \/ start < 0 \/ start > 4503599627370495 \/ now < 1 \/ now > 4503599627370495 \/ win < 1 \/ win > 4294967295
    \/ start > now) -> os_boot_access_os_ba_win_count_next_typed n start now win = -1) /\ (forall n start now
    win : Int, inFix61 n -> inFix61 start -> inFix61 now -> inFix61 win -> (n < 0 \/ n > 65535 \/ start < 0
    \/ start > 4503599627370495 \/ now < 1 \/ now > 4503599627370495 \/ win < 1 \/ win > 4294967295
    \/ start > now) -> os_boot_access_os_ba_win_start_next_typed n start now win = -1) /\ (forall attempt base
    cap : Int, inFix61 attempt -> inFix61 base -> inFix61 cap -> (attempt < 0 \/ attempt > 65535 \/ base < 1
    \/ base > 4294967295 \/ cap < 1 \/ cap > 4294967295 \/ base > cap) -> os_boot_access_os_ba_backoff_ms_typed
    attempt base cap = -1) /\ (forall key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive
    cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op
    presence : Int, inFix61 key_class -> inFix61 lock_state -> inFix61 afu -> inFix61 auth_ok ->
    inFix61 caller_dom -> inFix61 key_owner -> inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
    inFix61 live_boot -> inFix61 cap_owner -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_slot_ep ->
    inFix61 live_slot_ep -> inFix61 cap_classes -> inFix61 cap_ops -> inFix61 req_op -> inFix61 presence ->
    (key_class < 1 \/ key_class > 4 \/ lock_state < 0 \/ lock_state > 4 \/ afu < 0 \/ afu > 1 \/ auth_ok < 0
    \/ auth_ok > 1 \/ caller_dom < 1 \/ caller_dom > 4503599627370495 \/ key_owner < 0
    \/ key_owner > 4503599627370495 \/ cap_active < 0 \/ cap_active > 1 \/ anc_alive < 0 \/ anc_alive > 1
    \/ cap_boot < 1 \/ cap_boot > 4503599627370495 \/ live_boot < 1 \/ live_boot > 4503599627370495 \/ cap_owner < 1
    \/ cap_owner > 4503599627370495 \/ cap_gen < 1 \/ cap_gen > 4503599627370495 \/ caller_gen < 1
    \/ caller_gen > 4503599627370495 \/ cap_slot_ep < 1 \/ cap_slot_ep > 4503599627370495 \/ live_slot_ep < 1
    \/ live_slot_ep > 4503599627370495 \/ cap_classes < 0 \/ cap_classes > 7 \/ cap_ops < 0 \/ cap_ops > 63
    \/ req_op < 1 \/ req_op > 32 \/ presence < 0 \/ presence > 1) -> os_boot_access_os_ba_ks_use_ok_typed key_class
    lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen
    cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence = false) /\ (forall fails max_fails now last_fail
    base cap wipe : Int, inFix61 fails -> inFix61 max_fails -> inFix61 now -> inFix61 last_fail -> inFix61 base ->
    inFix61 cap -> inFix61 wipe -> (fails < 0 \/ fails > 4503599627370495 \/ max_fails < 1 \/ max_fails > 1024
    \/ now < 1 \/ now > 4503599627370495 \/ last_fail < 0 \/ last_fail > 4503599627370495 \/ base < 1
    \/ base > 4294967295 \/ cap < 1 \/ cap > 4294967295 \/ wipe < 0 \/ wipe > 1 \/ last_fail > now
    \/ (fails >= 1 /\ last_fail < 1) \/ base > cap) -> os_boot_access_os_ba_unlock_gate_typed fails max_fails now
    last_fail base cap wipe = -1) /\ (forall rec_gen cur_eq pend_eq hw_gen : Int, inFix61 rec_gen ->
    inFix61 cur_eq -> inFix61 pend_eq -> inFix61 hw_gen -> (rec_gen < 0 \/ rec_gen > 4503599627370495 \/ cur_eq < 0
    \/ cur_eq > 1 \/ pend_eq < 0 \/ pend_eq > 1 \/ hw_gen < 0 \/ hw_gen > 4503599627370495) ->
    os_boot_access_os_ba_fresh_accept_typed rec_gen cur_eq pend_eq hw_gen = -1) /\ (forall code : Int,
    inFix61 code -> (code < 0 \/ code > 6) -> os_boot_access_os_ba_tier_bit_typed code = -1) :=
  ⟨B0_r1, B0_r2, B0_r3, B0_r4, B0_r5, B0_r6, B0_r7, B0_r8, B0_r9, B0_r10, B0_r11, B0_r12, B0_r13, B0_r14, B0_r15,
    B0_r16, B0_r17, B0_r18, B0_r19, B0_r20, B0_r21, B0_r22, B0_r23, B0_r24⟩

-- ===========================================================================
-- Appendix D witnesses (one closed evaluation per tuple, in Appendix D order)
-- ===========================================================================

theorem D1_1 : os_boot_access_os_ba_valid_id_p_typed 1 = true := by decide
theorem D1_2 : os_boot_access_os_ba_valid_id_p_typed 4503599627370495 = true := by decide
theorem D1_3 : os_boot_access_os_ba_valid_id_p_typed 0 = false := by decide
theorem D1_4 : os_boot_access_os_ba_valid_id_p_typed 4503599627370496 = false := by decide
theorem D2_1 : os_boot_access_os_ba_valid_ctr_p_typed 0 = true := by decide
theorem D2_2 : os_boot_access_os_ba_valid_ctr_p_typed 4503599627370495 = true := by decide
theorem D2_3 : os_boot_access_os_ba_valid_ctr_p_typed (-1) = false := by decide
theorem D3_1 : os_boot_access_os_ba_release_admit_core_typed 1 1 0 0 0 1 1 1 1 1 1 64 1 1 1 1 1 1 = true := by decide
theorem D3_2 : os_boot_access_os_ba_release_admit_core_typed 1 1 0 0 0 1 1 1 1 1 2 64 1 1 1 1 1 1 = false := by decide
theorem D3_3 : os_boot_access_os_ba_release_admit_core_typed 1 1 1 1 1 1 1 2 2 1 1 64 1 1 1 1 1 1 = true := by decide
theorem D3_4 : os_boot_access_os_ba_release_admit_core_typed 1 1 1 0 1 1 1 2 2 1 1 64 1 1 1 1 1 1 = false := by decide
theorem D3_5 : os_boot_access_os_ba_release_admit_core_typed 1 0 0 0 0 1 1 1 1 1 1 64 1 1 1 1 1 1 = false := by decide
theorem D3_6 : os_boot_access_os_ba_release_admit_core_typed 1 1 0 0 0 1 2 1 1 1 1 64 1 1 1 1 1 1 = false := by decide
theorem D3_7 : os_boot_access_os_ba_release_admit_core_typed 1 1 0 0 0 1 1 1 1 1 1 64 1 1 1 2 1 1 = false := by decide
theorem D4_1 : os_boot_access_os_ba_update_admit_core_typed 1 1 0 0 0 1 1 1 1 1 1 64 1 1 1 1 1 1 2 1 1 1 1 = true := by decide
theorem D4_2 : os_boot_access_os_ba_update_admit_core_typed 1 1 0 0 0 1 1 1 1 1 1 64 1 1 1 1 1 1 1 1 1 1 1 = false := by decide
theorem D4_3 : os_boot_access_os_ba_update_admit_core_typed 1 1 0 0 0 1 1 1 1 2 1 64 1 1 1 1 1 1 2 1 1 2 1 = true := by decide
theorem D4_4 : os_boot_access_os_ba_update_admit_core_typed 1 1 0 0 0 1 1 1 1 1 1 64 1 1 1 1 1 1 2 1 1 2 1 = false := by decide
theorem D5_1 : os_boot_access_os_ba_slot_bootable_typed 2 3 1 = true := by decide
theorem D5_2 : os_boot_access_os_ba_slot_bootable_typed 1 1 1 = true := by decide
theorem D5_3 : os_boot_access_os_ba_slot_bootable_typed 2 3 0 = false := by decide
theorem D5_4 : os_boot_access_os_ba_slot_bootable_typed 1 0 1 = false := by decide
theorem D5_5 : os_boot_access_os_ba_slot_bootable_typed 3 3 1 = false := by decide
theorem D6_1 : os_boot_access_os_ba_slot_choice_typed 0 0 2 3 1 0 0 0 0 1 1 = 0 := by decide
theorem D6_2 : os_boot_access_os_ba_slot_choice_typed 0 0 1 0 1 2 3 1 0 1 1 = 1 := by decide
theorem D6_3 : os_boot_access_os_ba_slot_choice_typed 0 0 1 0 1 0 0 0 0 1 1 = 2 := by decide
theorem D6_4 : os_boot_access_os_ba_slot_choice_typed 0 0 1 0 1 0 0 0 1 1 1 = 3 := by decide
theorem D6_5 : os_boot_access_os_ba_slot_choice_typed 0 0 1 0 1 0 0 0 0 0 1 = 3 := by decide
theorem D6_6 : os_boot_access_os_ba_slot_choice_typed 0 0 1 0 1 0 0 0 0 0 0 = 4 := by decide
theorem D6_7 : os_boot_access_os_ba_slot_choice_typed 1 0 2 3 1 0 0 0 0 1 0 = 2 := by decide
theorem D6_8 : os_boot_access_os_ba_slot_choice_typed 0 2 2 3 1 0 0 0 0 1 1 = (-1) := by decide
theorem D7_1 : os_boot_access_os_ba_slot_mark_bad_typed 1 0 1 = true := by decide
theorem D7_2 : os_boot_access_os_ba_slot_mark_bad_typed 1 3 0 = true := by decide
theorem D7_3 : os_boot_access_os_ba_slot_mark_bad_typed 2 0 1 = false := by decide
theorem D7_4 : os_boot_access_os_ba_slot_mark_bad_typed 1 3 1 = false := by decide
theorem D8_1 : os_boot_access_os_ba_confirm_ok_typed 1 2 2 0 31000 1000 30000 = true := by decide
theorem D8_2 : os_boot_access_os_ba_confirm_ok_typed 1 2 2 1 31000 1000 30000 = false := by decide
theorem D8_3 : os_boot_access_os_ba_confirm_ok_typed 1 2 2 0 30999 1000 30000 = false := by decide
theorem D8_4 : os_boot_access_os_ba_confirm_ok_typed 1 0 0 0 31000 1000 30000 = false := by decide
theorem D8_5 : os_boot_access_os_ba_confirm_ok_typed 1 2 1 0 31000 1000 30000 = false := by decide
theorem D9_1 : os_boot_access_os_ba_floor_next_typed 1 1 1 2 64 = 2 := by decide
theorem D9_2 : os_boot_access_os_ba_floor_next_typed 1 0 1 2 64 = 1 := by decide
theorem D9_3 : os_boot_access_os_ba_floor_next_typed 1 1 0 2 64 = 1 := by decide
theorem D9_4 : os_boot_access_os_ba_floor_next_typed 3 1 1 2 64 = 3 := by decide
theorem D9_5 : os_boot_access_os_ba_floor_next_typed 65 1 1 2 64 = (-1) := by decide
theorem D10_1 : os_boot_access_os_ba_rotate_ok_typed 1 1 1 1 2 1 16 1 1 1 1 = true := by decide
theorem D10_2 : os_boot_access_os_ba_rotate_ok_typed 1 1 1 1 3 1 16 1 1 1 1 = false := by decide
theorem D10_3 : os_boot_access_os_ba_rotate_ok_typed 1 1 1 1 2 1 16 2 1 1 1 = false := by decide
theorem D10_4 : os_boot_access_os_ba_rotate_ok_typed 1 1 1 1 2 1 16 1 1 0 1 = false := by decide
theorem D10_5 : os_boot_access_os_ba_rotate_ok_typed 1 1 1 1 2 1 16 1 1 1 0 = false := by decide
theorem D11_1 : os_boot_access_os_ba_fs_grant_ok_typed 2 0 4 32 3 0 1 1 4 32 3 0 1 4 0 4 0 0 = true := by decide
theorem D11_2 : os_boot_access_os_ba_fs_grant_ok_typed 2 1 1 32 3 0 1 2 1 32 3 0 1 0 0 0 0 1 = true := by decide
theorem D11_3 : os_boot_access_os_ba_fs_grant_ok_typed 2 0 4 32 3 0 1 1 4 32 3 0 1 4 0 0 0 0 = false := by decide
theorem D11_4 : os_boot_access_os_ba_fs_grant_ok_typed 2 0 4 32 3 0 1 1 4 32 3 0 1 4 0 4 0 1 = false := by decide
theorem D11_5 : os_boot_access_os_ba_fs_grant_ok_typed 2 0 4 32 3 4 1 1 4 32 3 4 1 4 0 4 0 0 = false := by decide
theorem D11_6 : os_boot_access_os_ba_fs_grant_ok_typed 2 0 4 32 3 1 1 1 4 32 3 1 1 4 0 4 0 0 = false := by decide
theorem D12_1 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 1 1 0 443 443 2 0 16777216 65536 0 1 16 4 1 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 1 0 = true := by decide
theorem D12_2 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 1 1 0 443 443 2 0 16777216 65536 0 1 16 4 1 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 1 1 = true := by decide
theorem D12_3 : os_boot_access_os_ba_net_grant_ok_typed 3 16 4 1 1 0 443 443 2 0 16777216 65536 1 3 16 4 1 1 0 443 443 4 0 16777216 16777216 1 1 1 1 1 1 0 = true := by decide
theorem D12_4 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 1 1 0 443 443 2 0 16777216 65536 0 1 16 4 1 1 0 443 443 4 3 16777216 16777216 0 1 1 0 1 1 1 = false := by decide
theorem D12_5 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 1 1 0 443 443 2 0 16777216 65536 0 1 16 4 1 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 0 0 = false := by decide
theorem D12_6 : os_boot_access_os_ba_net_grant_ok_typed 1 16 2 1 1 0 443 443 2 0 16777216 65536 0 1 16 4 1 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 1 0 = false := by decide
theorem D12_7 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 9 1 0 443 443 2 0 16777216 65536 0 1 16 4 9 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 1 0 = false := by decide
theorem D12_8 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 1 1 1 443 443 2 0 16777216 65536 0 1 16 4 1 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 1 0 = false := by decide
theorem D12_9 : os_boot_access_os_ba_net_grant_ok_typed 3 16 4 1 1 0 443 443 2 0 16777216 65536 1 3 16 4 1 1 0 443 443 4 0 16777216 16777216 2 1 1 1 1 1 0 = false := by decide
theorem D12_10 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 1 1 0 443 443 2 0 16777216 65536 0 1 16 4 1 1 0 443 443 4 3 16777216 16777216 0 1 0 1 1 1 0 = false := by decide
theorem D12_11 : os_boot_access_os_ba_net_grant_ok_typed 1 16 2 8 0 0 8080 8080 2 0 16777216 65536 0 1 16 2 8 0 0 8080 8080 4 3 16777216 16777216 0 1 1 1 1 1 0 = true := by decide
theorem D12_12 : os_boot_access_os_ba_net_grant_ok_typed 1 16 2 8 0 0 8080 8080 2 0 16777216 65536 0 1 16 6 8 0 0 8080 8080 4 3 16777216 16777216 0 1 1 1 1 1 0 = false := by decide
theorem D12_13 : os_boot_access_os_ba_net_grant_ok_typed 3 16 4 1 1 0 443 443 2 0 16777216 65536 1 3 16 4 1 1 0 443 443 4 3 16777216 16777216 1 1 1 1 1 1 0 = false := by decide
theorem D12_14 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 2 1 0 443 443 2 0 16777216 65536 0 1 16 4 2 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 1 0 = false := by decide
theorem D12_15 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 1 1 0 443 443 2 0 16777216 65536 0 1 16 5 1 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 1 0 = false := by decide
theorem D12_16 : os_boot_access_os_ba_net_grant_ok_typed 1 16 4 1 1 0 443 443 2 4 16777216 65536 0 1 16 4 1 1 0 443 443 4 3 16777216 16777216 0 1 1 1 1 1 0 = false := by decide
theorem D13_1 : os_boot_access_os_ba_install_admit_core_typed 1 1 1 0 0 0 0 0 0 0 0 0 1 0 1000 1 1 4 16 1 1 1 2 10 = true := by decide
theorem D13_2 : os_boot_access_os_ba_install_admit_core_typed 1 1 1 0 0 0 0 0 0 0 0 0 1 0 1000 1 1 4 16 1 1 1 8 10 = true := by decide
theorem D13_3 : os_boot_access_os_ba_install_admit_core_typed 1 1 0 0 0 0 0 0 0 0 0 0 1 0 1000 1 1 4 16 1 1 1 2 10 = false := by decide
theorem D13_4 : os_boot_access_os_ba_install_admit_core_typed 3 1 1 1 1 1 2 2 1 1 1 0 2 1 1000 1 1 4 16 1 1 1 2 10 = true := by decide
theorem D13_5 : os_boot_access_os_ba_install_admit_core_typed 3 1 1 1 1 1 2 2 1 1 0 0 2 1 1000 1 1 4 16 1 1 1 2 10 = false := by decide
theorem D13_6 : os_boot_access_os_ba_install_admit_core_typed 3 1 1 1 1 1 2 8 1 1 1 0 2 1 1000 1 1 4 16 1 1 1 2 10 = false := by decide
theorem D13_7 : os_boot_access_os_ba_install_admit_core_typed 3 1 1 1 1 1 4 2 1 1 1 0 2 1 1000 1 1 4 16 1 1 1 2 10 = false := by decide
theorem D13_8 : os_boot_access_os_ba_install_admit_core_typed 3 1 1 1 1 1 2 2 1 1 0 1 2 1 1000 1 1 4 16 1 1 1 2 10 = true := by decide
theorem D13_9 : os_boot_access_os_ba_install_admit_core_typed 1 1 1 0 0 0 0 0 0 0 0 0 1 0 1000 1 1 4 16 1 1 1 8 2 = false := by decide
theorem D13_10 : os_boot_access_os_ba_install_admit_core_typed 1 1 1 0 0 0 0 0 0 0 0 0 1 0 1000 1 1 4 16 1 1 1 4 14 = false := by decide
theorem D14_1 : os_boot_access_os_ba_launch_ok_typed 1 1 1 2 1 1 1 1 1 1 0 0 0 0 0 4 16 2 6 = true := by decide
theorem D14_2 : os_boot_access_os_ba_launch_ok_typed 1 1 0 2 1 1 1 1 1 1 0 0 0 0 0 4 16 2 6 = false := by decide
theorem D14_3 : os_boot_access_os_ba_launch_ok_typed 1 1 1 2 1 1 1 1 1 1 0 0 0 1 2 4 16 2 6 = false := by decide
theorem D14_4 : os_boot_access_os_ba_launch_ok_typed 1 1 1 2 1 1 1 1 1 1 0 0 0 1 1 4 16 2 6 = true := by decide
theorem D14_5 : os_boot_access_os_ba_launch_ok_typed 1 1 1 2 1 1 1 1 1 1 0 0 0 0 0 4 8 2 6 = false := by decide
theorem D14_6 : os_boot_access_os_ba_launch_ok_typed 1 1 1 2 1 1 1 1 1 1 0 0 0 0 0 4 16 2 4 = false := by decide
theorem D14_7 : os_boot_access_os_ba_launch_ok_typed 1 1 1 2 1 1 1 1 1 1 0 0 0 0 0 4 16 1 0 = true := by decide
theorem D15_1 : os_boot_access_os_ba_dom_alloc_ok_typed 64 63 = true := by decide
theorem D15_2 : os_boot_access_os_ba_dom_alloc_ok_typed 1048575 1048574 = true := by decide
theorem D15_3 : os_boot_access_os_ba_dom_alloc_ok_typed 64 64 = false := by decide
theorem D15_4 : os_boot_access_os_ba_dom_alloc_ok_typed 1048576 1048575 = false := by decide
theorem D16_1 : os_boot_access_os_ba_svc_step_typed 0 1 0 = 1 := by decide
theorem D16_2 : os_boot_access_os_ba_svc_step_typed 1 2 0 = 2 := by decide
theorem D16_3 : os_boot_access_os_ba_svc_step_typed 2 2 0 = 2 := by decide
theorem D16_4 : os_boot_access_os_ba_svc_step_typed 2 3 0 = 3 := by decide
theorem D16_5 : os_boot_access_os_ba_svc_step_typed 2 3 1 = 0 := by decide
theorem D16_6 : os_boot_access_os_ba_svc_step_typed 2 3 2 = 4 := by decide
theorem D16_7 : os_boot_access_os_ba_svc_step_typed 1 3 3 = 5 := by decide
theorem D16_8 : os_boot_access_os_ba_svc_step_typed 3 4 0 = 1 := by decide
theorem D16_9 : os_boot_access_os_ba_svc_step_typed 2 5 0 = 6 := by decide
theorem D16_10 : os_boot_access_os_ba_svc_step_typed 3 5 0 = 0 := by decide
theorem D16_11 : os_boot_access_os_ba_svc_step_typed 6 3 0 = 0 := by decide
theorem D16_12 : os_boot_access_os_ba_svc_step_typed 4 6 0 = 0 := by decide
theorem D16_13 : os_boot_access_os_ba_svc_step_typed 4 7 0 = 5 := by decide
theorem D16_14 : os_boot_access_os_ba_svc_step_typed 5 6 0 = 5 := by decide
theorem D16_15 : os_boot_access_os_ba_svc_step_typed 0 3 0 = (-1) := by decide
theorem D16_16 : os_boot_access_os_ba_svc_step_typed 7 1 0 = (-1) := by decide
theorem D17_1 : os_boot_access_os_ba_restart_action_typed 1 1 0 0 3 3 = 0 := by decide
theorem D17_2 : os_boot_access_os_ba_restart_action_typed 1 1 0 0 4 3 = 2 := by decide
theorem D17_3 : os_boot_access_os_ba_restart_action_typed 1 1 1 1 4 3 = 3 := by decide
theorem D17_4 : os_boot_access_os_ba_restart_action_typed 0 1 0 0 1 3 = 1 := by decide
theorem D17_5 : os_boot_access_os_ba_restart_action_typed 0 1 1 1 1 3 = 3 := by decide
theorem D17_6 : os_boot_access_os_ba_restart_action_typed 1 0 0 0 1 3 = 1 := by decide
theorem D17_7 : os_boot_access_os_ba_restart_action_typed 2 0 0 0 1 3 = 0 := by decide
theorem D17_8 : os_boot_access_os_ba_restart_action_typed 1 4 0 0 1 3 = 2 := by decide
theorem D17_9 : os_boot_access_os_ba_restart_action_typed 1 1 0 0 1 1001 = (-1) := by decide
theorem D18_1 : os_boot_access_os_ba_win_count_next_typed 0 0 1000 60000 = 1 := by decide
theorem D18_2 : os_boot_access_os_ba_win_count_next_typed 1 1000 2000 60000 = 2 := by decide
theorem D18_3 : os_boot_access_os_ba_win_count_next_typed 2 1000 61000 60000 = 1 := by decide
theorem D18_4 : os_boot_access_os_ba_win_count_next_typed 65535 1000 2000 60000 = 65535 := by decide
theorem D18_5 : os_boot_access_os_ba_win_count_next_typed 1 3000 2000 60000 = (-1) := by decide
theorem D19_1 : os_boot_access_os_ba_win_start_next_typed 0 0 1000 60000 = 1000 := by decide
theorem D19_2 : os_boot_access_os_ba_win_start_next_typed 1 1000 2000 60000 = 1000 := by decide
theorem D19_3 : os_boot_access_os_ba_win_start_next_typed 2 1000 61000 60000 = 61000 := by decide
theorem D19_4 : os_boot_access_os_ba_win_start_next_typed 1 3000 2000 60000 = (-1) := by decide
theorem D20_1 : os_boot_access_os_ba_backoff_ms_typed 0 100 10000 = 100 := by decide
theorem D20_2 : os_boot_access_os_ba_backoff_ms_typed 3 100 10000 = 800 := by decide
theorem D20_3 : os_boot_access_os_ba_backoff_ms_typed 7 100 10000 = 10000 := by decide
theorem D20_4 : os_boot_access_os_ba_backoff_ms_typed 20 1 4294967295 = 1024 := by decide
theorem D20_5 : os_boot_access_os_ba_backoff_ms_typed 0 10 5 = (-1) := by decide
theorem D21_1 : os_boot_access_os_ba_ks_use_ok_typed 4 1 1 1 64 64 1 1 7 7 64 3 3 1 1 4 2 2 0 = true := by decide
theorem D21_2 : os_boot_access_os_ba_ks_use_ok_typed 4 2 1 1 64 64 1 1 7 7 64 3 3 1 1 4 2 2 0 = false := by decide
theorem D21_3 : os_boot_access_os_ba_ks_use_ok_typed 1 1 0 1 1 0 1 1 7 7 1 3 3 1 1 1 32 32 1 = true := by decide
theorem D21_4 : os_boot_access_os_ba_ks_use_ok_typed 1 1 0 1 1 0 1 1 7 7 1 3 3 1 1 1 32 32 0 = false := by decide
theorem D21_5 : os_boot_access_os_ba_ks_use_ok_typed 4 1 1 1 64 65 1 1 7 7 64 3 3 1 1 4 2 2 0 = false := by decide
theorem D21_6 : os_boot_access_os_ba_ks_use_ok_typed 1 1 0 1 64 64 1 1 7 7 64 3 3 1 1 1 16 16 0 = false := by decide
theorem D22_1 : os_boot_access_os_ba_unlock_gate_typed 0 10 5000 0 1000 600000 0 = 0 := by decide
theorem D22_2 : os_boot_access_os_ba_unlock_gate_typed 3 10 5000 1000 1000 600000 0 = 0 := by decide
theorem D22_3 : os_boot_access_os_ba_unlock_gate_typed 3 10 4999 1000 1000 600000 0 = 1 := by decide
theorem D22_4 : os_boot_access_os_ba_unlock_gate_typed 10 10 5000 1000 1000 600000 1 = 3 := by decide
theorem D22_5 : os_boot_access_os_ba_unlock_gate_typed 10 10 5000 1000 1000 600000 0 = 2 := by decide
theorem D22_6 : os_boot_access_os_ba_unlock_gate_typed 1 10 5000 0 1000 600000 0 = (-1) := by decide
theorem D23_1 : os_boot_access_os_ba_fresh_accept_typed 5 1 0 5 = 0 := by decide
theorem D23_2 : os_boot_access_os_ba_fresh_accept_typed 6 0 1 5 = 1 := by decide
theorem D23_3 : os_boot_access_os_ba_fresh_accept_typed 4503599627370495 1 0 4503599627370495 = 0 := by decide
theorem D23_4 : os_boot_access_os_ba_fresh_accept_typed 5 0 1 5 = (-1) := by decide
theorem D23_5 : os_boot_access_os_ba_fresh_accept_typed 6 0 0 5 = (-1) := by decide
theorem D23_6 : os_boot_access_os_ba_fresh_accept_typed 7 0 1 5 = (-1) := by decide
theorem D23_7 : os_boot_access_os_ba_fresh_accept_typed 4 1 0 5 = (-1) := by decide
theorem D23_8 : os_boot_access_os_ba_fresh_accept_typed 0 0 1 4503599627370495 = (-1) := by decide
theorem D24_1 : os_boot_access_os_ba_tier_bit_typed 0 = 1 := by decide
theorem D24_2 : os_boot_access_os_ba_tier_bit_typed 1 = 2 := by decide
theorem D24_3 : os_boot_access_os_ba_tier_bit_typed 2 = 4 := by decide
theorem D24_4 : os_boot_access_os_ba_tier_bit_typed 3 = 8 := by decide
theorem D24_5 : os_boot_access_os_ba_tier_bit_typed 4 = 16 := by decide
theorem D24_6 : os_boot_access_os_ba_tier_bit_typed 5 = 32 := by decide
theorem D24_7 : os_boot_access_os_ba_tier_bit_typed 6 = 64 := by decide
theorem D24_8 : os_boot_access_os_ba_tier_bit_typed 7 = (-1) := by decide
theorem D24_9 : os_boot_access_os_ba_tier_bit_typed (-1) = (-1) := by decide

-- Root 6 branch witnesses: every choice branch, including active-B and fallback to recovery A

theorem W6_active_b : os_boot_access_os_ba_slot_choice_typed 0 1 2 3 1 2 3 1 0 1 1 = 1 := by decide
theorem W6_fallback_a : os_boot_access_os_ba_slot_choice_typed 0 1 2 3 1 0 0 0 0 1 1 = 0 := by decide
theorem W6_fallback_recovery_a : os_boot_access_os_ba_slot_choice_typed 0 1 1 0 1 0 0 0 0 1 1 = 2 := by decide
theorem W6_force_recovery_pref_b : os_boot_access_os_ba_slot_choice_typed 1 0 2 3 1 2 3 1 1 1 1 = 3 := by decide
theorem W6_recovery_other_a : os_boot_access_os_ba_slot_choice_typed 0 0 1 0 1 0 0 0 1 1 0 = 2 := by decide
theorem W6_active_a_over_b : os_boot_access_os_ba_slot_choice_typed 0 0 2 3 1 2 3 1 0 1 1 = 0 := by decide
theorem W6_fallback_recovery_halt : os_boot_access_os_ba_slot_choice_typed 0 1 1 0 1 0 0 0 1 0 0 = 4 := by decide

-- Supplementary witnesses: KFAILED from an out-of-range state is still rejected (root 16 [range state]),
-- and release and update admission accept the inclusive lower floor bound 0 (roots 3 and 4).

theorem W16_range_state_kfailed : os_boot_access_os_ba_svc_step_typed 7 7 0 = (-1) := by decide
theorem W3_floor_zero : os_boot_access_os_ba_release_admit_core_typed 1 1 0 0 0 1 1 1 1 1 0 64 1 1 1 1 1 1 = true := by decide
theorem W4_floor_zero : os_boot_access_os_ba_update_admit_core_typed 1 1 0 0 0 1 1 1 1 1 0 64 1 1 1 1 1 1 2 1 1 1 1 = true := by decide

#print axioms OsBootAccessSafety.aFxWrap_of_inFix61
#print axioms OsBootAccessSafety.aFxWrap_inFix61
#print axioms OsBootAccessSafety.wrap_and
#print axioms OsBootAccessSafety.wrap_add
#print axioms OsBootAccessSafety.wrap_sub
#print axioms OsBootAccessSafety.wrap_mul
#print axioms OsBootAccessSafety.add_exact
#print axioms OsBootAccessSafety.sub_exact
#print axioms OsBootAccessSafety.mul_exact
#print axioms OsBootAccessSafety.dite_false_true
#print axioms OsBootAccessSafety.dite_true_else
#print axioms OsBootAccessSafety.wrap_0
#print axioms OsBootAccessSafety.wrap_1
#print axioms OsBootAccessSafety.wrap_2
#print axioms OsBootAccessSafety.wrap_3
#print axioms OsBootAccessSafety.wrap_4
#print axioms OsBootAccessSafety.wrap_5
#print axioms OsBootAccessSafety.wrap_6
#print axioms OsBootAccessSafety.wrap_7
#print axioms OsBootAccessSafety.wrap_8
#print axioms OsBootAccessSafety.wrap_9
#print axioms OsBootAccessSafety.wrap_10
#print axioms OsBootAccessSafety.wrap_15
#print axioms OsBootAccessSafety.wrap_16
#print axioms OsBootAccessSafety.wrap_31
#print axioms OsBootAccessSafety.wrap_32
#print axioms OsBootAccessSafety.wrap_63
#print axioms OsBootAccessSafety.wrap_127
#print axioms OsBootAccessSafety.wrap_1000
#print axioms OsBootAccessSafety.wrap_1024
#print axioms OsBootAccessSafety.wrap_4095
#print axioms OsBootAccessSafety.wrap_4096
#print axioms OsBootAccessSafety.wrap_65535
#print axioms OsBootAccessSafety.wrap_1048574
#print axioms OsBootAccessSafety.wrap_4294967295
#print axioms OsBootAccessSafety.wrap_4503599627370495
#print axioms OsBootAccessSafety.B0_r1
#print axioms OsBootAccessSafety.B0_r2
#print axioms OsBootAccessSafety.B0_r3
#print axioms OsBootAccessSafety.B0_r4
#print axioms OsBootAccessSafety.B0_r5
#print axioms OsBootAccessSafety.B0_r6
#print axioms OsBootAccessSafety.B0_r7
#print axioms OsBootAccessSafety.B0_r8
#print axioms OsBootAccessSafety.B0_r9
#print axioms OsBootAccessSafety.B0_r10
#print axioms OsBootAccessSafety.B0_r11
#print axioms OsBootAccessSafety.B0_r12
#print axioms OsBootAccessSafety.B0_r13
#print axioms OsBootAccessSafety.B0_r14
#print axioms OsBootAccessSafety.B0_r15
#print axioms OsBootAccessSafety.B0_r16
#print axioms OsBootAccessSafety.B0_r17
#print axioms OsBootAccessSafety.B0_r18
#print axioms OsBootAccessSafety.B0_r19
#print axioms OsBootAccessSafety.B0_r20
#print axioms OsBootAccessSafety.B0_r21
#print axioms OsBootAccessSafety.B0_r22
#print axioms OsBootAccessSafety.B0_r23
#print axioms OsBootAccessSafety.tier_bit_cases
#print axioms OsBootAccessSafety.wrap_tier
#print axioms OsBootAccessSafety.pow2_cases
#print axioms OsBootAccessSafety.recovery_choice_cases
#print axioms OsBootAccessSafety.exit_state_cases
#print axioms OsBootAccessSafety.pow2_spec
#print axioms OsBootAccessSafety.pow2_ge10
#print axioms OsBootAccessSafety.pow2_fin_mono
#print axioms OsBootAccessSafety.pow2_min10
#print axioms OsBootAccessSafety.pow2_mono
#print axioms OsBootAccessSafety.pow2_zero
#print axioms OsBootAccessSafety.pow2_bounds
#print axioms OsBootAccessSafety.backoff_spec
#print axioms OsBootAccessSafety.B17_backoff
#print axioms OsBootAccessSafety.backoff_neg_or_bounds
#print axioms OsBootAccessSafety.wrap_backoff
#print axioms OsBootAccessSafety.tier_bit_spec
#print axioms OsBootAccessSafety.B0_r24
#print axioms OsBootAccessSafety.tier_fin_inj
#print axioms OsBootAccessSafety.tier_fin_vals
#print axioms OsBootAccessSafety.B21_tier_bit
#print axioms OsBootAccessSafety.inFix61_zero
#print axioms OsBootAccessSafety.unlock_spec
#print axioms OsBootAccessSafety.B19_unlock_gate
#print axioms OsBootAccessSafety.B1_release_admission
#print axioms OsBootAccessSafety.B2_update_newer_and_schema
#print axioms OsBootAccessSafety.B3_choice_sound
#print axioms OsBootAccessSafety.B5_active_preferred
#print axioms OsBootAccessSafety.B6_fallback_complete
#print axioms OsBootAccessSafety.B7_bad_only_failed_trial
#print axioms OsBootAccessSafety.B8_health
#print axioms OsBootAccessSafety.B9_floor
#print axioms OsBootAccessSafety.inFix61_one
#print axioms OsBootAccessSafety.B10_rotation
#print axioms OsBootAccessSafety.and_small
#print axioms OsBootAccessSafety.and_sub_zero
#print axioms OsBootAccessSafety.B11_fs_grant
#print axioms OsBootAccessSafety.B12_net_grant
#print axioms OsBootAccessSafety.B13_install_policy
#print axioms OsBootAccessSafety.B14_launch
#print axioms OsBootAccessSafety.B18_keystore_gate
#print axioms OsBootAccessSafety.B20_freshness
#print axioms OsBootAccessSafety.inFix61_of_range
#print axioms OsBootAccessSafety.dom_alloc_elim
#print axioms OsBootAccessSafety.alloc_step_inv
#print axioms OsBootAccessSafety.alloc_fold_inv
#print axioms OsBootAccessSafety.B15_app_ids_never_reused
#print axioms OsBootAccessSafety.bootable_elim
#print axioms OsBootAccessSafety.candBit_range
#print axioms OsBootAccessSafety.markBad_range
#print axioms OsBootAccessSafety.tr_step_inv
#print axioms OsBootAccessSafety.tr_fold_inv
#print axioms OsBootAccessSafety.B4_tries_bounded
#print axioms OsBootAccessSafety.bit01
#print axioms OsBootAccessSafety.choice_range
#print axioms OsBootAccessSafety.drop_bit
#print axioms OsBootAccessSafety.loop_bound
#print axioms OsBootAccessSafety.B22_choice_calls_bounded
#print axioms OsBootAccessSafety.win_facts
#print axioms OsBootAccessSafety.restart_facts
#print axioms OsBootAccessSafety.svc_fin1
#print axioms OsBootAccessSafety.svc_fin2
#print axioms OsBootAccessSafety.svc_fin3
#print axioms OsBootAccessSafety.svc_facts
#print axioms OsBootAccessSafety.rw_step_inv
#print axioms OsBootAccessSafety.rw_fold_inv
#print axioms OsBootAccessSafety.B16_restart_and_quarantine
#print axioms OsBootAccessSafety.B0_deny_by_default
#print axioms OsBootAccessSafety.D1_1
#print axioms OsBootAccessSafety.D1_2
#print axioms OsBootAccessSafety.D1_3
#print axioms OsBootAccessSafety.D1_4
#print axioms OsBootAccessSafety.D2_1
#print axioms OsBootAccessSafety.D2_2
#print axioms OsBootAccessSafety.D2_3
#print axioms OsBootAccessSafety.D3_1
#print axioms OsBootAccessSafety.D3_2
#print axioms OsBootAccessSafety.D3_3
#print axioms OsBootAccessSafety.D3_4
#print axioms OsBootAccessSafety.D3_5
#print axioms OsBootAccessSafety.D3_6
#print axioms OsBootAccessSafety.D3_7
#print axioms OsBootAccessSafety.D4_1
#print axioms OsBootAccessSafety.D4_2
#print axioms OsBootAccessSafety.D4_3
#print axioms OsBootAccessSafety.D4_4
#print axioms OsBootAccessSafety.D5_1
#print axioms OsBootAccessSafety.D5_2
#print axioms OsBootAccessSafety.D5_3
#print axioms OsBootAccessSafety.D5_4
#print axioms OsBootAccessSafety.D5_5
#print axioms OsBootAccessSafety.D6_1
#print axioms OsBootAccessSafety.D6_2
#print axioms OsBootAccessSafety.D6_3
#print axioms OsBootAccessSafety.D6_4
#print axioms OsBootAccessSafety.D6_5
#print axioms OsBootAccessSafety.D6_6
#print axioms OsBootAccessSafety.D6_7
#print axioms OsBootAccessSafety.D6_8
#print axioms OsBootAccessSafety.D7_1
#print axioms OsBootAccessSafety.D7_2
#print axioms OsBootAccessSafety.D7_3
#print axioms OsBootAccessSafety.D7_4
#print axioms OsBootAccessSafety.D8_1
#print axioms OsBootAccessSafety.D8_2
#print axioms OsBootAccessSafety.D8_3
#print axioms OsBootAccessSafety.D8_4
#print axioms OsBootAccessSafety.D8_5
#print axioms OsBootAccessSafety.D9_1
#print axioms OsBootAccessSafety.D9_2
#print axioms OsBootAccessSafety.D9_3
#print axioms OsBootAccessSafety.D9_4
#print axioms OsBootAccessSafety.D9_5
#print axioms OsBootAccessSafety.D10_1
#print axioms OsBootAccessSafety.D10_2
#print axioms OsBootAccessSafety.D10_3
#print axioms OsBootAccessSafety.D10_4
#print axioms OsBootAccessSafety.D10_5
#print axioms OsBootAccessSafety.D11_1
#print axioms OsBootAccessSafety.D11_2
#print axioms OsBootAccessSafety.D11_3
#print axioms OsBootAccessSafety.D11_4
#print axioms OsBootAccessSafety.D11_5
#print axioms OsBootAccessSafety.D11_6
#print axioms OsBootAccessSafety.D12_1
#print axioms OsBootAccessSafety.D12_2
#print axioms OsBootAccessSafety.D12_3
#print axioms OsBootAccessSafety.D12_4
#print axioms OsBootAccessSafety.D12_5
#print axioms OsBootAccessSafety.D12_6
#print axioms OsBootAccessSafety.D12_7
#print axioms OsBootAccessSafety.D12_8
#print axioms OsBootAccessSafety.D12_9
#print axioms OsBootAccessSafety.D12_10
#print axioms OsBootAccessSafety.D12_11
#print axioms OsBootAccessSafety.D12_12
#print axioms OsBootAccessSafety.D12_13
#print axioms OsBootAccessSafety.D12_14
#print axioms OsBootAccessSafety.D12_15
#print axioms OsBootAccessSafety.D12_16
#print axioms OsBootAccessSafety.D13_1
#print axioms OsBootAccessSafety.D13_2
#print axioms OsBootAccessSafety.D13_3
#print axioms OsBootAccessSafety.D13_4
#print axioms OsBootAccessSafety.D13_5
#print axioms OsBootAccessSafety.D13_6
#print axioms OsBootAccessSafety.D13_7
#print axioms OsBootAccessSafety.D13_8
#print axioms OsBootAccessSafety.D13_9
#print axioms OsBootAccessSafety.D13_10
#print axioms OsBootAccessSafety.D14_1
#print axioms OsBootAccessSafety.D14_2
#print axioms OsBootAccessSafety.D14_3
#print axioms OsBootAccessSafety.D14_4
#print axioms OsBootAccessSafety.D14_5
#print axioms OsBootAccessSafety.D14_6
#print axioms OsBootAccessSafety.D14_7
#print axioms OsBootAccessSafety.D15_1
#print axioms OsBootAccessSafety.D15_2
#print axioms OsBootAccessSafety.D15_3
#print axioms OsBootAccessSafety.D15_4
#print axioms OsBootAccessSafety.D16_1
#print axioms OsBootAccessSafety.D16_2
#print axioms OsBootAccessSafety.D16_3
#print axioms OsBootAccessSafety.D16_4
#print axioms OsBootAccessSafety.D16_5
#print axioms OsBootAccessSafety.D16_6
#print axioms OsBootAccessSafety.D16_7
#print axioms OsBootAccessSafety.D16_8
#print axioms OsBootAccessSafety.D16_9
#print axioms OsBootAccessSafety.D16_10
#print axioms OsBootAccessSafety.D16_11
#print axioms OsBootAccessSafety.D16_12
#print axioms OsBootAccessSafety.D16_13
#print axioms OsBootAccessSafety.D16_14
#print axioms OsBootAccessSafety.D16_15
#print axioms OsBootAccessSafety.D16_16
#print axioms OsBootAccessSafety.D17_1
#print axioms OsBootAccessSafety.D17_2
#print axioms OsBootAccessSafety.D17_3
#print axioms OsBootAccessSafety.D17_4
#print axioms OsBootAccessSafety.D17_5
#print axioms OsBootAccessSafety.D17_6
#print axioms OsBootAccessSafety.D17_7
#print axioms OsBootAccessSafety.D17_8
#print axioms OsBootAccessSafety.D17_9
#print axioms OsBootAccessSafety.D18_1
#print axioms OsBootAccessSafety.D18_2
#print axioms OsBootAccessSafety.D18_3
#print axioms OsBootAccessSafety.D18_4
#print axioms OsBootAccessSafety.D18_5
#print axioms OsBootAccessSafety.D19_1
#print axioms OsBootAccessSafety.D19_2
#print axioms OsBootAccessSafety.D19_3
#print axioms OsBootAccessSafety.D19_4
#print axioms OsBootAccessSafety.D20_1
#print axioms OsBootAccessSafety.D20_2
#print axioms OsBootAccessSafety.D20_3
#print axioms OsBootAccessSafety.D20_4
#print axioms OsBootAccessSafety.D20_5
#print axioms OsBootAccessSafety.D21_1
#print axioms OsBootAccessSafety.D21_2
#print axioms OsBootAccessSafety.D21_3
#print axioms OsBootAccessSafety.D21_4
#print axioms OsBootAccessSafety.D21_5
#print axioms OsBootAccessSafety.D21_6
#print axioms OsBootAccessSafety.D22_1
#print axioms OsBootAccessSafety.D22_2
#print axioms OsBootAccessSafety.D22_3
#print axioms OsBootAccessSafety.D22_4
#print axioms OsBootAccessSafety.D22_5
#print axioms OsBootAccessSafety.D22_6
#print axioms OsBootAccessSafety.D23_1
#print axioms OsBootAccessSafety.D23_2
#print axioms OsBootAccessSafety.D23_3
#print axioms OsBootAccessSafety.D23_4
#print axioms OsBootAccessSafety.D23_5
#print axioms OsBootAccessSafety.D23_6
#print axioms OsBootAccessSafety.D23_7
#print axioms OsBootAccessSafety.D23_8
#print axioms OsBootAccessSafety.D24_1
#print axioms OsBootAccessSafety.D24_2
#print axioms OsBootAccessSafety.D24_3
#print axioms OsBootAccessSafety.D24_4
#print axioms OsBootAccessSafety.D24_5
#print axioms OsBootAccessSafety.D24_6
#print axioms OsBootAccessSafety.D24_7
#print axioms OsBootAccessSafety.D24_8
#print axioms OsBootAccessSafety.D24_9
#print axioms OsBootAccessSafety.W6_active_b
#print axioms OsBootAccessSafety.W6_fallback_a
#print axioms OsBootAccessSafety.W6_fallback_recovery_a
#print axioms OsBootAccessSafety.W6_force_recovery_pref_b
#print axioms OsBootAccessSafety.W6_recovery_other_a
#print axioms OsBootAccessSafety.W6_active_a_over_b
#print axioms OsBootAccessSafety.W6_fallback_recovery_halt
#print axioms OsBootAccessSafety.W16_range_state_kfailed
#print axioms OsBootAccessSafety.W3_floor_zero
#print axioms OsBootAccessSafety.W4_floor_zero

end OsBootAccessSafety
