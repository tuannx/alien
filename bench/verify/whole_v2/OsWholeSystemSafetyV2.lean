-- @alien-proof: extracted
/-
  OsWholeSystemSafetyV2: universal Lean 4.36.0 theorems W5-V2 bridges and W7..W9 of the Whole-OS Composed
  Proven Access V2 layer (AOSW2), proved directly over the mechanically extracted 7-subsystem composition
  OsWholeSystemExtracted (generated from lib/os/whole_access.aln by build/alien-lean;
  docs/ALIEN-OS-WHOLE-ACCESS-V2-DESIGN.md Sections 4 and 5).
  Init-only Lean 4.36.0, zero sorry, no user-declared axioms, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsWholeSystemExtracted
import OsAccessExtracted
import OsNetWlExtracted
import OsVaultExtracted
import OsAccessSafety
open AlienPrelude

namespace OsWholeSystemSafetyV2

open OsWholeSystemExtracted
open OsAccessSafety (inFix61)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

private theorem wrap {n : Int} (h : inFix61 n) : aFxWrap n = n := OsAccessSafety.aFxWrap_of_inFix61 h
private theorem fix_of {n : Int} (h1 : -1152921504606846976 <= n) (h2 : n <= 1152921504606846975) : inFix61 n :=
  And.intro h1 h2
private theorem wrap_and (a b : Int) : aFxWrap (aFxAndInt a b) = aFxAndInt a b := OsAccessSafety.aFxWrap_aFxAndInt a b

private theorem dite_f {P : Prop} [Decidable P] {t : Bool} :
    ((if _h : P then t else false) = true) <-> (P /\ t = true) := by
  by_cases h : P <;> simp [h]

private theorem dite_t {P : Prop} [Decidable P] {t : Bool} :
    ((if _h : P then true else t) = true) <-> (P \/ t = true) := by
  by_cases h : P <;> simp [h]

private theorem fxand_zero_left (x : Int) : aFxAndInt 0 x = 0 := by
  unfold aFxAndInt
  have h0 : (Int.emod 0 aFxModVal).toNat = 0 := by decide
  rw [h0]
  have hz : (0 : Nat) &&& (x.emod aFxModVal).toNat = 0 := Nat.zero_and _
  rw [hz]
  decide

-- Small literal wrap table (proved by decide, zero axioms).
private theorem w_m1 : aFxWrap (-1) = -1 := by decide
private theorem w_0 : aFxWrap 0 = 0 := by decide
private theorem w_1 : aFxWrap 1 = 1 := by decide
private theorem w_2 : aFxWrap 2 = 2 := by decide
private theorem w_3 : aFxWrap 3 = 3 := by decide
private theorem w_4 : aFxWrap 4 = 4 := by decide
private theorem w_5 : aFxWrap 5 = 5 := by decide
private theorem w_6 : aFxWrap 6 = 6 := by decide
private theorem w_7 : aFxWrap 7 = 7 := by decide
private theorem w_8 : aFxWrap 8 = 8 := by decide
private theorem w_9 : aFxWrap 9 = 9 := by decide
private theorem w_10 : aFxWrap 10 = 10 := by decide
private theorem w_11 : aFxWrap 11 = 11 := by decide
private theorem w_13 : aFxWrap 13 = 13 := by decide
private theorem w_14 : aFxWrap 14 = 14 := by decide
private theorem w_16 : aFxWrap 16 = 16 := by decide
private theorem w_17 : aFxWrap 17 = 17 := by decide
private theorem w_18 : aFxWrap 18 = 18 := by decide
private theorem w_19 : aFxWrap 19 = 19 := by decide
private theorem w_43 : aFxWrap 43 = 43 := by decide
private theorem w_63 : aFxWrap 63 = 63 := by decide
private theorem w_64 : aFxWrap 64 = 64 := by decide
private theorem w_256 : aFxWrap 256 = 256 := by decide
private theorem w_262144 : aFxWrap 262144 = 262144 := by decide
private theorem w_1048575 : aFxWrap 1048575 = 1048575 := by decide
private theorem w_2097152 : aFxWrap 2097152 = 2097152 := by decide
private theorem w_4194304 : aFxWrap 4194304 = 4194304 := by decide
private theorem w_6746144 : aFxWrap 6746144 = 6746144 := by decide
private theorem w_8388608 : aFxWrap 8388608 = 8388608 := by decide
private theorem w_12578879 : aFxWrap 12578879 = 12578879 := by decide
private theorem w_12845056 : aFxWrap 12845056 = 12845056 := by decide
private theorem w_14614520 : aFxWrap 14614520 = 14614520 := by decide
private theorem w_14680064 : aFxWrap 14680064 = 14680064 := by decide
private theorem w_16453631 : aFxWrap 16453631 = 16453631 := by decide
private theorem w_16777215 : aFxWrap 16777215 = 16777215 := by decide
private theorem w_max52 : aFxWrap 4503599627370495 = 4503599627370495 := by decide

-- ===========================================================================
-- 1. W5-V2: definitional rfl bridges for all new copied kernel _typed defs
-- ===========================================================================

theorem bridge_os_access_os_acc_fs_target_ok :
    OsWholeSystemExtracted.os_access_os_acc_fs_target_ok_typed = OsAccessExtracted.os_acc_fs_target_ok_typed := rfl

theorem bridge_os_access_os_acc_fs_op_ok :
    OsWholeSystemExtracted.os_access_os_acc_fs_op_ok_typed = OsAccessExtracted.os_acc_fs_op_ok_typed := rfl

theorem bridge_os_access_os_acc_fs_allowed_core :
    OsWholeSystemExtracted.os_access_os_acc_fs_allowed_core_typed = OsAccessExtracted.os_acc_fs_allowed_core_typed := rfl

theorem bridge_os_net_wl_access_os_wl_valid_id_p :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_valid_id_p_typed = OsNetWlExtracted.os_net_wl_access_os_wl_valid_id_p_typed := rfl

theorem bridge_os_net_wl_access_os_wl_valid_ts_p :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_valid_ts_p_typed = OsNetWlExtracted.os_net_wl_access_os_wl_valid_ts_p_typed := rfl

theorem bridge_os_net_wl_access_os_wl_flag_p :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_flag_p_typed = OsNetWlExtracted.os_net_wl_access_os_wl_flag_p_typed := rfl

theorem bridge_os_net_wl_access_os_wl_lease_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_lease_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_lease_ok_typed := rfl

theorem bridge_os_net_wl_access_os_wl_rfkill_clear_p :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_rfkill_clear_p_typed = OsNetWlExtracted.os_net_wl_access_os_wl_rfkill_clear_p_typed := rfl

theorem bridge_os_net_wl_access_os_wl_driver_role_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_driver_role_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_driver_role_ok_typed := rfl

theorem bridge_os_net_wl_access_os_wl_scan_admit_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_scan_admit_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_scan_admit_ok_typed := rfl

theorem bridge_os_net_wl_access_os_wl_ble_att_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_ble_att_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_ble_att_ok_typed := rfl

theorem bridge_os_net_wl_access_os_wl_wpan_tx_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_wpan_tx_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_wpan_tx_ok_typed := rfl

theorem bridge_os_net_wl_access_os_wl_wwan_pdn_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_wwan_pdn_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_wwan_pdn_ok_typed := rfl

theorem bridge_os_net_wl_access_os_wl_route_ifc_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_route_ifc_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_route_ifc_ok_typed := rfl

theorem bridge_os_net_wl_access_os_wl_tx_emit_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_tx_emit_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_tx_emit_ok_typed := rfl

theorem bridge_os_net_wl_access_os_wl_profile_matrix_ok :
    OsWholeSystemExtracted.os_net_wl_access_os_wl_profile_matrix_ok_typed = OsNetWlExtracted.os_net_wl_access_os_wl_profile_matrix_ok_typed := rfl

theorem bridge_os_vault_access_os_vlt_valid_id_p :
    OsWholeSystemExtracted.os_vault_access_os_vlt_valid_id_p_typed = OsVaultExtracted.os_vault_access_os_vlt_valid_id_p_typed := rfl

theorem bridge_os_vault_access_os_vlt_flag_p :
    OsWholeSystemExtracted.os_vault_access_os_vlt_flag_p_typed = OsVaultExtracted.os_vault_access_os_vlt_flag_p_typed := rfl

theorem bridge_os_vault_access_os_vlt_lease_time_ok :
    OsWholeSystemExtracted.os_vault_access_os_vlt_lease_time_ok_typed = OsVaultExtracted.os_vault_access_os_vlt_lease_time_ok_typed := rfl

theorem bridge_os_vault_access_os_vlt_action_receipt_ok :
    OsWholeSystemExtracted.os_vault_access_os_vlt_action_receipt_ok_typed = OsVaultExtracted.os_vault_access_os_vlt_action_receipt_ok_typed := rfl

theorem bridge_os_vault_access_os_vlt_state_unlocked_ok :
    OsWholeSystemExtracted.os_vault_access_os_vlt_state_unlocked_ok_typed = OsVaultExtracted.os_vault_access_os_vlt_state_unlocked_ok_typed := rfl

theorem bridge_os_vault_access_os_vlt_reveal_ok :
    OsWholeSystemExtracted.os_vault_access_os_vlt_reveal_ok_typed = OsVaultExtracted.os_vault_access_os_vlt_reveal_ok_typed := rfl

theorem bridge_os_vault_access_os_vlt_lease_live_ok :
    OsWholeSystemExtracted.os_vault_access_os_vlt_lease_live_ok_typed = OsVaultExtracted.os_vault_access_os_vlt_lease_live_ok_typed := rfl

theorem bridge_os_vault_access_os_vlt_os_cred_use_ok :
    OsWholeSystemExtracted.os_vault_access_os_vlt_os_cred_use_ok_typed = OsVaultExtracted.os_vault_access_os_vlt_os_cred_use_ok_typed := rfl

theorem bridge_os_vault_access_os_vlt_profile_matrix_ok :
    OsWholeSystemExtracted.os_vault_access_os_vlt_profile_matrix_ok_typed = OsVaultExtracted.os_vault_access_os_vlt_profile_matrix_ok_typed := rfl

theorem bridge_os_vault_access_os_vlt_publish_commit_ok :
    OsWholeSystemExtracted.os_vault_access_os_vlt_publish_commit_ok_typed = OsVaultExtracted.os_vault_access_os_vlt_publish_commit_ok_typed := rfl

-- ===========================================================================
-- 2. Named 24-bit Mask Algebra Derivations (Section 5.1)
-- ===========================================================================

def wcMaskFs : Int := 1 + 2 + 4
def wcMaskNet : Int := 8 + 16 + 32
def wcMaskUi : Int := 64 + 128 + 256 + 512 + 1024 + 2048
def wcMaskDev : Int := 4096 + 8192 + 16384 + 32768
def wcMaskKs : Int := 65536 + 131072
def wcMaskWl : Int := 262144 + 524288 + 1048576
def wcMaskVlt : Int := 2097152 + 4194304 + 8388608
def wcHeldV2Max : Int := 16777215

theorem mask_partition_total :
    wcMaskFs + wcMaskNet + wcMaskUi + wcMaskDev + wcMaskKs + wcMaskWl + wcMaskVlt = wcHeldV2Max := rfl

theorem mask_v2_priv_eq :
    192544 + 262144 + 2097152 + 4194304 = (6746144 : Int) := rfl

theorem mask_wl_drv_forbid_eq :
    wcMaskFs + wcMaskNet + wcMaskUi + wcMaskKs + 524288 + 1048576 + wcMaskVlt = (16453631 : Int) /\
    16453631 + wcMaskDev + 262144 = wcHeldV2Max := by decide

theorem mask_vlt_spc_forbid_eq :
    wcMaskNet + wcMaskUi + wcMaskDev + 131072 + wcMaskWl + 4194304 + 8388608 = (14614520 : Int) /\
    14614520 + wcMaskFs + 65536 + 2097152 = wcHeldV2Max := by decide

theorem mask_vlt_ui_forbid_eq :
    wcMaskFs + wcMaskNet + wcMaskDev + wcMaskKs + wcMaskWl + 2097152 + 8388608 = (12578879 : Int) /\
    12578879 + wcMaskUi + 4194304 = wcHeldV2Max := by decide

theorem mask_vlt_os_forbid_eq :
    262144 + 4194304 + 8388608 = (12845056 : Int) := rfl

-- ===========================================================================
-- 3. W7: Wireless Cross-Subsystem Containment
-- ===========================================================================

theorem W7a_wl_driver_isolation
    (dom held netRecv iso : Int)
    (hdom : inFix61 dom) (hheld : inFix61 held) (hnet : inFix61 netRecv) (hiso : inFix61 iso)
    (hok : os_whole_access_os_wc_wl_driver_containment_ok_typed dom held netRecv iso = true) :
    33 <= dom /\ dom <= 48 /\ dom ≠ 43 /\
    0 <= held /\ held <= 16777215 /\
    aFxAndInt held 262144 = 262144 /\ aFxAndInt held 16453631 = 0 /\
    netRecv = 0 /\ iso = 1 := by
  unfold os_whole_access_os_wc_wl_driver_containment_ok_typed at hok
  unfold os_net_wl_access_os_wl_driver_role_ok_typed at hok
  have w_33 : aFxWrap 33 = 33 := by decide
  have w_48 : aFxWrap 48 = 48 := by decide
  simp only [dite_f, os_whole_access_os_wc_held_v2_valid_p_typed,
             os_net_wl_access_os_wl_valid_id_p_typed,
             wrap hdom, wrap hheld, wrap hnet, wrap hiso, wrap_and,
             w_0, w_1, w_17, w_33, w_43, w_48, w_262144, w_16453631, w_16777215, w_max52,
             Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨hh0, hh1⟩, h33, h48, h43, hrad, hforb, hrole⟩
  rcases hrole with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hnr⟩, his⟩
  exact ⟨h33, h48, h43, hh0, hh1, hrad, hforb, hnr, his⟩

private theorem wired_profile_forces_flags0 (p fl : Int)
    (hp : p <= 4) (hpin : inFix61 p) (hfl : inFix61 fl)
    (hmat : os_net_wl_access_os_wl_profile_matrix_ok_typed p fl = true) :
    fl = 0 := by
  simp only [os_net_wl_access_os_wl_profile_matrix_ok_typed, wrap hpin, wrap hfl, w_0, w_4,
             Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmat
  rcases hmat with ⟨_, hgt | hzero⟩
  · omega
  · exact hzero

private theorem wired_tier_matrix_forces_flags0 (tier fl : Int) (hfl : inFix61 fl)
    (ht : tier = 0 \/ tier = 1 \/ tier = 2 \/ tier = 3 \/ tier = 4 \/ tier = 5 \/
          tier = 7 \/ tier = 8 \/ tier = 9 \/ tier = 10 \/ tier = 11)
    (hmat : os_net_wl_access_os_wl_profile_matrix_ok_typed
              (os_whole_access_os_wc_tier_wl_profile_typed tier) fl = true) :
    fl = 0 := by
  have hp : inFix61 (os_whole_access_os_wc_tier_wl_profile_typed tier) /\
            os_whole_access_os_wc_tier_wl_profile_typed tier <= 4 := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fix_of (by decide) (by decide), by decide⟩
  exact wired_profile_forces_flags0 _ fl hp.2 hp.1 hfl hmat

theorem W7b_wl_wired_wasm_zero_tx
    (tier fl reqBit dom held nr iso rf rst quar tl ph cc fwq ri lri att latt rfe lrfe lg llg lu sp ue er ers lok lam llam din rz rtls : Int)
    (hfl : inFix61 fl)
    (ht : tier = 0 \/ tier = 1 \/ tier = 2 \/ tier = 3 \/ tier = 4 \/ tier = 5 \/
          tier = 7 \/ tier = 8 \/ tier = 9 \/ tier = 10 \/ tier = 11) :
    os_whole_access_os_wc_wl_tx_route_ok_typed tier fl reqBit dom held nr iso rf rst quar tl ph cc fwq
      ri lri att latt rfe lrfe lg llg lu sp ue er ers lok lam llam din rz rtls = false := by
  cases hE : os_whole_access_os_wc_wl_tx_route_ok_typed tier fl reqBit dom held nr iso rf rst quar tl ph cc fwq
      ri lri att latt rfe lrfe lg llg lu sp ue er ers lok lam llam din rz rtls
  · rfl
  · unfold os_whole_access_os_wc_wl_tx_route_ok_typed at hE
    dsimp only at hE
    simp only [dite_f, Bool.or_eq_true, decide_eq_true_eq] at hE
    rcases hE with ⟨hmat, hrb, hand, _⟩
    have hfl0 : fl = 0 := wired_tier_matrix_forces_flags0 tier fl hfl ht hmat
    subst hfl0
    rw [fxand_zero_left, w_0] at hand
    rcases hrb with ((h1 | h2) | h4) | h8
    · rw [h1, w_1] at hand; omega
    · rw [h2, w_2] at hand; omega
    · rw [h4, w_4] at hand; omega
    · rw [h8, w_8] at hand; omega

theorem W7b_wl_wired_wasm_zero_scan
    (tier fl dom held rst tl b lb r lr a la pg lpg se lse sep lsep rp lrp dp ldp now exp lc lq lrb ui rf q : Int)
    (hfl : inFix61 fl)
    (ht : tier = 0 \/ tier = 1 \/ tier = 2 \/ tier = 3 \/ tier = 4 \/ tier = 5 \/
          tier = 7 \/ tier = 8 \/ tier = 9 \/ tier = 10 \/ tier = 11) :
    os_whole_access_os_wc_wl_scan_gate_ok_typed tier fl dom held rst tl b lb r lr a la pg lpg se lse sep lsep
      rp lrp dp ldp now exp lc lq lrb ui rf q = false := by
  cases hE : os_whole_access_os_wc_wl_scan_gate_ok_typed tier fl dom held rst tl b lb r lr a la pg lpg se lse sep lsep
      rp lrp dp ldp now exp lc lq lrb ui rf q
  · rfl
  · unfold os_whole_access_os_wc_wl_scan_gate_ok_typed at hE
    simp only [dite_f] at hE
    have hfl0 := wired_tier_matrix_forces_flags0 tier fl hfl ht hE.1
    subst hfl0
    have hbad := hE.2.1; revert hbad; decide

theorem W7b_wl_wired_wasm_zero_wpan
    (tier fl dom held nr iso rst tl a la rfe lrfe sl rsl tfc ptc kp pm pk rf q : Int)
    (hfl : inFix61 fl)
    (ht : tier = 0 \/ tier = 1 \/ tier = 2 \/ tier = 3 \/ tier = 4 \/ tier = 5 \/
          tier = 7 \/ tier = 8 \/ tier = 9 \/ tier = 10 \/ tier = 11) :
    os_whole_access_os_wc_wl_wpan_gate_ok_typed tier fl dom held nr iso rst tl a la rfe lrfe sl rsl tfc ptc kp pm pk rf q = false := by
  cases hE : os_whole_access_os_wc_wl_wpan_gate_ok_typed tier fl dom held nr iso rst tl a la rfe lrfe sl rsl tfc ptc kp pm pk rf q
  · rfl
  · unfold os_whole_access_os_wc_wl_wpan_gate_ok_typed at hE
    simp only [dite_f] at hE
    have hfl0 := wired_tier_matrix_forces_flags0 tier fl hfl ht hE.1
    subst hfl0
    have hbad := hE.2.1; revert hbad; decide

theorem W7b_wl_wired_wasm_zero_wwan
    (tier fl dom held nr iso rst tl a la rfe lrfe apn bc reg ra rc pm rg lrg pg lpg pf bu pl mq mtu din rz rtls rf q : Int)
    (hfl : inFix61 fl)
    (ht : tier = 0 \/ tier = 1 \/ tier = 2 \/ tier = 3 \/ tier = 4 \/ tier = 5 \/
          tier = 7 \/ tier = 8 \/ tier = 9 \/ tier = 10 \/ tier = 11) :
    os_whole_access_os_wc_wl_wwan_gate_ok_typed tier fl dom held nr iso rst tl a la rfe lrfe apn bc reg ra rc pm
      rg lrg pg lpg pf bu pl mq mtu din rz rtls rf q = false := by
  cases hE : os_whole_access_os_wc_wl_wwan_gate_ok_typed tier fl dom held nr iso rst tl a la rfe lrfe apn bc reg ra rc pm
      rg lrg pg lpg pf bu pl mq mtu din rz rtls rf q
  · rfl
  · unfold os_whole_access_os_wc_wl_wwan_gate_ok_typed at hE
    dsimp only at hE
    simp only [dite_f] at hE
    have hfl0 := wired_tier_matrix_forces_flags0 tier fl hfl ht hE.1
    subst hfl0
    have hbad := hE.2.1; revert hbad; decide

theorem W7b_wl_wired_wasm_zero_ble
    (tier fl dom held rst tl b lb a la rfe lrfe dir ca aa ce sge de oe ge se rm now exp el eks ls cms ob co sm mtu cmm bu rl bq dh df ds rf q : Int)
    (hfl : inFix61 fl)
    (ht : tier = 0 \/ tier = 1 \/ tier = 2 \/ tier = 3 \/ tier = 4 \/ tier = 5 \/
          tier = 7 \/ tier = 8 \/ tier = 9 \/ tier = 10 \/ tier = 11) :
    os_whole_access_os_wc_wl_ble_att_gate_ok_typed tier fl dom held rst tl b lb a la rfe lrfe dir ca aa ce sge de oe ge se
      rm now exp el eks ls cms ob co sm mtu cmm bu rl bq dh df ds rf q = false := by
  cases hE : os_whole_access_os_wc_wl_ble_att_gate_ok_typed tier fl dom held rst tl b lb a la rfe lrfe dir ca aa ce sge de oe ge se
      rm now exp el eks ls cms ob co sm mtu cmm bu rl bq dh df ds rf q
  · rfl
  · unfold os_whole_access_os_wc_wl_ble_att_gate_ok_typed at hE
    dsimp only at hE
    simp only [dite_f] at hE
    have hfl0 := wired_tier_matrix_forces_flags0 tier fl hfl ht hE.1
    subst hfl0
    have hbad := hE.2.1; revert hbad; decide

theorem W7c_wl_rfkill_quar_latch_blocks_tx
    (tier fl reqBit dom held nr iso rf rst quar tl ph cc fwq ri lri att latt rfe lrfe lg llg lu sp ue er ers lok lam llam din rz rtls : Int)
    (hblock : rf = 1 \/ quar = 1 \/ tl = 1) :
    os_whole_access_os_wc_wl_tx_route_ok_typed tier fl reqBit dom held nr iso rf rst quar tl ph cc fwq
      ri lri att latt rfe lrfe lg llg lu sp ue er ers lok lam llam din rz rtls = false := by
  cases hE : os_whole_access_os_wc_wl_tx_route_ok_typed tier fl reqBit dom held nr iso rf rst quar tl ph cc fwq
      ri lri att latt rfe lrfe lg llg lu sp ue er ers lok lam llam din rz rtls
  · rfl
  · unfold os_whole_access_os_wc_wl_tx_route_ok_typed at hE
    dsimp only at hE
    simp only [dite_f] at hE
    rcases hE with ⟨_, _, _, _, _, hrf0, _, _, _, _, _, htx, _⟩
    unfold os_net_wl_access_os_wl_tx_emit_ok_typed at htx
    simp only [dite_f] at htx
    rcases htx with ⟨_, _, _, _, _, _, _, _, _, _, _, htl0, hq0, _⟩
    rcases hblock with rfl | rfl | rfl
    · revert hrf0; decide
    · revert hq0; decide
    · revert htl0; decide

theorem W7d_wl_owe_wwan_route_confined
    (tier fl reqBit dom held nr iso rf rst quar tl cc fwq ri lri att latt rfe lrfe lg llg lu sp ue er ers lok lam llam din rz rtls : Int)
    (hdin : inFix61 din) (hrz : inFix61 rz) (hrtls : inFix61 rtls)
    (hcase : reqBit = 8 \/ (reqBit = 1 /\ llam = 2))
    (hok : os_whole_access_os_wc_wl_tx_route_ok_typed tier fl reqBit dom held nr iso rf rst quar tl 2 cc fwq
      ri lri att latt rfe lrfe lg llg lu sp ue er ers lok lam llam din rz rtls = true) :
    din = 0 /\ rz = 3 /\ rtls >= 1 := by
  unfold os_whole_access_os_wc_wl_tx_route_ok_typed at hok
  dsimp only at hok
  simp only [dite_f] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hrt⟩
  rcases hcase with rfl | ⟨rfl, rfl⟩
  · have h81 : decide (aFxWrap 8 = aFxWrap 1) = false := by decide
    have h88 : aFxWrap 8 = aFxWrap 8 := rfl
    have h22 : aFxWrap 2 = aFxWrap 2 := rfl
    simp only [h81, h88, h22, decide_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
               dite_false, dite_true, dite_f] at hrt
    have hr := hrt.2.2
    unfold os_net_wl_access_os_wl_route_ifc_ok_typed at hr
    simp only [dite_f, wrap hdin, wrap hrz, wrap hrtls, w_0, w_1, w_3,
               Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨_, _, _, _, _, _, _, hbad | ⟨⟨hd, hz⟩, ht⟩⟩
    · omega
    · exact ⟨hd, hz, ht⟩
  · have h18 : decide (aFxWrap 1 = aFxWrap 8) = false := by decide
    have h18p : ¬(aFxWrap 1 = aFxWrap 8) := by decide
    have h11 : aFxWrap 1 = aFxWrap 1 := rfl
    have h22 : aFxWrap 2 = aFxWrap 2 := rfl
    simp only [h11, h22, h18p, decide_true, Bool.and_true, dite_true, dite_false, dite_f] at hrt
    have hr := hrt.2.2.2
    unfold os_net_wl_access_os_wl_route_ifc_ok_typed at hr
    simp only [dite_f, wrap hdin, wrap hrz, wrap hrtls, w_0, w_1, w_3,
               Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨_, _, _, _, _, _, _, hbad | ⟨⟨hd, hz⟩, ht⟩⟩
    · omega
    · exact ⟨hd, hz, ht⟩

theorem W7e_wl_scan_no_vault
    (tier fl dom held rst tl b lb r lr a la pg lpg se lse sep lsep rp lrp dp ldp now exp lc lq lrb ui rf q : Int)
    (hdom : inFix61 dom) (hheld : inFix61 held)
    (hok : os_whole_access_os_wc_wl_scan_gate_ok_typed tier fl dom held rst tl b lb r lr a la pg lpg se lse sep lsep
      rp lrp dp ldp now exp lc lq lrb ui rf q = true) :
    dom ≠ 18 /\ dom ≠ 19 /\ aFxAndInt held 14680064 = 0 := by
  unfold os_whole_access_os_wc_wl_scan_gate_ok_typed at hok
  simp only [dite_f, wrap hdom, wrap hheld, wrap_and, w_0, w_18, w_19,
             Bool.not_eq_true', decide_eq_false_iff_not] at hok
  rcases hok with ⟨_, _, _, hn18, hn19, _, _, hzv, _⟩
  exact ⟨hn18, hn19, hzv⟩

-- ===========================================================================
-- 4. W8: AlienKey Vault Space-4 Exclusivity, Non-Disclosure & Separation
-- ===========================================================================

theorem W8a_vault_space_vaultd_only
    (tier tpm wasm held ck cm ca oe aa cb lb co cd cg cg2 coe loe cse lse cs ts cid tid cgr cpe ope cops cty csinks cf cmc cc sl nc nsl os ns of nf smc dh df ds oo ot sok rop now lexp : Int)
    (htier : inFix61 tier) (hheld : inFix61 held) (hcd : inFix61 cd) (hoo : inFix61 oo) (hts : inFix61 ts) (hcs : inFix61 cs) (hcm : inFix61 cm) (hds : inFix61 ds)
    (hok : os_whole_access_os_wc_vault_space_isolation_ok_typed tier tpm wasm held ck cm ca oe aa cb lb co cd cg cg2 coe loe cse lse
      cs ts cid tid cgr cpe ope cops cty csinks cf cmc cc sl nc nsl os ns of nf smc dh df ds oo ot sok rop now lexp = true) :
    ts = 4 /\ cs = 4 /\ cd = 18 /\ oo = 18 /\ cm = 0 /\ ds = 1 /\
    aFxAndInt held 2097152 = 2097152 /\ aFxAndInt held 14614520 = 0 /\
    (tier = 4 \/ tier = 5 \/ tier = 6 \/ tier = 10 \/ tier = 11) := by
  unfold os_whole_access_os_wc_vault_space_isolation_ok_typed at hok
  simp only [dite_f, wrap htier, wrap hheld, wrap hcd, wrap hoo, wrap hts, wrap hcs, wrap hcm, wrap hds, wrap_and,
             w_0, w_1, w_4, w_18, w_2097152] at hok
  rcases hok with ⟨hmat, hts4, hcs4, hcd18, hoo18, _, hsec, hforb, _, _, _, _, _, _, hds1, hcm0, _⟩
  have htv : tier = 4 \/ tier = 5 \/ tier = 6 \/ tier = 10 \/ tier = 11 := by
    unfold os_vault_access_os_vlt_profile_matrix_ok_typed at hmat
    simp only [dite_f, os_whole_access_os_wc_tier_vlt_profile_typed, wrap htier,
               w_0, w_1, w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, w_10, w_11, w_m1,
               Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmat
    rcases hmat with ⟨_, _, _, _, _, hcases⟩
    by_cases ht011 : tier >= 0 /\ tier <= 11
    · simp only [ht011, and_self, dite_true, wrap htier] at hcases
      rcases hcases with (((⟨⟨⟨_, hbad⟩, _⟩, _⟩ | ⟨⟨⟨ht4611, _⟩, _⟩, _⟩) | ⟨⟨⟨ht5, _⟩, _⟩, _⟩) | ⟨⟨⟨ht10, _⟩, _⟩, _⟩)
      · omega
      · rcases ht4611 with (rfl | rfl) | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl ht5)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ht10)))
    · simp only [ht011, dite_false, w_m1] at hcases
      omega
  exact ⟨hts4, hcs4, hcd18, hoo18, hcm0, hds1, hsec, hforb, htv⟩

theorem W8b_vault_hwm_narrows_sinks
    (ch cf cs ofgn cd oo : Int)
    (hch : 0 <= ch /\ ch <= 4) (hcf : 0 <= cf /\ cf <= 4) (hcs : 0 <= cs /\ cs <= 63)
    (hof : 0 <= ofgn /\ ofgn <= 1)
    (hcd : 1 <= cd /\ cd <= 4503599627370495) (hoo : 1 <= oo /\ oo <= 4503599627370495) :
    let res := os_access_os_acc_hwm_next_typed ch cf cs 3 ofgn 1 cd oo
    0 <= res /\ aFxShrInt res 8 <= 1 := by
  have h_ch : inFix61 ch := fix_of (by omega) (by omega)
  have h_cf : inFix61 cf := fix_of (by omega) (by omega)
  have h_cs : inFix61 cs := fix_of (by omega) (by omega)
  have h_of : inFix61 ofgn := fix_of (by omega) (by omega)
  have h_cd : inFix61 cd := fix_of (by omega) (by omega)
  have h_oo : inFix61 oo := fix_of (by omega) (by omega)
  have hns : aFxAndInt cs 1 = 0 \/ aFxAndInt cs 1 = 1 := by
    have hfin : forall k : Nat, k <= 63 -> aFxAndInt (Int.ofNat k) 1 = 0 \/ aFxAndInt (Int.ofNat k) 1 = 1 := by decide
    rcases Int.eq_ofNat_of_zero_le hcs.1 with ⟨k, rfl⟩
    exact hfin k (by omega)
  dsimp only
  unfold os_access_os_acc_hwm_next_typed
  simp only [wrap h_ch, wrap h_cf, wrap h_cs, wrap h_of, wrap h_cd, wrap h_oo, wrap_and,
             w_0, w_1, w_2, w_3, w_4, w_16, w_63, w_256, w_max52]
  have hok_cond :
      (decide (ch >= 0) && decide (ch <= 4) && decide (cf >= 0) && decide (cf <= 4) &&
       decide (cs >= 0) && decide (cs <= 63) && decide ((3 : Int) >= 0) && decide ((3 : Int) <= 4) &&
       decide (ofgn >= 0) && decide (ofgn <= 1) && decide ((1 : Int) >= 0) && decide ((1 : Int) <= 63) &&
       decide (cd >= 1) && decide (cd <= 4503599627370495) && decide (oo >= 1) && decide (oo <= 4503599627370495)) = true := by
    simp [hch.1, hch.2, hcf.1, hcf.2, hcs.1, hcs.2, hof.1, hof.2, hcd.1, hcd.2, hoo.1, hoo.2]
  simp only [hok_cond, Bool.not_true, Bool.false_eq_true, dite_false]
  generalize hnh_def : (if _h : ch >= 3 then ch else 3) = nh
  generalize hfc_def : (if _h : (decide ((3 : Int) >= 2) && (!decide (cd = oo) || decide (ofgn = 1))) = true then (3 : Int) else 0) = fc
  have hfc : 0 <= fc /\ fc <= 3 := by
    subst hfc_def; split <;> omega
  have hfc_in : inFix61 fc := fix_of (by omega) (by omega)
  rw [wrap hfc_in]
  generalize hnf_def : (if _h : cf >= fc then cf else fc) = nf
  have hnh : 3 <= nh /\ nh <= 4 := by
    subst hnh_def; split <;> omega
  have hnf : 0 <= nf /\ nf <= 4 := by
    subst hnf_def; split <;> omega
  have hmul16 : aFxMulInt nf 16 = nf * 16 := by
    unfold aFxMulInt; rw [wrap (fix_of (by omega) (by omega) : inFix61 nf), w_16]
    exact wrap (fix_of (by omega) (by omega))
  have hadd1 : aFxAddInt nh (nf * 16) = nh + nf * 16 := by
    unfold aFxAddInt; rw [wrap (fix_of (by omega) (by omega) : inFix61 nh), wrap (fix_of (by omega) (by omega) : inFix61 (nf * 16))]
    exact wrap (fix_of (by omega) (by omega))
  have hshr_le1 : forall z : Int, 0 <= z -> z <= 511 -> aFxShrInt z 8 <= 1 := by
    intro z hz0 hz1
    unfold aFxShrInt
    have h8 : Int.emod (aFxWrap 8) 64 = 8 := by decide
    have hz_in : inFix61 z := fix_of (by omega) (by omega)
    rw [wrap hz_in, h8]
    dsimp only
    have hp8 : ((2 : Int) ^ Int.toNat 8) = 256 := by decide
    rw [hp8]
    rcases Int.eq_ofNat_of_zero_le hz0 with ⟨n, rfl⟩
    have hfd : (↑n : Int).fdiv 256 = (↑(n / 256) : Int) := by cases n <;> rfl
    rw [hfd]
    have hdiv : 0 <= (↑(n / 256) : Int) /\ (↑(n / 256) : Int) <= 1 := by omega
    have hdiv_in : inFix61 (↑(n / 256) : Int) := fix_of (by omega) (by omega)
    rw [wrap hdiv_in]
    exact hdiv.2
  rw [hmul16, hadd1]
  rcases hns with hns0 | hns1
  · rw [hns0]
    have hm0 : aFxMulInt 0 256 = 0 := by decide
    have ha0 : aFxAddInt (nh + nf * 16) 0 = nh + nf * 16 := by
      unfold aFxAddInt; rw [wrap (fix_of (by omega) (by omega) : inFix61 (nh + nf * 16)), w_0]
      simpa using wrap (fix_of (by omega) (by omega) : inFix61 (nh + nf * 16))
    rw [hm0, ha0]
    exact ⟨by omega, hshr_le1 _ (by omega) (by omega)⟩
  · rw [hns1]
    have hm1 : aFxMulInt 1 256 = 256 := by decide
    have ha1 : aFxAddInt (nh + nf * 16) 256 = nh + nf * 16 + 256 := by
      unfold aFxAddInt; rw [wrap (fix_of (by omega) (by omega) : inFix61 (nh + nf * 16)), w_256]
      exact wrap (fix_of (by omega) (by omega))
    rw [hm1, ha1]
    exact ⟨by omega, hshr_le1 _ (by omega) (by omega)⟩

theorem W8b_vault_secret_zero_nonlocal_egress
    (ca aa cb lb co cd cg cg2 coe loe cse lse csinks dhwm dfhwm dceil rsink now lexp : Int)
    (hdceil : dceil = 0 \/ dceil = 1)
    (hrsink : rsink = 2 \/ rsink = 4 \/ rsink = 8 \/ rsink = 16 \/ rsink = 32) :
    os_access_os_acc_egress_allowed_core_typed ca aa cb lb co cd cg cg2 coe loe cse lse csinks dhwm dfhwm dceil rsink now lexp = false := by
  cases hE : os_access_os_acc_egress_allowed_core_typed ca aa cb lb co cd cg cg2 coe loe cse lse csinks dhwm dfhwm dceil rsink now lexp
  · rfl
  · unfold os_access_os_acc_egress_allowed_core_typed at hE
    simp only [dite_f] at hE
    have hsg := hE.2.2
    unfold os_access_os_acc_sink_gate_ok_typed at hsg
    simp only [dite_f, Bool.and_eq_true, decide_eq_true_eq] at hsg
    have hceil_ok := hsg.1.1.2
    rcases hdceil with rfl | rfl <;> rcases hrsink with rfl | rfl | rfl | rfl | rfl <;> (revert hceil_ok; decide)

-- Direct composition W8b: Root 27 itself discharges dom-sinks-ceil = 1, directly implying zero non-local AlienFS egress.
theorem W8b_root27_implies_zero_nonlocal_egress
    (tier tpm wasm held ck cm ca oe aa cb lb co cd cg cg2 coe loe cse lse cs ts cid tid cgr cpe ope cops cty csinks cf cmc cc sl nc nsl os ns of nf smc dh df ds oo ot sok rop now lexp : Int)
    (eca eaa ecb elb eco ecd ecg ecg2 ecoe eloe ecse else_ ecsinks edhwm edfhwm ersink enow elexp : Int)
    (hds : inFix61 ds)
    (hok : os_whole_access_os_wc_vault_space_isolation_ok_typed tier tpm wasm held ck cm ca oe aa cb lb co cd cg cg2 coe loe cse lse
      cs ts cid tid cgr cpe ope cops cty csinks cf cmc cc sl nc nsl os ns of nf smc dh df ds oo ot sok rop now lexp = true)
    (hrsink : ersink = 2 \/ ersink = 4 \/ ersink = 8 \/ ersink = 16 \/ ersink = 32) :
    os_access_os_acc_egress_allowed_core_typed eca eaa ecb elb eco ecd ecg ecg2 ecoe eloe ecse else_ ecsinks edhwm edfhwm ds ersink enow elexp = false := by
  unfold os_whole_access_os_wc_vault_space_isolation_ok_typed at hok
  simp only [dite_f, wrap hds, w_1] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hds1, _⟩
  exact W8b_vault_secret_zero_nonlocal_egress eca eaa ecb elb eco ecd ecg ecg2 ecoe eloe ecse else_ ecsinks edhwm edfhwm ds ersink enow elexp (Or.inr hds1) hrsink

theorem W8c_vault_zero_net_all_profiles (pid hm hn tpm wd : Int) (hhn : inFix61 hn)
    (hok : os_vault_access_os_vlt_profile_matrix_ok_typed pid hm hn tpm wd = true) :
    hn = 0 := by
  unfold os_vault_access_os_vlt_profile_matrix_ok_typed at hok
  simp only [dite_f, wrap hhn, w_0] at hok
  exact hok.2.2.2.2.1

theorem W8d_blind_commit_unprivileged_and_target_bound
    (tier tpm wasm held th tu tsc path ps b lb le lle de lde ds vs qs fro lr now exp ad lad ag lag bg lbg eid leid pv lpv pe lpe td ltd tg ltg se lse lm rm tse : Int)
    (hpath : inFix61 path) (hheld : inFix61 held) (hth : inFix61 th) (htu : inFix61 tu) (htsc : inFix61 tsc)
    (had : inFix61 ad) (htd : inFix61 td) (hlm : inFix61 lm)
    (hok : os_whole_access_os_wc_vault_blind_commit_ok_typed tier tpm wasm held th tu tsc path ps b lb le lle de lde ds vs qs fro lr now exp
      ad lad ag lag bg lbg eid leid pv lpv pe lpe td ltd tg ltg se lse lm rm tse = true) :
    path = 6 /\ os_whole_access_os_wc_v2_path_sink_typed path = 0 /\
    aFxAndInt held 8388608 = 8388608 /\ aFxAndInt held 6746144 = 0 /\
    ad ≠ 1 /\ ad ≠ 2 /\ ad ≠ 3 /\ ad ≠ 5 /\ ad ≠ 14 /\ ad ≠ 17 /\ ad ≠ 18 /\ ad ≠ 19 /\ ad ≠ 43 /\
    ((lm = 1 \/ lm = 2 \/ lm = 3) -> td = 5) /\
    (lm = 4 -> td = 17) /\
    (lm = 5 -> td ≠ ad /\ tu = 0 /\ tsc = 1 /\ aFxAndInt th 8388608 = 0 /\ aFxAndInt th 6746144 = 0) := by
  unfold os_whole_access_os_wc_vault_blind_commit_ok_typed at hok
  simp only [dite_f, wrap hpath, wrap hheld, wrap hth, wrap htu, wrap htsc, wrap had, wrap htd, wrap hlm, wrap_and,
             w_0, w_5, w_6, w_17, w_8388608, w_6746144] at hok
  rcases hok with ⟨hp6, _, had_ok, _, hhlse, hhprv, htgt, _⟩
  have hps0 : os_whole_access_os_wc_v2_path_sink_typed path = 0 := by subst hp6; decide
  have had_ex : ad ≠ 1 /\ ad ≠ 2 /\ ad ≠ 3 /\ ad ≠ 5 /\ ad ≠ 14 /\ ad ≠ 17 /\ ad ≠ 18 /\ ad ≠ 19 /\ ad ≠ 43 := by
    simp only [os_whole_access_os_wc_blind_agent_dom_p_typed, wrap had,
               w_4, w_5, w_13, w_64, w_1048575,
               Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               decide_eq_true_eq, decide_eq_false_iff_not] at had_ok
    omega
  have ht123 : (lm = 1 \/ lm = 2 \/ lm = 3) -> td = 5 := by
    intro h123
    unfold os_whole_access_os_wc_blind_target_ok_typed at htgt
    rcases h123 with rfl | rfl | rfl <;>
      (simp only [wrap htd, w_1, w_2, w_3, w_5, decide_true, decide_false, Bool.true_or, Bool.or_true, Bool.false_or,
                  dite_true, dite_f, decide_eq_true_eq] at htgt; exact htgt.2.2)
  have ht4 : lm = 4 -> td = 17 := by
    rintro rfl
    unfold os_whole_access_os_wc_blind_target_ok_typed at htgt
    have hf123 : (decide ((4 : Int) = 1) || decide ((4 : Int) = 2) || decide ((4 : Int) = 3)) = false := by decide
    simp only [wrap htd, w_1, w_2, w_3, w_4, w_5, w_17, hf123, Bool.false_eq_true,
               dite_false, dite_true, dite_f, decide_eq_true_eq] at htgt
    exact htgt.2.2
  have ht5 : lm = 5 -> td ≠ ad /\ tu = 0 /\ tsc = 1 /\ aFxAndInt th 8388608 = 0 /\ aFxAndInt th 6746144 = 0 := by
    rintro rfl
    unfold os_whole_access_os_wc_blind_target_ok_typed at htgt
    have hf123 : (decide ((5 : Int) = 1) || decide ((5 : Int) = 2) || decide ((5 : Int) = 3)) = false := by decide
    have hf54 : ¬((5 : Int) = 4) := by decide
    simp only [wrap htd, wrap had, wrap hth, wrap htu, wrap htsc, wrap_and, w_0, w_1, w_2, w_3, w_4, w_5, w_8388608, w_6746144,
               hf123, hf54, Bool.false_eq_true, dite_false, dite_true, dite_f,
               Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at htgt
    rcases htgt with ⟨_, _, _, hne, htu0, htsc1, _, hlse0, hprv0⟩
    exact ⟨hne, htu0, htsc1, hlse0, hprv0⟩
  exact ⟨hp6, hps0, hhlse, hhprv, had_ex.1, had_ex.2.1, had_ex.2.2.1, had_ex.2.2.2.1,
         had_ex.2.2.2.2.1, had_ex.2.2.2.2.2.1, had_ex.2.2.2.2.2.2.1, had_ex.2.2.2.2.2.2.2.1, had_ex.2.2.2.2.2.2.2.2,
         ht123, ht4, ht5⟩

theorem W8e_vault_ui_reveal_separation
    (tier tpm wasm held rb lb ds vs rle lle rde lde qs fro cd cu ck tio rv ru rcd rtk rop ram rem rd now rexp : Int)
    (hheld : inFix61 held) (hcd : inFix61 cd) (hck : inFix61 ck)
    (hok : os_whole_access_os_wc_vault_ui_reveal_ok_typed tier tpm wasm held rb lb ds vs rle lle rde lde qs fro cd cu ck tio
      rv ru rcd rtk rop ram rem rd now rexp = true) :
    cd = 19 /\ aFxAndInt held 4194304 = 4194304 /\ aFxAndInt held 12578879 = 0 /\
    ck ≠ 1 /\ ck ≠ 2 /\ ck ≠ 3 /\ ck ≠ 4 /\ ck ≠ 9 := by
  unfold os_whole_access_os_wc_vault_ui_reveal_ok_typed at hok
  simp only [dite_f, wrap hheld, wrap hcd, wrap hck, wrap_and, w_0, w_4194304] at hok
  rcases hok with ⟨_, _, hhas, hforb, _, _, _, hrev⟩
  unfold os_vault_access_os_vlt_reveal_ok_typed at hrev
  simp only [dite_f, wrap hcd, wrap hck, w_5, w_6, w_7, w_8, w_10, w_11, w_19,
             Bool.or_eq_true, decide_eq_true_eq] at hrev
  rcases hrev with ⟨hcd19, _, _, _, hcks, _⟩
  exact ⟨hcd19, hhas, hforb, by omega, by omega, by omega, by omega, by omega⟩

theorem W8e_vault_os_cred_separation
    (tier tpm wasm held rb lb ds vs rle lle rde lde qs fro cd ck om oa rv ru rcd rtk rop ram rem rd now rexp : Int)
    (hheld : inFix61 held) (hcd : inFix61 cd) (hck : inFix61 ck)
    (hok : os_whole_access_os_wc_vault_os_cred_ok_typed tier tpm wasm held rb lb ds vs rle lle rde lde qs fro cd ck om oa
      rv ru rcd rtk rop ram rem rd now rexp = true) :
    aFxAndInt held 12845056 = 0 /\
    (ck = 1 \/ ck = 2 \/ ck = 3 \/ ck = 4) /\
    (cd = 1 \/ cd = 3 \/ cd = 43 \/ cd = 18) := by
  unfold os_whole_access_os_wc_vault_os_cred_ok_typed at hok
  simp only [dite_f, wrap hheld, wrap hcd, wrap hck, wrap_and, w_0] at hok
  rcases hok with ⟨_, _, hforb, _, _, _, hos⟩
  unfold os_vault_access_os_vlt_os_cred_use_ok_typed at hos
  simp only [dite_f, dite_t, wrap hcd, wrap hck, w_1, w_2, w_3, w_4, w_18, w_43,
             Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hos
  rcases hos with ⟨_, _, _, hbr⟩
  rcases hbr with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨⟨rfl, rfl | rfl⟩, _⟩, _⟩ | ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ | ⟨rfl, rfl, _⟩
  · exact ⟨hforb, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨hforb, Or.inr (Or.inl rfl), Or.inl rfl⟩
  · exact ⟨hforb, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  · exact ⟨hforb, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨hforb, Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr rfl))⟩

-- ===========================================================================
-- 5. W9: Seven-Subsystem Coherence, Immediate State Denial & Epoch Revocation
-- ===========================================================================

theorem W9a_v2_ext_epoch_revokes_coherence
    (se cd cg lb1 lnb lng wb wrid wa wrfe lwrid lwa1 lwrfe1 rf rst wq wt
     vb vle vde vpe lvle1 lvde1 lvpe1 vds vst vqs vfro
     cg2 lb2 lwa2 lwrfe2 lvle2 lvde2 lvpe2 : Int)
    (hse : inFix61 se) (hcg : inFix61 cg) (hlb1 : inFix61 lb1) (hcg2 : inFix61 cg2) (hlb2 : inFix61 lb2)
    (hlwa1 : inFix61 lwa1) (hlwrfe1 : inFix61 lwrfe1) (hlwa2 : inFix61 lwa2) (hlwrfe2 : inFix61 lwrfe2)
    (hlvle1 : inFix61 lvle1) (hlvde1 : inFix61 lvde1) (hlvpe1 : inFix61 lvpe1)
    (hlvle2 : inFix61 lvle2) (hlvde2 : inFix61 lvde2) (hlvpe2 : inFix61 lvpe2)
    (hcoh1 : os_whole_access_os_wc_v2_ext_coherent_p_typed se cd cg lb1 lnb lng
               wb wrid wa wrfe lwrid lwa1 lwrfe1 rf rst wq wt
               vb vle vde vpe lvle1 lvde1 lvpe1 vds vst vqs vfro = true)
    (hrev : os_whole_access_os_wc_v2_ext_epoch_revokes_p_typed se
              lb1 cg lwa1 lwrfe1 lvle1 lvde1 lvpe1
              lb2 cg2 lwa2 lwrfe2 lvle2 lvde2 lvpe2 = true) :
    os_whole_access_os_wc_v2_ext_coherent_p_typed se cd cg2 lb2 lnb lng
      wb wrid wa wrfe lwrid lwa2 lwrfe2 rf rst wq wt
      vb vle vde vpe lvle2 lvde2 lvpe2 vds vst vqs vfro = false := by
  cases hcoh2 : os_whole_access_os_wc_v2_ext_coherent_p_typed se cd cg2 lb2 lnb lng
      wb wrid wa wrfe lwrid lwa2 lwrfe2 rf rst wq wt
      vb vle vde vpe lvle2 lvde2 lvpe2 vds vst vqs vfro
  · rfl
  · unfold os_whole_access_os_wc_v2_ext_coherent_p_typed at hcoh1 hcoh2
    unfold os_whole_access_os_wc_v2_ext_epoch_revokes_p_typed at hrev
    simp only [dite_f, wrap hse, wrap hcg, wrap hlb1, wrap hcg2, wrap hlb2,
               wrap hlwa1, wrap hlwrfe1, wrap hlwa2, wrap hlwrfe2,
               wrap hlvle1, wrap hlvde1, wrap hlvpe1, wrap hlvle2, wrap hlvde2, wrap hlvpe2, wrap_and,
               w_1, w_2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcoh1 hcoh2 hrev
    rcases hcoh1 with ⟨_, _, _, _, _, hlnb1, hlng1, _, _, _, _, _, _, hwl1, hv1⟩
    rcases hcoh2 with ⟨_, _, _, _, _, hlnb2, hlng2, _, _, _, _, _, _, hwl2, hv2⟩
    rcases hrev with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩
    rcases hstep with ((hbg | hgg) | ⟨hbit1, hwa | hwrf⟩) | ⟨hbit2, (hvl | hvd) | hvp⟩
    · omega
    · omega
    · simp only [hbit1, dite_true, dite_f] at hwl1 hwl2; omega
    · simp only [hbit1, dite_true, dite_f] at hwl1 hwl2; omega
    · simp only [hbit2, dite_true, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
      have hv1u := hv1.1.1; have hv2u := hv2.1.1
      unfold os_vault_access_os_vlt_state_unlocked_ok_typed at hv1u hv2u
      simp only [dite_f, wrap hlvle1, wrap hlvle2] at hv1u hv2u
      omega
    · simp only [hbit2, dite_true, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2; omega
    · simp only [hbit2, dite_true, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2; omega

theorem W9b_immediate_state_denial_wl
    (se cd cg lb lnb lng wb wrid wa wrfe lwrid lwa lwrfe rf rst wq wt
     vb vle vde vpe lvle lvde lvpe vds vst vqs vfro : Int)
    (hse : aFxAndInt se 1 = 1)
    (hbad : rf = 1 \/ rst ≠ 0 \/ wq = 1 \/ wt = 1)
    (hrst : inFix61 rst) :
    os_whole_access_os_wc_v2_ext_coherent_p_typed se cd cg lb lnb lng
      wb wrid wa wrfe lwrid lwa lwrfe rf rst wq wt
      vb vle vde vpe lvle lvde lvpe vds vst vqs vfro = false := by
  cases hE : os_whole_access_os_wc_v2_ext_coherent_p_typed se cd cg lb lnb lng
      wb wrid wa wrfe lwrid lwa lwrfe rf rst wq wt
      vb vle vde vpe lvle lvde lvpe vds vst vqs vfro
  · rfl
  · unfold os_whole_access_os_wc_v2_ext_coherent_p_typed at hE
    simp only [dite_f] at hE
    rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwl, _⟩
    simp only [wrap_and, w_1, hse, dite_true, dite_f] at hwl
    rcases hwl with ⟨_, _, _, _, hrf⟩
    unfold os_net_wl_access_os_wl_rfkill_clear_p_typed at hrf
    simp only [dite_f, wrap hrst, w_0, decide_eq_true_eq] at hrf
    rcases hrf with ⟨_, _, _, _, _, hrf0, hrst0, hq0, ht0⟩
    rcases hbad with rfl | hne | rfl | rfl
    · revert hrf0; decide
    · exact absurd hrst0 hne
    · revert hq0; decide
    · revert ht0; decide

theorem W9b_immediate_state_denial_vlt
    (se cd cg lb lnb lng wb wrid wa wrfe lwrid lwa lwrfe rf rst wq wt
     vb vle vde vpe lvle lvde lvpe vds vst vqs vfro : Int)
    (hse : aFxAndInt se 2 = 2)
    (hbad : vds ≠ 1 \/ vst ≠ 1 \/ vqs ≠ 0 \/ vfro ≠ 0)
    (hvds : inFix61 vds) (hvst : inFix61 vst) (hvqs : inFix61 vqs) (hvfro : inFix61 vfro) :
    os_whole_access_os_wc_v2_ext_coherent_p_typed se cd cg lb lnb lng
      wb wrid wa wrfe lwrid lwa lwrfe rf rst wq wt
      vb vle vde vpe lvle lvde lvpe vds vst vqs vfro = false := by
  cases hE : os_whole_access_os_wc_v2_ext_coherent_p_typed se cd cg lb lnb lng
      wb wrid wa wrfe lwrid lwa lwrfe rf rst wq wt
      vb vle vde vpe lvle lvde lvpe vds vst vqs vfro
  · rfl
  · unfold os_whole_access_os_wc_v2_ext_coherent_p_typed at hE
    simp only [dite_f] at hE
    rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hv⟩
    simp only [wrap_and, w_2, hse, dite_true, Bool.and_eq_true] at hv
    have hu := hv.1.1
    unfold os_vault_access_os_vlt_state_unlocked_ok_typed at hu
    simp only [dite_f, wrap hvds, wrap hvst, wrap hvqs, wrap hvfro, w_0, w_1, decide_eq_true_eq] at hu
    rcases hu with ⟨_, _, hvds1, hvst1, _, _, hq0, hfro0⟩
    rcases hbad with hne | hne | hne | hne
    · exact absurd hvds1 hne
    · exact absurd hvst1 hne
    · exact absurd hq0 hne
    · exact absurd hfro0 hne

theorem W9a_root27_stale_lifecycle_revokes
    (tier tpm wasm held ck cm ca oe aa cb lb co cd cg cg2 coe loe cse lse cs ts cid tid cgr cpe ope cops cty csinks cf cmc cc sl nc nsl os ns of nf smc dh df ds oo ot sok rop now lexp : Int)
    (hcb : inFix61 cb) (hlb : inFix61 lb) (hcg : inFix61 cg) (hcg2 : inFix61 cg2)
    (hcoe : inFix61 coe) (hloe : inFix61 loe) (hcse : inFix61 cse) (hlse : inFix61 lse)
    (hstale : cb ≠ lb \/ cg ≠ cg2 \/ coe ≠ loe \/ cse ≠ lse) :
    os_whole_access_os_wc_vault_space_isolation_ok_typed tier tpm wasm held ck cm ca oe aa cb lb co cd cg cg2 coe loe cse lse
      cs ts cid tid cgr cpe ope cops cty csinks cf cmc cc sl nc nsl os ns of nf smc dh df ds oo ot sok rop now lexp = false := by
  cases hE : os_whole_access_os_wc_vault_space_isolation_ok_typed tier tpm wasm held ck cm ca oe aa cb lb co cd cg cg2 coe loe cse lse
      cs ts cid tid cgr cpe ope cops cty csinks cf cmc cc sl nc nsl os ns of nf smc dh df ds oo ot sok rop now lexp
  · rfl
  · unfold os_whole_access_os_wc_vault_space_isolation_ok_typed at hE
    simp only [dite_f] at hE
    rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfs⟩
    unfold os_access_os_acc_fs_allowed_core_typed at hfs
    simp only [dite_f] at hfs
    have hlc := hfs.1
    unfold os_access_os_acc_lifecycle_ok_typed at hlc
    simp only [Bool.and_eq_true, wrap hcb, wrap hlb, wrap hcg, wrap hcg2, wrap hcoe, wrap hloe, wrap hcse, wrap hlse,
               decide_eq_true_eq] at hlc
    rcases hlc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hbe⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hge⟩, _⟩, _⟩, hoe⟩, _⟩, _⟩, hse⟩
    rcases hstale with hne | hne | hne | hne
    · exact absurd hbe hne
    · exact absurd hge hne
    · exact absurd hoe hne
    · exact absurd hse hne

theorem W9a_root30_stale_receipt_revokes
    (tier tpm wasm held rb lb ds vs rle lle rde lde qs fro cd cu ck tio rv ru rcd rtk rop ram rem rd now rexp : Int)
    (hrb : inFix61 rb) (hlb : inFix61 lb) (hrle : inFix61 rle) (hlle : inFix61 lle) (hrde : inFix61 rde) (hlde : inFix61 lde)
    (hstale : rb ≠ lb \/ rle ≠ lle \/ rde ≠ lde) :
    os_whole_access_os_wc_vault_ui_reveal_ok_typed tier tpm wasm held rb lb ds vs rle lle rde lde qs fro cd cu ck tio
      rv ru rcd rtk rop ram rem rd now rexp = false := by
  cases hE : os_whole_access_os_wc_vault_ui_reveal_ok_typed tier tpm wasm held rb lb ds vs rle lle rde lde qs fro cd cu ck tio
      rv ru rcd rtk rop ram rem rd now rexp
  · rfl
  · unfold os_whole_access_os_wc_vault_ui_reveal_ok_typed at hE
    simp only [dite_f, wrap hrde, wrap hlde] at hE
    rcases hE with ⟨_, _, _, _, hu, _, hde, _⟩
    unfold os_vault_access_os_vlt_state_unlocked_ok_typed at hu
    simp only [dite_f, wrap hrb, wrap hlb, wrap hrle, wrap hlle] at hu
    rcases hu with ⟨_, hbe, _, _, _, hle, _⟩
    rcases hstale with hne | hne | hne
    · exact absurd hbe hne
    · exact absurd hle hne
    · exact absurd hde hne

-- ===========================================================================
-- 6. W9c: Constructive Non-Vacuity & Deny-by-Default Witnesses (Roots 21..33)
-- ===========================================================================

theorem W9c_root21_wl_driver_witness :
    os_whole_access_os_wc_wl_driver_containment_ok_typed 42 (262144 + 4096) 0 1 = true /\
    os_whole_access_os_wc_wl_driver_containment_ok_typed 64 262144 0 1 = false /\
    os_whole_access_os_wc_wl_driver_containment_ok_typed 43 262144 0 1 = false /\
    os_whole_access_os_wc_wl_driver_containment_ok_typed 42 (262144 + 1) 0 1 = false := by decide

theorem W9c_root22_tx_phases_witness :
    os_whole_access_os_wc_wl_tx_route_ok_typed 6 1 1 42 262144 0 1 0 2 0 0 0 6 0 1 1 1 1 1 1 1 1 0 0 0 0 0 1 0 0 0 0 0 = true /\
    os_whole_access_os_wc_wl_tx_route_ok_typed 6 1 1 42 262144 0 1 0 0 0 0 1 2 1 1 1 1 1 1 1 1 1 0 0 0 0 0 1 0 0 0 0 0 = true /\
    os_whole_access_os_wc_wl_tx_route_ok_typed 6 1 1 42 262144 0 1 0 0 0 0 2 5 1 1 1 1 1 1 1 1 1 1 0 0 0 0 1 2 2 0 3 1 = true /\
    (os_whole_access_os_wc_wl_tx_route_ok_typed 6 1 1 42 262144 0 1 0 0 0 0 2 5 1 1 1 1 1 1 1 1 1 1 0 0 0 0 1 1 1 0 3 1 &&
     os_whole_access_os_wc_v2_ext_coherent_p_typed 1 42 1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0 1 1 1 0 0 0 0) = true := by decide

theorem W9c_root23_scan_witness :
    os_whole_access_os_wc_wl_scan_gate_ok_typed 6 1 42 524288 0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 100 200 2 1 0 0 0 0 = true /\
    os_whole_access_os_wc_wl_scan_gate_ok_typed 5 1 42 524288 0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 100 200 2 1 0 0 0 0 = false := by decide

theorem W9c_root24_wpan_witness :
    os_whole_access_os_wc_wl_wpan_gate_ok_typed 6 4 42 262144 0 1 0 0 1 1 1 1 6 6 10 1 1 1 1 0 0 = true /\
    os_whole_access_os_wc_wl_wpan_gate_ok_typed 6 4 42 262144 0 1 0 0 1 2 1 1 6 6 10 1 1 1 1 0 0 = false := by decide

theorem W9c_root25_wwan_witness :
    os_whole_access_os_wc_wl_wwan_gate_ok_typed 6 8 42 262144 0 1 0 0 1 1 1 1 1 1 3 0 0 0 1 1 1 1 1 0 100 1000 1500 0 3 1 0 0 = true /\
    os_whole_access_os_wc_wl_wwan_gate_ok_typed 6 8 42 262144 0 1 0 0 1 1 1 1 1 1 3 0 0 0 1 1 1 1 1 0 100 1000 1500 1 3 1 0 0 = false := by decide

theorem W9c_root26_ble_witness :
    os_whole_access_os_wc_wl_ble_att_gate_ok_typed 6 2 6 1048576 0 0 1 1 1 1 1 1 2 1 1 1 1 1 1 1 1 1 100 200 1 16 4 4 1 1 1 23 517 0 10 100 0 0 1 0 0 = true /\
    os_whole_access_os_wc_wl_ble_att_gate_ok_typed 6 2 18 1048576 0 0 1 1 1 1 1 1 2 1 1 1 1 1 1 1 1 1 100 200 1 16 4 4 1 1 1 23 517 0 10 100 0 0 1 0 0 = false := by decide

theorem W9c_root27_vault_space_witness :
    os_whole_access_os_wc_vault_space_isolation_ok_typed 5 0 1 (2097152 + 1) 0 0
      1 0 1 1 1 18 18 1 1 1 1 1 1 4 4 0 1 1 1 1 1 1 1 0 3
      3 0 3 0 1 1 0 0 3 0 0 1 18 1 1 1 100 0 = true /\
    os_whole_access_os_wc_vault_space_isolation_ok_typed 5 0 1 (2097152 + 131072) 0 0
      1 0 1 1 1 18 18 1 1 1 1 1 1 4 4 0 1 1 1 1 1 1 1 0 3
      3 0 3 0 1 1 0 0 3 0 0 1 18 1 1 1 100 0 = false := by decide

theorem W9c_root28_root29_blind_witness :
    os_whole_access_os_wc_vault_blind_lease_ok_typed 5 0 1 8388608 6 1 1 1 1 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 0 3 100 200 1 1 0 0 = true /\
    os_whole_access_os_wc_vault_blind_commit_ok_typed 5 0 1 8388608 0 0 1 6 1 1 1 1 1 1 1 1 1 0 0 0 100 200 6 6 1 1 1 1 1 1 1 1 1 1 5 5 1 1 1 1 1 1 0 = true /\
    os_whole_access_os_wc_vault_blind_commit_ok_typed 5 0 1 8388608 0 0 1 6 1 1 1 1 1 1 1 1 1 0 0 0 100 200 6 6 1 1 1 1 1 1 1 1 1 1 17 17 1 1 1 1 4 4 0 = true /\
    os_whole_access_os_wc_vault_blind_commit_ok_typed 5 0 1 8388608 0 0 1 6 1 1 1 1 1 1 1 1 1 0 0 0 100 200 6 6 1 1 1 1 1 1 1 1 1 1 7 7 1 1 1 1 5 5 0 = true /\
    os_whole_access_os_wc_vault_blind_commit_ok_typed 5 0 1 8388608 0 0 0 6 1 1 1 1 1 1 1 1 1 0 0 0 100 200 6 6 1 1 1 1 1 1 1 1 1 1 7 7 1 1 1 1 5 5 0 = false /\
    os_whole_access_os_wc_vault_blind_commit_ok_typed 5 0 1 8388608 8388608 0 1 6 1 1 1 1 1 1 1 1 1 0 0 0 100 200 6 6 1 1 1 1 1 1 1 1 1 1 7 7 1 1 1 1 5 5 0 = false := by decide

theorem W9c_root30_root31_ui_os_witness :
    os_whole_access_os_wc_vault_ui_reveal_ok_typed 5 0 1 (4194304 + 64) 1 1 1 1 1 1 1 1 0 0 19 0 8 0 1 1 18 7 16 1 1 1 100 200 = true /\
    os_whole_access_os_wc_vault_ui_reveal_ok_typed 5 0 1 (4194304 + 8192) 1 1 1 1 1 1 1 1 0 0 19 0 8 0 1 1 18 7 16 1 1 1 100 200 = false /\
    os_whole_access_os_wc_vault_os_cred_ok_typed 5 0 1 0 1 1 1 1 1 1 1 1 0 0 43 3 1 1 0 0 0 0 0 0 0 0 100 200 = true /\
    os_whole_access_os_wc_vault_os_cred_ok_typed 5 0 1 262144 1 1 1 1 1 1 1 1 0 0 43 3 1 1 0 0 0 0 0 0 0 0 100 200 = false := by decide

theorem W9c_root32_root33_coherence_witness :
    os_whole_access_os_wc_v2_ext_coherent_p_typed 1 42 1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0 1 1 1 0 0 0 0 = true /\
    os_whole_access_os_wc_v2_ext_coherent_p_typed 2 6 1 1 1 1 0 0 0 0 1 1 1 0 0 0 0 1 1 1 1 1 1 1 1 1 0 0 = true /\
    os_whole_access_os_wc_v2_ext_coherent_p_typed 3 6 1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 1 1 1 1 1 1 1 1 1 0 0 = true /\
    os_whole_access_os_wc_v2_ext_epoch_revokes_p_typed 2 1 1 1 1 1 1 1 1 1 1 1 2 1 1 = true /\
    os_whole_access_os_wc_v2_ext_epoch_revokes_p_typed 4 1 1 1 1 1 1 1 1 1 1 1 2 1 1 = false := by decide

end OsWholeSystemSafetyV2
