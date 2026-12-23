-- @alien-proof: extracted
/-
  OsWholeSystemSafetyV4: universal Lean 4.36.0 theorems W5-V4 bridges, 40-bit mask algebra (W13a),
  and W13..W16 cross-subsystem safety proofs of Whole-OS Composed Proven Access V4 (AOSW4, Approved v13.1),
  proved directly over the mechanically extracted 20-kernel / 56-root / 40-bit composition
  OsWholeSystemV4Extracted (generated from lib/os/whole_v4_access.aln via alien --expand-macros + alien-lean;
  docs/ALIEN-OS-WHOLE-ACCESS-V4-DESIGN.md Sections 2..5).
  Init-only Lean 4.36.0, zero sorry, zero user-declared axioms, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsWholeSystemV4Extracted
import OsAccessSafety
import OsNetAccessExtracted
import OsDevAccessExtracted
import OsVaultPqExtracted
import OsNetWlV4Extracted
import OsNetTcpExtracted
import OsNetTlsNativeExtracted
import OsNetQuicExtracted
import OsNetH3Extracted
import OsBootM5SmExtracted
import OsUiMediaSmExtracted
import OsUiSessionSmExtracted
open AlienPrelude

namespace OsWholeSystemSafetyV4

open OsWholeSystemV4Extracted
open OsAccessSafety (inFix61)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

private theorem wrap {n : Int} (h : inFix61 n) : aFxWrap n = n := OsAccessSafety.aFxWrap_of_inFix61 h

private theorem dite_f {P : Prop} [Decidable P] {t : Bool} :
    ((if _h : P then t else false) = true) <-> (P /\ t = true) := by
  by_cases h : P <;> simp [h]

private theorem ite_f {P : Prop} [Decidable P] {t : Bool} :
    ((if P then t else false) = true) <-> (P /\ t = true) := by
  by_cases h : P <;> simp [h]

private theorem w_0 : aFxWrap 0 = 0 := by decide
private theorem w_1 : aFxWrap 1 = 1 := by decide
private theorem w_2 : aFxWrap 2 = 2 := by decide
private theorem w_3 : aFxWrap 3 = 3 := by decide
private theorem w_4 : aFxWrap 4 = 4 := by decide
private theorem w_5 : aFxWrap 5 = 5 := by decide
private theorem w_8 : aFxWrap 8 = 8 := by decide
private theorem w_9 : aFxWrap 9 = 9 := by decide
private theorem w_16 : aFxWrap 16 = 16 := by decide
private theorem w_18 : aFxWrap 18 = 18 := by decide
private theorem w_24 : aFxWrap 24 = 24 := by decide
private theorem w_48 : aFxWrap 48 = 48 := by decide
private theorem w_63 : aFxWrap 63 = 63 := by decide
private theorem w_64 : aFxWrap 64 = 64 := by decide
private theorem w_256 : aFxWrap 256 = 256 := by decide
private theorem w_320 : aFxWrap 320 = 320 := by decide
private theorem w_321 : aFxWrap 321 = 321 := by decide
private theorem w_384 : aFxWrap 384 = 384 := by decide
private theorem w_511 : aFxWrap 511 = 511 := by decide
private theorem w_512 : aFxWrap 512 = 512 := by decide
private theorem w_1024 : aFxWrap 1024 = 1024 := by decide
private theorem w_4865 : aFxWrap 4865 = 4865 := by decide
private theorem w_1048574 : aFxWrap 1048574 = 1048574 := by decide
private theorem w_8388608 : aFxWrap 8388608 = 8388608 := by decide
private theorem w_134217728 : aFxWrap 134217728 = 134217728 := by decide
private theorem w_268435455 : aFxWrap 268435455 = 268435455 := by decide
private theorem w_268435456 : aFxWrap 268435456 = 268435456 := by decide
private theorem w_536870912 : aFxWrap 536870912 = 536870912 := by decide
private theorem w_805306368 : aFxWrap 805306368 = 805306368 := by decide
private theorem w_1073741824 : aFxWrap 1073741824 = 1073741824 := by decide
private theorem w_2147483648 : aFxWrap 2147483648 = 2147483648 := by decide
private theorem w_4294967296 : aFxWrap 4294967296 = 4294967296 := by decide
private theorem w_7516192768 : aFxWrap 7516192768 = 7516192768 := by decide
private theorem w_8589934592 : aFxWrap 8589934592 = 8589934592 := by decide
private theorem w_17179869184 : aFxWrap 17179869184 = 17179869184 := by decide
private theorem w_25769803776 : aFxWrap 25769803776 = 25769803776 := by decide
private theorem w_34359738368 : aFxWrap 34359738368 = 34359738368 := by decide
private theorem w_68719476736 : aFxWrap 68719476736 = 68719476736 := by decide
private theorem w_103079215104 : aFxWrap 103079215104 = 103079215104 := by decide
private theorem w_137438953472 : aFxWrap 137438953472 = 137438953472 := by decide
private theorem w_206963736576 : aFxWrap 206963736576 = 206963736576 := by decide
private theorem w_274877906944 : aFxWrap 274877906944 = 274877906944 := by decide
private theorem w_281474976710655 : aFxWrap 281474976710655 = 281474976710655 := by decide
private theorem w_549755555384 : aFxWrap 549755555384 = 549755555384 := by decide
private theorem w_549755813888 : aFxWrap 549755813888 = 549755813888 := by decide
private theorem w_824566411320 : aFxWrap 824566411320 = 824566411320 := by decide
private theorem w_927712935936 : aFxWrap 927712935936 = 927712935936 := by decide
private theorem w_962003660832 : aFxWrap 962003660832 = 962003660832 := by decide
private theorem w_996432154168 : aFxWrap 996432154168 = 996432154168 := by decide
private theorem w_1073657868288 : aFxWrap 1073657868288 = 1073657868288 := by decide
private theorem w_1091993468928 : aFxWrap 1091993468928 = 1091993468928 := by decide
private theorem w_1098666405944 : aFxWrap 1098666405944 = 1098666405944 := by decide
private theorem w_1099243192320 : aFxWrap 1099243192320 = 1099243192320 := by decide
private theorem w_1099377409597 : aFxWrap 1099377409597 = 1099377409597 := by decide
private theorem w_1099377409599 : aFxWrap 1099377409599 = 1099377409599 := by decide
private theorem w_1099511627775 : aFxWrap 1099511627775 = 1099511627775 := by decide
private theorem w_max52 : aFxWrap 4503599627370495 = 4503599627370495 := by decide

-- =============================================================================
-- Section 1: W5-V4 Exact rfl Bridges to All 11 Independent Frozen Peer Extracts
-- =============================================================================

theorem W5v4_bridge_net_prov :
    OsWholeSystemV4Extracted.os_net_access_os_net_prov_ok_typed =
    OsNetAccessExtracted.os_net_access_os_net_prov_ok_typed := rfl

theorem W5v4_bridge_dev_flash_op :
    OsWholeSystemV4Extracted.os_dev_access_os_flash_op_ok_typed =
    OsDevAccessExtracted.os_dev_access_os_flash_op_ok_typed := rfl

theorem W5v4_bridge_pq_wrap :
    OsWholeSystemV4Extracted.os_vault_pq_access_os_vlt_pq_wrap_ok_typed =
    OsVaultPqExtracted.os_vault_pq_access_os_vlt_pq_wrap_ok_typed := rfl

theorem W5v4_bridge_pq_transition :
    OsWholeSystemV4Extracted.os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed =
    OsVaultPqExtracted.os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed := rfl

theorem W5v4_bridge_pq_quorum :
    OsWholeSystemV4Extracted.os_vault_pq_access_os_vlt_pq_quorum_finalize_ok_typed =
    OsVaultPqExtracted.os_vault_pq_access_os_vlt_pq_quorum_finalize_ok_typed := rfl

theorem W5v4_bridge_pq_accept :
    OsWholeSystemV4Extracted.os_vault_pq_access_os_vlt_pq_epoch_accept_ok_typed =
    OsVaultPqExtracted.os_vault_pq_access_os_vlt_pq_epoch_accept_ok_typed := rfl

theorem W5v4_bridge_wl4_wifi_auth :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_wifi_auth_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_wifi_auth_ok_typed := rfl

theorem W5v4_bridge_wl4_ft_roam :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_ft_roam_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_ft_roam_ok_typed := rfl

theorem W5v4_bridge_wl4_owe_v4 :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_owe_v4_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_owe_v4_ok_typed := rfl

theorem W5v4_bridge_wl4_ble_slot :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_ble_slot_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_ble_slot_ok_typed := rfl

theorem W5v4_bridge_wl4_ble_pair :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_ble_bond_pair_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_ble_bond_pair_ok_typed := rfl

theorem W5v4_bridge_wl4_ble_resume :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_ble_bond_resume_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_ble_bond_resume_ok_typed := rfl

theorem W5v4_bridge_wl4_bond_revoke :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_bond_revoke_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_bond_revoke_ok_typed := rfl

theorem W5v4_bridge_wl4_usb_fence :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_usb_drain_fence_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_usb_drain_fence_ok_typed := rfl

theorem W5v4_bridge_wl4_failover :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_failover_route_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_failover_route_ok_typed := rfl

theorem W5v4_bridge_wl4_activation :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_activation_gate_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_activation_gate_ok_typed := rfl

theorem W5v4_bridge_wl4_policy_v2 :
    OsWholeSystemV4Extracted.os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed =
    OsNetWlV4Extracted.os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed := rfl

theorem W5v4_bridge_tcp_open :
    OsWholeSystemV4Extracted.os_net_tcp_access_os_net_tcp_open_admit_typed =
    OsNetTcpExtracted.os_net_tcp_access_os_net_tcp_open_admit_typed := rfl

theorem W5v4_bridge_tls_chain_time :
    OsWholeSystemV4Extracted.os_net_tls_access_os_net_tls_chain_time_ok_typed =
    OsNetTlsNativeExtracted.os_net_tls_access_os_net_tls_chain_time_ok_typed := rfl

theorem W5v4_bridge_h3_frame :
    OsWholeSystemV4Extracted.os_net_h3_access_os_net_h3_frame_allowed_ok_typed =
    OsNetH3Extracted.os_net_h3_access_os_net_h3_frame_allowed_ok_typed := rfl

theorem W5v4_bridge_m5_agg_begin :
    OsWholeSystemV4Extracted.os_boot_m5_sm_m5_agg_begin_ok_typed =
    OsBootM5SmExtracted.os_boot_m5_sm_m5_agg_begin_ok_typed := rfl

theorem W5v4_bridge_m5_agg_finish :
    OsWholeSystemV4Extracted.os_boot_m5_sm_m5_agg_finish_ok_typed =
    OsBootM5SmExtracted.os_boot_m5_sm_m5_agg_finish_ok_typed := rfl

theorem W5v4_bridge_m5_unlock_admit :
    OsWholeSystemV4Extracted.os_boot_m5_sm_m5_uf_unlock_admit_typed =
    OsBootM5SmExtracted.os_boot_m5_sm_m5_uf_unlock_admit_typed := rfl

theorem W5v4_bridge_m5_aead_class :
    OsWholeSystemV4Extracted.os_boot_m5_sm_m5_uf_aead_class_ok_typed =
    OsBootM5SmExtracted.os_boot_m5_sm_m5_uf_aead_class_ok_typed := rfl

theorem W5v4_bridge_media_preview :
    OsWholeSystemV4Extracted.os_media_sm_os_media_sm_preview_deliver_ok_typed =
    OsUiMediaSmExtracted.os_media_sm_os_media_sm_preview_deliver_ok_typed := rfl

theorem W5v4_bridge_media_still :
    OsWholeSystemV4Extracted.os_media_sm_os_media_sm_still_deliver_ok_typed =
    OsUiMediaSmExtracted.os_media_sm_os_media_sm_still_deliver_ok_typed := rfl

theorem W5v4_bridge_media_pcm :
    OsWholeSystemV4Extracted.os_media_sm_os_media_sm_pcm_deliver_ok_typed =
    OsUiMediaSmExtracted.os_media_sm_os_media_sm_pcm_deliver_ok_typed := rfl

theorem W5v4_bridge_media_shutter :
    OsWholeSystemV4Extracted.os_media_sm_os_media_sm_shutter_step_typed =
    OsUiMediaSmExtracted.os_media_sm_os_media_sm_shutter_step_typed := rfl

-- =============================================================================
-- Section 2: W13a Complete 40-Bit Disjointness & Bidirectional Mask Algebra
-- =============================================================================

private def v4Bit (k : Nat) : Nat := Nat.shiftLeft 1 k

private def v4RoleMask : Fin 7 -> Nat
  | ⟨0, _⟩ => 268435456 + 536870912
  | ⟨1, _⟩ => 1073741824 + 2147483648 + 4294967296
  | ⟨2, _⟩ => 8589934592 + 17179869184
  | ⟨3, _⟩ => 34359738368 + 68719476736
  | ⟨4, _⟩ => 137438953472
  | ⟨5, _⟩ => 274877906944
  | ⟨6, _⟩ => 549755813888

private def v4ForbidMask : Fin 7 -> Nat
  | ⟨0, _⟩ => 1098666405944
  | ⟨1, _⟩ => 1091993468928
  | ⟨2, _⟩ => 1073657868288
  | ⟨3, _⟩ => 996432154168
  | ⟨4, _⟩ => 962003660832
  | ⟨5, _⟩ => 824566411320
  | ⟨6, _⟩ => 549755555384

theorem W13a_40bit_pairwise_disjoint :
    (forall i j : Fin 40, i != j -> Nat.land (v4Bit i.val) (v4Bit j.val) = 0) /\
    1099511627775 = Nat.shiftLeft 1 40 - 1 /\
    1099511627775 < 4503599627370495 := by
  decide

theorem W13a_seven_v4_roles_pairwise_mutually_exclusive :
    (forall i : Fin 7, Nat.land (v4RoleMask i) (v4ForbidMask i) = 0) /\
    (forall i j : Fin 7, i != j -> Nat.land (v4RoleMask j) (v4ForbidMask i) = v4RoleMask j) := by
  decide

theorem W13a_store_and_framed_ro_forbid_exact :
    (forall k : Fin 40,
      (Nat.land 1099377409599 (v4Bit k.val) = 0) <-> (k.val = 6 \/ k.val = 7 \/ k.val = 8 \/ k.val = 27)) /\
    (forall k : Fin 40,
      (Nat.land 1099377409597 (v4Bit k.val) = 0) <->
        (k.val = 1 \/ k.val = 6 \/ k.val = 7 \/ k.val = 8 \/ k.val = 27)) /\
    (928518242304 = 805306368 + 927712935936) /\
    (928558542880 = 40300576 + 928518242304) /\
    (1099243192320 = 1099511627775 - 268435455) := by
  decide

-- =============================================================================
-- Section 3: W13 Cross-Subsystem Display Lock-Fence & Media Capture Non-Leakage
-- =============================================================================

private theorem wrap_dite10 {P : Prop} [Decidable P]
    (h : aFxWrap (if _h : P then (1 : Int) else 0) = 1) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceDIte, w_0] at h; omega

private theorem lock_fence_elim
    (m5s ssms beq eeq fro q ph : Int)
    (hm5 : inFix61 m5s) (hssm : inFix61 ssms) (hbeq : inFix61 beq) (heeq : inFix61 eeq)
    (hfro : inFix61 fro) (hq : inFix61 q) (hph : inFix61 ph)
    (hfro0 : fro = 0) (hq0 : q = 0)
    (h : os_whole_v4_access_lock_fence_unlocked_p_typed m5s ssms beq eeq fro q ph = true) :
    m5s = 1 /\ ssms = 1 /\ beq = 1 /\ eeq = 1 /\ ph = 0 := by
  unfold os_whole_v4_access_lock_fence_unlocked_p_typed at h
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, wrap hm5, wrap hssm, w_1] at h
  rcases h with ⟨heq, haead, hlive⟩
  have hlive_res : ssms = 1 /\ ph = 0 := by
    unfold os_ui_session_sm_os_ui_ssm_unlocked_live_p_typed at hlive
    unfold os_ui_session_sm_os_ui_ssm_fenced_p_typed at hlive
    simp only [wrap hfro, wrap hssm, wrap hq, wrap hph, hfro0, hq0, w_0, w_1] at hlive
    have hok2 := wrap_dite10 hlive
    simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_0] at hok2
    rcases hok2 with ⟨hfc0, hp0⟩
    by_cases hs1 : ssms = 1
    · exact ⟨hs1, hp0⟩
    · split at hfc0
      · rename_i ht; exact ⟨ht.1.2, hp0⟩
      · rw [w_1] at hfc0; omega
  have hm1 : m5s = 1 := by rw [heq, hlive_res.1]
  unfold os_boot_m5_sm_m5_uf_aead_class_ok_typed at haead
  simp only [wrap hm5, wrap hbeq, wrap heeq, hm1, w_0, w_1, w_2, w_4] at haead
  split at haead
  · rename_i hpre
    simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hpre
    have hb1 : beq = 1 := hpre.2
    split at haead
    · rename_i h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega
    · have h4 := wrap_dite10 haead
      simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at h4
      exact ⟨hm1, hlive_res.1, hb1, h4.2, hlive_res.2⟩
  · rw [w_0] at haead; omega

theorem W13_root45_pq_requires_unlocked_fence
    (op h4 s4 q fro fhwm m5s ssms beq eeq ph sh nc pqo cbo
     ep ra rr epl x25 ek ct nl wl tb aead wkc
     pa vs cv ds rs pt vd pp np ed ml pf nf sp : Int)
    (hm5 : inFix61 m5s) (hssm : inFix61 ssms) (hbeq : inFix61 beq) (heeq : inFix61 eeq)
    (hfro : inFix61 fro) (hq : inFix61 q) (hph : inFix61 ph) (hfhwm : inFix61 fhwm)
    (hok : os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed
             op h4 s4 q fro fhwm m5s ssms beq eeq ph sh nc pqo cbo
             ep ra rr epl x25 ek ct nl wl tb aead wkc
             pa vs cv ds rs pt vd pp np ed ml pf nf sp = true) :
    m5s = 1 /\ ssms = 1 /\ beq = 1 /\ eeq = 1 /\ fro = 0 /\ q = 0 /\ ph = 0 /\ fhwm < 2 := by
  unfold os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hq, wrap hfro, wrap hfhwm, w_0, w_2] at hok
  rcases hok with ⟨_, _, _, _, hq0, hfro0, _, hf2, _, hlock, _⟩
  have hl := lock_fence_elim m5s ssms beq eeq fro q ph hm5 hssm hbeq heeq hfro hq hph hfro0 hq0 hlock
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hfro0, hq0, hl.2.2.2.2, hf2⟩

theorem W13_root52_unlock_release_coherent
    (h4 s4 q fro m5s ssms enr frz lr ph beq eeq : Int)
    (hm5 : inFix61 m5s) (hssm : inFix61 ssms) (hbeq : inFix61 beq) (heeq : inFix61 eeq)
    (hfro : inFix61 fro) (hq : inFix61 q) (hph : inFix61 ph)
    (hok : os_whole_v4_access_os_whole_v4_boot_m5_unlock_ok_typed
             2 h4 s4 q fro m5s ssms enr frz lr ph beq eeq = true) :
    m5s = 1 /\ ssms = 1 /\ beq = 1 /\ eeq = 1 /\ fro = 0 /\ q = 0 /\ ph = 0 := by
  unfold os_whole_v4_access_os_whole_v4_boot_m5_unlock_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hq, wrap hfro, wrap hph, w_0, w_1, w_2] at hok
  rcases hok with ⟨_, _, _, _, _, _, hq0, hfro0, hph0, _, hbr⟩
  simp only [show (2 : Int) ≠ 1 by decide, ↓reduceDIte] at hbr
  have hl := lock_fence_elim m5s ssms beq eeq fro q ph hm5 hssm hbeq heeq hfro hq hph hfro0 hq0 hbr
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hfro0, hq0, hph0⟩

private theorem media_indicator_elim (sl pe ae : Int)
    (hsl : inFix61 sl) (hpe : inFix61 pe) (hae : inFix61 ae)
    (h : aFxWrap (os_media_sm_os_media_sm_indicator_latched_p_typed sl pe ae) = 1) :
    sl = 1 /\ pe >= ae := by
  unfold os_media_sm_os_media_sm_indicator_latched_p_typed at h
  unfold os_media_sm_os_media_sm_id_ok_typed at h
  have hc := wrap_dite10 h
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hsl, wrap hpe, wrap hae, w_0, w_1, w_max52] at hc
  exact ⟨hc.1, hc.2.2.2⟩

theorem W13_root53_media_lock_fence_and_indicator
    (op h4 s4 q fro m5s ssms beq eeq ph sk ss sens
     ob lb od ld og lg ps ce lce nm le sl pe ae psc sb msb pc pcm stf ssq lsq srm slk : Int)
    (hm5 : inFix61 m5s) (hssm : inFix61 ssms) (hbeq : inFix61 beq) (heeq : inFix61 eeq)
    (hfro : inFix61 fro) (hq : inFix61 q) (hph : inFix61 ph)
    (hsl : inFix61 sl) (hpe : inFix61 pe) (hae : inFix61 ae) (hslk : inFix61 slk)
    (hok : os_whole_v4_access_os_whole_v4_media_capture_ok_typed
             op h4 s4 q fro m5s ssms beq eeq ph sk ss sens
             ob lb od ld og lg ps ce lce nm le sl pe ae psc sb msb pc pcm stf ssq lsq srm slk = true) :
    m5s = 1 /\ ssms = 1 /\ fro = 0 /\ q = 0 /\ slk = 0 /\ sl = 1 /\ pe >= ae := by
  unfold os_whole_v4_access_os_whole_v4_media_capture_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hq, wrap hfro, wrap hslk, w_0, w_1, w_2, w_3, w_4] at hok
  rcases hok with ⟨_, _, _, _, _, _, hq0, hfro0, hslk0, hlock, hbr⟩
  have hl := lock_fence_elim m5s ssms beq eeq fro q ph hm5 hssm hbeq heeq hfro hq hph hfro0 hq0 hlock
  have hind : sl = 1 /\ pe >= ae := by
    by_cases hop1 : aFxWrap op = 1
    · rw [hop1] at hbr
      simp only [↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1] at hbr
      have hm := hbr.2
      unfold os_media_sm_os_media_sm_preview_deliver_ok_typed at hm
      have hc := wrap_dite10 hm
      simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1] at hc
      exact media_indicator_elim sl pe ae hsl hpe hae hc.2.2.2.2.2.1
    · by_cases hop2 : aFxWrap op = 2
      · rw [hop2] at hbr
        simp only [show (2 : Int) ≠ 1 by decide, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1] at hbr
        have hm := hbr.2.2
        unfold os_media_sm_os_media_sm_still_deliver_ok_typed at hm
        have hc := wrap_dite10 hm
        simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1] at hc
        exact media_indicator_elim sl pe ae hsl hpe hae hc.2.2.2.2.2.1
      · by_cases hop3 : aFxWrap op = 3
        · rw [hop3] at hbr
          simp only [show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1] at hbr
          have hm := hbr.2
          unfold os_media_sm_os_media_sm_pcm_deliver_ok_typed at hm
          have hc := wrap_dite10 hm
          simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1] at hc
          exact media_indicator_elim sl pe ae hsl hpe hae hc.2.2.2.2.2.1
        · by_cases hop4 : aFxWrap op = 4
          · rw [hop4] at hbr
            simp only [show (4 : Int) ≠ 1 by decide, show (4 : Int) ≠ 2 by decide, show (4 : Int) ≠ 3 by decide, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1] at hbr
            have hm := hbr.2
            unfold os_media_sm_os_media_sm_shutter_step_typed at hm
            have hc := wrap_dite10 hm
            simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1] at hc
            exact media_indicator_elim sl pe ae hsl hpe hae hc.2.2.2.2.2.2.2.2.2.2.2.1
          · simp only [hop1, hop2, hop3, hop4, ↓reduceDIte, Bool.false_eq_true] at hbr
  exact ⟨hl.1, hl.2.1, hfro0, hq0, hslk0, hind.1, hind.2⟩

-- =============================================================================
-- Section 4: W14 Native Transport (TCP/TLS/QUIC/H3) & Wireless v4 IFC Confinement
-- =============================================================================

theorem W14_net_v4_ifc_confinement
    (zone pinned hwm fhwm mcls sc : Int)
    (hz : inFix61 zone) (hp : inFix61 pinned) (hh : inFix61 hwm)
    (hf : inFix61 fhwm) (hm : inFix61 mcls) (hsc : inFix61 sc)
    (hok : os_whole_v4_access_net_v4_ifc_ok_p_typed zone pinned hwm fhwm mcls sc = true) :
    (1 <= zone /\ zone <= 3) /\ hwm < 3 /\ fhwm < 2 /\
    (zone ≠ 1 -> hwm < 2) /\ ((zone = 3 /\ pinned = 0) -> hwm = 0) := by
  unfold os_whole_v4_access_net_v4_ifc_ok_p_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hz, wrap hp, wrap hh, wrap hf, wrap hm, wrap hsc,
             w_0, w_1, w_2, w_3, w_8, w_16] at hok
  rcases hok with ⟨⟨hz1, hz3, _, hh0, _, hf0, _, _, _, _⟩, hbody⟩
  by_cases hz1e : zone = 1
  · simp only [hz1e, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, Bool.or_eq_true,
               Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hbody
    rcases hbody with ⟨hprov, _⟩
    unfold os_net_access_os_net_prov_ok_typed at hprov
    simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, wrap hh, wrap hf, w_3, w_2] at hprov
    rcases hprov with ⟨_, _, _, _, hh3, hf2, _, _⟩
    refine ⟨⟨hz1, hz3⟩, hh3, hf2, fun h => False.elim (h hz1e), fun ⟨h3, _⟩ => by omega⟩
  · simp only [hz1e, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, Bool.or_eq_true,
               Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hbody
    rcases hbody with ⟨hprov, hpub⟩
    unfold os_net_access_os_net_prov_ok_typed at hprov
    simp only [dite_f, ite_f, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
               decide_eq_false_iff_not, wrap hh, wrap hf, w_2, w_3, w_16] at hprov
    rcases hprov with ⟨_, _, _, _, hh3, hf2, hsink16, _⟩
    have hh2 : hwm < 2 := by
      have hne2 : hwm ≠ 2 := by
        intro h2; simp only [h2, decide_true, Bool.and_self, Bool.true_eq_false] at hsink16
      omega
    refine ⟨⟨hz1, hz3⟩, hh3, hf2, fun _ => hh2, ?_⟩
    intro ⟨hz3e, hp0⟩
    rcases hpub with hne | hh0e
    · exfalso; simp only [hz3e, hp0, decide_true, Bool.and_self, Bool.true_eq_false] at hne
    · exact hh0e

theorem W14a_root49_tcp_requires_endpoint_dial
    (h4 s4 q fro zone pin hwm fhwm mcls sc epd ent isn cr twr twa mtw ret
     ts so ko la ks suite seq pb ctl am cc amv nb na nl nh tq : Int)
    (hepd : inFix61 epd)
    (hok : os_whole_v4_access_os_whole_v4_net_tcp_tls_ok_typed
             1 h4 s4 q fro zone pin hwm fhwm mcls sc epd ent isn cr twr twa mtw ret
             ts so ko la ks suite seq pb ctl am cc amv nb na nl nh tq = true) :
    epd = 1 := by
  unfold os_whole_v4_access_os_whole_v4_net_tcp_tls_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_1, wrap hepd] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, hbr⟩
  simp only [↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hbr
  exact hbr.2.1

theorem W14b_root49_tls_aead_and_ca_chain_time
    (h4 s4 q fro zone pin hwm fhwm mcls sc epd ent isn cr twr twa mtw ret
     ts so ko la ks suite seq pb ctl am cc amv nb na nl nh tq : Int)
    (hpb : inFix61 pb) (hctl : inFix61 ctl) (hseq : inFix61 seq) (ham : inFix61 am)
    (hcc : inFix61 cc) (hamv : inFix61 amv) (htq : inFix61 tq)
    (hok : os_whole_v4_access_os_whole_v4_net_tcp_tls_ok_typed
             2 h4 s4 q fro zone pin hwm fhwm mcls sc epd ent isn cr twr twa mtw ret
             ts so ko la ks suite seq pb ctl am cc amv nb na nl nh tq = true) :
    pb > 0 /\ ctl > 0 /\ seq < pb /\ seq < ctl /\
    ((am = 1 \/ am = 2) -> cc = 1 /\ amv = 1 /\ tq = 3) := by
  unfold os_whole_v4_access_os_whole_v4_net_tcp_tls_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, w_2, w_1, w_0, w_3,
             wrap hpb, wrap hctl, wrap hseq, wrap ham, wrap hcc, wrap hamv, wrap htq] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, hbr⟩
  simp only [show (2 : Int) ≠ 1 by decide, ↓reduceDIte, dite_f, ite_f,
             Bool.and_eq_true, decide_eq_true_eq] at hbr
  rcases hbr with ⟨_, _, hpb0, hctl0, _, hseqlim, hambr⟩
  have hlt_pb_ctl : seq < pb /\ seq < ctl := by
    have hmin2 : forall a b : Int, inFix61 a -> inFix61 b ->
        inFix61 (os_whole_v4_access_min2_typed a b) /\
        os_whole_v4_access_min2_typed a b <= a /\
        os_whole_v4_access_min2_typed a b <= b := by
      intro a b ha hb
      unfold os_whole_v4_access_min2_typed
      simp only [wrap ha, wrap hb]
      split
      · exact ⟨ha, Int.le_refl a, ‹_›⟩
      · exact ⟨hb, by omega, Int.le_refl b⟩
    have hsl_fix : inFix61 (if _h : aFxWrap suite = 1 then (8388608 : Int)
                             else if _h : aFxWrap suite = 2 then 281474976710655 else 0) := by
      split
      · exact ⟨by decide, by decide⟩
      · split
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
    have hm_pc := hmin2 pb ctl hpb hctl
    have hm_all := hmin2 _ _ hsl_fix hm_pc.1
    unfold os_net_tls_access_os_net_tls_seq_limit_ok_typed at hseqlim
    try unfold os_net_tls_access_os_net_tls_seq_ok_typed at hseqlim
    simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, wrap hseq, wrap hm_all.1] at hseqlim
    have hlt := hseqlim.2.2.2
    omega
  refine ⟨hpb0, hctl0, hlt_pb_ctl.1, hlt_pb_ctl.2, ?_⟩
  intro hca
  split at hambr
  · simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hambr
    rcases hambr with ⟨hcc1, hamv1, hct⟩
    unfold os_net_tls_access_os_net_tls_chain_time_ok_typed at hct
    unfold os_net_tls_access_tls_min_time_quality_typed at hct
    simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, wrap htq, w_3] at hct
    exact ⟨hcc1, hamv1, hct.1⟩
  · rename_i hneg
    exfalso; exact hneg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hca)

theorem W14c_root50_quic_h3_guards
    (h4 s4 q fro zone pin hwm fhwm mcls sc st sl lo nem tpin suite pkts cal sp sk ft : Int)
    (hst : inFix61 st) (hsu : inFix61 suite) (hcal : inFix61 cal)
    (hpk : inFix61 pkts) (hsp : inFix61 sp) (hft : inFix61 ft)
    (hok : os_whole_v4_access_os_whole_v4_net_quic_h3_ok_typed
             h4 s4 q fro zone pin hwm fhwm mcls sc st sl lo nem tpin suite pkts cal sp sk ft = true) :
    st = 3 /\ suite = 4865 /\ cal > 0 /\ pkts < 8388608 /\ pkts < cal /\ sp = 0 /\ ft ≠ 5 := by
  unfold os_whole_v4_access_os_whole_v4_net_quic_h3_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hst, wrap hsu, wrap hcal, wrap hpk, wrap hsp, wrap hft,
             w_0, w_3, w_4865, w_8388608] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, hst3, hsu4865, hcal0, _, _, haead, hspin, hh3⟩
  have hlt : pkts < 8388608 /\ pkts < cal := by
    unfold os_net_quic_access_os_net_quic_aead_limit_ok_typed at haead
    unfold os_whole_v4_access_min2_typed at haead
    simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, wrap hpk, wrap hcal, w_0, w_8388608] at haead
    rcases haead with ⟨_, _, _, hlt0⟩
    split at hlt0
    · rw [w_8388608] at hlt0; omega
    · rw [wrap hcal] at hlt0; omega
  have hsp0 : sp = 0 := by
    unfold os_net_quic_access_os_net_quic_spin_zero_ok_typed at hspin
    simp only [decide_eq_true_eq, wrap hsp, w_0] at hspin
    exact hspin
  have hft5 : ft ≠ 5 := by
    intro h5
    rw [h5] at hh3
    unfold os_net_h3_access_os_net_h3_frame_allowed_ok_typed at hh3
    have hinv : aFxWrap 5 ≠ aFxWrap os_net_h3_access_h3_vlq_invalid_typed := by decide
    have hres : os_net_h3_access_os_net_h3_frame_reserved_acc_p_typed 5 = false := by decide
    have hpp : aFxWrap 5 = aFxWrap os_net_h3_access_h3_acc_frame_push_promise_typed := by decide
    simp only [hinv, hres, hpp, Bool.false_eq_true, ↓reduceDIte] at hh3
    split at hh3 <;> cases hh3
  exact ⟨hst3, hsu4865, hcal0, hlt.1, hlt.2, hsp0, hft5⟩

theorem W14d_root46_wifi_feature_enable
    (op h4 s4 q fro rf tier pv hak hmble hbb hft howe hfo
     co av hp rs qb v4m akm gid rsn sae mp mc pw gc bc mdp md mde r0 qea qnfr ent hwm fhwm ez : Int)
    (hop : inFix61 op) (hakm : inFix61 akm) (hv4m : inFix61 v4m)
    (hhak : inFix61 hak) (hhft : inFix61 hft) (hhowe : inFix61 howe)
    (hok : os_whole_v4_access_os_whole_v4_wl_wifi_roam_ok_typed
             op h4 s4 q fro rf tier pv hak hmble hbb hft howe hfo
             co av hp rs qb v4m akm gid rsn sae mp mc pw gc bc mdp md mde r0 qea qnfr ent hwm fhwm ez = true) :
    ((op = 1 /\ akm = 24) -> hak = 1) /\
    ((op = 1 /\ v4m = 4 /\ akm = 9) -> hft = 1) /\
    (op = 2 -> hft = 1) /\
    (op = 3 -> howe = 1) := by
  unfold os_whole_v4_access_os_whole_v4_wl_wifi_roam_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hop, wrap hakm, wrap hv4m, wrap hhak, wrap hhft, wrap hhowe,
             w_0, w_1, w_2, w_3, w_4, w_9, w_24] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, _, hbr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨ho1, ha24⟩
    simp only [ho1, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, Bool.or_eq_true,
               Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ha24] at hbr
    rcases hbr.1 with hne | h1
    · exfalso; exact hne trivial
    · exact h1
  · intro ⟨ho1, hm4, ha9⟩
    simp only [ho1, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, Bool.or_eq_true,
               Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, hm4, ha9] at hbr
    rcases hbr.2.1 with hne | h1
    · exfalso; simp only [decide_true, Bool.and_self, Bool.true_eq_false] at hne
    · exact h1
  · intro ho2
    simp only [ho2, show (2 : Int) ≠ 1 by decide, ↓reduceDIte, dite_f, ite_f,
               Bool.and_eq_true, decide_eq_true_eq] at hbr
    exact hbr.1
  · intro ho3
    simp only [ho3, show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceDIte,
               dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hbr
    exact hbr.1

theorem W14e_root48_usb_and_failover_ifc
    (op h4 s4 q fro rf tier pv hak hmble hbb hft howe hfo bk da sf ub au ez tm hwm fhwm : Int)
    (hop : inFix61 op) (hbk : inFix61 bk) (hhm : inFix61 hmble) (hhf : inFix61 hfo)
    (hub : inFix61 ub) (hhwm : inFix61 hwm) (hfhwm : inFix61 fhwm)
    (hok : os_whole_v4_access_os_whole_v4_wl_usb_failover_ok_typed
             op h4 s4 q fro rf tier pv hak hmble hbb hft howe hfo bk da sf ub au ez tm hwm fhwm = true) :
    (op = 1 -> bk = 2 /\ hmble = 1) /\
    (op = 2 -> hfo = 1 /\ (ub = 1 -> hwm < 2 /\ fhwm < 2)) := by
  unfold os_whole_v4_access_os_whole_v4_wl_usb_failover_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hop, wrap hbk, wrap hhm, wrap hhf, wrap hub, wrap hhwm, wrap hfhwm,
             w_0, w_1, w_2] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, hbr⟩
  refine ⟨?_, ?_⟩
  · intro ho1
    simp only [ho1, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hbr
    exact ⟨hbr.2.1, hbr.1⟩
  · intro ho2
    simp only [ho2, show (2 : Int) ≠ 1 by decide, ↓reduceDIte, dite_f, ite_f,
               Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
    refine ⟨hbr.1, ?_⟩
    intro hub1
    rcases hbr.2.2.2.2.2.2.2 with h0 | hlt
    · omega
    · exact hlt

-- =============================================================================
-- Section 5: W15 Wave M5 Super-Root, PQ Quorum & Physical Flash Command Admission
-- =============================================================================

theorem W15a_root51_m5_frozen_and_reserve_bounds
    (op h4 s4 q fro fhwm ba frz rec po own ag ce dhwm co : Int)
    (hop : inFix61 op) (hfrz : inFix61 frz) (hdh : inFix61 dhwm)
    (hok : os_whole_v4_access_os_whole_v4_boot_m5_agg_ok_typed
             op h4 s4 q fro fhwm ba frz rec po own ag ce dhwm co = true) :
    frz = 0 /\ (op = 3 -> 63 <= dhwm /\ dhwm <= 1048574) := by
  unfold os_whole_v4_access_os_whole_v4_boot_m5_agg_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hop, wrap hfrz, wrap hdh, w_0, w_1, w_2, w_3, w_63, w_1048574] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, hfrz0, _, _, _, hbr⟩
  refine ⟨hfrz0, ?_⟩
  intro ho3
  simp only [ho3, show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceDIte,
             dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hbr
  exact ⟨hbr.1, hbr.2.1⟩

theorem W15b_root45_pq_quorum_and_ordering
    (op h4 s4 q fro fhwm m5s ssms beq eeq ph sh nc pqo cbo
     ep ra rr epl x25 ek ct nl wl tb aead wkc
     pa vs cv ds rs pt vd pp np ed ml pf nf sp : Int)
    (hop : inFix61 op) (hsh : inFix61 sh) (hnc : inFix61 nc)
    (hpqo : inFix61 pqo) (hds : inFix61 ds) (hrs : inFix61 rs)
    (hok : os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed
             op h4 s4 q fro fhwm m5s ssms beq eeq ph sh nc pqo cbo
             ep ra rr epl x25 ek ct nl wl tb aead wkc
             pa vs cv ds rs pt vd pp np ed ml pf nf sp = true) :
    sh = 0 /\ nc = 1 /\ ((op = 1 \/ op = 3) -> pqo = 1) /\ ((op = 2 \/ op = 3) -> ds = 0 /\ rs = 0) := by
  unfold os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hop, wrap hsh, wrap hnc, wrap hpqo, wrap hds, wrap hrs,
             w_0, w_1, w_2, w_3] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, hsh0, hnc1, _, _, hbr⟩
  refine ⟨hsh0, hnc1, ?_, ?_⟩
  · intro ho13
    rcases ho13 with ho1 | ho3
    · simp only [ho1, ↓reduceDIte, dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hbr
      exact hbr.2.1
    · simp only [ho3, show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceDIte,
                 dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hbr
      exact hbr.2.1
  · intro ho23
    have hqf : os_vault_pq_access_os_vlt_pq_quorum_finalize_ok_typed
                 pa vs cv ds rs pt vd pp np ed ml = true -> ds = 0 /\ rs = 0 := by
      intro hq
      unfold os_vault_pq_access_os_vlt_pq_quorum_finalize_ok_typed at hq
      simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq, wrap hds, wrap hrs, w_0] at hq
      exact ⟨hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1⟩
    rcases ho23 with ho2 | ho3
    · simp only [ho2, show (2 : Int) ≠ 1 by decide, ↓reduceDIte, dite_f, ite_f,
                 Bool.and_eq_true, decide_eq_true_eq] at hbr
      exact hqf hbr.2.2
    · simp only [ho3, show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceDIte,
                 dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hbr
      have ha := hbr.2.2.2
      unfold os_vault_pq_access_os_vlt_pq_epoch_accept_ok_typed at ha
      simp only [dite_f, ite_f, Bool.and_eq_true] at ha
      exact hqf ha.2.1

theorem W15c_root55_flash_silicon_qual_disjoint
    (h4 sv1 q fro ak ff fep cep ag qf kpf usegs bfm s4ls s4rp s4ao s4tb
     op off nb eb pu pp psz poff wlo whi bc rpr enr ie pf ro : Int)
    (hak : inFix61 ak) (hff : inFix61 ff) (hfep : inFix61 fep) (hcep : inFix61 cep)
    (hqf : inFix61 qf) (hkpf : inFix61 kpf) (hfro : inFix61 fro)
    (hop : inFix61 op) (husegs : inFix61 usegs) (hbfm : inFix61 bfm)
    (hok : os_whole_v4_access_os_whole_v4_flash_silicon_write_ok_typed
             h4 sv1 q fro ak ff fep cep ag qf kpf usegs bfm s4ls s4rp s4ao s4tb
             op off nb eb pu pp psz poff wlo whi bc rpr enr ie pf ro = true) :
    (2 <= op /\ op <= 4) /\ ak = 2 /\ ff = 0 /\ fep <= cep /\ qf = 0 /\ kpf = 1 /\ fro = 0 /\
    (bfm = 0 -> usegs >= 4) /\ (bfm = 2 -> op = 2 /\ usegs = 3) := by
  unfold os_whole_v4_access_os_whole_v4_flash_silicon_write_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap hak, wrap hff, wrap hfep, wrap hcep, wrap hqf, wrap hkpf, wrap hfro,
             wrap hop, wrap husegs, wrap hbfm, w_0, w_1, w_2, w_3, w_4] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, hfro0, hop2, hop4, hak2, hff0, _, hfcep, _, _, hqf0, hkpf1, _, hbr⟩
  refine ⟨⟨hop2, hop4⟩, hak2, hff0, hfcep, hqf0, hkpf1, hfro0, ?_, ?_⟩
  · intro hb0
    simp only [hb0, ↓reduceDIte, decide_eq_true_eq] at hbr
    exact hbr
  · intro hb2
    simp only [hb2, show (2 : Int) ≠ 0 by decide, show (2 : Int) ≠ 1 by decide, ↓reduceDIte,
               dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq] at hbr
    exact ⟨hbr.1.1.1.1, hbr.1.1.1.2⟩

-- =============================================================================
-- Section 6: W16 Low-28 Preservation, Eligibility, Sticky framed_ro & Witnesses
-- =============================================================================

theorem W16a_low28_preservation (h3 pks upper : Nat)
    (hh3 : h3 <= 268435455) (hpks : pks <= 268435455)
    (hup : Nat.land upper 268435455 = 0) :
    Nat.land (Nat.lor (Nat.lor h3 pks) upper) 268435455 = Nat.lor h3 pks /\
    (pks = 0 -> Nat.land (Nat.lor (Nat.lor h3 pks) upper) 268435455 = h3) := by
  have hlt1 : h3 < 2^28 := by omega
  have hlt2 : pks < 2^28 := by omega
  have hmask : (268435455 : Nat) = 2^28 - 1 := by decide
  have hbase : Nat.land (Nat.lor (Nat.lor h3 pks) upper) 268435455 = Nat.lor h3 pks := by
    apply Nat.eq_of_testBit_eq
    intro i
    change ((h3 ||| pks ||| upper) &&& 268435455).testBit i = (h3 ||| pks).testBit i
    simp only [Nat.testBit_and, Nat.testBit_or]
    by_cases hi : i < 28
    · have ht : Nat.testBit 268435455 i = true := by
        rw [hmask, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      have hu : Nat.testBit upper i = false := by
        have h0 := congrArg (fun n => Nat.testBit n i) hup
        change (upper &&& 268435455).testBit i = Nat.testBit 0 i at h0
        simp only [Nat.testBit_and, Nat.zero_testBit, ht, Bool.and_true] at h0
        exact h0
      simp only [ht, hu, Bool.or_false, Bool.and_true]
    · have h2i : 2^28 <= 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hf : Nat.testBit 268435455 i = false := Nat.testBit_lt_two_pow (by rw [hmask]; omega)
      have h3f : Nat.testBit h3 i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 h2i)
      have hpf : Nat.testBit pks i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 h2i)
      simp only [hf, h3f, hpf, Bool.and_false, Bool.or_false]
  refine ⟨hbase, ?_⟩
  intro hp0
  rw [hbase, hp0]
  exact Nat.or_zero h3

theorem W16b_root56_eligibility_and_confinement
    (dom h4 tc unt fro far m5l sv1 sv4 : Int)
    (hdom : inFix61 dom) (hh4 : inFix61 h4) (htc : inFix61 tc)
    (hunt : inFix61 unt) (hfro : inFix61 fro) (hfar : inFix61 far) (hm5l : inFix61 m5l)
    (hok : os_whole_v4_access_os_whole_v4_manifest_domain_ok_typed
             dom h4 tc unt fro far m5l sv1 sv4 = true) :
    (tc = 1 -> aFxAndInt h4 927712935936 = 0) /\
    ((tc = 1 /\ dom ≠ 18) -> aFxAndInt h4 805306368 = 0) /\
    ((tc = 2 \/ tc = 8 \/ unt = 1) -> aFxAndInt h4 1099243192320 = 0) /\
    (aFxAndInt h4 206963736576 ≠ 0 -> m5l = 1) /\
    (aFxAndInt h4 549755813888 ≠ 0 -> far = 2) /\
    (fro = 1 -> aFxAndInt h4 1099377409597 = 0) := by
  unfold os_whole_v4_access_os_whole_v4_manifest_domain_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             decide_eq_true_eq, decide_eq_false_iff_not,
             wrap hdom, wrap hh4, wrap htc, wrap hunt, wrap hfro, wrap hfar, wrap hm5l,
             OsAccessSafety.aFxWrap_aFxAndInt,
             w_0, w_1, w_2, w_8, w_18, w_805306368, w_927712935936, w_1099243192320,
             w_206963736576, w_549755813888, w_1099377409597] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hv4el, hpqel, hsysel, _, _, hfroel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5el, hflel⟩
  have hnot_dec : forall a : Int, (!decide (a = 0)) = false -> a = 0 := by
    intro a h
    by_cases ha : a = 0
    · exact ha
    · simp [ha] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro htc1
    rcases hsysel with h0 | ⟨_, h0⟩
    · exact hnot_dec _ h0
    · omega
  · intro ⟨htc1, hd18⟩
    rcases hpqel with h0 | ⟨_, h0 | ⟨h18, _⟩⟩
    · exact hnot_dec _ h0
    · omega
    · exact False.elim (hd18 h18)
  · intro hbad
    rcases hv4el with h0 | ⟨hu0, htc01⟩
    · exact hnot_dec _ h0
    · rcases hbad with h2 | h8 | hu1 <;> omega
  · intro hlg
    rcases hm5el with h0 | h1
    · exact False.elim (hlg (hnot_dec _ h0))
    · exact h1
  · intro hfl
    rcases hflel with h0 | h2
    · exact False.elim (hfl (hnot_dec _ h0))
    · exact h2
  · intro hfro1
    rcases hfroel with h0 | hmask
    · omega
    · exact hmask

theorem W16c_root54_sticky_framed_ro_and_non_promotion
    (op h4 s4 q tok nl alh h2d alr pfr rfr nfr ver sid hsub ag hag fc ph pls nls np
     sge ffg lfg lege kba afg wnu hte psa sbd : Int)
    (halr : inFix61 alr) (hpfr : inFix61 pfr) (hrfr : inFix61 rfr) (hnfr : inFix61 nfr)
    (hop : inFix61 op) (hnls : inFix61 nls)
    (hok : os_whole_v4_access_os_whole_v4_ui_session_sak_ok_typed
             op h4 s4 q tok nl alh h2d alr pfr rfr nfr ver sid hsub ag hag fc ph pls nls np
             sge ffg lfg lege kba afg wnu hte psa sbd = true) :
    ((alr = 1 /\ pfr = 1) -> nfr = 1) /\
    ((op = 2 /\ nfr = 1) -> nls ≠ 1) := by
  unfold os_whole_v4_access_os_whole_v4_ui_session_sak_ok_typed at hok
  simp only [dite_f, ite_f, Bool.and_eq_true, decide_eq_true_eq,
             wrap halr, wrap hpfr, wrap hrfr, wrap hnfr, wrap hop, wrap hnls, w_0, w_1, w_2] at hok
  rcases hok with ⟨_, _, _, _, _, _, _, _, _, _, _, hsticky, _, _, hbr⟩
  refine ⟨?_, ?_⟩
  · intro ⟨ha1, hp1⟩
    unfold os_ui_session_sm_os_ui_ssm_next_framed_ro_typed at hsticky
    simp only [wrap halr, wrap hpfr, wrap hrfr, ha1, hp1, w_0, w_1] at hsticky
    split at hsticky
    · rw [w_1] at hsticky; omega
    · rename_i hneg
      exfalso; exact hneg (by simp)
  · intro ⟨ho2, hn1⟩
    simp only [ho2, show (2 : Int) ≠ 1 by decide, ↓reduceDIte, dite_f, ite_f,
               Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               decide_eq_true_eq, decide_eq_false_iff_not, hn1] at hbr
    rcases hbr.1 with h0 | hne1
    · omega
    · exact hne1

-- =============================================================================
-- Section 7: W16d Constructive Positive & Negative Witnesses Across All 12 Roots
-- =============================================================================

theorem W16d_root45_witnesses :
    os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed
      1 268435456 321 0 0 0 1 1 1 1 0 0 1 1 1
      1 1 0 32 1 1 1088 12 48 1 1 1
      3 2 2 0 0 1 1 1 1 1 1 0 0 1 = true /\
    os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed
      2 536870912 321 0 0 0 1 1 1 1 0 0 1 0 0
      1 1 0 32 1 1 1088 12 48 1 1 1
      3 2 2 0 0 1 1 1 1 1 1 0 0 0 = true /\
    os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed
      3 536870912 321 0 0 0 1 1 1 1 0 0 1 1 1
      1 1 0 32 1 1 1088 12 48 1 1 1
      3 2 2 0 0 1 1 1 1 1 1 0 0 1 = true /\
    os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed
      1 268435456 321 0 0 0 2 2 1 1 0 0 1 1 1
      1 1 0 32 1 1 1088 12 48 1 1 1
      3 2 2 0 0 1 1 1 1 1 1 0 0 1 = false /\
    os_whole_v4_access_os_whole_v4_vault_pq_op_ok_typed
      1 268435456 321 0 0 0 1 1 1 1 0 0 1 0 1
      1 1 0 32 1 1 1088 12 48 1 1 1
      3 2 2 0 0 1 1 1 1 1 1 0 0 1 = false := by
  decide

theorem W16d_roots46_47_48_witnesses :
    os_whole_v4_access_os_whole_v4_wl_wifi_roam_ok_typed
      1 1073741824 2 0 0 0 8 2 1 0 0 1 0 0 1 1 1 1 1
      4 9 19 1 126 1 1 4 4 6 1 100 1 1 1 1 1 0 0 3 = true /\
    os_whole_v4_access_os_whole_v4_wl_wifi_roam_ok_typed
      1 1073741824 2 0 0 0 8 2 1 0 0 0 0 0 1 1 1 1 1
      4 9 19 1 126 1 1 4 4 6 1 100 1 1 1 1 1 0 0 3 = false /\
    os_whole_v4_access_os_whole_v4_wl_ble_bond_ok_typed
      1 2147483648 2 0 0 0 8 2 0 1 1 0 0 0 1 1 1 1 1
      4 0 100 (-1) (-1) (-1) (-1) 16 1 1 1 1 1 1 = true /\
    os_whole_v4_access_os_whole_v4_wl_ble_bond_ok_typed
      3 2147483648 2 0 0 0 8 1 0 0 0 0 0 0 1 1 1 1 1
      1 0 100 (-1) (-1) (-1) (-1) 16 1 1 1 7 1 1 = true /\
    os_whole_v4_access_os_whole_v4_wl_ble_bond_ok_typed
      1 2147483648 2 0 0 0 8 1 0 0 0 0 0 0 1 1 1 1 1
      1 0 100 (-1) (-1) (-1) (-1) 16 1 1 1 7 1 1 = false /\
    os_whole_v4_access_os_whole_v4_wl_usb_failover_ok_typed
      1 4294967296 2 0 0 0 8 2 0 1 0 0 0 0 2 0 1 0 0 3 2 0 0 = true /\
    os_whole_v4_access_os_whole_v4_wl_usb_failover_ok_typed
      1 4294967296 2 0 0 0 8 2 0 1 0 0 0 0 1 0 1 0 0 3 2 0 0 = false /\
    os_whole_v4_access_os_whole_v4_wl_usb_failover_ok_typed
      2 4294967296 2 0 0 0 8 2 0 0 0 0 0 1 2 0 0 1 1 3 2 1 0 = true /\
    os_whole_v4_access_os_whole_v4_wl_usb_failover_ok_typed
      2 4294967296 2 0 0 0 8 2 0 0 0 0 0 1 2 0 0 1 1 3 2 2 0 = false := by
  decide

theorem W16d_roots49_50_witnesses :
    os_whole_v4_access_os_whole_v4_net_tcp_tls_ok_typed
      1 8589934592 4 0 0 3 0 0 0 1 24 1 1 1 4 0 0 16 0
      3 1 1 1 0 1 10 1000 1000 1 1 1 100 500 200 250 3 = true /\
    os_whole_v4_access_os_whole_v4_net_tcp_tls_ok_typed
      2 8589934592 8 0 0 3 1 1 0 1 24 1 1 1 4 0 0 16 0
      3 1 1 1 0 1 10 1000 1000 3 0 0 0 0 0 0 0 = true /\
    os_whole_v4_access_os_whole_v4_net_tcp_tls_ok_typed
      2 8589934592 8 0 0 3 0 1 0 1 24 1 1 1 4 0 0 16 0
      3 1 1 1 0 1 10 1000 1000 1 1 1 100 500 200 250 3 = false /\
    os_whole_v4_access_os_whole_v4_net_quic_h3_ok_typed
      17179869184 48 0 0 3 1 1 0 1 24 3 1 1 1 1 4865 10 1000 0 1 (-2) = true /\
    os_whole_v4_access_os_whole_v4_net_quic_h3_ok_typed
      17179869184 48 0 0 3 1 1 0 1 24 3 1 1 1 1 4865 10 1000 0 1 5 = false := by
  decide

theorem W16d_roots51_to_56_witnesses :
    os_whole_v4_access_os_whole_v4_boot_m5_agg_ok_typed
      3 34359738368 64 0 0 0 1 0 0 0 1 1 1 100 1 = true /\
    os_whole_v4_access_os_whole_v4_boot_m5_agg_ok_typed
      3 34359738368 64 0 0 0 1 1 0 0 1 1 1 100 1 = false /\
    os_whole_v4_access_os_whole_v4_boot_m5_unlock_ok_typed
      1 68719476736 320 0 0 2 2 1 0 1 0 1 1 = true /\
    os_whole_v4_access_os_whole_v4_boot_m5_unlock_ok_typed
      2 68719476736 320 0 0 1 1 1 0 1 0 1 1 = true /\
    os_whole_v4_access_os_whole_v4_media_capture_ok_typed
      1 137438953984 384 0 0 1 1 1 1 0 3 2 2 1 1 5 5 1 1 1 1 1 100 200 1 10 10 0 1024 4096 1 960 1 2 1 1 0 = true /\
    os_whole_v4_access_os_whole_v4_media_capture_ok_typed
      4 137438953984 384 0 0 1 1 1 1 0 3 2 2 1 1 5 5 1 1 1 1 1 100 200 1 10 10 0 1024 4096 1 960 1 2 1 1 0 = true /\
    os_whole_v4_access_os_whole_v4_ui_session_sak_ok_typed
      2 192 256 0 1 64 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0 0 1 1 1 1 0 0 1 0 0 0 = true /\
    os_whole_v4_access_os_whole_v4_ui_session_sak_ok_typed
      2 192 256 0 1 64 1 1 0 0 0 0 1 5 5 7 7 1 1 0 0 0 1 9 9 1 0 0 1 0 0 0 = true /\
    os_whole_v4_access_os_whole_v4_flash_silicon_write_ok_typed
      549755813888 8 0 0 2 0 5 5 1 0 1 4 0 0 0 0 0
      2 0 16 4096 16 256 65536 0 0 0 1 0 0 0 0 0 = true /\
    os_whole_v4_access_os_whole_v4_flash_silicon_write_ok_typed
      549755813888 8 0 0 1 0 5 5 1 0 1 4 0 0 0 0 0
      2 0 16 4096 16 256 65536 0 0 0 1 0 0 0 0 0 = false /\
    os_whole_v4_access_os_whole_v4_flash_silicon_write_ok_typed
      549755813888 8 0 0 2 0 5 5 1 0 1 3 1 1 1 1 1
      2 0 16 4096 16 256 65536 0 0 0 1 0 0 0 0 0 = true /\
    os_whole_v4_access_os_whole_v4_flash_silicon_write_ok_typed
      549755813888 8 0 0 2 0 5 5 1 0 1 3 2 1 0 1 1
      2 0 16 4096 16 256 65536 0 0 0 1 0 0 0 0 0 = true /\
    os_whole_v4_access_os_whole_v4_flash_silicon_write_ok_typed
      549755813888 8 0 0 2 0 5 5 1 0 1 2 2 1 0 1 1
      2 0 16 4096 16 256 65536 0 0 0 1 0 0 0 0 0 = false /\
    os_whole_v4_access_os_whole_v4_manifest_domain_ok_typed
      18 805306368 1 0 0 0 1 0 321 = true /\
    os_whole_v4_access_os_whole_v4_manifest_domain_ok_typed
      19 805306368 1 0 0 0 1 0 321 = false /\
    os_whole_v4_access_os_whole_v4_manifest_domain_ok_typed
      10 8589934592 8 0 0 0 0 0 12 = false /\
    os_whole_v4_access_os_whole_v4_manifest_domain_ok_typed
      64 134218176 2 0 0 0 0 0 0 = true := by
  decide

end OsWholeSystemSafetyV4
