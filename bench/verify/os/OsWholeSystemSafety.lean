-- @alien-proof: extracted
/-
  OsWholeSystemSafety: universal Lean 4 theorems W1..W6 of the Whole-OS composed access layer, proved directly over
  the mechanically extracted composition OsWholeSystemExtracted (generated from lib/os/whole_access.aln by
  build/alien-lean; docs/ALIEN-OS-PROVEN-ACCESS-COMPOSED-DESIGN.md Section 5.2). Per-kernel facts are transported
  through the definitional W5c bridges or stated over the per-kernel extracted modules directly.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsWholeSystemExtracted
import OsAccessExtracted
import OsNetAccessExtracted
import OsUiAccessExtracted
import OsDevAccessExtracted
import OsBootAccessExtracted
import OsAccessSafety
import OsNetAccessSafety
import OsNetAccessBridge
import OsUiAccessSafety
import OsDevAccessSafety
import OsBootAccessSafety
open AlienPrelude

namespace OsWholeSystemSafety

open OsWholeSystemExtracted

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

-- ===========================================================================
-- 1. The 61-bit range, wraps and Bool shapes
-- ===========================================================================

def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

-- The range predicate, stated by its literal bounds (pinned again in OsWholeSystemObligations).
theorem inFix61_pin : inFix61 = fun n => -1152921504606846976 <= n /\ n <= 1152921504606846975 := rfl

theorem wrap {n : Int} (h : inFix61 n) : aFxWrap n = n := OsAccessSafety.aFxWrap_of_inFix61 h

theorem fix_of {n : Int} (h1 : -1152921504606846976 <= n) (h2 : n <= 1152921504606846975) : inFix61 n :=
  And.intro h1 h2

theorem wrap_and (a b : Int) : aFxWrap (aFxAndInt a b) = aFxAndInt a b := OsAccessSafety.aFxWrap_aFxAndInt a b

theorem and_fix (a b : Int) : inFix61 (aFxAndInt a b) := OsAccessSafety.aFxAndInt_inFix61 a b

-- An app domain: a valid id outside the trusted set {1, 2, 14, 16}.
def AppDom (d : Int) : Prop :=
  1 <= d /\ d <= 4503599627370495 /\ Not (d = 1) /\ Not (d = 2) /\ Not (d = 14) /\ Not (d = 16)

-- A held-authority mask with no privileged bit (WC-HELD-PRIV = 192544).
def NoPriv (h : Int) : Prop :=
  0 <= h /\ h <= 262143 /\ aFxAndInt h 192544 = 0

theorem dite_peel {P : Prop} [Decidable P] {t : Bool} (h : (if _h : P then t else false) = true) :
    P /\ t = true := by
  by_cases hp : P <;> simp_all

theorem ite_else_false_eq_true {P : Prop} [Decidable P] (t : Bool) :
    ((if P then t else false) = true) <-> (P /\ t = true) := by
  by_cases h : P <;> simp [h]

theorem ite_then_true_eq_true {P : Prop} [Decidable P] (r : Bool) :
    ((if P then true else r) = true) <-> (P \/ r = true) := by
  by_cases h : P <;> simp [h]

theorem ite_bool_eq_true {P : Prop} [Decidable P] (a b : Bool) :
    ((if P then a else b) = true) <-> ((P /\ a = true) \/ (Not P /\ b = true)) := by
  by_cases h : P <;> simp [h]

theorem ite_int_eq {P : Prop} [Decidable P] (a b v : Int) :
    ((if P then a else b) = v) <-> ((P /\ a = v) \/ (Not P /\ b = v)) := by
  by_cases h : P <;> simp [h]

-- ===========================================================================
-- 2. W5c: definitional bridges from every copied kernel definition to its per-kernel namesake
-- ===========================================================================

theorem bridge_os_access_os_acc_valid_id_p :
    OsWholeSystemExtracted.os_access_os_acc_valid_id_p_typed = OsAccessExtracted.os_acc_valid_id_p_typed := rfl

theorem bridge_os_access_os_acc_valid_masks_p :
    OsWholeSystemExtracted.os_access_os_acc_valid_masks_p_typed = OsAccessExtracted.os_acc_valid_masks_p_typed := rfl

theorem bridge_os_access_os_acc_lease_ok :
    OsWholeSystemExtracted.os_access_os_acc_lease_ok_typed = OsAccessExtracted.os_acc_lease_ok_typed := rfl

theorem bridge_os_access_os_acc_lifecycle_ok :
    OsWholeSystemExtracted.os_access_os_acc_lifecycle_ok_typed = OsAccessExtracted.os_acc_lifecycle_ok_typed := rfl

theorem bridge_os_access_os_acc_hwm_next :
    OsWholeSystemExtracted.os_access_os_acc_hwm_next_typed = OsAccessExtracted.os_acc_hwm_next_typed := rfl

theorem bridge_os_access_os_acc_sink_gate_ok :
    OsWholeSystemExtracted.os_access_os_acc_sink_gate_ok_typed = OsAccessExtracted.os_acc_sink_gate_ok_typed := rfl

theorem bridge_os_access_os_acc_egress_allowed_core :
    OsWholeSystemExtracted.os_access_os_acc_egress_allowed_core_typed = OsAccessExtracted.os_acc_egress_allowed_core_typed := rfl

theorem bridge_os_access_os_acc_obj_common_ok :
    OsWholeSystemExtracted.os_access_os_acc_obj_common_ok_typed = OsAccessExtracted.os_acc_obj_common_ok_typed := rfl

theorem bridge_os_access_os_acc_obj_target_ok :
    OsWholeSystemExtracted.os_access_os_acc_obj_target_ok_typed = OsAccessExtracted.os_acc_obj_target_ok_typed := rfl

theorem bridge_os_access_os_acc_visible_mode_ok :
    OsWholeSystemExtracted.os_access_os_acc_visible_mode_ok_typed = OsAccessExtracted.os_acc_visible_mode_ok_typed := rfl

theorem bridge_os_access_os_acc_entry_visible_core :
    OsWholeSystemExtracted.os_access_os_acc_entry_visible_core_typed = OsAccessExtracted.os_acc_entry_visible_core_typed := rfl

theorem bridge_os_access_os_acc_flow_obj_ok :
    OsWholeSystemExtracted.os_access_os_acc_flow_obj_ok_typed = OsAccessExtracted.os_acc_flow_obj_ok_typed := rfl

theorem bridge_os_access_os_acc_flow_allowed_core :
    OsWholeSystemExtracted.os_access_os_acc_flow_allowed_core_typed = OsAccessExtracted.os_acc_flow_allowed_core_typed := rfl

theorem bridge_os_net_access_os_net_valid_id_p :
    OsWholeSystemExtracted.os_net_access_os_net_valid_id_p_typed = OsNetAccessExtracted.os_net_access_os_net_valid_id_p_typed := rfl

theorem bridge_os_net_access_os_net_valid_ts_p :
    OsWholeSystemExtracted.os_net_access_os_net_valid_ts_p_typed = OsNetAccessExtracted.os_net_access_os_net_valid_ts_p_typed := rfl

theorem bridge_os_net_access_os_net_mask_p :
    OsWholeSystemExtracted.os_net_access_os_net_mask_p_typed = OsNetAccessExtracted.os_net_access_os_net_mask_p_typed := rfl

theorem bridge_os_net_access_os_net_lease_ok :
    OsWholeSystemExtracted.os_net_access_os_net_lease_ok_typed = OsNetAccessExtracted.os_net_access_os_net_lease_ok_typed := rfl

theorem bridge_os_net_access_os_net_prov_ok :
    OsWholeSystemExtracted.os_net_access_os_net_prov_ok_typed = OsNetAccessExtracted.os_net_access_os_net_prov_ok_typed := rfl

theorem bridge_os_net_access_os_net_ops_shape_p :
    OsWholeSystemExtracted.os_net_access_os_net_ops_shape_p_typed = OsNetAccessExtracted.os_net_access_os_net_ops_shape_p_typed := rfl

theorem bridge_os_net_access_os_net_sinks_shape_p :
    OsWholeSystemExtracted.os_net_access_os_net_sinks_shape_p_typed = OsNetAccessExtracted.os_net_access_os_net_sinks_shape_p_typed := rfl

theorem bridge_os_net_access_os_net_cap_scheme_tls_p :
    OsWholeSystemExtracted.os_net_access_os_net_cap_scheme_tls_p_typed = OsNetAccessExtracted.os_net_access_os_net_cap_scheme_tls_p_typed := rfl

theorem bridge_os_net_access_os_net_cap_live_nq_p :
    OsWholeSystemExtracted.os_net_access_os_net_cap_live_nq_p_typed = OsNetAccessExtracted.os_net_access_os_net_cap_live_nq_p_typed := rfl

theorem bridge_os_net_access_os_net_flow_pair_ok :
    OsWholeSystemExtracted.os_net_access_os_net_flow_pair_ok_typed = OsNetAccessExtracted.os_net_access_os_net_flow_pair_ok_typed := rfl

theorem bridge_os_ui_access_os_ui_flag_p :
    OsWholeSystemExtracted.os_ui_access_os_ui_flag_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_flag_p_typed := rfl

theorem bridge_os_ui_access_os_ui_in_p :
    OsWholeSystemExtracted.os_ui_access_os_ui_in_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_in_p_typed := rfl

theorem bridge_os_ui_access_os_ui_valid_id_p :
    OsWholeSystemExtracted.os_ui_access_os_ui_valid_id_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_valid_id_p_typed := rfl

theorem bridge_os_ui_access_os_ui_valid_ts_p :
    OsWholeSystemExtracted.os_ui_access_os_ui_valid_ts_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_valid_ts_p_typed := rfl

theorem bridge_os_ui_access_os_ui_lease_ok :
    OsWholeSystemExtracted.os_ui_access_os_ui_lease_ok_typed = OsUiAccessExtracted.os_ui_access_os_ui_lease_ok_typed := rfl

theorem bridge_os_ui_access_os_ui_lifecycle_ok :
    OsWholeSystemExtracted.os_ui_access_os_ui_lifecycle_ok_typed = OsUiAccessExtracted.os_ui_access_os_ui_lifecycle_ok_typed := rfl

theorem bridge_os_ui_access_os_ui_layer_table_p :
    OsWholeSystemExtracted.os_ui_access_os_ui_layer_table_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_layer_table_p_typed := rfl

theorem bridge_os_ui_access_os_ui_layer_allowed_core :
    OsWholeSystemExtracted.os_ui_access_os_ui_layer_allowed_core_typed = OsUiAccessExtracted.os_ui_access_os_ui_layer_allowed_core_typed := rfl

theorem bridge_os_ui_access_os_ui_commit_allowed_core :
    OsWholeSystemExtracted.os_ui_access_os_ui_commit_allowed_core_typed = OsUiAccessExtracted.os_ui_access_os_ui_commit_allowed_core_typed := rfl

theorem bridge_os_ui_access_os_ui_complete_domain_p :
    OsWholeSystemExtracted.os_ui_access_os_ui_complete_domain_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_complete_domain_p_typed := rfl

theorem bridge_os_ui_access_os_ui_consent_complete_ok_core :
    OsWholeSystemExtracted.os_ui_access_os_ui_consent_complete_ok_core_typed = OsUiAccessExtracted.os_ui_access_os_ui_consent_complete_ok_core_typed := rfl

theorem bridge_os_dev_access_id_p :
    OsWholeSystemExtracted.os_dev_access_id_p_typed = OsDevAccessExtracted.os_dev_access_id_p_typed := rfl

theorem bridge_os_dev_access_nat_p :
    OsWholeSystemExtracted.os_dev_access_nat_p_typed = OsDevAccessExtracted.os_dev_access_nat_p_typed := rfl

theorem bridge_os_dev_access_bit_p :
    OsWholeSystemExtracted.os_dev_access_bit_p_typed = OsDevAccessExtracted.os_dev_access_bit_p_typed := rfl

theorem bridge_os_dev_access_in_p :
    OsWholeSystemExtracted.os_dev_access_in_p_typed = OsDevAccessExtracted.os_dev_access_in_p_typed := rfl

theorem bridge_os_dev_access_pow2_p :
    OsWholeSystemExtracted.os_dev_access_pow2_p_typed = OsDevAccessExtracted.os_dev_access_pow2_p_typed := rfl

theorem bridge_os_dev_access_page_p :
    OsWholeSystemExtracted.os_dev_access_page_p_typed = OsDevAccessExtracted.os_dev_access_page_p_typed := rfl

theorem bridge_os_dev_access_lease_ok :
    OsWholeSystemExtracted.os_dev_access_lease_ok_typed = OsDevAccessExtracted.os_dev_access_lease_ok_typed := rfl

theorem bridge_os_dev_access_os_dev_lifecycle_ok :
    OsWholeSystemExtracted.os_dev_access_os_dev_lifecycle_ok_typed = OsDevAccessExtracted.os_dev_access_os_dev_lifecycle_ok_typed := rfl

theorem bridge_os_dev_access_dma_frame_ok :
    OsWholeSystemExtracted.os_dev_access_dma_frame_ok_typed = OsDevAccessExtracted.os_dev_access_dma_frame_ok_typed := rfl

theorem bridge_os_dev_access_os_dev_dma_map_allowed_core :
    OsWholeSystemExtracted.os_dev_access_os_dev_dma_map_allowed_core_typed = OsDevAccessExtracted.os_dev_access_os_dev_dma_map_allowed_core_typed := rfl

theorem bridge_os_dev_access_flash_geom_ok :
    OsWholeSystemExtracted.os_dev_access_flash_geom_ok_typed = OsDevAccessExtracted.os_dev_access_flash_geom_ok_typed := rfl

theorem bridge_os_dev_access_os_flash_op_ok :
    OsWholeSystemExtracted.os_dev_access_os_flash_op_ok_typed = OsDevAccessExtracted.os_dev_access_os_flash_op_ok_typed := rfl

theorem bridge_os_boot_access_os_ba_valid_id_p :
    OsWholeSystemExtracted.os_boot_access_os_ba_valid_id_p_typed = OsBootAccessExtracted.os_boot_access_os_ba_valid_id_p_typed := rfl

theorem bridge_os_boot_access_os_ba_valid_ctr_p :
    OsWholeSystemExtracted.os_boot_access_os_ba_valid_ctr_p_typed = OsBootAccessExtracted.os_boot_access_os_ba_valid_ctr_p_typed := rfl

theorem bridge_os_boot_access_os_ba_tier_bit :
    OsWholeSystemExtracted.os_boot_access_os_ba_tier_bit_typed = OsBootAccessExtracted.os_boot_access_os_ba_tier_bit_typed := rfl

theorem bridge_os_boot_access_os_ba_release_admit_core :
    OsWholeSystemExtracted.os_boot_access_os_ba_release_admit_core_typed = OsBootAccessExtracted.os_boot_access_os_ba_release_admit_core_typed := rfl

theorem bridge_os_boot_access_os_ba_update_admit_core :
    OsWholeSystemExtracted.os_boot_access_os_ba_update_admit_core_typed = OsBootAccessExtracted.os_boot_access_os_ba_update_admit_core_typed := rfl

theorem bridge_os_boot_access_os_ba_tier_in_mask :
    OsWholeSystemExtracted.os_boot_access_os_ba_tier_in_mask_typed = OsBootAccessExtracted.os_boot_access_os_ba_tier_in_mask_typed := rfl

theorem bridge_os_boot_access_os_ba_arch_ok :
    OsWholeSystemExtracted.os_boot_access_os_ba_arch_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_arch_ok_typed := rfl

theorem bridge_os_boot_access_os_ba_image_ok :
    OsWholeSystemExtracted.os_boot_access_os_ba_image_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_image_ok_typed := rfl

theorem bridge_os_boot_access_os_ba_launch_dom_ok :
    OsWholeSystemExtracted.os_boot_access_os_ba_launch_dom_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_launch_dom_ok_typed := rfl

theorem bridge_os_boot_access_os_ba_launch_sem_ok :
    OsWholeSystemExtracted.os_boot_access_os_ba_launch_sem_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_launch_sem_ok_typed := rfl

theorem bridge_os_boot_access_os_ba_launch_ok :
    OsWholeSystemExtracted.os_boot_access_os_ba_launch_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_launch_ok_typed := rfl

theorem bridge_os_boot_access_os_ba_ks_use_ok :
    OsWholeSystemExtracted.os_boot_access_os_ba_ks_use_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_ks_use_ok_typed := rfl

-- ===========================================================================
-- 3. Bitwise helpers: masks as Nat &&&, subset transitivity, the packed provenance unpack
-- ===========================================================================

theorem and_nat {a b : Int} (ha0 : 0 <= a) (ha1 : a <= 4503599627370495) (hb0 : 0 <= b) (hb1 : b <= 4503599627370495) :
    aFxAndInt a b = Int.ofNat (a.toNat &&& b.toNat) :=
  OsAccessSafety.aFxAndInt_small_eq ha0 (by unfold aFxHalf; omega) hb0 (by unfold aFxHalf; omega)

theorem and_bounds {a b : Int} (ha0 : 0 <= a) (ha1 : a <= 4503599627370495) (hb0 : 0 <= b) (hb1 : b <= 4503599627370495) :
    0 <= aFxAndInt a b /\ aFxAndInt a b <= a /\ aFxAndInt a b <= b := by
  rw [and_nat ha0 ha1 hb0 hb1, Int.ofNat_eq_natCast]
  have l1 : (a.toNat &&& b.toNat) <= a.toNat := Nat.and_le_left
  have l2 : (a.toNat &&& b.toNat) <= b.toNat := Nat.and_le_right
  omega

theorem and_toNat {a b : Int} (ha0 : 0 <= a) (ha1 : a <= 4503599627370495) (hb0 : 0 <= b) (hb1 : b <= 4503599627370495) :
    (aFxAndInt a b).toNat = a.toNat &&& b.toNat := by
  rw [and_nat ha0 ha1 hb0 hb1]
  rfl

theorem sub_nat {c k : Int} (hc0 : 0 <= c) (hc1 : c <= 4503599627370495) (hk0 : 0 <= k) (hk1 : k <= 4503599627370495)
    (h : aFxAndInt c k = c) : c.toNat &&& k.toNat = c.toNat := by
  rw [and_nat hc0 hc1 hk0 hk1, Int.ofNat_eq_natCast] at h
  omega

theorem nat_sub {c k : Int} (hc0 : 0 <= c) (hc1 : c <= 4503599627370495) (hk0 : 0 <= k) (hk1 : k <= 4503599627370495)
    (h : c.toNat &&& k.toNat = c.toNat) : aFxAndInt c k = c := by
  rw [and_nat hc0 hc1 hk0 hk1, h, Int.ofNat_eq_natCast]
  omega

-- Mask subset is transitive (core Nat &&& on the toNat images).
theorem mask_subset_trans {c p k : Int} (hc0 : 0 <= c) (hc1 : c <= 4503599627370495) (hp0 : 0 <= p)
    (hp1 : p <= 4503599627370495) (hk0 : 0 <= k) (hk1 : k <= 4503599627370495)
    (h1 : aFxAndInt c p = c) (h2 : aFxAndInt p k = p) : aFxAndInt c k = c := by
  have n1 := sub_nat hc0 hc1 hp0 hp1 h1
  have n2 := sub_nat hp0 hp1 hk0 hk1 h2
  apply nat_sub hc0 hc1 hk0 hk1
  rw [<- n1, Nat.and_assoc, n2]

theorem sup_nat {x s : Int} (hx0 : 0 <= x) (hx1 : x <= 4503599627370495) (hs0 : 0 <= s) (hs1 : s <= 4503599627370495)
    (h : aFxAndInt x s = s) : x.toNat &&& s.toNat = s.toNat := by
  rw [and_nat hx0 hx1 hs0 hs1, Int.ofNat_eq_natCast] at h
  omega

theorem nat_sup {x s : Int} (hx0 : 0 <= x) (hx1 : x <= 4503599627370495) (hs0 : 0 <= s) (hs1 : s <= 4503599627370495)
    (h : x.toNat &&& s.toNat = s.toNat) : aFxAndInt x s = s := by
  rw [and_nat hx0 hx1 hs0 hs1, h, Int.ofNat_eq_natCast]
  omega

-- A subset of an intersection is a subset of each side.
theorem mask_subset_of_and {a b s : Int} (ha0 : 0 <= a) (ha1 : a <= 4503599627370495) (hb0 : 0 <= b)
    (hb1 : b <= 4503599627370495) (hs0 : 0 <= s) (hs1 : s <= 4503599627370495)
    (h : aFxAndInt (aFxAndInt a b) s = s) : aFxAndInt a s = s /\ aFxAndInt b s = s := by
  have ab := and_bounds ha0 ha1 hb0 hb1
  have hn0 := sup_nat ab.1 (by omega) hs0 hs1 h
  rw [and_toNat ha0 ha1 hb0 hb1] at hn0
  apply And.intro
  . apply nat_sup ha0 ha1 hs0 hs1
    rw [<- hn0, <- Nat.and_assoc, <- Nat.and_assoc, Nat.and_self]
  . apply nat_sup hb0 hb1 hs0 hs1
    rw [<- hn0, <- Nat.and_assoc, Nat.and_comm b.toNat (a.toNat &&& b.toNat), Nat.and_assoc a.toNat, Nat.and_self]

-- A nonzero subset of m cannot lie inside a mask disjoint from m.
theorem mask_disjoint {s m d : Int} (hs0 : 0 <= s) (hs1 : s <= 4503599627370495) (hm0 : 0 <= m)
    (hm1 : m <= 4503599627370495) (hd0 : 0 <= d) (hd1 : d <= 4503599627370495)
    (h1 : aFxAndInt s m = s) (h2 : aFxAndInt s d = s) (h3 : aFxAndInt m d = 0) : s = 0 := by
  have n1 := sub_nat hs0 hs1 hm0 hm1 h1
  have n2 := sub_nat hs0 hs1 hd0 hd1 h2
  have n3 : m.toNat &&& d.toNat = 0 := by
    rw [and_nat hm0 hm1 hd0 hd1, Int.ofNat_eq_natCast] at h3
    omega
  have : s.toNat = 0 := by
    rw [<- n2, <- n1, Nat.and_assoc, n3, Nat.and_zero]
  omega

theorem shr4 {p : Int} (h0 : 0 <= p) (h1 : p <= 4503599627370495) : aFxShrInt p 4 = p / 16 := by
  have hpf : inFix61 p := fix_of (by omega) (by omega)
  have hq : inFix61 (p / 16) := fix_of (by omega) (by omega)
  have e : (Int.emod (aFxWrap 4) 64).toNat = 4 := by decide
  unfold aFxShrInt
  simp only [wrap hpf, e]
  rw [Int.fdiv_eq_ediv]
  have d : ((2 : Int) ^ (4 : Nat)) = 16 := by decide
  rw [d]
  simp only [show (0 : Int) <= 16 from by decide, true_or, ite_true, Int.sub_zero]
  exact wrap hq

theorem shr8 {p : Int} (h0 : 0 <= p) (h1 : p <= 4503599627370495) : aFxShrInt p 8 = p / 256 := by
  have hpf : inFix61 p := fix_of (by omega) (by omega)
  have hq : inFix61 (p / 256) := fix_of (by omega) (by omega)
  have e : (Int.emod (aFxWrap 8) 64).toNat = 8 := by decide
  unfold aFxShrInt
  simp only [wrap hpf, e]
  rw [Int.fdiv_eq_ediv]
  have d : ((2 : Int) ^ (8 : Nat)) = 256 := by decide
  rw [d]
  simp only [show (0 : Int) <= 256 from by decide, true_or, ite_true, Int.sub_zero]
  exact wrap hq

theorem and15_eq {p : Int} (hp0 : 0 <= p) (hp1 : p <= 4503599627370495) : aFxAndInt p 15 = p % 16 := by
  rw [and_nat hp0 hp1 (by decide) (by decide)]
  have e : (15 : Int).toNat = 2 ^ 4 - 1 := by decide
  rw [e, Nat.and_two_pow_sub_one_eq_mod, Int.ofNat_eq_natCast]
  omega

-- wc_unpack_eq: the packed provenance fields read by the composed roots are the A15c unpack functions.
theorem wc_unpack_eq {p : Int} (hp0 : 0 <= p) (hp1 : p < 16384) :
    aFxAndInt p 15 = OsAccessSafety.unpackHwm p /\
    aFxAndInt (aFxShrInt p 4) 15 = OsAccessSafety.unpackFhwm p /\
    aFxShrInt p 8 = OsAccessSafety.unpackSinks p := by
  unfold OsAccessSafety.unpackHwm OsAccessSafety.unpackFhwm OsAccessSafety.unpackSinks
  refine And.intro (and15_eq hp0 (by omega)) (And.intro ?_ (shr8 hp0 (by omega)))
  rw [shr4 hp0 (by omega)]
  exact and15_eq (by omega) (by omega)

-- Superset transitivity: k inside x and j inside k put j inside x.
theorem sup_trans {x k j : Int} (hx0 : 0 <= x) (hx1 : x <= 4503599627370495) (hk0 : 0 <= k)
    (hk1 : k <= 4503599627370495) (hj0 : 0 <= j) (hj1 : j <= 4503599627370495)
    (h1 : aFxAndInt x k = k) (h2 : aFxAndInt k j = j) : aFxAndInt x j = j := by
  have n1 := sup_nat hx0 hx1 hk0 hk1 h1
  have n2 := sup_nat hk0 hk1 hj0 hj1 h2
  apply nat_sup hx0 hx1 hj0 hj1
  rw [<- n2, <- Nat.and_assoc, n1]

-- A mask disjoint from M is disjoint from every subset b of M.
theorem mask_zero_sub {h b m : Int} (hh0 : 0 <= h) (hh1 : h <= 4503599627370495) (hb0 : 0 <= b)
    (hb1 : b <= 4503599627370495) (hm0 : 0 <= m) (hm1 : m <= 4503599627370495)
    (h1 : aFxAndInt h m = 0) (h2 : aFxAndInt b m = b) : aFxAndInt h b = 0 := by
  have n2 := sub_nat hb0 hb1 hm0 hm1 h2
  have n1 : h.toNat &&& m.toNat = 0 := by
    rw [and_nat hh0 hh1 hm0 hm1, Int.ofNat_eq_natCast] at h1
    omega
  rw [and_nat hh0 hh1 hb0 hb1, Int.ofNat_eq_natCast]
  have : h.toNat &&& b.toNat = 0 := by
    rw [<- n2, Nat.and_comm b.toNat, <- Nat.and_assoc, n1, Nat.zero_and]
  omega

theorem and_comm_int (a b : Int) : aFxAndInt a b = aFxAndInt b a := by
  unfold aFxAndInt
  rw [Nat.and_comm]

-- ===========================================================================
-- 4. Elimination lemmas: the path ladder, the provenance merge, AlienFS egress and Root 2
-- ===========================================================================

theorem path_sink_mid {path : Int} (h2 : 2 <= path) (h5 : path <= 5) :
    (path = 2 /\ os_whole_access_os_wc_path_sink_typed path = 4) \/
    (path = 3 /\ os_whole_access_os_wc_path_sink_typed path = 16) \/
    (path = 4 /\ os_whole_access_os_wc_path_sink_typed path = 32) \/
    (path = 5 /\ os_whole_access_os_wc_path_sink_typed path = 8) := by
  have c : path = 2 \/ path = 3 \/ path = 4 \/ path = 5 := by omega
  cases c with
  | inl e => subst e; exact Or.inl (And.intro rfl (by decide))
  | inr c => cases c with
    | inl e => subst e; exact Or.inr (Or.inl (And.intro rfl (by decide)))
    | inr c => cases c with
      | inl e => subst e; exact Or.inr (Or.inr (Or.inl (And.intro rfl (by decide))))
      | inr e => subst e; exact Or.inr (Or.inr (Or.inr (And.intro rfl (by decide))))

-- The provenance merge (AlienFS Root 9) when it does not return -1: valid inputs and the exact unpacked fields.
theorem post_facts {cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner : Int}
    (h1 : inFix61 cur_hwm) (h2 : inFix61 cur_fhwm) (h3 : inFix61 cur_sinks) (h4 : inFix61 conf_cls)
    (h5 : inFix61 obj_foreign) (h6 : inFix61 os) (h7 : inFix61 caller_dom) (h8 : inFix61 obj_owner)
    (hp : 0 <= OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner) :
    0 <= cur_hwm /\ cur_hwm <= 4 /\ 0 <= cur_fhwm /\ cur_fhwm <= 4 /\ 0 <= cur_sinks /\ cur_sinks <= 63 /\
    0 <= conf_cls /\ conf_cls <= 4 /\ 0 <= obj_foreign /\ obj_foreign <= 1 /\ 0 <= os /\ os <= 63 /\
    1 <= caller_dom /\ caller_dom <= 4503599627370495 /\ 1 <= obj_owner /\ obj_owner <= 4503599627370495 /\
    OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner < 16384 /\
    (let p := OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner
     OsAccessSafety.unpackHwm p >= cur_hwm /\ OsAccessSafety.unpackHwm p >= conf_cls /\
     (OsAccessSafety.unpackHwm p = cur_hwm \/ OsAccessSafety.unpackHwm p = conf_cls) /\
     OsAccessSafety.unpackFhwm p >= cur_fhwm /\
     ((conf_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ obj_foreign = 1)) -> OsAccessSafety.unpackFhwm p >= conf_cls) /\
     (OsAccessSafety.unpackFhwm p = cur_fhwm \/ OsAccessSafety.unpackFhwm p = conf_cls \/ OsAccessSafety.unpackFhwm p = 0) /\
     (conf_cls < 2 -> OsAccessSafety.unpackFhwm p = cur_fhwm) /\
     OsAccessSafety.unpackSinks p = aFxAndInt cur_sinks os) := by
  have ex := OsAccessSafety.A15a_hwm_next_exact cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner
    h1 h2 h3 h4 h5 h6 h7 h8
  have hv : 0 <= cur_hwm /\ cur_hwm <= 4 /\ 0 <= cur_fhwm /\ cur_fhwm <= 4 /\
     0 <= cur_sinks /\ cur_sinks <= 63 /\ 0 <= conf_cls /\ conf_cls <= 4 /\
     0 <= obj_foreign /\ obj_foreign <= 1 /\ 0 <= os /\ os <= 63 /\
     1 <= caller_dom /\ caller_dom <= OsAccessSafety.ACC_MAX_ID /\ 1 <= obj_owner /\ obj_owner <= OsAccessSafety.ACC_MAX_ID := by
    apply Classical.byContradiction
    intro hn
    have e := ex.2 hn
    omega
  have q := OsAccessSafety.A15c_hwm_next_unpack_exact cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner
    h1 h2 h3 h4 h5 h6 h7 h8 hv
  have e1 := ex.1 hv
  dsimp only at q e1
  have ns := and_bounds (a := cur_sinks) (b := os) (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
    (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega) (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
    (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
  unfold OsAccessSafety.ACC_MAX_ID at hv
  refine And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1 (And.intro hv.2.2.2.1 (And.intro hv.2.2.2.2.1
    (And.intro hv.2.2.2.2.2.1 (And.intro hv.2.2.2.2.2.2.1 (And.intro hv.2.2.2.2.2.2.2.1 (And.intro hv.2.2.2.2.2.2.2.2.1
    (And.intro hv.2.2.2.2.2.2.2.2.2.1 (And.intro hv.2.2.2.2.2.2.2.2.2.2.1 (And.intro hv.2.2.2.2.2.2.2.2.2.2.2.1
    (And.intro hv.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (And.intro hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_)))))))))))))))
  refine And.intro ?_ ?_
  . rw [e1]
    split <;> split <;> split <;> omega
  . dsimp only
    rw [q.1, q.2.1, q.2.2]
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ rfl))))))
    . split <;> omega
    . split <;> omega
    . split <;> omega
    . split <;> split <;> omega
    . intro hc
      split <;> split <;> omega
    . split <;> split <;> omega
    . intro hc
      split <;> split <;> omega

theorem w0 : aFxWrap 0 = 0 := rfl
theorem w1 : aFxWrap 1 = 1 := rfl
theorem w2 : aFxWrap 2 = 2 := rfl
theorem w3 : aFxWrap 3 = 3 := rfl
theorem w4 : aFxWrap 4 = 4 := rfl
theorem w5 : aFxWrap 5 = 5 := rfl
theorem w8 : aFxWrap 8 = 8 := rfl
theorem w16 : aFxWrap 16 = 16 := rfl
theorem w63 : aFxWrap 63 = 63 := rfl
theorem w16384 : aFxWrap 16384 = 16384 := rfl

-- The merged provenance is always a fixnum (-1 or a packed value below 16384).
theorem hwm_next_fix (cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner : Int)
    (h1 : inFix61 cur_hwm) (h2 : inFix61 cur_fhwm) (h3 : inFix61 cur_sinks) (h4 : inFix61 conf_cls)
    (h5 : inFix61 obj_foreign) (h6 : inFix61 os) (h7 : inFix61 caller_dom) (h8 : inFix61 obj_owner) :
    inFix61 (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner) := by
  by_cases hp : 0 <= OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner
  . have q := post_facts h1 h2 h3 h4 h5 h6 h7 h8 hp
    exact fix_of (by omega) (by omega)
  . have ex := OsAccessSafety.A15a_hwm_next_exact cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign os caller_dom obj_owner
      h1 h2 h3 h4 h5 h6 h7 h8
    by_cases hv : 0 <= cur_hwm /\ cur_hwm <= 4 /\ 0 <= cur_fhwm /\ cur_fhwm <= 4 /\
       0 <= cur_sinks /\ cur_sinks <= 63 /\ 0 <= conf_cls /\ conf_cls <= 4 /\
       0 <= obj_foreign /\ obj_foreign <= 1 /\ 0 <= os /\ os <= 63 /\
       1 <= caller_dom /\ caller_dom <= OsAccessSafety.ACC_MAX_ID /\ 1 <= obj_owner /\ obj_owner <= OsAccessSafety.ACC_MAX_ID
    . have e := ex.1 hv
      dsimp only at e
      have ns := and_bounds (a := cur_sinks) (b := os) (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
        (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega) (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
        (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
      rw [e]
      apply fix_of <;> (split <;> split <;> split <;> omega)
    . rw [ex.2 hv]
      exact fix_of (by decide) (by decide)

-- The path ladder always returns a fixnum.
theorem path_sink_fix (path : Int) (h : inFix61 path) : inFix61 (os_whole_access_os_wc_path_sink_typed path) := by
  unfold os_whole_access_os_wc_path_sink_typed
  apply fix_of <;> (split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> decide)

-- The packed provenance of Root 2 and Root 3 (the merge applied to the read wrapper's effective object sinks).
def post (cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner : Int) : Int :=
  OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks)
    caller_dom obj_owner

-- AlienFS egress (Root 11) unpacked to its sink-gate facts.
theorem egress_elim
    {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep
     cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms lease_exp : Int}
    (h13 : inFix61 cap_sinks) (h14 : inFix61 dom_hwm) (h15 : inFix61 dom_fhwm) (h16 : inFix61 dom_sinks_ceil)
    (h17 : inFix61 req_sink)
    (h : OsAccessExtracted.os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm
      dom_sinks_ceil req_sink now_ms lease_exp = true) :
    OsAccessSafety.singleBit6 req_sink /\
    0 <= cap_sinks /\ cap_sinks <= 63 /\ 0 <= dom_sinks_ceil /\ dom_sinks_ceil <= 63 /\
    0 <= dom_hwm /\ dom_hwm <= 4 /\ 0 <= dom_fhwm /\ dom_fhwm <= 4 /\
    aFxAndInt cap_sinks req_sink = req_sink /\ aFxAndInt dom_sinks_ceil req_sink = req_sink /\
    ((dom_hwm >= 3 \/ dom_fhwm >= 2) -> req_sink <= 2) /\
    (dom_hwm = 2 -> req_sink <= 8) := by
  unfold OsAccessExtracted.os_acc_egress_allowed_core_typed at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact OsAccessSafety.sink_gate_ok_elim h13 h14 h15 h16 h17 h

-- Root 2 unpacked: guards, the AlienFS read (Root 13 with READ), the merge range and AlienFS egress on the
-- post-read provenance, plus AlienNet's provenance rule at sinks 8 and 16.
theorem transfer_elim
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease)
    (h : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = true) :
    2 <= path /\ path <= 5 /\ 0 <= conf_cls /\ conf_cls <= 3 /\ 0 <= r_sinks /\ r_sinks <= 63 /\
    0 <= obj_sinks /\ obj_sinks <= 63 /\
    OsAccessExtracted.os_acc_entry_visible_core_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops 1 r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease = true /\
    0 <= (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) /\ (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) < 16384 /\
    OsAccessExtracted.os_acc_egress_allowed_core_typed e_active e_anc_alive e_boot live_boot e_owner caller_dom e_gen caller_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks (aFxAndInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 15) (aFxAndInt (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 4) 15) (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 8) (os_whole_access_os_wc_path_sink_typed path) now_ms e_lease = true /\
    ((os_whole_access_os_wc_path_sink_typed path = 8 \/ os_whole_access_os_wc_path_sink_typed path = 16) ->
      OsNetAccessExtracted.os_net_access_os_net_prov_ok_typed (aFxAndInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 15) (aFxAndInt (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 4) 15)
        (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 8) (os_whole_access_os_wc_path_sink_typed path) = true) := by
  have hpf := hwm_next_fix cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner
    h_cur_hwm h_cur_fhwm h_cur_sinks h_conf_cls h_obj_foreign (and_fix obj_sinks r_sinks) h_caller_dom h_obj_owner
  have hsf := path_sink_fix path h_path
  unfold os_whole_access_os_wc_flow_transfer_ok_typed at h
  rw [bridge_os_access_os_acc_hwm_next, bridge_os_access_os_acc_entry_visible_core,
      bridge_os_access_os_acc_egress_allowed_core, bridge_os_net_access_os_net_prov_ok] at h
  dsimp only at h
  simp only [wrap h_path, wrap h_conf_cls, wrap h_r_sinks, wrap h_obj_sinks, wrap hpf, wrap hsf,
    w0, w2, w3, w5, w8, w16, w63, w16384] at h
  have a1 := dite_peel h
  have a2 := dite_peel a1.2
  have a3 := dite_peel a2.2
  have a4 := dite_peel a3.2
  have a5 := dite_peel a4.2
  have a6 := dite_peel a5.2
  have a7 := dite_peel a6.2
  have a8 := dite_peel a7.2
  have a9 := dite_peel a8.2
  have a10 := dite_peel a9.2
  have a11 := dite_peel a10.2
  have a12 := dite_peel a11.2
  refine And.intro a1.1 (And.intro a2.1 (And.intro a3.1 (And.intro a4.1 (And.intro a5.1 (And.intro a6.1
    (And.intro a7.1 (And.intro a8.1 (And.intro a9.1 (And.intro a10.1 (And.intro a11.1 (And.intro a12.1 ?_)))))))))))
  intro hs
  have l := a12.2
  by_cases c : (!(decide (os_whole_access_os_wc_path_sink_typed path = 8) ||
      decide (os_whole_access_os_wc_path_sink_typed path = 16))) = true
  . simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at c
    cases hs with
    | inl e => exact absurd e c.1
    | inr e => exact absurd e c.2
  . simp only [c] at l
    exact l

-- The semantic facts of an admitting Root 2: the sink of the path, every mask that must carry it, and the
-- post-read provenance bounds AlienFS egress imposes.
theorem transfer_facts
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease)
    (h : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = true) :
    2 <= path /\ path <= 5 /\ 0 <= conf_cls /\ conf_cls <= 3 /\
    0 <= r_sinks /\ r_sinks <= 63 /\ 0 <= obj_sinks /\ obj_sinks <= 63 /\ 0 <= cur_sinks /\ cur_sinks <= 63 /\
    0 <= cur_hwm /\ cur_hwm <= 4 /\ 0 <= cur_fhwm /\ cur_fhwm <= 4 /\ (obj_foreign = 0 \/ obj_foreign = 1) /\
    OsAccessExtracted.os_acc_entry_visible_core_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops 1 r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease = true /\
    ((path = 2 /\ os_whole_access_os_wc_path_sink_typed path = 4) \/ (path = 3 /\ os_whole_access_os_wc_path_sink_typed path = 16) \/ (path = 4 /\ os_whole_access_os_wc_path_sink_typed path = 32) \/ (path = 5 /\ os_whole_access_os_wc_path_sink_typed path = 8)) /\
    aFxAndInt e_sinks (os_whole_access_os_wc_path_sink_typed path) = os_whole_access_os_wc_path_sink_typed path /\
    aFxAndInt (aFxAndInt cur_sinks (aFxAndInt obj_sinks r_sinks)) (os_whole_access_os_wc_path_sink_typed path) = os_whole_access_os_wc_path_sink_typed path /\
    OsAccessSafety.unpackHwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) < 3 /\ OsAccessSafety.unpackFhwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) < 2 /\ (OsAccessSafety.unpackHwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) = 2 -> os_whole_access_os_wc_path_sink_typed path <= 8) /\
    OsAccessSafety.unpackHwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) >= cur_hwm /\ OsAccessSafety.unpackHwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) >= conf_cls /\ OsAccessSafety.unpackFhwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) >= cur_fhwm /\
    ((conf_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ obj_foreign = 1)) -> OsAccessSafety.unpackFhwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) >= conf_cls) := by
  have te := transfer_elim path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
    h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease h
  unfold post at te
  have hpm := post_facts h_cur_hwm h_cur_fhwm h_cur_sinks h_conf_cls h_obj_foreign (and_fix obj_sinks r_sinks)
    h_caller_dom h_obj_owner te.2.2.2.2.2.2.2.2.2.1
  have un := wc_unpack_eq te.2.2.2.2.2.2.2.2.2.1 te.2.2.2.2.2.2.2.2.2.2.1
  have eg := te.2.2.2.2.2.2.2.2.2.2.2.1
  rw [un.1, un.2.1, un.2.2] at eg
  have pr := hpm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at pr
  have fa : inFix61 (OsAccessSafety.unpackHwm (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks
      conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner)) := by
    unfold OsAccessSafety.unpackHwm; exact fix_of (by omega) (by omega)
  have fb : inFix61 (OsAccessSafety.unpackFhwm (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks
      conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner)) := by
    unfold OsAccessSafety.unpackFhwm; exact fix_of (by omega) (by omega)
  have fc : inFix61 (OsAccessSafety.unpackSinks (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks
      conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner)) := by
    unfold OsAccessSafety.unpackSinks; exact fix_of (by omega) (by omega)
  have ge := egress_elim h_e_sinks fa fb fc (path_sink_fix path h_path) eg
  have pm := path_sink_mid te.1 te.2.1
  rw [pr.2.2.2.2.2.2.2] at ge
  unfold post
  refine And.intro te.1 (And.intro te.2.1 (And.intro te.2.2.1 (And.intro te.2.2.2.1 (And.intro te.2.2.2.2.1
    (And.intro te.2.2.2.2.2.1 (And.intro te.2.2.2.2.2.2.1 (And.intro te.2.2.2.2.2.2.2.1 (And.intro hpm.2.2.2.2.1
    (And.intro hpm.2.2.2.2.2.1 (And.intro hpm.1 (And.intro hpm.2.1 (And.intro hpm.2.2.1 (And.intro hpm.2.2.2.1
    (And.intro (by omega) (And.intro te.2.2.2.2.2.2.2.2.1 (And.intro pm (And.intro ge.2.2.2.2.2.2.2.2.2.1
    (And.intro ge.2.2.2.2.2.2.2.2.2.2.1 ?_))))))))))))))))))
  have g1 := ge.2.2.2.2.2.2.2.2.2.2.2.1
  have g2 := ge.2.2.2.2.2.2.2.2.2.2.2.2
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro pr.1 (And.intro pr.2.1 (And.intro pr.2.2.2.1 pr.2.2.2.2.1)))))
  . apply Classical.byContradiction; intro hn; have := g1 (Or.inl (by omega)); omega
  . apply Classical.byContradiction; intro hn; have := g1 (Or.inr (by omega)); omega
  . exact g2

-- ===========================================================================
-- 5. W1: data-flow confinement
-- ===========================================================================

theorem W1a_sensitive_render_only
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease)
    (hc : conf_cls = 3) (hp2 : 2 <= path) (hp5 : path <= 5) :
    os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = false := by
  cases hr : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease with
  | false => rfl
  | true =>
    exfalso
    have q := transfer_facts path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
      h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
    omega

theorem W1b_private_never_off_device
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease) :
    (conf_cls = 2 -> (path = 3 \/ path = 4) ->
      os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = false) /\
    (conf_cls = 2 -> (Not (caller_dom = obj_owner) \/ obj_foreign = 1) -> (path = 2 \/ path = 5) ->
      os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = false) := by
  apply And.intro
  . intro hc hp
    cases hr : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease with
    | false => rfl
    | true =>
      exfalso
      have q := transfer_facts path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
        h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
      omega
  . intro hc hf hp
    cases hr : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease with
    | false => rfl
    | true =>
      exfalso
      have q := transfer_facts path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
        h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
      have q2 := q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (And.intro (by omega) hf)
      omega

theorem W1c_sink_mask_monotone
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease)
    (h : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = true) :
    ((os_whole_access_os_wc_path_sink_typed path) = 4 \/ (os_whole_access_os_wc_path_sink_typed path) = 8 \/ (os_whole_access_os_wc_path_sink_typed path) = 16 \/ (os_whole_access_os_wc_path_sink_typed path) = 32) /\
    aFxAndInt obj_sinks (os_whole_access_os_wc_path_sink_typed path) = (os_whole_access_os_wc_path_sink_typed path) /\ aFxAndInt r_sinks (os_whole_access_os_wc_path_sink_typed path) = (os_whole_access_os_wc_path_sink_typed path) /\
    aFxAndInt cur_sinks (os_whole_access_os_wc_path_sink_typed path) = (os_whole_access_os_wc_path_sink_typed path) /\ aFxAndInt e_sinks (os_whole_access_os_wc_path_sink_typed path) = (os_whole_access_os_wc_path_sink_typed path) /\ conf_cls <= 3 /\
    OsAccessExtracted.os_acc_entry_visible_core_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops 1 r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease = true /\
    (((os_whole_access_os_wc_path_sink_typed path) = 16 \/ (os_whole_access_os_wc_path_sink_typed path) = 32) -> cur_hwm <= 1 /\ conf_cls <= 1 /\ OsAccessSafety.unpackFhwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) <= 1) /\
    (((os_whole_access_os_wc_path_sink_typed path) = 4 \/ (os_whole_access_os_wc_path_sink_typed path) = 8) -> cur_hwm <= 2 /\ conf_cls <= 2 /\ OsAccessSafety.unpackFhwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) <= 1) := by
  have q := transfer_facts path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
      h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease h
  have ob := and_bounds (a := obj_sinks) (b := r_sinks) (by omega) (by omega) (by omega) (by omega)
  have m1 := mask_subset_of_and (a := cur_sinks) (b := aFxAndInt obj_sinks r_sinks) (s := (os_whole_access_os_wc_path_sink_typed path))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m2 := mask_subset_of_and (a := obj_sinks) (b := r_sinks) (s := (os_whole_access_os_wc_path_sink_typed path))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) m1.2
  refine And.intro (by omega) (And.intro m2.1 (And.intro m2.2 (And.intro m1.1 (And.intro q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (And.intro q.2.2.2.1 (And.intro q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro ?_ ?_)))))))
  . intro hs
    exact And.intro (by omega) (And.intro (by omega) (by omega))
  . intro hs
    exact And.intro (by omega) (And.intro (by omega) (by omega))

-- Root 3 unpacked: guards, the AlienFS read, the merge range and the Desktop frame commit on the post-read triple.
theorem render_elim
    (r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot
    s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder
    frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease : Int)
    (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased) (h_r_anc_alive : inFix61 r_anc_alive)
    (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot) (h_r_owner : inFix61 r_owner) (h_caller_dom
    : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen : inFix61 caller_gen) (h_r_obj_ep : inFix61
    r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep : inFix61 r_slot_ep) (h_live_r_slot_ep :
    inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space) (h_target_space : inFix61 target_space) (h_r_obj_id
    : inFix61 r_obj_id) (h_target_obj_id : inFix61 target_obj_id) (h_r_grantor : inFix61 r_grantor)
    (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61 obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types
    : inFix61 r_types) (h_r_sinks : inFix61 r_sinks) (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61
    r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed : inFix61 sealed) (h_obj_owner : inFix61 obj_owner)
    (h_obj_type : inFix61 obj_type) (h_obj_sinks : inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok)
    (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61 r_lease) (h_obj_foreign : inFix61 obj_foreign)
    (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61 cur_fhwm) (h_cur_sinks : inFix61 cur_sinks)
    (h_s_active : inFix61 s_active) (h_s_tgt_dead : inFix61 s_tgt_dead) (h_s_anc_alive : inFix61 s_anc_alive)
    (h_s_boot : inFix61 s_boot) (h_live_ui_boot : inFix61 live_ui_boot) (h_s_owner : inFix61 s_owner)
    (h_s_gen : inFix61 s_gen) (h_s_tgt_ep : inFix61 s_tgt_ep) (h_live_s_tgt_ep : inFix61 live_s_tgt_ep)
    (h_s_slot_ep : inFix61 s_slot_ep) (h_live_s_slot_ep : inFix61 live_s_slot_ep) (h_s_cap_kind : inFix61
    s_cap_kind) (h_s_rights : inFix61 s_rights) (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder :
    inFix61 holder) (h_frame_seq : inFix61 frame_seq) (h_last_seq : inFix61 last_seq) (h_frame_bytes :
    inFix61 frame_bytes) (h_max_frame_bytes : inFix61 max_frame_bytes) (h_s_sinks : inFix61 s_sinks)
    (h_quarantined : inFix61 quarantined) (h_s_lease : inFix61 s_lease)
    (h : os_whole_access_os_wc_render_ok_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease = true) :
    0 <= conf_cls /\ conf_cls <= 3 /\ 0 <= r_sinks /\ r_sinks <= 63 /\ 0 <= obj_sinks /\ obj_sinks <= 63 /\
    OsAccessExtracted.os_acc_entry_visible_core_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops 1 r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease = true /\
    0 <= (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) /\ (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) < 16384 /\
    os_ui_access_os_ui_commit_allowed_core_typed s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner caller_dom s_gen caller_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks (aFxAndInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 15) (aFxAndInt (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 4) 15) (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 8) quarantined now_ms s_lease = true := by
  have hpf := hwm_next_fix cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner
    h_cur_hwm h_cur_fhwm h_cur_sinks h_conf_cls h_obj_foreign (and_fix obj_sinks r_sinks) h_caller_dom h_obj_owner
  unfold os_whole_access_os_wc_render_ok_typed at h
  rw [bridge_os_access_os_acc_hwm_next, bridge_os_access_os_acc_entry_visible_core] at h
  dsimp only at h
  rw [wrap h_conf_cls, wrap h_r_sinks, wrap h_obj_sinks, wrap hpf, w0, w3, w63, w16384] at h
  have a1 := dite_peel h
  have a2 := dite_peel a1.2
  have a3 := dite_peel a2.2
  have a4 := dite_peel a3.2
  have a5 := dite_peel a4.2
  have a6 := dite_peel a5.2
  have a7 := dite_peel a6.2
  have a8 := dite_peel a7.2
  have a9 := dite_peel a8.2
  exact And.intro a1.1 (And.intro a2.1 (And.intro a3.1 (And.intro a4.1 (And.intro a5.1 (And.intro a6.1
    (And.intro a7.1 (And.intro a8.1 (And.intro a9.1 a9.2))))))))

-- The Desktop frame commit (Desktop Root 6) needs SINK-UI-RENDER on the cap and the provenance ceiling.
theorem commit_sinks
    {cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep
     cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks
     dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp : Int}
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_kind : inFix61 cap_kind) (h_rights : inFix61 rights) (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder : inFix61 holder) (h_frame_seq : inFix61 frame_seq) (h_last_seq : inFix61 last_seq) (h_frame_bytes : inFix61 frame_bytes) (h_max_frame_bytes : inFix61 max_frame_bytes) (h_cap_sinks : inFix61 cap_sinks) (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks_ceil : inFix61 dom_sinks_ceil) (h_quarantined : inFix61 quarantined) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp)
    (h : os_ui_access_os_ui_commit_allowed_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq
      last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp = true) :
    aFxAndInt cap_sinks 2 = 2 /\ aFxAndInt dom_sinks_ceil 2 = 2 := by
  have hb : OsWholeSystemExtracted.os_ui_access_os_ui_commit_allowed_core_typed = OsUiAccessExtracted.os_ui_access_os_ui_commit_allowed_core_typed := rfl
  rw [hb] at h
  have u := OsUiAccessSafety.U2_commit_sound cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep cap_kind rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes cap_sinks dom_hwm dom_fhwm dom_sinks_ceil quarantined now_ms lease_exp h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_cap_kind h_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_cap_sinks h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_quarantined h_now_ms h_lease_exp h
  exact And.intro (by omega) (by omega)

theorem W1d_render_respects_sinks
    (r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot
    s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder
    frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease : Int)
    (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased) (h_r_anc_alive : inFix61 r_anc_alive)
    (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot) (h_r_owner : inFix61 r_owner) (h_caller_dom
    : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen : inFix61 caller_gen) (h_r_obj_ep : inFix61
    r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep : inFix61 r_slot_ep) (h_live_r_slot_ep :
    inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space) (h_target_space : inFix61 target_space) (h_r_obj_id
    : inFix61 r_obj_id) (h_target_obj_id : inFix61 target_obj_id) (h_r_grantor : inFix61 r_grantor)
    (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61 obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types
    : inFix61 r_types) (h_r_sinks : inFix61 r_sinks) (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61
    r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed : inFix61 sealed) (h_obj_owner : inFix61 obj_owner)
    (h_obj_type : inFix61 obj_type) (h_obj_sinks : inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok)
    (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61 r_lease) (h_obj_foreign : inFix61 obj_foreign)
    (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61 cur_fhwm) (h_cur_sinks : inFix61 cur_sinks)
    (h_s_active : inFix61 s_active) (h_s_tgt_dead : inFix61 s_tgt_dead) (h_s_anc_alive : inFix61 s_anc_alive)
    (h_s_boot : inFix61 s_boot) (h_live_ui_boot : inFix61 live_ui_boot) (h_s_owner : inFix61 s_owner)
    (h_s_gen : inFix61 s_gen) (h_s_tgt_ep : inFix61 s_tgt_ep) (h_live_s_tgt_ep : inFix61 live_s_tgt_ep)
    (h_s_slot_ep : inFix61 s_slot_ep) (h_live_s_slot_ep : inFix61 live_s_slot_ep) (h_s_cap_kind : inFix61
    s_cap_kind) (h_s_rights : inFix61 s_rights) (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder :
    inFix61 holder) (h_frame_seq : inFix61 frame_seq) (h_last_seq : inFix61 last_seq) (h_frame_bytes :
    inFix61 frame_bytes) (h_max_frame_bytes : inFix61 max_frame_bytes) (h_s_sinks : inFix61 s_sinks)
    (h_quarantined : inFix61 quarantined) (h_s_lease : inFix61 s_lease)
    (h : os_whole_access_os_wc_render_ok_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease = true) :
    OsAccessExtracted.os_acc_entry_visible_core_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops 1 r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease = true /\
    aFxAndInt obj_sinks 2 = 2 /\ aFxAndInt r_sinks 2 = 2 /\ aFxAndInt cur_sinks 2 = 2 /\ aFxAndInt s_sinks 2 = 2 /\
    conf_cls <= 3 /\
    os_ui_access_os_ui_commit_allowed_core_typed s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner caller_dom s_gen caller_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks (aFxAndInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 15) (aFxAndInt (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 4) 15) (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 8) quarantined now_ms s_lease = true := by
  have re := render_elim r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease
    h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_s_active h_s_tgt_dead h_s_anc_alive h_s_boot h_live_ui_boot h_s_owner h_s_gen h_s_tgt_ep h_live_s_tgt_ep h_s_slot_ep h_live_s_slot_ep h_s_cap_kind h_s_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_s_sinks h_quarantined h_s_lease h
  have shr_fix : forall a b : Int, inFix61 (aFxShrInt a b) := by
    intro a b
    have wrap_fix : forall n : Int, inFix61 (aFxWrap n) := by
      intro n
      unfold aFxWrap aFxModVal aFxHalf inFix61
      dsimp only
      have h1 : 0 <= Int.emod n 2305843009213693952 := Int.emod_nonneg _ (by decide)
      have h2 : Int.emod n 2305843009213693952 < 2305843009213693952 := Int.emod_lt_of_pos _ (by decide)
      split <;> omega
    exact wrap_fix _
  have cs := commit_sinks
    (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _) (by first | assumption | exact and_fix _ _ | exact shr_fix _ _)
    re.2.2.2.2.2.2.2.2.2
  have un := wc_unpack_eq re.2.2.2.2.2.2.2.1 re.2.2.2.2.2.2.2.2.1
  rw [un.2.2] at cs
  have pm := post_facts h_cur_hwm h_cur_fhwm h_cur_sinks h_conf_cls h_obj_foreign (and_fix obj_sinks r_sinks)
    h_caller_dom h_obj_owner re.2.2.2.2.2.2.2.1
  have pr := pm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at pr
  unfold post at cs
  rw [pr.2.2.2.2.2.2.2] at cs
  have ob := and_bounds (a := obj_sinks) (b := r_sinks) re.2.2.2.2.1 (by omega) re.2.2.1 (by omega)
  have m1 := mask_subset_of_and (a := cur_sinks) (b := aFxAndInt obj_sinks r_sinks) (s := 2)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) cs.2
  have m2 := mask_subset_of_and (a := obj_sinks) (b := r_sinks) (s := 2)
    re.2.2.2.2.1 (by omega) re.2.2.1 (by omega) (by decide) (by decide) m1.2
  exact And.intro re.2.2.2.2.2.2.1 (And.intro m2.1 (And.intro m2.2 (And.intro m1.1 (And.intro cs.1
    (And.intro re.2.1 re.2.2.2.2.2.2.2.2.2)))))

-- The receive merge (AlienFS Root 10) when it does not return -1: valid inputs and the unpacked bounds.
theorem recv_facts {rh rf rs sh sf ss sd rd : Int}
    (h1 : inFix61 rh) (h2 : inFix61 rf) (h3 : inFix61 rs) (h4 : inFix61 sh)
    (h5 : inFix61 sf) (h6 : inFix61 ss) (h7 : inFix61 sd) (h8 : inFix61 rd)
    (hq : 0 <= OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs sh sf ss sd rd) :
    OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs sh sf ss sd rd < 16384 /\
    OsAccessSafety.unpackFhwm (OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs sh sf ss sd rd) >= rf /\
    OsAccessSafety.unpackFhwm (OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs sh sf ss sd rd) >= sf /\
    ((Not (sd = rd) /\ sh >= 2) ->
      OsAccessSafety.unpackFhwm (OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs sh sf ss sd rd) >= sh) := by
  have ex := OsAccessSafety.A15b_hwm_recv_exact rh rf rs sh sf ss sd rd h1 h2 h3 h4 h5 h6 h7 h8
  have hv : 0 <= rh /\ rh <= 4 /\ 0 <= rf /\ rf <= 4 /\ 0 <= rs /\ rs <= 63 /\ 0 <= sh /\ sh <= 4 /\
      0 <= sf /\ sf <= 4 /\ 0 <= ss /\ ss <= 63 /\
      1 <= sd /\ sd <= OsAccessSafety.ACC_MAX_ID /\ 1 <= rd /\ rd <= OsAccessSafety.ACC_MAX_ID := by
    apply Classical.byContradiction
    intro hn
    have e := ex.2 hn
    omega
  have q := OsAccessSafety.A15d_hwm_recv_unpack_exact rh rf rs sh sf ss sd rd h1 h2 h3 h4 h5 h6 h7 h8 hv
  have e1 := ex.1 hv
  dsimp only at q e1
  have ns := and_bounds (a := rs) (b := ss) (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
    (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega) (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
    (by unfold OsAccessSafety.ACC_MAX_ID at hv; omega)
  rw [q.2.1]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [e1]
    split <;> split <;> split <;> split <;> omega
  . split <;> split <;> split <;> omega
  . split <;> split <;> split <;> omega
  . intro hc
    split <;> split <;> split <;> omega

theorem W1e_ipc_loopback_no_laundering
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease)
    (rh rf rs b : Int) (h_rh : inFix61 rh) (h_rf : inFix61 rf) (h_rs : inFix61 rs) (h_b : inFix61 b)
    (hb : Not (b = caller_dom))
    (htr : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = true) (hpath : path = 2 \/ path = 5) (hc : conf_cls = 2)
    (hq0 : 0 <= OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs (OsAccessSafety.unpackHwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner)) (OsAccessSafety.unpackFhwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner))
      (OsAccessSafety.unpackSinks (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner)) caller_dom b) :
    let q := OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs (OsAccessSafety.unpackHwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner)) (OsAccessSafety.unpackFhwm (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner))
      (OsAccessSafety.unpackSinks (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner)) caller_dom b
    (forall (ca aa cb lb co cd cg cgg coe loe cse lse cs rq nw le : Int), inFix61 cs -> inFix61 rq ->
      (rq = 4 \/ rq = 8 \/ rq = 16 \/ rq = 32) ->
      OsAccessExtracted.os_acc_egress_allowed_core_typed ca aa cb lb co cd cg cgg coe loe cse lse cs
        (OsAccessSafety.unpackHwm q) (OsAccessSafety.unpackFhwm q) (OsAccessSafety.unpackSinks q) rq nw le = false) /\
    (forall (cl fo osk own : Int), inFix61 cl -> inFix61 fo -> inFix61 osk -> inFix61 own ->
      0 <= OsAccessExtracted.os_acc_hwm_next_typed (OsAccessSafety.unpackHwm q) (OsAccessSafety.unpackFhwm q)
        (OsAccessSafety.unpackSinks q) cl fo osk b own ->
      OsAccessSafety.unpackFhwm (OsAccessExtracted.os_acc_hwm_next_typed (OsAccessSafety.unpackHwm q)
        (OsAccessSafety.unpackFhwm q) (OsAccessSafety.unpackSinks q) cl fo osk b own) >= 2) /\
    (forall (sh sf ss sd : Int), inFix61 sh -> inFix61 sf -> inFix61 ss -> inFix61 sd ->
      0 <= OsAccessExtracted.os_acc_hwm_recv_typed (OsAccessSafety.unpackHwm q) (OsAccessSafety.unpackFhwm q)
        (OsAccessSafety.unpackSinks q) sh sf ss sd b ->
      OsAccessSafety.unpackFhwm (OsAccessExtracted.os_acc_hwm_recv_typed (OsAccessSafety.unpackHwm q)
        (OsAccessSafety.unpackFhwm q) (OsAccessSafety.unpackSinks q) sh sf ss sd b) >= 2) := by
  have t := transfer_facts path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
    h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease htr
  have te := transfer_elim path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
    h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease htr
  unfold post at t te hq0 |-
  intro q
  have pfx : inFix61 (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign
      (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner) :=
    hwm_next_fix cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner
      h_cur_hwm h_cur_fhwm h_cur_sinks h_conf_cls h_obj_foreign (and_fix obj_sinks r_sinks) h_caller_dom h_obj_owner
  have fu : inFix61 (OsAccessSafety.unpackHwm (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks
      conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner)) := by
    unfold OsAccessSafety.unpackHwm; exact fix_of (by omega) (by omega)
  have ff : inFix61 (OsAccessSafety.unpackFhwm (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks
      conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner)) := by
    unfold OsAccessSafety.unpackFhwm; exact fix_of (by omega) (by omega)
  have fs : inFix61 (OsAccessSafety.unpackSinks (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks
      conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner)) := by
    unfold OsAccessSafety.unpackSinks; exact fix_of (by omega) (by omega)
  have rf0 := recv_facts h_rh h_rf h_rs fu ff fs h_caller_dom h_b hq0
  have qf : OsAccessSafety.unpackFhwm q >= 2 := by
    have r3 := rf0.2.2.2 (And.intro (fun e => hb e.symm) (by omega))
    show OsAccessSafety.unpackFhwm (OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs _ _ _ caller_dom b) >= 2
    omega
  have qr : 0 <= q /\ q < 16384 := And.intro hq0 rf0.1
  have q1 : inFix61 (OsAccessSafety.unpackHwm q) := by unfold OsAccessSafety.unpackHwm; exact fix_of (by omega) (by omega)
  have q2 : inFix61 (OsAccessSafety.unpackFhwm q) := by unfold OsAccessSafety.unpackFhwm; exact fix_of (by omega) (by omega)
  have q3 : inFix61 (OsAccessSafety.unpackSinks q) := by unfold OsAccessSafety.unpackSinks; exact fix_of (by omega) (by omega)
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro ca aa cb lb co cd cg cgg coe loe cse lse cs rq nw le hcs hrq hrqv
    cases he : OsAccessExtracted.os_acc_egress_allowed_core_typed ca aa cb lb co cd cg cgg coe loe cse lse cs
        (OsAccessSafety.unpackHwm q) (OsAccessSafety.unpackFhwm q) (OsAccessSafety.unpackSinks q) rq nw le with
    | false => rfl
    | true =>
      exfalso
      have g := egress_elim hcs q1 q2 q3 hrq he
      have := g.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr qf)
      omega
  . intro cl fo osk own hcl hfo hosk hown hp
    have pf := post_facts q1 q2 q3 hcl hfo hosk h_b hown hp
    have pr := pf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only at pr
    omega
  . intro sh sf ss sd hsh hsf hss hsd hp
    have rr := recv_facts q1 q2 q3 hsh hsf hss hsd h_b hp
    omega

-- Root 5's consent-binding helper unpacked to its equalities.
theorem bound_elim
    (caller_dom caller_gen target_space target_obj_id cap_grantor live_ui_boot cap_slot_id tk_state tk_boot
    tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot : Int)
    (h_caller_dom : inFix61 caller_dom) (h_caller_gen : inFix61 caller_gen) (h_target_space : inFix61
    target_space) (h_target_obj_id : inFix61 target_obj_id) (h_cap_grantor : inFix61 cap_grantor)
    (h_live_ui_boot : inFix61 live_ui_boot) (h_cap_slot_id : inFix61 cap_slot_id) (h_tk_state : inFix61
    tk_state) (h_tk_boot : inFix61 tk_boot) (h_tk_req_dom : inFix61 tk_req_dom) (h_tk_req_gen : inFix61
    tk_req_gen) (h_tk_owner_dom : inFix61 tk_owner_dom) (h_tk_child_ref : inFix61 tk_child_ref) (h_oc_space :
    inFix61 oc_space) (h_oc_obj_id : inFix61 oc_obj_id) (h_oc_minted_slot : inFix61 oc_minted_slot)
    (h : os_whole_access_os_wc_consent_bound_p_typed caller_dom caller_gen target_space target_obj_id cap_grantor live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot = true) :
    tk_state = 1 /\ tk_boot = live_ui_boot /\ tk_req_dom = caller_dom /\ tk_req_gen = caller_gen /\
    tk_owner_dom = cap_grantor /\ tk_child_ref = cap_slot_id /\ oc_space = target_space /\
    oc_obj_id = target_obj_id /\ oc_minted_slot = cap_slot_id /\
    1 <= live_ui_boot /\ live_ui_boot <= 4503599627370495 /\ 1 <= cap_slot_id /\ cap_slot_id <= 4503599627370495 /\
    1 <= tk_boot /\ tk_boot <= 4503599627370495 /\ 1 <= tk_req_dom /\ tk_req_dom <= 4503599627370495 /\
    1 <= tk_req_gen /\ tk_req_gen <= 4503599627370495 /\ 1 <= tk_owner_dom /\ tk_owner_dom <= 4503599627370495 /\
    1 <= tk_child_ref /\ tk_child_ref <= 4503599627370495 /\ 1 <= oc_space /\ oc_space <= 4503599627370495 /\
    1 <= oc_obj_id /\ oc_obj_id <= 4503599627370495 /\ 1 <= oc_minted_slot /\ oc_minted_slot <= 4503599627370495 := by
  unfold os_whole_access_os_wc_consent_bound_p_typed at h
  simp only [os_boot_access_os_ba_valid_id_p_typed, dite_eq_ite] at h
  rw [wrap h_caller_dom, wrap h_caller_gen, wrap h_target_space, wrap h_target_obj_id, wrap h_cap_grantor, wrap h_live_ui_boot, wrap h_cap_slot_id, wrap h_tk_state, wrap h_tk_boot, wrap h_tk_req_dom, wrap h_tk_req_gen, wrap h_tk_owner_dom, wrap h_tk_child_ref, wrap h_oc_space, wrap h_oc_obj_id, wrap h_oc_minted_slot] at h
  simp only [dite_eq_ite, ite_else_false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have e2 : aFxWrap 2 = 2 := rfl
  have e1 : aFxWrap 1 = 1 := rfl
  have e0 : aFxWrap 0 = 0 := rfl
  have em : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  omega

-- AlienNet's FS/NET flow pairing unpacked.
theorem pair_elim
    (fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes
    flow_method path_match max_redirects : Int)
    (h_fs_cap_kind : inFix61 fs_cap_kind) (h_fs_cap_flags : inFix61 fs_cap_flags) (h_fs_cid_pinned : inFix61
    fs_cid_pinned) (h_fs_req_sink : inFix61 fs_req_sink) (h_net_req_sink : inFix61 net_req_sink)
    (h_req_scheme : inFix61 req_scheme) (h_obj_size : inFix61 obj_size) (h_max_req_bytes : inFix61
    max_req_bytes) (h_flow_method : inFix61 flow_method) (h_path_match : inFix61 path_match) (h_max_redirects
    : inFix61 max_redirects)
    (h : os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match max_redirects = true) :
    fs_cap_kind = 2 /\ 0 <= fs_cap_flags /\ fs_cap_flags <= 7 /\ aFxAndInt fs_cap_flags 3 = 3 /\ fs_cid_pinned = 1 /\
    net_req_sink = 16 /\ fs_req_sink = 16 /\ req_scheme = 1 /\ obj_size <= max_req_bytes /\ max_redirects = 0 := by
  unfold os_net_access_os_net_flow_pair_ok_typed at h
  simp only [os_net_access_os_net_mask_p_typed, os_net_access_os_net_valid_ts_p_typed, dite_eq_ite] at h
  rw [wrap h_fs_cap_kind, wrap h_fs_cap_flags, wrap h_fs_cid_pinned, wrap h_fs_req_sink, wrap h_net_req_sink, wrap h_req_scheme, wrap h_obj_size, wrap h_max_req_bytes, wrap h_flow_method, wrap h_path_match, wrap h_max_redirects, wrap_and] at h
  simp only [dite_eq_ite, ite_else_false_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have e0 : aFxWrap 0 = 0 := rfl
  have e1 : aFxWrap 1 = 1 := rfl
  have e2 : aFxWrap 2 = 2 := rfl
  have e3 : aFxWrap 3 = 3 := rfl
  have e7 : aFxWrap 7 = 7 := rfl
  have e16 : aFxWrap 16 = 16 := rfl
  have em : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
    (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (by omega)))))))))

-- AlienFS Root 15 (object export) unpacked to the facts W1f uses.
theorem flow_elim
    (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep
    live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor
    cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign
    dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok req_sink now_ms lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_obj_erased : inFix61 obj_erased) (h_anc_alive : inFix61 anc_alive)
    (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner)
    (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen)
    (h_cap_obj_ep : inFix61 cap_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_cap_slot_ep : inFix61
    cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_space : inFix61 cap_space) (h_target_space :
    inFix61 target_space) (h_cap_obj_id : inFix61 cap_obj_id) (h_target_obj_id : inFix61 target_obj_id)
    (h_cap_grantor : inFix61 cap_grantor) (h_cap_pol_ep : inFix61 cap_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_cap_ops : inFix61 cap_ops) (h_cap_sinks : inFix61 cap_sinks) (h_cap_types : inFix61
    cap_types) (h_cap_flags : inFix61 cap_flags) (h_cap_max_cls : inFix61 cap_max_cls) (h_conf_cls : inFix61
    conf_cls) (h_sealed : inFix61 sealed) (h_obj_foreign : inFix61 obj_foreign) (h_dom_hwm : inFix61 dom_hwm)
    (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks_ceil : inFix61 dom_sinks_ceil) (h_obj_owner : inFix61
    obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks : inFix61 obj_sinks) (h_scope_ok : inFix61
    scope_ok) (h_req_sink : inFix61 req_sink) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp)
    (h : OsAccessExtracted.os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok req_sink now_ms lease_exp = true) :
    0 <= conf_cls /\ conf_cls <= 3 /\
    (aFxAndInt cap_flags 2 = 2 -> cap_obj_id = target_obj_id /\ cap_pol_ep = obj_pol_ep) /\
    (conf_cls = 3 -> req_sink <= 2) /\ (conf_cls = 2 -> req_sink <= 8) := by
  unfold OsAccessExtracted.os_acc_flow_allowed_core_typed at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hlc hle hoc hot hsg
  have oc := OsAccessSafety.obj_common_ok_elim h_caller_dom h_cap_space h_target_space h_cap_obj_id h_target_obj_id
    h_cap_grantor h_cap_pol_ep h_obj_pol_ep h_cap_types h_cap_flags h_cap_max_cls h_conf_cls h_sealed h_obj_owner h_scope_ok hoc
  have fo := OsAccessSafety.flow_obj_ok_elim h_caller_dom h_obj_owner h_conf_cls h_obj_foreign h_cap_ops h_obj_sinks
    h_req_sink h
  exact And.intro oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (And.intro oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro fo.2.2.2.2.2.2.2.1 fo.2.2.2.2.2.2.2.2.1)))

theorem W1f_consent_export_bound
    (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep
    live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor
    cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign
    dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind
    cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot
    cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id
    oc_minted_slot : Int)
    (h_cap_active : inFix61 cap_active) (h_obj_erased : inFix61 obj_erased) (h_anc_alive : inFix61 anc_alive)
    (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner)
    (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen)
    (h_cap_obj_ep : inFix61 cap_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_cap_slot_ep : inFix61
    cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_space : inFix61 cap_space) (h_target_space :
    inFix61 target_space) (h_cap_obj_id : inFix61 cap_obj_id) (h_target_obj_id : inFix61 target_obj_id)
    (h_cap_grantor : inFix61 cap_grantor) (h_cap_pol_ep : inFix61 cap_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_cap_ops : inFix61 cap_ops) (h_cap_sinks : inFix61 cap_sinks) (h_cap_types : inFix61
    cap_types) (h_cap_flags : inFix61 cap_flags) (h_cap_max_cls : inFix61 cap_max_cls) (h_conf_cls : inFix61
    conf_cls) (h_sealed : inFix61 sealed) (h_obj_foreign : inFix61 obj_foreign) (h_dom_hwm : inFix61 dom_hwm)
    (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks_ceil : inFix61 dom_sinks_ceil) (h_obj_owner : inFix61
    obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks : inFix61 obj_sinks) (h_scope_ok : inFix61
    scope_ok) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_fs_cap_kind : inFix61
    fs_cap_kind) (h_cid_pinned : inFix61 cid_pinned) (h_req_scheme : inFix61 req_scheme) (h_obj_size :
    inFix61 obj_size) (h_max_req_bytes : inFix61 max_req_bytes) (h_flow_method : inFix61 flow_method)
    (h_path_match : inFix61 path_match) (h_max_redirects : inFix61 max_redirects) (h_live_ui_boot : inFix61
    live_ui_boot) (h_cap_slot_id : inFix61 cap_slot_id) (h_tk_state : inFix61 tk_state) (h_tk_boot : inFix61
    tk_boot) (h_tk_req_dom : inFix61 tk_req_dom) (h_tk_req_gen : inFix61 tk_req_gen) (h_tk_owner_dom :
    inFix61 tk_owner_dom) (h_tk_child_ref : inFix61 tk_child_ref) (h_oc_space : inFix61 oc_space)
    (h_oc_obj_id : inFix61 oc_obj_id) (h_oc_minted_slot : inFix61 oc_minted_slot)
    (h : os_whole_access_os_wc_consent_export_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot = true) :
    conf_cls <= 1 /\ fs_cap_kind = 2 /\ aFxAndInt cap_flags 3 = 3 /\ cid_pinned = 1 /\
    cap_obj_id = target_obj_id /\ cap_pol_ep = obj_pol_ep /\ req_scheme = 1 /\ max_redirects = 0 /\
    obj_size <= max_req_bytes /\ tk_state = 1 /\ tk_boot = live_ui_boot /\
    tk_req_dom = caller_dom /\ tk_req_gen = caller_gen /\ tk_owner_dom = cap_grantor /\ tk_child_ref = cap_slot_id /\
    oc_minted_slot = cap_slot_id /\ oc_space = target_space /\ oc_obj_id = target_obj_id := by
  unfold os_whole_access_os_wc_consent_export_ok_typed at h
  rw [bridge_os_access_os_acc_flow_allowed_core] at h
  have a1 := dite_peel h
  have a2 := dite_peel a1.2
  have h16 : inFix61 16 := fix_of (by decide) (by decide)
  have bd := bound_elim caller_dom caller_gen target_space target_obj_id cap_grantor live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot
    h_caller_dom h_caller_gen h_target_space h_target_obj_id h_cap_grantor h_live_ui_boot h_cap_slot_id h_tk_state h_tk_boot h_tk_req_dom h_tk_req_gen h_tk_owner_dom h_tk_child_ref h_oc_space h_oc_obj_id h_oc_minted_slot a1.1
  have fl := flow_elim cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok 16 now_ms lease_exp
    h_cap_active h_obj_erased h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_obj_ep h_live_obj_ep h_cap_slot_ep h_live_slot_ep h_cap_space h_target_space h_cap_obj_id h_target_obj_id h_cap_grantor h_cap_pol_ep h_obj_pol_ep h_cap_ops h_cap_sinks h_cap_types h_cap_flags h_cap_max_cls h_conf_cls h_sealed h_obj_foreign h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_obj_owner h_obj_type h_obj_sinks h_scope_ok h16 h_now_ms h_lease_exp a2.1
  have pr := pair_elim fs_cap_kind cap_flags cid_pinned 16 16 req_scheme obj_size max_req_bytes flow_method path_match
    max_redirects h_fs_cap_kind h_cap_flags h_cid_pinned h16 h16 h_req_scheme h_obj_size h_max_req_bytes h_flow_method
    h_path_match h_max_redirects a2.2
  have f2 : aFxAndInt cap_flags 2 = 2 :=
    sup_trans pr.2.1 (by omega) (by decide) (by decide) (by decide) (by decide) pr.2.2.2.1 (by decide)
  have eq := fl.2.2.1 f2
  refine And.intro ?_ (And.intro pr.1 (And.intro pr.2.2.2.1 (And.intro pr.2.2.2.2.1 (And.intro eq.1 (And.intro eq.2
    (And.intro pr.2.2.2.2.2.2.2.1 (And.intro pr.2.2.2.2.2.2.2.2.2 (And.intro pr.2.2.2.2.2.2.2.2.1 ?_))))))))
  . have c3 := fl.2.2.2.1
    have c2 := fl.2.2.2.2
    apply Classical.byContradiction
    intro hn
    have : conf_cls = 2 \/ conf_cls = 3 := by omega
    cases this with
    | inl e => have := c2 e; omega
    | inr e => have := c3 e; omega
  . exact And.intro bd.1 (And.intro bd.2.1 (And.intro bd.2.2.1 (And.intro bd.2.2.2.1 (And.intro bd.2.2.2.2.1
      (And.intro bd.2.2.2.2.2.1 (And.intro bd.2.2.2.2.2.2.2.2.1 (And.intro bd.2.2.2.2.2.2.1 bd.2.2.2.2.2.2.2.1)))))))

-- Desktop Root 13 answering 1 (mint) unpacked: roles, the PHOTO-PICK object facts and the timing window.
theorem complete_mint_elim
    (caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot
    owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms
    owner_limit_ms page_visible framed_ro quarantined : Int)
    (h_caller_dom : inFix61 caller_dom) (h_owner_dom : inFix61 owner_dom) (h_req_dom : inFix61 req_dom)
    (h_kind : inFix61 kind) (h_state : inFix61 state) (h_decision : inFix61 decision) (h_req_live : inFix61
    req_live) (h_req_gen : inFix61 req_gen) (h_live_req_gen : inFix61 live_req_gen) (h_req_boot : inFix61
    req_boot) (h_live_boot : inFix61 live_boot) (h_owner_gen : inFix61 owner_gen) (h_live_owner_gen : inFix61
    live_owner_gen) (h_req_win_live : inFix61 req_win_live) (h_obj_id : inFix61 obj_id) (h_bound_match :
    inFix61 bound_match) (h_eligible : inFix61 eligible) (h_now_ms : inFix61 now_ms) (h_deadline_ms : inFix61
    deadline_ms) (h_confirm_ms : inFix61 confirm_ms) (h_owner_limit_ms : inFix61 owner_limit_ms)
    (h_page_visible : inFix61 page_visible) (h_framed_ro : inFix61 framed_ro) (h_quarantined : inFix61
    quarantined)
    (h : os_ui_access_os_ui_consent_complete_ok_core_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined = 1) :
    caller_dom = owner_dom /\ Not (caller_dom = req_dom) /\
    (kind = 1 -> obj_id >= 1 /\ bound_match = 1 /\ eligible = 1) /\
    confirm_ms <= now_ms /\ now_ms <= deadline_ms /\ now_ms <= confirm_ms + owner_limit_ms := by
  have wr_caller_dom := wrap h_caller_dom
  have wr_owner_dom := wrap h_owner_dom
  have wr_req_dom := wrap h_req_dom
  have wr_kind := wrap h_kind
  have wr_state := wrap h_state
  have wr_decision := wrap h_decision
  have wr_req_live := wrap h_req_live
  have wr_req_gen := wrap h_req_gen
  have wr_live_req_gen := wrap h_live_req_gen
  have wr_req_boot := wrap h_req_boot
  have wr_live_boot := wrap h_live_boot
  have wr_owner_gen := wrap h_owner_gen
  have wr_live_owner_gen := wrap h_live_owner_gen
  have wr_req_win_live := wrap h_req_win_live
  have wr_obj_id := wrap h_obj_id
  have wr_bound_match := wrap h_bound_match
  have wr_eligible := wrap h_eligible
  have wr_now_ms := wrap h_now_ms
  have wr_deadline_ms := wrap h_deadline_ms
  have wr_confirm_ms := wrap h_confirm_ms
  have wr_owner_limit_ms := wrap h_owner_limit_ms
  have wr_page_visible := wrap h_page_visible
  have wr_framed_ro := wrap h_framed_ro
  have wr_quarantined := wrap h_quarantined
  have wl0 : aFxWrap 0 = 0 := rfl
  have wl1 : aFxWrap 1 = 1 := rfl
  have wl2 : aFxWrap 2 = 2 := rfl
  have wl3 : aFxWrap 3 = 3 := rfl
  have wl4 : aFxWrap 4 = 4 := rfl
  have wl5 : aFxWrap 60000 = 60000 := rfl
  have wl6 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  unfold os_ui_access_os_ui_consent_complete_ok_core_typed at h
  split at h
  . exact absurd h (by decide)
  . rename_i hn
    split at h
    . rename_i hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at hn
      have dm := hn.1.1
      simp only [os_ui_access_os_ui_complete_domain_p_typed, os_ui_access_os_ui_valid_id_p_typed,
        os_ui_access_os_ui_valid_ts_p_typed, os_ui_access_os_ui_in_p_typed, os_ui_access_os_ui_flag_p_typed,
        dite_eq_ite, ite_else_false_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at dm
      have t0 := dm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have p1 := dite_peel t0
      have p2 := dite_peel p1.2
      have p3 := dite_peel p2.2
      have p4 := dite_peel p3.2
      have p5 := dite_peel p4.2
      have p6 := dite_peel p5.2
      have c5 := p5.1
      have c6 := p6.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c5 c6
      have cr : 0 <= confirm_ms /\ confirm_ms <= 4503599627370495 /\ 1 <= owner_limit_ms /\ owner_limit_ms <= 60000 := by
        omega
      have ae : aFxAddInt confirm_ms owner_limit_ms = confirm_ms + owner_limit_ms :=
        OsAccessSafety.aFxAddInt_of_inFix61 h_confirm_ms h_owner_limit_ms (fix_of (by omega) (by omega))
      have aw : aFxWrap (confirm_ms + owner_limit_ms) = confirm_ms + owner_limit_ms := wrap (fix_of (by omega) (by omega))
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        ae, aw] at hc
      refine And.intro (by omega) (And.intro (by omega) (And.intro ?_ (And.intro (by omega) (And.intro (by omega) (by omega)))))
      intro hk
      exact And.intro (by omega) (And.intro (by omega) (by omega))
    . split at h <;> exact absurd h (by decide)

-- Desktop Root 13 always answers 0, 1 or 2 (a fixnum).
theorem complete_fix
    (caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot
    owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms
    owner_limit_ms page_visible framed_ro quarantined : Int) :
    inFix61 (os_ui_access_os_ui_consent_complete_ok_core_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined) := by
  unfold os_ui_access_os_ui_consent_complete_ok_core_typed
  apply fix_of <;> (split <;> (try split) <;> (try split) <;> decide)

theorem W1g_mint_export_roles
    (caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot
    owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms
    owner_limit_ms page_visible framed_ro quarantined : Int)
    (h_caller_dom : inFix61 caller_dom) (h_owner_dom : inFix61 owner_dom) (h_req_dom : inFix61 req_dom)
    (h_kind : inFix61 kind) (h_state : inFix61 state) (h_decision : inFix61 decision) (h_req_live : inFix61
    req_live) (h_req_gen : inFix61 req_gen) (h_live_req_gen : inFix61 live_req_gen) (h_req_boot : inFix61
    req_boot) (h_live_boot : inFix61 live_boot) (h_owner_gen : inFix61 owner_gen) (h_live_owner_gen : inFix61
    live_owner_gen) (h_req_win_live : inFix61 req_win_live) (h_obj_id : inFix61 obj_id) (h_bound_match :
    inFix61 bound_match) (h_eligible : inFix61 eligible) (h_now_ms : inFix61 now_ms) (h_deadline_ms : inFix61
    deadline_ms) (h_confirm_ms : inFix61 confirm_ms) (h_owner_limit_ms : inFix61 owner_limit_ms)
    (h_page_visible : inFix61 page_visible) (h_framed_ro : inFix61 framed_ro) (h_quarantined : inFix61
    quarantined)
    (hk : kind = 1) (h : os_whole_access_os_wc_consent_mint_ok_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined = true) :
    (caller_dom = owner_dom /\ Not (owner_dom = req_dom) /\ obj_id >= 1 /\ bound_match = 1 /\ eligible = 1 /\
      confirm_ms <= now_ms /\ now_ms <= deadline_ms /\ now_ms <= confirm_ms + owner_limit_ms) /\
    (forall (x_cap_active x_obj_erased x_anc_alive x_cap_boot x_live_boot x_cap_owner x_caller_dom x_cap_gen x_caller_gen x_cap_obj_ep x_live_obj_ep x_cap_slot_ep x_live_slot_ep x_cap_space x_target_space x_cap_obj_id x_target_obj_id x_cap_grantor x_cap_pol_ep x_obj_pol_ep x_cap_ops x_cap_sinks x_cap_types x_cap_flags x_cap_max_cls x_conf_cls x_sealed x_obj_foreign x_dom_hwm x_dom_fhwm x_dom_sinks_ceil x_obj_owner x_obj_type x_obj_sinks x_scope_ok x_now_ms x_lease_exp x_fs_cap_kind x_cid_pinned x_req_scheme x_obj_size x_max_req_bytes x_flow_method x_path_match x_max_redirects x_live_ui_boot x_cap_slot_id x_tk_state x_tk_boot x_tk_req_dom x_tk_req_gen x_tk_owner_dom x_tk_child_ref x_oc_space x_oc_obj_id x_oc_minted_slot : Int),
      inFix61 x_cap_active -> inFix61 x_obj_erased -> inFix61 x_anc_alive -> inFix61 x_cap_boot -> inFix61 x_live_boot -> inFix61 x_cap_owner -> inFix61 x_caller_dom -> inFix61 x_cap_gen -> inFix61 x_caller_gen -> inFix61 x_cap_obj_ep -> inFix61 x_live_obj_ep -> inFix61 x_cap_slot_ep -> inFix61 x_live_slot_ep -> inFix61 x_cap_space -> inFix61 x_target_space -> inFix61 x_cap_obj_id -> inFix61 x_target_obj_id -> inFix61 x_cap_grantor -> inFix61 x_cap_pol_ep -> inFix61 x_obj_pol_ep -> inFix61 x_cap_ops -> inFix61 x_cap_sinks -> inFix61 x_cap_types -> inFix61 x_cap_flags -> inFix61 x_cap_max_cls -> inFix61 x_conf_cls -> inFix61 x_sealed -> inFix61 x_obj_foreign -> inFix61 x_dom_hwm -> inFix61 x_dom_fhwm -> inFix61 x_dom_sinks_ceil -> inFix61 x_obj_owner -> inFix61 x_obj_type -> inFix61 x_obj_sinks -> inFix61 x_scope_ok -> inFix61 x_now_ms -> inFix61 x_lease_exp -> inFix61 x_fs_cap_kind -> inFix61 x_cid_pinned -> inFix61 x_req_scheme -> inFix61 x_obj_size -> inFix61 x_max_req_bytes -> inFix61 x_flow_method -> inFix61 x_path_match -> inFix61 x_max_redirects -> inFix61 x_live_ui_boot -> inFix61 x_cap_slot_id -> inFix61 x_tk_state -> inFix61 x_tk_boot -> inFix61 x_tk_req_dom -> inFix61 x_tk_req_gen -> inFix61 x_tk_owner_dom -> inFix61 x_tk_child_ref -> inFix61 x_oc_space -> inFix61 x_oc_obj_id -> inFix61 x_oc_minted_slot ->
      os_whole_access_os_wc_consent_export_ok_typed x_cap_active x_obj_erased x_anc_alive x_cap_boot x_live_boot x_cap_owner x_caller_dom x_cap_gen x_caller_gen x_cap_obj_ep x_live_obj_ep x_cap_slot_ep x_live_slot_ep x_cap_space x_target_space x_cap_obj_id x_target_obj_id x_cap_grantor x_cap_pol_ep x_obj_pol_ep x_cap_ops x_cap_sinks x_cap_types x_cap_flags x_cap_max_cls x_conf_cls x_sealed x_obj_foreign x_dom_hwm x_dom_fhwm x_dom_sinks_ceil x_obj_owner x_obj_type x_obj_sinks x_scope_ok x_now_ms x_lease_exp x_fs_cap_kind x_cid_pinned x_req_scheme x_obj_size x_max_req_bytes x_flow_method x_path_match x_max_redirects x_live_ui_boot x_cap_slot_id x_tk_state x_tk_boot x_tk_req_dom x_tk_req_gen x_tk_owner_dom x_tk_child_ref x_oc_space x_oc_obj_id x_oc_minted_slot = true -> x_tk_req_dom = req_dom -> x_tk_owner_dom = owner_dom ->
      x_caller_dom = req_dom /\ x_cap_grantor = owner_dom /\ Not (x_caller_dom = x_cap_grantor)) := by
  unfold os_whole_access_os_wc_consent_mint_ok_typed at h
  have a1 := dite_peel h
  have cf := complete_fix caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined
  rw [wrap cf, w1] at a1
  have e := complete_mint_elim caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined
    h_caller_dom h_owner_dom h_req_dom h_kind h_state h_decision h_req_live h_req_gen h_live_req_gen h_req_boot h_live_boot h_owner_gen h_live_owner_gen h_req_win_live h_obj_id h_bound_match h_eligible h_now_ms h_deadline_ms h_confirm_ms h_owner_limit_ms h_page_visible h_framed_ro h_quarantined (by simp only [decide_eq_true_eq] at a1; exact a1.2)
  have k1 := e.2.2.1 hk
  refine And.intro (And.intro e.1 (And.intro (by have := e.2.1; omega) (And.intro k1.1 (And.intro k1.2.1
    (And.intro k1.2.2 (And.intro e.2.2.2.1 (And.intro e.2.2.2.2.1 e.2.2.2.2.2))))))) ?_
  intro x_cap_active x_obj_erased x_anc_alive x_cap_boot x_live_boot x_cap_owner x_caller_dom x_cap_gen x_caller_gen x_cap_obj_ep x_live_obj_ep x_cap_slot_ep x_live_slot_ep x_cap_space x_target_space x_cap_obj_id x_target_obj_id x_cap_grantor x_cap_pol_ep x_obj_pol_ep x_cap_ops x_cap_sinks x_cap_types x_cap_flags x_cap_max_cls x_conf_cls x_sealed x_obj_foreign x_dom_hwm x_dom_fhwm x_dom_sinks_ceil x_obj_owner x_obj_type x_obj_sinks x_scope_ok x_now_ms x_lease_exp x_fs_cap_kind x_cid_pinned x_req_scheme x_obj_size x_max_req_bytes x_flow_method x_path_match x_max_redirects x_live_ui_boot x_cap_slot_id x_tk_state x_tk_boot x_tk_req_dom x_tk_req_gen x_tk_owner_dom x_tk_child_ref x_oc_space x_oc_obj_id x_oc_minted_slot
    h_x_cap_active h_x_obj_erased h_x_anc_alive h_x_cap_boot h_x_live_boot h_x_cap_owner h_x_caller_dom h_x_cap_gen h_x_caller_gen h_x_cap_obj_ep h_x_live_obj_ep h_x_cap_slot_ep h_x_live_slot_ep h_x_cap_space h_x_target_space h_x_cap_obj_id h_x_target_obj_id h_x_cap_grantor h_x_cap_pol_ep h_x_obj_pol_ep h_x_cap_ops h_x_cap_sinks h_x_cap_types h_x_cap_flags h_x_cap_max_cls h_x_conf_cls h_x_sealed h_x_obj_foreign h_x_dom_hwm h_x_dom_fhwm h_x_dom_sinks_ceil h_x_obj_owner h_x_obj_type h_x_obj_sinks h_x_scope_ok h_x_now_ms h_x_lease_exp h_x_fs_cap_kind h_x_cid_pinned h_x_req_scheme h_x_obj_size h_x_max_req_bytes h_x_flow_method h_x_path_match h_x_max_redirects h_x_live_ui_boot h_x_cap_slot_id h_x_tk_state h_x_tk_boot h_x_tk_req_dom h_x_tk_req_gen h_x_tk_owner_dom h_x_tk_child_ref h_x_oc_space h_x_oc_obj_id h_x_oc_minted_slot hx hr ho
  have f := W1f_consent_export_bound x_cap_active x_obj_erased x_anc_alive x_cap_boot x_live_boot x_cap_owner x_caller_dom x_cap_gen x_caller_gen x_cap_obj_ep x_live_obj_ep x_cap_slot_ep x_live_slot_ep x_cap_space x_target_space x_cap_obj_id x_target_obj_id x_cap_grantor x_cap_pol_ep x_obj_pol_ep x_cap_ops x_cap_sinks x_cap_types x_cap_flags x_cap_max_cls x_conf_cls x_sealed x_obj_foreign x_dom_hwm x_dom_fhwm x_dom_sinks_ceil x_obj_owner x_obj_type x_obj_sinks x_scope_ok x_now_ms x_lease_exp x_fs_cap_kind x_cid_pinned x_req_scheme x_obj_size x_max_req_bytes x_flow_method x_path_match x_max_redirects x_live_ui_boot x_cap_slot_id x_tk_state x_tk_boot x_tk_req_dom x_tk_req_gen x_tk_owner_dom x_tk_child_ref x_oc_space x_oc_obj_id x_oc_minted_slot
    h_x_cap_active h_x_obj_erased h_x_anc_alive h_x_cap_boot h_x_live_boot h_x_cap_owner h_x_caller_dom h_x_cap_gen h_x_caller_gen h_x_cap_obj_ep h_x_live_obj_ep h_x_cap_slot_ep h_x_live_slot_ep h_x_cap_space h_x_target_space h_x_cap_obj_id h_x_target_obj_id h_x_cap_grantor h_x_cap_pol_ep h_x_obj_pol_ep h_x_cap_ops h_x_cap_sinks h_x_cap_types h_x_cap_flags h_x_cap_max_cls h_x_conf_cls h_x_sealed h_x_obj_foreign h_x_dom_hwm h_x_dom_fhwm h_x_dom_sinks_ceil h_x_obj_owner h_x_obj_type h_x_obj_sinks h_x_scope_ok h_x_now_ms h_x_lease_exp h_x_fs_cap_kind h_x_cid_pinned h_x_req_scheme h_x_obj_size h_x_max_req_bytes h_x_flow_method h_x_path_match h_x_max_redirects h_x_live_ui_boot h_x_cap_slot_id h_x_tk_state h_x_tk_boot h_x_tk_req_dom h_x_tk_req_gen h_x_tk_owner_dom h_x_tk_child_ref h_x_oc_space h_x_oc_obj_id h_x_oc_minted_slot hx
  have ne := e.2.1
  refine And.intro (by omega) (And.intro (by omega) (by omega))

-- ===========================================================================
-- 6. W2: compromised-domain privilege containment
-- ===========================================================================

-- Root 11 admitting unpacked: ranges and the per-class rule.
theorem gate_elim {op caller_dom held : Int} (h_op : inFix61 op) (h_caller_dom : inFix61 caller_dom)
    (h_held : inFix61 held) (h : os_whole_access_os_wc_held_gate_p_typed op caller_dom held = true) :
    1 <= op /\ op <= 9 /\ 1 <= caller_dom /\ caller_dom <= 4503599627370495 /\ 0 <= held /\ held <= 262143 /\
    (op = 1 -> caller_dom = 1 \/ caller_dom = 2) /\
    (op = 2 -> (caller_dom = 1 \/ caller_dom = 2) /\ aFxAndInt held 131072 = 131072) /\
    (op = 3 -> (caller_dom = 1 \/ caller_dom = 2) /\ aFxAndInt held 32 = 32) /\
    (op = 4 -> aFxAndInt held 8 = 8) /\ (op = 5 -> caller_dom = 14) /\
    (op = 6 -> aFxAndInt held 4096 = 4096) /\ (op = 7 -> aFxAndInt held 16384 = 16384) /\
    (op = 8 -> aFxAndInt held 32768 = 32768) /\ (op = 9 -> aFxAndInt held 4 = 4) := by
  have wl_0 : aFxWrap 0 = 0 := rfl
  have wl_1 : aFxWrap 1 = 1 := rfl
  have wl_2 : aFxWrap 2 = 2 := rfl
  have wl_3 : aFxWrap 3 = 3 := rfl
  have wl_4 : aFxWrap 4 = 4 := rfl
  have wl_5 : aFxWrap 5 = 5 := rfl
  have wl_6 : aFxWrap 6 = 6 := rfl
  have wl_7 : aFxWrap 7 = 7 := rfl
  have wl_8 : aFxWrap 8 = 8 := rfl
  have wl_9 : aFxWrap 9 = 9 := rfl
  have wl_14 : aFxWrap 14 = 14 := rfl
  have wl_32 : aFxWrap 32 = 32 := rfl
  have wl_4096 : aFxWrap 4096 = 4096 := rfl
  have wl_16384 : aFxWrap 16384 = 16384 := rfl
  have wl_32768 : aFxWrap 32768 = 32768 := rfl
  have wl_131072 : aFxWrap 131072 = 131072 := rfl
  have wl_262143 : aFxWrap 262143 = 262143 := rfl
  have wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have wo := wrap h_op
  have wc := wrap h_caller_dom
  have wh := wrap h_held
  unfold os_whole_access_os_wc_held_gate_p_typed at h
  have a1 := dite_peel h
  have a2 := dite_peel a1.2
  have a3 := dite_peel a2.2
  have a4 := dite_peel a3.2
  have a5 := dite_peel a4.2
  have v := a3.1
  simp only [os_boot_access_os_ba_valid_id_p_typed, Bool.and_eq_true, decide_eq_true_eq] at v
  have r := a5.2
  simp only [os_whole_access_os_wc_supervisor_p_typed, dite_eq_ite, ite_bool_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, wrap_and] at r
  have b1 := a1.1
  have b2 := a2.1
  have b4 := a4.1
  have b5 := a5.1
  refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
    (And.intro (by omega) ?_)))))
  refine And.intro (fun e => by omega) (And.intro (fun e => And.intro (by omega) (by omega))
    (And.intro (fun e => And.intro (by omega) (by omega)) (And.intro (fun e => by omega) (And.intro (fun e => by omega)
    (And.intro (fun e => by omega) (And.intro (fun e => by omega) (And.intro (fun e => by omega) (fun e => by omega))))))))

theorem W2a_gate_denies_privileged (caller_dom held : Int) (h_caller_dom : inFix61 caller_dom) (h_held : inFix61 held) :
    (AppDom caller_dom -> forall op, inFix61 op -> (op = 1 \/ op = 2 \/ op = 3 \/ op = 5) ->
      os_whole_access_os_wc_held_gate_p_typed op caller_dom held = false) /\
    (NoPriv held -> forall op, inFix61 op -> (op = 2 \/ op = 3 \/ op = 6 \/ op = 7 \/ op = 8) ->
      os_whole_access_os_wc_held_gate_p_typed op caller_dom held = false) /\
    (aFxAndInt held 4 = 0 -> os_whole_access_os_wc_held_gate_p_typed 9 caller_dom held = false) /\
    (aFxAndInt held 8 = 0 -> os_whole_access_os_wc_held_gate_p_typed 4 caller_dom held = false) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro ha op h_op hop
    cases hg : os_whole_access_os_wc_held_gate_p_typed op caller_dom held with
    | false => rfl
    | true =>
      exfalso
      have g := gate_elim h_op h_caller_dom h_held hg
      unfold AppDom at ha
      omega
  . intro hn op h_op hop
    cases hg : os_whole_access_os_wc_held_gate_p_typed op caller_dom held with
    | false => rfl
    | true =>
      exfalso
      have g := gate_elim h_op h_caller_dom h_held hg
      unfold NoPriv at hn
      have z1 := mask_zero_sub (b := 131072) hn.1 (by omega) (by decide) (by decide) (by decide) (by decide) hn.2.2 (by decide)
      have z2 := mask_zero_sub (b := 32) hn.1 (by omega) (by decide) (by decide) (by decide) (by decide) hn.2.2 (by decide)
      have z3 := mask_zero_sub (b := 4096) hn.1 (by omega) (by decide) (by decide) (by decide) (by decide) hn.2.2 (by decide)
      have z4 := mask_zero_sub (b := 16384) hn.1 (by omega) (by decide) (by decide) (by decide) (by decide) hn.2.2 (by decide)
      have z5 := mask_zero_sub (b := 32768) hn.1 (by omega) (by decide) (by decide) (by decide) (by decide) hn.2.2 (by decide)
      omega
  . intro hz
    cases hg : os_whole_access_os_wc_held_gate_p_typed 9 caller_dom held with
    | false => rfl
    | true =>
      exfalso
      have g := gate_elim (fix_of (by decide) (by decide)) h_caller_dom h_held hg
      omega
  . intro hz
    cases hg : os_whole_access_os_wc_held_gate_p_typed 4 caller_dom held with
    | false => rfl
    | true =>
      exfalso
      have g := gate_elim (fix_of (by decide) (by decide)) h_caller_dom h_held hg
      omega

-- Root 12 denies an app caller: the boot-policy gate is supervisor-only.
theorem policy_denied_of_app
    (held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema : Int)
    (h_held : inFix61 held) (h_caller_dom : inFix61 caller_dom)
    (h_n_valid : inFix61 n_valid) (h_thr : inFix61 thr) (h_rotating : inFix61 rotating) (h_n_cur : inFix61
    n_cur) (h_thr_cur : inFix61 thr_cur) (h_rel_kind : inFix61 rel_kind) (h_want_kind : inFix61 want_kind)
    (h_rel_epoch : inFix61 rel_epoch) (h_eff_epoch : inFix61 eff_epoch) (h_rel_svn : inFix61 rel_svn)
    (h_floor : inFix61 floor) (h_max_svn : inFix61 max_svn) (h_rel_class : inFix61 rel_class) (h_dev_class :
    inFix61 dev_class) (h_rel_tier : inFix61 rel_tier) (h_dev_tier : inFix61 dev_tier) (h_rel_min_s1 :
    inFix61 rel_min_s1) (h_s1_ver : inFix61 s1_ver) (h_rel_seq : inFix61 rel_seq) (h_run_seq : inFix61
    run_seq) (h_run_svn : inFix61 run_svn) (h_rel_schema : inFix61 rel_schema) (h_run_schema : inFix61
    run_schema)
    (ha : AppDom caller_dom) :
    os_whole_access_os_wc_policy_update_ok_typed held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema = false := by
  cases hr : os_whole_access_os_wc_policy_update_ok_typed held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema with
  | false => rfl
  | true =>
    exfalso
    unfold os_whole_access_os_wc_policy_update_ok_typed at hr
    have a1 := dite_peel hr
    have g := (W2a_gate_denies_privileged caller_dom held h_caller_dom h_held).1 ha 1 (fix_of (by decide) (by decide))
      (Or.inl rfl)
    rw [g] at a1
    exact absurd a1.1 (by decide)

-- Root 13 denies an app caller: the keystore-privilege gate is supervisor-only.
theorem ks_denied_of_app
    (held key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence : Int)
    (h_held : inFix61 held)
    (h_key_class : inFix61 key_class) (h_lock_state : inFix61 lock_state) (h_afu : inFix61 afu) (h_auth_ok :
    inFix61 auth_ok) (h_caller_dom : inFix61 caller_dom) (h_key_owner : inFix61 key_owner) (h_cap_active :
    inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot :
    inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_cap_gen : inFix61 cap_gen) (h_caller_gen :
    inFix61 caller_gen) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_cap_classes : inFix61 cap_classes) (h_cap_ops : inFix61 cap_ops) (h_req_op : inFix61 req_op)
    (h_presence : inFix61 presence)
    (ha : AppDom caller_dom) :
    os_whole_access_os_wc_ks_priv_ok_typed held key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence = false := by
  cases hr : os_whole_access_os_wc_ks_priv_ok_typed held key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence with
  | false => rfl
  | true =>
    exfalso
    unfold os_whole_access_os_wc_ks_priv_ok_typed at hr
    have a1 := dite_peel hr
    have g := (W2a_gate_denies_privileged caller_dom held h_caller_dom h_held).1 ha 2 (fix_of (by decide) (by decide))
      (Or.inr (Or.inl rfl))
    rw [g] at a1
    exact absurd a1.1 (by decide)

-- Boot Root 4 needs thr <= n_valid (Boot Root 3), so a threshold above the valid signatures never admits.
theorem update_threshold
    (n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema : Int)
    (h_n_valid : inFix61 n_valid) (h_thr : inFix61 thr) (h_rotating : inFix61 rotating) (h_n_cur : inFix61
    n_cur) (h_thr_cur : inFix61 thr_cur) (h_rel_kind : inFix61 rel_kind) (h_want_kind : inFix61 want_kind)
    (h_rel_epoch : inFix61 rel_epoch) (h_eff_epoch : inFix61 eff_epoch) (h_rel_svn : inFix61 rel_svn)
    (h_floor : inFix61 floor) (h_max_svn : inFix61 max_svn) (h_rel_class : inFix61 rel_class) (h_dev_class :
    inFix61 dev_class) (h_rel_tier : inFix61 rel_tier) (h_dev_tier : inFix61 dev_tier) (h_rel_min_s1 :
    inFix61 rel_min_s1) (h_s1_ver : inFix61 s1_ver) (h_rel_seq : inFix61 rel_seq) (h_run_seq : inFix61
    run_seq) (h_run_svn : inFix61 run_svn) (h_rel_schema : inFix61 rel_schema) (h_run_schema : inFix61
    run_schema)
    (ht : thr > n_valid) :
    os_boot_access_os_ba_update_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema = false := by
  cases hr : os_boot_access_os_ba_update_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema with
  | false => rfl
  | true =>
    exfalso
    have wt := wrap h_thr
    have wn := wrap h_n_valid
    unfold os_boot_access_os_ba_update_admit_core_typed at hr
    have a1 := dite_peel hr
    have a2 := dite_peel a1.2
    have a3 := dite_peel a2.2
    have a4 := dite_peel a3.2
    have a5 := dite_peel a4.2
    have a6 := dite_peel a5.2
    have a7 := dite_peel a6.2
    have a8 := dite_peel a7.2
    have a9 := dite_peel a8.2
    have a10 := dite_peel a9.2
    have a11 := dite_peel a10.2
    have rl := a11.1
    simp only [os_boot_access_os_ba_release_admit_core_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at rl
    omega

-- Boot Root 21: COUNTER and ADMIN-PKG need a supervisor, ADMIN-RESET needs the kernel.
theorem ks_use_supervisor
    (key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence : Int)
    (h_key_class : inFix61 key_class) (h_lock_state : inFix61 lock_state) (h_afu : inFix61 afu) (h_auth_ok :
    inFix61 auth_ok) (h_caller_dom : inFix61 caller_dom) (h_key_owner : inFix61 key_owner) (h_cap_active :
    inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot :
    inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_cap_gen : inFix61 cap_gen) (h_caller_gen :
    inFix61 caller_gen) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_cap_classes : inFix61 cap_classes) (h_cap_ops : inFix61 cap_ops) (h_req_op : inFix61 req_op)
    (h_presence : inFix61 presence) :
    ((Not (caller_dom = 1) /\ Not (caller_dom = 2) /\ (req_op = 8 \/ req_op = 16)) \/
      (Not (caller_dom = 1) /\ req_op = 32)) ->
    os_boot_access_os_ba_ks_use_ok_typed key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence = false := by
  intro hc
  cases hr : os_boot_access_os_ba_ks_use_ok_typed key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence with
  | false => rfl
  | true =>
    exfalso
    have wr_caller_dom := wrap h_caller_dom
    have wr_req_op := wrap h_req_op
    have l1 : aFxWrap 1 = 1 := rfl
    have l2 : aFxWrap 2 = 2 := rfl
    have l8 : aFxWrap 8 = 8 := rfl
    have l16 : aFxWrap 16 = 16 := rfl
    have l32 : aFxWrap 32 = 32 := rfl
    have l0 : aFxWrap 0 = 0 := rfl
    unfold os_boot_access_os_ba_ks_use_ok_typed at hr
    have s1 := (Bool.and_eq_true _ _).mp hr
    have s2 := (Bool.and_eq_true _ _).mp s1.1
    have cb := s1.2
    have ca := s2.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at ca cb
    omega

theorem W2b_boot_and_keystore_contained
    (held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema : Int)
    (h_held : inFix61 held) (h_caller_dom : inFix61 caller_dom)
    (h_n_valid : inFix61 n_valid) (h_thr : inFix61 thr) (h_rotating : inFix61 rotating) (h_n_cur : inFix61
    n_cur) (h_thr_cur : inFix61 thr_cur) (h_rel_kind : inFix61 rel_kind) (h_want_kind : inFix61 want_kind)
    (h_rel_epoch : inFix61 rel_epoch) (h_eff_epoch : inFix61 eff_epoch) (h_rel_svn : inFix61 rel_svn)
    (h_floor : inFix61 floor) (h_max_svn : inFix61 max_svn) (h_rel_class : inFix61 rel_class) (h_dev_class :
    inFix61 dev_class) (h_rel_tier : inFix61 rel_tier) (h_dev_tier : inFix61 dev_tier) (h_rel_min_s1 :
    inFix61 rel_min_s1) (h_s1_ver : inFix61 s1_ver) (h_rel_seq : inFix61 rel_seq) (h_run_seq : inFix61
    run_seq) (h_run_svn : inFix61 run_svn) (h_rel_schema : inFix61 rel_schema) (h_run_schema : inFix61
    run_schema)
    (key_class lock_state afu auth_ok key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen
     cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence : Int)
    (h_key_class : inFix61 key_class) (h_lock_state : inFix61 lock_state) (h_afu : inFix61 afu) (h_auth_ok :
    inFix61 auth_ok) (h_key_owner : inFix61 key_owner) (h_cap_active : inFix61 cap_active) (h_anc_alive :
    inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner :
    inFix61 cap_owner) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_slot_ep :
    inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_classes : inFix61 cap_classes)
    (h_cap_ops : inFix61 cap_ops) (h_req_op : inFix61 req_op) (h_presence : inFix61 presence) :
    (AppDom caller_dom ->
      os_whole_access_os_wc_policy_update_ok_typed held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema = false /\
      os_whole_access_os_wc_ks_priv_ok_typed held key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence = false) /\
    (thr > n_valid -> os_boot_access_os_ba_update_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema = false) /\
    (((Not (caller_dom = 1) /\ Not (caller_dom = 2) /\ (req_op = 8 \/ req_op = 16)) \/
      (Not (caller_dom = 1) /\ req_op = 32)) ->
      os_boot_access_os_ba_ks_use_ok_typed key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence = false) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro ha
    exact And.intro
      (policy_denied_of_app held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema h_held h_caller_dom h_n_valid h_thr h_rotating h_n_cur h_thr_cur h_rel_kind h_want_kind h_rel_epoch h_eff_epoch h_rel_svn h_floor h_max_svn h_rel_class h_dev_class h_rel_tier h_dev_tier h_rel_min_s1 h_s1_ver h_rel_seq h_run_seq h_run_svn h_rel_schema h_run_schema ha)
      (ks_denied_of_app held key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence h_held h_key_class h_lock_state h_afu h_auth_ok h_caller_dom h_key_owner h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_cap_gen h_caller_gen h_cap_slot_ep h_live_slot_ep h_cap_classes h_cap_ops h_req_op h_presence ha)
  . exact update_threshold n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema h_n_valid h_thr h_rotating h_n_cur h_thr_cur h_rel_kind h_want_kind h_rel_epoch h_eff_epoch h_rel_svn h_floor h_max_svn h_rel_class h_dev_class h_rel_tier h_dev_tier h_rel_min_s1 h_s1_ver h_rel_seq h_run_seq h_run_svn h_rel_schema h_run_schema
  . exact ks_use_supervisor key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence h_key_class h_lock_state h_afu h_auth_ok h_caller_dom h_key_owner h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_cap_gen h_caller_gen h_cap_slot_ep h_live_slot_ep h_cap_classes h_cap_ops h_req_op h_presence

-- HW-HAL Root 2 needs the cap owner to be the caller.
theorem dev_lifecycle_owner
    (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
    (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom)
    (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep)
    (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61
    dev_quarantined)
    (hne : Not (cap_owner = caller_dom)) :
    os_dev_access_os_dev_lifecycle_ok_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined = false := by
  cases hr : os_dev_access_os_dev_lifecycle_ok_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined with
  | false => rfl
  | true =>
    exfalso
    unfold os_dev_access_os_dev_lifecycle_ok_typed at hr
    have a1 := dite_peel hr
    have a2 := dite_peel a1.2
    have a3 := dite_peel a2.2
    have a4 := dite_peel a3.2
    have a5 := dite_peel a4.2
    have a6 := dite_peel a5.2
    have a7 := dite_peel a6.2
    have c := a7.1
    rw [wrap h_cap_owner, wrap h_caller_dom] at c
    exact hne c

-- HW-HAL Root 22 with read-only set never admits a mutating op.
theorem flash_read_only
    (op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail dev_quarantined read_only : Int)
    (h_op : inFix61 op) (h_off : inFix61 off) (h_len : inFix61 len) (h_erase_blk : inFix61 erase_blk)
    (h_prog_unit : inFix61 prog_unit) (h_ppage : inFix61 ppage) (h_part_size : inFix61 part_size) (h_part_off
    : inFix61 part_off) (h_wp_lo : inFix61 wp_lo) (h_wp_hi : inFix61 wp_hi) (h_blank_cert : inFix61
    blank_cert) (h_reprog_ok : inFix61 reprog_ok) (h_erase_no_rev : inFix61 erase_no_rev) (h_in_erase :
    inFix61 in_erase) (h_power_fail : inFix61 power_fail) (h_dev_quarantined : inFix61 dev_quarantined)
    (h_read_only : inFix61 read_only)
    (hro : read_only = 1) (hop : Not (op = 1)) :
    os_dev_access_os_flash_op_ok_typed op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail dev_quarantined read_only = false := by
  cases hr : os_dev_access_os_flash_op_ok_typed op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail dev_quarantined read_only with
  | false => rfl
  | true =>
    exfalso
    unfold os_dev_access_os_flash_op_ok_typed at hr
    have a1 := dite_peel hr
    have a2 := dite_peel a1.2
    have a3 := dite_peel a2.2
    have a4 := dite_peel a3.2
    have a5 := dite_peel a4.2
    have a6 := dite_peel a5.2
    have a7 := dite_peel a6.2
    have a8 := dite_peel a7.2
    have a9 := dite_peel a8.2
    have r := a9.2
    have wo := wrap h_op
    have wr := wrap h_read_only
    have l0 : aFxWrap 0 = 0 := rfl
    have l1 : aFxWrap 1 = 1 := rfl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at r
    cases r with
    | inl e => omega
    | inr e =>
      have b1 := (Bool.and_eq_true _ _).mp e
      have b2 := (Bool.and_eq_true _ _).mp b1.1
      have c := b2.2
      simp only [decide_eq_true_eq] at c
      omega

-- Root 14 denies every holder without DMA authority (the held gate is evaluated first).
theorem dma_denied_of_nopriv
    (held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok : Int)
    (h_held : inFix61 held)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
    (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom)
    (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep)
    (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61
    dev_quarantined) (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61
    cap_flags) (h_iova_lo : inFix61 iova_lo) (h_iova_hi : inFix61 iova_hi) (h_iova : inFix61 iova) (h_len :
    inFix61 len) (h_perm : inFix61 perm) (h_frame_kind : inFix61 frame_kind) (h_frame_owner : inFix61
    frame_owner) (h_frame_holder : inFix61 frame_holder) (h_owner_hwm : inFix61 owner_hwm) (h_owner_sinks :
    inFix61 owner_sinks) (h_owner_frozen : inFix61 owner_frozen) (h_iommu_ok : inFix61 iommu_ok)
    (hn : NoPriv held) :
    os_whole_access_os_wc_dma_map_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = false := by
  cases hr : os_whole_access_os_wc_dma_map_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok with
  | false => rfl
  | true =>
    exfalso
    unfold os_whole_access_os_wc_dma_map_ok_typed at hr
    have a1 := dite_peel hr
    have g := (W2a_gate_denies_privileged caller_dom held h_caller_dom h_held).2.1 hn 7 (fix_of (by decide) (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [g] at a1
    exact absurd a1.1 (by decide)

-- Root 15 denies every holder without device CLASS authority.
theorem flash_denied_of_nopriv
    (held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only : Int)
    (h_held : inFix61 held)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
    (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom)
    (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep)
    (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61
    dev_quarantined) (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_dev_id : inFix61
    cap_dev_id) (h_part_dev_id : inFix61 part_dev_id) (h_part_dom : inFix61 part_dom) (h_op : inFix61 op)
    (h_off : inFix61 off) (h_len : inFix61 len) (h_erase_blk : inFix61 erase_blk) (h_prog_unit : inFix61
    prog_unit) (h_ppage : inFix61 ppage) (h_part_size : inFix61 part_size) (h_part_off : inFix61 part_off)
    (h_wp_lo : inFix61 wp_lo) (h_wp_hi : inFix61 wp_hi) (h_blank_cert : inFix61 blank_cert) (h_reprog_ok :
    inFix61 reprog_ok) (h_erase_no_rev : inFix61 erase_no_rev) (h_in_erase : inFix61 in_erase) (h_power_fail
    : inFix61 power_fail) (h_read_only : inFix61 read_only)
    (hn : NoPriv held) :
    os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only = false := by
  cases hr : os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only with
  | false => rfl
  | true =>
    exfalso
    unfold os_whole_access_os_wc_flash_write_ok_typed at hr
    have a1 := dite_peel hr
    have g := (W2a_gate_denies_privileged caller_dom held h_caller_dom h_held).2.1 hn 8 (fix_of (by decide) (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [g] at a1
    exact absurd a1.1 (by decide)

-- Root 15 unpacked: the CLASS cap's lifecycle, device and partition bindings and the flash legality.
theorem flash_elim
    (held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only : Int)
    (h_held : inFix61 held)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
    (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom)
    (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep)
    (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61
    dev_quarantined) (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_dev_id : inFix61
    cap_dev_id) (h_part_dev_id : inFix61 part_dev_id) (h_part_dom : inFix61 part_dom) (h_op : inFix61 op)
    (h_off : inFix61 off) (h_len : inFix61 len) (h_erase_blk : inFix61 erase_blk) (h_prog_unit : inFix61
    prog_unit) (h_ppage : inFix61 ppage) (h_part_size : inFix61 part_size) (h_part_off : inFix61 part_off)
    (h_wp_lo : inFix61 wp_lo) (h_wp_hi : inFix61 wp_hi) (h_blank_cert : inFix61 blank_cert) (h_reprog_ok :
    inFix61 reprog_ok) (h_erase_no_rev : inFix61 erase_no_rev) (h_in_erase : inFix61 in_erase) (h_power_fail
    : inFix61 power_fail) (h_read_only : inFix61 read_only)
    (h : os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only = true) :
    os_dev_access_os_dev_lifecycle_ok_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined = true /\
    cap_dev_id = part_dev_id /\ part_dom = caller_dom /\ (op = 2 \/ op = 3 \/ op = 4) /\
    os_dev_access_os_flash_op_ok_typed op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail dev_quarantined read_only = true := by
  unfold os_whole_access_os_wc_flash_write_ok_typed at h
  have a1 := dite_peel h
  have a2 := dite_peel a1.2
  have a3 := dite_peel a2.2
  have a4 := dite_peel a3.2
  have a5 := dite_peel a4.2
  have a6 := dite_peel a5.2
  have a7 := dite_peel a6.2
  have a8 := dite_peel a7.2
  have a9 := dite_peel a8.2
  have a10 := dite_peel a9.2
  have a11 := dite_peel a10.2
  have a12 := dite_peel a11.2
  have c9 := a9.1
  have c11 := a11.1
  have c12 := a12.1
  rw [wrap h_cap_dev_id, wrap h_part_dev_id] at c9
  rw [wrap h_part_dom, wrap h_caller_dom] at c11
  have wo := wrap h_op
  have l2 : aFxWrap 2 = 2 := rfl
  have l3 : aFxWrap 3 = 3 := rfl
  have l4 : aFxWrap 4 = 4 := rfl
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c12
  exact And.intro a2.1 (And.intro c9 (And.intro c11 (And.intro (by omega) a12.2)))

theorem W2c_device_contained
    (held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only : Int)
    (h_held : inFix61 held)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
    (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom)
    (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep)
    (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61
    dev_quarantined) (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_dev_id : inFix61
    cap_dev_id) (h_part_dev_id : inFix61 part_dev_id) (h_part_dom : inFix61 part_dom) (h_op : inFix61 op)
    (h_off : inFix61 off) (h_len : inFix61 len) (h_erase_blk : inFix61 erase_blk) (h_prog_unit : inFix61
    prog_unit) (h_ppage : inFix61 ppage) (h_part_size : inFix61 part_size) (h_part_off : inFix61 part_off)
    (h_wp_lo : inFix61 wp_lo) (h_wp_hi : inFix61 wp_hi) (h_blank_cert : inFix61 blank_cert) (h_reprog_ok :
    inFix61 reprog_ok) (h_erase_no_rev : inFix61 erase_no_rev) (h_in_erase : inFix61 in_erase) (h_power_fail
    : inFix61 power_fail) (h_read_only : inFix61 read_only)
    (cap_flags iova_lo iova_hi iova perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen
     iommu_ok : Int)
    (h_cap_flags : inFix61 cap_flags) (h_iova_lo : inFix61 iova_lo) (h_iova_hi : inFix61 iova_hi) (h_iova : inFix61 iova)
    (h_perm : inFix61 perm) (h_frame_kind : inFix61 frame_kind) (h_frame_owner : inFix61 frame_owner)
    (h_frame_holder : inFix61 frame_holder) (h_owner_hwm : inFix61 owner_hwm) (h_owner_sinks : inFix61 owner_sinks)
    (h_owner_frozen : inFix61 owner_frozen) (h_iommu_ok : inFix61 iommu_ok) :
    (NoPriv held ->
      os_whole_access_os_wc_dma_map_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = false /\
      os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only = false) /\
    (Not (cap_owner = caller_dom) ->
      os_dev_access_os_dev_dma_map_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = false /\
      os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only = false) /\
    (Not (cap_kind = 3) -> os_dev_access_os_dev_dma_map_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = false) /\
    ((read_only = 1 \/ Not (cap_dev_id = part_dev_id) \/ Not (part_dom = caller_dom)) ->
      os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only = false) := by
  have fl_false : (read_only = 1 \/ Not (cap_dev_id = part_dev_id) \/ Not (part_dom = caller_dom) \/
      Not (cap_owner = caller_dom)) -> os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only = false := by
    intro hc
    cases hr : os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only with
    | false => rfl
    | true =>
      exfalso
      have e := flash_elim held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only h_held h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined h_cap_kind h_cap_ops h_cap_dev_id h_part_dev_id h_part_dom h_op h_off h_len h_erase_blk h_prog_unit h_ppage h_part_size h_part_off h_wp_lo h_wp_hi h_blank_cert h_reprog_ok h_erase_no_rev h_in_erase h_power_fail h_read_only hr
      cases hc with
      | inl ro =>
        have := flash_read_only op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail dev_quarantined read_only h_op h_off h_len h_erase_blk h_prog_unit h_ppage h_part_size h_part_off h_wp_lo h_wp_hi h_blank_cert h_reprog_ok h_erase_no_rev h_in_erase h_power_fail h_dev_quarantined h_read_only ro (by omega)
        rw [this] at e
        exact absurd e.2.2.2.2 (by decide)
      | inr hc => cases hc with
        | inl d => exact d e.2.1
        | inr hc => cases hc with
          | inl d => exact d e.2.2.1
          | inr d =>
            have := dev_lifecycle_owner cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined d
            rw [this] at e
            exact absurd e.1 (by decide)
  have dma_false : (Not (cap_owner = caller_dom) \/ Not (cap_kind = 3)) ->
      os_dev_access_os_dev_dma_map_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = false := by
    intro hc
    cases hr : os_dev_access_os_dev_dma_map_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok with
    | false => rfl
    | true =>
      exfalso
      unfold os_dev_access_os_dev_dma_map_allowed_core_typed at hr
      have a1 := dite_peel hr
      have a2 := dite_peel a1.2
      have a3 := dite_peel a2.2
      cases hc with
      | inl d =>
        have := dev_lifecycle_owner cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined d
        rw [this] at a1
        exact absurd a1.1 (by decide)
      | inr d =>
        have c := a3.1
        rw [wrap h_cap_kind] at c
        exact d c
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro hn
    exact And.intro (dma_denied_of_nopriv held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok h_held h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined h_cap_kind h_cap_ops h_cap_flags h_iova_lo h_iova_hi h_iova h_len h_perm h_frame_kind h_frame_owner h_frame_holder h_owner_hwm h_owner_sinks h_owner_frozen h_iommu_ok hn)
      (flash_denied_of_nopriv held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only h_held h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined h_cap_kind h_cap_ops h_cap_dev_id h_part_dev_id h_part_dom h_op h_off h_len h_erase_blk h_prog_unit h_ppage h_part_size h_part_off h_wp_lo h_wp_hi h_blank_cert h_reprog_ok h_erase_no_rev h_in_erase h_power_fail h_read_only hn)
  . intro d
    exact And.intro (dma_false (Or.inl d)) (fl_false (Or.inr (Or.inr (Or.inr d))))
  . intro d
    exact dma_false (Or.inr d)
  . intro hc
    cases hc with
    | inl r => exact fl_false (Or.inl r)
    | inr hc => cases hc with
      | inl d => exact fl_false (Or.inr (Or.inl d))
      | inr d => exact fl_false (Or.inr (Or.inr (Or.inl d)))

theorem W2d_foreign_space_contained
    (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep
    live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor
    cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm
    dom_sinks_ceil obj_owner obj_type obj_sinks obj_foreign scope_ok req_op req_sink now_ms lease_exp : Int)
    (h_cap_active : inFix61 cap_active) (h_obj_erased : inFix61 obj_erased) (h_anc_alive : inFix61 anc_alive)
    (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner)
    (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen)
    (h_cap_obj_ep : inFix61 cap_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_cap_slot_ep : inFix61
    cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_cap_space : inFix61 cap_space) (h_target_space :
    inFix61 target_space) (h_cap_obj_id : inFix61 cap_obj_id) (h_target_obj_id : inFix61 target_obj_id)
    (h_cap_grantor : inFix61 cap_grantor) (h_cap_pol_ep : inFix61 cap_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_cap_ops : inFix61 cap_ops) (h_req_ops_mask : inFix61 req_ops_mask) (h_cap_types : inFix61
    cap_types) (h_cap_sinks : inFix61 cap_sinks) (h_cap_flags : inFix61 cap_flags) (h_cap_max_cls : inFix61
    cap_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed : inFix61 sealed) (h_new_cls : inFix61 new_cls)
    (h_new_sealed : inFix61 new_sealed) (h_old_sinks : inFix61 old_sinks) (h_new_sinks : inFix61 new_sinks)
    (h_old_foreign : inFix61 old_foreign) (h_new_foreign : inFix61 new_foreign) (h_space_min_cls : inFix61
    space_min_cls) (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks_ceil : inFix61
    dom_sinks_ceil) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks : inFix61
    obj_sinks) (h_obj_foreign : inFix61 obj_foreign) (h_scope_ok : inFix61 scope_ok) (h_req_op : inFix61
    req_op) (h_req_sink : inFix61 req_sink) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp)
    (hb : ((conf_cls = 3 /\ Not (caller_dom = obj_owner)) \/
      (conf_cls = 2 /\ Not (caller_dom = obj_owner) /\
        Not (aFxAndInt cap_flags 2 = 2 /\ cap_grantor = obj_owner /\ cap_pol_ep = obj_pol_ep)) \/
      Not (cap_space = target_space))) :
    OsAccessExtracted.os_acc_entry_visible_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms lease_exp = false /\
    OsAccessExtracted.os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp = false /\
    OsAccessExtracted.os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok req_sink now_ms lease_exp = false := by
  refine And.intro ?_ (And.intro ?_ ?_)
  .
    cases hr : OsAccessExtracted.os_acc_entry_visible_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms lease_exp with
    | false => rfl
    | true =>
      exfalso
      unfold OsAccessExtracted.os_acc_entry_visible_core_typed at hr
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      rename_i hlc hle hoc hx
      have oc := OsAccessSafety.obj_common_ok_elim h_caller_dom h_cap_space h_target_space h_cap_obj_id h_target_obj_id h_cap_grantor h_cap_pol_ep h_obj_pol_ep h_cap_types h_cap_flags h_cap_max_cls h_conf_cls h_sealed h_obj_owner h_scope_ok hoc
      clear hr
      have q1 := oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have q2 := oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      cases hb with
      | inl b => exact b.2 (q1 b.1)
      | inr b => cases b with
        | inl b =>
          cases q2 b.1 with
          | inl e => exact b.2.1 e
          | inr e => exact b.2.2 e
        | inr b => exact b oc.2.2.1
  .
    cases hr : OsAccessExtracted.os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp with
    | false => rfl
    | true =>
      exfalso
      unfold OsAccessExtracted.os_acc_fs_allowed_core_typed at hr
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      rename_i hlc hle hoc hx
      have oc := OsAccessSafety.obj_common_ok_elim h_caller_dom h_cap_space h_target_space h_cap_obj_id h_target_obj_id h_cap_grantor h_cap_pol_ep h_obj_pol_ep h_cap_types h_cap_flags h_cap_max_cls h_conf_cls h_sealed h_obj_owner h_scope_ok hoc
      clear hr
      have q1 := oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have q2 := oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      cases hb with
      | inl b => exact b.2 (q1 b.1)
      | inr b => cases b with
        | inl b =>
          cases q2 b.1 with
          | inl e => exact b.2.1 e
          | inr e => exact b.2.2 e
        | inr b => exact b oc.2.2.1
  .
    cases hr : OsAccessExtracted.os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok req_sink now_ms lease_exp with
    | false => rfl
    | true =>
      exfalso
      unfold OsAccessExtracted.os_acc_flow_allowed_core_typed at hr
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      rename_i hlc hle hoc hx hx
      have oc := OsAccessSafety.obj_common_ok_elim h_caller_dom h_cap_space h_target_space h_cap_obj_id h_target_obj_id h_cap_grantor h_cap_pol_ep h_obj_pol_ep h_cap_types h_cap_flags h_cap_max_cls h_conf_cls h_sealed h_obj_owner h_scope_ok hoc
      clear hr
      have q1 := oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have q2 := oc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      cases hb with
      | inl b => exact b.2 (q1 b.1)
      | inr b => cases b with
        | inl b =>
          cases q2 b.1 with
          | inl e => exact b.2.1 e
          | inr e => exact b.2.2 e
        | inr b => exact b oc.2.2.1

theorem W2e_net_admin_and_secure_layer_contained
    (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
    cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op
    reset_op : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
    (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom)
    (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_net_ep : inFix61 cap_net_ep)
    (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61
    quarantined) (h_dom_untrusted : inFix61 dom_untrusted) (h_cap_kind : inFix61 cap_kind) (h_cap_ops :
    inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_req_op : inFix61 req_op) (h_reset_op : inFix61
    reset_op)
    (kind layer holder q held : Int) (h_kind : inFix61 kind) (h_layer : inFix61 layer) (h_holder : inFix61 holder)
    (h_q : inFix61 q) (h_held : inFix61 held) :
    (Not (caller_dom = 1) -> Not (caller_dom = 2) ->
      OsNetAccessExtracted.os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
    ((holder = 3 \/ holder = 4) -> (kind = 4 \/ kind = 5) ->
      OsUiAccessExtracted.os_ui_access_os_ui_layer_allowed_core_typed kind layer holder q = false) /\
    (Not (caller_dom = 14) -> os_whole_access_os_wc_held_gate_p_typed 5 caller_dom held = false) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro n1 n2
    cases hr : OsNetAccessExtracted.os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op with
    | false => rfl
    | true =>
      exfalso
      unfold OsNetAccessExtracted.os_net_access_os_net_admin_allowed_core_typed at hr
      have a1 := dite_peel hr
      have a2 := dite_peel a1.2
      have a3 := dite_peel a2.2
      have a4 := dite_peel a3.2
      have a5 := dite_peel a4.2
      have a6 := dite_peel a5.2
      have c := a6.1
      have wc := wrap h_caller_dom
      have l1 : aFxWrap 1 = 1 := rfl
      have l2 : aFxWrap 2 = 2 := rfl
      simp only [Bool.or_eq_true, decide_eq_true_eq] at c
      omega
  . intro hh hk
    cases hr : OsUiAccessExtracted.os_ui_access_os_ui_layer_allowed_core_typed kind layer holder q with
    | false => rfl
    | true =>
      exfalso
      unfold OsUiAccessExtracted.os_ui_access_os_ui_layer_allowed_core_typed at hr
      have a1 := dite_peel hr
      have a2 := dite_peel a1.2
      have a3 := dite_peel a2.2
      have a4 := dite_peel a3.2
      have a5 := dite_peel a4.2
      have c := a5.1
      have w1 := wrap h_kind
      have w2 := wrap h_layer
      have w3 := wrap h_holder
      have l0 : aFxWrap 0 = 0 := rfl
      have l1 : aFxWrap 1 = 1 := rfl
      have l2 : aFxWrap 2 = 2 := rfl
      have l3 : aFxWrap 3 = 3 := rfl
      have l4 : aFxWrap 4 = 4 := rfl
      have l5 : aFxWrap 5 = 5 := rfl
      simp only [OsUiAccessExtracted.os_ui_access_os_ui_layer_table_p_typed, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at c
      omega
  . intro hn
    cases hg : os_whole_access_os_wc_held_gate_p_typed 5 caller_dom held with
    | false => rfl
    | true =>
      exfalso
      have g := gate_elim (fix_of (by decide) (by decide)) h_caller_dom h_held hg
      omega

-- ===========================================================================
-- 7. W3: revocation coherence at the commit point
-- ===========================================================================

-- One Root 6 participant in linear form: a set bit binds the cap to the live counters and the caller incarnation,
-- a clear bit requires the zero sentinel and valid live counters.
def partR (bit subs b o g e s lb le ls cd cg : Int) : Prop :=
  (aFxAndInt subs bit = bit /\ b = lb /\ 1 <= b /\ b <= 4503599627370495 /\ o = cd /\ 1 <= o /\ o <= 4503599627370495 /\ g = cg /\
    1 <= g /\ g <= 4503599627370495 /\ e = le /\ 1 <= e /\ e <= 4503599627370495 /\ s = ls /\ 1 <= s /\ s <= 4503599627370495) \/
  (Not (aFxAndInt subs bit = bit) /\ b = 0 /\ o = 0 /\ g = 0 /\ e = 0 /\ s = 0 /\ 1 <= lb /\ lb <= 4503599627370495 /\
    1 <= le /\ le <= 4503599627370495 /\ 1 <= ls /\ ls <= 4503599627370495)

-- Root 6 in linear form.
def cohR (subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep : Int) : Prop :=
  0 <= subs /\ subs <= 15 /\ 1 <= caller_dom /\ caller_dom <= 4503599627370495 /\ 1 <= caller_gen /\ caller_gen <= 4503599627370495 /\
  1 <= live_boot /\ live_boot <= 4503599627370495 /\ launch_boot = live_boot /\ launch_gen = caller_gen /\
  partR 1 subs fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep caller_dom caller_gen /\
  partR 2 subs net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep caller_dom caller_gen /\
  partR 4 subs ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep caller_dom caller_gen /\
  partR 8 subs dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep caller_dom caller_gen

-- Root 6 participant FS: its subsystem's lifecycle root on the live counters, or the absent sentinel.
theorem fs_part_iff
    (subs caller_dom caller_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep
    live_fs_slot_ep : Int)
    (h_subs : inFix61 subs) (h_caller_dom : inFix61 caller_dom) (h_caller_gen : inFix61 caller_gen)
    (h_fs_boot : inFix61 fs_boot) (h_fs_owner : inFix61 fs_owner) (h_fs_gen : inFix61 fs_gen) (h_fs_ep :
    inFix61 fs_ep) (h_fs_slot_ep : inFix61 fs_slot_ep) (h_live_fs_boot : inFix61 live_fs_boot) (h_live_fs_ep
    : inFix61 live_fs_ep) (h_live_fs_slot_ep : inFix61 live_fs_slot_ep) :
    os_whole_access_os_wc_fs_part_p_typed subs caller_dom caller_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep = true <->
    partR 1 subs fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep caller_dom caller_gen := by
  have wr_subs := wrap h_subs
  have wr_caller_dom := wrap h_caller_dom
  have wr_caller_gen := wrap h_caller_gen
  have wr_fs_boot := wrap h_fs_boot
  have wr_fs_owner := wrap h_fs_owner
  have wr_fs_gen := wrap h_fs_gen
  have wr_fs_ep := wrap h_fs_ep
  have wr_fs_slot_ep := wrap h_fs_slot_ep
  have wr_live_fs_boot := wrap h_live_fs_boot
  have wr_live_fs_ep := wrap h_live_fs_ep
  have wr_live_fs_slot_ep := wrap h_live_fs_slot_ep
  have wl0 : aFxWrap 0 = 0 := rfl
  have wl1 : aFxWrap 1 = 1 := rfl
  have wl2 : aFxWrap 2 = 2 := rfl
  have wl4 : aFxWrap 4 = 4 := rfl
  have wl8 : aFxWrap 8 = 8 := rfl
  have wl15 : aFxWrap 15 = 15 := rfl
  have wlm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have wa := wrap_and subs 1
  unfold partR
  simp only [os_whole_access_os_wc_fs_part_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_bool_eq_true]
  simp only [os_access_os_acc_lifecycle_ok_typed, os_whole_access_os_wc_absent_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_boot_access_os_ba_valid_id_p_typed, Bool.and_eq_true, decide_eq_true_eq, true_and, and_true]
  omega

-- Root 6 participant NET: its subsystem's lifecycle root on the live counters, or the absent sentinel.
theorem net_part_iff
    (subs caller_dom caller_gen net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep
    live_net_slot_ep : Int)
    (h_subs : inFix61 subs) (h_caller_dom : inFix61 caller_dom) (h_caller_gen : inFix61 caller_gen)
    (h_net_boot : inFix61 net_boot) (h_net_owner : inFix61 net_owner) (h_net_gen : inFix61 net_gen) (h_net_ep
    : inFix61 net_ep) (h_net_slot_ep : inFix61 net_slot_ep) (h_live_net_boot : inFix61 live_net_boot)
    (h_live_net_ep : inFix61 live_net_ep) (h_live_net_slot_ep : inFix61 live_net_slot_ep) :
    os_whole_access_os_wc_net_part_p_typed subs caller_dom caller_gen net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep = true <->
    partR 2 subs net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep caller_dom caller_gen := by
  have wr_subs := wrap h_subs
  have wr_caller_dom := wrap h_caller_dom
  have wr_caller_gen := wrap h_caller_gen
  have wr_net_boot := wrap h_net_boot
  have wr_net_owner := wrap h_net_owner
  have wr_net_gen := wrap h_net_gen
  have wr_net_ep := wrap h_net_ep
  have wr_net_slot_ep := wrap h_net_slot_ep
  have wr_live_net_boot := wrap h_live_net_boot
  have wr_live_net_ep := wrap h_live_net_ep
  have wr_live_net_slot_ep := wrap h_live_net_slot_ep
  have wl0 : aFxWrap 0 = 0 := rfl
  have wl1 : aFxWrap 1 = 1 := rfl
  have wl2 : aFxWrap 2 = 2 := rfl
  have wl4 : aFxWrap 4 = 4 := rfl
  have wl8 : aFxWrap 8 = 8 := rfl
  have wl15 : aFxWrap 15 = 15 := rfl
  have wlm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have wa := wrap_and subs 2
  unfold partR
  simp only [os_whole_access_os_wc_net_part_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_bool_eq_true]
  simp only [os_net_access_os_net_cap_live_nq_p_typed, os_whole_access_os_wc_absent_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_net_access_os_net_valid_id_p_typed, os_boot_access_os_ba_valid_id_p_typed, os_net_access_os_net_lease_ok_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_net_access_os_net_valid_ts_p_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_and, and_true,
    true_or, or_true]
  omega

-- Root 6 participant UI: its subsystem's lifecycle root on the live counters, or the absent sentinel.
theorem ui_part_iff
    (subs caller_dom caller_gen ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep
    live_ui_slot_ep : Int)
    (h_subs : inFix61 subs) (h_caller_dom : inFix61 caller_dom) (h_caller_gen : inFix61 caller_gen)
    (h_ui_boot : inFix61 ui_boot) (h_ui_owner : inFix61 ui_owner) (h_ui_gen : inFix61 ui_gen) (h_ui_ep :
    inFix61 ui_ep) (h_ui_slot_ep : inFix61 ui_slot_ep) (h_live_ui_boot : inFix61 live_ui_boot) (h_live_ui_ep
    : inFix61 live_ui_ep) (h_live_ui_slot_ep : inFix61 live_ui_slot_ep) :
    os_whole_access_os_wc_ui_part_p_typed subs caller_dom caller_gen ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep = true <->
    partR 4 subs ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep caller_dom caller_gen := by
  have wr_subs := wrap h_subs
  have wr_caller_dom := wrap h_caller_dom
  have wr_caller_gen := wrap h_caller_gen
  have wr_ui_boot := wrap h_ui_boot
  have wr_ui_owner := wrap h_ui_owner
  have wr_ui_gen := wrap h_ui_gen
  have wr_ui_ep := wrap h_ui_ep
  have wr_ui_slot_ep := wrap h_ui_slot_ep
  have wr_live_ui_boot := wrap h_live_ui_boot
  have wr_live_ui_ep := wrap h_live_ui_ep
  have wr_live_ui_slot_ep := wrap h_live_ui_slot_ep
  have wl0 : aFxWrap 0 = 0 := rfl
  have wl1 : aFxWrap 1 = 1 := rfl
  have wl2 : aFxWrap 2 = 2 := rfl
  have wl4 : aFxWrap 4 = 4 := rfl
  have wl8 : aFxWrap 8 = 8 := rfl
  have wl15 : aFxWrap 15 = 15 := rfl
  have wlm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have wa := wrap_and subs 4
  unfold partR
  simp only [os_whole_access_os_wc_ui_part_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_bool_eq_true]
  simp only [os_ui_access_os_ui_lifecycle_ok_typed, os_whole_access_os_wc_absent_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_boot_access_os_ba_valid_id_p_typed, Bool.and_eq_true, decide_eq_true_eq, true_and, and_true]
  omega

-- Root 6 participant DEV: its subsystem's lifecycle root on the live counters, or the absent sentinel.
theorem dev_part_iff
    (subs caller_dom caller_gen dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep
    live_dev_slot_ep : Int)
    (h_subs : inFix61 subs) (h_caller_dom : inFix61 caller_dom) (h_caller_gen : inFix61 caller_gen)
    (h_dev_boot : inFix61 dev_boot) (h_dev_owner : inFix61 dev_owner) (h_dev_gen : inFix61 dev_gen) (h_dev_ep
    : inFix61 dev_ep) (h_dev_slot_ep : inFix61 dev_slot_ep) (h_live_dev_boot : inFix61 live_dev_boot)
    (h_live_dev_ep : inFix61 live_dev_ep) (h_live_dev_slot_ep : inFix61 live_dev_slot_ep) :
    os_whole_access_os_wc_dev_part_p_typed subs caller_dom caller_gen dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep = true <->
    partR 8 subs dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep caller_dom caller_gen := by
  have wr_subs := wrap h_subs
  have wr_caller_dom := wrap h_caller_dom
  have wr_caller_gen := wrap h_caller_gen
  have wr_dev_boot := wrap h_dev_boot
  have wr_dev_owner := wrap h_dev_owner
  have wr_dev_gen := wrap h_dev_gen
  have wr_dev_ep := wrap h_dev_ep
  have wr_dev_slot_ep := wrap h_dev_slot_ep
  have wr_live_dev_boot := wrap h_live_dev_boot
  have wr_live_dev_ep := wrap h_live_dev_ep
  have wr_live_dev_slot_ep := wrap h_live_dev_slot_ep
  have wl0 : aFxWrap 0 = 0 := rfl
  have wl1 : aFxWrap 1 = 1 := rfl
  have wl2 : aFxWrap 2 = 2 := rfl
  have wl4 : aFxWrap 4 = 4 := rfl
  have wl8 : aFxWrap 8 = 8 := rfl
  have wl15 : aFxWrap 15 = 15 := rfl
  have wlm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have wa := wrap_and subs 8
  unfold partR
  simp only [os_whole_access_os_wc_dev_part_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_bool_eq_true]
  simp only [os_dev_access_os_dev_lifecycle_ok_typed, os_whole_access_os_wc_absent_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_dev_access_id_p_typed, os_boot_access_os_ba_valid_id_p_typed, os_dev_access_lease_ok_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_dev_access_nat_p_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_and, and_true,
    true_or, or_true]
  omega

-- Root 6 characterized by cohR.
theorem coherent_iff
    (subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep
    live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot
    live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep
    live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep
    : Int)
    (h_subs : inFix61 subs) (h_caller_dom : inFix61 caller_dom) (h_caller_gen : inFix61 caller_gen)
    (h_live_boot : inFix61 live_boot) (h_launch_boot : inFix61 launch_boot) (h_launch_gen : inFix61
    launch_gen) (h_fs_boot : inFix61 fs_boot) (h_fs_owner : inFix61 fs_owner) (h_fs_gen : inFix61 fs_gen)
    (h_fs_ep : inFix61 fs_ep) (h_fs_slot_ep : inFix61 fs_slot_ep) (h_live_fs_boot : inFix61 live_fs_boot)
    (h_live_fs_ep : inFix61 live_fs_ep) (h_live_fs_slot_ep : inFix61 live_fs_slot_ep) (h_net_boot : inFix61
    net_boot) (h_net_owner : inFix61 net_owner) (h_net_gen : inFix61 net_gen) (h_net_ep : inFix61 net_ep)
    (h_net_slot_ep : inFix61 net_slot_ep) (h_live_net_boot : inFix61 live_net_boot) (h_live_net_ep : inFix61
    live_net_ep) (h_live_net_slot_ep : inFix61 live_net_slot_ep) (h_ui_boot : inFix61 ui_boot) (h_ui_owner :
    inFix61 ui_owner) (h_ui_gen : inFix61 ui_gen) (h_ui_ep : inFix61 ui_ep) (h_ui_slot_ep : inFix61
    ui_slot_ep) (h_live_ui_boot : inFix61 live_ui_boot) (h_live_ui_ep : inFix61 live_ui_ep)
    (h_live_ui_slot_ep : inFix61 live_ui_slot_ep) (h_dev_boot : inFix61 dev_boot) (h_dev_owner : inFix61
    dev_owner) (h_dev_gen : inFix61 dev_gen) (h_dev_ep : inFix61 dev_ep) (h_dev_slot_ep : inFix61
    dev_slot_ep) (h_live_dev_boot : inFix61 live_dev_boot) (h_live_dev_ep : inFix61 live_dev_ep)
    (h_live_dev_slot_ep : inFix61 live_dev_slot_ep) :
    os_whole_access_os_wc_coherent_p_typed subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep = true <->
    cohR subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep := by
  have wr_subs := wrap h_subs
  have wr_caller_dom := wrap h_caller_dom
  have wr_caller_gen := wrap h_caller_gen
  have wr_live_boot := wrap h_live_boot
  have wr_launch_boot := wrap h_launch_boot
  have wr_launch_gen := wrap h_launch_gen
  have wl0 : aFxWrap 0 = 0 := rfl
  have wl1 : aFxWrap 1 = 1 := rfl
  have wl15 : aFxWrap 15 = 15 := rfl
  have wlm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  unfold cohR
  simp only [os_whole_access_os_wc_coherent_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  rw [fs_part_iff subs caller_dom caller_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep h_subs h_caller_dom h_caller_gen h_fs_boot h_fs_owner h_fs_gen h_fs_ep h_fs_slot_ep h_live_fs_boot h_live_fs_ep h_live_fs_slot_ep,
    net_part_iff subs caller_dom caller_gen net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep h_subs h_caller_dom h_caller_gen h_net_boot h_net_owner h_net_gen h_net_ep h_net_slot_ep h_live_net_boot h_live_net_ep h_live_net_slot_ep,
    ui_part_iff subs caller_dom caller_gen ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep h_subs h_caller_dom h_caller_gen h_ui_boot h_ui_owner h_ui_gen h_ui_ep h_ui_slot_ep h_live_ui_boot h_live_ui_ep h_live_ui_slot_ep,
    dev_part_iff subs caller_dom caller_gen dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep h_subs h_caller_dom h_caller_gen h_dev_boot h_dev_owner h_dev_gen h_dev_ep h_dev_slot_ep h_live_dev_boot h_live_dev_ep h_live_dev_slot_ep]
  simp only [os_boot_access_os_ba_valid_id_p_typed, Bool.and_eq_true, decide_eq_true_eq]
  simp only [wr_subs, wr_caller_dom, wr_caller_gen, wr_live_boot, wr_launch_boot, wr_launch_gen, wl0, wl1, wl15, wlm, ge_iff_le, and_assoc, iff_self]

-- A legal step of one subsystem's live triple.
def tripR (b e s b2 e2 s2 : Int) : Prop := b2 >= b /\ (b2 > b \/ (e2 >= e /\ s2 >= s))

-- Some component of one live triple strictly increases.
def upR (b e s b2 e2 s2 : Int) : Prop := b2 > b \/ e2 > e \/ s2 > s

-- A valid id.
def vid (x : Int) : Prop := 1 <= x /\ x <= 4503599627370495

-- Root 7 in linear form.
def stepR (boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 : Int) : Prop :=
  vid boot /\ vid gen /\ vid boot2 /\ vid gen2 /\
  vid fb /\ vid fe /\ vid fs /\ vid fb2 /\ vid fe2 /\ vid fs2 /\ vid nb /\ vid ne /\ vid ns /\ vid nb2 /\ vid ne2 /\ vid ns2 /\
  vid ub /\ vid ue /\ vid us /\ vid ub2 /\ vid ue2 /\ vid us2 /\ vid db /\ vid de /\ vid ds /\ vid db2 /\ vid de2 /\ vid ds2 /\
  boot2 >= boot /\ (boot2 > boot \/ gen2 >= gen) /\
  tripR fb fe fs fb2 fe2 fs2 /\ tripR nb ne ns nb2 ne2 ns2 /\ tripR ub ue us ub2 ue2 us2 /\ tripR db de ds db2 de2 ds2

theorem step_iff
    (boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2
    : Int)
    (h_boot : inFix61 boot) (h_gen : inFix61 gen) (h_fb : inFix61 fb) (h_fe : inFix61 fe) (h_fs : inFix61 fs)
    (h_nb : inFix61 nb) (h_ne : inFix61 ne) (h_ns : inFix61 ns) (h_ub : inFix61 ub) (h_ue : inFix61 ue) (h_us
    : inFix61 us) (h_db : inFix61 db) (h_de : inFix61 de) (h_ds : inFix61 ds) (h_boot2 : inFix61 boot2)
    (h_gen2 : inFix61 gen2) (h_fb2 : inFix61 fb2) (h_fe2 : inFix61 fe2) (h_fs2 : inFix61 fs2) (h_nb2 :
    inFix61 nb2) (h_ne2 : inFix61 ne2) (h_ns2 : inFix61 ns2) (h_ub2 : inFix61 ub2) (h_ue2 : inFix61 ue2)
    (h_us2 : inFix61 us2) (h_db2 : inFix61 db2) (h_de2 : inFix61 de2) (h_ds2 : inFix61 ds2) :
    os_whole_access_os_wc_epoch_step_ok_typed boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 = true <->
    stepR boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 := by
  have wr_boot := wrap h_boot
  have wr_gen := wrap h_gen
  have wr_fb := wrap h_fb
  have wr_fe := wrap h_fe
  have wr_fs := wrap h_fs
  have wr_nb := wrap h_nb
  have wr_ne := wrap h_ne
  have wr_ns := wrap h_ns
  have wr_ub := wrap h_ub
  have wr_ue := wrap h_ue
  have wr_us := wrap h_us
  have wr_db := wrap h_db
  have wr_de := wrap h_de
  have wr_ds := wrap h_ds
  have wr_boot2 := wrap h_boot2
  have wr_gen2 := wrap h_gen2
  have wr_fb2 := wrap h_fb2
  have wr_fe2 := wrap h_fe2
  have wr_fs2 := wrap h_fs2
  have wr_nb2 := wrap h_nb2
  have wr_ne2 := wrap h_ne2
  have wr_ns2 := wrap h_ns2
  have wr_ub2 := wrap h_ub2
  have wr_ue2 := wrap h_ue2
  have wr_us2 := wrap h_us2
  have wr_db2 := wrap h_db2
  have wr_de2 := wrap h_de2
  have wr_ds2 := wrap h_ds2
  have wl1 : aFxWrap 1 = 1 := rfl
  have wlm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  unfold stepR tripR vid
  simp only [os_whole_access_os_wc_epoch_step_ok_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_whole_access_os_wc_triple_valid_p_typed, os_whole_access_os_wc_triple_step_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_boot_access_os_ba_valid_id_p_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  simp only [wr_boot, wr_gen, wr_fb, wr_fe, wr_fs, wr_nb, wr_ne, wr_ns, wr_ub, wr_ue, wr_us, wr_db, wr_de, wr_ds, wr_boot2, wr_gen2, wr_fb2, wr_fe2, wr_fs2, wr_nb2, wr_ne2, wr_ns2, wr_ub2, wr_ue2, wr_us2, wr_db2, wr_de2, wr_ds2, wl1, wlm, ge_iff_le, gt_iff_lt, and_assoc, or_assoc, iff_self]

-- Root 8 in linear form.
def revR (subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 : Int) : Prop :=
  0 <= subs /\ subs <= 15 /\ stepR boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 /\
  (boot2 > boot \/ gen2 > gen \/ (aFxAndInt subs 1 = 1 /\ upR fb fe fs fb2 fe2 fs2) \/
    (aFxAndInt subs 2 = 2 /\ upR nb ne ns nb2 ne2 ns2) \/ (aFxAndInt subs 4 = 4 /\ upR ub ue us ub2 ue2 us2) \/
    (aFxAndInt subs 8 = 8 /\ upR db de ds db2 de2 ds2))

theorem revokes_iff
    (subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 : Int) (h_subs : inFix61 subs)
    (h_boot : inFix61 boot) (h_gen : inFix61 gen) (h_fb : inFix61 fb) (h_fe : inFix61 fe) (h_fs : inFix61 fs)
    (h_nb : inFix61 nb) (h_ne : inFix61 ne) (h_ns : inFix61 ns) (h_ub : inFix61 ub) (h_ue : inFix61 ue) (h_us
    : inFix61 us) (h_db : inFix61 db) (h_de : inFix61 de) (h_ds : inFix61 ds) (h_boot2 : inFix61 boot2)
    (h_gen2 : inFix61 gen2) (h_fb2 : inFix61 fb2) (h_fe2 : inFix61 fe2) (h_fs2 : inFix61 fs2) (h_nb2 :
    inFix61 nb2) (h_ne2 : inFix61 ne2) (h_ns2 : inFix61 ns2) (h_ub2 : inFix61 ub2) (h_ue2 : inFix61 ue2)
    (h_us2 : inFix61 us2) (h_db2 : inFix61 db2) (h_de2 : inFix61 de2) (h_ds2 : inFix61 ds2) :
    os_whole_access_os_wc_epoch_revokes_p_typed subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 = true <->
    revR subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 := by
  have wr_subs := wrap h_subs
  have wr_boot := wrap h_boot
  have wr_gen := wrap h_gen
  have wr_fb := wrap h_fb
  have wr_fe := wrap h_fe
  have wr_fs := wrap h_fs
  have wr_nb := wrap h_nb
  have wr_ne := wrap h_ne
  have wr_ns := wrap h_ns
  have wr_ub := wrap h_ub
  have wr_ue := wrap h_ue
  have wr_us := wrap h_us
  have wr_db := wrap h_db
  have wr_de := wrap h_de
  have wr_ds := wrap h_ds
  have wr_boot2 := wrap h_boot2
  have wr_gen2 := wrap h_gen2
  have wr_fb2 := wrap h_fb2
  have wr_fe2 := wrap h_fe2
  have wr_fs2 := wrap h_fs2
  have wr_nb2 := wrap h_nb2
  have wr_ne2 := wrap h_ne2
  have wr_ns2 := wrap h_ns2
  have wr_ub2 := wrap h_ub2
  have wr_ue2 := wrap h_ue2
  have wr_us2 := wrap h_us2
  have wr_db2 := wrap h_db2
  have wr_de2 := wrap h_de2
  have wr_ds2 := wrap h_ds2
  have wl0 : aFxWrap 0 = 0 := rfl
  have wl1 : aFxWrap 1 = 1 := rfl
  have wl2 : aFxWrap 2 = 2 := rfl
  have wl4 : aFxWrap 4 = 4 := rfl
  have wl8 : aFxWrap 8 = 8 := rfl
  have wl15 : aFxWrap 15 = 15 := rfl
  have a1 := wrap_and subs 1
  have a2 := wrap_and subs 2
  have a4 := wrap_and subs 4
  have a8 := wrap_and subs 8
  unfold revR upR
  simp only [os_whole_access_os_wc_epoch_revokes_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  rw [step_iff boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 h_boot h_gen h_fb h_fe h_fs h_nb h_ne h_ns h_ub h_ue h_us h_db h_de h_ds h_boot2 h_gen2 h_fb2 h_fe2 h_fs2 h_nb2 h_ne2 h_ns2 h_ub2 h_ue2 h_us2 h_db2 h_de2 h_ds2]
  simp only [ite_then_true_eq_true]
  simp only [ite_else_false_eq_true]
  simp only [os_whole_access_os_wc_triple_up_p_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  . intro h
    have x1 := h.1
    have x2 := h.2.1
    have x4 := h.2.2.2
    refine And.intro (by omega) (And.intro (by omega) (And.intro h.2.2.1 (by omega)))
  . intro h
    have x1 := h.1
    have x2 := h.2.1
    have x4 := h.2.2.2
    refine And.intro (by omega) (And.intro (by omega) (And.intro h.2.2.1 (by omega)))

-- Root 9 admitting: Boot Root 14 admits and the incarnation generation strictly advances.
theorem launch_record_elim
    (digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso sip_verified
     quarantined scope lock_state tier_code tier_mask trust_class install_classes live_boot prev_gen new_gen : Int)
    (h_prev_gen : inFix61 prev_gen) (h_new_gen : inFix61 new_gen)
    (h : os_whole_access_os_wc_launch_record_ok_typed digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn
      os_svn arch_bit entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class
      install_classes live_boot prev_gen new_gen = true) :
    os_boot_access_os_ba_launch_ok_typed digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit
      entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes = true /\
    new_gen > prev_gen := by
  unfold os_whole_access_os_wc_launch_record_ok_typed at h
  have a1 := dite_peel h
  have a2 := dite_peel a1.2
  have a3 := dite_peel a2.2
  have a4 := dite_peel a3.2
  have c := a4.2
  simp only [decide_eq_true_eq, wrap h_prev_gen, wrap h_new_gen] at c
  exact And.intro a4.1 c

-- Per participant: a coherent cap at L' stays coherent at L when the step L -> L' was legal and the snapshot
-- counters do not exceed L's.
theorem partR_back (bit subs b o g e s lb le ls mb me ms cd lg : Int)
    (hp : partR bit subs b o g e s mb me ms cd lg) (ht : tripR lb le ls mb me ms)
    (hle : aFxAndInt subs bit = bit -> b <= lb /\ e <= le /\ s <= ls) (hv : vid lb /\ vid le /\ vid ls) :
    partR bit subs b o g e s lb le ls cd lg := by
  unfold partR at hp |-
  unfold tripR at ht
  unfold vid at hv
  omega

-- Per participant: a coherent cap at L is incoherent at L' when the participant's triple strictly increased.
theorem partR_revoke (bit subs b o g e s lb le ls mb me ms cd lg mg : Int)
    (hp : partR bit subs b o g e s lb le ls cd lg) (hq : partR bit subs b o g e s mb me ms cd mg)
    (hb : aFxAndInt subs bit = bit) (hu : upR lb le ls mb me ms) : False := by
  unfold partR at hp hq
  unfold upR at hu
  omega

theorem W3a_shared_identity
    (subs cd launch_boot launch_gen sfb sfo sfg sfe sfs snb sno sng sne sns sub suo sug sue sus sdb sdo sdg
    sde sds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds : Int)
    (h_subs : inFix61 subs) (h_cd : inFix61 cd) (h_launch_boot : inFix61 launch_boot) (h_launch_gen : inFix61
    launch_gen) (h_sfb : inFix61 sfb) (h_sfo : inFix61 sfo) (h_sfg : inFix61 sfg) (h_sfe : inFix61 sfe)
    (h_sfs : inFix61 sfs) (h_snb : inFix61 snb) (h_sno : inFix61 sno) (h_sng : inFix61 sng) (h_sne : inFix61
    sne) (h_sns : inFix61 sns) (h_sub : inFix61 sub) (h_suo : inFix61 suo) (h_sug : inFix61 sug) (h_sue :
    inFix61 sue) (h_sus : inFix61 sus) (h_sdb : inFix61 sdb) (h_sdo : inFix61 sdo) (h_sdg : inFix61 sdg)
    (h_sde : inFix61 sde) (h_sds : inFix61 sds) (h_lb : inFix61 lb) (h_lg : inFix61 lg) (h_lfb : inFix61 lfb)
    (h_lfe : inFix61 lfe) (h_lfs : inFix61 lfs) (h_lnb : inFix61 lnb) (h_lne : inFix61 lne) (h_lns : inFix61
    lns) (h_lub : inFix61 lub) (h_lue : inFix61 lue) (h_lus : inFix61 lus) (h_ldb : inFix61 ldb) (h_lde :
    inFix61 lde) (h_lds : inFix61 lds)
    (h : os_whole_access_os_wc_coherent_p_typed subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds = true) :
    launch_boot = lb /\ launch_gen = lg /\
    partR 1 subs sfb sfo sfg sfe sfs lfb lfe lfs cd lg /\ partR 2 subs snb sno sng sne sns lnb lne lns cd lg /\
    partR 4 subs sub suo sug sue sus lub lue lus cd lg /\ partR 8 subs sdb sdo sdg sde sds ldb lde lds cd lg := by
  have c := (coherent_iff subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds h_subs h_cd h_lg h_lb h_launch_boot h_launch_gen h_sfb h_sfo h_sfg h_sfe h_sfs h_lfb h_lfe h_lfs h_snb h_sno h_sng h_sne h_sns h_lnb h_lne h_lns h_sub h_suo h_sug h_sue h_sus h_lub h_lue h_lus h_sdb h_sdo h_sdg h_sde h_sds h_ldb h_lde h_lds).mp h
  unfold cohR at c
  exact And.intro c.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2)

theorem W3b_stale_stamp_denied
    (subs cd launch_boot launch_gen sfb sfo sfg sfe sfs snb sno sng sne sns sub suo sug sue sus sdb sdo sdg
    sde sds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds : Int)
    (h_subs : inFix61 subs) (h_cd : inFix61 cd) (h_launch_boot : inFix61 launch_boot) (h_launch_gen : inFix61
    launch_gen) (h_sfb : inFix61 sfb) (h_sfo : inFix61 sfo) (h_sfg : inFix61 sfg) (h_sfe : inFix61 sfe)
    (h_sfs : inFix61 sfs) (h_snb : inFix61 snb) (h_sno : inFix61 sno) (h_sng : inFix61 sng) (h_sne : inFix61
    sne) (h_sns : inFix61 sns) (h_sub : inFix61 sub) (h_suo : inFix61 suo) (h_sug : inFix61 sug) (h_sue :
    inFix61 sue) (h_sus : inFix61 sus) (h_sdb : inFix61 sdb) (h_sdo : inFix61 sdo) (h_sdg : inFix61 sdg)
    (h_sde : inFix61 sde) (h_sds : inFix61 sds) (h_lb : inFix61 lb) (h_lg : inFix61 lg) (h_lfb : inFix61 lfb)
    (h_lfe : inFix61 lfe) (h_lfs : inFix61 lfs) (h_lnb : inFix61 lnb) (h_lne : inFix61 lne) (h_lns : inFix61
    lns) (h_lub : inFix61 lub) (h_lue : inFix61 lue) (h_lus : inFix61 lus) (h_ldb : inFix61 ldb) (h_lde :
    inFix61 lde) (h_lds : inFix61 lds)
    (hb : Not (lb = launch_boot) \/ Not (lg = launch_gen) \/ (aFxAndInt subs 1 = 1 /\ Not (sfb = lfb)) \/
      (aFxAndInt subs 2 = 2 /\ Not (snb = lnb)) \/ (aFxAndInt subs 4 = 4 /\ Not (sub = lub)) \/
      (aFxAndInt subs 8 = 8 /\ Not (sdb = ldb))) :
    os_whole_access_os_wc_coherent_p_typed subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds = false := by
  cases hr : os_whole_access_os_wc_coherent_p_typed subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds with
  | false => rfl
  | true =>
    exfalso
    have c := W3a_shared_identity subs cd launch_boot launch_gen sfb sfo sfg sfe sfs snb sno sng sne sns sub suo sug sue sus sdb sdo sdg sde sds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds
      h_subs h_cd h_launch_boot h_launch_gen h_sfb h_sfo h_sfg h_sfe h_sfs h_snb h_sno h_sng h_sne h_sns h_sub h_suo h_sug h_sue h_sus h_sdb h_sdo h_sdg h_sde h_sds h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds hr
    unfold partR at c
    omega

theorem W3c_no_resurrection
    (subs cd launch_boot launch_gen sfb sfo sfg sfe sfs snb sno sng sne sns sub suo sug sue sus sdb sdo sdg
    sde sds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus
    mdb mde mds : Int)
    (h_subs : inFix61 subs) (h_cd : inFix61 cd) (h_launch_boot : inFix61 launch_boot) (h_launch_gen : inFix61
    launch_gen) (h_sfb : inFix61 sfb) (h_sfo : inFix61 sfo) (h_sfg : inFix61 sfg) (h_sfe : inFix61 sfe)
    (h_sfs : inFix61 sfs) (h_snb : inFix61 snb) (h_sno : inFix61 sno) (h_sng : inFix61 sng) (h_sne : inFix61
    sne) (h_sns : inFix61 sns) (h_sub : inFix61 sub) (h_suo : inFix61 suo) (h_sug : inFix61 sug) (h_sue :
    inFix61 sue) (h_sus : inFix61 sus) (h_sdb : inFix61 sdb) (h_sdo : inFix61 sdo) (h_sdg : inFix61 sdg)
    (h_sde : inFix61 sde) (h_sds : inFix61 sds) (h_lb : inFix61 lb) (h_lg : inFix61 lg) (h_lfb : inFix61 lfb)
    (h_lfe : inFix61 lfe) (h_lfs : inFix61 lfs) (h_lnb : inFix61 lnb) (h_lne : inFix61 lne) (h_lns : inFix61
    lns) (h_lub : inFix61 lub) (h_lue : inFix61 lue) (h_lus : inFix61 lus) (h_ldb : inFix61 ldb) (h_lde :
    inFix61 lde) (h_lds : inFix61 lds) (h_mb : inFix61 mb) (h_mg : inFix61 mg) (h_mfb : inFix61 mfb) (h_mfe :
    inFix61 mfe) (h_mfs : inFix61 mfs) (h_mnb : inFix61 mnb) (h_mne : inFix61 mne) (h_mns : inFix61 mns)
    (h_mub : inFix61 mub) (h_mue : inFix61 mue) (h_mus : inFix61 mus) (h_mdb : inFix61 mdb) (h_mde : inFix61
    mde) (h_mds : inFix61 mds)
    (hs : os_whole_access_os_wc_epoch_step_ok_typed lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds = true)
    (hf : aFxAndInt subs 1 = 1 -> sfb <= lfb /\ sfe <= lfe /\ sfs <= lfs)
    (hn : aFxAndInt subs 2 = 2 -> snb <= lnb /\ sne <= lne /\ sns <= lns)
    (hu : aFxAndInt subs 4 = 4 -> sub <= lub /\ sue <= lue /\ sus <= lus)
    (hd : aFxAndInt subs 8 = 8 -> sdb <= ldb /\ sde <= lde /\ sds <= lds)
    (hlb : launch_boot <= lb) (hlg : launch_gen <= lg)
    (h : os_whole_access_os_wc_coherent_p_typed subs cd mg mb launch_boot launch_gen sfb sfo sfg sfe sfs mfb mfe mfs snb sno sng sne sns mnb mne mns sub suo sug sue sus mub mue mus sdb sdo sdg sde sds mdb mde mds = true) :
    os_whole_access_os_wc_coherent_p_typed subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds = true := by
  have st := (step_iff lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds h_mb h_mg h_mfb h_mfe h_mfs h_mnb h_mne h_mns h_mub h_mue h_mus h_mdb h_mde h_mds).mp hs
  have c := (coherent_iff subs cd mg mb launch_boot launch_gen sfb sfo sfg sfe sfs mfb mfe mfs snb sno sng sne sns mnb mne mns sub suo sug sue sus mub mue mus sdb sdo sdg sde sds mdb mde mds h_subs h_cd h_mg h_mb h_launch_boot h_launch_gen h_sfb h_sfo h_sfg h_sfe h_sfs h_mfb h_mfe h_mfs h_snb h_sno h_sng h_sne h_sns h_mnb h_mne h_mns h_sub h_suo h_sug h_sue h_sus h_mub h_mue h_mus h_sdb h_sdo h_sdg h_sde h_sds h_mdb h_mde h_mds).mp h
  unfold stepR at st
  unfold cohR at c
  have eb : lb = mb := by omega
  have eg : lg = mg := by unfold tripR at st; omega
  apply (coherent_iff subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds h_subs h_cd h_lg h_lb h_launch_boot h_launch_gen h_sfb h_sfo h_sfg h_sfe h_sfs h_lfb h_lfe h_lfs h_snb h_sno h_sng h_sne h_sns h_lnb h_lne h_lns h_sub h_suo h_sug h_sue h_sus h_lub h_lue h_lus h_sdb h_sdo h_sdg h_sde h_sds h_ldb h_lde h_lds).mpr
  unfold cohR
  rw [<- eg] at c
  refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
    (And.intro (by omega) (And.intro (by unfold vid at st; omega) (And.intro (by unfold vid at st; omega) (And.intro (by omega)
    (And.intro (by omega) ?_)))))))))
  refine And.intro (partR_back 1 subs sfb sfo sfg sfe sfs lfb lfe lfs mfb mfe mfs cd lg c.2.2.2.2.2.2.2.2.2.2.1
    st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf
    (And.intro st.2.2.2.2.1 (And.intro st.2.2.2.2.2.1 st.2.2.2.2.2.2.1))) ?_
  refine And.intro (partR_back 2 subs snb sno sng sne sns lnb lne lns mnb mne mns cd lg c.2.2.2.2.2.2.2.2.2.2.2.1
    st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hn
    (And.intro st.2.2.2.2.2.2.2.2.2.2.1 (And.intro st.2.2.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.2.2.1))) ?_
  refine And.intro (partR_back 4 subs sub suo sug sue sus lub lue lus mub mue mus cd lg c.2.2.2.2.2.2.2.2.2.2.2.2.1
    st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu
    (And.intro st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))) ?_
  exact partR_back 8 subs sdb sdo sdg sde sds ldb lde lds mdb mde mds cd lg c.2.2.2.2.2.2.2.2.2.2.2.2.2
    st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hd
    (And.intro st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

theorem W3d_recheck_after_revocation_fails
    (subs cd launch_boot launch_gen sfb sfo sfg sfe sfs snb sno sng sne sns sub suo sug sue sus sdb sdo sdg
    sde sds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus
    mdb mde mds : Int)
    (h_subs : inFix61 subs) (h_cd : inFix61 cd) (h_launch_boot : inFix61 launch_boot) (h_launch_gen : inFix61
    launch_gen) (h_sfb : inFix61 sfb) (h_sfo : inFix61 sfo) (h_sfg : inFix61 sfg) (h_sfe : inFix61 sfe)
    (h_sfs : inFix61 sfs) (h_snb : inFix61 snb) (h_sno : inFix61 sno) (h_sng : inFix61 sng) (h_sne : inFix61
    sne) (h_sns : inFix61 sns) (h_sub : inFix61 sub) (h_suo : inFix61 suo) (h_sug : inFix61 sug) (h_sue :
    inFix61 sue) (h_sus : inFix61 sus) (h_sdb : inFix61 sdb) (h_sdo : inFix61 sdo) (h_sdg : inFix61 sdg)
    (h_sde : inFix61 sde) (h_sds : inFix61 sds) (h_lb : inFix61 lb) (h_lg : inFix61 lg) (h_lfb : inFix61 lfb)
    (h_lfe : inFix61 lfe) (h_lfs : inFix61 lfs) (h_lnb : inFix61 lnb) (h_lne : inFix61 lne) (h_lns : inFix61
    lns) (h_lub : inFix61 lub) (h_lue : inFix61 lue) (h_lus : inFix61 lus) (h_ldb : inFix61 ldb) (h_lde :
    inFix61 lde) (h_lds : inFix61 lds) (h_mb : inFix61 mb) (h_mg : inFix61 mg) (h_mfb : inFix61 mfb) (h_mfe :
    inFix61 mfe) (h_mfs : inFix61 mfs) (h_mnb : inFix61 mnb) (h_mne : inFix61 mne) (h_mns : inFix61 mns)
    (h_mub : inFix61 mub) (h_mue : inFix61 mue) (h_mus : inFix61 mus) (h_mdb : inFix61 mdb) (h_mde : inFix61
    mde) (h_mds : inFix61 mds)
    (h : os_whole_access_os_wc_coherent_p_typed subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds = true)
    (hr : os_whole_access_os_wc_epoch_revokes_p_typed subs lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds = true) :
    os_whole_access_os_wc_coherent_p_typed subs cd mg mb launch_boot launch_gen sfb sfo sfg sfe sfs mfb mfe mfs snb sno sng sne sns mnb mne mns sub suo sug sue sus mub mue mus sdb sdo sdg sde sds mdb mde mds = false := by
  cases hm : os_whole_access_os_wc_coherent_p_typed subs cd mg mb launch_boot launch_gen sfb sfo sfg sfe sfs mfb mfe mfs snb sno sng sne sns mnb mne mns sub suo sug sue sus mub mue mus sdb sdo sdg sde sds mdb mde mds with
  | false => rfl
  | true =>
    exfalso
    have rv := (revokes_iff subs lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds h_subs h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds h_mb h_mg h_mfb h_mfe h_mfs h_mnb h_mne h_mns h_mub h_mue h_mus h_mdb h_mde h_mds).mp hr
    have c := (coherent_iff subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds h_subs h_cd h_lg h_lb h_launch_boot h_launch_gen h_sfb h_sfo h_sfg h_sfe h_sfs h_lfb h_lfe h_lfs h_snb h_sno h_sng h_sne h_sns h_lnb h_lne h_lns h_sub h_suo h_sug h_sue h_sus h_lub h_lue h_lus h_sdb h_sdo h_sdg h_sde h_sds h_ldb h_lde h_lds).mp h
    have d := (coherent_iff subs cd mg mb launch_boot launch_gen sfb sfo sfg sfe sfs mfb mfe mfs snb sno sng sne sns mnb mne mns sub suo sug sue sus mub mue mus sdb sdo sdg sde sds mdb mde mds h_subs h_cd h_mg h_mb h_launch_boot h_launch_gen h_sfb h_sfo h_sfg h_sfe h_sfs h_mfb h_mfe h_mfs h_snb h_sno h_sng h_sne h_sns h_mnb h_mne h_mns h_sub h_suo h_sug h_sue h_sus h_mub h_mue h_mus h_sdb h_sdo h_sdg h_sde h_sds h_mdb h_mde h_mds).mp hm
    unfold revR at rv
    unfold cohR at c d
    have g := rv.2.2.2
    cases g with
    | inl x => omega
    | inr g => cases g with
      | inl x => omega
      | inr g => cases g with
        | inl x => exact partR_revoke 1 subs sfb sfo sfg sfe sfs lfb lfe lfs mfb mfe mfs cd lg mg c.2.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.1 x.1 x.2
        | inr g => cases g with
          | inl x => exact partR_revoke 2 subs snb sno sng sne sns lnb lne lns mnb mne mns cd lg mg c.2.2.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.2.1 x.1 x.2
          | inr g => cases g with
            | inl x => exact partR_revoke 4 subs sub suo sug sue sus lub lue lus mub mue mus cd lg mg c.2.2.2.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.2.2.1 x.1 x.2
            | inr x => exact partR_revoke 8 subs sdb sdo sdg sde sds ldb lde lds mdb mde mds cd lg mg c.2.2.2.2.2.2.2.2.2.2.2.2.2 d.2.2.2.2.2.2.2.2.2.2.2.2.2 x.1 x.2

theorem tripR_trans (a b c a2 b2 c2 a3 b3 c3 : Int) (h1 : tripR a b c a2 b2 c2) (h2 : tripR a2 b2 c2 a3 b3 c3) :
    tripR a b c a3 b3 c3 := by
  unfold tripR at h1 h2 |-
  omega

theorem W3e_step_preorder
    (lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde
    mds nb ng nfb nfe nfs nnb nne nns nub nue nus ndb nde nds : Int)
    (h_lb : inFix61 lb) (h_lg : inFix61 lg) (h_lfb : inFix61 lfb) (h_lfe : inFix61 lfe) (h_lfs : inFix61 lfs)
    (h_lnb : inFix61 lnb) (h_lne : inFix61 lne) (h_lns : inFix61 lns) (h_lub : inFix61 lub) (h_lue : inFix61
    lue) (h_lus : inFix61 lus) (h_ldb : inFix61 ldb) (h_lde : inFix61 lde) (h_lds : inFix61 lds) (h_mb :
    inFix61 mb) (h_mg : inFix61 mg) (h_mfb : inFix61 mfb) (h_mfe : inFix61 mfe) (h_mfs : inFix61 mfs) (h_mnb
    : inFix61 mnb) (h_mne : inFix61 mne) (h_mns : inFix61 mns) (h_mub : inFix61 mub) (h_mue : inFix61 mue)
    (h_mus : inFix61 mus) (h_mdb : inFix61 mdb) (h_mde : inFix61 mde) (h_mds : inFix61 mds) (h_nb : inFix61
    nb) (h_ng : inFix61 ng) (h_nfb : inFix61 nfb) (h_nfe : inFix61 nfe) (h_nfs : inFix61 nfs) (h_nnb :
    inFix61 nnb) (h_nne : inFix61 nne) (h_nns : inFix61 nns) (h_nub : inFix61 nub) (h_nue : inFix61 nue)
    (h_nus : inFix61 nus) (h_ndb : inFix61 ndb) (h_nde : inFix61 nde) (h_nds : inFix61 nds) :
    (vid lb /\ vid lg /\ vid lfb /\ vid lfe /\ vid lfs /\ vid lnb /\ vid lne /\ vid lns /\ vid lub /\ vid lue /\ vid lus /\
      vid ldb /\ vid lde /\ vid lds -> os_whole_access_os_wc_epoch_step_ok_typed lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds = true) /\
    (os_whole_access_os_wc_epoch_step_ok_typed lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds = true ->
      os_whole_access_os_wc_epoch_step_ok_typed mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds nb ng nfb nfe nfs nnb nne nns nub nue nus ndb nde nds = true ->
      os_whole_access_os_wc_epoch_step_ok_typed lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds nb ng nfb nfe nfs nnb nne nns nub nue nus ndb nde nds = true) := by
  apply And.intro
  . intro hv
    apply (step_iff lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds).mpr
    unfold stepR tripR
    unfold vid at hv |-
    omega
  . intro h1 h2
    have s1 := (step_iff lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds h_mb h_mg h_mfb h_mfe h_mfs h_mnb h_mne h_mns h_mub h_mue h_mus h_mdb h_mde h_mds).mp h1
    have s2 := (step_iff mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds nb ng nfb nfe nfs nnb nne nns nub nue nus ndb nde nds h_mb h_mg h_mfb h_mfe h_mfs h_mnb h_mne h_mns h_mub h_mue h_mus h_mdb h_mde h_mds h_nb h_ng h_nfb h_nfe h_nfs h_nnb h_nne h_nns h_nub h_nue h_nus h_ndb h_nde h_nds).mp h2
    apply (step_iff lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds nb ng nfb nfe nfs nnb nne nns nub nue nus ndb nde nds h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds h_nb h_ng h_nfb h_nfe h_nfs h_nnb h_nne h_nns h_nub h_nue h_nus h_ndb h_nde h_nds).mpr
    unfold stepR at s1 s2 |-
    refine And.intro s1.1 (And.intro s1.2.1 (And.intro s2.2.2.1 (And.intro s2.2.2.2.1 ?_)))
    refine And.intro s1.2.2.2.2.1 (And.intro s1.2.2.2.2.2.1 (And.intro s1.2.2.2.2.2.2.1 ?_))
    refine And.intro s2.2.2.2.2.2.2.2.1 (And.intro s2.2.2.2.2.2.2.2.2.1 (And.intro s2.2.2.2.2.2.2.2.2.2.1 ?_))
    refine And.intro s1.2.2.2.2.2.2.2.2.2.2.1 (And.intro s1.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro s1.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_))
    refine And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_))
    refine And.intro s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (And.intro s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_))
    refine And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_))
    refine And.intro s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (And.intro s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_))
    refine And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (And.intro s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_))
    have t1 := s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have t2 := s2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine And.intro (by omega) (And.intro (by unfold tripR at t1 t2; omega) ?_)
    refine And.intro (tripR_trans _ _ _ _ _ _ _ _ _ t1.2.2.1 t2.2.2.1) (And.intro (tripR_trans _ _ _ _ _ _ _ _ _ t1.2.2.2.1 t2.2.2.2.1)
      (And.intro (tripR_trans _ _ _ _ _ _ _ _ _ t1.2.2.2.2.1 t2.2.2.2.2.1) (tripR_trans _ _ _ _ _ _ _ _ _ t1.2.2.2.2.2 t2.2.2.2.2.2)))

theorem W3f_respawn_denies_old_stamp
    (subs cd launch_boot launch_gen sfb sfo sfg sfe sfs snb sno sng sne sns sub suo sug sue sus sdb sdo sdg
    sde sds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds : Int)
    (h_subs : inFix61 subs) (h_cd : inFix61 cd) (h_launch_boot : inFix61 launch_boot) (h_launch_gen : inFix61
    launch_gen) (h_sfb : inFix61 sfb) (h_sfo : inFix61 sfo) (h_sfg : inFix61 sfg) (h_sfe : inFix61 sfe)
    (h_sfs : inFix61 sfs) (h_snb : inFix61 snb) (h_sno : inFix61 sno) (h_sng : inFix61 sng) (h_sne : inFix61
    sne) (h_sns : inFix61 sns) (h_sub : inFix61 sub) (h_suo : inFix61 suo) (h_sug : inFix61 sug) (h_sue :
    inFix61 sue) (h_sus : inFix61 sus) (h_sdb : inFix61 sdb) (h_sdo : inFix61 sdo) (h_sdg : inFix61 sdg)
    (h_sde : inFix61 sde) (h_sds : inFix61 sds) (h_lb : inFix61 lb) (h_lg : inFix61 lg) (h_lfb : inFix61 lfb)
    (h_lfe : inFix61 lfe) (h_lfs : inFix61 lfs) (h_lnb : inFix61 lnb) (h_lne : inFix61 lne) (h_lns : inFix61
    lns) (h_lub : inFix61 lub) (h_lue : inFix61 lue) (h_lus : inFix61 lus) (h_ldb : inFix61 ldb) (h_lde :
    inFix61 lde) (h_lds : inFix61 lds)
    (digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso sip_verified
     quarantined scope lock_state tier_code tier_mask trust_class install_classes live_boot prev_gen new_gen : Int)
    (h_prev_gen : inFix61 prev_gen) (h_new_gen : inFix61 new_gen)
    (hl : os_whole_access_os_wc_launch_record_ok_typed digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn
      os_svn arch_bit entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class
      install_classes live_boot prev_gen new_gen = true)
    (hg : launch_gen <= prev_gen) (hlg : lg = new_gen) :
    os_whole_access_os_wc_coherent_p_typed subs cd lg lb launch_boot launch_gen sfb sfo sfg sfe sfs lfb lfe lfs snb sno sng sne sns lnb lne lns sub suo sug sue sus lub lue lus sdb sdo sdg sde sds ldb lde lds = false := by
  have e := launch_record_elim digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask
    iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes live_boot prev_gen new_gen
    h_prev_gen h_new_gen hl
  exact W3b_stale_stamp_denied subs cd launch_boot launch_gen sfb sfo sfg sfe sfs snb sno sng sne sns sub suo sug sue sus sdb sdo sdg sde sds lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds
    h_subs h_cd h_launch_boot h_launch_gen h_sfb h_sfo h_sfg h_sfe h_sfs h_snb h_sno h_sng h_sne h_sns h_sub h_suo h_sug h_sue h_sus h_sdb h_sdo h_sdg h_sde h_sds h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds (Or.inr (Or.inl (by omega)))

theorem W3g_reboot_revokes
    (lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde
    mds : Int)
    (h_lb : inFix61 lb) (h_lg : inFix61 lg) (h_lfb : inFix61 lfb) (h_lfe : inFix61 lfe) (h_lfs : inFix61 lfs)
    (h_lnb : inFix61 lnb) (h_lne : inFix61 lne) (h_lns : inFix61 lns) (h_lub : inFix61 lub) (h_lue : inFix61
    lue) (h_lus : inFix61 lus) (h_ldb : inFix61 ldb) (h_lde : inFix61 lde) (h_lds : inFix61 lds) (h_mb :
    inFix61 mb) (h_mg : inFix61 mg) (h_mfb : inFix61 mfb) (h_mfe : inFix61 mfe) (h_mfs : inFix61 mfs) (h_mnb
    : inFix61 mnb) (h_mne : inFix61 mne) (h_mns : inFix61 mns) (h_mub : inFix61 mub) (h_mue : inFix61 mue)
    (h_mus : inFix61 mus) (h_mdb : inFix61 mdb) (h_mde : inFix61 mde) (h_mds : inFix61 mds)
    (hv : vid lb /\ vid lg /\ vid lfb /\ vid lfe /\ vid lfs /\ vid lnb /\ vid lne /\ vid lns /\ vid lub /\ vid lue /\
      vid lus /\ vid ldb /\ vid lde /\ vid lds /\ vid mb /\ vid mg /\ vid mfb /\ vid mfe /\ vid mfs /\ vid mnb /\ vid mne /\
      vid mns /\ vid mub /\ vid mue /\ vid mus /\ vid mdb /\ vid mde /\ vid mds)
    (hb : mb > lb)
    (hf : mfb > lfb \/ (mfb = lfb /\ mfe >= lfe /\ mfs >= lfs))
    (hn : mnb > lnb \/ (mnb = lnb /\ mne >= lne /\ mns >= lns))
    (hu : mub > lub \/ (mub = lub /\ mue >= lue /\ mus >= lus))
    (hd : mdb > ldb \/ (mdb = ldb /\ mde >= lde /\ mds >= lds)) :
    os_whole_access_os_wc_epoch_step_ok_typed lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds = true /\
    (forall subs, inFix61 subs -> 0 <= subs -> subs <= 15 ->
      os_whole_access_os_wc_epoch_revokes_p_typed subs lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds = true) := by
  have st : stepR lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds := by
    unfold stepR tripR
    unfold vid at hv |-
    omega
  have sb := (step_iff lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds h_mb h_mg h_mfb h_mfe h_mfs h_mnb h_mne h_mns h_mub h_mue h_mus h_mdb h_mde h_mds).mpr st
  refine And.intro sb ?_
  intro subs h_subs h0 h15
  apply (revokes_iff subs lb lg lfb lfe lfs lnb lne lns lub lue lus ldb lde lds mb mg mfb mfe mfs mnb mne mns mub mue mus mdb mde mds h_subs h_lb h_lg h_lfb h_lfe h_lfs h_lnb h_lne h_lns h_lub h_lue h_lus h_ldb h_lde h_lds h_mb h_mg h_mfb h_mfe h_mfs h_mnb h_mne h_mns h_mub h_mue h_mus h_mdb h_mde h_mds).mpr
  unfold revR
  exact And.intro h0 (And.intro h15 (And.intro st (Or.inl hb)))

-- ===========================================================================
-- 8. W4: manifest ceilings
-- ===========================================================================

-- A mask that is a subset of a bounded nonnegative mask is itself bounded by it.
theorem sub_bound {c p : Int} (hp0 : 0 <= p) (hp1 : p <= 4503599627370495) (h : aFxAndInt c p = c) : 0 <= c /\ c <= p := by
  have hb : 0 <= aFxAndInt c p /\ aFxAndInt c p <= p := by
    unfold aFxAndInt
    have hpm : Int.emod p aFxModVal = p := Int.emod_eq_of_lt hp0 (by unfold aFxModVal; omega)
    rw [hpm]
    have le1 : ((Int.emod c aFxModVal).toNat &&& p.toNat) <= p.toNat := Nat.and_le_right
    have pt : Int.ofNat p.toNat = p := Int.toNat_of_nonneg hp0
    have fx : inFix61 (Int.ofNat ((Int.emod c aFxModVal).toNat &&& p.toNat)) := by
      rw [Int.ofNat_eq_natCast]; rw [Int.ofNat_eq_natCast] at pt; exact fix_of (by omega) (by omega)
    rw [wrap fx, Int.ofNat_eq_natCast]
    rw [Int.ofNat_eq_natCast] at pt
    omega
  rw [h] at hb
  exact hb

theorem kind_bit_fix (k : Int) : inFix61 (os_whole_access_os_wc_kind_bit_typed k) := by
  unfold os_whole_access_os_wc_kind_bit_typed
  apply fix_of <;> (split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> decide)

-- Root 17 in linear form.
def fsWR (cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls : Int) : Prop :=
  0 <= cap_kind /\ cap_kind <= 2 /\ 1 <= cap_space /\ cap_space <= 4503599627370495 /\ 1 <= ceil_space /\ ceil_space <= 4503599627370495 /\
  1 <= ceil_kinds /\ ceil_kinds <= 7 /\
  0 <= cap_ops /\ cap_ops <= 63 /\ 0 <= cap_types /\ cap_types <= 4095 /\ 0 <= cap_sinks /\ cap_sinks <= 63 /\
  0 <= cap_meta /\ cap_meta <= 7 /\ 0 <= cap_max_cls /\ cap_max_cls <= 3 /\
  0 <= ceil_ops /\ ceil_ops <= 63 /\ 0 <= ceil_types /\ ceil_types <= 4095 /\ 0 <= ceil_sinks /\ ceil_sinks <= 63 /\
  0 <= ceil_meta /\ ceil_meta <= 7 /\ 0 <= ceil_max_cls /\ ceil_max_cls <= 3 /\
  cap_space = ceil_space /\
  (aFxAndInt ceil_kinds 1 = 1 \/ (aFxAndInt ceil_kinds 2 = 2 /\ cap_kind >= 1) \/ (aFxAndInt ceil_kinds 4 = 4 /\ cap_kind = 2)) /\
  aFxAndInt cap_ops ceil_ops = cap_ops /\ aFxAndInt cap_types ceil_types = cap_types /\
  aFxAndInt cap_sinks ceil_sinks = cap_sinks /\ aFxAndInt cap_meta ceil_meta = cap_meta /\ cap_max_cls <= ceil_max_cls

-- Root 18 in linear form.
def netWR (cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow : Int) : Prop :=
  cap_kind = 0 /\
    1 <= ops /\ ops <= 3 /\ 1 <= sinks /\ sinks <= 63 /\ aFxAndInt sinks 39 = 0 /\ 1 <= zones /\ zones <= 7 /\
    1 <= schemes /\ schemes <= 63 /\ 0 <= tls /\ tls <= 3 /\
    ((Not (tls = 0) /\ aFxAndInt schemes 56 = 0) \/ (tls = 0 /\ aFxAndInt schemes 7 = 0)) /\ 0 <= nmeta /\ nmeta <= 3 /\
    0 <= req /\ req <= 4503599627370495 /\ 0 <= resp /\ resp <= 4503599627370495 /\ 0 <= flow /\ flow <= 2 /\
    1 <= c_ops /\ c_ops <= 3 /\ 1 <= c_sinks /\ c_sinks <= 63 /\ aFxAndInt c_sinks 39 = 0 /\ 1 <= c_zones /\ c_zones <= 7 /\
    1 <= c_schemes /\ c_schemes <= 63 /\ 0 <= c_tls /\ c_tls <= 3 /\
    ((Not (c_tls = 0) /\ aFxAndInt c_schemes 56 = 0) \/ (c_tls = 0 /\ aFxAndInt c_schemes 7 = 0)) /\ 0 <= c_nmeta /\ c_nmeta <= 3 /\
    0 <= c_req /\ c_req <= 4503599627370495 /\ 0 <= c_resp /\ c_resp <= 4503599627370495 /\ 0 <= c_flow /\ c_flow <= 2 /\
  c_pmin >= 1 /\ c_pmax <= 65535 /\ conns >= 1 /\ c_conns <= 65535 /\ redir >= 0 /\ c_redir <= 5 /\
  aFxAndInt ops c_ops = ops /\ aFxAndInt sinks c_sinks = sinks /\ aFxAndInt zones c_zones = zones /\
  aFxAndInt schemes c_schemes = schemes /\ aFxAndInt nmeta c_nmeta = nmeta /\ tls = c_tls /\ flow = c_flow /\
  c_pmin <= pmin /\ pmin <= pmax /\ pmax <= c_pmax /\ conns <= c_conns /\ redir <= c_redir /\ req <= c_req /\ resp <= c_resp

-- Root 19 in linear form (the kind bit kept as the ladder Root 16).
def uiWR (cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights : Int) : Prop :=
  0 <= cap_kind /\ cap_kind <= 5 /\ 0 <= ceil_kinds /\ ceil_kinds <= 63 /\ 0 <= ceil_surf_rights /\ ceil_surf_rights <= 15 /\
  0 <= ceil_in_mask /\ ceil_in_mask <= 31 /\ 0 <= ceil_cam_rights /\ ceil_cam_rights <= 3 /\
  (cap_kind = 1 -> 0 <= cap_rights /\ cap_rights <= 15) /\ (cap_kind = 2 -> 0 <= cap_rights /\ cap_rights <= 31) /\
  (cap_kind = 3 -> 0 <= cap_rights /\ cap_rights <= 3) /\
  ((Not (cap_kind = 1) /\ Not (cap_kind = 2) /\ Not (cap_kind = 3)) -> 0 <= cap_rights /\ cap_rights <= 1) /\
  aFxAndInt ceil_kinds (os_whole_access_os_wc_kind_bit_typed cap_kind) = os_whole_access_os_wc_kind_bit_typed cap_kind /\
  (cap_kind = 1 -> aFxAndInt cap_rights ceil_surf_rights = cap_rights) /\
  (cap_kind = 2 -> aFxAndInt cap_rights ceil_in_mask = cap_rights) /\
  (cap_kind = 3 -> aFxAndInt cap_rights ceil_cam_rights = cap_rights)

-- Root 20 in linear form (the kind bit kept as the ladder Root 16).
def devWR (cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs : Int) : Prop :=
  (cap_kind = 0 \/ cap_kind = 2 \/ cap_kind = 3 \/ cap_kind = 4) /\ 1 <= ceil_kinds /\ ceil_kinds <= 29 /\
  aFxAndInt ceil_kinds 2 = 0 /\ 1 <= cap_class /\ cap_class <= 4503599627370495 /\ 1 <= ceil_class /\ ceil_class <= 4503599627370495 /\
  0 <= cap_ops /\ cap_ops <= 63 /\ 0 <= ceil_ops /\ ceil_ops <= 63 /\ 0 <= cap_off /\ cap_off <= 4503599627370495 /\
  0 <= cap_len /\ cap_len <= 4503599627370495 /\ 0 <= ceil_off /\ ceil_off <= 4503599627370495 /\ 0 <= ceil_len /\ ceil_len <= 4503599627370495 /\
  cap_irqs >= 0 /\ cap_irqs <= ceil_irqs /\ ceil_irqs <= 2048 /\
  aFxAndInt ceil_kinds (os_whole_access_os_wc_kind_bit_typed cap_kind) = os_whole_access_os_wc_kind_bit_typed cap_kind /\
  cap_class = ceil_class /\ aFxAndInt cap_ops ceil_ops = cap_ops /\
  cap_off >= ceil_off /\ cap_off - ceil_off <= ceil_len /\ cap_len <= ceil_len - (cap_off - ceil_off)

-- The closed per-field ranges of fsWR (every range conjunct of the root, no cross-field relation).
def fsRange (cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls : Int) : Prop :=
  0 <= cap_kind /\
  cap_kind <= 2 /\
  1 <= cap_space /\
  cap_space <= 4503599627370495 /\
  1 <= ceil_space /\
  ceil_space <= 4503599627370495 /\
  1 <= ceil_kinds /\
  ceil_kinds <= 7 /\
  0 <= cap_ops /\
  cap_ops <= 63 /\
  0 <= cap_types /\
  cap_types <= 4095 /\
  0 <= cap_sinks /\
  cap_sinks <= 63 /\
  0 <= cap_meta /\
  cap_meta <= 7 /\
  0 <= cap_max_cls /\
  cap_max_cls <= 3 /\
  0 <= ceil_ops /\
  ceil_ops <= 63 /\
  0 <= ceil_types /\
  ceil_types <= 4095 /\
  0 <= ceil_sinks /\
  ceil_sinks <= 63 /\
  0 <= ceil_meta /\
  ceil_meta <= 7 /\
  0 <= ceil_max_cls /\
  ceil_max_cls <= 3

-- The closed per-field ranges of netWR (every range conjunct of the root, no cross-field relation).
def netRange (cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow : Int) : Prop :=
  cap_kind = 0 /\
  1 <= ops /\
  ops <= 3 /\
  1 <= sinks /\
  sinks <= 63 /\
  aFxAndInt sinks 39 = 0 /\
  1 <= zones /\
  zones <= 7 /\
  1 <= schemes /\
  schemes <= 63 /\
  0 <= tls /\
  tls <= 3 /\
  ((Not (tls = 0) /\ aFxAndInt schemes 56 = 0) \/ (tls = 0 /\ aFxAndInt schemes 7 = 0)) /\
  0 <= nmeta /\
  nmeta <= 3 /\
  0 <= req /\
  req <= 4503599627370495 /\
  0 <= resp /\
  resp <= 4503599627370495 /\
  0 <= flow /\
  flow <= 2 /\
  1 <= c_ops /\
  c_ops <= 3 /\
  1 <= c_sinks /\
  c_sinks <= 63 /\
  aFxAndInt c_sinks 39 = 0 /\
  1 <= c_zones /\
  c_zones <= 7 /\
  1 <= c_schemes /\
  c_schemes <= 63 /\
  0 <= c_tls /\
  c_tls <= 3 /\
  ((Not (c_tls = 0) /\ aFxAndInt c_schemes 56 = 0) \/ (c_tls = 0 /\ aFxAndInt c_schemes 7 = 0)) /\
  0 <= c_nmeta /\
  c_nmeta <= 3 /\
  0 <= c_req /\
  c_req <= 4503599627370495 /\
  0 <= c_resp /\
  c_resp <= 4503599627370495 /\
  0 <= c_flow /\
  c_flow <= 2 /\
  c_pmin >= 1 /\
  c_pmax <= 65535 /\
  conns >= 1 /\
  c_conns <= 65535 /\
  redir >= 0 /\
  c_redir <= 5

-- The closed per-field ranges of uiWR (every range conjunct of the root, no cross-field relation).
def uiRange (cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights : Int) : Prop :=
  0 <= cap_kind /\
  cap_kind <= 5 /\
  0 <= ceil_kinds /\
  ceil_kinds <= 63 /\
  0 <= ceil_surf_rights /\
  ceil_surf_rights <= 15 /\
  0 <= ceil_in_mask /\
  ceil_in_mask <= 31 /\
  0 <= ceil_cam_rights /\
  ceil_cam_rights <= 3 /\
  (cap_kind = 1 -> 0 <= cap_rights /\ cap_rights <= 15) /\
  (cap_kind = 2 -> 0 <= cap_rights /\ cap_rights <= 31) /\
  (cap_kind = 3 -> 0 <= cap_rights /\ cap_rights <= 3) /\
  ((Not (cap_kind = 1) /\ Not (cap_kind = 2) /\ Not (cap_kind = 3)) -> 0 <= cap_rights /\ cap_rights <= 1)

-- The closed per-field ranges of devWR (every range conjunct of the root, no cross-field relation).
def devRange (cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs : Int) : Prop :=
  (cap_kind = 0 \/ cap_kind = 2 \/ cap_kind = 3 \/ cap_kind = 4) /\
  1 <= ceil_kinds /\
  ceil_kinds <= 29 /\
  aFxAndInt ceil_kinds 2 = 0 /\
  1 <= cap_class /\
  cap_class <= 4503599627370495 /\
  1 <= ceil_class /\
  ceil_class <= 4503599627370495 /\
  0 <= cap_ops /\
  cap_ops <= 63 /\
  0 <= ceil_ops /\
  ceil_ops <= 63 /\
  0 <= cap_off /\
  cap_off <= 4503599627370495 /\
  0 <= cap_len /\
  cap_len <= 4503599627370495 /\
  0 <= ceil_off /\
  ceil_off <= 4503599627370495 /\
  0 <= ceil_len /\
  ceil_len <= 4503599627370495 /\
  cap_irqs >= 0 /\
  ceil_irqs <= 2048

theorem fs_range_of_wr {cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls : Int} (h : fsWR cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls) : fsRange cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls := by
  unfold fsWR at h
  unfold fsRange
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 (And.intro h.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))))))))))))))))))))))))

theorem net_range_of_wr {cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow : Int} (h : netWR cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow) : netRange cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow := by
  unfold netWR at h
  unfold netRange
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 (And.intro h.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))))))))))))))))))))))))))))))))))))))))))))

theorem ui_range_of_wr {cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights : Int} (h : uiWR cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights) : uiRange cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights := by
  unfold uiWR at h
  unfold uiRange
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 (And.intro h.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))))))))))

theorem dev_range_of_wr {cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs : Int} (h : devWR cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs) : devRange cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs := by
  unfold devWR at h
  unfold devRange
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 (And.intro h.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))))))))))))))))))

theorem fs_within_iff
    (cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops
    ceil_types ceil_sinks ceil_meta ceil_max_cls : Int)
    (h_cap_kind : inFix61 cap_kind) (h_cap_space : inFix61 cap_space) (h_cap_ops : inFix61 cap_ops)
    (h_cap_types : inFix61 cap_types) (h_cap_sinks : inFix61 cap_sinks) (h_cap_meta : inFix61 cap_meta)
    (h_cap_max_cls : inFix61 cap_max_cls) (h_ceil_space : inFix61 ceil_space) (h_ceil_kinds : inFix61
    ceil_kinds) (h_ceil_ops : inFix61 ceil_ops) (h_ceil_types : inFix61 ceil_types) (h_ceil_sinks : inFix61
    ceil_sinks) (h_ceil_meta : inFix61 ceil_meta) (h_ceil_max_cls : inFix61 ceil_max_cls) :
    os_whole_access_os_wc_fs_within_p_typed cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls = true <-> fsWR cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls := by
  have wr_cap_kind := wrap h_cap_kind
  have wr_cap_space := wrap h_cap_space
  have wr_cap_ops := wrap h_cap_ops
  have wr_cap_types := wrap h_cap_types
  have wr_cap_sinks := wrap h_cap_sinks
  have wr_cap_meta := wrap h_cap_meta
  have wr_cap_max_cls := wrap h_cap_max_cls
  have wr_ceil_space := wrap h_ceil_space
  have wr_ceil_kinds := wrap h_ceil_kinds
  have wr_ceil_ops := wrap h_ceil_ops
  have wr_ceil_types := wrap h_ceil_types
  have wr_ceil_sinks := wrap h_ceil_sinks
  have wr_ceil_meta := wrap h_ceil_meta
  have wr_ceil_max_cls := wrap h_ceil_max_cls
  have wl_0 : aFxWrap 0 = 0 := rfl
  have wl_1 : aFxWrap 1 = 1 := rfl
  have wl_2 : aFxWrap 2 = 2 := rfl
  have wl_3 : aFxWrap 3 = 3 := rfl
  have wl_4 : aFxWrap 4 = 4 := rfl
  have wl_5 : aFxWrap 5 = 5 := rfl
  have wl_7 : aFxWrap 7 = 7 := rfl
  have wl_12 : aFxWrap 12 = 12 := rfl
  have wl_15 : aFxWrap 15 = 15 := rfl
  have wl_16 : aFxWrap 16 = 16 := rfl
  have wl_29 : aFxWrap 29 = 29 := rfl
  have wl_31 : aFxWrap 31 = 31 := rfl
  have wl_39 : aFxWrap 39 = 39 := rfl
  have wl_56 : aFxWrap 56 = 56 := rfl
  have wl_63 : aFxWrap 63 = 63 := rfl
  have wl_2048 : aFxWrap 2048 = 2048 := rfl
  have wl_4095 : aFxWrap 4095 = 4095 := rfl
  have wl_65535 : aFxWrap 65535 = 65535 := rfl
  have wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have a1 := wrap_and ceil_kinds 1
  have a2 := wrap_and ceil_kinds 2
  have a4 := wrap_and ceil_kinds 4
  have s_cap_ops_ceil_ops := wrap_and cap_ops ceil_ops
  have s_cap_types_ceil_types := wrap_and cap_types ceil_types
  have s_cap_sinks_ceil_sinks := wrap_and cap_sinks ceil_sinks
  have s_cap_meta_ceil_meta := wrap_and cap_meta ceil_meta
  unfold fsWR
  simp only [os_whole_access_os_wc_fs_within_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_whole_access_os_wc_in_p_typed, os_access_os_acc_valid_id_p_typed, os_access_os_acc_valid_masks_p_typed,
    os_whole_access_os_wc_sub_p_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  try simp only [ite_then_true_eq_true]
  try simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem net_within_iff
    (cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones
    c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow : Int)
    (h_cap_kind : inFix61 cap_kind) (h_ops : inFix61 ops) (h_sinks : inFix61 sinks) (h_zones : inFix61 zones)
    (h_schemes : inFix61 schemes) (h_tls : inFix61 tls) (h_nmeta : inFix61 nmeta) (h_pmin : inFix61 pmin)
    (h_pmax : inFix61 pmax) (h_conns : inFix61 conns) (h_redir : inFix61 redir) (h_req : inFix61 req) (h_resp
    : inFix61 resp) (h_flow : inFix61 flow) (h_c_ops : inFix61 c_ops) (h_c_sinks : inFix61 c_sinks)
    (h_c_zones : inFix61 c_zones) (h_c_schemes : inFix61 c_schemes) (h_c_tls : inFix61 c_tls) (h_c_nmeta :
    inFix61 c_nmeta) (h_c_pmin : inFix61 c_pmin) (h_c_pmax : inFix61 c_pmax) (h_c_conns : inFix61 c_conns)
    (h_c_redir : inFix61 c_redir) (h_c_req : inFix61 c_req) (h_c_resp : inFix61 c_resp) (h_c_flow : inFix61
    c_flow) :
    os_whole_access_os_wc_net_within_p_typed cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow = true <-> netWR cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow := by
  have wr_cap_kind := wrap h_cap_kind
  have wr_ops := wrap h_ops
  have wr_sinks := wrap h_sinks
  have wr_zones := wrap h_zones
  have wr_schemes := wrap h_schemes
  have wr_tls := wrap h_tls
  have wr_nmeta := wrap h_nmeta
  have wr_pmin := wrap h_pmin
  have wr_pmax := wrap h_pmax
  have wr_conns := wrap h_conns
  have wr_redir := wrap h_redir
  have wr_req := wrap h_req
  have wr_resp := wrap h_resp
  have wr_flow := wrap h_flow
  have wr_c_ops := wrap h_c_ops
  have wr_c_sinks := wrap h_c_sinks
  have wr_c_zones := wrap h_c_zones
  have wr_c_schemes := wrap h_c_schemes
  have wr_c_tls := wrap h_c_tls
  have wr_c_nmeta := wrap h_c_nmeta
  have wr_c_pmin := wrap h_c_pmin
  have wr_c_pmax := wrap h_c_pmax
  have wr_c_conns := wrap h_c_conns
  have wr_c_redir := wrap h_c_redir
  have wr_c_req := wrap h_c_req
  have wr_c_resp := wrap h_c_resp
  have wr_c_flow := wrap h_c_flow
  have wl_0 : aFxWrap 0 = 0 := rfl
  have wl_1 : aFxWrap 1 = 1 := rfl
  have wl_2 : aFxWrap 2 = 2 := rfl
  have wl_3 : aFxWrap 3 = 3 := rfl
  have wl_4 : aFxWrap 4 = 4 := rfl
  have wl_5 : aFxWrap 5 = 5 := rfl
  have wl_7 : aFxWrap 7 = 7 := rfl
  have wl_12 : aFxWrap 12 = 12 := rfl
  have wl_15 : aFxWrap 15 = 15 := rfl
  have wl_16 : aFxWrap 16 = 16 := rfl
  have wl_29 : aFxWrap 29 = 29 := rfl
  have wl_31 : aFxWrap 31 = 31 := rfl
  have wl_39 : aFxWrap 39 = 39 := rfl
  have wl_56 : aFxWrap 56 = 56 := rfl
  have wl_63 : aFxWrap 63 = 63 := rfl
  have wl_2048 : aFxWrap 2048 = 2048 := rfl
  have wl_4095 : aFxWrap 4095 = 4095 := rfl
  have wl_65535 : aFxWrap 65535 = 65535 := rfl
  have wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have s_ops_c_ops := wrap_and ops c_ops
  have s_sinks_c_sinks := wrap_and sinks c_sinks
  have s_zones_c_zones := wrap_and zones c_zones
  have s_schemes_c_schemes := wrap_and schemes c_schemes
  have s_nmeta_c_nmeta := wrap_and nmeta c_nmeta
  have s_sinks_39 := wrap_and sinks 39
  have s_c_sinks_39 := wrap_and c_sinks 39
  have s_schemes_7 := wrap_and schemes 7
  have s_schemes_56 := wrap_and schemes 56
  have s_c_schemes_7 := wrap_and c_schemes 7
  have s_c_schemes_56 := wrap_and c_schemes 56
  unfold netWR
  simp only [os_whole_access_os_wc_net_within_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_whole_access_os_wc_net_row_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_net_access_os_net_ops_shape_p_typed, os_net_access_os_net_sinks_shape_p_typed,
    os_net_access_os_net_cap_scheme_tls_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_bool_eq_true]
  simp only [os_whole_access_os_wc_in_p_typed, os_net_access_os_net_valid_ts_p_typed, os_whole_access_os_wc_sub_p_typed,
    os_net_access_os_net_mask_p_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, wl_0, eq_self_iff_true,
    true_and, and_true, not_true_eq_false, false_and, or_false, and_false, Bool.false_eq_true]
  omega

theorem ui_within_iff
    (cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights : Int)
    (h_cap_kind : inFix61 cap_kind) (h_cap_rights : inFix61 cap_rights) (h_ceil_kinds : inFix61 ceil_kinds)
    (h_ceil_surf_rights : inFix61 ceil_surf_rights) (h_ceil_in_mask : inFix61 ceil_in_mask)
    (h_ceil_cam_rights : inFix61 ceil_cam_rights) :
    os_whole_access_os_wc_ui_within_p_typed cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true <-> uiWR cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights := by
  have wr_cap_kind := wrap h_cap_kind
  have wr_cap_rights := wrap h_cap_rights
  have wr_ceil_kinds := wrap h_ceil_kinds
  have wr_ceil_surf_rights := wrap h_ceil_surf_rights
  have wr_ceil_in_mask := wrap h_ceil_in_mask
  have wr_ceil_cam_rights := wrap h_ceil_cam_rights
  have wl_0 : aFxWrap 0 = 0 := rfl
  have wl_1 : aFxWrap 1 = 1 := rfl
  have wl_2 : aFxWrap 2 = 2 := rfl
  have wl_3 : aFxWrap 3 = 3 := rfl
  have wl_4 : aFxWrap 4 = 4 := rfl
  have wl_5 : aFxWrap 5 = 5 := rfl
  have wl_7 : aFxWrap 7 = 7 := rfl
  have wl_12 : aFxWrap 12 = 12 := rfl
  have wl_15 : aFxWrap 15 = 15 := rfl
  have wl_16 : aFxWrap 16 = 16 := rfl
  have wl_29 : aFxWrap 29 = 29 := rfl
  have wl_31 : aFxWrap 31 = 31 := rfl
  have wl_39 : aFxWrap 39 = 39 := rfl
  have wl_56 : aFxWrap 56 = 56 := rfl
  have wl_63 : aFxWrap 63 = 63 := rfl
  have wl_2048 : aFxWrap 2048 = 2048 := rfl
  have wl_4095 : aFxWrap 4095 = 4095 := rfl
  have wl_65535 : aFxWrap 65535 = 65535 := rfl
  have wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have kb := wrap (kind_bit_fix cap_kind)
  have ak := wrap_and ceil_kinds (os_whole_access_os_wc_kind_bit_typed cap_kind)
  have s_cap_rights_ceil_surf_rights := wrap_and cap_rights ceil_surf_rights
  have s_cap_rights_ceil_in_mask := wrap_and cap_rights ceil_in_mask
  have s_cap_rights_ceil_cam_rights := wrap_and cap_rights ceil_cam_rights
  unfold uiWR
  simp only [os_whole_access_os_wc_ui_within_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [ite_bool_eq_true]
  simp only [os_whole_access_os_wc_in_p_typed, os_whole_access_os_wc_sub_p_typed, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  try simp only [ite_then_true_eq_true]
  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  try simp only [and_true, Classical.not_not]
  omega

theorem dev_within_iff
    (cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len
    ceil_irqs : Int)
    (h_cap_kind : inFix61 cap_kind) (h_cap_class : inFix61 cap_class) (h_cap_ops : inFix61 cap_ops)
    (h_cap_off : inFix61 cap_off) (h_cap_len : inFix61 cap_len) (h_cap_irqs : inFix61 cap_irqs) (h_ceil_kinds
    : inFix61 ceil_kinds) (h_ceil_class : inFix61 ceil_class) (h_ceil_ops : inFix61 ceil_ops) (h_ceil_off :
    inFix61 ceil_off) (h_ceil_len : inFix61 ceil_len) (h_ceil_irqs : inFix61 ceil_irqs) :
    os_whole_access_os_wc_dev_within_p_typed cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs = true <-> devWR cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs := by
  have wr_cap_kind := wrap h_cap_kind
  have wr_cap_class := wrap h_cap_class
  have wr_cap_ops := wrap h_cap_ops
  have wr_cap_off := wrap h_cap_off
  have wr_cap_len := wrap h_cap_len
  have wr_cap_irqs := wrap h_cap_irqs
  have wr_ceil_kinds := wrap h_ceil_kinds
  have wr_ceil_class := wrap h_ceil_class
  have wr_ceil_ops := wrap h_ceil_ops
  have wr_ceil_off := wrap h_ceil_off
  have wr_ceil_len := wrap h_ceil_len
  have wr_ceil_irqs := wrap h_ceil_irqs
  have wl_0 : aFxWrap 0 = 0 := rfl
  have wl_1 : aFxWrap 1 = 1 := rfl
  have wl_2 : aFxWrap 2 = 2 := rfl
  have wl_3 : aFxWrap 3 = 3 := rfl
  have wl_4 : aFxWrap 4 = 4 := rfl
  have wl_5 : aFxWrap 5 = 5 := rfl
  have wl_7 : aFxWrap 7 = 7 := rfl
  have wl_12 : aFxWrap 12 = 12 := rfl
  have wl_15 : aFxWrap 15 = 15 := rfl
  have wl_16 : aFxWrap 16 = 16 := rfl
  have wl_29 : aFxWrap 29 = 29 := rfl
  have wl_31 : aFxWrap 31 = 31 := rfl
  have wl_39 : aFxWrap 39 = 39 := rfl
  have wl_56 : aFxWrap 56 = 56 := rfl
  have wl_63 : aFxWrap 63 = 63 := rfl
  have wl_2048 : aFxWrap 2048 = 2048 := rfl
  have wl_4095 : aFxWrap 4095 = 4095 := rfl
  have wl_65535 : aFxWrap 65535 = 65535 := rfl
  have wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have kb := wrap (kind_bit_fix cap_kind)
  have ak := wrap_and ceil_kinds (os_whole_access_os_wc_kind_bit_typed cap_kind)
  have a2 := wrap_and ceil_kinds 2
  have so := wrap_and cap_ops ceil_ops
  unfold devWR
  simp only [os_whole_access_os_wc_dev_within_p_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [os_whole_access_os_wc_in_p_typed, os_boot_access_os_ba_valid_id_p_typed, os_boot_access_os_ba_valid_ctr_p_typed,
    os_whole_access_os_wc_sub_p_typed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  simp only [aFxSubInt, wr_cap_off, wr_ceil_off, wr_ceil_len]
  constructor
  . intro h
    have b1 : inFix61 (cap_off - ceil_off) := fix_of (by omega) (by omega)
    have b2 : inFix61 (ceil_len - (cap_off - ceil_off)) := fix_of (by omega) (by omega)
    simp only [wrap b1, wrap b2] at h
    omega
  . intro h
    have b1 : inFix61 (cap_off - ceil_off) := fix_of (by omega) (by omega)
    have b2 : inFix61 (ceil_len - (cap_off - ceil_off)) := fix_of (by omega) (by omega)
    simp only [wrap b1, wrap b2]
    omega

theorem W4a_within_exact
    (cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops
    ceil_types ceil_sinks ceil_meta ceil_max_cls ops sinks zones schemes tls nmeta pmin pmax conns redir req
    resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow
    cap_rights ceil_surf_rights ceil_in_mask ceil_cam_rights cap_class cap_off cap_len cap_irqs ceil_class
    ceil_off ceil_len ceil_irqs : Int)
    (h_cap_kind : inFix61 cap_kind) (h_cap_space : inFix61 cap_space) (h_cap_ops : inFix61 cap_ops)
    (h_cap_types : inFix61 cap_types) (h_cap_sinks : inFix61 cap_sinks) (h_cap_meta : inFix61 cap_meta)
    (h_cap_max_cls : inFix61 cap_max_cls) (h_ceil_space : inFix61 ceil_space) (h_ceil_kinds : inFix61
    ceil_kinds) (h_ceil_ops : inFix61 ceil_ops) (h_ceil_types : inFix61 ceil_types) (h_ceil_sinks : inFix61
    ceil_sinks) (h_ceil_meta : inFix61 ceil_meta) (h_ceil_max_cls : inFix61 ceil_max_cls) (h_ops : inFix61
    ops) (h_sinks : inFix61 sinks) (h_zones : inFix61 zones) (h_schemes : inFix61 schemes) (h_tls : inFix61
    tls) (h_nmeta : inFix61 nmeta) (h_pmin : inFix61 pmin) (h_pmax : inFix61 pmax) (h_conns : inFix61 conns)
    (h_redir : inFix61 redir) (h_req : inFix61 req) (h_resp : inFix61 resp) (h_flow : inFix61 flow) (h_c_ops
    : inFix61 c_ops) (h_c_sinks : inFix61 c_sinks) (h_c_zones : inFix61 c_zones) (h_c_schemes : inFix61
    c_schemes) (h_c_tls : inFix61 c_tls) (h_c_nmeta : inFix61 c_nmeta) (h_c_pmin : inFix61 c_pmin) (h_c_pmax
    : inFix61 c_pmax) (h_c_conns : inFix61 c_conns) (h_c_redir : inFix61 c_redir) (h_c_req : inFix61 c_req)
    (h_c_resp : inFix61 c_resp) (h_c_flow : inFix61 c_flow) (h_cap_rights : inFix61 cap_rights)
    (h_ceil_surf_rights : inFix61 ceil_surf_rights) (h_ceil_in_mask : inFix61 ceil_in_mask)
    (h_ceil_cam_rights : inFix61 ceil_cam_rights) (h_cap_class : inFix61 cap_class) (h_cap_off : inFix61
    cap_off) (h_cap_len : inFix61 cap_len) (h_cap_irqs : inFix61 cap_irqs) (h_ceil_class : inFix61
    ceil_class) (h_ceil_off : inFix61 ceil_off) (h_ceil_len : inFix61 ceil_len) (h_ceil_irqs : inFix61
    ceil_irqs) :
    (os_whole_access_os_wc_fs_within_p_typed cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls = true <-> fsWR cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls) /\
    (os_whole_access_os_wc_net_within_p_typed cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow = true <-> netWR cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow) /\
    (os_whole_access_os_wc_ui_within_p_typed cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true <-> uiWR cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights) /\
    (os_whole_access_os_wc_dev_within_p_typed cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs = true <-> devWR cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs) :=
  And.intro (fs_within_iff cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls h_cap_kind h_cap_space h_cap_ops h_cap_types h_cap_sinks h_cap_meta h_cap_max_cls h_ceil_space h_ceil_kinds h_ceil_ops h_ceil_types h_ceil_sinks h_ceil_meta h_ceil_max_cls)
    (And.intro (net_within_iff cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow h_cap_kind h_ops h_sinks h_zones h_schemes h_tls h_nmeta h_pmin h_pmax h_conns h_redir h_req h_resp h_flow h_c_ops h_c_sinks h_c_zones h_c_schemes h_c_tls h_c_nmeta h_c_pmin h_c_pmax h_c_conns h_c_redir h_c_req h_c_resp h_c_flow)
    (And.intro (ui_within_iff cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights h_cap_kind h_cap_rights h_ceil_kinds h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights) (dev_within_iff cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs h_cap_kind h_cap_class h_cap_ops h_cap_off h_cap_len h_cap_irqs h_ceil_kinds h_ceil_class h_ceil_ops h_ceil_off h_ceil_len h_ceil_irqs)))

theorem W4b_fs_derive_preserves_ceiling
    (p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner p_gen caller_gen p_obj_ep live_obj_ep
    p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id p_kind c_kind c_scoped t_obj_exists t_obj_owner
    t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags
    p_max_cls p_lease p_depth c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep
    scope_narrow_ok dom_slots target_untrusted now_ms ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks
    ceil_meta ceil_max_cls : Int)
    (h_p_active : inFix61 p_active) (h_p_anc_alive : inFix61 p_anc_alive) (h_p_boot : inFix61 p_boot)
    (h_live_boot : inFix61 live_boot) (h_p_owner : inFix61 p_owner) (h_caller_dom : inFix61 caller_dom)
    (h_c_owner : inFix61 c_owner) (h_p_gen : inFix61 p_gen) (h_caller_gen : inFix61 caller_gen) (h_p_obj_ep :
    inFix61 p_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_p_slot_ep : inFix61 p_slot_ep) (h_live_slot_ep
    : inFix61 live_slot_ep) (h_p_space : inFix61 p_space) (h_c_space : inFix61 c_space) (h_p_obj_id : inFix61
    p_obj_id) (h_c_obj_id : inFix61 c_obj_id) (h_p_kind : inFix61 p_kind) (h_c_kind : inFix61 c_kind)
    (h_c_scoped : inFix61 c_scoped) (h_t_obj_exists : inFix61 t_obj_exists) (h_t_obj_owner : inFix61
    t_obj_owner) (h_t_obj_cls : inFix61 t_obj_cls) (h_t_obj_type : inFix61 t_obj_type) (h_t_obj_pol_ep :
    inFix61 t_obj_pol_ep) (h_t_obj_foreign : inFix61 t_obj_foreign) (h_c_grantor : inFix61 c_grantor)
    (h_c_pol_ep : inFix61 c_pol_ep) (h_p_ops : inFix61 p_ops) (h_p_types : inFix61 p_types) (h_p_sinks :
    inFix61 p_sinks) (h_p_meta : inFix61 p_meta) (h_p_flags : inFix61 p_flags) (h_p_max_cls : inFix61
    p_max_cls) (h_p_lease : inFix61 p_lease) (h_p_depth : inFix61 p_depth) (h_c_ops : inFix61 c_ops)
    (h_c_types : inFix61 c_types) (h_c_sinks : inFix61 c_sinks) (h_c_meta : inFix61 c_meta) (h_c_flags :
    inFix61 c_flags) (h_c_max_cls : inFix61 c_max_cls) (h_c_lease : inFix61 c_lease) (h_c_depth : inFix61
    c_depth) (h_c_obj_ep : inFix61 c_obj_ep) (h_scope_narrow_ok : inFix61 scope_narrow_ok) (h_dom_slots :
    inFix61 dom_slots) (h_target_untrusted : inFix61 target_untrusted) (h_now_ms : inFix61 now_ms)
    (h_ceil_space : inFix61 ceil_space) (h_ceil_kinds : inFix61 ceil_kinds) (h_ceil_ops : inFix61 ceil_ops)
    (h_ceil_types : inFix61 ceil_types) (h_ceil_sinks : inFix61 ceil_sinks) (h_ceil_meta : inFix61 ceil_meta)
    (h_ceil_max_cls : inFix61 ceil_max_cls)
    (hw : os_whole_access_os_wc_fs_within_p_typed p_kind p_space p_ops p_types p_sinks p_meta p_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls = true)
    (hd : OsAccessExtracted.os_acc_derive_allowed_core_typed p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id p_kind c_kind c_scoped t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls p_lease p_depth c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep scope_narrow_ok dom_slots target_untrusted now_ms = true) :
    os_whole_access_os_wc_fs_within_p_typed c_kind c_space c_ops c_types c_sinks c_meta c_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls = true := by
  have hp := (fs_within_iff p_kind p_space p_ops p_types p_sinks p_meta p_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls h_p_kind h_p_space h_p_ops h_p_types h_p_sinks h_p_meta h_p_max_cls h_ceil_space h_ceil_kinds h_ceil_ops h_ceil_types h_ceil_sinks h_ceil_meta h_ceil_max_cls).mp hw
  unfold fsWR at hp
  have a7 := OsAccessSafety.A7_derive_monotonic p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id p_kind c_kind c_scoped t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls p_lease p_depth c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep scope_narrow_ok dom_slots target_untrusted now_ms
    h_p_active h_p_anc_alive h_p_boot h_live_boot h_p_owner h_caller_dom h_c_owner h_p_gen h_caller_gen h_p_obj_ep h_live_obj_ep h_p_slot_ep h_live_slot_ep h_p_space h_c_space h_p_obj_id h_c_obj_id h_p_kind h_c_kind h_c_scoped h_t_obj_exists h_t_obj_owner h_t_obj_cls h_t_obj_type h_t_obj_pol_ep h_t_obj_foreign h_c_grantor h_c_pol_ep h_p_ops h_p_types h_p_sinks h_p_meta h_p_flags h_p_max_cls h_p_lease h_p_depth h_c_ops h_c_types h_c_sinks h_c_meta h_c_flags h_c_max_cls h_c_lease h_c_depth h_c_obj_ep h_scope_narrow_ok h_dom_slots h_now_ms hd
  have o1 : aFxAndInt c_ops p_ops = c_ops := a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o2 : aFxAndInt c_types p_types = c_types := a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o3 : aFxAndInt c_sinks p_sinks = c_sinks := a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o4 : aFxAndInt c_meta p_meta = c_meta := a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o5 : c_max_cls <= p_max_cls := a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have o6 : c_space = p_space := a7.2.2.2.2.2.2.2.2.2.2.2.1
  have o7 : 0 <= c_kind /\ c_kind <= 2 /\ c_kind >= p_kind := And.intro a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (And.intro a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have c0 : 0 <= c_max_cls := by
    have := a7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    unfold OsAccessExtracted.os_acc_derive_allowed_core_typed at hd
    split at hd <;> try contradiction
    split at hd <;> try contradiction
    split at hd <;> try contradiction
    split at hd <;> try contradiction
    rename_i _ _ _ hm
    have dm := OsAccessSafety.derive_masks_ok_elim h_p_ops h_p_types h_p_sinks h_p_meta h_p_max_cls h_c_ops h_c_types
      h_c_sinks h_c_meta h_c_max_cls h_p_kind h_c_kind hm
    omega
  have b_c_ops := sub_bound (c := c_ops) (p := p_ops) (by omega) (by omega) (by omega)
  have b_c_types := sub_bound (c := c_types) (p := p_types) (by omega) (by omega) (by omega)
  have b_c_sinks := sub_bound (c := c_sinks) (p := p_sinks) (by omega) (by omega) (by omega)
  have b_c_meta := sub_bound (c := c_meta) (p := p_meta) (by omega) (by omega) (by omega)
  have t_c_ops := mask_subset_trans (c := c_ops) (p := p_ops) (k := ceil_ops) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have t_c_types := mask_subset_trans (c := c_types) (p := p_types) (k := ceil_types) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have t_c_sinks := mask_subset_trans (c := c_sinks) (p := p_sinks) (k := ceil_sinks) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have t_c_meta := mask_subset_trans (c := c_meta) (p := p_meta) (k := ceil_meta) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  apply (fs_within_iff c_kind c_space c_ops c_types c_sinks c_meta c_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls h_c_kind h_c_space h_c_ops h_c_types h_c_sinks h_c_meta h_c_max_cls h_ceil_space h_ceil_kinds h_ceil_ops h_ceil_types h_ceil_sinks h_ceil_meta h_ceil_max_cls).mpr
  unfold fsWR
  omega

-- AlienNet derivation (AlienNet Root 21 equivalent) unpacked to the attenuation facts W4c uses.
theorem net_derive_facts
    (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
    live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops
    c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
    p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
    c_host_exact : Int)
    (h_p_active : inFix61 p_active) (h_anc_alive : inFix61 anc_alive) (h_p_boot : inFix61 p_boot)
    (h_live_boot : inFix61 live_boot) (h_p_owner : inFix61 p_owner) (h_caller_dom : inFix61 caller_dom)
    (h_p_gen : inFix61 p_gen) (h_caller_gen : inFix61 caller_gen) (h_p_net_ep : inFix61 p_net_ep)
    (h_live_net_ep : inFix61 live_net_ep) (h_p_slot_ep : inFix61 p_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_p_lease : inFix61 p_lease) (h_quarantined : inFix61
    quarantined) (h_target_untrusted : inFix61 target_untrusted) (h_target_net_ok : inFix61 target_net_ok)
    (h_target_slots : inFix61 target_slots) (h_p_depth : inFix61 p_depth) (h_p_kind : inFix61 p_kind)
    (h_p_ops : inFix61 p_ops) (h_c_ops : inFix61 c_ops) (h_p_sinks : inFix61 p_sinks) (h_c_sinks : inFix61
    c_sinks) (h_p_zones : inFix61 p_zones) (h_c_zones : inFix61 c_zones) (h_p_schemes : inFix61 p_schemes)
    (h_c_schemes : inFix61 c_schemes) (h_p_tls : inFix61 p_tls) (h_p_meta : inFix61 p_meta) (h_c_meta :
    inFix61 c_meta) (h_p_flags : inFix61 p_flags) (h_c_flags : inFix61 c_flags) (h_p_pmin : inFix61 p_pmin)
    (h_p_pmax : inFix61 p_pmax) (h_c_pmin : inFix61 c_pmin) (h_c_pmax : inFix61 c_pmax) (h_p_conns : inFix61
    p_conns) (h_c_conns : inFix61 c_conns) (h_p_redir : inFix61 p_redir) (h_c_redir : inFix61 c_redir)
    (h_p_req : inFix61 p_req) (h_c_req : inFix61 c_req) (h_p_resp : inFix61 p_resp) (h_c_resp : inFix61
    c_resp) (h_c_lease : inFix61 c_lease) (h_host_narrow_ok : inFix61 host_narrow_ok) (h_c_host_exact :
    inFix61 c_host_exact)
    (h : OsNetAccessExtracted.os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true) :
    p_kind = 0 /\ 1 <= c_ops /\ c_ops <= 3 /\ aFxAndInt c_ops p_ops = c_ops /\ 0 <= c_meta /\ c_meta <= 3 /\
    aFxAndInt c_meta p_meta = c_meta /\ 1 <= c_sinks /\ c_sinks <= 63 /\ aFxAndInt c_sinks 39 = 0 /\
    aFxAndInt c_sinks p_sinks = c_sinks /\ 1 <= c_zones /\ c_zones <= 7 /\ aFxAndInt c_zones p_zones = c_zones /\
    1 <= c_schemes /\ c_schemes <= 63 /\ 0 <= p_tls /\ p_tls <= 3 /\
    ((Not (p_tls = 0) /\ aFxAndInt c_schemes 56 = 0) \/ (p_tls = 0 /\ aFxAndInt c_schemes 7 = 0)) /\
    aFxAndInt c_schemes p_schemes = c_schemes /\
    p_pmin <= c_pmin /\ c_pmin <= c_pmax /\ c_pmax <= p_pmax /\ 1 <= c_conns /\ c_conns <= p_conns /\
    0 <= c_redir /\ c_redir <= p_redir /\ 0 <= c_req /\ c_req <= p_req /\ 0 <= c_resp /\ c_resp <= p_resp := by
  have wr_p_active := wrap h_p_active
  have wr_anc_alive := wrap h_anc_alive
  have wr_p_boot := wrap h_p_boot
  have wr_live_boot := wrap h_live_boot
  have wr_p_owner := wrap h_p_owner
  have wr_caller_dom := wrap h_caller_dom
  have wr_p_gen := wrap h_p_gen
  have wr_caller_gen := wrap h_caller_gen
  have wr_p_net_ep := wrap h_p_net_ep
  have wr_live_net_ep := wrap h_live_net_ep
  have wr_p_slot_ep := wrap h_p_slot_ep
  have wr_live_slot_ep := wrap h_live_slot_ep
  have wr_now_ms := wrap h_now_ms
  have wr_p_lease := wrap h_p_lease
  have wr_quarantined := wrap h_quarantined
  have wr_target_untrusted := wrap h_target_untrusted
  have wr_target_net_ok := wrap h_target_net_ok
  have wr_target_slots := wrap h_target_slots
  have wr_p_depth := wrap h_p_depth
  have wr_p_kind := wrap h_p_kind
  have wr_p_ops := wrap h_p_ops
  have wr_c_ops := wrap h_c_ops
  have wr_p_sinks := wrap h_p_sinks
  have wr_c_sinks := wrap h_c_sinks
  have wr_p_zones := wrap h_p_zones
  have wr_c_zones := wrap h_c_zones
  have wr_p_schemes := wrap h_p_schemes
  have wr_c_schemes := wrap h_c_schemes
  have wr_p_tls := wrap h_p_tls
  have wr_p_meta := wrap h_p_meta
  have wr_c_meta := wrap h_c_meta
  have wr_p_flags := wrap h_p_flags
  have wr_c_flags := wrap h_c_flags
  have wr_p_pmin := wrap h_p_pmin
  have wr_p_pmax := wrap h_p_pmax
  have wr_c_pmin := wrap h_c_pmin
  have wr_c_pmax := wrap h_c_pmax
  have wr_p_conns := wrap h_p_conns
  have wr_c_conns := wrap h_c_conns
  have wr_p_redir := wrap h_p_redir
  have wr_c_redir := wrap h_c_redir
  have wr_p_req := wrap h_p_req
  have wr_c_req := wrap h_c_req
  have wr_p_resp := wrap h_p_resp
  have wr_c_resp := wrap h_c_resp
  have wr_c_lease := wrap h_c_lease
  have wr_host_narrow_ok := wrap h_host_narrow_ok
  have wr_c_host_exact := wrap h_c_host_exact
  have wl_0 : aFxWrap 0 = 0 := rfl
  have wl_1 : aFxWrap 1 = 1 := rfl
  have wl_2 : aFxWrap 2 = 2 := rfl
  have wl_3 : aFxWrap 3 = 3 := rfl
  have wl_4 : aFxWrap 4 = 4 := rfl
  have wl_5 : aFxWrap 5 = 5 := rfl
  have wl_7 : aFxWrap 7 = 7 := rfl
  have wl_8 : aFxWrap 8 = 8 := rfl
  have wl_12 : aFxWrap 12 = 12 := rfl
  have wl_14 : aFxWrap 14 = 14 := rfl
  have wl_15 : aFxWrap 15 = 15 := rfl
  have wl_16 : aFxWrap 16 = 16 := rfl
  have wl_31 : aFxWrap 31 = 31 := rfl
  have wl_39 : aFxWrap 39 = 39 := rfl
  have wl_56 : aFxWrap 56 = 56 := rfl
  have wl_63 : aFxWrap 63 = 63 := rfl
  have wl_127 : aFxWrap 127 = 127 := rfl
  have wl_128 : aFxWrap 128 = 128 := rfl
  have wl_2048 : aFxWrap 2048 = 2048 := rfl
  have wl_65535 : aFxWrap 65535 = 65535 := rfl
  have wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have s0 := wrap_and c_ops p_ops
  have s1 := wrap_and c_meta p_meta
  have s2 := wrap_and p_meta 1
  have s3 := wrap_and p_flags 3
  have s4 := wrap_and c_flags 2
  have s5 := wrap_and c_flags 4
  have s6 := wrap_and p_flags 4
  have s7 := wrap_and c_flags 1
  have s8 := wrap_and c_sinks p_sinks
  have s9 := wrap_and c_zones p_zones
  have s10 := wrap_and c_schemes p_schemes
  have s11 := wrap_and p_sinks 39
  have s12 := wrap_and c_sinks 39
  have s13 := wrap_and p_schemes 7
  have s14 := wrap_and p_schemes 56
  have s15 := wrap_and c_schemes 7
  have s16 := wrap_and c_schemes 56
  have s17 := wrap_and c_sinks 16
  unfold OsNetAccessExtracted.os_net_access_os_net_derive_allowed_core_typed at h
  try simp only [dite_eq_ite] at h
  try simp only [ite_else_false_eq_true] at h
  have r := h.2
  simp only [OsNetAccessExtracted.os_net_access_os_net_flag_p_typed, OsNetAccessExtracted.os_net_access_os_net_mask_p_typed,
    OsNetAccessExtracted.os_net_access_os_net_ops_shape_p_typed, OsNetAccessExtracted.os_net_access_os_net_sinks_shape_p_typed,
    OsNetAccessExtracted.os_net_access_os_net_cap_scheme_tls_p_typed, OsNetAccessExtracted.os_net_access_os_net_valid_ts_p_typed] at r
  try simp only [dite_eq_ite] at r
  try simp only [ite_else_false_eq_true, ite_bool_eq_true, ite_then_true_eq_true] at r
  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, wl_0,
    eq_self_iff_true, true_and, and_true, not_true_eq_false, false_and, or_false, and_false, Bool.false_eq_true] at r
  try simp only [OsNetAccessExtracted.os_net_access_os_net_mask_p_typed] at r
  try simp only [dite_eq_ite] at r
  try simp only [ite_else_false_eq_true, ite_bool_eq_true, ite_then_true_eq_true] at r
  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, wl_0,
    eq_self_iff_true, true_and, and_true, not_true_eq_false, false_and, or_false, and_false, Bool.false_eq_true] at r
  omega

theorem W4c_net_derive_preserves_ceiling
    (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
    live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops
    c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
    p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
    c_host_exact p_flow k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req
    k_resp k_flow : Int)
    (h_p_active : inFix61 p_active) (h_anc_alive : inFix61 anc_alive) (h_p_boot : inFix61 p_boot)
    (h_live_boot : inFix61 live_boot) (h_p_owner : inFix61 p_owner) (h_caller_dom : inFix61 caller_dom)
    (h_p_gen : inFix61 p_gen) (h_caller_gen : inFix61 caller_gen) (h_p_net_ep : inFix61 p_net_ep)
    (h_live_net_ep : inFix61 live_net_ep) (h_p_slot_ep : inFix61 p_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_p_lease : inFix61 p_lease) (h_quarantined : inFix61
    quarantined) (h_target_untrusted : inFix61 target_untrusted) (h_target_net_ok : inFix61 target_net_ok)
    (h_target_slots : inFix61 target_slots) (h_p_depth : inFix61 p_depth) (h_p_kind : inFix61 p_kind)
    (h_p_ops : inFix61 p_ops) (h_c_ops : inFix61 c_ops) (h_p_sinks : inFix61 p_sinks) (h_c_sinks : inFix61
    c_sinks) (h_p_zones : inFix61 p_zones) (h_c_zones : inFix61 c_zones) (h_p_schemes : inFix61 p_schemes)
    (h_c_schemes : inFix61 c_schemes) (h_p_tls : inFix61 p_tls) (h_p_meta : inFix61 p_meta) (h_c_meta :
    inFix61 c_meta) (h_p_flags : inFix61 p_flags) (h_c_flags : inFix61 c_flags) (h_p_pmin : inFix61 p_pmin)
    (h_p_pmax : inFix61 p_pmax) (h_c_pmin : inFix61 c_pmin) (h_c_pmax : inFix61 c_pmax) (h_p_conns : inFix61
    p_conns) (h_c_conns : inFix61 c_conns) (h_p_redir : inFix61 p_redir) (h_c_redir : inFix61 c_redir)
    (h_p_req : inFix61 p_req) (h_c_req : inFix61 c_req) (h_p_resp : inFix61 p_resp) (h_c_resp : inFix61
    c_resp) (h_c_lease : inFix61 c_lease) (h_host_narrow_ok : inFix61 host_narrow_ok) (h_c_host_exact :
    inFix61 c_host_exact) (h_p_flow : inFix61 p_flow) (h_k_ops : inFix61 k_ops) (h_k_sinks : inFix61 k_sinks)
    (h_k_zones : inFix61 k_zones) (h_k_schemes : inFix61 k_schemes) (h_k_tls : inFix61 k_tls) (h_k_meta :
    inFix61 k_meta) (h_k_pmin : inFix61 k_pmin) (h_k_pmax : inFix61 k_pmax) (h_k_conns : inFix61 k_conns)
    (h_k_redir : inFix61 k_redir) (h_k_req : inFix61 k_req) (h_k_resp : inFix61 k_resp) (h_k_flow : inFix61
    k_flow)
    (hw : os_whole_access_os_wc_net_within_p_typed 0 p_ops p_sinks p_zones p_schemes p_tls p_meta p_pmin p_pmax p_conns p_redir p_req p_resp p_flow k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow = true)
    (hd : OsNetAccessExtracted.os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true) :
    os_whole_access_os_wc_net_within_p_typed 0 c_ops c_sinks c_zones c_schemes p_tls c_meta c_pmin c_pmax c_conns c_redir c_req c_resp p_flow k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow = true := by
  have hp := (net_within_iff 0 p_ops p_sinks p_zones p_schemes p_tls p_meta p_pmin p_pmax p_conns p_redir p_req p_resp p_flow k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow (fix_of (by decide) (by decide)) h_p_ops h_p_sinks h_p_zones h_p_schemes h_p_tls h_p_meta h_p_pmin h_p_pmax h_p_conns h_p_redir h_p_req h_p_resp h_p_flow h_k_ops h_k_sinks h_k_zones h_k_schemes h_k_tls h_k_meta h_k_pmin h_k_pmax h_k_conns h_k_redir h_k_req h_k_resp h_k_flow).mp hw
  unfold netWR at hp
  have f := net_derive_facts p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact
    h_p_active h_anc_alive h_p_boot h_live_boot h_p_owner h_caller_dom h_p_gen h_caller_gen h_p_net_ep h_live_net_ep h_p_slot_ep h_live_slot_ep h_now_ms h_p_lease h_quarantined h_target_untrusted h_target_net_ok h_target_slots h_p_depth h_p_kind h_p_ops h_c_ops h_p_sinks h_c_sinks h_p_zones h_c_zones h_p_schemes h_c_schemes h_p_tls h_p_meta h_c_meta h_p_flags h_c_flags h_p_pmin h_p_pmax h_c_pmin h_c_pmax h_p_conns h_c_conns h_p_redir h_c_redir h_p_req h_c_req h_p_resp h_c_resp h_c_lease h_host_narrow_ok h_c_host_exact hd
  have b_c_ops := sub_bound (c := c_ops) (p := p_ops) (by omega) (by omega) (by omega)
  have b_c_sinks := sub_bound (c := c_sinks) (p := p_sinks) (by omega) (by omega) (by omega)
  have b_c_zones := sub_bound (c := c_zones) (p := p_zones) (by omega) (by omega) (by omega)
  have b_c_schemes := sub_bound (c := c_schemes) (p := p_schemes) (by omega) (by omega) (by omega)
  have b_c_meta := sub_bound (c := c_meta) (p := p_meta) (by omega) (by omega) (by omega)
  have t_c_ops := mask_subset_trans (c := c_ops) (p := p_ops) (k := k_ops) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have t_c_sinks := mask_subset_trans (c := c_sinks) (p := p_sinks) (k := k_sinks) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have t_c_zones := mask_subset_trans (c := c_zones) (p := p_zones) (k := k_zones) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have t_c_schemes := mask_subset_trans (c := c_schemes) (p := p_schemes) (k := k_schemes) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have t_c_meta := mask_subset_trans (c := c_meta) (p := p_meta) (k := k_meta) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  apply (net_within_iff 0 c_ops c_sinks c_zones c_schemes p_tls c_meta c_pmin c_pmax c_conns c_redir c_req c_resp p_flow k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow (fix_of (by decide) (by decide)) h_c_ops h_c_sinks h_c_zones h_c_schemes h_p_tls h_c_meta h_c_pmin h_c_pmax h_c_conns h_c_redir h_c_req h_c_resp h_p_flow h_k_ops h_k_sinks h_k_zones h_k_schemes h_k_tls h_k_meta h_k_pmin h_k_pmax h_k_conns h_k_redir h_k_req h_k_resp h_k_flow).mpr
  unfold netWR
  omega

-- Desktop sub-surface derivation (Desktop Root 17) unpacked to its attenuation facts.
theorem ui_derive_facts
    (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep
    live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease
    c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms
    quarantined : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive)
    (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner)
    (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen)
    (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61
    cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_p_cap_kind : inFix61 p_cap_kind) (h_p_kind :
    inFix61 p_kind) (h_p_rights : inFix61 p_rights) (h_p_in_mask : inFix61 p_in_mask) (h_p_depth : inFix61
    p_depth) (h_p_flags : inFix61 p_flags) (h_p_lease : inFix61 p_lease) (h_c_rights : inFix61 c_rights)
    (h_c_in_mask : inFix61 c_in_mask) (h_c_depth : inFix61 c_depth) (h_c_flags : inFix61 c_flags) (h_c_lease
    : inFix61 c_lease) (h_tgt_holder : inFix61 tgt_holder) (h_tgt_untrusted : inFix61 tgt_untrusted)
    (h_tgt_live : inFix61 tgt_live) (h_tgt_allowed : inFix61 tgt_allowed) (h_dom_slots : inFix61 dom_slots)
    (h_now_ms : inFix61 now_ms) (h_quarantined : inFix61 quarantined)
    (h : OsUiAccessExtracted.os_ui_access_os_ui_derive_sub_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined = true) :
    p_cap_kind = 1 /\ 0 <= p_rights /\ p_rights <= 15 /\ 0 <= c_rights /\ c_rights <= 15 /\
    aFxAndInt c_rights p_rights = c_rights /\ 0 <= p_in_mask /\ p_in_mask <= 31 /\ 0 <= c_in_mask /\ c_in_mask <= 31 /\
    aFxAndInt c_in_mask p_in_mask = c_in_mask := by
  have wr_cap_active := wrap h_cap_active
  have wr_tgt_dead := wrap h_tgt_dead
  have wr_anc_alive := wrap h_anc_alive
  have wr_cap_boot := wrap h_cap_boot
  have wr_live_boot := wrap h_live_boot
  have wr_cap_owner := wrap h_cap_owner
  have wr_caller_dom := wrap h_caller_dom
  have wr_cap_gen := wrap h_cap_gen
  have wr_caller_gen := wrap h_caller_gen
  have wr_cap_tgt_ep := wrap h_cap_tgt_ep
  have wr_live_tgt_ep := wrap h_live_tgt_ep
  have wr_cap_slot_ep := wrap h_cap_slot_ep
  have wr_live_slot_ep := wrap h_live_slot_ep
  have wr_p_cap_kind := wrap h_p_cap_kind
  have wr_p_kind := wrap h_p_kind
  have wr_p_rights := wrap h_p_rights
  have wr_p_in_mask := wrap h_p_in_mask
  have wr_p_depth := wrap h_p_depth
  have wr_p_flags := wrap h_p_flags
  have wr_p_lease := wrap h_p_lease
  have wr_c_rights := wrap h_c_rights
  have wr_c_in_mask := wrap h_c_in_mask
  have wr_c_depth := wrap h_c_depth
  have wr_c_flags := wrap h_c_flags
  have wr_c_lease := wrap h_c_lease
  have wr_tgt_holder := wrap h_tgt_holder
  have wr_tgt_untrusted := wrap h_tgt_untrusted
  have wr_tgt_live := wrap h_tgt_live
  have wr_tgt_allowed := wrap h_tgt_allowed
  have wr_dom_slots := wrap h_dom_slots
  have wr_now_ms := wrap h_now_ms
  have wr_quarantined := wrap h_quarantined
  have wl_0 : aFxWrap 0 = 0 := rfl
  have wl_1 : aFxWrap 1 = 1 := rfl
  have wl_2 : aFxWrap 2 = 2 := rfl
  have wl_3 : aFxWrap 3 = 3 := rfl
  have wl_4 : aFxWrap 4 = 4 := rfl
  have wl_5 : aFxWrap 5 = 5 := rfl
  have wl_7 : aFxWrap 7 = 7 := rfl
  have wl_8 : aFxWrap 8 = 8 := rfl
  have wl_12 : aFxWrap 12 = 12 := rfl
  have wl_14 : aFxWrap 14 = 14 := rfl
  have wl_15 : aFxWrap 15 = 15 := rfl
  have wl_16 : aFxWrap 16 = 16 := rfl
  have wl_31 : aFxWrap 31 = 31 := rfl
  have wl_39 : aFxWrap 39 = 39 := rfl
  have wl_56 : aFxWrap 56 = 56 := rfl
  have wl_63 : aFxWrap 63 = 63 := rfl
  have wl_127 : aFxWrap 127 = 127 := rfl
  have wl_128 : aFxWrap 128 = 128 := rfl
  have wl_2048 : aFxWrap 2048 = 2048 := rfl
  have wl_65535 : aFxWrap 65535 = 65535 := rfl
  have wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have s1 := wrap_and c_rights p_rights
  have s2 := wrap_and c_in_mask p_in_mask
  unfold OsUiAccessExtracted.os_ui_access_os_ui_derive_sub_ok_core_typed at h
  have a1 := dite_peel h
  have a2 := dite_peel a1.2
  have sh := a2.1
  simp only [OsUiAccessExtracted.os_ui_access_os_ui_derive_shape_ok_p_typed] at sh
  try simp only [dite_eq_ite] at sh
  try simp only [ite_else_false_eq_true] at sh
  simp only [OsUiAccessExtracted.os_ui_access_os_ui_in_p_typed, OsUiAccessExtracted.os_ui_access_os_ui_flag_p_typed,
    OsUiAccessExtracted.os_ui_access_os_ui_valid_ts_p_typed] at sh
  try simp only [dite_eq_ite] at sh
  try simp only [ite_else_false_eq_true, ite_bool_eq_true, ite_then_true_eq_true] at sh
  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at sh
  omega

theorem W4d_ui_derive_preserves_ceiling
    (cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep
    live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease
    c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms
    quarantined ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights : Int)
    (h_cap_active : inFix61 cap_active) (h_tgt_dead : inFix61 tgt_dead) (h_anc_alive : inFix61 anc_alive)
    (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner)
    (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen)
    (h_cap_tgt_ep : inFix61 cap_tgt_ep) (h_live_tgt_ep : inFix61 live_tgt_ep) (h_cap_slot_ep : inFix61
    cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_p_cap_kind : inFix61 p_cap_kind) (h_p_kind :
    inFix61 p_kind) (h_p_rights : inFix61 p_rights) (h_p_in_mask : inFix61 p_in_mask) (h_p_depth : inFix61
    p_depth) (h_p_flags : inFix61 p_flags) (h_p_lease : inFix61 p_lease) (h_c_rights : inFix61 c_rights)
    (h_c_in_mask : inFix61 c_in_mask) (h_c_depth : inFix61 c_depth) (h_c_flags : inFix61 c_flags) (h_c_lease
    : inFix61 c_lease) (h_tgt_holder : inFix61 tgt_holder) (h_tgt_untrusted : inFix61 tgt_untrusted)
    (h_tgt_live : inFix61 tgt_live) (h_tgt_allowed : inFix61 tgt_allowed) (h_dom_slots : inFix61 dom_slots)
    (h_now_ms : inFix61 now_ms) (h_quarantined : inFix61 quarantined) (h_ceil_kinds : inFix61 ceil_kinds)
    (h_ceil_surf_rights : inFix61 ceil_surf_rights) (h_ceil_in_mask : inFix61 ceil_in_mask)
    (h_ceil_cam_rights : inFix61 ceil_cam_rights)
    (hs : os_whole_access_os_wc_ui_within_p_typed 1 p_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true)
    (hi : os_whole_access_os_wc_ui_within_p_typed 2 p_in_mask ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true)
    (hd : OsUiAccessExtracted.os_ui_access_os_ui_derive_sub_ok_core_typed cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined = true) :
    os_whole_access_os_wc_ui_within_p_typed 1 c_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true /\
    (c_in_mask > 0 -> os_whole_access_os_wc_ui_within_p_typed 2 c_in_mask ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true) := by
  have ps := (ui_within_iff 1 p_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights (fix_of (by decide) (by decide)) h_p_rights h_ceil_kinds h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mp hs
  have pi := (ui_within_iff 2 p_in_mask ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights (fix_of (by decide) (by decide)) h_p_in_mask h_ceil_kinds h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mp hi
  unfold uiWR at ps pi
  have f := ui_derive_facts cap_active tgt_dead anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_tgt_ep live_tgt_ep cap_slot_ep live_slot_ep p_cap_kind p_kind p_rights p_in_mask p_depth p_flags p_lease c_rights c_in_mask c_depth c_flags c_lease tgt_holder tgt_untrusted tgt_live tgt_allowed dom_slots now_ms quarantined
    h_cap_active h_tgt_dead h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_tgt_ep h_live_tgt_ep h_cap_slot_ep h_live_slot_ep h_p_cap_kind h_p_kind h_p_rights h_p_in_mask h_p_depth h_p_flags h_p_lease h_c_rights h_c_in_mask h_c_depth h_c_flags h_c_lease h_tgt_holder h_tgt_untrusted h_tgt_live h_tgt_allowed h_dom_slots h_now_ms h_quarantined hd
  have k1 : os_whole_access_os_wc_kind_bit_typed 1 = 2 := by decide
  have k2 : os_whole_access_os_wc_kind_bit_typed 2 = 4 := by decide
  rw [k1] at ps
  rw [k2] at pi
  have tr := mask_subset_trans (c := c_rights) (p := p_rights) (k := ceil_surf_rights) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) f.2.2.2.2.2.1 (ps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
  have ti := mask_subset_trans (c := c_in_mask) (p := p_in_mask) (k := ceil_in_mask) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) f.2.2.2.2.2.2.2.2.2.2 (pi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
  refine And.intro ?_ ?_
  . apply (ui_within_iff 1 c_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights (fix_of (by decide) (by decide)) h_c_rights h_ceil_kinds h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mpr
    unfold uiWR
    rw [k1]
    exact And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (fun _ => And.intro (by omega) (by omega)) (And.intro (fun e => by omega) (And.intro (fun e => by omega)
      (And.intro (fun e => by omega) (And.intro ps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro (fun _ => tr)
      (And.intro (fun e => by omega) (fun e => by omega)))))))))))))))))
  . intro hc
    apply (ui_within_iff 2 c_in_mask ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights (fix_of (by decide) (by decide)) h_c_in_mask h_ceil_kinds h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mpr
    unfold uiWR
    rw [k2]
    exact And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (fun e => by omega) (And.intro (fun _ => And.intro (by omega) (by omega)) (And.intro (fun e => by omega)
      (And.intro (fun e => by omega) (And.intro pi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro (fun e => by omega)
      (And.intro (fun _ => ti) (fun e => by omega)))))))))))))))))

-- HW-HAL derivation (HW-HAL Root 6) unpacked to its attenuation facts.
theorem dev_derive_facts
    (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep
    cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined p_kind c_kind p_ops c_ops p_off p_len c_off
    c_len p_irqs c_irqs p_flags c_flags p_depth c_depth c_lease target_untrusted dom_slots : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
    (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom)
    (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep)
    (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61
    dev_quarantined) (h_p_kind : inFix61 p_kind) (h_c_kind : inFix61 c_kind) (h_p_ops : inFix61 p_ops)
    (h_c_ops : inFix61 c_ops) (h_p_off : inFix61 p_off) (h_p_len : inFix61 p_len) (h_c_off : inFix61 c_off)
    (h_c_len : inFix61 c_len) (h_p_irqs : inFix61 p_irqs) (h_c_irqs : inFix61 c_irqs) (h_p_flags : inFix61
    p_flags) (h_c_flags : inFix61 c_flags) (h_p_depth : inFix61 p_depth) (h_c_depth : inFix61 c_depth)
    (h_c_lease : inFix61 c_lease) (h_target_untrusted : inFix61 target_untrusted) (h_dom_slots : inFix61
    dom_slots)
    (h : OsDevAccessExtracted.os_dev_access_os_dev_derive_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined p_kind c_kind p_ops c_ops p_off p_len c_off c_len p_irqs c_irqs p_flags c_flags p_depth c_depth c_lease target_untrusted dom_slots = true) :
    c_kind = p_kind /\ 0 <= c_ops /\ c_ops <= 63 /\ 0 <= p_ops /\ p_ops <= 63 /\ aFxAndInt c_ops p_ops = c_ops /\
    0 <= p_off /\ p_off <= 4503599627370495 /\ 0 <= p_len /\ p_len <= 4503599627370495 /\ 0 <= c_off /\ c_off <= 4503599627370495 /\ 0 <= c_len /\
    c_len <= 4503599627370495 /\ c_off >= p_off /\ c_off - p_off <= p_len /\ c_len <= p_len - (c_off - p_off) /\
    0 <= c_irqs /\ c_irqs <= p_irqs := by
  have wr_cap_active := wrap h_cap_active
  have wr_anc_alive := wrap h_anc_alive
  have wr_cap_boot := wrap h_cap_boot
  have wr_live_boot := wrap h_live_boot
  have wr_cap_owner := wrap h_cap_owner
  have wr_caller_dom := wrap h_caller_dom
  have wr_cap_gen := wrap h_cap_gen
  have wr_caller_gen := wrap h_caller_gen
  have wr_cap_dev_ep := wrap h_cap_dev_ep
  have wr_live_dev_ep := wrap h_live_dev_ep
  have wr_cap_slot_ep := wrap h_cap_slot_ep
  have wr_live_slot_ep := wrap h_live_slot_ep
  have wr_now_ms := wrap h_now_ms
  have wr_lease_exp := wrap h_lease_exp
  have wr_dev_quarantined := wrap h_dev_quarantined
  have wr_p_kind := wrap h_p_kind
  have wr_c_kind := wrap h_c_kind
  have wr_p_ops := wrap h_p_ops
  have wr_c_ops := wrap h_c_ops
  have wr_p_off := wrap h_p_off
  have wr_p_len := wrap h_p_len
  have wr_c_off := wrap h_c_off
  have wr_c_len := wrap h_c_len
  have wr_p_irqs := wrap h_p_irqs
  have wr_c_irqs := wrap h_c_irqs
  have wr_p_flags := wrap h_p_flags
  have wr_c_flags := wrap h_c_flags
  have wr_p_depth := wrap h_p_depth
  have wr_c_depth := wrap h_c_depth
  have wr_c_lease := wrap h_c_lease
  have wr_target_untrusted := wrap h_target_untrusted
  have wr_dom_slots := wrap h_dom_slots
  have wl_0 : aFxWrap 0 = 0 := rfl
  have wl_1 : aFxWrap 1 = 1 := rfl
  have wl_2 : aFxWrap 2 = 2 := rfl
  have wl_3 : aFxWrap 3 = 3 := rfl
  have wl_4 : aFxWrap 4 = 4 := rfl
  have wl_5 : aFxWrap 5 = 5 := rfl
  have wl_7 : aFxWrap 7 = 7 := rfl
  have wl_8 : aFxWrap 8 = 8 := rfl
  have wl_12 : aFxWrap 12 = 12 := rfl
  have wl_14 : aFxWrap 14 = 14 := rfl
  have wl_15 : aFxWrap 15 = 15 := rfl
  have wl_16 : aFxWrap 16 = 16 := rfl
  have wl_31 : aFxWrap 31 = 31 := rfl
  have wl_39 : aFxWrap 39 = 39 := rfl
  have wl_56 : aFxWrap 56 = 56 := rfl
  have wl_63 : aFxWrap 63 = 63 := rfl
  have wl_127 : aFxWrap 127 = 127 := rfl
  have wl_128 : aFxWrap 128 = 128 := rfl
  have wl_2048 : aFxWrap 2048 = 2048 := rfl
  have wl_65535 : aFxWrap 65535 = 65535 := rfl
  have wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have s1 := wrap_and c_ops p_ops
  unfold OsDevAccessExtracted.os_dev_access_os_dev_derive_allowed_core_typed at h
  have a1 := dite_peel h
  have a2 := dite_peel a1.2
  have sh := a2.1
  have bd := a2.2
  simp only [OsDevAccessExtracted.os_dev_access_derive_shape_ok_typed] at sh
  try simp only [dite_eq_ite] at sh
  try simp only [ite_else_false_eq_true] at sh
  simp only [OsDevAccessExtracted.os_dev_access_in_p_typed, OsDevAccessExtracted.os_dev_access_bit_p_typed,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, wrap_and] at sh
  simp only [OsDevAccessExtracted.os_dev_access_derive_bounds_ok_typed] at bd
  try simp only [dite_eq_ite] at bd
  try simp only [ite_else_false_eq_true] at bd
  simp only [OsDevAccessExtracted.os_dev_access_nat_p_typed, OsDevAccessExtracted.os_dev_access_in_p_typed,
    Bool.and_eq_true, decide_eq_true_eq] at bd
  try simp only [aFxSubInt, aFxAddInt, wr_c_off, wr_p_off, wr_p_len, wr_p_depth] at bd
  have r1 : 0 <= c_off /\ c_off <= 4503599627370495 /\ 0 <= p_off /\ p_off <= 4503599627370495 /\ 0 <= p_len /\ p_len <= 4503599627370495 := by omega
  have b1 : inFix61 (c_off - p_off) := fix_of (by omega) (by omega)
  have b2 : inFix61 (p_len - (c_off - p_off)) := fix_of (by omega) (by omega)
  simp only [wrap b1, wrap b2] at bd
  omega

theorem W4e_dev_derive_preserves_ceiling
    (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep
    cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined p_kind c_kind p_ops c_ops p_off p_len c_off
    c_len p_irqs c_irqs p_flags c_flags p_depth c_depth c_lease target_untrusted dom_slots cls ceil_kinds
    ceil_class ceil_ops ceil_off ceil_len ceil_irqs : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
    (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom)
    (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep)
    (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61
    live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61
    dev_quarantined) (h_p_kind : inFix61 p_kind) (h_c_kind : inFix61 c_kind) (h_p_ops : inFix61 p_ops)
    (h_c_ops : inFix61 c_ops) (h_p_off : inFix61 p_off) (h_p_len : inFix61 p_len) (h_c_off : inFix61 c_off)
    (h_c_len : inFix61 c_len) (h_p_irqs : inFix61 p_irqs) (h_c_irqs : inFix61 c_irqs) (h_p_flags : inFix61
    p_flags) (h_c_flags : inFix61 c_flags) (h_p_depth : inFix61 p_depth) (h_c_depth : inFix61 c_depth)
    (h_c_lease : inFix61 c_lease) (h_target_untrusted : inFix61 target_untrusted) (h_dom_slots : inFix61
    dom_slots) (h_cls : inFix61 cls) (h_ceil_kinds : inFix61 ceil_kinds) (h_ceil_class : inFix61 ceil_class)
    (h_ceil_ops : inFix61 ceil_ops) (h_ceil_off : inFix61 ceil_off) (h_ceil_len : inFix61 ceil_len)
    (h_ceil_irqs : inFix61 ceil_irqs)
    (hw : os_whole_access_os_wc_dev_within_p_typed p_kind cls p_ops p_off p_len p_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs = true)
    (hd : OsDevAccessExtracted.os_dev_access_os_dev_derive_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined p_kind c_kind p_ops c_ops p_off p_len c_off c_len p_irqs c_irqs p_flags c_flags p_depth c_depth c_lease target_untrusted dom_slots = true) :
    os_whole_access_os_wc_dev_within_p_typed c_kind cls c_ops c_off c_len c_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs = true := by
  have hp := (dev_within_iff p_kind cls p_ops p_off p_len p_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs h_p_kind h_cls h_p_ops h_p_off h_p_len h_p_irqs h_ceil_kinds h_ceil_class h_ceil_ops h_ceil_off h_ceil_len h_ceil_irqs).mp hw
  unfold devWR at hp
  have f := dev_derive_facts cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined p_kind c_kind p_ops c_ops p_off p_len c_off c_len p_irqs c_irqs p_flags c_flags p_depth c_depth c_lease target_untrusted dom_slots
    h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined h_p_kind h_c_kind h_p_ops h_c_ops h_p_off h_p_len h_c_off h_c_len h_p_irqs h_c_irqs h_p_flags h_c_flags h_p_depth h_c_depth h_c_lease h_target_untrusted h_dom_slots hd
  have t := mask_subset_trans (c := c_ops) (p := p_ops) (k := ceil_ops) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) f.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply (dev_within_iff c_kind cls c_ops c_off c_len c_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs h_c_kind h_cls h_c_ops h_c_off h_c_len h_c_irqs h_ceil_kinds h_ceil_class h_ceil_ops h_ceil_off h_ceil_len h_ceil_irqs).mpr
  unfold devWR
  rw [f.1]
  omega

structure FsProj where
  kind : Int
  space : Int
  ops : Int
  types : Int
  sinks : Int
  meta_mask : Int
  max_cls : Int

-- Every field of a FsProj is a fixnum.
def FsProj.fix (a : FsProj) : Prop :=
  inFix61 a.kind /\ inFix61 a.space /\ inFix61 a.ops /\ inFix61 a.types /\ inFix61 a.sinks /\ inFix61 a.meta_mask /\ inFix61 a.max_cls

structure NetProj where
  ops : Int
  sinks : Int
  zones : Int
  schemes : Int
  tls : Int
  nmeta : Int
  pmin : Int
  pmax : Int
  conns : Int
  redir : Int
  req : Int
  resp : Int
  flow : Int

-- Every field of a NetProj is a fixnum.
def NetProj.fix (a : NetProj) : Prop :=
  inFix61 a.ops /\ inFix61 a.sinks /\ inFix61 a.zones /\ inFix61 a.schemes /\ inFix61 a.tls /\ inFix61 a.nmeta /\ inFix61 a.pmin /\ inFix61 a.pmax /\ inFix61 a.conns /\ inFix61 a.redir /\ inFix61 a.req /\ inFix61 a.resp /\ inFix61 a.flow

structure UiProj where
  rights : Int
  in_mask : Int

-- Every field of a UiProj is a fixnum.
def UiProj.fix (a : UiProj) : Prop :=
  inFix61 a.rights /\ inFix61 a.in_mask

structure DevProj where
  kind : Int
  cls : Int
  ops : Int
  off : Int
  len : Int
  irqs : Int

-- Every field of a DevProj is a fixnum.
def DevProj.fix (a : DevProj) : Prop :=
  inFix61 a.kind /\ inFix61 a.cls /\ inFix61 a.ops /\ inFix61 a.off /\ inFix61 a.len /\ inFix61 a.irqs

structure FsAux where
  p_active : Int
  p_anc_alive : Int
  p_boot : Int
  live_boot : Int
  p_owner : Int
  caller_dom : Int
  c_owner : Int
  p_gen : Int
  caller_gen : Int
  p_obj_ep : Int
  live_obj_ep : Int
  p_slot_ep : Int
  live_slot_ep : Int
  p_obj_id : Int
  c_obj_id : Int
  c_scoped : Int
  t_obj_exists : Int
  t_obj_owner : Int
  t_obj_cls : Int
  t_obj_type : Int
  t_obj_pol_ep : Int
  t_obj_foreign : Int
  c_grantor : Int
  c_pol_ep : Int
  p_flags : Int
  p_lease : Int
  p_depth : Int
  c_flags : Int
  c_lease : Int
  c_depth : Int
  c_obj_ep : Int
  scope_narrow_ok : Int
  dom_slots : Int
  target_untrusted : Int
  now_ms : Int

-- Every field of a FsAux is a fixnum.
def FsAux.fix (a : FsAux) : Prop :=
  inFix61 a.p_active /\ inFix61 a.p_anc_alive /\ inFix61 a.p_boot /\ inFix61 a.live_boot /\ inFix61 a.p_owner /\ inFix61 a.caller_dom /\ inFix61 a.c_owner /\ inFix61 a.p_gen /\ inFix61 a.caller_gen /\ inFix61 a.p_obj_ep /\ inFix61 a.live_obj_ep /\ inFix61 a.p_slot_ep /\ inFix61 a.live_slot_ep /\ inFix61 a.p_obj_id /\ inFix61 a.c_obj_id /\ inFix61 a.c_scoped /\ inFix61 a.t_obj_exists /\ inFix61 a.t_obj_owner /\ inFix61 a.t_obj_cls /\ inFix61 a.t_obj_type /\ inFix61 a.t_obj_pol_ep /\ inFix61 a.t_obj_foreign /\ inFix61 a.c_grantor /\ inFix61 a.c_pol_ep /\ inFix61 a.p_flags /\ inFix61 a.p_lease /\ inFix61 a.p_depth /\ inFix61 a.c_flags /\ inFix61 a.c_lease /\ inFix61 a.c_depth /\ inFix61 a.c_obj_ep /\ inFix61 a.scope_narrow_ok /\ inFix61 a.dom_slots /\ inFix61 a.target_untrusted /\ inFix61 a.now_ms

structure NetAux where
  p_active : Int
  anc_alive : Int
  p_boot : Int
  live_boot : Int
  p_owner : Int
  caller_dom : Int
  p_gen : Int
  caller_gen : Int
  p_net_ep : Int
  live_net_ep : Int
  p_slot_ep : Int
  live_slot_ep : Int
  now_ms : Int
  p_lease : Int
  quarantined : Int
  target_untrusted : Int
  target_net_ok : Int
  target_slots : Int
  p_depth : Int
  p_kind : Int
  p_flags : Int
  c_flags : Int
  c_lease : Int
  host_narrow_ok : Int
  c_host_exact : Int

-- Every field of a NetAux is a fixnum.
def NetAux.fix (a : NetAux) : Prop :=
  inFix61 a.p_active /\ inFix61 a.anc_alive /\ inFix61 a.p_boot /\ inFix61 a.live_boot /\ inFix61 a.p_owner /\ inFix61 a.caller_dom /\ inFix61 a.p_gen /\ inFix61 a.caller_gen /\ inFix61 a.p_net_ep /\ inFix61 a.live_net_ep /\ inFix61 a.p_slot_ep /\ inFix61 a.live_slot_ep /\ inFix61 a.now_ms /\ inFix61 a.p_lease /\ inFix61 a.quarantined /\ inFix61 a.target_untrusted /\ inFix61 a.target_net_ok /\ inFix61 a.target_slots /\ inFix61 a.p_depth /\ inFix61 a.p_kind /\ inFix61 a.p_flags /\ inFix61 a.c_flags /\ inFix61 a.c_lease /\ inFix61 a.host_narrow_ok /\ inFix61 a.c_host_exact

structure UiAux where
  cap_active : Int
  tgt_dead : Int
  anc_alive : Int
  cap_boot : Int
  live_boot : Int
  cap_owner : Int
  caller_dom : Int
  cap_gen : Int
  caller_gen : Int
  cap_tgt_ep : Int
  live_tgt_ep : Int
  cap_slot_ep : Int
  live_slot_ep : Int
  p_cap_kind : Int
  p_kind : Int
  p_depth : Int
  p_flags : Int
  p_lease : Int
  c_depth : Int
  c_flags : Int
  c_lease : Int
  tgt_holder : Int
  tgt_untrusted : Int
  tgt_live : Int
  tgt_allowed : Int
  dom_slots : Int
  now_ms : Int
  quarantined : Int

-- Every field of a UiAux is a fixnum.
def UiAux.fix (a : UiAux) : Prop :=
  inFix61 a.cap_active /\ inFix61 a.tgt_dead /\ inFix61 a.anc_alive /\ inFix61 a.cap_boot /\ inFix61 a.live_boot /\ inFix61 a.cap_owner /\ inFix61 a.caller_dom /\ inFix61 a.cap_gen /\ inFix61 a.caller_gen /\ inFix61 a.cap_tgt_ep /\ inFix61 a.live_tgt_ep /\ inFix61 a.cap_slot_ep /\ inFix61 a.live_slot_ep /\ inFix61 a.p_cap_kind /\ inFix61 a.p_kind /\ inFix61 a.p_depth /\ inFix61 a.p_flags /\ inFix61 a.p_lease /\ inFix61 a.c_depth /\ inFix61 a.c_flags /\ inFix61 a.c_lease /\ inFix61 a.tgt_holder /\ inFix61 a.tgt_untrusted /\ inFix61 a.tgt_live /\ inFix61 a.tgt_allowed /\ inFix61 a.dom_slots /\ inFix61 a.now_ms /\ inFix61 a.quarantined

structure DevAux where
  cap_active : Int
  anc_alive : Int
  cap_boot : Int
  live_boot : Int
  cap_owner : Int
  caller_dom : Int
  cap_gen : Int
  caller_gen : Int
  cap_dev_ep : Int
  live_dev_ep : Int
  cap_slot_ep : Int
  live_slot_ep : Int
  now_ms : Int
  lease_exp : Int
  dev_quarantined : Int
  p_flags : Int
  c_flags : Int
  p_depth : Int
  c_depth : Int
  c_lease : Int
  target_untrusted : Int
  dom_slots : Int

-- Every field of a DevAux is a fixnum.
def DevAux.fix (a : DevAux) : Prop :=
  inFix61 a.cap_active /\ inFix61 a.anc_alive /\ inFix61 a.cap_boot /\ inFix61 a.live_boot /\ inFix61 a.cap_owner /\ inFix61 a.caller_dom /\ inFix61 a.cap_gen /\ inFix61 a.caller_gen /\ inFix61 a.cap_dev_ep /\ inFix61 a.live_dev_ep /\ inFix61 a.cap_slot_ep /\ inFix61 a.live_slot_ep /\ inFix61 a.now_ms /\ inFix61 a.lease_exp /\ inFix61 a.dev_quarantined /\ inFix61 a.p_flags /\ inFix61 a.c_flags /\ inFix61 a.p_depth /\ inFix61 a.c_depth /\ inFix61 a.c_lease /\ inFix61 a.target_untrusted /\ inFix61 a.dom_slots

-- One AlienFS derivation step between two cap projections (some lifecycle and auxiliary arguments admit it).
def fsStep (a b : FsProj) : Prop :=
  b.fix /\ exists x : FsAux, x.fix /\
    OsAccessExtracted.os_acc_derive_allowed_core_typed x.p_active x.p_anc_alive x.p_boot x.live_boot x.p_owner x.caller_dom x.c_owner x.p_gen x.caller_gen x.p_obj_ep x.live_obj_ep x.p_slot_ep x.live_slot_ep a.space b.space x.p_obj_id x.c_obj_id a.kind b.kind x.c_scoped x.t_obj_exists x.t_obj_owner x.t_obj_cls x.t_obj_type x.t_obj_pol_ep x.t_obj_foreign x.c_grantor x.c_pol_ep a.ops a.types a.sinks a.meta_mask x.p_flags a.max_cls x.p_lease x.p_depth b.ops b.types b.sinks b.meta_mask x.c_flags b.max_cls x.c_lease x.c_depth x.c_obj_ep x.scope_narrow_ok x.dom_slots x.target_untrusted x.now_ms = true

-- One AlienNet derivation step (the derive wrapper copies the TLS mode and flow method verbatim).
def netStep (a b : NetProj) : Prop :=
  b.fix /\ b.tls = a.tls /\ b.flow = a.flow /\ exists x : NetAux, x.fix /\
    OsNetAccessExtracted.os_net_access_os_net_derive_allowed_core_typed x.p_active x.anc_alive x.p_boot x.live_boot x.p_owner x.caller_dom x.p_gen x.caller_gen x.p_net_ep x.live_net_ep x.p_slot_ep x.live_slot_ep x.now_ms x.p_lease x.quarantined x.target_untrusted x.target_net_ok x.target_slots x.p_depth x.p_kind a.ops b.ops a.sinks b.sinks a.zones b.zones a.schemes b.schemes a.tls a.nmeta b.nmeta x.p_flags x.c_flags a.pmin a.pmax b.pmin b.pmax a.conns b.conns a.redir b.redir a.req b.req a.resp b.resp x.c_lease x.host_narrow_ok x.c_host_exact = true

-- One Desktop sub-surface derivation step (SURFACE rights and the paired INPUT mask).
def uiStep (a b : UiProj) : Prop :=
  b.fix /\ exists x : UiAux, x.fix /\
    OsUiAccessExtracted.os_ui_access_os_ui_derive_sub_ok_core_typed x.cap_active x.tgt_dead x.anc_alive x.cap_boot x.live_boot x.cap_owner x.caller_dom x.cap_gen x.caller_gen x.cap_tgt_ep x.live_tgt_ep x.cap_slot_ep x.live_slot_ep x.p_cap_kind x.p_kind a.rights a.in_mask x.p_depth x.p_flags x.p_lease b.rights b.in_mask x.c_depth x.c_flags x.c_lease x.tgt_holder x.tgt_untrusted x.tgt_live x.tgt_allowed x.dom_slots x.now_ms x.quarantined = true

-- One HW-HAL derivation step (the device class is inherited).
def devStep (a b : DevProj) : Prop :=
  b.fix /\ b.cls = a.cls /\ exists x : DevAux, x.fix /\
    OsDevAccessExtracted.os_dev_access_os_dev_derive_allowed_core_typed x.cap_active x.anc_alive x.cap_boot x.live_boot x.cap_owner x.caller_dom x.cap_gen x.caller_gen x.cap_dev_ep x.live_dev_ep x.cap_slot_ep x.live_slot_ep x.now_ms x.lease_exp x.dev_quarantined a.kind b.kind a.ops b.ops a.off a.len b.off b.len a.irqs b.irqs x.p_flags x.c_flags x.p_depth x.c_depth x.c_lease x.target_untrusted x.dom_slots = true

-- A derivation chain from a through the list for a step relation.
def chainOk {t : Type} (step : t -> t -> Prop) : t -> List t -> Prop
  | _, [] => True
  | x, y :: rest => step x y /\ chainOk step y rest

-- The last element of a chain.
def lastOf {t : Type} : t -> List t -> t
  | x, [] => x
  | _, y :: rest => lastOf y rest

theorem chain_preserves {t : Type} (step : t -> t -> Prop) (inv : t -> Prop)
    (hs : forall x y, inv x -> step x y -> inv y) : forall (l : List t) (x : t), inv x -> chainOk step x l -> inv (lastOf x l) := by
  intro l
  induction l with
  | nil => intro x hx _; exact hx
  | cons y rest ih =>
    intro x hx hc
    exact ih y (hs x y hx hc.1) hc.2

-- The UI chain step keeps both the SURFACE row and the paired INPUT row (any mask) within the ceiling.
theorem ui_step_within (ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights : Int) (h_ceil_kinds : inFix61 ceil_kinds)
    (h_ceil_surf_rights : inFix61 ceil_surf_rights) (h_ceil_in_mask : inFix61 ceil_in_mask)
    (h_ceil_cam_rights : inFix61 ceil_cam_rights) (pr pm cr cm : Int) (h_pr : inFix61 pr) (h_pm : inFix61 pm)
    (h_cr : inFix61 cr) (h_cm : inFix61 cm) (hcr : aFxAndInt cr pr = cr) (hcm : aFxAndInt cm pm = cm)
    (hb : 0 <= cr /\ cr <= 15 /\ 0 <= cm /\ cm <= 31)
    (hs : os_whole_access_os_wc_ui_within_p_typed 1 pr ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true)
    (hi : os_whole_access_os_wc_ui_within_p_typed 2 pm ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true) :
    os_whole_access_os_wc_ui_within_p_typed 1 cr ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true /\
    os_whole_access_os_wc_ui_within_p_typed 2 cm ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = true := by
  have f1 : inFix61 1 := fix_of (by decide) (by decide)
  have f2 : inFix61 2 := fix_of (by decide) (by decide)
  have ps := (ui_within_iff 1 pr ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights f1 h_pr h_ceil_kinds
    h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mp hs
  have pi := (ui_within_iff 2 pm ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights f2 h_pm h_ceil_kinds
    h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mp hi
  unfold uiWR at ps pi
  have k1 : os_whole_access_os_wc_kind_bit_typed 1 = 2 := by decide
  have k2 : os_whole_access_os_wc_kind_bit_typed 2 = 4 := by decide
  rw [k1] at ps
  rw [k2] at pi
  have p1 := ps.2.2.2.2.2.2.2.2.2.2.1 rfl
  have p2 := pi.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have tr := mask_subset_trans (c := cr) (p := pr) (k := ceil_surf_rights) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hcr (ps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
  have ti := mask_subset_trans (c := cm) (p := pm) (k := ceil_in_mask) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hcm (pi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
  refine And.intro ?_ ?_
  . apply (ui_within_iff 1 cr ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights f1 h_cr h_ceil_kinds
      h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mpr
    unfold uiWR
    rw [k1]
    exact And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (fun _ => And.intro (by omega) (by omega)) (And.intro (fun e => by omega) (And.intro (fun e => by omega)
      (And.intro (fun e => by omega) (And.intro ps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro (fun _ => tr)
      (And.intro (fun e => by omega) (fun e => by omega)))))))))))))))))
  . apply (ui_within_iff 2 cm ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights f2 h_cm h_ceil_kinds
      h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mpr
    unfold uiWR
    rw [k2]
    exact And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (fun e => by omega) (And.intro (fun _ => And.intro (by omega) (by omega)) (And.intro (fun e => by omega)
      (And.intro (fun e => by omega) (And.intro pi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro (fun e => by omega)
      (And.intro (fun _ => ti) (fun e => by omega)))))))))))))))))

theorem W4f_chain_preserves_ceiling
    (ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls : Int)
    (h_ceil_space : inFix61 ceil_space) (h_ceil_kinds : inFix61 ceil_kinds) (h_ceil_ops : inFix61 ceil_ops)
    (h_ceil_types : inFix61 ceil_types) (h_ceil_sinks : inFix61 ceil_sinks) (h_ceil_meta : inFix61 ceil_meta)
    (h_ceil_max_cls : inFix61 ceil_max_cls)
    (k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow : Int)
    (h_k_ops : inFix61 k_ops) (h_k_sinks : inFix61 k_sinks) (h_k_zones : inFix61 k_zones) (h_k_schemes :
    inFix61 k_schemes) (h_k_tls : inFix61 k_tls) (h_k_meta : inFix61 k_meta) (h_k_pmin : inFix61 k_pmin)
    (h_k_pmax : inFix61 k_pmax) (h_k_conns : inFix61 k_conns) (h_k_redir : inFix61 k_redir) (h_k_req :
    inFix61 k_req) (h_k_resp : inFix61 k_resp) (h_k_flow : inFix61 k_flow)
    (u_kinds u_surf u_in u_cam : Int) (h_u_kinds : inFix61 u_kinds) (h_u_surf : inFix61 u_surf)
    (h_u_in : inFix61 u_in) (h_u_cam : inFix61 u_cam)
    (d_kinds d_class d_ops d_off d_len d_irqs : Int) (h_d_kinds : inFix61 d_kinds) (h_d_class : inFix61 d_class)
    (h_d_ops : inFix61 d_ops) (h_d_off : inFix61 d_off) (h_d_len : inFix61 d_len) (h_d_irqs : inFix61 d_irqs) :
    (forall (l : List FsProj) (m0 : FsProj), m0.fix -> chainOk fsStep m0 l ->
      os_whole_access_os_wc_fs_within_p_typed m0.kind m0.space m0.ops m0.types m0.sinks m0.meta_mask m0.max_cls ceil_space
        ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls = true ->
      os_whole_access_os_wc_fs_within_p_typed (lastOf m0 l).kind (lastOf m0 l).space (lastOf m0 l).ops (lastOf m0 l).types
        (lastOf m0 l).sinks (lastOf m0 l).meta_mask (lastOf m0 l).max_cls ceil_space ceil_kinds ceil_ops ceil_types
        ceil_sinks ceil_meta ceil_max_cls = true) /\
    (forall (l : List NetProj) (m0 : NetProj), m0.fix -> chainOk netStep m0 l ->
      os_whole_access_os_wc_net_within_p_typed 0 m0.ops m0.sinks m0.zones m0.schemes m0.tls m0.nmeta m0.pmin m0.pmax m0.conns m0.redir m0.req m0.resp m0.flow k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow = true ->
      os_whole_access_os_wc_net_within_p_typed 0 (lastOf m0 l).ops (lastOf m0 l).sinks (lastOf m0 l).zones (lastOf m0 l).schemes (lastOf m0 l).tls (lastOf m0 l).nmeta (lastOf m0 l).pmin (lastOf m0 l).pmax (lastOf m0 l).conns (lastOf m0 l).redir (lastOf m0 l).req (lastOf m0 l).resp (lastOf m0 l).flow
        k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow = true) /\
    (forall (l : List UiProj) (m0 : UiProj), m0.fix -> chainOk uiStep m0 l ->
      os_whole_access_os_wc_ui_within_p_typed 1 m0.rights u_kinds u_surf u_in u_cam = true ->
      os_whole_access_os_wc_ui_within_p_typed 2 m0.in_mask u_kinds u_surf u_in u_cam = true ->
      os_whole_access_os_wc_ui_within_p_typed 1 (lastOf m0 l).rights u_kinds u_surf u_in u_cam = true /\
      os_whole_access_os_wc_ui_within_p_typed 2 (lastOf m0 l).in_mask u_kinds u_surf u_in u_cam = true) /\
    (forall (l : List DevProj) (m0 : DevProj), m0.fix -> chainOk devStep m0 l ->
      os_whole_access_os_wc_dev_within_p_typed m0.kind m0.cls m0.ops m0.off m0.len m0.irqs d_kinds d_class d_ops d_off d_len
        d_irqs = true ->
      os_whole_access_os_wc_dev_within_p_typed (lastOf m0 l).kind (lastOf m0 l).cls (lastOf m0 l).ops (lastOf m0 l).off
        (lastOf m0 l).len (lastOf m0 l).irqs d_kinds d_class d_ops d_off d_len d_irqs = true) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro l m0 hf hc hw
    have r := chain_preserves fsStep (fun x => x.fix /\ os_whole_access_os_wc_fs_within_p_typed x.kind x.space x.ops x.types
        x.sinks x.meta_mask x.max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls = true)
      (fun a b hx hs => by
        refine And.intro hs.1 ?_
        cases hs.2 with
        | intro x hxd =>
          have hxx := hxd.1
          exact W4b_fs_derive_preserves_ceiling x.p_active x.p_anc_alive x.p_boot x.live_boot x.p_owner x.caller_dom x.c_owner x.p_gen x.caller_gen x.p_obj_ep x.live_obj_ep x.p_slot_ep x.live_slot_ep a.space b.space x.p_obj_id x.c_obj_id a.kind b.kind x.c_scoped x.t_obj_exists x.t_obj_owner x.t_obj_cls x.t_obj_type x.t_obj_pol_ep x.t_obj_foreign x.c_grantor x.c_pol_ep a.ops a.types a.sinks a.meta_mask x.p_flags a.max_cls x.p_lease x.p_depth b.ops b.types b.sinks b.meta_mask x.c_flags b.max_cls x.c_lease x.c_depth x.c_obj_ep x.scope_narrow_ok x.dom_slots x.target_untrusted x.now_ms ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls
            (hxx.1) (hxx.2.1) (hxx.2.2.1) (hxx.2.2.2.1) (hxx.2.2.2.2.1) (hxx.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.1) (hx.1.2.1) (hs.1.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hx.1.1) (hs.1.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hx.1.2.2.1) (hx.1.2.2.2.1) (hx.1.2.2.2.2.1) (hx.1.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hx.1.2.2.2.2.2.2) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hs.1.2.2.1) (hs.1.2.2.2.1) (hs.1.2.2.2.2.1) (hs.1.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hs.1.2.2.2.2.2.2) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) h_ceil_space h_ceil_kinds h_ceil_ops h_ceil_types h_ceil_sinks h_ceil_meta h_ceil_max_cls
            hx.2 hxd.2)
      l m0 (And.intro hf hw) hc
    exact r.2
  . intro l m0 hf hc hw
    have r := chain_preserves netStep (fun x => x.fix /\ os_whole_access_os_wc_net_within_p_typed 0 x.ops x.sinks x.zones x.schemes x.tls x.nmeta x.pmin x.pmax x.conns x.redir x.req x.resp x.flow k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow = true)
      (fun a b hx hs => by
        refine And.intro hs.1 ?_
        cases hs.2.2.2 with
        | intro x hxd =>
          have hxx := hxd.1
          rw [hs.2.1, hs.2.2.1]
          exact W4c_net_derive_preserves_ceiling x.p_active x.anc_alive x.p_boot x.live_boot x.p_owner x.caller_dom x.p_gen x.caller_gen x.p_net_ep x.live_net_ep x.p_slot_ep x.live_slot_ep x.now_ms x.p_lease x.quarantined x.target_untrusted x.target_net_ok x.target_slots x.p_depth x.p_kind a.ops b.ops a.sinks b.sinks a.zones b.zones a.schemes b.schemes a.tls a.nmeta b.nmeta x.p_flags x.c_flags a.pmin a.pmax b.pmin b.pmax a.conns b.conns a.redir b.redir a.req b.req a.resp b.resp x.c_lease x.host_narrow_ok x.c_host_exact a.flow k_ops k_sinks k_zones k_schemes k_tls k_meta k_pmin k_pmax k_conns k_redir k_req k_resp k_flow
            (hxx.1) (hxx.2.1) (hxx.2.2.1) (hxx.2.2.2.1) (hxx.2.2.2.2.1) (hxx.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hx.1.1) (hs.1.1) (hx.1.2.1) (hs.1.2.1) (hx.1.2.2.1) (hs.1.2.2.1) (hx.1.2.2.2.1) (hs.1.2.2.2.1) (hx.1.2.2.2.2.1) (hx.1.2.2.2.2.2.1) (hs.1.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hx.1.2.2.2.2.2.2.1) (hx.1.2.2.2.2.2.2.2.1) (hs.1.2.2.2.2.2.2.1) (hs.1.2.2.2.2.2.2.2.1) (hx.1.2.2.2.2.2.2.2.2.1) (hs.1.2.2.2.2.2.2.2.2.1) (hx.1.2.2.2.2.2.2.2.2.2.1) (hs.1.2.2.2.2.2.2.2.2.2.1) (hx.1.2.2.2.2.2.2.2.2.2.2.1) (hs.1.2.2.2.2.2.2.2.2.2.2.1) (hx.1.2.2.2.2.2.2.2.2.2.2.2.1) (hs.1.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (hx.1.2.2.2.2.2.2.2.2.2.2.2.2) h_k_ops h_k_sinks h_k_zones h_k_schemes h_k_tls h_k_meta h_k_pmin h_k_pmax h_k_conns h_k_redir h_k_req h_k_resp h_k_flow
            hx.2 hxd.2)
      l m0 (And.intro hf hw) hc
    exact r.2
  . intro l m0 hf hc hs0 hi0
    have r := chain_preserves uiStep (fun x => x.fix /\ os_whole_access_os_wc_ui_within_p_typed 1 x.rights u_kinds u_surf u_in
        u_cam = true /\ os_whole_access_os_wc_ui_within_p_typed 2 x.in_mask u_kinds u_surf u_in u_cam = true)
      (fun a b hx hs => by
        refine And.intro hs.1 ?_
        cases hs.2 with
        | intro x hxd =>
          have hxx := hxd.1
          have f := ui_derive_facts x.cap_active x.tgt_dead x.anc_alive x.cap_boot x.live_boot x.cap_owner x.caller_dom x.cap_gen x.caller_gen x.cap_tgt_ep x.live_tgt_ep x.cap_slot_ep x.live_slot_ep x.p_cap_kind x.p_kind a.rights a.in_mask x.p_depth x.p_flags x.p_lease b.rights b.in_mask x.c_depth x.c_flags x.c_lease x.tgt_holder x.tgt_untrusted x.tgt_live x.tgt_allowed x.dom_slots x.now_ms x.quarantined
            (hxx.1) (hxx.2.1) (hxx.2.2.1) (hxx.2.2.2.1) (hxx.2.2.2.2.1) (hxx.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hx.1.1) (hx.1.2) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hs.1.1) (hs.1.2) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hxd.2
          exact ui_step_within u_kinds u_surf u_in u_cam h_u_kinds h_u_surf h_u_in h_u_cam a.rights a.in_mask b.rights
            b.in_mask hx.1.1 hx.1.2 hs.1.1 hs.1.2 f.2.2.2.2.2.1 f.2.2.2.2.2.2.2.2.2.2
            (And.intro f.2.2.2.1 (And.intro f.2.2.2.2.1 (And.intro f.2.2.2.2.2.2.2.2.1 f.2.2.2.2.2.2.2.2.2.1))) hx.2.1 hx.2.2)
      l m0 (And.intro hf (And.intro hs0 hi0)) hc
    exact r.2
  . intro l m0 hf hc hw
    have r := chain_preserves devStep (fun x => x.fix /\ os_whole_access_os_wc_dev_within_p_typed x.kind x.cls x.ops x.off x.len
        x.irqs d_kinds d_class d_ops d_off d_len d_irqs = true)
      (fun a b hx hs => by
        refine And.intro hs.1 ?_
        cases hs.2.2 with
        | intro x hxd =>
          have hxx := hxd.1
          rw [hs.2.1]
          exact W4e_dev_derive_preserves_ceiling x.cap_active x.anc_alive x.cap_boot x.live_boot x.cap_owner x.caller_dom x.cap_gen x.caller_gen x.cap_dev_ep x.live_dev_ep x.cap_slot_ep x.live_slot_ep x.now_ms x.lease_exp x.dev_quarantined a.kind b.kind a.ops b.ops a.off a.len b.off b.len a.irqs b.irqs x.p_flags x.c_flags x.p_depth x.c_depth x.c_lease x.target_untrusted x.dom_slots a.cls d_kinds d_class d_ops d_off d_len d_irqs
            (hxx.1) (hxx.2.1) (hxx.2.2.1) (hxx.2.2.2.1) (hxx.2.2.2.2.1) (hxx.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hx.1.1) (hs.1.1) (hx.1.2.2.1) (hs.1.2.2.1) (hx.1.2.2.2.1) (hx.1.2.2.2.2.1) (hs.1.2.2.2.1) (hs.1.2.2.2.2.1) (hx.1.2.2.2.2.2) (hs.1.2.2.2.2.2) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hxx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (hx.1.2.1) h_d_kinds h_d_class h_d_ops h_d_off h_d_len h_d_irqs hx.2 hxd.2)
      l m0 (And.intro hf hw) hc
    exact r.2

-- ===========================================================================
-- 9. W5: composition soundness and scalar equivalence
-- ===========================================================================

theorem W5c_bridges :
    OsWholeSystemExtracted.os_access_os_acc_valid_id_p_typed = OsAccessExtracted.os_acc_valid_id_p_typed /\
    OsWholeSystemExtracted.os_access_os_acc_valid_masks_p_typed = OsAccessExtracted.os_acc_valid_masks_p_typed /\
    OsWholeSystemExtracted.os_access_os_acc_lease_ok_typed = OsAccessExtracted.os_acc_lease_ok_typed /\
    OsWholeSystemExtracted.os_access_os_acc_lifecycle_ok_typed = OsAccessExtracted.os_acc_lifecycle_ok_typed /\
    OsWholeSystemExtracted.os_access_os_acc_hwm_next_typed = OsAccessExtracted.os_acc_hwm_next_typed /\
    OsWholeSystemExtracted.os_access_os_acc_sink_gate_ok_typed = OsAccessExtracted.os_acc_sink_gate_ok_typed /\
    OsWholeSystemExtracted.os_access_os_acc_egress_allowed_core_typed = OsAccessExtracted.os_acc_egress_allowed_core_typed /\
    OsWholeSystemExtracted.os_access_os_acc_obj_common_ok_typed = OsAccessExtracted.os_acc_obj_common_ok_typed /\
    OsWholeSystemExtracted.os_access_os_acc_obj_target_ok_typed = OsAccessExtracted.os_acc_obj_target_ok_typed /\
    OsWholeSystemExtracted.os_access_os_acc_visible_mode_ok_typed = OsAccessExtracted.os_acc_visible_mode_ok_typed /\
    OsWholeSystemExtracted.os_access_os_acc_entry_visible_core_typed = OsAccessExtracted.os_acc_entry_visible_core_typed /\
    OsWholeSystemExtracted.os_access_os_acc_flow_obj_ok_typed = OsAccessExtracted.os_acc_flow_obj_ok_typed /\
    OsWholeSystemExtracted.os_access_os_acc_flow_allowed_core_typed = OsAccessExtracted.os_acc_flow_allowed_core_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_valid_id_p_typed = OsNetAccessExtracted.os_net_access_os_net_valid_id_p_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_valid_ts_p_typed = OsNetAccessExtracted.os_net_access_os_net_valid_ts_p_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_mask_p_typed = OsNetAccessExtracted.os_net_access_os_net_mask_p_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_lease_ok_typed = OsNetAccessExtracted.os_net_access_os_net_lease_ok_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_prov_ok_typed = OsNetAccessExtracted.os_net_access_os_net_prov_ok_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_ops_shape_p_typed = OsNetAccessExtracted.os_net_access_os_net_ops_shape_p_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_sinks_shape_p_typed = OsNetAccessExtracted.os_net_access_os_net_sinks_shape_p_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_cap_scheme_tls_p_typed = OsNetAccessExtracted.os_net_access_os_net_cap_scheme_tls_p_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_cap_live_nq_p_typed = OsNetAccessExtracted.os_net_access_os_net_cap_live_nq_p_typed /\
    OsWholeSystemExtracted.os_net_access_os_net_flow_pair_ok_typed = OsNetAccessExtracted.os_net_access_os_net_flow_pair_ok_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_flag_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_flag_p_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_in_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_in_p_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_valid_id_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_valid_id_p_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_valid_ts_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_valid_ts_p_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_lease_ok_typed = OsUiAccessExtracted.os_ui_access_os_ui_lease_ok_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_lifecycle_ok_typed = OsUiAccessExtracted.os_ui_access_os_ui_lifecycle_ok_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_layer_table_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_layer_table_p_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_layer_allowed_core_typed = OsUiAccessExtracted.os_ui_access_os_ui_layer_allowed_core_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_commit_allowed_core_typed = OsUiAccessExtracted.os_ui_access_os_ui_commit_allowed_core_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_complete_domain_p_typed = OsUiAccessExtracted.os_ui_access_os_ui_complete_domain_p_typed /\
    OsWholeSystemExtracted.os_ui_access_os_ui_consent_complete_ok_core_typed = OsUiAccessExtracted.os_ui_access_os_ui_consent_complete_ok_core_typed /\
    OsWholeSystemExtracted.os_dev_access_id_p_typed = OsDevAccessExtracted.os_dev_access_id_p_typed /\
    OsWholeSystemExtracted.os_dev_access_nat_p_typed = OsDevAccessExtracted.os_dev_access_nat_p_typed /\
    OsWholeSystemExtracted.os_dev_access_bit_p_typed = OsDevAccessExtracted.os_dev_access_bit_p_typed /\
    OsWholeSystemExtracted.os_dev_access_in_p_typed = OsDevAccessExtracted.os_dev_access_in_p_typed /\
    OsWholeSystemExtracted.os_dev_access_pow2_p_typed = OsDevAccessExtracted.os_dev_access_pow2_p_typed /\
    OsWholeSystemExtracted.os_dev_access_page_p_typed = OsDevAccessExtracted.os_dev_access_page_p_typed /\
    OsWholeSystemExtracted.os_dev_access_lease_ok_typed = OsDevAccessExtracted.os_dev_access_lease_ok_typed /\
    OsWholeSystemExtracted.os_dev_access_os_dev_lifecycle_ok_typed = OsDevAccessExtracted.os_dev_access_os_dev_lifecycle_ok_typed /\
    OsWholeSystemExtracted.os_dev_access_dma_frame_ok_typed = OsDevAccessExtracted.os_dev_access_dma_frame_ok_typed /\
    OsWholeSystemExtracted.os_dev_access_os_dev_dma_map_allowed_core_typed = OsDevAccessExtracted.os_dev_access_os_dev_dma_map_allowed_core_typed /\
    OsWholeSystemExtracted.os_dev_access_flash_geom_ok_typed = OsDevAccessExtracted.os_dev_access_flash_geom_ok_typed /\
    OsWholeSystemExtracted.os_dev_access_os_flash_op_ok_typed = OsDevAccessExtracted.os_dev_access_os_flash_op_ok_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_valid_id_p_typed = OsBootAccessExtracted.os_boot_access_os_ba_valid_id_p_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_valid_ctr_p_typed = OsBootAccessExtracted.os_boot_access_os_ba_valid_ctr_p_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_tier_bit_typed = OsBootAccessExtracted.os_boot_access_os_ba_tier_bit_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_release_admit_core_typed = OsBootAccessExtracted.os_boot_access_os_ba_release_admit_core_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_update_admit_core_typed = OsBootAccessExtracted.os_boot_access_os_ba_update_admit_core_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_tier_in_mask_typed = OsBootAccessExtracted.os_boot_access_os_ba_tier_in_mask_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_arch_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_arch_ok_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_image_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_image_ok_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_launch_dom_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_launch_dom_ok_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_launch_sem_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_launch_sem_ok_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_launch_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_launch_ok_typed /\
    OsWholeSystemExtracted.os_boot_access_os_ba_ks_use_ok_typed = OsBootAccessExtracted.os_boot_access_os_ba_ks_use_ok_typed := by
  exact And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl ( And.intro rfl (rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem W5a_composed_implies_constituents :
    (forall (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int), inFix61 path -> inFix61 r_active -> inFix61 obj_erased -> inFix61 r_anc_alive -> inFix61 r_boot -> inFix61 live_boot -> inFix61 r_owner -> inFix61 caller_dom -> inFix61 r_gen -> inFix61 caller_gen -> inFix61 r_obj_ep -> inFix61 live_obj_ep -> inFix61 r_slot_ep -> inFix61 live_r_slot_ep -> inFix61 r_space -> inFix61 target_space -> inFix61 r_obj_id -> inFix61 target_obj_id -> inFix61 r_grantor -> inFix61 r_pol_ep -> inFix61 obj_pol_ep -> inFix61 r_ops -> inFix61 r_types -> inFix61 r_sinks -> inFix61 r_flags -> inFix61 r_max_cls -> inFix61 conf_cls -> inFix61 sealed -> inFix61 obj_owner -> inFix61 obj_type -> inFix61 obj_sinks -> inFix61 scope_ok -> inFix61 now_ms -> inFix61 r_lease -> inFix61 obj_foreign -> inFix61 cur_hwm -> inFix61 cur_fhwm -> inFix61 cur_sinks -> inFix61 e_active -> inFix61 e_anc_alive -> inFix61 e_boot -> inFix61 e_owner -> inFix61 e_gen -> inFix61 e_obj_ep -> inFix61 live_e_obj_ep -> inFix61 e_slot_ep -> inFix61 live_e_slot_ep -> inFix61 e_sinks -> inFix61 e_lease ->
      os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = true ->
      OsAccessExtracted.os_acc_entry_visible_core_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops 1 r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease = true /\
      OsAccessExtracted.os_acc_egress_allowed_core_typed e_active e_anc_alive e_boot live_boot e_owner caller_dom e_gen caller_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks (aFxAndInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 15) (aFxAndInt (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 4) 15) (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 8) (os_whole_access_os_wc_path_sink_typed path) now_ms e_lease = true /\
      (((os_whole_access_os_wc_path_sink_typed path) = 8 \/ (os_whole_access_os_wc_path_sink_typed path) = 16) ->
        OsNetAccessExtracted.os_net_access_os_net_prov_ok_typed (aFxAndInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 15) (aFxAndInt (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 4) 15)
          (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 8) (os_whole_access_os_wc_path_sink_typed path) = true)) /\
    (forall (r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease : Int), inFix61 r_active -> inFix61 obj_erased -> inFix61 r_anc_alive -> inFix61 r_boot -> inFix61 live_boot -> inFix61 r_owner -> inFix61 caller_dom -> inFix61 r_gen -> inFix61 caller_gen -> inFix61 r_obj_ep -> inFix61 live_obj_ep -> inFix61 r_slot_ep -> inFix61 live_r_slot_ep -> inFix61 r_space -> inFix61 target_space -> inFix61 r_obj_id -> inFix61 target_obj_id -> inFix61 r_grantor -> inFix61 r_pol_ep -> inFix61 obj_pol_ep -> inFix61 r_ops -> inFix61 r_types -> inFix61 r_sinks -> inFix61 r_flags -> inFix61 r_max_cls -> inFix61 conf_cls -> inFix61 sealed -> inFix61 obj_owner -> inFix61 obj_type -> inFix61 obj_sinks -> inFix61 scope_ok -> inFix61 now_ms -> inFix61 r_lease -> inFix61 obj_foreign -> inFix61 cur_hwm -> inFix61 cur_fhwm -> inFix61 cur_sinks -> inFix61 s_active -> inFix61 s_tgt_dead -> inFix61 s_anc_alive -> inFix61 s_boot -> inFix61 live_ui_boot -> inFix61 s_owner -> inFix61 s_gen -> inFix61 s_tgt_ep -> inFix61 live_s_tgt_ep -> inFix61 s_slot_ep -> inFix61 live_s_slot_ep -> inFix61 s_cap_kind -> inFix61 s_rights -> inFix61 kind -> inFix61 layer -> inFix61 holder -> inFix61 frame_seq -> inFix61 last_seq -> inFix61 frame_bytes -> inFix61 max_frame_bytes -> inFix61 s_sinks -> inFix61 quarantined -> inFix61 s_lease ->
      os_whole_access_os_wc_render_ok_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease = true ->
      OsAccessExtracted.os_acc_entry_visible_core_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops 1 r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease = true /\
      os_ui_access_os_ui_commit_allowed_core_typed s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner caller_dom s_gen caller_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks (aFxAndInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 15) (aFxAndInt (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 4) 15) (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 8) quarantined now_ms s_lease = true) /\
    (forall (caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined : Int), inFix61 caller_dom -> inFix61 owner_dom -> inFix61 req_dom -> inFix61 kind -> inFix61 state -> inFix61 decision -> inFix61 req_live -> inFix61 req_gen -> inFix61 live_req_gen -> inFix61 req_boot -> inFix61 live_boot -> inFix61 owner_gen -> inFix61 live_owner_gen -> inFix61 req_win_live -> inFix61 obj_id -> inFix61 bound_match -> inFix61 eligible -> inFix61 now_ms -> inFix61 deadline_ms -> inFix61 confirm_ms -> inFix61 owner_limit_ms -> inFix61 page_visible -> inFix61 framed_ro -> inFix61 quarantined ->
      os_whole_access_os_wc_consent_mint_ok_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined = true ->
      os_ui_access_os_ui_consent_complete_ok_core_typed caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined = 1) /\
    (forall (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot : Int), inFix61 cap_active -> inFix61 obj_erased -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_obj_ep -> inFix61 live_obj_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 cap_space -> inFix61 target_space -> inFix61 cap_obj_id -> inFix61 target_obj_id -> inFix61 cap_grantor -> inFix61 cap_pol_ep -> inFix61 obj_pol_ep -> inFix61 cap_ops -> inFix61 cap_sinks -> inFix61 cap_types -> inFix61 cap_flags -> inFix61 cap_max_cls -> inFix61 conf_cls -> inFix61 sealed -> inFix61 obj_foreign -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks_ceil -> inFix61 obj_owner -> inFix61 obj_type -> inFix61 obj_sinks -> inFix61 scope_ok -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 fs_cap_kind -> inFix61 cid_pinned -> inFix61 req_scheme -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61 path_match -> inFix61 max_redirects -> inFix61 live_ui_boot -> inFix61 cap_slot_id -> inFix61 tk_state -> inFix61 tk_boot -> inFix61 tk_req_dom -> inFix61 tk_req_gen -> inFix61 tk_owner_dom -> inFix61 tk_child_ref -> inFix61 oc_space -> inFix61 oc_obj_id -> inFix61 oc_minted_slot ->
      os_whole_access_os_wc_consent_export_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot = true ->
      OsAccessExtracted.os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok 16 now_ms lease_exp = true /\
      os_net_access_os_net_flow_pair_ok_typed fs_cap_kind cap_flags cid_pinned 16 16 req_scheme obj_size max_req_bytes
        flow_method path_match max_redirects = true) /\
    (forall (subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep : Int), inFix61 subs -> inFix61 caller_dom -> inFix61 caller_gen -> inFix61 live_boot -> inFix61 launch_boot -> inFix61 launch_gen -> inFix61 fs_boot -> inFix61 fs_owner -> inFix61 fs_gen -> inFix61 fs_ep -> inFix61 fs_slot_ep -> inFix61 live_fs_boot -> inFix61 live_fs_ep -> inFix61 live_fs_slot_ep -> inFix61 net_boot -> inFix61 net_owner -> inFix61 net_gen -> inFix61 net_ep -> inFix61 net_slot_ep -> inFix61 live_net_boot -> inFix61 live_net_ep -> inFix61 live_net_slot_ep -> inFix61 ui_boot -> inFix61 ui_owner -> inFix61 ui_gen -> inFix61 ui_ep -> inFix61 ui_slot_ep -> inFix61 live_ui_boot -> inFix61 live_ui_ep -> inFix61 live_ui_slot_ep -> inFix61 dev_boot -> inFix61 dev_owner -> inFix61 dev_gen -> inFix61 dev_ep -> inFix61 dev_slot_ep -> inFix61 live_dev_boot -> inFix61 live_dev_ep -> inFix61 live_dev_slot_ep ->
      os_whole_access_os_wc_coherent_p_typed subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep = true ->
      (aFxAndInt subs 1 = 1 -> OsAccessExtracted.os_acc_lifecycle_ok_typed 1 0 1 fs_boot live_fs_boot fs_owner caller_dom fs_gen caller_gen fs_ep live_fs_ep fs_slot_ep live_fs_slot_ep = true) /\
      (aFxAndInt subs 2 = 2 -> os_net_access_os_net_cap_live_nq_p_typed 1 1 net_boot live_net_boot net_owner caller_dom net_gen caller_gen net_ep live_net_ep net_slot_ep live_net_slot_ep 0 0 = true) /\
      (aFxAndInt subs 4 = 4 -> os_ui_access_os_ui_lifecycle_ok_typed 1 0 1 ui_boot live_ui_boot ui_owner caller_dom ui_gen caller_gen ui_ep live_ui_ep ui_slot_ep live_ui_slot_ep = true) /\
      (aFxAndInt subs 8 = 8 -> os_dev_access_os_dev_lifecycle_ok_typed 1 1 dev_boot live_dev_boot dev_owner caller_dom dev_gen caller_gen dev_ep live_dev_ep dev_slot_ep live_dev_slot_ep 0 0 0 = true)) /\
    (forall (held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema : Int), inFix61 held -> inFix61 caller_dom -> inFix61 n_valid -> inFix61 thr -> inFix61 rotating -> inFix61 n_cur -> inFix61 thr_cur -> inFix61 rel_kind -> inFix61 want_kind -> inFix61 rel_epoch -> inFix61 eff_epoch -> inFix61 rel_svn -> inFix61 floor -> inFix61 max_svn -> inFix61 rel_class -> inFix61 dev_class -> inFix61 rel_tier -> inFix61 dev_tier -> inFix61 rel_min_s1 -> inFix61 s1_ver -> inFix61 rel_seq -> inFix61 run_seq -> inFix61 run_svn -> inFix61 rel_schema -> inFix61 run_schema ->
      os_whole_access_os_wc_policy_update_ok_typed held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema = true ->
      os_boot_access_os_ba_update_admit_core_typed n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema = true) /\
    (forall (held key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence : Int), inFix61 held -> inFix61 key_class -> inFix61 lock_state -> inFix61 afu -> inFix61 auth_ok -> inFix61 caller_dom -> inFix61 key_owner -> inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 cap_classes -> inFix61 cap_ops -> inFix61 req_op -> inFix61 presence ->
      os_whole_access_os_wc_ks_priv_ok_typed held key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence = true ->
      os_boot_access_os_ba_ks_use_ok_typed key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence = true) /\
    (forall (held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok : Int), inFix61 held -> inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_dev_ep -> inFix61 live_dev_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 dev_quarantined -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 iova_lo -> inFix61 iova_hi -> inFix61 iova -> inFix61 len -> inFix61 perm -> inFix61 frame_kind -> inFix61 frame_owner -> inFix61 frame_holder -> inFix61 owner_hwm -> inFix61 owner_sinks -> inFix61 owner_frozen -> inFix61 iommu_ok ->
      os_whole_access_os_wc_dma_map_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = true ->
      os_dev_access_os_dev_dma_map_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = true) /\
    (forall (held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only : Int), inFix61 held -> inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_dev_ep -> inFix61 live_dev_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 dev_quarantined -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_dev_id -> inFix61 part_dev_id -> inFix61 part_dom -> inFix61 op -> inFix61 off -> inFix61 len -> inFix61 erase_blk -> inFix61 prog_unit -> inFix61 ppage -> inFix61 part_size -> inFix61 part_off -> inFix61 wp_lo -> inFix61 wp_hi -> inFix61 blank_cert -> inFix61 reprog_ok -> inFix61 erase_no_rev -> inFix61 in_erase -> inFix61 power_fail -> inFix61 read_only ->
      os_whole_access_os_wc_flash_write_ok_typed held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only = true ->
      os_dev_access_os_dev_lifecycle_ok_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined = true /\
      os_dev_access_os_flash_op_ok_typed op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail dev_quarantined read_only = true) /\
    (forall (digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes live_boot prev_gen new_gen : Int), inFix61 digest_ok -> inFix61 cid_ok -> inFix61 signer_ok -> inFix61 reg_state -> inFix61 app_svn -> inFix61 app_floor -> inFix61 min_os_svn -> inFix61 os_svn -> inFix61 arch_bit -> inFix61 entry_mask -> inFix61 iso -> inFix61 sip_verified -> inFix61 quarantined -> inFix61 scope -> inFix61 lock_state -> inFix61 tier_code -> inFix61 tier_mask -> inFix61 trust_class -> inFix61 install_classes -> inFix61 live_boot -> inFix61 prev_gen -> inFix61 new_gen ->
      os_whole_access_os_wc_launch_record_ok_typed digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes live_boot prev_gen new_gen = true ->
      os_boot_access_os_ba_launch_ok_typed digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes = true) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_))))))))
  . intro path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease h
    have te := transfer_elim path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease h
    exact And.intro te.2.2.2.2.2.2.2.2.1 (And.intro te.2.2.2.2.2.2.2.2.2.2.2.1 te.2.2.2.2.2.2.2.2.2.2.2.2)
  . intro r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_s_active h_s_tgt_dead h_s_anc_alive h_s_boot h_live_ui_boot h_s_owner h_s_gen h_s_tgt_ep h_live_s_tgt_ep h_s_slot_ep h_live_s_slot_ep h_s_cap_kind h_s_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_s_sinks h_quarantined h_s_lease h
    have re := render_elim r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_s_active h_s_tgt_dead h_s_anc_alive h_s_boot h_live_ui_boot h_s_owner h_s_gen h_s_tgt_ep h_live_s_tgt_ep h_s_slot_ep h_live_s_slot_ep h_s_cap_kind h_s_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_s_sinks h_quarantined h_s_lease h
    exact And.intro re.2.2.2.2.2.2.1 re.2.2.2.2.2.2.2.2.2
  . intro caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined h_caller_dom h_owner_dom h_req_dom h_kind h_state h_decision h_req_live h_req_gen h_live_req_gen h_req_boot h_live_boot h_owner_gen h_live_owner_gen h_req_win_live h_obj_id h_bound_match h_eligible h_now_ms h_deadline_ms h_confirm_ms h_owner_limit_ms h_page_visible h_framed_ro h_quarantined h
    unfold os_whole_access_os_wc_consent_mint_ok_typed at h
    have a1 := dite_peel h
    have cf := complete_fix caller_dom owner_dom req_dom kind state decision req_live req_gen live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms confirm_ms owner_limit_ms page_visible framed_ro quarantined
    rw [wrap cf, w1] at a1
    simp only [decide_eq_true_eq] at a1
    exact a1.2
  . intro cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot h_cap_active h_obj_erased h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_obj_ep h_live_obj_ep h_cap_slot_ep h_live_slot_ep h_cap_space h_target_space h_cap_obj_id h_target_obj_id h_cap_grantor h_cap_pol_ep h_obj_pol_ep h_cap_ops h_cap_sinks h_cap_types h_cap_flags h_cap_max_cls h_conf_cls h_sealed h_obj_foreign h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_lease_exp h_fs_cap_kind h_cid_pinned h_req_scheme h_obj_size h_max_req_bytes h_flow_method h_path_match h_max_redirects h_live_ui_boot h_cap_slot_id h_tk_state h_tk_boot h_tk_req_dom h_tk_req_gen h_tk_owner_dom h_tk_child_ref h_oc_space h_oc_obj_id h_oc_minted_slot h
    unfold os_whole_access_os_wc_consent_export_ok_typed at h
    rw [bridge_os_access_os_acc_flow_allowed_core] at h
    have a1 := dite_peel h
    have a2 := dite_peel a1.2
    exact And.intro a2.1 a2.2
  . intro subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep h_subs h_caller_dom h_caller_gen h_live_boot h_launch_boot h_launch_gen h_fs_boot h_fs_owner h_fs_gen h_fs_ep h_fs_slot_ep h_live_fs_boot h_live_fs_ep h_live_fs_slot_ep h_net_boot h_net_owner h_net_gen h_net_ep h_net_slot_ep h_live_net_boot h_live_net_ep h_live_net_slot_ep h_ui_boot h_ui_owner h_ui_gen h_ui_ep h_ui_slot_ep h_live_ui_boot h_live_ui_ep h_live_ui_slot_ep h_dev_boot h_dev_owner h_dev_gen h_dev_ep h_dev_slot_ep h_live_dev_boot h_live_dev_ep h_live_dev_slot_ep h
    unfold os_whole_access_os_wc_coherent_p_typed at h
    have a1 := dite_peel h
    have a2 := dite_peel a1.2
    have a3 := dite_peel a2.2
    have a4 := dite_peel a3.2
    have a5 := dite_peel a4.2
    have a6 := dite_peel a5.2
    have a7 := dite_peel a6.2
    have a8 := dite_peel a7.2
    have a9 := dite_peel a8.2
    have a10 := dite_peel a9.2
    have pf := a8.1
    have pn := a9.1
    have pu := a10.1
    have pd := a10.2
    unfold os_whole_access_os_wc_fs_part_p_typed at pf
    rw [bridge_os_access_os_acc_lifecycle_ok] at pf
    unfold os_whole_access_os_wc_net_part_p_typed at pn
    unfold os_whole_access_os_wc_ui_part_p_typed at pu
    unfold os_whole_access_os_wc_dev_part_p_typed at pd
    have wa1 := wrap_and subs 1
    have wa2 := wrap_and subs 2
    have wa4 := wrap_and subs 4
    have wa8 := wrap_and subs 8
    refine And.intro (fun hb => ?_) (And.intro (fun hb => ?_) (And.intro (fun hb => ?_) (fun hb => ?_)))
    . have c : aFxWrap (aFxAndInt subs 1) = aFxWrap 1 := by rw [wa1, hb]; rfl
      rw [dite_eq_left c] at pf
      exact pf
    . have c : aFxWrap (aFxAndInt subs 2) = aFxWrap 2 := by rw [wa2, hb]; rfl
      rw [dite_eq_left c] at pn
      exact pn
    . have c : aFxWrap (aFxAndInt subs 4) = aFxWrap 4 := by rw [wa4, hb]; rfl
      rw [dite_eq_left c] at pu
      exact pu
    . have c : aFxWrap (aFxAndInt subs 8) = aFxWrap 8 := by rw [wa8, hb]; rfl
      rw [dite_eq_left c] at pd
      exact pd
  . intro held caller_dom n_valid thr rotating n_cur thr_cur rel_kind want_kind rel_epoch eff_epoch rel_svn floor max_svn rel_class dev_class rel_tier dev_tier rel_min_s1 s1_ver rel_seq run_seq run_svn rel_schema run_schema h_held h_caller_dom h_n_valid h_thr h_rotating h_n_cur h_thr_cur h_rel_kind h_want_kind h_rel_epoch h_eff_epoch h_rel_svn h_floor h_max_svn h_rel_class h_dev_class h_rel_tier h_dev_tier h_rel_min_s1 h_s1_ver h_rel_seq h_run_seq h_run_svn h_rel_schema h_run_schema h
    unfold os_whole_access_os_wc_policy_update_ok_typed at h
    exact (dite_peel h).2
  . intro held key_class lock_state afu auth_ok caller_dom key_owner cap_active anc_alive cap_boot live_boot cap_owner cap_gen caller_gen cap_slot_ep live_slot_ep cap_classes cap_ops req_op presence h_held h_key_class h_lock_state h_afu h_auth_ok h_caller_dom h_key_owner h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_cap_gen h_caller_gen h_cap_slot_ep h_live_slot_ep h_cap_classes h_cap_ops h_req_op h_presence h
    unfold os_whole_access_os_wc_ks_priv_ok_typed at h
    exact (dite_peel (dite_peel h).2).2
  . intro held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok h_held h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined h_cap_kind h_cap_ops h_cap_flags h_iova_lo h_iova_hi h_iova h_len h_perm h_frame_kind h_frame_owner h_frame_holder h_owner_hwm h_owner_sinks h_owner_frozen h_iommu_ok h
    unfold os_whole_access_os_wc_dma_map_ok_typed at h
    exact (dite_peel h).2
  . intro held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only h_held h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined h_cap_kind h_cap_ops h_cap_dev_id h_part_dev_id h_part_dom h_op h_off h_len h_erase_blk h_prog_unit h_ppage h_part_size h_part_off h_wp_lo h_wp_hi h_blank_cert h_reprog_ok h_erase_no_rev h_in_erase h_power_fail h_read_only h
    have e := flash_elim held cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_dev_id part_dev_id part_dom op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail read_only h_held h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_dev_ep h_live_dev_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_dev_quarantined h_cap_kind h_cap_ops h_cap_dev_id h_part_dev_id h_part_dom h_op h_off h_len h_erase_blk h_prog_unit h_ppage h_part_size h_part_off h_wp_lo h_wp_hi h_blank_cert h_reprog_ok h_erase_no_rev h_in_erase h_power_fail h_read_only h
    exact And.intro e.1 e.2.2.2.2
  . intro digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes live_boot prev_gen new_gen h_digest_ok h_cid_ok h_signer_ok h_reg_state h_app_svn h_app_floor h_min_os_svn h_os_svn h_arch_bit h_entry_mask h_iso h_sip_verified h_quarantined h_scope h_lock_state h_tier_code h_tier_mask h_trust_class h_install_classes h_live_boot h_prev_gen h_new_gen h
    exact (launch_record_elim digest_ok cid_ok signer_ok reg_state app_svn app_floor min_os_svn os_svn arch_bit entry_mask iso sip_verified quarantined scope lock_state tier_code tier_mask trust_class install_classes live_boot prev_gen new_gen h_prev_gen h_new_gen h).1

-- AlienNet's provenance rule is implied by AlienFS egress at sinks 8 and 16 (the N17 direction Root 2 relies on).
theorem prov_of_egress
    {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep
     cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms lease_exp : Int}
    (h13 : inFix61 cap_sinks) (h14 : inFix61 dom_hwm) (h15 : inFix61 dom_fhwm) (h16 : inFix61 dom_sinks_ceil)
    (h17 : inFix61 req_sink) (hs : req_sink = 8 \/ req_sink = 16)
    (h : OsAccessExtracted.os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm
      dom_sinks_ceil req_sink now_ms lease_exp = true) :
    OsNetAccessExtracted.os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks_ceil req_sink = true := by
  have g := egress_elim h13 h14 h15 h16 h17 h
  have w14 := wrap h14
  have w15 := wrap h15
  have w16 := wrap h16
  have w17 := wrap h17
  have wa := wrap_and dom_sinks_ceil req_sink
  have l0 : aFxWrap 0 = 0 := rfl
  have l2 : aFxWrap 2 = 2 := rfl
  have l3 : aFxWrap 3 = 3 := rfl
  have l4 : aFxWrap 4 = 4 := rfl
  have l8 : aFxWrap 8 = 8 := rfl
  have l16 : aFxWrap 16 = 16 := rfl
  have l63 : aFxWrap 63 = 63 := rfl
  simp only [OsNetAccessExtracted.os_net_access_os_net_prov_ok_typed]
  simp only [dite_eq_ite]
  simp only [ite_else_false_eq_true]
  simp only [OsNetAccessExtracted.os_net_access_os_net_mask_p_typed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem W5b_transfer_scalar_equiv
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease) :
    os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease =
    (decide (2 <= path) && decide (path <= 5) && decide (0 <= conf_cls) && decide (conf_cls <= 3) &&
      decide (0 <= r_sinks) && decide (r_sinks <= 63) && decide (0 <= obj_sinks) && decide (obj_sinks <= 63) &&
      OsAccessExtracted.os_acc_entry_visible_core_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops 1 r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease &&
      decide (0 <= (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner)) && decide ((post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) < 16384) &&
      OsAccessExtracted.os_acc_egress_allowed_core_typed e_active e_anc_alive e_boot live_boot e_owner caller_dom e_gen caller_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks (aFxAndInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 15) (aFxAndInt (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 4) 15) (aFxShrInt (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) 8) (os_whole_access_os_wc_path_sink_typed path) now_ms e_lease) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  . intro h
    have te := transfer_elim path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease h
    unfold post at te
    exact And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
      (And.intro te.1 te.2.1) te.2.2.1) te.2.2.2.1) te.2.2.2.2.1) te.2.2.2.2.2.1) te.2.2.2.2.2.2.1) te.2.2.2.2.2.2.2.1)
      te.2.2.2.2.2.2.2.2.1) te.2.2.2.2.2.2.2.2.2.1) te.2.2.2.2.2.2.2.2.2.2.1) te.2.2.2.2.2.2.2.2.2.2.2.1
  . intro h
    have c1 := h.1.1.1.1.1.1.1.1.1.1.1
    have c2 := h.1.1.1.1.1.1.1.1.1.1.2
    have c3 := h.1.1.1.1.1.1.1.1.1.2
    have c4 := h.1.1.1.1.1.1.1.1.2
    have c5 := h.1.1.1.1.1.1.1.2
    have c6 := h.1.1.1.1.1.1.2
    have c7 := h.1.1.1.1.1.2
    have c8 := h.1.1.1.1.2
    have c9 := h.1.1.1.2
    have c10 := h.1.1.2
    have c11 := h.1.2
    have c12 := h.2
    have hpf := hwm_next_fix cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner
      h_cur_hwm h_cur_fhwm h_cur_sinks h_conf_cls h_obj_foreign (and_fix obj_sinks r_sinks) h_caller_dom h_obj_owner
    have hsf := path_sink_fix path h_path
    unfold post at c10 c11 c12
    have un := wc_unpack_eq c10 c11
    have fa : inFix61 (aFxAndInt (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign
        (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner) 15) := and_fix _ _
    have fb : inFix61 (aFxAndInt (aFxShrInt (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls
        obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner) 4) 15) := and_fix _ _
    have fc : inFix61 (aFxShrInt (OsAccessExtracted.os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign
        (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner) 8) := by
      rw [un.2.2]; unfold OsAccessSafety.unpackSinks; exact fix_of (by omega) (by omega)
    unfold os_whole_access_os_wc_flow_transfer_ok_typed
    rw [bridge_os_access_os_acc_hwm_next, bridge_os_access_os_acc_entry_visible_core,
      bridge_os_access_os_acc_egress_allowed_core, bridge_os_net_access_os_net_prov_ok]
    dsimp only
    simp only [dite_eq_ite]
    rw [wrap h_path, wrap h_conf_cls, wrap h_r_sinks, wrap h_obj_sinks, wrap hpf, wrap hsf, w0, w2, w3, w5, w8, w16, w63,
      w16384]
    simp only [ite_else_false_eq_true]
    refine And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) (And.intro c9 (And.intro (by omega)
      (And.intro (by omega) (And.intro c12 ?_)))))))))))
    by_cases hs : (os_whole_access_os_wc_path_sink_typed path) = 8 \/ (os_whole_access_os_wc_path_sink_typed path) = 16
    . have pv := prov_of_egress h_e_sinks fa fb fc hsf hs c12
      have nc : Not ((!(decide ((os_whole_access_os_wc_path_sink_typed path) = 8) || decide ((os_whole_access_os_wc_path_sink_typed path) = 16))) = true) := by
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [nc, ite_false]
      exact pv
    . have pc : (!(decide ((os_whole_access_os_wc_path_sink_typed path) = 8) || decide ((os_whole_access_os_wc_path_sink_typed path) = 16))) = true := by
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [pc, ite_true]

-- ===========================================================================
-- 10. W6: deny-by-default and non-vacuity
-- ===========================================================================

theorem W6a_deny_by_default :
    (forall (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int), inFix61 path -> inFix61 r_active -> inFix61 obj_erased -> inFix61 r_anc_alive -> inFix61 r_boot -> inFix61 live_boot -> inFix61 r_owner -> inFix61 caller_dom -> inFix61 r_gen -> inFix61 caller_gen -> inFix61 r_obj_ep -> inFix61 live_obj_ep -> inFix61 r_slot_ep -> inFix61 live_r_slot_ep -> inFix61 r_space -> inFix61 target_space -> inFix61 r_obj_id -> inFix61 target_obj_id -> inFix61 r_grantor -> inFix61 r_pol_ep -> inFix61 obj_pol_ep -> inFix61 r_ops -> inFix61 r_types -> inFix61 r_sinks -> inFix61 r_flags -> inFix61 r_max_cls -> inFix61 conf_cls -> inFix61 sealed -> inFix61 obj_owner -> inFix61 obj_type -> inFix61 obj_sinks -> inFix61 scope_ok -> inFix61 now_ms -> inFix61 r_lease -> inFix61 obj_foreign -> inFix61 cur_hwm -> inFix61 cur_fhwm -> inFix61 cur_sinks -> inFix61 e_active -> inFix61 e_anc_alive -> inFix61 e_boot -> inFix61 e_owner -> inFix61 e_gen -> inFix61 e_obj_ep -> inFix61 live_e_obj_ep -> inFix61 e_slot_ep -> inFix61 live_e_slot_ep -> inFix61 e_sinks -> inFix61 e_lease ->
      (path < 2 \/ path > 5 \/ conf_cls < 0 \/ conf_cls > 3 \/ r_sinks < 0 \/ r_sinks > 63 \/ obj_sinks < 0 \/ obj_sinks > 63 \/
        (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) < 0 \/ (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) >= 16384) ->
      os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = false) /\
    (forall (r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease : Int), inFix61 r_active -> inFix61 obj_erased -> inFix61 r_anc_alive -> inFix61 r_boot -> inFix61 live_boot -> inFix61 r_owner -> inFix61 caller_dom -> inFix61 r_gen -> inFix61 caller_gen -> inFix61 r_obj_ep -> inFix61 live_obj_ep -> inFix61 r_slot_ep -> inFix61 live_r_slot_ep -> inFix61 r_space -> inFix61 target_space -> inFix61 r_obj_id -> inFix61 target_obj_id -> inFix61 r_grantor -> inFix61 r_pol_ep -> inFix61 obj_pol_ep -> inFix61 r_ops -> inFix61 r_types -> inFix61 r_sinks -> inFix61 r_flags -> inFix61 r_max_cls -> inFix61 conf_cls -> inFix61 sealed -> inFix61 obj_owner -> inFix61 obj_type -> inFix61 obj_sinks -> inFix61 scope_ok -> inFix61 now_ms -> inFix61 r_lease -> inFix61 obj_foreign -> inFix61 cur_hwm -> inFix61 cur_fhwm -> inFix61 cur_sinks -> inFix61 s_active -> inFix61 s_tgt_dead -> inFix61 s_anc_alive -> inFix61 s_boot -> inFix61 live_ui_boot -> inFix61 s_owner -> inFix61 s_gen -> inFix61 s_tgt_ep -> inFix61 live_s_tgt_ep -> inFix61 s_slot_ep -> inFix61 live_s_slot_ep -> inFix61 s_cap_kind -> inFix61 s_rights -> inFix61 kind -> inFix61 layer -> inFix61 holder -> inFix61 frame_seq -> inFix61 last_seq -> inFix61 frame_bytes -> inFix61 max_frame_bytes -> inFix61 s_sinks -> inFix61 quarantined -> inFix61 s_lease ->
      (conf_cls < 0 \/ conf_cls > 3 \/ r_sinks < 0 \/ r_sinks > 63 \/ obj_sinks < 0 \/ obj_sinks > 63 \/
        (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) < 0 \/ (post cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign obj_sinks r_sinks caller_dom obj_owner) >= 16384) ->
      os_whole_access_os_wc_render_ok_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease = false) /\
    (forall (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot : Int), inFix61 cap_active -> inFix61 obj_erased -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_obj_ep -> inFix61 live_obj_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 cap_space -> inFix61 target_space -> inFix61 cap_obj_id -> inFix61 target_obj_id -> inFix61 cap_grantor -> inFix61 cap_pol_ep -> inFix61 obj_pol_ep -> inFix61 cap_ops -> inFix61 cap_sinks -> inFix61 cap_types -> inFix61 cap_flags -> inFix61 cap_max_cls -> inFix61 conf_cls -> inFix61 sealed -> inFix61 obj_foreign -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks_ceil -> inFix61 obj_owner -> inFix61 obj_type -> inFix61 obj_sinks -> inFix61 scope_ok -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 fs_cap_kind -> inFix61 cid_pinned -> inFix61 req_scheme -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61 path_match -> inFix61 max_redirects -> inFix61 live_ui_boot -> inFix61 cap_slot_id -> inFix61 tk_state -> inFix61 tk_boot -> inFix61 tk_req_dom -> inFix61 tk_req_gen -> inFix61 tk_owner_dom -> inFix61 tk_child_ref -> inFix61 oc_space -> inFix61 oc_obj_id -> inFix61 oc_minted_slot ->
      (tk_state < 0 \/ tk_state > 2 \/ Not (vid live_ui_boot) \/ Not (vid cap_slot_id) \/ Not (vid tk_boot) \/ Not (vid tk_req_dom) \/ Not (vid tk_req_gen) \/ Not (vid tk_owner_dom) \/ Not (vid tk_child_ref) \/ Not (vid oc_space) \/ Not (vid oc_obj_id) \/ Not (vid oc_minted_slot)) ->
      os_whole_access_os_wc_consent_export_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot = false) /\
    (forall (op caller_dom held : Int), inFix61 op -> inFix61 caller_dom -> inFix61 held ->
      (op < 1 \/ op > 9 \/ Not (vid caller_dom) \/ held < 0 \/ held > 262143) ->
      os_whole_access_os_wc_held_gate_p_typed op caller_dom held = false) /\
    (forall (subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep : Int), inFix61 subs -> inFix61 caller_dom -> inFix61 caller_gen -> inFix61 live_boot -> inFix61 launch_boot -> inFix61 launch_gen -> inFix61 fs_boot -> inFix61 fs_owner -> inFix61 fs_gen -> inFix61 fs_ep -> inFix61 fs_slot_ep -> inFix61 live_fs_boot -> inFix61 live_fs_ep -> inFix61 live_fs_slot_ep -> inFix61 net_boot -> inFix61 net_owner -> inFix61 net_gen -> inFix61 net_ep -> inFix61 net_slot_ep -> inFix61 live_net_boot -> inFix61 live_net_ep -> inFix61 live_net_slot_ep -> inFix61 ui_boot -> inFix61 ui_owner -> inFix61 ui_gen -> inFix61 ui_ep -> inFix61 ui_slot_ep -> inFix61 live_ui_boot -> inFix61 live_ui_ep -> inFix61 live_ui_slot_ep -> inFix61 dev_boot -> inFix61 dev_owner -> inFix61 dev_gen -> inFix61 dev_ep -> inFix61 dev_slot_ep -> inFix61 live_dev_boot -> inFix61 live_dev_ep -> inFix61 live_dev_slot_ep ->
      (subs < 0 \/ subs > 15 \/ (Not (aFxAndInt subs 1 = 1) /\ (Not (fs_boot = 0) \/ Not (fs_owner = 0) \/ Not (fs_gen = 0) \/ Not (fs_ep = 0) \/ Not (fs_slot_ep = 0) \/ Not (vid live_fs_boot) \/ Not (vid live_fs_ep) \/ Not (vid live_fs_slot_ep))) \/
        (Not (aFxAndInt subs 2 = 2) /\ (Not (net_boot = 0) \/ Not (net_owner = 0) \/ Not (net_gen = 0) \/ Not (net_ep = 0) \/ Not (net_slot_ep = 0) \/ Not (vid live_net_boot) \/ Not (vid live_net_ep) \/ Not (vid live_net_slot_ep))) \/
        (Not (aFxAndInt subs 4 = 4) /\ (Not (ui_boot = 0) \/ Not (ui_owner = 0) \/ Not (ui_gen = 0) \/ Not (ui_ep = 0) \/ Not (ui_slot_ep = 0) \/ Not (vid live_ui_boot) \/ Not (vid live_ui_ep) \/ Not (vid live_ui_slot_ep))) \/
        (Not (aFxAndInt subs 8 = 8) /\ (Not (dev_boot = 0) \/ Not (dev_owner = 0) \/ Not (dev_gen = 0) \/ Not (dev_ep = 0) \/ Not (dev_slot_ep = 0) \/ Not (vid live_dev_boot) \/ Not (vid live_dev_ep) \/ Not (vid live_dev_slot_ep)))) ->
      os_whole_access_os_wc_coherent_p_typed subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep = false) /\
    (forall (boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 : Int), inFix61 boot -> inFix61 gen -> inFix61 fb -> inFix61 fe -> inFix61 fs -> inFix61 nb -> inFix61 ne -> inFix61 ns -> inFix61 ub -> inFix61 ue -> inFix61 us -> inFix61 db -> inFix61 de -> inFix61 ds -> inFix61 boot2 -> inFix61 gen2 -> inFix61 fb2 -> inFix61 fe2 -> inFix61 fs2 -> inFix61 nb2 -> inFix61 ne2 -> inFix61 ns2 -> inFix61 ub2 -> inFix61 ue2 -> inFix61 us2 -> inFix61 db2 -> inFix61 de2 -> inFix61 ds2 ->
      Not (vid boot /\ vid gen /\ vid boot2 /\ vid gen2 /\ vid fb /\ vid fe /\ vid fs /\ vid fb2 /\ vid fe2 /\ vid fs2 /\ vid nb /\ vid ne /\ vid ns /\ vid nb2 /\ vid ne2 /\ vid ns2 /\ vid ub /\ vid ue /\ vid us /\ vid ub2 /\ vid ue2 /\ vid us2 /\ vid db /\ vid de /\ vid ds /\ vid db2 /\ vid de2 /\ vid ds2) ->
      os_whole_access_os_wc_epoch_step_ok_typed boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 = false) /\
    (forall (subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 : Int), inFix61 subs -> inFix61 boot -> inFix61 gen -> inFix61 fb -> inFix61 fe -> inFix61 fs -> inFix61 nb -> inFix61 ne -> inFix61 ns -> inFix61 ub -> inFix61 ue -> inFix61 us -> inFix61 db -> inFix61 de -> inFix61 ds -> inFix61 boot2 -> inFix61 gen2 -> inFix61 fb2 -> inFix61 fe2 -> inFix61 fs2 -> inFix61 nb2 -> inFix61 ne2 -> inFix61 ns2 -> inFix61 ub2 -> inFix61 ue2 -> inFix61 us2 -> inFix61 db2 -> inFix61 de2 -> inFix61 ds2 ->
      (subs < 0 \/ subs > 15) -> os_whole_access_os_wc_epoch_revokes_p_typed subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 = false) /\
    (forall (cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls : Int), inFix61 cap_kind -> inFix61 cap_space -> inFix61 cap_ops -> inFix61 cap_types -> inFix61 cap_sinks -> inFix61 cap_meta -> inFix61 cap_max_cls -> inFix61 ceil_space -> inFix61 ceil_kinds -> inFix61 ceil_ops -> inFix61 ceil_types -> inFix61 ceil_sinks -> inFix61 ceil_meta -> inFix61 ceil_max_cls ->
      Not (fsRange cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls) -> os_whole_access_os_wc_fs_within_p_typed cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls = false) /\
    (forall (cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow : Int), inFix61 cap_kind -> inFix61 ops -> inFix61 sinks -> inFix61 zones -> inFix61 schemes -> inFix61 tls -> inFix61 nmeta -> inFix61 pmin -> inFix61 pmax -> inFix61 conns -> inFix61 redir -> inFix61 req -> inFix61 resp -> inFix61 flow -> inFix61 c_ops -> inFix61 c_sinks -> inFix61 c_zones -> inFix61 c_schemes -> inFix61 c_tls -> inFix61 c_nmeta -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 c_conns -> inFix61 c_redir -> inFix61 c_req -> inFix61 c_resp -> inFix61 c_flow ->
      Not (netRange cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow) -> os_whole_access_os_wc_net_within_p_typed cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow = false) /\
    (forall (cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights : Int), inFix61 cap_kind -> inFix61 cap_rights -> inFix61 ceil_kinds -> inFix61 ceil_surf_rights -> inFix61 ceil_in_mask -> inFix61 ceil_cam_rights ->
      Not (uiRange cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights) -> os_whole_access_os_wc_ui_within_p_typed cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights = false) /\
    (forall (cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs : Int), inFix61 cap_kind -> inFix61 cap_class -> inFix61 cap_ops -> inFix61 cap_off -> inFix61 cap_len -> inFix61 cap_irqs -> inFix61 ceil_kinds -> inFix61 ceil_class -> inFix61 ceil_ops -> inFix61 ceil_off -> inFix61 ceil_len -> inFix61 ceil_irqs ->
      Not (devRange cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs) -> os_whole_access_os_wc_dev_within_p_typed cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs = false) /\
    (forall path, inFix61 path -> (path < 1 \/ path > 5) -> os_whole_access_os_wc_path_sink_typed path = 0) /\
    (forall k, inFix61 k -> (k < 0 \/ k > 5) -> os_whole_access_os_wc_kind_bit_typed k = 0) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))))
  . intro path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hb
    cases hr : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease with
    | false => rfl
    | true =>
      exfalso
      have te := transfer_elim path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
      omega
  . intro r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_s_active h_s_tgt_dead h_s_anc_alive h_s_boot h_live_ui_boot h_s_owner h_s_gen h_s_tgt_ep h_live_s_tgt_ep h_s_slot_ep h_live_s_slot_ep h_s_cap_kind h_s_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_s_sinks h_quarantined h_s_lease hb
    cases hr : os_whole_access_os_wc_render_ok_typed r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease with
    | false => rfl
    | true =>
      exfalso
      have re := render_elim r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks s_active s_tgt_dead s_anc_alive s_boot live_ui_boot s_owner s_gen s_tgt_ep live_s_tgt_ep s_slot_ep live_s_slot_ep s_cap_kind s_rights kind layer holder frame_seq last_seq frame_bytes max_frame_bytes s_sinks quarantined s_lease h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_s_active h_s_tgt_dead h_s_anc_alive h_s_boot h_live_ui_boot h_s_owner h_s_gen h_s_tgt_ep h_live_s_tgt_ep h_s_slot_ep h_live_s_slot_ep h_s_cap_kind h_s_rights h_kind h_layer h_holder h_frame_seq h_last_seq h_frame_bytes h_max_frame_bytes h_s_sinks h_quarantined h_s_lease hr
      omega
  . intro cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot h_cap_active h_obj_erased h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen h_cap_obj_ep h_live_obj_ep h_cap_slot_ep h_live_slot_ep h_cap_space h_target_space h_cap_obj_id h_target_obj_id h_cap_grantor h_cap_pol_ep h_obj_pol_ep h_cap_ops h_cap_sinks h_cap_types h_cap_flags h_cap_max_cls h_conf_cls h_sealed h_obj_foreign h_dom_hwm h_dom_fhwm h_dom_sinks_ceil h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_lease_exp h_fs_cap_kind h_cid_pinned h_req_scheme h_obj_size h_max_req_bytes h_flow_method h_path_match h_max_redirects h_live_ui_boot h_cap_slot_id h_tk_state h_tk_boot h_tk_req_dom h_tk_req_gen h_tk_owner_dom h_tk_child_ref h_oc_space h_oc_obj_id h_oc_minted_slot hb
    cases hr : os_whole_access_os_wc_consent_export_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok now_ms lease_exp fs_cap_kind cid_pinned req_scheme obj_size max_req_bytes flow_method path_match max_redirects live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot with
    | false => rfl
    | true =>
      exfalso
      unfold os_whole_access_os_wc_consent_export_ok_typed at hr
      have a1 := dite_peel hr
      have bd := bound_elim caller_dom caller_gen target_space target_obj_id cap_grantor live_ui_boot cap_slot_id tk_state tk_boot tk_req_dom tk_req_gen tk_owner_dom tk_child_ref oc_space oc_obj_id oc_minted_slot h_caller_dom h_caller_gen h_target_space h_target_obj_id h_cap_grantor h_live_ui_boot h_cap_slot_id h_tk_state h_tk_boot h_tk_req_dom h_tk_req_gen h_tk_owner_dom h_tk_child_ref h_oc_space h_oc_obj_id h_oc_minted_slot a1.1
      unfold vid at hb
      omega
  . intro op caller_dom held h_op h_caller_dom h_held hb
    cases hr : os_whole_access_os_wc_held_gate_p_typed op caller_dom held with
    | false => rfl
    | true =>
      exfalso
      have g := gate_elim h_op h_caller_dom h_held hr
      unfold vid at hb
      omega
  . intro subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep h_subs h_caller_dom h_caller_gen h_live_boot h_launch_boot h_launch_gen h_fs_boot h_fs_owner h_fs_gen h_fs_ep h_fs_slot_ep h_live_fs_boot h_live_fs_ep h_live_fs_slot_ep h_net_boot h_net_owner h_net_gen h_net_ep h_net_slot_ep h_live_net_boot h_live_net_ep h_live_net_slot_ep h_ui_boot h_ui_owner h_ui_gen h_ui_ep h_ui_slot_ep h_live_ui_boot h_live_ui_ep h_live_ui_slot_ep h_dev_boot h_dev_owner h_dev_gen h_dev_ep h_dev_slot_ep h_live_dev_boot h_live_dev_ep h_live_dev_slot_ep hb
    cases hr : os_whole_access_os_wc_coherent_p_typed subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep with
    | false => rfl
    | true =>
      exfalso
      have c := (coherent_iff subs caller_dom caller_gen live_boot launch_boot launch_gen fs_boot fs_owner fs_gen fs_ep fs_slot_ep live_fs_boot live_fs_ep live_fs_slot_ep net_boot net_owner net_gen net_ep net_slot_ep live_net_boot live_net_ep live_net_slot_ep ui_boot ui_owner ui_gen ui_ep ui_slot_ep live_ui_boot live_ui_ep live_ui_slot_ep dev_boot dev_owner dev_gen dev_ep dev_slot_ep live_dev_boot live_dev_ep live_dev_slot_ep h_subs h_caller_dom h_caller_gen h_live_boot h_launch_boot h_launch_gen h_fs_boot h_fs_owner h_fs_gen h_fs_ep h_fs_slot_ep h_live_fs_boot h_live_fs_ep h_live_fs_slot_ep h_net_boot h_net_owner h_net_gen h_net_ep h_net_slot_ep h_live_net_boot h_live_net_ep h_live_net_slot_ep h_ui_boot h_ui_owner h_ui_gen h_ui_ep h_ui_slot_ep h_live_ui_boot h_live_ui_ep h_live_ui_slot_ep h_dev_boot h_dev_owner h_dev_gen h_dev_ep h_dev_slot_ep h_live_dev_boot h_live_dev_ep h_live_dev_slot_ep).mp hr
      unfold cohR partR at c
      unfold vid at hb
      omega
  . intro boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 h_boot h_gen h_fb h_fe h_fs h_nb h_ne h_ns h_ub h_ue h_us h_db h_de h_ds h_boot2 h_gen2 h_fb2 h_fe2 h_fs2 h_nb2 h_ne2 h_ns2 h_ub2 h_ue2 h_us2 h_db2 h_de2 h_ds2 hb
    cases hr : os_whole_access_os_wc_epoch_step_ok_typed boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 with
    | false => rfl
    | true =>
      exfalso
      have c := (step_iff boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 h_boot h_gen h_fb h_fe h_fs h_nb h_ne h_ns h_ub h_ue h_us h_db h_de h_ds h_boot2 h_gen2 h_fb2 h_fe2 h_fs2 h_nb2 h_ne2 h_ns2 h_ub2 h_ue2 h_us2 h_db2 h_de2 h_ds2).mp hr
      unfold stepR at c
      exact hb (And.intro c.1 (And.intro c.2.1 (And.intro c.2.2.1 (And.intro c.2.2.2.1 (And.intro c.2.2.2.2.1 (And.intro c.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))))))))))))))))))))))))
  . intro subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 h_subs h_boot h_gen h_fb h_fe h_fs h_nb h_ne h_ns h_ub h_ue h_us h_db h_de h_ds h_boot2 h_gen2 h_fb2 h_fe2 h_fs2 h_nb2 h_ne2 h_ns2 h_ub2 h_ue2 h_us2 h_db2 h_de2 h_ds2 hb
    cases hr : os_whole_access_os_wc_epoch_revokes_p_typed subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 with
    | false => rfl
    | true =>
      exfalso
      have c := (revokes_iff subs boot gen fb fe fs nb ne ns ub ue us db de ds boot2 gen2 fb2 fe2 fs2 nb2 ne2 ns2 ub2 ue2 us2 db2 de2 ds2 h_subs h_boot h_gen h_fb h_fe h_fs h_nb h_ne h_ns h_ub h_ue h_us h_db h_de h_ds h_boot2 h_gen2 h_fb2 h_fe2 h_fs2 h_nb2 h_ne2 h_ns2 h_ub2 h_ue2 h_us2 h_db2 h_de2 h_ds2).mp hr
      unfold revR at c
      have c1 := c.1
      have c2 := c.2.1
      omega
  . intro cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls h_cap_kind h_cap_space h_cap_ops h_cap_types h_cap_sinks h_cap_meta h_cap_max_cls h_ceil_space h_ceil_kinds h_ceil_ops h_ceil_types h_ceil_sinks h_ceil_meta h_ceil_max_cls hb
    cases hr : os_whole_access_os_wc_fs_within_p_typed cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls with
    | false => rfl
    | true =>
      exfalso
      have c := (fs_within_iff cap_kind cap_space cap_ops cap_types cap_sinks cap_meta cap_max_cls ceil_space ceil_kinds ceil_ops ceil_types ceil_sinks ceil_meta ceil_max_cls h_cap_kind h_cap_space h_cap_ops h_cap_types h_cap_sinks h_cap_meta h_cap_max_cls h_ceil_space h_ceil_kinds h_ceil_ops h_ceil_types h_ceil_sinks h_ceil_meta h_ceil_max_cls).mp hr
      exact hb (fs_range_of_wr c)
  . intro cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow h_cap_kind h_ops h_sinks h_zones h_schemes h_tls h_nmeta h_pmin h_pmax h_conns h_redir h_req h_resp h_flow h_c_ops h_c_sinks h_c_zones h_c_schemes h_c_tls h_c_nmeta h_c_pmin h_c_pmax h_c_conns h_c_redir h_c_req h_c_resp h_c_flow hb
    cases hr : os_whole_access_os_wc_net_within_p_typed cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow with
    | false => rfl
    | true =>
      exfalso
      have c := (net_within_iff cap_kind ops sinks zones schemes tls nmeta pmin pmax conns redir req resp flow c_ops c_sinks c_zones c_schemes c_tls c_nmeta c_pmin c_pmax c_conns c_redir c_req c_resp c_flow h_cap_kind h_ops h_sinks h_zones h_schemes h_tls h_nmeta h_pmin h_pmax h_conns h_redir h_req h_resp h_flow h_c_ops h_c_sinks h_c_zones h_c_schemes h_c_tls h_c_nmeta h_c_pmin h_c_pmax h_c_conns h_c_redir h_c_req h_c_resp h_c_flow).mp hr
      exact hb (net_range_of_wr c)
  . intro cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights h_cap_kind h_cap_rights h_ceil_kinds h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights hb
    cases hr : os_whole_access_os_wc_ui_within_p_typed cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights with
    | false => rfl
    | true =>
      exfalso
      have c := (ui_within_iff cap_kind cap_rights ceil_kinds ceil_surf_rights ceil_in_mask ceil_cam_rights h_cap_kind h_cap_rights h_ceil_kinds h_ceil_surf_rights h_ceil_in_mask h_ceil_cam_rights).mp hr
      exact hb (ui_range_of_wr c)
  . intro cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs h_cap_kind h_cap_class h_cap_ops h_cap_off h_cap_len h_cap_irqs h_ceil_kinds h_ceil_class h_ceil_ops h_ceil_off h_ceil_len h_ceil_irqs hb
    cases hr : os_whole_access_os_wc_dev_within_p_typed cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs with
    | false => rfl
    | true =>
      exfalso
      have c := (dev_within_iff cap_kind cap_class cap_ops cap_off cap_len cap_irqs ceil_kinds ceil_class ceil_ops ceil_off ceil_len ceil_irqs h_cap_kind h_cap_class h_cap_ops h_cap_off h_cap_len h_cap_irqs h_ceil_kinds h_ceil_class h_ceil_ops h_ceil_off h_ceil_len h_ceil_irqs).mp hr
      exact hb (dev_range_of_wr c)
  . intro path h_path hb
    have w := wrap h_path
    unfold os_whole_access_os_wc_path_sink_typed
    rw [w]
    have n1 : Not (path = aFxWrap 1) := by rw [w1]; omega
    have n2 : Not (path = aFxWrap 2) := by rw [w2]; omega
    have n3 : Not (path = aFxWrap 3) := by rw [w3]; omega
    have n4 : Not (path = aFxWrap 4) := by rw [w4]; omega
    have n5 : Not (path = aFxWrap 5) := by rw [w5]; omega
    simp only [n1, n2, n3, n4, n5, dite_false]
  . intro k h_k hb
    have w := wrap h_k
    unfold os_whole_access_os_wc_kind_bit_typed
    rw [w]
    have n0 : Not (k = aFxWrap 0) := by rw [w0]; omega
    have n1 : Not (k = aFxWrap 1) := by rw [w1]; omega
    have n2 : Not (k = aFxWrap 2) := by rw [w2]; omega
    have n3 : Not (k = aFxWrap 3) := by rw [w3]; omega
    have n4 : Not (k = aFxWrap 4) := by rw [w4]; omega
    have n5 : Not (k = aFxWrap 5) := by rw [w5]; omega
    simp only [n0, n1, n2, n3, n4, n5, dite_false]

-- W6b: every positive Appendix C witness of the shared inventory (tests/run_os_whole_kernel_test.aln
-- --print-witnesses), decided over the extracted _typed roots.
theorem W6b_positive_witnesses :
    os_whole_access_os_wc_flow_transfer_ok_typed 3 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 27 0 = true /\
    os_whole_access_os_wc_flow_transfer_ok_typed 2 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 31 0 2 2 0 3 32 31 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 31 0 = true /\
    os_whole_access_os_wc_flow_transfer_ok_typed 5 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 31 0 2 2 0 3 32 31 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 31 0 = true /\
    os_whole_access_os_wc_render_ok_typed 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 3 0 3 3 0 3 32 3 1 100 0 0 0 0 63 1 0 1 5 5 3 1 1 1 1 1 1 1 0 1 3 2 1 4096 4096000 2 0 0 = true /\
    os_whole_access_os_wc_consent_mint_ok_typed 3 3 6 1 3 1 1 1 1 1 1 1 1 1 7 1 1 100 200 50 1000 1 0 0 = true /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 7 9 = true /\
    os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1 = true /\
    os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 7 3 9 5 1 7 2 1 7 4 1 7 1 1 = true /\
    os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 8 1 1 8 1 1 8 1 1 = true /\
    os_whole_access_os_wc_epoch_revokes_p_typed 0 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 8 1 1 8 1 1 8 1 1 = true /\
    os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 7 2 1 8 1 1 7 1 1 = true /\
    os_whole_access_os_wc_epoch_revokes_p_typed 0 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 7 2 1 8 1 1 7 1 1 = true /\
    os_whole_access_os_wc_epoch_revokes_p_typed 1 7 3 9 5 1 7 2 1 7 4 1 7 1 1 7 3 9 6 1 7 2 1 7 4 1 7 1 1 = true /\
    os_whole_access_os_wc_launch_record_ok_typed 1 1 1 2 1 0 0 0 1 1 1 0 0 0 1 5 127 2 15 7 0 1 = true /\
    os_whole_access_os_wc_held_gate_p_typed 4 5 2504 = true /\
    os_whole_access_os_wc_held_gate_p_typed 5 14 0 = true /\
    os_whole_access_os_wc_supervisor_p_typed 2 = true /\
    os_whole_access_os_wc_fs_within_p_typed 0 2 4 32 27 0 1 2 1 4 32 27 0 1 = true /\
    os_whole_access_os_wc_fs_within_p_typed 2 2 1 32 16 0 1 2 4 1 32 16 0 1 = true /\
    os_whole_access_os_wc_ui_within_p_typed 1 13 47 13 31 3 = true /\
    os_whole_access_os_wc_ui_within_p_typed 2 31 47 13 31 3 = true /\
    os_whole_access_os_wc_dev_within_p_typed 3 1 7 268435456 67108864 0 8 1 7 268435456 67108864 0 = true /\
    os_whole_access_os_wc_net_within_p_typed 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0 = true /\
    os_whole_access_os_wc_net_within_p_typed 0 2 16 4 1 1 0 443 443 2 0 16777216 65536 1 2 16 4 1 1 0 443 443 2 0 16777216 65536 1 = true /\
    os_whole_access_os_wc_net_within_p_typed 0 1 16 4 1 1 3 443 443 16 0 4194304 33554432 0 1 16 4 1 1 3 443 443 16 0 4194304 33554432 0 = true /\
    os_whole_access_os_wc_path_sink_typed 3 = 16 /\
    os_whole_access_os_wc_kind_bit_typed 4 = 16 :=
  And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide))))))))))))))))))))))))))

-- W6c: every negative Appendix C witness of the same inventory (each a one-field mutation of a positive),
-- including 11e (unselected photo 8) and the reflexive non-revocation of item 14.
theorem W6c_paired_negative_witnesses :
    os_whole_access_os_wc_flow_transfer_ok_typed 3 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 2 27 0 = false /\
    os_whole_access_os_wc_flow_transfer_ok_typed 3 1 0 1 7 7 3 3 1 1 1 1 1 2 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 27 0 = false /\
    os_whole_access_os_wc_flow_transfer_ok_typed 4 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 27 0 = false /\
    os_whole_access_os_wc_flow_transfer_ok_typed 3 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 31 0 2 2 0 3 32 31 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 31 0 = false /\
    os_whole_access_os_wc_flow_transfer_ok_typed 2 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 31 0 2 2 0 3 32 31 1 100 0 1 0 0 63 1 1 7 3 1 1 1 1 1 31 0 = false /\
    os_whole_access_os_wc_flow_transfer_ok_typed 1 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 27 0 = false /\
    os_whole_access_os_wc_render_ok_typed 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 3 0 3 3 0 3 32 1 1 100 0 0 0 0 63 1 0 1 5 5 3 1 1 1 1 1 1 1 0 1 3 2 1 4096 4096000 2 0 0 = false /\
    os_whole_access_os_wc_render_ok_typed 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 3 0 3 3 0 3 32 3 1 100 0 0 0 0 1 1 0 1 5 5 3 1 1 1 1 1 1 1 0 1 3 2 1 4096 4096000 2 0 0 = false /\
    os_whole_access_os_wc_render_ok_typed 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 1 0 3 3 0 3 32 3 1 100 0 0 0 0 63 1 0 1 5 5 3 1 1 1 1 1 1 1 0 1 3 2 1 4096 4096000 2 0 0 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 8 9 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 0 1 6 1 3 9 2 7 9 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 5 9 2 7 9 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 10 2 7 9 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 8 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 8 9 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 2 3 9 2 7 9 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 3 7 9 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 7 10 = false /\
    os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 2 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 7 9 = false /\
    os_whole_access_os_wc_coherent_p_typed 7 6 3 8 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1 = false /\
    os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 7 0 0 0 0 7 1 1 = false /\
    os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 6 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1 = false /\
    os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 3 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1 = false /\
    os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 2 0 0 0 0 0 7 1 1 = false /\
    os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 2 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1 = false /\
    os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 2 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1 = false /\
    os_whole_access_os_wc_epoch_revokes_p_typed 7 7 3 9 5 1 7 2 1 7 4 1 7 1 1 7 3 9 5 1 7 2 1 7 4 1 7 1 1 = false /\
    os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 7 1 1 8 1 1 7 1 1 = false /\
    os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 7 2 9 5 1 7 2 1 7 4 1 7 1 1 = false /\
    os_whole_access_os_wc_launch_record_ok_typed 1 1 0 2 1 0 0 0 1 1 1 0 0 0 1 5 127 2 15 7 0 1 = false /\
    os_whole_access_os_wc_launch_record_ok_typed 1 1 1 2 1 0 0 0 1 1 1 0 0 0 1 5 127 2 15 7 1 1 = false /\
    os_whole_access_os_wc_held_gate_p_typed 7 5 2504 = false /\
    os_whole_access_os_wc_held_gate_p_typed 1 5 2504 = false /\
    os_whole_access_os_wc_held_gate_p_typed 5 3 64 = false /\
    os_whole_access_os_wc_fs_within_p_typed 2 2 1 32 16 0 1 2 1 4 32 27 0 1 = false /\
    os_whole_access_os_wc_fs_within_p_typed 1 2 1 32 16 0 1 2 4 1 32 16 0 1 = false /\
    os_whole_access_os_wc_fs_within_p_typed 2 3 1 32 16 0 1 2 4 1 32 16 0 1 = false /\
    os_whole_access_os_wc_fs_within_p_typed 0 2 5 32 27 0 1 2 1 4 32 27 0 1 = false /\
    os_whole_access_os_wc_ui_within_p_typed 1 15 47 13 31 3 = false /\
    os_whole_access_os_wc_ui_within_p_typed 4 1 47 13 31 3 = false /\
    os_whole_access_os_wc_dev_within_p_typed 3 1 7 268439552 67108864 0 8 1 7 268435456 67108864 0 = false /\
    os_whole_access_os_wc_net_within_p_typed 0 1 16 6 32 0 0 9000 9000 1 0 65536 65536 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0 = false /\
    os_whole_access_os_wc_net_within_p_typed 0 1 16 2 32 0 0 9000 9000 1 (-1) 65536 65536 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0 = false /\
    os_whole_access_os_wc_net_within_p_typed 0 1 16 2 32 0 0 9000 9000 1 (-1) 65536 65536 0 1 16 2 32 0 0 9000 9000 1 (-1) 65536 65536 0 = false /\
    os_whole_access_os_wc_net_within_p_typed 2 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0 = false /\
    os_whole_access_os_wc_path_sink_typed 6 = 0 /\
    os_whole_access_os_wc_kind_bit_typed 6 = 0 :=
  And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide)))))))))))))))))))))))))))))))))))))))))))))

-- W6d: for every vector of the inventory, the boxed entry point at AVal.int literals equals the boxed form of the
-- corresponding _typed call (aBool for bool roots, AVal.int for Roots 1 and 16); W6b and W6c fix that _typed
-- value, so together they prove the expected boxed verdict. Plus the four non-integer / out-of-fixnum errors.
theorem W6d_boxed_agreement_on_witnesses :
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 3) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 27) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 27) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 3 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 27 0) /\
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 3) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 27) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 27) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 3 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 2 27 0) /\
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 3) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 27) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 27) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 3 1 0 1 7 7 3 3 1 1 1 1 1 2 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 27 0) /\
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 4) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 27) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 27) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 4 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 27 0) /\
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 2) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 31) (AVal.int 0) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 31) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 31) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 2 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 31 0 2 2 0 3 32 31 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 31 0) /\
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 5) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 31) (AVal.int 0) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 31) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 31) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 5 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 31 0 2 2 0 3 32 31 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 31 0) /\
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 3) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 31) (AVal.int 0) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 31) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 31) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 3 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 31 0 2 2 0 3 32 31 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 31 0) /\
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 2) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 31) (AVal.int 0) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 31) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 31) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 2 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 31 0 2 2 0 3 32 31 1 100 0 1 0 0 63 1 1 7 3 1 1 1 1 1 31 0) /\
    os_whole_access_os_wc_flow_transfer_ok (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 27) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 27) (AVal.int 0) = aBool (os_whole_access_os_wc_flow_transfer_ok_typed 1 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 27 0 1 1 0 3 32 27 1 100 0 0 0 0 63 1 1 7 3 1 1 1 1 1 27 0) /\
    os_whole_access_os_wc_render_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 3) (AVal.int 0) (AVal.int 3) (AVal.int 3) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 5) (AVal.int 5) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 4096) (AVal.int 4096000) (AVal.int 2) (AVal.int 0) (AVal.int 0) = aBool (os_whole_access_os_wc_render_ok_typed 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 3 0 3 3 0 3 32 3 1 100 0 0 0 0 63 1 0 1 5 5 3 1 1 1 1 1 1 1 0 1 3 2 1 4096 4096000 2 0 0) /\
    os_whole_access_os_wc_render_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 3) (AVal.int 0) (AVal.int 3) (AVal.int 3) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 1) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 5) (AVal.int 5) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 4096) (AVal.int 4096000) (AVal.int 2) (AVal.int 0) (AVal.int 0) = aBool (os_whole_access_os_wc_render_ok_typed 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 3 0 3 3 0 3 32 1 1 100 0 0 0 0 63 1 0 1 5 5 3 1 1 1 1 1 1 1 0 1 3 2 1 4096 4096000 2 0 0) /\
    os_whole_access_os_wc_render_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 3) (AVal.int 0) (AVal.int 3) (AVal.int 3) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 5) (AVal.int 5) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 4096) (AVal.int 4096000) (AVal.int 2) (AVal.int 0) (AVal.int 0) = aBool (os_whole_access_os_wc_render_ok_typed 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 3 0 3 3 0 3 32 3 1 100 0 0 0 0 1 1 0 1 5 5 3 1 1 1 1 1 1 1 0 1 3 2 1 4096 4096000 2 0 0) /\
    os_whole_access_os_wc_render_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 63) (AVal.int 4095) (AVal.int 1) (AVal.int 0) (AVal.int 3) (AVal.int 3) (AVal.int 0) (AVal.int 3) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 100) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 63) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 5) (AVal.int 5) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 4096) (AVal.int 4096000) (AVal.int 2) (AVal.int 0) (AVal.int 0) = aBool (os_whole_access_os_wc_render_ok_typed 1 0 1 7 7 3 3 1 1 1 1 1 1 2 2 0 7 1 1 1 63 4095 1 0 3 3 0 3 32 3 1 100 0 0 0 0 63 1 0 1 5 5 3 1 1 1 1 1 1 1 0 1 3 2 1 4096 4096000 2 0 0) /\
    os_whole_access_os_wc_consent_mint_ok (AVal.int 3) (AVal.int 3) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 100) (AVal.int 200) (AVal.int 50) (AVal.int 1000) (AVal.int 1) (AVal.int 0) (AVal.int 0) = aBool (os_whole_access_os_wc_consent_mint_ok_typed 3 3 6 1 3 1 1 1 1 1 1 1 1 1 7 1 1 100 200 50 1000 1 0 0) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 9) (AVal.int 2) (AVal.int 7) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 7 9) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 9) (AVal.int 2) (AVal.int 8) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 8 9) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 0) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 9) (AVal.int 2) (AVal.int 7) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 0 1 6 1 3 9 2 7 9) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 5) (AVal.int 9) (AVal.int 2) (AVal.int 7) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 5 9 2 7 9) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 10) (AVal.int 2) (AVal.int 7) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 10 2 7 9) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 8) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 9) (AVal.int 2) (AVal.int 8) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 8 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 8 9) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 2) (AVal.int 3) (AVal.int 9) (AVal.int 2) (AVal.int 7) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 2 3 9 2 7 9) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 9) (AVal.int 3) (AVal.int 7) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 3 7 9) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 9) (AVal.int 2) (AVal.int 7) (AVal.int 10) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 7 10) /\
    os_whole_access_os_wc_consent_export_ok (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 2) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 2) (AVal.int 1) (AVal.int 16) (AVal.int 32) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 0) (AVal.int 27) (AVal.int 3) (AVal.int 32) (AVal.int 27) (AVal.int 1) (AVal.int 100) (AVal.int 60100) (AVal.int 2) (AVal.int 1) (AVal.int 1) (AVal.int 260) (AVal.int 16777216) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 1) (AVal.int 9) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 1) (AVal.int 3) (AVal.int 9) (AVal.int 2) (AVal.int 7) (AVal.int 9) = aBool (os_whole_access_os_wc_consent_export_ok_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 2 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1 100 60100 2 1 1 260 16777216 1 1 0 1 9 1 1 6 1 3 9 2 7 9) /\
    os_whole_access_os_wc_coherent_p (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 6) (AVal.int 3) (AVal.int 5) (AVal.int 1) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1) /\
    os_whole_access_os_wc_coherent_p (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 8) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 6) (AVal.int 3) (AVal.int 5) (AVal.int 1) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_coherent_p_typed 7 6 3 8 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1) /\
    os_whole_access_os_wc_coherent_p (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 6) (AVal.int 3) (AVal.int 5) (AVal.int 1) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 7 0 0 0 0 7 1 1) /\
    os_whole_access_os_wc_coherent_p (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 6) (AVal.int 3) (AVal.int 5) (AVal.int 1) (AVal.int 9) (AVal.int 6) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 6 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1) /\
    os_whole_access_os_wc_coherent_p (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 6) (AVal.int 3) (AVal.int 5) (AVal.int 1) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 3 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1) /\
    os_whole_access_os_wc_coherent_p (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 6) (AVal.int 3) (AVal.int 5) (AVal.int 1) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 2) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 2 0 0 0 0 0 7 1 1) /\
    os_whole_access_os_wc_coherent_p (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 6) (AVal.int 3) (AVal.int 5) (AVal.int 1) (AVal.int 9) (AVal.int 5) (AVal.int 2) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 3 9 6 3 5 1 9 5 2 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1) /\
    os_whole_access_os_wc_coherent_p (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 7) (AVal.int 7) (AVal.int 2) (AVal.int 9) (AVal.int 6) (AVal.int 3) (AVal.int 5) (AVal.int 1) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 6) (AVal.int 3) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_coherent_p_typed 7 6 3 7 7 2 9 6 3 5 1 9 5 1 7 6 3 2 1 7 2 1 7 6 3 4 1 7 4 1 0 0 0 0 0 7 1 1) /\
    os_whole_access_os_wc_epoch_step_ok (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 7 3 9 5 1 7 2 1 7 4 1 7 1 1) /\
    os_whole_access_os_wc_epoch_revokes_p (AVal.int 7) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_revokes_p_typed 7 7 3 9 5 1 7 2 1 7 4 1 7 1 1 7 3 9 5 1 7 2 1 7 4 1 7 1 1) /\
    os_whole_access_os_wc_epoch_step_ok (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 10) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 8 1 1 8 1 1 8 1 1) /\
    os_whole_access_os_wc_epoch_revokes_p (AVal.int 0) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 10) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_revokes_p_typed 0 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 8 1 1 8 1 1 8 1 1) /\
    os_whole_access_os_wc_epoch_step_ok (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 10) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 7 2 1 8 1 1 7 1 1) /\
    os_whole_access_os_wc_epoch_revokes_p (AVal.int 0) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 10) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_revokes_p_typed 0 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 7 2 1 8 1 1 7 1 1) /\
    os_whole_access_os_wc_epoch_step_ok (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 10) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 8) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 8 1 10 1 1 7 1 1 8 1 1 7 1 1) /\
    os_whole_access_os_wc_epoch_step_ok (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_step_ok_typed 7 3 9 5 1 7 2 1 7 4 1 7 1 1 7 2 9 5 1 7 2 1 7 4 1 7 1 1) /\
    os_whole_access_os_wc_epoch_revokes_p (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 5) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) (AVal.int 7) (AVal.int 3) (AVal.int 9) (AVal.int 6) (AVal.int 1) (AVal.int 7) (AVal.int 2) (AVal.int 1) (AVal.int 7) (AVal.int 4) (AVal.int 1) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_epoch_revokes_p_typed 1 7 3 9 5 1 7 2 1 7 4 1 7 1 1 7 3 9 6 1 7 2 1 7 4 1 7 1 1) /\
    os_whole_access_os_wc_launch_record_ok (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 5) (AVal.int 127) (AVal.int 2) (AVal.int 15) (AVal.int 7) (AVal.int 0) (AVal.int 1) = aBool (os_whole_access_os_wc_launch_record_ok_typed 1 1 1 2 1 0 0 0 1 1 1 0 0 0 1 5 127 2 15 7 0 1) /\
    os_whole_access_os_wc_launch_record_ok (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 2) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 5) (AVal.int 127) (AVal.int 2) (AVal.int 15) (AVal.int 7) (AVal.int 0) (AVal.int 1) = aBool (os_whole_access_os_wc_launch_record_ok_typed 1 1 0 2 1 0 0 0 1 1 1 0 0 0 1 5 127 2 15 7 0 1) /\
    os_whole_access_os_wc_launch_record_ok (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 0) (AVal.int 0) (AVal.int 1) (AVal.int 5) (AVal.int 127) (AVal.int 2) (AVal.int 15) (AVal.int 7) (AVal.int 1) (AVal.int 1) = aBool (os_whole_access_os_wc_launch_record_ok_typed 1 1 1 2 1 0 0 0 1 1 1 0 0 0 1 5 127 2 15 7 1 1) /\
    os_whole_access_os_wc_held_gate_p (AVal.int 4) (AVal.int 5) (AVal.int 2504) = aBool (os_whole_access_os_wc_held_gate_p_typed 4 5 2504) /\
    os_whole_access_os_wc_held_gate_p (AVal.int 5) (AVal.int 14) (AVal.int 0) = aBool (os_whole_access_os_wc_held_gate_p_typed 5 14 0) /\
    os_whole_access_os_wc_held_gate_p (AVal.int 7) (AVal.int 5) (AVal.int 2504) = aBool (os_whole_access_os_wc_held_gate_p_typed 7 5 2504) /\
    os_whole_access_os_wc_held_gate_p (AVal.int 1) (AVal.int 5) (AVal.int 2504) = aBool (os_whole_access_os_wc_held_gate_p_typed 1 5 2504) /\
    os_whole_access_os_wc_held_gate_p (AVal.int 5) (AVal.int 3) (AVal.int 64) = aBool (os_whole_access_os_wc_held_gate_p_typed 5 3 64) /\
    os_whole_access_os_wc_supervisor_p (AVal.int 2) = aBool (os_whole_access_os_wc_supervisor_p_typed 2) /\
    os_whole_access_os_wc_fs_within_p (AVal.int 0) (AVal.int 2) (AVal.int 4) (AVal.int 32) (AVal.int 27) (AVal.int 0) (AVal.int 1) (AVal.int 2) (AVal.int 1) (AVal.int 4) (AVal.int 32) (AVal.int 27) (AVal.int 0) (AVal.int 1) = aBool (os_whole_access_os_wc_fs_within_p_typed 0 2 4 32 27 0 1 2 1 4 32 27 0 1) /\
    os_whole_access_os_wc_fs_within_p (AVal.int 2) (AVal.int 2) (AVal.int 1) (AVal.int 32) (AVal.int 16) (AVal.int 0) (AVal.int 1) (AVal.int 2) (AVal.int 1) (AVal.int 4) (AVal.int 32) (AVal.int 27) (AVal.int 0) (AVal.int 1) = aBool (os_whole_access_os_wc_fs_within_p_typed 2 2 1 32 16 0 1 2 1 4 32 27 0 1) /\
    os_whole_access_os_wc_fs_within_p (AVal.int 2) (AVal.int 2) (AVal.int 1) (AVal.int 32) (AVal.int 16) (AVal.int 0) (AVal.int 1) (AVal.int 2) (AVal.int 4) (AVal.int 1) (AVal.int 32) (AVal.int 16) (AVal.int 0) (AVal.int 1) = aBool (os_whole_access_os_wc_fs_within_p_typed 2 2 1 32 16 0 1 2 4 1 32 16 0 1) /\
    os_whole_access_os_wc_fs_within_p (AVal.int 1) (AVal.int 2) (AVal.int 1) (AVal.int 32) (AVal.int 16) (AVal.int 0) (AVal.int 1) (AVal.int 2) (AVal.int 4) (AVal.int 1) (AVal.int 32) (AVal.int 16) (AVal.int 0) (AVal.int 1) = aBool (os_whole_access_os_wc_fs_within_p_typed 1 2 1 32 16 0 1 2 4 1 32 16 0 1) /\
    os_whole_access_os_wc_fs_within_p (AVal.int 2) (AVal.int 3) (AVal.int 1) (AVal.int 32) (AVal.int 16) (AVal.int 0) (AVal.int 1) (AVal.int 2) (AVal.int 4) (AVal.int 1) (AVal.int 32) (AVal.int 16) (AVal.int 0) (AVal.int 1) = aBool (os_whole_access_os_wc_fs_within_p_typed 2 3 1 32 16 0 1 2 4 1 32 16 0 1) /\
    os_whole_access_os_wc_fs_within_p (AVal.int 0) (AVal.int 2) (AVal.int 5) (AVal.int 32) (AVal.int 27) (AVal.int 0) (AVal.int 1) (AVal.int 2) (AVal.int 1) (AVal.int 4) (AVal.int 32) (AVal.int 27) (AVal.int 0) (AVal.int 1) = aBool (os_whole_access_os_wc_fs_within_p_typed 0 2 5 32 27 0 1 2 1 4 32 27 0 1) /\
    os_whole_access_os_wc_ui_within_p (AVal.int 1) (AVal.int 13) (AVal.int 47) (AVal.int 13) (AVal.int 31) (AVal.int 3) = aBool (os_whole_access_os_wc_ui_within_p_typed 1 13 47 13 31 3) /\
    os_whole_access_os_wc_ui_within_p (AVal.int 1) (AVal.int 15) (AVal.int 47) (AVal.int 13) (AVal.int 31) (AVal.int 3) = aBool (os_whole_access_os_wc_ui_within_p_typed 1 15 47 13 31 3) /\
    os_whole_access_os_wc_ui_within_p (AVal.int 4) (AVal.int 1) (AVal.int 47) (AVal.int 13) (AVal.int 31) (AVal.int 3) = aBool (os_whole_access_os_wc_ui_within_p_typed 4 1 47 13 31 3) /\
    os_whole_access_os_wc_ui_within_p (AVal.int 2) (AVal.int 31) (AVal.int 47) (AVal.int 13) (AVal.int 31) (AVal.int 3) = aBool (os_whole_access_os_wc_ui_within_p_typed 2 31 47 13 31 3) /\
    os_whole_access_os_wc_dev_within_p (AVal.int 3) (AVal.int 1) (AVal.int 7) (AVal.int 268435456) (AVal.int 67108864) (AVal.int 0) (AVal.int 8) (AVal.int 1) (AVal.int 7) (AVal.int 268435456) (AVal.int 67108864) (AVal.int 0) = aBool (os_whole_access_os_wc_dev_within_p_typed 3 1 7 268435456 67108864 0 8 1 7 268435456 67108864 0) /\
    os_whole_access_os_wc_dev_within_p (AVal.int 3) (AVal.int 1) (AVal.int 7) (AVal.int 268439552) (AVal.int 67108864) (AVal.int 0) (AVal.int 8) (AVal.int 1) (AVal.int 7) (AVal.int 268435456) (AVal.int 67108864) (AVal.int 0) = aBool (os_whole_access_os_wc_dev_within_p_typed 3 1 7 268439552 67108864 0 8 1 7 268435456 67108864 0) /\
    os_whole_access_os_wc_net_within_p (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int 0) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int 0) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) = aBool (os_whole_access_os_wc_net_within_p_typed 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0) /\
    os_whole_access_os_wc_net_within_p (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 6) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int 0) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int 0) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) = aBool (os_whole_access_os_wc_net_within_p_typed 0 1 16 6 32 0 0 9000 9000 1 0 65536 65536 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0) /\
    os_whole_access_os_wc_net_within_p (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int (-1)) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int 0) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) = aBool (os_whole_access_os_wc_net_within_p_typed 0 1 16 2 32 0 0 9000 9000 1 (-1) 65536 65536 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0) /\
    os_whole_access_os_wc_net_within_p (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int (-1)) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int (-1)) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) = aBool (os_whole_access_os_wc_net_within_p_typed 0 1 16 2 32 0 0 9000 9000 1 (-1) 65536 65536 0 1 16 2 32 0 0 9000 9000 1 (-1) 65536 65536 0) /\
    os_whole_access_os_wc_net_within_p (AVal.int 2) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int 0) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 2) (AVal.int 32) (AVal.int 0) (AVal.int 0) (AVal.int 9000) (AVal.int 9000) (AVal.int 1) (AVal.int 0) (AVal.int 65536) (AVal.int 65536) (AVal.int 0) = aBool (os_whole_access_os_wc_net_within_p_typed 2 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0) /\
    os_whole_access_os_wc_net_within_p (AVal.int 0) (AVal.int 2) (AVal.int 16) (AVal.int 4) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 443) (AVal.int 443) (AVal.int 2) (AVal.int 0) (AVal.int 16777216) (AVal.int 65536) (AVal.int 1) (AVal.int 2) (AVal.int 16) (AVal.int 4) (AVal.int 1) (AVal.int 1) (AVal.int 0) (AVal.int 443) (AVal.int 443) (AVal.int 2) (AVal.int 0) (AVal.int 16777216) (AVal.int 65536) (AVal.int 1) = aBool (os_whole_access_os_wc_net_within_p_typed 0 2 16 4 1 1 0 443 443 2 0 16777216 65536 1 2 16 4 1 1 0 443 443 2 0 16777216 65536 1) /\
    os_whole_access_os_wc_net_within_p (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 4) (AVal.int 1) (AVal.int 1) (AVal.int 3) (AVal.int 443) (AVal.int 443) (AVal.int 16) (AVal.int 0) (AVal.int 4194304) (AVal.int 33554432) (AVal.int 0) (AVal.int 1) (AVal.int 16) (AVal.int 4) (AVal.int 1) (AVal.int 1) (AVal.int 3) (AVal.int 443) (AVal.int 443) (AVal.int 16) (AVal.int 0) (AVal.int 4194304) (AVal.int 33554432) (AVal.int 0) = aBool (os_whole_access_os_wc_net_within_p_typed 0 1 16 4 1 1 3 443 443 16 0 4194304 33554432 0 1 16 4 1 1 3 443 443 16 0 4194304 33554432 0) /\
    os_whole_access_os_wc_path_sink (AVal.int 3) = AVal.int (os_whole_access_os_wc_path_sink_typed 3) /\
    os_whole_access_os_wc_path_sink (AVal.int 6) = AVal.int (os_whole_access_os_wc_path_sink_typed 6) /\
    os_whole_access_os_wc_kind_bit (AVal.int 4) = AVal.int (os_whole_access_os_wc_kind_bit_typed 4) /\
    os_whole_access_os_wc_kind_bit (AVal.int 6) = AVal.int (os_whole_access_os_wc_kind_bit_typed 6) /\
    aIsErr (os_whole_access_os_wc_path_sink (AVal.sym "x")) = true /\
    aIsErr (os_whole_access_os_wc_path_sink (AVal.int 1152921504606846976)) = true /\
    aIsErr (os_whole_access_os_wc_kind_bit (AVal.sym "x")) = true /\
    aIsErr (os_whole_access_os_wc_kind_bit (AVal.int 1152921504606846976)) = true :=
  And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

-- Certificate helper: Root 2 denies whenever the r sinks mask lies inside a mask m disjoint from sinks
-- 4, 8, 16 and 32 (an instance of W1c).
theorem transfer_denied_of_rsinks
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease)
    (m : Int) (hm0 : 0 <= m) (hm1 : m <= 63) (hm : aFxAndInt m 60 = 0) (hsub : aFxAndInt r_sinks m = r_sinks) :
    os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = false := by
  cases hr : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease with
  | false => rfl
  | true =>
    exfalso
    have c := W1c_sink_mask_monotone path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
      h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
    have q := transfer_facts path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
    have hs := c.2.2.1
    have ho := c.2.1
    have b := sub_bound (c := r_sinks) (p := m) hm0 (by omega) hsub
    have t := mask_subset_trans (c := (os_whole_access_os_wc_path_sink_typed path)) (p := r_sinks) (k := m) (by omega) (by omega) (by omega) (by omega)
      hm0 (by omega) (by rw [and_comm_int]; exact hs) hsub
    have z := mask_disjoint (s := (os_whole_access_os_wc_path_sink_typed path)) (m := m) (d := 60) (by omega) (by omega) hm0 (by omega) (by decide) (by decide) t
      (by cases c.1 with
          | inl e => rw [e]; decide
          | inr e => cases e with
            | inl e => rw [e]; decide
            | inr e => cases e with
              | inl e => rw [e]; decide
              | inr e => rw [e]; decide) hm
    omega

-- Certificate helper: Root 2 denies whenever the obj sinks mask lies inside a mask m disjoint from sinks
-- 4, 8, 16 and 32 (an instance of W1c).
theorem transfer_denied_of_osinks
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease)
    (m : Int) (hm0 : 0 <= m) (hm1 : m <= 63) (hm : aFxAndInt m 60 = 0) (hsub : aFxAndInt obj_sinks m = obj_sinks) :
    os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = false := by
  cases hr : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease with
  | false => rfl
  | true =>
    exfalso
    have c := W1c_sink_mask_monotone path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
      h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
    have q := transfer_facts path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
    have hs := c.2.2.1
    have ho := c.2.1
    have b := sub_bound (c := obj_sinks) (p := m) hm0 (by omega) hsub
    have t := mask_subset_trans (c := (os_whole_access_os_wc_path_sink_typed path)) (p := obj_sinks) (k := m) (by omega) (by omega) (by omega) (by omega)
      hm0 (by omega) (by rw [and_comm_int]; exact ho) hsub
    have z := mask_disjoint (s := (os_whole_access_os_wc_path_sink_typed path)) (m := m) (d := 60) (by omega) (by omega) hm0 (by omega) (by decide) (by decide) t
      (by cases c.1 with
          | inl e => rw [e]; decide
          | inr e => cases e with
            | inl e => rw [e]; decide
            | inr e => cases e with
              | inl e => rw [e]; decide
              | inr e => rw [e]; decide) hm
    omega

-- Certificate helper: Root 2 denies whenever the object or the read cap lacks the path's sink.
theorem transfer_denied_of_missing_sink
    (path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep
    live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep
    obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok
    now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep
    live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease : Int)
    (h_path : inFix61 path) (h_r_active : inFix61 r_active) (h_obj_erased : inFix61 obj_erased)
    (h_r_anc_alive : inFix61 r_anc_alive) (h_r_boot : inFix61 r_boot) (h_live_boot : inFix61 live_boot)
    (h_r_owner : inFix61 r_owner) (h_caller_dom : inFix61 caller_dom) (h_r_gen : inFix61 r_gen) (h_caller_gen
    : inFix61 caller_gen) (h_r_obj_ep : inFix61 r_obj_ep) (h_live_obj_ep : inFix61 live_obj_ep) (h_r_slot_ep
    : inFix61 r_slot_ep) (h_live_r_slot_ep : inFix61 live_r_slot_ep) (h_r_space : inFix61 r_space)
    (h_target_space : inFix61 target_space) (h_r_obj_id : inFix61 r_obj_id) (h_target_obj_id : inFix61
    target_obj_id) (h_r_grantor : inFix61 r_grantor) (h_r_pol_ep : inFix61 r_pol_ep) (h_obj_pol_ep : inFix61
    obj_pol_ep) (h_r_ops : inFix61 r_ops) (h_r_types : inFix61 r_types) (h_r_sinks : inFix61 r_sinks)
    (h_r_flags : inFix61 r_flags) (h_r_max_cls : inFix61 r_max_cls) (h_conf_cls : inFix61 conf_cls) (h_sealed
    : inFix61 sealed) (h_obj_owner : inFix61 obj_owner) (h_obj_type : inFix61 obj_type) (h_obj_sinks :
    inFix61 obj_sinks) (h_scope_ok : inFix61 scope_ok) (h_now_ms : inFix61 now_ms) (h_r_lease : inFix61
    r_lease) (h_obj_foreign : inFix61 obj_foreign) (h_cur_hwm : inFix61 cur_hwm) (h_cur_fhwm : inFix61
    cur_fhwm) (h_cur_sinks : inFix61 cur_sinks) (h_e_active : inFix61 e_active) (h_e_anc_alive : inFix61
    e_anc_alive) (h_e_boot : inFix61 e_boot) (h_e_owner : inFix61 e_owner) (h_e_gen : inFix61 e_gen)
    (h_e_obj_ep : inFix61 e_obj_ep) (h_live_e_obj_ep : inFix61 live_e_obj_ep) (h_e_slot_ep : inFix61
    e_slot_ep) (h_live_e_slot_ep : inFix61 live_e_slot_ep) (h_e_sinks : inFix61 e_sinks) (h_e_lease : inFix61
    e_lease)
    (s : Int) (hs : os_whole_access_os_wc_path_sink_typed path = s)
    (hx : aFxAndInt obj_sinks s = 0 \/ aFxAndInt r_sinks s = 0) :
    os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease = false := by
  cases hr : os_whole_access_os_wc_flow_transfer_ok_typed path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease with
  | false => rfl
  | true =>
    exfalso
    have c := W1c_sink_mask_monotone path r_active obj_erased r_anc_alive r_boot live_boot r_owner caller_dom r_gen caller_gen r_obj_ep live_obj_ep r_slot_ep live_r_slot_ep r_space target_space r_obj_id target_obj_id r_grantor r_pol_ep obj_pol_ep r_ops r_types r_sinks r_flags r_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms r_lease obj_foreign cur_hwm cur_fhwm cur_sinks e_active e_anc_alive e_boot e_owner e_gen e_obj_ep live_e_obj_ep e_slot_ep live_e_slot_ep e_sinks e_lease
      h_path h_r_active h_obj_erased h_r_anc_alive h_r_boot h_live_boot h_r_owner h_caller_dom h_r_gen h_caller_gen h_r_obj_ep h_live_obj_ep h_r_slot_ep h_live_r_slot_ep h_r_space h_target_space h_r_obj_id h_target_obj_id h_r_grantor h_r_pol_ep h_obj_pol_ep h_r_ops h_r_types h_r_sinks h_r_flags h_r_max_cls h_conf_cls h_sealed h_obj_owner h_obj_type h_obj_sinks h_scope_ok h_now_ms h_r_lease h_obj_foreign h_cur_hwm h_cur_fhwm h_cur_sinks h_e_active h_e_anc_alive h_e_boot h_e_owner h_e_gen h_e_obj_ep h_live_e_obj_ep h_e_slot_ep h_live_e_slot_ep h_e_sinks h_e_lease hr
    rw [hs] at c
    omega

end OsWholeSystemSafety

#print axioms OsWholeSystemSafety.inFix61_pin
#print axioms OsWholeSystemSafety.wrap
#print axioms OsWholeSystemSafety.fix_of
#print axioms OsWholeSystemSafety.wrap_and
#print axioms OsWholeSystemSafety.and_fix
#print axioms OsWholeSystemSafety.dite_peel
#print axioms OsWholeSystemSafety.ite_else_false_eq_true
#print axioms OsWholeSystemSafety.ite_then_true_eq_true
#print axioms OsWholeSystemSafety.ite_bool_eq_true
#print axioms OsWholeSystemSafety.ite_int_eq
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_valid_id_p
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_valid_masks_p
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_lease_ok
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_lifecycle_ok
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_hwm_next
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_sink_gate_ok
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_egress_allowed_core
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_obj_common_ok
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_obj_target_ok
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_visible_mode_ok
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_entry_visible_core
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_flow_obj_ok
#print axioms OsWholeSystemSafety.bridge_os_access_os_acc_flow_allowed_core
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_valid_id_p
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_valid_ts_p
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_mask_p
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_lease_ok
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_prov_ok
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_ops_shape_p
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_sinks_shape_p
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_cap_scheme_tls_p
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_cap_live_nq_p
#print axioms OsWholeSystemSafety.bridge_os_net_access_os_net_flow_pair_ok
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_flag_p
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_in_p
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_valid_id_p
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_valid_ts_p
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_lease_ok
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_lifecycle_ok
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_layer_table_p
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_layer_allowed_core
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_commit_allowed_core
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_complete_domain_p
#print axioms OsWholeSystemSafety.bridge_os_ui_access_os_ui_consent_complete_ok_core
#print axioms OsWholeSystemSafety.bridge_os_dev_access_id_p
#print axioms OsWholeSystemSafety.bridge_os_dev_access_nat_p
#print axioms OsWholeSystemSafety.bridge_os_dev_access_bit_p
#print axioms OsWholeSystemSafety.bridge_os_dev_access_in_p
#print axioms OsWholeSystemSafety.bridge_os_dev_access_pow2_p
#print axioms OsWholeSystemSafety.bridge_os_dev_access_page_p
#print axioms OsWholeSystemSafety.bridge_os_dev_access_lease_ok
#print axioms OsWholeSystemSafety.bridge_os_dev_access_os_dev_lifecycle_ok
#print axioms OsWholeSystemSafety.bridge_os_dev_access_dma_frame_ok
#print axioms OsWholeSystemSafety.bridge_os_dev_access_os_dev_dma_map_allowed_core
#print axioms OsWholeSystemSafety.bridge_os_dev_access_flash_geom_ok
#print axioms OsWholeSystemSafety.bridge_os_dev_access_os_flash_op_ok
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_valid_id_p
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_valid_ctr_p
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_tier_bit
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_release_admit_core
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_update_admit_core
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_tier_in_mask
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_arch_ok
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_image_ok
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_launch_dom_ok
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_launch_sem_ok
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_launch_ok
#print axioms OsWholeSystemSafety.bridge_os_boot_access_os_ba_ks_use_ok
#print axioms OsWholeSystemSafety.and_nat
#print axioms OsWholeSystemSafety.and_bounds
#print axioms OsWholeSystemSafety.and_toNat
#print axioms OsWholeSystemSafety.sub_nat
#print axioms OsWholeSystemSafety.nat_sub
#print axioms OsWholeSystemSafety.mask_subset_trans
#print axioms OsWholeSystemSafety.sup_nat
#print axioms OsWholeSystemSafety.nat_sup
#print axioms OsWholeSystemSafety.mask_subset_of_and
#print axioms OsWholeSystemSafety.mask_disjoint
#print axioms OsWholeSystemSafety.shr4
#print axioms OsWholeSystemSafety.shr8
#print axioms OsWholeSystemSafety.and15_eq
#print axioms OsWholeSystemSafety.wc_unpack_eq
#print axioms OsWholeSystemSafety.sup_trans
#print axioms OsWholeSystemSafety.mask_zero_sub
#print axioms OsWholeSystemSafety.and_comm_int
#print axioms OsWholeSystemSafety.path_sink_mid
#print axioms OsWholeSystemSafety.post_facts
#print axioms OsWholeSystemSafety.w0
#print axioms OsWholeSystemSafety.w1
#print axioms OsWholeSystemSafety.w2
#print axioms OsWholeSystemSafety.w3
#print axioms OsWholeSystemSafety.w4
#print axioms OsWholeSystemSafety.w5
#print axioms OsWholeSystemSafety.w8
#print axioms OsWholeSystemSafety.w16
#print axioms OsWholeSystemSafety.w63
#print axioms OsWholeSystemSafety.w16384
#print axioms OsWholeSystemSafety.hwm_next_fix
#print axioms OsWholeSystemSafety.path_sink_fix
#print axioms OsWholeSystemSafety.egress_elim
#print axioms OsWholeSystemSafety.transfer_elim
#print axioms OsWholeSystemSafety.transfer_facts
#print axioms OsWholeSystemSafety.W1a_sensitive_render_only
#print axioms OsWholeSystemSafety.W1b_private_never_off_device
#print axioms OsWholeSystemSafety.W1c_sink_mask_monotone
#print axioms OsWholeSystemSafety.render_elim
#print axioms OsWholeSystemSafety.commit_sinks
#print axioms OsWholeSystemSafety.W1d_render_respects_sinks
#print axioms OsWholeSystemSafety.recv_facts
#print axioms OsWholeSystemSafety.W1e_ipc_loopback_no_laundering
#print axioms OsWholeSystemSafety.bound_elim
#print axioms OsWholeSystemSafety.pair_elim
#print axioms OsWholeSystemSafety.flow_elim
#print axioms OsWholeSystemSafety.W1f_consent_export_bound
#print axioms OsWholeSystemSafety.complete_mint_elim
#print axioms OsWholeSystemSafety.complete_fix
#print axioms OsWholeSystemSafety.W1g_mint_export_roles
#print axioms OsWholeSystemSafety.gate_elim
#print axioms OsWholeSystemSafety.W2a_gate_denies_privileged
#print axioms OsWholeSystemSafety.policy_denied_of_app
#print axioms OsWholeSystemSafety.ks_denied_of_app
#print axioms OsWholeSystemSafety.update_threshold
#print axioms OsWholeSystemSafety.ks_use_supervisor
#print axioms OsWholeSystemSafety.W2b_boot_and_keystore_contained
#print axioms OsWholeSystemSafety.dev_lifecycle_owner
#print axioms OsWholeSystemSafety.flash_read_only
#print axioms OsWholeSystemSafety.dma_denied_of_nopriv
#print axioms OsWholeSystemSafety.flash_denied_of_nopriv
#print axioms OsWholeSystemSafety.flash_elim
#print axioms OsWholeSystemSafety.W2c_device_contained
#print axioms OsWholeSystemSafety.W2d_foreign_space_contained
#print axioms OsWholeSystemSafety.W2e_net_admin_and_secure_layer_contained
#print axioms OsWholeSystemSafety.fs_part_iff
#print axioms OsWholeSystemSafety.net_part_iff
#print axioms OsWholeSystemSafety.ui_part_iff
#print axioms OsWholeSystemSafety.dev_part_iff
#print axioms OsWholeSystemSafety.coherent_iff
#print axioms OsWholeSystemSafety.step_iff
#print axioms OsWholeSystemSafety.revokes_iff
#print axioms OsWholeSystemSafety.launch_record_elim
#print axioms OsWholeSystemSafety.partR_back
#print axioms OsWholeSystemSafety.partR_revoke
#print axioms OsWholeSystemSafety.W3a_shared_identity
#print axioms OsWholeSystemSafety.W3b_stale_stamp_denied
#print axioms OsWholeSystemSafety.W3c_no_resurrection
#print axioms OsWholeSystemSafety.W3d_recheck_after_revocation_fails
#print axioms OsWholeSystemSafety.tripR_trans
#print axioms OsWholeSystemSafety.W3e_step_preorder
#print axioms OsWholeSystemSafety.W3f_respawn_denies_old_stamp
#print axioms OsWholeSystemSafety.W3g_reboot_revokes
#print axioms OsWholeSystemSafety.sub_bound
#print axioms OsWholeSystemSafety.kind_bit_fix
#print axioms OsWholeSystemSafety.fs_range_of_wr
#print axioms OsWholeSystemSafety.net_range_of_wr
#print axioms OsWholeSystemSafety.ui_range_of_wr
#print axioms OsWholeSystemSafety.dev_range_of_wr
#print axioms OsWholeSystemSafety.fs_within_iff
#print axioms OsWholeSystemSafety.net_within_iff
#print axioms OsWholeSystemSafety.ui_within_iff
#print axioms OsWholeSystemSafety.dev_within_iff
#print axioms OsWholeSystemSafety.W4a_within_exact
#print axioms OsWholeSystemSafety.W4b_fs_derive_preserves_ceiling
#print axioms OsWholeSystemSafety.net_derive_facts
#print axioms OsWholeSystemSafety.W4c_net_derive_preserves_ceiling
#print axioms OsWholeSystemSafety.ui_derive_facts
#print axioms OsWholeSystemSafety.W4d_ui_derive_preserves_ceiling
#print axioms OsWholeSystemSafety.dev_derive_facts
#print axioms OsWholeSystemSafety.W4e_dev_derive_preserves_ceiling
#print axioms OsWholeSystemSafety.chain_preserves
#print axioms OsWholeSystemSafety.ui_step_within
#print axioms OsWholeSystemSafety.W4f_chain_preserves_ceiling
#print axioms OsWholeSystemSafety.W5c_bridges
#print axioms OsWholeSystemSafety.W5a_composed_implies_constituents
#print axioms OsWholeSystemSafety.prov_of_egress
#print axioms OsWholeSystemSafety.W5b_transfer_scalar_equiv
#print axioms OsWholeSystemSafety.W6a_deny_by_default
#print axioms OsWholeSystemSafety.W6b_positive_witnesses
#print axioms OsWholeSystemSafety.W6c_paired_negative_witnesses
#print axioms OsWholeSystemSafety.W6d_boxed_agreement_on_witnesses
#print axioms OsWholeSystemSafety.transfer_denied_of_rsinks
#print axioms OsWholeSystemSafety.transfer_denied_of_osinks
#print axioms OsWholeSystemSafety.transfer_denied_of_missing_sink
