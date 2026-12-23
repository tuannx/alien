-- @alien-proof: extracted
/-
  OsDevAccessSafety: universal Lean 4 safety theorems (H1..H27) over the mechanically extracted
  HW-HAL Proven Device Access roots OsDevAccessExtracted (generated from lib/os/dev_access.aln by
  build/alien-lean). Every theorem carries inFix61 hypotheses on every Int parameter and is stated
  over the extracted _typed functions. Init-only Lean 4, zero sorry, zero axiom, zero native_decide.
-/

import AlienPrelude
import OsDevAccessExtracted
open AlienPrelude

namespace OsDevAccessSafety

open OsDevAccessExtracted

def ACC_MAX_ID : Int := 4503599627370495

def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

-- ===========================================================================
-- 1. 61-bit fixnum wrap, literal reduction and bitwise helpers
-- ===========================================================================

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

theorem dev_aFxWrap_idem (n : Int) : aFxWrap (aFxWrap n) = aFxWrap n :=
  aFxWrap_of_inFix61 (aFxWrap_inFix61 n)

theorem aFxAndInt_inFix61 (a b : Int) : inFix61 (aFxAndInt a b) := by
  unfold aFxAndInt
  exact aFxWrap_inFix61 _

theorem aFxWrap_aFxAndInt (a b : Int) : aFxWrap (aFxAndInt a b) = aFxAndInt a b :=
  aFxWrap_of_inFix61 (aFxAndInt_inFix61 a b)

theorem aFxAndInt_small_eq {a b : Int} (ha0 : 0 <= a) (ha1 : a < aFxHalf)
    (hb0 : 0 <= b) (hb1 : b < aFxHalf) :
    aFxAndInt a b = Int.ofNat (a.toNat &&& b.toNat) := by
  unfold aFxAndInt aFxWrap aFxModVal aFxHalf at *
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

/-- For non-negative 52-bit arguments the masked value lies in [0, b]. -/
theorem aFxAndInt_bounds {a b : Int} (ha0 : 0 <= a) (ha1 : a <= 4503599627370495)
    (hb0 : 0 <= b) (hb1 : b <= 4503599627370495) :
    0 <= aFxAndInt a b /\ aFxAndInt a b <= b := by
  rw [aFxAndInt_small_eq ha0 (by unfold aFxHalf; omega) hb0 (by unfold aFxHalf; omega)]
  have hle : (a.toNat &&& b.toNat) <= b.toNat := Nat.and_le_right
  have hle_i : Int.ofNat (a.toNat &&& b.toNat) <= Int.ofNat b.toNat := Int.ofNat_le.mpr hle
  have hbt : Int.ofNat b.toNat = b := Int.toNat_of_nonneg hb0
  have hge : 0 <= Int.ofNat (a.toNat &&& b.toNat) := Int.natCast_nonneg _
  omega

/-- A 0/1 flag disjunction as a linear range (keeps omega from case-splitting every flag). -/
theorem bit_or_iff (x : Int) : (x = 0 \/ x = 1) <-> (0 <= x /\ x <= 1) := by
  omega

/-- For a power-of-two page size p (Root 22's pow2-p), masking with p - 1 is the remainder mod p. -/
theorem mask_eq_mod {off p : Int} (ho0 : 0 <= off) (ho1 : off <= 4503599627370495)
    (hp0 : 1 <= p) (hp1 : p <= 4503599627370495) (hpow : aFxAndInt p (p - 1) = 0) :
    aFxAndInt off (p - 1) = off % p := by
  have hH : aFxHalf = 1152921504606846976 := rfl
  have e1 := aFxAndInt_small_eq (a := p) (b := p - 1) (by omega) (by rw [hH]; omega) (by omega) (by rw [hH]; omega)
  have e2 := aFxAndInt_small_eq (a := off) (b := p - 1) (by omega) (by rw [hH]; omega) (by omega) (by rw [hH]; omega)
  have hsub : (p - 1).toNat = p.toNat - 1 := by omega
  rw [e1, hsub] at hpow
  rw [e2, hsub]
  have hnat : p.toNat &&& (p.toNat - 1) = 0 := by
    have h0 := hpow
    simp only [Int.ofNat_eq_natCast] at h0
    exact Int.ofNat_inj.mp h0
  have hpw : p.toNat.isPowerOfTwo := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hnat
  cases hpw with
  | intro k hk =>
    rw [hk, Nat.and_two_pow_sub_one_eq_mod]
    have hp : p = ((2 ^ k : Nat) : Int) := by rw [<- hk]; exact (Int.toNat_of_nonneg (by omega)).symm
    have ho : off = ((off.toNat : Nat) : Int) := (Int.toNat_of_nonneg ho0).symm
    rw [hp]
    conv => rhs; rw [ho]
    simp only [Int.ofNat_eq_natCast]
    exact Int.natCast_emod _ _

theorem max2_spec {a b : Int} (ha : inFix61 a) (hb : inFix61 b) :
    (os_dev_access_max2_typed a b = a /\ b <= a) \/ (os_dev_access_max2_typed a b = b /\ a < b) := by
  simp only [os_dev_access_max2_typed, aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb]
  split <;> omega

theorem min2_spec {a b : Int} (ha : inFix61 a) (hb : inFix61 b) :
    (os_dev_access_min2_typed a b = a /\ a <= b) \/ (os_dev_access_min2_typed a b = b /\ b < a) := by
  simp only [os_dev_access_min2_typed, aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb]
  split <;> omega

theorem max2_inFix61 {a b : Int} (ha : inFix61 a) (hb : inFix61 b) : inFix61 (os_dev_access_max2_typed a b) := by
  rcases max2_spec ha hb with h | h <;> rw [h.1] <;> assumption

theorem min2_inFix61 {a b : Int} (ha : inFix61 a) (hb : inFix61 b) : inFix61 (os_dev_access_min2_typed a b) := by
  rcases min2_spec ha hb with h | h <;> rw [h.1] <;> assumption

theorem aFxWrap_max2 {a b : Int} (ha : inFix61 a) (hb : inFix61 b) :
    aFxWrap (os_dev_access_max2_typed a b) = os_dev_access_max2_typed a b :=
  aFxWrap_of_inFix61 (max2_inFix61 ha hb)

theorem aFxWrap_min2 {a b : Int} (ha : inFix61 a) (hb : inFix61 b) :
    aFxWrap (os_dev_access_min2_typed a b) = os_dev_access_min2_typed a b :=
  aFxWrap_of_inFix61 (min2_inFix61 ha hb)


theorem wl_m1 : aFxWrap (-1) = (-1) := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_0 : aFxWrap 0 = 0 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_1 : aFxWrap 1 = 1 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_2 : aFxWrap 2 = 2 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_3 : aFxWrap 3 = 3 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_4 : aFxWrap 4 = 4 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_5 : aFxWrap 5 = 5 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_6 : aFxWrap 6 = 6 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_7 : aFxWrap 7 = 7 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_8 : aFxWrap 8 = 8 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_12 : aFxWrap 12 = 12 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_16 : aFxWrap 16 = 16 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_20 : aFxWrap 20 = 20 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_30 : aFxWrap 30 = 30 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_31 : aFxWrap 31 = 31 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_48 : aFxWrap 48 = 48 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_63 : aFxWrap 63 = 63 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_127 : aFxWrap 127 = 127 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_256 : aFxWrap 256 = 256 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_1000 : aFxWrap 1000 = 1000 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_2048 : aFxWrap 2048 = 2048 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_4095 : aFxWrap 4095 = 4095 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_4096 : aFxWrap 4096 = 4096 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_32768 : aFxWrap 32768 = 32768 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_65535 : aFxWrap 65535 = 65535 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_65536 : aFxWrap 65536 = 65536 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_999999 : aFxWrap 999999 = 999999 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_1000000 : aFxWrap 1000000 = 1000000 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_86400000 : aFxWrap 86400000 = 86400000 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_4294967295 : aFxWrap 4294967295 = 4294967295 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_4398046511104 : aFxWrap 4398046511104 = 4398046511104 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_281474976710656 : aFxWrap 281474976710656 = 281474976710656 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
theorem wl_4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := aFxWrap_of_inFix61 (by unfold inFix61; omega)


-- ===========================================================================
-- 2. Safety theorems H1..H27
-- ===========================================================================

/-- If any Root 2 condition fails, Roots 2-6 return false (Root 2 is exactly its conjunction). -/
theorem H1_dev_lifecycle_deny (cap_active : Int) (anc_alive : Int) (cap_boot : Int) (live_boot : Int) (cap_owner : Int) (caller_dom : Int) (cap_gen : Int) (caller_gen : Int) (cap_dev_ep : Int) (live_dev_ep : Int) (cap_slot_ep : Int) (live_slot_ep : Int) (now_ms : Int) (lease_exp : Int) (dev_quarantined : Int) (cap_kind_m : Int) (cap_ops_m : Int) (req_perm_m : Int) (win_off_m : Int) (win_len_m : Int) (map_off_m : Int) (map_len_m : Int) (msix_lo_m : Int) (msix_hi_m : Int) (cap_kind_i : Int) (cap_ops_i : Int) (cap_flags_i : Int) (vec_idx_i : Int) (irq_count_i : Int) (is_msi_i : Int) (ir_enabled_i : Int) (cfi_blocked_i : Int) (cap_kind_d : Int) (cap_ops_d : Int) (cap_flags_d : Int) (iova_lo_d : Int) (iova_hi_d : Int) (iova_d : Int) (len_d : Int) (perm_d : Int) (frame_kind_d : Int) (frame_owner_d : Int) (frame_holder_d : Int) (owner_hwm_d : Int) (owner_sinks_d : Int) (owner_frozen_d : Int) (iommu_ok_d : Int) (p_kind_v : Int) (c_kind_v : Int) (p_ops_v : Int) (c_ops_v : Int) (p_off_v : Int) (p_len_v : Int) (c_off_v : Int) (c_len_v : Int) (p_irqs_v : Int) (c_irqs_v : Int) (p_flags_v : Int) (c_flags_v : Int) (p_depth_v : Int) (c_depth_v : Int) (c_lease_v : Int) (target_untrusted_v : Int) (dom_slots_v : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep) (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61 dev_quarantined) (_h_cap_kind_m : inFix61 cap_kind_m) (_h_cap_ops_m : inFix61 cap_ops_m) (_h_req_perm_m : inFix61 req_perm_m) (_h_win_off_m : inFix61 win_off_m) (_h_win_len_m : inFix61 win_len_m) (_h_map_off_m : inFix61 map_off_m) (_h_map_len_m : inFix61 map_len_m) (_h_msix_lo_m : inFix61 msix_lo_m) (_h_msix_hi_m : inFix61 msix_hi_m) (_h_cap_kind_i : inFix61 cap_kind_i) (_h_cap_ops_i : inFix61 cap_ops_i) (_h_cap_flags_i : inFix61 cap_flags_i) (_h_vec_idx_i : inFix61 vec_idx_i) (_h_irq_count_i : inFix61 irq_count_i) (_h_is_msi_i : inFix61 is_msi_i) (_h_ir_enabled_i : inFix61 ir_enabled_i) (_h_cfi_blocked_i : inFix61 cfi_blocked_i) (_h_cap_kind_d : inFix61 cap_kind_d) (_h_cap_ops_d : inFix61 cap_ops_d) (_h_cap_flags_d : inFix61 cap_flags_d) (_h_iova_lo_d : inFix61 iova_lo_d) (_h_iova_hi_d : inFix61 iova_hi_d) (_h_iova_d : inFix61 iova_d) (_h_len_d : inFix61 len_d) (_h_perm_d : inFix61 perm_d) (_h_frame_kind_d : inFix61 frame_kind_d) (_h_frame_owner_d : inFix61 frame_owner_d) (_h_frame_holder_d : inFix61 frame_holder_d) (_h_owner_hwm_d : inFix61 owner_hwm_d) (_h_owner_sinks_d : inFix61 owner_sinks_d) (_h_owner_frozen_d : inFix61 owner_frozen_d) (_h_iommu_ok_d : inFix61 iommu_ok_d) (_h_p_kind_v : inFix61 p_kind_v) (_h_c_kind_v : inFix61 c_kind_v) (_h_p_ops_v : inFix61 p_ops_v) (_h_c_ops_v : inFix61 c_ops_v) (_h_p_off_v : inFix61 p_off_v) (_h_p_len_v : inFix61 p_len_v) (_h_c_off_v : inFix61 c_off_v) (_h_c_len_v : inFix61 c_len_v) (_h_p_irqs_v : inFix61 p_irqs_v) (_h_c_irqs_v : inFix61 c_irqs_v) (_h_p_flags_v : inFix61 p_flags_v) (_h_c_flags_v : inFix61 c_flags_v) (_h_p_depth_v : inFix61 p_depth_v) (_h_c_depth_v : inFix61 c_depth_v) (_h_c_lease_v : inFix61 c_lease_v) (_h_target_untrusted_v : inFix61 target_untrusted_v) (_h_dom_slots_v : inFix61 dom_slots_v) :
    (os_dev_access_os_dev_lifecycle_ok_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined = true <->
      (cap_active = 1 /\ anc_alive = 1 /\ dev_quarantined = 0 /\ 1 <= cap_boot /\ cap_boot <= ACC_MAX_ID /\ cap_boot = live_boot /\
      1 <= cap_owner /\ cap_owner <= ACC_MAX_ID /\ cap_owner = caller_dom /\ 1 <= cap_gen /\ cap_gen <= ACC_MAX_ID /\ cap_gen = caller_gen /\
      1 <= cap_dev_ep /\ cap_dev_ep <= ACC_MAX_ID /\ cap_dev_ep = live_dev_ep /\ 1 <= cap_slot_ep /\ cap_slot_ep <= ACC_MAX_ID /\
      cap_slot_ep = live_slot_ep /\ 0 <= now_ms /\ now_ms <= ACC_MAX_ID /\ 0 <= lease_exp /\ lease_exp <= ACC_MAX_ID /\
      (lease_exp = 0 \/ (1 <= now_ms /\ now_ms <= lease_exp)))) /\
    (os_dev_access_os_dev_lifecycle_ok_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined = false ->
      os_dev_access_os_dev_mmio_map_ok_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind_m cap_ops_m req_perm_m win_off_m win_len_m map_off_m map_len_m msix_lo_m msix_hi_m = false /\
      os_dev_access_os_dev_irq_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind_i cap_ops_i cap_flags_i vec_idx_i irq_count_i is_msi_i ir_enabled_i cfi_blocked_i = false /\
      os_dev_access_os_dev_dma_map_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind_d cap_ops_d cap_flags_d iova_lo_d iova_hi_d iova_d len_d perm_d frame_kind_d frame_owner_d frame_holder_d owner_hwm_d owner_sinks_d owner_frozen_d iommu_ok_d = false /\
      os_dev_access_os_dev_derive_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined p_kind_v c_kind_v p_ops_v c_ops_v p_off_v p_len_v c_off_v c_len_v p_irqs_v c_irqs_v p_flags_v c_flags_v p_depth_v c_depth_v c_lease_v target_untrusted_v dom_slots_v = false) := by
  refine And.intro ?_ ?_
  . unfold ACC_MAX_ID
    simp only [os_dev_access_os_dev_lifecycle_ok_typed, os_dev_access_id_p_typed, os_dev_access_nat_p_typed, os_dev_access_lease_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_dev_ep, aFxWrap_of_inFix61 h_live_dev_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_lease_exp, aFxWrap_of_inFix61 h_dev_quarantined, wl_0, wl_1, wl_4503599627370495] -- S0
    constructor
    . intro h
      omega
    . intro h
      omega
  . intro hl
    simp only [os_dev_access_os_dev_mmio_map_ok_typed, os_dev_access_os_dev_irq_allowed_core_typed,
      os_dev_access_os_dev_dma_map_allowed_core_typed, os_dev_access_os_dev_derive_allowed_core_typed, hl]
    exact And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Root 1 is true iff 0 <= depth <= 8, hops below depth are 31 and hops at or past it are 0. -/
theorem H2_chain_alive_exact (depth : Int) (h0 : Int) (h1 : Int) (h2 : Int) (h3 : Int) (h4 : Int) (h5 : Int) (h6 : Int) (h7 : Int)
    (h_depth : inFix61 depth) (h_h0 : inFix61 h0) (h_h1 : inFix61 h1) (h_h2 : inFix61 h2) (h_h3 : inFix61 h3) (h_h4 : inFix61 h4) (h_h5 : inFix61 h5) (h_h6 : inFix61 h6) (h_h7 : inFix61 h7) :
    os_dev_access_os_dev_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true <->
      (0 <= depth /\ depth <= 8 /\
       (0 < depth -> h0 = 31) /\ (depth <= 0 -> h0 = 0) /\
       (1 < depth -> h1 = 31) /\ (depth <= 1 -> h1 = 0) /\
       (2 < depth -> h2 = 31) /\ (depth <= 2 -> h2 = 0) /\
       (3 < depth -> h3 = 31) /\ (depth <= 3 -> h3 = 0) /\
       (4 < depth -> h4 = 31) /\ (depth <= 4 -> h4 = 0) /\
       (5 < depth -> h5 = 31) /\ (depth <= 5 -> h5 = 0) /\
       (6 < depth -> h6 = 31) /\ (depth <= 6 -> h6 = 0) /\
       (7 < depth -> h7 = 31) /\ (depth <= 7 -> h7 = 0)) := by
  simp only [os_dev_access_os_dev_chain_alive_typed, os_dev_access_hop_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, aFxWrap_of_inFix61 h_depth, aFxWrap_of_inFix61 h_h0, aFxWrap_of_inFix61 h_h1, aFxWrap_of_inFix61 h_h2, aFxWrap_of_inFix61 h_h3, aFxWrap_of_inFix61 h_h4, aFxWrap_of_inFix61 h_h5, aFxWrap_of_inFix61 h_h6, aFxWrap_of_inFix61 h_h7, wl_0, wl_1, wl_2, wl_3, wl_4, wl_5, wl_6, wl_7, wl_8, wl_31] -- S0
  constructor
  . intro h
    omega
  . intro h
    omega

/-- Root 3 true implies lease 0, the window fits below ACC_MAX_ID, kind MMIO, permission within the cap, page alignment, the mapping inside the window and disjoint from the MSI-X pages. -/
theorem H3_mmio_map_confinement (cap_active : Int) (anc_alive : Int) (cap_boot : Int) (live_boot : Int) (cap_owner : Int) (caller_dom : Int) (cap_gen : Int) (caller_gen : Int) (cap_dev_ep : Int) (live_dev_ep : Int) (cap_slot_ep : Int) (live_slot_ep : Int) (now_ms : Int) (lease_exp : Int) (dev_quarantined : Int) (cap_kind : Int) (cap_ops : Int) (req_perm : Int) (win_off : Int) (win_len : Int) (map_off : Int) (map_len : Int) (msix_lo : Int) (msix_hi : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep) (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61 dev_quarantined) (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_req_perm : inFix61 req_perm) (h_win_off : inFix61 win_off) (h_win_len : inFix61 win_len) (h_map_off : inFix61 map_off) (h_map_len : inFix61 map_len) (h_msix_lo : inFix61 msix_lo) (h_msix_hi : inFix61 msix_hi) :
    os_dev_access_os_dev_mmio_map_ok_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops req_perm win_off win_len map_off map_len msix_lo msix_hi = true ->
      lease_exp = 0 /\ win_off + win_len <= ACC_MAX_ID /\ cap_kind = 0 /\ (req_perm = 1 \/ req_perm = 3) /\
      aFxAndInt cap_ops req_perm = req_perm /\ aFxAndInt win_off 4095 = 0 /\ aFxAndInt win_len 4095 = 0 /\
      aFxAndInt map_off 4095 = 0 /\ aFxAndInt map_len 4095 = 0 /\ win_off <= map_off /\
      map_off + map_len <= win_off + win_len /\
      (msix_lo = msix_hi \/ map_off + map_len <= msix_lo \/ msix_hi <= map_off) := by
  unfold ACC_MAX_ID
  intro h
  simp only [os_dev_access_os_dev_mmio_map_ok_typed, os_dev_access_id_p_typed, os_dev_access_nat_p_typed, os_dev_access_in_p_typed, os_dev_access_page_p_typed, os_dev_access_lease_ok_typed, os_dev_access_os_dev_lifecycle_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, aFxSubInt, aFxAddInt, dev_aFxWrap_idem, aFxWrap_aFxAndInt, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_dev_ep, aFxWrap_of_inFix61 h_live_dev_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_lease_exp, aFxWrap_of_inFix61 h_dev_quarantined, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_cap_ops, aFxWrap_of_inFix61 h_req_perm, aFxWrap_of_inFix61 h_win_off, aFxWrap_of_inFix61 h_win_len, aFxWrap_of_inFix61 h_map_off, aFxWrap_of_inFix61 h_map_len, aFxWrap_of_inFix61 h_msix_lo, aFxWrap_of_inFix61 h_msix_hi, wl_0, wl_1, wl_3, wl_63, wl_4096, wl_4503599627370495] at h -- S0
  have e1 : aFxWrap (4503599627370495 - win_len) = 4503599627370495 - win_len := by
    exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e2 : aFxWrap (map_off - win_off) = map_off - win_off := by
    exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e3 : aFxWrap (win_len - map_len) = win_len - map_len := by
    exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e4 : aFxWrap (map_off + map_len) = map_off + map_len := by
    exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  omega

/-- Root 4 true implies lease 0, a vector inside the grant, and remapping with compatibility format blocked for an MSI on an untrusted or REQUIRE-IR grant. -/
theorem H4_irq_remap_required (cap_active : Int) (anc_alive : Int) (cap_boot : Int) (live_boot : Int) (cap_owner : Int) (caller_dom : Int) (cap_gen : Int) (caller_gen : Int) (cap_dev_ep : Int) (live_dev_ep : Int) (cap_slot_ep : Int) (live_slot_ep : Int) (now_ms : Int) (lease_exp : Int) (dev_quarantined : Int) (cap_kind : Int) (cap_ops : Int) (cap_flags : Int) (vec_idx : Int) (irq_count : Int) (is_msi : Int) (ir_enabled : Int) (cfi_blocked : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep) (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61 dev_quarantined) (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_vec_idx : inFix61 vec_idx) (h_irq_count : inFix61 irq_count) (h_is_msi : inFix61 is_msi) (h_ir_enabled : inFix61 ir_enabled) (h_cfi_blocked : inFix61 cfi_blocked) :
    os_dev_access_os_dev_irq_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags vec_idx irq_count is_msi ir_enabled cfi_blocked = true ->
      lease_exp = 0 /\ 0 <= vec_idx /\ vec_idx < irq_count /\
      ((is_msi = 1 /\ Not (aFxAndInt cap_flags 20 = 0)) -> (ir_enabled = 1 /\ cfi_blocked = 1)) := by
  intro h
  simp only [os_dev_access_os_dev_irq_allowed_core_typed, os_dev_access_id_p_typed, os_dev_access_nat_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, os_dev_access_lease_ok_typed, os_dev_access_os_dev_lifecycle_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bit_or_iff, ge_iff_le, aFxWrap_aFxAndInt, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_dev_ep, aFxWrap_of_inFix61 h_live_dev_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_lease_exp, aFxWrap_of_inFix61 h_dev_quarantined, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_cap_ops, aFxWrap_of_inFix61 h_cap_flags, aFxWrap_of_inFix61 h_vec_idx, aFxWrap_of_inFix61 h_irq_count, aFxWrap_of_inFix61 h_is_msi, aFxWrap_of_inFix61 h_ir_enabled, aFxWrap_of_inFix61 h_cfi_blocked, wl_0, wl_1, wl_2, wl_8, wl_31, wl_63, wl_2048, wl_4503599627370495] at h -- S0
  omega

/-- Root 5 true implies lease 0, the caller holds the frame, kind 0 or 2, a page-aligned range of at least one page inside the IOVA window, permission within the cap, and an isolating IOMMU when required. -/
theorem H5_dma_frame_confinement (cap_active : Int) (anc_alive : Int) (cap_boot : Int) (live_boot : Int) (cap_owner : Int) (caller_dom : Int) (cap_gen : Int) (caller_gen : Int) (cap_dev_ep : Int) (live_dev_ep : Int) (cap_slot_ep : Int) (live_slot_ep : Int) (now_ms : Int) (lease_exp : Int) (dev_quarantined : Int) (cap_kind : Int) (cap_ops : Int) (cap_flags : Int) (iova_lo : Int) (iova_hi : Int) (iova : Int) (len : Int) (perm : Int) (frame_kind : Int) (frame_owner : Int) (frame_holder : Int) (owner_hwm : Int) (owner_sinks : Int) (owner_frozen : Int) (iommu_ok : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep) (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61 dev_quarantined) (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_iova_lo : inFix61 iova_lo) (h_iova_hi : inFix61 iova_hi) (h_iova : inFix61 iova) (h_len : inFix61 len) (h_perm : inFix61 perm) (h_frame_kind : inFix61 frame_kind) (h_frame_owner : inFix61 frame_owner) (h_frame_holder : inFix61 frame_holder) (h_owner_hwm : inFix61 owner_hwm) (h_owner_sinks : inFix61 owner_sinks) (h_owner_frozen : inFix61 owner_frozen) (h_iommu_ok : inFix61 iommu_ok) :
    os_dev_access_os_dev_dma_map_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = true ->
      lease_exp = 0 /\ frame_holder = caller_dom /\ (frame_kind = 0 \/ frame_kind = 2) /\ 4096 <= len /\
      aFxAndInt iova 4095 = 0 /\ aFxAndInt len 4095 = 0 /\ iova_lo <= iova /\ iova + len <= iova_hi /\
      aFxAndInt cap_ops perm = perm /\ (aFxAndInt cap_flags 4 = 4 -> iommu_ok = 1) := by
  intro h
  simp only [os_dev_access_os_dev_dma_map_allowed_core_typed, os_dev_access_id_p_typed, os_dev_access_nat_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, os_dev_access_page_p_typed, os_dev_access_lease_ok_typed, os_dev_access_dma_frame_ok_typed, os_dev_access_os_dev_lifecycle_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bit_or_iff, ge_iff_le, aFxSubInt, dev_aFxWrap_idem, aFxWrap_aFxAndInt, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_dev_ep, aFxWrap_of_inFix61 h_live_dev_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_lease_exp, aFxWrap_of_inFix61 h_dev_quarantined, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_cap_ops, aFxWrap_of_inFix61 h_cap_flags, aFxWrap_of_inFix61 h_iova_lo, aFxWrap_of_inFix61 h_iova_hi, aFxWrap_of_inFix61 h_iova, aFxWrap_of_inFix61 h_len, aFxWrap_of_inFix61 h_perm, aFxWrap_of_inFix61 h_frame_kind, aFxWrap_of_inFix61 h_frame_owner, aFxWrap_of_inFix61 h_frame_holder, aFxWrap_of_inFix61 h_owner_hwm, aFxWrap_of_inFix61 h_owner_sinks, aFxWrap_of_inFix61 h_owner_frozen, aFxWrap_of_inFix61 h_iommu_ok, wl_0, wl_1, wl_2, wl_3, wl_4, wl_31, wl_63, wl_4096, wl_4503599627370495] at h -- S0
  have e1 : aFxWrap (iova_hi - iova) = iova_hi - iova := by
    exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  omega

/-- Root 5 true implies frame kind 1 is never mapped, a kind-0 frame is the caller's own unfrozen low-class frame, and a kind-2 frame is kernel-owned. -/
theorem H6_dma_provenance (cap_active : Int) (anc_alive : Int) (cap_boot : Int) (live_boot : Int) (cap_owner : Int) (caller_dom : Int) (cap_gen : Int) (caller_gen : Int) (cap_dev_ep : Int) (live_dev_ep : Int) (cap_slot_ep : Int) (live_slot_ep : Int) (now_ms : Int) (lease_exp : Int) (dev_quarantined : Int) (cap_kind : Int) (cap_ops : Int) (cap_flags : Int) (iova_lo : Int) (iova_hi : Int) (iova : Int) (len : Int) (perm : Int) (frame_kind : Int) (frame_owner : Int) (frame_holder : Int) (owner_hwm : Int) (owner_sinks : Int) (owner_frozen : Int) (iommu_ok : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep) (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61 dev_quarantined) (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_iova_lo : inFix61 iova_lo) (h_iova_hi : inFix61 iova_hi) (h_iova : inFix61 iova) (h_len : inFix61 len) (h_perm : inFix61 perm) (h_frame_kind : inFix61 frame_kind) (h_frame_owner : inFix61 frame_owner) (h_frame_holder : inFix61 frame_holder) (h_owner_hwm : inFix61 owner_hwm) (h_owner_sinks : inFix61 owner_sinks) (h_owner_frozen : inFix61 owner_frozen) (h_iommu_ok : inFix61 iommu_ok) :
    os_dev_access_os_dev_dma_map_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined cap_kind cap_ops cap_flags iova_lo iova_hi iova len perm frame_kind frame_owner frame_holder owner_hwm owner_sinks owner_frozen iommu_ok = true ->
      Not (frame_kind = 1) /\
      (frame_kind = 0 -> frame_owner = caller_dom /\ owner_hwm <= 1 /\ owner_sinks = 63 /\ owner_frozen = 0) /\
      (frame_kind = 2 -> frame_owner = 1) := by
  intro h
  simp only [os_dev_access_os_dev_dma_map_allowed_core_typed, os_dev_access_id_p_typed, os_dev_access_nat_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, os_dev_access_page_p_typed, os_dev_access_lease_ok_typed, os_dev_access_dma_frame_ok_typed, os_dev_access_os_dev_lifecycle_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bit_or_iff, ge_iff_le, aFxSubInt, dev_aFxWrap_idem, aFxWrap_aFxAndInt, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_dev_ep, aFxWrap_of_inFix61 h_live_dev_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_lease_exp, aFxWrap_of_inFix61 h_dev_quarantined, aFxWrap_of_inFix61 h_cap_kind, aFxWrap_of_inFix61 h_cap_ops, aFxWrap_of_inFix61 h_cap_flags, aFxWrap_of_inFix61 h_iova_lo, aFxWrap_of_inFix61 h_iova_hi, aFxWrap_of_inFix61 h_iova, aFxWrap_of_inFix61 h_len, aFxWrap_of_inFix61 h_perm, aFxWrap_of_inFix61 h_frame_kind, aFxWrap_of_inFix61 h_frame_owner, aFxWrap_of_inFix61 h_frame_holder, aFxWrap_of_inFix61 h_owner_hwm, aFxWrap_of_inFix61 h_owner_sinks, aFxWrap_of_inFix61 h_owner_frozen, aFxWrap_of_inFix61 h_iommu_ok, wl_0, wl_1, wl_2, wl_3, wl_4, wl_31, wl_63, wl_4096, wl_4503599627370495] at h -- S0
  omega

/-- Root 6 true implies a durable parent and child of the same derivable kind with no lease, op, window and vector narrowing, sticky flags, untrusted confinement, depth + 1 <= 8 and a slot below the quota. -/
theorem H7_dev_derive_monotonic (cap_active : Int) (anc_alive : Int) (cap_boot : Int) (live_boot : Int) (cap_owner : Int) (caller_dom : Int) (cap_gen : Int) (caller_gen : Int) (cap_dev_ep : Int) (live_dev_ep : Int) (cap_slot_ep : Int) (live_slot_ep : Int) (now_ms : Int) (lease_exp : Int) (dev_quarantined : Int) (p_kind : Int) (c_kind : Int) (p_ops : Int) (c_ops : Int) (p_off : Int) (p_len : Int) (c_off : Int) (c_len : Int) (p_irqs : Int) (c_irqs : Int) (p_flags : Int) (c_flags : Int) (p_depth : Int) (c_depth : Int) (c_lease : Int) (target_untrusted : Int) (dom_slots : Int)
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_dev_ep : inFix61 cap_dev_ep) (h_live_dev_ep : inFix61 live_dev_ep) (h_cap_slot_ep : inFix61 cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep) (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_dev_quarantined : inFix61 dev_quarantined) (h_p_kind : inFix61 p_kind) (h_c_kind : inFix61 c_kind) (h_p_ops : inFix61 p_ops) (h_c_ops : inFix61 c_ops) (h_p_off : inFix61 p_off) (h_p_len : inFix61 p_len) (h_c_off : inFix61 c_off) (h_c_len : inFix61 c_len) (h_p_irqs : inFix61 p_irqs) (h_c_irqs : inFix61 c_irqs) (h_p_flags : inFix61 p_flags) (h_c_flags : inFix61 c_flags) (h_p_depth : inFix61 p_depth) (h_c_depth : inFix61 c_depth) (h_c_lease : inFix61 c_lease) (h_target_untrusted : inFix61 target_untrusted) (h_dom_slots : inFix61 dom_slots) :
    os_dev_access_os_dev_derive_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_dev_ep live_dev_ep cap_slot_ep live_slot_ep now_ms lease_exp dev_quarantined p_kind c_kind p_ops c_ops p_off p_len c_off c_len p_irqs c_irqs p_flags c_flags p_depth c_depth c_lease target_untrusted dom_slots = true ->
      aFxAndInt p_flags 1 = 0 /\ aFxAndInt c_flags 1 = 0 /\ (p_kind = 0 \/ p_kind = 2 \/ p_kind = 3) /\ c_kind = p_kind /\
      lease_exp = 0 /\ c_lease = 0 /\ aFxAndInt c_ops p_ops = c_ops /\ p_off <= c_off /\ c_off + c_len <= p_off + p_len /\
      0 <= c_irqs /\ c_irqs <= p_irqs /\ aFxAndInt c_flags (aFxAndInt p_flags 30) = aFxAndInt p_flags 30 /\
      (target_untrusted = 1 -> aFxAndInt c_flags 12 = 12 /\ aFxAndInt c_ops 48 = 0 /\
        (c_kind = 2 -> aFxAndInt c_flags 16 = 16)) /\
      c_depth = p_depth + 1 /\ c_depth <= 8 /\ dom_slots < 128 := by
  intro h
  simp only [os_dev_access_os_dev_derive_allowed_core_typed, os_dev_access_id_p_typed, os_dev_access_nat_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, os_dev_access_lease_ok_typed, os_dev_access_derive_shape_ok_typed, os_dev_access_derive_bounds_ok_typed, os_dev_access_os_dev_lifecycle_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, bit_or_iff, ge_iff_le, aFxSubInt, aFxAddInt, dev_aFxWrap_idem, aFxWrap_aFxAndInt, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_anc_alive, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_dev_ep, aFxWrap_of_inFix61 h_live_dev_ep, aFxWrap_of_inFix61 h_cap_slot_ep, aFxWrap_of_inFix61 h_live_slot_ep, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_lease_exp, aFxWrap_of_inFix61 h_dev_quarantined, aFxWrap_of_inFix61 h_p_kind, aFxWrap_of_inFix61 h_c_kind, aFxWrap_of_inFix61 h_p_ops, aFxWrap_of_inFix61 h_c_ops, aFxWrap_of_inFix61 h_p_off, aFxWrap_of_inFix61 h_p_len, aFxWrap_of_inFix61 h_c_off, aFxWrap_of_inFix61 h_c_len, aFxWrap_of_inFix61 h_p_irqs, aFxWrap_of_inFix61 h_c_irqs, aFxWrap_of_inFix61 h_p_flags, aFxWrap_of_inFix61 h_c_flags, aFxWrap_of_inFix61 h_p_depth, aFxWrap_of_inFix61 h_c_depth, aFxWrap_of_inFix61 h_c_lease, aFxWrap_of_inFix61 h_target_untrusted, aFxWrap_of_inFix61 h_dom_slots, wl_0, wl_1, wl_2, wl_3, wl_7, wl_12, wl_16, wl_31, wl_63, wl_127, wl_2048, wl_4503599627370495] at h -- S0
  have e1 : aFxWrap (c_off - p_off) = c_off - p_off := by
    exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e2 : aFxWrap (p_len - aFxWrap (c_off - p_off)) = p_len - (c_off - p_off) := by
    rw [e1]
    exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e3 : aFxWrap (p_depth + 1) = p_depth + 1 := by
    exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  omega

/-- Root 7 true implies cap_lo <= lba, lba + count <= cap_hi <= ns_lbas and 1 <= count <= 65536. -/
theorem H8_blk_range_confinement (cap_lo : Int) (cap_hi : Int) (lba : Int) (count : Int) (ns_lbas : Int)
    (h_cap_lo : inFix61 cap_lo) (h_cap_hi : inFix61 cap_hi) (h_lba : inFix61 lba) (h_count : inFix61 count) (h_ns_lbas : inFix61 ns_lbas) :
    os_dev_access_os_dev_blk_range_ok_typed cap_lo cap_hi lba count ns_lbas = true ->
      cap_lo <= lba /\ lba + count <= cap_hi /\ cap_hi <= ns_lbas /\ 1 <= count /\ count <= 65536 := by
  intro h
  simp only [os_dev_access_os_dev_blk_range_ok_typed, os_dev_access_nat_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, aFxSubInt, dev_aFxWrap_idem, aFxWrap_of_inFix61 h_cap_lo, aFxWrap_of_inFix61 h_cap_hi, aFxWrap_of_inFix61 h_lba, aFxWrap_of_inFix61 h_count, aFxWrap_of_inFix61 h_ns_lbas, wl_0, wl_1, wl_65536, wl_4503599627370495] at h -- S0
  have e1 : aFxWrap (cap_hi - lba) = cap_hi - lba := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  omega

/-- Root 8 true implies a live cap held by the target domain in the live boot, a healthy authorized device (or the desktop lock-bootstrap keyboard exception), and routing to the router, shell or focus domain. -/
theorem H9_input_trusted_path (dev_authorized : Int) (dev_quarantined : Int) (dev_epoch_ok : Int) (event_sak : Int) (desktop : Int) (target_dom : Int) (router_dom : Int) (focus_dom : Int) (shell_dom : Int) (cap_active : Int) (cap_owner : Int) (cap_gen : Int) (target_gen : Int) (cap_boot : Int) (live_boot : Int) (lock_bootstrap : Int) (dev_is_kbd : Int)
    (h_dev_authorized : inFix61 dev_authorized) (h_dev_quarantined : inFix61 dev_quarantined) (h_dev_epoch_ok : inFix61 dev_epoch_ok) (h_event_sak : inFix61 event_sak) (h_desktop : inFix61 desktop) (h_target_dom : inFix61 target_dom) (h_router_dom : inFix61 router_dom) (h_focus_dom : inFix61 focus_dom) (h_shell_dom : inFix61 shell_dom) (h_cap_active : inFix61 cap_active) (h_cap_owner : inFix61 cap_owner) (h_cap_gen : inFix61 cap_gen) (h_target_gen : inFix61 target_gen) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_lock_bootstrap : inFix61 lock_bootstrap) (h_dev_is_kbd : inFix61 dev_is_kbd) :
    os_dev_access_os_dev_input_route_ok_typed dev_authorized dev_quarantined dev_epoch_ok event_sak desktop target_dom router_dom focus_dom shell_dom cap_active cap_owner cap_gen target_gen cap_boot live_boot lock_bootstrap dev_is_kbd = true ->
      cap_active = 1 /\ cap_owner = target_dom /\ cap_gen = target_gen /\ 1 <= cap_gen /\ cap_boot = live_boot /\ 1 <= cap_boot /\
      dev_quarantined = 0 /\ dev_epoch_ok = 1 /\
      (dev_authorized = 1 \/ (desktop = 1 /\ lock_bootstrap = 1 /\ dev_is_kbd = 1 /\ event_sak = 0)) /\
      (desktop = 1 -> target_dom = router_dom) /\
      (desktop = 0 -> (event_sak = 1 -> target_dom = shell_dom) /\ (event_sak = 0 -> target_dom = focus_dom)) := by
  simp only [os_dev_access_os_dev_input_route_ok_typed, os_dev_access_id_p_typed, os_dev_access_bit_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.ite_eq_true_distrib, bit_or_iff, ge_iff_le, aFxWrap_of_inFix61 h_dev_authorized, aFxWrap_of_inFix61 h_dev_quarantined, aFxWrap_of_inFix61 h_dev_epoch_ok, aFxWrap_of_inFix61 h_event_sak, aFxWrap_of_inFix61 h_desktop, aFxWrap_of_inFix61 h_target_dom, aFxWrap_of_inFix61 h_router_dom, aFxWrap_of_inFix61 h_focus_dom, aFxWrap_of_inFix61 h_shell_dom, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_target_gen, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_lock_bootstrap, aFxWrap_of_inFix61 h_dev_is_kbd, wl_0, wl_1, wl_4503599627370495] -- S0
  repeat' split
  all_goals (intro _; omega)

/-- Root 9 true implies no quality downgrade, quorum for AUTH, an upper bound at or above the floor, and a non-empty merged interval at equal quality. -/
theorem H10_time_no_downgrade (cur_q : Int) (cur_lo : Int) (cur_hi : Int) (floor : Int) (src_q : Int) (s_lo : Int) (s_hi : Int) (quorum_ok : Int)
    (h_cur_q : inFix61 cur_q) (h_cur_lo : inFix61 cur_lo) (h_cur_hi : inFix61 cur_hi) (h_floor : inFix61 floor) (h_src_q : inFix61 src_q) (h_s_lo : inFix61 s_lo) (h_s_hi : inFix61 s_hi) (h_quorum_ok : inFix61 quorum_ok) :
    os_dev_access_os_time_sample_ok_typed cur_q cur_lo cur_hi floor src_q s_lo s_hi quorum_ok = true ->
      cur_q <= src_q /\ (src_q = 3 -> quorum_ok = 1) /\ floor <= s_hi /\
      (src_q = cur_q -> cur_lo <= cur_hi /\ cur_lo <= s_hi /\ s_lo <= cur_hi /\ s_lo <= s_hi /\ floor <= cur_hi /\ floor <= s_hi) := by
  intro h
  simp only [os_dev_access_os_time_sample_ok_typed, os_dev_access_nat_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, os_dev_access_time_cur_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Bool.ite_eq_true_distrib, ite_true_left, bit_or_iff, ge_iff_le, gt_iff_lt, aFxWrap_of_inFix61 h_cur_q, aFxWrap_of_inFix61 h_cur_lo, aFxWrap_of_inFix61 h_cur_hi, aFxWrap_of_inFix61 h_floor, aFxWrap_of_inFix61 h_src_q, aFxWrap_of_inFix61 h_s_lo, aFxWrap_of_inFix61 h_s_hi, aFxWrap_of_inFix61 h_quorum_ok, wl_0, wl_1, wl_3, wl_4503599627370495, aFxWrap_max2 (max2_inFix61 h_cur_lo h_s_lo) h_floor, aFxWrap_min2 h_cur_hi h_s_hi] at h -- S0
  have m1 := max2_spec h_cur_lo h_s_lo
  have m2 := max2_spec (max2_inFix61 h_cur_lo h_s_lo) h_floor
  have n1 := min2_spec h_cur_hi h_s_hi
  omega

/-- Root 9 true implies Roots 10 and 11 give a non-negative interval at or above the floor, inside the current interval at equal quality. -/
theorem H11_time_merge_sound (cur_q : Int) (cur_lo : Int) (cur_hi : Int) (floor : Int) (src_q : Int) (s_lo : Int) (s_hi : Int) (quorum_ok : Int)
    (h_cur_q : inFix61 cur_q) (h_cur_lo : inFix61 cur_lo) (h_cur_hi : inFix61 cur_hi) (h_floor : inFix61 floor) (h_src_q : inFix61 src_q) (h_s_lo : inFix61 s_lo) (h_s_hi : inFix61 s_hi) (h_quorum_ok : inFix61 quorum_ok) :
    os_dev_access_os_time_sample_ok_typed cur_q cur_lo cur_hi floor src_q s_lo s_hi quorum_ok = true ->
      0 <= os_dev_access_os_time_merge_lo_typed cur_q cur_lo src_q s_lo floor /\
      os_dev_access_os_time_merge_lo_typed cur_q cur_lo src_q s_lo floor <= os_dev_access_os_time_merge_hi_typed cur_q cur_hi src_q s_hi /\
      floor <= os_dev_access_os_time_merge_lo_typed cur_q cur_lo src_q s_lo floor /\
      (src_q = cur_q -> cur_lo <= os_dev_access_os_time_merge_lo_typed cur_q cur_lo src_q s_lo floor /\
        os_dev_access_os_time_merge_hi_typed cur_q cur_hi src_q s_hi <= cur_hi) := by
  intro h
  simp only [os_dev_access_os_time_sample_ok_typed, os_dev_access_nat_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, os_dev_access_time_cur_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Bool.ite_eq_true_distrib, ite_true_left, bit_or_iff, ge_iff_le, gt_iff_lt, aFxWrap_of_inFix61 h_cur_q, aFxWrap_of_inFix61 h_cur_lo, aFxWrap_of_inFix61 h_cur_hi, aFxWrap_of_inFix61 h_floor, aFxWrap_of_inFix61 h_src_q, aFxWrap_of_inFix61 h_s_lo, aFxWrap_of_inFix61 h_s_hi, aFxWrap_of_inFix61 h_quorum_ok, wl_0, wl_1, wl_3, wl_4503599627370495, aFxWrap_max2 (max2_inFix61 h_cur_lo h_s_lo) h_floor, aFxWrap_min2 h_cur_hi h_s_hi] at h -- S0
  have m1 := max2_spec h_cur_lo h_s_lo
  have m2 := max2_spec (max2_inFix61 h_cur_lo h_s_lo) h_floor
  have n1 := min2_spec h_cur_hi h_s_hi
  have m3 := max2_spec h_s_lo h_floor
  simp only [os_dev_access_os_time_merge_lo_typed, os_dev_access_os_time_merge_hi_typed, os_dev_access_nat_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_and, ge_iff_le, gt_iff_lt, aFxWrap_of_inFix61 h_cur_q, aFxWrap_of_inFix61 h_cur_lo, aFxWrap_of_inFix61 h_cur_hi, aFxWrap_of_inFix61 h_floor, aFxWrap_of_inFix61 h_src_q, aFxWrap_of_inFix61 h_s_lo, aFxWrap_of_inFix61 h_s_hi, wl_0, wl_1, wl_3, wl_4503599627370495] -- S1
  repeat' split
  all_goals omega

/-- The drift allowance is the exact ceiling ceil(e * p / 10^6) on Root 12/13 inputs. -/
theorem drift_eq {e p : Int} (he0 : 0 <= e) (he1 : e <= 4398046511104) (hp0 : 0 <= p) (hp1 : p <= 1000) :
    os_dev_access_drift_ms_typed e p = (e * p + 999999) / 1000000 := by
  have hep0 : 0 <= e * p := Int.mul_nonneg he0 hp0
  have hep1 : e * p <= e * 1000 := Int.mul_le_mul_of_nonneg_left hp1 he0
  have w_e : aFxWrap e = e := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have w_p : aFxWrap p = p := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have w_ep : aFxWrap (e * p) = e * p := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have w_s : aFxWrap (e * p + 999999) = e * p + 999999 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have hq0 : 0 <= (e * p + 999999) / 1000000 := Int.ediv_nonneg (by omega) (by decide)
  have hq1 : (e * p + 999999) / 1000000 <= e * p + 999999 := Int.ediv_le_self _ (by omega)
  have w_q : aFxWrap ((e * p + 999999) / 1000000) = (e * p + 999999) / 1000000 :=
    aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have hf : Int.fdiv (e * p + 999999) 1000000 = (e * p + 999999) / 1000000 :=
    Int.fdiv_eq_ediv_of_nonneg _ (by decide)
  simp only [os_dev_access_drift_ms_typed, aFxDivInt, aFxAddInt, aFxMulInt, w_e, w_p, w_ep, wl_999999, wl_1000000,
    w_s, hf, w_q]
  rfl

/-- Root 12 equals its specification: max(lo + elapsed - drift, floor) on valid inputs below ACC_MAX_ID, else -1. -/
theorem lo_at_spec (lo e p floor : Int) (h_lo : inFix61 lo) (h_e : inFix61 e) (h_p : inFix61 p)
    (h_floor : inFix61 floor) :
    os_dev_access_os_time_lo_at_typed lo e p floor =
      (if (0 <= lo /\ lo <= 4503599627370495 /\ 0 <= e /\ e <= 4398046511104 /\ 0 <= p /\ p <= 1000 /\
           0 <= floor /\ floor <= 4503599627370495) then
         (if 4503599627370495 < lo + e - (e * p + 999999) / 1000000 then -1
          else (if floor <= lo + e - (e * p + 999999) / 1000000 then lo + e - (e * p + 999999) / 1000000
                else floor))
       else -1) := by
  have hd : (0 <= e /\ e <= 4398046511104 /\ 0 <= p /\ p <= 1000) ->
      os_dev_access_drift_ms_typed e p = (e * p + 999999) / 1000000 :=
    fun hb => drift_eq (by omega) (by omega) (by omega) (by omega)
  have hm : (0 <= e /\ 0 <= p /\ p <= 1000) -> 0 <= e * p /\ e * p <= e * 1000 :=
    fun hb => And.intro (Int.mul_nonneg (by omega) (by omega)) (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
  have w1 : (0 <= lo /\ lo <= 4503599627370495 /\ 0 <= e /\ e <= 4398046511104) -> aFxWrap (lo + e) = lo + e :=
    fun hb => aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have w3 : (0 <= lo /\ lo <= 4503599627370495 /\ 0 <= e /\ e <= 4398046511104 /\ 0 <= p /\ p <= 1000) ->
      aFxWrap (aFxWrap (lo + e) - aFxWrap (os_dev_access_drift_ms_typed e p)) =
        lo + e - (e * p + 999999) / 1000000 :=
    fun hb => by
      have hq : 0 <= e * p /\ e * p <= e * 1000 := hm (by omega)
      rw [w1 (by omega), hd (by omega)]
      have hq0 : 0 <= (e * p + 999999) / 1000000 := Int.ediv_nonneg (by omega) (by decide)
      have hq1 : (e * p + 999999) / 1000000 <= e * p + 999999 := Int.ediv_le_self _ (by omega)
      rw [aFxWrap_of_inFix61 (n := (e * p + 999999) / 1000000) (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have mx := max2_spec (aFxWrap_inFix61 (aFxWrap (lo + e) - aFxWrap (os_dev_access_drift_ms_typed e p))) h_floor
  simp only [os_dev_access_os_time_lo_at_typed, os_dev_access_widen_ok_typed, os_dev_access_nat_p_typed,
    os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, aFxSubInt,
    aFxAddInt, dev_aFxWrap_idem, aFxWrap_of_inFix61 h_lo, aFxWrap_of_inFix61 h_e, aFxWrap_of_inFix61 h_p,
    aFxWrap_of_inFix61 h_floor, wl_0, wl_1000, wl_4398046511104, wl_4503599627370495, gt_iff_lt]
  repeat' split
  all_goals omega

/-- Root 13 equals its specification: hi + elapsed + drift on valid inputs below ACC_MAX_ID, else -1. -/
theorem hi_at_spec (hi e p : Int) (h_hi : inFix61 hi) (h_e : inFix61 e) (h_p : inFix61 p) :
    os_dev_access_os_time_hi_at_typed hi e p =
      (if (0 <= hi /\ hi <= 4503599627370495 /\ 0 <= e /\ e <= 4398046511104 /\ 0 <= p /\ p <= 1000) then
         (if 4503599627370495 < hi + e + (e * p + 999999) / 1000000 then -1
          else hi + e + (e * p + 999999) / 1000000)
       else -1) := by
  have hd : (0 <= e /\ e <= 4398046511104 /\ 0 <= p /\ p <= 1000) ->
      os_dev_access_drift_ms_typed e p = (e * p + 999999) / 1000000 :=
    fun hb => drift_eq (by omega) (by omega) (by omega) (by omega)
  have hm : (0 <= e /\ 0 <= p /\ p <= 1000) -> 0 <= e * p /\ e * p <= e * 1000 :=
    fun hb => And.intro (Int.mul_nonneg (by omega) (by omega)) (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
  have w1 : (0 <= hi /\ hi <= 4503599627370495 /\ 0 <= e /\ e <= 4398046511104) -> aFxWrap (hi + e) = hi + e :=
    fun hb => aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have w3 : (0 <= hi /\ hi <= 4503599627370495 /\ 0 <= e /\ e <= 4398046511104 /\ 0 <= p /\ p <= 1000) ->
      aFxWrap (aFxWrap (hi + e) + aFxWrap (os_dev_access_drift_ms_typed e p)) =
        hi + e + (e * p + 999999) / 1000000 :=
    fun hb => by
      have hq : 0 <= e * p /\ e * p <= e * 1000 := hm (by omega)
      rw [w1 (by omega), hd (by omega)]
      have hq0 : 0 <= (e * p + 999999) / 1000000 := Int.ediv_nonneg (by omega) (by decide)
      have hq1 : (e * p + 999999) / 1000000 <= e * p + 999999 := Int.ediv_le_self _ (by omega)
      rw [aFxWrap_of_inFix61 (n := (e * p + 999999) / 1000000) (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [os_dev_access_os_time_hi_at_typed, os_dev_access_widen_ok_typed, os_dev_access_nat_p_typed,
    os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, aFxAddInt,
    dev_aFxWrap_idem, aFxWrap_of_inFix61 h_hi, aFxWrap_of_inFix61 h_e, aFxWrap_of_inFix61 h_p, wl_0, wl_1000,
    wl_4398046511104, wl_4503599627370495, gt_iff_lt]
  repeat' split
  all_goals omega

/-- Every non-negative Root 12 result is >= floor; for e1 <= e2 with both Root 12 results non-negative, the first
    is <= the second; when Roots 12 and 13 are both non-negative, lo <= hi and floor <= hi, then Root 12 <= Root 13. -/
theorem H12_time_widen_sound (lo hi elapsed_ms e1 e2 drift_ppm floor : Int) (h_lo : inFix61 lo)
    (h_hi : inFix61 hi) (h_elapsed_ms : inFix61 elapsed_ms) (h_e1 : inFix61 e1) (h_e2 : inFix61 e2)
    (h_drift_ppm : inFix61 drift_ppm) (h_floor : inFix61 floor) :
    (0 <= os_dev_access_os_time_lo_at_typed lo elapsed_ms drift_ppm floor ->
      floor <= os_dev_access_os_time_lo_at_typed lo elapsed_ms drift_ppm floor) /\
    (e1 <= e2 -> 0 <= os_dev_access_os_time_lo_at_typed lo e1 drift_ppm floor ->
      0 <= os_dev_access_os_time_lo_at_typed lo e2 drift_ppm floor ->
      os_dev_access_os_time_lo_at_typed lo e1 drift_ppm floor <= os_dev_access_os_time_lo_at_typed lo e2 drift_ppm floor) /\
    (0 <= os_dev_access_os_time_lo_at_typed lo elapsed_ms drift_ppm floor ->
      0 <= os_dev_access_os_time_hi_at_typed hi elapsed_ms drift_ppm -> lo <= hi -> floor <= hi ->
      os_dev_access_os_time_lo_at_typed lo elapsed_ms drift_ppm floor <= os_dev_access_os_time_hi_at_typed hi elapsed_ms drift_ppm) := by
  rw [lo_at_spec lo elapsed_ms drift_ppm floor h_lo h_elapsed_ms h_drift_ppm h_floor,
    lo_at_spec lo e1 drift_ppm floor h_lo h_e1 h_drift_ppm h_floor,
    lo_at_spec lo e2 drift_ppm floor h_lo h_e2 h_drift_ppm h_floor,
    hi_at_spec hi elapsed_ms drift_ppm h_hi h_elapsed_ms h_drift_ppm]
  have hsub : e2 * drift_ppm - e1 * drift_ppm = (e2 - e1) * drift_ppm := (Int.sub_mul e2 e1 drift_ppm).symm
  have hmono : (e1 <= e2 /\ 0 <= drift_ppm /\ drift_ppm <= 1000) ->
      (e2 - e1) * drift_ppm <= (e2 - e1) * 1000 :=
    fun hb => Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hm0 : (0 <= elapsed_ms /\ 0 <= drift_ppm) -> 0 <= elapsed_ms * drift_ppm :=
    fun hb => Int.mul_nonneg (by omega) (by omega)
  have hm1 : (0 <= e1 /\ 0 <= drift_ppm) -> 0 <= e1 * drift_ppm :=
    fun hb => Int.mul_nonneg (by omega) (by omega)
  repeat' split
  all_goals omega


/-- Root 14 true implies q >= min_q >= 2 and a certificate valid over the whole interval. -/
theorem H13_cert_conservative (q : Int) (now_lo : Int) (now_hi : Int) (not_before : Int) (not_after : Int) (min_q : Int)
    (h_q : inFix61 q) (h_now_lo : inFix61 now_lo) (h_now_hi : inFix61 now_hi) (h_not_before : inFix61 not_before) (h_not_after : inFix61 not_after) (h_min_q : inFix61 min_q) :
    os_dev_access_os_time_cert_ok_typed q now_lo now_hi not_before not_after min_q = true ->
      min_q <= q /\ 2 <= min_q /\ not_before <= now_lo /\ now_hi <= not_after := by
  intro h
  simp only [os_dev_access_os_time_cert_ok_typed, os_dev_access_nat_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, aFxWrap_of_inFix61 h_q, aFxWrap_of_inFix61 h_now_lo, aFxWrap_of_inFix61 h_now_hi, aFxWrap_of_inFix61 h_not_before, aFxWrap_of_inFix61 h_not_after, aFxWrap_of_inFix61 h_min_q, wl_0, wl_2, wl_3, wl_4503599627370495] at h -- S0
  omega

/-- Root 15 equals its specification: -1 on invalid input or when same = 1 and count + 1 >= cutoff, 1 when same = 0, else count + 1. -/
theorem H14_rct_exact (count : Int) (same : Int) (cutoff : Int)
    (h_count : inFix61 count) (h_same : inFix61 same) (h_cutoff : inFix61 cutoff) :
    os_dev_access_os_rng_rct_next_typed count same cutoff =
      (if (2 <= cutoff /\ cutoff <= 65535 /\ 1 <= count /\ count < cutoff /\ (same = 0 \/ same = 1)) then
        (if same = 0 then 1 else (if count + 1 >= cutoff then -1 else count + 1))
      else -1) := by
  have e : (1 <= count /\ count <= 65535) -> aFxWrap (count + 1) = count + 1 :=
    fun hb => aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [os_dev_access_os_rng_rct_next_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_and, Bool.or_eq_false_iff, bit_or_iff, ge_iff_le, aFxAddInt, dev_aFxWrap_idem, aFxWrap_of_inFix61 h_count, aFxWrap_of_inFix61 h_same, aFxWrap_of_inFix61 h_cutoff, wl_0, wl_1, wl_2, wl_65535] -- S0
  repeat' split
  all_goals omega

/-- Root 16 equals its specification, with failure (count + match >= cutoff) checked before the window reset (pos + 1 = window). -/
theorem H15_apt_exact (count : Int) (pos : Int) (mtch : Int) (window : Int) (cutoff : Int)
    (h_count : inFix61 count) (h_pos : inFix61 pos) (h_mtch : inFix61 mtch) (h_window : inFix61 window) (h_cutoff : inFix61 cutoff) :
    os_dev_access_os_rng_apt_next_typed count pos mtch window cutoff =
      (if (2 <= window /\ window <= 4096 /\ 2 <= cutoff /\ cutoff <= window /\ 1 <= pos /\ pos < window /\
           1 <= count /\ count <= pos /\ count < cutoff /\ (mtch = 0 \/ mtch = 1)) then
        (if count + mtch >= cutoff then -1 else (if pos + 1 = window then 0 else count + mtch + 65536 * (pos + 1)))
      else -1) := by
  have e1 : (1 <= count /\ count <= 4096 /\ 0 <= mtch /\ mtch <= 1 /\ 1 <= pos /\ pos <= 4096) -> aFxWrap (count + mtch) = count + mtch :=
    fun hb => by
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e2 : (1 <= count /\ count <= 4096 /\ 0 <= mtch /\ mtch <= 1 /\ 1 <= pos /\ pos <= 4096) -> aFxWrap (pos + 1) = pos + 1 :=
    fun hb => by
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e3 : (1 <= count /\ count <= 4096 /\ 0 <= mtch /\ mtch <= 1 /\ 1 <= pos /\ pos <= 4096) -> aFxWrap (65536 * aFxWrap (pos + 1)) = 65536 * (pos + 1) :=
    fun hb => by
      rw [e2 hb]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e4 : (1 <= count /\ count <= 4096 /\ 0 <= mtch /\ mtch <= 1 /\ 1 <= pos /\ pos <= 4096) -> aFxWrap (aFxWrap (count + mtch) + aFxWrap (65536 * aFxWrap (pos + 1))) = count + mtch + 65536 * (pos + 1) :=
    fun hb => by
      rw [e1 hb, e3 hb]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [os_dev_access_os_rng_apt_next_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_and, Bool.or_eq_false_iff, bit_or_iff, ge_iff_le, aFxAddInt, aFxMulInt, dev_aFxWrap_idem, aFxWrap_of_inFix61 h_count, aFxWrap_of_inFix61 h_pos, aFxWrap_of_inFix61 h_mtch, aFxWrap_of_inFix61 h_window, aFxWrap_of_inFix61 h_cutoff, wl_0, wl_1, wl_2, wl_4096, wl_65536] -- S0
  repeat' split
  all_goals omega

/-- Root 17 true implies at least 256 seeded bits from healthy sources, below the reseed limit, in the live boot and restore generation, not quarantined. -/
theorem H16_rng_release_gate (seed_bits : Int) (credited_healthy : Int) (reseed_ctr : Int) (reseed_max : Int) (drbg_boot : Int) (live_boot : Int) (gen_match : Int) (quarantined : Int)
    (h_seed_bits : inFix61 seed_bits) (h_credited_healthy : inFix61 credited_healthy) (h_reseed_ctr : inFix61 reseed_ctr) (h_reseed_max : inFix61 reseed_max) (h_drbg_boot : inFix61 drbg_boot) (h_live_boot : inFix61 live_boot) (h_gen_match : inFix61 gen_match) (h_quarantined : inFix61 quarantined) :
    os_dev_access_os_rng_release_ok_typed seed_bits credited_healthy reseed_ctr reseed_max drbg_boot live_boot gen_match quarantined = true ->
      256 <= seed_bits /\ credited_healthy = 1 /\ 0 <= reseed_ctr /\ reseed_ctr < reseed_max /\
      drbg_boot = live_boot /\ gen_match = 1 /\ quarantined = 0 := by
  intro h
  simp only [os_dev_access_os_rng_release_ok_typed, os_dev_access_id_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, aFxWrap_of_inFix61 h_seed_bits, aFxWrap_of_inFix61 h_credited_healthy, aFxWrap_of_inFix61 h_reseed_ctr, aFxWrap_of_inFix61 h_reseed_max, aFxWrap_of_inFix61 h_drbg_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_gen_match, aFxWrap_of_inFix61 h_quarantined, wl_0, wl_1, wl_256, wl_281474976710656, wl_4503599627370495] at h -- S0
  omega

/-- Root 18 is true iff its inputs are valid and now_ms - last_hb_ms <= period_ms + grace_ms. -/
theorem H17_wdt_alive_exact (now_ms : Int) (last_hb_ms : Int) (period_ms : Int) (grace_ms : Int)
    (h_now_ms : inFix61 now_ms) (h_last_hb_ms : inFix61 last_hb_ms) (h_period_ms : inFix61 period_ms) (h_grace_ms : inFix61 grace_ms) :
    os_dev_access_os_wdt_client_alive_typed now_ms last_hb_ms period_ms grace_ms = true <->
      (0 <= now_ms /\ now_ms <= ACC_MAX_ID /\ 0 <= last_hb_ms /\ last_hb_ms <= ACC_MAX_ID /\ last_hb_ms <= now_ms /\
       1 <= period_ms /\ period_ms <= 86400000 /\ 0 <= grace_ms /\ grace_ms <= 86400000 /\
       now_ms - last_hb_ms <= period_ms + grace_ms) := by
  unfold ACC_MAX_ID
  have e1 : (0 <= last_hb_ms /\ last_hb_ms <= now_ms /\ now_ms <= 4503599627370495) -> aFxWrap (now_ms - last_hb_ms) = now_ms - last_hb_ms :=
    fun hb => by
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e2 : (0 <= period_ms /\ period_ms <= 86400000 /\ 0 <= grace_ms /\ grace_ms <= 86400000) -> aFxWrap (period_ms + grace_ms) = period_ms + grace_ms :=
    fun hb => by
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [os_dev_access_os_wdt_client_alive_typed, os_dev_access_nat_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, aFxSubInt, aFxAddInt, dev_aFxWrap_idem, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_last_hb_ms, aFxWrap_of_inFix61 h_period_ms, aFxWrap_of_inFix61 h_grace_ms, wl_0, wl_1, wl_86400000, wl_4503599627370495] -- S0
  constructor
  . intro h
    omega
  . intro h
    omega

/-- Root 19 true implies every critical client alive, the tick advancing, no transition pending, not quarantined, trial progress in a trial boot and powerd alive otherwise. -/
theorem H18_wdt_no_zombie_pet (crit_total : Int) (crit_alive : Int) (tick_advanced : Int) (powerd_alive : Int) (transition_pending : Int) (quarantined : Int) (trial_pending : Int) (trial_progress : Int)
    (h_crit_total : inFix61 crit_total) (h_crit_alive : inFix61 crit_alive) (h_tick_advanced : inFix61 tick_advanced) (h_powerd_alive : inFix61 powerd_alive) (h_transition_pending : inFix61 transition_pending) (h_quarantined : inFix61 quarantined) (h_trial_pending : inFix61 trial_pending) (h_trial_progress : inFix61 trial_progress) :
    os_dev_access_os_wdt_pet_ok_typed crit_total crit_alive tick_advanced powerd_alive transition_pending quarantined trial_pending trial_progress = true ->
      crit_alive = crit_total /\ tick_advanced = 1 /\ transition_pending = 0 /\ quarantined = 0 /\
      (trial_pending = 1 -> trial_progress = 1) /\ (trial_pending = 0 -> powerd_alive = 1) := by
  simp only [os_dev_access_os_wdt_pet_ok_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.ite_eq_true_distrib, bit_or_iff, ge_iff_le, aFxWrap_of_inFix61 h_crit_total, aFxWrap_of_inFix61 h_crit_alive, aFxWrap_of_inFix61 h_tick_advanced, aFxWrap_of_inFix61 h_powerd_alive, aFxWrap_of_inFix61 h_transition_pending, aFxWrap_of_inFix61 h_quarantined, aFxWrap_of_inFix61 h_trial_pending, aFxWrap_of_inFix61 h_trial_progress, wl_0, wl_1, wl_4096] -- S0
  repeat' split
  all_goals (intro _; omega)

/-- Root 20 true implies a live cap of the caller in the live boot, a granted REBOOT or POWEROFF kind, no transition pending, and a bound ONESHOT when the manifest requires one. -/
theorem H19_power_admit (cap_active : Int) (cap_owner : Int) (caller_dom : Int) (cap_gen : Int) (caller_gen : Int) (cap_boot : Int) (live_boot : Int) (kind : Int) (kind_mask : Int) (oneshot_required : Int) (cap_oneshot : Int) (binding_ok : Int) (transition_pending : Int)
    (h_cap_active : inFix61 cap_active) (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_kind : inFix61 kind) (h_kind_mask : inFix61 kind_mask) (h_oneshot_required : inFix61 oneshot_required) (h_cap_oneshot : inFix61 cap_oneshot) (h_binding_ok : inFix61 binding_ok) (h_transition_pending : inFix61 transition_pending) :
    os_dev_access_os_power_admit_ok_typed cap_active cap_owner caller_dom cap_gen caller_gen cap_boot live_boot kind kind_mask oneshot_required cap_oneshot binding_ok transition_pending = true ->
      cap_active = 1 /\ cap_owner = caller_dom /\ 1 <= cap_owner /\ cap_gen = caller_gen /\ 1 <= cap_gen /\
      cap_boot = live_boot /\ 1 <= cap_boot /\ (kind = 1 \/ kind = 2) /\ aFxAndInt kind_mask kind = kind /\
      transition_pending = 0 /\ (oneshot_required = 1 -> cap_oneshot = 1 /\ binding_ok = 1) := by
  intro h
  simp only [os_dev_access_os_power_admit_ok_typed, os_dev_access_id_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bit_or_iff, ge_iff_le, aFxWrap_aFxAndInt, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_cap_owner, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_kind_mask, aFxWrap_of_inFix61 h_oneshot_required, aFxWrap_of_inFix61 h_cap_oneshot, aFxWrap_of_inFix61 h_binding_ok, aFxWrap_of_inFix61 h_transition_pending, wl_0, wl_1, wl_2, wl_3, wl_4503599627370495] at h -- S0
  omega

/-- Root 21 true implies all three quiesce flags, or the kernel's forced path after its deadline. -/
theorem H20_power_commit (kind : Int) (fs_quiesced : Int) (devs_quiesced : Int) (net_quiesced : Int) (force : Int) (caller_dom : Int) (deadline_passed : Int)
    (h_kind : inFix61 kind) (h_fs_quiesced : inFix61 fs_quiesced) (h_devs_quiesced : inFix61 devs_quiesced) (h_net_quiesced : inFix61 net_quiesced) (h_force : inFix61 force) (h_caller_dom : inFix61 caller_dom) (h_deadline_passed : inFix61 deadline_passed) :
    os_dev_access_os_power_commit_ok_typed kind fs_quiesced devs_quiesced net_quiesced force caller_dom deadline_passed = true ->
      (fs_quiesced = 1 /\ devs_quiesced = 1 /\ net_quiesced = 1) \/
      (force = 1 /\ caller_dom = 1 /\ deadline_passed = 1) := by
  intro h
  simp only [os_dev_access_os_power_commit_ok_typed, os_dev_access_id_p_typed, os_dev_access_bit_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bit_or_iff, ge_iff_le, aFxWrap_of_inFix61 h_kind, aFxWrap_of_inFix61 h_fs_quiesced, aFxWrap_of_inFix61 h_devs_quiesced, aFxWrap_of_inFix61 h_net_quiesced, aFxWrap_of_inFix61 h_force, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_deadline_passed, wl_0, wl_1, wl_2, wl_4503599627370495] at h -- S0
  omega

/-- Root 22 true implies a well-formed geometry, a range inside the partition and outside the write-protected range, program-unit alignment and single-page containment for program/invalidate commands, erase-block alignment and exact length for erase commands, program and invalidate preconditions, and no mutation during power failure, quarantine or read-only operation. -/
theorem H21_flash_discipline (op : Int) (off : Int) (len : Int) (erase_blk : Int) (prog_unit : Int) (ppage : Int) (part_size : Int) (part_off : Int) (wp_lo : Int) (wp_hi : Int) (blank_cert : Int) (reprog_ok : Int) (erase_no_rev : Int) (in_erase : Int) (power_fail : Int) (quarantined : Int) (read_only : Int)
    (h_op : inFix61 op) (h_off : inFix61 off) (h_len : inFix61 len) (h_erase_blk : inFix61 erase_blk) (h_prog_unit : inFix61 prog_unit) (h_ppage : inFix61 ppage) (h_part_size : inFix61 part_size) (h_part_off : inFix61 part_off) (h_wp_lo : inFix61 wp_lo) (h_wp_hi : inFix61 wp_hi) (h_blank_cert : inFix61 blank_cert) (h_reprog_ok : inFix61 reprog_ok) (h_erase_no_rev : inFix61 erase_no_rev) (h_in_erase : inFix61 in_erase) (h_power_fail : inFix61 power_fail) (h_quarantined : inFix61 quarantined) (h_read_only : inFix61 read_only) :
    os_dev_access_os_flash_op_ok_typed op off len erase_blk prog_unit ppage part_size part_off wp_lo wp_hi blank_cert reprog_ok erase_no_rev in_erase power_fail quarantined read_only = true ->
      prog_unit <= ppage /\ ppage <= erase_blk /\ 0 <= off /\ 1 <= len /\ off + len <= part_size /\
      (wp_lo = wp_hi \/ part_off + off + len <= wp_lo \/ wp_hi <= part_off + off) /\
      ((op = 2 \/ op = 4) -> off % prog_unit = 0 /\ len % prog_unit = 0 /\ off % ppage + len <= ppage) /\
      (op = 2 -> blank_cert = 1 /\ in_erase = 0) /\
      (op = 3 -> off % erase_blk = 0 /\ len = erase_blk) /\
      (op = 4 -> in_erase = 1 /\ reprog_ok = 1 /\ erase_no_rev = 1) /\
      (Not (op = 1) -> power_fail = 0 /\ quarantined = 0 /\ read_only = 0) := by
  intro h
  simp only [os_dev_access_os_flash_op_ok_typed, os_dev_access_nat_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, os_dev_access_pow2_p_typed, os_dev_access_flash_geom_ok_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.ite_eq_true_distrib, bit_or_iff, ge_iff_le, aFxSubInt, aFxAddInt, dev_aFxWrap_idem, aFxWrap_aFxAndInt, aFxWrap_of_inFix61 h_op, aFxWrap_of_inFix61 h_off, aFxWrap_of_inFix61 h_len, aFxWrap_of_inFix61 h_erase_blk, aFxWrap_of_inFix61 h_prog_unit, aFxWrap_of_inFix61 h_ppage, aFxWrap_of_inFix61 h_part_size, aFxWrap_of_inFix61 h_part_off, aFxWrap_of_inFix61 h_wp_lo, aFxWrap_of_inFix61 h_wp_hi, aFxWrap_of_inFix61 h_blank_cert, aFxWrap_of_inFix61 h_reprog_ok, aFxWrap_of_inFix61 h_erase_no_rev, aFxWrap_of_inFix61 h_in_erase, aFxWrap_of_inFix61 h_power_fail, aFxWrap_of_inFix61 h_quarantined, aFxWrap_of_inFix61 h_read_only, wl_0, wl_1, wl_2, wl_3, wl_4, wl_4096, wl_4503599627370495] at h -- S0
  have h_op1 := h.1.1
  have h_op4 := h.1.2
  have hg := h.2.1
  have h_eb_lo := hg.1.1
  have h_eb_pow := hg.1.2
  have h_pu_lo := hg.2.2.1.1
  have h_pu_pow := hg.2.2.1.2
  have h_pp_lo := hg.2.2.2.1.1
  have h_pp_pow := hg.2.2.2.1.2
  have h_pu_pp := hg.2.2.2.2.1
  have h_pp_eb := hg.2.2.2.2.2.1
  have h_ps_lo := hg.2.2.2.2.2.2.1.1
  have h_ps_hi := hg.2.2.2.2.2.2.1.2
  have h_po_lo := hg.2.2.2.2.2.2.2.2.1.1
  have h_po_hi := hg.2.2.2.2.2.2.2.2.1.2
  have h_len1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_off0 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_len_ps := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_off_end := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_wp := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h_body := h.2.2.2.2.2.2.2.2.2
  have h_ps_sub : aFxWrap (part_size - len) = part_size - len := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  rw [h_ps_sub] at h_off_end
  have h_po_off : aFxWrap (part_off + off) = part_off + off := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have h_po_off_len : aFxWrap (part_off + off + len) = part_off + off + len := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have h_pp_m1 : aFxWrap (ppage - 1) = ppage - 1 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have h_pu_m1 : aFxWrap (prog_unit - 1) = prog_unit - 1 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have h_eb_m1 : aFxWrap (erase_blk - 1) = erase_blk - 1 := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  rw [h_po_off, h_po_off_len] at h_wp
  rw [h_pp_m1] at h_pp_pow h_body
  rw [h_pu_m1] at h_pu_pow h_body
  rw [h_eb_m1] at h_eb_pow h_body
  have h_mod_pp : aFxAndInt off (ppage - 1) = off % ppage :=
    mask_eq_mod h_off0 (by omega) h_pp_lo (by omega) h_pp_pow
  have h_mod_pu_off : aFxAndInt off (prog_unit - 1) = off % prog_unit :=
    mask_eq_mod h_off0 (by omega) h_pu_lo (by omega) h_pu_pow
  have h_mod_pu_len : aFxAndInt len (prog_unit - 1) = len % prog_unit :=
    mask_eq_mod (by omega) (by omega) h_pu_lo (by omega) h_pu_pow
  have h_mod_eb_off : aFxAndInt off (erase_blk - 1) = off % erase_blk :=
    mask_eq_mod h_off0 (by omega) h_eb_lo (by omega) h_eb_pow
  have h_and_pp_b := aFxAndInt_bounds (a := off) (b := ppage - 1) h_off0 (by omega) (by omega) (by omega)
  have h_pp_add : aFxWrap (aFxAndInt off (ppage - 1) + len) = aFxAndInt off (ppage - 1) + len :=
    aFxWrap_of_inFix61 (by unfold inFix61; omega)
  rw [h_pp_add, h_mod_pp, h_mod_pu_off, h_mod_pu_len, h_mod_eb_off] at h_body
  refine And.intro h_pu_pp (And.intro h_pp_eb (And.intro h_off0 (And.intro h_len1 (And.intro (by omega) (And.intro (by omega) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
  . intro hop
    rcases h_body with h1 | hmut
    . omega
    . have hcmd := hmut.2
      split at hcmd
      . omega
      . split at hcmd <;> omega
  . intro hop
    rcases h_body with h1 | hmut
    . omega
    . have hcmd := hmut.2
      split at hcmd <;> omega
  . intro hop
    rcases h_body with h1 | hmut
    . omega
    . have hcmd := hmut.2
      split at hcmd
      . omega
      . exact hcmd
  . intro hop
    rcases h_body with h1 | hmut
    . omega
    . have hcmd := hmut.2
      split at hcmd
      . omega
      . split at hcmd <;> omega
  . intro hop
    rcases h_body with h1 | hmut
    . omega
    . omega

/-- Root 23 returns -1 exactly for invalid inputs; for valid inputs it is exactly 0 if all_ok = 1, else 1 if nothing started, nothing may be durable and nothing was delivered untrusted, else 3 if ecc_uncorr = 1, else 2. -/
theorem H22_outcome_classification (op : Int) (any_started : Int) (all_ok : Int) (jrec_maybe_durable : Int) (delivered_untrusted : Int) (ecc_uncorr : Int) (timed_out : Int)
    (h_op : inFix61 op) (h_any_started : inFix61 any_started) (h_all_ok : inFix61 all_ok) (h_jrec_maybe_durable : inFix61 jrec_maybe_durable) (h_delivered_untrusted : inFix61 delivered_untrusted) (h_ecc_uncorr : inFix61 ecc_uncorr) (h_timed_out : inFix61 timed_out) :
    os_dev_access_os_flash_outcome_typed op any_started all_ok jrec_maybe_durable delivered_untrusted ecc_uncorr timed_out =
      (if (1 <= op /\ op <= 4 /\ (any_started = 0 \/ any_started = 1) /\ (all_ok = 0 \/ all_ok = 1) /\
           (jrec_maybe_durable = 0 \/ jrec_maybe_durable = 1) /\ (delivered_untrusted = 0 \/ delivered_untrusted = 1) /\
           (ecc_uncorr = 0 \/ ecc_uncorr = 1) /\ (timed_out = 0 \/ timed_out = 1) /\
           (all_ok = 0 \/ (any_started = 1 /\ timed_out = 0 /\ ecc_uncorr = 0)) /\
           (ecc_uncorr = 0 \/ (op = 1 /\ any_started = 1))) then
        (if all_ok = 1 then 0 else
          (if (any_started = 0 /\ jrec_maybe_durable = 0 /\ delivered_untrusted = 0) then 1 else
            (if ecc_uncorr = 1 then 3 else 2)))
      else -1) := by
  simp only [os_dev_access_os_flash_outcome_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, bit_or_iff, ge_iff_le, aFxWrap_of_inFix61 h_op, aFxWrap_of_inFix61 h_any_started, aFxWrap_of_inFix61 h_all_ok, aFxWrap_of_inFix61 h_jrec_maybe_durable, aFxWrap_of_inFix61 h_delivered_untrusted, aFxWrap_of_inFix61 h_ecc_uncorr, aFxWrap_of_inFix61 h_timed_out, wl_0, wl_1, wl_4] -- S0
  repeat' split
  all_goals omega

/-- Root 24 true implies an erased ECC-clean read of a FRESH or OPEN block at or past its certified-from unit. -/
theorem H23_blank_cert_conservative (reads_erased : Int) (ecc_clean : Int) (blk_state : Int) (unit_idx : Int) (cert_from : Int) (units_per_blk : Int)
    (h_reads_erased : inFix61 reads_erased) (h_ecc_clean : inFix61 ecc_clean) (h_blk_state : inFix61 blk_state) (h_unit_idx : inFix61 unit_idx) (h_cert_from : inFix61 cert_from) (h_units_per_blk : inFix61 units_per_blk) :
    os_dev_access_os_ej_blank_cert_typed reads_erased ecc_clean blk_state unit_idx cert_from units_per_blk = true ->
      reads_erased = 1 /\ ecc_clean = 1 /\ (blk_state = 0 \/ blk_state = 1) /\ (blk_state = 0 -> cert_from = 0) /\
      (blk_state = 1 -> 1 <= cert_from) /\ cert_from <= unit_idx /\ unit_idx < units_per_blk := by
  simp only [os_dev_access_os_ej_blank_cert_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, Bool.ite_eq_true_distrib, bit_or_iff, ge_iff_le, aFxWrap_of_inFix61 h_reads_erased, aFxWrap_of_inFix61 h_ecc_clean, aFxWrap_of_inFix61 h_blk_state, aFxWrap_of_inFix61 h_unit_idx, aFxWrap_of_inFix61 h_cert_from, aFxWrap_of_inFix61 h_units_per_blk, wl_0, wl_1, wl_32768] -- S0
  repeat' split
  all_goals (intro _; omega)

/-- Root 25: the replay step of one record for one logical block (INTENT, DONE, PROG, BAD), with every non-negative result well-formed and every other record kind rejected. -/
theorem H24_journal_step (blk_state : Int) (cert_from : Int) (units_per_blk : Int) (rec_kind : Int) (rec_a : Int) (rec_b : Int)
    (h_blk_state : inFix61 blk_state) (h_cert_from : inFix61 cert_from) (h_units_per_blk : inFix61 units_per_blk) (h_rec_kind : inFix61 rec_kind) (h_rec_a : inFix61 rec_a) (h_rec_b : inFix61 rec_b) :
    (0 <= os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b -> 1 <= units_per_blk /\ units_per_blk <= 32768) /\
    (rec_kind = 5 -> 0 <= os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b ->
      os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b = 1 + 4 * rec_b /\ blk_state <= 1 /\ cert_from <= rec_a /\ rec_a < rec_b /\ rec_b <= units_per_blk) /\
    (rec_kind = 4 -> 0 <= os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b -> blk_state = 2 /\ os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b = 0) /\
    ((0 <= blk_state /\ blk_state <= 3 /\ 1 <= units_per_blk /\ units_per_blk <= 32768 /\ 0 <= cert_from /\
        cert_from <= units_per_blk /\ (blk_state = 0 -> cert_from = 0) /\ (blk_state = 1 -> 1 <= cert_from) /\
        (2 <= blk_state -> cert_from = units_per_blk)) -> rec_kind = 3 -> rec_a = 0 -> rec_b = 0 -> os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b = 2 + 4 * units_per_blk) /\
    ((0 <= blk_state /\ blk_state <= 3 /\ 1 <= units_per_blk /\ units_per_blk <= 32768 /\ 0 <= cert_from /\
        cert_from <= units_per_blk /\ (blk_state = 0 -> cert_from = 0) /\ (blk_state = 1 -> 1 <= cert_from) /\
        (2 <= blk_state -> cert_from = units_per_blk)) -> rec_kind = 6 -> rec_a = 0 -> rec_b = 0 ->
      (blk_state = 2 -> os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b = 2 + 4 * units_per_blk) /\ (Not (blk_state = 2) -> os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b = 3 + 4 * units_per_blk)) /\
    (0 <= os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b -> blk_state = 1 -> 1 <= cert_from) /\
    (Not (rec_kind = 3) -> Not (rec_kind = 4) -> Not (rec_kind = 5) -> Not (rec_kind = 6) -> os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b = -1) /\
    (rec_kind = 5 -> rec_a < cert_from -> os_dev_access_os_ej_cert_next_typed blk_state cert_from units_per_blk rec_kind rec_a rec_b = -1) := by
  have e1 : (1 <= units_per_blk /\ units_per_blk <= 32768) -> aFxWrap (4 * units_per_blk) = 4 * units_per_blk :=
    fun hb => by
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e2 : (1 <= units_per_blk /\ units_per_blk <= 32768) -> aFxWrap (2 + aFxWrap (4 * units_per_blk)) = 2 + 4 * units_per_blk /\
      aFxWrap (3 + aFxWrap (4 * units_per_blk)) = 3 + 4 * units_per_blk /\
      aFxWrap (aFxWrap 2 + aFxWrap (4 * units_per_blk)) = 2 + 4 * units_per_blk /\
      aFxWrap (aFxWrap 3 + aFxWrap (4 * units_per_blk)) = 3 + 4 * units_per_blk :=
    fun hb => by
      rw [wl_2, wl_3, e1 hb]
      exact And.intro (aFxWrap_of_inFix61 (by unfold inFix61; omega)) (And.intro (aFxWrap_of_inFix61 (by unfold inFix61; omega))
        (And.intro (aFxWrap_of_inFix61 (by unfold inFix61; omega)) (aFxWrap_of_inFix61 (by unfold inFix61; omega))))
  have e3 : (0 <= rec_b /\ rec_b <= 32768) -> aFxWrap (4 * rec_b) = 4 * rec_b :=
    fun hb => by
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have e4 : (0 <= rec_b /\ rec_b <= 32768) -> aFxWrap (1 + aFxWrap (4 * rec_b)) = 1 + 4 * rec_b :=
    fun hb => by
      rw [e3 hb]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
  simp only [os_dev_access_os_ej_cert_next_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_and, Bool.or_eq_false_iff, ge_iff_le, aFxAddInt, aFxMulInt, dev_aFxWrap_idem, aFxWrap_of_inFix61 h_blk_state, aFxWrap_of_inFix61 h_cert_from, aFxWrap_of_inFix61 h_units_per_blk, aFxWrap_of_inFix61 h_rec_kind, aFxWrap_of_inFix61 h_rec_a, aFxWrap_of_inFix61 h_rec_b, wl_0, wl_1, wl_2, wl_3, wl_4, wl_5, wl_6, wl_32768, wl_4294967295] -- S0
  repeat' split
  all_goals omega

/-- Root 26 is true iff 1 <= capacity <= 65535 and 0 <= cur <= value <= capacity. -/
theorem H25_otp_monotone (cur : Int) (value : Int) (capacity : Int)
    (h_cur : inFix61 cur) (h_value : inFix61 value) (h_capacity : inFix61 capacity) :
    os_dev_access_os_otp_advance_ok_typed cur value capacity = true <->
      (1 <= capacity /\ capacity <= 65535 /\ 0 <= cur /\ cur <= value /\ value <= capacity) := by
  simp only [os_dev_access_os_otp_advance_ok_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, aFxWrap_of_inFix61 h_cur, aFxWrap_of_inFix61 h_value, aFxWrap_of_inFix61 h_capacity, wl_0, wl_1, wl_65535] -- S0
  constructor
  . intro h
    omega
  . intro h
    omega

/-- Root 27 true implies a live channel, a capture permit naming this sensor, session, boot and power cycle that is unexpired, and a guaranteed privacy indicator. -/
theorem H26_sensor_indicator (channel_alive : Int) (led_class : Int) (led_readback : Int) (ui_indicator : Int) (permit_boot : Int) (live_boot : Int) (permit_sensor : Int) (sensor : Int) (permit_sess : Int) (sess : Int) (permit_power_epoch : Int) (live_power_epoch : Int) (now_ms : Int) (permit_expires_ms : Int)
    (h_channel_alive : inFix61 channel_alive) (h_led_class : inFix61 led_class) (h_led_readback : inFix61 led_readback) (h_ui_indicator : inFix61 ui_indicator) (h_permit_boot : inFix61 permit_boot) (h_live_boot : inFix61 live_boot) (h_permit_sensor : inFix61 permit_sensor) (h_sensor : inFix61 sensor) (h_permit_sess : inFix61 permit_sess) (h_sess : inFix61 sess) (h_permit_power_epoch : inFix61 permit_power_epoch) (h_live_power_epoch : inFix61 live_power_epoch) (h_now_ms : inFix61 now_ms) (h_permit_expires_ms : inFix61 permit_expires_ms) :
    os_dev_access_os_sensor_on_ok_typed channel_alive led_class led_readback ui_indicator permit_boot live_boot permit_sensor sensor permit_sess sess permit_power_epoch live_power_epoch now_ms permit_expires_ms = true ->
      channel_alive = 1 /\ permit_boot = live_boot /\ permit_sensor = sensor /\ permit_sess = sess /\
      permit_power_epoch = live_power_epoch /\ now_ms < permit_expires_ms /\
      (led_class = 1 -> led_readback = 1) /\ (led_class = 0 -> ui_indicator = 1) := by
  simp only [os_dev_access_os_sensor_on_ok_typed, os_dev_access_id_p_typed, os_dev_access_nat_p_typed, os_dev_access_bit_p_typed, os_dev_access_in_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.ite_eq_true_distrib, ite_true_left, bit_or_iff, ge_iff_le, aFxWrap_of_inFix61 h_channel_alive, aFxWrap_of_inFix61 h_led_class, aFxWrap_of_inFix61 h_led_readback, aFxWrap_of_inFix61 h_ui_indicator, aFxWrap_of_inFix61 h_permit_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_permit_sensor, aFxWrap_of_inFix61 h_sensor, aFxWrap_of_inFix61 h_permit_sess, aFxWrap_of_inFix61 h_sess, aFxWrap_of_inFix61 h_permit_power_epoch, aFxWrap_of_inFix61 h_live_power_epoch, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_permit_expires_ms, wl_0, wl_1, wl_2, wl_4503599627370495] -- S0
  repeat' split
  all_goals (intro _; omega)

/-- Root 28 true implies a live unexpired ONESHOT cap held by the caller, bound to its arguments, from the live minter in the live display epoch, burned by the live consumer under the lock. -/
theorem H27_consent_bound (cap_active : Int) (cap_holder : Int) (caller_dom : Int) (cap_gen : Int) (caller_gen : Int) (cap_boot : Int) (live_boot : Int) (cap_oneshot : Int) (binding_ok : Int) (minter_gen : Int) (live_minter_gen : Int) (consent_epoch : Int) (live_consent_epoch : Int) (consumer_gen : Int) (live_consumer_gen : Int) (lock_ok : Int) (now_ms : Int) (expires_ms : Int)
    (h_cap_active : inFix61 cap_active) (h_cap_holder : inFix61 cap_holder) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen) (h_caller_gen : inFix61 caller_gen) (h_cap_boot : inFix61 cap_boot) (h_live_boot : inFix61 live_boot) (h_cap_oneshot : inFix61 cap_oneshot) (h_binding_ok : inFix61 binding_ok) (h_minter_gen : inFix61 minter_gen) (h_live_minter_gen : inFix61 live_minter_gen) (h_consent_epoch : inFix61 consent_epoch) (h_live_consent_epoch : inFix61 live_consent_epoch) (h_consumer_gen : inFix61 consumer_gen) (h_live_consumer_gen : inFix61 live_consumer_gen) (h_lock_ok : inFix61 lock_ok) (h_now_ms : inFix61 now_ms) (h_expires_ms : inFix61 expires_ms) :
    os_dev_access_os_consent_ok_typed cap_active cap_holder caller_dom cap_gen caller_gen cap_boot live_boot cap_oneshot binding_ok minter_gen live_minter_gen consent_epoch live_consent_epoch consumer_gen live_consumer_gen lock_ok now_ms expires_ms = true ->
      cap_active = 1 /\ cap_holder = caller_dom /\ cap_gen = caller_gen /\ cap_boot = live_boot /\ cap_oneshot = 1 /\
      binding_ok = 1 /\ minter_gen = live_minter_gen /\ consent_epoch = live_consent_epoch /\
      consumer_gen = live_consumer_gen /\ lock_ok = 1 /\ now_ms < expires_ms := by
  intro h
  simp only [os_dev_access_os_consent_ok_typed, os_dev_access_id_p_typed, os_dev_access_nat_p_typed, dite_eq_ite, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, aFxWrap_of_inFix61 h_cap_active, aFxWrap_of_inFix61 h_cap_holder, aFxWrap_of_inFix61 h_caller_dom, aFxWrap_of_inFix61 h_cap_gen, aFxWrap_of_inFix61 h_caller_gen, aFxWrap_of_inFix61 h_cap_boot, aFxWrap_of_inFix61 h_live_boot, aFxWrap_of_inFix61 h_cap_oneshot, aFxWrap_of_inFix61 h_binding_ok, aFxWrap_of_inFix61 h_minter_gen, aFxWrap_of_inFix61 h_live_minter_gen, aFxWrap_of_inFix61 h_consent_epoch, aFxWrap_of_inFix61 h_live_consent_epoch, aFxWrap_of_inFix61 h_consumer_gen, aFxWrap_of_inFix61 h_live_consumer_gen, aFxWrap_of_inFix61 h_lock_ok, aFxWrap_of_inFix61 h_now_ms, aFxWrap_of_inFix61 h_expires_ms, wl_0, wl_1, wl_4503599627370495] at h -- S0
  omega

end OsDevAccessSafety

#print axioms OsDevAccessSafety.aFxWrap_of_inFix61
#print axioms OsDevAccessSafety.aFxWrap_inFix61
#print axioms OsDevAccessSafety.dev_aFxWrap_idem
#print axioms OsDevAccessSafety.aFxAndInt_inFix61
#print axioms OsDevAccessSafety.aFxWrap_aFxAndInt
#print axioms OsDevAccessSafety.aFxAndInt_small_eq
#print axioms OsDevAccessSafety.aFxAndInt_bounds
#print axioms OsDevAccessSafety.bit_or_iff
#print axioms OsDevAccessSafety.mask_eq_mod
#print axioms OsDevAccessSafety.max2_spec
#print axioms OsDevAccessSafety.min2_spec
#print axioms OsDevAccessSafety.max2_inFix61
#print axioms OsDevAccessSafety.min2_inFix61
#print axioms OsDevAccessSafety.aFxWrap_max2
#print axioms OsDevAccessSafety.aFxWrap_min2
#print axioms OsDevAccessSafety.wl_m1
#print axioms OsDevAccessSafety.wl_0
#print axioms OsDevAccessSafety.wl_1
#print axioms OsDevAccessSafety.wl_2
#print axioms OsDevAccessSafety.wl_3
#print axioms OsDevAccessSafety.wl_4
#print axioms OsDevAccessSafety.wl_5
#print axioms OsDevAccessSafety.wl_6
#print axioms OsDevAccessSafety.wl_7
#print axioms OsDevAccessSafety.wl_8
#print axioms OsDevAccessSafety.wl_12
#print axioms OsDevAccessSafety.wl_16
#print axioms OsDevAccessSafety.wl_20
#print axioms OsDevAccessSafety.wl_30
#print axioms OsDevAccessSafety.wl_31
#print axioms OsDevAccessSafety.wl_48
#print axioms OsDevAccessSafety.wl_63
#print axioms OsDevAccessSafety.wl_127
#print axioms OsDevAccessSafety.wl_256
#print axioms OsDevAccessSafety.wl_1000
#print axioms OsDevAccessSafety.wl_2048
#print axioms OsDevAccessSafety.wl_4095
#print axioms OsDevAccessSafety.wl_4096
#print axioms OsDevAccessSafety.wl_32768
#print axioms OsDevAccessSafety.wl_65535
#print axioms OsDevAccessSafety.wl_65536
#print axioms OsDevAccessSafety.wl_999999
#print axioms OsDevAccessSafety.wl_1000000
#print axioms OsDevAccessSafety.wl_86400000
#print axioms OsDevAccessSafety.wl_4294967295
#print axioms OsDevAccessSafety.wl_4398046511104
#print axioms OsDevAccessSafety.wl_281474976710656
#print axioms OsDevAccessSafety.wl_4503599627370495
#print axioms OsDevAccessSafety.H1_dev_lifecycle_deny
#print axioms OsDevAccessSafety.H2_chain_alive_exact
#print axioms OsDevAccessSafety.H3_mmio_map_confinement
#print axioms OsDevAccessSafety.H4_irq_remap_required
#print axioms OsDevAccessSafety.H5_dma_frame_confinement
#print axioms OsDevAccessSafety.H6_dma_provenance
#print axioms OsDevAccessSafety.H7_dev_derive_monotonic
#print axioms OsDevAccessSafety.H8_blk_range_confinement
#print axioms OsDevAccessSafety.H9_input_trusted_path
#print axioms OsDevAccessSafety.H10_time_no_downgrade
#print axioms OsDevAccessSafety.H11_time_merge_sound
#print axioms OsDevAccessSafety.drift_eq
#print axioms OsDevAccessSafety.lo_at_spec
#print axioms OsDevAccessSafety.hi_at_spec
#print axioms OsDevAccessSafety.H12_time_widen_sound
#print axioms OsDevAccessSafety.H13_cert_conservative
#print axioms OsDevAccessSafety.H14_rct_exact
#print axioms OsDevAccessSafety.H15_apt_exact
#print axioms OsDevAccessSafety.H16_rng_release_gate
#print axioms OsDevAccessSafety.H17_wdt_alive_exact
#print axioms OsDevAccessSafety.H18_wdt_no_zombie_pet
#print axioms OsDevAccessSafety.H19_power_admit
#print axioms OsDevAccessSafety.H20_power_commit
#print axioms OsDevAccessSafety.H21_flash_discipline
#print axioms OsDevAccessSafety.H22_outcome_classification
#print axioms OsDevAccessSafety.H23_blank_cert_conservative
#print axioms OsDevAccessSafety.H24_journal_step
#print axioms OsDevAccessSafety.H25_otp_monotone
#print axioms OsDevAccessSafety.H26_sensor_indicator
#print axioms OsDevAccessSafety.H27_consent_bound
