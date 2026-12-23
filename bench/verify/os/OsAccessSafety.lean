-- @alien-proof: extracted
/-
  OsAccessSafety: Universal Lean 4 safety theorems (A1..A16) and non-vacuity / mode witnesses
  (W1..W6c) proved directly over the mechanically extracted AlienFS Proven Access kernel
  OsAccessExtracted (generated from lib/os/access.aln by build/alien-lean).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsAccessExtracted
open AlienPrelude

namespace OsAccessSafety

open OsAccessExtracted

def ACC_MAX_ID : Int := 4503599627370495

def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

def singleBit6 (b : Int) : Prop :=
  b = 1 \/ b = 2 \/ b = 4 \/ b = 8 \/ b = 16 \/ b = 32

def singleType (ty : Int) : Prop :=
  ty = 1 \/ ty = 2 \/ ty = 4 \/ ty = 8 \/ ty = 16 \/ ty = 32 \/
  ty = 64 \/ ty = 128 \/ ty = 256 \/ ty = 512 \/ ty = 1024 \/ ty = 2048

-- ===========================================================================
-- 1. Core 61-bit fixnum wrap, literal reduction, and bitwise helpers
-- ===========================================================================

theorem aFxWrap_0 : aFxWrap 0 = 0 := rfl
theorem aFxWrap_1 : aFxWrap 1 = 1 := rfl
theorem aFxWrap_2 : aFxWrap 2 = 2 := rfl
theorem aFxWrap_3 : aFxWrap 3 = 3 := rfl
theorem aFxWrap_4 : aFxWrap 4 = 4 := rfl
theorem aFxWrap_5 : aFxWrap 5 = 5 := rfl
theorem aFxWrap_7 : aFxWrap 7 = 7 := rfl
theorem aFxWrap_8 : aFxWrap 8 = 8 := rfl
theorem aFxWrap_10 : aFxWrap 10 = 10 := rfl
theorem aFxWrap_14 : aFxWrap 14 = 14 := rfl
theorem aFxWrap_16 : aFxWrap 16 = 16 := rfl
theorem aFxWrap_31 : aFxWrap 31 = 31 := rfl
theorem aFxWrap_32 : aFxWrap 32 = 32 := rfl
theorem aFxWrap_33 : aFxWrap 33 = 33 := rfl
theorem aFxWrap_63 : aFxWrap 63 = 63 := rfl
theorem aFxWrap_64 : aFxWrap 64 = 64 := rfl
theorem aFxWrap_127 : aFxWrap 127 = 127 := rfl
theorem aFxWrap_128 : aFxWrap 128 = 128 := rfl
theorem aFxWrap_256 : aFxWrap 256 = 256 := rfl
theorem aFxWrap_512 : aFxWrap 512 = 512 := rfl
theorem aFxWrap_1024 : aFxWrap 1024 = 1024 := rfl
theorem aFxWrap_2048 : aFxWrap 2048 = 2048 := rfl
theorem aFxWrap_4095 : aFxWrap 4095 = 4095 := rfl
theorem aFxWrap_max : aFxWrap 4503599627370495 = 4503599627370495 := rfl

theorem aFxWrap_of_inFix61 {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h; unfold aFxWrap aFxModVal aFxHalf; dsimp only; by_cases hge : 0 <= n
  have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega); rw [hmod]; split; omega; rfl
  have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
    have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 = n + 2305843009213693952 := Int.emod_eq_of_lt
        (by omega) (by omega)
    rw [<- h1]; exact (Int.add_emod_right n 2305843009213693952).symm
  rw [hmod]; split; (iterate 2 omega)

theorem aFxAndInt_inFix61 (a b : Int) : inFix61 (aFxAndInt a b) := by
  unfold aFxAndInt aFxWrap aFxModVal aFxHalf inFix61; dsimp only
  have h1 : 0 <= Int.emod (Int.ofNat ((Int.emod a 2305843009213693952).toNat &&&
      (Int.emod b 2305843009213693952).toNat)) 2305843009213693952 := Int.emod_nonneg _ (by decide)
  have h2 : Int.emod (Int.ofNat ((Int.emod a 2305843009213693952).toNat &&& (Int.emod b 2305843009213693952).toNat))
      2305843009213693952 < 2305843009213693952 := Int.emod_lt_of_pos _ (by decide)
  split <;> omega

theorem aFxWrap_aFxAndInt (a b : Int) : aFxWrap (aFxAndInt a b) = aFxAndInt a b :=
  aFxWrap_of_inFix61 (aFxAndInt_inFix61 a b)

theorem aFxAddInt_of_inFix61 {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hs : inFix61 (a + b)) : aFxAddInt a b = a +
    b := by simp only [aFxAddInt, aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hs]

theorem aFxMulInt_of_inFix61 {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hp : inFix61 (a * b)) : aFxMulInt a b = a *
    b := by simp only [aFxMulInt, aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hp]

theorem aFxAndInt_small_eq {a b : Int} (ha0 : 0 <= a) (ha1 : a < aFxHalf) (hb0 : 0 <= b) (hb1 : b < aFxHalf) : aFxAndInt
    a b = Int.ofNat (a.toNat &&& b.toNat) := by
  unfold aFxAndInt aFxWrap aFxModVal aFxHalf at *; dsimp only; have hma : Int.emod a 2305843009213693952 =
      a := Int.emod_eq_of_lt ha0 (by omega); have hmb : Int.emod b 2305843009213693952 = b := Int.emod_eq_of_lt hb0
      (by omega); rw [hma, hmb]; have hle : (a.toNat &&& b.toNat) <= a.toNat := Nat.and_le_left; have hle_i : Int.ofNat
      (a.toNat &&& b.toNat) <= Int.ofNat a.toNat := Int.ofNat_le.mpr hle; have hat : Int.ofNat a.toNat =
      a := Int.toNat_of_nonneg ha0; (have hlt : Int.ofNat (a.toNat &&& b.toNat) < 1152921504606846976 := by omega); have
      hge : 0 <= Int.ofNat (a.toNat &&& b.toNat) := Int.natCast_nonneg _
  have hm : Int.emod (Int.ofNat (a.toNat &&& b.toNat)) 2305843009213693952 = Int.ofNat
      (a.toNat &&& b.toNat) := Int.emod_eq_of_lt hge (by omega)
  rw [hm]; split; omega; rfl

theorem aIsFix_of_inFix61 {n : Int} (h : inFix61 n) : aIsFix n = true := by
  unfold inFix61 at h; unfold aIsFix aFxHalf; exact decide_eq_true (by omega)

theorem aIn61_int_of_inFix61 {n : Int} (h : inFix61 n) : aIn61 (AVal.int n) = true := by
  unfold inFix61 at h; unfold aIn61; exact decide_eq_true h

-- ===========================================================================
-- 2. Structural decomposition of extracted typed predicates
-- ===========================================================================

theorem lease_ok_elim {now_ms lease_exp : Int} (hnow : inFix61 now_ms) (hlease : inFix61 lease_exp)
    (hok : os_acc_lease_ok_typed now_ms lease_exp = true) : 0 <= now_ms /\ now_ms <= ACC_MAX_ID /\ 0 <= lease_exp /\
    lease_exp <= ACC_MAX_ID /\ (lease_exp = 0 \/ (1 <= now_ms /\ now_ms <= lease_exp)) := by
  unfold os_acc_lease_ok_typed at hok
  simp (disch := first | assumption | (unfold inFix61; omega)) only [aFxWrap_of_inFix61, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, and_assoc, Decidable.or_iff_not_imp_left] at hok |-; exact hok

theorem lifecycle_ok_elim {cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep : Int} (h1 : inFix61 cap_active) (h2 : inFix61 obj_erased)
    (h3 : inFix61 anc_alive) (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot) (h6 : inFix61 cap_owner)
    (h7 : inFix61 caller_dom) (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen) (h10 : inFix61 cap_obj_ep)
    (h11 : inFix61 live_obj_ep) (h12 : inFix61 cap_slot_ep) (h13 : inFix61 live_slot_ep)
    (hok : os_acc_lifecycle_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = true) : cap_active = 1 /\ obj_erased = 0 /\ anc_alive =
    1 /\ 1 <= cap_boot /\ cap_boot <= ACC_MAX_ID /\ cap_boot = live_boot /\ 1 <= cap_owner /\ cap_owner <= ACC_MAX_ID /\
    cap_owner = caller_dom /\ 1 <= cap_gen /\ cap_gen <= ACC_MAX_ID /\ cap_gen = caller_gen /\ 1 <= cap_obj_ep /\
    cap_obj_ep <= ACC_MAX_ID /\ cap_obj_ep = live_obj_ep /\ 1 <= cap_slot_ep /\ cap_slot_ep <= ACC_MAX_ID /\
    cap_slot_ep = live_slot_ep := by
  unfold os_acc_lifecycle_ok_typed at hok
  simp (disch := first | assumption | (unfold inFix61; omega)) only [aFxWrap_of_inFix61, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc] at hok |-; exact hok

theorem obj_common_ok_elim {caller_dom cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep
    cap_types cap_flags cap_max_cls conf_cls sealed obj_owner scope_ok : Int} (h1 : inFix61 caller_dom)
    (h2 : inFix61 cap_space) (h3 : inFix61 target_space) (h4 : inFix61 cap_obj_id) (h5 : inFix61 target_obj_id)
    (h6 : inFix61 cap_grantor) (h7 : inFix61 cap_pol_ep) (h8 : inFix61 obj_pol_ep) (h9 : inFix61 cap_types)
    (h10 : inFix61 cap_flags) (h11 : inFix61 cap_max_cls) (h12 : inFix61 conf_cls) (h13 : inFix61 sealed)
    (h14 : inFix61 obj_owner) (h15 : inFix61 scope_ok) (hok : os_acc_obj_common_ok_typed caller_dom cap_space
    target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_types cap_flags cap_max_cls conf_cls
    sealed obj_owner scope_ok = true) : 1 <= cap_space /\ cap_space <= ACC_MAX_ID /\ cap_space = target_space /\ 1 <=
    cap_grantor /\ cap_grantor <= ACC_MAX_ID /\ 1 <= cap_pol_ep /\ cap_pol_ep <= ACC_MAX_ID /\ 1 <= obj_pol_ep /\
    obj_pol_ep <= ACC_MAX_ID /\ 1 <= obj_owner /\ obj_owner <= ACC_MAX_ID /\ 1 <= cap_types /\ cap_types <= 4095 /\ 0 <=
    cap_flags /\ cap_flags <= 7 /\ 0 <= cap_max_cls /\ cap_max_cls <= 3 /\ 0 <= conf_cls /\ conf_cls <= 3 /\ conf_cls <=
    cap_max_cls /\ (sealed = 0 \/ sealed = 1) /\ scope_ok = 1 /\ (aFxAndInt cap_flags 2 = 2 -> cap_obj_id =
    target_obj_id /\ cap_pol_ep = obj_pol_ep) /\ (Not (aFxAndInt cap_flags 2 = 2) -> cap_obj_id = 0) /\
    (conf_cls = 3 -> caller_dom = obj_owner) /\ (conf_cls = 2 -> caller_dom = obj_owner \/
    (aFxAndInt cap_flags 2 = 2 /\ cap_grantor = obj_owner /\ cap_pol_ep = obj_pol_ep)) := by
  unfold os_acc_obj_common_ok_typed at hok
  simp (disch := first | assumption | (unfold inFix61; omega)) only [aFxWrap_of_inFix61, aFxWrap_aFxAndInt,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, and_assoc,
    or_assoc] at hok
  simp only [Decidable.or_iff_not_imp_left, Decidable.not_not, ge_iff_le] at hok |-; exact hok

theorem obj_target_ok_elim {target_obj_id cap_types obj_type : Int} (h1 : inFix61 target_obj_id) (h3 : inFix61 obj_type)
    (hok : os_acc_obj_target_ok_typed target_obj_id cap_types obj_type = true) : 1 <= target_obj_id /\ target_obj_id <=
    ACC_MAX_ID /\ singleType obj_type /\ aFxAndInt cap_types obj_type = obj_type := by
  unfold os_acc_obj_target_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h3, aFxWrap_aFxAndInt, aFxWrap_1, aFxWrap_2, aFxWrap_4, aFxWrap_8,
      aFxWrap_16, aFxWrap_32, aFxWrap_64, aFxWrap_128, aFxWrap_256, aFxWrap_512, aFxWrap_1024, aFxWrap_2048,
      aFxWrap_max] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  cases hok; rename_i xq4113 a4; cases xq4113; rename_i xq4114 a3; cases xq4114; rename_i a1 a2
  refine (.intro a1 (.intro a2 (.intro ?_ a4))); unfold singleType; omega

theorem visible_mode_ok_elim {caller_dom obj_owner conf_cls cap_ops req_ops_mask cap_sinks obj_sinks : Int}
    (h1 : inFix61 caller_dom) (h2 : inFix61 obj_owner) (h3 : inFix61 conf_cls) (h4 : inFix61 cap_ops)
    (h5 : inFix61 req_ops_mask) (h6 : inFix61 cap_sinks) (h7 : inFix61 obj_sinks) (hok : os_acc_visible_mode_ok_typed
    caller_dom obj_owner conf_cls cap_ops req_ops_mask cap_sinks obj_sinks = true) : (req_ops_mask = 1 \/ req_ops_mask =
    33) /\ 0 <= cap_ops /\ cap_ops <= 63 /\ aFxAndInt cap_ops req_ops_mask = req_ops_mask /\ 0 <= cap_sinks /\
    cap_sinks <= 63 /\ 0 <= obj_sinks /\ obj_sinks <= 63 /\ aFxAndInt cap_sinks 1 = 1 /\ aFxAndInt obj_sinks 1 = 1 /\
    (conf_cls = 2 -> caller_dom = obj_owner \/ req_ops_mask = 1) := by
  unfold os_acc_visible_mode_ok_typed at hok
  simp (disch := first | assumption | (unfold inFix61; omega)) only [aFxWrap_of_inFix61, aFxWrap_aFxAndInt,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, and_assoc,
    or_assoc] at hok
  simp only [Decidable.or_iff_not_imp_left, Decidable.not_not, ge_iff_le] at hok |-; exact hok

theorem sink_gate_ok_elim {cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink : Int} (h1 : inFix61 cap_sinks)
    (h2 : inFix61 dom_hwm) (h3 : inFix61 dom_fhwm) (h4 : inFix61 dom_sinks_ceil) (h5 : inFix61 req_sink)
    (hok : os_acc_sink_gate_ok_typed cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink = true) : singleBit6 req_sink /\
    0 <= cap_sinks /\ cap_sinks <= 63 /\ 0 <= dom_sinks_ceil /\ dom_sinks_ceil <= 63 /\ 0 <= dom_hwm /\ dom_hwm <= 4 /\
    0 <= dom_fhwm /\ dom_fhwm <= 4 /\ aFxAndInt cap_sinks req_sink = req_sink /\ aFxAndInt dom_sinks_ceil req_sink =
    req_sink /\ ((dom_hwm >= 3 \/ dom_fhwm >= 2) -> req_sink <= 2) /\ (dom_hwm = 2 -> req_sink <= 8) := by
  unfold os_acc_sink_gate_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_aFxAndInt, aFxWrap_aFxAndInt, aFxWrap_0, aFxWrap_1, aFxWrap_2, aFxWrap_3, aFxWrap_4, aFxWrap_8,
      aFxWrap_16, aFxWrap_32, aFxWrap_63] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hok
  cases hok; rename_i xq4124 s13; cases xq4124; rename_i xq4125 s12; cases xq4125; rename_i xq4126 s11; cases xq4126;
      rename_i xq4127 s10; cases xq4127; rename_i xq4128 s9; cases xq4128; rename_i xq4129 s8; cases xq4129; rename_i
      xq4130 s7; cases xq4130; rename_i xq4131 s6; cases xq4131; rename_i xq4132 s5; cases xq4132; rename_i xq4133 s4;
      cases xq4133; rename_i xq4134 s3; cases xq4134; rename_i s1 s2
  refine (.intro ?_ (.intro s2 (.intro s3 (.intro s4 (.intro s5 (.intro s6 (.intro s7
      (.intro s8 (.intro s9 (.intro s10 (.intro s11 (.intro ?_ ?_))))))))))))
  unfold singleBit6; omega
  intro hd; refine s12.elim (fun xq4135 => xq4135.elim fun h3 h2f => ?_) (fun hle => ?_); omega; exact hle
  intro h2d; rcases s13 with hne | hle; exact absurd h2d hne; exact hle

theorem flow_obj_ok_elim {caller_dom obj_owner conf_cls obj_foreign cap_ops obj_sinks req_sink : Int}
    (h1 : inFix61 caller_dom) (h2 : inFix61 obj_owner) (h3 : inFix61 conf_cls) (h4 : inFix61 obj_foreign)
    (h5 : inFix61 cap_ops) (h6 : inFix61 obj_sinks) (h7 : inFix61 req_sink) (hok : os_acc_flow_obj_ok_typed caller_dom
    obj_owner conf_cls obj_foreign cap_ops obj_sinks req_sink = true) : 0 <= cap_ops /\ cap_ops <= 63 /\ aFxAndInt
    cap_ops 1 = 1 /\ 0 <= obj_sinks /\ obj_sinks <= 63 /\ aFxAndInt obj_sinks req_sink = req_sink /\
    (obj_foreign = 0 \/ obj_foreign = 1) /\ (conf_cls = 3 -> req_sink <= 2) /\ (conf_cls = 2 -> req_sink <= 8) /\
    ((conf_cls >= 2 /\ obj_foreign = 1) -> req_sink <= 2) /\ ((conf_cls = 2 /\ Not (caller_dom = obj_owner)) ->
    req_sink <= 2) := by
  unfold os_acc_flow_obj_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, aFxWrap_aFxAndInt, aFxWrap_aFxAndInt, aFxWrap_0, aFxWrap_1,
      aFxWrap_2, aFxWrap_3, aFxWrap_8, aFxWrap_63] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hok
  cases hok; rename_i xq4136 f11; cases xq4136; rename_i xq4137 f10; cases xq4137; rename_i xq4138 f9; cases xq4138;
      rename_i xq4139 f8; cases xq4139; rename_i xq4140 f7; cases xq4140; rename_i xq4141 f6; cases xq4141; rename_i
      xq4142 f5; cases xq4142; rename_i xq4143 f4; cases xq4143; rename_i xq4144 f3; cases xq4144; rename_i f1 f2
  refine (.intro f1 (.intro f2 (.intro f3 (.intro f4 (.intro f5 (.intro f6 (.intro f7
      (.intro ?_ (.intro ?_ (.intro ?_ ?_))))))))))
  intro hc3; rcases f8 with hne | hle; exact absurd hc3 hne; exact hle
  intro hc2; rcases f9 with hne | hle; exact absurd hc2 hne; exact hle
  intro xq4145; cases xq4145; rename_i hc hf; rcases f10 with (hlt | hz) | hle <;> omega
  (intro xq4146; cases xq4146; rename_i hc2 hneq); rcases f11 with (hnc | heq) | hle; exact absurd hc2 hnc
  exact absurd heq hneq; exact hle

theorem fs_target_ok_elim {target_obj_id cap_types cap_flags obj_type req_op : Int} (h1 : inFix61 target_obj_id)
    (h3 : inFix61 cap_flags) (h4 : inFix61 obj_type) (h5 : inFix61 req_op)
    (hok : os_acc_fs_target_ok_typed target_obj_id cap_types cap_flags obj_type req_op = true) : (target_obj_id = 0 /\
    cap_flags = 0 /\ Not (aFxAndInt cap_flags 2 = 2) /\ obj_type = 0 /\ (req_op = 2 \/ req_op = 8 \/ req_op = 16)) \/
    (Not (req_op = 16) /\ 1 <= target_obj_id /\ target_obj_id <= ACC_MAX_ID /\ singleType obj_type /\ aFxAndInt
    cap_types obj_type = obj_type) := by
  unfold os_acc_fs_target_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_aFxAndInt,
      aFxWrap_0, aFxWrap_2, aFxWrap_8, aFxWrap_16] at hok
  split at hok; rename_i hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hl
  cases hl; rename_i xq4147 t5; cases xq4147; rename_i xq4148 t4; cases xq4148; rename_i xq4149 t3; cases xq4149;
      rename_i t1 t2
  have hr : req_op = 2 \/ req_op = 8 \/ req_op = 16 := by
    rcases t5 with (r | r) | r; exact Or.inl r; exact Or.inr (Or.inl r); exact Or.inr (Or.inr r)
  exact Or.inl (.intro t1 (.intro t2 (.intro t3 (.intro t4 hr)))); split at hok; rename_i _ hr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr; exact Or.inr (.intro hr (obj_target_ok_elim h1 h4 hok))
  contradiction

theorem fs_op_ok_elim {caller_dom obj_owner conf_cls sealed cap_ops cap_sinks cap_flags cap_max_cls new_cls new_sealed
    old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil req_op : Int}
    (h1 : inFix61 caller_dom) (h2 : inFix61 obj_owner) (h3 : inFix61 conf_cls) (h4 : inFix61 sealed)
    (h5 : inFix61 cap_ops) (h6 : inFix61 cap_sinks) (h8 : inFix61 cap_max_cls) (h9 : inFix61 new_cls)
    (h10 : inFix61 new_sealed) (h11 : inFix61 old_sinks) (h12 : inFix61 new_sinks) (h13 : inFix61 old_foreign)
    (h14 : inFix61 new_foreign) (h15 : inFix61 space_min_cls) (h16 : inFix61 dom_hwm) (h17 : inFix61 dom_fhwm)
    (h18 : inFix61 dom_sinks_ceil) (h19 : inFix61 req_op) (hok : os_acc_fs_op_ok_typed caller_dom obj_owner conf_cls
    sealed cap_ops cap_sinks cap_flags cap_max_cls new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
    space_min_cls dom_hwm dom_fhwm dom_sinks_ceil req_op = true) : singleBit6 req_op /\ 0 <= cap_ops /\ cap_ops <= 63 /\
    aFxAndInt cap_ops req_op = req_op /\ 0 <= cap_sinks /\ cap_sinks <= 63 /\ 0 <= old_sinks /\ old_sinks <= 63 /\ 0 <=
    new_sinks /\ new_sinks <= 63 /\ 0 <= dom_sinks_ceil /\ dom_sinks_ceil <= 63 /\ 0 <= new_cls /\ new_cls <= 3 /\ 0 <=
    space_min_cls /\ space_min_cls <= 3 /\ (new_sealed = 0 \/ new_sealed = 1) /\ (old_foreign = 0 \/ old_foreign = 1) /\
    (new_foreign = 0 \/ new_foreign = 1) /\ 0 <= dom_hwm /\ dom_hwm <= 4 /\ 0 <= dom_fhwm /\ dom_fhwm <= 4 /\
    (conf_cls = 2 -> caller_dom = obj_owner \/ req_op = 1) /\ ((req_op = 1 \/ req_op = 32) -> aFxAndInt cap_sinks 1 =
    1 /\ aFxAndInt old_sinks 1 = 1) /\ ((req_op = 2 \/ req_op = 4 \/ req_op = 8) -> sealed = 0 /\ new_sealed = 0) /\
    ((req_op = 2 \/ req_op = 4) -> new_cls >= dom_hwm /\ new_cls >= space_min_cls /\ new_cls <= cap_max_cls /\ aFxAndInt
    new_sinks (aFxAndInt old_sinks dom_sinks_ceil) = new_sinks /\ (dom_fhwm >= 2 -> new_foreign = 1)) /\
    (req_op = 2 -> new_cls >= conf_cls /\ (old_foreign = 1 -> new_foreign = 1) /\
    (new_cls >= 2 -> caller_dom = obj_owner)) /\ (req_op = 4 -> aFxAndInt cap_flags 2 = 0 /\ caller_dom = obj_owner /\
    conf_cls = new_cls /\ old_foreign = 0) /\ (req_op = 8 -> dom_hwm < 2 \/ conf_cls >= dom_hwm) := by
  unfold os_acc_fs_op_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9,
      aFxWrap_of_inFix61 h10, aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 h12,
      aFxWrap_of_inFix61 h13, aFxWrap_of_inFix61 h14, aFxWrap_of_inFix61 h15,
      aFxWrap_of_inFix61 h16, aFxWrap_of_inFix61 h17, aFxWrap_of_inFix61 h18,
      aFxWrap_of_inFix61 h19, aFxWrap_aFxAndInt, aFxWrap_aFxAndInt, aFxWrap_aFxAndInt,
      aFxWrap_aFxAndInt, aFxWrap_aFxAndInt,
      aFxWrap_0, aFxWrap_1, aFxWrap_2, aFxWrap_3, aFxWrap_4, aFxWrap_8, aFxWrap_16,
      aFxWrap_32, aFxWrap_63] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩, o11⟩, o12⟩, o13⟩, o14⟩, o15⟩, o16⟩, o17⟩, o18⟩, o19⟩, o20⟩, o21⟩, o22⟩, o23⟩, o24⟩, o25⟩, o26⟩, o27⟩, o28⟩, o29⟩, o30⟩
  refine ⟨?_, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  . unfold singleBit6; omega
  . intro hc2; rcases o24 with (hne | heq) | hr1; exact absurd hc2 hne; exact Or.inl heq; exact Or.inr hr1
  . intro hr; rcases o25 with ⟨h1n, h32n⟩ | hs
    . rcases hr with rfl | rfl <;> contradiction
    . exact hs
  . intro hr; rcases o26 with ⟨⟨h2n, h4n⟩, h8n⟩ | hs
    . rcases hr with rfl | rfl | rfl <;> contradiction
    . exact hs
  . intro hr; rcases o27 with ⟨h2n, h4n⟩ | ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩
    . rcases hr with rfl | rfl <;> contradiction
    . refine ⟨p1, p2, p3, p4, ?_⟩
      intro hf; rcases p5 with hlt | h1f <;> omega
  . intro hr; rcases o28 with h2n | ⟨⟨w1, w2⟩, w3⟩
    . exact absurd hr h2n
    . refine ⟨w1, ?_, ?_⟩
      . intro hof; rcases w2 with hz | h1f <;> omega
      . intro hnc; rcases w3 with hlt | heq; omega; exact heq
  . intro hr; rcases o29 with h4n | ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩
    . exact absurd hr h4n
    . exact ⟨c1, c2, c3, c4⟩
  . intro hr; rcases o30 with (h8n | hlt) | hge
    . exact absurd hr h8n
    . exact Or.inl hlt
    . exact Or.inr hge

theorem derive_shape_ok_elim {p_space c_space p_obj_id p_kind c_kind c_scoped p_flags c_flags p_depth c_depth p_obj_ep
    c_obj_ep dom_slots scope_narrow_ok c_owner c_grantor caller_dom p_lease c_lease : Int} (h1 : inFix61 p_space)
    (h2 : inFix61 c_space) (h3 : inFix61 p_obj_id) (h4 : inFix61 p_kind) (h5 : inFix61 c_kind) (h6 : inFix61 c_scoped)
    (h7 : inFix61 p_flags) (h8 : inFix61 c_flags) (h9 : inFix61 p_depth) (h10 : inFix61 c_depth)
    (h11 : inFix61 p_obj_ep) (h12 : inFix61 c_obj_ep) (h13 : inFix61 dom_slots) (h14 : inFix61 scope_narrow_ok)
    (h15 : inFix61 c_owner) (h16 : inFix61 c_grantor) (h17 : inFix61 caller_dom) (h18 : inFix61 p_lease)
    (h19 : inFix61 c_lease) (hok : os_acc_derive_shape_ok_typed p_space c_space p_obj_id p_kind c_kind c_scoped p_flags
    c_flags p_depth c_depth p_obj_ep c_obj_ep dom_slots scope_narrow_ok c_owner c_grantor caller_dom p_lease c_lease =
    true) : 1 <= p_space /\ p_space <= ACC_MAX_ID /\ c_space = p_space /\ p_obj_id = 0 /\ p_flags = 0 /\ 0 <= p_kind /\
    p_kind <= 2 /\ 0 <= c_kind /\ c_kind <= 2 /\ c_kind >= p_kind /\ (c_scoped = 0 \/ c_scoped = 1) /\
    (c_scoped = 1 -> c_kind >= 1) /\ 0 <= c_flags /\ c_flags <= 7 /\ (aFxAndInt c_flags 2 = 2 <-> c_kind = 2) /\ 0 <=
    p_depth /\ p_depth <= 7 /\ c_depth = p_depth + 1 /\ c_obj_ep = p_obj_ep /\ 0 <= dom_slots /\ dom_slots <= 127 /\
    scope_narrow_ok = 1 /\ 1 <= c_owner /\ c_owner <= ACC_MAX_ID /\ c_grantor = caller_dom /\ 0 <= c_lease /\ c_lease <=
    ACC_MAX_ID /\ (p_lease = 0 \/ (1 <= c_lease /\ c_lease <= p_lease)) := by
  unfold os_acc_derive_shape_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9, aFxWrap_of_inFix61
      h10, aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 h12, aFxWrap_of_inFix61 h13, aFxWrap_of_inFix61 h14,
      aFxWrap_of_inFix61 h15, aFxWrap_of_inFix61 h16, aFxWrap_of_inFix61 h17, aFxWrap_of_inFix61 h18, aFxWrap_of_inFix61
      h19, aFxWrap_aFxAndInt, aFxWrap_0, aFxWrap_1, aFxWrap_2, aFxWrap_7, aFxWrap_127, aFxWrap_max] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hok
  cases hok; rename_i xq4191 d29; cases xq4191; rename_i xq4192 d28; cases xq4192; rename_i xq4193 d27; cases xq4193;
      rename_i xq4194 d26; cases xq4194; rename_i xq4195 d25; cases xq4195; rename_i xq4196 d24; cases xq4196; rename_i
      xq4197 d23; cases xq4197; rename_i xq4198 d22; cases xq4198; rename_i xq4199 d21; cases xq4199; rename_i xq4200
      d20; cases xq4200; rename_i xq4201 d19; cases xq4201; rename_i xq4202 d18; cases xq4202; rename_i xq4203 d17;
      cases xq4203; rename_i xq4204 d16; cases xq4204; rename_i xq4205 d15; cases xq4205; rename_i xq4206 d14; cases
      xq4206; rename_i xq4207 d13; cases xq4207; rename_i xq4208 d12; cases xq4208; rename_i xq4209 d11; cases xq4209;
      rename_i xq4210 d10; cases xq4210; rename_i xq4211 d9; cases xq4211; rename_i xq4212 d8; cases xq4212; rename_i
      xq4213 d7; cases xq4213; rename_i xq4214 d6; cases xq4214; rename_i xq4215 d5; cases xq4215; rename_i xq4216 d4;
      cases xq4216; rename_i xq4217 d3; cases xq4217; rename_i d1 d2
  have hsum : inFix61 (p_depth + 1) := by unfold inFix61; omega
  have hadd : aFxWrap (aFxAddInt p_depth 1) = p_depth + 1 := by
    rw [aFxAddInt_of_inFix61 h9 (by unfold inFix61; omega) hsum, aFxWrap_of_inFix61 hsum]
  rw [hadd] at d19
  refine (.intro d1 (.intro d2 (.intro d3 (.intro d4 (.intro d5 (.intro d6 (.intro d7
      (.intro d8 (.intro d9 (.intro d10 (.intro d11 (.intro ?_ (.intro d13 (.intro d14
      (.intro ?_ (.intro d17 (.intro d18 (.intro d19 (.intro d20 (.intro d21 (.intro d22
      (.intro d23 (.intro d24 (.intro d25 (.intro d26 (.intro d27 (.intro d28 d29)))))))))))))))))))))))))))
  intro hsc; rcases d12 with h0 | hge; omega; exact hge; constructor
  intro hf; rcases d15 with hne | hk2; exact absurd hf hne; exact hk2
  intro hk2; rcases d16 with hf | hne; exact hf; exact absurd hk2 hne

theorem derive_masks_ok_elim {p_ops p_types p_sinks p_meta p_max_cls c_ops c_types c_sinks c_meta c_max_cls p_kind
    c_kind : Int} (h1 : inFix61 p_ops) (h2 : inFix61 p_types) (h3 : inFix61 p_sinks) (h4 : inFix61 p_meta)
    (h5 : inFix61 p_max_cls) (h6 : inFix61 c_ops) (h7 : inFix61 c_types) (h8 : inFix61 c_sinks) (h9 : inFix61 c_meta)
    (h10 : inFix61 c_max_cls) (h11 : inFix61 p_kind) (h12 : inFix61 c_kind) (hok : os_acc_derive_masks_ok_typed p_ops
    p_types p_sinks p_meta p_max_cls c_ops c_types c_sinks c_meta c_max_cls p_kind c_kind = true) : 0 <= p_ops /\
    p_ops <= 63 /\ 0 <= c_ops /\ c_ops <= 63 /\ aFxAndInt c_ops p_ops = c_ops /\ 0 <= p_types /\ p_types <= 4095 /\ 0 <=
    c_types /\ c_types <= 4095 /\ aFxAndInt c_types p_types = c_types /\ 0 <= p_sinks /\ p_sinks <= 63 /\ 0 <=
    c_sinks /\ c_sinks <= 63 /\ aFxAndInt c_sinks p_sinks = c_sinks /\ 0 <= p_meta /\ p_meta <= 7 /\ 0 <= c_meta /\
    c_meta <= 7 /\ aFxAndInt c_meta p_meta = c_meta /\ aFxAndInt p_meta 1 = 1 /\ 0 <= p_max_cls /\ p_max_cls <= 3 /\
    0 <= c_max_cls /\ c_max_cls <= 3 /\ c_max_cls <= p_max_cls /\ (aFxAndInt c_meta 4 = 4 -> p_kind = 0 /\ c_kind = 0 /\
    aFxAndInt p_meta 5 = 5) := by
  unfold os_acc_derive_masks_ok_typed at hok
  simp (disch := first | assumption | (unfold inFix61; omega)) only [aFxWrap_of_inFix61, aFxWrap_aFxAndInt,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, and_assoc,
    Decidable.or_iff_not_imp_left, Decidable.not_not] at hok |-; exact hok

theorem derive_target_ok_elim {caller_dom c_owner c_flags c_obj_id c_pol_ep t_obj_exists t_obj_owner t_obj_cls
    t_obj_type t_obj_pol_ep t_obj_foreign p_types p_max_cls : Int} (h1 : inFix61 caller_dom) (h2 : inFix61 c_owner)
    (h4 : inFix61 c_obj_id) (h5 : inFix61 c_pol_ep) (h6 : inFix61 t_obj_exists) (h7 : inFix61 t_obj_owner)
    (h8 : inFix61 t_obj_cls) (h9 : inFix61 t_obj_type) (h10 : inFix61 t_obj_pol_ep) (h11 : inFix61 t_obj_foreign)
    (h13 : inFix61 p_max_cls) (hok : os_acc_derive_target_ok_typed caller_dom c_owner c_flags c_obj_id c_pol_ep
    t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign p_types p_max_cls = true) : (t_obj_exists =
    0 \/ t_obj_exists = 1) /\ (t_obj_foreign = 0 \/ t_obj_foreign = 1) /\ 0 <= t_obj_cls /\ t_obj_cls <= 4 /\ 1 <=
    c_pol_ep /\ c_pol_ep <= ACC_MAX_ID /\ (Not (aFxAndInt c_flags 2 = 2) -> c_obj_id = 0 /\ t_obj_exists = 0 /\
    t_obj_owner = 0 /\ t_obj_cls = 0 /\ t_obj_type = 0 /\ t_obj_pol_ep = 0 /\ t_obj_foreign = 0 /\ c_pol_ep = 1) /\
    (aFxAndInt c_flags 2 = 2 -> t_obj_exists = 1 /\ 1 <= c_obj_id /\ c_obj_id <= ACC_MAX_ID /\ 1 <= t_obj_owner /\
    t_obj_owner <= ACC_MAX_ID /\ 1 <= t_obj_pol_ep /\ t_obj_pol_ep <= ACC_MAX_ID /\ c_pol_ep = t_obj_pol_ep /\
    t_obj_cls <= 3 /\ t_obj_cls <= p_max_cls /\ singleType t_obj_type /\ aFxAndInt p_types t_obj_type = t_obj_type /\
    (t_obj_cls >= 2 -> caller_dom = t_obj_owner) /\ (t_obj_cls = 3 -> c_owner = caller_dom) /\
    ((t_obj_foreign = 1 /\ t_obj_cls >= 2) -> c_owner = caller_dom)) := by
  unfold os_acc_derive_target_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9,
      aFxWrap_of_inFix61 h10, aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 h13,
      aFxWrap_aFxAndInt, aFxWrap_aFxAndInt,
      aFxWrap_0, aFxWrap_1, aFxWrap_2, aFxWrap_3, aFxWrap_4, aFxWrap_8, aFxWrap_16,
      aFxWrap_32, aFxWrap_64, aFxWrap_128, aFxWrap_256, aFxWrap_512, aFxWrap_1024,
      aFxWrap_2048, aFxWrap_max] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             decide_eq_true_eq, decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩
  refine ⟨t1, t2, t3, t4, t5, t6, ?_, ?_⟩
  . intro hne
    rcases t7 with heq | ⟨⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩, z7⟩, z8⟩
    . exact absurd heq hne
    . exact ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩
  . intro hf
    rcases t8 with hne | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, s13⟩, s14⟩, s15⟩
    . exact absurd hf hne
    . refine ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, ?_, s12, ?_, ?_, ?_⟩
      . unfold singleType; omega
      . intro hc2; rcases s13 with hlt | heq; omega; exact heq
      . intro hc3; rcases s14 with hne | heq; exact absurd hc3 hne; exact heq
      . intro ⟨hfg, hc2⟩; rcases s15 with (hz | hlt) | heq <;> omega

theorem derive_confine_ok_elim {target_untrusted c_flags c_meta c_sinks c_ops : Int} (h1 : inFix61 target_untrusted)
    (h2 : inFix61 c_flags) (h3 : inFix61 c_meta) (hok : os_acc_derive_confine_ok_typed target_untrusted c_flags c_meta
    c_sinks c_ops = true) : (target_untrusted = 0 \/ target_untrusted = 1) /\ ((target_untrusted = 1 \/ Not
    (c_flags = 0)) -> c_meta = 0) /\ (target_untrusted = 1 -> aFxAndInt c_sinks 16 = 0 /\ aFxAndInt c_sinks 32 = 0 /\
    aFxAndInt c_flags 4 = 4 /\ (Not (aFxAndInt c_ops 14 = 0) -> aFxAndInt c_flags 1 = 1) /\
    (Not (aFxAndInt c_ops 10 = 0) -> aFxAndInt c_flags 2 = 2)) := by
  unfold os_acc_derive_confine_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_aFxAndInt, aFxWrap_aFxAndInt, aFxWrap_aFxAndInt, aFxWrap_aFxAndInt,
      aFxWrap_aFxAndInt, aFxWrap_aFxAndInt, aFxWrap_aFxAndInt,
      aFxWrap_0, aFxWrap_1, aFxWrap_2, aFxWrap_4] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨c1, c2⟩, c3⟩
  refine ⟨c1, ?_, ?_⟩
  . intro h
    rcases c2 with ⟨hu0, hf0⟩ | hm0
    . rcases h with hu1 | hfne
      . omega
      . exact absurd hf0 hfne
    . exact hm0
  . intro hu1
    rcases c3 with hu0 | ⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩
    . omega
    . refine ⟨u1, u2, u3, ?_, ?_⟩
      . intro hne; rcases u4 with hz | h1f; exact absurd hz hne; exact h1f
      . intro hne; rcases u5 with hz | h2f; exact absurd hz hne; exact h2f

-- ===========================================================================
-- 3. Additional decompositions (chain_alive, stream_chunk_ok) & Theorems A1..A9
-- ===========================================================================

theorem hop_ok_elim {depth i h : Int} (hd : inFix61 depth) (hi : inFix61 i) (hh : inFix61 h)
    (hok : os_acc_hop_ok_typed depth i h = true) : 0 <= h /\ h <= 31 /\ (i < depth -> h = 31) /\
    (i >= depth -> h = 0) := by
  unfold os_acc_hop_ok_typed at hok
  simp (disch := first | assumption | (unfold inFix61; omega)) only [aFxWrap_of_inFix61, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, and_assoc, Decidable.or_iff_not_imp_left, Int.not_le, Int.not_lt, ge_iff_le]
    at hok |-; exact hok

theorem chain_alive_elim {depth h0 h1 h2 h3 h4 h5 h6 h7 : Int} (hd : inFix61 depth) (x0 : inFix61 h0) (x1 : inFix61 h1)
    (x2 : inFix61 h2) (x3 : inFix61 h3) (x4 : inFix61 h4) (x5 : inFix61 h5) (x6 : inFix61 h6) (x7 : inFix61 h7)
    (hok : os_acc_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true) : 0 <= depth /\ depth <= 8 /\
    (0 <= h0 /\ h0 <= 31 /\ (0 < depth -> h0 = 31) /\ (0 >= depth -> h0 = 0)) /\ (0 <= h1 /\ h1 <= 31 /\
    (1 < depth -> h1 = 31) /\ (1 >= depth -> h1 = 0)) /\ (0 <= h2 /\ h2 <= 31 /\ (2 < depth -> h2 = 31) /\
    (2 >= depth -> h2 = 0)) /\ (0 <= h3 /\ h3 <= 31 /\ (3 < depth -> h3 = 31) /\ (3 >= depth -> h3 = 0)) /\
    (0 <= h4 /\ h4 <= 31 /\ (4 < depth -> h4 = 31) /\ (4 >= depth -> h4 = 0)) /\ (0 <= h5 /\ h5 <= 31 /\
    (5 < depth -> h5 = 31) /\ (5 >= depth -> h5 = 0)) /\ (0 <= h6 /\ h6 <= 31 /\ (6 < depth -> h6 = 31) /\
    (6 >= depth -> h6 = 0)) /\ (0 <= h7 /\ h7 <= 31 /\ (7 < depth -> h7 = 31) /\ (7 >= depth -> h7 = 0)) := by
  unfold os_acc_chain_alive_typed at hok; rw [aFxWrap_of_inFix61 hd, aFxWrap_0, aFxWrap_8] at hok
  (iterate 9 split at hok <;> try contradiction); rename_i hge hle c0 c1 c2 c3 c4 c5 c6
  (have i0 : inFix61 0 := by unfold inFix61; omega); have i1 : inFix61 1 := by unfold inFix61; omega
  (have i2 : inFix61 2 := by unfold inFix61; omega); have i3 : inFix61 3 := by unfold inFix61; omega
  (have i4 : inFix61 4 := by unfold inFix61; omega); have i5 : inFix61 5 := by unfold inFix61; omega
  (have i6 : inFix61 6 := by unfold inFix61; omega); have i7 : inFix61 7 := by unfold inFix61; omega
  exact (.intro hge (.intro hle (.intro (hop_ok_elim hd i0 x0 c0) (.intro (hop_ok_elim hd i1 x1 c1)
      (.intro (hop_ok_elim hd i2 x2 c2) (.intro (hop_ok_elim hd i3 x3 c3) (.intro (hop_ok_elim hd i4 x4 c4)
      (.intro (hop_ok_elim hd i5 x5 c5) (.intro (hop_ok_elim hd i6 x6 c6) (hop_ok_elim hd i7 x7 hok))))))))))

theorem stream_chunk_ok_elim {obj_erased anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner
    caller_dom s_gen caller_gen s_obj_ep live_obj_ep s_pol_ep live_pol_ep s_scope_ok quarantined now_ms s_lease : Int}
    (h1 : inFix61 obj_erased) (h2 : inFix61 anc_alive) (h3 : inFix61 s_oneshot) (h4 : inFix61 slot_active)
    (h5 : inFix61 s_slot_ep) (h6 : inFix61 live_slot_ep) (h7 : inFix61 s_boot) (h8 : inFix61 live_boot)
    (h9 : inFix61 s_owner) (h10 : inFix61 caller_dom) (h11 : inFix61 s_gen) (h12 : inFix61 caller_gen)
    (h13 : inFix61 s_obj_ep) (h14 : inFix61 live_obj_ep) (h15 : inFix61 s_pol_ep) (h16 : inFix61 live_pol_ep)
    (h17 : inFix61 s_scope_ok) (h18 : inFix61 quarantined) (h19 : inFix61 now_ms) (h20 : inFix61 s_lease)
    (hok : os_acc_stream_chunk_ok_typed obj_erased anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
    live_boot s_owner caller_dom s_gen caller_gen s_obj_ep live_obj_ep s_pol_ep live_pol_ep s_scope_ok quarantined
    now_ms s_lease = true) : (0 <= now_ms /\ now_ms <= ACC_MAX_ID /\ 0 <= s_lease /\ s_lease <= ACC_MAX_ID /\
    (s_lease = 0 \/ (1 <= now_ms /\ now_ms <= s_lease))) /\ obj_erased = 0 /\ anc_alive = 1 /\
    (s_oneshot = 0 \/ s_oneshot = 1) /\ (slot_active = 0 \/ slot_active = 1) /\ (s_oneshot = 1 \/ slot_active = 1) /\
    s_scope_ok = 1 /\ quarantined = 0 /\ 1 <= s_slot_ep /\ s_slot_ep <= ACC_MAX_ID /\ s_slot_ep = live_slot_ep /\ 1 <=
    s_boot /\ s_boot <= ACC_MAX_ID /\ s_boot = live_boot /\ 1 <= s_owner /\ s_owner <= ACC_MAX_ID /\ s_owner =
    caller_dom /\ 1 <= s_gen /\ s_gen <= ACC_MAX_ID /\ s_gen = caller_gen /\ 1 <= s_obj_ep /\ s_obj_ep <= ACC_MAX_ID /\
    s_obj_ep = live_obj_ep /\ 1 <= s_pol_ep /\ s_pol_ep <= ACC_MAX_ID /\ s_pol_ep = live_pol_ep := by
  unfold os_acc_stream_chunk_ok_typed at hok
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9, aFxWrap_of_inFix61
      h10, aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 h12, aFxWrap_of_inFix61 h13, aFxWrap_of_inFix61 h14,
      aFxWrap_of_inFix61 h15, aFxWrap_of_inFix61 h16, aFxWrap_of_inFix61 h17, aFxWrap_of_inFix61 h18, aFxWrap_0,
      aFxWrap_1, aFxWrap_max] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  cases hok; rename_i xq4281 s25; cases xq4281; rename_i xq4282 s24; cases xq4282; rename_i xq4283 s23; cases xq4283;
      rename_i xq4284 s22; cases xq4284; rename_i xq4285 s21; cases xq4285; rename_i xq4286 s20; cases xq4286; rename_i
      xq4287 s19; cases xq4287; rename_i xq4288 s18; cases xq4288; rename_i xq4289 s17; cases xq4289; rename_i xq4290
      s16; cases xq4290; rename_i xq4291 s15; cases xq4291; rename_i xq4292 s14; cases xq4292; rename_i xq4293 s13;
      cases xq4293; rename_i xq4294 s12; cases xq4294; rename_i xq4295 s11; cases xq4295; rename_i xq4296 s10; cases
      xq4296; rename_i xq4297 s9; cases xq4297; rename_i xq4298 s8; cases xq4298; rename_i xq4299 s7; cases xq4299;
      rename_i xq4300 s6; cases xq4300; rename_i xq4301 s5; cases xq4301; rename_i xq4302 s4; cases xq4302; rename_i
      xq4303 s3; cases xq4303; rename_i xq4304 s2; cases xq4304; rename_i hl s1
  exact (.intro (lease_ok_elim h19 h20 hl) (.intro s1 (.intro s2 (.intro s3 (.intro s4
      (.intro s5 (.intro s6 (.intro s7 (.intro s8 (.intro s9 (.intro s10 (.intro s11 (.intro s12
      (.intro s13 (.intro s14 (.intro s15 (.intro s16 (.intro s17 (.intro s18 (.intro s19
      (.intro s20 (.intro s21 (.intro s22 (.intro s23 (.intro s24 s25)))))))))))))))))))))))))

-- ===========================================================================
-- A1: Space Isolation
-- ===========================================================================

theorem A1_space_isolation
    (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
     cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
     cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep
     cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls
     conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
     space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op
     now_ms lease_exp : Int)
    (hcd : inFix61 caller_dom) (hcs : inFix61 cap_space) (hts : inFix61 target_space)
    (hcoi : inFix61 cap_obj_id) (htoi : inFix61 target_obj_id) (hcgr : inFix61 cap_grantor)
    (hcpe : inFix61 cap_pol_ep) (hope : inFix61 obj_pol_ep) (hcty : inFix61 cap_types)
    (hcfl : inFix61 cap_flags) (hcmc : inFix61 cap_max_cls) (hcc : inFix61 conf_cls)
    (hse : inFix61 sealed) (hoo : inFix61 obj_owner) (hso : inFix61 scope_ok) :
    (os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space
      cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags
      cap_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
      space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp = true ->
      cap_space = target_space /\ 1 <= cap_space /\ cap_space <= ACC_MAX_ID) /\
    (os_acc_entry_visible_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space
      cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks
      cap_flags cap_max_cls conf_cls sealed obj_owner obj_type old_sinks scope_ok now_ms lease_exp = true ->
      cap_space = target_space /\ 1 <= cap_space /\ cap_space <= ACC_MAX_ID) := by
  constructor
  . intro h
    unfold os_acc_fs_allowed_core_typed at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ _ hc
    have e := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hc
    exact And.intro e.2.2.1 (And.intro e.1 e.2.1)
  . intro h
    unfold os_acc_entry_visible_core_typed at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ _ hc
    have e := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hc
    exact And.intro e.2.2.1 (And.intro e.1 e.2.1)

-- ===========================================================================
-- A2: Sensitive Owner Only (conf_cls = 3)
-- ===========================================================================

theorem A2_sensitive_owner_only (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil
    obj_owner obj_type scope_ok req_op req_sink now_ms lease_exp : Int) (hcd : inFix61 caller_dom)
    (hcs : inFix61 cap_space) (hts : inFix61 target_space) (hcoi : inFix61 cap_obj_id) (htoi : inFix61 target_obj_id)
    (hcgr : inFix61 cap_grantor) (hcpe : inFix61 cap_pol_ep) (hope : inFix61 obj_pol_ep) (hcty : inFix61 cap_types)
    (hcfl : inFix61 cap_flags) (hcmc : inFix61 cap_max_cls) (hcc : inFix61 conf_cls) (hse : inFix61 sealed)
    (hoo : inFix61 obj_owner) (hso : inFix61 scope_ok) (hcls3 : conf_cls = 3) : (os_acc_fs_allowed_core_typed cap_active
    obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep
    live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types
    cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
    space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp = true \/
    os_acc_entry_visible_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    obj_owner obj_type old_sinks scope_ok now_ms lease_exp = true \/ os_acc_flow_allowed_core_typed cap_active
    obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep
    live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks
    cap_types cap_flags cap_max_cls conf_cls sealed old_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type
    old_sinks scope_ok req_sink now_ms lease_exp = true) -> caller_dom = obj_owner /\ 1 <= caller_dom /\ caller_dom <=
    ACC_MAX_ID := by
  intro hdisj
  have hcommon : os_acc_obj_common_ok_typed caller_dom cap_space target_space cap_obj_id target_obj_id cap_grantor
      cap_pol_ep obj_pol_ep cap_types cap_flags cap_max_cls conf_cls sealed obj_owner scope_ok = true := by
    rcases hdisj with hfs | hvis | hfl; unfold os_acc_fs_allowed_core_typed at hfs
    (iterate 3 split at hfs <;> try contradiction); assumption; unfold os_acc_entry_visible_core_typed at hvis
    (iterate 3 split at hvis <;> try contradiction); assumption; unfold os_acc_flow_allowed_core_typed at hfl
    (iterate 3 split at hfl <;> try contradiction); assumption
  have e := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hcommon
  have heq : caller_dom = obj_owner := e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcls3
  refine (.intro heq (.intro ?_ ?_)); rw [heq]; exact e.2.2.2.2.2.2.2.2.2.1; rw [heq]; exact e.2.2.2.2.2.2.2.2.2.2.1

-- ===========================================================================
-- A3: Non-Exfiltration and Write-Down Prevention (clauses a..i)
-- ===========================================================================

theorem A3_non_exfil_and_write_down (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls
    new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner
    obj_type scope_ok req_op req_sink now_ms lease_exp : Int) (hcd : inFix61 caller_dom) (hcop : inFix61 cap_ops)
    (hcsk : inFix61 cap_sinks) (hcmc : inFix61 cap_max_cls) (hcc : inFix61 conf_cls) (hse : inFix61 sealed)
    (hnc : inFix61 new_cls) (hns : inFix61 new_sealed) (hos : inFix61 old_sinks) (hnsk : inFix61 new_sinks)
    (hof : inFix61 old_foreign) (hnf : inFix61 new_foreign) (hsmc : inFix61 space_min_cls) (hdh : inFix61 dom_hwm)
    (hdf : inFix61 dom_fhwm) (hdsc : inFix61 dom_sinks_ceil) (hoo : inFix61 obj_owner) (hro : inFix61 req_op)
    (hrs : inFix61 req_sink) :
    let flowRes := os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner
      caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id
      target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed
      old_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type old_sinks scope_ok req_sink now_ms lease_exp
    let fsRes := os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
      cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls
      new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner
      obj_type scope_ok req_op now_ms lease_exp
    (conf_cls = 3 /\ (req_sink = 4 \/ req_sink = 8 \/ req_sink = 16 \/ req_sink = 32) -> flowRes = false) /\
      (conf_cls = 2 /\ (req_sink = 16 \/ req_sink = 32) -> flowRes = false) /\
      ((dom_hwm >= 3 \/ dom_fhwm >= 2 \/ (old_foreign = 1 /\ conf_cls >= 2)) /\
      (req_sink = 4 \/ req_sink = 8 \/ req_sink = 16 \/ req_sink = 32) -> flowRes = false) /\
      (dom_hwm = 2 /\ (req_sink = 16 \/ req_sink = 32) -> flowRes = false) /\ (dom_hwm >= 2 /\
      (((req_op = 2 \/ req_op = 4) /\ new_cls < dom_hwm) \/ (req_op = 8 /\ conf_cls < dom_hwm)) -> fsRes = false) /\
      (req_op = 2 /\ new_cls >= 2 /\ Not (caller_dom = obj_owner) -> fsRes = false) /\
      (((req_op = 2 \/ req_op = 4) /\ Not (aFxAndInt new_sinks (aFxAndInt old_sinks dom_sinks_ceil) = new_sinks)) \/
      ((req_op = 2 \/ req_op = 4) /\ dom_fhwm >= 2 /\ Not (new_foreign = 1)) \/ (req_op = 2 /\ old_foreign = 1 /\ Not
      (new_foreign = 1)) -> fsRes = false) /\ (conf_cls = 2 /\ Not (caller_dom = obj_owner) /\
      (req_sink = 4 \/ req_sink = 8 \/ req_sink = 16 \/ req_sink = 32) -> flowRes = false) /\
      (req_op = 2 /\ new_cls < conf_cls -> fsRes = false) := by
  dsimp only
  have hflow_elim : os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot
      cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
      cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep
      cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed old_foreign
      dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type old_sinks scope_ok req_sink now_ms lease_exp = true ->
      os_acc_sink_gate_ok_typed cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink = true /\
      os_acc_flow_obj_ok_typed caller_dom obj_owner conf_cls old_foreign cap_ops old_sinks req_sink = true := by
    intro hf; unfold os_acc_flow_allowed_core_typed at hf; (iterate 5 split at hf <;> try contradiction)
    rename_i _ _ _ _ hsg; exact .intro hsg hf
  have hfs_elim : os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot
      cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
      cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep
      cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls new_sealed
      old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil
      obj_owner obj_type scope_ok req_op now_ms lease_exp = true ->
      os_acc_fs_op_ok_typed caller_dom obj_owner conf_cls sealed cap_ops cap_sinks cap_flags
        cap_max_cls new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
        space_min_cls dom_hwm dom_fhwm dom_sinks_ceil req_op = true := by
    intro hf; unfold os_acc_fs_allowed_core_typed at hf; (iterate 4 split at hf <;> try contradiction); exact hf
  have hfo := fun h => flow_obj_ok_elim hcd hoo hcc hof hcop hos hrs (hflow_elim h).2
  have hsg := fun h => sink_gate_ok_elim hcsk hdh hdf hdsc hrs (hflow_elim h).1
  have heo := fun h => fs_op_ok_elim hcd hoo hcc hse hcop hcsk hcmc hnc hns hos hnsk hof hnf hsmc hdh hdf hdsc hro
    (hfs_elim h)
  refine .intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_)))))))
  all_goals intro hq; refine Bool.eq_false_iff.mpr fun h => ?_
  have := (hfo h).2.2.2.2.2.2.2.1 hq.1; omega; have := (hfo h).2.2.2.2.2.2.2.2.1 hq.1; omega
  rcases hq.1 with h3 | h2f | hfc; have := (hsg h).2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl h3); omega
  have := (hsg h).2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr h2f); omega
  have := (hfo h).2.2.2.2.2.2.2.2.2.1 (.intro hfc.2 hfc.1); omega
  have := (hsg h).2.2.2.2.2.2.2.2.2.2.2.2 hq.1; omega; rcases hq.2 with hr | hr
  have := (heo h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.1; omega
  have := (heo h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hr.1; omega
  exact absurd (((heo h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hq.1).2.2 hq.2.1) hq.2.2
  rcases hq with hr | hr | hr
  exact absurd ((heo h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.1).2.2.2.1 hr.2
  exact absurd (((heo h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.1).2.2.2.2 hr.2.1) hr.2.2
  exact absurd (((heo h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.1).2.1 hr.2.1) hr.2.2
  have := (hfo h).2.2.2.2.2.2.2.2.2.2 (.intro hq.1 hq.2.1); omega
  have := (heo h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hq.1; omega

-- ===========================================================================
-- A4: Sealed Immutability
-- ===========================================================================

theorem A4_sealed_immutable (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor
    cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls new_sealed old_sinks
    new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op
    now_ms lease_exp : Int) (hcd : inFix61 caller_dom) (hcop : inFix61 cap_ops) (hcsk : inFix61 cap_sinks)
    (hcmc : inFix61 cap_max_cls) (hcc : inFix61 conf_cls) (hse : inFix61 sealed) (hnc : inFix61 new_cls)
    (hns : inFix61 new_sealed) (hos : inFix61 old_sinks) (hnsk : inFix61 new_sinks) (hof : inFix61 old_foreign)
    (hnf : inFix61 new_foreign) (hsmc : inFix61 space_min_cls) (hdh : inFix61 dom_hwm) (hdf : inFix61 dom_fhwm)
    (hdsc : inFix61 dom_sinks_ceil) (hoo : inFix61 obj_owner) (hro : inFix61 req_op) (hseal : sealed = 1 \/ new_sealed =
    1) (hmut : req_op = 2 \/ req_op = 4 \/ req_op = 8) : os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive
    cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space
    target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags
    cap_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm
    dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_; unfold os_acc_fs_allowed_core_typed at h
  (iterate 4 split at h <;> try contradiction)
  have eo := fs_op_ok_elim hcd hoo hcc hse hcop hcsk hcmc hnc hns hos hnsk hof hnf hsmc hdh hdf hdsc hro h
  (have xq4330 := eo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmut; cases xq4330; rename_i hs0 hns0); exfalso
  rcases hseal with h1 | h2; rw [hs0] at h1; contradiction; rw [hns0] at h2; contradiction

-- ===========================================================================
-- A5: Epoch Revocation and Object Erasure
-- ===========================================================================

theorem A5_epoch_revoke_and_erasure (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil
    obj_owner obj_type scope_ok req_op req_sink s_oneshot slot_active quarantined now_ms lease_exp : Int)
    (hca : inFix61 cap_active) (hoe : inFix61 obj_erased) (haa : inFix61 anc_alive) (hcb : inFix61 cap_boot)
    (hlb : inFix61 live_boot) (hco : inFix61 cap_owner) (hcd : inFix61 caller_dom) (hcg : inFix61 cap_gen)
    (hlg : inFix61 caller_gen) (hcoe : inFix61 cap_obj_ep) (hloe : inFix61 live_obj_ep) (hcse : inFix61 cap_slot_ep)
    (hlse : inFix61 live_slot_ep) (hso1 : inFix61 s_oneshot) (hsa : inFix61 slot_active) (hcpe : inFix61 cap_pol_ep)
    (hope : inFix61 obj_pol_ep) (hso : inFix61 scope_ok) (hq : inFix61 quarantined) (hnm : inFix61 now_ms)
    (hle : inFix61 lease_exp) : ((Not (cap_obj_ep = live_obj_ep) \/ Not (cap_slot_ep = live_slot_ep) \/ Not
    (cap_active = 1)) -> os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner
    caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id
    target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil
    obj_owner obj_type scope_ok req_op now_ms lease_exp = false /\ os_acc_entry_visible_core_typed cap_active obj_erased
    anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
    cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types
    cap_sinks cap_flags cap_max_cls conf_cls sealed obj_owner obj_type old_sinks scope_ok now_ms lease_exp = false /\
    os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed old_foreign
    dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type old_sinks scope_ok req_sink now_ms lease_exp = false /\
    os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms
    lease_exp = false) /\ (Not (obj_erased = 0) -> os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot
    live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space
    target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags
    cap_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm
    dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp = false /\
    os_acc_entry_visible_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    obj_owner obj_type old_sinks scope_ok now_ms lease_exp = false /\ os_acc_flow_allowed_core_typed cap_active
    obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep
    live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks
    cap_types cap_flags cap_max_cls conf_cls sealed old_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type
    old_sinks scope_ok req_sink now_ms lease_exp = false /\ os_acc_stream_chunk_ok_typed obj_erased anc_alive s_oneshot
    slot_active cap_slot_ep live_slot_ep cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep
    live_obj_ep cap_pol_ep obj_pol_ep scope_ok quarantined now_ms lease_exp = false) := by
  (have hz : inFix61 0 := by unfold inFix61; omega); constructor; intro hbad
  have hlc : os_acc_lifecycle_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
      caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; have e := lifecycle_ok_elim hca hoe haa hcb hlb hco hcd hcg hlg hcoe hloe
        hcse hlse h; rcases hbad with h1 | h2 | h3; exact absurd e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1; exact absurd
        e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2; exact absurd e.1 h3
  have hlc0 : os_acc_lifecycle_ok_typed cap_active 0 anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
      caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; have e := lifecycle_ok_elim hca hz haa hcb hlb hco hcd hcg hlg hcoe hloe
        hcse hlse h; rcases hbad with h1 | h2 | h3; exact absurd e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1; exact absurd
        e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2; exact absurd e.1 h3
  refine (.intro ?_ (.intro ?_ (.intro ?_ ?_))); unfold os_acc_fs_allowed_core_typed; simp only [hlc]; rfl; unfold
      os_acc_entry_visible_core_typed; simp only [hlc]; rfl; unfold os_acc_flow_allowed_core_typed; simp only [hlc];
      rfl; unfold os_acc_egress_allowed_core_typed; simp only [hlc0]; rfl; intro hne
  have hlc : os_acc_lifecycle_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
      caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    have e := lifecycle_ok_elim hca hoe haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse h; exact absurd e.2.1 hne
  refine (.intro ?_ (.intro ?_ (.intro ?_ ?_))); unfold os_acc_fs_allowed_core_typed; simp only [hlc]; rfl; unfold
      os_acc_entry_visible_core_typed; simp only [hlc]; rfl; unfold os_acc_flow_allowed_core_typed; simp only [hlc];
      rfl; refine Bool.eq_false_iff.mpr fun h => ?_; have e := stream_chunk_ok_elim hoe haa hso1 hsa hcse hlse hcb hlb
      hco hcd hcg hlg hcoe hloe hcpe hope hso hq hnm hle h; exact absurd e.2.1 hne

-- ===========================================================================
-- A6: Stale Generation, Boot ID, or Owner Mismatch Denied
-- ===========================================================================

theorem A6_stale_gen_or_boot_denied (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil
    obj_owner obj_type scope_ok req_op req_sink s_oneshot slot_active quarantined now_ms lease_exp : Int)
    (hca : inFix61 cap_active) (hoe : inFix61 obj_erased) (haa : inFix61 anc_alive) (hcb : inFix61 cap_boot)
    (hlb : inFix61 live_boot) (hco : inFix61 cap_owner) (hcd : inFix61 caller_dom) (hcg : inFix61 cap_gen)
    (hlg : inFix61 caller_gen) (hcoe : inFix61 cap_obj_ep) (hloe : inFix61 live_obj_ep) (hcse : inFix61 cap_slot_ep)
    (hlse : inFix61 live_slot_ep) (hso1 : inFix61 s_oneshot) (hsa : inFix61 slot_active) (hcpe : inFix61 cap_pol_ep)
    (hope : inFix61 obj_pol_ep) (hso : inFix61 scope_ok) (hq : inFix61 quarantined) (hnm : inFix61 now_ms)
    (hle : inFix61 lease_exp) (hbad : Not (cap_gen = caller_gen) \/ Not (cap_boot = live_boot) \/ Not
    (cap_owner = caller_dom)) : os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot
    cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space
    cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls
    conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm
    dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp = false /\ os_acc_entry_visible_core_typed
    cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep
    cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops
    req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed obj_owner obj_type old_sinks scope_ok now_ms
    lease_exp = false /\ os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner
    caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id
    target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed
    old_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type old_sinks scope_ok req_sink now_ms lease_exp =
    false /\ os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms
    lease_exp = false /\ os_acc_stream_chunk_ok_typed obj_erased anc_alive s_oneshot slot_active cap_slot_ep
    live_slot_ep cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_pol_ep obj_pol_ep
    scope_ok quarantined now_ms lease_exp = false := by
  have hz : inFix61 0 := by unfold inFix61; omega
  have hlc : os_acc_lifecycle_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
      caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    have e := lifecycle_ok_elim hca hoe haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse h; rcases hbad with h1 | h2 | h3
    exact absurd e.2.2.2.2.2.2.2.2.2.2.2.1 h1; exact absurd e.2.2.2.2.2.1 h2; exact absurd e.2.2.2.2.2.2.2.2.1 h3
  have hlc0 : os_acc_lifecycle_ok_typed cap_active 0 anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
      caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    have e := lifecycle_ok_elim hca hz haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse h; rcases hbad with h1 | h2 | h3
    exact absurd e.2.2.2.2.2.2.2.2.2.2.2.1 h1; exact absurd e.2.2.2.2.2.1 h2; exact absurd e.2.2.2.2.2.2.2.2.1 h3
  refine (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_)))); unfold os_acc_fs_allowed_core_typed; simp only [hlc]; rfl;
      unfold os_acc_entry_visible_core_typed; simp only [hlc]; rfl; unfold os_acc_flow_allowed_core_typed; simp only
      [hlc]; rfl; unfold os_acc_egress_allowed_core_typed; simp only [hlc0]; rfl; refine Bool.eq_false_iff.mpr
      fun h => ?_; have e := stream_chunk_ok_elim hoe haa hso1 hsa hcse hlse hcb hlb hco hcd hcg hlg hcoe hloe hcpe hope
      hso hq hnm hle h; rcases hbad with h1 | h2 | h3; exact absurd e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1; exact
      absurd e.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2; exact absurd e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3

-- ===========================================================================
-- A7: Monotonic Capability Derivation
-- ===========================================================================

theorem A7_derive_monotonic (p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner p_gen caller_gen p_obj_ep
    live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id p_kind c_kind c_scoped t_obj_exists t_obj_owner
    t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls
    p_lease p_depth c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep scope_narrow_ok dom_slots
    target_untrusted now_ms : Int) (h1 : inFix61 p_active) (h2 : inFix61 p_anc_alive) (h3 : inFix61 p_boot)
    (h4 : inFix61 live_boot) (h5 : inFix61 p_owner) (h6 : inFix61 caller_dom) (h7 : inFix61 c_owner)
    (h8 : inFix61 p_gen) (h9 : inFix61 caller_gen) (h10 : inFix61 p_obj_ep) (h11 : inFix61 live_obj_ep)
    (h12 : inFix61 p_slot_ep) (h13 : inFix61 live_slot_ep) (h14 : inFix61 p_space) (h15 : inFix61 c_space)
    (h16 : inFix61 p_obj_id) (h17 : inFix61 c_obj_id) (h18 : inFix61 p_kind) (h19 : inFix61 c_kind)
    (h20 : inFix61 c_scoped) (h21 : inFix61 t_obj_exists) (h22 : inFix61 t_obj_owner) (h23 : inFix61 t_obj_cls)
    (h24 : inFix61 t_obj_type) (h25 : inFix61 t_obj_pol_ep) (h26 : inFix61 t_obj_foreign) (h27 : inFix61 c_grantor)
    (h28 : inFix61 c_pol_ep) (h29 : inFix61 p_ops) (h30 : inFix61 p_types) (h31 : inFix61 p_sinks)
    (h32 : inFix61 p_meta) (h33 : inFix61 p_flags) (h34 : inFix61 p_max_cls) (h35 : inFix61 p_lease)
    (h36 : inFix61 p_depth) (h37 : inFix61 c_ops) (h38 : inFix61 c_types) (h39 : inFix61 c_sinks) (h40 : inFix61 c_meta)
    (h41 : inFix61 c_flags) (h42 : inFix61 c_max_cls) (h43 : inFix61 c_lease) (h44 : inFix61 c_depth)
    (h45 : inFix61 c_obj_ep) (h46 : inFix61 scope_narrow_ok) (h47 : inFix61 dom_slots) (h49 : inFix61 now_ms)
    (hok : os_acc_derive_allowed_core_typed p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner p_gen
    caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id p_kind c_kind c_scoped
    t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign c_grantor c_pol_ep p_ops p_types p_sinks
    p_meta p_flags p_max_cls p_lease p_depth c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep
    scope_narrow_ok dom_slots target_untrusted now_ms = true) : p_active = 1 /\ p_anc_alive = 1 /\ p_boot = live_boot /\
    p_owner = caller_dom /\ p_gen = caller_gen /\ p_obj_ep = live_obj_ep /\ p_slot_ep = live_slot_ep /\
    (p_lease = 0 \/ (1 <= now_ms /\ now_ms <= p_lease)) /\ dom_slots < 128 /\ p_depth < 8 /\ c_depth = p_depth + 1 /\
    c_space = p_space /\ c_obj_ep = p_obj_ep /\ p_flags = 0 /\ 0 <= p_kind /\ p_kind <= 2 /\ 0 <= c_kind /\ c_kind <=
    2 /\ c_kind >= p_kind /\ (c_scoped = 1 -> c_kind >= 1) /\ (aFxAndInt c_flags 2 = 2 <-> c_kind = 2) /\
    (aFxAndInt c_flags 2 = 0 -> c_pol_ep = 1) /\ (aFxAndInt c_meta 4 = 4 -> p_kind = 0 /\ c_kind = 0 /\ aFxAndInt p_meta
    5 = 5) /\ scope_narrow_ok = 1 /\ aFxAndInt c_ops p_ops = c_ops /\ aFxAndInt c_types p_types = c_types /\ aFxAndInt
    c_sinks p_sinks = c_sinks /\ aFxAndInt c_meta p_meta = c_meta /\ c_max_cls <= p_max_cls /\
    (p_lease = 0 \/ (1 <= c_lease /\ c_lease <= p_lease)) := by
  unfold os_acc_derive_allowed_core_typed at hok; (iterate 5 split at hok <;> try contradiction); rename_i hlc hle hsh
      hmk htg; (have hz : inFix61 0 := by unfold inFix61; omega); have el := lifecycle_ok_elim h1 hz h2 h3 h4 h5 h6 h8
      h9 h10 h11 h12 h13 hlc; have els := lease_ok_elim h49 h35 hle; have es := derive_shape_ok_elim h14 h15 h16 h18 h19
      h20 h33 h41 h36 h44 h10 h45 h47 h46 h7 h27 h6 h35 h43 hsh; have em := derive_masks_ok_elim h29 h30 h31 h32 h34 h37
      h38 h39 h40 h42 h18 h19 hmk; have et := derive_target_ok_elim h6 h7 h17 h28 h21 h22 h23 h24 h25 h26 h34 htg
  refine (.intro el.1 (.intro el.2.2.1 (.intro el.2.2.2.2.2.1 (.intro el.2.2.2.2.2.2.2.2.1
      (.intro el.2.2.2.2.2.2.2.2.2.2.2.1 (.intro el.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.intro el.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.intro els.2.2.2.2
      (.intro ?_ (.intro ?_ (.intro es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.intro es.2.2.1 (.intro es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.intro es.2.2.2.2.1
      (.intro es.2.2.2.2.2.1 (.intro es.2.2.2.2.2.2.1 (.intro es.2.2.2.2.2.2.2.1 (.intro es.2.2.2.2.2.2.2.2.1
      (.intro es.2.2.2.2.2.2.2.2.2.1 (.intro es.2.2.2.2.2.2.2.2.2.2.2.1 (.intro es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.intro ?_ (.intro em.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (.intro es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.intro em.2.2.2.2.1 (.intro em.2.2.2.2.2.2.2.2.2.1
      (.intro em.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.intro em.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.intro em.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))))))))))))))))))))
  have hds := es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hpd := es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega; intro hf0; exact (et.2.2.2.2.2.2.1 (by omega)).2.2.2.2.2.2.2

-- ===========================================================================
-- A8: Untrusted and Oneshot Confinement
-- ===========================================================================

theorem A8_untrusted_and_oneshot_confinement (p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner p_gen
    caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id p_kind c_kind c_scoped
    t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign c_grantor c_pol_ep p_ops p_types p_sinks
    p_meta p_flags p_max_cls p_lease p_depth c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep
    scope_narrow_ok dom_slots target_untrusted now_ms : Int) (h40 : inFix61 c_meta) (h41 : inFix61 c_flags)
    (h48 : inFix61 target_untrusted) (hok : os_acc_derive_allowed_core_typed p_active p_anc_alive p_boot live_boot
    p_owner caller_dom c_owner p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id
    c_obj_id p_kind c_kind c_scoped t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign c_grantor
    c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls p_lease p_depth c_ops c_types c_sinks c_meta c_flags
    c_max_cls c_lease c_depth c_obj_ep scope_narrow_ok dom_slots target_untrusted now_ms = true) :
    ((target_untrusted = 1 \/ Not (c_flags = 0)) -> c_meta = 0) /\ (target_untrusted = 1 -> aFxAndInt c_sinks 16 = 0 /\
    aFxAndInt c_sinks 32 = 0 /\ aFxAndInt c_flags 4 = 4 /\ (Not (aFxAndInt c_ops 14 = 0) -> aFxAndInt c_flags 1 = 1) /\
    (Not (aFxAndInt c_ops 10 = 0) -> aFxAndInt c_flags 2 = 2)) := by
  unfold os_acc_derive_allowed_core_typed at hok; (iterate 5 split at hok <;> try contradiction)
  have ec := derive_confine_ok_elim h48 h41 h40 hok; exact (.intro ec.2.1 ec.2.2)

-- ===========================================================================
-- A9: Deny-by-Default & Exhaustive Per-Parameter Bounds (Roots 6..16)
-- ===========================================================================

theorem A9a_lease_bounds (now_ms lease_exp : Int) (hnow : inFix61 now_ms) (hlease : inFix61 lease_exp)
    (hbad : now_ms < 0 \/ now_ms > ACC_MAX_ID \/ lease_exp < 0 \/ lease_exp > ACC_MAX_ID \/
    (lease_exp > 0 /\ (now_ms < 1 \/ now_ms > lease_exp))) : os_acc_lease_ok_typed now_ms lease_exp = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_; have e := lease_ok_elim hnow hlease h; omega

theorem A9b_lifecycle_bounds (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep : Int) (h1 : inFix61 cap_active) (h2 : inFix61 obj_erased)
    (h3 : inFix61 anc_alive) (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot) (h6 : inFix61 cap_owner)
    (h7 : inFix61 caller_dom) (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen) (h10 : inFix61 cap_obj_ep)
    (h11 : inFix61 live_obj_ep) (h12 : inFix61 cap_slot_ep) (h13 : inFix61 live_slot_ep)
    (hbad : Not (cap_active = 1) \/ Not (obj_erased = 0) \/ Not (anc_alive = 1) \/ cap_boot < 1 \/ cap_boot >
    ACC_MAX_ID \/ live_boot < 1 \/ live_boot > ACC_MAX_ID \/ cap_owner < 1 \/ cap_owner > ACC_MAX_ID \/ caller_dom <
    1 \/ caller_dom > ACC_MAX_ID \/ cap_gen < 1 \/ cap_gen > ACC_MAX_ID \/ caller_gen < 1 \/ caller_gen > ACC_MAX_ID \/
    cap_obj_ep < 1 \/ cap_obj_ep > ACC_MAX_ID \/ live_obj_ep < 1 \/ live_obj_ep > ACC_MAX_ID \/ cap_slot_ep < 1 \/
    cap_slot_ep > ACC_MAX_ID \/ live_slot_ep < 1 \/ live_slot_ep > ACC_MAX_ID) : os_acc_lifecycle_ok_typed cap_active
    obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep
    live_slot_ep = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_; have e := lifecycle_ok_elim h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h
  exfalso; omega

theorem A9c_entry_visible_bounds (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    obj_owner obj_type obj_sinks scope_ok now_ms lease_exp : Int) (hca : inFix61 cap_active) (hoe : inFix61 obj_erased)
    (haa : inFix61 anc_alive) (hcb : inFix61 cap_boot) (hlb : inFix61 live_boot) (hco : inFix61 cap_owner)
    (hcd : inFix61 caller_dom) (hcg : inFix61 cap_gen) (hlg : inFix61 caller_gen) (hcoe : inFix61 cap_obj_ep)
    (hloe : inFix61 live_obj_ep) (hcse : inFix61 cap_slot_ep) (hlse : inFix61 live_slot_ep) (hcs : inFix61 cap_space)
    (hts : inFix61 target_space) (hcoi : inFix61 cap_obj_id) (htoi : inFix61 target_obj_id) (hcgr : inFix61 cap_grantor)
    (hcpe : inFix61 cap_pol_ep) (hope : inFix61 obj_pol_ep) (hcop : inFix61 cap_ops) (hrom : inFix61 req_ops_mask)
    (hcty : inFix61 cap_types) (hcsk : inFix61 cap_sinks) (hcfl : inFix61 cap_flags) (hcmc : inFix61 cap_max_cls)
    (hcc : inFix61 conf_cls) (hse : inFix61 sealed) (hoo : inFix61 obj_owner) (hot : inFix61 obj_type)
    (hos : inFix61 obj_sinks) (hso : inFix61 scope_ok) (hnm : inFix61 now_ms) (hle : inFix61 lease_exp)
    (hbad : conf_cls < 0 \/ conf_cls > 3 \/ (Not (sealed = 0) /\ Not (sealed = 1)) \/ Not (singleType obj_type) \/ Not
    (scope_ok = 1) \/ cap_types < 1 \/ cap_types > 4095 \/ cap_ops < 0 \/ cap_ops > 63 \/ cap_sinks < 0 \/ cap_sinks >
    63 \/ obj_sinks < 0 \/ obj_sinks > 63 \/ Not (aFxAndInt cap_sinks 1 = 1) \/ Not (aFxAndInt obj_sinks 1 = 1) \/
    (Not (req_ops_mask = 1) /\ Not (req_ops_mask = 33)) \/ cap_flags < 0 \/ cap_flags > 7 \/ cap_max_cls < 0 \/
    cap_max_cls > 3 \/ now_ms < 0 \/ now_ms > ACC_MAX_ID \/ lease_exp < 0 \/ lease_exp > ACC_MAX_ID \/
    (Not (aFxAndInt cap_flags 2 = 2) /\ Not (cap_obj_id = 0)) \/ target_obj_id < 1 \/ target_obj_id > ACC_MAX_ID \/
    cap_space < 1 \/ cap_space > ACC_MAX_ID \/ target_space < 1 \/ target_space > ACC_MAX_ID \/ cap_grantor < 1 \/
    cap_grantor > ACC_MAX_ID \/ cap_pol_ep < 1 \/ cap_pol_ep > ACC_MAX_ID \/ obj_pol_ep < 1 \/ obj_pol_ep >
    ACC_MAX_ID \/ obj_owner < 1 \/ obj_owner > ACC_MAX_ID \/ cap_boot < 1 \/ cap_boot > ACC_MAX_ID \/ live_boot < 1 \/
    live_boot > ACC_MAX_ID \/ cap_owner < 1 \/ cap_owner > ACC_MAX_ID \/ caller_dom < 1 \/ caller_dom > ACC_MAX_ID \/
    cap_gen < 1 \/ cap_gen > ACC_MAX_ID \/ caller_gen < 1 \/ caller_gen > ACC_MAX_ID \/ cap_obj_ep < 1 \/ cap_obj_ep >
    ACC_MAX_ID \/ live_obj_ep < 1 \/ live_obj_ep > ACC_MAX_ID \/ cap_slot_ep < 1 \/ cap_slot_ep > ACC_MAX_ID \/
    live_slot_ep < 1 \/ live_slot_ep > ACC_MAX_ID) : os_acc_entry_visible_core_typed cap_active obj_erased anc_alive
    cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space
    target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks
    cap_flags cap_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms lease_exp = false := by
  cases h : os_acc_entry_visible_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space
      cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks
      cap_flags cap_max_cls conf_cls sealed obj_owner obj_type obj_sinks scope_ok now_ms lease_exp
  . rfl
  . unfold os_acc_entry_visible_core_typed at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hlc hl hc ht
    have elc := lifecycle_ok_elim hca hoe haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse hlc
    have el := lease_ok_elim hnm hle hl
    have ec := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hc
    have et := obj_target_ok_elim htoi hot ht
    have em := visible_mode_ok_elim hcd hoo hcc hcop hrom hcsk hos h
    rcases hbad with b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b
    . exfalso; omega
    . exfalso; omega
    . exfalso; rcases ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h0 | h1; exact b.1 h0; exact b.2 h1
    . exact absurd et.2.2.1 b
    . exact absurd ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exact absurd em.2.2.2.2.2.2.2.2.1 b
    . exact absurd em.2.2.2.2.2.2.2.2.2.1 b
    . exfalso; rcases em.1 with h1 | h33; exact b.1 h1; exact b.2 h33
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega
    . exact absurd (ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b.1) b.2
    . exfalso; omega
    . exfalso; omega
    . exfalso; omega

theorem A9d_fs_bounds (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor
    cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls new_sealed old_sinks
    new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op
    now_ms lease_exp : Int) (hca : inFix61 cap_active) (hoe : inFix61 obj_erased) (haa : inFix61 anc_alive)
    (hcb : inFix61 cap_boot) (hlb : inFix61 live_boot) (hco : inFix61 cap_owner) (hcd : inFix61 caller_dom)
    (hcg : inFix61 cap_gen) (hlg : inFix61 caller_gen) (hcoe : inFix61 cap_obj_ep) (hloe : inFix61 live_obj_ep)
    (hcse : inFix61 cap_slot_ep) (hlse : inFix61 live_slot_ep) (hcs : inFix61 cap_space) (hts : inFix61 target_space)
    (hcoi : inFix61 cap_obj_id) (htoi : inFix61 target_obj_id) (hcgr : inFix61 cap_grantor) (hcpe : inFix61 cap_pol_ep)
    (hope : inFix61 obj_pol_ep) (hcop : inFix61 cap_ops) (hcty : inFix61 cap_types) (hcsk : inFix61 cap_sinks)
    (hcfl : inFix61 cap_flags) (hcmc : inFix61 cap_max_cls) (hcc : inFix61 conf_cls) (hse : inFix61 sealed)
    (hnc : inFix61 new_cls) (hns : inFix61 new_sealed) (hos : inFix61 old_sinks) (hnsk : inFix61 new_sinks)
    (hof : inFix61 old_foreign) (hnf : inFix61 new_foreign) (hsmc : inFix61 space_min_cls) (hdh : inFix61 dom_hwm)
    (hdf : inFix61 dom_fhwm) (hdsc : inFix61 dom_sinks_ceil) (hoo : inFix61 obj_owner) (hot : inFix61 obj_type)
    (hso : inFix61 scope_ok) (hro : inFix61 req_op) (hnm : inFix61 now_ms) (hle : inFix61 lease_exp)
    (hbad : Not (singleBit6 req_op) \/ (req_op = 1 /\ (Not (aFxAndInt cap_sinks 1 = 1) \/ Not
    (aFxAndInt old_sinks 1 = 1))) \/ (target_obj_id = 0 /\ (req_op = 1 \/ req_op = 4 \/ req_op = 32 \/ Not
    (obj_type = 0))) \/ (Not (target_obj_id = 0) /\ (target_obj_id < 1 \/ target_obj_id > ACC_MAX_ID \/ Not
    (singleType obj_type))) \/ (Not (aFxAndInt cap_flags 2 = 2) /\ Not (cap_obj_id = 0)) \/ cap_ops < 0 \/ cap_ops >
    63 \/ cap_sinks < 0 \/ cap_sinks > 63 \/ old_sinks < 0 \/ old_sinks > 63 \/ new_sinks < 0 \/ new_sinks > 63 \/
    dom_sinks_ceil < 0 \/ dom_sinks_ceil > 63 \/ new_cls < 0 \/ new_cls > 3 \/ space_min_cls < 0 \/ space_min_cls > 3 \/
    (Not (new_sealed = 0) /\ Not (new_sealed = 1)) \/ (Not (old_foreign = 0) /\ Not (old_foreign = 1)) \/
    (Not (new_foreign = 0) /\ Not (new_foreign = 1)) \/ dom_hwm < 0 \/ dom_hwm > 4 \/ dom_fhwm < 0 \/ dom_fhwm > 4 \/
    conf_cls < 0 \/ conf_cls > 3 \/ (Not (sealed = 0) /\ Not (sealed = 1)) \/ Not (scope_ok = 1) \/ cap_types < 1 \/
    cap_types > 4095 \/ cap_flags < 0 \/ cap_flags > 7 \/ cap_max_cls < 0 \/ cap_max_cls > 3 \/ now_ms < 0 \/ now_ms >
    ACC_MAX_ID \/ lease_exp < 0 \/ lease_exp > ACC_MAX_ID \/ cap_space < 1 \/ cap_space > ACC_MAX_ID \/ target_space <
    1 \/ target_space > ACC_MAX_ID \/ cap_grantor < 1 \/ cap_grantor > ACC_MAX_ID \/ cap_pol_ep < 1 \/ cap_pol_ep >
    ACC_MAX_ID \/ obj_pol_ep < 1 \/ obj_pol_ep > ACC_MAX_ID \/ obj_owner < 1 \/ obj_owner > ACC_MAX_ID \/ cap_boot <
    1 \/ cap_boot > ACC_MAX_ID \/ live_boot < 1 \/ live_boot > ACC_MAX_ID \/ cap_owner < 1 \/ cap_owner > ACC_MAX_ID \/
    caller_dom < 1 \/ caller_dom > ACC_MAX_ID \/ cap_gen < 1 \/ cap_gen > ACC_MAX_ID \/ caller_gen < 1 \/ caller_gen >
    ACC_MAX_ID \/ cap_obj_ep < 1 \/ cap_obj_ep > ACC_MAX_ID \/ live_obj_ep < 1 \/ live_obj_ep > ACC_MAX_ID \/
    cap_slot_ep < 1 \/ cap_slot_ep > ACC_MAX_ID \/ live_slot_ep < 1 \/ live_slot_ep > ACC_MAX_ID) :
    os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed new_cls
    new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner
    obj_type scope_ok req_op now_ms lease_exp = false := by
  cases h : os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space
      cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags
      cap_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
      space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp
  . rfl
  . unfold os_acc_fs_allowed_core_typed at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hlc hl hc ht
    have elc := lifecycle_ok_elim hca hoe haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse hlc
    have el := lease_ok_elim hnm hle hl
    have ec := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hc
    have et := fs_target_ok_elim htoi hcfl hot hro ht
    have eo := fs_op_ok_elim hcd hoo hcc hse hcop hcsk hcmc hnc hns hos hnsk hof hnf hsmc hdh hdf hdsc hro h
    rcases hbad with b | ⟨hr1, hs1⟩ | ⟨htz, hb⟩ | ⟨htnz, hb⟩ | ⟨hfn, hnz⟩ | b
    . exact absurd eo.1 b
    . have ⟨hc1, ho1⟩ := eo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hr1)
      exfalso; rcases hs1 with h1 | h2; exact h1 hc1; exact h2 ho1
    . rcases et with ⟨_, _, _, ht0, hrops⟩ | ⟨_, hge1, _, _, _⟩
      . exfalso; rcases hb with x | x | x | x <;> omega
      . exfalso; omega
    . rcases et with ⟨ht0, _, _, _, _⟩ | ⟨_, hge1, hle1, hst, _⟩
      . exact absurd ht0 htnz
      . rcases hb with x | x | hnst
        . exfalso; omega
        . exfalso; omega
        . exact absurd hst hnst
    . exact absurd (ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfn) hnz
    . clear hca hoe haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse hcs hts hcoi htoi hcgr hcpe hope hcop hcty hcsk hcfl hcmc hcc hse hnc hns hos hnsk hof hnf hsmc hdh hdf hdsc hoo hot hso hro hnm hle h hlc hl hc ht et
      rcases elc with ⟨_, _, _, cb1, cb2, cb3, co1, co2, co3, cg1, cg2, cg3, ce1, ce2, ce3, cs1, cs2, cs3⟩
      rcases el with ⟨nm1, nm2, le1, le2, _⟩
      rcases ec with ⟨sp1, sp2, sp3, gr1, gr2, cp1, cp2, op1, op2, ow1, ow2, ty1, ty2, fl1, fl2, mc1, mc2, cc1, cc2, _, sld, sc1, _, _, _, _⟩
      rcases eo with ⟨_, ops1, ops2, _, csk1, csk2, osk1, osk2, nsk1, nsk2, dsc1, dsc2, nc1, nc2, sm1, sm2, nsld, ofg, nfg, dh1, dh2, df1, df2, _, _, _, _, _, _, _⟩
      exfalso
      rcases b with b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b |
          b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b |
          b | b | b | b | b | b | b | b | b | b <;> first
        | rcases nsld with h0 | h1; exact b.1 h0; exact b.2 h1
        | rcases ofg with h0 | h1; exact b.1 h0; exact b.2 h1
        | rcases nfg with h0 | h1; exact b.1 h0; exact b.2 h1
        | rcases sld with h0 | h1; exact b.1 h0; exact b.2 h1
        | exact b sc1
        | omega

theorem A9e_flow_bounds (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor
    cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed obj_foreign dom_hwm dom_fhwm
    dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok req_sink now_ms lease_exp : Int) (hca : inFix61 cap_active)
    (hoe : inFix61 obj_erased) (haa : inFix61 anc_alive) (hcb : inFix61 cap_boot) (hlb : inFix61 live_boot)
    (hco : inFix61 cap_owner) (hcd : inFix61 caller_dom) (hcg : inFix61 cap_gen) (hlg : inFix61 caller_gen)
    (hcoe : inFix61 cap_obj_ep) (hloe : inFix61 live_obj_ep) (hcse : inFix61 cap_slot_ep) (hlse : inFix61 live_slot_ep)
    (hcs : inFix61 cap_space) (hts : inFix61 target_space) (hcoi : inFix61 cap_obj_id) (htoi : inFix61 target_obj_id)
    (hcgr : inFix61 cap_grantor) (hcpe : inFix61 cap_pol_ep) (hope : inFix61 obj_pol_ep) (hcop : inFix61 cap_ops)
    (hcsk : inFix61 cap_sinks) (hcty : inFix61 cap_types) (hcfl : inFix61 cap_flags) (hcmc : inFix61 cap_max_cls)
    (hcc : inFix61 conf_cls) (hse : inFix61 sealed) (hof : inFix61 obj_foreign) (hdh : inFix61 dom_hwm)
    (hdf : inFix61 dom_fhwm) (hdsc : inFix61 dom_sinks_ceil) (hoo : inFix61 obj_owner) (hot : inFix61 obj_type)
    (hos : inFix61 obj_sinks) (hso : inFix61 scope_ok) (hrs : inFix61 req_sink) (hnm : inFix61 now_ms)
    (hle : inFix61 lease_exp) (hbad : Not (singleBit6 req_sink) \/ Not (singleType obj_type) \/ Not (scope_ok = 1) \/
    (Not (aFxAndInt cap_flags 2 = 2) /\ Not (cap_obj_id = 0)) \/ dom_sinks_ceil < 0 \/ dom_sinks_ceil > 63 \/
    (Not (obj_foreign = 0) /\ Not (obj_foreign = 1)) \/ (Not (sealed = 0) /\ Not (sealed = 1)) \/ cap_types < 1 \/
    cap_types > 4095 \/ cap_ops < 0 \/ cap_ops > 63 \/ cap_flags < 0 \/ cap_flags > 7 \/ cap_max_cls < 0 \/
    cap_max_cls > 3 \/ dom_hwm < 0 \/ dom_hwm > 4 \/ dom_fhwm < 0 \/ dom_fhwm > 4 \/ conf_cls < 0 \/ conf_cls > 3 \/
    obj_sinks < 0 \/ obj_sinks > 63 \/ cap_sinks < 0 \/ cap_sinks > 63 \/ now_ms < 0 \/ now_ms > ACC_MAX_ID \/
    lease_exp < 0 \/ lease_exp > ACC_MAX_ID \/ target_obj_id < 1 \/ target_obj_id > ACC_MAX_ID \/ cap_space < 1 \/
    cap_space > ACC_MAX_ID \/ target_space < 1 \/ target_space > ACC_MAX_ID \/ cap_grantor < 1 \/ cap_grantor >
    ACC_MAX_ID \/ cap_pol_ep < 1 \/ cap_pol_ep > ACC_MAX_ID \/ obj_pol_ep < 1 \/ obj_pol_ep > ACC_MAX_ID \/ obj_owner <
    1 \/ obj_owner > ACC_MAX_ID \/ cap_boot < 1 \/ cap_boot > ACC_MAX_ID \/ live_boot < 1 \/ live_boot > ACC_MAX_ID \/
    cap_owner < 1 \/ cap_owner > ACC_MAX_ID \/ caller_dom < 1 \/ caller_dom > ACC_MAX_ID \/ cap_gen < 1 \/ cap_gen >
    ACC_MAX_ID \/ caller_gen < 1 \/ caller_gen > ACC_MAX_ID \/ cap_obj_ep < 1 \/ cap_obj_ep > ACC_MAX_ID \/
    live_obj_ep < 1 \/ live_obj_ep > ACC_MAX_ID \/ cap_slot_ep < 1 \/ cap_slot_ep > ACC_MAX_ID \/ live_slot_ep < 1 \/
    live_slot_ep > ACC_MAX_ID) : os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot
    cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space
    cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls
    conf_cls sealed obj_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type obj_sinks scope_ok req_sink now_ms
    lease_exp = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  . unfold os_acc_flow_allowed_core_typed at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hlc hl hc ht hsg
    have elc := lifecycle_ok_elim hca hoe haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse hlc
    have el := lease_ok_elim hnm hle hl
    have ec := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hc
    have et := obj_target_ok_elim htoi hot ht
    have es := sink_gate_ok_elim hcsk hdh hdf hdsc hrs hsg
    have ef := flow_obj_ok_elim hcd hoo hcc hof hcop hos hrs h
    rcases hbad with b | b | b | ⟨hfn, hnz⟩ | b
    . exact absurd es.1 b
    . exact absurd et.2.2.1 b
    . exact absurd ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b
    . exact absurd (ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfn) hnz
    . clear hca hoe haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse hcs hts hcoi htoi hcgr hcpe hope hcop hcsk hcty hcfl hcmc hcc hse hof hdh hdf hdsc hoo hot hos hso hrs hnm hle h hlc hl hc ht hsg
      rcases elc with ⟨_, _, _, cb1, cb2, cb3, co1, co2, co3, cg1, cg2, cg3, ce1, ce2, ce3, cs1, cs2, cs3⟩
      rcases el with ⟨nm1, nm2, le1, le2, _⟩
      rcases ec with ⟨sp1, sp2, sp3, gr1, gr2, cp1, cp2, op1, op2, ow1, ow2, ty1, ty2, fl1, fl2, mc1, mc2, cc1, cc2, _, sld, _, _, _, _, _⟩
      rcases et with ⟨ti1, ti2, _, _⟩
      rcases es with ⟨_, csk1, csk2, dsc1, dsc2, dh1, dh2, df1, df2, _, _, _, _⟩
      rcases ef with ⟨ops1, ops2, _, osk1, osk2, _, ofg, _, _, _, _⟩
      exfalso
      rcases b with b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b |
          b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b |
          b | b | b | b | b <;> first
        | rcases ofg with h0 | h1; exact b.1 h0; exact b.2 h1
        | rcases sld with h0 | h1; exact b.1 h0; exact b.2 h1
        | omega

theorem A9f_egress_bounds (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep
    live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms lease_exp : Int)
    (hca : inFix61 cap_active) (haa : inFix61 anc_alive) (hcb : inFix61 cap_boot) (hlb : inFix61 live_boot)
    (hco : inFix61 cap_owner) (hcd : inFix61 caller_dom) (hcg : inFix61 cap_gen) (hlg : inFix61 caller_gen)
    (hcoe : inFix61 cap_obj_ep) (hloe : inFix61 live_obj_ep) (hcse : inFix61 cap_slot_ep) (hlse : inFix61 live_slot_ep)
    (hcsk : inFix61 cap_sinks) (hdh : inFix61 dom_hwm) (hdf : inFix61 dom_fhwm) (hdsc : inFix61 dom_sinks_ceil)
    (hrs : inFix61 req_sink) (hnm : inFix61 now_ms) (hle : inFix61 lease_exp) (hbad : Not (singleBit6 req_sink) \/
    cap_sinks < 0 \/ cap_sinks > 63 \/ dom_sinks_ceil < 0 \/ dom_sinks_ceil > 63 \/ dom_hwm < 0 \/ dom_hwm > 4 \/
    dom_fhwm < 0 \/ dom_fhwm > 4 \/ now_ms < 0 \/ now_ms > ACC_MAX_ID \/ lease_exp < 0 \/ lease_exp > ACC_MAX_ID \/
    cap_boot < 1 \/ cap_boot > ACC_MAX_ID \/ live_boot < 1 \/ live_boot > ACC_MAX_ID \/ cap_owner < 1 \/ cap_owner >
    ACC_MAX_ID \/ caller_dom < 1 \/ caller_dom > ACC_MAX_ID \/ cap_gen < 1 \/ cap_gen > ACC_MAX_ID \/ caller_gen < 1 \/
    caller_gen > ACC_MAX_ID \/ cap_obj_ep < 1 \/ cap_obj_ep > ACC_MAX_ID \/ live_obj_ep < 1 \/ live_obj_ep >
    ACC_MAX_ID \/ cap_slot_ep < 1 \/ cap_slot_ep > ACC_MAX_ID \/ live_slot_ep < 1 \/ live_slot_ep > ACC_MAX_ID) :
    os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms
    lease_exp = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_; unfold os_acc_egress_allowed_core_typed at h
  (iterate 2 split at h <;> try contradiction); rename_i hlc hl; have hz : inFix61 0 := by unfold inFix61; omega
  have elc := lifecycle_ok_elim hca hz haa hcb hlb hco hcd hcg hlg hcoe hloe hcse hlse hlc
  have el := lease_ok_elim hnm hle hl; have es := sink_gate_ok_elim hcsk hdh hdf hdsc hrs h; rcases hbad with b | b
  exact absurd es.1 b; exfalso; omega

theorem A9g_derive_bounds (p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner p_gen caller_gen p_obj_ep
    live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id p_kind c_kind c_scoped t_obj_exists t_obj_owner
    t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls
    p_lease p_depth c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep scope_narrow_ok dom_slots
    target_untrusted now_ms : Int) (h1 : inFix61 p_active) (h2 : inFix61 p_anc_alive) (h3 : inFix61 p_boot)
    (h4 : inFix61 live_boot) (h5 : inFix61 p_owner) (h6 : inFix61 caller_dom) (h7 : inFix61 c_owner)
    (h8 : inFix61 p_gen) (h9 : inFix61 caller_gen) (h10 : inFix61 p_obj_ep) (h11 : inFix61 live_obj_ep)
    (h12 : inFix61 p_slot_ep) (h13 : inFix61 live_slot_ep) (h14 : inFix61 p_space) (h15 : inFix61 c_space)
    (h16 : inFix61 p_obj_id) (h17 : inFix61 c_obj_id) (h18 : inFix61 p_kind) (h19 : inFix61 c_kind)
    (h20 : inFix61 c_scoped) (h21 : inFix61 t_obj_exists) (h22 : inFix61 t_obj_owner) (h23 : inFix61 t_obj_cls)
    (h24 : inFix61 t_obj_type) (h25 : inFix61 t_obj_pol_ep) (h26 : inFix61 t_obj_foreign) (h27 : inFix61 c_grantor)
    (h28 : inFix61 c_pol_ep) (h29 : inFix61 p_ops) (h30 : inFix61 p_types) (h31 : inFix61 p_sinks)
    (h32 : inFix61 p_meta) (h33 : inFix61 p_flags) (h34 : inFix61 p_max_cls) (h35 : inFix61 p_lease)
    (h36 : inFix61 p_depth) (h37 : inFix61 c_ops) (h38 : inFix61 c_types) (h39 : inFix61 c_sinks) (h40 : inFix61 c_meta)
    (h41 : inFix61 c_flags) (h42 : inFix61 c_max_cls) (h43 : inFix61 c_lease) (h44 : inFix61 c_depth)
    (h45 : inFix61 c_obj_ep) (h46 : inFix61 scope_narrow_ok) (h47 : inFix61 dom_slots) (h48 : inFix61 target_untrusted)
    (h49 : inFix61 now_ms) (hbad : (aFxAndInt c_flags 2 = 2 /\ (Not (singleType t_obj_type) \/ Not
    (c_pol_ep = t_obj_pol_ep) \/ c_obj_id < 1 \/ c_obj_id > ACC_MAX_ID \/ t_obj_owner < 1 \/ t_obj_owner > ACC_MAX_ID \/
    t_obj_pol_ep < 1 \/ t_obj_pol_ep > ACC_MAX_ID)) \/ (Not (aFxAndInt c_flags 2 = 2) /\
    (Not (c_obj_id = 0) \/ Not (t_obj_exists = 0) \/ Not (t_obj_owner = 0) \/ Not (t_obj_cls = 0) \/ Not
    (t_obj_type = 0) \/ Not (t_obj_pol_ep = 0) \/ Not (t_obj_foreign = 0) \/ Not (c_pol_ep = 1))) \/ Not
    (scope_narrow_ok = 1) \/ p_kind < 0 \/ p_kind > 2 \/ c_kind < 0 \/ c_kind > 2 \/
    (Not (c_scoped = 0) /\ Not (c_scoped = 1)) \/ c_flags < 0 \/ c_flags > 7 \/ p_max_cls < 0 \/ p_max_cls > 3 \/
    c_max_cls < 0 \/ c_max_cls > 3 \/ (Not (t_obj_exists = 0) /\ Not (t_obj_exists = 1)) \/ t_obj_cls < 0 \/ t_obj_cls >
    4 \/ p_meta < 0 \/ p_meta > 7 \/ c_meta < 0 \/ c_meta > 7 \/ p_ops < 0 \/ p_ops > 63 \/ c_ops < 0 \/ c_ops > 63 \/
    p_sinks < 0 \/ p_sinks > 63 \/ c_sinks < 0 \/ c_sinks > 63 \/ p_types < 0 \/ p_types > 4095 \/ c_types < 0 \/
    c_types > 4095 \/ p_depth < 0 \/ p_depth > 7 \/ dom_slots < 0 \/ dom_slots > 127 \/
    (Not (target_untrusted = 0) /\ Not (target_untrusted = 1)) \/ (Not (t_obj_foreign = 0) /\ Not
    (t_obj_foreign = 1)) \/ p_space < 1 \/ p_space > ACC_MAX_ID \/ c_space < 1 \/ c_space > ACC_MAX_ID \/ c_owner < 1 \/
    c_owner > ACC_MAX_ID \/ c_pol_ep < 1 \/ c_pol_ep > ACC_MAX_ID \/ p_lease < 0 \/ p_lease > ACC_MAX_ID \/ c_lease <
    0 \/ c_lease > ACC_MAX_ID \/ now_ms < 0 \/ now_ms > ACC_MAX_ID \/ p_boot < 1 \/ p_boot > ACC_MAX_ID \/ live_boot <
    1 \/ live_boot > ACC_MAX_ID \/ p_owner < 1 \/ p_owner > ACC_MAX_ID \/ caller_dom < 1 \/ caller_dom > ACC_MAX_ID \/
    p_gen < 1 \/ p_gen > ACC_MAX_ID \/ caller_gen < 1 \/ caller_gen > ACC_MAX_ID \/ p_obj_ep < 1 \/ p_obj_ep >
    ACC_MAX_ID \/ live_obj_ep < 1 \/ live_obj_ep > ACC_MAX_ID \/ p_slot_ep < 1 \/ p_slot_ep > ACC_MAX_ID \/
    live_slot_ep < 1 \/ live_slot_ep > ACC_MAX_ID) : os_acc_derive_allowed_core_typed p_active p_anc_alive p_boot
    live_boot p_owner caller_dom c_owner p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep p_space c_space
    p_obj_id c_obj_id p_kind c_kind c_scoped t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign
    c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls p_lease p_depth c_ops c_types c_sinks c_meta
    c_flags c_max_cls c_lease c_depth c_obj_ep scope_narrow_ok dom_slots target_untrusted now_ms = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  . unfold os_acc_derive_allowed_core_typed at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hlc hl hsh hmk htg
    have hz0 : inFix61 0 := by unfold inFix61; omega
    have elc := lifecycle_ok_elim h1 hz0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h12 h13 hlc
    have els := lease_ok_elim h49 h35 hl
    have es := derive_shape_ok_elim h14 h15 h16 h18 h19 h20 h33 h41 h36 h44 h10 h45 h47 h46 h7 h27 h6 h35 h43 hsh
    have em := derive_masks_ok_elim h29 h30 h31 h32 h34 h37 h38 h39 h40 h42 h18 h19 hmk
    have et := derive_target_ok_elim h6 h7 h17 h28 h21 h22 h23 h24 h25 h26 h34 htg
    have ec := derive_confine_ok_elim h48 h41 h40 h
    rcases hbad with ⟨hf2, hb⟩ | ⟨hfn, hb⟩ | b | b
    . have hs := et.2.2.2.2.2.2.2 hf2
      rcases hb with hnt | hnp | hb2
      . exact absurd hs.2.2.2.2.2.2.2.2.2.2.1 hnt
      . exact absurd hs.2.2.2.2.2.2.2.1 hnp
      . exfalso; omega
    . have hz := et.2.2.2.2.2.2.1 hfn
      rcases hb with x | x | x | x | x | x | x | x
      . exact absurd hz.1 x
      . exact absurd hz.2.1 x
      . exact absurd hz.2.2.1 x
      . exact absurd hz.2.2.2.1 x
      . exact absurd hz.2.2.2.2.1 x
      . exact absurd hz.2.2.2.2.2.1 x
      . exact absurd hz.2.2.2.2.2.2.1 x
      . exact absurd hz.2.2.2.2.2.2.2 x
    . exact absurd es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b
    . clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h hlc hl hsh hmk htg hz0
      rcases elc with ⟨_, _, _, pb1, pb2, pb3, po1, po2, po3, pg1, pg2, pg3, pe1, pe2, pe3, ps1, ps2, ps3⟩
      rcases els with ⟨nm1, nm2, pl1, pl2, _⟩
      rcases es with ⟨sp1, sp2, sp3, _, _, pk1, pk2, ck1, ck2, _, csc, _, fl1, fl2, _, pd1, pd2, _, _, ds1, ds2, _, co1, co2, _, cl1, cl2, _⟩
      rcases em with ⟨po1m, po2m, co1m, co2m, _, pt1, pt2, ct1, ct2, _, psk1, psk2, csk1, csk2, _, pm1, pm2, cm1, cm2, _, _, pmc1, pmc2, cmc1, cmc2, _, _⟩
      rcases et with ⟨tex, tfg, tc1, tc2, cp1, cp2, _, _⟩
      rcases ec with ⟨tu, _, _⟩
      exfalso
      rcases b with b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b |
          b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b |
          b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b <;> first
        | rcases csc with h0 | h1; exact b.1 h0; exact b.2 h1
        | rcases tex with h0 | h1; exact b.1 h0; exact b.2 h1
        | rcases tu with h0 | h1; exact b.1 h0; exact b.2 h1
        | rcases tfg with h0 | h1; exact b.1 h0; exact b.2 h1
        | omega

theorem A9h_chain_alive_bounds (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int) (hd : inFix61 depth) (x0 : inFix61 h0)
    (x1 : inFix61 h1) (x2 : inFix61 h2) (x3 : inFix61 h3) (x4 : inFix61 h4) (x5 : inFix61 h5) (x6 : inFix61 h6)
    (x7 : inFix61 h7) (hbad : depth < 0 \/ depth > 8 \/ h0 < 0 \/ h0 > 31 \/ h1 < 0 \/ h1 > 31 \/ h2 < 0 \/ h2 > 31 \/
    h3 < 0 \/ h3 > 31 \/ h4 < 0 \/ h4 > 31 \/ h5 < 0 \/ h5 > 31 \/ h6 < 0 \/ h6 > 31 \/ h7 < 0 \/ h7 > 31) :
    os_acc_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_; have e := chain_alive_elim hd x0 x1 x2 x3 x4 x5 x6 x7 h; exfalso; omega

theorem A9i_stream_chunk_bounds (obj_erased anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot
    s_owner caller_dom s_gen caller_gen s_obj_ep live_obj_ep s_pol_ep live_pol_ep s_scope_ok quarantined now_ms
    s_lease : Int) (h1 : inFix61 obj_erased) (h2 : inFix61 anc_alive) (h3 : inFix61 s_oneshot)
    (h4 : inFix61 slot_active) (h5 : inFix61 s_slot_ep) (h6 : inFix61 live_slot_ep) (h7 : inFix61 s_boot)
    (h8 : inFix61 live_boot) (h9 : inFix61 s_owner) (h10 : inFix61 caller_dom) (h11 : inFix61 s_gen)
    (h12 : inFix61 caller_gen) (h13 : inFix61 s_obj_ep) (h14 : inFix61 live_obj_ep) (h15 : inFix61 s_pol_ep)
    (h16 : inFix61 live_pol_ep) (h17 : inFix61 s_scope_ok) (h18 : inFix61 quarantined) (h19 : inFix61 now_ms)
    (h20 : inFix61 s_lease) (hbad : Not (obj_erased = 0) \/ Not (anc_alive = 1) \/
    (Not (s_oneshot = 0) /\ Not (s_oneshot = 1)) \/ (Not (slot_active = 0) /\ Not (slot_active = 1)) \/ Not
    (s_scope_ok = 1) \/ Not (quarantined = 0) \/ now_ms < 0 \/ now_ms > ACC_MAX_ID \/ s_lease < 0 \/ s_lease >
    ACC_MAX_ID \/ s_slot_ep < 1 \/ s_slot_ep > ACC_MAX_ID \/ live_slot_ep < 1 \/ live_slot_ep > ACC_MAX_ID \/ s_boot <
    1 \/ s_boot > ACC_MAX_ID \/ live_boot < 1 \/ live_boot > ACC_MAX_ID \/ s_owner < 1 \/ s_owner > ACC_MAX_ID \/
    caller_dom < 1 \/ caller_dom > ACC_MAX_ID \/ s_gen < 1 \/ s_gen > ACC_MAX_ID \/ caller_gen < 1 \/ caller_gen >
    ACC_MAX_ID \/ s_obj_ep < 1 \/ s_obj_ep > ACC_MAX_ID \/ live_obj_ep < 1 \/ live_obj_ep > ACC_MAX_ID \/ s_pol_ep <
    1 \/ s_pol_ep > ACC_MAX_ID \/ live_pol_ep < 1 \/ live_pol_ep > ACC_MAX_ID) : os_acc_stream_chunk_ok_typed obj_erased
    anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_obj_ep
    live_obj_ep s_pol_ep live_pol_ep s_scope_ok quarantined now_ms s_lease = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_; have e := stream_chunk_ok_elim h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      h14 h15 h16 h17 h18 h19 h20 h; exfalso; omega

-- ===========================================================================
-- 4. AVal-to-typed Bridge & Theorem A10 (Exact Projection Filter)
-- ===========================================================================

structure Entry10 where
  obj_id : Int
  space_id : Int
  conf_cls : Int
  sealed : Int
  owner_dom : Int
  type_bit : Int
  obj_sinks : Int
  obj_pol_ep : Int
  obj_erased : Int
  scope_ok : Int

def decodeEntry10 : AVal -> Option Entry10
  | AVal.pair (AVal.int f0)
    (AVal.pair (AVal.int f1)
    (AVal.pair (AVal.int f2)
    (AVal.pair (AVal.int f3)
    (AVal.pair (AVal.int f4)
    (AVal.pair (AVal.int f5)
    (AVal.pair (AVal.int f6)
    (AVal.pair (AVal.int f7)
    (AVal.pair (AVal.int f8)
               (AVal.int f9))))))))) =>
    if aIn61 (AVal.int f0) && aIn61 (AVal.int f1) && aIn61 (AVal.int f2) &&
       aIn61 (AVal.int f3) && aIn61 (AVal.int f4) && aIn61 (AVal.int f5) &&
       aIn61 (AVal.int f6) && aIn61 (AVal.int f7) && aIn61 (AVal.int f8) &&
       aIn61 (AVal.int f9) then
      some { obj_id := f0, space_id := f1, conf_cls := f2, sealed := f3,
             owner_dom := f4, type_bit := f5, obj_sinks := f6, obj_pol_ep := f7,
             obj_erased := f8, scope_ok := f9 }
    else none
  | _ => none

def encodeProperList : List AVal -> AVal
  | [] => AVal.nil
  | e :: es => AVal.pair e (encodeProperList es)

theorem aCar_pair [AValModel] (a b : AVal) : aCar (AVal.pair a b) = a := rfl
theorem aCdr_pair [AValModel] (a b : AVal) : aCdr (AVal.pair a b) = b := rfl
theorem aNull_pair (a b : AVal) : aNull (AVal.pair a b) = AVal.nil := rfl
theorem aIsList_pair (a b : AVal) : aIsList (AVal.pair a b) = true := rfl

theorem aIsList_encodeProperList (xs : List AVal) : aIsList (encodeProperList xs) = true := by cases xs <;> rfl

theorem aTruth_ite_nil (c : Bool) (b : AVal) : aTruth (if c = true then b else AVal.nil) = (c && aTruth b) := by
  cases c <;> rfl

theorem aTruth_ite_bool (c : Bool) (t e : AVal) : aTruth (if c = true then t else e) =
    (if c = true then aTruth t else aTruth e) := by cases c <;> rfl

theorem aTruth_nil : aTruth AVal.nil = false := rfl

theorem bool_ite_false (c b : Bool) : (if c = true then b else false) = (c && b) := by cases c <;> rfl

theorem bool_ite_self (c b : Bool) : (if c = true then c else b) = (c || b) := by cases c <;> rfl

theorem aTruth_aBool_pure (b : Bool) : aTruth (aBool b) = b := by cases b <;> rfl

theorem aTruth_or_aval (a b : AVal) :
    aTruth (let x := a; if aTruth x then x else b) = (aTruth a || aTruth b) := by
  dsimp only; (cases h : aTruth a); rfl; simp only [ite_true, Bool.true_or, h]

theorem aTruth_aNot (a : AVal) : aTruth (aNot a) = !(aTruth a) := by unfold aNot; exact aTruth_aBool_pure (!aTruth a)

theorem aFxGe_aval_eq {a b : Int} (ha : inFix61 a) (hb : inFix61 b) : aTruth (aFxGe (AVal.int a) (AVal.int b)) = decide
    (aFxWrap a >= aFxWrap b) := by
  simp only [aFxGe, aIsFix_of_inFix61 ha, aIsFix_of_inFix61 hb, Bool.and_self, ite_true, aTruth_aBool_pure,
      aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb]

theorem aFxLe_aval_eq {a b : Int} (ha : inFix61 a) (hb : inFix61 b) : aTruth (aFxLe (AVal.int a) (AVal.int b)) = decide
    (aFxWrap a <= aFxWrap b) := by
  simp only [aFxLe, aIsFix_of_inFix61 ha, aIsFix_of_inFix61 hb, Bool.and_self, ite_true, aTruth_aBool_pure,
      aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb]

theorem aFxEq_aval_eq {a b : Int} (ha : inFix61 a) (hb : inFix61 b) : aTruth (aFxEq (AVal.int a) (AVal.int b)) = decide
    (aFxWrap a = aFxWrap b) := by
  simp only [aFxEq, aIsFix_of_inFix61 ha, aIsFix_of_inFix61 hb, Bool.and_self, ite_true, aTruth_aBool_pure,
      aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb]

theorem aFxAnd_aval_eq {a b : Int} (ha : inFix61 a) (hb : inFix61 b) : aFxAnd (AVal.int a) (AVal.int b) = AVal.int
    (aFxAndInt a b) := by simp only [aFxAnd, aIsFix_of_inFix61 ha, aIsFix_of_inFix61 hb, Bool.and_self, ite_true]

theorem inFix61_lit {n : Int} (h : -1152921504606846976 <= n /\ n <= 1152921504606846975) : inFix61 n := h

theorem lifecycle_aval_eq_typed {cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep : Int} (h1 : inFix61 cap_active)
    (h2 : inFix61 obj_erased) (h3 : inFix61 anc_alive) (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot)
    (h6 : inFix61 cap_owner) (h7 : inFix61 caller_dom) (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen)
    (h10 : inFix61 cap_obj_ep) (h11 : inFix61 live_obj_ep) (h12 : inFix61 cap_slot_ep)
    (h13 : inFix61 live_slot_ep) : aTruth (os_acc_lifecycle_ok (AVal.int cap_active) (AVal.int obj_erased)
    (AVal.int anc_alive) (AVal.int cap_boot) (AVal.int live_boot) (AVal.int cap_owner) (AVal.int caller_dom)
    (AVal.int cap_gen) (AVal.int caller_gen) (AVal.int cap_obj_ep) (AVal.int live_obj_ep) (AVal.int cap_slot_ep)
    (AVal.int live_slot_ep)) = os_acc_lifecycle_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner
    caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep := by
  (have c0 : inFix61 0 := by unfold inFix61; omega); have c1 : inFix61 1 := by unfold inFix61; omega
  (have cm : inFix61 4503599627370495 := by unfold inFix61; omega); unfold os_acc_lifecycle_ok os_acc_lifecycle_ok_typed
  simp only [aGuard, aIn61_int_of_inFix61 h1, aIn61_int_of_inFix61 h2, aIn61_int_of_inFix61 h3, aIn61_int_of_inFix61 h4,
      aIn61_int_of_inFix61 h5, aIn61_int_of_inFix61 h6, aIn61_int_of_inFix61 h7, aIn61_int_of_inFix61 h8,
      aIn61_int_of_inFix61 h9, aIn61_int_of_inFix61 h10, aIn61_int_of_inFix61 h11, aIn61_int_of_inFix61 h12,
      aIn61_int_of_inFix61 h13, ite_true, aTruth_ite_nil]
  simp only [aFxEq_aval_eq h1 c1, aFxEq_aval_eq h2 c0, aFxEq_aval_eq h3 c1, aFxGe_aval_eq h4 c1, aFxLe_aval_eq h4 cm,
      aFxEq_aval_eq h4 h5, aFxGe_aval_eq h6 c1, aFxLe_aval_eq h6 cm, aFxEq_aval_eq h6 h7, aFxGe_aval_eq h8 c1,
      aFxLe_aval_eq h8 cm, aFxEq_aval_eq h8 h9, aFxGe_aval_eq h10 c1, aFxLe_aval_eq h10 cm, aFxEq_aval_eq h10 h11,
      aFxGe_aval_eq h12 c1, aFxLe_aval_eq h12 cm, aFxEq_aval_eq h12 h13, Bool.and_assoc]

theorem lease_aval_eq_typed {now_ms lease_exp : Int} (h1 : inFix61 now_ms) (h2 : inFix61 lease_exp) : aTruth
    (os_acc_lease_ok (AVal.int now_ms) (AVal.int lease_exp)) = os_acc_lease_ok_typed now_ms lease_exp := by
  (have c0 : inFix61 0 := by unfold inFix61; omega); have c1 : inFix61 1 := by unfold inFix61; omega
  (have cm : inFix61 4503599627370495 := by unfold inFix61; omega); unfold os_acc_lease_ok os_acc_lease_ok_typed
  simp only [aGuard, aIn61_int_of_inFix61 h1, aIn61_int_of_inFix61 h2, ite_true, aTruth_ite_nil, aTruth_or_aval]
  simp only [aFxGe_aval_eq h1 c0, aFxLe_aval_eq h1 cm, aFxGe_aval_eq h2 c0, aFxLe_aval_eq h2 cm, aFxEq_aval_eq h2 c0,
      aFxGe_aval_eq h1 c1, aFxLe_aval_eq h1 h2, Bool.and_assoc]

theorem obj_common_aval_eq_typed {caller_dom cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep
    obj_pol_ep cap_types cap_flags cap_max_cls conf_cls sealed obj_owner scope_ok : Int} (h1 : inFix61 caller_dom)
    (h2 : inFix61 cap_space) (h3 : inFix61 target_space) (h4 : inFix61 cap_obj_id) (h5 : inFix61 target_obj_id)
    (h6 : inFix61 cap_grantor) (h7 : inFix61 cap_pol_ep) (h8 : inFix61 obj_pol_ep) (h9 : inFix61 cap_types)
    (h10 : inFix61 cap_flags) (h11 : inFix61 cap_max_cls) (h12 : inFix61 conf_cls) (h13 : inFix61 sealed)
    (h14 : inFix61 obj_owner) (h15 : inFix61 scope_ok) : aTruth (os_acc_obj_common_ok (AVal.int caller_dom)
    (AVal.int cap_space) (AVal.int target_space) (AVal.int cap_obj_id) (AVal.int target_obj_id) (AVal.int cap_grantor)
    (AVal.int cap_pol_ep) (AVal.int obj_pol_ep) (AVal.int cap_types) (AVal.int cap_flags) (AVal.int cap_max_cls)
    (AVal.int conf_cls) (AVal.int sealed) (AVal.int obj_owner) (AVal.int scope_ok)) = os_acc_obj_common_ok_typed
    caller_dom cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_types cap_flags
    cap_max_cls conf_cls sealed obj_owner scope_ok := by
  (have c0 : inFix61 0 := by unfold inFix61; omega); (have c1 : inFix61 1 := by unfold inFix61; omega);
      (have c2 : inFix61 2 := by unfold inFix61; omega); (have c3 : inFix61 3 := by unfold inFix61; omega);
      (have c7 : inFix61 7 := by unfold inFix61; omega); (have c4095 : inFix61 4095 := by unfold inFix61; omega);
      (have cm : inFix61 4503599627370495 := by unfold inFix61; omega); have haf : inFix61
      (aFxAndInt cap_flags 2) := aFxAndInt_inFix61 cap_flags 2; unfold os_acc_obj_common_ok os_acc_obj_common_ok_typed
  simp only [aGuard, aIn61_int_of_inFix61 h1, aIn61_int_of_inFix61 h2, aIn61_int_of_inFix61 h3, aIn61_int_of_inFix61 h4,
      aIn61_int_of_inFix61 h5, aIn61_int_of_inFix61 h6, aIn61_int_of_inFix61 h7, aIn61_int_of_inFix61 h8,
      aIn61_int_of_inFix61 h9, aIn61_int_of_inFix61 h10, aIn61_int_of_inFix61 h11, aIn61_int_of_inFix61 h12,
      aIn61_int_of_inFix61 h13, aIn61_int_of_inFix61 h14, aIn61_int_of_inFix61 h15, ite_true, aTruth_ite_bool,
      aTruth_nil, aTruth_aNot]
  simp only [aFxAnd_aval_eq h10 c2, aFxGe_aval_eq h2 c1, aFxLe_aval_eq h2 cm, aFxEq_aval_eq h2 h3, aFxGe_aval_eq h6 c1,
      aFxLe_aval_eq h6 cm, aFxGe_aval_eq h7 c1, aFxLe_aval_eq h7 cm, aFxGe_aval_eq h8 c1, aFxLe_aval_eq h8 cm,
      aFxGe_aval_eq h14 c1, aFxLe_aval_eq h14 cm, aFxGe_aval_eq h9 c1, aFxLe_aval_eq h9 c4095, aFxGe_aval_eq h10 c0,
      aFxLe_aval_eq h10 c7, aFxGe_aval_eq h11 c0, aFxLe_aval_eq h11 c3, aFxGe_aval_eq h12 c0, aFxLe_aval_eq h12 c3,
      aFxLe_aval_eq h12 h11, aFxEq_aval_eq h13 c0, aFxEq_aval_eq h13 c1, aFxEq_aval_eq h15 c1, aFxEq_aval_eq haf c2,
      aFxEq_aval_eq h4 h5, aFxEq_aval_eq h7 h8, aFxEq_aval_eq h4 c0, aFxEq_aval_eq h12 c3, aFxEq_aval_eq h1 h14,
      aFxEq_aval_eq h12 c2, aFxEq_aval_eq h6 h14, bool_ite_false, bool_ite_self, Bool.and_assoc, Bool.or_assoc]

theorem obj_target_aval_eq_typed {target_obj_id cap_types obj_type : Int} (h1 : inFix61 target_obj_id)
    (h2 : inFix61 cap_types) (h3 : inFix61 obj_type) : aTruth (os_acc_obj_target_ok (AVal.int target_obj_id)
    (AVal.int cap_types) (AVal.int obj_type)) = os_acc_obj_target_ok_typed target_obj_id cap_types obj_type := by
  (have c1 : inFix61 1 := by unfold inFix61; omega); have c2 : inFix61 2 := by unfold inFix61; omega
  (have c4 : inFix61 4 := by unfold inFix61; omega); have c8 : inFix61 8 := by unfold inFix61; omega
  (have c16 : inFix61 16 := by unfold inFix61; omega); have c32 : inFix61 32 := by unfold inFix61; omega
  (have c64 : inFix61 64 := by unfold inFix61; omega); have c128 : inFix61 128 := by unfold inFix61; omega
  (have c256 : inFix61 256 := by unfold inFix61; omega); have c512 : inFix61 512 := by unfold inFix61; omega
  (have c1024 : inFix61 1024 := by unfold inFix61; omega); have c2048 : inFix61 2048 := by unfold inFix61; omega
  have cm : inFix61 4503599627370495 := by unfold inFix61; omega
  have hat : inFix61 (aFxAndInt cap_types obj_type) := aFxAndInt_inFix61 cap_types obj_type
  unfold os_acc_obj_target_ok os_acc_obj_target_ok_typed
  simp only [aGuard, aIn61_int_of_inFix61 h1, aIn61_int_of_inFix61 h2, aIn61_int_of_inFix61 h3, ite_true,
      aTruth_ite_nil, aTruth_or_aval]
  simp only [aFxAnd_aval_eq h2 h3, aFxGe_aval_eq h1 c1, aFxLe_aval_eq h1 cm, aFxEq_aval_eq h3 c1, aFxEq_aval_eq h3 c2,
      aFxEq_aval_eq h3 c4, aFxEq_aval_eq h3 c8, aFxEq_aval_eq h3 c16, aFxEq_aval_eq h3 c32, aFxEq_aval_eq h3 c64,
      aFxEq_aval_eq h3 c128, aFxEq_aval_eq h3 c256, aFxEq_aval_eq h3 c512, aFxEq_aval_eq h3 c1024, aFxEq_aval_eq h3
      c2048, aFxEq_aval_eq hat h3, Bool.and_assoc, Bool.or_assoc]

theorem visible_mode_aval_eq_typed {caller_dom obj_owner conf_cls cap_ops req_ops_mask cap_sinks obj_sinks : Int}
    (h1 : inFix61 caller_dom) (h2 : inFix61 obj_owner) (h3 : inFix61 conf_cls) (h4 : inFix61 cap_ops)
    (h5 : inFix61 req_ops_mask) (h6 : inFix61 cap_sinks) (h7 : inFix61 obj_sinks) : aTruth
    (os_acc_visible_mode_ok (AVal.int caller_dom) (AVal.int obj_owner) (AVal.int conf_cls) (AVal.int cap_ops)
    (AVal.int req_ops_mask) (AVal.int cap_sinks) (AVal.int obj_sinks)) = os_acc_visible_mode_ok_typed caller_dom
    obj_owner conf_cls cap_ops req_ops_mask cap_sinks obj_sinks := by
  (have c0 : inFix61 0 := by unfold inFix61; omega); (have c1 : inFix61 1 := by unfold inFix61; omega);
      (have c2 : inFix61 2 := by unfold inFix61; omega); (have c33 : inFix61 33 := by unfold inFix61; omega);
      (have c63 : inFix61 63 := by unfold inFix61; omega); have hao : inFix61 (aFxAndInt cap_ops req_ops_mask) :=
      aFxAndInt_inFix61 cap_ops req_ops_mask; have hcs : inFix61 (aFxAndInt cap_sinks 1) := aFxAndInt_inFix61 cap_sinks
      1; have hos : inFix61 (aFxAndInt obj_sinks 1) := aFxAndInt_inFix61 obj_sinks 1; unfold os_acc_visible_mode_ok
      os_acc_visible_mode_ok_typed
  simp only [aGuard, aIn61_int_of_inFix61 h1, aIn61_int_of_inFix61 h2, aIn61_int_of_inFix61 h3, aIn61_int_of_inFix61 h4,
      aIn61_int_of_inFix61 h5, aIn61_int_of_inFix61 h6, aIn61_int_of_inFix61 h7, ite_true, aTruth_ite_bool, aTruth_nil,
      aTruth_aNot]
  simp only [aFxAnd_aval_eq h4 h5, aFxAnd_aval_eq h6 c1, aFxAnd_aval_eq h7 c1, aFxEq_aval_eq h5 c1, aFxEq_aval_eq h5
      c33, aFxGe_aval_eq h4 c0, aFxLe_aval_eq h4 c63, aFxEq_aval_eq hao h5, aFxGe_aval_eq h6 c0, aFxLe_aval_eq h6 c63,
      aFxGe_aval_eq h7 c0, aFxLe_aval_eq h7 c63, aFxEq_aval_eq hcs c1, aFxEq_aval_eq hos c1, aFxEq_aval_eq h3 c2,
      aFxEq_aval_eq h1 h2, bool_ite_false, bool_ite_self, Bool.and_assoc, Bool.or_assoc]

theorem entry_visible_aval_eq_typed {cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    obj_owner obj_type obj_sinks scope_ok now_ms lease_exp : Int} (h1 : inFix61 cap_active) (h2 : inFix61 obj_erased)
    (h3 : inFix61 anc_alive) (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot) (h6 : inFix61 cap_owner)
    (h7 : inFix61 caller_dom) (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen) (h10 : inFix61 cap_obj_ep)
    (h11 : inFix61 live_obj_ep) (h12 : inFix61 cap_slot_ep) (h13 : inFix61 live_slot_ep) (h14 : inFix61 cap_space)
    (h15 : inFix61 target_space) (h16 : inFix61 cap_obj_id) (h17 : inFix61 target_obj_id) (h18 : inFix61 cap_grantor)
    (h19 : inFix61 cap_pol_ep) (h20 : inFix61 obj_pol_ep) (h21 : inFix61 cap_ops) (h22 : inFix61 req_ops_mask)
    (h23 : inFix61 cap_types) (h24 : inFix61 cap_sinks) (h25 : inFix61 cap_flags) (h26 : inFix61 cap_max_cls)
    (h27 : inFix61 conf_cls) (h28 : inFix61 sealed) (h29 : inFix61 obj_owner) (h30 : inFix61 obj_type)
    (h31 : inFix61 obj_sinks) (h32 : inFix61 scope_ok) (h33 : inFix61 now_ms) (h34 : inFix61 lease_exp) : aTruth
    (os_acc_entry_visible_core (AVal.int cap_active) (AVal.int obj_erased) (AVal.int anc_alive) (AVal.int cap_boot)
    (AVal.int live_boot) (AVal.int cap_owner) (AVal.int caller_dom) (AVal.int cap_gen) (AVal.int caller_gen)
    (AVal.int cap_obj_ep) (AVal.int live_obj_ep) (AVal.int cap_slot_ep) (AVal.int live_slot_ep) (AVal.int cap_space)
    (AVal.int target_space) (AVal.int cap_obj_id) (AVal.int target_obj_id) (AVal.int cap_grantor) (AVal.int cap_pol_ep)
    (AVal.int obj_pol_ep) (AVal.int cap_ops) (AVal.int req_ops_mask) (AVal.int cap_types) (AVal.int cap_sinks)
    (AVal.int cap_flags) (AVal.int cap_max_cls) (AVal.int conf_cls) (AVal.int sealed) (AVal.int obj_owner)
    (AVal.int obj_type) (AVal.int obj_sinks) (AVal.int scope_ok) (AVal.int now_ms) (AVal.int lease_exp)) =
    os_acc_entry_visible_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    obj_owner obj_type obj_sinks scope_ok now_ms lease_exp := by
  unfold os_acc_entry_visible_core os_acc_entry_visible_core_typed
  simp only [aGuard, aIn61_int_of_inFix61 h1, aIn61_int_of_inFix61 h2, aIn61_int_of_inFix61 h3, aIn61_int_of_inFix61 h4,
      aIn61_int_of_inFix61 h5, aIn61_int_of_inFix61 h6, aIn61_int_of_inFix61 h7, aIn61_int_of_inFix61 h8,
      aIn61_int_of_inFix61 h9, aIn61_int_of_inFix61 h10, aIn61_int_of_inFix61 h11, aIn61_int_of_inFix61 h12,
      aIn61_int_of_inFix61 h13, aIn61_int_of_inFix61 h14, aIn61_int_of_inFix61 h15, aIn61_int_of_inFix61 h16,
      aIn61_int_of_inFix61 h17, aIn61_int_of_inFix61 h18, aIn61_int_of_inFix61 h19, aIn61_int_of_inFix61 h20,
      aIn61_int_of_inFix61 h21, aIn61_int_of_inFix61 h22, aIn61_int_of_inFix61 h23, aIn61_int_of_inFix61 h24,
      aIn61_int_of_inFix61 h25, aIn61_int_of_inFix61 h26, aIn61_int_of_inFix61 h27, aIn61_int_of_inFix61 h28,
      aIn61_int_of_inFix61 h29, aIn61_int_of_inFix61 h30, aIn61_int_of_inFix61 h31, aIn61_int_of_inFix61 h32,
      aIn61_int_of_inFix61 h33, aIn61_int_of_inFix61 h34, ite_true, lifecycle_aval_eq_typed h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13, lease_aval_eq_typed h33 h34, obj_common_aval_eq_typed h7 h14 h15 h16 h17 h18 h19 h20 h23 h25 h26
      h27 h28 h29 h32, obj_target_aval_eq_typed h17 h23 h30]
  by_cases b1 : os_acc_lifecycle_ok_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
      cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = true
  simp only [b1, ite_true, dite_true]; by_cases b2 : os_acc_lease_ok_typed now_ms lease_exp = true
  simp only [b2, ite_true, dite_true]
  by_cases b3 : os_acc_obj_common_ok_typed caller_dom cap_space target_space cap_obj_id target_obj_id cap_grantor
      cap_pol_ep obj_pol_ep cap_types cap_flags cap_max_cls conf_cls sealed obj_owner scope_ok = true
  simp only [b3, ite_true, dite_true]; by_cases b4 : os_acc_obj_target_ok_typed target_obj_id cap_types obj_type = true
  simp only [b4, ite_true, dite_true]; exact visible_mode_aval_eq_typed h7 h29 h27 h21 h22 h24 h31; simp only [b4]; rfl
  simp only [b3]; rfl; simp only [b2]; rfl; simp only [b1]; rfl

theorem aTruth_aIsFix61_eq (v : AVal) : aTruth (aIsFix61 v) = aIn61 v := by
  (cases v); (all_goals try rfl); rename_i n; unfold aIsFix61 aIn61; by_cases h : -1152921504606846976 <= n /\ n <=
      1152921504606846975; simp only [decide_eq_true h, ite_true]; rfl; simp only [decide_eq_false h]; rfl

theorem aIn61_int_elim {n : Int} (h : aIn61 (AVal.int n) = true) : inFix61 n := by
  unfold aIn61 at h; unfold inFix61; exact of_decide_eq_true h

theorem aPairp_true_iff (v : AVal) : aTruth (aPairp v) = true <-> Exists (fun a => Exists (fun b => v = AVal.pair a b)) := by
  cases v with
  | pair a b => exact Iff.intro (fun _ => (.intro a (.intro b rfl))) (fun _ => rfl)
  | _ => exact Iff.intro (fun h => by contradiction) (fun (.intro _ (.intro _ h)) => by contradiction)

theorem aIsFix61_true_iff (v : AVal) : aTruth (aIsFix61 v) = true <-> Exists (fun n => v = AVal.int n /\ inFix61 n) := by
  rw [aTruth_aIsFix61_eq]; cases v with
  | int n =>
    exact Iff.intro (fun h => (.intro n (.intro rfl (aIn61_int_elim h))))
        (fun (.intro m (.intro hm hi)) => by injection hm with hm; subst hm; exact aIn61_int_of_inFix61 hi)
  | _ => exact Iff.intro (fun h => by contradiction) (fun (.intro _ (.intro h _)) => by contradiction)

theorem decodeEntry10_all_inFix61 {e : AVal} {r : Entry10} (hd : decodeEntry10 e = some r) : inFix61 r.obj_id /\ inFix61
    r.space_id /\ inFix61 r.conf_cls /\ inFix61 r.sealed /\ inFix61 r.owner_dom /\ inFix61 r.type_bit /\ inFix61
    r.obj_sinks /\ inFix61 r.obj_pol_ep /\ inFix61 r.obj_erased /\ inFix61 r.scope_ok := by
  unfold decodeEntry10 at hd; split at hd <;> try contradiction
  split at hd <;> try contradiction
  rename_i hok; injection hd with hd; subst hd; simp only [Bool.and_eq_true] at hok
  exact .intro (aIn61_int_elim hok.1.1.1.1.1.1.1.1.1) (.intro (aIn61_int_elim hok.1.1.1.1.1.1.1.1.2)
    (.intro (aIn61_int_elim hok.1.1.1.1.1.1.1.2) (.intro (aIn61_int_elim hok.1.1.1.1.1.1.2)
    (.intro (aIn61_int_elim hok.1.1.1.1.1.2) (.intro (aIn61_int_elim hok.1.1.1.1.2)
    (.intro (aIn61_int_elim hok.1.1.1.2) (.intro (aIn61_int_elim hok.1.1.2) (.intro (aIn61_int_elim hok.1.2)
    (aIn61_int_elim hok.2)))))))))

theorem decodeEntry10_erased_inFix61 {e : AVal} {r : Entry10} (hd : decodeEntry10 e = some r) : inFix61 r.obj_erased :=
  (decodeEntry10_all_inFix61 hd).2.2.2.2.2.2.2.2.1

def isEntry10Shape (e : AVal) : Prop :=
  Exists fun f0 => Exists fun f1 => Exists fun f2 => Exists fun f3 =>
  Exists fun f4 => Exists fun f5 => Exists fun f6 => Exists fun f7 =>
  Exists fun f8 => Exists fun f9 =>
    e = AVal.pair (AVal.int f0) (AVal.pair (AVal.int f1) (AVal.pair (AVal.int f2)
        (AVal.pair (AVal.int f3) (AVal.pair (AVal.int f4) (AVal.pair (AVal.int f5)
        (AVal.pair (AVal.int f6) (AVal.pair (AVal.int f7) (AVal.pair (AVal.int f8) (AVal.int f9))))))))) /\
    inFix61 f0 /\ inFix61 f1 /\ inFix61 f2 /\ inFix61 f3 /\ inFix61 f4 /\
    inFix61 f5 /\ inFix61 f6 /\ inFix61 f7 /\ inFix61 f8 /\ inFix61 f9

theorem decodeEntry10_none_of_not_shape {e : AVal} (h : Not (isEntry10Shape e)) : decodeEntry10 e = none := by
  cases hd : decodeEntry10 e; rfl; exfalso; unfold decodeEntry10 at hd; split at hd <;> try contradiction
  split at hd <;> try contradiction
  rename_i f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 hok; simp only [Bool.and_eq_true] at hok
  exact h (.intro f0 (.intro f1 (.intro f2 (.intro f3 (.intro f4 (.intro f5 (.intro f6 (.intro f7 (.intro f8
    (.intro f9 (.intro rfl (.intro (aIn61_int_elim hok.1.1.1.1.1.1.1.1.1)
    (.intro (aIn61_int_elim hok.1.1.1.1.1.1.1.1.2) (.intro (aIn61_int_elim hok.1.1.1.1.1.1.1.2)
    (.intro (aIn61_int_elim hok.1.1.1.1.1.1.2) (.intro (aIn61_int_elim hok.1.1.1.1.1.2)
    (.intro (aIn61_int_elim hok.1.1.1.1.2) (.intro (aIn61_int_elim hok.1.1.1.2) (.intro (aIn61_int_elim hok.1.1.2)
    (.intro (aIn61_int_elim hok.1.2) (aIn61_int_elim hok.2)))))))))))))))))))))

-- Helper: exact single-row guard truth equality against decodeEntry10 + entry_visible_core_typed
theorem filter_row_pred_eq [AValModel]
    (e : AVal)
    (cap_active anc_alive cap_boot live_boot cap_owner caller_dom
     cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
     cap_space cap_obj_id cap_grantor cap_pol_ep
     cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls now_ms lease_exp : Int)
    (h1 : inFix61 cap_active) (h3 : inFix61 anc_alive) (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot)
    (h6 : inFix61 cap_owner) (h7 : inFix61 caller_dom) (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen)
    (h10 : inFix61 cap_obj_ep) (h11 : inFix61 live_obj_ep) (h12 : inFix61 cap_slot_ep) (h13 : inFix61 live_slot_ep)
    (h14 : inFix61 cap_space) (h16 : inFix61 cap_obj_id) (h18 : inFix61 cap_grantor) (h19 : inFix61 cap_pol_ep)
    (h21 : inFix61 cap_ops) (h22 : inFix61 req_ops_mask) (h23 : inFix61 cap_types) (h24 : inFix61 cap_sinks)
    (h25 : inFix61 cap_flags) (h26 : inFix61 cap_max_cls) (h33 : inFix61 now_ms) (h34 : inFix61 lease_exp) :
    aTruth (if aTruth (aPairp e) then
      if aTruth (aIsFix61 (aCar e)) then
      if aTruth (aPairp (aCdr e)) then
      if aTruth (aIsFix61 (aCar (aCdr e))) then
      if aTruth (aPairp (aCdr (aCdr e))) then
      if aTruth (aIsFix61 (aCar (aCdr (aCdr e)))) then
      if aTruth (aPairp (aCdr (aCdr (aCdr e)))) then
      if aTruth (aIsFix61 (aCar (aCdr (aCdr (aCdr e))))) then
      if aTruth (aPairp (aCdr (aCdr (aCdr (aCdr e))))) then
      if aTruth (aIsFix61 (aCar (aCdr (aCdr (aCdr (aCdr e)))))) then
      if aTruth (aPairp (aCdr (aCdr (aCdr (aCdr (aCdr e)))))) then
      if aTruth (aIsFix61 (aCar (aCdr (aCdr (aCdr (aCdr (aCdr e))))))) then
      if aTruth (aPairp (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e))))))) then
      if aTruth (aIsFix61 (aCar (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e)))))))) then
      if aTruth (aPairp (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e)))))))) then
      if aTruth (aIsFix61 (aCar (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e))))))))) then
      if aTruth (aPairp (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e))))))))) then
      if aTruth (aIsFix61 (aCar (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e)))))))))) then
      if aTruth (aIsFix61 (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e)))))))))) then
        os_acc_entry_visible_core (AVal.int cap_active)
          (aCar (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e))))))))) (AVal.int anc_alive)
          (AVal.int cap_boot) (AVal.int live_boot) (AVal.int cap_owner) (AVal.int caller_dom)
          (AVal.int cap_gen) (AVal.int caller_gen) (AVal.int cap_obj_ep) (AVal.int live_obj_ep)
          (AVal.int cap_slot_ep) (AVal.int live_slot_ep) (AVal.int cap_space) (aCar (aCdr e))
          (AVal.int cap_obj_id) (aCar e) (AVal.int cap_grantor) (AVal.int cap_pol_ep)
          (aCar (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e))))))))
          (AVal.int cap_ops) (AVal.int req_ops_mask) (AVal.int cap_types) (AVal.int cap_sinks)
          (AVal.int cap_flags) (AVal.int cap_max_cls) (aCar (aCdr (aCdr e)))
          (aCar (aCdr (aCdr (aCdr e)))) (aCar (aCdr (aCdr (aCdr (aCdr e)))))
          (aCar (aCdr (aCdr (aCdr (aCdr (aCdr e))))))
          (aCar (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e)))))))
          (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr (aCdr e)))))))))
          (AVal.int now_ms) (AVal.int lease_exp)
      else AVal.nil else AVal.nil else AVal.nil else AVal.nil else AVal.nil
      else AVal.nil else AVal.nil else AVal.nil else AVal.nil else AVal.nil
      else AVal.nil else AVal.nil else AVal.nil else AVal.nil else AVal.nil
      else AVal.nil else AVal.nil else AVal.nil else AVal.nil) =
    (match decodeEntry10 e with
     | some r => os_acc_entry_visible_core_typed cap_active r.obj_erased anc_alive cap_boot live_boot
         cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
         cap_space r.space_id cap_obj_id r.obj_id cap_grantor cap_pol_ep r.obj_pol_ep
         cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls
         r.conf_cls r.sealed r.owner_dom r.type_bit r.obj_sinks r.scope_ok now_ms lease_exp
     | none => false) := by
  by_cases hs : isEntry10Shape e
  cases hs; rename_i f0 xq4885; cases xq4885; rename_i f1 xq4886; cases xq4886; rename_i f2 xq4887; cases xq4887;
      rename_i f3 xq4888; cases xq4888; rename_i f4 xq4889; cases xq4889; rename_i f5 xq4890; cases xq4890; rename_i f6
      xq4891; cases xq4891; rename_i f7 xq4892; cases xq4892; rename_i f8 xq4893; cases xq4893; rename_i f9 xq4894;
      cases xq4894; rename_i xq4895 xq4896; subst xq4895; cases xq4896; rename_i g0 xq4897; cases xq4897; rename_i g1
      xq4898; cases xq4898; rename_i g2 xq4899; cases xq4899; rename_i g3 xq4900; cases xq4900; rename_i g4 xq4901;
      cases xq4901; rename_i g5 xq4902; cases xq4902; rename_i g6 xq4903; cases xq4903; rename_i g7 xq4904; cases
      xq4904; rename_i g8 g9
  have ht : aTruth aTrue = true := rfl
  simp only [aPairp, aCar_pair, aCdr_pair, aTruth_aIsFix61_eq, decodeEntry10, ht, aIn61_int_of_inFix61 g0,
      aIn61_int_of_inFix61 g1, aIn61_int_of_inFix61 g2, aIn61_int_of_inFix61 g3, aIn61_int_of_inFix61 g4,
      aIn61_int_of_inFix61 g5, aIn61_int_of_inFix61 g6, aIn61_int_of_inFix61 g7, aIn61_int_of_inFix61 g8,
      aIn61_int_of_inFix61 g9, Bool.true_and, ite_true]
  exact entry_visible_aval_eq_typed h1 g8 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 g1 h16 g0 h18 h19 g7 h21 h22 h23 h24
      h25 h26 g2 g3 g4 g5 g6 g9 h33 h34
  rw [decodeEntry10_none_of_not_shape hs]; simp only [aTruth_ite_nil]
  cases b0 : aTruth (aPairp e); simp only [Bool.false_and]
  have xq4905 := (aPairp_true_iff e).mp b0; cases xq4905; rename_i x0 xq4906; cases xq4906; rename_i t0 xq4907; subst
      xq4907; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b1 : aTruth (aIsFix61 x0); simp only [Bool.false_and]
  have xq4908 := (aIsFix61_true_iff x0).mp b1; cases xq4908; rename_i f0 xq4909; cases xq4909; rename_i xq4910 g0; subst
      xq4910; simp only [Bool.true_and]
  cases b2 : aTruth (aPairp t0); simp only [Bool.false_and]
  have xq4911 := (aPairp_true_iff t0).mp b2; cases xq4911; rename_i x1 xq4912; cases xq4912; rename_i t1 xq4913; subst
      xq4913; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b3 : aTruth (aIsFix61 x1); simp only [Bool.false_and]
  have xq4914 := (aIsFix61_true_iff x1).mp b3; cases xq4914; rename_i f1 xq4915; cases xq4915; rename_i xq4916 g1; subst
      xq4916; simp only [Bool.true_and]
  cases b4 : aTruth (aPairp t1); simp only [Bool.false_and]
  have xq4917 := (aPairp_true_iff t1).mp b4; cases xq4917; rename_i x2 xq4918; cases xq4918; rename_i t2 xq4919; subst
      xq4919; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b5 : aTruth (aIsFix61 x2); simp only [Bool.false_and]
  have xq4920 := (aIsFix61_true_iff x2).mp b5; cases xq4920; rename_i f2 xq4921; cases xq4921; rename_i xq4922 g2; subst
      xq4922; simp only [Bool.true_and]
  cases b6 : aTruth (aPairp t2); simp only [Bool.false_and]
  have xq4923 := (aPairp_true_iff t2).mp b6; cases xq4923; rename_i x3 xq4924; cases xq4924; rename_i t3 xq4925; subst
      xq4925; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b7 : aTruth (aIsFix61 x3); simp only [Bool.false_and]
  have xq4926 := (aIsFix61_true_iff x3).mp b7; cases xq4926; rename_i f3 xq4927; cases xq4927; rename_i xq4928 g3; subst
      xq4928; simp only [Bool.true_and]
  cases b8 : aTruth (aPairp t3); simp only [Bool.false_and]
  have xq4929 := (aPairp_true_iff t3).mp b8; cases xq4929; rename_i x4 xq4930; cases xq4930; rename_i t4 xq4931; subst
      xq4931; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b9 : aTruth (aIsFix61 x4); simp only [Bool.false_and]
  have xq4932 := (aIsFix61_true_iff x4).mp b9; cases xq4932; rename_i f4 xq4933; cases xq4933; rename_i xq4934 g4; subst
      xq4934; simp only [Bool.true_and]
  cases b10 : aTruth (aPairp t4); simp only [Bool.false_and]
  have xq4935 := (aPairp_true_iff t4).mp b10; cases xq4935; rename_i x5 xq4936; cases xq4936; rename_i t5 xq4937; subst
      xq4937; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b11 : aTruth (aIsFix61 x5); simp only [Bool.false_and]
  have xq4938 := (aIsFix61_true_iff x5).mp b11; cases xq4938; rename_i f5 xq4939; cases xq4939; rename_i xq4940 g5;
      subst xq4940; simp only [Bool.true_and]
  cases b12 : aTruth (aPairp t5); simp only [Bool.false_and]
  have xq4941 := (aPairp_true_iff t5).mp b12; cases xq4941; rename_i x6 xq4942; cases xq4942; rename_i t6 xq4943; subst
      xq4943; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b13 : aTruth (aIsFix61 x6); simp only [Bool.false_and]
  have xq4944 := (aIsFix61_true_iff x6).mp b13; cases xq4944; rename_i f6 xq4945; cases xq4945; rename_i xq4946 g6;
      subst xq4946; simp only [Bool.true_and]
  cases b14 : aTruth (aPairp t6); simp only [Bool.false_and]
  have xq4947 := (aPairp_true_iff t6).mp b14; cases xq4947; rename_i x7 xq4948; cases xq4948; rename_i t7 xq4949; subst
      xq4949; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b15 : aTruth (aIsFix61 x7); simp only [Bool.false_and]
  have xq4950 := (aIsFix61_true_iff x7).mp b15; cases xq4950; rename_i f7 xq4951; cases xq4951; rename_i xq4952 g7;
      subst xq4952; simp only [Bool.true_and]
  cases b16 : aTruth (aPairp t7); simp only [Bool.false_and]
  have xq4953 := (aPairp_true_iff t7).mp b16; cases xq4953; rename_i x8 xq4954; cases xq4954; rename_i x9 xq4955; subst
      xq4955; simp only [aCar_pair, aCdr_pair, Bool.true_and]
  cases b17 : aTruth (aIsFix61 x8); simp only [Bool.false_and]
  have xq4956 := (aIsFix61_true_iff x8).mp b17; cases xq4956; rename_i f8 xq4957; cases xq4957; rename_i xq4958 g8;
      subst xq4958; simp only [Bool.true_and]
  cases b18 : aTruth (aIsFix61 x9); simp only [Bool.false_and]
  have xq4959 := (aIsFix61_true_iff x9).mp b18; cases xq4959; rename_i f9 xq4960; cases xq4960; rename_i xq4961 g9;
      subst xq4961
  exact absurd (.intro f0 (.intro f1 (.intro f2 (.intro f3 (.intro f4 (.intro f5
      (.intro f6 (.intro f7 (.intro f8 (.intro f9 (.intro rfl (.intro g0 (.intro g1
      (.intro g2 (.intro g3 (.intro g4 (.intro g5 (.intro g6 (.intro g7 (.intro g8 g9)))))))))))))))))))) hs

-- A10: Exact Projection Filter over raw extracted AVal list function
theorem A10_projection_exact_filter [AValModel]
    (xs : List AVal) (fuel : Nat) (hfuel : fuel >= xs.length + 1)
    (cap_active anc_alive cap_boot live_boot cap_owner caller_dom
     cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
     cap_space cap_obj_id cap_grantor cap_pol_ep
     cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls now_ms lease_exp : Int)
    (h1 : inFix61 cap_active) (h3 : inFix61 anc_alive) (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot)
    (h6 : inFix61 cap_owner) (h7 : inFix61 caller_dom) (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen)
    (h10 : inFix61 cap_obj_ep) (h11 : inFix61 live_obj_ep) (h12 : inFix61 cap_slot_ep) (h13 : inFix61 live_slot_ep)
    (h14 : inFix61 cap_space) (h16 : inFix61 cap_obj_id) (h18 : inFix61 cap_grantor) (h19 : inFix61 cap_pol_ep)
    (h21 : inFix61 cap_ops) (h22 : inFix61 req_ops_mask) (h23 : inFix61 cap_types) (h24 : inFix61 cap_sinks)
    (h25 : inFix61 cap_flags) (h26 : inFix61 cap_max_cls) (h33 : inFix61 now_ms) (h34 : inFix61 lease_exp) :
    os_acc_filter_object_entries fuel (encodeProperList xs) (AVal.int cap_active) (AVal.int anc_alive)
      (AVal.int cap_boot) (AVal.int live_boot) (AVal.int cap_owner) (AVal.int caller_dom)
      (AVal.int cap_gen) (AVal.int caller_gen) (AVal.int cap_obj_ep) (AVal.int live_obj_ep)
      (AVal.int cap_slot_ep) (AVal.int live_slot_ep) (AVal.int cap_space) (AVal.int cap_obj_id)
      (AVal.int cap_grantor) (AVal.int cap_pol_ep) (AVal.int cap_ops) (AVal.int req_ops_mask)
      (AVal.int cap_types) (AVal.int cap_sinks) (AVal.int cap_flags) (AVal.int cap_max_cls)
      (AVal.int now_ms) (AVal.int lease_exp) =
    encodeProperList (xs.filter (fun e =>
      match decodeEntry10 e with
      | some r => os_acc_entry_visible_core_typed cap_active r.obj_erased anc_alive cap_boot live_boot
          cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
          cap_space r.space_id cap_obj_id r.obj_id cap_grantor cap_pol_ep r.obj_pol_ep
          cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls
          r.conf_cls r.sealed r.owner_dom r.type_bit r.obj_sinks r.scope_ok now_ms lease_exp
      | none => false)) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold os_acc_filter_object_entries encodeProperList
      simp only [aGuardTy, aIsList, aGuard, aIn61_int_of_inFix61 h1, aIn61_int_of_inFix61 h3, aIn61_int_of_inFix61 h4,
          aIn61_int_of_inFix61 h5, aIn61_int_of_inFix61 h6, aIn61_int_of_inFix61 h7, aIn61_int_of_inFix61 h8,
          aIn61_int_of_inFix61 h9, aIn61_int_of_inFix61 h10, aIn61_int_of_inFix61 h11, aIn61_int_of_inFix61 h12,
          aIn61_int_of_inFix61 h13, aIn61_int_of_inFix61 h14, aIn61_int_of_inFix61 h16, aIn61_int_of_inFix61 h18,
          aIn61_int_of_inFix61 h19, aIn61_int_of_inFix61 h21, aIn61_int_of_inFix61 h22, aIn61_int_of_inFix61 h23,
          aIn61_int_of_inFix61 h24, aIn61_int_of_inFix61 h25, aIn61_int_of_inFix61 h26, aIn61_int_of_inFix61 h33,
          aIn61_int_of_inFix61 h34, aNull, aTruth, ite_true, List.filter]
  | cons hd tl ih =>
    cases fuel with
    | zero => simp only [List.length] at hfuel; omega
    | succ f =>
      (have hf' : f >= tl.length + 1 := by simp only [List.length] at hfuel; omega); have hrec := ih f hf'; have
          hcar : aCar (encodeProperList (hd :: tl)) = hd := rfl; have hcdr : aCdr (encodeProperList (hd :: tl)) =
          encodeProperList tl := rfl; unfold os_acc_filter_object_entries; dsimp only; rw [hcar, hcdr, hrec]
      simp only [encodeProperList, aGuardTy, aIsList_pair, aGuard, aIn61_int_of_inFix61 h1, aIn61_int_of_inFix61 h3,
          aIn61_int_of_inFix61 h4, aIn61_int_of_inFix61 h5, aIn61_int_of_inFix61 h6, aIn61_int_of_inFix61 h7,
          aIn61_int_of_inFix61 h8, aIn61_int_of_inFix61 h9, aIn61_int_of_inFix61 h10, aIn61_int_of_inFix61 h11,
          aIn61_int_of_inFix61 h12, aIn61_int_of_inFix61 h13, aIn61_int_of_inFix61 h14, aIn61_int_of_inFix61 h16,
          aIn61_int_of_inFix61 h18, aIn61_int_of_inFix61 h19, aIn61_int_of_inFix61 h21, aIn61_int_of_inFix61 h22,
          aIn61_int_of_inFix61 h23, aIn61_int_of_inFix61 h24, aIn61_int_of_inFix61 h25, aIn61_int_of_inFix61 h26,
          aIn61_int_of_inFix61 h33, aIn61_int_of_inFix61 h34, aNull_pair, aTruth_nil, aCons, Bool.false_eq_true,
          ite_true, ite_false]
      have hrow := filter_row_pred_eq hd cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
          cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space cap_obj_id cap_grantor cap_pol_ep cap_ops
          req_ops_mask cap_types cap_sinks cap_flags cap_max_cls now_ms lease_exp h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
          h13 h14 h16 h18 h19 h21 h22 h23 h24 h25 h26 h33 h34
      rw [hrow]; simp only [List.filter]
      cases hkeep : (match decodeEntry10 hd with
        | some r => os_acc_entry_visible_core_typed cap_active r.obj_erased anc_alive cap_boot live_boot
            cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
            cap_space r.space_id cap_obj_id r.obj_id cap_grantor cap_pol_ep r.obj_pol_ep
            cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls
            r.conf_cls r.sealed r.owner_dom r.type_bit r.obj_sinks r.scope_ok now_ms lease_exp
        | none => false)
      simp only [Bool.false_eq_true, ite_false, aIsList_encodeProperList, ite_true]
      simp only [ite_true, encodeProperList, aIsList_pair]

-- Helper: filtering with an everywhere-false predicate produces []
theorem list_filter_false {α : Type} (xs : List α) (p : α -> Bool) (hp : ∀ x, p x = false) :
    xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [List.filter, hp h, ih]

-- Helper: filtering with a predicate false on all elements of xs produces []
theorem list_filter_false_mem {α : Type} (xs : List α) (p : α -> Bool)
    (hp : ∀ x, List.Mem x xs -> p x = false) :
    xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    have h0 : p h = false := hp h (List.Mem.head t); have ht : forall x, List.Mem x t -> p x =
        false := fun x hx => hp x (List.Mem.tail h hx); simp only [List.filter, h0, ih ht]

-- A10b: Under req_ops_mask in {1, 33}, ANY invalid in-domain lifecycle or lease forces filter_object_entries = AVal.nil
theorem A10b_filter_invalid_lifecycle_or_lease_nil [AValModel] (xs : List AVal) (fuel : Nat)
    (hfuel : fuel >= xs.length + 1) (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space cap_obj_id cap_grantor cap_pol_ep cap_ops req_ops_mask
    cap_types cap_sinks cap_flags cap_max_cls now_ms lease_exp : Int) (h1 : inFix61 cap_active) (h3 : inFix61 anc_alive)
    (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot) (h6 : inFix61 cap_owner) (h7 : inFix61 caller_dom)
    (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen) (h10 : inFix61 cap_obj_ep) (h11 : inFix61 live_obj_ep)
    (h12 : inFix61 cap_slot_ep) (h13 : inFix61 live_slot_ep) (h14 : inFix61 cap_space) (h16 : inFix61 cap_obj_id)
    (h18 : inFix61 cap_grantor) (h19 : inFix61 cap_pol_ep) (h21 : inFix61 cap_ops) (h22 : inFix61 req_ops_mask)
    (h23 : inFix61 cap_types) (h24 : inFix61 cap_sinks) (h25 : inFix61 cap_flags) (h26 : inFix61 cap_max_cls)
    (h33 : inFix61 now_ms) (h34 : inFix61 lease_exp) (_hmask : req_ops_mask = 1 \/ req_ops_mask = 33)
    (hbad : os_acc_lifecycle_ok_typed cap_active 0 anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = false \/ os_acc_lease_ok_typed now_ms lease_exp = false) :
    os_acc_filter_object_entries fuel (encodeProperList xs) (AVal.int cap_active) (AVal.int anc_alive)
    (AVal.int cap_boot) (AVal.int live_boot) (AVal.int cap_owner) (AVal.int caller_dom) (AVal.int cap_gen)
    (AVal.int caller_gen) (AVal.int cap_obj_ep) (AVal.int live_obj_ep) (AVal.int cap_slot_ep) (AVal.int live_slot_ep)
    (AVal.int cap_space) (AVal.int cap_obj_id) (AVal.int cap_grantor) (AVal.int cap_pol_ep) (AVal.int cap_ops)
    (AVal.int req_ops_mask) (AVal.int cap_types) (AVal.int cap_sinks) (AVal.int cap_flags) (AVal.int cap_max_cls)
    (AVal.int now_ms) (AVal.int lease_exp) = AVal.nil := by
  rw [A10_projection_exact_filter xs fuel hfuel cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
      caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space cap_obj_id cap_grantor cap_pol_ep cap_ops
      req_ops_mask cap_types cap_sinks cap_flags cap_max_cls now_ms lease_exp h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      h14 h16 h18 h19 h21 h22 h23 h24 h25 h26 h33 h34]
  have hall : ∀ e, (match decodeEntry10 e with
      | some r => os_acc_entry_visible_core_typed cap_active r.obj_erased anc_alive cap_boot live_boot
          cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
          cap_space r.space_id cap_obj_id r.obj_id cap_grantor cap_pol_ep r.obj_pol_ep
          cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls
          r.conf_cls r.sealed r.owner_dom r.type_bit r.obj_sinks r.scope_ok now_ms lease_exp
      | none => false) = false := by
    intro e
    cases hd : decodeEntry10 e with
    | none => rfl
    | some r =>
      have hre := decodeEntry10_erased_inFix61 hd
      rcases hbad with hlc0 | hle0
      . have hlcr : os_acc_lifecycle_ok_typed cap_active r.obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
            cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = false := by
          cases hok : os_acc_lifecycle_ok_typed cap_active r.obj_erased anc_alive cap_boot live_boot cap_owner caller_dom
              cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
          . rfl
          . have er0 := (lifecycle_ok_elim h1 hre h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hok).2.1
            rw [er0] at hok
            rw [hok] at hlc0
            contradiction
        unfold os_acc_entry_visible_core_typed
        simp only [hlcr]; rfl
      . unfold os_acc_entry_visible_core_typed
        simp only [hle0, Bool.false_eq_true, dite_false]
        split <;> rfl
  rw [list_filter_false xs _ hall]; rfl

-- ===========================================================================
-- A11: Ancestor Chain Revocation
-- ===========================================================================

theorem A11_ancestor_chain_revoke (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int) (hd : inFix61 depth) (x0 : inFix61 h0)
    (x1 : inFix61 h1) (x2 : inFix61 h2) (x3 : inFix61 h3) (x4 : inFix61 h4) (x5 : inFix61 h5) (x6 : inFix61 h6)
    (x7 : inFix61 h7) (hbad : depth < 0 \/ depth > 8 \/ (0 < depth /\ Not (h0 = 31)) \/ (1 < depth /\ Not (h1 = 31)) \/
    (2 < depth /\ Not (h2 = 31)) \/ (3 < depth /\ Not (h3 = 31)) \/ (4 < depth /\ Not (h4 = 31)) \/
    (5 < depth /\ Not (h5 = 31)) \/ (6 < depth /\ Not (h6 = 31)) \/ (7 < depth /\ Not (h7 = 31))) :
    os_acc_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = false := by
  cases h : os_acc_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7
  . rfl
  . have e := chain_alive_elim hd x0 x1 x2 x3 x4 x5 x6 x7 h
    rcases hbad with b | b | ⟨hlt, hne⟩ | ⟨hlt, hne⟩ | ⟨hlt, hne⟩ | ⟨hlt, hne⟩ | ⟨hlt, hne⟩ | ⟨hlt, hne⟩ | ⟨hlt, hne⟩ | ⟨hlt, hne⟩
    . exfalso; omega
    . exfalso; omega
    . exact absurd (e.2.2.1.2.2.1 hlt) hne
    . exact absurd (e.2.2.2.1.2.2.1 hlt) hne
    . exact absurd (e.2.2.2.2.1.2.2.1 hlt) hne
    . exact absurd (e.2.2.2.2.2.1.2.2.1 hlt) hne
    . exact absurd (e.2.2.2.2.2.2.1.2.2.1 hlt) hne
    . exact absurd (e.2.2.2.2.2.2.2.1.2.2.1 hlt) hne
    . exact absurd (e.2.2.2.2.2.2.2.2.1.2.2.1 hlt) hne
    . exact absurd (e.2.2.2.2.2.2.2.2.2.2.2.1 hlt) hne

theorem A11b_anc_dead_denies_all [AValModel] (xs : List AVal) (fuel : Nat) (hfuel : fuel >= xs.length + 1)
    (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom c_owner cap_gen caller_gen cap_obj_ep
    live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep
    obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_meta cap_flags cap_max_cls conf_cls sealed new_cls
    new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner
    obj_type scope_ok req_op req_sink s_oneshot slot_active quarantined now_ms lease_exp p_kind c_kind c_scoped t_ex
    t_own t_cls t_ty t_pep t_fg c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease p_depth c_depth c_obj_ep snok
    dslots tuntr : Int) (h1 : inFix61 cap_active) (h2 : inFix61 obj_erased) (h3 : inFix61 anc_alive)
    (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot) (h6 : inFix61 cap_owner) (h7 : inFix61 caller_dom)
    (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen) (h10 : inFix61 cap_obj_ep) (h11 : inFix61 live_obj_ep)
    (h12 : inFix61 cap_slot_ep) (h13 : inFix61 live_slot_ep) (h14 : inFix61 cap_space) (h16 : inFix61 cap_obj_id)
    (h18 : inFix61 cap_grantor) (h19 : inFix61 cap_pol_ep) (h20 : inFix61 obj_pol_ep) (h21 : inFix61 cap_ops)
    (h22 : inFix61 req_ops_mask) (h23 : inFix61 cap_types) (h24 : inFix61 cap_sinks) (h25 : inFix61 cap_flags)
    (h26 : inFix61 cap_max_cls) (hso1 : inFix61 s_oneshot) (hsa : inFix61 slot_active) (hso : inFix61 scope_ok)
    (hq : inFix61 quarantined) (h33 : inFix61 now_ms) (h34 : inFix61 lease_exp)
    (hdead : Not (anc_alive = 1)) : os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot
    cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space
    cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags cap_max_cls
    conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm
    dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp = false /\ os_acc_entry_visible_core_typed
    cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep
    cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops
    req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed obj_owner obj_type old_sinks scope_ok now_ms
    lease_exp = false /\ os_acc_flow_allowed_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner
    caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id
    target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks cap_types cap_flags cap_max_cls conf_cls sealed
    old_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type old_sinks scope_ok req_sink now_ms lease_exp =
    false /\ os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms
    lease_exp = false /\ os_acc_derive_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
    c_owner cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id
    target_obj_id p_kind c_kind c_scoped t_ex t_own t_cls t_ty t_pep t_fg cap_grantor cap_pol_ep cap_ops cap_types
    cap_sinks cap_meta cap_flags cap_max_cls lease_exp p_depth c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease
    c_depth c_obj_ep snok dslots tuntr now_ms = false /\ os_acc_stream_chunk_ok_typed obj_erased anc_alive s_oneshot
    slot_active cap_slot_ep live_slot_ep cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep
    live_obj_ep cap_pol_ep obj_pol_ep scope_ok quarantined now_ms lease_exp = false /\ os_acc_filter_object_entries fuel
    (encodeProperList xs) (AVal.int cap_active) (AVal.int anc_alive) (AVal.int cap_boot) (AVal.int live_boot)
    (AVal.int cap_owner) (AVal.int caller_dom) (AVal.int cap_gen) (AVal.int caller_gen) (AVal.int cap_obj_ep)
    (AVal.int live_obj_ep) (AVal.int cap_slot_ep) (AVal.int live_slot_ep) (AVal.int cap_space) (AVal.int cap_obj_id)
    (AVal.int cap_grantor) (AVal.int cap_pol_ep) (AVal.int cap_ops) (AVal.int req_ops_mask) (AVal.int cap_types)
    (AVal.int cap_sinks) (AVal.int cap_flags) (AVal.int cap_max_cls) (AVal.int now_ms) (AVal.int lease_exp) =
    AVal.nil := by
  have hz : inFix61 0 := by unfold inFix61; omega
  have hlc : forall oe, inFix61 oe -> os_acc_lifecycle_ok_typed cap_active oe anc_alive cap_boot live_boot cap_owner
      caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep = false := by
    intro oe hoe; refine Bool.eq_false_iff.mpr fun h => ?_
    exact absurd (lifecycle_ok_elim h1 hoe h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h).2.2.1 hdead
  have hlc_e := hlc obj_erased h2; have hlc_0 := hlc 0 hz; refine (.intro ?_ (.intro ?_
      (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_)))))); unfold os_acc_fs_allowed_core_typed; simp only [hlc_e]; rfl;
      unfold os_acc_entry_visible_core_typed; simp only [hlc_e]; rfl; unfold os_acc_flow_allowed_core_typed; simp only
      [hlc_e]; rfl; unfold os_acc_egress_allowed_core_typed; simp only [hlc_0]; rfl; unfold
      os_acc_derive_allowed_core_typed; simp only [hlc_0]; rfl; refine Bool.eq_false_iff.mpr fun h => ?_; exact absurd
      (stream_chunk_ok_elim h2 h3 hso1 hsa h12 h13 h4 h5 h6 h7 h8 h9 h10 h11 h19 h20 hso hq h33 h34 h).2.2.1 hdead
  . rw [A10_projection_exact_filter xs fuel hfuel cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
        caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space cap_obj_id cap_grantor cap_pol_ep cap_ops
        req_ops_mask cap_types cap_sinks cap_flags cap_max_cls now_ms lease_exp h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        h14 h16 h18 h19 h21 h22 h23 h24 h25 h26 h33 h34]
    have hall : ∀ e, (match decodeEntry10 e with
        | some r => os_acc_entry_visible_core_typed cap_active r.obj_erased anc_alive cap_boot live_boot
            cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
            cap_space r.space_id cap_obj_id r.obj_id cap_grantor cap_pol_ep r.obj_pol_ep
            cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls
            r.conf_cls r.sealed r.owner_dom r.type_bit r.obj_sinks r.scope_ok now_ms lease_exp
        | none => false) = false := by
      intro e
      cases hd : decodeEntry10 e with
      | none => rfl
      | some r =>
        have hre : inFix61 r.obj_erased := decodeEntry10_erased_inFix61 hd
        unfold os_acc_entry_visible_core_typed
        simp only [hlc r.obj_erased hre]; rfl
    rw [list_filter_false xs _ hall]; rfl

-- ===========================================================================
-- A12: Scoped-Object Confinement
-- ===========================================================================

theorem A12_scoped_obj_confinement (cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm dom_fhwm dom_sinks_ceil
    obj_owner obj_type scope_ok req_op req_sink now_ms lease_exp : Int) (hcd : inFix61 caller_dom)
    (hcs : inFix61 cap_space) (hts : inFix61 target_space) (hcoi : inFix61 cap_obj_id) (htoi : inFix61 target_obj_id)
    (hcgr : inFix61 cap_grantor) (hcpe : inFix61 cap_pol_ep) (hope : inFix61 obj_pol_ep) (hcty : inFix61 cap_types)
    (hcfl : inFix61 cap_flags) (hcmc : inFix61 cap_max_cls) (hcc : inFix61 conf_cls) (hse : inFix61 sealed)
    (hoo : inFix61 obj_owner) (hot : inFix61 obj_type) (hso : inFix61 scope_ok) (hro : inFix61 req_op)
    (hscoped : aFxAndInt cap_flags 2 = 2) : (os_acc_fs_allowed_core_typed cap_active obj_erased anc_alive cap_boot
    live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space
    target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_types cap_sinks cap_flags
    cap_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign space_min_cls dom_hwm
    dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms lease_exp = true \/
    os_acc_entry_visible_core_typed cap_active obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
    caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space target_space cap_obj_id target_obj_id
    cap_grantor cap_pol_ep obj_pol_ep cap_ops req_ops_mask cap_types cap_sinks cap_flags cap_max_cls conf_cls sealed
    obj_owner obj_type old_sinks scope_ok now_ms lease_exp = true \/ os_acc_flow_allowed_core_typed cap_active
    obj_erased anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep
    live_slot_ep cap_space target_space cap_obj_id target_obj_id cap_grantor cap_pol_ep obj_pol_ep cap_ops cap_sinks
    cap_types cap_flags cap_max_cls conf_cls sealed old_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type
    old_sinks scope_ok req_sink now_ms lease_exp = true) -> cap_obj_id = target_obj_id /\ cap_pol_ep = obj_pol_ep /\
    1 <= cap_obj_id /\ cap_obj_id <= ACC_MAX_ID := by
  intro hdisj
  rcases hdisj with hfs | hvis | hfl
  . unfold os_acc_fs_allowed_core_typed at hfs
    split at hfs <;> try contradiction
    split at hfs <;> try contradiction
    split at hfs <;> try contradiction
    split at hfs <;> try contradiction
    rename_i _ _ hc ht
    have ec := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hc
    have et := fs_target_ok_elim htoi hcfl hot hro ht
    have ⟨hid, hpep⟩ := ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hscoped
    rcases et with ⟨_, _, hne2, _, _⟩ | ⟨_, hlo, hhi, _, _⟩
    . exact absurd hscoped hne2
    . exact ⟨hid, hpep, by omega, by omega⟩
  . unfold os_acc_entry_visible_core_typed at hvis
    split at hvis <;> try contradiction
    split at hvis <;> try contradiction
    split at hvis <;> try contradiction
    split at hvis <;> try contradiction
    rename_i _ _ hc ht
    have ec := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hc
    have et := obj_target_ok_elim htoi hot ht
    have ⟨hid, hpep⟩ := ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hscoped
    exact ⟨hid, hpep, by omega, by omega⟩
  . unfold os_acc_flow_allowed_core_typed at hfl
    split at hfl <;> try contradiction
    split at hfl <;> try contradiction
    split at hfl <;> try contradiction
    split at hfl <;> try contradiction
    rename_i _ _ hc ht
    have ec := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hc
    have et := obj_target_ok_elim htoi hot ht
    have ⟨hid, hpep⟩ := ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hscoped
    exact ⟨hid, hpep, by omega, by omega⟩

-- ===========================================================================
-- A13: Scoped-Object Owner, Temporal Policy-Epoch, Foreign Anti-Redist & Non-Owner Class-2 Read-Only
-- ===========================================================================

theorem A13_scoped_obj_owner_and_temporal
    (p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner
     p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep
     p_space c_space p_obj_id c_obj_id p_kind c_kind c_scoped
     t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign
     c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls p_lease p_depth
     c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth
     c_obj_ep scope_narrow_ok dom_slots target_untrusted now_ms
     obj_erased target_space target_obj_id obj_pol_ep req_ops_mask conf_cls sealed
     new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
     space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op req_sink : Int)
    (hcd : inFix61 caller_dom) (hco2 : inFix61 c_owner) (hpoe : inFix61 p_obj_ep)
    (hps : inFix61 p_space) (hcs : inFix61 c_space) (hpoi : inFix61 p_obj_id) (hcoi : inFix61 c_obj_id)
    (hpk : inFix61 p_kind) (hck : inFix61 c_kind) (hcsc : inFix61 c_scoped)
    (htex : inFix61 t_obj_exists) (htow : inFix61 t_obj_owner) (htcl : inFix61 t_obj_cls)
    (htty : inFix61 t_obj_type) (htpe : inFix61 t_obj_pol_ep) (htfg : inFix61 t_obj_foreign)
    (hcgr : inFix61 c_grantor) (hcpe : inFix61 c_pol_ep)
    (hpf : inFix61 p_flags) (hpmc : inFix61 p_max_cls) (hpl : inFix61 p_lease) (hpd : inFix61 p_depth)
    (hcop : inFix61 c_ops) (hcty : inFix61 c_types) (hcsk : inFix61 c_sinks)
    (hcfl : inFix61 c_flags) (hcmc : inFix61 c_max_cls) (hcl : inFix61 c_lease) (hcd2 : inFix61 c_depth)
    (hcoe2 : inFix61 c_obj_ep) (hsn : inFix61 scope_narrow_ok) (hds : inFix61 dom_slots)
    (hts : inFix61 target_space) (htoi : inFix61 target_obj_id) (hope : inFix61 obj_pol_ep)
    (hrom : inFix61 req_ops_mask) (hcc : inFix61 conf_cls) (hse : inFix61 sealed)
    (hnc : inFix61 new_cls) (hns : inFix61 new_sealed) (hos : inFix61 old_sinks)
    (hnsk : inFix61 new_sinks) (hof : inFix61 old_foreign) (hnf : inFix61 new_foreign)
    (hsmc : inFix61 space_min_cls) (hdh : inFix61 dom_hwm) (hdf : inFix61 dom_fhwm)
    (hdsc : inFix61 dom_sinks_ceil) (hoo : inFix61 obj_owner) (hso : inFix61 scope_ok) (hro : inFix61 req_op) :
    -- (a) Derive-time owner & policy-epoch pinning on SCOPED-OBJ for class >= 2
    (os_acc_derive_allowed_core_typed p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner
      p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id
      p_kind c_kind c_scoped t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign
      c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls p_lease p_depth
      c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep scope_narrow_ok
      dom_slots target_untrusted now_ms = true ->
      aFxAndInt c_flags 2 = 2 -> t_obj_cls >= 2 ->
      t_obj_exists = 1 /\ caller_dom = t_obj_owner /\ c_grantor = caller_dom /\
      c_pol_ep = t_obj_pol_ep /\ (t_obj_cls = 3 -> c_owner = caller_dom)) /\
    -- (b) Use-time non-owner class >= 2 requires owner-granted SCOPED-OBJ at live policy_epoch
    (conf_cls >= 2 -> Not (caller_dom = obj_owner) ->
      (os_acc_fs_allowed_core_typed p_active obj_erased p_anc_alive p_boot live_boot p_owner caller_dom
        p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep c_space target_space
        c_obj_id target_obj_id c_grantor c_pol_ep obj_pol_ep c_ops c_types c_sinks c_flags
        c_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
        space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms c_lease = true \/
       os_acc_entry_visible_core_typed p_active obj_erased p_anc_alive p_boot live_boot p_owner caller_dom
        p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep c_space target_space
        c_obj_id target_obj_id c_grantor c_pol_ep obj_pol_ep c_ops req_ops_mask c_types c_sinks
        c_flags c_max_cls conf_cls sealed obj_owner obj_type old_sinks scope_ok now_ms c_lease = true \/
       os_acc_flow_allowed_core_typed p_active obj_erased p_anc_alive p_boot live_boot p_owner caller_dom
        p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep c_space target_space
        c_obj_id target_obj_id c_grantor c_pol_ep obj_pol_ep c_ops c_sinks c_types c_flags
        c_max_cls conf_cls sealed old_foreign dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type old_sinks
        scope_ok req_sink now_ms c_lease = true) ->
      aFxAndInt c_flags 2 = 2 /\ c_grantor = obj_owner /\ c_pol_ep = obj_pol_ep) /\
    -- (c) Foreign anti-redistribution on derive
    (os_acc_derive_allowed_core_typed p_active p_anc_alive p_boot live_boot p_owner caller_dom c_owner
      p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep p_space c_space p_obj_id c_obj_id
      p_kind c_kind c_scoped t_obj_exists t_obj_owner t_obj_cls t_obj_type t_obj_pol_ep t_obj_foreign
      c_grantor c_pol_ep p_ops p_types p_sinks p_meta p_flags p_max_cls p_lease p_depth
      c_ops c_types c_sinks c_meta c_flags c_max_cls c_lease c_depth c_obj_ep scope_narrow_ok
      dom_slots target_untrusted now_ms = true ->
      aFxAndInt c_flags 2 = 2 -> t_obj_foreign = 1 -> t_obj_cls >= 2 -> c_owner = caller_dom) /\
    -- (d) Non-owner class-2 storage read-only
    (conf_cls = 2 -> Not (caller_dom = obj_owner) ->
      os_acc_fs_allowed_core_typed p_active obj_erased p_anc_alive p_boot live_boot p_owner caller_dom
        p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep c_space target_space
        c_obj_id target_obj_id c_grantor c_pol_ep obj_pol_ep c_ops c_types c_sinks c_flags
        c_max_cls conf_cls sealed new_cls new_sealed old_sinks new_sinks old_foreign new_foreign
        space_min_cls dom_hwm dom_fhwm dom_sinks_ceil obj_owner obj_type scope_ok req_op now_ms c_lease = true ->
      req_op = 1) /\
    -- (e) Non-owner class-2 inspection read-only (req_ops_mask = 1; never survives READ|QUERY = 33)
    (conf_cls = 2 -> Not (caller_dom = obj_owner) ->
      os_acc_entry_visible_core_typed p_active obj_erased p_anc_alive p_boot live_boot p_owner caller_dom
        p_gen caller_gen p_obj_ep live_obj_ep p_slot_ep live_slot_ep c_space target_space
        c_obj_id target_obj_id c_grantor c_pol_ep obj_pol_ep c_ops req_ops_mask c_types c_sinks
        c_flags c_max_cls conf_cls sealed obj_owner obj_type old_sinks scope_ok now_ms c_lease = true ->
      req_ops_mask = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  . intro h hf2 hc2
    unfold os_acc_derive_allowed_core_typed at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ _ hsh _ htg
    have es := derive_shape_ok_elim hps hcs hpoi hpk hck hcsc hpf hcfl hpd hcd2 hpoe hcoe2 hds hsn hco2 hcgr hcd hpl hcl hsh
    have et := derive_target_ok_elim hcd hco2 hcoi hcpe htex htow htcl htty htpe htfg hpmc htg
    have hs := et.2.2.2.2.2.2.2 hf2
    exact ⟨hs.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hc2, es.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  . intro hc2 hne hdisj
    have hcommon : os_acc_obj_common_ok_typed caller_dom c_space target_space c_obj_id target_obj_id
        c_grantor c_pol_ep obj_pol_ep c_types c_flags c_max_cls conf_cls sealed obj_owner scope_ok = true := by
      rcases hdisj with hfs | hvis | hfl
      . unfold os_acc_fs_allowed_core_typed at hfs
        split at hfs <;> try contradiction
        split at hfs <;> try contradiction
        split at hfs <;> try contradiction
        assumption
      . unfold os_acc_entry_visible_core_typed at hvis
        split at hvis <;> try contradiction
        split at hvis <;> try contradiction
        split at hvis <;> try contradiction
        assumption
      . unfold os_acc_flow_allowed_core_typed at hfl
        split at hfl <;> try contradiction
        split at hfl <;> try contradiction
        split at hfl <;> try contradiction
        assumption
    have ec := obj_common_ok_elim hcd hcs hts hcoi htoi hcgr hcpe hope hcty hcfl hcmc hcc hse hoo hso hcommon
    have hle3 : conf_cls <= 3 := ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h3 : conf_cls = 3
    . exact absurd (ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3) hne
    . have h2 : conf_cls = 2 := by omega
      rcases ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2 with heq | hsc
      . exact absurd heq hne
      . exact hsc
  . intro h hf2 hfg hc2
    unfold os_acc_derive_allowed_core_typed at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ _ _ _ htg
    have et := derive_target_ok_elim hcd hco2 hcoi hcpe htex htow htcl htty htpe htfg hpmc htg
    exact (et.2.2.2.2.2.2.2 hf2).2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨hfg, hc2⟩
  . intro hc2 hne hfs
    unfold os_acc_fs_allowed_core_typed at hfs
    split at hfs <;> try contradiction
    split at hfs <;> try contradiction
    split at hfs <;> try contradiction
    split at hfs <;> try contradiction
    have eo := fs_op_ok_elim hcd hoo hcc hse hcop hcsk hcmc hnc hns hos hnsk hof hnf hsmc hdh hdf hdsc hro hfs
    rcases eo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc2 with heq | hr1
    . exact absurd heq hne
    . exact hr1
  . intro hc2 hne hvis
    unfold os_acc_entry_visible_core_typed at hvis
    split at hvis <;> try contradiction
    split at hvis <;> try contradiction
    split at hvis <;> try contradiction
    split at hvis <;> try contradiction
    have em := visible_mode_ok_elim hcd hoo hcc hcop hrom hcsk hos hvis
    rcases em.2.2.2.2.2.2.2.2.2.2 hc2 with heq | hm1
    . exact absurd heq hne
    . exact hm1

-- A13(e) Universal list-level projection theorem: under req_ops_mask = 33 (READ|QUERY),
-- (1) NO non-owner class-2 row ever survives filter_object_entries;
-- (2) on any authoritative unique-target SCOPED-OBJ input whose matching obj_id has conf_cls = 2 and
--     owner_dom != caller_dom, raw os_acc_filter_object_entries returns AVal.nil.
theorem A13e_filter_query_no_nonowner_cls2
    (xs : List AVal) (e : AVal) (r : Entry10)
    (cap_active anc_alive cap_boot live_boot cap_owner caller_dom
     cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
     cap_space cap_obj_id cap_grantor cap_pol_ep
     cap_ops cap_types cap_sinks cap_flags cap_max_cls now_ms lease_exp : Int)
    (h7 : inFix61 caller_dom) (h21 : inFix61 cap_ops) (h24 : inFix61 cap_sinks)
    (hmem : List.Mem e (xs.filter (fun x =>
      match decodeEntry10 x with
      | some row => os_acc_entry_visible_core_typed cap_active row.obj_erased anc_alive cap_boot live_boot
          cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
          cap_space row.space_id cap_obj_id row.obj_id cap_grantor cap_pol_ep row.obj_pol_ep
          cap_ops 33 cap_types cap_sinks cap_flags cap_max_cls
          row.conf_cls row.sealed row.owner_dom row.type_bit row.obj_sinks row.scope_ok now_ms lease_exp
      | none => false)))
    (hdec : decodeEntry10 e = some r)
    (hcls2 : r.conf_cls = 2) :
    r.owner_dom = caller_dom := by
  have hkeep : (match decodeEntry10 e with
      | some row => os_acc_entry_visible_core_typed cap_active row.obj_erased anc_alive cap_boot live_boot
          cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
          cap_space row.space_id cap_obj_id row.obj_id cap_grantor cap_pol_ep row.obj_pol_ep
          cap_ops 33 cap_types cap_sinks cap_flags cap_max_cls
          row.conf_cls row.sealed row.owner_dom row.type_bit row.obj_sinks row.scope_ok now_ms lease_exp
      | none => false) = true := (List.mem_filter.mp hmem).2
  rw [hdec] at hkeep; dsimp only at hkeep; have hall := decodeEntry10_all_inFix61 hdec; unfold
      os_acc_entry_visible_core_typed at hkeep; (iterate 4 split at hkeep <;> try contradiction);
      (have c33 : inFix61 33 := by unfold inFix61; omega); have em := visible_mode_ok_elim h7 hall.2.2.2.2.1 hall.2.2.1
      h21 c33 h24 hall.2.2.2.2.2.2.1 hkeep; rcases em.2.2.2.2.2.2.2.2.2.2 hcls2 with heq | h33eq1; exact heq.symm; omega

theorem A13e_filter_scoped_query_nonowner_cls2_nil [AValModel] (xs : List AVal) (fuel : Nat)
    (hfuel : fuel >= xs.length + 1) (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space cap_obj_id cap_grantor cap_pol_ep cap_ops cap_types
    cap_sinks cap_flags cap_max_cls now_ms lease_exp : Int) (h1 : inFix61 cap_active) (h3 : inFix61 anc_alive)
    (h4 : inFix61 cap_boot) (h5 : inFix61 live_boot) (h6 : inFix61 cap_owner) (h7 : inFix61 caller_dom)
    (h8 : inFix61 cap_gen) (h9 : inFix61 caller_gen) (h10 : inFix61 cap_obj_ep) (h11 : inFix61 live_obj_ep)
    (h12 : inFix61 cap_slot_ep) (h13 : inFix61 live_slot_ep) (h14 : inFix61 cap_space) (h16 : inFix61 cap_obj_id)
    (h18 : inFix61 cap_grantor) (h19 : inFix61 cap_pol_ep) (h21 : inFix61 cap_ops) (h23 : inFix61 cap_types)
    (h24 : inFix61 cap_sinks) (h25 : inFix61 cap_flags) (h26 : inFix61 cap_max_cls) (h33 : inFix61 now_ms)
    (h34 : inFix61 lease_exp) (hscoped : aFxAndInt cap_flags 2 = 2) (htgt : forall e r, List.Mem e xs -> decodeEntry10
    e = some r -> r.obj_id = cap_obj_id -> r.conf_cls = 2 /\ Not (r.owner_dom = caller_dom)) :
    os_acc_filter_object_entries fuel (encodeProperList xs) (AVal.int cap_active) (AVal.int anc_alive)
    (AVal.int cap_boot) (AVal.int live_boot) (AVal.int cap_owner) (AVal.int caller_dom) (AVal.int cap_gen)
    (AVal.int caller_gen) (AVal.int cap_obj_ep) (AVal.int live_obj_ep) (AVal.int cap_slot_ep) (AVal.int live_slot_ep)
    (AVal.int cap_space) (AVal.int cap_obj_id) (AVal.int cap_grantor) (AVal.int cap_pol_ep) (AVal.int cap_ops)
    (AVal.int 33) (AVal.int cap_types) (AVal.int cap_sinks) (AVal.int cap_flags) (AVal.int cap_max_cls)
    (AVal.int now_ms) (AVal.int lease_exp) = AVal.nil := by
  have c33 : inFix61 33 := by unfold inFix61; omega
  rw [A10_projection_exact_filter xs fuel hfuel cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
      caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_space cap_obj_id cap_grantor cap_pol_ep cap_ops 33
      cap_types cap_sinks cap_flags cap_max_cls now_ms lease_exp h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h16 h18 h19
      h21 c33 h23 h24 h25 h26 h33 h34]
  have hall : ∀ e, List.Mem e xs -> (match decodeEntry10 e with
      | some r => os_acc_entry_visible_core_typed cap_active r.obj_erased anc_alive cap_boot live_boot
          cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
          cap_space r.space_id cap_obj_id r.obj_id cap_grantor cap_pol_ep r.obj_pol_ep
          cap_ops 33 cap_types cap_sinks cap_flags cap_max_cls
          r.conf_cls r.sealed r.owner_dom r.type_bit r.obj_sinks r.scope_ok now_ms lease_exp
      | none => false) = false := by
    intro e he
    cases hd : decodeEntry10 e with
    | none => rfl
    | some r =>
      dsimp only
      have ha := decodeEntry10_all_inFix61 hd
      cases hv : os_acc_entry_visible_core_typed cap_active r.obj_erased anc_alive cap_boot live_boot
          cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep
          cap_space r.space_id cap_obj_id r.obj_id cap_grantor cap_pol_ep r.obj_pol_ep
          cap_ops 33 cap_types cap_sinks cap_flags cap_max_cls
          r.conf_cls r.sealed r.owner_dom r.type_bit r.obj_sinks r.scope_ok now_ms lease_exp
      . rfl
      . unfold os_acc_entry_visible_core_typed at hv
        split at hv <;> try contradiction
        split at hv <;> try contradiction
        split at hv <;> try contradiction
        split at hv <;> try contradiction
        rename_i _ _ hc _
        have ec := obj_common_ok_elim h7 h14 ha.2.1 h16 ha.1 h18 h19 ha.2.2.2.2.2.2.2.1 h23 h25 h26
          ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2 hc
        have hid : r.obj_id = cap_obj_id := (ec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hscoped).1.symm
        have ⟨hc2, hne⟩ := htgt e r he hd hid
        have em := visible_mode_ok_elim h7 ha.2.2.2.2.1 ha.2.2.1 h21 c33 h24 ha.2.2.2.2.2.2.1 hv
        rcases em.2.2.2.2.2.2.2.2.2.2 hc2 with heq | h33eq1
        . exact absurd heq.symm hne
        . exfalso; omega
  rw [list_filter_false_mem xs _ hall]; rfl

-- ===========================================================================
-- A14: Generic Egress HWM Confinement
-- ===========================================================================

theorem A14_egress_hwm (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep
    live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms lease_exp : Int)
    (h1 : inFix61 cap_active) (h2 : inFix61 anc_alive) (h3 : inFix61 cap_boot) (h4 : inFix61 live_boot)
    (h5 : inFix61 cap_owner) (h6 : inFix61 caller_dom) (h7 : inFix61 cap_gen) (h8 : inFix61 caller_gen)
    (h9 : inFix61 cap_obj_ep) (h10 : inFix61 live_obj_ep) (h11 : inFix61 cap_slot_ep) (h12 : inFix61 live_slot_ep)
    (h13 : inFix61 cap_sinks) (h14 : inFix61 dom_hwm) (h15 : inFix61 dom_fhwm) (h16 : inFix61 dom_sinks_ceil)
    (h17 : inFix61 req_sink) (h18 : inFix61 now_ms) (h19 : inFix61 lease_exp) : (os_acc_egress_allowed_core_typed
    cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep
    live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms lease_exp = true -> cap_active = 1 /\
    anc_alive = 1 /\ cap_boot = live_boot /\ cap_owner = caller_dom /\ cap_gen = caller_gen /\ cap_obj_ep =
    live_obj_ep /\ cap_slot_ep = live_slot_ep /\ (lease_exp = 0 \/ (1 <= now_ms /\ now_ms <= lease_exp)) /\ aFxAndInt
    dom_sinks_ceil req_sink = req_sink) /\ ((dom_hwm >= 3 \/ dom_fhwm >= 2) /\ (req_sink = 4 \/ req_sink = 8 \/
    req_sink = 16 \/ req_sink = 32) -> os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot
    cap_owner caller_dom cap_gen caller_gen cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm
    dom_sinks_ceil req_sink now_ms lease_exp = false) /\ (dom_hwm = 2 /\ (req_sink = 16 \/ req_sink = 32) ->
    os_acc_egress_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_obj_ep live_obj_ep cap_slot_ep live_slot_ep cap_sinks dom_hwm dom_fhwm dom_sinks_ceil req_sink now_ms
    lease_exp = false) := by
  (have hz : inFix61 0 := by unfold inFix61; omega); refine (.intro ?_ (.intro ?_ ?_)); intro h
  unfold os_acc_egress_allowed_core_typed at h; (iterate 2 split at h <;> try contradiction); rename_i hlc hl
  have el := lifecycle_ok_elim h1 hz h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hlc; have els := lease_ok_elim h18 h19 hl
  have es := sink_gate_ok_elim h13 h14 h15 h16 h17 h
  exact (.intro el.1 (.intro el.2.2.1 (.intro el.2.2.2.2.2.1 (.intro el.2.2.2.2.2.2.2.2.1
      (.intro el.2.2.2.2.2.2.2.2.2.2.2.1 (.intro el.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.intro el.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.intro els.2.2.2.2 es.2.2.2.2.2.2.2.2.2.2.1))))))))
  (intro xq4989; cases xq4989; rename_i hh hs); refine Bool.eq_false_iff.mpr fun h => ?_
  unfold os_acc_egress_allowed_core_typed at h; (iterate 2 split at h <;> try contradiction)
  have es := sink_gate_ok_elim h13 h14 h15 h16 h17 h; have hle := es.2.2.2.2.2.2.2.2.2.2.2.1 hh; exfalso; omega
  (intro xq4990; cases xq4990; rename_i h2d hs); refine Bool.eq_false_iff.mpr fun h => ?_
  unfold os_acc_egress_allowed_core_typed at h; (iterate 2 split at h <;> try contradiction)
  have es := sink_gate_ok_elim h13 h14 h15 h16 h17 h; have hle := es.2.2.2.2.2.2.2.2.2.2.2.2 h2d; exfalso; omega

-- ===========================================================================
-- A15: Exact Provenance-Preserving HWM & IPC/Loopback Recv Merge
-- ===========================================================================

theorem hwm_pack_eq {nh nf ns : Int} (h1 : 0 <= nh /\ nh <= 4) (h2 : 0 <= nf /\ nf <= 4)
    (h3 : 0 <= ns /\ ns <= 63) : aFxAddInt (aFxAddInt nh (aFxMulInt nf 16)) (aFxMulInt ns 256) = nh + nf * 16 + ns *
    256 := by
  (have i1 : inFix61 nh := by unfold inFix61; omega); have i2 : inFix61 nf := by unfold inFix61; omega
  (have i3 : inFix61 ns := by unfold inFix61; omega); have c16 : inFix61 16 := by unfold inFix61; omega
  have c256 : inFix61 256 := by unfold inFix61; omega
  have m1 : aFxMulInt nf 16 = nf * 16 := aFxMulInt_of_inFix61 i2 c16 (by unfold inFix61; omega)
  have m2 : aFxMulInt ns 256 = ns * 256 := aFxMulInt_of_inFix61 i3 c256 (by unfold inFix61; omega); rw [m1, m2]
  have a1 : aFxAddInt nh (nf * 16) = nh + nf * 16 := aFxAddInt_of_inFix61 i1 (by unfold inFix61; omega)
      (by unfold inFix61; omega)
  rw [a1]; exact aFxAddInt_of_inFix61 (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)

theorem A15a_hwm_next_exact
    (cur_hwm cur_fhwm cur_sinks obj_cls origin_foreign obj_sinks caller_dom obj_owner : Int)
    (h1 : inFix61 cur_hwm) (h2 : inFix61 cur_fhwm) (h3 : inFix61 cur_sinks) (h4 : inFix61 obj_cls)
    (h5 : inFix61 origin_foreign) (h6 : inFix61 obj_sinks) (h7 : inFix61 caller_dom) (h8 : inFix61 obj_owner) :
    (0 <= cur_hwm /\ cur_hwm <= 4 /\ 0 <= cur_fhwm /\ cur_fhwm <= 4 /\
     0 <= cur_sinks /\ cur_sinks <= 63 /\ 0 <= obj_cls /\ obj_cls <= 4 /\
     0 <= origin_foreign /\ origin_foreign <= 1 /\ 0 <= obj_sinks /\ obj_sinks <= 63 /\
     1 <= caller_dom /\ caller_dom <= ACC_MAX_ID /\ 1 <= obj_owner /\ obj_owner <= ACC_MAX_ID ->
      let nh := if cur_hwm >= obj_cls then cur_hwm else obj_cls
      let fc := if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0
      let nf := if cur_fhwm >= fc then cur_fhwm else fc
      let ns := aFxAndInt cur_sinks obj_sinks
      os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks obj_cls origin_foreign obj_sinks caller_dom obj_owner =
      nh + nf * 16 + ns * 256) /\
    (Not (0 <= cur_hwm /\ cur_hwm <= 4 /\ 0 <= cur_fhwm /\ cur_fhwm <= 4 /\
          0 <= cur_sinks /\ cur_sinks <= 63 /\ 0 <= obj_cls /\ obj_cls <= 4 /\
          0 <= origin_foreign /\ origin_foreign <= 1 /\ 0 <= obj_sinks /\ obj_sinks <= 63 /\
          1 <= caller_dom /\ caller_dom <= ACC_MAX_ID /\ 1 <= obj_owner /\ obj_owner <= ACC_MAX_ID) ->
      os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks obj_cls origin_foreign obj_sinks caller_dom obj_owner = -1) := by
  unfold os_acc_hwm_next_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_0, aFxWrap_1, aFxWrap_2, aFxWrap_4,
      aFxWrap_63, aFxWrap_max]
  constructor
  . intro hv
    cases hv; rename_i a1 xq5019; cases xq5019; rename_i a2 xq5020; cases xq5020; rename_i a3 xq5021; cases xq5021;
        rename_i a4 xq5022; cases xq5022; rename_i a5 xq5023; cases xq5023; rename_i a6 xq5024; cases xq5024; rename_i
        a7 xq5025; cases xq5025; rename_i a8 xq5026; cases xq5026; rename_i a9 xq5027; cases xq5027; rename_i a10
        xq5028; cases xq5028; rename_i a11 xq5029; cases xq5029; rename_i a12 xq5030; cases xq5030; rename_i a13 xq5031;
        cases xq5031; rename_i a14 xq5032; cases xq5032; rename_i a15 a16
    have hcond : (!(((((((((((((((decide (cur_hwm >= 0) && decide (cur_hwm <= 4)) && decide (cur_fhwm >= 0)) && decide
        (cur_fhwm <= 4)) && decide (cur_sinks >= 0)) && decide (cur_sinks <= 63)) && decide (obj_cls >= 0)) && decide
        (obj_cls <= 4)) && decide (origin_foreign >= 0)) && decide (origin_foreign <= 1)) && decide (obj_sinks >= 0)) &&
        decide (obj_sinks <= 63)) && decide (caller_dom >= 1)) && decide (caller_dom <= 4503599627370495)) && decide
        (obj_owner >= 1)) && decide (obj_owner <= 4503599627370495))) = false := by
      unfold ACC_MAX_ID at *
      simp only [decide_eq_true a1, decide_eq_true a2, decide_eq_true a3, decide_eq_true a4, decide_eq_true a5,
          decide_eq_true a6, decide_eq_true a7, decide_eq_true a8, decide_eq_true a9, decide_eq_true a10, decide_eq_true
          a11, decide_eq_true a12, decide_eq_true a13, decide_eq_true a14, decide_eq_true a15, decide_eq_true a16]; rfl
    simp only [hcond, Bool.false_eq_true, dite_false]
    have hns_eq : aFxAndInt cur_sinks obj_sinks = Int.ofNat (cur_sinks.toNat &&& obj_sinks.toNat) := aFxAndInt_small_eq
        a5 (by unfold aFxHalf; omega) a11 (by unfold aFxHalf; omega)
    have hns_le : (cur_sinks.toNat &&& obj_sinks.toNat) <= cur_sinks.toNat := Nat.and_le_left
    have hns_b : 0 <= aFxAndInt cur_sinks obj_sinks /\ aFxAndInt cur_sinks obj_sinks <= 63 := by
      have h0 : 0 <= Int.ofNat (cur_sinks.toNat &&& obj_sinks.toNat) := Int.natCast_nonneg _
      have h1 : Int.ofNat cur_sinks.toNat = cur_sinks := Int.toNat_of_nonneg a5
      have h2 : Int.ofNat (cur_sinks.toNat &&& obj_sinks.toNat) <= Int.ofNat cur_sinks.toNat := Int.ofNat_le.mpr hns_le
      rw [hns_eq]; omega
    have hfc_eq : (if _h : (decide (obj_cls >= 2) && (!(decide (caller_dom = obj_owner)) || decide
        (origin_foreign = 1))) = true then obj_cls else 0) = (if obj_cls >= 2 /\
        (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0) := by
      by_cases hp : obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1)
      have hb : (decide (obj_cls >= 2) && (!(decide (caller_dom = obj_owner)) || decide (origin_foreign = 1)))
          = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        exact hp
      simp only [hb, dite_true]; simp only [hp, and_self, ite_true]
      have hb : (decide (obj_cls >= 2) && (!(decide (caller_dom = obj_owner)) || decide (origin_foreign = 1)))
          = false := by
        (cases hx : (decide (obj_cls >= 2) && (!(decide (caller_dom = obj_owner)) || decide (origin_foreign = 1)))); rfl
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            decide_eq_false_iff_not] at hx
        exact absurd hx hp
      simp only [hb, Bool.false_eq_true, dite_false]; simp only [hp, ite_false]
    rw [hfc_eq]
    have hfc_b : 0 <= (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0) /\
        (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0) <= 4 := by
      split <;> omega
    have hfc_in : inFix61 (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0) := by
      unfold inFix61; omega
    rw [aFxWrap_of_inFix61 hfc_in]
    have hnh_eq : (if _h : cur_hwm >= obj_cls then cur_hwm else obj_cls) =
        (if cur_hwm >= obj_cls then cur_hwm else obj_cls) := rfl
    have hnf_eq : (if _h : cur_fhwm >= (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0)
        then cur_fhwm else (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0)) =
        (if cur_fhwm >= (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0)
        then cur_fhwm else (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0)) := rfl
    have hnh_b : 0 <= (if cur_hwm >= obj_cls then cur_hwm else obj_cls) /\
        (if cur_hwm >= obj_cls then cur_hwm else obj_cls) <= 4 := by split <;> omega
    have hnf_b : 0 <= (if cur_fhwm >= (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0)
        then cur_fhwm else (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0)) /\
        (if cur_fhwm >= (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0)
        then cur_fhwm else (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0)) <= 4 := by
      split <;> omega
    rw [hnh_eq, hnf_eq]; exact hwm_pack_eq hnh_b hnf_b hns_b
  intro hbad
  have hcond : (!(((((((((((((((decide (cur_hwm >= 0) && decide (cur_hwm <= 4)) && decide (cur_fhwm >= 0)) && decide
      (cur_fhwm <= 4)) && decide (cur_sinks >= 0)) && decide (cur_sinks <= 63)) && decide (obj_cls >= 0)) && decide
      (obj_cls <= 4)) && decide (origin_foreign >= 0)) && decide (origin_foreign <= 1)) && decide (obj_sinks >= 0)) &&
      decide (obj_sinks <= 63)) && decide (caller_dom >= 1)) && decide (caller_dom <= 4503599627370495)) && decide
      (obj_owner >= 1)) && decide (obj_owner <= 4503599627370495))) = true := by
    cases hx : (((((((((((((((decide (cur_hwm >= 0) && decide (cur_hwm <= 4)) && decide (cur_fhwm >= 0)) && decide
        (cur_fhwm <= 4)) && decide (cur_sinks >= 0)) && decide (cur_sinks <= 63)) && decide (obj_cls >= 0)) && decide
        (obj_cls <= 4)) && decide (origin_foreign >= 0)) && decide (origin_foreign <= 1)) && decide (obj_sinks >= 0)) &&
        decide (obj_sinks <= 63)) && decide (caller_dom >= 1)) && decide (caller_dom <= 4503599627370495)) && decide
        (obj_owner >= 1)) && decide (obj_owner <= 4503599627370495))
    rfl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    cases hx; rename_i xq5033 a16; cases xq5033; rename_i xq5034 a15; cases xq5034; rename_i xq5035 a14; cases xq5035;
        rename_i xq5036 a13; cases xq5036; rename_i xq5037 a12; cases xq5037; rename_i xq5038 a11; cases xq5038;
        rename_i xq5039 a10; cases xq5039; rename_i xq5040 a9; cases xq5040; rename_i xq5041 a8; cases xq5041; rename_i
        xq5042 a7; cases xq5042; rename_i xq5043 a6; cases xq5043; rename_i xq5044 a5; cases xq5044; rename_i xq5045 a4;
        cases xq5045; rename_i xq5046 a3; cases xq5046; rename_i a1 a2
    exact absurd (.intro a1 (.intro a2 (.intro a3 (.intro a4 (.intro a5 (.intro a6
        (.intro a7 (.intro a8 (.intro a9 (.intro a10 (.intro a11 (.intro a12 (.intro a13
        (.intro a14 (.intro a15 a16))))))))))))))) hbad
  simp only [hcond, dite_true]

theorem A15b_hwm_recv_exact
    (recv_hwm recv_fhwm recv_sinks snd_hwm snd_fhwm snd_sinks snd_dom recv_dom : Int)
    (h1 : inFix61 recv_hwm) (h2 : inFix61 recv_fhwm) (h3 : inFix61 recv_sinks) (h4 : inFix61 snd_hwm)
    (h5 : inFix61 snd_fhwm) (h6 : inFix61 snd_sinks) (h7 : inFix61 snd_dom) (h8 : inFix61 recv_dom) :
    (0 <= recv_hwm /\ recv_hwm <= 4 /\ 0 <= recv_fhwm /\ recv_fhwm <= 4 /\
     0 <= recv_sinks /\ recv_sinks <= 63 /\ 0 <= snd_hwm /\ snd_hwm <= 4 /\
     0 <= snd_fhwm /\ snd_fhwm <= 4 /\ 0 <= snd_sinks /\ snd_sinks <= 63 /\
     1 <= snd_dom /\ snd_dom <= ACC_MAX_ID /\ 1 <= recv_dom /\ recv_dom <= ACC_MAX_ID ->
      let nh := if recv_hwm >= snd_hwm then recv_hwm else snd_hwm
      let fc := if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0
      let f1 := if snd_fhwm >= fc then snd_fhwm else fc
      let nf := if recv_fhwm >= f1 then recv_fhwm else f1
      let ns := aFxAndInt recv_sinks snd_sinks
      os_acc_hwm_recv_typed recv_hwm recv_fhwm recv_sinks snd_hwm snd_fhwm snd_sinks snd_dom recv_dom =
      nh + nf * 16 + ns * 256) /\
    (Not (0 <= recv_hwm /\ recv_hwm <= 4 /\ 0 <= recv_fhwm /\ recv_fhwm <= 4 /\
          0 <= recv_sinks /\ recv_sinks <= 63 /\ 0 <= snd_hwm /\ snd_hwm <= 4 /\
          0 <= snd_fhwm /\ snd_fhwm <= 4 /\ 0 <= snd_sinks /\ snd_sinks <= 63 /\
          1 <= snd_dom /\ snd_dom <= ACC_MAX_ID /\ 1 <= recv_dom /\ recv_dom <= ACC_MAX_ID) ->
      os_acc_hwm_recv_typed recv_hwm recv_fhwm recv_sinks snd_hwm snd_fhwm snd_sinks snd_dom recv_dom = -1) := by
  unfold os_acc_hwm_recv_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_0, aFxWrap_1, aFxWrap_2, aFxWrap_4,
      aFxWrap_63, aFxWrap_max]
  constructor
  . intro hv
    cases hv; rename_i a1 xq5075; cases xq5075; rename_i a2 xq5076; cases xq5076; rename_i a3 xq5077; cases xq5077;
        rename_i a4 xq5078; cases xq5078; rename_i a5 xq5079; cases xq5079; rename_i a6 xq5080; cases xq5080; rename_i
        a7 xq5081; cases xq5081; rename_i a8 xq5082; cases xq5082; rename_i a9 xq5083; cases xq5083; rename_i a10
        xq5084; cases xq5084; rename_i a11 xq5085; cases xq5085; rename_i a12 xq5086; cases xq5086; rename_i a13 xq5087;
        cases xq5087; rename_i a14 xq5088; cases xq5088; rename_i a15 a16
    have hcond : (!(((((((((((((((decide (recv_hwm >= 0) && decide (recv_hwm <= 4)) && decide (recv_fhwm >= 0)) &&
        decide (recv_fhwm <= 4)) && decide (recv_sinks >= 0)) && decide (recv_sinks <= 63)) && decide (snd_hwm >= 0)) &&
        decide (snd_hwm <= 4)) && decide (snd_fhwm >= 0)) && decide (snd_fhwm <= 4)) && decide (snd_sinks >= 0)) &&
        decide (snd_sinks <= 63)) && decide (snd_dom >= 1)) && decide (snd_dom <= 4503599627370495)) && decide
        (recv_dom >= 1)) && decide (recv_dom <= 4503599627370495))) = false := by
      unfold ACC_MAX_ID at *
      simp only [decide_eq_true a1, decide_eq_true a2, decide_eq_true a3, decide_eq_true a4, decide_eq_true a5,
          decide_eq_true a6, decide_eq_true a7, decide_eq_true a8, decide_eq_true a9, decide_eq_true a10, decide_eq_true
          a11, decide_eq_true a12, decide_eq_true a13, decide_eq_true a14, decide_eq_true a15, decide_eq_true a16]; rfl
    simp only [hcond, Bool.false_eq_true, dite_false]
    have hns_eq : aFxAndInt recv_sinks snd_sinks = Int.ofNat (recv_sinks.toNat &&& snd_sinks.toNat) :=
        aFxAndInt_small_eq a5 (by unfold aFxHalf; omega) a11 (by unfold aFxHalf; omega)
    have hns_le : (recv_sinks.toNat &&& snd_sinks.toNat) <= recv_sinks.toNat := Nat.and_le_left
    have hns_b : 0 <= aFxAndInt recv_sinks snd_sinks /\ aFxAndInt recv_sinks snd_sinks <= 63 := by
      have h0 : 0 <= Int.ofNat (recv_sinks.toNat &&& snd_sinks.toNat) := Int.natCast_nonneg _
      have h1 : Int.ofNat recv_sinks.toNat = recv_sinks := Int.toNat_of_nonneg a5
      have h2 : Int.ofNat (recv_sinks.toNat &&& snd_sinks.toNat) <= Int.ofNat recv_sinks.toNat := Int.ofNat_le.mpr
          hns_le
      rw [hns_eq]; omega
    have hfc_eq : (if _h : (!(decide (snd_dom = recv_dom)) && decide (snd_hwm >= 2)) = true then snd_hwm else 0) =
        (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) := by
      by_cases hp : Not (snd_dom = recv_dom) /\ snd_hwm >= 2
      have hb : (!(decide (snd_dom = recv_dom)) && decide (snd_hwm >= 2)) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; exact hp
      simp only [hb, dite_true]; split; rfl; contradiction
      have hb : (!(decide (snd_dom = recv_dom)) && decide (snd_hwm >= 2)) = false := by
        (cases hx : (!(decide (snd_dom = recv_dom)) && decide (snd_hwm >= 2))); rfl
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hx
        exact absurd hx hp
      simp only [hb, Bool.false_eq_true, dite_false]; split; contradiction; rfl
    rw [hfc_eq]
    have hfc_b : 0 <= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) /\
        (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) <= 4 := by split <;> omega
    have hfc_in : inFix61 (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) := by unfold inFix61; omega
    rw [aFxWrap_of_inFix61 hfc_in]
    have hf1_eq : (if _h : snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)
        then snd_fhwm else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) =
        (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)
        then snd_fhwm else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) := rfl
    have hf1_b : 0 <= (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)
        then snd_fhwm else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) /\
        (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)
        then snd_fhwm else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) <= 4 := by split <;> omega
    have hf1_in : inFix61 (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)
        then snd_fhwm else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) :=
        by unfold inFix61; omega
    rw [hf1_eq, aFxWrap_of_inFix61 hf1_in]
    have hnh_eq : (if _h : recv_hwm >= snd_hwm then recv_hwm else snd_hwm) =
        (if recv_hwm >= snd_hwm then recv_hwm else snd_hwm) := rfl
    have hnf_eq : (if _h : recv_fhwm >= (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) then snd_fhwm
        else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) then recv_fhwm
        else (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) then snd_fhwm
        else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0))) =
        (if recv_fhwm >= (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) then snd_fhwm
        else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) then recv_fhwm
        else (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) then snd_fhwm
        else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0))) := rfl
    have hnh_b : 0 <= (if recv_hwm >= snd_hwm then recv_hwm else snd_hwm) /\
        (if recv_hwm >= snd_hwm then recv_hwm else snd_hwm) <= 4 := by split <;> omega
    have hnf_b : 0 <= (if recv_fhwm >= (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) then snd_fhwm
        else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) then recv_fhwm
        else (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) then snd_fhwm
        else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0))) /\
        (if recv_fhwm >= (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) then snd_fhwm
        else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) then recv_fhwm
        else (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) then snd_fhwm
        else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0))) <= 4 := by split <;> omega
    rw [hnh_eq, hnf_eq]; exact hwm_pack_eq hnh_b hnf_b hns_b
  intro hbad
  have hcond : (!(((((((((((((((decide (recv_hwm >= 0) && decide (recv_hwm <= 4)) && decide (recv_fhwm >= 0)) && decide
      (recv_fhwm <= 4)) && decide (recv_sinks >= 0)) && decide (recv_sinks <= 63)) && decide (snd_hwm >= 0)) && decide
      (snd_hwm <= 4)) && decide (snd_fhwm >= 0)) && decide (snd_fhwm <= 4)) && decide (snd_sinks >= 0)) && decide
      (snd_sinks <= 63)) && decide (snd_dom >= 1)) && decide (snd_dom <= 4503599627370495)) && decide
      (recv_dom >= 1)) && decide (recv_dom <= 4503599627370495))) = true := by
    cases hx : (((((((((((((((decide (recv_hwm >= 0) && decide (recv_hwm <= 4)) && decide (recv_fhwm >= 0)) && decide
        (recv_fhwm <= 4)) && decide (recv_sinks >= 0)) && decide (recv_sinks <= 63)) && decide (snd_hwm >= 0)) && decide
        (snd_hwm <= 4)) && decide (snd_fhwm >= 0)) && decide (snd_fhwm <= 4)) && decide (snd_sinks >= 0)) && decide
        (snd_sinks <= 63)) && decide (snd_dom >= 1)) && decide (snd_dom <= 4503599627370495)) && decide
        (recv_dom >= 1)) && decide (recv_dom <= 4503599627370495))
    rfl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    cases hx; rename_i xq5089 a16; cases xq5089; rename_i xq5090 a15; cases xq5090; rename_i xq5091 a14; cases xq5091;
        rename_i xq5092 a13; cases xq5092; rename_i xq5093 a12; cases xq5093; rename_i xq5094 a11; cases xq5094;
        rename_i xq5095 a10; cases xq5095; rename_i xq5096 a9; cases xq5096; rename_i xq5097 a8; cases xq5097; rename_i
        xq5098 a7; cases xq5098; rename_i xq5099 a6; cases xq5099; rename_i xq5100 a5; cases xq5100; rename_i xq5101 a4;
        cases xq5101; rename_i xq5102 a3; cases xq5102; rename_i a1 a2
    exact absurd (.intro a1 (.intro a2 (.intro a3 (.intro a4 (.intro a5 (.intro a6
        (.intro a7 (.intro a8 (.intro a9 (.intro a10 (.intro a11 (.intro a12 (.intro a13
        (.intro a14 (.intro a15 a16))))))))))))))) hbad
  simp only [hcond, dite_true]

-- A15c/A15d: Exact unpacked provenance corollaries (mod 16, div 16 mod 16, div 256)
def unpackHwm (p : Int) : Int := p % 16
def unpackFhwm (p : Int) : Int := (p / 16) % 16
def unpackSinks (p : Int) : Int := p / 256

theorem hwm_unpack_exact {nh nf ns : Int} (h1 : 0 <= nh /\ nh <= 4) (h2 : 0 <= nf /\ nf <= 4)
    (h3 : 0 <= ns /\ ns <= 63) : unpackHwm (nh + nf * 16 + ns * 256) = nh /\ unpackFhwm (nh + nf * 16 + ns * 256) =
    nf /\ unpackSinks (nh + nf * 16 + ns * 256) = ns := by
  unfold unpackHwm unpackFhwm unpackSinks; have _ := h3; refine (.intro (by omega) (.intro (by omega) (by omega)))

theorem A15c_hwm_next_unpack_exact (cur_hwm cur_fhwm cur_sinks obj_cls origin_foreign obj_sinks caller_dom
    obj_owner : Int) (h1 : inFix61 cur_hwm) (h2 : inFix61 cur_fhwm) (h3 : inFix61 cur_sinks) (h4 : inFix61 obj_cls)
    (h5 : inFix61 origin_foreign) (h6 : inFix61 obj_sinks) (h7 : inFix61 caller_dom) (h8 : inFix61 obj_owner)
    (hv : 0 <= cur_hwm /\ cur_hwm <= 4 /\ 0 <= cur_fhwm /\ cur_fhwm <= 4 /\ 0 <= cur_sinks /\ cur_sinks <= 63 /\ 0 <=
    obj_cls /\ obj_cls <= 4 /\ 0 <= origin_foreign /\ origin_foreign <= 1 /\ 0 <= obj_sinks /\ obj_sinks <= 63 /\ 1 <=
    caller_dom /\ caller_dom <= ACC_MAX_ID /\ 1 <= obj_owner /\ obj_owner <= ACC_MAX_ID) :
    let p := os_acc_hwm_next_typed cur_hwm cur_fhwm cur_sinks obj_cls origin_foreign obj_sinks caller_dom obj_owner
    let nh := if cur_hwm >= obj_cls then cur_hwm else obj_cls
    let fc := if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0
    let nf := if cur_fhwm >= fc then cur_fhwm else fc
    let ns := aFxAndInt cur_sinks obj_sinks
    unpackHwm p = nh /\ unpackFhwm p = nf /\ unpackSinks p = ns := by
  dsimp only
  rw [(A15a_hwm_next_exact cur_hwm cur_fhwm cur_sinks obj_cls origin_foreign obj_sinks caller_dom obj_owner h1 h2 h3 h4
      h5 h6 h7 h8).1 hv]
  cases hv; rename_i a1 xq5103; cases xq5103; rename_i a2 xq5104; cases xq5104; rename_i a3 xq5105; cases xq5105;
      rename_i a4 xq5106; cases xq5106; rename_i a5 xq5107; cases xq5107; rename_i a6 xq5108; cases xq5108; rename_i a7
      xq5109; cases xq5109; rename_i a8 xq5110; cases xq5110; rename_i a9 xq5111; cases xq5111; rename_i a10 xq5112;
      cases xq5112; rename_i a11 xq5113; cases xq5113; rename_i a12 xq5114; cases xq5114; rename_i a13 xq5115; cases
      xq5115; rename_i a14 xq5116; cases xq5116; rename_i a15 a16
  have hns_eq := aFxAndInt_small_eq a5 (by unfold aFxHalf; omega) a11 (by unfold aFxHalf; omega)
  have hns_le : (cur_sinks.toNat &&& obj_sinks.toNat) <= cur_sinks.toNat := Nat.and_le_left
  have hns_b : 0 <= aFxAndInt cur_sinks obj_sinks /\ aFxAndInt cur_sinks obj_sinks <= 63 := by
    have h0 : 0 <= Int.ofNat (cur_sinks.toNat &&& obj_sinks.toNat) := Int.natCast_nonneg _; have h1 : Int.ofNat
        cur_sinks.toNat = cur_sinks := Int.toNat_of_nonneg a5; have h2 : Int.ofNat (cur_sinks.toNat &&&
        obj_sinks.toNat) <= Int.ofNat cur_sinks.toNat := Int.ofNat_le.mpr hns_le; rw [hns_eq]; omega
  have hfc_b : 0 <= (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0) /\
      (if obj_cls >= 2 /\ (Not (caller_dom = obj_owner) \/ origin_foreign = 1) then obj_cls else 0) <= 4 := by
    split <;> omega
  exact hwm_unpack_exact (by split <;> omega) (by split <;> omega) hns_b

theorem A15d_hwm_recv_unpack_exact (recv_hwm recv_fhwm recv_sinks snd_hwm snd_fhwm snd_sinks snd_dom recv_dom : Int)
    (h1 : inFix61 recv_hwm) (h2 : inFix61 recv_fhwm) (h3 : inFix61 recv_sinks) (h4 : inFix61 snd_hwm)
    (h5 : inFix61 snd_fhwm) (h6 : inFix61 snd_sinks) (h7 : inFix61 snd_dom) (h8 : inFix61 recv_dom)
    (hv : 0 <= recv_hwm /\ recv_hwm <= 4 /\ 0 <= recv_fhwm /\ recv_fhwm <= 4 /\ 0 <= recv_sinks /\ recv_sinks <= 63 /\
    0 <= snd_hwm /\ snd_hwm <= 4 /\ 0 <= snd_fhwm /\ snd_fhwm <= 4 /\ 0 <= snd_sinks /\ snd_sinks <= 63 /\ 1 <=
    snd_dom /\ snd_dom <= ACC_MAX_ID /\ 1 <= recv_dom /\ recv_dom <= ACC_MAX_ID) :
    let p := os_acc_hwm_recv_typed recv_hwm recv_fhwm recv_sinks snd_hwm snd_fhwm snd_sinks snd_dom recv_dom
    let nh := if recv_hwm >= snd_hwm then recv_hwm else snd_hwm
    let fc := if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0
    let f1 := if snd_fhwm >= fc then snd_fhwm else fc
    let nf := if recv_fhwm >= f1 then recv_fhwm else f1
    let ns := aFxAndInt recv_sinks snd_sinks
    unpackHwm p = nh /\ unpackFhwm p = nf /\ unpackSinks p = ns := by
  dsimp only
  rw [(A15b_hwm_recv_exact recv_hwm recv_fhwm recv_sinks snd_hwm snd_fhwm snd_sinks snd_dom recv_dom h1 h2 h3 h4 h5 h6
      h7 h8).1 hv]
  cases hv; rename_i a1 xq5117; cases xq5117; rename_i a2 xq5118; cases xq5118; rename_i a3 xq5119; cases xq5119;
      rename_i a4 xq5120; cases xq5120; rename_i a5 xq5121; cases xq5121; rename_i a6 xq5122; cases xq5122; rename_i a7
      xq5123; cases xq5123; rename_i a8 xq5124; cases xq5124; rename_i a9 xq5125; cases xq5125; rename_i a10 xq5126;
      cases xq5126; rename_i a11 xq5127; cases xq5127; rename_i a12 xq5128; cases xq5128; rename_i a13 xq5129; cases
      xq5129; rename_i a14 xq5130; cases xq5130; rename_i a15 a16
  have hns_eq := aFxAndInt_small_eq a5 (by unfold aFxHalf; omega) a11 (by unfold aFxHalf; omega)
  have hns_le : (recv_sinks.toNat &&& snd_sinks.toNat) <= recv_sinks.toNat := Nat.and_le_left
  have hns_b : 0 <= aFxAndInt recv_sinks snd_sinks /\ aFxAndInt recv_sinks snd_sinks <= 63 := by
    have h0 : 0 <= Int.ofNat (recv_sinks.toNat &&& snd_sinks.toNat) := Int.natCast_nonneg _
    have h1 : Int.ofNat recv_sinks.toNat = recv_sinks := Int.toNat_of_nonneg a5
    have h2 : Int.ofNat (recv_sinks.toNat &&& snd_sinks.toNat) <= Int.ofNat recv_sinks.toNat := Int.ofNat_le.mpr hns_le
    rw [hns_eq]; omega
  have hfc_b : 0 <= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) /\
      (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0) <= 4 := by
    split <;> omega
  have hf1_b : 0 <= (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)
      then snd_fhwm else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) /\
      (if snd_fhwm >= (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)
      then snd_fhwm else (if Not (snd_dom = recv_dom) /\ snd_hwm >= 2 then snd_hwm else 0)) <= 4 := by
    split <;> omega
  exact hwm_unpack_exact (by split <;> omega) (by split <;> omega) hns_b

-- ===========================================================================
-- A16: Open Stream Per-Chunk Live Revocation & Quarantine
-- ===========================================================================

theorem A16_stream_chunk_revocation (obj_erased anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot
    s_owner caller_dom s_gen caller_gen s_obj_ep live_obj_ep s_pol_ep live_pol_ep s_scope_ok quarantined now_ms
    s_lease : Int) (h1 : inFix61 obj_erased) (h2 : inFix61 anc_alive) (h3 : inFix61 s_oneshot)
    (h4 : inFix61 slot_active) (h5 : inFix61 s_slot_ep) (h6 : inFix61 live_slot_ep) (h7 : inFix61 s_boot)
    (h8 : inFix61 live_boot) (h9 : inFix61 s_owner) (h10 : inFix61 caller_dom) (h11 : inFix61 s_gen)
    (h12 : inFix61 caller_gen) (h13 : inFix61 s_obj_ep) (h14 : inFix61 live_obj_ep) (h15 : inFix61 s_pol_ep)
    (h16 : inFix61 live_pol_ep) (h17 : inFix61 s_scope_ok) (h18 : inFix61 quarantined) (h19 : inFix61 now_ms)
    (h20 : inFix61 s_lease) (hbad : Not (obj_erased = 0) \/ Not (anc_alive = 1) \/ Not (s_slot_ep = live_slot_ep) \/
    (s_oneshot = 0 /\ Not (slot_active = 1)) \/ Not (s_obj_ep = live_obj_ep) \/ Not (s_pol_ep = live_pol_ep) \/ Not
    (s_scope_ok = 1) \/ Not (quarantined = 0) \/ Not (s_gen = caller_gen) \/ (s_lease > 0 /\
    (now_ms < 1 \/ now_ms > s_lease))) : os_acc_stream_chunk_ok_typed obj_erased anc_alive s_oneshot slot_active
    s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_obj_ep live_obj_ep s_pol_ep
    live_pol_ep s_scope_ok quarantined now_ms s_lease = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_; have e := stream_chunk_ok_elim h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      h14 h15 h16 h17 h18 h19 h20 h; exfalso; omega

-- ===========================================================================
-- 5. All 9 Non-Vacuity and Mode Witnesses (W1, W2, W3, W4a, W4b, W5, W6a, W6b, W6c)
-- ===========================================================================

def mkEntry10 (oid sid cls sld own ty sk pep er sc : Int) : AVal :=
  AVal.pair (AVal.int oid) (AVal.pair (AVal.int sid) (AVal.pair (AVal.int cls)
    (AVal.pair (AVal.int sld) (AVal.pair (AVal.int own) (AVal.pair (AVal.int ty)
      (AVal.pair (AVal.int sk) (AVal.pair (AVal.int pep) (AVal.pair (AVal.int er) (AVal.int sc)))))))))

-- W1: Positive read witness (both entry_visible and fs_allowed admit a valid READ)
theorem W1_positive_read : os_acc_entry_visible_core_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 3 3 0 1 1 1 1 47 1 2 27 0 1 1 0 6 2
    27 1 100 0 = true /\ os_acc_fs_allowed_core_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 3 3 0 1 1 1 1 47 2 27 0 1 1 0 1 0 27 27
    0 0 1 1 0 27 6 2 1 1 100 0 = true := by exact And.intro (by decide) (by decide)

-- W2: Positive write witness (fs_allowed admits a valid owner WRITE)
theorem W2_positive_write : os_acc_fs_allowed_core_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 3 3 0 1 1 1 1 47 2 27 0 1 1 0 1 0 27
    27 0 0 1 1 0 27 6 2 1 2 100 0 = true := by decide

-- W3: Positive flow-export witness (AlienPic ONESHOT|SCOPED-OBJ upload to SINK-NET-EXTERNAL=16)
theorem W3_positive_flow : os_acc_flow_allowed_core_typed 1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0
    27 3 32 27 1 16 100 60100 = true := by decide

-- W4a: Positive unscoped cap-derive witness (files derives VIEW cap from SpaceCap)
theorem W4a_positive_derive_unscoped : os_acc_derive_allowed_core_typed 1 1 1 1 3 3 5 1 1 1 1 1 1 2 2 0 0 0 1 0 0 0 0 0
    0 0 3 1 63 4095 27 3 0 1 0 0 33 32 3 0 0 1 60000 1 1 1 2 0 100 = true := by decide

-- W4b: Positive SCOPED-OBJ cap-derive witness (files derives ONESHOT|SCOPED-OBJ photo cap to alien-pic)
theorem W4b_positive_derive_scoped : os_acc_derive_allowed_core_typed 1 1 1 1 3 3 6 1 1 1 1 1 1 2 2 0 7 0 2 1 1 3 1 32 1
    0 3 1 63 4095 27 3 0 1 0 0 1 32 16 0 3 1 60100 1 1 1 2 0 100 = true := by decide

-- W5: Exact 4-entry projection filter witness (2 allowed, 1 unauthorized class 3, 1 erased -> exact 2-elem AVal list)
def w5_e1 : AVal := mkEntry10 1 2 1 0 3 32 27 1 0 1
def w5_e2 : AVal := mkEntry10 2 2 3 0 3 32 27 1 0 1
def w5_e3 : AVal := mkEntry10 3 2 1 0 3 32 27 1 1 1
def w5_e4 : AVal := mkEntry10 4 2 1 0 3 32 27 1 0 1

theorem W5_filter_exact_four_rows [AValModel] : os_acc_filter_object_entries 5 (encodeProperList
    [w5_e1, w5_e2, w5_e3, w5_e4]) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 5) (AVal.int 5)
    (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 0) (AVal.int 3)
    (AVal.int 1) (AVal.int 33) (AVal.int 33) (AVal.int 32) (AVal.int 3) (AVal.int 0) (AVal.int 1) (AVal.int 100)
    (AVal.int 0) = encodeProperList [w5_e1, w5_e4] := by
  (have f0 : inFix61 0 := by unfold inFix61; omega); have f1 : inFix61 1 := by unfold inFix61; omega
  (have f2 : inFix61 2 := by unfold inFix61; omega); have f3 : inFix61 3 := by unfold inFix61; omega
  (have f5 : inFix61 5 := by unfold inFix61; omega); have f32 : inFix61 32 := by unfold inFix61; omega
  (have f33 : inFix61 33 := by unfold inFix61; omega); have f100 : inFix61 100 := by unfold inFix61; omega
  rw [A10_projection_exact_filter [w5_e1, w5_e2, w5_e3, w5_e4] 5 (by decide) 1 1 1 1 5 5 1 1 1 1 1 1 2 0 3 1 33 33 32 3
      0 1 100 0 f1 f1 f1 f1 f5 f5 f1 f1 f1 f1 f1 f1 f2 f0 f3 f1 f33 f33 f32 f3 f0 f1 f100 f0]
  rfl

-- W6a/W6b/W6c: Paired A13(e) witnesses sharing exact SCOPED-OBJ cap shape (cap_flags=2, cap_ops=33, obj=7, pol_ep=1)
def w6_row : AVal := mkEntry10 7 2 2 0 3 32 3 1 0 1

-- W6a: Non-owner (dom=6) class-2 SCOPED-OBJ row under req_ops_mask = 1 (READ) -> RETAINED
theorem W6a_scoped_nonowner_cls2_read_retained [AValModel] : os_acc_filter_object_entries 2 (encodeProperList [w6_row])
    (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1)
    (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 33)
    (AVal.int 1) (AVal.int 32) (AVal.int 3) (AVal.int 2) (AVal.int 2) (AVal.int 100) (AVal.int 0) = encodeProperList
    [w6_row] := by rfl

-- W6b: Exact same non-owner (dom=6) class-2 SCOPED-OBJ cap & row under req_ops_mask = 33 (READ|QUERY) -> DROPPED (nil)
theorem W6b_scoped_nonowner_cls2_query_dropped [AValModel] : os_acc_filter_object_entries 2 (encodeProperList [w6_row])
    (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 6) (AVal.int 6) (AVal.int 1) (AVal.int 1) (AVal.int 1)
    (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 33)
    (AVal.int 33) (AVal.int 32) (AVal.int 3) (AVal.int 2) (AVal.int 2) (AVal.int 100) (AVal.int 0) = AVal.nil := by rfl

-- W6c: Exact same SCOPED-OBJ cap shape with owner (dom=3) under req_ops_mask = 33 (READ|QUERY) -> RETAINED
theorem W6c_scoped_owner_cls2_query_retained [AValModel] : os_acc_filter_object_entries 2 (encodeProperList [w6_row])
    (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 3) (AVal.int 3) (AVal.int 1) (AVal.int 1) (AVal.int 1)
    (AVal.int 1) (AVal.int 1) (AVal.int 1) (AVal.int 2) (AVal.int 7) (AVal.int 3) (AVal.int 1) (AVal.int 33)
    (AVal.int 33) (AVal.int 32) (AVal.int 3) (AVal.int 2) (AVal.int 2) (AVal.int 100) (AVal.int 0) = encodeProperList
    [w6_row] := by rfl

end OsAccessSafety

#print axioms OsAccessSafety.aFxWrap_0
#print axioms OsAccessSafety.aFxWrap_1
#print axioms OsAccessSafety.aFxWrap_2
#print axioms OsAccessSafety.aFxWrap_3
#print axioms OsAccessSafety.aFxWrap_4
#print axioms OsAccessSafety.aFxWrap_5
#print axioms OsAccessSafety.aFxWrap_7
#print axioms OsAccessSafety.aFxWrap_8
#print axioms OsAccessSafety.aFxWrap_10
#print axioms OsAccessSafety.aFxWrap_14
#print axioms OsAccessSafety.aFxWrap_16
#print axioms OsAccessSafety.aFxWrap_31
#print axioms OsAccessSafety.aFxWrap_32
#print axioms OsAccessSafety.aFxWrap_33
#print axioms OsAccessSafety.aFxWrap_63
#print axioms OsAccessSafety.aFxWrap_64
#print axioms OsAccessSafety.aFxWrap_127
#print axioms OsAccessSafety.aFxWrap_128
#print axioms OsAccessSafety.aFxWrap_256
#print axioms OsAccessSafety.aFxWrap_512
#print axioms OsAccessSafety.aFxWrap_1024
#print axioms OsAccessSafety.aFxWrap_2048
#print axioms OsAccessSafety.aFxWrap_4095
#print axioms OsAccessSafety.aFxWrap_max
#print axioms OsAccessSafety.aFxWrap_of_inFix61
#print axioms OsAccessSafety.aFxAndInt_inFix61
#print axioms OsAccessSafety.aFxWrap_aFxAndInt
#print axioms OsAccessSafety.aFxAddInt_of_inFix61
#print axioms OsAccessSafety.aFxMulInt_of_inFix61
#print axioms OsAccessSafety.aFxAndInt_small_eq
#print axioms OsAccessSafety.aIsFix_of_inFix61
#print axioms OsAccessSafety.aIn61_int_of_inFix61
#print axioms OsAccessSafety.lease_ok_elim
#print axioms OsAccessSafety.lifecycle_ok_elim
#print axioms OsAccessSafety.obj_common_ok_elim
#print axioms OsAccessSafety.obj_target_ok_elim
#print axioms OsAccessSafety.visible_mode_ok_elim
#print axioms OsAccessSafety.sink_gate_ok_elim
#print axioms OsAccessSafety.flow_obj_ok_elim
#print axioms OsAccessSafety.fs_target_ok_elim
#print axioms OsAccessSafety.fs_op_ok_elim
#print axioms OsAccessSafety.derive_shape_ok_elim
#print axioms OsAccessSafety.derive_masks_ok_elim
#print axioms OsAccessSafety.derive_target_ok_elim
#print axioms OsAccessSafety.derive_confine_ok_elim
#print axioms OsAccessSafety.hop_ok_elim
#print axioms OsAccessSafety.chain_alive_elim
#print axioms OsAccessSafety.stream_chunk_ok_elim
#print axioms OsAccessSafety.A1_space_isolation
#print axioms OsAccessSafety.A2_sensitive_owner_only
#print axioms OsAccessSafety.A3_non_exfil_and_write_down
#print axioms OsAccessSafety.A4_sealed_immutable
#print axioms OsAccessSafety.A5_epoch_revoke_and_erasure
#print axioms OsAccessSafety.A6_stale_gen_or_boot_denied
#print axioms OsAccessSafety.A7_derive_monotonic
#print axioms OsAccessSafety.A8_untrusted_and_oneshot_confinement
#print axioms OsAccessSafety.A9a_lease_bounds
#print axioms OsAccessSafety.A9b_lifecycle_bounds
#print axioms OsAccessSafety.A9c_entry_visible_bounds
#print axioms OsAccessSafety.A9d_fs_bounds
#print axioms OsAccessSafety.A9e_flow_bounds
#print axioms OsAccessSafety.A9f_egress_bounds
#print axioms OsAccessSafety.A9g_derive_bounds
#print axioms OsAccessSafety.A9h_chain_alive_bounds
#print axioms OsAccessSafety.A9i_stream_chunk_bounds
#print axioms OsAccessSafety.aCar_pair
#print axioms OsAccessSafety.aCdr_pair
#print axioms OsAccessSafety.aNull_pair
#print axioms OsAccessSafety.aIsList_pair
#print axioms OsAccessSafety.aIsList_encodeProperList
#print axioms OsAccessSafety.aTruth_ite_nil
#print axioms OsAccessSafety.aTruth_ite_bool
#print axioms OsAccessSafety.aTruth_nil
#print axioms OsAccessSafety.bool_ite_false
#print axioms OsAccessSafety.bool_ite_self
#print axioms OsAccessSafety.aTruth_aBool_pure
#print axioms OsAccessSafety.aTruth_or_aval
#print axioms OsAccessSafety.aTruth_aNot
#print axioms OsAccessSafety.aFxGe_aval_eq
#print axioms OsAccessSafety.aFxLe_aval_eq
#print axioms OsAccessSafety.aFxEq_aval_eq
#print axioms OsAccessSafety.aFxAnd_aval_eq
#print axioms OsAccessSafety.inFix61_lit
#print axioms OsAccessSafety.lifecycle_aval_eq_typed
#print axioms OsAccessSafety.lease_aval_eq_typed
#print axioms OsAccessSafety.obj_common_aval_eq_typed
#print axioms OsAccessSafety.obj_target_aval_eq_typed
#print axioms OsAccessSafety.visible_mode_aval_eq_typed
#print axioms OsAccessSafety.entry_visible_aval_eq_typed
#print axioms OsAccessSafety.aTruth_aIsFix61_eq
#print axioms OsAccessSafety.aIn61_int_elim
#print axioms OsAccessSafety.aPairp_true_iff
#print axioms OsAccessSafety.aIsFix61_true_iff
#print axioms OsAccessSafety.decodeEntry10_all_inFix61
#print axioms OsAccessSafety.decodeEntry10_erased_inFix61
#print axioms OsAccessSafety.decodeEntry10_none_of_not_shape
#print axioms OsAccessSafety.filter_row_pred_eq
#print axioms OsAccessSafety.A10_projection_exact_filter
#print axioms OsAccessSafety.list_filter_false
#print axioms OsAccessSafety.list_filter_false_mem
#print axioms OsAccessSafety.A10b_filter_invalid_lifecycle_or_lease_nil
#print axioms OsAccessSafety.A11_ancestor_chain_revoke
#print axioms OsAccessSafety.A11b_anc_dead_denies_all
#print axioms OsAccessSafety.A12_scoped_obj_confinement
#print axioms OsAccessSafety.A13_scoped_obj_owner_and_temporal
#print axioms OsAccessSafety.A13e_filter_query_no_nonowner_cls2
#print axioms OsAccessSafety.A13e_filter_scoped_query_nonowner_cls2_nil
#print axioms OsAccessSafety.A14_egress_hwm
#print axioms OsAccessSafety.hwm_pack_eq
#print axioms OsAccessSafety.A15a_hwm_next_exact
#print axioms OsAccessSafety.A15b_hwm_recv_exact
#print axioms OsAccessSafety.hwm_unpack_exact
#print axioms OsAccessSafety.A15c_hwm_next_unpack_exact
#print axioms OsAccessSafety.A15d_hwm_recv_unpack_exact
#print axioms OsAccessSafety.A16_stream_chunk_revocation
#print axioms OsAccessSafety.W1_positive_read
#print axioms OsAccessSafety.W2_positive_write
#print axioms OsAccessSafety.W3_positive_flow
#print axioms OsAccessSafety.W4a_positive_derive_unscoped
#print axioms OsAccessSafety.W4b_positive_derive_scoped
#print axioms OsAccessSafety.W5_filter_exact_four_rows
#print axioms OsAccessSafety.W6a_scoped_nonowner_cls2_read_retained
#print axioms OsAccessSafety.W6b_scoped_nonowner_cls2_query_dropped
#print axioms OsAccessSafety.W6c_scoped_owner_cls2_query_retained
