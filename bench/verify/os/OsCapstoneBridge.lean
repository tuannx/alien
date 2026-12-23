-- @alien-proof: extracted
/-
OsCapstoneBridge.lean -- Compositional Lean 4.36.0 bridge proofs (C1..C13) for the
AlienOS Capstone (`CAPSTONE-KVM-V1`, `CAPSTONE-V2.1`, `CAPSTONE-A64-V1`), directly over the
extracted Typed Alien-S leaves in `ExtractedUnified.lean` and the domain refinement proofs in
`UnifiedRefinementProofs.lean`.

Trust-boundary note: `C1..C10` prove properties directly over kernel-linked Typed Alien-S leaves
and structural policy tables; `C11..C13` (`cap_v21_afs_flow_admit`, `cap_aosw1_snap_admit`,
`cap_a64_boot_admit`, `cap_a64_quarantine_latch`) are extracted pure decision-model leaves
(`--strict-unpriv` MIR-verified on x86-64 and AArch64): `C11` models the AlienFS store-fence /
client-op gating (`docs/ALIEN-FS-HW-STORAGE-DESIGN.md` Section 2.2, `kcapstone_afs.inc`
`afs_client_admit_locked`) and write-down / sink-confinement / reply taint-fold half of
`docs/ALIEN-FS-PROVEN-ACCESS-DESIGN.md` Section 3.1 (not full Rule A3(a)-(d)); `C12` is an
abstract whole-OS provenance decision model complementing `tools/os_whole_audit.aln`
(`os-wc-coherent-p` / `os-wc-epoch-step-ok`) and `kkeystore.c`/`ktpm.c` PCR-12 closure invariants
(not mirroring `kcapstone.c`); `C13` models `examples/alien_os/unified_a64/{kernel_a64.c,virtio_mmio_a64.c}`.
The C kernels enforce their invariants directly rather than calling these 4 decision-model leaves.

Init-only Lean 4.36.0, 0 sorry, zero custom axioms, zero opaque/instance, zero native_decide/bv_decide.
-/
import ExtractedUnified
import UnifiedRefinementProofs

namespace AlienOSCapstoneBridge

open AlienOSUnifiedExtract

/-! ## Section 0: Shared BitVec & Option Helpers -/

private theorem bind_some_elim {A B : Type} {o : Option A} {f : A -> Option B} {y : B} {P : Prop}
    (k : forall x, o = some x -> f x = some y -> P) : Option.bind o f = some y -> P := by
  intro h; cases o; cases h; exact k _ rfl h

private theorem slt_eq_false_iff (a b : W) : BitVec.slt a b = false <-> b.toInt <= a.toInt := by
  rw [BitVec.slt_eq_decide]; by_cases h : a.toInt < b.toInt; simp [h]; simp [h]; omega

private theorem sle_eq_false_iff (a b : W) : BitVec.sle a b = false <-> b.toInt < a.toInt := by
  rw [BitVec.sle_eq_decide]; by_cases h : a.toInt <= b.toInt; simp [h]; simp [h]; omega

private theorem not_eq_true_iff (b : Bool) : (Not (b = true)) <-> b = false := by cases b <;> simp

private theorem if_eq_some_elim {A : Type} {c : Bool} {t e : Option A} {y : A} {P : Prop}
    (h : (if c = true then t else e) = some y) (k1 : c = true -> t = some y -> P) (k2 : c = false -> e = some y -> P) :
    P := by cases c; exact k2 rfl h; exact k1 rfl h

private theorem sle_eq_true_iff (a b : W) : BitVec.sle a b = true <-> a.toInt <= b.toInt := by
  rw [BitVec.sle_eq_decide]; simp

private theorem bne_eq_false_iff (a b : W) : (a != b) = false <-> a = b := by
  constructor; intro h; exact of_decide_eq_true (by simpa [bne] using h); intro h; subst h; simp

private theorem beq_eq_false_iff (a b : W) : (a == b) = false <-> Ne a b := by
  constructor; intro h heq; subst heq; simp at h; intro h; exact beq_false_of_ne h

private theorem slice_load8_some_of_le (s : Slice) (off : W) (h0 : (0 : Int) <= off.toInt)
    (hle : off.toInt + 8 <= s.len.toInt) : exists v : W, s.load off 0 8 = some v := by
  unfold Slice.load inRange; have h1 : decide ((0 : Int) <= off.toInt) = true := decide_eq_true h0
  have h2 : decide (off.toInt + ((0 + 8 : Nat) : Int) <= s.len.toInt) = true := decide_eq_true (by simpa using hle)
  rw [h1, h2]; exact (.intro _ rfl)

/-- Fast O(1)-lookup word-addressed `Slice` constructor for concrete witness proofs. -/
def mkWordSlice (len : W) (wordAt : Nat → W) : Slice :=
  { len := len
    mem := fun j => BitVec.ofNat 8 ((wordAt (j / 8)).toNat >>> (8 * (j % 8))) }

/-! ## Section 1: C1..C4 Compositional Kernel Invariants -/

/-- **C1 (Trusted-Overlay Non-Spoofing)**: any client draw admitted by `vgpu_rect_safe`
against the `320x168` client surface stays strictly inside `x < 320, y < 168` (disjoint
from trusted chrome rows `168..199`), and any rectangle overlapping `y + h > 168` is
rejected (`some 0`). -/
theorem capstone_c1_overlay_non_spoofing (xy wh : W) : (vgpu_rect_safe xy wh ((320 : W) ||| ((168 : W) <<< 16)) = some
    (1 : W) -> forall px py : Nat, ((xy &&& (65535 : W)).toNat <= px /\ px < (xy &&& (65535 : W)).toNat +
    (wh &&& (65535 : W)).toNat) -> (((xy >>> 16) &&& (65535 : W)).toNat <= py /\ py <
    ((xy >>> 16) &&& (65535 : W)).toNat + ((wh >>> 16) &&& (65535 : W)).toNat) -> px < 320 /\ py < 168) /\
    (168 < ((xy >>> 16) &&& (65535 : W)).toNat + ((wh >>> 16) &&& (65535 : W)).toNat -> vgpu_rect_safe xy wh
    ((320 : W) ||| ((168 : W) <<< 16)) = some (0 : W)) :=
  (.intro (fun hok px py hx hy => vgpu_rect_safe_client_never_touches_chrome xy wh hok px py hx hy)
      (fun hspoof => vgpu_rect_safe_rejects_chrome_spoof xy wh hspoof))

/-- **C2a (Cap32 Live-Slot Refusal)**: `cap32_mint` refuses to overwrite any live slot
(`(cur_fl &&& 1) != 0`), returning `-1` with zero mutation of `tbl`. -/
theorem capstone_c2_cap32_live_slot_refused (tbl objs tbl' : Slice) (slot_oid rf cur_fl h : W)
    (hfl : tbl.load ((slot_oid &&& (4294967295 : W)) <<< 5) 26 2 = some cur_fl) (hlive : (cur_fl &&& (1 : W)) !=
    (0 : W)) (hmint : cap32_mint tbl objs slot_oid rf = some (h, tbl')) : h = (-1 : W) /\ tbl' = tbl :=
  cap32_mint_live_slot_fails_closed tbl objs tbl' slot_oid rf cur_fl h hfl hlive hmint

/-- **C2b (Cap32 One-Shot Single-Use & ABA Non-Forgery)**: composing `cap32_mint_oneshot_single_use`
and `cap32_revoke_then_remint_rejects_stale_aba`:
1. Any one-shot handle minted by `cap32_mint` cannot be consumed twice.
2. Any stale handle from before `cap32_revoke_slot` + `cap32_mint` is rejected (`some (0, tbl2)`). -/
theorem capstone_c2_cap32_oneshot_aba :
    (∀ (tbl objs tbl1 tbl2 : Slice) (slot_oid rf h req req2 : W),
      cap32_mint tbl objs slot_oid rf = some (h, tbl1) →
      h ≠ (-1 : W) →
      ((rf >>> 32) &&& (2 : W)) != (0 : W) →
      cap32_check_consume tbl1 objs h req = some ((1 : W), tbl2) →
      cap32_check_consume tbl2 objs h req2 = some ((0 : W), tbl2)) ∧
    (∀ (tbl objs tbl1 tbl2 : Slice) (slot slot_oid rf h_new req se : W),
      tbl.load (slot <<< 5) 20 4 = some se →
      cap32_revoke_slot tbl slot = some ((0 : W), tbl1) →
      (slot_oid &&& (4294967295 : W)) = slot →
      cap32_mint tbl1 objs slot_oid rf = some (h_new, tbl2) →
      cap32_check_consume tbl2 objs (slot ||| (se <<< 32)) req = some ((0 : W), tbl2)) :=
  ⟨fun tbl objs tbl1 tbl2 slot_oid rf h req req2 hm hne ho hc =>
     cap32_mint_oneshot_single_use tbl objs tbl1 tbl2 slot_oid rf h req req2 hm hne ho hc,
   fun tbl objs tbl1 tbl2 slot slot_oid rf h_new req se hse hrev hs hm =>
     cap32_revoke_then_remint_rejects_stale_aba tbl objs tbl1 tbl2 slot slot_oid rf h_new req se hse hrev hs hm⟩

/-- **C3 (Linear Moved-Page Tombstone & W^X)**: `upt_map` rejects any `W|X` mapping (`-3`)
without mutating `pt`, and `upt_tomb` permanently marks a moved page so subsequent
`upt_lookup` returns `-2` and repeated `upt_tomb` returns `(-2, pt')`. -/
theorem capstone_c3_linear_tombstone_wx : (forall (pt : Slice) (va phys flags : W), BitVec.slt pt.len (4096 : W) =
    false -> BitVec.ult va (1073741824 : W) = false -> BitVec.ule (1075838976 : W) va = false -> (va &&& (4095 : W)) =
    (0 : W) -> (flags &&& (3 : W)) = (3 : W) -> upt_map pt va phys flags = some ((-3 : W), pt)) /\
    (forall (pt pt' : Slice) (va r need_w : W), upt_tomb pt va = some (r, pt') -> Ne r (-1 : W) -> Ne r (-2 : W) ->
    upt_lookup pt' va need_w = some ((-2 : W)) /\ upt_tomb pt' va = some ((-2 : W), pt')) :=
  (.intro (fun pt va phys flags h1 h2 h3 h4 h5 => upt_map_wx_rejected pt va phys flags h1 h2 h3 h4 h5)
      (fun pt pt' va r need_w ht h1 h2 => upt_tomb_marks_moved_and_blocks_reuse pt pt' va r need_w ht h1 h2))

/-- **C4 (Capability Grant No-Escalation & Monotonic Slot-Epoch)**:
composes `cap_grant_attenuates_and_strips_grant`, `cap_grant_slot_epoch_monotonic`,
and `cap_grant_saturated_slot_epoch_fails_closed`. -/
theorem capstone_c4_grant_no_escalation_monotonic :
    (∀ (caps objs caps' : Slice) (route mask r : W),
      cap_grant caps objs route mask = some (r, caps') →
      r ≠ (-1 : W) →
      ((r &&& mask) = r ∧ (r &&& (32 : W)) = (0 : W)) ∧
      ∃ prev : W,
        caps.load ((((route >>> 16) &&& (255 : W)) <<< 10) + ((route &&& (255 : W)) <<< 5)) 20 4 = some prev ∧
        (0 : Int) ≤ prev.toInt ∧ prev.toInt < 2147483646 ∧
        caps'.load ((((route >>> 16) &&& (255 : W)) <<< 10) + ((route &&& (255 : W)) <<< 5)) 20 4 = some (prev + (1 : W))) ∧
    (∀ (caps objs caps' : Slice) (route mask r prev : W),
      caps.load ((((route >>> 16) &&& (255 : W)) <<< 10) + ((route &&& (255 : W)) <<< 5)) 20 4 = some prev →
      (prev.toInt < 0 ∨ 2147483646 ≤ prev.toInt) →
      cap_grant caps objs route mask = some (r, caps') →
      r = (-1 : W) ∧ caps' = caps) :=
  ⟨fun caps objs caps' route mask r hg hok =>
     ⟨cap_grant_attenuates_and_strips_grant caps objs caps' route mask r hg hok,
      cap_grant_slot_epoch_monotonic caps objs caps' route mask r hg hok⟩,
   fun caps objs caps' route mask r prev hp hb hg =>
     cap_grant_saturated_slot_epoch_fails_closed caps objs caps' route mask r prev hp hb hg⟩

/-! ## Section 2: C4b AlienNet Extracted Leaf Specifications -/

/-- **C4b.1 (`os_net_zone_v4` classification)**:
- `169.254/16` (link-local/cloud metadata) and `100.100.100.200` -> `some 0` (reserved).
- `127/8` (valid octets) -> `some 1` (loopback).
- `10/8`, `100.64/10` (except `100.100.100.200`), `172.16/12`, `192.168/16` -> `some 2` (private). -/
theorem capstone_c4b_net_zone_v4_classifies (a b c d : W) (ha : (0 : Int) <= a.toInt /\ a.toInt <= 255)
    (hb : (0 : Int) <= b.toInt /\ b.toInt <= 255) (hc : (0 : Int) <= c.toInt /\ c.toInt <= 255)
    (hd : (0 : Int) <= d.toInt /\ d.toInt <= 255) : (a = (169 : W) /\ b = (254 : W) -> os_net_zone_v4 a b c d = some
    (0 : W)) /\ (a = (100 : W) /\ b = (100 : W) /\ c = (100 : W) /\ d = (200 : W) -> os_net_zone_v4 a b c d = some
    (0 : W)) /\ (a = (127 : W) -> os_net_zone_v4 a b c d = some (1 : W)) /\ (a = (10 : W) -> os_net_zone_v4 a b c d =
    some (2 : W)) /\ (a = (100 : W) /\ (64 : Int) <= b.toInt /\ b.toInt <= 127 /\ Not
    (b = (100 : W) /\ c = (100 : W) /\ d = (200 : W)) -> os_net_zone_v4 a b c d = some (2 : W)) /\
    (a = (172 : W) /\ (16 : Int) <= b.toInt /\ b.toInt <= 31 -> os_net_zone_v4 a b c d = some (2 : W)) /\
    (a = (192 : W) /\ b = (168 : W) -> os_net_zone_v4 a b c d = some (2 : W)) := by
  have hba : BitVec.slt a (0 : W) = false := (slt_eq_false_iff _ _).mpr ha.1
  have hba2 : BitVec.slt (255 : W) a = false := (slt_eq_false_iff _ _).mpr ha.2
  have hbb : BitVec.slt b (0 : W) = false := (slt_eq_false_iff _ _).mpr hb.1
  have hbb2 : BitVec.slt (255 : W) b = false := (slt_eq_false_iff _ _).mpr hb.2
  have hbc : BitVec.slt c (0 : W) = false := (slt_eq_false_iff _ _).mpr hc.1
  have hbc2 : BitVec.slt (255 : W) c = false := (slt_eq_false_iff _ _).mpr hc.2
  have hbd : BitVec.slt d (0 : W) = false := (slt_eq_false_iff _ _).mpr hd.1
  have hbd2 : BitVec.slt (255 : W) d = false := (slt_eq_false_iff _ _).mpr hd.2
  refine (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_))))))
  (intro xq29799; cases xq29799; rename_i xq29800 xq29801; subst xq29800; subst xq29801); unfold os_net_zone_v4
  rw [hba, hba2, hbb, hbb2, hbc, hbc2, hbd, hbd2]; simp
  intro xq29802; cases xq29802; rename_i xq29803 xq29804; subst xq29803; cases xq29804; rename_i xq29805 xq29806; subst
      xq29805; cases xq29806; rename_i xq29807 xq29808; subst xq29807; subst xq29808
  rfl; rintro rfl; unfold os_net_zone_v4; rw [hba, hba2, hbb, hbb2, hbc, hbc2, hbd, hbd2]; simp; rintro rfl
  unfold os_net_zone_v4; rw [hba, hba2, hbb, hbb2, hbc, hbc2, hbd, hbd2]; simp
  intro xq29809; cases xq29809; rename_i xq29810 xq29811; subst xq29810; cases xq29811; rename_i hb64 xq29812; cases
      xq29812; rename_i hb127 hnot_ali
  have h64 : BitVec.sle (64 : W) b = true := (sle_eq_true_iff _ _).mpr hb64
  have h127 : BitVec.sle b (127 : W) = true := (sle_eq_true_iff _ _).mpr hb127
  have hali : ((b == (100 : W)) && ((c == (100 : W)) && (d == (200 : W)))) = false := by
    by_cases hb1 : b = (100 : W); subst hb1; by_cases hc1 : c = (100 : W); subst hc1
    have hd1 : Ne d (200 : W) := fun heq => hnot_ali (.intro rfl (.intro rfl heq)); rw [beq_false_of_ne hd1]; simp
    rw [beq_false_of_ne hc1]; simp; rw [beq_false_of_ne hb1]; simp
  unfold os_net_zone_v4; rw [hba, hba2, hbb, hbb2, hbc, hbc2, hbd, hbd2, h64, h127, hali]; simp
  intro xq29813; cases xq29813; rename_i xq29814 xq29815; subst xq29814; cases xq29815; rename_i hb16 hb31
  have h16 : BitVec.sle (16 : W) b = true := (sle_eq_true_iff _ _).mpr hb16
  have h31 : BitVec.sle b (31 : W) = true := (sle_eq_true_iff _ _).mpr hb31; unfold os_net_zone_v4
  rw [hba, hba2, hbb, hbb2, hbc, hbc2, hbd, hbd2, h16, h31]; simp
  (intro xq29816; cases xq29816; rename_i xq29817 xq29818; subst xq29817; subst xq29818); unfold os_net_zone_v4
  rw [hba, hba2, hbb, hbb2, hbc, hbc2, hbd, hbd2]; simp

/-- **C4b.1b (`os_net_zone_v4` out-of-range octets)**:
any octet `< 0` or `> 255` fails closed to `some 0` (reserved). -/
theorem capstone_c4b_net_zone_v4_oob (a b c d : W) (hoob : a.toInt < 0 \/ 255 < a.toInt \/ b.toInt < 0 \/ 255 <
    b.toInt \/ c.toInt < 0 \/ 255 < c.toInt \/ d.toInt < 0 \/ 255 < d.toInt) : os_net_zone_v4 a b c d = some
    (0 : W) := by
  have hcond : ((BitVec.slt a (0 : W)) || ((BitVec.slt (255 : W) a) || ((BitVec.slt b (0 : W)) ||
      ((BitVec.slt (255 : W) b) || ((BitVec.slt c (0 : W)) || ((BitVec.slt (255 : W) c) ||
      ((BitVec.slt d (0 : W)) || (BitVec.slt (255 : W) d)))))))) = true := by
    simp only [Bool.or_eq_true, BitVec.slt_eq_decide, decide_eq_true_eq]
    rcases hoob with h | h | h | h | h | h | h | h <;> simp [h]
  unfold os_net_zone_v4; rw [hcond]; rfl

/-- **C4b.2 (`os_net_prov_ok` exact characterization)**:
`os_net_prov_ok dom_hwm dom_fhwm dom_sinks req_sink = some 1` iff all bounds hold,
`req_sink ∈ {8, 16}`, `dom_hwm < 3`, `dom_fhwm < 2`, not `(dom_hwm = 2 ∧ req_sink = 16)`,
and `(dom_sinks &&& req_sink) = req_sink`. -/
theorem capstone_c4b_net_prov_ok_iff (dom_hwm dom_fhwm dom_sinks req_sink : W) : os_net_prov_ok dom_hwm dom_fhwm
    dom_sinks req_sink = some (1 : W) <-> (0 : Int) <= dom_hwm.toInt /\ dom_hwm.toInt < 3 /\ (0 : Int) <=
    dom_fhwm.toInt /\ dom_fhwm.toInt < 2 /\ (0 : Int) <= dom_sinks.toInt /\ dom_sinks.toInt <= 63 /\
    (req_sink = (8 : W) \/ req_sink = (16 : W)) /\ Not (dom_hwm = (2 : W) /\ req_sink = (16 : W)) /\
    (dom_sinks &&& req_sink) = req_sink := by
  unfold os_net_prov_ok; constructor; intro h; split at h; (cases h); rename_i g1; split at h; (cases h); rename_i g2
  rw [not_eq_true_iff] at g1 g2
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff, slt_eq_false_iff, sle_eq_false_iff] at g1 g2
  cases g1; rename_i h0 xq29819; cases xq29819; rename_i _ xq29820; cases xq29820; rename_i hf0 xq29821; cases xq29821;
      rename_i _ xq29822; cases xq29822; rename_i hs0 xq29823; cases xq29823; rename_i hs63 hr
  cases g2; rename_i h3 xq29824; cases xq29824; rename_i hf2 xq29825; cases xq29825; rename_i h216 hsink
  refine (.intro h0 (.intro h3 (.intro hf0 (.intro hf2 (.intro hs0 (.intro hs63 (.intro hr (.intro ?_ hsink))))))))
  (intro xq29826; cases xq29826; rename_i xq29827 xq29828; subst xq29827; subst xq29828); simp at h216
  intro xq29829; cases xq29829; rename_i h0 xq29830; cases xq29830; rename_i h3 xq29831; cases xq29831; rename_i hf0
      xq29832; cases xq29832; rename_i hf2 xq29833; cases xq29833; rename_i hs0 xq29834; cases xq29834; rename_i hs63
      xq29835; cases xq29835; rename_i hr xq29836; cases xq29836; rename_i h216 hsink
  have h4i : (4 : W).toInt = 4 := Eq.refl _
  have g1 : ((BitVec.slt dom_hwm (0 : W)) || ((BitVec.slt (4 : W) dom_hwm) ||
      ((BitVec.slt dom_fhwm (0 : W)) || ((BitVec.slt (4 : W) dom_fhwm) ||
      ((BitVec.slt dom_sinks (0 : W)) || ((BitVec.slt (63 : W) dom_sinks) || ((req_sink != (8 : W)) &&
      (req_sink != (16 : W))))))))) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff, slt_eq_false_iff]
    exact (.intro h0 (.intro (by omega) (.intro hf0 (.intro (by omega) (.intro hs0 (.intro hs63 hr))))))
  have h216b : ((dom_hwm == (2 : W)) && (req_sink == (16 : W))) = false := by
    by_cases h1 : dom_hwm = (2 : W); subst h1; have h2 : Ne req_sink (16 : W) := fun heq => h216 (.intro rfl heq)
    rw [beq_false_of_ne h2]; rfl; rw [beq_false_of_ne h1]; rfl
  have g2 : ((BitVec.sle (3 : W) dom_hwm) || ((BitVec.sle (2 : W) dom_fhwm) || (((dom_hwm == (2 : W)) &&
      (req_sink == (16 : W))) || ((dom_sinks &&& req_sink) != req_sink)))) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff, sle_eq_false_iff]
    exact (.intro h3 (.intro hf2 (.intro h216b hsink)))
  rw [g1, g2]; rfl

/-- **C4b.3 (`os_net_dial_allowed_core` implies `os_net_zone_ok = some 1` and `os_net_prov_ok = some 1`)**:
whenever `os_net_dial_allowed_core args = some 1`, the loaded arguments satisfy both
`os_net_zone_ok req_zone cap_zones dom_untrusted lo_dev = some 1` and
`os_net_prov_ok dom_hwm dom_fhwm dom_sinks zsink = some 1`. -/
theorem capstone_c4b_dial_implies_zone_and_prov (args : Slice) (h : os_net_dial_allowed_core args = some (1 : W)) :
    (288 : Int) <= args.len.toInt /\ exists dom_untrusted dom_hwm dom_fhwm dom_sinks cap_zones req_zone lo_dev : W,
    args.load (120 : W) 0 8 = some dom_untrusted /\ args.load (128 : W) 0 8 = some dom_hwm /\ args.load (136 : W) 0 8 =
    some dom_fhwm /\ args.load (144 : W) 0 8 = some dom_sinks /\ args.load (184 : W) 0 8 = some cap_zones /\ args.load
    (248 : W) 0 8 = some req_zone /\ args.load (272 : W) 0 8 = some lo_dev /\ os_net_zone_ok req_zone cap_zones
    dom_untrusted lo_dev = some (1 : W) /\ os_net_prov_ok dom_hwm dom_fhwm dom_sinks
    (if req_zone == (1 : W) then (8 : W) else (16 : W)) = some (1 : W) := by
  unfold os_net_dial_allowed_core at h; dsimp only at h; refine if_eq_some_elim h (fun _ h => ?_) (fun hlen h => ?_)
  cases h
  . have hlen_ge : (288 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen;
        (repeat (revert h; refine bind_some_elim fun _ _ h => ?_)); refine if_eq_some_elim h (fun _ h => ?_)
        (fun _ h => ?_); (cases h); refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); (cases h); refine
        if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); (cases h);
        (revert h; refine bind_some_elim fun cl_z hcl_z h => ?_); refine if_eq_some_elim h (fun _ h => ?_)
        (fun hcl_z_ok h2 => ?_); (cases h); have hz1 : cl_z = (1 : W) := (bne_eq_false_iff _ _).mp hcl_z_ok; subst hz1;
        refine if_eq_some_elim h2 (fun _ h2 => ?_) (fun _ h2 => ?_); (cases h2);
        (revert h2; refine bind_some_elim fun sc hsc h2 => ?_); refine if_eq_some_elim h2 (fun _ h2 => ?_)
        (fun hsc_f _ => ?_); (cases h2); subst hsc_f; refine if_eq_some_elim hsc (fun _ hsc => ?_) (fun _ hsc => ?_);
        (cases hsc); (revert hsc; refine bind_some_elim fun cl_p hcl_p hsc => ?_); have hsc_eq := Option.some.inj hsc;
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff] at hsc_eq; (cases hsc_eq; rename_i hp1 _); subst hp1
    exact (.intro hlen_ge (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
        (.intro _ (.intro (by assumption) (.intro (by assumption) (.intro (by assumption)
        (.intro (by assumption) (.intro (by assumption) (.intro (by assumption) (.intro (by assumption)
        (.intro hcl_z hcl_p))))))))))))))))

/-- **C4b.4 (`os_net_tx_chunk_ok` bounds & provenance)**:
admission (`= some 1`) implies `args.len >= 216`, `os_net_prov_ok = some 1`,
`1 <= chunk_len <= 65536`, `0 <= bytes_sent <= max_bytes`, and `chunk_len <= max_bytes - bytes_sent`. -/
theorem capstone_c4b_tx_chunk_bounds (args : Slice) (h : os_net_tx_chunk_ok args = some (1 : W)) : (216 : Int) <=
    args.len.toInt /\ exists dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : W, args.load (160 : W) 0
    8 = some dom_hwm /\ args.load (168 : W) 0 8 = some dom_fhwm /\ args.load (176 : W) 0 8 = some dom_sinks /\ args.load
    (184 : W) 0 8 = some s_sink /\ args.load (192 : W) 0 8 = some bytes_sent /\ args.load (200 : W) 0 8 = some
    chunk_len /\ args.load (208 : W) 0 8 = some max_bytes /\ os_net_prov_ok dom_hwm dom_fhwm dom_sinks s_sink = some
    (1 : W) /\ (1 : Int) <= chunk_len.toInt /\ chunk_len.toInt <= 65536 /\ (0 : Int) <= bytes_sent.toInt /\
    bytes_sent.toInt <= max_bytes.toInt /\ chunk_len.toInt <= (max_bytes - bytes_sent).toInt := by
  unfold os_net_tx_chunk_ok at h; dsimp only at h; refine if_eq_some_elim h (fun _ h => ?_) (fun hlen h => ?_); cases h
  . have hlen_ge : (216 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen;
        (repeat (revert h; refine bind_some_elim fun _ _ h => ?_)); refine if_eq_some_elim h (fun _ h => ?_)
        (fun _ h => ?_); (cases h); (revert h; refine bind_some_elim fun cl_p hcl_p h => ?_); refine if_eq_some_elim h
        (fun _ h => ?_) (fun hcl_p_ok h2 => ?_); (cases h); have hp1 : cl_p = (1 : W) := (bne_eq_false_iff _ _).mp
        hcl_p_ok; subst hp1; refine if_eq_some_elim h2 (fun _ h2 => ?_) (fun hbnd _ => ?_); (cases h2); simp only
        [Bool.or_eq_false_iff, slt_eq_false_iff] at hbnd; cases hbnd; rename_i hbs0 xq29837; cases xq29837; rename_i _
        xq29838; cases xq29838; rename_i _ xq29839; cases xq29839; rename_i _ xq29840; cases xq29840; rename_i hbm
        xq29841; cases xq29841; rename_i hcl1 xq29842; cases xq29842; rename_i hcl64 hrem
    exact (.intro hlen_ge (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
        (.intro _ (.intro (by assumption) (.intro (by assumption) (.intro (by assumption)
        (.intro (by assumption) (.intro (by assumption) (.intro (by assumption) (.intro (by assumption)
        (.intro hcl_p (.intro hcl1 (.intro hcl64 (.intro hbs0 (.intro hbm hrem))))))))))))))))))))

/-- **C4b.5 (`os_net_rx_chunk_ok` bounds)**:
admission (`= some 1`) implies `args.len >= 200`, `0 <= in_cls <= 3`, `0 <= in_sinks <= 63`,
`1 <= chunk_len <= 65536`, `0 <= bytes_recv <= max_bytes`, and `chunk_len <= max_bytes - bytes_recv`. -/
theorem capstone_c4b_rx_chunk_bounds (args : Slice) (h : os_net_rx_chunk_ok args = some (1 : W)) : (200 : Int) <=
    args.len.toInt /\ exists in_cls in_sinks bytes_recv chunk_len max_bytes : W, args.load (160 : W) 0 8 = some
    in_cls /\ args.load (168 : W) 0 8 = some in_sinks /\ args.load (176 : W) 0 8 = some bytes_recv /\ args.load
    (184 : W) 0 8 = some chunk_len /\ args.load (192 : W) 0 8 = some max_bytes /\ (0 : Int) <= in_cls.toInt /\
    in_cls.toInt <= 3 /\ (0 : Int) <= in_sinks.toInt /\ in_sinks.toInt <= 63 /\ (1 : Int) <= chunk_len.toInt /\
    chunk_len.toInt <= 65536 /\ (0 : Int) <= bytes_recv.toInt /\ bytes_recv.toInt <= max_bytes.toInt /\
    chunk_len.toInt <= (max_bytes - bytes_recv).toInt := by
  unfold os_net_rx_chunk_ok at h; dsimp only at h; refine if_eq_some_elim h (fun _ h => ?_) (fun hlen h => ?_); cases h
  . have hlen_ge : (200 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
    (repeat (revert h; refine bind_some_elim fun _ _ h => ?_)); refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_)
    (cases h); refine if_eq_some_elim h (fun _ h => ?_) (fun hbnd _ => ?_); cases h
    simp only [Bool.or_eq_false_iff, slt_eq_false_iff] at hbnd
    cases hbnd; rename_i hc0 xq29843; cases xq29843; rename_i hc3 xq29844; cases xq29844; rename_i hs0 xq29845; cases
        xq29845; rename_i hs63 xq29846; cases xq29846; rename_i hbr0 xq29847; cases xq29847; rename_i _ xq29848; cases
        xq29848; rename_i _ xq29849; cases xq29849; rename_i _ xq29850; cases xq29850; rename_i hbm xq29851; cases
        xq29851; rename_i hcl1 xq29852; cases xq29852; rename_i hcl64 hrem
    exact (.intro hlen_ge (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
        (.intro (by assumption) (.intro (by assumption) (.intro (by assumption)
        (.intro (by assumption) (.intro (by assumption) (.intro hc0 (.intro hc3 (.intro hs0
        (.intro hs63 (.intro hcl1 (.intro hcl64 (.intro hbr0 (.intro hbm hrem)))))))))))))))))))

/-! ## Section 3: C5 Concrete `CAPSTONE-KVM-V1` Policy Join & ObjectTable Disjointness -/

/-- Minimal policy row for a domain in `CAPSTONE-KVM-V1`. -/
structure CapstoneDomPolicy where
  domId : Nat
  untrusted : Nat
  hasDma : Bool
  hasMmio : Bool
  hasIrq : Bool
  hasGpu : Bool
  hasInp : Bool
  hasNetBrokerEp : Bool
  netGrantCount : Nat

/-- Primary 5-service `CAPSTONE-KVM-V1` policy table (synced 1-to-1 with `CAP_SVC_TABLE`
and `CAP_DOMAIN_UNTRUSTED` emitted by `tools/os_capstone_pack.aln`):
`files (3)`, `alien-pic (6)`, `desktop (14)`, `blk_drv (40, untrusted=1)`, `nic_drv (46, untrusted=1)`. -/
def capstonePrimaryPolicy : List CapstoneDomPolicy :=
  [ { domId := 3,  untrusted := 0, hasDma := false, hasMmio := false, hasIrq := false, hasGpu := false, hasInp := false, hasNetBrokerEp := false, netGrantCount := 0 },
    { domId := 6,  untrusted := 0, hasDma := false, hasMmio := false, hasIrq := false, hasGpu := false, hasInp := false, hasNetBrokerEp := true,  netGrantCount := 1 },
    { domId := 14, untrusted := 0, hasDma := false, hasMmio := false, hasIrq := false, hasGpu := true,  hasInp := true,  hasNetBrokerEp := false, netGrantCount := 0 },
    { domId := 40, untrusted := 1, hasDma := true,  hasMmio := true,  hasIrq := true,  hasGpu := false, hasInp := false, hasNetBrokerEp := false, netGrantCount := 0 },
    { domId := 46, untrusted := 1, hasDma := false, hasMmio := true,  hasIrq := true,  hasGpu := false, hasInp := false, hasNetBrokerEp := true,  netGrantCount := 0 } ]

/-- Negative-probe 6-service `CAPSTONE-KVM-V1` policy table (adds `alien-ai (13)` untrusted). -/
def capstoneNegProbePolicy : List CapstoneDomPolicy :=
  capstonePrimaryPolicy ++
  [ { domId := 13, untrusted := 1, hasDma := false, hasMmio := false, hasIrq := false, hasGpu := false, hasInp := false, hasNetBrokerEp := true, netGrantCount := 0 } ]

/-- Fixed kernel ObjectTable IDs (synced 1-to-1 with `kernel.h` and `kcapstone.h`). -/
def objConsole : Nat := 0
def objSpawn : Nat := 1
def objBlk : Nat := 2
def objNet : Nat := 3
def objIrqBlk : Nat := 4
def objIrqNet : Nat := 5
def objDma : Nat := 6
def objShared : Nat := 7
def objNetbroker : Nat := 8
def objConsent : Nat := 9
def objGpu : Nat := 10
def objInp : Nat := 11
def objFloor : Nat := 13
def objKindNetbroker : Nat := 9
def objDom (d : Nat) : Nat := 16 + d

/-- Ordered list of fixed kernel ObjectTable IDs (`0..11, 13`). -/
def capstoneFixedObjIds : List Nat :=
  [objConsole, objSpawn, objBlk, objNet, objIrqBlk, objIrqNet,
   objDma, objShared, objNetbroker, objConsent, objGpu, objInp, objFloor]

/-- Check pairwise distinctness of a `List Nat`. -/
def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctNat xs

/-- **C5a (`CAPSTONE-KVM-V1` Primary 5-Service Policy Join)**:
pairwise disjoint domain IDs (`3, 6, 14, 40, 46`), `nic_drv (46)` zero DMA (`V3`),
`alien-pic (6)` zero DMA/MMIO/IRQ/GPU/INP (`K18`), and `CAP_EP_NETBROKER` strictly `{6, 46}`
(excluding `files = 3`). -/
theorem capstone_c5_policy_join_primary : allDistinctNat (capstonePrimaryPolicy.map (fun p => p.domId)) = true /\
    (capstonePrimaryPolicy.filter (fun p => p.domId == 46)).all (fun p => p.hasDma == false) = true /\
    (capstonePrimaryPolicy.filter (fun p => p.domId == 6)).all (fun p => !p.hasDma && !p.hasMmio && !p.hasIrq &&
    !p.hasGpu && !p.hasInp) = true /\ (capstonePrimaryPolicy.filter (fun p => p.hasNetBrokerEp)).map
    (fun p => p.domId) = [6, 46] := by decide

/-- **C5b (`CAPSTONE-KVM-V1` Negative-Probe 6-Service Policy Join)**:
pairwise disjoint domain IDs (`3, 6, 14, 40, 46, 13`), `nic_drv (46)` zero DMA (`V3`),
`alien-pic (6)` and `alien-ai (13)` zero DMA/MMIO/IRQ/GPU/INP (`K18`), `alien-ai (13)` has
`untrusted = 1` and `netGrantCount = 0`, and `CAP_EP_NETBROKER` is strictly `{6, 46, 13}`
(excluding `files = 3`). -/
theorem capstone_c5_policy_join_neg_probe : allDistinctNat (capstoneNegProbePolicy.map (fun p => p.domId)) = true /\
    (capstoneNegProbePolicy.filter (fun p => p.domId == 46)).all (fun p => p.hasDma == false) = true /\
    (capstoneNegProbePolicy.filter (fun p => p.domId == 6 || p.domId == 13)).all (fun p => !p.hasDma && !p.hasMmio &&
    !p.hasIrq && !p.hasGpu && !p.hasInp) = true /\ (capstoneNegProbePolicy.filter (fun p => p.domId == 13)).all
    (fun p => p.untrusted == 1 && p.netGrantCount == 0) = true /\ (capstoneNegProbePolicy.filter
    (fun p => p.hasNetBrokerEp)).map (fun p => p.domId) = [6, 46, 13] := by decide

/-- **C5c (`ObjectTable` ID Disjointness)**:
exact pinned fixed kernel object IDs (`0..11, 13`, `OBJ_NETBROKER = 8`, `OBJ_KIND_NETBROKER = 9`,
`OBJ_FLOOR = 13`) are pairwise distinct and disjoint from `OBJ_DOM(d) = 16 + d` for all domain IDs `d : Nat`. -/
theorem capstone_c5_obj_ids_disjoint (oid d : Nat) (hfixed : oid <= 13) : allDistinctNat capstoneFixedObjIds = true /\
    capstoneFixedObjIds = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] /\ objNetbroker = 8 /\ objKindNetbroker = 9 /\
    objFloor = 13 /\ Ne oid (objDom d) /\ Ne objNetbroker (objDom d) /\ Ne objFloor (objDom d) := by
  refine (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro ?_ (.intro ?_ ?_)))))))
  unfold objDom; omega; unfold objDom objNetbroker; omega; unfold objDom objFloor; omega

/-! ## Section 4: C6a Consent-Mint Admission & Positive Witness -/

/-- **C6a.1 (Consent-Mint Admission Soundness)**:
re-exports `capstone_consent_mint_admit_sound` directly over extracted `capstone_consent_mint_admit`:
`= some 1` forces `caller_dom = owner_dom = 3 ≠ req_dom`, `state = 3`, `decision = 1`,
`ticket_armed = 1`, `cancelled = 0`, live gens/epochs, even `picker_space_ep`, and
`confirm_ms <= now_ms <= deadline_ms`. -/
theorem capstone_c6a_mint_admit_sound (args : Slice) (h : capstone_consent_mint_admit args = some (1 : W)) :
    (288 : Int) <= args.len.toInt /\ exists caller_dom owner_dom req_dom state decision ticket_armed cancelled now_ms
    deadline_ms confirm_ms picker_space_ep live_space_ep : W, args.load (0 : W) 0 8 = some caller_dom /\ args.load
    (8 : W) 0 8 = some owner_dom /\ args.load (16 : W) 0 8 = some req_dom /\ args.load (32 : W) 0 8 = some state /\
    args.load (40 : W) 0 8 = some decision /\ args.load (136 : W) 0 8 = some now_ms /\ args.load (144 : W) 0 8 = some
    deadline_ms /\ args.load (152 : W) 0 8 = some confirm_ms /\ args.load (192 : W) 0 8 = some ticket_armed /\ args.load
    (200 : W) 0 8 = some cancelled /\ args.load (256 : W) 0 8 = some picker_space_ep /\ args.load (264 : W) 0 8 = some
    live_space_ep /\ caller_dom = (3 : W) /\ owner_dom = (3 : W) /\ Ne req_dom (3 : W) /\ state = (3 : W) /\ decision =
    (1 : W) /\ ticket_armed = (1 : W) /\ cancelled = (0 : W) /\ (picker_space_ep &&& (1 : W)) = (0 : W) /\
    picker_space_ep = live_space_ep /\ confirm_ms.toInt <= now_ms.toInt /\ now_ms.toInt <= deadline_ms.toInt := by
  have hs := capstone_consent_mint_admit_sound args h; have hlen := hs.1; match hs.2 with
  | ⟨caller_dom, owner_dom, req_dom, _, state, decision, _, _, _, _, _, _, _, _,
     _, _, _, now_ms, deadline_ms, confirm_ms, _, _, _, _, ticket_armed, cancelled, _, _, _, _, _, _,
     picker_space_ep, live_space_ep, _, _, hbody⟩ =>
    have h0 := hbody.1
    have h1 := hbody.2.1
    have h2 := hbody.2.2.1
    have h4 := hbody.2.2.2.2.1
    have h5 := hbody.2.2.2.2.2.1
    have hb16 := hbody.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h17 := hb16.2.1
    have h18 := hb16.2.2.1
    have h19 := hb16.2.2.2.1
    have h24 := hb16.2.2.2.2.2.2.2.2.1
    have h25 := hb16.2.2.2.2.2.2.2.2.2.1
    have hb32 := hb16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h32 := hb32.1
    have h33 := hb32.2.1
    have hp := hb32.2.2.2.2
    have hc3 := hp.1
    have ho3 := hp.2.1
    have hr3 := hp.2.2.1
    have hst := hp.2.2.2.2.1
    have hdec := hp.2.2.2.2.2.1
    have hp13 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hcf := hp13.1
    have hdl := hp13.2.1
    have hp21 := hp13.2.2.2.2.2.2.2.2
    have hta := hp21.1
    have hcan := hp21.2.1
    have hpe := hp21.2.2.2.2.2.1
    have hps := hp21.2.2.2.2.2.2.1
    exact ⟨hlen, caller_dom, owner_dom, req_dom, state, decision, ticket_armed, cancelled,
      now_ms, deadline_ms, confirm_ms, picker_space_ep, live_space_ep,
      h0, h1, h2, h4, h5, h17, h18, h19, h24, h25, h32, h33,
      hc3, ho3, hr3, hst, hdec, hta, hcan, hpe, hps, hcf, hdl⟩
/-- Concrete valid 36-word argument slice for `capstone_consent_mint_admit` (`files=3` -> `alien-pic=6`). -/
-- Word layout for `c6aGoodArgs` (36 words, 288 bytes):
--  0: caller_dom = 3 (files)        1: owner_dom = 3 (files)         2: req_dom = 6 (alien-pic)
--  3: kind = 1 (export object)      4: state = 3 (ARMED/CONFIRMED)   5: decision = 1 (ALLOW)
--  6: req_live = 1                  7: req_gen = 1                   8: live_req_gen = 1
--  9: req_boot = 1                 10: live_boot = 1                11: owner_gen = 1
-- 12: live_owner_gen = 1           13: req_win_live = 1             14: obj_id = 1
-- 15: bound_match = 1              16: eligible = 1                 17: now_ms = 1000
-- 18: deadline_ms = 5000           19: confirm_ms = 900             20: owner_limit_ms = 10000
-- 21: page_visible = 1             22: framed_ro = 0                23: quarantined = 0
-- 24: ticket_armed = 1             25: cancelled = 0                26: display_dom_gen = 1
-- 27: live_display_dom_gen = 1     28: ev_m_gen = 1                 29: live_ev_m_gen = 1
-- 30: presented_egress_ep = 1      31: live_egress_ep = 1           32: picker_space_ep = 2 (even)
-- 33: live_space_ep = 2 (even)     34: ticket_obj_meta_ep = 1       35: req_obj_meta_ep = 1
def c6aGoodArgs : Slice :=
  mkWordSlice (288 : W) (fun i =>
    match Nat.blt i 20 with
    | true =>
      match Nat.blt i 5 with
      | true =>
        match Nat.blt i 3 with
        | true =>
          match Nat.blt i 2 with
          | true =>
            (3 : W)
          | false =>
            (6 : W)
        | false =>
          match Nat.blt i 4 with
          | true =>
            (1 : W)
          | false =>
            (3 : W)
      | false =>
        match Nat.blt i 18 with
        | true =>
          match Nat.blt i 17 with
          | true =>
            (1 : W)
          | false =>
            (1000 : W)
        | false =>
          match Nat.blt i 19 with
          | true =>
            (5000 : W)
          | false =>
            (900 : W)
    | false =>
      match Nat.blt i 25 with
      | true =>
        match Nat.blt i 22 with
        | true =>
          match Nat.blt i 21 with
          | true =>
            (10000 : W)
          | false =>
            (1 : W)
        | false =>
          match Nat.blt i 24 with
          | true =>
            (0 : W)
          | false =>
            (1 : W)
      | false =>
        match Nat.blt i 32 with
        | true =>
          match Nat.blt i 26 with
          | true =>
            (0 : W)
          | false =>
            (1 : W)
        | false =>
          match Nat.blt i 34 with
          | true =>
            (2 : W)
          | false =>
            match Nat.blt i 36 with
            | true =>
              (1 : W)
            | false =>
              (0 : W))

/-- **C6a.2 (Consent-Mint Positive Witness)**: `c6aGoodArgs` is admitted (`some 1`). -/
theorem capstone_c6a_mint_positive_witness : capstone_consent_mint_admit c6aGoodArgs = some (1 : W) := Eq.refl _

/-! ## Section 5: C6b Export Admission, Zero-Burn Denial & Concrete Witnesses -/

/-- Helper: `capstone_export_tx_ok args = some 1` implies `obj_cls < 2` (when `req_zone != 1`),
`1 <= chunk_len <= 1400`, and `os_net_prov_ok m_hwm m_fhwm m_sinks s_sink = some 1`. -/
private theorem export_tx_ok_guards (args : Slice) (h : capstone_export_tx_ok args = some (1 : W)) : (688 : Int) <=
    args.len.toInt /\ exists req_zone obj_cls chunk_len : W, args.load (432 : W) 0 8 = some req_zone /\ args.load
    (496 : W) 0 8 = some obj_cls /\ args.load (672 : W) 0 8 = some chunk_len /\ (1 : Int) <= chunk_len.toInt /\
    chunk_len.toInt <= 1400 /\ (Ne req_zone (1 : W) -> obj_cls.toInt < 2) := by
  unfold capstone_export_tx_ok at h; dsimp only at h; refine if_eq_some_elim h (fun _ h => ?_) (fun hlen h => ?_)
  cases h
  . have hlen_ge : (688 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
    repeat (revert h; refine bind_some_elim fun _ _ h => ?_)
    refine if_eq_some_elim h (fun _ h => ?_) (fun hb0 h => ?_); cases h
    . repeat (revert h; refine bind_some_elim fun _ _ h => ?_)
      refine if_eq_some_elim h (fun _ h => ?_) (fun hsc_f _ => ?_); (cases h); clear h; rename_i hsc_eq _
      rw [hsc_f] at hsc_eq; refine if_eq_some_elim hsc_eq (fun _ hsc_eq => ?_) (fun _ hsc_eq => ?_); cases hsc_eq
      (revert hsc_eq; refine bind_some_elim fun sc76 hsc76 hsc_eq => ?_); cases hsc_eq
      refine if_eq_some_elim hsc76 (fun _ hsc76 => ?_) (fun _ hsc76 => ?_); cases hsc76
      (revert hsc76; refine bind_some_elim fun sc75 hsc75 hsc76 => ?_); cases hsc76
      refine if_eq_some_elim hsc75 (fun _ hsc75 => ?_) (fun hs_sink_eq hsc75 => ?_); cases hsc75
      (revert hsc75; refine bind_some_elim fun cl74 hcl74 hsc75 => ?_); have hrest := Option.some.inj hsc75
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff, slt_eq_false_iff] at hrest
      have hcl1 : cl74 = (1 : W) := hrest.1; subst hcl1; have hprov := (capstone_c4b_net_prov_ok_iff _ _ _ _).mp hcl74
      have ht1 := hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have ht2 := ht1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hcl_lo := ht2.1; have hcl_hi := ht2.2.1
      refine (.intro hlen_ge (.intro _ (.intro _ (.intro _ (.intro (by assumption)
          (.intro (by assumption) (.intro (by assumption) (.intro (by simpa using hcl_lo)
          (.intro (by simpa using hcl_hi) ?_)))))))))
      intro hz; rw [beq_false_of_ne hz] at hs_sink_eq; have hss : _ = (16 : W) := (bne_eq_false_iff _ _).mp hs_sink_eq
      rw [hss] at hprov; have hmhlt3 := hprov.2.1
      have hmhne2 : Ne _ (2 : W) := fun heq => hprov.2.2.2.2.2.2.2.1 (.intro heq rfl); split at hmhlt3; rename_i hlt
      simp only [hlt, reduceIte] at hmhne2
      have hne2i : Ne _ ((2 : W).toInt) := fun h2 => hmhne2 (BitVec.eq_of_toInt_eq h2); change Ne _ (2 : Int) at hne2i
      omega; rename_i hlt; rw [not_eq_true_iff] at hlt; have hge := (slt_eq_false_iff _ _).mp hlt
      simp only [hlt, Bool.false_eq_true, reduceIte] at hmhne2
      have hne2i : Ne _ ((2 : W).toInt) := fun h2 => hmhne2 (BitVec.eq_of_toInt_eq h2); change Ne _ (2 : Int) at hne2i
      omega

/-- **C6b.1 (Export Admission Soundness)**:
whenever `capstone_export_admit tbl objs args = some (1, tbl')`, all guards hold:
`tbl.len >= 1024`, `args.len >= 688`, `os_net_zone_ok = some 1`, `capstone_export_tx_ok = some 1`
(forcing `1 <= chunk_len <= 1400` and `obj_cls < 2` for non-loopback), and `tbl'` is obtained
by clearing `flags` and `rights` to `0` and bumping `slot_epoch` (saturated at `2147483647`). -/
theorem capstone_c6b_export_admit_sound (tbl objs tbl' : Slice) (args : Slice)
    (h : capstone_export_admit tbl objs args = some ((1 : W), tbl')) :
    (1024 : Int) ≤ tbl.len.toInt ∧ (688 : Int) ≤ args.len.toInt ∧
    (∃ dom_untrusted cap_zones req_zone lo_dev : W,
      args.load (312 : W) 0 8 = some dom_untrusted ∧
      args.load (376 : W) 0 8 = some cap_zones ∧
      args.load (432 : W) 0 8 = some req_zone ∧
      args.load (456 : W) 0 8 = some lo_dev ∧
      os_net_zone_ok req_zone cap_zones dom_untrusted lo_dev = some (1 : W)) ∧
    capstone_export_tx_ok args = some (1 : W) ∧
    (∃ req_zone obj_cls chunk_len : W,
      args.load (432 : W) 0 8 = some req_zone ∧
      args.load (496 : W) 0 8 = some obj_cls ∧
      args.load (672 : W) 0 8 = some chunk_len ∧
      (1 : Int) ≤ chunk_len.toInt ∧ chunk_len.toInt ≤ 1400 ∧
      (req_zone ≠ (1 : W) → obj_cls.toInt < 2)) ∧
    (∃ handle se : W, ∃ tbl1 tbl2 : Slice,
      args.load (0 : W) 0 8 = some handle ∧
      let off := (handle &&& (4294967295 : W)) <<< 5
      tbl.load (off + (20 : W)) 0 4 = some se ∧
      tbl.store (off + (26 : W)) 0 2 (0 : W) = some tbl1 ∧
      tbl1.store (off + (16 : W)) 0 4 (0 : W) = some tbl2 ∧
      tbl2.store (off + (20 : W)) 0 4
        (if BitVec.slt se (2147483647 : W) then se + (1 : W) else (2147483647 : W)) = some tbl') := by
  unfold capstone_export_admit at h; dsimp only at h; refine if_eq_some_elim h (fun _ h => ?_) (fun hlen h => ?_)
  cases h
  . simp only [Bool.or_eq_false_iff, slt_eq_false_iff] at hlen
    revert h; refine bind_some_elim fun handle h_handle h => ?_
    (repeat (revert h; refine bind_some_elim fun _ _ h => ?_)); refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_)
    cases h
    . (iterate 4 revert h; refine bind_some_elim fun _ _ h => ?_)
      revert h; refine bind_some_elim fun dom_untrusted h_du h => ?_
      (iterate 7 revert h; refine bind_some_elim fun _ _ h => ?_)
      revert h; refine bind_some_elim fun req_zone h_rz h => ?_
      repeat (revert h; refine bind_some_elim fun _ _ h => ?_)
      refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h
      . (revert h; refine bind_some_elim fun _ _ h => ?_); refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_)
        cases h
        . revert h; refine bind_some_elim fun cap_zones h_cz h => ?_
          revert h; refine bind_some_elim fun lo_dev h_lo h => ?_
          revert h; refine bind_some_elim fun cl_z hcl_z h => ?_
          refine if_eq_some_elim h (fun _ h => ?_) (fun hz_ok h => ?_); cases h
          . have hz1 : cl_z = (1 : W) := (bne_eq_false_iff _ _).mp hz_ok; rw [hz1] at hcl_z
            refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h
            . revert h; refine bind_some_elim fun cl_tx hcl_tx h => ?_
              refine if_eq_some_elim h (fun _ h => ?_) (fun htx_ok h => ?_); cases h
              . have htx1 : cl_tx = (1 : W) := (bne_eq_false_iff _ _).mp htx_ok; rw [htx1] at hcl_tx
                refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h
                . refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h
                  . (revert h; refine bind_some_elim fun _ _ h => ?_);
                        (revert h; refine bind_some_elim fun se h_se h => ?_);
                        (repeat (revert h; refine bind_some_elim fun _ _ h => ?_)); refine if_eq_some_elim h
                        (fun _ h => ?_) (fun _ h => ?_); (cases h); (revert h; refine bind_some_elim fun _ _ h => ?_);
                        refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); (cases h);
                        (revert h; refine bind_some_elim fun tbl1 hst1 h => ?_);
                        (revert h; refine bind_some_elim fun tbl2 hst2 h => ?_);
                        (revert h; refine bind_some_elim fun tbl3 hst3 h => ?_); (cases h); have
                        htxg := export_tx_ok_guards args hcl_tx
                    exact (.intro hlen.1 (.intro hlen.2 (.intro (.intro dom_untrusted
                        (.intro cap_zones (.intro req_zone (.intro lo_dev (.intro h_du
                        (.intro h_cz (.intro h_rz (.intro h_lo hcl_z)))))))) (.intro hcl_tx
                        (.intro htxg.2 (.intro handle (.intro se (.intro tbl1 (.intro tbl2
                        (.intro h_handle (.intro h_se (.intro hst1 (.intro hst2 hst3)))))))))))))

/-- **C6b.2 (Export Denial Zero-Burn)**:
ANY denial `capstone_export_admit tbl objs args = some (0, tbl')` satisfies `tbl' = tbl`
(never burns the one-shot capability slot or mutates `tbl`). -/
theorem capstone_c6b_export_denial_no_burn (tbl objs tbl' : Slice) (args : Slice) (h : capstone_export_admit tbl objs
    args = some ((0 : W), tbl')) : tbl' = tbl := by
  unfold capstone_export_admit at h; dsimp only at h; refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_)
  cases h; rfl
  . (repeat (revert h; refine bind_some_elim fun _ _ h => ?_)); refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_)
    cases h; rfl
    . repeat (revert h; refine bind_some_elim fun _ _ h => ?_)
      refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h; rfl
      . (revert h; refine bind_some_elim fun _ _ h => ?_); refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_)
        cases h; rfl
        . repeat (revert h; refine bind_some_elim fun _ _ h => ?_)
          refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h; rfl
          . refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h; rfl
            . revert h; refine bind_some_elim fun _ _ h => ?_
              refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h; rfl
              . refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h; rfl
                . refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h; rfl
                  . repeat (revert h; refine bind_some_elim fun _ _ h => ?_)
                    refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h; rfl
                    . revert h; refine bind_some_elim fun _ _ h => ?_
                      refine if_eq_some_elim h (fun _ h => ?_) (fun _ h => ?_); cases h; rfl
                      . (repeat (revert h; refine bind_some_elim fun _ _ h => ?_)); cases h

/-- Concrete valid 1-slot `tbl` (slot 0: `oid=0, cep=1, rights=1, se=1, flags=3` active+oneshot). -/
def c6bGoodTbl : Slice :=
  mkWordSlice (1024 : W) (fun i =>
    match i with
    | 0 => (0 : W)                                       -- oid = 0
    | 1 => (1 : W)                                       -- cep = 1
    | 2 => (1 : W) ||| ((1 : W) <<< 32)                  -- rights = 1 (lo32), se = 1 (hi32)
    | 3 => (3 : W) <<< 16                                -- flags = 3 at byte 26 (offset +2 in word 3)
    | _ => (0 : W))

/-- Concrete valid 1-object `objs` (`oid=0` has `cur_ep = 1`). -/
def c6bGoodObjs : Slice :=
  mkWordSlice (16 : W) (fun i =>
    match i with
    | 0 => (1 : W)
    | _ => (0 : W))

/-- Concrete valid 86-word argument slice for `capstone_export_admit`
(`alien-pic = 6`, `10.42.0.1:4242` private zone `2`, `obj_cls = 1`, `chunk_len = 64`). -/
-- Word layout for `c6bGoodArgsWord` (86 words, 688 bytes; mutated by index in `c6bArgsWith` witnesses):
--  0: handle = 1<<<32 (slot=0, gen=1)   1: req_rights = 1                2: caller_dom = 6 (alien-pic)
--  3: caller_gen = 1                    4: bind_dom = 6                  5: bind_gen = 1
--  6: bind_a = 1                        7: bind_b = 1                    8: bind_c = 1
--  9: bind_meta_ep = 1                 10: bind_sink = 16 (net sink)    11: bind_ip_a = 10
-- 12: bind_port = 4242                 13: bind_e = 1                   14: req_a = 1
-- 15: req_b = 1                        16: req_c = 1                    17: req_meta_ep = 1
-- 18: req_sink = 16                    19: req_ip_a = 10                20: req_port_bind = 4242
-- 21: req_e = 1                        22: live_egress_ep = 1           23: cap_egress_ep = 1
-- 24: live_space_ep = 2 (even)         25: cap_space_ep = 2             26: now_ms = 1000
-- 27: expiry_ms = 5000                 28: bind_valid = 1               29: net cap_active = 1
-- 30: net anc_alive = 1                31: cap_boot = 1                 32: live_boot = 1
-- 33: cap_net_ep = 1                   34: live_net_ep = 1              35: cap_slot_ep = 1
-- 36: live_slot_ep = 1                 37: net_lease = 0 (no expiry)    38: quarantined = 0
-- 39: dom_untrusted = 0 (trusted)      40: dom_hwm = 1                  41: dom_fhwm = 0
-- 42: dom_sinks = 16                   43: cap_kind = 0                 44: cap_ops = 1
-- 45: cap_flags = 0                    46: cap_sinks = 16               47: cap_zones = 2 (private bit)
-- 48: cap_schemes = 8 (tcp)            49: cap_tls = 0                  50: cap_pmin = 4242
-- 51: cap_pmax = 4242                  52: req_op = 1                   53: req_scheme = 8
-- 54: req_zone = 2 (10.42.0.1)         55: host_match = 1               56: host_ip = 1
-- 57: lo_dev = 0                       58: conn_room = 1                59: cap_owner = 6 (alien-pic)
-- 60: cap_gen = 1                      61: req_port = 4242              62: obj_cls = 1
-- 63: obj_foreign = 0                  64: obj_sinks = 16               65: s_anc_alive = 1
-- 66: s_oneshot = 1                    67: s_slot_active = 1            68: s_slot_ep = 1
-- 69: s_live_slot_ep = 1               70: s_boot = 1                   71: s_live_boot = 1
-- 72: s_owner = 6                      73: s_gen = 1                    74: s_net_ep = 1
-- 75: s_live_net_ep = 1                76: s_ifc_ep = 1                 77: s_live_ifc_ep = 1
-- 78: s_ifc_up = 1                     79: s_conn_open = 1              80: s_lease = 0
-- 81: s_quarantined = 0                82: s_sink = 16                  83: bytes_sent = 0
-- 84: chunk_len = 64                   85: max_bytes = 1400             >=86: 0
def c6bGoodArgsWord (i : Nat) : W :=
  match Nat.blt i 46 with
  | true =>
    match Nat.blt i 20 with
    | true =>
      match Nat.blt i 10 with
      | true =>
        match Nat.blt i 3 with
        | true =>
          match Nat.blt i 1 with
          | true =>
            (1 : W) <<< 32
          | false =>
            match Nat.blt i 2 with
            | true =>
              (1 : W)
            | false =>
              (6 : W)
        | false =>
          match Nat.blt i 4 with
          | true =>
            (1 : W)
          | false =>
            match Nat.blt i 5 with
            | true =>
              (6 : W)
            | false =>
              (1 : W)
      | false =>
        match Nat.blt i 13 with
        | true =>
          match Nat.blt i 11 with
          | true =>
            (16 : W)
          | false =>
            match Nat.blt i 12 with
            | true =>
              (10 : W)
            | false =>
              (4242 : W)
        | false =>
          match Nat.blt i 18 with
          | true =>
            (1 : W)
          | false =>
            match Nat.blt i 19 with
            | true =>
              (16 : W)
            | false =>
              (10 : W)
    | false =>
      match Nat.blt i 37 with
      | true =>
        match Nat.blt i 26 with
        | true =>
          match Nat.blt i 21 with
          | true =>
            (4242 : W)
          | false =>
            match Nat.blt i 24 with
            | true =>
              (1 : W)
            | false =>
              (2 : W)
        | false =>
          match Nat.blt i 27 with
          | true =>
            (1000 : W)
          | false =>
            match Nat.blt i 28 with
            | true =>
              (5000 : W)
            | false =>
              (1 : W)
      | false =>
        match Nat.blt i 42 with
        | true =>
          match Nat.blt i 40 with
          | true =>
            (0 : W)
          | false =>
            match Nat.blt i 41 with
            | true =>
              (1 : W)
            | false =>
              (0 : W)
        | false =>
          match Nat.blt i 44 with
          | true =>
            match Nat.blt i 43 with
            | true =>
              (16 : W)
            | false =>
              (0 : W)
          | false =>
            match Nat.blt i 45 with
            | true =>
              (1 : W)
            | false =>
              (0 : W)
  | false =>
    match Nat.blt i 61 with
    | true =>
      match Nat.blt i 53 with
      | true =>
        match Nat.blt i 49 with
        | true =>
          match Nat.blt i 47 with
          | true =>
            (16 : W)
          | false =>
            match Nat.blt i 48 with
            | true =>
              (2 : W)
            | false =>
              (8 : W)
        | false =>
          match Nat.blt i 50 with
          | true =>
            (0 : W)
          | false =>
            match Nat.blt i 52 with
            | true =>
              (4242 : W)
            | false =>
              (1 : W)
      | false =>
        match Nat.blt i 57 with
        | true =>
          match Nat.blt i 54 with
          | true =>
            (8 : W)
          | false =>
            match Nat.blt i 55 with
            | true =>
              (2 : W)
            | false =>
              (1 : W)
        | false =>
          match Nat.blt i 59 with
          | true =>
            match Nat.blt i 58 with
            | true =>
              (0 : W)
            | false =>
              (1 : W)
          | false =>
            match Nat.blt i 60 with
            | true =>
              (6 : W)
            | false =>
              (1 : W)
    | false =>
      match Nat.blt i 73 with
      | true =>
        match Nat.blt i 64 with
        | true =>
          match Nat.blt i 62 with
          | true =>
            (4242 : W)
          | false =>
            match Nat.blt i 63 with
            | true =>
              (1 : W)
            | false =>
              (0 : W)
        | false =>
          match Nat.blt i 65 with
          | true =>
            (16 : W)
          | false =>
            match Nat.blt i 72 with
            | true =>
              (1 : W)
            | false =>
              (6 : W)
      | false =>
        match Nat.blt i 83 with
        | true =>
          match Nat.blt i 80 with
          | true =>
            (1 : W)
          | false =>
            match Nat.blt i 82 with
            | true =>
              (0 : W)
            | false =>
              (16 : W)
        | false =>
          match Nat.blt i 85 with
          | true =>
            match Nat.blt i 84 with
            | true =>
              (0 : W)
            | false =>
              (64 : W)
          | false =>
            match Nat.blt i 86 with
            | true =>
              (1400 : W)
            | false =>
              (0 : W)

/-- Byte-level reader for `c6bGoodArgsWord` (extensionally identical to `(mkWordSlice 688 c6bGoodArgsWord).mem`),
short-circuiting zero high bytes (`j % 8 >= 2`, except byte 4 = 1) during concrete witness evaluation. -/
def c6bGoodArgsByte (j : Nat) : BitVec 8 :=
  match j % 8 with
  | 0 => BitVec.ofNat 8 (c6bGoodArgsWord (j / 8)).toNat
  | 1 =>
    let w := j / 8
    match Nat.blt w 50 with
    | true =>
      match Nat.blt w 26 with
      | true => if w == 12 || w == 20 then (16 : BitVec 8) else (0 : BitVec 8)
      | false => if w == 26 then (3 : BitVec 8) else if w == 27 then (19 : BitVec 8) else (0 : BitVec 8)
    | false =>
      match Nat.blt w 61 with
      | true => if w == 50 || w == 51 then (16 : BitVec 8) else (0 : BitVec 8)
      | false => if w == 61 then (16 : BitVec 8) else if w == 85 then (5 : BitVec 8) else (0 : BitVec 8)
  | 4 => if j == 4 then (1 : BitVec 8) else (0 : BitVec 8)
  | _ => (0 : BitVec 8)

/-- Mutate a single word index of `c6bGoodArgsWord`. -/
def c6bArgsWith (idx : Nat) (val : W) : Slice :=
  { len := (688 : W)
    mem := fun j =>
      if j / 8 == idx then BitVec.ofNat 8 (val.toNat >>> (8 * (j % 8)))
      else c6bGoodArgsByte j }

/-- Mutate two word indices of `c6bGoodArgsWord`. -/
def c6bArgsWith2 (idx1 : Nat) (val1 : W) (idx2 : Nat) (val2 : W) : Slice :=
  { len := (688 : W)
    mem := fun j =>
      if j / 8 == idx1 then BitVec.ofNat 8 (val1.toNat >>> (8 * (j % 8)))
      else if j / 8 == idx2 then BitVec.ofNat 8 (val2.toNat >>> (8 * (j % 8)))
      else c6bGoodArgsByte j }

/-- Concrete post-burn `tbl'` obtained from `c6bGoodTbl` after burning slot 0
(`flags = 0`, `rights = 0`, `slot_epoch = 2`). -/
def c6bPostBurnTbl : Slice :=
  match c6bGoodTbl.store (26 : W) 0 2 (0 : W) with
  | some t1 =>
    match t1.store (16 : W) 0 4 (0 : W) with
    | some t2 =>
      match t2.store (20 : W) 0 4 (2 : W) with
      | some t3 => t3
      | none => c6bGoodTbl
    | none => c6bGoodTbl
  | none => c6bGoodTbl

/-- Concrete already-consumed `tbl` (slot 0 has `flags = 0`, `rights = 1`, `se = 1`). -/
def c6bConsumedTbl : Slice :=
  mkWordSlice (1024 : W) (fun i =>
    match i with
    | 0 => (0 : W)
    | 1 => (1 : W)
    | 2 => (1 : W) ||| ((1 : W) <<< 32)
    | 3 => (0 : W)
    | _ => (0 : W))

/-- **C6b.3 (Export Positive Witness)**: `alien-pic (6)` exporting to `10.42.0.1:4242` is admitted
and yields the exact post-burn `c6bPostBurnTbl` with `flags = 0`, `rights = 0`, and `slot_epoch = 2`. -/
theorem capstone_c6b_export_positive_witness : capstone_export_admit c6bGoodTbl c6bGoodObjs
    (mkWordSlice (688 : W) c6bGoodArgsWord) = some ((1 : W), c6bPostBurnTbl) /\ c6bPostBurnTbl.load (26 : W) 0 2 = some
    (0 : W) /\ c6bPostBurnTbl.load (16 : W) 0 4 = some (0 : W) /\ c6bPostBurnTbl.load (20 : W) 0 4 = some (2 : W) :=
  (.intro rfl (.intro rfl (.intro rfl rfl)))

/-- **C6b.3b (Export Replay Denied)**: a 2nd `capstone_export_admit` call against the exact
post-burn `c6bPostBurnTbl` is rejected (`some (0, c6bPostBurnTbl)`). -/
theorem capstone_c6b_export_replay_denied : capstone_export_admit c6bPostBurnTbl c6bGoodObjs
    (mkWordSlice (688 : W) c6bGoodArgsWord) = some ((0 : W), c6bPostBurnTbl) := Eq.refl _

/-- **C6b.4 (Export Rejects `obj_cls = 2`)**: secret-class object (`obj_cls = 2`) is rejected without burn. -/
theorem capstone_c6b_export_rejects_cls2 : capstone_export_admit c6bGoodTbl c6bGoodObjs (c6bArgsWith 62 (2 : W)) = some
    ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.5 (Export Rejects `chunk_len = 1401`)**: oversized chunk (`> 1400`) is rejected without burn. -/
theorem capstone_c6b_export_rejects_over_1400 : capstone_export_admit c6bGoodTbl c6bGoodObjs
    (c6bArgsWith 84 (1401 : W)) = some ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.6 (Export Rejects Wrong `cap_owner`)**: mismatched net-cap owner (`13 != 6`) is rejected without burn. -/
theorem capstone_c6b_export_rejects_bad_owner : capstone_export_admit c6bGoodTbl c6bGoodObjs (c6bArgsWith 59 (13 : W)) =
    some ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.7 (Export Rejects Wrong Port)**: mismatched port (`4243 != 4242`) is rejected without burn. -/
theorem capstone_c6b_export_rejects_bad_port : capstone_export_admit c6bGoodTbl c6bGoodObjs
    (c6bArgsWith 61 (4243 : W)) = some ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.8 (Export Rejects Stale Stream)**: stale stream `s_slot_ep` (`2 != 1`) is rejected without burn. -/
theorem capstone_c6b_export_rejects_stale_stream : capstone_export_admit c6bGoodTbl c6bGoodObjs
    (c6bArgsWith 68 (2 : W)) = some ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.9 (Export Rejects Untrusted Domain)**: `dom_untrusted = 1` is rejected without burn. -/
theorem capstone_c6b_export_rejects_untrusted : capstone_export_admit c6bGoodTbl c6bGoodObjs (c6bArgsWith 39 (1 : W)) =
    some ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.10 (Export Rejects Loopback Disabled)**: `req_zone = 1` with `lo_dev = 0` (even when
`cap_zones = 3` includes loopback) is rejected without burn. -/
theorem capstone_c6b_export_rejects_loopback_disabled : capstone_export_admit c6bGoodTbl c6bGoodObjs
    (c6bArgsWith2 47 (3 : W) 54 (1 : W)) = some ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.11 (Export Rejects Zone Mask Mismatch)**: `cap_zones = 4` (missing bit `2` for private zone)
is rejected without burn. -/
theorem capstone_c6b_export_rejects_zone_mask : capstone_export_admit c6bGoodTbl c6bGoodObjs (c6bArgsWith 47 (4 : W)) =
    some ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.12 (Export Rejects `obj_cls = 3`)**: top-secret object (`obj_cls = 3`) is rejected without burn. -/
theorem capstone_c6b_export_rejects_cls3 : capstone_export_admit c6bGoodTbl c6bGoodObjs (c6bArgsWith 62 (3 : W)) = some
    ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.13 (Export Rejects Budget Exhausted)**: `bytes_sent = 1400` (`max_bytes - bytes_sent < chunk_len`)
is rejected without burn. -/
theorem capstone_c6b_export_rejects_budget_exhausted : capstone_export_admit c6bGoodTbl c6bGoodObjs
    (c6bArgsWith 83 (1400 : W)) = some ((0 : W), c6bGoodTbl) := Eq.refl _

/-- **C6b.14 (Export Rejects Already-Consumed Slot)**: slot with `flags = 0` is rejected without mutation. -/
theorem capstone_c6b_export_rejects_consumed : capstone_export_admit c6bConsumedTbl c6bGoodObjs
    (mkWordSlice (688 : W) c6bGoodArgsWord) = some ((0 : W), c6bConsumedTbl) := Eq.refl _

/-! ## Section 6: C7 Universal Untrusted-Domain SSRF Impossibility -/

/-- Helper: `os_net_zone_ok z cap_zones 1 lo_dev = some 0` whenever `z ∈ {0, 1, 2}`. -/
private theorem net_zone_ok_untrusted_rejects_012 (z cap_zones lo_dev : W) (hz : z = (0 : W) \/ z = (1 : W) \/ z =
    (2 : W)) : os_net_zone_ok z cap_zones (1 : W) lo_dev = some (0 : W) := by
  rcases hz with rfl | rfl | rfl; (iterate 3 unfold os_net_zone_ok; simp)

/-- **C7 (Universal Untrusted-Domain SSRF Impossibility)**:
for EVERY RFC1918 (`10/8`, `172.16/12`, `192.168/16`), RFC6598 (`100.64/10`),
cloud-metadata (`169.254/16`), and loopback (`127/8`) IPv4 address `(a, b, c, d)`
and EVERY `cap_zones` and `lo_dev`, `os_net_zone_v4` classifies it into `{0, 1, 2}`
and `os_net_zone_ok` unconditionally returns `some 0` for `untrusted = 1`.
Note: mapping a caller-supplied IPv4 address to `req_zone` via `os_net_zone_v4` before
invoking `os_net_dial_allowed_core` or `capstone_export_admit` is a broker C-glue obligation. -/
theorem capstone_c7_untrusted_ssrf_impossible (a b c d cap_zones lo_dev : W) (hssrf : a = (10 : W) \/
    (a = (172 : W) /\ (16 : Int) <= b.toInt /\ b.toInt <= 31) \/ (a = (192 : W) /\ b = (168 : W)) \/
    (a = (100 : W) /\ (64 : Int) <= b.toInt /\ b.toInt <= 127) \/ (a = (169 : W) /\ b = (254 : W)) \/ a = (127 : W)) :
    Option.bind (os_net_zone_v4 a b c d) (fun z => os_net_zone_ok z cap_zones (1 : W) lo_dev) = some (0 : W) := by
  have hz : exists z, os_net_zone_v4 a b c d = some z /\ (z = (0 : W) \/ z = (1 : W) \/ z = (2 : W)) := by
    unfold os_net_zone_v4; split; exact (.intro (0 : W) (.intro rfl (Or.inl rfl)))
    . split; exact (.intro (0 : W) (.intro rfl (Or.inl rfl)))
      . rename_i hnot0; split; exact (.intro (1 : W) (.intro rfl (Or.inr (Or.inl rfl))))
        . rename_i hnot127; split; exact (.intro (2 : W) (.intro rfl (Or.inr (Or.inr rfl))))
          . rename_i hnot2; rw [not_eq_true_iff] at hnot0 hnot127 hnot2
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff,
                sle_eq_false_iff] at hnot0 hnot127 hnot2
            have h16 : (16 : W).toInt = 16 := Eq.refl _; have h31 : (31 : W).toInt = 31 := Eq.refl _
            have h64 : (64 : W).toInt = 64 := Eq.refl _; have h127 : (127 : W).toInt = 127 := Eq.refl _
            cases hnot2; rename_i hna10 xq29913; cases xq29913; rename_i hna100 xq29914; cases xq29914; rename_i hna172
                hna192
            rcases hssrf with rfl | ⟨rfl, hb16, hb31⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb64, hb127⟩ | ⟨rfl, rfl⟩ | rfl
            exact absurd rfl hna10; rcases hna172 with h | h | h; exact absurd rfl h; (iterate 2 omega)
            rcases hna192 with h | h; (iterate 2 exact absurd rfl h); rcases hna100 with h | h | h; exact absurd rfl h
            (iterate 2 omega)
            cases hnot0; rename_i _ xq29915; cases xq29915; rename_i _ xq29916; cases xq29916; rename_i _ xq29917; cases
                xq29917; rename_i h169 _
            rcases h169 with h | h; (iterate 2 exact absurd rfl h); exact absurd rfl hnot127
  (cases hz; rename_i z xq29918; cases xq29918; rename_i hz_eq hz_val); rw [hz_eq]
  exact net_zone_ok_untrusted_rejects_012 z cap_zones lo_dev hz_val

/-- **C7b (Dial Untrusted SSRF Rejection)**:
composing `capstone_c4b_dial_implies_zone_and_prov` and `net_zone_ok_untrusted_rejects_012`,
any dial request with `dom_untrusted = 1` (offset 120) and `req_zone ∈ {0, 1, 2}` (offset 248)
cannot be admitted by `os_net_dial_allowed_core`.
Note: mapping the destination IPv4 address to `req_zone` via `os_net_zone_v4` is a broker C-glue obligation. -/
theorem capstone_c7_dial_untrusted_rejects (args : Slice) (z : W) (hu : args.load (120 : W) 0 8 = some (1 : W))
    (hz : args.load (248 : W) 0 8 = some z) (hz012 : z = (0 : W) \/ z = (1 : W) \/ z = (2 : W)) : Ne
    (os_net_dial_allowed_core args) (some (1 : W)) := by
  intro h
  rcases (capstone_c4b_dial_implies_zone_and_prov args h).2 with
    ⟨du, _, _, _, cz, rz, ld, hdu, _, _, _, _, hrz, _, hzo, _⟩
  (rw [hu] at hdu; cases hdu); (rw [hz] at hrz; cases hrz); rw [net_zone_ok_untrusted_rejects_012 z cz ld hz012] at hzo
  cases hzo

/-- **C7c (Export Untrusted SSRF Rejection)**:
composing `capstone_c6b_export_admit_sound` and `net_zone_ok_untrusted_rejects_012`,
any export request with `dom_untrusted = 1` (offset 312) and `req_zone ∈ {0, 1, 2}` (offset 432)
cannot be admitted by `capstone_export_admit` for any `tbl`, `objs`, `tbl'`.
Note: mapping the destination IPv4 address to `req_zone` via `os_net_zone_v4` is a broker C-glue obligation. -/
theorem capstone_c7_export_untrusted_rejects (args : Slice) (z : W) (hu : args.load (312 : W) 0 8 = some (1 : W))
    (hz : args.load (432 : W) 0 8 = some z) (hz012 : z = (0 : W) \/ z = (1 : W) \/ z = (2 : W)) : forall
    (tbl objs tbl' : Slice), Ne (capstone_export_admit tbl objs args) (some ((1 : W), tbl')) := by
  intro tbl objs tbl' h
  rcases (capstone_c6b_export_admit_sound tbl objs tbl' args h).2.2.1 with
    ⟨du, cz, rz, ld, hdu, _, hrz, _, hzo⟩
  (rw [hu] at hdu; cases hdu); (rw [hz] at hrz; cases hrz); rw [net_zone_ok_untrusted_rejects_012 z cz ld hz012] at hzo
  cases hzo

/-! ## Section 11: Boot Stage-1 & IpcDesc32 Direct Extraction Proofs -/

/-- **BS1.1 (AOSC Validation Rejects Bad Magic)**:
if the 4-byte magic at offset 0 of `buf` is not `"AOSC"` (`1129533249`), `cap_aosc_valid` never returns `some 0`. -/
theorem cap_aosc_valid_bad_magic_fails (buf : Slice) (m : W) (hm : Slice.load buf 0#64 0 4 = some m)
    (hne : Ne m 1129533249#64) : Ne (cap_aosc_valid buf) (some 0#64) := by
  unfold cap_aosc_valid; cases hlen : BitVec.slt buf.len 128#64 with
  | true => simp
  | false =>
    cases hcrc : cap_crc32c buf 124#64 with
    | none => simp
    | some c =>
      cases hlc : Slice.load buf 124#64 0 4 with
      | none => simp
      | some c2 => by_cases hceq : c = c2; simp [hceq, hm, hne]; simp [hceq]

/-- **BS1.2 (AOSC Check Rejects Short Buffers)**:
any buffer shorter than 128 bytes is rejected by `cap_aosc_check` with `some (-1)`. -/
theorem cap_aosc_check_short_fails (buf : Slice) (hlen : BitVec.slt buf.len 128#64 = true) : cap_aosc_check buf = some
    (-1#64) := by unfold cap_aosc_check cap_aosc_valid; simp [hlen]

/-- **BS1.3 (AOSC Check Requires Valid & Bootable Active Slot)**:
if `cap_aosc_check buf` returns a non-negative slot `act`, then `cap_aosc_valid buf = some 0`. -/
theorem cap_aosc_check_requires_bootable (buf : Slice) (act : W) (hok : cap_aosc_check buf = some act)
    (hnn : (0 : Int) <= act.toInt) : cap_aosc_valid buf = some 0#64 := by
  unfold cap_aosc_check at hok; cases hv : cap_aosc_valid buf with
  | none => simp [hv] at hok
  | some v => by_cases hveq : v = 0#64; subst hveq; rfl; simp [hv, hveq] at hok; subst hok; exact absurd hnn (by decide)

/-- **BS1.4 (AOSSLOT1 Framing Bounds & Zero Trailing Region)**:
`cap_aosslot1_frame_check` rejects short headers (`len < 20`), wrong magic, non-zero `n3`, and overflow past `slot_cap`. -/
theorem cap_aosslot1_frame_check_bounds (hdr : Slice) (slot_cap off : W) (hok : cap_aosslot1_frame_check hdr slot_cap =
    some off) (hnn : (0 : Int) <= off.toInt) : BitVec.slt hdr.len 20#64 = false /\ BitVec.slt slot_cap 4096#64 =
    false /\ Slice.load hdr 0#64 0 8 = some 3554553195136241473#64 /\ Slice.load hdr 16#64 0 4 = some 0#64 /\ BitVec.slt
    slot_cap off = false := by
  unfold cap_aosslot1_frame_check at hok; cases hlen : BitVec.slt hdr.len 20#64 with
  | true => simp [hlen] at hok; subst hok; exact absurd hnn (by decide)
  | false =>
  cases hcap_lo : BitVec.slt slot_cap 4096#64 with
  | true => simp [hlen, hcap_lo] at hok; subst hok; exact absurd hnn (by decide)
  | false =>
  cases hcap_hi : BitVec.slt 4503599627370495#64 slot_cap with
  | true => simp [hlen, hcap_lo, hcap_hi] at hok; subst hok; exact absurd hnn (by decide)
  | false =>
  by_cases hcap_al : (slot_cap &&& 4095#64) = 0#64
  . simp [hlen, hcap_lo, hcap_hi, hcap_al] at hok; cases hmag : Slice.load hdr 0#64 0 8 with
    | none => simp [hmag] at hok
    | some mag =>
      by_cases hmeq : mag = 3554553195136241473#64
      . simp [hmag, hmeq] at hok; cases hn1 : Slice.load hdr 8#64 0 4 with
        | none => simp [hn1] at hok
        | some n1 =>
        cases hn2 : Slice.load hdr 12#64 0 4 with
        | none => simp [hn1, hn2] at hok
        | some n2 =>
        cases hn3 : Slice.load hdr 16#64 0 4 with
        | none => simp [hn1, hn2, hn3] at hok
        | some n3 =>
          simp [hn1, hn2, hn3] at hok; cases hn1b : BitVec.slt 65536#64 n1 with
          | true => simp [hn1b] at hok; subst hok; exact absurd hnn (by decide)
          | false =>
          cases hn2b : BitVec.slt 54481#64 n2 with
          | true => simp [hn1b, hn2b] at hok; subst hok; exact absurd hnn (by decide)
          | false =>
          by_cases hn3z : n3 = 0#64
          . simp [hn1b, hn2b, hn3z] at hok; cases hov1 : BitVec.slt slot_cap (20#64 + (n1 + n2)) with
            | true => simp [hov1] at hok; subst hok; exact absurd hnn (by decide)
            | false =>
            cases hov2 : BitVec.slt slot_cap (((20#64 + (n1 + n2)) + 511#64) &&& 18446744073709551104#64) with
            | true => simp [hov1, hov2] at hok; subst hok; exact absurd hnn (by decide)
            | false =>
              simp [hov1, hov2] at hok; subst hok
              exact ⟨rfl, rfl, by rw [hmeq], by rw [hn3z], hov1⟩
          simp [hn1b, hn2b, hn3z] at hok; subst hok; exact absurd hnn (by decide)
      simp [hmag, hmeq] at hok; subst hok; exact absurd hnn (by decide)
  simp [hlen, hcap_lo, hcap_hi, hcap_al] at hok; subst hok; exact absurd hnn (by decide)

/-- **BS1.5 (Root 3 Release Admission Soundness)**:
`cap_ba_release_admit args = some 1` forces `¬(args.len < 144)`, `¬(n_valid < thr)`, `¬(rel_svn < floor)`,
`rel_epoch = eff_epoch`, `rel_class = pinned_class`, and `rel_tier = pinned_tier`. -/
theorem cap_ba_release_admit_sound (args : Slice) (hok : cap_ba_release_admit args = some 1#64) : BitVec.slt args.len
    144#64 = false /\ exists n_valid thr rel_epoch eff_epoch rel_svn floor rel_class pin_class rel_tier pin_tier : W,
    Slice.load args 0#64 0 8 = some n_valid /\ Slice.load args 8#64 0 8 = some thr /\ Slice.load args 56#64 0 8 = some
    rel_epoch /\ Slice.load args 64#64 0 8 = some eff_epoch /\ Slice.load args 72#64 0 8 = some rel_svn /\ Slice.load
    args 80#64 0 8 = some floor /\ Slice.load args 96#64 0 8 = some rel_class /\ Slice.load args 104#64 0 8 = some
    pin_class /\ Slice.load args 112#64 0 8 = some rel_tier /\ Slice.load args 120#64 0 8 = some pin_tier /\ BitVec.slt
    n_valid thr = false /\ BitVec.slt rel_svn floor = false /\ rel_epoch = eff_epoch /\ rel_class = pin_class /\
    rel_tier = pin_tier := by
  unfold cap_ba_release_admit at hok; dsimp only at hok
  refine if_eq_some_elim hok (fun _ hok => ?_) (fun hlen hok => ?_); cases hok
  (revert hok; refine bind_some_elim fun n_valid h0 hok => ?_); revert hok; refine bind_some_elim fun thr h8 hok => ?_
  (iterate 5 revert hok; refine bind_some_elim fun _ _ hok => ?_)
  (revert hok; refine bind_some_elim fun rep h56 hok => ?_); revert hok; refine bind_some_elim fun eep h64 hok => ?_
  (revert hok; refine bind_some_elim fun rsvn h72 hok => ?_); revert hok; refine bind_some_elim fun flr h80 hok => ?_
  (revert hok; refine bind_some_elim fun _ _ hok => ?_); revert hok; refine bind_some_elim fun rcls h96 hok => ?_
  revert hok; refine bind_some_elim fun pcls h104 hok => ?_
  revert hok; refine bind_some_elim fun rtier h112 hok => ?_
  revert hok; refine bind_some_elim fun ptier h120 hok => ?_
  (iterate 2 revert hok; refine bind_some_elim fun _ _ hok => ?_)
  refine if_eq_some_elim hok (fun _ hok => ?_) (fun _ hok => ?_); cases hok
  refine if_eq_some_elim hok (fun _ hok => ?_) (fun hthr hok => ?_); cases hok
  (iterate 2 refine if_eq_some_elim hok (fun _ hok => ?_) (fun _ hok => ?_)); cases hok
  refine if_eq_some_elim hok (fun _ hok => ?_) (fun hcond _ => ?_); cases hok
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff] at hcond
  cases hcond; rename_i _ xq29919; cases xq29919; rename_i hep xq29920; cases xq29920; rename_i hsvn xq29921; cases
      xq29921; rename_i _ xq29922; cases xq29922; rename_i hcls xq29923; cases xq29923; rename_i htr _
  exact (.intro hlen (.intro n_valid (.intro thr (.intro rep (.intro eep (.intro rsvn
      (.intro flr (.intro rcls (.intro pcls (.intro rtier (.intro ptier (.intro h0
      (.intro h8 (.intro h56 (.intro h64 (.intro h72 (.intro h80 (.intro h96 (.intro h104
      (.intro h112 (.intro h120 (.intro hthr (.intro hsvn (.intro hep (.intro hcls htr)))))))))))))))))))))))))
  refine if_eq_some_elim hok (fun _ hok => ?_) (fun _ hok => ?_); (cases hok); refine if_eq_some_elim hok
      (fun _ hok => ?_) (fun hcond _ => ?_); (cases hok); simp only [Bool.or_eq_false_iff, bne_eq_false_iff] at hcond;
      cases hcond; rename_i _ xq29924; cases xq29924; rename_i hep xq29925; cases xq29925; rename_i hsvn xq29926; cases
      xq29926; rename_i _ xq29927; cases xq29927; rename_i hcls xq29928; cases xq29928; rename_i htr _
  exact (.intro hlen (.intro n_valid (.intro thr (.intro rep (.intro eep (.intro rsvn
      (.intro flr (.intro rcls (.intro pcls (.intro rtier (.intro ptier (.intro h0
      (.intro h8 (.intro h56 (.intro h64 (.intro h72 (.intro h80 (.intro h96 (.intro h104
      (.intro h112 (.intro h120 (.intro hthr (.intro hsvn (.intro hep (.intro hcls htr)))))))))))))))))))))))))
/-- **BS1.6 (Root 3 Release Admission Rejects Rollback)**:
if `rel_svn < floor`, `cap_ba_release_admit` never returns `some 1`. -/
theorem cap_ba_release_admit_rollback_reject (args : Slice) (rel_svn floor : W) (hs : Slice.load args 72#64 0 8 = some
    rel_svn) (hf : Slice.load args 80#64 0 8 = some floor) (hlt : BitVec.slt rel_svn floor = true) : Ne
    (cap_ba_release_admit args) (some 1#64) := by
  intro hok
  obtain ⟨_, _, _, _, _, rsvn, flr, _, _, _, _, _, _, _, _, h72, h80, _, _, _, _, _, hsvn, _, _, _⟩ :=
    cap_ba_release_admit_sound args hok
  (rw [hs] at h72; rw [hf] at h80; cases h72; cases h80); exact Bool.noConfusion (hsvn.symm.trans hlt)

/-- **BS1.7 (Root 11 Egress Admission Soundness)**:
`cap_egress_allowed args = some 1` forces `¬(args.len < 152)` and enforces both `cap_sinks` and `dom_sinks_ceil`
(`(cap_sinks &&& req_sink) = req_sink` and `(dom_sinks_ceil &&& req_sink) = req_sink`). -/
theorem cap_egress_allowed_sound (args : Slice) (hok : cap_egress_allowed args = some 1#64) : BitVec.slt args.len
    152#64 = false /\ exists cap_sinks dom_sinks_ceil req_sink : W, Slice.load args 96#64 0 8 = some cap_sinks /\
    Slice.load args 120#64 0 8 = some dom_sinks_ceil /\ Slice.load args 128#64 0 8 = some req_sink /\
    (cap_sinks &&& req_sink) = req_sink /\ (dom_sinks_ceil &&& req_sink) = req_sink := by
  unfold cap_egress_allowed at hok; dsimp only at hok; refine if_eq_some_elim hok (fun _ hok => ?_)
      (fun hlen hok => ?_); (cases hok); (iterate 12 revert hok; refine bind_some_elim fun _ _ hok => ?_);
      (revert hok; refine bind_some_elim fun cap_sinks h96 hok => ?_);
      (iterate 2 revert hok; refine bind_some_elim fun _ _ hok => ?_);
      (revert hok; refine bind_some_elim fun dom_ceil h120 hok => ?_);
      (revert hok; refine bind_some_elim fun req_sink h128 hok => ?_);
      (iterate 2 revert hok; refine bind_some_elim fun _ _ hok => ?_); refine if_eq_some_elim hok (fun _ hok => ?_)
      (fun _ hok => ?_); (cases hok); refine if_eq_some_elim hok (fun _ hok => ?_) (fun _ hok => ?_); (cases hok);
      refine if_eq_some_elim hok (fun _ hok => ?_) (fun _ hok => ?_); (cases hok); refine if_eq_some_elim hok
      (fun _ hok => ?_) (fun _ hok => ?_); (cases hok); refine if_eq_some_elim hok (fun _ hok => ?_) (fun _ hok => ?_);
      (cases hok); refine if_eq_some_elim hok (fun _ hok => ?_) (fun _ hok => ?_); (cases hok); refine if_eq_some_elim
      hok (fun _ hok => ?_) (fun hsink _ => ?_); (cases hok); simp only
      [Bool.or_eq_false_iff, bne_eq_false_iff] at hsink; exact (.intro hlen (.intro cap_sinks
      (.intro dom_ceil (.intro req_sink (.intro h96 (.intro h120 (.intro h128 (.intro hsink.1 hsink.2))))))))
/-- **IPC32.1 (Push32 Bounds Safety)**:
`ipc_ring_push32` rejects short ring (`< 528`) or descriptor (`< 32`) buffers without mutating `ring`. -/
theorem ipc_ring_push32_short_fails (ring desc_in : Slice) (hshort : BitVec.slt ring.len 528#64 = true \/ BitVec.slt
    desc_in.len 32#64 = true) : ipc_ring_push32 ring desc_in = some ((-1#64), ring) := by
  unfold ipc_ring_push32; rcases hshort with h | h <;> simp [h]

/-- **IPC32.2 (Take32 Empty Ring)**:
when `head = tail` and `mask = 15`, `ipc_take32` returns `-1` without mutating `ring` or `out`. -/
theorem ipc_take32_empty_returns_neg1 (ring out : Slice) (h : W) (hr : BitVec.slt ring.len 528#64 = false)
    (ho : BitVec.slt out.len 32#64 = false) (hh : Slice.load ring 0#64 0 4 = some h)
    (ht : Slice.load ring 4#64 0 4 = some h) (hm : Slice.load ring 8#64 0 4 = some 15#64) : ipc_take32 ring out = some
    ((-1#64), ring, out) := by
  unfold ipc_take32; simp [hr, ho, hh, ht, hm]; have hlf : loopFuel = (loopFuel - 1) + 1 := by decide
  rw [hlf, ipc_take32.loop_8]; simp [Flow.done]

/-- **IPC32.3 (Retire32 Bounds Safety)**:
`ipc_retire32` rejects short ring buffers (`< 528`) without mutating `ring`. -/
theorem ipc_retire32_short_fails (ring : Slice) (src_dom_id src_dom_gen : W) (hshort : BitVec.slt ring.len 528#64 =
    true) : ipc_retire32 ring src_dom_id src_dom_gen = some ((-1#64), ring) := by unfold ipc_retire32; simp [hshort]

/-! ## Section 7: Capstone V2.1 Bridge Proofs (`C8..C10` & `OBJ_KEYSTORE = 14`) -/

/-- `OBJ_KEYSTORE = 14` in `kcapstone.h`, disjoint from `0..13` and `OBJ_DOM(d) = 16 + d`. -/
def objKeystore : Nat := 14

/-- **C5.V21 (`OBJ_KEYSTORE = 14` ObjectTable Disjointness)**:
`OBJ_KEYSTORE = 14` is disjoint from all V1 non-domain object IDs `0..13` and from `OBJ_DOM(d) = 16 + d` for all `d`. -/
theorem capstone_c5_keystore_obj_disjoint : objKeystore = 14 /\ (forall oid, Membership.mem capstoneFixedObjIds oid ->
    (Ne oid objKeystore)) /\ (forall d : Nat, Ne objKeystore (objDom d)) := by
  refine (.intro rfl (.intro ?_ ?_)); intro oid hmem
  simp only [capstoneFixedObjIds, objConsole, objSpawn, objBlk, objNet, objIrqBlk, objIrqNet, objDma, objShared,
      objNetbroker, objConsent, objGpu, objInp, objFloor, objKeystore, List.mem_cons, List.not_mem_nil,
      or_false] at hmem |-
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro d; unfold objKeystore objDom; omega

/-- **C8.1 (`TPM2_Unseal` Requires Open PCR 12, Valid Policy Session & `TPM2_UNSEAL` Command)**:
over extracted `cap_aosk_fresh_admit`, `mode = 0` admission (`= some 1`) requires
`hw_frozen = 0`, `pcr12_closed = 0`, `policy_session_valid = 1`, and `cmd_code = 350` (`TPM2_UNSEAL`). -/
theorem capstone_c8_unseal_requires_pcr12_open_and_policy (args : Slice) (hmode : args.load (0 : W) 0 8 = some (0 : W))
    (h : cap_aosk_fresh_admit args = some (1 : W)) : (80 : Int) <= args.len.toInt /\ exists pcr12_closed policy_valid
    cmd_code hw_frozen : W, args.load (8 : W) 0 8 = some pcr12_closed /\ args.load (16 : W) 0 8 = some policy_valid /\
    args.load (24 : W) 0 8 = some cmd_code /\ args.load (72 : W) 0 8 = some hw_frozen /\ hw_frozen = (0 : W) /\
    pcr12_closed = (0 : W) /\ policy_valid = (1 : W) /\ cmd_code = (350 : W) := by
  unfold cap_aosk_fresh_admit at h; split at h; cases h
  . rename_i hlen; have hlen_ge : (80 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp
        ((not_eq_true_iff _).mp hlen); rw [hmode, Option.bind_some] at h;
        (repeat (revert h; refine bind_some_elim fun _ _ h => ?_)); simp only [beq_self_eq_true, reduceIte] at h;
        split at h; rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; cases hcond; rename_i hhw
        xq29954; cases xq29954; rename_i hpcr xq29955; cases xq29955; rename_i hpol hcmd
    exact (.intro hlen_ge (.intro _ (.intro _ (.intro _ (.intro _ (.intro (by assumption)
        (.intro (by assumption) (.intro (by assumption) (.intro (by assumption) (.intro hhw
        (.intro hpcr (.intro hpol hcmd))))))))))))
    cases h

/-- **C8.2 (Region-3 Mount Requires Exact `(gen, root)` Match & Verified Live Blocks)**:
over extracted `cap_aosk_fresh_admit`, `mode = 1` admission (`= some 1`) requires
`hw_frozen = 0`, `disk_gen = anchor_gen`, `root_match = 1`, and `blocks_all_valid = 1`. -/
theorem capstone_c8_mount_requires_exact_gen_root (args : Slice) (hmode : args.load (0 : W) 0 8 = some (1 : W))
    (h : cap_aosk_fresh_admit args = some (1 : W)) : (80 : Int) <= args.len.toInt /\ exists disk_gen anchor_gen
    root_match blocks_valid hw_frozen : W, args.load (32 : W) 0 8 = some disk_gen /\ args.load (40 : W) 0 8 = some
    anchor_gen /\ args.load (48 : W) 0 8 = some root_match /\ args.load (56 : W) 0 8 = some blocks_valid /\ args.load
    (72 : W) 0 8 = some hw_frozen /\ hw_frozen = (0 : W) /\ disk_gen = anchor_gen /\ root_match = (1 : W) /\
    blocks_valid = (1 : W) := by
  unfold cap_aosk_fresh_admit at h; split at h; cases h
  . rename_i hlen
    have hlen_ge : (80 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp ((not_eq_true_iff _).mp hlen)
    rw [hmode, Option.bind_some] at h; repeat (revert h; refine bind_some_elim fun _ _ h => ?_)
    have h10 : ((1 : W) == (0 : W)) = false := by decide
    simp only [h10, Bool.false_eq_true, reduceIte, beq_self_eq_true] at h; split at h; rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    cases hcond; rename_i hhw xq29956; cases xq29956; rename_i hgen xq29957; cases xq29957; rename_i hroot hblk
    exact (.intro hlen_ge (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
        (.intro (by assumption) (.intro (by assumption) (.intro (by assumption)
        (.intro (by assumption) (.intro (by assumption) (.intro hhw (.intro hgen (.intro hroot hblk))))))))))))))
    cases h

/-- **C8.3 (`BOOT-ERR-INDET` Latches Sticky `hw_frozen = true`)**:
over extracted `cap_aosk_fresh_admit`, `mode = 2` with `outcome_code = 2` (`BOOT-ERR-INDET`)
or `hw_frozen ≠ 0` always returns `some 1` (`hw_frozen_next = true`). -/
theorem capstone_c8_indet_latches_frozen (args : Slice) (hlen : BitVec.slt args.len (80 : W) = false)
    (p1 p2 p3 p4 p5 p6 p7 oc hw : W) (h0 : args.load (0 : W) 0 8 = some (2 : W)) (h1 : args.load (8 : W) 0 8 = some p1)
    (h2 : args.load (16 : W) 0 8 = some p2) (h3 : args.load (24 : W) 0 8 = some p3) (h4 : args.load (32 : W) 0 8 = some
    p4) (h5 : args.load (40 : W) 0 8 = some p5) (h6 : args.load (48 : W) 0 8 = some p6)
    (h7 : args.load (56 : W) 0 8 = some p7) (h8 : args.load (64 : W) 0 8 = some oc) (h9 : args.load (72 : W) 0 8 = some
    hw) (hindet : Ne hw (0 : W) \/ oc = (2 : W)) : cap_aosk_fresh_admit args = some (1 : W) := by
  unfold cap_aosk_fresh_admit
  simp only [hlen, Bool.false_eq_true, reduceIte, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Option.bind_some]
  (have h20 : ((2 : W) == (0 : W)) = false := by decide); have h21 : ((2 : W) == (1 : W)) = false := by decide
  simp only [h20, h21, Bool.false_eq_true, reduceIte, beq_self_eq_true]; rcases hindet with hne | rfl
  have hb : (hw != (0 : W)) = true := bne_iff_ne.mpr hne; rw [hb]; rfl; simp

/-- **C9 (`KeystoreCap` Root-21 Admission Refinement)**:
over extracted `cap_ks_op_admit`, admission (`= some 1`) implies `args.len >= 184`, `hw_frozen = 0`,
`ks_dead = 0`, `cap_live = 1`, `anc_alive = 1`, exact owner `(dom, gen)` and `slot_epoch` binding,
`1 <= op <= 13`, `cap_op_mask` bit `op` set, caller domain role split (`op <= 4 -> dom = 2`,
`4 < op -> dom = 3 ∧ store_match = 1`), and `op = 2 -> target_svn = admitted_svn`. -/
theorem capstone_c9_ks_op_admit_sound (args : Slice) (h : cap_ks_op_admit args = some (1 : W)) : (184 : Int) <=
    args.len.toInt /\ exists op caller_dom caller_gen cap_live anc_alive cap_owner_dom cap_owner_gen cap_slot_ep
    req_slot_ep cap_op_mask store_match target_svn admitted_svn hw_frozen ks_dead : W, args.load (0 : W) 0 8 = some
    op /\ args.load (8 : W) 0 8 = some caller_dom /\ args.load (16 : W) 0 8 = some caller_gen /\ args.load (24 : W) 0
    8 = some cap_live /\ args.load (32 : W) 0 8 = some anc_alive /\ args.load (40 : W) 0 8 = some cap_owner_dom /\
    args.load (48 : W) 0 8 = some cap_owner_gen /\ args.load (56 : W) 0 8 = some cap_slot_ep /\ args.load (64 : W) 0 8 =
    some req_slot_ep /\ args.load (72 : W) 0 8 = some cap_op_mask /\ args.load (104 : W) 0 8 = some store_match /\
    args.load (112 : W) 0 8 = some target_svn /\ args.load (120 : W) 0 8 = some admitted_svn /\ args.load (160 : W) 0
    8 = some hw_frozen /\ args.load (168 : W) 0 8 = some ks_dead /\ hw_frozen = (0 : W) /\ ks_dead = (0 : W) /\
    cap_live = (1 : W) /\ anc_alive = (1 : W) /\ cap_owner_dom = caller_dom /\ cap_owner_gen = caller_gen /\
    cap_slot_ep = req_slot_ep /\ (1 : Int) <= op.toInt /\ op.toInt <= 13 /\ Ne (cap_op_mask &&&
    ((1 : W) <<< (op.toNat % 64))) (0 : W) /\ (op.toInt <= 4 -> caller_dom = (2 : W)) /\
    (4 < op.toInt -> caller_dom = (3 : W) /\ store_match = (1 : W)) /\ (op = (2 : W) -> target_svn = admitted_svn) := by
  unfold cap_ks_op_admit at h; cases hlen : BitVec.slt args.len (184 : W)
  . rw [hlen] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hlen_ge : (184 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
    (revert h; refine bind_some_elim fun op hop h => ?_); revert h; refine bind_some_elim fun cdom hcdom h => ?_
    (revert h; refine bind_some_elim fun cgen hcgen h => ?_); revert h; refine bind_some_elim fun clive hclive h => ?_
    (revert h; refine bind_some_elim fun anc hanc h => ?_); revert h; refine bind_some_elim fun odom hodom h => ?_
    (revert h; refine bind_some_elim fun ogen hogen h => ?_); revert h; refine bind_some_elim fun cep hcep h => ?_
    (revert h; refine bind_some_elim fun rep hrep h => ?_); revert h; refine bind_some_elim fun cmask hcmask h => ?_
    (iterate 3 revert h; refine bind_some_elim fun _ _ h => ?_); revert h; refine bind_some_elim fun sm hsm h => ?_
    (revert h; refine bind_some_elim fun tsvn htsvn h => ?_); revert h; refine bind_some_elim fun asvn hasvn h => ?_
    (iterate 4 revert h; refine bind_some_elim fun _ _ h => ?_); revert h; refine bind_some_elim fun hwf hhwf h => ?_
    (revert h; refine bind_some_elim fun ksd hksd h => ?_); revert h; refine bind_some_elim fun _ _ h => ?_
    cases h1 : (hwf != (0 : W) || (ksd != (0 : W) || (clive != (1 : W) || anc != (1 : W))))
    . rw [h1] at h; simp only [Bool.false_eq_true, reduceIte] at h
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff] at h1
      cases h1; rename_i hhw xq29982; cases xq29982; rename_i hdead xq29983; cases xq29983; rename_i hlive hanc_ok
      cases h2 : (odom != cdom || (ogen != cgen || cep != rep))
      . rw [h2] at h; simp only [Bool.false_eq_true, reduceIte] at h
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff] at h2
        cases h2; rename_i hdom xq29986; cases xq29986; rename_i hgen hep
        cases h3 : (BitVec.slt op (1 : W) || BitVec.slt (13 : W) op)
        . rw [h3] at h; simp only [Bool.false_eq_true, reduceIte] at h
          simp only [Bool.or_eq_false_iff, slt_eq_false_iff] at h3; cases h3; rename_i hop1 hop13
          cases h4 : ((cmask &&& ((1 : W) <<< (op.toNat % 64))) == (0 : W))
          . rw [h4] at h; simp only [Bool.false_eq_true, reduceIte] at h
            have hmask : Ne (cmask &&& ((1 : W) <<< (op.toNat % 64))) (0 : W) := (beq_eq_false_iff _ _).mp h4
            cases h5 : BitVec.sle op (4 : W)
            . rw [h5] at h; simp only [Bool.false_eq_true, reduceIte] at h
              have hop_gt4 : (4 : Int) < op.toInt := by have := (sle_eq_false_iff op (4 : W)).mp h5; exact this
              cases h6 : (cdom != (3 : W) || sm != (1 : W))
              . simp only [Bool.or_eq_false_iff, bne_eq_false_iff] at h6; cases h6; rename_i hcd3 hsm1
                refine ⟨hlen_ge, op, cdom, cgen, clive, anc, odom, ogen, cep, rep, cmask, sm, tsvn, asvn, hwf, ksd,
                  hop, hcdom, hcgen, hclive, hanc, hodom, hogen, hcep, hrep, hcmask, hsm, htsvn, hasvn, hhwf, hksd,
                  hhw, hdead, hlive, hanc_ok, hdom, hgen, hep, hop1, hop13, hmask, ?_, ?_, ?_⟩
                intro hle4; omega; intro _; exact (.intro hcd3 hsm1)
                intro hop2; subst hop2; exact absurd hop_gt4 (by decide)
              rw [h6] at h; simp only [reduceIte] at h; cases h
            . rw [h5] at h; simp only [reduceIte] at h
              have hop_le4 : op.toInt <= (4 : Int) := by
                have h4val : (4 : W).toInt = 4 := rfl; rw [<- h4val]
                exact (BitVec.sle_iff_toInt_le (x := op) (y := (4 : W))).mp h5
              cases h6 : (cdom != (2 : W))
              . rw [h6] at h; simp only [Bool.false_eq_true, reduceIte] at h
                have hcd2 : cdom = (2 : W) := (bne_eq_false_iff _ _).mp h6
                have hsvn : op = (2 : W) -> tsvn = asvn := by
                  intro hop2; subst hop2; simp only [beq_self_eq_true, reduceIte] at h
                  cases h7 : (tsvn != asvn || (BitVec.slt asvn _ || BitVec.slt (16 : W) (asvn - _)))
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff] at h7; exact h7.1
                  rw [h7] at h; simp only [reduceIte] at h; cases h
                refine ⟨hlen_ge, op, cdom, cgen, clive, anc, odom, ogen, cep, rep, cmask, sm, tsvn, asvn, hwf, ksd,
                  hop, hcdom, hcgen, hclive, hanc, hodom, hogen, hcep, hrep, hcmask, hsm, htsvn, hasvn, hhwf, hksd,
                  hhw, hdead, hlive, hanc_ok, hdom, hgen, hep, hop1, hop13, hmask, ?_, ?_, hsvn⟩
                intro _; exact hcd2; intro hgt4; omega
              rw [h6] at h; simp only [reduceIte] at h; cases h
          rw [h4] at h; simp only [reduceIte] at h; cases h
        rw [h3] at h; simp only [reduceIte] at h; cases h
      rw [h2] at h; simp only [reduceIte] at h; cases h
    rw [h1] at h; simp only [reduceIte] at h; cases h
  rw [hlen] at h; simp only [reduceIte] at h; cases h

/-- Helper for C10a: if `cap_hybrid_sig_count.loop_10` terminates with `Flow.next (i', prev', nv')`
starting from `0 <= i <= n <= 16`, then EVERY processed entry `j in [i, n)` has strictly increasing
`key_id` (`prev < kid_j` and `∀ j < k < n, kid_j < kid_k`, forbidding duplicate `key_id`s), and the
increment `nv' - nv` is bounded by `n - i`. -/
private theorem hybrid_sig_loop_sorted : forall (fuel : Nat) (args : Slice) (fok n thr i prev nv i' prev' nv' : W),
    (0 : Int) <= i.toInt -> i.toInt <= n.toInt -> n.toInt <= 16 -> (0 : Int) <= nv.toInt -> nv.toInt <= i.toInt ->
    cap_hybrid_sig_count.loop_10 fuel args fok n thr i prev nv = some (Flow.next (i', prev', nv')) ->
    (forall (j : Nat), i.toNat <= j -> j < n.toNat -> exists kid : W, args.load ((24 : W) +
    (BitVec.ofNat 64 j * (40 : W))) 0 8 = some kid /\ prev.toInt < kid.toInt /\ (forall (k : Nat), j < k -> k <
    n.toNat -> exists kid2 : W, args.load ((24 : W) + (BitVec.ofNat 64 k * (40 : W))) 0 8 = some kid2 /\ kid.toInt <
    kid2.toInt)) /\ nv'.toInt - nv.toInt <= n.toInt - i.toInt := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro args fok n thr i prev nv i' prev' nv' hi0 hin hn16 hnv0 hnvi h
    have hi_nat : (i.toNat : Int) = i.toInt := by have hc := BitVec.toInt_eq_toNat_cond i; split at hc <;> omega
    have hn_nat : (n.toNat : Int) = n.toInt := by have hc := BitVec.toInt_eq_toNat_cond n; split at hc <;> omega
    have hnv_nat : (nv.toNat : Int) = nv.toInt := by have hc := BitVec.toInt_eq_toNat_cond nv; split at hc <;> omega
    unfold cap_hybrid_sig_count.loop_10 at h; cases hlt : BitVec.slt i n
    rw [hlt] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hge : n.toInt <= i.toInt := (slt_eq_false_iff i n).mp hlt; cases h
    refine (.intro (fun j hj1 hj2 => by omega) (by omega)); rw [hlt] at h; simp only [reduceIte] at h
    have hlt_int : i.toInt < n.toInt := (BitVec.slt_iff_toInt_lt (x := i) (y := n)).mp hlt
    (revert h; refine bind_some_elim fun kid hkid h => ?_); revert h; refine bind_some_elim fun ik _ h => ?_
    (revert h; refine bind_some_elim fun ir _ h => ?_); revert h; refine bind_some_elim fun ed _ h => ?_
    (revert h; refine bind_some_elim fun pq _ h => ?_); cases hle : BitVec.sle kid prev
    rw [hle] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hgt : prev.toInt < kid.toInt := (sle_eq_false_iff kid prev).mp hle
    have hi1_toNat : (i + (1 : W)).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add]; have h1 : (1 : W).toNat = 1 := rfl; rw [h1]; omega
    have hi1_toInt : (i + (1 : W)).toInt = i.toInt + 1 := by
      have hc := BitVec.toInt_eq_toNat_cond (i + (1 : W)); split at hc <;> omega
    (have hi_ofNat : BitVec.ofNat 64 i.toNat = i := by simp); cases hkr : (ik == (1 : W) && ir == (1 : W))
    rw [hkr] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have xq29987 := ih args fok n thr (i + (1 : W)) kid nv i' prev' nv' (by omega) (by omega) hn16 hnv0 (by omega) h;
        cases xq29987; rename_i hsub hcnt
    refine (.intro (fun j hj1 hj2 => ?_) (by omega)); by_cases hjeq : j = i.toNat; subst hjeq
    refine (.intro kid (.intro (by rw [hi_ofNat]; exact hkid) (.intro hgt (fun k hk1 hk2 => ?_))))
    have xq29988 := hsub k (by omega) hk2; cases xq29988; rename_i kid2 xq29989; cases xq29989; rename_i hkid2 xq29990;
        cases xq29990; rename_i hlt2 _
    exact (.intro kid2 (.intro hkid2 hlt2))
    have xq29991 := hsub j (by omega) hj2; cases xq29991; rename_i kidj xq29992; cases xq29992; rename_i hkidj xq29993;
        cases xq29993; rename_i hltj hrest
    exact (.intro kidj (.intro hkidj (.intro (by omega) hrest))); rw [hkr] at h; simp only [reduceIte] at h
    (cases hok : (ed != (1 : W) || pq != (1 : W))); rw [hok] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hnv1_toNat : (nv + (1 : W)).toNat = nv.toNat + 1 := by
      rw [BitVec.toNat_add]; have h1 : (1 : W).toNat = 1 := rfl; rw [h1]; omega
    have hnv1_toInt : (nv + (1 : W)).toInt = nv.toInt + 1 := by
      have hc := BitVec.toInt_eq_toNat_cond (nv + (1 : W)); split at hc <;> omega
    have xq29994 := ih args fok n thr (i + (1 : W)) kid (nv + (1 : W)) i' prev' nv' (by omega) (by omega) hn16
        (by omega) (by omega) h; cases xq29994; rename_i hsub hcnt
    refine (.intro (fun j hj1 hj2 => ?_) (by omega)); by_cases hjeq : j = i.toNat; subst hjeq
    refine (.intro kid (.intro (by rw [hi_ofNat]; exact hkid) (.intro hgt (fun k hk1 hk2 => ?_))))
    have xq29995 := hsub k (by omega) hk2; cases xq29995; rename_i kid2 xq29996; cases xq29996; rename_i hkid2 xq29997;
        cases xq29997; rename_i hlt2 _
    exact (.intro kid2 (.intro hkid2 hlt2))
    have xq29998 := hsub j (by omega) hj2; cases xq29998; rename_i kidj xq29999; cases xq29999; rename_i hkidj xq30000;
        cases xq30000; rename_i hltj hrest
    exact (.intro kidj (.intro hkidj (.intro (by omega) hrest))); rw [hok] at h; simp only [reduceIte] at h; cases h
    rw [hle] at h; simp only [reduceIte] at h; cases h

/-- **C10a (`cap_hybrid_sig_count` Fail-Closed Framing, Threshold & Strict Key-ID Ordering, `CAPSTONE_PQ_STAGE1=1`)**:
over extracted `cap_hybrid_sig_count`, admission (`= some 1`) requires `frame_ok = 1`,
`0 <= n_entries <= 16`, `1 <= thr_release <= 8`, `thr_release <= n_valid <= n_entries`, and
strict pairwise ordering (`-1 < kid_j < kid_k` for all `0 <= j < k < n_entries`, proving duplicate
`key_id`s can never be counted twice). -/
theorem capstone_c10a_hybrid_sig_frame_check (args : Slice) (h : cap_hybrid_sig_count args = some (1 : W)) :
    (24 : Int) <= args.len.toInt /\ exists fok n thr i' prev' nv' : W, args.load (0 : W) 0 8 = some fok /\ args.load
    (8 : W) 0 8 = some n /\ args.load (16 : W) 0 8 = some thr /\ fok = (1 : W) /\ (0 : Int) <= n.toInt /\ n.toInt <=
    16 /\ (1 : Int) <= thr.toInt /\ thr.toInt <= 8 /\ cap_hybrid_sig_count.loop_10 loopFuel args fok n thr (0 : W)
    (-1 : W) (0 : W) = some (Flow.next (i', prev', nv')) /\ thr.toInt <= nv'.toInt /\ nv'.toInt <= n.toInt /\
    (forall (j : Nat), j < n.toNat -> exists kid : W, args.load ((24 : W) + (BitVec.ofNat 64 j * (40 : W))) 0 8 = some
    kid /\ (-1 : Int) < kid.toInt /\ (forall (k : Nat), j < k -> k < n.toNat -> exists kid2 : W, args.load
    ((24 : W) + (BitVec.ofNat 64 k * (40 : W))) 0 8 = some kid2 /\ kid.toInt < kid2.toInt)) := by
  unfold cap_hybrid_sig_count at h; cases hlen : BitVec.slt args.len (24 : W)
  rw [hlen] at h; simp only [Bool.false_eq_true, reduceIte] at h
  have hlen_ge : (24 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  (revert h; refine bind_some_elim fun fok hfok h => ?_); revert h; refine bind_some_elim fun n hn h => ?_
  revert h; refine bind_some_elim fun thr hthr h => ?_
  cases h1 : (fok != (1 : W) || (BitVec.slt n (0 : W) || (BitVec.slt (16 : W) n || (BitVec.slt thr (1 : W) || BitVec.slt
      (8 : W) thr))))
  rw [h1] at h; simp only [Bool.false_eq_true, reduceIte] at h
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff, slt_eq_false_iff] at h1
  cases h1; rename_i hf1 xq30001; cases xq30001; rename_i hn0 xq30002; cases xq30002; rename_i hn16 xq30003; cases
      xq30003; rename_i ht1 ht8
  cases h2 : BitVec.slt args.len ((24 : W) + (n * (40 : W)))
  rw [h2] at h; simp only [Bool.false_eq_true, reduceIte] at h
  cases hloop : cap_hybrid_sig_count.loop_10 loopFuel args fok n thr (0 : W) (-1 : W) (0 : W) with
  | none => rw [hloop] at h; cases h
  | some fl =>
    rw [hloop] at h; cases fl with
    | ret r =>
      dsimp only [Flow.done] at h; cases h
      have : forall fuel args fok n thr i prev nv, Ne (cap_hybrid_sig_count.loop_10 fuel args fok n thr i prev nv)
          (some (Flow.ret (1 : W))) := by
        intro fuel; induction fuel with
        | zero => intro _ _ _ _ _ _ _ hr; cases hr
        | succ f ih =>
          intro a fo nn th ii pp vv hr; unfold cap_hybrid_sig_count.loop_10 at hr; cases hlt : BitVec.slt ii nn
          rw [hlt] at hr; simp only [Bool.false_eq_true, reduceIte] at hr; cases hr
          rw [hlt] at hr; simp only [reduceIte] at hr; (iterate 5 revert hr; refine bind_some_elim fun _ _ hr => ?_)
          split at hr; (cases hr); (iterate 2 split at hr); (cases hr); (iterate 2 exact ih _ _ _ _ _ _ _ hr)
      exact absurd hloop (this _ _ _ _ _ _ _ _)
    | next st =>
      (cases st; rename_i i' xq30004; cases xq30004; rename_i prev' nv'); dsimp only [Flow.done] at h
      (cases hthr_ok : BitVec.sle thr nv'); rw [hthr_ok] at h; simp only [Bool.false_eq_true, reduceIte] at h; cases h
      have hnv : thr.toInt <= nv'.toInt := (BitVec.sle_iff_toInt_le (x := thr) (y := nv')).mp hthr_ok
      have xq30005 := hybrid_sig_loop_sorted loopFuel args fok n thr (0 : W) (-1 : W) (0 : W) i' prev' nv' (by decide)
          hn0 hn16 (by decide) (by decide) hloop; cases xq30005; rename_i hord hcnt
      have h0i : (0 : W).toInt = 0 := rfl; have hm1 : (-1 : W).toInt = (-1 : Int) := rfl; rw [h0i] at hcnt
      refine (.intro hlen_ge (.intro fok (.intro n (.intro thr (.intro i' (.intro prev'
          (.intro nv' (.intro hfok (.intro hn (.intro hthr (.intro hf1 (.intro hn0 (.intro hn16
          (.intro ht1 (.intro ht8 (.intro hloop (.intro hnv (.intro (by omega) ?_))))))))))))))))))
      intro j hj
      have xq30006 := hord j (Nat.zero_le _) hj; cases xq30006; rename_i kid xq30007; cases xq30007; rename_i hkid
          xq30008; cases xq30008; rename_i hlt hpair
      rw [hm1] at hlt; exact (.intro kid (.intro hkid (.intro hlt hpair)))
  (rw [h2] at h; simp only [reduceIte] at h; cases h); rw [h1] at h; simp only [reduceIte] at h; cases h
  rw [hlen] at h; simp only [reduceIte] at h; cases h

/-- Helper for C10b: if `cap_classical_sig_count.loop_10` terminates with `Flow.next (i', prev', nv')`
starting from `0 <= i <= n <= 16`, then EVERY processed entry `j in [i, n)` has strictly increasing
`key_id` (`prev < kid_j` and `∀ j < k < n, kid_j < kid_k`), and `nv' - nv <= n - i`. -/
private theorem classical_sig_loop_sorted : forall (fuel : Nat) (args : Slice) (fok n thr i prev nv i' prev' nv' : W),
    (0 : Int) <= i.toInt -> i.toInt <= n.toInt -> n.toInt <= 16 -> (0 : Int) <= nv.toInt -> nv.toInt <= i.toInt ->
    cap_classical_sig_count.loop_10 fuel args fok n thr i prev nv = some (Flow.next (i', prev', nv')) ->
    (forall (j : Nat), i.toNat <= j -> j < n.toNat -> exists kid : W, args.load ((24 : W) +
    (BitVec.ofNat 64 j * (40 : W))) 0 8 = some kid /\ prev.toInt < kid.toInt /\ (forall (k : Nat), j < k -> k <
    n.toNat -> exists kid2 : W, args.load ((24 : W) + (BitVec.ofNat 64 k * (40 : W))) 0 8 = some kid2 /\ kid.toInt <
    kid2.toInt)) /\ nv'.toInt - nv.toInt <= n.toInt - i.toInt := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro args fok n thr i prev nv i' prev' nv' hi0 hin hn16 hnv0 hnvi h
    have hi_nat : (i.toNat : Int) = i.toInt := by have hc := BitVec.toInt_eq_toNat_cond i; split at hc <;> omega
    have hn_nat : (n.toNat : Int) = n.toInt := by have hc := BitVec.toInt_eq_toNat_cond n; split at hc <;> omega
    have hnv_nat : (nv.toNat : Int) = nv.toInt := by have hc := BitVec.toInt_eq_toNat_cond nv; split at hc <;> omega
    unfold cap_classical_sig_count.loop_10 at h; cases hlt : BitVec.slt i n
    rw [hlt] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hge : n.toInt <= i.toInt := (slt_eq_false_iff i n).mp hlt; cases h
    refine (.intro (fun j hj1 hj2 => by omega) (by omega)); rw [hlt] at h; simp only [reduceIte] at h
    have hlt_int : i.toInt < n.toInt := (BitVec.slt_iff_toInt_lt (x := i) (y := n)).mp hlt
    (revert h; refine bind_some_elim fun kid hkid h => ?_); revert h; refine bind_some_elim fun ik _ h => ?_
    (revert h; refine bind_some_elim fun ir _ h => ?_); revert h; refine bind_some_elim fun ed _ h => ?_
    (cases hle : BitVec.sle kid prev); rw [hle] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hgt : prev.toInt < kid.toInt := (sle_eq_false_iff kid prev).mp hle
    have hi1_toNat : (i + (1 : W)).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add]; have h1 : (1 : W).toNat = 1 := rfl; rw [h1]; omega
    have hi1_toInt : (i + (1 : W)).toInt = i.toInt + 1 := by
      have hc := BitVec.toInt_eq_toNat_cond (i + (1 : W)); split at hc <;> omega
    (have hi_ofNat : BitVec.ofNat 64 i.toNat = i := by simp); cases hkr : (ik == (1 : W) && ir == (1 : W))
    rw [hkr] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have xq30009 := ih args fok n thr (i + (1 : W)) kid nv i' prev' nv' (by omega) (by omega) hn16 hnv0 (by omega) h;
        cases xq30009; rename_i hsub hcnt
    refine (.intro (fun j hj1 hj2 => ?_) (by omega)); by_cases hjeq : j = i.toNat; subst hjeq
    refine (.intro kid (.intro (by rw [hi_ofNat]; exact hkid) (.intro hgt (fun k hk1 hk2 => ?_))))
    have xq30010 := hsub k (by omega) hk2; cases xq30010; rename_i kid2 xq30011; cases xq30011; rename_i hkid2 xq30012;
        cases xq30012; rename_i hlt2 _
    exact (.intro kid2 (.intro hkid2 hlt2))
    have xq30013 := hsub j (by omega) hj2; cases xq30013; rename_i kidj xq30014; cases xq30014; rename_i hkidj xq30015;
        cases xq30015; rename_i hltj hrest
    exact (.intro kidj (.intro hkidj (.intro (by omega) hrest))); rw [hkr] at h; simp only [reduceIte] at h
    (cases hok : (ed != (1 : W))); rw [hok] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hnv1_toNat : (nv + (1 : W)).toNat = nv.toNat + 1 := by
      rw [BitVec.toNat_add]; have h1 : (1 : W).toNat = 1 := rfl; rw [h1]; omega
    have hnv1_toInt : (nv + (1 : W)).toInt = nv.toInt + 1 := by
      have hc := BitVec.toInt_eq_toNat_cond (nv + (1 : W)); split at hc <;> omega
    have xq30016 := ih args fok n thr (i + (1 : W)) kid (nv + (1 : W)) i' prev' nv' (by omega) (by omega) hn16
        (by omega) (by omega) h; cases xq30016; rename_i hsub hcnt
    refine (.intro (fun j hj1 hj2 => ?_) (by omega)); by_cases hjeq : j = i.toNat; subst hjeq
    refine (.intro kid (.intro (by rw [hi_ofNat]; exact hkid) (.intro hgt (fun k hk1 hk2 => ?_))))
    have xq30017 := hsub k (by omega) hk2; cases xq30017; rename_i kid2 xq30018; cases xq30018; rename_i hkid2 xq30019;
        cases xq30019; rename_i hlt2 _
    exact (.intro kid2 (.intro hkid2 hlt2))
    have xq30020 := hsub j (by omega) hj2; cases xq30020; rename_i kidj xq30021; cases xq30021; rename_i hkidj xq30022;
        cases xq30022; rename_i hltj hrest
    exact (.intro kidj (.intro hkidj (.intro (by omega) hrest))); rw [hok] at h; simp only [reduceIte] at h; cases h
    rw [hle] at h; simp only [reduceIte] at h; cases h

/-- **C10b (`cap_classical_sig_count` Fail-Closed Framing, Threshold & Strict Key-ID Ordering, `CAPSTONE_PQ_STAGE1=0`)**:
over extracted `cap_classical_sig_count`, admission (`= some 1`) requires `frame_ok = 1`,
`0 <= n_entries <= 16`, `1 <= thr_release <= 8`, `thr_release <= n_valid <= n_entries`, and
strict pairwise ordering (`-1 < kid_j < kid_k` for all `0 <= j < k < n_entries`). -/
theorem capstone_c10b_classical_sig_frame_check (args : Slice) (h : cap_classical_sig_count args = some (1 : W)) :
    (24 : Int) <= args.len.toInt /\ exists fok n thr i' prev' nv' : W, args.load (0 : W) 0 8 = some fok /\ args.load
    (8 : W) 0 8 = some n /\ args.load (16 : W) 0 8 = some thr /\ fok = (1 : W) /\ (0 : Int) <= n.toInt /\ n.toInt <=
    16 /\ (1 : Int) <= thr.toInt /\ thr.toInt <= 8 /\ cap_classical_sig_count.loop_10 loopFuel args fok n thr (0 : W)
    (-1 : W) (0 : W) = some (Flow.next (i', prev', nv')) /\ thr.toInt <= nv'.toInt /\ nv'.toInt <= n.toInt /\
    (forall (j : Nat), j < n.toNat -> exists kid : W, args.load ((24 : W) + (BitVec.ofNat 64 j * (40 : W))) 0 8 = some
    kid /\ (-1 : Int) < kid.toInt /\ (forall (k : Nat), j < k -> k < n.toNat -> exists kid2 : W, args.load
    ((24 : W) + (BitVec.ofNat 64 k * (40 : W))) 0 8 = some kid2 /\ kid.toInt < kid2.toInt)) := by
  unfold cap_classical_sig_count at h; cases hlen : BitVec.slt args.len (24 : W)
  rw [hlen] at h; simp only [Bool.false_eq_true, reduceIte] at h
  have hlen_ge : (24 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  (revert h; refine bind_some_elim fun fok hfok h => ?_); revert h; refine bind_some_elim fun n hn h => ?_
  revert h; refine bind_some_elim fun thr hthr h => ?_
  cases h1 : (fok != (1 : W) || (BitVec.slt n (0 : W) || (BitVec.slt (16 : W) n || (BitVec.slt thr (1 : W) || BitVec.slt
      (8 : W) thr))))
  rw [h1] at h; simp only [Bool.false_eq_true, reduceIte] at h
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff, slt_eq_false_iff] at h1
  cases h1; rename_i hf1 xq30023; cases xq30023; rename_i hn0 xq30024; cases xq30024; rename_i hn16 xq30025; cases
      xq30025; rename_i ht1 ht8
  cases h2 : BitVec.slt args.len ((24 : W) + (n * (40 : W)))
  rw [h2] at h; simp only [Bool.false_eq_true, reduceIte] at h
  cases hloop : cap_classical_sig_count.loop_10 loopFuel args fok n thr (0 : W) (-1 : W) (0 : W) with
  | none => rw [hloop] at h; cases h
  | some fl =>
    rw [hloop] at h; cases fl with
    | ret r =>
      dsimp only [Flow.done] at h; cases h
      have : forall fuel args fok n thr i prev nv, Ne (cap_classical_sig_count.loop_10 fuel args fok n thr i prev nv)
          (some (Flow.ret (1 : W))) := by
        intro fuel; induction fuel with
        | zero => intro _ _ _ _ _ _ _ hr; cases hr
        | succ f ih =>
          intro a fo nn th ii pp vv hr; unfold cap_classical_sig_count.loop_10 at hr; cases hlt : BitVec.slt ii nn
          rw [hlt] at hr; simp only [Bool.false_eq_true, reduceIte] at hr; cases hr
          rw [hlt] at hr; simp only [reduceIte] at hr; (iterate 4 revert hr; refine bind_some_elim fun _ _ hr => ?_)
          split at hr; (cases hr); (iterate 2 split at hr); (cases hr); (iterate 2 exact ih _ _ _ _ _ _ _ hr)
      exact absurd hloop (this _ _ _ _ _ _ _ _)
    | next st =>
      (cases st; rename_i i' xq30026; cases xq30026; rename_i prev' nv'); dsimp only [Flow.done] at h
      (cases hthr_ok : BitVec.sle thr nv'); rw [hthr_ok] at h; simp only [Bool.false_eq_true, reduceIte] at h; cases h
      have hnv : thr.toInt <= nv'.toInt := (BitVec.sle_iff_toInt_le (x := thr) (y := nv')).mp hthr_ok
      have xq30027 := classical_sig_loop_sorted loopFuel args fok n thr (0 : W) (-1 : W) (0 : W) i' prev' nv'
          (by decide) hn0 hn16 (by decide) (by decide) hloop; cases xq30027; rename_i hord hcnt
      have h0i : (0 : W).toInt = 0 := rfl; have hm1 : (-1 : W).toInt = (-1 : Int) := rfl; rw [h0i] at hcnt
      refine (.intro hlen_ge (.intro fok (.intro n (.intro thr (.intro i' (.intro prev'
          (.intro nv' (.intro hfok (.intro hn (.intro hthr (.intro hf1 (.intro hn0 (.intro hn16
          (.intro ht1 (.intro ht8 (.intro hloop (.intro hnv (.intro (by omega) ?_))))))))))))))))))
      intro j hj
      have xq30028 := hord j (Nat.zero_le _) hj; cases xq30028; rename_i kid xq30029; cases xq30029; rename_i hkid
          xq30030; cases xq30030; rename_i hlt hpair
      rw [hm1] at hlt; exact (.intro kid (.intro hkid (.intro hlt hpair)))
  (rw [h2] at h; simp only [reduceIte] at h; cases h); rw [h1] at h; simp only [reduceIte] at h; cases h
  rw [hlen] at h; simp only [reduceIte] at h; cases h

/-! ## Section 11: CAPSTONE-A64-V1 Class (c) AArch64 Platform Leaf Refinement Proofs -/

private theorem ult_eq_false_iff (a b : W) : BitVec.ult a b = false <-> b.toNat <= a.toNat := by
  rw [BitVec.ult_eq_decide]; by_cases h : a.toNat < b.toNat; simp [h]; simp [h]; omega

private theorem ule_eq_false_iff (a b : W) : BitVec.ule a b = false <-> b.toNat < a.toNat := by
  rw [BitVec.ule_eq_decide]; by_cases h : a.toNat <= b.toNat; simp [h]; simp [h]; omega

/-- Inner overlap loop helper: if `elf_hdr_check_a64.loop_43` exits with `Flow.next _` starting
from `0 <= j <= i <= 16`, then for every `k` in `[j, i)` that is a non-zero-`memsz` `PT_LOAD`,
the page-rounded span `[lo, hi)` is disjoint from `[jlo, jhi)`. -/
private theorem elf_a64_inner_loop_disjoint :
    ∀ (fuel : Nat) (img : Slice)
      (n entry phoff phnum eok i poff ptype pflags foff vaddr filesz memsz lo endv hi j j' : W),
      (0 : Int) ≤ j.toInt → j.toInt ≤ i.toInt → i.toInt ≤ 16 →
      elf_hdr_check_a64.loop_43 fuel img n entry phoff phnum eok i poff ptype pflags foff vaddr filesz memsz lo endv hi j =
        some (Flow.next j') →
      ∀ (k : Nat), j.toNat ≤ k → k < i.toNat →
        ∃ jtype jvaddr jmemsz : W,
          img.load (phoff + BitVec.ofNat 64 k * (56 : W)) 0 4 = some jtype ∧
          img.load ((phoff + BitVec.ofNat 64 k * (56 : W)) + (16 : W)) 0 8 = some jvaddr ∧
          img.load ((phoff + BitVec.ofNat 64 k * (56 : W)) + (40 : W)) 0 8 = some jmemsz ∧
          ((jtype = (1 : W) ∧ jmemsz ≠ (0 : W)) →
            let jlo := jvaddr &&& (-4096 : W)
            let jhi := ((jvaddr + jmemsz) + (4095 : W)) &&& (-4096 : W)
            jhi.toNat ≤ lo.toNat ∨ hi.toNat ≤ jlo.toNat) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro img n entry phoff phnum eok i poff ptype pflags foff vaddr filesz memsz lo endv hi j j' hj0 hji hi16 h;
        (have hj_nat : (j.toNat : Int) = j.toInt := by have hc := BitVec.toInt_eq_toNat_cond j; split at hc <;> omega);
        (have hi_nat : (i.toNat : Int) = i.toInt := by have hc := BitVec.toInt_eq_toNat_cond i; split at hc <;> omega);
        unfold elf_hdr_check_a64.loop_43 at h; (cases hlt : BitVec.slt j i); rw [hlt] at h; simp only
        [Bool.false_eq_true, reduceIte] at h; have hge : i.toInt <= j.toInt := (slt_eq_false_iff j i).mp hlt; intro k
        hk1 hk2; omega; rw [hlt] at h; simp only [reduceIte] at h; have hlt_int : j.toInt <
        i.toInt := (BitVec.slt_iff_toInt_lt (x := j) (y := i)).mp hlt;
        (revert h; refine bind_some_elim fun jtype hjtype h => ?_);
        (revert h; refine bind_some_elim fun jvaddr hjvaddr h => ?_);
        (revert h; refine bind_some_elim fun jmemsz hjmemsz h => ?_); have hj1_toNat : (j + (1 : W)).toNat = j.toNat +
        1 := by
      rw [BitVec.toNat_add]; have h1 : (1 : W).toNat = 1 := rfl; rw [h1]; omega
    have hj1_toInt : (j + (1 : W)).toInt = j.toInt + 1 := by
      have hc := BitVec.toInt_eq_toNat_cond (j + (1 : W)); split at hc <;> omega
    (have hj_ofNat : BitVec.ofNat 64 j.toNat = j := by simp); cases hcond : ((jtype == (1 : W)) && (jmemsz != (0 : W)))
    rw [hcond] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hsub := ih img n entry phoff phnum eok i poff ptype pflags foff vaddr filesz memsz lo endv hi (j + (1 : W)) j'
        (by omega) (by omega) hi16 h
    intro k hk1 hk2; by_cases hkeq : k = j.toNat; subst hkeq; refine (.intro jtype (.intro jvaddr
        (.intro jmemsz (.intro ?_ (.intro ?_ (.intro ?_ ?_)))))); rw [hj_ofNat]; exact hjtype; rw [hj_ofNat]; exact
        hjvaddr; rw [hj_ofNat]; exact hjmemsz; (intro xq30031; cases xq30031; rename_i ht1 hms); subst ht1; simp only
        [beq_self_eq_true, Bool.true_and] at hcond; exact absurd ((bne_eq_false_iff _ _).mp hcond) hms; exact hsub k
        (by omega) hk2; rw [hcond] at h; simp only [reduceIte] at h
    cases hov : (BitVec.ult lo (((jvaddr + jmemsz) + (4095 : W)) &&& (-4096 : W)) && BitVec.ult (jvaddr &&& (-4096 : W))
        hi)
    rw [hov] at h; simp only [Bool.false_eq_true, reduceIte] at h
    have hsub := ih img n entry phoff phnum eok i poff ptype pflags foff vaddr filesz memsz lo endv hi (j + (1 : W)) j'
        (by omega) (by omega) hi16 h
    intro k hk1 hk2; by_cases hkeq : k = j.toNat; subst hkeq; refine (.intro jtype (.intro jvaddr
        (.intro jmemsz (.intro ?_ (.intro ?_ (.intro ?_ ?_)))))); rw [hj_ofNat]; exact hjtype; rw [hj_ofNat]; exact
        hjvaddr; rw [hj_ofNat]; exact hjmemsz; intro _; rw [Bool.and_eq_false_iff] at hov; rcases hov with h1 | h2;
        exact Or.inl ((ult_eq_false_iff _ _).mp h1); exact Or.inr ((ult_eq_false_iff _ _).mp h2); exact hsub k
        (by omega) hk2; rw [hov] at h; simp only [reduceIte] at h; cases h

/-- Outer phdr loop helper: `elf_hdr_check_a64.loop_25` never returns a positive `Flow.ret`. -/
private theorem elf_a64_outer_loop_no_pos_ret : forall (fuel : Nat) (img : Slice) (n entry phoff phnum eok i r : W),
    elf_hdr_check_a64.loop_25 fuel img n entry phoff phnum eok i = some (Flow.ret r) -> r.toInt < 0 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro img n entry phoff phnum eok i r h; unfold elf_hdr_check_a64.loop_25 at h; cases hlt : BitVec.slt i phnum
    (rw [hlt] at h; simp only [Bool.false_eq_true, reduceIte] at h; cases h); rw [hlt] at h; simp only [reduceIte] at h
    (revert h; refine bind_some_elim fun ptype _ h => ?_); revert h; refine bind_some_elim fun pflags _ h => ?_
    (revert h; refine bind_some_elim fun foff _ h => ?_); revert h; refine bind_some_elim fun vaddr _ h => ?_
    (revert h; refine bind_some_elim fun filesz _ h => ?_); revert h; refine bind_some_elim fun memsz _ h => ?_
    (iterate 2 split at h); (cases h; decide); split at h; (cases h; decide); split at h; (cases h; decide); split at h
    (cases h; decide); (iterate 2 split at h); cases h; decide
    cases hnest : elf_hdr_check_a64.loop_43 loopFuel img n entry phoff phnum eok i (phoff + i * (56 : W)) ptype pflags
        foff vaddr filesz memsz (vaddr &&& (-4096 : W)) (vaddr + memsz) (((vaddr + memsz) + (4095 : W)) &&& (-4096 : W))
        (0 : W) with
    | none => rw [hnest] at h; cases h
    | some fl =>
      rw [hnest] at h; cases fl with
      | ret r' =>
        dsimp only [Flow.nest] at h; cases h
        have hinner : forall fl' a b c d e g k l m o p q s t u v w x rr, elf_hdr_check_a64.loop_43 fl' a b c d e g k l m
            o p q s t u v w x = some (Flow.ret rr) -> rr.toInt < 0 := by
          intro fl'; induction fl' with
          | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr; cases hr
          | succ ff ihf =>
            intro a b c d e g k l m o p q s t u v w x rr hr; unfold elf_hdr_check_a64.loop_43 at hr; dsimp only at hr
            (cases hlt' : BitVec.slt x k); rw [hlt'] at hr; simp only [Bool.false_eq_true, reduceIte] at hr; cases hr
            rw [hlt'] at hr; simp only [reduceIte] at hr; (iterate 3 revert hr; refine bind_some_elim fun _ _ hr => ?_)
            cases hc1 : (_ == (1 : W) && (_ != (0 : W)))
            rw [hc1] at hr; simp only [Bool.false_eq_true, reduceIte] at hr
            exact ihf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr; rw [hc1] at hr; simp only [reduceIte] at hr; split at hr
            (cases hr; decide); exact ihf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
        exact hinner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnest
      | next _ => dsimp only [Flow.nest] at h; split at h; (iterate 2 exact ih _ _ _ _ _ _ _ _ h)
    (iterate 2 exact ih _ _ _ _ _ _ _ _ h)

/-- Outer phdr loop invariant: if `elf_hdr_check_a64.loop_25` completes with `Flow.next (eok', i')`
starting from `0 <= i <= phnum <= 16`, then:
1. Every `PT_LOAD` entry `m` in `[i, phnum)` obeys strict W^X, `filesz <= memsz`, file bounds,
   page congruence, checked non-wrapping `[0x00400000, 0x00500000)` rounded bounds for ALL
   `memsz != 0` (including `memsz >= 2^63`), and pairwise disjointness from all earlier
   non-zero-`memsz` `PT_LOAD` entries `k < m`.
2. If `eok' != eok`, then there exists a `PT_LOAD` entry `m` in `[i, phnum)` with `PF_X`,
   strict W^X, non-zero `memsz` and `filesz`, file-backed `entry` in `[vaddr, vaddr + filesz)`,
   and page-rounded bounds inside `[0x00400000, 0x00500000)`. -/
private theorem elf_a64_outer_loop_sound :
    ∀ (fuel : Nat) (img : Slice) (n entry phoff phnum eok i eok' i' : W),
      (0 : Int) ≤ i.toInt → i.toInt ≤ phnum.toInt → phnum.toInt ≤ 16 →
      elf_hdr_check_a64.loop_25 fuel img n entry phoff phnum eok i = some (Flow.next (eok', i')) →
      (∀ (m : Nat), i.toNat ≤ m → m < phnum.toNat →
        ∃ ptype pflags foff vaddr filesz memsz : W,
          img.load (phoff + BitVec.ofNat 64 m * (56 : W)) 0 4 = some ptype ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (4 : W)) 0 4 = some pflags ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (8 : W)) 0 8 = some foff ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (16 : W)) 0 8 = some vaddr ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (32 : W)) 0 8 = some filesz ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (40 : W)) 0 8 = some memsz ∧
          (ptype = (1 : W) →
            (pflags &&& (3 : W)) ≠ (3 : W) ∧
            filesz.toNat ≤ memsz.toNat ∧
            foff.toNat ≤ n.toNat ∧
            filesz.toNat ≤ (n - foff).toNat ∧
            (foff &&& (4095 : W)) = (vaddr &&& (4095 : W)) ∧
            (memsz ≠ (0 : W) →
              let lo := vaddr &&& (-4096 : W)
              let endv := vaddr + memsz
              let hi := (endv + (4095 : W)) &&& (-4096 : W)
              vaddr.toNat ≤ endv.toNat ∧
              endv.toNat ≤ hi.toNat ∧
              lo.toNat < hi.toNat ∧
              (4194304 : Nat) ≤ lo.toNat ∧
              hi.toNat ≤ (5242880 : Nat) ∧
              ∀ (k : Nat), k < m →
                ∃ jtype jvaddr jmemsz : W,
                  img.load (phoff + BitVec.ofNat 64 k * (56 : W)) 0 4 = some jtype ∧
                  img.load ((phoff + BitVec.ofNat 64 k * (56 : W)) + (16 : W)) 0 8 = some jvaddr ∧
                  img.load ((phoff + BitVec.ofNat 64 k * (56 : W)) + (40 : W)) 0 8 = some jmemsz ∧
                  ((jtype = (1 : W) ∧ jmemsz ≠ (0 : W)) →
                    let jlo := jvaddr &&& (-4096 : W)
                    let jhi := ((jvaddr + jmemsz) + (4095 : W)) &&& (-4096 : W)
                    jhi.toNat ≤ lo.toNat ∨ hi.toNat ≤ jlo.toNat)))) ∧
      (eok' ≠ eok →
        ∃ (m : Nat) (ptype pflags foff vaddr filesz memsz : W),
          i.toNat ≤ m ∧ m < phnum.toNat ∧
          img.load (phoff + BitVec.ofNat 64 m * (56 : W)) 0 4 = some ptype ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (4 : W)) 0 4 = some pflags ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (8 : W)) 0 8 = some foff ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (16 : W)) 0 8 = some vaddr ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (32 : W)) 0 8 = some filesz ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (40 : W)) 0 8 = some memsz ∧
          ptype = (1 : W) ∧
          (pflags &&& (1 : W)) ≠ (0 : W) ∧
          (pflags &&& (3 : W)) ≠ (3 : W) ∧
          memsz ≠ (0 : W) ∧
          filesz ≠ (0 : W) ∧
          filesz.toNat ≤ memsz.toNat ∧
          vaddr.toNat ≤ entry.toNat ∧
          entry.toNat < (vaddr + filesz).toNat ∧
          (4194304 : Nat) ≤ (vaddr &&& (-4096 : W)).toNat ∧
          (((vaddr + memsz) + (4095 : W)) &&& (-4096 : W)).toNat ≤ (5242880 : Nat)) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro img n entry phoff phnum eok i eok' i' hi0 hip hph16 h
    have hi_nat : (i.toNat : Int) = i.toInt := by have hc := BitVec.toInt_eq_toNat_cond i; split at hc <;> omega
    have hph_nat : (phnum.toNat : Int) = phnum.toInt := by
      have hc := BitVec.toInt_eq_toNat_cond phnum; split at hc <;> omega
    unfold elf_hdr_check_a64.loop_25 at h; cases hlt : BitVec.slt i phnum
    rw [hlt] at h; simp only [Bool.false_eq_true, reduceIte] at h; cases h
    have hge : phnum.toInt <= i.toInt := (slt_eq_false_iff i phnum).mp hlt
    exact (.intro (fun m hm1 hm2 => by omega) (fun hne => absurd rfl hne))
    . rw [hlt] at h; simp only [reduceIte] at h
      have hlt_int : i.toInt < phnum.toInt := (BitVec.slt_iff_toInt_lt (x := i) (y := phnum)).mp hlt
      revert h; refine bind_some_elim fun ptype hptype h => ?_
      revert h; refine bind_some_elim fun pflags hpflags h => ?_
      (revert h; refine bind_some_elim fun foff hfoff h => ?_); revert h; refine bind_some_elim fun vaddr hvaddr h => ?_
      revert h; refine bind_some_elim fun filesz hfilesz h => ?_
      revert h; refine bind_some_elim fun memsz hmemsz h => ?_
      have hi1_toNat : (i + (1 : W)).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add]; have h1 : (1 : W).toNat = 1 := rfl; rw [h1]; omega
      have hi1_toInt : (i + (1 : W)).toInt = i.toInt + 1 := by
        have hc := BitVec.toInt_eq_toNat_cond (i + (1 : W)); split at hc <;> omega
      (have hi_ofNat : BitVec.ofNat 64 i.toNat = i := by simp); cases hpt : (ptype == (1 : W))
      rw [hpt] at h; simp only [Bool.false_eq_true, reduceIte] at h
      have xq31972 := ih img n entry phoff phnum eok (i + (1 : W)) eok' i' (by omega) (by omega) hph16 h; cases xq31972;
          rename_i hsub hesub
      refine (.intro ?_ (fun hne => ?_)); intro m hm1 hm2; by_cases hmeq : m = i.toNat; subst hmeq
      refine (.intro ptype (.intro pflags (.intro foff (.intro vaddr (.intro filesz
          (.intro memsz (.intro (by rw [hi_ofNat]; exact hptype) (.intro (by rw [hi_ofNat]; exact hpflags)
          (.intro (by rw [hi_ofNat]; exact hfoff) (.intro (by rw [hi_ofNat]; exact hvaddr)
          (.intro (by rw [hi_ofNat]; exact hfilesz) (.intro (by rw [hi_ofNat]; exact hmemsz) ?_))))))))))))
      intro h1; subst h1; simp at hpt; exact hsub m (by omega) hm2
      have xq31973 := hesub hne; cases xq31973; rename_i m xq31974; cases xq31974; rename_i pt xq31975; cases xq31975;
          rename_i pf xq31976; cases xq31976; rename_i fo xq31977; cases xq31977; rename_i va xq31978; cases xq31978;
          rename_i fs xq31979; cases xq31979; rename_i ms xq31980; cases xq31980; rename_i hm1 xq31981; cases xq31981;
          rename_i hm2 rest
      exact (.intro m (.intro pt (.intro pf (.intro fo (.intro va (.intro fs (.intro ms
          (.intro (by omega) (.intro hm2 rest)))))))))
      . rw [hpt] at h; simp only [reduceIte] at h; have hpt_eq : ptype = (1 : W) := beq_iff_eq.mp hpt
        cases hwx : ((pflags &&& (3 : W)) == (3 : W))
        . rw [hwx] at h; simp only [Bool.false_eq_true, reduceIte] at h
          have hwx_ne : Ne (pflags &&& (3 : W)) (3 : W) := (beq_eq_false_iff _ _).mp hwx
          cases hfm : BitVec.ult memsz filesz
          . rw [hfm] at h; simp only [Bool.false_eq_true, reduceIte] at h
            have hfm_le : filesz.toNat <= memsz.toNat := (ult_eq_false_iff _ _).mp hfm
            cases hfb : (BitVec.ult n foff || BitVec.ult (n - foff) filesz)
            . rw [hfb] at h; simp only [Bool.false_eq_true, reduceIte] at h; rw [Bool.or_eq_false_iff] at hfb
              have hfoff_le : foff.toNat <= n.toNat := (ult_eq_false_iff _ _).mp hfb.1
              have hfsz_le : filesz.toNat <= (n - foff).toNat := (ult_eq_false_iff _ _).mp hfb.2
              cases hpg : ((foff &&& (4095 : W)) != (vaddr &&& (4095 : W)))
              . rw [hpg] at h; simp only [Bool.false_eq_true, reduceIte] at h
                have hpg_eq : (foff &&& (4095 : W)) = (vaddr &&& (4095 : W)) := (bne_eq_false_iff _ _).mp hpg
                (cases hms : (memsz != (0 : W))); rw [hms] at h; simp only [Bool.false_eq_true, reduceIte] at h
                have hms_eq : memsz = (0 : W) := (bne_eq_false_iff _ _).mp hms
                have xq33842 := ih img n entry phoff phnum eok (i + (1 : W)) eok' i' (by omega) (by omega) hph16 h;
                    cases xq33842; rename_i hsub hesub
                refine (.intro ?_ (fun hne => ?_)); intro m hm1 hm2; by_cases hmeq : m = i.toNat; subst hmeq
                refine (.intro ptype (.intro pflags (.intro foff (.intro vaddr (.intro filesz
                    (.intro memsz (.intro (by rw [hi_ofNat]; exact hptype) (.intro (by rw [hi_ofNat]; exact hpflags)
                    (.intro (by rw [hi_ofNat]; exact hfoff) (.intro (by rw [hi_ofNat]; exact hvaddr)
                    (.intro (by rw [hi_ofNat]; exact hfilesz) (.intro (by rw [hi_ofNat]; exact hmemsz) ?_))))))))))))
                intro _
                exact (.intro hwx_ne (.intro hfm_le (.intro hfoff_le
                    (.intro hfsz_le (.intro hpg_eq (fun hne0 => absurd hms_eq hne0))))))
                exact hsub m (by omega) hm2
                have xq33843 := hesub hne; cases xq33843; rename_i m xq33844; cases xq33844; rename_i pt xq33845; cases
                    xq33845; rename_i pf xq33846; cases xq33846; rename_i fo xq33847; cases xq33847; rename_i va
                    xq33848; cases xq33848; rename_i fs xq33849; cases xq33849; rename_i ms xq33850; cases xq33850;
                    rename_i hm1 xq33851; cases xq33851; rename_i hm2 rest
                exact (.intro m (.intro pt (.intro pf (.intro fo (.intro va (.intro fs
                    (.intro ms (.intro (by omega) (.intro hm2 rest)))))))))
                . rw [hms] at h; simp only [reduceIte] at h; have hms_ne : Ne memsz (0 : W) := bne_iff_ne.mp hms
                  cases hspan : (BitVec.ult (vaddr + memsz) vaddr || (BitVec.ult (((vaddr + memsz) + (4095 : W)) &&&
                      (-4096 : W)) (vaddr + memsz) || (BitVec.ule (((vaddr + memsz) + (4095 : W)) &&& (-4096 : W))
                      (vaddr &&& (-4096 : W)) || (BitVec.ult (vaddr &&& (-4096 : W)) (4194304 : W) || BitVec.ult
                      (5242880 : W) (((vaddr + memsz) + (4095 : W)) &&& (-4096 : W))))))
                  . rw [hspan] at h; simp only [Bool.false_eq_true, reduceIte] at h
                    simp only [Bool.or_eq_false_iff, ult_eq_false_iff, ule_eq_false_iff] at hspan
                    cases hspan; rename_i hs1 xq33882; cases xq33882; rename_i hs2 xq33883; cases xq33883; rename_i hs3
                        xq33884; cases xq33884; rename_i hs4 hs5
                    have hc1 : (4194304 : W).toNat = 4194304 := rfl; have hc2 : (5242880 : W).toNat = 5242880 := rfl
                    rw [hc1] at hs4; rw [hc2] at hs5
                    cases hnest : elf_hdr_check_a64.loop_43 loopFuel img n entry phoff phnum eok i
                        (phoff + i * (56 : W)) ptype pflags foff vaddr filesz memsz (vaddr &&& (-4096 : W))
                        (vaddr + memsz) (((vaddr + memsz) + (4095 : W)) &&& (-4096 : W)) (0 : W) with
                    | none => rw [hnest] at h; cases h
                    | some fl =>
                      rw [hnest] at h; cases fl with
                      | ret _ => dsimp only [Flow.nest] at h; cases h
                      | next j' =>
                        dsimp only [Flow.nest] at h
                        have hdisj := elf_a64_inner_loop_disjoint loopFuel img n entry phoff phnum eok i
                            (phoff + i * (56 : W)) ptype pflags foff vaddr filesz memsz (vaddr &&& (-4096 : W))
                            (vaddr + memsz) (((vaddr + memsz) + (4095 : W)) &&& (-4096 : W)) (0 : W) j' (by decide) hi0
                            (by omega) hnest
                        cases hent : (((pflags &&& (1 : W)) != (0 : W)) && ((filesz != (0 : W)) &&
                            (BitVec.ule vaddr entry && BitVec.ult entry (vaddr + filesz))))
                        . rw [hent] at h; simp only [Bool.false_eq_true, reduceIte] at h
                          have xq33887 := ih img n entry phoff phnum eok (i + (1 : W)) eok' i' (by omega) (by omega)
                              hph16 h; cases xq33887; rename_i hsub hesub
                          refine (.intro ?_ (fun hne => ?_))
                          . intro m hm1 hm2; by_cases hmeq : m = i.toNat
                            · subst hmeq
                              refine (.intro ptype (.intro pflags (.intro foff (.intro vaddr
                                  (.intro filesz (.intro memsz (.intro (by rw [hi_ofNat]; exact hptype)
                                  (.intro (by rw [hi_ofNat]; exact hpflags) (.intro (by rw [hi_ofNat]; exact hfoff)
                                  (.intro (by rw [hi_ofNat]; exact hvaddr) (.intro (by rw [hi_ofNat]; exact hfilesz)
                                  (.intro (by rw [hi_ofNat]; exact hmemsz) ?_))))))))))))
                              intro _
                              exact ⟨hwx_ne, hfm_le, hfoff_le, hfsz_le, hpg_eq, fun _ =>
                                      ⟨hs1, hs2, hs3, hs4, hs5, fun k hk => hdisj k (Nat.zero_le _) hk⟩⟩
                            exact hsub m (by omega) hm2
                          have xq33888 := hesub hne; cases xq33888; rename_i m xq33889; cases xq33889; rename_i pt
                              xq33890; cases xq33890; rename_i pf xq33891; cases xq33891; rename_i fo xq33892; cases
                              xq33892; rename_i va xq33893; cases xq33893; rename_i fs xq33894; cases xq33894; rename_i
                              ms xq33895; cases xq33895; rename_i hm1 xq33896; cases xq33896; rename_i hm2 rest
                          exact (.intro m (.intro pt (.intro pf (.intro fo (.intro va
                              (.intro fs (.intro ms (.intro (by omega) (.intro hm2 rest)))))))))
                        . rw [hent] at h; simp only [reduceIte] at h
                          simp only [Bool.and_eq_true, bne_iff_ne, BitVec.ule_eq_decide, BitVec.ult_eq_decide,
                              decide_eq_true_eq] at hent
                          cases hent; rename_i hpx xq33903; cases xq33903; rename_i hfs_ne xq33904; cases xq33904;
                              rename_i hva_le hent_lt
                          have xq33905 := ih img n entry phoff phnum (1 : W) (i + (1 : W)) eok' i' (by omega) (by omega)
                              hph16 h; cases xq33905; rename_i hsub _
                          refine (.intro ?_ (fun _ => ?_))
                          . intro m hm1 hm2; by_cases hmeq : m = i.toNat
                            · subst hmeq
                              refine (.intro ptype (.intro pflags (.intro foff (.intro vaddr
                                  (.intro filesz (.intro memsz (.intro (by rw [hi_ofNat]; exact hptype)
                                  (.intro (by rw [hi_ofNat]; exact hpflags) (.intro (by rw [hi_ofNat]; exact hfoff)
                                  (.intro (by rw [hi_ofNat]; exact hvaddr) (.intro (by rw [hi_ofNat]; exact hfilesz)
                                  (.intro (by rw [hi_ofNat]; exact hmemsz) ?_))))))))))))
                              intro _
                              exact ⟨hwx_ne, hfm_le, hfoff_le, hfsz_le, hpg_eq, fun _ =>
                                      ⟨hs1, hs2, hs3, hs4, hs5, fun k hk => hdisj k (Nat.zero_le _) hk⟩⟩
                            exact hsub m (by omega) hm2
                          exact (.intro i.toNat (.intro ptype (.intro pflags (.intro foff
                              (.intro vaddr (.intro filesz (.intro memsz (.intro (Nat.le_refl _)
                              (.intro (by omega) (.intro (by rw [hi_ofNat]; exact hptype)
                              (.intro (by rw [hi_ofNat]; exact hpflags) (.intro (by rw [hi_ofNat]; exact hfoff)
                              (.intro (by rw [hi_ofNat]; exact hvaddr) (.intro (by rw [hi_ofNat]; exact hfilesz)
                              (.intro (by rw [hi_ofNat]; exact hmemsz) (.intro hpt_eq
                              (.intro hpx (.intro hwx_ne (.intro hms_ne (.intro hfs_ne
                              (.intro hfm_le (.intro hva_le (.intro hent_lt (.intro hs4 hs5))))))))))))))))))))))))
                  rw [hspan] at h; simp only [reduceIte] at h; cases h
              rw [hpg] at h; simp only [reduceIte] at h; cases h
            rw [hfb] at h; simp only [reduceIte] at h; cases h
          rw [hfm] at h; simp only [reduceIte] at h; cases h
        rw [hwx] at h; simp only [reduceIte] at h; cases h

/-- **A64-C1 (`elf_hdr_check_a64` ELF64 AArch64 Header, Table & File-Backed `PF_X` Entry Invariants)**:
over extracted `elf_hdr_check_a64`, any positive admission (`= some rc` with `0 < rc.toInt`)
certifies `img.len >= 64`, ELF64 LE v1 magic, `ET_EXEC (2)`, `EM_AARCH64 (183)` (strictly
excluding `EM_X86_64 (62)`), `e_version = 1`, `e_ehsize = 64`, `e_phentsize = 56`,
`1 <= phnum <= 16` with `rc = phnum`, checked `phoff` bounds, AND the existence of a file-backed
`PT_LOAD` segment `m < rc.toNat` with `PF_X`, strict W^X, non-zero `filesz`/`memsz`,
`entry` in `[vaddr, vaddr + filesz)`, and page-rounded bounds inside `[0x00400000, 0x00500000)`. -/
theorem capstone_a64_elf_hdr_invariants (img : Slice) (rc : W) (h : elf_hdr_check_a64 img = some rc)
    (hpos : (0 : Int) < rc.toInt) : (64 : Int) <= img.len.toInt /\ img.load (0 : W) 0 4 = some (1179403647 : W) /\
    img.load (4 : W) 0 1 = some (2 : W) /\ img.load (5 : W) 0 1 = some (1 : W) /\ img.load (6 : W) 0 1 = some (1 : W) /\
    img.load (16 : W) 0 2 = some (2 : W) /\ img.load (18 : W) 0 2 = some (183 : W) /\ img.load (20 : W) 0 4 = some
    (1 : W) /\ img.load (52 : W) 0 2 = some (64 : W) /\ img.load (54 : W) 0 2 = some (56 : W) /\ exists entry phoff eok'
    i' : W, img.load (24 : W) 0 8 = some entry /\ img.load (32 : W) 0 8 = some phoff /\ img.load (56 : W) 0 2 = some
    rc /\ (1 : Int) <= rc.toInt /\ rc.toInt <= 16 /\ (64 : Nat) <= phoff.toNat /\ phoff.toNat <= img.len.toNat /\
    (rc * (56 : W)).toInt <= (img.len - phoff).toInt /\ elf_hdr_check_a64.loop_25 loopFuel img img.len entry phoff rc
    (0 : W) (0 : W) = some (Flow.next (eok', i')) /\ Ne eok' (0 : W) /\ exists (m : Nat)
    (ptype pflags foff vaddr filesz memsz : W), m < rc.toNat /\ img.load (phoff + BitVec.ofNat 64 m * (56 : W)) 0 4 =
    some ptype /\ img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (4 : W)) 0 4 = some pflags /\ img.load
    ((phoff + BitVec.ofNat 64 m * (56 : W)) + (8 : W)) 0 8 = some foff /\ img.load ((phoff + BitVec.ofNat 64 m *
    (56 : W)) + (16 : W)) 0 8 = some vaddr /\ img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (32 : W)) 0 8 = some
    filesz /\ img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (40 : W)) 0 8 = some memsz /\ ptype = (1 : W) /\ Ne
    (pflags &&& (1 : W)) (0 : W) /\ Ne (pflags &&& (3 : W)) (3 : W) /\ Ne memsz (0 : W) /\ Ne filesz (0 : W) /\
    filesz.toNat <= memsz.toNat /\ vaddr.toNat <= entry.toNat /\ entry.toNat < (vaddr + filesz).toNat /\
    (4194304 : Nat) <= (vaddr &&& (-4096 : W)).toNat /\ (((vaddr + memsz) + (4095 : W)) &&& (-4096 : W)).toNat <=
    (5242880 : Nat) := by
  unfold elf_hdr_check_a64 at h; dsimp only at h; cases hlen : BitVec.slt img.len (64 : W)
  rw [hlen] at h; simp only [Bool.false_eq_true, reduceIte] at h
  have hlen_ge : (64 : Int) <= img.len.toInt := (slt_eq_false_iff _ _).mp hlen
  (revert h; refine bind_some_elim fun ld2 hld2 h => ?_); revert h; refine bind_some_elim fun sc8 hsc8 h => ?_
  (cases sc8); simp only [Bool.false_eq_true, reduceIte] at h; cases h2 : (ld2 != (1179403647 : W))
  rw [h2] at hsc8; simp only [Bool.false_eq_true, reduceIte] at hsc8
  have hmag : ld2 = (1179403647 : W) := (bne_eq_false_iff _ _).mp h2
  revert hsc8; refine bind_some_elim fun ld3 hld3 hsc8 => ?_
  (revert hsc8; refine bind_some_elim fun sc7 hsc7 hsc8 => ?_); (cases hsc8); cases h3 : (ld3 != (2 : W))
  rw [h3] at hsc7; simp only [Bool.false_eq_true, reduceIte] at hsc7
  have hcls : ld3 = (2 : W) := (bne_eq_false_iff _ _).mp h3; revert hsc7; refine bind_some_elim fun ld4 hld4 hsc7 => ?_
  (revert hsc7; refine bind_some_elim fun sc6 hsc6 hsc7 => ?_); (cases hsc7); cases h4 : (ld4 != (1 : W))
  rw [h4] at hsc6; simp only [Bool.false_eq_true, reduceIte] at hsc6
  have hend : ld4 = (1 : W) := (bne_eq_false_iff _ _).mp h4; revert hsc6; refine bind_some_elim fun ld5 hld5 hsc6 => ?_
  have heiv : ld5 = (1 : W) := (bne_eq_false_iff _ _).mp (Option.some.inj hsc6)
  (revert h; refine bind_some_elim fun ld9 hld9 h => ?_); cases h9 : (ld9 != (2 : W))
  rw [h9] at h; simp only [Bool.false_eq_true, reduceIte] at h; have hty : ld9 = (2 : W) := (bne_eq_false_iff _ _).mp h9
  (revert h; refine bind_some_elim fun ld10 hld10 h => ?_); revert h; refine bind_some_elim fun sc16 hsc16 h => ?_
  (cases sc16); simp only [Bool.false_eq_true, reduceIte] at h; cases h10 : (ld10 != (183 : W))
  rw [h10] at hsc16; simp only [Bool.false_eq_true, reduceIte] at hsc16
  have hmach : ld10 = (183 : W) := (bne_eq_false_iff _ _).mp h10
  revert hsc16; refine bind_some_elim fun ld11 hld11 hsc16 => ?_
  (revert hsc16; refine bind_some_elim fun sc15 hsc15 hsc16 => ?_); (cases hsc16); cases h11 : (ld11 != (1 : W))
  rw [h11] at hsc15; simp only [Bool.false_eq_true, reduceIte] at hsc15
  have hver : ld11 = (1 : W) := (bne_eq_false_iff _ _).mp h11
  revert hsc15; refine bind_some_elim fun ld12 hld12 hsc15 => ?_
  (revert hsc15; refine bind_some_elim fun sc14 hsc14 hsc15 => ?_); (cases hsc15); cases h12 : (ld12 != (64 : W))
  rw [h12] at hsc14; simp only [Bool.false_eq_true, reduceIte] at hsc14
  have heh : ld12 = (64 : W) := (bne_eq_false_iff _ _).mp h12
  revert hsc14; refine bind_some_elim fun ld13 hld13 hsc14 => ?_
  have hpe : ld13 = (56 : W) := (bne_eq_false_iff _ _).mp (Option.some.inj hsc14)
  (revert h; refine bind_some_elim fun entry hentry h => ?_); revert h; refine bind_some_elim fun phoff hphoff h => ?_
  revert h; refine bind_some_elim fun phnum hphnum h => ?_
  cases hphn : (BitVec.slt phnum (1 : W) || BitVec.slt (16 : W) phnum)
  rw [hphn] at h; simp only [Bool.false_eq_true, reduceIte] at h
  simp only [Bool.or_eq_false_iff, slt_eq_false_iff] at hphn
  cases hpho : (BitVec.ult phoff (64 : W) || (BitVec.ult img.len phoff || BitVec.slt (img.len - phoff)
      (phnum * (56 : W))))
  rw [hpho] at h; simp only [Bool.false_eq_true, reduceIte] at h
  simp only [Bool.or_eq_false_iff, ult_eq_false_iff, slt_eq_false_iff] at hpho
  cases hloop : elf_hdr_check_a64.loop_25 loopFuel img img.len entry phoff phnum (0 : W) (0 : W) with
  | none => rw [hloop] at h; cases h
  | some fl =>
    rw [hloop] at h; cases fl with
    | ret r =>
      dsimp only [Flow.done] at h; cases h
      have hneg := elf_a64_outer_loop_no_pos_ret loopFuel img img.len entry phoff phnum (0 : W) (0 : W) rc hloop; omega
    | next st =>
      (cases st; rename_i eok' i'); dsimp only [Flow.done] at h; cases heok : (eok' == (0 : W))
      rw [heok] at h; simp only [Bool.false_eq_true, reduceIte] at h; cases h
      subst hmag hcls hend heiv hty hmach hver heh hpe; have h64 : (64 : W).toNat = 64 := rfl; rw [h64] at hpho
      have heok_ne : Ne eok' (0 : W) := (beq_eq_false_iff _ _).mp heok; have h0i : (0 : W).toInt = 0 := rfl
      have hsound := (elf_a64_outer_loop_sound loopFuel img img.len entry phoff rc (0 : W) (0 : W) eok' i' (by omega)
          (by omega) hphn.2 hloop).2 heok_ne
      cases hsound; rename_i m xq33906; cases xq33906; rename_i pt xq33907; cases xq33907; rename_i pf xq33908; cases
          xq33908; rename_i fo xq33909; cases xq33909; rename_i va xq33910; cases xq33910; rename_i fs xq33911; cases
          xq33911; rename_i ms xq33912; cases xq33912; rename_i _ xq33913; cases xq33913; rename_i hm2 rest
      exact (.intro hlen_ge (.intro hld2 (.intro hld3 (.intro hld4 (.intro hld5 (.intro hld9
          (.intro hld10 (.intro hld11 (.intro hld12 (.intro hld13 (.intro entry (.intro phoff
          (.intro eok' (.intro i' (.intro hentry (.intro hphoff (.intro hphnum (.intro hphn.1
          (.intro hphn.2 (.intro hpho.1 (.intro hpho.2.1 (.intro hpho.2.2 (.intro hloop
          (.intro heok_ne (.intro m (.intro pt (.intro pf (.intro fo (.intro va
          (.intro fs (.intro ms (.intro hm2 rest))))))))))))))))))))))))))))))))
      rw [heok] at h; simp only [reduceIte] at h; cases h; have : (-7 : W).toInt = -7 := rfl; omega
  rw [hpho] at h; simp only [reduceIte] at h; cases h; have : (-4 : W).toInt = -4 := rfl; omega
  rw [hphn] at h; simp only [reduceIte] at h; cases h; have : (-1 : W).toInt = -1 := rfl; omega
  rw [h12] at hsc14; simp only [reduceIte] at hsc14; cases hsc14
  rw [h11] at hsc15; simp only [reduceIte] at hsc15; cases hsc15
  rw [h10] at hsc16; simp only [reduceIte] at hsc16; cases hsc16
  simp only [reduceIte] at h; cases h; have : (-1 : W).toInt = -1 := rfl; omega
  rw [h9] at h; simp only [reduceIte] at h; cases h; have : (-9 : W).toInt = -9 := rfl; omega
  rw [h4] at hsc6; simp only [reduceIte] at hsc6; cases hsc6
  rw [h3] at hsc7; simp only [reduceIte] at hsc7; cases hsc7
  rw [h2] at hsc8; simp only [reduceIte] at hsc8; cases hsc8
  simp only [reduceIte] at h; cases h; have : (-1 : W).toInt = -1 := rfl; omega
  rw [hlen] at h; simp only [reduceIte] at h; cases h; have : (-4 : W).toInt = -4 := rfl; omega

/-- **A64-C2 (`elf_hdr_check_a64` Rejects Non-AArch64 Including x86-64 `e_machine = 62`)**:
whenever `img` has `e_machine != 183` (in particular x86-64 `e_machine = 62`), `elf_hdr_check_a64`
never admits the image (any `some rc` satisfies `rc.toInt <= 0`). -/
theorem capstone_a64_elf_rejects_non_aarch64 (img : Slice) (mach rc : W) (hmach : img.load (18 : W) 0 2 = some mach)
    (hne : Ne mach (183 : W)) (h : elf_hdr_check_a64 img = some rc) : rc.toInt <= 0 := by
  by_cases hpos : (0 : Int) < rc.toInt; have hin := capstone_a64_elf_hdr_invariants img rc h hpos
  have h183 := hin.2.2.2.2.2.2.1; rw [hmach] at h183; (cases h183); exact absurd rfl hne; omega

/-- **A64-C3 (`elf_hdr_check_a64` Checked `PT_LOAD` W^X, Page-Rounded Bounds & Pairwise Disjointness)**:
every positively admitted image (`elf_hdr_check_a64 img = some rc`, `0 < rc.toInt`) satisfies for
every `PT_LOAD` segment `m < rc.toNat`: strict W^X, `filesz <= memsz`, file bounds, page congruence,
and for every non-zero `memsz` (including `memsz >= 2^63`) non-wrapping `[0x00400000, 0x00500000)`
page-rounded bounds and strict pairwise disjointness against every earlier non-zero `PT_LOAD` segment `k < m`. -/
theorem capstone_a64_elf_ptload_bounds_and_disjoint (img : Slice) (rc : W)
    (h : elf_hdr_check_a64 img = some rc) (hpos : (0 : Int) < rc.toInt) :
    ∃ phoff : W,
      img.load (32 : W) 0 8 = some phoff ∧
      img.load (56 : W) 0 2 = some rc ∧
      (1 : Int) ≤ rc.toInt ∧ rc.toInt ≤ 16 ∧
      ∀ (m : Nat), m < rc.toNat →
        ∃ ptype pflags foff vaddr filesz memsz : W,
          img.load (phoff + BitVec.ofNat 64 m * (56 : W)) 0 4 = some ptype ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (4 : W)) 0 4 = some pflags ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (8 : W)) 0 8 = some foff ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (16 : W)) 0 8 = some vaddr ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (32 : W)) 0 8 = some filesz ∧
          img.load ((phoff + BitVec.ofNat 64 m * (56 : W)) + (40 : W)) 0 8 = some memsz ∧
          (ptype = (1 : W) →
            (pflags &&& (3 : W)) ≠ (3 : W) ∧
            filesz.toNat ≤ memsz.toNat ∧
            foff.toNat ≤ img.len.toNat ∧
            filesz.toNat ≤ (img.len - foff).toNat ∧
            (foff &&& (4095 : W)) = (vaddr &&& (4095 : W)) ∧
            (memsz ≠ (0 : W) →
              let lo := vaddr &&& (-4096 : W)
              let endv := vaddr + memsz
              let hi := (endv + (4095 : W)) &&& (-4096 : W)
              vaddr.toNat ≤ endv.toNat ∧
              endv.toNat ≤ hi.toNat ∧
              lo.toNat < hi.toNat ∧
              (4194304 : Nat) ≤ lo.toNat ∧
              hi.toNat ≤ (5242880 : Nat) ∧
              ∀ (k : Nat), k < m →
                ∃ jtype jvaddr jmemsz : W,
                  img.load (phoff + BitVec.ofNat 64 k * (56 : W)) 0 4 = some jtype ∧
                  img.load ((phoff + BitVec.ofNat 64 k * (56 : W)) + (16 : W)) 0 8 = some jvaddr ∧
                  img.load ((phoff + BitVec.ofNat 64 k * (56 : W)) + (40 : W)) 0 8 = some jmemsz ∧
                  ((jtype = (1 : W) ∧ jmemsz ≠ (0 : W)) →
                    let jlo := jvaddr &&& (-4096 : W)
                    let jhi := ((jvaddr + jmemsz) + (4095 : W)) &&& (-4096 : W)
                    jhi.toNat ≤ lo.toNat ∨ hi.toNat ≤ jlo.toNat))) := by
  rcases capstone_a64_elf_hdr_invariants img rc h hpos with
    ⟨_, _, _, _, _, _, _, _, _, _, entry, phoff, eok', i', _, hphoff, hphnum, hrc1, hrc16, _, _, _, hloop, _, _⟩
  have h0i : (0 : W).toInt = 0 := rfl
  have hsound := (elf_a64_outer_loop_sound loopFuel img img.len entry phoff rc (0 : W) (0 : W) eok' i' (by omega)
      (by omega) hrc16 hloop).1
  exact (.intro phoff (.intro hphoff (.intro hphnum
      (.intro hrc1 (.intro hrc16 (fun m hm => hsound m (Nat.zero_le _) hm))))))

/-- **A64-C3b (`elf_hdr_check_a64` Rejects Huge `memsz >= 2^63` / Signed-Negative `memsz`)**:
whenever any `PT_LOAD` program header `m < phnum` has `memsz.toInt < 0` (i.e. `memsz.toNat >= 2^63`,
covering `memsz = 2^63` with high kernel `vaddr`), `elf_hdr_check_a64` strictly rejects the image
(`rc.toInt <= 0`). -/
theorem capstone_a64_elf_rejects_huge_memsz (img : Slice) (phoff phnum memsz rc : W) (m : Nat)
    (hphoff : img.load (32 : W) 0 8 = some phoff) (hphnum : img.load (56 : W) 0 2 = some phnum) (hm : m < phnum.toNat)
    (hpt : img.load (phoff + BitVec.ofNat 64 m * (56 : W)) 0 4 = some (1 : W)) (hms : img.load
    ((phoff + BitVec.ofNat 64 m * (56 : W)) + (40 : W)) 0 8 = some memsz) (hneg : memsz.toInt < 0)
    (h : elf_hdr_check_a64 img = some rc) : rc.toInt <= 0 := by
  by_cases hpos : (0 : Int) < rc.toInt
  · rcases capstone_a64_elf_ptload_bounds_and_disjoint img rc h hpos with
      ⟨phoff', hphoff', hphnum', _, _, hall⟩
    (rw [hphoff] at hphoff'; cases hphoff'); rw [hphnum] at hphnum'; cases hphnum'
    have xq33914 := hall m hm; cases xq33914; rename_i ptype xq33915; cases xq33915; rename_i _ xq33916; cases xq33916;
        rename_i _ xq33917; cases xq33917; rename_i vaddr xq33918; cases xq33918; rename_i _ xq33919; cases xq33919;
        rename_i memsz' xq33920; cases xq33920; rename_i hpt' xq33921; cases xq33921; rename_i _ xq33922; cases xq33922;
        rename_i _ xq33923; cases xq33923; rename_i _ xq33924; cases xq33924; rename_i _ xq33925; cases xq33925;
        rename_i hms' hload
    (rw [hpt] at hpt'; cases hpt'); rw [hms] at hms'; cases hms'
    have hms_ne : Ne memsz (0 : W) := by intro hz; subst hz; have : (0 : W).toInt = 0 := rfl; omega
    have xq33926 := (hload rfl).2.2.2.2.2 hms_ne; cases xq33926; rename_i hno_wrap xq33927; cases xq33927; rename_i
        hend_hi xq33928; cases xq33928; rename_i _ xq33929; cases xq33929; rename_i _ xq33930; cases xq33930; rename_i
        hhi_ub _
    have hv_lt : vaddr.toNat < 2 ^ 64 := vaddr.isLt; have hm_lt : memsz.toNat < 2 ^ 64 := memsz.isLt
    have hadd : (vaddr + memsz).toNat = (vaddr.toNat + memsz.toNat) % 2 ^ 64 := BitVec.toNat_add vaddr memsz
    have hms_big : 2 ^ 63 <= memsz.toNat := by have hc := BitVec.toInt_eq_toNat_cond memsz; split at hc <;> omega
    omega
  omega

/-- Helper: masking any 64-bit word with `1` yields `0` or `1`. -/
private theorem bv_and_one_cases (x : W) : (x &&& (1 : W)) = (0 : W) \/ (x &&& (1 : W)) = (1 : W) := by
  have hlt : (x &&& (1 : W)).toNat < 2 := by
    rw [BitVec.toNat_and]; have h1 : (1 : W).toNat = 1 := rfl; rw [h1]
    exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
  by_cases h0 : (x &&& (1 : W)).toNat = 0; left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  right; exact BitVec.eq_of_toNat_eq (by have : (1 : W).toNat = 1 := rfl; omega)

/-- Helper: if `0 <= phys.toInt`, `(phys >>> 48) = 0`, and `(phys &&& 4095) = 0`, then masking `phys`
with `281474976706560` (`0x0000_FFFF_FFFF_F000`) is the identity. -/
private theorem phys_mask_identity (phys : W) (hsh : (phys >>> 48) = (0 : W)) (hal : (phys &&& (4095 : W)) = (0 : W)) :
    (phys &&& (281474976706560 : W)) = phys := by
  apply BitVec.eq_of_getElem_eq; intro i hi; rw [BitVec.getElem_and]; by_cases hlo : i < 12
  have hzero : (phys &&& (4095 : W))[i] = (0 : W)[i] := congrArg (fun v => v[i]) hal; rw [BitVec.getElem_and] at hzero
  have hmask : (4095 : W)[i] = true := by
    rw [BitVec.getElem_eq_testBit_toNat]; have hv : (4095 : W).toNat = 4095 := rfl; rw [hv]
    have : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i =
        11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hmask, Bool.and_true] at hzero; have h0 : (0 : W)[i] = false := BitVec.getElem_zero hi; rw [hzero, h0]; simp
  · by_cases hhi : i < 48
    · have hmask : (281474976706560 : W)[i] = true := by
        rw [BitVec.getElem_eq_testBit_toNat]; have hv : (281474976706560 : W).toNat = 281474976706560 := rfl; rw [hv]
        have : i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i =
            22 \/ i = 23 \/ i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30 \/ i = 31 \/ i = 32 \/
            i = 33 \/ i = 34 \/ i = 35 \/ i = 36 \/ i = 37 \/ i = 38 \/ i = 39 \/ i = 40 \/ i = 41 \/ i = 42 \/ i =
            43 \/ i = 44 \/ i = 45 \/ i = 46 \/ i = 47 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl <;> decide
      rw [hmask, Bool.and_true]
    (have hj : i - 48 < 64 := by omega); have hzero : (phys >>> 48)[i - 48] = (0 : W)[i - 48] := congrArg
        (fun v => v[i - 48]) hsh; rw [BitVec.getElem_ushiftRight] at hzero; (have hsum : 48 + (i - 48) = i := by omega);
        have h0 : (0 : W)[i - 48] = false := BitVec.getElem_zero hj;
        (have hpi : phys[i] = false := by simpa [hsum, hi, h0] using hzero); rw [hpi]; simp

/-- **A64-C4 (`a64_pte_encode` W^X, Device+X & Physical Address Rejection)**:
`a64_pte_encode` rejects W+X (`(flags &&& 3) = 3`) with `-3`, invalid/unaligned/out-of-48-bit `phys`
with `-2`, and Device+X with `-3`. -/
theorem capstone_a64_pte_encode_rejects_wx_and_bad_phys (phys flags : W) : ((flags &&& (3 : W)) = (3 : W) ->
    a64_pte_encode phys flags = some (-3 : W)) /\ (Ne (flags &&& (3 : W)) (3 : W) -> (phys.toInt < 0 \/ Ne (phys >>> 48)
    (0 : W) \/ Ne (phys &&& (4095 : W)) (0 : W)) -> a64_pte_encode phys flags = some (-2 : W)) /\
    (Ne (flags &&& (3 : W)) (3 : W) -> (0 : Int) <= phys.toInt -> (phys >>> 48) = (0 : W) -> (phys &&& (4095 : W)) =
    (0 : W) -> ((flags >>> 3) &&& (1 : W)) = (1 : W) -> Ne ((flags >>> 1) &&& (1 : W)) (0 : W) -> a64_pte_encode phys
    flags = some (-3 : W)) := by
  refine (.intro ?_ (.intro ?_ ?_)); intro hwx; unfold a64_pte_encode; rw [hwx]; simp only
      [beq_self_eq_true, reduceIte]; intro hwx hbad; unfold a64_pte_encode; have hwx' : ((flags &&& (3 : W)) ==
      (3 : W)) = false := (beq_eq_false_iff _ _).mpr hwx; rw [hwx']; simp only [Bool.false_eq_true, reduceIte]; have
      hcond : (BitVec.slt phys (0 : W) || (((phys >>> 48) != (0 : W)) || ((phys &&& (4095 : W)) != (0 : W)))) =
      true := by
    rcases hbad with hneg | hsh | hal; have hslt : BitVec.slt phys (0 : W) = true := (BitVec.slt_iff_toInt_lt
        (x := phys) (y := (0 : W))).mpr hneg; rw [hslt]; rfl; have hne : ((phys >>> 48) != (0 : W)) = true := by
      (cases hb : ((phys >>> 48) != (0 : W))); exact absurd ((bne_eq_false_iff _ _).mp hb) hsh; rfl
    rw [hne]; simp only [Bool.true_or, Bool.or_true]; have hne : ((phys &&& (4095 : W)) != (0 : W)) = true := by
      (cases hb : ((phys &&& (4095 : W)) != (0 : W))); exact absurd ((bne_eq_false_iff _ _).mp hb) hal; rfl
    rw [hne]; simp only [Bool.or_true]
  rw [hcond]; simp only [reduceIte]; intro hwx hnn hsh hal hdev hx; unfold a64_pte_encode; dsimp only
  have hwx' : ((flags &&& (3 : W)) == (3 : W)) = false := (beq_eq_false_iff _ _).mpr hwx
  have hslt : BitVec.slt phys (0 : W) = false := (slt_eq_false_iff _ _).mpr hnn
  have hxn : (((flags >>> 1) &&& (1 : W)) != (0 : W)) = true := by
    (cases hb : (((flags >>> 1) &&& (1 : W)) != (0 : W))); exact absurd ((bne_eq_false_iff _ _).mp hb) hx; rfl
  rw [hwx', hslt, hsh, hal, hdev, hxn]
  simp only [bne_self_eq_false, beq_self_eq_true, Bool.or_self, Bool.and_self, Bool.false_eq_true, reduceIte]

/-- **A64-C5 (`a64_pte_encode` Valid Classification Round-Trip & Exact Physical Frame Recovery)**:
every non-error PTE emitted by `a64_pte_encode phys flags` (`pte != -2`, `pte != -3`) has valid
L3 descriptor bits `(pte &&& 3) = 3`, is distinct from `0` and `a64_pte_tombstone`, classifies
back to `some 1` under `a64_pte_classify`, and recovers `phys` exactly via `(pte &&& 0x0000_FFFF_FFFF_F000)`. -/
theorem capstone_a64_pte_encode_roundtrip_valid (phys flags pte : W) (henc : a64_pte_encode phys flags = some pte)
    (hne2 : Ne pte (-2 : W)) (hne3 : Ne pte (-3 : W)) : (pte &&& (3 : W)) = (3 : W) /\ Ne pte (0 : W) /\ Ne pte
    (36028797018963968 : W) /\ a64_pte_classify pte = some (1 : W) /\ (pte &&& (281474976706560 : W)) = phys := by
  unfold a64_pte_encode at henc; cases hwx : ((flags &&& (3 : W)) == (3 : W))
  . rw [hwx] at henc; simp only [Bool.false_eq_true, reduceIte] at henc
    cases hbp : (BitVec.slt phys (0 : W) || (((phys >>> 48) != (0 : W)) || ((phys &&& (4095 : W)) != (0 : W))))
    . rw [hbp] at henc; simp only [Bool.false_eq_true, reduceIte] at henc
      simp only [Bool.or_eq_false_iff, slt_eq_false_iff, bne_eq_false_iff] at hbp
      cases hbp; rename_i _ xq33937; cases xq33937; rename_i hsh hal
      cases hdx : (((flags >>> 3) &&& (1 : W)) == (1 : W) && (((flags >>> 1) &&& (1 : W)) != (0 : W)))
      . rw [hdx] at henc; simp only [Bool.false_eq_true, reduceIte] at henc; cases henc
        have hlow : ((((phys &&& (281474976706560 : W)) ||| (1795 : W)) |||
                      (if (((flags >>> 3) &&& (1 : W)) == (1 : W)) then (4 : W) else (0 : W))) |||
                     ((((if ((flags &&& (1 : W)) == (0 : W)) then (2 : W) else (0 : W)) ||| ((flags >>> 2) &&& (1 : W))) <<< 6) |||
                      (if (((flags >>> 2) &&& (1 : W)) == (1 : W)) then (2048 : W) else (0 : W))) |||
                     ((if ((((flags >>> 2) &&& (1 : W)) == (1 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (9007199254740992 : W) else (0 : W)) |||
                      (if ((((flags >>> 2) &&& (1 : W)) == (0 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (18014398509481984 : W) else (0 : W)))) &&& (3 : W) = (3 : W) := by
          apply BitVec.eq_of_getElem_eq
          intro i hi
          rw [BitVec.getElem_and]
          by_cases h01 : i < 2
          · have hi01 : i = 0 ∨ i = 1 := by omega
            rcases hi01 with rfl | rfl <;> simp [BitVec.getElem_or] <;> decide
          · have h3z : (3 : W)[i] = false := by
              rw [BitVec.getElem_eq_testBit_toNat]
              have h3 : (3 : W).toNat = 3 := rfl
              rw [h3]
              exact Nat.testBit_lt_two_pow (by
                have h4 : 3 < 2 ^ 2 := by decide
                exact Nat.lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by decide) (by omega)))
            rw [h3z]; simp
        have hnz : (((phys &&& (281474976706560 : W)) ||| (1795 : W)) |||
                    (if (((flags >>> 3) &&& (1 : W)) == (1 : W)) then (4 : W) else (0 : W))) |||
                   ((((if ((flags &&& (1 : W)) == (0 : W)) then (2 : W) else (0 : W)) ||| ((flags >>> 2) &&& (1 : W))) <<< 6) |||
                    (if (((flags >>> 2) &&& (1 : W)) == (1 : W)) then (2048 : W) else (0 : W))) |||
                   ((if ((((flags >>> 2) &&& (1 : W)) == (1 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (9007199254740992 : W) else (0 : W)) |||
                    (if ((((flags >>> 2) &&& (1 : W)) == (0 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (18014398509481984 : W) else (0 : W))) ≠ (0 : W) := by
          intro hz; rw [hz] at hlow; exact absurd hlow (by decide)
        have hnt : (((phys &&& (281474976706560 : W)) ||| (1795 : W)) |||
                    (if (((flags >>> 3) &&& (1 : W)) == (1 : W)) then (4 : W) else (0 : W))) |||
                   ((((if ((flags &&& (1 : W)) == (0 : W)) then (2 : W) else (0 : W)) ||| ((flags >>> 2) &&& (1 : W))) <<< 6) |||
                    (if (((flags >>> 2) &&& (1 : W)) == (1 : W)) then (2048 : W) else (0 : W))) |||
                   ((if ((((flags >>> 2) &&& (1 : W)) == (1 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (9007199254740992 : W) else (0 : W)) |||
                    (if ((((flags >>> 2) &&& (1 : W)) == (0 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (18014398509481984 : W) else (0 : W))) ≠ (36028797018963968 : W) := by
          intro ht; rw [ht] at hlow; exact absurd hlow (by decide)
        have hcls : a64_pte_classify ((((phys &&& (281474976706560 : W)) ||| (1795 : W)) |||
                    (if (((flags >>> 3) &&& (1 : W)) == (1 : W)) then (4 : W) else (0 : W))) |||
                   ((((if ((flags &&& (1 : W)) == (0 : W)) then (2 : W) else (0 : W)) ||| ((flags >>> 2) &&& (1 : W))) <<< 6) |||
                    (if (((flags >>> 2) &&& (1 : W)) == (1 : W)) then (2048 : W) else (0 : W))) |||
                   ((if ((((flags >>> 2) &&& (1 : W)) == (1 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (9007199254740992 : W) else (0 : W)) |||
                    (if ((((flags >>> 2) &&& (1 : W)) == (0 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (18014398509481984 : W) else (0 : W)))) = some (1 : W) := by
          unfold a64_pte_classify
          have hz' := (beq_eq_false_iff _ _).mpr hnz
          have ht' := (beq_eq_false_iff _ _).mpr hnt
          rw [hz', ht', hlow]
          simp only [Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        have hphys : ((((phys &&& (281474976706560 : W)) ||| (1795 : W)) |||
                      (if (((flags >>> 3) &&& (1 : W)) == (1 : W)) then (4 : W) else (0 : W))) |||
                     ((((if ((flags &&& (1 : W)) == (0 : W)) then (2 : W) else (0 : W)) ||| ((flags >>> 2) &&& (1 : W))) <<< 6) |||
                      (if (((flags >>> 2) &&& (1 : W)) == (1 : W)) then (2048 : W) else (0 : W))) |||
                     ((if ((((flags >>> 2) &&& (1 : W)) == (1 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (9007199254740992 : W) else (0 : W)) |||
                      (if ((((flags >>> 2) &&& (1 : W)) == (0 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (18014398509481984 : W) else (0 : W)))) &&& (281474976706560 : W) = phys := by
          have hm_id := phys_mask_identity phys hsh hal
          have hz_base : (1795 : W) &&& (281474976706560 : W) = (0 : W) := rfl
          have hz_attr : (if (((flags >>> 3) &&& (1 : W)) == (1 : W)) then (4 : W) else (0 : W)) &&& (281474976706560 : W) = (0 : W) := by
            split <;> rfl
          have hz_ap : (((if ((flags &&& (1 : W)) == (0 : W)) then (2 : W) else (0 : W)) ||| ((flags >>> 2) &&& (1 : W))) <<< 6) &&& (281474976706560 : W) = (0 : W) := by
            rcases bv_and_one_cases (flags >>> 2) with hu | hu <;> rw [hu] <;> split <;> rfl
          have hz_ng : (if (((flags >>> 2) &&& (1 : W)) == (1 : W)) then (2048 : W) else (0 : W)) &&& (281474976706560 : W) = (0 : W) := by
            split <;> rfl
          have hz_pxn : (if ((((flags >>> 2) &&& (1 : W)) == (1 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (9007199254740992 : W) else (0 : W)) &&& (281474976706560 : W) = (0 : W) := by
            split <;> rfl
          have hz_uxn : (if ((((flags >>> 2) &&& (1 : W)) == (0 : W)) || ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W)))) then (18014398509481984 : W) else (0 : W)) &&& (281474976706560 : W) = (0 : W) := by
            split <;> rfl
          simp only [BitVec.and_or_distrib_right, hm_id, hz_base, hz_attr, hz_ap, hz_ng, hz_pxn, hz_uxn]
          simp
        exact (.intro hlow (.intro hnz (.intro hnt (.intro hcls hphys))))
      rw [hdx] at henc; simp only [reduceIte] at henc; cases henc; exact absurd rfl hne3
    rw [hbp] at henc; simp only [reduceIte] at henc; cases henc; exact absurd rfl hne2
  rw [hwx] at henc; simp only [reduceIte] at henc; cases henc; exact absurd rfl hne3

/-- **A64-C6 (`a64_pte_tombstone` & `a64_pte_classify` Strict Pairwise Disjointness)**:
invalid (`0`), moved-tombstone (`a64_pte_tombstone = 1 << 55`), and valid mapped L3 pages
(`(pte &&& 3) = 3`) are strictly pairwise disjoint and uniquely characterized by `a64_pte_classify`. -/
theorem capstone_a64_pte_tombstone_and_classify_disjoint (pte : W) : a64_pte_tombstone = some (36028797018963968 : W) /\
    a64_pte_classify (0 : W) = some (0 : W) /\ a64_pte_classify (36028797018963968 : W) = some (-2 : W) /\
    (a64_pte_classify pte = some (0 : W) <-> pte = (0 : W)) /\ (a64_pte_classify pte = some (-2 : W) <-> pte =
    (36028797018963968 : W)) /\ (a64_pte_classify pte = some (1 : W) <-> (pte &&& (3 : W)) = (3 : W)) := by
  refine (.intro rfl (.intro rfl (.intro rfl (.intro ?_ (.intro ?_ ?_))))); constructor; intro h; unfold
      a64_pte_classify at h; (cases h0 : (pte == (0 : W))); rw [h0] at h; simp only
      [Bool.false_eq_true, reduceIte] at h; (cases ht : (pte == (36028797018963968 : W))); rw [ht] at h; simp only
      [Bool.false_eq_true, reduceIte] at h; (cases hv : ((pte &&& (3 : W)) == (3 : W)) <;> (rw [hv] at h; simp at h));
      rw [ht] at h; simp at h; exact of_decide_eq_true (by simpa using h0); intro h; subst h; rfl; constructor; intro h;
      unfold a64_pte_classify at h; (cases h0 : (pte == (0 : W))); rw [h0] at h; simp only
      [Bool.false_eq_true, reduceIte] at h; (cases ht : (pte == (36028797018963968 : W))); rw [ht] at h; simp only
      [Bool.false_eq_true, reduceIte] at h; (cases hv : ((pte &&& (3 : W)) == (3 : W)) <;> (rw [hv] at h; simp at h));
      exact of_decide_eq_true (by simpa using ht); rw [h0] at h; simp at h; intro h; subst h; rfl; constructor; intro h;
      unfold a64_pte_classify at h; (cases h0 : (pte == (0 : W))); rw [h0] at h; simp only
      [Bool.false_eq_true, reduceIte] at h; (cases ht : (pte == (36028797018963968 : W))); rw [ht] at h; simp only
      [Bool.false_eq_true, reduceIte] at h; (cases hv : ((pte &&& (3 : W)) == (3 : W))); rw [hv] at h; simp at h; exact
      of_decide_eq_true (by simpa using hv); rw [ht] at h; simp at h; rw [h0] at h; simp at h; intro hv; unfold
      a64_pte_classify; (have hnz : Ne pte (0 : W) := by intro hz; rw [hz] at hv; exact absurd hv (by decide));
      (have hnt : Ne pte (36028797018963968 : W) := by intro ht; rw [ht] at hv; exact absurd hv (by decide)); have
      hz' : (pte == (0 : W)) = false := (beq_eq_false_iff _ _).mpr hnz; have ht' : (pte == (36028797018963968 : W)) =
      false := (beq_eq_false_iff _ _).mpr hnt; rw [hz', ht', hv]; simp only [Bool.false_eq_true, beq_self_eq_true,
      reduceIte]

/-- **A64-C7 (`a64_pte_encode` Strict W^X, PXN/UXN & User `nG` Enforcement)**:
every valid PTE emitted by `a64_pte_encode phys flags` (`pte != -2`, `pte != -3`) enforces:
1. Writable (`w = 1`) or Device (`dev = 1`) sets BOTH `PXN` (bit 53) and `UXN` (bit 54).
2. User (`u = 1`) sets `PXN` (bit 53) and `nG` (bit 11).
3. Kernel (`u = 0`) sets `UXN` (bit 54). -/
theorem capstone_a64_pte_wx_xn_enforced (phys flags pte : W) (henc : a64_pte_encode phys flags = some pte)
    (hne2 : Ne pte (-2 : W)) (hne3 : Ne pte (-3 : W)) : (((flags &&& (1 : W)) = (1 : W) \/ ((flags >>> 3) &&& (1 : W)) =
    (1 : W)) -> (pte &&& (27021597764222976 : W)) = (27021597764222976 : W)) /\ (((flags >>> 2) &&& (1 : W)) =
    (1 : W) -> (pte &&& (9007199254743040 : W)) = (9007199254743040 : W)) /\ (((flags >>> 2) &&& (1 : W)) = (0 : W) ->
    (pte &&& (18014398509481984 : W)) = (18014398509481984 : W)) := by
  unfold a64_pte_encode at henc; (cases hwx : ((flags &&& (3 : W)) == (3 : W))); rw [hwx] at henc; simp only
      [Bool.false_eq_true, reduceIte] at henc; have hwx_ne : Ne (flags &&& (3 : W)) (3 : W) := (beq_eq_false_iff _ _).mp
      hwx; (cases hbp : (BitVec.slt phys (0 : W) || (((phys >>> 48) != (0 : W)) ||
      ((phys &&& (4095 : W)) != (0 : W))))); rw [hbp] at henc; simp only [Bool.false_eq_true, reduceIte] at henc;
      (cases hdx : (((flags >>> 3) &&& (1 : W)) == (1 : W) && (((flags >>> 1) &&& (1 : W)) != (0 : W)))); rw
      [hdx] at henc; simp only [Bool.false_eq_true, reduceIte] at henc; (cases henc); have
      hw_imp_x0 : (flags &&& (1 : W)) = (1 : W) -> ((flags >>> 1) &&& (1 : W)) = (0 : W) := by
    intro hw1; rcases bv_and_one_cases (flags >>> 1) with hx0 | hx1; exact hx0; exfalso; apply hwx_ne
    apply BitVec.eq_of_getElem_eq; intro i hi; rw [BitVec.getElem_and]; by_cases h0 : i = 0; subst h0
    have hb0 : (flags &&& (1 : W))[0] = (1 : W)[0] := congrArg (fun v => v[0]) hw1; rw [BitVec.getElem_and] at hb0
    (have h10 : (1 : W)[0] = true := by rw [BitVec.getElem_eq_testBit_toNat]; decide); rw [h10, Bool.and_true] at hb0
    rw [hb0, Bool.true_and]; by_cases h1 : i = 1; subst h1
    have hb1 : ((flags >>> 1) &&& (1 : W))[0] = (1 : W)[0] := congrArg (fun v => v[0]) hx1
    rw [BitVec.getElem_and, BitVec.getElem_ushiftRight] at hb1
    (have h10 : (1 : W)[0] = true := by rw [BitVec.getElem_eq_testBit_toNat]; decide); rw [h10, Bool.and_true] at hb1
    (have hf1 : flags[1] = true := by simpa using hb1); rw [hf1, Bool.true_and]; have h3z : (3 : W)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]; have h3 : (3 : W).toNat = 3 := rfl; rw [h3]
      exact Nat.testBit_lt_two_pow (by
        (have h4 : 3 < 2 ^ 2 := by decide); exact Nat.lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h3z]; simp
  refine (.intro ?_ (.intro ?_ ?_)); intro hwd
  have hbit : ((((flags >>> 1) &&& (1 : W)) == (0 : W)) || (((flags >>> 3) &&& (1 : W)) == (1 : W))) = true := by
    rcases hwd with hw1 | hd1; rw [hw_imp_x0 hw1]; simp only [beq_self_eq_true, Bool.true_or]
    rw [hd1]; simp only [beq_self_eq_true, Bool.or_true]
  rw [hbit]; simp only [Bool.or_true, reduceIte]; apply BitVec.eq_of_getElem_eq; intro i hi; rw [BitVec.getElem_and]
  by_cases h53 : i = 53; subst h53; simp [BitVec.getElem_or]; by_cases h54 : i = 54; subst h54; simp [BitVec.getElem_or]
  have hm0 : (27021597764222976 : W)[i] = false := by
    have hsplit : (27021597764222976 : W) = ((9007199254740992 : W) ||| (18014398509481984 : W)) := rfl
    rw [hsplit, BitVec.getElem_or, BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
    have hv1 : (9007199254740992 : W).toNat = 2 ^ 53 := rfl; have hv2 : (18014398509481984 : W).toNat = 2 ^ 54 := rfl
    rw [hv1, hv2, Nat.testBit_two_pow, Nat.testBit_two_pow]; simp [Ne.symm h53, Ne.symm h54]
  rw [hm0]; simp; intro hu1; simp only [hu1, beq_self_eq_true, Bool.true_or, reduceIte]; apply BitVec.eq_of_getElem_eq;
      intro i hi; rw [BitVec.getElem_and]; by_cases h11 : i = 11; subst h11; simp [BitVec.getElem_or]; by_cases
      h53 : i = 53; subst h53; simp [BitVec.getElem_or]; have hm0 : (9007199254743040 : W)[i] = false := by
    have hsplit : (9007199254743040 : W) = ((2048 : W) ||| (9007199254740992 : W)) := rfl
    rw [hsplit, BitVec.getElem_or, BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
    have hv1 : (2048 : W).toNat = 2 ^ 11 := rfl; have hv2 : (9007199254740992 : W).toNat = 2 ^ 53 := rfl
    rw [hv1, hv2, Nat.testBit_two_pow, Nat.testBit_two_pow]; simp [Ne.symm h11, Ne.symm h53]
  rw [hm0]; simp; intro hu0; simp only [hu0, beq_self_eq_true, Bool.true_or, reduceIte]
  apply BitVec.eq_of_getElem_eq; intro i hi; rw [BitVec.getElem_and]; by_cases h54 : i = 54
  subst h54; simp [BitVec.getElem_or]; have hm0 : (18014398509481984 : W)[i] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]; have hv : (18014398509481984 : W).toNat = 2 ^ 54 := rfl; rw [hv]
    rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h54)
  rw [hm0]; simp; rw [hdx] at henc; simp only [reduceIte] at henc; cases henc; exact absurd rfl hne3
  rw [hbp] at henc; simp only [reduceIte] at henc; cases henc; exact absurd rfl hne2
  rw [hwx] at henc; simp only [reduceIte] at henc; cases henc; exact absurd rfl hne3

/-! ## Section 11: CAPSTONE-A64-V1 Pure State-Machine & Extracted PTE Algebraic Proofs (A64-C8..C11) -/

/-- Pure state-machine record modeling one `AOSFLR1` floor mirror slot (abstracts mirror validity,
sequence number, and floor version; hardware VirtIO-MMIO flush/barrier ordering is outside this model). -/
structure A64FloorMirror where
  valid    : Bool
  seq      : Nat
  floorVer : Nat
  deriving DecidableEq

/-- Pure functional selector matching the `a64_floor_read_dual` selection rule:
returns `none` if both mirrors are invalid or if both are valid with equal `seq` and differing
sector bytes (`sameBytes = false`, `NEG-3b`); otherwise returns the valid mirror with highest `seq`. -/
def a64FloorSelect (m0 m1 : A64FloorMirror) (sameBytes : Bool) : Option (Nat × Nat) :=
  if !m0.valid && !m1.valid then none
  else if m0.valid && m1.valid then
    if m0.seq == m1.seq && !sameBytes then none
    else if m1.seq > m0.seq then some (m1.seq, m1.floorVer)
    else some (m0.seq, m0.floorVer)
  else if m0.valid then some (m0.seq, m0.floorVer)
  else some (m1.seq, m1.floorVer)

/-- Pure functional transition modeling an inactive-mirror update: writes a valid record
`(curSeq + 1, newVer)` strictly to the inactive mirror while leaving the active mirror unchanged. -/
def a64FloorCommitStep (activeIs1 : Bool) (m0 m1 : A64FloorMirror) (curSeq newVer : Nat) :
    A64FloorMirror × A64FloorMirror :=
  let nextRec : A64FloorMirror := { valid := true, seq := curSeq + 1, floorVer := newVer }
  if activeIs1 then (nextRec, m1) else (m0, nextRec)

/-- **A64-C8 (`AOSFLR1` Pure Dual-Mirror Selection & Monotonic Step Model)**:
proves pure state-machine invariants over `a64FloorSelect` and `a64FloorCommitStep` (does not
model C memory layout or hardware VirtIO-MMIO flush barriers):
1. Equal-`seq` differing bytes (`NEG-3b`) evaluates to `none`.
2. Both mirrors invalid evaluates to `none`.
3. Under the three modeled inactive-mirror outcomes (invalid, updated to `(act.seq + 1, newVer)`,
   or older `inact'.seq < act.seq`), `a64FloorSelect` yields `oldVer` or `newVer` with `oldVer <= v`.
4. After `a64FloorCommitStep` with `oldVer <= newVer`, `a64FloorSelect` yields `(act.seq + 1, newVer)`. -/
theorem capstone_a64_aosflr1_mirror_model_monotonic
    (m0 m1 : A64FloorMirror) (activeIs1 : Bool) (oldVer newVer : Nat) (hmono : oldVer ≤ newVer) :
    (m0.valid = true → m1.valid = true → m0.seq = m1.seq → a64FloorSelect m0 m1 false = none) ∧
    (m0.valid = false → m1.valid = false → a64FloorSelect m0 m1 true = none) ∧
    (∀ (act inact' : A64FloorMirror) (sameB : Bool),
      act.valid = true → act.floorVer = oldVer →
      (inact'.valid = false ∨
        (inact'.valid = true ∧ inact'.seq = act.seq + 1 ∧ inact'.floorVer = newVer) ∨
        (inact'.valid = true ∧ inact'.seq < act.seq)) →
      ∃ s v, a64FloorSelect act inact' sameB = some (s, v) ∧ (v = oldVer ∨ v = newVer) ∧ oldVer ≤ v) ∧
    (let act := if activeIs1 then m1 else m0
     act.valid = true → act.floorVer = oldVer →
     let p := a64FloorCommitStep activeIs1 m0 m1 act.seq newVer
     a64FloorSelect p.1 p.2 false = some (act.seq + 1, newVer) ∧ oldVer ≤ newVer) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv0 hv1 hseq
    unfold a64FloorSelect
    simp [hv0, hv1, hseq]
  · intro hv0 hv1
    unfold a64FloorSelect
    simp [hv0, hv1]
  · intro act inact' sameB hactv hactver hcase
    rcases hcase with hinv | ⟨hv', hseq', hver'⟩ | ⟨hv', hlt'⟩
    · refine ⟨act.seq, oldVer, ?_, Or.inl rfl, Nat.le_refl oldVer⟩
      unfold a64FloorSelect
      simp [hactv, hinv, hactver]
    · refine ⟨act.seq + 1, newVer, ?_, Or.inr rfl, hmono⟩
      unfold a64FloorSelect
      have hne : (act.seq == act.seq + 1) = false := by
        simp [beq_eq_false_iff_ne]
      have hgt : act.seq + 1 > act.seq := Nat.lt_succ_self act.seq
      simp [hactv, hv', hseq', hver', hne, hgt]
    · refine ⟨act.seq, oldVer, ?_, Or.inl rfl, Nat.le_refl oldVer⟩
      unfold a64FloorSelect
      have hne : (act.seq == inact'.seq) = false := by
        simp [beq_eq_false_iff_ne]
        omega
      have hng : ¬(inact'.seq > act.seq) := by omega
      simp [hactv, hv', hactver, hne, hng]
  · dsimp only
    intro hactv hactver
    cases activeIs1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hactv hactver ⊢
      unfold a64FloorCommitStep a64FloorSelect
      have hne : (m0.seq == m0.seq + 1) = false := by simp [beq_eq_false_iff_ne]
      have hgt : m0.seq + 1 > m0.seq := Nat.lt_succ_self m0.seq
      simp [hactv, hne, hgt, hmono]
    · simp only [↓reduceIte] at hactv hactver ⊢
      unfold a64FloorCommitStep a64FloorSelect
      have hne : (m1.seq + 1 == m1.seq) = false := by simp [beq_eq_false_iff_ne]
      have hng : ¬(m1.seq > m1.seq + 1) := by omega
      simp [hactv, hne, hng, hmono]

/-- **A64-C9 (Extracted `a64_pte_*` Three-State Classification Algebraic Disjointness)**:
proves directly over the extracted Typed Alien-S leaves `a64_pte_encode`, `a64_pte_tombstone`,
and `a64_pte_classify` that valid encoded PTEs, zero (`0`), and the tombstone (`1 << 55`) are
strictly pairwise distinct, uniquely classified as `1`, `0`, and `-2`, and that the tombstone
never has valid-page low bits `0b11` (algebraic leaf invariant only; EL1 Break-Before-Make
`DSB`/`TLBI`/`ISB` hardware ordering in `mmu_a64.c` is not modeled or proven here). -/
theorem capstone_a64_pte_classify_states_disjoint (phys flags pte tomb : W) (henc : a64_pte_encode phys flags = some
    pte) (hne2 : Ne pte (-2 : W)) (hne3 : Ne pte (-3 : W)) (htomb : a64_pte_tombstone = some tomb) : a64_pte_classify
    pte = some (1 : W) /\ a64_pte_classify (0 : W) = some (0 : W) /\ a64_pte_classify tomb = some (-2 : W) /\ Ne pte
    (0 : W) /\ Ne pte tomb /\ Ne tomb (0 : W) /\ Ne (tomb &&& (3 : W)) (3 : W) := by
  have hrt := capstone_a64_pte_encode_roundtrip_valid phys flags pte henc hne2 hne3
  have hdis := capstone_a64_pte_tombstone_and_classify_disjoint pte
  (have hteq : tomb = (36028797018963968 : W) := by rw [hdis.1] at htomb; exact Option.some.inj htomb.symm); subst hteq
  refine (.intro hrt.2.2.2.1 (.intro hdis.2.1 (.intro hdis.2.2.1 (.intro hrt.2.1 (.intro hrt.2.2.1 (.intro ?_ ?_))))))
  (iterate 2 decide)

/-- Pure state-machine record modeling a domain slot lifecycle (`0 = DS_FREE`, `1 = DS_RUNNABLE`,
`2 = DS_RUNNING`, `3 = DS_BLOCKED`, `4 = DS_DYING`). -/
structure A64DomSlot where
  used     : Bool
  dState   : Nat
  domGen   : Nat
  critical : Bool
  readyVer : Nat
  deriving DecidableEq

/-- Pure functional model of the single-slot Cut-1 transition predicate. -/
def a64Cut1EndLocked (s : A64DomSlot) (expectedGen : Nat) : Bool × A64DomSlot :=
  if expectedGen == 0 then (false, s)
  else if !s.used || s.domGen != expectedGen then (false, s)
  else if s.dState == 1 || s.dState == 2 || s.dState == 3 then
    (true, { s with dState := 4 })
  else (false, s)

/-- Pure functional model of Cut-2 slot reset (`DS_FREE`, `used = false`, `domGen = 0`). -/
def a64Cut2Free (s : A64DomSlot) : A64DomSlot :=
  { s with used := false, dState := 0, domGen := 0, readyVer := 0 }

/-- Pure functional model of bounded 52-bit monotonic generation allocation on slot respawn. -/
def a64RespawnSlot (nextGen : Nat) (isCrit : Bool) : Option (A64DomSlot × Nat) :=
  if nextGen == 0 || nextGen ≥ 4503599627370496 then none
  else some ({ used := true, dState := 1, domGen := nextGen, critical := isCrit, readyVer := 0 }, nextGen + 1)

/-- **A64-C10 (Pure Arithmetic ASID Injectivity & Sequential Slot-Generation State Model)**:
proves pure arithmetic and sequential state-machine properties over `A64DomSlot` (does not model
SMP spinlock interleavings or C pointer aliasing):
1. `slot + 1` for `slot < 16` is non-zero (disjoint from idle ASID 0), `< 256`, and injective.
2. Sequential Cut-1 idempotence: once `a64Cut1EndLocked s g = (true, s1)`, a second call returns
   `(false, s1)`.
3. After `a64Cut2Free`, `a64Cut1EndLocked` returns `(false, _)` for every `g`.
4. For any `oldGen < nextGen`, `a64RespawnSlot` yields `s3.domGen != oldGen`, advances `nextGen`
   by 1, and `a64Cut1EndLocked s3 oldGen` returns `(false, s3)`. -/
theorem capstone_a64_slot_asid_gen_model_aba : (forall slot1 slot2 : Nat, slot1 < 16 -> slot2 < 16 -> Ne (slot1 + 1)
    0 /\ slot1 + 1 < 256 /\ (slot1 + 1 = slot2 + 1 -> slot1 = slot2)) /\ (forall (s s1 : A64DomSlot) (g g' : Nat),
    a64Cut1EndLocked s g = (true, s1) -> a64Cut1EndLocked s1 g' = (false, s1)) /\ (forall (s : A64DomSlot) (g : Nat),
    a64Cut1EndLocked (a64Cut2Free s) g = (false, a64Cut2Free s)) /\ (forall (oldGen nextGen nextGen' : Nat)
    (isCrit : Bool) (s3 : A64DomSlot), oldGen < nextGen -> a64RespawnSlot nextGen isCrit = some (s3, nextGen') -> Ne
    s3.domGen oldGen /\ nextGen' = nextGen + 1 /\ a64Cut1EndLocked s3 oldGen = (false, s3)) := by
  refine (.intro ?_ (.intro ?_ (.intro ?_ ?_))); intro slot1 slot2 h1 h2; omega; intro s s1 g g' hcut
  unfold a64Cut1EndLocked at hcut; split at hcut; (cases hcut); split at hcut; (cases hcut); split at hcut
  have hs1 : s1 = { s with dState := 4 } := (Prod.mk.inj hcut).2.symm; subst hs1; unfold a64Cut1EndLocked; split; rfl
  split; rfl; simp; (cases hcut); intro s g; unfold a64Cut2Free a64Cut1EndLocked; split; rfl; simp
  intro oldGen nextGen nextGen' isCrit s3 hlt hsp; unfold a64RespawnSlot at hsp; split at hsp; (iterate 2 cases hsp)
  refine (.intro (by dsimp only; omega) (.intro rfl ?_)); unfold a64Cut1EndLocked; split; rfl
  (have hne : (nextGen != oldGen) = true := by simp [bne_iff_ne]; omega); simp [hne]

/-- Pure boolean admission predicate modeling the floor-advance precondition (`health = 1` live,
`health = 2` degraded, valid floor, strict SVN advance, and live ready critical services). -/
def a64FloorAdvanceAdmit (health : Nat) (floorValid : Bool) (floorVer aosu1Svn : Nat)
    (blk files : A64DomSlot) : Bool :=
  (health == 1) && floorValid && (aosu1Svn > floorVer) &&
  blk.used && (blk.dState == 1 || blk.dState == 2 || blk.dState == 3) && (blk.readyVer > 0) &&
  files.used && (files.dState == 1 || files.dState == 2 || files.dState == 3) && (files.readyVer > 0)

/-- Pure functional step combining `a64Cut1EndLocked` with critical-service health degradation. -/
def a64Cut1WithHealth (s : A64DomSlot) (expectedGen health : Nat) : Bool × A64DomSlot × Nat :=
  let r := a64Cut1EndLocked s expectedGen
  if r.1 && s.critical then (true, r.2, 2) else (r.1, r.2, health)

/-- **A64-C11 (Pure Floor-Advance Admission & Critical-Degradation Predicate Invariant)**:
proves pure boolean predicate properties over `a64Cut1WithHealth` and `a64FloorAdvanceAdmit`
(does not model concurrent lock interleavings):
1. When `s.critical = true` and `a64Cut1WithHealth` transitions `s`, the resulting health is `2`
   and `a64FloorAdvanceAdmit` evaluates to `false`.
2. When `aosu1Svn <= floorVer` (`NEG-3d`), `a64FloorAdvanceAdmit` evaluates to `false`.
3. Whenever `a64FloorAdvanceAdmit = true`, health is `1`, floor is valid, `floorVer < aosu1Svn`,
   and both critical slots are `used`, in state `{1, 2, 3}`, with `readyVer > 0`. -/
theorem capstone_a64_floor_admit_predicate_sound : (forall (s s' : A64DomSlot) (g health health' floorVer
    aosu1Svn : Nat) (fv : Bool) (blk files : A64DomSlot), s.critical = true -> a64Cut1WithHealth s g health =
    (true, s', health') -> health' = 2 /\ a64FloorAdvanceAdmit health' fv floorVer aosu1Svn blk files = false) /\
    (forall (health floorVer aosu1Svn : Nat) (fv : Bool) (blk files : A64DomSlot), aosu1Svn <= floorVer ->
    a64FloorAdvanceAdmit health fv floorVer aosu1Svn blk files = false) /\ (forall (health floorVer aosu1Svn : Nat)
    (fv : Bool) (blk files : A64DomSlot), a64FloorAdvanceAdmit health fv floorVer aosu1Svn blk files = true -> health =
    1 /\ fv = true /\ floorVer < aosu1Svn /\ blk.used = true /\ (blk.dState = 1 \/ blk.dState = 2 \/ blk.dState = 3) /\
    0 < blk.readyVer /\ files.used = true /\ (files.dState = 1 \/ files.dState = 2 \/ files.dState = 3) /\ 0 <
    files.readyVer) := by
  refine (.intro ?_ (.intro ?_ ?_)); intro s s' g health health' floorVer aosu1Svn fv blk files hcrit hcut
  unfold a64Cut1WithHealth at hcut; dsimp only at hcut; cases hr : (a64Cut1EndLocked s g).1
  rw [hr] at hcut; simp at hcut; rw [hr, hcrit] at hcut; simp at hcut; cases hcut; rename_i _ xq33942; subst xq33942
  exact (.intro rfl (by unfold a64FloorAdvanceAdmit; simp)); intro health floorVer aosu1Svn fv blk files hle
  unfold a64FloorAdvanceAdmit; (have hng : Not (aosu1Svn > floorVer) := by omega); simp [hng]
  intro health floorVer aosu1Svn fv blk files hadm; unfold a64FloorAdvanceAdmit at hadm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hadm
  cases hadm; rename_i xq33943 hfr; cases xq33943; rename_i xq33944 hfs; cases xq33944; rename_i xq33945 hfu; cases
      xq33945; rename_i xq33946 hbr; cases xq33946; rename_i xq33947 hbs; cases xq33947; rename_i xq33948 hbu; cases
      xq33948; rename_i xq33949 hlt; cases xq33949; rename_i h1 hfv
  refine (.intro h1 (.intro hfv (.intro hlt (.intro hbu (.intro ?_ (.intro hbr (.intro hfu (.intro ?_ hfr))))))))
  rcases hbs with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
  rcases hfs with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)

/-! ## Section 12: C11 AlienFS Store-Fence & Information-Flow Decision Model (`cap_v21_afs_flow_admit`) -/

/-- **C11.1 (`cap_v21_afs_flow_admit` Full Soundness)**:
over the extracted pure decision-model leaf (`--strict-unpriv` MIR-verified on x86-64 and AArch64),
modeling `docs/ALIEN-FS-HW-STORAGE-DESIGN.md` Section 2.2 store-fence / client-op gating
(`kcapstone_afs.inc` `afs_client_admit_locked`) and `docs/ALIEN-FS-PROVEN-ACCESS-DESIGN.md`
Section 3.1 write-down prohibition (`file_cls >= hwm_cls`), sink-mask confinement, and monotone
reply taint fold (explicitly the write-down / sink-confinement / store-fence half, not full Rule
A3(a)-(d)): any admitted result (`= some r` with `0 <= r.toInt`) forces `args.len >= 88`,
`hw_frozen = 0`, bounded domain/op/classes (`0 <= op <= 5`, `0 <= hwm_cls, file_cls <= 3`), full
canonical AlienFS sink bounds (`0 <= allowed_sinks, req_sink <= 63`, including `63` valid), live
`files_gen >= 1`, exact `cap_gen = files_gen`, `aosk_bitmap_ready = 1` AND `store_fenced = 0` on
ALL client ops READ/WRITE/LIST/STAT (`1 <= op_kind <= 4`; MOUNT `0` and FENCE `5` remain outside
the client-op gate for store bootstrap/recovery and halt fencing), sink-mask confinement
`(req_sink &&& ~~~allowed_sinks) = 0`, write-down prohibition (`op_kind = 2 -> hwm_cls <= file_cls`),
and monotone reply taint fold (`max(hwm_cls, file_cls)` on READ, `hwm_cls` otherwise). -/
theorem capstone_c11_afs_flow_admit_sound (args : Slice) (r : W) (h : cap_v21_afs_flow_admit args = some r)
    (hnn : (0 : Int) <= r.toInt) : (88 : Int) <= args.len.toInt /\ exists dom_id op_kind hwm_cls file_cls allowed_sinks
    req_sink store_fenced aosk_bitmap_ready files_gen cap_gen hw_frozen : W, args.load (0 : W) 0 8 = some dom_id /\
    args.load (8 : W) 0 8 = some op_kind /\ args.load (16 : W) 0 8 = some hwm_cls /\ args.load (24 : W) 0 8 = some
    file_cls /\ args.load (32 : W) 0 8 = some allowed_sinks /\ args.load (40 : W) 0 8 = some req_sink /\ args.load
    (48 : W) 0 8 = some store_fenced /\ args.load (56 : W) 0 8 = some aosk_bitmap_ready /\ args.load (64 : W) 0 8 = some
    files_gen /\ args.load (72 : W) 0 8 = some cap_gen /\ args.load (80 : W) 0 8 = some hw_frozen /\ hw_frozen =
    (0 : W) /\ (0 : Int) <= dom_id.toInt /\ (0 : Int) <= op_kind.toInt /\ op_kind.toInt <= 5 /\ (0 : Int) <=
    hwm_cls.toInt /\ hwm_cls.toInt <= 3 /\ (0 : Int) <= file_cls.toInt /\ file_cls.toInt <= 3 /\ (0 : Int) <=
    allowed_sinks.toInt /\ allowed_sinks.toInt <= 63 /\ (0 : Int) <= req_sink.toInt /\ req_sink.toInt <= 63 /\
    (1 : Int) <= files_gen.toInt /\ cap_gen = files_gen /\ (((1 : Int) <= op_kind.toInt /\ op_kind.toInt <= 4) ->
    aosk_bitmap_ready = (1 : W)) /\ (((1 : Int) <= op_kind.toInt /\ op_kind.toInt <= 4) -> store_fenced = (0 : W)) /\
    (req_sink &&& (~~~allowed_sinks)) = (0 : W) /\ (op_kind = (2 : W) -> hwm_cls.toInt <= file_cls.toInt) /\
    (op_kind = (1 : W) -> r = (if BitVec.slt hwm_cls file_cls then file_cls else hwm_cls)) /\
    (Ne op_kind (1 : W) -> r = hwm_cls) := by
  (have hm1 : Not ((0 : Int) <= (-1 : W).toInt) := by decide); unfold cap_v21_afs_flow_admit at h; dsimp only at h
  refine if_eq_some_elim h (fun _ h => ?_) (fun hlen h => ?_); cases h; exact absurd hnn hm1
  . have hlen_ge : (88 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
    (revert h; refine bind_some_elim fun dom_id h0 h => ?_); revert h; refine bind_some_elim fun op_kind h8 h => ?_
    (revert h; refine bind_some_elim fun hwm_cls h16 h => ?_); revert h; refine bind_some_elim fun file_cls h24 h => ?_
    revert h; refine bind_some_elim fun allowed_sinks h32 h => ?_
    revert h; refine bind_some_elim fun req_sink h40 h => ?_
    revert h; refine bind_some_elim fun store_fenced h48 h => ?_
    (revert h; refine bind_some_elim fun aosk_bm h56 h => ?_); revert h; refine bind_some_elim fun files_gen h64 h => ?_
    (revert h; refine bind_some_elim fun cap_gen h72 h => ?_); revert h; refine bind_some_elim fun hw_frozen h80 h => ?_
    refine if_eq_some_elim h (fun _ h => ?_) (fun hhwf h => ?_); cases h; exact absurd hnn hm1
    · have hhw0 : hw_frozen = (0 : W) := (bne_eq_false_iff _ _).mp hhwf
      refine if_eq_some_elim h (fun _ h => ?_) (fun hbnd h => ?_); cases h; exact absurd hnn hm1
      · simp only [Bool.or_eq_false_iff, slt_eq_false_iff] at hbnd
        cases hbnd; rename_i hdom0 xq34986; cases xq34986; rename_i hop0 xq34987; cases xq34987; rename_i hop5 xq34988;
            cases xq34988; rename_i hhwm0 xq34989; cases xq34989; rename_i hhwm3 xq34990; cases xq34990; rename_i hfcls0
            xq34991; cases xq34991; rename_i hfcls3 xq34992; cases xq34992; rename_i hall0 xq34993; cases xq34993;
            rename_i hall63 xq34994; cases xq34994; rename_i hreq0 xq34995; cases xq34995; rename_i hreq63 hfgen1
        refine if_eq_some_elim h (fun _ h => ?_) (fun hgen h => ?_); cases h; exact absurd hnn hm1
        · have hgen_eq : cap_gen = files_gen := (bne_eq_false_iff _ _).mp hgen
          refine if_eq_some_elim h (fun _ h => ?_) (fun hbm h => ?_); cases h; exact absurd hnn hm1
          . refine if_eq_some_elim h (fun _ h => ?_) (fun hsf h => ?_); cases h; exact absurd hnn hm1
            . refine if_eq_some_elim h (fun _ h => ?_) (fun hmask h => ?_); cases h; exact absurd hnn hm1
              · have hmask0 : (req_sink &&& (~~~allowed_sinks)) = (0 : W) := (bne_eq_false_iff _ _).mp hmask
                refine if_eq_some_elim h (fun _ h => ?_) (fun hdn h => ?_); cases h; exact absurd hnn hm1
                . have hbm_imp : ((1 : Int) <= op_kind.toInt /\ op_kind.toInt <= 4) -> aosk_bm = (1 : W) := by
                    intro xq35120; cases xq35120; rename_i hge1 hle4
                    have hs1 : BitVec.sle (1 : W) op_kind = true := (sle_eq_true_iff _ _).mpr hge1
                    have hs4 : BitVec.sle op_kind (4 : W) = true := (sle_eq_true_iff _ _).mpr hle4
                    rw [hs1, hs4, Bool.true_and, Bool.true_and] at hbm; exact (bne_eq_false_iff _ _).mp hbm
                  have hsf_imp : ((1 : Int) <= op_kind.toInt /\ op_kind.toInt <= 4) -> store_fenced = (0 : W) := by
                    intro xq35121; cases xq35121; rename_i hge1 hle4
                    have hs1 : BitVec.sle (1 : W) op_kind = true := (sle_eq_true_iff _ _).mpr hge1
                    have hs4 : BitVec.sle op_kind (4 : W) = true := (sle_eq_true_iff _ _).mpr hle4
                    rw [hs1, hs4, Bool.true_and, Bool.true_and] at hsf; exact (bne_eq_false_iff _ _).mp hsf
                  have hdn_imp : op_kind = (2 : W) -> hwm_cls.toInt <= file_cls.toInt := by
                    intro hop2; subst hop2; simp only [beq_self_eq_true, Bool.true_and] at hdn
                    exact (slt_eq_false_iff file_cls hwm_cls).mp hdn
                  have hr_rd : op_kind = (1 : W) -> r = (if BitVec.slt hwm_cls file_cls then file_cls else hwm_cls) :=
                      by
                    intro hop1; subst hop1; simp only [beq_self_eq_true, reduceIte] at h; split at h
                    rename_i hlt; simp only [hlt, reduceIte]; exact (Option.some.inj h).symm; rename_i hlt
                    have hlf : BitVec.slt hwm_cls file_cls = false := (not_eq_true_iff _).mp hlt
                    simp only [hlf, Bool.false_eq_true, reduceIte]; exact (Option.some.inj h).symm
                  have hr_oth : Ne op_kind (1 : W) -> r = hwm_cls := by
                    intro hne; have hbf : (op_kind == (1 : W)) = false := (beq_eq_false_iff _ _).mpr hne
                    rw [hbf] at h; simp only [Bool.false_eq_true, reduceIte] at h; exact (Option.some.inj h).symm
                  exact ⟨hlen_ge, dom_id, op_kind, hwm_cls, file_cls, allowed_sinks, req_sink,
                    store_fenced, aosk_bm, files_gen, cap_gen, hw_frozen,
                    h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80,
                    hhw0, hdom0, hop0, hop5, hhwm0, hhwm3, hfcls0, hfcls3, hall0, hall63,
                    hreq0, hreq63, hfgen1, hgen_eq, hbm_imp, hsf_imp, hmask0, hdn_imp, hr_rd, hr_oth⟩

/-- **C11.2 (`hw_frozen` Fail-Closed)**:
any non-zero `hw_frozen` denies admission (`r.toInt < 0`). -/
theorem capstone_c11_afs_flow_hw_frozen_denies (args : Slice) (hwf r : W) (hhw : args.load (80 : W) 0 8 = some hwf)
    (hne : Ne hwf (0 : W)) (h : cap_v21_afs_flow_admit args = some r) : r.toInt < 0 := by
  by_cases hnn : (0 : Int) <= r.toInt; match (capstone_c11_afs_flow_admit_sound args r h hnn).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
      (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))))) =>
    have hb10 := hb.2.2.2.2.2.2.2.2.2.2; have h80 := hb10.1; have hhw0 := hb10.2.1; rw [hhw] at h80; cases h80
    exact absurd hhw0 hne
  omega

/-- **C11.3 (`store_fenced` Fail-Closed on ALL Client Ops `1..4`)**:
mirroring `afs_client_admit_locked` (`if (afs_halted()) return AOS_EAGAIN;`) in `kcapstone_afs.inc`
(`docs/ALIEN-FS-HW-STORAGE-DESIGN.md` Section 2.2), whenever `1 <= op.toInt <= 4`
(`op ∈ {1=READ, 2=WRITE, 3=LIST, 4=STAT}`) and `store_fenced != 0`, `cap_v21_afs_flow_admit args`
unconditionally returns `some (-1)` (only `MOUNT=0` and `FENCE=5` remain outside the client-op
fence gate for store bootstrap/recovery and halt fencing). -/
theorem capstone_c11_afs_flow_store_fenced_denies_client_ops (args : Slice) (op sf : W)
    (hop : args.load (8 : W) 0 8 = some op) (hge1 : (1 : Int) <= op.toInt) (hle4 : op.toInt <= 4)
    (hsf : args.load (48 : W) 0 8 = some sf) (hne : Ne sf (0 : W)) : cap_v21_afs_flow_admit args = some (-1 : W) := by
  unfold cap_v21_afs_flow_admit; cases hlen : BitVec.slt args.len (88 : W)
  have hlen_ge : (88 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  have xq35122 := slice_load8_some_of_le args (0 : W) (by decide) (by change (0 : Int) + 8 <= _; omega); cases xq35122;
      rename_i d0 h0
  have xq35123 := slice_load8_some_of_le args (16 : W) (by decide) (by change (16 : Int) + 8 <= _; omega); cases
      xq35123; rename_i d16 h16
  have xq35124 := slice_load8_some_of_le args (24 : W) (by decide) (by change (24 : Int) + 8 <= _; omega); cases
      xq35124; rename_i d24 h24
  have xq35125 := slice_load8_some_of_le args (32 : W) (by decide) (by change (32 : Int) + 8 <= _; omega); cases
      xq35125; rename_i d32 h32
  have xq35126 := slice_load8_some_of_le args (40 : W) (by decide) (by change (40 : Int) + 8 <= _; omega); cases
      xq35126; rename_i d40 h40
  have xq35127 := slice_load8_some_of_le args (56 : W) (by decide) (by change (56 : Int) + 8 <= _; omega); cases
      xq35127; rename_i d56 h56
  have xq35128 := slice_load8_some_of_le args (64 : W) (by decide) (by change (64 : Int) + 8 <= _; omega); cases
      xq35128; rename_i d64 h64
  have xq35129 := slice_load8_some_of_le args (72 : W) (by decide) (by change (72 : Int) + 8 <= _; omega); cases
      xq35129; rename_i d72 h72
  have xq35130 := slice_load8_some_of_le args (80 : W) (by decide) (by change (80 : Int) + 8 <= _; omega); cases
      xq35130; rename_i d80 h80
  have hs1 : BitVec.sle (1 : W) op = true := (sle_eq_true_iff _ _).mpr hge1
  have hs4 : BitVec.sle op (4 : W) = true := (sle_eq_true_iff _ _).mpr hle4
  have hsf_t : (sf != (0 : W)) = true := bne_iff_ne.mpr hne
  simp only [Bool.false_eq_true, reduceIte, h0, hop, h16, h24, h32, h40, hsf, h56, h64, h72, h80, Option.bind_some, hs1,
      hs4, hsf_t, Bool.and_self]
  split; rfl; split; rfl; split; rfl; split; (iterate 3 rfl)

/-- **C11.4 (Post-Respawn Stale `files_gen` Denied)**:
whenever `cap_gen != files_gen`, admission is denied (`r.toInt < 0`). -/
theorem capstone_c11_afs_flow_stale_gen_denies (args : Slice) (fgen cgen r : W) (hf : args.load (64 : W) 0 8 = some
    fgen) (hc : args.load (72 : W) 0 8 = some cgen) (hne : Ne cgen fgen) (h : cap_v21_afs_flow_admit args = some r) :
    r.toInt < 0 := by
  by_cases hnn : (0 : Int) <= r.toInt; match (capstone_c11_afs_flow_admit_sound args r h hnn).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
      (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))))) =>
    have hb8 := hb.2.2.2.2.2.2.2.2; have h64 := hb8.1; have h72 := hb8.2.1
    have hgeq := hb8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; (rw [hf] at h64; cases h64); rw [hc] at h72; cases h72
    exact absurd hgeq hne
  omega

/-- **C11.5 (Write-Down Prohibition `file_cls >= hwm_cls`)**:
modeling the write-down prohibition half of `docs/ALIEN-FS-PROVEN-ACCESS-DESIGN.md` Section 3.1
(not full Rule A3(a)-(d)), for EVERY argument slice with `op_kind = 2` (WRITE) and
`file_cls < hwm_cls`, `cap_v21_afs_flow_admit args = some (-1)` unconditionally (even when
`req_sink != 0` or `allowed_sinks = 63`; NO down-flow writes are EVER allowed). -/
theorem capstone_c11_afs_flow_write_no_downflow (args : Slice) (hwm fcls : W) (hop : args.load (8 : W) 0 8 = some
    (2 : W)) (hhwm : args.load (16 : W) 0 8 = some hwm) (hfcls : args.load (24 : W) 0 8 = some fcls)
    (hlt : fcls.toInt < hwm.toInt) : cap_v21_afs_flow_admit args = some (-1 : W) := by
  unfold cap_v21_afs_flow_admit; cases hlen : BitVec.slt args.len (88 : W)
  have hlen_ge : (88 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  have xq35131 := slice_load8_some_of_le args (0 : W) (by decide) (by change (0 : Int) + 8 <= _; omega); cases xq35131;
      rename_i d0 h0
  have xq35132 := slice_load8_some_of_le args (32 : W) (by decide) (by change (32 : Int) + 8 <= _; omega); cases
      xq35132; rename_i d32 h32
  have xq35133 := slice_load8_some_of_le args (40 : W) (by decide) (by change (40 : Int) + 8 <= _; omega); cases
      xq35133; rename_i d40 h40
  have xq35134 := slice_load8_some_of_le args (48 : W) (by decide) (by change (48 : Int) + 8 <= _; omega); cases
      xq35134; rename_i d48 h48
  have xq35135 := slice_load8_some_of_le args (56 : W) (by decide) (by change (56 : Int) + 8 <= _; omega); cases
      xq35135; rename_i d56 h56
  have xq35136 := slice_load8_some_of_le args (64 : W) (by decide) (by change (64 : Int) + 8 <= _; omega); cases
      xq35136; rename_i d64 h64
  have xq35137 := slice_load8_some_of_le args (72 : W) (by decide) (by change (72 : Int) + 8 <= _; omega); cases
      xq35137; rename_i d72 h72
  have xq35138 := slice_load8_some_of_le args (80 : W) (by decide) (by change (80 : Int) + 8 <= _; omega); cases
      xq35138; rename_i d80 h80
  have hslt : BitVec.slt fcls hwm = true := (BitVec.slt_iff_toInt_lt (x := fcls) (y := hwm)).mpr hlt
  simp only [Bool.false_eq_true, reduceIte, h0, hop, hhwm, hfcls, h32, h40, h48, h56, h64, h72, h80, Option.bind_some,
      beq_self_eq_true, hslt, Bool.and_self]
  split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; (iterate 3 rfl)

/-- **C11.6 (Sink-Mask Confinement over Full Canonical Range `0..63`)**:
any admitted flow satisfies `0 <= allowed_sinks <= 63` (including the canonical full mask `63`),
`0 <= req_sink <= 63`, and `(req_sink &&& ~~~allowed_sinks) = 0`. -/
theorem capstone_c11_afs_flow_sink_mask_confined (args : Slice) (r : W) (h : cap_v21_afs_flow_admit args = some r)
    (hnn : (0 : Int) <= r.toInt) : exists allowed_sinks req_sink : W, args.load (32 : W) 0 8 = some allowed_sinks /\
    args.load (40 : W) 0 8 = some req_sink /\ (0 : Int) <= allowed_sinks.toInt /\ allowed_sinks.toInt <= 63 /\
    (0 : Int) <= req_sink.toInt /\ req_sink.toInt <= 63 /\ (req_sink &&& (~~~allowed_sinks)) = (0 : W) := by
  match (capstone_c11_afs_flow_admit_sound args r h hnn).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro allow (.intro req
      (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))))) =>
    have h32 := hb.2.2.2.2.1; have h40 := hb.2.2.2.2.2.1; have hp := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have
        hall0 := hp.1; have hall63 := hp.2.1; have hreq0 := hp.2.2.1; have hreq63 := hp.2.2.2.1; have
        hmask := hp.2.2.2.2.2.2.2.2.1; exact (.intro allow (.intro req (.intro h32
        (.intro h40 (.intro hall0 (.intro hall63 (.intro hreq0 (.intro hreq63 hmask))))))))

/-- **C11.7 (Monotone Reply Taint Fold on READ)**:
any admitted READ (`op_kind = 1`) returns `r = max(hwm_cls, file_cls)` satisfying
`hwm_cls <= r`, `file_cls <= r`, `r = hwm_cls ∨ r = file_cls`, and `r <= 3`. -/
theorem capstone_c11_afs_flow_read_taint_fold_monotone (args : Slice) (hwm fcls r : W)
    (hop : args.load (8 : W) 0 8 = some (1 : W)) (hhwm : args.load (16 : W) 0 8 = some hwm)
    (hfcls : args.load (24 : W) 0 8 = some fcls) (h : cap_v21_afs_flow_admit args = some r)
    (hnn : (0 : Int) <= r.toInt) : hwm.toInt <= r.toInt /\ fcls.toInt <= r.toInt /\ (r = hwm \/ r = fcls) /\ r.toInt <=
    3 := by
  match (capstone_c11_afs_flow_admit_sound args r h hnn).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
      (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))))) =>
    have h8 := hb.2.1; have h16 := hb.2.2.1; have h24 := hb.2.2.2.1; have hp := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have
        hhwm3 := hp.1; have hfcls3 := hp.2.2.1; have hr_rd := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
        (rw [hop] at h8; cases h8); (rw [hhwm] at h16; cases h16); (rw [hfcls] at h24; cases h24); have hreq := hr_rd
        rfl; (cases hlt : BitVec.slt hwm fcls); have hge := (slt_eq_false_iff hwm fcls).mp hlt; rw [hlt] at hreq; simp
        only [Bool.false_eq_true, reduceIte] at hreq; subst hreq; exact (.intro (Int.le_refl _)
        (.intro hge (.intro (Or.inl rfl) hhwm3))); have hlt_i := (BitVec.slt_iff_toInt_lt (x := hwm) (y := fcls)).mp
        hlt; rw [hlt] at hreq; simp only [reduceIte] at hreq; subst hreq; exact (.intro (by omega)
        (.intro (Int.le_refl _) (.intro (Or.inr rfl) hfcls3)))

/-- **C11.8 (`aosk_bitmap_ready != 1` Rejects READ, WRITE, LIST, and STAT)**:
when `op_kind ∈ {1, 2, 3, 4}` (READ, WRITE, LIST, STAT) and `aosk_bitmap_ready != 1` (in particular
`0`), admission is denied (`r.toInt < 0`). MOUNT (`0`) and FENCE (`5`) are intentionally exempt so
store genesis/recovery and store-halt fencing can execute before bitmap readiness. -/
theorem capstone_c11_afs_flow_bitmap_not_ready_denies_rw_list_stat (args : Slice) (op bmr r : W)
    (hop : args.load (8 : W) 0 8 = some op) (hop_data : op = (1 : W) \/ op = (2 : W) \/ op = (3 : W) \/ op = (4 : W))
    (hbm : args.load (56 : W) 0 8 = some bmr) (hne : Ne bmr (1 : W)) (h : cap_v21_afs_flow_admit args = some r) :
    r.toInt < 0 := by
  by_cases hnn : (0 : Int) <= r.toInt; match (capstone_c11_afs_flow_admit_sound args r h hnn).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _
      (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))))) =>
    have h8 := hb.2.1; have h56 := hb.2.2.2.2.2.2.2.1
    have hbm_imp := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hop] at h8; cases h8
    rw [hbm] at h56; cases h56
    have hrange : (1 : Int) <= op.toInt /\ op.toInt <= 4 := by rcases hop_data with rfl | rfl | rfl | rfl <;> decide
    exact absurd (hbm_imp hrange) hne
  omega

/-- **C11.9 (Clean Admission Sufficiency)**:
whenever `args.len >= 88` and all 11 fields satisfy the `docs/ALIEN-FS-HW-STORAGE-DESIGN.md`
Section 2.2 store-fence / client-op gating and `docs/ALIEN-FS-PROVEN-ACCESS-DESIGN.md` Section 3.1
write-down / sink-confinement invariants (including `allowed_sinks = 63` valid, `store_fenced = 0`
and `aosk_bitmap_ready = 1` on client ops `1..4`, and `op_kind = 2 -> hwm_cls <= file_cls`),
`cap_v21_afs_flow_admit args` admits the operation and returns the exact non-negative output class
(`max(hwm_cls, file_cls)` on READ, `hwm_cls` otherwise). -/
theorem capstone_c11_afs_flow_clean_admission_sufficient (args : Slice) (dom_id op_kind hwm_cls file_cls allowed_sinks
    req_sink store_fenced aosk_bm files_gen : W) (hlen : (88 : Int) <= args.len.toInt)
    (h0 : args.load (0 : W) 0 8 = some dom_id) (h8 : args.load (8 : W) 0 8 = some op_kind)
    (h16 : args.load (16 : W) 0 8 = some hwm_cls) (h24 : args.load (24 : W) 0 8 = some file_cls)
    (h32 : args.load (32 : W) 0 8 = some allowed_sinks) (h40 : args.load (40 : W) 0 8 = some req_sink)
    (h48 : args.load (48 : W) 0 8 = some store_fenced) (h56 : args.load (56 : W) 0 8 = some aosk_bm)
    (h64 : args.load (64 : W) 0 8 = some files_gen) (h72 : args.load (72 : W) 0 8 = some files_gen)
    (h80 : args.load (80 : W) 0 8 = some (0 : W)) (hdom0 : (0 : Int) <= dom_id.toInt)
    (hop0 : (0 : Int) <= op_kind.toInt) (hop5 : op_kind.toInt <= 5) (hhwm0 : (0 : Int) <= hwm_cls.toInt)
    (hhwm3 : hwm_cls.toInt <= 3) (hfcls0 : (0 : Int) <= file_cls.toInt) (hfcls3 : file_cls.toInt <= 3)
    (hall0 : (0 : Int) <= allowed_sinks.toInt) (hall63 : allowed_sinks.toInt <= 63)
    (hreq0 : (0 : Int) <= req_sink.toInt) (hreq63 : req_sink.toInt <= 63) (hfgen1 : (1 : Int) <= files_gen.toInt)
    (hbm_ok : ((1 : Int) <= op_kind.toInt /\ op_kind.toInt <= 4) -> aosk_bm = (1 : W))
    (hsf_ok : ((1 : Int) <= op_kind.toInt /\ op_kind.toInt <= 4) -> store_fenced = (0 : W))
    (hmask_ok : (req_sink &&& (~~~allowed_sinks)) = (0 : W)) (hdn_ok : op_kind = (2 : W) -> hwm_cls.toInt <=
    file_cls.toInt) : cap_v21_afs_flow_admit args = some
    (if op_kind == (1 : W) then (if BitVec.slt hwm_cls file_cls then file_cls else hwm_cls) else hwm_cls) := by
  have hlen_f : BitVec.slt args.len (88 : W) = false := (slt_eq_false_iff _ _).mpr hlen
  have hbnd_f : ((BitVec.slt dom_id (0 : W)) || ((BitVec.slt op_kind (0 : W)) ||
      ((BitVec.slt (5 : W) op_kind) || ((BitVec.slt hwm_cls (0 : W)) || ((BitVec.slt (3 : W) hwm_cls) ||
      ((BitVec.slt file_cls (0 : W)) || ((BitVec.slt (3 : W) file_cls) || ((BitVec.slt allowed_sinks (0 : W)) ||
      ((BitVec.slt (63 : W) allowed_sinks) || ((BitVec.slt req_sink (0 : W)) ||
      ((BitVec.slt (63 : W) req_sink) || (BitVec.slt files_gen (1 : W))))))))))))) = false := by
    simp only [Bool.or_eq_false_iff, slt_eq_false_iff]
    exact (.intro hdom0 (.intro hop0 (.intro hop5 (.intro hhwm0 (.intro hhwm3 (.intro hfcls0
        (.intro hfcls3 (.intro hall0 (.intro hall63 (.intro hreq0 (.intro hreq63 hfgen1)))))))))))
  have hbm_f : ((BitVec.sle (1 : W) op_kind) && ((BitVec.sle op_kind (4 : W)) && (aosk_bm != (1 : W)))) = false := by
    by_cases hr : (1 : Int) <= op_kind.toInt /\ op_kind.toInt <= 4; rw [hbm_ok hr]; simp; by_cases h1 : (1 : Int) <=
        op_kind.toInt; (have hgt4 : (4 : Int) < op_kind.toInt := by omega); have hf4 : BitVec.sle op_kind (4 : W) =
        false := (sle_eq_false_iff _ _).mpr hgt4; rw [hf4]; simp; (have hlt1 : op_kind.toInt < (1 : Int) := by omega);
        have hf1 : BitVec.sle (1 : W) op_kind = false := (sle_eq_false_iff _ _).mpr hlt1; rw [hf1]; simp
  have hsf_f : ((BitVec.sle (1 : W) op_kind) && ((BitVec.sle op_kind (4 : W)) && (store_fenced != (0 : W)))) = false := by
    by_cases hr : (1 : Int) <= op_kind.toInt /\ op_kind.toInt <= 4; rw [hsf_ok hr]; simp; by_cases h1 : (1 : Int) <=
        op_kind.toInt; (have hgt4 : (4 : Int) < op_kind.toInt := by omega); have hf4 : BitVec.sle op_kind (4 : W) =
        false := (sle_eq_false_iff _ _).mpr hgt4; rw [hf4]; simp; (have hlt1 : op_kind.toInt < (1 : Int) := by omega);
        have hf1 : BitVec.sle (1 : W) op_kind = false := (sle_eq_false_iff _ _).mpr hlt1; rw [hf1]; simp
  have hdn_f : ((op_kind == (2 : W)) && (BitVec.slt file_cls hwm_cls)) = false := by
    by_cases h2 : op_kind = (2 : W); have hsf2 : BitVec.slt file_cls hwm_cls = false := (slt_eq_false_iff _ _).mpr
        (hdn_ok h2); rw [hsf2]; simp; rw [(beq_eq_false_iff _ _).mpr h2]; rfl
  unfold cap_v21_afs_flow_admit
  simp only [hlen_f, Bool.false_eq_true, reduceIte, h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80,
      Option.bind_some, bne_self_eq_false, hbnd_f, hbm_f, hsf_f, hmask_ok, hdn_f]
  (cases (op_kind == (1 : W))); rfl; cases (BitVec.slt hwm_cls file_cls) <;> rfl

/-- Concrete valid 11-word slice exercising canonical `allowed_sinks = 63` on WRITE (`hwm = 2, file = 2`). -/
def c11FullMask63WriteArgs : Slice :=
  mkWordSlice (88 : W) (fun i =>
    match i with
    | 0 => (6 : W)   -- dom_id = 6 (alien-pic)
    | 1 => (2 : W)   -- op_kind = 2 (WRITE)
    | 2 => (2 : W)   -- hwm_cls = 2
    | 3 => (2 : W)   -- file_cls = 2 (satisfies write-down prohibition: file_cls >= hwm_cls)
    | 4 => (63 : W)  -- allowed_sinks = 63 (canonical full AlienFS sink mask)
    | 5 => (63 : W)  -- req_sink = 63
    | 6 => (0 : W)   -- store_fenced = 0
    | 7 => (1 : W)   -- aosk_bitmap_ready = 1
    | 8 => (1 : W)   -- files_gen = 1
    | 9 => (1 : W)   -- cap_gen = 1
    | _ => (0 : W))  -- hw_frozen = 0

/-- **C11.10 (Full Mask `63` Admitted & `hwm_cls = 3 -> file_cls = 0` WRITE Always Denied)**:
1. Canonical `allowed_sinks = 63` is cleanly admitted on `c11FullMask63WriteArgs` (`= some 2`).
2. For EVERY slice with `op_kind = 2`, `hwm_cls = 3`, `file_cls = 0`, `cap_v21_afs_flow_admit`
   unconditionally returns `some (-1)` (even with `allowed_sinks = 63` and non-zero `req_sink`). -/
theorem capstone_c11_afs_flow_full_mask_63_and_write_downflow_witness :
    cap_v21_afs_flow_admit c11FullMask63WriteArgs = some (2 : W) ∧
    (∀ args : Slice,
      args.load (8 : W) 0 8 = some (2 : W) →
      args.load (16 : W) 0 8 = some (3 : W) →
      args.load (24 : W) 0 8 = some (0 : W) →
      cap_v21_afs_flow_admit args = some (-1 : W)) :=
  ⟨Eq.refl _,
   fun args hop hhwm hfcls =>
     capstone_c11_afs_flow_write_no_downflow args (3 : W) (0 : W) hop hhwm hfcls (by decide)⟩

/-! ## Section 13: C12 Abstract Whole-OS Provenance Decision Model (`cap_aosw1_snap_admit`) -/

/-- **C12.1 (`cap_aosw1_snap_admit` Full Soundness)**:
over the extracted pure decision-model leaf (`--strict-unpriv` MIR-verified on x86-64 and AArch64),
an abstract whole-OS provenance decision model complementing `tools/os_whole_audit.aln`
(`os-wc-coherent-p` / `os-wc-epoch-step-ok`) and `kkeystore.c`/`ktpm.c` PCR-12 closure invariants
(not mirroring `kcapstone.c`):
admission (`= some 1`) forces `args.len >= 72`, `hw_frozen = 0`, `0 <= prev_gen < snap_gen`,
`(tpm_active != 0 -> pcr12_closed = 1)`, `0 <= taint_cls <= max_allowed_cls <= 3`,
`audit_hash_ok = 1`, and `0 < dom_count`. -/
theorem capstone_c12_aosw1_snap_admit_sound (args : Slice) (h : cap_aosw1_snap_admit args = some (1 : W)) :
    (72 : Int) <= args.len.toInt /\ exists snap_gen prev_gen hw_frozen taint_cls max_allowed_cls tpm_active pcr12_closed
    audit_hash_ok dom_count : W, args.load (0 : W) 0 8 = some snap_gen /\ args.load (8 : W) 0 8 = some prev_gen /\
    args.load (16 : W) 0 8 = some hw_frozen /\ args.load (24 : W) 0 8 = some taint_cls /\ args.load (32 : W) 0 8 = some
    max_allowed_cls /\ args.load (40 : W) 0 8 = some tpm_active /\ args.load (48 : W) 0 8 = some pcr12_closed /\
    args.load (56 : W) 0 8 = some audit_hash_ok /\ args.load (64 : W) 0 8 = some dom_count /\ hw_frozen = (0 : W) /\
    (0 : Int) <= prev_gen.toInt /\ prev_gen.toInt < snap_gen.toInt /\ (Ne tpm_active (0 : W) -> pcr12_closed =
    (1 : W)) /\ (0 : Int) <= taint_cls.toInt /\ taint_cls.toInt <= max_allowed_cls.toInt /\ max_allowed_cls.toInt <=
    3 /\ audit_hash_ok = (1 : W) /\ (0 : Int) < dom_count.toInt := by
  unfold cap_aosw1_snap_admit at h; dsimp only at h; refine if_eq_some_elim h (fun _ h => ?_) (fun hlen h => ?_)
  (cases h); have hlen_ge : (72 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  (revert h; refine bind_some_elim fun snap_gen h0 h => ?_); revert h; refine bind_some_elim fun prev_gen h8 h => ?_
  (revert h; refine bind_some_elim fun hw_frozen h16 h => ?_); revert h; refine bind_some_elim fun taint_cls h24 h => ?_
  (revert h; refine bind_some_elim fun max_cls h32 h => ?_); revert h; refine bind_some_elim fun tpm_act h40 h => ?_
  (revert h; refine bind_some_elim fun pcr12 h48 h => ?_); revert h; refine bind_some_elim fun ahash h56 h => ?_
  (revert h; refine bind_some_elim fun dcnt h64 h => ?_); refine if_eq_some_elim h (fun _ h => ?_) (fun hhwf h => ?_)
  (cases h); have hhw0 : hw_frozen = (0 : W) := (bne_eq_false_iff _ _).mp hhwf
  refine if_eq_some_elim h (fun _ h => ?_) (fun hgen h => ?_); cases h
  simp only [Bool.or_eq_false_iff, slt_eq_false_iff, sle_eq_false_iff] at hgen; cases hgen; rename_i hp0 hgt
  refine if_eq_some_elim h (fun _ h => ?_) (fun htpm h => ?_); cases h
  have htpm_imp : Ne tpm_act (0 : W) -> pcr12 = (1 : W) := by
    intro hne; have hbt : (tpm_act != (0 : W)) = true := bne_iff_ne.mpr hne; rw [hbt, Bool.true_and] at htpm
    exact (bne_eq_false_iff _ _).mp htpm
  refine if_eq_some_elim h (fun _ h => ?_) (fun htc h => ?_); cases h
  simp only [Bool.or_eq_false_iff, slt_eq_false_iff] at htc
  cases htc; rename_i ht0 xq35139; cases xq35139; rename_i _ xq35140; cases xq35140; rename_i _ xq35141; cases xq35141;
      rename_i hm3 htm
  refine if_eq_some_elim h (fun _ h => ?_) (fun hlast _ => ?_); cases h
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff, sle_eq_false_iff] at hlast
  exact (.intro hlen_ge (.intro snap_gen (.intro prev_gen (.intro hw_frozen (.intro taint_cls
      (.intro max_cls (.intro tpm_act (.intro pcr12 (.intro ahash (.intro dcnt (.intro h0
      (.intro h8 (.intro h16 (.intro h24 (.intro h32 (.intro h40 (.intro h48 (.intro h56
      (.intro h64 (.intro hhw0 (.intro hp0 (.intro hgt (.intro htpm_imp (.intro ht0
      (.intro htm (.intro hm3 (.intro hlast.1 hlast.2)))))))))))))))))))))))))))

/-- **C12.2 (Strict Generation Monotonicity / Replay Rejection)**:
any snapshot with `snap_gen <= prev_gen` is rejected (`!= some 1`). -/
theorem capstone_c12_aosw1_strict_gen_monotone (args : Slice) (sg pg : W) (hsg : args.load (0 : W) 0 8 = some sg)
    (hpg : args.load (8 : W) 0 8 = some pg) (hle : sg.toInt <= pg.toInt) : Ne (cap_aosw1_snap_admit args)
    (some (1 : W)) := by
  intro h; match (capstone_c12_aosw1_snap_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h0 := hb.1; have h8 := hb.2.1; have hgt := hb.2.2.2.2.2.2.2.2.2.2.2.1; rw [hsg] at h0; cases h0
    (rw [hpg] at h8; cases h8); omega

/-- **C12.3 (`hw_frozen` Fail-Closed Propagation into Audit Deny)**:
whenever `hw_frozen != 0`, `cap_aosw1_snap_admit` never returns `some 1`. -/
theorem capstone_c12_aosw1_hw_frozen_propagates_deny (args : Slice) (hwf : W) (hhw : args.load (16 : W) 0 8 = some hwf)
    (hne : Ne hwf (0 : W)) : Ne (cap_aosw1_snap_admit args) (some (1 : W)) := by
  intro h; match (capstone_c12_aosw1_snap_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h16 := hb.2.2.1; have hhw0 := hb.2.2.2.2.2.2.2.2.2.1; (rw [hhw] at h16; cases h16); exact absurd hhw0 hne

/-- **C12.4 (TPM PCR-12 Close Necessity)**:
when `tpm_active != 0` and `pcr12_closed != 1` (in particular `pcr12_closed = 0`), provenance
closure is rejected (`!= some 1`). -/
theorem capstone_c12_aosw1_tpm_requires_pcr12_closed (args : Slice) (tpm pcr12 : W)
    (htpm : args.load (40 : W) 0 8 = some tpm) (hpcr : args.load (48 : W) 0 8 = some pcr12) (hact : Ne tpm (0 : W))
    (hopen : Ne pcr12 (1 : W)) : Ne (cap_aosw1_snap_admit args) (some (1 : W)) := by
  intro h; match (capstone_c12_aosw1_snap_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h40 := hb.2.2.2.2.2.1; have h48 := hb.2.2.2.2.2.2.1; have himp := hb.2.2.2.2.2.2.2.2.2.2.2.2.1
    (rw [htpm] at h40; cases h40); (rw [hpcr] at h48; cases h48); exact absurd (himp hact) hopen

/-- **C12.5 (Taint Ceiling Enforcement)**:
whenever `taint_cls > max_allowed_cls`, `cap_aosw1_snap_admit` never returns `some 1`. -/
theorem capstone_c12_aosw1_taint_ceiling_enforced (args : Slice) (tc mc : W) (htc : args.load (24 : W) 0 8 = some tc)
    (hmc : args.load (32 : W) 0 8 = some mc) (hover : mc.toInt < tc.toInt) : Ne (cap_aosw1_snap_admit args)
    (some (1 : W)) := by
  intro h; match (capstone_c12_aosw1_snap_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h24 := hb.2.2.2.1; have h32 := hb.2.2.2.2.1; have hle := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (rw [htc] at h24; cases h24); (rw [hmc] at h32; cases h32); omega

/-- **C12.6 (Audit Digest Integrity Necessity)**:
whenever `audit_hash_ok != 1` (in particular `0`), `cap_aosw1_snap_admit` never returns `some 1`. -/
theorem capstone_c12_aosw1_audit_hash_required (args : Slice) (ah : W) (hah : args.load (56 : W) 0 8 = some ah)
    (hbad : Ne ah (1 : W)) : Ne (cap_aosw1_snap_admit args) (some (1 : W)) := by
  intro h; match (capstone_c12_aosw1_snap_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h56 := hb.2.2.2.2.2.2.2.1; have hah1 := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hah] at h56; cases h56
    exact absurd hah1 hbad

/-- **C12.7 (Non-Empty Domain Table Invariant)**:
whenever `dom_count <= 0` (in particular `0`), `cap_aosw1_snap_admit` never returns `some 1`. -/
theorem capstone_c12_aosw1_nonempty_doms_required (args : Slice) (dc : W) (hdc : args.load (64 : W) 0 8 = some dc)
    (hle : dc.toInt <= 0) : Ne (cap_aosw1_snap_admit args) (some (1 : W)) := by
  intro h; match (capstone_c12_aosw1_snap_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h64 := hb.2.2.2.2.2.2.2.2.1; have hpos := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [hdc] at h64; cases h64
    omega

/-- **C12.8 (Sound Acceptance Sufficiency)**:
whenever `args.len >= 72` and all 9 provenance fields satisfy the admission invariants,
`cap_aosw1_snap_admit args = some 1`. -/
theorem capstone_c12_aosw1_snap_admit_sufficient (args : Slice) (snap_gen prev_gen taint_cls max_cls tpm_act pcr12
    dcnt : W) (hlen : (72 : Int) <= args.len.toInt) (h0 : args.load (0 : W) 0 8 = some snap_gen)
    (h8 : args.load (8 : W) 0 8 = some prev_gen) (h16 : args.load (16 : W) 0 8 = some (0 : W))
    (h24 : args.load (24 : W) 0 8 = some taint_cls) (h32 : args.load (32 : W) 0 8 = some max_cls)
    (h40 : args.load (40 : W) 0 8 = some tpm_act) (h48 : args.load (48 : W) 0 8 = some pcr12)
    (h56 : args.load (56 : W) 0 8 = some (1 : W)) (h64 : args.load (64 : W) 0 8 = some dcnt)
    (hp0 : (0 : Int) <= prev_gen.toInt) (hgt : prev_gen.toInt < snap_gen.toInt) (htpm_ok : Ne tpm_act (0 : W) -> pcr12 =
    (1 : W)) (ht0 : (0 : Int) <= taint_cls.toInt) (htm : taint_cls.toInt <= max_cls.toInt) (hm3 : max_cls.toInt <= 3)
    (hdc : (0 : Int) < dcnt.toInt) : cap_aosw1_snap_admit args = some (1 : W) := by
  have hlen_f : BitVec.slt args.len (72 : W) = false := (slt_eq_false_iff _ _).mpr hlen
  have hgen_f : ((BitVec.slt prev_gen (0 : W)) || (BitVec.sle snap_gen prev_gen)) = false := by
    simp only [Bool.or_eq_false_iff, slt_eq_false_iff, sle_eq_false_iff]; exact (.intro hp0 hgt)
  have htpm_f : ((tpm_act != (0 : W)) && (pcr12 != (1 : W))) = false := by
    by_cases hne : tpm_act = (0 : W); subst hne; rfl; rw [htpm_ok hne]; simp
  have htc_f : ((BitVec.slt taint_cls (0 : W)) || ((BitVec.slt (3 : W) taint_cls) ||
      ((BitVec.slt max_cls (0 : W)) || ((BitVec.slt (3 : W) max_cls) || (BitVec.slt max_cls taint_cls))))) = false := by
    have h0i : (0 : W).toInt = 0 := rfl; have h3i : (3 : W).toInt = 3 := rfl
    simp only [Bool.or_eq_false_iff, slt_eq_false_iff]
    exact (.intro ht0 (.intro (by omega) (.intro (by omega) (.intro hm3 htm))))
  have hdc_f : BitVec.sle dcnt (0 : W) = false := (sle_eq_false_iff _ _).mpr hdc; unfold cap_aosw1_snap_admit
  simp only [hlen_f, Bool.false_eq_true, reduceIte, h0, h8, h16, h24, h32, h40, h48, h56, h64, Option.bind_some,
      bne_self_eq_false, hgen_f, htpm_f, htc_f, hdc_f, Bool.or_self]

/-! ## Section 14: C13 `CAPSTONE-A64-V1` Slot A/B, `AOSFLR1` & Stage-1 DMA Quarantine Decision Models (`cap_a64_boot_admit`, `cap_a64_quarantine_latch`) -/

/-- **C13.1 (`cap_a64_boot_admit` Full Soundness)**:
over the extracted pure decision-model leaf (`--strict-unpriv` MIR-verified on x86-64 and AArch64,
mirroring `unified_a64/kernel_a64.c` and `g_stage1_dma_quarantined` in `virtio_mmio_a64.c`):
admission (`= some 1`) forces `args.len >= 72`, `stage1_dma_faulted = 0` (healthy Stage-1 aperture),
`topo_ok = 1`, `active_slot ∈ {0, 1}`, `slot_sig_ok = 1`, `merkle_ok = 1`, `elf_a64_ok = 1`,
`0 <= floor_svn <= rel_svn`, and `fp_simd_count = 0`. -/
theorem capstone_c13_a64_boot_admit_sound (args : Slice) (h : cap_a64_boot_admit args = some (1 : W)) : (72 : Int) <=
    args.len.toInt /\ exists active_slot slot_sig_ok merkle_ok elf_a64_ok floor_svn rel_svn topo_ok stage1_dma_faulted
    fp_simd_count : W, args.load (0 : W) 0 8 = some active_slot /\ args.load (8 : W) 0 8 = some slot_sig_ok /\ args.load
    (16 : W) 0 8 = some merkle_ok /\ args.load (24 : W) 0 8 = some elf_a64_ok /\ args.load (32 : W) 0 8 = some
    floor_svn /\ args.load (40 : W) 0 8 = some rel_svn /\ args.load (48 : W) 0 8 = some topo_ok /\ args.load (56 : W) 0
    8 = some stage1_dma_faulted /\ args.load (64 : W) 0 8 = some fp_simd_count /\ stage1_dma_faulted = (0 : W) /\
    topo_ok = (1 : W) /\ (active_slot = (0 : W) \/ active_slot = (1 : W)) /\ slot_sig_ok = (1 : W) /\ merkle_ok =
    (1 : W) /\ elf_a64_ok = (1 : W) /\ (0 : Int) <= floor_svn.toInt /\ floor_svn.toInt <= rel_svn.toInt /\
    fp_simd_count = (0 : W) := by
  unfold cap_a64_boot_admit at h; dsimp only at h; refine if_eq_some_elim h (fun _ h => ?_) (fun hlen h => ?_); cases h
  have hlen_ge : (72 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  (revert h; refine bind_some_elim fun slot h0 h => ?_); revert h; refine bind_some_elim fun sig h8 h => ?_
  (revert h; refine bind_some_elim fun mk h16 h => ?_); revert h; refine bind_some_elim fun elf h24 h => ?_
  (revert h; refine bind_some_elim fun fsvn h32 h => ?_); revert h; refine bind_some_elim fun rsvn h40 h => ?_
  (revert h; refine bind_some_elim fun topo h48 h => ?_); revert h; refine bind_some_elim fun quar h56 h => ?_
  (revert h; refine bind_some_elim fun fp h64 h => ?_); refine if_eq_some_elim h (fun _ h => ?_) (fun hq h => ?_)
  (cases h); have hq0 : quar = (0 : W) := (bne_eq_false_iff _ _).mp hq
  refine if_eq_some_elim h (fun _ h => ?_) (fun ht h => ?_); cases h
  have ht1 : topo = (1 : W) := (bne_eq_false_iff _ _).mp ht; refine if_eq_some_elim h (fun _ h => ?_) (fun hsl h => ?_)
  (cases h); simp only [Bool.and_eq_false_iff, bne_eq_false_iff] at hsl
  refine if_eq_some_elim h (fun _ h => ?_) (fun hcry h => ?_); cases h
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff] at hcry
  cases hcry; rename_i hsig1 xq35142; cases xq35142; rename_i hmk1 helf1
  refine if_eq_some_elim h (fun _ h => ?_) (fun hsvn h => ?_); cases h
  simp only [Bool.or_eq_false_iff, slt_eq_false_iff] at hsvn; refine if_eq_some_elim h (fun _ h => ?_) (fun hfp _ => ?_)
  (cases h); have hfp0 : fp = (0 : W) := (bne_eq_false_iff _ _).mp hfp
  exact (.intro hlen_ge (.intro slot (.intro sig (.intro mk (.intro elf (.intro fsvn
      (.intro rsvn (.intro topo (.intro quar (.intro fp (.intro h0 (.intro h8 (.intro h16
      (.intro h24 (.intro h32 (.intro h40 (.intro h48 (.intro h56 (.intro h64 (.intro hq0
      (.intro ht1 (.intro hsl (.intro hsig1 (.intro hmk1 (.intro helf1
      (.intro hsvn.1 (.intro hsvn.2 hfp0)))))))))))))))))))))))))))

/-- **C13.2 (Stage-1 DMA Fault-Quarantine Denial)**:
whenever `stage1_dma_faulted != 0` (matching `g_stage1_dma_quarantined != 0` in `virtio_mmio_a64.c`),
`cap_a64_boot_admit` never returns `some 1`. -/
theorem capstone_c13_a64_dma_quarantine_denies (args : Slice) (q : W) (hq : args.load (56 : W) 0 8 = some q)
    (hne : Ne q (0 : W)) : Ne (cap_a64_boot_admit args) (some (1 : W)) := by
  intro h; match (capstone_c13_a64_boot_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h56 := hb.2.2.2.2.2.2.2.1; have hq0 := hb.2.2.2.2.2.2.2.2.2.1; rw [hq] at h56; cases h56
    exact absurd hq0 hne

/-- **C13.3 (Fail-Closed Topology / INTID Mismatch Denial)**:
whenever `topo_ok != 1`, `cap_a64_boot_admit` never returns `some 1`. -/
theorem capstone_c13_a64_topo_mismatch_denies (args : Slice) (topo : W) (ht : args.load (48 : W) 0 8 = some topo)
    (hne : Ne topo (1 : W)) : Ne (cap_a64_boot_admit args) (some (1 : W)) := by
  intro h; match (capstone_c13_a64_boot_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h48 := hb.2.2.2.2.2.2.1; have ht1 := hb.2.2.2.2.2.2.2.2.2.2.1; rw [ht] at h48; cases h48
    exact absurd ht1 hne

/-- **C13.4 (`AOSFLR1` Anti-Rollback Enforcement)**:
whenever `rel_svn < floor_svn`, `cap_a64_boot_admit` never returns `some 1`. -/
theorem capstone_c13_a64_anti_rollback_denies (args : Slice) (fsvn rsvn : W) (hf : args.load (32 : W) 0 8 = some fsvn)
    (hr : args.load (40 : W) 0 8 = some rsvn) (hlt : rsvn.toInt < fsvn.toInt) : Ne (cap_a64_boot_admit args)
    (some (1 : W)) := by
  intro h; match (capstone_c13_a64_boot_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h32 := hb.2.2.2.2.1; have h40 := hb.2.2.2.2.2.1; have hle := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (rw [hf] at h32; cases h32); (rw [hr] at h40; cases h40); omega

/-- **C13.5 (Invalid Slot Denial)**:
any `active_slot` outside `{0, 1}` (Slot A / Slot B) is rejected (`!= some 1`). -/
theorem capstone_c13_a64_invalid_slot_denies (args : Slice) (slot : W) (hs : args.load (0 : W) 0 8 = some slot)
    (hne0 : Ne slot (0 : W)) (hne1 : Ne slot (1 : W)) : Ne (cap_a64_boot_admit args) (some (1 : W)) := by
  intro h; match (capstone_c13_a64_boot_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h0 := hb.1; have hsl := hb.2.2.2.2.2.2.2.2.2.2.2.1; (rw [hs] at h0; cases h0); rcases hsl with h0' | h1'
    exact absurd h0' hne0; exact absurd h1' hne1

/-- **C13.6 (Signature, Merkle & `EM_AARCH64` ELF Necessity)**:
if any of `slot_sig_ok`, `merkle_ok`, or `elf_a64_ok` is not `1`, boot is denied (`!= some 1`). -/
theorem capstone_c13_a64_crypto_and_elf_required (args : Slice) (sig mk elf : W) (hsig : args.load (8 : W) 0 8 = some
    sig) (hmk : args.load (16 : W) 0 8 = some mk) (helf : args.load (24 : W) 0 8 = some elf)
    (hbad : Ne sig (1 : W) \/ Ne mk (1 : W) \/ Ne elf (1 : W)) : Ne (cap_a64_boot_admit args) (some (1 : W)) := by
  intro h; match (capstone_c13_a64_boot_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h8 := hb.2.1; have h16 := hb.2.2.1; have h24 := hb.2.2.2.1; have hp := hb.2.2.2.2.2.2.2.2.2.2.2.2
    have hs1 := hp.1; have hm1 := hp.2.1; have he1 := hp.2.2.1; (rw [hsig] at h8; cases h8); rw [hmk] at h16; cases h16
    (rw [helf] at h24; cases h24); rcases hbad with h1 | h2 | h3; exact absurd hs1 h1; exact absurd hm1 h2
    exact absurd he1 h3

/-- **C13.7 (Zero FP/SIMD Invariant Necessity)**:
any non-zero `fp_simd_count` denies boot (`!= some 1`). -/
theorem capstone_c13_a64_fp_simd_nonzero_denies (args : Slice) (fp : W) (hfp : args.load (64 : W) 0 8 = some fp)
    (hne : Ne fp (0 : W)) : Ne (cap_a64_boot_admit args) (some (1 : W)) := by
  intro h; match (capstone_c13_a64_boot_admit_sound args h).2 with
  | .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ hb)))))))) =>
    have h64 := hb.2.2.2.2.2.2.2.2.1; have hfp0 := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [hfp] at h64; cases h64
    exact absurd hfp0 hne

/-- **C13.8 (Short Buffer Fail-Closed)**:
any argument buffer shorter than 72 bytes immediately fails closed to `some 0`. -/
theorem capstone_c13_a64_short_slice_denies (args : Slice) (hshort : args.len.toInt < 72) : cap_a64_boot_admit args =
    some (0 : W) := by
  have hlt : BitVec.slt args.len (72 : W) = true := (BitVec.slt_iff_toInt_lt (x := args.len) (y := (72 : W))).mpr hshort
  unfold cap_a64_boot_admit; rw [hlt]; rfl

/-- **C13.9 (Slot A / Slot B Symmetric Admission Sufficiency)**:
whenever `args.len >= 72`, `active_slot ∈ {0, 1}`, and all Stage-1 invariants hold,
BOTH Slot A (`0`) and Slot B (`1`) are symmetrically admitted (`cap_a64_boot_admit args = some 1`). -/
theorem capstone_c13_a64_slot_ab_symmetric_sufficient (args : Slice) (slot fsvn rsvn : W)
    (hlen : (72 : Int) <= args.len.toInt) (hsl : slot = (0 : W) \/ slot = (1 : W))
    (h0 : args.load (0 : W) 0 8 = some slot) (h8 : args.load (8 : W) 0 8 = some (1 : W))
    (h16 : args.load (16 : W) 0 8 = some (1 : W)) (h24 : args.load (24 : W) 0 8 = some (1 : W))
    (h32 : args.load (32 : W) 0 8 = some fsvn) (h40 : args.load (40 : W) 0 8 = some rsvn)
    (h48 : args.load (48 : W) 0 8 = some (1 : W)) (h56 : args.load (56 : W) 0 8 = some (0 : W))
    (h64 : args.load (64 : W) 0 8 = some (0 : W)) (hf0 : (0 : Int) <= fsvn.toInt)
    (hge : fsvn.toInt <= rsvn.toInt) : cap_a64_boot_admit args = some (1 : W) := by
  have hlen_f : BitVec.slt args.len (72 : W) = false := (slt_eq_false_iff _ _).mpr hlen
  have hsl_f : ((slot != (0 : W)) && (slot != (1 : W))) = false := by rcases hsl with rfl | rfl <;> rfl
  have hsvn_f : ((BitVec.slt fsvn (0 : W)) || (BitVec.slt rsvn fsvn)) = false := by
    simp only [Bool.or_eq_false_iff, slt_eq_false_iff]; exact (.intro hf0 hge)
  unfold cap_a64_boot_admit
  simp only [hlen_f, Bool.false_eq_true, reduceIte, h0, h8, h16, h24, h32, h40, h48, h56, h64, Option.bind_some,
      bne_self_eq_false, hsl_f, hsvn_f, Bool.or_self]

/-- **C13.10 (Permanent Stage-1 DMA Quarantine Latch Irreversibility)**:
once `prev_faulted != 0` (fault-quarantined aperture after VirtIO probe timeout / ring-ID mismatch /
reset failure), `cap_a64_quarantine_latch` ALWAYS returns `some 1` for EVERY `fault_event`
(including `fault_event = 0`), proving genuine monotonic permanence. -/
theorem capstone_c13_quarantine_latch_irreversible (latch_args : Slice) (prev_faulted : W)
    (hlen : (16 : Int) <= latch_args.len.toInt) (hprev : latch_args.load (0 : W) 0 8 = some prev_faulted)
    (hfaulted : Ne prev_faulted (0 : W)) : cap_a64_quarantine_latch latch_args = some (1 : W) := by
  have hlen_f : BitVec.slt latch_args.len (16 : W) = false := (slt_eq_false_iff _ _).mpr hlen
  have xq35143 := slice_load8_some_of_le latch_args (8 : W) (by decide) (by change (8 : Int) + 8 <= _; omega); cases
      xq35143; rename_i fe hfe
  have hpf : (prev_faulted != (0 : W)) = true := bne_iff_ne.mpr hfaulted; unfold cap_a64_quarantine_latch
  simp only [hlen_f, Bool.false_eq_true, reduceIte, hprev, hfe, Option.bind_some, hpf, Bool.true_or]

/-- **C13.11 (Two-Step Quarantine Latch -> Boot Denial Composition)**:
composing `cap_a64_quarantine_latch` across any fault event (`fault_event1 != 0`), then any
subsequent transition (even with `fault_event2 = 0`), and feeding the latched output into
`cap_a64_boot_admit` (`stage1_dma_faulted` at byte offset 56) unconditionally guarantees
`q1 = 1`, `q2 = 1`, and `cap_a64_boot_admit boot_args = some 0` (boot denied). -/
theorem capstone_c13_quarantine_latch_blocks_boot (latch1 latch2 boot_args : Slice) (fe1 q1 q2 : W)
    (hlen1 : (16 : Int) <= latch1.len.toInt) (hfe1 : latch1.load (8 : W) 0 8 = some fe1) (hfe1_nz : Ne fe1 (0 : W))
    (hl1 : cap_a64_quarantine_latch latch1 = some q1) (hlen2 : (16 : Int) <= latch2.len.toInt)
    (hprev2 : latch2.load (0 : W) 0 8 = some q1) (hl2 : cap_a64_quarantine_latch latch2 = some q2)
    (hboot_q : boot_args.load (56 : W) 0 8 = some q2) : q1 = (1 : W) /\ q2 = (1 : W) /\ cap_a64_boot_admit boot_args =
    some (0 : W) := by
  have hlen1_f : BitVec.slt latch1.len (16 : W) = false := (slt_eq_false_iff _ _).mpr hlen1
  have xq35144 := slice_load8_some_of_le latch1 (0 : W) (by decide) (by change (0 : Int) + 8 <= _; omega); cases
      xq35144; rename_i p1 hp1
  have hfe1_b : (fe1 != (0 : W)) = true := bne_iff_ne.mpr hfe1_nz; unfold cap_a64_quarantine_latch at hl1
  simp only [hlen1_f, Bool.false_eq_true, reduceIte, hp1, hfe1, Option.bind_some, hfe1_b, Bool.or_true] at hl1
  have hq1 : q1 = (1 : W) := (Option.some.inj hl1).symm; subst hq1
  have hq2_eq := capstone_c13_quarantine_latch_irreversible latch2 (1 : W) hlen2 hprev2 (by decide); rw [hq2_eq] at hl2
  have hq2 : q2 = (1 : W) := (Option.some.inj hl2).symm; subst hq2; refine (.intro rfl (.intro rfl ?_))
  unfold cap_a64_boot_admit; cases hbl : BitVec.slt boot_args.len (72 : W)
  have hbl_ge : (72 : Int) <= boot_args.len.toInt := (slt_eq_false_iff _ _).mp hbl
  have xq35145 := slice_load8_some_of_le boot_args (0 : W) (by decide) (by change (0 : Int) + 8 <= _; omega); cases
      xq35145; rename_i b0 hb0
  have xq35146 := slice_load8_some_of_le boot_args (8 : W) (by decide) (by change (8 : Int) + 8 <= _; omega); cases
      xq35146; rename_i b8 hb8
  have xq35147 := slice_load8_some_of_le boot_args (16 : W) (by decide) (by change (16 : Int) + 8 <= _; omega); cases
      xq35147; rename_i b16 hb16
  have xq35148 := slice_load8_some_of_le boot_args (24 : W) (by decide) (by change (24 : Int) + 8 <= _; omega); cases
      xq35148; rename_i b24 hb24
  have xq35149 := slice_load8_some_of_le boot_args (32 : W) (by decide) (by change (32 : Int) + 8 <= _; omega); cases
      xq35149; rename_i b32 hb32
  have xq35150 := slice_load8_some_of_le boot_args (40 : W) (by decide) (by change (40 : Int) + 8 <= _; omega); cases
      xq35150; rename_i b40 hb40
  have xq35151 := slice_load8_some_of_le boot_args (48 : W) (by decide) (by change (48 : Int) + 8 <= _; omega); cases
      xq35151; rename_i b48 hb48
  have xq35152 := slice_load8_some_of_le boot_args (64 : W) (by decide) (by change (64 : Int) + 8 <= _; omega); cases
      xq35152; rename_i b64 hb64
  simp only [Bool.false_eq_true, reduceIte, hb0, hb8, hb16, hb24, hb32, hb40, hb48, hboot_q, hb64, Option.bind_some]
  (iterate 2 rfl)

/-! ## C14: Dynamic `alien-pkg` Admission Proofs (`cap_dyn_pkg_admit`) -/

/-- **C14.1 (Short Slice Fail-Closed)**: `cap_dyn_pkg_admit` denies any slice `< 80` bytes. -/
theorem capstone_c14_short_slice_denied (args : Slice) (hlen : args.len.toInt < 80) : cap_dyn_pkg_admit args = some
    (0 : W) := by
  have hlt : BitVec.slt args.len (80 : W) = true := by rw [BitVec.slt_eq_decide]; exact decide_eq_true hlen
  unfold cap_dyn_pkg_admit; simp only [hlt, reduceIte]

/-- **C14.2 (Hardware Frozen Fail-Closed)**: `cap_dyn_pkg_admit` denies whenever `hw_frozen != 0`. -/
theorem capstone_c14_hw_frozen_denied (args : Slice) (hwf : W) (hhwf : args.load (64 : W) 0 8 = some hwf)
    (hnz : Ne hwf (0 : W)) : cap_dyn_pkg_admit args = some (0 : W) := by
  unfold cap_dyn_pkg_admit; cases hlen : BitVec.slt args.len (80 : W)
  have hge : (80 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  have xq35153 := slice_load8_some_of_le args (0 : W) (by decide) (by change (0 : Int) + 8 <= _; omega); cases xq35153;
      rename_i b0 hb0
  have xq35154 := slice_load8_some_of_le args (8 : W) (by decide) (by change (8 : Int) + 8 <= _; omega); cases xq35154;
      rename_i b8 hb8
  have xq35155 := slice_load8_some_of_le args (16 : W) (by decide) (by change (16 : Int) + 8 <= _; omega); cases
      xq35155; rename_i b16 hb16
  have xq35156 := slice_load8_some_of_le args (24 : W) (by decide) (by change (24 : Int) + 8 <= _; omega); cases
      xq35156; rename_i b24 hb24
  have xq35157 := slice_load8_some_of_le args (32 : W) (by decide) (by change (32 : Int) + 8 <= _; omega); cases
      xq35157; rename_i b32 hb32
  have xq35158 := slice_load8_some_of_le args (40 : W) (by decide) (by change (40 : Int) + 8 <= _; omega); cases
      xq35158; rename_i b40 hb40
  have xq35159 := slice_load8_some_of_le args (48 : W) (by decide) (by change (48 : Int) + 8 <= _; omega); cases
      xq35159; rename_i b48 hb48
  have xq35160 := slice_load8_some_of_le args (56 : W) (by decide) (by change (56 : Int) + 8 <= _; omega); cases
      xq35160; rename_i b56 hb56
  have xq35161 := slice_load8_some_of_le args (72 : W) (by decide) (by change (72 : Int) + 8 <= _; omega); cases
      xq35161; rename_i b72 hb72
  have hne : (hwf != (0 : W)) = true := bne_iff_ne.mpr hnz
  simp only [Bool.false_eq_true, reduceIte, hb0, hb8, hb16, hb24, hb32, hb40, hb48, hb56, hhwf, hb72, Option.bind_some,
      hne]
  rfl

/-- **C14.3 (Signature / Merkle / AOSW4 Binding Required)**: missing signature, Merkle, or AOSW4 bind denies. -/
theorem capstone_c14_sig_or_merkle_or_aosw_denied (args : Slice) (sig_ok merkle_ok aosw_ok : W)
    (hsig : args.load (0 : W) 0 8 = some sig_ok) (hmerkle : args.load (8 : W) 0 8 = some merkle_ok)
    (haosw : args.load (72 : W) 0 8 = some aosw_ok) (hbad : Ne sig_ok (1 : W) \/ Ne merkle_ok (1 : W) \/ Ne aosw_ok
    (1 : W)) : cap_dyn_pkg_admit args = some (0 : W) := by
  unfold cap_dyn_pkg_admit; cases hlen : BitVec.slt args.len (80 : W)
  have hge : (80 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  have xq35162 := slice_load8_some_of_le args (16 : W) (by decide) (by change (16 : Int) + 8 <= _; omega); cases
      xq35162; rename_i b16 hb16
  have xq35163 := slice_load8_some_of_le args (24 : W) (by decide) (by change (24 : Int) + 8 <= _; omega); cases
      xq35163; rename_i b24 hb24
  have xq35164 := slice_load8_some_of_le args (32 : W) (by decide) (by change (32 : Int) + 8 <= _; omega); cases
      xq35164; rename_i b32 hb32
  have xq35165 := slice_load8_some_of_le args (40 : W) (by decide) (by change (40 : Int) + 8 <= _; omega); cases
      xq35165; rename_i b40 hb40
  have xq35166 := slice_load8_some_of_le args (48 : W) (by decide) (by change (48 : Int) + 8 <= _; omega); cases
      xq35166; rename_i b48 hb48
  have xq35167 := slice_load8_some_of_le args (56 : W) (by decide) (by change (56 : Int) + 8 <= _; omega); cases
      xq35167; rename_i b56 hb56
  have xq35168 := slice_load8_some_of_le args (64 : W) (by decide) (by change (64 : Int) + 8 <= _; omega); cases
      xq35168; rename_i b64 hb64
  have hor : ((sig_ok != (1 : W)) || ((merkle_ok != (1 : W)) || (aosw_ok != (1 : W)))) = true := by
    rcases hbad with h | h | h; simp only [bne_iff_ne.mpr h, Bool.true_or]
    simp only [bne_iff_ne.mpr h, Bool.true_or, Bool.or_true]; simp only [bne_iff_ne.mpr h, Bool.or_true]
  simp only [Bool.false_eq_true, reduceIte, hsig, hmerkle, hb16, hb24, hb32, hb40, hb48, hb56, hb64, haosw,
      Option.bind_some, hor]
  (cases (b64 != (0 : W)) <;> rfl); rfl

/-- **C14.4 (SVN Rollback Denied)**: `pkg_svn < floor_svn` or `floor_svn < 0` unconditionally denies. -/
theorem capstone_c14_svn_rollback_denied (args : Slice) (pkg_svn floor_svn : W) (hps : args.load (16 : W) 0 8 = some
    pkg_svn) (hfs : args.load (24 : W) 0 8 = some floor_svn) (hbad : floor_svn.toInt < 0 \/ pkg_svn.toInt <
    floor_svn.toInt) : cap_dyn_pkg_admit args = some (0 : W) := by
  unfold cap_dyn_pkg_admit; cases hlen : BitVec.slt args.len (80 : W)
  have hge : (80 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  have xq35169 := slice_load8_some_of_le args (0 : W) (by decide) (by change (0 : Int) + 8 <= _; omega); cases xq35169;
      rename_i b0 hb0
  have xq35170 := slice_load8_some_of_le args (8 : W) (by decide) (by change (8 : Int) + 8 <= _; omega); cases xq35170;
      rename_i b8 hb8
  have xq35171 := slice_load8_some_of_le args (32 : W) (by decide) (by change (32 : Int) + 8 <= _; omega); cases
      xq35171; rename_i b32 hb32
  have xq35172 := slice_load8_some_of_le args (40 : W) (by decide) (by change (40 : Int) + 8 <= _; omega); cases
      xq35172; rename_i b40 hb40
  have xq35173 := slice_load8_some_of_le args (48 : W) (by decide) (by change (48 : Int) + 8 <= _; omega); cases
      xq35173; rename_i b48 hb48
  have xq35174 := slice_load8_some_of_le args (56 : W) (by decide) (by change (56 : Int) + 8 <= _; omega); cases
      xq35174; rename_i b56 hb56
  have xq35175 := slice_load8_some_of_le args (64 : W) (by decide) (by change (64 : Int) + 8 <= _; omega); cases
      xq35175; rename_i b64 hb64
  have xq35176 := slice_load8_some_of_le args (72 : W) (by decide) (by change (72 : Int) + 8 <= _; omega); cases
      xq35176; rename_i b72 hb72
  have hor : (BitVec.slt floor_svn (0 : W) || BitVec.slt pkg_svn floor_svn) = true := by
    rcases hbad with h | h
    have ht : BitVec.slt floor_svn (0 : W) = true := by rw [BitVec.slt_eq_decide]; exact decide_eq_true h
    simp only [ht, Bool.true_or]
    have ht : BitVec.slt pkg_svn floor_svn = true := by rw [BitVec.slt_eq_decide]; exact decide_eq_true h
    simp only [ht, Bool.or_true]
  simp only [Bool.false_eq_true, reduceIte, hb0, hb8, hps, hfs, hb32, hb40, hb48, hb56, hb64, hb72, Option.bind_some,
      hor]
  (cases (b64 != (0 : W)) <;> cases ((b0 != (1 : W)) || ((b8 != (1 : W)) || (b72 != (1 : W)))) <;> rfl); rfl

/-- **C14.5 (Unauthorized Capability Denied)**: any requested capability bit outside `policy_allowed_caps` denies. -/
theorem capstone_c14_unauth_cap_denied (args : Slice) (req_caps allowed_caps : W) (hreq : args.load (32 : W) 0 8 = some
    req_caps) (hall : args.load (40 : W) 0 8 = some allowed_caps) (hunauth : Ne (req_caps &&& (~~~allowed_caps))
    (0 : W)) : cap_dyn_pkg_admit args = some (0 : W) := by
  unfold cap_dyn_pkg_admit; cases hlen : BitVec.slt args.len (80 : W)
  . have hge : (80 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
    have xq35193 := slice_load8_some_of_le args (0 : W) (by decide) (by change (0 : Int) + 8 <= _; omega); cases
        xq35193; rename_i b0 hb0
    have xq35194 := slice_load8_some_of_le args (8 : W) (by decide) (by change (8 : Int) + 8 <= _; omega); cases
        xq35194; rename_i b8 hb8
    have xq35195 := slice_load8_some_of_le args (16 : W) (by decide) (by change (16 : Int) + 8 <= _; omega); cases
        xq35195; rename_i b16 hb16
    have xq35196 := slice_load8_some_of_le args (24 : W) (by decide) (by change (24 : Int) + 8 <= _; omega); cases
        xq35196; rename_i b24 hb24
    have xq35197 := slice_load8_some_of_le args (48 : W) (by decide) (by change (48 : Int) + 8 <= _; omega); cases
        xq35197; rename_i b48 hb48
    have xq35198 := slice_load8_some_of_le args (56 : W) (by decide) (by change (56 : Int) + 8 <= _; omega); cases
        xq35198; rename_i b56 hb56
    have xq35199 := slice_load8_some_of_le args (64 : W) (by decide) (by change (64 : Int) + 8 <= _; omega); cases
        xq35199; rename_i b64 hb64
    have xq35200 := slice_load8_some_of_le args (72 : W) (by decide) (by change (72 : Int) + 8 <= _; omega); cases
        xq35200; rename_i b72 hb72
    have hne : ((req_caps &&& (~~~allowed_caps)) != (0 : W)) = true := bne_iff_ne.mpr hunauth
    simp only [Bool.false_eq_true, reduceIte, hb0, hb8, hb16, hb24, hreq, hall, hb48, hb56, hb64, hb72,
        Option.bind_some, hne, Bool.or_true]
    cases (b64 != (0 : W)) <;> cases ((b0 != (1 : W)) || ((b8 != (1 : W)) || (b72 != (1 : W)))) <;>
      cases (BitVec.slt b24 (0 : W) || BitVec.slt b16 b24) <;> rfl
  rfl

/-- **C14.6 (Classification Escalation Denied)**: `pkg_cls > max_dom_cls` denies. -/
theorem capstone_c14_cls_escalation_denied (args : Slice) (pkg_cls max_cls : W) (hp : args.load (48 : W) 0 8 = some
    pkg_cls) (hm : args.load (56 : W) 0 8 = some max_cls) (hesc : max_cls.toInt < pkg_cls.toInt) : cap_dyn_pkg_admit
    args = some (0 : W) := by
  unfold cap_dyn_pkg_admit; cases hlen : BitVec.slt args.len (80 : W)
  . have hge : (80 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
    have xq35217 := slice_load8_some_of_le args (0 : W) (by decide) (by change (0 : Int) + 8 <= _; omega); cases
        xq35217; rename_i b0 hb0
    have xq35218 := slice_load8_some_of_le args (8 : W) (by decide) (by change (8 : Int) + 8 <= _; omega); cases
        xq35218; rename_i b8 hb8
    have xq35219 := slice_load8_some_of_le args (16 : W) (by decide) (by change (16 : Int) + 8 <= _; omega); cases
        xq35219; rename_i b16 hb16
    have xq35220 := slice_load8_some_of_le args (24 : W) (by decide) (by change (24 : Int) + 8 <= _; omega); cases
        xq35220; rename_i b24 hb24
    have xq35221 := slice_load8_some_of_le args (32 : W) (by decide) (by change (32 : Int) + 8 <= _; omega); cases
        xq35221; rename_i b32 hb32
    have xq35222 := slice_load8_some_of_le args (40 : W) (by decide) (by change (40 : Int) + 8 <= _; omega); cases
        xq35222; rename_i b40 hb40
    have xq35223 := slice_load8_some_of_le args (64 : W) (by decide) (by change (64 : Int) + 8 <= _; omega); cases
        xq35223; rename_i b64 hb64
    have xq35224 := slice_load8_some_of_le args (72 : W) (by decide) (by change (72 : Int) + 8 <= _; omega); cases
        xq35224; rename_i b72 hb72
    have hgt : BitVec.slt max_cls pkg_cls = true := by rw [BitVec.slt_eq_decide]; exact decide_eq_true hesc
    simp only [Bool.false_eq_true, reduceIte, hb0, hb8, hb16, hb24, hb32, hb40, hp, hm, hb64, hb72, Option.bind_some,
        hgt, Bool.or_true]
    cases (b64 != (0 : W)) <;> cases ((b0 != (1 : W)) || ((b8 != (1 : W)) || (b72 != (1 : W)))) <;>
      cases (BitVec.slt b24 (0 : W) || BitVec.slt b16 b24) <;>
      cases (BitVec.slt b32 (0 : W) || (BitVec.slt b40 (0 : W) || ((b32 &&& ~~~b40) != (0 : W)))) <;> rfl
  rfl

/-- **C14.7 (Admission Soundness / Necessity)**: `cap_dyn_pkg_admit args = some 1` guarantees all
security invariants (slice >= 80 B, healthy hardware, verified signature + Merkle + AOSW4 bind,
monotonic SVN >= floor >= 0, subset capabilities, and bounded classification <= max_dom_cls). -/
theorem capstone_c14_admit_implies_sound (args : Slice) (sig_ok merkle_ok pkg_svn floor_svn req_caps allowed_caps
    pkg_cls max_cls hw_frozen aosw_ok : W) (h0 : args.load (0 : W) 0 8 = some sig_ok)
    (h8 : args.load (8 : W) 0 8 = some merkle_ok) (h16 : args.load (16 : W) 0 8 = some pkg_svn)
    (h24 : args.load (24 : W) 0 8 = some floor_svn) (h32 : args.load (32 : W) 0 8 = some req_caps)
    (h40 : args.load (40 : W) 0 8 = some allowed_caps) (h48 : args.load (48 : W) 0 8 = some pkg_cls)
    (h56 : args.load (56 : W) 0 8 = some max_cls) (h64 : args.load (64 : W) 0 8 = some hw_frozen)
    (h72 : args.load (72 : W) 0 8 = some aosw_ok) (hadm : cap_dyn_pkg_admit args = some (1 : W)) : (80 : Int) <=
    args.len.toInt /\ hw_frozen = (0 : W) /\ sig_ok = (1 : W) /\ merkle_ok = (1 : W) /\ aosw_ok = (1 : W) /\
    (0 : Int) <= floor_svn.toInt /\ floor_svn.toInt <= pkg_svn.toInt /\ (req_caps &&& (~~~allowed_caps)) = (0 : W) /\
    (0 : Int) <= pkg_cls.toInt /\ pkg_cls.toInt <= max_cls.toInt /\ max_cls.toInt <= 3 := by
  unfold cap_dyn_pkg_admit at hadm; cases hlen : BitVec.slt args.len (80 : W)
  have hge : (80 : Int) <= args.len.toInt := (slt_eq_false_iff _ _).mp hlen
  simp only [hlen, Bool.false_eq_true, reduceIte, h0, h8, h16, h24, h32, h40, h48, h56, h64, h72,
      Option.bind_some] at hadm
  have hhw0 : hw_frozen = (0 : W) := by
    cases h : (hw_frozen == (0 : W))
    have hne : (hw_frozen != (0 : W)) = true := by simp only [bne, h, Bool.not_false]
    (simp only [hne, reduceIte] at hadm; cases hadm); exact eq_of_beq h
  have hhw_f : (hw_frozen != (0 : W)) = false := by simp only [hhw0, bne_self_eq_false]
  simp only [hhw_f, Bool.false_eq_true, reduceIte] at hadm; have hsig1 : sig_ok = (1 : W) := by
    (cases h : (sig_ok == (1 : W))); have hne : (sig_ok != (1 : W)) = true := by simp only [bne, h, Bool.not_false]
    (simp only [hne, Bool.true_or, reduceIte] at hadm; cases hadm); exact eq_of_beq h
  have hmerkle1 : merkle_ok = (1 : W) := by
    cases h : (merkle_ok == (1 : W))
    have hne : (merkle_ok != (1 : W)) = true := by simp only [bne, h, Bool.not_false]
    (simp only [hne, Bool.true_or, Bool.or_true, reduceIte] at hadm; cases hadm); exact eq_of_beq h
  have haosw1 : aosw_ok = (1 : W) := by
    (cases h : (aosw_ok == (1 : W))); have hne : (aosw_ok != (1 : W)) = true := by simp only [bne, h, Bool.not_false]
    (simp only [hne, Bool.or_true, reduceIte] at hadm; cases hadm); exact eq_of_beq h
  have hbind_f : ((sig_ok != (1 : W)) || ((merkle_ok != (1 : W)) || (aosw_ok != (1 : W)))) = false := by
    simp only [hsig1, hmerkle1, haosw1, bne_self_eq_false, Bool.or_false]
  simp only [hbind_f, Bool.false_eq_true, reduceIte] at hadm; have hfl_f : BitVec.slt floor_svn (0 : W) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; simp only [h, Bool.true_or, reduceIte] at hadm; cases hadm
  have hps_f : BitVec.slt pkg_svn floor_svn = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; simp only [h, Bool.or_true, reduceIte] at hadm; cases hadm
  simp only [hfl_f, hps_f, Bool.or_false, Bool.false_eq_true, reduceIte] at hadm
  have hsub : (req_caps &&& (~~~allowed_caps)) = (0 : W) := by
    cases h : ((req_caps &&& (~~~allowed_caps)) == (0 : W))
    have hne : ((req_caps &&& (~~~allowed_caps)) != (0 : W)) = true := by simp only [bne, h, Bool.not_false]
    (simp only [hne, Bool.or_true, reduceIte] at hadm; cases hadm); exact eq_of_beq h
  have hreq_f : BitVec.slt req_caps (0 : W) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; simp only [h, Bool.true_or, reduceIte] at hadm; cases hadm
  have hall_f : BitVec.slt allowed_caps (0 : W) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; simp only [h, Bool.true_or, Bool.or_true, reduceIte] at hadm; cases hadm
  simp only [hreq_f, hall_f, hsub, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, reduceIte] at hadm
  have hp0_f : BitVec.slt pkg_cls (0 : W) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; simp only [h, Bool.true_or, reduceIte] at hadm; cases hadm
  have hm3_f : BitVec.slt (3 : W) max_cls = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; simp only [h, Bool.true_or, Bool.or_true, reduceIte] at hadm; cases hadm
  have hpm_f : BitVec.slt max_cls pkg_cls = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; simp only [h, Bool.or_true, reduceIte] at hadm; cases hadm
  exact (.intro hge (.intro hhw0 (.intro hsig1 (.intro hmerkle1 (.intro haosw1 (.intro ((slt_eq_false_iff _ _).mp hfl_f)
      (.intro ((slt_eq_false_iff _ _).mp hps_f) (.intro hsub (.intro ((slt_eq_false_iff _ _).mp hp0_f)
      (.intro ((slt_eq_false_iff _ _).mp hpm_f) ((slt_eq_false_iff _ _).mp hm3_f)))))))))))
  simp only [hlen, reduceIte] at hadm; cases hadm

/-- **C14.8 (Valid Package Admitted / Sufficiency)**: any well-formed signed, Merkle-verified,
AOSW4-bound package meeting SVN, capability, and classification bounds is admitted (`some 1`). -/
theorem capstone_c14_valid_admitted (args : Slice) (pkg_svn floor_svn req_caps allowed_caps pkg_cls max_cls : W)
    (hlen : (80 : Int) <= args.len.toInt) (h0 : args.load (0 : W) 0 8 = some (1 : W))
    (h8 : args.load (8 : W) 0 8 = some (1 : W)) (h16 : args.load (16 : W) 0 8 = some pkg_svn)
    (h24 : args.load (24 : W) 0 8 = some floor_svn) (h32 : args.load (32 : W) 0 8 = some req_caps)
    (h40 : args.load (40 : W) 0 8 = some allowed_caps) (h48 : args.load (48 : W) 0 8 = some pkg_cls)
    (h56 : args.load (56 : W) 0 8 = some max_cls) (h64 : args.load (64 : W) 0 8 = some (0 : W))
    (h72 : args.load (72 : W) 0 8 = some (1 : W)) (hfl : (0 : Int) <= floor_svn.toInt)
    (hps : floor_svn.toInt <= pkg_svn.toInt) (hreq0 : (0 : Int) <= req_caps.toInt)
    (hall0 : (0 : Int) <= allowed_caps.toInt) (hsub : (req_caps &&& (~~~allowed_caps)) = (0 : W))
    (hp0 : (0 : Int) <= pkg_cls.toInt) (hpm : pkg_cls.toInt <= max_cls.toInt)
    (hm3 : max_cls.toInt <= 3) : cap_dyn_pkg_admit args = some (1 : W) := by
  have hlen_f : BitVec.slt args.len (80 : W) = false := (slt_eq_false_iff _ _).mpr hlen; have hfl_f : BitVec.slt
      floor_svn (0 : W) = false := (slt_eq_false_iff _ _).mpr hfl; have hps_f : BitVec.slt pkg_svn floor_svn =
      false := (slt_eq_false_iff _ _).mpr hps; have hreq_f : BitVec.slt req_caps (0 : W) =
      false := (slt_eq_false_iff _ _).mpr hreq0; have hall_f : BitVec.slt allowed_caps (0 : W) =
      false := (slt_eq_false_iff _ _).mpr hall0; have hp0_f : BitVec.slt pkg_cls (0 : W) =
      false := (slt_eq_false_iff _ _).mpr hp0; have hp3_f : BitVec.slt (3 : W) pkg_cls =
      false := (slt_eq_false_iff _ _).mpr (by change pkg_cls.toInt <= (3 : Int); omega); have hm0_f : BitVec.slt max_cls
      (0 : W) = false := (slt_eq_false_iff _ _).mpr (by change (0 : Int) <= max_cls.toInt; omega); have
      hm3_f : BitVec.slt (3 : W) max_cls = false := (slt_eq_false_iff _ _).mpr hm3; have hpm_f : BitVec.slt max_cls
      pkg_cls = false := (slt_eq_false_iff _ _).mpr hpm; unfold cap_dyn_pkg_admit
  simp only [hlen_f, Bool.false_eq_true, reduceIte, h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, Option.bind_some,
      hfl_f, hps_f, hreq_f, hall_f, hsub, hp0_f, hp3_f, hm0_f, hm3_f, hpm_f, Bool.or_false, bne_self_eq_false]

end AlienOSCapstoneBridge
