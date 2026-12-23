-- @alien-proof: extracted
/-
  OsNetWlV4CompSafety: Init-only Lean 4.36.0 proofs for Wave M3 AlienOS Wireless v4
  OS composition modules:
    1. All 6 AOSW3 whole-OS v4 roots extracted from lib/os/whole_wl_v4_access.aln
       into OsNetWlV4CompExtracted (universal soundness, negative refusal theorems,
       and executable accept/reject witnesses).
    2. lib/os/vault_ble_bridge.aln stateful model & safety proofs: monotonic
       WlVaultGateLock transitions, sticky VLT-LOCK-TERMINAL latch, VLT-MAX-ID
       exhaustion -> terminal, VLT-KIND-OS-BLE-BOND = 12 non-reveal/non-export/
       non-delegation, distinct LTK/IRK slots, and revocation slot-clearing.
    3. lib/os/boot_wl_v4_policy.aln joint AOSWL1 v2 + AOSN1POL v7 boot policy
       invariants: tier bounds 0..9, non-zero domain/radio/interface IDs,
       bidirectional IPv4 OWE parity & IPv6 OWE mutual exclusion, pinned unicast
       gateway MAC requirement, and AOSH1 radio backing.
  Init-only Lean 4.36.0, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsNetWlV4CompExtracted

open AlienPrelude

namespace OsNetWlV4CompSafety

open OsNetWlV4CompExtracted

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- 61-bit fixnum range of every Int parameter of the extracted kernel. -/
def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

private theorem W {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  by_cases hge : 0 <= n
  · have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]
    split
    · omega
    · rfl
  · have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 = n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [← h1]
      exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]
    split
    · omega
    · omega

private theorem dite_const_false_eq_true {p : Prop} [Decidable p] {e : Bool} :
    ((if _h : p then e else false) = true) <-> (p /\ e = true) := by
  by_cases hp : p <;> simp [hp]

private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w4 : aFxWrap 4 = 4 := rfl
private theorem w5 : aFxWrap 5 = 5 := rfl
private theorem w6 : aFxWrap 6 = 6 := rfl
private theorem w7 : aFxWrap 7 = 7 := rfl
private theorem w8 : aFxWrap 8 = 8 := rfl
private theorem w9 : aFxWrap 9 = 9 := rfl
private theorem w10 : aFxWrap 10 = 10 := rfl
private theorem w11 : aFxWrap 11 = 11 := rfl
private theorem w12 : aFxWrap 12 = 12 := rfl
private theorem w16 : aFxWrap 16 = 16 := rfl
private theorem w32 : aFxWrap 32 = 32 := rfl
private theorem w39 : aFxWrap 39 = 39 := rfl
private theorem w43 : aFxWrap 43 = 43 := rfl
private theorem w45 : aFxWrap 45 = 45 := rfl
private theorem w3839 : aFxWrap 3839 = 3839 := rfl
private theorem w65535 : aFxWrap 65535 = 65535 := rfl
private theorem w262144 : aFxWrap 262144 = 262144 := rfl
private theorem w1048576 : aFxWrap 1048576 = 1048576 := rfl
private theorem w266534903 : aFxWrap 266534903 = 266534903 := rfl
private theorem w268435455 : aFxWrap 268435455 = 268435455 := rfl
private theorem w4294967295 : aFxWrap 4294967295 = 4294967295 := rfl
private theorem w4503599627370495 : aFxWrap 4503599627370495 = 4503599627370495 := rfl

private theorem broker_held_ok_elim
    {hv req : Int} (hhv : inFix61 hv) (hreq : inFix61 req)
    (hok : os_whole_wl_v4_access_broker_held_ok_p_typed hv req = true) :
    0 <= hv /\ hv <= 268435455 /\
    aFxWrap (aFxAndInt hv req) = req /\
    aFxWrap (aFxAndInt hv 266534903) = 0 := by
  unfold os_whole_wl_v4_access_broker_held_ok_p_typed at hok
  unfold os_whole_access_os_wc_held_v3_valid_p_typed at hok
  unfold os_whole_wl_v4_access_wc_wl4_broker_forbid_typed at hok
  simp only [dite_const_false_eq_true] at hok
  simp only [W hhv, W hreq, w0, w268435455, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.1, hok.1.2, hok.2.1, of_decide_eq_true hok.2.2⟩

private theorem vault_unlocked_elim
    {boot lboot dstate vstate lep llep qstate fro : Int}
    (hboot : inFix61 boot) (hlboot : inFix61 lboot) (hd : inFix61 dstate) (hv : inFix61 vstate)
    (hlep : inFix61 lep) (hllep : inFix61 llep) (hq : inFix61 qstate) (hfro : inFix61 fro)
    (hok : os_vault_access_os_vlt_state_unlocked_ok_typed boot lboot dstate vstate lep llep qstate fro = true) :
    1 <= boot /\ boot <= 4503599627370495 /\ boot = lboot /\
    dstate = 1 /\ vstate = 1 /\ vstate ≠ 4 /\
    1 <= lep /\ lep <= 4503599627370495 /\ lep = llep /\
    qstate = 0 /\ fro = 0 := by
  unfold os_vault_access_os_vlt_state_unlocked_ok_typed at hok
  unfold os_vault_access_os_vlt_valid_id_p_typed at hok
  simp only [dite_const_false_eq_true] at hok
  simp only [W hboot, W hlboot, W hd, W hv, W hlep, W hllep, W hq, W hfro,
             w0, w1, w4503599627370495, Bool.and_eq_true, decide_eq_true_eq] at hok
  omega

private theorem policy_v2_v4_tier_elim
    {tier mble bbond ftsae owev4 fo : Int}
    (htier : inFix61 tier) (hmble : inFix61 mble) (hbbond : inFix61 bbond)
    (hftsae : inFix61 ftsae) (howev4 : inFix61 owev4) (hfo : inFix61 fo)
    (hfeat : mble = 1 \/ bbond = 1 \/ ftsae = 1 \/ owev4 = 1 \/ fo = 1)
    (hok : os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed tier 2 0 mble bbond ftsae owev4 fo = true) :
    tier = 5 \/ tier = 8 \/ tier = 9 := by
  unfold os_net_wl_v4_access_os_wl_v4_policy_v2_ok_typed at hok
  simp only [W htier, W hmble, W hbbond, W hftsae, W howev4, W hfo,
             w0, w1, w2, w5, w7, w8, w9,
             Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  omega

-- ===========================================================================
-- 1. Universal Soundness & Negative Refusal Theorems for all 6 AOSW3 v4 Roots
-- ===========================================================================

/-- WL4_COMP_R1_ble_slot_sound: AOSW3 Root 1 (os-wc-wl4-ble-slot-ok) requires DOM-BLED(45),
    valid held-v3 with BLE-ATT bit and zero forbidden Vault/admin bits, wireless tier >= 1,
    clear RFKILL/quarantine, valid v2 policy for multi-BLE, and WL4-R1 slot/handle safety. -/
theorem WL4_COMP_R1_ble_slot_sound
    (dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hmc : inFix61 mc) (hsi : inFix61 si) (hhh : inFix61 hh)
    (hh0 : inFix61 h0) (hh1 : inFix61 h1) (hh2 : inFix61 h2) (hh3 : inFix61 h3)
    (hqner : inFix61 qner) (hqh : inFix61 qh) (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hok : os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
             dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu = true) :
    dom = 45 /\
    0 <= hv /\ hv <= 268435455 /\
    aFxWrap (aFxAndInt hv 1048576) = 1048576 /\
    aFxWrap (aFxAndInt hv 266534903) = 0 /\
    (tier = 5 \/ tier = 8 \/ tier = 9) /\ tier <= 9 /\ rf = 0 /\ qu = 0 /\
    1 <= mc /\ mc <= 4 /\ 0 <= si /\ si < mc /\ 0 <= hh /\ hh <= 3839 /\
    (mc > 1 -> qner = 1 /\ (tier = 5 \/ tier = 8 \/ tier = 9)) /\
    (si ≠ 0 -> h0 ≠ hh) /\ (si ≠ 1 -> h1 ≠ hh) /\
    (si ≠ 2 -> h2 ≠ hh) /\ (si ≠ 3 -> h3 ≠ hh) /\ qh = 0 := by
  unfold os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed at hok
  dsimp only at hok
  simp only [dite_const_false_eq_true] at hok
  simp only [W hdom, W htier, W hrf, W hqu, W hmc,
             os_net_wl_abi_dom_bled_typed, os_whole_access_wc_held_wl_ble_att_typed,
             w0, w1, w5, w8, w9, w45, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hdomEq, hbr, htierBle, hrf0, hqu0, hpol, hslot⟩
  have htier589 : tier = 5 \/ tier = 8 \/ tier = 9 := by omega
  have hbr' := broker_held_ok_elim hhv (by unfold inFix61; omega) hbr
  unfold os_net_wl_v4_access_os_wl_v4_ble_slot_ok_typed at hslot
  simp only [W hmc, W hsi, W hhh, W hh0, W hh1, W hh2, W hh3, W hqner, W hqh, W hrf, W hqu,
             w0, w1, w2, w3, w4, w3839,
             Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
             decide_eq_false_iff_not] at hslot
  by_cases hgt : mc > 1
  · simp only [W hmc, w1, hgt, ↓reduceDIte] at hpol
    exact ⟨hdomEq, hbr'.1, hbr'.2.1, hbr'.2.2.1, hbr'.2.2.2,
           htier589, by omega, hrf0, hqu0,
           by omega, by omega, by omega, by omega, by omega, by omega,
           fun _ => ⟨by omega, htier589⟩,
           by omega, by omega, by omega, by omega, by omega⟩
  · simp only [W hmc, w1, hgt, ↓reduceDIte] at hpol
    exact ⟨hdomEq, hbr'.1, hbr'.2.1, hbr'.2.2.1, hbr'.2.2.2,
           htier589, by omega, hrf0, hqu0,
           by omega, by omega, by omega, by omega, by omega, by omega,
           fun h => False.elim (hgt h),
           by omega, by omega, by omega, by omega, by omega⟩

/-- WL4_COMP_R1_refuses_tier0: wired-only tier = 0 is unconditionally refused by BLE slot root. -/
theorem WL4_COMP_R1_refuses_tier0
    (dom hv mc si hh h0 h1 h2 h3 qner qh rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv)
    (hmc : inFix61 mc) (hsi : inFix61 si) (hhh : inFix61 hh)
    (hh0 : inFix61 h0) (hh1 : inFix61 h1) (hh2 : inFix61 h2) (hh3 : inFix61 h3)
    (hqner : inFix61 qner) (hqh : inFix61 qh) (hrf : inFix61 rf) (hqu : inFix61 qu) :
    os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
      dom hv 0 mc si hh h0 h1 h2 h3 qner qh rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
               dom hv 0 mc si hh h0 h1 h2 h3 qner qh rf qu
  · rfl
  · have hs := WL4_COMP_R1_ble_slot_sound dom hv 0 mc si hh h0 h1 h2 h3 qner qh rf qu
                 hdom hhv (by unfold inFix61; omega) hmc hsi hhh hh0 hh1 hh2 hh3 hqner hqh hrf hqu h
    omega

/-- WL4_COMP_R1_refuses_rfkill: latched RFKILL (rf != 0) is refused by BLE slot root. -/
theorem WL4_COMP_R1_refuses_rfkill
    (dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hmc : inFix61 mc) (hsi : inFix61 si) (hhh : inFix61 hh)
    (hh0 : inFix61 h0) (hh1 : inFix61 h1) (hh2 : inFix61 h2) (hh3 : inFix61 h3)
    (hqner : inFix61 qner) (hqh : inFix61 qh) (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hrfnz : rf ≠ 0) :
    os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
      dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
               dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu
  · rfl
  · have hs := WL4_COMP_R1_ble_slot_sound dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu
                 hdom hhv htier hmc hsi hhh hh0 hh1 hh2 hh3 hqner hqh hrf hqu h
    exact False.elim (hrfnz hs.2.2.2.2.2.2.2.1)

/-- WL4_COMP_R1_refuses_quarantined: quarantined radio (qu != 0) is refused by BLE slot root. -/
theorem WL4_COMP_R1_refuses_quarantined
    (dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hmc : inFix61 mc) (hsi : inFix61 si) (hhh : inFix61 hh)
    (hh0 : inFix61 h0) (hh1 : inFix61 h1) (hh2 : inFix61 h2) (hh3 : inFix61 h3)
    (hqner : inFix61 qner) (hqh : inFix61 qh) (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hqunz : qu ≠ 0) :
    os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
      dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
               dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu
  · rfl
  · have hs := WL4_COMP_R1_ble_slot_sound dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu
                 hdom hhv htier hmc hsi hhh hh0 hh1 hh2 hh3 hqner hqh hrf hqu h
    exact False.elim (hqunz hs.2.2.2.2.2.2.2.2.1)

/-- WL4_COMP_R1_refuses_wrong_dom: any caller domain != DOM-BLED(45) is refused by BLE slot root. -/
theorem WL4_COMP_R1_refuses_wrong_dom
    (dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hmc : inFix61 mc) (hsi : inFix61 si) (hhh : inFix61 hh)
    (hh0 : inFix61 h0) (hh1 : inFix61 h1) (hh2 : inFix61 h2) (hh3 : inFix61 h3)
    (hqner : inFix61 qner) (hqh : inFix61 qh) (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hdomNe : dom ≠ 45) :
    os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
      dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
               dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu
  · rfl
  · have hs := WL4_COMP_R1_ble_slot_sound dom hv tier mc si hh h0 h1 h2 h3 qner qh rf qu
                 hdom hhv htier hmc hsi hhh hh0 hh1 hh2 hh3 hqner hqh hrf hqu h
    exact False.elim (hdomNe hs.1)

/-- WL4_COMP_R2_ble_bond_sound: AOSW3 Root 2 (os-wc-wl4-ble-bond-ok) enforces DOM-BLED(45),
    valid held-v3, cred_kind = 12 (non-reveal/non-export/non-delegable), strict op_bit allowlist
    (pair -> VLT-OP-CREATE=1, resume -> VLT-OP-SIGN=32, VLT-OP-REVEAL=16 impossible), unlocked
    non-terminal vault (vault_state = 1 != 4), matching lock_ep, separate vault_qstate = 0,
    clear radio rfkill/quarantined, v2 bonding tier in {5,8,9}, and LESC SC+MITM 16B key. -/
theorem WL4_COMP_R2_ble_bond_sound
    (bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
     sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu : Int)
    (hbmode : inFix61 bmode) (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hck : inFix61 ck) (hopb : inFix61 opb)
    (hboot : inFix61 boot) (hlboot : inFix61 lboot) (hds : inFix61 ds) (hvs : inFix61 vs)
    (hlep : inFix61 lep) (hllep : inFix61 llep) (hvq : inFix61 vq) (hfro : inFix61 fro)
    (hsc : inFix61 sc) (hmitm : inFix61 mitm) (hbf : inFix61 bf) (hks : inFix61 ks) (hhciks : inFix61 hciks)
    (hpbc : inFix61 pbc) (hpxd : inFix61 pxd) (hdhk : inFix61 dhk) (hcok : inFix61 cok)
    (hpeb : inFix61 peb) (hab : inFix61 ab) (hba : inFix61 ba) (hbeq : inFix61 beq)
    (hpeq : inFix61 peq) (hgeq : inFix61 geq) (hksb : inFix61 ksb) (heo : inFix61 eo)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hok : os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
             bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
             sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu = true) :
    dom = 45 /\ ck = 12 /\
    ((bmode = 1 /\ opb = 1) \/ (bmode = 2 /\ opb = 32)) /\ opb ≠ 16 /\
    (tier = 5 \/ tier = 8 \/ tier = 9) /\
    ds = 1 /\ vs = 1 /\ vs ≠ 4 /\ boot = lboot /\ lep = llep /\ vq = 0 /\ fro = 0 /\
    rf = 0 /\ qu = 0 /\ sc = 1 /\ mitm = 1 /\ ks = 16 /\ hciks = 16 /\ eo = 1 /\
    0 <= hv /\ hv <= 268435455 /\
    aFxWrap (aFxAndInt hv 1048576) = 1048576 /\
    aFxWrap (aFxAndInt hv 266534903) = 0 := by
  unfold os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed at hok
  dsimp only at hok
  simp only [dite_const_false_eq_true] at hok
  simp only [W hbmode, W hdom, W hck, W hopb, W hrf, W hqu,
             os_whole_wl_v4_access_wc_wl4_bond_mode_pair_typed,
             os_whole_wl_v4_access_wc_wl4_bond_mode_resume_typed,
             os_vault_ui_abi_vlt_op_create_typed, os_vault_ui_abi_vlt_op_sign_typed,
             os_net_wl_abi_dom_bled_typed, os_whole_access_wc_held_wl_ble_att_typed,
             os_vault_ui_abi_vlt_kind_os_ble_bond_typed,
             w0, w1, w2, w12, w32, w45] at hok
  rcases hok with ⟨hopOk, hdomEq, hbr, hckEq, _hrev, _hexp, _hdel, hrf0, hqu0, hpol, hvlt, hbody⟩
  have hbr' := broker_held_ok_elim hhv (by unfold inFix61; omega) hbr
  have hvlt' := vault_unlocked_elim hboot hlboot hds hvs hlep hllep hvq hfro hvlt
  have ht589 := policy_v2_v4_tier_elim htier (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (Or.inr (Or.inl rfl)) hpol
  by_cases hm1 : bmode = 1
  · subst hm1
    simp only [w1, ↓reduceDIte, decide_eq_true_eq] at hopOk hbody
    unfold os_net_wl_v4_access_os_wl_v4_ble_bond_pair_ok_typed at hbody
    simp only [W hsc, W hmitm, W hbf, W hks, W hhciks, W hpbc, W hpxd, W hdhk, W hcok,
               W hpeb, W hrf, W hqu, W heo, W hab, w0, w1, w16,
               Bool.and_eq_true, decide_eq_true_eq] at hbody
    exact ⟨hdomEq, hckEq, Or.inl ⟨rfl, hopOk⟩, by omega, ht589,
           hvlt'.2.2.2.1, hvlt'.2.2.2.2.1, hvlt'.2.2.2.2.2.1, hvlt'.2.2.1,
           hvlt'.2.2.2.2.2.2.2.2.1, hvlt'.2.2.2.2.2.2.2.2.2.1, hvlt'.2.2.2.2.2.2.2.2.2.2,
           hrf0, hqu0, by omega, by omega, by omega, by omega, by omega,
           hbr'.1, hbr'.2.1, hbr'.2.2.1, hbr'.2.2.2⟩
  · by_cases hm2 : bmode = 2
    · subst hm2
      simp only [w2, Int.reduceEq, ↓reduceDIte, decide_eq_true_eq] at hopOk hbody
      unfold os_net_wl_v4_access_os_wl_v4_ble_bond_resume_ok_typed at hbody
      simp only [W hba, W hbeq, W hpeq, W hgeq, W hksb, W hks, W hhciks, W hsc, W hmitm,
                 W heo, W hrf, W hqu, w0, w1, w16,
                 Bool.and_eq_true, decide_eq_true_eq] at hbody
      exact ⟨hdomEq, hckEq, Or.inr ⟨rfl, hopOk⟩, by omega, ht589,
             hvlt'.2.2.2.1, hvlt'.2.2.2.2.1, hvlt'.2.2.2.2.2.1, hvlt'.2.2.1,
             hvlt'.2.2.2.2.2.2.2.2.1, hvlt'.2.2.2.2.2.2.2.2.2.1, hvlt'.2.2.2.2.2.2.2.2.2.2,
             hrf0, hqu0, by omega, by omega, by omega, by omega, by omega,
             hbr'.1, hbr'.2.1, hbr'.2.2.1, hbr'.2.2.2⟩
    · simp only [hm1, hm2, ↓reduceDIte] at hopOk
      cases hopOk

/-- WL4_COMP_R2_refuses_reveal_op: VLT-OP-REVEAL (16) is unconditionally refused by BLE bond root. -/
theorem WL4_COMP_R2_refuses_reveal_op
    (bmode dom hv tier ck boot lboot ds vs lep llep vq fro
     sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu : Int)
    (hbmode : inFix61 bmode) (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hck : inFix61 ck)
    (hboot : inFix61 boot) (hlboot : inFix61 lboot) (hds : inFix61 ds) (hvs : inFix61 vs)
    (hlep : inFix61 lep) (hllep : inFix61 llep) (hvq : inFix61 vq) (hfro : inFix61 fro)
    (hsc : inFix61 sc) (hmitm : inFix61 mitm) (hbf : inFix61 bf) (hks : inFix61 ks) (hhciks : inFix61 hciks)
    (hpbc : inFix61 pbc) (hpxd : inFix61 pxd) (hdhk : inFix61 dhk) (hcok : inFix61 cok)
    (hpeb : inFix61 peb) (hab : inFix61 ab) (hba : inFix61 ba) (hbeq : inFix61 beq)
    (hpeq : inFix61 peq) (hgeq : inFix61 geq) (hksb : inFix61 ksb) (heo : inFix61 eo)
    (hrf : inFix61 rf) (hqu : inFix61 qu) :
    os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
      bmode dom hv tier ck 16 boot lboot ds vs lep llep vq fro
      sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
               bmode dom hv tier ck 16 boot lboot ds vs lep llep vq fro
               sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu
  · rfl
  · have hs := WL4_COMP_R2_ble_bond_sound bmode dom hv tier ck 16 boot lboot ds vs lep llep vq fro
                 sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu
                 hbmode hdom hhv htier hck (by unfold inFix61; omega)
                 hboot hlboot hds hvs hlep hllep hvq hfro hsc hmitm hbf hks hhciks hpbc hpxd hdhk
                 hcok hpeb hab hba hbeq hpeq hgeq hksb heo hrf hqu h
    exact False.elim (hs.2.2.2.1 rfl)

/-- WL4_COMP_R2_refuses_terminal_vault: VLT-LOCK-TERMINAL (vault_state = 4) is refused by BLE bond root. -/
theorem WL4_COMP_R2_refuses_terminal_vault
    (bmode dom hv tier ck opb boot lboot ds lep llep vq fro
     sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu : Int)
    (hbmode : inFix61 bmode) (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hck : inFix61 ck) (hopb : inFix61 opb)
    (hboot : inFix61 boot) (hlboot : inFix61 lboot) (hds : inFix61 ds)
    (hlep : inFix61 lep) (hllep : inFix61 llep) (hvq : inFix61 vq) (hfro : inFix61 fro)
    (hsc : inFix61 sc) (hmitm : inFix61 mitm) (hbf : inFix61 bf) (hks : inFix61 ks) (hhciks : inFix61 hciks)
    (hpbc : inFix61 pbc) (hpxd : inFix61 pxd) (hdhk : inFix61 dhk) (hcok : inFix61 cok)
    (hpeb : inFix61 peb) (hab : inFix61 ab) (hba : inFix61 ba) (hbeq : inFix61 beq)
    (hpeq : inFix61 peq) (hgeq : inFix61 geq) (hksb : inFix61 ksb) (heo : inFix61 eo)
    (hrf : inFix61 rf) (hqu : inFix61 qu) :
    os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
      bmode dom hv tier ck opb boot lboot ds 4 lep llep vq fro
      sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
               bmode dom hv tier ck opb boot lboot ds 4 lep llep vq fro
               sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu
  · rfl
  · have hs := WL4_COMP_R2_ble_bond_sound bmode dom hv tier ck opb boot lboot ds 4 lep llep vq fro
                 sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu
                 hbmode hdom hhv htier hck hopb
                 hboot hlboot hds (by unfold inFix61; omega) hlep hllep hvq hfro hsc hmitm hbf
                 hks hhciks hpbc hpxd hdhk hcok hpeb hab hba hbeq hpeq hgeq hksb heo hrf hqu h
    exact False.elim (hs.2.2.2.2.2.2.2.1 rfl)

/-- WL4_COMP_R2_refuses_vault_quarantined: separate vault_qstate != 0 is refused even when radio qu = 0. -/
theorem WL4_COMP_R2_refuses_vault_quarantined
    (bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
     sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu : Int)
    (hbmode : inFix61 bmode) (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hck : inFix61 ck) (hopb : inFix61 opb)
    (hboot : inFix61 boot) (hlboot : inFix61 lboot) (hds : inFix61 ds) (hvs : inFix61 vs)
    (hlep : inFix61 lep) (hllep : inFix61 llep) (hvq : inFix61 vq) (hfro : inFix61 fro)
    (hsc : inFix61 sc) (hmitm : inFix61 mitm) (hbf : inFix61 bf) (hks : inFix61 ks) (hhciks : inFix61 hciks)
    (hpbc : inFix61 pbc) (hpxd : inFix61 pxd) (hdhk : inFix61 dhk) (hcok : inFix61 cok)
    (hpeb : inFix61 peb) (hab : inFix61 ab) (hba : inFix61 ba) (hbeq : inFix61 beq)
    (hpeq : inFix61 peq) (hgeq : inFix61 geq) (hksb : inFix61 ksb) (heo : inFix61 eo)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hvqnz : vq ≠ 0) :
    os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
      bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
      sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
               bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
               sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu
  · rfl
  · have hs := WL4_COMP_R2_ble_bond_sound bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
                 sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu
                 hbmode hdom hhv htier hck hopb hboot hlboot hds hvs hlep hllep hvq hfro
                 hsc hmitm hbf hks hhciks hpbc hpxd hdhk hcok hpeb hab hba hbeq hpeq hgeq hksb heo hrf hqu h
    exact False.elim (hvqnz hs.2.2.2.2.2.2.2.2.2.2.1)

/-- WL4_COMP_R2_refuses_lock_ep_mismatch: stale lock_ep != live_lock_ep is refused by BLE bond root. -/
theorem WL4_COMP_R2_refuses_lock_ep_mismatch
    (bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
     sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu : Int)
    (hbmode : inFix61 bmode) (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hck : inFix61 ck) (hopb : inFix61 opb)
    (hboot : inFix61 boot) (hlboot : inFix61 lboot) (hds : inFix61 ds) (hvs : inFix61 vs)
    (hlep : inFix61 lep) (hllep : inFix61 llep) (hvq : inFix61 vq) (hfro : inFix61 fro)
    (hsc : inFix61 sc) (hmitm : inFix61 mitm) (hbf : inFix61 bf) (hks : inFix61 ks) (hhciks : inFix61 hciks)
    (hpbc : inFix61 pbc) (hpxd : inFix61 pxd) (hdhk : inFix61 dhk) (hcok : inFix61 cok)
    (hpeb : inFix61 peb) (hab : inFix61 ab) (hba : inFix61 ba) (hbeq : inFix61 beq)
    (hpeq : inFix61 peq) (hgeq : inFix61 geq) (hksb : inFix61 ksb) (heo : inFix61 eo)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hlepNe : lep ≠ llep) :
    os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
      bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
      sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
               bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
               sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu
  · rfl
  · have hs := WL4_COMP_R2_ble_bond_sound bmode dom hv tier ck opb boot lboot ds vs lep llep vq fro
                 sc mitm bf ks hciks pbc pxd dhk cok peb ab ba beq peq geq ksb eo rf qu
                 hbmode hdom hhv htier hck hopb hboot hlboot hds hvs hlep hllep hvq hfro
                 hsc hmitm hbf hks hhciks hpbc hpxd hdhk hcok hpeb hab hba hbeq hpeq hgeq hksb heo hrf hqu h
    exact False.elim (hlepNe hs.2.2.2.2.2.2.2.2.2.1)

/-- WL4_COMP_R3_ble_revoke_sound: AOSW3 Root 3 (os-wc-wl4-ble-revoke-ok) enforces DOM-BLED(45),
    valid held-v3, cred_kind = 12, v2 bonding tier in {5,8,9}, unlocked non-terminal vault
    (vault_state = 1 != 4, lock_ep = live_lock_ep, vault_qstate = 0), and all WL4-R7 two-phase
    revocation receipts/wipes/fences. -/
theorem WL4_COMP_R3_ble_revoke_sound
    (dom hv tier ck boot lboot ds vs lep llep vq fro
     bid rok dcom eadv cw sref ooc rqc : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier) (hck : inFix61 ck)
    (hboot : inFix61 boot) (hlboot : inFix61 lboot) (hds : inFix61 ds) (hvs : inFix61 vs)
    (hlep : inFix61 lep) (hllep : inFix61 llep) (hvq : inFix61 vq) (hfro : inFix61 fro)
    (hbid : inFix61 bid) (hrok : inFix61 rok) (hdcom : inFix61 dcom) (headv : inFix61 eadv)
    (hcw : inFix61 cw) (hsref : inFix61 sref) (hooc : inFix61 ooc) (hrqc : inFix61 rqc)
    (hok : os_whole_wl_v4_access_os_wc_wl4_ble_revoke_ok_typed
             dom hv tier ck boot lboot ds vs lep llep vq fro
             bid rok dcom eadv cw sref ooc rqc = true) :
    dom = 45 /\ ck = 12 /\ (tier = 5 \/ tier = 8 \/ tier = 9) /\
    vs = 1 /\ vs ≠ 4 /\ lep = llep /\ vq = 0 /\ fro = 0 /\
    1 <= bid /\ bid <= 4294967295 /\
    rok = 1 /\ dcom = 1 /\ eadv = 1 /\ cw = 1 /\ sref = 1 /\ ooc = 1 /\ rqc = 1 /\
    0 <= hv /\ hv <= 268435455 /\
    aFxWrap (aFxAndInt hv 1048576) = 1048576 /\
    aFxWrap (aFxAndInt hv 266534903) = 0 := by
  unfold os_whole_wl_v4_access_os_wc_wl4_ble_revoke_ok_typed at hok
  simp only [dite_const_false_eq_true] at hok
  simp only [W hdom, W hck,
             os_net_wl_abi_dom_bled_typed, os_whole_access_wc_held_wl_ble_att_typed,
             os_vault_ui_abi_vlt_kind_os_ble_bond_typed, w12, w45] at hok
  rcases hok with ⟨hdomEq, hbr, hckEq, hpol, hvlt, hrev⟩
  have hbr' := broker_held_ok_elim hhv (by unfold inFix61; omega) hbr
  have hvlt' := vault_unlocked_elim hboot hlboot hds hvs hlep hllep hvq hfro hvlt
  have ht589 := policy_v2_v4_tier_elim htier (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (Or.inr (Or.inl rfl)) hpol
  unfold os_net_wl_v4_access_os_wl_v4_bond_revoke_ok_typed at hrev
  simp only [W hbid, W hrok, W hdcom, W headv, W hcw, W hsref, W hooc, W hrqc,
             w1, w4294967295, Bool.and_eq_true, decide_eq_true_eq] at hrev
  exact ⟨hdomEq, hckEq, ht589, hvlt'.2.2.2.2.1, hvlt'.2.2.2.2.2.1,
         hvlt'.2.2.2.2.2.2.2.2.1, hvlt'.2.2.2.2.2.2.2.2.2.1, hvlt'.2.2.2.2.2.2.2.2.2.2,
         by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
         hbr'.1, hbr'.2.1, hbr'.2.2.1, hbr'.2.2.2⟩

/-- WL4_COMP_R3_refuses_missing_receipt: revoking without TCB receipt (rok != 1) is refused. -/
theorem WL4_COMP_R3_refuses_missing_receipt
    (dom hv tier ck boot lboot ds vs lep llep vq fro
     bid rok dcom eadv cw sref ooc rqc : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier) (hck : inFix61 ck)
    (hboot : inFix61 boot) (hlboot : inFix61 lboot) (hds : inFix61 ds) (hvs : inFix61 vs)
    (hlep : inFix61 lep) (hllep : inFix61 llep) (hvq : inFix61 vq) (hfro : inFix61 fro)
    (hbid : inFix61 bid) (hrok : inFix61 rok) (hdcom : inFix61 dcom) (headv : inFix61 eadv)
    (hcw : inFix61 cw) (hsref : inFix61 sref) (hooc : inFix61 ooc) (hrqc : inFix61 rqc)
    (hrokNe : rok ≠ 1) :
    os_whole_wl_v4_access_os_wc_wl4_ble_revoke_ok_typed
      dom hv tier ck boot lboot ds vs lep llep vq fro
      bid rok dcom eadv cw sref ooc rqc = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ble_revoke_ok_typed
               dom hv tier ck boot lboot ds vs lep llep vq fro
               bid rok dcom eadv cw sref ooc rqc
  · rfl
  · have hs := WL4_COMP_R3_ble_revoke_sound dom hv tier ck boot lboot ds vs lep llep vq fro
                 bid rok dcom eadv cw sref ooc rqc
                 hdom hhv htier hck hboot hlboot hds hvs hlep hllep hvq hfro
                 hbid hrok hdcom headv hcw hsref hooc hrqc h
    exact False.elim (hrokNe hs.2.2.2.2.2.2.2.2.2.2.1)

/-- WL4_COMP_R4_ft_roam_sound: AOSW3 Root 4 (os-wc-wl4-ft-roam-ok) enforces DOM-WLAND(43),
    valid held-v3 with WL-RADIO bit, clear RFKILL/quarantine, tier in {5,8,9}, WL4-R4 FT-SAE
    AKM9 roam invariants, and WL4-R12 non-reinstalled 16B CCMP-128 key installation. -/
theorem WL4_COMP_R4_ft_roam_sound
    (dom hv tier pakm rakm pw gc bip mfpr mfpc mdid meq r0nz r0eq r1nz tb rsn fmic
     fsn fan sne pmk gtk igtk nfr ftf kk kb knz ai rsc rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hpakm : inFix61 pakm) (hrakm : inFix61 rakm) (hpw : inFix61 pw) (hgc : inFix61 gc)
    (hbip : inFix61 bip) (hmfpr : inFix61 mfpr) (hmfpc : inFix61 mfpc) (hmdid : inFix61 mdid)
    (hmeq : inFix61 meq) (hr0nz : inFix61 r0nz) (hr0eq : inFix61 r0eq) (hr1nz : inFix61 r1nz)
    (htb : inFix61 tb) (hrsn : inFix61 rsn) (hfmic : inFix61 fmic) (hfsn : inFix61 fsn)
    (hfan : inFix61 fan) (hsne : inFix61 sne) (hpmk : inFix61 pmk) (hgtk : inFix61 gtk)
    (higtk : inFix61 igtk) (hnfr : inFix61 nfr) (hftf : inFix61 ftf) (hkk : inFix61 kk)
    (hkb : inFix61 kb) (hknz : inFix61 knz) (hai : inFix61 ai) (hrsc : inFix61 rsc)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hok : os_whole_wl_v4_access_os_wc_wl4_ft_roam_ok_typed
             dom hv tier pakm rakm pw gc bip mfpr mfpc mdid meq r0nz r0eq r1nz tb rsn fmic
             fsn fan sne pmk gtk igtk nfr ftf kk kb knz ai rsc rf qu = true) :
    dom = 43 /\ (tier = 5 \/ tier = 8 \/ tier = 9) /\ rf = 0 /\ qu = 0 /\
    pakm = 9 /\ rakm = 9 /\ pw = 4 /\ gc = 4 /\ bip = 6 /\ mfpr = 1 /\ mfpc = 1 /\
    1 <= mdid /\ mdid <= 65535 /\ meq = 1 /\ fmic = 1 /\
    fsn = 1 /\ fan = 1 /\ sne = 1 /\ nfr = 1 /\ ftf = 1 /\
    kb = 16 /\ knz = 1 /\ ai = 0 /\ rsc = 1 /\
    0 <= hv /\ hv <= 268435455 /\
    aFxWrap (aFxAndInt hv 262144) = 262144 /\
    aFxWrap (aFxAndInt hv 266534903) = 0 := by
  unfold os_whole_wl_v4_access_os_wc_wl4_ft_roam_ok_typed at hok
  simp only [dite_const_false_eq_true] at hok
  simp only [W hdom, W hrf, W hqu,
             os_net_wl_abi_dom_wland_typed, os_whole_access_wc_held_wl_radio_typed,
             w0, w43] at hok
  rcases hok with ⟨hdomEq, hbr, hrf0, hqu0, hpol, hft, hki⟩
  have hbr' := broker_held_ok_elim hhv (by unfold inFix61; omega) hbr
  have ht589 := policy_v2_v4_tier_elim htier (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (Or.inr (Or.inr (Or.inl rfl))) hpol
  unfold os_net_wl_v4_access_os_wl_v4_ft_roam_ok_typed at hft
  simp only [W hpakm, W hrakm, W hpw, W hgc, W hbip, W hmfpr, W hmfpc, W hmdid, W hmeq,
             W hr0nz, W hr0eq, W hr1nz, W htb, W hrsn, W hfmic, W hfsn, W hfan, W hsne,
             W hpmk, W hgtk, W higtk, W hnfr, W hftf, W hrf, W hqu,
             w0, w1, w4, w6, w9, w65535, Bool.and_eq_true, decide_eq_true_eq] at hft
  unfold os_net_wl_v4_access_os_wl_v4_key_install_ok_typed at hki
  simp only [W hkk, W hkb, W hknz, W hai, W hrsc, W hrf, W hqu,
             w0, w1, w2, w3, w16, w32, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
             Int.reduceEq, false_and, true_and, false_or, or_false, or_true] at hki
  exact ⟨hdomEq, ht589, hrf0, hqu0,
         by omega, by omega, by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega,
         hbr'.1, hbr'.2.1, hbr'.2.2.1, hbr'.2.2.2⟩

/-- WL4_COMP_R4_refuses_already_installed: key re-installation (ai != 0) is refused by FT roam root. -/
theorem WL4_COMP_R4_refuses_already_installed
    (dom hv tier pakm rakm pw gc bip mfpr mfpc mdid meq r0nz r0eq r1nz tb rsn fmic
     fsn fan sne pmk gtk igtk nfr ftf kk kb knz ai rsc rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hpakm : inFix61 pakm) (hrakm : inFix61 rakm) (hpw : inFix61 pw) (hgc : inFix61 gc)
    (hbip : inFix61 bip) (hmfpr : inFix61 mfpr) (hmfpc : inFix61 mfpc) (hmdid : inFix61 mdid)
    (hmeq : inFix61 meq) (hr0nz : inFix61 r0nz) (hr0eq : inFix61 r0eq) (hr1nz : inFix61 r1nz)
    (htb : inFix61 tb) (hrsn : inFix61 rsn) (hfmic : inFix61 fmic) (hfsn : inFix61 fsn)
    (hfan : inFix61 fan) (hsne : inFix61 sne) (hpmk : inFix61 pmk) (hgtk : inFix61 gtk)
    (higtk : inFix61 igtk) (hnfr : inFix61 nfr) (hftf : inFix61 ftf) (hkk : inFix61 kk)
    (hkb : inFix61 kb) (hknz : inFix61 knz) (hai : inFix61 ai) (hrsc : inFix61 rsc)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hainz : ai ≠ 0) :
    os_whole_wl_v4_access_os_wc_wl4_ft_roam_ok_typed
      dom hv tier pakm rakm pw gc bip mfpr mfpc mdid meq r0nz r0eq r1nz tb rsn fmic
      fsn fan sne pmk gtk igtk nfr ftf kk kb knz ai rsc rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_ft_roam_ok_typed
               dom hv tier pakm rakm pw gc bip mfpr mfpc mdid meq r0nz r0eq r1nz tb rsn fmic
               fsn fan sne pmk gtk igtk nfr ftf kk kb knz ai rsc rf qu
  · rfl
  · have hs := WL4_COMP_R4_ft_roam_sound dom hv tier pakm rakm pw gc bip mfpr mfpc mdid meq r0nz r0eq
                 r1nz tb rsn fmic fsn fan sne pmk gtk igtk nfr ftf kk kb knz ai rsc rf qu
                 hdom hhv htier hpakm hrakm hpw hgc hbip hmfpr hmfpc hmdid hmeq hr0nz hr0eq hr1nz
                 htb hrsn hfmic hfsn hfan hsne hpmk hgtk higtk hnfr hftf hkk hkb hknz hai hrsc hrf hqu h
    exact False.elim (hainz hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- WL4_COMP_R5_failover_sound: AOSW3 Root 5 (os-wc-wl4-failover-ok) enforces DOM-WLAND(43)
    or DOM-WWAND(39), valid held-v3 with WL-RADIO bit, clear RFKILL/quarantine, tier in {5,8,9},
    matching route-table & failover epochs, old-connection fencing, and PUBLIC+TLS confinement on
    unauthenticated backup links. -/
theorem WL4_COMP_R5_failover_sound
    (dom hv tier fen ub afu ez tm teb rc din rteq feq ocf rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hfen : inFix61 fen) (hub : inFix61 ub) (hafu : inFix61 afu) (hez : inFix61 ez)
    (htm : inFix61 tm) (hteb : inFix61 teb) (hrc : inFix61 rc) (hdin : inFix61 din)
    (hrteq : inFix61 rteq) (hfeq : inFix61 feq) (hocf : inFix61 ocf)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hok : os_whole_wl_v4_access_os_wc_wl4_failover_ok_typed
             dom hv tier fen ub afu ez tm teb rc din rteq feq ocf rf qu = true) :
    (dom = 43 \/ dom = 39) /\ (tier = 5 \/ tier = 8 \/ tier = 9) /\ rf = 0 /\ qu = 0 /\
    fen = 1 /\ 1 <= ez /\ ez <= 3 /\ rteq = 1 /\ feq = 1 /\ ocf = 1 /\
    (ub = 1 -> afu = 1 /\ ez = 3 /\ 1 <= tm /\ tm <= 2 /\ teb = 1 /\ rc = 0 /\ din = 0) /\
    0 <= hv /\ hv <= 268435455 /\
    aFxWrap (aFxAndInt hv 262144) = 262144 /\
    aFxWrap (aFxAndInt hv 266534903) = 0 := by
  unfold os_whole_wl_v4_access_os_wc_wl4_failover_ok_typed at hok
  simp only [dite_const_false_eq_true] at hok
  simp only [W hdom, W hrf, W hqu,
             os_net_wl_abi_dom_wland_typed, os_net_wl_abi_dom_wwand_typed,
             os_whole_access_wc_held_wl_radio_typed, w0, w39, w43] at hok
  rcases hok with ⟨hdomOr, hbr, hrf0, hqu0, hpol, hfo⟩
  have hdom' : dom = 43 \/ dom = 39 := by
    by_cases h43 : dom = 43
    · exact Or.inl h43
    · simp only [h43, ↓reduceDIte, decide_eq_true_eq] at hdomOr
      exact Or.inr hdomOr
  have hbr' := broker_held_ok_elim hhv (by unfold inFix61; omega) hbr
  have ht589 := policy_v2_v4_tier_elim htier (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hpol
  unfold os_net_wl_v4_access_os_wl_v4_failover_route_ok_typed at hfo
  simp only [W hfen, W hub, W hafu, W hez, W htm, W hteb, W hrc, W hdin, W hrteq, W hfeq,
             W hocf, W hrf, W hqu, w0, w1, w2, w3,
             Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfo
  exact ⟨hdom', ht589, hrf0, hqu0,
         by omega, by omega, by omega, by omega, by omega, by omega,
         fun hub1 => ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
         hbr'.1, hbr'.2.1, hbr'.2.2.1, hbr'.2.2.2⟩

/-- WL4_COMP_R5_refuses_wrong_dom: any caller domain outside {DOM-WLAND(43), DOM-WWAND(39)} is refused. -/
theorem WL4_COMP_R5_refuses_wrong_dom
    (dom hv tier fen ub afu ez tm teb rc din rteq feq ocf rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (hfen : inFix61 fen) (hub : inFix61 ub) (hafu : inFix61 afu) (hez : inFix61 ez)
    (htm : inFix61 tm) (hteb : inFix61 teb) (hrc : inFix61 rc) (hdin : inFix61 din)
    (hrteq : inFix61 rteq) (hfeq : inFix61 feq) (hocf : inFix61 ocf)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hdomBad : dom ≠ 43 /\ dom ≠ 39) :
    os_whole_wl_v4_access_os_wc_wl4_failover_ok_typed
      dom hv tier fen ub afu ez tm teb rc din rteq feq ocf rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_failover_ok_typed
               dom hv tier fen ub afu ez tm teb rc din rteq feq ocf rf qu
  · rfl
  · have hs := WL4_COMP_R5_failover_sound dom hv tier fen ub afu ez tm teb rc din rteq feq ocf rf qu
                 hdom hhv htier hfen hub hafu hez htm hteb hrc hdin hrteq hfeq hocf hrf hqu h
    rcases hs.1 with h43 | h39
    · exact False.elim (hdomBad.1 h43)
    · exact False.elim (hdomBad.2 h39)

/-- WL4_COMP_R6_owe_v4_sound: AOSW3 Root 6 (os-wc-wl4-owe-v4-ok) enforces DOM-WLAND(43),
    valid held-v3 with WL-RADIO bit, clear RFKILL/quarantine, tier in {5,8,9}, IPv4-only OWE
    (has_v4 = 1, has_v6 = 0), on-link pinned gateway MAC, Hole-196 group-address refusal
    (is_group_addr = 0), and PUBLIC+TLS confinement. -/
theorem WL4_COMP_R6_owe_v4_sound
    (dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (houa : inFix61 oua) (hhv4 : inFix61 hv4) (hhv6 : inFix61 hv6) (hgol : inFix61 gol)
    (hgmp : inFix61 gmp) (hsmg : inFix61 smg) (higa : inFix61 iga) (hez : inFix61 ez)
    (htm : inFix61 tm) (hteb : inFix61 teb) (hrc : inFix61 rc) (hdin : inFix61 din)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hok : os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok_typed
             dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu = true) :
    dom = 43 /\ (tier = 5 \/ tier = 8 \/ tier = 9) /\ rf = 0 /\ qu = 0 /\
    oua = 1 /\ hv4 = 1 /\ hv6 = 0 /\ gol = 1 /\ gmp = 1 /\ smg = 1 /\ iga = 0 /\
    ez = 3 /\ 1 <= tm /\ tm <= 2 /\ teb = 1 /\ rc = 0 /\ din = 0 /\
    0 <= hv /\ hv <= 268435455 /\
    aFxWrap (aFxAndInt hv 262144) = 262144 /\
    aFxWrap (aFxAndInt hv 266534903) = 0 := by
  unfold os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok_typed at hok
  simp only [dite_const_false_eq_true] at hok
  simp only [W hdom, W hrf, W hqu,
             os_net_wl_abi_dom_wland_typed, os_whole_access_wc_held_wl_radio_typed,
             w0, w43] at hok
  rcases hok with ⟨hdomEq, hbr, hrf0, hqu0, hpol, howe⟩
  have hbr' := broker_held_ok_elim hhv (by unfold inFix61; omega) hbr
  have ht589 := policy_v2_v4_tier_elim htier (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)
                  (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpol
  unfold os_net_wl_v4_access_os_wl_v4_owe_v4_ok_typed at howe
  simp only [W houa, W hhv4, W hhv6, W hgol, W hgmp, W hsmg, W higa, W hez, W htm,
             W hteb, W hrc, W hdin, W hrf, W hqu, w0, w1, w2, w3,
             Bool.and_eq_true, decide_eq_true_eq] at howe
  exact ⟨hdomEq, ht589, hrf0, hqu0,
         by omega, by omega, by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega, by omega, by omega,
         hbr'.1, hbr'.2.1, hbr'.2.2.1, hbr'.2.2.2⟩

/-- WL4_COMP_R6_refuses_unpinned_gw: unpinned gateway MAC (gmp != 1) is refused by OWE v4 root. -/
theorem WL4_COMP_R6_refuses_unpinned_gw
    (dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (houa : inFix61 oua) (hhv4 : inFix61 hv4) (hhv6 : inFix61 hv6) (hgol : inFix61 gol)
    (hgmp : inFix61 gmp) (hsmg : inFix61 smg) (higa : inFix61 iga) (hez : inFix61 ez)
    (htm : inFix61 tm) (hteb : inFix61 teb) (hrc : inFix61 rc) (hdin : inFix61 din)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (hgmpNe : gmp ≠ 1) :
    os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok_typed
      dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok_typed
               dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu
  · rfl
  · have hs := WL4_COMP_R6_owe_v4_sound dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu
                 hdom hhv htier houa hhv4 hhv6 hgol hgmp hsmg higa hez htm hteb hrc hdin hrf hqu h
    exact False.elim (hgmpNe hs.2.2.2.2.2.2.2.2.1)

/-- WL4_COMP_R6_refuses_hole196: Hole-196 group-addressed frame (iga != 0) is refused by OWE v4 root. -/
theorem WL4_COMP_R6_refuses_hole196
    (dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu : Int)
    (hdom : inFix61 dom) (hhv : inFix61 hv) (htier : inFix61 tier)
    (houa : inFix61 oua) (hhv4 : inFix61 hv4) (hhv6 : inFix61 hv6) (hgol : inFix61 gol)
    (hgmp : inFix61 gmp) (hsmg : inFix61 smg) (higa : inFix61 iga) (hez : inFix61 ez)
    (htm : inFix61 tm) (hteb : inFix61 teb) (hrc : inFix61 rc) (hdin : inFix61 din)
    (hrf : inFix61 rf) (hqu : inFix61 qu)
    (higanz : iga ≠ 0) :
    os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok_typed
      dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu = false := by
  cases h : os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok_typed
               dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu
  · rfl
  · have hs := WL4_COMP_R6_owe_v4_sound dom hv tier oua hv4 hv6 gol gmp smg iga ez tm teb rc din rf qu
                 hdom hhv htier houa hhv4 hhv6 hgol hgmp hsmg higa hez htm hteb hrc hdin hrf hqu h
    exact False.elim (higanz hs.2.2.2.2.2.2.2.2.2.2.1)

-- ===========================================================================
-- 2. Executable Accept / Reject Witnesses for all 6 AOSW3 v4 Roots
-- ===========================================================================

theorem WL4_COMP_W1_ble_slot_accept :
    os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
      45 1048576 8 4 2 102 100 101 (-1) 103 1 0 0 0 = true := by decide

theorem WL4_COMP_W1_ble_slot_reject_forbid_bit :
    os_whole_wl_v4_access_os_wc_wl4_ble_slot_ok_typed
      45 (1048576 + 33554432) 8 4 2 102 100 101 (-1) 103 1 0 0 0 = false := by decide

theorem WL4_COMP_W2_ble_bond_pair_accept :
    os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
      1 45 1048576 8 12 1 1 1 1 1 1 1 0 0
      1 1 1 16 16 1 1 1 1 1 1
      0 0 0 0 0 1 0 0 = true := by decide

theorem WL4_COMP_W2_ble_bond_resume_accept :
    os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
      2 45 1048576 8 12 32 1 1 1 1 1 1 0 0
      1 1 0 16 16 0 0 0 0 0 0
      1 1 1 1 1 1 0 0 = true := by decide

theorem WL4_COMP_W2_ble_bond_reject_reveal :
    os_whole_wl_v4_access_os_wc_wl4_ble_bond_ok_typed
      2 45 1048576 8 12 16 1 1 1 1 1 1 0 0
      1 1 0 16 16 0 0 0 0 0 0
      1 1 1 1 1 1 0 0 = false := by decide

theorem WL4_COMP_W3_ble_revoke_accept :
    os_whole_wl_v4_access_os_wc_wl4_ble_revoke_ok_typed
      45 1048576 8 12 1 1 1 1 1 1 0 0 1 1 1 1 1 1 1 1 = true := by decide

theorem WL4_COMP_W4_ft_roam_accept :
    os_whole_wl_v4_access_os_wc_wl4_ft_roam_ok_typed
      43 262144 8 9 9 4 4 6 1 1 4660 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1
      1 16 1 0 1 0 0 = true := by decide

theorem WL4_COMP_W5_failover_accept_wland :
    os_whole_wl_v4_access_os_wc_wl4_failover_ok_typed
      43 262144 8 1 1 1 3 1 1 0 0 1 1 1 0 0 = true := by decide

theorem WL4_COMP_W5_failover_accept_wwand :
    os_whole_wl_v4_access_os_wc_wl4_failover_ok_typed
      39 262144 8 1 0 0 1 1 1 0 0 1 1 1 0 0 = true := by decide

theorem WL4_COMP_W6_owe_v4_accept :
    os_whole_wl_v4_access_os_wc_wl4_owe_v4_ok_typed
      43 262144 8 1 1 0 1 1 1 0 3 1 1 0 0 0 0 = true := by decide

-- ===========================================================================
-- 3. Formal State-Machine Model & Proofs for lib/os/vault_ble_bridge.aln
-- ===========================================================================

def VLT_LOCK_UNLOCKED : Nat := 1
def VLT_LOCK_LOCKED : Nat := 2
def VLT_LOCK_TERMINAL : Nat := 4
def VLT_MAX_ID : Nat := 4503599627370495
def VLT_KIND_OS_BLE_BOND : Nat := 12
def DOM_BLED : Nat := 45

def BLE_BOND_OP_SAVE : Nat := 1
def BLE_BOND_OP_LOAD : Nat := 2
def BLE_BOND_OP_REVOKE : Nat := 3
def BLE_BOND_OP_REVEAL : Nat := 16
def BLE_BOND_OP_EXPORT : Nat := 128
def BLE_BOND_OP_DELEGATE : Nat := 256

def BLE_BOND_STATE_ACTIVE : Nat := 1
def BLE_BOND_STATE_REVOKED : Nat := 2

structure WlVaultGateLock where
  vaultLockState : Nat
  vaultEpoch : Nat
  terminalLatched : Bool
  uncertainLockout : Bool
  deriving DecidableEq, Repr

def vltBleGateNew (lockState vaultEpoch : Nat) : WlVaultGateLock :=
  let ep := if vaultEpoch >= 1 then vaultEpoch else 1
  let term := lockState == VLT_LOCK_TERMINAL
  { vaultLockState := lockState, vaultEpoch := ep,
    terminalLatched := term, uncertainLockout := false }

def vltBleGateLock (g : WlVaultGateLock) : WlVaultGateLock :=
  if g.terminalLatched || g.vaultLockState == VLT_LOCK_TERMINAL || g.vaultEpoch >= VLT_MAX_ID then
    { g with vaultLockState := VLT_LOCK_TERMINAL, terminalLatched := true }
  else
    { g with vaultLockState := VLT_LOCK_LOCKED, vaultEpoch := g.vaultEpoch + 1, terminalLatched := false }

def vltBleGateUnlock (g : WlVaultGateLock) : Option WlVaultGateLock :=
  if g.terminalLatched || g.vaultLockState == VLT_LOCK_TERMINAL then
    none
  else if g.vaultEpoch >= VLT_MAX_ID then
    none
  else
    some { g with vaultLockState := VLT_LOCK_UNLOCKED, vaultEpoch := g.vaultEpoch + 1, terminalLatched := false }

def vltBleGateEnterTerminal (g : WlVaultGateLock) : WlVaultGateLock :=
  { g with vaultLockState := VLT_LOCK_TERMINAL, terminalLatched := true }

def vltBleGateLatchUncertain (g : WlVaultGateLock) : WlVaultGateLock :=
  { g with uncertainLockout := true }

def vltBleGateUnlockedP (g : WlVaultGateLock) (expVaultEpoch : Nat) : Bool :=
  g.vaultLockState == VLT_LOCK_UNLOCKED &&
  !g.terminalLatched &&
  !g.uncertainLockout &&
  expVaultEpoch >= 1 &&
  expVaultEpoch <= VLT_MAX_ID &&
  g.vaultEpoch == expVaultEpoch

def vltBleOpPolicyCheck (callerDom credKind op : Nat) : Bool :=
  if op == BLE_BOND_OP_REVEAL || op == BLE_BOND_OP_EXPORT || op == BLE_BOND_OP_DELEGATE then
    false
  else if callerDom != DOM_BLED then
    false
  else if credKind != VLT_KIND_OS_BLE_BOND then
    false
  else
    op == BLE_BOND_OP_SAVE || op == BLE_BOND_OP_LOAD || op == BLE_BOND_OP_REVOKE

structure ReadyBondRec where
  pairingAttemptId : Nat
  grantId : Nat
  peerIdLen : Nat
  ltkSlot : Nat
  peerIrkSlot : Nat
  localIrkSlot : Nat
  deriving DecidableEq, Repr

def readyRecordValidP (r : ReadyBondRec) : Bool :=
  r.pairingAttemptId >= 1 &&
  r.grantId >= 1 &&
  (r.peerIdLen == 32 || r.peerIdLen == 64) &&
  r.ltkSlot >= 1 && r.peerIrkSlot >= 1 && r.localIrkSlot >= 1 &&
  r.ltkSlot != r.peerIrkSlot && r.ltkSlot != r.localIrkSlot && r.peerIrkSlot != r.localIrkSlot

structure BondHandle where
  bondEpoch : Nat
  ltkSlotId : Nat
  peerIrkSlotId : Nat
  localIrkSlotId : Nat
  state : Nat
  deriving DecidableEq, Repr

def vltBleHandleRevoke (h : BondHandle) : Option BondHandle :=
  if h.bondEpoch >= VLT_MAX_ID then none
  else some { bondEpoch := h.bondEpoch + 1, ltkSlotId := 0, peerIrkSlotId := 0,
              localIrkSlotId := 0, state := BLE_BOND_STATE_REVOKED }

/-- VLT_BLE_terminal_sticky_lock: once WlVaultGateLock is terminal, lock preserves terminal latch. -/
theorem VLT_BLE_terminal_sticky_lock (g : WlVaultGateLock)
    (ht : g.terminalLatched = true \/ g.vaultLockState = VLT_LOCK_TERMINAL) :
    (vltBleGateLock g).terminalLatched = true /\
    (vltBleGateLock g).vaultLockState = VLT_LOCK_TERMINAL := by
  unfold vltBleGateLock
  rcases ht with h1 | h2
  · simp [h1]
  · simp [h2]

/-- VLT_BLE_terminal_refuses_unlock: once WlVaultGateLock is terminal, unlock is unconditionally refused. -/
theorem VLT_BLE_terminal_refuses_unlock (g : WlVaultGateLock)
    (ht : g.terminalLatched = true \/ g.vaultLockState = VLT_LOCK_TERMINAL) :
    vltBleGateUnlock g = none := by
  unfold vltBleGateUnlock
  rcases ht with h1 | h2
  · simp [h1]
  · simp [h2]

/-- VLT_BLE_terminal_sticky_uncertain: latching uncertain I/O preserves terminal state and sets lockout. -/
theorem VLT_BLE_terminal_sticky_uncertain (g : WlVaultGateLock)
    (ht : g.terminalLatched = true /\ g.vaultLockState = VLT_LOCK_TERMINAL) :
    (vltBleGateLatchUncertain g).terminalLatched = true /\
    (vltBleGateLatchUncertain g).vaultLockState = VLT_LOCK_TERMINAL /\
    (vltBleGateLatchUncertain g).uncertainLockout = true := by
  unfold vltBleGateLatchUncertain
  exact ⟨ht.1, ht.2, rfl⟩

/-- VLT_BLE_terminal_or_uncertain_never_unlocked: terminal or uncertain gate never reports unlocked. -/
theorem VLT_BLE_terminal_or_uncertain_never_unlocked (g : WlVaultGateLock) (exp : Nat)
    (hbad : g.terminalLatched = true \/ g.vaultLockState = VLT_LOCK_TERMINAL \/ g.uncertainLockout = true) :
    vltBleGateUnlockedP g exp = false := by
  unfold vltBleGateUnlockedP
  rcases hbad with h1 | h2 | h3
  · simp [h1]
  · simp [h2, VLT_LOCK_TERMINAL, VLT_LOCK_UNLOCKED]
  · simp [h3]

/-- VLT_BLE_max_id_lock_forces_terminal: VLT-MAX-ID epoch exhaustion forces sticky terminal on lock. -/
theorem VLT_BLE_max_id_lock_forces_terminal (g : WlVaultGateLock)
    (hmax : g.vaultEpoch >= VLT_MAX_ID) :
    (vltBleGateLock g).terminalLatched = true /\
    (vltBleGateLock g).vaultLockState = VLT_LOCK_TERMINAL := by
  unfold vltBleGateLock
  simp [hmax]

/-- VLT_BLE_max_id_unlock_refused: VLT-MAX-ID epoch exhaustion refuses unlock. -/
theorem VLT_BLE_max_id_unlock_refused (g : WlVaultGateLock)
    (hmax : g.vaultEpoch >= VLT_MAX_ID) :
    vltBleGateUnlock g = none := by
  unfold vltBleGateUnlock
  by_cases ht : g.terminalLatched || g.vaultLockState == VLT_LOCK_TERMINAL
  · simp [ht]
  · simp [ht, hmax]

/-- VLT_BLE_epoch_monotonic_lock: vaultEpoch never decreases across vltBleGateLock. -/
theorem VLT_BLE_epoch_monotonic_lock (g : WlVaultGateLock) :
    g.vaultEpoch <= (vltBleGateLock g).vaultEpoch := by
  unfold vltBleGateLock
  split <;> dsimp <;> omega

/-- VLT_BLE_epoch_strictly_monotonic_unlock: successful vltBleGateUnlock strictly increments vaultEpoch. -/
theorem VLT_BLE_epoch_strictly_monotonic_unlock (g g' : WlVaultGateLock)
    (hok : vltBleGateUnlock g = some g') :
    g'.vaultEpoch = g.vaultEpoch + 1 /\ g'.vaultLockState = VLT_LOCK_UNLOCKED := by
  unfold vltBleGateUnlock at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · injection hok with hEq
      subst hEq
      exact ⟨rfl, rfl⟩

/-- VLT_BLE_kind12_zero_reveal_export_delegate: VLT-KIND-OS-BLE-BOND(12) strictly forbids
    reveal(16), export(128), and delegate(256) for every caller domain (including DOM-BLED=45). -/
theorem VLT_BLE_kind12_zero_reveal_export_delegate (callerDom op : Nat)
    (hforbid : op = BLE_BOND_OP_REVEAL \/ op = BLE_BOND_OP_EXPORT \/ op = BLE_BOND_OP_DELEGATE) :
    vltBleOpPolicyCheck callerDom VLT_KIND_OS_BLE_BOND op = false := by
  unfold vltBleOpPolicyCheck
  rcases hforbid with rfl | rfl | rfl <;> rfl

/-- VLT_BLE_op_policy_sound: any admitted bridge operation is strictly DOM-BLED(45),
    VLT-KIND-OS-BLE-BOND(12), and one of {SAVE=1, LOAD=2, REVOKE=3}. -/
theorem VLT_BLE_op_policy_sound (callerDom credKind op : Nat)
    (hok : vltBleOpPolicyCheck callerDom credKind op = true) :
    callerDom = DOM_BLED /\ credKind = VLT_KIND_OS_BLE_BOND /\
    (op = BLE_BOND_OP_SAVE \/ op = BLE_BOND_OP_LOAD \/ op = BLE_BOND_OP_REVOKE) /\
    op ≠ BLE_BOND_OP_REVEAL /\ op ≠ BLE_BOND_OP_EXPORT /\ op ≠ BLE_BOND_OP_DELEGATE := by
  unfold vltBleOpPolicyCheck at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · rename_i h1 h2 h3
        simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.or_eq_true, beq_iff_eq] at h1 h2 h3 hok
        rcases hok with (rfl | rfl) | rfl <;>
          exact ⟨h2, h3, by omega, by decide, by decide, by decide⟩

/-- VLT_BLE_ready_record_distinct_slots: valid ReadyBondRecord guarantees non-zero pairwise
    distinct LTK, peer-IRK, and local-IRK KeySlotIds. -/
theorem VLT_BLE_ready_record_distinct_slots (r : ReadyBondRec)
    (hok : readyRecordValidP r = true) :
    r.ltkSlot >= 1 /\ r.peerIrkSlot >= 1 /\ r.localIrkSlot >= 1 /\
    r.ltkSlot ≠ r.peerIrkSlot /\ r.ltkSlot ≠ r.localIrkSlot /\ r.peerIrkSlot ≠ r.localIrkSlot := by
  unfold readyRecordValidP at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1.1.1.2, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩

/-- VLT_BLE_revoke_clears_key_slots: revoking a bond advances bondEpoch, sets state = REVOKED,
    and zeroes all three KeySlotId bindings. -/
theorem VLT_BLE_revoke_clears_key_slots (h h' : BondHandle)
    (hok : vltBleHandleRevoke h = some h') :
    h'.bondEpoch = h.bondEpoch + 1 /\
    h'.state = BLE_BOND_STATE_REVOKED /\
    h'.ltkSlotId = 0 /\ h'.peerIrkSlotId = 0 /\ h'.localIrkSlotId = 0 := by
  unfold vltBleHandleRevoke at hok
  split at hok
  · cases hok
  · injection hok with hEq
    subst hEq
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ===========================================================================
-- 4. Formal Model & Proofs for lib/os/boot_wl_v4_policy.aln (AOSWL1 v2 + AOSN1POL v7)
-- ===========================================================================

structure BootRadioRow where
  radioId : Nat
  driverDomId : Nat
  brokerDomId : Nat
  deriving DecidableEq, Repr

structure BootNetIfcV7 where
  ifcId : Nat
  hasV4 : Bool
  hasV6 : Bool
  oweUnauthAp : Bool
  gwMacPinned : Bool
  gwMacValidUnicast : Bool
  deriving DecidableEq, Repr

structure BootWlanProfV2 where
  radioId : Nat
  ifcId : Nat
  oweIpv4 : Bool
  deriving DecidableEq, Repr

structure BootWlV4JointPolicy where
  tier : Int
  radios : List BootRadioRow
  aosh1RadioIds : List Nat
  netIfcs : List BootNetIfcV7
  wlans : List BootWlanProfV2
  deriving DecidableEq, Repr

def radioRowValid (aosh1Ids : List Nat) (r : BootRadioRow) : Bool :=
  r.radioId >= 1 && r.driverDomId >= 1 && r.brokerDomId >= 1 &&
  r.driverDomId != r.brokerDomId && aosh1Ids.contains r.radioId

def netIfcV7Valid (ifc : BootNetIfcV7) : Bool :=
  ifc.ifcId >= 1 &&
  if ifc.oweUnauthAp && ifc.hasV4 then
    !ifc.hasV6 && ifc.gwMacPinned && ifc.gwMacValidUnicast
  else true

def findIfc (ifcs : List BootNetIfcV7) (iid : Nat) : Option BootNetIfcV7 :=
  match ifcs with
  | [] => none
  | x :: xs => if x.ifcId == iid then some x else findIfc xs iid

def wlanOweV4Parity (ifcs : List BootNetIfcV7) (w : BootWlanProfV2) : Bool :=
  match findIfc ifcs w.ifcId with
  | none => false
  | some ifc =>
      let netIsOweV4 := ifc.oweUnauthAp && ifc.hasV4
      (w.oweIpv4 == netIsOweV4) &&
      (if w.oweIpv4 then !ifc.hasV6 && ifc.gwMacPinned && ifc.gwMacValidUnicast else true)

def osBootValidateWlV4Joint (p : BootWlV4JointPolicy) : Bool :=
  decide (0 <= p.tier /\ p.tier <= 9) &&
  p.radios.all (radioRowValid p.aosh1RadioIds) &&
  p.netIfcs.all netIfcV7Valid &&
  p.wlans.all (wlanOweV4Parity p.netIfcs)

/-- BOOT_WL4_tier_in_range: joint boot validation enforces 0 <= tier <= 9. -/
theorem BOOT_WL4_tier_in_range (p : BootWlV4JointPolicy)
    (hok : osBootValidateWlV4Joint p = true) :
    0 <= p.tier /\ p.tier <= 9 := by
  unfold osBootValidateWlV4Joint at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1.1

/-- BOOT_WL4_tier_oob_refused: any tier outside 0..9 is rejected fail-closed. -/
theorem BOOT_WL4_tier_oob_refused (p : BootWlV4JointPolicy)
    (hoob : p.tier < 0 \/ p.tier > 9) :
    osBootValidateWlV4Joint p = false := by
  cases h : osBootValidateWlV4Joint p
  · rfl
  · have ht := BOOT_WL4_tier_in_range p h
    omega

/-- BOOT_WL4_nonzero_radio_and_dom_ids: every radio in a validated joint boot policy has
    non-zero radioId, non-zero distinct driverDomId/brokerDomId, and AOSH1 backing. -/
theorem BOOT_WL4_nonzero_radio_and_dom_ids (p : BootWlV4JointPolicy) (r : BootRadioRow)
    (hok : osBootValidateWlV4Joint p = true) (hmem : r ∈ p.radios) :
    r.radioId >= 1 /\ r.driverDomId >= 1 /\ r.brokerDomId >= 1 /\
    r.driverDomId ≠ r.brokerDomId /\ p.aosh1RadioIds.contains r.radioId = true := by
  unfold osBootValidateWlV4Joint at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have hr := hok.1.1.2 r hmem
  unfold radioRowValid at hr
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hr
  exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2, hr.2⟩

/-- BOOT_WL4_nonzero_ifc_id: every AOSN1POL v7 interface in a validated joint boot policy has ifcId >= 1. -/
theorem BOOT_WL4_nonzero_ifc_id (p : BootWlV4JointPolicy) (ifc : BootNetIfcV7)
    (hok : osBootValidateWlV4Joint p = true) (hmem : ifc ∈ p.netIfcs) :
    ifc.ifcId >= 1 := by
  unfold osBootValidateWlV4Joint at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have hi := hok.1.2 ifc hmem
  unfold netIfcV7Valid at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.1

/-- BOOT_WL4_owe_v4_bidirectional_parity: every WLAN row in a validated joint boot policy
    matches its AOSN1POL v7 interface's IPv4 OWE status, enforces IPv6 OWE exclusion, and
    requires a pinned valid unicast gateway MAC whenever IPv4 OWE is enabled. -/
theorem BOOT_WL4_owe_v4_bidirectional_parity (p : BootWlV4JointPolicy) (w : BootWlanProfV2)
    (hok : osBootValidateWlV4Joint p = true) (hmem : w ∈ p.wlans) :
    exists ifc, findIfc p.netIfcs w.ifcId = some ifc /\
      w.oweIpv4 = (ifc.oweUnauthAp && ifc.hasV4) /\
      (w.oweIpv4 = true ->
        ifc.hasV6 = false /\ ifc.gwMacPinned = true /\ ifc.gwMacValidUnicast = true) := by
  unfold osBootValidateWlV4Joint at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have hw := hok.2 w hmem
  unfold wlanOweV4Parity at hw
  cases hf : findIfc p.netIfcs w.ifcId with
  | none =>
    simp [hf] at hw
  | some ifc =>
    simp only [hf, Bool.and_eq_true, beq_iff_eq] at hw
    refine ⟨ifc, rfl, hw.1, ?_⟩
    intro htrue
    have h2 := hw.2
    simp only [htrue, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact ⟨h2.1.1, h2.1.2, h2.2⟩

/-- BOOT_WL4_owe_v4_rejects_unpinned_or_bad_mac: any AOSN1POL v7 IPv4 OWE interface with
    unpinned or invalid (multicast/all-zero) gateway MAC fails joint boot validation. -/
theorem BOOT_WL4_owe_v4_rejects_unpinned_or_bad_mac (p : BootWlV4JointPolicy) (ifc : BootNetIfcV7)
    (hmem : ifc ∈ p.netIfcs)
    (howe : ifc.oweUnauthAp = true /\ ifc.hasV4 = true)
    (hbad : ifc.gwMacPinned = false \/ ifc.gwMacValidUnicast = false \/ ifc.hasV6 = true) :
    osBootValidateWlV4Joint p = false := by
  cases h : osBootValidateWlV4Joint p
  · rfl
  · unfold osBootValidateWlV4Joint at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have hi := h.1.2 ifc hmem
    unfold netIfcV7Valid at hi
    simp only [howe.1, howe.2, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
               Bool.not_eq_true', decide_eq_true_eq] at hi
    rcases hbad with h1 | h2 | h3
    · rw [h1] at hi; exact False.elim (Bool.noConfusion hi.2.1.2)
    · rw [h2] at hi; exact False.elim (Bool.noConfusion hi.2.2)
    · rw [h3] at hi; exact False.elim (Bool.noConfusion hi.2.1.1)

end OsNetWlV4CompSafety
