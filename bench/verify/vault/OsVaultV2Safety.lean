-- @alien-proof: extracted
/-
  OsVaultV2Safety: universal Lean 4.36.0 safety theorems (V2_1..V2_17) of the AlienKey v2
  decision kernel (lib/os/vault_v2_access.aln), proved directly over the `_typed` companions
  of the mechanically extracted OsVaultV2Extracted:
    - V2_1  : Confined import rejects non-dom19, locked, ineligible kinds, delegable=1, capacity/quota overflow, or bad receipt.
    - V2_2  : Backup export forbids plaintext, non-exportable inclusion, non-TCB key entry, or missing op=256 receipt.
    - V2_3  : Backup restore requires valid mode (MERGE_UNLOCKED or GENESIS_ABSENT), AEAD/KDF/TCB key, eligible kinds, delegable=0 & op=1024 receipt.
    - V2_4  : Hardware unlock enforces backoff, single-flight attempt, active factor, COSE sig, UP/UV, challenge, RP hash, 32-B PRF & counter policy.
    - V2_5  : Passphrase-only unlock is strictly forbidden when hw_required != 0.
    - V2_6  : Pre-CAS Passkey UV=1 admit rejects agents, non-Passkeys, missing chrome CDJ, expired/reused/wrong-RP UV, or bad op=2048 receipt.
    - V2_7  : Post-CAS Passkey UV=1 sign cut enforces unlocked, live lock_ep, <= 300s UV freshness, durable CAS commit & exact sign_count+1.
    - V2_8  : AOSVLTSYNC1 wire admit enforces Ed25519 sig, group membership, non-self, AEAD, epoch floor, contiguous seq, skew bound, delegable=0 & quota.
    - V2_9  : Initiator sync group op enforces dom=19, finalized parent epoch, OOB fingerprint, exact prev_ep+1, quota sum <= 192 & op=4096 receipt.
    - V2_10 : Receiver epoch control rejects invalid sig, inactive/revoked sender, parent-digest mismatch, zero X25519, or bad snapshot digest.
    - V2_11 : Receiver epoch control rejects uncertified sibling replacement after binding ACK (ack_sent=1, win_cert=0) or advancing from unfinalized parent.
    - V2_12 : Root V2-9 join comparator is reflexive (idempotence of join).
    - V2_13 : Root V2-9 join comparator is antisymmetric (uniqueness of join / commutativity).
    - V2_14 : Root V2-9 join comparator is transitive (associativity of join).
    - V2_15 : Root V2-9 join comparator is total (every two states compare cleanly).
    - V2_16 : Root V2-9 guarantees TOMBSTONE (op=2) strictly dominates UPSERT (op=1) at equal (ms, cnt) across ALL devices.
    - V2_17 : Pigeonhole quorum intersection lemma: any two strict majorities of parent.members intersect (a1*2 > n /\ a2*2 > n -> a1 + a2 > n).

  Standard Lean axioms only (propext, Quot.sound, Classical.choice); zero sorry, zero custom axioms,
  zero native_decide, -DwarningAsError=true, 100% #print axioms audited.
  Specification: docs/ALIEN-OS-VAULT-V2-DESIGN.md (Approved v6.1, Section 3).
-/

import AlienPrelude
import OsVaultV2Extracted

open AlienPrelude
open OsVaultV2Extracted

namespace OsVaultV2Safety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

private theorem W {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  by_cases hge : 0 <= n
  · have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]; split <;> omega
  · have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 = n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [← h1]; exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]; split <;> omega

private theorem W_add {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hs : inFix61 (a + b)) :
    aFxWrap (aFxAddInt a b) = a + b := by
  unfold aFxAddInt; rw [W ha, W hb, W hs, W hs]

private theorem W_sub {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hd : inFix61 (a - b)) :
    aFxWrap (aFxSubInt a b) = a - b := by
  unfold aFxSubInt; rw [W ha, W hb, W hd, W hd]

private theorem dite_true_iff {p : Prop} [Decidable p] {e : Bool} :
    ((if _h : p then e else false) = true) <-> (p /\ e = true) := by
  by_cases hp : p <;> simp [hp]

private theorem valid_id_imp {x : Int} (hx : inFix61 x)
    (h : os_vault_v2_access_valid_id_p_typed x = true) :
    1 <= x /\ x <= 4503599627370495 := by
  unfold os_vault_v2_access_valid_id_p_typed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, W hx] at h
  have w1 : aFxWrap 1 = 1 := rfl
  have wm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  rw [w1, wm] at h; omega

private theorem valid_ts_imp {x : Int} (hx : inFix61 x)
    (h : os_vault_v2_access_valid_ts_p_typed x = true) :
    0 <= x /\ x <= 4503599627370495 := by
  unfold os_vault_v2_access_valid_ts_p_typed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, W hx] at h
  have w0 : aFxWrap 0 = 0 := rfl
  have wm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  rw [w0, wm] at h; omega

private theorem rcpt_imp {rv ru rcd rtk ro eo ram rdm rbe rle rde rdec nm rexp : Int}
    (h1 : inFix61 rv) (h2 : inFix61 ru) (h3 : inFix61 rcd) (h4 : inFix61 rtk)
    (h5 : inFix61 ro) (h6 : inFix61 eo) (h7 : inFix61 ram) (h8 : inFix61 rdm)
    (h9 : inFix61 rbe) (h10 : inFix61 rle) (h11 : inFix61 rde) (h12 : inFix61 rdec)
    (h13 : inFix61 nm) (h14 : inFix61 rexp)
    (h : os_vault_v2_access_action_rcpt_ok_typed rv ru rcd rtk ro eo ram rdm rbe rle rde rdec nm rexp = true) :
    rv = 1 /\ ru = 1 /\ rcd = 18 /\ rtk = 7 /\ ro = eo /\ ram = 1 /\ rdm = 1 /\
    rbe = 1 /\ rle = 1 /\ rde = 1 /\ rdec = 1 /\ 1 <= nm /\ nm <= rexp /\ rexp <= 4503599627370495 := by
  unfold os_vault_v2_access_action_rcpt_ok_typed at h
  simp only [dite_true_iff, Bool.and_eq_true, decide_eq_true_eq, W h1, W h2, W h3, W h4,
             W h5, W h6, W h7, W h8, W h9, W h10, W h11, W h12, W h13, W h14] at h
  have w1 : aFxWrap 1 = 1 := rfl
  have w7 : aFxWrap 7 = 7 := rfl
  have w18 : aFxWrap 18 = 18 := rfl
  rw [w1, w7, w18] at h
  have hn := valid_id_imp h13 h.2.2.2.2.2.2.2.2.2.2.2.1
  have he := valid_id_imp h14 h.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-- V2_1: Import enforces dom=19, unlocked, eligible kinds, delegable=0, checked capacity/quota & op=128 receipt. -/
theorem V2_1_import_safety
    (cd cu unl ib rc lc ores oq ac se ke adz rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp : Int)
    (hcd : inFix61 cd) (hcu : inFix61 cu) (hunl : inFix61 unl) (hib : inFix61 ib)
    (hrc : inFix61 rc) (hlc : inFix61 lc) (hores : inFix61 ores) (hoq : inFix61 oq)
    (hac : inFix61 ac) (hse : inFix61 se) (hke : inFix61 ke) (hadz : inFix61 adz)
    (h1 : inFix61 rv) (h2 : inFix61 ru) (h3 : inFix61 rcd) (h4 : inFix61 rtk)
    (h5 : inFix61 ro) (h6 : inFix61 ram) (h7 : inFix61 rdm) (h8 : inFix61 rbe)
    (h9 : inFix61 rle) (h10 : inFix61 rde) (h11 : inFix61 rdec) (h12 : inFix61 nm) (h13 : inFix61 rexp)
    (hok : os_vault_v2_access_os_vlt_v2_import_ok_typed cd cu unl ib rc lc ores oq ac se ke adz
             rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp = true) :
    cd = 19 /\ cu = 0 /\ unl = 1 /\ ke = 1 /\ adz = 1 /\
    0 <= rc /\ 1 <= ac /\ rc + ac <= 192 /\ (se = 1 -> ores + ac <= oq) /\
    rv = 1 /\ ru = 1 /\ ro = 128 /\ rdec = 1 /\ nm <= rexp := by
  unfold os_vault_v2_access_os_vlt_v2_import_ok_typed at hok
  simp only [dite_true_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
             W hcd, W hcu, W hunl, W hib, W hrc, W hlc, W hores, W hoq, W hac, W hse, W hke, W hadz] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w19 : aFxWrap 19 = 19 := rfl
  have w64 : aFxWrap 64 = 64 := rfl
  have w192 : aFxWrap 192 = 192 := rfl
  have w4m : aFxWrap 4194304 = 4194304 := rfl
  rw [w0, w1, w19, w64, w192, w4m] at hok
  rcases hok with ⟨r_cd, r_cu, r_u, _, _, r_rc0, r_rc1, _, _, r_or0, r_or1, r_oq0, r_oq1, r_ac0, r_ac1, r_cap, _, r_q, r_ke, r_adz, r_rcpt⟩
  have h192 : inFix61 192 := by unfold inFix61; omega
  have hsub1 := W_sub h192 hrc (by unfold inFix61; omega)
  rw [hsub1] at r_cap
  have hrcpt := rcpt_imp h1 h2 h3 h4 h5 (by unfold inFix61; omega) h6 h7 h8 h9 h10 h11 h12 h13 r_rcpt
  refine ⟨r_cd, r_cu, r_u, r_ke, r_adz, r_rc0, r_ac0, by omega, ?_, hrcpt.1, hrcpt.2.1, hrcpt.2.2.2.2.1, hrcpt.2.2.2.2.2.2.2.2.2.2.1, hrcpt.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  intro hse1
  rcases r_q with h0 | ⟨hle, hsub2⟩
  · omega
  · have hsubq := W_sub hoq hores (by unfold inFix61; omega)
    rw [hsubq] at hsub2; omega

/-- V2_2: Export unconditionally forbids plaintext, excludes non-exportables, requires TCB key & op=256 receipt. -/
theorem V2_2_export_encrypted_only
    (cd cu unl eo ko ne kt kc rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp : Int)
    (hcd : inFix61 cd) (hcu : inFix61 cu) (hunl : inFix61 unl) (heo : inFix61 eo)
    (hko : inFix61 ko) (hne : inFix61 ne) (hkt : inFix61 kt) (hkc : inFix61 kc)
    (h1 : inFix61 rv) (h2 : inFix61 ru) (h3 : inFix61 rcd) (h4 : inFix61 rtk)
    (h5 : inFix61 ro) (h6 : inFix61 ram) (h7 : inFix61 rdm) (h8 : inFix61 rbe)
    (h9 : inFix61 rle) (h10 : inFix61 rde) (h11 : inFix61 rdec) (h12 : inFix61 nm) (h13 : inFix61 rexp)
    (hok : os_vault_v2_access_os_vlt_v2_export_ok_typed cd cu unl eo ko ne kt kc
             rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp = true) :
    cd = 19 /\ unl = 1 /\ eo = 1 /\ ko = 1 /\ ne = 1 /\ kt = 1 /\ kc = 1 /\
    rv = 1 /\ ru = 1 /\ ro = 256 /\ rdec = 1 := by
  unfold os_vault_v2_access_os_vlt_v2_export_ok_typed at hok
  simp only [dite_true_iff, decide_eq_true_eq, W hcd, W hcu, W hunl, W heo, W hko, W hne, W hkt, W hkc] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w19 : aFxWrap 19 = 19 := rfl
  rw [w0, w1, w19] at hok
  rcases hok with ⟨r1, _, r2, r3, r4, r5, r6, r7, r8⟩
  have hrcpt := rcpt_imp h1 h2 h3 h4 h5 (by unfold inFix61; omega) h6 h7 h8 h9 h10 h11 h12 h13 r8
  exact ⟨r1, r2, r3, r4, r5, r6, r7, hrcpt.1, hrcpt.2.1, hrcpt.2.2.2.2.1, hrcpt.2.2.2.2.2.2.2.2.2.2.1⟩

/-- V2_3: Restore enforces valid mode (MERGE_UNLOCKED or GENESIS_ABSENT), AEAD, TCB key, eligible kinds, delegable=0 & op=1024 receipt. -/
theorem V2_3_restore_safety
    (cd cu rm vs sa npl ib ae ko kt rc lc ores oq ac se ke adz rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp : Int)
    (hcd : inFix61 cd) (hcu : inFix61 cu) (hrm : inFix61 rm) (hvs : inFix61 vs)
    (hsa : inFix61 sa) (hnpl : inFix61 npl) (hib : inFix61 ib) (hae : inFix61 ae)
    (hko : inFix61 ko) (hkt : inFix61 kt) (hrc : inFix61 rc) (hlc : inFix61 lc)
    (hores : inFix61 ores) (hoq : inFix61 oq) (hac : inFix61 ac) (hse : inFix61 se)
    (hke : inFix61 ke) (hadz : inFix61 adz)
    (h1 : inFix61 rv) (h2 : inFix61 ru) (h3 : inFix61 rcd) (h4 : inFix61 rtk)
    (h5 : inFix61 ro) (h6 : inFix61 ram) (h7 : inFix61 rdm) (h8 : inFix61 rbe)
    (h9 : inFix61 rle) (h10 : inFix61 rde) (h11 : inFix61 rdec) (h12 : inFix61 nm) (h13 : inFix61 rexp)
    (hok : os_vault_v2_access_os_vlt_v2_restore_ok_typed cd cu rm vs sa npl ib ae ko kt rc lc ores oq ac se ke adz
             rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp = true) :
    cd = 19 /\ ae = 1 /\ ko = 1 /\ kt = 1 /\ ke = 1 /\ adz = 1 /\
    ((rm = 1 /\ vs = 1) \/ (rm = 2 /\ vs = 0 /\ sa = 1)) /\
    rc + ac <= 192 /\ ro = 1024 /\ ru = 1 := by
  unfold os_vault_v2_access_os_vlt_v2_restore_ok_typed at hok
  simp only [dite_true_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
             W hcd, W hcu, W hrm, W hvs, W hsa, W hnpl, W hib, W hae, W hko, W hkt,
             W hrc, W hlc, W hores, W hoq, W hac, W hse, W hke, W hadz] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w19 : aFxWrap 19 = 19 := rfl
  have w64 : aFxWrap 64 = 64 := rfl
  have w128 : aFxWrap 128 = 128 := rfl
  have w192 : aFxWrap 192 = 192 := rfl
  have w4m : aFxWrap 4194304 = 4194304 := rfl
  rw [w0, w1, w2, w19, w64, w128, w192, w4m] at hok
  rcases hok with ⟨r_cd, _, r_mode, _, _, r_ae, r_ko, r_kt, r_rc0, r_rc1, _, _, _, _, _, _, r_ac0, r_ac1, r_cap, _, _, r_ke, r_adz, r_rcpt⟩
  have h192 : inFix61 192 := by unfold inFix61; omega
  have hsub1 := W_sub h192 hrc (by unfold inFix61; omega)
  rw [hsub1] at r_cap
  have hrcpt := rcpt_imp h1 h2 h3 h4 h5 (show inFix61 1024 from by unfold inFix61; omega) h6 h7 h8 h9 h10 h11 h12 h13 r_rcpt
  refine ⟨r_cd, r_ae, r_ko, r_kt, r_ke, r_adz, ?_, by omega, hrcpt.2.2.2.2.1, hrcpt.2.1⟩
  rcases r_mode with ⟨hrm1, hvs1⟩ | ⟨⟨⟨⟨hrm2, hvs0⟩, hsa1⟩, _⟩, _⟩
  · exact Or.inl ⟨hrm1, hvs1⟩
  · exact Or.inr ⟨hrm2, hvs0, hsa1⟩

/-- V2_4: Hardware unlock requires backoff satisfaction, verified attempt, active factor, COSE sig, UP/UV, 32-B PRF & monotonic counter. -/
theorem V2_4_hw_unlock_safety
    (nm bo fs pl ko aid laid ast au beq leq deq ieq bgeq vgeq dgeq ds vs qs fro
     fa sig up uv ch rp prf cs scp scn : Int)
    (hnm : inFix61 nm) (hbo : inFix61 bo) (hfs : inFix61 fs) (hpl : inFix61 pl) (hko : inFix61 ko)
    (haid : inFix61 aid) (hlaid : inFix61 laid) (hast : inFix61 ast) (hau : inFix61 au)
    (hbeq : inFix61 beq) (hleq : inFix61 leq) (hdeq : inFix61 deq) (hieq : inFix61 ieq)
    (hbgeq : inFix61 bgeq) (hvgeq : inFix61 vgeq) (hdgeq : inFix61 dgeq)
    (hds : inFix61 ds) (hvs : inFix61 vs) (hqs : inFix61 qs) (hfro : inFix61 fro)
    (hfa : inFix61 fa) (hsig : inFix61 sig) (hup : inFix61 up) (huv : inFix61 uv)
    (hch : inFix61 ch) (hrp : inFix61 rp) (hprf : inFix61 prf) (hcs : inFix61 cs)
    (hscp : inFix61 scp) (hscn : inFix61 scn)
    (hok : os_vault_v2_access_os_vlt_v2_hw_unlock_ok_typed nm bo fs pl ko aid laid ast au beq leq deq ieq
             bgeq vgeq dgeq ds vs qs fro fa sig up uv ch rp prf cs scp scn = true) :
    nm >= bo /\ aid = laid /\ ast = 1 /\ au = 1 /\ fa = 1 /\ sig = 1 /\ up = 1 /\ uv = 1 /\
    ch = 1 /\ rp = 1 /\ prf = 32 /\ (cs = 1 -> scn > scp) /\
    (cs = 0 -> (scp = 0 /\ scn = 0) \/ scn > scp) := by
  unfold os_vault_v2_access_os_vlt_v2_hw_unlock_ok_typed at hok
  simp only [dite_true_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
             W hnm, W hbo, W hfs, W hpl, W hko, W haid, W hlaid, W hast, W hau,
             W hbeq, W hleq, W hdeq, W hieq, W hbgeq, W hvgeq, W hdgeq, W hds, W hvs, W hqs, W hfro,
             W hfa, W hsig, W hup, W huv, W hch, W hrp, W hprf, W hcs, W hscp, W hscn] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w32 : aFxWrap 32 = 32 := rfl
  have w128 : aFxWrap 128 = 128 := rfl
  have w1000 : aFxWrap 1000 = 1000 := rfl
  have wu32 : aFxWrap 4294967295 = 4294967295 := rfl
  have wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  rw [w0, w1, w2, w32, w128, w1000, wu32, wmax] at hok
  rcases hok with ⟨_, _, _, r_bo, _, _, _, _, _, _, r_aid, r_ast, r_au, _, _, _, _, _, _, _, _, _, _, _,
                   r_fa, r_sig, r_up, r_uv, r_ch, r_rp, r_prf, _, _, _, _, _, r_cnt⟩
  refine ⟨r_bo, r_aid, r_ast, r_au, r_fa, r_sig, r_up, r_uv, r_ch, r_rp, r_prf, ?_, ?_⟩
  · intro h1; rcases r_cnt with ⟨h0, _⟩ | ⟨_, hgt⟩ <;> omega
  · intro h0
    rcases r_cnt with ⟨_, hcond⟩ | ⟨h1, _⟩
    · exact hcond
    · omega

/-- V2_5: Passphrase-only unlock is unconditionally denied when hw_required != 0. -/
theorem V2_5_hw_required_blocks_pass_only (hr : Int) (hhr : inFix61 hr) :
    os_vault_v2_access_os_vlt_v2_pass_only_allowed_p_typed hr = true <-> hr = 0 := by
  unfold os_vault_v2_access_os_vlt_v2_pass_only_allowed_p_typed
  have w0 : aFxWrap 0 = 0 := rfl
  rw [W hhr, w0]; simp

/-- V2_6: Pre-CAS Passkey UV=1 admit forbids agents, enforces dom=19, kind=9, chrome CDJ, single-use <= 300s UV & op=2048 receipt. -/
theorem V2_6_passkey_uv1_admit_safety
    (cd cu isa unl ck cdj rpm uvv uvu uvbe uvcd uvl ll uvrp uvts nm0 st mu sc
     rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp : Int)
    (hcd : inFix61 cd) (hcu : inFix61 cu) (hisa : inFix61 isa) (hunl : inFix61 unl)
    (hck : inFix61 ck) (hcdj : inFix61 cdj) (hrpm : inFix61 rpm)
    (huvv : inFix61 uvv) (huvu : inFix61 uvu) (huvbe : inFix61 uvbe) (huvcd : inFix61 uvcd)
    (huvl : inFix61 uvl) (hll : inFix61 ll) (huvrp : inFix61 uvrp)
    (huvts : inFix61 uvts) (hnm0 : inFix61 nm0) (hst : inFix61 st) (hmu : inFix61 mu) (hsc : inFix61 sc)
    (h1 : inFix61 rv) (h2 : inFix61 ru) (h3 : inFix61 rcd) (h4 : inFix61 rtk)
    (h5 : inFix61 ro) (h6 : inFix61 ram) (h7 : inFix61 rdm) (h8 : inFix61 rbe)
    (h9 : inFix61 rle) (h10 : inFix61 rde) (h11 : inFix61 rdec) (h12 : inFix61 nm) (h13 : inFix61 rexp)
    (hok : os_vault_v2_access_os_vlt_v2_passkey_uv1_admit_ok_typed cd cu isa unl ck cdj rpm uvv uvu uvbe
             uvcd uvl ll uvrp uvts nm0 st mu sc rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp = true) :
    cd = 19 /\ isa = 0 /\ ck = 9 /\ cdj = 1 /\ rpm = 1 /\ uvv = 1 /\ uvu = 1 /\
    uvl = ll /\ uvrp = 1 /\ nm0 - uvts <= 300000 /\ st = 1 /\ mu = 1 /\ ro = 2048 /\ ru = 1 := by
  unfold os_vault_v2_access_os_vlt_v2_passkey_uv1_admit_ok_typed at hok
  simp only [dite_true_iff, decide_eq_true_eq, W hcd, W hcu, W hisa, W hunl, W hck, W hcdj, W hrpm,
             W huvv, W huvu, W huvbe, W huvcd, W huvl, W hll, W huvrp, W huvts, W hnm0, W hst, W hmu, W hsc] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w9 : aFxWrap 9 = 9 := rfl
  have w19 : aFxWrap 19 = 19 := rfl
  have w300k : aFxWrap 300000 = 300000 := rfl
  have wu32 : aFxWrap 4294967295 = 4294967295 := rfl
  rw [w0, w1, w9, w19, w300k, wu32] at hok
  rcases hok with ⟨r_cd, _, r_isa, _, r_ck, r_cdj, r_rpm, r_uvv, r_uvu, _, _, _, r_lep, r_rp,
                   r_uvts_v, r_nm0_v, r_le, r_age, r_st, r_mu, _, _, r_rcpt⟩
  have hts := valid_id_imp huvts r_uvts_v
  have hnmv := valid_id_imp hnm0 r_nm0_v
  have hsub := W_sub hnm0 huvts (by unfold inFix61; omega)
  rw [hsub] at r_age
  have hrcpt := rcpt_imp h1 h2 h3 h4 h5 (by unfold inFix61; omega) h6 h7 h8 h9 h10 h11 h12 h13 r_rcpt
  exact ⟨r_cd, r_isa, r_ck, r_cdj, r_rpm, r_uvv, r_uvu, r_lep, r_rp, r_age, r_st, r_mu, hrcpt.2.2.2.2.1, hrcpt.2.1⟩

/-- V2_7: Post-CAS Passkey UV=1 sign cut requires unlocked, live lock_ep, <= 300s UV freshness, durable CAS & exact sc+1. -/
theorem V2_7_passkey_uv1_sign_safety
    (unl uvl ll uvts nm0 cok cce osc nsc : Int)
    (hunl : inFix61 unl) (huvl : inFix61 uvl) (hll : inFix61 ll) (huvts : inFix61 uvts)
    (hnm0 : inFix61 nm0) (hcok : inFix61 cok) (hcce : inFix61 cce) (hosc : inFix61 osc) (hnsc : inFix61 nsc)
    (hok : os_vault_v2_access_os_vlt_v2_passkey_uv1_sign_ok_typed unl uvl ll uvts nm0 cok cce osc nsc = true) :
    unl = 1 /\ uvl = ll /\ nm0 - uvts <= 300000 /\ cok = 1 /\ cce = 1 /\ nsc = osc + 1 := by
  unfold os_vault_v2_access_os_vlt_v2_passkey_uv1_sign_ok_typed at hok
  simp only [dite_true_iff, decide_eq_true_eq, W hunl, W huvl, W hll, W huvts, W hnm0, W hcok, W hcce, W hosc, W hnsc] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w300k : aFxWrap 300000 = 300000 := rfl
  have wu32 : aFxWrap 4294967295 = 4294967295 := rfl
  rw [w0, w1, w300k, wu32] at hok
  rcases hok with ⟨r_u, _, r_l, r_ts, r_nm, r_le, r_age, r_c, r_ce, r_s0, r_s1, r_nsc⟩
  have hts := valid_id_imp huvts r_ts
  have hnmv := valid_id_imp hnm0 r_nm
  have h1k : inFix61 1 := by unfold inFix61; omega
  have hsub := W_sub hnm0 huvts (by unfold inFix61; omega)
  have hadd := W_add hosc h1k (by unfold inFix61; omega)
  rw [hsub] at r_age
  rw [hadd] at r_nsc
  exact ⟨r_u, r_l, r_age, r_c, r_ce, r_nsc⟩

/-- V2_8: AOSVLTSYNC1 wire admit enforces Ed25519 sig, group membership, non-self, AEAD, epoch floor, contiguous seq, skew, delegable=0 & quota. -/
theorem V2_8_sync_wire_admit_safety
    (unl sig ig iself ae ueq ekeq pheq db sep mep sf pls dseq sop hms wms hcnt hgt adel cq : Int)
    (hunl : inFix61 unl) (hsig : inFix61 sig) (hig : inFix61 ig) (hiself : inFix61 iself)
    (hae : inFix61 ae) (hueq : inFix61 ueq) (hekeq : inFix61 ekeq) (hpheq : inFix61 pheq)
    (hdb : inFix61 db) (hsep : inFix61 sep) (hmep : inFix61 mep) (hsf : inFix61 sf)
    (hpls : inFix61 pls) (hdseq : inFix61 dseq) (hsop : inFix61 sop)
    (hhms : inFix61 hms) (hwms : inFix61 wms) (hhcnt : inFix61 hcnt)
    (hhgt : inFix61 hgt) (hadel : inFix61 adel) (hcq : inFix61 cq)
    (hok : os_vault_v2_access_os_vlt_v2_sync_wire_admit_ok_typed unl sig ig iself ae ueq ekeq pheq
             db sep mep sf pls dseq sop hms wms hcnt hgt adel cq = true) :
    sig = 1 /\ ig = 1 /\ iself = 0 /\ ae = 1 /\ sep = mep /\ dseq = pls + 1 /\
    hms <= wms + 600000 /\ adel = 0 /\ cq = 1 := by
  unfold os_vault_v2_access_os_vlt_v2_sync_wire_admit_ok_typed at hok
  simp only [dite_true_iff, Bool.or_eq_true, decide_eq_true_eq,
             W hunl, W hsig, W hig, W hiself, W hae, W hueq, W hekeq, W hpheq, W hdb, W hsep,
             W hmep, W hsf, W hpls, W hdseq, W hsop, W hhms, W hwms, W hhcnt, W hhgt, W hadel, W hcq] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w8k : aFxWrap 8192 = 8192 := rfl
  have w65k : aFxWrap 65535 = 65535 := rfl
  have w1m : aFxWrap 1048576 = 1048576 := rfl
  have wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  have h1k : inFix61 1 := by unfold inFix61; omega
  have h600k : inFix61 600000 := by unfold inFix61; omega
  have hmaxk : inFix61 4503599627370495 := by unfold inFix61; omega
  have wsubm : aFxWrap (aFxSubInt 4503599627370495 600000) = 4503599627370495 - 600000 :=
    W_sub hmaxk h600k (by unfold inFix61; omega)
  rw [w0, w1, w2, w8k, w65k, w1m, wmax, wsubm] at hok
  rcases hok with ⟨_, r_sig, r_ig, r_is, r_ae, _, _, _, _, _, _, _, r_ep, _, _, r_p0, r_p1, r_dq, _,
                   _, r_wv, r_wcap, r_sk, _, _, _, r_ad, r_cq⟩
  have hadd1 := W_add hpls h1k (by unfold inFix61; omega)
  have hwm := valid_id_imp hwms r_wv
  have hadd2 := W_add hwms h600k (by unfold inFix61; omega)
  rw [hadd1] at r_dq
  rw [hadd2] at r_sk
  exact ⟨r_sig, r_ig, r_is, r_ae, r_ep, r_dq, r_sk, r_ad, r_cq⟩

/-- V2_9: Initiator sync group op enforces finalized parent, OOB fp, exact prev_ep+1, quota sum <= 192 & op=4096 receipt. -/
theorem V2_9_group_op_initiator_safety
    (cd cu unl pf oob pep nep mc sq xnz pm ip rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp : Int)
    (hcd : inFix61 cd) (hcu : inFix61 cu) (hunl : inFix61 unl) (hpf : inFix61 pf) (hoob : inFix61 oob)
    (hpep : inFix61 pep) (hnep : inFix61 nep) (hmc : inFix61 mc) (hsq : inFix61 sq) (hxnz : inFix61 xnz)
    (hpm : inFix61 pm) (hip : inFix61 ip)
    (h1 : inFix61 rv) (h2 : inFix61 ru) (h3 : inFix61 rcd) (h4 : inFix61 rtk)
    (h5 : inFix61 ro) (h6 : inFix61 ram) (h7 : inFix61 rdm) (h8 : inFix61 rbe)
    (h9 : inFix61 rle) (h10 : inFix61 rde) (h11 : inFix61 rdec) (h12 : inFix61 nm) (h13 : inFix61 rexp)
    (hok : os_vault_v2_access_os_vlt_v2_group_op_ok_typed cd cu unl pf oob pep nep mc sq xnz pm ip
             rv ru rcd rtk ro ram rdm rbe rle rde rdec nm rexp = true) :
    cd = 19 /\ pf = 1 /\ oob = 1 /\ nep = pep + 1 /\ sq = 1 /\ xnz = 1 /\
    (pm <= 2 -> ip = 1) /\ ro = 4096 /\ ru = 1 := by
  unfold os_vault_v2_access_os_vlt_v2_group_op_ok_typed at hok
  simp only [dite_true_iff, Bool.or_eq_true, decide_eq_true_eq,
             W hcd, W hcu, W hunl, W hpf, W hoob, W hpep, W hnep, W hmc, W hsq, W hxnz, W hpm, W hip] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w16 : aFxWrap 16 = 16 := rfl
  have w19 : aFxWrap 19 = 19 := rfl
  have wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  rw [w0, w1, w2, w16, w19, wmax] at hok
  rcases hok with ⟨r_cd, _, _, r_pf, r_oob, r_p0, r_p1, r_nep, _, _, r_sq, r_x, _, _, r_pr, r_rcpt⟩
  have h1k : inFix61 1 := by unfold inFix61; omega
  have hadd := W_add hpep h1k (by unfold inFix61; omega)
  rw [hadd] at r_nep
  have hrcpt := rcpt_imp h1 h2 h3 h4 h5 (show inFix61 4096 from by unfold inFix61; omega) h6 h7 h8 h9 h10 h11 h12 h13 r_rcpt
  refine ⟨r_cd, r_pf, r_oob, r_nep, r_sq, r_x, ?_, hrcpt.2.2.2.2.1, hrcpt.2.1⟩
  intro hle; rcases r_pr with hgt | hip1 <;> omega

/-- V2_10: Receiver epoch control requires valid sig, active non-revoked sender, parent-digest match, non-zero X25519 & snapshot. -/
theorem V2_10_group_ctrl_recv_auth
    (unl sig sap srw pcd mc xnz sn cep pep nep pm spr cf ack sb wc : Int)
    (hunl : inFix61 unl) (hsig : inFix61 sig) (hsap : inFix61 sap) (hsrw : inFix61 srw)
    (hpcd : inFix61 pcd) (hmc : inFix61 mc) (hxnz : inFix61 xnz) (hsn : inFix61 sn)
    (hcep : inFix61 cep) (hpep : inFix61 pep) (hnep : inFix61 nep) (hpm : inFix61 pm) (hspr : inFix61 spr)
    (hcf : inFix61 cf) (hack : inFix61 ack) (hsb : inFix61 sb) (hwc : inFix61 wc)
    (hok : os_vault_v2_access_os_vlt_v2_group_ctrl_recv_ok_typed unl sig sap srw pcd mc xnz sn
             cep pep nep pm spr cf ack sb wc = true) :
    sig = 1 /\ sap = 1 /\ srw = 0 /\ pcd = 1 /\ xnz = 1 /\ sn = 1 /\ (pm <= 2 -> spr = 1) := by
  unfold os_vault_v2_access_os_vlt_v2_group_ctrl_recv_ok_typed at hok
  simp only [dite_true_iff, Bool.or_eq_true, decide_eq_true_eq,
             W hunl, W hsig, W hsap, W hsrw, W hpcd, W hmc, W hxnz, W hsn,
             W hcep, W hpep, W hnep, W hpm, W hspr, W hcf, W hack, W hsb, W hwc] at hok
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w16 : aFxWrap 16 = 16 := rfl
  have wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  rw [w0, w1, w2, w16, wmax] at hok
  rcases hok with ⟨_, r_sig, r_sap, r_srw, r_pcd, _, _, r_x, r_sn, _, _, _, _, _, _, _, r_pr, _⟩
  refine ⟨r_sig, r_sap, r_srw, r_pcd, r_x, r_sn, ?_⟩
  intro hle; rcases r_pr with hgt | hs1 <;> omega

/-- V2_11: Receiver rejects uncertified sibling replacement after binding ACK (ack=1, win_cert=0) AND rejects advancing from unfinalized parent. -/
theorem V2_11_group_ctrl_binding_ack_and_finality_barrier
    (unl sig sap srw pcd mc xnz sn cep pep nep pm spr cf ack sb wc : Int)
    (hunl : inFix61 unl) (hsig : inFix61 sig) (hsap : inFix61 sap) (hsrw : inFix61 srw)
    (hpcd : inFix61 pcd) (hmc : inFix61 mc) (hxnz : inFix61 xnz) (hsn : inFix61 sn)
    (hcep : inFix61 cep) (hpep : inFix61 pep) (hnep : inFix61 nep) (hpm : inFix61 pm) (hspr : inFix61 spr)
    (hcf : inFix61 cf) (hack : inFix61 ack) (hsb : inFix61 sb) (hwc : inFix61 wc)
    (hbad : (cf = 0 /\ nep = cep + 1) \/ (cf = 0 /\ nep = cep /\ ack = 1 /\ wc = 0)) :
    os_vault_v2_access_os_vlt_v2_group_ctrl_recv_ok_typed unl sig sap srw pcd mc xnz sn
      cep pep nep pm spr cf ack sb wc = false := by
  cases hres : os_vault_v2_access_os_vlt_v2_group_ctrl_recv_ok_typed unl sig sap srw pcd mc xnz sn
      cep pep nep pm spr cf ack sb wc
  · rfl
  · unfold os_vault_v2_access_os_vlt_v2_group_ctrl_recv_ok_typed at hres
    simp only [dite_true_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
               W hunl, W hsig, W hsap, W hsrw, W hpcd, W hmc, W hxnz, W hsn,
               W hcep, W hpep, W hnep, W hpm, W hspr, W hcf, W hack, W hsb, W hwc] at hres
    have w0 : aFxWrap 0 = 0 := rfl
    have w1 : aFxWrap 1 = 1 := rfl
    rw [w0, w1] at hres
    rcases hres with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_br⟩
    rcases r_br with (⟨⟨hcf1, _⟩, _⟩ | ⟨⟨⟨⟨⟨_, _⟩, hack0⟩, hnepc⟩, _⟩, _⟩) | ⟨⟨⟨⟨_, _⟩, hnepc⟩, _⟩, hwc1⟩ <;> omega

-- ===========================================================================
-- V2_12..V2_16: Root V2-9 Extracted Total-Order Join-Semilattice Proofs!
-- ===========================================================================

private theorem merge_pick_iff
    {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Int}
    (ha1 : inFix61 a1) (ha2 : inFix61 a2) (ha3 : inFix61 a3) (ha4 : inFix61 a4) (ha5 : inFix61 a5) (ha6 : inFix61 a6)
    (hb1 : inFix61 b1) (hb2 : inFix61 b2) (hb3 : inFix61 b3) (hb4 : inFix61 b4) (hb5 : inFix61 b5) (hb6 : inFix61 b6) :
    os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 = 1 <->
    (a1 > b1 \/ (a1 = b1 /\ (a2 > b2 \/ (a2 = b2 /\ (a3 > b3 \/ (a3 = b3 /\
      (a4 > b4 \/ (a4 = b4 /\ (a5 > b5 \/ (a5 = b5 /\ a6 >= b6)))))))))) := by
  unfold os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed
  rw [W ha1, W ha2, W ha3, W ha4, W ha5, W ha6, W hb1, W hb2, W hb3, W hb4, W hb5, W hb6]
  by_cases h1 : a1 > b1
  · simp [h1]
  · by_cases h1' : a1 < b1
    · simp [h1, h1']; omega
    · have e1 : a1 = b1 := by omega
      subst e1; simp only [Int.lt_irrefl, ↓reduceDIte, gt_iff_lt, false_or, true_and]
      by_cases h2 : a2 > b2
      · simp [h2]
      · by_cases h2' : a2 < b2
        · simp [h2, h2']; omega
        · have e2 : a2 = b2 := by omega
          subst e2; simp only [Int.lt_irrefl, ↓reduceDIte, gt_iff_lt, false_or, true_and]
          by_cases h3 : a3 > b3
          · simp [h3]
          · by_cases h3' : a3 < b3
            · simp [h3, h3']; omega
            · have e3 : a3 = b3 := by omega
              subst e3; simp only [Int.lt_irrefl, ↓reduceDIte, gt_iff_lt, false_or, true_and]
              by_cases h4 : a4 > b4
              · simp [h4]
              · by_cases h4' : a4 < b4
                · simp [h4, h4']; omega
                · have e4 : a4 = b4 := by omega
                  subst e4; simp only [Int.lt_irrefl, ↓reduceDIte, gt_iff_lt, false_or, true_and]
                  by_cases h5 : a5 > b5
                  · simp [h5]
                  · by_cases h5' : a5 < b5
                    · simp [h5, h5']; omega
                    · have e5 : a5 = b5 := by omega
                      subst e5; simp only [Int.lt_irrefl, ↓reduceDIte, gt_iff_lt, false_or, true_and]
                      by_cases h6 : a6 >= b6 <;> simp [h6]

/-- V2_12: Reflexivity (join idempotence). -/
theorem V2_12_sync_merge_reflexive
    (a1 a2 a3 a4 a5 a6 : Int)
    (h1 : inFix61 a1) (h2 : inFix61 a2) (h3 : inFix61 a3) (h4 : inFix61 a4) (h5 : inFix61 a5) (h6 : inFix61 a6) :
    os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed a1 a2 a3 a4 a5 a6 a1 a2 a3 a4 a5 a6 = 1 := by
  rw [merge_pick_iff h1 h2 h3 h4 h5 h6 h1 h2 h3 h4 h5 h6]; omega

/-- V2_13: Antisymmetry (uniqueness / commutativity of join). -/
theorem V2_13_sync_merge_antisymmetric
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Int)
    (ha1 : inFix61 a1) (ha2 : inFix61 a2) (ha3 : inFix61 a3) (ha4 : inFix61 a4) (ha5 : inFix61 a5) (ha6 : inFix61 a6)
    (hb1 : inFix61 b1) (hb2 : inFix61 b2) (hb3 : inFix61 b3) (hb4 : inFix61 b4) (hb5 : inFix61 b5) (hb6 : inFix61 b6)
    (hab : os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 = 1)
    (hba : os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed b1 b2 b3 b4 b5 b6 a1 a2 a3 a4 a5 a6 = 1) :
    a1 = b1 /\ a2 = b2 /\ a3 = b3 /\ a4 = b4 /\ a5 = b5 /\ a6 = b6 := by
  rw [merge_pick_iff ha1 ha2 ha3 ha4 ha5 ha6 hb1 hb2 hb3 hb4 hb5 hb6] at hab
  rw [merge_pick_iff hb1 hb2 hb3 hb4 hb5 hb6 ha1 ha2 ha3 ha4 ha5 ha6] at hba
  omega

/-- V2_14: Transitivity (associativity of join). -/
theorem V2_14_sync_merge_transitive
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 : Int)
    (ha1 : inFix61 a1) (ha2 : inFix61 a2) (ha3 : inFix61 a3) (ha4 : inFix61 a4) (ha5 : inFix61 a5) (ha6 : inFix61 a6)
    (hb1 : inFix61 b1) (hb2 : inFix61 b2) (hb3 : inFix61 b3) (hb4 : inFix61 b4) (hb5 : inFix61 b5) (hb6 : inFix61 b6)
    (hc1 : inFix61 c1) (hc2 : inFix61 c2) (hc3 : inFix61 c3) (hc4 : inFix61 c4) (hc5 : inFix61 c5) (hc6 : inFix61 c6)
    (hab : os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 = 1)
    (hbc : os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 = 1) :
    os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed a1 a2 a3 a4 a5 a6 c1 c2 c3 c4 c5 c6 = 1 := by
  rw [merge_pick_iff ha1 ha2 ha3 ha4 ha5 ha6 hb1 hb2 hb3 hb4 hb5 hb6] at hab
  rw [merge_pick_iff hb1 hb2 hb3 hb4 hb5 hb6 hc1 hc2 hc3 hc4 hc5 hc6] at hbc
  rw [merge_pick_iff ha1 ha2 ha3 ha4 ha5 ha6 hc1 hc2 hc3 hc4 hc5 hc6]
  omega

/-- V2_15: Totality (any two tuples are deterministically ordered). -/
theorem V2_15_sync_merge_total
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Int)
    (ha1 : inFix61 a1) (ha2 : inFix61 a2) (ha3 : inFix61 a3) (ha4 : inFix61 a4) (ha5 : inFix61 a5) (ha6 : inFix61 a6)
    (hb1 : inFix61 b1) (hb2 : inFix61 b2) (hb3 : inFix61 b3) (hb4 : inFix61 b4) (hb5 : inFix61 b5) (hb6 : inFix61 b6) :
    os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 = 1 \/
    os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed b1 b2 b3 b4 b5 b6 a1 a2 a3 a4 a5 a6 = 1 := by
  rw [merge_pick_iff ha1 ha2 ha3 ha4 ha5 ha6 hb1 hb2 hb3 hb4 hb5 hb6]
  rw [merge_pick_iff hb1 hb2 hb3 hb4 hb5 hb6 ha1 ha2 ha3 ha4 ha5 ha6]
  omega

/-- V2_16: TOMBSTONE (op=2) strictly dominates UPSERT (op=1) at equal (ms, cnt) across ALL devices! -/
theorem V2_16_tombstone_dominates_equal_clock
    (ms cnt dhi1 dlo1 dig1 dhi2 dlo2 dig2 : Int)
    (hms : inFix61 ms) (hcnt : inFix61 cnt)
    (hd1 : inFix61 dhi1) (hl1 : inFix61 dlo1) (hg1 : inFix61 dig1)
    (hd2 : inFix61 dhi2) (hl2 : inFix61 dlo2) (hg2 : inFix61 dig2) :
    os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed ms cnt 2 dhi1 dlo1 dig1 ms cnt 1 dhi2 dlo2 dig2 = 1 /\
    os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed ms cnt 1 dhi2 dlo2 dig2 ms cnt 2 dhi1 dlo1 dig1 = 0 := by
  have h1 : inFix61 1 := by unfold inFix61; omega
  have h2 : inFix61 2 := by unfold inFix61; omega
  constructor
  · rw [merge_pick_iff hms hcnt h2 hd1 hl1 hg1 hms hcnt h1 hd2 hl2 hg2]; omega
  · unfold os_vault_v2_access_os_vlt_v2_sync_merge_pick_typed
    rw [W hms, W hcnt, W h1, W h2, W hd1, W hl1, W hg1, W hd2, W hl2, W hg2]
    simp

/-- V2_17: Pigeonhole quorum intersection lemma: any two strict majorities of parent.members intersect! -/
theorem V2_17_quorum_intersection_lemma (n a1 a2 : Int)
    (hn : 1 <= n) (h1 : a1 * 2 > n) (h2 : a2 * 2 > n) :
    a1 + a2 > n := by
  omega

end OsVaultV2Safety
