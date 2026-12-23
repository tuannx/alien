-- @alien-proof: extracted
/-
  OsVaultPqSafety: universal Lean 4.36.0 safety theorems (PQ1..PQ11) for the AlienKey v2.1
  Post-Quantum Hybrid Amendment (`lib/os/vault_pq_access.aln`, Approved v9.1), proved directly
  over the `_typed` companions of the mechanically extracted `OsVaultPqExtracted`:
    - PQ1  : Fresh MIG-2 genesis (PQ-0) + positive witness & negative rejection lemma.
    - PQ2  : Mandatory AOSVLTSYNC2 hybrid wrap (PQ-1) + revoked exclusion + witness.
    - PQ3  : Domain-separated dual signature gate (PQ-2) + witness & reject.
    - PQ4/5: Strict 3-state migration machine (PQ-3), exact min_sync_epoch equation, monotonic
             enrollment_frozen latch, next_ep < MAX-EP + direct rejection lemmas.
    - PQ6  : Bounded parent-quorum finality (PQ-4) + mandatory >= 1 continuing voter.
    - PQ7  : Composite acceptance (PQ-5) strictly rejects any 1 -> 0 pq_enforced downgrade.
    - PQ8  : Fresh-vault MIG-2 halt recovery rotation (PQ-6) + witness & reject.
    - PQ9  : Relational digest-linked trace safety (MIG-0/1 safety prefix, irreversible MIG-2
             suffix across PQ-5 and PQ-6, and concrete 4-state non-vacuity witness).
    - PQ10 : Constructive Init-only finite-set majority quorum intersection (no Mathlib).
    - PQ11 : Vault-namespaced relational vote-linearization single-valuedness + inductive
             chain-wide crash-fault unique finality across all epochs e = 0, 1, ..., k.

  Standard Lean axioms only (propext, Quot.sound, Classical.choice); zero sorry, zero custom axioms,
  zero native_decide, -DwarningAsError=true, 100% #print axioms audited.
-/

import AlienPrelude
import OsVaultPqExtracted

open AlienPrelude
open OsVaultPqExtracted

namespace OsVaultPqSafety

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

private theorem dite_true_iff {p : Prop} [Decidable p] {e : Bool} :
    ((if _h : p then e else false) = true) <-> (p /\ e = true) := by
  by_cases hp : p <;> simp [hp]

private theorem flag_imp {x : Int} (hx : inFix61 x)
    (h : os_vault_pq_access_os_vlt_pq_flag_p_typed x = true) :
    x = 0 \/ x = 1 := by
  unfold os_vault_pq_access_os_vlt_pq_flag_p_typed at h
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  simp only [W hx, w0, w1, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

-- ---------------------------------------------------------------------------
-- PQ1: Fresh MIG-2 Genesis Gate (PQ-0) + Positive Witness & Negative Lemma
-- ---------------------------------------------------------------------------
theorem PQ1_genesis_mig2
    {ep mep hpq pq act tmb frz hlt pop wrp kc rcpt ps : Int}
    (hep : inFix61 ep) (hmep : inFix61 mep) (hhpq : inFix61 hpq) (hpq_f : inFix61 pq)
    (hact : inFix61 act) (htmb : inFix61 tmb) (hfrz : inFix61 frz) (hhlt : inFix61 hlt)
    (hpop : inFix61 pop) (hwrp : inFix61 wrp) (hkc : inFix61 kc) (hrc : inFix61 rcpt) (hps : inFix61 ps)
    (h : os_vault_pq_access_os_vlt_pq_genesis_ok_typed
           ep mep hpq pq act tmb frz hlt pop wrp kc rcpt ps = true) :
    ep = 0 /\ mep = 0 /\ hpq = 1 /\ pq = 1 /\ act = 1 /\ tmb = 0 /\ frz = 0 /\
    hlt = 0 /\ pop = 1 /\ wrp = 1 /\ kc = 1 /\ rcpt = 1 /\ ps = 1 := by
  unfold os_vault_pq_access_os_vlt_pq_genesis_ok_typed at h
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  simp only [W hep, W hmep, W hhpq, W hpq_f, W hact, W htmb, W hfrz, W hhlt,
             W hpop, W hwrp, W hkc, W hrc, W hps, w0, w1,
             Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem PQ1_genesis_witness :
    os_vault_pq_access_os_vlt_pq_genesis_ok_typed 0 0 1 1 1 0 0 0 1 1 1 1 1 = true := by
  decide

theorem PQ1_genesis_rejects_classical :
    os_vault_pq_access_os_vlt_pq_genesis_ok_typed 0 0 1 0 1 0 0 0 1 1 1 1 1 = false := by
  decide

-- ---------------------------------------------------------------------------
-- PQ2: Mandatory AOSVLTSYNC2 Hybrid Wrap + Key Commitment (PQ-1)
-- ---------------------------------------------------------------------------
theorem PQ2_hybrid_wrap_enforced
    {ep act rev elen xok ekv ctlen nlen wlen tb aok kc : Int}
    (hep : inFix61 ep) (hact : inFix61 act) (hrev : inFix61 rev) (helen : inFix61 elen)
    (hxok : inFix61 xok) (hekv : inFix61 ekv) (hct : inFix61 ctlen) (hnlen : inFix61 nlen)
    (hwlen : inFix61 wlen) (htb : inFix61 tb) (haok : inFix61 aok) (hkc : inFix61 kc)
    (h : os_vault_pq_access_os_vlt_pq_wrap_ok_typed
           ep act rev elen xok ekv ctlen nlen wlen tb aok kc = true) :
    0 <= ep /\ ep < 4503599627370495 /\ act = 1 /\ rev = 0 /\ elen = 32 /\ xok = 1 /\
    ekv = 1 /\ ctlen = 1088 /\ nlen = 12 /\ wlen = 48 /\ tb = 1 /\ aok = 1 /\ kc = 1 := by
  unfold os_vault_pq_access_os_vlt_pq_wrap_ok_typed at h
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w12 : aFxWrap 12 = 12 := rfl
  have w32 : aFxWrap 32 = 32 := rfl
  have w48 : aFxWrap 48 = 48 := rfl
  have w1088 : aFxWrap 1088 = 1088 := rfl
  have wm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  simp only [W hep, W hact, W hrev, W helen, W hxok, W hekv, W hct, W hnlen, W hwlen, W htb, W haok, W hkc,
             w0, w1, w12, w32, w48, w1088, wm, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem PQ2_revoked_never_wrapped
    {ep act elen xok ekv ctlen nlen wlen tb aok kc : Int}
    (hep : inFix61 ep) (hact : inFix61 act) (helen : inFix61 elen) (hxok : inFix61 xok)
    (hekv : inFix61 ekv) (hct : inFix61 ctlen) (hnlen : inFix61 nlen) (hwlen : inFix61 wlen)
    (htb : inFix61 tb) (haok : inFix61 aok) (hkc : inFix61 kc) :
    os_vault_pq_access_os_vlt_pq_wrap_ok_typed
      ep act 1 elen xok ekv ctlen nlen wlen tb aok kc = false := by
  cases h : os_vault_pq_access_os_vlt_pq_wrap_ok_typed ep act 1 elen xok ekv ctlen nlen wlen tb aok kc
  · rfl
  · have := PQ2_hybrid_wrap_enforced hep hact ⟨by omega, by omega⟩ helen hxok hekv hct hnlen hwlen htb haok hkc h
    omega

theorem PQ2_wrap_witness :
    os_vault_pq_access_os_vlt_pq_wrap_ok_typed 7 1 0 32 1 1 1088 12 48 1 1 1 = true := by
  decide

-- ---------------------------------------------------------------------------
-- PQ3: Domain-Separated Dual Signature Gate (PQ-2)
-- ---------------------------------------------------------------------------
theorem PQ3_dual_sig_enforced
    {role npq act rev dsep edok pklen slen ctxm dsaok : Int}
    (hrole : inFix61 role) (hnpq : inFix61 npq) (hact : inFix61 act) (hrev : inFix61 rev)
    (hdsep : inFix61 dsep) (hed : inFix61 edok) (hpk : inFix61 pklen) (hsl : inFix61 slen)
    (hctx : inFix61 ctxm) (hdsa : inFix61 dsaok)
    (h : os_vault_pq_access_os_vlt_pq_sig_ok_typed
           role npq act rev dsep edok pklen slen ctxm dsaok = true) :
    (role = 1 \/ role = 2) /\ (npq = 0 \/ npq = 1) /\ act = 1 /\ rev = 0 /\
    dsep = 1 /\ edok = 1 /\
    (npq = 1 -> pklen = 1952 /\ slen = 3309 /\ ctxm = 1 /\ dsaok = 1) := by
  unfold os_vault_pq_access_os_vlt_pq_sig_ok_typed at h
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w1952 : aFxWrap 1952 = 1952 := rfl
  have w3309 : aFxWrap 3309 = 3309 := rfl
  simp only [dite_true_iff, W hrole, W hnpq, W hact, W hrev, W hdsep, W hed, W hpk, W hsl, W hctx, W hdsa,
             w0, w1, w2, w1952, w3309, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hr, hfl, ha, hv, hd, he, htail⟩
  have hfl' := flag_imp hnpq hfl
  omega

theorem PQ3_sig_witness_and_reject :
    os_vault_pq_access_os_vlt_pq_sig_ok_typed 2 1 1 0 1 1 1952 3309 1 1 = true /\
    os_vault_pq_access_os_vlt_pq_sig_ok_typed 2 1 1 0 1 1 1952 3309 1 0 = false := by
  decide

-- ---------------------------------------------------------------------------
-- PQ4 & PQ5: Strict 3-State Migration Machine, min_sync_epoch Equation & Monotonic Freeze (PQ-3)
-- ---------------------------------------------------------------------------
theorem PQ4_PQ5_transition_invariants
    {vm pep nep pmep nmep revoc pdm phpq ppq nhpq npq pfrz nfrz
     ckp pki pip act tmb nen kch mmq tq pop uk rmon wca whp rwc rcpt ped pdsa : Int}
    (hvm : inFix61 vm) (hpep : inFix61 pep) (hne : inFix61 nep)
    (hpmep : inFix61 pmep) (hnmep : inFix61 nmep) (hrevoc : inFix61 revoc)
    (hpdm : inFix61 pdm) (hphpq : inFix61 phpq) (hppq : inFix61 ppq) (hnhpq : inFix61 nhpq) (hnpq : inFix61 npq)
    (hpfrz : inFix61 pfrz) (hnfrz : inFix61 nfrz)
    (hckp : inFix61 ckp) (hpki : inFix61 pki) (hpip : inFix61 pip)
    (hact : inFix61 act) (htmb : inFix61 tmb) (hnen : inFix61 nen) (hkch : inFix61 kch)
    (hmmq : inFix61 mmq) (htq : inFix61 tq)
    (hpop : inFix61 pop) (huk : inFix61 uk) (hrmon : inFix61 rmon)
    (hwca : inFix61 wca) (hwhp : inFix61 whp) (hrwc : inFix61 rwc)
    (hrcpt : inFix61 rcpt) (hped : inFix61 ped) (hpdsa : inFix61 pdsa)
    (h : os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed
           vm pep nep pmep nmep revoc pdm phpq ppq nhpq npq pfrz nfrz
           ckp pki pip act tmb nen kch mmq tq pop uk rmon wca whp rwc rcpt ped pdsa = true) :
    vm = 1 /\ 0 <= pep /\ nep = pep + 1 /\ nep < 4503599627370495 /\
    (revoc = 0 \/ revoc = 1) /\ 0 <= pmep /\ pmep <= pep /\ 0 <= nmep /\ nmep <= nep /\
    pmep <= nmep /\ (revoc = 1 -> nmep = nep) /\ (revoc = 0 -> nmep = pmep) /\
    (phpq = 0 \/ phpq = 1) /\ (ppq = 0 \/ ppq = 1) /\ nhpq = 1 /\ (npq = 0 \/ npq = 1) /\ ppq <= npq /\
    (pfrz = 0 \/ pfrz = 1) /\ (nfrz = 0 \/ nfrz = 1) /\ pfrz <= nfrz /\
    (phpq = 0 -> ppq = 0 /\ npq = 0 /\ ckp = 1) /\
    (phpq = 1 -> npq = 1 /\ pki = 1) /\
    (nfrz = 1 -> nen = 0 /\ kch = 0) /\
    1 <= act /\ act <= 16 /\ 0 <= tmb /\ tmb <= 64 /\ 0 <= mmq /\ 0 <= tq /\ tq <= 192 /\
    whp = 1 /\ rwc = 0 /\ ped = 1 /\ (npq = 1 -> pdsa = 1) := by
  unfold os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed at h
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w16 : aFxWrap 16 = 16 := rfl
  have w64 : aFxWrap 64 = 64 := rfl
  have w192 : aFxWrap 192 = 192 := rfl
  have wm : aFxWrap 4503599627370495 = 4503599627370495 := rfl
  simp only [dite_true_iff, W hvm, W hpep, W hne, W hpmep, W hnmep, W hrevoc, W hpdm,
             W hphpq, W hppq, W hnhpq, W hnpq, W hpfrz, W hnfrz, W hckp, W hpki, W hpip,
             W hact, W htmb, W hnen, W hkch, W hmmq, W htq, W hpop, W huk, W hrmon,
             W hwca, W hwhp, W hrwc, W hrcpt, W hped, W hpdsa,
             w0, w1, w16, w64, w192, wm] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
                 h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
                 h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42⟩
  have h5' := flag_imp hrevoc h5
  have h12' := flag_imp hphpq h12
  have h13' := flag_imp hppq h13
  have h15' := flag_imp hnpq h15
  have h17' := flag_imp hpfrz h17
  have h18' := flag_imp hnfrz h18
  have hpep_bound : inFix61 (pep + 1) := by
    unfold inFix61 at hpep ⊢
    by_cases htop : pep = 1152921504606846975
    · subst htop
      have hbad : aFxWrap (aFxAddInt 1152921504606846975 1) = -1152921504606846976 := by decide
      rw [hbad] at h3; omega
    · omega
  have hadd : aFxWrap (aFxAddInt pep 1) = pep + 1 := by
    unfold aFxAddInt; rw [W hpep, w1, W hpep_bound, W hpep_bound]
  rw [hadd] at h3
  have h10_1 : revoc = 1 -> nmep = nep := by
    intro hr; simp [hr] at h10; exact h10
  have h10_0 : revoc = 0 -> nmep = pmep := by
    intro hr; simp [hr] at h10; exact h10
  have h20_0 : phpq = 0 -> ppq = 0 /\ npq = 0 /\ ckp = 1 := by
    intro hp0; simp [hp0] at h20; omega
  have h20_1 : phpq = 1 -> npq = 1 /\ pki = 1 := by
    intro hp1; simp [hp1] at h20; omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h36 h42
  refine ⟨h1, h2, h3, h4, h5', h6, h7, h8, h9, ?_, h10_1, h10_0,
          h12', h13', h14, h15', h16, h17', h18', h19, h20_0, h20_1, ?_,
          h22, h23, h24, h25, h30, h31, h32, h38, h39, h41, ?_⟩
  · cases h5' with
    | inl hr0 => have := h10_0 hr0; omega
    | inr hr1 => have := h10_1 hr1; omega
  · intro hf1; rcases h36 with hfz | ⟨hn0, hk0⟩ <;> omega
  · intro hnp1; rcases h42 with hnp0 | hpd <;> omega

-- Direct rejection lemmas for MIG-0 -> MIG-2 jump, MIG-1 -> MIG-1 repeat, revocation_occurred=2, and unfreezing!
theorem PQ4_forbids_mig0_to_mig2_and_mig1_repeat_and_bad_revoc :
    os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed
      1 0 1 0 0 0 1 0 0 1 1 0 0 1 1 1 2 0 0 0 10 20 1 1 1 1 1 0 1 1 1 = false /\
    os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed
      1 1 2 0 0 0 1 1 0 1 0 0 0 1 1 1 2 0 0 0 10 20 1 1 1 1 1 0 1 1 1 = false /\
    os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed
      1 2 3 2 1 2 1 1 1 1 1 0 0 1 1 1 2 0 0 0 10 20 1 1 1 1 1 0 1 1 1 = false /\
    os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed
      1 2 3 0 0 0 1 1 1 1 1 1 0 1 1 1 2 0 0 0 10 20 1 1 1 1 1 0 1 1 1 = false := by
  decide

-- ---------------------------------------------------------------------------
-- PQ6: Bounded Parent-Quorum Finality Gate + Mandatory Continuing Voter (PQ-4)
-- ---------------------------------------------------------------------------
theorem PQ6_quorum_finalize_invariants
    {pa vs cv dup rev ptbl vdom ppq npq aed adsa : Int}
    (hpa : inFix61 pa) (hvs : inFix61 vs) (hcv : inFix61 cv) (hdup : inFix61 dup)
    (hrev : inFix61 rev) (hpt : inFix61 ptbl) (hvd : inFix61 vdom)
    (hppq : inFix61 ppq) (hnpq : inFix61 npq) (haed : inFix61 aed) (hadsa : inFix61 adsa)
    (h : os_vault_pq_access_os_vlt_pq_quorum_finalize_ok_typed
           pa vs cv dup rev ptbl vdom ppq npq aed adsa = true) :
    1 <= pa /\ pa <= 16 /\ 0 <= vs /\ vs <= pa /\ vs * 2 > pa /\
    1 <= cv /\ cv <= vs /\ dup = 0 /\ rev = 0 /\ ptbl = 1 /\ vdom = 1 /\
    (ppq = 0 \/ ppq = 1) /\ (npq = 0 \/ npq = 1) /\ ppq <= npq /\
    aed = 1 /\ (npq = 1 -> adsa = 1) := by
  unfold os_vault_pq_access_os_vlt_pq_quorum_finalize_ok_typed at h
  have w0 : aFxWrap 0 = 0 := rfl
  have w1 : aFxWrap 1 = 1 := rfl
  have w2 : aFxWrap 2 = 2 := rfl
  have w16 : aFxWrap 16 = 16 := rfl
  simp only [dite_true_iff, W hpa, W hvs, W hcv, W hdup, W hrev, W hpt, W hvd,
             W hppq, W hnpq, W haed, W hadsa, w0, w1, w16] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have h12' := flag_imp hppq h12
  have h13' := flag_imp hnpq h13
  have hmul_b : inFix61 (vs * 2) := by unfold inFix61; omega
  have hmul : aFxWrap (aFxMulInt vs 2) = vs * 2 := by
    unfold aFxMulInt; rw [W hvs, w2, W hmul_b, W hmul_b]
  rw [hmul] at h5
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h16
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12', h13', h14, h15, ?_⟩
  intro hnp1; rcases h16 with hnp0 | ha <;> omega

theorem PQ6_forbids_departing_only_quorum :
    os_vault_pq_access_os_vlt_pq_quorum_finalize_ok_typed 3 2 0 0 0 1 1 1 1 1 1 = false := by
  decide

-- ---------------------------------------------------------------------------
-- PQ7: Composite Normal Acceptance Gate (PQ-5) -- Irreversible 1 -> 0 Rejection
-- ---------------------------------------------------------------------------
theorem PQ7_accept_no_downgrade
    {vm pep nep pmep nmep revoc pdm phpq nhpq pfrz nfrz
     ckp pki pip act tmb nen kch mmq tq pop uk rmon wca whp rwc rcpt ped pdsa
     pa vs cv dup rev ptbl vdom aed adsa kc ps dv vp noc hlt : Int}
    (hvm : inFix61 vm) (hpep : inFix61 pep) (hne : inFix61 nep) (hpmep : inFix61 pmep) (hnmep : inFix61 nmep)
    (hrevoc : inFix61 revoc) (hpdm : inFix61 pdm) (hphpq : inFix61 phpq) (hnhpq : inFix61 nhpq)
    (hpfrz : inFix61 pfrz) (hnfrz : inFix61 nfrz) (hckp : inFix61 ckp) (hpki : inFix61 pki)
    (hpip : inFix61 pip) (hact : inFix61 act) (htmb : inFix61 tmb) (hnen : inFix61 nen)
    (hkch : inFix61 kch) (hmmq : inFix61 mmq) (htq : inFix61 tq) (hpop : inFix61 pop)
    (huk : inFix61 uk) (hrmon : inFix61 rmon) (hwca : inFix61 wca) (hwhp : inFix61 whp)
    (hrwc : inFix61 rwc) (hrcpt : inFix61 rcpt) (hped : inFix61 ped) (hpdsa : inFix61 pdsa) :
    os_vault_pq_access_os_vlt_pq_epoch_accept_ok_typed
      vm pep nep pmep nmep revoc pdm phpq 1 nhpq 0 pfrz nfrz
      ckp pki pip act tmb nen kch mmq tq pop uk rmon wca whp rwc rcpt ped pdsa
      pa vs cv dup rev ptbl vdom aed adsa kc ps dv vp noc hlt = false := by
  unfold os_vault_pq_access_os_vlt_pq_epoch_accept_ok_typed
  cases ht : os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed
      vm pep nep pmep nmep revoc pdm phpq 1 nhpq 0 pfrz nfrz
      ckp pki pip act tmb nen kch mmq tq pop uk rmon wca whp rwc rcpt ped pdsa
  · simp [ht]
  · have hinv := PQ4_PQ5_transition_invariants hvm hpep hne hpmep hnmep hrevoc hpdm hphpq
      ⟨by omega, by omega⟩ hnhpq ⟨by omega, by omega⟩ hpfrz hnfrz hckp hpki hpip hact htmb hnen hkch
      hmmq htq hpop huk hrmon hwca hwhp hrwc hrcpt hped hpdsa ht
    omega

-- ---------------------------------------------------------------------------
-- PQ8: Fresh-Vault MIG-2 Halt Recovery Rotation Gate (PQ-6)
-- ---------------------------------------------------------------------------
theorem PQ8_fork_rotate_always_mig2
    {ohlt hrv nuf nep nmep nhpq npq act tmb nfrz nhlt pop wrp kc rcpt ps : Int}
    (hoh : inFix61 ohlt) (hhrv : inFix61 hrv) (hnuf : inFix61 nuf)
    (hne : inFix61 nep) (hnm : inFix61 nmep) (hnh : inFix61 nhpq) (hnp : inFix61 npq)
    (hact : inFix61 act) (htmb : inFix61 tmb) (hfrz : inFix61 nfrz) (hnhl : inFix61 nhlt)
    (hpop : inFix61 pop) (hwrp : inFix61 wrp) (hkc : inFix61 kc) (hrc : inFix61 rcpt) (hps : inFix61 ps)
    (h : os_vault_pq_access_os_vlt_pq_fork_rotate_ok_typed
           ohlt hrv nuf nep nmep nhpq npq act tmb nfrz nhlt pop wrp kc rcpt ps = true) :
    ohlt = 1 /\ hrv = 1 /\ nuf = 1 /\ nep = 0 /\ nmep = 0 /\
    nhpq = 1 /\ npq = 1 /\ act = 1 /\ tmb = 0 /\ nfrz = 0 /\ nhlt = 0 := by
  unfold os_vault_pq_access_os_vlt_pq_fork_rotate_ok_typed at h
  have w1 : aFxWrap 1 = 1 := rfl
  simp only [dite_true_iff, W hoh, W hhrv, W hnuf, w1] at h
  rcases h with ⟨h1, h2, h3, hg⟩
  have hg' := PQ1_genesis_mig2 hne hnm hnh hnp hact htmb hfrz hnhl hpop hwrp hkc hrc hps hg
  omega

theorem PQ8_rotate_witness_and_reject :
    os_vault_pq_access_os_vlt_pq_fork_rotate_ok_typed 1 1 1 0 0 1 1 1 0 0 0 1 1 1 1 1 = true /\
    os_vault_pq_access_os_vlt_pq_fork_rotate_ok_typed 0 1 1 0 0 1 1 1 0 0 0 1 1 1 1 1 = false := by
  decide

-- ---------------------------------------------------------------------------
-- PQ9: Relational Digest-Linked Trace Safety (MIG-0/1 Prefix + MIG-2 Suffix + Witness)
-- ---------------------------------------------------------------------------
structure PqState where
  vaultUuid  : Nat
  epoch      : Int
  minSyncEp  : Int
  hasPqKeys  : Int
  pqEnforced : Int
  frozen     : Int
  ckptEpoch  : Int
  ckptDigest : Nat
  ctrlDigest : Nat
  syncHalted : Int
  deriving DecidableEq, Repr

inductive PqStep : PqState -> PqState -> Prop where
  | normal (s1 s2 : PqState) (revoc : Int) (parentDig : Nat)
      (hUuid : s2.vaultUuid = s1.vaultUuid)
      (hPar  : parentDig = s1.ctrlDigest)
      (hIn1  : inFix61 s1.epoch /\ inFix61 s2.epoch /\ inFix61 s1.minSyncEp /\ inFix61 s2.minSyncEp /\
               inFix61 revoc /\ inFix61 s1.hasPqKeys /\ inFix61 s1.pqEnforced /\
               inFix61 s2.hasPqKeys /\ inFix61 s2.pqEnforced /\ inFix61 s1.frozen /\ inFix61 s2.frozen)
      (hGate : os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed
                 1 s1.epoch s2.epoch s1.minSyncEp s2.minSyncEp revoc
                 1 s1.hasPqKeys s1.pqEnforced s2.hasPqKeys s2.pqEnforced s1.frozen s2.frozen
                 1 1 1 2 0 0 0 0 20 1 1 1 1 1 0 1 1 1 = true)
      (hNotHalt : s1.syncHalted = 0 /\ s2.syncHalted = 0)
      (hCkpt : if (s1.pqEnforced = 0 /\ s2.pqEnforced = 1) \/ (s2.pqEnforced = 1 /\ s2.epoch % 64 = 0)
               then s2.ckptEpoch = s2.epoch /\ s2.ckptDigest = s2.ctrlDigest
               else s2.ckptEpoch = s1.ckptEpoch /\ s2.ckptDigest = s1.ckptDigest) :
      PqStep s1 s2
  | forkRotate (s1 s2 : PqState)
      (hFresh : s2.vaultUuid != s1.vaultUuid)
      (hIn : inFix61 s1.syncHalted /\ inFix61 s2.epoch /\ inFix61 s2.minSyncEp /\
             inFix61 s2.hasPqKeys /\ inFix61 s2.pqEnforced /\ inFix61 s2.frozen /\ inFix61 s2.syncHalted)
      (hGate : os_vault_pq_access_os_vlt_pq_fork_rotate_ok_typed
                 s1.syncHalted 1 1 s2.epoch s2.minSyncEp s2.hasPqKeys s2.pqEnforced
                 1 0 s2.frozen s2.syncHalted 1 1 1 1 1 = true)
      (hCkpt : s2.ckptEpoch = 0 /\ s2.ckptDigest = s2.ctrlDigest) :
      PqStep s1 s2

inductive PqReach : PqState -> PqState -> Prop where
  | refl (s : PqState) : PqReach s s
  | step {s1 s2 s3 : PqState} (h1 : PqStep s1 s2) (h2 : PqReach s2 s3) : PqReach s1 s3

private theorem step_extract_normal {s1 s2 : PqState} {revoc : Int}
    (hIn : inFix61 s1.epoch /\ inFix61 s2.epoch /\ inFix61 s1.minSyncEp /\ inFix61 s2.minSyncEp /\
           inFix61 revoc /\ inFix61 s1.hasPqKeys /\ inFix61 s1.pqEnforced /\
           inFix61 s2.hasPqKeys /\ inFix61 s2.pqEnforced /\ inFix61 s1.frozen /\ inFix61 s2.frozen)
    (hGate : os_vault_pq_access_os_vlt_pq_epoch_transition_ok_typed
               1 s1.epoch s2.epoch s1.minSyncEp s2.minSyncEp revoc
               1 s1.hasPqKeys s1.pqEnforced s2.hasPqKeys s2.pqEnforced s1.frozen s2.frozen
               1 1 1 2 0 0 0 0 20 1 1 1 1 1 0 1 1 1 = true) :
    s2.hasPqKeys = 1 /\ (s2.pqEnforced = 0 \/ s2.pqEnforced = 1) /\
    s1.pqEnforced <= s2.pqEnforced /\ (s1.hasPqKeys = 1 -> s2.pqEnforced = 1) /\
    s2.epoch = s1.epoch + 1 /\ s2.epoch < 4503599627370495 /\
    s1.minSyncEp <= s2.minSyncEp /\ s1.frozen <= s2.frozen := by
  rcases hIn with ⟨he1, he2, hm1, hm2, hrv, hh1, hp1, hh2, hp2, hf1, hf2⟩
  have hinv := PQ4_PQ5_transition_invariants ⟨by omega, by omega⟩ he1 he2 hm1 hm2 hrv
    ⟨by omega, by omega⟩ hh1 hp1 hh2 hp2 hf1 hf2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hGate
  rcases hinv with ⟨_, _, hne, hlt, _, _, _, _, _, hml, _, _, _, _, hnh, hnp, hple, _, _, hfle, _, hp1imp, _⟩
  exact ⟨hnh, hnp, hple, fun hh => (hp1imp hh).1, hne, hlt, hml, hfle⟩

/-- PQ9a (Safety Prefix): Every accepted successor of MIG-1 (hasPq=1, pq=0) is MIG-2 & updates checkpoint! -/
theorem PQ9a_mig1_normal_successor_is_mig2 {s1 s2 : PqState}
    (h1 : s1.hasPqKeys = 1) (hp : s1.pqEnforced = 0)
    (hstep : PqStep s1 s2) :
    s2.hasPqKeys = 1 /\ s2.pqEnforced = 1 /\ s2.ckptEpoch = s2.epoch /\ s2.ckptDigest = s2.ctrlDigest := by
  cases hstep with
  | normal revoc _ _ _ hIn hGate _ hCkpt =>
    have he := step_extract_normal hIn hGate
    have hnpq : s2.pqEnforced = 1 := he.2.2.2.1 h1
    have hcond : (s1.pqEnforced = 0 /\ s2.pqEnforced = 1) \/ (s2.pqEnforced = 1 /\ s2.epoch % 64 = 0) :=
      Or.inl ⟨hp, hnpq⟩
    simp [hcond] at hCkpt
    exact ⟨he.1, hnpq, hCkpt.1, hCkpt.2⟩
  | forkRotate _ hIn hGate hCkpt =>
    rcases hIn with ⟨hh1, he2, hm2, hnh, hnp, hfrz, hnhl⟩
    have hr := PQ8_fork_rotate_always_mig2 hh1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      he2 hm2 hnh hnp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hfrz hnhl
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ hGate
    omega

/-- PQ9a2 (Safety Prefix): Every two consecutive accepted steps from MIG-0 land in MIG-2! -/
theorem PQ9a_mig0_two_steps_is_mig2 {s0 s1 s2 : PqState}
    (hs1 : PqStep s0 s1) (hs2 : PqStep s1 s2) :
    s2.hasPqKeys = 1 /\ s2.pqEnforced = 1 := by
  have hs1_has : s1.hasPqKeys = 1 /\ (s1.pqEnforced = 0 \/ s1.pqEnforced = 1) := by
    cases hs1 with
    | normal revoc _ _ _ hIn hGate _ _ =>
      have he := step_extract_normal hIn hGate
      exact ⟨he.1, he.2.1⟩
    | forkRotate _ hIn hGate _ =>
      rcases hIn with ⟨hh1, he2, hm2, hnh, hnp, hfrz, hnhl⟩
      have hr := PQ8_fork_rotate_always_mig2 hh1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        he2 hm2 hnh hnp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hfrz hnhl
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ hGate
      omega
  rcases hs1_has with ⟨hh1, hp1 | hp1⟩
  · have := PQ9a_mig1_normal_successor_is_mig2 hh1 hp1 hs2
    exact ⟨this.1, this.2.1⟩
  · cases hs2 with
    | normal revoc _ _ _ hIn hGate _ _ =>
      have he := step_extract_normal hIn hGate
      exact ⟨he.1, by omega⟩
    | forkRotate _ hIn hGate _ =>
      rcases hIn with ⟨hh1', he2, hm2, hnh, hnp, hfrz, hnhl⟩
      have hr := PQ8_fork_rotate_always_mig2 hh1' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        he2 hm2 hnh hnp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hfrz hnhl
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ hGate
      omega

/-- PQ9b (Irreversible MIG-2 Suffix): Once in MIG-2 (hasPqKeys=1, pqEnforced=1), EVERY future
    reachable state across ANY mix of PQ-5 normal steps and PQ-6 fork rotations stays in MIG-2! -/
theorem PQ9b_mig2_irreversible_inductive {s0 sk : PqState}
    (hReach : PqReach s0 sk) (h0 : s0.hasPqKeys = 1 /\ s0.pqEnforced = 1) :
    sk.hasPqKeys = 1 /\ sk.pqEnforced = 1 := by
  induction hReach with
  | refl _ => exact h0
  | @step sa sb sc hstep _ ih =>
    apply ih
    cases hstep with
    | normal revoc _ _ _ hIn hGate _ _ =>
      have he := step_extract_normal hIn hGate
      exact ⟨he.1, by omega⟩
    | forkRotate _ hIn hGate _ =>
      rcases hIn with ⟨hh1, he2, hm2, hnh, hnp, hfrz, hnhl⟩
      have hr := PQ8_fork_rotate_always_mig2 hh1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        he2 hm2 hnh hnp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hfrz hnhl
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ hGate
      omega

/-- PQ9c (Concrete Non-Vacuity Witness): Explicit 4-state MIG-0 -> MIG-1 -> MIG-2 (non-mult-64 ep=70) -> MIG-2 trace! -/
theorem PQ9c_non_vacuity_witness :
    PqReach ⟨1, 68, 0, 0, 0, 0, 0, 100, 100, 0⟩ ⟨1, 71, 71, 1, 1, 1, 70, 102, 103, 0⟩ := by
  have h01 : PqStep ⟨1, 68, 0, 0, 0, 0, 0, 100, 100, 0⟩ ⟨1, 69, 0, 1, 0, 0, 0, 100, 101, 0⟩ :=
    PqStep.normal _ _ 0 100 rfl rfl
      ⟨by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide,
       by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide,
       by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide⟩
      (by decide) ⟨rfl, rfl⟩ (by simp)
  have h12 : PqStep ⟨1, 69, 0, 1, 0, 0, 0, 100, 101, 0⟩ ⟨1, 70, 0, 1, 1, 0, 70, 102, 102, 0⟩ :=
    PqStep.normal _ _ 0 101 rfl rfl
      ⟨by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide,
       by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide,
       by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide⟩
      (by decide) ⟨rfl, rfl⟩ (by simp)
  have h23 : PqStep ⟨1, 70, 0, 1, 1, 0, 70, 102, 102, 0⟩ ⟨1, 71, 71, 1, 1, 1, 70, 102, 103, 0⟩ :=
    PqStep.normal _ _ 1 102 rfl rfl
      ⟨by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide,
       by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide,
       by unfold inFix61; decide, by unfold inFix61; decide, by unfold inFix61; decide⟩
      (by decide) ⟨rfl, rfl⟩ (by simp)
  exact PqReach.step h01 (PqReach.step h12 (PqReach.step h23 (PqReach.refl _)))

-- ---------------------------------------------------------------------------
-- PQ10: Constructive Init-Only Finite-Set Majority Quorum Intersection
-- ---------------------------------------------------------------------------
def NoDup : List Nat -> Prop
  | []      => True
  | x :: xs => x ∉ xs /\ NoDup xs

private theorem nodup_subset_length_le :
    ∀ (s p : List Nat), NoDup s -> (∀ x, x ∈ s -> x ∈ p) -> s.length <= p.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, p, ⟨hxnot, hxs⟩, hsub => by
    have hxp : x ∈ p := hsub x (List.Mem.head _)
    let p' := p.erase x
    have hsub' : ∀ y, y ∈ xs -> y ∈ p' := by
      intro y hy
      have hne : y ≠ x := fun heq => hxnot (heq ▸ hy)
      have hyp : y ∈ p := hsub y (List.Mem.tail _ hy)
      exact (List.mem_erase_of_ne hne).2 hyp
    have hrec : xs.length <= p'.length := nodup_subset_length_le xs p' hxs hsub'
    have her : p'.length + 1 = p.length := by
      have hlt : p'.length = p.length - 1 := List.length_erase_of_mem hxp
      have hpos : 0 < p.length := List.length_pos_of_mem hxp
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_append_disjoint :
    ∀ (s1 s2 : List Nat), NoDup s1 -> NoDup s2 -> (∀ x, x ∈ s1 -> x ∉ s2) -> NoDup (s1 ++ s2)
  | [], s2, _, h2, _ => h2
  | x :: xs, s2, ⟨hxnot, hxs⟩, h2, hdisj => by
    refine ⟨?_, nodup_append_disjoint xs s2 hxs h2 (fun y hy => hdisj y (List.Mem.tail _ hy))⟩
    intro hmem
    cases (List.mem_append.1 hmem) with
    | inl hl => exact hxnot hl
    | inr hr => exact hdisj x (List.Mem.head _) hr

/-- PQ10: Pigeonhole Quorum Intersection over explicit finite signer lists (Init-only!). -/
theorem PQ10_majority_quorum_intersection
    (P S1 S2 : List Nat)
    (hnd1 : NoDup S1) (hnd2 : NoDup S2)
    (hsub1 : ∀ d, d ∈ S1 -> d ∈ P) (hsub2 : ∀ d, d ∈ S2 -> d ∈ P)
    (hmaj1 : 2 * S1.length > P.length) (hmaj2 : 2 * S2.length > P.length) :
    ∃ d : Nat, d ∈ S1 /\ d ∈ S2 := by
  exact Classical.byContradiction fun hnone => by
    have hdisj : ∀ d, d ∈ S1 -> d ∉ S2 := fun d h1 h2 => hnone ⟨d, h1, h2⟩
    have hndU : NoDup (S1 ++ S2) := nodup_append_disjoint S1 S2 hnd1 hnd2 hdisj
    have hsubU : ∀ d, d ∈ S1 ++ S2 -> d ∈ P := by
      intro d hd
      cases List.mem_append.1 hd with
      | inl h1 => exact hsub1 d h1
      | inr h2 => exact hsub2 d h2
    have hle : (S1 ++ S2).length <= P.length := nodup_subset_length_le (S1 ++ S2) P hndU hsubU
    rw [List.length_append] at hle
    omega

-- ---------------------------------------------------------------------------
-- PQ11: Vault-Namespaced Relational Vote Linearization & Chain-Wide Unique Finality
-- ---------------------------------------------------------------------------
structure VoteLogState where
  vaultUuid : Nat
  hasVoted  : Bool
  lastEp    : Nat
  lastDig   : Nat
  emitted   : List (Nat × Nat)
  deriving DecidableEq, Repr

inductive VoteStep : VoteLogState -> VoteLogState -> Prop where
  | firstVote (st : VoteLogState) (ep dig : Nat)
      (hFresh : st.hasVoted = false) (hEmpty : st.emitted = []) :
      VoteStep st ⟨st.vaultUuid, true, ep, dig, [(ep, dig)]⟩
  | advanceVote (st : VoteLogState) (ep dig : Nat)
      (hWas : st.hasVoted = true) (hGt : st.lastEp < ep) :
      VoteStep st ⟨st.vaultUuid, true, ep, dig, (ep, dig) :: st.emitted⟩
  | idempotentVote (st : VoteLogState) (dig : Nat)
      (hWas : st.hasVoted = true) (hEq : dig = st.lastDig) :
      VoteStep st ⟨st.vaultUuid, true, st.lastEp, st.lastDig, (st.lastEp, dig) :: st.emitted⟩

inductive VoteTrace : VoteLogState -> Prop where
  | init (uuid : Nat) : VoteTrace ⟨uuid, false, 0, 0, []⟩
  | step {s1 s2 : VoteLogState} (ht : VoteTrace s1) (hs : VoteStep s1 s2) : VoteTrace s2

private def VoteInv (st : VoteLogState) : Prop :=
  (st.hasVoted = false -> st.emitted = []) /\
  (∀ ep dig, (ep, dig) ∈ st.emitted -> ep <= st.lastEp /\ (ep = st.lastEp -> dig = st.lastDig)) /\
  (∀ ep d1 d2, (ep, d1) ∈ st.emitted -> (ep, d2) ∈ st.emitted -> d1 = d2)

private theorem vote_trace_inv {st : VoteLogState} (ht : VoteTrace st) : VoteInv st := by
  induction ht with
  | init uuid =>
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ _ _ h _; cases h
  | @step s1 s2 _ hs ih =>
    rcases ih with ⟨hEmpty0, hBound, hUniq⟩
    cases hs with
    | firstVote ep dig hFresh hEmpty =>
      refine ⟨fun h => by contradiction, ?_, ?_⟩
      · intro e d hm
        dsimp only at hm ⊢
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact ⟨by omega, fun _ => hm.2⟩
      · intro e d1 d2 hm1 hm2
        dsimp only at hm1 hm2
        simp only [List.mem_singleton, Prod.mk.injEq] at hm1 hm2
        omega
    | advanceVote ep dig hWas hGt =>
      refine ⟨fun h => by contradiction, ?_, ?_⟩
      · intro e d hm
        dsimp only at hm ⊢
        cases hm with
        | head => exact ⟨Nat.le_refl _, fun _ => rfl⟩
        | tail _ htl =>
          have hb := hBound e d htl
          exact ⟨by omega, fun heq => by omega⟩
      · intro e d1 d2 hm1 hm2
        cases hm1 with
        | head =>
          cases hm2 with
          | head => rfl
          | tail _ htl2 => have hb := hBound ep d2 htl2; omega
        | tail _ htl1 =>
          cases hm2 with
          | head => have hb := hBound ep d1 htl1; omega
          | tail _ htl2 => exact hUniq e d1 d2 htl1 htl2
    | idempotentVote dig hWas hEq =>
      refine ⟨fun h => by contradiction, ?_, ?_⟩
      · intro e d hm
        cases hm with
        | head => exact ⟨Nat.le_refl _, fun _ => hEq⟩
        | tail _ htl => exact hBound e d htl
      · intro e d1 d2 hm1 hm2
        cases hm1 with
        | head =>
          cases hm2 with
          | head => rfl
          | tail _ htl2 =>
            have hb := hBound s1.lastEp d2 htl2
            have := hb.2 rfl
            omega
        | tail _ htl1 =>
          cases hm2 with
          | head =>
            have hb := hBound s1.lastEp d1 htl1
            have := hb.2 rfl
            omega
          | tail _ htl2 => exact hUniq e d1 d2 htl1 htl2

/-- PQ11a: Every honest device's persisted vote state emits AT MOST ONE digest per (vault_uuid, ep). -/
theorem PQ11a_vote_linearization_single_valued {st : VoteLogState} (ht : VoteTrace st)
    {ep d1 d2 : Nat} (h1 : (ep, d1) ∈ st.emitted) (h2 : (ep, d2) ∈ st.emitted) :
    d1 = d2 :=
  (vote_trace_inv ht).2.2 ep d1 d2 h1 h2

/-- PQ11b (Inductive Chain-Wide Crash-Fault Unique Finality): Across any epoch chain 0..k of a
    vault_uuid anchored at genesisDig, any two finalized certificates at epoch k carry d1 = d2! -/
theorem PQ11b_chain_unique_finality
    (uuid : Nat)
    (rosterOf : Nat -> List Nat)
    (logs : Nat -> VoteLogState)
    (hLogs : ∀ d, VoteTrace (logs d) /\ (logs d).vaultUuid = uuid)
    (certValid : Nat -> Nat -> Nat -> Prop)
    (hCertRule : ∀ ep parentDig dig, certValid ep parentDig dig ->
        ∃ S : List Nat, NoDup S /\ (∀ d, d ∈ S -> d ∈ rosterOf parentDig) /\
          2 * S.length > (rosterOf parentDig).length /\
          (∀ d, d ∈ S -> (ep, dig) ∈ (logs d).emitted))
    (genesisDig : Nat) :
    ∀ k : Nat, ∀ d1 d2 : Nat,
      (∀ (chain : Nat -> Nat), chain 0 = genesisDig ->
        (∀ i, i < k -> certValid (i + 1) (chain i) (chain (i + 1))) ->
        ∀ (chain2 : Nat -> Nat), chain2 0 = genesisDig ->
        (∀ i, i < k -> certValid (i + 1) (chain2 i) (chain2 (i + 1))) ->
        chain k = d1 -> chain2 k = d2 -> d1 = d2) := by
  intro k
  induction k with
  | zero =>
    intro d1 d2 c1 h10 _ c2 h20 _ hd1 hd2
    rw [← hd1, ← hd2, h10, h20]
  | succ m ih =>
    intro d1 d2 c1 h10 h1s c2 h20 h2s hd1 hd2
    have hparEq : c1 m = c2 m :=
      ih (c1 m) (c2 m) c1 h10 (fun i hi => h1s i (Nat.lt_succ_of_lt hi))
         c2 h20 (fun i hi => h2s i (Nat.lt_succ_of_lt hi)) rfl rfl
    have hc1 : certValid (m + 1) (c1 m) d1 := by rw [← hd1]; exact h1s m (Nat.lt_succ_self m)
    have hc2 : certValid (m + 1) (c1 m) d2 := by rw [hparEq, ← hd2]; exact h2s m (Nat.lt_succ_self m)
    rcases hCertRule (m + 1) (c1 m) d1 hc1 with ⟨S1, hnd1, hsub1, hmaj1, hv1⟩
    rcases hCertRule (m + 1) (c1 m) d2 hc2 with ⟨S2, hnd2, hsub2, hmaj2, hv2⟩
    rcases PQ10_majority_quorum_intersection (rosterOf (c1 m)) S1 S2 hnd1 hnd2 hsub1 hsub2 hmaj1 hmaj2 with
      ⟨d, hd1m, hd2m⟩
    exact PQ11a_vote_linearization_single_valued (hLogs d).1 (hv1 d hd1m) (hv2 d hd2m)

end OsVaultPqSafety
