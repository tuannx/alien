-- @alien-proof: extracted
-- Lean 4.36.0 (Init-only, kernel-verified) proofs for AlienOS Security:
-- Keystore (`lib/os/keystore.aln`), Boot Commit (`lib/os/boot_commit.aln`), and
-- AlienKey Vault (`lib/os/vault_sm.aln`) over `OsBootKeystoreTypedExtracted`.
import Init
import AlienPrelude
import AlienTypedPrelude
import AlienSimp
import OsBootKeystoreTypedExtracted

namespace OsBootKeystoreTypedProofs

open AlienPrelude AlienTypedPrelude AlienSimp OsBootKeystoreTypedExtracted

/-! ## Section 1: Private Fixnum, Struct Accessor & Trace Helpers -/

private theorem bk_i64 {n : Int} (hlo : -aFxHalf <= n) (hhi : n < aFxHalf) :
    (Int64.ofInt n).toInt = n := alien_i64_ofInt_toInt (by alien_bounds) (by alien_bounds)
private theorem bk_fx {n : Int} (hlo : -aFxHalf <= n) (hhi : n < aFxHalf) :
    alienInFix61I64 (Int64.ofInt n) := alien_inFix61I64_ofInt n hlo hhi
private theorem bk_aOf {n : Int} (hlo : -aFxHalf <= n) (hhi : n < aFxHalf) :
    aOfI64 (Int64.ofInt n) = AVal.int n := by rw [aOfI64, bk_i64 hlo hhi]
private theorem bk_l0 : (Int64.ofInt 0).toInt = 0 := rfl
private theorem bk_l1 : (Int64.ofInt 1).toInt = 1 := rfl
private theorem bk_l2 : (Int64.ofInt 2).toInt = 2 := rfl
private theorem bk_l3 : (Int64.ofInt 3).toInt = 3 := rfl
private theorem bk_l4 : (Int64.ofInt 4).toInt = 4 := rfl
private theorem bk_l5 : (Int64.ofInt 5).toInt = 5 := rfl
private theorem bk_l8 : (Int64.ofInt 8).toInt = 8 := rfl
private theorem bk_lm1 : (Int64.ofInt (-1)).toInt = -1 := rfl
private theorem bk_lu32 : (Int64.ofInt 4294967295).toInt = 4294967295 := rfl
private theorem bk_l52 : (Int64.ofInt 4503599627370495).toInt = 4503599627370495 := rfl
private theorem bk_lvmax : AlienNative.bpk_store_ver_max.toInt = 281474976710655 := rfl
private theorem bk_lgmax : AlienNative.bpk_mount_gen_max.toInt = 32767 := rfl

private theorem bk_ofInt_ite {p : Prop} [Decidable p] {a b : Int} :
    (Int64.ofInt (if p then a else b)).toInt =
      if p then (Int64.ofInt a).toInt else (Int64.ofInt b).toInt := by split <;> rfl
private theorem bk_ite_eq_iff (b : Bool) {x y : Int} (hne : x ≠ y) :
    (if b = true then x else y) = x <-> b = true := by cases b <;> simp [hne.symm]
private theorem bk_add1 {x : Int64} (hx : alienInFix61I64 x) (hhi : x.toInt + 1 < aFxHalf) :
    (aFx61Add x (Int64.ofInt 1)).toInt = x.toInt + 1 := by
  rw [aFx61Add_no_wrap _ _ hx (bk_fx (by alien_bounds) (by alien_bounds)) (by rw [bk_l1]; alien_bounds), bk_l1]
private theorem bk_foldl_inv {a b : Type} {f : a -> b -> a} {P : a -> Prop}
    (hstep : ∀ s e, P s -> P (f s e)) (xs : List b) : ∀ s, P s -> P (xs.foldl f s) := by
  induction xs with
  | nil => intro s hs; exact hs
  | cons x _ ih => intro s hs; rw [List.foldl_cons]; exact ih _ (hstep s x hs)

private theorem bk_of_fields [AValModel] (f : AlienNative.Outcomeflags) :
    outcomeflags_noop (AlienNative.aOf_Outcomeflags f) = aOfBool f.noop /\
    outcomeflags_state_changed (AlienNative.aOf_Outcomeflags f) = aOfBool f.state_changed /\
    outcomeflags_evidence_unknown (AlienNative.aOf_Outcomeflags f) = aOfBool f.evidence_unknown /\
    outcomeflags_issued (AlienNative.aOf_Outcomeflags f) = aOfBool f.issued /\
    outcomeflags_non_app_proven (AlienNative.aOf_Outcomeflags f) = aOfBool f.non_app_proven /\
    outcomeflags_committed (AlienNative.aOf_Outcomeflags f) = aOfBool f.committed := by
  rcases f with ⟨a, b, c, d, e, g⟩
  exact ⟨by cases a <;> rfl, by cases b <;> rfl, by cases c <;> rfl,
         by cases d <;> rfl, by cases e <;> rfl, by cases g <;> rfl⟩

private theorem bk_isList (xs : List (Int64 × Int64)) :
    aIsList (aOfList (aOfPair aOfI64 aOfI64) xs) = true := by cases xs <;> rfl

private theorem bk_sw_fields [AValModel] (sw : AlienNative.Storestatusword)
    (hv : AlienNative.Storestatusword_valid sw) :
    storestatusword_version (AlienNative.aOf_Storestatusword sw) = aOfI64 sw.version /\
    storestatusword_mount_gen (AlienNative.aOf_Storestatusword sw) = aOfI64 sw.mount_gen /\
    storestatusword_claim_seq (AlienNative.aOf_Storestatusword sw) = aOfI64 sw.claim_seq /\
    storestatusword_active_claims (AlienNative.aOf_Storestatusword sw) = aOfList (aOfPair aOfI64 aOfI64) sw.active_claims := by
  have h0 : aVecRef (AlienNative.aOf_Storestatusword sw) (AVal.int 1) = aOfI64 sw.version := by
    unfold AlienNative.aOf_Storestatusword; rw [show AVal.int 1 = AVal.int (Int.ofNat (0 + 1)) from rfl,
      aBoxedStruct_vecRef "__struct_storestatusword" _ 0 (by simp) (by intro e h; cases h)]; rfl
  have h2 : aVecRef (AlienNative.aOf_Storestatusword sw) (AVal.int 3) = aOfI64 sw.mount_gen := by
    unfold AlienNative.aOf_Storestatusword; rw [show AVal.int 3 = AVal.int (Int.ofNat (2 + 1)) from rfl,
      aBoxedStruct_vecRef "__struct_storestatusword" _ 2 (by simp) (by intro e h; cases h)]; rfl
  have h3 : aVecRef (AlienNative.aOf_Storestatusword sw) (AVal.int 4) = aOfI64 sw.claim_seq := by
    unfold AlienNative.aOf_Storestatusword; rw [show AVal.int 4 = AVal.int (Int.ofNat (3 + 1)) from rfl,
      aBoxedStruct_vecRef "__struct_storestatusword" _ 3 (by simp) (by intro e h; cases h)]; rfl
  have h4 : aVecRef (AlienNative.aOf_Storestatusword sw) (AVal.int 5) = aOfList (aOfPair aOfI64 aOfI64) sw.active_claims := by
    unfold AlienNative.aOf_Storestatusword; rw [show AVal.int 5 = AVal.int (Int.ofNat (4 + 1)) from rfl,
      aBoxedStruct_vecRef "__struct_storestatusword" _ 4 (by simp)
        (by intro e h; cases hxc : sw.active_claims <;> simp [hxc, aOfList] at h)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold storestatusword_version; rw [show aIsBoxedStruct "__struct_storestatusword" 5 _ = true from rfl, alien_aGuardTy_true, h0]; exact aRet61_aOfI64 hv.1
  · unfold storestatusword_mount_gen; rw [show aIsBoxedStruct "__struct_storestatusword" 5 _ = true from rfl, alien_aGuardTy_true, h2]; exact aRet61_aOfI64 hv.2.1
  · unfold storestatusword_claim_seq; rw [show aIsBoxedStruct "__struct_storestatusword" 5 _ = true from rfl, alien_aGuardTy_true, h3]; exact aRet61_aOfI64 hv.2.2
  · unfold storestatusword_active_claims; rw [show aIsBoxedStruct "__struct_storestatusword" 5 _ = true from rfl, alien_aGuardTy_true, h4]
    change aGuardTy (aIsList (aOfList (aOfPair aOfI64 aOfI64) sw.active_claims)) _ _ = _; rw [bk_isList, alien_aGuardTy_true]

private theorem bk_mk_sw [AValModel] (v : Int64) (el : Bool) (g c : Int64) (ac : List (Int64 × Int64))
    (hv : alienInFix61I64 v) (hg : alienInFix61I64 g) (hc : alienInFix61I64 c) :
    make_storestatusword (aOfI64 v) (aOfBool el) (aOfI64 g) (aOfI64 c)
      (aOfList (aOfPair aOfI64 aOfI64) ac) = AlienNative.aOf_Storestatusword ⟨v, el, g, c, ac⟩ := by
  unfold make_storestatusword AlienNative.aOf_Storestatusword
  rw [aIn61_aOfI64 hv, aIn61_aOfI64 hg, aIn61_aOfI64 hc, bk_isList]; rfl

private def bkStoreTrace [AValModel] (ops : List Bool) (sw : AVal) : AVal :=
  ops.foldl (fun s op => if op then bpk_store_publish_mount s else bpk_store_invalidate s) sw
private def bkReceiptTrace (evs : List Int64) (u : Int64) : Int64 :=
  evs.foldl (fun cur te => AlienNative.os_vlt_sm_receipt_consume_next_used cur te) u
private def bkPubTrace (evs : List (Int64 × Int64)) (st : Int64) : Int64 :=
  evs.foldl (fun s p => AlienNative.os_vlt_sm_pub_next_state s p.1 p.2) st
private def bkLeaseUsedTrace (evs : List (Int64 × Int64)) (mu : Int64) (u : Int64) : Int64 :=
  evs.foldl (fun cur p => AlienNative.os_vlt_sm_lease_debit_used p.1 p.2 cur mu) u
private def bkUnlockTrace (evs : List Int64) (st : Int64) : Int64 :=
  evs.foldl (fun s ev => AlienNative.os_vlt_sm_unlock_next_state s ev) st
private def bkStoreSmTrace (evs : List Int64) (st : Int64) : Int64 :=
  evs.foldl (fun s ev => AlienNative.os_vlt_sm_store_next_status s ev) st
private def bkLockTrace (steps : Nat) (st : Int64 × Int64) : Int64 × Int64 :=
  Nat.rec st (fun _ p => (AlienNative.os_vlt_sm_lock_next_state p.1 p.2, AlienNative.os_vlt_sm_lock_next_ep p.2)) steps

/-! ## Section 2: Keystore Constants, Section 10.2 Classifier & Combiner (BK1-BK3) -/

/-- BK1: All 18 keystore and 10 boot-commit constants match their exact specifications over
    both `AlienNative` and `AVal` (`*_aval_bridge`), with pairwise-disjoint class bitmasks. -/
theorem BK1_extracted_keystore_and_boot_constants_exact [AValModel] :
    (AlienNative.ks_class_device.toInt = 1 /\ ks_class_device = AVal.int 1 /\ AlienNative.ks_class_afu.toInt = 2 /\ ks_class_afu = AVal.int 2 /\
     AlienNative.ks_class_unlocked.toInt = 4 /\ ks_class_unlocked = AVal.int 4 /\ AlienNative.ks_op_seal.toInt = 1 /\ ks_op_seal = AVal.int 1 /\
     AlienNative.ks_op_unseal.toInt = 2 /\ ks_op_unseal = AVal.int 2 /\ AlienNative.ks_op_aead.toInt = 4 /\ ks_op_aead = AVal.int 4 /\
     AlienNative.ks_op_counter.toInt = 8 /\ ks_op_counter = AVal.int 8 /\ AlienNative.ks_op_admin_pkg.toInt = 16 /\ ks_op_admin_pkg = AVal.int 16 /\
     AlienNative.ks_op_admin_reset.toInt = 32 /\ ks_op_admin_reset = AVal.int 32 /\ AlienNative.ks_cap_flag_oneshot.toInt = 1 /\ ks_cap_flag_oneshot = AVal.int 1 /\
     AlienNative.ks_gen_verdict_blank.toInt = 0 /\ ks_gen_verdict_blank = AVal.int 0 /\ AlienNative.ks_gen_verdict_matched.toInt = 1 /\ ks_gen_verdict_matched = AVal.int 1 /\
     AlienNative.ks_gen_verdict_unmatched.toInt = 2 /\ ks_gen_verdict_unmatched = AVal.int 2 /\ AlienNative.ks_gen_verdict_io_unknown.toInt = 3 /\ ks_gen_verdict_io_unknown = AVal.int 3 /\
     AlienNative.boot_ok.toInt = 0 /\ boot_ok = AVal.int 0 /\ AlienNative.boot_err_clean.toInt = 1 /\ boot_err_clean = AVal.int 1 /\
     AlienNative.boot_err_indet.toInt = 2 /\ boot_err_indet = AVal.int 2 /\ AlienNative.boot_committed_repair.toInt = 3 /\ boot_committed_repair = AVal.int 3) /\
    (AlienNative.bpk_store_ver_max.toInt = 281474976710655 /\ AlienNative.bpk_store_ver_max.toInt = (2 : Int) ^ 48 - 1 /\ bpk_store_ver_max = AVal.int 281474976710655 /\
     AlienNative.bpk_mount_gen_max.toInt = 32767 /\ AlienNative.bpk_mount_gen_max.toInt = (2 : Int) ^ 15 - 1 /\ bpk_mount_gen_max = AVal.int 32767 /\
     AlienNative.bpk_claim_ring_size.toInt = 64 /\ bpk_claim_ring_size = AVal.int 64 /\
     AlienNative.fmt_img_blank.toInt = 0 /\ fmt_img_blank = AVal.int 0 /\ AlienNative.fmt_img_verified.toInt = 1 /\ fmt_img_verified = AVal.int 1 /\
     AlienNative.fmt_img_unmatched.toInt = 2 /\ fmt_img_unmatched = AVal.int 2 /\ AlienNative.fmt_img_ioerr.toInt = 3 /\ fmt_img_ioerr = AVal.int 3 /\
     AlienNative.fmt_act_keep.toInt = 0 /\ fmt_act_keep = AVal.int 0 /\ AlienNative.fmt_act_commit_pend.toInt = 1 /\ fmt_act_commit_pend = AVal.int 1 /\
     AlienNative.fmt_act_new_genesis.toInt = 2 /\ fmt_act_new_genesis = AVal.int 2) /\
    ((AlienNative.ks_class_device &&& AlienNative.ks_class_afu) = 0 /\ (AlienNative.ks_class_device &&& AlienNative.ks_class_unlocked) = 0 /\
     (AlienNative.ks_class_afu &&& AlienNative.ks_class_unlocked) = 0 /\
     (AlienNative.ks_op_seal ||| AlienNative.ks_op_unseal ||| AlienNative.ks_op_aead |||
      AlienNative.ks_op_counter ||| AlienNative.ks_op_admin_pkg ||| AlienNative.ks_op_admin_reset) = Int64.ofInt 63) := by
  rw [AlienNative.ks_class_device_aval_bridge, AlienNative.ks_class_afu_aval_bridge, AlienNative.ks_class_unlocked_aval_bridge,
      AlienNative.ks_op_seal_aval_bridge, AlienNative.ks_op_unseal_aval_bridge, AlienNative.ks_op_aead_aval_bridge,
      AlienNative.ks_op_counter_aval_bridge, AlienNative.ks_op_admin_pkg_aval_bridge, AlienNative.ks_op_admin_reset_aval_bridge,
      AlienNative.ks_cap_flag_oneshot_aval_bridge, AlienNative.ks_gen_verdict_blank_aval_bridge, AlienNative.ks_gen_verdict_matched_aval_bridge,
      AlienNative.ks_gen_verdict_unmatched_aval_bridge, AlienNative.ks_gen_verdict_io_unknown_aval_bridge,
      AlienNative.boot_ok_aval_bridge, AlienNative.boot_err_clean_aval_bridge, AlienNative.boot_err_indet_aval_bridge,
      AlienNative.boot_committed_repair_aval_bridge, AlienNative.bpk_store_ver_max_aval_bridge, AlienNative.bpk_mount_gen_max_aval_bridge,
      AlienNative.bpk_claim_ring_size_aval_bridge, AlienNative.fmt_img_blank_aval_bridge, AlienNative.fmt_img_verified_aval_bridge,
      AlienNative.fmt_img_unmatched_aval_bridge, AlienNative.fmt_img_ioerr_aval_bridge, AlienNative.fmt_act_keep_aval_bridge,
      AlienNative.fmt_act_commit_pend_aval_bridge, AlienNative.fmt_act_new_genesis_aval_bridge]
  simp only [aOfI64]; repeat' constructor; all_goals first | decide | (congr 1; decide)

/-- BK2: Keystore Section 10.2 `ks_classify_outcome` total 6-rule precedence & `AVal` bridge:
    always returns in `{0, 1, 2, 3}`, maps `committed=true` strictly to `0`/`3`, and never
    misclassifies uncommitted `evidence_unknown=true` or unproved `issued=true` as `0`/`1`. -/
theorem BK2_ks_classify_outcome_total_precedence_and_aval_bridge [AValModel]
    (fl : AlienNative.Outcomeflags) (fp : Bool) :
    ks_classify_outcome (AlienNative.aOf_Outcomeflags fl) (aOfBool fp) = aOfI64 (AlienNative.ks_classify_outcome fl fp) /\
    (let r := (AlienNative.ks_classify_outcome fl fp).toInt
     (r = 0 \/ r = 1 \/ r = 2 \/ r = 3) /\ (fl.committed = true -> fp = false -> r = 0) /\ (fl.committed = true -> fp = true -> r = 3) /\
     (fl.committed = false -> fl.evidence_unknown = true -> r = 2 /\ r ≠ 0 /\ r ≠ 1) /\
     (fl.committed = false -> fl.issued = true -> fl.non_app_proven = false -> r = 2 /\ r ≠ 0 /\ r ≠ 1) /\
     (fl.committed = false -> fl.issued = true -> fl.non_app_proven = true -> fl.evidence_unknown = false -> r = 1) /\
     (fl.committed = false -> fl.issued = false -> fl.evidence_unknown = false -> r = if fl.noop then 0 else 1)) := by
  have hf := bk_of_fields fl; rcases fl with ⟨n, sc, eu, isd, nap, cm⟩
  refine ⟨?_, ?_⟩
  · unfold ks_classify_outcome AlienNative.ks_classify_outcome
    rw [show aIsBoxedStruct "__struct_outcomeflags" 6 _ = true from rfl, alien_aGuardTy_true, hf.2.2.2.2.2, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.1, hf.1]
    cases cm <;> cases fp <;> cases isd <;> cases nap <;> cases eu <;> cases n <;> rfl
  · cases sc <;> cases cm <;> cases fp <;> cases isd <;> cases nap <;> cases eu <;> cases n <;>
      simp [AlienNative.ks_classify_outcome, AlienNative.boot_ok, AlienNative.boot_err_clean, AlienNative.boot_err_indet, AlienNative.boot_committed_repair] <;> decide

/-- BK3: Extracted `ks_combine_flags` preserves monotonic OR on `state_changed`/`evidence_unknown`/
    `issued`, binds `committed` strictly to `parent_committed`, requires both proven when both
    issued, and forces `BOOT-ERR-INDET(2)` whenever uncommitted with unknown evidence. -/
theorem BK3_ks_combine_flags_monotonic_and_fail_closed [AValModel]
    (p c : AlienNative.Outcomeflags) (pc fp : Bool) :
    let nap := if p.issued && c.issued then p.non_app_proven && c.non_app_proven
               else if p.issued then p.non_app_proven else if c.issued then c.non_app_proven else false
    let res : AlienNative.Outcomeflags := ⟨p.noop && c.noop, p.state_changed || c.state_changed,
       p.evidence_unknown || c.evidence_unknown, p.issued || c.issued, nap, pc⟩
    ks_combine_flags (AlienNative.aOf_Outcomeflags p) (AlienNative.aOf_Outcomeflags c) (aOfBool pc) = AlienNative.aOf_Outcomeflags res /\
    (res.state_changed = (p.state_changed || c.state_changed)) /\ (res.evidence_unknown = (p.evidence_unknown || c.evidence_unknown)) /\
    (res.issued = (p.issued || c.issued)) /\ (res.committed = pc) /\
    (p.issued = true -> c.issued = true -> (res.non_app_proven = true <-> (p.non_app_proven = true /\ c.non_app_proven = true))) /\
    (pc = false -> (p.evidence_unknown = true \/ c.evidence_unknown = true) ->
      ks_classify_outcome (ks_combine_flags (AlienNative.aOf_Outcomeflags p) (AlienNative.aOf_Outcomeflags c) (aOfBool pc)) (aOfBool fp) = AVal.int 2) := by
  have hfp := bk_of_fields p; have hfc := bk_of_fields c
  have hcomb : ks_combine_flags (AlienNative.aOf_Outcomeflags p) (AlienNative.aOf_Outcomeflags c) (aOfBool pc) =
      AlienNative.aOf_Outcomeflags ⟨p.noop && c.noop, p.state_changed || c.state_changed, p.evidence_unknown || c.evidence_unknown,
        p.issued || c.issued, if p.issued && c.issued then p.non_app_proven && c.non_app_proven
        else if p.issued then p.non_app_proven else if c.issued then c.non_app_proven else false, pc⟩ := by
    unfold ks_combine_flags
    rw [show aIsBoxedStruct "__struct_outcomeflags" 6 (AlienNative.aOf_Outcomeflags p) = true from rfl,
      show aIsBoxedStruct "__struct_outcomeflags" 6 (AlienNative.aOf_Outcomeflags c) = true from rfl,
      alien_aGuardTy_true, alien_aGuardTy_true, hfp.2.2.2.1, hfc.2.2.2.1, hfp.2.2.2.2.1, hfc.2.2.2.2.1,
      hfp.1, hfc.1, hfp.2.1, hfc.2.1, hfp.2.2.1, hfc.2.2.1]
    cases p.noop <;> cases c.noop <;> cases p.state_changed <;> cases c.state_changed <;> cases p.evidence_unknown <;>
      cases c.evidence_unknown <;> cases p.issued <;> cases c.issued <;> cases p.non_app_proven <;> cases c.non_app_proven <;> cases pc <;> rfl
  refine ⟨hcomb, rfl, rfl, rfl, rfl, fun h1 h2 => by simp [h1, h2], fun hpc heu => ?_⟩
  rw [hcomb]
  have h2 := BK2_ks_classify_outcome_total_precedence_and_aval_bridge
    ⟨p.noop && c.noop, p.state_changed || c.state_changed, p.evidence_unknown || c.evidence_unknown, p.issued || c.issued,
     if p.issued && c.issued then p.non_app_proven && c.non_app_proven else if p.issued then p.non_app_proven else if c.issued then c.non_app_proven else false, pc⟩ fp
  rw [h2.1, aOfI64, (h2.2.2.2.2.1 hpc (by rcases heu with h | h <;> simp [h])).1]

/-! ## Section 3: Boot Commit StoreStatusWord, Saturation & Formatter Rewind (BK4-BK6) -/

/-- BK4: `bpk_store_status_init` yields `(0, false, 0, 0, [])`; `bpk_store_publish_mount`
    strictly advances `(version+1, true, mount_gen+1)` below `(MAX-1, MAX-1)` and saturates
    terminally ineligible to `(MAX, false, MAX)` at or above `MAX-1`. -/
theorem BK4_store_status_init_and_publish_mount_saturation [AValModel] :
    (bpk_store_status_init = AlienNative.aOf_Storestatusword ⟨Int64.ofInt 0, false, Int64.ofInt 0, Int64.ofInt 0, []⟩) /\
    (∀ sw : AlienNative.Storestatusword, AlienNative.Storestatusword_valid sw ->
      (0 <= sw.version.toInt -> sw.version.toInt < 281474976710654 -> 0 <= sw.mount_gen.toInt -> sw.mount_gen.toInt < 32766 ->
        let v1 := aFx61Add sw.version (Int64.ofInt 1); let g1 := aFx61Add sw.mount_gen (Int64.ofInt 1)
        bpk_store_publish_mount (AlienNative.aOf_Storestatusword sw) = AlienNative.aOf_Storestatusword ⟨v1, true, g1, sw.claim_seq, sw.active_claims⟩ /\
        v1.toInt = sw.version.toInt + 1 /\ v1.toInt < 281474976710655 /\ g1.toInt = sw.mount_gen.toInt + 1 /\ g1.toInt < 32767) /\
      ((sw.version.toInt < 0 \/ sw.mount_gen.toInt < 0 \/ sw.version.toInt >= 281474976710654 \/ sw.mount_gen.toInt >= 32766) ->
        bpk_store_publish_mount (AlienNative.aOf_Storestatusword sw) =
          AlienNative.aOf_Storestatusword ⟨AlienNative.bpk_store_ver_max, false, AlienNative.bpk_mount_gen_max, sw.claim_seq, sw.active_claims⟩)) := by
  have hb0 := bk_fx (n := 0) (by alien_bounds) (by alien_bounds); have hb1 := bk_fx (n := 1) (by alien_bounds) (by alien_bounds)
  have hbv : alienInFix61I64 AlienNative.bpk_store_ver_max := bk_fx (by alien_bounds) (by alien_bounds)
  have hbg : alienInFix61I64 AlienNative.bpk_mount_gen_max := bk_fx (by alien_bounds) (by alien_bounds)
  have hvsub : (aFx61Sub AlienNative.bpk_store_ver_max (Int64.ofInt 1)).toInt = 281474976710654 := by
    rw [aFx61Sub_no_wrap _ _ hbv hb1 (by rw [bk_lvmax, bk_l1]; alien_bounds), bk_lvmax, bk_l1]; rfl
  have hgsub : (aFx61Sub AlienNative.bpk_mount_gen_max (Int64.ofInt 1)).toInt = 32766 := by
    rw [aFx61Sub_no_wrap _ _ hbg hb1 (by rw [bk_lgmax, bk_l1]; alien_bounds), bk_lgmax, bk_l1]; rfl
  refine ⟨rfl, fun sw hv => ?_⟩
  have hsf := bk_sw_fields sw hv
  have hprep : bpk_store_publish_mount (AlienNative.aOf_Storestatusword sw) =
      if (aFx61Lt sw.version (Int64.ofInt 0) || aFx61Lt sw.mount_gen (Int64.ofInt 0) ||
          aFx61Ge sw.version (aFx61Sub AlienNative.bpk_store_ver_max (Int64.ofInt 1)) ||
          aFx61Ge sw.mount_gen (aFx61Sub AlienNative.bpk_mount_gen_max (Int64.ofInt 1))) then
        AlienNative.aOf_Storestatusword ⟨AlienNative.bpk_store_ver_max, false, AlienNative.bpk_mount_gen_max, sw.claim_seq, sw.active_claims⟩
      else AlienNative.aOf_Storestatusword ⟨aFx61Add sw.version (Int64.ofInt 1), true, aFx61Add sw.mount_gen (Int64.ofInt 1), sw.claim_seq, sw.active_claims⟩ := by
    unfold bpk_store_publish_mount; dsimp only
    rw [show aIsBoxedStruct "__struct_storestatusword" 5 _ = true from rfl, alien_aGuardTy_true, hsf.1, hsf.2.1, hsf.2.2.1, hsf.2.2.2,
      AlienNative.bpk_store_ver_max_aval_bridge, AlienNative.bpk_mount_gen_max_aval_bridge,
      <- bk_aOf (n := 0) (by alien_bounds) (by alien_bounds), <- bk_aOf (n := 1) (by alien_bounds) (by alien_bounds),
      aFxLt_aOfI64 _ _ hv.1 hb0, aFxLt_aOfI64 _ _ hv.2.1 hb0, aFxSub_aOfI64 _ _ hbv hb1, aFxSub_aOfI64 _ _ hbg hb1,
      aFxGe_aOfI64 _ _ hv.1 (aFx61Sub_inFix61 _ _), aFxGe_aOfI64 _ _ hv.2.1 (aFx61Sub_inFix61 _ _),
      aFxAdd_aOfI64 _ _ hv.1 hb1, aFxAdd_aOfI64 _ _ hv.2.1 hb1, show AVal.nil = aOfBool false from rfl,
      show aTrue = aOfBool true from rfl, bk_mk_sw _ false _ _ _ hbv hbg hv.2.2,
      bk_mk_sw _ true _ _ _ (aFx61Add_inFix61 _ _) (aFx61Add_inFix61 _ _) hv.2.2]
    cases aFx61Lt sw.version (Int64.ofInt 0) <;> cases aFx61Lt sw.mount_gen (Int64.ofInt 0) <;>
      cases aFx61Ge sw.version (aFx61Sub AlienNative.bpk_store_ver_max (Int64.ofInt 1)) <;>
      cases aFx61Ge sw.mount_gen (aFx61Sub AlienNative.bpk_mount_gen_max (Int64.ofInt 1)) <;> rfl
  refine ⟨fun hv0 hvhi hg0 hghi => ?_, fun hsat => ?_⟩
  · have hc : (aFx61Lt sw.version (Int64.ofInt 0) || aFx61Lt sw.mount_gen (Int64.ofInt 0) ||
        aFx61Ge sw.version (aFx61Sub AlienNative.bpk_store_ver_max (Int64.ofInt 1)) ||
        aFx61Ge sw.mount_gen (aFx61Sub AlienNative.bpk_mount_gen_max (Int64.ofInt 1))) = false := by
      simp only [aFx61Lt, aFx61Ge, bk_l0, hvsub, hgsub, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hv1 := bk_add1 hv.1 (by alien_bounds); have hg1 := bk_add1 hv.2.1 (by alien_bounds)
    rw [hprep, hc]; exact ⟨rfl, hv1, by omega, hg1, by omega⟩
  · have hc : (aFx61Lt sw.version (Int64.ofInt 0) || aFx61Lt sw.mount_gen (Int64.ofInt 0) ||
        aFx61Ge sw.version (aFx61Sub AlienNative.bpk_store_ver_max (Int64.ofInt 1)) ||
        aFx61Ge sw.mount_gen (aFx61Sub AlienNative.bpk_mount_gen_max (Int64.ofInt 1))) = true := by
      simp only [aFx61Lt, aFx61Ge, bk_l0, hvsub, hgsub, Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [hprep, hc]; rfl

/-- BK5: `bpk_store_invalidate` clears `eligible=false` and monotonically advances `version`
    (saturated at `MAX`); once saturated at `(MAX, false, MAX)`, ANY trace of publish-mount /
    invalidate stays permanently ineligible. Also proves `slot_occupied_p` exactness. -/
theorem BK5_store_invalidate_and_terminal_saturation_trace [AValModel] :
    (∀ sw : AlienNative.Storestatusword, AlienNative.Storestatusword_valid sw ->
      (sw.version.toInt < 281474976710655 ->
        let v1 := aFx61Add sw.version (Int64.ofInt 1)
        bpk_store_invalidate (AlienNative.aOf_Storestatusword sw) = AlienNative.aOf_Storestatusword ⟨v1, false, sw.mount_gen, sw.claim_seq, sw.active_claims⟩ /\
        v1.toInt = sw.version.toInt + 1) /\
      (sw.version.toInt >= 281474976710655 ->
        bpk_store_invalidate (AlienNative.aOf_Storestatusword sw) =
          AlienNative.aOf_Storestatusword ⟨AlienNative.bpk_store_ver_max, false, sw.mount_gen, sw.claim_seq, sw.active_claims⟩)) /\
    (∀ (ops : List Bool) (c : Int64) (ac : List (Int64 × Int64)), alienInFix61I64 c ->
      let sat := AlienNative.aOf_Storestatusword ⟨AlienNative.bpk_store_ver_max, false, AlienNative.bpk_mount_gen_max, c, ac⟩
      bkStoreTrace ops sat = sat) /\
    (∀ (xs : List (Int64 × Int64)) (s : Int64) (fuel : Nat),
      alienInFix61I64 s -> (∀ p ∈ xs, alienInFix61I64 p.2) -> xs.length < fuel ->
      slot_occupied_p fuel (aOfList (aOfPair aOfI64 aOfI64) xs) (aOfI64 s) = aOfBool (xs.any (fun p => aFx61Eq p.2 s))) := by
  have hb1 := bk_fx (n := 1) (by alien_bounds) (by alien_bounds)
  have hbv : alienInFix61I64 AlienNative.bpk_store_ver_max := bk_fx (by alien_bounds) (by alien_bounds)
  have hbg : alienInFix61I64 AlienNative.bpk_mount_gen_max := bk_fx (by alien_bounds) (by alien_bounds)
  have hinv : ∀ sw : AlienNative.Storestatusword, AlienNative.Storestatusword_valid sw ->
      (sw.version.toInt < 281474976710655 ->
        bpk_store_invalidate (AlienNative.aOf_Storestatusword sw) =
          AlienNative.aOf_Storestatusword ⟨aFx61Add sw.version (Int64.ofInt 1), false, sw.mount_gen, sw.claim_seq, sw.active_claims⟩ /\
        (aFx61Add sw.version (Int64.ofInt 1)).toInt = sw.version.toInt + 1) /\
      (sw.version.toInt >= 281474976710655 ->
        bpk_store_invalidate (AlienNative.aOf_Storestatusword sw) =
          AlienNative.aOf_Storestatusword ⟨AlienNative.bpk_store_ver_max, false, sw.mount_gen, sw.claim_seq, sw.active_claims⟩) := by
    intro sw hv; have hsf := bk_sw_fields sw hv
    have hprep : bpk_store_invalidate (AlienNative.aOf_Storestatusword sw) =
        if aFx61Lt sw.version AlienNative.bpk_store_ver_max then
          AlienNative.aOf_Storestatusword ⟨aFx61Add sw.version (Int64.ofInt 1), false, sw.mount_gen, sw.claim_seq, sw.active_claims⟩
        else AlienNative.aOf_Storestatusword ⟨AlienNative.bpk_store_ver_max, false, sw.mount_gen, sw.claim_seq, sw.active_claims⟩ := by
      unfold bpk_store_invalidate; dsimp only
      rw [show aIsBoxedStruct "__struct_storestatusword" 5 _ = true from rfl, alien_aGuardTy_true, hsf.1, hsf.2.1, hsf.2.2.1, hsf.2.2.2,
        AlienNative.bpk_store_ver_max_aval_bridge, <- bk_aOf (n := 1) (by alien_bounds) (by alien_bounds),
        aFxLt_aOfI64 _ _ hv.1 hbv, aFxAdd_aOfI64 _ _ hv.1 hb1, show AVal.nil = aOfBool false from rfl]
      cases aFx61Lt sw.version AlienNative.bpk_store_ver_max
      · rw [show aTruth (aOfBool false) = false from rfl]; simp only [Bool.false_eq_true, ite_false]; rw [bk_mk_sw _ false _ _ _ hbv hv.2.1 hv.2.2]; rfl
      · rw [show aTruth (aOfBool true) = true from rfl]; simp only [ite_true]; rw [bk_mk_sw _ false _ _ _ (aFx61Add_inFix61 _ _) hv.2.1 hv.2.2]; rfl
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hc : aFx61Lt sw.version AlienNative.bpk_store_ver_max = true := by rw [aFx61Lt, bk_lvmax, decide_eq_true_eq]; omega
      rw [hprep, hc]; exact ⟨rfl, bk_add1 hv.1 (by have := hv.1; alien_bounds)⟩
    · have hc : aFx61Lt sw.version AlienNative.bpk_store_ver_max = false := by rw [aFx61Lt, bk_lvmax, decide_eq_false_iff_not]; omega
      rw [hprep, hc]; rfl
  refine ⟨hinv, fun ops c ac hc => ?_, fun xs s fuel hs hxs hlt => ?_⟩
  · let sws : AlienNative.Storestatusword := ⟨AlienNative.bpk_store_ver_max, false, AlienNative.bpk_mount_gen_max, c, ac⟩
    have hsv : AlienNative.Storestatusword_valid sws := ⟨hbv, hbg, hc⟩
    have hp := (BK4_store_status_init_and_publish_mount_saturation.2 sws hsv).2 (Or.inr (Or.inr (Or.inl (by dsimp [sws]; rw [bk_lvmax]; omega))))
    have hi := (hinv sws hsv).2 (by dsimp [sws]; rw [bk_lvmax]; omega)
    exact bk_foldl_inv (P := fun x => x = AlienNative.aOf_Storestatusword sws)
      (fun x op hx => by subst hx; cases op <;> simp only [Bool.false_eq_true, ite_false, ite_true, hp, hi] <;> rfl) ops _ rfl
  · induction xs generalizing fuel with
    | nil =>
      cases fuel with
      | zero => omega
      | succ f => unfold slot_occupied_p; rw [aOfList_nil, show aIsList AVal.nil = true from rfl, alien_aGuardTy_true, aIn61_aOfI64 hs, alien_aGuard_true]; rfl
    | cons hd tl ih =>
      cases fuel with
      | zero => simp at hlt
      | succ f =>
        have hhd := hxs hd List.mem_cons_self; have htl : ∀ p ∈ tl, alienInFix61I64 p.2 := fun p hp => hxs p (List.mem_cons_of_mem hd hp)
        unfold slot_occupied_p
        rw [show aIsList (aOfList (aOfPair aOfI64 aOfI64) (hd :: tl)) = true from bk_isList (hd :: tl),
          alien_aGuardTy_true, aIn61_aOfI64 hs, alien_aGuard_true, aOfList_cons,
          show aTruth (aNot (aNull (AVal.pair (aOfPair aOfI64 aOfI64 hd) (aOfList (aOfPair aOfI64 aOfI64) tl)))) = true from rfl]
        simp only [ite_true, aCar, aCdr, aOfPair, aFxEq_aOfI64 _ _ hhd hs, List.any_cons]
        cases aFx61Eq hd.2 s
        · rw [aTruth_aOfBool]; simp only [Bool.false_eq_true, ite_false, Bool.false_or]; exact ih f htl (by simp at hlt; omega)
        · rw [aTruth_aOfBool]; simp only [ite_true, Bool.true_or]

/-- BK6: Extracted `bpk_format_next_step` (both `AlienNative` and `AVal` via proven bridge)
    rewinds to `0` on epoch mismatch, out-of-range step, or unverified milestone, preserves
    `prog_step` strictly when `prog_epoch = target_epoch`, `1 <= prog_step <= 2`, and
    `milestone_verified = true`, and always outputs in `{0, 1, 2}`. -/
theorem BK6_bpk_format_next_step_rewind_and_aval_bridge [AValModel]
    (te pe ps : Int64) (mv : Bool) (hte : alienInFix61I64 te) (hpe : alienInFix61I64 pe) (hps : alienInFix61I64 ps) :
    bpk_format_next_step (aOfI64 te) (aOfI64 pe) (aOfI64 ps) (aOfBool mv) = aOfI64 (AlienNative.bpk_format_next_step te pe ps mv) /\
    (let r := (AlienNative.bpk_format_next_step te pe ps mv).toInt
     (r = 0 \/ r = 1 \/ r = 2) /\ ((pe.toInt ≠ te.toInt \/ ps.toInt <= 0 \/ ps.toInt > 2 \/ mv = false) -> r = 0) /\
     (pe.toInt = te.toInt -> 1 <= ps.toInt -> ps.toInt <= 2 -> mv = true -> r = ps.toInt)) := by
  have hb0 := bk_fx (n := 0) (by alien_bounds) (by alien_bounds); have hb2 := bk_fx (n := 2) (by alien_bounds) (by alien_bounds)
  have hrt : (Int64.ofInt ps.toInt).toInt = ps.toInt := bk_i64 hps.1 hps.2
  refine ⟨?_, ?_⟩
  · unfold bpk_format_next_step AlienNative.bpk_format_next_step
    rw [aIn61_aOfI64 hte, aIn61_aOfI64 hpe, aIn61_aOfI64 hps, alien_aGuard_true, alien_aGuard_true, alien_aGuard_true,
      <- bk_aOf (n := 0) (by alien_bounds) (by alien_bounds), <- bk_aOf (n := 2) (by alien_bounds) (by alien_bounds),
      aFxEq_aOfI64 _ _ hpe hte, aFxLe_aOfI64 _ _ hps hb0, aFxGt_aOfI64 _ _ hps hb2, aNot_aOfBool, aNot_aOfBool, aTruth_aOfBool, aTruth_aOfBool]
    cases aFx61Eq pe te <;> cases aFx61Le ps (Int64.ofInt 0) <;> cases aFx61Gt ps (Int64.ofInt 2) <;> cases mv
    all_goals simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.or_false, Bool.or_true, ite_true, ite_false, aOfBool, aBool, aTrue, aTruth, aOfI64, bk_l0, hrt]
    all_goals first | rfl | exact alien_ret61_of_bounds hps
  · unfold AlienNative.bpk_format_next_step; dsimp only; simp only [aFx61Eq, aFx61Le, aFx61Gt, bk_l0, bk_l2]
    by_cases heq : pe.toInt = te.toInt
    · by_cases hrng : ps.toInt <= 0 \/ ps.toInt > 2
      · have hc : (decide (ps.toInt <= 0) || decide (ps.toInt > 2)) = true := by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hrng
        simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, hc, ite_true, bk_l0]
        exact ⟨Or.inl trivial, fun _ => trivial, fun _ h1 h2 _ => by omega⟩
      · have hc : (decide (ps.toInt <= 0) || decide (ps.toInt > 2)) = false := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        cases mv <;> simp only [heq, decide_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, hc, bk_l0, hrt]
        · exact ⟨Or.inl trivial, fun _ => trivial, fun _ _ _ hm => by cases hm⟩
        · refine ⟨by omega, ?_, fun _ _ _ _ => trivial⟩; intro h; rcases h with h | h | h | h <;> first | omega | cases h
    · simp only [heq, decide_false, Bool.not_false, ite_true, bk_l0]; exact ⟨Or.inl trivial, fun _ => trivial, fun h _ _ _ => False.elim h⟩

/-! ## Section 4: AlienKey Vault State-Machine Proofs (BK7-BK13) -/

/-- BK7: AlienKey Vault one-shot receipt burn (both `AlienNative` and `AVal`):
    `receipt_consume_allow` admits strictly on `used=0` + all 4 guards `= 1`;
    `receipt_consume_next_used` latches `used=1` even on mismatch (VLT5-M1!) and is sticky. -/
theorem BK7_vault_receipt_consume_allow_and_burn_latch_trace [AValModel] :
    (∀ u unl b r e : Int64, alienInFix61I64 u -> alienInFix61I64 unl -> alienInFix61I64 b -> alienInFix61I64 r -> alienInFix61I64 e ->
      os_vlt_sm_receipt_consume_allow (aOfI64 u) (aOfI64 unl) (aOfI64 b) (aOfI64 r) (aOfI64 e) = aOfI64 (AlienNative.os_vlt_sm_receipt_consume_allow u unl b r e) /\
      ((AlienNative.os_vlt_sm_receipt_consume_allow u unl b r e).toInt = 1 <-> (u.toInt = 0 /\ unl.toInt = 1 /\ b.toInt = 1 /\ r.toInt = 1 /\ e.toInt = 1)) /\
      ((AlienNative.os_vlt_sm_receipt_consume_allow u unl b r e).toInt = 0 \/ (AlienNative.os_vlt_sm_receipt_consume_allow u unl b r e).toInt = 1)) /\
    (∀ u te : Int64, alienInFix61I64 u -> alienInFix61I64 te ->
      os_vlt_sm_receipt_consume_next_used (aOfI64 u) (aOfI64 te) = aOfI64 (AlienNative.os_vlt_sm_receipt_consume_next_used u te) /\
      (u.toInt = 0 -> te.toInt = 1 -> (AlienNative.os_vlt_sm_receipt_consume_next_used u te).toInt = 1) /\
      (u.toInt = 1 -> (AlienNative.os_vlt_sm_receipt_consume_next_used u te).toInt = 1)) /\
    (∀ (evs : List Int64) (u unl b r e : Int64), u.toInt = 1 ->
      (bkReceiptTrace evs u).toInt = 1 /\ (AlienNative.os_vlt_sm_receipt_consume_allow (bkReceiptTrace evs u) unl b r e).toInt = 0) := by
  refine ⟨fun u unl b r e hu hunl hb hr he => ?_, fun u te hu hte => ?_, fun evs u unl b r e hu => ?_⟩
  · refine ⟨AlienNative.os_vlt_sm_receipt_consume_allow_aval_bridge u unl b r e hu hunl hb hr he, ?_, ?_⟩
    · unfold AlienNative.os_vlt_sm_receipt_consume_allow; rw [bk_ofInt_ite, bk_l1, bk_l0, bk_ite_eq_iff _ (by omega)]
      simp only [aFx61Eq, bk_l0, bk_l1, Bool.and_eq_true, decide_eq_true_eq]
    · unfold AlienNative.os_vlt_sm_receipt_consume_allow; rw [bk_ofInt_ite, bk_l1, bk_l0]; split; exact Or.inr rfl; exact Or.inl rfl
  · refine ⟨AlienNative.os_vlt_sm_receipt_consume_next_used_aval_bridge u te hu hte, ?_, ?_⟩
    · intro h0 h1; unfold AlienNative.os_vlt_sm_receipt_consume_next_used; simp only [aFx61Eq, h0, h1, bk_l0, bk_l1]; decide
    · intro h1; unfold AlienNative.os_vlt_sm_receipt_consume_next_used; simp only [aFx61Eq, h1, bk_l1, decide_true, ite_true]
  · have ht : (bkReceiptTrace evs u).toInt = 1 := bk_foldl_inv (P := fun x => x.toInt = 1)
      (fun x _ hx => by unfold AlienNative.os_vlt_sm_receipt_consume_next_used; simp only [aFx61Eq, hx, bk_l1, decide_true, ite_true]) evs u hu
    refine ⟨ht, ?_⟩; unfold AlienNative.os_vlt_sm_receipt_consume_allow
    simp only [aFx61Eq, ht, bk_l0, show decide ((1 : Int) = 0) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, bk_l0]

/-- BK8: AlienKey Vault publication token state machine (both `AlienNative` and `AVal`):
    `pub_allow` admits strictly from `PREPARED(1)` with `custody_ok=1 /\ root17_ok=1`;
    `PUBLISHED(2)` and `CANCELLED(3)` are strictly terminal absorbing fixed points. -/
theorem BK8_vault_pub_allow_and_terminal_state_trace [AValModel] :
    (∀ st cu r17 : Int64, alienInFix61I64 st -> alienInFix61I64 cu -> alienInFix61I64 r17 ->
      os_vlt_sm_pub_allow (aOfI64 st) (aOfI64 cu) (aOfI64 r17) = aOfI64 (AlienNative.os_vlt_sm_pub_allow st cu r17) /\
      os_vlt_sm_pub_next_state (aOfI64 st) (aOfI64 cu) (aOfI64 r17) = aOfI64 (AlienNative.os_vlt_sm_pub_next_state st cu r17) /\
      ((AlienNative.os_vlt_sm_pub_allow st cu r17).toInt = 1 <-> (st.toInt = 1 /\ cu.toInt = 1 /\ r17.toInt = 1)) /\
      (st.toInt = 1 -> (AlienNative.os_vlt_sm_pub_next_state st cu r17).toInt = if cu.toInt = 1 /\ r17.toInt = 1 then 2 else 3) /\
      (st.toInt ≠ 1 -> st.toInt ≠ 2 -> (AlienNative.os_vlt_sm_pub_next_state st cu r17).toInt = 3)) /\
    (∀ (evs : List (Int64 × Int64)) (st cu r17 : Int64),
      (st.toInt = 2 -> (bkPubTrace evs st).toInt = 2 /\ (AlienNative.os_vlt_sm_pub_allow (bkPubTrace evs st) cu r17).toInt = 0) /\
      (st.toInt = 3 -> (bkPubTrace evs st).toInt = 3 /\ (AlienNative.os_vlt_sm_pub_allow (bkPubTrace evs st) cu r17).toInt = 0)) := by
  refine ⟨fun st cu r17 hst hcu hr17 => ?_, fun evs st cu r17 => ⟨fun h2 => ?_, fun h3 => ?_⟩⟩
  · refine ⟨AlienNative.os_vlt_sm_pub_allow_aval_bridge st cu r17 hst hcu hr17,
      AlienNative.os_vlt_sm_pub_next_state_aval_bridge st cu r17 hst hcu hr17, ?_, ?_, ?_⟩
    · unfold AlienNative.os_vlt_sm_pub_allow; rw [bk_ofInt_ite, bk_l1, bk_l0, bk_ite_eq_iff _ (by omega)]
      simp only [aFx61Eq, bk_l1, Bool.and_eq_true, decide_eq_true_eq]
    · intro h1; unfold AlienNative.os_vlt_sm_pub_next_state
      simp only [aFx61Eq, h1, bk_l1, bk_l2, bk_l3, show decide ((1 : Int) = 2) = false from rfl,
        show decide ((1 : Int) = 3) = false from rfl, Bool.false_eq_true, ite_false, decide_true, ite_true]
      by_cases hc : cu.toInt = 1 /\ r17.toInt = 1
      · simp only [hc, decide_true, Bool.and_self, and_self, ite_true, bk_l2]
      · have hf : (decide (cu.toInt = 1) && decide (r17.toInt = 1)) = false := by
          cases hcu1 : decide (cu.toInt = 1) <;> cases hr1 : decide (r17.toInt = 1) <;> simp_all
        simp only [hf, hc, Bool.false_eq_true, ite_false, bk_l3]
    · intro hne1 hne2; unfold AlienNative.os_vlt_sm_pub_next_state
      simp only [aFx61Eq, bk_l1, bk_l2, bk_l3, hne1, hne2, decide_false, Bool.false_eq_true, ite_false, bk_ofInt_ite]; split <;> rfl
  · have ht : (bkPubTrace evs st).toInt = 2 := bk_foldl_inv (P := fun x => x.toInt = 2)
      (fun x _ hx => by unfold AlienNative.os_vlt_sm_pub_next_state; simp only [aFx61Eq, hx, bk_l2, decide_true, ite_true]) evs st h2
    refine ⟨ht, ?_⟩; unfold AlienNative.os_vlt_sm_pub_allow
    simp only [aFx61Eq, ht, bk_l1, show decide ((2 : Int) = 1) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, bk_l0]
  · have ht : (bkPubTrace evs st).toInt = 3 := bk_foldl_inv (P := fun x => x.toInt = 3)
      (fun x _ hx => by unfold AlienNative.os_vlt_sm_pub_next_state; simp only [aFx61Eq, hx, bk_l2, bk_l3,
        show decide ((3 : Int) = 2) = false from rfl, Bool.false_eq_true, ite_false, decide_true, ite_true]) evs st h3
    refine ⟨ht, ?_⟩; unfold AlienNative.os_vlt_sm_pub_allow
    simp only [aFx61Eq, ht, bk_l1, show decide ((3 : Int) = 1) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, bk_l0]

/-- BK9: AlienKey Vault burn-before-decrypt lease quota (both `AlienNative` and `AVal`):
    advances `used+1 <= max_uses <= 8` strictly when `active=1 /\ revoked=0 /\ 0 <= used < max_uses`,
    halts `used` unchanged when revoked, inactive, or exhausted, and preserves `0 <= used <= max_uses <= 8`
    across arbitrary multi-step debit traces. -/
theorem BK9_vault_lease_debit_quota_bounded_trace [AValModel] :
    (∀ act rev u mu : Int64, alienInFix61I64 act -> alienInFix61I64 rev -> alienInFix61I64 u -> alienInFix61I64 mu ->
      os_vlt_sm_lease_debit_used (aOfI64 act) (aOfI64 rev) (aOfI64 u) (aOfI64 mu) = aOfI64 (AlienNative.os_vlt_sm_lease_debit_used act rev u mu) /\
      (act.toInt = 1 -> rev.toInt = 0 -> 0 <= u.toInt -> 1 <= mu.toInt -> mu.toInt <= 8 -> u.toInt < mu.toInt ->
        (AlienNative.os_vlt_sm_lease_debit_used act rev u mu).toInt = u.toInt + 1 /\ (AlienNative.os_vlt_sm_lease_debit_used act rev u mu).toInt <= mu.toInt) /\
      ((rev.toInt ≠ 0 \/ act.toInt ≠ 1 \/ u.toInt >= mu.toInt \/ mu.toInt < 1 \/ mu.toInt > 8 \/ u.toInt < 0) ->
        (AlienNative.os_vlt_sm_lease_debit_used act rev u mu).toInt = u.toInt)) /\
    (∀ (evs : List (Int64 × Int64)) (u mu : Int64), 0 <= u.toInt -> u.toInt <= mu.toInt -> 1 <= mu.toInt -> mu.toInt <= 8 ->
      let u' := (bkLeaseUsedTrace evs mu u).toInt; 0 <= u' /\ u' <= mu.toInt /\ u' <= 8) := by
  refine ⟨fun act rev u mu hact hrev hu hmu => ?_, fun evs u mu hu0 humu hmu1 hmu8 => ?_⟩
  · refine ⟨AlienNative.os_vlt_sm_lease_debit_used_aval_bridge act rev u mu hact hrev hu hmu, ?_, ?_⟩
    · intro ha hr hu0 hmu1 hmu8 hlt
      have hc : (aFx61Eq act (Int64.ofInt 1) && (aFx61Eq rev (Int64.ofInt 0) &&
          (aFx61Ge u (Int64.ofInt 0) && (aFx61Ge mu (Int64.ofInt 1) && (aFx61Le mu (Int64.ofInt 8) && aFx61Lt u mu))))) = true := by
        simp only [aFx61Eq, aFx61Ge, aFx61Le, aFx61Lt, bk_l0, bk_l1, bk_l8, Bool.and_eq_true, decide_eq_true_eq]; omega
      unfold AlienNative.os_vlt_sm_lease_debit_used; simp only [hc, ite_true, bk_add1 hu (by alien_bounds)]; exact ⟨trivial, by omega⟩
    · intro hblk
      have hc : (aFx61Eq act (Int64.ofInt 1) && (aFx61Eq rev (Int64.ofInt 0) &&
          (aFx61Ge u (Int64.ofInt 0) && (aFx61Ge mu (Int64.ofInt 1) && (aFx61Le mu (Int64.ofInt 8) && aFx61Lt u mu))))) = false := by
        simp only [aFx61Eq, aFx61Ge, aFx61Le, aFx61Lt, bk_l0, bk_l1, bk_l8, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      unfold AlienNative.os_vlt_sm_lease_debit_used; simp only [hc, Bool.false_eq_true, ite_false]
  · have hb : 0 <= (bkLeaseUsedTrace evs mu u).toInt /\ (bkLeaseUsedTrace evs mu u).toInt <= mu.toInt :=
      bk_foldl_inv (P := fun x => 0 <= x.toInt /\ x.toInt <= mu.toInt) (fun x p hx => by
        unfold AlienNative.os_vlt_sm_lease_debit_used; split <;> rename_i hc
        · simp only [aFx61Eq, aFx61Ge, aFx61Le, aFx61Lt, bk_l0, bk_l1, bk_l8, Bool.and_eq_true, decide_eq_true_eq] at hc
          rw [bk_add1 (by unfold alienInFix61I64 alienInFix61 aFxHalf; omega) (by alien_bounds)]; omega
        · omega) evs u ⟨hu0, humu⟩
    exact ⟨hb.1, hb.2, by omega⟩

/-- BK10: AlienKey Vault single-flight unlock fence (`NONE(0) -> OPEN(1) -> VERIFIED(2) -> NONE(0)`)
    over both `AlienNative` and `AVal`: blocks direct `0 -> 2` jump, event `4` voids any state,
    traces stay closed in `{0, 1, 2}`, and `install_allow` strictly requires `VERIFIED(2)` + guards. -/
theorem BK10_vault_unlock_fence_transitions_and_install_gate [AValModel] :
    (∀ st ev : Int64, alienInFix61I64 st -> alienInFix61I64 ev ->
      os_vlt_sm_unlock_next_state (aOfI64 st) (aOfI64 ev) = aOfI64 (AlienNative.os_vlt_sm_unlock_next_state st ev) /\
      (st.toInt = 0 -> (AlienNative.os_vlt_sm_unlock_next_state st ev).toInt ≠ 2) /\
      (ev.toInt = 4 -> (AlienNative.os_vlt_sm_unlock_next_state st ev).toInt = 0)) /\
    (∀ (evs : List Int64) (st : Int64), (st.toInt = 0 \/ st.toInt = 1 \/ st.toInt = 2) ->
      let s := (bkUnlockTrace evs st).toInt; s = 0 \/ s = 1 \/ s = 2) /\
    (∀ st br le dg : Int64, alienInFix61I64 st -> alienInFix61I64 br -> alienInFix61I64 le -> alienInFix61I64 dg ->
      os_vlt_sm_unlock_install_allow (aOfI64 st) (aOfI64 br) (aOfI64 le) (aOfI64 dg) = aOfI64 (AlienNative.os_vlt_sm_unlock_install_allow st br le dg) /\
      ((AlienNative.os_vlt_sm_unlock_install_allow st br le dg).toInt = 1 <-> (st.toInt = 2 /\ br.toInt = 1 /\ le.toInt = 1 /\ dg.toInt = 1))) := by
  refine ⟨fun st ev hst hev => ?_, fun evs st hst => ?_, fun st br le dg hst hbr hle hdg => ?_⟩
  · refine ⟨AlienNative.os_vlt_sm_unlock_next_state_aval_bridge st ev hst hev, ?_, ?_⟩
    · intro h0; unfold AlienNative.os_vlt_sm_unlock_next_state
      simp only [aFx61Eq, h0, bk_l0, bk_l1, bk_l2, bk_l3, bk_l4, show decide ((0 : Int) = 1) = false from rfl,
        show decide ((0 : Int) = 2) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, bk_ofInt_ite]
      split; omega; split <;> omega
    · intro h4; unfold AlienNative.os_vlt_sm_unlock_next_state
      simp only [aFx61Eq, h4, bk_l0, bk_l1, bk_l2, bk_l3, bk_l4, show decide ((4 : Int) = 1) = false from rfl,
        show decide ((4 : Int) = 2) = false from rfl, show decide ((4 : Int) = 3) = false from rfl, Bool.and_false, Bool.false_eq_true, ite_false, decide_true, ite_true]
  · exact bk_foldl_inv (f := AlienNative.os_vlt_sm_unlock_next_state) (P := fun x => x.toInt = 0 \/ x.toInt = 1 \/ x.toInt = 2) (fun x _ hx => by
      unfold AlienNative.os_vlt_sm_unlock_next_state; rcases hx with h0 | h1 | h2
      · simp only [aFx61Eq, h0, bk_l0, bk_l1, bk_l2, bk_l3, bk_l4, show decide ((0 : Int) = 1) = false from rfl,
          show decide ((0 : Int) = 2) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, bk_ofInt_ite]
        split; exact Or.inr (Or.inl rfl); split <;> exact Or.inl rfl
      · simp only [aFx61Eq, h1, bk_l0, bk_l1, bk_l2, bk_l3, bk_l4, show decide ((1 : Int) = 0) = false from rfl,
          show decide ((1 : Int) = 2) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, bk_ofInt_ite]
        split; exact Or.inr (Or.inr rfl); split; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · simp only [aFx61Eq, h2, bk_l0, bk_l1, bk_l2, bk_l3, bk_l4, show decide ((2 : Int) = 0) = false from rfl,
          show decide ((2 : Int) = 1) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, bk_ofInt_ite]
        split; exact Or.inl rfl; split; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) evs st hst
  · refine ⟨AlienNative.os_vlt_sm_unlock_install_allow_aval_bridge st br le dg hst hbr hle hdg, ?_⟩
    unfold AlienNative.os_vlt_sm_unlock_install_allow; rw [bk_ofInt_ite, bk_l1, bk_l0, bk_ite_eq_iff _ (by omega)]
    simp only [aFx61Eq, bk_l1, bk_l2, Bool.and_eq_true, decide_eq_true_eq]

/-- BK11: AlienKey Vault store backend fail-closed state machine (both `AlienNative` and `AVal`):
    `store_mut_allow` admits strictly `STORE-READY(1)` (blocking `0`/`2`/`3`), `UNCERTAIN(2)`
    recovers ONLY via event `4`, and `CORRUPT(3)` is strictly absorbing across all traces. -/
theorem BK11_vault_store_mut_allow_and_corrupt_absorbing_trace [AValModel] :
    (∀ st : Int64, alienInFix61I64 st ->
      os_vlt_sm_store_mut_allow (aOfI64 st) = aOfI64 (AlienNative.os_vlt_sm_store_mut_allow st) /\
      ((AlienNative.os_vlt_sm_store_mut_allow st).toInt = 1 <-> st.toInt = 1) /\
      ((st.toInt = 0 \/ st.toInt = 2 \/ st.toInt = 3) -> (AlienNative.os_vlt_sm_store_mut_allow st).toInt = 0)) /\
    (∀ st ev : Int64, alienInFix61I64 st -> alienInFix61I64 ev ->
      os_vlt_sm_store_next_status (aOfI64 st) (aOfI64 ev) = aOfI64 (AlienNative.os_vlt_sm_store_next_status st ev) /\
      (st.toInt = 2 -> (AlienNative.os_vlt_sm_store_next_status st ev).toInt = 1 -> ev.toInt = 4)) /\
    (∀ (evs : List Int64) (st : Int64), st.toInt = 3 ->
      (bkStoreSmTrace evs st).toInt = 3 /\ (AlienNative.os_vlt_sm_store_mut_allow (bkStoreSmTrace evs st)).toInt = 0) := by
  refine ⟨fun st hst => ?_, fun st ev hst hev => ?_, fun evs st h3 => ?_⟩
  · refine ⟨AlienNative.os_vlt_sm_store_mut_allow_aval_bridge st hst, ?_, ?_⟩
    · unfold AlienNative.os_vlt_sm_store_mut_allow; rw [bk_ofInt_ite, bk_l1, bk_l0, bk_ite_eq_iff _ (by omega)]; simp only [aFx61Eq, bk_l1, decide_eq_true_eq]
    · intro hb; unfold AlienNative.os_vlt_sm_store_mut_allow; rcases hb with h | h | h <;> simp only [aFx61Eq, h, bk_l1] <;> decide
  · refine ⟨AlienNative.os_vlt_sm_store_next_status_aval_bridge st ev hst hev, fun h2 h1 => ?_⟩
    unfold AlienNative.os_vlt_sm_store_next_status at h1
    simp only [aFx61Eq, h2, bk_l0, bk_l1, bk_l2, bk_l3, bk_l4, bk_l5, show decide ((2 : Int) = 0) = false from rfl,
      show decide ((2 : Int) = 1) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, decide_true, Bool.true_and] at h1
    by_cases he4 : ev.toInt = 4
    · exact he4
    · simp only [he4, decide_false, Bool.false_eq_true, ite_false, bk_ofInt_ite, bk_l3, bk_l2] at h1; split at h1 <;> omega
  · have ht : (bkStoreSmTrace evs st).toInt = 3 := bk_foldl_inv (P := fun x => x.toInt = 3) (fun x _ hx => by
      unfold AlienNative.os_vlt_sm_store_next_status
      simp only [aFx61Eq, hx, bk_l0, bk_l1, bk_l2, bk_l3, bk_l4, bk_l5, show decide ((3 : Int) = 0) = false from rfl,
        show decide ((3 : Int) = 1) = false from rfl, show decide ((3 : Int) = 2) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, bk_ofInt_ite]; split <;> rfl) evs st h3
    exact ⟨ht, by unfold AlienNative.os_vlt_sm_store_mut_allow; simp only [aFx61Eq, ht, bk_l1]; decide⟩

/-- BK12: AlienKey Vault Passkey monotonic `sign_count` (both `AlienNative` and `AVal`):
    advances `sc + 1` on `[0, 2^32 - 2]`, saturates fail-closed to `-1` at or above `2^32 - 1`
    (or `< 0`), and `-1` is an absorbing failure sentinel. -/
theorem BK12_vault_passkey_sign_count_monotonic_and_ceiling_fail_closed [AValModel]
    (sc : Int64) (hsc : alienInFix61I64 sc) :
    os_vlt_sm_passkey_next_sc (aOfI64 sc) = aOfI64 (AlienNative.os_vlt_sm_passkey_next_sc sc) /\
    ((0 <= sc.toInt -> sc.toInt < 4294967295 -> (AlienNative.os_vlt_sm_passkey_next_sc sc).toInt = sc.toInt + 1 /\ (AlienNative.os_vlt_sm_passkey_next_sc sc).toInt > sc.toInt) /\
     ((sc.toInt < 0 \/ sc.toInt >= 4294967295) -> (AlienNative.os_vlt_sm_passkey_next_sc sc).toInt = -1) /\
     (sc.toInt = -1 -> (AlienNative.os_vlt_sm_passkey_next_sc sc).toInt = -1)) := by
  refine ⟨AlienNative.os_vlt_sm_passkey_next_sc_aval_bridge sc hsc, ?_, ?_, ?_⟩
  · intro hlo hhi
    have hc : (aFx61Ge sc (Int64.ofInt 0) && aFx61Lt sc (Int64.ofInt 4294967295)) = true := by simp only [aFx61Ge, aFx61Lt, bk_l0, bk_lu32, Bool.and_eq_true, decide_eq_true_eq]; omega
    have hrt : (Int64.ofInt (sc.toInt + 1)).toInt = sc.toInt + 1 := bk_i64 (by alien_bounds) (by alien_bounds)
    unfold AlienNative.os_vlt_sm_passkey_next_sc; simp only [hc, ite_true, bk_add1 hsc (by alien_bounds), hrt]; exact ⟨trivial, by omega⟩
  · intro hout
    have hc : (aFx61Ge sc (Int64.ofInt 0) && aFx61Lt sc (Int64.ofInt 4294967295)) = false := by simp only [aFx61Ge, aFx61Lt, bk_l0, bk_lu32, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    unfold AlienNative.os_vlt_sm_passkey_next_sc; simp only [hc, Bool.false_eq_true, ite_false, bk_lm1]
  · intro hm1
    have hc : (aFx61Ge sc (Int64.ofInt 0) && aFx61Lt sc (Int64.ofInt 4294967295)) = false := by simp only [aFx61Ge, aFx61Lt, hm1, bk_l0, bk_lu32]; decide
    unfold AlienNative.os_vlt_sm_passkey_next_sc; simp only [hc, Bool.false_eq_true, ite_false, bk_lm1]

/-- BK13: AlienKey Vault lock-fence epoch advancement and `TERMINAL(4)` sticky saturation
    (both `AlienNative` and `AVal`): strictly advances below `2^52 - 1`, saturates at `2^52 - 1`,
    enters `TERMINAL(4)` at ceiling, and stays permanently `TERMINAL(4)` across all steps. -/
theorem BK13_vault_lock_fence_epoch_and_terminal_saturation_trace [AValModel] :
    (∀ st ep : Int64, alienInFix61I64 st -> alienInFix61I64 ep ->
      os_vlt_sm_lock_next_state (aOfI64 st) (aOfI64 ep) = aOfI64 (AlienNative.os_vlt_sm_lock_next_state st ep) /\
      os_vlt_sm_lock_next_ep (aOfI64 ep) = aOfI64 (AlienNative.os_vlt_sm_lock_next_ep ep) /\
      (1 <= ep.toInt -> ep.toInt < 4503599627370495 -> (AlienNative.os_vlt_sm_lock_next_ep ep).toInt = ep.toInt + 1 /\ (AlienNative.os_vlt_sm_lock_next_ep ep).toInt > ep.toInt) /\
      ((ep.toInt < 1 \/ ep.toInt >= 4503599627370495) -> (AlienNative.os_vlt_sm_lock_next_ep ep).toInt = 4503599627370495) /\
      ((AlienNative.os_vlt_sm_lock_next_state st ep).toInt = 4 <-> (st.toInt = 4 \/ ep.toInt >= 4503599627370495))) /\
    (∀ (steps : Nat) (st ep : Int64),
      (st.toInt = 4 -> (bkLockTrace steps (st, ep)).1.toInt = 4) /\
      (ep.toInt = 4503599627370495 -> (bkLockTrace (steps + 1) (st, ep)).1.toInt = 4 /\ (bkLockTrace (steps + 1) (st, ep)).2.toInt = 4503599627370495)) := by
  have heps : ∀ (n : Nat) (st ep : Int64), ep.toInt = 4503599627370495 -> (bkLockTrace n (st, ep)).2.toInt = 4503599627370495 := by
    intro n; induction n with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro st ep h; have hc := ih st ep h; change (AlienNative.os_vlt_sm_lock_next_ep (bkLockTrace k (st, ep)).2).toInt = 4503599627370495
      have hf : (aFx61Ge (bkLockTrace k (st, ep)).2 (Int64.ofInt 1) && aFx61Lt (bkLockTrace k (st, ep)).2 (Int64.ofInt 4503599627370495)) = false := by
        simp only [aFx61Ge, aFx61Lt, hc, bk_l1, bk_l52]; decide
      unfold AlienNative.os_vlt_sm_lock_next_ep; simp only [hf, Bool.false_eq_true, ite_false, bk_l52]
  refine ⟨fun st ep hst hep => ?_, fun steps st ep => ⟨?_, fun hep => ?_⟩⟩
  · refine ⟨AlienNative.os_vlt_sm_lock_next_state_aval_bridge st ep hst hep, AlienNative.os_vlt_sm_lock_next_ep_aval_bridge ep hep, ?_, ?_, ?_⟩
    · intro hlo hhi
      have hc : (aFx61Ge ep (Int64.ofInt 1) && aFx61Lt ep (Int64.ofInt 4503599627370495)) = true := by simp only [aFx61Ge, aFx61Lt, bk_l1, bk_l52, Bool.and_eq_true, decide_eq_true_eq]; omega
      have hrt : (Int64.ofInt (ep.toInt + 1)).toInt = ep.toInt + 1 := bk_i64 (by alien_bounds) (by alien_bounds)
      unfold AlienNative.os_vlt_sm_lock_next_ep; simp only [hc, ite_true, bk_add1 hep (by alien_bounds), hrt]; exact ⟨trivial, by omega⟩
    · intro hout
      have hc : (aFx61Ge ep (Int64.ofInt 1) && aFx61Lt ep (Int64.ofInt 4503599627370495)) = false := by simp only [aFx61Ge, aFx61Lt, bk_l1, bk_l52, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      unfold AlienNative.os_vlt_sm_lock_next_ep; simp only [hc, Bool.false_eq_true, ite_false, bk_l52]
    · unfold AlienNative.os_vlt_sm_lock_next_state; rw [bk_ofInt_ite, bk_l4, bk_l3, bk_ite_eq_iff _ (by omega)]
      simp only [aFx61Eq, aFx61Ge, bk_l4, bk_l52, Bool.or_eq_true, decide_eq_true_eq]
  · induction steps with
    | zero => exact id
    | succ k ih =>
      intro h; have hc := ih h; change (AlienNative.os_vlt_sm_lock_next_state (bkLockTrace k (st, ep)).1 (bkLockTrace k (st, ep)).2).toInt = 4
      unfold AlienNative.os_vlt_sm_lock_next_state; simp only [aFx61Eq, hc, bk_l4, decide_true, Bool.true_or, ite_true]
  · have he1 := heps steps st ep hep; refine ⟨?_, heps (steps + 1) st ep hep⟩
    change (AlienNative.os_vlt_sm_lock_next_state (bkLockTrace steps (st, ep)).1 (bkLockTrace steps (st, ep)).2).toInt = 4
    have hge : aFx61Ge (bkLockTrace steps (st, ep)).2 (Int64.ofInt 4503599627370495) = true := by simp only [aFx61Ge, he1, bk_l52]; decide
    unfold AlienNative.os_vlt_sm_lock_next_state; simp only [hge, Bool.or_true, ite_true, bk_l4]

/-! ## Section 5: Joint Fail-Closed Invariant Bundle & Non-Vacuity Witnesses (BK14-BK15) -/

/-- BK14: Joint fail-closed security bundle across extracted Keystore, Boot Commit, and AlienKey Vault
    primitives (each conjunct is proved directly over its extracted subsystem function; cross-subsystem
    caller wiring lives outside this extracted slice):
    1. Uncommitted `evidence_unknown` forces `ks_classify_outcome` to `BOOT-ERR-INDET(2) != boot_ok(0)`.
    2. Saturated `StoreStatusWord` stays permanently fixed under every `bkStoreTrace` sequence.
    3. Unverified formatter milestones rewind `bpk_format_next_step` to step `0` (fresh store create).
    4. Per-call `bok != 1` denies `os_vlt_sm_receipt_consume_allow`; and across any Vault trace,
       burned receipts (`used = 1`), terminal publications (`state = 2`), corrupt stores
       (`status = 3`), and saturated lock fences (`ep = 2^52 - 1`) stay permanently closed. -/
theorem BK14_boot_keystore_vault_fail_closed_invariants [AValModel]
    (p c : AlienNative.Outcomeflags) (fp : Bool) (ops : List Bool) (cseq : Int64) (ac : List (Int64 × Int64)) (hcseq : alienInFix61I64 cseq)
    (te pe ps : Int64) (hte : alienInFix61I64 te) (hpe : alienInFix61I64 pe) (hps : alienInFix61I64 ps)
    (revs : List Int64) (pevs : List (Int64 × Int64)) (sevs : List Int64) (steps : Nat) (used unl bok rok eok cu r17 : Int64) :
    (c.evidence_unknown = true ->
      ks_classify_outcome (ks_combine_flags (AlienNative.aOf_Outcomeflags p) (AlienNative.aOf_Outcomeflags c) (aOfBool false)) (aOfBool fp) = AVal.int 2) /\
    (let sat := AlienNative.aOf_Storestatusword ⟨AlienNative.bpk_store_ver_max, false, AlienNative.bpk_mount_gen_max, cseq, ac⟩
     bkStoreTrace ops sat = sat) /\
    (bpk_format_next_step (aOfI64 te) (aOfI64 pe) (aOfI64 ps) (aOfBool false) = AVal.int 0) /\
    ((bok.toInt != 1 -> (AlienNative.os_vlt_sm_receipt_consume_allow used unl bok rok eok).toInt = 0) /\
     (AlienNative.os_vlt_sm_receipt_consume_allow (bkReceiptTrace revs (Int64.ofInt 1)) unl bok rok eok).toInt = 0 /\
     (AlienNative.os_vlt_sm_pub_allow (bkPubTrace pevs (Int64.ofInt 2)) cu r17).toInt = 0 /\
     (AlienNative.os_vlt_sm_store_mut_allow (bkStoreSmTrace sevs (Int64.ofInt 3))).toInt = 0 /\
     (bkLockTrace (steps + 1) (Int64.ofInt 3, Int64.ofInt 4503599627370495)).1.toInt = 4) := by
  refine ⟨fun hceu => (BK3_ks_combine_flags_monotonic_and_fail_closed p c false fp).2.2.2.2.2.2 rfl (Or.inr hceu),
    BK5_store_invalidate_and_terminal_saturation_trace.2.1 ops cseq ac hcseq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h6 := BK6_bpk_format_next_step_rewind_and_aval_bridge te pe ps false hte hpe hps
    rw [h6.1, aOfI64, h6.2.2.1 (Or.inr (Or.inr (Or.inr rfl)))]
  · intro hbok
    have hne : bok.toInt ≠ 1 := by simp only [bne_iff_ne, ne_eq] at hbok; exact hbok
    unfold AlienNative.os_vlt_sm_receipt_consume_allow
    simp only [aFx61Eq, bk_l1, hne, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, bk_l0]
  · exact (BK7_vault_receipt_consume_allow_and_burn_latch_trace.2.2 revs (Int64.ofInt 1) unl bok rok eok bk_l1).2
  · exact ((BK8_vault_pub_allow_and_terminal_state_trace.2 pevs (Int64.ofInt 2) cu r17).1 bk_l2).2
  · exact (BK11_vault_store_mut_allow_and_corrupt_absorbing_trace.2.2 sevs (Int64.ofInt 3) bk_l3).2
  · exact ((BK13_vault_lock_fence_epoch_and_terminal_saturation_trace.2 steps (Int64.ofInt 3) (Int64.ofInt 4503599627370495)).2 bk_l52).1

/-- BK15: Constructive kernel-verified witnesses exercising live valid and fail-closed paths
    across `keystore`, `boot_commit`, and `vault_sm` (non-vacuity certificate). -/
theorem BK15_constructive_non_vacuity_witnesses [AValModel] :
    (ks_empty_flags = AlienNative.aOf_Outcomeflags ⟨false, false, false, false, false, false⟩) /\
    (ks_classify_outcome ks_empty_flags (aOfBool false) = AVal.int 1) /\
    (bpk_format_next_step (AVal.int 7) (AVal.int 7) (AVal.int 2) (aOfBool true) = AVal.int 2) /\
    (bpk_format_next_step (AVal.int 7) (AVal.int 6) (AVal.int 2) (aOfBool true) = AVal.int 0) /\
    (slot_occupied_p 4 (aOfList (aOfPair aOfI64 aOfI64) [(Int64.ofInt 1, Int64.ofInt 5)]) (AVal.int 5) = aTrue) /\
    (slot_occupied_p 4 (aOfList (aOfPair aOfI64 aOfI64) [(Int64.ofInt 1, Int64.ofInt 5)]) (AVal.int 6) = AVal.nil) /\
    ((AlienNative.os_vlt_sm_receipt_consume_allow (Int64.ofInt 0) (Int64.ofInt 1) (Int64.ofInt 1) (Int64.ofInt 1) (Int64.ofInt 1)).toInt = 1) /\
    ((AlienNative.os_vlt_sm_pub_next_state (Int64.ofInt 1) (Int64.ofInt 1) (Int64.ofInt 1)).toInt = 2) /\
    ((AlienNative.os_vlt_sm_lease_debit_used (Int64.ofInt 1) (Int64.ofInt 0) (Int64.ofInt 7) (Int64.ofInt 8)).toInt = 8) /\
    ((AlienNative.os_vlt_sm_unlock_next_state (AlienNative.os_vlt_sm_unlock_next_state (Int64.ofInt 0) (Int64.ofInt 1)) (Int64.ofInt 2)).toInt = 2) /\
    ((AlienNative.os_vlt_sm_store_next_status (Int64.ofInt 2) (Int64.ofInt 4)).toInt = 1) /\
    ((AlienNative.os_vlt_sm_passkey_next_sc (Int64.ofInt 4294967295)).toInt = -1) /\
    ((AlienNative.os_vlt_sm_lock_next_state (Int64.ofInt 3) (Int64.ofInt 4503599627370495)).toInt = 4) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end OsBootKeystoreTypedProofs

#print axioms OsBootKeystoreTypedProofs.BK1_extracted_keystore_and_boot_constants_exact
#print axioms OsBootKeystoreTypedProofs.BK2_ks_classify_outcome_total_precedence_and_aval_bridge
#print axioms OsBootKeystoreTypedProofs.BK3_ks_combine_flags_monotonic_and_fail_closed
#print axioms OsBootKeystoreTypedProofs.BK4_store_status_init_and_publish_mount_saturation
#print axioms OsBootKeystoreTypedProofs.BK5_store_invalidate_and_terminal_saturation_trace
#print axioms OsBootKeystoreTypedProofs.BK6_bpk_format_next_step_rewind_and_aval_bridge
#print axioms OsBootKeystoreTypedProofs.BK7_vault_receipt_consume_allow_and_burn_latch_trace
#print axioms OsBootKeystoreTypedProofs.BK8_vault_pub_allow_and_terminal_state_trace
#print axioms OsBootKeystoreTypedProofs.BK9_vault_lease_debit_quota_bounded_trace
#print axioms OsBootKeystoreTypedProofs.BK10_vault_unlock_fence_transitions_and_install_gate
#print axioms OsBootKeystoreTypedProofs.BK11_vault_store_mut_allow_and_corrupt_absorbing_trace
#print axioms OsBootKeystoreTypedProofs.BK12_vault_passkey_sign_count_monotonic_and_ceiling_fail_closed
#print axioms OsBootKeystoreTypedProofs.BK13_vault_lock_fence_epoch_and_terminal_saturation_trace
#print axioms OsBootKeystoreTypedProofs.BK14_boot_keystore_vault_fail_closed_invariants
#print axioms OsBootKeystoreTypedProofs.BK15_constructive_non_vacuity_witnesses
