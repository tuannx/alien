-- @alien-proof: extracted
/-
  OsUiProtoSmSafety: universal Lean 4 safety, non-interference, deadlock-freedom, and
  multi-step inductive trace theorems for the AlienOS Desktop Shell Section 3.3
  (UI transfer, custody & seqlock) and Section 4.2 / 7.7 (full-stack 7-lock DAG,
  STABLE/UPDATING version words & P8 receipt-burn) state machines.
  Proved directly over the mechanically extracted kernel OsUiProtoSmExtracted (generated from
  lib/os/ui_proto_sm.aln by build/alien-lean).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsUiProtoSmExtracted

open AlienPrelude
open OsUiProtoSmExtracted

namespace OsUiProtoSmSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- 61-bit signed fixnum range matching Alien runtime tagged fixnums.
def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

def PSM_MAX_ID : Int := 4503599627370495

private theorem aFxWrap_of_inFix61 {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  by_cases hge : 0 <= n
  . have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]
    split <;> omega
  . have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 =
          n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [<- h1]
      exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]
    split <;> omega

private theorem aFxAddInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a + b)) :
    aFxAddInt a b = a + b := by
  unfold aFxAddInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem aFxMulInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a * b)) :
    aFxMulInt a b = a * b := by
  unfold aFxMulInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem aFxDivInt_two_of_range {n : Int}
    (hlo : 0 <= n) (hhi : n <= 4503599627370495) :
    aFxDivInt n 2 = n / 2 /\ 0 <= n / 2 /\ n / 2 <= 2251799813685247 := by
  have hn : inFix61 n := by unfold inFix61; omega
  have hf_eq : Int.fdiv n 2 = n / 2 := Int.fdiv_eq_ediv_of_nonneg n (by omega)
  have hf_in : inFix61 (n / 2) := by unfold inFix61; omega
  have hdiv : aFxDivInt n 2 = n / 2 := by
    unfold aFxDivInt
    rw [aFxWrap_of_inFix61 hn]
    have h2 : aFxWrap 2 = 2 := rfl
    rw [h2]
    dsimp only
    rw [hf_eq]
    have hne : ((2 : Int) == 0) = false := rfl
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    exact aFxWrap_of_inFix61 hf_in
  exact And.intro hdiv (And.intro (by omega) (by omega))

private theorem two_mul_div_two_eq {n : Int}
    (hlo : 0 <= n) (hhi : n <= 4503599627370495) :
    aFxWrap (aFxMulInt 2 (aFxDivInt n 2)) = 2 * (n / 2) := by
  have hd := aFxDivInt_two_of_range hlo hhi
  rw [hd.1]
  have h2 : inFix61 2 := by unfold inFix61; omega
  have hq : inFix61 (n / 2) := by unfold inFix61; omega
  have hm : inFix61 (2 * (n / 2)) := by unfold inFix61; omega
  rw [aFxMulInt_of_inFix61 h2 hq hm, aFxWrap_of_inFix61 hm]

private theorem dite_10_eq_1 {p : Prop} [Decidable p] :
    (if _ : p then (1 : Int) else 0) = 1 <-> p := by
  by_cases h : p
  . rw [dite_eq_left h]; exact Iff.intro (fun _ => h) (fun _ => rfl)
  . rw [dite_eq_right h]; exact Iff.intro (fun hc => absurd hc (by omega)) (fun hp => absurd hp h)

private theorem dite_10_eq_0 {p : Prop} [Decidable p] :
    (if _ : p then (1 : Int) else 0) = 0 <-> Not p := by
  by_cases h : p
  . rw [dite_eq_left h]; exact Iff.intro (fun hc => absurd hc (by omega)) (fun hn => absurd h hn)
  . rw [dite_eq_right h]; exact Iff.intro (fun _ => h) (fun _ => rfl)

private theorem dite_bool_true_iff {p : Prop} [Decidable p] {b : Bool} :
    (if _ : p then b else false) = true <-> (p /\ b = true) := by
  by_cases h : p
  . rw [dite_eq_left h]; exact Iff.intro (fun hb => And.intro h hb) (fun hp => hp.2)
  . rw [dite_eq_right h]; exact Iff.intro (fun hf => Bool.noConfusion hf) (fun hp => absurd hp.1 h)

private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w4 : aFxWrap 4 = 4 := rfl
private theorem w5 : aFxWrap 5 = 5 := rfl
private theorem w6 : aFxWrap 6 = 6 := rfl
private theorem w7 : aFxWrap 7 = 7 := rfl
private theorem w8 : aFxWrap 8 = 8 := rfl
private theorem w16 : aFxWrap 16 = 16 := rfl
private theorem w64 : aFxWrap 64 = 64 := rfl
private theorem w16384 : aFxWrap 16384 = 16384 := rfl
private theorem w65536 : aFxWrap 65536 = 65536 := rfl
private theorem wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl

-- ===========================================================================
-- Section A: Family 1a - UI Transfer, Custody & Outbound Non-Interference (15)
-- ===========================================================================

theorem xfer_resv_cap_formula (ms : Int) (h : inFix61 ms) :
    ((0 <= ms /\ ms <= 64) ->
      os_ui_proto_sm_os_ui_psm_xfer_resv_cap_typed ms =
        2 * (if ms > 1 then ms else 1) + 2) /\
    ((ms < 0 \/ ms > 64) ->
      os_ui_proto_sm_os_ui_psm_xfer_resv_cap_typed ms = 0) := by
  unfold os_ui_proto_sm_os_ui_psm_xfer_resv_cap_typed
  rw [aFxWrap_of_inFix61 h, w0, w1, w64]
  constructor
  . intro hrg
    have hcond : (decide (ms >= 0) && decide (ms <= 64)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_left hcond]
    by_cases hgt : ms > 1
    . rw [dite_eq_left hgt, ite_eq_left hgt]
      rw [aFxMulInt_of_inFix61 (by unfold inFix61; omega) h (by unfold inFix61; omega)]
      rw [aFxAddInt_of_inFix61 (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
    . rw [dite_eq_right hgt, ite_eq_right hgt]
      rfl
  . intro hout
    have hcond : Not ((decide (ms >= 0) && decide (ms <= 64)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_right hcond]

private theorem resv_cap_inFix61 (ms : Int) (h : inFix61 ms) :
    inFix61 (os_ui_proto_sm_os_ui_psm_xfer_resv_cap_typed ms) := by
  have hf := xfer_resv_cap_formula ms h
  by_cases hrg : 0 <= ms /\ ms <= 64
  . rw [hf.1 hrg]; split <;> unfold inFix61 <;> omega
  . rw [hf.2 (by omega)]; unfold inFix61; omega

theorem xfer_reserve_ok_frame_iff (nbytes max_fb max_s out env_in env_b req_b cred audio_st : Int)
    (h1 : inFix61 nbytes) (h2 : inFix61 max_fb) (h3 : inFix61 max_s)
    (h4 : inFix61 out) (h5 : inFix61 env_in) (h6 : inFix61 env_b)
    (h7 : inFix61 req_b) (h8 : inFix61 cred) (h9 : inFix61 audio_st) :
    os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed 1 nbytes max_fb max_s out env_in env_b req_b cred audio_st = 1 <->
    (0 <= max_s /\ max_s <= 64 /\
     0 <= out /\ out < 2 * (if max_s > 1 then max_s else 1) + 2 /\
     0 <= env_in /\ env_in < 16 /\
     0 <= env_b /\ env_b <= 65536 /\
     0 <= req_b /\ req_b <= 65536 /\
     env_b + req_b <= 65536 /\
     1 <= max_fb /\ max_fb <= PSM_MAX_ID /\
     1 <= nbytes /\ nbytes <= max_fb /\
     cred = 1) := by
  have hcap_in := resv_cap_inFix61 max_s h3
  have hcap_eq := (xfer_resv_cap_formula max_s h3).1
  unfold os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed PSM_MAX_ID
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 hcap_in,
      w0, w1, w16, w64, w65536, wmax]
  rw [dite_10_eq_1]
  simp only [dite_bool_true_iff]
  constructor
  . intro hc
    let And.intro hms0 (And.intro hms64 (And.intro hout0 (And.intro houtc (And.intro hei0 (And.intro hei16 (And.intro heb0 (And.intro heb65 (And.intro hrb0 (And.intro hrb65 (And.intro hsum (hf))))))))))) := hc
    rw [dite_true] at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    have hadd : aFxWrap (aFxAddInt env_b req_b) = env_b + req_b := by
      rw [aFxAddInt_of_inFix61 h6 h7 (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
    rw [hadd] at hsum
    rw [hcap_eq (And.intro (hms0) (hms64))] at houtc
    omega
  . intro hpre
    have hadd : aFxWrap (aFxAddInt env_b req_b) = env_b + req_b := by
      rw [aFxAddInt_of_inFix61 h6 h7 (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
    rw [hadd, hcap_eq (And.intro (hpre.1) (hpre.2.1)), dite_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem xfer_reserve_ok_audio_iff (nbytes max_fb max_s out env_in env_b req_b cred audio_st : Int)
    (h1 : inFix61 nbytes) (h2 : inFix61 max_fb) (h3 : inFix61 max_s)
    (h4 : inFix61 out) (h5 : inFix61 env_in) (h6 : inFix61 env_b)
    (h7 : inFix61 req_b) (h8 : inFix61 cred) (h9 : inFix61 audio_st) :
    os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed 2 nbytes max_fb max_s out env_in env_b req_b cred audio_st = 1 <->
    (0 <= max_s /\ max_s <= 64 /\
     0 <= out /\ out < 2 * (if max_s > 1 then max_s else 1) + 2 /\
     0 <= env_in /\ env_in < 16 /\
     0 <= env_b /\ env_b <= 65536 /\
     0 <= req_b /\ req_b <= 65536 /\
     env_b + req_b <= 65536 /\
     1 <= nbytes /\ nbytes <= 16384 /\
     0 <= audio_st /\ audio_st <= 65536 /\
     audio_st + nbytes <= 65536) := by
  have hcap_in := resv_cap_inFix61 max_s h3
  have hcap_eq := (xfer_resv_cap_formula max_s h3).1
  unfold os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
      aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7,
      aFxWrap_of_inFix61 h9, aFxWrap_of_inFix61 hcap_in,
      w0, w1, w2, w16, w64, w16384, w65536]
  rw [dite_10_eq_1]
  have h2ne1 : Not ((2 : Int) = 1) := by omega
  simp only [dite_bool_true_iff]
  constructor
  . intro hc
    let And.intro hms0 (And.intro hms64 (And.intro hout0 (And.intro houtc (And.intro hei0 (And.intro hei16 (And.intro heb0 (And.intro heb65 (And.intro hrb0 (And.intro hrb65 (And.intro hsum (ha))))))))))) := hc
    rw [dite_eq_right h2ne1, dite_true] at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    have hadd1 : aFxWrap (aFxAddInt env_b req_b) = env_b + req_b := by
      rw [aFxAddInt_of_inFix61 h6 h7 (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
    rw [hadd1] at hsum
    rw [hcap_eq (And.intro (hms0) (hms64))] at houtc
    have hadd2 : aFxWrap (aFxAddInt audio_st nbytes) = audio_st + nbytes := by
      rw [aFxAddInt_of_inFix61 h9 h1 (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
    rw [hadd2] at ha
    omega
  . intro hpre
    have hadd1 : aFxWrap (aFxAddInt env_b req_b) = env_b + req_b := by
      rw [aFxAddInt_of_inFix61 h6 h7 (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
    have hadd2 : aFxWrap (aFxAddInt audio_st nbytes) = audio_st + nbytes := by
      rw [aFxAddInt_of_inFix61 h9 h1 (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
    rw [hadd1, hadd2, hcap_eq (And.intro (hpre.1) (hpre.2.1)), dite_eq_right h2ne1, dite_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem xfer_reserve_rejects_bad_purpose_or_quota
    (purpose nbytes max_fb max_s out env_in env_b req_b cred audio_st : Int)
    (hp : inFix61 purpose) (h1 : inFix61 nbytes) (h2 : inFix61 max_fb) (h3 : inFix61 max_s)
    (h4 : inFix61 out) (h5 : inFix61 env_in) (h6 : inFix61 env_b)
    (h7 : inFix61 req_b) (h8 : inFix61 cred) (h9 : inFix61 audio_st)
    (hbad : (Ne purpose 1 /\ Ne purpose 2) \/
            (0 <= max_s /\ max_s <= 64 /\ out >= 2 * (if max_s > 1 then max_s else 1) + 2) \/
            env_in >= 16 \/
            (0 <= env_b /\ env_b <= 65536 /\ 0 <= req_b /\ req_b <= 65536 /\ env_b + req_b > 65536)) :
    os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed purpose nbytes max_fb max_s out env_in env_b req_b cred audio_st = 0 := by
  by_cases hp1 : purpose = 1
  . subst hp1
    have hiff := xfer_reserve_ok_frame_iff nbytes max_fb max_s out env_in env_b req_b cred audio_st h1 h2 h3 h4 h5 h6 h7 h8 h9
    unfold os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed at hiff |-
    rw [dite_10_eq_0]; intro ht
    have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
    rcases hbad with hne | hq | hei | heb <;> omega
  . by_cases hp2 : purpose = 2
    . subst hp2
      have hiff := xfer_reserve_ok_audio_iff nbytes max_fb max_s out env_in env_b req_b cred audio_st h1 h2 h3 h4 h5 h6 h7 h8 h9
      unfold os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed at hiff |-
      rw [dite_10_eq_0]; intro ht
      have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
      rcases hbad with hne | hq | hei | heb <;> omega
    . unfold os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed
      rw [aFxWrap_of_inFix61 hp, w1, w2, dite_10_eq_0]
      simp only [dite_bool_true_iff, dite_eq_right hp1, dite_eq_right hp2]
      intro hc
      let And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (hf))))))))))) := hc
      exact Bool.noConfusion hf

theorem xfer_reserve_audio_rejects_oversize_or_staging_overflow
    (nbytes max_fb max_s out env_in env_b req_b cred audio_st : Int)
    (h1 : inFix61 nbytes) (h2 : inFix61 max_fb) (h3 : inFix61 max_s)
    (h4 : inFix61 out) (h5 : inFix61 env_in) (h6 : inFix61 env_b)
    (h7 : inFix61 req_b) (h8 : inFix61 cred) (h9 : inFix61 audio_st)
    (hbad : nbytes <= 0 \/ nbytes > 16384 \/ audio_st + nbytes > 65536) :
    os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed 2 nbytes max_fb max_s out env_in env_b req_b cred audio_st = 0 := by
  have hiff := xfer_reserve_ok_audio_iff nbytes max_fb max_s out env_in env_b req_b cred audio_st h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed at hiff |-
  rw [dite_10_eq_0]; intro ht
  have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
  omega

theorem xfer_reserve_frame_requires_surface_credit
    (nbytes max_fb max_s out env_in env_b req_b cred audio_st : Int)
    (h1 : inFix61 nbytes) (h2 : inFix61 max_fb) (h3 : inFix61 max_s)
    (h4 : inFix61 out) (h5 : inFix61 env_in) (h6 : inFix61 env_b)
    (h7 : inFix61 req_b) (h8 : inFix61 cred) (h9 : inFix61 audio_st)
    (hnc : Ne cred 1) :
    os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed 1 nbytes max_fb max_s out env_in env_b req_b cred audio_st = 0 := by
  have hiff := xfer_reserve_ok_frame_iff nbytes max_fb max_s out env_in env_b req_b cred audio_st h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold os_ui_proto_sm_os_ui_psm_xfer_reserve_ok_typed at hiff |-
  rw [dite_10_eq_0]; intro ht
  have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
  exact absurd hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hnc

theorem xfer_detach_ok_iff (tok exp_len act_len : Int)
    (h1 : inFix61 tok) (h2 : inFix61 exp_len) (h3 : inFix61 act_len) :
    os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed tok exp_len act_len = 1 <->
    (tok = 1 /\ 1 <= exp_len /\ exp_len <= PSM_MAX_ID /\ act_len = exp_len) := by
  unfold os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed PSM_MAX_ID
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w1, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro hc <;> omega

theorem xfer_next_token_detach_iff (e a r : Int)
    (he : inFix61 e) (ha : inFix61 a) (hr : inFix61 r) :
    os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 e a r = 2 <->
    (r = 0 /\ os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a = 1) := by
  have hd_in : inFix61 (os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a) := by
    unfold os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed; split <;> unfold inFix61 <;> omega
  unfold os_ui_proto_sm_os_ui_psm_xfer_next_token_typed
  rw [aFxWrap_of_inFix61 hr, aFxWrap_of_inFix61 hd_in, w0, w1]
  constructor
  . intro h2
    by_cases hr1 : r = 1
    . subst hr1
      have hy : (decide ((1 : Int) = 1) && decide ((1 : Int) = 1)) = true := by decide
      rw [dite_eq_left hy] at h2; omega
    . have hn1 : Not ((decide ((1 : Int) = 1) && decide (r = 1)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [dite_eq_right hn1] at h2
      by_cases hr0 : r = 0
      . rw [dite_eq_left hr0] at h2
        by_cases hd1 : os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a = 1
        . exact And.intro hr0 hd1
        . have hdf : Not (decide (os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a = 1) = true) := by
            simp only [decide_eq_true_eq]; exact hd1
          rw [dite_eq_right hdf] at h2; omega
      . rw [dite_eq_right hr0] at h2
        have hf : Not (false = true) := by decide
        rw [dite_eq_right hf] at h2; omega
  . intro hpre
    have hr0 := hpre.1
    have hd1 := hpre.2
    have hn1 : Not ((decide ((1 : Int) = 1) && decide (r = 1)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_right hn1, dite_eq_left hr0]
    have hdt : decide (os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a = 1) = true := by
      simp only [decide_eq_true_eq]; exact hd1
    rw [dite_eq_left hdt]

theorem xfer_next_token_single_detach (exp_len act_len exp2 act2 : Int)
    (h1 : inFix61 exp_len) (h2 : inFix61 act_len) (h3 : inFix61 exp2) (h4 : inFix61 act2)
    (hok : os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 exp_len act_len = 1) :
    let next_tok := os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 exp_len act_len 0
    next_tok = 2 /\ os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed next_tok exp2 act2 = 0 := by
  dsimp only
  have hnt : os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 exp_len act_len 0 = 2 :=
    (xfer_next_token_detach_iff exp_len act_len 0 h1 h2 (by unfold inFix61; omega)).mpr (And.intro rfl hok)
  rw [hnt]
  refine And.intro rfl ?_
  unfold os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed
  rw [aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, w1, w2, wmax, dite_10_eq_0]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem xfer_next_token_retired_never_detaches (exp1 act1 exp2 act2 : Int)
    (h3 : inFix61 exp2) (h4 : inFix61 act2) :
    let next_tok := os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 exp1 act1 1
    next_tok = 3 /\ os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed next_tok exp2 act2 = 0 := by
  dsimp only
  have hnt : os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 exp1 act1 1 = 3 := by
    unfold os_ui_proto_sm_os_ui_psm_xfer_next_token_typed
    rw [w1]
    have hy : (decide ((1 : Int) = 1) && decide ((1 : Int) = 1)) = true := by decide
    rw [dite_eq_left hy]
  rw [hnt]
  refine And.intro rfl ?_
  unfold os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed
  rw [aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, w1, w3, wmax, dite_10_eq_0]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem xfer_next_state_fail_always_scrubs (st : Int)
    (h1 : st = 1 \/ st = 2 \/ st = 3) :
    os_ui_proto_sm_os_ui_psm_xfer_next_state_typed st 4 = 5 := by
  unfold os_ui_proto_sm_os_ui_psm_xfer_next_state_typed
  rcases h1 with rfl | rfl | rfl <;>
    simp only [w0, w1, w2, w3, w4, w5] <;> decide

theorem xfer_next_state_terminal_absorbing (ev : Int) (h : inFix61 ev) :
    os_ui_proto_sm_os_ui_psm_xfer_next_state_typed 4 ev = 4 /\
    os_ui_proto_sm_os_ui_psm_xfer_next_state_typed 5 ev = 5 := by
  unfold os_ui_proto_sm_os_ui_psm_xfer_next_state_typed
  rw [w0, w1, w2, w3, w4, w5]
  constructor <;> repeat (split <;> try omega)

theorem xfer_next_state_in_range (st ev : Int) :
    0 <= os_ui_proto_sm_os_ui_psm_xfer_next_state_typed st ev /\
    os_ui_proto_sm_os_ui_psm_xfer_next_state_typed st ev <= 5 := by
  unfold os_ui_proto_sm_os_ui_psm_xfer_next_state_typed
  repeat (split <;> try omega)

theorem xfer_outbound_admit_iff (slots bytes nbytes cap pslots pbytes : Int)
    (h1 : inFix61 slots) (h2 : inFix61 bytes) (h3 : inFix61 nbytes) (h4 : inFix61 cap) :
    os_ui_proto_sm_os_ui_psm_xfer_outbound_admit_typed slots bytes nbytes cap pslots pbytes = 1 <->
    (0 <= slots /\ slots < 8 /\
     1 <= cap /\ cap <= PSM_MAX_ID /\
     0 <= bytes /\ bytes <= cap /\
     1 <= nbytes /\ nbytes <= cap /\
     bytes + nbytes <= cap) := by
  unfold os_ui_proto_sm_os_ui_psm_xfer_outbound_admit_typed PSM_MAX_ID
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
      w0, w1, w8, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  . intro hc
    have hadd : aFxWrap (aFxAddInt bytes nbytes) = bytes + nbytes := by
      rw [aFxAddInt_of_inFix61 h2 h3 (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
    rw [hadd] at hc
    omega
  . intro hpre
    have hadd : aFxWrap (aFxAddInt bytes nbytes) = bytes + nbytes := by
      rw [aFxAddInt_of_inFix61 h2 h3 (by unfold inFix61; omega)]
      exact aFxWrap_of_inFix61 (by unfold inFix61; omega)
    rw [hadd]
    omega

theorem xfer_outbound_noninterference (slots bytes nbytes cap ps1 pb1 ps2 pb2 : Int) :
    os_ui_proto_sm_os_ui_psm_xfer_outbound_admit_typed slots bytes nbytes cap ps1 pb1 =
    os_ui_proto_sm_os_ui_psm_xfer_outbound_admit_typed slots bytes nbytes cap ps2 pb2 :=
  rfl

theorem xfer_outbound_rejects_full_slots_or_cap (slots bytes nbytes cap pslots pbytes : Int)
    (h1 : inFix61 slots) (h2 : inFix61 bytes) (h3 : inFix61 nbytes) (h4 : inFix61 cap)
    (hbad : slots >= 8 \/ bytes + nbytes > cap) :
    os_ui_proto_sm_os_ui_psm_xfer_outbound_admit_typed slots bytes nbytes cap pslots pbytes = 0 := by
  have hiff := xfer_outbound_admit_iff slots bytes nbytes cap pslots pbytes h1 h2 h3 h4
  unfold os_ui_proto_sm_os_ui_psm_xfer_outbound_admit_typed at hiff |-
  rw [dite_10_eq_0]; intro ht
  have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
  omega

-- ===========================================================================
-- Section B: Family 1b - Seqlock Bracket & Reader Acceptance (8 theorems)
-- ===========================================================================

theorem seq_is_even_iff (gen : Int) (h : inFix61 gen) :
    os_ui_proto_sm_os_ui_psm_seq_is_even_typed gen = 1 <->
    (0 <= gen /\ gen <= PSM_MAX_ID /\ gen % 2 = 0) := by
  unfold os_ui_proto_sm_os_ui_psm_seq_is_even_typed PSM_MAX_ID
  rw [aFxWrap_of_inFix61 h, w0, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hrg : 0 <= gen /\ gen <= 4503599627370495
  . rw [two_mul_div_two_eq hrg.1 hrg.2]
    constructor <;> intro hc <;> omega
  . constructor <;> intro hc <;> omega

theorem seq_begin_write_even_to_odd (cur : Int)
    (hlo : 0 <= cur) (hhi : cur < PSM_MAX_ID) :
    (cur % 2 = 0 ->
      os_ui_proto_sm_os_ui_psm_seq_begin_write_typed cur = cur + 1 /\
      os_ui_proto_sm_os_ui_psm_seq_is_even_typed (os_ui_proto_sm_os_ui_psm_seq_begin_write_typed cur) = 0) /\
    (cur % 2 = 1 ->
      os_ui_proto_sm_os_ui_psm_seq_begin_write_typed cur = cur) := by
  unfold PSM_MAX_ID at hhi
  have hc_in : inFix61 cur := by unfold inFix61; omega
  have hc1_in : inFix61 (cur + 1) := by unfold inFix61; omega
  have h1_in : inFix61 1 := by unfold inFix61; omega
  have h2d := two_mul_div_two_eq hlo (by omega)
  unfold os_ui_proto_sm_os_ui_psm_seq_begin_write_typed
  rw [aFxWrap_of_inFix61 hc_in, w0, wmax, h2d]
  constructor
  . intro heven
    have hcond : ((decide (cur >= 0) && decide (cur < 4503599627370495)) && decide (cur = 2 * (cur / 2))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_left hcond, aFxAddInt_of_inFix61 hc_in h1_in hc1_in]
    refine And.intro rfl ?_
    have his := seq_is_even_iff (cur + 1) hc1_in
    unfold os_ui_proto_sm_os_ui_psm_seq_is_even_typed at his |-
    rw [dite_10_eq_0]; intro ht
    have hbad := his.mp ((dite_10_eq_1).mpr ht)
    omega
  . intro hodd
    have hcond : Not (((decide (cur >= 0) && decide (cur < 4503599627370495)) && decide (cur = 2 * (cur / 2))) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_right hcond]

theorem seq_end_write_odd_to_even (cur commit : Int)
    (hlo : 0 <= cur) (hhi : cur < PSM_MAX_ID) (hc : commit = 0 \/ commit = 1) :
    (cur % 2 = 1 ->
      os_ui_proto_sm_os_ui_psm_seq_end_write_typed cur commit = cur + 1 /\
      os_ui_proto_sm_os_ui_psm_seq_is_even_typed (os_ui_proto_sm_os_ui_psm_seq_end_write_typed cur commit) = 1) /\
    (cur % 2 = 0 ->
      os_ui_proto_sm_os_ui_psm_seq_end_write_typed cur commit = cur) := by
  unfold PSM_MAX_ID at hhi
  have hc_in : inFix61 cur := by unfold inFix61; omega
  have hc1_in : inFix61 (cur + 1) := by unfold inFix61; omega
  have h1_in : inFix61 1 := by unfold inFix61; omega
  have hcm_in : inFix61 commit := by unfold inFix61; omega
  have h2d := two_mul_div_two_eq hlo (by omega)
  unfold os_ui_proto_sm_os_ui_psm_seq_end_write_typed
  rw [aFxWrap_of_inFix61 hc_in, aFxWrap_of_inFix61 hcm_in, w0, w1, wmax, h2d]
  constructor
  . intro hodd
    have hcond : (((decide (cur >= 0) && decide (cur < 4503599627370495)) && !(decide (cur = 2 * (cur / 2)))) &&
                  (decide (commit = 0) || decide (commit = 1))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    rw [dite_eq_left hcond, aFxAddInt_of_inFix61 hc_in h1_in hc1_in]
    refine And.intro rfl ?_
    exact (seq_is_even_iff (cur + 1) hc1_in).mpr (And.intro (by omega) ((And.intro (by unfold PSM_MAX_ID; omega) (by omega))))
  . intro heven
    have hcond : Not ((((decide (cur >= 0) && decide (cur < 4503599627370495)) && !(decide (cur = 2 * (cur / 2)))) &&
                  (decide (commit = 0) || decide (commit = 1))) = true) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    rw [dite_eq_right hcond]

theorem seq_end_published_iff (cur commit : Int) (h1 : inFix61 cur) (h2 : inFix61 commit) :
    os_ui_proto_sm_os_ui_psm_seq_end_published_typed cur commit = 1 <->
    (0 <= cur /\ cur < PSM_MAX_ID /\ cur % 2 = 1 /\ commit = 1) := by
  unfold os_ui_proto_sm_os_ui_psm_seq_end_published_typed PSM_MAX_ID
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w0, w1, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  by_cases hrg : 0 <= cur /\ cur < 4503599627370495
  . rw [two_mul_div_two_eq hrg.1 (by omega)]
    constructor <;> intro hc <;> omega
  . constructor <;> intro hc <;> omega

theorem seq_write_roundtrip_advances_by_two (cur commit : Int)
    (hlo : 0 <= cur) (hhi : cur + 1 < PSM_MAX_ID) (heven : cur % 2 = 0)
    (hc : commit = 0 \/ commit = 1) :
    os_ui_proto_sm_os_ui_psm_seq_end_write_typed (os_ui_proto_sm_os_ui_psm_seq_begin_write_typed cur) commit = cur + 2 := by
  have hb := (seq_begin_write_even_to_odd cur hlo (by unfold PSM_MAX_ID at hhi |-; omega)).1 heven
  rw [hb.1]
  have he := (seq_end_write_odd_to_even (cur + 1) commit (by omega) hhi hc).1 (by omega)
  rw [he.1]
  omega

private theorem seq_is_even_inFix61 (g : Int) :
    inFix61 (os_ui_proto_sm_os_ui_psm_seq_is_even_typed g) := by
  unfold os_ui_proto_sm_os_ui_psm_seq_is_even_typed
  split <;> unfold inFix61 <;> omega

theorem seq_reader_accept_iff (g1 g2 pub tsid rsid tep rep : Int)
    (h1 : inFix61 g1) (h2 : inFix61 g2) (h3 : inFix61 pub)
    (h4 : inFix61 tsid) (h5 : inFix61 rsid) (h6 : inFix61 tep) (h7 : inFix61 rep) :
    os_ui_proto_sm_os_ui_psm_seq_reader_accept_typed g1 g2 pub tsid rsid tep rep = 1 <->
    (0 <= g1 /\ g1 <= PSM_MAX_ID /\ g1 % 2 = 0 /\ g1 = g2 /\ pub = 1 /\
     1 <= tsid /\ tsid <= PSM_MAX_ID /\ tsid = rsid /\
     1 <= tep /\ tep <= PSM_MAX_ID /\ tep = rep) := by
  have hev_iff := seq_is_even_iff g1 h1
  have hev_in := seq_is_even_inFix61 g1
  unfold os_ui_proto_sm_os_ui_psm_seq_reader_accept_typed PSM_MAX_ID at hev_iff |-
  rw [aFxWrap_of_inFix61 hev_in, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2,
      aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, w1, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  . intro hc
    have hg := hev_iff.mp hc.1.1.1.1.1.1.1.1
    omega
  . intro hpre
    have hg1 := hev_iff.mpr (And.intro (hpre.1) ((And.intro (hpre.2.1) (hpre.2.2.1))))
    omega

theorem seq_reader_rejects_torn_or_odd (g1 g2 pub tsid rsid tep rep : Int)
    (h1 : inFix61 g1) (h2 : inFix61 g2) (h3 : inFix61 pub)
    (h4 : inFix61 tsid) (h5 : inFix61 rsid) (h6 : inFix61 tep) (h7 : inFix61 rep)
    (hbad : Ne g1 g2 \/ g1 % 2 = 1) :
    os_ui_proto_sm_os_ui_psm_seq_reader_accept_typed g1 g2 pub tsid rsid tep rep = 0 := by
  have hiff := seq_reader_accept_iff g1 g2 pub tsid rsid tep rep h1 h2 h3 h4 h5 h6 h7
  unfold os_ui_proto_sm_os_ui_psm_seq_reader_accept_typed at hiff |-
  rw [dite_10_eq_0]; intro ht
  have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
  omega

theorem seq_reader_rejects_unpublished_or_stale_tag (g1 g2 pub tsid rsid tep rep : Int)
    (h1 : inFix61 g1) (h2 : inFix61 g2) (h3 : inFix61 pub)
    (h4 : inFix61 tsid) (h5 : inFix61 rsid) (h6 : inFix61 tep) (h7 : inFix61 rep)
    (hbad : Ne pub 1 \/ Ne tsid rsid \/ Ne tep rep) :
    os_ui_proto_sm_os_ui_psm_seq_reader_accept_typed g1 g2 pub tsid rsid tep rep = 0 := by
  have hiff := seq_reader_accept_iff g1 g2 pub tsid rsid tep rep h1 h2 h3 h4 h5 h6 h7
  unfold os_ui_proto_sm_os_ui_psm_seq_reader_accept_typed at hiff |-
  rw [dite_10_eq_0]; intro ht
  have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
  rcases hbad with h1b | h2b | h3b <;> omega

-- ===========================================================================
-- Section C: Family 2 - 7-Lock DAG, Version Words & P8 receipt-burn (16)
-- ===========================================================================

theorem dag_rank_iff (lid : Int) (h : inFix61 lid) :
    ((1 <= lid /\ lid <= 7) -> os_ui_proto_sm_os_ui_psm_dag_rank_typed lid = lid) /\
    ((lid < 1 \/ lid > 7) -> os_ui_proto_sm_os_ui_psm_dag_rank_typed lid = 0) := by
  unfold os_ui_proto_sm_os_ui_psm_dag_rank_typed
  rw [aFxWrap_of_inFix61 h, w1, w2, w3, w4, w5, w6, w7]
  constructor
  . intro hrg; repeat (split <;> try omega)
  . intro hout; repeat (split <;> try omega)

theorem dag_rank_bounds (lid : Int) :
    0 <= os_ui_proto_sm_os_ui_psm_dag_rank_typed lid /\
    os_ui_proto_sm_os_ui_psm_dag_rank_typed lid <= 7 := by
  unfold os_ui_proto_sm_os_ui_psm_dag_rank_typed
  repeat (split <;> try omega)

theorem dag_acquire_ok_iff (held_rank hal_held next_lock : Int)
    (h1 : inFix61 held_rank) (hhal : inFix61 hal_held) (h2 : inFix61 next_lock) :
    os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed held_rank hal_held next_lock = 1 <->
    (hal_held = 0 /\ 0 <= held_rank /\ held_rank <= 7 /\
     1 <= next_lock /\ next_lock <= 7 /\
     held_rank < next_lock) := by
  have hrb := dag_rank_bounds next_lock
  have hri : inFix61 (os_ui_proto_sm_os_ui_psm_dag_rank_typed next_lock) := by
    unfold inFix61; omega
  have hr := dag_rank_iff next_lock h2
  unfold os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed
  dsimp only
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 hhal, aFxWrap_of_inFix61 hri, w0, w7, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hrg : 1 <= next_lock /\ next_lock <= 7
  . rw [hr.1 hrg]; constructor <;> intro hc <;> omega
  . rw [hr.2 (by omega)]; constructor <;> intro hc <;> omega

theorem dag_acquire_blocks_when_hal_held (held_rank hal_held next_lock : Int)
    (h1 : inFix61 held_rank) (hhal : inFix61 hal_held) (h2 : inFix61 next_lock)
    (hheld : Ne hal_held 0) :
    os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed held_rank hal_held next_lock = 0 := by
  have hrb := dag_rank_bounds next_lock
  have hri : inFix61 (os_ui_proto_sm_os_ui_psm_dag_rank_typed next_lock) := by
    unfold inFix61; omega
  unfold os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed
  dsimp only
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 hhal, aFxWrap_of_inFix61 hri, w0, w7, dite_10_eq_0]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  intro hc
  exact absurd hc.1.1.1.1 hheld

theorem dag_acquire_strict_order (held_rank hal_held next_lock : Int)
    (h1 : inFix61 held_rank) (hhal : inFix61 hal_held) (h2 : inFix61 next_lock)
    (hok : os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed held_rank hal_held next_lock = 1) :
    hal_held = 0 /\
    held_rank < os_ui_proto_sm_os_ui_psm_dag_rank_typed next_lock /\
    os_ui_proto_sm_os_ui_psm_dag_rank_typed next_lock <= 7 := by
  have hpre := (dag_acquire_ok_iff held_rank hal_held next_lock h1 hhal h2).mp hok
  have hr := (dag_rank_iff next_lock h2).1 (And.intro (hpre.2.2.2.1) (hpre.2.2.2.2.1))
  rw [hr]
  omega

theorem dag_permit_is_innermost_leaf (hal_held next_lock : Int)
    (hhal : inFix61 hal_held) (h2 : inFix61 next_lock) :
    os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed 7 hal_held next_lock = 0 := by
  have hiff := dag_acquire_ok_iff 7 hal_held next_lock (by unfold inFix61; omega) hhal h2
  unfold os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed at hiff |-
  dsimp only at hiff |-
  rw [dite_10_eq_0]; intro ht
  have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
  omega

theorem dag_hal_exception_ok_iff (hal_held held_rank next_lock : Int)
    (h1 : inFix61 hal_held) (h2 : inFix61 held_rank) (h3 : inFix61 next_lock) :
    os_ui_proto_sm_os_ui_psm_dag_hal_exception_ok_typed hal_held held_rank next_lock = 1 <->
    (hal_held = 1 /\ held_rank = 0 /\ next_lock = 7) := by
  have hrb := dag_rank_bounds next_lock
  have hri : inFix61 (os_ui_proto_sm_os_ui_psm_dag_rank_typed next_lock) := by
    unfold inFix61; omega
  have hr := dag_rank_iff next_lock h3
  unfold os_ui_proto_sm_os_ui_psm_dag_hal_exception_ok_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 hri, w0, w1, w7, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  by_cases hrg : 1 <= next_lock /\ next_lock <= 7
  . rw [hr.1 hrg]
  . rw [hr.2 (by omega)]; constructor <;> intro hc <;> omega

theorem dag_hal_exception_blocks_non_permit_and_post_acquire (hal_held held_rank next_lock : Int)
    (h1 : inFix61 hal_held) (h2 : inFix61 held_rank) (h3 : inFix61 next_lock)
    (hbad : Ne hal_held 1 \/ Ne held_rank 0 \/ Ne next_lock 7) :
    os_ui_proto_sm_os_ui_psm_dag_hal_exception_ok_typed hal_held held_rank next_lock = 0 := by
  have hiff := dag_hal_exception_ok_iff hal_held held_rank next_lock h1 h2 h3
  unfold os_ui_proto_sm_os_ui_psm_dag_hal_exception_ok_typed at hiff |-
  rw [dite_10_eq_0]; intro ht
  have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
  rcases hbad with h1b | h2b | h3b <;> omega

theorem ver_is_stable_iff (ver : Int) (h : inFix61 ver) :
    os_ui_proto_sm_os_ui_psm_ver_is_stable_typed ver = 1 <->
    (0 <= ver /\ ver <= PSM_MAX_ID /\ ver % 2 = 0) := by
  unfold os_ui_proto_sm_os_ui_psm_ver_is_stable_typed PSM_MAX_ID
  rw [aFxWrap_of_inFix61 h, w0, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hrg : 0 <= ver /\ ver <= 4503599627370495
  . rw [two_mul_div_two_eq hrg.1 hrg.2]
    constructor <;> intro hc <;> omega
  . constructor <;> intro hc <;> omega

private theorem ver_is_stable_inFix61 (v : Int) :
    inFix61 (os_ui_proto_sm_os_ui_psm_ver_is_stable_typed v) := by
  unfold os_ui_proto_sm_os_ui_psm_ver_is_stable_typed
  split <;> unfold inFix61 <;> omega

theorem ver_snapshot_ok_iff (vb va : Int) (h1 : inFix61 vb) (h2 : inFix61 va) :
    os_ui_proto_sm_os_ui_psm_ver_snapshot_ok_typed vb va = 1 <->
    (0 <= vb /\ vb <= PSM_MAX_ID /\ vb % 2 = 0 /\ vb = va) := by
  have hst := ver_is_stable_iff vb h1
  have hin := ver_is_stable_inFix61 vb
  unfold os_ui_proto_sm_os_ui_psm_ver_snapshot_ok_typed
  rw [aFxWrap_of_inFix61 hin, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w1, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  . intro hc
    have hok := hst.mp hc.1
    exact (And.intro (hok.1) ((And.intro (hok.2.1) ((And.intro (hok.2.2) (hc.2))))))
  . intro hpre
    exact (And.intro (hst.mpr (And.intro (hpre.1) ((And.intro (hpre.2.1) (hpre.2.2.1))))) (hpre.2.2.2))

theorem ver_next_begin_update_to_updating (cur : Int)
    (hlo : 0 <= cur) (hhi : cur < PSM_MAX_ID) (heven : cur % 2 = 0) :
    os_ui_proto_sm_os_ui_psm_ver_next_typed cur 0 = cur + 1 /\
    os_ui_proto_sm_os_ui_psm_ver_is_stable_typed (os_ui_proto_sm_os_ui_psm_ver_next_typed cur 0) = 0 := by
  unfold PSM_MAX_ID at hhi
  have hc_in : inFix61 cur := by unfold inFix61; omega
  have hc1_in : inFix61 (cur + 1) := by unfold inFix61; omega
  have h1_in : inFix61 1 := by unfold inFix61; omega
  have h2d := two_mul_div_two_eq hlo (by omega)
  unfold os_ui_proto_sm_os_ui_psm_ver_next_typed
  rw [aFxWrap_of_inFix61 hc_in, w0, wmax, h2d]
  have hcond : (((decide ((0 : Int) = 0) && decide (cur >= 0)) && decide (cur < 4503599627370495)) &&
                decide (cur = 2 * (cur / 2))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact And.intro (And.intro (And.intro True.intro (by omega)) (by omega)) (by omega)
  rw [dite_eq_left hcond, aFxAddInt_of_inFix61 hc_in h1_in hc1_in]
  refine And.intro rfl ?_
  have hst := ver_is_stable_iff (cur + 1) hc1_in
  unfold os_ui_proto_sm_os_ui_psm_ver_is_stable_typed at hst |-
  rw [dite_10_eq_0]; intro ht
  have hbad := hst.mp ((dite_10_eq_1).mpr ht)
  omega

theorem ver_next_publish_or_recover_to_stable (cur ev : Int)
    (hlo : 0 <= cur) (hhi : cur < PSM_MAX_ID) (hodd : cur % 2 = 1)
    (hev : ev = 1 \/ ev = 3) :
    os_ui_proto_sm_os_ui_psm_ver_next_typed cur ev = cur + 1 /\
    os_ui_proto_sm_os_ui_psm_ver_is_stable_typed (os_ui_proto_sm_os_ui_psm_ver_next_typed cur ev) = 1 := by
  unfold PSM_MAX_ID at hhi
  have hc_in : inFix61 cur := by unfold inFix61; omega
  have hc1_in : inFix61 (cur + 1) := by unfold inFix61; omega
  have h1_in : inFix61 1 := by unfold inFix61; omega
  have hev_in : inFix61 ev := by unfold inFix61; omega
  have h2d := two_mul_div_two_eq hlo (by omega)
  unfold os_ui_proto_sm_os_ui_psm_ver_next_typed
  rw [aFxWrap_of_inFix61 hc_in, aFxWrap_of_inFix61 hev_in, w0, w1, w3, wmax, h2d]
  have hneg1 : Not ((((decide (ev = 0) && decide (cur >= 0)) && decide (cur < 4503599627370495)) &&
                    decide (cur = 2 * (cur / 2))) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hpos2 : ((((decide (ev = 1) || decide (ev = 3)) && decide (cur >= 0)) && decide (cur < 4503599627370495)) &&
                !(decide (cur = 2 * (cur / 2)))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  rw [dite_eq_right hneg1, dite_eq_left hpos2, aFxAddInt_of_inFix61 hc_in h1_in hc1_in]
  refine And.intro rfl ?_
  exact (ver_is_stable_iff (cur + 1) hc1_in).mpr (And.intro (by omega) ((And.intro (by unfold PSM_MAX_ID; omega) (by omega))))

theorem ver_next_crash_stall_preserves_updating (cur : Int)
    (hlo : 0 <= cur) (hhi : cur <= PSM_MAX_ID) (hodd : cur % 2 = 1) :
    os_ui_proto_sm_os_ui_psm_ver_next_typed cur 2 = cur /\
    os_ui_proto_sm_os_ui_psm_ver_is_stable_typed (os_ui_proto_sm_os_ui_psm_ver_next_typed cur 2) = 0 := by
  unfold PSM_MAX_ID at hhi
  have hc_in : inFix61 cur := by unfold inFix61; omega
  have hnext : os_ui_proto_sm_os_ui_psm_ver_next_typed cur 2 = cur := by
    unfold os_ui_proto_sm_os_ui_psm_ver_next_typed
    rw [w0, w1, w2, w3]
    have h1n : Not ((((decide ((2 : Int) = 0) && decide (aFxWrap cur >= 0)) && decide (aFxWrap cur < aFxWrap 4503599627370495)) &&
                     decide (aFxWrap cur = aFxWrap (aFxMulInt 2 (aFxDivInt cur 2)))) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have h2n : Not (((((decide ((2 : Int) = 1) || decide ((2 : Int) = 3)) && decide (aFxWrap cur >= 0)) && decide (aFxWrap cur < aFxWrap 4503599627370495)) &&
                     !(decide (aFxWrap cur = aFxWrap (aFxMulInt 2 (aFxDivInt cur 2))))) = true) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_right h1n, dite_eq_right h2n]
  rw [hnext]
  refine And.intro rfl ?_
  have hst := ver_is_stable_iff cur hc_in
  unfold os_ui_proto_sm_os_ui_psm_ver_is_stable_typed at hst |-
  rw [dite_10_eq_0]; intro ht
  have hbad := hst.mp ((dite_10_eq_1).mpr ht)
  omega

theorem ver_next_monotone (cur ev : Int)
    (hlo : 0 <= cur) (hhi : cur <= PSM_MAX_ID) (hev : inFix61 ev) :
    cur <= os_ui_proto_sm_os_ui_psm_ver_next_typed cur ev /\
    os_ui_proto_sm_os_ui_psm_ver_next_typed cur ev <= PSM_MAX_ID := by
  unfold PSM_MAX_ID at hhi |-
  have hc_in : inFix61 cur := by unfold inFix61; omega
  have h1_in : inFix61 1 := by unfold inFix61; omega
  unfold os_ui_proto_sm_os_ui_psm_ver_next_typed
  rw [aFxWrap_of_inFix61 hc_in, aFxWrap_of_inFix61 hev, w0, w1, w3, wmax]
  split
  . rename_i hc1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
    rw [aFxAddInt_of_inFix61 hc_in h1_in (by unfold inFix61; omega)]
    omega
  . split
    . rename_i hc2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      rw [aFxAddInt_of_inFix61 hc_in h1_in (by unfold inFix61; omega)]
      omega
    . omega

private theorem ver_snapshot_inFix61 (vb va : Int) :
    inFix61 (os_ui_proto_sm_os_ui_psm_ver_snapshot_ok_typed vb va) := by
  unfold os_ui_proto_sm_os_ui_psm_ver_snapshot_ok_typed
  split <;> unfold inFix61 <;> omega

theorem burn_allowed_iff (unused tgt cgen lcgen dep ldep now dl lok fro qs vb va : Int)
    (h1 : inFix61 unused) (h2 : inFix61 tgt) (h3 : inFix61 cgen) (h4 : inFix61 lcgen)
    (h5 : inFix61 dep) (h6 : inFix61 ldep) (h7 : inFix61 now) (h8 : inFix61 dl)
    (h9 : inFix61 lok) (h10 : inFix61 fro) (h11 : inFix61 qs)
    (h12 : inFix61 vb) (h13 : inFix61 va) :
    os_ui_proto_sm_os_ui_psm_burn_allowed_typed unused tgt cgen lcgen dep ldep now dl lok fro qs vb va = 1 <->
    (unused = 1 /\ tgt = 1 /\
     1 <= cgen /\ cgen <= PSM_MAX_ID /\ cgen = lcgen /\
     1 <= dep /\ dep <= PSM_MAX_ID /\ dep = ldep /\
     0 <= now /\ now <= PSM_MAX_ID /\
     0 <= dl /\ dl <= PSM_MAX_ID /\
     now <= dl /\ lok = 1 /\ fro = 0 /\ qs = 0 /\
     0 <= vb /\ vb <= PSM_MAX_ID /\ vb % 2 = 0 /\ vb = va) := by
  have hsn := ver_snapshot_ok_iff vb va h12 h13
  have hsn_in := ver_snapshot_inFix61 vb va
  unfold os_ui_proto_sm_os_ui_psm_burn_allowed_typed PSM_MAX_ID at hsn |-
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9,
      aFxWrap_of_inFix61 h10, aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 hsn_in,
      w0, w1, wmax, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  constructor
  . intro hc
    let And.intro hu (And.intro ht (And.intro hc1 (And.intro hc2 (And.intro hce (And.intro hd1 (And.intro hd2 (And.intro hde (And.intro hn1 (And.intro hn2 (And.intro hdl1 (And.intro hdl2 (And.intro hndl (And.intro hlok (And.intro hfro (And.intro hqs (hsn1)))))))))))))))) := hc
    have hv := hsn.mp hsn1
    omega
  . intro hpre
    have hsn1 : os_ui_proto_sm_os_ui_psm_ver_snapshot_ok_typed vb va = 1 :=
      hsn.mpr (And.intro (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((And.intro (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((And.intro (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))))
    omega

theorem burn_blocked_by_fence_or_stale_or_updating
    (unused tgt cgen lcgen dep ldep now dl lok fro qs vb va : Int)
    (h1 : inFix61 unused) (h2 : inFix61 tgt) (h3 : inFix61 cgen) (h4 : inFix61 lcgen)
    (h5 : inFix61 dep) (h6 : inFix61 ldep) (h7 : inFix61 now) (h8 : inFix61 dl)
    (h9 : inFix61 lok) (h10 : inFix61 fro) (h11 : inFix61 qs)
    (h12 : inFix61 vb) (h13 : inFix61 va)
    (hbad : Ne unused 1 \/ Ne tgt 1 \/ Ne cgen lcgen \/ Ne dep ldep \/
            now > dl \/ Ne lok 1 \/ Ne fro 0 \/ Ne qs 0 \/ vb % 2 = 1 \/ Ne vb va) :
    os_ui_proto_sm_os_ui_psm_burn_allowed_typed unused tgt cgen lcgen dep ldep now dl lok fro qs vb va = 0 := by
  have hiff := burn_allowed_iff unused tgt cgen lcgen dep ldep now dl lok fro qs vb va
                 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  unfold os_ui_proto_sm_os_ui_psm_burn_allowed_typed at hiff |-
  rw [dite_10_eq_0]; intro ht
  have hpre := hiff.mp ((dite_10_eq_1).mpr ht)
  rcases hbad with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb <;> omega

-- Explicitly proves that every non-RUNNING quarantine state (PENDING=1, QUARANTINED=2,
-- RECOVERING=3) blocks receipt-burn directly over the extracted kernel.
theorem burn_blocked_by_non_running_qstates
    (unused tgt cgen lcgen dep ldep now dl lok fro qs vb va : Int)
    (h1 : inFix61 unused) (h2 : inFix61 tgt) (h3 : inFix61 cgen) (h4 : inFix61 lcgen)
    (h5 : inFix61 dep) (h6 : inFix61 ldep) (h7 : inFix61 now) (h8 : inFix61 dl)
    (h9 : inFix61 lok) (h10 : inFix61 fro) (h11 : inFix61 qs)
    (h12 : inFix61 vb) (h13 : inFix61 va)
    (hqs : qs = 1 \/ qs = 2 \/ qs = 3) :
    os_ui_proto_sm_os_ui_psm_burn_allowed_typed unused tgt cgen lcgen dep ldep now dl lok fro qs vb va = 0 := by
  unfold os_ui_proto_sm_os_ui_psm_burn_allowed_typed
  rw [aFxWrap_of_inFix61 h11, w0, dite_10_eq_0]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  intro hc
  let And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro hq _))))))))))))))) := hc
  rcases hqs with rfl | rfl | rfl <;> omega

theorem burn_next_spent_permanent (bok tgt cgen lcgen dep ldep now dl lok fro qs vb va : Int)
    (h2 : inFix61 tgt) (h3 : inFix61 cgen) (h4 : inFix61 lcgen)
    (h5 : inFix61 dep) (h6 : inFix61 ldep) (h7 : inFix61 now) (h8 : inFix61 dl)
    (h9 : inFix61 lok) (h10 : inFix61 fro) (h11 : inFix61 qs)
    (h12 : inFix61 vb) (h13 : inFix61 va) :
    os_ui_proto_sm_os_ui_psm_burn_next_spent_typed 1 1 = 0 /\
    os_ui_proto_sm_os_ui_psm_burn_next_spent_typed 0 bok = 0 /\
    os_ui_proto_sm_os_ui_psm_burn_allowed_typed 0 tgt cgen lcgen dep ldep now dl lok fro qs vb va = 0 := by
  refine And.intro (by unfold os_ui_proto_sm_os_ui_psm_burn_next_spent_typed; rw [w1]; decide)
    (And.intro (by
      unfold os_ui_proto_sm_os_ui_psm_burn_next_spent_typed
      rw [w0, w1, dite_10_eq_0]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) ?_)
  exact burn_blocked_by_fence_or_stale_or_updating 0 tgt cgen lcgen dep ldep now dl lok fro qs vb va
    (by unfold inFix61; omega) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (Or.inl (by omega))

-- ===========================================================================
-- Section D: Multi-Step Inductive Trace Theorems (List Step) (9 theorems)
-- ===========================================================================

-- ---- D1. Transfer/Custody Linearity & Universal Scrubbing ----

inductive XferStep where
  | Event (ev : Int) (hev : inFix61 ev)

def execXferTrace (st : Int) : List XferStep -> Int
  | [] => st
  | (.Event ev _) :: rest =>
    execXferTrace (os_ui_proto_sm_os_ui_psm_xfer_next_state_typed st ev) rest

private theorem execXferTrace_absorbing_4 (trace : List XferStep) :
    execXferTrace 4 trace = 4 := by
  induction trace with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | Event ev hev =>
      unfold execXferTrace
      rw [(xfer_next_state_terminal_absorbing ev hev).1]
      exact ih

private theorem execXferTrace_absorbing_5 (trace : List XferStep) :
    execXferTrace 5 trace = 5 := by
  induction trace with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | Event ev hev =>
      unfold execXferTrace
      rw [(xfer_next_state_terminal_absorbing ev hev).2]
      exact ih

-- Multi-step trace theorem 1: across ANY arbitrary List XferStep, once a reservation is
-- CONSUMED(4) or SCRUBBED(5), it stays terminal forever (never returning to DETACHED(2) or
-- IN_CUSTODY(3)), and any FAIL_OR_EXPIRE(4) from RESERVED/DETACHED/IN_CUSTODY lands strictly
-- in SCRUBBED(5) and remains SCRUBBED(5) across the entire remaining trace.
theorem xfer_trace_scrub_terminal (st : Int) (trace : List XferStep) :
    (st = 4 -> execXferTrace st trace = 4 /\ Ne (execXferTrace st trace) 2 /\ Ne (execXferTrace st trace) 3) /\
    (st = 5 -> execXferTrace st trace = 5 /\ Ne (execXferTrace st trace) 2 /\ Ne (execXferTrace st trace) 3) /\
    ((st = 1 \/ st = 2 \/ st = 3) ->
      execXferTrace (os_ui_proto_sm_os_ui_psm_xfer_next_state_typed st 4) trace = 5) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro h4; subst h4; rw [execXferTrace_absorbing_4 trace]; omega
  . intro h5; subst h5; rw [execXferTrace_absorbing_5 trace]; omega
  . intro h123
    rw [xfer_next_state_fail_always_scrubs st h123]
    exact execXferTrace_absorbing_5 trace

inductive TokStep where
  | Attempt (exp_len act_len retire_unsent : Int)
      (h1 : inFix61 exp_len) (h2 : inFix61 act_len) (h3 : inFix61 retire_unsent)

def countDetaches (tok : Int) : List TokStep -> Nat
  | [] => 0
  | (.Attempt e a r _ _ _) :: rest =>
    let ok := if r = 0 && os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed tok e a = 1 then 1 else 0
    let ntok := os_ui_proto_sm_os_ui_psm_xfer_next_token_typed tok e a r
    ok + countDetaches ntok rest

private theorem countDetaches_dead (tok : Int) (ht : inFix61 tok) (hne : Ne tok 1) (trace : List TokStep) :
    countDetaches tok trace = 0 := by
  induction trace with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | Attempt e a r h1 h2 h3 =>
      unfold countDetaches
      dsimp only
      have hd0 : os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed tok e a = 0 := by
        unfold os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed
        rw [aFxWrap_of_inFix61 ht, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w1, wmax, dite_10_eq_0]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        intro hc; exact absurd hc.1.1.1 hne
      have hnt : os_ui_proto_sm_os_ui_psm_xfer_next_token_typed tok e a r = tok := by
        unfold os_ui_proto_sm_os_ui_psm_xfer_next_token_typed
        rw [hd0, aFxWrap_of_inFix61 ht, aFxWrap_of_inFix61 h3, w0, w1]
        have hn1 : Not ((decide (tok = 1) && decide (r = 1)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; intro hc; exact absurd hc.1 hne
        rw [dite_eq_right hn1]
        by_cases hr0 : r = 0
        . rw [dite_eq_left hr0]
          have hn2 : Not (decide ((0 : Int) = 1) = true) := by decide
          rw [dite_eq_right hn2]
        . rw [dite_eq_right hr0]
          have hf : Not (false = true) := by decide
          rw [dite_eq_right hf]
      rw [hd0, hnt]
      have hne01 : Not ((decide (r = 0) && decide ((0 : Int) = 1)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ite_eq_right hne01, Nat.zero_add]
      exact ih

-- Multi-step trace theorem 2: across ANY arbitrary List TokStep starting from READY(1),
-- at most ONE detach succeeds across the entire trace (strict 1-send token linearity).
-- With tightened os-ui-psm-xfer-next-token, countDetaches counts a step iff next_token == 2.
theorem xfer_trace_no_double_detach (trace : List TokStep) :
    countDetaches 1 trace <= 1 := by
  induction trace with
  | nil => unfold countDetaches; omega
  | cons s rest ih =>
    cases s with
    | Attempt e a r h1 h2 h3 =>
      unfold countDetaches
      dsimp only
      by_cases hr1 : r = 1
      . subst hr1
        have hnt : os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 e a 1 = 3 :=
          (xfer_next_token_retired_never_detaches e a e a h1 h2).1
        rw [hnt, countDetaches_dead 3 (by unfold inFix61; omega) (by omega) rest]
        have hf : Not ((decide ((1 : Int) = 0) && decide (os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a = 1)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [ite_eq_right hf]
        omega
      . by_cases hr0 : r = 0
        . subst hr0
          by_cases hd1 : os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a = 1
          . have hnt : os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 e a 0 = 2 :=
              (xfer_next_token_detach_iff e a 0 h1 h2 (by unfold inFix61; omega)).mpr (And.intro rfl hd1)
            rw [hd1, hnt, countDetaches_dead 2 (by unfold inFix61; omega) (by omega) rest]
            split <;> omega
          . have hd0 : os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a = 0 := by
              unfold os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed at hd1 |-
              rw [dite_10_eq_0]; intro ht
              exact hd1 ((dite_10_eq_1).mpr ht)
            have hnt : os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 e a 0 = 1 := by
              unfold os_ui_proto_sm_os_ui_psm_xfer_next_token_typed
              rw [hd0, w0, w1]
              have hn1 : Not ((decide ((1 : Int) = 1) && decide ((0 : Int) = 1)) = true) := by decide
              have h00 : (0 : Int) = 0 := rfl
              have hn2 : Not (decide ((0 : Int) = 1) = true) := by decide
              rw [dite_eq_right hn1, dite_eq_left h00, dite_eq_right hn2]
            rw [hd0, hnt]
            have hne01 : Not ((decide ((0 : Int) = 0) && decide ((0 : Int) = 1)) = true) := by decide
            rw [ite_eq_right hne01, Nat.zero_add]
            exact ih
        . have hnt : os_ui_proto_sm_os_ui_psm_xfer_next_token_typed 1 e a r = 1 := by
            unfold os_ui_proto_sm_os_ui_psm_xfer_next_token_typed
            rw [aFxWrap_of_inFix61 h3, w0, w1]
            have hn1 : Not ((decide ((1 : Int) = 1) && decide (r = 1)) = true) := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            have hf : Not (false = true) := by decide
            rw [dite_eq_right hn1, dite_eq_right hr0, dite_eq_right hf]
          rw [hnt]
          have hne0 : Not ((decide (r = 0) && decide (os_ui_proto_sm_os_ui_psm_xfer_detach_ok_typed 1 e a = 1)) = true) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; intro hc; exact hr0 hc.1
          rw [ite_eq_right hne0, Nat.zero_add]
          exact ih

-- ---- D2. Seqlock Slot-Reuse Safety ----

structure SeqSlotState where
  gen : Int
  published : Int
  sid : Int
  epoch : Int
  writing : Bool

inductive SeqStep where
  | BeginWrite
  | CommitWrite
  | AbortWrite
  | Reassign (new_sid new_epoch : Int)

def stepSeq (st : SeqSlotState) : SeqStep -> SeqSlotState
  | .BeginWrite =>
    if st.writing then st
    else if 0 <= st.gen && st.gen < PSM_MAX_ID then
      { st with gen := os_ui_proto_sm_os_ui_psm_seq_begin_write_typed st.gen,
                published := 0, writing := true }
    else st
  | .CommitWrite =>
    if !st.writing then st
    else if 0 <= st.gen && st.gen < PSM_MAX_ID then
      { st with gen := os_ui_proto_sm_os_ui_psm_seq_end_write_typed st.gen 1,
                published := os_ui_proto_sm_os_ui_psm_seq_end_published_typed st.gen 1,
                writing := false }
    else st
  | .AbortWrite =>
    if !st.writing then st
    else if 0 <= st.gen && st.gen < PSM_MAX_ID then
      { st with gen := os_ui_proto_sm_os_ui_psm_seq_end_write_typed st.gen 0,
                published := os_ui_proto_sm_os_ui_psm_seq_end_published_typed st.gen 0,
                writing := false }
    else st
  | .Reassign new_sid new_epoch =>
    if st.writing then st
    else if 0 <= st.gen && st.gen + 1 < PSM_MAX_ID then
      let g_odd := os_ui_proto_sm_os_ui_psm_seq_begin_write_typed st.gen
      let g_even := os_ui_proto_sm_os_ui_psm_seq_end_write_typed g_odd 0
      { gen := g_even, published := 0, sid := new_sid, epoch := new_epoch, writing := false }
    else st

def execSeqTrace (st : SeqSlotState) : List SeqStep -> SeqSlotState
  | [] => st
  | s :: rest => execSeqTrace (stepSeq st s) rest

def seqInv (st : SeqSlotState) : Prop :=
  0 <= st.gen /\ st.gen <= PSM_MAX_ID /\
  (st.writing = true -> st.gen % 2 = 1 /\ st.published = 0) /\
  (st.writing = false -> st.gen % 2 = 0)

private theorem stepSeq_preserves (st : SeqSlotState) (s : SeqStep) (hinv : seqInv st) :
    seqInv (stepSeq st s) /\ st.gen <= (stepSeq st s).gen := by
  cases s with
  | BeginWrite =>
    unfold stepSeq; dsimp only
    by_cases hw : st.writing = true
    . simp only [hw, ite_true]; exact And.intro hinv (Int.le_refl st.gen)
    . have hwf : st.writing = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.false_eq_true, ite_false]
      split
      . rename_i hrg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg
        have hev := hinv.2.2.2 hwf
        have hb := (seq_begin_write_even_to_odd st.gen hrg.1 hrg.2).1 hev
        rw [hb.1]
        unfold seqInv; dsimp only
        refine And.intro (And.intro (by omega) (And.intro (by unfold PSM_MAX_ID at hrg |-; omega)
          (And.intro (fun _ => And.intro (by omega) rfl) (fun h => absurd h (by decide))))) (by omega)
      . exact And.intro hinv (Int.le_refl st.gen)
  | CommitWrite =>
    unfold stepSeq; dsimp only
    by_cases hw : st.writing = true
    . simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false]
      split
      . rename_i hrg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg
        have hodd := (hinv.2.2.1 hw).1
        have he := (seq_end_write_odd_to_even st.gen 1 hrg.1 hrg.2 (Or.inr rfl)).1 hodd
        rw [he.1]
        unfold seqInv; dsimp only
        refine And.intro (And.intro (by omega) (And.intro (by unfold PSM_MAX_ID at hrg |-; omega)
          (And.intro (fun h => absurd h (by decide)) (fun _ => by omega)))) (by omega)
      . exact And.intro hinv (Int.le_refl st.gen)
    . have hwf : st.writing = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.not_false, ite_true]
      exact And.intro hinv (Int.le_refl st.gen)
  | AbortWrite =>
    unfold stepSeq; dsimp only
    by_cases hw : st.writing = true
    . simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false]
      split
      . rename_i hrg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg
        have hodd := (hinv.2.2.1 hw).1
        have he := (seq_end_write_odd_to_even st.gen 0 hrg.1 hrg.2 (Or.inl rfl)).1 hodd
        rw [he.1]
        unfold seqInv; dsimp only
        refine And.intro (And.intro (by omega) (And.intro (by unfold PSM_MAX_ID at hrg |-; omega)
          (And.intro (fun h => absurd h (by decide)) (fun _ => by omega)))) (by omega)
      . exact And.intro hinv (Int.le_refl st.gen)
    . have hwf : st.writing = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.not_false, ite_true]
      exact And.intro hinv (Int.le_refl st.gen)
  | Reassign nsid nep =>
    unfold stepSeq; dsimp only
    by_cases hw : st.writing = true
    . simp only [hw, ite_true]; exact And.intro hinv (Int.le_refl st.gen)
    . have hwf : st.writing = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.false_eq_true, ite_false]
      split
      . rename_i hrg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg
        have hev := hinv.2.2.2 hwf
        have hrt := seq_write_roundtrip_advances_by_two st.gen 0 hrg.1 hrg.2 hev (Or.inl rfl)
        dsimp only
        rw [hrt]
        unfold seqInv; dsimp only
        refine And.intro (And.intro (by omega) (And.intro (by unfold PSM_MAX_ID at hrg |-; omega)
          (And.intro (fun h => absurd h (by decide)) (fun _ => by omega)))) (by omega)
      . exact And.intro hinv (Int.le_refl st.gen)

-- Multi-step trace theorem 3: across ANY arbitrary List SeqStep, slot_gen is strictly
-- non-decreasing and maintains exact parity (odd iff write-in-progress, published = 0 while writing).
theorem seqlock_trace_monotone_gen (st : SeqSlotState) (trace : List SeqStep) (hinv : seqInv st) :
    seqInv (execSeqTrace st trace) /\ st.gen <= (execSeqTrace st trace).gen := by
  induction trace generalizing st with
  | nil => unfold execSeqTrace; exact And.intro hinv (Int.le_refl st.gen)
  | cons s rest ih =>
    unfold execSeqTrace
    have hs := stepSeq_preserves st s hinv
    have hr := ih (stepSeq st s) hs.1
    exact And.intro hr.1 (Int.le_trans hs.2 hr.2)

-- Multi-step trace theorem 4: after ANY trace preserving seqInv, no reader ever accepts
-- an in-progress write, an aborted/scrubbed slot (published = 0), or a reassigned-epoch slot.
theorem seqlock_no_torn_or_stale_accept (st : SeqSlotState) (trace : List SeqStep)
    (g2 req_sid req_ep : Int)
    (hinv : seqInv st) (hg2 : inFix61 g2) (hrsid : inFix61 req_sid) (hrep : inFix61 req_ep)
    (htsid : inFix61 (execSeqTrace st trace).sid)
    (htep : inFix61 (execSeqTrace st trace).epoch)
    (hpub : inFix61 (execSeqTrace st trace).published) :
    let fin := execSeqTrace st trace
    (fin.writing = true \/ fin.published = 0 \/ Ne fin.sid req_sid \/ Ne fin.epoch req_ep \/ Ne fin.gen g2) ->
    os_ui_proto_sm_os_ui_psm_seq_reader_accept_typed fin.gen g2 fin.published fin.sid req_sid fin.epoch req_ep = 0 := by
  dsimp only
  have htr := (seqlock_trace_monotone_gen st trace hinv).1
  have hgin : inFix61 (execSeqTrace st trace).gen := by
    unfold seqInv PSM_MAX_ID at htr; unfold inFix61; omega
  intro hbad
  rcases hbad with hw | hnp | hns | hne | hng
  . have hodd := (htr.2.2.1 hw).1
    exact seq_reader_rejects_torn_or_odd _ g2 _ _ req_sid _ req_ep hgin hg2 hpub htsid hrsid htep hrep (Or.inr hodd)
  . exact seq_reader_rejects_unpublished_or_stale_tag _ g2 _ _ req_sid _ req_ep hgin hg2 hpub htsid hrsid htep hrep (Or.inl (by omega))
  . exact seq_reader_rejects_unpublished_or_stale_tag _ g2 _ _ req_sid _ req_ep hgin hg2 hpub htsid hrsid htep hrep (Or.inr (Or.inl hns))
  . exact seq_reader_rejects_unpublished_or_stale_tag _ g2 _ _ req_sid _ req_ep hgin hg2 hpub htsid hrsid htep hrep (Or.inr (Or.inr hne))
  . exact seq_reader_rejects_torn_or_odd _ g2 _ _ req_sid _ req_ep hgin hg2 hpub htsid hrsid htep hrep (Or.inl hng)

-- Predicate: trace contains at least one active write/reassign step that strictly advances gen.
def traceAdvancesGen (st : SeqSlotState) : List SeqStep -> Prop
  | [] => False
  | s :: rest =>
    st.gen < (stepSeq st s).gen \/ traceAdvancesGen (stepSeq st s) rest

private theorem seqlock_trace_advances_gen_strict (st : SeqSlotState) (trace : List SeqStep)
    (hinv : seqInv st) (hadv : traceAdvancesGen st trace) :
    st.gen < (execSeqTrace st trace).gen := by
  induction trace generalizing st with
  | nil => exact False.elim hadv
  | cons s rest ih =>
    unfold execSeqTrace
    have hs := stepSeq_preserves st s hinv
    rcases hadv with hlt | hrest
    . have hr := (seqlock_trace_monotone_gen (stepSeq st s) rest hs.1).2
      omega
    . have hlt := ih (stepSeq st s) hs.1 hrest
      omega

-- Proves that every enabled BeginWrite, CommitWrite, AbortWrite, or Reassign step strictly
-- advances gen and therefore satisfies traceAdvancesGen on any continuation trace.
theorem seqlock_trace_write_step_advances_gen (st : SeqSlotState) (rest : List SeqStep)
    (nsid nep : Int) (hinv : seqInv st) :
    ((st.writing = false /\ st.gen < PSM_MAX_ID) ->
      traceAdvancesGen st (.BeginWrite :: rest)) /\
    ((st.writing = true /\ st.gen < PSM_MAX_ID) ->
      traceAdvancesGen st (.CommitWrite :: rest) /\
      traceAdvancesGen st (.AbortWrite :: rest)) /\
    ((st.writing = false /\ st.gen + 1 < PSM_MAX_ID) ->
      traceAdvancesGen st (.Reassign nsid nep :: rest)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hpair
    have hwf := hpair.1
    have hhi := hpair.2
    apply Or.inl
    unfold stepSeq; dsimp only
    simp only [hwf, Bool.false_eq_true, ite_false]
    have hrg : (decide (0 <= st.gen) && decide (st.gen < PSM_MAX_ID)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro hinv.1 hhi
    rw [ite_eq_left hrg]; dsimp only
    have hb := (seq_begin_write_even_to_odd st.gen hinv.1 hhi).1 (hinv.2.2.2 hwf)
    rw [hb.1]; omega
  . intro hpair
    have hwt := hpair.1
    have hhi := hpair.2
    constructor
    . apply Or.inl
      unfold stepSeq; dsimp only
      simp only [hwt, Bool.not_true, Bool.false_eq_true, ite_false]
      have hrg : (decide (0 <= st.gen) && decide (st.gen < PSM_MAX_ID)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro hinv.1 hhi
      rw [ite_eq_left hrg]; dsimp only
      have he := (seq_end_write_odd_to_even st.gen 1 hinv.1 hhi (Or.inr rfl)).1 (hinv.2.2.1 hwt).1
      rw [he.1]; omega
    . apply Or.inl
      unfold stepSeq; dsimp only
      simp only [hwt, Bool.not_true, Bool.false_eq_true, ite_false]
      have hrg : (decide (0 <= st.gen) && decide (st.gen < PSM_MAX_ID)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro hinv.1 hhi
      rw [ite_eq_left hrg]; dsimp only
      have he := (seq_end_write_odd_to_even st.gen 0 hinv.1 hhi (Or.inl rfl)).1 (hinv.2.2.1 hwt).1
      rw [he.1]; omega
  . intro hpair
    have hwf := hpair.1
    have hhi := hpair.2
    apply Or.inl
    unfold stepSeq; dsimp only
    simp only [hwf, Bool.false_eq_true, ite_false]
    have hrg : (decide (0 <= st.gen) && decide (st.gen + 1 < PSM_MAX_ID)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro hinv.1 hhi
    rw [ite_eq_left hrg]; dsimp only
    have hrt := seq_write_roundtrip_advances_by_two st.gen 0 hinv.1 hhi (hinv.2.2.2 hwf) (Or.inl rfl)
    rw [hrt]; omega

-- Multi-step trace theorem: models a real reader that snapshots gen1 := st.gen BEFORE executing
-- an arbitrary trace containing at least one advancing write/reassign step (BeginWrite,
-- CommitWrite, AbortWrite, or Reassign) and snapshots gen2 := (execSeqTrace st trace).gen AFTER
-- the trace, proving gen2 > gen1 (no ABA/slot-reuse wrap) and reader_accept gen1 gen2 ... = 0.
theorem seqlock_trace_pre_post_snapshot_rejects_write (st : SeqSlotState) (trace : List SeqStep)
    (pub tsid rsid tep rep : Int)
    (hinv : seqInv st) (hadv : traceAdvancesGen st trace)
    (hpub : inFix61 pub) (htsid : inFix61 tsid) (hrsid : inFix61 rsid)
    (htep : inFix61 tep) (hrep : inFix61 rep) :
    let gen1 := st.gen
    let gen2 := (execSeqTrace st trace).gen
    gen1 < gen2 /\
    os_ui_proto_sm_os_ui_psm_seq_reader_accept_typed gen1 gen2 pub tsid rsid tep rep = 0 := by
  dsimp only
  have hlt := seqlock_trace_advances_gen_strict st trace hinv hadv
  have htr := (seqlock_trace_monotone_gen st trace hinv).1
  have hg1 : inFix61 st.gen := by unfold seqInv PSM_MAX_ID at hinv; unfold inFix61; omega
  have hg2 : inFix61 (execSeqTrace st trace).gen := by unfold seqInv PSM_MAX_ID at htr; unfold inFix61; omega
  exact And.intro hlt
    (seq_reader_rejects_torn_or_odd st.gen (execSeqTrace st trace).gen pub tsid rsid tep rep
      hg1 hg2 hpub htsid hrsid htep hrep (Or.inl (by omega)))

-- ---- D3. Combined (HAL + 7-Lock) DAG Deadlock Freedom ----

structure DagState where
  cur_rank : Int
  hal_held : Int

inductive DagStep where
  | AcquireHal
  | AcquireDesktop (lk : Int) (hlk : inFix61 lk)
  | AcquireHalLeaf (lk : Int) (hlk : inFix61 lk)

def dagStateValid (st : DagState) : Prop :=
  0 <= st.cur_rank /\ st.cur_rank <= 7 /\ (st.hal_held = 0 \/ st.hal_held = 1)

def dagStepOk (st : DagState) : DagStep -> Prop
  | .AcquireHal => st.hal_held = 0 /\ 0 <= st.cur_rank /\ st.cur_rank <= 6
  | .AcquireDesktop lk _ =>
    os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed st.cur_rank st.hal_held lk = 1
  | .AcquireHalLeaf lk _ =>
    os_ui_proto_sm_os_ui_psm_dag_hal_exception_ok_typed st.hal_held st.cur_rank lk = 1

def dagStepNext (st : DagState) : DagStep -> DagState
  | .AcquireHal => { cur_rank := st.cur_rank, hal_held := 1 }
  | .AcquireDesktop lk _ =>
    { cur_rank := os_ui_proto_sm_os_ui_psm_dag_rank_typed lk, hal_held := st.hal_held }
  | .AcquireHalLeaf lk _ =>
    { cur_rank := os_ui_proto_sm_os_ui_psm_dag_rank_typed lk, hal_held := st.hal_held }

def dagStateRank (st : DagState) : Int :=
  st.cur_rank + (if st.hal_held = 0 then 0 else 1)

def validDagChain (st : DagState) : List DagStep -> Prop
  | [] => True
  | s :: rest => dagStepOk st s /\ validDagChain (dagStepNext st s) rest

def dagChainEnd (st : DagState) : List DagStep -> DagState
  | [] => st
  | s :: rest => dagChainEnd (dagStepNext st s) rest

private theorem dagStep_strict (st : DagState) (s : DagStep)
    (hvs : dagStateValid st) (hok : dagStepOk st s) :
    dagStateValid (dagStepNext st s) /\ dagStateRank st < dagStateRank (dagStepNext st s) := by
  have hr_in : inFix61 st.cur_rank := by unfold dagStateValid at hvs; unfold inFix61; omega
  have hh_in : inFix61 st.hal_held := by unfold dagStateValid at hvs; unfold inFix61; omega
  cases s with
  | AcquireHal =>
    unfold dagStepOk at hok
    unfold dagStepNext dagStateValid dagStateRank; dsimp only
    rw [ite_eq_left hok.1]
    have h1ne0 : Not ((1 : Int) = 0) := by omega
    rw [ite_eq_right h1ne0]
    exact And.intro (And.intro (by omega) (And.intro (by omega) (Or.inr rfl))) (by omega)
  | AcquireDesktop lk hlk =>
    unfold dagStepOk at hok
    have hso := dag_acquire_strict_order st.cur_rank st.hal_held lk hr_in hh_in hlk hok
    have hrb := dag_rank_bounds lk
    unfold dagStepNext dagStateValid dagStateRank; dsimp only
    rw [ite_eq_left hso.1]
    exact And.intro (And.intro hrb.1 (And.intro hrb.2 (Or.inl hso.1))) (by omega)
  | AcquireHalLeaf lk hlk =>
    unfold dagStepOk at hok
    have hex := (dag_hal_exception_ok_iff st.hal_held st.cur_rank lk hh_in hr_in hlk).mp hok
    have hrk : os_ui_proto_sm_os_ui_psm_dag_rank_typed lk = 7 := by
      rw [hex.2.2]; exact (dag_rank_iff 7 (by unfold inFix61; omega)).1 (by omega)
    unfold dagStepNext dagStateValid dagStateRank; dsimp only
    rw [hrk, hex.1, hex.2.1]
    have h1ne0 : Not ((1 : Int) = 0) := by omega
    rw [ite_eq_right h1ne0]
    exact And.intro (And.intro (by omega) (And.intro (by omega) (Or.inr rfl))) (by omega)

private theorem dagChain_monotone (st : DagState) (chain : List DagStep)
    (hvs : dagStateValid st) (hval : validDagChain st chain) :
    dagStateRank st <= dagStateRank (dagChainEnd st chain) /\
    (Ne chain [] -> dagStateRank st < dagStateRank (dagChainEnd st chain)) := by
  induction chain generalizing st with
  | nil =>
    unfold dagChainEnd
    exact And.intro (Int.le_refl _) (fun h => absurd rfl h)
  | cons s rest ih =>
    unfold dagChainEnd
    have hs := dagStep_strict st s hvs hval.1
    have hrec := ih (dagStepNext st s) hs.1 hval.2
    exact And.intro (by omega) (fun _ => by omega)

-- Multi-step trace theorem 5: strict deadlock freedom over the COMBINED (HAL + 7-lock) graph.
-- Every non-empty valid lock acquisition chain (mixing AcquireHal, AcquireDesktop, and
-- AcquireHalLeaf) strictly increases dagStateRank, so NO cycle of any length >= 1 (including
-- HAL -> DisplayCoordinator or DisplayCoordinator -> HAL -> DisplayCoordinator) can ever form.
theorem dag_no_cycle (st : DagState) (chain : List DagStep)
    (hvs : dagStateValid st) (hne : Ne chain [])
    (hval : validDagChain st chain) :
    dagStateRank st < dagStateRank (dagChainEnd st chain) /\
    Ne (dagChainEnd st chain) st := by
  have hm := (dagChain_monotone st chain hvs hval).2 hne
  refine And.intro hm ?_
  intro heq
  rw [heq] at hm
  omega

-- Multi-step trace theorem 6: after the P8 HAL-guard -> PermitLock(7) leaf exception,
-- NO subsequent desktop lock acquisition (regular with hal_held=1 or hal_held=0, or HAL-exception)
-- can EVER succeed.
theorem dag_hal_trace_no_followup (first_lock next_lock : Int)
    (h1 : inFix61 first_lock) (h2 : inFix61 next_lock)
    (hex : os_ui_proto_sm_os_ui_psm_dag_hal_exception_ok_typed 1 0 first_lock = 1) :
    let r1 := os_ui_proto_sm_os_ui_psm_dag_rank_typed first_lock
    r1 = 7 /\
    os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed r1 1 next_lock = 0 /\
    os_ui_proto_sm_os_ui_psm_dag_acquire_ok_typed r1 0 next_lock = 0 /\
    os_ui_proto_sm_os_ui_psm_dag_hal_exception_ok_typed 1 r1 next_lock = 0 := by
  dsimp only
  have hfl := (dag_hal_exception_ok_iff 1 0 first_lock (by unfold inFix61; omega) (by unfold inFix61; omega) h1).mp hex
  have hr1 : os_ui_proto_sm_os_ui_psm_dag_rank_typed first_lock = 7 := by
    rw [hfl.2.2]; exact (dag_rank_iff 7 (by unfold inFix61; omega)).1 (by omega)
  rw [hr1]
  refine And.intro rfl
    (And.intro (dag_permit_is_innermost_leaf 1 next_lock (by unfold inFix61; omega) h2)
      (And.intro (dag_permit_is_innermost_leaf 0 next_lock (by unfold inFix61; omega) h2) ?_))
  exact dag_hal_exception_blocks_non_permit_and_post_acquire 1 7 next_lock
    (by unfold inFix61; omega) (by unfold inFix61; omega) h2 (Or.inr (Or.inl (by omega)))

-- ---- D4. Version-Word & P8 receipt-burn Multi-Step Trace Safety ----

inductive VerStep where
  | BeginUpdate
  | Publish
  | CrashStall
  | RecoverPublish

def verStepCode : VerStep -> Int
  | .BeginUpdate => 0
  | .Publish => 1
  | .CrashStall => 2
  | .RecoverPublish => 3

def execVerTrace (ver : Int) : List VerStep -> Int
  | [] => ver
  | s :: rest => execVerTrace (os_ui_proto_sm_os_ui_psm_ver_next_typed ver (verStepCode s)) rest

def noPublishOrRecover : List VerStep -> Prop
  | [] => True
  | .Publish :: _ => False
  | .RecoverPublish :: _ => False
  | .BeginUpdate :: rest => noPublishOrRecover rest
  | .CrashStall :: rest => noPublishOrRecover rest

private theorem execVerTrace_stays_odd (ver : Int) (trace : List VerStep)
    (hlo : 0 <= ver) (hhi : ver <= PSM_MAX_ID) (hodd : ver % 2 = 1)
    (hnpr : noPublishOrRecover trace) :
    execVerTrace ver trace = ver := by
  induction trace with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | Publish => exact False.elim hnpr
    | RecoverPublish => exact False.elim hnpr
    | CrashStall =>
      unfold execVerTrace verStepCode
      rw [(ver_next_crash_stall_preserves_updating ver hlo hhi hodd).1]
      exact ih hnpr
    | BeginUpdate =>
      unfold execVerTrace verStepCode
      have hnoop : os_ui_proto_sm_os_ui_psm_ver_next_typed ver 0 = ver := by
        unfold PSM_MAX_ID at hhi
        have hvin : inFix61 ver := by unfold inFix61; omega
        have h2d := two_mul_div_two_eq hlo hhi
        unfold os_ui_proto_sm_os_ui_psm_ver_next_typed
        rw [aFxWrap_of_inFix61 hvin, w0, w1, w3, wmax, h2d]
        have hneg1 : Not ((((decide ((0 : Int) = 0) && decide (ver >= 0)) && decide (ver < 4503599627370495)) &&
                           decide (ver = 2 * (ver / 2))) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        have hneg2 : Not (((((decide ((0 : Int) = 1) || decide ((0 : Int) = 3)) && decide (ver >= 0)) && decide (ver < 4503599627370495)) &&
                           !(decide (ver = 2 * (ver / 2)))) = true) := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [dite_eq_right hneg1, dite_eq_right hneg2]
      rw [hnoop]
      exact ih hnpr

-- Multi-step trace theorem 7: once a version word enters UPDATING (odd), across ANY sequence of
-- CrashStall / BeginUpdate steps with no Publish or RecoverPublish, the version word stays odd
-- and blocks EVERY P8 receipt-burn until recovery publishes a strictly larger even version.
theorem ver_trace_updating_blocks_burn (cur : Int) (trace : List VerStep)
    (unused tgt cgen lcgen dep ldep now dl lok fro qs va : Int)
    (hlo : 0 <= cur) (hhi : cur + 1 < PSM_MAX_ID) (heven : cur % 2 = 0)
    (hnpr : noPublishOrRecover trace)
    (h1 : inFix61 unused) (h2 : inFix61 tgt) (h3 : inFix61 cgen) (h4 : inFix61 lcgen)
    (h5 : inFix61 dep) (h6 : inFix61 ldep) (h7 : inFix61 now) (h8 : inFix61 dl)
    (h9 : inFix61 lok) (h10 : inFix61 fro) (h11 : inFix61 qs) (h13 : inFix61 va) :
    let v_upd := os_ui_proto_sm_os_ui_psm_ver_next_typed cur 0
    let v_mid := execVerTrace v_upd trace
    let v_rec := os_ui_proto_sm_os_ui_psm_ver_next_typed v_mid 3
    v_mid % 2 = 1 /\
    os_ui_proto_sm_os_ui_psm_burn_allowed_typed unused tgt cgen lcgen dep ldep now dl lok fro qs v_mid va = 0 /\
    cur < v_rec /\ v_rec % 2 = 0 /\ os_ui_proto_sm_os_ui_psm_ver_is_stable_typed v_rec = 1 := by
  dsimp only
  have hbeg := ver_next_begin_update_to_updating cur hlo (by unfold PSM_MAX_ID at hhi |-; omega) heven
  rw [hbeg.1]
  have hmid := execVerTrace_stays_odd (cur + 1) trace (by omega) (by unfold PSM_MAX_ID at hhi |-; omega) (by omega) hnpr
  rw [hmid]
  have hrec := ver_next_publish_or_recover_to_stable (cur + 1) 3 (by omega) hhi (by omega) (Or.inr rfl)
  have hmid_in : inFix61 (cur + 1) := by unfold PSM_MAX_ID at hhi; unfold inFix61; omega
  have hblk := burn_blocked_by_fence_or_stale_or_updating unused tgt cgen lcgen dep ldep now dl lok fro qs (cur + 1) va
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hmid_in h13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  rw [hrec.1]
  exact And.intro (by omega) (And.intro hblk (And.intro (by omega) (And.intro (by omega) (by rw [<- hrec.1]; exact hrec.2))))

structure BurnStep where
  tgt : Int
  cgen : Int
  lcgen : Int
  dep : Int
  ldep : Int
  now : Int
  dl : Int
  lok : Int
  fro : Int
  qs : Int
  vb : Int
  va : Int
  h2 : inFix61 tgt
  h3 : inFix61 cgen
  h4 : inFix61 lcgen
  h5 : inFix61 dep
  h6 : inFix61 ldep
  h7 : inFix61 now
  h8 : inFix61 dl
  h9 : inFix61 lok
  h10 : inFix61 fro
  h11 : inFix61 qs
  h12 : inFix61 vb
  h13 : inFix61 va

def burnStepOk (unused : Int) (s : BurnStep) : Int :=
  os_ui_proto_sm_os_ui_psm_burn_allowed_typed unused s.tgt s.cgen s.lcgen s.dep s.ldep
    s.now s.dl s.lok s.fro s.qs s.vb s.va

def countBurns (unused : Int) : List BurnStep -> Nat
  | [] => 0
  | s :: rest =>
    let ok := burnStepOk unused s
    let n_unused := os_ui_proto_sm_os_ui_psm_burn_next_spent_typed unused ok
    (if ok = 1 then 1 else 0) + countBurns n_unused rest

def allBurnsSafe (unused : Int) : List BurnStep -> Prop
  | [] => True
  | s :: rest =>
    let ok := burnStepOk unused s
    let n_unused := os_ui_proto_sm_os_ui_psm_burn_next_spent_typed unused ok
    (ok = 1 -> s.lok = 1 /\ s.fro = 0 /\ s.qs = 0 /\ s.vb % 2 = 0 /\ s.vb = s.va) /\
    allBurnsSafe n_unused rest

private theorem burn_trace_from_spent (trace : List BurnStep) :
    countBurns 0 trace = 0 /\ allBurnsSafe 0 trace := by
  induction trace with
  | nil =>
    unfold countBurns allBurnsSafe
    exact And.intro rfl True.intro
  | cons s rest ih =>
    unfold countBurns allBurnsSafe burnStepOk
    dsimp only
    have hp := burn_next_spent_permanent 0 s.tgt s.cgen s.lcgen s.dep s.ldep
                 s.now s.dl s.lok s.fro s.qs s.vb s.va
                 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7 s.h8 s.h9 s.h10 s.h11 s.h12 s.h13
    rw [hp.2.2, hp.2.1]
    have h0ne1 : Not ((0 : Int) = 1) := by omega
    rw [ite_eq_right h0ne1, Nat.zero_add]
    exact And.intro ih.1 (And.intro (fun h => absurd h h0ne1) ih.2)

-- Multi-step trace theorem 8: across ANY arbitrary List BurnStep starting from unused = 1,
-- a receipt burns AT MOST ONCE across all epochs, and EVERY successful burn occurs strictly
-- with lock_ok = 1 (UNLOCKED), framed_ro = 0, qstate = 0 (RUNNING), and a STABLE matched version.
theorem burn_trace_single_use_and_unlocked (trace : List BurnStep) :
    countBurns 1 trace <= 1 /\ allBurnsSafe 1 trace := by
  induction trace with
  | nil =>
    unfold countBurns allBurnsSafe
    exact And.intro (by omega) True.intro
  | cons s rest ih =>
    unfold countBurns allBurnsSafe
    dsimp only
    by_cases hok : burnStepOk 1 s = 1
    . have hpre := (burn_allowed_iff 1 s.tgt s.cgen s.lcgen s.dep s.ldep
                      s.now s.dl s.lok s.fro s.qs s.vb s.va
                      (by unfold inFix61; omega) s.h2 s.h3 s.h4 s.h5 s.h6 s.h7 s.h8
                      s.h9 s.h10 s.h11 s.h12 s.h13).mp hok
      have hsp : os_ui_proto_sm_os_ui_psm_burn_next_spent_typed 1 1 = 0 := by
        unfold os_ui_proto_sm_os_ui_psm_burn_next_spent_typed; rw [w1]; decide
      have hrest := burn_trace_from_spent rest
      rw [hok, hsp]
      have h1eq1 : (1 : Int) = 1 := rfl
      rw [ite_eq_left h1eq1]
      refine And.intro (by rw [hrest.1]; omega) (And.intro ?_ hrest.2)
      intro _
      exact (And.intro (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((And.intro (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((And.intro (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((And.intro (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))
    . have hok0 : burnStepOk 1 s = 0 := by
        unfold burnStepOk os_ui_proto_sm_os_ui_psm_burn_allowed_typed at hok |-
        rw [dite_10_eq_0]; intro ht
        exact hok ((dite_10_eq_1).mpr ht)
      have hkeep : os_ui_proto_sm_os_ui_psm_burn_next_spent_typed 1 0 = 1 := by
        unfold os_ui_proto_sm_os_ui_psm_burn_next_spent_typed; rw [w0, w1]; decide
      rw [hok0, hkeep]
      have h0ne1 : Not ((0 : Int) = 1) := by omega
      rw [ite_eq_right h0ne1, Nat.zero_add]
      exact And.intro ih.1 (And.intro (fun h => absurd h h0ne1) ih.2)

-- Multi-step trace theorem 9: once spent (unused = 0), across ANY future List BurnStep
-- (arbitrary future display epochs, consumer generations, timestamps, and version words),
-- ZERO burns ever succeed.
theorem burn_trace_spent_never_reburns (trace : List BurnStep) :
    countBurns 0 trace = 0 :=
  (burn_trace_from_spent trace).1

end OsUiProtoSmSafety

-- ===========================================================================
-- Mandatory #print axioms audit for every public theorem (53 theorems)
-- ===========================================================================
#print axioms OsUiProtoSmSafety.xfer_resv_cap_formula
#print axioms OsUiProtoSmSafety.xfer_reserve_ok_frame_iff
#print axioms OsUiProtoSmSafety.xfer_reserve_ok_audio_iff
#print axioms OsUiProtoSmSafety.xfer_reserve_rejects_bad_purpose_or_quota
#print axioms OsUiProtoSmSafety.xfer_reserve_audio_rejects_oversize_or_staging_overflow
#print axioms OsUiProtoSmSafety.xfer_reserve_frame_requires_surface_credit
#print axioms OsUiProtoSmSafety.xfer_detach_ok_iff
#print axioms OsUiProtoSmSafety.xfer_next_token_detach_iff
#print axioms OsUiProtoSmSafety.xfer_next_token_single_detach
#print axioms OsUiProtoSmSafety.xfer_next_token_retired_never_detaches
#print axioms OsUiProtoSmSafety.xfer_next_state_fail_always_scrubs
#print axioms OsUiProtoSmSafety.xfer_next_state_terminal_absorbing
#print axioms OsUiProtoSmSafety.xfer_next_state_in_range
#print axioms OsUiProtoSmSafety.xfer_outbound_admit_iff
#print axioms OsUiProtoSmSafety.xfer_outbound_noninterference
#print axioms OsUiProtoSmSafety.xfer_outbound_rejects_full_slots_or_cap
#print axioms OsUiProtoSmSafety.seq_is_even_iff
#print axioms OsUiProtoSmSafety.seq_begin_write_even_to_odd
#print axioms OsUiProtoSmSafety.seq_end_write_odd_to_even
#print axioms OsUiProtoSmSafety.seq_end_published_iff
#print axioms OsUiProtoSmSafety.seq_write_roundtrip_advances_by_two
#print axioms OsUiProtoSmSafety.seq_reader_accept_iff
#print axioms OsUiProtoSmSafety.seq_reader_rejects_torn_or_odd
#print axioms OsUiProtoSmSafety.seq_reader_rejects_unpublished_or_stale_tag
#print axioms OsUiProtoSmSafety.dag_rank_iff
#print axioms OsUiProtoSmSafety.dag_rank_bounds
#print axioms OsUiProtoSmSafety.dag_acquire_ok_iff
#print axioms OsUiProtoSmSafety.dag_acquire_blocks_when_hal_held
#print axioms OsUiProtoSmSafety.dag_acquire_strict_order
#print axioms OsUiProtoSmSafety.dag_permit_is_innermost_leaf
#print axioms OsUiProtoSmSafety.dag_hal_exception_ok_iff
#print axioms OsUiProtoSmSafety.dag_hal_exception_blocks_non_permit_and_post_acquire
#print axioms OsUiProtoSmSafety.ver_is_stable_iff
#print axioms OsUiProtoSmSafety.ver_snapshot_ok_iff
#print axioms OsUiProtoSmSafety.ver_next_begin_update_to_updating
#print axioms OsUiProtoSmSafety.ver_next_publish_or_recover_to_stable
#print axioms OsUiProtoSmSafety.ver_next_crash_stall_preserves_updating
#print axioms OsUiProtoSmSafety.ver_next_monotone
#print axioms OsUiProtoSmSafety.burn_allowed_iff
#print axioms OsUiProtoSmSafety.burn_blocked_by_fence_or_stale_or_updating
#print axioms OsUiProtoSmSafety.burn_blocked_by_non_running_qstates
#print axioms OsUiProtoSmSafety.burn_next_spent_permanent
#print axioms OsUiProtoSmSafety.xfer_trace_scrub_terminal
#print axioms OsUiProtoSmSafety.xfer_trace_no_double_detach
#print axioms OsUiProtoSmSafety.seqlock_trace_monotone_gen
#print axioms OsUiProtoSmSafety.seqlock_no_torn_or_stale_accept
#print axioms OsUiProtoSmSafety.seqlock_trace_write_step_advances_gen
#print axioms OsUiProtoSmSafety.seqlock_trace_pre_post_snapshot_rejects_write
#print axioms OsUiProtoSmSafety.dag_no_cycle
#print axioms OsUiProtoSmSafety.dag_hal_trace_no_followup
#print axioms OsUiProtoSmSafety.ver_trace_updating_blocks_burn
#print axioms OsUiProtoSmSafety.burn_trace_single_use_and_unlocked
#print axioms OsUiProtoSmSafety.burn_trace_spent_never_reburns
