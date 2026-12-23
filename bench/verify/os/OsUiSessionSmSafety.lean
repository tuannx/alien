-- @alien-proof: extracted
/-
  OsUiSessionSmSafety: universal Lean 4.36.0 safety and multi-step inductive trace theorems for the
  AlienOS Desktop Shell session security state machine (boot nonce gate, re-boot token and sticky
  framed_ro monotonicity, host-authenticated monotonic clock, honest 2-step presentation handoff,
  Root 6 overlay exposure delay, framed_ro authority refusal, and SAK immediate teardown).
  Proved directly over the mechanically extracted kernel OsUiSessionSmExtracted (generated from
  lib/os/ui_session_sm.aln by build/alien-lean).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsUiSessionSmExtracted

open AlienPrelude
open OsUiSessionSmExtracted

namespace OsUiSessionSmSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- 61-bit signed fixnum range matching Alien runtime tagged fixnums.
def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

def SSM_MAX_ID : Int := 4503599627370495
def SSM_NONCE_MIN_LEN : Int := 64
def SSM_NONCE_MAX_LEN : Int := 524288
def SSM_EXPOSURE_DELAY_MS : Int := 400
def SSM_WATCHDOG_GAP_MS : Int := 1000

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

private theorem pred_01 (p : Prop) [Decidable p] :
    (if _ : p then (1 : Int) else 0) = 0 \/ (if _ : p then (1 : Int) else 0) = 1 := by
  by_cases h : p
  . right; exact dite_eq_left h
  . left; exact dite_eq_right h

private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w4 : aFxWrap 4 = 4 := rfl
private theorem w5 : aFxWrap 5 = 5 := rfl
private theorem w48 : aFxWrap 48 = 48 := rfl
private theorem w57 : aFxWrap 57 = 57 := rfl
private theorem w64 : aFxWrap 64 = 64 := rfl
private theorem w97 : aFxWrap 97 = 97 := rfl
private theorem w102 : aFxWrap 102 = 102 := rfl
private theorem w400 : aFxWrap 400 = 400 := rfl
private theorem w1000 : aFxWrap 1000 = 1000 := rfl
private theorem w524288 : aFxWrap 524288 = 524288 := rfl
private theorem wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl

private theorem wrap_01_eq_1 {x : Int} (h : x = 0 \/ x = 1) : aFxWrap x = 1 <-> x = 1 := by
  rcases h with rfl | rfl
  . rw [w0]
  . rw [w1]

private theorem wrap_01_eq_0 {x : Int} (h : x = 0 \/ x = 1) : aFxWrap x = 0 <-> x = 0 := by
  rcases h with rfl | rfl
  . rw [w0]
  . rw [w1]

private theorem id_ok_01 (x : Int) :
    os_ui_session_sm_os_ui_ssm_id_ok_typed x = 0 \/ os_ui_session_sm_os_ui_ssm_id_ok_typed x = 1 :=
  pred_01 _

private theorem ts_ok_01 (x : Int) :
    os_ui_session_sm_os_ui_ssm_ts_ok_typed x = 0 \/ os_ui_session_sm_os_ui_ssm_ts_ok_typed x = 1 :=
  pred_01 _

private theorem flag_p_01 (x : Int) :
    os_ui_session_sm_os_ui_ssm_flag_p_typed x = 0 \/ os_ui_session_sm_os_ui_ssm_flag_p_typed x = 1 :=
  pred_01 _

private theorem fenced_01 (a b c : Int) :
    os_ui_session_sm_os_ui_ssm_fenced_p_typed a b c = 0 \/
    os_ui_session_sm_os_ui_ssm_fenced_p_typed a b c = 1 := by
  unfold os_ui_session_sm_os_ui_ssm_fenced_p_typed
  split
  . left; rfl
  . right; rfl

private theorem present_match_01 (a b c d e : Int) :
    os_ui_session_sm_os_ui_ssm_present_match_p_typed a b c d e = 0 \/
    os_ui_session_sm_os_ui_ssm_present_match_p_typed a b c d e = 1 :=
  pred_01 _

private theorem clock_ok_01 (a b c d : Int) :
    os_ui_session_sm_os_ui_ssm_clock_ok_typed a b c d = 0 \/
    os_ui_session_sm_os_ui_ssm_clock_ok_typed a b c d = 1 :=
  pred_01 _

-- ===========================================================================
-- Section A: Core Scalar Predicates & Host Handle Namespace (7)
-- ===========================================================================

theorem id_ok_iff (x : Int) (h : inFix61 x) :
    os_ui_session_sm_os_ui_ssm_id_ok_typed x = 1 <-> (1 <= x /\ x <= SSM_MAX_ID) := by
  unfold os_ui_session_sm_os_ui_ssm_id_ok_typed SSM_MAX_ID
  rw [aFxWrap_of_inFix61 h, w1, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem ts_ok_iff (x : Int) (h : inFix61 x) :
    os_ui_session_sm_os_ui_ssm_ts_ok_typed x = 1 <-> (0 <= x /\ x <= SSM_MAX_ID) := by
  unfold os_ui_session_sm_os_ui_ssm_ts_ok_typed SSM_MAX_ID
  rw [aFxWrap_of_inFix61 h, w0, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem flag_p_iff (v : Int) (h : inFix61 v) :
    os_ui_session_sm_os_ui_ssm_flag_p_typed v = 1 <-> (v = 0 \/ v = 1) := by
  unfold os_ui_session_sm_os_ui_ssm_flag_p_typed
  rw [aFxWrap_of_inFix61 h, w0, w1, dite_10_eq_1]
  simp only [Bool.or_eq_true, decide_eq_true_eq]

theorem hex_lower_p_iff (b : Int) (h : inFix61 b) :
    os_ui_session_sm_os_ui_ssm_hex_lower_p_typed b = 1 <->
    ((48 <= b /\ b <= 57) \/ (97 <= b /\ b <= 102)) := by
  unfold os_ui_session_sm_os_ui_ssm_hex_lower_p_typed
  rw [aFxWrap_of_inFix61 h, w48, w57, w97, w102, dite_10_eq_1]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem hex_lower_rejects_uppercase (b : Int) (h : inFix61 b) (hup : 65 <= b /\ b <= 70) :
    os_ui_session_sm_os_ui_ssm_hex_lower_p_typed b = 0 := by
  have hiff := hex_lower_p_iff b h
  unfold os_ui_session_sm_os_ui_ssm_hex_lower_p_typed at hiff ⊢
  split
  . rename_i hc; rw [dite_eq_left hc] at hiff; have hres := hiff.mp rfl; omega
  . rfl

theorem host_handle_ok_requires_id_and_odd (hid : Int) (h : inFix61 hid) :
    os_ui_session_sm_os_ui_ssm_host_handle_ok_typed hid = 1 ->
    (1 <= hid /\ hid <= SSM_MAX_ID /\ aFxWrap (aFxAndInt hid 1) = 1) := by
  unfold os_ui_session_sm_os_ui_ssm_host_handle_ok_typed
  rw [dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [w1, wrap_01_eq_1 (id_ok_01 hid), id_ok_iff hid h]
  intro ⟨⟨h1, h2⟩, h3⟩
  exact ⟨h1, h2, h3⟩

theorem host_handle_rejects_zero_or_neg (hid : Int) (h : inFix61 hid) (hle : hid <= 0) :
    os_ui_session_sm_os_ui_ssm_host_handle_ok_typed hid = 0 := by
  unfold os_ui_session_sm_os_ui_ssm_host_handle_ok_typed
  rw [dite_10_eq_0]
  intro hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [w1, wrap_01_eq_1 (id_ok_01 hid), id_ok_iff hid h] at hc
  omega

-- ===========================================================================
-- Section B: Boot Nonce, Re-Boot, Sticky framed_ro & Indicator Preservation (12)
-- ===========================================================================

theorem boot_nonce_ok_iff (nlen hex diff : Int)
    (h1 : inFix61 nlen) (h2 : inFix61 hex) (h3 : inFix61 diff) :
    os_ui_session_sm_os_ui_ssm_boot_nonce_ok_typed nlen hex diff = 1 <->
    (SSM_NONCE_MIN_LEN <= nlen /\ nlen <= SSM_NONCE_MAX_LEN /\ hex = 1 /\ diff = 1) := by
  unfold os_ui_session_sm_os_ui_ssm_boot_nonce_ok_typed SSM_NONCE_MIN_LEN SSM_NONCE_MAX_LEN
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      w64, w524288, w1, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  . intro ⟨⟨⟨hge, hle⟩, hh⟩, hd⟩; exact ⟨hge, hle, hh, hd⟩
  . intro ⟨hge, hle, hh, hd⟩; exact ⟨⟨⟨hge, hle⟩, hh⟩, hd⟩

theorem boot_nonce_rejects_short (nlen hex diff : Int)
    (h1 : inFix61 nlen) (h2 : inFix61 hex) (h3 : inFix61 diff) (hshort : nlen < 64) :
    os_ui_session_sm_os_ui_ssm_boot_nonce_ok_typed nlen hex diff = 0 := by
  have hiff := boot_nonce_ok_iff nlen hex diff h1 h2 h3
  unfold SSM_NONCE_MIN_LEN at hiff
  unfold os_ui_session_sm_os_ui_ssm_boot_nonce_ok_typed at hiff ⊢
  split
  . rename_i hc; rw [dite_eq_left hc] at hiff; have hres := hiff.mp rfl; omega
  . rfl

theorem boot_nonce_rejects_non_hex_or_constant (nlen hex diff : Int)
    (h1 : inFix61 nlen) (h2 : inFix61 hex) (h3 : inFix61 diff)
    (hbad : hex ≠ 1 \/ diff ≠ 1) :
    os_ui_session_sm_os_ui_ssm_boot_nonce_ok_typed nlen hex diff = 0 := by
  have hiff := boot_nonce_ok_iff nlen hex diff h1 h2 h3
  unfold os_ui_session_sm_os_ui_ssm_boot_nonce_ok_typed at hiff ⊢
  split
  . rename_i hc; rw [dite_eq_left hc] at hiff; have hres := hiff.mp rfl; omega
  . rfl

theorem boot_ok_fresh_iff (bid pbid now pnow nok tok live : Int)
    (h1 : inFix61 bid) (h2 : inFix61 now) (h3 : inFix61 nok)
    (h4 : inFix61 tok) (h5 : inFix61 live) :
    os_ui_session_sm_os_ui_ssm_boot_ok_typed 0 bid pbid now pnow nok tok live = 1 <->
    (1 <= bid /\ bid <= SSM_MAX_ID /\ 0 <= now /\ now <= SSM_MAX_ID /\
     nok = 1 /\ (tok = 0 \/ tok = 1) /\ (live = 0 \/ live = 1)) := by
  unfold os_ui_session_sm_os_ui_ssm_boot_ok_typed
  have h0f : inFix61 0 := by unfold inFix61; omega
  rw [aFxWrap_of_inFix61 h3, w0, w1]
  by_cases hc :
      (if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed 0) = 1 then
        if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_id_ok_typed bid) = 1 then
          if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_ts_ok_typed now) = 1 then
            if _h : nok = 1 then
              if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed tok) = 1 then
                decide (aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed live) = 1)
              else false
            else false
          else false
        else false
      else false) = true
  . rw [dite_eq_left hc, dite_eq_left (rfl : (0 : Int) = 0)]
    simp only [dite_bool_true_iff, decide_eq_true_eq] at hc
    rw [wrap_01_eq_1 (flag_p_01 0), wrap_01_eq_1 (id_ok_01 bid),
        wrap_01_eq_1 (ts_ok_01 now), wrap_01_eq_1 (flag_p_01 tok),
        wrap_01_eq_1 (flag_p_01 live),
        flag_p_iff 0 h0f, id_ok_iff bid h1, ts_ok_iff now h2,
        flag_p_iff tok h4, flag_p_iff live h5] at hc
    exact ⟨fun _ => ⟨hc.2.1.1, hc.2.1.2, hc.2.2.1.1, hc.2.2.1.2, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩, fun _ => rfl⟩
  . rw [dite_eq_right hc]
    simp only [dite_bool_true_iff, decide_eq_true_eq] at hc
    rw [wrap_01_eq_1 (flag_p_01 0), wrap_01_eq_1 (id_ok_01 bid),
        wrap_01_eq_1 (ts_ok_01 now), wrap_01_eq_1 (flag_p_01 tok),
        wrap_01_eq_1 (flag_p_01 live),
        flag_p_iff 0 h0f, id_ok_iff bid h1, ts_ok_iff now h2,
        flag_p_iff tok h4, flag_p_iff live h5] at hc
    exact ⟨fun h01 => absurd h01 (by omega),
           fun ⟨hb1, hb2, hn1, hn2, hnok, htok, hlive⟩ =>
             absurd ⟨Or.inl rfl, ⟨hb1, hb2⟩, ⟨hn1, hn2⟩, hnok, htok, hlive⟩ hc⟩

theorem boot_ok_reboot_requires_token_and_monotonic_clock (bid pbid now pnow nok tok live : Int)
    (h1 : inFix61 bid) (h2 : inFix61 pbid) (h3 : inFix61 now) (h4 : inFix61 pnow)
    (h5 : inFix61 nok) (h6 : inFix61 tok) (h7 : inFix61 live) :
    os_ui_session_sm_os_ui_ssm_boot_ok_typed 1 bid pbid now pnow nok tok live = 1 ->
    (tok = 1 /\ 0 <= pnow /\ pnow <= now /\ now <= SSM_MAX_ID /\ nok = 1) := by
  unfold os_ui_session_sm_os_ui_ssm_boot_ok_typed
  have h1f : inFix61 1 := by unfold inFix61; omega
  rw [aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
      aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, w0, w1]
  by_cases houter :
      (if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed 1) = 1 then
        if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_id_ok_typed bid) = 1 then
          if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_ts_ok_typed now) = 1 then
            if _h : nok = 1 then
              if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed tok) = 1 then
                decide (aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed live) = 1)
              else false
            else false
          else false
        else false
      else false) = true
  . rw [dite_eq_left houter, dite_eq_right (by omega : Not ((1 : Int) = 0)), dite_10_eq_1]
    simp only [dite_bool_true_iff, decide_eq_true_eq] at houter ⊢
    rw [wrap_01_eq_1 (ts_ok_01 now), ts_ok_iff now h3] at houter
    rw [wrap_01_eq_1 (ts_ok_01 pnow), ts_ok_iff pnow h4]
    intro ⟨htok, ⟨hp1, _⟩, hge, _⟩
    exact ⟨htok, hp1, hge, houter.2.2.1.2, houter.2.2.2.1⟩
  . rw [dite_eq_right houter]; intro h01; exact absurd h01 (by omega)

theorem boot_ok_reboot_live_requires_strict_boot_id (bid pbid now pnow nok tok : Int)
    (h1 : inFix61 bid) (h2 : inFix61 pbid) (h3 : inFix61 now) (h4 : inFix61 pnow)
    (h5 : inFix61 nok) (h6 : inFix61 tok) :
    os_ui_session_sm_os_ui_ssm_boot_ok_typed 1 bid pbid now pnow nok tok 1 = 1 ->
    (1 <= pbid /\ pbid < bid /\ bid <= SSM_MAX_ID) := by
  unfold os_ui_session_sm_os_ui_ssm_boot_ok_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2,
      aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_of_inFix61 h6, w0, w1]
  by_cases houter :
      (if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed 1) = 1 then
        if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_id_ok_typed bid) = 1 then
          if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_ts_ok_typed now) = 1 then
            if _h : nok = 1 then
              if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed tok) = 1 then
                decide (aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed 1) = 1)
              else false
            else false
          else false
        else false
      else false) = true
  . rw [dite_eq_left houter, dite_eq_right (by omega : Not ((1 : Int) = 0)), dite_10_eq_1]
    simp only [dite_bool_true_iff, decide_eq_true_eq] at houter ⊢
    rw [wrap_01_eq_1 (id_ok_01 bid), id_ok_iff bid h1] at houter
    intro ⟨_, _, _, hlive⟩
    rw [dite_eq_right (by omega : Not ((1 : Int) = 0))] at hlive
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlive
    rw [wrap_01_eq_1 (id_ok_01 pbid), id_ok_iff pbid h2] at hlive
    exact ⟨hlive.1.1, hlive.2, houter.2.1.2⟩
  . rw [dite_eq_right houter]; intro h01; exact absurd h01 (by omega)

theorem boot_ok_rejects_bad_nonce (already bid pbid now pnow nok tok live : Int)
    (h5 : inFix61 nok) (hbad : nok ≠ 1) :
    os_ui_session_sm_os_ui_ssm_boot_ok_typed already bid pbid now pnow nok tok live = 0 := by
  unfold os_ui_session_sm_os_ui_ssm_boot_ok_typed
  rw [aFxWrap_of_inFix61 h5, w1]
  by_cases houter :
      (if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed already) = 1 then
        if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_id_ok_typed bid) = 1 then
          if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_ts_ok_typed now) = 1 then
            if _h : nok = 1 then
              if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed tok) = 1 then
                decide (aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed live) = 1)
              else false
            else false
          else false
        else false
      else false) = true
  . simp only [dite_bool_true_iff, decide_eq_true_eq] at houter
    exact absurd houter.2.2.2.1 hbad
  . exact dite_eq_right houter

theorem next_framed_ro_sticky_monotone (req : Int) :
    os_ui_session_sm_os_ui_ssm_next_framed_ro_typed 1 1 req = 1 := by
  unfold os_ui_session_sm_os_ui_ssm_next_framed_ro_typed
  rw [w1, dite_10_eq_1]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; exact ⟨trivial, trivial⟩

theorem next_framed_ro_latches_on_req (already prev : Int) :
    os_ui_session_sm_os_ui_ssm_next_framed_ro_typed already prev 1 = 1 := by
  unfold os_ui_session_sm_os_ui_ssm_next_framed_ro_typed
  rw [w1, dite_10_eq_1]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  right; trivial

theorem boot_next_handoff_none_when_framed :
    os_ui_session_sm_os_ui_ssm_boot_next_handoff_typed 1 = 0 := by
  rfl

theorem boot_next_handoff_lock_when_unframed :
    os_ui_session_sm_os_ui_ssm_boot_next_handoff_typed 0 = 1 := by
  rfl

theorem boot_preserve_ind_sticky_on_reboot (media : Int) :
    os_ui_session_sm_os_ui_ssm_boot_preserve_ind_typed 1 1 media = 1 := by
  unfold os_ui_session_sm_os_ui_ssm_boot_preserve_ind_typed
  rw [w1, dite_10_eq_1]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; exact ⟨trivial, trivial⟩

-- ===========================================================================
-- Section C: Host-Authenticated Monotonic Clock Guard (6)
-- ===========================================================================

theorem clock_ok_iff (tok cur req wall : Int)
    (h1 : inFix61 tok) (h2 : inFix61 cur) (h3 : inFix61 req) (h4 : inFix61 wall) :
    os_ui_session_sm_os_ui_ssm_clock_ok_typed tok cur req wall = 1 <->
    (tok = 1 /\ 0 <= cur /\ cur <= req /\ req <= SSM_MAX_ID /\ 0 <= wall /\ wall <= SSM_MAX_ID) := by
  unfold os_ui_session_sm_os_ui_ssm_clock_ok_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      w1, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  rw [wrap_01_eq_1 (ts_ok_01 cur), wrap_01_eq_1 (ts_ok_01 req), wrap_01_eq_1 (ts_ok_01 wall),
      ts_ok_iff cur h2, ts_ok_iff req h3, ts_ok_iff wall h4]
  constructor
  . intro ⟨ht, ⟨hc1, _⟩, ⟨_, hr2⟩, ⟨hw1, hw2⟩, hge⟩
    exact ⟨ht, hc1, hge, hr2, hw1, hw2⟩
  . intro ⟨ht, hc1, hle, hr2, hw1, hw2⟩
    exact ⟨ht, ⟨hc1, by omega⟩, ⟨by omega, hr2⟩, ⟨hw1, hw2⟩, by omega⟩

theorem clock_ok_rejects_untrusted_envelope (tok cur req wall : Int)
    (h1 : inFix61 tok) (h2 : inFix61 cur) (h3 : inFix61 req) (h4 : inFix61 wall)
    (huntrusted : tok ≠ 1) :
    os_ui_session_sm_os_ui_ssm_clock_ok_typed tok cur req wall = 0 := by
  rcases clock_ok_01 tok cur req wall with h0 | h1v
  . exact h0
  . have hc := (clock_ok_iff tok cur req wall h1 h2 h3 h4).mp h1v
    exact absurd hc.1 huntrusted

theorem clock_ok_rejects_rewind (tok cur req wall : Int)
    (h1 : inFix61 tok) (h2 : inFix61 cur) (h3 : inFix61 req) (h4 : inFix61 wall)
    (hrew : req < cur) :
    os_ui_session_sm_os_ui_ssm_clock_ok_typed tok cur req wall = 0 := by
  rcases clock_ok_01 tok cur req wall with h0 | h1v
  . exact h0
  . have hc := (clock_ok_iff tok cur req wall h1 h2 h3 h4).mp h1v
    omega

theorem clock_next_now_monotonic (tok cur req : Int)
    (h1 : inFix61 tok) (h2 : inFix61 cur) (h3 : inFix61 req) :
    cur <= os_ui_session_sm_os_ui_ssm_clock_next_now_typed tok cur req := by
  unfold os_ui_session_sm_os_ui_ssm_clock_next_now_typed
  split
  . rename_i hc
    rw [w1, wrap_01_eq_1 (clock_ok_01 tok cur req req)] at hc
    have hok := (clock_ok_iff tok cur req req h1 h2 h3 h3).mp hc
    omega
  . omega

theorem clock_next_now_untrusted_unchanged (tok cur req : Int)
    (h1 : inFix61 tok) (h2 : inFix61 cur) (h3 : inFix61 req)
    (huntrusted : tok ≠ 1) :
    os_ui_session_sm_os_ui_ssm_clock_next_now_typed tok cur req = cur := by
  unfold os_ui_session_sm_os_ui_ssm_clock_next_now_typed
  have h0 := clock_ok_rejects_untrusted_envelope tok cur req req h1 h2 h3 h3 huntrusted
  split
  . rename_i hc
    rw [h0, w0, w1] at hc
    exact absurd hc (by omega)
  . rfl

theorem clock_next_now_advances_when_valid (cur req : Int)
    (h2 : inFix61 cur) (h3 : inFix61 req)
    (hlo : 0 <= cur) (hle : cur <= req) (hhi : req <= SSM_MAX_ID) :
    os_ui_session_sm_os_ui_ssm_clock_next_now_typed 1 cur req = req := by
  unfold os_ui_session_sm_os_ui_ssm_clock_next_now_typed
  have h1f : inFix61 1 := by unfold inFix61; omega
  have hok : os_ui_session_sm_os_ui_ssm_clock_ok_typed 1 cur req req = 1 :=
    (clock_ok_iff 1 cur req req h1f h2 h3 h3).mpr ⟨rfl, hlo, hle, hhi, by omega, hhi⟩
  split
  . rfl
  . rename_i hnc
    rw [hok, w1] at hnc
    exact absurd rfl hnc

-- ===========================================================================
-- Section D: Session Fencing, framed_ro Authority Refusal & Unlock Gate (9)
-- ===========================================================================

theorem fenced_p_iff (framed lk quar : Int)
    (h1 : inFix61 framed) (h2 : inFix61 lk) (h3 : inFix61 quar) :
    os_ui_session_sm_os_ui_ssm_fenced_p_typed framed lk quar = 0 <->
    (framed = 0 /\ lk = 1 /\ quar = 0) := by
  unfold os_ui_session_sm_os_ui_ssm_fenced_p_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w0, w1]
  split
  . rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨fun _ => ⟨hc.1.1, hc.1.2, hc.2⟩, fun _ => rfl⟩
  . rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨fun h10 => absurd h10 (by omega), fun ⟨hf, hl, hq⟩ => absurd ⟨⟨hf, hl⟩, hq⟩ hc⟩

theorem fenced_when_framed_locked_or_quarantined (framed lk quar : Int)
    (h1 : inFix61 framed) (h2 : inFix61 lk) (h3 : inFix61 quar)
    (hbad : framed ≠ 0 \/ lk ≠ 1 \/ quar ≠ 0) :
    os_ui_session_sm_os_ui_ssm_fenced_p_typed framed lk quar = 1 := by
  rcases fenced_01 framed lk quar with h0 | h1v
  . have hc := (fenced_p_iff framed lk quar h1 h2 h3).mp h0
    rcases hbad with hf | hl | hq
    . exact absurd hc.1 hf
    . exact absurd hc.2.1 hl
    . exact absurd hc.2.2 hq
  . exact h1v

theorem unlocked_live_p_iff (framed lk quar pend : Int)
    (h1 : inFix61 framed) (h2 : inFix61 lk) (h3 : inFix61 quar) (h4 : inFix61 pend) :
    os_ui_session_sm_os_ui_ssm_unlocked_live_p_typed framed lk quar pend = 1 <->
    (framed = 0 /\ lk = 1 /\ quar = 0 /\ pend = 0) := by
  unfold os_ui_session_sm_os_ui_ssm_unlocked_live_p_typed
  rw [aFxWrap_of_inFix61 h4, w0, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [wrap_01_eq_0 (fenced_01 framed lk quar), fenced_p_iff framed lk quar h1 h2 h3]
  constructor
  . intro ⟨⟨hf, hl, hq⟩, hp⟩; exact ⟨hf, hl, hq, hp⟩
  . intro ⟨hf, hl, hq, hp⟩; exact ⟨⟨hf, hl, hq⟩, hp⟩

theorem unlocked_live_requires_unfenced_and_no_handoff (framed lk quar pend : Int)
    (h1 : inFix61 framed) (h2 : inFix61 lk) (h3 : inFix61 quar) (h4 : inFix61 pend)
    (hbad : framed ≠ 0 \/ lk ≠ 1 \/ quar ≠ 0 \/ pend ≠ 0) :
    os_ui_session_sm_os_ui_ssm_unlocked_live_p_typed framed lk quar pend = 0 := by
  have hiff := unlocked_live_p_iff framed lk quar pend h1 h2 h3 h4
  unfold os_ui_session_sm_os_ui_ssm_unlocked_live_p_typed at hiff ⊢
  split
  . rename_i hc; rw [dite_eq_left hc] at hiff; have hres := hiff.mp rfl
    rcases hbad with hf | hl | hq | hp
    . exact absurd hres.1 hf
    . exact absurd hres.2.1 hl
    . exact absurd hres.2.2.1 hq
    . exact absurd hres.2.2.2 hp
  . rfl

theorem host_op_allowed_framed_refuses_authority_mutation (op : Int)
    (h1 : inFix61 op) (hmut : op = 3 \/ op = 4 \/ op = 5) :
    os_ui_session_sm_os_ui_ssm_host_op_allowed_typed 1 op = 0 := by
  unfold os_ui_session_sm_os_ui_ssm_host_op_allowed_typed
  rw [aFxWrap_of_inFix61 h1, w0, w1, w2, w5]
  split
  . rw [dite_eq_right (by omega : Not ((1 : Int) = 0)), dite_10_eq_0]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  . rfl

theorem host_op_allowed_framed_permits_visibility_and_present (op : Int)
    (hro : op = 1 \/ op = 2) :
    os_ui_session_sm_os_ui_ssm_host_op_allowed_typed 1 op = 1 := by
  rcases hro with rfl | rfl <;> rfl

theorem host_op_allowed_unframed_permits_all_valid (op : Int)
    (h1 : inFix61 op) (hdom : 1 <= op /\ op <= 5) :
    os_ui_session_sm_os_ui_ssm_host_op_allowed_typed 0 op = 1 := by
  unfold os_ui_session_sm_os_ui_ssm_host_op_allowed_typed
  rw [aFxWrap_of_inFix61 h1, w0, w1, w5]
  rw [dite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hdom)]
  exact dite_eq_left rfl

theorem unlock_begin_ok_iff (framed quar lk live : Int)
    (h1 : inFix61 framed) (h2 : inFix61 quar) (h3 : inFix61 lk) (h4 : inFix61 live) :
    os_ui_session_sm_os_ui_ssm_unlock_begin_ok_typed framed quar lk live = 1 <->
    (framed = 0 /\ quar = 0 /\ (lk = 0 \/ lk = 2) /\ live = 1) := by
  unfold os_ui_session_sm_os_ui_ssm_unlock_begin_ok_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
      w0, w1, w2, dite_10_eq_1]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  . intro ⟨⟨⟨hf, hq⟩, hl⟩, hlv⟩; exact ⟨hf, hq, hl, hlv⟩
  . intro ⟨hf, hq, hl, hlv⟩; exact ⟨⟨⟨hf, hq⟩, hl⟩, hlv⟩

theorem unlock_begin_refuses_framed_or_quarantined_or_unready (framed quar lk live : Int)
    (h1 : inFix61 framed) (h2 : inFix61 quar) (h3 : inFix61 lk) (h4 : inFix61 live)
    (hbad : framed ≠ 0 \/ quar ≠ 0 \/ (lk ≠ 0 /\ lk ≠ 2) \/ live ≠ 1) :
    os_ui_session_sm_os_ui_ssm_unlock_begin_ok_typed framed quar lk live = 0 := by
  have hiff := unlock_begin_ok_iff framed quar lk live h1 h2 h3 h4
  unfold os_ui_session_sm_os_ui_ssm_unlock_begin_ok_typed at hiff ⊢
  split
  . rename_i hc; rw [dite_eq_left hc] at hiff; have hres := hiff.mp rfl
    rcases hbad with hf | hq | hl | hlv
    . exact absurd hres.1 hf
    . exact absurd hres.2.1 hq
    . rcases hres.2.2.1 with h0 | h2
      . exact absurd h0 hl.1
      . exact absurd h2 hl.2
    . exact absurd hres.2.2.2 hlv
  . rfl

-- ===========================================================================
-- Section E: Honest 2-Step Presentation Handoff (9)
-- ===========================================================================

theorem present_match_p_iff (ver sub hsub ag hag : Int)
    (h1 : inFix61 ver) (h2 : inFix61 sub) (h3 : inFix61 hsub) (h4 : inFix61 ag) (h5 : inFix61 hag) :
    os_ui_session_sm_os_ui_ssm_present_match_p_typed ver sub hsub ag hag = 1 <->
    (ver = 1 /\ 1 <= sub /\ sub <= SSM_MAX_ID /\ sub = hsub /\
     1 <= ag /\ ag <= SSM_MAX_ID /\ ag = hag) := by
  unfold os_ui_session_sm_os_ui_ssm_present_match_p_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w1, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  rw [wrap_01_eq_1 (id_ok_01 sub), wrap_01_eq_1 (id_ok_01 ag), id_ok_iff sub h2, id_ok_iff ag h4]
  constructor
  . intro ⟨hv, ⟨hs1, hs2⟩, hse, ⟨ha1, ha2⟩, hae⟩; exact ⟨hv, hs1, hs2, hse, ha1, ha2, hae⟩
  . intro ⟨hv, hs1, hs2, hse, ha1, ha2, hae⟩; exact ⟨hv, ⟨hs1, hs2⟩, hse, ⟨ha1, ha2⟩, hae⟩

theorem handoff_latch_kind_lock_iff (ver sub hsub ag hag fcls pend : Int)
    (h1 : inFix61 ver) (h2 : inFix61 sub) (h3 : inFix61 hsub) (h4 : inFix61 ag)
    (h5 : inFix61 hag) (h6 : inFix61 fcls) (h7 : inFix61 pend) :
    os_ui_session_sm_os_ui_ssm_handoff_latch_kind_typed ver sub hsub ag hag fcls pend = 1 <->
    (ver = 1 /\ 1 <= sub /\ sub <= SSM_MAX_ID /\ sub = hsub /\
     1 <= ag /\ ag <= SSM_MAX_ID /\ ag = hag /\ fcls = 1 /\ pend = 1) := by
  unfold os_ui_session_sm_os_ui_ssm_handoff_latch_kind_typed
  rw [aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, w1, w2]
  split
  . rename_i hm
    rw [wrap_01_eq_1 (present_match_01 ver sub hsub ag hag),
        present_match_p_iff ver sub hsub ag hag h1 h2 h3 h4 h5] at hm
    split
    . rename_i h11
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h11
      exact ⟨fun _ => ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, h11.1, h11.2⟩,
             fun _ => rfl⟩
    . rename_i h11
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h11
      split
      . exact ⟨fun h21 => absurd h21 (by omega), fun ⟨_, _, _, _, _, _, _, hf, hp⟩ => absurd ⟨hf, hp⟩ h11⟩
      . exact ⟨fun h01 => absurd h01 (by omega), fun ⟨_, _, _, _, _, _, _, hf, hp⟩ => absurd ⟨hf, hp⟩ h11⟩
  . rename_i hm
    rw [wrap_01_eq_1 (present_match_01 ver sub hsub ag hag),
        present_match_p_iff ver sub hsub ag hag h1 h2 h3 h4 h5] at hm
    exact ⟨fun h01 => absurd h01 (by omega),
           fun ⟨hv, hs1, hs2, hse, ha1, ha2, hae, _, _⟩ => absurd ⟨hv, hs1, hs2, hse, ha1, ha2, hae⟩ hm⟩

theorem handoff_latch_kind_neutral_iff (ver sub hsub ag hag fcls pend : Int)
    (h1 : inFix61 ver) (h2 : inFix61 sub) (h3 : inFix61 hsub) (h4 : inFix61 ag)
    (h5 : inFix61 hag) (h6 : inFix61 fcls) (h7 : inFix61 pend) :
    os_ui_session_sm_os_ui_ssm_handoff_latch_kind_typed ver sub hsub ag hag fcls pend = 2 <->
    (ver = 1 /\ 1 <= sub /\ sub <= SSM_MAX_ID /\ sub = hsub /\
     1 <= ag /\ ag <= SSM_MAX_ID /\ ag = hag /\ fcls = 2 /\ pend = 2) := by
  unfold os_ui_session_sm_os_ui_ssm_handoff_latch_kind_typed
  rw [aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, w1, w2]
  split
  . rename_i hm
    rw [wrap_01_eq_1 (present_match_01 ver sub hsub ag hag),
        present_match_p_iff ver sub hsub ag hag h1 h2 h3 h4 h5] at hm
    split
    . rename_i h11
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h11
      exact ⟨fun h12 => absurd h12 (by omega), fun ⟨_, _, _, _, _, _, _, hf, _⟩ => by omega⟩
    . split
      . rename_i h22
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h22
        exact ⟨fun _ => ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, h22.1, h22.2⟩,
               fun _ => rfl⟩
      . rename_i h22
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h22
        exact ⟨fun h02 => absurd h02 (by omega), fun ⟨_, _, _, _, _, _, _, hf, hp⟩ => absurd ⟨hf, hp⟩ h22⟩
  . rename_i hm
    rw [wrap_01_eq_1 (present_match_01 ver sub hsub ag hag),
        present_match_p_iff ver sub hsub ag hag h1 h2 h3 h4 h5] at hm
    exact ⟨fun h02 => absurd h02 (by omega),
           fun ⟨hv, hs1, hs2, hse, ha1, ha2, hae, _, _⟩ => absurd ⟨hv, hs1, hs2, hse, ha1, ha2, hae⟩ hm⟩

theorem handoff_latch_rejects_unverified_or_mismatched (ver sub hsub ag hag fcls pend : Int)
    (h1 : inFix61 ver) (h2 : inFix61 sub) (h3 : inFix61 hsub) (h4 : inFix61 ag) (h5 : inFix61 hag)
    (hbad : ver ≠ 1 \/ sub ≠ hsub \/ ag ≠ hag) :
    os_ui_session_sm_os_ui_ssm_handoff_latch_kind_typed ver sub hsub ag hag fcls pend = 0 := by
  unfold os_ui_session_sm_os_ui_ssm_handoff_latch_kind_typed
  split
  . rename_i hm
    rw [w1, wrap_01_eq_1 (present_match_01 ver sub hsub ag hag),
        present_match_p_iff ver sub hsub ag hag h1 h2 h3 h4 h5] at hm
    rcases hbad with hv | hs | ha
    . exact absurd hm.1 hv
    . exact absurd hm.2.2.2.1 hs
    . exact absurd hm.2.2.2.2.2.2 ha
  . rfl

theorem handoff_next_lock_locking_to_locked :
    os_ui_session_sm_os_ui_ssm_handoff_next_lock_typed 3 1 = 2 := by
  rfl

theorem handoff_next_lock_unlocking_to_unlocked :
    os_ui_session_sm_os_ui_ssm_handoff_next_lock_typed 4 2 = 1 := by
  rfl

theorem handoff_next_lock_no_shortcut_without_latch (lk : Int) :
    os_ui_session_sm_os_ui_ssm_handoff_next_lock_typed lk 0 = lk := by
  unfold os_ui_session_sm_os_ui_ssm_handoff_next_lock_typed
  rw [w0, w1, w2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  . rename_i h; omega
  . split
    . rename_i h; omega
    . rfl

theorem handoff_next_pending_clears_on_match :
    os_ui_session_sm_os_ui_ssm_handoff_next_pending_typed 1 1 = 0 /\
    os_ui_session_sm_os_ui_ssm_handoff_next_pending_typed 2 2 = 0 := by
  exact ⟨rfl, rfl⟩

theorem recompose_refuses_lock_handoff_during_neutral :
    os_ui_session_sm_os_ui_ssm_recompose_lock_handoff_ok_typed 2 1 = 0 := by
  rfl

-- ===========================================================================
-- Section F: Root 6 Overlay Exposure Delay & SAK Immediate Teardown (8)
-- ===========================================================================

theorem overlay_action_cancel_allowed_when_active (now la pms pag cag rve pve : Int)
    (h1 : inFix61 now) (hlo : 0 <= now) (hhi : now <= SSM_MAX_ID) :
    os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed 1 1 now la pms pag cag rve pve = 1 := by
  unfold os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed
  have h1f : inFix61 1 := by unfold inFix61; omega
  rw [w1]
  have hts : aFxWrap (os_ui_session_sm_os_ui_ssm_ts_ok_typed now) = 1 := by
    rw [wrap_01_eq_1 (ts_ok_01 now), ts_ok_iff now h1]; exact ⟨hlo, hhi⟩
  have hfl : aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed 1) = 1 := by
    rw [wrap_01_eq_1 (flag_p_01 1), flag_p_iff 1 h1f]; exact Or.inr rfl
  rw [dite_eq_left (by simp only [dite_bool_true_iff, decide_eq_true_eq]; exact ⟨trivial, hts, hfl⟩)]
  exact dite_eq_left rfl

theorem overlay_action_positive_requires_400ms_and_match
    (now la pms pag cag rve pve : Int)
    (h1 : inFix61 now) (h2 : inFix61 la) (h3 : inFix61 pms)
    (h4 : inFix61 pag) (h5 : inFix61 cag) (h6 : inFix61 rve) (h7 : inFix61 pve) :
    os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed 1 0 now la pms pag cag rve pve = 1 ->
    (0 <= now /\ now <= SSM_MAX_ID /\ 0 <= la /\ la <= now /\ now - la <= SSM_WATCHDOG_GAP_MS /\
     1 <= pms /\ pms <= now /\ SSM_EXPOSURE_DELAY_MS <= now - pms /\
     1 <= cag /\ pag = cag /\ 1 <= rve /\ rve = pve) := by
  unfold os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed SSM_WATCHDOG_GAP_MS SSM_EXPOSURE_DELAY_MS
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
      aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7,
      w0, w1, w400, w1000]
  by_cases houter :
      (if _h : (1 : Int) = 1 then
        if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_ts_ok_typed now) = 1 then
          decide (aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed 0) = 1)
        else false
      else false) = true
  . rw [dite_eq_left houter, dite_eq_right (by omega : Not ((0 : Int) = 1)), dite_10_eq_1]
    simp only [dite_bool_true_iff, decide_eq_true_eq] at houter ⊢
    rw [wrap_01_eq_1 (ts_ok_01 now), ts_ok_iff now h1] at houter
    rw [wrap_01_eq_1 (ts_ok_01 la), wrap_01_eq_1 (id_ok_01 pms),
        wrap_01_eq_1 (id_ok_01 cag), wrap_01_eq_1 (id_ok_01 rve),
        ts_ok_iff la h2, id_ok_iff pms h3, id_ok_iff cag h5, id_ok_iff rve h6]
    intro ⟨⟨hla1, hla2⟩, hge_la, hgap, ⟨hp1, hp2⟩, hge_p, hdel, ⟨hc1, _⟩, hpeq, ⟨hr1, _⟩, hveq⟩
    have hsub1 : inFix61 (now - la) := by unfold inFix61 SSM_MAX_ID at *; omega
    have hsub2 : inFix61 (now - pms) := by unfold inFix61 SSM_MAX_ID at *; omega
    unfold aFxSubInt at hgap hdel
    rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 hsub1, aFxWrap_of_inFix61 hsub1] at hgap
    rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 hsub2, aFxWrap_of_inFix61 hsub2] at hdel
    exact ⟨houter.2.1.1, houter.2.1.2, hla1, hge_la, hgap, hp1, hge_p, hdel, hc1, hpeq, hr1, hveq⟩
  . rw [dite_eq_right houter]; intro h01; exact absurd h01 (by omega)

private theorem overlay_action_01 (a1 a2 a3 a4 a5 a6 a7 a8 a9 : Int) :
    os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 = 0 \/
    os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 = 1 := by
  unfold os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed
  by_cases h1 :
      (if _h : aFxWrap a1 = aFxWrap 1 then
        if _h : aFxWrap (os_ui_session_sm_os_ui_ssm_ts_ok_typed a3) = aFxWrap 1 then
          decide (aFxWrap (os_ui_session_sm_os_ui_ssm_flag_p_typed a2) = aFxWrap 1)
        else false
      else false) = true
  . rw [dite_eq_left h1]
    by_cases h2 : aFxWrap a2 = aFxWrap 1
    . rw [dite_eq_left h2]; right; rfl
    . rw [dite_eq_right h2]; exact pred_01 _
  . rw [dite_eq_right h1]; left; rfl

theorem overlay_action_rejects_early_click
    (now la pms pag cag rve pve : Int)
    (h1 : inFix61 now) (h2 : inFix61 la) (h3 : inFix61 pms)
    (h4 : inFix61 pag) (h5 : inFix61 cag) (h6 : inFix61 rve) (h7 : inFix61 pve)
    (hearly : now - pms < 400) :
    os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed 1 0 now la pms pag cag rve pve = 0 := by
  rcases overlay_action_01 1 0 now la pms pag cag rve pve with h0 | h1v
  . exact h0
  . have hres := overlay_action_positive_requires_400ms_and_match now la pms pag cag rve pve h1 h2 h3 h4 h5 h6 h7 h1v
    unfold SSM_EXPOSURE_DELAY_MS at hres; omega

theorem overlay_action_rejects_scheduling_gap
    (now la pms pag cag rve pve : Int)
    (h1 : inFix61 now) (h2 : inFix61 la) (h3 : inFix61 pms)
    (h4 : inFix61 pag) (h5 : inFix61 cag) (h6 : inFix61 rve) (h7 : inFix61 pve)
    (hgap : now - la > 1000) :
    os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed 1 0 now la pms pag cag rve pve = 0 := by
  rcases overlay_action_01 1 0 now la pms pag cag rve pve with h0 | h1v
  . exact h0
  . have hres := overlay_action_positive_requires_400ms_and_match now la pms pag cag rve pve h1 h2 h3 h4 h5 h6 h7 h1v
    unfold SSM_WATCHDOG_GAP_MS at hres; omega

theorem overlay_action_rejects_mismatched_epoch_or_gen
    (now la pms pag cag rve pve : Int)
    (h1 : inFix61 now) (h2 : inFix61 la) (h3 : inFix61 pms)
    (h4 : inFix61 pag) (h5 : inFix61 cag) (h6 : inFix61 rve) (h7 : inFix61 pve)
    (hbad : pag ≠ cag \/ rve ≠ pve) :
    os_ui_session_sm_os_ui_ssm_overlay_action_ok_typed 1 0 now la pms pag cag rve pve = 0 := by
  rcases overlay_action_01 1 0 now la pms pag cag rve pve with h0 | h1v
  . exact h0
  . have hres := overlay_action_positive_requires_400ms_and_match now la pms pag cag rve pve h1 h2 h3 h4 h5 h6 h7 h1v
    rcases hbad with hne1 | hne2
    . exact absurd hres.2.2.2.2.2.2.2.2.2.1 hne1
    . exact absurd hres.2.2.2.2.2.2.2.2.2.2.2 hne2

theorem sak_barrier_needed_iff (prev cur : Int) (h1 : inFix61 prev) (h2 : inFix61 cur) :
    os_ui_session_sm_os_ui_ssm_sak_barrier_needed_typed prev cur = 1 <->
    (prev ≠ 3 /\ cur = 3) := by
  unfold os_ui_session_sm_os_ui_ssm_sak_barrier_needed_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w3, dite_10_eq_1]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]

theorem sak_next_lock_always_locking (prev_ls : Int) :
    os_ui_session_sm_os_ui_ssm_sak_next_lock_typed prev_ls 0 = 3 := by
  unfold os_ui_session_sm_os_ui_ssm_sak_next_lock_typed
  rw [w0, w1]
  split
  . rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
  . split <;> rfl

theorem sak_next_lock_always_fenced (prev_ls framed q : Int) :
    (os_ui_session_sm_os_ui_ssm_sak_next_lock_typed prev_ls framed = 2 \/
     os_ui_session_sm_os_ui_ssm_sak_next_lock_typed prev_ls framed = 3) /\
    os_ui_session_sm_os_ui_ssm_fenced_p_typed framed
      (os_ui_session_sm_os_ui_ssm_sak_next_lock_typed prev_ls framed) q = 1 := by
  have h23 : os_ui_session_sm_os_ui_ssm_sak_next_lock_typed prev_ls framed = 2 \/
             os_ui_session_sm_os_ui_ssm_sak_next_lock_typed prev_ls framed = 3 := by
    unfold os_ui_session_sm_os_ui_ssm_sak_next_lock_typed
    split
    . left; rfl
    . split <;> (right; rfl)
  refine ⟨h23, ?_⟩
  rcases h23 with h2 | h3
  . rw [h2]; unfold os_ui_session_sm_os_ui_ssm_fenced_p_typed
    split
    . rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; rw [w2, w1] at hc; omega
    . rfl
  . rw [h3]; unfold os_ui_session_sm_os_ui_ssm_fenced_p_typed
    split
    . rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; rw [w3, w1] at hc; omega
    . rfl

theorem sak_transition_triggers_barrier_from_unlocked :
    os_ui_session_sm_os_ui_ssm_sak_barrier_needed_typed 1 (os_ui_session_sm_os_ui_ssm_sak_next_lock_typed 1 0) = 1 := by
  rfl

-- ===========================================================================
-- Section G: Multi-Step Inductive Session Trace Invariants (3)
-- ===========================================================================

structure SessionState where
  bootId : Int
  nowMs : Int
  framedRo : Int
  lockState : Int
  quarantined : Int
  pendingHandoff : Int
  camLatched : Int
  micLatched : Int

inductive SessionStep where
  | reboot (newBid newNow reqFramed : Int)
  | tick (tokOk reqNow : Int)
  | unlockBegin (liveReady : Int)
  | presentHandoff (ver sub hsub ag hag fcls : Int)
  | recomposeLockHandoff
  | sakTeardown

def applySessionStep (s : SessionState) : SessionStep -> SessionState
  | SessionStep.reboot newBid newNow reqFramed =>
      let nf := os_ui_session_sm_os_ui_ssm_next_framed_ro_typed 1 s.framedRo reqFramed
      let nn := os_ui_session_sm_os_ui_ssm_clock_next_now_typed 1 s.nowMs newNow
      { s with
        bootId := newBid,
        nowMs := nn,
        framedRo := nf,
        lockState := 2,
        pendingHandoff := os_ui_session_sm_os_ui_ssm_boot_next_handoff_typed nf,
        camLatched := os_ui_session_sm_os_ui_ssm_boot_preserve_ind_typed 1 s.camLatched 0,
        micLatched := os_ui_session_sm_os_ui_ssm_boot_preserve_ind_typed 1 s.micLatched 0 }
  | SessionStep.tick tokOk reqNow =>
      { s with nowMs := os_ui_session_sm_os_ui_ssm_clock_next_now_typed tokOk s.nowMs reqNow }
  | SessionStep.unlockBegin liveReady =>
      if os_ui_session_sm_os_ui_ssm_unlock_begin_ok_typed s.framedRo s.quarantined s.lockState liveReady = 1 then
        { s with lockState := 4, pendingHandoff := 2 }
      else s
  | SessionStep.presentHandoff ver sub hsub ag hag fcls =>
      let lk := os_ui_session_sm_os_ui_ssm_handoff_latch_kind_typed ver sub hsub ag hag fcls s.pendingHandoff
      { s with
        lockState := os_ui_session_sm_os_ui_ssm_handoff_next_lock_typed s.lockState lk,
        pendingHandoff := os_ui_session_sm_os_ui_ssm_handoff_next_pending_typed s.pendingHandoff lk }
  | SessionStep.recomposeLockHandoff =>
      if os_ui_session_sm_os_ui_ssm_recompose_lock_handoff_ok_typed s.pendingHandoff 1 = 1 then
        { s with pendingHandoff := 1 }
      else s
  | SessionStep.sakTeardown =>
      { s with
        lockState := os_ui_session_sm_os_ui_ssm_sak_next_lock_typed s.lockState s.framedRo,
        camLatched := 0,
        micLatched := 0 }

def applySessionTrace (s : SessionState) : List SessionStep -> SessionState
  | [] => s
  | st :: rest => applySessionTrace (applySessionStep s st) rest

theorem framed_ro_irreversible_trace (s : SessionState) (tr : List SessionStep)
    (hfr : s.framedRo = 1) :
    (applySessionTrace s tr).framedRo = 1 := by
  induction tr generalizing s with
  | nil => exact hfr
  | cons st rest ih =>
    apply ih
    cases st with
    | reboot nb nn rf =>
      dsimp only [applySessionStep]
      rw [hfr]
      exact next_framed_ro_sticky_monotone rf
    | tick _ _ => exact hfr
    | unlockBegin lr =>
      dsimp only [applySessionStep]
      split <;> exact hfr
    | presentHandoff _ _ _ _ _ _ => exact hfr
    | recomposeLockHandoff =>
      dsimp only [applySessionStep]
      split <;> exact hfr
    | sakTeardown => exact hfr

def stepInFix61 : SessionStep -> Prop
  | SessionStep.reboot _ nn _ => inFix61 nn
  | SessionStep.tick tk rn => inFix61 tk /\ inFix61 rn
  | _ => True

theorem clock_monotonic_trace (s : SessionState) (tr : List SessionStep)
    (hcur : inFix61 s.nowMs)
    (hsteps : ∀ st, st ∈ tr -> stepInFix61 st) :
    s.nowMs <= (applySessionTrace s tr).nowMs := by
  induction tr generalizing s with
  | nil => exact Int.le_refl s.nowMs
  | cons st rest ih =>
    have hst : stepInFix61 st := hsteps st (List.Mem.head rest)
    have hrest : ∀ st', st' ∈ rest -> stepInFix61 st' := fun st' hm => hsteps st' (List.Mem.tail st hm)
    cases st with
    | reboot nb nn rf =>
      dsimp only [applySessionTrace, applySessionStep, stepInFix61] at hst ⊢
      have h1f : inFix61 1 := by unfold inFix61; omega
      have hle : s.nowMs <= os_ui_session_sm_os_ui_ssm_clock_next_now_typed 1 s.nowMs nn :=
        clock_next_now_monotonic 1 s.nowMs nn h1f hcur hst
      have hnextf : inFix61 (os_ui_session_sm_os_ui_ssm_clock_next_now_typed 1 s.nowMs nn) := by
        unfold os_ui_session_sm_os_ui_ssm_clock_next_now_typed
        split
        . exact hst
        . exact hcur
      exact Int.le_trans hle (ih _ hnextf hrest)
    | tick tk rn =>
      dsimp only [applySessionTrace, applySessionStep, stepInFix61] at hst ⊢
      have hle : s.nowMs <= os_ui_session_sm_os_ui_ssm_clock_next_now_typed tk s.nowMs rn :=
        clock_next_now_monotonic tk s.nowMs rn hst.1 hcur hst.2
      have hnextf : inFix61 (os_ui_session_sm_os_ui_ssm_clock_next_now_typed tk s.nowMs rn) := by
        unfold os_ui_session_sm_os_ui_ssm_clock_next_now_typed
        split
        . exact hst.2
        . exact hcur
      exact Int.le_trans hle (ih _ hnextf hrest)
    | unlockBegin lr =>
      dsimp only [applySessionTrace, applySessionStep]
      split
      . exact ih _ hcur hrest
      . exact ih _ hcur hrest
    | presentHandoff _ _ _ _ _ _ =>
      dsimp only [applySessionTrace, applySessionStep]
      exact ih _ hcur hrest
    | recomposeLockHandoff =>
      dsimp only [applySessionTrace, applySessionStep]
      split
      . exact ih _ hcur hrest
      . exact ih _ hcur hrest
    | sakTeardown =>
      dsimp only [applySessionTrace, applySessionStep]
      exact ih _ hcur hrest

theorem honest_two_step_unlock_and_sak_teardown :
    let s0 : SessionState := {
      bootId := 1, nowMs := 1000, framedRo := 0, lockState := 3,
      quarantined := 0, pendingHandoff := 1, camLatched := 0, micLatched := 0
    }
    let s1 := applySessionStep s0 (SessionStep.presentHandoff 1 1 1 1 1 1)
    let s2 := applySessionStep s1 (SessionStep.unlockBegin 1)
    let s3 := applySessionStep s2 (SessionStep.presentHandoff 1 2 2 2 2 2)
    let s4 := applySessionStep s3 SessionStep.sakTeardown
    let s5 := applySessionStep s4 SessionStep.recomposeLockHandoff
    s1.lockState = 2 /\ s1.pendingHandoff = 0 /\
    s2.lockState = 4 /\ s2.pendingHandoff = 2 /\
    os_ui_session_sm_os_ui_ssm_unlocked_live_p_typed s3.framedRo s3.lockState s3.quarantined s3.pendingHandoff = 1 /\
    os_ui_session_sm_os_ui_ssm_fenced_p_typed s4.framedRo s4.lockState s4.quarantined = 1 /\
    s4.camLatched = 0 /\ s4.micLatched = 0 /\ s5.pendingHandoff = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms OsUiSessionSmSafety.id_ok_iff
#print axioms OsUiSessionSmSafety.ts_ok_iff
#print axioms OsUiSessionSmSafety.flag_p_iff
#print axioms OsUiSessionSmSafety.hex_lower_p_iff
#print axioms OsUiSessionSmSafety.hex_lower_rejects_uppercase
#print axioms OsUiSessionSmSafety.host_handle_ok_requires_id_and_odd
#print axioms OsUiSessionSmSafety.host_handle_rejects_zero_or_neg
#print axioms OsUiSessionSmSafety.boot_nonce_ok_iff
#print axioms OsUiSessionSmSafety.boot_nonce_rejects_short
#print axioms OsUiSessionSmSafety.boot_nonce_rejects_non_hex_or_constant
#print axioms OsUiSessionSmSafety.boot_ok_fresh_iff
#print axioms OsUiSessionSmSafety.boot_ok_reboot_requires_token_and_monotonic_clock
#print axioms OsUiSessionSmSafety.boot_ok_reboot_live_requires_strict_boot_id
#print axioms OsUiSessionSmSafety.boot_ok_rejects_bad_nonce
#print axioms OsUiSessionSmSafety.next_framed_ro_sticky_monotone
#print axioms OsUiSessionSmSafety.next_framed_ro_latches_on_req
#print axioms OsUiSessionSmSafety.boot_next_handoff_none_when_framed
#print axioms OsUiSessionSmSafety.boot_next_handoff_lock_when_unframed
#print axioms OsUiSessionSmSafety.boot_preserve_ind_sticky_on_reboot
#print axioms OsUiSessionSmSafety.clock_ok_iff
#print axioms OsUiSessionSmSafety.clock_ok_rejects_untrusted_envelope
#print axioms OsUiSessionSmSafety.clock_ok_rejects_rewind
#print axioms OsUiSessionSmSafety.clock_next_now_monotonic
#print axioms OsUiSessionSmSafety.clock_next_now_untrusted_unchanged
#print axioms OsUiSessionSmSafety.clock_next_now_advances_when_valid
#print axioms OsUiSessionSmSafety.fenced_p_iff
#print axioms OsUiSessionSmSafety.fenced_when_framed_locked_or_quarantined
#print axioms OsUiSessionSmSafety.unlocked_live_p_iff
#print axioms OsUiSessionSmSafety.unlocked_live_requires_unfenced_and_no_handoff
#print axioms OsUiSessionSmSafety.host_op_allowed_framed_refuses_authority_mutation
#print axioms OsUiSessionSmSafety.host_op_allowed_framed_permits_visibility_and_present
#print axioms OsUiSessionSmSafety.host_op_allowed_unframed_permits_all_valid
#print axioms OsUiSessionSmSafety.unlock_begin_ok_iff
#print axioms OsUiSessionSmSafety.unlock_begin_refuses_framed_or_quarantined_or_unready
#print axioms OsUiSessionSmSafety.present_match_p_iff
#print axioms OsUiSessionSmSafety.handoff_latch_kind_lock_iff
#print axioms OsUiSessionSmSafety.handoff_latch_kind_neutral_iff
#print axioms OsUiSessionSmSafety.handoff_latch_rejects_unverified_or_mismatched
#print axioms OsUiSessionSmSafety.handoff_next_lock_locking_to_locked
#print axioms OsUiSessionSmSafety.handoff_next_lock_unlocking_to_unlocked
#print axioms OsUiSessionSmSafety.handoff_next_lock_no_shortcut_without_latch
#print axioms OsUiSessionSmSafety.handoff_next_pending_clears_on_match
#print axioms OsUiSessionSmSafety.recompose_refuses_lock_handoff_during_neutral
#print axioms OsUiSessionSmSafety.overlay_action_cancel_allowed_when_active
#print axioms OsUiSessionSmSafety.overlay_action_positive_requires_400ms_and_match
#print axioms OsUiSessionSmSafety.overlay_action_rejects_early_click
#print axioms OsUiSessionSmSafety.overlay_action_rejects_scheduling_gap
#print axioms OsUiSessionSmSafety.overlay_action_rejects_mismatched_epoch_or_gen
#print axioms OsUiSessionSmSafety.sak_barrier_needed_iff
#print axioms OsUiSessionSmSafety.sak_next_lock_always_locking
#print axioms OsUiSessionSmSafety.sak_next_lock_always_fenced
#print axioms OsUiSessionSmSafety.sak_transition_triggers_barrier_from_unlocked
#print axioms OsUiSessionSmSafety.framed_ro_irreversible_trace
#print axioms OsUiSessionSmSafety.clock_monotonic_trace
#print axioms OsUiSessionSmSafety.honest_two_step_unlock_and_sak_teardown

end OsUiSessionSmSafety
