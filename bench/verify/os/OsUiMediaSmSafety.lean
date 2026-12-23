-- @alien-proof: extracted
/-
  OsUiMediaSmSafety: universal Lean 4.36.0 safety and multi-step inductive trace theorems for the
  AlienOS Desktop Shell Section 8.1-8.5 Media Session, Indicator-Before-Capture,
  Revocation-Before-Next-Frame, Trusted-Shutter Single-Shot Still, and Lock-Screen / Quarantine
  Fence state machine.
  Proved directly over the mechanically extracted kernel OsUiMediaSmExtracted (generated from
  lib/os/media_sm.aln by build/alien-lean).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsUiMediaSmExtracted

open AlienPrelude
open OsUiMediaSmExtracted

namespace OsUiMediaSmSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- 61-bit signed fixnum range matching Alien runtime tagged fixnums.
def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

def MSM_MAX_ID : Int := 4503599627370495
def MSM_STILL_MAX_BYTES : Int := 8388608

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

private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w4 : aFxWrap 4 = 4 := rfl
private theorem w960 : aFxWrap 960 = 960 := rfl
private theorem wstill : aFxWrap 8388608 = 8388608 := rfl
private theorem wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl

private theorem wrap_01_eq_1 {x : Int} (h : x = 0 \/ x = 1) : aFxWrap x = 1 <-> x = 1 := by
  rcases h with rfl | rfl
  . rw [w0]
  . rw [w1]

private theorem pred_01 (p : Prop) [Decidable p] :
    (if _ : p then (1 : Int) else 0) = 0 \/ (if _ : p then (1 : Int) else 0) = 1 := by
  by_cases h : p
  . right; exact dite_eq_left h
  . left; exact dite_eq_right h

private theorem id_ok_01 (x : Int) :
    os_media_sm_os_media_sm_id_ok_typed x = 0 \/ os_media_sm_os_media_sm_id_ok_typed x = 1 :=
  pred_01 _

private theorem ts_ok_01 (x : Int) :
    os_media_sm_os_media_sm_ts_ok_typed x = 0 \/ os_media_sm_os_media_sm_ts_ok_typed x = 1 :=
  pred_01 _

private theorem fence_01 (a b : Int) :
    os_media_sm_os_media_sm_fence_clear_p_typed a b = 0 \/
    os_media_sm_os_media_sm_fence_clear_p_typed a b = 1 :=
  pred_01 _

private theorem ind_01 (a b c : Int) :
    os_media_sm_os_media_sm_indicator_latched_p_typed a b c = 0 \/
    os_media_sm_os_media_sm_indicator_latched_p_typed a b c = 1 :=
  pred_01 _

private theorem owner_01 (a b c d e f : Int) :
    os_media_sm_os_media_sm_owner_match_p_typed a b c d e f = 0 \/
    os_media_sm_os_media_sm_owner_match_p_typed a b c d e f = 1 :=
  pred_01 _

private theorem perm_01 (a b c d e : Int) :
    os_media_sm_os_media_sm_permit_active_p_typed a b c d e = 0 \/
    os_media_sm_os_media_sm_permit_active_p_typed a b c d e = 1 :=
  pred_01 _

private theorem preview_01 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : Int) :
    os_media_sm_os_media_sm_preview_deliver_ok_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 = 0 \/
    os_media_sm_os_media_sm_preview_deliver_ok_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 = 1 :=
  pred_01 _

private theorem still_01 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : Int) :
    os_media_sm_os_media_sm_still_deliver_ok_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 = 0 \/
    os_media_sm_os_media_sm_still_deliver_ok_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 = 1 :=
  pred_01 _

private theorem pcm_01 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : Int) :
    os_media_sm_os_media_sm_pcm_deliver_ok_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 = 0 \/
    os_media_sm_os_media_sm_pcm_deliver_ok_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 = 1 :=
  pred_01 _

private theorem shutter_01 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Int) :
    os_media_sm_os_media_sm_shutter_step_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = 0 \/
    os_media_sm_os_media_sm_shutter_step_typed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = 1 :=
  pred_01 _

private theorem reuse_01 (a1 a2 a3 : Int) :
    os_media_sm_os_media_sm_domain_reuse_ok_typed a1 a2 a3 = 0 \/
    os_media_sm_os_media_sm_domain_reuse_ok_typed a1 a2 a3 = 1 :=
  pred_01 _

-- ===========================================================================
-- Section A: Core Scalar Predicates, Indicator, Owner, Permit & Fence (12)
-- ===========================================================================

theorem id_ok_iff (x : Int) (h : inFix61 x) :
    os_media_sm_os_media_sm_id_ok_typed x = 1 <-> (1 <= x /\ x <= MSM_MAX_ID) := by
  unfold os_media_sm_os_media_sm_id_ok_typed MSM_MAX_ID
  rw [aFxWrap_of_inFix61 h, w1, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem ts_ok_iff (x : Int) (h : inFix61 x) :
    os_media_sm_os_media_sm_ts_ok_typed x = 1 <-> (0 <= x /\ x <= MSM_MAX_ID) := by
  unfold os_media_sm_os_media_sm_ts_ok_typed MSM_MAX_ID
  rw [aFxWrap_of_inFix61 h, w0, wmax, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem fence_clear_iff (lk q : Int) (h1 : inFix61 lk) (h2 : inFix61 q) :
    os_media_sm_os_media_sm_fence_clear_p_typed lk q = 1 <-> (lk = 0 /\ q = 0) := by
  unfold os_media_sm_os_media_sm_fence_clear_p_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w0, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem fence_blocks_locked_or_quarantined (lk q : Int) (h1 : inFix61 lk) (h2 : inFix61 q)
    (hbad : lk = 1 \/ q = 1 \/ lk ≠ 0 \/ q ≠ 0) :
    os_media_sm_os_media_sm_fence_clear_p_typed lk q = 0 := by
  have hiff := fence_clear_iff lk q h1 h2
  rcases fence_01 lk q with h0 | h1v
  . exact h0
  . have hc := hiff.mp h1v
    omega

theorem indicator_latched_iff (latched pres arm : Int)
    (h1 : inFix61 latched) (h2 : inFix61 pres) (h3 : inFix61 arm) :
    os_media_sm_os_media_sm_indicator_latched_p_typed latched pres arm = 1 <->
    (latched = 1 /\ 1 <= arm /\ arm <= pres /\ pres <= MSM_MAX_ID) := by
  unfold os_media_sm_os_media_sm_indicator_latched_p_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w1, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  rw [wrap_01_eq_1 (id_ok_01 arm), wrap_01_eq_1 (id_ok_01 pres)]
  rw [id_ok_iff arm h3, id_ok_iff pres h2]
  constructor
  . intro ⟨hlat, ⟨ha1, ha2⟩, ⟨hp1, hp2⟩, hge⟩; omega
  . intro ⟨hlat, ha1, hle, hp2⟩; exact ⟨hlat, ⟨ha1, by omega⟩, ⟨by omega, hp2⟩, by omega⟩

theorem indicator_requires_presented_ge_arm (latched pres arm : Int)
    (h1 : inFix61 latched) (h2 : inFix61 pres) (h3 : inFix61 arm)
    (hbad : latched ≠ 1 \/ pres < arm \/ arm < 1) :
    os_media_sm_os_media_sm_indicator_latched_p_typed latched pres arm = 0 := by
  rcases ind_01 latched pres arm with h0 | h1v
  . exact h0
  . have hc := (indicator_latched_iff latched pres arm h1 h2 h3).mp h1v
    omega

theorem owner_match_iff (ob lb od ld og lg : Int)
    (h1 : inFix61 ob) (h2 : inFix61 lb) (h3 : inFix61 od)
    (h4 : inFix61 ld) (h5 : inFix61 og) (h6 : inFix61 lg) :
    os_media_sm_os_media_sm_owner_match_p_typed ob lb od ld og lg = 1 <->
    (1 <= ob /\ ob <= MSM_MAX_ID /\ ob = lb /\
     1 <= od /\ od <= MSM_MAX_ID /\ od = ld /\
     1 <= og /\ og <= MSM_MAX_ID /\ og = lg) := by
  unfold os_media_sm_os_media_sm_owner_match_p_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, w1, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  rw [wrap_01_eq_1 (id_ok_01 ob), wrap_01_eq_1 (id_ok_01 od), wrap_01_eq_1 (id_ok_01 og)]
  rw [id_ok_iff ob h1, id_ok_iff od h3, id_ok_iff og h5]
  constructor
  . intro ⟨⟨hb1, hb2⟩, hbe, ⟨hd1, hd2⟩, hde, ⟨hg1, hg2⟩, hge⟩
    exact ⟨hb1, hb2, hbe, hd1, hd2, hde, hg1, hg2, hge⟩
  . intro ⟨hb1, hb2, hbe, hd1, hd2, hde, hg1, hg2, hge⟩
    exact ⟨⟨hb1, hb2⟩, hbe, ⟨hd1, hd2⟩, hde, ⟨hg1, hg2⟩, hge⟩

theorem owner_match_rejects_mismatch (ob lb od ld og lg : Int)
    (h1 : inFix61 ob) (h2 : inFix61 lb) (h3 : inFix61 od)
    (h4 : inFix61 ld) (h5 : inFix61 og) (h6 : inFix61 lg)
    (hbad : ob ≠ lb \/ od ≠ ld \/ og ≠ lg) :
    os_media_sm_os_media_sm_owner_match_p_typed ob lb od ld og lg = 0 := by
  rcases owner_01 ob lb od ld og lg with h0 | h1v
  . exact h0
  . have hc := (owner_match_iff ob lb od ld og lg h1 h2 h3 h4 h5 h6).mp h1v
    omega

theorem permit_active_iff (pst ce lce now exp : Int)
    (h1 : inFix61 pst) (h2 : inFix61 ce) (h3 : inFix61 lce)
    (h4 : inFix61 now) (h5 : inFix61 exp) :
    os_media_sm_os_media_sm_permit_active_p_typed pst ce lce now exp = 1 <->
    (pst = 1 /\ 1 <= ce /\ ce <= MSM_MAX_ID /\ ce = lce /\
     0 <= now /\ now <= MSM_MAX_ID /\ 0 <= exp /\ exp <= MSM_MAX_ID /\
     (exp = 0 \/ (1 <= now /\ now <= exp))) := by
  unfold os_media_sm_os_media_sm_permit_active_p_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1, dite_10_eq_1]
  simp only [dite_bool_true_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [wrap_01_eq_1 (id_ok_01 ce), wrap_01_eq_1 (ts_ok_01 now), wrap_01_eq_1 (ts_ok_01 exp)]
  rw [id_ok_iff ce h2, ts_ok_iff now h4, ts_ok_iff exp h5]
  constructor
  . intro ⟨hp, ⟨hc1, hc2⟩, hce, ⟨hn1, hn2⟩, ⟨he1, he2⟩, hle⟩
    exact ⟨hp, hc1, hc2, hce, hn1, hn2, he1, he2, hle⟩
  . intro ⟨hp, hc1, hc2, hce, hn1, hn2, he1, he2, hle⟩
    exact ⟨hp, ⟨hc1, hc2⟩, hce, ⟨hn1, hn2⟩, ⟨he1, he2⟩, hle⟩

theorem permit_rejects_revoked_or_expired (pst ce lce now exp : Int)
    (h1 : inFix61 pst) (h2 : inFix61 ce) (h3 : inFix61 lce)
    (h4 : inFix61 now) (h5 : inFix61 exp)
    (hbad : pst ≠ 1 \/ (exp ≠ 0 /\ (now < 1 \/ now > exp))) :
    os_media_sm_os_media_sm_permit_active_p_typed pst ce lce now exp = 0 := by
  rcases perm_01 pst ce lce now exp with h0 | h1v
  . exact h0
  . have hc := (permit_active_iff pst ce lce now exp h1 h2 h3 h4 h5).mp h1v
    omega

theorem permit_rejects_epoch_mismatch (pst ce lce now exp : Int)
    (h1 : inFix61 pst) (h2 : inFix61 ce) (h3 : inFix61 lce)
    (h4 : inFix61 now) (h5 : inFix61 exp)
    (hne : ce ≠ lce) :
    os_media_sm_os_media_sm_permit_active_p_typed pst ce lce now exp = 0 := by
  rcases perm_01 pst ce lce now exp with h0 | h1v
  . exact h0
  . have hc := (permit_active_iff pst ce lce now exp h1 h2 h3 h4 h5).mp h1v
    omega

theorem id_ts_zero_boundary :
    os_media_sm_os_media_sm_id_ok_typed 0 = 0 /\
    os_media_sm_os_media_sm_ts_ok_typed 0 = 1 /\
    os_media_sm_os_media_sm_ts_ok_typed (-1) = 0 := by
  unfold os_media_sm_os_media_sm_id_ok_typed os_media_sm_os_media_sm_ts_ok_typed
  refine ⟨by decide, by decide, by decide⟩

-- ===========================================================================
-- Section B: Section 8.1-8.5 Indicator-Before-Capture Delivery Gates (12)
-- ===========================================================================

theorem preview_deliver_ok_iff
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 scrub) (h19 : inFix61 lk) (h20 : inFix61 q) :
    os_media_sm_os_media_sm_preview_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q = 1 <->
    (kind = 3 /\ sst = 2 /\ hst = 2 /\
     1 <= ob /\ ob <= MSM_MAX_ID /\ ob = lb /\
     1 <= od /\ od <= MSM_MAX_ID /\ od = ld /\
     1 <= og /\ og <= MSM_MAX_ID /\ og = lg /\
     pst = 1 /\ 1 <= ce /\ ce <= MSM_MAX_ID /\ ce = lce /\
     0 <= now /\ now <= MSM_MAX_ID /\ 0 <= exp /\ exp <= MSM_MAX_ID /\
     (exp = 0 \/ (1 <= now /\ now <= exp)) /\
     lat = 1 /\ 1 <= arm /\ arm <= pres /\ pres <= MSM_MAX_ID /\
     scrub = 0 /\ lk = 0 /\ q = 0) := by
  unfold os_media_sm_os_media_sm_preview_deliver_ok_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h18, w0, w1, w2, w3, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  rw [wrap_01_eq_1 (owner_01 ob lb od ld og lg),
      wrap_01_eq_1 (perm_01 pst ce lce now exp),
      wrap_01_eq_1 (ind_01 lat pres arm),
      wrap_01_eq_1 (fence_01 lk q)]
  rw [owner_match_iff ob lb od ld og lg h4 h5 h6 h7 h8 h9,
      permit_active_iff pst ce lce now exp h10 h11 h12 h13 h14,
      indicator_latched_iff lat pres arm h15 h16 h17,
      fence_clear_iff lk q h19 h20]
  simp only [and_assoc]

theorem preview_requires_camera_active_on
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 scrub) (h19 : inFix61 lk) (h20 : inFix61 q)
    (hbad : kind ≠ 3 \/ sst ≠ 2 \/ hst ≠ 2) :
    os_media_sm_os_media_sm_preview_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q = 0 := by
  rcases preview_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q with h0 | h1v
  . exact h0
  . have hc := (preview_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp h1v
    omega

theorem preview_requires_indicator_latched
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 scrub) (h19 : inFix61 lk) (h20 : inFix61 q)
    (hbad : lat ≠ 1 \/ pres < arm) :
    os_media_sm_os_media_sm_preview_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q = 0 := by
  rcases preview_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q with h0 | h1v
  . exact h0
  . have hc := (preview_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp h1v
    omega

theorem preview_blocked_when_revoked_or_scrubbed
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 scrub) (h19 : inFix61 lk) (h20 : inFix61 q)
    (hbad : pst ≠ 1 \/ scrub ≠ 0) :
    os_media_sm_os_media_sm_preview_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q = 0 := by
  rcases preview_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q with h0 | h1v
  . exact h0
  . have hc := (preview_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp h1v
    omega

theorem preview_blocked_when_locked_or_quarantined
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 scrub) (h19 : inFix61 lk) (h20 : inFix61 q)
    (hbad : lk = 1 \/ q = 1) :
    os_media_sm_os_media_sm_preview_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q = 0 := by
  rcases preview_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q with h0 | h1v
  . exact h0
  . have hc := (preview_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp h1v
    omega

theorem still_deliver_ok_iff
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 sb) (h19 : inFix61 maxb) (h20 : inFix61 pub)
    (h21 : inFix61 lk) (h22 : inFix61 q) :
    os_media_sm_os_media_sm_still_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q = 1 <->
    (kind = 3 /\ sst = 2 /\ hst = 2 /\
     1 <= ob /\ ob <= MSM_MAX_ID /\ ob = lb /\
     1 <= od /\ od <= MSM_MAX_ID /\ od = ld /\
     1 <= og /\ og <= MSM_MAX_ID /\ og = lg /\
     pst = 1 /\ 1 <= ce /\ ce <= MSM_MAX_ID /\ ce = lce /\
     0 <= now /\ now <= MSM_MAX_ID /\ 0 <= exp /\ exp <= MSM_MAX_ID /\
     (exp = 0 \/ (1 <= now /\ now <= exp)) /\
     lat = 1 /\ 1 <= arm /\ arm <= pres /\ pres <= MSM_MAX_ID /\
     1 <= maxb /\ maxb <= MSM_STILL_MAX_BYTES /\ 1 <= sb /\ sb <= maxb /\ pub = 1 /\
     lk = 0 /\ q = 0) := by
  unfold os_media_sm_os_media_sm_still_deliver_ok_typed MSM_STILL_MAX_BYTES
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h18, aFxWrap_of_inFix61 h19, aFxWrap_of_inFix61 h20,
      w1, w2, w3, wstill, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  rw [wrap_01_eq_1 (owner_01 ob lb od ld og lg),
      wrap_01_eq_1 (perm_01 pst ce lce now exp),
      wrap_01_eq_1 (ind_01 lat pres arm),
      wrap_01_eq_1 (fence_01 lk q)]
  rw [owner_match_iff ob lb od ld og lg h4 h5 h6 h7 h8 h9,
      permit_active_iff pst ce lce now exp h10 h11 h12 h13 h14,
      indicator_latched_iff lat pres arm h15 h16 h17,
      fence_clear_iff lk q h21 h22]
  simp only [and_assoc]

theorem still_requires_indicator_latched
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 sb) (h19 : inFix61 maxb) (h20 : inFix61 pub)
    (h21 : inFix61 lk) (h22 : inFix61 q)
    (hbad : lat ≠ 1 \/ pres < arm) :
    os_media_sm_os_media_sm_still_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q = 0 := by
  rcases still_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q with h0 | h1v
  . exact h0
  . have hc := (still_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22).mp h1v
    omega

theorem still_requires_bounded_single_object
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 sb) (h19 : inFix61 maxb) (h20 : inFix61 pub)
    (h21 : inFix61 lk) (h22 : inFix61 q)
    (hbad : sb < 1 \/ sb > maxb \/ maxb > MSM_STILL_MAX_BYTES \/ pub ≠ 1) :
    os_media_sm_os_media_sm_still_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q = 0 := by
  rcases still_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q with h0 | h1v
  . exact h0
  . have hc := (still_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22).mp h1v
    omega

theorem still_blocked_when_locked_or_quarantined
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 sb) (h19 : inFix61 maxb) (h20 : inFix61 pub)
    (h21 : inFix61 lk) (h22 : inFix61 q)
    (hbad : lk = 1 \/ q = 1) :
    os_media_sm_os_media_sm_still_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q = 0 := by
  rcases still_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q with h0 | h1v
  . exact h0
  . have hc := (still_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22).mp h1v
    omega

theorem pcm_deliver_ok_iff
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 frames) (h19 : inFix61 lk) (h20 : inFix61 q) :
    os_media_sm_os_media_sm_pcm_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q = 1 <->
    (kind = 4 /\ sst = 2 /\ hst = 2 /\
     1 <= ob /\ ob <= MSM_MAX_ID /\ ob = lb /\
     1 <= od /\ od <= MSM_MAX_ID /\ od = ld /\
     1 <= og /\ og <= MSM_MAX_ID /\ og = lg /\
     pst = 1 /\ 1 <= ce /\ ce <= MSM_MAX_ID /\ ce = lce /\
     0 <= now /\ now <= MSM_MAX_ID /\ 0 <= exp /\ exp <= MSM_MAX_ID /\
     (exp = 0 \/ (1 <= now /\ now <= exp)) /\
     lat = 1 /\ 1 <= arm /\ arm <= pres /\ pres <= MSM_MAX_ID /\
     frames = 960 /\ lk = 0 /\ q = 0) := by
  unfold os_media_sm_os_media_sm_pcm_deliver_ok_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h18, w1, w2, w4, w960, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  rw [wrap_01_eq_1 (owner_01 ob lb od ld og lg),
      wrap_01_eq_1 (perm_01 pst ce lce now exp),
      wrap_01_eq_1 (ind_01 lat pres arm),
      wrap_01_eq_1 (fence_01 lk q)]
  rw [owner_match_iff ob lb od ld og lg h4 h5 h6 h7 h8 h9,
      permit_active_iff pst ce lce now exp h10 h11 h12 h13 h14,
      indicator_latched_iff lat pres arm h15 h16 h17,
      fence_clear_iff lk q h19 h20]
  simp only [and_assoc]

theorem pcm_requires_mic_and_exact_960_frames
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 frames) (h19 : inFix61 lk) (h20 : inFix61 q)
    (hbad : kind ≠ 4 \/ frames ≠ 960) :
    os_media_sm_os_media_sm_pcm_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q = 0 := by
  rcases pcm_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q with h0 | h1v
  . exact h0
  . have hc := (pcm_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp h1v
    omega

theorem pcm_requires_indicator_and_clear_fence
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h10 : inFix61 pst) (h11 : inFix61 ce)
    (h12 : inFix61 lce) (h13 : inFix61 now) (h14 : inFix61 exp)
    (h15 : inFix61 lat) (h16 : inFix61 pres) (h17 : inFix61 arm)
    (h18 : inFix61 frames) (h19 : inFix61 lk) (h20 : inFix61 q)
    (hbad : lat ≠ 1 \/ pres < arm \/ lk = 1 \/ q = 1) :
    os_media_sm_os_media_sm_pcm_deliver_ok_typed
      kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q = 0 := by
  rcases pcm_01 kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q with h0 | h1v
  . exact h0
  . have hc := (pcm_deliver_ok_iff kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp h1v
    omega

-- ===========================================================================
-- Section C: Revocation-Before-Next-Frame & Preview Scrub Before Reuse (8)
-- ===========================================================================

theorem revoke_step_spec (sst : Int) (h : inFix61 sst) :
    (sst = 0 -> os_media_sm_os_media_sm_revoke_step_typed sst = 0) /\
    (sst ≠ 0 -> os_media_sm_os_media_sm_revoke_step_typed sst = 3) /\
    os_media_sm_os_media_sm_revoke_step_typed sst ≠ 2 := by
  unfold os_media_sm_os_media_sm_revoke_step_typed
  rw [aFxWrap_of_inFix61 h, w0]
  by_cases hz : sst = 0
  . rw [dite_eq_left hz]; refine ⟨fun _ => rfl, fun hne => absurd hz hne, by omega⟩
  . rw [dite_eq_right hz]; refine ⟨fun he => absurd he hz, fun _ => rfl, by omega⟩

theorem revoke_next_permit_always_zero (pst : Int) :
    os_media_sm_os_media_sm_revoke_next_permit_typed pst = 0 := rfl

theorem revoke_next_scrubbed_always_one (scrub : Int) :
    os_media_sm_os_media_sm_revoke_next_scrubbed_typed scrub = 1 := rfl

theorem revoke_immediately_blocks_preview
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm scrub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h11 : inFix61 ce) (h12 : inFix61 lce)
    (h13 : inFix61 now) (h14 : inFix61 exp) (h15 : inFix61 lat) (h16 : inFix61 pres)
    (h17 : inFix61 arm) (h19 : inFix61 lk) (h20 : inFix61 q) :
    os_media_sm_os_media_sm_preview_deliver_ok_typed
      kind (os_media_sm_os_media_sm_revoke_step_typed sst) hst
      ob lb od ld og lg
      (os_media_sm_os_media_sm_revoke_next_permit_typed pst) ce lce now exp
      lat pres arm (os_media_sm_os_media_sm_revoke_next_scrubbed_typed scrub) lk q = 0 := by
  have hst_ne := (revoke_step_spec sst h2).2.2
  have hst_in : inFix61 (os_media_sm_os_media_sm_revoke_step_typed sst) := by
    unfold os_media_sm_os_media_sm_revoke_step_typed inFix61; split <;> omega
  exact preview_requires_camera_active_on kind (os_media_sm_os_media_sm_revoke_step_typed sst) hst
    ob lb od ld og lg 0 ce lce now exp lat pres arm 1 lk q
    h1 hst_in h3 h4 h5 h6 h7 h8 h9 (by unfold inFix61; omega) h11 h12 h13 h14 h15 h16 h17
    (by unfold inFix61; omega) h19 h20 (Or.inr (Or.inl hst_ne))

theorem revoke_immediately_blocks_still
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm sb maxb pub lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h11 : inFix61 ce) (h12 : inFix61 lce)
    (h13 : inFix61 now) (h14 : inFix61 exp) (h15 : inFix61 lat) (h16 : inFix61 pres)
    (h17 : inFix61 arm) (h18 : inFix61 sb) (h19 : inFix61 maxb) (h20 : inFix61 pub)
    (h21 : inFix61 lk) (h22 : inFix61 q) :
    os_media_sm_os_media_sm_still_deliver_ok_typed
      kind (os_media_sm_os_media_sm_revoke_step_typed sst) hst
      ob lb od ld og lg
      (os_media_sm_os_media_sm_revoke_next_permit_typed pst) ce lce now exp
      lat pres arm sb maxb pub lk q = 0 := by
  have hst_ne := (revoke_step_spec sst h2).2.2
  have hst_in : inFix61 (os_media_sm_os_media_sm_revoke_step_typed sst) := by
    unfold os_media_sm_os_media_sm_revoke_step_typed inFix61; split <;> omega
  rcases still_01 kind (os_media_sm_os_media_sm_revoke_step_typed sst) hst
    ob lb od ld og lg 0 ce lce now exp lat pres arm sb maxb pub lk q with h0 | h1v
  . exact h0
  . have hc := (still_deliver_ok_iff kind (os_media_sm_os_media_sm_revoke_step_typed sst) hst
                  ob lb od ld og lg 0 ce lce now exp lat pres arm sb maxb pub lk q
                  h1 hst_in h3 h4 h5 h6 h7 h8 h9 (by unfold inFix61; omega) h11 h12 h13 h14
                  h15 h16 h17 h18 h19 h20 h21 h22).mp h1v
    omega

theorem revoke_immediately_blocks_pcm
    (kind sst hst ob lb od ld og lg pst ce lce now exp lat pres arm frames lk q : Int)
    (h1 : inFix61 kind) (h2 : inFix61 sst) (h3 : inFix61 hst)
    (h4 : inFix61 ob) (h5 : inFix61 lb) (h6 : inFix61 od) (h7 : inFix61 ld)
    (h8 : inFix61 og) (h9 : inFix61 lg) (h11 : inFix61 ce) (h12 : inFix61 lce)
    (h13 : inFix61 now) (h14 : inFix61 exp) (h15 : inFix61 lat) (h16 : inFix61 pres)
    (h17 : inFix61 arm) (h18 : inFix61 frames) (h19 : inFix61 lk) (h20 : inFix61 q) :
    os_media_sm_os_media_sm_pcm_deliver_ok_typed
      kind (os_media_sm_os_media_sm_revoke_step_typed sst) hst
      ob lb od ld og lg
      (os_media_sm_os_media_sm_revoke_next_permit_typed pst) ce lce now exp
      lat pres arm frames lk q = 0 := by
  have hst_ne := (revoke_step_spec sst h2).2.2
  have hst_in : inFix61 (os_media_sm_os_media_sm_revoke_step_typed sst) := by
    unfold os_media_sm_os_media_sm_revoke_step_typed inFix61; split <;> omega
  rcases pcm_01 kind (os_media_sm_os_media_sm_revoke_step_typed sst) hst
    ob lb od ld og lg 0 ce lce now exp lat pres arm frames lk q with h0 | h1v
  . exact h0
  . have hc := (pcm_deliver_ok_iff kind (os_media_sm_os_media_sm_revoke_step_typed sst) hst
                  ob lb od ld og lg 0 ce lce now exp lat pres arm frames lk q
                  h1 hst_in h3 h4 h5 h6 h7 h8 h9 (by unfold inFix61; omega) h11 h12 h13 h14
                  h15 h16 h17 h18 h19 h20).mp h1v
    omega

theorem domain_reuse_ok_iff (sst pst scrub : Int)
    (h1 : inFix61 sst) (h2 : inFix61 pst) (h3 : inFix61 scrub) :
    os_media_sm_os_media_sm_domain_reuse_ok_typed sst pst scrub = 1 <->
    ((sst = 0 \/ sst = 3) /\ pst = 0 /\ scrub = 1) := by
  unfold os_media_sm_os_media_sm_domain_reuse_ok_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      w0, w1, w3, dite_10_eq_1]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

theorem revoke_enables_clean_domain_reuse (sst pst scrub : Int) (h1 : inFix61 sst) :
    os_media_sm_os_media_sm_domain_reuse_ok_typed
      (os_media_sm_os_media_sm_revoke_step_typed sst)
      (os_media_sm_os_media_sm_revoke_next_permit_typed pst)
      (os_media_sm_os_media_sm_revoke_next_scrubbed_typed scrub) = 1 := by
  have hst_in : inFix61 (os_media_sm_os_media_sm_revoke_step_typed sst) := by
    unfold os_media_sm_os_media_sm_revoke_step_typed inFix61; split <;> omega
  rw [revoke_next_permit_always_zero, revoke_next_scrubbed_always_one]
  rw [domain_reuse_ok_iff _ 0 1 hst_in (by unfold inFix61; omega) (by unfold inFix61; omega)]
  have hsp := revoke_step_spec sst h1
  by_cases hz : sst = 0
  . exact ⟨Or.inl (hsp.1 hz), rfl, rfl⟩
  . exact ⟨Or.inr (hsp.2.1 hz), rfl, rfl⟩

-- ===========================================================================
-- Section D: Trusted-Shutter Single-Shot Still & Atomic Token Burn (8)
-- ===========================================================================

theorem shutter_step_iff
    (sst hst tok seq lseq sb maxb pub lat pres arm lk q : Int)
    (h1 : inFix61 sst) (h2 : inFix61 hst) (h3 : inFix61 tok)
    (h4 : inFix61 seq) (h5 : inFix61 lseq) (h6 : inFix61 sb)
    (h7 : inFix61 maxb) (h8 : inFix61 pub) (h9 : inFix61 lat)
    (h10 : inFix61 pres) (h11 : inFix61 arm) (h12 : inFix61 lk) (h13 : inFix61 q) :
    os_media_sm_os_media_sm_shutter_step_typed
      sst hst tok seq lseq sb maxb pub lat pres arm lk q = 1 <->
    (sst = 2 /\ hst = 2 /\ tok = 1 /\
     0 <= lseq /\ lseq < seq /\ seq <= MSM_MAX_ID /\
     1 <= maxb /\ maxb <= MSM_STILL_MAX_BYTES /\ 1 <= sb /\ sb <= maxb /\ pub = 1 /\
     lat = 1 /\ 1 <= arm /\ arm <= pres /\ pres <= MSM_MAX_ID /\
     lk = 0 /\ q = 0) := by
  unfold os_media_sm_os_media_sm_shutter_step_typed MSM_STILL_MAX_BYTES
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8,
      w1, w2, wstill, dite_10_eq_1]
  simp only [dite_bool_true_iff, decide_eq_true_eq]
  rw [wrap_01_eq_1 (ts_ok_01 lseq), wrap_01_eq_1 (id_ok_01 seq),
      wrap_01_eq_1 (ind_01 lat pres arm), wrap_01_eq_1 (fence_01 lk q)]
  rw [ts_ok_iff lseq h5, id_ok_iff seq h4,
      indicator_latched_iff lat pres arm h9 h10 h11,
      fence_clear_iff lk q h12 h13]
  constructor
  . intro ⟨hss, hhs, htk, ⟨hl0, hlM⟩, ⟨hs1, hsM⟩, hgt, hm1, hmM, hsb1, hsbm, hpb, ⟨hlat, ha1, hap, hpM⟩, ⟨hlk, hq⟩⟩
    exact ⟨hss, hhs, htk, hl0, hgt, hsM, hm1, hmM, hsb1, hsbm, hpb, hlat, ha1, hap, hpM, hlk, hq⟩
  . intro ⟨hss, hhs, htk, hl0, hgt, hsM, hm1, hmM, hsb1, hsbm, hpb, hlat, ha1, hap, hpM, hlk, hq⟩
    exact ⟨hss, hhs, htk, ⟨hl0, by omega⟩, ⟨by omega, hsM⟩, hgt, hm1, hmM, hsb1, hsbm, hpb, ⟨hlat, ha1, hap, hpM⟩, ⟨hlk, hq⟩⟩

theorem shutter_requires_fresh_token_and_advancing_seq
    (sst hst tok seq lseq sb maxb pub lat pres arm lk q : Int)
    (h1 : inFix61 sst) (h2 : inFix61 hst) (h3 : inFix61 tok)
    (h4 : inFix61 seq) (h5 : inFix61 lseq) (h6 : inFix61 sb)
    (h7 : inFix61 maxb) (h8 : inFix61 pub) (h9 : inFix61 lat)
    (h10 : inFix61 pres) (h11 : inFix61 arm) (h12 : inFix61 lk) (h13 : inFix61 q)
    (hbad : tok ≠ 1 \/ seq <= lseq) :
    os_media_sm_os_media_sm_shutter_step_typed
      sst hst tok seq lseq sb maxb pub lat pres arm lk q = 0 := by
  rcases shutter_01 sst hst tok seq lseq sb maxb pub lat pres arm lk q with h0 | h1v
  . exact h0
  . have hc := (shutter_step_iff sst hst tok seq lseq sb maxb pub lat pres arm lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).mp h1v
    omega

theorem shutter_requires_bounded_single_still
    (sst hst tok seq lseq sb maxb pub lat pres arm lk q : Int)
    (h1 : inFix61 sst) (h2 : inFix61 hst) (h3 : inFix61 tok)
    (h4 : inFix61 seq) (h5 : inFix61 lseq) (h6 : inFix61 sb)
    (h7 : inFix61 maxb) (h8 : inFix61 pub) (h9 : inFix61 lat)
    (h10 : inFix61 pres) (h11 : inFix61 arm) (h12 : inFix61 lk) (h13 : inFix61 q)
    (hbad : sb < 1 \/ sb > maxb \/ maxb > MSM_STILL_MAX_BYTES \/ pub ≠ 1) :
    os_media_sm_os_media_sm_shutter_step_typed
      sst hst tok seq lseq sb maxb pub lat pres arm lk q = 0 := by
  rcases shutter_01 sst hst tok seq lseq sb maxb pub lat pres arm lk q with h0 | h1v
  . exact h0
  . have hc := (shutter_step_iff sst hst tok seq lseq sb maxb pub lat pres arm lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).mp h1v
    omega

theorem shutter_requires_indicator_latched
    (sst hst tok seq lseq sb maxb pub lat pres arm lk q : Int)
    (h1 : inFix61 sst) (h2 : inFix61 hst) (h3 : inFix61 tok)
    (h4 : inFix61 seq) (h5 : inFix61 lseq) (h6 : inFix61 sb)
    (h7 : inFix61 maxb) (h8 : inFix61 pub) (h9 : inFix61 lat)
    (h10 : inFix61 pres) (h11 : inFix61 arm) (h12 : inFix61 lk) (h13 : inFix61 q)
    (hbad : lat ≠ 1 \/ pres < arm) :
    os_media_sm_os_media_sm_shutter_step_typed
      sst hst tok seq lseq sb maxb pub lat pres arm lk q = 0 := by
  rcases shutter_01 sst hst tok seq lseq sb maxb pub lat pres arm lk q with h0 | h1v
  . exact h0
  . have hc := (shutter_step_iff sst hst tok seq lseq sb maxb pub lat pres arm lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).mp h1v
    omega

theorem shutter_blocked_when_locked_or_quarantined
    (sst hst tok seq lseq sb maxb pub lat pres arm lk q : Int)
    (h1 : inFix61 sst) (h2 : inFix61 hst) (h3 : inFix61 tok)
    (h4 : inFix61 seq) (h5 : inFix61 lseq) (h6 : inFix61 sb)
    (h7 : inFix61 maxb) (h8 : inFix61 pub) (h9 : inFix61 lat)
    (h10 : inFix61 pres) (h11 : inFix61 arm) (h12 : inFix61 lk) (h13 : inFix61 q)
    (hbad : lk = 1 \/ q = 1) :
    os_media_sm_os_media_sm_shutter_step_typed
      sst hst tok seq lseq sb maxb pub lat pres arm lk q = 0 := by
  rcases shutter_01 sst hst tok seq lseq sb maxb pub lat pres arm lk q with h0 | h1v
  . exact h0
  . have hc := (shutter_step_iff sst hst tok seq lseq sb maxb pub lat pres arm lk q
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).mp h1v
    omega

theorem shutter_next_token_burns_permanently (tok ok : Int)
    (h1 : inFix61 tok) (h2 : inFix61 ok) :
    (ok = 1 -> os_media_sm_os_media_sm_shutter_next_token_typed tok ok = 0) /\
    (tok = 1 /\ ok ≠ 1 -> os_media_sm_os_media_sm_shutter_next_token_typed tok ok = 1) := by
  unfold os_media_sm_os_media_sm_shutter_next_token_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w1]
  constructor
  . intro hok
    have hnot : Not (((decide (tok = 1)) && (!(decide (ok = 1)))) = true) := by
      rw [hok]; simp
    exact dite_eq_right hnot
  . intro ⟨htk, hne⟩
    have hyes : ((decide (tok = 1)) && (!(decide (ok = 1)))) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨htk, hne⟩
    exact dite_eq_left hyes

theorem shutter_next_token_zero_absorbing (ok : Int) (h : inFix61 ok) :
    os_media_sm_os_media_sm_shutter_next_token_typed 0 ok = 0 := by
  unfold os_media_sm_os_media_sm_shutter_next_token_typed
  rw [w0, w1, aFxWrap_of_inFix61 h]
  have hnot : Not (((decide ((0 : Int) = 1)) && (!(decide (ok = 1)))) = true) := by simp
  exact dite_eq_right hnot

theorem shutter_next_seq_monotone_and_advances (seq lseq ok : Int)
    (h1 : inFix61 seq) (h2 : inFix61 lseq) (h3 : inFix61 ok) :
    os_media_sm_os_media_sm_shutter_next_seq_typed seq lseq ok >= lseq /\
    ((ok = 1 /\ 0 <= lseq /\ lseq < seq /\ seq <= MSM_MAX_ID) ->
      os_media_sm_os_media_sm_shutter_next_seq_typed seq lseq ok = seq) := by
  unfold os_media_sm_os_media_sm_shutter_next_seq_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w1]
  constructor
  . by_cases hc : (if _ : ok = 1 then
        if _ : aFxWrap (os_media_sm_os_media_sm_ts_ok_typed lseq) = 1 then
          if _ : aFxWrap (os_media_sm_os_media_sm_id_ok_typed seq) = 1 then
            decide (seq > lseq)
          else false
        else false
      else false) = true
    . rw [dite_eq_left hc]
      simp only [dite_bool_true_iff, decide_eq_true_eq] at hc
      omega
    . rw [dite_eq_right hc]; omega
  . intro ⟨hok, hl0, hlt, hsM⟩
    have hc : (if _ : ok = 1 then
        if _ : aFxWrap (os_media_sm_os_media_sm_ts_ok_typed lseq) = 1 then
          if _ : aFxWrap (os_media_sm_os_media_sm_id_ok_typed seq) = 1 then
            decide (seq > lseq)
          else false
        else false
      else false) = true := by
      simp only [dite_bool_true_iff, decide_eq_true_eq]
      rw [wrap_01_eq_1 (ts_ok_01 lseq), wrap_01_eq_1 (id_ok_01 seq),
          ts_ok_iff lseq h2, id_ok_iff seq h1]
      exact ⟨hok, ⟨hl0, by omega⟩, ⟨by omega, hsM⟩, by omega⟩
    exact dite_eq_left hc

-- ===========================================================================
-- Section E: Multi-Step Inductive List MediaStep & List ShutterStep Traces (8)
-- ===========================================================================

structure MediaState where
  sessState : Int
  permitState : Int
  previewScrubbed : Int
  hSess : inFix61 sessState
  hPerm : inFix61 permitState
  hScrub : inFix61 previewScrubbed

inductive MediaStep where
  | preview (kind hst ob lb od ld og lg ce lce now exp lat pres arm lk q : Int)
      (h1 : inFix61 kind) (h2 : inFix61 hst)
      (h3 : inFix61 ob) (h4 : inFix61 lb) (h5 : inFix61 od) (h6 : inFix61 ld)
      (h7 : inFix61 og) (h8 : inFix61 lg) (h9 : inFix61 ce) (h10 : inFix61 lce)
      (h11 : inFix61 now) (h12 : inFix61 exp) (h13 : inFix61 lat) (h14 : inFix61 pres)
      (h15 : inFix61 arm) (h16 : inFix61 lk) (h17 : inFix61 q)
  | still (kind hst ob lb od ld og lg ce lce now exp lat pres arm sb maxb pub lk q : Int)
      (h1 : inFix61 kind) (h2 : inFix61 hst)
      (h3 : inFix61 ob) (h4 : inFix61 lb) (h5 : inFix61 od) (h6 : inFix61 ld)
      (h7 : inFix61 og) (h8 : inFix61 lg) (h9 : inFix61 ce) (h10 : inFix61 lce)
      (h11 : inFix61 now) (h12 : inFix61 exp) (h13 : inFix61 lat) (h14 : inFix61 pres)
      (h15 : inFix61 arm) (h16 : inFix61 sb) (h17 : inFix61 maxb) (h18 : inFix61 pub)
      (h19 : inFix61 lk) (h20 : inFix61 q)
  | pcm (kind hst ob lb od ld og lg ce lce now exp lat pres arm frames lk q : Int)
      (h1 : inFix61 kind) (h2 : inFix61 hst)
      (h3 : inFix61 ob) (h4 : inFix61 lb) (h5 : inFix61 od) (h6 : inFix61 ld)
      (h7 : inFix61 og) (h8 : inFix61 lg) (h9 : inFix61 ce) (h10 : inFix61 lce)
      (h11 : inFix61 now) (h12 : inFix61 exp) (h13 : inFix61 lat) (h14 : inFix61 pres)
      (h15 : inFix61 arm) (h16 : inFix61 frames) (h17 : inFix61 lk) (h18 : inFix61 q)
  | revoke

def mediaStepDeliverOk (st : MediaState) (step : MediaStep) : Int :=
  match step with
  | .preview kind hst ob lb od ld og lg ce lce now exp lat pres arm lk q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      os_media_sm_os_media_sm_preview_deliver_ok_typed
        kind st.sessState hst ob lb od ld og lg st.permitState ce lce now exp
        lat pres arm st.previewScrubbed lk q
  | .still kind hst ob lb od ld og lg ce lce now exp lat pres arm sb maxb pub lk q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      os_media_sm_os_media_sm_still_deliver_ok_typed
        kind st.sessState hst ob lb od ld og lg st.permitState ce lce now exp
        lat pres arm sb maxb pub lk q
  | .pcm kind hst ob lb od ld og lg ce lce now exp lat pres arm frames lk q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      os_media_sm_os_media_sm_pcm_deliver_ok_typed
        kind st.sessState hst ob lb od ld og lg st.permitState ce lce now exp
        lat pres arm frames lk q
  | .revoke => 0

def mediaStepNext (st : MediaState) (step : MediaStep) : MediaState :=
  match step with
  | .revoke =>
      { sessState := os_media_sm_os_media_sm_revoke_step_typed st.sessState
        permitState := os_media_sm_os_media_sm_revoke_next_permit_typed st.permitState
        previewScrubbed := os_media_sm_os_media_sm_revoke_next_scrubbed_typed st.previewScrubbed
        hSess := by unfold os_media_sm_os_media_sm_revoke_step_typed inFix61; split <;> omega
        hPerm := by unfold os_media_sm_os_media_sm_revoke_next_permit_typed inFix61; omega
        hScrub := by unfold os_media_sm_os_media_sm_revoke_next_scrubbed_typed inFix61; omega }
  | _ => st

def mediaStepIndicatorOk (step : MediaStep) : Prop :=
  match step with
  | .preview _ _ _ _ _ _ _ _ _ _ _ _ lat pres arm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      lat = 1 /\ 1 <= arm /\ arm <= pres
  | .still _ _ _ _ _ _ _ _ _ _ _ _ lat pres arm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      lat = 1 /\ 1 <= arm /\ arm <= pres
  | .pcm _ _ _ _ _ _ _ _ _ _ _ _ lat pres arm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      lat = 1 /\ 1 <= arm /\ arm <= pres
  | .revoke => True

def allDeliveriesHaveIndicator (st : MediaState) : List MediaStep -> Prop
  | [] => True
  | step :: rest =>
      (mediaStepDeliverOk st step = 1 -> mediaStepIndicatorOk step) /\
      allDeliveriesHaveIndicator (mediaStepNext st step) rest

def countDeliveries (st : MediaState) : List MediaStep -> Nat
  | [] => 0
  | step :: rest =>
      (if mediaStepDeliverOk st step = 1 then 1 else 0) +
      countDeliveries (mediaStepNext st step) rest

def mediaStepLocked (step : MediaStep) : Prop :=
  match step with
  | .preview _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lk = 1
  | .still _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lk = 1
  | .pcm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => lk = 1
  | .revoke => True

def mediaStepQuarantined (step : MediaStep) : Prop :=
  match step with
  | .preview _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => q = 1
  | .still _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => q = 1
  | .pcm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => q = 1
  | .revoke => True

-- Multi-step trace theorem 1: Indicator-Before-Capture holds universally across ANY List MediaStep.
theorem media_trace_indicator_before_capture (st : MediaState) (trace : List MediaStep) :
    allDeliveriesHaveIndicator st trace := by
  induction trace generalizing st with
  | nil => exact True.intro
  | cons step rest ih =>
    unfold allDeliveriesHaveIndicator
    refine ⟨?_, ih (mediaStepNext st step)⟩
    intro hok
    cases step with
    | preview kind hst ob lb od ld og lg ce lce now exp lat pres arm lk q
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
      unfold mediaStepDeliverOk at hok
      have hc := (preview_deliver_ok_iff kind st.sessState hst ob lb od ld og lg st.permitState
                    ce lce now exp lat pres arm st.previewScrubbed lk q
                    h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
                    st.hScrub h16 h17).mp hok
      unfold mediaStepIndicatorOk
      omega
    | still kind hst ob lb od ld og lg ce lce now exp lat pres arm sb maxb pub lk q
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
      unfold mediaStepDeliverOk at hok
      have hc := (still_deliver_ok_iff kind st.sessState hst ob lb od ld og lg st.permitState
                    ce lce now exp lat pres arm sb maxb pub lk q
                    h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
                    h16 h17 h18 h19 h20).mp hok
      unfold mediaStepIndicatorOk
      omega
    | pcm kind hst ob lb od ld og lg ce lce now exp lat pres arm frames lk q
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
      unfold mediaStepDeliverOk at hok
      have hc := (pcm_deliver_ok_iff kind st.sessState hst ob lb od ld og lg st.permitState
                    ce lce now exp lat pres arm frames lk q
                    h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
                    h16 h17 h18).mp hok
      unfold mediaStepIndicatorOk
      omega
    | revoke =>
      unfold mediaStepIndicatorOk; exact True.intro

private theorem revoked_state_zero_deliveries (st : MediaState)
    (hperm : st.permitState = 0) (hsess : st.sessState = 0 \/ st.sessState = 3)
    (hscrub : st.previewScrubbed = 1) (trace : List MediaStep) :
    countDeliveries st trace = 0 := by
  induction trace generalizing st with
  | nil => rfl
  | cons step rest ih =>
    unfold countDeliveries
    have h0 : mediaStepDeliverOk st step = 0 := by
      cases step with
      | preview kind hst ob lb od ld og lg ce lce now exp lat pres arm lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
        unfold mediaStepDeliverOk
        exact preview_blocked_when_revoked_or_scrubbed kind st.sessState hst ob lb od ld og lg
          st.permitState ce lce now exp lat pres arm st.previewScrubbed lk q
          h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15 st.hScrub h16 h17
          (Or.inl (by omega))
      | still kind hst ob lb od ld og lg ce lce now exp lat pres arm sb maxb pub lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
        unfold mediaStepDeliverOk
        rcases still_01 kind st.sessState hst ob lb od ld og lg st.permitState ce lce now exp lat pres arm sb maxb pub lk q with hz | ho
        . exact hz
        . have hc := (still_deliver_ok_iff kind st.sessState hst ob lb od ld og lg st.permitState
                        ce lce now exp lat pres arm sb maxb pub lk q
                        h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
                        h16 h17 h18 h19 h20).mp ho
          omega
      | pcm kind hst ob lb od ld og lg ce lce now exp lat pres arm frames lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
        unfold mediaStepDeliverOk
        rcases pcm_01 kind st.sessState hst ob lb od ld og lg st.permitState ce lce now exp lat pres arm frames lk q with hz | ho
        . exact hz
        . have hc := (pcm_deliver_ok_iff kind st.sessState hst ob lb od ld og lg st.permitState
                        ce lce now exp lat pres arm frames lk q
                        h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
                        h16 h17 h18).mp ho
          omega
      | revoke => rfl
    rw [h0]
    have hne : Not ((0 : Int) = 1) := by omega
    rw [ite_eq_right hne, Nat.zero_add]
    cases step with
    | revoke =>
      apply ih
      . rfl
      . dsimp only [mediaStepNext]
        have hsp := revoke_step_spec st.sessState st.hSess
        by_cases hz : st.sessState = 0
        . exact Or.inl (hsp.1 hz)
        . exact Or.inr (hsp.2.1 hz)
      . rfl
    | preview _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ih st hperm hsess hscrub
    | still _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ih st hperm hsess hscrub
    | pcm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ih st hperm hsess hscrub

-- Multi-step trace theorem 2: Revocation-Before-Next-Frame — once revoke executes, ZERO
-- subsequent preview, still, or PCM deliveries succeed across any List MediaStep.
theorem media_trace_revocation_blocks_all_subsequent_delivery
    (st : MediaState) (after : List MediaStep) :
    countDeliveries (mediaStepNext st MediaStep.revoke) after = 0 := by
  apply revoked_state_zero_deliveries
  . rfl
  . dsimp only [mediaStepNext]
    have hsp := revoke_step_spec st.sessState st.hSess
    by_cases hz : st.sessState = 0
    . exact Or.inl (hsp.1 hz)
    . exact Or.inr (hsp.2.1 hz)
  . rfl

-- Multi-step trace theorem 3: Revocation enforces preview scrub (1) and revoked permit (0)
-- before any domain reuse; unscrubbed or active-permit states can never pass domain reuse.
theorem media_trace_revocation_enforces_scrub_before_reuse (st : MediaState) :
    let st' := mediaStepNext st MediaStep.revoke
    st'.permitState = 0 /\ st'.previewScrubbed = 1 /\
    os_media_sm_os_media_sm_domain_reuse_ok_typed st'.sessState st'.permitState st'.previewScrubbed = 1 /\
    os_media_sm_os_media_sm_domain_reuse_ok_typed st'.sessState st'.permitState 0 = 0 := by
  dsimp only [mediaStepNext]
  refine ⟨rfl, rfl, revoke_enables_clean_domain_reuse st.sessState st.permitState st.previewScrubbed st.hSess, ?_⟩
  have hst_in : inFix61 (os_media_sm_os_media_sm_revoke_step_typed st.sessState) := by
    unfold os_media_sm_os_media_sm_revoke_step_typed inFix61; split <;> omega
  rcases reuse_01 (os_media_sm_os_media_sm_revoke_step_typed st.sessState) 0 0 with h0 | h1v
  . exact h0
  . have hc := (domain_reuse_ok_iff _ 0 0 hst_in (by unfold inFix61; omega) (by unfold inFix61; omega)).mp h1v
    omega

structure ShutterStep where
  sst : Int
  hst : Int
  seq : Int
  sb : Int
  maxb : Int
  pub : Int
  lat : Int
  pres : Int
  arm : Int
  lk : Int
  q : Int
  h1 : inFix61 sst
  h2 : inFix61 hst
  h3 : inFix61 seq
  h4 : inFix61 sb
  h5 : inFix61 maxb
  h6 : inFix61 pub
  h7 : inFix61 lat
  h8 : inFix61 pres
  h9 : inFix61 arm
  h10 : inFix61 lk
  h11 : inFix61 q

def shutterEval (tok lseq : Int) (s : ShutterStep) : Int :=
  os_media_sm_os_media_sm_shutter_step_typed
    s.sst s.hst tok s.seq lseq s.sb s.maxb s.pub s.lat s.pres s.arm s.lk s.q

def countShutters (tok lseq : Int) : List ShutterStep -> Nat
  | [] => 0
  | s :: rest =>
      let ok := shutterEval tok lseq s
      (if ok = 1 then 1 else 0) +
      countShutters (os_media_sm_os_media_sm_shutter_next_token_typed tok ok)
                    (os_media_sm_os_media_sm_shutter_next_seq_typed s.seq lseq ok)
                    rest

def finalShutterSeq (tok lseq : Int) : List ShutterStep -> Int
  | [] => lseq
  | s :: rest =>
      let ok := shutterEval tok lseq s
      finalShutterSeq (os_media_sm_os_media_sm_shutter_next_token_typed tok ok)
                      (os_media_sm_os_media_sm_shutter_next_seq_typed s.seq lseq ok)
                      rest

def allShuttersBounded (tok lseq : Int) : List ShutterStep -> Prop
  | [] => True
  | s :: rest =>
      let ok := shutterEval tok lseq s
      (ok = 1 -> 1 <= s.sb /\ s.sb <= s.maxb /\ s.maxb <= MSM_STILL_MAX_BYTES /\ s.pub = 1 /\ s.seq > lseq) /\
      allShuttersBounded (os_media_sm_os_media_sm_shutter_next_token_typed tok ok)
                         (os_media_sm_os_media_sm_shutter_next_seq_typed s.seq lseq ok)
                         rest

-- Multi-step trace theorem 5 (helper first): spent shutter token (0) NEVER fires across any trace.
theorem media_trace_spent_shutter_never_refires (lseq : Int) (hl : inFix61 lseq)
    (trace : List ShutterStep) :
    countShutters 0 lseq trace = 0 /\ allShuttersBounded 0 lseq trace := by
  induction trace generalizing lseq with
  | nil => exact ⟨rfl, True.intro⟩
  | cons s rest ih =>
    unfold countShutters allShuttersBounded
    dsimp only
    have h0 : shutterEval 0 lseq s = 0 :=
      shutter_requires_fresh_token_and_advancing_seq s.sst s.hst 0 s.seq lseq s.sb s.maxb s.pub
        s.lat s.pres s.arm s.lk s.q s.h1 s.h2 (by unfold inFix61; omega) s.h3 hl
        s.h4 s.h5 s.h6 s.h7 s.h8 s.h9 s.h10 s.h11 (Or.inl (by omega))
    rw [h0]
    have htok0 : os_media_sm_os_media_sm_shutter_next_token_typed 0 0 = 0 :=
      shutter_next_token_zero_absorbing 0 (by unfold inFix61; omega)
    have hseq0 : os_media_sm_os_media_sm_shutter_next_seq_typed s.seq lseq 0 = lseq := by
      unfold os_media_sm_os_media_sm_shutter_next_seq_typed
      rw [w0, w1]
      have hnot : Not ((if _ : (0 : Int) = 1 then
          if _ : aFxWrap (os_media_sm_os_media_sm_ts_ok_typed lseq) = 1 then
            if _ : aFxWrap (os_media_sm_os_media_sm_id_ok_typed s.seq) = 1 then
              decide (aFxWrap s.seq > aFxWrap lseq)
            else false
          else false
        else false) = true) := by simp
      exact dite_eq_right hnot
    rw [htok0, hseq0]
    have hne : Not ((0 : Int) = 1) := by omega
    rw [ite_eq_right hne, Nat.zero_add]
    have hrest := ih lseq hl
    exact ⟨hrest.1, ⟨fun hc => absurd hc hne, hrest.2⟩⟩

-- Multi-step trace theorem 4: Trusted-Shutter Single-Shot Burn — starting from tok = 1,
-- at most 1 still fires across ANY List ShutterStep, and every fired still is strictly bounded.
theorem media_trace_shutter_single_shot_burn (lseq : Int) (hl : inFix61 lseq)
    (trace : List ShutterStep) :
    countShutters 1 lseq trace <= 1 /\ allShuttersBounded 1 lseq trace := by
  induction trace generalizing lseq with
  | nil =>
    unfold countShutters allShuttersBounded
    exact ⟨by omega, True.intro⟩
  | cons s rest ih =>
    unfold countShutters allShuttersBounded
    dsimp only
    by_cases hok : shutterEval 1 lseq s = 1
    . have hc := (shutter_step_iff s.sst s.hst 1 s.seq lseq s.sb s.maxb s.pub
                    s.lat s.pres s.arm s.lk s.q s.h1 s.h2 (by unfold inFix61; omega) s.h3 hl
                    s.h4 s.h5 s.h6 s.h7 s.h8 s.h9 s.h10 s.h11).mp hok
      have htok0 : os_media_sm_os_media_sm_shutter_next_token_typed 1 1 = 0 :=
        (shutter_next_token_burns_permanently 1 1 (by unfold inFix61; omega) (by unfold inFix61; omega)).1 rfl
      have hseq1 : os_media_sm_os_media_sm_shutter_next_seq_typed s.seq lseq 1 = s.seq :=
        (shutter_next_seq_monotone_and_advances s.seq lseq 1 s.h3 hl (by unfold inFix61; omega)).2
          ⟨rfl, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
      rw [hok, htok0, hseq1]
      have h1eq1 : (1 : Int) = 1 := rfl
      rw [ite_eq_left h1eq1]
      have hrest := media_trace_spent_shutter_never_refires s.seq s.h3 rest
      refine ⟨by rw [hrest.1]; omega, ⟨fun _ => ?_, hrest.2⟩⟩
      omega
    . have h0 : shutterEval 1 lseq s = 0 := by
        unfold shutterEval os_media_sm_os_media_sm_shutter_step_typed at hok |-
        rw [dite_10_eq_0]; intro ht; exact hok ((dite_10_eq_1).mpr ht)
      have htok1 : os_media_sm_os_media_sm_shutter_next_token_typed 1 0 = 1 :=
        (shutter_next_token_burns_permanently 1 0 (by unfold inFix61; omega) (by unfold inFix61; omega)).2
          ⟨rfl, by omega⟩
      have hseq0 : os_media_sm_os_media_sm_shutter_next_seq_typed s.seq lseq 0 = lseq := by
        unfold os_media_sm_os_media_sm_shutter_next_seq_typed
        rw [w0, w1]
        have hnot : Not ((if _ : (0 : Int) = 1 then
            if _ : aFxWrap (os_media_sm_os_media_sm_ts_ok_typed lseq) = 1 then
              if _ : aFxWrap (os_media_sm_os_media_sm_id_ok_typed s.seq) = 1 then
                decide (aFxWrap s.seq > aFxWrap lseq)
              else false
            else false
          else false) = true) := by simp
        exact dite_eq_right hnot
      rw [h0, htok1, hseq0]
      have hne : Not ((0 : Int) = 1) := by omega
      rw [ite_eq_right hne, Nat.zero_add]
      have hrest := ih lseq hl
      exact ⟨hrest.1, ⟨fun hc => absurd hc hne, hrest.2⟩⟩

-- Multi-step trace theorem 6: across ANY List ShutterStep, last_shutter_seq is monotone non-decreasing.
theorem media_trace_shutter_seq_monotone (tok lseq : Int) (ht : inFix61 tok) (hl : inFix61 lseq)
    (trace : List ShutterStep) :
    finalShutterSeq tok lseq trace >= lseq := by
  induction trace generalizing tok lseq with
  | nil => unfold finalShutterSeq; omega
  | cons s rest ih =>
    unfold finalShutterSeq
    dsimp only
    have hok_in : inFix61 (shutterEval tok lseq s) := by
      rcases shutter_01 s.sst s.hst tok s.seq lseq s.sb s.maxb s.pub s.lat s.pres s.arm s.lk s.q with h0 | h1
      . unfold shutterEval; rw [h0]; unfold inFix61; omega
      . unfold shutterEval; rw [h1]; unfold inFix61; omega
    have hnt_in : inFix61 (os_media_sm_os_media_sm_shutter_next_token_typed tok (shutterEval tok lseq s)) := by
      unfold os_media_sm_os_media_sm_shutter_next_token_typed inFix61
      by_cases hc : ((decide (aFxWrap tok = aFxWrap 1)) && (!(decide (aFxWrap (shutterEval tok lseq s) = aFxWrap 1)))) = true
      . rw [dite_eq_left hc]; omega
      . rw [dite_eq_right hc]; omega
    have hns_in : inFix61 (os_media_sm_os_media_sm_shutter_next_seq_typed s.seq lseq (shutterEval tok lseq s)) := by
      unfold os_media_sm_os_media_sm_shutter_next_seq_typed
      by_cases hc : (if _ : aFxWrap (shutterEval tok lseq s) = aFxWrap 1 then
          if _ : aFxWrap (os_media_sm_os_media_sm_ts_ok_typed lseq) = aFxWrap 1 then
            if _ : aFxWrap (os_media_sm_os_media_sm_id_ok_typed s.seq) = aFxWrap 1 then
              decide (aFxWrap s.seq > aFxWrap lseq)
            else false
          else false
        else false) = true
      . rw [dite_eq_left hc]; exact s.h3
      . rw [dite_eq_right hc]; exact hl
    have hstep := (shutter_next_seq_monotone_and_advances s.seq lseq (shutterEval tok lseq s) s.h3 hl hok_in).1
    have hrest := ih _ _ hnt_in hns_in
    omega

-- Multi-step trace theorem 7: Lock-Screen Fence — across ANY List MediaStep where every step
-- has screen_locked = 1, ZERO preview, still, or PCM deliveries succeed.
theorem media_trace_lock_screen_blocks_all_capture (st : MediaState) (trace : List MediaStep)
    (hlocked : ∀ s ∈ trace, mediaStepLocked s) :
    countDeliveries st trace = 0 := by
  induction trace generalizing st with
  | nil => rfl
  | cons step rest ih =>
    unfold countDeliveries
    have hs := hlocked step (List.mem_cons_self)
    have hrest_lk : ∀ s ∈ rest, mediaStepLocked s := fun s hm => hlocked s (List.mem_cons_of_mem step hm)
    have h0 : mediaStepDeliverOk st step = 0 := by
      cases step with
      | preview kind hst ob lb od ld og lg ce lce now exp lat pres arm lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
        unfold mediaStepLocked at hs; unfold mediaStepDeliverOk
        exact preview_blocked_when_locked_or_quarantined kind st.sessState hst ob lb od ld og lg
          st.permitState ce lce now exp lat pres arm st.previewScrubbed lk q
          h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15 st.hScrub h16 h17
          (Or.inl hs)
      | still kind hst ob lb od ld og lg ce lce now exp lat pres arm sb maxb pub lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
        unfold mediaStepLocked at hs; unfold mediaStepDeliverOk
        exact still_blocked_when_locked_or_quarantined kind st.sessState hst ob lb od ld og lg
          st.permitState ce lce now exp lat pres arm sb maxb pub lk q
          h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 h19 h20 (Or.inl hs)
      | pcm kind hst ob lb od ld og lg ce lce now exp lat pres arm frames lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
        unfold mediaStepLocked at hs; unfold mediaStepDeliverOk
        exact pcm_requires_indicator_and_clear_fence kind st.sessState hst ob lb od ld og lg
          st.permitState ce lce now exp lat pres arm frames lk q
          h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 (Or.inr (Or.inr (Or.inl hs)))
      | revoke => rfl
    rw [h0]
    have hne : Not ((0 : Int) = 1) := by omega
    rw [ite_eq_right hne, Nat.zero_add]
    exact ih (mediaStepNext st step) hrest_lk

-- Multi-step trace theorem 8: Quarantine Fence — across ANY List MediaStep where every step
-- has quarantined = 1, ZERO preview, still, or PCM deliveries succeed.
theorem media_trace_quarantine_blocks_all_capture (st : MediaState) (trace : List MediaStep)
    (hquar : ∀ s ∈ trace, mediaStepQuarantined s) :
    countDeliveries st trace = 0 := by
  induction trace generalizing st with
  | nil => rfl
  | cons step rest ih =>
    unfold countDeliveries
    have hs := hquar step (List.mem_cons_self)
    have hrest_q : ∀ s ∈ rest, mediaStepQuarantined s := fun s hm => hquar s (List.mem_cons_of_mem step hm)
    have h0 : mediaStepDeliverOk st step = 0 := by
      cases step with
      | preview kind hst ob lb od ld og lg ce lce now exp lat pres arm lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
        unfold mediaStepQuarantined at hs; unfold mediaStepDeliverOk
        exact preview_blocked_when_locked_or_quarantined kind st.sessState hst ob lb od ld og lg
          st.permitState ce lce now exp lat pres arm st.previewScrubbed lk q
          h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15 st.hScrub h16 h17
          (Or.inr hs)
      | still kind hst ob lb od ld og lg ce lce now exp lat pres arm sb maxb pub lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
        unfold mediaStepQuarantined at hs; unfold mediaStepDeliverOk
        exact still_blocked_when_locked_or_quarantined kind st.sessState hst ob lb od ld og lg
          st.permitState ce lce now exp lat pres arm sb maxb pub lk q
          h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 h19 h20 (Or.inr hs)
      | pcm kind hst ob lb od ld og lg ce lce now exp lat pres arm frames lk q
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
        unfold mediaStepQuarantined at hs; unfold mediaStepDeliverOk
        exact pcm_requires_indicator_and_clear_fence kind st.sessState hst ob lb od ld og lg
          st.permitState ce lce now exp lat pres arm frames lk q
          h1 st.hSess h2 h3 h4 h5 h6 h7 h8 st.hPerm h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 (Or.inr (Or.inr (Or.inr hs)))
      | revoke => rfl
    rw [h0]
    have hne : Not ((0 : Int) = 1) := by omega
    rw [ite_eq_right hne, Nat.zero_add]
    exact ih (mediaStepNext st step) hrest_q

end OsUiMediaSmSafety

-- ===========================================================================
-- Mandatory #print axioms audit for every public theorem (48 theorems)
-- ===========================================================================
#print axioms OsUiMediaSmSafety.id_ok_iff
#print axioms OsUiMediaSmSafety.ts_ok_iff
#print axioms OsUiMediaSmSafety.fence_clear_iff
#print axioms OsUiMediaSmSafety.fence_blocks_locked_or_quarantined
#print axioms OsUiMediaSmSafety.indicator_latched_iff
#print axioms OsUiMediaSmSafety.indicator_requires_presented_ge_arm
#print axioms OsUiMediaSmSafety.owner_match_iff
#print axioms OsUiMediaSmSafety.owner_match_rejects_mismatch
#print axioms OsUiMediaSmSafety.permit_active_iff
#print axioms OsUiMediaSmSafety.permit_rejects_revoked_or_expired
#print axioms OsUiMediaSmSafety.permit_rejects_epoch_mismatch
#print axioms OsUiMediaSmSafety.id_ts_zero_boundary
#print axioms OsUiMediaSmSafety.preview_deliver_ok_iff
#print axioms OsUiMediaSmSafety.preview_requires_camera_active_on
#print axioms OsUiMediaSmSafety.preview_requires_indicator_latched
#print axioms OsUiMediaSmSafety.preview_blocked_when_revoked_or_scrubbed
#print axioms OsUiMediaSmSafety.preview_blocked_when_locked_or_quarantined
#print axioms OsUiMediaSmSafety.still_deliver_ok_iff
#print axioms OsUiMediaSmSafety.still_requires_indicator_latched
#print axioms OsUiMediaSmSafety.still_requires_bounded_single_object
#print axioms OsUiMediaSmSafety.still_blocked_when_locked_or_quarantined
#print axioms OsUiMediaSmSafety.pcm_deliver_ok_iff
#print axioms OsUiMediaSmSafety.pcm_requires_mic_and_exact_960_frames
#print axioms OsUiMediaSmSafety.pcm_requires_indicator_and_clear_fence
#print axioms OsUiMediaSmSafety.revoke_step_spec
#print axioms OsUiMediaSmSafety.revoke_next_permit_always_zero
#print axioms OsUiMediaSmSafety.revoke_next_scrubbed_always_one
#print axioms OsUiMediaSmSafety.revoke_immediately_blocks_preview
#print axioms OsUiMediaSmSafety.revoke_immediately_blocks_still
#print axioms OsUiMediaSmSafety.revoke_immediately_blocks_pcm
#print axioms OsUiMediaSmSafety.domain_reuse_ok_iff
#print axioms OsUiMediaSmSafety.revoke_enables_clean_domain_reuse
#print axioms OsUiMediaSmSafety.shutter_step_iff
#print axioms OsUiMediaSmSafety.shutter_requires_fresh_token_and_advancing_seq
#print axioms OsUiMediaSmSafety.shutter_requires_bounded_single_still
#print axioms OsUiMediaSmSafety.shutter_requires_indicator_latched
#print axioms OsUiMediaSmSafety.shutter_blocked_when_locked_or_quarantined
#print axioms OsUiMediaSmSafety.shutter_next_token_burns_permanently
#print axioms OsUiMediaSmSafety.shutter_next_token_zero_absorbing
#print axioms OsUiMediaSmSafety.shutter_next_seq_monotone_and_advances
#print axioms OsUiMediaSmSafety.media_trace_indicator_before_capture
#print axioms OsUiMediaSmSafety.media_trace_revocation_blocks_all_subsequent_delivery
#print axioms OsUiMediaSmSafety.media_trace_revocation_enforces_scrub_before_reuse
#print axioms OsUiMediaSmSafety.media_trace_shutter_single_shot_burn
#print axioms OsUiMediaSmSafety.media_trace_spent_shutter_never_refires
#print axioms OsUiMediaSmSafety.media_trace_shutter_seq_monotone
#print axioms OsUiMediaSmSafety.media_trace_lock_screen_blocks_all_capture
#print axioms OsUiMediaSmSafety.media_trace_quarantine_blocks_all_capture
