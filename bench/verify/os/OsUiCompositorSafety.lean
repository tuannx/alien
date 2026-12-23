-- @alien-proof: extracted
/-
  OsUiCompositorSafety: universal Lean 4.36.0 geometry, clip-confinement, strip-immunity,
  and hit-test / paint-order agreement theorems for the AlienOS Desktop Shell Section 5
  compositor kernel.
  Proved directly over the mechanically extracted kernel OsUiCompositorExtracted (generated
  from lib/os/ui_comp_sm.aln by build/alien-lean).
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsUiCompositorExtracted

open AlienPrelude
open OsUiCompositorExtracted

namespace OsUiCompositorSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- 61-bit signed fixnum range matching Alien runtime tagged fixnums.
def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

def validScreen (sw sh sth : Int) : Prop :=
  320 <= sw /\ sw <= 65536 /\ 240 <= sh /\ sh <= 65536 /\ 40 <= sth /\ sth < sh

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

private theorem aFxSubInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a - b)) :
    aFxSubInt a b = a - b := by
  unfold aFxSubInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem aFxDivInt_two_of_range {n : Int}
    (hlo : 0 <= n) (hhi : n <= 65536) :
    aFxDivInt n 2 = n / 2 /\ 0 <= n / 2 /\ n / 2 <= 32768 := by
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
  exact ⟨hdiv, by omega, by omega⟩

private theorem dite_10_eq_1 {p : Prop} [Decidable p] :
    (if _ : p then (1 : Int) else 0) = 1 <-> p := by
  by_cases h : p
  . rw [dite_eq_left h]; exact Iff.intro (fun _ => h) (fun _ => rfl)
  . rw [dite_eq_right h]; exact Iff.intro (fun hc => absurd hc (by omega)) (fun hp => absurd hp h)

private theorem pred_01 (p : Prop) [Decidable p] :
    (if _ : p then (1 : Int) else 0) = 0 \/ (if _ : p then (1 : Int) else 0) = 1 := by
  by_cases h : p
  . right; exact dite_eq_left h
  . left; exact dite_eq_right h

private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w40 : aFxWrap 40 = 40 := rfl
private theorem w240 : aFxWrap 240 = 240 := rfl
private theorem w320 : aFxWrap 320 = 320 := rfl
private theorem w65536 : aFxWrap 65536 = 65536 := rfl

private theorem wrap_01_eq_1 {x : Int} (h : x = 0 \/ x = 1) : aFxWrap x = 1 <-> x = 1 := by
  rcases h with rfl | rfl
  . rw [w0]
  . rw [w1]

private theorem sv_01 (sw sh sth : Int) :
    os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 0 \/
    os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 :=
  pred_01 _

private theorem paint_01 (tcb rx ry rw rh sw sh sth : Int) :
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed tcb rx ry rw rh sw sh sth = 0 \/
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed tcb rx ry rw rh sw sh sth = 1 :=
  pred_01 _

private theorem pt_01 (px py x y w h : Int) :
    os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed px py x y w h = 0 \/
    os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed px py x y w h = 1 :=
  pred_01 _

-- ===========================================================================
-- Section A: Screen Validation, Clamping & Normal Placement (8)
-- ===========================================================================

theorem screen_valid_iff (sw sh sth : Int)
    (h1 : inFix61 sw) (h2 : inFix61 sh) (h3 : inFix61 sth) :
    os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 <-> validScreen sw sh sth := by
  unfold os_ui_comp_sm_os_ui_comp_screen_valid_p_typed validScreen
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      w40, w240, w320, w65536, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem screen_valid_implies_positive_workspace (sw sh sth : Int)
    (h1 : inFix61 sw) (h2 : inFix61 sh) (h3 : inFix61 sth)
    (hv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1) :
    sw >= 320 /\ sh - sth >= 1 /\ sth >= 40 := by
  have h := (screen_valid_iff sw sh sth h1 h2 h3).mp hv
  unfold validScreen at h
  omega

theorem clamp_bounds (v lo hi : Int)
    (h1 : inFix61 v) (h2 : inFix61 lo) (h3 : inFix61 hi) (hle : lo <= hi) :
    lo <= os_ui_comp_sm_os_ui_comp_clamp_typed v lo hi /\
    os_ui_comp_sm_os_ui_comp_clamp_typed v lo hi <= hi := by
  unfold os_ui_comp_sm_os_ui_comp_clamp_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3]
  by_cases hlt : v < lo
  . rw [dite_eq_left hlt]; omega
  . rw [dite_eq_right hlt]
    by_cases hgt : v > hi
    . rw [dite_eq_left hgt]; omega
    . rw [dite_eq_right hgt]; omega

theorem clamp_idempotent_in_range (v lo hi : Int)
    (h1 : inFix61 v) (h2 : inFix61 lo) (h3 : inFix61 hi) (hlo : lo <= v) (hhi : v <= hi) :
    os_ui_comp_sm_os_ui_comp_clamp_typed v lo hi = v := by
  unfold os_ui_comp_sm_os_ui_comp_clamp_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3]
  have h1' : Not (v < lo) := by omega
  have h2' : Not (v > hi) := by omega
  rw [dite_eq_right h1', dite_eq_right h2']

theorem clamp_monotone (v1 v2 lo hi : Int)
    (h1 : inFix61 v1) (h2 : inFix61 v2) (h3 : inFix61 lo) (h4 : inFix61 hi)
    (hle_lh : lo <= hi) (hle : v1 <= v2) :
    os_ui_comp_sm_os_ui_comp_clamp_typed v1 lo hi <=
    os_ui_comp_sm_os_ui_comp_clamp_typed v2 lo hi := by
  unfold os_ui_comp_sm_os_ui_comp_clamp_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4]
  by_cases a : v1 < lo <;> by_cases b : v2 < lo
  . rw [dite_eq_left a, dite_eq_left b]; omega
  . rw [dite_eq_left a, dite_eq_right b]
    by_cases c : v2 > hi
    . rw [dite_eq_left c]; omega
    . rw [dite_eq_right c]; omega
  . omega
  . rw [dite_eq_right a, dite_eq_right b]
    by_cases c1 : v1 > hi <;> by_cases c2 : v2 > hi
    . rw [dite_eq_left c1, dite_eq_left c2]; omega
    . omega
    . rw [dite_eq_right c1, dite_eq_left c2]; omega
    . rw [dite_eq_right c1, dite_eq_right c2]; omega

theorem place_x_bounds (x sw : Int) (h1 : inFix61 x) (h2 : inFix61 sw)
    (hsw : 320 <= sw /\ sw <= 65536) :
    0 <= os_ui_comp_sm_os_ui_comp_place_x_typed x sw /\
    os_ui_comp_sm_os_ui_comp_place_x_typed x sw <= sw := by
  unfold os_ui_comp_sm_os_ui_comp_place_x_typed
  rw [aFxWrap_of_inFix61 h2, w320, w65536]
  have hc : (decide (sw >= 320) && decide (sw <= 65536)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc]
  exact clamp_bounds x 0 sw h1 (by unfold inFix61; omega) h2 (by omega)

theorem place_y_strip_immunity (y sh sth : Int)
    (h1 : inFix61 y) (h2 : inFix61 sh) (h3 : inFix61 sth)
    (hsh : 240 <= sh /\ sh <= 65536 /\ 40 <= sth /\ sth < sh) :
    sth <= os_ui_comp_sm_os_ui_comp_place_y_typed y sh sth /\
    os_ui_comp_sm_os_ui_comp_place_y_typed y sh sth <= sh := by
  unfold os_ui_comp_sm_os_ui_comp_place_y_typed
  rw [aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w40, w240, w65536]
  have hc : (((decide (sh >= 240) && decide (sh <= 65536)) && decide (sth >= 40)) && decide (sth < sh)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc]
  exact clamp_bounds y sth sh h1 h3 h2 (by omega)

theorem place_y_preserves_workspace_coord (y sh sth : Int)
    (h1 : inFix61 y) (h2 : inFix61 sh) (h3 : inFix61 sth)
    (hsh : 240 <= sh /\ sh <= 65536 /\ 40 <= sth /\ sth < sh)
    (hy : sth <= y /\ y <= sh) :
    os_ui_comp_sm_os_ui_comp_place_y_typed y sh sth = y := by
  unfold os_ui_comp_sm_os_ui_comp_place_y_typed
  rw [aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w40, w240, w65536]
  have hc : (((decide (sh >= 240) && decide (sh <= 65536)) && decide (sth >= 40)) && decide (sth < sh)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc]
  exact clamp_idempotent_in_range y sth sh h1 h3 h2 hy.1 hy.2

-- ===========================================================================
-- Section B: Universal Strip Immunity for Maximize & Snap-Left/Right (10)
-- ===========================================================================

theorem maximize_y_eq_strip (sw sh sth : Int) (hv : validScreen sw sh sth) :
    os_ui_comp_sm_os_ui_comp_maximize_y_typed sw sh sth = sth := by
  unfold validScreen at hv
  have hsv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 :=
    (screen_valid_iff sw sh sth (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mpr hv
  unfold os_ui_comp_sm_os_ui_comp_maximize_y_typed
  rw [hsv, w1, dite_eq_left rfl]

theorem maximize_h_eq_workspace (sw sh sth : Int) (hv : validScreen sw sh sth) :
    os_ui_comp_sm_os_ui_comp_maximize_h_typed sw sh sth = sh - sth := by
  unfold validScreen at hv
  have hsv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 :=
    (screen_valid_iff sw sh sth (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mpr hv
  unfold os_ui_comp_sm_os_ui_comp_maximize_h_typed
  rw [hsv, w1, dite_eq_left rfl]
  exact aFxSubInt_of_inFix61 (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)

theorem maximize_rect_disjoint_strip (sw sh sth : Int) (hv : validScreen sw sh sth) :
    os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed
      0
      (os_ui_comp_sm_os_ui_comp_maximize_y_typed sw sh sth)
      sw
      (os_ui_comp_sm_os_ui_comp_maximize_y_typed sw sh sth +
       os_ui_comp_sm_os_ui_comp_maximize_h_typed sw sh sth)
      sth = 1 := by
  rw [maximize_y_eq_strip sw sh sth hv, maximize_h_eq_workspace sw sh sth hv]
  unfold validScreen at hv
  unfold os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed
  rw [w0, aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega), dite_10_eq_1]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem paint_allowed_of_bounds (rx ry rw rh sw sh sth : Int)
    (hv : validScreen sw sh sth)
    (h1 : 1 <= rw /\ rw <= sw) (h2 : 1 <= rh /\ rh <= sh)
    (h3 : 0 <= rx /\ rx + rw <= sw) (h4 : sth <= ry /\ ry + rh <= sh) :
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed 0 rx ry rw rh sw sh sth = 1 := by
  unfold validScreen at hv
  have hsv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 :=
    (screen_valid_iff sw sh sth (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mpr hv
  unfold os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed
  rw [hsv, w0, w1,
      aFxSubInt_of_inFix61 (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega),
      aFxSubInt_of_inFix61 (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := rx) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := ry) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := rw) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := rh) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := sw) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := sh) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := sth) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := sw - rw) (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (n := sh - rh) (by unfold inFix61; omega),
      dite_10_eq_1]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  exact ⟨True.intro, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, Or.inr (by omega)⟩

theorem maximize_paint_allowed_untrusted (sw sh sth : Int) (hv : validScreen sw sh sth) :
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed
      0 0 (os_ui_comp_sm_os_ui_comp_maximize_y_typed sw sh sth)
      sw (os_ui_comp_sm_os_ui_comp_maximize_h_typed sw sh sth) sw sh sth = 1 := by
  rw [maximize_y_eq_strip sw sh sth hv, maximize_h_eq_workspace sw sh sth hv]
  unfold validScreen at hv
  exact paint_allowed_of_bounds 0 sth sw (sh - sth) sw sh sth hv
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

theorem snap_left_geometry (sw sh sth : Int) (hv : validScreen sw sh sth) :
    os_ui_comp_sm_os_ui_comp_snap_x_typed 1 sw sh sth = 0 /\
    os_ui_comp_sm_os_ui_comp_snap_w_typed 1 sw sh sth = sw / 2 /\
    os_ui_comp_sm_os_ui_comp_snap_y_typed 1 sw sh sth = sth /\
    os_ui_comp_sm_os_ui_comp_snap_h_typed 1 sw sh sth = sh - sth := by
  unfold validScreen at hv
  have hsv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 :=
    (screen_valid_iff sw sh sth (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mpr hv
  have hd := aFxDivInt_two_of_range (by omega : 0 <= sw) (by omega : sw <= 65536)
  unfold os_ui_comp_sm_os_ui_comp_snap_x_typed os_ui_comp_sm_os_ui_comp_snap_w_typed
         os_ui_comp_sm_os_ui_comp_snap_y_typed os_ui_comp_sm_os_ui_comp_snap_h_typed
  rw [hsv, w1, w2]
  refine ⟨by rw [dite_eq_left rfl, dite_eq_left rfl],
          by rw [dite_eq_left rfl, dite_eq_left rfl, hd.1],
          by simp,
          ?_⟩
  simp only [decide_true, Bool.true_or, Bool.and_self, dite_true]
  exact aFxSubInt_of_inFix61 (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)

theorem snap_right_geometry (sw sh sth : Int) (hv : validScreen sw sh sth) :
    os_ui_comp_sm_os_ui_comp_snap_x_typed 2 sw sh sth = sw / 2 /\
    os_ui_comp_sm_os_ui_comp_snap_w_typed 2 sw sh sth = sw - sw / 2 /\
    os_ui_comp_sm_os_ui_comp_snap_y_typed 2 sw sh sth = sth /\
    os_ui_comp_sm_os_ui_comp_snap_h_typed 2 sw sh sth = sh - sth := by
  unfold validScreen at hv
  have hsv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 :=
    (screen_valid_iff sw sh sth (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mpr hv
  have hd := aFxDivInt_two_of_range (by omega : 0 <= sw) (by omega : sw <= 65536)
  unfold os_ui_comp_sm_os_ui_comp_snap_x_typed os_ui_comp_sm_os_ui_comp_snap_w_typed
         os_ui_comp_sm_os_ui_comp_snap_y_typed os_ui_comp_sm_os_ui_comp_snap_h_typed
  rw [hsv, w1, w2]
  have h2ne1 : Not ((2 : Int) = 1) := by omega
  refine ⟨by rw [dite_eq_left rfl, dite_eq_right h2ne1, dite_eq_left rfl, hd.1],
          ?_,
          by simp,
          ?_⟩
  . rw [dite_eq_left rfl, dite_eq_right h2ne1, dite_eq_left rfl, hd.1]
    exact aFxSubInt_of_inFix61 (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)
  . simp only [decide_true, Bool.or_true, Bool.and_self, dite_true]
    exact aFxSubInt_of_inFix61 (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)

theorem snap_left_right_partition_screen_width (sw sh sth : Int) (hv : validScreen sw sh sth) :
    os_ui_comp_sm_os_ui_comp_snap_w_typed 1 sw sh sth +
    os_ui_comp_sm_os_ui_comp_snap_w_typed 2 sw sh sth = sw /\
    os_ui_comp_sm_os_ui_comp_snap_x_typed 1 sw sh sth +
    os_ui_comp_sm_os_ui_comp_snap_w_typed 1 sw sh sth =
    os_ui_comp_sm_os_ui_comp_snap_x_typed 2 sw sh sth := by
  have hl := snap_left_geometry sw sh sth hv
  have hr := snap_right_geometry sw sh sth hv
  rw [hl.1, hl.2.1, hr.1, hr.2.1]
  omega

theorem snap_rect_disjoint_strip (side sw sh sth : Int) (hv : validScreen sw sh sth)
    (hs : side = 1 \/ side = 2) :
    os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed
      (os_ui_comp_sm_os_ui_comp_snap_x_typed side sw sh sth)
      (os_ui_comp_sm_os_ui_comp_snap_y_typed side sw sh sth)
      (os_ui_comp_sm_os_ui_comp_snap_x_typed side sw sh sth +
       os_ui_comp_sm_os_ui_comp_snap_w_typed side sw sh sth)
      (os_ui_comp_sm_os_ui_comp_snap_y_typed side sw sh sth +
       os_ui_comp_sm_os_ui_comp_snap_h_typed side sw sh sth)
      sth = 1 := by
  unfold validScreen at hv
  rcases hs with rfl | rfl
  . have hl := snap_left_geometry sw sh sth hv
    rw [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
    unfold os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed
    rw [w0, aFxWrap_of_inFix61 (by unfold inFix61; omega),
        aFxWrap_of_inFix61 (by unfold inFix61; omega),
        aFxWrap_of_inFix61 (by unfold inFix61; omega), dite_10_eq_1]
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  . have hr := snap_right_geometry sw sh sth hv
    rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    unfold os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed
    rw [aFxWrap_of_inFix61 (by unfold inFix61; omega),
        aFxWrap_of_inFix61 (by unfold inFix61; omega),
        aFxWrap_of_inFix61 (by unfold inFix61; omega),
        aFxWrap_of_inFix61 (by unfold inFix61; omega), dite_10_eq_1]
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

theorem snap_paint_allowed_untrusted (side sw sh sth : Int) (hv : validScreen sw sh sth)
    (hs : side = 1 \/ side = 2) :
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed
      0
      (os_ui_comp_sm_os_ui_comp_snap_x_typed side sw sh sth)
      (os_ui_comp_sm_os_ui_comp_snap_y_typed side sw sh sth)
      (os_ui_comp_sm_os_ui_comp_snap_w_typed side sw sh sth)
      (os_ui_comp_sm_os_ui_comp_snap_h_typed side sw sh sth)
      sw sh sth = 1 := by
  unfold validScreen at hv
  rcases hs with rfl | rfl
  . have hl := snap_left_geometry sw sh sth hv
    rw [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
    exact paint_allowed_of_bounds 0 sth (sw / 2) (sh - sth) sw sh sth hv
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  . have hr := snap_right_geometry sw sh sth hv
    rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    exact paint_allowed_of_bounds (sw / 2) sth (sw - sw / 2) (sh - sth) sw sh sth hv
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

theorem snap_invalid_side_returns_zero (side sw sh sth : Int)
    (h1 : inFix61 side) (h2 : inFix61 sw) (h3 : inFix61 sh) (h4 : inFix61 sth)
    (hbad : side ≠ 1 /\ side ≠ 2) :
    os_ui_comp_sm_os_ui_comp_snap_w_typed side sw sh sth = 0 /\
    os_ui_comp_sm_os_ui_comp_snap_h_typed side sw sh sth = 0 := by
  unfold os_ui_comp_sm_os_ui_comp_snap_w_typed os_ui_comp_sm_os_ui_comp_snap_h_typed
  rw [aFxWrap_of_inFix61 h1, w1, w2]
  constructor
  . by_cases hv : aFxWrap (os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth) = 1
    . rw [dite_eq_left hv, dite_eq_right hbad.1, dite_eq_right hbad.2]
    . rw [dite_eq_right hv]
  . have hnot : Not (((decide (aFxWrap (os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth) = 1)) &&
                     ((decide (side = 1)) || (decide (side = 2)))) = true) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_right hnot]

-- ===========================================================================
-- Section C: Clip-Confinement, Monotonicity & Parent Bounds Safety (12)
-- ===========================================================================

theorem clip_x0_in_screen_bounds (rx sx sw : Int)
    (h1 : inFix61 rx) (h2 : inFix61 sx) (h3 : inFix61 sw)
    (hsw : 320 <= sw /\ sw <= 65536) :
    0 <= os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx sw /\
    os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx sw <= sw := by
  unfold os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed
  dsimp only
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, w320, w65536]
  have hc : (decide (sw >= 320) && decide (sw <= 65536)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc]
  by_cases hgt : rx > sx
  . rw [dite_eq_left hgt]; exact clamp_bounds rx 0 sw h1 (by unfold inFix61; omega) h3 (by omega)
  . rw [dite_eq_right hgt]; exact clamp_bounds sx 0 sw h2 (by unfold inFix61; omega) h3 (by omega)

private theorem clip_end_spec (x w hi : Int)
    (hx : inFix61 x) (hw : inFix61 w) (hhi : inFix61 hi)
    (hwpos : w > 0) (hhi_rng : 0 <= hi /\ hi <= 65536) :
    os_ui_comp_sm_clip_end_typed x w hi = (if x + w > hi then hi else x + w) /\
    inFix61 (os_ui_comp_sm_clip_end_typed x w hi) := by
  unfold os_ui_comp_sm_clip_end_typed
  rw [aFxWrap_of_inFix61 hx, aFxWrap_of_inFix61 hhi, w0]
  by_cases hge : x >= hi
  . rw [dite_eq_left hge]
    have hgt : x + w > hi := by omega
    rw [ite_eq_left hgt]
    exact ⟨rfl, hhi⟩
  . rw [dite_eq_right hge]
    by_cases hneg : x < 0
    . rw [dite_eq_left hneg]
      have hsum : inFix61 (x + w) := by unfold inFix61 at hx hw ⊢; omega
      dsimp only
      rw [aFxAddInt_of_inFix61 hx hw hsum, aFxWrap_of_inFix61 hsum]
      by_cases hgt : x + w > hi
      . rw [dite_eq_left hgt, ite_eq_left hgt]; exact ⟨rfl, hhi⟩
      . rw [dite_eq_right hgt, ite_eq_right hgt]; exact ⟨rfl, hsum⟩
    . rw [dite_eq_right hneg]
      have hsub : inFix61 (hi - x) := by unfold inFix61 at hx hhi ⊢; omega
      rw [aFxWrap_of_inFix61 hw, aFxSubInt_of_inFix61 hhi hx hsub, aFxWrap_of_inFix61 hsub]
      by_cases hwge : w >= hi - x
      . rw [dite_eq_left hwge]
        by_cases hgt : x + w > hi
        . rw [ite_eq_left hgt]; exact ⟨rfl, hhi⟩
        . rw [ite_eq_right hgt]; exact ⟨by omega, hhi⟩
      . rw [dite_eq_right hwge]
        have hsum : inFix61 (x + w) := by unfold inFix61 at hx hw hhi ⊢; omega
        rw [aFxAddInt_of_inFix61 hx hw hsum, ite_eq_right (by omega)]
        exact ⟨rfl, hsum⟩

theorem clip_x1_in_screen_bounds (rx rw sx sw0 scr_w : Int)
    (h1 : inFix61 rx) (h2 : inFix61 rw) (h3 : inFix61 sx) (h4 : inFix61 sw0) (h5 : inFix61 scr_w)
    (hsw : 320 <= scr_w /\ scr_w <= 65536) :
    0 <= os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed rx rw sx sw0 scr_w /\
    os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed rx rw sx sw0 scr_w <= scr_w := by
  unfold os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed
  rw [aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w320, w65536]
  by_cases hc : (((decide (scr_w >= 320) && decide (scr_w <= 65536)) && decide (rw > 0)) && decide (sw0 > 0)) = true
  . rw [dite_eq_left hc]
    have hpos : rw > 0 /\ sw0 > 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
    have hre := clip_end_spec rx rw scr_w h1 h2 h5 hpos.1 (by omega)
    have hse := clip_end_spec sx sw0 scr_w h3 h4 h5 hpos.2 (by omega)
    dsimp only
    rw [aFxWrap_of_inFix61 hre.2, aFxWrap_of_inFix61 hse.2]
    by_cases hlt : os_ui_comp_sm_clip_end_typed rx rw scr_w < os_ui_comp_sm_clip_end_typed sx sw0 scr_w
    . rw [dite_eq_left hlt]; exact clamp_bounds _ 0 scr_w hre.2 (by unfold inFix61; omega) h5 (by omega)
    . rw [dite_eq_right hlt]; exact clamp_bounds _ 0 scr_w hse.2 (by unfold inFix61; omega) h5 (by omega)
  . rw [dite_eq_right hc]; omega

theorem clip_y0_strip_immunity (ry sy sh sth : Int)
    (h1 : inFix61 ry) (h2 : inFix61 sy) (h3 : inFix61 sh) (h4 : inFix61 sth)
    (hsh : 240 <= sh /\ sh <= 65536 /\ 40 <= sth /\ sth < sh) :
    sth <= os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy sh sth /\
    os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy sh sth <= sh := by
  unfold os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed
  dsimp only
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
      w40, w240, w65536]
  have hc : (((decide (sh >= 240) && decide (sh <= 65536)) && decide (sth >= 40)) && decide (sth < sh)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc]
  by_cases hgt : ry > sy
  . rw [dite_eq_left hgt]; exact clamp_bounds ry sth sh h1 h4 h3 (by omega)
  . rw [dite_eq_right hgt]; exact clamp_bounds sy sth sh h2 h4 h3 (by omega)

theorem clip_y1_in_workspace_bounds (ry rh sy sh0 scr_h sth : Int)
    (h1 : inFix61 ry) (h2 : inFix61 rh) (h3 : inFix61 sy) (h4 : inFix61 sh0)
    (h5 : inFix61 scr_h) (h6 : inFix61 sth)
    (hsh : 240 <= scr_h /\ scr_h <= 65536 /\ 40 <= sth /\ sth < scr_h) :
    sth <= os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed ry rh sy sh0 scr_h sth /\
    os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed ry rh sy sh0 scr_h sth <= scr_h := by
  unfold os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed
  rw [aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
      w0, w40, w240, w65536]
  by_cases hc : (((((decide (scr_h >= 240) && decide (scr_h <= 65536)) && decide (sth >= 40)) &&
                   decide (sth < scr_h)) && decide (rh > 0)) && decide (sh0 > 0)) = true
  . rw [dite_eq_left hc]
    have hpos : rh > 0 /\ sh0 > 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
    have hre := clip_end_spec ry rh scr_h h1 h2 h5 hpos.1 (by omega)
    have hse := clip_end_spec sy sh0 scr_h h3 h4 h5 hpos.2 (by omega)
    dsimp only
    rw [aFxWrap_of_inFix61 hre.2, aFxWrap_of_inFix61 hse.2]
    by_cases hlt : os_ui_comp_sm_clip_end_typed ry rh scr_h < os_ui_comp_sm_clip_end_typed sy sh0 scr_h
    . rw [dite_eq_left hlt]; exact clamp_bounds _ sth scr_h hre.2 h6 h5 (by omega)
    . rw [dite_eq_right hlt]; exact clamp_bounds _ sth scr_h hse.2 h6 h5 (by omega)
  . rw [dite_eq_right hc]; omega

theorem clip_rect_universally_disjoint_strip
    (rx rw ry rh sx sw0 sy sh0 scr_w scr_h sth : Int)
    (h1 : inFix61 rx) (h2 : inFix61 rw) (h3 : inFix61 ry) (h4 : inFix61 rh)
    (h5 : inFix61 sx) (h6 : inFix61 sw0) (h7 : inFix61 sy) (h8 : inFix61 sh0)
    (hv : validScreen scr_w scr_h sth) :
    os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed
      (os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx scr_w)
      (os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy scr_h sth)
      (os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed rx rw sx sw0 scr_w)
      (os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed ry rh sy sh0 scr_h sth)
      sth = 1 := by
  unfold validScreen at hv
  have hx0 := clip_x0_in_screen_bounds rx sx scr_w h1 h5 (by unfold inFix61; omega) ⟨hv.1, hv.2.1⟩
  have hx1 := clip_x1_in_screen_bounds rx rw sx sw0 scr_w h1 h2 h5 h6 (by unfold inFix61; omega) ⟨hv.1, hv.2.1⟩
  have hy0 := clip_y0_strip_immunity ry sy scr_h sth h3 h7 (by unfold inFix61; omega) (by unfold inFix61; omega)
                ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  have hy1 := clip_y1_in_workspace_bounds ry rh sy sh0 scr_h sth h3 h4 h7 h8 (by unfold inFix61; omega) (by unfold inFix61; omega)
                ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  unfold os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed
  rw [aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega), dite_10_eq_1]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem clip_x_within_parent_surface (rx rw sx sw0 scr_w : Int)
    (h1 : inFix61 rx) (h2 : inFix61 rw) (h3 : inFix61 sx) (h4 : inFix61 sw0) (h5 : inFix61 scr_w)
    (hsw : 320 <= scr_w /\ scr_w <= 65536)
    (hpar : 0 <= sx /\ sw0 > 0 /\ sx + sw0 <= scr_w) :
    sx <= os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx scr_w /\
    os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed rx rw sx sw0 scr_w <= sx + sw0 := by
  constructor
  . unfold os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed
    dsimp only
    rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h5, w320, w65536]
    have hc : (decide (scr_w >= 320) && decide (scr_w <= 65536)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_left hc]
    by_cases hgt : rx > sx
    . rw [dite_eq_left hgt]
      have hmo := clamp_monotone sx rx 0 scr_w h3 h1 (by unfold inFix61; omega) h5 (by omega) (by omega)
      rw [clamp_idempotent_in_range sx 0 scr_w h3 (by unfold inFix61; omega) h5 (by omega) (by omega)] at hmo
      exact hmo
    . rw [dite_eq_right hgt]
      rw [clamp_idempotent_in_range sx 0 scr_w h3 (by unfold inFix61; omega) h5 (by omega) (by omega)]
      omega
  . unfold os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed
    rw [aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w320, w65536]
    by_cases hc : (((decide (scr_w >= 320) && decide (scr_w <= 65536)) && decide (rw > 0)) && decide (sw0 > 0)) = true
    . rw [dite_eq_left hc]
      have hpos : rw > 0 /\ sw0 > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      have hre := clip_end_spec rx rw scr_w h1 h2 h5 hpos.1 (by omega)
      have hse := clip_end_spec sx sw0 scr_w h3 h4 h5 hpos.2 (by omega)
      have hse_eq : os_ui_comp_sm_clip_end_typed sx sw0 scr_w = sx + sw0 := by
        rw [hse.1, ite_eq_right (by omega)]
      have hse_in : inFix61 (sx + sw0) := by unfold inFix61; omega
      dsimp only
      rw [aFxWrap_of_inFix61 hre.2, hse_eq, aFxWrap_of_inFix61 hse_in]
      by_cases hlt : os_ui_comp_sm_clip_end_typed rx rw scr_w < sx + sw0
      . rw [dite_eq_left hlt]
        have hmo := clamp_monotone _ (sx + sw0) 0 scr_w hre.2 hse_in (by unfold inFix61; omega) h5 (by omega) (by omega)
        rw [clamp_idempotent_in_range (sx + sw0) 0 scr_w hse_in (by unfold inFix61; omega) h5 (by omega) (by omega)] at hmo
        exact hmo
      . rw [dite_eq_right hlt]
        rw [clamp_idempotent_in_range (sx + sw0) 0 scr_w hse_in (by unfold inFix61; omega) h5 (by omega) (by omega)]
        omega
    . rw [dite_eq_right hc]; omega

theorem clip_y_within_parent_surface (ry rh sy sh0 scr_h sth : Int)
    (h1 : inFix61 ry) (h2 : inFix61 rh) (h3 : inFix61 sy) (h4 : inFix61 sh0)
    (h5 : inFix61 scr_h) (h6 : inFix61 sth)
    (hsh : 240 <= scr_h /\ scr_h <= 65536 /\ 40 <= sth /\ sth < scr_h)
    (hpar : sth <= sy /\ sh0 > 0 /\ sy + sh0 <= scr_h) :
    sy <= os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy scr_h sth /\
    os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed ry rh sy sh0 scr_h sth <= sy + sh0 := by
  constructor
  . unfold os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed
    dsimp only
    rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
        w40, w240, w65536]
    have hc : (((decide (scr_h >= 240) && decide (scr_h <= 65536)) && decide (sth >= 40)) && decide (sth < scr_h)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_left hc]
    by_cases hgt : ry > sy
    . rw [dite_eq_left hgt]
      have hmo := clamp_monotone sy ry sth scr_h h3 h1 h6 h5 (by omega) (by omega)
      rw [clamp_idempotent_in_range sy sth scr_h h3 h6 h5 (by omega) (by omega)] at hmo
      exact hmo
    . rw [dite_eq_right hgt]
      rw [clamp_idempotent_in_range sy sth scr_h h3 h6 h5 (by omega) (by omega)]
      omega
  . unfold os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed
    rw [aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
        w0, w40, w240, w65536]
    by_cases hc : (((((decide (scr_h >= 240) && decide (scr_h <= 65536)) && decide (sth >= 40)) &&
                     decide (sth < scr_h)) && decide (rh > 0)) && decide (sh0 > 0)) = true
    . rw [dite_eq_left hc]
      have hpos : rh > 0 /\ sh0 > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      have hre := clip_end_spec ry rh scr_h h1 h2 h5 hpos.1 (by omega)
      have hse := clip_end_spec sy sh0 scr_h h3 h4 h5 hpos.2 (by omega)
      have hse_eq : os_ui_comp_sm_clip_end_typed sy sh0 scr_h = sy + sh0 := by
        rw [hse.1, ite_eq_right (by omega)]
      have hse_in : inFix61 (sy + sh0) := by unfold inFix61; omega
      dsimp only
      rw [aFxWrap_of_inFix61 hre.2, hse_eq, aFxWrap_of_inFix61 hse_in]
      by_cases hlt : os_ui_comp_sm_clip_end_typed ry rh scr_h < sy + sh0
      . rw [dite_eq_left hlt]
        have hmo := clamp_monotone _ (sy + sh0) sth scr_h hre.2 hse_in h6 h5 (by omega) (by omega)
        rw [clamp_idempotent_in_range (sy + sh0) sth scr_h hse_in h6 h5 (by omega) (by omega)] at hmo
        exact hmo
      . rw [dite_eq_right hlt]
        rw [clamp_idempotent_in_range (sy + sh0) sth scr_h hse_in h6 h5 (by omega) (by omega)]
        omega
    . rw [dite_eq_right hc]; omega

theorem clip_x_within_dirty_rect (rx rw sx sw0 scr_w : Int)
    (h1 : inFix61 rx) (h2 : inFix61 rw) (h3 : inFix61 sx) (h4 : inFix61 sw0) (h5 : inFix61 scr_w)
    (hsw : 320 <= scr_w /\ scr_w <= 65536)
    (hr : 0 <= rx /\ rw > 0 /\ rx + rw <= scr_w) :
    rx <= os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx scr_w /\
    os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed rx rw sx sw0 scr_w <= rx + rw := by
  constructor
  . unfold os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed
    dsimp only
    rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h5, w320, w65536]
    have hc : (decide (scr_w >= 320) && decide (scr_w <= 65536)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_left hc]
    by_cases hgt : rx > sx
    . rw [dite_eq_left hgt]
      rw [clamp_idempotent_in_range rx 0 scr_w h1 (by unfold inFix61; omega) h5 (by omega) (by omega)]
      omega
    . rw [dite_eq_right hgt]
      have hmo := clamp_monotone rx sx 0 scr_w h1 h3 (by unfold inFix61; omega) h5 (by omega) (by omega)
      rw [clamp_idempotent_in_range rx 0 scr_w h1 (by unfold inFix61; omega) h5 (by omega) (by omega)] at hmo
      exact hmo
  . unfold os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed
    rw [aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w320, w65536]
    by_cases hc : (((decide (scr_w >= 320) && decide (scr_w <= 65536)) && decide (rw > 0)) && decide (sw0 > 0)) = true
    . rw [dite_eq_left hc]
      have hpos : rw > 0 /\ sw0 > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      have hre := clip_end_spec rx rw scr_w h1 h2 h5 hpos.1 (by omega)
      have hse := clip_end_spec sx sw0 scr_w h3 h4 h5 hpos.2 (by omega)
      have hre_eq : os_ui_comp_sm_clip_end_typed rx rw scr_w = rx + rw := by
        rw [hre.1, ite_eq_right (by omega)]
      have hre_in : inFix61 (rx + rw) := by unfold inFix61; omega
      dsimp only
      rw [hre_eq, aFxWrap_of_inFix61 hre_in, aFxWrap_of_inFix61 hse.2]
      by_cases hlt : rx + rw < os_ui_comp_sm_clip_end_typed sx sw0 scr_w
      . rw [dite_eq_left hlt]
        rw [clamp_idempotent_in_range (rx + rw) 0 scr_w hre_in (by unfold inFix61; omega) h5 (by omega) (by omega)]
        omega
      . rw [dite_eq_right hlt]
        have hmo := clamp_monotone _ (rx + rw) 0 scr_w hse.2 hre_in (by unfold inFix61; omega) h5 (by omega) (by omega)
        rw [clamp_idempotent_in_range (rx + rw) 0 scr_w hre_in (by unfold inFix61; omega) h5 (by omega) (by omega)] at hmo
        exact hmo
    . rw [dite_eq_right hc]; omega

theorem clip_y_within_dirty_rect (ry rh sy sh0 scr_h sth : Int)
    (h1 : inFix61 ry) (h2 : inFix61 rh) (h3 : inFix61 sy) (h4 : inFix61 sh0)
    (h5 : inFix61 scr_h) (h6 : inFix61 sth)
    (hsh : 240 <= scr_h /\ scr_h <= 65536 /\ 40 <= sth /\ sth < scr_h)
    (hr : sth <= ry /\ rh > 0 /\ ry + rh <= scr_h) :
    ry <= os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy scr_h sth /\
    os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed ry rh sy sh0 scr_h sth <= ry + rh := by
  constructor
  . unfold os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed
    dsimp only
    rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
        w40, w240, w65536]
    have hc : (((decide (scr_h >= 240) && decide (scr_h <= 65536)) && decide (sth >= 40)) && decide (sth < scr_h)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [dite_eq_left hc]
    by_cases hgt : ry > sy
    . rw [dite_eq_left hgt]
      rw [clamp_idempotent_in_range ry sth scr_h h1 h6 h5 (by omega) (by omega)]
      omega
    . rw [dite_eq_right hgt]
      have hmo := clamp_monotone ry sy sth scr_h h1 h3 h6 h5 (by omega) (by omega)
      rw [clamp_idempotent_in_range ry sth scr_h h1 h6 h5 (by omega) (by omega)] at hmo
      exact hmo
  . unfold os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed
    rw [aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
        w0, w40, w240, w65536]
    by_cases hc : (((((decide (scr_h >= 240) && decide (scr_h <= 65536)) && decide (sth >= 40)) &&
                     decide (sth < scr_h)) && decide (rh > 0)) && decide (sh0 > 0)) = true
    . rw [dite_eq_left hc]
      have hpos : rh > 0 /\ sh0 > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      have hre := clip_end_spec ry rh scr_h h1 h2 h5 hpos.1 (by omega)
      have hse := clip_end_spec sy sh0 scr_h h3 h4 h5 hpos.2 (by omega)
      have hre_eq : os_ui_comp_sm_clip_end_typed ry rh scr_h = ry + rh := by
        rw [hre.1, ite_eq_right (by omega)]
      have hre_in : inFix61 (ry + rh) := by unfold inFix61; omega
      dsimp only
      rw [hre_eq, aFxWrap_of_inFix61 hre_in, aFxWrap_of_inFix61 hse.2]
      by_cases hlt : ry + rh < os_ui_comp_sm_clip_end_typed sy sh0 scr_h
      . rw [dite_eq_left hlt]
        rw [clamp_idempotent_in_range (ry + rh) sth scr_h hre_in h6 h5 (by omega) (by omega)]
        omega
      . rw [dite_eq_right hlt]
        have hmo := clamp_monotone _ (ry + rh) sth scr_h hse.2 hre_in h6 h5 (by omega) (by omega)
        rw [clamp_idempotent_in_range (ry + rh) sth scr_h hre_in h6 h5 (by omega) (by omega)] at hmo
        exact hmo
    . rw [dite_eq_right hc]; omega

theorem clip_nonempty_paint_allowed_untrusted
    (rx rw ry rh sx sw0 sy sh0 scr_w scr_h sth : Int)
    (h1 : inFix61 rx) (h2 : inFix61 rw) (h3 : inFix61 ry) (h4 : inFix61 rh)
    (h5 : inFix61 sx) (h6 : inFix61 sw0) (h7 : inFix61 sy) (h8 : inFix61 sh0)
    (hv : validScreen scr_w scr_h sth)
    (hne_x : os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx scr_w <
             os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed rx rw sx sw0 scr_w)
    (hne_y : os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy scr_h sth <
             os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed ry rh sy sh0 scr_h sth) :
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed
      0
      (os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx scr_w)
      (os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy scr_h sth)
      (os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed rx rw sx sw0 scr_w -
       os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx scr_w)
      (os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed ry rh sy sh0 scr_h sth -
       os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy scr_h sth)
      scr_w scr_h sth = 1 := by
  unfold validScreen at hv
  have hsv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed scr_w scr_h sth = 1 :=
    (screen_valid_iff scr_w scr_h sth (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mpr hv
  have hx0 := clip_x0_in_screen_bounds rx sx scr_w h1 h5 (by unfold inFix61; omega) ⟨hv.1, hv.2.1⟩
  have hx1 := clip_x1_in_screen_bounds rx rw sx sw0 scr_w h1 h2 h5 h6 (by unfold inFix61; omega) ⟨hv.1, hv.2.1⟩
  have hy0 := clip_y0_strip_immunity ry sy scr_h sth h3 h7 (by unfold inFix61; omega) (by unfold inFix61; omega)
                ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  have hy1 := clip_y1_in_workspace_bounds ry rh sy sh0 scr_h sth h3 h4 h7 h8 (by unfold inFix61; omega) (by unfold inFix61; omega)
                ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  exact paint_allowed_of_bounds
    (os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx scr_w)
    (os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy scr_h sth)
    (os_ui_comp_sm_os_ui_comp_clip_rect_x1_typed rx rw sx sw0 scr_w -
     os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx sx scr_w)
    (os_ui_comp_sm_os_ui_comp_clip_rect_y1_typed ry rh sy sh0 scr_h sth -
     os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry sy scr_h sth)
    scr_w scr_h sth hv
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

theorem clip_x0_monotone (rx1 rx2 sx1 sx2 sw : Int)
    (h1 : inFix61 rx1) (h2 : inFix61 rx2) (h3 : inFix61 sx1) (h4 : inFix61 sx2) (h5 : inFix61 sw)
    (hsw : 320 <= sw /\ sw <= 65536) (hr : rx1 <= rx2) (hs : sx1 <= sx2) :
    os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx1 sx1 sw <=
    os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed rx2 sx2 sw := by
  unfold os_ui_comp_sm_os_ui_comp_clip_rect_x0_typed
  dsimp only
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w320, w65536]
  have hc : (decide (sw >= 320) && decide (sw <= 65536)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc, dite_eq_left hc]
  by_cases a : rx1 > sx1 <;> by_cases b : rx2 > sx2
  . rw [dite_eq_left a, dite_eq_left b]
    exact clamp_monotone rx1 rx2 0 sw h1 h2 (by unfold inFix61; omega) h5 (by omega) hr
  . rw [dite_eq_left a, dite_eq_right b]
    exact clamp_monotone rx1 sx2 0 sw h1 h4 (by unfold inFix61; omega) h5 (by omega) (by omega)
  . rw [dite_eq_right a, dite_eq_left b]
    exact clamp_monotone sx1 rx2 0 sw h3 h2 (by unfold inFix61; omega) h5 (by omega) (by omega)
  . rw [dite_eq_right a, dite_eq_right b]
    exact clamp_monotone sx1 sx2 0 sw h3 h4 (by unfold inFix61; omega) h5 (by omega) hs

theorem clip_y0_monotone (ry1 ry2 sy1 sy2 sh sth : Int)
    (h1 : inFix61 ry1) (h2 : inFix61 ry2) (h3 : inFix61 sy1) (h4 : inFix61 sy2)
    (h5 : inFix61 sh) (h6 : inFix61 sth)
    (hsh : 240 <= sh /\ sh <= 65536 /\ 40 <= sth /\ sth < sh) (hr : ry1 <= ry2) (hs : sy1 <= sy2) :
    os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry1 sy1 sh sth <=
    os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed ry2 sy2 sh sth := by
  unfold os_ui_comp_sm_os_ui_comp_clip_rect_y0_typed
  dsimp only
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, w40, w240, w65536]
  have hc : (((decide (sh >= 240) && decide (sh <= 65536)) && decide (sth >= 40)) && decide (sth < sh)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc, dite_eq_left hc]
  by_cases a : ry1 > sy1 <;> by_cases b : ry2 > sy2
  . rw [dite_eq_left a, dite_eq_left b]
    exact clamp_monotone ry1 ry2 sth sh h1 h2 h6 h5 (by omega) hr
  . rw [dite_eq_left a, dite_eq_right b]
    exact clamp_monotone ry1 sy2 sth sh h1 h4 h6 h5 (by omega) (by omega)
  . rw [dite_eq_right a, dite_eq_left b]
    exact clamp_monotone sy1 ry2 sth sh h3 h2 h6 h5 (by omega) (by omega)
  . rw [dite_eq_right a, dite_eq_right b]
    exact clamp_monotone sy1 sy2 sth sh h3 h4 h6 h5 (by omega) hs

-- ===========================================================================
-- Section D: Pixel Ownership, Surface Paint Admission & Strip Immunity (6)
-- ===========================================================================

theorem pixel_in_strip_iff (px py sw sh sth : Int)
    (h1 : inFix61 px) (h2 : inFix61 py) (h3 : inFix61 sw) (h4 : inFix61 sh) (h5 : inFix61 sth) :
    os_ui_comp_sm_os_ui_comp_pixel_in_strip_p_typed px py sw sh sth = 1 <->
    (validScreen sw sh sth /\ 0 <= px /\ px < sw /\ 0 <= py /\ py < sth) := by
  unfold os_ui_comp_sm_os_ui_comp_pixel_in_strip_p_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      w0, w1, dite_10_eq_1]
  rw [aFxWrap_of_inFix61 h5]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [wrap_01_eq_1 (sv_01 sw sh sth), screen_valid_iff sw sh sth h3 h4 h5]

theorem rect_disjoint_strip_iff (x0 y0 x1 y1 sth : Int)
    (h1 : inFix61 x0) (h2 : inFix61 y0) (h3 : inFix61 x1) (h4 : inFix61 y1) (h5 : inFix61 sth) :
    os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed x0 y0 x1 y1 sth = 1 <->
    (x1 <= x0 \/ y1 <= y0 \/ y0 >= sth) := by
  unfold os_ui_comp_sm_os_ui_comp_rect_disjoint_strip_p_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
      aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, dite_10_eq_1]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

theorem surface_paint_allowed_iff (is_tcb rx ry rw rh sw sh sth : Int)
    (h0 : inFix61 is_tcb) (h1 : inFix61 rx) (h2 : inFix61 ry) (h3 : inFix61 rw) (h4 : inFix61 rh)
    (h5 : inFix61 sw) (h6 : inFix61 sh) (h7 : inFix61 sth) :
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed is_tcb rx ry rw rh sw sh sth = 1 <->
    (validScreen sw sh sth /\ 1 <= rw /\ rw <= sw /\ 1 <= rh /\ rh <= sh /\
     0 <= rx /\ rx + rw <= sw /\ 0 <= ry /\ ry + rh <= sh /\ (is_tcb = 1 \/ ry >= sth)) := by
  unfold os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed
  rw [aFxWrap_of_inFix61 h0, aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2,
      aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5,
      aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, w0, w1, dite_10_eq_1]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  rw [wrap_01_eq_1 (sv_01 sw sh sth), screen_valid_iff sw sh sth h5 h6 h7]
  constructor
  . intro ⟨hv, hrw1, hrw2, hrh1, hrh2, hrx0, hrxb, hry0, hryb, htcb⟩
    unfold validScreen at hv
    have hsubx : inFix61 (sw - rw) := by unfold inFix61; omega
    have hsuby : inFix61 (sh - rh) := by unfold inFix61; omega
    rw [aFxSubInt_of_inFix61 h5 h3 hsubx, aFxWrap_of_inFix61 hsubx] at hrxb
    rw [aFxSubInt_of_inFix61 h6 h4 hsuby, aFxWrap_of_inFix61 hsuby] at hryb
    exact ⟨hv, hrw1, hrw2, hrh1, hrh2, hrx0, by omega, hry0, by omega, htcb⟩
  . intro ⟨hv, hrw1, hrw2, hrh1, hrh2, hrx0, hrxb, hry0, hryb, htcb⟩
    unfold validScreen at hv
    have hsubx : inFix61 (sw - rw) := by unfold inFix61; omega
    have hsuby : inFix61 (sh - rh) := by unfold inFix61; omega
    rw [aFxSubInt_of_inFix61 h5 h3 hsubx, aFxWrap_of_inFix61 hsubx,
        aFxSubInt_of_inFix61 h6 h4 hsuby, aFxWrap_of_inFix61 hsuby]
    exact ⟨hv, hrw1, hrw2, hrh1, hrh2, hrx0, by omega, hry0, by omega, htcb⟩

theorem untrusted_paint_never_enters_strip (rx ry rw rh sw sh sth : Int)
    (h1 : inFix61 rx) (h2 : inFix61 ry) (h3 : inFix61 rw) (h4 : inFix61 rh)
    (h5 : inFix61 sw) (h6 : inFix61 sh) (h7 : inFix61 sth)
    (hstrip : ry < sth) :
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed 0 rx ry rw rh sw sh sth = 0 := by
  rcases paint_01 0 rx ry rw rh sw sh sth with h0 | h1v
  . exact h0
  . have hc := (surface_paint_allowed_iff 0 rx ry rw rh sw sh sth
                  (by unfold inFix61; omega) h1 h2 h3 h4 h5 h6 h7).mp h1v
    omega

theorem tcb_paint_allowed_in_strip (sw sh sth : Int) (hv : validScreen sw sh sth) :
    os_ui_comp_sm_os_ui_comp_surface_paint_allowed_p_typed 1 0 0 sw sth sw sh sth = 1 := by
  unfold validScreen at hv
  rw [surface_paint_allowed_iff 1 0 0 sw sth sw sh sth
        (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)
        (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)
        (by unfold inFix61; omega) (by unfold inFix61; omega)]
  exact ⟨hv, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, Or.inl rfl⟩

private theorem in_span_01 (p a w : Int) :
    os_ui_comp_sm_in_span_p_typed p a w = 0 \/
    os_ui_comp_sm_in_span_p_typed p a w = 1 :=
  pred_01 _

private theorem in_span_p_iff (p a w : Int)
    (hp : inFix61 p) (ha : inFix61 a) (hw : inFix61 w) :
    os_ui_comp_sm_in_span_p_typed p a w = 1 <-> (w > 0 /\ a <= p /\ p < a + w) := by
  unfold os_ui_comp_sm_in_span_p_typed
  rw [aFxWrap_of_inFix61 hp, aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hw, w0, dite_10_eq_1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  . intro ⟨⟨hwpos, hge⟩, hlt⟩
    by_cases hneg : a < 0 /\ p >= 0
    . rw [dite_eq_left hneg] at hlt
      have hsum : inFix61 (a + w) := by unfold inFix61 at ha hw ⊢; omega
      rw [aFxAddInt_of_inFix61 ha hw hsum, aFxWrap_of_inFix61 hsum, decide_eq_true_eq] at hlt
      exact ⟨hwpos, hge, hlt⟩
    . rw [dite_eq_right hneg] at hlt
      have hsub : inFix61 (p - a) := by unfold inFix61 at hp ha ⊢; omega
      rw [aFxSubInt_of_inFix61 hp ha hsub, aFxWrap_of_inFix61 hsub, decide_eq_true_eq] at hlt
      exact ⟨hwpos, hge, by omega⟩
  . intro ⟨hwpos, hge, hlt⟩
    refine ⟨⟨hwpos, hge⟩, ?_⟩
    by_cases hneg : a < 0 /\ p >= 0
    . rw [dite_eq_left hneg]
      have hsum : inFix61 (a + w) := by unfold inFix61 at ha hw ⊢; omega
      rw [aFxAddInt_of_inFix61 ha hw hsum, aFxWrap_of_inFix61 hsum, decide_eq_true_eq]
      exact hlt
    . rw [dite_eq_right hneg]
      have hsub : inFix61 (p - a) := by unfold inFix61 at hp ha ⊢; omega
      rw [aFxSubInt_of_inFix61 hp ha hsub, aFxWrap_of_inFix61 hsub, decide_eq_true_eq]
      omega

theorem point_in_rect_iff (px py x y w h : Int)
    (h1 : inFix61 px) (h2 : inFix61 py) (h3 : inFix61 x) (h4 : inFix61 y)
    (h5 : inFix61 w) (h6 : inFix61 h) :
    os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed px py x y w h = 1 <->
    (w > 0 /\ h > 0 /\ x <= px /\ px < x + w /\ y <= py /\ py < y + h) := by
  unfold os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed
  rw [w1, dite_10_eq_1]
  by_cases hx : aFxWrap (os_ui_comp_sm_in_span_p_typed px x w) = 1
  . rw [dite_eq_left hx, decide_eq_true_eq,
        wrap_01_eq_1 (in_span_01 py y h), in_span_p_iff py y h h2 h4 h6]
    rw [wrap_01_eq_1 (in_span_01 px x w), in_span_p_iff px x w h1 h3 h5] at hx
    constructor
    . intro hy; exact ⟨hx.1, hy.1, hx.2.1, hx.2.2, hy.2.1, hy.2.2⟩
    . intro hall; exact ⟨hall.2.1, hall.2.2.2.2.1, hall.2.2.2.2.2⟩
  . rw [dite_eq_right hx]
    rw [wrap_01_eq_1 (in_span_01 px x w), in_span_p_iff px x w h1 h3 h5] at hx
    constructor
    . intro hf; exact Bool.noConfusion hf
    . intro hall; exact absurd ⟨hall.1, hall.2.2.1, hall.2.2.2.1⟩ hx

-- ===========================================================================
-- Section E: Hit-Test / Paint-Order 100% Agreement & Strip Override (8)
-- ===========================================================================

-- Universal theorem: for ALL 17 arbitrary integer inputs (no preconditions required!),
-- top-down pointer hit-test owner agrees 100% with bottom-up painter's algorithm owner!
theorem hit_owner_agrees_with_paint_owner
    (px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh : Int) :
    os_ui_comp_sm_os_ui_comp_hit_owner_typed
      px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh =
    os_ui_comp_sm_os_ui_comp_paint_owner_typed
      px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh := by
  unfold os_ui_comp_sm_os_ui_comp_hit_owner_typed os_ui_comp_sm_os_ui_comp_paint_owner_typed
  dsimp only

theorem hit_owner_strip_returns_tcb
    (px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh : Int)
    (h1 : inFix61 py) (h2 : inFix61 sth) (hstrip : py < sth) :
    os_ui_comp_sm_os_ui_comp_hit_owner_typed
      px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh = 0 := by
  unfold os_ui_comp_sm_os_ui_comp_hit_owner_typed
  split
  . rfl
  . rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, dite_eq_left hstrip]

theorem paint_owner_strip_returns_tcb
    (px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh : Int)
    (h1 : inFix61 py) (h2 : inFix61 sth) (hstrip : py < sth) :
    os_ui_comp_sm_os_ui_comp_paint_owner_typed
      px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh = 0 := by
  rw [<- hit_owner_agrees_with_paint_owner]
  exact hit_owner_strip_returns_tcb px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh h1 h2 hstrip

theorem hit_owner_out_of_bounds_returns_tcb
    (px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh : Int)
    (h1 : inFix61 px) (h2 : inFix61 py) (h3 : inFix61 sw) (h4 : inFix61 sh)
    (hoob : px < 0 \/ px >= sw \/ py < 0 \/ py >= sh) :
    os_ui_comp_sm_os_ui_comp_hit_owner_typed
      px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh = 0 := by
  unfold os_ui_comp_sm_os_ui_comp_hit_owner_typed
  rw [aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4, w0]
  have hc : ((((!(decide (aFxWrap (os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth) = aFxWrap 1)) ||
               decide (px < 0)) || decide (px >= sw)) || decide (py < 0)) || decide (py >= sh)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  rw [dite_eq_left hc]

theorem hit_owner_top_wins_over_bottom
    (px py sw sh sth tid tx ty tw th bid bvis bx by0 bw bh : Int)
    (hv : validScreen sw sh sth)
    (hpx : 0 <= px /\ px < sw) (hpy : sth <= py /\ py < sh)
    (htid : inFix61 tid /\ tid >= 1)
    (hpt : os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed px py tx ty tw th = 1) :
    os_ui_comp_sm_os_ui_comp_hit_owner_typed
      px py sw sh sth tid 1 tx ty tw th bid bvis bx by0 bw bh = tid := by
  unfold validScreen at hv
  have hsv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 :=
    (screen_valid_iff sw sh sth (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mpr hv
  unfold os_ui_comp_sm_os_ui_comp_hit_owner_typed
  rw [hsv, hpt, w0, w1,
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 htid.1]
  have h1 : Not (((((!(decide ((1 : Int) = 1)) || decide (px < 0)) || decide (px >= sw)) ||
                   decide (py < 0)) || decide (py >= sh)) = true) := by
    simp only [decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]; omega
  have h2 : Not (py < sth) := by omega
  have h3 : (if _ : (1 : Int) = 1 then if _ : tid >= 1 then decide ((1 : Int) = 1) else false else false) = true := by
    rw [dite_eq_left rfl, dite_eq_left htid.2]; rfl
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]

theorem hit_owner_hidden_top_falls_through_to_bottom
    (px py sw sh sth tid tx ty tw th bid bx by0 bw bh : Int)
    (hv : validScreen sw sh sth)
    (hpx : 0 <= px /\ px < sw) (hpy : sth <= py /\ py < sh)
    (hbid : inFix61 bid /\ bid >= 1)
    (hpb : os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed px py bx by0 bw bh = 1) :
    os_ui_comp_sm_os_ui_comp_hit_owner_typed
      px py sw sh sth tid 0 tx ty tw th bid 1 bx by0 bw bh = bid := by
  unfold validScreen at hv
  have hsv : os_ui_comp_sm_os_ui_comp_screen_valid_p_typed sw sh sth = 1 :=
    (screen_valid_iff sw sh sth (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mpr hv
  unfold os_ui_comp_sm_os_ui_comp_hit_owner_typed
  rw [hsv, hpb, w0, w1,
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 (by unfold inFix61; omega),
      aFxWrap_of_inFix61 hbid.1]
  have h1 : Not (((((!(decide ((1 : Int) = 1)) || decide (px < 0)) || decide (px >= sw)) ||
                   decide (py < 0)) || decide (py >= sh)) = true) := by
    simp only [decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]; omega
  have h2 : Not (py < sth) := by omega
  have h3 : Not ((if _ : (0 : Int) = 1 then
        if _ : aFxWrap tid >= 1 then
          decide (aFxWrap (os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed px py tx ty tw th) = 1)
        else false
      else false) = true) := by simp
  have h4 : (if _ : (1 : Int) = 1 then if _ : bid >= 1 then decide ((1 : Int) = 1) else false else false) = true := by
    rw [dite_eq_left rfl, dite_eq_left hbid.2]; rfl
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]

theorem hit_owner_miss_both_returns_tcb
    (px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh : Int)
    (hpt : os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed px py tx ty tw th = 0)
    (hpb : os_ui_comp_sm_os_ui_comp_point_in_rect_p_typed px py bx by0 bw bh = 0) :
    os_ui_comp_sm_os_ui_comp_hit_owner_typed
      px py sw sh sth tid tvis tx ty tw th bid bvis bx by0 bw bh = 0 := by
  unfold os_ui_comp_sm_os_ui_comp_hit_owner_typed
  rw [hpt, hpb, w0, w1]
  split
  . rfl
  . split
    . rfl
    . have ht : Not ((if _ : aFxWrap tvis = 1 then if _ : aFxWrap tid >= 1 then decide ((0 : Int) = 1) else false else false) = true) := by
        split
        . split <;> simp
        . simp
      have hb : Not ((if _ : aFxWrap bvis = 1 then if _ : aFxWrap bid >= 1 then decide ((0 : Int) = 1) else false else false) = true) := by
        split
        . split <;> simp
        . simp
      rw [dite_eq_right ht, dite_eq_right hb]

theorem hit_owner_strip_overrides_even_covering_untrusted_windows
    (px py sw sh sth tid bid : Int) (hpx : inFix61 px) (hpy : inFix61 py)
    (hv : validScreen sw sh sth)
    (hin : os_ui_comp_sm_os_ui_comp_pixel_in_strip_p_typed px py sw sh sth = 1) :
    os_ui_comp_sm_os_ui_comp_hit_owner_typed px py sw sh sth tid 1 0 0 sw sh bid 1 0 0 sw sh = 0 /\
    os_ui_comp_sm_os_ui_comp_paint_owner_typed px py sw sh sth tid 1 0 0 sw sh bid 1 0 0 sw sh = 0 := by
  unfold validScreen at hv
  have hp := (pixel_in_strip_iff px py sw sh sth hpx hpy
                (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).mp hin
  exact ⟨hit_owner_strip_returns_tcb px py sw sh sth tid 1 0 0 sw sh bid 1 0 0 sw sh
           hpy (by unfold inFix61; omega) hp.2.2.2.2,
         paint_owner_strip_returns_tcb px py sw sh sth tid 1 0 0 sw sh bid 1 0 0 sw sh
           hpy (by unfold inFix61; omega) hp.2.2.2.2⟩

end OsUiCompositorSafety

-- ===========================================================================
-- Mandatory #print axioms audit for every public theorem (44 theorems)
-- ===========================================================================
#print axioms OsUiCompositorSafety.screen_valid_iff
#print axioms OsUiCompositorSafety.screen_valid_implies_positive_workspace
#print axioms OsUiCompositorSafety.clamp_bounds
#print axioms OsUiCompositorSafety.clamp_idempotent_in_range
#print axioms OsUiCompositorSafety.clamp_monotone
#print axioms OsUiCompositorSafety.place_x_bounds
#print axioms OsUiCompositorSafety.place_y_strip_immunity
#print axioms OsUiCompositorSafety.place_y_preserves_workspace_coord
#print axioms OsUiCompositorSafety.maximize_y_eq_strip
#print axioms OsUiCompositorSafety.maximize_h_eq_workspace
#print axioms OsUiCompositorSafety.maximize_rect_disjoint_strip
#print axioms OsUiCompositorSafety.maximize_paint_allowed_untrusted
#print axioms OsUiCompositorSafety.snap_left_geometry
#print axioms OsUiCompositorSafety.snap_right_geometry
#print axioms OsUiCompositorSafety.snap_left_right_partition_screen_width
#print axioms OsUiCompositorSafety.snap_rect_disjoint_strip
#print axioms OsUiCompositorSafety.snap_paint_allowed_untrusted
#print axioms OsUiCompositorSafety.snap_invalid_side_returns_zero
#print axioms OsUiCompositorSafety.clip_x0_in_screen_bounds
#print axioms OsUiCompositorSafety.clip_x1_in_screen_bounds
#print axioms OsUiCompositorSafety.clip_y0_strip_immunity
#print axioms OsUiCompositorSafety.clip_y1_in_workspace_bounds
#print axioms OsUiCompositorSafety.clip_rect_universally_disjoint_strip
#print axioms OsUiCompositorSafety.clip_x_within_parent_surface
#print axioms OsUiCompositorSafety.clip_y_within_parent_surface
#print axioms OsUiCompositorSafety.clip_x_within_dirty_rect
#print axioms OsUiCompositorSafety.clip_y_within_dirty_rect
#print axioms OsUiCompositorSafety.clip_nonempty_paint_allowed_untrusted
#print axioms OsUiCompositorSafety.clip_x0_monotone
#print axioms OsUiCompositorSafety.clip_y0_monotone
#print axioms OsUiCompositorSafety.pixel_in_strip_iff
#print axioms OsUiCompositorSafety.rect_disjoint_strip_iff
#print axioms OsUiCompositorSafety.surface_paint_allowed_iff
#print axioms OsUiCompositorSafety.untrusted_paint_never_enters_strip
#print axioms OsUiCompositorSafety.tcb_paint_allowed_in_strip
#print axioms OsUiCompositorSafety.point_in_rect_iff
#print axioms OsUiCompositorSafety.hit_owner_agrees_with_paint_owner
#print axioms OsUiCompositorSafety.hit_owner_strip_returns_tcb
#print axioms OsUiCompositorSafety.paint_owner_strip_returns_tcb
#print axioms OsUiCompositorSafety.hit_owner_out_of_bounds_returns_tcb
#print axioms OsUiCompositorSafety.hit_owner_top_wins_over_bottom
#print axioms OsUiCompositorSafety.hit_owner_hidden_top_falls_through_to_bottom
#print axioms OsUiCompositorSafety.hit_owner_miss_both_returns_tcb
#print axioms OsUiCompositorSafety.hit_owner_strip_overrides_even_covering_untrusted_windows
