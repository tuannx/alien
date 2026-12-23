-- @alien-proof: extracted
-- Lean 4.36.0 (Init-only, axiom-audited) extracted runtime-guard proofs for
-- lib/os/hal_flash_ej.aln bridging OsFsFlashJournalTypedExtracted (AlienNative + AVal)
-- directly to OsFsFlashJournalSafety (AOSEJ2 v2.6).
import Init
import AlienPrelude
import AlienTypedPrelude
import AlienSimp
import OsFsFlashJournalSafety
import OsFsFlashJournalTypedExtracted

namespace OsFsFlashJournalTypedProofs

open AlienPrelude AlienTypedPrelude AlienSimp OsFsFlashJournalSafety OsFsFlashJournalTypedExtracted

/-! ## Section 1: ASCII Error-Code Constants & Private Fixnum / Struct Helpers -/

abbrev errRoBytes : List UInt8 :=
  ['E', 'R', 'R', '_', 'R', 'O'].map (fun c => UInt8.ofNat c.toNat)

abbrev errStaleBytes : List UInt8 :=
  ['E', 'R', 'R', '_', 'S', 'T', 'A', 'L', 'E'].map (fun c => UInt8.ofNat c.toNat)

abbrev errOkBytes : List UInt8 := []

private theorem fj_i64_lit {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    (Int64.ofInt n).toInt = n :=
  alien_i64_ofInt_toInt (by alien_bounds) (by alien_bounds)

private theorem fj_fx_lit {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    alienInFix61I64 (Int64.ofInt n) :=
  alien_inFix61I64_ofInt n h0 h1

private theorem fj_aOfI64_lit {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    AVal.int n = aOfI64 (Int64.ofInt n) := by
  rw [aOfI64, fj_i64_lit h0 h1]

private theorem fj_aOfBool_iff (b : Bool) : aOfBool b = aBool true <-> b = true :=
  aOfBool_injective.eq_iff

private theorem fj_fx61Mul_no_wrap {a b : Int64}
    (ha : alienInFix61I64 a) (hb : alienInFix61I64 b)
    (hp : alienInFix61 (a.toInt * b.toInt)) :
    (aFx61Mul a b).toInt = a.toInt * b.toInt := by
  simp only [aFx61Mul, aFx61OfInt_toInt, aFxMulInt,
    alien_fxWrap_of_bounds ha, alien_fxWrap_of_bounds hb, alien_fxWrap_of_bounds hp]

private theorem fj_fx61Div_nonneg {a b : Int64}
    (ha0 : 0 <= a.toInt) (ha1 : a.toInt < aFxHalf)
    (hb0 : 0 < b.toInt) :
    (aFx61Div a b).toInt = a.toInt / b.toInt := by
  have hdiv := alien_fdiv_nonneg ha0 hb0
  have hq : alienInFix61 (a.toInt / b.toInt) := by
    unfold alienInFix61 aFxHalf at *; omega
  simp only [aFx61Div, aFx61OfInt_toInt, hdiv.1, alien_fxWrap_of_bounds hq]

private theorem fj_fx61And_one {a : Int64} (ha0 : 0 <= a.toInt) (ha1 : a.toInt < aFxHalf) :
    (aFx61And a (Int64.ofInt 1)).toInt = a.toInt % 2 := by
  have h1 : (Int64.ofInt 1).toInt = 1 := fj_i64_lit (by alien_bounds) (by alien_bounds)
  have hma : Int.emod a.toInt aFxModVal = a.toInt :=
    Int.emod_eq_of_lt ha0 (by unfold aFxModVal aFxHalf at *; omega)
  have hm1 : (Int.emod 1 aFxModVal).toNat = 2 ^ 1 - 1 := by decide
  have hr : alienInFix61 ((a.toInt.toNat % 2 : Nat) : Int) := by
    unfold alienInFix61 aFxHalf; omega
  simp only [aFx61And, aFx61OfInt_toInt, aFxAndInt, h1, hma, hm1,
    Nat.and_two_pow_sub_one_eq_mod, Int.ofNat_eq_natCast, alien_fxWrap_of_bounds hr]
  omega

private theorem fj_aEqual_aOfStr [AValModel] (a b : Array UInt8) :
    aEqual (aOfStr a) (aOfStr b) = aOfBool (decide (a = b)) := by
  simp only [aEqual, aOfStr, aHasNaN, aHasDataTagIntCmp, aValEq, aOfBool,
    Bool.or_self, Bool.false_eq_true, ite_false]
  by_cases h : a = b
  · subst h; simp
  · have hne : Not (a.toList = b.toList) := fun hl => h (Array.toList_inj.mp hl)
    simp [h, hne]

private theorem fj_is_geom (g : AlienNative.Ejgeometry) :
    aIsBoxedStruct "__struct_ejgeometry" 12 (AlienNative.aOf_Ejgeometry g) = true := rfl

private theorem fj_is_rf (r : AlienNative.Revocationfloor) :
    aIsBoxedStruct "__struct_revocationfloor" 3 (AlienNative.aOf_Revocationfloor r) = true := rfl

private theorem fj_is_qf (f : AlienNative.Quiescefence) :
    aIsBoxedStruct "__struct_quiescefence" 3 (AlienNative.aOf_Quiescefence f) = true := rfl

private theorem fj_geom_blocks [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_blocks (AlienNative.aOf_Ejgeometry g) = aOfI64 g.blocks := by
  unfold ejgeometry_blocks AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 1 = AVal.int (Int.ofNat (0 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 0 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.1

private theorem fj_geom_physical [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_physical (AlienNative.aOf_Ejgeometry g) = aOfI64 g.physical := by
  unfold ejgeometry_physical AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 2 = AVal.int (Int.ofNat (1 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 1 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.1

private theorem fj_geom_units [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_units (AlienNative.aOf_Ejgeometry g) = aOfI64 g.units := by
  unfold ejgeometry_units AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 3 = AVal.int (Int.ofNat (2 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 2 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.1

private theorem fj_geom_unit [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_unit (AlienNative.aOf_Ejgeometry g) = aOfI64 g.unit := by
  unfold ejgeometry_unit AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 4 = AVal.int (Int.ofNat (3 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 3 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.2.1

private theorem fj_geom_segment_blocks [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_segment_blocks (AlienNative.aOf_Ejgeometry g) = aOfI64 g.segment_blocks := by
  unfold ejgeometry_segment_blocks AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 5 = AVal.int (Int.ofNat (4 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 4 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.2.2.1

private theorem fj_geom_segments [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_segments (AlienNative.aOf_Ejgeometry g) = aOfI64 g.segments := by
  unfold ejgeometry_segments AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 6 = AVal.int (Int.ofNat (5 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 5 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.2.2.2.1

private theorem fj_geom_stride [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_stride (AlienNative.aOf_Ejgeometry g) = aOfI64 g.stride := by
  unfold ejgeometry_stride AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 7 = AVal.int (Int.ofNat (6 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 6 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.2.2.2.2.1

private theorem fj_geom_media [AValModel] (g : AlienNative.Ejgeometry) :
    ejgeometry_media (AlienNative.aOf_Ejgeometry g) = aOfStr g.media := by
  unfold ejgeometry_media AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 8 = AVal.int (Int.ofNat (7 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 7 (by simp) (by intro e h; cases h)]
  rfl

private theorem fj_geom_store_off [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_store_off (AlienNative.aOf_Ejgeometry g) = aOfI64 g.store_off := by
  unfold ejgeometry_store_off AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 9 = AVal.int (Int.ofNat (8 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 8 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.2.2.2.2.2.1

private theorem fj_geom_pool_off [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_pool_off (AlienNative.aOf_Ejgeometry g) = aOfI64 g.pool_off := by
  unfold ejgeometry_pool_off AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 10 = AVal.int (Int.ofNat (9 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 9 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.2.2.2.2.2.2.1

private theorem fj_geom_device_size [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_device_size (AlienNative.aOf_Ejgeometry g) = aOfI64 g.device_size := by
  unfold ejgeometry_device_size AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 11 = AVal.int (Int.ofNat (10 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 10 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.2.2.2.2.2.2.2.1

private theorem fj_geom_scan_limit [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g) :
    ejgeometry_scan_limit (AlienNative.aOf_Ejgeometry g) = aOfI64 g.scan_limit := by
  unfold ejgeometry_scan_limit AlienNative.aOf_Ejgeometry; dsimp only
  rw [show aIsBoxedStruct "__struct_ejgeometry" 12 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 12 = AVal.int (Int.ofNat (11 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_ejgeometry" _ 11 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2.2.2.2.2.2.2.2.2.2

private theorem fj_rf_epoch [AValModel] (r : AlienNative.Revocationfloor)
    (hv : AlienNative.Revocationfloor_valid r) :
    revocationfloor_epoch (AlienNative.aOf_Revocationfloor r) = aOfI64 r.epoch := by
  unfold revocationfloor_epoch AlienNative.aOf_Revocationfloor; dsimp only
  rw [show aIsBoxedStruct "__struct_revocationfloor" 3 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 1 = AVal.int (Int.ofNat (0 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_revocationfloor" _ 0 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.1

private theorem fj_rf_fenced [AValModel] (r : AlienNative.Revocationfloor) :
    revocationfloor_fenced (AlienNative.aOf_Revocationfloor r) = aOfBool r.fenced := by
  unfold revocationfloor_fenced AlienNative.aOf_Revocationfloor; dsimp only
  rw [show aIsBoxedStruct "__struct_revocationfloor" 3 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 2 = AVal.int (Int.ofNat (1 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_revocationfloor" _ 1 (by simp)
      (by intro e h; cases hbf : r.fenced <;> simp [hbf, aOfBool, aBool, aTrue] at h)]
  rfl

private theorem fj_rf_owner [AValModel] (r : AlienNative.Revocationfloor)
    (hv : AlienNative.Revocationfloor_valid r) :
    revocationfloor_owner (AlienNative.aOf_Revocationfloor r) = aOfI64 r.owner := by
  unfold revocationfloor_owner AlienNative.aOf_Revocationfloor; dsimp only
  rw [show aIsBoxedStruct "__struct_revocationfloor" 3 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 3 = AVal.int (Int.ofNat (2 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_revocationfloor" _ 2 (by simp) (by intro e h; cases h)]
  exact aRet61_aOfI64 hv.2

private theorem fj_qf_dev_id [AValModel] (f : AlienNative.Quiescefence) :
    quiescefence_dev_id (AlienNative.aOf_Quiescefence f) = aOfStr f.dev_id := by
  unfold quiescefence_dev_id AlienNative.aOf_Quiescefence; dsimp only
  rw [show aIsBoxedStruct "__struct_quiescefence" 3 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 1 = AVal.int (Int.ofNat (0 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_quiescefence" _ 0 (by simp) (by intro e h; cases h)]
  rfl

private theorem fj_qf_latched [AValModel] (f : AlienNative.Quiescefence) :
    quiescefence_latched (AlienNative.aOf_Quiescefence f) = aOfBool f.latched := by
  unfold quiescefence_latched AlienNative.aOf_Quiescefence; dsimp only
  rw [show aIsBoxedStruct "__struct_quiescefence" 3 _ = true from rfl, alien_aGuardTy_true,
    show AVal.int 3 = AVal.int (Int.ofNat (2 + 1)) from rfl,
    aBoxedStruct_vecRef "__struct_quiescefence" _ 2 (by simp)
      (by intro e h; cases hbf : f.latched <;> simp [hbf, aOfBool, aBool, aTrue] at h)]
  rfl

private theorem fj_effectiveUsable_empty (nj : Nat) :
    effectiveUsable nj [] [] = nj := by
  have hfold : forall (xs : List Nat) (acc : Nat),
      xs.foldl (fun a i => if ([] : List Nat).contains i || ([] : List Nat).contains i then a else a + 1) acc =
        acc + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons]
      have hcond : (if ([] : List Nat).contains x || ([] : List Nat).contains x then acc else acc + 1) = acc + 1 := rfl
      rw [hcond, ih (acc + 1), List.length_cons]
      omega
  unfold effectiveUsable
  rw [hfold, List.length_range, Nat.zero_add]

private theorem fj_nat_p_iff {x max : Int64} :
    AlienNative.ej_nat_p x max = true <-> (0 <= x.toInt /\ x.toInt <= max.toInt) := by
  simp only [AlienNative.ej_nat_p, aFx61Ge, aFx61Le,
    fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds),
    Bool.and_eq_true, decide_eq_true_eq]

private theorem fj_geometry_ok_destruct {g : AlienNative.Ejgeometry}
    (hv : AlienNative.Ejgeometry_valid g)
    (hmedia : g.media.size < 1152921504606846976)
    (hok : AlienNative.ej_geometry_ok_p g = true) :
    4 <= g.blocks.toInt /\ g.blocks.toInt <= 16384 /\
    g.blocks.toInt <= g.physical.toInt /\ g.physical.toInt <= 32768 /\
    1 <= g.units.toInt /\ g.units.toInt <= 32768 /\
    1 <= g.unit.toInt /\ g.unit.toInt <= 32768 /\
    2 <= g.segment_blocks.toInt /\ g.segment_blocks.toInt <= 16384 /\
    g.segment_blocks.toInt % 2 = 0 /\
    4 <= g.segments.toInt /\ g.segments.toInt <= 65535 /\
    32 <= g.stride.toInt /\
    g.media.size = 16 /\
    0 <= g.device_size.toInt /\ g.device_size.toInt <= 4503599627370495 /\
    0 <= g.store_off.toInt /\ g.store_off.toInt <= g.device_size.toInt /\
    0 <= g.pool_off.toInt /\ g.pool_off.toInt <= g.device_size.toInt /\
    g.store_off.toInt + g.physical.toInt * (g.units.toInt * g.unit.toInt) <= g.device_size.toInt /\
    g.pool_off.toInt + (g.segment_blocks.toInt * g.segments.toInt) * (g.units.toInt * g.unit.toInt) <= g.device_size.toInt /\
    (g.store_off.toInt + g.physical.toInt * (g.units.toInt * g.unit.toInt) <= g.pool_off.toInt \/
     g.pool_off.toInt + (g.segment_blocks.toInt * g.segments.toInt) * (g.units.toInt * g.unit.toInt) <= g.store_off.toInt) := by
  unfold AlienNative.ej_geometry_ok_p at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, aFx61Ge, aFx61Le, aFx61Gt, aFx61Eq,
    fj_nat_p_iff, decide_eq_true_eq,
    fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 2) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 4) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 16) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 32) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 16384) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 32768) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 65535) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 1048576) (by alien_bounds) (by alien_bounds),
    fj_i64_lit (n := 4503599627370495) (by alien_bounds) (by alien_bounds)] at hok
  obtain ⟨hn_lo, hn_hi, hp_lo, hp_hi, hu_lo, hu_hi, hpu_lo, hpu_hi,
          hj_lo, hj_hi, hj_even, hnj_lo, hnj_hi, hst_or, hmed,
          hds, hso, hpo, _hscan, _hps_scan, _heb_st, _hso_eb, _hpo_eb, hss_fit, hps_fit, hdisj⟩ := hok
  have hmed_i64 : (Int64.ofInt (Int.ofNat g.media.size)).toInt = Int.ofNat g.media.size :=
    fj_i64_lit (by rw [Int.ofNat_eq_natCast]; unfold aFxHalf; omega)
      (by rw [Int.ofNat_eq_natCast]; unfold aFxHalf; omega)
  rw [hmed_i64] at hmed
  have hmed_eq : g.media.size = 16 := by rw [Int.ofNat_eq_natCast] at hmed; omega
  have hj_mod : g.segment_blocks.toInt % 2 = 0 := by
    rw [fj_fx61And_one (by omega) hv.2.2.2.2.1.2] at hj_even; exact hj_even
  have hst_ge : 32 <= g.stride.toInt := by rcases hst_or with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have heb_bound : 1 <= g.units.toInt * g.unit.toInt /\ g.units.toInt * g.unit.toInt <= 1073741824 := by
    constructor
    · exact Int.mul_pos (by omega) (by omega)
    · have := Int.mul_le_mul hu_hi hpu_hi (by omega) (by omega); omega
  have heb_eq : (aFx61Mul g.units g.unit).toInt = g.units.toInt * g.unit.toInt :=
    fj_fx61Mul_no_wrap hv.2.2.1 hv.2.2.2.1 (by unfold alienInFix61 aFxHalf; omega)
  have hss_bound : 0 <= g.physical.toInt * (g.units.toInt * g.unit.toInt) /\
      g.physical.toInt * (g.units.toInt * g.unit.toInt) <= 35184372088832 := by
    constructor
    · exact Int.mul_nonneg (by omega) (by omega)
    · have := Int.mul_le_mul hp_hi heb_bound.2 (by omega) (by omega); omega
  have hss_eq : (aFx61Mul g.physical (aFx61Mul g.units g.unit)).toInt =
      g.physical.toInt * (g.units.toInt * g.unit.toInt) := by
    rw [fj_fx61Mul_no_wrap hv.2.1 (aFx61Mul_inFix61 _ _)
      (by rw [heb_eq]; unfold alienInFix61 aFxHalf; omega), heb_eq]
  have hjnj_bound : 0 <= g.segment_blocks.toInt * g.segments.toInt /\
      g.segment_blocks.toInt * g.segments.toInt <= 1073725440 := by
    constructor
    · exact Int.mul_nonneg (by omega) (by omega)
    · have := Int.mul_le_mul hj_hi hnj_hi (by omega) (by omega); omega
  have hjnj_eq : (aFx61Mul g.segment_blocks g.segments).toInt =
      g.segment_blocks.toInt * g.segments.toInt :=
    fj_fx61Mul_no_wrap hv.2.2.2.2.1 hv.2.2.2.2.2.1 (by unfold alienInFix61 aFxHalf; omega)
  have hps_bound : 0 <= (g.segment_blocks.toInt * g.segments.toInt) * (g.units.toInt * g.unit.toInt) /\
      (g.segment_blocks.toInt * g.segments.toInt) * (g.units.toInt * g.unit.toInt) <= 1152903912420802560 := by
    constructor
    · exact Int.mul_nonneg (by omega) (by omega)
    · have := Int.mul_le_mul hjnj_bound.2 heb_bound.2 (by omega) (by omega); omega
  have hps_eq : (aFx61Mul (aFx61Mul g.segment_blocks g.segments) (aFx61Mul g.units g.unit)).toInt =
      (g.segment_blocks.toInt * g.segments.toInt) * (g.units.toInt * g.unit.toInt) := by
    rw [fj_fx61Mul_no_wrap (aFx61Mul_inFix61 _ _) (aFx61Mul_inFix61 _ _)
      (by rw [hjnj_eq, heb_eq]; unfold alienInFix61 aFxHalf; omega), hjnj_eq, heb_eq]
  have hds_so_eq : (aFx61Sub g.device_size g.store_off).toInt = g.device_size.toInt - g.store_off.toInt :=
    aFx61Sub_no_wrap g.device_size g.store_off hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1
      (by unfold alienInFix61 aFxHalf; omega)
  have hds_po_eq : (aFx61Sub g.device_size g.pool_off).toInt = g.device_size.toInt - g.pool_off.toInt :=
    aFx61Sub_no_wrap g.device_size g.pool_off hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1
      (by unfold alienInFix61 aFxHalf; omega)
  rw [hss_eq, hds_so_eq] at hss_fit
  rw [hps_eq, hds_po_eq] at hps_fit
  have hso_ss_eq : (aFx61Add g.store_off (aFx61Mul g.physical (aFx61Mul g.units g.unit))).toInt =
      g.store_off.toInt + g.physical.toInt * (g.units.toInt * g.unit.toInt) := by
    rw [aFx61Add_no_wrap g.store_off _ hv.2.2.2.2.2.2.2.1 (aFx61Mul_inFix61 _ _)
      (by rw [hss_eq]; unfold alienInFix61 aFxHalf; omega), hss_eq]
  have hpo_ps_eq : (aFx61Add g.pool_off (aFx61Mul (aFx61Mul g.segment_blocks g.segments) (aFx61Mul g.units g.unit))).toInt =
      g.pool_off.toInt + (g.segment_blocks.toInt * g.segments.toInt) * (g.units.toInt * g.unit.toInt) := by
    rw [aFx61Add_no_wrap g.pool_off _ hv.2.2.2.2.2.2.2.2.1 (aFx61Mul_inFix61 _ _)
      (by rw [hps_eq]; unfold alienInFix61 aFxHalf; omega), hps_eq]
  rw [hso_ss_eq, hpo_ps_eq] at hdisj
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, hj_mod, by omega, by omega, hst_ge, hmed_eq,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hdisj⟩

private theorem fj_geometry_ok_aval_bridge [AValModel] (g : AlienNative.Ejgeometry)
    (hv : AlienNative.Ejgeometry_valid g)
    (hmedia : g.media.size < 1152921504606846976) :
    ej_geometry_ok_p (AlienNative.aOf_Ejgeometry g) = aOfBool (AlienNative.ej_geometry_ok_p g) := by
  have hb0 := fj_fx_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have hb1 := fj_fx_lit (n := 1) (by alien_bounds) (by alien_bounds)
  have hb2 := fj_fx_lit (n := 2) (by alien_bounds) (by alien_bounds)
  have hb4 := fj_fx_lit (n := 4) (by alien_bounds) (by alien_bounds)
  have hb16 := fj_fx_lit (n := 16) (by alien_bounds) (by alien_bounds)
  have hb32 := fj_fx_lit (n := 32) (by alien_bounds) (by alien_bounds)
  have hb16k := fj_fx_lit (n := 16384) (by alien_bounds) (by alien_bounds)
  have hb32k := fj_fx_lit (n := 32768) (by alien_bounds) (by alien_bounds)
  have hb65k := fj_fx_lit (n := 65535) (by alien_bounds) (by alien_bounds)
  have hb1m := fj_fx_lit (n := 1048576) (by alien_bounds) (by alien_bounds)
  have hbds := fj_fx_lit (n := 4503599627370495) (by alien_bounds) (by alien_bounds)
  have hbmed : alienInFix61I64 (Int64.ofInt (Int.ofNat g.media.size)) :=
    fj_fx_lit (by rw [Int.ofNat_eq_natCast]; unfold aFxHalf; omega)
      (by rw [Int.ofNat_eq_natCast]; unfold aFxHalf; omega)
  have hlmed : AVal.int (Int.ofNat g.media.size) = aOfI64 (Int64.ofInt (Int.ofNat g.media.size)) :=
    fj_aOfI64_lit (by rw [Int.ofNat_eq_natCast]; unfold aFxHalf; omega)
      (by rw [Int.ofNat_eq_natCast]; unfold aFxHalf; omega)
  unfold ej_geometry_ok_p AlienNative.ej_geometry_ok_p
  simp only [fj_is_geom g, alien_aGuardTy_true,
    fj_geom_blocks g hv, fj_geom_physical g hv, fj_geom_units g hv, fj_geom_unit g hv,
    fj_geom_segment_blocks g hv, fj_geom_segments g hv, fj_geom_stride g hv, fj_geom_media g,
    fj_geom_store_off g hv, fj_geom_pool_off g hv, fj_geom_device_size g hv, fj_geom_scan_limit g hv,
    aLen_aOfStr, aOfInt, hlmed,
    fj_aOfI64_lit (n := 0) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 1) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 2) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 4) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 16) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 32) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 16384) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 32768) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 65535) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 1048576) (by alien_bounds) (by alien_bounds),
    fj_aOfI64_lit (n := 4503599627370495) (by alien_bounds) (by alien_bounds),
    aFxGe_aOfI64 _ _ hv.1 hb4, aFxLe_aOfI64 _ _ hv.1 hb16k,
    aFxGe_aOfI64 _ _ hv.2.1 hv.1, aFxLe_aOfI64 _ _ hv.2.1 hb32k,
    aFxGt_aOfI64 _ _ hv.2.2.1 hb0, aFxLe_aOfI64 _ _ hv.2.2.1 hb32k,
    aFxGt_aOfI64 _ _ hv.2.2.2.1 hb0, aFxLe_aOfI64 _ _ hv.2.2.2.1 hb32k,
    aFxGe_aOfI64 _ _ hv.2.2.2.2.1 hb2, aFxLe_aOfI64 _ _ hv.2.2.2.2.1 hb16k,
    aFxAnd_aOfI64 _ _ hv.2.2.2.2.1 hb1, aFxEq_aOfI64 _ _ (aFx61And_inFix61 _ _) hb0,
    aFxGe_aOfI64 _ _ hv.2.2.2.2.2.1 hb4, aFxLe_aOfI64 _ _ hv.2.2.2.2.2.1 hb65k,
    aFxEq_aOfI64 _ _ hv.2.2.2.2.2.2.1 hb32, aFxEq_aOfI64 _ _ hv.2.1 hv.1,
    aFxGe_aOfI64 _ _ hv.2.2.2.2.2.2.1 hb32, aFxEq_aOfI64 _ _ hv.2.2.2.2.2.2.1 hv.2.2.2.1,
    aFxEq_aOfI64 _ _ hbmed hb16,
    AlienNative.ej_nat_p_aval_bridge _ _ hv.2.2.2.2.2.2.2.2.2.1 hbds,
    AlienNative.ej_nat_p_aval_bridge _ _ hv.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.1,
    AlienNative.ej_nat_p_aval_bridge _ _ hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.1,
    AlienNative.ej_nat_p_aval_bridge _ _ hv.2.2.2.2.2.2.2.2.2.2 hb1m,
    aFxMul_aOfI64 _ _ hv.2.2.1 hv.2.2.2.1,
    aFxMul_aOfI64 _ _ hv.2.1 (aFx61Mul_inFix61 _ _),
    aFxMul_aOfI64 _ _ hv.2.2.2.2.1 hv.2.2.2.2.2.1,
    aFxMul_aOfI64 _ _ (aFx61Mul_inFix61 _ _) (aFx61Mul_inFix61 _ _),
    aFxSub_aOfI64 _ _ hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1,
    aFxSub_aOfI64 _ _ hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1,
    aFxLe_aOfI64 _ _ (aFx61Mul_inFix61 _ _) (aFx61Sub_inFix61 _ _),
    aFxAdd_aOfI64 _ _ hv.2.2.2.2.2.2.2.1 (aFx61Mul_inFix61 _ _),
    aFxAdd_aOfI64 _ _ hv.2.2.2.2.2.2.2.2.1 (aFx61Mul_inFix61 _ _),
    aFxLe_aOfI64 _ _ (aFx61Add_inFix61 _ _) hv.2.2.2.2.2.2.2.2.1,
    aFxLe_aOfI64 _ _ (aFx61Add_inFix61 _ _) hv.2.2.2.2.2.2.2.1,
    aTruth_aOfBool]
  cases h1 : aFx61Ge g.blocks (Int64.ofInt 4) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h2 : aFx61Le g.blocks (Int64.ofInt 16384) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h3 : aFx61Ge g.physical g.blocks <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h4 : aFx61Le g.physical (Int64.ofInt 32768) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h5 : aFx61Gt g.units (Int64.ofInt 0) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h6 : aFx61Le g.units (Int64.ofInt 32768) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h7 : aFx61Gt g.unit (Int64.ofInt 0) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h8 : aFx61Le g.unit (Int64.ofInt 32768) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h9 : aFx61Ge g.segment_blocks (Int64.ofInt 2) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h10 : aFx61Le g.segment_blocks (Int64.ofInt 16384) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h11 : aFx61Eq (aFx61And g.segment_blocks (Int64.ofInt 1)) (Int64.ofInt 0) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h12 : aFx61Ge g.segments (Int64.ofInt 4) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  cases h13 : aFx61Le g.segments (Int64.ofInt 65535) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  · rfl
  have hu_pos : 1 <= g.units.toInt /\ g.units.toInt <= 32768 := by
    simp only [aFx61Gt, aFx61Le, decide_eq_true_eq,
      fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds),
      fj_i64_lit (n := 32768) (by alien_bounds) (by alien_bounds)] at h5 h6; omega
  have hpu_pos : 1 <= g.unit.toInt /\ g.unit.toInt <= 32768 := by
    simp only [aFx61Gt, aFx61Le, decide_eq_true_eq,
      fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds),
      fj_i64_lit (n := 32768) (by alien_bounds) (by alien_bounds)] at h7 h8; omega
  have hpu_ne0 : Ne g.unit.toInt 0 := by omega
  have heb_pos : 1 <= (aFx61Mul g.units g.unit).toInt := by
    have hmul : 1 <= g.units.toInt * g.unit.toInt /\ g.units.toInt * g.unit.toInt <= 1073741824 :=
      ⟨Int.mul_pos (by omega) (by omega),
       by have := Int.mul_le_mul hu_pos.2 hpu_pos.2 (by omega) (by omega); omega⟩
    rw [fj_fx61Mul_no_wrap hv.2.2.1 hv.2.2.2.1 (by unfold alienInFix61 aFxHalf; omega)]
    exact hmul.1
  have heb_ne0 : Ne (aFx61Mul g.units g.unit).toInt 0 := by omega
  simp only [aFxMod_aOfI64 _ _ hv.2.2.2.2.2.2.1 hv.2.2.2.1 hpu_ne0,
    aFxEq_aOfI64 _ _ (aFx61Mod_inFix61 _ _) hb0, aOfBool_and_ite, aOfBool_or_ite, aTruth_aOfBool]
  cases h14 : (aFx61Eq g.stride (Int64.ofInt 32) && (aFx61Eq g.physical g.blocks && aFx61Eq (aFx61Mod g.stride g.unit) (Int64.ofInt 0)) ||
      (aFx61Ge g.stride (Int64.ofInt 32) && aFx61Eq g.stride g.unit)) <;>
    simp only [Bool.false_and, Bool.true_and]
  have hst_ne0 : Ne g.stride.toInt 0 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, aFx61Eq, aFx61Ge, decide_eq_true_eq,
      fj_i64_lit (n := 32) (by alien_bounds) (by alien_bounds)] at h14
    rcases h14 with ⟨hs, _⟩ | ⟨hs, _⟩ <;> omega
  simp only [aFxDiv_aOfI64 _ _ (aFx61Mul_inFix61 _ _) hv.2.2.2.2.2.2.1 hst_ne0,
    aFxMod_aOfI64 _ _ (aFx61Mul_inFix61 _ _) hv.2.2.2.2.2.2.1 hst_ne0,
    aFxMod_aOfI64 _ _ hv.2.2.2.2.2.2.2.1 (aFx61Mul_inFix61 _ _) heb_ne0,
    aFxMod_aOfI64 _ _ hv.2.2.2.2.2.2.2.2.1 (aFx61Mul_inFix61 _ _) heb_ne0,
    aFxLe_aOfI64 _ _ (aFx61Div_inFix61 _ _) hv.2.2.2.2.2.2.2.2.2.2,
    aFxEq_aOfI64 _ _ (aFx61Mod_inFix61 _ _) hb0,
    aTruth_aOfBool]

/-! ## Section 2: Public Extracted Proof Theorems (FJE1..FJE15) -/

/-- FJE1: Extracted `ej_nat_p` (both `AlienNative` and `AVal` via `ej_nat_p_aval_bridge`)
    holds iff `0 <= x /\ x <= max` for all 61-bit fixnums `x, max`. -/
theorem FJE1_ej_nat_p_exact [AValModel] (x max : Int64)
    (hx : alienInFix61I64 x) (hmax : alienInFix61I64 max) :
    (AlienNative.ej_nat_p x max = true <-> (0 <= x.toInt /\ x.toInt <= max.toInt)) /\
    (ej_nat_p (aOfI64 x) (aOfI64 max) = aOfBool (AlienNative.ej_nat_p x max)) /\
    (ej_nat_p (aOfI64 x) (aOfI64 max) = aBool true <-> (0 <= x.toInt /\ x.toInt <= max.toInt)) /\
    (ej_nat_p_typed x.toInt max.toInt = AlienNative.ej_nat_p x max) := by
  have hbr := AlienNative.ej_nat_p_aval_bridge x max hx hmax
  refine ⟨fj_nat_p_iff, hbr, ?_, ?_⟩
  · rw [hbr, fj_aOfBool_iff]; exact fj_nat_p_iff
  · simp only [ej_nat_p_typed, AlienNative.ej_nat_p, aFx61Ge, aFx61Le,
      alien_fxWrap_of_bounds hx, alien_fxWrap_of_bounds hmax,
      alien_fxWrap_of_bounds (n := 0) (by alien_bounds),
      fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)]

/-- FJE2: Whenever extracted `ej_geometry_ok_p` (in `AlienNative` or `AVal`) accepts an `Ejgeometry`,
    it enforces `segments >= 4` (matching `PoolInv`'s `st.nj >= 4`), `4 <= blocks <= physical <= 32768`,
    even `segment_blocks >= 2`, `media.length = 16`, overflow-free store/pool bounds inside `device_size`,
    and strict store/pool region disjointness. -/
theorem FJE2_ej_geometry_ok_enforces_four_seg_floor_and_disjoint_extents [AValModel]
    (g : AlienNative.Ejgeometry) (hv : AlienNative.Ejgeometry_valid g)
    (hmedia : g.media.size < 1152921504606846976) :
    (ej_geometry_ok_p (AlienNative.aOf_Ejgeometry g) = aOfBool (AlienNative.ej_geometry_ok_p g)) /\
    (AlienNative.ej_geometry_ok_p g = true ->
      let eb := g.units.toInt * g.unit.toInt
      let ss := g.physical.toInt * eb
      let ps := (g.segment_blocks.toInt * g.segments.toInt) * eb
      4 <= g.segments.toInt /\ g.segments.toInt <= 65535 /\
      g.segments.toInt.toNat >= 4 /\
      effectiveUsable g.segments.toInt.toNat [] [] >= 4 /\
      4 <= g.blocks.toInt /\ g.blocks.toInt <= g.physical.toInt /\ g.physical.toInt <= 32768 /\
      2 <= g.segment_blocks.toInt /\ g.segment_blocks.toInt % 2 = 0 /\
      g.media.toList.length = 16 /\
      0 <= g.store_off.toInt /\ g.store_off.toInt + ss <= g.device_size.toInt /\
      0 <= g.pool_off.toInt /\ g.pool_off.toInt + ps <= g.device_size.toInt /\
      g.device_size.toInt <= 4503599627370495 /\
      (g.store_off.toInt + ss <= g.pool_off.toInt \/ g.pool_off.toInt + ps <= g.store_off.toInt)) := by
  refine ⟨fj_geometry_ok_aval_bridge g hv hmedia, ?_⟩
  intro hok
  have hd := fj_geometry_ok_destruct hv hmedia hok
  obtain ⟨hn_lo, _hn_hi, hp_lo, hp_hi, _hu_lo, _hu_hi, _hpu_lo, _hpu_hi,
          hj_lo, _hj_hi, hj_even, hnj_lo, hnj_hi, _hst_ge, hmed,
          _hds_lo, hds_hi, hso_lo, _hso_hi, hpo_lo, _hpo_hi, hss_fit, hps_fit, hdisj⟩ := hd
  dsimp only
  have hnj_nat : g.segments.toInt.toNat >= 4 := by omega
  refine ⟨hnj_lo, hnj_hi, hnj_nat, ?_, hn_lo, hp_lo, hp_hi, hj_lo, hj_even, ?_,
    hso_lo, hss_fit, hpo_lo, hps_fit, hds_hi, hdisj⟩
  · rw [fj_effectiveUsable_empty]; exact hnj_nat
  · rw [Array.length_toList]; exact hmed

/-- FJE3: For any geometry admitted by `ej_geometry_ok_p`, extracted `ej_block_bytes g`
    (in both `AlienNative` and `AVal`) equals `g.units * g.unit`, satisfies
    `1 <= eb <= 32768 * 32768`, and stays strictly inside 61-bit fixnum range. -/
theorem FJE3_ej_block_bytes_pos_and_bounded [AValModel]
    (g : AlienNative.Ejgeometry) (hv : AlienNative.Ejgeometry_valid g)
    (hmedia : g.media.size < 1152921504606846976)
    (hok : AlienNative.ej_geometry_ok_p g = true) :
    ej_block_bytes (AlienNative.aOf_Ejgeometry g) = aOfI64 (AlienNative.ej_block_bytes g) /\
    (AlienNative.ej_block_bytes g).toInt = g.units.toInt * g.unit.toInt /\
    1 <= (AlienNative.ej_block_bytes g).toInt /\
    (AlienNative.ej_block_bytes g).toInt <= 32768 * 32768 /\
    alienInFix61I64 (AlienNative.ej_block_bytes g) := by
  have hd := fj_geometry_ok_destruct hv hmedia hok
  obtain ⟨_, _, _, _, hu_lo, hu_hi, hpu_lo, hpu_hi, _⟩ := hd
  have hpos : 1 <= g.units.toInt * g.unit.toInt := Int.mul_pos (by omega) (by omega)
  have hhi : g.units.toInt * g.unit.toInt <= 32768 * 32768 :=
    Int.mul_le_mul hu_hi hpu_hi (by omega) (by omega)
  have hmul : (AlienNative.ej_block_bytes g).toInt = g.units.toInt * g.unit.toInt :=
    fj_fx61Mul_no_wrap hv.2.2.1 hv.2.2.2.1 (by unfold alienInFix61 aFxHalf; omega)
  have hbr : ej_block_bytes (AlienNative.aOf_Ejgeometry g) = aOfI64 (AlienNative.ej_block_bytes g) := by
    unfold ej_block_bytes AlienNative.ej_block_bytes
    rw [fj_is_geom g, alien_aGuardTy_true, fj_geom_units g hv, fj_geom_unit g hv,
      aFxMul_aOfI64 _ _ hv.2.2.1 hv.2.2.2.1, aRet61_aOfI64 (aFx61Mul_inFix61 _ _)]
  exact ⟨hbr, hmul, by omega, by omega, aFx61Mul_inFix61 _ _⟩

/-- FJE4: Extracted `record_shape_p` (in `AlienNative` and `AVal`) accepts iff
    `1 <= kind <= 13`, `1 <= seq <= 2^48 - 1`, snapshot records (`kind <= 2`) carry payload
    length in `[116, 65535]`, and append/control records (`kind >= 3`) carry empty payload (`n = 0`). -/
theorem FJE4_record_shape_p_exact [AValModel] (kind seq n : Int64)
    (hk : alienInFix61I64 kind) (hs : alienInFix61I64 seq) (hn : alienInFix61I64 n) :
    (record_shape_p (aOfI64 kind) (aOfI64 seq) (aOfI64 n) = aOfBool (AlienNative.record_shape_p kind seq n)) /\
    (AlienNative.record_shape_p kind seq n = true <->
      (1 <= kind.toInt /\ kind.toInt <= 13 /\
       1 <= seq.toInt /\ seq.toInt <= 281474976710655 /\
       (kind.toInt <= 2 -> 116 <= n.toInt /\ n.toInt <= 65535) /\
       (kind.toInt >= 3 -> n.toInt = 0))) /\
    (record_shape_p (aOfI64 kind) (aOfI64 seq) (aOfI64 n) = aBool true <->
      (1 <= kind.toInt /\ kind.toInt <= 13 /\
       1 <= seq.toInt /\ seq.toInt <= 281474976710655 /\
       (kind.toInt <= 2 -> 116 <= n.toInt /\ n.toInt <= 65535) /\
       (kind.toInt >= 3 -> n.toInt = 0))) := by
  have hb0 := fj_fx_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have hb1 := fj_fx_lit (n := 1) (by alien_bounds) (by alien_bounds)
  have hb2 := fj_fx_lit (n := 2) (by alien_bounds) (by alien_bounds)
  have hb13 := fj_fx_lit (n := 13) (by alien_bounds) (by alien_bounds)
  have hb116 := fj_fx_lit (n := 116) (by alien_bounds) (by alien_bounds)
  have hb65k := fj_fx_lit (n := 65535) (by alien_bounds) (by alien_bounds)
  have hbseq := fj_fx_lit (n := 281474976710655) (by alien_bounds) (by alien_bounds)
  have hbr : record_shape_p (aOfI64 kind) (aOfI64 seq) (aOfI64 n) =
      aOfBool (AlienNative.record_shape_p kind seq n) := by
    unfold record_shape_p AlienNative.record_shape_p
    simp only [aIn61_aOfI64 hk, aIn61_aOfI64 hs, aIn61_aOfI64 hn, alien_aGuard_true,
      fj_aOfI64_lit (n := 0) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 1) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 2) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 13) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 116) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 65535) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 281474976710655) (by alien_bounds) (by alien_bounds),
      aFxGe_aOfI64 _ _ hk hb1, aFxLe_aOfI64 _ _ hk hb13,
      aFxGt_aOfI64 _ _ hs hb0, AlienNative.ej_nat_p_aval_bridge _ _ hs hbseq,
      aFxLe_aOfI64 _ _ hk hb2, aFxGe_aOfI64 _ _ hn hb116,
      aFxLe_aOfI64 _ _ hn hb65k, aFxEq_aOfI64 _ _ hn hb0,
      aTruth_aOfBool, aOfBool_and_ite]
    cases hle : aFx61Le kind (Int64.ofInt 2) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, aOfBool_and_ite]
  have hiff : AlienNative.record_shape_p kind seq n = true <->
      (1 <= kind.toInt /\ kind.toInt <= 13 /\
       1 <= seq.toInt /\ seq.toInt <= 281474976710655 /\
       (kind.toInt <= 2 -> 116 <= n.toInt /\ n.toInt <= 65535) /\
       (kind.toInt >= 3 -> n.toInt = 0)) := by
    unfold AlienNative.record_shape_p
    have hbody : (AlienNative.ej_nat_p seq (Int64.ofInt 281474976710655) = true) <->
        (0 <= seq.toInt /\ seq.toInt <= 281474976710655) := by
      rw [fj_nat_p_iff, fj_i64_lit (n := 281474976710655) (by alien_bounds) (by alien_bounds)]
    by_cases hle2 : kind.toInt <= 2
    · have hk2 : aFx61Le kind (Int64.ofInt 2) = true := by
        simp only [aFx61Le, decide_eq_true_eq, fj_i64_lit (n := 2) (by alien_bounds) (by alien_bounds)]
        exact hle2
      rw [hk2]
      simp only [ite_true, Bool.and_eq_true, aFx61Ge, aFx61Le, aFx61Gt, hbody, decide_eq_true_eq,
        fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds),
        fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds),
        fj_i64_lit (n := 13) (by alien_bounds) (by alien_bounds),
        fj_i64_lit (n := 116) (by alien_bounds) (by alien_bounds),
        fj_i64_lit (n := 65535) (by alien_bounds) (by alien_bounds)]
      constructor
      · intro h; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
        exact ⟨by omega, by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun hgt => by omega⟩
      · intro h; obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
        have hsn := h5 hle2
        exact ⟨by omega, by omega, by omega, ⟨by omega, by omega⟩, by omega, by omega⟩
    · have hk2 : aFx61Le kind (Int64.ofInt 2) = false := by
        simp only [aFx61Le, decide_eq_false_iff_not, fj_i64_lit (n := 2) (by alien_bounds) (by alien_bounds)]
        exact hle2
      rw [hk2]
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, aFx61Ge, aFx61Le, aFx61Gt, aFx61Eq,
        hbody, decide_eq_true_eq,
        fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds),
        fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds),
        fj_i64_lit (n := 13) (by alien_bounds) (by alien_bounds)]
      constructor
      · intro h; obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact ⟨by omega, by omega, by omega, by omega, fun hc => absurd hc hle2, fun _ => h5⟩
      · intro h; obtain ⟨h1, h2, h3, h4, _, h6⟩ := h
        exact ⟨by omega, by omega, by omega, ⟨by omega, by omega⟩, h6 (by omega)⟩
  refine ⟨hbr, hiff, ?_⟩
  rw [hbr, fj_aOfBool_iff]; exact hiff

/-- FJE5: Extracted `snapshot_limit` (in both `AlienNative` and `AVal`) always returns a value
    `<= 65535`, matching the `record_shape_p` maximum snapshot payload ceiling; and for any
    geometry admitted by `ej_geometry_ok_p`, its result lies in `[116, 65535]`. -/
theorem FJE5_snapshot_limit_bounded [AValModel]
    (g : AlienNative.Ejgeometry) (hv : AlienNative.Ejgeometry_valid g) :
    (snapshot_limit (AlienNative.aOf_Ejgeometry g) = aOfI64 (AlienNative.snapshot_limit g)) /\
    (AlienNative.snapshot_limit g).toInt <= 65535 /\
    alienInFix61I64 (AlienNative.snapshot_limit g) /\
    (g.media.size < 1152921504606846976 -> AlienNative.ej_geometry_ok_p g = true ->
      116 <= (AlienNative.snapshot_limit g).toInt /\
      (AlienNative.snapshot_limit g).toInt <= 65535) := by
  have hb2 := fj_fx_lit (n := 2) (by alien_bounds) (by alien_bounds)
  have hb3 := fj_fx_lit (n := 3) (by alien_bounds) (by alien_bounds)
  have hb4 := fj_fx_lit (n := 4) (by alien_bounds) (by alien_bounds)
  have hb16 := fj_fx_lit (n := 16) (by alien_bounds) (by alien_bounds)
  have hb116 := fj_fx_lit (n := 116) (by alien_bounds) (by alien_bounds)
  have hb768 := fj_fx_lit (n := 768) (by alien_bounds) (by alien_bounds)
  have hb65k := fj_fx_lit (n := 65535) (by alien_bounds) (by alien_bounds)
  have h4ne : Ne (Int64.ofInt 4).toInt 0 := by
    rw [fj_i64_lit (n := 4) (by alien_bounds) (by alien_bounds)]; omega
  let sp := aFx61Sub g.physical g.blocks
  let sz := aFx61Add (Int64.ofInt 116)
    (aFx61Add (aFx61Div (aFx61Add g.blocks (Int64.ofInt 3)) (Int64.ofInt 4))
      (aFx61Add (aFx61Mul g.blocks (Int64.ofInt 2))
        (aFx61Add (aFx61Mul sp (Int64.ofInt 16))
          (aFx61Add (aFx61Mul g.segments (Int64.ofInt 2)) (Int64.ofInt 768)))))
  have hsz_fx : alienInFix61I64 sz := aFx61Add_inFix61 _ _
  have hres_eq : AlienNative.snapshot_limit g =
      if aFx61Lt sz (Int64.ofInt 65535) = true then sz else Int64.ofInt 65535 := by
    unfold AlienNative.snapshot_limit
    dsimp only
    change Int64.ofInt (if aFx61Lt sz (Int64.ofInt 65535) = true then sz.toInt else 65535) = _
    cases hlt : aFx61Lt sz (Int64.ofInt 65535)
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true, Int64.ofInt_toInt]
  have hbr : snapshot_limit (AlienNative.aOf_Ejgeometry g) = aOfI64 (AlienNative.snapshot_limit g) := by
    rw [hres_eq]
    unfold snapshot_limit
    simp only [fj_is_geom g, alien_aGuardTy_true,
      fj_geom_blocks g hv, fj_geom_physical g hv, fj_geom_segments g hv,
      fj_aOfI64_lit (n := 2) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 3) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 4) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 16) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 116) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 768) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 65535) (by alien_bounds) (by alien_bounds),
      aFxSub_aOfI64 _ _ hv.2.1 hv.1,
      aFxAdd_aOfI64 _ _ hv.1 hb3,
      aFxDiv_aOfI64 _ _ (aFx61Add_inFix61 _ _) hb4 h4ne,
      aFxMul_aOfI64 _ _ hv.1 hb2,
      aFxMul_aOfI64 _ _ (aFx61Sub_inFix61 _ _) hb16,
      aFxMul_aOfI64 _ _ hv.2.2.2.2.2.1 hb2,
      aFxAdd_aOfI64 _ _ (aFx61Mul_inFix61 _ _) hb768,
      aFxAdd_aOfI64 _ _ (aFx61Mul_inFix61 _ _) (aFx61Add_inFix61 _ _),
      aFxAdd_aOfI64 _ _ (aFx61Div_inFix61 _ _) (aFx61Add_inFix61 _ _),
      aFxAdd_aOfI64 _ _ hb116 (aFx61Add_inFix61 _ _),
      aFxLt_aOfI64 _ _ (aFx61Add_inFix61 _ _) hb65k,
      aTruth_aOfBool]
    change aRet61 (if aFx61Lt sz (Int64.ofInt 65535) = true then aOfI64 sz else aOfI64 (Int64.ofInt 65535)) = _
    cases hlt : aFx61Lt sz (Int64.ofInt 65535)
    · simp only [Bool.false_eq_true, ite_false, aRet61_aOfI64 hb65k]
    · simp only [ite_true, aRet61_aOfI64 hsz_fx]
  have hle65k : (AlienNative.snapshot_limit g).toInt <= 65535 := by
    rw [hres_eq]
    cases hlt : aFx61Lt sz (Int64.ofInt 65535)
    · simp only [Bool.false_eq_true, ite_false, fj_i64_lit (n := 65535) (by alien_bounds) (by alien_bounds)]
      omega
    · simp only [ite_true]
      simp only [aFx61Lt, decide_eq_true_eq,
        fj_i64_lit (n := 65535) (by alien_bounds) (by alien_bounds)] at hlt
      omega
  have hfx_res : alienInFix61I64 (AlienNative.snapshot_limit g) := by
    rw [hres_eq]
    cases aFx61Lt sz (Int64.ofInt 65535)
    · simp only [Bool.false_eq_true, ite_false]; exact hb65k
    · simp only [ite_true]; exact hsz_fx
  refine ⟨hbr, hle65k, hfx_res, ?_⟩
  intro hmed hok
  have hd := fj_geometry_ok_destruct hv hmed hok
  obtain ⟨hn_lo, hn_hi, hp_lo, hp_hi, _, _, _, _, _, _, _, hnj_lo, hnj_hi, _⟩ := hd
  have hsp : sp.toInt = g.physical.toInt - g.blocks.toInt :=
    aFx61Sub_no_wrap g.physical g.blocks hv.2.1 hv.1 (by unfold alienInFix61 aFxHalf; omega)
  have hn3 : (aFx61Add g.blocks (Int64.ofInt 3)).toInt = g.blocks.toInt + 3 := by
    rw [aFx61Add_no_wrap g.blocks _ hv.1 hb3
      (by rw [fj_i64_lit (n := 3) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61 aFxHalf; omega),
      fj_i64_lit (n := 3) (by alien_bounds) (by alien_bounds)]
  have hdiv4 : (aFx61Div (aFx61Add g.blocks (Int64.ofInt 3)) (Int64.ofInt 4)).toInt =
      (g.blocks.toInt + 3) / 4 := by
    rw [fj_fx61Div_nonneg (by rw [hn3]; omega) (by rw [hn3]; unfold aFxHalf; omega)
      (by rw [fj_i64_lit (n := 4) (by alien_bounds) (by alien_bounds)]; omega),
      hn3, fj_i64_lit (n := 4) (by alien_bounds) (by alien_bounds)]
  have hm_n : (aFx61Mul g.blocks (Int64.ofInt 2)).toInt = g.blocks.toInt * 2 := by
    rw [fj_fx61Mul_no_wrap hv.1 hb2
      (by rw [fj_i64_lit (n := 2) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61 aFxHalf; omega),
      fj_i64_lit (n := 2) (by alien_bounds) (by alien_bounds)]
  have hm_sp : (aFx61Mul sp (Int64.ofInt 16)).toInt = (g.physical.toInt - g.blocks.toInt) * 16 := by
    rw [fj_fx61Mul_no_wrap (aFx61Sub_inFix61 _ _) hb16
      (by rw [hsp, fj_i64_lit (n := 16) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61 aFxHalf; omega),
      hsp, fj_i64_lit (n := 16) (by alien_bounds) (by alien_bounds)]
  have hm_seg : (aFx61Mul g.segments (Int64.ofInt 2)).toInt = g.segments.toInt * 2 := by
    rw [fj_fx61Mul_no_wrap hv.2.2.2.2.2.1 hb2
      (by rw [fj_i64_lit (n := 2) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61 aFxHalf; omega),
      fj_i64_lit (n := 2) (by alien_bounds) (by alien_bounds)]
  have h1 : (aFx61Add (aFx61Mul g.segments (Int64.ofInt 2)) (Int64.ofInt 768)).toInt =
      g.segments.toInt * 2 + 768 := by
    rw [aFx61Add_no_wrap _ _ (aFx61Mul_inFix61 _ _) hb768
      (by rw [hm_seg, fj_i64_lit (n := 768) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61 aFxHalf; omega),
      hm_seg, fj_i64_lit (n := 768) (by alien_bounds) (by alien_bounds)]
  have h2 : (aFx61Add (aFx61Mul sp (Int64.ofInt 16))
      (aFx61Add (aFx61Mul g.segments (Int64.ofInt 2)) (Int64.ofInt 768))).toInt =
      (g.physical.toInt - g.blocks.toInt) * 16 + (g.segments.toInt * 2 + 768) := by
    rw [aFx61Add_no_wrap _ _ (aFx61Mul_inFix61 _ _) (aFx61Add_inFix61 _ _)
      (by rw [hm_sp, h1]; unfold alienInFix61 aFxHalf; omega), hm_sp, h1]
  have h3 : (aFx61Add (aFx61Mul g.blocks (Int64.ofInt 2))
      (aFx61Add (aFx61Mul sp (Int64.ofInt 16))
        (aFx61Add (aFx61Mul g.segments (Int64.ofInt 2)) (Int64.ofInt 768)))).toInt =
      g.blocks.toInt * 2 + ((g.physical.toInt - g.blocks.toInt) * 16 + (g.segments.toInt * 2 + 768)) := by
    rw [aFx61Add_no_wrap _ _ (aFx61Mul_inFix61 _ _) (aFx61Add_inFix61 _ _)
      (by rw [hm_n, h2]; unfold alienInFix61 aFxHalf; omega), hm_n, h2]
  have h4 : (aFx61Add (aFx61Div (aFx61Add g.blocks (Int64.ofInt 3)) (Int64.ofInt 4))
      (aFx61Add (aFx61Mul g.blocks (Int64.ofInt 2))
        (aFx61Add (aFx61Mul sp (Int64.ofInt 16))
          (aFx61Add (aFx61Mul g.segments (Int64.ofInt 2)) (Int64.ofInt 768))))).toInt =
      (g.blocks.toInt + 3) / 4 +
        (g.blocks.toInt * 2 + ((g.physical.toInt - g.blocks.toInt) * 16 + (g.segments.toInt * 2 + 768))) := by
    rw [aFx61Add_no_wrap _ _ (aFx61Div_inFix61 _ _) (aFx61Add_inFix61 _ _)
      (by rw [hdiv4, h3]; unfold alienInFix61 aFxHalf; omega), hdiv4, h3]
  have hsz_val : sz.toInt = 116 + ((g.blocks.toInt + 3) / 4 +
      (g.blocks.toInt * 2 + ((g.physical.toInt - g.blocks.toInt) * 16 + (g.segments.toInt * 2 + 768)))) := by
    unfold sz
    rw [aFx61Add_no_wrap _ _ hb116 (aFx61Add_inFix61 _ _)
      (by rw [fj_i64_lit (n := 116) (by alien_bounds) (by alien_bounds), h4]; unfold alienInFix61 aFxHalf; omega),
      fj_i64_lit (n := 116) (by alien_bounds) (by alien_bounds), h4]
  refine ⟨?_, hle65k⟩
  rw [hres_eq]
  cases hlt : aFx61Lt sz (Int64.ofInt 65535)
  · simp only [Bool.false_eq_true, ite_false, fj_i64_lit (n := 65535) (by alien_bounds) (by alien_bounds)]; omega
  · simp only [ite_true]; omega

/-- FJE6: For positive stride `st > 0` and non-negative `n >= 0` with `n + st - 1 < aFxHalf`,
    extracted `stride_span n st` (in both `AlienNative` and `AVal`) is a multiple of `st`
    and satisfies `n <= stride_span n st < n + st`. -/
theorem FJE6_stride_span_aligned_and_ge [AValModel] (n st : Int64)
    (hn : alienInFix61I64 n) (hst : alienInFix61I64 st)
    (hn0 : 0 <= n.toInt) (hst0 : 0 < st.toInt)
    (hfit : n.toInt + st.toInt - 1 < aFxHalf) :
    stride_span (aOfI64 n) (aOfI64 st) = aOfI64 (AlienNative.stride_span n st) /\
    (AlienNative.stride_span n st).toInt % st.toInt = 0 /\
    n.toInt <= (AlienNative.stride_span n st).toInt /\
    (AlienNative.stride_span n st).toInt < n.toInt + st.toInt := by
  have hb1 := fj_fx_lit (n := 1) (by alien_bounds) (by alien_bounds)
  have hst_ne0 : Ne st.toInt 0 := by omega
  have hbr : stride_span (aOfI64 n) (aOfI64 st) = aOfI64 (AlienNative.stride_span n st) := by
    unfold stride_span AlienNative.stride_span
    simp only [aIn61_aOfI64 hn, aIn61_aOfI64 hst, alien_aGuard_true,
      fj_aOfI64_lit (n := 1) (by alien_bounds) (by alien_bounds),
      aFxSub_aOfI64 _ _ hst hb1,
      aFxAdd_aOfI64 _ _ hn (aFx61Sub_inFix61 _ _),
      aFxDiv_aOfI64 _ _ (aFx61Add_inFix61 _ _) hst hst_ne0,
      aFxMul_aOfI64 _ _ (aFx61Div_inFix61 _ _) hst,
      aRet61_aOfI64 (aFx61Mul_inFix61 _ _)]
  have hsub : (aFx61Sub st (Int64.ofInt 1)).toInt = st.toInt - 1 := by
    rw [aFx61Sub_no_wrap st _ hst hb1
      (by rw [fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61 aFxHalf at *; omega),
      fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]
  have hadd : (aFx61Add n (aFx61Sub st (Int64.ofInt 1))).toInt = n.toInt + (st.toInt - 1) := by
    rw [aFx61Add_no_wrap n _ hn (aFx61Sub_inFix61 _ _)
      (by rw [hsub]; unfold alienInFix61 aFxHalf at *; omega), hsub]
  have hdiv : (aFx61Div (aFx61Add n (aFx61Sub st (Int64.ofInt 1))) st).toInt =
      (n.toInt + (st.toInt - 1)) / st.toInt := by
    rw [fj_fx61Div_nonneg (by rw [hadd]; omega) (by rw [hadd]; omega) hst0, hadd]
  have hmul_le : ((n.toInt + (st.toInt - 1)) / st.toInt) * st.toInt <= n.toInt + (st.toInt - 1) :=
    Int.ediv_mul_le (n.toInt + (st.toInt - 1)) (by omega : Ne st.toInt 0)
  have hmul_ge : n.toInt <= ((n.toInt + (st.toInt - 1)) / st.toInt) * st.toInt := by
    have hrem : (n.toInt + (st.toInt - 1)) % st.toInt < st.toInt :=
      Int.emod_lt_of_pos _ hst0
    have hdm := Int.mul_ediv_add_emod (n.toInt + (st.toInt - 1)) st.toInt
    rw [Int.mul_comm] at hdm; omega
  have hmul_eq : (AlienNative.stride_span n st).toInt =
      ((n.toInt + (st.toInt - 1)) / st.toInt) * st.toInt := by
    unfold AlienNative.stride_span
    rw [fj_fx61Mul_no_wrap (aFx61Div_inFix61 _ _) hst
      (by rw [hdiv]; unfold alienInFix61 aFxHalf at *; omega), hdiv]
  refine ⟨hbr, ?_, by omega, by omega⟩
  rw [hmul_eq, Int.mul_emod_left]

/-- FJE7: Extracted `ej_round_up x q lim` (in both `AlienNative` and `AVal` unconditionally for
    all 61-bit fixnums) guards `q <= 0` by clamping to `min x lim`, and for `x >= 0, q > 0, lim >= 0`
    clamps overflow-safely to `lim` whenever alignment exceeds `lim`, and otherwise returns a
    multiple of `q` satisfying `x <= res <= lim` and `res < x + q`. -/
theorem FJE7_ej_round_up_aligned_and_bounded [AValModel] (x q lim : Int64)
    (hx : alienInFix61I64 x) (hq : alienInFix61I64 q) (hlim : alienInFix61I64 lim) :
    (ej_round_up (aOfI64 x) (aOfI64 q) (aOfI64 lim) = aOfI64 (AlienNative.ej_round_up x q lim)) /\
    (q.toInt <= 0 -> (AlienNative.ej_round_up x q lim).toInt =
      if x.toInt > lim.toInt then lim.toInt else x.toInt) /\
    (0 <= x.toInt -> 0 < q.toInt -> 0 <= lim.toInt ->
      let res := (AlienNative.ej_round_up x q lim).toInt
      0 <= res /\ res <= lim.toInt /\
      (x.toInt > (lim.toInt / q.toInt) * q.toInt -> res = lim.toInt) /\
      (x.toInt <= (lim.toInt / q.toInt) * q.toInt ->
        res % q.toInt = 0 /\ x.toInt <= res /\ res <= lim.toInt /\ res < x.toInt + q.toInt)) := by
  have hb0 := fj_fx_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have hb1 := fj_fx_lit (n := 1) (by alien_bounds) (by alien_bounds)
  have hbr : ej_round_up (aOfI64 x) (aOfI64 q) (aOfI64 lim) =
      aOfI64 (AlienNative.ej_round_up x q lim) := by
    unfold ej_round_up AlienNative.ej_round_up
    simp only [aIn61_aOfI64 hx, aIn61_aOfI64 hq, aIn61_aOfI64 hlim, alien_aGuard_true,
      fj_aOfI64_lit (n := 0) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 1) (by alien_bounds) (by alien_bounds),
      aFxLe_aOfI64 _ _ hq hb0, aFxGt_aOfI64 _ _ hx hlim,
      aFxLe_aOfI64 _ _ hx hb0, aFxGt_aOfI64 _ _ hb0 hlim,
      aTruth_aOfBool]
    cases hqle : aFx61Le q (Int64.ofInt 0)
    · simp only [Bool.false_eq_true, ite_false]
      cases hxle : aFx61Le x (Int64.ofInt 0)
      · simp only [Bool.false_eq_true, ite_false]
        have hq_ne0 : Ne q.toInt 0 := by
          simp only [aFx61Le, decide_eq_false_iff_not,
            fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)] at hqle
          omega
        simp only [aFxSub_aOfI64 _ _ hx hb1,
          aFxDiv_aOfI64 _ _ (aFx61Sub_inFix61 _ _) hq hq_ne0,
          aFxAdd_aOfI64 _ _ (aFx61Div_inFix61 _ _) hb1,
          aFxDiv_aOfI64 _ _ hlim hq hq_ne0,
          aFxGt_aOfI64 _ _ (aFx61Add_inFix61 _ _) (aFx61Div_inFix61 _ _),
          aFxMul_aOfI64 _ _ hq (aFx61Add_inFix61 _ _),
          aTruth_aOfBool]
        cases hkgt : aFx61Gt (aFx61Add (aFx61Div (aFx61Sub x (Int64.ofInt 1)) q) (Int64.ofInt 1))
            (aFx61Div lim q)
        · simp only [Bool.false_eq_true, ite_false, aRet61_aOfI64 (aFx61Mul_inFix61 _ _), Int64.ofInt_toInt]
        · simp only [ite_true, aRet61_aOfI64 hlim, Int64.ofInt_toInt]
      · simp only [ite_true]
        cases h0gt : aFx61Gt (Int64.ofInt 0) lim
        · simp only [Bool.false_eq_true, ite_false, aRet61_aOfI64 hb0]
        · simp only [ite_true, aRet61_aOfI64 hlim, Int64.ofInt_toInt]
    · simp only [ite_true]
      cases hgt : aFx61Gt x lim
      · simp only [Bool.false_eq_true, ite_false, aRet61_aOfI64 hx, Int64.ofInt_toInt]
      · simp only [ite_true, aRet61_aOfI64 hlim, Int64.ofInt_toInt]
  refine ⟨hbr, ?_, ?_⟩
  · intro hqle
    unfold AlienNative.ej_round_up
    have hqle' : aFx61Le q (Int64.ofInt 0) = true := by
      simp only [aFx61Le, decide_eq_true_eq, fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)]
      exact hqle
    simp only [hqle', ite_true, Int64.ofInt_toInt, aFx61Gt]
    by_cases hgt : x.toInt > lim.toInt <;> simp [hgt]
  · intro hx0 hq0 hlim0
    dsimp only
    unfold AlienNative.ej_round_up
    have hqle_f : aFx61Le q (Int64.ofInt 0) = false := by
      simp only [aFx61Le, decide_eq_false_iff_not,
        fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)]; omega
    simp only [hqle_f, Bool.false_eq_true, ite_false]
    by_cases hx_zero : x.toInt = 0
    · have hxle_t : aFx61Le x (Int64.ofInt 0) = true := by
        simp only [aFx61Le, decide_eq_true_eq,
          fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)]; omega
      have h0gt_f : aFx61Gt (Int64.ofInt 0) lim = false := by
        simp only [aFx61Gt, decide_eq_false_iff_not,
          fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)]; omega
      simp only [hxle_t, ite_true, h0gt_f, Bool.false_eq_true, ite_false,
        fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)]
      have hdiv_nn : 0 <= (lim.toInt / q.toInt) * q.toInt :=
        Int.mul_nonneg (Int.ediv_nonneg hlim0 (by omega)) (by omega)
      refine ⟨by omega, hlim0, fun hbad => by omega, fun _ => ⟨Int.zero_emod _, by omega, hlim0, by omega⟩⟩
    · have hx_pos : 1 <= x.toInt := by omega
      have hxle_f : aFx61Le x (Int64.ofInt 0) = false := by
        simp only [aFx61Le, decide_eq_false_iff_not,
          fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)]; omega
      simp only [hxle_f, Bool.false_eq_true, ite_false]
      have hxm1 : (aFx61Sub x (Int64.ofInt 1)).toInt = x.toInt - 1 := by
        rw [aFx61Sub_no_wrap x _ hx hb1
          (by rw [fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61I64 alienInFix61 aFxHalf at hx; unfold alienInFix61 aFxHalf; omega),
          fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]
      have hdiv_x : (aFx61Div (aFx61Sub x (Int64.ofInt 1)) q).toInt = (x.toInt - 1) / q.toInt := by
        rw [fj_fx61Div_nonneg (by rw [hxm1]; omega) (by rw [hxm1]; unfold alienInFix61I64 alienInFix61 aFxHalf at hx; unfold aFxHalf; omega) hq0, hxm1]
      have hq_le : (x.toInt - 1) / q.toInt <= x.toInt - 1 :=
        (alien_fdiv_nonneg (by omega : 0 <= x.toInt - 1) hq0).2.2
      have hq_nn : 0 <= (x.toInt - 1) / q.toInt := Int.ediv_nonneg (by omega) (by omega)
      have hk_val : (aFx61Add (aFx61Div (aFx61Sub x (Int64.ofInt 1)) q) (Int64.ofInt 1)).toInt =
          (x.toInt - 1) / q.toInt + 1 := by
        rw [aFx61Add_no_wrap _ _ (aFx61Div_inFix61 _ _) hb1
          (by rw [hdiv_x, fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61I64 alienInFix61 aFxHalf at hx; unfold alienInFix61 aFxHalf; omega),
          hdiv_x, fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]
      have hdiv_lim : (aFx61Div lim q).toInt = lim.toInt / q.toInt :=
        fj_fx61Div_nonneg hlim0 hlim.2 hq0
      have hdm_x := Int.mul_ediv_add_emod (x.toInt - 1) q.toInt
      have hrem_x0 : 0 <= (x.toInt - 1) % q.toInt := Int.emod_nonneg _ (by omega)
      have hrem_x1 : (x.toInt - 1) % q.toInt < q.toInt := Int.emod_lt_of_pos _ hq0
      have hmul_lim_le : (lim.toInt / q.toInt) * q.toInt <= lim.toInt :=
        Int.ediv_mul_le lim.toInt (by omega : Ne q.toInt 0)
      have hk_gt_iff : ((x.toInt - 1) / q.toInt + 1 > lim.toInt / q.toInt) <->
          x.toInt > (lim.toInt / q.toInt) * q.toInt := by
        constructor
        · intro hgt
          have hmul : (lim.toInt / q.toInt) * q.toInt <= ((x.toInt - 1) / q.toInt) * q.toInt :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          rw [Int.mul_comm] at hdm_x; omega
        · intro hgt
          by_cases hcmp : (x.toInt - 1) / q.toInt + 1 > lim.toInt / q.toInt
          · exact hcmp
          · have hmul : ((x.toInt - 1) / q.toInt + 1) * q.toInt <= (lim.toInt / q.toInt) * q.toInt :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            rw [Int.add_mul, Int.one_mul] at hmul
            rw [Int.mul_comm] at hdm_x; omega
      cases hgt : aFx61Gt (aFx61Add (aFx61Div (aFx61Sub x (Int64.ofInt 1)) q) (Int64.ofInt 1))
          (aFx61Div lim q)
      · simp only [Bool.false_eq_true, ite_false, Int64.ofInt_toInt]
        simp only [aFx61Gt, decide_eq_false_iff_not, hk_val, hdiv_lim] at hgt
        have hle_k : (x.toInt - 1) / q.toInt + 1 <= lim.toInt / q.toInt := by omega
        have hle_x : x.toInt <= (lim.toInt / q.toInt) * q.toInt := by
          by_cases hcmp : x.toInt <= (lim.toInt / q.toInt) * q.toInt
          · exact hcmp
          · exact absurd (hk_gt_iff.mpr (by omega)) hgt
        have hqk_le : q.toInt * ((x.toInt - 1) / q.toInt + 1) <= lim.toInt := by
          have h1 := Int.mul_le_mul_of_nonneg_left hle_k (by omega : 0 <= q.toInt)
          rw [Int.mul_comm q.toInt (lim.toInt / q.toInt)] at h1; omega
        have hqk_nn : 0 <= q.toInt * ((x.toInt - 1) / q.toInt + 1) :=
          Int.mul_nonneg (by omega) (by omega)
        have hmul_val : (aFx61Mul q (aFx61Add (aFx61Div (aFx61Sub x (Int64.ofInt 1)) q) (Int64.ofInt 1))).toInt =
            q.toInt * ((x.toInt - 1) / q.toInt + 1) := by
          rw [fj_fx61Mul_no_wrap hq (aFx61Add_inFix61 _ _)
            (by rw [hk_val]; unfold alienInFix61I64 alienInFix61 aFxHalf at hlim; unfold alienInFix61 aFxHalf; omega), hk_val]
        rw [hmul_val]
        refine ⟨hqk_nn, hqk_le, fun hbad => absurd hbad (by omega), fun _ => ?_⟩
        refine ⟨Int.mul_emod_right _ _, ?_, hqk_le, ?_⟩
        · rw [Int.mul_add, Int.mul_one]; omega
        · rw [Int.mul_add, Int.mul_one]; omega
      · simp only [ite_true, Int64.ofInt_toInt]
        simp only [aFx61Gt, decide_eq_true_eq, hk_val, hdiv_lim] at hgt
        have hgt_x := hk_gt_iff.mp hgt
        exact ⟨hlim0, Int.le_refl _, fun _ => trivial, fun hle => absurd hgt_x (by omega)⟩

/-- FJE8: Extracted `range_end_blk off n eb` (in both `AlienNative` and `AVal`) rejects 61-bit
    addition overflow (`n - 1 > 1152921504606846975 - off`) by returning `-1`, and for valid
    non-overflowing ranges (`off >= 0, n >= 1, eb > 0`) returns `(off + (n - 1)) / eb >= off / eb`. -/
theorem FJE8_range_end_blk_overflow_safe [AValModel] (off n eb : Int64)
    (hoff : alienInFix61I64 off) (hn : alienInFix61I64 n) (heb : alienInFix61I64 eb)
    (hoff0 : 0 <= off.toInt) (hn1 : 1 <= n.toInt) (heb0 : 0 < eb.toInt) :
    (range_end_blk (aOfI64 off) (aOfI64 n) (aOfI64 eb) = aOfI64 (AlienNative.range_end_blk off n eb)) /\
    (n.toInt - 1 > 1152921504606846975 - off.toInt ->
      (AlienNative.range_end_blk off n eb).toInt = -1) /\
    (n.toInt - 1 <= 1152921504606846975 - off.toInt ->
      (AlienNative.range_end_blk off n eb).toInt = (off.toInt + (n.toInt - 1)) / eb.toInt /\
      (AlienNative.range_end_blk off n eb).toInt >= off.toInt / eb.toInt) := by
  have hb1 := fj_fx_lit (n := 1) (by alien_bounds) (by alien_bounds)
  have hbm1 := fj_fx_lit (n := -1) (by alien_bounds) (by alien_bounds)
  have hbmax := fj_fx_lit (n := 1152921504606846975) (by alien_bounds) (by alien_bounds)
  have heb_ne0 : Ne eb.toInt 0 := by omega
  have hbr : range_end_blk (aOfI64 off) (aOfI64 n) (aOfI64 eb) =
      aOfI64 (AlienNative.range_end_blk off n eb) := by
    unfold range_end_blk AlienNative.range_end_blk
    simp only [aIn61_aOfI64 hoff, aIn61_aOfI64 hn, aIn61_aOfI64 heb, alien_aGuard_true,
      fj_aOfI64_lit (n := 1) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := -1) (by alien_bounds) (by alien_bounds),
      fj_aOfI64_lit (n := 1152921504606846975) (by alien_bounds) (by alien_bounds),
      aFxSub_aOfI64 _ _ hn hb1, aFxSub_aOfI64 _ _ hbmax hoff,
      aFxGt_aOfI64 _ _ (aFx61Sub_inFix61 _ _) (aFx61Sub_inFix61 _ _),
      aFxAdd_aOfI64 _ _ hoff (aFx61Sub_inFix61 _ _),
      aFxDiv_aOfI64 _ _ (aFx61Add_inFix61 _ _) heb heb_ne0,
      aTruth_aOfBool]
    cases hov : aFx61Gt (aFx61Sub n (Int64.ofInt 1)) (aFx61Sub (Int64.ofInt 1152921504606846975) off)
    · simp only [Bool.false_eq_true, ite_false, aRet61_aOfI64 (aFx61Div_inFix61 _ _), Int64.ofInt_toInt]
    · simp only [ite_true, aRet61_aOfI64 hbm1]
  have hnm1 : (aFx61Sub n (Int64.ofInt 1)).toInt = n.toInt - 1 := by
    rw [aFx61Sub_no_wrap n _ hn hb1
      (by rw [fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61I64 alienInFix61 aFxHalf at hn; unfold alienInFix61 aFxHalf; omega),
      fj_i64_lit (n := 1) (by alien_bounds) (by alien_bounds)]
  have hmax_off : (aFx61Sub (Int64.ofInt 1152921504606846975) off).toInt =
      1152921504606846975 - off.toInt := by
    rw [aFx61Sub_no_wrap _ off hbmax hoff
      (by rw [fj_i64_lit (n := 1152921504606846975) (by alien_bounds) (by alien_bounds)]; unfold alienInFix61I64 alienInFix61 aFxHalf at hoff; unfold alienInFix61 aFxHalf; omega),
      fj_i64_lit (n := 1152921504606846975) (by alien_bounds) (by alien_bounds)]
  refine ⟨hbr, ?_, ?_⟩
  · intro hov
    unfold AlienNative.range_end_blk
    have hgt : aFx61Gt (aFx61Sub n (Int64.ofInt 1)) (aFx61Sub (Int64.ofInt 1152921504606846975) off) = true := by
      simp only [aFx61Gt, decide_eq_true_eq, hnm1, hmax_off]; exact hov
    simp only [hgt, ite_true, fj_i64_lit (n := -1) (by alien_bounds) (by alien_bounds)]
  · intro hok
    unfold AlienNative.range_end_blk
    have hgt : aFx61Gt (aFx61Sub n (Int64.ofInt 1)) (aFx61Sub (Int64.ofInt 1152921504606846975) off) = false := by
      simp only [aFx61Gt, decide_eq_false_iff_not, hnm1, hmax_off]; omega
    simp only [hgt, Bool.false_eq_true, ite_false, Int64.ofInt_toInt]
    have hsum : (aFx61Add off (aFx61Sub n (Int64.ofInt 1))).toInt = off.toInt + (n.toInt - 1) := by
      rw [aFx61Add_no_wrap off _ hoff (aFx61Sub_inFix61 _ _)
        (by rw [hnm1]; unfold alienInFix61 aFxHalf; omega), hnm1]
    have hdiv : (aFx61Div (aFx61Add off (aFx61Sub n (Int64.ofInt 1))) eb).toInt =
        (off.toInt + (n.toInt - 1)) / eb.toInt := by
      rw [fj_fx61Div_nonneg (by rw [hsum]; omega) (by rw [hsum]; unfold aFxHalf; omega) heb0, hsum]
    rw [hdiv]
    refine ⟨rfl, ?_⟩
    exact Int.ediv_le_ediv heb0 (by omega)

/-- FJE9: Extracted `ej_key_op4_ok_p` (in `AlienNative` and `AVal`) accepts iff
    `intent_verified = true`, `target_blk >= 0`, and `target_blk = active_intent_blk`,
    aligning with `OsFsFlashJournalSafety.keyBlockWriteAdmit` for op=4 INVALIDATE-PROGRAM. -/
theorem FJE9_ej_key_op4_ok_p_exact_binding [AValModel]
    (target_blk active_intent_blk : Int64) (intent_verified : Bool)
    (ht : alienInFix61I64 target_blk) (ha : alienInFix61I64 active_intent_blk) :
    (ej_key_op4_ok_p (aOfI64 target_blk) (aOfI64 active_intent_blk) (aOfBool intent_verified) =
      aOfBool (AlienNative.ej_key_op4_ok_p target_blk active_intent_blk intent_verified)) /\
    (AlienNative.ej_key_op4_ok_p target_blk active_intent_blk intent_verified = true <->
      (intent_verified = true /\ target_blk.toInt >= 0 /\ target_blk.toInt = active_intent_blk.toInt)) /\
    (ej_key_op4_ok_p (aOfI64 target_blk) (aOfI64 active_intent_blk) (aOfBool intent_verified) = aBool true <->
      (intent_verified = true /\ target_blk.toInt >= 0 /\ target_blk.toInt = active_intent_blk.toInt)) /\
    (forall isProvBlankFresh hasPermit,
      AlienNative.ej_key_op4_ok_p target_blk active_intent_blk intent_verified = true ->
      keyBlockWriteAdmit .mountedRw .invalidateProgramOp true isProvBlankFresh hasPermit intent_verified = true) := by
  have hb0 := fj_fx_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have hbr : ej_key_op4_ok_p (aOfI64 target_blk) (aOfI64 active_intent_blk) (aOfBool intent_verified) =
      aOfBool (AlienNative.ej_key_op4_ok_p target_blk active_intent_blk intent_verified) := by
    unfold ej_key_op4_ok_p AlienNative.ej_key_op4_ok_p
    simp only [aIn61_aOfI64 ht, aIn61_aOfI64 ha, alien_aGuard_true,
      fj_aOfI64_lit (n := 0) (by alien_bounds) (by alien_bounds),
      aFxGe_aOfI64 _ _ ht hb0, aFxEq_aOfI64 _ _ ht ha, aTruth_aOfBool, aOfBool_and_ite]
  have hiff : AlienNative.ej_key_op4_ok_p target_blk active_intent_blk intent_verified = true <->
      (intent_verified = true /\ target_blk.toInt >= 0 /\ target_blk.toInt = active_intent_blk.toInt) := by
    unfold AlienNative.ej_key_op4_ok_p
    simp only [Bool.and_eq_true, aFx61Ge, aFx61Eq, decide_eq_true_eq,
      fj_i64_lit (n := 0) (by alien_bounds) (by alien_bounds)]
  refine ⟨hbr, hiff, ?_, ?_⟩
  · rw [hbr, fj_aOfBool_iff]; exact hiff
  · intro isProvBlankFresh hasPermit hok
    have hv := (hiff.mp hok).1
    simp [keyBlockWriteAdmit, hv]

/-- FJE10: Extracted `ej_step4_below_floor_code` (in `AVal` and `_typed`) returns `"ERR_RO"`
    whenever `step3_below_floor = true` regardless of `attach_changed` (matching
    `OsFsFlashJournalSafety.EJ3_four_segment_floor_and_terminal_ro` permanent RO precedence),
    `"ERR_STALE"` iff `!step3_below_floor /\ attach_changed`, and `""` otherwise. -/
theorem FJE10_step4_below_floor_dominates_stale [AValModel]
    (step3_below_floor attach_changed : Bool) :
    (ej_step4_below_floor_code (aOfBool step3_below_floor) (aOfBool attach_changed) =
      AVal.str (ej_step4_below_floor_code_typed step3_below_floor attach_changed)) /\
    (step3_below_floor = true ->
      ej_step4_below_floor_code (aOfBool step3_below_floor) (aOfBool attach_changed) =
        AVal.str errRoBytes) /\
    (ej_step4_below_floor_code (aOfBool step3_below_floor) (aOfBool attach_changed) =
        AVal.str errStaleBytes <->
      (step3_below_floor = false /\ attach_changed = true)) /\
    (ej_step4_below_floor_code (aOfBool step3_below_floor) (aOfBool attach_changed) =
        AVal.str errOkBytes <->
      (step3_below_floor = false /\ attach_changed = false)) := by
  cases step3_below_floor <;> cases attach_changed
  · refine ⟨rfl, (fun h => by cases h), ?_, ?_⟩
    · constructor
      · intro h; simp only [ej_step4_below_floor_code, aOfBool, aBool, aTruth, aIsStr, aGuardTy,
          Bool.false_eq_true, ite_false, ite_true, AVal.str.injEq] at h; cases h
      · intro h; cases h.2
    · constructor
      · intro _; exact ⟨rfl, rfl⟩
      · intro _; rfl
  · refine ⟨rfl, (fun h => by cases h), ?_, ?_⟩
    · constructor
      · intro _; exact ⟨rfl, rfl⟩
      · intro _; rfl
    · constructor
      · intro h; simp only [ej_step4_below_floor_code, aOfBool, aBool, aTruth, aIsStr, aGuardTy,
          Bool.false_eq_true, ite_false, ite_true, AVal.str.injEq] at h; cases h
      · intro h; cases h.2
  · refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
    · constructor
      · intro h; simp only [ej_step4_below_floor_code, aOfBool, aBool, aTruth, aIsStr, aGuardTy,
          ite_true, AVal.str.injEq] at h; cases h
      · intro h; cases h.1
    · constructor
      · intro h; simp only [ej_step4_below_floor_code, aOfBool, aBool, aTruth, aIsStr, aGuardTy,
          ite_true, AVal.str.injEq] at h; cases h
      · intro h; cases h.1
  · refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
    · constructor
      · intro h; simp only [ej_step4_below_floor_code, aOfBool, aBool, aTruth, aIsStr, aGuardTy,
          ite_true, AVal.str.injEq] at h; cases h
      · intro h; cases h.1
    · constructor
      · intro h; simp only [ej_step4_below_floor_code, aOfBool, aBool, aTruth, aIsStr, aGuardTy,
          ite_true, AVal.str.injEq] at h; cases h
      · intro h; cases h.1

/-- FJE11: Extracted `ej_rev_floor_new epoch` (in `AVal`, `_typed`, and `AlienNative.aOf_Revocationfloor`)
    constructs a valid, unfenced, unowned `RevocationFloor` with exact `epoch`, `fenced = false`,
    and `owner = 0`. -/
theorem FJE11_rev_floor_new_initial_state [AValModel] (epoch : Int64)
    (he : alienInFix61I64 epoch) :
    let rf : AlienNative.Revocationfloor := ⟨epoch, false, Int64.ofInt 0⟩
    ej_rev_floor_new (aOfI64 epoch) = AlienNative.aOf_Revocationfloor rf /\
    AlienNative.Revocationfloor_valid rf /\
    revocationfloor_p (ej_rev_floor_new (aOfI64 epoch)) = aTrue /\
    revocationfloor_epoch (ej_rev_floor_new (aOfI64 epoch)) = aOfI64 epoch /\
    revocationfloor_fenced (ej_rev_floor_new (aOfI64 epoch)) = aOfBool false /\
    revocationfloor_owner (ej_rev_floor_new (aOfI64 epoch)) = AVal.int 0 /\
    (ej_rev_floor_new_typed epoch.toInt).epoch = epoch.toInt /\
    (ej_rev_floor_new_typed epoch.toInt).fenced = false /\
    (ej_rev_floor_new_typed epoch.toInt).owner = 0 := by
  have hb0 := fj_fx_lit (n := 0) (by alien_bounds) (by alien_bounds)
  have hl0 := fj_aOfI64_lit (n := 0) (by alien_bounds) (by alien_bounds)
  let rf : AlienNative.Revocationfloor := ⟨epoch, false, Int64.ofInt 0⟩
  have hrf_v : AlienNative.Revocationfloor_valid rf := ⟨he, hb0⟩
  have hval : ej_rev_floor_new (aOfI64 epoch) = AlienNative.aOf_Revocationfloor rf := by
    unfold ej_rev_floor_new make_revocationfloor
    rw [aIn61_aOfI64 he, alien_aGuard_true, hl0, aIn61_aOfI64 hb0, alien_aGuard_true]
    change aGuardTy (aIsBoxedStruct "__struct_revocationfloor" 3 (AlienNative.aOf_Revocationfloor rf))
      (AlienNative.aOf_Revocationfloor rf) (AlienNative.aOf_Revocationfloor rf) = _
    rw [fj_is_rf rf, alien_aGuardTy_true]
  refine ⟨hval, hrf_v, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [hval]; rfl
  · rw [hval]; exact fj_rf_epoch rf hrf_v
  · rw [hval]; exact fj_rf_fenced rf
  · rw [hval, fj_rf_owner rf hrf_v]; exact hl0.symm

/-- FJE12: Extracted `ej_quiesce_fence_latch dev_id attach_gen` (in both `AlienNative` and `AVal`)
    produces a latched `QuiesceFence` for which extracted `ej_quiesce_can_attach_p` blocks
    reattach on `dev_id` whenever `verified_drain_reset = false`, permits reattach once
    `verified_drain_reset = true`, and never blocks distinct devices (`other_dev != dev_id`). -/
theorem FJE12_quiesce_fence_latch_blocks_reattach [AValModel]
    (dev_id other_dev : Array UInt8) (attach_gen : Int64) (verified_drain_reset : Bool)
    (hg : alienInFix61I64 attach_gen) :
    let f := AlienNative.ej_quiesce_fence_latch dev_id attach_gen
    ej_quiesce_fence_latch (aOfStr dev_id) (aOfI64 attach_gen) = AlienNative.aOf_Quiescefence f /\
    f.dev_id = dev_id /\ f.attach_gen = attach_gen /\ f.latched = true /\
    AlienNative.Quiescefence_valid f /\
    ej_quiesce_can_attach_p (AlienNative.aOf_Quiescefence f) (aOfStr dev_id) (aOfBool false) =
      aOfBool false /\
    ej_quiesce_can_attach_p (AlienNative.aOf_Quiescefence f) (aOfStr dev_id) (aOfBool true) =
      aOfBool true /\
    (Ne other_dev dev_id ->
      ej_quiesce_can_attach_p (AlienNative.aOf_Quiescefence f) (aOfStr other_dev)
        (aOfBool verified_drain_reset) = aOfBool true) := by
  let f := AlienNative.ej_quiesce_fence_latch dev_id attach_gen
  have hlatch_br : ej_quiesce_fence_latch (aOfStr dev_id) (aOfI64 attach_gen) =
      AlienNative.aOf_Quiescefence f := by
    unfold ej_quiesce_fence_latch make_quiescefence
    rw [show aIsStr (aOfStr dev_id) = true from rfl, alien_aGuardTy_true,
      aIn61_aOfI64 hg, alien_aGuard_true]
    change aGuardTy (aIsBoxedStruct "__struct_quiescefence" 3 (AlienNative.aOf_Quiescefence f))
      (AlienNative.aOf_Quiescefence f) (AlienNative.aOf_Quiescefence f) = _
    rw [fj_is_qf f, alien_aGuardTy_true]
  have hcan_eq : forall (d : Array UInt8) (vdr : Bool),
      ej_quiesce_can_attach_p (AlienNative.aOf_Quiescefence f) (aOfStr d) (aOfBool vdr) =
      aOfBool ((!(decide (dev_id = d))) || vdr) := by
    intro d vdr
    unfold ej_quiesce_can_attach_p
    rw [fj_is_qf f, alien_aGuardTy_true, show aIsStr (aOfStr d) = true from rfl,
      alien_aGuardTy_true, fj_qf_latched f, fj_qf_dev_id f]
    simp only [f, AlienNative.ej_quiesce_fence_latch, aNot_aOfBool, Bool.not_true, aTruth_aOfBool,
      Bool.false_eq_true, ite_false, fj_aEqual_aOfStr dev_id d, aOfBool_or_ite]
  refine ⟨hlatch_br, rfl, rfl, rfl, hg, ?_, ?_, ?_⟩
  · rw [hcan_eq dev_id false]; simp
  · rw [hcan_eq dev_id true]; simp
  · intro hne
    rw [hcan_eq other_dev verified_drain_reset]
    have hne' : Not (dev_id = other_dev) := fun h => hne h.symm
    simp [hne']

/-- FJE13: Extracted `ej_used_len` terminates within `(i - lo).toNat + 1` fuel steps for any
    in-bounds byte slice `0 <= lo <= i <= s.size < aFxHalf`, returning `AVal.int r` with
    `lo <= r <= i`, every trailing byte in `[r, i)` equal to `0xFF` (`255`), and the byte
    immediately before `r` non-`0xFF` whenever `r > lo` (plus a concrete mixed-suffix witness
    forcing `r = 2 > lo = 0`). -/
theorem FJE13_ej_used_len_bounds_and_non_ff_stop [AValModel]
    (s : Array UInt8) (lo i : Int) (fuel : Nat)
    (hlo0 : 0 <= lo) (hloi : lo <= i) (his : i <= Int.ofNat s.size)
    (hs_fx : Int.ofNat s.size < aFxHalf) (hfuel : (i - lo).toNat < fuel) :
    (exists r : Int,
      ej_used_len fuel (aOfStr s) (AVal.int lo) (AVal.int i) = AVal.int r /\
      lo <= r /\ r <= i /\
      (forall k : Nat, r.toNat <= k -> k < i.toNat -> (aStrByteAt s k).toNat = 255) /\
      (r > lo -> Ne (aStrByteAt s (r - 1).toNat).toNat 255)) /\
    ej_used_len 8 (aOfStr #[17, 34, 255, 255]) (AVal.int 0) (AVal.int 4) = AVal.int 2 := by
  have hwit : ej_used_len 8 (aOfStr #[17, 34, 255, 255]) (AVal.int 0) (AVal.int 4) = AVal.int 2 := rfl
  refine ⟨?_, hwit⟩
  induction fuel generalizing i with
  | zero => omega
  | succ k ih =>
    have hlo_fx : alienInFix61 lo := by unfold alienInFix61 aFxHalf at *; omega
    have hi_fx : alienInFix61 i := by unfold alienInFix61 aFxHalf at *; omega
    unfold ej_used_len
    rw [show aIsStr (aOfStr s) = true from rfl, alien_aGuardTy_true,
      alien_in61_of_bounds hlo_fx, alien_aGuard_true,
      alien_in61_of_bounds hi_fx, alien_aGuard_true]
    have hle_eq : aFxLe (AVal.int i) (AVal.int lo) = aBool (decide (i <= lo)) := by
      simp only [aFxLe, alien_isFix_of_bounds hi_fx, alien_isFix_of_bounds hlo_fx,
        Bool.and_self, ite_true]
    rw [hle_eq, aTruth_aBool]
    by_cases hle : i <= lo
    · simp only [hle, decide_true, ite_true, alien_ret61_of_bounds hlo_fx]
      exact ⟨lo, rfl, Int.le_refl _, hloi, fun _ h1 h2 => by omega, fun hgt => by omega⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
      have him1_fx : alienInFix61 (i - 1) := by unfold alienInFix61 aFxHalf at *; omega
      have hb1_fx : alienInFix61 1 := by alien_bounds
      have hsub : aFxSub (AVal.int i) (AVal.int 1) = AVal.int (i - 1) := by
        simp only [aFxSub, alien_isFix_of_bounds hi_fx, alien_isFix_of_bounds hb1_fx,
          Bool.and_self, ite_true, aFxSubInt, alien_fxWrap_of_bounds hi_fx,
          alien_fxWrap_of_bounds hb1_fx, alien_fxWrap_of_bounds him1_fx]
      have him1_nat : Int.ofNat (i - 1).toNat = i - 1 := by
        rw [Int.ofNat_eq_natCast]; omega
      have him1_lt : (i - 1).toNat < s.size := by
        rw [Int.ofNat_eq_natCast] at his; omega
      have hcc : aCharCodeAt (aOfStr s) (aFxSub (AVal.int i) (AVal.int 1)) =
          aOfU8 (aStrByteAt s (i - 1).toNat) := by
        rw [hsub, <- him1_nat]
        exact aCharCodeAt_aOfStr s (i - 1).toNat (by rw [him1_nat]; exact him1_fx) him1_lt
      rw [hcc]
      have hb255_fx : alienInFix61 255 := by alien_bounds
      have hu8_fx : alienInFix61 (Int.ofNat (aStrByteAt s (i - 1).toNat).toNat) := by
        have := alien_u8_toNat_lt (aStrByteAt s (i - 1).toNat)
        unfold alienInFix61 aFxHalf; rw [Int.ofNat_eq_natCast]; omega
      have hfeq : aFxEq (aOfU8 (aStrByteAt s (i - 1).toNat)) (AVal.int 255) =
          aBool (decide ((aStrByteAt s (i - 1).toNat).toNat = 255)) := by
        simp only [aFxEq, aOfU8, alien_isFix_of_bounds hu8_fx, alien_isFix_of_bounds hb255_fx,
          Bool.and_self, ite_true]
        congr 1
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega)
      rw [hfeq, show aNot (aBool (decide ((aStrByteAt s (i - 1).toNat).toNat = 255))) =
          aBool (!(decide ((aStrByteAt s (i - 1).toNat).toNat = 255))) from aNot_aOfBool _,
        aTruth_aBool]
      by_cases hff : (aStrByteAt s (i - 1).toNat).toNat = 255
      · simp only [hff, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hsub]
        have hstep := ih (i - 1) (by omega) (by omega) (by omega)
        obtain ⟨r, hr_eq, hr_lo, hr_hi, hr_tail, hr_stop⟩ := hstep
        have hr_fx : alienInFix61 r := by
          unfold alienInFix61 aFxHalf
          unfold aFxHalf at hs_fx
          rw [Int.ofNat_eq_natCast] at his hs_fx
          omega
        rw [hr_eq, alien_ret61_of_bounds hr_fx]
        refine ⟨r, rfl, hr_lo, by omega, ?_, hr_stop⟩
        intro idx hidx_ge hidx_lt
        by_cases hlast : idx = (i - 1).toNat
        · rw [hlast]; exact hff
        · exact hr_tail idx hidx_ge (by omega)
      · simp only [hff, decide_false, Bool.not_false, ite_true, alien_ret61_of_bounds hi_fx]
        exact ⟨i, rfl, hloi, Int.le_refl _, fun _ h1 h2 => by omega, fun _ => hff⟩

/-- FJE14: Geometry-to-model bridge and terminal-RO error-selector correspondence connecting
    extracted `ej_geometry_ok_p` and `ej_step4_below_floor_code` to `OsFsFlashJournalSafety`:
    any `Ejgeometry` admitted by `ej_geometry_ok_p` satisfies the `nj = g.segments.toInt.toNat >= 4`
    floor required to construct a valid abstract `PoolInv` initial state for `EJ2` and `EJ3`,
    and whenever `applyTermFail` crosses `< 4` usable segments and latches `errRoLatched = true`,
    extracted `ej_step4_below_floor_code` returns `"ERR_RO"` regardless of `attach_changed`. -/
theorem FJE14_geometry_admits_safe_pool_restart_closure [AValModel]
    (g : AlienNative.Ejgeometry) (hv : AlienNative.Ejgeometry_valid g)
    (hmedia : g.media.size < 1152921504606846976)
    (hok : AlienNative.ej_geometry_ok_p g = true) :
    let init : PoolState :=
      ⟨g.segments.toInt.toNat, [], [],
       [⟨0, 1, 1, true, [], [], [], false, fullLaneRec, fullLaneRec⟩],
       1, 1, [], [], false, 1, [], false, true, false, false⟩
    PoolInv init /\
    (forall st, Reachable init st ->
      (exists win, selectK st.segs = some win /\
        win.lineage = st.winLineage /\
        win.snapSeq >= st.fenceSeq /\
        subsetList st.fenceRecs win.ackedRecs) /\
      (forall badSeg attach_changed,
        let st' := applyTermFail st badSeg
        effectiveUsable st'.nj st'.durRetired st'.devFailed < 4 ->
          st'.mountedRw = false /\ st'.errRoLatched = true /\
          ej_step4_below_floor_code (aOfBool st'.errRoLatched) (aOfBool attach_changed) =
            AVal.str errRoBytes)) := by
  have hgeom := (FJE2_ej_geometry_ok_enforces_four_seg_floor_and_disjoint_extents g hv hmedia).2 hok
  have hnj4 : g.segments.toInt.toNat >= 4 := hgeom.2.2.1
  dsimp only
  let init : PoolState :=
    ⟨g.segments.toInt.toNat, [], [],
     [⟨0, 1, 1, true, [], [], [], false, fullLaneRec, fullLaneRec⟩],
     1, 1, [], [], false, 1, [], false, true, false, false⟩
  have hinv : PoolInv init := by
    refine ⟨hnj4, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨0, 1, 1, true, [], [], [], false, fullLaneRec, fullLaneRec⟩,
        List.mem_cons_self, rfl, rfl, Nat.le_refl _,
        fun _ h => h, fun _ h => h, fun _ h => h, fun h => by cases h⟩
    · intro s hs _ _
      rcases List.mem_cons.mp hs with rfl | hn
      · exact ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun h => by cases h⟩
      · cases hn
    · intro _ s hs _ _
      rcases List.mem_cons.mp hs with rfl | hn
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · cases hn
    · intro hlt
      have heff : effectiveUsable g.segments.toInt.toNat [] [] = g.segments.toInt.toNat :=
        fj_effectiveUsable_empty _
      dsimp only [init] at hlt
      rw [heff] at hlt
      omega
  refine ⟨hinv, ?_⟩
  intro st hreach
  have hej2 := EJ2_unbounded_restart_closure_no_rollback init st hinv hreach
  have hej3 := EJ3_four_segment_floor_and_terminal_ro init st hinv hreach
  refine ⟨?_, ?_⟩
  · obtain ⟨win, hwin, hlin, hseq, _, hrecs, _, _, _⟩ := hej2
    exact ⟨win, hwin, hlin, hseq, hrecs⟩
  · intro badSeg attach_changed hlt
    have hfail := (hej3.2.1 badSeg).2 hlt
    refine ⟨hfail.1, hfail.2.2.1, ?_⟩
    exact (FJE10_step4_below_floor_dominates_stale _ attach_changed).2.1 hfail.2.2.1

/-- FJE15: Constructive non-vacuity witness demonstrating a concrete valid `Ejgeometry`
    accepted by extracted `ej_geometry_ok_p` (both `AlienNative` and `AVal`), proving
    FJE2, FJE3, FJE5, and FJE14 apply to real hardware geometries. -/
theorem FJE15_constructive_geometry_non_vacuity [AValModel] :
    exists g : AlienNative.Ejgeometry,
      AlienNative.Ejgeometry_valid g /\
      g.media.size < 1152921504606846976 /\
      AlienNative.ej_geometry_ok_p g = true /\
      ej_geometry_ok_p (AlienNative.aOf_Ejgeometry g) = aBool true /\
      (AlienNative.ej_block_bytes g).toInt = 4096 /\
      (AlienNative.snapshot_limit g).toInt <= 65535 := by
  let g : AlienNative.Ejgeometry :=
    { blocks := Int64.ofInt 8
      physical := Int64.ofInt 8
      units := Int64.ofInt 16
      unit := Int64.ofInt 256
      segment_blocks := Int64.ofInt 2
      segments := Int64.ofInt 4
      stride := Int64.ofInt 256
      media := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      store_off := Int64.ofInt 0
      pool_off := Int64.ofInt 32768
      device_size := Int64.ofInt 65536
      scan_limit := Int64.ofInt 1024 }
  have hv : AlienNative.Ejgeometry_valid g :=
    ⟨fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds),
     fj_fx_lit (by alien_bounds) (by alien_bounds)⟩
  have hmed : g.media.size < 1152921504606846976 := by decide
  have hok : AlienNative.ej_geometry_ok_p g = true := by decide
  have haval : ej_geometry_ok_p (AlienNative.aOf_Ejgeometry g) = aBool true := by
    rw [fj_geometry_ok_aval_bridge g hv hmed, hok]; rfl
  have heb : (AlienNative.ej_block_bytes g).toInt = 4096 := by decide
  have hsn := (FJE5_snapshot_limit_bounded g hv).2.1
  exact ⟨g, hv, hmed, hok, haval, heb, hsn⟩

end OsFsFlashJournalTypedProofs

#print axioms OsFsFlashJournalTypedProofs.FJE1_ej_nat_p_exact
#print axioms OsFsFlashJournalTypedProofs.FJE2_ej_geometry_ok_enforces_four_seg_floor_and_disjoint_extents
#print axioms OsFsFlashJournalTypedProofs.FJE3_ej_block_bytes_pos_and_bounded
#print axioms OsFsFlashJournalTypedProofs.FJE4_record_shape_p_exact
#print axioms OsFsFlashJournalTypedProofs.FJE5_snapshot_limit_bounded
#print axioms OsFsFlashJournalTypedProofs.FJE6_stride_span_aligned_and_ge
#print axioms OsFsFlashJournalTypedProofs.FJE7_ej_round_up_aligned_and_bounded
#print axioms OsFsFlashJournalTypedProofs.FJE8_range_end_blk_overflow_safe
#print axioms OsFsFlashJournalTypedProofs.FJE9_ej_key_op4_ok_p_exact_binding
#print axioms OsFsFlashJournalTypedProofs.FJE10_step4_below_floor_dominates_stale
#print axioms OsFsFlashJournalTypedProofs.FJE11_rev_floor_new_initial_state
#print axioms OsFsFlashJournalTypedProofs.FJE12_quiesce_fence_latch_blocks_reattach
#print axioms OsFsFlashJournalTypedProofs.FJE13_ej_used_len_bounds_and_non_ff_stop
#print axioms OsFsFlashJournalTypedProofs.FJE14_geometry_admits_safe_pool_restart_closure
#print axioms OsFsFlashJournalTypedProofs.FJE15_constructive_geometry_non_vacuity
