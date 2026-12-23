-- @alien-proof: extracted
-- Lean 4.36.0 (Init-only, kernel-verified) proofs bridging live typed-extracted
-- `lib/os/sys.aln` + `lib/os/vfs.aln` (`OsRefKernelTypedExtracted`) to `AlienOSModel`.
import Init
import AlienPrelude
import AlienTypedPrelude
import AlienSimp
import AlienOSModel
import OsRefKernelTypedExtracted

namespace OsRefKernelTypedProofs

open AlienPrelude AlienTypedPrelude AlienSimp AlienOS OsRefKernelTypedExtracted

/-! ## Section 1: Private Fixnum, Int64 & BitVec Helpers -/

private theorem rk_i64_toInt {n : Int} (hlo : -aFxHalf <= n) (hhi : n < aFxHalf) :
    (Int64.ofInt n).toInt = n :=
  alien_i64_ofInt_toInt (by alien_bounds) (by alien_bounds)

private theorem rk_aOfI64 {n : Int} (hlo : -aFxHalf <= n) (hhi : n < aFxHalf) :
    aOfI64 (Int64.ofInt n) = AVal.int n := by
  rw [aOfI64, rk_i64_toInt hlo hhi]

private theorem rk_inFix61I64 {n : Int} (hlo : -aFxHalf <= n) (hhi : n < aFxHalf) :
    alienInFix61I64 (Int64.ofInt n) :=
  alien_inFix61I64_ofInt n hlo hhi

private theorem rk_aBool_eq_true (b : Bool) : aBool b = aTrue <-> b = true := by
  cases b <;> constructor <;> intro h <;> first | rfl | cases h

private theorem rk_aBool_eq_nil (b : Bool) : aBool b = AVal.nil <-> b = false := by
  cases b <;> constructor <;> intro h <;> first | rfl | cases h

private theorem rk_aIsFix61_iff (n : Int) :
    aTruth (aIsFix61 (AVal.int n)) = true <-> (-aFxHalf <= n /\ n < aFxHalf) := by
  unfold aIsFix61 aFxHalf
  by_cases h : -1152921504606846976 <= n /\ n <= 1152921504606846975
  · simp [h]; omega
  · simp [h]; omega

private def rkRightMask (i : Fin 8) : BitVec 8 :=
  match i.val with
  | 0 => BitVec.ofNat 8 AlienNative.os_right_r.toInt.toNat
  | 1 => BitVec.ofNat 8 AlienNative.os_right_w.toInt.toNat
  | 2 => BitVec.ofNat 8 AlienNative.os_right_x.toInt.toNat
  | 3 => BitVec.ofNat 8 AlienNative.os_right_s.toInt.toNat
  | 4 => BitVec.ofNat 8 AlienNative.os_right_v.toInt.toNat
  | 5 => BitVec.ofNat 8 AlienNative.os_right_g.toInt.toNat
  | 6 => BitVec.ofNat 8 AlienNative.os_right_k.toInt.toNat
  | _ => BitVec.ofNat 8 AlienNative.os_right_i.toInt.toNat

private theorem rk_right_bv_eq :
    BitVec.ofNat 8 AlienNative.os_right_r.toInt.toNat = AlienOS.RIGHT_R /\
    BitVec.ofNat 8 AlienNative.os_right_w.toInt.toNat = AlienOS.RIGHT_W /\
    BitVec.ofNat 8 AlienNative.os_right_x.toInt.toNat = AlienOS.RIGHT_X /\
    BitVec.ofNat 8 AlienNative.os_right_s.toInt.toNat = AlienOS.RIGHT_S /\
    BitVec.ofNat 8 AlienNative.os_right_v.toInt.toNat = AlienOS.RIGHT_V /\
    BitVec.ofNat 8 AlienNative.os_right_g.toInt.toNat = AlienOS.RIGHT_G /\
    BitVec.ofNat 8 AlienNative.os_right_k.toInt.toNat = AlienOS.RIGHT_K /\
    BitVec.ofNat 8 AlienNative.os_right_i.toInt.toNat = AlienOS.RIGHT_I := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem rk_right_mask_disjoint (i j : Fin 8) (hne : i ≠ j) :
    (rkRightMask i &&& rkRightMask j) = 0#8 := by
  revert i j hne
  decide

private theorem rk_cap_rights_pack (oid : ObjId) (rights : Rights) (ep : Epoch) (active : Bool) :
    cap_rights (cap_pack oid rights ep active) = rights := by
  unfold cap_rights cap_pack CAP_MASK_ACTIVE
  apply BitVec.eq_of_getElem_eq
  intro i hi
  cases active <;> simp

private theorem rk_seg_end_ok_native_iff {size dots : Int}
    (hs0 : -aFxHalf <= size) (hs1 : size < aFxHalf)
    (hd0 : -aFxHalf <= dots) (hd1 : dots < aFxHalf) :
    AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots) = true <->
      (size > 0 /\ (dots = 0 \/ size > 2)) := by
  simp only [AlienNative.seg_end_ok_p, aFx61Gt, aFx61Eq,
    rk_i64_toInt hs0 hs1, rk_i64_toInt hd0 hd1,
    rk_i64_toInt (n := 0) (by alien_bounds) (by alien_bounds),
    rk_i64_toInt (n := 2) (by alien_bounds) (by alien_bounds),
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private theorem rk_char_code_head (b : UInt8) (bs : List UInt8) :
    aCharCodeAt (AVal.str (b :: bs)) (AVal.int 0) = AVal.int (Int.ofNat b.toNat) := by
  simp [aCharCodeAt, aIsFix, aFxHalf]

private theorem rk_fx_eq_byte (b : UInt8) :
    aFxEq (AVal.int (Int.ofNat b.toNat)) (AVal.int 47) = aBool (decide (b.toNat = 47)) := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hf1 : aIsFix (Int.ofNat b.toNat) = true := by
    simp only [aIsFix, aFxHalf, Int.ofNat_eq_natCast, decide_eq_true_eq]; omega
  have hf2 : aIsFix 47 = true := by decide
  simp only [aFxEq, hf1, hf2, Bool.and_self, ite_true]
  by_cases h : b.toNat = 47
  · simp [h]
  · have hne : Int.ofNat b.toNat ≠ 47 := by rw [Int.ofNat_eq_natCast]; omega
    simp only [h, hne, decide_false]

/-! ## Section 2: Extracted Rights, Constants, Counter & Quota Theorems (RK1-RK8) -/

/-- RK1: All 8 extracted `os_right_{r,w,x,s,v,g,k,i}` values (both `AlienNative` `Int64.toInt`
    and `AVal` via `*_aval_bridge`) match `AlienOS.RIGHT_{R,W,X,S,V,G,K,I}_NAT`. -/
theorem RK1_extracted_rights_match_model [AValModel] :
    (AlienNative.os_right_r.toInt = Int.ofNat AlienOS.RIGHT_R_NAT /\
     AlienNative.os_right_w.toInt = Int.ofNat AlienOS.RIGHT_W_NAT /\
     AlienNative.os_right_x.toInt = Int.ofNat AlienOS.RIGHT_X_NAT /\
     AlienNative.os_right_s.toInt = Int.ofNat AlienOS.RIGHT_S_NAT /\
     AlienNative.os_right_v.toInt = Int.ofNat AlienOS.RIGHT_V_NAT /\
     AlienNative.os_right_g.toInt = Int.ofNat AlienOS.RIGHT_G_NAT /\
     AlienNative.os_right_k.toInt = Int.ofNat AlienOS.RIGHT_K_NAT /\
     AlienNative.os_right_i.toInt = Int.ofNat AlienOS.RIGHT_I_NAT) /\
    (os_right_r = AVal.int (Int.ofNat AlienOS.RIGHT_R_NAT) /\
     os_right_w = AVal.int (Int.ofNat AlienOS.RIGHT_W_NAT) /\
     os_right_x = AVal.int (Int.ofNat AlienOS.RIGHT_X_NAT) /\
     os_right_s = AVal.int (Int.ofNat AlienOS.RIGHT_S_NAT) /\
     os_right_v = AVal.int (Int.ofNat AlienOS.RIGHT_V_NAT) /\
     os_right_g = AVal.int (Int.ofNat AlienOS.RIGHT_G_NAT) /\
     os_right_k = AVal.int (Int.ofNat AlienOS.RIGHT_K_NAT) /\
     os_right_i = AVal.int (Int.ofNat AlienOS.RIGHT_I_NAT)) := by
  have hr : AlienNative.os_right_r.toInt = Int.ofNat AlienOS.RIGHT_R_NAT := by decide
  have hw : AlienNative.os_right_w.toInt = Int.ofNat AlienOS.RIGHT_W_NAT := by decide
  have hx : AlienNative.os_right_x.toInt = Int.ofNat AlienOS.RIGHT_X_NAT := by decide
  have hs : AlienNative.os_right_s.toInt = Int.ofNat AlienOS.RIGHT_S_NAT := by decide
  have hv : AlienNative.os_right_v.toInt = Int.ofNat AlienOS.RIGHT_V_NAT := by decide
  have hg : AlienNative.os_right_g.toInt = Int.ofNat AlienOS.RIGHT_G_NAT := by decide
  have hk : AlienNative.os_right_k.toInt = Int.ofNat AlienOS.RIGHT_K_NAT := by decide
  have hi : AlienNative.os_right_i.toInt = Int.ofNat AlienOS.RIGHT_I_NAT := by decide
  refine ⟨⟨hr, hw, hx, hs, hv, hg, hk, hi⟩, ?_⟩
  rw [AlienNative.os_right_r_aval_bridge, AlienNative.os_right_w_aval_bridge,
      AlienNative.os_right_x_aval_bridge, AlienNative.os_right_s_aval_bridge,
      AlienNative.os_right_v_aval_bridge, AlienNative.os_right_g_aval_bridge,
      AlienNative.os_right_k_aval_bridge, AlienNative.os_right_i_aval_bridge]
  simp only [aOfI64, hr, hw, hx, hs, hv, hg, hk, hi, and_self]

/-- RK2: The 8 extracted `BitVec 8` right masks match `AlienOS.RIGHT_*`, are pairwise disjoint
    across all distinct indices `i ≠ j : Fin 8`, and OR to `0xFF#8` (`255`). -/
theorem RK2_extracted_rights_bitwise_disjoint_and_cover :
    (BitVec.ofNat 8 AlienNative.os_right_r.toInt.toNat = AlienOS.RIGHT_R /\
     BitVec.ofNat 8 AlienNative.os_right_w.toInt.toNat = AlienOS.RIGHT_W /\
     BitVec.ofNat 8 AlienNative.os_right_x.toInt.toNat = AlienOS.RIGHT_X /\
     BitVec.ofNat 8 AlienNative.os_right_s.toInt.toNat = AlienOS.RIGHT_S /\
     BitVec.ofNat 8 AlienNative.os_right_v.toInt.toNat = AlienOS.RIGHT_V /\
     BitVec.ofNat 8 AlienNative.os_right_g.toInt.toNat = AlienOS.RIGHT_G /\
     BitVec.ofNat 8 AlienNative.os_right_k.toInt.toNat = AlienOS.RIGHT_K /\
     BitVec.ofNat 8 AlienNative.os_right_i.toInt.toNat = AlienOS.RIGHT_I) /\
    (∀ i j : Fin 8, i ≠ j -> (rkRightMask i &&& rkRightMask j) = 0#8) /\
    ((BitVec.ofNat 8 AlienNative.os_right_r.toInt.toNat |||
      BitVec.ofNat 8 AlienNative.os_right_w.toInt.toNat |||
      BitVec.ofNat 8 AlienNative.os_right_x.toInt.toNat |||
      BitVec.ofNat 8 AlienNative.os_right_s.toInt.toNat |||
      BitVec.ofNat 8 AlienNative.os_right_v.toInt.toNat |||
      BitVec.ofNat 8 AlienNative.os_right_g.toInt.toNat |||
      BitVec.ofNat 8 AlienNative.os_right_k.toInt.toNat |||
      BitVec.ofNat 8 AlienNative.os_right_i.toInt.toNat) = 0xFF#8 /\
     (0xFF#8 : BitVec 8).toNat = 255) := by
  exact ⟨rk_right_bv_eq, rk_right_mask_disjoint, by decide, by decide⟩

/-- RK3: Extracted `os_rights_p` accepts `AVal.int m` iff `0 <= m /\ m <= 255`, and rejects
    negative integers, integers `>= 256`, `AVal.nil`, `AVal.str`, and every non-int `AVal`. -/
theorem RK3_extracted_rights_p_exact [AValModel] :
    (∀ m : Int,
      (os_rights_p (AVal.int m) = aTrue <-> (0 <= m /\ m <= 255)) /\
      (os_rights_p (AVal.int m) = AVal.nil <-> (m < 0 \/ m >= 256))) /\
    (os_rights_p AVal.nil = AVal.nil) /\
    (∀ s : List UInt8, os_rights_p (AVal.str s) = AVal.nil) /\
    (∀ v : AVal, (∀ m : Int, v ≠ AVal.int m) -> os_rights_p v = AVal.nil) := by
  have hnon : ∀ v : AVal, (∀ m : Int, v ≠ AVal.int m) -> os_rights_p v = AVal.nil := by
    intro v hv
    cases v with
    | int n => exact absurd rfl (hv n)
    | _ => simp [os_rights_p, aIsFix61]
  refine ⟨?_, by simp [os_rights_p, aIsFix61], fun s => by simp [os_rights_p, aIsFix61], hnon⟩
  intro m
  have hval : os_rights_p (AVal.int m) = aBool (decide (0 <= m /\ m <= 255)) := by
    unfold os_rights_p
    by_cases hfx : -aFxHalf <= m /\ m < aFxHalf
    · have hf1 : aTruth (aIsFix61 (AVal.int m)) = true := (rk_aIsFix61_iff m).mpr hfx
      have hfm : aIsFix m = true := by simp only [aIsFix, decide_eq_true_eq]; exact hfx
      have hf0 : aIsFix 0 = true := by decide
      have hf255 : aIsFix 255 = true := by decide
      simp only [hf1, ite_true, aFxGe, aFxLe, hfm, hf0, hf255, Bool.and_self]
      by_cases h0 : 0 <= m
      · have hge : decide (m >= 0) = true := by rw [decide_eq_true_eq]; omega
        rw [hge]
        simp only [aBool, aTruth, ite_true]
        by_cases h255 : m <= 255
        · have hle : decide (m <= 255) = true := by rw [decide_eq_true_eq]; omega
          have hd : decide (0 <= m /\ m <= 255) = true := by rw [decide_eq_true_eq]; exact ⟨h0, h255⟩
          rw [hle, hd]
        · have hle : decide (m <= 255) = false := by rw [decide_eq_false_iff_not]; omega
          have hd : decide (0 <= m /\ m <= 255) = false := by rw [decide_eq_false_iff_not]; omega
          rw [hle, hd]
      · have hge : decide (m >= 0) = false := by rw [decide_eq_false_iff_not]; omega
        have hd : decide (0 <= m /\ m <= 255) = false := by rw [decide_eq_false_iff_not]; omega
        rw [hge, hd]; rfl
    · have hf1 : aTruth (aIsFix61 (AVal.int m)) = false := by
        cases htr : aTruth (aIsFix61 (AVal.int m))
        · rfl
        · exact absurd ((rk_aIsFix61_iff m).mp htr) hfx
      have hd : decide (0 <= m /\ m <= 255) = false := by
        rw [decide_eq_false_iff_not]; intro h; apply hfx; unfold aFxHalf; omega
      rw [hf1, hd]; rfl
  rw [hval, rk_aBool_eq_true, rk_aBool_eq_nil, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨Iff.rfl, ⟨fun h => by omega, fun h => by omega⟩⟩

/-- RK4: Extracted `os_cap_flag_oneshot = 1`, `os_profile_all = 127`, and
    `os_ctr_max = 4503599627370495 = 2^52 - 1 = AlienOS.refSlotEpochMax` over both
    `AlienNative` and `AVal`. -/
theorem RK4_extracted_constants_exact [AValModel] :
    (AlienNative.os_cap_flag_oneshot.toInt = 1 /\ os_cap_flag_oneshot = AVal.int 1) /\
    (AlienNative.os_profile_all.toInt = 127 /\ os_profile_all = AVal.int 127) /\
    (AlienNative.os_ctr_max.toInt = 4503599627370495 /\
     AlienNative.os_ctr_max.toInt = Int.ofNat AlienOS.refSlotEpochMax /\
     AlienNative.os_ctr_max.toInt = (2 : Int) ^ 52 - 1 /\
     os_ctr_max = AVal.int 4503599627370495) := by
  have h1 : AlienNative.os_cap_flag_oneshot.toInt = 1 := by decide
  have h2 : AlienNative.os_profile_all.toInt = 127 := by decide
  have h3 : AlienNative.os_ctr_max.toInt = 4503599627370495 := by decide
  have h3m : AlienNative.os_ctr_max.toInt = Int.ofNat AlienOS.refSlotEpochMax := by decide
  have h3p : AlienNative.os_ctr_max.toInt = (2 : Int) ^ 52 - 1 := by decide
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, h3m, h3p, ?_⟩⟩
  · rw [AlienNative.os_cap_flag_oneshot_aval_bridge, aOfI64, h1]
  · rw [AlienNative.os_profile_all_aval_bridge, aOfI64, h2]
  · rw [AlienNative.os_ctr_max_aval_bridge, aOfI64, h3]

/-- RK5: Extracted `os_ctr_p` accepts `AVal.int n` iff `0 <= n /\ n <= 4503599627370495`, and
    rejects out-of-range integers (negative, `> 4503599627370495`, BigInts) and all non-int values. -/
theorem RK5_extracted_ctr_p_exact [AValModel] :
    (∀ n : Int,
      (os_ctr_p (AVal.int n) = aTrue <-> (0 <= n /\ n <= 4503599627370495)) /\
      (os_ctr_p (AVal.int n) = AVal.nil <-> (n < 0 \/ n > 4503599627370495))) /\
    (∀ v : AVal, (∀ n : Int, v ≠ AVal.int n) -> os_ctr_p v = AVal.nil) := by
  refine ⟨?_, ?_⟩
  · intro n
    have hval : os_ctr_p (AVal.int n) = aBool (decide (0 <= n /\ n <= 4503599627370495)) := by
      unfold os_ctr_p
      by_cases hfx : -aFxHalf <= n /\ n < aFxHalf
      · have hf1 : aTruth (aIsFix61 (AVal.int n)) = true := (rk_aIsFix61_iff n).mpr hfx
        have hfn : aIsFix n = true := by simp only [aIsFix, decide_eq_true_eq]; exact hfx
        have hf0 : aIsFix 0 = true := by decide
        have hfmax : aIsFix 4503599627370495 = true := by decide
        simp only [hf1, ite_true, aFxGe, aFxLe, hfn, hf0, hfmax, Bool.and_self]
        by_cases h0 : 0 <= n
        · have hge : decide (n >= 0) = true := by rw [decide_eq_true_eq]; omega
          rw [hge]
          simp only [aBool, aTruth, ite_true]
          by_cases hhi : n <= 4503599627370495
          · have hle : decide (n <= 4503599627370495) = true := by rw [decide_eq_true_eq]; omega
            have hd : decide (0 <= n /\ n <= 4503599627370495) = true := by rw [decide_eq_true_eq]; exact ⟨h0, hhi⟩
            rw [hle, hd]
          · have hle : decide (n <= 4503599627370495) = false := by rw [decide_eq_false_iff_not]; omega
            have hd : decide (0 <= n /\ n <= 4503599627370495) = false := by rw [decide_eq_false_iff_not]; omega
            rw [hle, hd]
        · have hge : decide (n >= 0) = false := by rw [decide_eq_false_iff_not]; omega
          have hd : decide (0 <= n /\ n <= 4503599627370495) = false := by rw [decide_eq_false_iff_not]; omega
          rw [hge, hd]; rfl
      · have hf1 : aTruth (aIsFix61 (AVal.int n)) = false := by
          cases htr : aTruth (aIsFix61 (AVal.int n))
          · rfl
          · exact absurd ((rk_aIsFix61_iff n).mp htr) hfx
        have hd : decide (0 <= n /\ n <= 4503599627370495) = false := by
          rw [decide_eq_false_iff_not]; intro h; apply hfx; unfold aFxHalf; omega
        rw [hf1, hd]; rfl
    rw [hval, rk_aBool_eq_true, rk_aBool_eq_nil, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨Iff.rfl, ⟨fun h => by omega, fun h => by omega⟩⟩
  · intro v hv
    cases v with
    | int n => exact absurd rfl (hv n)
    | _ => simp [os_ctr_p, aIsFix61]

/-- RK6: For all 61-bit fixnums `n` with `0 <= n < 4503599627370495`, extracted `os_ctr_next`
    (both `AlienNative` and `AVal`) returns `n + 1 > n`, stays valid under `os_ctr_p`, and
    matches `AlienOS.refSlotEpochNext n.toNat`. -/
theorem RK6_extracted_ctr_next_strict_monotone [AValModel] (n : Int)
    (hlo : 0 <= n) (hhi : n < 4503599627370495) :
    (AlienNative.os_ctr_next (Int64.ofInt n)).toInt = n + 1 /\
    (AlienNative.os_ctr_next (Int64.ofInt n)).toInt > n /\
    os_ctr_next (AVal.int n) = AVal.int (n + 1) /\
    os_ctr_p (os_ctr_next (AVal.int n)) = aTrue /\
    AlienOS.refSlotEpochNext n.toNat = some (n.toNat + 1) := by
  have hn_lo : -aFxHalf <= n := by alien_bounds
  have hn_hi : n < aFxHalf := by alien_bounds
  have h1_lo : -aFxHalf <= (1 : Int) := by alien_bounds
  have h1_hi : (1 : Int) < aFxHalf := by alien_bounds
  have hmax_lo : -aFxHalf <= (4503599627370495 : Int) := by alien_bounds
  have hmax_hi : (4503599627370495 : Int) < aFxHalf := by alien_bounds
  have hge : aFx61Ge (Int64.ofInt n) (Int64.ofInt 4503599627370495) = false := by
    simp only [aFx61Ge, rk_i64_toInt hn_lo hn_hi, rk_i64_toInt hmax_lo hmax_hi,
      decide_eq_false_iff_not]; omega
  have hadd : (aFx61Add (Int64.ofInt n) (Int64.ofInt 1)).toInt = n + 1 := by
    rw [aFx61Add_no_wrap (Int64.ofInt n) (Int64.ofInt 1)
          (rk_inFix61I64 hn_lo hn_hi) (rk_inFix61I64 h1_lo h1_hi)
          (by rw [rk_i64_toInt hn_lo hn_hi, rk_i64_toInt h1_lo h1_hi]; alien_bounds),
        rk_i64_toInt hn_lo hn_hi, rk_i64_toInt h1_lo h1_hi]
  have hnat : (AlienNative.os_ctr_next (Int64.ofInt n)).toInt = n + 1 := by
    unfold AlienNative.os_ctr_next
    simp only [hge, Bool.false_eq_true, ite_false, hadd]
    exact rk_i64_toInt (by alien_bounds) (by alien_bounds)
  have haval : os_ctr_next (AVal.int n) = AVal.int (n + 1) := by
    rw [<- rk_aOfI64 hn_lo hn_hi,
        AlienNative.os_ctr_next_aval_bridge _ (rk_inFix61I64 hn_lo hn_hi),
        aOfI64, hnat]
  have hvalid : os_ctr_p (os_ctr_next (AVal.int n)) = aTrue := by
    rw [haval]
    exact ((RK5_extracted_ctr_p_exact.1 (n + 1)).1).mpr (by omega)
  have href : AlienOS.refSlotEpochNext n.toNat = some (n.toNat + 1) := by
    unfold AlienOS.refSlotEpochNext AlienOS.refSlotEpochMax
    have hlt : n.toNat < 4503599627370495 := by omega
    simp [hlt]
  exact ⟨hnat, by omega, haval, hvalid, href⟩

/-- RK7: For all 61-bit fixnums `n >= 4503599627370495`, extracted `os_ctr_next` (both
    `AlienNative` and `AVal`) saturates fail-closed to `-1`, which is rejected by `os_ctr_p`
    (never wraps to `0` or repeats a valid counter), matching `AlienOS.refSlotEpochNext = none`. -/
theorem RK7_extracted_ctr_next_saturates_fail_closed [AValModel] (n : Int)
    (hge_in : 4503599627370495 <= n) (hhi : n < aFxHalf) :
    (AlienNative.os_ctr_next (Int64.ofInt n)).toInt = -1 /\
    os_ctr_next (AVal.int n) = AVal.int (-1) /\
    os_ctr_p (os_ctr_next (AVal.int n)) = AVal.nil /\
    AlienOS.refSlotEpochNext n.toNat = none := by
  have hn_lo : -aFxHalf <= n := by alien_bounds
  have hmax_lo : -aFxHalf <= (4503599627370495 : Int) := by alien_bounds
  have hmax_hi : (4503599627370495 : Int) < aFxHalf := by alien_bounds
  have hge : aFx61Ge (Int64.ofInt n) (Int64.ofInt 4503599627370495) = true := by
    simp only [aFx61Ge, rk_i64_toInt hn_lo hhi, rk_i64_toInt hmax_lo hmax_hi,
      decide_eq_true_eq]; omega
  have hnat : (AlienNative.os_ctr_next (Int64.ofInt n)).toInt = -1 := by
    unfold AlienNative.os_ctr_next
    simp only [hge, ite_true]
    exact rk_i64_toInt (by alien_bounds) (by alien_bounds)
  have haval : os_ctr_next (AVal.int n) = AVal.int (-1) := by
    rw [<- rk_aOfI64 hn_lo hhi,
        AlienNative.os_ctr_next_aval_bridge _ (rk_inFix61I64 hn_lo hhi),
        aOfI64, hnat]
  have hrej : os_ctr_p (os_ctr_next (AVal.int n)) = AVal.nil := by
    rw [haval]
    exact ((RK5_extracted_ctr_p_exact.1 (-1)).2).mpr (by omega)
  have href : AlienOS.refSlotEpochNext n.toNat = none := by
    unfold AlienOS.refSlotEpochNext AlienOS.refSlotEpochMax
    have hnotlt : ¬ (n.toNat < 4503599627370495) := by omega
    simp [hnotlt]
  exact ⟨hnat, haval, hrej, href⟩

/-- RK8: Extracted `lib/os/vfs.aln` `quota_p` accepts `AVal.int q` iff
    `0 <= q /\ q <= 1152921504606846975`, and rejects negative fixnums, BigInts, and non-ints. -/
theorem RK8_extracted_quota_p_exact [AValModel] :
    (∀ q : Int,
      (quota_p (AVal.int q) = aTrue <-> (0 <= q /\ q <= 1152921504606846975)) /\
      (quota_p (AVal.int q) = AVal.nil <-> (q < 0 \/ q > 1152921504606846975))) /\
    (∀ v : AVal, (∀ q : Int, v ≠ AVal.int q) -> quota_p v = AVal.nil) := by
  refine ⟨?_, ?_⟩
  · intro q
    have hval : quota_p (AVal.int q) = aBool (decide (0 <= q /\ q <= 1152921504606846975)) := by
      unfold quota_p
      by_cases hfx : -aFxHalf <= q /\ q < aFxHalf
      · have hf1 : aTruth (aIsFix61 (AVal.int q)) = true := (rk_aIsFix61_iff q).mpr hfx
        have hfq : aIsFix q = true := by simp only [aIsFix, decide_eq_true_eq]; exact hfx
        have hf0 : aIsFix 0 = true := by decide
        simp only [hf1, ite_true, aFxGe, hfq, hf0, Bool.and_self]
        by_cases h0 : 0 <= q
        · have hge : decide (q >= 0) = true := by rw [decide_eq_true_eq]; omega
          have hd : decide (0 <= q /\ q <= 1152921504606846975) = true := by
            rw [decide_eq_true_eq]; unfold aFxHalf at hfx; omega
          rw [hge, hd]
        · have hge : decide (q >= 0) = false := by rw [decide_eq_false_iff_not]; omega
          have hd : decide (0 <= q /\ q <= 1152921504606846975) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [hge, hd]
      · have hf1 : aTruth (aIsFix61 (AVal.int q)) = false := by
          cases htr : aTruth (aIsFix61 (AVal.int q))
          · rfl
          · exact absurd ((rk_aIsFix61_iff q).mp htr) hfx
        have hd : decide (0 <= q /\ q <= 1152921504606846975) = false := by
          rw [decide_eq_false_iff_not]; intro h; apply hfx; unfold aFxHalf; omega
        rw [hf1, hd]; rfl
    rw [hval, rk_aBool_eq_true, rk_aBool_eq_nil, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨Iff.rfl, ⟨fun h => by omega, fun h => by omega⟩⟩
  · intro v hv
    cases v with
    | int q => exact absurd rfl (hv q)
    | _ => simp [quota_p, aIsFix61]

/-! ## Section 3: Extracted VFS Path Validation & Traversal-Rejection Theorems (RK9-RK13) -/

/-- RK9: Extracted `lib/os/vfs.aln` `seg_end_ok_p` (both `AlienNative` and `AVal` via
    `seg_end_ok_p_aval_bridge`) accepts iff `size > 0 /\ (dots = 0 \/ size > 2)`:
    rejects empty (`size <= 0`), `"."` (`size = 1, dots = 1`), and `".."` (`size = 2, dots = 1`),
    and accepts all non-dot segments (`size >= 1, dots = 0`) and segments of length `>= 3`. -/
theorem RK9_extracted_seg_end_ok_p_rejects_empty_and_dot_traversal [AValModel] :
    (∀ size dots : Int, -aFxHalf <= size -> size < aFxHalf -> -aFxHalf <= dots -> dots < aFxHalf ->
      (AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots) = true <->
        (size > 0 /\ (dots = 0 \/ size > 2))) /\
      seg_end_ok_p (AVal.int size) (AVal.int dots) =
        aOfBool (AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots))) /\
    (∀ size dots : Int, -aFxHalf <= size -> size <= 0 -> -aFxHalf <= dots -> dots < aFxHalf ->
      AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots) = false /\
      seg_end_ok_p (AVal.int size) (AVal.int dots) = AVal.nil) /\
    (AlienNative.seg_end_ok_p (Int64.ofInt 1) (Int64.ofInt 1) = false /\
     seg_end_ok_p (AVal.int 1) (AVal.int 1) = AVal.nil /\
     AlienNative.seg_end_ok_p (Int64.ofInt 2) (Int64.ofInt 1) = false /\
     seg_end_ok_p (AVal.int 2) (AVal.int 1) = AVal.nil) /\
    (∀ size : Int, 1 <= size -> size < aFxHalf ->
      AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt 0) = true /\
      seg_end_ok_p (AVal.int size) (AVal.int 0) = aTrue) /\
    (∀ size dots : Int, 3 <= size -> size < aFxHalf -> -aFxHalf <= dots -> dots < aFxHalf ->
      AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots) = true /\
      seg_end_ok_p (AVal.int size) (AVal.int dots) = aTrue) := by
  have hall : ∀ size dots : Int,
      -aFxHalf <= size -> size < aFxHalf -> -aFxHalf <= dots -> dots < aFxHalf ->
      (AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots) = true <->
        (size > 0 /\ (dots = 0 \/ size > 2))) /\
      seg_end_ok_p (AVal.int size) (AVal.int dots) =
        aOfBool (AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots)) := by
    intro size dots hs0 hs1 hd0 hd1
    refine ⟨rk_seg_end_ok_native_iff hs0 hs1 hd0 hd1, ?_⟩
    rw [<- rk_aOfI64 hs0 hs1, <- rk_aOfI64 hd0 hd1]
    exact AlienNative.seg_end_ok_p_aval_bridge _ _
      (rk_inFix61I64 hs0 hs1) (rk_inFix61I64 hd0 hd1)
  refine ⟨hall, ?_, ?_, ?_, ?_⟩
  · intro size dots hs0 hsle hd0 hd1
    have hspec := hall size dots hs0 (by alien_bounds) hd0 hd1
    have hf : AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots) = false :=
      Bool.eq_false_iff.mpr fun ht => by have := hspec.1.mp ht; omega
    exact ⟨hf, by rw [hspec.2, hf]; rfl⟩
  · have h1 := hall 1 1 (by alien_bounds) (by alien_bounds) (by alien_bounds) (by alien_bounds)
    have h2 := hall 2 1 (by alien_bounds) (by alien_bounds) (by alien_bounds) (by alien_bounds)
    have hf1 : AlienNative.seg_end_ok_p (Int64.ofInt 1) (Int64.ofInt 1) = false :=
      Bool.eq_false_iff.mpr fun ht => by have := h1.1.mp ht; omega
    have hf2 : AlienNative.seg_end_ok_p (Int64.ofInt 2) (Int64.ofInt 1) = false :=
      Bool.eq_false_iff.mpr fun ht => by have := h2.1.mp ht; omega
    exact ⟨hf1, by rw [h1.2, hf1]; rfl, hf2, by rw [h2.2, hf2]; rfl⟩
  · intro size hs1 hshi
    have hspec := hall size 0 (by alien_bounds) hshi (by alien_bounds) (by alien_bounds)
    have ht : AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt 0) = true :=
      hspec.1.mpr ⟨by omega, Or.inl rfl⟩
    exact ⟨ht, by rw [hspec.2, ht]; rfl⟩
  · intro size dots hs3 hshi hd0 hd1
    have hspec := hall size dots (by alien_bounds) hshi hd0 hd1
    have ht : AlienNative.seg_end_ok_p (Int64.ofInt size) (Int64.ofInt dots) = true :=
      hspec.1.mpr ⟨by omega, Or.inr (by omega)⟩
    exact ⟨ht, by rw [hspec.2, ht]; rfl⟩

/-- RK10: Extracted `os_vfs_canon_p` rejects non-strings, `""`, strings longer than `1024`
    (with 61-bit fixnum length), and any string not starting with `'/'` (`47`), and accepts `"/"`. -/
theorem RK10_extracted_vfs_canon_p_rejects_empty_and_non_slash [AValModel] :
    (∀ (fuel : Nat) (v : AVal), (∀ s : List UInt8, v ≠ AVal.str s) ->
      os_vfs_canon_p fuel v = AVal.nil) /\
    (∀ fuel : Nat, os_vfs_canon_p fuel (AVal.str []) = AVal.nil) /\
    (∀ (fuel : Nat) (s : List UInt8), 1024 < s.length -> Int.ofNat s.length < aFxHalf ->
      os_vfs_canon_p fuel (AVal.str s) = AVal.nil) /\
    (∀ (fuel : Nat) (b : UInt8) (bs : List UInt8), b.toNat ≠ 47 ->
      os_vfs_canon_p fuel (AVal.str (b :: bs)) = AVal.nil) /\
    (∀ fuel : Nat, os_vfs_canon_p fuel (AVal.str ([47] : List UInt8)) = aTrue) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro fuel v hv
    cases v with
    | str s => exact absurd rfl (hv s)
    | _ => unfold os_vfs_canon_p; rfl
  · intro fuel
    unfold os_vfs_canon_p
    have h0 : aTruth (aFxGe (aLen (AVal.str [])) (AVal.int 1)) = false := by decide
    have hs : aTruth (aStrP (AVal.str [])) = true := rfl
    rw [hs, h0]; rfl
  · intro fuel s hgt hfx
    have hfl : aIsFix (Int.ofNat s.length) = true := by
      simp only [aIsFix, aFxHalf, Int.ofNat_eq_natCast, decide_eq_true_eq] at *; omega
    have hf1 : aIsFix 1 = true := by decide
    have hf1024 : aIsFix 1024 = true := by decide
    have hge1 : decide (Int.ofNat s.length >= 1) = true := by
      rw [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
    have hnotle : decide (Int.ofNat s.length <= 1024) = false := by
      rw [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
    have hstr : aTruth (aStrP (AVal.str s)) = true := rfl
    have h1 : aTruth (aFxGe (aLen (AVal.str s)) (AVal.int 1)) = true := by
      simp only [aLen, aFxGe, hfl, hf1, Bool.and_self, ite_true, hge1]; rfl
    have h2 : aTruth (aFxLe (aLen (AVal.str s)) (AVal.int 1024)) = false := by
      simp only [aLen, aFxLe, hfl, hf1024, Bool.and_self, ite_true, hnotle]; rfl
    unfold os_vfs_canon_p
    rw [hstr, h1, h2]; rfl
  · intro fuel b bs hne
    unfold os_vfs_canon_p
    have hstr : aTruth (aStrP (AVal.str (b :: bs))) = true := rfl
    have hcc : aTruth (aFxEq (aCharCodeAt (AVal.str (b :: bs)) (AVal.int 0)) (AVal.int 47)) = false := by
      rw [rk_char_code_head, rk_fx_eq_byte]
      have hd : decide (b.toNat = 47) = false := by rw [decide_eq_false_iff_not]; exact hne
      rw [hd]; rfl
    rw [hstr, hcc]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    cases aTruth (aFxGe (aLen (AVal.str (b :: bs))) (AVal.int 1))
    · rfl
    · cases aTruth (aFxLe (aLen (AVal.str (b :: bs))) (AVal.int 1024)) <;> rfl
  · intro fuel
    unfold os_vfs_canon_p
    have hs : aTruth (aStrP (AVal.str ([47] : List UInt8))) = true := rfl
    have h1 : aTruth (aFxGe (aLen (AVal.str ([47] : List UInt8))) (AVal.int 1)) = true := by decide
    have h2 : aTruth (aFxLe (aLen (AVal.str ([47] : List UInt8))) (AVal.int 1024)) = true := by decide
    have h3 : aTruth (aFxEq (aCharCodeAt (AVal.str ([47] : List UInt8)) (AVal.int 0)) (AVal.int 47)) = true := by decide
    have h4 : aFxEq (aLen (AVal.str ([47] : List UInt8))) (AVal.int 1) = aTrue := by decide
    rw [hs, h1, h2, h3, h4]; rfl

/-- RK11: For every `AVal` `p` and any fuels `fuel1, fuel2`, extracted `os_vfs_canon_p` and
    `os_vfs_rel_p` are strictly disjoint (cannot both be truthy); furthermore `os_vfs_rel_p`
    rejects non-strings, `""`, `"/"`, any leading `'/'`, and oversize strings (`> 1024`). -/
theorem RK11_extracted_vfs_rel_p_disjoint_from_canon_p [AValModel] :
    (∀ (fuel1 fuel2 : Nat) (p : AVal),
      Not (aTruth (os_vfs_canon_p fuel1 p) = true /\ aTruth (os_vfs_rel_p fuel2 p) = true)) /\
    (∀ (fuel : Nat) (v : AVal), (∀ s : List UInt8, v ≠ AVal.str s) ->
      os_vfs_rel_p fuel v = AVal.nil) /\
    (∀ fuel : Nat, os_vfs_rel_p fuel (AVal.str []) = AVal.nil) /\
    (∀ fuel : Nat, os_vfs_rel_p fuel (AVal.str ([47] : List UInt8)) = AVal.nil) /\
    (∀ (fuel : Nat) (bs : List UInt8),
      os_vfs_rel_p fuel (AVal.str (UInt8.ofNat 47 :: bs)) = AVal.nil) /\
    (∀ (fuel : Nat) (s : List UInt8), 1024 < s.length -> Int.ofNat s.length < aFxHalf ->
      os_vfs_rel_p fuel (AVal.str s) = AVal.nil) := by
  have hrel_slash : ∀ (fuel : Nat) (bs : List UInt8),
      os_vfs_rel_p fuel (AVal.str (UInt8.ofNat 47 :: bs)) = AVal.nil := by
    intro fuel bs
    unfold os_vfs_rel_p
    have hstr : aTruth (aStrP (AVal.str (UInt8.ofNat 47 :: bs))) = true := rfl
    have hb47 : (UInt8.ofNat 47).toNat = 47 := by decide
    have hcc : aTruth (aNot (aFxEq (aCharCodeAt (AVal.str (UInt8.ofNat 47 :: bs)) (AVal.int 0)) (AVal.int 47))) = false := by
      rw [rk_char_code_head, rk_fx_eq_byte, hb47]; rfl
    rw [hstr, hcc]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    cases aTruth (aFxGe (aLen (AVal.str (UInt8.ofNat 47 :: bs))) (AVal.int 1))
    · rfl
    · cases aTruth (aFxLe (aLen (AVal.str (UInt8.ofNat 47 :: bs))) (AVal.int 1024)) <;> rfl
  refine ⟨?_, ?_, ?_, ?_, hrel_slash, ?_⟩
  · intro fuel1 fuel2 p ⟨hc, hr⟩
    cases p with
    | str s =>
      cases s with
      | nil =>
        rw [RK10_extracted_vfs_canon_p_rejects_empty_and_non_slash.2.1 fuel1] at hc
        cases hc
      | cons b bs =>
        by_cases h47 : b.toNat = 47
        · have hbe : b = UInt8.ofNat 47 := by
            apply UInt8.toBitVec_inj.mp
            apply BitVec.eq_of_toNat_eq
            change b.toNat = (UInt8.ofNat 47).toNat
            rw [h47]; decide
          rw [hbe, hrel_slash fuel2 bs] at hr
          cases hr
        · rw [RK10_extracted_vfs_canon_p_rejects_empty_and_non_slash.2.2.2.1 fuel1 b bs h47] at hc
          cases hc
    | _ =>
      rw [RK10_extracted_vfs_canon_p_rejects_empty_and_non_slash.1 fuel1 _ (fun s h => by cases h)] at hc
      cases hc
  · intro fuel v hv
    cases v with
    | str s => exact absurd rfl (hv s)
    | _ => unfold os_vfs_rel_p; rfl
  · intro fuel
    unfold os_vfs_rel_p
    have h0 : aTruth (aFxGe (aLen (AVal.str [])) (AVal.int 1)) = false := by decide
    have hs : aTruth (aStrP (AVal.str [])) = true := rfl
    rw [hs, h0]; rfl
  · intro fuel
    exact hrel_slash fuel []
  · intro fuel s hgt hfx
    have hfl : aIsFix (Int.ofNat s.length) = true := by
      simp only [aIsFix, aFxHalf, Int.ofNat_eq_natCast, decide_eq_true_eq] at *; omega
    have hf1 : aIsFix 1 = true := by decide
    have hf1024 : aIsFix 1024 = true := by decide
    have hge1 : decide (Int.ofNat s.length >= 1) = true := by
      rw [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
    have hnotle : decide (Int.ofNat s.length <= 1024) = false := by
      rw [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
    have hstr : aTruth (aStrP (AVal.str s)) = true := rfl
    have h1 : aTruth (aFxGe (aLen (AVal.str s)) (AVal.int 1)) = true := by
      simp only [aLen, aFxGe, hfl, hf1, Bool.and_self, ite_true, hge1]; rfl
    have h2 : aTruth (aFxLe (aLen (AVal.str s)) (AVal.int 1024)) = false := by
      simp only [aLen, aFxLe, hfl, hf1024, Bool.and_self, ite_true, hnotle]; rfl
    unfold os_vfs_rel_p
    rw [hstr, h1, h2]; rfl

/-- RK12: Kernel-verified concrete witnesses proving `os_vfs_canon_p` accepts `"/a"`, `"/a/b"`,
    `"/..."` and rejects `"/."`, `"/.."`, `"/a/../b"`, `"/a//b"`, `"/a/"`, `"a/b"`, while
    `os_vfs_rel_p` accepts `"a/b"` and rejects `"."`, `".."`, `"/a"`. -/
theorem RK12_extracted_vfs_concrete_traversal_witnesses [AValModel] :
    (os_vfs_canon_p 16 (AVal.str ([47, 97] : List UInt8)) = aTrue) /\
    (os_vfs_canon_p 16 (AVal.str ([47, 97, 47, 98] : List UInt8)) = aTrue) /\
    (os_vfs_canon_p 16 (AVal.str ([47, 46, 46, 46] : List UInt8)) = aTrue) /\
    (os_vfs_canon_p 16 (AVal.str ([47, 46] : List UInt8)) = AVal.nil) /\
    (os_vfs_canon_p 16 (AVal.str ([47, 46, 46] : List UInt8)) = AVal.nil) /\
    (os_vfs_canon_p 16 (AVal.str ([47, 97, 47, 46, 46, 47, 98] : List UInt8)) = AVal.nil) /\
    (os_vfs_canon_p 16 (AVal.str ([47, 97, 47, 47, 98] : List UInt8)) = AVal.nil) /\
    (os_vfs_canon_p 16 (AVal.str ([47, 97, 47] : List UInt8)) = AVal.nil) /\
    (os_vfs_canon_p 16 (AVal.str ([97, 47, 98] : List UInt8)) = AVal.nil) /\
    (os_vfs_rel_p 16 (AVal.str ([97, 47, 98] : List UInt8)) = aTrue) /\
    (os_vfs_rel_p 16 (AVal.str ([46] : List UInt8)) = AVal.nil) /\
    (os_vfs_rel_p 16 (AVal.str ([46, 46] : List UInt8)) = AVal.nil) /\
    (os_vfs_rel_p 16 (AVal.str ([47, 97] : List UInt8)) = AVal.nil) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- RK13: Model bridge proving every integer accepted by extracted `os_rights_p` embeds
    losslessly into an 8-bit `AlienOS.Rights` word for `AlienOS.cap_pack`/`cap_rights`,
    and extracted `os_ctr_p` / `os_ctr_next` agree identically with `AlienOS.refSlotEpochNext`
    across the full valid counter domain `[0, 4503599627370495]`. -/
theorem RK13_extracted_rights_cap_pack_and_refslot_bridge [AValModel] :
    (∀ (m : Int) (oid : ObjId) (ep : Epoch) (active : Bool),
      os_rights_p (AVal.int m) = aTrue ->
      let rv : Rights := BitVec.ofNat 8 m.toNat
      cap_rights (cap_pack oid rv ep active) = rv /\ rv.toNat = m.toNat) /\
    (∀ n : Int, os_ctr_p (AVal.int n) = aTrue ->
      match AlienOS.refSlotEpochNext n.toNat with
      | some nxt =>
        (AlienNative.os_ctr_next (Int64.ofInt n)).toInt = Int.ofNat nxt /\
        os_ctr_next (AVal.int n) = AVal.int (Int.ofNat nxt)
      | none =>
        (AlienNative.os_ctr_next (Int64.ofInt n)).toInt = -1 /\
        os_ctr_next (AVal.int n) = AVal.int (-1)) := by
  refine ⟨?_, ?_⟩
  · intro m oid ep active hok
    have hbounds : 0 <= m /\ m <= 255 := ((RK3_extracted_rights_p_exact.1 m).1).mp hok
    refine ⟨rk_cap_rights_pack oid (BitVec.ofNat 8 m.toNat) ep active, ?_⟩
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · intro n hok
    have hbounds : 0 <= n /\ n <= 4503599627370495 := ((RK5_extracted_ctr_p_exact.1 n).1).mp hok
    by_cases hlt : n < 4503599627370495
    · have hm := RK6_extracted_ctr_next_strict_monotone n hbounds.1 hlt
      rw [hm.2.2.2.2]
      have hcast : Int.ofNat (n.toNat + 1) = n + 1 := by rw [Int.ofNat_eq_natCast]; omega
      exact ⟨by rw [hm.1, hcast], by rw [hm.2.2.1, hcast]⟩
    · have hge : 4503599627370495 <= n := by omega
      have hs := RK7_extracted_ctr_next_saturates_fail_closed n hge (by alien_bounds)
      rw [hs.2.2.2]
      exact ⟨hs.1, hs.2.1⟩

end OsRefKernelTypedProofs

#print axioms OsRefKernelTypedProofs.RK1_extracted_rights_match_model
#print axioms OsRefKernelTypedProofs.RK2_extracted_rights_bitwise_disjoint_and_cover
#print axioms OsRefKernelTypedProofs.RK3_extracted_rights_p_exact
#print axioms OsRefKernelTypedProofs.RK4_extracted_constants_exact
#print axioms OsRefKernelTypedProofs.RK5_extracted_ctr_p_exact
#print axioms OsRefKernelTypedProofs.RK6_extracted_ctr_next_strict_monotone
#print axioms OsRefKernelTypedProofs.RK7_extracted_ctr_next_saturates_fail_closed
#print axioms OsRefKernelTypedProofs.RK8_extracted_quota_p_exact
#print axioms OsRefKernelTypedProofs.RK9_extracted_seg_end_ok_p_rejects_empty_and_dot_traversal
#print axioms OsRefKernelTypedProofs.RK10_extracted_vfs_canon_p_rejects_empty_and_non_slash
#print axioms OsRefKernelTypedProofs.RK11_extracted_vfs_rel_p_disjoint_from_canon_p
#print axioms OsRefKernelTypedProofs.RK12_extracted_vfs_concrete_traversal_witnesses
#print axioms OsRefKernelTypedProofs.RK13_extracted_rights_cap_pack_and_refslot_bridge
