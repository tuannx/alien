-- @alien-proof: extracted
-- Lean 4.36.0 (Init-only, axiom-audited) typed-extraction proofs bridging
-- `bench/verify/os/os_spec_extract.aln` (`OsSpecTypedExtracted`, both `AlienNative`
-- and `AVal`) directly to `AlienOSModel`.
import Init
import AlienPrelude
import AlienTypedPrelude
import AlienSimp
import AlienOSModel
import OsSpecTypedExtracted

namespace OsSpecTypedProofs

open AlienPrelude AlienTypedPrelude AlienSimp OsSpecTypedExtracted

/-! ## Section 1: Encoding Bridges Between `AlienOSModel` and Extracted `AVal` / `Ptestate` -/

/-- Canonical `AVal` encoding of `AlienOS.PteEntry` matching `os_spec_extract.aln`'s `PteState`. -/
def pteEntryToAVal : AlienOS.PteEntry -> AVal
  | .unmapped => AVal.vec [AVal.err "__data_8:ptestate:pteunmapped"]
  | .moved => AVal.vec [AVal.err "__data_8:ptestate:ptemoved"]
  | .mapped w x =>
      AVal.vec [AVal.err "__data_8:ptestate:ptemapped",
                AVal.int (if w then 1 else 0),
                AVal.int (if x then 1 else 0)]

/-- Canonical typed `Ptestate` encoding of `AlienOS.PteEntry`. -/
def pteEntryToPtestate : AlienOS.PteEntry -> Ptestate
  | .unmapped => Ptestate.pteunmapped
  | .moved => Ptestate.ptemoved
  | .mapped w x => Ptestate.ptemapped (if w then 1 else 0) (if x then 1 else 0)

/-- Bijective integer error-code encoding of `AlienOS.PageAccessResult`. -/
def accessResultToCode : AlienOS.PageAccessResult -> Int
  | .ok => 0
  | .errMoved => 1
  | .errUnmapped => 2
  | .errPerm => 3
  | .errFaulted => 4

/-! ## Section 2: Private Arithmetic, BitVec, FrameBitmap & Ring Helpers -/

private theorem osp_i64 {n : Int} (h : alienInFix61 n) : (Int64.ofInt n).toInt = n :=
  alien_i64_ofInt_toInt (by alien_bounds) (by alien_bounds)

private theorem osp_truth_aBool (b : Bool) : aTruth (aBool b) = b := by
  cases b <;> rfl

private theorem osp_in61_small {n : Int} (h0 : 0 <= n) (h1 : n < 2147483648) : alienInFix61 n := by
  alien_bounds

private theorem osp_countRange_add (f : Nat -> Bool) (n : Nat) :
    AlienOS.countRange f n + AlienOS.countRange (fun i => !f i) n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [AlienOS.countRange]
    rcases Bool.eq_false_or_eq_true (f k) with hfk | hfk
    . simp only [hfk, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]; omega
    . simp only [hfk, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]; omega

private theorem osp_countRange_pos {f : Nat -> Bool} {n i : Nat} (hi : i < n) (hf : f i = true) :
    0 < AlienOS.countRange f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [AlienOS.countRange]
    by_cases heq : i = k
    . subst heq; rw [hf]; simp only [ite_true]; omega
    . have hlt : i < k := by omega
      have hpos := ih hlt
      split <;> omega

private theorem osp_findFreeAux_sound (f : Nat -> Bool) (idx rem fid : Nat)
    (h : AlienOS.findFreeAux f idx rem = some fid) :
    idx <= fid /\ fid < idx + rem /\ f fid = false := by
  induction rem generalizing idx with
  | zero => simp only [AlienOS.findFreeAux] at h; cases h
  | succ r ih =>
    simp only [AlienOS.findFreeAux] at h
    cases hfi : f idx with
    | false =>
      simp only [hfi, Bool.not_false, ite_true, Option.some.injEq] at h
      subst h
      exact And.intro (by omega) (And.intro (by omega) hfi)
    | true =>
      simp only [hfi, Bool.not_true, Bool.false_eq_true, ite_false] at h
      have hrec := ih (idx + 1) h
      exact And.intro (by omega) (And.intro (by omega) hrec.2.2)

private theorem osp_pow2_lt_fxHalf {p : Nat} (hp : p < 60) : 2 ^ p < 1152921504606846976 := by
  have hle : p <= 59 := by omega
  have hmono : 2 ^ p <= 2 ^ 59 := Nat.pow_le_pow_right (by omega) hle
  have h59 : 2 ^ 59 < 1152921504606846976 := by decide
  omega

private theorem osp_pte_writable_pack (pfn : AlienOS.Pfn) (p w u m nx : Bool) :
    AlienOS.pte_writable (AlienOS.pte_pack pfn p w u m nx) = w := by
  unfold AlienOS.pte_writable AlienOS.pte_pack
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    show decide (1 < 12) = true from rfl, Bool.not_true, Bool.and_false, Bool.false_and]
  cases p <;> cases w <;> cases u <;> cases m <;> cases nx <;> decide

private theorem osp_pte_nx_pack (pfn : AlienOS.Pfn) (p w u m nx : Bool) :
    AlienOS.pte_nx (AlienOS.pte_pack pfn p w u m nx) = nx := by
  have h51 : pfn.getLsbD 51 = false := by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le pfn.isLt (by decide))
  unfold AlienOS.pte_nx AlienOS.pte_pack
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    show (63 - 12 : Nat) = 51 from rfl, h51, Bool.and_false]
  cases p <;> cases w <;> cases u <;> cases m <;> cases nx <;> decide

private theorem osp_aI64Vec_set_ref [AValModel] (xs : List Int) (fid v : Int)
    (hfid0 : 0 <= fid) (hfid1 : fid < Int.ofNat xs.length) :
    aI64VecRef (aI64VecSet (AVal.i64vec xs) (AVal.int fid) (AVal.int v)) (AVal.int fid) = AVal.int v := by
  simp only [Int.ofNat_eq_natCast] at hfid1
  have hneg : Not (fid < 0) := by omega
  have hge : Not (fid >= Int.ofNat xs.length) := by simp only [Int.ofNat_eq_natCast]; omega
  have hlt : fid.toNat < xs.length := by omega
  simp only [aI64VecSet, aI64VecRef, hneg, hge, decide_false, Bool.or_false,
    Bool.false_eq_true, ite_false]
  have hlen : fid.toNat < (xs.set fid.toNat v).length := by rw [List.length_set]; exact hlt
  rw [List.getElem?_eq_getElem hlen, List.getElem_set_self hlen]

private theorem osp_aI64Vec_set_len [AValModel] (xs : List Int) (fid v : Int)
    (hfid0 : 0 <= fid) (hfid1 : fid < Int.ofNat xs.length) :
    aI64VecLen (aI64VecSet (AVal.i64vec xs) (AVal.int fid) (AVal.int v)) = AVal.int (Int.ofNat xs.length) := by
  simp only [Int.ofNat_eq_natCast] at hfid1
  have hneg : Not (fid < 0) := by omega
  have hge : Not (fid >= (xs.length : Int)) := by omega
  simp only [aI64VecSet, aI64VecLen, Int.ofNat_eq_natCast, hneg, hge, decide_false,
    Bool.or_false, Bool.false_eq_true, ite_false, List.length_set]

private theorem osp_aI64Arr_set_ref (bm : Array Int64) (fid : Int) (v : Int64)
    (hfid0 : 0 <= fid) (hfid1 : fid < Int.ofNat bm.size) :
    aI64ArrRefI (aI64ArrSetI bm fid v) fid = v := by
  have hfid1' : fid < (bm.size : Int) := by simpa only [Int.ofNat_eq_natCast] using hfid1
  have hneg : Not (fid < 0) := by omega
  have hlt : fid.toNat < bm.size := by omega
  have hsz : (bm.setIfInBounds fid.toNat v).size = bm.size := Array.size_setIfInBounds
  simp only [aI64ArrSetI, aI64ArrRefI, aArrSetI, aArrGetI, aNormIdx, hneg, ite_false,
    hfid0, hfid1, and_self, ite_true, hsz]
  have hlt' : fid.toNat < (bm.setIfInBounds fid.toNat v).size := by rw [hsz]; exact hlt
  simp only [Array.getD, hlt', dite_true]
  exact Array.getElem_setIfInBounds_self hlt'

private theorem osp_aI64Arr_set_size (bm : Array Int64) (fid : Int) (v : Int64) :
    (aI64ArrSetI bm fid v).size = bm.size := by
  simp only [aI64ArrSetI, aArrSetI]
  cases aNormIdx bm.size fid with
  | none => rfl
  | some k => exact Array.size_setIfInBounds

/-! ## Section 3: Public Refinement & Invariant Theorems (OSP1-OSP15) -/

/-- OSP1: `AlienNative.os_rights_clamp` and `os_rights_clamp` (AVal) clamp every 61-bit fixnum
    into `[0, 255]`, agree with each other, act as identity on `[0, 255]`, and are idempotent. -/
theorem OSP1_rights_clamp_bounds_and_idempotent [AValModel] (r : Int) (hr : alienInFix61 r) :
    let c : Int := if r < 0 then 0 else if r > 255 then 255 else r
    (AlienNative.os_rights_clamp (Int64.ofInt r)).toInt = c /\
    os_rights_clamp (AVal.int r) = AVal.int c /\
    (0 <= c /\ c <= 255) /\
    ((0 <= r /\ r <= 255) ->
      (AlienNative.os_rights_clamp (Int64.ofInt r)).toInt = r /\
      os_rights_clamp (AVal.int r) = AVal.int r) /\
    AlienNative.os_rights_clamp (AlienNative.os_rights_clamp (Int64.ofInt r)) =
      AlienNative.os_rights_clamp (Int64.ofInt r) /\
    os_rights_clamp (os_rights_clamp (AVal.int r)) = os_rights_clamp (AVal.int r) := by
  dsimp only
  let c : Int := if r < 0 then 0 else if r > 255 then 255 else r
  have hc_bnd : 0 <= c /\ c <= 255 := by
    dsimp only [c]; split <;> (try split) <;> omega
  have hc_fx : alienInFix61 c := by alien_bounds
  have hnat : AlienNative.os_rights_clamp (Int64.ofInt r) = Int64.ofInt c := by
    unfold AlienNative.os_rights_clamp
    rw [osp_i64 hr]
    dsimp only [c]
    by_cases h0 : r < 0
    . simp only [h0, decide_true, ite_true]
    . by_cases h1 : r > 255
      . simp only [h0, h1, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]
      . simp only [h0, h1, decide_false, Bool.false_eq_true, ite_false]
  have hnat_toInt : (AlienNative.os_rights_clamp (Int64.ofInt r)).toInt = c := by
    rw [hnat, osp_i64 hc_fx]
  have haval : os_rights_clamp (AVal.int r) = AVal.int c := by
    unfold os_rights_clamp
    rw [alien_in61_of_bounds hr]
    simp only [aGuard, ite_true, aLt, aGt, osp_truth_aBool]
    dsimp only [c]
    by_cases h0 : r < 0
    . simp only [h0, decide_true, ite_true, alien_ret61_of_bounds (n := 0) (by alien_bounds)]
    . by_cases h1 : r > 255
      . simp only [h0, h1, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true,
          alien_ret61_of_bounds (n := 255) (by alien_bounds)]
      . simp only [h0, h1, decide_false, Bool.false_eq_true, ite_false, alien_ret61_of_bounds hr]
  have hnat_idemp : AlienNative.os_rights_clamp (AlienNative.os_rights_clamp (Int64.ofInt r)) =
      AlienNative.os_rights_clamp (Int64.ofInt r) := by
    rw [hnat]
    unfold AlienNative.os_rights_clamp
    rw [osp_i64 hc_fx]
    have h0 : Not (c < 0) := by omega
    have h1 : Not (c > 255) := by omega
    simp only [h0, h1, decide_false, Bool.false_eq_true, ite_false]
  have haval_idemp : os_rights_clamp (os_rights_clamp (AVal.int r)) = os_rights_clamp (AVal.int r) := by
    rw [haval]
    unfold os_rights_clamp
    rw [alien_in61_of_bounds hc_fx]
    have h0 : Not (c < 0) := by omega
    have h1 : Not (c > 255) := by omega
    simp only [aGuard, ite_true, aLt, aGt, osp_truth_aBool, h0, h1, decide_false,
      Bool.false_eq_true, ite_false, alien_ret61_of_bounds hc_fx]
  refine And.intro hnat_toInt (And.intro haval (And.intro hc_bnd (And.intro ?_ (And.intro hnat_idemp haval_idemp))))
  intro hrg
  have hceq : c = r := by dsimp only [c]; split <;> (try split) <;> omega
  rw [hnat_toInt, haval, hceq]
  exact And.intro rfl rfl

/-- OSP2: For `0 <= parent, bound <= 255`, spec-mirror `os_rights_clamp_mask` (both
    `AlienNative` and `AVal`) computes the monotonic numeric upper-bound clamp
    `min parent bound` in `[0, min parent bound]` (distinct from `AlienOS.cap_derive`'s
    bitwise right-mask intersection; `OsRefKernelTypedProofs` extracts the 8 live
    `lib/os/sys.aln` right-bit masks and `os-rights-p` predicate, while `lib/os/ref.aln`
    capability derivation is not extracted here). -/
theorem OSP2_rights_clamp_mask_monotonic [AValModel]
    (parent bound : Int) (hp : 0 <= parent /\ parent <= 255) (hb : 0 <= bound /\ bound <= 255) :
    let m : Int := min parent bound
    (AlienNative.os_rights_clamp_mask (Int64.ofInt parent) (Int64.ofInt bound)).toInt = m /\
    os_rights_clamp_mask (AVal.int parent) (AVal.int bound) = AVal.int m /\
    (0 <= m /\ m <= parent /\ m <= bound) /\
    (forall b2 : Int, 0 <= b2 /\ b2 <= bound ->
      (AlienNative.os_rights_clamp_mask (Int64.ofInt parent) (Int64.ofInt b2)).toInt <= m) := by
  dsimp only
  have hpf : alienInFix61 parent := by alien_bounds
  have hbf : alienInFix61 bound := by alien_bounds
  have hnat : (AlienNative.os_rights_clamp_mask (Int64.ofInt parent) (Int64.ofInt bound)).toInt =
      min parent bound := by
    unfold AlienNative.os_rights_clamp_mask
    rw [osp_i64 hpf, osp_i64 hbf]
    by_cases hlt : parent < bound
    . simp only [hlt, decide_true, ite_true, osp_i64 hpf]; omega
    . simp only [hlt, decide_false, Bool.false_eq_true, ite_false, osp_i64 hbf]; omega
  have haval : os_rights_clamp_mask (AVal.int parent) (AVal.int bound) = AVal.int (min parent bound) := by
    unfold os_rights_clamp_mask
    rw [alien_in61_of_bounds hpf, alien_in61_of_bounds hbf]
    simp only [aGuard, ite_true, aLt, osp_truth_aBool]
    by_cases hlt : parent < bound
    . simp only [hlt, decide_true, ite_true, alien_ret61_of_bounds hpf]
      congr 1; omega
    . simp only [hlt, decide_false, Bool.false_eq_true, ite_false, alien_ret61_of_bounds hbf]
      congr 1; omega
  refine And.intro hnat (And.intro haval (And.intro (by omega) ?_))
  intro b2 hb2
  have hb2f : alienInFix61 b2 := by alien_bounds
  unfold AlienNative.os_rights_clamp_mask
  rw [osp_i64 hpf, osp_i64 hb2f]
  by_cases hlt : parent < b2
  . simp only [hlt, decide_true, ite_true, osp_i64 hpf]; omega
  . simp only [hlt, decide_false, Bool.false_eq_true, ite_false, osp_i64 hb2f]; omega

/-- OSP3: For `1 <= ep <= max_ep < 2^31`, `os_epoch_bump` (both `AlienNative` and `AVal`) strictly
    advances to `ep + 1` below `max_ep` and saturates fail-closed to `0` at `max_ep`, matching
    `AlienOS.cap_revoke_epoch`'s exact retirement boundary when `max_ep = AlienOS.maxEpoch.toNat`. -/
theorem OSP3_epoch_bump_refines_model_no_aba [AValModel]
    (ep max_ep : Int) (hep : 1 <= ep) (hle : ep <= max_ep) (hmax : max_ep < 2147483648) :
    let next : Int := if ep = max_ep then 0 else ep + 1
    (AlienNative.os_epoch_bump (Int64.ofInt ep) (Int64.ofInt max_ep)).toInt = next /\
    os_epoch_bump (AVal.int ep) (AVal.int max_ep) = AVal.int next /\
    (Ne next ep /\ (ep < max_ep -> next = ep + 1 /\ ep < next) /\ (ep = max_ep -> next = 0)) /\
    (forall (objs : AlienOS.ObjTable) (oid : AlienOS.ObjId),
      max_ep = Int.ofNat AlienOS.maxEpoch.toNat ->
      (objs oid).retired = false ->
      Int.ofNat (objs oid).obj_epoch.toNat = ep ->
      let r' := (AlienOS.cap_revoke_epoch objs oid) oid
      (if r'.retired then (0 : Int) else Int.ofNat r'.obj_epoch.toNat) = next /\
      (ep = max_ep -> AlienOS.obj_is_live (AlienOS.cap_revoke_epoch objs oid) oid = false)) := by
  dsimp only
  let next : Int := if ep = max_ep then 0 else ep + 1
  have hepf : alienInFix61 ep := osp_in61_small (by omega) (by omega)
  have hmaxf : alienInFix61 max_ep := osp_in61_small (by omega) hmax
  have hnat : (AlienNative.os_epoch_bump (Int64.ofInt ep) (Int64.ofInt max_ep)).toInt = next := by
    unfold AlienNative.os_epoch_bump
    rw [osp_i64 hepf, osp_i64 hmaxf]
    dsimp only [next]
    by_cases heq : ep = max_ep
    . simp only [heq, decide_true, ite_true, osp_i64 (n := 0) (by alien_bounds)]
    . simp only [heq, decide_false, Bool.false_eq_true, ite_false,
        osp_i64 (n := ep + 1) (by alien_bounds)]
  have haval : os_epoch_bump (AVal.int ep) (AVal.int max_ep) = AVal.int next := by
    unfold os_epoch_bump
    rw [alien_in61_of_bounds hepf, alien_in61_of_bounds hmaxf]
    simp only [aGuard, ite_true, aNumEq, aAdd, osp_truth_aBool]
    dsimp only [next]
    by_cases heq : ep = max_ep
    . simp only [heq, decide_true, ite_true, alien_ret61_of_bounds (n := 0) (by alien_bounds)]
    . simp only [heq, decide_false, Bool.false_eq_true, ite_false,
        alien_ret61_of_bounds (n := ep + 1) (by alien_bounds)]
  have hprops : Ne next ep /\ (ep < max_ep -> next = ep + 1 /\ ep < next) /\ (ep = max_ep -> next = 0) := by
    dsimp only [next]
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro h
      by_cases heq : ep = max_ep
      . simp only [heq, ite_true] at h; omega
      . simp only [heq, ite_false] at h; omega
    . intro hlt; have hne : Not (ep = max_ep) := by omega
      simp only [hne, ite_false]; exact And.intro trivial (by omega)
    . intro heq; simp only [heq, ite_true]
  refine And.intro hnat (And.intro haval (And.intro hprops ?_))
  intro objs oid hm hret hepoch
  have hmaxVal : AlienOS.maxEpoch.toNat = 2147483647 := by decide
  simp only [Int.ofNat_eq_natCast] at hm hepoch
  dsimp only [AlienOS.cap_revoke_epoch, AlienOS.obj_is_live]
  simp only [beq_self_eq_true, ite_true, hret, Bool.false_or]
  by_cases heq : ep = max_ep
  . have hbv : (objs oid).obj_epoch = AlienOS.maxEpoch := by
      apply BitVec.eq_of_toNat_eq
      rw [hmaxVal]
      omega
    simp only [hbv, beq_self_eq_true, ite_true, Bool.not_true, Bool.false_and, heq, and_self, imp_self]
  . have hne_bv : ((objs oid).obj_epoch == AlienOS.maxEpoch) = false := by
      apply beq_false_of_ne
      intro hbv
      have htn := congrArg BitVec.toNat hbv
      omega
    simp only [hne_bv, Bool.false_eq_true, ite_false, heq]
    have hadd : ((objs oid).obj_epoch + 1#31).toNat = (objs oid).obj_epoch.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#31).toNat = 1 from rfl]
      have hlt2 : (objs oid).obj_epoch.toNat + 1 < 2 ^ 31 := by omega
      exact Nat.mod_eq_of_lt hlt2
    rw [hadd]
    refine And.intro ?_ (fun h => False.elim h)
    simp only [Int.ofNat_eq_natCast]; omega

/-- OSP4: For all `1 <= old_ep <= max_ep < 2^31`, spec-mirror `os_epoch_invalidated_after_bump`
    always returns `0` (both `AlienNative` and `AVal`), and when `max_ep = AlienOS.maxEpoch.toNat`
    and an object starts at `old_ep`, `AlienOS.cap_revoke_epoch` transitions to the exact
    post-bump retired/epoch state matching `os_epoch_bump` and immediately invalidates any
    capability minted at `old_ep`. -/
theorem OSP4_epoch_invalidated_after_bump [AValModel]
    (old_ep max_ep : Int) (h1 : 1 <= old_ep) (h2 : old_ep <= max_ep) (h3 : max_ep < 2147483648) :
    (AlienNative.os_epoch_invalidated_after_bump (Int64.ofInt old_ep) (Int64.ofInt max_ep)).toInt = 0 /\
    os_epoch_invalidated_after_bump (AVal.int old_ep) (AVal.int max_ep) = AVal.int 0 /\
    (max_ep = Int.ofNat AlienOS.maxEpoch.toNat ->
      forall (objs : AlienOS.ObjTable) (w : AlienOS.CapWord) (req : AlienOS.Rights),
        let oid := AlienOS.cap_obj_id w
        let objs' := AlienOS.cap_revoke_epoch objs oid
        (objs oid).retired = false ->
        Int.ofNat (objs oid).obj_epoch.toNat = old_ep ->
        AlienOS.cap_epoch w = (objs oid).obj_epoch ->
        AlienOS.cap_check objs' w req = false /\
        (if (objs oid).obj_epoch == AlienOS.maxEpoch then
          (objs' oid).retired = true /\
          (AlienNative.os_epoch_bump (Int64.ofInt old_ep) (Int64.ofInt max_ep)).toInt = 0
        else
          (objs' oid).retired = false /\
          Int.ofNat (objs' oid).obj_epoch.toNat =
            (AlienNative.os_epoch_bump (Int64.ofInt old_ep) (Int64.ofInt max_ep)).toInt)) := by
  have h3p := OSP3_epoch_bump_refines_model_no_aba old_ep max_ep h1 h2 h3
  have holdf : alienInFix61 old_ep := osp_in61_small (by omega) (by omega)
  have hmaxf : alienInFix61 max_ep := osp_in61_small (by omega) h3
  have hnat : (AlienNative.os_epoch_invalidated_after_bump (Int64.ofInt old_ep) (Int64.ofInt max_ep)).toInt = 0 := by
    unfold AlienNative.os_epoch_invalidated_after_bump
    dsimp only
    rw [h3p.1, osp_i64 holdf]
    have hne : Not (old_ep = (if old_ep = max_ep then 0 else old_ep + 1)) := fun h => h3p.2.2.1.1 h.symm
    simp only [hne, decide_false, Bool.and_false, Bool.false_eq_true, ite_false,
      osp_i64 (n := 0) (by alien_bounds)]
  have haval : os_epoch_invalidated_after_bump (AVal.int old_ep) (AVal.int max_ep) = AVal.int 0 := by
    unfold os_epoch_invalidated_after_bump
    rw [alien_in61_of_bounds holdf, alien_in61_of_bounds hmaxf]
    simp only [aGuard, ite_true]
    rw [h3p.2.1]
    simp only [aGt, aNumEq, osp_truth_aBool]
    have hne : Not (old_ep = (if old_ep = max_ep then 0 else old_ep + 1)) := fun h => h3p.2.2.1.1 h.symm
    by_cases hgt : (if old_ep = max_ep then 0 else old_ep + 1) > 0
    . simp only [hgt, decide_true, ite_true, hne, decide_false, osp_truth_aBool,
        Bool.false_eq_true, ite_false, alien_ret61_of_bounds (n := 0) (by alien_bounds)]
    . simp only [hgt, decide_false, Bool.false_eq_true, ite_false, aTruth,
        alien_ret61_of_bounds (n := 0) (by alien_bounds)]
  refine And.intro hnat (And.intro haval ?_)
  intro hmax_eq objs w req
  dsimp only
  intro hret hepoch hcap
  have hcheck : AlienOS.cap_check (AlienOS.cap_revoke_epoch objs (AlienOS.cap_obj_id w)) w req = false := by
    unfold AlienOS.cap_check AlienOS.cap_revoke_epoch
    dsimp only
    simp only [beq_self_eq_true, ite_true]
    rw [hret]
    simp only [Bool.false_or]
    cases hsat : ((objs (AlienOS.cap_obj_id w)).obj_epoch == AlienOS.maxEpoch) with
    | true => simp only [ite_true, Bool.not_true, Bool.and_false, Bool.false_and]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hne : (AlienOS.cap_epoch w == (objs (AlienOS.cap_obj_id w)).obj_epoch + 1#31) = false := by
        apply beq_false_of_ne
        rw [hcap]
        intro hadd
        have hmaxVal : AlienOS.maxEpoch.toNat = 2147483647 := by decide
        have hneMax : Ne (objs (AlienOS.cap_obj_id w)).obj_epoch AlienOS.maxEpoch := by
          intro heq; rw [heq, beq_self_eq_true] at hsat; cases hsat
        have hlt : (objs (AlienOS.cap_obj_id w)).obj_epoch.toNat < 2147483647 := by
          have hlt2 := (objs (AlienOS.cap_obj_id w)).obj_epoch.isLt
          exact Classical.byContradiction fun hge =>
            hneMax (BitVec.eq_of_toNat_eq (by rw [hmaxVal]; omega))
        have htn := congrArg BitVec.toNat hadd
        rw [BitVec.toNat_add, show (1#31).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)] at htn
        omega
      simp only [hne, Bool.and_false, Bool.false_and]
  refine And.intro hcheck ?_
  unfold AlienOS.cap_revoke_epoch
  dsimp only
  simp only [beq_self_eq_true, ite_true]
  cases hsat : ((objs (AlienOS.cap_obj_id w)).obj_epoch == AlienOS.maxEpoch) with
  | true =>
    have heqM : (objs (AlienOS.cap_obj_id w)).obj_epoch = AlienOS.maxEpoch := eq_of_beq hsat
    have hsat_eq : old_ep = max_ep := by rw [<- hepoch, heqM, hmax_eq]
    simp only [Bool.or_true, ite_true]
    rw [h3p.1, hsat_eq]
    simp only [ite_true]
    exact And.intro trivial trivial
  | false =>
    simp only [Bool.or_false, hret, Bool.false_eq_true, ite_false]
    have hneM : Ne (objs (AlienOS.cap_obj_id w)).obj_epoch AlienOS.maxEpoch := by
      intro heq; rw [heq, beq_self_eq_true] at hsat; cases hsat
    have hne_int : Not (old_ep = max_ep) := by
      intro heq
      apply hneM
      apply BitVec.eq_of_toNat_eq
      rw [<- hepoch, hmax_eq] at heq
      exact Int.ofNat.inj heq
    have hmaxVal : AlienOS.maxEpoch.toNat = 2147483647 := by decide
    have hlt : (objs (AlienOS.cap_obj_id w)).obj_epoch.toNat < 2147483647 := by
      have hlt2 := (objs (AlienOS.cap_obj_id w)).obj_epoch.isLt
      exact Classical.byContradiction fun hge =>
        hneM (BitVec.eq_of_toNat_eq (by rw [hmaxVal]; omega))
    have hadd_nat : ((objs (AlienOS.cap_obj_id w)).obj_epoch + 1#31).toNat =
        (objs (AlienOS.cap_obj_id w)).obj_epoch.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#31).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [h3p.1, hadd_nat]
    simp only [hne_int, ite_false]
    refine And.intro trivial ?_
    rw [<- hepoch]
    simp only [Int.ofNat_eq_natCast]
    omega

/-- OSP5: Extracted `os_cap_epoch_match` returns `1` iff
    `active = 1 /\ retired = 0 /\ obj_ep > 0 /\ cap_ep = obj_ep` (and `0` otherwise),
    exactly refining the active/retired/epoch-nonzero/epoch-equality guard of `AlienOS.cap_check`. -/
theorem OSP5_cap_epoch_match_refines_model [AValModel]
    (active cap_ep obj_ep retired : Int)
    (ha : alienInFix61 active) (hc : alienInFix61 cap_ep)
    (ho : alienInFix61 obj_ep) (hr : alienInFix61 retired) :
    let ok : Bool :=
      decide (active = 1) && decide (retired = 0) && decide (obj_ep > 0) && decide (cap_ep = obj_ep)
    (AlienNative.os_cap_epoch_match (Int64.ofInt active) (Int64.ofInt cap_ep)
      (Int64.ofInt obj_ep) (Int64.ofInt retired)).toInt = (if ok then 1 else 0) /\
    os_cap_epoch_match (AVal.int active) (AVal.int cap_ep) (AVal.int obj_ep) (AVal.int retired) =
      AVal.int (if ok then 1 else 0) /\
    (forall (objs : AlienOS.ObjTable) (w : AlienOS.CapWord) (req : AlienOS.Rights),
      AlienOS.cap_check objs w req = true <->
        (os_cap_epoch_match
            (AVal.int (if AlienOS.cap_active w then 1 else 0))
            (AVal.int (Int.ofNat (AlienOS.cap_epoch w).toNat))
            (AVal.int (Int.ofNat (objs (AlienOS.cap_obj_id w)).obj_epoch.toNat))
            (AVal.int (if (objs (AlienOS.cap_obj_id w)).retired then 1 else 0)) = AVal.int 1 /\
          (AlienOS.cap_rights w &&& req) = req)) := by
  dsimp only
  have hnat : (AlienNative.os_cap_epoch_match (Int64.ofInt active) (Int64.ofInt cap_ep)
      (Int64.ofInt obj_ep) (Int64.ofInt retired)).toInt =
      if (decide (active = 1) && decide (retired = 0) && decide (obj_ep > 0) && decide (cap_ep = obj_ep))
      then 1 else 0 := by
    unfold AlienNative.os_cap_epoch_match
    rw [osp_i64 ha, osp_i64 hc, osp_i64 ho, osp_i64 hr]
    simp only [Bool.and_assoc]
    split <;> exact osp_i64 (by alien_bounds)
  have haval_fn : forall (a c o r : Int), alienInFix61 a -> alienInFix61 c -> alienInFix61 o -> alienInFix61 r ->
      os_cap_epoch_match (AVal.int a) (AVal.int c) (AVal.int o) (AVal.int r) =
        AVal.int (if (decide (a = 1) && decide (r = 0) && decide (o > 0) && decide (c = o)) then 1 else 0) := by
    intro a c o r ha' hc' ho' hr'
    unfold os_cap_epoch_match
    rw [alien_in61_of_bounds ha', alien_in61_of_bounds hc',
        alien_in61_of_bounds ho', alien_in61_of_bounds hr']
    simp only [aGuard, ite_true, aNumEq, aGt, osp_truth_aBool]
    by_cases h1 : a = 1
    . by_cases h2 : r = 0
      . by_cases h3 : o > 0
        . by_cases h4 : c = o
          . simp only [h1, h2, h3, h4, decide_true, ite_true, osp_truth_aBool, Bool.and_self,
              alien_ret61_of_bounds (n := 1) (by alien_bounds)]
          . simp only [h1, h2, h3, h4, decide_true, decide_false, ite_true, osp_truth_aBool,
              Bool.and_false, Bool.false_eq_true, ite_false,
              alien_ret61_of_bounds (n := 0) (by alien_bounds)]
        . simp only [h1, h2, h3, decide_true, decide_false, ite_true, Bool.false_eq_true,
            ite_false, aTruth, Bool.and_false, Bool.false_and,
            alien_ret61_of_bounds (n := 0) (by alien_bounds)]
      . simp only [h1, h2, decide_true, decide_false, ite_true, Bool.false_eq_true,
          ite_false, aTruth, Bool.and_false, Bool.false_and,
          alien_ret61_of_bounds (n := 0) (by alien_bounds)]
    . simp only [h1, decide_false, Bool.false_eq_true, ite_false, aTruth, Bool.false_and,
        alien_ret61_of_bounds (n := 0) (by alien_bounds)]
  refine And.intro hnat (And.intro (haval_fn active cap_ep obj_ep retired ha hc ho hr) ?_)
  intro objs w req
  have hce_lt : (AlienOS.cap_epoch w).toNat < 2147483648 := (AlienOS.cap_epoch w).isLt
  have hoe_lt : (objs (AlienOS.cap_obj_id w)).obj_epoch.toNat < 2147483648 :=
    (objs (AlienOS.cap_obj_id w)).obj_epoch.isLt
  rw [haval_fn _ _ _ _
        (by cases AlienOS.cap_active w <;> alien_bounds)
        (by alien_bounds)
        (by alien_bounds)
        (by cases (objs (AlienOS.cap_obj_id w)).retired <;> alien_bounds)]
  unfold AlienOS.cap_check
  dsimp only
  have hnz : ((objs (AlienOS.cap_obj_id w)).obj_epoch != 0#31) = true <->
      Int.ofNat (objs (AlienOS.cap_obj_id w)).obj_epoch.toNat > 0 := by
    simp only [bne_iff_ne, ne_eq, Int.ofNat_eq_natCast]
    constructor
    . intro hne
      exact Classical.byContradiction fun hle =>
        hne (BitVec.eq_of_toNat_eq (by rw [show (0#31).toNat = 0 from rfl]; omega))
    . intro hpos heq
      have htn := congrArg BitVec.toNat heq
      rw [show (0#31).toNat = 0 from rfl] at htn
      omega
  have heq_ep : (AlienOS.cap_epoch w == (objs (AlienOS.cap_obj_id w)).obj_epoch) = true <->
      Int.ofNat (AlienOS.cap_epoch w).toNat = Int.ofNat (objs (AlienOS.cap_obj_id w)).obj_epoch.toNat := by
    simp only [beq_iff_eq, Int.ofNat_eq_natCast]
    constructor
    . intro h; rw [h]
    . intro h; exact BitVec.eq_of_toNat_eq (by omega)
  have hite1 : forall (b : Bool), (AVal.int (if b then 1 else 0) = AVal.int 1) <-> b = true := by
    intro b; cases b <;> simp
  rw [hite1]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, hnz, heq_ep]
  cases AlienOS.cap_active w <;> cases (objs (AlienOS.cap_obj_id w)).retired <;> simp [and_assoc]

/-- OSP6: Extracted `os_frame_alloc_free_cnt` and `os_frame_free_free_cnt` preserve
    `alloc + free = total` in `[0, total]`, are exact inverses of each other (both `AlienNative`
    and `AVal`), and match `FrameBitmapInv` conservation across `AlienOS.frame_alloc` and
    `AlienOS.frame_free`. -/
theorem OSP6_frame_alloc_free_conservation [AValModel]
    (total alloc free : Int)
    (htot1 : 1 <= total) (htotfx : alienInFix61 total)
    (halloc : 0 <= alloc) (hfree : 0 <= free) (hsum : alloc + free = total) :
    (free > 0 ->
      (AlienNative.os_frame_alloc_free_cnt (Int64.ofInt total) (Int64.ofInt alloc) (Int64.ofInt free)).toInt =
        free - 1 /\
      os_frame_alloc_free_cnt (AVal.int total) (AVal.int alloc) (AVal.int free) = AVal.int (free - 1) /\
      (0 <= free - 1 /\ free - 1 <= total /\ (alloc + 1) + (free - 1) = total) /\
      os_frame_free_free_cnt (AVal.int total) (AVal.int (alloc + 1))
        (os_frame_alloc_free_cnt (AVal.int total) (AVal.int alloc) (AVal.int free)) = AVal.int free /\
      AlienNative.os_frame_free_free_cnt (Int64.ofInt total) (Int64.ofInt (alloc + 1))
        (AlienNative.os_frame_alloc_free_cnt (Int64.ofInt total) (Int64.ofInt alloc) (Int64.ofInt free)) =
        Int64.ofInt free) /\
    (alloc > 0 ->
      (AlienNative.os_frame_free_free_cnt (Int64.ofInt total) (Int64.ofInt alloc) (Int64.ofInt free)).toInt =
        free + 1 /\
      os_frame_free_free_cnt (AVal.int total) (AVal.int alloc) (AVal.int free) = AVal.int (free + 1) /\
      (0 <= free + 1 /\ free + 1 <= total /\ (alloc - 1) + (free + 1) = total) /\
      os_frame_alloc_free_cnt (AVal.int total) (AVal.int (alloc - 1))
        (os_frame_free_free_cnt (AVal.int total) (AVal.int alloc) (AVal.int free)) = AVal.int free /\
      AlienNative.os_frame_alloc_free_cnt (Int64.ofInt total) (Int64.ofInt (alloc - 1))
        (AlienNative.os_frame_free_free_cnt (Int64.ofInt total) (Int64.ofInt alloc) (Int64.ofInt free)) =
        Int64.ofInt free) /\
    (forall (bm : AlienOS.FrameBitmap), AlienOS.FrameBitmapInv bm -> Int.ofNat bm.total_frames < aFxHalf ->
      AlienOS.allocated_count bm + bm.free_cnt = bm.total_frames /\
      (forall (fid : AlienOS.FrameId) (bm' : AlienOS.FrameBitmap),
        AlienOS.frame_alloc bm = some (fid, bm') ->
        os_frame_alloc_free_cnt (AVal.int (Int.ofNat bm.total_frames))
          (AVal.int (Int.ofNat (AlienOS.allocated_count bm))) (AVal.int (Int.ofNat bm.free_cnt)) =
          AVal.int (Int.ofNat bm'.free_cnt)) /\
      (forall (fid : AlienOS.FrameId) (bm' : AlienOS.FrameBitmap),
        AlienOS.frame_free bm fid = some bm' ->
        os_frame_free_free_cnt (AVal.int (Int.ofNat bm.total_frames))
          (AVal.int (Int.ofNat (AlienOS.allocated_count bm))) (AVal.int (Int.ofNat bm.free_cnt)) =
          AVal.int (Int.ofNat bm'.free_cnt))) := by
  have hallocf : alienInFix61 alloc := by alien_bounds
  have hfreef : alienInFix61 free := by alien_bounds
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro hfpos
    have hfm1f : alienInFix61 (free - 1) := by alien_bounds
    have hap1f : alienInFix61 (alloc + 1) := by alien_bounds
    have hnat : (AlienNative.os_frame_alloc_free_cnt (Int64.ofInt total) (Int64.ofInt alloc) (Int64.ofInt free)).toInt =
        free - 1 := by
      unfold AlienNative.os_frame_alloc_free_cnt
      rw [osp_i64 hfreef, osp_i64 hfm1f]
    have haval : os_frame_alloc_free_cnt (AVal.int total) (AVal.int alloc) (AVal.int free) = AVal.int (free - 1) := by
      unfold os_frame_alloc_free_cnt
      rw [alien_in61_of_bounds htotfx, alien_in61_of_bounds hallocf, alien_in61_of_bounds hfreef]
      simp only [aGuard, ite_true, aSub, alien_ret61_of_bounds hfm1f]
    have hinv_a : os_frame_free_free_cnt (AVal.int total) (AVal.int (alloc + 1))
        (os_frame_alloc_free_cnt (AVal.int total) (AVal.int alloc) (AVal.int free)) = AVal.int free := by
      rw [haval]
      unfold os_frame_free_free_cnt
      rw [alien_in61_of_bounds htotfx, alien_in61_of_bounds hap1f, alien_in61_of_bounds hfm1f]
      simp only [aGuard, ite_true, aAdd, show (free - 1) + 1 = free by omega, alien_ret61_of_bounds hfreef]
    have hinv_n : AlienNative.os_frame_free_free_cnt (Int64.ofInt total) (Int64.ofInt (alloc + 1))
        (AlienNative.os_frame_alloc_free_cnt (Int64.ofInt total) (Int64.ofInt alloc) (Int64.ofInt free)) =
        Int64.ofInt free := by
      unfold AlienNative.os_frame_free_free_cnt
      rw [hnat, show (free - 1) + 1 = free by omega]
    exact And.intro hnat (And.intro haval (And.intro (by omega) (And.intro hinv_a hinv_n)))
  . intro hapos
    have hfp1f : alienInFix61 (free + 1) := by alien_bounds
    have ham1f : alienInFix61 (alloc - 1) := by alien_bounds
    have hnat : (AlienNative.os_frame_free_free_cnt (Int64.ofInt total) (Int64.ofInt alloc) (Int64.ofInt free)).toInt =
        free + 1 := by
      unfold AlienNative.os_frame_free_free_cnt
      rw [osp_i64 hfreef, osp_i64 hfp1f]
    have haval : os_frame_free_free_cnt (AVal.int total) (AVal.int alloc) (AVal.int free) = AVal.int (free + 1) := by
      unfold os_frame_free_free_cnt
      rw [alien_in61_of_bounds htotfx, alien_in61_of_bounds hallocf, alien_in61_of_bounds hfreef]
      simp only [aGuard, ite_true, aAdd, alien_ret61_of_bounds hfp1f]
    have hinv_a : os_frame_alloc_free_cnt (AVal.int total) (AVal.int (alloc - 1))
        (os_frame_free_free_cnt (AVal.int total) (AVal.int alloc) (AVal.int free)) = AVal.int free := by
      rw [haval]
      unfold os_frame_alloc_free_cnt
      rw [alien_in61_of_bounds htotfx, alien_in61_of_bounds ham1f, alien_in61_of_bounds hfp1f]
      simp only [aGuard, ite_true, aSub, show (free + 1) - 1 = free by omega, alien_ret61_of_bounds hfreef]
    have hinv_n : AlienNative.os_frame_alloc_free_cnt (Int64.ofInt total) (Int64.ofInt (alloc - 1))
        (AlienNative.os_frame_free_free_cnt (Int64.ofInt total) (Int64.ofInt alloc) (Int64.ofInt free)) =
        Int64.ofInt free := by
      unfold AlienNative.os_frame_alloc_free_cnt
      rw [hnat, show (free + 1) - 1 = free by omega]
    exact And.intro hnat (And.intro haval (And.intro (by omega) (And.intro hinv_a hinv_n)))
  . intro bm hinv hlt
    have hcons : AlienOS.allocated_count bm + bm.free_cnt = bm.total_frames := by
      rw [hinv.2]
      exact osp_countRange_add bm.bits bm.total_frames
    have hbm_tot : alienInFix61 (Int.ofNat bm.total_frames) := by alien_bounds
    have hbm_alc : alienInFix61 (Int.ofNat (AlienOS.allocated_count bm)) := by alien_bounds
    have hbm_fre : alienInFix61 (Int.ofNat bm.free_cnt) := by alien_bounds
    refine And.intro hcons (And.intro ?_ ?_)
    . intro fid bm' hfa
      unfold AlienOS.frame_alloc AlienOS.find_free at hfa
      cases hff : AlienOS.findFreeAux bm.bits 0 bm.total_frames with
      | none => rw [hff] at hfa; cases hfa
      | some f0 =>
        rw [hff] at hfa
        simp only [Option.some.injEq, Prod.mk.injEq] at hfa
        have hsnd := osp_findFreeAux_sound bm.bits 0 bm.total_frames f0 hff
        have hfc_pos : 0 < bm.free_cnt := by
          rw [hinv.2]
          exact osp_countRange_pos (f := fun i => !bm.bits i) (i := f0) (by omega)
            (by rw [hsnd.2.2]; rfl)
        rw [<- hfa.2]
        unfold os_frame_alloc_free_cnt
        rw [alien_in61_of_bounds hbm_tot, alien_in61_of_bounds hbm_alc, alien_in61_of_bounds hbm_fre]
        simp only [aGuard, ite_true, aSub]
        have hsub : Int.ofNat bm.free_cnt - 1 = Int.ofNat (bm.free_cnt - 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hsub, alien_ret61_of_bounds (by alien_bounds)]
    . intro fid bm' hff
      unfold AlienOS.frame_free AlienOS.frame_is_allocated at hff
      cases hok : (decide (fid < bm.total_frames) && bm.bits fid) with
      | true =>
        simp only [hok, ite_true, Option.some.injEq] at hff
        rw [<- hff]
        have hfp : fid < bm.total_frames /\ bm.bits fid = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok
        have _halc_pos : 0 < AlienOS.allocated_count bm := osp_countRange_pos hfp.1 hfp.2
        unfold os_frame_free_free_cnt
        rw [alien_in61_of_bounds hbm_tot, alien_in61_of_bounds hbm_alc, alien_in61_of_bounds hbm_fre]
        simp only [aGuard, ite_true, aAdd]
        have hadd : Int.ofNat bm.free_cnt + 1 = Int.ofNat (bm.free_cnt + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hadd, alien_ret61_of_bounds (by alien_bounds)]
      | false =>
        simp only [hok, Bool.false_eq_true, ite_false] at hff; cases hff

/-- OSP7: Extracted `os_ring_used`, `os_ring_push_tail`, and `os_ring_pop_head` preserve
    `0 <= tail - head <= cap`, adjust occupancy by exact `+1`/`-1`, and refine `SpscRing`
    occupancy across `AlienOS.ipc_push` and `AlienOS.ipc_pop`. -/
theorem OSP7_ring_used_push_pop_bounds [AValModel]
    (head tail cap : Int)
    (hh : 0 <= head) (hle : head <= tail) (hcap : 0 < cap) (hcapfx : cap < aFxHalf)
    (hused : tail - head <= cap) (htail : tail < 1000000000) :
    (AlienNative.os_ring_used (Int64.ofInt head) (Int64.ofInt tail) (Int64.ofInt cap)).toInt = tail - head /\
    os_ring_used (AVal.int head) (AVal.int tail) (AVal.int cap) = AVal.int (tail - head) /\
    (0 <= tail - head /\ tail - head <= cap) /\
    (tail - head < cap ->
      let tail' := (AlienNative.os_ring_push_tail (Int64.ofInt head) (Int64.ofInt tail) (Int64.ofInt cap)).toInt
      tail' = tail + 1 /\
      os_ring_push_tail (AVal.int head) (AVal.int tail) (AVal.int cap) = AVal.int (tail + 1) /\
      (0 <= tail' - head /\ tail' - head <= cap) /\
      os_ring_used (AVal.int head)
        (os_ring_push_tail (AVal.int head) (AVal.int tail) (AVal.int cap)) (AVal.int cap) =
        AVal.int ((tail - head) + 1)) /\
    (head < tail ->
      let head' := (AlienNative.os_ring_pop_head (Int64.ofInt head) (Int64.ofInt tail) (Int64.ofInt cap)).toInt
      head' = head + 1 /\
      os_ring_pop_head (AVal.int head) (AVal.int tail) (AVal.int cap) = AVal.int (head + 1) /\
      (0 <= tail - head' /\ tail - head' <= cap) /\
      os_ring_used (os_ring_pop_head (AVal.int head) (AVal.int tail) (AVal.int cap))
        (AVal.int tail) (AVal.int cap) =
        AVal.int ((tail - head) - 1)) /\
    (forall (r : AlienOS.SpscRing AlienOS.IpcDesc),
      r.pow < 60 -> r.head <= r.tail -> r.tail - r.head <= r.capacity -> r.tail < 1000000000 ->
      os_ring_used (AVal.int (Int.ofNat r.head)) (AVal.int (Int.ofNat r.tail))
        (AVal.int (Int.ofNat r.capacity)) = AVal.int (Int.ofNat r.used) /\
      (forall (item : AlienOS.IpcDesc) (r' : AlienOS.SpscRing AlienOS.IpcDesc),
        AlienOS.ipc_push r item = some r' ->
        os_ring_push_tail (AVal.int (Int.ofNat r.head)) (AVal.int (Int.ofNat r.tail))
          (AVal.int (Int.ofNat r.capacity)) = AVal.int (Int.ofNat r'.tail) /\
        r'.used = r.used + 1) /\
      (forall (item : AlienOS.IpcDesc) (r' : AlienOS.SpscRing AlienOS.IpcDesc),
        AlienOS.ipc_pop r = some (item, r') ->
        os_ring_pop_head (AVal.int (Int.ofNat r.head)) (AVal.int (Int.ofNat r.tail))
          (AVal.int (Int.ofNat r.capacity)) = AVal.int (Int.ofNat r'.head) /\
        r'.used + 1 = r.used)) := by
  have hhf : alienInFix61 head := by alien_bounds
  have htf : alienInFix61 tail := by alien_bounds
  have hcf : alienInFix61 cap := by alien_bounds
  have huf : alienInFix61 (tail - head) := by alien_bounds
  have hnat_used : (AlienNative.os_ring_used (Int64.ofInt head) (Int64.ofInt tail) (Int64.ofInt cap)).toInt =
      tail - head := by
    unfold AlienNative.os_ring_used
    rw [osp_i64 htf, osp_i64 hhf, osp_i64 huf]
  have haval_used : os_ring_used (AVal.int head) (AVal.int tail) (AVal.int cap) = AVal.int (tail - head) := by
    unfold os_ring_used
    rw [alien_in61_of_bounds hhf, alien_in61_of_bounds htf, alien_in61_of_bounds hcf]
    simp only [aGuard, ite_true, aSub, alien_ret61_of_bounds huf]
  refine And.intro hnat_used (And.intro haval_used (And.intro (by omega) (And.intro ?_ (And.intro ?_ ?_))))
  . intro hlt
    have ht1f : alienInFix61 (tail + 1) := by alien_bounds
    have hu1f : alienInFix61 (tail + 1 - head) := by alien_bounds
    have hnat_p : (AlienNative.os_ring_push_tail (Int64.ofInt head) (Int64.ofInt tail) (Int64.ofInt cap)).toInt =
        tail + 1 := by
      unfold AlienNative.os_ring_push_tail
      rw [osp_i64 htf, osp_i64 ht1f]
    have haval_p : os_ring_push_tail (AVal.int head) (AVal.int tail) (AVal.int cap) = AVal.int (tail + 1) := by
      unfold os_ring_push_tail
      rw [alien_in61_of_bounds hhf, alien_in61_of_bounds htf, alien_in61_of_bounds hcf]
      simp only [aGuard, ite_true, aAdd, alien_ret61_of_bounds ht1f]
    dsimp only
    rw [hnat_p, haval_p]
    refine And.intro rfl (And.intro rfl (And.intro (by omega) ?_))
    unfold os_ring_used
    rw [alien_in61_of_bounds hhf, alien_in61_of_bounds ht1f, alien_in61_of_bounds hcf]
    simp only [aGuard, ite_true, aSub, alien_ret61_of_bounds hu1f]
    congr 1; omega
  . intro hlt
    have hh1f : alienInFix61 (head + 1) := by alien_bounds
    have hu1f : alienInFix61 (tail - (head + 1)) := by alien_bounds
    have hnat_pop : (AlienNative.os_ring_pop_head (Int64.ofInt head) (Int64.ofInt tail) (Int64.ofInt cap)).toInt =
        head + 1 := by
      unfold AlienNative.os_ring_pop_head
      rw [osp_i64 hhf, osp_i64 hh1f]
    have haval_pop : os_ring_pop_head (AVal.int head) (AVal.int tail) (AVal.int cap) = AVal.int (head + 1) := by
      unfold os_ring_pop_head
      rw [alien_in61_of_bounds hhf, alien_in61_of_bounds htf, alien_in61_of_bounds hcf]
      simp only [aGuard, ite_true, aAdd, alien_ret61_of_bounds hh1f]
    dsimp only
    rw [hnat_pop, haval_pop]
    refine And.intro rfl (And.intro rfl (And.intro (by omega) ?_))
    unfold os_ring_used
    rw [alien_in61_of_bounds hh1f, alien_in61_of_bounds htf, alien_in61_of_bounds hcf]
    simp only [aGuard, ite_true, aSub, alien_ret61_of_bounds hu1f]
    congr 1; omega
  . intro r hpow hrh hru hrt
    have hcap_lt : r.capacity < 1152921504606846976 := osp_pow2_lt_fxHalf hpow
    have hrhf : alienInFix61 (Int.ofNat r.head) := by alien_bounds
    have hrtf : alienInFix61 (Int.ofNat r.tail) := by alien_bounds
    have hrcf : alienInFix61 (Int.ofNat r.capacity) := by alien_bounds
    have hruf : alienInFix61 (Int.ofNat r.used) := by unfold AlienOS.SpscRing.used; alien_bounds
    refine And.intro ?_ (And.intro ?_ ?_)
    . unfold os_ring_used AlienOS.SpscRing.used
      rw [alien_in61_of_bounds hrhf, alien_in61_of_bounds hrtf, alien_in61_of_bounds hrcf]
      simp only [aGuard, ite_true, aSub]
      have hsub : Int.ofNat r.tail - Int.ofNat r.head = Int.ofNat (r.tail - r.head) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hsub, alien_ret61_of_bounds (by alien_bounds)]
    . intro item r' hpush
      unfold AlienOS.ipc_push at hpush
      by_cases hfull : r.tail - r.head >= r.capacity
      . simp only [hfull, ite_true] at hpush; cases hpush
      . simp only [hfull, ite_false, Option.some.injEq] at hpush
        rw [<- hpush]
        unfold os_ring_push_tail AlienOS.SpscRing.used
        dsimp only
        rw [alien_in61_of_bounds hrhf, alien_in61_of_bounds hrtf, alien_in61_of_bounds hrcf]
        simp only [aGuard, ite_true, aAdd]
        have hadd : Int.ofNat r.tail + 1 = Int.ofNat (r.tail + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hadd, alien_ret61_of_bounds (by alien_bounds)]
        exact And.intro rfl (by omega)
    . intro item r' hpop
      unfold AlienOS.ipc_pop at hpop
      cases hemp : (r.head == r.tail) with
      | true => simp only [hemp, ite_true] at hpop; cases hpop
      | false =>
        simp only [hemp, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hpop
        have hne : Ne r.head r.tail := fun heq => by rw [heq, beq_self_eq_true] at hemp; cases hemp
        rw [<- hpop.2]
        unfold os_ring_pop_head AlienOS.SpscRing.used
        dsimp only
        rw [alien_in61_of_bounds hrhf, alien_in61_of_bounds hrtf, alien_in61_of_bounds hrcf]
        simp only [aGuard, ite_true, aAdd]
        have hadd : Int.ofNat r.head + 1 = Int.ofNat (r.head + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hadd, alien_ret61_of_bounds (by alien_bounds)]
        exact And.intro rfl (by omega)

/-- OSP8: For `0 <= idx < 10^9`, extracted `os_ring_slot_idx_64` (both `AlienNative` and `AVal`)
    equals `idx % 64 = Int.ofNat (idx.toNat &&& 63)`, directly refining `SpscRing.mask` for
    `pow = 6` (`capacity = 64`, `mask = 63`). -/
theorem OSP8_ring_slot_idx_64_matches_bitmask [AValModel]
    (idx : Int) (h0 : 0 <= idx) (h1 : idx < 1000000000) :
    (AlienNative.os_ring_slot_idx_64 (Int64.ofInt idx)).toInt = idx % 64 /\
    os_ring_slot_idx_64 (AVal.int idx) = AVal.int (idx % 64) /\
    idx % 64 = Int.ofNat (idx.toNat &&& 63) /\
    (0 <= idx % 64 /\ idx % 64 < 64) /\
    (forall (r : AlienOS.SpscRing AlienOS.IpcDesc), r.pow = 6 ->
      r.capacity = 64 /\ r.mask = 63 /\
      os_ring_slot_idx_64 (AVal.int idx) = AVal.int (Int.ofNat (idx.toNat &&& r.mask))) := by
  have hif : alienInFix61 idx := by alien_bounds
  have hmf : alienInFix61 (idx % 64) := by alien_bounds
  have hfmod : Int.fmod idx 64 = idx % 64 := by
    rw [Int.fmod_eq_emod]
    omega
  have hmask : idx % 64 = Int.ofNat (idx.toNat &&& 63) := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Int.ofNat_eq_natCast]
    change idx % 64 = ((idx.toNat % 64 : Nat) : Int)
    omega
  have hnat : (AlienNative.os_ring_slot_idx_64 (Int64.ofInt idx)).toInt = idx % 64 := by
    unfold AlienNative.os_ring_slot_idx_64
    rw [osp_i64 hif, hfmod, osp_i64 hmf]
  have haval : os_ring_slot_idx_64 (AVal.int idx) = AVal.int (idx % 64) := by
    unfold os_ring_slot_idx_64
    rw [alien_in61_of_bounds hif]
    simp only [aGuard, ite_true, aMod, show ((64 : Int) == 0) = false from rfl,
      Bool.false_eq_true, ite_false, hfmod, alien_ret61_of_bounds hmf]
  refine And.intro hnat (And.intro haval (And.intro hmask (And.intro (by omega) ?_)))
  intro r hr
  have hcap : r.capacity = 64 := by unfold AlienOS.SpscRing.capacity; rw [hr]
  have hrm : r.mask = 63 := by unfold AlienOS.SpscRing.mask; rw [hcap]
  refine And.intro hcap (And.intro hrm ?_)
  rw [hrm, haval, hmask]

/-- OSP9: For all `w, x, u : Bool` and `pfn : AlienOS.Pfn`, extracted `os_pte_wx_check`
    (both `AlienNative` and `AVal`) returns `1` iff
    `AlienOS.pte_wx_safe (AlienOS.pte_pack pfn true w u false (!x)) = true`. -/
theorem OSP9_pte_wx_check_refines_model [AValModel]
    (pfn : AlienOS.Pfn) (w x u : Bool) :
    let wi : Int := if w then 1 else 0
    let xi : Int := if x then 1 else 0
    let pte : AlienOS.PteWord := AlienOS.pte_pack pfn true w u false (!x)
    ((AlienNative.os_pte_wx_check (Int64.ofInt wi) (Int64.ofInt xi)).toInt = 1 <->
      AlienOS.pte_wx_safe pte = true) /\
    (os_pte_wx_check (AVal.int wi) (AVal.int xi) = AVal.int 1 <->
      AlienOS.pte_wx_safe pte = true) /\
    (os_pte_wx_check (AVal.int wi) (AVal.int xi) =
      AVal.int (if AlienOS.pte_wx_safe pte then 1 else 0)) := by
  dsimp only
  have hwx : AlienOS.pte_wx_safe (AlienOS.pte_pack pfn true w u false (!x)) = !(w && x) := by
    unfold AlienOS.pte_wx_safe
    rw [osp_pte_writable_pack, osp_pte_nx_pack]
    cases w <;> cases x <;> rfl
  rw [hwx]
  have hnat : (AlienNative.os_pte_wx_check (Int64.ofInt (if w then 1 else 0))
      (Int64.ofInt (if x then 1 else 0))).toInt = if !(w && x) then 1 else 0 := by
    cases w <;> cases x <;> decide
  have haval : os_pte_wx_check (AVal.int (if w then 1 else 0)) (AVal.int (if x then 1 else 0)) =
      AVal.int (if !(w && x) then 1 else 0) := by
    cases w <;> cases x <;>
      (unfold os_pte_wx_check
       simp only [aIn61, aGuard, aRet61, aNumEq, aNot, aBool, aTrue, aTruth]
       decide)
  rw [hnat, haval]
  cases w <;> cases x <;> simp

/-- OSP10: Extracted `os_access_code` (both `AVal` and typed) matches `AlienOS.access_page`
    across all 5 outcomes (`0 = .ok`, `1 = .errMoved`, `2 = .errUnmapped`, `3 = .errPerm`,
    `4 = .errFaulted`) for every `PageState`, domain, frame, and read/write flag. -/
theorem OSP10_access_code_refines_model_access_page [AValModel]
    (s : AlienOS.PageState) (d : AlienOS.DomId) (p : AlienOS.FrameId) (is_write : Bool) :
    let dl : Int := if s.dom_live d then 1 else 0
    let iw : Int := if is_write then 1 else 0
    let res := AlienOS.access_page s d p is_write
    os_access_code (AVal.int dl) (pteEntryToAVal (s.ptes d p)) (AVal.int iw) =
      AVal.int (accessResultToCode res) /\
    os_access_code_typed dl (pteEntryToPtestate (s.ptes d p)) iw = accessResultToCode res /\
    (forall r1 r2 : AlienOS.PageAccessResult, accessResultToCode r1 = accessResultToCode r2 -> r1 = r2) := by
  have hinj : forall r1 r2 : AlienOS.PageAccessResult,
      accessResultToCode r1 = accessResultToCode r2 -> r1 = r2 := by
    intro r1 r2 h
    cases r1 <;> cases r2 <;> simp [accessResultToCode] at h <;> rfl
  dsimp only
  unfold AlienOS.access_page
  cases hlive : s.dom_live d with
  | false =>
    simp only [Bool.not_false, ite_true, accessResultToCode]
    cases hpte : s.ptes d p with
    | unmapped =>
      cases is_write <;>
        exact And.intro (by unfold os_access_code pteEntryToAVal; rfl) (And.intro rfl hinj)
    | moved =>
      cases is_write <;>
        exact And.intro (by unfold os_access_code pteEntryToAVal; rfl) (And.intro rfl hinj)
    | mapped w x =>
      cases w <;> cases x <;> cases is_write <;>
        exact And.intro (by unfold os_access_code pteEntryToAVal; rfl) (And.intro rfl hinj)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases hpte : s.ptes d p with
    | unmapped =>
      cases is_write <;>
        exact And.intro (by unfold os_access_code pteEntryToAVal accessResultToCode; rfl) (And.intro rfl hinj)
    | moved =>
      cases is_write <;>
        exact And.intro (by unfold os_access_code pteEntryToAVal accessResultToCode; rfl) (And.intro rfl hinj)
    | mapped w x =>
      cases w <;> cases x <;> cases is_write <;>
        exact And.intro (by unfold os_access_code pteEntryToAVal accessResultToCode; rfl) (And.intro rfl hinj)

/-- OSP11: Extracted `os_moved_tombstone_err` always returns `1`, `os_unmapped_frame_err`
    always returns `2`, and `os_dead_domain_err` always returns `4` -- mutually distinct,
    nonzero fail-closed error codes for both reads and writes. -/
theorem OSP11_moved_unmapped_dead_err_distinct [AValModel]
    (e : AlienOS.PteEntry) (is_write : Int) (hiw : alienInFix61 is_write) :
    let m := os_moved_tombstone_err (AVal.int is_write)
    let u := os_unmapped_frame_err (AVal.int is_write)
    let d := os_dead_domain_err (pteEntryToAVal e) (AVal.int is_write)
    (m = AVal.int 1 /\ u = AVal.int 2 /\ d = AVal.int 4) /\
    (Ne m u /\ Ne m d /\ Ne u d) /\
    (Ne m (AVal.int 0) /\ Ne u (AVal.int 0) /\ Ne d (AVal.int 0)) /\
    (os_moved_tombstone_err_typed is_write = 1 /\
     os_unmapped_frame_err_typed is_write = 2 /\
     os_dead_domain_err_typed (pteEntryToPtestate e) is_write = 4) := by
  have hm : os_moved_tombstone_err (AVal.int is_write) = AVal.int 1 := by
    unfold os_moved_tombstone_err os_access_code
    rw [alien_in61_of_bounds hiw]
    rfl
  have hu : os_unmapped_frame_err (AVal.int is_write) = AVal.int 2 := by
    unfold os_unmapped_frame_err os_access_code
    rw [alien_in61_of_bounds hiw]
    rfl
  have hd : os_dead_domain_err (pteEntryToAVal e) (AVal.int is_write) = AVal.int 4 := by
    cases e with
    | unmapped =>
      unfold os_dead_domain_err os_access_code pteEntryToAVal
      rw [alien_in61_of_bounds hiw]; rfl
    | moved =>
      unfold os_dead_domain_err os_access_code pteEntryToAVal
      rw [alien_in61_of_bounds hiw]; rfl
    | mapped w x =>
      cases w <;> cases x <;>
        (unfold os_dead_domain_err os_access_code pteEntryToAVal
         rw [alien_in61_of_bounds hiw]; rfl)
  dsimp only
  rw [hm, hu, hd]
  refine And.intro (And.intro rfl (And.intro rfl rfl)) (And.intro ?_ (And.intro ?_ ?_))
  . exact And.intro (by intro h; cases h) (And.intro (by intro h; cases h) (by intro h; cases h))
  . exact And.intro (by intro h; cases h) (And.intro (by intro h; cases h) (by intro h; cases h))
  . exact And.intro rfl (And.intro rfl rfl)

/-- OSP12: For `1 <= gen < 10^12`, spec-mirror `os_dom_gen_bump` (both `AlienNative` and `AVal`)
    returns `gen + 1 > gen` (strict monotonic generation increment). -/
theorem OSP12_dom_gen_bump_strictly_monotone [AValModel]
    (gen : Int) (h1 : 1 <= gen) (h2 : gen < 1000000000000) :
    (AlienNative.os_dom_gen_bump (Int64.ofInt gen)).toInt = gen + 1 /\
    os_dom_gen_bump (AVal.int gen) = AVal.int (gen + 1) /\
    gen < (AlienNative.os_dom_gen_bump (Int64.ofInt gen)).toInt := by
  have hgf : alienInFix61 gen := by alien_bounds
  have hg1f : alienInFix61 (gen + 1) := by alien_bounds
  have hnat : (AlienNative.os_dom_gen_bump (Int64.ofInt gen)).toInt = gen + 1 := by
    unfold AlienNative.os_dom_gen_bump
    rw [osp_i64 hgf, osp_i64 hg1f]
  have haval : os_dom_gen_bump (AVal.int gen) = AVal.int (gen + 1) := by
    unfold os_dom_gen_bump
    rw [alien_in61_of_bounds hgf]
    simp only [aGuard, ite_true, aAdd, alien_ret61_of_bounds hg1f]
  rw [hnat, haval]
  exact And.intro rfl (And.intro rfl (by omega))

/-- OSP13: For every `n < 2^60` and sufficient fuel `fuel >= n + 1`, extracted `os_reclaim_count`
    terminates and returns `AVal.int 0` (complete reclamation), agreeing with `os_reclaim_count_typed`. -/
theorem OSP13_reclaim_count_terminates_zero [AValModel]
    (n fuel : Nat) (hn : n < 2 ^ 60) (hfuel : fuel >= n + 1) :
    os_reclaim_count fuel (AVal.int (Int.ofNat n)) = AVal.int 0 /\
    os_reclaim_count_typed (Int.ofNat n) (Int.natCast_nonneg n) = 0 := by
  have haval : os_reclaim_count fuel (AVal.int (Int.ofNat n)) = AVal.int 0 := by
    induction n generalizing fuel with
    | zero =>
      cases fuel with
      | zero => omega
      | succ f' =>
        unfold os_reclaim_count
        rw [show Int.ofNat 0 = (0 : Int) from rfl,
            alien_in61_of_bounds (n := 0) (by alien_bounds)]
        simp only [aGuard, ite_true, aLe, osp_truth_aBool, show (0 : Int) <= 0 by omega,
          decide_true, alien_ret61_of_bounds (n := 0) (by alien_bounds)]
    | succ k ih =>
      cases fuel with
      | zero => omega
      | succ f' =>
        unfold os_reclaim_count
        have hkf : alienInFix61 (Int.ofNat (k + 1)) := by alien_bounds
        rw [alien_in61_of_bounds hkf]
        simp only [aGuard, ite_true, aLe, aSub, osp_truth_aBool]
        have hnotle : Not (Int.ofNat (k + 1) <= 0) := by simp only [Int.ofNat_eq_natCast]; omega
        have hsub : Int.ofNat (k + 1) - 1 = Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
        simp only [hnotle, decide_false, Bool.false_eq_true, ite_false, hsub]
        rw [ih f' (by omega) (by omega), alien_ret61_of_bounds (n := 0) (by alien_bounds)]
  exact And.intro haval (os_reclaim_count_spec (Int.ofNat n) (Int.natCast_nonneg n)).1

/-- OSP14: Extracted `os_bitmap_mark_alloc` returns `1`, `os_bitmap_mark_free` returns `0`, and
    `os_bitmap_set_preserves_len` preserves vector length for every valid `i64-vec` and in-bounds
    index `fid` (across both `AlienNative` `Array Int64` and `AVal.i64vec`). -/
theorem OSP14_bitmap_mark_alloc_free_and_len [AValModel]
    (bm : Array Int64) (fid bit : Int)
    (hfid0 : 0 <= fid) (hfid1 : fid < Int.ofNat bm.size)
    (hsz : Int.ofNat bm.size < aFxHalf) (hbit : alienInFix61 bit) :
    (AlienNative.os_bitmap_mark_alloc bm (Int64.ofInt fid)).toInt = 1 /\
    (AlienNative.os_bitmap_mark_free bm (Int64.ofInt fid)).toInt = 0 /\
    (AlienNative.os_bitmap_set_preserves_len bm (Int64.ofInt fid) (Int64.ofInt bit)).toInt =
      Int.ofNat bm.size /\
    os_bitmap_mark_alloc (aOfI64Arr bm) (AVal.int fid) = AVal.int 1 /\
    os_bitmap_mark_free (aOfI64Arr bm) (AVal.int fid) = AVal.int 0 /\
    os_bitmap_set_preserves_len (aOfI64Arr bm) (AVal.int fid) (AVal.int bit) =
      AVal.int (Int.ofNat bm.size) /\
    (forall (xs : List Int), fid < Int.ofNat xs.length -> Int.ofNat xs.length < aFxHalf ->
      os_bitmap_mark_alloc (AVal.i64vec xs) (AVal.int fid) = AVal.int 1 /\
      os_bitmap_mark_free (AVal.i64vec xs) (AVal.int fid) = AVal.int 0 /\
      os_bitmap_set_preserves_len (AVal.i64vec xs) (AVal.int fid) (AVal.int bit) =
        AVal.int (Int.ofNat xs.length)) := by
  have hfidf : alienInFix61 fid := by alien_bounds
  have hszf : alienInFix61 (Int.ofNat bm.size) := by alien_bounds
  have hnat_a : (AlienNative.os_bitmap_mark_alloc bm (Int64.ofInt fid)).toInt = 1 := by
    unfold AlienNative.os_bitmap_mark_alloc
    rw [osp_i64 hfidf, osp_aI64Arr_set_ref bm fid (Int64.ofInt 1) hfid0 hfid1,
        osp_i64 (n := 1) (by alien_bounds)]
  have hnat_f : (AlienNative.os_bitmap_mark_free bm (Int64.ofInt fid)).toInt = 0 := by
    unfold AlienNative.os_bitmap_mark_free
    rw [osp_i64 hfidf, osp_aI64Arr_set_ref bm fid (Int64.ofInt 0) hfid0 hfid1,
        osp_i64 (n := 0) (by alien_bounds)]
  have hnat_l : (AlienNative.os_bitmap_set_preserves_len bm (Int64.ofInt fid) (Int64.ofInt bit)).toInt =
      Int.ofNat bm.size := by
    unfold AlienNative.os_bitmap_set_preserves_len
    rw [osp_i64 hfidf, osp_aI64Arr_set_size, osp_i64 hszf]
  have haval_all : forall (xs : List Int), fid < Int.ofNat xs.length -> Int.ofNat xs.length < aFxHalf ->
      os_bitmap_mark_alloc (AVal.i64vec xs) (AVal.int fid) = AVal.int 1 /\
      os_bitmap_mark_free (AVal.i64vec xs) (AVal.int fid) = AVal.int 0 /\
      os_bitmap_set_preserves_len (AVal.i64vec xs) (AVal.int fid) (AVal.int bit) =
        AVal.int (Int.ofNat xs.length) := by
    intro xs hxs1 hxssz
    have hxsf : alienInFix61 (Int.ofNat xs.length) := by alien_bounds
    refine And.intro ?_ (And.intro ?_ ?_)
    . unfold os_bitmap_mark_alloc
      rw [alien_in61_of_bounds hfidf]
      simp only [aIsI64Vec, aGuardTy, aGuard, ite_true,
        osp_aI64Vec_set_ref xs fid 1 hfid0 hxs1,
        alien_ret61_of_bounds (n := 1) (by alien_bounds)]
    . unfold os_bitmap_mark_free
      rw [alien_in61_of_bounds hfidf]
      simp only [aIsI64Vec, aGuardTy, aGuard, ite_true,
        osp_aI64Vec_set_ref xs fid 0 hfid0 hxs1,
        alien_ret61_of_bounds (n := 0) (by alien_bounds)]
    . unfold os_bitmap_set_preserves_len
      rw [alien_in61_of_bounds hfidf, alien_in61_of_bounds hbit]
      simp only [aIsI64Vec, aGuardTy, aGuard, ite_true,
        osp_aI64Vec_set_len xs fid bit hfid0 hxs1,
        alien_ret61_of_bounds hxsf]
  have hbm_list_len : (bm.toList.map Int64.toInt).length = bm.size := by
    simp only [List.length_map, Array.length_toList]
  have hbm_aval := haval_all (bm.toList.map Int64.toInt) (by rw [hbm_list_len]; exact hfid1)
    (by rw [hbm_list_len]; exact hsz)
  rw [hbm_list_len] at hbm_aval
  exact And.intro hnat_a (And.intro hnat_f (And.intro hnat_l
    (And.intro hbm_aval.1 (And.intro hbm_aval.2.1 (And.intro hbm_aval.2.2 haval_all)))))

/-- OSP15: Freshly initialized per-frame bitmap (`os_bitmap_init_free`) marks every in-range
    frame `0` (free), matching `AlienOS.emptyBitmap`. -/
theorem OSP15_bitmap_init_free_refines_emptyBitmap [AValModel]
    (n fid : Int) (hn1 : 1 <= n) (hn2 : n <= 65536) (hf0 : 0 <= fid) (hf1 : fid < n) :
    os_bitmap_init_free (AVal.int n) (AVal.int fid) = AVal.int 0 /\
    (AlienOS.emptyBitmap n.toNat).bits fid.toNat = false /\
    AlienOS.frame_is_allocated (AlienOS.emptyBitmap n.toNat) fid.toNat = false := by
  have hnf : alienInFix61 n := by alien_bounds
  have hff : alienInFix61 fid := by alien_bounds
  have hn_not_neg : Not (n < 0) := by omega
  have hf_not_neg : Not (fid < 0) := by omega
  have hf_lt : fid.toNat < n.toNat := by omega
  have haval : os_bitmap_init_free (AVal.int n) (AVal.int fid) = AVal.int 0 := by
    unfold os_bitmap_init_free
    rw [alien_in61_of_bounds hnf, alien_in61_of_bounds hff]
    simp only [aGuard, ite_true, aI64VecMake, hn_not_neg, ite_false, aI64VecRef, hf_not_neg]
    have hlen : fid.toNat < (List.replicate n.toNat (0 : Int)).length := by
      rw [List.length_replicate]; exact hf_lt
    rw [List.getElem?_eq_getElem hlen, List.getElem_replicate,
        alien_ret61_of_bounds (n := 0) (by alien_bounds)]
  exact And.intro haval (And.intro rfl (by unfold AlienOS.frame_is_allocated AlienOS.emptyBitmap; simp))

end OsSpecTypedProofs

#print axioms OsSpecTypedProofs.OSP1_rights_clamp_bounds_and_idempotent
#print axioms OsSpecTypedProofs.OSP2_rights_clamp_mask_monotonic
#print axioms OsSpecTypedProofs.OSP3_epoch_bump_refines_model_no_aba
#print axioms OsSpecTypedProofs.OSP4_epoch_invalidated_after_bump
#print axioms OsSpecTypedProofs.OSP5_cap_epoch_match_refines_model
#print axioms OsSpecTypedProofs.OSP6_frame_alloc_free_conservation
#print axioms OsSpecTypedProofs.OSP7_ring_used_push_pop_bounds
#print axioms OsSpecTypedProofs.OSP8_ring_slot_idx_64_matches_bitmask
#print axioms OsSpecTypedProofs.OSP9_pte_wx_check_refines_model
#print axioms OsSpecTypedProofs.OSP10_access_code_refines_model_access_page
#print axioms OsSpecTypedProofs.OSP11_moved_unmapped_dead_err_distinct
#print axioms OsSpecTypedProofs.OSP12_dom_gen_bump_strictly_monotone
#print axioms OsSpecTypedProofs.OSP13_reclaim_count_terminates_zero
#print axioms OsSpecTypedProofs.OSP14_bitmap_mark_alloc_free_and_len
#print axioms OsSpecTypedProofs.OSP15_bitmap_init_free_refines_emptyBitmap
