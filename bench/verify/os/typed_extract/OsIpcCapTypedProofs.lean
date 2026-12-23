-- @alien-proof: extracted
-- Lean 4.36.0 (Init-only, kernel-verified) proofs bridging live typed-extracted
-- `lib/os/access.aln` + `lib/os/ref_ipc.aln` (`OsIpcCapTypedExtracted`) to
-- `AlienOSModel`, Proven Access capability invariants, and linear-frame eviction queues.
import Init
import AlienPrelude
import AlienTypedPrelude
import AlienSimp
import AlienOSModel
import OsIpcCapTypedExtracted

namespace OsIpcCapTypedProofs

open AlienPrelude AlienTypedPrelude AlienSimp AlienOS OsIpcCapTypedExtracted

/-! ## Section 1: Private Fixnum, Bitmask, Manual Bridge & Sorted-List Helpers -/

private theorem ic_i64 {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    (Int64.ofInt n).toInt = n := alien_i64_ofInt_toInt (by alien_bounds) (by alien_bounds)
private theorem ic_aOf {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    aOfI64 (Int64.ofInt n) = AVal.int n := by rw [aOfI64, ic_i64 h0 h1]
private theorem ic_in61 {n : Int} (h0 : -aFxHalf <= n) (h1 : n < aFxHalf) :
    alienInFix61I64 (Int64.ofInt n) := alien_inFix61I64_ofInt n h0 h1
private theorem ic_lit_toInt {k : Int} (hk : 0 <= k /\ k <= 4503599627370495) :
    (Int64.ofInt k).toInt = k := ic_i64 (by alien_bounds) (by alien_bounds)
private theorem ic_lit_in61 {k : Int} (hk : 0 <= k /\ k <= 4503599627370495) :
    alienInFix61I64 (Int64.ofInt k) := ic_in61 (by alien_bounds) (by alien_bounds)
private theorem ic_lit_aOf {k : Int} (hk : 0 <= k /\ k <= 4503599627370495) :
    AVal.int k = aOfI64 (Int64.ofInt k) := (ic_aOf (by alien_bounds) (by alien_bounds)).symm

private theorem ic_fxAnd_nn {a b : Int} (ha0 : 0 <= a) (ha1 : a < aFxHalf)
    (hb0 : 0 <= b) (hb1 : b < aFxHalf) : aFxAndInt a b = Int.ofNat (a.toNat &&& b.toNat) := by
  have hma : Int.emod a aFxModVal = a := Int.emod_eq_of_lt ha0 (by unfold aFxModVal aFxHalf at *; omega)
  have hmb : Int.emod b aFxModVal = b := Int.emod_eq_of_lt hb0 (by unfold aFxModVal aFxHalf at *; omega)
  have hle : (a.toNat &&& b.toNat) <= a.toNat := Nat.and_le_left
  simp only [aFxAndInt, hma, hmb]
  exact alien_fxWrap_of_bounds (by unfold alienInFix61 aFxHalf at *; rw [Int.ofNat_eq_natCast]; omega)

private theorem ic_fx61And_nn {a b : Int} (ha0 : 0 <= a) (ha1 : a < aFxHalf)
    (hb0 : 0 <= b) (hb1 : b < aFxHalf) :
    (aFx61And (Int64.ofInt a) (Int64.ofInt b)).toInt = Int.ofNat (a.toNat &&& b.toNat) := by
  simp only [aFx61And, aFx61OfInt_toInt, ic_i64 (by alien_bounds) ha1,
    ic_i64 (by alien_bounds) hb1, ic_fxAnd_nn ha0 ha1 hb0 hb1]
  have hle : (a.toNat &&& b.toNat) <= a.toNat := Nat.and_le_left
  exact alien_fxWrap_of_bounds (by unfold alienInFix61 aFxHalf at *; rw [Int.ofNat_eq_natCast]; omega)

private def icOpMask (i : Fin 6) : BitVec 6 := BitVec.ofNat 6 (match i.val with
  | 0 => AlienNative.op_read | 1 => AlienNative.op_write | 2 => AlienNative.op_create
  | 3 => AlienNative.op_delete | 4 => AlienNative.op_snapshot | _ => AlienNative.op_query).toInt.toNat

private def icSinkMask (i : Fin 6) : BitVec 6 := BitVec.ofNat 6 (match i.val with
  | 0 => AlienNative.sink_local | 1 => AlienNative.sink_ui_render | 2 => AlienNative.sink_ipc_local
  | 3 => AlienNative.sink_net_loopback | 4 => AlienNative.sink_net_external | _ => AlienNative.sink_ai_agent).toInt.toNat

private def icMetaMask (i : Fin 3) : BitVec 3 := BitVec.ofNat 3 (match i.val with
  | 0 => AlienNative.meta_grant | 1 => AlienNative.meta_revoke | _ => AlienNative.meta_fork).toInt.toNat

private def icFlagMask (i : Fin 3) : BitVec 3 := BitVec.ofNat 3 (match i.val with
  | 0 => AlienNative.cap_flag_oneshot | 1 => AlienNative.cap_flag_scoped_obj | _ => AlienNative.cap_flag_untrusted).toInt.toNat

private theorem ic_hop_word_bridge [AValModel] (p a e g l : Bool) :
    os_acc_hop_word (aOfBool p) (aOfBool a) (aOfBool e) (aOfBool g) (aOfBool l) =
      aOfI64 (AlienNative.os_acc_hop_word p a e g l) := by
  cases p <;> cases a <;> cases e <;> cases g <;> cases l <;> decide

private theorem ic_chain_alive_bridge [AValModel] (d h0 h1 h2 h3 h4 h5 h6 h7 : Int64)
    (hd : alienInFix61I64 d) (hh0 : alienInFix61I64 h0) (hh1 : alienInFix61I64 h1)
    (hh2 : alienInFix61I64 h2) (hh3 : alienInFix61I64 h3) (hh4 : alienInFix61I64 h4)
    (hh5 : alienInFix61I64 h5) (hh6 : alienInFix61I64 h6) (hh7 : alienInFix61I64 h7) :
    os_acc_chain_alive (aOfI64 d) (aOfI64 h0) (aOfI64 h1) (aOfI64 h2) (aOfI64 h3) (aOfI64 h4)
      (aOfI64 h5) (aOfI64 h6) (aOfI64 h7) = aOfBool (AlienNative.os_acc_chain_alive d h0 h1 h2 h3 h4 h5 h6 h7) := by
  have hb0 := ic_lit_in61 (k := 0) (by decide); have hb1 := ic_lit_in61 (k := 1) (by decide)
  have hb2 := ic_lit_in61 (k := 2) (by decide); have hb3 := ic_lit_in61 (k := 3) (by decide)
  have hb4 := ic_lit_in61 (k := 4) (by decide); have hb5 := ic_lit_in61 (k := 5) (by decide)
  have hb6 := ic_lit_in61 (k := 6) (by decide); have hb7 := ic_lit_in61 (k := 7) (by decide)
  have hb8 := ic_lit_in61 (k := 8) (by decide)
  unfold os_acc_chain_alive AlienNative.os_acc_chain_alive; simp (disch := decide) only [ic_lit_aOf]
  simp only [aIn61_aOfI64, hd, hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, aGuard, ite_true,
    aFxGe_aOfI64, aFxLe_aOfI64, AlienNative.os_acc_hop_ok_aval_bridge,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, aOfBool_and_ite, aTruth_aOfBool]

private theorem ic_stream_chunk_bridge [AValModel]
    (oe anc os act sep lsep sb lb so cd sg cg soe loe spe lpe sc q now le : Int64)
    (h0 : alienInFix61I64 oe) (h1 : alienInFix61I64 anc) (h2 : alienInFix61I64 os) (h3 : alienInFix61I64 act)
    (h4 : alienInFix61I64 sep) (h5 : alienInFix61I64 lsep) (h6 : alienInFix61I64 sb) (h7 : alienInFix61I64 lb)
    (h8 : alienInFix61I64 so) (h9 : alienInFix61I64 cd) (h10 : alienInFix61I64 sg) (h11 : alienInFix61I64 cg)
    (h12 : alienInFix61I64 soe) (h13 : alienInFix61I64 loe) (h14 : alienInFix61I64 spe) (h15 : alienInFix61I64 lpe)
    (h16 : alienInFix61I64 sc) (h17 : alienInFix61I64 q) (h18 : alienInFix61I64 now) (h19 : alienInFix61I64 le) :
    os_acc_stream_chunk_ok (aOfI64 oe) (aOfI64 anc) (aOfI64 os) (aOfI64 act) (aOfI64 sep) (aOfI64 lsep)
      (aOfI64 sb) (aOfI64 lb) (aOfI64 so) (aOfI64 cd) (aOfI64 sg) (aOfI64 cg) (aOfI64 soe) (aOfI64 loe)
      (aOfI64 spe) (aOfI64 lpe) (aOfI64 sc) (aOfI64 q) (aOfI64 now) (aOfI64 le) =
      aOfBool (AlienNative.os_acc_stream_chunk_ok oe anc os act sep lsep sb lb so cd sg cg soe loe spe lpe sc q now le) := by
  have hk0 := ic_lit_aOf (k := 0) (by decide); have hk1 := ic_lit_aOf (k := 1) (by decide)
  have hkm := ic_lit_aOf (k := 4503599627370495) (by decide)
  have hb0 := ic_lit_in61 (k := 0) (by decide); have hb1 := ic_lit_in61 (k := 1) (by decide)
  have hbm := ic_lit_in61 (k := 4503599627370495) (by decide)
  simp only [os_acc_stream_chunk_ok, AlienNative.os_acc_stream_chunk_ok, aIn61_aOfI64, h0, h1, h2, h3,
    h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, aGuard, ite_true,
    hk0, hk1, hkm, AlienNative.os_acc_lease_ok_aval_bridge, aFxEq_aOfI64, aFxGe_aOfI64, aFxLe_aOfI64,
    hb0, hb1, hbm, aOfBool_or_ite, aOfBool_and_ite, aTruth_aOfBool]
  repeat (first | rfl | (split <;> simp_all [aOfBool_and_ite, aOfBool_or_ite, aTruth_aOfBool]))

private theorem ic_untrusted_grant_bridge [AValModel] (u : Bool) (om sm mm fl : Int64)
    (h0 : alienInFix61I64 om) (h1 : alienInFix61I64 sm) (h2 : alienInFix61I64 mm) (h3 : alienInFix61I64 fl) :
    os_acc_untrusted_grant_ok (aOfBool u) (aOfI64 om) (aOfI64 sm) (aOfI64 mm) (aOfI64 fl) =
      aOfBool (AlienNative.os_acc_untrusted_grant_ok u om sm mm fl) := by
  have hb0 := ic_lit_in61 (k := 0) (by decide); have hb4 := ic_lit_in61 (k := 4) (by decide)
  have hb14 := ic_lit_in61 (k := 14) (by decide); have hb48 := ic_lit_in61 (k := 48) (by decide)
  unfold os_acc_untrusted_grant_ok AlienNative.os_acc_untrusted_grant_ok; simp (disch := decide) only [ic_lit_aOf]
  simp only [aIn61_aOfI64, h0, h1, h2, h3, aGuard, ite_true, aNot_aOfBool, aFxAnd_aOfI64,
    aFxEq_aOfI64, aFx61And_inFix61, hb0, hb4, hb14, hb48, aOfBool_or_ite, aOfBool_and_ite, aTruth_aOfBool]

/-- Pure list-of-Int embedding into `AVal` cons-lists. -/
def aOfIntList (xs : List Int) : AVal := aList (xs.map AVal.int)
/-- Every element in `xs` lies in the 61-bit fixnum range. -/
def AllFix61 (xs : List Int) : Prop := forall x, Membership.mem xs x -> alienInFix61 x
/-- Strictly ascending integer list (automatically sorted and duplicate-free). -/
def StrictAsc : List Int -> Prop
  | [] => True | [_] => True | x :: y :: rest => x < y /\ StrictAsc (y :: rest)

private def listInsSpec : List Int -> Int -> List Int
  | [], n => [n] | h :: t, n => if n < h then n :: h :: t else if n = h then h :: t else h :: listInsSpec t n
private def listMergeSpec : List Int -> List Int -> List Int
  | [], b => b | a, [] => a
  | x :: xs, y :: ys => if x < y then x :: listMergeSpec xs (y :: ys)
      else if x = y then x :: listMergeSpec xs ys else y :: listMergeSpec (x :: xs) ys

private theorem ic_isList (xs : List Int) : aIsList (aOfIntList xs) = true := by cases xs <;> rfl
private theorem ic_isList_nil : aIsList AVal.nil = true := rfl
private theorem ic_isList_pair (a b : AVal) : aIsList (AVal.pair a b) = true := rfl
private theorem ic_intList_nil : aOfIntList [] = AVal.nil := rfl
private theorem ic_intList_cons (x : Int) (xs : List Int) : aOfIntList (x :: xs) = AVal.pair (AVal.int x) (aOfIntList xs) := rfl

private theorem ic_rev_onto_native (acc xs : List Int64) : AlienNative.rev_onto acc xs = acc.reverse ++ xs := by
  induction acc generalizing xs with
  | nil => simp [AlienNative.rev_onto] | cons h t ih => simp [AlienNative.rev_onto, ih, List.reverse_cons, List.append_assoc]

private theorem ic_rev_onto_aval [AValModel] :
    forall (acc xs : List Int) (fuel : Nat), acc.length + 1 <= fuel ->
      rev_onto fuel (aOfIntList acc) (aOfIntList xs) = aOfIntList (acc.reverse ++ xs)
  | [], xs, fuel + 1, _ => by
    unfold rev_onto; simp only [ic_isList, aGuardTy, ite_true, ic_intList_nil, ic_isList_nil, aNull, aTruth, List.reverse_nil, List.nil_append]
  | h :: t, xs, fuel + 1, hfuel => by
    have ih := ic_rev_onto_aval t (h :: xs) fuel (by simp only [List.length_cons] at hfuel; omega)
    unfold rev_onto; simp only [ic_isList, aGuardTy, ite_true, ic_intList_cons, ic_isList_pair, aNull, aTruth, Bool.false_eq_true, ite_false, aCdr, aCar, aCons]
    rw [<- ic_intList_cons h xs, ih, ic_isList]; simp only [ite_true, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem ic_evq_ins_aval [AValModel] :
    forall (xs acc : List Int) (n : Int) (fuel : Nat), AllFix61 xs -> alienInFix61 n ->
      2 * xs.length + acc.length + 2 <= fuel ->
      evq_ins fuel (aOfIntList xs) (AVal.int n) (aOfIntList acc) = aOfIntList (acc.reverse ++ listInsSpec xs n)
  | [], acc, n, fuel + 1, _, hn, hfuel => by
    have hrev := ic_rev_onto_aval acc [n] fuel (by simp only [List.length_nil] at hfuel; omega)
    unfold evq_ins listInsSpec; simp only [ic_isList, aGuardTy, alien_in61_of_bounds hn, aGuard, ite_true, ic_intList_nil, ic_isList_nil, aNull, aTruth]
    have hl : aList [AVal.int n] = aOfIntList [n] := rfl; rw [hl, hrev, ic_isList]; simp only [ite_true]
  | h :: t, acc, n, fuel + 1, hxs, hn, hfuel => by
    have hh := hxs h List.mem_cons_self; have ht : AllFix61 t := fun z hz => hxs z (List.mem_cons_of_mem h hz)
    unfold evq_ins listInsSpec
    simp only [ic_isList, aGuardTy, alien_in61_of_bounds hn, aGuard, ite_true, ic_intList_cons, ic_isList_pair,
      aNull, aTruth, Bool.false_eq_true, ite_false, aCar, aCdr, aCons, aFxLt, aFxEq, alien_isFix_of_bounds hn, alien_isFix_of_bounds hh, Bool.and_self]
    by_cases hlt : n < h
    . have hrev := ic_rev_onto_aval acc (n :: h :: t) fuel (by simp only [List.length_cons] at hfuel; omega)
      simp only [hlt, decide_true, aBool, ite_true]; rw [<- ic_intList_cons h t, <- ic_intList_cons n (h :: t), hrev, ic_isList]; simp only [ite_true]
    . simp only [hlt, decide_false, aBool, Bool.false_eq_true, ite_false]
      by_cases heq : n = h
      . have hrev := ic_rev_onto_aval acc (h :: t) fuel (by simp only [List.length_cons] at hfuel; omega)
        simp only [heq, decide_true, ite_true]; rw [<- ic_intList_cons h t, hrev, ic_isList]; simp only [ite_true]
      . have ih := ic_evq_ins_aval t (h :: acc) n fuel ht hn (by simp only [List.length_cons] at hfuel; simp only [List.length_cons]; omega)
        simp only [heq, decide_false, Bool.false_eq_true, ite_false]; rw [<- ic_intList_cons h acc, ih, ic_isList]
        simp only [ite_true, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem ic_evq_merge_aval [AValModel] :
    forall (a b acc : List Int) (fuel : Nat), AllFix61 a -> AllFix61 b ->
      2 * (a.length + b.length) + acc.length + 2 <= fuel ->
      evq_merge fuel (aOfIntList a) (aOfIntList b) (aOfIntList acc) = aOfIntList (acc.reverse ++ listMergeSpec a b)
  | [], b, acc, fuel + 1, _, _, hfuel => by
    have hrev := ic_rev_onto_aval acc b fuel (by simp only [List.length_nil] at hfuel; omega)
    unfold evq_merge listMergeSpec; simp only [ic_isList, aGuardTy, ite_true, ic_intList_nil, ic_isList_nil, aNull, aTruth]
    rw [hrev, ic_isList]; simp only [ite_true]
  | x :: xs, [], acc, fuel + 1, _, _, hfuel => by
    have hrev := ic_rev_onto_aval acc (x :: xs) fuel (by simp only [List.length_nil, List.length_cons] at hfuel; omega)
    unfold evq_merge listMergeSpec; simp only [ic_isList, aGuardTy, ite_true, ic_intList_nil, ic_intList_cons, ic_isList_nil, ic_isList_pair, aNull, aTruth, Bool.false_eq_true, ite_false]
    rw [<- ic_intList_cons x xs, hrev, ic_isList]; simp only [ite_true]
  | x :: xs, y :: ys, acc, fuel + 1, ha, hb, hfuel => by
    have hx := ha x List.mem_cons_self; have hy := hb y List.mem_cons_self
    have hxs : AllFix61 xs := fun z hz => ha z (List.mem_cons_of_mem x hz)
    have hys : AllFix61 ys := fun z hz => hb z (List.mem_cons_of_mem y hz)
    unfold evq_merge listMergeSpec
    simp only [ic_isList, aGuardTy, ite_true, ic_intList_cons, ic_isList_pair, aNull, aTruth, Bool.false_eq_true,
      ite_false, aCar, aCdr, aCons, aFxLt, aFxEq, alien_isFix_of_bounds hx, alien_isFix_of_bounds hy, Bool.and_self]
    by_cases hlt : x < y
    . have ih := ic_evq_merge_aval xs (y :: ys) (x :: acc) fuel hxs hb (by simp only [List.length_cons] at hfuel; simp only [List.length_cons]; omega)
      simp only [hlt, decide_true, aBool, ite_true]; rw [<- ic_intList_cons y ys, <- ic_intList_cons x acc, ih, ic_isList]
      simp only [ite_true, List.reverse_cons, List.append_assoc, List.singleton_append]
    . simp only [hlt, decide_false, aBool, Bool.false_eq_true, ite_false]
      by_cases heq : x = y
      . have ih := ic_evq_merge_aval xs ys (x :: acc) fuel hxs hys (by simp only [List.length_cons] at hfuel; simp only [List.length_cons]; omega)
        simp only [heq, decide_true, ite_true]; rw [<- ic_intList_cons y acc, <- heq, ih, ic_isList]
        simp only [ite_true, List.reverse_cons, List.append_assoc, List.singleton_append]
      . have ih := ic_evq_merge_aval (x :: xs) ys (y :: acc) fuel ha hys (by simp only [List.length_cons] at hfuel; simp only [List.length_cons]; omega)
        simp only [heq, decide_false, Bool.false_eq_true, ite_false]; rw [<- ic_intList_cons x xs, <- ic_intList_cons y acc, ih, ic_isList]
        simp only [ite_true, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem ic_strictAsc_cons_iff {x : Int} {xs : List Int} :
    StrictAsc (x :: xs) <-> (forall y, Membership.mem xs y -> x < y) /\ StrictAsc xs := by
  induction xs generalizing x with
  | nil => exact Iff.intro (fun _ => And.intro (fun _ h => by cases h) trivial) (fun _ => trivial)
  | cons h t ih =>
    refine Iff.intro (fun hst => And.intro (fun y hy => ?_) hst.2) (fun hst => And.intro (hst.1 h List.mem_cons_self) hst.2)
    rcases List.mem_cons.mp hy with rfl | hyt; exact hst.1; exact Int.lt_trans hst.1 (((ih (x := h)).mp hst.2).1 y hyt)

private theorem ic_listInsSpec_mem (xs : List Int) (n z : Int) :
    Membership.mem (listInsSpec xs n) z <-> (z = n \/ Membership.mem xs z) := by
  induction xs with
  | nil => simp [listInsSpec]
  | cons h t ih =>
    unfold listInsSpec
    by_cases hlt : n < h; simp [hlt]
    by_cases heq : n = h
    . subst heq; simp only [hlt, ite_false, ite_true, List.mem_cons]; exact Iff.intro Or.inr (fun hr => hr.elim Or.inl id)
    . simp only [hlt, heq, ite_false, List.mem_cons, ih]
      exact Iff.intro (fun hr => by rcases hr with rfl | rfl | ht <;> simp [*]) (fun hr => by rcases hr with rfl | rfl | ht <;> simp [*])

private theorem ic_listInsSpec_strictAsc (xs : List Int) (n : Int) (hs : StrictAsc xs) : StrictAsc (listInsSpec xs n) := by
  induction xs with
  | nil => trivial
  | cons h t ih =>
    have hgt := (ic_strictAsc_cons_iff.mp hs).1; have ht := (ic_strictAsc_cons_iff.mp hs).2; unfold listInsSpec
    by_cases hlt : n < h
    . simp only [hlt, ite_true]
      exact ic_strictAsc_cons_iff.mpr (And.intro (fun y hy => (List.mem_cons.mp hy).elim (fun h' => Eq.subst h'.symm hlt) (fun hyt => Int.lt_trans hlt (hgt y hyt))) hs)
    . by_cases heq : n = h
      . subst heq; have hnh : Not (n < n) := by omega
        simp only [hnh, ite_false, ite_true]; exact hs
      . simp only [hlt, heq, ite_false]
        exact ic_strictAsc_cons_iff.mpr (And.intro (fun y hy => ((ic_listInsSpec_mem t n y).mp hy).elim (fun _ => by omega) (hgt y)) (ih ht))

private theorem ic_listInsSpec_idemp (xs : List Int) (n : Int) (hs : StrictAsc xs)
    (hm : Membership.mem xs n) : listInsSpec xs n = xs := by
  induction xs with
  | nil => cases hm
  | cons h t ih =>
    have hgt := (ic_strictAsc_cons_iff.mp hs).1; have ht := (ic_strictAsc_cons_iff.mp hs).2; unfold listInsSpec
    rcases List.mem_cons.mp hm with rfl | hmt
    . simp
    . have hlt := hgt n hmt; have h1 : Not (n < h) := by omega
      have h2 : Not (n = h) := by omega
      simp only [h1, h2, ite_false, ih ht hmt]

private theorem ic_listMergeSpec_mem :
    forall (a b : List Int) (z : Int), Membership.mem (listMergeSpec a b) z <-> (Membership.mem a z \/ Membership.mem b z)
  | [], b, z => by simp [listMergeSpec]
  | x :: xs, [], z => by simp [listMergeSpec]
  | x :: xs, y :: ys, z => by
    unfold listMergeSpec
    by_cases hlt : x < y
    . simp only [hlt, ite_true, List.mem_cons, ic_listMergeSpec_mem xs (y :: ys) z]
      exact Iff.intro (fun hr => by rcases hr with rfl | h1 | rfl | h2 <;> simp [*]) (fun hr => by rcases hr with (rfl | h1) | (rfl | h2) <;> simp [*])
    . by_cases heq : x = y
      . subst heq; simp only [hlt, ite_false, ite_true, List.mem_cons, ic_listMergeSpec_mem xs ys z]
        exact Iff.intro (fun hr => by rcases hr with rfl | h1 | h2 <;> simp [*]) (fun hr => by rcases hr with (rfl | h1) | (rfl | h2) <;> simp [*])
      . simp only [hlt, heq, ite_false, List.mem_cons, ic_listMergeSpec_mem (x :: xs) ys z]
        exact Iff.intro (fun hr => by rcases hr with rfl | (rfl | h1) | h2 <;> simp [*]) (fun hr => by rcases hr with (rfl | h1) | (rfl | h2) <;> simp [*])

private theorem ic_listMergeSpec_strictAsc :
    forall (a b : List Int), StrictAsc a -> StrictAsc b -> StrictAsc (listMergeSpec a b)
  | [], b, _, hb => by simpa [listMergeSpec] using hb
  | x :: xs, [], ha, _ => by simpa [listMergeSpec] using ha
  | x :: xs, y :: ys, ha, hb => by
    have hxgt := (ic_strictAsc_cons_iff.mp ha).1; have hxs := (ic_strictAsc_cons_iff.mp ha).2
    have hygt := (ic_strictAsc_cons_iff.mp hb).1; have hys := (ic_strictAsc_cons_iff.mp hb).2; unfold listMergeSpec
    by_cases hlt : x < y
    . simp only [hlt, ite_true]
      exact ic_strictAsc_cons_iff.mpr (And.intro (fun z hz => ((ic_listMergeSpec_mem xs (y :: ys) z).mp hz).elim (hxgt z)
        (fun hzb => (List.mem_cons.mp hzb).elim (fun h' => Eq.subst h'.symm hlt) (fun hzt => Int.lt_trans hlt (hygt z hzt))))
        (ic_listMergeSpec_strictAsc xs (y :: ys) hxs hb))
    . by_cases heq : x = y
      . subst heq; simp only [hlt, ite_false, ite_true]
        exact ic_strictAsc_cons_iff.mpr (And.intro (fun z hz => ((ic_listMergeSpec_mem xs ys z).mp hz).elim (hxgt z) (hygt z))
          (ic_listMergeSpec_strictAsc xs ys hxs hys))
      . have hyx : y < x := by omega
        simp only [hlt, heq, ite_false]
        exact ic_strictAsc_cons_iff.mpr (And.intro (fun z hz => ((ic_listMergeSpec_mem (x :: xs) ys z).mp hz).elim
          (fun hza => (List.mem_cons.mp hza).elim (fun h' => Eq.subst h'.symm hyx) (fun hzt => Int.lt_trans hyx (hxgt z hzt))) (hygt z))
          (ic_listMergeSpec_strictAsc (x :: xs) ys ha hys))

private theorem ic_listMergeSpec_self (a : List Int) : listMergeSpec a a = a := by
  induction a with | nil => simp [listMergeSpec] | cons x xs ih => simp [listMergeSpec, ih]

private theorem ic_bv_getLsbD_ge {w : Nat} (x : BitVec w) {k : Nat} (h : w <= k) : x.getLsbD k = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))]; rfl

private theorem ic_cap_mask_active_bit_false (i : Fin 31) : CAP_MASK_ACTIVE[32 + i.val]'(by omega) = false := by
  revert i; decide

/-! ## Section 2: Public Extracted Proven Access & IPC Queue Theorems (IC1-IC15) -/

/-- IC1: All 30 extracted bounds, confidentiality lattice levels, operation bits, sink bits,
    meta-rights, flags, and cap kinds agree across `AlienNative` and `AVal` (via `*_aval_bridge`),
    with `ACC-MAX-ID = 2^52 - 1 = AlienOS.refSlotEpochMax`. -/
theorem IC1_extracted_bounds_and_lattice_constants_exact [AValModel] :
    (AlienNative.acc_max_id.toInt = 4503599627370495 /\ AlienNative.acc_max_id.toInt = Int.ofNat AlienOS.refSlotEpochMax /\
     AlienNative.acc_max_id.toInt = (2 : Int) ^ 52 - 1 /\ acc_max_id = AVal.int 4503599627370495 /\
     AlienNative.acc_max_derive_depth.toInt = 8 /\ acc_max_derive_depth = AVal.int 8 /\
     AlienNative.acc_max_dom_slots.toInt = 128 /\ acc_max_dom_slots = AVal.int 128) /\
    (AlienNative.cls_public.toInt = 0 /\ AlienNative.cls_shared.toInt = 1 /\ AlienNative.cls_space_private.toInt = 2 /\
     AlienNative.cls_sensitive.toInt = 3 /\ AlienNative.cls_deny.toInt = 4 /\ cls_public = AVal.int 0 /\
     cls_shared = AVal.int 1 /\ cls_space_private = AVal.int 2 /\ cls_sensitive = AVal.int 3 /\ cls_deny = AVal.int 4 /\
     AlienNative.cap_kind_space.toInt = 0 /\ AlienNative.cap_kind_view.toInt = 1 /\ AlienNative.cap_kind_object.toInt = 2 /\
     cap_kind_space = AVal.int 0 /\ cap_kind_view = AVal.int 1 /\ cap_kind_object = AVal.int 2) /\
    (AlienNative.op_read.toInt = 1 /\ AlienNative.op_write.toInt = 2 /\ AlienNative.op_create.toInt = 4 /\
     AlienNative.op_delete.toInt = 8 /\ AlienNative.op_snapshot.toInt = 16 /\ AlienNative.op_query.toInt = 32 /\
     AlienNative.op_mutate_mask.toInt = 14 /\ op_read = AVal.int 1 /\ op_write = AVal.int 2 /\ op_create = AVal.int 4 /\
     op_delete = AVal.int 8 /\ op_snapshot = AVal.int 16 /\ op_query = AVal.int 32 /\ op_mutate_mask = AVal.int 14 /\
     AlienNative.sink_local.toInt = 1 /\ AlienNative.sink_ui_render.toInt = 2 /\ AlienNative.sink_ipc_local.toInt = 4 /\
     AlienNative.sink_net_loopback.toInt = 8 /\ AlienNative.sink_net_external.toInt = 16 /\ AlienNative.sink_ai_agent.toInt = 32 /\
     sink_local = AVal.int 1 /\ sink_ui_render = AVal.int 2 /\ sink_ipc_local = AVal.int 4 /\ sink_net_loopback = AVal.int 8 /\
     sink_net_external = AVal.int 16 /\ sink_ai_agent = AVal.int 32 /\ AlienNative.meta_grant.toInt = 1 /\
     AlienNative.meta_revoke.toInt = 2 /\ AlienNative.meta_fork.toInt = 4 /\ meta_grant = AVal.int 1 /\
     meta_revoke = AVal.int 2 /\ meta_fork = AVal.int 4 /\ AlienNative.cap_flag_oneshot.toInt = 1 /\
     AlienNative.cap_flag_scoped_obj.toInt = 2 /\ AlienNative.cap_flag_untrusted.toInt = 4 /\
     cap_flag_oneshot = AVal.int 1 /\ cap_flag_scoped_obj = AVal.int 2 /\ cap_flag_untrusted = AVal.int 4) := by
  rw [AlienNative.acc_max_id_aval_bridge, AlienNative.acc_max_derive_depth_aval_bridge, AlienNative.acc_max_dom_slots_aval_bridge,
      AlienNative.cls_public_aval_bridge, AlienNative.cls_shared_aval_bridge, AlienNative.cls_space_private_aval_bridge,
      AlienNative.cls_sensitive_aval_bridge, AlienNative.cls_deny_aval_bridge, AlienNative.cap_kind_space_aval_bridge,
      AlienNative.cap_kind_view_aval_bridge, AlienNative.cap_kind_object_aval_bridge, AlienNative.op_read_aval_bridge,
      AlienNative.op_write_aval_bridge, AlienNative.op_create_aval_bridge, AlienNative.op_delete_aval_bridge,
      AlienNative.op_snapshot_aval_bridge, AlienNative.op_query_aval_bridge, AlienNative.op_mutate_mask_aval_bridge,
      AlienNative.sink_local_aval_bridge, AlienNative.sink_ui_render_aval_bridge, AlienNative.sink_ipc_local_aval_bridge,
      AlienNative.sink_net_loopback_aval_bridge, AlienNative.sink_net_external_aval_bridge, AlienNative.sink_ai_agent_aval_bridge,
      AlienNative.meta_grant_aval_bridge, AlienNative.meta_revoke_aval_bridge, AlienNative.meta_fork_aval_bridge,
      AlienNative.cap_flag_oneshot_aval_bridge, AlienNative.cap_flag_scoped_obj_aval_bridge, AlienNative.cap_flag_untrusted_aval_bridge]
  simp only [aOfI64]; decide

/-- IC2: Pairwise disjointness and full cover of `OP-*` (`0x3F#6`), `SINK-*` (`0x3F#6`), `META-*`
    (`0x7#3`), and `CAP-FLAG-*` (`0x7#3`), `OP-MUTATE-MASK` union, and `AlienOS.RIGHT_{R,W}_NAT` parity. -/
theorem IC2_extracted_op_sink_meta_flag_bitmasks_disjoint_and_cover :
    (forall i j : Fin 6, Ne i j -> (icOpMask i &&& icOpMask j) = 0#6) /\
    (forall i j : Fin 6, Ne i j -> (icSinkMask i &&& icSinkMask j) = 0#6) /\
    (forall i j : Fin 3, Ne i j -> (icMetaMask i &&& icMetaMask j) = 0#3) /\
    (forall i j : Fin 3, Ne i j -> (icFlagMask i &&& icFlagMask j) = 0#3) /\
    ((icOpMask (Fin.mk 0 (by decide)) ||| icOpMask (Fin.mk 1 (by decide)) ||| icOpMask (Fin.mk 2 (by decide)) |||
      icOpMask (Fin.mk 3 (by decide)) ||| icOpMask (Fin.mk 4 (by decide)) ||| icOpMask (Fin.mk 5 (by decide))) = 0x3F#6) /\
    ((icSinkMask (Fin.mk 0 (by decide)) ||| icSinkMask (Fin.mk 1 (by decide)) ||| icSinkMask (Fin.mk 2 (by decide)) |||
      icSinkMask (Fin.mk 3 (by decide)) ||| icSinkMask (Fin.mk 4 (by decide)) ||| icSinkMask (Fin.mk 5 (by decide))) = 0x3F#6) /\
    ((icMetaMask (Fin.mk 0 (by decide)) ||| icMetaMask (Fin.mk 1 (by decide)) ||| icMetaMask (Fin.mk 2 (by decide))) = 0x7#3) /\
    ((icFlagMask (Fin.mk 0 (by decide)) ||| icFlagMask (Fin.mk 1 (by decide)) ||| icFlagMask (Fin.mk 2 (by decide))) = 0x7#3) /\
    ((icOpMask (Fin.mk 1 (by decide)) ||| icOpMask (Fin.mk 2 (by decide)) ||| icOpMask (Fin.mk 3 (by decide))) =
      BitVec.ofNat 6 AlienNative.op_mutate_mask.toInt.toNat) /\
    (AlienNative.op_read.toInt = Int.ofNat AlienOS.RIGHT_R_NAT /\ AlienNative.op_write.toInt = Int.ofNat AlienOS.RIGHT_W_NAT) := by
  decide

/-- IC3: Exact `AlienNative` and `AVal` characterizations (via `*_aval_bridge`) for
    `os_acc_valid_id_p`, `os_acc_valid_ts_p`, `os_acc_single_bit6_p`, and `os_acc_single_type_p`. -/
theorem IC3_extracted_valid_id_ts_single_bit_exact [AValModel] :
    (forall id : Int, -aFxHalf <= id -> id < aFxHalf ->
      (AlienNative.os_acc_valid_id_p (Int64.ofInt id) = true <-> (1 <= id /\ id <= 4503599627370495)) /\
      os_acc_valid_id_p (AVal.int id) = aOfBool (AlienNative.os_acc_valid_id_p (Int64.ofInt id))) /\
    (forall ts : Int, -aFxHalf <= ts -> ts < aFxHalf ->
      (AlienNative.os_acc_valid_ts_p (Int64.ofInt ts) = true <-> (0 <= ts /\ ts <= 4503599627370495)) /\
      os_acc_valid_ts_p (AVal.int ts) = aOfBool (AlienNative.os_acc_valid_ts_p (Int64.ofInt ts))) /\
    (forall b : Int, -aFxHalf <= b -> b < aFxHalf ->
      (AlienNative.os_acc_single_bit6_p (Int64.ofInt b) = true <-> (b = 1 \/ b = 2 \/ b = 4 \/ b = 8 \/ b = 16 \/ b = 32)) /\
      os_acc_single_bit6_p (AVal.int b) = aOfBool (AlienNative.os_acc_single_bit6_p (Int64.ofInt b))) /\
    (forall ty : Int, -aFxHalf <= ty -> ty < aFxHalf ->
      (AlienNative.os_acc_single_type_p (Int64.ofInt ty) = true <->
        (ty = 1 \/ ty = 2 \/ ty = 4 \/ ty = 8 \/ ty = 16 \/ ty = 32 \/ ty = 64 \/ ty = 128 \/ ty = 256 \/ ty = 512 \/ ty = 1024 \/ ty = 2048)) /\
      os_acc_single_type_p (AVal.int ty) = aOfBool (AlienNative.os_acc_single_type_p (Int64.ofInt ty))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro id h0 h1
    refine And.intro (by simp (disch := decide) only [AlienNative.os_acc_valid_id_p, aFx61Ge, aFx61Le, ic_i64 h0 h1, ic_lit_toInt, Bool.and_eq_true, decide_eq_true_eq]) ?_
    rw [<- ic_aOf h0 h1]; exact AlienNative.os_acc_valid_id_p_aval_bridge _ (ic_in61 h0 h1)
  . intro ts h0 h1
    refine And.intro (by simp (disch := decide) only [AlienNative.os_acc_valid_ts_p, aFx61Ge, aFx61Le, ic_i64 h0 h1, ic_lit_toInt, Bool.and_eq_true, decide_eq_true_eq]) ?_
    rw [<- ic_aOf h0 h1]; exact AlienNative.os_acc_valid_ts_p_aval_bridge _ (ic_in61 h0 h1)
  . intro b h0 h1
    refine And.intro (by simp (disch := decide) only [AlienNative.os_acc_single_bit6_p, aFx61Eq, ic_i64 h0 h1, ic_lit_toInt, Bool.or_eq_true, decide_eq_true_eq]) ?_
    rw [<- ic_aOf h0 h1]; exact AlienNative.os_acc_single_bit6_p_aval_bridge _ (ic_in61 h0 h1)
  . intro ty h0 h1
    refine And.intro (by simp (disch := decide) only [AlienNative.os_acc_single_type_p, aFx61Eq, ic_i64 h0 h1, ic_lit_toInt, Bool.or_eq_true, decide_eq_true_eq]) ?_
    rw [<- ic_aOf h0 h1]; exact AlienNative.os_acc_single_type_p_aval_bridge _ (ic_in61 h0 h1)

/-- IC4: Extracted `os_acc_valid_masks_p` (both `AlienNative` and `AVal`) holds iff all 8 closed
    capability masks and provenance watermarks lie within their exact intervals. -/
theorem IC4_extracted_valid_masks_p_exact [AValModel] (op ty sk mt fl mc hwm fhwm : Int64)
    (h0 : alienInFix61I64 op) (h1 : alienInFix61I64 ty) (h2 : alienInFix61I64 sk) (h3 : alienInFix61I64 mt)
    (h4 : alienInFix61I64 fl) (h5 : alienInFix61I64 mc) (h6 : alienInFix61I64 hwm) (h7 : alienInFix61I64 fhwm) :
    (AlienNative.os_acc_valid_masks_p op ty sk mt fl mc hwm fhwm = true <->
      ((0 <= op.toInt /\ op.toInt <= 63) /\ (0 <= ty.toInt /\ ty.toInt <= 4095) /\ (0 <= sk.toInt /\ sk.toInt <= 63) /\
       (0 <= mt.toInt /\ mt.toInt <= 7) /\ (0 <= fl.toInt /\ fl.toInt <= 7) /\ (0 <= mc.toInt /\ mc.toInt <= 3) /\
       (0 <= hwm.toInt /\ hwm.toInt <= 4) /\ (0 <= fhwm.toInt /\ fhwm.toInt <= 4))) /\
    os_acc_valid_masks_p (aOfI64 op) (aOfI64 ty) (aOfI64 sk) (aOfI64 mt) (aOfI64 fl) (aOfI64 mc) (aOfI64 hwm) (aOfI64 fhwm) =
      aOfBool (AlienNative.os_acc_valid_masks_p op ty sk mt fl mc hwm fhwm) := by
  refine And.intro ?_ (AlienNative.os_acc_valid_masks_p_aval_bridge op ty sk mt fl mc hwm fhwm h0 h1 h2 h3 h4 h5 h6 h7)
  simp (disch := decide) only [AlienNative.os_acc_valid_masks_p, aFx61Ge, aFx61Le, ic_lit_toInt, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> omega

/-- IC5: Extracted `os_acc_lease_ok` (both `AlienNative` and `AVal`) accepts non-expiring sentinel
    `lease = 0` or `1 <= now <= lease`, rejecting `now > lease` and `now = 0` when `lease > 0`. -/
theorem IC5_extracted_lease_ok_exact_and_fail_closed [AValModel] :
    (forall now le : Int, -aFxHalf <= now -> now < aFxHalf -> -aFxHalf <= le -> le < aFxHalf ->
      (AlienNative.os_acc_lease_ok (Int64.ofInt now) (Int64.ofInt le) = true <->
        (0 <= now /\ now <= 4503599627370495 /\ 0 <= le /\ le <= 4503599627370495 /\ (le = 0 \/ (1 <= now /\ now <= le)))) /\
      os_acc_lease_ok (AVal.int now) (AVal.int le) = aOfBool (AlienNative.os_acc_lease_ok (Int64.ofInt now) (Int64.ofInt le))) /\
    (forall now le : Int, 1 <= le -> le < now -> now < aFxHalf ->
      AlienNative.os_acc_lease_ok (Int64.ofInt now) (Int64.ofInt le) = false /\ os_acc_lease_ok (AVal.int now) (AVal.int le) = AVal.nil) /\
    (forall le : Int, 1 <= le -> le < aFxHalf ->
      AlienNative.os_acc_lease_ok (Int64.ofInt 0) (Int64.ofInt le) = false /\ os_acc_lease_ok (AVal.int 0) (AVal.int le) = AVal.nil) := by
  have hall : forall now le : Int, -aFxHalf <= now -> now < aFxHalf -> -aFxHalf <= le -> le < aFxHalf ->
      (AlienNative.os_acc_lease_ok (Int64.ofInt now) (Int64.ofInt le) = true <->
        (0 <= now /\ now <= 4503599627370495 /\ 0 <= le /\ le <= 4503599627370495 /\ (le = 0 \/ (1 <= now /\ now <= le)))) /\
      os_acc_lease_ok (AVal.int now) (AVal.int le) = aOfBool (AlienNative.os_acc_lease_ok (Int64.ofInt now) (Int64.ofInt le)) := by
    intro now le hn0 hn1 hl0 hl1
    refine And.intro (by simp (disch := decide) only [AlienNative.os_acc_lease_ok, aFx61Ge, aFx61Le, aFx61Eq,
      ic_i64 hn0 hn1, ic_i64 hl0 hl1, ic_lit_toInt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]) ?_
    rw [<- ic_aOf hn0 hn1, <- ic_aOf hl0 hl1]; exact AlienNative.os_acc_lease_ok_aval_bridge _ _ (ic_in61 hn0 hn1) (ic_in61 hl0 hl1)
  refine And.intro hall (And.intro ?_ ?_)
  . intro now le hl1 hgt hnhi; have hs := hall now le (by alien_bounds) hnhi (by alien_bounds) (by alien_bounds)
    have hf : AlienNative.os_acc_lease_ok (Int64.ofInt now) (Int64.ofInt le) = false := Bool.eq_false_iff.mpr fun ht => by have := hs.1.mp ht; omega
    exact And.intro hf (by rw [hs.2, hf]; rfl)
  . intro le hl1 hlhi; have hs := hall 0 le (by alien_bounds) (by alien_bounds) (by alien_bounds) hlhi
    have hf : AlienNative.os_acc_lease_ok (Int64.ofInt 0) (Int64.ofInt le) = false := Bool.eq_false_iff.mpr fun ht => by have := hs.1.mp ht; omega
    exact And.intro hf (by rw [hs.2, hf]; rfl)

/-- IC6: Extracted `os_acc_hop_word` packs 5 liveness booleans into `[0, 31]` (`= 31` iff all 5 hold),
    and `os_acc_chain_alive` (both `AlienNative` and `AVal`) enforces exact 8-hop ancestor liveness. -/
theorem IC6_extracted_hop_word_and_chain_alive_exact [AValModel] :
    (forall p a e g l : Bool, 0 <= (AlienNative.os_acc_hop_word p a e g l).toInt /\
      (AlienNative.os_acc_hop_word p a e g l).toInt <= 31 /\
      ((AlienNative.os_acc_hop_word p a e g l).toInt = 31 <-> (p = true /\ a = true /\ e = true /\ g = true /\ l = true)) /\
      os_acc_hop_word (aOfBool p) (aOfBool a) (aOfBool e) (aOfBool g) (aOfBool l) = aOfI64 (AlienNative.os_acc_hop_word p a e g l)) /\
    (forall (d h0 h1 h2 h3 h4 h5 h6 h7 : Int64),
      alienInFix61I64 d -> alienInFix61I64 h0 -> alienInFix61I64 h1 -> alienInFix61I64 h2 -> alienInFix61I64 h3 ->
      alienInFix61I64 h4 -> alienInFix61I64 h5 -> alienInFix61I64 h6 -> alienInFix61I64 h7 ->
      (AlienNative.os_acc_chain_alive d h0 h1 h2 h3 h4 h5 h6 h7 = true <->
        (0 <= d.toInt /\ d.toInt <= 8 /\
         (h0.toInt = if 0 < d.toInt then 31 else 0) /\ (h1.toInt = if 1 < d.toInt then 31 else 0) /\
         (h2.toInt = if 2 < d.toInt then 31 else 0) /\ (h3.toInt = if 3 < d.toInt then 31 else 0) /\
         (h4.toInt = if 4 < d.toInt then 31 else 0) /\ (h5.toInt = if 5 < d.toInt then 31 else 0) /\
         (h6.toInt = if 6 < d.toInt then 31 else 0) /\ (h7.toInt = if 7 < d.toInt then 31 else 0))) /\
      os_acc_chain_alive (aOfI64 d) (aOfI64 h0) (aOfI64 h1) (aOfI64 h2) (aOfI64 h3) (aOfI64 h4) (aOfI64 h5)
        (aOfI64 h6) (aOfI64 h7) = aOfBool (AlienNative.os_acc_chain_alive d h0 h1 h2 h3 h4 h5 h6 h7)) := by
  refine And.intro ?_ ?_
  . intro p a e g l; refine And.intro ?_ (And.intro ?_ (And.intro ?_ (ic_hop_word_bridge p a e g l)))
    all_goals cases p <;> cases a <;> cases e <;> cases g <;> cases l <;> decide
  . intro d h0 h1 h2 h3 h4 h5 h6 h7 hd hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7
    refine And.intro ?_ (ic_chain_alive_bridge d h0 h1 h2 h3 h4 h5 h6 h7 hd hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7)
    have hhop : forall (i : Int), (0 <= i /\ i <= 4503599627370495) -> forall (h : Int64),
        AlienNative.os_acc_hop_ok d (Int64.ofInt i) h = true <-> (h.toInt = if i < d.toInt then 31 else 0) := by
      intro i hi h; simp (disch := decide) only [AlienNative.os_acc_hop_ok, aFx61Ge, aFx61Le, aFx61Lt, aFx61Eq,
        ic_lit_toInt hi, ic_lit_toInt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      split <;> (constructor <;> intro h' <;> omega)
    simp (disch := decide) only [AlienNative.os_acc_chain_alive, aFx61Ge, aFx61Le, ic_lit_toInt, Bool.and_eq_true, decide_eq_true_eq, hhop]

/-- IC7: Extracted `os_acc_lifecycle_ok` (both `AlienNative` and `AVal`) strictly binds active,
    not-erased, ancestors, `boot_id`, `owner`, `owner_gen`, `obj_epoch`, and `slot_epoch`. -/
theorem IC7_extracted_lifecycle_ok_strict_binding [AValModel]
    (act er anc cb lb co cd cg cgen coe loe cse lse : Int64)
    (h0 : alienInFix61I64 act) (h1 : alienInFix61I64 er) (h2 : alienInFix61I64 anc) (h3 : alienInFix61I64 cb)
    (h4 : alienInFix61I64 lb) (h5 : alienInFix61I64 co) (h6 : alienInFix61I64 cd) (h7 : alienInFix61I64 cg)
    (h8 : alienInFix61I64 cgen) (h9 : alienInFix61I64 coe) (h10 : alienInFix61I64 loe) (h11 : alienInFix61I64 cse)
    (h12 : alienInFix61I64 lse) :
    (AlienNative.os_acc_lifecycle_ok act er anc cb lb co cd cg cgen coe loe cse lse = true <->
      (act.toInt = 1 /\ er.toInt = 0 /\ anc.toInt = 1 /\
       (1 <= cb.toInt /\ cb.toInt <= 4503599627370495 /\ cb.toInt = lb.toInt) /\
       (1 <= co.toInt /\ co.toInt <= 4503599627370495 /\ co.toInt = cd.toInt) /\
       (1 <= cg.toInt /\ cg.toInt <= 4503599627370495 /\ cg.toInt = cgen.toInt) /\
       (1 <= coe.toInt /\ coe.toInt <= 4503599627370495 /\ coe.toInt = loe.toInt) /\
       (1 <= cse.toInt /\ cse.toInt <= 4503599627370495 /\ cse.toInt = lse.toInt))) /\
    os_acc_lifecycle_ok (aOfI64 act) (aOfI64 er) (aOfI64 anc) (aOfI64 cb) (aOfI64 lb) (aOfI64 co) (aOfI64 cd)
      (aOfI64 cg) (aOfI64 cgen) (aOfI64 coe) (aOfI64 loe) (aOfI64 cse) (aOfI64 lse) =
      aOfBool (AlienNative.os_acc_lifecycle_ok act er anc cb lb co cd cg cgen coe loe cse lse) := by
  refine And.intro ?_ (AlienNative.os_acc_lifecycle_ok_aval_bridge act er anc cb lb co cd cg cgen coe loe cse lse h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
  simp (disch := decide) only [AlienNative.os_acc_lifecycle_ok, aFx61Eq, aFx61Ge, aFx61Le, ic_lit_toInt, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> omega

/-- IC8: Extracted `os_acc_stream_chunk_ok` (both `AlienNative` and `AVal`): burned ONESHOT streams
    survive when lease/epochs/scope/non-erased/non-quarantined/ancestors hold; non-ONESHOT dies on
    inactive slot; EVERY stream dies fail-closed on epoch bump, erasure, quarantine, or lease expiry. -/
theorem IC8_extracted_stream_chunk_oneshot_survival_and_kill [AValModel]
    (oe anc os act sep lsep sb lb so cd sg cg soe loe spe lpe sc q now le : Int64)
    (h0 : alienInFix61I64 oe) (h1 : alienInFix61I64 anc) (h2 : alienInFix61I64 os) (h3 : alienInFix61I64 act)
    (h4 : alienInFix61I64 sep) (h5 : alienInFix61I64 lsep) (h6 : alienInFix61I64 sb) (h7 : alienInFix61I64 lb)
    (h8 : alienInFix61I64 so) (h9 : alienInFix61I64 cd) (h10 : alienInFix61I64 sg) (h11 : alienInFix61I64 cg)
    (h12 : alienInFix61I64 soe) (h13 : alienInFix61I64 loe) (h14 : alienInFix61I64 spe) (h15 : alienInFix61I64 lpe)
    (h16 : alienInFix61I64 sc) (h17 : alienInFix61I64 q) (h18 : alienInFix61I64 now) (h19 : alienInFix61I64 le) :
    (AlienNative.os_acc_stream_chunk_ok oe anc os act sep lsep sb lb so cd sg cg soe loe spe lpe sc q now le = true <->
      (AlienNative.os_acc_lease_ok now le = true /\ oe.toInt = 0 /\ anc.toInt = 1 /\
       (os.toInt = 0 \/ os.toInt = 1) /\ (act.toInt = 0 \/ act.toInt = 1) /\ (os.toInt = 1 \/ act.toInt = 1) /\
       sc.toInt = 1 /\ q.toInt = 0 /\
       (1 <= sep.toInt /\ sep.toInt <= 4503599627370495 /\ sep.toInt = lsep.toInt) /\
       (1 <= sb.toInt /\ sb.toInt <= 4503599627370495 /\ sb.toInt = lb.toInt) /\
       (1 <= so.toInt /\ so.toInt <= 4503599627370495 /\ so.toInt = cd.toInt) /\
       (1 <= sg.toInt /\ sg.toInt <= 4503599627370495 /\ sg.toInt = cg.toInt) /\
       (1 <= soe.toInt /\ soe.toInt <= 4503599627370495 /\ soe.toInt = loe.toInt) /\
       (1 <= spe.toInt /\ spe.toInt <= 4503599627370495 /\ spe.toInt = lpe.toInt))) /\
    os_acc_stream_chunk_ok (aOfI64 oe) (aOfI64 anc) (aOfI64 os) (aOfI64 act) (aOfI64 sep) (aOfI64 lsep)
      (aOfI64 sb) (aOfI64 lb) (aOfI64 so) (aOfI64 cd) (aOfI64 sg) (aOfI64 cg) (aOfI64 soe) (aOfI64 loe)
      (aOfI64 spe) (aOfI64 lpe) (aOfI64 sc) (aOfI64 q) (aOfI64 now) (aOfI64 le) =
      aOfBool (AlienNative.os_acc_stream_chunk_ok oe anc os act sep lsep sb lb so cd sg cg soe loe spe lpe sc q now le) /\
    ((Ne sep.toInt lsep.toInt \/ Ne oe.toInt 0 \/ Ne q.toInt 0 \/ Ne anc.toInt 1 \/
      AlienNative.os_acc_lease_ok now le = false \/ (os.toInt = 0 /\ act.toInt = 0)) ->
      AlienNative.os_acc_stream_chunk_ok oe anc os act sep lsep sb lb so cd sg cg soe loe spe lpe sc q now le = false) := by
  have hiff : AlienNative.os_acc_stream_chunk_ok oe anc os act sep lsep sb lb so cd sg cg soe loe spe lpe sc q now le = true <->
      (AlienNative.os_acc_lease_ok now le = true /\ oe.toInt = 0 /\ anc.toInt = 1 /\
       (os.toInt = 0 \/ os.toInt = 1) /\ (act.toInt = 0 \/ act.toInt = 1) /\ (os.toInt = 1 \/ act.toInt = 1) /\
       sc.toInt = 1 /\ q.toInt = 0 /\
       (1 <= sep.toInt /\ sep.toInt <= 4503599627370495 /\ sep.toInt = lsep.toInt) /\
       (1 <= sb.toInt /\ sb.toInt <= 4503599627370495 /\ sb.toInt = lb.toInt) /\
       (1 <= so.toInt /\ so.toInt <= 4503599627370495 /\ so.toInt = cd.toInt) /\
       (1 <= sg.toInt /\ sg.toInt <= 4503599627370495 /\ sg.toInt = cg.toInt) /\
       (1 <= soe.toInt /\ soe.toInt <= 4503599627370495 /\ soe.toInt = loe.toInt) /\
       (1 <= spe.toInt /\ spe.toInt <= 4503599627370495 /\ spe.toInt = lpe.toInt)) := by
    simp (disch := decide) only [AlienNative.os_acc_stream_chunk_ok, aFx61Eq, aFx61Ge, aFx61Le, ic_lit_toInt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact Iff.intro (fun h => And.intro h.1 (by have := h.2; omega)) (fun h => And.intro h.1 (by have := h.2; omega))
  refine And.intro hiff (And.intro (ic_stream_chunk_bridge oe anc os act sep lsep sb lb so cd sg cg soe loe spe lpe sc q now le h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19) ?_)
  intro hkill; apply Bool.eq_false_iff.mpr; intro ht; have hk := hiff.mp ht
  rcases hkill with hsep | hoe | hq | hanc | hle | hboth
  . exact hsep hk.2.2.2.2.2.2.2.2.1.2.2
  . exact hoe hk.2.1
  . exact hq hk.2.2.2.2.2.2.2.1
  . exact hanc hk.2.2.1
  . rw [hle] at hk; cases hk.1
  . have := hboth.1; have := hboth.2; omega

/-- IC9: Extracted `os_acc_obj_target_ok` and `space_admin_principal_p` (both `AlienNative` and
    `AVal`): object targets require valid ID, single type bit in `{2^0..2^11}`, and type-mask
    containment; Space admin principals are strictly owner or supervisors 1/2. -/
theorem IC9_extracted_obj_target_and_space_admin_exact [AValModel] :
    (forall tid ct ot : Int, -aFxHalf <= tid -> tid < aFxHalf -> 0 <= ct -> ct <= 4095 -> -aFxHalf <= ot -> ot < aFxHalf ->
      (AlienNative.os_acc_obj_target_ok (Int64.ofInt tid) (Int64.ofInt ct) (Int64.ofInt ot) = true <->
        (1 <= tid /\ tid <= 4503599627370495 /\ AlienNative.os_acc_single_type_p (Int64.ofInt ot) = true /\
         (ct.toNat &&& ot.toNat) = ot.toNat)) /\
      os_acc_obj_target_ok (AVal.int tid) (AVal.int ct) (AVal.int ot) =
        aOfBool (AlienNative.os_acc_obj_target_ok (Int64.ofInt tid) (Int64.ofInt ct) (Int64.ofInt ot))) /\
    (forall cd ow : Int, -aFxHalf <= cd -> cd < aFxHalf -> -aFxHalf <= ow -> ow < aFxHalf ->
      (AlienNative.space_admin_principal_p (Int64.ofInt cd) (Int64.ofInt ow) = true <-> (cd = ow \/ cd = 1 \/ cd = 2)) /\
      space_admin_principal_p (AVal.int cd) (AVal.int ow) = aOfBool (AlienNative.space_admin_principal_p (Int64.ofInt cd) (Int64.ofInt ow))) := by
  refine And.intro ?_ ?_
  . intro tid ct ot ht0 ht1 hc0 hc1 ho0 ho1
    refine And.intro ?_ (by rw [<- ic_aOf ht0 ht1, <- ic_aOf (by alien_bounds) (by alien_bounds), <- ic_aOf ho0 ho1]
                            exact AlienNative.os_acc_obj_target_ok_aval_bridge _ _ _ (ic_in61 ht0 ht1) (ic_in61 (by alien_bounds) (by alien_bounds)) (ic_in61 ho0 ho1))
    simp (disch := decide) only [AlienNative.os_acc_obj_target_ok, AlienNative.os_acc_single_type_p, aFx61Ge, aFx61Le, aFx61Eq,
      ic_i64 ht0 ht1, ic_i64 ho0 ho1, ic_lit_toInt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    . intro h; have hty := h.2.2.1; have hand := h.2.2.2
      have ho_pos : 0 <= ot := by rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rw [ic_fx61And_nn hc0 (by alien_bounds) ho_pos ho1, Int.ofNat_eq_natCast] at hand
      exact And.intro (by have := h.1; omega) (And.intro h.2.1 (And.intro hty (by omega)))
    . intro h; have hty := h.2.2.1; have hand := h.2.2.2
      have ho_pos : 0 <= ot := by rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      refine And.intro (by have := h.1; omega) (And.intro h.2.1 (And.intro hty ?_))
      rw [ic_fx61And_nn hc0 (by alien_bounds) ho_pos ho1, hand, Int.ofNat_eq_natCast]; omega
  . intro cd ow hc0 hc1 ho0 ho1
    refine And.intro (by simp (disch := decide) only [AlienNative.space_admin_principal_p, aFx61Eq, ic_i64 hc0 hc1, ic_i64 ho0 ho1, ic_lit_toInt, Bool.or_eq_true, decide_eq_true_eq]) ?_
    rw [<- ic_aOf hc0 hc1, <- ic_aOf ho0 ho1]; exact AlienNative.space_admin_principal_p_aval_bridge _ _ (ic_in61 hc0 hc1) (ic_in61 ho0 ho1)

/-- IC10: Extracted `os_acc_derive_confine_ok` (both `AlienNative` and `AVal`) enforces `c_meta = 0`
    on every flagged or untrusted child, and for untrusted targets (`1`) mandates `UNTRUSTED`,
    forbids `NET-EXTERNAL`/`AI-AGENT`, requires `ONESHOT` for mutations and `SCOPED-OBJ` for `WRITE|DELETE`. -/
theorem IC10_extracted_derive_confine_ok_untrusted_isolation [AValModel] (tu fl mt sk op : Int)
    (htu0 : -aFxHalf <= tu) (htu1 : tu < aFxHalf) (hfl0 : 0 <= fl) (hfl1 : fl <= 7)
    (hmt0 : 0 <= mt) (hmt1 : mt <= 7) (hsk0 : 0 <= sk) (hsk1 : sk <= 63) (hop0 : 0 <= op) (hop1 : op <= 63) :
    (AlienNative.os_acc_derive_confine_ok (Int64.ofInt tu) (Int64.ofInt fl) (Int64.ofInt mt) (Int64.ofInt sk) (Int64.ofInt op) = true <->
      ((tu = 0 \/ tu = 1) /\ ((tu = 0 /\ fl = 0) \/ mt = 0) /\
       (tu = 0 \/ ((sk.toNat &&& 16) = 0 /\ (sk.toNat &&& 32) = 0 /\ (fl.toNat &&& 4) = 4 /\
          ((op.toNat &&& 14) = 0 \/ (fl.toNat &&& 1) = 1) /\ ((op.toNat &&& 10) = 0 \/ (fl.toNat &&& 2) = 2))))) /\
    os_acc_derive_confine_ok (AVal.int tu) (AVal.int fl) (AVal.int mt) (AVal.int sk) (AVal.int op) =
      aOfBool (AlienNative.os_acc_derive_confine_ok (Int64.ofInt tu) (Int64.ofInt fl) (Int64.ofInt mt) (Int64.ofInt sk) (Int64.ofInt op)) := by
  refine And.intro ?_ ?_
  . simp (disch := decide) only [AlienNative.os_acc_derive_confine_ok, aFx61Eq, ic_i64 htu0 htu1,
      ic_i64 (n := fl) (by alien_bounds) (by alien_bounds), ic_i64 (n := mt) (by alien_bounds) (by alien_bounds), ic_lit_toInt,
      ic_fx61And_nn hsk0 (by alien_bounds) (b := 16) (by omega) (by alien_bounds),
      ic_fx61And_nn hsk0 (by alien_bounds) (b := 32) (by omega) (by alien_bounds),
      ic_fx61And_nn hfl0 (by alien_bounds) (b := 4) (by omega) (by alien_bounds),
      ic_fx61And_nn hop0 (by alien_bounds) (b := 14) (by omega) (by alien_bounds),
      ic_fx61And_nn hfl0 (by alien_bounds) (b := 1) (by omega) (by alien_bounds),
      ic_fx61And_nn hop0 (by alien_bounds) (b := 10) (by omega) (by alien_bounds),
      ic_fx61And_nn hfl0 (by alien_bounds) (b := 2) (by omega) (by alien_bounds),
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]
    have h16 : (16 : Int).toNat = 16 := rfl; have h32 : (32 : Int).toNat = 32 := rfl; have h4 : (4 : Int).toNat = 4 := rfl
    have h14 : (14 : Int).toNat = 14 := rfl; have h1 : (1 : Int).toNat = 1 := rfl; have h10 : (10 : Int).toNat = 10 := rfl
    have h2 : (2 : Int).toNat = 2 := rfl
    simp only [h16, h32, h4, h14, h1, h10, h2]; constructor <;> intro h <;> omega
  . rw [<- ic_aOf htu0 htu1, <- ic_aOf (n := fl) (by alien_bounds) (by alien_bounds),
        <- ic_aOf (n := mt) (by alien_bounds) (by alien_bounds), <- ic_aOf (n := sk) (by alien_bounds) (by alien_bounds),
        <- ic_aOf (n := op) (by alien_bounds) (by alien_bounds)]
    exact AlienNative.os_acc_derive_confine_ok_aval_bridge _ _ _ _ _ (ic_in61 htu0 htu1)
      (ic_in61 (by alien_bounds) (by alien_bounds)) (ic_in61 (by alien_bounds) (by alien_bounds))
      (ic_in61 (by alien_bounds) (by alien_bounds)) (ic_in61 (by alien_bounds) (by alien_bounds))

/-- IC11: Extracted `os_acc_untrusted_grant_ok` (both `AlienNative` and `AVal`) restricts untrusted
    root/boot grants to `UNTRUSTED` flag set, `meta = 0`, zero `NET-EXTERNAL|AI-AGENT`, and zero mutations. -/
theorem IC11_extracted_untrusted_grant_ok_boot_confinement [AValModel] (u : Bool) (op sk mt fl : Int)
    (hop0 : 0 <= op) (hop1 : op <= 63) (hsk0 : 0 <= sk) (hsk1 : sk <= 63)
    (hmt0 : 0 <= mt) (hmt1 : mt <= 7) (hfl0 : 0 <= fl) (hfl1 : fl <= 7) :
    (AlienNative.os_acc_untrusted_grant_ok u (Int64.ofInt op) (Int64.ofInt sk) (Int64.ofInt mt) (Int64.ofInt fl) = true <->
      (u = false \/ ((fl.toNat &&& 4) = 4 /\ mt = 0 /\ (sk.toNat &&& 48) = 0 /\ (op.toNat &&& 14) = 0))) /\
    os_acc_untrusted_grant_ok (aOfBool u) (AVal.int op) (AVal.int sk) (AVal.int mt) (AVal.int fl) =
      aOfBool (AlienNative.os_acc_untrusted_grant_ok u (Int64.ofInt op) (Int64.ofInt sk) (Int64.ofInt mt) (Int64.ofInt fl)) := by
  refine And.intro ?_ ?_
  . simp (disch := decide) only [AlienNative.os_acc_untrusted_grant_ok, aFx61Eq,
      ic_i64 (n := mt) (by alien_bounds) (by alien_bounds), ic_lit_toInt,
      ic_fx61And_nn hfl0 (by alien_bounds) (b := 4) (by omega) (by alien_bounds),
      ic_fx61And_nn hsk0 (by alien_bounds) (b := 48) (by omega) (by alien_bounds),
      ic_fx61And_nn hop0 (by alien_bounds) (b := 14) (by omega) (by alien_bounds),
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Int.ofNat_eq_natCast]
    have h4 : (4 : Int).toNat = 4 := rfl; have h48 : (48 : Int).toNat = 48 := rfl; have h14 : (14 : Int).toNat = 14 := rfl
    simp only [h4, h48, h14]; cases u <;> simp <;> omega
  . rw [<- ic_aOf (n := op) (by alien_bounds) (by alien_bounds), <- ic_aOf (n := sk) (by alien_bounds) (by alien_bounds),
        <- ic_aOf (n := mt) (by alien_bounds) (by alien_bounds), <- ic_aOf (n := fl) (by alien_bounds) (by alien_bounds)]
    exact ic_untrusted_grant_bridge u _ _ _ _ (ic_in61 (by alien_bounds) (by alien_bounds))
      (ic_in61 (by alien_bounds) (by alien_bounds)) (ic_in61 (by alien_bounds) (by alien_bounds)) (ic_in61 (by alien_bounds) (by alien_bounds))

/-- IC12: Extracted `os_acc_hwm_unpack` fails closed to `AVal.nil` for `-1`, negatives, and `>= 16384`,
    and losslessly unpacks `hwm + fhwm * 16 + sinks * 256` (`hwm, fhwm in [0,4]`, `sinks in [0,63]`). -/
theorem IC12_extracted_hwm_unpack_roundtrip_and_fail_closed [AValModel] :
    (forall p : Int, -aFxHalf <= p -> p < aFxHalf -> (p < 0 \/ 16384 <= p) -> os_acc_hwm_unpack (AVal.int p) = AVal.nil) /\
    (forall hwm fhwm sinks : Int, 0 <= hwm -> hwm <= 4 -> 0 <= fhwm -> fhwm <= 4 -> 0 <= sinks -> sinks <= 63 ->
      os_acc_hwm_unpack (AVal.int (hwm + fhwm * 16 + sinks * 256)) = AVal.vec [AVal.int hwm, AVal.int fhwm, AVal.int sinks]) := by
  have hf0 : aIsFix 0 = true := by decide
  have hf4 : aIsFix 4 = true := by decide
  have hf8 : aIsFix 8 = true := by decide
  have hf15 : aIsFix 15 = true := by decide
  have hf16 : aIsFix 16384 = true := by decide
  refine And.intro ?_ ?_
  . intro p hp0 hp1 hout; unfold os_acc_hwm_unpack
    simp only [alien_in61_of_bounds (And.intro hp0 hp1), aGuard, ite_true, aFxLt, aFxGe, alien_isFix_of_bounds (And.intro hp0 hp1), hf0, hf16, Bool.and_self]
    rcases hout with hlt | hge
    . simp [hlt, aBool, aTruth, aIsOpt, aGuardTy]
    . have hnl : Not (p < 0) := by omega
      simp [hnl, hge, aBool, aTruth, aIsOpt, aGuardTy]
  . intro hwm fhwm sinks hh0 hh1 hfw0 hfw1 hs0 hs1
    let p : Int := hwm + fhwm * 16 + sinks * 256
    have hp_lo : 0 <= p := by omega
    have hfxp : alienInFix61 p := by unfold alienInFix61 aFxHalf; omega
    have h_and15 : aFxAndInt p 15 = hwm := by
      rw [ic_fxAnd_nn hp_lo (by unfold aFxHalf; omega) (by omega) (by unfold aFxHalf; omega)]
      have hm : (p.toNat &&& (15 : Int).toNat) = p.toNat % 16 := by simpa using Nat.and_two_pow_sub_one_eq_mod p.toNat 4
      rw [hm, Int.ofNat_eq_natCast]; omega
    have h_shr4 : aFxShrInt p 4 = fhwm + sinks * 16 := by
      have h4 : aFxWrap 4 = 4 := by decide
      have hm4 : Int.emod 4 64 = 4 := by decide
      have hpow : ((2 : Int) ^ (4 : Int).toNat) = 16 := by decide
      simp only [aFxShrInt, h4, hm4, alien_fxWrap_of_bounds hfxp]; rw [hpow, Int.fdiv_eq_ediv_of_nonneg p (by decide)]
      have hd : p / 16 = fhwm + sinks * 16 := by omega
      rw [hd]; exact alien_fxWrap_of_bounds (by unfold alienInFix61 aFxHalf; omega)
    have h_fhwm : aFxAndInt (fhwm + sinks * 16) 15 = fhwm := by
      rw [ic_fxAnd_nn (by omega) (by unfold aFxHalf; omega) (by omega) (by unfold aFxHalf; omega)]
      have hm : ((fhwm + sinks * 16).toNat &&& (15 : Int).toNat) = (fhwm + sinks * 16).toNat % 16 := by
        simpa using Nat.and_two_pow_sub_one_eq_mod (fhwm + sinks * 16).toNat 4
      rw [hm, Int.ofNat_eq_natCast]; omega
    have h_shr8 : aFxShrInt p 8 = sinks := by
      have h8 : aFxWrap 8 = 8 := by decide
      have hm8 : Int.emod 8 64 = 8 := by decide
      have hpow : ((2 : Int) ^ (8 : Int).toNat) = 256 := by decide
      simp only [aFxShrInt, h8, hm8, alien_fxWrap_of_bounds hfxp]; rw [hpow, Int.fdiv_eq_ediv_of_nonneg p (by decide)]
      have hd : p / 256 = sinks := by omega
      rw [hd]; exact alien_fxWrap_of_bounds (by unfold alienInFix61 aFxHalf; omega)
    have hfx_mid : aIsFix (fhwm + sinks * 16) = true := alien_isFix_of_bounds (by unfold alienInFix61 aFxHalf; omega)
    have hnl : Not (p < 0) := by omega
    have hng : Not (p >= 16384) := by omega
    change os_acc_hwm_unpack (AVal.int p) = AVal.vec [AVal.int hwm, AVal.int fhwm, AVal.int sinks]
    unfold os_acc_hwm_unpack
    simp only [alien_in61_of_bounds hfxp, aGuard, ite_true, aFxLt, aFxGe, aFxAnd, aFxShr, alien_isFix_of_bounds hfxp,
      hf0, hf4, hf8, hf15, hf16, Bool.and_self, hnl, hng, decide_false, aBool, aTruth, Bool.false_eq_true, ite_false,
      h_and15, h_shr4, h_shr8, hfx_mid, h_fhwm, aIsOpt, aIsVec, aGuardTy]

/-- IC13: Extracted `lib/os/ref_ipc.aln` `rev_onto` equals `acc.reverse ++ xs` over BOTH
    `AlienNative.rev_onto` and fuel-indexed `AVal` `rev_onto`, with exact `aOfList aOfI64` bridge. -/
theorem IC13_extracted_rev_onto_reverse_append_and_bridge [AValModel] :
    (forall acc xs : List Int64, AlienNative.rev_onto acc xs = acc.reverse ++ xs) /\
    (forall (acc xs : List Int) (fuel : Nat), acc.length + 1 <= fuel ->
      rev_onto fuel (aOfIntList acc) (aOfIntList xs) = aOfIntList (acc.reverse ++ xs)) /\
    (forall (acc xs : List Int64) (fuel : Nat), acc.length + 1 <= fuel ->
      rev_onto fuel (aOfList aOfI64 acc) (aOfList aOfI64 xs) = aOfList aOfI64 (AlienNative.rev_onto acc xs)) := by
  refine And.intro ic_rev_onto_native (And.intro ic_rev_onto_aval ?_)
  intro acc xs fuel hfuel
  have hemb : forall l : List Int64, aOfList aOfI64 l = aOfIntList (l.map Int64.toInt) := fun l => by simp only [aOfList, aOfIntList, List.map_map]; rfl
  rw [hemb acc, hemb xs, ic_rev_onto_native, hemb (acc.reverse ++ xs),
      ic_rev_onto_aval (acc.map Int64.toInt) (xs.map Int64.toInt) fuel (by simpa using hfuel), List.map_append, List.map_reverse]

/-- IC14: Extracted `lib/os/ref_ipc.aln` `evq_ins` on any fix61 strictly ascending eviction queue
    preserves strict ascending order, exact set membership, and idempotence on duplicates. -/
theorem IC14_extracted_evq_ins_preserves_strict_asc_mem_and_idempotent [AValModel]
    (xs : List Int) (n : Int) (fuel : Nat) (hxs : AllFix61 xs) (hn : alienInFix61 n)
    (hs : StrictAsc xs) (hfuel : 2 * xs.length + 2 <= fuel) :
    Exists (fun ys : List Int => evq_ins fuel (aOfIntList xs) (AVal.int n) AVal.nil = aOfIntList ys /\
      StrictAsc ys /\ (forall z : Int, Membership.mem ys z <-> (z = n \/ Membership.mem xs z)) /\
      (Membership.mem xs n -> ys = xs)) := by
  refine Exists.intro (listInsSpec xs n) (And.intro ?_ (And.intro (ic_listInsSpec_strictAsc xs n hs)
    (And.intro (ic_listInsSpec_mem xs n) (ic_listInsSpec_idemp xs n hs))))
  simpa [aOfIntList, aList] using ic_evq_ins_aval xs [] n fuel hxs hn (by simpa using hfuel)

/-- IC15: Extracted `lib/os/ref_ipc.aln` `evq_merge` preserves strict ascending order, exact set
    union, and idempotence on `a = b`; and every `os_acc_lifecycle_ok`-accepted `(obj_epoch, active)`
    embeds faithfully into `AlienOS.cap_pack` / `cap_active` / `cap_epoch` / `cap_rights`. -/
theorem IC15_extracted_evq_merge_union_and_model_bridge [AValModel] :
    (forall (a b : List Int) (fuel : Nat), AllFix61 a -> AllFix61 b -> StrictAsc a -> StrictAsc b ->
      2 * (a.length + b.length) + 2 <= fuel ->
      Exists (fun ys : List Int => evq_merge fuel (aOfIntList a) (aOfIntList b) AVal.nil = aOfIntList ys /\
        StrictAsc ys /\ (forall z : Int, Membership.mem ys z <-> (Membership.mem a z \/ Membership.mem b z)) /\
        (a = b -> ys = a))) /\
    (forall (oid : ObjId) (rights : Rights) (ep : Int) (act er anc cb lb co cd cg cgen cse lse : Int64),
      alienInFix61I64 act -> alienInFix61I64 er -> alienInFix61I64 anc -> alienInFix61I64 cb -> alienInFix61I64 lb ->
      alienInFix61I64 co -> alienInFix61I64 cd -> alienInFix61I64 cg -> alienInFix61I64 cgen ->
      alienInFix61I64 cse -> alienInFix61I64 lse -> 1 <= ep -> ep < 2147483648 ->
      AlienNative.os_acc_lifecycle_ok act er anc cb lb co cd cg cgen (Int64.ofInt ep) (Int64.ofInt ep) cse lse = true ->
      let epv : Epoch := BitVec.ofNat 31 ep.toNat; let w : CapWord := cap_pack oid rights epv (act.toInt == 1)
      cap_active w = true /\ cap_epoch w = epv /\ cap_rights w = rights /\ epv.toNat = ep.toNat) := by
  refine And.intro ?_ ?_
  . intro a b fuel ha hb hsa hsb hfuel
    refine Exists.intro (listMergeSpec a b) (And.intro ?_ (And.intro (ic_listMergeSpec_strictAsc a b hsa hsb)
      (And.intro (ic_listMergeSpec_mem a b) (fun heq => by subst heq; exact ic_listMergeSpec_self a))))
    simpa [aOfIntList, aList] using ic_evq_merge_aval a b [] fuel ha hb (by simpa using hfuel)
  . intro oid rights ep act er anc cb lb co cd cg cgen cse lse h0 h1 h2 h3 h4 h5 h6 h7 h8 h11 h12 hep1 hep2 hok
    have hfx_ep := ic_in61 (n := ep) (by alien_bounds) (by alien_bounds)
    have hspec := (IC7_extracted_lifecycle_ok_strict_binding act er anc cb lb co cd cg cgen
      (Int64.ofInt ep) (Int64.ofInt ep) cse lse h0 h1 h2 h3 h4 h5 h6 h7 h8 hfx_ep hfx_ep h11 h12).1.mp hok
    have hact : (act.toInt == 1) = true := by simp [hspec.1]
    simp only [hact]
    refine And.intro (by unfold cap_active cap_pack CAP_MASK_ACTIVE; simp) (And.intro ?_ (And.intro
      (by unfold cap_rights cap_pack CAP_MASK_ACTIVE; apply BitVec.eq_of_getElem_eq; intro i hi; simp)
      (by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))))
    unfold cap_epoch cap_pack; apply BitVec.eq_of_getElem_eq; intro i hi
    have hmask := ic_cap_mask_active_bit_false (Fin.mk i hi)
    have hge8 : Not (32 + i < 8) := by omega
    have hge32 : Not (32 + i < 32) := by omega
    have hlt64 : 32 + i < 64 := by omega
    have hi64 : i < 64 := by omega
    have hrr := ic_bv_getLsbD_ge rights (k := 32 + i) (by omega)
    have hoo := ic_bv_getLsbD_ge oid (k := 32 + i - 8) (by omega)
    have hep_eq : (BitVec.ofNat 31 ep.toNat).getLsbD i = (BitVec.ofNat 31 ep.toNat)[i] := BitVec.getLsbD_eq_getElem hi
    simp [hmask, hge8, hge32, hlt64, hi64, hrr, hoo, hep_eq]

end OsIpcCapTypedProofs

#print axioms OsIpcCapTypedProofs.IC1_extracted_bounds_and_lattice_constants_exact
#print axioms OsIpcCapTypedProofs.IC2_extracted_op_sink_meta_flag_bitmasks_disjoint_and_cover
#print axioms OsIpcCapTypedProofs.IC3_extracted_valid_id_ts_single_bit_exact
#print axioms OsIpcCapTypedProofs.IC4_extracted_valid_masks_p_exact
#print axioms OsIpcCapTypedProofs.IC5_extracted_lease_ok_exact_and_fail_closed
#print axioms OsIpcCapTypedProofs.IC6_extracted_hop_word_and_chain_alive_exact
#print axioms OsIpcCapTypedProofs.IC7_extracted_lifecycle_ok_strict_binding
#print axioms OsIpcCapTypedProofs.IC8_extracted_stream_chunk_oneshot_survival_and_kill
#print axioms OsIpcCapTypedProofs.IC9_extracted_obj_target_and_space_admin_exact
#print axioms OsIpcCapTypedProofs.IC10_extracted_derive_confine_ok_untrusted_isolation
#print axioms OsIpcCapTypedProofs.IC11_extracted_untrusted_grant_ok_boot_confinement
#print axioms OsIpcCapTypedProofs.IC12_extracted_hwm_unpack_roundtrip_and_fail_closed
#print axioms OsIpcCapTypedProofs.IC13_extracted_rev_onto_reverse_append_and_bridge
#print axioms OsIpcCapTypedProofs.IC14_extracted_evq_ins_preserves_strict_asc_mem_and_idempotent
#print axioms OsIpcCapTypedProofs.IC15_extracted_evq_merge_union_and_model_bridge
