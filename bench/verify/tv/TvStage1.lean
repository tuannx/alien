/-
  TvStage1.lean -- Verified Stage 1 Translation Validation Checker (AIR-H -> AIR-L)

  Zero sorry, standard Lean axioms only (propext, Classical.choice, Quot.sound),
  zero native_decide, Init-only.

  Verifies AIR-H -> AIR-L lowering & optimization (`-O1` / `-O2`) via full
  cutpoint-based acyclic CFG symbolic decision-tree simulation (`SymTree`):
  - Multi-block dominator-tree SSA (`jmp` and `br` edge args),
  - Exact `h.check` -> `ite ((v &&& 7) == tag) cont (.trap .tagFail)` expansion,
  - Exact `h.str.byte` negative-index normalizing lowering,
  - Low-3-zero branch-fact algebra (`(x >>> 3) * (c <<< 3) = x * c`),
  - Witness-guided non-recursive function inlining (`bindSymTree`),
  - CFG-aware exclusive ownership (`checkFnOwnership`) & direct-only scope,
  - Complete two-way soundness theorem `checkStage1Mod_eval_eq` & `checkStage1Mod_sound`
    preserving BOTH finite return/trap observations AND non-vacuous divergence!
-/

import TvSemantics

namespace AlienTV

/-- Per-function Stage 1 witness data (untrusted; every cutpoint and inline is independently verified!). -/
structure Stage1FnWitness where
  fnName : String
  cutpoints : List (BlockId × BlockId) := []
  inlinedCallees : List String := []
  maxDepth : Nat := 32
  deriving Repr, BEq, DecidableEq

/-- Untrusted witness entry for a compiler-split unchecked fixnum worker (e.g. `<fn>__fx`),
    whose owner link, fixnum parameter preconditions, and call-site invariants are all
    independently machine-checked by `checkStage1Mod`. -/
structure Stage1FxWorker where
  workerName : String
  ownerName : String
  fixParams : List Nat := []
  deriving Repr, BEq, DecidableEq

/-- Module-level Stage 1 witness. -/
structure Stage1Witness where
  fnNames : List String := []
  fnWits : List Stage1FnWitness := []
  fxWorkers : List Stage1FxWorker := []
  deriving Repr, BEq, DecidableEq

/-- O(B log B) `NatMap`-backed automatic loop-back-edge cutpoint discovery. -/
def collectBackEdgeTargets (blks : List AirBlk) : List BlockId :=
  let rec go (seen accM : NatMap Unit) (acc : List BlockId) : List AirBlk → List BlockId
    | [] => acc
    | b :: rest =>
        let seen' := seen.insert b.blkId ()
        let addIf (t : BlockId) (p : NatMap Unit × List BlockId) : NatMap Unit × List BlockId :=
          match seen'.find? t, p.1.find? t with
          | some _, none => (p.1.insert t (), t :: p.2)
          | _, _ => p
        let (accM', acc') :=
          match b.term with
          | .jmp t _ => addIf t (accM, acc)
          | .br _ tb fb _ _ => addIf fb (addIf tb (accM, acc))
          | _ => (accM, acc)
        go seen' accM' acc' rest
  go .empty .empty [] blks

/-- O(C log C) `NatMap`-backed bijectivity check via `varsDistinct`. -/
def pairsBijective (cps : List (BlockId × BlockId)) : Bool :=
  varsDistinct (cps.map Prod.fst) && varsDistinct (cps.map Prod.snd)

private theorem pairsBijective_cons (a b : BlockId) (rest : List (BlockId × BlockId))
    (h : pairsBijective ((a, b) :: rest) = true) :
    rest.any (fun p => p.1 == a || p.2 == b) = false ∧ pairsBijective rest = true := by
  simp only [pairsBijective, List.map_cons, Bool.and_eq_true] at h ⊢
  obtain ⟨ha, hd1⟩ := varsDistinct_cons a (rest.map Prod.fst) h.1
  obtain ⟨hb, hd2⟩ := varsDistinct_cons b (rest.map Prod.snd) h.2
  refine ⟨?_, hd1, hd2⟩
  clear h hd1 hd2
  induction rest with | nil => rfl | cons p ps ih =>
      simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at ha hb
      simp only [List.any_cons, Bool.or_eq_false_iff]; have h1 : (p.1 == a) = false := by
        cases hpa : (p.1 == a) with | false => rfl | true => have := beq_iff_eq.mp hpa; subst this; simp at ha
      have h2 : (p.2 == b) = false := by
        cases hpb : (p.2 == b) with | false => rfl | true => have := beq_iff_eq.mp hpb; subst this; simp at hb
      exact ⟨⟨h1, h2⟩, ih ha.2 hb.2⟩

/-! ### Verified Fixnum-Worker Call Normalization & Deterministic Base-Case Leaf Bypass -/

private theorem tvStrMap_find?_insert_eq {α : Type} (m : TvStrMap α) (k q : String) (v : α) :
    (m.insert k v).find? q = if q == k then some v else m.find? q := by
  simp only [TvStrMap.insert, TvStrMap.find?, NatMap.find?_insert]
  by_cases hqk : q = k
  · subst hqk; simp
  . have hqkb : (q == k) = false := beq_false_of_ne hqk; simp only [hqkb, Bool.false_eq_true, ite_false]
    by_cases hh : (tvStrHash10 q == tvStrHash10 k) = true
    . simp only [hh, ite_true]; have hheq : tvStrHash10 q = tvStrHash10 k := beq_iff_eq.mp hh
      rw [<- hheq]; cases hm : m.buckets.find? (tvStrHash10 q) with
      | none => have hkq : (k == q) = false := beq_false_of_ne (Ne.symm hqk); simp [Option.getD, hkq] | some ps =>
          simp only [Option.getD_some, List.find?_cons]; have hkq : (k == q) = false := beq_false_of_ne (Ne.symm hqk)
          simp only [hkq]; have hfilt : (ps.filter (fun p => p.1 != k)).find? (fun p => p.1 == q) =
              ps.find? (fun p => p.1 == q) := by
            clear hm
            induction ps with | nil => rfl | cons p rest ih =>
                simp only [List.filter_cons, List.find?_cons]; by_cases hpk : p.1 = k
                · have hpq : (p.1 == q) = false := by rw [hpk]; exact hkq
                  have hpkb : (p.1 != k) = false := by simp [hpk]
                  simp [hpkb, hpq, ih]
                . have hpkb : (p.1 != k) = true := bne_iff_ne.mpr hpk; simp only [hpkb, ite_true, List.find?_cons]
                  cases (p.1 == q) <;> simp [ih]
          rw [hfilt]
    . have hhf : (tvStrHash10 q == tvStrHash10 k) = false := Bool.eq_false_iff.mpr hh; simp [hhf]

def buildFxWorkerMap : List Stage1FxWorker → TvStrMap Stage1FxWorker
  | [] => {}
  | w :: rest => (buildFxWorkerMap rest).insert w.workerName w

private theorem buildFxWorkerMap_find? (ws : List Stage1FxWorker) (nm : String) :
    (buildFxWorkerMap ws).find? nm = ws.find? (fun w => w.workerName == nm) := by
  induction ws with | nil => rfl | cons w rest ih =>
      simp only [buildFxWorkerMap, tvStrMap_find?_insert_eq, List.find?_cons]; by_cases h : nm = w.workerName
      · subst h; simp
      · have h1 : (nm == w.workerName) = false := beq_false_of_ne h
        have h2 : (w.workerName == nm) = false := beq_false_of_ne (Ne.symm h); simp [h1, h2, ih]

private def Low3Args (fixParams : List Nat) (args : List Int64) : Prop :=
  ∀ i, i ∈ fixParams → ∃ v, args[i]? = some v ∧ (v &&& 7) = 0

private def exprFreshEffs (effIdx : Nat) : SymExpr → Bool
  | .const _ => true
  | .slot _ => true
  | .eff j => j < effIdx
  | .un _ a => exprFreshEffs effIdx a
  | .bin _ a b => exprFreshEffs effIdx a && exprFreshEffs effIdx b
  | .select c t f => exprFreshEffs effIdx c && exprFreshEffs effIdx t && exprFreshEffs effIdx f

private theorem exprFreshEffs_sound (effIdx : Nat) : ∀ e, exprFreshEffs effIdx e = true → FreshEffs effIdx e
  | .const _, _ => trivial
  | .slot _, _ => trivial
  | .eff j, h => by simpa [exprFreshEffs, FreshEffs] using h
  | .un _ a, h => exprFreshEffs_sound effIdx a h
  | .bin _ a b, h => by
      simp only [exprFreshEffs, Bool.and_eq_true] at h
      exact ⟨exprFreshEffs_sound effIdx a h.1, exprFreshEffs_sound effIdx b h.2⟩
  | .select c t f, h => by
      simp only [exprFreshEffs, Bool.and_eq_true] at h
      exact ⟨exprFreshEffs_sound effIdx c h.1.1, exprFreshEffs_sound effIdx t h.1.2, exprFreshEffs_sound effIdx f h.2⟩

private def exprDefined (nParams effIdx : Nat) : SymExpr → Bool
  | .const _ => true
  | .slot i => i < nParams
  | .eff j => j < effIdx
  | .un _ a => exprDefined nParams effIdx a
  | .bin _ a b => exprDefined nParams effIdx a && exprDefined nParams effIdx b
  | .select c t f => exprDefined nParams effIdx c && exprDefined nParams effIdx t && exprDefined nParams effIdx f

private theorem exprDefined_fresh (nParams effIdx : Nat) : ∀ e, exprDefined nParams effIdx e = true → FreshEffs effIdx e
  | .const _, _ => trivial
  | .slot _, _ => trivial
  | .eff j, h => by simpa [exprDefined, FreshEffs] using h
  | .un _ a, h => exprDefined_fresh nParams effIdx a h
  | .bin _ a b, h => by
      simp only [exprDefined, Bool.and_eq_true] at h
      exact ⟨exprDefined_fresh nParams effIdx a h.1, exprDefined_fresh nParams effIdx b h.2⟩
  | .select c t f, h => by
      simp only [exprDefined, Bool.and_eq_true] at h
      exact ⟨exprDefined_fresh nParams effIdx c h.1.1, exprDefined_fresh nParams effIdx t h.1.2, exprDefined_fresh nParams effIdx f h.2⟩

private theorem exprDefined_eval (slots effEnv : Nat → Option Int64) (nParams effIdx : Nat)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (he : ∀ j, j < effIdx → (effEnv j).isSome = true) :
    ∀ e, exprDefined nParams effIdx e = true → ∃ v, evalSym slots effEnv e = some v
  | .const k, _ => ⟨k, rfl⟩
  | .slot i, h => by
      have hi : i < nParams := by simpa [exprDefined] using h
      have hsi := hs i hi
      cases hsv : slots i with
      | none => simp [hsv] at hsi
      | some v => exact ⟨v, by simp [evalSym, hsv]⟩
  | .eff j, h => by
      have hj : j < effIdx := by simpa [exprDefined] using h
      have hej := he j hj
      cases hev : effEnv j with
      | none => simp [hev] at hej
      | some v => exact ⟨v, by simp [evalSym, hev]⟩
  | .un op a, h => by
      obtain ⟨va, hva⟩ := exprDefined_eval slots effEnv nParams effIdx hs he a h
      exact ⟨evalPureUn op va, by simp [evalSym, hva]⟩
  | .bin op a b, h => by
      simp only [exprDefined, Bool.and_eq_true] at h
      obtain ⟨va, hva⟩ := exprDefined_eval slots effEnv nParams effIdx hs he a h.1
      obtain ⟨vb, hvb⟩ := exprDefined_eval slots effEnv nParams effIdx hs he b h.2
      exact ⟨evalPureBin op va vb, by simp [evalSym, hva, hvb]⟩
  | .select c t f, h => by
      simp only [exprDefined, Bool.and_eq_true] at h
      obtain ⟨vc, hvc⟩ := exprDefined_eval slots effEnv nParams effIdx hs he c h.1.1
      obtain ⟨vt, hvt⟩ := exprDefined_eval slots effEnv nParams effIdx hs he t h.1.2
      obtain ⟨vf, hvf⟩ := exprDefined_eval slots effEnv nParams effIdx hs he f h.2
      exact ⟨if vc != 0 then vt else vf, by simp [evalSym, hvc, hvt, hvf]⟩

private theorem exprDefined_list_eval (slots effEnv : Nat → Option Int64) (nParams effIdx : Nat)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (he : ∀ j, j < effIdx → (effEnv j).isSome = true)
    (es : List SymExpr) (hd : es.all (exprDefined nParams effIdx) = true) :
    ∃ vs, es.mapM (evalSym slots effEnv) = some vs ∧ vs.length = es.length := by
  induction es with | nil => exact (.intro ([]) (.intro rfl rfl)) | cons e rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hd
      obtain ⟨v, hv⟩ := exprDefined_eval slots effEnv nParams effIdx hs he e hd.1
      obtain ⟨vs, hvs, hlen⟩ := ih hd.2
      exact ⟨v :: vs, by simp [List.mapM_cons, hv, hvs], by simp [hlen]⟩

private theorem evalSym_update_fresh (slots effEnv : Nat → Option Int64) (k : Nat) (v : Int64) :
    ∀ e, FreshEffs k e →
      evalSym slots (fun j => if j == k then some v else effEnv j) e = evalSym slots effEnv e
  | .const _, _ => rfl
  | .slot _, _ => rfl
  | .eff j, h => by
      have hne : (j == k) = false := beq_false_of_ne (Nat.ne_of_lt h)
      simp [evalSym, hne]
  | .un _ a, h => by simp only [evalSym, evalSym_update_fresh slots effEnv k v a h]
  | .bin _ a b, h => by
      simp only [evalSym, evalSym_update_fresh slots effEnv k v a h.1, evalSym_update_fresh slots effEnv k v b h.2]
  | .select c t f, h => by
      simp only [evalSym, evalSym_update_fresh slots effEnv k v c h.1,
        evalSym_update_fresh slots effEnv k v t h.2.1, evalSym_update_fresh slots effEnv k v f h.2.2]

private theorem low3FactsHold_update (slots effEnv : Nat → Option Int64) (k : Nat) (v : Int64)
    (facts : List SymExpr) (hf : Low3FactsHold slots effEnv facts) (hfr : ∀ e, e ∈ facts → FreshEffs k e) :
    Low3FactsHold slots (fun j => if j == k then some v else effEnv j) facts := by
  intro e hm
  obtain ⟨ev, hev, h0⟩ := hf e hm
  exact ⟨ev, (evalSym_update_fresh slots effEnv k v e (hfr e hm)).trans hev, h0⟩

private theorem effEnv_update_def (effEnv : Nat → Option Int64) (k : Nat) (v : Int64)
    (he : ∀ j, j < k → (effEnv j).isSome = true) :
    ∀ j, j < k + 1 → (if j == k then some v else effEnv j).isSome = true := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; simp
  . have hne : (j == k) = false := beq_false_of_ne hjk; simp only [hne, Bool.false_eq_true, ite_false]
    exact he j (by omega)

private def extractAnd7Tree? : SymExpr → Option SymExpr
  | .bin .bitAnd x (.const k) => if k == 7 then some x else none
  | .bin .bitAnd (.const k) x => if k == 7 then some x else none
  | _ => none

private theorem extractAnd7Tree_sound (slots effEnv : Nat → Option Int64) (a x : SymExpr)
    (hext : extractAnd7Tree? a = some x) (hz : evalSym slots effEnv a = some 0) :
    ∃ v, evalSym slots effEnv x = some v ∧ (v &&& 7) = 0 := by
  unfold extractAnd7Tree? at hext
  split at hext
  . rename_i x0 k; split at hext
    . rename_i hk; cases hext; have hk7 := beq_iff_eq.mp hk; subst hk7; simp only [evalSym] at hz
      cases hx : evalSym slots effEnv x with
      | none => simp [hx] at hz
      | some vx => simp only [hx, evalPureBin, tvAnd64, Option.some.injEq] at hz; exact ⟨vx, rfl, hz⟩
    · cases hext
  . rename_i _ k x0; split at hext
    . rename_i hk; cases hext; have hk7 := beq_iff_eq.mp hk; subst hk7; simp only [evalSym] at hz
      cases hx : evalSym slots effEnv x with | none => simp [hx] at hz | some vx =>
          simp only [hx, evalPureBin, tvAnd64, Option.some.injEq] at hz
          have hcomm : (vx &&& 7) = (7 &&& vx) := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
          exact ⟨vx, rfl, hcomm.trans hz⟩
    · cases hext
  · cases hext

private def addTreeBranchFacts (effIdx : Nat) (cond : SymExpr) (taken : Bool) (facts : List SymExpr) : List SymExpr :=
  let push (ox : Option SymExpr) : List SymExpr :=
    match ox with
    | some x => if exprFreshEffs effIdx x then x :: facts else facts
    | none => facts
  if !taken then
    match extractAnd7Tree? cond with
    | some x => push (some x)
    | none =>
        match addCondFacts cond false [] with
        | x :: _ => push (some x)
        | [] => facts
  else
    match addCondFacts cond true [] with
    | x :: _ => push (some x)
    | [] => facts

private theorem addTreeBranchFacts_sound (slots effEnv : Nat → Option Int64) (effIdx : Nat)
    (cond : SymExpr) (cv : Int64) (taken : Bool) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts)
    (hc : evalSym slots effEnv cond = some cv)
    (ht : (cv != 0) = taken) :
    Low3FactsHold slots effEnv (addTreeBranchFacts effIdx cond taken facts) := by
  have hPushCond : ∀ t, (cv != 0) = t →
      Low3FactsHold slots effEnv
        (match addCondFacts cond t [] with
         | x :: _ => if exprFreshEffs effIdx x then x :: facts else facts
         | [] => facts) := by
    intro t htt
    cases hac : addCondFacts cond t [] with | nil => exact hf | cons x xs =>
        dsimp only; cases hfx : exprFreshEffs effIdx x with
        | false => simp only [Bool.false_eq_true, ite_false]; exact hf | true =>
            simp only [ite_true]; intro e he; cases he with
            | head =>
                have h0 := addCondFacts_sound slots effEnv cond cv t [] (fun _ h => by cases h) hc htt
                exact h0 x (by rw [hac]; exact List.mem_cons_self)
            | tail _ hm => exact hf e hm
  unfold addTreeBranchFacts
  cases taken with
  | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false]; exact hPushCond true ht | false =>
      simp only [Bool.not_false, ite_true]; cases hext : extractAnd7Tree? cond with
      | none => exact hPushCond false ht | some x =>
          have hcv0 : cv = 0 := by
            by_cases h0 : cv = 0
            · exact h0
            · have : (cv != 0) = true := bne_iff_ne.mpr h0; rw [this] at ht; cases ht
          subst hcv0; cases hfx : exprFreshEffs effIdx x with
          | false => simp only [hfx, Bool.false_eq_true, ite_false]; exact hf | true =>
              simp only [hfx, ite_true]; intro e he; cases he with
              | head => exact extractAnd7Tree_sound slots effEnv cond x hext hc | tail _ hm => exact hf e hm

private theorem addTreeBranchFacts_fresh (effIdx : Nat) (cond : SymExpr) (taken : Bool) (facts : List SymExpr)
    (hfr : ∀ e, e ∈ facts → FreshEffs effIdx e) :
    ∀ e, e ∈ addTreeBranchFacts effIdx cond taken facts → FreshEffs effIdx e := by
  have hPushCond : ∀ t e,
      e ∈ (match addCondFacts cond t [] with
           | x :: _ => if exprFreshEffs effIdx x then x :: facts else facts
           | [] => facts) → FreshEffs effIdx e := by
    intro t e he
    cases hac : addCondFacts cond t [] with | nil => rw [hac] at he; exact hfr e he | cons x xs =>
        rw [hac] at he; dsimp only at he; cases hfx : exprFreshEffs effIdx x with
        | false => simp only [hfx, Bool.false_eq_true, ite_false] at he; exact hfr e he | true =>
            simp only [hfx, ite_true] at he; cases he with
            | head => exact exprFreshEffs_sound effIdx _ hfx | tail _ hm => exact hfr e hm
  unfold addTreeBranchFacts
  cases taken with
  | true => intro e he; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at he; exact hPushCond true e he
  | false =>
      intro e he; simp only [Bool.not_false, ite_true] at he; cases hext : extractAnd7Tree? cond with
      | none => simp only [hext] at he; exact hPushCond false e he | some x =>
          simp only [hext] at he; cases hfx : exprFreshEffs effIdx x with
          | false => simp only [hfx, Bool.false_eq_true, ite_false] at he; exact hfr e he | true =>
              simp only [hfx, ite_true] at he; cases he with
              | head => exact exprFreshEffs_sound effIdx _ hfx | tail _ hm => exact hfr e hm

private def substSymExprEff (k : Nat) (rep : SymExpr) : SymExpr → SymExpr
  | .const c => .const c
  | .slot i => .slot i
  | .eff j => if j == k then rep else .eff j
  | .un op a => normUn op (substSymExprEff k rep a)
  | .bin op a b => normBin op (substSymExprEff k rep a) (substSymExprEff k rep b)
  | .select c t f => .select (substSymExprEff k rep c) (substSymExprEff k rep t) (substSymExprEff k rep f)

private def pureContDefined (nParams effIdx : Nat) : SymTree → Bool
  | .ret vs => vs.all (exprDefined nParams effIdx)
  | .trap _ => true
  | .jmp _ as => as.all (exprDefined nParams effIdx)
  | .tailcall _ as => as.all (exprDefined nParams effIdx)
  | .branch c t f => exprDefined nParams effIdx c && pureContDefined nParams effIdx t && pureContDefined nParams effIdx f
  | _ => false

private def substSymTreeEff (k : Nat) (rep : SymExpr) : SymTree → SymTree
  | .ret vs => .ret (vs.map (substSymExprEff k rep))
  | .trap tk => .trap tk
  | .tailcall c as => .tailcall c (as.map (substSymExprEff k rep))
  | .jmp b as => .jmp b (as.map (substSymExprEff k rep))
  | .branch c t f => .branch (substSymExprEff k rep c) (substSymTreeEff k rep t) (substSymTreeEff k rep f)
  | t => t

private theorem evalSym_substSymExprEff_def (slots effEnv : Nat → Option Int64)
    (nParams k : Nat) (rep : SymExpr) (v : Int64)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (he : ∀ j, j < k → (effEnv j).isSome = true)
    (hrep : evalSym slots effEnv rep = some v) :
    ∀ e, exprDefined nParams (k + 1) e = true →
      ∃ val, evalSym slots (fun j => if j == k then some v else effEnv j) e = some val ∧
             evalSym slots effEnv (substSymExprEff k rep e) = some val
  | .const c, _ => ⟨c, rfl, rfl⟩
  | .slot i, h => by
      have hi : i < nParams := by simpa [exprDefined] using h
      have hsi := hs i hi
      cases hsv : slots i with
      | none => simp [hsv] at hsi
      | some w => exact ⟨w, by simp [evalSym, hsv], by simp [substSymExprEff, evalSym, hsv]⟩
  | .eff j, h => by
      have hj : j < k + 1 := by simpa [exprDefined] using h
      by_cases hjk : j = k
      · subst hjk; exact ⟨v, by simp [evalSym], by simp [substSymExprEff, hrep]⟩
      · have hne : (j == k) = false := beq_false_of_ne hjk
        have hej := he j (by omega)
        cases hev : effEnv j with
        | none => simp [hev] at hej
        | some w => exact ⟨w, by simp [evalSym, hne, hev], by simp [substSymExprEff, hne, evalSym, hev]⟩
  | .un op a, h => by
      obtain ⟨va, h1, h2⟩ := evalSym_substSymExprEff_def slots effEnv nParams k rep v hs he hrep a h
      exact ⟨evalPureUn op va, by rw [evalSym, h1]; rfl, evalSym_normUn slots effEnv op _ va h2⟩
  | .bin op a b, h => by
      simp only [exprDefined, Bool.and_eq_true] at h
      obtain ⟨va, ha1, ha2⟩ := evalSym_substSymExprEff_def slots effEnv nParams k rep v hs he hrep a h.1
      obtain ⟨vb, hb1, hb2⟩ := evalSym_substSymExprEff_def slots effEnv nParams k rep v hs he hrep b h.2
      exact ⟨evalPureBin op va vb, by rw [evalSym, ha1, hb1], evalSym_normBin slots effEnv op _ _ va vb ha2 hb2⟩
  | .select c t f, h => by
      simp only [exprDefined, Bool.and_eq_true] at h
      obtain ⟨vc, hc1, hc2⟩ := evalSym_substSymExprEff_def slots effEnv nParams k rep v hs he hrep c h.1.1
      obtain ⟨vt, ht1, ht2⟩ := evalSym_substSymExprEff_def slots effEnv nParams k rep v hs he hrep t h.1.2
      obtain ⟨vf, hf1, hf2⟩ := evalSym_substSymExprEff_def slots effEnv nParams k rep v hs he hrep f h.2
      exact ⟨if vc != 0 then vt else vf, by rw [evalSym, hc1, ht1, hf1], by rw [substSymExprEff, evalSym, hc2, ht2, hf2]⟩

private theorem list_mapM_subst_def (slots effEnv : Nat → Option Int64)
    (nParams k : Nat) (rep : SymExpr) (v : Int64)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (he : ∀ j, j < k → (effEnv j).isSome = true)
    (hrep : evalSym slots effEnv rep = some v)
    (es : List SymExpr) (hd : es.all (exprDefined nParams (k + 1)) = true) :
    es.mapM (evalSym slots (fun j => if j == k then some v else effEnv j)) =
    (es.map (substSymExprEff k rep)).mapM (evalSym slots effEnv) := by
  induction es with | nil => rfl | cons e rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hd
      obtain ⟨val, h1, h2⟩ := evalSym_substSymExprEff_def slots effEnv nParams k rep v hs he hrep e hd.1
      simp only [List.map_cons, List.mapM_cons, h1, h2, ih hd.2]

private theorem evalSymTree_substSymTreeEff
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (slots effEnv : Nat → Option Int64) (nParams k : Nat) (rep : SymExpr) (v : Int64)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (he : ∀ j, j < k → (effEnv j).isSome = true)
    (hrep : evalSym slots effEnv rep = some v)
    (cont : SymTree) (hd : pureContDefined nParams (k + 1) cont = true) (st : AirState) (fuel : Nat) :
    evalSymTree onCall onCut slots (k + 1) (fun j => if j == k then some v else effEnv j) cont st fuel =
    evalSymTree onCall onCut slots k effEnv (substSymTreeEff k rep cont) st fuel := by
  induction cont with
  | ret vs =>
      simp only [pureContDefined] at hd
      simp only [substSymTreeEff, evalSymTree, list_mapM_subst_def slots effEnv nParams k rep v hs he hrep vs hd]
  | trap tk => rfl | tailcall c as =>
      simp only [pureContDefined] at hd
      cases fuel <;> simp only [substSymTreeEff, evalSymTree, list_mapM_subst_def slots effEnv nParams k rep v hs he hrep as hd]
  | jmp b as =>
      simp only [pureContDefined] at hd
      cases fuel <;> simp only [substSymTreeEff, evalSymTree, list_mapM_subst_def slots effEnv nParams k rep v hs he hrep as hd]
  | branch c t f iht ihf =>
      simp only [pureContDefined, Bool.and_eq_true] at hd
      obtain ⟨vc, hc1, hc2⟩ := evalSym_substSymExprEff_def slots effEnv nParams k rep v hs he hrep c hd.1.1
      simp only [substSymTreeEff, evalSymTree, hc1, hc2]; by_cases hnz : (vc != 0)
      · simp only [hnz, ite_true]; exact iht hd.1.2
      · simp only [hnz]; exact ihf hd.2
  | eff _ _ | letJoin _ _ => simp [pureContDefined] at hd

private theorem list_mapM_getElem? {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (hm : xs.mapM f = some ys) (i : Nat) (x : α) (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = some y := by
  induction xs generalizing ys i with | nil => simp at hx | cons a rest ih =>
      simp only [List.mapM_cons] at hm; cases ha : f a with | none => simp [ha] at hm | some b =>
          cases hr : rest.mapM f with | none => simp [ha, hr] at hm | some bs =>
              simp only [ha, hr, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
              subst hm; cases i with
              | zero => simp at hx; subst hx; exact ⟨b, rfl, ha⟩
              | succ i' => exact ih bs hr i' (by simpa using hx)

/-- Check and normalize every call/tailcall to a registered fixnum worker `w -> w.ownerName`,
    ONLY when every `i ∈ w.fixParams` is provably `exprLow3Zero facts args[i]`. Fails closed (`none`) otherwise! -/
def normFxWorkerCalls (wMap : TvStrMap Stage1FxWorker) : Nat → List SymExpr → SymTree → Option SymTree
  | _, _, .ret vs => some (.ret vs)
  | _, _, .trap k => some (.trap k)
  | _, _, .jmp cid as => some (.jmp cid as)
  | _, facts, .tailcall callee as =>
      match wMap.find? callee with
      | some w =>
          if w.fixParams.all (fun i => match as[i]? with | some e => exprLow3Zero facts e | none => false)
          then some (.tailcall w.ownerName as)
          else none
      | none => some (.tailcall callee as)
  | effIdx, facts, .branch c t f =>
      match normFxWorkerCalls wMap effIdx (addTreeBranchFacts effIdx c true facts) t,
            normFxWorkerCalls wMap effIdx (addTreeBranchFacts effIdx c false facts) f with
      | some t', some f' => some (.branch c t' f')
      | _, _ => none
  | effIdx, facts, .letJoin l c =>
      match normFxWorkerCalls wMap effIdx facts l, normFxWorkerCalls wMap (effIdx + 1) facts c with
      | some l', some c' => some (.letJoin l' c')
      | _, _ => none
  | effIdx, facts, .eff e next =>
      match e with
      | .call callee as =>
          match wMap.find? callee with
          | some w =>
              if w.fixParams.all (fun i => match as[i]? with | some e => exprLow3Zero facts e | none => false)
              then (normFxWorkerCalls wMap (effIdx + 1) facts next).map (.eff (.call w.ownerName as))
              else none
          | none => (normFxWorkerCalls wMap (effIdx + 1) facts next).map (.eff (.call callee as))
      | .checkTag ev tag =>
          let facts' := if tag == 0 && exprFreshEffs effIdx ev then ev :: facts else facts
          (normFxWorkerCalls wMap (effIdx + 1) facts' next).map (.eff e)
      | _ => (normFxWorkerCalls wMap (effIdx + 1) facts next).map (.eff e)

private theorem low3Args_of_check (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts) (fixPs : List Nat) (as : List SymExpr) (vs : List Int64)
    (hmap : as.mapM (evalSym slots effEnv) = some vs)
    (hchk : fixPs.all (fun i => match as[i]? with | some e => exprLow3Zero facts e | none => false) = true) :
    Low3Args fixPs vs := by
  intro i hi
  simp only [List.all_eq_true] at hchk
  have hci := hchk i hi
  cases ha : as[i]? with | none => simp [ha] at hci | some e =>
      simp only [ha] at hci
      obtain ⟨v, hv, hev⟩ := list_mapM_getElem? (evalSym slots effEnv) as vs hmap i e ha
      exact ⟨v, hv, exprLow3Zero_sound slots effEnv facts hf e v hev hci⟩

private theorem checkTag0_facts (slots effEnv : Nat → Option Int64) (effIdx tag : Nat) (ev : SymExpr) (vv : Int64)
    (facts : List SymExpr) (hfa : Low3FactsHold slots effEnv facts) (hfr : ∀ e, e ∈ facts → FreshEffs effIdx e)
    (hv : evalSym slots effEnv ev = some vv) (htag : ((vv.toUInt64 &&& 7).toNat != tag) = false) :
    Low3FactsHold slots effEnv (if tag == 0 && exprFreshEffs effIdx ev then ev :: facts else facts) ∧
    (∀ x, x ∈ (if tag == 0 && exprFreshEffs effIdx ev then ev :: facts else facts) → FreshEffs effIdx x) := by
  cases hcond : (tag == 0 && exprFreshEffs effIdx ev) with
  | false => simp only [Bool.false_eq_true, ite_false]; exact (.intro hfa hfr) | true =>
      simp only [ite_true]; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have ht0 : tag = 0 := hcond.1; subst ht0; have hlow0 : (vv &&& 7) = 0 := by
        have hn0 : (vv.toUInt64 &&& 7).toNat = 0 := by
          by_cases h0 : (vv.toUInt64 &&& 7).toNat = 0
          · exact h0
          · have : ((vv.toUInt64 &&& 7).toNat != 0) = true := bne_iff_ne.mpr h0; rw [this] at htag; cases htag
        apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; exact hn0
      refine ⟨fun x hx => by cases hx with | head => exact ⟨vv, hv, hlow0⟩ | tail _ hm => exact hfa x hm,
              fun x hx => by cases hx with | head => exact exprFreshEffs_sound effIdx ev hcond.2 | tail _ hm => exact hfr x hm⟩

private theorem evalSymTree_eff_noncall
    (e : SymEff) (hne1 : ∀ c as, e ≠ .call c as) (hne2 : ∀ ev t, e ≠ .checkTag ev t)
    (onCall1 onCall2 : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (slots effEnv : Nat → Option Int64) (effIdx : Nat) (next1 next2 : SymTree) (st : AirState) (o : Obs) (f1 : Nat)
    (hstep : ∀ v st', evalSymTree onCall1 onCut slots (effIdx + 1) (fun j => if j == effIdx then some v else effEnv j) next1 st' f1 = .done o →
      ∃ f2, evalSymTree onCall2 onCut slots (effIdx + 1) (fun j => if j == effIdx then some v else effEnv j) next2 st' f2 = .done o)
    (hev : evalSymTree onCall1 onCut slots effIdx effEnv (.eff e next1) st f1 = .done o) :
    ∃ f2, evalSymTree onCall2 onCut slots effIdx effEnv (.eff e next2) st f2 = .done o := by
  cases e with
  | call c as => exact absurd rfl (hne1 c as) | checkTag ev t => exact absurd rfl (hne2 ev t)
  | divS ea eb =>
      simp only [evalSymTree] at hev ⊢
      cases ha : evalSym slots effEnv ea <;> cases hb : evalSym slots effEnv eb <;> simp only [ha, hb] at hev ⊢
      all_goals try exact ⟨0, hev⟩
      rename_i va vb; cases hz : (vb == 0) <;> simp only [hz, Bool.false_eq_true, ite_false, ite_true] at hev ⊢
      · exact hstep _ _ hev
      · exact ⟨0, hev⟩
  | remS ea eb =>
      simp only [evalSymTree] at hev ⊢
      cases ha : evalSym slots effEnv ea <;> cases hb : evalSym slots effEnv eb <;> simp only [ha, hb] at hev ⊢
      all_goals try exact ⟨0, hev⟩
      rename_i va vb; cases hz : (vb == 0) <;> simp only [hz, Bool.false_eq_true, ite_false, ite_true] at hev ⊢
      · exact hstep _ _ hev
      · exact ⟨0, hev⟩
  | checkBounds ei el =>
      simp only [evalSymTree] at hev ⊢
      cases hi : evalSym slots effEnv ei <;> cases hl : evalSym slots effEnv el <;> simp only [hi, hl] at hev ⊢
      all_goals try exact ⟨0, hev⟩
      rename_i vi vl; cases hb : (decide (vi.toInt < 0) || decide (vi.toInt ≥ vl.toInt)) <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at hev ⊢
      · exact hstep _ _ hev
      · exact ⟨0, hev⟩
  | load ea w =>
      simp only [evalSymTree] at hev |-; cases ha : evalSym slots effEnv ea <;> simp only [ha] at hev |-
      · exact ⟨0, hev⟩
      · exact hstep _ _ hev
  | store ea ev w =>
      simp only [evalSymTree] at hev ⊢
      cases ha : evalSym slots effEnv ea <;> cases hv : evalSym slots effEnv ev <;> simp only [ha, hv] at hev ⊢
      all_goals try exact ⟨0, hev⟩
      exact hstep _ _ hev
  | callRt sym eargs =>
      simp only [evalSymTree] at hev |-; cases hm : eargs.mapM (evalSym slots effEnv) <;> simp only [hm] at hev |-
      · exact ⟨0, hev⟩
      · exact hstep _ _ hev
  | printI64 ev =>
      simp only [evalSymTree] at hev |-; cases hv : evalSym slots effEnv ev <;> simp only [hv] at hev |-
      · exact ⟨0, hev⟩
      · exact hstep _ _ hev
  | allocFresh ev =>
      simp only [evalSymTree] at hev |-; cases hv : evalSym slots effEnv ev <;> simp only [hv] at hev |-
      · exact ⟨0, hev⟩
      · exact hstep _ _ hev
  | reuseInPlace eb _ =>
      simp only [evalSymTree] at hev |-; cases hb : evalSym slots effEnv eb <;> simp only [hb] at hev |-
      · exact ⟨0, hev⟩
      · exact hstep _ _ hev
  | tvecLen _ ev _ =>
      simp only [evalSymTree] at hev |-; cases hv : evalSym slots effEnv ev <;> simp only [hv] at hev |-
      · exact ⟨0, hev⟩
      · split at hev
        · rename_i hcnd; simp only [hcnd, ite_true]; exact hstep _ _ hev
        · rename_i hcnd; simp only [hcnd]; exact hstep _ _ hev
  | i64Clz ev =>
      simp only [evalSymTree] at hev |-; cases hv : evalSym slots effEnv ev <;> simp only [hv] at hev |-
      · exact ⟨0, hev⟩
      · split at hev
        · rename_i hcnd; simp only [hcnd, ite_true]; exact hstep _ _ hev
        · rename_i hcnd; simp only [hcnd]; exact hstep _ _ hev

private def extractBypassRet? (c : SymExpr) (taken : Bool) : SymTree → Option SymExpr
  | .ret [rv] => some rv
  | .branch c' tBr fBr =>
      if symExprEq c' c then
        match (if taken then tBr else fBr) with
        | .ret [rv] => some rv
        | _ => none
      else none
  | _ => none

private def checkBypassArm (srcMod : AirMod) (fnMapH : TvStrMap AirFn) (nParams effIdx : Nat)
    (facts : List SymExpr) (callee : String) (eargs : List SymExpr) (cont : SymTree)
    (c : SymExpr) (taken : Bool) (baseBr : SymTree) : Bool :=
  pureContDefined nParams (effIdx + 1) cont &&
  exprDefined nParams effIdx c &&
  eargs.all (exprDefined nParams effIdx) &&
  match fnMapH.find? callee with
  | some cf =>
      varsDistinct cf.params &&
      match cf.blks, symBindParams .empty cf.params eargs with
      | cb0 :: _, some cm0 =>
          match symExecAirTreeFast srcMod cf fnMapH (buildAirBlkMap cf.blks) [] [] 16 cm0
                  (addTreeBranchFacts effIdx c taken facts) effIdx cb0.insts cb0.term with
          | some ctree =>
              match extractBypassRet? c taken ctree with
              | some rv => exprDefined nParams effIdx rv && symTreeEq (substSymTreeEff effIdx rv cont) baseBr
              | none => false
          | none => false
      | _, _ => false
  | none => false

/-- Tree height measure for structural fuel in `symTreeEqModBypassAux` (linear in depth, never exponential!). -/
private def symTreeHeight : SymTree → Nat
  | .ret _ | .trap _ | .tailcall _ _ | .jmp _ _ => 1
  | .eff _ n => 1 + symTreeHeight n
  | .branch _ a b => 1 + Nat.max (symTreeHeight a) (symTreeHeight b)
  | .letJoin l c => 1 + Nat.max (symTreeHeight l) (symTreeHeight c)

/-- Collision-free Init-only radix trie over `List Nat` keys (`O(|key| * log N)` worst-case, zero hash collisions). -/
private inductive NatTrie (α : Type) where
  | empty : NatTrie α
  | node (val : Option α) (children : NatMap (NatTrie α)) : NatTrie α

private def NatTrie.find? {α : Type} : NatTrie α → List Nat → Option α
  | .empty, _ => none
  | .node v _, [] => v
  | .node _ ch, k :: ks =>
      match ch.find? k with
      | some sub => sub.find? ks
      | none => none

private def NatTrie.insert {α : Type} : NatTrie α → List Nat → α → NatTrie α
  | .empty, [], v => .node (some v) .empty
  | .node _ ch, [], v => .node (some v) ch
  | .empty, k :: ks, v => .node none (NatMap.empty.insert k (NatTrie.empty.insert ks v))
  | .node cur ch, k :: ks, v =>
      let sub := match ch.find? k with | some s => s | none => .empty
      .node cur (ch.insert k (sub.insert ks v))

private theorem natMap_find?_empty {α : Type} (k : Nat) : (NatMap.empty : NatMap α).find? k = none := by
  simp only [NatMap.find?]; generalize k + 1 = f; generalize k = n; cases f with
  | zero => rfl | succ f' => cases n with | zero => rfl | succ n' => simp [NatMap.findAux]

private theorem NatTrie.find?_insert_mem {α : Type} (t : NatTrie α) (k0 : List Nat) (v0 : α) :
    ∀ (ks : List Nat) (v : α), (t.insert k0 v0).find? ks = some v → (ks = k0 ∧ v = v0) ∨ t.find? ks = some v := by
  induction k0 generalizing t with
  | nil =>
      intro ks v hf; cases t with
      | empty =>
          cases ks with
          | nil => simp only [NatTrie.insert, NatTrie.find?, Option.some.injEq] at hf; exact Or.inl ⟨rfl, hf.symm⟩
          | cons qk qs => simp [NatTrie.insert, NatTrie.find?, natMap_find?_empty] at hf
      | node cur ch =>
          cases ks with
          | nil => simp only [NatTrie.insert, NatTrie.find?, Option.some.injEq] at hf; exact Or.inl ⟨rfl, hf.symm⟩
          | cons qk qs => simp only [NatTrie.insert, NatTrie.find?] at hf; exact Or.inr hf
  | cons k ks0 ih =>
      intro q v hf; cases t with
      | empty =>
          cases q with | nil => simp [NatTrie.insert, NatTrie.find?] at hf | cons qk qs =>
              simp only [NatTrie.insert, NatTrie.find?, NatMap.find?_insert] at hf; cases hqk : (qk == k) with
              | false => simp [hqk, natMap_find?_empty] at hf | true =>
                  simp only [hqk, ite_true] at hf
                  rcases ih .empty qs v hf with ⟨h1, h2⟩ | h2
                  · exact Or.inl ⟨by rw [beq_iff_eq.mp hqk, h1], h2⟩
                  · simp [NatTrie.find?] at h2
      | node cur ch =>
          cases q with | nil => simp [NatTrie.insert, NatTrie.find?] at hf; exact Or.inr hf | cons qk qs =>
              simp only [NatTrie.insert, NatTrie.find?, NatMap.find?_insert] at hf; cases hqk : (qk == k) with
              | false => simp [hqk] at hf; exact Or.inr (by simp [NatTrie.find?, hf]) | true =>
                  have heqk := beq_iff_eq.mp hqk; subst heqk; simp only [hqk, ite_true] at hf
                  cases hsub : ch.find? qk with
                  | none =>
                      simp only [hsub] at hf
                      rcases ih .empty qs v hf with ⟨h1, h2⟩ | h2
                      · exact Or.inl ⟨by rw [h1], h2⟩
                      · simp [NatTrie.find?] at h2
                  | some sub =>
                      simp only [hsub] at hf
                      rcases ih sub qs v hf with ⟨h1, h2⟩ | h2
                      · exact Or.inl ⟨by rw [h1], h2⟩
                      · exact Or.inr (by simp [NatTrie.find?, hsub, h2])

private def unOpTag : PureUnOp → Nat
  | .valBits => 0 | .fixWord => 1 | .neg => 2 | .bitNot => 3
  | .zext8 => 4 | .zext16 => 5 | .zext32 => 6 | .sext32 => 7 | .clz => 8 | .ctz => 9 | .popcnt => 10

private def binOpTag : PureBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .mulh => 3 | .bitAnd => 4 | .bitOr => 5 | .bitXor => 6
  | .shl => 7 | .shrU => 8 | .shrS => 9 | .eq => 10 | .ne => 11 | .ltS => 12 | .leS => 13
  | .gtS => 14 | .geS => 15 | .ltU => 16 | .leU => 17 | .gtU => 18 | .geU => 19
  | .sfSet => 20 | .sfClr => 21

/-- Difference-list prefix-free `O(|e|)` encoding of a `SymExpr` into a `NatTrie` key (8-byte LE constants keep `NatMap` keys `<= 255`). -/
private def encU64 (u : UInt64) (acc : List Nat) : List Nat :=
  let n := u.toNat
  (n % 256) :: ((n / 256) % 256) :: ((n / 65536) % 256) :: ((n / 16777216) % 256) ::
  ((n / 4294967296) % 256) :: ((n / 1099511627776) % 256) :: ((n / 281474976710656) % 256) ::
  ((n / 72057594037927936) % 256) :: acc

private def encExpr (e : SymExpr) (acc : List Nat) : List Nat :=
  match e with
  | .const c => 0 :: encU64 c.toUInt64 acc
  | .slot i => 1 :: i :: acc
  | .eff i => 2 :: i :: acc
  | .un op a => 3 :: unOpTag op :: encExpr a acc
  | .bin op a b => 4 :: binOpTag op :: encExpr a (encExpr b acc)
  | .select c t f => 5 :: encExpr c (encExpr t (encExpr f acc))

private def foldSelectDef (nParams effL : Nat) : SymExpr → SymExpr → SymExpr → SymExpr
  | .const k, t, f =>
      if exprDefined nParams effL t && exprDefined nParams effL f then
        if k != 0 then t else f
      else .select (.const k) t f
  | c, t, f => .select c t f

private theorem evalSym_foldSelectDef (slots effEnv : Nat → Option Int64) (nParams effL : Nat)
    (hs : ∀ i, i < nParams → (slots i).isSome = true) (he : ∀ j, j < effL → (effEnv j).isSome = true)
    (c t f : SymExpr) :
    evalSym slots effEnv (foldSelectDef nParams effL c t f) = evalSym slots effEnv (.select c t f) := by
  cases c with
  | const k =>
      simp only [foldSelectDef]; cases hd : (exprDefined nParams effL t && exprDefined nParams effL f) with
      | false => rfl | true =>
          simp only [Bool.and_eq_true] at hd
          obtain ⟨vt, hvt⟩ := exprDefined_eval slots effEnv nParams effL hs he t hd.1
          obtain ⟨vf, hvf⟩ := exprDefined_eval slots effEnv nParams effL hs he f hd.2
          simp only [ite_true, evalSym, hvt, hvf]; cases (k != 0) <;> simp [hvt, hvf]
  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rfl

/-- Deferred `O(|e| * log N)` local effect-index substitution with sound constant-select folding. -/
private def substExpr (nParams effL : Nat) (s : NatMap SymExpr) : SymExpr → SymExpr
  | .const c => .const c
  | .slot i => .slot i
  | .eff k => match s.find? k with | some e => e | none => .eff k
  | .un op a => .un op (substExpr nParams effL s a)
  | .bin op a b => .bin op (substExpr nParams effL s a) (substExpr nParams effL s b)
  | .select c t f => foldSelectDef nParams effL (substExpr nParams effL s c) (substExpr nParams effL s t) (substExpr nParams effL s f)

private def substExprOpt (nParams effL : Nat) (noSub : Bool) (s : NatMap SymExpr) (e : SymExpr) : SymExpr :=
  if noSub then e else substExpr nParams effL s e

private def substEffOpt (nParams effL : Nat) (noSub : Bool) (s : NatMap SymExpr) (e : SymEff) : SymEff :=
  if noSub then e
  else match e with
  | .divS a b => .divS (substExpr nParams effL s a) (substExpr nParams effL s b)
  | .remS a b => .remS (substExpr nParams effL s a) (substExpr nParams effL s b)
  | .checkBounds i l => .checkBounds (substExpr nParams effL s i) (substExpr nParams effL s l)
  | .checkTag v tag => .checkTag (substExpr nParams effL s v) tag
  | .load a w => .load (substExpr nParams effL s a) w
  | .store a v w => .store (substExpr nParams effL s a) (substExpr nParams effL s v) w
  | .call nm as => .call nm (as.map (substExpr nParams effL s))
  | .callRt nm as => .callRt nm (as.map (substExpr nParams effL s))
  | .tvecLen nm v k => .tvecLen nm (substExpr nParams effL s v) k
  | .i64Clz v => .i64Clz (substExpr nParams effL s v)
  | .printI64 v => .printI64 (substExpr nParams effL s v)
  | .allocFresh sz => .allocFresh (substExpr nParams effL s sz)
  | .reuseInPlace b sz => .reuseInPlace (substExpr nParams effL s b) (substExpr nParams effL s sz)

private def substListOpt (nParams effL : Nat) (noSub : Bool) (s : NatMap SymExpr) (es : List SymExpr) : List SymExpr :=
  if noSub then es else es.map (substExpr nParams effL s)

private def EffSubstOk (slots effEnvH effEnvL : Nat → Option Int64) (nParams effH effL : Nat)
    (noSub : Bool) (s : NatMap SymExpr) : Prop :=
  effL ≤ effH ∧
  (noSub = true → effH = effL ∧ effEnvH = effEnvL ∧ ∀ j, s.find? j = none) ∧
  (∀ j, effH ≤ j → s.find? j = none) ∧
  (∀ j, j < effH → effEnvH j = evalSym slots effEnvL (substExprOpt nParams effL noSub s (.eff j))) ∧
  (∀ j, j < effH → FreshEffs effL (substExprOpt nParams effL noSub s (.eff j)))

private theorem evalSym_substExprOpt (slots effEnvH effEnvL : Nat → Option Int64) (nParams effH effL : Nat)
    (noSub : Bool) (s : NatMap SymExpr)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (heL : ∀ j, j < effL → (effEnvL j).isSome = true)
    (hNoneH : ∀ j, effH ≤ j → effEnvH j = none)
    (hNoneL : ∀ j, effL ≤ j → effEnvL j = none)
    (hok : EffSubstOk slots effEnvH effEnvL nParams effH effL noSub s) :
    ∀ e, evalSym slots effEnvH e = evalSym slots effEnvL (substExprOpt nParams effL noSub s e) := by
  obtain ⟨hLe, hNo, hDom, hAg, _⟩ := hok
  cases noSub with
  | true => cases (hNo rfl); rename_i _ hpat17; cases hpat17; rename_i heq _; subst heq; intro e; rfl | false =>
      intro e; induction e with
      | const _ | slot _ => rfl | eff k =>
          by_cases hlt : k < effH
          · exact hAg k hlt
          · have hge : effH ≤ k := by omega
            have hd : s.find? k = none := hDom k hge
            simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr, hd, evalSym,
              hNoneH k hge, hNoneL k (Nat.le_trans hLe hge)]
      | un op a ih => simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr, evalSym] at ih ⊢; rw [ih]
      | bin op a b iha ihb => simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr, evalSym] at iha ihb ⊢; rw [iha, ihb]
      | select c t f ihc iht ihf =>
          simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr] at ihc iht ihf ⊢
          rw [evalSym_foldSelectDef slots effEnvL nParams effL hs heL]; simp only [evalSym, ihc, iht, ihf]

private theorem list_mapM_substListOpt (slots effEnvH effEnvL : Nat → Option Int64) (nParams effH effL : Nat)
    (noSub : Bool) (s : NatMap SymExpr)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (heL : ∀ j, j < effL → (effEnvL j).isSome = true)
    (hNoneH : ∀ j, effH ≤ j → effEnvH j = none)
    (hNoneL : ∀ j, effL ≤ j → effEnvL j = none)
    (hok : EffSubstOk slots effEnvH effEnvL nParams effH effL noSub s) (es : List SymExpr) :
    es.mapM (evalSym slots effEnvH) = (substListOpt nParams effL noSub s es).mapM (evalSym slots effEnvL) := by
  cases noSub with
  | true =>
      obtain ⟨_, hNo, _, _, _⟩ := hok
      cases (hNo rfl); rename_i _ hpat22; cases hpat22; rename_i heq _; subst heq; rfl
  | false =>
      induction es with | nil => rfl | cons e rest ih =>
          simp only [substListOpt, Bool.false_eq_true, ite_false, List.map_cons, List.mapM_cons] at ih ⊢
          have he := evalSym_substExprOpt slots effEnvH effEnvL nParams effH effL false s hs heL hNoneH hNoneL hok e
          simp only [substExprOpt, Bool.false_eq_true, ite_false] at he; rw [he, ih]

private theorem effSubstOk_stepBoth (slots effEnvH effEnvL : Nat → Option Int64) (nParams effH effL : Nat)
    (noSub : Bool) (s : NatMap SymExpr) (rv : Int64)
    (hok : EffSubstOk slots effEnvH effEnvL nParams effH effL noSub s) :
    EffSubstOk slots
      (fun j => if j == effH then some rv else effEnvH j)
      (fun j => if j == effL then some rv else effEnvL j)
      nParams (effH + 1) (effL + 1) noSub (if noSub then s else s.insert effH (.eff effL)) := by
  obtain ⟨hLe, hNo, hDom, hAg, hFr⟩ := hok
  cases noSub with
  | true =>
      cases (hNo rfl); rename_i heff hpat29; cases hpat29; rename_i henv hmt; subst heff; subst henv
      refine ⟨Nat.le_refl _, fun _ => ⟨rfl, rfl, hmt⟩, fun j _ => hmt j, ?_, ?_⟩
      · intro j _; simp [substExprOpt, evalSym]
      · intro j hj; exact hj
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨Nat.succ_le_succ hLe, fun h => Bool.noConfusion h, ?_, ?_, ?_⟩
      . intro j hj; have hne : (j == effH) = false := beq_false_of_ne (by omega)
        simp only [NatMap.find?_insert, hne, Bool.false_eq_true, ite_false]; exact hDom j (by omega)
      . intro j hj; by_cases hje : j = effH
        · subst hje; simp [substExprOpt, substExpr, NatMap.find?_insert, evalSym]
        . have hne : (j == effH) = false := beq_false_of_ne hje; have hlt : j < effH := by omega
          have hfrj := hFr j hlt; have hagj := hAg j hlt
          simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr] at hfrj hagj
          simp only [hne, Bool.false_eq_true, ite_false, substExprOpt, substExpr, NatMap.find?_insert]
          rw [evalSym_update_fresh slots effEnvL effL rv _ hfrj]; exact hagj
      . intro j hj; by_cases hje : j = effH
        · subst hje; simp [substExprOpt, substExpr, NatMap.find?_insert, FreshEffs]
        . have hne : (j == effH) = false := beq_false_of_ne hje; have hlt : j < effH := by omega
          simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr, NatMap.find?_insert, hne]
          exact freshEffs_mono (Nat.le_succ effL) (hFr j hlt)

private theorem effSubstOk_insertH (slots effEnvH effEnvL : Nat → Option Int64) (nParams effH effL : Nat)
    (noSub : Bool) (s : NatMap SymExpr) (rep : SymExpr) (rv : Int64)
    (hrep : evalSym slots effEnvL rep = some rv) (hrepFr : FreshEffs effL rep)
    (hok : EffSubstOk slots effEnvH effEnvL nParams effH effL noSub s) :
    EffSubstOk slots
      (fun j => if j == effH then some rv else effEnvH j)
      effEnvL nParams (effH + 1) effL false (s.insert effH rep) := by
  obtain ⟨hLe, hNo, hDom, hAg, hFr⟩ := hok
  refine ⟨Nat.le_trans hLe (Nat.le_succ effH), fun h => Bool.noConfusion h, ?_, ?_, ?_⟩
  . intro j hj; have hne : (j == effH) = false := beq_false_of_ne (by omega)
    simp only [NatMap.find?_insert, hne, Bool.false_eq_true, ite_false]; exact hDom j (by omega)
  . intro j hj; by_cases hje : j = effH
    · subst hje; simp [substExprOpt, substExpr, NatMap.find?_insert, hrep]
    . have hne : (j == effH) = false := beq_false_of_ne hje; have hlt : j < effH := by omega
      simp only [hne, Bool.false_eq_true, ite_false, substExprOpt, substExpr, NatMap.find?_insert]; cases noSub with
      | true =>
          obtain ⟨heff, henv, hmt⟩ := hNo rfl
          subst heff; subst henv; rw [hmt j]; rfl
      | false => exact hAg j hlt
  . intro j hj; by_cases hje : j = effH
    · subst hje; simp [substExprOpt, substExpr, NatMap.find?_insert]; exact hrepFr
    . have hne : (j == effH) = false := beq_false_of_ne hje; have hlt : j < effH := by omega
      simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr, NatMap.find?_insert, hne]; cases noSub with
      | true => cases (hNo rfl); rename_i heff hpat31; cases hpat31; rename_i _ hmt; subst heff; rw [hmt j]; exact hlt
      | false => exact hFr j hlt

private theorem effSubstOk_insertBoth (slots effEnvH effEnvL : Nat → Option Int64) (nParams effH effL : Nat)
    (noSub : Bool) (s : NatMap SymExpr) (rep : SymExpr) (rvH rvL : Int64)
    (hrep : evalSym slots (fun j => if j == effL then some rvL else effEnvL j) rep = some rvH)
    (hrepFr : FreshEffs (effL + 1) rep)
    (hok : EffSubstOk slots effEnvH effEnvL nParams effH effL noSub s) :
    EffSubstOk slots
      (fun j => if j == effH then some rvH else effEnvH j)
      (fun j => if j == effL then some rvL else effEnvL j)
      nParams (effH + 1) (effL + 1) false (s.insert effH rep) := by
  obtain ⟨hLe, hNo, hDom, hAg, hFr⟩ := hok
  refine ⟨Nat.succ_le_succ hLe, fun h => Bool.noConfusion h, ?_, ?_, ?_⟩
  . intro j hj; have hne : (j == effH) = false := beq_false_of_ne (by omega)
    simp only [NatMap.find?_insert, hne, Bool.false_eq_true, ite_false]; exact hDom j (by omega)
  . intro j hj; by_cases hje : j = effH
    · subst hje; simp only [beq_self_eq_true, ite_true, substExprOpt, Bool.false_eq_true, ite_false, substExpr, NatMap.find?_insert]; exact hrep.symm
    . have hne : (j == effH) = false := beq_false_of_ne hje; have hlt : j < effH := by omega
      simp only [hne, Bool.false_eq_true, ite_false, substExprOpt, substExpr, NatMap.find?_insert]; cases noSub with
      | true =>
          cases (hNo rfl); rename_i heff hpat34; cases hpat34; rename_i henv hmt; subst heff; subst henv
          rw [hmt j]; simp [evalSym, hne]
      | false =>
          have hfrj := hFr j hlt; have hagj := hAg j hlt
          simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr] at hfrj hagj
          rw [evalSym_update_fresh slots effEnvL effL rvL _ hfrj]; exact hagj
  . intro j hj; by_cases hje : j = effH
    · subst hje; simp [substExprOpt, substExpr, NatMap.find?_insert]; exact hrepFr
    . have hne : (j == effH) = false := beq_false_of_ne hje; have hlt : j < effH := by omega
      simp only [substExprOpt, Bool.false_eq_true, ite_false, substExpr, NatMap.find?_insert, hne]; cases noSub with
      | true =>
          obtain ⟨heff, _, hmt⟩ := hNo rfl
          subst heff; rw [hmt j]; exact Nat.lt_succ_of_lt hlt
      | false => exact freshEffs_mono (Nat.le_succ effL) (hFr j hlt)

private abbrev CondMap := NatTrie (SymExpr × Bool)
private abbrev LoadMap := NatTrie (SymExpr × Nat × Nat)

private def findCond (conds : CondMap) (c : SymExpr) : Option Bool :=
  match conds.find? (encExpr c []) with
  | some (e, b) => if symExprEq e c then some b else none
  | none => none

private def insertCond (conds : CondMap) (c : SymExpr) (b : Bool) : CondMap :=
  conds.insert (encExpr c []) (c, b)

private def findLoad (loads : LoadMap) (addr : SymExpr) (w : Nat) : Option Nat :=
  match loads.find? (w :: encExpr addr []) with
  | some (a, w', k) => if w' == w && symExprEq a addr then some k else none
  | none => none

private def insertLoad (loads : LoadMap) (addr : SymExpr) (w k : Nat) : LoadMap :=
  loads.insert (w :: encExpr addr []) (addr, w, k)

/-- Bounded-size O(1) expression guard for peel simplification and single-default chain matching
    (prevents scanning deep `.select` arms even when wrapped under `.un` / `.bin`). -/
private def isSmallExpr : Nat → SymExpr → Bool
  | 0, _ => false
  | _ + 1, .const _ => true
  | _ + 1, .slot _ => true
  | _ + 1, .eff _ => true
  | k + 1, .un _ a => isSmallExpr k a
  | k + 1, .bin _ a b => isSmallExpr k a && isSmallExpr k b
  | _, .select _ _ _ => false

/-- Extract a single-default `.select` chain `(cs, body, defVal)` in O(n) time (`symExprEq _ defVal` is O(1)). -/
private def extractSelectChainAcc (defVal : SymExpr) : SymExpr → List (SymExpr × Bool) → List (SymExpr × Bool) × SymExpr
  | .select c t f, acc =>
      if symExprEq f defVal then extractSelectChainAcc defVal t ((c, true) :: acc)
      else if symExprEq t defVal then extractSelectChainAcc defVal f ((c, false) :: acc)
      else (acc, .select c t f)
  | e, acc => (acc, e)

private def extractSelectChain : SymExpr → Option (List (SymExpr × Bool) × SymExpr × SymExpr)
  | .select c t f =>
      if isSmallExpr 4 f then
        let (cs, body) := extractSelectChainAcc f t [(c, true)]
        if cs.length ≥ 2 then some (cs, body, f) else none
      else if isSmallExpr 4 t then
        let (cs, body) := extractSelectChainAcc t f [(c, false)]
        if cs.length ≥ 2 then some (cs, body, t) else none
      else none
  | _ => none

/-- Extract a matching single-default `.branch` chain `(cs, body)` against `defVal` in O(n) time. -/
private def extractBranchChainAcc (defVal : SymExpr) : SymTree → List (SymExpr × Bool) → Option (List (SymExpr × Bool) × SymExpr)
  | .branch c (.ret [eT]) f, acc =>
      if symExprEq eT defVal then extractBranchChainAcc defVal f ((c, false) :: acc)
      else match f with
        | .ret [eF] => if symExprEq eF defVal then some ((c, true) :: acc, eT) else none
        | _ => none
  | .branch c t (.ret [eF]), acc =>
      if symExprEq eF defVal then extractBranchChainAcc defVal t ((c, true) :: acc)
      else none
  | .ret [eA], acc => some (acc, eA)
  | _, _ => none

/-- Build a `CondMap` from a chain condition list in O(n log n), requiring `exprDefined` and no conflicting polarities. -/
private def buildChainCondMap (nParams effIdx : Nat) : List (SymExpr × Bool) → CondMap → Option CondMap
  | [], m => some m
  | (c, b) :: rest, m =>
      if !exprDefined nParams effIdx c then none
      else match findCond m c with
        | some b' => if b' == b then buildChainCondMap nParams effIdx rest m else none
        | none => buildChainCondMap nParams effIdx rest (insertCond m c b)

/-- Result of one-shot `O(n log n)` permutation-invariant flat-chain matching at a branch/select divergence. -/
private inductive FlatChainRes where
  | eq
  | definiteNe
  | notChain

/-- O(n log n) permutation-invariant equivalence check for pure single-default conjunction/disjunction
    branch trees vs arbitrarily reordered nested `.select` chains (invoked at most once at first divergence). -/
private def checkFlatCondChain (nParams effIdx : Nat) (facts : List SymExpr) (conds : CondMap)
    (tH tL : SymTree) : FlatChainRes :=
  match tH, tL with
  | .branch _ _ _, .ret [.select c2 t2 f2] =>
      match extractSelectChain (.select c2 t2 f2) with
      | none => .notChain
      | some (csL, aL, defVal) =>
          match extractBranchChainAcc defVal tH [] with
          | none => .notChain
          | some (csH, aH) =>
              let ok :=
                symExprEq aH aL && exprDefined nParams effIdx aH && exprDefined nParams effIdx defVal &&
                match buildChainCondMap nParams effIdx csH .empty, buildChainCondMap nParams effIdx csL .empty with
                | some mapH, some mapL =>
                    csH.all (fun p => findCond mapL p.1 == some p.2) &&
                    csL.all (fun p => findCond mapH p.1 == some p.2)
                | _, _ => false
              if ok then .eq
              else if csL.length ≥ 8 && facts.isEmpty && csL.all (fun p => findCond conds p.1 == none) then .definiteNe
              else .notChain
  | _, _ => .notChain

/-- Tracks leaf definedness caching (`leafIsDef`) and one-shot flat-chain dispatch (`leafCanTryFlat`). -/
private inductive LeafMode where
  | unchecked
  | checked
  | flatTried

private def leafIsDef : LeafMode → Bool
  | .unchecked => false
  | .checked => true
  | .flatTried => true

private def leafCanTryFlat : LeafMode → Bool
  | .flatTried => false
  | _ => true

private def tryFlatCondChain (nParams effIdx : Nat) (noSub : Bool) (leafMode : LeafMode)
    (facts : List SymExpr) (conds : CondMap) (c1' : SymExpr) (tH : SymTree) (vs : List SymExpr) : FlatChainRes :=
  match vs with
  | [.select c2 t2 f2] =>
      if noSub && leafCanTryFlat leafMode && !symExprEq c1' c2 then
        checkFlatCondChain nParams effIdx facts conds tH (.ret [.select c2 t2 f2])
      else .notChain
  | _ => .notChain

private def nextLeafMode (leafMode : LeafMode) (c1' : SymExpr) (vs : List SymExpr) : LeafMode :=
  match vs with
  | [.select c2 _ _] => if symExprEq c1' c2 && leafCanTryFlat leafMode then .checked else .flatTried
  | _ => if leafCanTryFlat leafMode then .checked else .flatTried

/-- `normBinFacts` restricted to bounded select-free operands (prevents O(n^2) rescans through `.un`/`.bin` wrappers). -/
private def normBinPeel (facts : List SymExpr) (op : PureBinOp) (a b : SymExpr) : SymExpr :=
  if isSmallExpr 4 a && isSmallExpr 4 b then normBinFacts facts op a b else .bin op a b

private theorem evalSym_normBinPeel (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hfa : Low3FactsHold slots effEnv facts) (op : PureBinOp) (a b : SymExpr) (va vb : Int64)
    (ha : evalSym slots effEnv a = some va) (hb : evalSym slots effEnv b = some vb) :
    evalSym slots effEnv (normBinPeel facts op a b) = some (evalPureBin op va vb) := by
  unfold normBinPeel
  cases h : (isSmallExpr 4 a && isSmallExpr 4 b) with
  | true => simp only [ite_true]; exact evalSym_normBinFacts slots effEnv facts hfa op a b va vb ha hb
  | false => simp only [Bool.false_eq_true, ite_false, evalSym, ha, hb]

/-- O(1) `select` constructor preserving `c` verbatim while collapsing identical small select-free leaves in O(1)
    and skipping `symExprEq t f` whenever either arm is deep or contains a `.select` (even under `.un`/`.bin`). -/
private def normSelectPeel (c t f : SymExpr) : SymExpr :=
  if isSmallExpr 4 t && isSmallExpr 4 f && symExprEq t f then t else .select c t f

private theorem evalSym_normSelectPeel (slots effEnv : Nat → Option Int64) (c t f : SymExpr)
    (vc vt vf : Int64)
    (hc : evalSym slots effEnv c = some vc)
    (ht : evalSym slots effEnv t = some vt)
    (hf : evalSym slots effEnv f = some vf) :
    evalSym slots effEnv (normSelectPeel c t f) = some (if vc != 0 then vt else vf) := by
  unfold normSelectPeel
  cases h : (isSmallExpr 4 t && isSmallExpr 4 f && symExprEq t f) with
  | true =>
      simp only [ite_true]; have heq : symExprEq t f = true := ((Bool.and_eq_true _ _).mp h).2
      have hte := symExprEq_eq t f heq; subst hte; rw [ht] at hf; cases hf; simp only [ite_self]; exact ht
  | false => simp only [Bool.false_eq_true, ite_false, evalSym, hc, ht, hf]

/-- O(1)-amortized top-select peel: peels `.select c t f` matching `cond` directly (zero `NatTrie` lookup!),
    follows path-known `findCond conds c`, and peeks through up to `depth` unmatched outer `.select` wrappers
    via `normSelectPeel` without re-traversing surviving `t`/`f` chains. -/
private def peelSelectTop (depth : Nat) (cond : SymExpr) (taken : Bool) (conds : CondMap) (facts : List SymExpr) : SymExpr → Option SymExpr
  | .select c t f =>
      if symExprEq c cond then
        some (if taken then t else f)
      else
        match findCond conds c with
        | some true => some ((peelSelectTop depth cond taken conds facts t).getD t)
        | some false => some ((peelSelectTop depth cond taken conds facts f).getD f)
        | none =>
            match depth with
            | 0 => none
            | d + 1 =>
                match peelSelectTop d cond taken conds facts t, peelSelectTop d cond taken conds facts f with
                | some t', some f' => some (normSelectPeel c t' f')
                | some t', none => some (normSelectPeel c t' f)
                | none, some f' => some (normSelectPeel c t f')
                | none, none => none
  | .un op a =>
      match peelSelectTop depth cond taken conds facts a with
      | some a' => some (normUn op a')
      | none => none
  | .bin op a b =>
      match peelSelectTop depth cond taken conds facts a, peelSelectTop depth cond taken conds facts b with
      | some a', some b' => some (normBinPeel facts op a' b')
      | some a', none => some (normBinPeel facts op a' b)
      | none, some b' => some (normBinPeel facts op a b')
      | none, none => none
  | _ => none

private def peelSelectTopOpt (cond : SymExpr) (taken : Bool) (conds : CondMap) (facts : List SymExpr) (e : SymExpr) : SymExpr :=
  (peelSelectTop 4 cond taken conds facts e).getD e

/-- Leaf fallback: simplify any remaining `.select c t f` nested under an unknown `.select` whose `c` is in `conds`. -/
private def evalSelectWithConds (conds : CondMap) (facts : List SymExpr) : SymExpr → SymExpr
  | .select c t f =>
      match findCond conds c with
      | some true => evalSelectWithConds conds facts t
      | some false => evalSelectWithConds conds facts f
      | none => normSelect (evalSelectWithConds conds facts c)
                  (evalSelectWithConds conds facts t) (evalSelectWithConds conds facts f)
  | .un op a => normUn op (evalSelectWithConds conds facts a)
  | .bin op a b => normBinFacts facts op (evalSelectWithConds conds facts a) (evalSelectWithConds conds facts b)
  | e => e

private def peelLeaf (cond : SymExpr) (taken : Bool) (conds : CondMap) (facts : List SymExpr) : SymTree → SymTree
  | .ret vs => .ret (vs.map (peelSelectTopOpt cond taken conds facts))
  | .jmp b as => .jmp b (as.map (peelSelectTopOpt cond taken conds facts))
  | .tailcall c as => .tailcall c (as.map (peelSelectTopOpt cond taken conds facts))
  | t => t

/-- Verified `O(N log N)` `SymTree` equality modulo 1-step deterministic base-case leaf bypass,
    `NatTrie`-indexed path-known branches/loads + deferred `NatMap` effect remapping (zero `shiftDropTree`!),
    `tvecLen`/`i64Clz` fast-path matching, `.letJoin` read-only diamond matching (`.isSubtag`), and O(n)
    multi-branch `cond -> select` top-peeling with one-time `leafDef` definedness caching! -/
def symTreeEqModBypassAux (srcMod : AirMod) (fnMapH : TvStrMap AirFn) (nParams : Nat) :
    Nat → Nat → Nat → Bool → NatMap SymExpr → List SymExpr → CondMap → LoadMap → LeafMode → SymTree → SymTree → Bool
  | 0, _, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, effH, effL, noSub, substH, facts, conds, loads, leafMode, tH, tL =>
      let nextSub := if noSub then substH else substH.insert effH (.eff effL)
      match tH with
      | .branch c1 a1 b1 =>
          let c1' := substExprOpt nParams effL noSub substH c1
          match c1' with
          | .const k =>
              if k != 0 then symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH facts conds loads leafMode a1 tL
              else symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH facts conds loads leafMode b1 tL
          | _ =>
          match findCond conds c1' with
          | some true => symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH facts conds loads leafMode a1 tL
          | some false => symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH facts conds loads leafMode b1 tL
          | none =>
              match tL with
              | .branch c2 a2 b2 =>
                  let condsT := if exprFreshEffs effL c1' then insertCond conds c1' true else conds
                  let condsF := if exprFreshEffs effL c1' then insertCond conds c1' false else conds
                  symExprEq c1' c2 &&
                  symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH (addTreeBranchFacts effL c1' true facts) condsT loads .unchecked a1 a2 &&
                  symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH (addTreeBranchFacts effL c1' false facts) condsF loads .unchecked b1 b2
              | .ret vs =>
                  match tryFlatCondChain nParams effL noSub leafMode facts conds c1' (.branch c1 a1 b1) vs with
                  | .eq => true
                  | .definiteNe => false
                  | .notChain =>
                  if exprDefined nParams effL c1' && (leafIsDef leafMode || vs.all (exprDefined nParams effL)) then
                    let nextMode := nextLeafMode leafMode c1' vs
                    let factsT := addTreeBranchFacts effL c1' true facts
                    let factsF := addTreeBranchFacts effL c1' false facts
                    let condsT := insertCond conds c1' true
                    let condsF := insertCond conds c1' false
                    symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH factsT condsT loads nextMode a1 (peelLeaf c1' true conds factsT (.ret vs)) &&
                    symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH factsF condsF loads nextMode b1 (peelLeaf c1' false conds factsF (.ret vs))
                  else false
              | .jmp b2 vs =>
                  if exprDefined nParams effL c1' && (leafIsDef leafMode || vs.all (exprDefined nParams effL)) then
                    let factsT := addTreeBranchFacts effL c1' true facts
                    let factsF := addTreeBranchFacts effL c1' false facts
                    let condsT := insertCond conds c1' true
                    let condsF := insertCond conds c1' false
                    symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH factsT condsT loads .checked a1 (peelLeaf c1' true conds factsT (.jmp b2 vs)) &&
                    symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH factsF condsF loads .checked b1 (peelLeaf c1' false conds factsF (.jmp b2 vs))
                  else false
              | .tailcall c2 vs =>
                  if exprDefined nParams effL c1' && (leafIsDef leafMode || vs.all (exprDefined nParams effL)) then
                    let factsT := addTreeBranchFacts effL c1' true facts
                    let factsF := addTreeBranchFacts effL c1' false facts
                    let condsT := insertCond conds c1' true
                    let condsF := insertCond conds c1' false
                    symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH factsT condsT loads .checked a1 (peelLeaf c1' true conds factsT (.tailcall c2 vs)) &&
                    symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH factsF condsF loads .checked b1 (peelLeaf c1' false conds factsF (.tailcall c2 vs))
                  else false
              | _ => false
      | .eff e1 n1 =>
          match e1 with
          | .load addr w =>
              let addr' := substExprOpt nParams effL noSub substH addr
              match findLoad loads addr' w with
              | some prevL =>
                  symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) effL false (substH.insert effH (.eff prevL)) facts conds loads leafMode n1 tL
              | none =>
                  match tL with
                  | .eff e2 n2 =>
                      let loads' := if exprFreshEffs effL addr' then insertLoad loads addr' w effL else loads
                      symEffEq (.load addr' w) e2 &&
                      symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) (effL + 1) noSub nextSub facts conds loads' .unchecked n1 n2
                  | _ => false
          | .tvecLen sym es stCode =>
              let es' := substExprOpt nParams effL noSub substH es
              match tL with
              | .eff (.tvecLen sym2 es2 stCode2) n2 =>
                  sym == sym2 && symExprEq es' es2 && stCode == stCode2 &&
                  symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) (effL + 1) noSub nextSub facts conds .empty .unchecked n1 n2
              | .eff (.load aLen2 8) n2 =>
                  let cTag := normBinFacts facts .eq (normBinFacts facts .bitAnd es' (.const 7)) (.const 5)
                  let aHdr := normBinFacts facts .add es' (.const (-5))
                  let aLen := normBinFacts facts .add es' (.const 3)
                  match findCond conds cTag, findLoad loads aHdr 8 with
                  | some true, some prevHdr =>
                      let cSub := normBinFacts facts .eq (normBinFacts facts .bitAnd (.eff prevHdr) (.const 248)) (.const (Int64.ofNat stCode))
                      match findCond conds cSub with
                      | some true =>
                          let loads' := if exprFreshEffs effL aLen2 then insertLoad loads aLen2 8 effL else loads
                          exprDefined nParams effL es' && symExprEq aLen aLen2 &&
                          symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) (effL + 1) false
                            (substH.insert effH (normBinFacts [] .shl (.eff effL) (.const 3))) facts conds loads' .unchecked n1 n2
                      | _ => false
                  | _, _ => false
              | _ => false
          | .i64Clz es =>
              let es' := substExprOpt nParams effL noSub substH es
              match tL with
              | .eff (.i64Clz es2) n2 =>
                  symExprEq es' es2 &&
                  symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) (effL + 1) noSub nextSub facts conds .empty .unchecked n1 n2
              | _ =>
                  let cTag := normBinFacts facts .eq (normBinFacts facts .bitAnd es' (.const 7)) (.const 0)
                  match findCond conds cTag with
                  | some true =>
                      let vClz := normBinFacts facts .shl (normUn .clz (normBinFacts facts .shrS es' (.const 3))) (.const 3)
                      exprDefined nParams effL es' &&
                      symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) effL false
                        (substH.insert effH vClz) facts conds loads leafMode n1 tL
                  | _ => false
          | _ =>
              match tL with
              | .eff e2 n2 =>
                  let e1' := substEffOpt nParams effL noSub substH e1
                  symEffEq e1' e2 &&
                  let facts' := match e1' with
                    | .checkTag ev 0 => if exprFreshEffs effL ev then ev :: facts else facts
                    | _ => facts
                  let loads' := match e1' with
                    | .checkTag _ _ => loads
                    | _ => .empty
                  symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) (effL + 1) noSub nextSub facts' conds loads' .unchecked n1 n2
              | .branch c t1 t2 =>
                  match e1 with
                  | .call callee eargs =>
                      noSub &&
                      ((symTreeEq tH t2 && checkBypassArm srcMod fnMapH nParams effL facts callee eargs n1 c true t1) ||
                       (symTreeEq tH t1 && checkBypassArm srcMod fnMapH nParams effL facts callee eargs n1 c false t2))
                  | _ => false
              | _ => false
      | .letJoin l1 c1 =>
          match tL with
          | .letJoin l2 c2 =>
              symTreeEqModBypassAux srcMod fnMapH nParams fuel effH effL noSub substH facts conds loads .unchecked l1 l2 &&
              symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) (effL + 1) noSub nextSub facts conds .empty .unchecked c1 c2
          | .branch c2 (.eff (.load addr2 w2) a2) b2 =>
              match l1 with
              | .branch lc1 (.eff (.load laddr lw) (.ret [eT])) (.ret [eF]) =>
                  let lc1' := substExprOpt nParams effL noSub substH lc1
                  let laddr' := substExprOpt nParams effL noSub substH laddr
                  let eT' := substExpr nParams (effL + 1) (substH.insert effH (.eff effL)) eT
                  let eF' := substExprOpt nParams effL noSub substH eF
                  let condsT := if exprFreshEffs effL lc1' then insertCond conds lc1' true else conds
                  let condsF := if exprFreshEffs effL lc1' then insertCond conds lc1' false else conds
                  let loadsT := if exprFreshEffs effL laddr' then insertLoad loads laddr' lw effL else loads
                  symExprEq lc1' c2 && lw == w2 && symExprEq laddr' addr2 &&
                  exprDefined nParams (effL + 1) eT' && exprDefined nParams effL eF' &&
                  symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) (effL + 1) false
                    (substH.insert effH eT') (addTreeBranchFacts effL lc1' true facts) condsT loadsT .unchecked c1 a2 &&
                  symTreeEqModBypassAux srcMod fnMapH nParams fuel (effH + 1) effL false
                    (substH.insert effH eF') (addTreeBranchFacts effL lc1' false facts) condsF loads .unchecked c1 b2
              | _ => false
          | _ => false
      | .ret vs1 =>
          match tL with
          | .ret vs2 =>
              let vs1' := substListOpt nParams effL noSub substH vs1
              symExprListEq vs1' vs2 || (leafIsDef leafMode && symExprListEq vs1' (vs2.map (evalSelectWithConds conds facts)))
          | _ => false
      | .trap k1 => match tL with | .trap k2 => trapKindEq k1 k2 | _ => false
      | .tailcall c1 as1 =>
          match tL with
          | .tailcall c2 as2 =>
              let as1' := substListOpt nParams effL noSub substH as1
              c1 == c2 && (symExprListEq as1' as2 || (leafIsDef leafMode && symExprListEq as1' (as2.map (evalSelectWithConds conds facts))))
          | _ => false
      | .jmp b1 as1 =>
          match tL with
          | .jmp b2 as2 =>
              let as1' := substListOpt nParams effL noSub substH as1
              b1 == b2 && (symExprListEq as1' as2 || (leafIsDef leafMode && symExprListEq as1' (as2.map (evalSelectWithConds conds facts))))
          | _ => false

/-- O(n) single-pass bottom-up pure branch-to-select folder returning `(foldedTree, isDefinedRet1)`.
    Checks `exprDefined` ONCE at each `.ret [e]` leaf instead of rescanning the growing `.select` chain! -/
private def foldPureBranchTreeDef (nParams : Nat) : Nat → SymTree → SymTree × Bool
  | effIdx, .ret [e] => (.ret [e], exprDefined nParams effIdx e)
  | effIdx, .branch c t f =>
      let (t', dt) := foldPureBranchTreeDef nParams effIdx t
      let (f', df) := foldPureBranchTreeDef nParams effIdx f
      if dt && df && exprDefined nParams effIdx c then
        match t', f' with
        | .ret [e1], .ret [e2] => (.ret [normSelect c e1 e2], true)
        | _, _ => (.branch c t' f', false)
      else (.branch c t' f', false)
  | effIdx, .eff e next => (.eff e (foldPureBranchTreeDef nParams (effIdx + 1) next).1, false)
  | effIdx, .letJoin l cont => (.letJoin l (foldPureBranchTreeDef nParams (effIdx + 1) cont).1, false)
  | _, t => (t, false)

/-- Fold pure single-value returning branch diamonds (`branch c (ret [e1]) (ret [e2])`) bottom-up into
    `ret [normSelect c e1 e2]` in strict `O(n)` time whenever `c`, `e1`, and `e2` are guaranteed defined. -/
def foldPureBranchTree (nParams : Nat) (effIdx : Nat) (t : SymTree) : SymTree :=
  (foldPureBranchTreeDef nParams effIdx t).1

private def symTreeHasBranch : SymTree → Bool
  | .branch _ _ _ => true
  | .eff _ next => symTreeHasBranch next
  | .letJoin l c => symTreeHasBranch l || symTreeHasBranch c
  | _ => false

def symTreeEqModBypass (srcMod : AirMod) (fnMapH : TvStrMap AirFn) (nParams : Nat)
    (effIdx : Nat) (facts : List SymExpr) (tH tL : SymTree) : Bool :=
  if symTreeEq tH tL then true
  else if symTreeEqModBypassAux srcMod fnMapH nParams (symTreeHeight tH) effIdx effIdx true .empty facts .empty .empty .unchecked tH tL then true
  else if symTreeHasBranch tL then
    let tH' := foldPureBranchTree nParams effIdx tH
    let tL' := foldPureBranchTree nParams effIdx tL
    symTreeEq tH' tL' ||
    symTreeEqModBypassAux srcMod fnMapH nParams (symTreeHeight tH') effIdx effIdx true .empty facts .empty .empty .unchecked tH' tL'
  else false

private theorem symBindParams_agrees_local (slots effEnv : Nat → Option Int64)
    (ps : List VarId) (es : List SymExpr) (vals : List Int64) (m m' : NatMap SymExpr) (env env' : AirEnv)
    (hag : SymAgrees slots effEnv m env)
    (hm : es.mapM (evalSym slots effEnv) = some vals)
    (hsb : symBindParams m ps es = some m')
    (heb : envBindList env ps vals = some env') :
    SymAgrees slots effEnv m' env' := by
  induction ps generalizing es vals m env with
  | nil =>
      cases es with
      | nil =>
          cases vals with
          | nil => simp [symBindParams] at hsb; simp [envBindList] at heb; subst hsb; subst heb; exact hag
          | cons _ _ => simp [List.mapM_nil] at hm
      | cons _ _ => simp [symBindParams] at hsb
  | cons p ps ih =>
      cases es with | nil => simp [symBindParams] at hsb | cons e es' =>
          simp only [List.mapM_cons] at hm; cases he : evalSym slots effEnv e with | none => simp [he] at hm | some v =>
              cases hms : es'.mapM (evalSym slots effEnv) with | none => simp [he, hms] at hm | some vs =>
                  simp only [he, hms, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
                  subst hm; simp only [symBindParams] at hsb; simp only [envBindList] at heb
                  have hag' : SymAgrees slots effEnv (m.insert p e) (envSet env p v) := by
                    intro x e' hfind; rw [NatMap.find?_insert] at hfind; by_cases hxp : x = p
                    · subst hxp; simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hfind; subst hfind
                      exact ⟨v, he, by simp [envSet]⟩
                    · have hne : (x == p) = false := beq_false_of_ne hxp
                      simp only [hne, Bool.false_eq_true, ite_false] at hfind
                      obtain ⟨w, hw1, hw2⟩ := hag x e' hfind
                      exact ⟨w, hw1, by simp [envSet, hne, hw2]⟩
                  exact ih es' vs (m.insert p e) (envSet env p v) hag' hms hsb heb

private theorem checkBypassArm_eval_call
    (srcMod : AirMod) (slots effEnv : Nat → Option Int64) (nParams effIdx : Nat)
    (facts : List SymExpr) (callee : String) (eargs : List SymExpr) (cont : SymTree)
    (c : SymExpr) (cv : Int64) (taken : Bool) (baseBr : SymTree) (st : AirState)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (he : ∀ j, j < effIdx → (effEnv j).isSome = true)
    (hfa : Low3FactsHold slots effEnv facts)
    (hfr : ∀ e, e ∈ facts → FreshEffs effIdx e)
    (hc : evalSym slots effEnv c = some cv)
    (ht : (cv != 0) = taken)
    (hba : checkBypassArm srcMod (buildAirFnMap srcMod.funcs) nParams effIdx facts callee eargs cont c taken baseBr = true) :
    ∃ vs rv v fc,
      eargs.mapM (evalSym slots effEnv) = some vs ∧
      evalSym slots effEnv rv = some v ∧
      baseBr = substSymTreeEff effIdx rv cont ∧
      pureContDefined nParams (effIdx + 1) cont = true ∧
      evalAirFn srcMod callee vs st fc = .done (.ret [v] st.trace) := by
  simp only [checkBypassArm, buildAirFnMap_find?, Bool.and_eq_true] at hba
  obtain ⟨⟨⟨hcont, _⟩, heargs⟩, hcf⟩ := hba
  obtain ⟨vs, hmap, hlen⟩ := exprDefined_list_eval slots effEnv nParams effIdx hs he eargs heargs
  cases hf : srcMod.funcs.find? (fun f => f.name == callee) with | none => simp [hf] at hcf | some cf =>
      simp only [hf, Bool.and_eq_true] at hcf; cases hcf; rename_i _ hblks; cases hcb : cf.blks with
      | nil => simp [hcb] at hblks | cons cb0 _ =>
          cases hsb : symBindParams .empty cf.params eargs with | none => simp [hcb, hsb] at hblks | some cm0 =>
              simp only [hcb, hsb] at hblks; rw [<- hcb] at hblks
              cases hct : symExecAirTreeFast srcMod cf (buildAirFnMap srcMod.funcs) (buildAirBlkMap cf.blks) [] [] 16 cm0
                  (addTreeBranchFacts effIdx c taken facts) effIdx cb0.insts cb0.term with
              | none => rw [hct] at hblks; cases hblks | some ctree =>
                  rw [hct] at hblks; dsimp only at hblks; cases hret : extractBypassRet? c taken ctree with
                  | none => simp [hret] at hblks | some rv =>
                      simp only [hret, Bool.and_eq_true] at hblks; cases hblks; rename_i hrvDef hBaseEq
                      obtain ⟨v, hv⟩ := exprDefined_eval slots effEnv nParams effIdx hs he rv hrvDef
                      have hplen : cf.params.length = vs.length := (symBindParams_len .empty cm0 cf.params eargs hsb).trans hlen.symm
                      cases heb : envBindList emptyEnv cf.params vs with
                      | none =>
                          have his := envBindList_isSome_iff emptyEnv cf.params vs; rw [heb, hplen] at his; simp at his
                      | some envC =>
                          have hag : SymAgrees slots effEnv cm0 envC :=
                            symBindParams_agrees_local slots effEnv cf.params eargs vs .empty cm0 emptyEnv envC
                              (fun _ _ hf0 => by cases hf0) hmap hsb heb
                          have hcmFr : MapFresh effIdx cm0 :=
                            symBindParams_fresh effIdx cf.params eargs .empty cm0 (fun _ _ hf0 => by cases hf0)
                              (fun e hm => exprDefined_fresh nParams effIdx e ((List.all_eq_true.mp heargs) e hm)) hsb
                          have hfa' := addTreeBranchFacts_sound slots effEnv effIdx c cv taken facts hfa hc ht
                          have hfr' := addTreeBranchFacts_fresh effIdx c taken facts hfr
                          have hct' : symExecAirTree srcMod cf [] [] 16 cm0 (addTreeBranchFacts effIdx c taken facts) effIdx cb0.insts cb0.term = some ctree := hct
                          obtain ⟨hSnd, _⟩ := symExecAirTree_sound srcMod 16 cf [] [] cm0 _ effIdx cb0.insts cb0.term ctree slots effEnv envC st
                            hag hcmFr hfa' hfr' hct'
                          obtain ⟨_, hBwd⟩ := hSnd (fun _ _ _ _ => .timeout) (fun _ _ _ _ => .timeout)
                            (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                          have hEvalC : evalSymTree (fun _ _ _ _ => .timeout) (fun _ _ _ _ => .timeout) slots effIdx effEnv ctree st 0 = .done (.ret [v] st.trace) := by
                            cases ctree with
                            | ret rvs =>
                                cases rvs with | nil => simp [extractBypassRet?] at hret | cons r0 rs =>
                                    cases rs with | cons _ _ => simp [extractBypassRet?] at hret | nil =>
                                        simp only [extractBypassRet?, Option.some.injEq] at hret; subst hret
                                        simp [evalSymTree, List.mapM_cons, List.mapM_nil, hv]
                            | branch c' tBr fBr =>
                                simp only [extractBypassRet?] at hret; split at hret
                                . rename_i hceq; have hce := symExprEq_eq c' c hceq; subst hce; cases taken with
                                  | true =>
                                      simp only [ite_true] at hret; cases tBr with
                                      | ret rvs =>
                                          cases rvs with | nil => simp at hret | cons r0 rs =>
                                              cases rs with | cons _ _ => simp at hret | nil =>
                                                  simp only [Option.some.injEq] at hret; subst hret
                                                  simp [evalSymTree, List.mapM_cons, List.mapM_nil, hc, ht, hv]
                                      | _ => simp at hret
                                  | false =>
                                      simp only [Bool.false_eq_true, ite_false] at hret; cases fBr with
                                      | ret rvs =>
                                          cases rvs with | nil => simp at hret | cons r0 rs =>
                                              cases rs with | cons _ _ => simp at hret | nil =>
                                                  simp only [Option.some.injEq] at hret; subst hret
                                                  simp [evalSymTree, List.mapM_cons, List.mapM_nil, hc, ht, hv]
                                      | _ => simp at hret
                                · cases hret
                            | _ => simp [extractBypassRet?] at hret
                          obtain ⟨fc, hfc⟩ := hBwd (.ret [v] st.trace) 0
                            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) hEvalC
                          exact ⟨vs, rv, v, fc, hmap, hv, (symTreeEq_eq _ _ hBaseEq).symm, hcont,
                            by simp only [evalAirFn, findFn?, hf, hcb, heb]; exact hfc⟩

private theorem symEffEq_eq_local (a b : SymEff) (h : symEffEq a b = true) : a = b := by
  have ht : symTreeEq (.eff a (.trap .tagFail)) (.eff b (.trap .tagFail)) = true := by simp [symTreeEq, trapKindEq, h]
  have := symTreeEq_eq _ _ ht; injection this

private theorem evalAirFn_det_local (mod : AirMod) (nm : String) (args : List Int64) (st : AirState)
    (o1 o2 : Obs) (f1 f2 : Nat)
    (h1 : evalAirFn mod nm args st f1 = .done o1) (h2 : evalAirFn mod nm args st f2 = .done o2) : o1 = o2 := by
  have hm1 := (evalAir_mono_aux f1).2 mod nm args st o1 (Nat.max f1 f2) (Nat.le_max_left _ _) h1
  have hm2 := (evalAir_mono_aux f2).2 mod nm args st o2 (Nat.max f1 f2) (Nat.le_max_right _ _) h2
  rw [hm1] at hm2; cases hm2; rfl

private theorem symExprListEq_eq_local : ∀ (a b : List SymExpr), symExprListEq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [symExprListEq, Bool.and_eq_true] at h
      rw [symExprEq_eq x y h.1, symExprListEq_eq_local xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [symExprListEq] at h

private def CondsHold (slots effEnv : Nat → Option Int64) (conds : CondMap) : Prop :=
  ∀ ks p, conds.find? ks = some p → ∃ vc, evalSym slots effEnv p.1 = some vc ∧ (vc != 0) = p.2

private def CondsFresh (effIdx : Nat) (conds : CondMap) : Prop :=
  ∀ ks p, conds.find? ks = some p → FreshEffs effIdx p.1

private def LoadsHold (slots effEnv : Nat → Option Int64) (st : AirState) (loads : LoadMap) : Prop :=
  ∀ ks p, loads.find? ks = some p → ∃ va, evalSym slots effEnv p.1 = some va ∧ effEnv p.2.2 = some (memReadBytes st.mem va p.2.1)

private def LoadsFresh (effIdx : Nat) (loads : LoadMap) : Prop :=
  ∀ ks p, loads.find? ks = some p → FreshEffs effIdx p.1 ∧ p.2.2 < effIdx

private theorem condsHold_update (slots effEnv : Nat → Option Int64) (k : Nat) (v : Int64)
    (conds : CondMap) (hc : CondsHold slots effEnv conds) (hfr : CondsFresh k conds) :
    CondsHold slots (fun j => if j == k then some v else effEnv j) conds := by
  intro ks p hp
  obtain ⟨vc, hvc, htk⟩ := hc ks p hp
  exact ⟨vc, (evalSym_update_fresh slots effEnv k v p.1 (hfr ks p hp)).trans hvc, htk⟩

private theorem loadsHold_update (slots effEnv : Nat → Option Int64) (st : AirState) (k : Nat) (v : Int64)
    (loads : LoadMap) (hl : LoadsHold slots effEnv st loads) (hfr : LoadsFresh k loads) :
    LoadsHold slots (fun j => if j == k then some v else effEnv j) st loads := by
  intro ks p hp
  obtain ⟨va, hva, hek⟩ := hl ks p hp
  obtain ⟨hfrp, hlt⟩ := hfr ks p hp
  have hne : (p.2.2 == k) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
  exact ⟨va, (evalSym_update_fresh slots effEnv k v p.1 hfrp).trans hva, by simp [hne, hek]⟩

private theorem effEnv_update_none (effEnv : Nat → Option Int64) (k : Nat) (v : Int64)
    (hNone : ∀ j, k ≤ j → effEnv j = none) :
    ∀ j, k + 1 ≤ j → (if j == k then some v else effEnv j) = none := by
  intro j hj
  have hne : (j == k) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ite_false]
  exact hNone j (by omega)

private theorem findCond_sound (slots effEnv : Nat → Option Int64) (conds : CondMap)
    (hc : CondsHold slots effEnv conds) (c : SymExpr) (b : Bool) (hf : findCond conds c = some b) :
    ∃ vc, evalSym slots effEnv c = some vc ∧ (vc != 0) = b := by
  unfold findCond at hf
  cases h : conds.find? (encExpr c []) with | none => simp [h] at hf | some p =>
      simp only [h] at hf; cases heq : symExprEq p.1 c with | false => simp [heq] at hf | true =>
          simp only [heq, ite_true, Option.some.injEq] at hf; subst hf; rw [<- symExprEq_eq p.1 c heq]; exact hc _ p h

private theorem findLoad_sound (slots effEnv : Nat → Option Int64) (st : AirState) (effIdx : Nat)
    (loads : LoadMap) (hl : LoadsHold slots effEnv st loads) (hfr : LoadsFresh effIdx loads)
    (addr : SymExpr) (w prevK : Nat) (hf : findLoad loads addr w = some prevK) :
    prevK < effIdx ∧ ∃ va, evalSym slots effEnv addr = some va ∧ effEnv prevK = some (memReadBytes st.mem va w) := by
  unfold findLoad at hf
  cases h : loads.find? (w :: encExpr addr []) with | none => simp [h] at hf | some p =>
      simp only [h] at hf; cases hpr : (p.2.1 == w && symExprEq p.1 addr) with | false => simp [hpr] at hf | true =>
          simp only [hpr, ite_true, Option.some.injEq] at hf; subst hf; simp only [Bool.and_eq_true, beq_iff_eq] at hpr
          refine (.intro ((hfr _ p h).2) ?_); rw [<- symExprEq_eq p.1 addr hpr.2, <- hpr.1]; exact hl _ p h

private theorem insertCond_sound (slots effEnv : Nat → Option Int64) (effL : Nat) (conds : CondMap)
    (hch : CondsHold slots effEnv conds) (hcfr : CondsFresh effL conds)
    (c : SymExpr) (tk : Bool) (vc : Int64) (hvc : evalSym slots effEnv c = some vc) (htk : (vc != 0) = tk) :
    CondsHold slots effEnv (if exprFreshEffs effL c then insertCond conds c tk else conds) ∧
    CondsFresh effL (if exprFreshEffs effL c then insertCond conds c tk else conds) := by
  cases hfr1 : exprFreshEffs effL c with
  | false => simp only [Bool.false_eq_true, ite_false]; exact (.intro hch hcfr) | true =>
      simp only [ite_true]; refine (.intro (fun ks p hp => ?_) (fun ks p hp => ?_))
      · rcases NatTrie.find?_insert_mem conds (encExpr c []) (c, tk) ks p hp with ⟨_, h2⟩ | hm
        · subst h2; exact ⟨vc, hvc, htk⟩
        · exact hch ks p hm
      · rcases NatTrie.find?_insert_mem conds (encExpr c []) (c, tk) ks p hp with ⟨_, h2⟩ | hm
        · subst h2; exact exprFreshEffs_sound effL c hfr1
        · exact hcfr ks p hm

private theorem insertCond_sound_direct (slots effEnv : Nat → Option Int64) (effL : Nat) (conds : CondMap)
    (hch : CondsHold slots effEnv conds) (hcfr : CondsFresh effL conds)
    (c : SymExpr) (tk : Bool) (vc : Int64) (hvc : evalSym slots effEnv c = some vc)
    (htk : (vc != 0) = tk) (hfr : FreshEffs effL c) :
    CondsHold slots effEnv (insertCond conds c tk) ∧ CondsFresh effL (insertCond conds c tk) := by
  refine ⟨fun ks p hp => ?_, fun ks p hp => ?_⟩
  · rcases NatTrie.find?_insert_mem conds (encExpr c []) (c, tk) ks p hp with ⟨_, h2⟩ | hm
    · subst h2; exact ⟨vc, hvc, htk⟩
    · exact hch ks p hm
  · rcases NatTrie.find?_insert_mem conds (encExpr c []) (c, tk) ks p hp with ⟨_, h2⟩ | hm
    · subst h2; exact hfr
    · exact hcfr ks p hm

private theorem evalSym_peelSelectTopAux (slots effEnv : Nat → Option Int64)
    (cond : SymExpr) (cv : Int64) (taken : Bool) (conds : CondMap) (facts : List SymExpr)
    (hc0 : evalSym slots effEnv cond = some cv) (htk0 : (cv != 0) = taken)
    (hch : CondsHold slots effEnv conds) (hfa : Low3FactsHold slots effEnv facts) :
    ∀ (e : SymExpr) (depth : Nat) (v : Int64), evalSym slots effEnv e = some v →
      evalSym slots effEnv ((peelSelectTop depth cond taken conds facts e).getD e) = some v
  | .const _, _, _, he => he
  | .slot _, _, _, he => he
  | .eff _, _, _, he => he
  | .un op a, depth, v, he => by
      simp only [evalSym] at he
      cases ha : evalSym slots effEnv a with
      | none => simp [ha] at he
      | some va =>
          simp only [ha, Option.map_some, Option.some.injEq] at he; subst he
          simp only [peelSelectTop]
          cases hp : peelSelectTop depth cond taken conds facts a with
          | none => simp only [Option.getD_none, evalSym, ha, Option.map_some]
          | some a' =>
              have ha' : evalSym slots effEnv a' = some va := by
                have h := evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa a depth va ha
                simpa [hp] using h
              simp only [Option.getD_some]; exact evalSym_normUn slots effEnv op a' va ha'
  | .bin op a b, depth, v, he => by
      simp only [evalSym] at he; cases ha : evalSym slots effEnv a with | none => simp [ha] at he | some va =>
          cases hb : evalSym slots effEnv b with | none => simp [ha, hb] at he | some vb =>
              simp only [ha, hb, Option.some.injEq] at he; subst he; simp only [peelSelectTop]
              cases hpa : peelSelectTop depth cond taken conds facts a with
              | none =>
                  cases hpb : peelSelectTop depth cond taken conds facts b with
                  | none => simp only [Option.getD_none, evalSym, ha, hb] | some b' =>
                      have hb' : evalSym slots effEnv b' = some vb := by
                        have h := evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa b depth vb hb
                        simpa [hpb] using h
                      simp only [Option.getD_some]
                      exact evalSym_normBinPeel slots effEnv facts hfa op a b' va vb ha hb'
              | some a' =>
                  have ha' : evalSym slots effEnv a' = some va := by
                    have h := evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa a depth va ha
                    simpa [hpa] using h
                  cases hpb : peelSelectTop depth cond taken conds facts b with
                  | none =>
                      simp only [Option.getD_some]
                      exact evalSym_normBinPeel slots effEnv facts hfa op a' b va vb ha' hb
                  | some b' =>
                      have hb' : evalSym slots effEnv b' = some vb := by
                        have h := evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa b depth vb hb
                        simpa [hpb] using h
                      simp only [Option.getD_some]
                      exact evalSym_normBinPeel slots effEnv facts hfa op a' b' va vb ha' hb'
  | .select c t f, depth, v, he => by
      simp only [evalSym] at he; cases hc : evalSym slots effEnv c with | none => simp [hc] at he | some vc =>
          cases ht : evalSym slots effEnv t with | none => simp [hc, ht] at he | some vt =>
              cases hf : evalSym slots effEnv f with | none => simp [hc, ht, hf] at he | some vf =>
                  simp only [hc, ht, hf, Option.some.injEq] at he; subst he; simp only [peelSelectTop]
                  cases heqc : symExprEq c cond with
                  | true =>
                      have hce := symExprEq_eq c cond heqc; subst hce; rw [hc0] at hc; cases hc; cases taken with
                      | true => simp only [ite_true, Option.getD_some, htk0]; exact ht
                      | false => simp only [ite_true, Bool.false_eq_true, ite_false, Option.getD_some, htk0]; exact hf
                  | false =>
                      simp only [Bool.false_eq_true, ite_false]; cases hfc : findCond conds c with
                      | none =>
                          cases depth with | zero => simp only [Option.getD_none, evalSym, hc, ht, hf] | succ d =>
                              cases hpt : peelSelectTop d cond taken conds facts t with
                              | none =>
                                  cases hpf : peelSelectTop d cond taken conds facts f with
                                  | none => simp only [hpt, hpf, Option.getD_none, evalSym, hc, ht, hf] | some f' =>
                                      have hf' : evalSym slots effEnv f' = some vf := by
                                        have h := evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa f d vf hf
                                        simpa [hpf] using h
                                      simp only [hpt, hpf, Option.getD_some]
                                      exact evalSym_normSelectPeel slots effEnv c t f' vc vt vf hc ht hf'
                              | some t' =>
                                  have ht' : evalSym slots effEnv t' = some vt := by
                                    have h := evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa t d vt ht
                                    simpa [hpt] using h
                                  cases hpf : peelSelectTop d cond taken conds facts f with
                                  | none =>
                                      simp only [hpt, hpf, Option.getD_some]
                                      exact evalSym_normSelectPeel slots effEnv c t' f vc vt vf hc ht' hf
                                  | some f' =>
                                      have hf' : evalSym slots effEnv f' = some vf := by
                                        have h := evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa f d vf hf
                                        simpa [hpf] using h
                                      simp only [hpt, hpf, Option.getD_some]
                                      exact evalSym_normSelectPeel slots effEnv c t' f' vc vt vf hc ht' hf'
                      | some tk =>
                          obtain ⟨vc', hvc', htk⟩ := findCond_sound slots effEnv conds hch c tk hfc
                          rw [hc] at hvc'; cases hvc'; cases tk with
                          | true =>
                              simp only [Option.getD_some, htk, ite_true]
                              exact evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa t depth vt ht
                          | false =>
                              simp only [Option.getD_some, htk, Bool.false_eq_true, ite_false]
                              exact evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa f depth vf hf

private theorem evalSym_peelSelectTop (slots effEnv : Nat → Option Int64)
    (cond : SymExpr) (cv : Int64) (taken : Bool) (conds : CondMap) (facts : List SymExpr)
    (hc0 : evalSym slots effEnv cond = some cv) (htk0 : (cv != 0) = taken)
    (hch : CondsHold slots effEnv conds) (hfa : Low3FactsHold slots effEnv facts) :
    ∀ e v, evalSym slots effEnv e = some v →
      evalSym slots effEnv (peelSelectTopOpt cond taken conds facts e) = some v :=
  fun e v he => evalSym_peelSelectTopAux slots effEnv cond cv taken conds facts hc0 htk0 hch hfa e 4 v he

private theorem evalSym_evalSelectWithConds (slots effEnv : Nat → Option Int64)
    (conds : CondMap) (facts : List SymExpr)
    (hch : CondsHold slots effEnv conds) (hfa : Low3FactsHold slots effEnv facts) :
    ∀ e v, evalSym slots effEnv e = some v →
      evalSym slots effEnv (evalSelectWithConds conds facts e) = some v
  | .const _, _, he => he
  | .slot _, _, he => he
  | .eff _, _, he => he
  | .un op a, v, he => by
      simp only [evalSym] at he
      cases ha : evalSym slots effEnv a with
      | none => simp [ha] at he
      | some va =>
          simp only [ha, Option.map_some, Option.some.injEq] at he; subst he
          exact evalSym_normUn slots effEnv op _ va (evalSym_evalSelectWithConds slots effEnv conds facts hch hfa a va ha)
  | .bin op a b, v, he => by
      simp only [evalSym] at he
      cases ha : evalSym slots effEnv a with
      | none => simp [ha] at he
      | some va =>
          cases hb : evalSym slots effEnv b with
          | none => simp [ha, hb] at he
          | some vb =>
              simp only [ha, hb, Option.some.injEq] at he; subst he
              exact evalSym_normBinFacts slots effEnv facts hfa op _ _ va vb
                (evalSym_evalSelectWithConds slots effEnv conds facts hch hfa a va ha)
                (evalSym_evalSelectWithConds slots effEnv conds facts hch hfa b vb hb)
  | .select c t f, v, he => by
      simp only [evalSym] at he
      cases hc : evalSym slots effEnv c with
      | none => simp [hc] at he
      | some vc =>
          cases ht : evalSym slots effEnv t with
          | none => simp [hc, ht] at he
          | some vt =>
              cases hf : evalSym slots effEnv f with
              | none => simp [hc, ht, hf] at he
              | some vf =>
                  simp only [hc, ht, hf, Option.some.injEq] at he; subst he
                  simp only [evalSelectWithConds]
                  cases hfc : findCond conds c with
                  | none =>
                      exact evalSym_normSelect slots effEnv _ _ _ vc vt vf
                        (evalSym_evalSelectWithConds slots effEnv conds facts hch hfa c vc hc)
                        (evalSym_evalSelectWithConds slots effEnv conds facts hch hfa t vt ht)
                        (evalSym_evalSelectWithConds slots effEnv conds facts hch hfa f vf hf)
                  | some tk =>
                      obtain ⟨vc', hvc', htk⟩ := findCond_sound slots effEnv conds hch c tk hfc
                      rw [hc] at hvc'; cases hvc'
                      cases tk with
                      | true =>
                          simp only [htk, ite_true]
                          exact evalSym_evalSelectWithConds slots effEnv conds facts hch hfa t vt ht
                      | false =>
                          simp only [htk, Bool.false_eq_true, ite_false]
                          exact evalSym_evalSelectWithConds slots effEnv conds facts hch hfa f vf hf

private theorem list_mapM_eq_of_pointwise (slots effEnv : Nat → Option Int64) (f : SymExpr → SymExpr)
    (es : List SymExpr)
    (hdef : ∀ e, e ∈ es → (evalSym slots effEnv e).isSome = true)
    (hpt : ∀ e v, evalSym slots effEnv e = some v → evalSym slots effEnv (f e) = some v) :
    (es.map f).mapM (evalSym slots effEnv) = es.mapM (evalSym slots effEnv) := by
  induction es with | nil => rfl | cons e rest ih =>
      have hd0 := hdef e List.mem_cons_self; cases he0 : evalSym slots effEnv e with
      | none => simp [he0] at hd0 | some v =>
          simp only [List.map_cons, List.mapM_cons, he0, hpt e v he0,
            ih (fun x hx => hdef x (List.mem_cons_of_mem e hx))]

private def LeafEvalDefined (slots effEnvL : Nat → Option Int64) : SymTree → Prop
  | .ret vs => ∀ e, e ∈ vs → (evalSym slots effEnvL e).isSome = true
  | .jmp _ vs => ∀ e, e ∈ vs → (evalSym slots effEnvL e).isSome = true
  | .tailcall _ vs => ∀ e, e ∈ vs → (evalSym slots effEnvL e).isSome = true
  | _ => True

private theorem leafEvalDefined_of_all_exprDefined (slots effEnv : Nat → Option Int64) (nParams effL : Nat)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (heL : ∀ j, j < effL → (effEnv j).isSome = true)
    (vs : List SymExpr) (hvs : vs.all (exprDefined nParams effL) = true) :
    ∀ e, e ∈ vs → (evalSym slots effEnv e).isSome = true := by
  intro e hm
  have hd : exprDefined nParams effL e = true := (List.all_eq_true.mp hvs) e hm
  obtain ⟨v, hv⟩ := exprDefined_eval slots effEnv nParams effL hs heL e hd
  simp [hv]

private theorem leafEvalDefined_map_peel (slots effEnv : Nat → Option Int64)
    (cond : SymExpr) (cv : Int64) (taken : Bool) (conds : CondMap) (facts : List SymExpr)
    (hc0 : evalSym slots effEnv cond = some cv) (htk0 : (cv != 0) = taken)
    (hch : CondsHold slots effEnv conds) (hfa : Low3FactsHold slots effEnv facts)
    (vs : List SymExpr) (hdef : ∀ e, e ∈ vs → (evalSym slots effEnv e).isSome = true) :
    ∀ e, e ∈ vs.map (peelSelectTopOpt cond taken conds facts) → (evalSym slots effEnv e).isSome = true := by
  intro e hm
  obtain ⟨e0, hm0, rfl⟩ := List.mem_map.mp hm
  have hd0 := hdef e0 hm0
  cases he0 : evalSym slots effEnv e0 with | none => simp [he0] at hd0 | some v =>
      rw [evalSym_peelSelectTop slots effEnv cond cv taken conds facts hc0 htk0 hch hfa e0 v he0]; rfl

private theorem insertLoad_sound (slots effEnv : Nat → Option Int64) (st : AirState) (effL : Nat) (loads : LoadMap)
    (hlh : LoadsHold slots effEnv st loads) (hlfr : LoadsFresh effL loads)
    (addr : SymExpr) (w : Nat) (va : Int64) (hva : evalSym slots effEnv addr = some va) :
    let lv := memReadBytes st.mem va w
    let effEnv' := fun j => if j == effL then some lv else effEnv j
    LoadsHold slots effEnv' st (if exprFreshEffs effL addr then insertLoad loads addr w effL else loads) ∧
    LoadsFresh (effL + 1) (if exprFreshEffs effL addr then insertLoad loads addr w effL else loads) := by
  intro lv effEnv'
  have hlhOld := loadsHold_update slots effEnv st effL lv loads hlh hlfr
  have hlfrOld : LoadsFresh (effL + 1) loads :=
    fun ks p hp => ⟨freshEffs_mono (Nat.le_succ _) (hlfr ks p hp).1, Nat.lt_succ_of_lt (hlfr ks p hp).2⟩
  cases hfrA : exprFreshEffs effL addr with
  | false => simp only [Bool.false_eq_true, ite_false]; exact (.intro hlhOld hlfrOld) | true =>
      simp only [ite_true]; refine (.intro (fun ks p hp => ?_) (fun ks p hp => ?_))
      · rcases NatTrie.find?_insert_mem loads (w :: encExpr addr []) (addr, w, effL) ks p hp with ⟨_, h2⟩ | hm
        · subst h2; exact ⟨va, (evalSym_update_fresh slots effEnv effL lv addr (exprFreshEffs_sound effL addr hfrA)).trans hva, by simp [effEnv', lv]⟩
        · exact hlhOld ks p hm
      · rcases NatTrie.find?_insert_mem loads (w :: encExpr addr []) (addr, w, effL) ks p hp with ⟨_, h2⟩ | hm
        · subst h2; exact ⟨freshEffs_mono (Nat.le_succ _) (exprFreshEffs_sound effL addr hfrA), Nat.lt_succ_self effL⟩
        · exact hlfrOld ks p hm

private theorem exprDefined_freshEffs (nParams effIdx : Nat) :
    ∀ e, exprDefined nParams effIdx e = true → FreshEffs effIdx e
  | .const _, _ => trivial
  | .slot _, _ => trivial
  | .eff j, h => by simp [exprDefined] at h; exact h
  | .un _ a, h => exprDefined_freshEffs nParams effIdx a h
  | .bin _ a b, h => by simp only [exprDefined, Bool.and_eq_true] at h; exact ⟨exprDefined_freshEffs nParams effIdx a h.1, exprDefined_freshEffs nParams effIdx b h.2⟩
  | .select c t f, h => by
      simp only [exprDefined, Bool.and_eq_true] at h
      exact ⟨exprDefined_freshEffs nParams effIdx c h.1.1, exprDefined_freshEffs nParams effIdx t h.1.2, exprDefined_freshEffs nParams effIdx f h.2⟩

private theorem evalSymTree_eff_step_subst
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (slots effEnvH effEnvL : Nat → Option Int64) (nParams effH effL : Nat) (noSub : Bool) (substH : NatMap SymExpr)
    (hs : ∀ i, i < nParams → (slots i).isSome = true) (heL : ∀ j, j < effL → (effEnvL j).isSome = true)
    (hNoneH : ∀ j, effH ≤ j → effEnvH j = none) (hNoneL : ∀ j, effL ≤ j → effEnvL j = none)
    (hok : EffSubstOk slots effEnvH effEnvL nParams effH effL noSub substH)
    (e1 : SymEff) (hnc : ∀ c as, e1 ≠ .call c as) (hnt : ∀ ev t, e1 ≠ .checkTag ev t) (hnl : ∀ a w, e1 ≠ .load a w)
    (n1 n2 : SymTree) (st : AirState) (o : Obs) (f1 : Nat) (fwd : Bool)
    (hstep : ∀ (v : Int64) (st' : AirState),
      evalSymTree onCall onCut slots (if fwd then effH + 1 else effL + 1)
        (if fwd then (fun j => if j == effH then some v else effEnvH j) else (fun j => if j == effL then some v else effEnvL j))
        (if fwd then n1 else n2) st' f1 = .done o →
      ∃ f2, evalSymTree onCall onCut slots (if fwd then effL + 1 else effH + 1)
        (if fwd then (fun j => if j == effL then some v else effEnvL j) else (fun j => if j == effH then some v else effEnvH j))
        (if fwd then n2 else n1) st' f2 = .done o)
    (hev : evalSymTree onCall onCut slots (if fwd then effH else effL) (if fwd then effEnvH else effEnvL)
      (if fwd then .eff e1 n1 else .eff (substEffOpt nParams effL noSub substH e1) n2) st f1 = .done o) :
    ∃ f2, evalSymTree onCall onCut slots (if fwd then effL else effH) (if fwd then effEnvL else effEnvH)
      (if fwd then .eff (substEffOpt nParams effL noSub substH e1) n2 else .eff e1 n1) st f2 = .done o := by
  have hevE := evalSym_substExprOpt slots effEnvH effEnvL nParams effH effL noSub substH hs heL hNoneH hNoneL hok
  have hevL := list_mapM_substListOpt slots effEnvH effEnvL nParams effH effL noSub substH hs heL hNoneH hNoneL hok
  cases e1 with
  | call c as => exact False.elim (hnc c as rfl) | checkTag ev t => exact False.elim (hnt ev t rfl)
  | load a w => exact False.elim (hnl a w rfl) | divS a b =>
      have ha := hevE a; have hb := hevE b
      have hSub : substEffOpt nParams effL noSub substH (.divS a b) = .divS (substExprOpt nParams effL noSub substH a) (substExprOpt nParams effL noSub substH b) := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases haL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH a) <;>
      cases hbL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH b)
      all_goals (have haH := ha.trans haL; have hbH := hb.trans hbL)
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH] at hev ⊢ <;> exact ⟨0, hev⟩
      . rename_i va vb; cases hc : (vb == 0) with
        | true => cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH, hc] at hev ⊢ <;> exact ⟨0, hev⟩
        | false =>
            cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH, hc] at hev ⊢
            · exact hstep _ st hev
            · exact hstep _ st hev
  | remS a b =>
      have ha := hevE a; have hb := hevE b
      have hSub : substEffOpt nParams effL noSub substH (.remS a b) = .remS (substExprOpt nParams effL noSub substH a) (substExprOpt nParams effL noSub substH b) := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases haL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH a) <;>
      cases hbL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH b)
      all_goals (have haH := ha.trans haL; have hbH := hb.trans hbL)
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH] at hev ⊢ <;> exact ⟨0, hev⟩
      . rename_i va vb; cases hc : (vb == 0) with
        | true => cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH, hc] at hev ⊢ <;> exact ⟨0, hev⟩
        | false =>
            cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hbL, haH, hbH, hc] at hev ⊢
            · exact hstep _ st hev
            · exact hstep _ st hev
  | checkBounds i l =>
      have hi := hevE i; have hl := hevE l
      have hSub : substEffOpt nParams effL noSub substH (.checkBounds i l) = .checkBounds (substExprOpt nParams effL noSub substH i) (substExprOpt nParams effL noSub substH l) := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases hiL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH i) <;>
      cases hlL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH l)
      all_goals (have hiH := hi.trans hiL; have hlH := hl.trans hlL)
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hiL, hlL, hiH, hlH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hiL, hlL, hiH, hlH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hiL, hlL, hiH, hlH] at hev ⊢ <;> exact ⟨0, hev⟩
      . rename_i vi vl; cases hc : (decide (vi.toInt < 0) || decide (vi.toInt >= vl.toInt)) with
        | true => cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hiL, hlL, hiH, hlH, hc] at hev ⊢ <;> exact ⟨0, hev⟩
        | false =>
            cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hiL, hlL, hiH, hlH, hc] at hev ⊢
            · exact hstep _ st hev
            · exact hstep _ st hev
  | store a v w =>
      have ha := hevE a; have hv := hevE v
      have hSub : substEffOpt nParams effL noSub substH (.store a v w) = .store (substExprOpt nParams effL noSub substH a) (substExprOpt nParams effL noSub substH v) w := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases haL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH a) <;>
      cases hvL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH v)
      all_goals (have haH := ha.trans haL; have hvH := hv.trans hvL)
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hvL, haH, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hvL, haH, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hvL, haH, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
      · cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, haL, hvL, haH, hvH] at hev ⊢
        · exact hstep _ _ hev
        · exact hstep _ _ hev
  | callRt nm as =>
      have hm := hevL as
      have hSub : substEffOpt nParams effL noSub substH (.callRt nm as) = .callRt nm (substListOpt nParams effL noSub substH as) := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases hmL : (substListOpt nParams effL noSub substH as).mapM (evalSym slots effEnvL) with
      | none =>
          have hmH := hm.trans hmL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hmL, hmH] at hev ⊢ <;> exact ⟨0, hev⟩
      | some vs =>
          have hmH := hm.trans hmL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hmL, hmH] at hev ⊢
          · exact hstep _ _ hev
          · exact hstep _ _ hev
  | tvecLen nm v k =>
      have hv := hevE v
      have hSub : substEffOpt nParams effL noSub substH (.tvecLen nm v k) = .tvecLen nm (substExprOpt nParams effL noSub substH v) k := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases hvL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH v) with
      | none =>
          have hvH := hv.trans hvL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hvL, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
      | some vv =>
          have hvH := hv.trans hvL
          cases hc : (tvAnd64 vv 7 == 5 && tvAnd64 (memReadBytes st.mem (vv + (-5)) 8) 248 == Int64.ofNat k) <;>
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hvL, hvH, hc] at hev ⊢
          all_goals exact hstep _ _ hev
  | i64Clz v =>
      have hv := hevE v
      have hSub : substEffOpt nParams effL noSub substH (.i64Clz v) = .i64Clz (substExprOpt nParams effL noSub substH v) := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases hvL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH v) with
      | none =>
          have hvH := hv.trans hvL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hvL, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
      | some vv =>
          have hvH := hv.trans hvL; cases hc : (tvAnd64 vv 7 == 0) <;>
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hvL, hvH, hc] at hev ⊢
          all_goals exact hstep _ _ hev
  | printI64 v =>
      have hv := hevE v
      have hSub : substEffOpt nParams effL noSub substH (.printI64 v) = .printI64 (substExprOpt nParams effL noSub substH v) := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases hvL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH v) with
      | none =>
          have hvH := hv.trans hvL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hvL, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
      | some vv =>
          have hvH := hv.trans hvL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hvL, hvH] at hev ⊢
          · exact hstep _ _ hev
          · exact hstep _ _ hev
  | allocFresh sz =>
      have hv := hevE sz
      have hSub : substEffOpt nParams effL noSub substH (.allocFresh sz) = .allocFresh (substExprOpt nParams effL noSub substH sz) := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases hvL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH sz) with
      | none =>
          have hvH := hv.trans hvL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hvL, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
      | some vv =>
          have hvH := hv.trans hvL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hvL, hvH] at hev ⊢
          · exact hstep _ _ hev
          · exact hstep _ _ hev
  | reuseInPlace b sz =>
      have hb := hevE b
      have hSub : substEffOpt nParams effL noSub substH (.reuseInPlace b sz) = .reuseInPlace (substExprOpt nParams effL noSub substH b) (substExprOpt nParams effL noSub substH sz) := by cases noSub <;> rfl
      rw [hSub] at hev |-; cases hbL : evalSym slots effEnvL (substExprOpt nParams effL noSub substH b) with
      | none =>
          have hbH := hb.trans hbL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hbL, hbH] at hev ⊢ <;> exact ⟨0, hev⟩
      | some vb =>
          have hbH := hb.trans hbL
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hbL, hbH] at hev ⊢
          · exact hstep _ st hev
          · exact hstep _ st hev

private def chainCondsHold (slots effEnv : Nat → Option Int64) (cs : List (SymExpr × Bool)) : Bool :=
  cs.all (fun p => match evalSym slots effEnv p.1 with | some v => (v != 0) == p.2 | none => false)

private theorem chainCondsHold_cons (slots effEnv : Nat → Option Int64) (c : SymExpr) (b : Bool) (vc : Int64)
    (hc : evalSym slots effEnv c = some vc) (hb : (vc != 0) = b) (acc : List (SymExpr × Bool))
    (hacc : chainCondsHold slots effEnv acc = true) :
    chainCondsHold slots effEnv ((c, b) :: acc) = true := by
  simp only [chainCondsHold, List.all_cons, hc, hb, beq_self_eq_true, Bool.true_and]
  exact hacc

private theorem chainCondsHold_false_of_mem (slots effEnv : Nat → Option Int64) (cs : List (SymExpr × Bool))
    (c : SymExpr) (b : Bool) (vc : Int64) (hmem : (c, b) ∈ cs)
    (hc : evalSym slots effEnv c = some vc) (hneq : (vc != 0) ≠ b) :
    chainCondsHold slots effEnv cs = false := by
  cases h : chainCondsHold slots effEnv cs with | false => rfl | true =>
      have hp := List.all_eq_true.mp h (c, b) hmem; simp only [hc, beq_iff_eq] at hp; exact absurd hp hneq

private theorem buildChainCondMap_sound (nParams effIdx : Nat) :
    ∀ (cs : List (SymExpr × Bool)) (m m' : CondMap),
      buildChainCondMap nParams effIdx cs m = some m' →
      (∀ p, p ∈ cs → exprDefined nParams effIdx p.1 = true) ∧
      (∀ k p, m'.find? k = some p → m.find? k = some p ∨ p ∈ cs)
  | [], m, m', h => by
      simp only [buildChainCondMap, Option.some.injEq] at h; subst h
      exact ⟨fun _ hp => False.elim (by cases hp), fun _ _ hf => Or.inl hf⟩
  | (c, b) :: rest, m, m', h => by
      simp only [buildChainCondMap] at h
      cases hd : exprDefined nParams effIdx c with
      | false => simp [hd] at h
      | true =>
          simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false] at h
          cases hfc : findCond m c with
          | some b' =>
              simp only [hfc] at h
              cases hbb : (b' == b) with
              | false => simp [hbb] at h
              | true =>
                  simp only [hbb, ite_true] at h
                  obtain ⟨hdef, hmem⟩ := buildChainCondMap_sound nParams effIdx rest m m' h
                  refine ⟨fun p hp => ?_, fun k p hp => ?_⟩
                  · rcases List.mem_cons.mp hp with rfl | hpr
                    · exact hd
                    · exact hdef p hpr
                  · rcases hmem k p hp with hm | hr
                    · exact Or.inl hm
                    · exact Or.inr (List.mem_cons_of_mem _ hr)
          | none =>
              simp only [hfc] at h
              obtain ⟨hdef, hmem⟩ := buildChainCondMap_sound nParams effIdx rest (insertCond m c b) m' h
              refine ⟨fun p hp => ?_, fun k p hp => ?_⟩
              · rcases List.mem_cons.mp hp with rfl | hpr
                · exact hd
                · exact hdef p hpr
              · rcases hmem k p hp with hm | hr
                · rcases NatTrie.find?_insert_mem m (encExpr c []) (c, b) k p hm with ⟨_, h2⟩ | hm0
                  · subst h2; exact Or.inr List.mem_cons_self
                  · exact Or.inl hm0
                · exact Or.inr (List.mem_cons_of_mem _ hr)

private theorem findCond_mem_of_buildChainCondMap (nParams effIdx : Nat) (cs : List (SymExpr × Bool))
    (m : CondMap) (hb : buildChainCondMap nParams effIdx cs .empty = some m)
    (c : SymExpr) (b : Bool) (hf : findCond m c = some b) : (c, b) ∈ cs := by
  unfold findCond at hf
  cases h : m.find? (encExpr c []) with | none => simp [h] at hf | some p =>
      simp only [h] at hf; cases heq : symExprEq p.1 c with | false => simp [heq] at hf | true =>
          simp only [heq, ite_true, Option.some.injEq] at hf; have hc : p.1 = c := symExprEq_eq p.1 c heq
          have hp : p = (c, b) := Prod.ext hc hf
          have hmem := (buildChainCondMap_sound nParams effIdx cs .empty m hb).2 _ p h; rcases hmem with hemp | hin
          · simp [NatTrie.find?] at hemp
          · rw [← hp]; exact hin

private theorem extractSelectChainAcc_mem (defVal : SymExpr) :
    ∀ (e : SymExpr) (acc cs : List (SymExpr × Bool)) (body : SymExpr),
      extractSelectChainAcc defVal e acc = (cs, body) → ∀ p, p ∈ acc → p ∈ cs
  | .select c t f, acc, cs, body, h, p, hp => by
      simp only [extractSelectChainAcc] at h
      split at h
      · exact extractSelectChainAcc_mem defVal t ((c, true) :: acc) cs body h p (List.mem_cons_of_mem _ hp)
      · split at h
        · exact extractSelectChainAcc_mem defVal f ((c, false) :: acc) cs body h p (List.mem_cons_of_mem _ hp)
        · cases h; exact hp
  | .const _, _, _, _, h, _, hp => by simp only [extractSelectChainAcc] at h; cases h; exact hp
  | .slot _, _, _, _, h, _, hp => by simp only [extractSelectChainAcc] at h; cases h; exact hp
  | .eff _, _, _, _, h, _, hp => by simp only [extractSelectChainAcc] at h; cases h; exact hp
  | .un _ _, _, _, _, h, _, hp => by simp only [extractSelectChainAcc] at h; cases h; exact hp
  | .bin _ _ _, _, _, _, h, _, hp => by simp only [extractSelectChainAcc] at h; cases h; exact hp

private theorem evalSym_extractSelectChainAcc (slots effEnv : Nat → Option Int64) (defVal : SymExpr) (vd : Int64)
    (hvd : evalSym slots effEnv defVal = some vd) :
    ∀ (e : SymExpr) (acc cs : List (SymExpr × Bool)) (body : SymExpr) (vb : Int64),
      extractSelectChainAcc defVal e acc = (cs, body) →
      (∀ p, p ∈ cs → (evalSym slots effEnv p.1).isSome = true) →
      evalSym slots effEnv body = some vb →
      ∃ ve, evalSym slots effEnv e = some ve ∧
        (chainCondsHold slots effEnv acc = true → ve = if chainCondsHold slots effEnv cs then vb else vd) := by
  intro e
  induction e with
  | select c t f _ihc iht ihf =>
      intro acc cs body vb hex hdef hvb; simp only [extractSelectChainAcc] at hex; cases hfd : symExprEq f defVal with
      | true =>
          simp only [hfd, ite_true] at hex; have hfe : f = defVal := symExprEq_eq f defVal hfd
          have hcm : (c, true) ∈ cs := extractSelectChainAcc_mem defVal t ((c, true) :: acc) cs body hex _ List.mem_cons_self
          have hcDef := hdef (c, true) hcm; cases hc : evalSym slots effEnv c with
          | none => simp [hc] at hcDef | some vc =>
              obtain ⟨vt, ht, hvt⟩ := iht ((c, true) :: acc) cs body vb hex hdef hvb
              refine ⟨if vc != 0 then vt else vd, by simp only [evalSym, hc, ht, hfe, hvd], fun hacc => ?_⟩
              cases hvc : (vc != 0) with
              | true => simp only [ite_true]; exact hvt (chainCondsHold_cons slots effEnv c true vc hc hvc acc hacc)
              | false =>
                  have hnc := chainCondsHold_false_of_mem slots effEnv cs c true vc hcm hc (by simp [hvc])
                  simp only [Bool.false_eq_true, ite_false, hnc]
      | false =>
          simp only [hfd, Bool.false_eq_true, ite_false] at hex; cases htd : symExprEq t defVal with
          | true =>
              simp only [htd, ite_true] at hex; have hte : t = defVal := symExprEq_eq t defVal htd
              have hcm : (c, false) ∈ cs := extractSelectChainAcc_mem defVal f ((c, false) :: acc) cs body hex _ List.mem_cons_self
              have hcDef := hdef (c, false) hcm; cases hc : evalSym slots effEnv c with
              | none => simp [hc] at hcDef | some vc =>
                  obtain ⟨vf, hf, hvf⟩ := ihf ((c, false) :: acc) cs body vb hex hdef hvb
                  refine ⟨if vc != 0 then vd else vf, by simp only [evalSym, hc, hf, hte, hvd], fun hacc => ?_⟩
                  cases hvc : (vc != 0) with
                  | true =>
                      have hnc := chainCondsHold_false_of_mem slots effEnv cs c false vc hcm hc (by simp [hvc])
                      simp only [ite_true, hnc, Bool.false_eq_true, ite_false]
                  | false =>
                      simp only [Bool.false_eq_true, ite_false]
                      exact hvf (chainCondsHold_cons slots effEnv c false vc hc hvc acc hacc)
          | false =>
              simp only [htd, Bool.false_eq_true, ite_false] at hex; cases hex
              exact ⟨vb, hvb, fun hacc => by simp [hacc]⟩
  | _ =>
      intro acc cs body vb hex _ hvb; simp only [extractSelectChainAcc] at hex; cases hex
      exact ⟨vb, hvb, fun hacc => by simp [hacc]⟩

private theorem extractBranchChainAcc_mem (defVal : SymExpr) :
    ∀ (t : SymTree) (acc cs : List (SymExpr × Bool)) (body : SymExpr),
      extractBranchChainAcc defVal t acc = some (cs, body) → ∀ p, p ∈ acc → p ∈ cs := by
  intro t
  induction t with
  | branch c a b iha ihb =>
      intro acc cs body h p hp; cases a with
      | ret vsA =>
          cases vsA with
          | cons eT restA =>
              cases restA with
              | nil =>
                  simp only [extractBranchChainAcc] at h; split at h
                  · exact ihb ((c, false) :: acc) cs body h p (List.mem_cons_of_mem _ hp)
                  · cases b with
                    | ret vsB =>
                        cases vsB with
                        | cons eF restB =>
                            cases restB with
                            | nil =>
                                simp only at h; split at h
                                · cases h; exact List.mem_cons_of_mem _ hp
                                · cases h
                            | cons _ _ => simp at h
                        | nil => simp at h
                    | _ => simp at h
              | cons _ _ =>
                  cases b with
                  | ret vsB =>
                      cases vsB with
                      | cons eF restB =>
                          cases restB with
                          | nil =>
                              simp only [extractBranchChainAcc] at h; split at h
                              · exact iha ((c, true) :: acc) cs body h p (List.mem_cons_of_mem _ hp)
                              · cases h
                          | cons _ _ => simp [extractBranchChainAcc] at h
                      | nil => simp [extractBranchChainAcc] at h
                  | _ => simp [extractBranchChainAcc] at h
          | nil =>
              cases b with
              | ret vsB =>
                  cases vsB with
                  | cons eF restB =>
                      cases restB with
                      | nil =>
                          simp only [extractBranchChainAcc] at h; split at h
                          · exact iha ((c, true) :: acc) cs body h p (List.mem_cons_of_mem _ hp)
                          · cases h
                      | cons _ _ => simp [extractBranchChainAcc] at h
                  | nil => simp [extractBranchChainAcc] at h
              | _ => simp [extractBranchChainAcc] at h
      | _ =>
          cases b with
          | ret vsB =>
              cases vsB with
              | cons eF restB =>
                  cases restB with
                  | nil =>
                      simp only [extractBranchChainAcc] at h; split at h
                      · exact iha ((c, true) :: acc) cs body h p (List.mem_cons_of_mem _ hp)
                      · cases h
                  | cons _ _ => simp [extractBranchChainAcc] at h
              | nil => simp [extractBranchChainAcc] at h
          | _ => simp [extractBranchChainAcc] at h
  | ret vs =>
      intro acc cs body h p hp; cases vs with
      | cons eA rest =>
          cases rest with
          | nil =>
              simp only [extractBranchChainAcc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h; exact hp
          | cons _ _ => simp [extractBranchChainAcc] at h
      | nil => simp [extractBranchChainAcc] at h
  | _ => intro _ _ _ h; simp [extractBranchChainAcc] at h

private theorem evalSymTree_extractBranchChainAcc
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (slots effEnv : Nat → Option Int64) (effIdx : Nat) (st : AirState) (fuel : Nat)
    (defVal : SymExpr) (vd : Int64) (hvd : evalSym slots effEnv defVal = some vd) :
    ∀ (t : SymTree) (acc cs : List (SymExpr × Bool)) (body : SymExpr) (vb : Int64),
      extractBranchChainAcc defVal t acc = some (cs, body) →
      (∀ p, p ∈ cs → (evalSym slots effEnv p.1).isSome = true) →
      evalSym slots effEnv body = some vb →
      chainCondsHold slots effEnv acc = true →
      evalSymTree onCall onCut slots effIdx effEnv t st fuel =
        .done (.ret [if chainCondsHold slots effEnv cs then vb else vd] st.trace) := by
  intro t
  induction t with
  | branch c a b iha ihb =>
      intro acc cs body vb hex hdef hvb hacc; cases a with
      | ret vsA =>
          cases vsA with
          | cons eT restA =>
              cases restA with
              | nil =>
                  simp only [extractBranchChainAcc] at hex; cases htd : symExprEq eT defVal with
                  | true =>
                      simp only [htd, ite_true] at hex; have hte : eT = defVal := symExprEq_eq eT defVal htd
                      have hcm : (c, false) ∈ cs := extractBranchChainAcc_mem defVal b ((c, false) :: acc) cs body hex _ List.mem_cons_self
                      have hcDef := hdef (c, false) hcm; cases hc : evalSym slots effEnv c with
                      | none => simp [hc] at hcDef | some vc =>
                          simp only [evalSymTree, hc]; cases hvc : (vc != 0) with
                          | true =>
                              have hnc := chainCondsHold_false_of_mem slots effEnv cs c false vc hcm hc (by simp [hvc])
                              simp [hte, hvd, hnc]
                          | false =>
                              simp only [Bool.false_eq_true, ite_false]
                              exact ihb ((c, false) :: acc) cs body vb hex hdef hvb
                                (chainCondsHold_cons slots effEnv c false vc hc hvc acc hacc)
                  | false =>
                      simp only [htd, Bool.false_eq_true, ite_false] at hex; cases b with
                      | ret vsB =>
                          cases vsB with
                          | cons eF restB =>
                              cases restB with
                              | nil =>
                                  simp only at hex; cases hfd : symExprEq eF defVal with
                                  | true =>
                                      simp only [hfd, ite_true, Option.some.injEq, Prod.mk.injEq] at hex
                                      obtain ⟨rfl, rfl⟩ := hex
                                      have hfe : eF = defVal := symExprEq_eq eF defVal hfd
                                      have hcDef := hdef (c, true) List.mem_cons_self
                                      cases hc : evalSym slots effEnv c with | none => simp [hc] at hcDef | some vc =>
                                          simp only [evalSymTree, hc]; cases hvc : (vc != 0) with
                                          | true =>
                                              have hcs := chainCondsHold_cons slots effEnv c true vc hc hvc acc hacc
                                              simp [hvb, hcs]
                                          | false =>
                                              have hnc := chainCondsHold_false_of_mem slots effEnv ((c, true) :: acc) c true vc List.mem_cons_self hc (by simp [hvc])
                                              simp [hfe, hvd, hnc]
                                  | false => simp [hfd] at hex
                              | cons _ _ => simp at hex
                          | nil => simp at hex
                      | _ => simp at hex
              | cons _ _ =>
                  cases b with
                  | ret vsB =>
                      cases vsB with
                      | cons eF restB =>
                          cases restB with
                          | nil =>
                              simp only [extractBranchChainAcc] at hex; cases hfd : symExprEq eF defVal with
                              | true => simp [hfd] at hex | false => simp [hfd] at hex
                          | cons _ _ => simp [extractBranchChainAcc] at hex
                      | nil => simp [extractBranchChainAcc] at hex
                  | _ => simp [extractBranchChainAcc] at hex
          | nil =>
              cases b with
              | ret vsB =>
                  cases vsB with
                  | cons eF restB =>
                      cases restB with
                      | nil =>
                          simp only [extractBranchChainAcc] at hex; cases hfd : symExprEq eF defVal with
                          | true => simp [hfd] at hex | false => simp [hfd] at hex
                      | cons _ _ => simp [extractBranchChainAcc] at hex
                  | nil => simp [extractBranchChainAcc] at hex
              | _ => simp [extractBranchChainAcc] at hex
      | branch cA aA bA =>
          cases b with
          | ret vsB =>
              cases vsB with
              | cons eF restB =>
                  cases restB with
                  | nil =>
                      simp only [extractBranchChainAcc] at hex; cases hfd : symExprEq eF defVal with
                      | true =>
                          simp only [hfd, ite_true] at hex; have hfe : eF = defVal := symExprEq_eq eF defVal hfd
                          have hcm : (c, true) ∈ cs := extractBranchChainAcc_mem defVal (.branch cA aA bA) ((c, true) :: acc) cs body hex _ List.mem_cons_self
                          have hcDef := hdef (c, true) hcm; cases hc : evalSym slots effEnv c with
                          | none => simp [hc] at hcDef | some vc =>
                              simp only [evalSymTree, hc]; cases hvc : (vc != 0) with
                              | true =>
                                  simp only [ite_true]; exact iha ((c, true) :: acc) cs body vb hex hdef hvb
                                    (chainCondsHold_cons slots effEnv c true vc hc hvc acc hacc)
                              | false =>
                                  have hnc := chainCondsHold_false_of_mem slots effEnv cs c true vc hcm hc (by simp [hvc])
                                  simp [hfe, hvd, hnc]
                      | false => simp [hfd] at hex
                  | cons _ _ => simp [extractBranchChainAcc] at hex
              | nil => simp [extractBranchChainAcc] at hex
          | _ => simp [extractBranchChainAcc] at hex
      | _ =>
          cases b with
          | ret vsB =>
              cases vsB with
              | cons eF restB =>
                  cases restB with
                  | nil =>
                      simp only [extractBranchChainAcc] at hex; cases hfd : symExprEq eF defVal with
                      | true => simp [hfd] at hex | false => simp [hfd] at hex
                  | cons _ _ => simp [extractBranchChainAcc] at hex
              | nil => simp [extractBranchChainAcc] at hex
          | _ => simp [extractBranchChainAcc] at hex
  | ret vs =>
      intro acc cs body vb hex _ hvb hacc; cases vs with
      | cons eA rest =>
          cases rest with
          | nil =>
              simp only [extractBranchChainAcc, Option.some.injEq, Prod.mk.injEq] at hex
              obtain ⟨rfl, rfl⟩ := hex
              simp [evalSymTree, hvb, hacc]
          | cons _ _ => simp [extractBranchChainAcc] at hex
      | nil => simp [extractBranchChainAcc] at hex
  | _ => intro _ _ _ _ hex; simp [extractBranchChainAcc] at hex

private theorem chainCondsHold_eq_of_subset (slots effEnv : Nat → Option Int64)
    (csH csL : List (SymExpr × Bool))
    (h1 : ∀ p, p ∈ csH → p ∈ csL) (h2 : ∀ p, p ∈ csL → p ∈ csH) :
    chainCondsHold slots effEnv csH = chainCondsHold slots effEnv csL := by
  apply Bool.eq_iff_iff.mpr
  simp only [chainCondsHold, List.all_eq_true]
  exact ⟨fun h p hp => h p (h2 p hp), fun h p hp => h p (h1 p hp)⟩

private theorem evalSymTree_checkFlatCondChain
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (nParams effIdx : Nat) (facts : List SymExpr) (conds : CondMap)
    (tH tL : SymTree) (slots effEnv : Nat → Option Int64) (st : AirState) (fuel : Nat)
    (hs : ∀ i, i < nParams → (slots i).isSome = true)
    (he : ∀ j, j < effIdx → (effEnv j).isSome = true)
    (hchk : checkFlatCondChain nParams effIdx facts conds tH tL = .eq) :
    evalSymTree onCall onCut slots effIdx effEnv tH st fuel =
    evalSymTree onCall onCut slots effIdx effEnv tL st fuel := by
  unfold checkFlatCondChain at hchk
  cases tH with
  | branch c1 a1 b1 =>
      cases tL with
      | ret vsL =>
          cases vsL with
          | cons eL restL =>
              cases restL with
              | nil =>
                  cases eL with
                  | select c2 t2 f2 =>
                      simp only at hchk; cases hexL : extractSelectChain (.select c2 t2 f2) with
                      | none => simp [hexL] at hchk | some pL =>
                          rcases pL with ⟨csL, aL, defVal⟩
                          simp only [hexL] at hchk; cases hexH : extractBranchChainAcc defVal (.branch c1 a1 b1) [] with
                          | none => simp [hexH] at hchk | some pH =>
                              rcases pH with ⟨csH, aH⟩
                              simp only [hexH] at hchk; have hok :
                                  (symExprEq aH aL && exprDefined nParams effIdx aH && exprDefined nParams effIdx defVal &&
                                    match buildChainCondMap nParams effIdx csH .empty, buildChainCondMap nParams effIdx csL .empty with
                                    | some mapH, some mapL =>
                                        csH.all (fun p => findCond mapL p.1 == some p.2) &&
                                        csL.all (fun p => findCond mapH p.1 == some p.2)
                                    | _, _ => false) = true := by
                                cases hokB : (symExprEq aH aL && exprDefined nParams effIdx aH && exprDefined nParams effIdx defVal &&
                                    match buildChainCondMap nParams effIdx csH .empty, buildChainCondMap nParams effIdx csL .empty with
                                    | some mapH, some mapL =>
                                        csH.all (fun p => findCond mapL p.1 == some p.2) &&
                                        csL.all (fun p => findCond mapH p.1 == some p.2)
                                    | _, _ => false) with
                                | true => rfl | false =>
                                    simp only [hokB, Bool.false_eq_true, ite_false] at hchk
                                    split at hchk <;> cases hchk
                              simp only [Bool.and_eq_true] at hok
                              obtain ⟨⟨⟨haEq, haDef⟩, hdDef⟩, hmaps⟩ := hok
                              have haE : aH = aL := symExprEq_eq aH aL haEq; subst haE
                              cases hmH : buildChainCondMap nParams effIdx csH .empty with
                              | none => simp [hmH] at hmaps | some mapH =>
                                  cases hmL : buildChainCondMap nParams effIdx csL .empty with
                                  | none => simp [hmH, hmL] at hmaps | some mapL =>
                                      simp only [hmH, hmL, Bool.and_eq_true] at hmaps; cases hmaps; rename_i hHL hLH
                                      obtain ⟨va, hva⟩ := exprDefined_eval slots effEnv nParams effIdx hs he aH haDef
                                      obtain ⟨vd, hvd⟩ := exprDefined_eval slots effEnv nParams effIdx hs he defVal hdDef
                                      have hDefH : ∀ p, p ∈ csH → (evalSym slots effEnv p.1).isSome = true := fun p hp => by
                                        have hd := (buildChainCondMap_sound nParams effIdx csH .empty mapH hmH).1 p hp
                                        obtain ⟨v, hv⟩ := exprDefined_eval slots effEnv nParams effIdx hs he p.1 hd; simp [hv]
                                      have hDefL : ∀ p, p ∈ csL → (evalSym slots effEnv p.1).isSome = true := fun p hp => by
                                        have hd := (buildChainCondMap_sound nParams effIdx csL .empty mapL hmL).1 p hp
                                        obtain ⟨v, hv⟩ := exprDefined_eval slots effEnv nParams effIdx hs he p.1 hd; simp [hv]
                                      have hEqH := evalSymTree_extractBranchChainAcc onCall onCut slots effEnv effIdx st fuel defVal vd hvd
                                        (.branch c1 a1 b1) [] csH aH va hexH hDefH hva rfl
                                      have hHoldEq : chainCondsHold slots effEnv csH = chainCondsHold slots effEnv csL :=
                                        chainCondsHold_eq_of_subset slots effEnv csH csL
                                          (fun p hp => by
                                            have hfl := List.all_eq_true.mp hHL p hp; simp only [beq_iff_eq] at hfl
                                            exact findCond_mem_of_buildChainCondMap nParams effIdx csL mapL hmL p.1 p.2 hfl)
                                          (fun p hp => by
                                            have hfl := List.all_eq_true.mp hLH p hp; simp only [beq_iff_eq] at hfl
                                            exact findCond_mem_of_buildChainCondMap nParams effIdx csH mapH hmH p.1 p.2 hfl)
                                      have hEvalL : evalSym slots effEnv (.select c2 t2 f2) =
                                          some (if chainCondsHold slots effEnv csL then va else vd) := by
                                        simp only [extractSelectChain] at hexL
                                        cases hsf : isSmallExpr 4 f2 with
                                        | true =>
                                            simp only [hsf, ite_true] at hexL
                                            cases hexT : extractSelectChainAcc f2 t2 [(c2, true)] with | mk csT bodyT =>
                                                simp only [hexT] at hexL; by_cases hlen : csT.length >= 2
                                                · simp only [hlen, ite_true, Option.some.injEq, Prod.mk.injEq] at hexL
                                                  obtain ⟨rfl, rfl, rfl⟩ := hexL
                                                  have hcm : (c2, true) ∈ csT := extractSelectChainAcc_mem f2 t2 [(c2, true)] csT bodyT hexT _ List.mem_cons_self
                                                  have hcDef := hDefL (c2, true) hcm
                                                  cases hc : evalSym slots effEnv c2 with
                                                  | none => simp [hc] at hcDef | some vc =>
                                                      obtain ⟨vt, ht, hvt⟩ := evalSym_extractSelectChainAcc slots effEnv f2 vd hvd t2 [(c2, true)] csT bodyT va hexT hDefL hva
                                                      simp only [evalSym, hc, ht, hvd]; cases hvc : (vc != 0) with
                                                      | true =>
                                                          simp only [ite_true]
                                                          rw [hvt (chainCondsHold_cons slots effEnv c2 true vc hc hvc [] rfl)]
                                                      | false =>
                                                          have hnc := chainCondsHold_false_of_mem slots effEnv csT c2 true vc hcm hc (by simp [hvc])
                                                          simp only [Bool.false_eq_true, ite_false, hnc]
                                                · simp [hlen] at hexL
                                        | false =>
                                            simp only [hsf, Bool.false_eq_true, ite_false] at hexL
                                            cases hst : isSmallExpr 4 t2 with | false => simp [hst] at hexL | true =>
                                                simp only [hst, ite_true] at hexL
                                                cases hexF : extractSelectChainAcc t2 f2 [(c2, false)] with
                                                | mk csF bodyF =>
                                                    simp only [hexF] at hexL; by_cases hlen : csF.length >= 2
                                                    · simp only [hlen, ite_true, Option.some.injEq, Prod.mk.injEq] at hexL
                                                      obtain ⟨rfl, rfl, rfl⟩ := hexL
                                                      have hcm : (c2, false) ∈ csF := extractSelectChainAcc_mem t2 f2 [(c2, false)] csF bodyF hexF _ List.mem_cons_self
                                                      have hcDef := hDefL (c2, false) hcm
                                                      cases hc : evalSym slots effEnv c2 with
                                                      | none => simp [hc] at hcDef | some vc =>
                                                          obtain ⟨vf, hf, hvf⟩ := evalSym_extractSelectChainAcc slots effEnv t2 vd hvd f2 [(c2, false)] csF bodyF va hexF hDefL hva
                                                          simp only [evalSym, hc, hf, hvd]; cases hvc : (vc != 0) with
                                                          | true =>
                                                              have hnc := chainCondsHold_false_of_mem slots effEnv csF c2 false vc hcm hc (by simp [hvc])
                                                              simp only [ite_true, hnc, Bool.false_eq_true, ite_false]
                                                          | false =>
                                                              simp only [Bool.false_eq_true, ite_false]
                                                              rw [hvf (chainCondsHold_cons slots effEnv c2 false vc hc hvc [] rfl)]
                                                    · simp [hlen] at hexL
                                      rw [hEqH, hHoldEq]; simp [evalSymTree, hEvalL]
                  | _ => simp at hchk
              | cons _ _ => simp at hchk
          | nil => simp at hchk
      | _ => simp at hchk
  | _ => simp at hchk


set_option maxHeartbeats 1200000 in
private theorem evalSymTree_symTreeEqModBypassAux_dir
    (srcMod : AirMod) (fwd : Bool)
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (hMonoCall : ∀ nm as st o f1 f2, f1 ≤ f2 → onCall nm as st f1 = .done o → onCall nm as st f2 = .done o)
    (hMonoCut : ∀ c as st o f1 f2, f1 ≤ f2 → onCut c as st f1 = .done o → onCut c as st f2 = .done o)
    (hCallSub : ∀ nm as st o f, onCall nm as st f = .done o → ∃ f1, evalAirFn srcMod nm as st f1 = .done o)
    (hCallSup : fwd = false → ∀ nm as st o f1, evalAirFn srcMod nm as st f1 = .done o → ∃ f, onCall nm as st f = .done o)
    (nParams : Nat) :
    ∀ (fuel : Nat) (tH tL : SymTree)
      (slots effEnvH effEnvL : Nat → Option Int64) (effH effL : Nat)
      (noSub : Bool) (substH : NatMap SymExpr)
      (facts : List SymExpr) (conds : CondMap) (loads : LoadMap) (leafMode : LeafMode)
      (st : AirState) (o : Obs) (f1 : Nat),
      (∀ i, i < nParams → (slots i).isSome = true) →
      (∀ j, j < effL → (effEnvL j).isSome = true) →
      (∀ j, effH ≤ j → effEnvH j = none) →
      (∀ j, effL ≤ j → effEnvL j = none) →
      EffSubstOk slots effEnvH effEnvL nParams effH effL noSub substH →
      Low3FactsHold slots effEnvL facts →
      (∀ e, e ∈ facts → FreshEffs effL e) →
      CondsHold slots effEnvL conds →
      CondsFresh effL conds →
      LoadsHold slots effEnvL st loads →
      LoadsFresh effL loads →
      (leafIsDef leafMode = true → LeafEvalDefined slots effEnvL tL) →
      symTreeEqModBypassAux srcMod (buildAirFnMap srcMod.funcs) nParams fuel effH effL noSub substH facts conds loads leafMode tH tL = true →
      evalSymTree onCall onCut slots (if fwd then effH else effL) (if fwd then effEnvH else effEnvL) (if fwd then tH else tL) st f1 = .done o →
      ∃ f2, evalSymTree onCall onCut slots (if fwd then effL else effH) (if fwd then effEnvL else effEnvH) (if fwd then tL else tH) st f2 = .done o := by
  intro fuel
  induction fuel with
  | zero => intro tH tL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbp _; simp [symTreeEqModBypassAux] at hbp
  | succ sz ih =>
      intro tH tL slots effEnvH effEnvL effH effL noSub substH facts conds loads leafMode st o f1
        hs heL hNoneH hNoneL hok hfa hfr hch hcfr hlh hlfr hld hbp hev
      have hevE := evalSym_substExprOpt slots effEnvH effEnvL nParams effH effL noSub substH hs heL hNoneH hNoneL hok
      have hevL := list_mapM_substListOpt slots effEnvH effEnvL nParams effH effL noSub substH hs heL hNoneH hNoneL hok
      cases tH with
      | ret vs1 =>
          unfold symTreeEqModBypassAux at hbp; cases tL with
          | ret vs2 =>
              dsimp only at hbp; simp only [Bool.or_eq_true, Bool.and_eq_true] at hbp
              have hm : vs1.mapM (evalSym slots effEnvH) = vs2.mapM (evalSym slots effEnvL) := by
                rcases hbp with h1 | ⟨hldT, h2⟩
                · have h := symExprListEq_eq_local _ _ h1; rw [hevL vs1, h]
                . have h := symExprListEq_eq_local _ _ h2; rw [hevL vs1, h]
                  exact list_mapM_eq_of_pointwise slots effEnvL (evalSelectWithConds conds facts) vs2
                    (hld hldT) (evalSym_evalSelectWithConds slots effEnvL conds facts hch hfa)
              cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev ⊢
              · rw [hm]; exact ⟨f1, hev⟩
              · rw [← hm]; exact ⟨f1, hev⟩
          | _ => simp at hbp
      | trap k1 =>
          unfold symTreeEqModBypassAux at hbp; cases tL with
          | trap k2 =>
              have h := symTreeEq_eq (.trap k1) (.trap k2) hbp; cases h
              cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev ⊢ <;> exact ⟨f1, hev⟩
          | _ => simp at hbp
      | tailcall c1 as1 =>
          unfold symTreeEqModBypassAux at hbp; cases tL with
          | tailcall c2 as2 =>
              dsimp only at hbp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbp
              have h1 := hbp.1; subst h1
              have hm : as1.mapM (evalSym slots effEnvH) = as2.mapM (evalSym slots effEnvL) := by
                rcases hbp.2 with ha | ⟨hldT, hb⟩
                · have h := symExprListEq_eq_local _ _ ha; rw [hevL as1, h]
                . have h := symExprListEq_eq_local _ _ hb; rw [hevL as1, h]
                  exact list_mapM_eq_of_pointwise slots effEnvL (evalSelectWithConds conds facts) as2
                    (hld hldT) (evalSym_evalSelectWithConds slots effEnvL conds facts hch hfa)
              cases fwd <;> cases f1 <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev ⊢
              · exact ⟨0, hev⟩
              · rw [hm]; exact ⟨_ + 1, hev⟩
              · exact ⟨0, hev⟩
              · rw [← hm]; exact ⟨_ + 1, hev⟩
          | _ => simp at hbp
      | jmp b1 as1 =>
          unfold symTreeEqModBypassAux at hbp; cases tL with
          | jmp b2 as2 =>
              dsimp only at hbp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbp
              have h1 := hbp.1; subst h1
              have hm : as1.mapM (evalSym slots effEnvH) = as2.mapM (evalSym slots effEnvL) := by
                rcases hbp.2 with ha | ⟨hldT, hb⟩
                · have h := symExprListEq_eq_local _ _ ha; rw [hevL as1, h]
                . have h := symExprListEq_eq_local _ _ hb; rw [hevL as1, h]
                  exact list_mapM_eq_of_pointwise slots effEnvL (evalSelectWithConds conds facts) as2
                    (hld hldT) (evalSym_evalSelectWithConds slots effEnvL conds facts hch hfa)
              cases fwd <;> cases f1 <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev ⊢
              · exact ⟨0, hev⟩
              · rw [hm]; exact ⟨_ + 1, hev⟩
              · exact ⟨0, hev⟩
              · rw [← hm]; exact ⟨_ + 1, hev⟩
          | _ => simp at hbp
      | branch c1 a1 b1 =>
          unfold symTreeEqModBypassAux at hbp; dsimp only at hbp; let c1' := substExprOpt nParams effL noSub substH c1
          have hc1Eq : evalSym slots effEnvH c1 = evalSym slots effEnvL c1' := hevE c1
          have hBrTake : ∀ (tk : Bool), (∃ vc, evalSym slots effEnvL c1' = some vc ∧ (vc != 0) = tk) →
              symTreeEqModBypassAux srcMod (buildAirFnMap srcMod.funcs) nParams sz effH effL noSub substH facts conds loads leafMode (if tk then a1 else b1) tL = true →
              ∃ f2, evalSymTree onCall onCut slots (if fwd then effL else effH) (if fwd then effEnvL else effEnvH)
                (if fwd then tL else .branch c1 a1 b1) st f2 = .done o := by
            intro tk ⟨vc, hvc, htk⟩ hsub
            have hvcH : evalSym slots effEnvH c1 = some vc := hc1Eq.trans hvc
            have hBrEq : ∀ f, evalSymTree onCall onCut slots effH effEnvH (.branch c1 a1 b1) st f =
                evalSymTree onCall onCut slots effH effEnvH (if tk then a1 else b1) st f := by
              intro f; simp only [evalSymTree, hvcH, htk]; cases tk <;> rfl
            cases fwd with
            | true =>
                simp only [ite_true] at hev ⊢; rw [hBrEq f1] at hev
                exact ih (if tk then a1 else b1) tL slots effEnvH effEnvL effH effL noSub substH facts conds loads leafMode st o f1
                  hs heL hNoneH hNoneL hok hfa hfr hch hcfr hlh hlfr hld hsub hev
            | false =>
                simp only [Bool.false_eq_true, ite_false] at hev ⊢
                obtain ⟨f2, hf2⟩ := ih (if tk then a1 else b1) tL slots effEnvH effEnvL effH effL noSub substH facts conds loads leafMode st o f1
                  hs heL hNoneH hNoneL hok hfa hfr hch hcfr hlh hlfr hld hsub hev
                exact ⟨f2, (hBrEq f2).symm ▸ hf2⟩
          cases hc1k : substExprOpt nParams effL noSub substH c1 with
          | const k =>
              simp only [hc1k] at hbp; cases hk : (k != 0) with
              | true =>
                  simp only [hk, ite_true] at hbp
                  exact hBrTake true ⟨k, by rw [show c1' = .const k from hc1k]; rfl, hk⟩ hbp
              | false =>
                  simp only [hk, Bool.false_eq_true, ite_false] at hbp
                  exact hBrTake false ⟨k, by rw [show c1' = .const k from hc1k]; rfl, hk⟩ hbp
          | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
              have hNotK : ∀ (bRes : Bool),
                  (match substExprOpt nParams effL noSub substH c1 with
                   | .const k => if k != 0 then symTreeEqModBypassAux srcMod (buildAirFnMap srcMod.funcs) nParams sz effH effL noSub substH facts conds loads leafMode a1 tL
                                 else symTreeEqModBypassAux srcMod (buildAirFnMap srcMod.funcs) nParams sz effH effL noSub substH facts conds loads leafMode b1 tL
                   | _ => bRes) = bRes := by intro _; rw [hc1k]
              rw [hNotK] at hbp; cases hfc : findCond conds (substExprOpt nParams effL noSub substH c1) with
              | some taken =>
                  simp only [hfc] at hbp; have hcs := findCond_sound slots effEnvL conds hch c1' taken hfc
                  cases taken with | true => exact hBrTake true hcs hbp | false => exact hBrTake false hcs hbp
              | none =>
                  simp only [hfc] at hbp; cases tL with
                  | branch c2 a2 b2 =>
                      simp only [Bool.and_eq_true] at hbp; have hce := symExprEq_eq c1' c2 hbp.1.1; subst hce
                      cases hc : evalSym slots effEnvL c1' with
                      | none =>
                          have hcH : evalSym slots effEnvH c1 = none := hc1Eq.trans hc
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hc, hcH] at hev ⊢ <;> exact ⟨0, hev⟩
                      | some cv =>
                          have hcH : evalSym slots effEnvH c1 = some cv := hc1Eq.trans hc
                          by_cases hnz : (cv != 0) = true
                          · obtain ⟨hch', hcfr'⟩ := insertCond_sound slots effEnvL effL conds hch hcfr c1' true cv hc hnz
                            cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hc, hcH, hnz] at hev ⊢
                            · exact ih a1 a2 slots effEnvH effEnvL effH effL noSub substH _ _ loads .unchecked st o f1 hs heL hNoneH hNoneL hok
                                (addTreeBranchFacts_sound slots effEnvL effL c1' cv true facts hfa hc hnz)
                                (addTreeBranchFacts_fresh effL c1' true facts hfr) hch' hcfr' hlh hlfr (fun h => by cases h) hbp.1.2 hev
                            · exact ih a1 a2 slots effEnvH effEnvL effH effL noSub substH _ _ loads .unchecked st o f1 hs heL hNoneH hNoneL hok
                                (addTreeBranchFacts_sound slots effEnvL effL c1' cv true facts hfa hc hnz)
                                (addTreeBranchFacts_fresh effL c1' true facts hfr) hch' hcfr' hlh hlfr (fun h => by cases h) hbp.1.2 hev
                          · have hnzf : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                            obtain ⟨hch', hcfr'⟩ := insertCond_sound slots effEnvL effL conds hch hcfr c1' false cv hc hnzf
                            cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hc, hcH, hnzf] at hev ⊢
                            · exact ih b1 b2 slots effEnvH effEnvL effH effL noSub substH _ _ loads .unchecked st o f1 hs heL hNoneH hNoneL hok
                                (addTreeBranchFacts_sound slots effEnvL effL c1' cv false facts hfa hc hnzf)
                                (addTreeBranchFacts_fresh effL c1' false facts hfr) hch' hcfr' hlh hlfr (fun h => by cases h) hbp.2 hev
                            · exact ih b1 b2 slots effEnvH effEnvL effH effL noSub substH _ _ loads .unchecked st o f1 hs heL hNoneH hNoneL hok
                                (addTreeBranchFacts_sound slots effEnvL effL c1' cv false facts hfa hc hnzf)
                                (addTreeBranchFacts_fresh effL c1' false facts hfr) hch' hcfr' hlh hlfr (fun h => by cases h) hbp.2 hev
                  | ret vs =>
                      cases hfr_ch : tryFlatCondChain nParams effL noSub leafMode facts conds c1' (.branch c1 a1 b1) vs with
                      | eq =>
                          unfold tryFlatCondChain at hfr_ch; cases vs with
                          | cons eL restL =>
                              cases restL with
                              | nil =>
                                  cases eL with
                                  | select c2 t2 f2 =>
                                      simp only at hfr_ch
                                      cases hcond : (noSub && leafCanTryFlat leafMode && !symExprEq c1' c2) with
                                      | false => simp [hcond] at hfr_ch | true =>
                                          simp only [hcond, ite_true] at hfr_ch
                                          have hNoSub : noSub = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcond).1).1
                                          obtain ⟨heff, henv, _⟩ := hok.2.1 hNoSub
                                          have hEq := evalSymTree_checkFlatCondChain onCall onCut nParams effL facts conds
                                            (.branch c1 a1 b1) (.ret [.select c2 t2 f2]) slots effEnvL st f1 hs heL hfr_ch
                                          rw [heff, henv] at hev |-; cases fwd with
                                          | true => exact ⟨f1, hEq.symm.trans hev⟩
                                          | false => exact ⟨f1, hEq.trans hev⟩
                                  | _ => simp at hfr_ch
                              | cons _ _ => simp at hfr_ch
                          | nil => simp at hfr_ch
                      | definiteNe => dsimp only [c1'] at hfr_ch; simp [hfr_ch] at hbp | notChain =>
                          dsimp only [c1'] at hfr_ch; simp only [hfr_ch] at hbp
                          cases hgd : (exprDefined nParams effL c1' && (leafIsDef leafMode || vs.all (exprDefined nParams effL))) with
                          | false => dsimp only [c1'] at hgd; simp [hgd] at hbp | true =>
                              have hgdS : (exprDefined nParams effL (substExprOpt nParams effL noSub substH c1) && (leafIsDef leafMode || vs.all (exprDefined nParams effL))) = true := hgd
                              simp only [hgdS, ite_true, Bool.and_eq_true] at hbp; cases hbp; rename_i hT hF
                              simp only [Bool.and_eq_true, Bool.or_eq_true] at hgd; cases hgd; rename_i hcDef hvsOr
                              have hvsDef : ∀ e, e ∈ vs → (evalSym slots effEnvL e).isSome = true := by
                                rcases hvsOr with hldT | hvsA
                                · exact hld hldT
                                · exact leafEvalDefined_of_all_exprDefined slots effEnvL nParams effL hs heL vs hvsA
                              obtain ⟨cv, hc⟩ := exprDefined_eval slots effEnvL nParams effL hs heL c1' hcDef
                              have hcH : evalSym slots effEnvH c1 = some cv := hc1Eq.trans hc
                              have hcFr := exprDefined_fresh nParams effL c1' hcDef
                              let nextMode : LeafMode := nextLeafMode leafMode c1' vs; by_cases hnz : (cv != 0) = true
                              · obtain ⟨hch', hcfr'⟩ := insertCond_sound_direct slots effEnvL effL conds hch hcfr c1' true cv hc hnz hcFr
                                have hfa' := addTreeBranchFacts_sound slots effEnvL effL c1' cv true facts hfa hc hnz
                                have hfr' := addTreeBranchFacts_fresh effL c1' true facts hfr
                                have hld' : leafIsDef nextMode = true → LeafEvalDefined slots effEnvL (peelLeaf c1' true conds (addTreeBranchFacts effL c1' true facts) (.ret vs)) :=
                                  fun _ => leafEvalDefined_map_peel slots effEnvL c1' cv true conds _ hc hnz hch hfa' vs hvsDef
                                have hLeafEq : ∀ f, evalSymTree onCall onCut slots effL effEnvL (peelLeaf c1' true conds (addTreeBranchFacts effL c1' true facts) (.ret vs)) st f =
                                    evalSymTree onCall onCut slots effL effEnvL (.ret vs) st f := by
                                  intro f; simp only [peelLeaf, evalSymTree,
                                    list_mapM_eq_of_pointwise slots effEnvL _ vs hvsDef (evalSym_peelSelectTop slots effEnvL c1' cv true conds _ hc hnz hch hfa')]
                                cases fwd with
                                | true =>
                                    simp only [ite_true, evalSymTree, hcH, hnz] at hev; simp only [ite_true]
                                    obtain ⟨f2, hf2⟩ := ih a1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads nextMode st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hT hev
                                    exact ⟨f2, (hLeafEq f2).symm.trans hf2⟩
                                | false =>
                                    simp only [Bool.false_eq_true, ite_false] at hev ⊢; rw [← hLeafEq f1] at hev
                                    obtain ⟨f2, hf2⟩ := ih a1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads nextMode st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hT hev
                                    exact ⟨f2, by simp only [evalSymTree, hcH, hnz, ite_true]; exact hf2⟩
                              · have hnzf : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                                obtain ⟨hch', hcfr'⟩ := insertCond_sound_direct slots effEnvL effL conds hch hcfr c1' false cv hc hnzf hcFr
                                have hfa' := addTreeBranchFacts_sound slots effEnvL effL c1' cv false facts hfa hc hnzf
                                have hfr' := addTreeBranchFacts_fresh effL c1' false facts hfr
                                have hld' : leafIsDef nextMode = true → LeafEvalDefined slots effEnvL (peelLeaf c1' false conds (addTreeBranchFacts effL c1' false facts) (.ret vs)) :=
                                  fun _ => leafEvalDefined_map_peel slots effEnvL c1' cv false conds _ hc hnzf hch hfa' vs hvsDef
                                have hLeafEq : ∀ f, evalSymTree onCall onCut slots effL effEnvL (peelLeaf c1' false conds (addTreeBranchFacts effL c1' false facts) (.ret vs)) st f =
                                    evalSymTree onCall onCut slots effL effEnvL (.ret vs) st f := by
                                  intro f; simp only [peelLeaf, evalSymTree,
                                    list_mapM_eq_of_pointwise slots effEnvL _ vs hvsDef (evalSym_peelSelectTop slots effEnvL c1' cv false conds _ hc hnzf hch hfa')]
                                cases fwd with
                                | true =>
                                    simp only [ite_true, evalSymTree, hcH, hnzf, Bool.false_eq_true, ite_false] at hev; simp only [ite_true]
                                    obtain ⟨f2, hf2⟩ := ih b1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads nextMode st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hF hev
                                    exact ⟨f2, (hLeafEq f2).symm.trans hf2⟩
                                | false =>
                                    simp only [Bool.false_eq_true, ite_false] at hev ⊢; rw [← hLeafEq f1] at hev
                                    obtain ⟨f2, hf2⟩ := ih b1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads nextMode st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hF hev
                                    exact ⟨f2, by simp only [evalSymTree, hcH, hnzf, Bool.false_eq_true, ite_false]; exact hf2⟩
                  | jmp b2 vs =>
                      cases hgd : (exprDefined nParams effL c1' && (leafIsDef leafMode || vs.all (exprDefined nParams effL))) with
                      | false => dsimp only [c1'] at hgd; simp [hgd] at hbp | true =>
                          have hgdS : (exprDefined nParams effL (substExprOpt nParams effL noSub substH c1) && (leafIsDef leafMode || vs.all (exprDefined nParams effL))) = true := hgd
                          simp only [hgdS, ite_true, Bool.and_eq_true] at hbp; cases hbp; rename_i hT hF
                          simp only [Bool.and_eq_true, Bool.or_eq_true] at hgd; cases hgd; rename_i hcDef hvsOr
                          have hvsDef : ∀ e, e ∈ vs → (evalSym slots effEnvL e).isSome = true := by
                            rcases hvsOr with hldT | hvsA
                            · exact hld hldT
                            · exact leafEvalDefined_of_all_exprDefined slots effEnvL nParams effL hs heL vs hvsA
                          obtain ⟨cv, hc⟩ := exprDefined_eval slots effEnvL nParams effL hs heL c1' hcDef
                          have hcH : evalSym slots effEnvH c1 = some cv := hc1Eq.trans hc
                          have hcFr := exprDefined_fresh nParams effL c1' hcDef; by_cases hnz : (cv != 0) = true
                          · obtain ⟨hch', hcfr'⟩ := insertCond_sound_direct slots effEnvL effL conds hch hcfr c1' true cv hc hnz hcFr
                            have hfa' := addTreeBranchFacts_sound slots effEnvL effL c1' cv true facts hfa hc hnz
                            have hfr' := addTreeBranchFacts_fresh effL c1' true facts hfr
                            have hld' : leafIsDef .checked = true → LeafEvalDefined slots effEnvL (peelLeaf c1' true conds (addTreeBranchFacts effL c1' true facts) (.jmp b2 vs)) :=
                              fun _ => leafEvalDefined_map_peel slots effEnvL c1' cv true conds _ hc hnz hch hfa' vs hvsDef
                            have hLeafEq : ∀ f, evalSymTree onCall onCut slots effL effEnvL (peelLeaf c1' true conds (addTreeBranchFacts effL c1' true facts) (.jmp b2 vs)) st f =
                                evalSymTree onCall onCut slots effL effEnvL (.jmp b2 vs) st f := by
                              intro f; cases f <;> simp only [peelLeaf, evalSymTree,
                                list_mapM_eq_of_pointwise slots effEnvL _ vs hvsDef (evalSym_peelSelectTop slots effEnvL c1' cv true conds _ hc hnz hch hfa')]
                            cases fwd with
                            | true =>
                                simp only [ite_true, evalSymTree, hcH, hnz] at hev; simp only [ite_true]
                                obtain ⟨f2, hf2⟩ := ih a1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads .checked st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hT hev
                                exact ⟨f2, (hLeafEq f2).symm.trans hf2⟩
                            | false =>
                                simp only [Bool.false_eq_true, ite_false] at hev ⊢; rw [← hLeafEq f1] at hev
                                obtain ⟨f2, hf2⟩ := ih a1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads .checked st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hT hev
                                exact ⟨f2, by simp only [evalSymTree, hcH, hnz, ite_true]; exact hf2⟩
                          · have hnzf : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                            obtain ⟨hch', hcfr'⟩ := insertCond_sound_direct slots effEnvL effL conds hch hcfr c1' false cv hc hnzf hcFr
                            have hfa' := addTreeBranchFacts_sound slots effEnvL effL c1' cv false facts hfa hc hnzf
                            have hfr' := addTreeBranchFacts_fresh effL c1' false facts hfr
                            have hld' : leafIsDef .checked = true → LeafEvalDefined slots effEnvL (peelLeaf c1' false conds (addTreeBranchFacts effL c1' false facts) (.jmp b2 vs)) :=
                              fun _ => leafEvalDefined_map_peel slots effEnvL c1' cv false conds _ hc hnzf hch hfa' vs hvsDef
                            have hLeafEq : ∀ f, evalSymTree onCall onCut slots effL effEnvL (peelLeaf c1' false conds (addTreeBranchFacts effL c1' false facts) (.jmp b2 vs)) st f =
                                evalSymTree onCall onCut slots effL effEnvL (.jmp b2 vs) st f := by
                              intro f; cases f <;> simp only [peelLeaf, evalSymTree,
                                list_mapM_eq_of_pointwise slots effEnvL _ vs hvsDef (evalSym_peelSelectTop slots effEnvL c1' cv false conds _ hc hnzf hch hfa')]
                            cases fwd with
                            | true =>
                                simp only [ite_true, evalSymTree, hcH, hnzf, Bool.false_eq_true, ite_false] at hev; simp only [ite_true]
                                obtain ⟨f2, hf2⟩ := ih b1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads .checked st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hF hev
                                exact ⟨f2, (hLeafEq f2).symm.trans hf2⟩
                            | false =>
                                simp only [Bool.false_eq_true, ite_false] at hev ⊢; rw [← hLeafEq f1] at hev
                                obtain ⟨f2, hf2⟩ := ih b1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads .checked st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hF hev
                                exact ⟨f2, by simp only [evalSymTree, hcH, hnzf, Bool.false_eq_true, ite_false]; exact hf2⟩
                  | tailcall c2 vs =>
                      cases hgd : (exprDefined nParams effL c1' && (leafIsDef leafMode || vs.all (exprDefined nParams effL))) with
                      | false => dsimp only [c1'] at hgd; simp [hgd] at hbp | true =>
                          have hgdS : (exprDefined nParams effL (substExprOpt nParams effL noSub substH c1) && (leafIsDef leafMode || vs.all (exprDefined nParams effL))) = true := hgd
                          simp only [hgdS, ite_true, Bool.and_eq_true] at hbp; cases hbp; rename_i hT hF
                          simp only [Bool.and_eq_true, Bool.or_eq_true] at hgd; cases hgd; rename_i hcDef hvsOr
                          have hvsDef : ∀ e, e ∈ vs → (evalSym slots effEnvL e).isSome = true := by
                            rcases hvsOr with hldT | hvsA
                            · exact hld hldT
                            · exact leafEvalDefined_of_all_exprDefined slots effEnvL nParams effL hs heL vs hvsA
                          obtain ⟨cv, hc⟩ := exprDefined_eval slots effEnvL nParams effL hs heL c1' hcDef
                          have hcH : evalSym slots effEnvH c1 = some cv := hc1Eq.trans hc
                          have hcFr := exprDefined_fresh nParams effL c1' hcDef; by_cases hnz : (cv != 0) = true
                          · obtain ⟨hch', hcfr'⟩ := insertCond_sound_direct slots effEnvL effL conds hch hcfr c1' true cv hc hnz hcFr
                            have hfa' := addTreeBranchFacts_sound slots effEnvL effL c1' cv true facts hfa hc hnz
                            have hfr' := addTreeBranchFacts_fresh effL c1' true facts hfr
                            have hld' : leafIsDef .checked = true → LeafEvalDefined slots effEnvL (peelLeaf c1' true conds (addTreeBranchFacts effL c1' true facts) (.tailcall c2 vs)) :=
                              fun _ => leafEvalDefined_map_peel slots effEnvL c1' cv true conds _ hc hnz hch hfa' vs hvsDef
                            have hLeafEq : ∀ f, evalSymTree onCall onCut slots effL effEnvL (peelLeaf c1' true conds (addTreeBranchFacts effL c1' true facts) (.tailcall c2 vs)) st f =
                                evalSymTree onCall onCut slots effL effEnvL (.tailcall c2 vs) st f := by
                              intro f; cases f <;> simp only [peelLeaf, evalSymTree,
                                list_mapM_eq_of_pointwise slots effEnvL _ vs hvsDef (evalSym_peelSelectTop slots effEnvL c1' cv true conds _ hc hnz hch hfa')]
                            cases fwd with
                            | true =>
                                simp only [ite_true, evalSymTree, hcH, hnz] at hev; simp only [ite_true]
                                obtain ⟨f2, hf2⟩ := ih a1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads .checked st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hT hev
                                exact ⟨f2, (hLeafEq f2).symm.trans hf2⟩
                            | false =>
                                simp only [Bool.false_eq_true, ite_false] at hev ⊢; rw [← hLeafEq f1] at hev
                                obtain ⟨f2, hf2⟩ := ih a1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads .checked st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hT hev
                                exact ⟨f2, by simp only [evalSymTree, hcH, hnz, ite_true]; exact hf2⟩
                          · have hnzf : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                            obtain ⟨hch', hcfr'⟩ := insertCond_sound_direct slots effEnvL effL conds hch hcfr c1' false cv hc hnzf hcFr
                            have hfa' := addTreeBranchFacts_sound slots effEnvL effL c1' cv false facts hfa hc hnzf
                            have hfr' := addTreeBranchFacts_fresh effL c1' false facts hfr
                            have hld' : leafIsDef .checked = true → LeafEvalDefined slots effEnvL (peelLeaf c1' false conds (addTreeBranchFacts effL c1' false facts) (.tailcall c2 vs)) :=
                              fun _ => leafEvalDefined_map_peel slots effEnvL c1' cv false conds _ hc hnzf hch hfa' vs hvsDef
                            have hLeafEq : ∀ f, evalSymTree onCall onCut slots effL effEnvL (peelLeaf c1' false conds (addTreeBranchFacts effL c1' false facts) (.tailcall c2 vs)) st f =
                                evalSymTree onCall onCut slots effL effEnvL (.tailcall c2 vs) st f := by
                              intro f; cases f <;> simp only [peelLeaf, evalSymTree,
                                list_mapM_eq_of_pointwise slots effEnvL _ vs hvsDef (evalSym_peelSelectTop slots effEnvL c1' cv false conds _ hc hnzf hch hfa')]
                            cases fwd with
                            | true =>
                                simp only [ite_true, evalSymTree, hcH, hnzf, Bool.false_eq_true, ite_false] at hev; simp only [ite_true]
                                obtain ⟨f2, hf2⟩ := ih b1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads .checked st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hF hev
                                exact ⟨f2, (hLeafEq f2).symm.trans hf2⟩
                            | false =>
                                simp only [Bool.false_eq_true, ite_false] at hev ⊢; rw [← hLeafEq f1] at hev
                                obtain ⟨f2, hf2⟩ := ih b1 _ slots effEnvH effEnvL effH effL noSub substH _ _ loads .checked st o f1 hs heL hNoneH hNoneL hok hfa' hfr' hch' hcfr' hlh hlfr hld' hF hev
                                exact ⟨f2, by simp only [evalSymTree, hcH, hnzf, Bool.false_eq_true, ite_false]; exact hf2⟩
                  | _ => simp at hbp
      | letJoin l1 c1 =>
          unfold symTreeEqModBypassAux at hbp; dsimp only at hbp; cases tL with
          | letJoin l2 c2 =>
              simp only [Bool.and_eq_true] at hbp
              cases hl : evalSymTree onCall onCut slots (if fwd then effH else effL) (if fwd then effEnvH else effEnvL) (if fwd then l1 else l2) st f1 with
              | timeout =>
                  cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev hl <;> simp [hl] at hev
              | done ol =>
                  obtain ⟨fl2, hfl2⟩ := ih l1 l2 slots effEnvH effEnvL effH effL noSub substH facts conds loads .unchecked st ol f1
                    hs heL hNoneH hNoneL hok hfa hfr hch hcfr hlh hlfr (fun h => by cases h) hbp.1 hl
                  cases ol with
                  | ub | trap _ _ =>
                      cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev hl hfl2 ⊢
                      · rw [hl] at hev; cases hev; exact ⟨fl2, by rw [hfl2]⟩
                      · rw [hl] at hev; cases hev; exact ⟨fl2, by rw [hfl2]⟩
                  | ret rvs tr =>
                      cases rvs with
                      | nil =>
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev hl hfl2 ⊢
                          · rw [hl] at hev; cases hev; exact ⟨fl2, by rw [hfl2]⟩
                          · rw [hl] at hev; cases hev; exact ⟨fl2, by rw [hfl2]⟩
                      | cons v rs =>
                          cases rs with
                          | cons _ _ =>
                              cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev hl hfl2 ⊢
                              · rw [hl] at hev; cases hev; exact ⟨fl2, by rw [hfl2]⟩
                              · rw [hl] at hev; cases hev; exact ⟨fl2, by rw [hfl2]⟩
                          | nil =>
                              have hevC : evalSymTree onCall onCut slots (if fwd then effH + 1 else effL + 1)
                                  (if fwd then (fun j => if j == effH then some v else effEnvH j) else (fun j => if j == effL then some v else effEnvL j))
                                  (if fwd then c1 else c2) st f1 = .done o := by
                                cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree] at hev hl ⊢ <;> (rw [hl] at hev; exact hev)
                              obtain ⟨fc, hfc⟩ := ih c1 c2 slots
                                (fun j => if j == effH then some v else effEnvH j)
                                (fun j => if j == effL then some v else effEnvL j)
                                (effH + 1) (effL + 1) noSub (if noSub then substH else substH.insert effH (.eff effL))
                                facts conds .empty .unchecked st o f1 hs
                                (effEnv_update_def effEnvL effL v heL)
                                (effEnv_update_none effEnvH effH v hNoneH)
                                (effEnv_update_none effEnvL effL v hNoneL)
                                (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH v hok)
                                (low3FactsHold_update slots effEnvL effL v facts hfa hfr)
                                (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                                (condsHold_update slots effEnvL effL v conds hch hcfr)
                                (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                (fun _ _ hp => by simp [NatTrie.find?] at hp) (fun _ _ hp => by simp [NatTrie.find?] at hp)
                                (fun h => by cases h) hbp.2 hevC
                              let fm := Nat.max fl2 fc
                              have hlm := evalSymTree_mono onCall onCut hMonoCall hMonoCut _ slots _ _ st _ fl2 fm (Nat.le_max_left _ _) hfl2
                              have hcm := evalSymTree_mono onCall onCut hMonoCall hMonoCut _ slots _ _ st o fc fm (Nat.le_max_right _ _) hfc
                              cases fwd with
                              | true =>
                                  simp only [ite_true] at hlm hcm ⊢
                                  exact ⟨fm, by rw [evalSymTree]; dsimp only; rw [hlm]; exact hcm⟩
                              | false =>
                                  simp only [Bool.false_eq_true, ite_false] at hlm hcm ⊢
                                  exact ⟨fm, by rw [evalSymTree]; dsimp only; rw [hlm]; exact hcm⟩
          | branch c2 arm2 b2 =>
              cases arm2 with
              | eff ae2 a2 =>
                  cases ae2 with
                  | load addr2 w2 =>
                      cases l1 with
                      | branch lc1 arm1 f1t =>
                          cases arm1 with
                          | eff lae1 lt1 =>
                              cases lae1 with
                              | load laddr lw =>
                                  cases lt1 with
                                  | ret eTs =>
                                      cases eTs with
                                      | cons eT eTr =>
                                          cases eTr with
                                          | nil =>
                                              cases f1t with
                                              | ret eFs =>
                                                  cases eFs with
                                                  | cons eF eFr =>
                                                      cases eFr with
                                                      | nil =>
                                                          dsimp only at hbp
                                                          simp only [Bool.and_eq_true, beq_iff_eq] at hbp
                                                          obtain ⟨⟨⟨⟨⟨⟨hce, hwe⟩, hae⟩, heTDef⟩, heFDef⟩, hT⟩, hF⟩ := hbp
                                                          subst hwe
                                                          let lc1' := substExprOpt nParams effL noSub substH lc1
                                                          let laddr' := substExprOpt nParams effL noSub substH laddr
                                                          let eT' := substExpr nParams (effL + 1) (substH.insert effH (.eff effL)) eT
                                                          let eF' := substExprOpt nParams effL noSub substH eF
                                                          have hce' := symExprEq_eq lc1' c2 hce; subst hce'
                                                          have hae' := symExprEq_eq laddr' addr2 hae; subst hae'
                                                          have hlcEq : evalSym slots effEnvH lc1 = evalSym slots effEnvL lc1' := hevE lc1
                                                          have hlaEq : evalSym slots effEnvH laddr = evalSym slots effEnvL laddr' := hevE laddr
                                                          cases hc : evalSym slots effEnvL lc1' with
                                                          | none =>
                                                              have hcH : evalSym slots effEnvH lc1 = none := hlcEq.trans hc
                                                              cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hc, hcH] at hev ⊢ <;> exact ⟨0, hev⟩
                                                          | some cv =>
                                                              have hcH : evalSym slots effEnvH lc1 = some cv := hlcEq.trans hc
                                                              by_cases hnz : (cv != 0) = true
                                                              · obtain ⟨hch', hcfr'⟩ := insertCond_sound slots effEnvL effL conds hch hcfr lc1' true cv hc hnz
                                                                have hfa1 := addTreeBranchFacts_sound slots effEnvL effL lc1' cv true facts hfa hc hnz
                                                                have hfr1 := addTreeBranchFacts_fresh effL lc1' true facts hfr
                                                                cases ha : evalSym slots effEnvL laddr' with
                                                                | none =>
                                                                    have haH : evalSym slots effEnvH laddr = none := hlaEq.trans ha
                                                                    cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hc, hcH, hnz, ha, haH] at hev ⊢ <;> exact ⟨0, hev⟩
                                                                | some va =>
                                                                    have haH : evalSym slots effEnvH laddr = some va := hlaEq.trans ha
                                                                    let lv := memReadBytes st.mem va lw
                                                                    let effEnvH1 := fun j => if j == effH then some lv else effEnvH j
                                                                    let effEnvL1 := fun j => if j == effL then some lv else effEnvL j
                                                                    obtain ⟨rT, hrT⟩ := exprDefined_eval slots effEnvL1 nParams (effL + 1) hs (effEnv_update_def effEnvL effL lv heL) eT' heTDef
                                                                    have hokInner : EffSubstOk slots effEnvH1 effEnvL1 nParams (effH + 1) (effL + 1) false (substH.insert effH (.eff effL)) :=
                                                                      effSubstOk_insertBoth slots effEnvH effEnvL nParams effH effL noSub substH (.eff effL) lv lv (by simp [evalSym]) (Nat.lt_succ_self effL) hok
                                                                    have hrTH : evalSym slots effEnvH1 eT = some rT :=
                                                                      (evalSym_substExprOpt slots effEnvH1 effEnvL1 nParams (effH + 1) (effL + 1) false (substH.insert effH (.eff effL)) hs (effEnv_update_def effEnvL effL lv heL)
                                                                        (effEnv_update_none effEnvH effH lv hNoneH) (effEnv_update_none effEnvL effL lv hNoneL) hokInner eT).trans hrT
                                                                    have hLhsH : ∀ f, evalSymTree onCall onCut slots effH effEnvH
                                                                        (.branch lc1 (.eff (.load laddr lw) (.ret [eT])) (.ret [eF])) st f = .done (.ret [rT] st.trace) := by
                                                                      intro f
                                                                      simp only [evalSymTree, hcH, hnz, ite_true, haH]
                                                                      change (match List.mapM (evalSym slots effEnvH1) [eT] with
                                                                        | some vals => EvalRes.done (Obs.ret vals st.trace)
                                                                        | none => EvalRes.done Obs.ub) = .done (.ret [rT] st.trace)
                                                                      simp [hrTH]
                                                                    obtain ⟨hlh', hlfr'⟩ := insertLoad_sound slots effEnvL st effL loads hlh hlfr laddr' lw va ha
                                                                    have hStep := ih c1 a2 slots (fun j => if j == effH then some rT else effEnvH j) effEnvL1 (effH + 1) (effL + 1) false (substH.insert effH eT')
                                                                      _ _ _ .unchecked st o f1 hs (effEnv_update_def effEnvL effL lv heL)
                                                                      (effEnv_update_none effEnvH effH rT hNoneH) (effEnv_update_none effEnvL effL lv hNoneL)
                                                                      (effSubstOk_insertBoth slots effEnvH effEnvL nParams effH effL noSub substH eT' rT lv hrT (exprDefined_freshEffs nParams (effL + 1) eT' heTDef) hok)
                                                                      (low3FactsHold_update slots effEnvL effL lv _ hfa1 hfr1)
                                                                      (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr1 x hx))
                                                                      (condsHold_update slots effEnvL effL lv _ hch' hcfr')
                                                                      (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr' ks p hp))
                                                                      hlh' hlfr' (fun h => by cases h) hT
                                                                    cases fwd with
                                                                    | true =>
                                                                        simp only [ite_true] at hev ⊢
                                                                        rw [evalSymTree, hLhsH f1] at hev
                                                                        obtain ⟨f2, hf2⟩ := hStep hev
                                                                        exact ⟨f2, by simp only [evalSymTree, hc, hnz, ite_true, ha]; exact hf2⟩
                                                                    | false =>
                                                                        simp only [Bool.false_eq_true, ite_false] at hev ⊢
                                                                        simp only [evalSymTree, hc, hnz, ite_true, ha] at hev
                                                                        obtain ⟨f2, hf2⟩ := hStep hev
                                                                        exact ⟨f2, by rw [evalSymTree, hLhsH f2]; exact hf2⟩
                                                              · have hnzf : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                                                                obtain ⟨hch', hcfr'⟩ := insertCond_sound slots effEnvL effL conds hch hcfr lc1' false cv hc hnzf
                                                                obtain ⟨rF, hrF⟩ := exprDefined_eval slots effEnvL nParams effL hs heL eF' heFDef
                                                                have hrFH : evalSym slots effEnvH eF = some rF := (hevE eF).trans hrF
                                                                have hLhsH : ∀ f, evalSymTree onCall onCut slots effH effEnvH
                                                                    (.branch lc1 (.eff (.load laddr lw) (.ret [eT])) (.ret [eF])) st f = .done (.ret [rF] st.trace) := by
                                                                  intro f
                                                                  simp only [evalSymTree, hcH, hnzf, Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, hrFH,
                                                                    Option.pure_def, Option.bind_eq_bind, Option.bind_some]
                                                                have hStep := ih c1 b2 slots (fun j => if j == effH then some rF else effEnvH j) effEnvL (effH + 1) effL false (substH.insert effH eF')
                                                                  _ _ loads .unchecked st o f1 hs heL (effEnv_update_none effEnvH effH rF hNoneH) hNoneL
                                                                  (effSubstOk_insertH slots effEnvH effEnvL nParams effH effL noSub substH eF' rF hrF (exprDefined_freshEffs nParams effL eF' heFDef) hok)
                                                                  (addTreeBranchFacts_sound slots effEnvL effL lc1' cv false facts hfa hc hnzf)
                                                                  (addTreeBranchFacts_fresh effL lc1' false facts hfr) hch' hcfr' hlh hlfr (fun h => by cases h) hF
                                                                cases fwd with
                                                                | true =>
                                                                    simp only [ite_true] at hev ⊢
                                                                    rw [evalSymTree, hLhsH f1] at hev
                                                                    obtain ⟨f2, hf2⟩ := hStep hev
                                                                    exact ⟨f2, by simp only [evalSymTree, hc, hnzf, Bool.false_eq_true, ite_false]; exact hf2⟩
                                                                | false =>
                                                                    simp only [Bool.false_eq_true, ite_false] at hev ⊢
                                                                    simp only [evalSymTree, hc, hnzf, Bool.false_eq_true, ite_false] at hev
                                                                    obtain ⟨f2, hf2⟩ := hStep hev
                                                                    exact ⟨f2, by rw [evalSymTree, hLhsH f2]; exact hf2⟩
                                                      | cons _ _ => simp at hbp
                                                  | nil => simp at hbp
                                              | _ => simp at hbp
                                          | cons _ _ => simp at hbp
                                      | nil => simp at hbp
                                  | _ => simp at hbp
                              | _ => simp at hbp
                          | _ => simp at hbp
                      | _ => simp at hbp
                  | _ => simp at hbp
              | _ => simp at hbp
          | _ => simp at hbp
      | eff e1 n1 =>
          unfold symTreeEqModBypassAux at hbp; dsimp only at hbp; cases e1 with
          | load addr w =>
              dsimp only at hbp; let addr' := substExprOpt nParams effL noSub substH addr
              have haEq : evalSym slots effEnvH addr = evalSym slots effEnvL addr' := hevE addr
              cases hfl : findLoad loads (substExprOpt nParams effL noSub substH addr) w with
              | some prevL =>
                  simp only [hfl] at hbp
                  obtain ⟨hprevLt, va, hva, hprevEq⟩ := findLoad_sound slots effEnvL st effL loads hlh hlfr addr' w prevL hfl
                  have hvaH : evalSym slots effEnvH addr = some va := haEq.trans hva; let lv := memReadBytes st.mem va w
                  have hStep := ih n1 tL slots (fun j => if j == effH then some lv else effEnvH j) effEnvL (effH + 1) effL false
                    (substH.insert effH (.eff prevL)) facts conds loads leafMode st o f1 hs heL
                    (effEnv_update_none effEnvH effH lv hNoneH) hNoneL
                    (effSubstOk_insertH slots effEnvH effEnvL nParams effH effL noSub substH (.eff prevL) lv (by simpa [evalSym] using hprevEq) hprevLt hok)
                    hfa hfr hch hcfr hlh hlfr hld hbp
                  cases fwd with
                  | true => simp only [ite_true] at hev |-; simp only [evalSymTree, hvaH] at hev; exact hStep hev
                  | false =>
                      simp only [Bool.false_eq_true, ite_false] at hev |-; cases (hStep hev); rename_i f2 hf2
                      exact ⟨f2, by simp only [evalSymTree, hvaH]; exact hf2⟩
              | none =>
                  simp only [hfl] at hbp; cases tL with
                  | eff e2 n2 =>
                      simp only [Bool.and_eq_true] at hbp
                      have hee := symEffEq_eq_local (.load addr' w) e2 hbp.1; subst hee
                      cases hva : evalSym slots effEnvL addr' with
                      | none =>
                          have hvaH : evalSym slots effEnvH addr = none := haEq.trans hva
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hva, hvaH] at hev ⊢ <;> exact ⟨0, hev⟩
                      | some va =>
                          have hvaH : evalSym slots effEnvH addr = some va := haEq.trans hva
                          let lv := memReadBytes st.mem va w
                          obtain ⟨hlh', hlfr'⟩ := insertLoad_sound slots effEnvL st effL loads hlh hlfr addr' w va hva
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hva, hvaH] at hev ⊢
                          · exact ih n1 n2 slots (fun j => if j == effH then some lv else effEnvH j) (fun j => if j == effL then some lv else effEnvL j)
                              (effH + 1) (effL + 1) noSub (if noSub then substH else substH.insert effH (.eff effL)) facts conds _ .unchecked st o f1
                              hs (effEnv_update_def effEnvL effL lv heL) (effEnv_update_none effEnvH effH lv hNoneH) (effEnv_update_none effEnvL effL lv hNoneL)
                              (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH lv hok)
                              (low3FactsHold_update slots effEnvL effL lv facts hfa hfr) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                              (condsHold_update slots effEnvL effL lv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                              hlh' hlfr' (fun h => by cases h) hbp.2 hev
                          · exact ih n1 n2 slots (fun j => if j == effH then some lv else effEnvH j) (fun j => if j == effL then some lv else effEnvL j)
                              (effH + 1) (effL + 1) noSub (if noSub then substH else substH.insert effH (.eff effL)) facts conds _ .unchecked st o f1
                              hs (effEnv_update_def effEnvL effL lv heL) (effEnv_update_none effEnvH effH lv hNoneH) (effEnv_update_none effEnvL effL lv hNoneL)
                              (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH lv hok)
                              (low3FactsHold_update slots effEnvL effL lv facts hfa hfr) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                              (condsHold_update slots effEnvL effL lv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                              hlh' hlfr' (fun h => by cases h) hbp.2 hev
                  | _ => simp at hbp
          | tvecLen sym es stCode =>
              dsimp only at hbp; let es' := substExprOpt nParams effL noSub substH es
              have hesEq : evalSym slots effEnvH es = evalSym slots effEnvL es' := hevE es; cases tL with
              | eff e2 n2 =>
                  cases e2 with
                  | tvecLen sym2 es2 stCode2 =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hbp
                      obtain ⟨⟨⟨hsym, hes2⟩, hst⟩, hnx⟩ := hbp
                      subst hsym; subst hst; have hes2' := symExprEq_eq es' es2 hes2; subst hes2'
                      cases hv : evalSym slots effEnvL es' with
                      | none =>
                          have hvH : evalSym slots effEnvH es = none := hesEq.trans hv
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hv, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
                      | some vv =>
                          have hvH : evalSym slots effEnvH es = some vv := hesEq.trans hv
                          have hStepTv : ∀ (rv : Int64) (st' : AirState),
                              evalSymTree onCall onCut slots (if fwd then effH + 1 else effL + 1)
                                (if fwd then (fun j => if j == effH then some rv else effEnvH j) else (fun j => if j == effL then some rv else effEnvL j))
                                (if fwd then n1 else n2) st' f1 = .done o →
                              ∃ f2, evalSymTree onCall onCut slots (if fwd then effL + 1 else effH + 1)
                                (if fwd then (fun j => if j == effL then some rv else effEnvL j) else (fun j => if j == effH then some rv else effEnvH j))
                                (if fwd then n2 else n1) st' f2 = .done o :=
                            fun rv st' hevn =>
                              ih n1 n2 slots (fun j => if j == effH then some rv else effEnvH j)
                                (fun j => if j == effL then some rv else effEnvL j) (effH + 1) (effL + 1) noSub
                                (if noSub then substH else substH.insert effH (.eff effL)) facts conds .empty .unchecked st' o f1
                                hs (effEnv_update_def effEnvL effL rv heL) (effEnv_update_none effEnvH effH rv hNoneH) (effEnv_update_none effEnvL effL rv hNoneL)
                                (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH rv hok)
                                (low3FactsHold_update slots effEnvL effL rv facts hfa hfr) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                                (condsHold_update slots effEnvL effL rv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                (fun _ _ hp => by simp [NatTrie.find?] at hp) (fun _ _ hp => by simp [NatTrie.find?] at hp)
                                (fun h => by cases h) hnx hevn
                          cases hokT : (tvAnd64 vv 7 == 5 && tvAnd64 (memReadBytes st.mem (vv + (-5)) 8) 248 == Int64.ofNat stCode) <;>
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hv, hvH, hokT] at hev ⊢
                          · exact hStepTv _ _ hev
                          · exact hStepTv _ _ hev
                          · exact hStepTv _ _ hev
                          · exact hStepTv _ _ hev
                  | load aLen2 w2 =>
                      by_cases hw8 : w2 = 8
                      · subst hw8
                        let cTag := normBinFacts facts .eq (normBinFacts facts .bitAnd es' (.const 7)) (.const 5)
                        let aHdr := normBinFacts facts .add es' (.const (-5))
                        let aLen := normBinFacts facts .add es' (.const 3); cases hfTag : findCond conds cTag with
                        | none => dsimp only [cTag, es'] at hfTag; simp [hfTag] at hbp | some bTag =>
                            cases bTag with | false => dsimp only [cTag, es'] at hfTag; simp [hfTag] at hbp | true =>
                                cases hfHdr : findLoad loads aHdr 8 with
                                | none => dsimp only [cTag, aHdr, es'] at hfTag hfHdr; simp [hfTag, hfHdr] at hbp
                                | some prevHdr =>
                                    have hTagS : findCond conds (normBinFacts facts .eq (normBinFacts facts .bitAnd (substExprOpt nParams effL noSub substH es) (.const 7)) (.const 5)) = some true := hfTag
                                    have hHdrS : findLoad loads (normBinFacts facts .add (substExprOpt nParams effL noSub substH es) (.const (-5))) 8 = some prevHdr := hfHdr
                                    simp only [hTagS, hHdrS] at hbp
                                    let cSub := normBinFacts facts .eq (normBinFacts facts .bitAnd (.eff prevHdr) (.const 248)) (.const (Int64.ofNat stCode))
                                    cases hfSub : findCond conds cSub with
                                    | none => dsimp only [cSub] at hfSub; simp [hfSub] at hbp | some bSub =>
                                        cases bSub with
                                        | false => dsimp only [cSub] at hfSub; simp [hfSub] at hbp | true =>
                                            have hSubS : findCond conds (normBinFacts facts .eq (normBinFacts facts .bitAnd (.eff prevHdr) (.const 248)) (.const (Int64.ofNat stCode))) = some true := hfSub
                                            simp only [hSubS, Bool.and_eq_true] at hbp
                                            obtain ⟨⟨hesDef, haLenB⟩, hnx⟩ := hbp
                                            have haLenEq := symExprEq_eq aLen aLen2 haLenB; subst haLenEq
                                            obtain ⟨vTag, hvTag, hTagNz⟩ := findCond_sound slots effEnvL conds hch cTag true hfTag
                                            obtain ⟨_, vHdrAddr, hvHdrAddr, hPrevHdr⟩ := findLoad_sound slots effEnvL st effL loads hlh hlfr aHdr 8 prevHdr hfHdr
                                            obtain ⟨vSub, hvSub, hSubNz⟩ := findCond_sound slots effEnvL conds hch cSub true hfSub
                                            obtain ⟨vv, hv⟩ := exprDefined_eval slots effEnvL nParams effL hs heL es' hesDef
                                            have hvH : evalSym slots effEnvH es = some vv := hesEq.trans hv
                                            have hEvTag : evalSym slots effEnvL cTag = some (tvEq64 (tvAnd64 vv 7) 5) :=
                                              evalSym_normBinFacts slots effEnvL facts hfa .eq _ (.const 5) (tvAnd64 vv 7) 5
                                                (evalSym_normBinFacts slots effEnvL facts hfa .bitAnd es' (.const 7) vv 7 hv rfl) rfl
                                            have hvTagEq : vTag = tvEq64 (tvAnd64 vv 7) 5 := Option.some.inj (hvTag.symm.trans hEvTag)
                                            rw [hvTagEq] at hTagNz; have h5 : (tvAnd64 vv 7 == 5) = true := by
                                              simp only [tvEq64] at hTagNz; cases h : (tvAnd64 vv 7 == 5) <;> simp [h] at hTagNz ⊢
                                            have hEvHdrA : evalSym slots effEnvL aHdr = some (vv + (-5)) := by
                                              simpa [evalPureBin, tvAdd64] using evalSym_normBinFacts slots effEnvL facts hfa .add es' (.const (-5)) vv (-5) hv rfl
                                            have hvHdrEq : vHdrAddr = vv + (-5) := Option.some.inj (hvHdrAddr.symm.trans hEvHdrA)
                                            rw [hvHdrEq] at hPrevHdr; let hdr := memReadBytes st.mem (vv + (-5)) 8
                                            have hPrevHdr' : evalSym slots effEnvL (.eff prevHdr) = some hdr := hPrevHdr
                                            have hEvSub : evalSym slots effEnvL cSub = some (tvEq64 (tvAnd64 hdr 248) (Int64.ofNat stCode)) :=
                                              evalSym_normBinFacts slots effEnvL facts hfa .eq _ (.const (Int64.ofNat stCode)) (tvAnd64 hdr 248) (Int64.ofNat stCode)
                                                (evalSym_normBinFacts slots effEnvL facts hfa .bitAnd (.eff prevHdr) (.const 248) hdr 248 hPrevHdr' rfl) rfl
                                            have hvSubEq : vSub = tvEq64 (tvAnd64 hdr 248) (Int64.ofNat stCode) := Option.some.inj (hvSub.symm.trans hEvSub)
                                            rw [hvSubEq] at hSubNz
                                            have hSub : (tvAnd64 hdr 248 == Int64.ofNat stCode) = true := by
                                              simp only [tvEq64] at hSubNz; cases h : (tvAnd64 hdr 248 == Int64.ofNat stCode) <;> simp [h] at hSubNz ⊢
                                            have hBoth : (tvAnd64 vv 7 == 5 && tvAnd64 (memReadBytes st.mem (vv + (-5)) 8) 248 == Int64.ofNat stCode) = true := by
                                              simp [h5, hSub, hdr]
                                            have hEvLenA : evalSym slots effEnvL aLen = some (vv + 3) := by
                                              simpa [evalPureBin, tvAdd64] using evalSym_normBinFacts slots effEnvL facts hfa .add es' (.const 3) vv 3 hv rfl
                                            let lv := memReadBytes st.mem (vv + 3) 8; let rvH := tvShl64 lv 3
                                            obtain ⟨hlh', hlfr'⟩ := insertLoad_sound slots effEnvL st effL loads hlh hlfr aLen 8 (vv + 3) hEvLenA
                                            have hRep : evalSym slots (fun j => if j == effL then some lv else effEnvL j) (normBinFacts [] .shl (.eff effL) (.const 3)) = some rvH :=
                                              evalSym_normBinFacts slots (fun j => if j == effL then some lv else effEnvL j) [] (fun _ h => by cases h) .shl (.eff effL) (.const 3) lv 3 (by simp [evalSym]) rfl
                                            have hRepFr : FreshEffs (effL + 1) (normBinFacts [] .shl (.eff effL) (.const 3)) :=
                                              normBinFacts_fresh (effL + 1) [] .shl (.eff effL) (.const 3) (Nat.lt_succ_self effL) trivial
                                            have hStep := ih n1 n2 slots (fun j => if j == effH then some rvH else effEnvH j)
                                              (fun j => if j == effL then some lv else effEnvL j) (effH + 1) (effL + 1) false
                                              (substH.insert effH (normBinFacts [] .shl (.eff effL) (.const 3))) facts conds _ .unchecked st o f1
                                              hs (effEnv_update_def effEnvL effL lv heL) (effEnv_update_none effEnvH effH rvH hNoneH) (effEnv_update_none effEnvL effL lv hNoneL)
                                              (effSubstOk_insertBoth slots effEnvH effEnvL nParams effH effL noSub substH (normBinFacts [] .shl (.eff effL) (.const 3)) rvH lv hRep hRepFr hok)
                                              (low3FactsHold_update slots effEnvL effL lv facts hfa hfr) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                                              (condsHold_update slots effEnvL effL lv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                              hlh' hlfr' (fun h => by cases h) hnx
                                            cases fwd with
                                            | true =>
                                                simp only [ite_true] at hev ⊢
                                                simp only [evalSymTree, hvH, hBoth, ite_true] at hev
                                                obtain ⟨f2, hf2⟩ := hStep hev
                                                exact ⟨f2, by simp only [evalSymTree, hEvLenA]; exact hf2⟩
                                            | false =>
                                                simp only [Bool.false_eq_true, ite_false] at hev ⊢
                                                simp only [evalSymTree, hEvLenA] at hev
                                                obtain ⟨f2, hf2⟩ := hStep hev
                                                exact ⟨f2, by simp only [evalSymTree, hvH, hBoth, ite_true]; exact hf2⟩
                      · cases w2 with
                        | zero => simp at hbp
                        | succ w1 => cases w1 with | zero => simp at hbp | succ w2a => cases w2a with | zero => simp at hbp | succ w3 => cases w3 with | zero => simp at hbp | succ w4 => cases w4 with | zero => simp at hbp | succ w5 => cases w5 with | zero => simp at hbp | succ w6 => cases w6 with | zero => simp at hbp | succ w7 => cases w7 with | zero => simp at hbp | succ w8 => cases w8 with | zero => exact False.elim (hw8 rfl) | succ _ => simp at hbp
                  | divS _ _ | remS _ _ | checkBounds _ _ | checkTag _ _ | store _ _ _ | call _ _ | callRt _ _ | i64Clz _ | printI64 _ | allocFresh _ | reuseInPlace _ _ =>
                      simp at hbp
              | _ => simp at hbp
          | i64Clz es =>
              dsimp only at hbp; let es' := substExprOpt nParams effL noSub substH es
              have hesEq : evalSym slots effEnvH es = evalSym slots effEnvL es' := hevE es
              have hSkipClz : ∀ (hbpS : (match findCond conds (normBinFacts facts .eq (normBinFacts facts .bitAnd es' (.const 7)) (.const 0)) with
                  | some true =>
                      exprDefined nParams effL es' &&
                      symTreeEqModBypassAux srcMod (buildAirFnMap srcMod.funcs) nParams sz (effH + 1) effL false
                        (substH.insert effH (normBinFacts facts .shl (normUn .clz (normBinFacts facts .shrS es' (.const 3))) (.const 3)))
                        facts conds loads leafMode n1 tL
                  | _ => false) = true),
                  ∃ f2, evalSymTree onCall onCut slots (if fwd then effL else effH) (if fwd then effEnvL else effEnvH)
                    (if fwd then tL else .eff (.i64Clz es) n1) st f2 = .done o := by
                intro hbpS
                let cTag := normBinFacts facts .eq (normBinFacts facts .bitAnd es' (.const 7)) (.const 0)
                cases hfTag : findCond conds cTag with
                | none => dsimp only [cTag] at hfTag; simp [hfTag] at hbpS | some bTag =>
                    cases bTag with | false => dsimp only [cTag] at hfTag; simp [hfTag] at hbpS | true =>
                        dsimp only [cTag] at hfTag; simp only [hfTag, Bool.and_eq_true] at hbpS
                        obtain ⟨hesDef, hnx⟩ := hbpS
                        obtain ⟨vTag, hvTag, hTagNz⟩ := findCond_sound slots effEnvL conds hch cTag true hfTag
                        obtain ⟨vv, hv⟩ := exprDefined_eval slots effEnvL nParams effL hs heL es' hesDef
                        have hvH : evalSym slots effEnvH es = some vv := hesEq.trans hv
                        have hEvTag : evalSym slots effEnvL cTag = some (tvEq64 (tvAnd64 vv 7) 0) :=
                          evalSym_normBinFacts slots effEnvL facts hfa .eq _ (.const 0) (tvAnd64 vv 7) 0
                            (evalSym_normBinFacts slots effEnvL facts hfa .bitAnd es' (.const 7) vv 7 hv rfl) rfl
                        have hvTagEq : vTag = tvEq64 (tvAnd64 vv 7) 0 := Option.some.inj (hvTag.symm.trans hEvTag)
                        rw [hvTagEq] at hTagNz; have h0 : (tvAnd64 vv 7 == 0) = true := by
                          simp only [tvEq64] at hTagNz; cases h : (tvAnd64 vv 7 == 0) <;> simp [h] at hTagNz ⊢
                        let vClz := normBinFacts facts .shl (normUn .clz (normBinFacts facts .shrS es' (.const 3))) (.const 3)
                        let rvH := tvShl64 (tvClz64 (tvShrS64 vv 3)) 3
                        have hEvClz : evalSym slots effEnvL vClz = some rvH :=
                          evalSym_normBinFacts slots effEnvL facts hfa .shl _ (.const 3) (tvClz64 (tvShrS64 vv 3)) 3
                            (evalSym_normUn slots effEnvL .clz _ (tvShrS64 vv 3)
                              (evalSym_normBinFacts slots effEnvL facts hfa .shrS es' (.const 3) vv 3 hv rfl)) rfl
                        have hClzFr : FreshEffs effL vClz :=
                          normBinFacts_fresh effL facts .shl _ (.const 3)
                            (normUn_fresh effL .clz _ (normBinFacts_fresh effL facts .shrS es' (.const 3) (exprDefined_fresh nParams effL es' hesDef) trivial)) trivial
                        have hStep := ih n1 tL slots (fun j => if j == effH then some rvH else effEnvH j) effEnvL (effH + 1) effL false
                          (substH.insert effH vClz) facts conds loads leafMode st o f1
                          hs heL (effEnv_update_none effEnvH effH rvH hNoneH) hNoneL
                          (effSubstOk_insertH slots effEnvH effEnvL nParams effH effL noSub substH vClz rvH hEvClz hClzFr hok)
                          hfa hfr hch hcfr hlh hlfr hld hnx
                        cases fwd with
                        | true =>
                            simp only [ite_true] at hev |-; simp only [evalSymTree, hvH, h0, ite_true] at hev
                            exact hStep hev
                        | false =>
                            simp only [Bool.false_eq_true, ite_false] at hev |-; cases (hStep hev); rename_i f2 hf2
                            exact ⟨f2, by simp only [evalSymTree, hvH, h0, ite_true]; exact hf2⟩
              cases tL with
              | eff e2 n2 =>
                  cases e2 with
                  | i64Clz es2 =>
                      simp only [Bool.and_eq_true] at hbp; cases hbp; rename_i hes2 hnx
                      have hes2' := symExprEq_eq es' es2 hes2; subst hes2'; cases hv : evalSym slots effEnvL es' with
                      | none =>
                          have hvH : evalSym slots effEnvH es = none := hesEq.trans hv
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hv, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
                      | some vv =>
                          have hvH : evalSym slots effEnvH es = some vv := hesEq.trans hv
                          have hStepClz : ∀ (rv : Int64) (st' : AirState),
                              evalSymTree onCall onCut slots (if fwd then effH + 1 else effL + 1)
                                (if fwd then (fun j => if j == effH then some rv else effEnvH j) else (fun j => if j == effL then some rv else effEnvL j))
                                (if fwd then n1 else n2) st' f1 = .done o →
                              ∃ f2, evalSymTree onCall onCut slots (if fwd then effL + 1 else effH + 1)
                                (if fwd then (fun j => if j == effL then some rv else effEnvL j) else (fun j => if j == effH then some rv else effEnvH j))
                                (if fwd then n2 else n1) st' f2 = .done o :=
                            fun rv st' hevn =>
                              ih n1 n2 slots (fun j => if j == effH then some rv else effEnvH j)
                                (fun j => if j == effL then some rv else effEnvL j) (effH + 1) (effL + 1) noSub
                                (if noSub then substH else substH.insert effH (.eff effL)) facts conds .empty .unchecked st' o f1
                                hs (effEnv_update_def effEnvL effL rv heL) (effEnv_update_none effEnvH effH rv hNoneH) (effEnv_update_none effEnvL effL rv hNoneL)
                                (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH rv hok)
                                (low3FactsHold_update slots effEnvL effL rv facts hfa hfr) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                                (condsHold_update slots effEnvL effL rv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                (fun _ _ hp => by simp [NatTrie.find?] at hp) (fun _ _ hp => by simp [NatTrie.find?] at hp)
                                (fun h => by cases h) hnx hevn
                          cases hokC : (tvAnd64 vv 7 == 0) <;>
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hv, hvH, hokC] at hev ⊢
                          · exact hStepClz _ _ hev
                          · exact hStepClz _ _ hev
                          · exact hStepClz _ _ hev
                          · exact hStepClz _ _ hev
                  | divS _ _ | remS _ _ | checkBounds _ _ | checkTag _ _ | load _ _ | store _ _ _ | call _ _ | callRt _ _ | tvecLen _ _ _ | printI64 _ | allocFresh _ | reuseInPlace _ _ =>
                      exact hSkipClz hbp
              | ret _ | trap _ | tailcall _ _ | jmp _ _ | branch _ _ _ | letJoin _ _ => exact hSkipClz hbp
          | call callee as =>
              dsimp only at hbp; cases tL with
              | eff e2 n2 =>
                  simp only [Bool.and_eq_true] at hbp
                  have hSubCall : substEffOpt nParams effL noSub substH (.call callee as) = .call callee (substListOpt nParams effL noSub substH as) := by
                    cases noSub <;> rfl
                  rw [hSubCall] at hbp
                  have hee := symEffEq_eq_local (.call callee (substListOpt nParams effL noSub substH as)) e2 hbp.1; subst hee
                  have hm := hevL as; cases f1 with
                  | zero =>
                      cases fwd <;> (simp only [ite_true, Bool.false_eq_true, ite_false] at hev; simp [evalSymTree] at hev)
                  | succ f1' =>
                      cases hmap : (substListOpt nParams effL noSub substH as).mapM (evalSym slots effEnvL) with
                      | none =>
                          have hmapH : as.mapM (evalSym slots effEnvH) = none := hm.trans hmap; cases fwd with
                          | true => simp only [ite_true, evalSymTree, hmapH] at hev; exact ⟨1, by simp [evalSymTree, hmap, hev]⟩
                          | false => simp only [Bool.false_eq_true, ite_false, evalSymTree, hmap] at hev; exact ⟨1, by simp [evalSymTree, hmapH, hev]⟩
                      | some vs =>
                          have hmapH : as.mapM (evalSym slots effEnvH) = some vs := hm.trans hmap
                          cases hc : onCall callee vs st f1' with
                          | timeout =>
                              cases fwd with
                              | true => simp only [ite_true, evalSymTree, hmapH, hc] at hev; cases hev
                              | false => simp only [Bool.false_eq_true, ite_false, evalSymTree, hmap, hc] at hev; cases hev
                          | done co =>
                              cases co with
                              | ub | trap _ _ =>
                                  cases fwd with
                                  | true => simp only [ite_true, evalSymTree, hmapH, hc] at hev; cases hev; exact ⟨f1' + 1, by simp [evalSymTree, hmap, hc]⟩
                                  | false => simp only [Bool.false_eq_true, ite_false, evalSymTree, hmap, hc] at hev; cases hev; exact ⟨f1' + 1, by simp [evalSymTree, hmapH, hc]⟩
                              | ret rvs tr' =>
                                  cases rvs with
                                  | nil =>
                                      cases fwd with
                                      | true => simp only [ite_true, evalSymTree, hmapH, hc] at hev; cases hev; exact ⟨f1' + 1, by simp [evalSymTree, hmap, hc]⟩
                                      | false => simp only [Bool.false_eq_true, ite_false, evalSymTree, hmap, hc] at hev; cases hev; exact ⟨f1' + 1, by simp [evalSymTree, hmapH, hc]⟩
                                  | cons rv rt =>
                                      cases rt with
                                      | cons _ _ =>
                                          cases fwd with
                                          | true => simp only [ite_true, evalSymTree, hmapH, hc] at hev; cases hev; exact ⟨f1' + 1, by simp [evalSymTree, hmap, hc]⟩
                                          | false => simp only [Bool.false_eq_true, ite_false, evalSymTree, hmap, hc] at hev; cases hev; exact ⟨f1' + 1, by simp [evalSymTree, hmapH, hc]⟩
                                      | nil =>
                                          have hevN : evalSymTree onCall onCut slots (if fwd then effH + 1 else effL + 1)
                                              (if fwd then (fun j => if j == effH then some rv else effEnvH j) else (fun j => if j == effL then some rv else effEnvL j))
                                              (if fwd then n1 else n2) { st with trace := tr' } f1' = .done o := by
                                            cases fwd with
                                            | true => simp only [ite_true, evalSymTree, hmapH, hc] at hev; exact hev
                                            | false => simp only [Bool.false_eq_true, ite_false, evalSymTree, hmap, hc] at hev; exact hev
                                          obtain ⟨fn2, hfn2⟩ := ih n1 n2 slots
                                            (fun j => if j == effH then some rv else effEnvH j)
                                            (fun j => if j == effL then some rv else effEnvL j)
                                            (effH + 1) (effL + 1) noSub (if noSub then substH else substH.insert effH (.eff effL))
                                            facts conds .empty .unchecked { st with trace := tr' } o f1' hs
                                            (effEnv_update_def effEnvL effL rv heL)
                                            (effEnv_update_none effEnvH effH rv hNoneH)
                                            (effEnv_update_none effEnvL effL rv hNoneL)
                                            (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH rv hok)
                                            (low3FactsHold_update slots effEnvL effL rv facts hfa hfr)
                                            (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                                            (condsHold_update slots effEnvL effL rv conds hch hcfr)
                                            (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                            (fun _ _ hp => by simp [NatTrie.find?] at hp) (fun _ _ hp => by simp [NatTrie.find?] at hp)
                                            (fun h => by cases h) hbp.2 hevN
                                          let fm := Nat.max f1' fn2
                                          have hcm := hMonoCall callee vs st _ f1' fm (Nat.le_max_left _ _) hc
                                          have hnm := evalSymTree_mono onCall onCut hMonoCall hMonoCut _ slots _ _ _ o fn2 fm (Nat.le_max_right _ _) hfn2
                                          cases fwd with
                                          | true =>
                                              simp only [ite_true] at hnm ⊢
                                              exact ⟨fm + 1, by rw [evalSymTree]; dsimp only; rw [hmap]; dsimp only; rw [hcm]; exact hnm⟩
                                          | false =>
                                              simp only [Bool.false_eq_true, ite_false] at hnm ⊢
                                              exact ⟨fm + 1, by rw [evalSymTree]; dsimp only; rw [hmapH]; dsimp only; rw [hcm]; exact hnm⟩
              | branch c t1 t2 =>
                  simp only [Bool.and_eq_true] at hbp; cases hbp; rename_i hNoS hbp
                  obtain ⟨heffEq, henvEq, _⟩ := hok.2.1 hNoS
                  subst heffEq; subst henvEq; have hOneArm : forall (taken : Bool) (baseBr recBr : SymTree),
                      symTreeEq (.eff (.call callee as) n1) recBr = true →
                      checkBypassArm srcMod (buildAirFnMap srcMod.funcs) nParams effH facts callee as n1 c taken baseBr = true →
                      ∀ cv, evalSym slots effEnvH c = some cv →
                      evalSymTree onCall onCut slots effH effEnvH
                        (if fwd then .eff (.call callee as) n1 else (if (cv != 0) == taken then baseBr else recBr)) st f1 = .done o →
                      ∃ f2, evalSymTree onCall onCut slots effH effEnvH
                        (if fwd then (if (cv != 0) == taken then baseBr else recBr) else .eff (.call callee as) n1) st f2 = .done o := by
                    intro taken baseBr recBr hrec hba cv hc hev0
                    have hreq := symTreeEq_eq _ _ hrec; subst hreq
                    by_cases hhit : ((cv != 0) == taken) = true
                    · have htk : (cv != 0) = taken := beq_iff_eq.mp hhit
                      obtain ⟨vs, rv, v, fc, hmap, hrv, hbase, hcont, hcall⟩ :=
                        checkBypassArm_eval_call srcMod slots effEnvH nParams effH facts callee as n1 c cv taken baseBr st hs heL hfa hfr hc htk hba
                      subst hbase; cases fwd with
                      | true =>
                          simp only [hhit, ite_true] at hev0 |-; cases f1 with
                          | zero => simp [evalSymTree] at hev0 | succ f1' =>
                              simp only [evalSymTree, hmap] at hev0; cases hco : onCall callee vs st f1' with
                              | timeout => simp [hco] at hev0 | done co =>
                                  obtain ⟨fc', hfc'⟩ := hCallSub callee vs st co f1' hco
                                  have hcoEq : co = .ret [v] st.trace := evalAirFn_det_local srcMod callee vs st co (.ret [v] st.trace) fc' fc hfc' hcall
                                  subst hcoEq; simp only [hco] at hev0
                                  have hst : { st with trace := st.trace } = st := by cases st; rfl
                                  rw [hst, evalSymTree_substSymTreeEff onCall onCut slots effEnvH nParams effH rv v hs heL hrv n1 hcont st f1'] at hev0
                                  exact ⟨f1', hev0⟩
                      | false =>
                          simp only [hhit, ite_true, Bool.false_eq_true, ite_false] at hev0 ⊢
                          obtain ⟨fc', hfc'⟩ := hCallSup rfl callee vs st (.ret [v] st.trace) fc hcall
                          rw [← evalSymTree_substSymTreeEff onCall onCut slots effEnvH nParams effH rv v hs heL hrv n1 hcont st f1] at hev0
                          let fm := Nat.max fc' f1
                          have hcm := hMonoCall callee vs st (.ret [v] st.trace) fc' fm (Nat.le_max_left _ _) hfc'
                          have hnm := evalSymTree_mono onCall onCut hMonoCall hMonoCut n1 slots _ (effH + 1) st o f1 fm (Nat.le_max_right _ _) hev0
                          have hst : { st with trace := st.trace } = st := by cases st; rfl
                          exact ⟨fm + 1, by rw [evalSymTree]; dsimp only; rw [hmap]; dsimp only; rw [hcm]; dsimp only; rw [hst]; exact hnm⟩
                    · have hhf : ((cv != 0) == taken) = false := Bool.eq_false_iff.mpr hhit
                      cases fwd <;> simp only [hhf, Bool.false_eq_true, ite_false, ite_true] at hev0 ⊢ <;> exact ⟨f1, hev0⟩
                  simp only [Bool.or_eq_true, Bool.and_eq_true] at hbp; simp only [ite_self] at hev |-
                  rcases hbp with ⟨hrec, hba⟩ | ⟨hrec, hba⟩
                  · have hcDef : exprDefined nParams effH c = true := by
                      simp only [checkBypassArm, Bool.and_eq_true] at hba; exact hba.1.1.2
                    obtain ⟨cv, hc⟩ := exprDefined_eval slots effEnvH nParams effH hs heL c hcDef
                    have hbrEq : ∀ (f : Nat), evalSymTree onCall onCut slots effH effEnvH (.branch c t1 t2) st f =
                        evalSymTree onCall onCut slots effH effEnvH (if (cv != 0) == true then t1 else t2) st f := by
                      intro f; simp only [evalSymTree, hc]; cases (cv != 0) <;> rfl
                    cases fwd with
                    | true =>
                        simp only [ite_true] at hev |-; cases (hOneArm true t1 t2 hrec hba cv hc hev); rename_i f2 hf2
                        exact ⟨f2, (hbrEq f2).trans hf2⟩
                    | false =>
                        simp only [Bool.false_eq_true, ite_false] at hev |-; rw [hbrEq f1] at hev
                        exact hOneArm true t1 t2 hrec hba cv hc hev
                  · have hcDef : exprDefined nParams effH c = true := by
                      simp only [checkBypassArm, Bool.and_eq_true] at hba; exact hba.1.1.2
                    obtain ⟨cv, hc⟩ := exprDefined_eval slots effEnvH nParams effH hs heL c hcDef
                    have hbrEq : ∀ (f : Nat), evalSymTree onCall onCut slots effH effEnvH (.branch c t1 t2) st f =
                        evalSymTree onCall onCut slots effH effEnvH (if (cv != 0) == false then t2 else t1) st f := by
                      intro f; simp only [evalSymTree, hc]; cases (cv != 0) <;> rfl
                    cases fwd with
                    | true =>
                        simp only [ite_true] at hev |-; cases (hOneArm false t2 t1 hrec hba cv hc hev); rename_i f2 hf2
                        exact ⟨f2, (hbrEq f2).trans hf2⟩
                    | false =>
                        simp only [Bool.false_eq_true, ite_false] at hev |-; rw [hbrEq f1] at hev
                        exact hOneArm false t2 t1 hrec hba cv hc hev
              | _ => simp at hbp
          | checkTag ev tag =>
              dsimp only at hbp; cases tL with
              | eff e2 n2 =>
                  simp only [Bool.and_eq_true] at hbp; let ev' := substExprOpt nParams effL noSub substH ev
                  have hSubCt : substEffOpt nParams effL noSub substH (.checkTag ev tag) = .checkTag ev' tag := by cases noSub <;> rfl
                  rw [hSubCt] at hbp; have hee := symEffEq_eq_local (.checkTag ev' tag) e2 hbp.1; subst hee
                  have hvEq : evalSym slots effEnvH ev = evalSym slots effEnvL ev' := hevE ev
                  cases hv : evalSym slots effEnvL ev' with
                  | none =>
                      have hvH : evalSym slots effEnvH ev = none := hvEq.trans hv
                      cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hv, hvH] at hev ⊢ <;> exact ⟨0, hev⟩
                  | some vv =>
                      have hvH : evalSym slots effEnvH ev = some vv := hvEq.trans hv
                      cases htag : ((vv.toUInt64 &&& 7).toNat != tag) with
                      | true =>
                          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hv, hvH, htag] at hev ⊢ <;> exact ⟨0, hev⟩
                      | false =>
                          have hlh' := loadsHold_update slots effEnvL st effL vv loads hlh hlfr
                          have hlfr' : LoadsFresh (effL + 1) loads :=
                            fun ks p hp => ⟨freshEffs_mono (Nat.le_succ _) (hlfr ks p hp).1, Nat.lt_succ_of_lt (hlfr ks p hp).2⟩
                          cases tag with
                          | zero =>
                              obtain ⟨hfa1, hfr1⟩ := checkTag0_facts slots effEnvL effL 0 ev' vv facts hfa hfr hv htag
                              cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hv, hvH, htag] at hev ⊢
                              · exact ih n1 n2 slots (fun j => if j == effH then some vv else effEnvH j) (fun j => if j == effL then some vv else effEnvL j)
                                  (effH + 1) (effL + 1) noSub (if noSub then substH else substH.insert effH (.eff effL)) _ conds loads .unchecked st o f1
                                  hs (effEnv_update_def effEnvL effL vv heL) (effEnv_update_none effEnvH effH vv hNoneH) (effEnv_update_none effEnvL effL vv hNoneL)
                                  (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH vv hok)
                                  (low3FactsHold_update slots effEnvL effL vv _ hfa1 hfr1) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr1 x hx))
                                  (condsHold_update slots effEnvL effL vv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                  hlh' hlfr' (fun h => by cases h) hbp.2 hev
                              · exact ih n1 n2 slots (fun j => if j == effH then some vv else effEnvH j) (fun j => if j == effL then some vv else effEnvL j)
                                  (effH + 1) (effL + 1) noSub (if noSub then substH else substH.insert effH (.eff effL)) _ conds loads .unchecked st o f1
                                  hs (effEnv_update_def effEnvL effL vv heL) (effEnv_update_none effEnvH effH vv hNoneH) (effEnv_update_none effEnvL effL vv hNoneL)
                                  (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH vv hok)
                                  (low3FactsHold_update slots effEnvL effL vv _ hfa1 hfr1) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr1 x hx))
                                  (condsHold_update slots effEnvL effL vv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                  hlh' hlfr' (fun h => by cases h) hbp.2 hev
                          | succ _ =>
                              cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false, evalSymTree, hv, hvH, htag] at hev ⊢
                              · exact ih n1 n2 slots (fun j => if j == effH then some vv else effEnvH j) (fun j => if j == effL then some vv else effEnvL j)
                                  (effH + 1) (effL + 1) noSub (if noSub then substH else substH.insert effH (.eff effL)) facts conds loads .unchecked st o f1
                                  hs (effEnv_update_def effEnvL effL vv heL) (effEnv_update_none effEnvH effH vv hNoneH) (effEnv_update_none effEnvL effL vv hNoneL)
                                  (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH vv hok)
                                  (low3FactsHold_update slots effEnvL effL vv facts hfa hfr) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                                  (condsHold_update slots effEnvL effL vv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                  hlh' hlfr' (fun h => by cases h) hbp.2 hev
                              · exact ih n1 n2 slots (fun j => if j == effH then some vv else effEnvH j) (fun j => if j == effL then some vv else effEnvL j)
                                  (effH + 1) (effL + 1) noSub (if noSub then substH else substH.insert effH (.eff effL)) facts conds loads .unchecked st o f1
                                  hs (effEnv_update_def effEnvL effL vv heL) (effEnv_update_none effEnvH effH vv hNoneH) (effEnv_update_none effEnvL effL vv hNoneL)
                                  (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH vv hok)
                                  (low3FactsHold_update slots effEnvL effL vv facts hfa hfr) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                                  (condsHold_update slots effEnvL effL vv conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                                  hlh' hlfr' (fun h => by cases h) hbp.2 hev
              | _ => simp at hbp
          | divS _ _ | remS _ _ | checkBounds _ _ | store _ _ _ | callRt _ _ | printI64 _ | allocFresh _ | reuseInPlace _ _ =>
              dsimp only at hbp; cases tL with
              | eff e2 n2 =>
                  simp only [Bool.and_eq_true] at hbp; have hee := symEffEq_eq_local _ e2 hbp.1; subst hee
                  have hnx : symTreeEqModBypassAux srcMod (buildAirFnMap srcMod.funcs) nParams sz (effH + 1) (effL + 1) noSub
                      (if noSub then substH else substH.insert effH (.eff effL)) facts conds .empty .unchecked n1 n2 = true := by
                    have h2 := hbp.2
                    cases noSub <;> simpa only [substEffOpt, ite_true, Bool.false_eq_true, ite_false] using h2
                  exact evalSymTree_eff_step_subst onCall onCut slots effEnvH effEnvL nParams effH effL noSub substH hs heL hNoneH hNoneL hok
                    _ (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h) n1 n2 st o f1 fwd
                    (fun v st' hevn => ih n1 n2 slots (fun j => if j == effH then some v else effEnvH j)
                      (fun j => if j == effL then some v else effEnvL j) (effH + 1) (effL + 1) noSub
                      (if noSub then substH else substH.insert effH (.eff effL)) facts conds .empty .unchecked st' o f1
                      hs (effEnv_update_def effEnvL effL v heL) (effEnv_update_none effEnvH effH v hNoneH) (effEnv_update_none effEnvL effL v hNoneL)
                      (effSubstOk_stepBoth slots effEnvH effEnvL nParams effH effL noSub substH v hok)
                      (low3FactsHold_update slots effEnvL effL v facts hfa hfr) (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx))
                      (condsHold_update slots effEnvL effL v conds hch hcfr) (fun ks p hp => freshEffs_mono (Nat.le_succ _) (hcfr ks p hp))
                      (fun _ _ hp => by simp [NatTrie.find?] at hp) (fun _ _ hp => by simp [NatTrie.find?] at hp)
                      (fun h => by cases h) hnx hevn) hev
              | _ => simp at hbp

private theorem evalSymTree_foldPureBranchTreeDef
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (nParams : Nat) (t : SymTree) :
    ∀ slots effIdx effEnv st fuel,
      (∀ i, i < nParams → (slots i).isSome = true) →
      (∀ j, j < effIdx → (effEnv j).isSome = true) →
      let res := foldPureBranchTreeDef nParams effIdx t
      evalSymTree onCall onCut slots effIdx effEnv res.1 st fuel =
      evalSymTree onCall onCut slots effIdx effEnv t st fuel ∧
      (res.2 = true → ∃ e v, res.1 = .ret [e] ∧ evalSym slots effEnv e = some v) := by
  induction t with
  | ret vs =>
      intro slots effIdx effEnv st fuel hs he; cases vs with
      | nil => exact (.intro rfl (fun h => by simp [foldPureBranchTreeDef] at h)) | cons e rs =>
          cases rs with | cons _ _ => exact (.intro rfl (fun h => by simp [foldPureBranchTreeDef] at h)) | nil =>
              refine (.intro rfl (fun h => ?_)); simp only [foldPureBranchTreeDef] at h
              obtain ⟨v, hv⟩ := exprDefined_eval slots effEnv nParams effIdx hs he e h
              exact ⟨e, v, rfl, hv⟩
  | trap _ | tailcall _ _ | jmp _ _ => intro _ _ _ _ _ _ _; exact (.intro rfl (fun h => by cases h))
  | branch c t f iht ihf =>
      intro slots effIdx effEnv st fuel hs he; cases (iht slots effIdx effEnv st fuel hs he); rename_i htEv htDef
      cases (ihf slots effIdx effEnv st fuel hs he); rename_i hfEv hfDef; dsimp only [foldPureBranchTreeDef]
      cases hgd : ((foldPureBranchTreeDef nParams effIdx t).2 && (foldPureBranchTreeDef nParams effIdx f).2 && exprDefined nParams effIdx c) with
      | false =>
          simp only [Bool.false_eq_true, ite_false]; refine (.intro ?_ (fun h => by cases h))
          simp only [evalSymTree]; cases evalSym slots effEnv c with
          | none => rfl | some vc => dsimp only; split <;> first | exact htEv | exact hfEv
      | true =>
          simp only [ite_true]; simp only [Bool.and_eq_true] at hgd
          obtain ⟨⟨hdt, hdf⟩, hdc⟩ := hgd
          obtain ⟨e1, v1, ht1, hv1⟩ := htDef hdt
          obtain ⟨e2, v2, hf2, hv2⟩ := hfDef hdf
          cases (exprDefined_eval slots effEnv nParams effIdx hs he c hdc); rename_i vc hvc; rw [ht1, hf2]; dsimp only
          have hns := evalSym_normSelect slots effEnv c e1 e2 vc v1 v2 hvc hv1 hv2
          refine ⟨?_, fun _ => ⟨normSelect c e1 e2, _, rfl, hns⟩⟩
          rw [ht1] at htEv; rw [hf2] at hfEv
          simp only [evalSymTree, hvc, ← htEv, ← hfEv, List.mapM_cons, List.mapM_nil, hns, hv1, hv2,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some]
          cases (vc != 0) <;> rfl
  | eff e next ihn =>
      intro slots effIdx effEnv st fuel hs he; refine (.intro ?_ (fun h => by cases h)); have hNext : forall rv st' f',
          evalSymTree onCall onCut slots (effIdx + 1) (fun k => if k == effIdx then some rv else effEnv k)
            (foldPureBranchTreeDef nParams (effIdx + 1) next).1 st' f' =
          evalSymTree onCall onCut slots (effIdx + 1) (fun k => if k == effIdx then some rv else effEnv k) next st' f' :=
        fun rv st' f' => (ihn slots (effIdx + 1) (fun k => if k == effIdx then some rv else effEnv k) st' f' hs (effEnv_update_def effEnv effIdx rv he)).1
      dsimp only [foldPureBranchTreeDef]; cases e with
      | divS a b | remS a b =>
          simp only [evalSymTree]
          cases evalSym slots effEnv a <;> cases evalSym slots effEnv b <;> dsimp only <;> try rfl
          split <;> first | rfl | exact hNext _ _ _
      | checkBounds idx len =>
          simp only [evalSymTree]
          cases evalSym slots effEnv idx <;> cases evalSym slots effEnv len <;> dsimp only <;> try rfl
          split <;> first | rfl | exact hNext _ _ _
      | checkTag ev tag =>
          simp only [evalSymTree]; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          split <;> first | rfl | exact hNext _ _ _
      | load ea w =>
          simp only [evalSymTree]; cases evalSym slots effEnv ea <;> dsimp only <;> try rfl
          exact hNext _ _ _
      | store ea ev w =>
          simp only [evalSymTree]
          cases evalSym slots effEnv ea <;> cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          exact hNext _ _ _
      | call callee eargs =>
          simp only [evalSymTree]; cases fuel with | zero => rfl | succ f' =>
              dsimp only; cases eargs.mapM (evalSym slots effEnv) with | none => rfl | some argVals =>
                  dsimp only; cases onCall callee argVals st f' with | timeout => rfl | done co =>
                      cases co with | ub | trap _ _ => rfl | ret rvs tr' =>
                          cases rvs with | nil => rfl | cons rv rt =>
                              cases rt with | nil => exact hNext rv _ f' | cons _ _ => rfl
      | callRt sym eargs =>
          simp only [evalSymTree]; cases eargs.mapM (evalSym slots effEnv) <;> dsimp only <;> try rfl
          exact hNext _ _ _
      | tvecLen sym ev stCode =>
          simp only [evalSymTree]; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          split <;> exact hNext _ _ _
      | i64Clz ev =>
          simp only [evalSymTree]; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          split <;> exact hNext _ _ _
      | printI64 ev | allocFresh ev | reuseInPlace ev _ =>
          simp only [evalSymTree]; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          exact hNext _ _ _
  | letJoin lhs cont _ ihc =>
      intro slots effIdx effEnv st fuel hs he; refine (.intro ?_ (fun h => by cases h))
      dsimp only [foldPureBranchTreeDef, evalSymTree]
      cases evalSymTree onCall onCut slots effIdx effEnv lhs st fuel with | timeout => rfl | done ol =>
          cases ol with | ub | trap _ _ => rfl | ret rvs _ =>
              cases rvs with | nil => rfl | cons rv rt =>
                  cases rt with
                  | nil => exact (ihc slots (effIdx + 1) _ st fuel hs (effEnv_update_def effEnv effIdx rv he)).1
                  | cons _ _ => rfl

private theorem evalSymTree_symTreeEqModBypass_dir
    (srcMod : AirMod) (fwd : Bool)
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (hMonoCall : ∀ nm as st o f1 f2, f1 ≤ f2 → onCall nm as st f1 = .done o → onCall nm as st f2 = .done o)
    (hMonoCut : ∀ c as st o f1 f2, f1 ≤ f2 → onCut c as st f1 = .done o → onCut c as st f2 = .done o)
    (hCallSub : ∀ nm as st o f, onCall nm as st f = .done o → ∃ f1, evalAirFn srcMod nm as st f1 = .done o)
    (hCallSup : fwd = false → ∀ nm as st o f1, evalAirFn srcMod nm as st f1 = .done o → ∃ f, onCall nm as st f = .done o)
    (nParams : Nat) (tH : SymTree) :
    ∀ tL slots facts st o f1,
      (∀ i, i < nParams → (slots i).isSome = true) →
      Low3FactsHold slots (fun _ => none) facts →
      (∀ e, e ∈ facts → FreshEffs 0 e) →
      symTreeEqModBypass srcMod (buildAirFnMap srcMod.funcs) nParams 0 facts tH tL = true →
      evalSymTree onCall onCut slots 0 (fun _ => none) (if fwd then tH else tL) st f1 = .done o →
      ∃ f2, evalSymTree onCall onCut slots 0 (fun _ => none) (if fwd then tL else tH) st f2 = .done o := by
  intro tL slots facts st o f1 hs hfa hfr hbp hev
  have hRunAux : ∀ (uH uL : SymTree),
      symTreeEqModBypassAux srcMod (buildAirFnMap srcMod.funcs) nParams (symTreeHeight uH) 0 0 true .empty facts .empty .empty .unchecked uH uL = true →
      evalSymTree onCall onCut slots 0 (fun _ => none) (if fwd then uH else uL) st f1 = .done o →
      ∃ f2, evalSymTree onCall onCut slots 0 (fun _ => none) (if fwd then uL else uH) st f2 = .done o := by
    intro uH uL haux hevU
    have hok0 : EffSubstOk slots (fun _ => none) (fun _ => none) nParams 0 0 true .empty :=
      ⟨Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ h => by omega, fun _ h => by omega⟩
    have hev' : evalSymTree onCall onCut slots (if fwd then 0 else 0) (if fwd then (fun _ => none) else (fun _ => none)) (if fwd then uH else uL) st f1 = .done o := by
      simpa using hevU
    obtain ⟨f2, hf2⟩ := evalSymTree_symTreeEqModBypassAux_dir srcMod fwd onCall onCut hMonoCall hMonoCut hCallSub hCallSup nParams
      (symTreeHeight uH) uH uL slots (fun _ => none) (fun _ => none) 0 0 true .empty facts .empty .empty .unchecked st o f1
      hs (fun _ hj => by omega) (fun _ _ => rfl) (fun _ _ => rfl) hok0 hfa hfr
      (fun _ _ hp => by simp [NatTrie.find?] at hp) (fun _ _ hp => by simp [NatTrie.find?] at hp)
      (fun _ _ hp => by simp [NatTrie.find?] at hp) (fun _ _ hp => by simp [NatTrie.find?] at hp)
      (fun h => by cases h) haux hev'
    exact ⟨f2, by simpa using hf2⟩
  unfold symTreeEqModBypass at hbp
  cases heq : symTreeEq tH tL with
  | true =>
      have h := symTreeEq_eq tH tL heq; subst h
      cases fwd <;> exact ⟨f1, hev⟩
  | false =>
      simp only [heq, Bool.false_eq_true, ite_false] at hbp
      cases haux : symTreeEqModBypassAux srcMod (buildAirFnMap srcMod.funcs) nParams (symTreeHeight tH) 0 0 true .empty facts .empty .empty .unchecked tH tL with
      | true => exact hRunAux tH tL haux hev
      | false =>
          simp only [haux, Bool.false_eq_true, ite_false] at hbp
          cases hbr : symTreeHasBranch tL with
          | false => simp [hbr] at hbp
          | true =>
          simp only [hbr, ite_true, Bool.or_eq_true] at hbp
          let tH' := foldPureBranchTree nParams 0 tH
          let tL' := foldPureBranchTree nParams 0 tL
          have hFoldH : ∀ f, evalSymTree onCall onCut slots 0 (fun _ => none) tH' st f =
              evalSymTree onCall onCut slots 0 (fun _ => none) tH st f :=
            fun f => (evalSymTree_foldPureBranchTreeDef onCall onCut nParams tH slots 0 (fun _ => none) st f hs (fun _ hj => by omega)).1
          have hFoldL : ∀ f, evalSymTree onCall onCut slots 0 (fun _ => none) tL' st f =
              evalSymTree onCall onCut slots 0 (fun _ => none) tL st f :=
            fun f => (evalSymTree_foldPureBranchTreeDef onCall onCut nParams tL slots 0 (fun _ => none) st f hs (fun _ hj => by omega)).1
          have hevF : evalSymTree onCall onCut slots 0 (fun _ => none) (if fwd then tH' else tL') st f1 = .done o := by
            cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hev ⊢
            · rw [hFoldL f1]; exact hev
            · rw [hFoldH f1]; exact hev
          have hStep : ∃ f2, evalSymTree onCall onCut slots 0 (fun _ => none) (if fwd then tL' else tH') st f2 = .done o := by
            rcases hbp with heq' | haux'
            · have h := symTreeEq_eq tH' tL' heq'
              cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hevF ⊢
              · rw [h]; exact ⟨f1, hevF⟩
              · rw [← h]; exact ⟨f1, hevF⟩
            · exact hRunAux tH' tL' haux' hevF
          obtain ⟨f2, hf2⟩ := hStep
          cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hf2 ⊢
          · rw [hFoldH f2] at hf2; exact ⟨f2, hf2⟩
          · rw [hFoldL f2] at hf2; exact ⟨f2, hf2⟩

/-- Check one cutpoint pair `(cH, cL)` for symbolic decision-tree equality under cutpoint renaming (O(log B) indexed!). -/
def checkCutPairRefinesFast (srcMod optMod : AirMod) (fnH fnL : AirFn)
    (bmH bmL : NatMap AirBlk) (fnMapH fnMapL : TvStrMap AirFn)
    (cutsH cutsL : List BlockId) (revMap : List (BlockId × BlockId))
    (inlined : List String) (depth : Nat) (cH cL : BlockId) : Bool :=
  match bmH.find? cH, bmL.find? cL with
  | some bH, some bL =>
      bH.params.length == bL.params.length &&
      varsDistinct bH.params && varsDistinct bL.params &&
      match symExecAirTreeFast srcMod fnH fnMapH bmH cutsH inlined depth (initSymMap bH.params) [] 0 bH.insts bH.term,
            symExecAirTreeFast optMod fnL fnMapL bmL cutsL [] depth (initSymMap bL.params) [] 0 bL.insts bL.term with
      | some tH, some tL => symTreeEq tH (renameSymTreeCuts revMap tL)
      | _, _ => false
  | _, _ => false

def checkCutPairRefines (srcMod optMod : AirMod) (fnH fnL : AirFn)
    (cutsH cutsL : List BlockId) (revMap : List (BlockId × BlockId))
    (inlined : List String) (depth : Nat) (cH cL : BlockId) : Bool :=
  match findBlk? fnH cH, findBlk? fnL cL with
  | some bH, some bL =>
      bH.params.length == bL.params.length &&
      varsDistinct bH.params && varsDistinct bL.params &&
      match symExecAirTree srcMod fnH cutsH inlined depth (initSymMap bH.params) [] 0 bH.insts bH.term,
            symExecAirTree optMod fnL cutsL [] depth (initSymMap bL.params) [] 0 bL.insts bL.term with
      | some tH, some tL => symTreeEq tH (renameSymTreeCuts revMap tL)
      | _, _ => false
  | _, _ => false

private theorem checkCutPairRefinesFast_eq (srcMod optMod : AirMod) (fnH fnL : AirFn)
    (cutsH cutsL : List BlockId) (revMap : List (BlockId × BlockId))
    (inlined : List String) (depth : Nat) (cH cL : BlockId) :
    checkCutPairRefinesFast srcMod optMod fnH fnL (buildAirBlkMap fnH.blks) (buildAirBlkMap fnL.blks)
      (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs) cutsH cutsL revMap inlined depth cH cL =
    checkCutPairRefines srcMod optMod fnH fnL cutsH cutsL revMap inlined depth cH cL := by
  simp only [checkCutPairRefinesFast, checkCutPairRefines, buildAirBlkMap_find?, findBlk?, symExecAirTree]

/-- Resolve effective cutpoint pairs, inlined callees, and depth for `(fnH, fnL)` via O(log F) `witMap` lookup. -/
def resolveFnS1WitFast (witMap : TvStrMap Stage1FnWitness) (fnH fnL : AirFn) :
    List (BlockId × BlockId) × List String × Nat :=
  let bmL := buildAirBlkMap fnL.blks
  match witMap.find? fnH.name with
  | some fw =>
      let cps :=
        if fw.cutpoints.isEmpty then
          (collectBackEdgeTargets fnH.blks).filterMap (fun cid =>
            if (bmL.find? cid).isSome then some (cid, cid) else none)
        else fw.cutpoints
      (cps, fw.inlinedCallees, fw.maxDepth)
  | none =>
      let cps :=
        (collectBackEdgeTargets fnH.blks).filterMap (fun cid =>
          if (bmL.find? cid).isSome then some (cid, cid) else none)
      (cps, [], 32)

/-- Resolve effective cutpoint pairs, inlined callees, and depth for `(fnH, fnL)`. -/
def resolveFnS1Wit (wit : Stage1Witness) (fnH fnL : AirFn) :
    List (BlockId × BlockId) × List String × Nat :=
  resolveFnS1WitFast (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) fnH fnL

/-- Check one pair of functions `(fnH, fnL)` reusing prebuilt O(log F) module maps (`fnMapH`, `fnMapL`, `witMap`)! -/
def checkFnRefinesFast (srcMod optMod : AirMod) (fnMapH fnMapL : TvStrMap AirFn)
    (witMap : TvStrMap Stage1FnWitness) (fnH fnL : AirFn) : Bool :=
  let bmH := buildAirBlkMap fnH.blks
  let bmL := buildAirBlkMap fnL.blks
  let (cps, inlined, depth) := resolveFnS1WitFast witMap fnH fnL
  let cutsH := cps.map Prod.fst
  let cutsL := cps.map Prod.snd
  let revMap := cps.map (fun p => (p.2, p.1))
  fnH.name == fnL.name &&
  fnH.params.length == fnL.params.length &&
  varsDistinct fnH.params && varsDistinct fnL.params &&
  pairsBijective cps &&
  checkFnOwnership fnH &&
  checkFnOwnership fnL &&
  match fnH.blks, fnL.blks with
  | bH0 :: _, bL0 :: _ =>
      match symExecAirTreeFast srcMod fnH fnMapH bmH cutsH inlined depth (initSymMap fnH.params) [] 0 bH0.insts bH0.term,
            symExecAirTreeFast optMod fnL fnMapL bmL cutsL [] depth (initSymMap fnL.params) [] 0 bL0.insts bL0.term with
      | some tH, some tL =>
          symTreeEq tH (renameSymTreeCuts revMap tL) &&
          cps.all (fun p => checkCutPairRefinesFast srcMod optMod fnH fnL bmH bmL fnMapH fnMapL cutsH cutsL revMap inlined depth p.1 p.2)
      | _, _ => false
  | _, _ => false

/-- Check one pair of functions `(fnH, fnL)` via cutpoint `SymTree` equivalence (O(B log B) indexed!). -/
def checkFnRefines (srcMod optMod : AirMod) (wit : Stage1Witness) (fnH fnL : AirFn) : Bool :=
  checkFnRefinesFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs)
    (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) fnH fnL

private theorem checkFnRefines_eq (srcMod optMod : AirMod) (wit : Stage1Witness) (fnH fnL : AirFn) :
    checkFnRefines srcMod optMod wit fnH fnL =
      let (cps, inlined, depth) := resolveFnS1Wit wit fnH fnL
      let cutsH := cps.map Prod.fst
      let cutsL := cps.map Prod.snd
      let revMap := cps.map (fun p => (p.2, p.1))
      fnH.name == fnL.name &&
      fnH.params.length == fnL.params.length &&
      varsDistinct fnH.params && varsDistinct fnL.params &&
      pairsBijective cps &&
      checkFnOwnership fnH &&
      checkFnOwnership fnL &&
      match fnH.blks, fnL.blks with
      | bH0 :: _, bL0 :: _ =>
          match symExecAirTree srcMod fnH cutsH inlined depth (initSymMap fnH.params) [] 0 bH0.insts bH0.term,
                symExecAirTree optMod fnL cutsL [] depth (initSymMap fnL.params) [] 0 bL0.insts bL0.term with
          | some tH, some tL =>
              symTreeEq tH (renameSymTreeCuts revMap tL) &&
              cps.all (fun p => checkCutPairRefines srcMod optMod fnH fnL cutsH cutsL revMap inlined depth p.1 p.2)
          | _, _ => false
      | _, _ => false := by
  unfold checkFnRefines checkFnRefinesFast resolveFnS1Wit; dsimp only
  simp only [checkCutPairRefinesFast_eq]; rfl

def checkModFnsRefinesFast (srcMod optMod : AirMod) (fnMapH fnMapL : TvStrMap AirFn)
    (witMap : TvStrMap Stage1FnWitness) : List AirFn → List AirFn → Bool
  | [], [] => true
  | fH :: rH, fL :: rL =>
      checkFnRefinesFast srcMod optMod fnMapH fnMapL witMap fH fL &&
      checkModFnsRefinesFast srcMod optMod fnMapH fnMapL witMap rH rL
  | _, _ => false

def checkModFnsRefines (srcMod optMod : AirMod) (wit : Stage1Witness) : List AirFn → List AirFn → Bool
  | [], [] => true
  | fH :: rH, fL :: rL => checkFnRefines srcMod optMod wit fH fL && checkModFnsRefines srcMod optMod wit rH rL
  | _, _ => false

private theorem checkModFnsRefinesFast_eq (srcMod optMod : AirMod) (wit : Stage1Witness) (fsH fsL : List AirFn) :
    checkModFnsRefinesFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs)
      (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) fsH fsL =
    checkModFnsRefines srcMod optMod wit fsH fsL := by
  induction fsH generalizing fsL with | nil => cases fsL <;> rfl | cons fH rH ih =>
      cases fsL with
      | nil => rfl | cons fL rL => simp only [checkModFnsRefinesFast, checkModFnsRefines, checkFnRefines, ih]

/-- Check one cutpoint pair `(cH, cL)` with fixnum-worker call normalization & leaf bypass. -/
def checkCutPairRefinesWFast (srcMod optMod : AirMod) (fnH fnL : AirFn)
    (bmH bmL : NatMap AirBlk) (fnMapH fnMapL : TvStrMap AirFn) (wMap : TvStrMap Stage1FxWorker)
    (cutsH cutsL : List BlockId) (revMap : List (BlockId × BlockId))
    (inlined : List String) (depth : Nat) (cH cL : BlockId) : Bool :=
  match bmH.find? cH, bmL.find? cL with
  | some bH, some bL =>
      bH.params.length == bL.params.length &&
      varsDistinct bH.params && varsDistinct bL.params &&
      match symExecAirTreeFast srcMod fnH fnMapH bmH cutsH inlined depth (initSymMap bH.params) [] 0 bH.insts bH.term,
            symExecAirTreeFast optMod fnL fnMapL bmL cutsL [] depth (initSymMap bL.params) [] 0 bL.insts bL.term with
      | some tH, some tL =>
          match normFxWorkerCalls wMap 0 [] tL with
          | some tL1 => symTreeEqModBypass srcMod fnMapH bH.params.length 0 [] tH (renameSymTreeCuts revMap tL1)
          | none => false
      | _, _ => false
  | _, _ => false

/-- Check one source function `(fnH, fnL)` with fixnum-worker call normalization & leaf bypass. -/
def checkFnRefinesWFast (srcMod optMod : AirMod) (fnMapH fnMapL : TvStrMap AirFn)
    (witMap : TvStrMap Stage1FnWitness) (wMap : TvStrMap Stage1FxWorker) (fnH fnL : AirFn) : Bool :=
  let bmH := buildAirBlkMap fnH.blks
  let bmL := buildAirBlkMap fnL.blks
  let (cps, inlined, depth) := resolveFnS1WitFast witMap fnH fnL
  let cutsH := cps.map Prod.fst
  let cutsL := cps.map Prod.snd
  let revMap := cps.map (fun p => (p.2, p.1))
  fnH.name == fnL.name &&
  fnH.params.length == fnL.params.length &&
  varsDistinct fnH.params && varsDistinct fnL.params &&
  pairsBijective cps &&
  checkFnOwnership fnH &&
  checkFnOwnership fnL &&
  match fnH.blks, fnL.blks with
  | bH0 :: _, bL0 :: _ =>
      match symExecAirTreeFast srcMod fnH fnMapH bmH cutsH inlined depth (initSymMap fnH.params) [] 0 bH0.insts bH0.term,
            symExecAirTreeFast optMod fnL fnMapL bmL cutsL [] depth (initSymMap fnL.params) [] 0 bL0.insts bL0.term with
      | some tH, some tL =>
          match normFxWorkerCalls wMap 0 [] tL with
          | some tL1 =>
              symTreeEqModBypass srcMod fnMapH fnH.params.length 0 [] tH (renameSymTreeCuts revMap tL1) &&
              cps.all (fun p => checkCutPairRefinesWFast srcMod optMod fnH fnL bmH bmL fnMapH fnMapL wMap cutsH cutsL revMap inlined depth p.1 p.2)
          | none => false
      | _, _ => false
  | _, _ => false

/-- Check one split unchecked fixnum worker `w` (`fnH = owner`, `fnL = worker`) under `low3Facts = w.fixParams.map .slot`. -/
def checkFxWorkerRefinesFast (srcMod optMod : AirMod) (fnMapH fnMapL : TvStrMap AirFn)
    (witMap : TvStrMap Stage1FnWitness) (wMap : TvStrMap Stage1FxWorker)
    (w : Stage1FxWorker) (fnH fnL : AirFn) : Bool :=
  let bmH := buildAirBlkMap fnH.blks
  let bmL := buildAirBlkMap fnL.blks
  let (_, inlined, depth) := resolveFnS1WitFast witMap fnH fnL
  let facts0 := w.fixParams.map SymExpr.slot
  w.fixParams.all (fun i => i < fnH.params.length) &&
  fnH.params.length == fnL.params.length &&
  varsDistinct fnH.params && varsDistinct fnL.params &&
  checkFnOwnership fnH &&
  checkFnOwnership fnL &&
  match fnH.blks, fnL.blks with
  | bH0 :: _, bL0 :: _ =>
      match symExecAirTreeFast srcMod fnH fnMapH bmH [] inlined depth (initSymMap fnH.params) facts0 0 bH0.insts bH0.term,
            symExecAirTreeFast optMod fnL fnMapL bmL [] [] depth (initSymMap fnL.params) facts0 0 bL0.insts bL0.term with
      | some tH, some tL =>
          match normFxWorkerCalls wMap 0 facts0 tL with
          | some tL1 => symTreeEqModBypass srcMod fnMapH fnH.params.length 0 facts0 tH tL1
          | none => false
      | _, _ => false
  | _, _ => false

def checkStage1WithWorkersFast (srcMod optMod : AirMod) (fnMapH fnMapL : TvStrMap AirFn)
    (witMap : TvStrMap Stage1FnWitness) (ws : List Stage1FxWorker) : Bool :=
  let wMap := buildFxWorkerMap ws
  fnNamesDistinct (ws.map (·.workerName)) &&
  srcMod.funcs.all (fun fH =>
    match fnMapL.find? fH.name with
    | some fL => checkFnRefinesWFast srcMod optMod fnMapH fnMapL witMap wMap fH fL
    | none => false) &&
  ws.all (fun w =>
    (fnMapH.find? w.workerName).isNone &&
    match fnMapH.find? w.ownerName, fnMapL.find? w.workerName with
    | some fH, some fL => checkFxWorkerRefinesFast srcMod optMod fnMapH fnMapL witMap wMap w fH fL
    | _, _ => false) &&
  optMod.funcs.all (fun fL => (fnMapH.find? fL.name).isSome || (wMap.find? fL.name).isSome)

/-- Top-level Stage 1 Translation Validation Checker (`AIR-H -> AIR-L`), O(F log F) indexed!
    Tries the zero-overhead lockstep `symTreeEq` fast path first when `fxWorkers` is empty,
    falling back seamlessly to `symTreeEqModBypass` for `cond -> select` and redundant-check/load folding. -/
def checkStage1Mod (srcMod optMod : AirMod) (wit : Stage1Witness) : Bool :=
  let fnMapH := buildAirFnMap srcMod.funcs
  let fnMapL := buildAirFnMap optMod.funcs
  let witMap := TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))
  checkDirectOnlyMod srcMod &&
  checkDirectOnlyMod optMod &&
  fnNamesDistinct (srcMod.funcs.map (·.name)) &&
  fnNamesDistinct (optMod.funcs.map (·.name)) &&
  if wit.fxWorkers.isEmpty then
    checkModFnsRefinesFast srcMod optMod fnMapH fnMapL witMap srcMod.funcs optMod.funcs ||
    checkStage1WithWorkersFast srcMod optMod fnMapH fnMapL witMap []
  else
    checkStage1WithWorkersFast srcMod optMod fnMapH fnMapL witMap wit.fxWorkers

/-! ### Complete Two-Way Soundness Proof of `checkStage1Mod` (0 sorry, standard axioms only!) -/

private theorem checkModFns_find_pair (srcMod optMod : AirMod) (wit : Stage1Witness)
    (fsH fsL : List AirFn) (nm : String)
    (h : checkModFnsRefines srcMod optMod wit fsH fsL = true) :
    (∀ fH, fsH.find? (fun f => f.name == nm) = some fH →
      ∃ fL, fsL.find? (fun f => f.name == nm) = some fL ∧ checkFnRefines srcMod optMod wit fH fL = true) ∧
    (∀ fL, fsL.find? (fun f => f.name == nm) = some fL →
      ∃ fH, fsH.find? (fun f => f.name == nm) = some fH ∧ checkFnRefines srcMod optMod wit fH fL = true) := by
  induction fsH generalizing fsL with
  | nil =>
      cases fsL with
      | nil => exact ⟨fun _ hf => by simp at hf, fun _ hf => by simp at hf⟩
      | cons _ _ => simp [checkModFnsRefines] at h
  | cons fH rH ih =>
      cases fsL with | nil => simp [checkModFnsRefines] at h | cons fL rL =>
          simp only [checkModFnsRefines, Bool.and_eq_true] at h; have hnm : fH.name = fL.name := by
            have := h.1; simp only [checkFnRefines_eq, Bool.and_eq_true] at this; exact beq_iff_eq.mp this.1.1.1.1.1.1.1
          cases (ih rL h.2); rename_i ih1 ih2; constructor
          . intro g hg; simp only [List.find?_cons] at hg |-
            cases heq : (fH.name == nm)
            . simp only [heq] at hg; have heqL : (fL.name == nm) = false := by rw [<- hnm]; exact heq
              simp only [heqL]; exact ih1 g hg
            · simp only [heq, Option.some.injEq] at hg; subst hg
              have heqL : (fL.name == nm) = true := by rw [← hnm]; exact heq
              exact ⟨fL, by simp [heqL], h.1⟩
          . intro g hg; simp only [List.find?_cons] at hg |-
            cases heq : (fL.name == nm)
            . simp only [heq] at hg; have heqH : (fH.name == nm) = false := by rw [hnm]; exact heq
              simp only [heqH]; exact ih2 g hg
            · simp only [heq, Option.some.injEq] at hg; subst hg
              have heqH : (fH.name == nm) = true := by rw [hnm]; exact heq
              exact ⟨fH, by simp [heqH], h.1⟩

private theorem pairsBijective_find_fst {cps : List (BlockId × BlockId)} (hb : pairsBijective cps = true)
    {cH cL : BlockId} (hmem : (cH, cL) ∈ cps) :
    cps.find? (fun p => p.1 == cH) = some (cH, cL) := by
  induction cps with | nil => cases hmem | cons q qs ih =>
      have hb := pairsBijective_cons q.1 q.2 qs hb; cases hmem with | head => simp | tail _ hmt =>
          have hne : (q.1 == cH) = false := by
            by_cases he : q.1 == cH
            · have h1 : qs.any (fun r => r.1 == q.1 || r.2 == q.2) = true := by
                rw [List.any_eq_true]; exact ⟨(cH, cL), hmt, by simp [(beq_iff_eq.mp he).symm]⟩
              rw [hb.1] at h1; contradiction
            · exact Bool.eq_false_iff.mpr he
          simp only [List.find?_cons, hne]; exact ih hb.2 hmt

private theorem pairsBijective_find_snd {cps : List (BlockId × BlockId)} (hb : pairsBijective cps = true)
    {cH cL : BlockId} (hmem : (cH, cL) ∈ cps) :
    (cps.map (fun p => (p.2, p.1))).find? (fun p => p.1 == cL) = some (cL, cH) := by
  induction cps with | nil => cases hmem | cons q qs ih =>
      have hb := pairsBijective_cons q.1 q.2 qs hb; cases hmem with | head => simp | tail _ hmt =>
          have hne : (q.2 == cL) = false := by
            by_cases he : q.2 == cL
            · have h1 : qs.any (fun r => r.1 == q.1 || r.2 == q.2) = true := by
                rw [List.any_eq_true]; exact ⟨(cH, cL), hmt, by simp [(beq_iff_eq.mp he).symm]⟩
              rw [hb.1] at h1; contradiction
            · exact Bool.eq_false_iff.mpr he
          simp only [List.map_cons, List.find?_cons, hne]; exact ih hb.2 hmt

private theorem pairsBijective_lookup_fst {cps : List (BlockId × BlockId)} (hb : pairsBijective cps = true)
    {cH : BlockId} (hmem : (cps.map Prod.fst).contains cH = true) :
    ∃ cL, (cH, cL) ∈ cps ∧ cps.find? (fun p => p.1 == cH) = some (cH, cL) := by
  rw [List.contains_iff_exists_mem_beq] at hmem
  obtain ⟨x, hx, hxe⟩ := hmem
  rw [List.mem_map] at hx
  obtain ⟨p, hpm, hpx⟩ := hx
  have h1 : p.1 = cH := hpx.trans (beq_iff_eq.mp hxe).symm
  have hpm' : (cH, p.2) ∈ cps := by cases p; dsimp at h1; subst h1; exact hpm
  exact ⟨p.2, hpm', pairsBijective_find_fst hb hpm'⟩

private theorem pairsBijective_lookup_snd {cps : List (BlockId × BlockId)} (hb : pairsBijective cps = true)
    {cL : BlockId} (hmem : (cps.map Prod.snd).contains cL = true) :
    ∃ cH, (cH, cL) ∈ cps ∧ (cps.map (fun p => (p.2, p.1))).find? (fun p => p.1 == cL) = some (cL, cH) := by
  rw [List.contains_iff_exists_mem_beq] at hmem
  obtain ⟨x, hx, hxe⟩ := hmem
  rw [List.mem_map] at hx
  obtain ⟨p, hpm, hpx⟩ := hx
  have h2 : p.2 = cL := hpx.trans (beq_iff_eq.mp hxe).symm
  have hpm' : (p.1, cL) ∈ cps := by cases p; dsimp at h2; subst h2; exact hpm
  exact ⟨p.1, hpm', pairsBijective_find_snd hb hpm'⟩

private theorem evalAirInsts_det (mod : AirMod) (fn : AirFn) (insts : List AirInst) (term : AirTerm)
    (env : AirEnv) (st : AirState) (o1 o2 : Obs) (f1 f2 : Nat)
    (h1 : evalAirInsts mod fn insts term env st f1 = .done o1)
    (h2 : evalAirInsts mod fn insts term env st f2 = .done o2) : o1 = o2 := by
  let fm := Nat.max f1 f2
  have hm1 := (evalAir_mono_aux f1).1 mod fn insts term env st o1 fm (Nat.le_max_left _ _) h1
  have hm2 := (evalAir_mono_aux f2).1 mod fn insts term env st o2 fm (Nat.le_max_right _ _) h2
  rw [hm1] at hm2; cases hm2; rfl

private theorem evalSymTree_rename_eq
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCutH onCutL : BlockId → List Int64 → AirState → Nat → EvalRes)
    (cmap : List (BlockId × BlockId))
    (hCutEq : ∀ cid as st f,
      onCutH (match cmap.find? (fun p => p.1 == cid) with | some (_, c') => c' | none => cid) as st f =
      onCutL cid as st f)
    (t : SymTree) :
    ∀ slots effIdx effEnv st fuel,
      evalSymTree onCall onCutH slots effIdx effEnv (renameSymTreeCuts cmap t) st fuel =
      evalSymTree onCall onCutL slots effIdx effEnv t st fuel := by
  induction t with
  | ret _ | trap _ | tailcall _ _ => intro _ _ _ _ _; rfl | jmp cid es =>
      intro slots effIdx effEnv st fuel; simp only [renameSymTreeCuts]
      cases hmap : cmap.find? (fun p => p.1 == cid) with
      | none =>
          cases fuel with | zero => simp [evalSymTree] | succ f' =>
              simp only [evalSymTree]; cases es.mapM (evalSym slots effEnv) with
              | none => rfl | some vs => have := hCutEq cid vs st f'; simp [hmap] at this; exact this
      | some p =>
          cases fuel with | zero => simp [evalSymTree] | succ f' =>
              simp only [evalSymTree]; cases es.mapM (evalSym slots effEnv) with
              | none => rfl | some vs => have := hCutEq cid vs st f'; simp [hmap] at this; exact this
  | branch c tb fb iht ihf =>
      intro slots effIdx effEnv st fuel; simp only [renameSymTreeCuts, evalSymTree]; cases evalSym slots effEnv c with
      | none => rfl | some cv =>
          by_cases hnz : (cv != 0)
          · simp only [hnz, ite_true]; exact iht _ _ _ _ _
          · simp only [hnz]; exact ihf _ _ _ _ _
  | letJoin lhs cont ihl ihc =>
      intro slots effIdx effEnv st fuel; simp only [renameSymTreeCuts, evalSymTree]
      rw [ihl]; cases evalSymTree onCall onCutL slots effIdx effEnv lhs st fuel with | timeout => rfl | done ol =>
          cases ol with | ub | trap _ _ => rfl | ret rvs _ =>
              cases rvs with | nil => rfl | cons v rs => cases rs with | nil => exact ihc _ _ _ _ _ | cons _ _ => rfl
  | eff e next ih =>
      intro slots effIdx effEnv st fuel; simp only [renameSymTreeCuts, evalSymTree]; cases e with
      | divS ea eb =>
          dsimp only; cases evalSym slots effEnv ea <;> cases evalSym slots effEnv eb <;> dsimp only <;> try rfl
          rename_i va vb; cases h : (vb == 0)
          · simp only [Bool.false_eq_true, ite_false]; exact ih _ _ _ _ _
          · rfl
      | remS ea eb =>
          dsimp only; cases evalSym slots effEnv ea <;> cases evalSym slots effEnv eb <;> dsimp only <;> try rfl
          rename_i va vb; cases h : (vb == 0)
          · simp only [Bool.false_eq_true, ite_false]; exact ih _ _ _ _ _
          · rfl
      | checkBounds ei el =>
          dsimp only; cases evalSym slots effEnv ei <;> cases evalSym slots effEnv el <;> dsimp only <;> try rfl
          rename_i vi vl; cases h : (decide (vi.toInt < 0) || decide (vi.toInt ≥ vl.toInt))
          · simp only [Bool.false_eq_true, ite_false]; exact ih _ _ _ _ _
          · rfl
      | checkTag ev tag =>
          dsimp only; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          rename_i vv; cases h : ((vv.toUInt64 &&& 7).toNat != tag)
          · simp only [Bool.false_eq_true, ite_false]; exact ih _ _ _ _ _
          · rfl
      | load ea w =>
          dsimp only; cases evalSym slots effEnv ea <;> dsimp only <;> try rfl
          exact ih _ _ _ _ _
      | store ea ev w =>
          dsimp only; cases evalSym slots effEnv ea <;> cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          exact ih _ _ _ _ _
      | call callee eargs =>
          dsimp only; cases fuel with | zero => rfl | succ f' =>
              cases List.mapM (evalSym slots effEnv) eargs with | none => rfl | some vs =>
                  dsimp only; cases onCall callee vs st f' with | timeout => rfl | done co =>
                      cases co with | ub | trap _ _ => rfl | ret rvs tr' =>
                          cases rvs with | nil => rfl | cons rv rt =>
                              cases rt with | nil => exact ih _ _ _ _ _ | cons _ _ => rfl
      | callRt sym eargs =>
          dsimp only; cases List.mapM (evalSym slots effEnv) eargs with | none => rfl | some _ => exact ih _ _ _ _ _
      | printI64 ev | allocFresh ev | reuseInPlace ev _ =>
          dsimp only; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          exact ih _ _ _ _ _
      | tvecLen _ ev _ =>
          dsimp only; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          split <;> exact ih _ _ _ _ _
      | i64Clz ev =>
          dsimp only; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          split <;> exact ih _ _ _ _ _

/-- Universal environment-independent cutpoint oracle for clean two-way simulation! -/
private noncomputable def cutOracle (mod : AirMod) (fn : AirFn)
    (cid : BlockId) (as : List Int64) (st : AirState) (_ : Nat) : EvalRes :=
  letI := Classical.propDecidable
  if h : ∃ o, ∀ b e0 e', findBlk? fn cid = some b → envBindList e0 b.params as = some e' →
      ∃ f, evalAirInsts mod fn b.insts b.term e' st f = .done o
  then .done (Classical.choose h)
  else .timeout

private theorem cutOracle_mono (mod : AirMod) (fn : AirFn) (cid : BlockId) (as : List Int64) (st : AirState)
    (o : Obs) (f1 f2 : Nat) (_ : f1 ≤ f2) (h : cutOracle mod fn cid as st f1 = .done o) :
    cutOracle mod fn cid as st f2 = .done o := h

private theorem cutOracle_of_all (mod : AirMod) (fn : AirFn) (cid : BlockId) (b : AirBlk)
    (as : List Int64) (e0 e' : AirEnv) (st : AirState) (o : Obs)
    (hfb : findBlk? fn cid = some b) (hbe : envBindList e0 b.params as = some e')
    (hall : ∀ b0 e1 e2, findBlk? fn cid = some b0 → envBindList e1 b0.params as = some e2 →
      ∃ f, evalAirInsts mod fn b0.insts b0.term e2 st f = .done o) :
    cutOracle mod fn cid as st 0 = .done o := by
  have hex : ∃ o', ∀ b0 e1 e2, findBlk? fn cid = some b0 → envBindList e1 b0.params as = some e2 →
      ∃ f, evalAirInsts mod fn b0.insts b0.term e2 st f = .done o' := ⟨o, hall⟩
  unfold cutOracle
  split
  . rename_i h; congr 1
    cases (Classical.choose_spec h b e0 e' hfb hbe); rename_i f1 hf1; cases (hall b e0 e' hfb hbe); rename_i f2 hf2
    exact evalAirInsts_det mod fn b.insts b.term e' st _ o f1 f2 hf1 hf2
  · rename_i h; exact absurd hex h

private theorem cutOracle_elim (mod : AirMod) (fn : AirFn) (cid : BlockId) (b : AirBlk)
    (as : List Int64) (e0 e' : AirEnv) (st : AirState) (o : Obs) (f : Nat)
    (hfb : findBlk? fn cid = some b) (hbe : envBindList e0 b.params as = some e')
    (ho : cutOracle mod fn cid as st f = .done o) :
    ∃ f', evalAirInsts mod fn b.insts b.term e' st f' = .done o := by
  simp only [cutOracle] at ho
  split at ho
  . rename_i hex; simp only [EvalRes.done.injEq] at ho; subst ho; exact Classical.choose_spec hex b e0 e' hfb hbe
  · cases ho

private theorem checkModFns_eval_eq (srcMod optMod : AirMod) (wit : Stage1Witness)
    (hMod : checkModFnsRefines srcMod optMod wit srcMod.funcs optMod.funcs = true) :
    ∀ (fnName : String) (args : List Int64) (st : AirState) (o : Obs),
      (∃ f1, evalAirFn srcMod fnName args st f1 = .done o) ↔
      (∃ f2, evalAirFn optMod fnName args st f2 = .done o) := by
  have hCp : forall fH fL cH cL bH bL, checkFnRefines srcMod optMod wit fH fL = true ->
      Membership.mem (resolveFnS1Wit wit fH fL).1 (cH, cL) ->
      findBlk? fH cH = some bH -> findBlk? fL cL = some bL ->
      varsDistinct bH.params = true /\ varsDistinct bL.params = true /\
          (let (cps, inl, dep) := resolveFnS1Wit wit fH fL
           match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap bH.params) [] 0 bH.insts bH.term,
                 symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term with
           | some tH, some tL => tH = renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL | _, _ => False) := by
    intro fH fL cH cL bH bL hfn hmem hbH hbL
    simp only [checkFnRefines_eq, Bool.and_eq_true] at hfn
    cases hfn; rename_i _ hblks
    generalize resolveFnS1Wit wit fH fL = rw at hmem hblks |-; cases rw; rename_i cps p; cases p; rename_i inl dep
    cases hfHb : fH.blks <;> cases hfLb : fL.blks <;> simp only [hfHb, hfLb] at hblks
    all_goals try contradiction
    cases ht1 : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 _ _ with
    | none => rw [ht1] at hblks; cases hblks | some _ =>
        cases ht2 : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 _ _ with
        | none => rw [ht1, ht2] at hblks; cases hblks | some _ =>
            rw [ht1, ht2] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks
            have hc := hblks.2 (cH, cL) hmem; simp only [checkCutPairRefines, hbH, hbL, Bool.and_eq_true] at hc
            refine .intro hc.1.1.2 (.intro hc.1.2 ?_); dsimp only
            cases h1' : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap bH.params) [] 0 bH.insts
                bH.term with
            | none => rw [h1'] at hc; cases hc.2 | some t1 =>
                cases h2' : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap bL.params) [] 0 bL.insts
                    bL.term with
                | none => rw [h1', h2'] at hc; cases hc.2 | some t2 => rw [h1', h2'] at hc; exact symTreeEq_eq _ _ hc.2
  -- Generic one-step helper parameterized by `(A, B)` pairs!
  have hFwdAll : ∀ f1,
      (∀ fnName args st o, evalAirFn srcMod fnName args st f1 = .done o →
        ∃ f2, evalAirFn optMod fnName args st f2 = .done o) ∧
      (∀ fH fL cH cL bH bL e0H eH args st o,
        checkFnRefines srcMod optMod wit fH fL = true →
        (cH, cL) ∈ (resolveFnS1Wit wit fH fL).1 →
        findBlk? fH cH = some bH → findBlk? fL cL = some bL →
        envBindList e0H bH.params args = some eH →
        evalAirInsts srcMod fH bH.insts bH.term eH st f1 = .done o →
        ∀ e0L eL, envBindList e0L bL.params args = some eL →
        ∃ f2, evalAirInsts optMod fL bL.insts bL.term eL st f2 = .done o) := by
    intro f1
    refine Nat.strongRecOn f1 ?_
    intro f1 ih
    have hRunBlk : ∀ (fH fL : AirFn) (bH bL : AirBlk) (psH psL : List VarId) (e0H eH e0L eL : AirEnv) (args : List Int64) (st : AirState) (o : Obs),
        checkFnRefines srcMod optMod wit fH fL = true →
        varsDistinct psH = true → varsDistinct psL = true →
        envBindList e0H psH args = some eH → envBindList e0L psL args = some eL →
        (let (cps, inl, dep) := resolveFnS1Wit wit fH fL
         match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap psH) [] 0 bH.insts bH.term,
               symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
         | some tH, some tL => tH = renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL | _, _ => False) ->
        evalAirInsts srcMod fH bH.insts bH.term eH st f1 = .done o →
        ∃ f2, evalAirInsts optMod fL bL.insts bL.term eL st f2 = .done o := by
      intro fH fL bH bL psH psL e0H eH e0L eL args st o hfn hdistH hdistL hbindH hbindL hEqT h1
      have hfn0 := hfn
      simp only [checkFnRefines_eq, Bool.and_eq_true] at hfn
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hbij⟩, _⟩, _⟩, hblks⟩ := hfn
      generalize hrw : resolveFnS1Wit wit fH fL = rw at hbij hblks hEqT
      rcases rw with ⟨cps, inl, dep⟩
      cases hfHb : fH.blks <;> cases hfLb : fL.blks <;> simp only [hfHb, hfLb] at hblks
      all_goals try contradiction
      cases hsh0 : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 _ _ with
      | none => rw [hsh0] at hblks; cases hblks | some _ =>
          cases hsl0 : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 _ _ with
          | none => rw [hsh0, hsl0] at hblks; cases hblks | some _ =>
              rw [hsh0, hsl0] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks; dsimp only at hEqT
              cases htH : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap psH) [] 0 bH.insts bH.term with
              | none => rw [htH] at hEqT; exact False.elim hEqT | some tH =>
                  cases htL : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
                  | none => rw [htH, htL] at hEqT; exact False.elim hEqT | some tL =>
                      rw [htH, htL] at hEqT; dsimp only at hEqT; let revMap := cps.map (fun p => (p.2, p.1))
                      let onCutH : BlockId → List Int64 → AirState → Nat → EvalRes := fun cid as st' f' =>
                        match cps.find? (fun p => p.1 == cid) with
                        | some (_, cL') => cutOracle optMod fL cL' as st' f' | none => .timeout
                      let onCutL : BlockId → List Int64 → AirState → Nat → EvalRes := fun cid as st' f' =>
                        if (cps.map Prod.snd).contains cid then cutOracle optMod fL cid as st' f' else onCutH cid as st' f'
                      have honHMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutH c as st' fa = .done o' → onCutH c as st' fb = .done o' :=
                        fun _ _ _ _ _ _ _ h => h
                      have honLMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutL c as st' fa = .done o' → onCutL c as st' fb = .done o' :=
                        fun _ _ _ _ _ _ _ h => h
                      obtain ⟨hSndH, _⟩ := symExecAirTree_sound srcMod dep fH (cps.map Prod.fst) inl
                        (initSymMap psH) [] 0 bH.insts bH.term tH (fun i => args[i]?) (fun _ => none) eH st
                        (initSymMap_agrees_any e0H psH args eH hdistH hbindH) (initSymMap_fresh psH)
                        (fun _ hm => by cases hm) (fun _ hm => by cases hm) htH
                      obtain ⟨hFH, _⟩ := hSndH (evalAirFn optMod) onCutH (evalAirFn_mono optMod) honHMono
                      have hCutFwd : ∀ c b as e1 e1' st' o' f', (cps.map Prod.fst).contains c = true → findBlk? fH c = some b →
                          envBindList e1 b.params as = some e1' → f' < f1 →
                          evalAirInsts srcMod fH b.insts b.term e1' st' f' = .done o' → ∃ f2, onCutH c as st' f2 = .done o' := by
                        intro c b as e1 e1' st' o' f' hcm hfb hbe hlt hev
                        obtain ⟨cL', hcm', hfindC⟩ := pairsBijective_lookup_fst hbij hcm
                        have hcp' := hblks.2 (c, cL') hcm'
                        simp only [checkCutPairRefines, hfb] at hcp'
                        cases hfbL : findBlk? fL cL' with | none => simp [hfbL] at hcp' | some bL' =>
                            simp only [hfbL, Bool.and_eq_true, beq_iff_eq] at hcp'
                            have hlenB : bL'.params.length = as.length := by
                              rw [← hcp'.1.1.1]; have his := envBindList_isSome_iff e1 b.params as
                              rw [hbe] at his; exact beq_iff_eq.mp his.symm
                            cases hbeL0 : envBindList emptyEnv bL'.params as with
                            | none =>
                                have his := envBindList_isSome_iff emptyEnv bL'.params as
                                rw [hbeL0, hlenB] at his; simp at his
                            | some eL0 =>
                                have hall : ∀ b0 e2 e2', findBlk? fL cL' = some b0 → envBindList e2 b0.params as = some e2' →
                                    ∃ f2, evalAirInsts optMod fL b0.insts b0.term e2' st' f2 = .done o' := by
                                  intro b0 e2 e2' hfb0 hbe0
                                  rw [hfbL] at hfb0; cases hfb0
                                  exact (ih f' hlt).2 fH fL c cL' b bL' e1 e1' as st' o' hfn0 (by rw [hrw]; exact hcm') hfb hfbL hbe hev e2 e2' hbe0
                                exact ⟨0, by simp only [onCutH, hfindC]; exact cutOracle_of_all optMod fL cL' bL' as emptyEnv eL0 st' o' hfbL hbeL0 hall⟩
                      obtain ⟨ft, hft⟩ := hFH o f1 (fun nm as st' o' f' hlt => (ih f' hlt).1 nm as st' o') hCutFwd h1
                      rw [hEqT] at hft; have hCutRen : forall cid as st' f',
                          onCutH (match revMap.find? (fun p => p.1 == cid) with | some (_, c') => c' | none => cid) as st' f' =
                          onCutL cid as st' f' := by
                        intro cid as st' f'
                        cases hms : (cps.map Prod.snd).contains cid with
                        | false =>
                            have hnone : revMap.find? (fun p => p.1 == cid) = none := by
                              cases hf : revMap.find? (fun p => p.1 == cid) with | none => rfl | some p =>
                                  have hm0 := List.mem_of_find?_eq_some hf
                                  have hpe : p.1 = cid := beq_iff_eq.mp (List.find?_some (p := fun (q : BlockId × BlockId) => q.1 == cid) hf)
                                  simp only [revMap, List.mem_map] at hm0
                                  obtain ⟨q, hqm, hqp⟩ := hm0
                                  have hq2 : q.2 = cid := by cases hqp; exact hpe
                                  have hcon : (cps.map Prod.snd).contains cid = true := by
                                    rw [List.contains_iff_exists_mem_beq]; exact ⟨q.2, List.mem_map_of_mem hqm, by simp [hq2]⟩
                                  rw [hms] at hcon; contradiction
                            simp only [onCutL, hms, Bool.false_eq_true, ite_false, hnone]
                        | true =>
                            obtain ⟨cH', hcm', hfindR⟩ := pairsBijective_lookup_snd hbij hms
                            have hfindC := pairsBijective_find_fst hbij hcm'
                            simp only [onCutL, hms, ite_true, revMap] at hfindR ⊢
                            rw [hfindR]; simp only [onCutH, hfindC]
                      rw [evalSymTree_rename_eq (evalAirFn optMod) onCutH onCutL revMap hCutRen tL] at hft
                      obtain ⟨hSndL, _⟩ := symExecAirTree_sound optMod dep fL (cps.map Prod.snd) []
                        (initSymMap psL) [] 0 bL.insts bL.term tL (fun i => args[i]?) (fun _ => none) eL st
                        (initSymMap_agrees_any e0L psL args eL hdistL hbindL) (initSymMap_fresh psL)
                        (fun _ hm => by cases hm) (fun _ hm => by cases hm) htL
                      obtain ⟨_, hBL⟩ := hSndL (evalAirFn optMod) onCutL (evalAirFn_mono optMod) honLMono
                      exact hBL o ft (fun nm as st' o' f' _ h => ⟨f', h⟩)
                        (fun c b as e1 e1' st' o' f' hcm hfb hbe _ hc => by
                          simp only [onCutL, hcm, ite_true] at hc
                          exact cutOracle_elim optMod fL c b as e1 e1' st' o' f' hfb hbe hc) hft
    refine ⟨?_, ?_⟩
    . intro fnName args st o h1; simp only [evalAirFn] at h1; cases hfH : findFn? srcMod fnName with
      | none =>
          simp only [hfH] at h1; cases hfL : findFn? optMod fnName with
          | none => exact (.intro 0 (by simp only [evalAirFn, hfL]; exact h1)) | some fL =>
              obtain ⟨fH, hfH', _⟩ := (checkModFns_find_pair srcMod optMod wit srcMod.funcs optMod.funcs fnName hMod).2 fL hfL
              change findFn? srcMod fnName = some fH at hfH'; rw [hfH] at hfH'; cases hfH'
      | some fH =>
          obtain ⟨fL, hfL0, hfn⟩ := (checkModFns_find_pair srcMod optMod wit srcMod.funcs optMod.funcs fnName hMod).1 fH hfH
          have hfL : findFn? optMod fnName = some fL := hfL0; have hfn0 := hfn
          simp only [checkFnRefines_eq, Bool.and_eq_true, beq_iff_eq] at hfn
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hplen⟩, hdistH⟩, hdistL⟩, _⟩, _⟩, _⟩, hblks⟩ := hfn
          cases hfHb : fH.blks with | nil => simp [hfHb] at hblks | cons bH0 _ =>
              cases hfLb : fL.blks with | nil => simp [hfHb, hfLb] at hblks | cons bL0 _ =>
                  simp only [hfH, hfHb] at h1; cases hbindH : envBindList emptyEnv fH.params args with
                  | none =>
                      simp only [hbindH] at h1
                      have hne : fL.params.length ≠ args.length := by
                        rw [← hplen]; have his := envBindList_isSome_iff emptyEnv fH.params args
                        rw [hbindH] at his; simp at his; exact his
                      have hbindL : envBindList emptyEnv fL.params args = none := by
                        cases hb : envBindList emptyEnv fL.params args with
                        | none => rfl
                        | some _ => have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hb] at his; exact absurd (beq_iff_eq.mp his.symm) hne
                      exact ⟨0, by simp only [evalAirFn, hfL, hfLb, hbindL]; exact h1⟩
                  | some eH0 =>
                      simp only [hbindH] at h1; have hlen : fL.params.length = args.length := by
                        rw [← hplen]; have his := envBindList_isSome_iff emptyEnv fH.params args
                        rw [hbindH] at his; exact beq_iff_eq.mp his.symm
                      cases hbindL : envBindList emptyEnv fL.params args with
                      | none =>
                          have his := envBindList_isSome_iff emptyEnv fL.params args
                          rw [hbindL, hlen] at his; simp at his
                      | some eL0 =>
                          have hEqT : (let (cps, inl, dep) := resolveFnS1Wit wit fH fL
                              match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term,
                                    symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                              | some tH, some tL => tH = renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL
                              | _, _ => False) := by
                            simp only [hfHb, hfLb] at hblks
                            generalize resolveFnS1Wit wit fH fL = rw at hblks ⊢; rcases rw with ⟨cps, inl, dep⟩; dsimp only at hblks ⊢
                            cases ht1 : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term with
                            | none => simp [ht1] at hblks | some t1 =>
                                cases ht2 : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                                | none => simp [ht1, ht2] at hblks
                                | some t2 => simp only [ht1, ht2, Bool.and_eq_true] at hblks; exact symTreeEq_eq _ _ hblks.1
                          obtain ⟨f2, hf2⟩ := hRunBlk fH fL bH0 bL0 fH.params fL.params emptyEnv eH0 emptyEnv eL0 args st o hfn0 hdistH hdistL hbindH hbindL hEqT h1
                          exact ⟨f2, by simp only [evalAirFn, hfL, hfLb, hbindL]; exact hf2⟩
    . intro fH fL cH cL bH bL e0H eH args st o hfn hmem hbH hbL hbindH h1 e0L eL hbindL; have hfn0 := hfn
      have hcp := hCp fH fL cH cL bH bL hfn hmem hbH hbL
      exact hRunBlk fH fL bH bL bH.params bL.params e0H eH e0L eL args st o hfn0 hcp.1 hcp.2.1 hbindH hbindL hcp.2.2 h1
  -- Prove backward simulation (`optMod -> srcMod`) by strong induction on `f2` (exact mirror!):
  have hBwdAll : ∀ f2,
      (∀ fnName args st o, evalAirFn optMod fnName args st f2 = .done o →
        ∃ f1, evalAirFn srcMod fnName args st f1 = .done o) ∧
      (∀ fH fL cH cL bH bL e0L eL args st o,
        checkFnRefines srcMod optMod wit fH fL = true →
        (cH, cL) ∈ (resolveFnS1Wit wit fH fL).1 →
        findBlk? fH cH = some bH → findBlk? fL cL = some bL →
        envBindList e0L bL.params args = some eL →
        evalAirInsts optMod fL bL.insts bL.term eL st f2 = .done o →
        ∀ e0H eH, envBindList e0H bH.params args = some eH →
        ∃ f1, evalAirInsts srcMod fH bH.insts bH.term eH st f1 = .done o) := by
    intro f2
    refine Nat.strongRecOn f2 ?_
    intro f2 ih
    have hRunBlkB : ∀ (fH fL : AirFn) (bH bL : AirBlk) (psH psL : List VarId) (e0H eH e0L eL : AirEnv) (args : List Int64) (st : AirState) (o : Obs),
        checkFnRefines srcMod optMod wit fH fL = true →
        varsDistinct psH = true → varsDistinct psL = true →
        envBindList e0H psH args = some eH → envBindList e0L psL args = some eL →
        (let (cps, inl, dep) := resolveFnS1Wit wit fH fL
         match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap psH) [] 0 bH.insts bH.term,
               symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
         | some tH, some tL => tH = renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL | _, _ => False) ->
        evalAirInsts optMod fL bL.insts bL.term eL st f2 = .done o →
        ∃ f1, evalAirInsts srcMod fH bH.insts bH.term eH st f1 = .done o := by
      intro fH fL bH bL psH psL e0H eH e0L eL args st o hfn hdistH hdistL hbindH hbindL hEqT h2
      have hfn0 := hfn
      simp only [checkFnRefines_eq, Bool.and_eq_true] at hfn
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hbij⟩, _⟩, _⟩, hblks⟩ := hfn
      generalize hrw : resolveFnS1Wit wit fH fL = rw at hbij hblks hEqT
      rcases rw with ⟨cps, inl, dep⟩
      cases hfHb : fH.blks <;> cases hfLb : fL.blks <;> simp only [hfHb, hfLb] at hblks
      all_goals try contradiction
      cases hsh0 : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 _ _ with
      | none => rw [hsh0] at hblks; cases hblks | some _ =>
          cases hsl0 : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 _ _ with
          | none => rw [hsh0, hsl0] at hblks; cases hblks | some _ =>
              rw [hsh0, hsl0] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks; dsimp only at hEqT
              cases htH : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap psH) [] 0 bH.insts bH.term with
              | none => rw [htH] at hEqT; exact False.elim hEqT | some tH =>
                  cases htL : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
                  | none => rw [htH, htL] at hEqT; exact False.elim hEqT | some tL =>
                      rw [htH, htL] at hEqT; dsimp only at hEqT; let revMap := cps.map (fun p => (p.2, p.1))
                      let onCutH : BlockId → List Int64 → AirState → Nat → EvalRes := cutOracle srcMod fH
                      let onCutL : BlockId → List Int64 → AirState → Nat → EvalRes := fun cid as st' f' =>
                        match revMap.find? (fun p => p.1 == cid) with
                        | some (_, cH') => cutOracle srcMod fH cH' as st' f' | none => cutOracle srcMod fH cid as st' f'
                      have honHMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutH c as st' fa = .done o' → onCutH c as st' fb = .done o' :=
                        fun _ _ _ _ _ _ _ h => h
                      have honLMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutL c as st' fa = .done o' → onCutL c as st' fb = .done o' :=
                        fun _ _ _ _ _ _ _ h => h
                      obtain ⟨hSndL, _⟩ := symExecAirTree_sound optMod dep fL (cps.map Prod.snd) []
                        (initSymMap psL) [] 0 bL.insts bL.term tL (fun i => args[i]?) (fun _ => none) eL st
                        (initSymMap_agrees_any e0L psL args eL hdistL hbindL) (initSymMap_fresh psL)
                        (fun _ hm => by cases hm) (fun _ hm => by cases hm) htL
                      obtain ⟨hFL, _⟩ := hSndL (evalAirFn srcMod) onCutL (evalAirFn_mono srcMod) honLMono
                      have hCutBwd : ∀ c b as e1 e1' st' o' f', (cps.map Prod.snd).contains c = true → findBlk? fL c = some b →
                          envBindList e1 b.params as = some e1' → f' < f2 →
                          evalAirInsts optMod fL b.insts b.term e1' st' f' = .done o' → ∃ f1, onCutL c as st' f1 = .done o' := by
                        intro c b as e1 e1' st' o' f' hcm hfb hbe hlt hev
                        obtain ⟨cH', hcm', hfindR⟩ := pairsBijective_lookup_snd hbij hcm
                        have hcp' := hblks.2 (cH', c) hcm'
                        simp only [checkCutPairRefines, hfb] at hcp'
                        cases hfbH : findBlk? fH cH' with | none => simp [hfbH] at hcp' | some bH' =>
                            simp only [hfbH, Bool.and_eq_true, beq_iff_eq] at hcp'
                            have hlenB : bH'.params.length = as.length := by
                              rw [hcp'.1.1.1]; have his := envBindList_isSome_iff e1 b.params as
                              rw [hbe] at his; exact beq_iff_eq.mp his.symm
                            cases hbeH0 : envBindList emptyEnv bH'.params as with
                            | none =>
                                have his := envBindList_isSome_iff emptyEnv bH'.params as
                                rw [hbeH0, hlenB] at his; simp at his
                            | some eH0 =>
                                have hall : ∀ b0 e2 e2', findBlk? fH cH' = some b0 → envBindList e2 b0.params as = some e2' →
                                    ∃ f1, evalAirInsts srcMod fH b0.insts b0.term e2' st' f1 = .done o' := by
                                  intro b0 e2 e2' hfb0 hbe0
                                  rw [hfbH] at hfb0; cases hfb0
                                  exact (ih f' hlt).2 fH fL cH' c bH' b e1 e1' as st' o' hfn0 (by rw [hrw]; exact hcm') hfbH hfb hbe hev e2 e2' hbe0
                                exact ⟨0, by simp only [onCutL, revMap] at hfindR ⊢; rw [hfindR]; exact cutOracle_of_all srcMod fH cH' bH' as emptyEnv eH0 st' o' hfbH hbeH0 hall⟩
                      obtain ⟨ft, hft⟩ := hFL o f2 (fun nm as st' o' f' hlt => (ih f' hlt).1 nm as st' o') hCutBwd h2
                      have hCutRen : ∀ cid as st' f',
                          onCutH (match revMap.find? (fun p => p.1 == cid) with | some (_, c') => c' | none => cid) as st' f' =
                          onCutL cid as st' f' := by
                        intro cid as st' f'; simp only [onCutL, onCutH]; cases revMap.find? (fun p => p.1 == cid) <;> rfl
                      rw [← evalSymTree_rename_eq (evalAirFn srcMod) onCutH onCutL revMap hCutRen tL, ← hEqT] at hft
                      obtain ⟨hSndH, _⟩ := symExecAirTree_sound srcMod dep fH (cps.map Prod.fst) inl
                        (initSymMap psH) [] 0 bH.insts bH.term tH (fun i => args[i]?) (fun _ => none) eH st
                        (initSymMap_agrees_any e0H psH args eH hdistH hbindH) (initSymMap_fresh psH)
                        (fun _ hm => by cases hm) (fun _ hm => by cases hm) htH
                      obtain ⟨_, hBH⟩ := hSndH (evalAirFn srcMod) onCutH (evalAirFn_mono srcMod) honHMono
                      exact hBH o ft (fun nm as st' o' f' _ h => ⟨f', h⟩)
                        (fun c b as e1 e1' st' o' f' _ hfb hbe _ hc => cutOracle_elim srcMod fH c b as e1 e1' st' o' f' hfb hbe hc) hft
    refine ⟨?_, ?_⟩
    . intro fnName args st o h2; simp only [evalAirFn] at h2; cases hfL : findFn? optMod fnName with
      | none =>
          simp only [hfL] at h2; cases hfH : findFn? srcMod fnName with
          | none => exact (.intro 0 (by simp only [evalAirFn, hfH]; exact h2)) | some fH =>
              obtain ⟨fL, hfL', _⟩ := (checkModFns_find_pair srcMod optMod wit srcMod.funcs optMod.funcs fnName hMod).1 fH hfH
              change findFn? optMod fnName = some fL at hfL'; rw [hfL] at hfL'; cases hfL'
      | some fL =>
          obtain ⟨fH, hfH0, hfn⟩ := (checkModFns_find_pair srcMod optMod wit srcMod.funcs optMod.funcs fnName hMod).2 fL hfL
          have hfH : findFn? srcMod fnName = some fH := hfH0; have hfn0 := hfn
          simp only [checkFnRefines_eq, Bool.and_eq_true, beq_iff_eq] at hfn
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hplen⟩, hdistH⟩, hdistL⟩, _⟩, _⟩, _⟩, hblks⟩ := hfn
          cases hfHb : fH.blks with | nil => simp [hfHb] at hblks | cons bH0 _ =>
              cases hfLb : fL.blks with | nil => simp [hfHb, hfLb] at hblks | cons bL0 _ =>
                  simp only [hfL, hfLb] at h2; cases hbindL : envBindList emptyEnv fL.params args with
                  | none =>
                      simp only [hbindL] at h2
                      have hne : fH.params.length ≠ args.length := by
                        rw [hplen]; have his := envBindList_isSome_iff emptyEnv fL.params args
                        rw [hbindL] at his; simp at his; exact his
                      have hbindH : envBindList emptyEnv fH.params args = none := by
                        cases hb : envBindList emptyEnv fH.params args with
                        | none => rfl
                        | some _ => have his := envBindList_isSome_iff emptyEnv fH.params args; rw [hb] at his; exact absurd (beq_iff_eq.mp his.symm) hne
                      exact ⟨0, by simp only [evalAirFn, hfH, hfHb, hbindH]; exact h2⟩
                  | some eL0 =>
                      simp only [hbindL] at h2; have hlen : fH.params.length = args.length := by
                        rw [hplen]; have his := envBindList_isSome_iff emptyEnv fL.params args
                        rw [hbindL] at his; exact beq_iff_eq.mp his.symm
                      cases hbindH : envBindList emptyEnv fH.params args with
                      | none =>
                          have his := envBindList_isSome_iff emptyEnv fH.params args
                          rw [hbindH, hlen] at his; simp at his
                      | some eH0 =>
                          have hEqT : (let (cps, inl, dep) := resolveFnS1Wit wit fH fL
                              match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term,
                                    symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                              | some tH, some tL => tH = renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL
                              | _, _ => False) := by
                            simp only [hfHb, hfLb] at hblks
                            generalize resolveFnS1Wit wit fH fL = rw at hblks ⊢; rcases rw with ⟨cps, inl, dep⟩; dsimp only at hblks ⊢
                            cases ht1 : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term with
                            | none => simp [ht1] at hblks | some t1 =>
                                cases ht2 : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                                | none => simp [ht1, ht2] at hblks
                                | some t2 => simp only [ht1, ht2, Bool.and_eq_true] at hblks; exact symTreeEq_eq _ _ hblks.1
                          obtain ⟨f1, hf1⟩ := hRunBlkB fH fL bH0 bL0 fH.params fL.params emptyEnv eH0 emptyEnv eL0 args st o hfn0 hdistH hdistL hbindH hbindL hEqT h2
                          exact ⟨f1, by simp only [evalAirFn, hfH, hfHb, hbindH]; exact hf1⟩
    . intro fH fL cH cL bH bL e0L eL args st o hfn hmem hbH hbL hbindL h2 e0H eH hbindH; have hfn0 := hfn
      have hcp := hCp fH fL cH cL bH bL hfn hmem hbH hbL
      exact hRunBlkB fH fL bH bL bH.params bL.params e0H eH e0L eL args st o hfn0 hcp.1 hcp.2.1 hbindH hbindL hcp.2.2 h2
  intro fnName args st o
  exact ⟨fun ⟨f1, h1⟩ => (hFwdAll f1).1 fnName args st o h1,
         fun ⟨f2, h2⟩ => (hBwdAll f2).1 fnName args st o h2⟩

private theorem slots_def_of_len (args : List Int64) (n : Nat) (hlen : args.length = n) :
    ∀ i, i < n → (args[i]?).isSome = true := by
  intro i hi
  have : i < args.length := hlen.symm ▸ hi
  simp [this]

private theorem low3Facts_of_low3Args (fixPs : List Nat) (args : List Int64) (h : Low3Args fixPs args) :
    Low3FactsHold (fun i => args[i]?) (fun _ => none) (fixPs.map SymExpr.slot) ∧
    (∀ e, e ∈ fixPs.map SymExpr.slot → FreshEffs 0 e) := by
  constructor
  . intro e he; rw [List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    obtain ⟨v, hv, h0⟩ := h i hi
    exact ⟨v, by simp [evalSym, hv], h0⟩
  . intro e he; rw [List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he; trivial

private def SymTreeCallsIn (P : String -> Prop) : SymTree -> Prop
  | .ret _ => True
  | .trap _ => True
  | .jmp _ _ => True
  | .tailcall c _ => P c
  | .eff e next => (match e with | .call c _ => P c | _ => True) /\ SymTreeCallsIn P next
  | .branch _ t f => SymTreeCallsIn P t /\ SymTreeCallsIn P f
  | .letJoin l c => SymTreeCallsIn P l /\ SymTreeCallsIn P c

private theorem symTreeCallsIn_normIte {P : String -> Prop} (c : SymExpr) {t f : SymTree}
    (ht : SymTreeCallsIn P t) (hf : SymTreeCallsIn P f) :
    SymTreeCallsIn P (normIte c t f) := by
  unfold normIte
  split
  . split <;> assumption
  all_goals first
    | (split <;> first | exact (.intro hf ht) | exact (.intro ht hf))
    | exact (.intro hf ht)
    | exact (.intro ht hf)

private theorem symExecAirRoArm_calls_in {P : String -> Prop} (m : NatMap SymExpr) (facts : List SymExpr)
    (nextEff : Nat) (retVar : VarId) (insts : List AirInst) (arm : SymTree)
    (h : symExecAirRoArm m facts nextEff retVar insts = some arm) :
    SymTreeCallsIn P arm := by
  induction insts generalizing m nextEff arm with
  | nil =>
      dsimp only [symExecAirRoArm] at h; cases hf : m.find? retVar with
      | none => rw [hf] at h; cases h | some _ => rw [hf] at h; cases h; trivial
  | cons ins rest ih =>
      dsimp only [symExecAirRoArm] at h; cases hop : ins.op <;> rw [hop] at h <;> dsimp only at h; all_goals try cases h
      . exact ih _ _ _ h
      . exact ih _ _ _ h
      . cases hf : m.find? _ <;> rw [hf] at h
        . cases h
        . exact ih _ _ _ h
      . cases hf1 : m.find? _ <;> rw [hf1] at h
        . cases h
        . cases hf2 : m.find? _ <;> rw [hf2] at h
          . cases h
          . exact ih _ _ _ h
      . cases hf : m.find? _ <;> rw [hf] at h
        . cases h
        . exact ih _ _ _ h
      . cases hf1 : m.find? _ <;> rw [hf1] at h
        . cases h
        . cases hf2 : m.find? _ <;> rw [hf2] at h
          . cases h
          . cases hf3 : m.find? _ <;> rw [hf3] at h
            . cases h
            . exact ih _ _ _ h
      . cases hf : m.find? _ <;> rw [hf] at h
        . cases h
        . dsimp only at h; cases hr : symExecAirRoArm _ _ _ _ _ <;> rw [hr] at h
          . cases h
          . cases h; exact (.intro trivial (ih _ _ _ hr))
      . cases hf1 : m.find? _ <;> rw [hf1] at h
        . cases h
        . cases hf2 : m.find? _ <;> rw [hf2] at h
          . cases h
          . dsimp only at h; cases hr : symExecAirRoArm _ _ _ _ _ <;> rw [hr] at h
            . cases h
            . cases h; exact (.intro trivial (ih _ _ _ hr))
      . cases hf1 : m.find? _ <;> rw [hf1] at h
        . cases h
        . cases hf2 : m.find? _ <;> rw [hf2] at h
          . cases h
          . dsimp only at h; split at h
            . split at h
              . cases hr : symExecAirRoArm _ _ _ _ _ <;> rw [hr] at h
                . cases h
                . cases h; exact (.intro trivial (ih _ _ _ hr))
              . cases h
            . cases h
      . exact ih _ _ _ h

private theorem findAirRoJoin_calls_in {P : String -> Prop} {fn : AirFn}
    {cuts : List BlockId} {m : NatMap SymExpr} {facts : List SymExpr} {nextEff : Nat}
    {ec : SymExpr} {tb fb : BlockId} {bt bf jBlk : AirBlk} {tArgs fArgs : List VarId}
    {jp : VarId} {armT armF : SymTree}
    (hbt : Membership.mem fn.blks bt) (hbf : Membership.mem fn.blks bf)
    (h : findAirRoJoin (buildAirBlkMap fn.blks) cuts m facts nextEff ec tb fb bt bf tArgs fArgs =
      some (jBlk, jp, armT, armF)) :
    SymTreeCallsIn P armT /\ SymTreeCallsIn P armF /\ Membership.mem fn.blks jBlk := by
  unfold findAirRoJoin at h
  split at h
  . cases h
  . split at h
    . split at h
      . rename_i j1 rt j2 rf; split at h
        . split at h
          . rename_i jb hj; split at h
            . rename_i p; split at h
              . rename_i a1 a2 ha1 ha2; cases h; rw [buildAirBlkMap_find?] at hj
                exact .intro (symExecAirRoArm_calls_in _ _ _ _ _ _ ha1)
                  (.intro (symExecAirRoArm_calls_in _ _ _ _ _ _ ha2)
                  (List.mem_of_find?_eq_some hj))
              . cases h
            . cases h
          . cases h
        . cases h
      · cases h
    . split at h
      . split at h
        . rename_i j1 rt rf p; split at h
          . split at h
            . rename_i a1 ef ha1 _; cases h
              exact (.intro (symExecAirRoArm_calls_in _ _ _ _ _ _ ha1) (.intro trivial hbf))
            . cases h
          . cases h
        . cases h
      . split at h
        . split at h
          . rename_i rt p j2 rf; split at h
            . split at h
              . rename_i et a2 _ ha2; cases h
                exact (.intro trivial (.intro (symExecAirRoArm_calls_in _ _ _ _ _ _ ha2) hbt))
              . cases h
            . cases h
          . cases h
        . cases h

/-! ### Call-Closed Subset Stage 1 Checker (`checkStage1ModSubset`) for Dead-Function Shaking -/

/-- Check that every direct `call` instruction callee in `optMod` that exists in `srcMod` also survives in `optMod`. -/
def checkAirInstCallsInOpt (fnMapH fnMapL : TvStrMap AirFn) (ins : AirInst) : Bool :=
  match ins.op with
  | .call c _ => if (fnMapH.find? c).isSome then (fnMapL.find? c).isSome else true
  | _ => true

/-- Check that every `tailcall` terminator callee in `optMod` that exists in `srcMod` also survives in `optMod`. -/
def checkAirTermCallsInOpt (fnMapH fnMapL : TvStrMap AirFn) (t : AirTerm) : Bool :=
  match t with
  | .tailcall c _ => if (fnMapH.find? c).isSome then (fnMapL.find? c).isSome else true
  | _ => true

/-- Call-closure check for shaken `optMod`: every `call`/`tailcall` callee `c` inside `optMod.funcs`
    with `(findFn? srcMod c).isSome` also satisfies `(findFn? optMod c).isSome`. -/
def checkOptCallsInOpt (srcMod optMod : AirMod) : Bool :=
  let fnMapH := buildAirFnMap srcMod.funcs
  let fnMapL := buildAirFnMap optMod.funcs
  optMod.funcs.all (fun fL =>
    fL.blks.all (fun b =>
      b.insts.all (checkAirInstCallsInOpt fnMapH fnMapL) &&
      checkAirTermCallsInOpt fnMapH fnMapL b.term))

def checkStage1SubsetFast (srcMod optMod : AirMod) (fnMapH fnMapL : TvStrMap AirFn)
    (witMap : TvStrMap Stage1FnWitness) (ws : List Stage1FxWorker) : Bool :=
  let wMap := buildFxWorkerMap ws
  fnNamesDistinct (ws.map (·.workerName)) &&
  ws.all (fun w =>
    (fnMapH.find? w.workerName).isNone &&
    match fnMapH.find? w.ownerName, fnMapL.find? w.workerName with
    | some fH, some fL => checkFxWorkerRefinesFast srcMod optMod fnMapH fnMapL witMap wMap w fH fL
    | _, _ => false) &&
  optMod.funcs.all (fun fL =>
    match wMap.find? fL.name with
    | some _ => true
    | none =>
        match fnMapH.find? fL.name with
        | some fH => checkFnRefinesWFast srcMod optMod fnMapH fnMapL witMap wMap fH fL
        | none => false)

/-- Top-level Subset Stage 1 Translation Validation Checker (`AIR-H -> shaken AIR-L`), supporting
    dead-function shaking after `-O2` inlining (O(F log F) indexed!). -/
def checkStage1ModSubset (srcMod optMod : AirMod) (wit : Stage1Witness) : Bool :=
  let fnMapH := buildAirFnMap srcMod.funcs
  let fnMapL := buildAirFnMap optMod.funcs
  let witMap := TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))
  checkDirectOnlyMod srcMod &&
  checkDirectOnlyMod optMod &&
  fnNamesDistinct (srcMod.funcs.map (·.name)) &&
  fnNamesDistinct (optMod.funcs.map (·.name)) &&
  checkOptCallsInOpt srcMod optMod &&
  checkStage1SubsetFast srcMod optMod fnMapH fnMapL witMap wit.fxWorkers

private theorem symExecAirTree_noInline_calls_in {P : String → Prop} (mod : AirMod) (fn : AirFn)
    (hFn : ∀ b, b ∈ fn.blks →
      (∀ ins, ins ∈ b.insts → match ins.op with | .call c _ => P c | _ => True) ∧
      (match b.term with | .tailcall c _ => P c | _ => True)) :
    ∀ (depth : Nat) (cuts : List BlockId) (m : NatMap SymExpr) (facts : List SymExpr) (nextEff : Nat)
      (insts : List AirInst) (term : AirTerm) (tree : SymTree),
      (∀ ins, ins ∈ insts → match ins.op with | .call c _ => P c | _ => True) →
      (match term with | .tailcall c _ => P c | _ => True) →
      symExecAirTree mod fn cuts [] depth m facts nextEff insts term = some tree →
      SymTreeCallsIn P tree := by
  intro depth
  induction depth with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [symExecAirTree, symExecAirTreeFast] at h | succ depth ihD =>
      intro cuts m facts nextEff insts; induction insts generalizing m facts nextEff with
      | nil =>
          intro term tree _ hT h; unfold symExecAirTree symExecAirTreeFast symExecAirInstsAux at h; dsimp only at h
          cases term with
          | ret vs =>
              dsimp only at h; cases hv : symLookupList m vs <;> rw [hv] at h
              · cases h
              · cases h; trivial
          | trap k => dsimp only at h; cases h; trivial | tailcall callee args =>
              dsimp only at h; cases hv : symLookupList m args <;> rw [hv] at h
              · cases h
              . simp only [List.contains_nil, Bool.false_eq_true, ite_false, Option.some.injEq] at h; subst h; exact hT
          | jmp tgt args =>
              dsimp only at h; cases hv : symLookupList m args <;> rw [hv] at h
              · cases h
              · cases hb : (buildAirBlkMap fn.blks).find? tgt <;> rw [hb] at h
                · cases h
                . dsimp only at h; split at h
                  · split at h
                    · cases h; trivial
                    · cases h
                  · cases hs : symBindParams m _ _ <;> rw [hs] at h
                    · cases h
                    . rw [buildAirBlkMap_find?] at hb; have hbm := hFn _ (List.mem_of_find?_eq_some hb)
                      exact ihD cuts _ facts nextEff _ _ tree hbm.1 hbm.2 h
          | br cond tb fb tArgs fArgs =>
              dsimp only at h; cases hc : m.find? cond <;> rw [hc] at h
              · cases h
              · cases hbt : (buildAirBlkMap fn.blks).find? tb <;> rw [hbt] at h
                · cases h
                . rename_i bt; cases hbf : (buildAirBlkMap fn.blks).find? fb <;> rw [hbf] at h
                  · cases h
                  . rename_i bf; dsimp only at h
                    rw [buildAirBlkMap_find?] at hbt hbf; have hbtM := List.mem_of_find?_eq_some hbt
                    have hbfM := List.mem_of_find?_eq_some hbf; split at h
                    · cases h; trivial
                    · split at h
                      . rename_i jId jBlk mergedArgs hmr; split at h
                        · cases h; trivial
                        · cases hs : symBindParams m jBlk.params mergedArgs <;> rw [hs] at h
                          · cases h
                          · have hjMem : jBlk ∈ fn.blks := by
                              split at hmr
                              · split at hmr
                                · split at hmr
                                  · split at hmr
                                    . rename_i jb _ _ hjb _ _; split at hmr
                                      · cases hmr; rw [buildAirBlkMap_find?] at hjb; exact List.mem_of_find?_eq_some hjb
                                      · cases hmr
                                    · cases hmr
                                  · cases hmr
                                · cases hmr
                              · cases hmr
                            have hjm := hFn jBlk hjMem; exact ihD cuts _ facts nextEff _ _ tree hjm.1 hjm.2 h
                      · cases hro : findAirRoJoin (buildAirBlkMap fn.blks) cuts m facts nextEff _ tb fb bt bf tArgs fArgs with
                        | some res =>
                            rw [hro] at h; dsimp only at h
                            rcases res with ⟨jBlk, jp, armT, armF⟩
                            obtain ⟨haT, haF, hjMem⟩ := findAirRoJoin_calls_in hbtM hbfM hro
                            cases hrec : symExecAirTreeFast mod fn (buildAirFnMap mod.funcs) (buildAirBlkMap fn.blks) cuts [] depth _ facts (nextEff + 1) jBlk.insts jBlk.term with
                            | none => rw [hrec] at h; cases h | some ctree =>
                                rw [hrec] at h; cases h; have hjm := hFn jBlk hjMem
                                exact ⟨symTreeCallsIn_normIte _ haT haF, ihD cuts _ facts (nextEff + 1) _ _ ctree hjm.1 hjm.2 hrec⟩
                        | none =>
                            rw [hro] at h; dsimp only at h; split at h
                            · rename_i mT mF _ _
                              cases htR : (if cuts.contains tb && tArgs.isEmpty && bt.params.isEmpty then some (.jmp tb [])
                                  else symExecAirTreeFast mod fn (buildAirFnMap mod.funcs) (buildAirBlkMap fn.blks) cuts [] depth mT (addCondFacts _ true facts) nextEff bt.insts bt.term) with
                              | none => rw [htR] at h; cases h | some tt =>
                                  cases hfR : (if cuts.contains fb && fArgs.isEmpty && bf.params.isEmpty then some (.jmp fb [])
                                      else symExecAirTreeFast mod fn (buildAirFnMap mod.funcs) (buildAirBlkMap fn.blks) cuts [] depth mF (addCondFacts _ false facts) nextEff bf.insts bf.term) with
                                  | none => rw [htR, hfR] at h; cases h | some ft =>
                                      rw [htR, hfR] at h; cases h; have htt : SymTreeCallsIn P tt := by
                                        split at htR
                                        · cases htR; trivial
                                        · exact ihD cuts mT _ nextEff _ _ tt (hFn _ hbtM).1 (hFn _ hbtM).2 htR
                                      have hft : SymTreeCallsIn P ft := by
                                        split at hfR
                                        · cases hfR; trivial
                                        · exact ihD cuts mF _ nextEff _ _ ft (hFn _ hbfM).1 (hFn _ hbfM).2 hfR
                                      exact symTreeCallsIn_normIte _ htt hft
                            · cases h
      | cons ins rest ih =>
          intro term tree hI hT h; have hIns := hI ins (List.mem_cons_self ..)
          have hRest : ∀ x, x ∈ rest → match x.op with | .call c _ => P c | _ => True :=
            fun x hx => hI x (List.mem_cons_of_mem _ hx)
          unfold symExecAirTree symExecAirTreeFast symExecAirInstsAux at h; dsimp only at h
          cases hop : ins.op <;> rw [hop] at h hIns <;> dsimp only at h hIns
          · exact ih _ facts nextEff term tree hRest hT h
          · exact ih _ facts nextEff term tree hRest hT h
          · cases hf : m.find? _ <;> rw [hf] at h
            · cases h
            · exact ih _ facts nextEff term tree hRest hT h
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              · exact ih _ facts nextEff term tree hRest hT h
          · cases hf : m.find? _ <;> rw [hf] at h
            · cases h
            · exact ih _ facts nextEff term tree hRest hT h
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              · cases hf3 : m.find? _ <;> rw [hf3] at h
                · cases h
                · exact ih _ facts nextEff term tree hRest hT h
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                | none => rw [hr] at h; cases h
                | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                | none => rw [hr] at h; cases h
                | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              . dsimp only at h; split at h
                · exact ih _ facts nextEff term tree hRest hT h
                · cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                  | none => rw [hr] at h; cases h
                  | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · split at h
            · cases h
            · cases hf : m.find? _ <;> rw [hf] at h
              · cases h
              . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ _ nextEff rest term with
                | none => rw [hr] at h; cases h
                | some cont => rw [hr] at h; cases h; exact symTreeCallsIn_normIte _ (ih _ _ nextEff term cont hRest hT hr) trivial
          · split at h
            · cases h
            · cases hf : m.find? _ <;> rw [hf] at h
              · cases h
              . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                | none => rw [hr] at h; cases h | some cont =>
                    rw [hr] at h; cases h
                    exact symTreeCallsIn_normIte _ ⟨trivial, symTreeCallsIn_normIte _ (ih _ facts (nextEff + 1) term cont hRest hT hr) trivial⟩ trivial
          · split at h
            · cases h
            · cases hf : m.find? _ <;> rw [hf] at h
              · cases h
              · exact ih _ facts nextEff term tree hRest hT h
          · split at h
            · cases h
            · cases hf : m.find? _ <;> rw [hf] at h
              · cases h
              . dsimp only at h; split at h
                · exact ih _ facts nextEff term tree hRest hT h
                · cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                  | none => rw [hr] at h; cases h | some cont =>
                      rw [hr] at h; cases h
                      exact ⟨symTreeCallsIn_normIte _ ⟨trivial, trivial⟩ trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hf : m.find? _ <;> rw [hf] at h
            · cases h
            . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
              | none => rw [hr] at h; cases h
              | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                | none => rw [hr] at h; cases h
                | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                | none => rw [hr] at h; cases h
                | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hv : symLookupList m _ <;> rw [hv] at h
            · cases h
            . dsimp only at h; simp only [List.contains_nil, Bool.false_eq_true, ite_false] at h
              cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
              | none => rw [hr] at h; cases h
              | some cont => rw [hr] at h; cases h; exact ⟨hIns, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hv : symLookupList m _ <;> rw [hv] at h
            · cases h
            . dsimp only at h; split at h
              · split at h
                · split at h
                  · cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                    | none => rw [hr] at h; cases h
                    | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
                  · cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                    | none => rw [hr] at h; cases h
                    | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
                  · cases hr1 : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                    | none => rw [hr1] at h; cases h | some cL =>
                        cases hr2 : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                        | none => rw [hr1, hr2] at h; cases h | some cR =>
                            rw [hr1, hr2] at h; cases h; exact symTreeCallsIn_normIte _
                              ⟨trivial, ih _ facts (nextEff + 1) term cL hRest hT hr1⟩
                              ⟨trivial, ih _ facts (nextEff + 1) term cR hRest hT hr2⟩
                · split at h
                  · split at h
                    · exact ih _ facts nextEff term tree hRest hT h
                    · cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                      | none => rw [hr] at h; cases h
                      | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
                  · split at h
                    · cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                      | none => rw [hr] at h; cases h
                      | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
                    · cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                      | none => rw [hr] at h; cases h
                      | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
              · cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                | none => rw [hr] at h; cases h
                | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                | none => rw [hr] at h; cases h | some cont =>
                    rw [hr] at h; cases h; have hc := ih _ facts (nextEff + 1) term cont hRest hT hr
                    exact symTreeCallsIn_normIte _ ⟨trivial, hc⟩ (symTreeCallsIn_normIte _ ⟨trivial, hc⟩ trivial)
          · cases h
          · cases h
          · cases hf : m.find? _ <;> rw [hf] at h
            · cases h
            . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
              | none => rw [hr] at h; cases h
              | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hf : m.find? _ <;> rw [hf] at h
            · cases h
            . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
              | none => rw [hr] at h; cases h
              | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · cases hf1 : m.find? _ <;> rw [hf1] at h
            · cases h
            · cases hf2 : m.find? _ <;> rw [hf2] at h
              · cases h
              . dsimp only at h; cases hr : symExecAirInstsAux mod fn _ _ cuts [] _ _ facts (nextEff + 1) rest term with
                | none => rw [hr] at h; cases h
                | some cont => rw [hr] at h; cases h; exact ⟨trivial, ih _ facts (nextEff + 1) term cont hRest hT hr⟩
          · exact ih _ facts nextEff term tree hRest hT h

private theorem evalSymTree_normFxWorkerCalls_dir_calls
    {P : String → Prop}
    (ws : List Stage1FxWorker) (fwd : Bool)
    (onCall1 onCall2 : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (hMono2 : ∀ nm as st o f1 f2, f1 ≤ f2 → onCall2 nm as st f1 = .done o → onCall2 nm as st f2 = .done o)
    (hMonoCut : ∀ c as st o f1 f2, f1 ≤ f2 → onCut c as st f1 = .done o → onCut c as st f2 = .done o)
    (hReg : ∀ nm as st o f1, ws.find? (fun w => w.workerName == nm) = none → P nm →
      onCall1 nm as st f1 = .done o → ∃ f2, onCall2 nm as st f2 = .done o)
    (hWrk : ∀ w as st o f1, ws.find? (fun x => x.workerName == w.workerName) = some w →
      Low3Args w.fixParams as →
      onCall1 (if fwd then w.workerName else w.ownerName) as st f1 = .done o →
      ∃ f2, onCall2 (if fwd then w.ownerName else w.workerName) as st f2 = .done o)
    (tL : SymTree) :
    ∀ slots effIdx effEnv facts tL' st o f1,
      SymTreeCallsIn P tL →
      Low3FactsHold slots effEnv facts →
      (∀ e, e ∈ facts → FreshEffs effIdx e) →
      normFxWorkerCalls (buildFxWorkerMap ws) effIdx facts tL = some tL' →
      evalSymTree onCall1 onCut slots effIdx effEnv (if fwd then tL else tL') st f1 = .done o →
      ∃ f2, evalSymTree onCall2 onCut slots effIdx effEnv (if fwd then tL' else tL) st f2 = .done o := by
  induction tL with
  | ret vs =>
      intro slots effIdx effEnv facts tL' st o f1 _ _ _ hn hev
      simp [normFxWorkerCalls] at hn; subst hn; cases fwd <;> exact ⟨f1, hev⟩
  | trap k =>
      intro slots effIdx effEnv facts tL' st o f1 _ _ _ hn hev
      simp [normFxWorkerCalls] at hn; subst hn; cases fwd <;> exact ⟨f1, hev⟩
  | jmp cid as =>
      intro slots effIdx effEnv facts tL' st o f1 _ _ _ hn hev
      simp [normFxWorkerCalls] at hn; subst hn; cases fwd <;> exact ⟨f1, hev⟩
  | tailcall callee as =>
      intro slots effIdx effEnv facts tL' st o f1 hC hfa _ hn hev
      simp only [normFxWorkerCalls, buildFxWorkerMap_find?] at hn
      cases hfw : ws.find? (fun w => w.workerName == callee) with
      | none =>
          simp only [hfw, Option.some.injEq] at hn; subst hn; cases f1 with
          | zero => cases fwd <;> simp [evalSymTree] at hev | succ f1' =>
              cases fwd <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hev ⊢
              · cases hmap : as.mapM (evalSym slots effEnv) with
                | none => simp [evalSymTree, hmap] at hev; exact ⟨1, by simp [evalSymTree, hmap, hev]⟩
                | some vs =>
                    simp only [evalSymTree, hmap] at hev; cases (hReg callee vs st o f1' hfw hC hev); rename_i f2 hf2
                    exact ⟨f2 + 1, by simp [evalSymTree, hmap, hf2]⟩
              · cases hmap : as.mapM (evalSym slots effEnv) with
                | none => simp [evalSymTree, hmap] at hev; exact ⟨1, by simp [evalSymTree, hmap, hev]⟩
                | some vs =>
                    simp only [evalSymTree, hmap] at hev; cases (hReg callee vs st o f1' hfw hC hev); rename_i f2 hf2
                    exact ⟨f2 + 1, by simp [evalSymTree, hmap, hf2]⟩
      | some w =>
          simp only [hfw] at hn
          cases hchk : w.fixParams.all (fun i => match as[i]? with | some e => exprLow3Zero facts e | none => false) with
          | false => simp [hchk] at hn | true =>
              simp only [hchk, ite_true, Option.some.injEq] at hn; subst hn
              have hwn : w.workerName = callee := beq_iff_eq.mp (List.find?_some (p := fun (x : Stage1FxWorker) => x.workerName == callee) hfw)
              subst hwn; cases f1 with | zero => cases fwd <;> simp [evalSymTree] at hev | succ f1' =>
                  cases fwd with
                  | true =>
                      simp only [ite_true] at hev |-; cases hmap : as.mapM (evalSym slots effEnv) with
                      | none => simp [evalSymTree, hmap] at hev; exact ⟨1, by simp [evalSymTree, hmap, hev]⟩
                      | some vs =>
                          simp only [evalSymTree, hmap] at hev
                          obtain ⟨f2, hf2⟩ := hWrk w vs st o f1' hfw (low3Args_of_check slots effEnv facts hfa w.fixParams as vs hmap hchk) hev
                          simp only [ite_true] at hf2; exact (.intro (f2 + 1) (by simp [evalSymTree, hmap, hf2]))
                  | false =>
                      simp only [Bool.false_eq_true, ite_false] at hev ⊢
                      cases hmap : as.mapM (evalSym slots effEnv) with
                      | none => simp [evalSymTree, hmap] at hev; exact ⟨1, by simp [evalSymTree, hmap, hev]⟩
                      | some vs =>
                          simp only [evalSymTree, hmap] at hev
                          obtain ⟨f2, hf2⟩ := hWrk w vs st o f1' hfw (low3Args_of_check slots effEnv facts hfa w.fixParams as vs hmap hchk) hev
                          simp only [Bool.false_eq_true, ite_false] at hf2
                          exact ⟨f2 + 1, by simp [evalSymTree, hmap, hf2]⟩
  | branch c t f iht ihf =>
      intro slots effIdx effEnv facts tL' st o f1 hC hfa hfr hn hev; simp only [normFxWorkerCalls] at hn
      cases hnt : normFxWorkerCalls (buildFxWorkerMap ws) effIdx (addTreeBranchFacts effIdx c true facts) t with
      | none => simp [hnt] at hn | some t' =>
          cases hnf : normFxWorkerCalls (buildFxWorkerMap ws) effIdx (addTreeBranchFacts effIdx c false facts) f with
          | none => simp [hnt, hnf] at hn | some f' =>
              simp only [hnt, hnf, Option.some.injEq] at hn; subst hn
              have hif1 : (if fwd then SymTree.branch c t f else SymTree.branch c t' f') = SymTree.branch c (if fwd then t else t') (if fwd then f else f') := by
                cases fwd <;> rfl
              have hif2 : (if fwd then SymTree.branch c t' f' else SymTree.branch c t f) = SymTree.branch c (if fwd then t' else t) (if fwd then f' else f) := by
                cases fwd <;> rfl
              rw [hif1] at hev; rw [hif2]; simp only [evalSymTree] at hev |-
              cases hc : evalSym slots effEnv c with
              | none => simp [hc] at hev; exact (.intro 0 (by simp [hev])) | some cv =>
                  simp only [hc] at hev |-; by_cases hnz : (cv != 0) = true
                  . simp only [hnz, ite_true] at hev |-; exact iht slots effIdx effEnv _ t' st o f1 hC.1
                      (addTreeBranchFacts_sound slots effEnv effIdx c cv true facts hfa hc hnz)
                      (addTreeBranchFacts_fresh effIdx c true facts hfr) hnt hev
                  · have hnzf : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                    simp only [hnzf, Bool.false_eq_true, ite_false] at hev ⊢
                    exact ihf slots effIdx effEnv _ f' st o f1 hC.2
                      (addTreeBranchFacts_sound slots effEnv effIdx c cv false facts hfa hc hnzf)
                      (addTreeBranchFacts_fresh effIdx c false facts hfr) hnf hev
  | letJoin l c ihl ihc =>
      intro slots effIdx effEnv facts tL' st o f1 hC hfa hfr hn hev; simp only [normFxWorkerCalls] at hn
      cases hnl : normFxWorkerCalls (buildFxWorkerMap ws) effIdx facts l with | none => simp [hnl] at hn | some l' =>
          cases hnc : normFxWorkerCalls (buildFxWorkerMap ws) (effIdx + 1) facts c with
          | none => simp [hnl, hnc] at hn | some c' =>
              simp only [hnl, hnc, Option.some.injEq] at hn; subst hn
              have hif1 : (if fwd then SymTree.letJoin l c else SymTree.letJoin l' c') = SymTree.letJoin (if fwd then l else l') (if fwd then c else c') := by cases fwd <;> rfl
              have hif2 : (if fwd then SymTree.letJoin l' c' else SymTree.letJoin l c) = SymTree.letJoin (if fwd then l' else l) (if fwd then c' else c) := by cases fwd <;> rfl
              rw [hif1] at hev; rw [hif2]; simp only [evalSymTree] at hev
              cases hl : evalSymTree onCall1 onCut slots effIdx effEnv (if fwd then l else l') st f1 with
              | timeout => simp [hl] at hev | done ol =>
                  obtain ⟨fl, hfl⟩ := ihl slots effIdx effEnv facts l' st ol f1 hC.1 hfa hfr hnl hl
                  simp only [hl] at hev; cases ol with
                  | ub | trap _ _ => cases hev; exact (.intro fl (by simp [evalSymTree, hfl])) | ret rvs _ =>
                      cases rvs with | nil => cases hev; exact (.intro fl (by simp [evalSymTree, hfl])) | cons v rs =>
                          cases rs with | cons _ _ => cases hev; exact (.intro fl (by simp [evalSymTree, hfl])) | nil =>
                              obtain ⟨fc, hfc⟩ := ihc slots (effIdx + 1) (fun j => if j == effIdx then some v else effEnv j) facts c' st o f1 hC.2
                                (low3FactsHold_update slots effEnv effIdx v facts hfa hfr)
                                (fun e hm => freshEffs_mono (Nat.le_succ _) (hfr e hm)) hnc hev
                              let fm := Nat.max fl fc
                              have hflm := evalSymTree_mono onCall2 onCut hMono2 hMonoCut _ slots effEnv effIdx st _ fl fm (Nat.le_max_left _ _) hfl
                              have hfcm := evalSymTree_mono onCall2 onCut hMono2 hMonoCut _ slots _ (effIdx + 1) st o fc fm (Nat.le_max_right _ _) hfc
                              exact ⟨fm, by rw [evalSymTree, hflm]; exact hfcm⟩
  | eff e next ih =>
      intro slots effIdx effEnv facts tL' st o f1 hC hfa hfr hn hev; cases e with
      | call callee as =>
          simp only [normFxWorkerCalls, buildFxWorkerMap_find?] at hn
          cases hfw : ws.find? (fun w => w.workerName == callee) with
          | none =>
              simp only [hfw] at hn; cases hnx : normFxWorkerCalls (buildFxWorkerMap ws) (effIdx + 1) facts next with
              | none => simp [hnx] at hn | some next' =>
                  simp only [hnx, Option.map_some, Option.some.injEq] at hn; subst hn
                  have hif1 : (if fwd then SymTree.eff (.call callee as) next else SymTree.eff (.call callee as) next') =
                      SymTree.eff (.call callee as) (if fwd then next else next') := by cases fwd <;> rfl
                  have hif2 : (if fwd then SymTree.eff (.call callee as) next' else SymTree.eff (.call callee as) next) =
                      SymTree.eff (.call callee as) (if fwd then next' else next) := by cases fwd <;> rfl
                  rw [hif1] at hev; rw [hif2]; cases f1 with | zero => simp [evalSymTree] at hev | succ f1' =>
                      simp only [evalSymTree] at hev; cases hmap : as.mapM (evalSym slots effEnv) with
                      | none => simp [hmap] at hev; exact (.intro 1 (by simp [evalSymTree, hmap, hev])) | some vs =>
                          simp only [hmap] at hev; cases hc : onCall1 callee vs st f1' with
                          | timeout => simp [hc] at hev | done co =>
                              cases (hReg callee vs st co f1' hfw hC.1 hc); rename_i fc hfc; simp only [hc] at hev
                              cases co with
                              | ub | trap _ _ => cases hev; exact ⟨fc + 1, by simp [evalSymTree, hmap, hfc]⟩
                              | ret rvs tr' =>
                                  cases rvs with
                                  | nil => cases hev; exact ⟨fc + 1, by simp [evalSymTree, hmap, hfc]⟩
                                  | cons rv rt =>
                                      cases rt with
                                      | cons _ _ => cases hev; exact ⟨fc + 1, by simp [evalSymTree, hmap, hfc]⟩
                                      | nil =>
                                          obtain ⟨fn2, hfn2⟩ := ih slots (effIdx + 1) (fun j => if j == effIdx then some rv else effEnv j) facts next'
                                            { st with trace := tr' } o f1' hC.2
                                            (low3FactsHold_update slots effEnv effIdx rv facts hfa hfr)
                                            (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx)) hnx hev
                                          let fm := Nat.max fc fn2
                                          have hfcm := hMono2 callee vs st _ fc fm (Nat.le_max_left _ _) hfc
                                          have hfnm := evalSymTree_mono onCall2 onCut hMono2 hMonoCut _ slots _ (effIdx + 1) _ o fn2 fm (Nat.le_max_right _ _) hfn2
                                          exact ⟨fm + 1, by rw [evalSymTree]; dsimp only; rw [hmap]; dsimp only; rw [hfcm]; exact hfnm⟩
          | some w =>
              simp only [hfw] at hn
              cases hchk : w.fixParams.all (fun i => match as[i]? with | some e => exprLow3Zero facts e | none => false) with
              | false => simp [hchk] at hn | true =>
                  simp only [hchk, ite_true] at hn
                  cases hnx : normFxWorkerCalls (buildFxWorkerMap ws) (effIdx + 1) facts next with
                  | none => simp [hnx] at hn | some next' =>
                      simp only [hnx, Option.map_some, Option.some.injEq] at hn; subst hn
                      have hwn : w.workerName = callee := beq_iff_eq.mp (List.find?_some (p := fun (x : Stage1FxWorker) => x.workerName == callee) hfw)
                      subst hwn
                      have hif1 : (if fwd then SymTree.eff (.call w.workerName as) next else SymTree.eff (.call w.ownerName as) next') =
                          SymTree.eff (.call (if fwd then w.workerName else w.ownerName) as) (if fwd then next else next') := by cases fwd <;> rfl
                      have hif2 : (if fwd then SymTree.eff (.call w.ownerName as) next' else SymTree.eff (.call w.workerName as) next) =
                          SymTree.eff (.call (if fwd then w.ownerName else w.workerName) as) (if fwd then next' else next) := by cases fwd <;> rfl
                      rw [hif1] at hev; rw [hif2]; cases f1 with | zero => simp [evalSymTree] at hev | succ f1' =>
                          simp only [evalSymTree] at hev; cases hmap : as.mapM (evalSym slots effEnv) with
                          | none => simp [hmap] at hev; exact (.intro 1 (by simp [evalSymTree, hmap, hev])) | some vs =>
                              simp only [hmap] at hev
                              cases hc : onCall1 (if fwd then w.workerName else w.ownerName) vs st f1' with
                              | timeout => simp [hc] at hev | done co =>
                                  obtain ⟨fc, hfc⟩ := hWrk w vs st co f1' hfw (low3Args_of_check slots effEnv facts hfa w.fixParams as vs hmap hchk) hc
                                  simp only [hc] at hev; cases co with
                                  | ub | trap _ _ => cases hev; exact ⟨fc + 1, by simp [evalSymTree, hmap, hfc]⟩
                                  | ret rvs tr' =>
                                      cases rvs with
                                      | nil => cases hev; exact ⟨fc + 1, by simp [evalSymTree, hmap, hfc]⟩
                                      | cons rv rt =>
                                          cases rt with
                                          | cons _ _ => cases hev; exact ⟨fc + 1, by simp [evalSymTree, hmap, hfc]⟩
                                          | nil =>
                                              obtain ⟨fn2, hfn2⟩ := ih slots (effIdx + 1) (fun j => if j == effIdx then some rv else effEnv j) facts next'
                                                { st with trace := tr' } o f1' hC.2
                                                (low3FactsHold_update slots effEnv effIdx rv facts hfa hfr)
                                                (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx)) hnx hev
                                              let fm := Nat.max fc fn2
                                              have hfcm := hMono2 (if fwd then w.ownerName else w.workerName) vs st _ fc fm (Nat.le_max_left _ _) hfc
                                              have hfnm := evalSymTree_mono onCall2 onCut hMono2 hMonoCut _ slots _ (effIdx + 1) _ o fn2 fm (Nat.le_max_right _ _) hfn2
                                              exact ⟨fm + 1, by rw [evalSymTree]; dsimp only; rw [hmap]; dsimp only; rw [hfcm]; exact hfnm⟩
      | checkTag ev tag =>
          unfold normFxWorkerCalls at hn; dsimp only at hn
          cases hnx : normFxWorkerCalls (buildFxWorkerMap ws) (effIdx + 1) (if tag == 0 && exprFreshEffs effIdx ev then ev :: facts else facts) next with
          | none => rw [hnx] at hn; cases hn | some next' =>
              rw [hnx] at hn; cases hn
              have hif1 : (if fwd then SymTree.eff (.checkTag ev tag) next else SymTree.eff (.checkTag ev tag) next') =
                  SymTree.eff (.checkTag ev tag) (if fwd then next else next') := by cases fwd <;> rfl
              have hif2 : (if fwd then SymTree.eff (.checkTag ev tag) next' else SymTree.eff (.checkTag ev tag) next) =
                  SymTree.eff (.checkTag ev tag) (if fwd then next' else next) := by cases fwd <;> rfl
              rw [hif1] at hev; rw [hif2]; simp only [evalSymTree] at hev |-
              cases hv : evalSym slots effEnv ev with
              | none => simp only [hv] at hev |-; exact (.intro 0 hev) | some vv =>
                  simp only [hv] at hev |-; cases htag : ((vv.toUInt64 &&& 7).toNat != tag) with
                  | true => simp only [htag, ite_true] at hev |-; exact (.intro 0 hev) | false =>
                      simp only [htag, Bool.false_eq_true, ite_false] at hev ⊢
                      obtain ⟨hfa1, hfr1⟩ := checkTag0_facts slots effEnv effIdx tag ev vv facts hfa hfr hv htag
                      exact ih slots (effIdx + 1) (fun j => if j == effIdx then some vv else effEnv j) _ next' st o f1 hC.2
                        (low3FactsHold_update slots effEnv effIdx vv _ hfa1 hfr1)
                        (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr1 x hx)) hnx hev
      | divS _ _ | remS _ _ | checkBounds _ _ | load _ _ | store _ _ _ | callRt _ _ | tvecLen _ _ _ | i64Clz _ | printI64 _ | allocFresh _ | reuseInPlace _ _ =>
          simp only [normFxWorkerCalls] at hn
          cases hnx : normFxWorkerCalls (buildFxWorkerMap ws) (effIdx + 1) facts next with
          | none => simp [hnx] at hn | some next' =>
              simp only [hnx, Option.map_some, Option.some.injEq] at hn; subst hn
              have hStep : ∀ (e0 : SymEff), (∀ c as, e0 ≠ .call c as) → (∀ ev t, e0 ≠ .checkTag ev t) →
                  evalSymTree onCall1 onCut slots effIdx effEnv (if fwd then SymTree.eff e0 next else SymTree.eff e0 next') st f1 = .done o →
                  ∃ f2, evalSymTree onCall2 onCut slots effIdx effEnv (if fwd then SymTree.eff e0 next' else SymTree.eff e0 next) st f2 = .done o := by
                intro e0 h1 h2 hev0
                have hif1 : (if fwd then SymTree.eff e0 next else SymTree.eff e0 next') = SymTree.eff e0 (if fwd then next else next') := by cases fwd <;> rfl
                have hif2 : (if fwd then SymTree.eff e0 next' else SymTree.eff e0 next) = SymTree.eff e0 (if fwd then next' else next) := by cases fwd <;> rfl
                rw [hif1] at hev0; rw [hif2]
                exact evalSymTree_eff_noncall e0 h1 h2 onCall1 onCall2 onCut slots effEnv effIdx _ _ st o f1
                  (fun v st' hevn => ih slots (effIdx + 1) (fun j => if j == effIdx then some v else effEnv j) facts next' st' o f1 hC.2
                    (low3FactsHold_update slots effEnv effIdx v facts hfa hfr)
                    (fun x hx => freshEffs_mono (Nat.le_succ _) (hfr x hx)) hnx hevn) hev0
              exact hStep _ (by intro _ _ h; cases h) (by intro _ _ h; cases h) hev

set_option maxHeartbeats 1600000 in
/- Shared two-way simulation core of the worker-aware Stage 1 checkers: `ClosedOpt` is `fun _ => True` for
   `checkStage1WithWorkersFast` and the call-closure predicate of `checkStage1ModSubset`. -/
private theorem stage1Core_eval_eq (srcMod optMod : AirMod) (wit : Stage1Witness) (ClosedOpt : String -> Prop)
    (hClosedFn : forall fL, Membership.mem optMod.funcs fL -> forall b, Membership.mem fL.blks b ->
      (forall ins, Membership.mem b.insts ins -> match ins.op with | .call c _ => ClosedOpt c | _ => True) /\
      (match b.term with | .tailcall c _ => ClosedOpt c | _ => True))
    (hWrkAll : forall w, Membership.mem wit.fxWorkers w -> findFn? srcMod w.workerName = none /\
      exists fH fL, findFn? srcMod w.ownerName = some fH /\ findFn? optMod w.workerName = some fL /\
        checkFxWorkerRefinesFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs)
          (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) (buildFxWorkerMap wit.fxWorkers)
          w fH fL = true)
    (hPair : forall nm, wit.fxWorkers.find? (fun w => w.workerName == nm) = none -> ClosedOpt nm ->
      (findFn? srcMod nm = none /\ findFn? optMod nm = none) \/
      exists fH fL, findFn? srcMod nm = some fH /\ findFn? optMod nm = some fL /\
        checkFnRefinesWFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs)
          (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) (buildFxWorkerMap wit.fxWorkers)
          fH fL = true) :
    forall fnName args st o, (exists fH, findFn? srcMod fnName = some fH) -> ClosedOpt fnName ->
      ((exists f1, evalAirFn srcMod fnName args st f1 = .done o) <->
       (exists f2, evalAirFn optMod fnName args st f2 = .done o)) := by
  let witMap := TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))
  let wMap := buildFxWorkerMap wit.fxWorkers
  have hCp : forall fH fL cH cL bH bL,
      checkFnRefinesWFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs) witMap wMap fH fL
        = true -> Membership.mem (resolveFnS1WitFast witMap fH fL).1 (cH, cL) ->
      findBlk? fH cH = some bH -> findBlk? fL cL = some bL ->
      varsDistinct bH.params = true /\ varsDistinct bL.params = true /\
          (let (cps, inl, dep) := resolveFnS1WitFast witMap fH fL
           match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap bH.params) [] 0 bH.insts bH.term,
                 symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term with
           | some tH, some tL =>
               match normFxWorkerCalls wMap 0 [] tL with
               | some tL1 => symTreeEqModBypass srcMod (buildAirFnMap srcMod.funcs) bH.params.length 0 [] tH
                   (renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL1) = true
               | none => False
           | _, _ => False) := by
    intro fH fL cH cL bH bL hfn hmem hbH hbL
    simp only [checkFnRefinesWFast, Bool.and_eq_true] at hfn
    cases hfn; rename_i _ hblks
    generalize resolveFnS1WitFast witMap fH fL = rw at hmem hblks |-; cases rw; rename_i cps p; cases p; rename_i inl
        dep
    cases hfHb : fH.blks <;> cases hfLb : fL.blks <;> simp only [hfHb, hfLb] at hblks
    all_goals try contradiction
    cases ht1 : symExecAirTreeFast srcMod fH (buildAirFnMap srcMod.funcs) (buildAirBlkMap ( _ :: _ )) (cps.map Prod.fst)
        inl dep (initSymMap fH.params) [] 0 _ _ with
    | none => rw [ht1] at hblks; cases hblks | some _ =>
        cases ht2 : symExecAirTreeFast optMod fL (buildAirFnMap optMod.funcs) (buildAirBlkMap ( _ :: _ )) (cps.map
            Prod.snd) [] dep (initSymMap fL.params) [] 0 _ _ with
        | none => rw [ht1, ht2] at hblks; cases hblks | some _ =>
            rw [ht1, ht2] at hblks; dsimp only at hblks; cases hn0 : normFxWorkerCalls wMap 0 [] _ with
            | none => rw [hn0] at hblks; cases hblks | some _ =>
                rw [hn0] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks
                have hc := hblks.2 (cH, cL) hmem; rw [<- hfHb, <- hfLb] at hc
                change fH.blks.find? (fun b => b.blkId == cH) = some bH at hbH
                change fL.blks.find? (fun b => b.blkId == cL) = some bL at hbL
                simp only [checkCutPairRefinesWFast, buildAirBlkMap_find?, hbH, hbL, Bool.and_eq_true] at hc
                refine .intro hc.1.1.2 (.intro hc.1.2 ?_); dsimp only
                cases h1' : symExecAirTreeFast srcMod fH (buildAirFnMap srcMod.funcs) (buildAirBlkMap fH.blks) (cps.map
                    Prod.fst) inl dep (initSymMap bH.params) [] 0 bH.insts bH.term with
                | none => rw [h1'] at hc; cases hc.2 | some t1 =>
                    cases h2' : symExecAirTreeFast optMod fL (buildAirFnMap optMod.funcs) (buildAirBlkMap fL.blks)
                        (cps.map Prod.snd) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term with
                    | none => rw [h1', h2'] at hc; cases hc.2 | some t2 =>
                        rw [h1', h2'] at hc; dsimp only at hc
                        have h1t : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap bH.params) [] 0
                            bH.insts bH.term = some t1 := h1'
                        have h2t : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap bL.params) [] 0
                            bL.insts bL.term = some t2 := h2'
                        rw [h1t, h2t]; dsimp only; cases hn' : normFxWorkerCalls wMap 0 [] t2 with
                        | none => rw [hn'] at hc; cases hc.2 | some tL1 => rw [hn'] at hc; exact hc.2
  -- Forward strong induction on `f1`
  have hFwdW : ∀ f1,
      (∀ nm args st o, wit.fxWorkers.find? (fun w => w.workerName == nm) = none → ClosedOpt nm →
        evalAirFn srcMod nm args st f1 = .done o → ∃ f2, evalAirFn optMod nm args st f2 = .done o) ∧
      (∀ w args st o, wit.fxWorkers.find? (fun x => x.workerName == w.workerName) = some w →
        Low3Args w.fixParams args →
        evalAirFn srcMod w.ownerName args st f1 = .done o → ∃ f2, evalAirFn optMod w.workerName args st f2 = .done o) ∧
      (∀ fH fL cH cL bH bL e0H eH args st o,
        fL ∈ optMod.funcs →
        checkFnRefinesWFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs) witMap wMap fH fL = true →
        (cH, cL) ∈ (resolveFnS1WitFast witMap fH fL).1 →
        findBlk? fH cH = some bH → findBlk? fL cL = some bL →
        envBindList e0H bH.params args = some eH →
        evalAirInsts srcMod fH bH.insts bH.term eH st f1 = .done o →
        ∀ e0L eL, envBindList e0L bL.params args = some eL →
        ∃ f2, evalAirInsts optMod fL bL.insts bL.term eL st f2 = .done o) := by
    intro f1
    refine Nat.strongRecOn f1 ?_
    intro f1 ih
    let srcCallOr : String → List Int64 → AirState → Nat → EvalRes := fun nm as st' _ =>
      letI := Classical.propDecidable
      if h : ∃ o', ∃ f', f' < f1 ∧ evalAirFn srcMod nm as st' f' = .done o'
      then .done (Classical.choose h) else .timeout
    have hSrcOr_of : ∀ nm as st' o' f', f' < f1 → evalAirFn srcMod nm as st' f' = .done o' →
        srcCallOr nm as st' 0 = .done o' := by
      intro nm as st' o' f' hlt hev
      have hex : ∃ o2, ∃ f2, f2 < f1 ∧ evalAirFn srcMod nm as st' f2 = .done o2 := ⟨o', f', hlt, hev⟩
      simp only [srcCallOr]
      split
      · rename_i h0; obtain ⟨f2, _, hf2⟩ := Classical.choose_spec h0
        exact congrArg EvalRes.done (evalAirFn_det_local srcMod nm as st' _ o' f2 f' hf2 hev)
      · rename_i h0; exact absurd hex h0
    have hSrcOr_elim : ∀ nm as st' o' f, srcCallOr nm as st' f = .done o' →
        ∃ f', f' < f1 ∧ evalAirFn srcMod nm as st' f' = .done o' := by
      intro nm as st' o' f h0
      simp only [srcCallOr] at h0
      split at h0
      · rename_i hex; simp only [EvalRes.done.injEq] at h0; subst h0; exact Classical.choose_spec hex
      · cases h0
    have hRegF : ∀ nm as st' o' f, wit.fxWorkers.find? (fun w => w.workerName == nm) = none → ClosedOpt nm →
        srcCallOr nm as st' f = .done o' → ∃ f2, evalAirFn optMod nm as st' f2 = .done o' := by
      intro nm as st' o' f hnw hcl h0
      obtain ⟨f', hlt, hev⟩ := hSrcOr_elim nm as st' o' f h0
      exact (ih f' hlt).1 nm as st' o' hnw hcl hev
    have hWrkF : ∀ w as st' o' f, wit.fxWorkers.find? (fun x => x.workerName == w.workerName) = some w →
        Low3Args w.fixParams as →
        srcCallOr w.ownerName as st' f = .done o' → ∃ f2, evalAirFn optMod w.workerName as st' f2 = .done o' := by
      intro w as st' o' f hfw hlow h0
      obtain ⟨f', hlt, hev⟩ := hSrcOr_elim w.ownerName as st' o' f h0
      exact (ih f' hlt).2.1 w as st' o' hfw hlow hev
    have hRunBlkW : ∀ (fH fL : AirFn) (bH bL : AirBlk) (psH psL : List VarId) (e0H eH e0L eL : AirEnv) (args : List Int64) (st : AirState) (o : Obs),
        fL ∈ optMod.funcs → bL ∈ fL.blks →
        checkFnRefinesWFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs) witMap wMap fH fL = true →
        varsDistinct psH = true → varsDistinct psL = true →
        envBindList e0H psH args = some eH → envBindList e0L psL args = some eL →
        (let (cps, inl, dep) := resolveFnS1WitFast witMap fH fL
         match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap psH) [] 0 bH.insts bH.term,
               symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
         | some tH, some tL =>
             match normFxWorkerCalls wMap 0 [] tL with
             | some tL1 => symTreeEqModBypass srcMod (buildAirFnMap srcMod.funcs) psH.length 0 [] tH (renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL1) = true
             | none => False
         | _, _ => False) →
        evalAirInsts srcMod fH bH.insts bH.term eH st f1 = .done o →
        ∃ f2, evalAirInsts optMod fL bL.insts bL.term eL st f2 = .done o := by
      intro fH fL bH bL psH psL e0H eH e0L eL args st o hfLm hbLm hfn hdistH hdistL hbindH hbindL hRel h1
      have hfn0 := hfn
      simp only [checkFnRefinesWFast, Bool.and_eq_true] at hfn
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hbij⟩, _⟩, _⟩, hblks⟩ := hfn
      generalize hrw : resolveFnS1WitFast witMap fH fL = rw at hbij hblks hRel
      rcases rw with ⟨cps, inl, dep⟩
      cases hfHb : fH.blks <;> cases hfLb : fL.blks <;> simp only [hfHb, hfLb] at hblks
      all_goals try contradiction
      rw [← hfHb, ← hfLb] at hblks
      cases hsh0 : symExecAirTreeFast srcMod fH (buildAirFnMap srcMod.funcs) (buildAirBlkMap fH.blks) (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 _ _ with
      | none => rw [hsh0] at hblks; cases hblks | some _ =>
          cases hsl0 : symExecAirTreeFast optMod fL (buildAirFnMap optMod.funcs) (buildAirBlkMap fL.blks) (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 _ _ with
          | none => rw [hsh0, hsl0] at hblks; cases hblks | some _ =>
              rw [hsh0, hsl0] at hblks; dsimp only at hblks; cases hn0 : normFxWorkerCalls wMap 0 [] _ with
              | none => rw [hn0] at hblks; cases hblks | some _ =>
                  rw [hn0] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks; dsimp only at hRel
                  cases htH : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap psH) [] 0 bH.insts bH.term with
                  | none => rw [htH] at hRel; exact False.elim hRel | some tH =>
                      cases htL : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
                      | none => rw [htH, htL] at hRel; exact False.elim hRel | some tL =>
                          rw [htH, htL] at hRel; dsimp only at hRel; cases hntL : normFxWorkerCalls wMap 0 [] tL with
                          | none => rw [hntL] at hRel; exact False.elim hRel | some tL1 =>
                              rw [hntL] at hRel; dsimp only at hRel; let revMap := cps.map (fun p => (p.2, p.1))
                              let onCutH : BlockId → List Int64 → AirState → Nat → EvalRes := fun cid as st' f' =>
                                match cps.find? (fun p => p.1 == cid) with
                                | some (_, cL') => cutOracle optMod fL cL' as st' f' | none => .timeout
                              let onCutL : BlockId → List Int64 → AirState → Nat → EvalRes := fun cid as st' f' =>
                                if (cps.map Prod.snd).contains cid then cutOracle optMod fL cid as st' f' else onCutH cid as st' f'
                              have honHMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutH c as st' fa = .done o' → onCutH c as st' fb = .done o' := fun _ _ _ _ _ _ _ h0 => h0
                              have honLMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutL c as st' fa = .done o' → onCutL c as st' fb = .done o' := fun _ _ _ _ _ _ _ h0 => h0
                              obtain ⟨hSndH, _⟩ := symExecAirTree_sound srcMod dep fH (cps.map Prod.fst) inl
                                (initSymMap psH) [] 0 bH.insts bH.term tH (fun i => args[i]?) (fun _ => none) eH st
                                (initSymMap_agrees_any e0H psH args eH hdistH hbindH) (initSymMap_fresh psH)
                                (fun _ hm => by cases hm) (fun _ hm => by cases hm) htH
                              obtain ⟨hFH, _⟩ := hSndH srcCallOr onCutH (fun _ _ _ _ _ _ _ h0 => h0) honHMono
                              have hCutFwd : ∀ c b as e1 e1' st' o' f', (cps.map Prod.fst).contains c = true → findBlk? fH c = some b →
                                  envBindList e1 b.params as = some e1' → f' < f1 →
                                  evalAirInsts srcMod fH b.insts b.term e1' st' f' = .done o' → ∃ f2, onCutH c as st' f2 = .done o' := by
                                intro c b as e1 e1' st' o' f' hcm hfb hbe hlt hev
                                obtain ⟨cL', hcm', hfindC⟩ := pairsBijective_lookup_fst hbij hcm
                                have hcp' := hblks.2 (c, cL') hcm'
                                change fH.blks.find? (fun b0 => b0.blkId == c) = some b at hfb
                                simp only [checkCutPairRefinesWFast, buildAirBlkMap_find?, hfb] at hcp'
                                cases hfbL : findBlk? fL cL' with
                                | none => change fL.blks.find? (fun b => b.blkId == cL') = none at hfbL; simp [hfbL] at hcp'
                                | some bL' =>
                                    change fL.blks.find? (fun b => b.blkId == cL') = some bL' at hfbL
                                    simp only [hfbL, Bool.and_eq_true, beq_iff_eq] at hcp'
                                    have hlenB : bL'.params.length = as.length := by
                                      rw [← hcp'.1.1.1]; have his := envBindList_isSome_iff e1 b.params as
                                      rw [hbe] at his; exact beq_iff_eq.mp his.symm
                                    cases hbeL0 : envBindList emptyEnv bL'.params as with
                                    | none => have his := envBindList_isSome_iff emptyEnv bL'.params as; rw [hbeL0, hlenB] at his; simp at his
                                    | some eL0 =>
                                        have hall : ∀ b0 e2 e2', findBlk? fL cL' = some b0 → envBindList e2 b0.params as = some e2' →
                                            ∃ f2, evalAirInsts optMod fL b0.insts b0.term e2' st' f2 = .done o' := by
                                          intro b0 e2 e2' hfb0 hbe0
                                          change fL.blks.find? (fun b => b.blkId == cL') = some b0 at hfb0
                                          rw [hfbL] at hfb0; cases hfb0
                                          exact (ih f' hlt).2.2 fH fL c cL' b bL' e1 e1' as st' o' hfLm hfn0 (by rw [hrw]; exact hcm') hfb hfbL hbe hev e2 e2' hbe0
                                        exact ⟨0, by simp only [onCutH, hfindC]; exact cutOracle_of_all optMod fL cL' bL' as emptyEnv eL0 st' o' hfbL hbeL0 hall⟩
                              obtain ⟨ft1, hft1⟩ := hFH o f1 (fun nm as st' o' f' hlt hev => ⟨0, hSrcOr_of nm as st' o' f' hlt hev⟩) hCutFwd h1
                              have hlenA : args.length = psH.length := by
                                have his := envBindList_isSome_iff e0H psH args; rw [hbindH] at his; exact (beq_iff_eq.mp his.symm).symm
                              obtain ⟨ft2, hft2⟩ := evalSymTree_symTreeEqModBypass_dir srcMod true srcCallOr onCutH
                                (fun _ _ _ _ _ _ _ h0 => h0) honHMono
                                (fun nm as st' o' f h0 => let ⟨f', _, hev⟩ := hSrcOr_elim nm as st' o' f h0; ⟨f', hev⟩)
                                (fun h0 => by cases h0) psH.length tH (renameSymTreeCuts revMap tL1)
                                (fun i => args[i]?) [] st o ft1
                                (slots_def_of_len args psH.length hlenA) (fun _ hm => by cases hm) (fun _ hm => by cases hm) hRel hft1
                              simp only [ite_true] at hft2; have hCutRen : forall cid as st' f',
                                  onCutH (match revMap.find? (fun p => p.1 == cid) with | some (_, c') => c' | none => cid) as st' f' =
                                  onCutL cid as st' f' := by
                                intro cid as st' f'
                                cases hms : (cps.map Prod.snd).contains cid with
                                | false =>
                                    have hnone : revMap.find? (fun p => p.1 == cid) = none := by
                                      cases hf : revMap.find? (fun p => p.1 == cid) with | none => rfl | some p =>
                                          have hm0 := List.mem_of_find?_eq_some hf
                                          have hpe : p.1 = cid := beq_iff_eq.mp (List.find?_some (p := fun (q : BlockId × BlockId) => q.1 == cid) hf)
                                          simp only [revMap, List.mem_map] at hm0
                                          obtain ⟨q, hqm, hqp⟩ := hm0
                                          have hq2 : q.2 = cid := by cases hqp; exact hpe
                                          have hcon : (cps.map Prod.snd).contains cid = true := by
                                            rw [List.contains_iff_exists_mem_beq]; exact ⟨q.2, List.mem_map_of_mem hqm, by simp [hq2]⟩
                                          rw [hms] at hcon; contradiction
                                    simp only [onCutL, hms, Bool.false_eq_true, ite_false, hnone]
                                | true =>
                                    obtain ⟨cH', hcm', hfindR⟩ := pairsBijective_lookup_snd hbij hms
                                    have hfindC := pairsBijective_find_fst hbij hcm'
                                    simp only [onCutL, hms, ite_true, revMap] at hfindR ⊢; rw [hfindR]; simp only [onCutH, hfindC]
                              rw [evalSymTree_rename_eq srcCallOr onCutH onCutL revMap hCutRen tL1] at hft2
                              have htLCalls : SymTreeCallsIn ClosedOpt tL :=
                                symExecAirTree_noInline_calls_in optMod fL (hClosedFn fL hfLm) dep (cps.map Prod.snd)
                                  (initSymMap psL) [] 0 bL.insts bL.term tL (hClosedFn fL hfLm bL hbLm).1 (hClosedFn fL hfLm bL hbLm).2 htL
                              obtain ⟨ft3, hft3⟩ := evalSymTree_normFxWorkerCalls_dir_calls wit.fxWorkers false srcCallOr (evalAirFn optMod) onCutL
                                (evalAirFn_mono optMod) honLMono hRegF hWrkF tL (fun i => args[i]?) 0 (fun _ => none) [] tL1 st o ft2
                                htLCalls (fun _ hm => by cases hm) (fun _ hm => by cases hm) hntL hft2
                              simp only [Bool.false_eq_true, ite_false] at hft3
                              obtain ⟨hSndL, _⟩ := symExecAirTree_sound optMod dep fL (cps.map Prod.snd) []
                                (initSymMap psL) [] 0 bL.insts bL.term tL (fun i => args[i]?) (fun _ => none) eL st
                                (initSymMap_agrees_any e0L psL args eL hdistL hbindL) (initSymMap_fresh psL)
                                (fun _ hm => by cases hm) (fun _ hm => by cases hm) htL
                              obtain ⟨_, hBL⟩ := hSndL (evalAirFn optMod) onCutL (evalAirFn_mono optMod) honLMono
                              exact hBL o ft3 (fun nm as st' o' f' _ h0 => ⟨f', h0⟩)
                                (fun c b as e1 e1' st' o' f' hcm hfb hbe _ hc => by
                                  simp only [onCutL, hcm, ite_true] at hc
                                  exact cutOracle_elim optMod fL c b as e1 e1' st' o' f' hfb hbe hc) hft3
    refine ⟨?_, ?_, ?_⟩
    . intro nm args st o hnw hcl h1; simp only [evalAirFn] at h1; cases hPair nm hnw hcl with
      | inl hn => simp only [hn.1] at h1; exact .intro 0 (by simp only [evalAirFn, hn.2]; exact h1) | inr hs =>
          cases hs; rename_i fH hs; cases hs; rename_i fL hs; cases hs; rename_i hfH hs; cases hs; rename_i hfL hfn
          have hfLm := List.mem_of_find?_eq_some hfL; have hfn0 := hfn
          simp only [checkFnRefinesWFast, Bool.and_eq_true, beq_iff_eq] at hfn
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hplen⟩, hdistH⟩, hdistL⟩, _⟩, _⟩, _⟩, hblks⟩ := hfn
          cases hfHb : fH.blks with | nil => simp [hfHb] at hblks | cons bH0 _ =>
              cases hfLb : fL.blks with | nil => simp [hfHb, hfLb] at hblks | cons bL0 _ =>
                  have hbL0m : bL0 ∈ fL.blks := by rw [hfLb]; exact List.mem_cons_self ..
                  simp only [hfH, hfHb] at h1; cases hbindH : envBindList emptyEnv fH.params args with
                  | none =>
                      simp only [hbindH] at h1
                      have hne : fL.params.length ≠ args.length := by
                        rw [← hplen]; have his := envBindList_isSome_iff emptyEnv fH.params args
                        rw [hbindH] at his; simp at his; exact his
                      have hbindL : envBindList emptyEnv fL.params args = none := by
                        cases hb : envBindList emptyEnv fL.params args with
                        | none => rfl
                        | some _ => have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hb] at his; exact absurd (beq_iff_eq.mp his.symm) hne
                      exact ⟨0, by simp only [evalAirFn, hfL, hfLb, hbindL]; exact h1⟩
                  | some eH0 =>
                      simp only [hbindH] at h1; have hlen : fL.params.length = args.length := by
                        rw [← hplen]; have his := envBindList_isSome_iff emptyEnv fH.params args
                        rw [hbindH] at his; exact beq_iff_eq.mp his.symm
                      cases hbindL : envBindList emptyEnv fL.params args with
                      | none => have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hbindL, hlen] at his; simp at his
                      | some eL0 =>
                          have hRel : (let (cps, inl, dep) := resolveFnS1WitFast witMap fH fL
                              match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term,
                                    symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                              | some tH, some tL =>
                                  match normFxWorkerCalls wMap 0 [] tL with
                                  | some tL1 => symTreeEqModBypass srcMod (buildAirFnMap srcMod.funcs) fH.params.length 0 [] tH (renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL1) = true
                                  | none => False
                              | _, _ => False) := by
                            simp only [hfHb, hfLb] at hblks
                            rw [← hfHb, ← hfLb] at hblks
                            generalize resolveFnS1WitFast witMap fH fL = rw at hblks ⊢; rcases rw with ⟨cps, inl, dep⟩; dsimp only at hblks ⊢
                            cases ht1 : symExecAirTreeFast srcMod fH (buildAirFnMap srcMod.funcs) (buildAirBlkMap fH.blks) (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term with
                            | none => rw [ht1] at hblks; cases hblks | some t1 =>
                                cases ht2 : symExecAirTreeFast optMod fL (buildAirFnMap optMod.funcs) (buildAirBlkMap fL.blks) (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                                | none => rw [ht1, ht2] at hblks; cases hblks | some t2 =>
                                    rw [ht1, ht2] at hblks; dsimp only at hblks
                                    have ht1' : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term = some t1 := ht1
                                    have ht2' : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term = some t2 := ht2
                                    rw [ht1', ht2']; dsimp only; cases hn : normFxWorkerCalls wMap 0 [] t2 with
                                    | none => rw [hn] at hblks; cases hblks
                                    | some tL1 => rw [hn] at hblks; simp only [Bool.and_eq_true] at hblks; exact hblks.1
                          obtain ⟨f2, hf2⟩ := hRunBlkW fH fL bH0 bL0 fH.params fL.params emptyEnv eH0 emptyEnv eL0 args st o hfLm hbL0m hfn0 hdistH hdistL hbindH hbindL hRel h1
                          exact ⟨f2, by simp only [evalAirFn, hfL, hfLb, hbindL]; exact hf2⟩
    . intro w args st o hfw hlow h1; have hwm := List.mem_of_find?_eq_some hfw
      obtain ⟨_, fH, fL, hfH, hfL, hchkW⟩ := hWrkAll w hwm
      have hfLm := List.mem_of_find?_eq_some hfL
      simp only [checkFxWorkerRefinesFast, Bool.and_eq_true, beq_iff_eq] at hchkW
      obtain ⟨⟨⟨⟨⟨⟨_, hplen⟩, hdistH⟩, hdistL⟩, _⟩, _⟩, hblks⟩ := hchkW
      generalize resolveFnS1WitFast witMap fH fL = rw at hblks; rcases rw with ⟨_, inl, dep⟩
      cases hfHb : fH.blks with | nil => simp [hfHb] at hblks | cons bH0 _ =>
          cases hfLb : fL.blks with | nil => simp [hfHb, hfLb] at hblks | cons bL0 _ =>
              have hbL0m : bL0 ∈ fL.blks := by rw [hfLb]; exact List.mem_cons_self ..
              simp only [evalAirFn, hfH, hfHb] at h1; cases hbindH : envBindList emptyEnv fH.params args with
              | none =>
                  simp only [hbindH] at h1
                  have hne : fL.params.length ≠ args.length := by
                    rw [← hplen]; have his := envBindList_isSome_iff emptyEnv fH.params args
                    rw [hbindH] at his; simp at his; exact his
                  have hbindL : envBindList emptyEnv fL.params args = none := by
                    cases hb : envBindList emptyEnv fL.params args with
                    | none => rfl
                    | some _ => have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hb] at his; exact absurd (beq_iff_eq.mp his.symm) hne
                  exact ⟨0, by simp only [evalAirFn, hfL, hfLb, hbindL]; exact h1⟩
              | some eH0 =>
                  simp only [hbindH] at h1; have hlenL : fL.params.length = args.length := by
                    rw [← hplen]; have his := envBindList_isSome_iff emptyEnv fH.params args
                    rw [hbindH] at his; exact beq_iff_eq.mp his.symm
                  cases hbindL : envBindList emptyEnv fL.params args with
                  | none => have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hbindL, hlenL] at his; simp at his
                  | some eL0 =>
                      simp only [hfHb, hfLb] at hblks; rw [← hfHb, ← hfLb] at hblks
                      cases htH : symExecAirTreeFast srcMod fH (buildAirFnMap srcMod.funcs) (buildAirBlkMap fH.blks) [] inl dep (initSymMap fH.params) (w.fixParams.map SymExpr.slot) 0 bH0.insts bH0.term with
                      | none => rw [htH] at hblks; cases hblks | some tH =>
                          cases htL : symExecAirTreeFast optMod fL (buildAirFnMap optMod.funcs) (buildAirBlkMap fL.blks) [] [] dep (initSymMap fL.params) (w.fixParams.map SymExpr.slot) 0 bL0.insts bL0.term with
                          | none => rw [htH, htL] at hblks; cases hblks | some tL =>
                              rw [htH, htL] at hblks; dsimp only at hblks
                              cases hntL : normFxWorkerCalls wMap 0 (w.fixParams.map SymExpr.slot) tL with
                              | none => rw [hntL] at hblks; cases hblks | some tL1 =>
                                  rw [hntL] at hblks; dsimp only at hblks
                                  obtain ⟨hfa0, hfr0⟩ := low3Facts_of_low3Args w.fixParams args hlow
                                  let noCut : BlockId → List Int64 → AirState → Nat → EvalRes := fun _ _ _ _ => .timeout
                                  obtain ⟨hSndH, _⟩ := symExecAirTree_sound srcMod dep fH [] inl
                                    (initSymMap fH.params) (w.fixParams.map SymExpr.slot) 0 bH0.insts bH0.term tH (fun i => args[i]?) (fun _ => none) eH0 st
                                    (initSymMap_agrees_any emptyEnv fH.params args eH0 hdistH hbindH) (initSymMap_fresh fH.params) hfa0 hfr0 htH
                                  obtain ⟨hFH, _⟩ := hSndH srcCallOr noCut (fun _ _ _ _ _ _ _ h0 => h0) (fun _ _ _ _ _ _ _ h0 => h0)
                                  obtain ⟨ft1, hft1⟩ := hFH o f1 (fun nm as st' o' f' hlt hev => ⟨0, hSrcOr_of nm as st' o' f' hlt hev⟩) (fun _ _ _ _ _ _ _ _ hc => by simp at hc) h1
                                  have hlenH : args.length = fH.params.length := by
                                    have his := envBindList_isSome_iff emptyEnv fH.params args; rw [hbindH] at his; exact (beq_iff_eq.mp his.symm).symm
                                  obtain ⟨ft2, hft2⟩ := evalSymTree_symTreeEqModBypass_dir srcMod true srcCallOr noCut
                                    (fun _ _ _ _ _ _ _ h0 => h0) (fun _ _ _ _ _ _ _ h0 => h0)
                                    (fun nm as st' o' f h0 => let ⟨f', _, hev⟩ := hSrcOr_elim nm as st' o' f h0; ⟨f', hev⟩)
                                    (fun h0 => by cases h0) fH.params.length tH tL1 (fun i => args[i]?) (w.fixParams.map SymExpr.slot) st o ft1
                                    (slots_def_of_len args fH.params.length hlenH) hfa0 hfr0 hblks hft1
                                  simp only [ite_true] at hft2; have htLCalls : SymTreeCallsIn ClosedOpt tL :=
                                    symExecAirTree_noInline_calls_in optMod fL (hClosedFn fL hfLm) dep []
                                      (initSymMap fL.params) (w.fixParams.map SymExpr.slot) 0 bL0.insts bL0.term tL (hClosedFn fL hfLm bL0 hbL0m).1 (hClosedFn fL hfLm bL0 hbL0m).2 htL
                                  obtain ⟨ft3, hft3⟩ := evalSymTree_normFxWorkerCalls_dir_calls wit.fxWorkers false srcCallOr (evalAirFn optMod) noCut
                                    (evalAirFn_mono optMod) (fun _ _ _ _ _ _ _ h0 => h0) hRegF hWrkF tL (fun i => args[i]?) 0 (fun _ => none) (w.fixParams.map SymExpr.slot) tL1 st o ft2
                                    htLCalls hfa0 hfr0 hntL hft2
                                  simp only [Bool.false_eq_true, ite_false] at hft3
                                  obtain ⟨hSndL, _⟩ := symExecAirTree_sound optMod dep fL [] []
                                    (initSymMap fL.params) (w.fixParams.map SymExpr.slot) 0 bL0.insts bL0.term tL (fun i => args[i]?) (fun _ => none) eL0 st
                                    (initSymMap_agrees_any emptyEnv fL.params args eL0 hdistL hbindL) (initSymMap_fresh fL.params) hfa0 hfr0 htL
                                  obtain ⟨_, hBL⟩ := hSndL (evalAirFn optMod) noCut (evalAirFn_mono optMod) (fun _ _ _ _ _ _ _ h0 => h0)
                                  obtain ⟨f2, hf2⟩ := hBL o ft3 (fun nm as st' o' f' _ h0 => ⟨f', h0⟩) (fun _ _ _ _ _ _ _ _ hc => by simp at hc) hft3
                                  exact ⟨f2, by simp only [evalAirFn, hfL, hfLb, hbindL]; exact hf2⟩
    · intro fH fL cH cL bH bL e0H eH args st o hfLm hfn hmem hbH hbL hbindH h1 e0L eL hbindL
      have hbLm : bL ∈ fL.blks := List.mem_of_find?_eq_some hbL
      have hfn0 := hfn; have hcp := hCp fH fL cH cL bH bL hfn hmem hbH hbL
      exact hRunBlkW fH fL bH bL bH.params bL.params e0H eH e0L eL args st o hfLm hbLm hfn0 hcp.1 hcp.2.1 hbindH hbindL hcp.2.2 h1
  -- Backward strong induction on `f2`
  have hBwdW : ∀ f2,
      (∀ nm args st o, wit.fxWorkers.find? (fun w => w.workerName == nm) = none → ClosedOpt nm →
        evalAirFn optMod nm args st f2 = .done o → ∃ f1, evalAirFn srcMod nm args st f1 = .done o) ∧
      (∀ w args st o, wit.fxWorkers.find? (fun x => x.workerName == w.workerName) = some w →
        Low3Args w.fixParams args →
        evalAirFn optMod w.workerName args st f2 = .done o → ∃ f1, evalAirFn srcMod w.ownerName args st f1 = .done o) ∧
      (∀ fH fL cH cL bH bL e0L eL args st o,
        fL ∈ optMod.funcs →
        checkFnRefinesWFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs) witMap wMap fH fL = true →
        (cH, cL) ∈ (resolveFnS1WitFast witMap fH fL).1 →
        findBlk? fH cH = some bH → findBlk? fL cL = some bL →
        envBindList e0L bL.params args = some eL →
        evalAirInsts optMod fL bL.insts bL.term eL st f2 = .done o →
        ∀ e0H eH, envBindList e0H bH.params args = some eH →
        ∃ f1, evalAirInsts srcMod fH bH.insts bH.term eH st f1 = .done o) := by
    intro f2
    refine Nat.strongRecOn f2 ?_
    intro f2 ih
    let optCallOr : String → List Int64 → AirState → Nat → EvalRes := fun nm as st' _ =>
      letI := Classical.propDecidable
      if h : ∃ o', ∃ f', f' < f2 ∧ evalAirFn optMod nm as st' f' = .done o'
      then .done (Classical.choose h) else .timeout
    have hOptOr_of : ∀ nm as st' o' f', f' < f2 → evalAirFn optMod nm as st' f' = .done o' →
        optCallOr nm as st' 0 = .done o' := by
      intro nm as st' o' f' hlt hev
      have hex : ∃ o2, ∃ f3, f3 < f2 ∧ evalAirFn optMod nm as st' f3 = .done o2 := ⟨o', f', hlt, hev⟩
      simp only [optCallOr]
      split
      · rename_i h0; obtain ⟨f3, _, hf3⟩ := Classical.choose_spec h0
        exact congrArg EvalRes.done (evalAirFn_det_local optMod nm as st' _ o' f3 f' hf3 hev)
      · rename_i h0; exact absurd hex h0
    have hOptOr_elim : ∀ nm as st' o' f, optCallOr nm as st' f = .done o' →
        ∃ f', f' < f2 ∧ evalAirFn optMod nm as st' f' = .done o' := by
      intro nm as st' o' f h0
      simp only [optCallOr] at h0
      split at h0
      · rename_i hex; simp only [EvalRes.done.injEq] at h0; subst h0; exact Classical.choose_spec hex
      · cases h0
    have hRegB : ∀ nm as st' o' f, wit.fxWorkers.find? (fun w => w.workerName == nm) = none → ClosedOpt nm →
        optCallOr nm as st' f = .done o' → ∃ f1, evalAirFn srcMod nm as st' f1 = .done o' := by
      intro nm as st' o' f hnw hcl h0
      obtain ⟨f', hlt, hev⟩ := hOptOr_elim nm as st' o' f h0
      exact (ih f' hlt).1 nm as st' o' hnw hcl hev
    have hWrkB : ∀ w as st' o' f, wit.fxWorkers.find? (fun x => x.workerName == w.workerName) = some w →
        Low3Args w.fixParams as →
        optCallOr w.workerName as st' f = .done o' → ∃ f1, evalAirFn srcMod w.ownerName as st' f1 = .done o' := by
      intro w as st' o' f hfw hlow h0
      obtain ⟨f', hlt, hev⟩ := hOptOr_elim w.workerName as st' o' f h0
      exact (ih f' hlt).2.1 w as st' o' hfw hlow hev
    have hRunBlkWB : ∀ (fH fL : AirFn) (bH bL : AirBlk) (psH psL : List VarId) (e0H eH e0L eL : AirEnv) (args : List Int64) (st : AirState) (o : Obs),
        fL ∈ optMod.funcs → bL ∈ fL.blks →
        checkFnRefinesWFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs) witMap wMap fH fL = true →
        varsDistinct psH = true → varsDistinct psL = true →
        envBindList e0H psH args = some eH → envBindList e0L psL args = some eL →
        (let (cps, inl, dep) := resolveFnS1WitFast witMap fH fL
         match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap psH) [] 0 bH.insts bH.term,
               symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
         | some tH, some tL =>
             match normFxWorkerCalls wMap 0 [] tL with
             | some tL1 => symTreeEqModBypass srcMod (buildAirFnMap srcMod.funcs) psH.length 0 [] tH (renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL1) = true
             | none => False
         | _, _ => False) →
        evalAirInsts optMod fL bL.insts bL.term eL st f2 = .done o →
        ∃ f1, evalAirInsts srcMod fH bH.insts bH.term eH st f1 = .done o := by
      intro fH fL bH bL psH psL e0H eH e0L eL args st o hfLm hbLm hfn hdistH hdistL hbindH hbindL hRel h2
      have hfn0 := hfn
      simp only [checkFnRefinesWFast, Bool.and_eq_true] at hfn
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hbij⟩, _⟩, _⟩, hblks⟩ := hfn
      generalize hrw : resolveFnS1WitFast witMap fH fL = rw at hbij hblks hRel
      rcases rw with ⟨cps, inl, dep⟩
      cases hfHb : fH.blks <;> cases hfLb : fL.blks <;> simp only [hfHb, hfLb] at hblks
      all_goals try contradiction
      rw [← hfHb, ← hfLb] at hblks
      cases hsh0 : symExecAirTreeFast srcMod fH (buildAirFnMap srcMod.funcs) (buildAirBlkMap fH.blks) (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 _ _ with
      | none => rw [hsh0] at hblks; cases hblks | some _ =>
          cases hsl0 : symExecAirTreeFast optMod fL (buildAirFnMap optMod.funcs) (buildAirBlkMap fL.blks) (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 _ _ with
          | none => rw [hsh0, hsl0] at hblks; cases hblks | some _ =>
              rw [hsh0, hsl0] at hblks; dsimp only at hblks; cases hn0 : normFxWorkerCalls wMap 0 [] _ with
              | none => rw [hn0] at hblks; cases hblks | some _ =>
                  rw [hn0] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks; dsimp only at hRel
                  cases htH : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap psH) [] 0 bH.insts bH.term with
                  | none => rw [htH] at hRel; exact False.elim hRel | some tH =>
                      cases htL : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
                      | none => rw [htH, htL] at hRel; exact False.elim hRel | some tL =>
                          rw [htH, htL] at hRel; dsimp only at hRel; cases hntL : normFxWorkerCalls wMap 0 [] tL with
                          | none => rw [hntL] at hRel; exact False.elim hRel | some tL1 =>
                              rw [hntL] at hRel; dsimp only at hRel; let revMap := cps.map (fun p => (p.2, p.1))
                              let onCutH : BlockId → List Int64 → AirState → Nat → EvalRes := cutOracle srcMod fH
                              let onCutL : BlockId → List Int64 → AirState → Nat → EvalRes := fun cid as st' f' =>
                                match revMap.find? (fun p => p.1 == cid) with
                                | some (_, cH') => cutOracle srcMod fH cH' as st' f'
                                | none => cutOracle srcMod fH cid as st' f'
                              have honHMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutH c as st' fa = .done o' → onCutH c as st' fb = .done o' := fun _ _ _ _ _ _ _ h0 => h0
                              have honLMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutL c as st' fa = .done o' → onCutL c as st' fb = .done o' := fun _ _ _ _ _ _ _ h0 => h0
                              obtain ⟨hSndL, _⟩ := symExecAirTree_sound optMod dep fL (cps.map Prod.snd) []
                                (initSymMap psL) [] 0 bL.insts bL.term tL (fun i => args[i]?) (fun _ => none) eL st
                                (initSymMap_agrees_any e0L psL args eL hdistL hbindL) (initSymMap_fresh psL)
                                (fun _ hm => by cases hm) (fun _ hm => by cases hm) htL
                              obtain ⟨hFL, _⟩ := hSndL optCallOr onCutL (fun _ _ _ _ _ _ _ h0 => h0) honLMono
                              have hCutBwd : ∀ c b as e1 e1' st' o' f', (cps.map Prod.snd).contains c = true → findBlk? fL c = some b →
                                  envBindList e1 b.params as = some e1' → f' < f2 →
                                  evalAirInsts optMod fL b.insts b.term e1' st' f' = .done o' → ∃ f1, onCutL c as st' f1 = .done o' := by
                                intro c b as e1 e1' st' o' f' hcm hfb hbe hlt hev
                                obtain ⟨cH', hcm', hfindR⟩ := pairsBijective_lookup_snd hbij hcm
                                have hcp' := hblks.2 (cH', c) hcm'
                                change fL.blks.find? (fun b0 => b0.blkId == c) = some b at hfb
                                simp only [checkCutPairRefinesWFast, buildAirBlkMap_find?, hfb] at hcp'
                                cases hfbH : findBlk? fH cH' with
                                | none => change fH.blks.find? (fun b => b.blkId == cH') = none at hfbH; simp [hfbH] at hcp'
                                | some bH' =>
                                    change fH.blks.find? (fun b => b.blkId == cH') = some bH' at hfbH
                                    simp only [hfbH, Bool.and_eq_true, beq_iff_eq] at hcp'
                                    have hlenB : bH'.params.length = as.length := by
                                      rw [hcp'.1.1.1]; have his := envBindList_isSome_iff e1 b.params as
                                      rw [hbe] at his; exact beq_iff_eq.mp his.symm
                                    cases hbeH0 : envBindList emptyEnv bH'.params as with
                                    | none => have his := envBindList_isSome_iff emptyEnv bH'.params as; rw [hbeH0, hlenB] at his; simp at his
                                    | some eH0 =>
                                        have hall : ∀ b0 e2 e2', findBlk? fH cH' = some b0 → envBindList e2 b0.params as = some e2' →
                                            ∃ f1, evalAirInsts srcMod fH b0.insts b0.term e2' st' f1 = .done o' := by
                                          intro b0 e2 e2' hfb0 hbe0
                                          change fH.blks.find? (fun b => b.blkId == cH') = some b0 at hfb0
                                          rw [hfbH] at hfb0; cases hfb0
                                          exact (ih f' hlt).2.2 fH fL cH' c bH' b e1 e1' as st' o' hfLm hfn0 (by rw [hrw]; exact hcm') hfbH hfb hbe hev e2 e2' hbe0
                                        exact ⟨0, by simp only [onCutL, revMap, hfindR]; exact cutOracle_of_all srcMod fH cH' bH' as emptyEnv eH0 st' o' hfbH hbeH0 hall⟩
                              obtain ⟨ft1, hft1⟩ := hFL o f2 (fun nm as st' o' f' hlt hev => ⟨0, hOptOr_of nm as st' o' f' hlt hev⟩) hCutBwd h2
                              have htLCalls : SymTreeCallsIn ClosedOpt tL :=
                                symExecAirTree_noInline_calls_in optMod fL (hClosedFn fL hfLm) dep (cps.map Prod.snd)
                                  (initSymMap psL) [] 0 bL.insts bL.term tL (hClosedFn fL hfLm bL hbLm).1 (hClosedFn fL hfLm bL hbLm).2 htL
                              obtain ⟨ft2, hft2⟩ := evalSymTree_normFxWorkerCalls_dir_calls wit.fxWorkers true optCallOr (evalAirFn srcMod) onCutL
                                (evalAirFn_mono srcMod) honLMono hRegB hWrkB tL (fun i => args[i]?) 0 (fun _ => none) [] tL1 st o ft1
                                htLCalls (fun _ hm => by cases hm) (fun _ hm => by cases hm) hntL hft1
                              simp only [ite_true] at hft2; have hCutRen : forall cid as st' f',
                                  onCutH (match revMap.find? (fun p => p.1 == cid) with | some (_, c') => c' | none => cid) as st' f' =
                                  onCutL cid as st' f' := fun cid as st' f' => by
                                    simp only [onCutH, onCutL]; cases revMap.find? (fun p => p.1 == cid) <;> rfl
                              rw [← evalSymTree_rename_eq (evalAirFn srcMod) onCutH onCutL revMap hCutRen tL1] at hft2
                              have hlenA : args.length = psH.length := by
                                have his := envBindList_isSome_iff e0H psH args; rw [hbindH] at his; exact (beq_iff_eq.mp his.symm).symm
                              obtain ⟨ft3, hft3⟩ := evalSymTree_symTreeEqModBypass_dir srcMod false (evalAirFn srcMod) onCutH
                                (evalAirFn_mono srcMod) honHMono
                                (fun _ _ _ _ f h0 => ⟨f, h0⟩) (fun _ _ _ _ _ f h0 => ⟨f, h0⟩)
                                psH.length tH (renameSymTreeCuts revMap tL1)
                                (fun i => args[i]?) [] st o ft2
                                (slots_def_of_len args psH.length hlenA) (fun _ hm => by cases hm) (fun _ hm => by cases hm) hRel hft2
                              simp only [Bool.false_eq_true, ite_false] at hft3
                              obtain ⟨hSndH, _⟩ := symExecAirTree_sound srcMod dep fH (cps.map Prod.fst) inl
                                (initSymMap psH) [] 0 bH.insts bH.term tH (fun i => args[i]?) (fun _ => none) eH st
                                (initSymMap_agrees_any e0H psH args eH hdistH hbindH) (initSymMap_fresh psH)
                                (fun _ hm => by cases hm) (fun _ hm => by cases hm) htH
                              obtain ⟨_, hBH⟩ := hSndH (evalAirFn srcMod) onCutH (evalAirFn_mono srcMod) honHMono
                              exact hBH o ft3 (fun nm as st' o' f' _ h0 => ⟨f', h0⟩)
                                (fun c b as e1 e1' st' o' f' _ hfb hbe _ hc => cutOracle_elim srcMod fH c b as e1 e1' st' o' f' hfb hbe hc) hft3
    refine ⟨?_, ?_, ?_⟩
    . intro nm args st o hnw hcl h2; simp only [evalAirFn] at h2; cases hPair nm hnw hcl with
      | inl hn => simp only [hn.2] at h2; exact .intro 0 (by simp only [evalAirFn, hn.1]; exact h2) | inr hs =>
          cases hs; rename_i fH hs; cases hs; rename_i fL hs; cases hs; rename_i hfH hs; cases hs; rename_i hfL hfn
          have hfLm := List.mem_of_find?_eq_some hfL; have hfn0 := hfn
          simp only [checkFnRefinesWFast, Bool.and_eq_true, beq_iff_eq] at hfn
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hplen⟩, hdistH⟩, hdistL⟩, _⟩, _⟩, _⟩, hblks⟩ := hfn
          cases hfHb : fH.blks with | nil => simp [hfHb] at hblks | cons bH0 _ =>
              cases hfLb : fL.blks with | nil => simp [hfHb, hfLb] at hblks | cons bL0 _ =>
                  have hbL0m : bL0 ∈ fL.blks := by rw [hfLb]; exact List.mem_cons_self ..
                  simp only [hfL, hfLb] at h2; cases hbindL : envBindList emptyEnv fL.params args with
                  | none =>
                      simp only [hbindL] at h2
                      have hne : fH.params.length ≠ args.length := by
                        rw [hplen]; have his := envBindList_isSome_iff emptyEnv fL.params args
                        rw [hbindL] at his; simp at his; exact his
                      have hbindH : envBindList emptyEnv fH.params args = none := by
                        cases hb : envBindList emptyEnv fH.params args with
                        | none => rfl
                        | some _ => have his := envBindList_isSome_iff emptyEnv fH.params args; rw [hb] at his; exact absurd (beq_iff_eq.mp his.symm) hne
                      exact ⟨0, by simp only [evalAirFn, hfH, hfHb, hbindH]; exact h2⟩
                  | some eL0 =>
                      simp only [hbindL] at h2; have hlen : fH.params.length = args.length := by
                        rw [hplen]; have his := envBindList_isSome_iff emptyEnv fL.params args
                        rw [hbindL] at his; exact beq_iff_eq.mp his.symm
                      cases hbindH : envBindList emptyEnv fH.params args with
                      | none => have his := envBindList_isSome_iff emptyEnv fH.params args; rw [hbindH, hlen] at his; simp at his
                      | some eH0 =>
                          have hRel : (let (cps, inl, dep) := resolveFnS1WitFast witMap fH fL
                              match symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term,
                                    symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                              | some tH, some tL =>
                                  match normFxWorkerCalls wMap 0 [] tL with
                                  | some tL1 => symTreeEqModBypass srcMod (buildAirFnMap srcMod.funcs) fH.params.length 0 [] tH (renameSymTreeCuts (cps.map (fun p => (p.2, p.1))) tL1) = true
                                  | none => False
                              | _, _ => False) := by
                            simp only [hfHb, hfLb] at hblks
                            rw [← hfHb, ← hfLb] at hblks
                            generalize resolveFnS1WitFast witMap fH fL = rw at hblks ⊢; rcases rw with ⟨cps, inl, dep⟩; dsimp only at hblks ⊢
                            cases ht1 : symExecAirTreeFast srcMod fH (buildAirFnMap srcMod.funcs) (buildAirBlkMap fH.blks) (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term with
                            | none => rw [ht1] at hblks; cases hblks | some t1 =>
                                cases ht2 : symExecAirTreeFast optMod fL (buildAirFnMap optMod.funcs) (buildAirBlkMap fL.blks) (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                                | none => rw [ht1, ht2] at hblks; cases hblks | some t2 =>
                                    rw [ht1, ht2] at hblks; dsimp only at hblks
                                    have ht1' : symExecAirTree srcMod fH (cps.map Prod.fst) inl dep (initSymMap fH.params) [] 0 bH0.insts bH0.term = some t1 := ht1
                                    have ht2' : symExecAirTree optMod fL (cps.map Prod.snd) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term = some t2 := ht2
                                    rw [ht1', ht2']; dsimp only; cases hn : normFxWorkerCalls wMap 0 [] t2 with
                                    | none => rw [hn] at hblks; cases hblks
                                    | some tL1 => rw [hn] at hblks; simp only [Bool.and_eq_true] at hblks; exact hblks.1
                          obtain ⟨f1, hf1⟩ := hRunBlkWB fH fL bH0 bL0 fH.params fL.params emptyEnv eH0 emptyEnv eL0 args st o hfLm hbL0m hfn0 hdistH hdistL hbindH hbindL hRel h2
                          exact ⟨f1, by simp only [evalAirFn, hfH, hfHb, hbindH]; exact hf1⟩
    . intro w args st o hfw hlow h2; have hwm := List.mem_of_find?_eq_some hfw
      obtain ⟨_, fH, fL, hfH, hfL, hchkW⟩ := hWrkAll w hwm
      have hfLm := List.mem_of_find?_eq_some hfL
      simp only [checkFxWorkerRefinesFast, Bool.and_eq_true, beq_iff_eq] at hchkW
      obtain ⟨⟨⟨⟨⟨⟨_, hplen⟩, hdistH⟩, hdistL⟩, _⟩, _⟩, hblks⟩ := hchkW
      generalize resolveFnS1WitFast witMap fH fL = rw at hblks; rcases rw with ⟨_, inl, dep⟩
      cases hfHb : fH.blks with | nil => simp [hfHb] at hblks | cons bH0 _ =>
          cases hfLb : fL.blks with | nil => simp [hfHb, hfLb] at hblks | cons bL0 _ =>
              have hbL0m : bL0 ∈ fL.blks := by rw [hfLb]; exact List.mem_cons_self ..
              simp only [evalAirFn, hfL, hfLb] at h2; cases hbindL : envBindList emptyEnv fL.params args with
              | none =>
                  simp only [hbindL] at h2
                  have hne : fH.params.length ≠ args.length := by
                    rw [hplen]; have his := envBindList_isSome_iff emptyEnv fL.params args
                    rw [hbindL] at his; simp at his; exact his
                  have hbindH : envBindList emptyEnv fH.params args = none := by
                    cases hb : envBindList emptyEnv fH.params args with
                    | none => rfl
                    | some _ => have his := envBindList_isSome_iff emptyEnv fH.params args; rw [hb] at his; exact absurd (beq_iff_eq.mp his.symm) hne
                  exact ⟨0, by simp only [evalAirFn, hfH, hfHb, hbindH]; exact h2⟩
              | some eL0 =>
                  simp only [hbindL] at h2; have hlenH : fH.params.length = args.length := by
                    rw [hplen]; have his := envBindList_isSome_iff emptyEnv fL.params args
                    rw [hbindL] at his; exact beq_iff_eq.mp his.symm
                  cases hbindH : envBindList emptyEnv fH.params args with
                  | none => have his := envBindList_isSome_iff emptyEnv fH.params args; rw [hbindH, hlenH] at his; simp at his
                  | some eH0 =>
                      simp only [hfHb, hfLb] at hblks; rw [← hfHb, ← hfLb] at hblks
                      cases htH : symExecAirTreeFast srcMod fH (buildAirFnMap srcMod.funcs) (buildAirBlkMap fH.blks) [] inl dep (initSymMap fH.params) (w.fixParams.map SymExpr.slot) 0 bH0.insts bH0.term with
                      | none => rw [htH] at hblks; cases hblks | some tH =>
                          cases htL : symExecAirTreeFast optMod fL (buildAirFnMap optMod.funcs) (buildAirBlkMap fL.blks) [] [] dep (initSymMap fL.params) (w.fixParams.map SymExpr.slot) 0 bL0.insts bL0.term with
                          | none => rw [htH, htL] at hblks; cases hblks | some tL =>
                              rw [htH, htL] at hblks; dsimp only at hblks
                              cases hntL : normFxWorkerCalls wMap 0 (w.fixParams.map SymExpr.slot) tL with
                              | none => rw [hntL] at hblks; cases hblks | some tL1 =>
                                  rw [hntL] at hblks; dsimp only at hblks
                                  obtain ⟨hfa0, hfr0⟩ := low3Facts_of_low3Args w.fixParams args hlow
                                  let noCut : BlockId → List Int64 → AirState → Nat → EvalRes := fun _ _ _ _ => .timeout
                                  obtain ⟨hSndL, _⟩ := symExecAirTree_sound optMod dep fL [] []
                                    (initSymMap fL.params) (w.fixParams.map SymExpr.slot) 0 bL0.insts bL0.term tL (fun i => args[i]?) (fun _ => none) eL0 st
                                    (initSymMap_agrees_any emptyEnv fL.params args eL0 hdistL hbindL) (initSymMap_fresh fL.params) hfa0 hfr0 htL
                                  obtain ⟨hFL, _⟩ := hSndL optCallOr noCut (fun _ _ _ _ _ _ _ h0 => h0) (fun _ _ _ _ _ _ _ h0 => h0)
                                  obtain ⟨ft1, hft1⟩ := hFL o f2 (fun nm as st' o' f' hlt hev => ⟨0, hOptOr_of nm as st' o' f' hlt hev⟩) (fun _ _ _ _ _ _ _ _ hc => by simp at hc) h2
                                  have htLCalls : SymTreeCallsIn ClosedOpt tL :=
                                    symExecAirTree_noInline_calls_in optMod fL (hClosedFn fL hfLm) dep []
                                      (initSymMap fL.params) (w.fixParams.map SymExpr.slot) 0 bL0.insts bL0.term tL (hClosedFn fL hfLm bL0 hbL0m).1 (hClosedFn fL hfLm bL0 hbL0m).2 htL
                                  obtain ⟨ft2, hft2⟩ := evalSymTree_normFxWorkerCalls_dir_calls wit.fxWorkers true optCallOr (evalAirFn srcMod) noCut
                                    (evalAirFn_mono srcMod) (fun _ _ _ _ _ _ _ h0 => h0) hRegB hWrkB tL (fun i => args[i]?) 0 (fun _ => none) (w.fixParams.map SymExpr.slot) tL1 st o ft1
                                    htLCalls hfa0 hfr0 hntL hft1
                                  simp only [ite_true] at hft2
                                  obtain ⟨ft3, hft3⟩ := evalSymTree_symTreeEqModBypass_dir srcMod false (evalAirFn srcMod) noCut
                                    (evalAirFn_mono srcMod) (fun _ _ _ _ _ _ _ h0 => h0)
                                    (fun _ _ _ _ f h0 => ⟨f, h0⟩) (fun _ _ _ _ _ f h0 => ⟨f, h0⟩)
                                    fH.params.length tH tL1 (fun i => args[i]?) (w.fixParams.map SymExpr.slot) st o ft2
                                    (slots_def_of_len args fH.params.length hlenH.symm) hfa0 hfr0 hblks hft2
                                  simp only [Bool.false_eq_true, ite_false] at hft3
                                  obtain ⟨hSndH, _⟩ := symExecAirTree_sound srcMod dep fH [] inl
                                    (initSymMap fH.params) (w.fixParams.map SymExpr.slot) 0 bH0.insts bH0.term tH (fun i => args[i]?) (fun _ => none) eH0 st
                                    (initSymMap_agrees_any emptyEnv fH.params args eH0 hdistH hbindH) (initSymMap_fresh fH.params) hfa0 hfr0 htH
                                  obtain ⟨_, hBH⟩ := hSndH (evalAirFn srcMod) noCut (evalAirFn_mono srcMod) (fun _ _ _ _ _ _ _ h0 => h0)
                                  obtain ⟨f1, hf1⟩ := hBH o ft3 (fun nm as st' o' f' _ h0 => ⟨f', h0⟩) (fun _ _ _ _ _ _ _ _ hc => by simp at hc) hft3
                                  exact ⟨f1, by simp only [evalAirFn, hfH, hfHb, hbindH]; exact hf1⟩
    · intro fH fL cH cL bH bL e0L eL args st o hfLm hfn hmem hbH hbL hbindL h2 e0H eH hbindH
      have hbLm : bL ∈ fL.blks := List.mem_of_find?_eq_some hbL
      have hfn0 := hfn; have hcp := hCp fH fL cH cL bH bL hfn hmem hbH hbL
      exact hRunBlkWB fH fL bH bL bH.params bL.params e0H eH e0L eL args st o hfLm hbLm hfn0 hcp.1 hcp.2.1 hbindH hbindL hcp.2.2 h2
  intro fnName args st o hsrc hcl
  have hnw : wit.fxWorkers.find? (fun w => w.workerName == fnName) = none := by
    cases hfw : wit.fxWorkers.find? (fun w => w.workerName == fnName) with | none => rfl | some w =>
        have hwm := List.mem_of_find?_eq_some hfw
        have hwn : w.workerName = fnName := beq_iff_eq.mp (List.find?_some (p := fun (x : Stage1FxWorker) => x.workerName == fnName) hfw)
        cases (hWrkAll w hwm); rename_i hnone _; rw [hwn] at hnone
        obtain ⟨f, hf⟩ := hsrc; rw [hnone] at hf; cases hf
  exact ⟨fun ⟨f1, h1⟩ => (hFwdW f1).1 fnName args st o hnw hcl h1,
         fun ⟨f2, h2⟩ => (hBwdW f2).1 fnName args st o hnw hcl h2⟩

private theorem stage1WrkPart (srcMod optMod : AirMod) (witMap : TvStrMap Stage1FnWitness)
    (wMap : TvStrMap Stage1FxWorker) (w : Stage1FxWorker)
    (h1 : ((buildAirFnMap srcMod.funcs).find? w.workerName).isNone = true /\
      (match (buildAirFnMap srcMod.funcs).find? w.ownerName, (buildAirFnMap optMod.funcs).find? w.workerName with
        | some fH, some fL => checkFxWorkerRefinesFast srcMod optMod (buildAirFnMap srcMod.funcs)
            (buildAirFnMap optMod.funcs) witMap wMap w fH fL
        | _, _ => false) = true) :
    findFn? srcMod w.workerName = none /\ exists fH fL, findFn? srcMod w.ownerName = some fH /\
      findFn? optMod w.workerName = some fL /\ checkFxWorkerRefinesFast srcMod optMod (buildAirFnMap srcMod.funcs)
        (buildAirFnMap optMod.funcs) witMap wMap w fH fL = true := by
  simp only [buildAirFnMap_find?] at h1
  have hnone : findFn? srcMod w.workerName = none := by
    cases hf : findFn? srcMod w.workerName with
    | none => rfl
    | some _ => change srcMod.funcs.find? (fun f => f.name == w.workerName) = some _ at hf; simp [hf] at h1
  cases hfH : srcMod.funcs.find? (fun f => f.name == w.ownerName) with | none => simp [hfH] at h1 | some fH =>
    cases hfL : optMod.funcs.find? (fun f => f.name == w.workerName) with
    | none => simp [hfH, hfL] at h1
    | some fL => simp only [hfH, hfL] at h1; exact .intro hnone (.intro fH (.intro fL (.intro hfH (.intro hfL h1.2))))

private theorem checkStage1WithWorkers_eval_eq (srcMod optMod : AirMod) (wit : Stage1Witness)
    (hW : checkStage1WithWorkersFast srcMod optMod (buildAirFnMap srcMod.funcs) (buildAirFnMap optMod.funcs)
      (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) wit.fxWorkers = true) :
    forall (fnName : String) (args : List Int64) (st : AirState) (o : Obs),
      (exists f, findFn? srcMod fnName = some f) ->
      ((exists f1, evalAirFn srcMod fnName args st f1 = .done o) <->
       (exists f2, evalAirFn optMod fnName args st f2 = .done o)) := by
  simp only [checkStage1WithWorkersFast, Bool.and_eq_true, List.all_eq_true] at hW
  cases hW; rename_i hW hOptAll; cases hW; rename_i hW hWrkAll; cases hW; rename_i _ hSrcAll
  refine fun fnName args st o hsrc => stage1Core_eval_eq srcMod optMod wit (fun _ => True)
    (fun _ _ _ _ => .intro (fun _ _ => by split <;> trivial) (by split <;> trivial))
    (fun w hm => stage1WrkPart srcMod optMod _ _ w (hWrkAll w hm)) (fun nm hnw _ => ?_) fnName args st o hsrc trivial
  cases hfH : findFn? srcMod nm with
  | none =>
    refine .inl (.intro rfl ?_); cases hfL : findFn? optMod nm with | none => rfl | some fL =>
      have hnm : fL.name = nm := beq_iff_eq.mp (List.find?_some (p := fun (f : AirFn) => f.name == nm) hfL)
      have h1 : (findFn? srcMod fL.name).isSome = true \/
          (wit.fxWorkers.find? (fun w => w.workerName == fL.name)).isSome = true := by
        have h := hOptAll fL (List.mem_of_find?_eq_some hfL)
        simp only [buildAirFnMap_find?, buildFxWorkerMap_find?, Bool.or_eq_true] at h; exact h
      subst hnm; rcases h1 with hs | hw
      . rw [hfH] at hs; cases hs
      . rw [hnw] at hw; cases hw
  | some fH =>
    have hnm : fH.name = nm := beq_iff_eq.mp (List.find?_some (p := fun (f : AirFn) => f.name == nm) hfH)
    have h1 := hSrcAll fH (List.mem_of_find?_eq_some hfH); subst hnm; rw [buildAirFnMap_find?] at h1
    cases hfL : optMod.funcs.find? (fun f => f.name == fH.name) with
    | none => simp [hfL] at h1
    | some fL => simp only [hfL] at h1; exact .inr (.intro fH (.intro fL (.intro rfl (.intro hfL h1))))

/-- Complete two-way finite simulation for every surviving function in both `srcMod` and `optMod`
    whenever `checkStage1ModSubset = true` (supports dead-function shaking after inlining, 0 sorry!). -/
theorem checkStage1ModSubset_eval_eq (srcMod optMod : AirMod) (wit : Stage1Witness)
    (h : checkStage1ModSubset srcMod optMod wit = true) :
    forall fnName args st o,
      (exists fH, findFn? srcMod fnName = some fH) ->
      (exists fL, findFn? optMod fnName = some fL) ->
      ((exists f1, evalAirFn srcMod fnName args st f1 = .done o) <->
       (exists f2, evalAirFn optMod fnName args st f2 = .done o)) := by
  simp only [checkStage1ModSubset, Bool.and_eq_true] at h
  cases h; rename_i h hSub; cases h; rename_i _ hCalls
  simp only [checkStage1SubsetFast, Bool.and_eq_true, List.all_eq_true] at hSub
  cases hSub; rename_i hSub hOptAll; cases hSub; rename_i _ hWrkAll
  simp only [checkOptCallsInOpt, List.all_eq_true, Bool.and_eq_true] at hCalls
  refine fun fnName args st o hsrc hopt => stage1Core_eval_eq srcMod optMod wit
    (fun nm => findFn? optMod nm = none -> findFn? srcMod nm = none) (fun fL hfL b hb => ?_)
    (fun w hm => stage1WrkPart srcMod optMod _ _ w (hWrkAll w hm)) (fun nm hnw hcl => ?_) fnName args st o hsrc
    (fun hno => by cases hopt; rename_i fL hfL; rw [hfL] at hno; cases hno)
  . have hbOk := hCalls fL hfL b hb; refine .intro (fun ins hins => ?_) ?_
    . have hiOk := hbOk.1 ins hins; cases hop : ins.op with
      | call c _ =>
        simp only [checkAirInstCallsInOpt, hop, buildAirFnMap_find?] at hiOk; intro hno
        cases hs : findFn? srcMod c with | none => rfl | some fH =>
          change srcMod.funcs.find? (fun f => f.name == c) = some fH at hs
          change optMod.funcs.find? (fun f => f.name == c) = none at hno; simp [hs, hno] at hiOk
      | _ => trivial
    . have htOk := hbOk.2; cases ht : b.term with
      | tailcall c _ =>
        simp only [checkAirTermCallsInOpt, ht, buildAirFnMap_find?] at htOk; intro hno; cases hs : findFn? srcMod c with
        | none => rfl | some fH =>
          change srcMod.funcs.find? (fun f => f.name == c) = some fH at hs
          change optMod.funcs.find? (fun f => f.name == c) = none at hno; simp [hs, hno] at htOk
      | _ => trivial
  . cases hfL : findFn? optMod nm with
    | none => exact .inl (.intro (hcl hfL) rfl) | some fL =>
      have hnm : fL.name = nm := beq_iff_eq.mp (List.find?_some (p := fun (f : AirFn) => f.name == nm) hfL)
      have h1 := hOptAll fL (List.mem_of_find?_eq_some hfL)
      subst hnm; simp only [buildFxWorkerMap_find?, hnw, buildAirFnMap_find?] at h1
      cases hfH : srcMod.funcs.find? (fun f => f.name == fL.name) with
      | none => simp [hfH] at h1
      | some fH => simp only [hfH] at h1; exact .inr (.intro fH (.intro fL (.intro hfH (.intro rfl h1))))

#print axioms checkStage1ModSubset_eval_eq

/-- Complete two-way finite simulation for every source function between `srcMod` and `optMod`
    whenever `checkStage1Mod = true` (0 sorry!). -/
theorem checkStage1Mod_eval_eq (srcMod optMod : AirMod) (wit : Stage1Witness)
    (hchk : checkStage1Mod srcMod optMod wit = true) :
    forall (fnName : String) (args : List Int64) (st : AirState) (o : Obs),
      (exists f, findFn? srcMod fnName = some f) ->
      ((exists f1, evalAirFn srcMod fnName args st f1 = .done o) <->
       (exists f2, evalAirFn optMod fnName args st f2 = .done o)) := by
  intro fnName args st o hsrc
  simp only [checkStage1Mod, Bool.and_eq_true] at hchk
  cases hw : wit.fxWorkers.isEmpty with
  | true =>
      have h2 := hchk.2; simp only [hw, ite_true, Bool.or_eq_true] at h2; rcases h2 with hFast | hW
      . rw [checkModFnsRefinesFast_eq] at hFast; exact checkModFns_eval_eq srcMod optMod wit hFast fnName args st o
      . have hNil : wit.fxWorkers = [] := List.isEmpty_iff.mp hw; rw [<- hNil] at hW
        exact checkStage1WithWorkers_eval_eq srcMod optMod wit hW fnName args st o hsrc
  | false =>
      have hW := hchk.2; simp only [hw, Bool.false_eq_true, ite_false] at hW
      exact checkStage1WithWorkers_eval_eq srcMod optMod wit hW fnName args st o hsrc

/-- Stage 1 Refinement Soundness Theorem (`checkStage1Mod = true -> RefinesModH2L`, 0 sorry!). -/
theorem checkStage1Mod_sound (srcMod optMod : AirMod) (wit : Stage1Witness)
    (hchk : checkStage1Mod srcMod optMod wit = true) :
    RefinesModH2L srcMod optMod := by
  intro fnName args tgtObs hsrc hNotUb hTgt
  have heq := checkStage1Mod_eval_eq srcMod optMod wit hchk fnName args {}
  refine .intro tgtObs (.intro ?_ ?_)
  . cases tgtObs with
    | fin o => exact (heq o hsrc).mpr hTgt | diverge =>
        intro f1; cases hr : evalAirFn srcMod fnName args {} f1 with | timeout => rfl | done o =>
            cases (heq o hsrc).mp (.intro f1 hr); rename_i f2 hf2; have h2 := hTgt f2; rw [hf2] at h2; contradiction
  . cases tgtObs with
    | diverge => trivial | fin o =>
        cases o with
        | ub => exact absurd ((heq .ub hsrc).mpr hTgt) hNotUb | ret _ _ => exact .intro rfl rfl
        | trap _ _ => exact .intro rfl rfl

#print axioms checkStage1Mod_eval_eq
#print axioms checkStage1Mod_sound

end AlienTV
