/-
  AlienFSM/RollbackSpeculative.lean
  Exact `low_water_sp` Staging UndoJournal, Post-Success Ring Eviction,
  Observable Matcher State (`ObsState`), Topological Speculative Draft-Tree
  Verification (`verifyDraftTree`), Subtree Pruning Soundness, and Dry-Run
  Atomic `commitTreePath` Equivalence.
  Lean 4.36.0 -- 0 sorry, 0 custom axioms, 0 native_decide.
-/
import AlienFSM.Spec
import AlienFSM.Bitmask

namespace AlienFSM

/-! ## 1. Exact `low_water_sp` Staging Capture & Inverse Restore (Section 5.1) -/

/-- One UndoJournal entry matching Section 5.1:
    `savedFrames` holds original pre-token frames in descending pop order:
    `savedFrames[j] = origStack[j]` (top-of-stack = index 0 in LIFO list representation,
    corresponding to C-array `stack[orig_sp - 1 - j]`). -/
structure UndoEntry where
  prevRule : RuleId
  prevState : StateId
  prevSp : Nat
  prevTerm : Bool
  savedFrames : List StackFrame
  deriving DecidableEq, Repr

/-- Exact single-byte step tracking `low_water_sp` and staging original pre-token frames
    ONLY the first time `sp` drops below `low_water_sp` (Section 5.1 Step 4).
    In our LIFO list representation, `stk` has length `sp`, and the original stack has
    length `origSp`; `saved` stores popped original frames in reverse pop order (head = lowest popped). -/
def stepByteLowWater (G : PdaGrammar) (maxDepth origSp : Nat) :
    Nat -> RuleId -> StateId -> List StackFrame -> Nat -> List StackFrame -> Byte ->
    Option (RuleId × StateId × List StackFrame × Nat × List StackFrame)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, r, s, stk, lowW, saved, b =>
    match G.trans r s b with
    | Action.dead => none
    | Action.shift ns => some (r, ns, stk, lowW, saved)
    | Action.push target ret =>
      if stk.length < maxDepth then
        stepByteLowWater G maxDepth origSp fuel target (G.startState target) (⟨r, ret⟩ :: stk) lowW saved b
      else
        none
    | Action.shiftPush target ret =>
      if stk.length < maxDepth then
        some (target, G.startState target, ⟨r, ret⟩ :: stk, lowW, saved)
      else
        none
    | Action.pop =>
      match stk with
      | [] => none
      | f :: rest =>
        if rest.length < lowW then
          -- First time popping original slot `rest.length` (`sp - 1 < low_water_sp`): stage `f`!
          stepByteLowWater G maxDepth origSp fuel f.rule f.retState rest rest.length (f :: saved) b
        else
          stepByteLowWater G maxDepth origSp fuel f.rule f.retState rest lowW saved b

def stepBytesLowWater (G : PdaGrammar) (maxDepth origSp : Nat)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (lowW : Nat) (saved : List StackFrame) :
    List Byte -> Option (RuleId × StateId × List StackFrame × Nat × List StackFrame)
  | [] => some (r, s, stk, lowW, saved)
  | b :: bs =>
    match stepByteLowWater G maxDepth origSp (maxDepth + G.pMax + 1) r s stk lowW saved b with
    | none => none
    | some (r', s', stk', lowW', saved') =>
      stepBytesLowWater G maxDepth origSp r' s' stk' lowW' saved' bs

/-- Restore stack from `UndoEntry`: drop newly pushed frames above `lowW` and prepend
    the saved original frames back onto the untouched bottom suffix `curStk.drop (curStk.length - lowW)`. -/
def restoreStack (curStk : List StackFrame) (entry : UndoEntry) : List StackFrame :=
  let lowW := entry.prevSp - entry.savedFrames.length
  entry.savedFrames.reverse ++ curStk.drop (curStk.length - lowW)

def rollbackOne (cfg : Config) (entry : UndoEntry) : Config :=
  ⟨entry.prevRule, entry.prevState, restoreStack cfg.stack entry, entry.prevTerm⟩

/-- Key Invariant of the `low_water_sp` staging algorithm:
    At every point during `stepByteLowWater` starting from `origStk`,
    (1) `lowW ≤ stk.length` and `lowW ≤ origStk.length`,
    (2) `stk.drop (stk.length - lowW) = origStk.drop (origStk.length - lowW)` (bottom `lowW` frames UNTOUCHED!),
    (3) `saved.reverse = origStk.take (origStk.length - lowW)` (saved frames are EXACTLY the popped top prefix!),
    (4) `saved.length = origStk.length - lowW`,
    (5) `stepByteLowWater` produces the exact same `(r', s', stk')` as `stepByteFuel`! -/
theorem stepByteLowWater_inv (G : PdaGrammar) (maxDepth fuel : Nat)
    (origStk : List StackFrame)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (lowW : Nat) (saved : List StackFrame) (b : Byte)
    (hLow1 : lowW ≤ stk.length)
    (hLow2 : lowW ≤ origStk.length)
    (hBot : stk.drop (stk.length - lowW) = origStk.drop (origStk.length - lowW))
    (hSav : saved.reverse = origStk.take (origStk.length - lowW))
    (hSavLen : saved.length = origStk.length - lowW) :
    (∀ r' s' stk' lowW' saved',
      stepByteLowWater G maxDepth origStk.length fuel r s stk lowW saved b = some (r', s', stk', lowW', saved') ->
      lowW' ≤ stk'.length ∧ lowW' ≤ origStk.length ∧
      stk'.drop (stk'.length - lowW') = origStk.drop (origStk.length - lowW') ∧
      saved'.reverse = origStk.take (origStk.length - lowW') ∧
      saved'.length = origStk.length - lowW' ∧
      stepByteFuel G maxDepth fuel r s stk b = some (r', s', stk')) ∧
    (stepByteLowWater G maxDepth origStk.length fuel r s stk lowW saved b = none ->
      stepByteFuel G maxDepth fuel r s stk b = none) := by
  induction fuel generalizing r s stk lowW saved with
  | zero =>
    exact ⟨fun _ _ _ _ _ h => by simp [stepByteLowWater] at h,
           fun _ => rfl⟩
  | succ f' ih =>
    have hDP : forall (x : StackFrame) (l : List StackFrame), lowW <= l.length ->
        (x :: l).drop ((x :: l).length - lowW) = l.drop (l.length - lowW) := by
      intro x l hl
      simp only [List.length_cons]
      rw [(by omega : l.length + 1 - lowW = (l.length - lowW) + 1), List.drop_succ_cons]
    cases hT : G.trans r s b with
    | dead =>
      refine .intro (fun _ _ _ _ _ h => ?_) fun _ => by simp [stepByteFuel, hT]
      simp only [stepByteLowWater, hT] at h; cases h
    | shift ns =>
      refine .intro (fun _ _ _ _ _ h => ?_) fun h => ?_ <;> simp only [stepByteLowWater, hT] at h <;> cases h
      exact .intro hLow1 (.intro hLow2 (.intro hBot (.intro hSav (.intro hSavLen (by simp [stepByteFuel, hT])))))
    | shiftPush target ret =>
      by_cases hlt : stk.length < maxDepth
      . refine .intro (fun _ _ _ _ _ h => ?_) fun h => ?_ <;>
          simp only [stepByteLowWater, hT, hlt, reduceIte] at h <;> cases h
        exact .intro (by simp; omega) (.intro hLow2 (.intro ((hDP _ _ hLow1).trans hBot)
          (.intro hSav (.intro hSavLen (by simp [stepByteFuel, hT, hlt])))))
      . refine .intro (fun _ _ _ _ _ h => ?_) fun _ => by simp [stepByteFuel, hT, hlt]
        simp [stepByteLowWater, hT, hlt] at h
    | push target ret =>
      by_cases hlt : stk.length < maxDepth
      . simp only [stepByteLowWater, stepByteFuel, hT, hlt, reduceIte]
        exact ih target (G.startState target) (StackFrame.mk r ret :: stk) lowW saved
          (by simp; omega) hLow2 ((hDP _ _ hLow1).trans hBot) hSav hSavLen
      . refine .intro (fun _ _ _ _ _ h => ?_) fun _ => by simp [stepByteFuel, hT, hlt]
        simp [stepByteLowWater, hT, hlt] at h
    | pop =>
      cases stk with
      | nil =>
        exact .intro (fun _ _ _ _ _ h => by simp [stepByteLowWater, hT] at h) fun _ => by simp [stepByteFuel, hT]
      | cons hd tl =>
        simp only [List.length_cons] at hLow1 hBot
        simp only [stepByteLowWater, stepByteFuel, hT]
        by_cases hDropLow : tl.length < lowW
        . have hLowEq : lowW = tl.length + 1 := by omega
          simp only [hDropLow, reduceIte]
          have hBotEq : hd :: tl = origStk.drop (origStk.length - (tl.length + 1)) := by
            rw [hLowEq, Nat.sub_self, List.drop_zero] at hBot; exact hBot
          have hBotTl : tl.drop (tl.length - tl.length) = origStk.drop (origStk.length - tl.length) := by
            rw [Nat.sub_self, List.drop_zero, (by rw [List.drop_drop]; congr 1; omega :
              origStk.drop (origStk.length - tl.length) = (origStk.drop (origStk.length - (tl.length + 1))).drop 1),
              <- hBotEq]
            rfl
          have hIdx : origStk.length - (tl.length + 1) < origStk.length := by omega
          have hSavNew : (hd :: saved).reverse = origStk.take (origStk.length - tl.length) := by
            have hHdEq : hd = origStk[origStk.length - (tl.length + 1)]'hIdx := by
              have hD := congrArg List.head? hBotEq
              rw [List.head?_drop, List.getElem?_eq_getElem hIdx] at hD
              simpa using hD
            rw [List.reverse_cons, hSav, hLowEq,
              (by omega : origStk.length - tl.length = (origStk.length - (tl.length + 1)) + 1),
              List.take_succ_eq_append_getElem hIdx, hHdEq]
          exact ih hd.rule hd.retState tl tl.length (hd :: saved) (Nat.le_refl _) (by omega) hBotTl hSavNew
            (by simp [hSavLen]; omega)
        . simp only [hDropLow, reduceIte]
          have hBotTl : tl.drop (tl.length - lowW) = origStk.drop (origStk.length - lowW) := by
            rw [(by omega : tl.length + 1 - lowW = (tl.length - lowW) + 1), List.drop_succ_cons] at hBot; exact hBot
          exact ih hd.rule hd.retState tl lowW saved (by omega) hLow2 hBotTl hSav hSavLen

theorem stepBytesLowWater_inv (G : PdaGrammar) (maxDepth : Nat)
    (origStk : List StackFrame)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (lowW : Nat) (saved : List StackFrame) (bs : List Byte)
    (hLow1 : lowW ≤ stk.length)
    (hLow2 : lowW ≤ origStk.length)
    (hBot : stk.drop (stk.length - lowW) = origStk.drop (origStk.length - lowW))
    (hSav : saved.reverse = origStk.take (origStk.length - lowW))
    (hSavLen : saved.length = origStk.length - lowW) :
    (∀ r' s' stk' lowW' saved',
      stepBytesLowWater G maxDepth origStk.length r s stk lowW saved bs = some (r', s', stk', lowW', saved') ->
      lowW' ≤ stk'.length ∧ lowW' ≤ origStk.length ∧
      stk'.drop (stk'.length - lowW') = origStk.drop (origStk.length - lowW') ∧
      saved'.reverse = origStk.take (origStk.length - lowW') ∧
      saved'.length = origStk.length - lowW' ∧
      stepBytes G maxDepth r s stk bs = some (r', s', stk')) ∧
    (stepBytesLowWater G maxDepth origStk.length r s stk lowW saved bs = none ->
      stepBytes G maxDepth r s stk bs = none) := by
  induction bs generalizing r s stk lowW saved with
  | nil =>
    exact ⟨fun _ _ _ _ _ h => by cases h; exact ⟨hLow1, hLow2, hBot, hSav, hSavLen, rfl⟩,
           fun h => by cases h⟩
  | cons b rest ih =>
    constructor
    · intro r' s' stk' lowW' saved' h
      simp only [stepBytesLowWater] at h
      cases h1 : stepByteLowWater G maxDepth origStk.length (maxDepth + G.pMax + 1) r s stk lowW saved b with
      | none => rw [h1] at h; cases h
      | some quint =>
        rcases quint with ⟨r1, s1, stk1, lw1, sv1⟩
        rw [h1] at h
        have hi1 := (stepByteLowWater_inv G maxDepth (maxDepth + G.pMax + 1) origStk r s stk lowW saved b
                      hLow1 hLow2 hBot hSav hSavLen).1 r1 s1 stk1 lw1 sv1 h1
        rcases hi1 with ⟨a1, a2, a3, a4, a5, a6⟩
        have hi2 := (ih r1 s1 stk1 lw1 sv1 a1 a2 a3 a4 a5).1 r' s' stk' lowW' saved' h
        rcases hi2 with ⟨b1, b2, b3, b4, b5, b6⟩
        exact ⟨b1, b2, b3, b4, b5, by simp only [stepBytes, stepByte, a6]; exact b6⟩
    · intro hNone
      simp only [stepBytesLowWater] at hNone
      cases h1 : stepByteLowWater G maxDepth origStk.length (maxDepth + G.pMax + 1) r s stk lowW saved b with
      | none =>
        have hi1 := (stepByteLowWater_inv G maxDepth (maxDepth + G.pMax + 1) origStk r s stk lowW saved b
                      hLow1 hLow2 hBot hSav hSavLen).2 h1
        simp [stepBytes, stepByte, hi1]
      | some quint =>
        rcases quint with ⟨r1, s1, stk1, lw1, sv1⟩
        rw [h1] at hNone
        have hi1 := (stepByteLowWater_inv G maxDepth (maxDepth + G.pMax + 1) origStk r s stk lowW saved b
                      hLow1 hLow2 hBot hSav hSavLen).1 r1 s1 stk1 lw1 sv1 h1
        rcases hi1 with ⟨a1, a2, a3, a4, a5, a6⟩
        simp only [stepBytes, stepByte, a6]
        exact (ih r1 s1 stk1 lw1 sv1 a1 a2 a3 a4 a5).2 hNone

/-- Exact 5-step `acceptTokenUndo` matching Section 5.1 (routing EOS through the same UndoEntry path with `savedFrames = []`). -/
def acceptTokenUndo (G : PdaGrammar) (V : Vocab) (maxDepth : Nat) (cfg : Config) (tok : Nat) :
    Option (Config × UndoEntry) :=
  if cfg.terminated then none
  else if tok >= V.vocabSize then none
  else if V.isEos tok then
    if canAcceptEof G cfg.rule cfg.state cfg.stack then
      some ({ cfg with terminated := true }, ⟨cfg.rule, cfg.state, cfg.stack.length, false, []⟩)
    else none
  else if V.isSpecial tok || (V.bytesOf tok).isEmpty then none
  else
    match stepBytesLowWater G maxDepth cfg.stack.length cfg.rule cfg.state cfg.stack cfg.stack.length [] (V.bytesOf tok) with
    | none => none
    | some (r', s', stk', _, saved') =>
      some (⟨r', s', stk', false⟩, ⟨cfg.rule, cfg.state, cfg.stack.length, false, saved'⟩)

/-- **Theorem 5 (`low_water_rollback_exact`)**:
    For ANY legal token (including compound push-pop-pop-push tokens and EOS),
    `rollbackOne cfg' entry = cfg` (and `stackEofOk` matches identically), AND `acceptTokenUndo` agrees with `stepToken`! -/
theorem low_water_rollback_exact (G : PdaGrammar) (V : Vocab) (maxDepth : Nat)
    (cfg cfg' : Config) (entry : UndoEntry) (tok : Nat)
    (hAcc : acceptTokenUndo G V maxDepth cfg tok = some (cfg', entry)) :
    stepToken G V maxDepth cfg tok = some cfg' ∧
    rollbackOne cfg' entry = cfg ∧
    stackEofOk G (rollbackOne cfg' entry).stack = stackEofOk G cfg.stack := by
  unfold acceptTokenUndo at hAcc
  by_cases hT : cfg.terminated = true
  · simp [hT] at hAcc
  · have hTf : cfg.terminated = false := by cases h : cfg.terminated <;> simp_all
    simp only [hTf, Bool.false_eq_true, ↓reduceIte] at hAcc
    by_cases hGe : tok ≥ V.vocabSize
    · simp [hGe] at hAcc
    · simp only [hGe, ↓reduceIte] at hAcc
      by_cases hEos : V.isEos tok = true
      · simp only [hEos, ↓reduceIte] at hAcc
        by_cases hEof : canAcceptEof G cfg.rule cfg.state cfg.stack = true
        . simp only [hEof, reduceIte] at hAcc; cases hAcc
          have hRest : rollbackOne { cfg with terminated := true } ⟨cfg.rule, cfg.state, cfg.stack.length, false, []⟩ = cfg := by
            cases cfg with
            | mk r s stk term =>
              simp only at hTf; subst hTf
              simp [rollbackOne, restoreStack]
          refine ⟨by unfold stepToken; simp [hTf, hGe, hEos, hEof], hRest, by rw [hRest]⟩
        · simp [hEof] at hAcc
      · simp only [hEos, Bool.false_eq_true, ↓reduceIte] at hAcc
        by_cases hBad : (V.isSpecial tok || (V.bytesOf tok).isEmpty) = true
        · simp [hBad] at hAcc
        · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hAcc
          cases hLW : stepBytesLowWater G maxDepth cfg.stack.length cfg.rule cfg.state cfg.stack cfg.stack.length [] (V.bytesOf tok) with
          | none => rw [hLW] at hAcc; cases hAcc
          | some quint =>
            rcases quint with ⟨r', s', stk', lowW', saved'⟩
            rw [hLW] at hAcc
            cases hAcc
            have hInv := (stepBytesLowWater_inv G maxDepth cfg.stack cfg.rule cfg.state cfg.stack cfg.stack.length []
                           (V.bytesOf tok) (Nat.le_refl _) (Nat.le_refl _) rfl (by simp) (by simp)).1
                           r' s' stk' lowW' saved' hLW
            rcases hInv with ⟨hL1, hL2, hBot, hSav, hSavLen, hSB⟩
            have hLowEq : cfg.stack.length - saved'.length = lowW' := by omega
            have hRestStk : restoreStack stk' ⟨cfg.rule, cfg.state, cfg.stack.length, false, saved'⟩ = cfg.stack := by
              unfold restoreStack
              simp only [hLowEq, hSav, hBot, List.take_append_drop]
            have hRB : rollbackOne ⟨r', s', stk', false⟩ ⟨cfg.rule, cfg.state, cfg.stack.length, false, saved'⟩ = cfg := by
              cases cfg with
              | mk r s stk term =>
                simp only at hTf hRestStk; subst hTf
                unfold rollbackOne; simp only [hRestStk]
            refine ⟨?_, hRB, by rw [hRB]⟩
            unfold stepToken
            simp only [hTf, hGe, hEos, hBad, Bool.false_eq_true, ↓reduceIte, hSB]

/-! ## 2. Observable Matcher State (`ObsState`), Ring Eviction, & Zero-Mutation on Failure -/

/-- Observable Matcher State (Section 5.1): live `Config` + retained main `journal`
    (list of live `UndoEntry`s together with their exact saved-frame payloads, head = most recent). -/
structure ObsState where
  cfg : Config
  journal : List UndoEntry
  deriving DecidableEq, Repr

/-- Post-success ring eviction: retain at most `maxEntries` entries whose total saved frames `≤ maxFrames`. -/
def evictOldest (maxEntries maxFrames : Nat) (j : List UndoEntry) : List UndoEntry :=
  let rec go (remE remF : Nat) : List UndoEntry -> List UndoEntry
    | [] => []
    | e :: rest =>
      if remE > 0 && e.savedFrames.length ≤ remF then
        e :: go (remE - 1) (remF - e.savedFrames.length) rest
      else
        []
  go maxEntries maxFrames j

/-- Main matcher `acceptToken` with staging + post-success ring eviction (Section 5.1 Steps 1-5). -/
def acceptMain (G : PdaGrammar) (V : Vocab) (maxDepth maxUndo maxFrames : Nat)
    (st : ObsState) (tok : Nat) : Bool × ObsState :=
  match acceptTokenUndo G V maxDepth st.cfg tok with
  | none => (false, st)   -- Staging rollback: ZERO mutation to `st.cfg` OR `st.journal`!
  | some (cfg', entry) =>
    (true, ⟨cfg', evictOldest maxUndo maxFrames (entry :: st.journal)⟩)

/-- **Theorem 5b (`failed_accept_zero_mutation`)**:
    When `acceptMain` rejects a token, `ObsState` (including both `cfg` AND the entire live main `journal`
    with all saved-frame payloads!) is 100% identical to before the call. -/
theorem failed_accept_zero_mutation (G : PdaGrammar) (V : Vocab) (maxDepth maxUndo maxFrames : Nat)
    (st : ObsState) (tok : Nat) (st' : ObsState)
    (hFail : acceptMain G V maxDepth maxUndo maxFrames st tok = (false, st')) :
    st' = st := by
  unfold acceptMain at hFail
  cases hA : acceptTokenUndo G V maxDepth st.cfg tok with
  | none => rw [hA] at hFail; cases hFail; rfl
  | some _ => rw [hA] at hFail; cases hFail

/-- Exact `rollbackK` over `ObsState` (Section 5.1). -/
def rollbackK : Nat -> ObsState -> Option ObsState
  | 0, st => some st
  | k + 1, ⟨cfg, entry :: rest⟩ => rollbackK k ⟨rollbackOne cfg entry, rest⟩
  | _ + 1, ⟨_, []⟩ => none

/-! ## 3. Speculative Draft-Tree Verification & Dry-Run Atomic `commitTreePath` (Section 5.2) -/

/-- Valid topological draft tree: `nodes` of length `N`, each node `(parent : Option Nat, tok : Nat)`
    with topological ordering `parent < u`. -/
structure DraftNode where
  parent : Option Nat
  tok : Nat
  deriving DecidableEq, Repr

/-- Sequential reference evaluation of a token path `[t_0, ..., t_k]` from `cfg`. -/
def stepPath (G : PdaGrammar) (V : Vocab) (maxDepth : Nat) (cfg : Config) : List Nat -> Option Config
  | [] => some cfg
  | t :: ts =>
    match stepToken G V maxDepth cfg t with
    | none => none
    | some cfg' => stepPath G V maxDepth cfg' ts

/-- Extract the root-to-node token path for node `u` in a topological draft tree. -/
def nodePath (tree : List DraftNode) : Nat -> Nat -> List Nat
  | 0, _ => []
  | fuel + 1, u =>
    match tree[u]? with
    | none => []
    | some nd =>
      match nd.parent with
      | none => [nd.tok]
      | some p => nodePath tree fuel p ++ [nd.tok]

/-- **Theorem 6 (`pruned_subtree_soundness`)**:
    If the path through ancestor `u` is illegal (`stepPath cfg pathU = none`),
    then ANY extension `pathU ++ suffix` to any descendant `v` is ALSO illegal in sequential constrained decoding! -/
theorem pruned_subtree_soundness (G : PdaGrammar) (V : Vocab) (maxDepth : Nat)
    (cfg : Config) (pathU suffix : List Nat)
    (hIllegal : stepPath G V maxDepth cfg pathU = none) :
    stepPath G V maxDepth cfg (pathU ++ suffix) = none := by
  induction pathU generalizing cfg with
  | nil => simp [stepPath] at hIllegal
  | cons t ts ih =>
    simp only [List.cons_append, stepPath] at hIllegal ⊢
    cases hSt : stepToken G V maxDepth cfg t with
    | none => rfl
    | some cfg1 =>
      rw [hSt] at hIllegal
      exact ih cfg1 hIllegal

/-- Concrete tree verifier using `acceptTokenUndo` + `rollbackOne` on scratch undo,
    leaving main `ObsState` untouched and returning `(outLegal, outMasks, restoredObsState)`. -/
def verifyNodeScratch (G : PdaGrammar) (V : Vocab) (basePushCap maxDepth : Nat)
    (st : ObsState) (path : List Nat) : Bool × Option (Bitmask V.vocabSize) × ObsState :=
  let rec go (cfg : Config) (scratch : List UndoEntry) : List Nat -> Bool × Option (Bitmask V.vocabSize) × Config
    | [] =>
      let mask := fillBitmaskTwoTier G V basePushCap maxDepth cfg
      -- Unwind all scratch entries back to exact starting `cfg`!
      let cfgRestored := scratch.foldl rollbackOne cfg
      (true, some mask, cfgRestored)
    | t :: ts =>
      match acceptTokenUndo G V maxDepth cfg t with
      | none =>
        let cfgRestored := scratch.foldl rollbackOne cfg
        (false, none, cfgRestored)
      | some (cfg', entry) =>
        go cfg' (entry :: scratch) ts
  let (ok, mask, cfgRestored) := go st.cfg [] path
  (ok, mask, ⟨cfgRestored, st.journal⟩)

/-- **Theorem 7 (`speculative_tree_equivalence`)**:
    For EVERY node path `path` in a draft tree:
    (1) `outLegal` equals `(stepPath cfg path).isSome`,
    (2) whenever `outLegal = true` with sequential post-path state `cfgEnd`, `outMask` is **bit-identical**
        to `fillBitmaskTwoTier G V basePushCap maxDepth cfgEnd`, AND
    (3) the matcher's observable state `ObsState` (`cfg` AND main `journal`) is **restored identically**! -/
theorem speculative_tree_equivalence (G : PdaGrammar) (V : Vocab) (basePushCap maxDepth : Nat)
    (st : ObsState) (path : List Nat) :
    let (ok, mOpt, stRestored) := verifyNodeScratch G V basePushCap maxDepth st path
    ok = (stepPath G V maxDepth st.cfg path).isSome ∧
    (∀ cfgEnd, stepPath G V maxDepth st.cfg path = some cfgEnd ->
      mOpt = some (fillBitmaskTwoTier G V basePushCap maxDepth cfgEnd)) ∧
    stRestored = st := by
  have hGo : ∀ (ts : List Nat) (cfg : Config) (scratch : List UndoEntry) (cfgOrig : Config),
      scratch.foldl rollbackOne cfg = cfgOrig ->
      let (ok, mOpt, cfgR) := verifyNodeScratch.go G V basePushCap maxDepth cfg scratch ts
      ok = (stepPath G V maxDepth cfg ts).isSome ∧
      (∀ cfgEnd, stepPath G V maxDepth cfg ts = some cfgEnd ->
        mOpt = some (fillBitmaskTwoTier G V basePushCap maxDepth cfgEnd)) ∧
      cfgR = cfgOrig := by
    intro ts
    induction ts with
    | nil =>
      intro cfg scratch cfgOrig hFold
      simp only [verifyNodeScratch.go, stepPath, Option.isSome_some, Option.some.injEq]
      refine ⟨trivial, fun cfgEnd hEq => by cases hEq; rfl, hFold⟩
    | cons t rest ih =>
      intro cfg scratch cfgOrig hFold
      simp only [verifyNodeScratch.go, stepPath]
      cases hAcc : acceptTokenUndo G V maxDepth cfg t with
      | none =>
        have hStNone : stepToken G V maxDepth cfg t = none := by
          unfold acceptTokenUndo at hAcc
          unfold stepToken
          by_cases hT : cfg.terminated = true
          · simp [hT]
          · have hTf : cfg.terminated = false := by cases h : cfg.terminated <;> simp_all
            simp only [hTf, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
            by_cases hGe : t ≥ V.vocabSize
            · simp [hGe]
            · simp only [hGe, ↓reduceIte] at hAcc ⊢
              by_cases hEos : V.isEos t = true
              · simp only [hEos, ↓reduceIte] at hAcc ⊢
                by_cases hEof : canAcceptEof G cfg.rule cfg.state cfg.stack = true
                · simp [hEof] at hAcc
                · simp [hEof]
              · simp only [hEos, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
                by_cases hBad : (V.isSpecial t || (V.bytesOf t).isEmpty) = true
                · simp [hBad]
                · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
                  cases hLW : stepBytesLowWater G maxDepth cfg.stack.length cfg.rule cfg.state cfg.stack cfg.stack.length [] (V.bytesOf t) with
                  | some _ => rw [hLW] at hAcc; cases hAcc
                  | none =>
                    have hSB := (stepBytesLowWater_inv G maxDepth cfg.stack cfg.rule cfg.state cfg.stack cfg.stack.length []
                                  (V.bytesOf t) (Nat.le_refl _) (Nat.le_refl _) rfl (by simp) (by simp)).2 hLW
                    simp [hSB]
        simp only [hStNone, Option.isSome_none, hFold, true_and, and_true]
        intro cfgEnd hC; cases hC
      | some pair =>
        rcases pair with ⟨cfg1, entry⟩
        have hExact := low_water_rollback_exact G V maxDepth cfg cfg1 entry t hAcc
        rw [hExact.1]
        have hFold' : (entry :: scratch).foldl rollbackOne cfg1 = cfgOrig := by
          simp only [List.foldl_cons, hExact.2.1, hFold]
        exact ih cfg1 (entry :: scratch) cfgOrig hFold'
  have hRes := hGo path st.cfg [] st.cfg rfl
  rcases hRes with ⟨h1, h2, h3⟩
  unfold verifyNodeScratch
  simp only []
  refine ⟨h1, h2, ?_⟩
  cases st; simp only [h3]

/-- Sequential main-matcher execution of a token path (reference for `commit_tree_path_equiv`). -/
def acceptMainPath (G : PdaGrammar) (V : Vocab) (maxDepth maxUndo maxFrames : Nat) :
    ObsState -> List Nat -> Bool × ObsState
  | st, [] => (true, st)
  | st, t :: ts =>
    match acceptMain G V maxDepth maxUndo maxFrames st t with
    | (false, st') => (false, st')
    | (true, st1) => acceptMainPath G V maxDepth maxUndo maxFrames st1 ts

/-- Dry-run atomic `commitTreePath` (Section 5.2):
    Phase 1 validates the entire path on scratch undo (`verifyNodeScratch`);
    Phase 2 commits into `acceptMainPath` ONLY if Phase 1 succeeds, else returns `(false, st)` with ZERO mutation! -/
def commitTreePath (G : PdaGrammar) (V : Vocab) (basePushCap maxDepth maxUndo maxFrames : Nat)
    (st : ObsState) (path : List Nat) : Bool × ObsState :=
  let (ok, _, stRestored) := verifyNodeScratch G V basePushCap maxDepth st path
  if ok then
    acceptMainPath G V maxDepth maxUndo maxFrames stRestored path
  else
    (false, stRestored)

/-- **Theorem 8 (`commit_tree_path_equiv`)**:
    (1) If `path` is valid (`stepPath st.cfg path = some cfgEnd`), `commitTreePath` succeeds and produces
        the EXACT same `ObsState` (including ring eviction & live journal) as sequential `acceptMainPath`, AND
    (2) If `path` contains ANY illegal token (`stepPath st.cfg path = none`), `commitTreePath` fails and
        preserves `st` (`ObsState` including live main journal) 100% unchanged! -/
theorem commit_tree_path_equiv (G : PdaGrammar) (V : Vocab) (basePushCap maxDepth maxUndo maxFrames : Nat)
    (st : ObsState) (path : List Nat) :
    (∀ cfgEnd, stepPath G V maxDepth st.cfg path = some cfgEnd ->
      commitTreePath G V basePushCap maxDepth maxUndo maxFrames st path =
        acceptMainPath G V maxDepth maxUndo maxFrames st path ∧
      (commitTreePath G V basePushCap maxDepth maxUndo maxFrames st path).1 = true ∧
      (commitTreePath G V basePushCap maxDepth maxUndo maxFrames st path).2.cfg = cfgEnd) ∧
    (stepPath G V maxDepth st.cfg path = none ->
      commitTreePath G V basePushCap maxDepth maxUndo maxFrames st path = (false, st)) := by
  have hV := speculative_tree_equivalence G V basePushCap maxDepth st path
  have hReplay : ∀ st0 ts cfgEnd,
      stepPath G V maxDepth st0.cfg ts = some cfgEnd ->
      (acceptMainPath G V maxDepth maxUndo maxFrames st0 ts).1 = true ∧
      (acceptMainPath G V maxDepth maxUndo maxFrames st0 ts).2.cfg = cfgEnd := by
    intro st0 ts
    induction ts generalizing st0 with
    | nil =>
      intro cfgEnd h; simp only [stepPath, Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl⟩
    | cons t rest ih =>
      intro cfgEnd h; simp only [stepPath] at h
      cases hSt : stepToken G V maxDepth st0.cfg t with
      | none => rw [hSt] at h; cases h
      | some cfg1 =>
        rw [hSt] at h
        have hAccSome : ∃ entry, acceptTokenUndo G V maxDepth st0.cfg t = some (cfg1, entry) := by
          cases hA : acceptTokenUndo G V maxDepth st0.cfg t with
          | some pair =>
            have hEx := low_water_rollback_exact G V maxDepth st0.cfg pair.1 pair.2 t hA
            rw [hEx.1] at hSt; cases hSt; exact ⟨pair.2, rfl⟩
          | none =>
            exfalso
            -- Contradicts `hSt : stepToken ... = some cfg1`!
            unfold acceptTokenUndo at hA; unfold stepToken at hSt
            by_cases hT : st0.cfg.terminated = true
            · simp [hT] at hSt
            · have hTf : st0.cfg.terminated = false := by cases hx : st0.cfg.terminated <;> simp_all
              simp only [hTf, Bool.false_eq_true, ↓reduceIte] at hA hSt
              by_cases hGe : t ≥ V.vocabSize
              · simp [hGe] at hSt
              · simp only [hGe, ↓reduceIte] at hA hSt
                by_cases hEos : V.isEos t = true
                · simp only [hEos, ↓reduceIte] at hA hSt
                  by_cases hEof : canAcceptEof G st0.cfg.rule st0.cfg.state st0.cfg.stack = true
                  · simp [hEof] at hA
                  · simp [hEof] at hSt
                · simp only [hEos, Bool.false_eq_true, ↓reduceIte] at hA hSt
                  by_cases hBad : (V.isSpecial t || (V.bytesOf t).isEmpty) = true
                  · simp [hBad] at hSt
                  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hA hSt
                    cases hLW : stepBytesLowWater G maxDepth st0.cfg.stack.length st0.cfg.rule st0.cfg.state st0.cfg.stack st0.cfg.stack.length [] (V.bytesOf t) with
                    | some _ => rw [hLW] at hA; cases hA
                    | none =>
                      have hSB := (stepBytesLowWater_inv G maxDepth st0.cfg.stack st0.cfg.rule st0.cfg.state st0.cfg.stack st0.cfg.stack.length []
                                    (V.bytesOf t) (Nat.le_refl _) (Nat.le_refl _) rfl (by simp) (by simp)).2 hLW
                      simp [hSB] at hSt
        rcases hAccSome with ⟨entry, hAcc⟩
        unfold acceptMainPath acceptMain
        simp only [hAcc]
        exact ih ⟨cfg1, evictOldest maxUndo maxFrames (entry :: st0.journal)⟩ cfgEnd h
  unfold commitTreePath verifyNodeScratch
  rcases hV with ⟨hOk, _, hRest⟩
  constructor
  · intro cfgEnd hP
    have hOkT : (verifyNodeScratch.go G V basePushCap maxDepth st.cfg [] path).1 = true := by
      rw [hOk, hP]; rfl
    simp only [hOkT, ↓reduceIte, hRest]
    have hR := hReplay st path cfgEnd hP
    exact ⟨trivial, hR.1, hR.2⟩
  · intro hNone
    have hOkF : (verifyNodeScratch.go G V basePushCap maxDepth st.cfg [] path).1 = false := by
      rw [hOk, hNone]; rfl
    simp only [hOkF, Bool.false_eq_true, ↓reduceIte, hRest]

end AlienFSM
