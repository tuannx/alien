/-
  AlienFSM/Spec.lean
  Formal Operational Semantics of AlienFSM's Non-Callable-Root Byte-Level DPDA,
  Fuel Sufficiency Proof, O(1) Recursive EOF Closure (`stack_eof_ok`),
  and RFC 3629 8-State Multi-Byte UTF-8 Split-Token Soundness & Completeness.
  Lean 4.36.0 -- 0 sorry, 0 custom axioms, 0 native_decide.
-/

namespace AlienFSM

abbrev RuleId := Nat
abbrev StateId := Nat
abbrev Byte := UInt8

/-- Packed DPDA action matching Section 2.1 of ALIEN-FSM-DESIGN.md. -/
inductive Action where
  | dead : Action
  | shift (nextState : StateId) : Action
  | push (targetRule : RuleId) (retState : StateId) : Action
  | shiftPush (targetRule : RuleId) (retState : StateId) : Action
  | pop : Action
  deriving DecidableEq, Repr

/-- Caller stack frame `(callerRule, returnState)`. -/
structure StackFrame where
  rule : RuleId
  retState : StateId
  deriving DecidableEq, Repr

/-- Byte-level Deterministic Pushdown Automaton with Sub-Rule DFAs. -/
structure PdaGrammar where
  numRules : Nat
  numStates : RuleId -> Nat
  startState : RuleId -> StateId
  isAccept : RuleId -> StateId -> Bool
  trans : RuleId -> StateId -> Byte -> Action
  pushRank : RuleId -> StateId -> Nat
  pMax : Nat

/-- Compile-time / load-time DPDA invariants checked by `alien_fsm_validate_grammar`. -/
structure ValidGrammar (G : PdaGrammar) : Prop where
  hasRoot : G.numRules > 0
  startInBounds : ∀ r, r < G.numRules -> G.startState r < G.numStates r
  /-- Non-nullable callable rules (`r >= 1`). -/
  calleeNonNullable : ∀ r, 1 ≤ r -> r < G.numRules -> G.isAccept r (G.startState r) = false
  /-- Non-callable synthetic root `rule 0`: every PUSH/SHIFT_PUSH targets `r >= 1`. -/
  pushTargetsValid : ∀ r s b target ret,
    G.trans r s b = Action.push target ret ∨ G.trans r s b = Action.shiftPush target ret ->
    1 ≤ target ∧ target < G.numRules ∧ ret < G.numStates r
  /-- Root `rule 0` never emits `ACT_POP`; every `ACT_POP` sits strictly on an accepting callable state. -/
  popPlacement : ∀ r s b,
    G.trans r s b = Action.pop ->
    1 ≤ r ∧ G.isAccept r s = true
  /-- Acyclic `ACT_PUSH` DAG ranked by `pushRank` bounded by `pMax`. -/
  pushRankBound : ∀ r s, G.pushRank r s ≤ G.pMax
  pushRankDec : ∀ r s b target ret,
    G.trans r s b = Action.push target ret ->
    G.pushRank target (G.startState target) < G.pushRank r s

/-- Runtime DPDA configuration. Stack head = top of stack (LIFO). -/
structure Config where
  rule : RuleId
  state : StateId
  stack : List StackFrame
  terminated : Bool
  deriving DecidableEq, Repr

/-- Exact recursive EOF closure: current state accepts and every stacked caller return state accepts. -/
def canAcceptEof (G : PdaGrammar) (r : RuleId) (s : StateId) : List StackFrame -> Bool
  | [] => G.isAccept r s
  | f :: rest => G.isAccept r s && canAcceptEof G f.rule f.retState rest

/-- O(1) stack-parallel boolean summary (`stack_eof_ok[sp]`). -/
def stackEofOk (G : PdaGrammar) : List StackFrame -> Bool
  | [] => true
  | f :: rest => G.isAccept f.rule f.retState && stackEofOk G rest

theorem stackEofOk_push (G : PdaGrammar) (f : StackFrame) (stk : List StackFrame) :
    stackEofOk G (f :: stk) = (G.isAccept f.rule f.retState && stackEofOk G stk) := rfl

theorem canAcceptEof_eq_stackEofOk (G : PdaGrammar) (r : RuleId) (s : StateId) (stk : List StackFrame) :
    canAcceptEof G r s stk = (G.isAccept r s && stackEofOk G stk) := by
  induction stk generalizing r s with
  | nil =>
    simp [canAcceptEof, stackEofOk]
  | cons f rest ih =>
    simp [canAcceptEof, stackEofOk, ih]

/-- Fuel-guarded single-byte DPDA transition matching Section 2.2. -/
def stepByteFuel (G : PdaGrammar) (maxDepth : Nat) : Nat -> RuleId -> StateId -> List StackFrame -> Byte -> Option (RuleId × StateId × List StackFrame)
  | 0, _, _, _, _ => none
  | fuel + 1, r, s, stk, b =>
    match G.trans r s b with
    | Action.dead => none
    | Action.shift ns => some (r, ns, stk)
    | Action.push target ret =>
      if stk.length < maxDepth then
        stepByteFuel G maxDepth fuel target (G.startState target) (⟨r, ret⟩ :: stk) b
      else
        none
    | Action.shiftPush target ret =>
      if stk.length < maxDepth then
        some (target, G.startState target, ⟨r, ret⟩ :: stk)
      else
        none
    | Action.pop =>
      match stk with
      | [] => none
      | f :: rest => stepByteFuel G maxDepth fuel f.rule f.retState rest b

/-- Exact fuel budget `maxDepth + G.pMax + 1` from Section 2.2. -/
def stepByte (G : PdaGrammar) (maxDepth : Nat) (r : RuleId) (s : StateId) (stk : List StackFrame) (b : Byte) :
    Option (RuleId × StateId × List StackFrame) :=
  stepByteFuel G maxDepth (maxDepth + G.pMax + 1) r s stk b

/-- Helper: once inside a non-accepting state (such as after any `ACT_PUSH`), only `ACT_PUSH` + terminal can run,
    requiring at most `G.pushRank r s + 1` dispatches. -/
theorem stepByteFuel_pushPhase_eq (G : PdaGrammar) (hG : ValidGrammar G) (maxDepth : Nat)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (b : Byte)
    (hNonAcc : G.isAccept r s = false)
    (f1 f2 : Nat)
    (hf1 : G.pushRank r s + 1 ≤ f1) (hf2 : G.pushRank r s + 1 ≤ f2) :
    stepByteFuel G maxDepth f1 r s stk b = stepByteFuel G maxDepth f2 r s stk b := by
  have hAux : ∀ k, ∀ r s stk, G.pushRank r s ≤ k -> G.isAccept r s = false ->
      ∀ f1 f2, k + 1 ≤ f1 -> k + 1 ≤ f2 ->
      stepByteFuel G maxDepth f1 r s stk b = stepByteFuel G maxDepth f2 r s stk b := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro r s stk hRank hNA f1 f2 hf1 hf2
      cases f1 <;> cases f2 <;> try omega
      rename_i f1' f2'
      simp only [stepByteFuel]
      cases hT : G.trans r s b with
      | push target ret =>
        have hDec := hG.pushRankDec r s b target ret hT
        have hTgt := hG.pushTargetsValid r s b target ret (Or.inl hT)
        have hNA' := hG.calleeNonNullable target hTgt.1 hTgt.2.1
        simp only []
        split
        . exact ih _ (by omega) target _ _ (Nat.le_refl _) hNA' f1' f2' (by omega) (by omega)
        . rfl
      | pop =>
        have hPop := hG.popPlacement r s b hT
        rw [hNA] at hPop
        cases hPop.2
      | _ => rfl
  exact hAux (G.pushRank r s) r s stk (Nat.le_refl _) hNonAcc f1 f2 hf1 hf2

/-- Theorem (Fuel Sufficiency): For ANY `ValidGrammar`, `stk.length + G.pMax + 1` dispatches are sufficient;
    adding arbitrary extra fuel produces the EXACT same result (the pre-dispatch `fuel == 0` guard is unreachable!). -/
theorem stepByte_fuel_sufficient (G : PdaGrammar) (hG : ValidGrammar G) (maxDepth : Nat)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (b : Byte)
    (f1 f2 : Nat)
    (hf1 : stk.length + G.pMax + 1 ≤ f1)
    (hf2 : stk.length + G.pMax + 1 ≤ f2) :
    stepByteFuel G maxDepth f1 r s stk b = stepByteFuel G maxDepth f2 r s stk b := by
  induction stk generalizing r s f1 f2 with
  | nil =>
    cases f1 <;> cases f2 <;> try omega
    rename_i f1' f2'
    simp only [stepByteFuel]
    cases hT : G.trans r s b with
    | push target ret =>
      have hTgt := hG.pushTargetsValid r s b target ret (Or.inl hT)
      have hDec := hG.pushRankDec r s b target ret hT
      have hBnd := hG.pushRankBound r s
      simp only [List.length_nil] at hf1 hf2
      simp only []
      split
      . exact stepByteFuel_pushPhase_eq G hG maxDepth target (G.startState target) [StackFrame.mk r ret] b
          (hG.calleeNonNullable target hTgt.1 hTgt.2.1) f1' f2' (by omega) (by omega)
      . rfl
    | _ => rfl
  | cons f rest ih =>
    cases f1 <;> cases f2 <;> try omega
    rename_i f1' f2'
    simp only [List.length_cons] at hf1 hf2
    simp only [stepByteFuel]
    cases hT : G.trans r s b with
    | pop => exact ih f.rule f.retState f1' f2' (by omega) (by omega)
    | push target ret =>
      have hTgt := hG.pushTargetsValid r s b target ret (Or.inl hT)
      have hDec := hG.pushRankDec r s b target ret hT
      have hBnd := hG.pushRankBound r s
      simp only []
      split
      . exact stepByteFuel_pushPhase_eq G hG maxDepth target (G.startState target) (StackFrame.mk r ret :: f :: rest)
          b (hG.calleeNonNullable target hTgt.1 hTgt.2.1) f1' f2' (by omega) (by omega)
      . rfl
    | _ => rfl

/-- Multi-byte DPDA transition over a byte list. -/
def stepBytes (G : PdaGrammar) (maxDepth : Nat) (r : RuleId) (s : StateId) (stk : List StackFrame) :
    List Byte -> Option (RuleId × StateId × List StackFrame)
  | [] => some (r, s, stk)
  | b :: bs =>
    match stepByte G maxDepth r s stk b with
    | none => none
    | some (r', s', stk') => stepBytes G maxDepth r' s' stk' bs

theorem stepBytes_append (G : PdaGrammar) (maxDepth : Nat) (r : RuleId) (s : StateId)
    (stk : List StackFrame) (xs ys : List Byte) :
    stepBytes G maxDepth r s stk (xs ++ ys) =
      match stepBytes G maxDepth r s stk xs with
      | none => none
      | some (r', s', stk') => stepBytes G maxDepth r' s' stk' ys := by
  induction xs generalizing r s stk with
  | nil => simp [stepBytes]
  | cons b bs ih =>
    simp only [List.cons_append, stepBytes]
    cases stepByte G maxDepth r s stk b with
    | none => rfl
    | some res => exact ih res.1 res.2.1 res.2.2

/-- Language accepted by `G` under depth bound `maxDepth`. -/
def InLanguage (G : PdaGrammar) (maxDepth : Nat) (bs : List Byte) : Prop :=
  ∃ r s stk,
    stepBytes G maxDepth 0 (G.startState 0) [] bs = some (r, s, stk) ∧
    canAcceptEof G r s stk = true

/-- Concatenative byte-level BPE Vocabulary matching Section 2.4 & Section 3.1. -/
structure Vocab where
  vocabSize : Nat
  bytesOf : Nat -> List Byte
  isEos : Nat -> Bool
  isSpecial : Nat -> Bool

/-- Exact 1-step bounded-DPDA token transition (matching Section 5.1 Steps 1-4). -/
def stepToken (G : PdaGrammar) (V : Vocab) (maxDepth : Nat) (cfg : Config) (tok : Nat) : Option Config :=
  if cfg.terminated then none
  else if tok >= V.vocabSize then none
  else if V.isEos tok then
    if canAcceptEof G cfg.rule cfg.state cfg.stack then
      some { cfg with terminated := true }
    else
      none
  else if V.isSpecial tok || (V.bytesOf tok).isEmpty then
    none
  else
    match stepBytes G maxDepth cfg.rule cfg.state cfg.stack (V.bytesOf tok) with
    | none => none
    | some (r', s', stk') => some ⟨r', s', stk', false⟩

/-- Exact definition of `TokenLegal` (Section 2.2). -/
def TokenLegal (G : PdaGrammar) (V : Vocab) (maxDepth : Nat) (cfg : Config) (tok : Nat) : Prop :=
  (stepToken G V maxDepth cfg tok).isSome = true

/-- Concatenated output bytes of a token trace (EOS contributes 0 bytes). -/
def traceBytes (V : Vocab) : List Nat -> List Byte
  | [] => []
  | t :: ts => (if V.isEos t then [] else V.bytesOf t) ++ traceBytes V ts

/-! ## RFC 3629 8-State Multi-Byte UTF-8 Split-Token DFA -/

/-- Exact 8 states of AlienFSM's RFC 3629 UTF-8 byte DFA (Section 2.4). -/
inductive Utf8State where
  | start
  | c1
  | e0_c2
  | c2
  | ed_c2
  | f0_c3
  | c3
  | f4_c3
  deriving DecidableEq, Repr

def isContNat (n : Nat) : Bool := decide (0x80 ≤ n ∧ n ≤ 0xBF)

def utf8Step (st : Utf8State) (b : Byte) : Option Utf8State :=
  let n := b.toNat
  match st with
  | .start =>
    if n ≤ 0x7F then some .start
    else if 0xC2 ≤ n ∧ n ≤ 0xDF then some .c1
    else if n = 0xE0 then some .e0_c2
    else if (0xE1 ≤ n ∧ n ≤ 0xEC) ∨ (0xEE ≤ n ∧ n ≤ 0xEF) then some .c2
    else if n = 0xED then some .ed_c2
    else if n = 0xF0 then some .f0_c3
    else if 0xF1 ≤ n ∧ n ≤ 0xF3 then some .c3
    else if n = 0xF4 then some .f4_c3
    else none
  | .c1 => if isContNat n then some .start else none
  | .e0_c2 => if 0xA0 ≤ n ∧ n ≤ 0xBF then some .c1 else none
  | .c2 => if isContNat n then some .c1 else none
  | .ed_c2 => if 0x80 ≤ n ∧ n ≤ 0x9F then some .c1 else none
  | .f0_c3 => if 0x90 ≤ n ∧ n ≤ 0xBF then some .c2 else none
  | .c3 => if isContNat n then some .c2 else none
  | .f4_c3 => if 0x80 ≤ n ∧ n ≤ 0x8F then some .c2 else none

def utf8Run (st : Utf8State) : List Byte -> Option Utf8State
  | [] => some st
  | b :: bs =>
    match utf8Step st b with
    | none => none
    | some st' => utf8Run st' bs

/-- Independent RFC 3629 specification of a valid UTF-8 scalar byte sequence. -/
inductive ValidUtf8Scalar : List Byte -> Prop where
  | one (b : Byte) : b.toNat ≤ 0x7F -> ValidUtf8Scalar [b]
  | two (b1 b2 : Byte) :
      (0xC2 ≤ b1.toNat ∧ b1.toNat ≤ 0xDF) -> (0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF) ->
      ValidUtf8Scalar [b1, b2]
  | threeE0 (b1 b2 b3 : Byte) :
      b1.toNat = 0xE0 -> (0xA0 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF) -> (0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF) ->
      ValidUtf8Scalar [b1, b2, b3]
  | threeMid (b1 b2 b3 : Byte) :
      ((0xE1 ≤ b1.toNat ∧ b1.toNat ≤ 0xEC) ∨ (0xEE ≤ b1.toNat ∧ b1.toNat ≤ 0xEF)) ->
      (0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF) -> (0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF) ->
      ValidUtf8Scalar [b1, b2, b3]
  | threeED (b1 b2 b3 : Byte) :
      b1.toNat = 0xED -> (0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0x9F) -> (0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF) ->
      ValidUtf8Scalar [b1, b2, b3]
  | fourF0 (b1 b2 b3 b4 : Byte) :
      b1.toNat = 0xF0 -> (0x90 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF) ->
      (0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF) -> (0x80 ≤ b4.toNat ∧ b4.toNat ≤ 0xBF) ->
      ValidUtf8Scalar [b1, b2, b3, b4]
  | fourMid (b1 b2 b3 b4 : Byte) :
      (0xF1 ≤ b1.toNat ∧ b1.toNat ≤ 0xF3) ->
      (0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF) -> (0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF) ->
      (0x80 ≤ b4.toNat ∧ b4.toNat ≤ 0xBF) -> ValidUtf8Scalar [b1, b2, b3, b4]
  | fourF4 (b1 b2 b3 b4 : Byte) :
      b1.toNat = 0xF4 -> (0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0x8F) ->
      (0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF) -> (0x80 ≤ b4.toNat ∧ b4.toNat ≤ 0xBF) ->
      ValidUtf8Scalar [b1, b2, b3, b4]

inductive ValidUtf8Bytes : List Byte -> Prop where
  | nil : ValidUtf8Bytes []
  | cons (sc rest : List Byte) : ValidUtf8Scalar sc -> ValidUtf8Bytes rest -> ValidUtf8Bytes (sc ++ rest)

theorem utf8Run_append (st : Utf8State) (xs ys : List Byte) :
    utf8Run st (xs ++ ys) =
      match utf8Run st xs with
      | none => none
      | some st' => utf8Run st' ys := by
  induction xs generalizing st with
  | nil => simp [utf8Run]
  | cons b bs ih =>
    simp only [List.cons_append, utf8Run]
    cases utf8Step st b with
    | none => rfl
    | some st' => exact ih st'

/-- Split-token composition theorem: running the UTF-8 byte DFA across two BPE tokens
    is identical to running it on their concatenated raw bytes. -/
theorem utf8_split_token_composition (st : Utf8State) (tok1 tok2 : List Byte) :
    utf8Run st (tok1 ++ tok2) =
      match utf8Run st tok1 with
      | none => none
      | some st' => utf8Run st' tok2 :=
  utf8Run_append st tok1 tok2

theorem utf8_scalar_run (sc : List Byte) (h : ValidUtf8Scalar sc) :
    utf8Run .start sc = some .start := by
  cases h with
  | one b h1 =>
    simp [utf8Run, utf8Step, h1]
  | two b1 b2 h1 h2 =>
    have : ¬ (b1.toNat ≤ 0x7F) := by omega
    simp [utf8Run, utf8Step, isContNat, this, h1.1, h1.2, h2.1, h2.2]
  | threeE0 b1 b2 b3 h1 h2 h3 =>
    simp [utf8Run, utf8Step, isContNat, h1, h2.1, h2.2, h3.1, h3.2]
  | threeMid b1 b2 b3 h1 h2 h3 =>
    have hgt1 : ¬ (b1.toNat ≤ 0x7F) := by omega
    have hgt2 : ¬ (0xC2 ≤ b1.toNat ∧ b1.toNat ≤ 0xDF) := by omega
    have hne : b1.toNat ≠ 0xE0 := by omega
    simp [utf8Run, utf8Step, isContNat, hgt1, hgt2, hne, h1, h2.1, h2.2, h3.1, h3.2]
  | threeED b1 b2 b3 h1 h2 h3 =>
    simp [utf8Run, utf8Step, isContNat, h1, h2.1, h2.2, h3.1, h3.2]
  | fourF0 b1 b2 b3 b4 h1 h2 h3 h4 =>
    simp [utf8Run, utf8Step, isContNat, h1, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  | fourMid b1 b2 b3 b4 h1 h2 h3 h4 =>
    have hgt1 : ¬ (b1.toNat ≤ 0x7F) := by omega
    have hgt2 : ¬ (0xC2 ≤ b1.toNat ∧ b1.toNat ≤ 0xDF) := by omega
    have hneE0 : b1.toNat ≠ 0xE0 := by omega
    have hnotMid : ¬ ((0xE1 ≤ b1.toNat ∧ b1.toNat ≤ 0xEC) ∨ (0xEE ≤ b1.toNat ∧ b1.toNat ≤ 0xEF)) := by omega
    have hneED : b1.toNat ≠ 0xED := by omega
    have hneF0 : b1.toNat ≠ 0xF0 := by omega
    simp [utf8Run, utf8Step, isContNat, hgt1, hgt2, hneE0, hnotMid, hneED, hneF0, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  | fourF4 b1 b2 b3 b4 h1 h2 h3 h4 =>
    simp [utf8Run, utf8Step, isContNat, h1, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- Completeness of the 8-state UTF-8 byte DFA for `ValidUtf8Bytes`. -/
theorem utf8_dfa_complete (bs : List Byte) (h : ValidUtf8Bytes bs) :
    utf8Run .start bs = some .start := by
  induction h with
  | nil => rfl
  | cons sc rest hsc _ ih =>
    rw [utf8Run_append, utf8_scalar_run sc hsc]
    exact ih

/-- Helper: extract continuation steps cleanly from `utf8Run`. -/
private theorem utf8Run_c1_inv (bs : List Byte) (h : utf8Run .c1 bs = some .start) :
    ∃ b rest, bs = b :: rest ∧ (0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF) ∧ utf8Run .start rest = some .start := by
  cases bs with
  | nil => simp [utf8Run] at h
  | cons b rest =>
    simp only [utf8Run, utf8Step, isContNat] at h
    by_cases hc : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF
    · simp [hc] at h; exact ⟨b, rest, rfl, hc, h⟩
    · simp [hc] at h

private theorem utf8Run_c2_inv (bs : List Byte) (h : utf8Run .c2 bs = some .start) :
    ∃ b2 b3 rest, bs = b2 :: b3 :: rest ∧
      (0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF) ∧ (0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF) ∧
      utf8Run .start rest = some .start := by
  cases bs with
  | nil => simp [utf8Run] at h
  | cons b2 rest1 =>
    simp only [utf8Run, utf8Step, isContNat] at h
    by_cases hc2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF
    · simp [hc2] at h
      rcases utf8Run_c1_inv rest1 h with ⟨b3, rest2, rfl, hc3, hrun⟩
      exact ⟨b2, b3, rest2, rfl, hc2, hc3, hrun⟩
    · simp [hc2] at h

/-- Soundness of the 8-state UTF-8 byte DFA for `ValidUtf8Bytes`. -/
theorem utf8_dfa_sound (bs : List Byte) :
    utf8Run .start bs = some .start -> ValidUtf8Bytes bs := by
  have hAux : ∀ n bs, bs.length ≤ n -> utf8Run .start bs = some .start -> ValidUtf8Bytes bs := by
    intro n
    induction n with
    | zero =>
      intro bs hlen _
      cases bs with
      | nil => exact ValidUtf8Bytes.nil
      | cons _ _ => simp at hlen
    | succ n' ih =>
      intro bs hlen hrun
      cases bs with
      | nil => exact ValidUtf8Bytes.nil
      | cons b1 rest =>
        simp only [utf8Run, utf8Step] at hrun
        by_cases h1 : b1.toNat ≤ 0x7F
        · simp [h1] at hrun
          exact ValidUtf8Bytes.cons [b1] rest (ValidUtf8Scalar.one b1 h1) (ih rest (by simp at hlen; omega) hrun)
        · simp only [h1, ↓reduceIte] at hrun
          by_cases h2 : 0xC2 ≤ b1.toNat ∧ b1.toNat ≤ 0xDF
          . simp only [h2] at hrun
            rcases utf8Run_c1_inv rest hrun with ⟨b2, rest2, rfl, hc2, hrun2⟩
            exact ValidUtf8Bytes.cons [b1, b2] rest2 (ValidUtf8Scalar.two b1 b2 h2 hc2) (ih rest2 (by simp at hlen; omega) hrun2)
          · simp only [h2, ↓reduceIte] at hrun
            by_cases hE0 : b1.toNat = 0xE0
            · simp only [hE0, ↓reduceIte] at hrun
              cases rest with
              | nil => simp [utf8Run] at hrun
              | cons b2 rest1 =>
                simp only [utf8Run, utf8Step] at hrun
                by_cases hc2 : 0xA0 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF
                . simp only [hc2] at hrun
                  rcases utf8Run_c1_inv rest1 hrun with ⟨b3, rest2, rfl, hc3, hrun2⟩
                  exact ValidUtf8Bytes.cons [b1, b2, b3] rest2 (ValidUtf8Scalar.threeE0 b1 b2 b3 hE0 hc2 hc3) (ih rest2 (by simp at hlen; omega) hrun2)
                · simp [hc2] at hrun
            · simp only [hE0, ↓reduceIte] at hrun
              by_cases hMid : (0xE1 ≤ b1.toNat ∧ b1.toNat ≤ 0xEC) ∨ (0xEE ≤ b1.toNat ∧ b1.toNat ≤ 0xEF)
              · simp only [hMid, ↓reduceIte] at hrun
                rcases utf8Run_c2_inv rest hrun with ⟨b2, b3, rest2, rfl, hc2, hc3, hrun2⟩
                exact ValidUtf8Bytes.cons [b1, b2, b3] rest2 (ValidUtf8Scalar.threeMid b1 b2 b3 hMid hc2 hc3) (ih rest2 (by simp at hlen; omega) hrun2)
              · simp only [hMid, ↓reduceIte] at hrun
                by_cases hED : b1.toNat = 0xED
                · simp only [hED, ↓reduceIte] at hrun
                  cases rest with
                  | nil => simp [utf8Run] at hrun
                  | cons b2 rest1 =>
                    simp only [utf8Run, utf8Step] at hrun
                    by_cases hc2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0x9F
                    . simp only [hc2] at hrun
                      rcases utf8Run_c1_inv rest1 hrun with ⟨b3, rest2, rfl, hc3, hrun2⟩
                      exact ValidUtf8Bytes.cons [b1, b2, b3] rest2 (ValidUtf8Scalar.threeED b1 b2 b3 hED hc2 hc3) (ih rest2 (by simp at hlen; omega) hrun2)
                    · simp [hc2] at hrun
                · simp only [hED, ↓reduceIte] at hrun
                  by_cases hF0 : b1.toNat = 0xF0
                  · simp only [hF0, ↓reduceIte] at hrun
                    cases rest with
                    | nil => simp [utf8Run] at hrun
                    | cons b2 rest1 =>
                      simp only [utf8Run, utf8Step] at hrun
                      by_cases hc2 : 0x90 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF
                      . simp only [hc2] at hrun
                        rcases utf8Run_c2_inv rest1 hrun with ⟨b3, b4, rest2, rfl, hc3, hc4, hrun2⟩
                        exact ValidUtf8Bytes.cons [b1, b2, b3, b4] rest2 (ValidUtf8Scalar.fourF0 b1 b2 b3 b4 hF0 hc2 hc3 hc4) (ih rest2 (by simp at hlen; omega) hrun2)
                      · simp [hc2] at hrun
                  · simp only [hF0, ↓reduceIte] at hrun
                    by_cases hF1 : 0xF1 ≤ b1.toNat ∧ b1.toNat ≤ 0xF3
                    . simp only [hF1] at hrun
                      cases rest with
                      | nil => simp [utf8Run] at hrun
                      | cons b2 rest1 =>
                        simp only [utf8Run, utf8Step, isContNat] at hrun
                        by_cases hc2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF
                        . simp only [hc2] at hrun
                          rcases utf8Run_c2_inv rest1 hrun with ⟨b3, b4, rest2, rfl, hc3, hc4, hrun2⟩
                          exact ValidUtf8Bytes.cons [b1, b2, b3, b4] rest2 (ValidUtf8Scalar.fourMid b1 b2 b3 b4 hF1 hc2 hc3 hc4) (ih rest2 (by simp at hlen; omega) hrun2)
                        · simp [hc2] at hrun
                    · simp only [hF1, ↓reduceIte] at hrun
                      by_cases hF4 : b1.toNat = 0xF4
                      · simp only [hF4, ↓reduceIte] at hrun
                        cases rest with
                        | nil => simp [utf8Run] at hrun
                        | cons b2 rest1 =>
                          simp only [utf8Run, utf8Step] at hrun
                          by_cases hc2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0x8F
                          . simp only [hc2] at hrun
                            rcases utf8Run_c2_inv rest1 hrun with ⟨b3, b4, rest2, rfl, hc3, hc4, hrun2⟩
                            exact ValidUtf8Bytes.cons [b1, b2, b3, b4] rest2 (ValidUtf8Scalar.fourF4 b1 b2 b3 b4 hF4 hc2 hc3 hc4) (ih rest2 (by simp at hlen; omega) hrun2)
                          · simp [hc2] at hrun
                      · simp [hF4] at hrun
  exact hAux bs.length bs (Nat.le_refl _)

theorem utf8_dfa_sound_complete (bs : List Byte) :
    utf8Run .start bs = some .start ↔ ValidUtf8Bytes bs :=
  ⟨utf8_dfa_sound bs, utf8_dfa_complete bs⟩

end AlienFSM
