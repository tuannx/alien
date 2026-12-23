/-
  AlienFSM/Bitmask.lean
  Packed u64 Bitmask Bijection, Concrete Two-Tier Classifier (`classifyToken`),
  Sound Bulk Self-Loop Subtree Certificate Theorem, Mask Soundness,
  Accepted-Sequence Language Soundness, Mask Completeness, and Concrete
  Failure-Inclusive Epoch-Safe Delta Cache Equivalence.
  Lean 4.36.0 -- 0 sorry, 0 custom axioms, 0 native_decide.
-/
import AlienFSM.Spec

namespace AlienFSM

/-! ## 1. Packed 64-Bit-Word Bitmask Model (`u64` words) -/

structure Bitmask (V : Nat) where
  word : Nat -> UInt64

def Bitmask.empty (V : Nat) : Bitmask V := ⟨fun _ => 0⟩

def Bitmask.getBit {V : Nat} (m : Bitmask V) (tok : Nat) : Bool :=
  if tok < V then
    let w := m.word (tok / 64)
    let b := UInt64.ofNat (tok % 64)
    ((w >>> b) &&& 1) == 1
  else
    false

def Bitmask.setBit {V : Nat} (m : Bitmask V) (tok : Nat) : Bitmask V :=
  if tok < V then
    ⟨fun wi =>
      if wi = tok / 64 then
        m.word wi ||| (1 <<< UInt64.ofNat (tok % 64))
      else
        m.word wi⟩
  else
    m

def Bitmask.setList {V : Nat} (m : Bitmask V) : List Nat -> Bitmask V
  | [] => m
  | t :: ts => (m.setBit t).setList ts

private theorem nat_testBit_one_succ (i : Nat) : Nat.testBit 1 (i + 1) = false := by
  have hlt : 1 < 2 ^ (i + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

theorem u64_testBit_of_shift (b : Nat) (hb : b < 64) :
    ((((1 : UInt64) <<< UInt64.ofNat b) >>> UInt64.ofNat b) &&& 1) = 1 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
             UInt64.toBitVec_ofNat, BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
  cases i with
  | zero => simp [Nat.mod_eq_of_lt hb, hb]
  | succ i' => simp [nat_testBit_one_succ]

theorem u64_bit_disjoint (b1 b2 : Nat) (h1 : b1 < 64) (h2 : b2 < 64) (hne : b1 ≠ b2) :
    ((((1 : UInt64) <<< UInt64.ofNat b1) >>> UInt64.ofNat b2) &&& 1) = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
             UInt64.toBitVec_ofNat, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.zero_testBit]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    simp; omega
  | succ i' =>
    simp [nat_testBit_one_succ]

theorem Bitmask.getBit_empty {V : Nat} (t : Nat) :
    (Bitmask.empty V).getBit t = false := by
  unfold Bitmask.empty Bitmask.getBit
  by_cases ht : t < V <;> simp [ht]

theorem Bitmask.getBit_setBit {V : Nat} (m : Bitmask V) (tok t : Nat) (htok : tok < V) :
    (m.setBit tok).getBit t = (decide (t = tok) || m.getBit t) := by
  unfold Bitmask.setBit Bitmask.getBit
  simp only [htok, ↓reduceIte]
  by_cases ht : t < V
  · simp only [ht, ↓reduceIte]
    by_cases hw : t / 64 = tok / 64
    · simp only [hw, ↓reduceIte]
      by_cases hbit : t % 64 = tok % 64
      · have heq : t = tok := by omega
        subst heq
        simp only [decide_true, Bool.true_or]
        have h1 : (((m.word (t / 64) ||| (1 <<< UInt64.ofNat (t % 64))) >>> UInt64.ofNat (t % 64)) &&& 1) =
                  (((m.word (t / 64) >>> UInt64.ofNat (t % 64)) &&& 1) |||
                   ((((1 : UInt64) <<< UInt64.ofNat (t % 64)) >>> UInt64.ofNat (t % 64)) &&& 1)) := by
          apply UInt64.eq_of_toBitVec_eq
          simp [BitVec.ushiftRight_or_distrib, BitVec.and_or_distrib_right]
        rw [h1, u64_testBit_of_shift (t % 64) (Nat.mod_lt t (by decide))]
        have hor : ∀ x : UInt64, ((x &&& 1) ||| 1) = 1 := by
          intro x; apply UInt64.eq_of_toBitVec_eq
          apply BitVec.eq_of_getLsbD_eq; intro i
          simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_ofNat,
                     BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
          by_cases hi0 : i = 0
          · subst hi0; simp
          · simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hi0]
        rw [hor]; decide
      · have hne : t ≠ tok := by omega
        simp only [hne, decide_false, Bool.false_or]
        have h1 : (((m.word (tok / 64) ||| (1 <<< UInt64.ofNat (tok % 64))) >>> UInt64.ofNat (t % 64)) &&& 1) =
                  (((m.word (tok / 64) >>> UInt64.ofNat (t % 64)) &&& 1) |||
                   ((((1 : UInt64) <<< UInt64.ofNat (tok % 64)) >>> UInt64.ofNat (t % 64)) &&& 1)) := by
          apply UInt64.eq_of_toBitVec_eq
          simp [BitVec.ushiftRight_or_distrib, BitVec.and_or_distrib_right]
        rw [h1, u64_bit_disjoint (tok % 64) (t % 64) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Ne.symm hbit)]
        have hor0 : ∀ x : UInt64, (x ||| 0) = x := by
          intro x; apply UInt64.eq_of_toBitVec_eq; simp
        rw [hor0]
    · have hne : t ≠ tok := by intro h; subst h; exact hw rfl
      simp [hw, hne]
  · have hne : t ≠ tok := by omega
    simp [ht, hne]

theorem Bitmask.getBit_setList {V : Nat} (m : Bitmask V) (ts : List Nat)
    (hIn : ∀ x ∈ ts, x < V) (t : Nat) :
    (m.setList ts).getBit t = (ts.any (fun x => decide (t = x)) || m.getBit t) := by
  induction ts generalizing m with
  | nil => simp [Bitmask.setList]
  | cons x xs ih =>
    simp only [Bitmask.setList, List.any_cons]
    rw [ih (m.setBit x) (fun y hy => hIn y (List.mem_cons_of_mem x hy))]
    rw [Bitmask.getBit_setBit m x t (hIn x (List.mem_cons_self ..))]
    cases xs.any (fun y => decide (t = y)) <;> cases decide (t = x) <;> cases m.getBit t <;> rfl

/-! ## 2. Concrete Two-Tier Adaptive Classifier (`classifyToken`) & Bulk Self-Loop Certificate -/

inductive ClassOutcome where
  | dead : ClassOutcome
  | base (peakPush : Nat) : ClassOutcome
  | uncertain : ClassOutcome
  deriving DecidableEq, Repr

def classifyStepByte (G : PdaGrammar) (basePushCap : Nat) :
    Nat -> RuleId -> StateId -> List StackFrame -> Nat -> Byte ->
    Option (Unit ⊕ (RuleId × StateId × List StackFrame × Nat))
  | 0, _, _, _, _, _ => some (Sum.inl ())
  | fuel + 1, r, s, istk, peak, b =>
    match G.trans r s b with
    | Action.dead => none
    | Action.shift ns => some (Sum.inr (r, ns, istk, peak))
    | Action.push target ret =>
      if istk.length < basePushCap then
        let istk' := ⟨r, ret⟩ :: istk
        classifyStepByte G basePushCap fuel target (G.startState target) istk' (max peak istk'.length) b
      else
        some (Sum.inl ())
    | Action.shiftPush target ret =>
      if istk.length < basePushCap then
        let istk' := ⟨r, ret⟩ :: istk
        some (Sum.inr (target, G.startState target, istk', max peak istk'.length))
      else
        some (Sum.inl ())
    | Action.pop =>
      match istk with
      | [] => some (Sum.inl ())
      | f :: rest => classifyStepByte G basePushCap fuel f.rule f.retState rest peak b

def classifyBytes (G : PdaGrammar) (basePushCap : Nat) (r : RuleId) (s : StateId)
    (istk : List StackFrame) (peak : Nat) : List Byte -> ClassOutcome
  | [] => ClassOutcome.base peak
  | b :: bs =>
    match classifyStepByte G basePushCap (basePushCap + G.pMax + 1) r s istk peak b with
    | none => ClassOutcome.dead
    | some (Sum.inl ()) => ClassOutcome.uncertain
    | some (Sum.inr (r', s', istk', peak')) =>
      classifyBytes G basePushCap r' s' istk' peak' bs

def classifyToken (G : PdaGrammar) (V : Vocab) (basePushCap : Nat) (r0 : RuleId) (s0 : StateId) (tok : Nat) : ClassOutcome :=
  if tok >= V.vocabSize || V.isEos tok || V.isSpecial tok || (V.bytesOf tok).isEmpty then
    ClassOutcome.dead
  else
    classifyBytes G basePushCap r0 s0 [] 0 (V.bytesOf tok)

/-- Theorem (Bulk Subtree Self-Loop Certificate, Section 3.1). -/
theorem bulk_self_loop_certificate (G : PdaGrammar) (basePushCap : Nat)
    (r : RuleId) (s : StateId) (istk : List StackFrame) (peak : Nat) (bs : List Byte)
    (hLoop : ∀ b ∈ bs, G.trans r s b = Action.shift s) :
    classifyBytes G basePushCap r s istk peak bs = ClassOutcome.base peak := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [classifyBytes, classifyStepByte]
    rw [hLoop b (List.mem_cons_self ..)]
    exact ih (fun x hx => hLoop x (List.mem_cons_of_mem b hx))

theorem stepByteFuel_mono (G : PdaGrammar) (maxDepth : Nat) :
    ∀ f1 f2 r s stk b res, f1 ≤ f2 ->
      stepByteFuel G maxDepth f1 r s stk b = some res ->
      stepByteFuel G maxDepth f2 r s stk b = some res := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ h; simp [stepByteFuel] at h
  | succ f1' ih =>
    intro f2 r s stk b res hle hSome
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [stepByteFuel] at hSome ⊢
      cases hT : G.trans r s b with
      | dead => rw [hT] at hSome; cases hSome
      | shift ns => rw [hT] at hSome; exact hSome
      | shiftPush target ret => rw [hT] at hSome; exact hSome
      | push target ret =>
        rw [hT] at hSome
        by_cases hlt : stk.length < maxDepth
        · simp only [hlt, ↓reduceIte] at hSome ⊢
          exact ih f2' target (G.startState target) (⟨r, ret⟩ :: stk) b res (by omega) hSome
        · simp [hlt] at hSome
      | pop =>
        rw [hT] at hSome
        cases stk with
        | nil => simp at hSome
        | cons hd tl => exact ih f2' hd.rule hd.retState tl b res (by omega) hSome

theorem classifyStepByte_equiv (G : PdaGrammar)
    (basePushCap maxDepth : Nat) (fuel : Nat)
    (r : RuleId) (s : StateId) (istk caller : List StackFrame) (peak : Nat) (b : Byte)
    (hPeakInit : istk.length ≤ peak)
    (hPeakCap : peak ≤ basePushCap) :
    (∀ r' s' istk' peak',
      classifyStepByte G basePushCap fuel r s istk peak b = some (Sum.inr (r', s', istk', peak')) ->
      peak ≤ peak' ∧ istk'.length ≤ peak' ∧ peak' ≤ basePushCap ∧
      (caller.length + peak' ≤ maxDepth ->
        stepByteFuel G maxDepth fuel r s (istk ++ caller) b = some (r', s', istk' ++ caller))) ∧
    (∀ f2, classifyStepByte G basePushCap fuel r s istk peak b = none ->
      stepByteFuel G maxDepth f2 r s (istk ++ caller) b = none) := by
  induction fuel generalizing r s istk peak with
  | zero =>
    constructor
    · intro _ _ _ _ h; simp [classifyStepByte] at h
    · intro _ h; simp [classifyStepByte] at h
  | succ f' ih =>
    constructor
    · intro r' s' istk' peak' hCls
      simp only [classifyStepByte] at hCls
      cases hT : G.trans r s b with
      | dead => rw [hT] at hCls; cases hCls
      | shift ns =>
        rw [hT] at hCls; cases hCls
        refine ⟨Nat.le_refl _, hPeakInit, hPeakCap, ?_⟩
        intro _; simp [stepByteFuel, hT]
      | shiftPush target ret =>
        rw [hT] at hCls
        by_cases hlt : istk.length < basePushCap
        . simp only [hlt, reduceIte] at hCls; cases hCls
          refine ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, by simp only [List.length_cons]; omega, ?_⟩
          intro hDepth
          have hLen : (istk ++ caller).length < maxDepth := by
            simp only [List.length_append, List.length_cons] at hDepth ⊢
            have : istk.length + 1 ≤ max peak (istk.length + 1) := Nat.le_max_right _ _
            omega
          simp only [stepByteFuel, hT, hLen, ↓reduceIte, List.cons_append]
        · simp [hlt] at hCls
      | push target ret =>
        rw [hT] at hCls
        by_cases hlt : istk.length < basePushCap
        · simp only [hlt, ↓reduceIte] at hCls
          have hRec := (ih target (G.startState target) (⟨r, ret⟩ :: istk) (max peak (istk.length + 1))
                        (Nat.le_max_right _ _) (by omega)).1 r' s' istk' peak' hCls
          rcases hRec with ⟨hp1, hp2, hp3, hstep⟩
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) hp1, hp2, hp3, ?_⟩
          intro hDepth
          have hLen : (istk ++ caller).length < maxDepth := by
            simp only [List.length_append]
            have : istk.length + 1 ≤ max peak (istk.length + 1) := Nat.le_max_right _ _
            omega
          simp only [stepByteFuel, hT, hLen, ↓reduceIte]
          exact hstep hDepth
        · simp [hlt] at hCls
      | pop =>
        rw [hT] at hCls
        cases istk with
        | nil => simp at hCls
        | cons hd tl =>
          simp only [List.cons_append] at hCls ⊢
          have hRec := (ih hd.rule hd.retState tl peak (by simp at hPeakInit; omega) hPeakCap).1 r' s' istk' peak' hCls
          rcases hRec with ⟨hp1, hp2, hp3, hstep⟩
          refine ⟨hp1, hp2, hp3, ?_⟩
          intro hDepth
          simp only [stepByteFuel, hT]
          exact hstep hDepth
    · intro f2 hNone
      cases f2 with
      | zero => rfl
      | succ f2' =>
        simp only [classifyStepByte] at hNone
        simp only [stepByteFuel]
        cases hT : G.trans r s b with
        | dead => rfl
        | shift ns => rw [hT] at hNone; cases hNone
        | shiftPush target ret =>
          rw [hT] at hNone
          by_cases hlt : istk.length < basePushCap <;> simp [hlt] at hNone
        | push target ret =>
          rw [hT] at hNone
          by_cases hlt : istk.length < basePushCap
          · simp only [hlt, ↓reduceIte] at hNone
            . simp only []
              split
              · exact (ih target (G.startState target) (⟨r, ret⟩ :: istk) (max peak (istk.length + 1))
                         (Nat.le_max_right _ _) (by omega)).2 f2' hNone
              · rfl
          · simp [hlt] at hNone
        | pop =>
          rw [hT] at hNone
          cases istk with
          | nil => simp at hNone
          | cons hd tl =>
            simp only [List.cons_append]
            exact (ih hd.rule hd.retState tl peak (by simp at hPeakInit; omega) hPeakCap).2 f2' hNone

/-- Multi-byte classifier soundness & completeness theorem. -/
theorem classifyBytes_sound_complete (G : PdaGrammar)
    (basePushCap maxDepth : Nat) (hCapLe : basePushCap ≤ maxDepth)
    (r : RuleId) (s : StateId) (istk caller : List StackFrame) (peak : Nat) (bs : List Byte)
    (hPeakInit : istk.length ≤ peak)
    (hPeakCap : peak ≤ basePushCap) :
    (∀ peak', classifyBytes G basePushCap r s istk peak bs = ClassOutcome.base peak' ->
      peak ≤ peak' ∧ peak' ≤ basePushCap ∧
      (caller.length + peak' ≤ maxDepth ->
        (stepBytes G maxDepth r s (istk ++ caller) bs).isSome = true)) ∧
    (classifyBytes G basePushCap r s istk peak bs = ClassOutcome.dead ->
      caller.length + basePushCap ≤ maxDepth ->
      stepBytes G maxDepth r s (istk ++ caller) bs = none) := by
  induction bs generalizing r s istk peak with
  | nil =>
    constructor
    . intro peak' h; cases h; exact .intro (Nat.le_refl _) (.intro hPeakCap fun _ => rfl)
    . intro h; cases h
  | cons b rest ih =>
    simp only [classifyBytes]
    have hEq := classifyStepByte_equiv G basePushCap maxDepth (basePushCap + G.pMax + 1)
      r s istk caller peak b hPeakInit hPeakCap
    cases hStep : classifyStepByte G basePushCap (basePushCap + G.pMax + 1) r s istk peak b with
    | none =>
      refine .intro (fun _ hCls => by cases hCls) fun _ _ => ?_
      simp [stepBytes, stepByte, hEq.2 (maxDepth + G.pMax + 1) hStep]
    | some res =>
      cases res with
      | inl _ => exact .intro (fun _ h => by cases h) fun h => by cases h
      | inr quad =>
        match quad with
        | (r1, s1, istk1, peak1) =>
          have .intro hp1 (.intro hi1 (.intro hc1 hstep1)) := hEq.1 r1 s1 istk1 peak1 hStep
          have hSB : caller.length + peak1 <= maxDepth ->
              stepByte G maxDepth r s (istk ++ caller) b = some (r1, s1, istk1 ++ caller) := fun hD1 => by
            unfold stepByte
            exact stepByteFuel_mono G maxDepth (basePushCap + G.pMax + 1) (maxDepth + G.pMax + 1)
              r s (istk ++ caller) b (r1, s1, istk1 ++ caller) (by omega) (hstep1 hD1)
          refine .intro (fun peak' hCls => ?_) fun hDead hRoom => ?_
          . have .intro hp2 (.intro hc2 hstep2) := (ih r1 s1 istk1 peak1 hi1 hc1).1 peak' hCls
            refine .intro (Nat.le_trans hp1 hp2) (.intro hc2 fun hDepth => ?_)
            simp only [stepBytes, hSB (by omega)]
            exact hstep2 hDepth
          . simp only [stepBytes, hSB (by omega)]
            exact (ih r1 s1 istk1 peak1 hi1 hc1).2 hDead hRoom

/-! ## 3. Concrete Two-Tier `fillBitmask` + Soundness, Language Soundness, and Completeness -/

def allTokens (V : Nat) : List Nat := List.range V

/-- Concrete two-tier adaptive `fillBitmask` matching Sections 3.1-3.3 & 2.3. -/
def fillBitmaskTwoTier (G : PdaGrammar) (V : Vocab) (basePushCap maxDepth : Nat) (cfg : Config) : Bitmask V.vocabSize :=
  if cfg.terminated then
    Bitmask.empty V.vocabSize
  else
    let allT := allTokens V.vocabSize
    let eosOk := G.isAccept cfg.rule cfg.state && stackEofOk G cfg.stack
    let eosToks := if eosOk then allT.filter (fun t => V.isEos t) else []
    if cfg.stack.length + basePushCap ≤ maxDepth then
      let baseToks := allT.filter (fun t =>
        match classifyToken G V basePushCap cfg.rule cfg.state t with
        | ClassOutcome.base _ => true
        | _ => false)
      let uncToks := allT.filter (fun t =>
        match classifyToken G V basePushCap cfg.rule cfg.state t with
        | ClassOutcome.uncertain => true
        | _ => false)
      let deltaToks := uncToks.filter (fun t => (stepToken G V maxDepth cfg t).isSome)
      (((Bitmask.empty V.vocabSize).setList baseToks).setList deltaToks).setList eosToks
    else
      let directToks := allT.filter (fun t => (stepToken G V maxDepth cfg t).isSome)
      (Bitmask.empty V.vocabSize).setList directToks

private theorem mem_allTokens {V t : Nat} : t ∈ allTokens V ↔ t < V := by
  simp [allTokens, List.mem_range]

private theorem any_decide_eq_iff {l : List Nat} {t : Nat} :
    l.any (fun x => decide (t = x)) = true ↔ t ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)

/-- Helper: exact characterization of `fillBitmaskTwoTier.getBit`! -/
theorem fillBitmaskTwoTier_iff (G : PdaGrammar) (V : Vocab)
    (basePushCap maxDepth : Nat) (hCapLe : basePushCap ≤ maxDepth)
    (cfg : Config) (tok : Nat) :
    (fillBitmaskTwoTier G V basePushCap maxDepth cfg).getBit tok = true ↔
      tok < V.vocabSize ∧ TokenLegal G V maxDepth cfg tok := by
  unfold fillBitmaskTwoTier TokenLegal
  by_cases hTerm : cfg.terminated = true
  · simp [hTerm, Bitmask.getBit_empty, stepToken]
  · simp only [hTerm, Bool.false_eq_true, ↓reduceIte]
    have hInAll : ∀ (p : Nat -> Bool) x, x ∈ (allTokens V.vocabSize).filter p -> x < V.vocabSize := by
      intro p x hx; exact mem_allTokens.mp (List.mem_filter.mp hx).1
    by_cases hRoom : cfg.stack.length + basePushCap ≤ maxDepth
    · simp only [hRoom, ↓reduceIte]
      have hInEos : ∀ x, x ∈ (if (G.isAccept cfg.rule cfg.state && stackEofOk G cfg.stack) = true
                              then (allTokens V.vocabSize).filter (fun t => V.isEos t) else []) -> x < V.vocabSize := by
        intro x hx
        split at hx
        · exact hInAll _ x hx
        · cases hx
      rw [Bitmask.getBit_setList _ _ hInEos]
      rw [Bitmask.getBit_setList _ _ (fun x hx => hInAll _ x (List.mem_filter.mp hx).1)]
      rw [Bitmask.getBit_setList _ _ (hInAll _)]
      rw [Bitmask.getBit_empty]
      simp only [Bool.or_false, Bool.or_eq_true, any_decide_eq_iff]
      constructor
      · intro hDisj
        rcases hDisj with hEos | (hDelta | hBase)
        · split at hEos
          · rename_i hAccept
            rcases List.mem_filter.mp hEos with ⟨hMem, hIsEos⟩
            have hLt : tok < V.vocabSize := mem_allTokens.mp hMem
            refine ⟨hLt, ?_⟩
            unfold stepToken
            rw [canAcceptEof_eq_stackEofOk]
            simp [hTerm, Nat.not_le.mpr hLt, hIsEos, hAccept]
          · cases hEos
        · rcases List.mem_filter.mp hDelta with ⟨hUnc, hLegal⟩
          have hLt : tok < V.vocabSize := mem_allTokens.mp (List.mem_filter.mp hUnc).1
          exact ⟨hLt, hLegal⟩
        · rcases List.mem_filter.mp hBase with ⟨hMem, hCls⟩
          have hLt : tok < V.vocabSize := mem_allTokens.mp hMem
          refine ⟨hLt, ?_⟩
          unfold classifyToken at hCls
          have hNotGe : ¬ (tok ≥ V.vocabSize) := by omega
          by_cases hEos : V.isEos tok = true
          · simp [hNotGe, hEos] at hCls
          · by_cases hSpec : V.isSpecial tok = true
            · simp [hNotGe, hEos, hSpec] at hCls
            · by_cases hEmp : (V.bytesOf tok).isEmpty = true
              · simp [hNotGe, hEos, hSpec, hEmp] at hCls
              . simp only [hNotGe, hEos, hSpec, hEmp, decide_false, Bool.false_or] at hCls
                cases hCB : classifyBytes G basePushCap cfg.rule cfg.state [] 0 (V.bytesOf tok) with
                | dead => rw [hCB] at hCls; cases hCls
                | uncertain => rw [hCB] at hCls; cases hCls
                | base pk =>
                  have hSC := (classifyBytes_sound_complete G basePushCap maxDepth hCapLe
                                cfg.rule cfg.state [] cfg.stack 0 (V.bytesOf tok) (Nat.le_refl 0) (Nat.zero_le _)).1 pk hCB
                  have hIsSome : (stepBytes G maxDepth cfg.rule cfg.state cfg.stack (V.bytesOf tok)).isSome = true :=
                    hSC.2.2 (by omega)
                  unfold stepToken
                  simp only [hTerm, hNotGe, hEos, hSpec, hEmp, Bool.false_eq_true, ↓reduceIte, Bool.or_self]
                  cases hSB : stepBytes G maxDepth cfg.rule cfg.state cfg.stack (V.bytesOf tok) with
                  | none => rw [hSB] at hIsSome; cases hIsSome
                  | some res => rfl
      · rintro ⟨hLt, hLegal⟩
        unfold stepToken at hLegal
        have hNotGe : ¬ (tok ≥ V.vocabSize) := by omega
        simp only [hTerm, hNotGe, Bool.false_eq_true, ↓reduceIte] at hLegal
        by_cases hEos : V.isEos tok = true
        · simp only [hEos, ↓reduceIte] at hLegal
          rw [canAcceptEof_eq_stackEofOk] at hLegal
          cases hAcc : (G.isAccept cfg.rule cfg.state && stackEofOk G cfg.stack) with
          | false => rw [hAcc] at hLegal; simp at hLegal
          | true =>
            left
            simp only [reduceIte, List.mem_filter, mem_allTokens]
            exact ⟨hLt, hEos⟩
        · simp only [hEos, Bool.false_eq_true, ↓reduceIte] at hLegal
          by_cases hBad : (V.isSpecial tok || (V.bytesOf tok).isEmpty) = true
          · simp [hBad] at hLegal
          · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hLegal
            have hSpec : V.isSpecial tok = false := by cases h1 : V.isSpecial tok <;> simp_all
            have hEmp : (V.bytesOf tok).isEmpty = false := by cases h2 : (V.bytesOf tok).isEmpty <;> simp_all
            have hSBSome : (stepBytes G maxDepth cfg.rule cfg.state cfg.stack (V.bytesOf tok)).isSome = true := by
              cases hSB : stepBytes G maxDepth cfg.rule cfg.state cfg.stack (V.bytesOf tok) with
              | none => rw [hSB] at hLegal; cases hLegal
              | some _ => rfl
            cases hCB : classifyBytes G basePushCap cfg.rule cfg.state [] 0 (V.bytesOf tok) with
            | base pk =>
              right; right
              simp only [List.mem_filter, mem_allTokens, classifyToken, hNotGe, hEos, hSpec, hEmp,
                         decide_false, Bool.false_or, hCB]
              exact ⟨hLt, rfl⟩
            | uncertain =>
              right; left
              simp only [List.mem_filter, mem_allTokens, classifyToken, hNotGe, hEos, hSpec, hEmp,
                         decide_false, Bool.false_or, hCB]
              refine ⟨⟨hLt, rfl⟩, ?_⟩
              unfold stepToken
              simp only [hTerm, hNotGe, hEos, hSpec, hEmp, Bool.false_eq_true, ↓reduceIte, Bool.or_self]
              exact hLegal
            | dead =>
              have hNone := (classifyBytes_sound_complete G basePushCap maxDepth hCapLe
                              cfg.rule cfg.state [] cfg.stack 0 (V.bytesOf tok) (Nat.le_refl 0) (Nat.zero_le _)).2 hCB hRoom
              simp only [List.nil_append] at hNone
              rw [hNone] at hSBSome; cases hSBSome
    · simp only [hRoom, ↓reduceIte]
      rw [Bitmask.getBit_setList _ _ (hInAll _), Bitmask.getBit_empty]
      simp only [Bool.or_false, any_decide_eq_iff, List.mem_filter, mem_allTokens]

/-- **Theorem 1 (`mask_soundness`)**: Every bit set in `fillBitmaskTwoTier` is strictly a legal token `< V`. -/
theorem mask_soundness (G : PdaGrammar) (V : Vocab)
    (basePushCap maxDepth : Nat) (hCapLe : basePushCap ≤ maxDepth)
    (cfg : Config) (tok : Nat) :
    (fillBitmaskTwoTier G V basePushCap maxDepth cfg).getBit tok = true ->
    tok < V.vocabSize ∧ TokenLegal G V maxDepth cfg tok :=
  (fillBitmaskTwoTier_iff G V basePushCap maxDepth hCapLe cfg tok).mp

/-- **Theorem 3 (`mask_completeness`)**: Every legal token `< V` has bit `1` in `fillBitmaskTwoTier`. -/
theorem mask_completeness (G : PdaGrammar) (V : Vocab)
    (basePushCap maxDepth : Nat) (hCapLe : basePushCap ≤ maxDepth)
    (cfg : Config) (tok : Nat) (hLt : tok < V.vocabSize) (hLeg : TokenLegal G V maxDepth cfg tok) :
    (fillBitmaskTwoTier G V basePushCap maxDepth cfg).getBit tok = true :=
  (fillBitmaskTwoTier_iff G V basePushCap maxDepth hCapLe cfg tok).mpr ⟨hLt, hLeg⟩

/-- Multi-token constrained decoding trace: every token passes `fillBitmaskTwoTier` before `stepToken`. -/
inductive MaskedTrace (G : PdaGrammar) (V : Vocab) (basePushCap maxDepth : Nat) :
    Config -> List Nat -> Config -> Prop where
  | nil (cfg : Config) : MaskedTrace G V basePushCap maxDepth cfg [] cfg
  | cons (cfg cfg1 cfg2 : Config) (t : Nat) (ts : List Nat) :
      (fillBitmaskTwoTier G V basePushCap maxDepth cfg).getBit t = true ->
      stepToken G V maxDepth cfg t = some cfg1 ->
      MaskedTrace G V basePushCap maxDepth cfg1 ts cfg2 ->
      MaskedTrace G V basePushCap maxDepth cfg (t :: ts) cfg2

/-- **Theorem 2 (`accepted_seq_sound`)**:
    (a) Every active masked trace from start executes a valid bounded-DPDA byte trace, AND
    (b) Every EOS-terminated masked trace belongs strictly to `InLanguage G maxDepth`
        (ZERO malformed JSON/tool-call outputs possible!). -/
theorem accepted_seq_sound (G : PdaGrammar) (V : Vocab)
    (basePushCap maxDepth : Nat) (hCapLe : basePushCap ≤ maxDepth)
    (ts : List Nat) (cfgEnd : Config)
    (hTrace : MaskedTrace G V basePushCap maxDepth ⟨0, G.startState 0, [], false⟩ ts cfgEnd) :
    (cfgEnd.terminated = false ->
      stepBytes G maxDepth 0 (G.startState 0) [] (traceBytes V ts) = some (cfgEnd.rule, cfgEnd.state, cfgEnd.stack)) ∧
    (cfgEnd.terminated = true ->
      InLanguage G maxDepth (traceBytes V ts)) := by
  have _ := hCapLe
  have hGen : ∀ cfgStart ts cfgEnd,
      MaskedTrace G V basePushCap maxDepth cfgStart ts cfgEnd ->
      cfgStart.terminated = false ->
      (cfgEnd.terminated = false ->
        stepBytes G maxDepth cfgStart.rule cfgStart.state cfgStart.stack (traceBytes V ts) =
          some (cfgEnd.rule, cfgEnd.state, cfgEnd.stack)) ∧
      (cfgEnd.terminated = true ->
        ∃ r s stk,
          stepBytes G maxDepth cfgStart.rule cfgStart.state cfgStart.stack (traceBytes V ts) = some (r, s, stk) ∧
          canAcceptEof G r s stk = true) := by
    intro cfgStart ts cfgEnd hT
    induction hT with
    | nil cfg =>
      intro hNT
      exact ⟨fun _ => rfl, fun hT' => by rw [hNT] at hT'; cases hT'⟩
    | cons cfg cfg1 cfg2 t ts hMask hStep hRest ih =>
      intro hNT
      unfold stepToken at hStep
      simp only [hNT, Bool.false_eq_true, ↓reduceIte] at hStep
      by_cases hGe : t ≥ V.vocabSize
      · simp [hGe] at hStep
      · simp only [hGe, ↓reduceIte] at hStep
        by_cases hEos : V.isEos t = true
        · simp only [hEos, ↓reduceIte] at hStep
          by_cases hAcc : canAcceptEof G cfg.rule cfg.state cfg.stack = true
          · simp only [hAcc, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            -- Once terminated = true, `hRest` MUST be `nil` because `stepToken` rejects when terminated!
            cases hRest with
            | nil =>
              constructor
              · intro hF; cases hF
              · intro _
                refine ⟨cfg.rule, cfg.state, cfg.stack, ?_, hAcc⟩
                simp [traceBytes, hEos, stepBytes]
            | cons _ _ _ _ _ _ hStep2 _ =>
              simp [stepToken] at hStep2
          · simp [hAcc] at hStep
        · simp only [hEos, Bool.false_eq_true, ↓reduceIte] at hStep
          by_cases hBad : (V.isSpecial t || (V.bytesOf t).isEmpty) = true
          · simp [hBad] at hStep
          · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hSB : stepBytes G maxDepth cfg.rule cfg.state cfg.stack (V.bytesOf t) with
            | none => rw [hSB] at hStep; cases hStep
            | some res =>
              rcases res with ⟨r1, s1, stk1⟩
              rw [hSB] at hStep
              cases hStep
              have hRec := ih rfl
              constructor
              · intro hEndF
                simp only [traceBytes, hEos, Bool.false_eq_true, ↓reduceIte]
                rw [stepBytes_append, hSB]
                exact hRec.1 hEndF
              · intro hEndT
                rcases hRec.2 hEndT with ⟨rf, sf, stkf, hSB2, hEof⟩
                refine ⟨rf, sf, stkf, ?_, hEof⟩
                simp only [traceBytes, hEos, Bool.false_eq_true, ↓reduceIte]
                rw [stepBytes_append, hSB]
                exact hSB2
  exact hGen ⟨0, G.startState 0, [], false⟩ ts cfgEnd hTrace rfl

/-! ## 4. Concrete Failure-Inclusive Epoch-Safe Delta Cache (`delta_cache_insert_lookup_equiv`) -/

/-- Exact runtime summary recorded while simulating ONE candidate byte sequence `bs`
    against `(r, s, stk)` under depth limit `maxDepth` (Section 3.3). -/
structure SimSummary where
  ok : Bool
  kInspected : Nat          -- max original caller frames popped (`orig_sp - low_water_sp`)
  emptyObserved : Bool      -- attempted `ACT_POP` when `stk = []`
  hitDepthCap : Bool        -- attempted `ACT_PUSH`/`ACT_SHIFT_PUSH` when `stk.length = maxDepth`
  maxPeakAbove : Nat        -- max transient depth above `orig_sp` (`peak_sp - orig_sp`)
  deriving DecidableEq, Repr

/-- Exact single-byte simulation with prefix-dependence tracking:
    `stk = istk ++ suffix` where `istk` are frames pushed during this token and `suffix` are untouched original frames. -/
def stepByteTrack (G : PdaGrammar) (maxDepth origSp : Nat) :
    Nat -> RuleId -> StateId -> List StackFrame -> Nat -> Bool -> Bool -> Nat -> Byte ->
    Option (RuleId × StateId × List StackFrame × Nat × Bool × Bool × Nat) ⊕ (Nat × Bool × Bool × Nat)
  | 0, _, _, _, lowW, emp, cap, peakA, _ => Sum.inr (lowW, emp, cap, peakA)
  | fuel + 1, r, s, stk, lowW, emp, cap, peakA, b =>
    match G.trans r s b with
    | Action.dead => Sum.inr (lowW, emp, cap, peakA)
    | Action.shift ns => Sum.inl (some (r, ns, stk, lowW, emp, cap, peakA))
    | Action.push target ret =>
      if stk.length < maxDepth then
        let stk' := ⟨r, ret⟩ :: stk
        let peakA' := max peakA (stk'.length - origSp)
        stepByteTrack G maxDepth origSp fuel target (G.startState target) stk' lowW emp cap peakA' b
      else
        Sum.inr (lowW, emp, true, peakA)
    | Action.shiftPush target ret =>
      if stk.length < maxDepth then
        let stk' := ⟨r, ret⟩ :: stk
        let peakA' := max peakA (stk'.length - origSp)
        Sum.inl (some (target, G.startState target, stk', lowW, emp, cap, peakA'))
      else
        Sum.inr (lowW, emp, true, peakA)
    | Action.pop =>
      match stk with
      | [] => Sum.inr (lowW, true, cap, peakA)
      | f :: rest =>
        let lowW' := min lowW rest.length
        stepByteTrack G maxDepth origSp fuel f.rule f.retState rest lowW' emp cap peakA b

/-- Exact multi-byte tracked simulation returning `(ok, kInspected, emptyObserved, hitDepthCap, maxPeakAbove)`. -/
def simBytesSummary (G : PdaGrammar) (maxDepth : Nat) (r : RuleId) (s : StateId)
    (stk : List StackFrame) (bs : List Byte) : SimSummary :=
  let origSp := stk.length
  let rec go (r : RuleId) (s : StateId) (cur : List StackFrame)
      (lowW : Nat) (emp cap : Bool) (peakA : Nat) : List Byte -> SimSummary
    | [] => ⟨true, origSp - lowW, emp, cap, peakA⟩
    | b :: rest =>
      match stepByteTrack G maxDepth origSp (maxDepth + G.pMax + 1) r s cur lowW emp cap peakA b with
      | Sum.inr (lowW', emp', cap', peakA') => ⟨false, origSp - lowW', emp', cap', peakA'⟩
      | Sum.inl none => ⟨false, origSp - lowW, emp, cap, peakA⟩
      | Sum.inl (some (r', s', cur', lowW', emp', cap', peakA')) =>
        go r' s' cur' lowW' emp' cap' peakA' rest
  go r s stk origSp false false 0 bs

private theorem stepByteTrack_mono (G : PdaGrammar) (maxDepth origSp fuel : Nat)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (lw : Nat) (e c : Bool) (pa : Nat) (b : Byte) :
    (forall r1 s1 stk1' lw1 e1 c1 pa1,
      stepByteTrack G maxDepth origSp fuel r s stk lw e c pa b = Sum.inl (some (r1, s1, stk1', lw1, e1, c1, pa1)) ->
      lw1 <= lw /\ (e = true -> e1 = true) /\ (c = true -> c1 = true) /\ pa <= pa1) /\
    (forall lw1 e1 c1 pa1,
      stepByteTrack G maxDepth origSp fuel r s stk lw e c pa b = Sum.inr (lw1, e1, c1, pa1) ->
      lw1 <= lw /\ (e = true -> e1 = true) /\ (c = true -> c1 = true) /\ pa <= pa1) := by
  induction fuel generalizing r s stk lw e c pa with
  | zero =>
    refine .intro (fun _ _ _ _ _ _ _ h0 => by simp [stepByteTrack] at h0) fun _ _ _ _ h0 => ?_
    cases h0; exact .intro (Nat.le_refl _) (.intro id (.intro id (Nat.le_refl _)))
  | succ f ih =>
    constructor
    . intro r1 s1 stk1' lw1 e1 c1 pa1 h0
      simp only [stepByteTrack] at h0
      cases hT : G.trans r s b <;> rw [hT] at h0 <;> simp only [] at h0
      . cases h0
      . cases h0; exact .intro (Nat.le_refl _) (.intro id (.intro id (Nat.le_refl _)))
      . split at h0
        . have hm := (ih _ _ _ _ _ _ _).1 _ _ _ _ _ _ _ h0
          exact .intro hm.1 (.intro hm.2.1 (.intro hm.2.2.1 (Nat.le_trans (Nat.le_max_left _ _) hm.2.2.2)))
        . cases h0
      . split at h0
        . cases h0; exact .intro (Nat.le_refl _) (.intro id (.intro id (Nat.le_max_left _ _)))
        . cases h0
      . cases stk with
        | nil => cases h0
        | cons fh ft =>
          have hm := (ih _ _ _ _ _ _ _).1 _ _ _ _ _ _ _ h0
          exact .intro (Nat.le_trans hm.1 (Nat.min_le_left _ _)) hm.2
    . intro lw1 e1 c1 pa1 h0
      simp only [stepByteTrack] at h0
      cases hT : G.trans r s b <;> rw [hT] at h0 <;> simp only [] at h0
      . cases h0; exact .intro (Nat.le_refl _) (.intro id (.intro id (Nat.le_refl _)))
      . cases h0
      . split at h0
        . have hm := (ih _ _ _ _ _ _ _).2 _ _ _ _ h0
          exact .intro hm.1 (.intro hm.2.1 (.intro hm.2.2.1 (Nat.le_trans (Nat.le_max_left _ _) hm.2.2.2)))
        . cases h0; exact .intro (Nat.le_refl _) (.intro id (.intro (fun _ => rfl) (Nat.le_refl _)))
      . split at h0
        . cases h0
        . cases h0; exact .intro (Nat.le_refl _) (.intro id (.intro (fun _ => rfl) (Nat.le_refl _)))
      . cases stk with
        | nil => cases h0; exact .intro (Nat.le_refl _) (.intro (fun _ => rfl) (.intro id (Nat.le_refl _)))
        | cons fh ft =>
          have hm := (ih _ _ _ _ _ _ _).2 _ _ _ _ h0
          exact .intro (Nat.le_trans hm.1 (Nat.min_le_left _ _)) hm.2
/-- Clean 2-stack prefix invariance for `stepByteTrack`!
    If `stk1 = p ++ tail1` and `stk2 = p ++ tail2` (sharing the exact same top `p`),
    and the execution NEVER pops into `tail1` (`tail1.length ≤ lowW'`), NEVER hits `maxDepth` (`cap' = false`),
    obeys empty-stack agreement (`emp' = false ∨ tail2 = []`), and `stk2` has headroom `tail2.length + (origSp - tail1.length) + peakA' ≤ maxDepth`,
    then `stepByteFuel` on `stk2` produces the EXACT same result (`p' ++ tail2` or `none`)! -/
theorem stepByteTrack_prefix_inv (G : PdaGrammar) (maxDepth origSp fuel : Nat)
    (r : RuleId) (s : StateId) (p tail1 tail2 : List StackFrame)
    (lowW : Nat) (emp cap : Bool) (peakA : Nat) (b : Byte)
    (hTailOrig : tail1.length ≤ origSp) :
    (∀ r' s' stk' lowW' emp' cap' peakA',
      stepByteTrack G maxDepth origSp fuel r s (p ++ tail1) lowW emp cap peakA b =
        Sum.inl (some (r', s', stk', lowW', emp', cap', peakA')) ->
      lowW' ≤ lowW ∧ peakA ≤ peakA' ∧ (emp = true -> emp' = true) ∧ (cap = true -> cap' = true) ∧
      (tail1.length ≤ lowW' ->
       (emp' = false ∨ tail2 = []) ->
       cap' = false ->
       tail2.length + (origSp - tail1.length) + peakA' ≤ maxDepth ->
       ∃ p', stk' = p' ++ tail1 ∧
         stepByteFuel G maxDepth fuel r s (p ++ tail2) b = some (r', s', p' ++ tail2))) ∧
    (∀ lowW' emp' cap' peakA',
      stepByteTrack G maxDepth origSp fuel r s (p ++ tail1) lowW emp cap peakA b =
        Sum.inr (lowW', emp', cap', peakA') ->
      lowW' ≤ lowW ∧ peakA ≤ peakA' ∧ (emp = true -> emp' = true) ∧ (cap = true -> cap' = true) ∧
      (tail1.length ≤ lowW' ->
       (emp' = false ∨ tail2 = []) ->
       cap' = false ->
       tail2.length + (origSp - tail1.length) + peakA' ≤ maxDepth ->
       stepByteFuel G maxDepth fuel r s (p ++ tail2) b = none)) := by
  induction fuel generalizing r s p lowW emp cap peakA with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ h; simp [stepByteTrack] at h
    · intro lowW' emp' cap' peakA' h
      simp only [stepByteTrack] at h; cases h
      exact ⟨Nat.le_refl _, Nat.le_refl _, id, id, fun _ _ _ _ => rfl⟩
  | succ f' ih =>
    constructor
    · intro r' s' stk' lowW' emp' cap' peakA' hTr
      simp only [stepByteTrack] at hTr
      cases hT : G.trans r s b with
      | dead => rw [hT] at hTr; cases hTr
      | shift ns =>
        rw [hT] at hTr
        cases hTr
        exact ⟨Nat.le_refl _, Nat.le_refl _, id, id, fun _ _ _ _ => ⟨p, rfl, by simp [stepByteFuel, hT]⟩⟩
      | shiftPush target ret =>
        rw [hT] at hTr
        by_cases hlt : (p ++ tail1).length < maxDepth
        . simp only [hlt, reduceIte] at hTr; cases hTr
          refine ⟨Nat.le_refl _, Nat.le_max_left _ _, id, id, ?_⟩
          intro _ _ _ hRoom
          have hLen2 : (p ++ tail2).length < maxDepth := by
            have hPk : (⟨r, ret⟩ :: (p ++ tail1)).length - origSp ≤
                       max peakA ((⟨r, ret⟩ :: (p ++ tail1)).length - origSp) := Nat.le_max_right _ _
            simp only [List.length_append, List.length_cons] at hPk hRoom ⊢
            omega
          exact ⟨⟨r, ret⟩ :: p, rfl, by simp only [stepByteFuel, hT, hLen2, ↓reduceIte, List.cons_append]⟩
        · simp only [hlt, ↓reduceIte] at hTr; cases hTr
      | push target ret =>
        rw [hT] at hTr
        by_cases hlt : (p ++ tail1).length < maxDepth
        · simp only [hlt, ↓reduceIte] at hTr
          have hRec := (ih target (G.startState target) (⟨r, ret⟩ :: p) lowW emp cap
                         (max peakA ((⟨r, ret⟩ :: (p ++ tail1)).length - origSp))).1
                         r' s' stk' lowW' emp' cap' peakA' hTr
          rcases hRec with ⟨hl1, hp1, he1, hc1, hstep⟩
          refine ⟨hl1, Nat.le_trans (Nat.le_max_left _ _) hp1, he1, hc1, ?_⟩
          intro hLow hEmp hCap hRoom
          have hLen2 : (p ++ tail2).length < maxDepth := by
            have hPk : (⟨r, ret⟩ :: (p ++ tail1)).length - origSp ≤ peakA' :=
              Nat.le_trans (Nat.le_max_right _ _) hp1
            simp only [List.length_append, List.length_cons] at hPk hRoom ⊢
            omega
          rcases hstep hLow hEmp hCap hRoom with ⟨p', rfl, hSF⟩
          exact ⟨p', rfl, by simp only [stepByteFuel, hT, hLen2, ↓reduceIte]; exact hSF⟩
        · simp only [hlt, ↓reduceIte] at hTr; cases hTr
      | pop =>
        rw [hT] at hTr
        cases p with
        | cons hd tl =>
          simp only [List.cons_append] at hTr ⊢
          have hRec := (ih hd.rule hd.retState tl
                         (min lowW (tl ++ tail1).length) emp cap peakA).1
                         r' s' stk' lowW' emp' cap' peakA' hTr
          rcases hRec with ⟨hl1, hp1, he1, hc1, hstep⟩
          refine ⟨Nat.le_trans hl1 (Nat.min_le_left _ _), hp1, he1, hc1, ?_⟩
          intro hLow hEmp hCap hRoom
          rcases hstep hLow hEmp hCap hRoom with ⟨p', rfl, hSF⟩
          exact ⟨p', rfl, by simp only [stepByteFuel, hT]; exact hSF⟩
        | nil =>
          simp only [List.nil_append] at hTr
          cases tail1 with
          | nil => simp at hTr
          | cons t1 t1Rest =>
            have hM := (stepByteTrack_mono G maxDepth origSp f' t1.rule t1.retState t1Rest (min lowW t1Rest.length)
              emp cap peakA b).1 r' s' stk' lowW' emp' cap' peakA' hTr
            refine .intro (Nat.le_trans hM.1 (Nat.min_le_left _ _))
              (.intro hM.2.2.2 (.intro hM.2.1 (.intro hM.2.2.1 ?_)))
            intro hLow
            have hBad : lowW' ≤ t1Rest.length := Nat.le_trans hM.1 (Nat.min_le_right _ _)
            simp at hLow; omega
    · intro lowW' emp' cap' peakA' hTr
      simp only [stepByteTrack] at hTr
      cases hT : G.trans r s b with
      | dead =>
        rw [hT] at hTr
        cases hTr
        exact ⟨Nat.le_refl _, Nat.le_refl _, id, id, fun _ _ _ _ => by simp [stepByteFuel, hT]⟩
      | shift ns => rw [hT] at hTr; cases hTr
      | shiftPush target ret =>
        rw [hT] at hTr
        by_cases hlt : (p ++ tail1).length < maxDepth
        · simp only [hlt, ↓reduceIte] at hTr; cases hTr
        . simp only [hlt, reduceIte] at hTr; cases hTr
          exact ⟨Nat.le_refl _, Nat.le_refl _, id, fun _ => rfl, fun _ _ hCap _ => by cases hCap⟩
      | push target ret =>
        rw [hT] at hTr
        by_cases hlt : (p ++ tail1).length < maxDepth
        · simp only [hlt, ↓reduceIte] at hTr
          have hRec := (ih target (G.startState target) (⟨r, ret⟩ :: p) lowW emp cap
                         (max peakA ((⟨r, ret⟩ :: (p ++ tail1)).length - origSp))).2
                         lowW' emp' cap' peakA' hTr
          rcases hRec with ⟨hl1, hp1, he1, hc1, hstep⟩
          refine ⟨hl1, Nat.le_trans (Nat.le_max_left _ _) hp1, he1, hc1, ?_⟩
          intro hLow hEmp hCap hRoom
          have hLen2 : (p ++ tail2).length < maxDepth := by
            have hPk : (⟨r, ret⟩ :: (p ++ tail1)).length - origSp ≤ peakA' :=
              Nat.le_trans (Nat.le_max_right _ _) hp1
            simp only [List.length_append, List.length_cons] at hPk hRoom ⊢
            omega
          simp only [stepByteFuel, hT, hLen2, ↓reduceIte]
          exact hstep hLow hEmp hCap hRoom
        . simp only [hlt, reduceIte] at hTr; cases hTr
          exact ⟨Nat.le_refl _, Nat.le_refl _, id, fun _ => rfl, fun _ _ hCap _ => by cases hCap⟩
      | pop =>
        rw [hT] at hTr
        cases p with
        | cons hd tl =>
          simp only [List.cons_append] at hTr ⊢
          have hRec := (ih hd.rule hd.retState tl
                         (min lowW (tl ++ tail1).length) emp cap peakA).2
                         lowW' emp' cap' peakA' hTr
          rcases hRec with ⟨hl1, hp1, he1, hc1, hstep⟩
          refine ⟨Nat.le_trans hl1 (Nat.min_le_left _ _), hp1, he1, hc1, ?_⟩
          intro hLow hEmp hCap hRoom
          simp only [stepByteFuel, hT]
          exact hstep hLow hEmp hCap hRoom
        | nil =>
          simp only [List.nil_append] at hTr ⊢
          cases tail1 with
          | nil =>
            cases hTr
            refine ⟨Nat.le_refl _, Nat.le_refl _, fun _ => rfl, id, ?_⟩
            intro _ hEmp _ _
            rcases hEmp with hF | rfl
            · cases hF
            · simp [stepByteFuel, hT]
          | cons t1 t1Rest =>
            have hM := (stepByteTrack_mono G maxDepth origSp f' t1.rule t1.retState t1Rest (min lowW t1Rest.length)
              emp cap peakA b).2 lowW' emp' cap' peakA' hTr
            refine .intro (Nat.le_trans hM.1 (Nat.min_le_left _ _))
              (.intro hM.2.2.2 (.intro hM.2.1 (.intro hM.2.2.1 ?_)))
            intro hLow
            have hBad : lowW' ≤ t1Rest.length := Nat.le_trans hM.1 (Nat.min_le_right _ _)
            simp at hLow; omega

/-- Helper: `stepByteTrack` never returns `Sum.inl none` and is monotone in `(lowW, emp, cap, peakA)`. -/
private theorem stepByteTrack_no_none (G : PdaGrammar) (maxDepth origSp fuel : Nat)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (lw : Nat) (e c : Bool) (pa : Nat) (b : Byte) :
    stepByteTrack G maxDepth origSp fuel r s stk lw e c pa b ≠ Sum.inl none := by
  induction fuel generalizing r s stk lw e c pa with
  | zero => simp [stepByteTrack]
  | succ f ih =>
    intro h; simp only [stepByteTrack] at h
    cases hT : G.trans r s b <;> rw [hT] at h <;> simp only [] at h
    · cases h
    · cases h
    · by_cases hlt : stk.length < maxDepth
      · simp only [hlt, ↓reduceIte] at h; exact ih _ _ _ _ _ _ _ h
      · simp only [hlt, ↓reduceIte] at h; cases h
    · by_cases hlt : stk.length < maxDepth <;> simp only [hlt, ↓reduceIte] at h <;> cases h
    · cases stk with
      | nil => cases h
      | cons fh ft => exact ih _ _ _ _ _ _ _ h

private theorem simBytesSummary_go_mono (G : PdaGrammar) (maxDepth origSp : Nat)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (lw : Nat) (e c : Bool) (pa : Nat)
    (bs : List Byte) (sm : SimSummary)
    (h : simBytesSummary.go G maxDepth origSp r s stk lw e c pa bs = sm) :
    (origSp - lw ≤ sm.kInspected) ∧ (e = true -> sm.emptyObserved = true) ∧
    (c = true -> sm.hitDepthCap = true) ∧ (pa ≤ sm.maxPeakAbove) := by
  induction bs generalizing r s stk lw e c pa with
  | nil =>
    simp only [simBytesSummary.go] at h; rw [← h]
    exact ⟨Nat.le_refl _, id, id, Nat.le_refl _⟩
  | cons bx bsx ihb =>
    simp only [simBytesSummary.go] at h
    cases hStep : stepByteTrack G maxDepth origSp (maxDepth + G.pMax + 1) r s stk lw e c pa bx with
    | inr q =>
      rcases q with ⟨lw1, e1, c1, pa1⟩; rw [hStep] at h
      have hm := (stepByteTrack_mono G maxDepth origSp _ r s stk lw e c pa bx).2 lw1 e1 c1 pa1 hStep
      rw [← h]; exact ⟨by simp only []; omega, hm.2.1, hm.2.2.1, hm.2.2.2⟩
    | inl o =>
      rw [hStep] at h
      cases o with
      | none => exact (stepByteTrack_no_none G maxDepth origSp _ r s stk lw e c pa bx hStep).elim
      | some q =>
        rcases q with ⟨r1, s1, stk1', lw1, e1, c1, pa1⟩
        have hm := (stepByteTrack_mono G maxDepth origSp _ r s stk lw e c pa bx).1 r1 s1 stk1' lw1 e1 c1 pa1 hStep
        have hr := ihb r1 s1 stk1' lw1 e1 c1 pa1 h
        exact ⟨by omega, fun he => hr.2.1 (hm.2.1 he), fun hc => hr.2.2.1 (hm.2.2.1 hc), Nat.le_trans hm.2.2.2 hr.2.2.2⟩

/-- Multi-byte prefix invariance of `simBytesSummary`. -/
theorem simBytesSummary_equiv (G : PdaGrammar) (maxDepth : Nat)
    (r : RuleId) (s : StateId) (stk1 stk2 : List StackFrame) (bs : List Byte)
    (sum : SimSummary)
    (hSim : simBytesSummary G maxDepth r s stk1 bs = sum)
    (hK : sum.kInspected ≤ stk2.length)
    (hTop : stk1.take sum.kInspected = stk2.take sum.kInspected)
    (hEmp : sum.emptyObserved = false ∨ stk2.length = sum.kInspected)
    (hCap : sum.hitDepthCap = false)
    (hRoom : stk2.length + sum.maxPeakAbove ≤ maxDepth) :
    (stepBytes G maxDepth r s stk2 bs).isSome = sum.ok := by
  have hTake1 : stk1 = stk1.take sum.kInspected ++ stk1.drop sum.kInspected := (List.take_append_drop _ _).symm
  have hTake2 : stk2 = stk1.take sum.kInspected ++ stk2.drop sum.kInspected := by
    rw [hTop]; exact (List.take_append_drop _ _).symm
  have hAux : ∀ r s p lowW emp cap peakA bs (sum : SimSummary),
      simBytesSummary.go G maxDepth stk1.length r s (p ++ stk1.drop sum.kInspected) lowW emp cap peakA bs = sum ->
      (stk1.drop sum.kInspected).length ≤ lowW ->
      (stk1.drop sum.kInspected).length ≤ stk1.length ->
      (sum.emptyObserved = false ∨ stk2.drop sum.kInspected = []) ->
      sum.hitDepthCap = false ->
      (stk2.drop sum.kInspected).length + (stk1.length - (stk1.drop sum.kInspected).length) + sum.maxPeakAbove ≤ maxDepth ->
      (stepBytes G maxDepth r s (p ++ stk2.drop sum.kInspected) bs).isSome = sum.ok := by
    intro r s p lowW emp cap peakA bs
    induction bs generalizing r s p lowW emp cap peakA with
    | nil =>
      intro sum hGo _ _ _ _ _
      simp only [simBytesSummary.go] at hGo
      rw [← hGo]; rfl
    | cons b rest ih =>
      intro sum hGo hLowW hTailLe hEmp2 hCap2 hRoom2
      simp only [simBytesSummary.go] at hGo
      cases hTr : stepByteTrack G maxDepth stk1.length (maxDepth + G.pMax + 1) r s
                    (p ++ stk1.drop sum.kInspected) lowW emp cap peakA b with
      | inr quad =>
        rcases quad with ⟨lowW', emp', cap', peakA'⟩
        rw [hTr] at hGo
        have hEq : sum = ⟨false, stk1.length - lowW', emp', cap', peakA'⟩ := hGo.symm
        have hLow' : (stk1.drop sum.kInspected).length ≤ lowW' := by
          have : sum.kInspected = stk1.length - lowW' := by rw [hEq]
          simp only [List.length_drop, this]; omega
        have hEmp' : emp' = false ∨ stk2.drop sum.kInspected = [] := by
          have : sum.emptyObserved = emp' := by rw [hEq]
          rwa [this] at hEmp2
        have hCap' : cap' = false := by
          have : sum.hitDepthCap = cap' := by rw [hEq]
          rwa [this] at hCap2
        have hRm' : (stk2.drop sum.kInspected).length + (stk1.length - (stk1.drop sum.kInspected).length) + peakA' ≤ maxDepth := by
          have : sum.maxPeakAbove = peakA' := by rw [hEq]
          rwa [this] at hRoom2
        have hNone := (stepByteTrack_prefix_inv G maxDepth stk1.length (maxDepth + G.pMax + 1)
                         r s p (stk1.drop sum.kInspected) (stk2.drop sum.kInspected)
                         lowW emp cap peakA b hTailLe).2 lowW' emp' cap' peakA' hTr
        have hSB : stepByte G maxDepth r s (p ++ stk2.drop sum.kInspected) b = none :=
          hNone.2.2.2.2 hLow' hEmp' hCap' hRm'
        have hOk : sum.ok = false := by rw [hEq]
        simp only [stepBytes, hSB, hOk]; rfl
      | inl opt =>
        rw [hTr] at hGo
        cases opt with
        | none => exact (stepByteTrack_no_none G maxDepth stk1.length _ r s _ lowW emp cap peakA b hTr).elim
        | some sept =>
          rcases sept with ⟨r', s', stk', lowW', emp', cap', peakA'⟩
          have hGM := simBytesSummary_go_mono G maxDepth stk1.length r' s' stk' lowW' emp' cap' peakA' rest sum hGo
          have hLow' : (stk1.drop sum.kInspected).length ≤ lowW' := by
            simp only [List.length_drop]; omega
          have hEmp' : emp' = false ∨ stk2.drop sum.kInspected = [] := by
            cases emp' with
            | false => exact Or.inl rfl
            | true =>
              have hSO := hGM.2.1 rfl
              rcases hEmp2 with hF | hNil
              · rw [hSO] at hF; cases hF
              · exact Or.inr hNil
          have hCap' : cap' = false := by
            cases cap' with
            | false => rfl
            | true => have hSC := hGM.2.2.1 rfl; rw [hSC] at hCap2; cases hCap2
          have hRm' : (stk2.drop sum.kInspected).length + (stk1.length - (stk1.drop sum.kInspected).length) + peakA' ≤ maxDepth := by
            have := hGM.2.2.2; omega
          have hInv := (stepByteTrack_prefix_inv G maxDepth stk1.length (maxDepth + G.pMax + 1)
                          r s p (stk1.drop sum.kInspected) (stk2.drop sum.kInspected)
                          lowW emp cap peakA b hTailLe).1 r' s' stk' lowW' emp' cap' peakA' hTr
          rcases hInv.2.2.2.2 hLow' hEmp' hCap' hRm' with ⟨p', rfl, hSF⟩
          simp only [stepBytes, stepByte, hSF]
          exact ih r' s' p' lowW' emp' cap' peakA' sum hGo hLow' hTailLe hEmp2 hCap2 hRoom2
  have hDropNil : sum.emptyObserved = false ∨ stk2.drop sum.kInspected = [] := by
    rcases hEmp with hF | hEq
    · exact Or.inl hF
    · exact Or.inr (List.drop_eq_nil_of_le (by omega))
  have hRmInit : (stk2.drop sum.kInspected).length + (stk1.length - (stk1.drop sum.kInspected).length) + sum.maxPeakAbove ≤ maxDepth := by
    simp only [List.length_drop]
    have hK1 : sum.kInspected ≤ stk1.length := by
      have : (stk1.take sum.kInspected).length = (stk2.take sum.kInspected).length := congrArg List.length hTop
      simp [List.length_take] at this; omega
    omega
  rw [hTake2]
  have hSim' : simBytesSummary.go G maxDepth stk1.length r s
      (stk1.take sum.kInspected ++ stk1.drop sum.kInspected) stk1.length false false 0 bs = sum := by
    rw [← hTake1]; exact hSim
  exact hAux r s (stk1.take sum.kInspected) stk1.length false false 0 bs sum hSim'
    (by simp [List.length_drop]) (by simp [List.length_drop]) hDropNil hCap hRmInit

/-- Helper: if `emptyObserved` becomes true during `simBytesSummary`, then `lowW` reached `0`,
    so `sm.kInspected = stk.length`; and in all cases `sm.kInspected ≤ stk.length`. -/
theorem simBytesSummary_emp_eq_len (G : PdaGrammar) (maxDepth : Nat)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (bs : List Byte) :
    let sm := simBytesSummary G maxDepth r s stk bs
    sm.kInspected ≤ stk.length ∧ (sm.emptyObserved = true -> sm.kInspected = stk.length) := by
  have hStep : ∀ f r s cur lw e c pa b,
      lw ≤ cur.length ->
      (e = true -> lw = 0) ->
      (∀ r' s' cur' lw' e' c' pa',
        stepByteTrack G maxDepth stk.length f r s cur lw e c pa b = Sum.inl (some (r', s', cur', lw', e', c', pa')) ->
        lw' ≤ cur'.length ∧ (e' = true -> lw' = 0)) ∧
      (∀ lw' e' c' pa',
        stepByteTrack G maxDepth stk.length f r s cur lw e c pa b = Sum.inr (lw', e', c', pa') ->
        (e' = true -> lw' = 0)) := by
    intro f; induction f with
    | zero =>
      intro r s cur lw e c pa b hlw he
      exact ⟨fun _ _ _ _ _ _ _ h => by simp [stepByteTrack] at h,
             fun _ _ _ _ h => by simp only [stepByteTrack, Sum.inr.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact he⟩
    | succ f' ih =>
      intro r s cur lw e c pa b hlw he
      constructor
      · intro r' s' cur' lw' e' c' pa' h; simp only [stepByteTrack] at h
        cases hT : G.trans r s b <;> rw [hT] at h <;> simp only [] at h
        · cases h
        . cases h; exact (.intro hlw he)
        · by_cases hlt : cur.length < maxDepth
          · simp only [hlt, ↓reduceIte] at h
            exact (ih _ _ (⟨r, _⟩ :: cur) lw e c _ b (by simp; omega) he).1 _ _ _ _ _ _ _ h
          · simp only [hlt, ↓reduceIte] at h; cases h
        · by_cases hlt : cur.length < maxDepth
          . simp only [hlt, reduceIte] at h; cases h; exact (.intro (by simp; omega) he)
          · simp only [hlt, ↓reduceIte] at h; cases h
        · cases cur with
          | nil => cases h
          | cons fh ft =>
            exact (ih fh.rule fh.retState ft (min lw ft.length) e c pa b (Nat.min_le_right _ _)
                    (fun hE => by rw [he hE]; simp)).1 _ _ _ _ _ _ _ h
      · intro lw' e' c' pa' h; simp only [stepByteTrack] at h
        cases hT : G.trans r s b <;> rw [hT] at h <;> simp only [] at h
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact he
        · cases h
        · by_cases hlt : cur.length < maxDepth
          · simp only [hlt, ↓reduceIte] at h
            exact (ih _ _ (⟨r, _⟩ :: cur) lw e c _ b (by simp; omega) he).2 _ _ _ _ h
          · simp only [hlt, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact he
        · by_cases hlt : cur.length < maxDepth
          · simp only [hlt, ↓reduceIte] at h; cases h
          · simp only [hlt, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact he
        · cases cur with
          | nil =>
            simp only [Sum.inr.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
            intro _; simp at hlw; exact hlw
          | cons fh ft =>
            exact (ih fh.rule fh.retState ft (min lw ft.length) e c pa b (Nat.min_le_right _ _)
                    (fun hE => by rw [he hE]; simp)).2 _ _ _ _ h
  have hGo : ∀ r s cur lw e c pa bs,
      lw ≤ cur.length -> (e = true -> lw = 0) ->
      let sm := simBytesSummary.go G maxDepth stk.length r s cur lw e c pa bs
      sm.kInspected ≤ stk.length ∧ (sm.emptyObserved = true -> sm.kInspected = stk.length) := by
    intro r s cur lw e c pa bs
    induction bs generalizing r s cur lw e c pa with
    | nil =>
      intro _ he; simp only [simBytesSummary.go]
      exact ⟨Nat.sub_le _ _, fun hE => by rw [he hE]; simp⟩
    | cons b rest ih =>
      intro hlw he; simp only [simBytesSummary.go]
      cases hTr : stepByteTrack G maxDepth stk.length (maxDepth + G.pMax + 1) r s cur lw e c pa b with
      | inr q =>
        rcases q with ⟨lw', e', c', pa'⟩
        have hE' := (hStep _ r s cur lw e c pa b hlw he).2 lw' e' c' pa' hTr
        exact ⟨Nat.sub_le _ _, fun h => by rw [hE' h]; simp⟩
      | inl o =>
        cases o with
        | none => exact ⟨Nat.sub_le _ _, fun h => by rw [he h]; simp⟩
        | some q =>
          rcases q with ⟨r', s', cur', lw', e', c', pa'⟩
          have h1 := (hStep _ r s cur lw e c pa b hlw he).1 r' s' cur' lw' e' c' pa' hTr
          exact ih r' s' cur' lw' e' c' pa' h1.1 h1.2
  exact hGo r s stk stk.length false false 0 bs (Nat.le_refl _) (fun h => by cases h)

/-- Concrete recursive failure-inclusive uncertain-token evaluator (clean structural recursion for fast kernel checking). -/
def evalUncertainRec (G : PdaGrammar) (V : Vocab) (maxDepth : Nat) (r : RuleId) (s : StateId)
    (stk : List StackFrame) : List Nat -> (List Nat × Nat × Bool × Bool × Nat)
  | [] => ([], 0, false, false, 0)
  | t :: rest =>
    let (acc, kR, eR, cR, pR) := evalUncertainRec G V maxDepth r s stk rest
    if t ≥ V.vocabSize || V.isEos t || V.isSpecial t || (V.bytesOf t).isEmpty then
      (acc, kR, eR, cR, pR)
    else
      let sm := simBytesSummary G maxDepth r s stk (V.bytesOf t)
      (if sm.ok then t :: acc else acc,
       max sm.kInspected kR, sm.emptyObserved || eR, sm.hitDepthCap || cR, max sm.maxPeakAbove pR)

private theorem evalUncertainRec_k_le (G : PdaGrammar) (V : Vocab) (maxDepth : Nat)
    (r : RuleId) (s : StateId) (stk : List StackFrame) (ts : List Nat) :
    (evalUncertainRec G V maxDepth r s stk ts).2.1 ≤ stk.length := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t rest ih =>
    simp only [evalUncertainRec]
    split
    · exact ih
    · exact Nat.max_le.mpr ⟨(simBytesSummary_emp_eq_len G maxDepth r s stk (V.bytesOf t)).1, ih⟩

/-- **Theorem 4 (`delta_cache_insert_lookup_equiv`)**:
    Evaluating `uncToks` via a failure-inclusive Delta Cache entry inserted at `stk1`
    and looked up at ANY `stk2` passing the exact Section 3.3 hit predicate produces the
    **exact same accepted delta list** as fresh uncached evaluation at `stk2`. -/
theorem delta_cache_insert_lookup_equiv (G : PdaGrammar) (V : Vocab) (maxDepth : Nat)
    (r : RuleId) (s : StateId) (stk1 stk2 : List StackFrame) (uncToks : List Nat)
    (hNoEos : ∀ t ∈ uncToks, V.isEos t = false)
    (delta : List Nat) (kMax : Nat) (empAny capAny : Bool) (pkMax : Nat)
    (hInsert : evalUncertainRec G V maxDepth r s stk1 uncToks = (delta, kMax, empAny, capAny, pkMax))
    (hHitK : kMax ≤ stk2.length)
    (hHitTop : stk1.take kMax = stk2.take kMax)
    (hHitEmp : empAny = false ∨ stk2.length = kMax)
    (hHitCap : capAny = false)
    (hHitRoom : stk2.length + pkMax ≤ maxDepth) :
    delta = uncToks.filter (fun t => (stepToken G V maxDepth ⟨r, s, stk2, false⟩ t).isSome) := by
  induction uncToks generalizing delta kMax empAny capAny pkMax with
  | nil =>
    simp only [evalUncertainRec, Prod.mk.injEq] at hInsert
    rw [← hInsert.1]; rfl
  | cons t rest ih =>
    simp only [evalUncertainRec] at hInsert
    have hTEos : V.isEos t = false := hNoEos t (List.mem_cons_self ..)
    have hRestNE : ∀ x ∈ rest, V.isEos x = false := fun x hx => hNoEos x (List.mem_cons_of_mem t hx)
    cases hRec : evalUncertainRec G V maxDepth r s stk1 rest with
    | mk acc rest4 =>
      rcases rest4 with ⟨kR, eR, cR, pR⟩
      rw [hRec] at hInsert; simp only [] at hInsert
      by_cases hBad : (t ≥ V.vocabSize || V.isEos t || V.isSpecial t || (V.bytesOf t).isEmpty) = true
      · simp only [hBad, ↓reduceIte, Prod.mk.injEq] at hInsert
        rcases hInsert with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hNotLeg : (stepToken G V maxDepth ⟨r, s, stk2, false⟩ t).isSome = false := by
          unfold stepToken
          simp only [Bool.false_eq_true, ↓reduceIte, hTEos]
          by_cases h1 : t ≥ V.vocabSize
          · simp [h1]
          · simp only [h1, ↓reduceIte]
            have h3 : (V.isSpecial t || (V.bytesOf t).isEmpty) = true := by
              cases hsp : V.isSpecial t <;> cases hem : (V.bytesOf t).isEmpty <;> simp_all
            simp [h3]
        simp only [List.filter_cons, hNotLeg, Bool.false_eq_true, ↓reduceIte]
        exact ih hRestNE acc kR eR cR pR hRec hHitK hHitTop hHitEmp hHitCap hHitRoom
      . simp only [hBad, Bool.false_eq_true, reduceIte] at hInsert; cases hInsert
        have hSmEmpLen := simBytesSummary_emp_eq_len G maxDepth r s stk1 (V.bytesOf t)
        generalize hSmDef : simBytesSummary G maxDepth r s stk1 (V.bytesOf t) = sm at hHitK hHitTop hHitEmp hHitCap hHitRoom hSmEmpLen ⊢
        have hKRLe : kR ≤ stk1.length := by
          have := evalUncertainRec_k_le G V maxDepth r s stk1 rest; rw [hRec] at this; exact this
        have hSmK : sm.kInspected ≤ stk2.length := by omega
        have hSmTop : stk1.take sm.kInspected = stk2.take sm.kInspected := by
          have hLe : sm.kInspected ≤ max sm.kInspected kR := Nat.le_max_left _ _
          have := congrArg (List.take sm.kInspected) hHitTop
          simpa [List.take_take, Nat.min_eq_left hLe] using this
        have hSmEmp : sm.emptyObserved = false ∨ stk2.length = sm.kInspected := by
          cases hSE : sm.emptyObserved with
          | false => exact Or.inl rfl
          | true =>
            rcases hHitEmp with hF | hLenEq
            · rw [hSE] at hF; simp at hF
            · right; have hEqLen := hSmEmpLen.2 hSE; omega
        have hSmCap : sm.hitDepthCap = false := by cases hSC : sm.hitDepthCap <;> simp_all
        have hSmRm : stk2.length + sm.maxPeakAbove ≤ maxDepth := by omega
        have hEqSB := simBytesSummary_equiv G maxDepth r s stk1 stk2 (V.bytesOf t) sm hSmDef
                        hSmK hSmTop hSmEmp hSmCap hSmRm
        have hNotGe : ¬ (t ≥ V.vocabSize) := by intro hx; simp [hx] at hBad
        have hNotSpec : V.isSpecial t = false := by cases hx : V.isSpecial t <;> simp_all
        have hNotEmp : (V.bytesOf t).isEmpty = false := by cases hx : (V.bytesOf t).isEmpty <;> simp_all
        have hST : (stepToken G V maxDepth ⟨r, s, stk2, false⟩ t).isSome = sm.ok := by
          unfold stepToken
          simp only [Bool.false_eq_true, ↓reduceIte, hNotGe, hTEos, hNotSpec, hNotEmp, Bool.or_self]
          rw [← hEqSB]
          cases stepBytes G maxDepth r s stk2 (V.bytesOf t) <;> rfl
        have hRK : kR ≤ stk2.length := by omega
        have hRTop : stk1.take kR = stk2.take kR := by
          have hLe : kR ≤ max sm.kInspected kR := Nat.le_max_right _ _
          have := congrArg (List.take kR) hHitTop
          simpa [List.take_take, Nat.min_eq_left hLe] using this
        have hREmp : eR = false ∨ stk2.length = kR := by
          cases hER : eR with
          | false => exact Or.inl rfl
          | true =>
            rcases hHitEmp with hF | hLenEq
            · rw [hER] at hF; simp at hF
            · right
              have hEmpRest : ∀ l, (evalUncertainRec G V maxDepth r s stk1 l).2.2.1 = true ->
                  (evalUncertainRec G V maxDepth r s stk1 l).2.1 = stk1.length := by
                intro l; induction l with
                | nil => intro h0; simp [evalUncertainRec] at h0
                | cons y ys ihy =>
                  intro h0; simp only [evalUncertainRec] at h0 ⊢
                  by_cases hBy : (y ≥ V.vocabSize || V.isEos y || V.isSpecial y || (V.bytesOf y).isEmpty) = true
                  · simp only [hBy, ↓reduceIte] at h0 ⊢; exact ihy h0
                  · simp only [hBy, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h0 ⊢
                    have hLy := (simBytesSummary_emp_eq_len G maxDepth r s stk1 (V.bytesOf y)).1
                    have hLyst := evalUncertainRec_k_le G V maxDepth r s stk1 ys
                    change _ ≤ stk1.length at hLyst
                    rcases h0 with h1 | h2
                    · have hEqY := (simBytesSummary_emp_eq_len G maxDepth r s stk1 (V.bytesOf y)).2 h1
                      exact Nat.le_antisymm (Nat.max_le.mpr ⟨hLy, hLyst⟩) (hEqY ▸ Nat.le_max_left _ _)
                    · have hEqYs := ihy h2
                      exact Nat.le_antisymm (Nat.max_le.mpr ⟨hLy, hLyst⟩) (hEqYs ▸ Nat.le_max_right _ _)
              have hKEq := hEmpRest rest (by rw [hRec]; exact hER)
              rw [hRec] at hKEq; simp only [] at hKEq
              have hSmLe := hSmEmpLen.1; omega
        have hRCap : cR = false := by cases hCR : cR <;> simp_all
        have hRRm : stk2.length + pR ≤ maxDepth := by omega
        have hIH := ih hRestNE acc kR eR cR pR hRec hRK hRTop hREmp hRCap hRRm
        simp only [List.filter_cons, hST, hIH]

end AlienFSM

