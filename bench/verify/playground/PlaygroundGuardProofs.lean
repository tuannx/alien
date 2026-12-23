/-
  Formal safety proofs for AlienPic Full-Stack Wasm Playground on AlienOS:
    1. AlienDW dual-layer resource guard (`examples/alienpic/playground/wh_guard.aln`)
    2. AlienOS Wasm32 host trap-recovery & fail-closed state machine (`playground_os_host.mjs`)
    3. Wasm32 linear-memory bounds & buffer disjointness (`playground_wasm_rt.mjs`)

  Init-only Lean 4.36.0, zero external imports, zero `sorry`, zero custom axioms.
  Every public theorem is audited via `#print axioms` at the bottom of this file.
-/

set_option maxRecDepth 4096

namespace PlaygroundGuardProofs

-- ===========================================================================
-- Part 1: AlienDW wh_guard Dual-Layer Resource Guard Invariants
-- ===========================================================================

def WH_MAX_SCAN_ROWS  : Nat := 66536
def WH_MAX_PROJ_COLS  : Nat := 24
def WH_MAX_AGGS       : Nat := 16
def WH_MAX_WINS       : Nat := 8
def WH_MAX_WIN_ROWS   : Nat := 2048
def WH_MAX_CTES       : Nat := 4
def WH_MAX_MEM_BUDGET : Nat := 16777216
def WH_MAX_DIM_ROWS   : Nat := 4096
def WH_MAX_AQL_NODES  : Nat := 512

/-- Iterative worklist AST node counter model matching wh_guard/count-sexp-nodes-wl. -/
def guardAqlNodes (nodes : Nat) : Option Nat :=
  if nodes ≤ WH_MAX_AQL_NODES then some nodes else none

theorem wh_guard_ast_nodes_bounded (nodes res : Nat) (h : guardAqlNodes nodes = some res) :
    res ≤ WH_MAX_AQL_NODES := by
  simp only [guardAqlNodes] at h
  split at h; (. injection h with hr; subst hr; assumption); . cases h

structure PlanSummary where
  rows     : Nat
  cols     : Nat
  joins    : Nat
  ctes     : Nat
  cteBytes : Nat
  deriving DecidableEq, Repr

inductive PlanOp where
  | scan (rows cols : Nat) (isDim : Bool)
  | filter (child : PlanOp)
  | project (child : PlanOp) (outCols : Nat)
  | hashAgg (child : PlanOp) (keyCols aggCount workBytes : Nat)
  | window (child : PlanOp) (winCount outCols workBytes : Nat)
  | hashJoin (left right : PlanOp) (rightIsDim : Bool) (outCols rightRowBytes : Nat)
  | sort (child : PlanOp) (workBytes : Nat)
  | limit (child : PlanOp) (lim : Nat)
  | cteBind (binding body : PlanOp) (matBytes : Nat)
  | setOp (left right : PlanOp) (workBytes : Nat)

def guardPlan : PlanOp → Option PlanSummary
  | .scan rows cols isDim =>
    if rows ≤ WH_MAX_SCAN_ROWS ∧ cols ≤ WH_MAX_PROJ_COLS ∧ (!isDim ∨ rows ≤ WH_MAX_DIM_ROWS) then
      some { rows := rows, cols := cols, joins := 0, ctes := 0, cteBytes := 0 }
    else none
  | .filter child => guardPlan child
  | .project child outCols =>
    match guardPlan child with
    | none => none
    | some s =>
      if outCols ≤ WH_MAX_PROJ_COLS then some { s with cols := outCols } else none
  | .hashAgg child keyCols aggCount workBytes =>
    match guardPlan child with
    | none => none
    | some s =>
      let outCols := keyCols + aggCount
      if aggCount ≤ WH_MAX_AGGS ∧ outCols ≤ WH_MAX_PROJ_COLS ∧ workBytes ≤ WH_MAX_MEM_BUDGET then
        some { s with cols := outCols }
      else none
  | .window child winCount outCols workBytes =>
    match guardPlan child with
    | none => none
    | some s =>
      if winCount ≤ WH_MAX_WINS ∧ s.rows ≤ WH_MAX_WIN_ROWS ∧
         outCols ≤ WH_MAX_PROJ_COLS ∧ workBytes ≤ WH_MAX_MEM_BUDGET then
        some { s with cols := outCols }
      else none
  | .hashJoin left right rightIsDim outCols rightRowBytes =>
    match guardPlan left, guardPlan right with
    | some sl, some sr =>
      if rightIsDim ∧ sr.rows ≤ WH_MAX_DIM_ROWS ∧
         sr.rows * rightRowBytes ≤ WH_MAX_MEM_BUDGET ∧
         sl.joins + sr.joins + 1 ≤ 1 ∧
         sl.ctes + sr.ctes ≤ WH_MAX_CTES ∧
         sl.cteBytes + sr.cteBytes ≤ WH_MAX_MEM_BUDGET ∧
         outCols ≤ WH_MAX_PROJ_COLS then
        some {
          rows := sl.rows,
          cols := outCols,
          joins := sl.joins + sr.joins + 1,
          ctes := sl.ctes + sr.ctes,
          cteBytes := sl.cteBytes + sr.cteBytes
        }
      else none
    | _, _ => none
  | .sort child workBytes =>
    match guardPlan child with
    | none => none
    | some s => if workBytes ≤ WH_MAX_MEM_BUDGET then some s else none
  | .limit child lim =>
    match guardPlan child with
    | none => none
    | some s => some { s with rows := Nat.min s.rows lim }
  | .cteBind binding body matBytes =>
    match guardPlan binding, guardPlan body with
    | some sb, some sy =>
      let totalCtes := sb.ctes + sy.ctes + 1
      let totalBytes := sb.cteBytes + sy.cteBytes + matBytes
      if totalCtes ≤ WH_MAX_CTES ∧ totalBytes ≤ WH_MAX_MEM_BUDGET ∧
         sb.joins + sy.joins ≤ 1 then
        some {
          rows := sy.rows,
          cols := sy.cols,
          joins := sb.joins + sy.joins,
          ctes := totalCtes,
          cteBytes := totalBytes
        }
      else none
    | _, _ => none
  | .setOp left right workBytes =>
    match guardPlan left, guardPlan right with
    | some sl, some sr =>
      let totalRows := sl.rows + sr.rows
      if totalRows ≤ WH_MAX_SCAN_ROWS ∧ workBytes ≤ WH_MAX_MEM_BUDGET ∧
         sl.joins + sr.joins ≤ 1 ∧
         sl.ctes + sr.ctes ≤ WH_MAX_CTES ∧
         sl.cteBytes + sr.cteBytes ≤ WH_MAX_MEM_BUDGET then
        some {
          rows := totalRows,
          cols := Nat.min sl.cols sr.cols,
          joins := sl.joins + sr.joins,
          ctes := sl.ctes + sr.ctes,
          cteBytes := sl.cteBytes + sr.cteBytes
        }
      else none
    | _, _ => none

def summaryBounded (s : PlanSummary) : Prop :=
  s.rows ≤ WH_MAX_SCAN_ROWS ∧
  s.cols ≤ WH_MAX_PROJ_COLS ∧
  s.joins ≤ 1 ∧
  s.ctes ≤ WH_MAX_CTES ∧
  s.cteBytes ≤ WH_MAX_MEM_BUDGET

private theorem guardPlan_bounded_aux :
    ∀ (p : PlanOp) (s : PlanSummary), guardPlan p = some s → summaryBounded s := by
  intro p; induction p with
  | scan rows cols isDim =>
    intro s h; simp only [guardPlan] at h; split at h
    · injection h with hs; subst hs
      simp only [summaryBounded, WH_MAX_CTES, WH_MAX_MEM_BUDGET] at *
      omega
    · cases h
  | filter child ih => intro s h; exact ih s h
  | project child outCols ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan child with
    | none => rw [hc] at h; cases h
    | some sc =>
      rw [hc] at h; dsimp only at h; have hsc := ih sc hc; split at h
      (. injection h with hs; subst hs; simp only [summaryBounded] at hsc |-; omega); . cases h
  | hashAgg child keyCols aggCount workBytes ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan child with
    | none => rw [hc] at h; cases h
    | some sc =>
      rw [hc] at h; dsimp only at h; have hsc := ih sc hc; split at h
      (. injection h with hs; subst hs; simp only [summaryBounded] at hsc |-; omega); . cases h
  | window child winCount outCols workBytes ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan child with
    | none => rw [hc] at h; cases h
    | some sc =>
      rw [hc] at h; dsimp only at h; have hsc := ih sc hc; split at h
      (. injection h with hs; subst hs; simp only [summaryBounded] at hsc |-; omega); . cases h
  | hashJoin left right rightIsDim outCols rightRowBytes ihl ihr =>
    intro s h; simp only [guardPlan] at h; cases hl : guardPlan left with
    | none => rw [hl] at h; cases h
    | some sl =>
      cases hr : guardPlan right with
      | none => rw [hl, hr] at h; cases h
      | some sr =>
        rw [hl, hr] at h; dsimp only at h; have hsl := ihl sl hl; split at h
        (. injection h with hs; subst hs; simp only [summaryBounded] at hsl |-; omega); . cases h
  | sort child workBytes ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan child with
    | none => rw [hc] at h; cases h
    | some sc =>
      rw [hc] at h; dsimp only at h; have hsc := ih sc hc; split at h; . injection h with hs; subst hs; exact hsc
      . cases h
  | limit child lim ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan child with
    | none => rw [hc] at h; cases h
    | some sc =>
      rw [hc] at h; dsimp only at h; have hsc := ih sc hc; injection h with hs; subst hs
      simp only [summaryBounded] at hsc |-; have hm : Nat.min sc.rows lim <= sc.rows := Nat.min_le_left _ _; omega
  | cteBind binding body matBytes ihb ihy =>
    intro s h; simp only [guardPlan] at h; cases hb : guardPlan binding with
    | none => rw [hb] at h; cases h
    | some sb =>
      cases hy : guardPlan body with
      | none => rw [hb, hy] at h; cases h
      | some sy =>
        rw [hb, hy] at h; dsimp only at h; have hsy := ihy sy hy; split at h
        (. injection h with hs; subst hs; simp only [summaryBounded] at hsy |-; omega); . cases h
  | setOp left right workBytes ihl ihr =>
    intro s h; simp only [guardPlan] at h; cases hl : guardPlan left with
    | none => rw [hl] at h; cases h
    | some sl =>
      cases hr : guardPlan right with
      | none => rw [hl, hr] at h; cases h
      | some sr =>
        rw [hl, hr] at h; dsimp only at h; have hsl := ihl sl hl; split at h
        · injection h with hs; subst hs
          simp only [summaryBounded] at hsl |-; have hm : Nat.min sl.cols sr.cols <= sl.cols := Nat.min_le_left _ _
          omega
        . cases h

theorem wh_guard_sound_rows (p : PlanOp) (s : PlanSummary) (h : guardPlan p = some s) :
    s.rows ≤ WH_MAX_SCAN_ROWS := (guardPlan_bounded_aux p s h).1

theorem wh_guard_sound_cols (p : PlanOp) (s : PlanSummary) (h : guardPlan p = some s) :
    s.cols ≤ WH_MAX_PROJ_COLS := (guardPlan_bounded_aux p s h).2.1

theorem wh_guard_sound_joins (p : PlanOp) (s : PlanSummary) (h : guardPlan p = some s) :
    s.joins ≤ 1 := (guardPlan_bounded_aux p s h).2.2.1

theorem wh_guard_sound_ctes (p : PlanOp) (s : PlanSummary) (h : guardPlan p = some s) :
    s.ctes ≤ WH_MAX_CTES ∧ s.cteBytes ≤ WH_MAX_MEM_BUDGET :=
  ⟨(guardPlan_bounded_aux p s h).2.2.2.1, (guardPlan_bounded_aux p s h).2.2.2.2⟩

def allWindowsBounded : PlanOp → Prop
  | .scan _ _ _ => True
  | .filter c => allWindowsBounded c
  | .project c _ => allWindowsBounded c
  | .hashAgg c _ _ _ => allWindowsBounded c
  | .window c winCount _ workBytes =>
    allWindowsBounded c ∧
    winCount ≤ WH_MAX_WINS ∧
    workBytes ≤ WH_MAX_MEM_BUDGET ∧
    ∃ sc, guardPlan c = some sc ∧ sc.rows ≤ WH_MAX_WIN_ROWS ∧ sc.rows * sc.rows ≤ 4194304
  | .hashJoin l r _ _ _ => allWindowsBounded l ∧ allWindowsBounded r
  | .sort c _ => allWindowsBounded c
  | .limit c _ => allWindowsBounded c
  | .cteBind b y _ => allWindowsBounded b ∧ allWindowsBounded y
  | .setOp l r _ => allWindowsBounded l ∧ allWindowsBounded r

theorem wh_guard_all_windows_bounded :
    ∀ (p : PlanOp) (s : PlanSummary), guardPlan p = some s → allWindowsBounded p := by
  intro p; induction p with
  | scan _ _ _ => intro _ _; trivial
  | filter c ih => intro s h; exact ih s h
  | project c _ ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan c with
    | none => rw [hc] at h; cases h
    | some sc => exact ih sc hc
  | hashAgg c _ _ _ ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan c with
    | none => rw [hc] at h; cases h
    | some sc => exact ih sc hc
  | window c winCount outCols workBytes ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan c with
    | none => rw [hc] at h; cases h
    | some sc =>
      rw [hc] at h; dsimp only at h; split at h
      · rename_i hcond
        refine .intro (ih sc hc) (.intro hcond.1 (.intro hcond.2.2.2 (.intro sc (.intro hc (.intro hcond.2.1 ?_)))))
        have hr : sc.rows <= 2048 := hcond.2.1; exact Nat.mul_le_mul hr hr
      . cases h
  | hashJoin l r _ _ _ ihl ihr =>
    intro s h; simp only [guardPlan] at h; cases hl : guardPlan l with
    | none => rw [hl] at h; cases h
    | some sl =>
      cases hr : guardPlan r with
      | none => rw [hl, hr] at h; cases h
      | some sr => exact .intro (ihl sl hl) (ihr sr hr)
  | sort c _ ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan c with
    | none => rw [hc] at h; cases h
    | some sc => exact ih sc hc
  | limit c _ ih =>
    intro s h; simp only [guardPlan] at h; cases hc : guardPlan c with
    | none => rw [hc] at h; cases h
    | some sc => exact ih sc hc
  | cteBind b y _ ihb ihy =>
    intro s h; simp only [guardPlan] at h; cases hb : guardPlan b with
    | none => rw [hb] at h; cases h
    | some sb =>
      cases hy : guardPlan y with
      | none => rw [hb, hy] at h; cases h
      | some sy => exact .intro (ihb sb hb) (ihy sy hy)
  | setOp l r _ ihl ihr =>
    intro s h; simp only [guardPlan] at h; cases hl : guardPlan l with
    | none => rw [hl] at h; cases h
    | some sl =>
      cases hr : guardPlan r with
      | none => rw [hl, hr] at h; cases h
      | some sr => exact .intro (ihl sl hl) (ihr sr hr)

theorem wh_guard_join_no_cartesian
    (l r : PlanOp) (rightIsDim : Bool) (outCols rightRowBytes : Nat) (s : PlanSummary)
    (h : guardPlan (.hashJoin l r rightIsDim outCols rightRowBytes) = some s) :
    rightIsDim = true ∧
    ∃ sl sr, guardPlan l = some sl ∧ guardPlan r = some sr ∧
      sr.rows ≤ WH_MAX_DIM_ROWS ∧ sr.rows * rightRowBytes ≤ WH_MAX_MEM_BUDGET ∧ s.rows = sl.rows := by
  simp only [guardPlan] at h; cases hl : guardPlan l with
  | none => rw [hl] at h; cases h
  | some sl =>
    cases hr : guardPlan r with
    | none => rw [hl, hr] at h; cases h
    | some sr =>
      rw [hl, hr] at h; dsimp only at h; split at h
      · rename_i hcond
        injection h with hs; subst hs
        exact ⟨hcond.1, sl, sr, rfl, rfl, hcond.2.1, hcond.2.2.1, rfl⟩
      . cases h

-- ===========================================================================
-- Part 2: AlienOS Host Trap-Recovery, Explicit Reboot & Fail-Closed State Machine
-- ===========================================================================

structure OsHostState where
  bootId             : Nat
  framedRo           : Bool
  kernelFramedRo     : Bool
  opRevoked          : List Nat
  kernelRevoked      : List Nat
  opRevokedSlots     : List Nat
  kernelRevokedSlots : List Nat
  faulted            : Bool
  deriving DecidableEq, Repr

inductive OsEvent where
  | execOk
  | opRevoke (obj : Nat) (ok : Bool)
  | opRevokeSlot (slotKey : Nat) (ok : Bool)
  | latchRo (ok : Bool)
  | trapRecover (bootOk snapOk reRevokeOk latchOk : Bool)
  | operatorReboot (rebootOk snapOk : Bool)

def initOsHost (framedRo : Bool) : OsHostState :=
  { bootId := 1, framedRo := framedRo, kernelFramedRo := framedRo,
    opRevoked := [], kernelRevoked := [],
    opRevokedSlots := [], kernelRevokedSlots := [], faulted := false }

def rehydrateKernel (s : OsHostState) (bootOk snapOk reRevokeOk latchOk : Bool) : OsHostState :=
  -- Matches playground_os_host.mjs recoverFromTrap:
  -- 1. Instantiate & boot fresh kernel (bootId + 1)
  -- 2. Re-revoke every operator-revoked object AND durable revoked slot BEFORE re-latching framed_ro
  -- 3. Re-latch framed_ro if s.framedRo = true
  -- 4. On ANY failure, fail closed (faulted := true, clear kernel handles)
  if bootOk && snapOk && reRevokeOk && (!s.framedRo || latchOk) then
    { bootId := s.bootId + 1,
      framedRo := s.framedRo,
      kernelFramedRo := s.framedRo,
      opRevoked := s.opRevoked,
      kernelRevoked := s.opRevoked,
      opRevokedSlots := s.opRevokedSlots,
      kernelRevokedSlots := s.opRevokedSlots,
      faulted := false }
  else
    { bootId := s.bootId + 1,
      framedRo := s.framedRo,
      kernelFramedRo := false,
      opRevoked := s.opRevoked,
      kernelRevoked := [],
      opRevokedSlots := s.opRevokedSlots,
      kernelRevokedSlots := [],
      faulted := true }

def explicitReboot (s : OsHostState) (rebootOk snapOk : Bool) : OsHostState :=
  -- Matches playground_os_host.mjs rebootOs:
  -- Pre-reboot failure or faulted kernel leaves state unchanged;
  -- successful reboot with complete snapshot clears revocations while keeping sticky framedRo;
  -- post-reboot snapshot failure halts fail-closed (faulted := true) with bootId + 1 and sticky framedRo.
  if s.faulted then s
  else if !rebootOk then s
  else if snapOk then
    { bootId := s.bootId + 1,
      framedRo := s.framedRo,
      kernelFramedRo := s.framedRo,
      opRevoked := [],
      kernelRevoked := [],
      opRevokedSlots := [],
      kernelRevokedSlots := [],
      faulted := false }
  else
    { bootId := s.bootId + 1,
      framedRo := s.framedRo,
      kernelFramedRo := false,
      opRevoked := [],
      kernelRevoked := [],
      opRevokedSlots := [],
      kernelRevokedSlots := [],
      faulted := true }

def stepOs (s : OsHostState) (e : OsEvent) : OsHostState :=
  match e with
  | .execOk => s
  | .opRevoke obj ok =>
    if s.faulted then s
    else if ok then
      { s with opRevoked := obj :: s.opRevoked, kernelRevoked := obj :: s.kernelRevoked }
    else s
  | .opRevokeSlot sk ok =>
    if s.faulted then s
    else if ok then
      { s with opRevokedSlots := sk :: s.opRevokedSlots, kernelRevokedSlots := sk :: s.kernelRevokedSlots }
    else s
  | .latchRo ok =>
    if s.faulted then { s with framedRo := true }
    else if ok then { s with framedRo := true, kernelFramedRo := true }
    else { s with framedRo := true, kernelFramedRo := false, kernelRevoked := [], kernelRevokedSlots := [], faulted := true }
  | .trapRecover bootOk snapOk reRevokeOk latchOk =>
    rehydrateKernel s bootOk snapOk reRevokeOk latchOk
  | .operatorReboot rebootOk snapOk =>
    explicitReboot s rebootOk snapOk

def runOsTrace (s : OsHostState) : List OsEvent → OsHostState
  | [] => s
  | e :: es => runOsTrace (stepOs s e) es

def osSafeInv (s : OsHostState) : Prop :=
  s.faulted = false →
    (s.framedRo = true → s.kernelFramedRo = true) ∧
    (∀ obj, obj ∈ s.opRevoked → obj ∈ s.kernelRevoked) ∧
    (∀ sk, sk ∈ s.opRevokedSlots → sk ∈ s.kernelRevokedSlots)

theorem os_framed_ro_sticky_step (s : OsHostState) (e : OsEvent)
    (h : s.framedRo = true) : (stepOs s e).framedRo = true := by
  cases e with
  | execOk => exact h
  | opRevoke obj ok =>
    simp only [stepOs]; split; (. exact h); . split <;> exact h
  | opRevokeSlot sk ok =>
    simp only [stepOs]; split; (. exact h); . split <;> exact h
  | latchRo ok =>
    simp only [stepOs]; split; (. rfl); . split <;> rfl
  | trapRecover b sn rr lt => simp only [stepOs, rehydrateKernel]; split <;> exact h
  | operatorReboot ok snapOk =>
    simp only [stepOs, explicitReboot]; split; . exact h
    · split
      (. exact h); . split <;> exact h

theorem os_framed_ro_sticky_trace (es : List OsEvent) :
    ∀ (s : OsHostState), s.framedRo = true → (runOsTrace s es).framedRo = true := by
  induction es with
  | nil => intro s h; exact h
  | cons e rest ih => intro s h; exact ih (stepOs s e) (os_framed_ro_sticky_step s e h)

theorem os_boot_id_monotone_step (s : OsHostState) (e : OsEvent) :
    s.bootId ≤ (stepOs s e).bootId := by
  cases e with
  | execOk => exact Nat.le_refl _
  | opRevoke _ _ =>
    simp only [stepOs]; split; (. exact Nat.le_refl _); . split <;> exact Nat.le_refl _
  | opRevokeSlot _ _ =>
    simp only [stepOs]; split; (. exact Nat.le_refl _); . split <;> exact Nat.le_refl _
  | latchRo _ =>
    simp only [stepOs]; split; (. exact Nat.le_refl _); . split <;> exact Nat.le_refl _
  | trapRecover _ _ _ _ => simp only [stepOs, rehydrateKernel]; split <;> exact Nat.le_succ _
  | operatorReboot _ _ =>
    simp only [stepOs, explicitReboot]; split; . exact Nat.le_refl _
    · split
      (. exact Nat.le_refl _); . split <;> exact Nat.le_succ _

theorem os_boot_id_monotone_trace (es : List OsEvent) :
    ∀ (s : OsHostState), s.bootId ≤ (runOsTrace s es).bootId := by
  induction es with
  | nil => intro s; exact Nat.le_refl _
  | cons e rest ih => intro s; exact Nat.le_trans (os_boot_id_monotone_step s e) (ih (stepOs s e))

theorem os_safe_inv_step (s : OsHostState) (e : OsEvent) (h : osSafeInv s) :
    osSafeInv (stepOs s e) := by
  cases e with
  | execOk => exact h
  | opRevoke obj ok =>
    simp only [stepOs, osSafeInv] at h |-; split; . exact h
    · split
      · intro hnf
        have hs := h hnf; refine .intro hs.1 (.intro ?_ hs.2.2); intro x hx; cases hx with
        | head => exact List.Mem.head _
        | tail _ hmem => exact List.Mem.tail _ (hs.2.1 x hmem)
      . exact h
  | opRevokeSlot sk ok =>
    simp only [stepOs, osSafeInv] at h |-; split; . exact h
    · split
      · intro hnf
        have hs := h hnf; refine .intro hs.1 (.intro hs.2.1 ?_); intro x hx; cases hx with
        | head => exact List.Mem.head _
        | tail _ hmem => exact List.Mem.tail _ (hs.2.2 x hmem)
      . exact h
  | latchRo ok =>
    simp only [stepOs, osSafeInv] at h |-; split; . intro hnf; rename_i hf; rw [hf] at hnf; cases hnf
    · split
      (. intro hnf; have hs := h hnf; exact .intro (fun _ => rfl) (.intro hs.2.1 hs.2.2)); . intro hnf; cases hnf
  | trapRecover b sn rr lt =>
    simp only [stepOs, rehydrateKernel, osSafeInv]; split
    (. intro _; exact .intro (fun hr => hr) (.intro (fun _ hx => hx) (fun _ hx => hx))); . intro hnf; cases hnf
  | operatorReboot ok snapOk =>
    simp only [stepOs, explicitReboot, osSafeInv] at h |-; split; . exact h
    · split
      . exact h
      · split
        (. intro _; exact .intro (fun hr => hr) (.intro (fun _ hx => hx) (fun _ hx => hx))); . intro hnf; cases hnf

theorem os_nonfaulted_enforces_revocations (framedRo : Bool) (es : List OsEvent) :
    osSafeInv (runOsTrace (initOsHost framedRo) es) := by
  have hinit : osSafeInv (initOsHost framedRo) := by
    simp only [osSafeInv, initOsHost]; intro _; exact .intro (fun hr => hr) (.intro (fun _ hx => hx) (fun _ hx => hx))
  suffices ∀ (xs : List OsEvent) (s : OsHostState), osSafeInv s → osSafeInv (runOsTrace s xs) from
    this es (initOsHost framedRo) hinit
  intro xs; induction xs with
  | nil => intro s hs; exact hs
  | cons e rest ih => intro s hs; exact ih (stepOs s e) (os_safe_inv_step s e hs)

/-- Explicit operator reboot on a non-faulted host with complete snapshot increments bootId, preserves framedRo, and clears revocations. -/
theorem os_explicit_reboot_clears_revocations_preserves_ro (s : OsHostState)
    (hnf : s.faulted = false) :
    let s' := stepOs s (.operatorReboot true true)
    s'.bootId = s.bootId + 1 ∧
    s'.framedRo = s.framedRo ∧
    s'.kernelFramedRo = s.framedRo ∧
    s'.opRevoked = [] ∧
    s'.opRevokedSlots = [] ∧
    s'.faulted = false := by simp [stepOs, explicitReboot, hnf]

/-- Non-trapping post-reboot snapshot failure on a non-faulted host halts fail-closed while preserving sticky framedRo and monotonic bootId (a trapping post-reboot snapshot composes `.operatorReboot true true` followed by `.trapRecover`, reaching `bootId + 2` with cleared revocations). -/
theorem os_explicit_reboot_snap_fail_halts_fail_closed (s : OsHostState)
    (hnf : s.faulted = false) :
    let s' := stepOs s (.operatorReboot true false)
    s'.bootId = s.bootId + 1 ∧
    s'.framedRo = s.framedRo ∧
    s'.faulted = true := by simp [stepOs, explicitReboot, hnf]

/-- Trap recovery preserves both operator object revocations and durable slot revocations (or fails closed). -/
theorem os_trap_recovery_preserves_slot_revocations (s : OsHostState)
    (bootOk snapOk reRevokeOk latchOk : Bool) :
    let s' := stepOs s (.trapRecover bootOk snapOk reRevokeOk latchOk)
    s'.faulted = true ∨ (s'.kernelRevoked = s.opRevoked ∧ s'.kernelRevokedSlots = s.opRevokedSlots) := by
  simp only [stepOs, rehydrateKernel]; split; (. right; exact .intro rfl rfl); . left; rfl

theorem os_failed_recovery_halts_fail_closed (s : OsHostState)
    (bootOk snapOk reRevokeOk latchOk : Bool)
    (hfail : bootOk = false ∨ snapOk = false ∨ reRevokeOk = false ∨ (s.framedRo = true ∧ latchOk = false)) :
    (stepOs s (.trapRecover bootOk snapOk reRevokeOk latchOk)).faulted = true := by
  simp only [stepOs, rehydrateKernel]
  rcases hfail with hb | hsn | hrr | ⟨hfr, hlt⟩
  (. simp [hb]); (. simp [hsn]); (. simp [hrr]); . simp [hfr, hlt]

theorem os_faulted_blocks_exec (s : OsHostState) (hf : s.faulted = true) :
    (stepOs s .execOk).faulted = true := hf

-- ===========================================================================
-- Part 3: Wasm32 Linear-Memory Region & Buffer Disjointness Arithmetic
-- ===========================================================================

def WASM_U32_MAX    : Nat := 4294967295
def WASM_MAX_RESIZE : Nat := 16777216

def validRegion (memLen ptr len : Nat) : Prop :=
  0 < ptr ∧ ptr + len ≤ WASM_U32_MAX ∧ ptr + len ≤ memLen

def disjointRegions (p1 l1 p2 l2 : Nat) : Prop :=
  p1 + l1 ≤ p2 ∨ p2 + l2 ≤ p1

theorem wasm_region_no_wrap32 (memLen ptr len i : Nat)
    (hv : validRegion memLen ptr len) (hi : i < len) :
    0 < ptr + i ∧ ptr + i ≤ WASM_U32_MAX ∧ ptr + i < memLen := by
  simp only [validRegion, WASM_U32_MAX] at hv |-; omega

theorem wasm_disjoint_no_byte_alias (p1 l1 p2 l2 i j : Nat)
    (hd : disjointRegions p1 l1 p2 l2) (hi : i < l1) (hj : j < l2) :
    p1 + i ≠ p2 + j := by
  simp only [disjointRegions] at hd; omega

def nextResizeCap (cap needed : Nat) : Option Nat :=
  if Nat.max (cap * 2) needed ≤ WASM_MAX_RESIZE then some (Nat.max (cap * 2) needed) else none

theorem wasm_resize_cap_bounded (cap needed res : Nat)
    (h : nextResizeCap cap needed = some res) :
    res ≤ WASM_MAX_RESIZE ∧ needed ≤ res := by
  simp only [nextResizeCap] at h; split at h
  · rename_i hle
    injection h with hr; subst hr; have hm : needed <= Nat.max (cap * 2) needed := Nat.le_max_right _ _; omega
  . cases h

-- ===========================================================================
-- Part 4: Round R2 Exact-Key Cache Soundness, HashStr2 NULL Isolation,
--         PlanFilter Cardinality & S-Expr Reader Depth Bound
-- ===========================================================================

structure ExactCacheEntry (K V : Type) where
  key : K
  val : V

def exactCacheStep {K V : Type} [DecidableEq K]
    (decode : K → Option V) (cur : Option (ExactCacheEntry K V)) (k : K)
    : Option V × Option (ExactCacheEntry K V) :=
  match cur with
  | some e =>
    if e.key = k then (some e.val, some e)
    else
      match decode k with
      | some v => (some v, some ⟨k, v⟩)
      | none   => (none, some e)
  | none =>
    match decode k with
    | some v => (some v, some ⟨k, v⟩)
    | none   => (none, none)

def cacheWellFormed {K V : Type} (decode : K → Option V) (cur : Option (ExactCacheEntry K V)) : Prop :=
  match cur with
  | none => True
  | some e => decode e.key = some e.val

/-- Exact-byte-equality cache always returns the exact same result as a fresh cold decode. -/
theorem cache_exact_hit_sound {K V : Type} [DecidableEq K]
    (decode : K → Option V) (cur : Option (ExactCacheEntry K V)) (k : K)
    (hwf : cacheWellFormed decode cur) :
    (exactCacheStep decode cur k).1 = decode k := by
  cases cur with
  | none => simp only [exactCacheStep]; cases decode k <;> rfl
  | some e =>
    simp only [exactCacheStep]; simp only [cacheWellFormed] at hwf; by_cases h : e.key = k; . subst h; simp [hwf]
    . simp only [h, reduceIte]; cases decode k <;> rfl

/-- Any invalid or 1-byte-corrupted input misses the cache, returns none, and never poisons the cache. -/
theorem cache_invalid_never_poisons {K V : Type} [DecidableEq K]
    (decode : K → Option V) (cur : Option (ExactCacheEntry K V)) (k : K)
    (hwf : cacheWellFormed decode cur) (hbad : decode k = none) :
    (exactCacheStep decode cur k).1 = none ∧ (exactCacheStep decode cur k).2 = cur ∧
    cacheWellFormed decode (exactCacheStep decode cur k).2 := by
  cases cur with
  | none => simp [exactCacheStep, hbad, cacheWellFormed]
  | some e =>
    simp only [cacheWellFormed] at hwf
    have hne : Not (e.key = k) := by intro heq; subst heq; rw [hbad] at hwf; cases hwf
    simp [exactCacheStep, hne, hbad, cacheWellFormed, hwf]

/-- Exact cache step preserves cacheWellFormed across arbitrary request traces. -/
theorem cache_well_formed_step {K V : Type} [DecidableEq K]
    (decode : K → Option V) (cur : Option (ExactCacheEntry K V)) (k : K)
    (hwf : cacheWellFormed decode cur) :
    cacheWellFormed decode (exactCacheStep decode cur k).2 := by
  cases cur with
  | none =>
    simp only [exactCacheStep]; cases hd : decode k with
    | none => trivial
    | some v => simp [cacheWellFormed, hd]
  | some e =>
    simp only [exactCacheStep]; by_cases h : e.key = k; . simp [h, hwf]
    · simp only [h, ↓reduceIte]
      cases hd : decode k with
      | none => exact hwf
      | some v => simp [cacheWellFormed, hd]

/-- Backend 3-tuple snapshot cache matches iff all three (manifest, ckpt, wal) inputs are byte-identical. -/
theorem backend_snap_cache_3tuple_exact {V : Type}
    (e : ExactCacheEntry (String × String × String) V)
    (mf ckpt wal : String)
    (hdiff : e.key.1 ≠ mf ∨ e.key.2.1 ≠ ckpt ∨ e.key.2.2 ≠ wal) :
    e.key ≠ (mf, ckpt, wal) := by
  intro heq
  rcases e with ⟨⟨k1, k2, k3⟩, v⟩
  simp only at hdiff heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  rcases hdiff with h1 | h2 | h3; (. exact h1 rfl); (. exact h2 rfl); . exact h3 rfl

/-- HashStr2 2-bit nullability encoding in DwGrpResult.used (0=empty, 1=NN, 2=0N, 3=N0, 4=00). -/
def str2NullFlag (v0 v1 : Bool) : Nat :=
  if v0 then (if v1 then 1 else 3) else (if v1 then 2 else 4)

/-- HashStr2 nullability flags are strictly nonzero (never collide with empty slot 0) and injective on Bool × Bool. -/
theorem hash_str2_null_flag_bijective (a0 a1 b0 b1 : Bool) :
    (1 ≤ str2NullFlag a0 a1 ∧ str2NullFlag a0 a1 ≤ 4) ∧
    (str2NullFlag a0 a1 = str2NullFlag b0 b1 → a0 = b0 ∧ a1 = b1) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp [str2NullFlag]

/-- Under HashStr2 key representation, (NULL, s) never collides with ("", s) or (s, NULL) for any string s. -/
def str2Key (o0 o1 : Option String) : Nat × String × String :=
  (str2NullFlag o0.isSome o1.isSome, o0.getD "", o1.getD "")

theorem hash_str2_key_injective (a0 a1 b0 b1 : Option String)
    (h : str2Key a0 a1 = str2Key b0 b1) :
    a0 = b0 ∧ a1 = b1 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp [str2Key, str2NullFlag] at h |-; (. exact h); . exact h
  . exact h

/-- PlanFilter over any vectorized child preserves row cardinality upper bounds (used for :having). -/
theorem plan_filter_preserves_card_bound {α : Type} (p : α → Bool) (rs : List α) (cap : Nat)
    (h : rs.length ≤ cap) :
    (rs.filter p).length ≤ cap := by
  have hle : (rs.filter p).length <= rs.length := List.length_filter_le p rs; omega

/-- Direct Touch S-expression reader depth cap (<= 128) strictly prevents recursion beyond depth 128. -/
def FE_MAX_PARSE_DEPTH : Nat := 128

def feDepthAdmit (depth : Nat) : Bool :=
  decide (depth ≤ FE_MAX_PARSE_DEPTH)

theorem fe_sexpr_depth_guard_bounded (depth : Nat) (h : feDepthAdmit depth = true) :
    depth ≤ 128 ∧ feDepthAdmit (FE_MAX_PARSE_DEPTH + 1) = false := by
  simp only [feDepthAdmit, FE_MAX_PARSE_DEPTH] at h |-; exact .intro (of_decide_eq_true h) (by decide)

-- ===========================================================================
-- Part 7: Round R3 Fused Star-Join, Lazy ChunkStrDict, Flat f32-vec AD & Wasm Strip
-- ===========================================================================

/-- Packed [cnt, sum, scnt] accumulator slots for distinct Star-Join group IDs never alias and stay < 3 * ng. -/
theorem star_str2_packed_slots_disjoint (g1 g2 k1 k2 ng : Nat)
    (hg1 : g1 < ng) (hk1 : k1 < 3) (hk2 : k2 < 3) :
    3 * g1 + k1 < 3 * ng ∧
    (3 * g1 + k1 = 3 * g2 + k2 → g1 = g2 ∧ k1 = k2) := by
  constructor; (. omega); . intro heq; omega

/-- Fused Star-Join dense group count ng ≤ nr ≤ 65536 guarantees packed buffer 3 * ng ≤ 196608 (fixnum-safe). -/
def STAR_STR2_MAX_RIGHT_ROWS : Nat := 65536

theorem star_str2_group_count_bound (ng nr : Nat)
    (hng : ng ≤ nr) (hnr : nr ≤ STAR_STR2_MAX_RIGHT_ROWS) :
    3 * ng ≤ 196608 := by
  simp only [STAR_STR2_MAX_RIGHT_ROWS] at hnr; omega

/-- Lazy ChunkStrDict Mode-2 guard `2 * (cnt + nd) < cap` guarantees every dict insert keeps at least 1 empty slot. -/
theorem strdict_lazy_load_factor_safe (cnt nd added cap : Nat)
    (hguard : 2 * (cnt + nd) < cap) (hadd : added ≤ nd) :
    cnt + added < cap := by omega

/-- Row-major flat f32-vec index `r * cols + c` is strictly in-bounds and injective on [0..rows) × [0..cols). -/
theorem flat_ad_row_major_injective (r1 r2 c1 c2 rows cols : Nat)
    (hr1 : r1 < rows) (hc1 : c1 < cols) (hc2 : c2 < cols) :
    r1 * cols + c1 < rows * cols ∧
    (r1 * cols + c1 = r2 * cols + c2 → r1 = r2 ∧ c1 = c2) := by
  constructor
  · have h1 : (r1 + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hr1
    have h2 : (r1 + 1) * cols = r1 * cols + cols := Nat.succ_mul r1 cols; omega
  · intro heq
    have hq : r1 = r2 := by
      have h1 : (r1 * cols + c1) / cols = r1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc1, Nat.add_zero]
      have h2 : (r2 * cols + c2) / cols = r2 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc2, Nat.add_zero]
      rw [<- h1, <- h2, heq]
    subst hq; exact .intro rfl (by omega)

/-- Stripping custom sections (id = 0) removes every custom section and preserves absence of imports (2) / start (8). -/
def stripCustomIds (ids : List Nat) : List Nat :=
  ids.filter (fun id => id != 0)

theorem wasm_strip_custom_removes_zero_and_preserves_forbid (ids : List Nat) (bad : Nat)
    (hno : bad ∉ ids) :
    0 ∉ stripCustomIds ids ∧ bad ∉ stripCustomIds ids := by
  constructor; . intro hmem; simp [stripCustomIds] at hmem
  . intro hmem; simp [stripCustomIds] at hmem; exact hno hmem.1

end PlaygroundGuardProofs

-- ===========================================================================
-- Axiom Audit: every public theorem must depend ONLY on standard Lean Init
-- ===========================================================================
#print axioms PlaygroundGuardProofs.wh_guard_ast_nodes_bounded
#print axioms PlaygroundGuardProofs.wh_guard_sound_rows
#print axioms PlaygroundGuardProofs.wh_guard_sound_cols
#print axioms PlaygroundGuardProofs.wh_guard_sound_joins
#print axioms PlaygroundGuardProofs.wh_guard_sound_ctes
#print axioms PlaygroundGuardProofs.wh_guard_all_windows_bounded
#print axioms PlaygroundGuardProofs.wh_guard_join_no_cartesian
#print axioms PlaygroundGuardProofs.os_framed_ro_sticky_step
#print axioms PlaygroundGuardProofs.os_framed_ro_sticky_trace
#print axioms PlaygroundGuardProofs.os_boot_id_monotone_step
#print axioms PlaygroundGuardProofs.os_boot_id_monotone_trace
#print axioms PlaygroundGuardProofs.os_safe_inv_step
#print axioms PlaygroundGuardProofs.os_nonfaulted_enforces_revocations
#print axioms PlaygroundGuardProofs.os_explicit_reboot_clears_revocations_preserves_ro
#print axioms PlaygroundGuardProofs.os_explicit_reboot_snap_fail_halts_fail_closed
#print axioms PlaygroundGuardProofs.os_trap_recovery_preserves_slot_revocations
#print axioms PlaygroundGuardProofs.os_failed_recovery_halts_fail_closed
#print axioms PlaygroundGuardProofs.os_faulted_blocks_exec
#print axioms PlaygroundGuardProofs.wasm_region_no_wrap32
#print axioms PlaygroundGuardProofs.wasm_disjoint_no_byte_alias
#print axioms PlaygroundGuardProofs.wasm_resize_cap_bounded
#print axioms PlaygroundGuardProofs.cache_exact_hit_sound
#print axioms PlaygroundGuardProofs.cache_invalid_never_poisons
#print axioms PlaygroundGuardProofs.cache_well_formed_step
#print axioms PlaygroundGuardProofs.backend_snap_cache_3tuple_exact
#print axioms PlaygroundGuardProofs.hash_str2_null_flag_bijective
#print axioms PlaygroundGuardProofs.hash_str2_key_injective
#print axioms PlaygroundGuardProofs.plan_filter_preserves_card_bound
#print axioms PlaygroundGuardProofs.fe_sexpr_depth_guard_bounded
#print axioms PlaygroundGuardProofs.star_str2_packed_slots_disjoint
#print axioms PlaygroundGuardProofs.star_str2_group_count_bound
#print axioms PlaygroundGuardProofs.strdict_lazy_load_factor_safe
#print axioms PlaygroundGuardProofs.flat_ad_row_major_injective
#print axioms PlaygroundGuardProofs.wasm_strip_custom_removes_zero_and_preserves_forbid
