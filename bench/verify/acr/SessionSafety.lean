/- Abstract safety model for local ACR sessions, bounded channels, and
   one-shot session calls in `lib/acr_session.aln`.

   What is proved (0 sorry, 0 axiom, 0 admit):
   1. Finite-state (including cyclic and renumbered) binary protocol graphs
      (`ProtoGraph`, `dualGraph`, `DualCompatible`) matching `Protocol` and
      `protocol-compatible-p`: dual involution, self-duality compatibility,
      preservation of residual duality and lane credit balance across send,
      recv, credit grant, close, and crash/DOWN transitions, non-vacuous
      active-step progress (`d.phase = .active`, ruling out vacuous crash steps)
      for active states with `0 < cap`, crash-termination cleanup to
      `bothClosed` with empty lanes, and empty lanes at normal termination.
   2. Capacity-batched `SessionPeer` lanes (`BatchedLane`, `batch = cap`):
      credit conservation, at-most-1 in-flight `SessionAck`, mutual exclusion
      between local credit remainder and in-flight `SessionAck`, no credit
      deadlock, and the exact `≤ cap + 2` endpoint mailbox occupancy bound
      (so default `cap = 2` fits `ALIEN_ACR_MAX_MBOX = 4` including `DOWN`).
   3. Batched-credit bounded SPSC channels (`ChanState`, `ChanStep`,
      `ChanPostCloseOp`) with `batch = (cap + 1) / 2`, atomic coordinator
      frame/EOF handoff, buffered-item draining during `.closing`, drain/join,
      consumer crash, producer crash (`BoundedAbort` gated on explicit
      `abortSent`), post-crash `send` answered by the live `chan-ctrl-dead`
      coordinator with the exact `peerDown reason`, coordinator exit as soon
      as a close finishes (`ctrlAlive = false` in `closedClean` and
      `closedError`, so a long-lived producer holds zero coordinators for any
      number of finished channels, `liveCoordinators`), non-blocking
      post-close `sendAfterClose` / `closeAfterClose` answered by the
      producer's own liveness check (`__acr_rt_pid_alive`) with
      `SessionClosed closed`, and `ownerExit` coordinator termination to
      `.terminated` for unfinished channels: exact credit conservation,
      at-most-2 in-flight credit-batch message bound (`3 * batch > cap` for
      all `0 < cap`), `≤ cap` consumer mailbox bound for both immediate and
      credit-triggered `BoundedAbort`, closing-phase progress, non-vacuous
      producer-crash progress requiring `abortSent = true` for
      `consumerAbort`, non-blocking repeated post-close send/close safety,
      and orphan-free start-up (`ChanStart`): the coordinator spawns and
      monitors the consumer before reporting ready, so a consumer never runs
      without a live coordinator and a failed consumer spawn leaves no actor.
   4. One-shot `session-call` (`CallState`): orphan freedom and exact exit
      reason preservation under early exit, unanswered crash, or normal reply.

   Known limits (honest scope):
   This is an abstract transition-system model, not a machine-checked
   refinement proof of the Alien compiler or ACR runtime. Liveness relies on
   ACR fair scheduling and reliable monitor DOWN delivery within the bounded
   mailbox headroom. Payloads are modeled by type tags rather than concrete
   runtime values, and delegation or unrelated mailbox traffic is excluded. -/
namespace AcrSession

/-- DOWN distinguishes a monitor installed after exit from an observed exit. -/
inductive DownReason where
  | exited (reason : Nat)
  | noproc
  deriving DecidableEq

/-- Wire frames on a bidirectional session lane. -/
inductive Frame where
  | data (tag : Nat)
  | branch (right : Bool)
  deriving DecidableEq

/-- Finite-state protocol graph node with in-bounds state indices (`Fin n`).
    Back edges are allowed, directly modeling cyclic `Protocol` graphs. -/
inductive ProtoNode (n : Nat) where
  | sEnd
  | send (tag : Nat) (next : Fin n)
  | recv (tag : Nat) (next : Fin n)
  | offer (left right : Fin n)
  | select (left right : Fin n)

/-- A finite-state protocol automaton over `n` states. -/
abbrev ProtoGraph (n : Nat) := Fin n → ProtoNode n

/-- Swap node directions without changing graph topology or tags. -/
def dualNode {n : Nat} : ProtoNode n → ProtoNode n
  | .sEnd => .sEnd
  | .send k nxt => .recv k nxt
  | .recv k nxt => .send k nxt
  | .offer l r => .select l r
  | .select l r => .offer l r

/-- Construct the dual finite-state protocol graph. -/
def dualGraph {n : Nat} (g : ProtoGraph n) : ProtoGraph n := fun i => dualNode (g i)

theorem dualNode_involutive {n : Nat} (nd : ProtoNode n) : dualNode (dualNode nd) = nd := by
  cases nd <;> rfl

theorem dualGraph_involutive {n : Nat} (g : ProtoGraph n) : dualGraph (dualGraph g) = g := by
  funext i
  exact dualNode_involutive (g i)

/-- Coinductive-style compatibility witness `R` between two finite-state graphs
    (allowing cycles and arbitrary state renumbering). -/
def DualCompatible {n : Nat} {m : Nat} (gA : ProtoGraph n) (gB : ProtoGraph m) (R : Fin n → Fin m → Prop) : Prop :=
  ∀ i j, R i j →
    (gA i = .sEnd ∧ gB j = .sEnd) ∨
    (∃ k i' j', gA i = .send k i' ∧ gB j = .recv k j' ∧ R i' j') ∨
    (∃ k i' j', gA i = .recv k i' ∧ gB j = .send k j' ∧ R i' j') ∨
    (∃ lA rA lB rB, gA i = .offer lA rA ∧ gB j = .select lB rB ∧ R lA lB ∧ R rA rB) ∨
    (∃ lA rA lB rB, gA i = .select lA rA ∧ gB j = .offer lB rB ∧ R lA lB ∧ R rA rB)

theorem DualCompatible.symm {n : Nat} {m : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    (h : DualCompatible gA gB R) : DualCompatible gB gA (fun j i => R i j) := by
  intro j i hij
  rcases h i j hij with ⟨ha, hb⟩ | ⟨k, i', j', ha, hb, hr⟩ | ⟨k, i', j', ha, hb, hr⟩ |
    ⟨lA, rA, lB, rB, ha, hb, hl, hr⟩ | ⟨lA, rA, lB, rB, ha, hb, hl, hr⟩
  · exact Or.inl ⟨hb, ha⟩
  · exact Or.inr (Or.inr (Or.inl ⟨k, j', i', hb, ha, hr⟩))
  · exact Or.inr (Or.inl ⟨k, j', i', hb, ha, hr⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lB, rB, lA, rA, hb, ha, hl, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lB, rB, lA, rA, hb, ha, hl, hr⟩)))

/-- Any protocol graph is compatible with its own dual via the identity relation. -/
theorem dualGraph_compatible {n : Nat} (g : ProtoGraph n) :
    DualCompatible g (dualGraph g) (fun i j => i = j) := by
  intro i j hij
  subst hij
  cases hg : g i with
  | sEnd => exact Or.inl ⟨rfl, by simp [dualGraph, hg, dualNode]⟩
  | send k nxt => exact Or.inr (Or.inl ⟨k, nxt, nxt, rfl, by simp [dualGraph, hg, dualNode], rfl⟩)
  | recv k nxt => exact Or.inr (Or.inr (Or.inl ⟨k, nxt, nxt, rfl, by simp [dualGraph, hg, dualNode], rfl⟩))
  | offer l r => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, r, l, r, rfl, by simp [dualGraph, hg, dualNode], rfl, rfl⟩)))
  | select l r => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, r, l, r, rfl, by simp [dualGraph, hg, dualNode], rfl, rfl⟩)))

/-- Output transition on a finite-state protocol graph. -/
inductive GraphOutput {n : Nat} (g : ProtoGraph n) : Fin n → Frame → Fin n → Prop where
  | data {i : Fin n} {k : Nat} {nxt : Fin n} (h : g i = .send k nxt) : GraphOutput g i (.data k) nxt
  | left {i : Fin n} {l : Fin n} {r : Fin n} (h : g i = .select l r) : GraphOutput g i (.branch false) l
  | right {i : Fin n} {l : Fin n} {r : Fin n} (h : g i = .select l r) : GraphOutput g i (.branch true) r

/-- Input transition on a finite-state protocol graph. -/
inductive GraphInput {n : Nat} (g : ProtoGraph n) : Fin n → Frame → Fin n → Prop where
  | data {i : Fin n} {k : Nat} {nxt : Fin n} (h : g i = .recv k nxt) : GraphInput g i (.data k) nxt
  | left {i : Fin n} {l : Fin n} {r : Fin n} (h : g i = .offer l r) : GraphInput g i (.branch false) l
  | right {i : Fin n} {l : Fin n} {r : Fin n} (h : g i = .offer l r) : GraphInput g i (.branch true) r

theorem graphOutput_compat {n : Nat} {m : Nat} {i : Fin n} {j : Fin m} {f : Frame} {i' : Fin n} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    (hR : DualCompatible gA gB R) (hij : R i j) (ho : GraphOutput gA i f i') :
    ∃ j', GraphInput gB j f j' ∧ R i' j' := by
  rcases hR i j hij with ⟨ha, _⟩ | ⟨k, ia, jb, ha, hb, hr⟩ | ⟨k, ia, jb, ha, _, _⟩ |
    ⟨lA, rA, lB, rB, ha, _, _, _⟩ | ⟨lA, rA, lB, rB, ha, hb, hl, hr⟩
  all_goals cases ho <;> rename_i h <;> rw [ha] at h <;> try cases h
  . exact Exists.intro jb (And.intro (.data hb) hr)
  . exact Exists.intro lB (And.intro (.left hb) hl)
  . exact Exists.intro rB (And.intro (.right hb) hr)

theorem graphInput_det {n : Nat} {i : Fin n} {f : Frame} {j : Fin n} {k : Fin n} {g : ProtoGraph n} (h : GraphInput g i f j) (h' : GraphInput g i f k) : j = k := by
  cases h <;> rename_i ha <;> cases h' <;> rename_i hb <;> rw [ha] at hb <;> injection hb

theorem graphOutput_input_disjoint {n : Nat} {i : Fin n} {f : Frame} {j : Fin n} {g' : Frame} {k : Fin n} {g : ProtoGraph n} (ho : GraphOutput g i f j) (hi : GraphInput g i g' k) : False := by
  cases ho <;> rename_i ha <;> cases hi <;> rename_i hb <;> rw [ha] at hb <;> cases hb

/-- Multi-step FIFO consumption of queued frames on a finite-state graph. -/
inductive GraphConsume {n : Nat} (g : ProtoGraph n) : Fin n → List Frame → Fin n → Prop where
  | nil {i : Fin n} : GraphConsume g i [] i
  | cons {i : Fin n} {f : Frame} {j : Fin n} {fs : List Frame} {k : Fin n} : GraphInput g i f j → GraphConsume g j fs k → GraphConsume g i (f :: fs) k

theorem graphConsume_append {n : Nat} {i : Fin n} {fs : List Frame} {j : Fin n} {f : Frame} {k : Fin n} {g : ProtoGraph n} (h : GraphConsume g i fs j) (hi : GraphInput g j f k) :
    GraphConsume g i (fs ++ [f]) k := by
  induction h with
  | nil => exact .cons hi .nil
  | cons h _ ih => exact .cons h (ih hi)

theorem graphConsume_nil {n : Nat} {i : Fin n} {j : Fin n} {g : ProtoGraph n} (h : GraphConsume g i [] j) : i = j := by
  cases h
  rfl

theorem graphConsume_cons {n : Nat} {i : Fin n} {f : Frame} {fs : List Frame} {k : Fin n} {g : ProtoGraph n} (h : GraphConsume g i (f :: fs) k) :
    ∃ j, GraphInput g i f j ∧ GraphConsume g j fs k := by
  cases h with
  | cons hi hs => exact ⟨_, hi, hs⟩

theorem graphConsume_end_empty {n : Nat} {i : Fin n} {fs : List Frame} {j : Fin n} {g : ProtoGraph n} (hend : g i = .sEnd) (h : GraphConsume g i fs j) : fs = [] := by
  cases h with
  | nil => rfl
  | cons hi _ => cases hi <;> rename_i h <;> rw [hend] at h <;> cases h

/-- Spare capacity not yet granted is tracked separately from sender credits.
    Receiving releases a slot; granting moves that slot into the credit bank. -/
structure Lane where
  queue : List Frame
  credits : Nat
  pending : Nat

def Lane.push (l : Lane) (f : Frame) : Lane := { l with queue := l.queue ++ [f], credits := l.credits - 1 }
def Lane.pop (l : Lane) (fs : List Frame) : Lane := { l with queue := fs, pending := l.pending + 1 }
def Lane.grant (l : Lane) : Lane := { l with credits := l.credits + 1, pending := l.pending - 1 }
def Lane.empty : Lane := { queue := [], credits := 0, pending := 0 }

def Lane.Balanced (l : Lane) (cap : Nat) : Prop := l.queue.length + l.credits + l.pending = cap
def Lane.Bounded (l : Lane) (cap : Nat) : Prop := l.queue.length + l.credits ≤ cap

theorem Lane.balanced_bounded {cap : Nat} {l : Lane} (h : l.Balanced cap) : l.Bounded cap := by
  unfold Lane.Balanced at h
  unfold Lane.Bounded
  omega

theorem Lane.push_balanced {cap : Nat} {f : Frame} {l : Lane} (h : l.Balanced cap) (hc : 0 < l.credits) : (l.push f).Balanced cap := by
  simp [Lane.Balanced, Lane.push] at *
  omega

theorem Lane.pop_balanced {cap : Nat} {f : Frame} {fs : List Frame} {l : Lane} (h : l.Balanced cap) (hq : l.queue = f :: fs) : (l.pop fs).Balanced cap := by
  simp [Lane.Balanced, Lane.pop, hq] at *
  omega

theorem Lane.grant_balanced {cap : Nat} {l : Lane} (h : l.Balanced cap) (hp : 0 < l.pending) : l.grant.Balanced cap := by
  simp [Lane.Balanced, Lane.grant] at *
  omega

theorem Lane.empty_bounded {cap : Nat} : Lane.empty.Bounded cap := by
  simp [Lane.Bounded, Lane.empty]

/-- Lifecycle phase of a monitored binary session, including explicit crash/DOWN
    notifications and terminal cleanup. -/
inductive SessionPhase where
  | active
  | leftDown (reason : DownReason)
  | rightDown (reason : DownReason)
  | bothClosed

/-- Configuration of a binary session executing two finite-state protocol graphs. -/
structure GraphConfig (n m : Nat) where
  left : Fin n
  right : Fin m
  lr : Lane
  rl : Lane
  phase : SessionPhase

def GraphConfig.flip {n : Nat} {m : Nat} (c : GraphConfig n m) : GraphConfig m n :=
  ⟨c.right, c.left, c.rl, c.lr,
    match c.phase with
    | .active => .active
    | .leftDown r => .rightDown r
    | .rightDown r => .leftDown r
    | .bothClosed => .bothClosed⟩

theorem GraphConfig.flip_flip {n : Nat} {m : Nat} (c : GraphConfig n m) : c.flip.flip = c := by
  cases c with
  | mk l r lr rl ph => cases ph <;> rfl

/-- Active residual duality: consuming any in-flight FIFO frames reaches a
    pair of states in the compatibility witness `R`. -/
def GraphConfig.ActiveCompatible {n : Nat} {m : Nat} (gA : ProtoGraph n) (gB : ProtoGraph m)
    (R : Fin n → Fin m → Prop) (c : GraphConfig n m) (cap : Nat) : Prop :=
  c.phase = .active ∧ c.lr.Balanced cap ∧ c.rl.Balanced cap ∧
  ((c.rl.queue = [] ∧ ∃ j', GraphConsume gB c.right c.lr.queue j' ∧ R c.left j') ∨
   (c.lr.queue = [] ∧ ∃ i', GraphConsume gA c.left c.rl.queue i' ∧ R i' c.right))

/-- Global safety invariant covering active, crashing, and closed phases. -/
def GraphConfig.Safe {n : Nat} {m : Nat} (gA : ProtoGraph n) (gB : ProtoGraph m)
    (R : Fin n → Fin m → Prop) (c : GraphConfig n m) (cap : Nat) : Prop :=
  match c.phase with
  | .active => c.ActiveCompatible gA gB R cap
  | .leftDown _ => c.lr.Bounded cap ∧ c.rl.Bounded cap
  | .rightDown _ => c.lr.Bounded cap ∧ c.rl.Bounded cap
  | .bothClosed => c.lr.queue = [] ∧ c.rl.queue = [] ∧ c.lr.Bounded cap ∧ c.rl.Bounded cap

def GraphConfig.Terminated {n : Nat} {m : Nat} (gA : ProtoGraph n) (gB : ProtoGraph m) (c : GraphConfig n m) : Prop :=
  c.phase = .bothClosed ∨ (c.phase = .active ∧ gA c.left = .sEnd ∧ gB c.right = .sEnd)

theorem GraphConfig.activeCompatible_flip {n : Nat} {m : Nat} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m}
    {R : Fin n → Fin m → Prop} {c : GraphConfig n m}
    (h : c.ActiveCompatible gA gB R cap) :
    c.flip.ActiveCompatible gB gA (fun j i => R i j) cap := by
  obtain ⟨hph, hlr, hrl, hdu⟩ := h
  refine ⟨by simp [GraphConfig.flip, hph], hrl, hlr, ?_⟩
  cases hdu with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

def initialGraph {n : Nat} {m : Nat} (i0 : Fin n) (j0 : Fin m) (cap : Nat) : GraphConfig n m :=
  ⟨i0, j0, ⟨[], cap, 0⟩, ⟨[], cap, 0⟩, .active⟩

theorem initialGraph_safe {n : Nat} {n_1 : Nat} {R : Fin n → Fin n_1 → Prop} {i0 : Fin n} {j0 : Fin n_1} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph n_1} (h0 : R i0 j0) :
    (initialGraph i0 j0 cap).Safe gA gB R cap := by
  refine ⟨rfl, by simp [initialGraph, Lane.Balanced], by simp [initialGraph, Lane.Balanced], ?_⟩
  exact Or.inl ⟨rfl, j0, .nil, h0⟩

/-- Normal active steps from the left endpoint. -/
inductive GraphLeftStep {n : Nat} (gA : ProtoGraph n) : {m : Nat} → GraphConfig n m → GraphConfig n m → Prop where
  | send {f : Frame} {t : Fin n} {x : Nat} {c : GraphConfig n x} (hph : c.phase = .active) (h : GraphOutput gA c.left f t) (hc : 0 < c.lr.credits) :
      GraphLeftStep gA c { c with left := t, lr := c.lr.push f }
  | recv {f : Frame} {t : Fin n} {fs : List Frame} {x : Nat} {c : GraphConfig n x} (hph : c.phase = .active) (h : GraphInput gA c.left f t) (hq : c.rl.queue = f :: fs) :
      GraphLeftStep gA c { c with left := t, rl := c.rl.pop fs }
  | grant {x : Nat} {c : GraphConfig n x} (hph : c.phase = .active) (hp : 0 < c.rl.pending) :
      GraphLeftStep gA c { c with rl := c.rl.grant }

/-- Full session transition system including send, recv, grant, normal close,
    peer crash/DOWN, and cleanup to `bothClosed`. -/
inductive GraphStep {n : Nat} {m : Nat} (gA : ProtoGraph n) (gB : ProtoGraph m) : GraphConfig n m → GraphConfig n m → Prop where
  | left {c : GraphConfig n m} {d : GraphConfig n m} (h : GraphLeftStep gA c d) : GraphStep gA gB c d
  | right {d : GraphConfig m n} {c : GraphConfig n m} (h : GraphLeftStep gB c.flip d) : GraphStep gA gB c d.flip
  | closeNormal {c : GraphConfig n m} (hph : c.phase = .active) (ha : gA c.left = .sEnd) (hb : gB c.right = .sEnd) :
      GraphStep gA gB c { c with lr := Lane.empty, rl := Lane.empty, phase := .bothClosed }
  | crashLeft {c : GraphConfig n m} (hph : c.phase = .active) (reason : DownReason) :
      GraphStep gA gB c { c with phase := .leftDown reason }
  | crashRight {c : GraphConfig n m} (hph : c.phase = .active) (reason : DownReason) :
      GraphStep gA gB c { c with phase := .rightDown reason }
  | cleanupRight {c : GraphConfig n m} {reason : DownReason} (hph : c.phase = .leftDown reason) :
      GraphStep gA gB c { c with lr := Lane.empty, rl := Lane.empty, phase := .bothClosed }
  | cleanupLeft {c : GraphConfig n m} {reason : DownReason} (hph : c.phase = .rightDown reason) :
      GraphStep gA gB c { c with lr := Lane.empty, rl := Lane.empty, phase := .bothClosed }

theorem graphLeft_preservation {n : Nat} {m : Nat} {c : GraphConfig n m} {d : GraphConfig n m} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    (hR : DualCompatible gA gB R) (h : c.ActiveCompatible gA gB R cap) (step : GraphLeftStep gA c d) :
    d.ActiveCompatible gA gB R cap := by
  obtain ⟨hph, hlr, hrl, hdu⟩ := h
  cases step with
  | send _ hout hcred =>
    refine ⟨hph, Lane.push_balanced hlr hcred, hrl, Or.inl ?_⟩
    cases hdu with
    | inl h =>
      exact h.2.elim fun _ hc => (graphOutput_compat hR hc.2 hout).elim fun j h' =>
        And.intro h.1 (Exists.intro j (And.intro (graphConsume_append hc.1 h'.1) h'.2))
    | inr h =>
      obtain ⟨hlr_nil, i', hcon, hr⟩ := h
      cases hq : c.rl.queue with
      | nil =>
        rw [hq] at hcon
        cases graphConsume_nil hcon
        exact (graphOutput_compat hR hr hout).elim fun j h => And.intro rfl
          (Exists.intro j (And.intro (by simpa [Lane.push, hlr_nil] using GraphConsume.cons h.1 .nil) h.2))
      | cons f fs =>
        rw [hq] at hcon
        exact (graphConsume_cons hcon).elim fun _ h => (graphOutput_input_disjoint hout h.1).elim
  | recv _ hin hq =>
    refine ⟨hph, hlr, Lane.pop_balanced hrl hq, Or.inr ?_⟩
    cases hdu with
    | inl h => cases h.1.symm.trans hq
    | inr h =>
      obtain ⟨hlr_nil, i', hcon, hr⟩ := h
      rw [hq] at hcon
      obtain ⟨j, hi, hs⟩ := graphConsume_cons hcon
      cases graphInput_det hin hi
      exact ⟨hlr_nil, i', hs, hr⟩
  | grant _ hp => exact ⟨hph, hlr, Lane.grant_balanced hrl hp, hdu⟩

private theorem safe_eq {n m cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n -> Fin m -> Prop}
    {c : GraphConfig n m} (hph : c.phase = .active) : c.Safe gA gB R cap = c.ActiveCompatible gA gB R cap := by
  unfold GraphConfig.Safe; rw [hph]

private theorem safe_bnd {n m cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n -> Fin m -> Prop}
    {c : GraphConfig n m} (h : c.Safe gA gB R cap) : c.lr.Bounded cap /\ c.rl.Bounded cap := by
  unfold GraphConfig.Safe at h
  split at h
  . exact And.intro (Lane.balanced_bounded h.2.1) (Lane.balanced_bounded h.2.2.1)
  all_goals first | exact h | exact h.2.2

private theorem flip_act {n m : Nat} {c : GraphConfig n m} : c.flip.phase = .active <-> c.phase = .active := by
  cases hc : c.phase <;> simp [GraphConfig.flip, hc]

/-- Every transition (normal, close, crash, or cleanup) preserves `GraphConfig.Safe`. -/
theorem graph_preservation {n : Nat} {m : Nat} {c : GraphConfig n m} {d : GraphConfig n m} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    (hR : DualCompatible gA gB R) (h : c.Safe gA gB R cap) (step : GraphStep gA gB c d) :
    d.Safe gA gB R cap := by
  cases step with
  | left hs =>
    have hd := graphLeft_preservation hR (Eq.mp (safe_eq (by cases hs <;> assumption)) h) hs
    exact Eq.mpr (safe_eq hd.1) hd
  | right hs =>
    have ha := Eq.mp (safe_eq (flip_act.1 (by cases hs <;> assumption))) h
    have hd := GraphConfig.activeCompatible_flip
      (graphLeft_preservation hR.symm (GraphConfig.activeCompatible_flip ha) hs)
    exact Eq.mpr (safe_eq hd.1) hd
  | crashLeft _ _ | crashRight _ _ => exact (safe_bnd h :)
  | closeNormal _ _ _ | cleanupRight _ | cleanupLeft _ =>
    exact And.intro rfl (And.intro rfl (And.intro Lane.empty_bounded Lane.empty_bounded))

/-- Every safe configuration (active, crashing, or closed) respects the credit bound. -/
theorem graph_credit_bound {n : Nat} {m : Nat} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    {c : GraphConfig n m} (h : c.Safe gA gB R cap) : c.lr.Bounded cap ∧ c.rl.Bounded cap := by
  exact safe_bnd h

theorem graph_progress_send {n : Nat} {m : Nat} {cap : Nat} {f : Frame} {t : Fin n} {gA : ProtoGraph n} {gB : ProtoGraph m} {c : GraphConfig n m}
    (hph : c.phase = .active) (h : c.lr.Balanced cap) (hq : c.lr.queue = []) (pos : 0 < cap)
    (out : GraphOutput gA c.left f t) : ∃ d, GraphStep gA gB c d ∧ d.phase = .active := by
  by_cases hc : 0 < c.lr.credits
  · exact ⟨_, .left (.send hph out hc), hph⟩
  · have hp : 0 < c.lr.pending := by
      simp [Lane.Balanced, hq] at h
      omega
    exact Exists.intro _ (And.intro (.right (.grant (flip_act.2 hph) hp)) (flip_act.2 (flip_act.2 hph)))

theorem graphStep_flip {n : Nat} {m : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {c d : GraphConfig n m}
    (h : GraphStep gA gB c d) : GraphStep gB gA c.flip d.flip := by
  cases h with
  | left h => exact .right (by rw [GraphConfig.flip_flip]; exact h)
  | right h => rw [GraphConfig.flip_flip]; exact .left h
  | closeNormal hph ha hb => exact .closeNormal (flip_act.2 hph) hb ha
  | crashLeft hph r => exact .crashRight (flip_act.2 hph) r
  | crashRight hph r => exact .crashLeft (flip_act.2 hph) r
  | @cleanupRight _ r hph => exact .cleanupLeft (reason := r) (by simp [GraphConfig.flip, hph])
  | @cleanupLeft _ r hph => exact .cleanupRight (reason := r) (by simp [GraphConfig.flip, hph])

private theorem prog_unflip {n m : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {c : GraphConfig n m}
    (h : exists d, GraphStep gB gA c.flip d /\ d.phase = .active) :
    exists d, GraphStep gA gB c d /\ d.phase = .active := by
  cases h with
  | intro d h =>
    exact Exists.intro d.flip
      (And.intro (by simpa [GraphConfig.flip_flip] using graphStep_flip h.1) (flip_act.2 h.2))

theorem graph_progress_empty {n : Nat} {m : Nat} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    {c : GraphConfig n m} (hR : DualCompatible gA gB R)
    (hph : c.phase = .active) (hlr : c.lr.queue = []) (hrl : c.rl.queue = [])
    (hr : R c.left c.right) (bl : c.lr.Balanced cap) (br : c.rl.Balanced cap)
    (pos : 0 < cap) (live : ¬ c.Terminated gA gB) :
    ∃ d, GraphStep gA gB c d ∧ d.phase = .active := by
  rcases hR c.left c.right hr with ⟨ha, hb⟩ | ⟨k, i', _, ha, _, _⟩ | ⟨k, _, j', _, hb, _⟩ |
    ⟨_, _, lB, _, _, hb, _, _⟩ | ⟨lA, _, _, _, ha, _, _, _⟩
  · exact (live (Or.inr ⟨hph, ha, hb⟩)).elim
  · exact graph_progress_send hph bl hlr pos (.data ha)
  . exact prog_unflip (graph_progress_send (flip_act.2 hph) br hrl pos (.data hb))
  . exact prog_unflip (graph_progress_send (flip_act.2 hph) br hrl pos (.left hb))
  · exact graph_progress_send hph bl hlr pos (.left ha)

/-- Non-vacuous active protocol progress: every non-terminated active safe
    configuration with `0 < cap` can take an active protocol step (send, recv,
    or credit grant) staying in `.active`, ruling out vacuous crash steps. -/
theorem graph_progress_active {n : Nat} {m : Nat} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    {c : GraphConfig n m} (hR : DualCompatible gA gB R) (h : c.ActiveCompatible gA gB R cap)
    (pos : 0 < cap) (live : ¬ c.Terminated gA gB) :
    ∃ d, GraphStep gA gB c d ∧ d.phase = .active := by
  obtain ⟨hph, bl, br, hdu⟩ := h
  cases hdu with
  | inl h =>
    obtain ⟨hrl, j', hcon, hr⟩ := h
    cases hq : c.lr.queue with
    | nil =>
      rw [hq] at hcon
      cases graphConsume_nil hcon
      exact graph_progress_empty hR hph hq hrl hr bl br pos live
    | cons f fs =>
      rw [hq] at hcon
      obtain ⟨_, hin, _⟩ := graphConsume_cons hcon
      exact Exists.intro _ (And.intro (.right (.recv (flip_act.2 hph) hin hq)) (flip_act.2 (flip_act.2 hph)))
  | inr h =>
    obtain ⟨hlr, i', hcon, hr⟩ := h
    cases hq : c.rl.queue with
    | nil =>
      rw [hq] at hcon
      cases graphConsume_nil hcon
      exact graph_progress_empty hR hph hlr hq hr bl br pos live
    | cons f fs =>
      rw [hq] at hcon
      obtain ⟨_, hin, _⟩ := graphConsume_cons hcon
      exact ⟨_, .left (.recv hph hin hq), hph⟩

/-- Progress and crash-termination: every non-terminated safe configuration
    takes an active protocol step when `.active` (never a vacuous crash step),
    or transitions directly to clean `.bothClosed` with empty lanes when a peer
    has crashed. -/
theorem graph_progress_or_cleanup {n : Nat} {m : Nat} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    {c : GraphConfig n m} (hR : DualCompatible gA gB R) (h : c.Safe gA gB R cap)
    (pos : 0 < cap) (live : ¬ c.Terminated gA gB) :
    ∃ d, GraphStep gA gB c d ∧
      ((c.phase = .active ∧ d.phase = .active) ∨
       (d.phase = .bothClosed ∧ d.lr.queue = [] ∧ d.rl.queue = [])) := by
  cases hph : c.phase with
  | bothClosed => exact (live (Or.inl hph)).elim
  | leftDown r =>
    exact ⟨_, .cleanupRight hph, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | rightDown r =>
    exact ⟨_, .cleanupLeft hph, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | active =>
    exact (graph_progress_active hR (Eq.mp (safe_eq hph) h) pos live).imp
      fun _ hd => And.intro hd.1 (Or.inl (And.intro rfl hd.2))

/-- Active completion at `(.sEnd, .sEnd)` leaves both lanes empty. -/
theorem graph_terminated_empty {n : Nat} {m : Nat} {cap : Nat} {gA : ProtoGraph n} {gB : ProtoGraph m} {R : Fin n → Fin m → Prop}
    {c : GraphConfig n m} (h : c.ActiveCompatible gA gB R cap)
    (ha : gA c.left = .sEnd) (hb : gB c.right = .sEnd) :
    c.lr.queue = [] ∧ c.rl.queue = [] := by
  cases h.2.2.2 with
  | inl h => exact h.2.elim fun _ hc => And.intro (graphConsume_end_empty hb hc.1) h.1
  | inr h => exact h.2.elim fun _ hc => And.intro h.1 (graphConsume_end_empty ha hc.1)

/-! ### Capacity-Batched `SessionPeer` Mailbox Bound (`batch = cap`) -/

/-- One directional lane of `SessionPeer` using capacity-batched credit returns
    (`session-return-credit` in `lib/acr_session.aln`). -/
structure BatchedLane where
  queue : List Frame
  credits : Nat
  pending : Nat
  inFlightAcks : Nat

def BatchedLane.initial (cap : Nat) : BatchedLane :=
  ⟨[], cap, 0, 0⟩

def BatchedLane.Balanced (l : BatchedLane) (cap : Nat) : Prop :=
  l.queue.length + l.credits + l.pending + l.inFlightAcks * cap = cap ∧
  l.pending < cap

theorem batchedLane_initial_balanced {cap : Nat} (pos : 0 < cap) : (BatchedLane.initial cap).Balanced cap := by
  simp [BatchedLane.Balanced, BatchedLane.initial, pos]

inductive BatchedLaneStep (cap : Nat) : BatchedLane → BatchedLane → Prop where
  | send {l : BatchedLane} (f : Frame) (hc : 0 < l.credits) :
      BatchedLaneStep cap l { l with queue := l.queue ++ [f], credits := l.credits - 1 }
  | recvLocal {f : Frame} {fs : List Frame} {l : BatchedLane} (hq : l.queue = f :: fs) (hp : l.pending + 1 < cap) :
      BatchedLaneStep cap l { l with queue := fs, pending := l.pending + 1 }
  | recvFlush {f : Frame} {fs : List Frame} {l : BatchedLane} (hq : l.queue = f :: fs) (hp : l.pending + 1 = cap) :
      BatchedLaneStep cap l { l with queue := fs, pending := 0, inFlightAcks := l.inFlightAcks + 1 }
  | deliverAck {l : BatchedLane} (ha : 0 < l.inFlightAcks) :
      BatchedLaneStep cap l { l with credits := l.credits + cap, inFlightAcks := l.inFlightAcks - 1 }

theorem batchedLane_preservation {cap : Nat} {l : BatchedLane} {l' : BatchedLane} (pos : 0 < cap) (hb : l.Balanced cap)
    (step : BatchedLaneStep cap l l') : l'.Balanced cap := by
  cases step with
  | send _ _ => simp only [BatchedLane.Balanced, List.length_append, List.length_singleton] at hb |-; omega
  | recvLocal hq _ | recvFlush hq _ =>
    simp only [BatchedLane.Balanced, hq, List.length_cons, Nat.add_mul, Nat.one_mul] at hb |-; omega
  | deliverAck ha =>
    have := Nat.le_mul_of_pos_left cap ha
    simp only [BatchedLane.Balanced, Nat.sub_one_mul] at hb |-; omega

/-- At most one `SessionAck` message is ever in flight on a capacity-batched lane,
    and it is mutually exclusive with any local positive credit remainder. -/
theorem batchedLane_ack_mbox_bound {cap : Nat} {l : BatchedLane} (pos : 0 < cap) (hb : l.Balanced cap) :
    l.inFlightAcks ≤ 1 ∧ (if 0 < l.credits then 1 else 0) + l.inFlightAcks ≤ 1 := by
  have hsum := hb.1
  match ha : l.inFlightAcks with
  | 0 => exact And.intro (by omega) (by split <;> omega)
  | 1 => rw [ha, Nat.one_mul] at hsum; exact And.intro (by omega) (by split <;> omega)
  | k + 2 => rw [ha, Nat.succ_mul, Nat.succ_mul] at hsum; exfalso; omega

/-- Receive-side mailbox slots occupied by incoming data plus local pending counter
    never exceed `cap`. -/
theorem batchedLane_rx_mbox_bound {cap : Nat} {l : BatchedLane} (hb : l.Balanced cap) :
    l.queue.length + (if 0 < l.pending then 1 else 0) ≤ cap := by
  have hsum := hb.1
  split <;> omega

/-- Exact endpoint mailbox occupancy bound for a bidirectional `SessionPeer`
    (incoming data + optional local `SessionPending` + local/in-flight `SessionAck`
    + 1 `DOWN` notice): `≤ cap + 2` for every reachable state, so default `cap = 2`
    fits `ALIEN_ACR_MAX_MBOX = 4` without ever dropping `SessionAck` or `DOWN`. -/
theorem batchedLane_endpoint_mbox_bound {cap : Nat} {tx rx : BatchedLane} (pos : 0 < cap)
    (htx : tx.Balanced cap) (hrx : rx.Balanced cap) :
    rx.queue.length + (if 0 < rx.pending then 1 else 0) +
    (if 0 < tx.credits then 1 else 0) + tx.inFlightAcks + 1 ≤ cap + 2 := by
  have h1 := batchedLane_rx_mbox_bound hrx
  have h2 := (batchedLane_ack_mbox_bound pos htx).2
  omega

/-- Capacity batching cannot credit-deadlock: if the sender has 0 credits and the
    receiver queue is empty, the full-batch `SessionAck` is guaranteed in flight. -/
theorem batchedLane_no_credit_deadlock {cap : Nat} {l : BatchedLane} (pos : 0 < cap) (hb : l.Balanced cap)
    (hc : l.credits = 0) (hq : l.queue = []) : l.inFlightAcks = 1 := by
  have hle1 := (batchedLane_ack_mbox_bound pos hb).1
  obtain ⟨hsum, hlt⟩ := hb
  simp [hc, hq] at hsum
  by_cases h0 : l.inFlightAcks = 0
  · simp [h0] at hsum; omega
  · omega

/-! ### Batched-Credit Bounded SPSC Channel Model (`BoundedChan`) -/

/-- Batch threshold `ceil(cap / 2)` used by `bounded-chan-new`. -/
def creditBatch (cap : Nat) : Nat := (cap + 1) / 2

/-- For every positive capacity `cap`, `batch = ceil(cap / 2)` satisfies
    `2 * batch >= cap` and `3 * batch > cap`, so at most 2 credit-return
    messages can ever be in flight simultaneously (leaving headroom for DOWN
    even when `cap = ALIEN_ACR_MAX_MBOX = 4`). -/
theorem batch_credit_msgs_bound (cap : Nat) (pos : 0 < cap) :
    0 < creditBatch cap ∧ cap ≤ 2 * creditBatch cap ∧ cap < 3 * creditBatch cap := by
  unfold creditBatch
  omega

/-- Lifecycle state of a bounded SPSC channel with atomic-handoff coordinator.
    `ownerDead reason abortSent` tracks explicitly whether the coordinator has
    already delivered `BoundedAbort reason` to the consumer. In `dead reason` the
    consumer has died before close and `chan-ctrl-dead` keeps answering sends until
    the close. In `closedClean` and `closedError reason` the coordinator has already
    exited (it exits right after answering the close and the producer consumes its
    DOWN), so a finished channel holds no actor even while the producer lives on. -/
inductive ChanPhase where
  | open
  | closing (eofSent : Bool) (drained : Bool)
  | dead (reason : DownReason)
  | ownerDead (reason : DownReason) (abortSent : Bool)
  | closedClean
  | closedError (reason : DownReason)
  | terminated

/-- True iff the channel has completed close and the coordinator is in `chan-ctrl-closed`. -/
def ChanPhase.isClosed : ChanPhase → Prop
  | .closedClean => True
  | .closedError _ => True
  | _ => False

/-- Whether the coordinator actor is still live (monitoring owner or servicing requests). It exits
    as soon as a close finishes, so both closed phases, like `terminated`, hold no coordinator. -/
def ChanPhase.ctrlAlive : ChanPhase → Bool
  | .closedClean => false
  | .closedError _ => false
  | .terminated => false
  | _ => true

/-- Semantic closure reason reported by `chan-ctrl-closed` in `SessionClosed`. -/
inductive ChanClosedReason where
  | closed
  | peerDown (reason : DownReason)
  deriving DecidableEq

/-- Exact `SessionClosed` reason a producer operation receives in a dead or closed phase: the live
    `chan-ctrl-dead` coordinator answers `peerDown reason` after a consumer crash or early exit, and
    after a finished close the producer's own liveness check answers `closed` with no coordinator. -/
def ChanPhase.closedReason : ChanPhase → Option ChanClosedReason
  | .closedClean => some .closed
  | .closedError _ => some .closed
  | .dead r => some (.peerDown r)
  | _ => none

/-- Producer operation kind (`send` or `close`) on a `BoundedChan`. -/
inductive ChanOp where
  | send
  | close
  deriving DecidableEq

/-- Result returned to the producer by `bounded-chan-send` or `bounded-chan-close`. -/
inductive ChanOpResult where
  | ok
  | closed (reason : ChanClosedReason)
  deriving DecidableEq

/-- Abstract state of `BoundedChan` + `ChanCtrl` + `BoundedReceiver`. -/
structure ChanState where
  items : Nat
  credits : Nat
  consumerPending : Nat
  inFlightCredits : Nat
  inFlightCreditMsgs : Nat
  phase : ChanPhase

def ChanState.initial (cap : Nat) : ChanState :=
  ⟨0, cap, 0, 0, 0, .open⟩

/-- Conservation invariant matching atomic coordinator handoff:
    - total tokens across items, coordinator credits, consumer local batch count,
      and in-flight credit batches are conserved (`= cap` in `.open` and while
      awaiting the credit return to send `BoundedAbort`),
    - every in-flight credit message carries exactly `creditBatch cap` credits,
    - at most 2 credit-batch messages are in flight across `.open`, `.closing`,
      and `.ownerDead`, and
    - `consumerPending < creditBatch cap` holds at every step. -/
def ChanState.Valid (s : ChanState) (cap : Nat) : Prop :=
  match s.phase with
  | .open =>
    s.items + s.credits + s.consumerPending + s.inFlightCredits = cap ∧
    s.inFlightCredits = s.inFlightCreditMsgs * creditBatch cap ∧
    s.inFlightCreditMsgs ≤ 2 ∧
    s.consumerPending < creditBatch cap
  | .closing _ _ =>
    s.items + s.credits + s.consumerPending + s.inFlightCredits ≤ cap ∧
    s.inFlightCredits = s.inFlightCreditMsgs * creditBatch cap ∧
    s.inFlightCreditMsgs ≤ 2 ∧
    s.consumerPending < creditBatch cap
  | .dead _ =>
    s.inFlightCreditMsgs ≤ 2
  | .ownerDead _ abortSent =>
    (if abortSent then s.items + s.credits + s.consumerPending + s.inFlightCredits ≤ cap
     else s.credits = 0 ∧ s.items + s.consumerPending + s.inFlightCredits = cap) ∧
    s.inFlightCredits = s.inFlightCreditMsgs * creditBatch cap ∧
    s.inFlightCreditMsgs ≤ 2 ∧
    s.consumerPending < creditBatch cap
  | .closedClean =>
    s.items = 0 ∧ s.inFlightCreditMsgs = 0
  | .closedError _ =>
    s.inFlightCreditMsgs = 0
  | .terminated =>
    s.items = 0 ∧ s.inFlightCreditMsgs = 0

theorem chan_initial_valid {cap : Nat} (pos : 0 < cap) : (ChanState.initial cap).Valid cap := by
  have hpos := (batch_credit_msgs_bound cap pos).1
  simp [ChanState.Valid, ChanState.initial, hpos]

/-- Transitions of the atomic-handoff batched-credit bounded channel:
    - `send` and `sendEof` atomically deliver `BoundedItem` / `BoundedEnd` from
      the coordinator when decrementing `credits` (so no credit can be lost on
      producer crash or serialization failure),
    - `producerCrashOpen` immediately sends `BoundedAbort` iff `0 < credits`
      (`abortSent := decide (0 < s.credits)`),
    - `deliverCreditOwnerDead` receives a `ChanCredit` batch in `.ownerDead` and
      delivers `BoundedAbort` (`abortSent := true`), and
    - `consumerAbort` strictly requires `abortSent = true` and `items = 0`. -/
inductive ChanStep (cap : Nat) : ChanState → ChanState → Prop where
  | send {s : ChanState} (hph : s.phase = .open) (hc : 0 < s.credits) :
      ChanStep cap s { s with items := s.items + 1, credits := s.credits - 1 }
  | recvLocal {s : ChanState} (hph : s.phase = .open) (hi : 0 < s.items) (hb : s.consumerPending + 1 < creditBatch cap) :
      ChanStep cap s { s with items := s.items - 1, consumerPending := s.consumerPending + 1 }
  | recvFlush {s : ChanState} (hph : s.phase = .open) (hi : 0 < s.items) (hb : s.consumerPending + 1 = creditBatch cap) :
      ChanStep cap s { s with
        items := s.items - 1
        consumerPending := 0
        inFlightCredits := s.inFlightCredits + creditBatch cap
        inFlightCreditMsgs := s.inFlightCreditMsgs + 1 }
  | deliverCredits {s : ChanState} (hph : s.phase = .open) (hm : 0 < s.inFlightCreditMsgs)
      (hc : creditBatch cap ≤ s.inFlightCredits) :
      ChanStep cap s { s with
        credits := s.credits + creditBatch cap
        inFlightCredits := s.inFlightCredits - creditBatch cap
        inFlightCreditMsgs := s.inFlightCreditMsgs - 1 }
  | sendEof {s : ChanState} (hph : s.phase = .open) (hc : 0 < s.credits) :
      ChanStep cap s { s with credits := s.credits - 1, phase := .closing true false }
  | recvLocalClosing {s : ChanState} (hph : s.phase = .closing true false) (hi : 0 < s.items)
      (hb : s.consumerPending + 1 < creditBatch cap) :
      ChanStep cap s { s with items := s.items - 1, consumerPending := s.consumerPending + 1 }
  | recvFlushClosing {s : ChanState} (hph : s.phase = .closing true false) (hi : 0 < s.items)
      (hb : s.consumerPending + 1 = creditBatch cap) :
      ChanStep cap s { s with
        items := s.items - 1
        consumerPending := 0
        inFlightCredits := s.inFlightCredits + creditBatch cap
        inFlightCreditMsgs := s.inFlightCreditMsgs + 1 }
  | discardCreditsClosing {s : ChanState} {eof : Bool} {d : Bool} (hph : s.phase = .closing eof d) (hm : 0 < s.inFlightCreditMsgs)
      (hc : creditBatch cap ≤ s.inFlightCredits) :
      ChanStep cap s { s with
        inFlightCredits := s.inFlightCredits - creditBatch cap
        inFlightCreditMsgs := s.inFlightCreditMsgs - 1 }
  | recvEof {s : ChanState} (hph : s.phase = .closing true false) (hi : s.items = 0) :
      ChanStep cap s { s with consumerPending := 0, phase := .closing true true }
  | joinNormal {s : ChanState} (hph : s.phase = .closing true true) (hi : s.items = 0) :
      ChanStep cap s { s with inFlightCreditMsgs := 0, phase := .closedClean }
  | consumerCrashOpen {s : ChanState} (hph : s.phase = .open) (reason : DownReason) :
      ChanStep cap s { s with phase := .dead reason }
  | consumerCrashClosing {s : ChanState} {eof : Bool} {d : Bool} (hph : s.phase = .closing eof d) (reason : DownReason) :
      ChanStep cap s { s with phase := .dead reason }
  | producerCrashOpen {s : ChanState} (hph : s.phase = .open) (reason : DownReason) :
      ChanStep cap s { s with phase := .ownerDead reason (decide (0 < s.credits)) }
  | recvLocalOwnerDead {s : ChanState} {reason : DownReason} {abortSent : Bool} (hph : s.phase = .ownerDead reason abortSent) (hi : 0 < s.items)
      (hb : s.consumerPending + 1 < creditBatch cap) :
      ChanStep cap s { s with items := s.items - 1, consumerPending := s.consumerPending + 1 }
  | recvFlushOwnerDead {s : ChanState} {reason : DownReason} {abortSent : Bool} (hph : s.phase = .ownerDead reason abortSent) (hi : 0 < s.items)
      (hb : s.consumerPending + 1 = creditBatch cap) :
      ChanStep cap s { s with
        items := s.items - 1
        consumerPending := 0
        inFlightCredits := s.inFlightCredits + creditBatch cap
        inFlightCreditMsgs := s.inFlightCreditMsgs + 1 }
  | deliverCreditOwnerDead {s : ChanState} {reason : DownReason} {abortSent : Bool} (hph : s.phase = .ownerDead reason abortSent)
      (hm : 0 < s.inFlightCreditMsgs) (hc : creditBatch cap ≤ s.inFlightCredits) :
      ChanStep cap s { s with
        credits := s.credits + creditBatch cap
        inFlightCredits := s.inFlightCredits - creditBatch cap
        inFlightCreditMsgs := s.inFlightCreditMsgs - 1
        phase := .ownerDead reason true }
  | consumerAbort {s : ChanState} {reason : DownReason} (hph : s.phase = .ownerDead reason true) (hi : s.items = 0) :
      ChanStep cap s { s with consumerPending := 0, inFlightCreditMsgs := 0, phase := .closedError reason }
  | sendAfterCrash {s : ChanState} {reason : DownReason} (hph : s.phase = .dead reason) :
      ChanStep cap s s
  | closeAfterCrash {s : ChanState} {reason : DownReason} (hph : s.phase = .dead reason) :
      ChanStep cap s { s with items := 0, inFlightCreditMsgs := 0, phase := .closedError reason }
  | sendAfterClose {s : ChanState} (hcl : s.phase.isClosed) :
      ChanStep cap s s
  | closeAfterClose {s : ChanState} (hcl : s.phase.isClosed) :
      ChanStep cap s s
  | ownerExitClosed {s : ChanState} (hcl : s.phase.isClosed) :
      ChanStep cap s { s with items := 0, inFlightCreditMsgs := 0, phase := .terminated }
  | ownerExitDead {s : ChanState} {reason : DownReason} (hph : s.phase = .dead reason) :
      ChanStep cap s { s with items := 0, inFlightCreditMsgs := 0, phase := .terminated }
  | ownerExitClosing {s : ChanState} {d : Bool} (hph : s.phase = .closing true d) :
      ChanStep cap s { s with items := 0, inFlightCreditMsgs := 0, phase := .terminated }

private theorem msgs_split (x b c : Nat) (h3 : c < 3 * b) : c < x * b + b \/ x <= 1 := by
  match x with
  | 0 => exact Or.inr (Nat.zero_le 1)
  | 1 => exact Or.inr (Nat.le_refl 1)
  | x + 2 => rw [Nat.add_mul]; omega

theorem chan_preservation {cap : Nat} {s : ChanState} {t : ChanState} (pos : 0 < cap) (hv : s.Valid cap) (step : ChanStep cap s t) :
    t.Valid cap := by
  have hbnd := batch_credit_msgs_bound cap pos
  have hfl := msgs_split s.inFlightCreditMsgs (creditBatch cap) cap hbnd.2.2
  cases step with
  | send hph _ | recvLocal hph _ _ | recvFlush hph _ _ | deliverCredits hph _ _ | sendEof hph _
  | recvLocalClosing hph _ _ | recvFlushClosing hph _ _ | discardCreditsClosing hph _ _ | recvEof hph _
  | consumerCrashOpen hph _ | consumerCrashClosing hph _ | producerCrashOpen hph _ =>
    simp only [ChanState.Valid, hph, Nat.add_mul, Nat.one_mul, Nat.sub_one_mul, decide_eq_true_eq] at hv |-
    (try split) <;> omega
  | @recvLocalOwnerDead _ a hph _ _ | @recvFlushOwnerDead _ a hph _ _ | @deliverCreditOwnerDead _ a hph _ _ =>
    cases a <;> simp only [ChanState.Valid, hph, Nat.add_mul, Nat.one_mul, Nat.sub_one_mul, reduceIte,
      Bool.false_eq_true] at hv |- <;> omega
  | joinNormal _ hi => exact And.intro hi rfl
  | consumerAbort _ _ | closeAfterCrash _ => rfl
  | sendAfterCrash _ | sendAfterClose _ | closeAfterClose _ => exact hv
  | ownerExitClosed _ | ownerExitDead _ | ownerExitClosing _ => exact And.intro rfl rfl

/-- Post-crash `send` and `close` are always immediately enabled (non-blocking),
    and `close` reaches `closedError reason` with zero remaining credit messages. -/
theorem chan_crash_close_nonblocking {cap : Nat} {s : ChanState} {reason : DownReason} (hph : s.phase = .dead reason) :
    (∃ t, ChanStep cap s t ∧ t.phase = .dead reason) ∧
    (∃ t, ChanStep cap s t ∧ t.phase = .closedError reason ∧ t.inFlightCreditMsgs = 0) :=
  ⟨⟨s, .sendAfterCrash hph, hph⟩, ⟨_, .closeAfterCrash hph, rfl, rfl⟩⟩

/-- Result-bearing post-close producer operation. The coordinator has exited, so
    `bounded-chan-send` and `bounded-chan-close` see `__acr_rt_pid_alive` fail and
    answer immediately without blocking or messaging any actor, returning
    `SessionClosed closed` after both a clean close and an error close (the first
    close already reported the consumer's crash or early-exit reason). -/
inductive ChanPostCloseOp (cap : Nat) : ChanState → ChanOp → ChanState → ChanOpResult → Prop where
  | sendAfterCloseClean {s : ChanState} (hph : s.phase = .closedClean) :
      ChanPostCloseOp cap s .send s (.closed .closed)
  | closeAfterCloseClean {s : ChanState} (hph : s.phase = .closedClean) :
      ChanPostCloseOp cap s .close s (.closed .closed)
  | sendAfterCloseError {s : ChanState} {reason : DownReason} (hph : s.phase = .closedError reason) :
      ChanPostCloseOp cap s .send s (.closed .closed)
  | closeAfterCloseError {s : ChanState} {reason : DownReason} (hph : s.phase = .closedError reason) :
      ChanPostCloseOp cap s .close s (.closed .closed)

private theorem closed_facts {cap : Nat} {s : ChanState} (hcl : s.phase.isClosed) :
    s.phase.closedReason = some .closed /\ s.phase.ctrlAlive = false /\
      forall op, ChanPostCloseOp cap s op s (.closed .closed) := by
  match hph : s.phase with
  | .open | .closing _ _ | .dead _ | .ownerDead _ _ | .terminated =>
    simp [ChanPhase.isClosed, hph] at hcl
  | .closedClean =>
    exact And.intro rfl (And.intro rfl fun op => by
      cases op; exact .sendAfterCloseClean hph; exact .closeAfterCloseClean hph)
  | .closedError _ =>
    exact And.intro rfl (And.intro rfl fun op => by
      cases op; exact .sendAfterCloseError hph; exact .closeAfterCloseError hph)

/-- Every post-close producer operation induces a valid `ChanStep`, leaves the
    channel state unchanged, needs no live coordinator, and returns `SessionClosed`
    with the phase's closure reason (`closed`). -/
theorem chan_post_close_step {cap : Nat} {s : ChanState} {op : ChanOp} {t : ChanState} {res : ChanOpResult} (hop : ChanPostCloseOp cap s op t res) :
    ChanStep cap s t ∧ t = s ∧ s.phase.ctrlAlive = false ∧
      ∃ r, s.phase.closedReason = some r ∧ res = .closed r := by
  have hcl : s.phase.isClosed := by cases hop <;> (rename_i hph; rw [hph]; trivial)
  have h := closed_facts (cap := cap) hcl
  cases hop <;>
    exact And.intro (.sendAfterClose hcl) (And.intro rfl (And.intro h.2.1 (Exists.intro _ (And.intro h.1 rfl))))

/-- After a finished clean close (`closedClean`) the coordinator has already exited
    (`ctrlAlive = false`, whatever the producer's lifetime), and both `send` and
    `close` are immediately enabled without blocking, return `SessionClosed .closed`,
    and preserve `closedClean`, `items = 0`, `inFlightCreditMsgs = 0`, and validity. -/
theorem chan_closed_clean_nonblocking {cap : Nat} {s : ChanState} (hv : s.Valid cap) (hph : s.phase = .closedClean) :
    s.phase.ctrlAlive = false ∧
    (∃ t res, ChanPostCloseOp cap s .send t res ∧ ChanStep cap s t ∧
      res = .closed .closed ∧ t.phase = .closedClean ∧
      t.items = 0 ∧ t.inFlightCreditMsgs = 0 ∧ t.Valid cap) ∧
    (∃ t res, ChanPostCloseOp cap s .close t res ∧ ChanStep cap s t ∧
      res = .closed .closed ∧ t.phase = .closedClean ∧
      t.items = 0 ∧ t.inFlightCreditMsgs = 0 ∧ t.Valid cap) := by
  have hcl : s.phase.isClosed := by simp [ChanPhase.isClosed, hph]
  have hclean : s.items = 0 ∧ s.inFlightCreditMsgs = 0 := by simpa [ChanState.Valid, hph] using hv
  exact ⟨by simp [ChanPhase.ctrlAlive, hph],
         ⟨s, .closed .closed, .sendAfterCloseClean hph, .sendAfterClose hcl, rfl, hph, hclean.1, hclean.2, hv⟩,
         ⟨s, .closed .closed, .closeAfterCloseClean hph, .closeAfterClose hcl, rfl, hph, hclean.1, hclean.2, hv⟩⟩

/-- After a finished error close (`closedError reason`, whose close already reported
    `peerDown reason`) the coordinator has already exited (`ctrlAlive = false`), and
    both `send` and `close` are immediately enabled without blocking, return
    `SessionClosed .closed`, and preserve `closedError reason`,
    `inFlightCreditMsgs = 0`, and validity. -/
theorem chan_closed_error_nonblocking {cap : Nat} {s : ChanState} {reason : DownReason} (hv : s.Valid cap) (hph : s.phase = .closedError reason) :
    s.phase.ctrlAlive = false ∧
    (∃ t res, ChanPostCloseOp cap s .send t res ∧ ChanStep cap s t ∧
      res = .closed .closed ∧ t.phase = .closedError reason ∧
      t.inFlightCreditMsgs = 0 ∧ t.Valid cap) ∧
    (∃ t res, ChanPostCloseOp cap s .close t res ∧ ChanStep cap s t ∧
      res = .closed .closed ∧ t.phase = .closedError reason ∧
      t.inFlightCreditMsgs = 0 ∧ t.Valid cap) := by
  have hcl : s.phase.isClosed := by simp [ChanPhase.isClosed, hph]
  have herr : s.inFlightCreditMsgs = 0 := by simpa [ChanState.Valid, hph] using hv
  exact ⟨by simp [ChanPhase.ctrlAlive, hph],
         ⟨s, .closed .closed, .sendAfterCloseError hph, .sendAfterClose hcl, rfl, hph, herr, hv⟩,
         ⟨s, .closed .closed, .closeAfterCloseError hph, .closeAfterClose hcl, rfl, hph, herr, hv⟩⟩

/-- Unified post-close non-blocking theorem: in any closed channel state (`closedClean`
    or `closedError reason`), the coordinator has exited and every `send` or `close`
    operation is immediately enabled without blocking, returns `SessionClosed` with
    the phase's closure reason, and preserves `ChanState.Valid`. -/
theorem chan_after_close_nonblocking {cap : Nat} {s : ChanState} (hv : s.Valid cap) (hcl : s.phase.isClosed) (op : ChanOp) :
    ∃ t r, ChanPostCloseOp cap s op t (.closed r) ∧ ChanStep cap s t ∧
      s.phase.closedReason = some r ∧ s.phase.ctrlAlive = false ∧ t.phase = s.phase ∧ t.Valid cap := by
  have h := closed_facts (cap := cap) hcl
  exact Exists.intro s (Exists.intro .closed
    (And.intro (h.2.2 op) (And.intro (.sendAfterClose hcl) (And.intro h.1 (And.intro h.2.1 (And.intro rfl hv))))))

/-- Multi-step execution of a sequence of post-close `send`/`close` operations. -/
inductive ChanPostCloseTrace (cap : Nat) : ChanState → List ChanOp → ChanState → List ChanOpResult → Prop where
  | nil {s : ChanState} : ChanPostCloseTrace cap s [] s []
  | cons {s : ChanState} {op : ChanOp} {s' : ChanState} {res : ChanOpResult} {ops : List ChanOp} {t : ChanState} {ress : List ChanOpResult} (h : ChanPostCloseOp cap s op s' res) (hs : ChanPostCloseTrace cap s' ops t ress) :
      ChanPostCloseTrace cap s (op :: ops) t (res :: ress)

/-- Arbitrary repeated `send`/`close` sequences after a finished close (double-close,
    send-after-close, close-after-send-after-close, or `N` repeated operations) all
    complete without blocking, return `SessionClosed` with the phase's closure reason
    for every operation, preserve `ChanState.Valid`, and run with no live coordinator
    before, during, and after the sequence (`ctrlAlive = false`). -/
theorem chan_repeated_after_close_nonblocking {cap : Nat} {s : ChanState} (hv : s.Valid cap) (hcl : s.phase.isClosed)
    (ops : List ChanOp) :
    ∃ r t ress,
      s.phase.closedReason = some r ∧
      ChanPostCloseTrace cap s ops t ress ∧
      t = s ∧ t.Valid cap ∧
      ress.length = ops.length ∧
      (∀ res, res ∈ ress → res = .closed r) ∧
      t.phase.ctrlAlive = false := by
  have h := closed_facts (cap := cap) hcl
  have htr : ChanPostCloseTrace cap s ops s (List.replicate ops.length (.closed .closed)) := by
    induction ops with
    | nil => exact .nil
    | cons op _ ih => exact .cons (h.2.2 op) ih
  exact Exists.intro .closed (Exists.intro s (Exists.intro _ (And.intro h.1 (And.intro htr
    (And.intro rfl (And.intro hv (And.intro (List.length_replicate ..)
      (And.intro (fun _ hm => List.eq_of_mem_replicate hm) h.2.1))))))))

/-- When the owner exits after close (`closedClean`/`closedError`, whose coordinator is
    already gone), after consumer crash (`dead`), or after `BoundedEnd` has already been
    handed off (`closing true d`), the channel reaches `terminated` with zero leaked actors
    (the `dead` and `closing` coordinators exit on the owner's `DOWN` notice). -/
theorem chan_owner_exit_terminates_closed {cap : Nat} {s : ChanState}
    (hph : s.phase.isClosed ∨ (∃ r, s.phase = .dead r) ∨ (∃ d, s.phase = .closing true d)) :
    ∃ t, ChanStep cap s t ∧ t.phase = .terminated ∧ t.phase.ctrlAlive = false ∧
      t.items = 0 ∧ t.inFlightCreditMsgs = 0 ∧ t.Valid cap := by
  rcases hph with hcl | ⟨r, hd⟩ | ⟨d, hclg⟩
  · exact ⟨_, .ownerExitClosed hcl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  · exact ⟨_, .ownerExitDead hd, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  · exact ⟨_, .ownerExitClosing hclg, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩

/-- Live coordinators a producer holds across any number of channels it has opened. -/
def liveCoordinators : List ChanState → Nat
  | [] => 0
  | c :: cs => (if c.phase.ctrlAlive then 1 else 0) + liveCoordinators cs

/-- A long-lived producer that has finished (`closedClean`/`closedError`) or abandoned by
    exiting (`terminated`) every channel it opened holds zero live coordinators, for any
    number of open/close cycles: a finished close releases its coordinator immediately
    instead of keeping it until the producer exits, so `ALIEN_ACR_MAX_LIVE` cannot be
    exhausted by repeated open/close cycles in one actor. -/
theorem chan_finished_channels_hold_no_coordinator (chans : List ChanState)
    (h : ∀ c, c ∈ chans → c.phase.isClosed ∨ c.phase = .terminated) :
    liveCoordinators chans = 0 := by
  induction chans with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.phase.ctrlAlive = false := by
      rcases h c (.head cs) with hcl | ht
      . exact (closed_facts (cap := 0) hcl).2.1
      · simp [ChanPhase.ctrlAlive, ht]
    have hrest : liveCoordinators cs = 0 := ih (fun c' hm => h c' (.tail c hm))
    simp [liveCoordinators, hc, hrest]

/-- Every step that finishes a channel is `joinNormal` after `BoundedEnd`, `closeAfterCrash`
    after a consumer crash, or `consumerAbort` after a producer crash, and it leaves no live
    coordinator in the resulting state. -/
theorem chan_finishing_step_releases_coordinator {cap : Nat} {s : ChanState} {t : ChanState} (step : ChanStep cap s t)
    (hopen : ¬ s.phase.isClosed) (hfin : t.phase.isClosed) :
    t.phase.ctrlAlive = false ∧
    (s.phase = .closing true true ∨ (∃ r, s.phase = .dead r) ∨ (∃ r, s.phase = .ownerDead r true)) := by
  cases step with
  | joinNormal hph _ => exact ⟨rfl, Or.inl hph⟩
  | closeAfterCrash hph => exact ⟨rfl, Or.inr (Or.inl ⟨_, hph⟩)⟩
  | consumerAbort hph _ => exact ⟨rfl, Or.inr (Or.inr ⟨_, hph⟩)⟩
  | sendAfterClose hcl => exact absurd hcl hopen
  | closeAfterClose hcl => exact absurd hcl hopen
  | _ => simp_all [ChanPhase.isClosed]

/-! ### Orphan-Free `bounded-chan-new` Start-Up (`ChanStart`) -/

/-- Start-up state of `bounded-chan-new`: which actors are alive, whether the coordinator
    monitors the consumer, whether it has sent its ready `ChanAck`, and whether the producer
    still lives. The producer returns a handle only after ready and raises if the coordinator
    exits first. -/
structure ChanStart where
  ctrlAlive : Bool
  consumerAlive : Bool
  watched : Bool
  ready : Bool
  ownerAlive : Bool

/-- Start-up transitions before ready. Only the coordinator spawns the consumer and it
    monitors it in the same step (monitoring an already-exited consumer still yields its
    DOWN); a consumer spawn that raises (for example at `ALIEN_ACR_MAX_LIVE`) ends the
    coordinator; ready is reported only for a watched consumer; and the producer may crash
    at any point, which the coordinator answers with `producerCrashOpen`. -/
inductive ChanStartStep : ChanStart → ChanStart → Prop where
  | spawnConsumer {s : ChanStart} (hc : s.ctrlAlive = true) (hn : s.consumerAlive = false) :
      ChanStartStep s { s with consumerAlive := true, watched := true }
  | spawnFails {s : ChanStart} (hc : s.ctrlAlive = true) (hn : s.consumerAlive = false) :
      ChanStartStep s { s with ctrlAlive := false }
  | reportReady {s : ChanStart} (hc : s.ctrlAlive = true) (hw : s.watched = true) :
      ChanStartStep s { s with ready := true }
  | ownerCrash {s : ChanStart} (ho : s.ownerAlive = true) :
      ChanStartStep s { s with ownerAlive := false }

/-- States reachable from a freshly spawned coordinator with a live producer. -/
inductive ChanStartReachable : ChanStart → Prop where
  | init : ChanStartReachable ⟨true, false, false, false, true⟩
  | step {s : ChanStart} {t : ChanStart} (hr : ChanStartReachable s) (hs : ChanStartStep s t) : ChanStartReachable t

/-- No orphan at start-up, whatever the producer does: a running consumer always has a live
    coordinator that monitors it (so a producer crash at any point is answered with
    `BoundedAbort`), a coordinator that exited (failed consumer spawn) leaves no consumer
    behind, and a ready report implies both actors are alive. -/
theorem chan_start_no_orphan {s : ChanStart} (hr : ChanStartReachable s) :
    (s.consumerAlive = true → s.ctrlAlive = true ∧ s.watched = true) ∧
    (s.watched = true → s.consumerAlive = true) ∧
    (s.ctrlAlive = false → s.consumerAlive = false) ∧
    (s.ready = true → s.ctrlAlive = true ∧ s.consumerAlive = true) := by
  induction hr with
  | init => simp
  | step _ hs ih => cases hs <;> simp_all

/-- `bounded-chan-new` returns a handle only after the ready report, so every returned
    channel starts with a live coordinator monitoring a live consumer, and a start whose
    coordinator exited first (reported as an error) leaves no actor at all. -/
theorem chan_start_ready_handle {s : ChanStart} (hr : ChanStartReachable s) :
    (s.ready = true → s.ctrlAlive = true ∧ s.consumerAlive = true ∧ s.watched = true) ∧
    (s.ctrlAlive = false → s.consumerAlive = false ∧ s.ready = false) := by
  obtain ⟨h1, _, h3, h4⟩ := chan_start_no_orphan hr
  exact And.intro (fun h => And.intro (h4 h).1 (And.intro (h4 h).2 (h1 (h4 h).2).2))
    fun hd => And.intro (h3 hd) (by cases hready : s.ready <;> simp_all)

/-- Whenever the coordinator holds at least one unspent credit (`0 < s.credits`)
    in an `.open`, `.closing`, or `.ownerDead` phase, the consumer mailbox
    (`items + optional BoundedPending`) has at least one free slot below `cap`,
    guaranteeing immediate `BoundedAbort` fits without overflowing `ALIEN_ACR_MAX_MBOX = cap`. -/
theorem chan_abort_slot_when_credit_pos {cap : Nat} {s : ChanState} (hv : s.Valid cap) (hc : 0 < s.credits)
    (hph : s.phase = .open ∨ (∃ eof d, s.phase = .closing eof d) ∨ (∃ r a, s.phase = .ownerDead r a)) :
    s.items + (if 0 < s.consumerPending then 1 else 0) + 1 ≤ cap := by
  have hsum : s.items + s.credits + s.consumerPending + s.inFlightCredits ≤ cap := by
    rcases hph with h | ⟨eof, d, h⟩ | ⟨r, a, h⟩
    all_goals (try cases a) <;> simp only [ChanState.Valid, h, reduceIte, Bool.false_eq_true] at hv <;> omega
  split <;> omega

/-- When the coordinator receives a `ChanCredit` batch in `.ownerDead` (with `abortSent = false`),
    `inFlightCredits ≥ creditBatch cap ≥ 1`, so sending `BoundedAbort` fits strictly within
    `cap` consumer mailbox slots for every `0 < cap` (including `cap = 1`). -/
theorem chan_abort_slot_when_credit_delivered {cap : Nat} {reason : DownReason} {s : ChanState} (pos : 0 < cap) (hv : s.Valid cap)
    (hph : s.phase = .ownerDead reason false) (hm : 0 < s.inFlightCreditMsgs) :
    s.items + (if 0 < s.consumerPending then 1 else 0) + 1 ≤ cap := by
  have hb := (batch_credit_msgs_bound cap pos).1
  simp only [ChanState.Valid, hph, reduceIte, Bool.false_eq_true] at hv
  have hinf : creditBatch cap <= s.inFlightCredits := by rw [hv.2.1]; exact Nat.le_mul_of_pos_left _ hm
  split <;> omega

/-- Non-vacuous producer-crash progress for every `0 < cap` (including `cap = 1`):
    in any valid `.ownerDead reason abortSent` state, either the consumer drains a queued item
    (strictly decreasing `s.items`), or `items = 0 ∧ abortSent = false` and a `ChanCredit`
    message is guaranteed in flight so the coordinator delivers `BoundedAbort` (`abortSent := true`),
    or `items = 0 ∧ abortSent = true` and the consumer takes `consumerAbort` to `.closedError reason`. -/
theorem chan_producer_crash_progress {cap : Nat} {reason : DownReason} {abortSent : Bool} {s : ChanState} (pos : 0 < cap) (hv : s.Valid cap)
    (hph : s.phase = .ownerDead reason abortSent) :
    (0 < s.items ∧ ∃ t, ChanStep cap s t ∧ t.items < s.items) ∨
    (s.items = 0 ∧ abortSent = false ∧ ∃ t, ChanStep cap s t ∧ t.phase = .ownerDead reason true) ∨
    (s.items = 0 ∧ abortSent = true ∧ ∃ t, ChanStep cap s t ∧ t.phase = .closedError reason) := by
  have hb := (batch_credit_msgs_bound cap pos).1
  have hlt : s.consumerPending < creditBatch cap := by
    cases abortSent <;> simp only [ChanState.Valid, hph, reduceIte, Bool.false_eq_true] at hv <;> exact hv.2.2.2
  by_cases hi : 0 < s.items
  · left
    by_cases hstep : s.consumerPending + 1 < creditBatch cap
    · exact ⟨hi, _, .recvLocalOwnerDead hph hi hstep, by simp; omega⟩
    . exact And.intro hi (Exists.intro _ (And.intro (.recvFlushOwnerDead hph hi (by omega)) (by simp; omega)))
  · have hi0 : s.items = 0 := by omega
    cases abortSent with
    | true =>
      right; right
      exact ⟨hi0, rfl, _, .consumerAbort hph hi0, rfl⟩
    | false =>
      right; left
      simp only [ChanState.Valid, hph, reduceIte, Bool.false_eq_true] at hv
      have hbc : creditBatch cap ≤ cap := by unfold creditBatch; omega
      have hmpos : 0 < s.inFlightCreditMsgs := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hv; omega
      have hcle : creditBatch cap <= s.inFlightCredits := by rw [hv.2.1]; exact Nat.le_mul_of_pos_left _ hmpos
      exact ⟨hi0, rfl, _, .deliverCreditOwnerDead hph hmpos hcle, rfl⟩

/-- Closing-phase progress: once the coordinator has atomically delivered `BoundedEnd`,
    the consumer drains any remaining items and reaches `recvEof` even if the producer exits. -/
theorem chan_closing_progress {cap : Nat} {s : ChanState} (hv : s.Valid cap)
    (hph : s.phase = .closing true false) :
    (0 < s.items ∧ ∃ t, ChanStep cap s t ∧ t.items < s.items) ∨
    (s.items = 0 ∧ ∃ t, ChanStep cap s t ∧ t.phase = .closing true true) := by
  simp only [ChanState.Valid, hph] at hv
  by_cases hi : 0 < s.items
  · left
    by_cases hstep : s.consumerPending + 1 < creditBatch cap
    · exact ⟨hi, _, .recvLocalClosing hph hi hstep, by simp; omega⟩
    . exact And.intro hi (Exists.intro _ (And.intro (.recvFlushClosing hph hi (by omega)) (by simp; omega)))
  · right
    have hi0 : s.items = 0 := by omega
    exact ⟨hi0, _, .recvEof hph hi0, rfl⟩

/-! ### One-Shot `session-call` Orphan Freedom (`CallState`) -/

/-- Control states encode the pending FIFO: `answerThenDown` has two
    notices in that order, `joinDown` has only DOWN plus a saved reply.
    The caller is assumed live; its own crash needs no reply delivery. -/
inductive CallState (α : Type) where
  | unmonitored
  | alreadyDead
  | waiting
  | answerPending (value : α)
  | joining (value : α)
  | answerThenDown (value : α) (down : DownReason)
  | joinDown (value : α) (down : DownReason)
  | downPending (down : DownReason)
  | replied (value : α)
  | closed (down : DownReason)

def CallState.Terminal {α : Type} : CallState α → Prop
  | .replied _ | .closed _ => True
  | _ => False

/-- Publishing a reply requires the gate after monitor installation; the
    new state contains the unique pending reply, so no second publication
    can occur. The server may exit with or without publishing. -/
inductive Publish {α : Type} : CallState α → CallState α → Prop where
  | answer {value : α} : Publish .waiting (.answerPending value)

inductive ServerExit {α : Type} : CallState α → Nat → CallState α → Prop where
  | early {reason : Nat} : ServerExit .unmonitored reason .alreadyDead
  | unanswered {reason : Nat} : ServerExit .waiting reason (.downPending (.exited reason))
  | answered {value : α} {reason : Nat} : ServerExit (.answerPending value) reason (.answerThenDown value (.exited reason))
  | joining {value : α} {reason : Nat} : ServerExit (.joining value) reason (.joinDown value (.exited reason))

inductive CallerStep {α : Type} : CallState α → CallState α → Prop where
  | monitorLive : CallerStep .unmonitored .waiting
  | monitorDead : CallerStep .alreadyDead (.downPending .noproc)
  | readLiveAnswer {value : α} : CallerStep (.answerPending value) (.joining value)
  | readDeadAnswer {value : α} {down : DownReason} : CallerStep (.answerThenDown value down) (.joinDown value down)
  | flush {value : α} {down : DownReason} : CallerStep (.joinDown value down) (.replied value)
  | close {down : DownReason} : CallerStep (.downPending down) (.closed down)

theorem CallerStep.deterministic {α : Type} {s : CallState α} {d : CallState α} {d' : CallState α} (h : CallerStep s d) (h' : CallerStep s d') : d = d' := by
  cases h <;> cases h' <;> rfl

/-- Until completion, a scheduled caller takes its enabled FIFO step.
    Fair scheduling and reliable monitor delivery are hypotheses about
    ACR, not consequences of this abstract transition system. -/
theorem orphan_freedom {α : Type} {before : CallState α} {reason : Nat} {after : CallState α} (exited : ServerExit (α := α) before reason after)
    (next : CallState α → CallState α)
    (scheduled : ∀ s, (∃ d, CallerStep s d) → CallerStep s (next s)) :
    (next after).Terminal ∨ (next (next after)).Terminal := by
  have e : forall {s d}, CallerStep s d -> next s = d :=
    fun h => (scheduled _ (Exists.intro _ h)).deterministic h
  cases exited with
  | early => exact Or.inr (by rw [e .monitorDead, e .close]; trivial)
  | unanswered => exact Or.inl (by rw [e .close]; trivial)
  | answered => exact Or.inr (by rw [e .readDeadAnswer, e .flush]; trivial)
  | joining => exact Or.inl (by rw [e .flush]; trivial)

/-- A monitored crash/drop without a reply preserves the exact exit reason
    and closes on the first caller step. -/
theorem unanswered_exit_closes {α : Type} {reason : Nat} {queued : CallState α} {finished : CallState α} (exit : ServerExit (α := α) .waiting reason queued)
    (receive : CallerStep queued finished) : finished = .closed (.exited reason) := by
  cases exit
  cases receive
  rfl

#print axioms dualNode_involutive
#print axioms dualGraph_involutive
#print axioms DualCompatible.symm
#print axioms dualGraph_compatible
#print axioms graphOutput_compat
#print axioms graphInput_det
#print axioms graphOutput_input_disjoint
#print axioms graphConsume_append
#print axioms graphConsume_nil
#print axioms graphConsume_cons
#print axioms graphConsume_end_empty
#print axioms Lane.balanced_bounded
#print axioms Lane.push_balanced
#print axioms Lane.pop_balanced
#print axioms Lane.grant_balanced
#print axioms Lane.empty_bounded
#print axioms GraphConfig.flip_flip
#print axioms GraphConfig.activeCompatible_flip
#print axioms initialGraph_safe
#print axioms graphLeft_preservation
#print axioms graph_preservation
#print axioms graph_credit_bound
#print axioms graph_progress_send
#print axioms graphStep_flip
#print axioms graph_progress_empty
#print axioms graph_progress_active
#print axioms graph_progress_or_cleanup
#print axioms graph_terminated_empty
#print axioms batchedLane_initial_balanced
#print axioms batchedLane_preservation
#print axioms batchedLane_ack_mbox_bound
#print axioms batchedLane_rx_mbox_bound
#print axioms batchedLane_endpoint_mbox_bound
#print axioms batchedLane_no_credit_deadlock
#print axioms batch_credit_msgs_bound
#print axioms chan_initial_valid
#print axioms chan_preservation
#print axioms chan_crash_close_nonblocking
#print axioms chan_post_close_step
#print axioms chan_closed_clean_nonblocking
#print axioms chan_closed_error_nonblocking
#print axioms chan_after_close_nonblocking
#print axioms chan_repeated_after_close_nonblocking
#print axioms chan_owner_exit_terminates_closed
#print axioms chan_finished_channels_hold_no_coordinator
#print axioms chan_finishing_step_releases_coordinator
#print axioms chan_start_no_orphan
#print axioms chan_start_ready_handle
#print axioms chan_abort_slot_when_credit_pos
#print axioms chan_abort_slot_when_credit_delivered
#print axioms chan_producer_crash_progress
#print axioms chan_closing_progress
#print axioms CallerStep.deterministic
#print axioms orphan_freedom
#print axioms unanswered_exit_closes

end AcrSession
