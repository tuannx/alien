/-
  RaftSafety.lean
  Kernel-checked transition-system model of the ACR Raft protocol (lib/acr_raft.aln).

  The model is an inductive reachable-state transition system over a finite cluster of
  `n` replicas. Each `Step` constructor is one atomic Raft action as implemented by the
  replica actors: StartElection, Vote (RequestVote with the log up-to-date check),
  BecomeLeader (strict vote quorum), AppendEntry (leader appends a current-term entry,
  including the election no-op), ReplicateEntries (AppendEntries with prev-term check and
  conflict-only truncation), CommitCurrentTerm (Figure 8: only a current-term entry held by
  a quorum still in the leader's term commits directly), Compact (local snapshot of a
  committed prefix), and InstallSnapshot. ReplicateEntries and InstallSnapshot deliver a
  prefix of any elected leader's log as of any moment of its leadership, so late, duplicated
  and reordered RPCs from deposed leaders are part of the model.

  Every safety property is proved by induction over `Reachable` from a single inductive
  invariant (`Inv`). The development has no proof holes and no native evaluation; it relies
  only on the kernel's standard axioms (propext, Classical.choice, Quot.sound):
    * election_safety       at most one leader per term
    * log_matching          equal index and term imply equal prefixes
    * leader_completeness   committed entries are in every later leader's log (Figure 8)
    * state_machine_safety  no two different entries commit at one index
    * snapshot_monotonic    snapshot indices never decrease
    * snapshot_committed    snapshots only cover committed log prefixes

  Abstraction notes (documented gaps between the model and the Alien implementation):
    * Each RPC is handled atomically by its receiver. Loss is a step that never fires;
      duplication, reordering and delay are steps that fire later from a leader's history.
    * A replica's log is modeled in full; compaction is tracked by the `snap` index, so a
      compacted prefix is the snapshot contents.
    * Merging AppendEntries is "keep the follower log when the shipped prefix is already a
      prefix of it, else replace with the shipped prefix", which equals the implementation's
      conflict-only truncation whenever Log Matching holds (it is an invariant here).
    * CommitCurrentTerm requires the witnessing quorum to still hold the entry and still be
      in the leader's term at the commit step (the leader's acknowledgements are folded into
      one atomic step), as in standard abstract Raft specifications.
    * Crash and restart are not separate steps: a crashed replica simply takes no steps, and
      restart resets only volatile state (commit index, applied kv) that the model omits.
    * Commands are an arbitrary type `C`; the key/value state machine is not modeled.
-/

namespace RaftSafety

/-! ## Quorums -/

/-- Exact cardinality of a decidable node subset. -/
def quorumSize {n : Nat} (members : Fin n → Bool) : Nat :=
  (List.finRange n).filter members |>.length

/-- A node subset containing strictly more than half of the cluster. -/
def IsMajority {n : Nat} (members : Fin n → Bool) : Prop :=
  n < quorumSize members + quorumSize members

/-- Two quantities that each exceed half of n sum to strictly more than n. -/
theorem twiceMajorities (n left right : Nat)
    (leftStrict : n < left + left)
    (rightStrict : n < right + right) : n < left + right := by
  exact (Nat.le_total left right).elim (fun h => Nat.lt_of_lt_of_le leftStrict (Nat.add_le_add_left h _))
    (fun h => Nat.lt_of_lt_of_le rightStrict (Nat.add_le_add_right h _))

/-- Constructive finite pigeonhole lemma: two Boolean subsets of a list either share a
witness element or their filtered sizes sum to at most the list length. -/
theorem overlapOrBound {α : Type} (left right : α → Bool) (nodes : List α) :
    (∃ node, node ∈ nodes ∧ left node = true ∧ right node = true) ∨
      (nodes.filter left).length + (nodes.filter right).length ≤ nodes.length := by
  induction nodes with
  | nil => exact Or.inr (by simp)
  | cons node tail ih =>
    cases inLeft : left node <;> cases inRight : right node
    all_goals first
      | exact Or.inl (.intro node (.intro (by simp) (.intro inLeft inRight)))
      | exact ih.imp (fun h => h.imp fun _ hw => .intro (by simp [hw.1]) hw.2)
          (fun h => by simp [inLeft, inRight]; omega)

/-- Any two strict majorities of the same finite cluster intersect at some node. -/
theorem quorum_intersection {n : Nat} {left right : Fin n → Bool}
    (hl : IsMajority left) (hr : IsMajority right) :
    ∃ node : Fin n, left node = true ∧ right node = true := by
  rcases overlapOrBound left right (List.finRange n) with h | h
  . exact h.imp fun _ hw => hw.2
  . have := twiceMajorities n _ _ hl hr
    simp only [quorumSize, List.length_finRange] at h this
    omega

/-! ## Logs -/

/-- One replicated Raft log entry. -/
structure Entry (C : Type) where
  term : Nat
  cmd : C

/-- A 0-indexed chronological Raft log (list position `k` is Raft index `k + 1`). -/
abbrev Log (C : Type) := List (Entry C)

/-- Term of the last log entry, or 0 for an empty log (matches `raftnodestate-last-term`). -/
def lastTerm {C : Type} (l : Log C) : Nat :=
  match l[l.length - 1]? with
  | some e => e.term
  | none => 0

/-- Raft's term-first log freshness check used by RequestVote (`raft-log-up-to-date`). -/
def UpToDate {C : Type} (cand voter : Log C) : Prop :=
  lastTerm voter < lastTerm cand ∨
    (lastTerm cand = lastTerm voter ∧ voter.length ≤ cand.length)

/-- Entry terms are non-decreasing along a log. -/
def Sorted {C : Type} (l : Log C) : Prop :=
  ∀ (i j : Nat) (x y : Entry C), i ≤ j → l[i]? = some x → l[j]? = some y → x.term ≤ y.term

/-- AppendEntries prevLogIndex/prevLogTerm consistency check for a shipped prefix of length p. -/
def PrevOk {C : Type} (leader follower : Log C) (p : Nat) : Prop :=
  p = 0 ∨ ∃ x y, leader[p - 1]? = some x ∧ follower[p - 1]? = some y ∧ x.term = y.term

/-- Follower log after receiving the leader prefix of length m with conflict-only truncation. -/
def Merge {C : Type} (leader follower : Log C) (m : Nat) (result : Log C) : Prop :=
  (leader.take m <+: follower ∧ result = follower) ∨
    (¬ leader.take m <+: follower ∧ result = leader.take m)

/-! ## Cluster State and Transitions -/

/-- Replica role. -/
inductive Role where
  | follower
  | candidate
  | leader
  deriving DecidableEq

/-- Point update of a function. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- Record one vote (voter, term) ↦ candidate. -/
def updVote {n : Nat} (votes : Fin n → Nat → Option (Fin n)) (v : Fin n) (t : Nat)
    (c : Fin n) : Fin n → Nat → Option (Fin n) :=
  fun x T => if x = v ∧ T = t then some c else votes x T

/-- Global cluster state. `isLeader`, `hist` and `committed` are history variables:
`isLeader t c` records that `c` won term `t`, `hist t` is the log of term `t`'s leader
(append-only while it leads), and `committed k e Q` records a direct Figure 8 commit of
entry `e` at index `k` witnessed by quorum `Q`. -/
structure ClusterState (n : Nat) (C : Type) where
  term : Fin n → Nat
  role : Fin n → Role
  votes : Fin n → Nat → Option (Fin n)
  log : Fin n → Log C
  snap : Fin n → Nat
  isLeader : Nat → Fin n → Prop
  hist : Nat → Log C
  committed : Nat → Entry C → (Fin n → Bool) → Prop

/-- Initial state: all followers in term 0 with empty logs, no votes and no commits. -/
def initState (n : Nat) (C : Type) : ClusterState n C where
  term := fun _ => 0
  role := fun _ => .follower
  votes := fun _ _ => none
  log := fun _ => []
  snap := fun _ => 0
  isLeader := fun _ _ => False
  hist := fun _ => []
  committed := fun _ _ _ => False

/-- One atomic Raft action. -/
inductive Step {n : Nat} {C : Type} : ClusterState n C → ClusterState n C → Prop where
  /-- Election timeout: move to a higher term as candidate and vote for self. -/
  | startElection (s : ClusterState n C) (c : Fin n) (t : Nat) (hgt : s.term c < t) :
      Step s { s with
        term := upd s.term c t
        role := upd s.role c .candidate
        votes := updVote s.votes c t c }
  /-- RequestVote granted: voter has not voted in `t` and the candidate's log is up to date. -/
  | vote (s : ClusterState n C) (v c : Fin n) (t : Nat)
      (hle : s.term v ≤ t) (hnone : s.votes v t = none)
      (hct : s.term c = t) (hcand : s.role c = .candidate)
      (hutd : UpToDate (s.log c) (s.log v)) :
      Step s { s with
        term := upd s.term v t
        role := upd s.role v .follower
        votes := updVote s.votes v t c }
  /-- A candidate holding votes from a strict majority in its term becomes leader. -/
  | becomeLeader (s : ClusterState n C) (c : Fin n) (t : Nat) (Q : Fin n → Bool)
      (hQ : IsMajority Q) (hcand : s.role c = .candidate) (hct : s.term c = t)
      (hvotes : ∀ v, Q v = true → s.votes v t = some c) :
      Step s { s with
        role := upd s.role c .leader
        isLeader := fun T x => s.isLeader T x ∨ (T = t ∧ x = c)
        hist := upd s.hist t (s.log c) }
  /-- A leader appends a current-term entry (client command or the election no-op). -/
  | appendEntry (s : ClusterState n C) (c : Fin n) (cmd : C) (hl : s.role c = .leader) :
      Step s { s with
        log := upd s.log c (s.log c ++ [⟨s.term c, cmd⟩])
        hist := upd s.hist (s.term c) (s.hist (s.term c) ++ [⟨s.term c, cmd⟩]) }
  /-- AppendEntries delivery. The message carries a prefix of the log of the leader `src`
  elected in term `T`, as of any moment of its leadership (`hist T` only grows), so late,
  duplicated, and reordered messages from deposed leaders are included. The receiver accepts
  when its term is not higher than `T`. -/
  | replicate (s : ClusterState n C) (T : Nat) (src dst : Fin n) (p m : Nat) (newLog : Log C)
      (hl : s.isLeader T src) (hne : src ≠ dst) (hterm : s.term dst ≤ T)
      (hpm : p ≤ m) (hm : m ≤ (s.hist T).length)
      (hprev : PrevOk (s.hist T) (s.log dst) p)
      (hmerge : Merge (s.hist T) (s.log dst) m newLog) :
      Step s { s with
        term := upd s.term dst T
        role := upd s.role dst .follower
        log := upd s.log dst newLog }
  /-- Figure 8 commit: a current-term entry held by a quorum still in the leader's term. -/
  | commit (s : ClusterState n C) (c : Fin n) (k : Nat) (e : Entry C) (Q : Fin n → Bool)
      (hl : s.role c = .leader) (hk : (s.log c)[k]? = some e) (hterm : e.term = s.term c)
      (hQ : IsMajority Q)
      (hrep : ∀ v, Q v = true → (s.log v)[k]? = some e ∧ s.term v = s.term c) :
      Step s { s with
        committed := fun k' e' Q' => s.committed k' e' Q' ∨ (k' = k ∧ e' = e ∧ Q' = Q) }
  /-- Local compaction of a prefix covered by a committed entry the replica holds. -/
  | compact (s : ClusterState n C) (v : Fin n) (i k : Nat) (e : Entry C) (Q : Fin n → Bool)
      (hc : s.committed k e Q) (hk : (s.log v)[k]? = some e) (hi : i ≤ k + 1) :
      Step s { s with snap := upd s.snap v (max (s.snap v) i) }
  /-- InstallSnapshot delivery (possibly late) from the leader of term `T`: installs a snapshot
  of index `i` with the shipped prefix through a committed entry at index `k` (`i ≤ k + 1`). -/
  | installSnapshot (s : ClusterState n C) (T : Nat) (src dst : Fin n) (i k : Nat)
      (e : Entry C) (Q : Fin n → Bool) (newLog : Log C)
      (hl : s.isLeader T src) (hne : src ≠ dst) (hterm : s.term dst ≤ T)
      (hc : s.committed k e Q) (hk : (s.hist T)[k]? = some e) (hi : i ≤ k + 1)
      (hmerge : Merge (s.hist T) (s.log dst) (k + 1) newLog) :
      Step s { s with
        term := upd s.term dst T
        role := upd s.role dst .follower
        log := upd s.log dst newLog
        snap := upd s.snap dst (max (s.snap dst) i) }

/-- States reachable from `initState` by finitely many steps. -/
inductive Reachable {n : Nat} {C : Type} : ClusterState n C → Prop where
  | init : Reachable (initState n C)
  | step {s s' : ClusterState n C} : Reachable s → Step s s' → Reachable s'

/-! ## Basic Lemmas -/

section Basic
variable {α β : Type}

@[simp] theorem upd_same [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

theorem upd_ne [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) : upd f a b x = f x := by
  simp [upd, h]

theorem getElem?_lt {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length := by
  exact (List.getElem?_eq_some_iff.mp h).1

theorem eq_of_take {l₁ l₂ : List α} {m i : Nat} (h : l₁.take m = l₂.take m) (hi : i < m) :
    l₁[i]? = l₂[i]? := by
  rw [← List.getElem?_take_of_lt hi, h, List.getElem?_take_of_lt hi]

theorem prefix_getElem? {l₁ l₂ : List α} {i : Nat} {a : α} (h : l₁ <+: l₂)
    (hi : l₁[i]? = some a) : l₂[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (getElem?_lt hi)]
  exact hi

theorem take_getElem? {l : List α} {m i : Nat} {a : α} (h : (l.take m)[i]? = some a) :
    i < m ∧ l[i]? = some a := by
  have him : i < m := (Nat.lt_min.mp (by rw [<- List.length_take]; exact getElem?_lt h)).1
  exact .intro him (by rwa [<- List.getElem?_take_of_lt him])

theorem append_one_getElem? {l : List α} {x y : α} {j : Nat} (h : (l ++ [x])[j]? = some y) :
    (j < l.length ∧ l[j]? = some y) ∨ (j = l.length ∧ y = x) := by
  by_cases hj : j < l.length
  . exact Or.inl (.intro hj (by rwa [List.getElem?_append_left hj] at h))
  . have hk := getElem?_lt h
    simp only [List.length_append, List.length_singleton] at hk
    rw [List.getElem?_append_right (by omega), show j - l.length = 0 by omega] at h
    exact Or.inr (.intro (by omega) (Option.some.inj h).symm)

theorem getElem?_some_of_lt {l : List α} {i : Nat} (h : i < l.length) : ∃ a, l[i]? = some a :=
  ⟨l[i], List.getElem?_eq_getElem h⟩

private theorem upd_cases {A B : Type} [DecidableEq A] {P : B -> Prop} {f : A -> B} {a : A} {b : B} (x : A)
    (hb : x = a -> P b) (hf : Not (x = a) -> P (f x)) : P (upd f a b x) := by
  by_cases h : x = a
  . rw [h, upd_same]; exact hb h
  . rw [upd_ne _ _ h]; exact hf h

private theorem upd_append_get {A B : Type} [DecidableEq B] {f : B -> List A} {a b : B} {x y : A} {j : Nat}
    (h : (upd f a (f a ++ [x]) b)[j]? = some y) :
    (f b)[j]? = some y \/ (b = a /\ j = (f a).length /\ y = x) := by
  by_cases hb : b = a
  . subst hb; rw [upd_same] at h
    exact (append_one_getElem? h).imp (fun h => h.2) (fun h => .intro rfl h)
  . rw [upd_ne _ _ hb] at h; exact Or.inl h

private theorem upd_append_keep {A B : Type} [DecidableEq B] {f : B -> List A} {a b : B} {x y : A} {j : Nat}
    (h : (f b)[j]? = some y) : (upd f a (f a ++ [x]) b)[j]? = some y := by
  by_cases hb : b = a
  . subst hb; rw [upd_same, List.getElem?_append_left (getElem?_lt h)]; exact h
  . rw [upd_ne _ _ hb]; exact h

private theorem upd_append_take {A B : Type} [DecidableEq B] {f : B -> List A} {a b : B} {x : A} {j : Nat}
    (hj : j + 1 <= (f b).length) : (upd f a (f a ++ [x]) b).take (j + 1) = (f b).take (j + 1) := by
  by_cases hb : b = a
  . subst hb; rw [upd_same]; exact List.take_append_of_le_length hj
  . rw [upd_ne _ _ hb]

private theorem take_append_congr {A B G : Type} [DecidableEq B] [DecidableEq G] {f : B -> List A}
    {g : G -> List A} {a b : B} {a' b' : G} {x x' y : A} {j : Nat} (h : (f b)[j]? = some y)
    (ht : (f b).take (j + 1) = (g b').take (j + 1)) :
    (upd f a (f a ++ [x]) b).take (j + 1) = (upd g a' (g a' ++ [x']) b').take (j + 1) := by
  have hl := congrArg List.length ht
  simp only [List.length_take] at hl
  have := getElem?_lt h
  rw [upd_append_take (by omega), upd_append_take (by omega), ht]

end Basic

section LogLemmas
variable {C : Type}

theorem merge_cases {L f r : Log C} {m : Nat} (h : Merge L f m r) : r = f ∨ r = L.take m := by
  exact h.imp (fun h => h.2) (fun h => h.2)

/-- Every entry of a merged log comes from the follower log or the shipped leader prefix,
together with the corresponding prefix. -/
theorem merge_entry {L f r : Log C} {m j : Nat} {y : Entry C} (h : Merge L f m r)
    (hy : r[j]? = some y) :
    (f[j]? = some y ∧ r.take (j + 1) = f.take (j + 1)) ∨
      (L[j]? = some y ∧ j < m ∧ r.take (j + 1) = L.take (j + 1)) := by
  rcases merge_cases h with rfl | rfl
  · exact Or.inl ⟨hy, rfl⟩
  . have hh := take_getElem? hy
    exact Or.inr (.intro hh.2 (.intro hh.1 (by rw [List.take_take, Nat.min_eq_left (by omega)])))

theorem merge_sorted {L f r : Log C} {m : Nat} (h : Merge L f m r) (hL : Sorted L)
    (hf : Sorted f) : Sorted r := by
  rcases merge_cases h with rfl | rfl
  . exact hf
  . exact fun i j x y hij hx hy => hL i j x y hij (take_getElem? hx).2 (take_getElem? hy).2

theorem merge_termLe {L f r : Log C} {m T : Nat} (h : Merge L f m r)
    (hL : ∀ (j : Nat) (y : Entry C), L[j]? = some y → y.term ≤ T)
    (hf : ∀ (j : Nat) (y : Entry C), f[j]? = some y → y.term ≤ T) :
    ∀ (j : Nat) (y : Entry C), r[j]? = some y → y.term ≤ T := by
  exact fun j y hy => (merge_entry h hy).elim (fun h1 => hf j y h1.1) (fun h1 => hL j y h1.1)

/-- A merge never loses an index shipped in the leader prefix. -/
theorem merge_gets {L f r : Log C} {m k : Nat} {e : Entry C} (h : Merge L f m r)
    (hk : k < m) (hL : L[k]? = some e) : r[k]? = some e := by
  have hLt : (L.take m)[k]? = some e := by rw [List.getElem?_take_of_lt hk]; exact hL
  rcases h with ⟨hp, rfl⟩ | ⟨_, rfl⟩
  · exact prefix_getElem? hp hLt
  · exact hLt

/-- A merge keeps an entry on which leader and follower already agree (with equal prefixes). -/
theorem merge_keeps {L f r : Log C} {m k : Nat} {e : Entry C} (h : Merge L f m r)
    (hL : L[k]? = some e) (hf : f[k]? = some e) (htake : L.take (k + 1) = f.take (k + 1)) :
    r[k]? = some e := by
  by_cases hm : k < m
  · exact merge_gets h hm hL
  . rcases h with h | h
    . rw [h.2]; exact hf
    . refine absurd ?_ h.1
      rw [<- Nat.min_eq_left (show m <= k + 1 by omega), <- List.take_take, htake, List.take_take]
      exact List.take_prefix _ f

theorem sorted_append {l : Log C} {x : Entry C} (hs : Sorted l)
    (hle : ∀ (j : Nat) (y : Entry C), l[j]? = some y → y.term ≤ x.term) : Sorted (l ++ [x]) := by
  intro i j a b hij ha hb
  rcases append_one_getElem? ha with ha | ha <;> rcases append_one_getElem? hb with hb | hb
  . exact hs i j a b hij ha.2 hb.2
  . rw [hb.2]; exact hle i a ha.2
  . omega
  . rw [ha.2, hb.2]; exact Nat.le_refl _

end LogLemmas

/-! ## The Inductive Invariant -/

section Invariant
variable {n : Nat} {C : Type}

/-- The inductive invariant from which every safety theorem follows. -/
structure Inv (s : ClusterState n C) : Prop where
  votesBound : ∀ v t c, s.votes v t = some c → t ≤ s.term v
  votesTarget : ∀ v t c, s.votes v t = some c → t ≤ s.term c
  candVote : ∀ c, s.role c = .candidate → s.votes c (s.term c) = some c
  leaderSelfVote : ∀ t c, s.isLeader t c → s.votes c t = some c
  leaderQuorum : ∀ t c, s.isLeader t c →
    ∃ Q : Fin n → Bool, IsMajority Q ∧ ∀ v, Q v = true → s.votes v t = some c
  leaderRole : ∀ c, s.isLeader (s.term c) c → s.role c = .leader
  leaderSync : ∀ c, s.role c = .leader → s.isLeader (s.term c) c ∧ s.log c = s.hist (s.term c)
  termLe : ∀ (u : Fin n) (j : Nat) (y : Entry C), (s.log u)[j]? = some y → y.term ≤ s.term u
  sortedLog : ∀ u, Sorted (s.log u)
  sortedHist : ∀ T c, s.isLeader T c → Sorted (s.hist T)
  origin : ∀ (u : Fin n) (j : Nat) (y : Entry C), (s.log u)[j]? = some y →
    (∃ c, s.isLeader y.term c) ∧ (s.log u).take (j + 1) = (s.hist y.term).take (j + 1)
  lc : ∀ (k : Nat) (e : Entry C) (Q : Fin n → Bool), s.committed k e Q → ∀ T c, s.isLeader T c → e.term ≤ T →
    (s.hist T)[k]? = some e
  commitLeader : ∀ (k : Nat) (e : Entry C) (Q : Fin n → Bool), s.committed k e Q → ∃ c, s.isLeader e.term c
  cqh : ∀ (k : Nat) (e : Entry C) (Q : Fin n → Bool), s.committed k e Q → IsMajority Q ∧ ∀ v, Q v = true → (s.log v)[k]? = some e
  voteImp : ∀ (k : Nat) (e : Entry C) (Q : Fin n → Bool) (v c : Fin n), s.committed k e Q → Q v = true → s.votes v (s.term c) = some c →
    s.role c = .candidate → e.term < s.term c → (s.log c)[k]? = some e
  snapSafe : ∀ v, s.snap v = 0 ∨
    ∃ (k : Nat) (e : Entry C) (Q : Fin n → Bool),
      s.committed k e Q ∧ (s.log v)[k]? = some e ∧ s.snap v ≤ k + 1
  histTermLe : ∀ T c, s.isLeader T c → ∀ (j : Nat) (y : Entry C), (s.hist T)[j]? = some y → y.term ≤ T
  originHist : ∀ T c, s.isLeader T c → ∀ (j : Nat) (y : Entry C), (s.hist T)[j]? = some y →
    (∃ c', s.isLeader y.term c') ∧ (s.hist T).take (j + 1) = (s.hist y.term).take (j + 1)

theorem inv_init : Inv (initState n C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [initState, Sorted]

/-- Election safety within an invariant state: two leaders of one term coincide. -/
theorem Inv.unique {s : ClusterState n C} (I : Inv s) {t : Nat} {c₁ c₂ : Fin n}
    (h₁ : s.isLeader t c₁) (h₂ : s.isLeader t c₂) : c₁ = c₂ := by
  obtain ⟨Q₁, hQ₁, hv₁⟩ := I.leaderQuorum t c₁ h₁
  obtain ⟨Q₂, hQ₂, hv₂⟩ := I.leaderQuorum t c₂ h₂
  obtain ⟨v, in₁, in₂⟩ := quorum_intersection hQ₁ hQ₂
  have e₁ := hv₁ v in₁
  rw [hv₂ v in₂] at e₁
  exact (Option.some.inj e₁).symm

/-- Log matching within an invariant state. -/
theorem Inv.matching {s : ClusterState n C} (I : Inv s) {u w : Fin n} {k : Nat}
    {x y : Entry C} (hx : (s.log u)[k]? = some x) (hy : (s.log w)[k]? = some y)
    (ht : x.term = y.term) : (s.log u).take (k + 1) = (s.log w).take (k + 1) := by
  rw [(I.origin u k x hx).2, (I.origin w k y hy).2, ht]

/-- A current leader holds every committed entry whose term does not exceed its own. -/
theorem Inv.leaderHas {s : ClusterState n C} (I : Inv s) {k : Nat} {e : Entry C}
    {Q : Fin n → Bool} (hc : s.committed k e Q) {c : Fin n} (hl : s.role c = .leader)
    (hle : e.term ≤ s.term c) : (s.log c)[k]? = some e := by
  rw [(I.leaderSync c hl).2]
  exact I.lc k e Q hc (s.term c) c (I.leaderSync c hl).1 hle

/-- Core of Leader Completeness: a log that is up to date with respect to a log holding a
committed entry also holds it. -/
theorem Inv.upToDateHas {s : ClusterState n C} (I : Inv s) {k : Nat} {e : Entry C}
    {Q : Fin n → Bool} (hc : s.committed k e Q) {v c : Fin n}
    (hv : (s.log v)[k]? = some e) (hu : UpToDate (s.log c) (s.log v)) :
    (s.log c)[k]? = some e := by
  have hkv := getElem?_lt hv
  have hc0 : 0 < (s.log c).length := by
    rcases hu with h | h
    . exact Nat.pos_of_ne_zero fun h0 => by simp [lastTerm, List.eq_nil_of_length_eq_zero h0] at h
    . omega
  cases getElem?_some_of_lt (l := s.log v) (i := (s.log v).length - 1) (by omega); rename_i yv hyv
  cases getElem?_some_of_lt (l := s.log c) (i := (s.log c).length - 1) (by omega); rename_i yc hyc
  have hev : e.term <= yv.term := I.sortedLog v k _ e yv (by omega) hv hyv
  have htc := I.origin c _ yc hyc
  simp only [UpToDate, lastTerm, hyv, hyc] at hu
  rcases hu with hA | hB
  . -- Candidate's last term is higher: its last entry comes from a later leader's log.
    cases htc.1; rename_i x hx
    have hhist := I.lc k e Q hc yc.term x hx (by omega)
    have hk : k < (s.log c).length - 1 := Nat.lt_of_not_le fun hk => absurd (I.sortedHist yc.term x hx _ k yc e hk
      (by rw [<- eq_of_take htc.2 (Nat.lt_succ_self _)]; exact hyc) hhist) (by omega)
    rw [eq_of_take htc.2 (by omega)]; exact hhist
  . -- Equal last terms: both last entries come from the same leader log.
    rw [eq_of_take htc.2 (by omega), hB.1, <- eq_of_take (I.origin v _ yv hyv).2 (by omega)]
    exact hv

/-- Committed entries are never lost from a replica that holds them when it accepts
AppendEntries or InstallSnapshot (possibly late) from the leader of a term not lower than its own. -/
theorem Inv.keep {s : ClusterState n C} (I : Inv s) {k : Nat} {e : Entry C}
    {Q : Fin n → Bool} (hc : s.committed k e Q) {T : Nat} {src dst : Fin n} {m : Nat}
    {r : Log C} (hl : s.isLeader T src) (hterm : s.term dst ≤ T)
    (hd : (s.log dst)[k]? = some e) (hmerge : Merge (s.hist T) (s.log dst) m r) :
    r[k]? = some e := by
  have hs := I.lc k e Q hc T src hl (Nat.le_trans (I.termLe dst k e hd) hterm)
  exact merge_keeps hmerge hs hd (by rw [(I.originHist T src hl k e hs).2, (I.origin dst k e hd).2])

end Invariant

/-! ## Preservation, one lemma per transition -/

section Preservation
variable {n : Nat} {C : Type}

/-- Votes are never overwritten by a step that only fills an empty slot. -/
theorem updVote_keep {votes : Fin n → Nat → Option (Fin n)} {v : Fin n} {t : Nat} {c : Fin n}
    (hnone : votes v t = none) {x : Fin n} {T : Nat} {y : Fin n} (h : votes x T = some y) :
    updVote votes v t c x T = some y := by
  unfold updVote
  split
  . rename_i hx; rw [hx.1, hx.2, hnone] at h; cases h
  . exact h

theorem updVote_cases {votes : Fin n → Nat → Option (Fin n)} {v : Fin n} {t : Nat} {c : Fin n}
    {x : Fin n} {T : Nat} {y : Fin n} (h : updVote votes v t c x T = some y) :
    (x = v ∧ T = t ∧ y = c) ∨ (¬ (x = v ∧ T = t) ∧ votes x T = some y) := by
  unfold updVote at h
  split at h
  . rename_i hx; exact Or.inl (.intro hx.1 (.intro hx.2 (Option.some.inj h).symm))
  . rename_i hx; exact Or.inr (.intro hx h)

private theorem le_upd_of_le {f : Fin n -> Nat} {a : Fin n} {b : Nat} (h : f a <= b) (x : Fin n) :
    f x <= upd f a b x :=
  upd_cases (P := fun v => f x <= v) x (fun hx => by rw [hx]; exact h) fun _ => Nat.le_refl _

private theorem upd_role {f : Fin n -> Role} {d x : Fin n} {r0 r : Role} (h : upd f d r0 x = r)
    (hr : Not (r0 = r)) : Not (x = d) /\ f x = r := by
  by_cases hx : x = d
  . rw [hx, upd_same] at h; exact absurd h hr
  . rw [upd_ne _ _ hx] at h; exact .intro hx h

private theorem updVote_bounds {votes : Fin n -> Nat -> Option (Fin n)} {term term' : Fin n -> Nat}
    {v c : Fin n} {t : Nat} (hge : forall x, term x <= term' x) (hv : t <= term' v) (hc : t <= term' c)
    (hb : forall x T y, votes x T = some y -> T <= term x)
    (ht : forall x T y, votes x T = some y -> T <= term y) :
    (forall x T y, updVote votes v t c x T = some y -> T <= term' x) /\
      (forall x T y, updVote votes v t c x T = some y -> T <= term' y) := by
  refine .intro (fun x T y h => ?_) (fun x T y h => ?_) <;> rcases updVote_cases h with h | h
  . rw [h.1, h.2.1]; exact hv
  . exact Nat.le_trans (hb x T y h.2) (hge x)
  . rw [h.2.1, h.2.2]; exact hc
  . exact Nat.le_trans (ht x T y h.2) (hge y)

private theorem snapSafe_of {s : ClusterState n C} (I : Inv s) {log' : Fin n -> Log C}
    {comm' : Nat -> Entry C -> (Fin n -> Bool) -> Prop} (hc : forall k e Q, s.committed k e Q -> comm' k e Q)
    (hl : forall v k e Q, s.committed k e Q -> (s.log v)[k]? = some e -> (log' v)[k]? = some e) (v : Fin n) :
    s.snap v = 0 \/ exists k e Q, comm' k e Q /\ (log' v)[k]? = some e /\ s.snap v <= k + 1 :=
  (I.snapSafe v).imp id fun h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    .intro (hc _ _ _ h.1) (.intro (hl v _ _ _ h.1 h.2.1) h.2.2)

private theorem snapSafe_upd_max {s : ClusterState n C} {log' : Fin n -> Log C} {v : Fin n} {i k : Nat}
    {e : Entry C} {Q : Fin n -> Bool} (hc : s.committed k e Q) (hk : (log' v)[k]? = some e) (hi : i <= k + 1)
    (hs : forall w, s.snap w = 0 \/
      exists k e Q, s.committed k e Q /\ (log' w)[k]? = some e /\ s.snap w <= k + 1) (w : Fin n) :
    upd s.snap v (max (s.snap v) i) w = 0 \/ exists k e Q, s.committed k e Q /\ (log' w)[k]? = some e /\
      upd s.snap v (max (s.snap v) i) w <= k + 1 := by
  by_cases hwv : w = v
  . subst hwv; rw [upd_same]
    rcases Nat.le_total (s.snap w) i with h | h
    . rw [Nat.max_eq_right h]; exact .inr (.intro k (.intro e (.intro Q (.intro hc (.intro hk hi)))))
    . rw [Nat.max_eq_left h]; exact hs w
  . rw [upd_ne _ _ hwv]; exact hs w

private theorem keep_upd {s : ClusterState n C} (I : Inv s) {T : Nat} {src dst : Fin n} {m : Nat}
    {r : Log C} (hl : s.isLeader T src) (hterm : s.term dst <= T)
    (hmerge : Merge (s.hist T) (s.log dst) m r) (v : Fin n) (k : Nat) (e : Entry C) (Q : Fin n -> Bool)
    (hc : s.committed k e Q) (hk : (s.log v)[k]? = some e) : (upd s.log dst r v)[k]? = some e :=
  upd_cases (P := fun L => L[k]? = some e) v (fun h => by subst h; exact I.keep hc hl hterm hk hmerge) fun _ => hk

theorem inv_startElection {s : ClusterState n C} (I : Inv s) (c : Fin n) (t : Nat)
    (hgt : s.term c < t) :
    Inv { s with
      term := upd s.term c t
      role := upd s.role c .candidate
      votes := updVote s.votes c t c } := by
  have hnone : s.votes c t = none := by
    cases h : s.votes c t <;> first | rfl | (have := I.votesBound c t _ h; omega)
  have termGe := le_upd_of_le (f := s.term) (Nat.le_of_lt hgt)
  have hv := updVote_bounds (v := c) (c := c) (t := t) termGe (by simp) (by simp) I.votesBound I.votesTarget
  refine { I with
    votesBound := hv.1, votesTarget := hv.2, candVote := ?_, leaderRole := ?_, leaderSync := ?_,
    leaderSelfVote := fun T x h => updVote_keep hnone (I.leaderSelfVote T x h),
    leaderQuorum := fun T x h => (I.leaderQuorum T x h).imp fun _ h =>
      .intro h.1 fun v hv => updVote_keep hnone (h.2 v hv),
    termLe := fun u j y h => Nat.le_trans (I.termLe u j y h) (termGe u), voteImp := ?_ }
  all_goals dsimp only
  . intro x hx
    by_cases hxc : x = c
    . subst hxc; simp [updVote]
    . rw [upd_ne _ _ hxc] at hx |-; exact updVote_keep hnone (I.candVote x hx)
  . intro x h
    by_cases hxc : x = c
    . subst hxc; rw [upd_same] at h; have := I.votesBound x t x (I.leaderSelfVote t x h); omega
    . rw [upd_ne _ _ hxc] at h |-; exact I.leaderRole x h
  . intro x h
    have hx := upd_role h (by decide)
    rw [upd_ne _ _ hx.1]; exact I.leaderSync x hx.2
  . intro k e Q v x hc hQv hvote hcand hlt
    by_cases hxc : x = c
    . subst hxc; rw [upd_same] at hvote hlt
      rcases updVote_cases hvote with h | h
      . rw [<- h.1]; exact (I.cqh k e Q hc).2 v hQv
      . have := I.votesTarget v t x h.2; exfalso; omega
    . rw [upd_ne _ _ hxc] at hvote hcand hlt
      rcases updVote_cases hvote with h | h
      . exact absurd h.2.2 hxc
      . exact I.voteImp k e Q v x hc hQv h.2 hcand hlt

theorem inv_vote {s : ClusterState n C} (I : Inv s) (v c : Fin n) (t : Nat)
    (hle : s.term v ≤ t) (hnone : s.votes v t = none) (hct : s.term c = t)
    (hcand : s.role c = .candidate) (hutd : UpToDate (s.log c) (s.log v)) :
    Inv { s with
      term := upd s.term v t
      role := upd s.role v .follower
      votes := updVote s.votes v t c } := by
  have termGe := le_upd_of_le (f := s.term) hle
  have hvc : Not (v = c) := fun h => by
    subst h; have := I.candVote v hcand; rw [hct, hnone] at this; cases this
  have hv := updVote_bounds (v := v) (c := c) (t := t) termGe (by simp) (by rw [upd_ne _ _ (Ne.symm hvc)]; omega)
    I.votesBound I.votesTarget
  refine { I with
    votesBound := hv.1, votesTarget := hv.2, candVote := ?_, leaderRole := ?_, leaderSync := ?_,
    leaderSelfVote := fun T x h => updVote_keep hnone (I.leaderSelfVote T x h),
    leaderQuorum := fun T x h => (I.leaderQuorum T x h).imp fun _ h =>
      .intro h.1 fun w hw => updVote_keep hnone (h.2 w hw),
    termLe := fun u j y h => Nat.le_trans (I.termLe u j y h) (termGe u), voteImp := ?_ }
  all_goals dsimp only
  . intro x hx
    have hx := upd_role hx (by decide)
    rw [upd_ne _ _ hx.1]; exact updVote_keep hnone (I.candVote x hx.2)
  . intro x h
    by_cases hxv : x = v
    . subst hxv; rw [upd_same] at h; have := I.leaderSelfVote t x h; rw [hnone] at this; cases this
    . rw [upd_ne _ _ hxv] at h |-; exact I.leaderRole x h
  . intro x h
    have hx := upd_role h (by decide)
    rw [upd_ne _ _ hx.1]; exact I.leaderSync x hx.2
  . intro k e Q w x hc hQw hvote hxcand hlt
    have hx := upd_role hxcand (by decide)
    rw [upd_ne _ _ hx.1] at hvote hlt
    rcases updVote_cases hvote with h | h
    . rw [h.2.2]; exact I.upToDateHas hc (by rw [<- h.1]; exact (I.cqh k e Q hc).2 w hQw) hutd
    . exact I.voteImp k e Q w x hc hQw h.2 hx.2 hlt

theorem inv_becomeLeader {s : ClusterState n C} (I : Inv s) (c : Fin n) (t : Nat)
    (Q : Fin n → Bool) (hQ : IsMajority Q) (hcand : s.role c = .candidate) (hct : s.term c = t)
    (hvotes : ∀ v, Q v = true → s.votes v t = some c) :
    Inv { s with
      role := upd s.role c .leader
      isLeader := fun T x => s.isLeader T x ∨ (T = t ∧ x = c)
      hist := upd s.hist t (s.log c) } := by
  -- No replica has won term t yet.
  have noLeader : forall x, Not (s.isLeader t x) := fun x hx => by
    cases I.leaderQuorum t x hx; rename_i Q' hQ'
    cases quorum_intersection hQ hQ'.1; rename_i w hw
    have h1 := hvotes w hw.1; rw [hQ'.2 w hw.2] at h1; cases h1
    have := I.leaderRole c (by rw [hct]; exact hx); rw [hcand] at this; cases this
  have histEq : forall T, (exists x, s.isLeader T x) -> upd s.hist t (s.log c) T = s.hist T :=
    fun T hx => upd_ne _ _ fun h => by subst h; exact hx.elim noLeader
  have lift : forall {L : Log C} {j : Nat} {y : Entry C}, (exists x, s.isLeader y.term x) /\
      L.take (j + 1) = (s.hist y.term).take (j + 1) -> (exists x, s.isLeader y.term x \/ (y.term = t /\ x = c)) /\
      L.take (j + 1) = (upd s.hist t (s.log c) y.term).take (j + 1) :=
    fun h => .intro (h.1.imp fun _ h => Or.inl h) (by rw [histEq _ h.1]; exact h.2)
  refine { I with
    candVote := fun x hx => I.candVote x (upd_role hx (by decide)).2,
    leaderSelfVote := fun T x h => h.elim (I.leaderSelfVote T x) fun h => by
      rw [h.1, h.2, <- hct]; exact I.candVote c hcand,
    leaderQuorum := fun T x h => h.elim (I.leaderQuorum T x) fun h => by
      rw [h.1, h.2]; exact .intro Q (.intro hQ hvotes),
    commitLeader := fun k e Q' hc => (I.commitLeader k e Q' hc).imp fun _ h => Or.inl h,
    voteImp := fun k e Q' v x hc hQv hvote hxcand hlt =>
      I.voteImp k e Q' v x hc hQv hvote (upd_role hxcand (by decide)).2 hlt,
    leaderRole := ?_, leaderSync := ?_, sortedHist := ?_, lc := ?_, histTermLe := ?_,
    origin := fun u j y hy => lift (I.origin u j y hy), originHist := ?_ }
  all_goals dsimp only
  . intro x h
    by_cases hxc : x = c
    . rw [hxc, upd_same]
    . rw [upd_ne _ _ hxc]; exact I.leaderRole x (h.resolve_right fun h => hxc h.2)
  . intro x hx
    by_cases hxc : x = c
    . subst hxc; rw [hct, upd_same]; exact .intro (Or.inr (.intro rfl rfl)) rfl
    . rw [upd_ne _ _ hxc] at hx
      have h := I.leaderSync x hx
      exact .intro (Or.inl h.1) (by rw [histEq _ (.intro x h.1)]; exact h.2)
  . exact fun T x hx => upd_cases (P := Sorted) T (fun _ => I.sortedLog c)
      fun hT => I.sortedHist T x (hx.resolve_right fun h => hT h.1)
  . intro k e Q' hc T x hx hle
    by_cases hT : T = t
    . subst hT; rw [upd_same]
      have hlt : e.term < T := Nat.lt_of_le_of_ne hle fun h => by
        rw [<- h] at noLeader; exact (I.commitLeader k e Q' hc).elim noLeader
      cases quorum_intersection (I.cqh k e Q' hc).1 hQ; rename_i w hw
      exact I.voteImp k e Q' w c hc hw.1 (by rw [hct]; exact hvotes w hw.2) hcand (by omega)
    . rw [upd_ne _ _ hT]; exact I.lc k e Q' hc T x (hx.resolve_right fun h => hT h.1) hle
  . intro T x hx j y hy
    by_cases hT : T = t
    . rw [hT, upd_same] at hy; have := I.termLe c j y hy; omega
    . rw [upd_ne _ _ hT] at hy; exact I.histTermLe T x (hx.resolve_right fun h => hT h.1) j y hy
  . intro T x hx j y hy
    by_cases hT : T = t
    . rw [hT, upd_same] at hy |-; exact lift (I.origin c j y hy)
    . rw [upd_ne _ _ hT] at hy |-; exact lift (I.originHist T x (hx.resolve_right fun h => hT h.1) j y hy)

theorem inv_appendEntry {s : ClusterState n C} (I : Inv s) (c : Fin n) (cmd : C)
    (hl : s.role c = .leader) :
    Inv { s with
      log := upd s.log c (s.log c ++ [⟨s.term c, cmd⟩])
      hist := upd s.hist (s.term c) (s.hist (s.term c) ++ [⟨s.term c, cmd⟩]) } := by
  have hlead := (I.leaderSync c hl).1
  have hsync := (I.leaderSync c hl).2
  refine { I with
    lc := fun k e Q hc T x hx hle => upd_append_keep (I.lc k e Q hc T x hx hle),
    cqh := fun k e Q hc => .intro (I.cqh k e Q hc).1 fun v hv => upd_append_keep ((I.cqh k e Q hc).2 v hv),
    voteImp := fun k e Q v x hc hQv hvote hxcand hlt =>
      upd_append_keep (I.voteImp k e Q v x hc hQv hvote hxcand hlt),
    snapSafe := snapSafe_of I (fun _ _ _ h => h) (fun _ _ _ _ _ h => upd_append_keep h),
    sortedLog := fun u => upd_cases (P := Sorted) u (fun _ => sorted_append (I.sortedLog c) (I.termLe c))
      fun _ => I.sortedLog u,
    sortedHist := fun T x hx => upd_cases (P := Sorted) T
      (fun _ => by rw [<- hsync]; exact sorted_append (I.sortedLog c) (I.termLe c)) fun _ => I.sortedHist T x hx,
    leaderSync := ?_, termLe := ?_, origin := ?_, histTermLe := ?_, originHist := ?_ }
  all_goals dsimp only
  . intro x hx
    have h := I.leaderSync x hx
    refine .intro h.1 ?_
    by_cases hxc : x = c
    . subst hxc; rw [upd_same, upd_same, hsync]
    . rw [upd_ne _ _ hxc, upd_ne _ _ (fun h' => hxc (I.unique (by rw [<- h']; exact h.1) hlead)), h.2]
  . intro u j y h
    rcases upd_append_get h with h | h
    . exact I.termLe u j y h
    . rw [h.1, h.2.2]; exact Nat.le_refl _
  . intro u j y h
    rcases upd_append_get h with h | h
    . exact .intro (I.origin u j y h).1 (take_append_congr h (I.origin u j y h).2)
    . rw [h.1, h.2.2]
      exact .intro (.intro c hlead) (by simp only [upd_same, hsync])
  . intro T x hx j y hy
    rcases upd_append_get hy with h | h
    . exact I.histTermLe T x hx j y h
    . rw [h.1, h.2.2]; exact Nat.le_refl _
  . intro T x hx j y hy
    rcases upd_append_get hy with h | h
    . exact .intro (I.originHist T x hx j y h).1 (take_append_congr h (I.originHist T x hx j y h).2)
    . rw [h.1, h.2.2]; exact .intro (.intro c hlead) rfl
/-- Shared preservation argument for AppendEntries and InstallSnapshot deliveries. -/
theorem inv_deliver {s : ClusterState n C} (I : Inv s) (T : Nat) (src dst : Fin n) (m : Nat)
    (newLog : Log C) (newSnap : Fin n → Nat)
    (hl : s.isLeader T src) (hne : src ≠ dst) (hterm : s.term dst ≤ T)
    (hmerge : Merge (s.hist T) (s.log dst) m newLog)
    (hsnap : ∀ v, newSnap v = 0 ∨
      ∃ k e Q, s.committed k e Q ∧ (upd s.log dst newLog v)[k]? = some e ∧ newSnap v ≤ k + 1) :
    Inv { s with
      term := upd s.term dst T
      role := upd s.role dst .follower
      log := upd s.log dst newLog
      snap := newSnap } := by
  have termGe := le_upd_of_le (f := s.term) hterm
  refine { I with
    votesBound := fun v T' y h => Nat.le_trans (I.votesBound v T' y h) (termGe v),
    votesTarget := fun v T' y h => Nat.le_trans (I.votesTarget v T' y h) (termGe y),
    sortedLog := fun u => upd_cases (P := Sorted) u
      (fun _ => merge_sorted hmerge (I.sortedHist T src hl) (I.sortedLog dst)) fun _ => I.sortedLog u,
    cqh := fun k e Q hc => .intro (I.cqh k e Q hc).1 fun v hv =>
      keep_upd I hl hterm hmerge v k e Q hc ((I.cqh k e Q hc).2 v hv),
    snapSafe := hsnap, candVote := ?_, leaderRole := ?_, leaderSync := ?_, termLe := ?_, origin := ?_,
    voteImp := ?_ }
  all_goals dsimp only
  . intro x hx
    have hx := upd_role hx (by decide)
    rw [upd_ne _ _ hx.1]; exact I.candVote x hx.2
  . intro x h
    by_cases hxd : x = dst
    . subst hxd; rw [upd_same] at h; exact absurd (I.unique h hl).symm hne
    . rw [upd_ne _ _ hxd] at h |-; exact I.leaderRole x h
  . intro x h
    have hx := upd_role h (by decide)
    simp only [upd_ne _ _ hx.1]; exact I.leaderSync x hx.2
  . intro u j y h
    by_cases hud : u = dst
    . subst hud; rw [upd_same] at h |-
      exact merge_termLe hmerge (I.histTermLe T src hl) (fun j y h => Nat.le_trans (I.termLe u j y h) hterm) j y h
    . simp only [upd_ne _ _ hud] at h |-; exact I.termLe u j y h
  . intro u j y h
    by_cases hud : u = dst
    . subst hud; rw [upd_same] at h |-
      rcases merge_entry hmerge h with h | h
      . rw [h.2]; exact I.origin u j y h.1
      . rw [h.2.2]; exact I.originHist T src hl j y h.1
    . rw [upd_ne _ _ hud] at h |-; exact I.origin u j y h
  . intro k e Q v x hc hQv hvote hxcand hlt
    have hx := upd_role hxcand (by decide)
    simp only [upd_ne _ _ hx.1] at hvote hlt |-
    exact I.voteImp k e Q v x hc hQv hvote hx.2 hlt

theorem inv_commit {s : ClusterState n C} (I : Inv s) (c : Fin n) (k : Nat) (e : Entry C)
    (Q : Fin n → Bool) (hl : s.role c = .leader) (hk : (s.log c)[k]? = some e)
    (hterm : e.term = s.term c) (hQ : IsMajority Q)
    (hrep : ∀ v, Q v = true → (s.log v)[k]? = some e ∧ s.term v = s.term c) :
    Inv { s with
      committed := fun k' e' Q' => s.committed k' e' Q' ∨ (k' = k ∧ e' = e ∧ Q' = Q) } := by
  have hlead := (I.leaderSync c hl).1
  refine { I with
    commitLeader := fun k' e' Q' hc => hc.elim (I.commitLeader k' e' Q') fun hc => by
      rw [hc.2.1, hterm]; exact .intro c hlead,
    cqh := fun k' e' Q' hc => hc.elim (I.cqh k' e' Q') fun hc => by
      rw [hc.1, hc.2.1, hc.2.2]; exact .intro hQ fun v hv => (hrep v hv).1,
    voteImp := fun k' e' Q' v x hc hQv hvote hxcand hlt =>
      hc.elim (fun hc => I.voteImp k' e' Q' v x hc hQv hvote hxcand hlt) fun hc => by
        rw [hc.2.1] at hlt; rw [hc.2.2] at hQv
        have := I.votesBound v _ x hvote; have := (hrep v hQv).2; exfalso; omega,
    snapSafe := snapSafe_of I (fun _ _ _ h => Or.inl h) (fun _ _ _ _ _ h => h), lc := ?_ }
  intro k' e' Q' hc T x hx hle
  rcases hc with hc | hc
  . exact I.lc k' e' Q' hc T x hx hle
  . have h1 := hc.1; have h2 := hc.2.1; subst h1 h2
    rcases Nat.lt_or_ge (s.term c) T with hlt | hge
    . -- A later leader's vote quorum meets the commit quorum, whose members are in term e.term.
      cases I.leaderQuorum T x hx; rename_i Qx hQx
      cases quorum_intersection hQ hQx.1; rename_i w hw
      have := I.votesBound w T x (hQx.2 w hw.2); have := (hrep w hw.1).2; exfalso; omega
    . rw [show T = s.term c by omega, <- (I.leaderSync c hl).2]; exact hk

theorem inv_compact {s : ClusterState n C} (I : Inv s) (v : Fin n) (i k : Nat) (e : Entry C)
    (Q : Fin n → Bool) (hc : s.committed k e Q) (hk : (s.log v)[k]? = some e)
    (hi : i ≤ k + 1) :
    Inv { s with snap := upd s.snap v (max (s.snap v) i) } := by
  exact { I with snapSafe := snapSafe_upd_max hc hk hi I.snapSafe }

/-- The inductive invariant is preserved by every transition. -/
theorem inv_step {s s' : ClusterState n C} (I : Inv s) (h : Step s s') : Inv s' := by
  cases h with
  | startElection c t hgt => exact inv_startElection I c t hgt
  | vote v c t hle hnone hct hcand hutd => exact inv_vote I v c t hle hnone hct hcand hutd
  | becomeLeader c t Q hQ hcand hct hvotes => exact inv_becomeLeader I c t Q hQ hcand hct hvotes
  | appendEntry c cmd hl => exact inv_appendEntry I c cmd hl
  | replicate T src dst p m newLog hl hne hterm _ _ _ hmerge =>
    exact inv_deliver I T src dst m newLog s.snap hl hne hterm hmerge
      (snapSafe_of I (fun _ _ _ h => h) (keep_upd I hl hterm hmerge))
  | commit c k e Q hl hk hterm hQ hrep => exact inv_commit I c k e Q hl hk hterm hQ hrep
  | compact v i k e Q hc hk hi => exact inv_compact I v i k e Q hc hk hi
  | installSnapshot T src dst i k e Q newLog hl hne hterm hc hk hi hmerge =>
    exact inv_deliver I T src dst (k + 1) newLog _ hl hne hterm hmerge (snapSafe_upd_max hc
      (by rw [upd_same]; exact merge_gets hmerge (Nat.lt_succ_self k) hk) hi
      (snapSafe_of I (fun _ _ _ h => h) (keep_upd I hl hterm hmerge)))

/-- Every reachable state satisfies the invariant. -/
theorem reachable_inv {s : ClusterState n C} (h : Reachable s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hstep ih => exact inv_step ih hstep

end Preservation

/-! ## Safety Theorems (by induction over `Reachable`) -/

section Safety
variable {n : Nat} {C : Type}

/-- Election Safety: at most one leader is elected in any term. -/
theorem election_safety {s : ClusterState n C} (h : Reachable s) {t : Nat} {c₁ c₂ : Fin n}
    (h₁ : s.isLeader t c₁) (h₂ : s.isLeader t c₂) : c₁ = c₂ :=
  (reachable_inv h).unique h₁ h₂

/-- Log Matching: entries with equal index and term are equal and have identical prefixes. -/
theorem log_matching {s : ClusterState n C} (h : Reachable s) {u w : Fin n} {k : Nat}
    {x y : Entry C} (hx : (s.log u)[k]? = some x) (hy : (s.log w)[k]? = some y)
    (ht : x.term = y.term) :
    x = y ∧ (s.log u).take (k + 1) = (s.log w).take (k + 1) := by
  have htake := (reachable_inv h).matching hx hy ht
  have := eq_of_take htake (Nat.lt_succ_self k)
  rw [hx, hy] at this
  exact .intro (Option.some.inj this) htake

/-- Leader Completeness (Figure 8): an entry committed in its own term is present at the
same index in the log of every leader of that or any later term, both in the history of
each elected leader and in the live log of every current leader. -/
theorem leader_completeness {s : ClusterState n C} (h : Reachable s) {k : Nat}
    {e : Entry C} {Q : Fin n → Bool} (hc : s.committed k e Q) :
    (∀ T c, s.isLeader T c → e.term ≤ T → (s.hist T)[k]? = some e) ∧
      (∀ c, s.role c = .leader → e.term ≤ s.term c → (s.log c)[k]? = some e) := by
  have I := reachable_inv h
  exact ⟨I.lc k e Q hc, fun c hl hle => I.leaderHas hc hl hle⟩

/-- Committed entries are retained by a majority of replicas forever. -/
theorem committed_durable {s : ClusterState n C} (h : Reachable s) {k : Nat} {e : Entry C}
    {Q : Fin n → Bool} (hc : s.committed k e Q) :
    IsMajority Q ∧ ∀ v, Q v = true → (s.log v)[k]? = some e :=
  (reachable_inv h).cqh k e Q hc

/-- State Machine Safety: two commits at the same index commit the same entry. -/
theorem state_machine_safety {s : ClusterState n C} (h : Reachable s) {k : Nat}
    {e₁ e₂ : Entry C} {Q₁ Q₂ : Fin n → Bool}
    (hc₁ : s.committed k e₁ Q₁) (hc₂ : s.committed k e₂ Q₂) : e₁ = e₂ := by
  have I := reachable_inv h
  rcases Nat.le_total e₁.term e₂.term with hle | hle
  · obtain ⟨c, hcl⟩ := I.commitLeader k e₂ Q₂ hc₂
    have h1 := I.lc k e₁ Q₁ hc₁ e₂.term c hcl hle
    rw [I.lc k e₂ Q₂ hc₂ e₂.term c hcl (Nat.le_refl _)] at h1
    exact (Option.some.inj h1).symm
  · obtain ⟨c, hcl⟩ := I.commitLeader k e₁ Q₁ hc₁
    have h1 := I.lc k e₂ Q₂ hc₂ e₁.term c hcl hle
    rw [I.lc k e₁ Q₁ hc₁ e₁.term c hcl (Nat.le_refl _)] at h1
    exact Option.some.inj h1

/-- Snapshot indices never decrease along any transition from a reachable state. -/
theorem snapshot_monotonic {s s' : ClusterState n C} (_h : Reachable s) (hs : Step s s')
    (v : Fin n) : s.snap v ≤ s'.snap v := by
  cases hs <;> first | exact Nat.le_refl _ | exact le_upd_of_le (Nat.le_max_left _ _) v

/-- Snapshots only cover committed prefixes: a non-empty snapshot is bounded by a committed
entry that the replica holds, so compaction never discards uncommitted entries. -/
theorem snapshot_committed {s : ClusterState n C} (h : Reachable s) (v : Fin n)
    (hpos : 0 < s.snap v) :
    ∃ k e Q, s.committed k e Q ∧ (s.log v)[k]? = some e ∧ s.snap v ≤ k + 1 := by
  exact ((reachable_inv h).snapSafe v).resolve_left (by omega)

end Safety

/-! ## Non-vacuity: a concrete reachable commit -/

section Witness

/-- In a one-replica cluster the singleton quorum is a strict majority. -/
theorem single_majority : IsMajority (fun _ : Fin 1 => true) := by
  unfold IsMajority quorumSize
  decide

/-- A concrete trace (election, vote quorum, no-op append, Figure 8 commit) reaches a state
with a committed entry, so the safety theorems are not vacuous. -/
theorem commit_reachable : ∃ s : ClusterState 1 Nat, Reachable s ∧
    ∃ k e Q, s.committed k e Q := by
  have r1 := Reachable.step Reachable.init (Step.startElection (initState 1 Nat) 0 1 (by decide))
  have r2 := Reachable.step r1 (Step.becomeLeader _ 0 1 _ single_majority rfl rfl
    (fun v _ => by rw [Subsingleton.elim v 0]; rfl))
  have r3 := Reachable.step r2 (Step.appendEntry _ 0 0 rfl)
  have r4 := Reachable.step r3 (Step.commit _ 0 0 (Entry.mk 1 0) _ rfl rfl rfl single_majority
    (fun v _ => by rw [Subsingleton.elim v 0]; exact .intro rfl rfl))
  exact .intro _ (.intro r4 (.intro 0 (.intro (Entry.mk 1 0) (.intro _ (Or.inr (.intro rfl (.intro rfl rfl)))))))

end Witness

end RaftSafety
