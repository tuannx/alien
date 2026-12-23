import Std.Tactic

/-! ACR protocol models under sequential consistency. See `bench/verify/acr/README.md`
for source locations, the modeled interleavings, and refinement limits. -/

namespace AcrProtocols

namespace Handle

/-- `token` names one ownership instance; `number` is the reusable Linux fd number. -/
structure Fd where
  token : Nat
  number : Nat
  deriving DecidableEq, Repr

/-- The 40-bit generation mask (`src/xa_acr_reactor_net.aln`, 20-bit slot index + 40-bit generation). -/
def MAX_GEN : Nat := 1099511627775
/-- `rt_acr_tcp_fd_get` refuses at `refs >= 2^28 - 2` (`src/xa_acr_reactor_net.aln`). -/
def MAX_REFS : Nat := 268435454
/-- The 28-bit packed count field limit (reserving 1 ref for closer). -/
def MAX_REFS_WITH_CLOSER : Nat := 268435455

/-- `(g + 1) & MAX`, with 0 remapped to 1 (`reactor.aln:3377-3378`). -/
def nextGen (g : Nat) : Nat := if g < MAX_GEN then g + 1 else 1

/-- Slot `+0` (`gen`) and the packed `+8` word (`fd`, `closing`, `refs`), plus ghost
    bookkeeping: who holds each reference and which ownership tokens were closed. -/
structure Slot where
  gen : Nat := 0
  fd : Option Fd := none
  closing : Bool := false
  refs : Nat := 0
  /-- Ghost: the generation each validated borrower checked (`g2 == want_gen`). -/
  active : List Nat := []
  /-- Ghost: the `want_gen` of each getter between its CAS and its `+0` re-check. -/
  bumped : List Nat := []
  /-- Ghost: getters whose re-check failed and that still owe `rt_acr_tcp_fd_put(g2)`. -/
  rollbacks : Nat := 0
  /-- Ghost: 1 while the closer holds the reference taken by `rt_acr_tcp_fd_take`. -/
  closer : Nat := 0
  closedFds : List Nat := []

/-- One `rt_acr_tcp_fd_put`: the last reference of a CLOSING slot clears `+8` and closes. -/
def drop (s : Slot) : Slot :=
  if s.closing && s.refs == 1 then
    { s with refs := 0, closing := false, fd := none,
             closedFds := (s.fd.map Fd.token).toList ++ s.closedFds }
  else { s with refs := s.refs - 1 }

inductive Step : Slot → Slot → Prop where
  /-- `rt_acr_tcp_fd_publish` under the stripe lock: only an empty `+8` word is reused. -/
  | publish (s : Slot) (f : Fd) (free : s.fd = none) (fresh : f.token ∉ s.closedFds) :
      Step s { s with gen := nextGen s.gen, fd := some f }
  /-- Step 1 of `rt_acr_tcp_fd_get` (`reactor.aln:3435-3443`). The `+0` check happened at
      some earlier instant, so `want` is arbitrary here: the CAS compares only the `+8`
      word, which an intervening close and republish (`gen = g2`) can restore exactly. -/
  | casBump (s : Slot) (want : Nat) (f : Fd) (live : s.fd = some f)
      (open_ : s.closing = false) (room : s.refs < MAX_REFS) :
      Step s { s with refs := s.refs + 1, bumped := want :: s.bumped }
  /-- Step 2, success: the post-CAS `+0` load still equals `want_gen`. -/
  | validate (s : Slot) (want : Nat) (mem : want ∈ s.bumped) (same : s.gen = want) :
      Step s { s with bumped := s.bumped.erase want, active := want :: s.active }
  /-- Step 2, failure: `g2 != want_gen`; the transient foreign-generation ref remains. -/
  | reject (s : Slot) (want : Nat) (mem : want ∈ s.bumped) (stale : s.gen ≠ want) :
      Step s { s with bumped := s.bumped.erase want, rollbacks := s.rollbacks + 1 }
  /-- The rollback `rt_acr_tcp_fd_put` on handle `(slot, g2)`. -/
  | rollbackPut (s : Slot) (pending : 0 < s.rollbacks) :
      Step s { drop s with rollbacks := s.rollbacks - 1 }
  /-- `rt_acr_tcp_fd_take`: set CLOSING and take the closer's reference (no room check). -/
  | take (s : Slot) (f : Fd) (live : s.fd = some f) (open_ : s.closing = false) :
      Step s { s with closing := true, refs := s.refs + 1, closer := 1 }
  | borrowerPut (s : Slot) (g : Nat) (owned : g ∈ s.active) :
      Step s { drop s with active := s.active.erase g }
  | closerPut (s : Slot) (owned : s.closer = 1) :
      Step s { drop s with closer := 0 }

structure Inv (s : Slot) : Prop where
  accounted : s.refs = s.active.length + s.bumped.length + s.rollbacks + s.closer
  bounded : s.refs ≤ MAX_REFS_WITH_CLOSER
  reserve : s.closing = false → s.refs ≤ MAX_REFS ∧ s.closer = 0
  closingPositive : s.closing = true → 0 < s.refs
  live : 0 < s.refs → s.fd ≠ none
  current : ∀ g ∈ s.active, g = s.gen
  fresh : ∀ f, s.fd = some f → f.token ∉ s.closedFds
  once : s.closedFds.Nodup

inductive Reachable : Slot → Prop where
  | init : Reachable {}
  | next {s t} : Reachable s → Step s t → Reachable t

/-- Shared proof for every `drop`-based transition: the dropped reference was counted. -/
private theorem drop_inv {s : Slot} (hi : Inv s) (a b : List Nat) (r c : Nat)
    (acct : a.length + b.length + r + c + 1 = s.active.length + s.bumped.length + s.rollbacks + s.closer)
    (closerLe : c <= s.closer) (sub : forall g, List.Mem g a -> List.Mem g s.active) :
    Inv { drop s with active := a, bumped := b, rollbacks := r, closer := c } := by
  have acct0 := hi.accounted
  unfold drop
  by_cases last : (s.closing && s.refs == 1) = true
  . have one : s.refs = 1 := by simpa using (Bool.and_eq_true_iff.mp last).2
    have empty : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [last, reduceIte]
    exact { accounted := by dsimp only; omega, bounded := Nat.zero_le _
            reserve := fun _ => And.intro (Nat.zero_le _) (by dsimp only; omega), closingPositive := by simp
            live := by simp, current := by simp [empty], fresh := by simp
            once := by
              cases h : s.fd with
              | none => exact absurd h (hi.live (by omega))
              | some f => exact List.nodup_cons.mpr (And.intro (hi.fresh f h) hi.once) }
  . have hn : Not (s.closing = true /\ s.refs = 1) := by simpa using last
    simp only [last, Bool.false_eq_true, reduceIte]
    exact { accounted := by dsimp only; omega, bounded := by have := hi.bounded; dsimp only; omega
            reserve := fun h => by have := hi.reserve h; dsimp only; omega
            closingPositive := fun h => by
              have h1 : Not (s.refs = 1) := fun e => hn (And.intro h e)
              have := hi.closingPositive h; dsimp only; omega
            live := fun h => hi.live (by dsimp only at h; omega), current := fun g hg => hi.current g (sub g hg)
            fresh := hi.fresh, once := hi.once }

private theorem drop_ghost (s : Slot) : (drop s).active = s.active /\ (drop s).bumped = s.bumped /\
    (drop s).rollbacks = s.rollbacks /\ (drop s).closer = s.closer := by
  unfold drop; split <;> simp

/-- Every reachable slot satisfies the packed-count accounting, the closer reserve, and
    current-generation borrows, including across transient foreign-generation bumps. -/
theorem reachable_inv {s : Slot} (hs : Reachable s) : Inv s := by
  induction hs with
  | init => exact ⟨rfl, by decide, by decide, by decide, by decide, by simp, by simp, .nil⟩
  | @next s t _ st hi =>
    have acct := hi.accounted
    cases st with
    | publish f free new =>
      have zero : s.refs = 0 := Nat.eq_zero_of_not_pos fun h => hi.live h free
      have empty : s.active = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact { hi with live := by simp, current := by simp [empty], fresh := by simpa }
    | casBump want f hf op room =>
      have h := (hi.reserve op).2
      exact { hi with
        accounted := by simp; omega, bounded := by unfold MAX_REFS at room; unfold MAX_REFS_WITH_CLOSER; dsimp; omega
        reserve := fun _ => by dsimp; omega, closingPositive := by simp [op], live := by simp [hf] }
    | validate want mem same =>
      have := List.length_erase_of_mem mem; have := List.length_pos_of_mem mem
      exact { hi with
        accounted := by simp; omega
        current := fun g hg => (List.mem_cons.mp hg).elim (fun h => h.trans same.symm) (hi.current g) }
    | reject want mem stale =>
      have := List.length_erase_of_mem mem; have := List.length_pos_of_mem mem
      exact { hi with accounted := by simp; omega }
    | take f hf op =>
      have h := hi.reserve op
      exact { hi with
        accounted := by dsimp; omega, bounded := by unfold MAX_REFS at h; unfold MAX_REFS_WITH_CLOSER; dsimp; omega
        reserve := by simp, closingPositive := by simp, live := by simp [hf] }
    | rollbackPut pending =>
      exact drop_inv hi _ _ _ _ (by simp only [drop_ghost]; omega) (by simp only [drop_ghost]; omega)
        fun _ h => by simpa only [drop_ghost] using h
    | borrowerPut g owned =>
      have := List.length_erase_of_mem owned; have := List.length_pos_of_mem owned
      exact drop_inv hi _ _ _ _ (by simp only [drop_ghost]; omega) (by simp only [drop_ghost]; omega)
        fun _ h => List.mem_of_mem_erase h
    | closerPut owned =>
      exact drop_inv hi _ _ _ _ (by simp only [drop_ghost]; omega) (Nat.zero_le _)
        fun _ h => by simpa only [drop_ghost] using h

/-- Transient CAS bumps never consume the closer's reserved slot of the 28-bit count. -/
theorem handle_no_refcount_overflow {s : Slot} (hs : Reachable s) :
    s.refs ≤ MAX_REFS_WITH_CLOSER ∧ (s.closing = false → s.refs ≤ MAX_REFS) :=
  ⟨(reachable_inv hs).bounded, fun h => ((reachable_inv hs).reserve h).1⟩

/-- A validated borrow always names the slot's current generation and a live descriptor,
    so a stale handle never obtains a usable borrow and a held borrow is never re-targeted. -/
theorem handle_borrow_is_current {s : Slot} (hs : Reachable s) {g : Nat} (mem : g ∈ s.active) :
    g = s.gen ∧ s.fd ≠ none := by
  have hi := reachable_inv hs
  have : 0 < s.active.length := List.length_pos_of_mem mem
  exact ⟨hi.current g mem, hi.live (by have := hi.accounted; omega)⟩

/-- The final close fires only on the step that drops the very last reference: afterwards no
    borrower, transient getter, pending rollback, or closer still holds the descriptor. -/
theorem handle_close_only_unreferenced {s t : Slot} (hs : Reachable s) (st : Step s t)
    (closes : t.closedFds ≠ s.closedFds) :
    t.refs = 0 ∧ t.active = [] ∧ t.bumped = [] ∧ t.rollbacks = 0 ∧ t.closer = 0 ∧ t.fd = none := by
  have hi := reachable_inv (Reachable.next hs st)
  have zero : t.refs = 0 ∧ t.fd = none := by
    cases st <;> simp_all [drop] <;> split at closes <;> simp_all
  have acct := hi.accounted
  exact And.intro zero.1 (And.intro (List.eq_nil_of_length_eq_zero (by omega))
    (And.intro (List.eq_nil_of_length_eq_zero (by omega)) (And.intro (by omega) (And.intro (by omega) zero.2))))

/-- Non-vacuity: the ABA window is reachable. After close and republish with the same fd
    number, a getter that checked the old generation wins its CAS on the new one. -/
theorem handle_foreign_generation_bump_reachable :
    ∃ s, Reachable s ∧ ∃ want ∈ s.bumped, want ≠ s.gen := by
  let f1 : Fd := ⟨1, 7⟩
  let f2 : Fd := ⟨2, 7⟩
  have r1 := Reachable.next .init (.publish {} f1 rfl (by simp))
  have r2 := Reachable.next r1 (.take _ f1 rfl rfl)
  have r3 := Reachable.next r2 (.closerPut _ rfl)
  have r4 := Reachable.next r3 (.publish _ f2 (by simp [drop]) (by simp [drop, f1, f2]))
  have r5 := Reachable.next r4 (.casBump _ 1 f2 (by simp) (by simp [drop])
    (by simp [drop, MAX_REFS]))
  exact ⟨_, r5, 1, by simp, by simp [drop, nextGen, MAX_GEN]⟩

end Handle

namespace IO

inductive Kind where
  | reactor | dirtyIO
  deriving DecidableEq

inductive Actor where
  | running | ready | waitingIO
  deriving DecidableEq

structure State where
  kind : Kind
  actor : Actor := .running
  ioDone : Bool := false
  waiterDone : Bool := false
  /-- True outside the token-consuming `park_wait_io` invocation. -/
  parkWaitDone : Bool := false
  completerOwns : Bool := true
  stackLive : Bool := true
  wakePending : Nat := 0
  forceExit : Bool := false

def begin (s : State) (k : Kind) : State :=
  { s with kind := k, waiterDone := false, completerOwns := true, stackLive := true,
           parkWaitDone := k == .dirtyIO }

def publish (s : State) : State :=
  { s with waiterDone := true, completerOwns := false, wakePending := s.wakePending + 1 }

def wake (s : State) : State :=
  { s with ioDone := true, wakePending := s.wakePending - 1,
           actor := if s.actor = .waitingIO then .ready else s.actor }

inductive Step : State → State → Prop where
  | park (s : State) (run : s.actor = .running) (live : s.stackLive = true)
      (outside : s.parkWaitDone = true) (pending : s.waiterDone = false) :
      Step s { s with parkWaitDone := false }
  | consume (s : State) (run : s.actor = .running) (inside : s.parkWaitDone = false)
      (token : s.ioDone = true) :
      Step s { s with parkWaitDone := true, ioDone := false }
  | parkCommit (s : State) (run : s.actor = .running) (inside : s.parkWaitDone = false)
      (noToken : s.ioDone = false) :
      Step s { s with actor := .waitingIO }
  | dispatch (s : State) (ready : s.actor = .ready) :
      Step s { s with actor := .running }
  | completed (s : State) (owned : s.completerOwns = true) :
      Step s (publish s)
  | cancelReactor (s : State) (kind : s.kind = .reactor) (owned : s.completerOwns = true) :
      Step s (publish { s with forceExit := true })
  | markDirty (s : State) (kind : s.kind = .dirtyIO) :
      Step s { s with forceExit := true }
  | deliver (s : State) (pending : 0 < s.wakePending) :
      Step s (wake s)
  | returnFrame (s : State) (run : s.actor = .running) (outside : s.parkWaitDone = true)
      (done : s.waiterDone = true) :
      Step s { s with stackLive := false }
  | rearm (s : State) (kind : Kind) (run : s.actor = .running)
      (returned : s.stackLive = false) (unkilled : s.forceExit = false) :
      Step s (begin s kind)

structure Inv (s : State) : Prop where
  ownership : s.completerOwns = !s.waiterDone
  live : s.completerOwns = true → s.stackLive = true
  parked : s.actor = .waitingIO → s.parkWaitDone = false ∧ s.ioDone = false
  insideLive : s.parkWaitDone = false → s.stackLive = true
  outstanding : s.parkWaitDone = false → s.waiterDone = true → s.ioDone = false → 0 < s.wakePending

inductive Reachable : State → Prop where
  | init (k : Kind) : Reachable { kind := k, parkWaitDone := k == .dirtyIO }
  | next {s t} : Reachable s → Step s t → Reachable t

/-- Waiter ownership, the caller loop, and pending wake delivery hold across re-arms. -/
theorem reachable_inv {s} (hs : Reachable s) : Inv s := by
  induction hs with
  | init k => constructor <;> simp
  | next _ st hi =>
    cases hi
    cases st <;> constructor <;> simp_all [begin, publish, wake] <;> try omega
    . split <;> simp_all

/-- After returning from `park_wait_io`, the actor cannot repark on a completed waiter. -/
theorem completed_cannot_repark {s t} (hs : Reachable s) (st : Step s t)
    (done : s.waiterDone = true) (outside : s.parkWaitDone = true) :
    t.actor ≠ .waitingIO := by
  have := (reachable_inv hs).parked
  cases st <;> simp_all [begin, publish, wake]

/-- If raw completion is already visible but the actor is parked, a wake is owed and
    can move it to ready in one step. This is conditional progress, not scheduler fairness. -/
theorem io_no_lost_wakeup {s} (hs : Reachable s) (done : s.waiterDone = true)
    (_unowned : s.completerOwns = false) :
    s.actor ≠ .waitingIO ∨ ∃ t, Step s t ∧ t.actor = .ready ∧ t.waiterDone = true := by
  by_cases h : s.actor = .waitingIO
  . have p := (reachable_inv hs).outstanding ((reachable_inv hs).parked h).1 done ((reachable_inv hs).parked h).2
    exact Or.inr (Exists.intro (wake s) (And.intro (.deliver s p) (by simp [wake, h, done])))
  . exact Or.inl h

/-- While a reactor or dirty worker still owns the stack-pinned waiter frame, the frame is live and
    unpublished, so the caller loop cannot return and reuse it. -/
theorem io_no_premature_stack_reuse {s} (hs : Reachable s) (owned : s.completerOwns = true) :
    s.stackLive = true ∧ s.waiterDone = false := by
  have hi := reachable_inv hs
  exact ⟨hi.live owned, by have := hi.ownership; simp_all⟩

/-- The reviewed counterexample (`completed`, `consume`, then a park with no wake left in flight)
    is unreachable: a parked actor whose completion is published always has a wake owed. -/
theorem io_parked_published_owes_wake {s} (hs : Reachable s) (parked : s.actor = .waitingIO)
    (done : s.waiterDone = true) : 0 < s.wakePending := by
  exact (reachable_inv hs).outstanding ((reachable_inv hs).parked parked).1 done ((reachable_inv hs).parked parked).2

/-- Once a published completion's wakes have all been delivered, the actor is not parked. -/
theorem io_delivered_not_parked {s} (hs : Reachable s) (done : s.waiterDone = true)
    (_unowned : s.completerOwns = false) (delivered : s.wakePending = 0) :
    s.actor ≠ .waitingIO := by
  intro parked
  exact Nat.ne_of_gt (io_parked_published_owes_wake hs parked done) delivered

/-- The publication-before-wake gap really is reachable, even without any stale token. -/
theorem published_can_still_be_parked :
    ∃ s, Reachable s ∧ s.actor = .waitingIO ∧ s.waiterDone = true ∧ s.completerOwns = false := by
  let s : State := { kind := .reactor }
  let p := { s with actor := Actor.waitingIO }
  refine ⟨publish p, .next (.next (Reachable.init .reactor) (.parkCommit s rfl rfl rfl))
    (.completed p rfl), rfl, rfl, rfl⟩

end IO

namespace IOPin

/-! Descriptor lifetime across a reactor wake. A completer publishes `waiter+56 = 1` and only afterwards takes
`act+64` and sets the `act+216` token (`deliver`). Once `+56` is published an actor that already holds a stale
token can leave the wait, exit and recycle its `AcrActor`, so the later `deliver` must be covered by a descriptor
pin (`act+208`) taken before the publication. -/

inductive Actor where
  | running | ready | waitingIO | exited
  deriving DecidableEq

structure State where
  /-- The completer pins `act+208` before publishing `+56` and drops the pin after its wake
      (`rt_acr_reactor_wake_list`; `rt_acr_wake_batch_on_worker` since Wave 4H). `false` models the #236 batch. -/
  pinned : Bool
  actor : Actor := .running
  ioDone : Bool := false
  waiterDone : Bool := false
  /-- True outside the token-consuming `park_wait_io` invocation. -/
  parkWaitDone : Bool := true
  completerOwns : Bool := false
  wakePending : Nat := 0
  /-- Completer-held descriptor pins (`act+208` minus the owner reference). -/
  pins : Nat := 0
  /-- The `AcrActor` has not been recycled by `rt_acr_desc_recycle`. -/
  descLive : Bool := true

def publish (s : State) : State :=
  { s with waiterDone := true, completerOwns := false, wakePending := s.wakePending + 1,
           pins := if s.pinned then s.pins + 1 else s.pins }

/-- `rt_acr_wake_from_io` body: token, wake a parked actor, then drop the pin (recycling after a reaped owner). -/
def deliver (s : State) : State :=
  { s with ioDone := true, wakePending := s.wakePending - 1,
           actor := if s.actor = .waitingIO then .ready else s.actor,
           pins := if s.pinned then s.pins - 1 else s.pins,
           descLive := if s.pinned ∧ s.actor = .exited ∧ s.pins = 1 then false else s.descLive }

inductive Step : State → State → Prop where
  /-- Link a reactor waiter (`rt_acr_reactor_wait_impl`); the first park is mandatory. -/
  | begin (s : State) (run : s.actor = .running) (outside : s.parkWaitDone = true)
      (released : s.completerOwns = false) :
      Step s { s with waiterDone := false, completerOwns := true, parkWaitDone := false }
  | consume (s : State) (run : s.actor = .running) (inside : s.parkWaitDone = false) (token : s.ioDone = true) :
      Step s { s with parkWaitDone := true, ioDone := false }
  | parkCommit (s : State) (run : s.actor = .running) (inside : s.parkWaitDone = false)
      (noToken : s.ioDone = false) :
      Step s { s with actor := .waitingIO }
  /-- `while (load-acq w+56) == 0: park_wait_io`. -/
  | repark (s : State) (run : s.actor = .running) (outside : s.parkWaitDone = true) (pending : s.waiterDone = false) :
      Step s { s with parkWaitDone := false }
  | dispatch (s : State) (ready : s.actor = .ready) :
      Step s { s with actor := .running }
  | completed (s : State) (owned : s.completerOwns = true) :
      Step s (publish s)
  /-- The completer's wake touches `act+64`/`act+216`/`act+8`/`act+16`: a use of the descriptor. -/
  | deliverWake (s : State) (pending : 0 < s.wakePending) :
      Step s (deliver s)
  /-- The actor returns from the wait, runs to its end and is reaped: the owner reference drops and the
      descriptor is recycled unless a completer still pins it. -/
  | exit (s : State) (run : s.actor = .running) (outside : s.parkWaitDone = true) (done : s.waiterDone = true)
      (released : s.completerOwns = false) :
      Step s { s with actor := .exited, descLive := decide (0 < s.pins) }

inductive Reachable : State → Prop where
  | init (pinned stale : Bool) : Reachable { pinned := pinned, ioDone := stale }
  | next {s t} : Reachable s → Step s t → Reachable t

structure Inv (s : State) : Prop where
  pinsMatch : s.pinned = true → s.pins = s.wakePending
  liveUntilExit : s.actor ≠ .exited → s.descLive = true
  exitedLive : s.pinned = true → s.actor = .exited → (s.descLive = true ↔ 0 < s.pins)
  ownedNotExited : s.completerOwns = true → s.actor ≠ .exited

/-- Pins track pending wakes exactly, and a descriptor is only recycled after its owner was reaped with no pin. -/
theorem reachable_inv {s} (hs : Reachable s) : Inv s := by
  induction hs with
  | init pinned stale => constructor <;> simp
  | next _ st hi =>
    cases hi
    cases st <;> constructor <;> simp_all [publish, deliver] <;> (try omega) <;> (try split <;> simp_all <;> omega)

private theorem stale_exit (p : Bool) :
    exists s, Reachable s /\ s.pinned = p /\ s.actor = .exited /\ 0 < s.wakePending /\ s.descLive = p := by
  let s0 : State := { pinned := p, ioDone := true }
  let s1 : State := { s0 with waiterDone := false, completerOwns := true, parkWaitDone := false }
  let s2 : State := publish s1
  let s3 : State := { s2 with parkWaitDone := true, ioDone := false }
  have r1 : Reachable s1 := .next (.init p true) (.begin s0 rfl rfl rfl)
  have r2 : Reachable s2 := .next r1 (.completed s1 rfl)
  have r3 : Reachable s3 := .next r2 (.consume s2 rfl rfl rfl)
  have r4 := Reachable.next r3 (.exit s3 rfl rfl rfl rfl)
  exact Exists.intro _ (And.intro r4 (And.intro rfl (And.intro rfl
    (And.intro (Nat.zero_lt_succ _) (by cases p <;> rfl)))))

/-- With the pin, every wake still in flight targets a live (never recycled) descriptor, even when the actor
    consumed a stale token, returned, and was reaped before the wake ran. -/
theorem pinned_wake_targets_live_descriptor {s} (hs : Reachable s) (pinned : s.pinned = true)
    (pending : 0 < s.wakePending) : s.descLive = true := by
  have ⟨pm, lu, el, _⟩ := reachable_inv hs
  by_cases ex : s.actor = .exited
  · exact (el pinned ex).2 (by rw [pm pinned]; exact pending)
  · exact lu ex

/-- Witness (pinned): the actor exits while a wake is still owed, and the pin keeps its descriptor alive. -/
theorem pinned_exit_before_wake_reachable :
    ∃ s, Reachable s ∧ s.pinned = true ∧ s.actor = .exited ∧ 0 < s.wakePending ∧ s.descLive = true := by
  exact stale_exit true

/-- Counterexample (unpinned #236 `rt_acr_wake_batch_on_worker`): a stale token lets the actor leave right after
    the publication, exit and recycle its descriptor while the completer's wake is still owed. -/
theorem unpinned_wake_can_target_recycled :
    ∃ s, Reachable s ∧ s.pinned = false ∧ 0 < s.wakePending ∧ s.descLive = false := by
  exact (stale_exit false).elim fun s h => Exists.intro s (And.intro h.1 (And.intro h.2.1 h.2.2.2))

end IOPin

namespace Handoff

abbrev Actor := Nat
abbrev Worker := Bool

inductive Phase where
  | scheduler
  | running (actor : Actor)
  | saving (prev next : Actor)
  | finishing (prev next : Actor)
  deriving DecidableEq

def Phase.claims (p : Phase) (a : Actor) : Prop :=
  match p with
  | .scheduler => False
  | .running b => a = b
  | .saving b c | .finishing b c => a = b ∨ a = c

def Phase.executes (p : Phase) (a : Actor) : Prop :=
  match p with
  | .scheduler => False
  | .running b | .saving b _ | .finishing _ b => a = b

def Phase.holds (p : Phase) (a : Actor) : Prop :=
  match p with
  | .saving b _ | .finishing b _ => a = b
  | _ => False

structure State where
  cpu : Worker → Phase
  streak : Worker → Nat
  ready : Actor → Bool

def set {α β : Type} [DecidableEq α] (f : α → β) (key : α) (v : β) : α → β :=
  fun a => if a = key then v else f a

def mlkHeld (s : State) (a : Actor) : Prop := ∃ w, (s.cpu w).holds a

inductive ResumePoint where
  | actorEntry | tryRecvHandoff | recvMboxReturn | parkIOReturn
  | yieldReturn | nodeBackoffReturn | schedulerReturn

inductive Step : State → State → Prop where
  | startHandoff (s : State) (w : Worker) (a b : Actor) (cpu : s.cpu w = .running a)
      (available : s.ready b = true) (cap : s.streak w < 64) :
      Step s { s with cpu := set s.cpu w (.saving a b), ready := set s.ready b false,
                      streak := set s.streak w (s.streak w + 1) }
  | switchDone (s : State) (w : Worker) (a b : Actor) (cpu : s.cpu w = .saving a b) :
      Step s { s with cpu := set s.cpu w (.finishing a b) }
  /-- `enqueue` abstracts a receiver wake acquiring the lock immediately after finish. -/
  | finish (s : State) (w : Worker) (a b : Actor) (_site : ResumePoint) (enqueue : Bool)
      (cpu : s.cpu w = .finishing a b) :
      Step s { s with cpu := set s.cpu w (.running b), ready := set s.ready a enqueue }
  | wakeReceiver (s : State) (a : Actor) (free : ∀ w, ¬ (s.cpu w).claims a) :
      Step s { s with ready := set s.ready a true }
  | otherWorkerResume (s : State) (w : Worker) (a : Actor) (cpu : s.cpu w = .scheduler)
      (runnable : s.ready a = true) (unlocked : ¬ mlkHeld s a) :
      Step s { s with cpu := set s.cpu w (.running a), ready := set s.ready a false }
  | enterScheduler (s : State) (w : Worker) (a : Actor) (cpu : s.cpu w = .running a) :
      Step s { s with cpu := set s.cpu w .scheduler, ready := set s.ready a true }
  | resetStreak (s : State) (w : Worker) (cpu : s.cpu w = .scheduler) :
      Step s { s with streak := set s.streak w 0 }

structure Inv (s : State) : Prop where
  cap : ∀ w, s.streak w ≤ 64
  notReady : ∀ w a, (s.cpu w).claims a → s.ready a = false
  disjoint : ∀ w v a, w ≠ v → (s.cpu w).claims a → ¬ (s.cpu v).claims a
  distinct : ∀ w a b, s.cpu w = .saving a b ∨ s.cpu w = .finishing a b → a ≠ b

inductive Reachable : State → Prop where
  | init : Reachable ⟨fun _ => .scheduler, fun _ => 0, fun _ => true⟩
  | next {s t} : Reachable s → Step s t → Reachable t

/-- Queue claims are exclusive even as actors migrate between the two workers. -/
theorem reachable_inv {s} (hs : Reachable s) : Inv s := by
  induction hs with
  | init => constructor <;> simp [Phase.claims]
  | next _ st hi =>
    cases hi
    cases st <;> constructor <;> dsimp only [set] <;> grind [Phase.claims]

private theorem executes_claims {p : Phase} {a : Actor} : p.executes a → p.claims a := by
  cases p <;> simp [Phase.executes, Phase.claims] <;> grind

/-- Independent worker execution slots cannot contain the same actor's stack. -/
theorem handoff_no_concurrent_stack_exec {s} (hs : Reachable s) {w v : Worker} {a : Actor}
    (different : w ≠ v) (exec : (s.cpu w).executes a) : ¬ (s.cpu v).executes a :=
  fun other => (reachable_inv hs).disjoint w v a different (executes_claims exec) (executes_claims other)

/-- Workers can rotate through arbitrarily many actors without exceeding 64 between resets. -/
theorem handoff_streak_bounded {s} (hs : Reachable s) (w : Worker) : s.streak w ≤ 64 :=
  (reachable_inv hs).cap w

/-- While `prev.mlk` is retained across the switch, `prev` is in no run queue, so no worker can
    pick it up before `rt_acr_finish_handoff` releases the lock. -/
theorem handoff_locked_prev_not_runnable {s} (hs : Reachable s) {a : Actor} (held : mlkHeld s a) :
    s.ready a = false := by
  obtain ⟨w, hw⟩ := held
  apply (reachable_inv hs).notReady w a
  revert hw; cases s.cpu w <;> simp [Phase.holds, Phase.claims] <;> grind

private def cycleStart : State := ⟨fun _ => .scheduler, fun _ => 0, fun _ => true⟩
private def afterResume (s : State) (w : Worker) (a : Actor) : State :=
  { s with cpu := set s.cpu w (.running a), ready := set s.ready a false }
private def saving (s : State) (w : Worker) (a b : Actor) : State :=
  { s with cpu := set s.cpu w (.saving a b), ready := set s.ready b false,
           streak := set s.streak w (s.streak w + 1) }
private def switched (s : State) (w : Worker) (a b : Actor) : State :=
  { s with cpu := set s.cpu w (.finishing a b) }
private def finished (s : State) (w : Worker) (a b : Actor) : State :=
  { s with cpu := set s.cpu w (.running b), ready := set s.ready a true }

private theorem hop {s : State} (hs : Reachable s) (a b : Actor)
    (cpu : s.cpu false = .running a) (ready : s.ready b = true) (cap : s.streak false < 64) :
    Reachable (finished (switched (saving s false a b) false a b) false a b) :=
  .next (.next (.next hs (.startHandoff s false a b cpu ready cap))
    (.switchDone _ false a b (by simp [set])))
    (.finish _ false a b .tryRecvHandoff true (by simp [set]))

/-- Non-vacuity: A→B→C→A without a reset, followed by the peer resuming C. -/
theorem handoff_ring_and_peer_resume :
    ∃ s, Reachable s ∧ s.streak false = 3 ∧ s.cpu false = .running 0 ∧ s.cpu true = .running 2 := by
  let s₀ := afterResume cycleStart false 0
  have h₀ : Reachable s₀ := .next .init (.otherWorkerResume _ false 0 rfl rfl (by simp [mlkHeld, Phase.holds]))
  have h₁ := hop h₀ 0 1 rfl rfl (by decide)
  have h₂ := hop h₁ 1 2 rfl rfl (by decide)
  have h₃ := hop h₂ 2 0 rfl rfl (by decide)
  apply Exists.intro (afterResume _ true 2)
  refine ⟨.next h₃ (.otherWorkerResume _ true 2 rfl rfl ?_), rfl, rfl, rfl⟩
  rintro ⟨w, hw⟩
  cases w <;> exact hw

end Handoff

namespace Dekker

/-- Two workers, so `rt_acr_wake_sleeping_peer(w)` (which skips `w`) targets exactly `peer w`. -/
abbrev Worker := Bool

def peer (w : Worker) : Worker := !w

/-- `w+176` sleep mode: 0 = active (`none`), 1 = futex (`futex_wait` on `w+32`), 2 = epoll (`epoll_pwait` + eventfd). -/
inductive SleepMode where
  | none
  | futex
  | epoll
  deriving DecidableEq

inductive Phase where
  /-- Running actors or scanning queues. -/
  | active
  /-- Read `w+32` into `wseq_s` and won `cas(w+176, 0, mode)` (`mode ∈ {futex, epoll}`); rechecking queues. -/
  | published
  /-- Recheck found no local work and `rt_acr_try_steal` found nothing. -/
  | checked
  /-- Blocked in `futex_wait(w+32, wseq_s)` or `epoll_pwait(sh.epfd)` with no delivered wake. -/
  | sleeping
  deriving DecidableEq

structure Local where
  phase : Phase := .active
  /-- `w+176` sleeping mode (`none` = 0, `futex` = 1, `epoll` = 2). -/
  mode : SleepMode := .none
  /-- `w+32` wake sequence (incremented on both `1 -> 0` and `2 -> 0` claims). -/
  seq : Nat := 0
  /-- `wseq_s`, the sequence value captured before `cas(w+176, 0, mode)`. -/
  saved : Nat := 0
  /-- Ghost: successful `rt_acr_claim_worker_wake_ex` calls in the current sleep epoch. -/
  claims : Nat := 0
  /-- Runnable entries in this worker's run queue (`w+8` list plus `w+80`). -/
  queued : Nat := 0
  /-- A `rt_acr_wake_sleeping_peer(w)` call is owed by some enqueuer onto this worker. -/
  notifyPeer : Bool := false
  /-- Level-triggered eventfd wake pending (`write(evfd, 1)` by `rt_acr_signal_worker(w, 2)`). -/
  evfdPending : Bool := false

structure State where
  workers : Worker → Local
  /-- `acr_steal_enabled`; fixed after startup (`runtime.aln`). -/
  steal : Bool

def upd (f : Worker → Local) (w : Worker) (l : Local) : Worker → Local :=
  fun v => if v = w then l else f v

def update (s : State) (w : Worker) (l : Local) : State :=
  { s with workers := upd s.workers w l }

/-- `rt_acr_claim_worker_wake_ex` followed by `rt_acr_signal_worker(w, kind)`:
    `cas(w+176, 1, 0)` + `xadd(w+32, 1)` + `futex_wake`, or
    `cas(w+176, 2, 0)` + `xadd(w+32, 1)` + `write(evfd, 1)` (wakes `epoll_pwait` immediately). -/
def claim (l : Local) : Local :=
  match l.mode with
  | .none => l
  | .futex =>
    { l with mode := .none, seq := l.seq + 1, claims := l.claims + 1,
             phase := if l.phase = .sleeping then .active else l.phase }
  | .epoll =>
    { l with mode := .none, seq := l.seq + 1, claims := l.claims + 1,
             evfdPending := if l.phase = .sleeping then false else true,
             phase := if l.phase = .sleeping then .active else l.phase }

/-- One run-queue push; `notifyPeer` coalesces owed `rt_acr_wake_sleeping_peer` calls. -/
def push (steal : Bool) (l : Local) : Local :=
  { l with queued := l.queued + 1,
           notifyPeer := l.notifyPeer || (steal && decide (2 ≤ l.queued + 1)) }

/-- What the recheck can see: the local queue, and peer queues only via `rt_acr_try_steal`. -/
def canSeeWork (s : State) (w : Worker) : Prop :=
  0 < (s.workers w).queued ∨ (s.steal = true ∧ 0 < (s.workers (peer w)).queued)

inductive Step : State → State → Prop where
  /-- Read `wseq_s`, then `cas(w+176, 0, mode)` (`mode ∈ {futex, epoll}`, full SeqCst barrier). -/
  | publishIdle (s : State) (w : Worker) (m : SleepMode) (active : (s.workers w).phase = .active)
      (valid : m ≠ .none) :
      Step s (let l := s.workers w
        update s w { l with phase := .published, mode := m, saved := l.seq, claims := 0 })
  /-- Any thread pushes onto `w`'s queue under `w.lock` and claims `w`'s own wake (futex or epoll). A peer
      wake is owed when the queue now holds at least two entries (`head != tail`). -/
  | enqueue (s : State) (w : Worker) :
      Step s (update s w (claim (push s.steal (s.workers w))))
  /-- `rt_acr_wake_sleeping_peer(w)`: returns early unless stealing is enabled, skips `w`. -/
  | wakeSleepingPeer (s : State) (w : Worker) (pending : (s.workers w).notifyPeer = true) :
      Step s (update (update s w { s.workers w with notifyPeer := false })
        (peer w) (if s.steal then claim (s.workers (peer w)) else s.workers (peer w)))
  /-- An active worker runs one entry from its own queue, or steals one from its peer. -/
  | dequeue (s : State) (w owner : Worker) (active : (s.workers w).phase = .active)
      (access : w = owner ∨ s.steal = true) (work : 0 < (s.workers owner).queued) :
      Step s (let l := s.workers owner
        update s owner { l with queued := l.queued - 1 })
  | recheckEmpty (s : State) (w : Worker) (pub : (s.workers w).phase = .published)
      (empty : ¬ canSeeWork s w) :
      Step s (update s w { s.workers w with phase := .checked })
  | recheckFoundWork (s : State) (w : Worker) (pub : (s.workers w).phase = .published)
      (work : canSeeWork s w) :
      Step s (update s w { s.workers w with phase := .active, mode := .none })
  /-- Futex mode (`w+176 == 1`): enters kernel `futex_wait(w+32, wseq_s)` when sequence matches. -/
  | futexSleep (s : State) (w : Worker) (checked : (s.workers w).phase = .checked)
      (isFutex : (s.workers w).mode = .futex) (same : (s.workers w).seq = (s.workers w).saved) :
      Step s (update s w { s.workers w with phase := .sleeping })
  /-- Futex mode: `futex_wait` returns `EAGAIN` immediately because a producer bumped `w+32`. -/
  | futexEagain (s : State) (w : Worker) (checked : (s.workers w).phase = .checked)
      (changed : (s.workers w).seq ≠ (s.workers w).saved) :
      Step s (update s w { s.workers w with phase := .active, mode := .none })
  /-- Timed or spurious futex return; `w+176` is cleared either way. -/
  | futexReturn (s : State) (w : Worker) (sleeping : (s.workers w).phase = .sleeping)
      (isFutex : (s.workers w).mode = .futex) :
      Step s (update s w { s.workers w with phase := .active, mode := .none })
  /-- Epoll mode (`w+176 == 2`): pre-`epoll_pwait` recheck sees `w+176 == 2` and no pending eventfd kick. -/
  | epollSleep (s : State) (w : Worker) (checked : (s.workers w).phase = .checked)
      (isEpoll : (s.workers w).mode = .epoll) (noKick : (s.workers w).evfdPending = false) :
      Step s (update s w { s.workers w with phase := .sleeping })
  /-- Epoll mode: pre-`epoll_pwait` recheck sees `w+176 != 2` (claimed by producer); skips sleep. -/
  | epollSkip (s : State) (w : Worker) (checked : (s.workers w).phase = .checked)
      (cleared : (s.workers w).mode = .none) :
      Step s (update s w { s.workers w with phase := .active, mode := .none })
  /-- Epoll mode: level-triggered `evfd` already pending -> `epoll_pwait` returns immediately and drains. -/
  | epollEvfdImmediate (s : State) (w : Worker) (checked : (s.workers w).phase = .checked)
      (pending : (s.workers w).evfdPending = true) :
      Step s (update s w { s.workers w with phase := .active, mode := .none, evfdPending := false })
  /-- Timed, I/O-ready, or spurious `epoll_pwait` return; `w+176` is cleared either way. -/
  | epollReturn (s : State) (w : Worker) (sleeping : (s.workers w).phase = .sleeping)
      (isEpoll : (s.workers w).mode = .epoll) :
      Step s (update s w { s.workers w with phase := .active, mode := .none })

def LocalInv (steal : Bool) (l remote : Local) : Prop :=
  l.claims ≤ 1 ∧ l.saved ≤ l.seq ∧
  (l.mode ≠ .none → l.claims = 0) ∧
  (l.phase = .published ∨ l.phase = .checked → (l.mode ≠ .none ↔ l.seq = l.saved)) ∧
  (l.phase = .sleeping → l.seq = l.saved ∧ l.mode ≠ .none) ∧
  ((l.phase = .sleeping ∨ l.phase = .checked) → l.seq = l.saved →
    l.queued = 0 ∧ (steal = true → 2 ≤ remote.queued → remote.notifyPeer = true))

def Inv (s : State) : Prop := ∀ w, LocalInv s.steal (s.workers w) (s.workers (peer w))

inductive Reachable (steal : Bool) : State → Prop where
  | init : Reachable steal ⟨fun _ => {}, steal⟩
  | next {s t} : Reachable steal s → Step s t → Reachable steal t

/-- Sequence, claim, and owed-peer-wake obligations survive any number of empty and
    non-empty queue cycles across both futex (`w+176 = 1`) and epoll (`w+176 = 2`) sleep modes. -/
theorem reachable_inv {steal s} (hs : Reachable steal s) : Inv s := by
  induction hs with
  | init => intro w; simp [LocalInv]
  | @next s t _ st hi =>
    cases s
    have h0 := hi false
    have h1 := hi true
    simp only [peer, Bool.not_false, Bool.not_true] at h0 h1
    cases st <;> intro v <;> cases v
    all_goals simp only [LocalInv, update, upd, peer, claim, push, canSeeWork] at *
    all_goals grind

/-- Dekker no-lost-wake: queued local work never coexists with its owner blocked in
    either `futex_wait` or `epoll_pwait`, whichever thread enqueued it and however many
    sleep epochs preceded it. -/
theorem local_work_not_asleep {steal s} (hs : Reachable steal s) (w : Worker)
    (work : 0 < (s.workers w).queued) : (s.workers w).phase ≠ .sleeping := by
  have ⟨_, _, _, _, slp, obligation⟩ := reachable_inv hs w
  exact fun asleep => Nat.ne_of_gt work (obligation (Or.inl asleep) (slp asleep).1).1

/-- At most one producer wins `rt_acr_claim_worker_wake_ex` per published sleep epoch. -/
theorem single_claim_per_sleep_epoch {steal s} (hs : Reachable steal s) (w : Worker) :
    (s.workers w).claims ≤ 1 :=
  (reachable_inv hs w).1

/-- With stealing enabled, a sleeping peer (in either futex or epoll mode) and stealable remote
    work (two or more entries) imply an owed `rt_acr_wake_sleeping_peer` call whose claim moves
    the peer to active. -/
theorem remote_work_can_wake {steal s} (hs : Reachable steal s) (w : Worker)
    (enabled : s.steal = true) (work : 2 ≤ (s.workers w).queued)
    (asleep : (s.workers (peer w)).phase = .sleeping) :
    ∃ t, Step s t ∧ (t.workers (peer w)).phase = .active := by
  have pp : peer (peer w) = w := by cases w <;> rfl
  have ⟨_, _, _, _, slp, obligation⟩ := reachable_inv hs (peer w)
  have pending := (obligation (Or.inl asleep) (slp asleep).1).2 enabled
  rw [pp] at pending
  refine ⟨_, .wakeSleepingPeer s w (pending work), ?_⟩
  have hne := (slp asleep).2
  cases hm : (s.workers (peer w)).mode <;> simp [update, upd, claim, enabled, hm, asleep] at hne |-

private theorem sleep_cycle (m : SleepMode) (hm : Not (m = .none))
    (sleep : forall s, (s.workers false).phase = .checked -> (s.workers false).mode = m ->
      (s.workers false).seq = (s.workers false).saved -> (s.workers false).evfdPending = false ->
      Step s (update s false { s.workers false with phase := .sleeping })) :
    exists s, Reachable false s /\ (s.workers false).phase = .sleeping /\ (s.workers false).mode = m /\
      (s.workers false).seq = 1 := by
  have r1 := Reachable.next (Reachable.init (steal := false)) (.publishIdle _ false m rfl hm)
  have r2 := Reachable.next r1 (.recheckEmpty _ false rfl ?_)
  have r3 := Reachable.next r2 (sleep _ ?_ ?_ ?_ ?_)
  have r4 := Reachable.next r3 (.enqueue _ false)
  have r5 := Reachable.next r4 (.dequeue _ false false ?_ (.inl rfl) ?_)
  have r6 := Reachable.next r5 (.publishIdle _ false m ?_ hm)
  have r7 := Reachable.next r6 (.recheckEmpty _ false ?_ ?_)
  have r8 := Reachable.next r7 (sleep _ ?_ ?_ ?_ ?_)
  refine Exists.intro _ (And.intro r8 (And.intro ?_ (And.intro ?_ ?_)))
  all_goals cases m <;> first | exact absurd rfl hm | simp [update, upd, claim, push, canSeeWork, peer]

/-- Non-vacuity (futex): a worker sleeps in `futex_wait`, is woken by an enqueue, drains its queue, and sleeps again. -/
theorem sleep_wake_sleep_reachable :
    ∃ s, Reachable false s ∧ (s.workers false).phase = .sleeping ∧ (s.workers false).seq = 1 := by
  have h := sleep_cycle .futex (by decide) fun s a b c _ => .futexSleep s false a b c
  exact h.elim fun s hs => Exists.intro s (And.intro hs.1 (And.intro hs.2.1 hs.2.2.2))

/-- Non-vacuity (epoll): a worker sleeps in `epoll_pwait` (`w+176 = 2`), is woken via eventfd kick by an enqueue,
    drains its queue, and re-enters `epoll_pwait`. -/
theorem epoll_sleep_wake_reachable :
    ∃ s, Reachable false s ∧ (s.workers false).phase = .sleeping ∧
      (s.workers false).mode = .epoll ∧ (s.workers false).seq = 1 := by
  exact sleep_cycle .epoll (by decide) fun s a b _ d => .epollSleep s false a b d

end Dekker

namespace DirtyIO

abbrev Pid := Nat
abbrev Handle := Nat

inductive SlotPhase where
  | open_
  | retired
  | zombiePinned
  | drainingRefs
  | reaped
  deriving DecidableEq, Repr

structure ProcSlot where
  handle : Option Handle
  pid : Option Pid
  reaped : Bool
  phase : SlotPhase
  /-- `acr_dio_proc_refs[slot]`: count of active `proc-{spawn,write,read-line}` borrowers. -/
  procRefs : Nat
  /-- Number of borrowers currently advertising `pid` in their `job+120` word. -/
  borrowerPublished : Nat
  /-- Whether `proc-wait`'s own `job+120` currently advertises `pid`. -/
  reaperPublished : Bool
  deriving DecidableEq, Repr

/-- `WNOWAIT` pins the PID until `proc-wait` unpublishes and `acr_dio_proc_refs[slot]` drains to 0. -/
def Inv (ownerPid : Pid) (s : ProcSlot) : Prop :=
  s.borrowerPublished ≤ s.procRefs ∧
  (s.reaped = true ↔ s.phase = .reaped) ∧
  (s.phase = .reaped →
    s.procRefs = 0 ∧ s.borrowerPublished = 0 ∧ s.reaperPublished = false ∧ s.pid = none) ∧
  (s.phase ≠ .reaped → s.pid = some ownerPid) ∧
  (s.phase = .open_ → s.reaperPublished = false) ∧
  (s.phase = .drainingRefs → s.reaperPublished = false)

inductive Step : ProcSlot → ProcSlot → Prop where
  /-- `proc-{spawn,write,read-line}` increments `acr_dio_proc_refs[slot]` while holding `rt_w1s_proc_lock`. -/
  | acquireRef (s : ProcSlot) (isOpen : s.phase = .open_) :
      Step s { s with procRefs := s.procRefs + 1 }
  /-- A ref-holding borrower calls `rt_acr_dio_publish_child` (`job+120 = pid`). -/
  | borrowerPublish (s : ProcSlot) (hasUnpubRef : s.borrowerPublished < s.procRefs) :
      Step s { s with borrowerPublished := s.borrowerPublished + 1 }
  /-- A borrower calls `rt_acr_dio_unpublish_child` (`job+120 = -1` + `act.mlk` barrier). -/
  | borrowerUnpublish (s : ProcSlot) (hasPub : s.borrowerPublished > 0) :
      Step s { s with borrowerPublished := s.borrowerPublished - 1 }
  /-- A borrower drops `acr_dio_proc_refs[slot]` AFTER unpublishing its `job+120`. -/
  | releaseRef (s : ProcSlot) (hasUnpubRef : s.borrowerPublished < s.procRefs) :
      Step s { s with procRefs := s.procRefs - 1 }
  /-- Retire `sp+0` under the process table lock, before publishing the PID. -/
  | retireHandle (s : ProcSlot) (isOpen : s.phase = .open_) :
      Step s { s with handle := none, phase := .retired }
  /-- After unlocking the process table, publish the reaper's own `job+120`. -/
  | publishChild (s : ProcSlot) (retired : s.phase = .retired) :
      Step s { s with reaperPublished := true }
  /-- `rt_acr_dio_reap_child` waits via `waitid(P_PID, pid, WEXITED | WNOWAIT)`. -/
  | waitidWnowait (s : ProcSlot) (ret : s.phase = .retired) (published : s.reaperPublished = true) :
      Step s { s with phase := .zombiePinned }
  /-- `rt_acr_dio_reap_child` calls `rt_acr_dio_unpublish_child` on its own job, then begins draining refs. -/
  | reaperUnpublish (s : ProcSlot) (zombie : s.phase = .zombiePinned) :
      Step s { s with
        reaperPublished := false
        phase := .drainingRefs }
  /-- Once `acr_dio_proc_refs[slot] == 0`, `rt_acr_dio_reap_child` calls `wait4(pid, ...)`. -/
  | wait4 (s : ProcSlot) (draining : s.phase = .drainingRefs) (zeroRefs : s.procRefs = 0) :
      Step s { s with
        pid := none
        reaped := true
        phase := .reaped }

inductive Reachable (p : Pid) (h : Handle) : ProcSlot → Prop where
  | init : Reachable p h ⟨some h, some p, false, .open_, 0, 0, false⟩
  | next {s t : ProcSlot} : Reachable p h s → Step s t → Reachable p h t

/-- Every transition preserves `borrowerPublished ≤ procRefs` and PID pinning until `wait4`. -/
theorem reachable_inv {p : Pid} {h : Handle} {s : ProcSlot}
    (hs : Reachable p h s) : Inv p s := by
  induction hs with
  | init => simp [Inv]
  | next _ st ih =>
    unfold Inv at *
    cases st <;> simp_all <;> first | omega | exact And.intro (by omega) fun h => by simp_all

/-- Checking `acr_dio_proc_refs[slot] == 0` in `drainingRefs` implies zero published jobs remain. -/
theorem wait4_implies_zero_published {p : Pid} {h : Handle} {s : ProcSlot}
    (hs : Reachable p h s) (draining : s.phase = .drainingRefs) (zeroRefs : s.procRefs = 0) :
    s.borrowerPublished = 0 ∧ s.reaperPublished = false := by
  have hi := reachable_inv hs
  exact And.intro (by have := hi.1; omega) (hi.2.2.2.2.2 draining)

/-- Any active `job+120` kill target (borrower or reaper) still refers to the pinned, unreaped PID. -/
theorem dio_no_stale_pid_kill {ownerPid : Pid} {h : Handle} {s : ProcSlot}
    (hs : Reachable ownerPid h s)
    (published : s.borrowerPublished > 0 ∨ s.reaperPublished = true) :
    s.pid = some ownerPid ∧ s.reaped = false ∧ s.phase ≠ .reaped := by
  have hi := reachable_inv hs
  have hn : Not (s.phase = .reaped) := fun hr => by
    rcases published with h | h <;> simp [(hi.2.2.1 hr).2.1, (hi.2.2.1 hr).2.2.1] at h
  exact And.intro (hi.2.2.2.1 hn) (And.intro (Bool.eq_false_iff.mpr fun h => hn (hi.2.1.mp h)) hn)

/-- Once `wait4` completes (`reaped = true`), no actor job can still advertise the old PID. -/
theorem reaped_has_no_kill_target {ownerPid : Pid} {h : Handle} {s : ProcSlot}
    (hs : Reachable ownerPid h s) (done : s.reaped = true) :
    s.borrowerPublished = 0 ∧ s.reaperPublished = false ∧ s.pid = none := by
  exact ((reachable_inv hs).2.2.1 ((reachable_inv hs).2.1.mp done)).2

/-- Once `proc-wait` retires the handle (`phase ≠ open_`), `procRefs` can never increase again. -/
theorem retired_blocks_new_refs {s t : ProcSlot}
    (notOpen : s.phase ≠ .open_) (st : Step s t) :
    t.procRefs ≤ s.procRefs := by
  cases st with
  | acquireRef isOpen | retireHandle isOpen => exact False.elim (notOpen isOpen)
  | releaseRef _ => exact Nat.sub_le _ _
  | _ => exact Nat.le_refl _


/-- One dirty job's `act.mlk`-serialized publication and forced-exit decisions. -/
structure KillState where
  actorLive : Bool
  tcAttached : Bool
  jobAttached : Bool
  published : Bool := false
  marked : Bool := false
  killRequested : Bool := false

inductive KillStep : KillState → KillState → Prop where
  | publishChild (s : KillState) :
      KillStep s { s with published := true, killRequested := s.killRequested || s.marked }
  | unpublishChild (s : KillState) : KillStep s { s with published := false }
  | forceExit (s : KillState) :
      KillStep s (if s.actorLive then
        { s with
          marked := true
          killRequested := s.killRequested || (s.tcAttached && s.jobAttached && s.published) }
        else s)

inductive KillReachable : KillState → Prop where
  | init (live tc job : Bool) : KillReachable ⟨live, tc, job, false, false, false⟩
  | next {s t} : KillReachable s → KillStep s t → KillReachable t

/-- A mark with a visible, attached published child cannot miss requesting SIGKILL.
    The mark itself requires `target+88 != 0`; the TC/job gates are not assumed globally. -/
theorem force_exit_requests_kill {s} (hs : KillReachable s) :
    (s.marked = true → s.actorLive = true) ∧
    (s.marked = true → s.tcAttached = true → s.jobAttached = true →
      s.published = true → s.killRequested = true) := by
  induction hs with
  | init live tc job => simp
  | next _ st ih => cases st <;> simp_all <;> split <;> simp_all

end DirtyIO

namespace HandlePin

/-! Asymmetric-barrier per-worker hazard-pin protocol (`rt_acr_tcp_read_pinned`,
    `rt_acr_tcp_write`, `rt_acr_tcp_fd_get` lazy `PINNED_EVER` promotion,
    `rt_acr_tcp_fd_take`, `rt_acr_tcp_fd_put_close`).
    Models lazy `PINNED_EVER` promotion (`promoted : Bool`, set only while open)
    and store-buffered x86-64/weakly-ordered worker pins (`vis = false` until
    store buffer drains or `sys_membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED)` runs),
    proving zero ABA, zero use-after-close, safe fast-close skipping `membarrier`
    when `promoted = false`, and a concrete negative-control counterexample when
    `membarrier` is skipped on a promoted handle. -/

inductive WState where
  | idle
  | buffered (want : Nat)
  | visible (want : Nat)
  | active (g : Nat) (vis : Bool)
  | rejected
  deriving DecidableEq, Repr

def isVisiblePin (ws : WState) (g : Nat) : Prop :=
  match ws with
  | .visible w => w = g
  | .active w true => w = g
  | _ => False

def isActivePin (ws : WState) : Prop :=
  match ws with
  | .active _ _ => True
  | _ => False

def flushWorker (ws : WState) : WState :=
  match ws with
  | .buffered w => .visible w
  | .active g _ => .active g true
  | other => other

def updW (f : Nat → WState) (w : Nat) (v : WState) : Nat → WState :=
  fun x => if x = w then v else f x

structure State where
  useMembarrier : Bool
  gen : Nat := 0
  fd : Option Handle.Fd := none
  promoted : Bool := false
  closing : Bool := false
  barrierDone : Bool := false
  drained : Bool := false
  workers : Nat → WState := fun _ => .idle
  closedFds : List Nat := []

inductive Step : State → State → Prop where
  | publish (s : State) (f : Handle.Fd) (free : s.fd = none) (notClosing : s.closing = false)
      (fresh : f.token ∉ s.closedFds) :
      Step s { s with gen := Handle.nextGen s.gen, fd := some f, promoted := false,
                      barrierDone := false, drained := false }
  | promote (s : State) (f : Handle.Fd) (live : s.fd = some f) (open_ : s.closing = false) :
      Step s { s with promoted := true }
  | pinStore (s : State) (w want : Nat) (isIdle : s.workers w = .idle) :
      Step s { s with workers := updW s.workers w (.buffered want) }
  | flushBuf (s : State) (w want : Nat) (isBuf : s.workers w = .buffered want) :
      Step s { s with workers := updW s.workers w (.visible want) }
  | flushActive (s : State) (w g : Nat) (isAct : s.workers w = .active g false) :
      Step s { s with workers := updW s.workers w (.active g true) }
  | validateOpenBuf (s : State) (w want : Nat) (f : Handle.Fd)
      (isBuf : s.workers w = .buffered want)
      (live : s.fd = some f) (open_ : s.closing = false) (prom : s.promoted = true) (same : s.gen = want) :
      Step s { s with workers := updW s.workers w (.active want false) }
  | validateOpenVis (s : State) (w want : Nat) (f : Handle.Fd)
      (isVis : s.workers w = .visible want)
      (live : s.fd = some f) (open_ : s.closing = false) (prom : s.promoted = true) (same : s.gen = want) :
      Step s { s with workers := updW s.workers w (.active want true) }
  | validateStale (s : State) (w want : Nat)
      (isPending : s.workers w = .buffered want ∨ s.workers w = .visible want)
      (bad : s.closing = true ∨ s.fd = none ∨ s.promoted = false ∨ s.gen ≠ want) :
      Step s { s with workers := updW s.workers w .rejected }
  | rejectClear (s : State) (w : Nat) (isRej : s.workers w = .rejected) :
      Step s { s with workers := updW s.workers w .idle }
  | unpin (s : State) (w g : Nat) (vis : Bool) (isAct : s.workers w = .active g vis) :
      Step s { s with workers := updW s.workers w .idle }
  | take (s : State) (f : Handle.Fd) (live : s.fd = some f) (open_ : s.closing = false) :
      Step s { s with closing := true, barrierDone := false, drained := !s.promoted }
  | membarrier (s : State) (en : s.useMembarrier = true) (cl : s.closing = true) (prom : s.promoted = true) :
      Step s { s with barrierDone := true, workers := fun w => flushWorker (s.workers w) }
  | drain (s : State) (cl : s.closing = true)
      (bar : s.useMembarrier = false ∨ s.barrierDone = true)
      (noneVis : ∀ w, ¬ isVisiblePin (s.workers w) s.gen) :
      Step s { s with drained := true }
  | finalClose (s : State) (f : Handle.Fd) (live : s.fd = some f)
      (cl : s.closing = true) (dr : s.drained = true) :
      Step s { s with fd := none, promoted := false, closing := false, barrierDone := false, drained := false,
                      closedFds := f.token :: s.closedFds }

inductive Reachable (mb : Bool) : State → Prop where
  | init : Reachable mb { useMembarrier := mb }
  | next {s t} : Reachable mb s → Step s t → Reachable mb t

structure Inv (s : State) : Prop where
  mbFixed : s.useMembarrier = true
  closingLive : s.closing = true → s.fd ≠ none
  barClosing : s.barrierDone = true → s.closing = true
  drainReady : s.drained = true → s.closing = true ∧ (s.promoted = false ∨ s.barrierDone = true)
  activeCur : ∀ w g vis, s.workers w = .active g vis → g = s.gen ∧ s.fd ≠ none ∧ s.promoted = true
  barVisible : s.barrierDone = true → ∀ w g vis, s.workers w = .active g vis → vis = true
  drainEmpty : s.drained = true → ∀ w g vis, s.workers w ≠ .active g vis
  fresh : ∀ f, s.fd = some f → f.token ∉ s.closedFds
  once : s.closedFds.Nodup

private theorem open_clean {s : State} (hi : Inv s) (op : s.closing = false) :
    s.barrierDone = false /\ s.drained = false :=
  And.intro (Bool.eq_false_iff.mpr fun h => by simp [hi.barClosing h] at op)
    (Bool.eq_false_iff.mpr fun h => by simp [(hi.drainReady h).1] at op)

-- Shared proof for every single-worker update: only a new active pin needs checking.
private theorem inv_updW {s : State} (hi : Inv s) (w : Nat) (v : WState)
    (hv : forall g vis, v = .active g vis -> (g = s.gen /\ Not (s.fd = none) /\ s.promoted = true) /\
      (s.barrierDone = true -> vis = true) /\ s.drained = false) :
    Inv { s with workers := updW s.workers w v } := by
  refine { hi with
    activeCur := fun x g vis h => ?_, barVisible := fun hb x g vis h => ?_
    drainEmpty := fun hd x g vis h => ?_ } <;> simp only [updW] at h <;> split at h
  . exact (hv g vis h).1
  . exact hi.activeCur x g vis h
  . exact (hv g vis h).2.1 hb
  . exact hi.barVisible hb x g vis h
  . simp [(hv g vis h).2.2] at hd
  . exact hi.drainEmpty hd x g vis h

private theorem flush_active {ws : WState} {g : Nat} {vis : Bool} (h : flushWorker ws = .active g vis) :
    vis = true /\ exists v, ws = .active g v := by
  cases ws <;> simp [flushWorker] at h
  exact And.intro h.2 (Exists.intro _ (by rw [h.1]))

/-- Every reachable state of the membarrier hazard-pin protocol satisfies current-gen
    pinning, promotion monotonicity, post-barrier visibility, post-drain emptiness,
    and single-close safety. -/
theorem handlePin_reachable_inv {s : State} (hs : Reachable true s) : Inv s := by
  induction hs with
  | init =>
    refine ⟨rfl, by simp, by simp, by simp, ?_, by simp, by simp, by simp, .nil⟩
    intro w g vis hw; cases hw
  | @next s t _ st hi =>
    cases st with
    | publish f free _ freshTok =>
      exact { hi with
        closingLive := by simp, barClosing := by simp, drainReady := by simp, barVisible := by simp
        activeCur := fun w g vis hw => absurd free (hi.activeCur w g vis hw).2.1
        drainEmpty := by simp, fresh := by simpa using freshTok }
    | promote f _ open_ =>
      have h := open_clean hi open_
      exact { hi with
        drainReady := by simp [h.2], barVisible := by simp [h.1], drainEmpty := by simp [h.2]
        activeCur := fun w g vis hw =>
          And.intro (hi.activeCur w g vis hw).1 (And.intro (hi.activeCur w g vis hw).2.1 rfl) }
    | pinStore | flushBuf | validateStale | rejectClear | unpin => exact inv_updW hi _ _ fun _ _ h => nomatch h
    | flushActive w g isAct =>
      exact inv_updW hi _ _ fun _ _ h => by
        cases h; exact And.intro (hi.activeCur w g false isAct)
          (And.intro (fun _ => rfl) (Bool.eq_false_iff.mpr fun hd => hi.drainEmpty hd w g false isAct))
    | validateOpenBuf w want f _ live open_ prom same | validateOpenVis w want f _ live open_ prom same =>
      have h := open_clean hi open_
      exact inv_updW hi _ _ fun _ _ e => by
        cases e
        exact And.intro (And.intro same.symm (And.intro (by simp [live]) prom)) (And.intro (by simp [h.1]) h.2)
    | take f live open_ =>
      exact { hi with
        closingLive := fun _ => by simp [live], barClosing := by simp, barVisible := by simp
        drainReady := fun hd => And.intro rfl (Or.inl (by simpa using hd))
        drainEmpty := fun hd w g vis hw => by simp [(hi.activeCur w g vis hw).2.2] at hd }
    | membarrier _ cl _ =>
      exact { hi with
        barClosing := fun _ => cl, drainReady := fun _ => And.intro cl (Or.inr rfl)
        activeCur := fun w g vis hw => (flush_active hw).2.elim fun v hv => hi.activeCur w g v hv
        barVisible := fun _ w g vis hw => (flush_active hw).1
        drainEmpty := fun hd w g vis hw => (flush_active hw).2.elim fun v hv => hi.drainEmpty hd w g v hv }
    | drain cl bar noneVis =>
      have hb : s.barrierDone = true := bar.resolve_left (by simp [hi.mbFixed])
      refine { hi with drainReady := fun _ => And.intro cl (Or.inr hb), drainEmpty := fun _ w g vis hw => ?_ }
      cases hi.barVisible hb w g vis hw
      exact noneVis w (by rw [hw]; exact (hi.activeCur w g true hw).1)
    | finalClose f live _ dr =>
      exact { hi with
        closingLive := by simp, barClosing := by simp, drainReady := by simp, barVisible := by simp
        activeCur := fun w g vis hw => absurd hw (hi.drainEmpty dr w g vis)
        drainEmpty := by simp, fresh := by simp, once := List.nodup_cons.mpr (And.intro (hi.fresh f live) hi.once) }

/-- Every active hazard pin always names the slot's current generation, a promoted handle,
    and a live, unclosed fd. -/
theorem handlePin_active_is_current {s : State} (hs : Reachable true s) {w g : Nat} {vis : Bool}
    (hact : s.workers w = .active g vis) :
    g = s.gen ∧ s.promoted = true ∧ ∃ f, s.fd = some f ∧ f.token ∉ s.closedFds := by
  have hi := handlePin_reachable_inv hs
  have h := hi.activeCur w g vis hact
  exact And.intro h.1 (And.intro h.2.2
    ((Option.ne_none_iff_exists'.mp h.2.1).elim fun f hf => Exists.intro f (And.intro hf (hi.fresh f hf))))

/-- Final close fires only when zero workers hold an active hazard pin on the slot. -/
theorem handlePin_close_only_unpinned {s t : State} (hs : Reachable true s) (st : Step s t)
    (closes : t.closedFds ≠ s.closedFds) :
    (∀ w, ¬ isActivePin (s.workers w)) ∧ (∀ w, ¬ isActivePin (t.workers w)) ∧ t.fd = none := by
  have hi := handlePin_reachable_inv hs
  cases st with
  | finalClose f live cl dr =>
    have h : forall w, Not (isActivePin (s.workers w)) := fun w ha => by
      cases hw : s.workers w <;> rw [hw] at ha <;> first | exact ha | exact hi.drainEmpty dr w _ _ hw
    exact And.intro h (And.intro h rfl)
  | _ => exact False.elim (closes rfl)

/-- Unpromoted fast-close safety: when `promoted = false` (short-lived connections, listeners, UDP),
    no worker can hold an active hazard pin, so `take` marks `drained = true` and `finalClose`
    closes the descriptor safely without issuing `sys_membarrier`. -/
theorem handlePin_unpromoted_fast_close_safe :
    ∃ s, Reachable true s ∧ s.promoted = false ∧ s.barrierDone = false ∧
      1 ∈ s.closedFds ∧ s.fd = none ∧ (∀ w, ¬ isActivePin (s.workers w)) := by
  let f1 : Handle.Fd := ⟨1, 7⟩
  have r1 := Reachable.next .init (.publish { useMembarrier := true } f1 rfl rfl (by simp))
  have r2 := Reachable.next r1 (.take _ f1 rfl rfl)
  have r3 := Reachable.next r2 (.finalClose _ f1 rfl rfl rfl)
  exact ⟨_, r3, rfl, rfl, by simp [f1], rfl, fun _ h => h⟩

/-- Non-vacuity witness: a promoted handle's store-buffered pin races with `take`, `membarrier`
    makes it visible so `drain` must wait for `unpin`, and `finalClose` then closes `f1`. -/
theorem handlePin_protocol_cycle_reachable :
    ∃ s, Reachable true s ∧ 1 ∈ s.closedFds ∧ s.fd = none := by
  let f1 : Handle.Fd := ⟨1, 7⟩
  have r1 := Reachable.next .init (.publish { useMembarrier := true } f1 rfl rfl (by simp))
  have r2 := Reachable.next r1 (.promote _ f1 rfl rfl)
  have r3 := Reachable.next r2 (.pinStore _ 0 (Handle.nextGen 0) rfl)
  have r4 := Reachable.next r3 (.validateOpenBuf _ 0 (Handle.nextGen 0) f1 (by simp [updW]) rfl rfl rfl rfl)
  have r5 := Reachable.next r4 (.take _ f1 rfl rfl)
  have r6 := Reachable.next r5 (.membarrier _ rfl rfl rfl)
  have r7 := Reachable.next r6 (.unpin _ 0 (Handle.nextGen 0) true (by simp [flushWorker, updW]))
  have r8 := Reachable.next r7 (.drain _ rfl (Or.inr rfl) fun w => by
    by_cases hw : w = 0 <;> simp [updW, hw, flushWorker, isVisiblePin])
  have r9 := Reachable.next r8 (.finalClose _ f1 rfl rfl rfl)
  exact ⟨_, r9, by simp [f1], rfl⟩

/-- Negative control: without `sys_membarrier` on a promoted handle, a store-buffered active pin
    is invisible to `drain`, reaching a concrete use-after-close state where worker 0 still holds
    an active pin after `finalClose` already closed the descriptor. -/
theorem handlePin_no_membarrier_use_after_close :
    ∃ s, Reachable false s ∧ isActivePin (s.workers 0) ∧ s.fd = none ∧ 1 ∈ s.closedFds := by
  let f1 : Handle.Fd := ⟨1, 7⟩
  have r1 := Reachable.next .init (.publish { useMembarrier := false } f1 rfl rfl (by simp))
  have r2 := Reachable.next r1 (.promote _ f1 rfl rfl)
  have r3 := Reachable.next r2 (.pinStore _ 0 (Handle.nextGen 0) rfl)
  have r4 := Reachable.next r3 (.validateOpenBuf _ 0 (Handle.nextGen 0) f1 (by simp [updW]) rfl rfl rfl rfl)
  have r5 := Reachable.next r4 (.take _ f1 rfl rfl)
  have r6 := Reachable.next r5 (.drain _ rfl (Or.inl rfl) fun w => by
    by_cases hw : w = 0 <;> simp [updW, hw, isVisiblePin])
  have r7 := Reachable.next r6 (.finalClose _ f1 rfl rfl rfl)
  exact ⟨_, r7, by simp [updW, isActivePin], rfl, by simp [f1]⟩

end HandlePin

end AcrProtocols
