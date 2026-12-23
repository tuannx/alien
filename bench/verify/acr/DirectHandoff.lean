/- Wave 6 ACR direct handoff, immediate slot, kill-under-mlk, destination cache,
   and multishot io_uring formal verification models for the Alien Concurrent
   Runtime (ACR). Dependency-free Lean 4 (core only, no Lake, no Mathlib).

   What is proved (0 sorry, 0 axiom, 0 admit, 0 native_decide):
   1. `DekkerRunnext` (lock-free `w+80` runnext publish vs idle-worker sleep,
      `src/xa_acr_runtime.aln:1843-1864, 2341-2381, 3065-3157`):
      - `dekker_no_stranded_actor`: after Sender S publishes `A` into `W0.runnext`
        via `xchg` (full StoreLoad barrier) and then reads `nappers` and `sleepers`
        (fast path) or `sleepers` then `nappers` (slow locked path), and idle
        worker W1 splits sleep entry into two atomic RMWs (`xadd(sleepers, +1)`
        with fence, leaving an intermediate state counted in both `nappers` and
        `sleepers`, then `xadd(nappers, -1)`) before `rt_acr_peer_runnext_locked`,
        and background nappers may both join and depart (`extraNappers` draining
        down to `0` with the last napper probing `peer_runnext` and signaling),
        it is impossible for `A` to sit stranded in `W0.runnext` while W1 sleeps
        unnotified with no active napper remaining.
      - `broken_no_fence_counterexample`: constructive counterexample showing that
        reading `nappers`/`sleepers` before `W0.runnext` becomes visible (the
        pre-fix Wave 6 H1 bug) reaches a deadlocked stranded state.
   2. `DirectSlot` (direct immediate delivery slot `TC+122960`,
      `src/xa_acr_runtime.aln:2325-2381, 2472-2521, 5047-5110`):
      - `direct_slot_fifo_equivalence`: the abstraction
        `toList s = directSlot.toList ++ queue` commutes with every enqueue
        (direct-slot fast path and normal queue push) and every dequeue (draining
        `directSlot` before `queue`), preserving exact FIFO order.
      - `direct_slot_gc_safe`: every value placed in `directSlot` is an immediate
        word (`isImmediate = true`), never a heap pointer needing GC root scanning.
      - `direct_slot_exact_mbox_bound`: accounting for an occupied `directSlot`
        when `tot + 1 >= cap` preserves `(toList s).length <= cap` across all
        transitions (never `cap + 1`).
   3. `KillAndDestCache` (kill-under-`mlk` liveness & per-actor destination cache,
      `src/xa_acr_runtime.aln:2761-2776, 3255-3262, 4680-4711, 5054-5102` and
      `src/xa_acr_links.aln:112-169`):
      - `kill_under_mlk_no_lost_kill`: under `mlk` serialization, once
        `rt_acr_otp_force_exit` completes, the receiver can never remain parked
        with `killFlag = 2`.
      - `dest_cache_refcount_conservation`: across per-actor cache hits, worker
        cache hits, misses/swaps, self-sends, TC detach, and actor reap/transfer,
        each target actor's refcount equals the exact count of active cache pins
        (0 leaks, 0 double-releases / UAF).
   4. `ReactorUring` (multishot `io_uring` 43-bit per-ring generation tokens,
      owner check, closing bit `2097152`, and live `io_uring -> epoll` migration,
      `rt_acr_uring_watch_locked` (`src/xa_acr_reactor_uring.aln:690-701`),
      `rt_acr_uring_migrate_locked` (`:756`), `rt_acr_uring_harvest_locked`
      (`:798`), `rt_acr_reactor_del_fd` (`src/xa_acr_reactor_core.aln:656`),
      `rt_acr_tcp_read` (`src/xa_acr_reactor_net.aln:965`)):
      - `mkToken_bounded_inj` & `reachable_tokens_bounded`: explicit bounds
        (`gen < 2^43`, the Wave 11C cap shared by `rt_acr_uring_watch_locked`
        at `src/xa_acr_reactor_uring.aln:701` and `rt_acr_upb_token_locked` at
        `src/xa_acr_uring_pbuf.aln:1264`; `fd < 2^17 - 1`, covering
        `fd < 65536 < 2^18`), proving `mkToken gen fd < 2^60 < 2^61 < 2^64`
        (`mkToken_lt_2pow60`: bits 60..62 stay clear for the four completion
        kind tags `4..7` and bit 63 for the `~id` cancel tokens), injectivity on
        bounded pairs, and that every reachable `watchToken` stays strictly below
        `2^60` (`reachable_tokens_below_kind_tags`).
      - `stale_cqe_rejected_on_rehome_or_reuse`: `delFd` preserves the slot's
        generation and clears `owner`/`watchToken` while generation advances only
        per-ring in `rt_acr_uring_watch_locked`; CQE dispatch checks both
        `slot.owner == some ring` and `slot.watchToken == some tok`, rejecting
        stale CQEs from an old ring or an old generation on the same ring.
      - `close_then_zero_read_is_closed`: `markClosing` sets bit `2097152` in
        `slotWord`, directly forcing `classifyRead 0 slotWord = .closed` while
        an open slot maps 0-byte read to `.eof`.
      - `migration_no_dropped_waiters`, `migration_clears_uring_waiters`, and
        `migration_deadline_preservation`: genuine per-waiter recursive/loop
        migration (`migrateWaiters`, matching `rt_acr_uring_migrate_locked`)
        over the shard waiter list and timer heap, wired into
        `ReactorStep.migrateToEpoll`, proving zero dropped waiters, zero
        remaining `uring` waiters, and exact deadline preservation in both the
        waiter list and timer heap.

   Model assumptions (honest scope): steps are atomic under sequential
   consistency (the source's `xchg`, `xadd`, `load-acq`, `store-rel`, and
   spinlocks are assumed to provide this; weak-memory reordering is not modeled
   generally, and the pre-fix StoreLoad reordering bug is modeled explicitly in
   `broken_no_fence_counterexample`). This is a hand-written abstraction, not a
   mechanically extracted refinement proof of the compiler or runtime. -/
namespace DirectHandoff

/-- Pointwise update of a total map. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) :
    upd f a v a = v := by simp [upd]

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (v : β)
    (h : x ≠ a) : upd f a v x = f x := by simp [upd, h]

private theorem upd_cases {A B : Type} [DecidableEq A] {P : B -> Prop} {f : A -> B} {a : A} {v : B} (x : A)
    (hv : x = a -> P v) (hf : Not (x = a) -> P (f x)) : P (upd f a v x) := by
  by_cases h : x = a
  . rw [h, upd_same]; exact hv h
  . rw [upd_other _ _ h]; exact hf h

/-! =========================================================================
    Pillar 1: Bidirectional Dekker StoreLoad Soundness of `w+80` (`runnext`)
    ========================================================================= -/
namespace DekkerRunnext

/-- Program counter for Sender S on worker W0 (`rt_acr_deliver_msg`).
    Models both the lock-free fast path (`sReadNappers` then `sReadSleepers`,
    `src/xa_acr_runtime.aln:2370-2377`) and the slow locked path
    (`sReadSleepersFirst` then `sReadNappersSecond`). -/
inductive SenderPC where
  | init
  | published
  | readNappers (n : Nat)
  | readSleepersFirst (sl : Nat)
  | done
  deriving DecidableEq, Repr

/-- Program counter for idle worker W1 (`rt_acr_worker_entry`,
    `src/xa_acr_runtime.aln:3065-3105`).
    `nappingAndSleeper` is the real two-RMW intermediate state after
    `xadd(sleepers, +1) + fence` (`:3065-3066`) and before
    `xadd(nappers, -1)` (`:3102`), counted in BOTH `nappers` and `sleepers`. -/
inductive WorkerPC where
  | napping
  | preSleep
  | nappingAndSleeper
  | enteringSleep
  | checked (obs : Option Nat)
  | sleeping
  | awake
  deriving DecidableEq, Repr

/-- Multi-worker state machine with background nappers (`extraNappers`, which
    can both join and depart down to `0`) and background sleepers (`extraSleepers`). -/
structure State where
  runnext : Option Nat
  sPC : SenderPC
  w1PC : WorkerPC
  extraNappers : Nat
  extraSleepers : Nat
  wakeSignaled : Bool
  deriving DecidableEq, Repr

/-- Total `acr_idle_nappers` observed by `load-acq`. -/
def State.nappers (s : State) : Nat :=
  (match s.w1PC with
   | .napping | .nappingAndSleeper => 1
   | _ => 0) + s.extraNappers

/-- Total `acr_idle_sleepers` observed by `load-acq`. -/
def State.sleepers (s : State) : Nat :=
  (match s.w1PC with
   | .nappingAndSleeper | .enteringSleep | .checked _ | .sleeping => 1
   | _ => 0) + s.extraSleepers

/-- Initial state before Sender S publishes actor `a` into `W0.runnext`. -/
def Init (s : State) : Prop :=
  s.runnext = none ∧
  s.sPC = .init ∧
  (s.w1PC = .napping ∨ s.w1PC = .preSleep) ∧
  s.wakeSignaled = false

/-- Atomic steps matching the fenced `xchg` / `xadd` / `load-acq` ordering in
    `src/xa_acr_runtime.aln:2341-2381`, `:3065-3103`, `:3151-3157`, and
    `rt_acr_peer_runnext_locked:1849`. -/
inductive Step (a : Nat) : State → State → Prop where
  /-- Sender publishes `W0.runnext := some a` via `xchg` (full StoreLoad fence). -/
  | sPublish (s : State) (hs : s.sPC = .init) :
      Step a s { s with runnext := some a, sPC := .published }
  /-- Fast path (`:2370-2377`): read `nappers` first, then `sleepers`. -/
  | sReadNappers (s : State) (hs : s.sPC = .published) :
      Step a s { s with sPC := .readNappers s.nappers }
  | sReadSleepers (s : State) (n : Nat) (hs : s.sPC = .readNappers n) :
      Step a s { s with
        sPC := .done
        wakeSignaled := s.wakeSignaled || (decide (n = 0) && decide (s.sleepers > 0)) }
  /-- Slow locked path: read `sleepers` first under `w.lock`, then `nappers`. -/
  | sReadSleepersFirst (s : State) (hs : s.sPC = .published) :
      Step a s { s with sPC := .readSleepersFirst s.sleepers }
  | sReadNappersSecond (s : State) (sl : Nat) (hs : s.sPC = .readSleepersFirst sl) :
      Step a s { s with
        sPC := .done
        wakeSignaled := s.wakeSignaled || (decide (s.nappers = 0) && decide (sl > 0)) }
  /-- W1 split RMW step 1 (`:3065-3066`): `xadd(sleepers, +1) + fence` while still
      counted in `nappers` (intermediate state counted in BOTH `nappers` and `sleepers`). -/
  | w1IncSleepers (s : State) (hw : s.w1PC = .napping) :
      Step a s { s with w1PC := .nappingAndSleeper }
  /-- W1 split RMW step 2 (`:3102`): `xadd(nappers, -1)` (full barrier) before probing `runnext`. -/
  | w1DecNappers (s : State) (hw : s.w1PC = .nappingAndSleeper) :
      Step a s { s with w1PC := .enteringSleep }
  /-- W1 non-probing path (`:3065-3066`): `xadd(sleepers, +1) + fence` from `preSleep`. -/
  | w1PreIncSleepers (s : State) (hw : s.w1PC = .preSleep) :
      Step a s { s with w1PC := .enteringSleep }
  /-- W1 probes `rt_acr_peer_runnext_locked` (`:3103`). -/
  | w1ProbeRunnext (s : State) (hw : s.w1PC = .enteringSleep) :
      Step a s { s with w1PC := .checked s.runnext }
  /-- W1 commits to unbounded sleep after observing `runnext = none`. -/
  | w1EnterSleep (s : State) (hw : s.w1PC = .checked none) :
      Step a s { s with w1PC := .sleeping }
  /-- W1 aborts sleep after observing `runnext = some x`. -/
  | w1AbortSleep (s : State) (x : Nat) (hw : s.w1PC = .checked (some x)) :
      Step a s { s with w1PC := .awake }
  /-- W1 wakes from unbounded sleep on `wakeSignaled = true`. -/
  | w1Wake (s : State) (hw : s.w1PC = .sleeping) (hsig : s.wakeSignaled = true) :
      Step a s { s with w1PC := .awake }
  /-- Background napper joins `acr_idle_nappers`. -/
  | extraNapperJoin (s : State) :
      Step a s { s with extraNappers := s.extraNappers + 1 }
  /-- Background napper leaves nap to run an actor (`src/xa_acr_runtime.aln:3151-3157`):
      when `xadd(nappers, -1)` sees `old = 1` (`s.nappers = 1`), checks `sleepers > 0`
      and `rt_acr_peer_runnext_locked` (`s.runnext.isSome`), signaling a sleeper if so. -/
  | extraNapperLeaveToRun (s : State) (hn : s.extraNappers > 0) :
      Step a s { s with
        extraNappers := s.extraNappers - 1
        wakeSignaled := s.wakeSignaled ||
          (decide (s.nappers = 1) && decide (s.sleepers > 0) && s.runnext.isSome) }
  /-- Background napper leaves nap to enter unbounded sleep (`:3097-3103`):
      increments `sleepers`, decrements `nappers`, and probes `peer_runnext`;
      commits to unbounded sleep only when `runnext = none` (otherwise stays probing). -/
  | extraNapperLeaveToSleep (s : State) (hn : s.extraNappers > 0) (hrn : s.runnext = none) :
      Step a s { s with
        extraNappers := s.extraNappers - 1
        extraSleepers := s.extraSleepers + 1 }
  /-- Background sleeper joins `acr_idle_sleepers`. -/
  | extraSleeperJoin (s : State) :
      Step a s { s with extraSleepers := s.extraSleepers + 1 }

inductive Reachable (a : Nat) : State → Prop where
  | init (s : State) (h : Init s) : Reachable a s
  | step (s t : State) (hr : Reachable a s) (hst : Step a s t) : Reachable a t

/-- Inductive Dekker invariant:
    1. Once S has published (`sPC ≠ .init`), `runnext = some a`.
    2. If W1 already observed `none` (`checked none` or `sleeping`), then either
       S has not yet published, or S has published and will observe W1 in
       `sleepers` / `nappers = 0` (on either the fast or slow read order), or
       `extraNappers > 0` (whose last departing napper will signal), or
       `wakeSignaled = true`. -/
structure Inv (a : Nat) (s : State) : Prop where
  pubImpliesSome : s.sPC ≠ .init → s.runnext = some a
  noneObsSafe :
    (s.w1PC = .checked none ∨ s.w1PC = .sleeping) →
    (s.sPC = .init) ∨
    (s.sPC = .published) ∨
    (∃ n, s.sPC = .readNappers n ∧ (n = 0 ∨ s.extraNappers > 0 ∨ s.wakeSignaled = true)) ∨
    (∃ sl, s.sPC = .readSleepersFirst sl ∧ (sl > 0 ∨ s.extraNappers > 0 ∨ s.wakeSignaled = true)) ∨
    (s.sPC = .done ∧ (s.wakeSignaled = true ∨ s.extraNappers > 0))

theorem init_inv {a : Nat} {s : State} (h : Init s) : Inv a s := by
  refine .mk (fun hne => absurd h.2.1 hne) fun hbad => ?_
  rcases h.2.2.1 with hw | hw <;> rcases hbad with h1 | h1 <;> rw [hw] at h1 <;> cases h1

private theorem obs_of {a : Nat} {s : State} (hi : Inv a s) (h : s.w1PC = .checked none \/ s.w1PC = .sleeping) :
    (forall n, s.sPC = .readNappers n -> n = 0 \/ s.extraNappers > 0 \/ s.wakeSignaled = true) /\
      (forall sl, s.sPC = .readSleepersFirst sl -> sl > 0 \/ s.extraNappers > 0 \/ s.wakeSignaled = true) /\
      (s.sPC = .done -> s.wakeSignaled = true \/ s.extraNappers > 0) := by
  have h1 := hi.noneObsSafe h
  refine .intro (fun n hs => ?_) (.intro (fun sl hs => ?_) fun hs => ?_) <;> simp [hs] at h1 <;> exact h1

private theorem obs_counts {s : State} (h : s.w1PC = .checked none \/ s.w1PC = .sleeping) :
    s.nappers = s.extraNappers /\ s.sleepers > 0 := by
  rcases h with h | h <;> simp [State.nappers, State.sleepers, h] <;> omega

theorem step_inv {a : Nat} {s s' : State} (hi : Inv a s) (hst : Step a s s') : Inv a s' := by
  have pub := hi.pubImpliesSome
  cases hst with
  | sPublish hs => exact .mk (fun _ => rfl) fun _ => Or.inr (Or.inl rfl)
  | extraSleeperJoin => exact .mk pub hi.noneObsSafe
  | w1EnterSleep hw => exact .mk pub fun _ => hi.noneObsSafe (Or.inl hw)
  | extraNapperLeaveToSleep hn hrn =>
    refine .mk pub fun _ => Or.inl (Decidable.byContradiction fun hne => ?_)
    have := pub hne; rw [hrn] at this; cases this
  | w1ProbeRunnext hw =>
    refine .mk pub fun h => Or.inl (Decidable.byContradiction fun hne => ?_)
    have := pub hne; rcases h with h | h <;> injection h; rename_i h; rw [h] at this; cases this
  | w1IncSleepers hw | w1DecNappers hw | w1PreIncSleepers hw | w1AbortSleep _ hw | w1Wake hw _ =>
    exact .mk pub fun h => by rcases h with h | h <;> cases h
  | sReadNappers hs =>
    refine .mk (fun _ => pub (by simp [hs])) fun h => Or.inr (Or.inr (Or.inl (.intro _ (.intro rfl ?_))))
    dsimp only at h |-; rw [(obs_counts h).1]; exact (Nat.eq_zero_or_pos _).imp_right Or.inl
  | sReadSleepersFirst hs =>
    exact .mk (fun _ => pub (by simp [hs]))
      fun h => Or.inr (Or.inr (Or.inr (Or.inl (.intro _ (.intro rfl (Or.inl (obs_counts h).2))))))
  | extraNapperJoin =>
    refine .mk pub fun h => (hi.noneObsSafe h).imp id (Or.imp id (Or.imp ?_ (Or.imp ?_ ?_)))
    . exact fun h => h.imp fun _ h => .intro h.1 (Or.inr (Or.inl (Nat.succ_pos _)))
    . exact fun h => h.imp fun _ h => .intro h.1 (Or.inr (Or.inl (Nat.succ_pos _)))
    . exact fun h => .intro h.1 (Or.inr (Nat.succ_pos _))
  | sReadSleepers n hs =>
    refine .mk (fun _ => pub (by simp [hs])) fun h => Or.inr (Or.inr (Or.inr (Or.inr (.intro rfl ?_))))
    dsimp only at h |-
    rcases (obs_of hi h).1 n hs with h1 | h1 | h1
    . exact Or.inl (by simp [h1, (obs_counts h).2])
    . exact Or.inr h1
    . exact Or.inl (by simp [h1])
  | sReadNappersSecond sl hs =>
    refine .mk (fun _ => pub (by simp [hs])) fun h => Or.inr (Or.inr (Or.inr (Or.inr (.intro rfl ?_))))
    dsimp only at h |-
    rcases (obs_of hi h).2.1 sl hs with h1 | h1 | h1
    . rcases Nat.eq_zero_or_pos s.extraNappers with h2 | h2
      . exact Or.inl (by simp [(obs_counts h).1, h1, h2])
      . exact Or.inr h2
    . exact Or.inr h1
    . exact Or.inl (by simp [h1])
  | extraNapperLeaveToRun hn =>
    refine .mk pub fun h => ?_
    dsimp only at h |-
    have key : Not (s.sPC = .init) -> s.extraNappers > 0 \/ s.wakeSignaled = true -> s.extraNappers - 1 > 0 \/
        (s.wakeSignaled || (decide (s.nappers = 1) && decide (s.sleepers > 0) && s.runnext.isSome)) = true := by
      intro hne h2
      rcases Nat.lt_or_ge 1 s.extraNappers with h3 | h3
      . exact Or.inl (by omega)
      . rcases h2 with h2 | h2
        . simp [(obs_counts h).1, (obs_counts h).2, pub hne]; omega
        . simp [h2]
    rcases hi.noneObsSafe h with h1 | h1 | h1 | h1 | h1
    . exact Or.inl h1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Or.inl (h1.imp fun _ h1 => .intro h1.1 (h1.2.imp_right (key (by simp [h1.1]))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inl (h1.imp fun _ h1 => .intro h1.1 (h1.2.imp_right (key (by simp [h1.1])))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (.intro h1.1 (key (by simp [h1.1]) h1.2.symm).symm))))

theorem reachable_inv {a : Nat} {s : State} (hr : Reachable a s) : Inv a s := by
  induction hr with
  | init _ h => exact init_inv h
  | step _ _ _ hst ih => exact step_inv ih hst

/-- Pillar 1 main theorem: in every reachable state after Sender S publishes `a`
    and finishes (on either the fast or slow path, including through the split
    two-RMW intermediate state and after `extraNappers` drains to `0`), W1
    cannot sleep unnotified with no remaining active napper. -/
theorem dekker_no_stranded_actor {a : Nat} {s : State} (hr : Reachable a s)
    (hs : s.sPC = .done) :
    s.w1PC ≠ .sleeping ∨ s.wakeSignaled = true ∨ s.extraNappers > 0 := by
  by_cases hw : s.w1PC = .sleeping
  . exact Or.inr ((obs_of (reachable_inv hr) (Or.inr hw)).2.2 hs)
  . exact Or.inl hw

/-- Corollary when no other napper exists: if W1 sleeps after S finishes,
    `wakeSignaled = true` is guaranteed. -/
theorem dekker_zero_nappers_must_signal {a : Nat} {s : State} (hr : Reachable a s)
    (hs : s.sPC = .done) (hw : s.w1PC = .sleeping) (hn : s.extraNappers = 0) :
    s.wakeSignaled = true := by
  exact ((dekker_no_stranded_actor hr hs).resolve_left (not_not_intro hw)).resolve_right (by omega)

/-- Non-vacuity witness: three key Dekker races are reachable:
    1. Split two-RMW intermediate state (`nappingAndSleeper`, counted in both
       `nappers` and `sleepers`) where W1 probes `some a` and aborts sleep.
    2. W1 commits to sleep before S publishes, and S sets `wakeSignaled = true`.
    3. S skips signaling because `extraNappers = 1`, then `extraNappers` drains
       `1 -> 0` via `extraNapperLeaveToRun` and sets `wakeSignaled = true`. -/
theorem dekker_both_outcomes_reachable (a : Nat) :
    (∃ s, Reachable a s ∧ s.sPC = .done ∧ s.w1PC = .awake ∧ s.wakeSignaled = false) ∧
    (∃ s, Reachable a s ∧ s.sPC = .done ∧ s.w1PC = .sleeping ∧ s.wakeSignaled = true ∧ s.extraNappers = 0) ∧
    (∃ sMid sEnd, Reachable a sMid ∧ Step a sMid sEnd ∧
      sMid.sPC = .done ∧ sMid.w1PC = .sleeping ∧ sMid.wakeSignaled = false ∧ sMid.extraNappers = 1 ∧
      sEnd.extraNappers = 0 ∧ sEnd.wakeSignaled = true) := by
  refine .intro ?_ (.intro ?_ ?_)
  . have h := Reachable.init (a := a) (State.mk none .init .napping 0 0 false)
      (.intro rfl (.intro rfl (.intro (Or.inl rfl) rfl)))
    have h := Reachable.step _ _ h (.w1IncSleepers _ rfl)
    have h := Reachable.step _ _ h (.sPublish _ rfl)
    have h := Reachable.step _ _ h (.sReadNappers _ rfl)
    have h := Reachable.step _ _ h (.sReadSleepers _ _ rfl)
    have h := Reachable.step _ _ h (.w1DecNappers _ rfl)
    have h := Reachable.step _ _ h (.w1ProbeRunnext _ rfl)
    have h := Reachable.step _ _ h (.w1AbortSleep _ a rfl)
    exact .intro _ (.intro h (.intro rfl (.intro rfl rfl)))
  . have h := Reachable.init (a := a) (State.mk none .init .preSleep 0 0 false)
      (.intro rfl (.intro rfl (.intro (Or.inr rfl) rfl)))
    have h := Reachable.step _ _ h (.w1PreIncSleepers _ rfl)
    have h := Reachable.step _ _ h (.w1ProbeRunnext _ rfl)
    have h := Reachable.step _ _ h (.w1EnterSleep _ rfl)
    have h := Reachable.step _ _ h (.sPublish _ rfl)
    have h := Reachable.step _ _ h (.sReadNappers _ rfl)
    have h := Reachable.step _ _ h (.sReadSleepers _ _ rfl)
    exact .intro _ (.intro h (.intro rfl (.intro rfl (.intro rfl rfl))))
  . have h := Reachable.init (a := a) (State.mk none .init .preSleep 1 0 false)
      (.intro rfl (.intro rfl (.intro (Or.inr rfl) rfl)))
    have h := Reachable.step _ _ h (.w1PreIncSleepers _ rfl)
    have h := Reachable.step _ _ h (.w1ProbeRunnext _ rfl)
    have h := Reachable.step _ _ h (.w1EnterSleep _ rfl)
    have h := Reachable.step _ _ h (.sPublish _ rfl)
    have h := Reachable.step _ _ h (.sReadNappers _ rfl)
    have h := Reachable.step _ _ h (.sReadSleepers _ _ rfl)
    exact .intro _ (.intro _ (.intro h (.intro (.extraNapperLeaveToRun _ Nat.one_pos)
      (.intro rfl (.intro rfl (.intro rfl (.intro rfl (.intro rfl rfl))))))))

/-- Negative control (pre-fix Wave 6 H1 bug): Sender S reads `nappers`/`sleepers`
    BEFORE publishing `W0.runnext` (or store-buffer reorders the write past the reads). -/
inductive BrokenSenderPC where
  | init
  | readBoth (n sl : Nat)
  | done
  deriving DecidableEq, Repr

structure BrokenState where
  runnext : Option Nat
  sPC : BrokenSenderPC
  w1PC : WorkerPC
  wakeSignaled : Bool
  deriving DecidableEq, Repr

def BrokenState.nappers (s : BrokenState) : Nat :=
  if s.w1PC = .napping then 1 else 0

def BrokenState.sleepers (s : BrokenState) : Nat :=
  match s.w1PC with
  | .enteringSleep | .checked _ | .sleeping => 1
  | _ => 0

inductive BrokenStep (a : Nat) : BrokenState → BrokenState → Prop where
  | sReadBeforePublish (s : BrokenState) (hs : s.sPC = .init) :
      BrokenStep a s { s with sPC := .readBoth s.nappers s.sleepers }
  | sPublishAfterRead (s : BrokenState) (n sl : Nat) (hs : s.sPC = .readBoth n sl) :
      BrokenStep a s { s with
        runnext := some a
        sPC := .done
        wakeSignaled := s.wakeSignaled || (decide (n = 0) && decide (sl > 0)) }
  | w1PreToSleep (s : BrokenState) (hw : s.w1PC = .preSleep) :
      BrokenStep a s { s with w1PC := .enteringSleep }
  | w1CheckRunnext (s : BrokenState) (hw : s.w1PC = .enteringSleep) :
      BrokenStep a s { s with w1PC := .checked s.runnext }
  | w1CommitSleep (s : BrokenState) (hw : s.w1PC = .checked none) :
      BrokenStep a s { s with w1PC := .sleeping }

inductive BrokenReachable (a : Nat) : BrokenState → Prop where
  | init : BrokenReachable a ⟨none, .init, .preSleep, false⟩
  | step (s t : BrokenState) (hr : BrokenReachable a s) (hst : BrokenStep a s t) :
      BrokenReachable a t

/-- Constructive counterexample: without the StoreLoad fence before reading
    `nappers`/`sleepers`, actor `a` is stranded in `W0.runnext` while W1 sleeps
    unnotified and `nappers = 0`. -/
theorem broken_no_fence_counterexample (a : Nat) :
    ∃ s, BrokenReachable a s ∧
         s.runnext = some a ∧
         s.sPC = .done ∧
         s.w1PC = .sleeping ∧
         s.wakeSignaled = false ∧
         s.nappers = 0 := by
  have h := BrokenReachable.step _ _ (.init (a := a)) (.sReadBeforePublish _ rfl)
  have h := BrokenReachable.step _ _ h (.w1PreToSleep _ rfl)
  have h := BrokenReachable.step _ _ h (.w1CheckRunnext _ rfl)
  have h := BrokenReachable.step _ _ h (.w1CommitSleep _ rfl)
  have h := BrokenReachable.step _ _ h (.sPublishAfterRead _ _ _ rfl)
  exact .intro _ (.intro h (.intro rfl (.intro rfl (.intro rfl (.intro rfl rfl)))))

end DekkerRunnext

/-! =========================================================================
    Pillar 2: Direct Immediate Delivery Slot (`TC+122960`) FIFO, GC & Bound
    ========================================================================= -/
namespace DirectSlot

/-- Mailbox payload: either an ordinary immediate word (fixnum/boolean/symbol, tag != 2),
    a packed immediate lifecycle signal (`local_down`, tag 2), an ordinary
    wire/heap message (including cap-bounded user `exit-signal`), or a wire-encoded
    runtime lifecycle signal (linked trapped `EXIT`, remote `DOWN`, dead-pid `noproc`,
    `node_id != 0` local `DOWN`, `msg+16` bit 56). -/
inductive Msg where
  | immediate (tag : Nat)
  | signalImm (tag : Nat)
  | heapPtr (addr : Nat)
  | signalWire (addr : Nat)
  deriving DecidableEq, Repr

def Msg.isImmediate : Msg → Bool
  | .immediate _ => true
  | .signalImm _ => true
  | .heapPtr _ => false
  | .signalWire _ => false

def Msg.isSignal : Msg → Bool
  | .immediate _ => false
  | .signalImm _ => true
  | .heapPtr _ => false
  | .signalWire _ => true

/-- Runtime tag/flag encoding invariant enforced by `rt_acr_send` and `rt_acr_deliver_msg`:
    ordinary immediate words carry low 3-bit tags in `{0, 3, 6, 7}` (never `2`),
    packed `local_down` immediate signals carry tag `2`, and signal wire nodes set bit 56. -/
def Msg.validRuntimeEncoding : Msg → Bool
  | .immediate tag => decide (tag % 8 ≠ 2)
  | .signalImm tag => decide (tag % 8 = 2)
  | .heapPtr _ => true
  | .signalWire _ => true

/-- Receiver-side classification in `rt_acr_recv` and `rt_acr_recv_mbox_impl`:
    immediate words (`directSlot`, `act+200`, shared immediate pages) are classified by tag `2`;
    wire nodes are classified by `msg+16` bit 56. -/
def Msg.recvIsSignal : Msg → Bool
  | .immediate tag => decide (tag % 8 = 2)
  | .signalImm tag => decide (tag % 8 = 2)
  | .heapPtr _ => false
  | .signalWire _ => true

/-- Fail-closed delivery mode-5 guard in `rt_acr_deliver_msg`:
    whenever `is_sig != 0` (`(mode / 4) % 2 != 0`) and `imm != 0` (`mode % 4 != 0`),
    only mode 5 (`imm = 1`) with a tag-2 `local_down` word is admitted. -/
def deliverModeValid (mode wordTag : Nat) : Bool :=
  if (mode / 4) % 2 ≠ 0 ∧ mode % 4 ≠ 0 then
    decide (mode % 4 = 1 ∧ wordTag % 8 = 2)
  else true

/-- Count of ordinary (cap-bounded) application data messages in a list. -/
def dataCount (xs : List Msg) : Nat :=
  (xs.filter (fun m => !m.isSignal)).length

/-- Count of cap-exempt lifecycle signal messages (`EXIT`/`DOWN`) in a list. -/
def sigCount (xs : List Msg) : Nat :=
  (xs.filter Msg.isSignal).length

private theorem dataCount_cons (m : Msg) (xs : List Msg) :
    dataCount (m :: xs) = (if m.isSignal then 0 else 1) + dataCount xs := by
  cases hm : m.isSignal <;> simp [dataCount, hm] <;> omega

private theorem dataCount_append (xs ys : List Msg) :
    dataCount (xs ++ ys) = dataCount xs + dataCount ys := by
  simp [dataCount, List.filter_append]

private theorem sigCount_append (xs ys : List Msg) :
    sigCount (xs ++ ys) = sigCount xs + sigCount ys := by
  simp [sigCount, List.filter_append]

private theorem dataCount_singleton (m : Msg) :
    dataCount [m] = if m.isSignal then 0 else 1 := by
  cases m <;> rfl

private theorem sigCount_singleton (m : Msg) :
    sigCount [m] = if m.isSignal then 1 else 0 := by
  cases m <;> rfl

private theorem length_eq_data_plus_sig (xs : List Msg) :
    xs.length = dataCount xs + sigCount xs := by
  induction xs with
  | nil => rfl
  | cons m rest ih =>
    cases hm : m.isSignal <;> simp [dataCount, sigCount, hm] at ih ⊢ <;> omega

/-- Actor mailbox state matching `rt_acr_deliver_msg` and `rt_acr_recv`. -/
structure State where
  directSlot : Option Msg
  queue : List Msg
  cap : Nat
  tcAttached : Bool
  parkedUntimed : Bool
  deriving DecidableEq, Repr

/-- Abstract FIFO message sequence represented by the mailbox. -/
def toList (s : State) : List Msg :=
  (match s.directSlot with
   | some m => [m]
   | none => []) ++ s.queue

/-- Lazy `MAX_MBOX` occupancy check from `src/xa_acr_runtime_sched.aln`:
    counts only ordinary data messages (`act+168 & 0xFFFFFFFF`), and only loads
    `btc+122960` when `tot + 1 >= cap`, ignoring tag-2 `local_down` signals. -/
def runtimeHasRoom (s : State) : Bool :=
  let tot := dataCount s.queue
  if tot + 1 < s.cap then true
  else
    let dlen := match s.directSlot with
      | some m => if m.isSignal then 0 else 1
      | none => 0
    decide (tot + dlen < s.cap)

/-- Exact equivalence between the lazy runtime check and `dataCount (toList s) < s.cap`. -/
theorem runtimeHasRoom_iff_exact (s : State) :
    runtimeHasRoom s = true ↔ dataCount (toList s) < s.cap := by
  cases hd : s.directSlot with
  | none => simp [runtimeHasRoom, toList, hd]; omega
  | some m => cases hs : m.isSignal <;> simp [runtimeHasRoom, toList, hd, dataCount_cons, hs] <;> omega

/-- Labeled mailbox transitions for enqueue, dequeue, and actor scheduling flags. -/
inductive Label where
  | enq (m : Msg)
  | deq (m : Msg)
  | tau
  deriving DecidableEq, Repr

inductive Step : State → Label → State → Prop where
  /-- Direct immediate fast path into `TC+122960` (`rt_acr_deliver_msg`):
      ordinary immediates require `runtimeHasRoom s = true`; lifecycle immediate
      signals (`m.isSignal = true`) are cap-exempt. -/
  | deliverDirect (s : State) (m : Msg)
      (himm : m.isImmediate = true)
      (hdir : s.directSlot = none)
      (hq : s.queue = [])
      (htc : s.tcAttached = true)
      (hpk : s.parkedUntimed = true)
      (hroom : m.isSignal = true ∨ runtimeHasRoom s = true) :
      Step s (.enq m) { s with directSlot := some m, parkedUntimed := false }
  /-- Normal queue push into `act+200` / `act+72` (`rt_acr_deliver_msg`):
      ordinary data requires `runtimeHasRoom s = true`; lifecycle signals
      (`m.isSignal = true`) bypass `ALIEN_ACR_MAX_MBOX`. -/
  | deliverQueue (s : State) (m : Msg)
      (hroom : m.isSignal = true ∨ runtimeHasRoom s = true) :
      Step s (.enq m) { s with queue := s.queue ++ [m], parkedUntimed := false }
  /-- Lock-free dequeue of `TC+122960` before checking `queue` (`rt_acr_recv`). -/
  | recvDirect (s : State) (m : Msg)
      (hdir : s.directSlot = some m) :
      Step s (.deq m) { s with directSlot := none }
  /-- Queue dequeue when `TC+122960` is empty (`rt_acr_recv`). -/
  | recvQueue (s : State) (m : Msg) (rest : List Msg)
      (hdir : s.directSlot = none)
      (hq : s.queue = m :: rest) :
      Step s (.deq m) { s with queue := rest }
  /-- Actor parks untimed when mailbox is empty. -/
  | parkUntimed (s : State) (hdir : s.directSlot = none) (hq : s.queue = []) :
      Step s .tau { s with parkedUntimed := true }
  /-- TC detach/re-attach (only when `directSlot` is empty). -/
  | setTcAttached (s : State) (b : Bool) (hdir : s.directSlot = none) :
      Step s .tau { s with tcAttached := b }

def Init (cap : Nat) (s : State) : Prop :=
  s.directSlot = none ∧ s.queue = [] ∧ s.cap = cap

inductive Reachable (cap : Nat) : State → Prop where
  | init (s : State) (h : Init cap s) : Reachable cap s
  | step (s t : State) (l : Label) (hr : Reachable cap s) (hst : Step s l t) :
      Reachable cap t

structure Inv (cap : Nat) (s : State) : Prop where
  capEq : s.cap = cap
  gcSafe : ∀ m, s.directSlot = some m → m.isImmediate = true
  bounded : dataCount (toList s) ≤ cap

theorem init_inv {cap : Nat} {s : State} (h : Init cap s) : Inv cap s := by
  refine .mk h.2.2 (fun m hm => by rw [h.1] at hm; cases hm) ?_
  simp [toList, h.1, h.2.1, dataCount]

theorem step_inv {cap : Nat} {s s' : State} {l : Label} (hi : Inv cap s) (hst : Step s l s') :
    Inv cap s' := by
  have hcap := hi.capEq
  have hb := hi.bounded
  cases hst with
  | deliverDirect m himm hdir hq htc hpk hroom =>
    refine .mk hcap (fun m' hm' => by cases hm'; exact himm) ?_
    rcases hroom with hsig | hr
    . simp [toList, hq, hsig, dataCount]
    . have hlt : dataCount (toList s) < s.cap := (runtimeHasRoom_iff_exact s).mp hr
      cases hs : m.isSignal <;> simp [toList, hdir, hq, hs, dataCount] at hlt |- <;> omega
  | deliverQueue m hroom =>
    refine .mk hcap hi.gcSafe ?_
    have hq : toList { s with queue := s.queue ++ [m], parkedUntimed := false } = toList s ++ [m] := by
      cases hd : s.directSlot <;> simp [toList, hd]
    rw [hq, dataCount_append, dataCount_singleton]
    rcases hroom with hsig | hr
    . simp [hsig]; omega
    . have hlt : dataCount (toList s) < s.cap := (runtimeHasRoom_iff_exact s).mp hr
      split <;> omega
  | recvDirect m hdir =>
    refine .mk hcap (fun _ h => by cases h) ?_
    simp [toList, hdir, dataCount_cons] at hb |-; omega
  | recvQueue m rest hdir hq =>
    refine .mk hcap hi.gcSafe ?_
    simp [toList, hdir, hq, dataCount_cons] at hb |-; omega
  | parkUntimed | setTcAttached => exact .mk hcap hi.gcSafe hb

theorem reachable_inv {cap : Nat} {s : State} (hr : Reachable cap s) : Inv cap s := by
  induction hr with
  | init _ h => exact init_inv h
  | step _ _ _ _ hst ih => exact step_inv ih hst

/-- Pillar 2 Theorem 1: `toList` commutes with every enqueue and dequeue step
    (100% FIFO equivalence with a single flat FIFO queue). -/
theorem direct_slot_fifo_equivalence {s s' : State} {l : Label} (hst : Step s l s') :
    match l with
    | .enq m => toList s' = toList s ++ [m]
    | .deq m => toList s = m :: toList s'
    | .tau   => toList s' = toList s := by
  cases hst with
  | deliverQueue m _ => dsimp only; cases hd : s.directSlot <;> simp [toList, hd]
  | _ => first | rfl | simp [toList, *]

/-- Multi-step FIFO trace relation on the concrete mailbox. -/
inductive Trace : State → List Label → State → Prop where
  | nil (s : State) : Trace s [] s
  | cons (s m t : State) (l : Label) (ls : List Label)
      (hst : Step s l m) (htr : Trace m ls t) : Trace s (l :: ls) t

/-- Reference flat FIFO transition relation on `List Msg`. -/
inductive RefTrace : List Msg → List Label → List Msg → Prop where
  | nil (q : List Msg) : RefTrace q [] q
  | enq (q q' : List Msg) (m : Msg) (ls : List Label)
      (htr : RefTrace (q ++ [m]) ls q') : RefTrace q (.enq m :: ls) q'
  | deq (q q' : List Msg) (m : Msg) (ls : List Label)
      (htr : RefTrace q ls q') : RefTrace (m :: q) (.deq m :: ls) q'
  | tau (q q' : List Msg) (ls : List Label)
      (htr : RefTrace q ls q') : RefTrace q (.tau :: ls) q'

/-- Multi-step FIFO simulation: any trace of `DirectSlot` steps (mixing direct-slot
    and queued operations) simulates the exact reference FIFO queue `toList`. -/
theorem direct_slot_trace_fifo {s t : State} {ls : List Label} (htr : Trace s ls t) :
    RefTrace (toList s) ls (toList t) := by
  induction htr with
  | nil s => exact .nil (toList s)
  | cons s mid t l ls hst _ ih =>
    have hstep := direct_slot_fifo_equivalence hst
    cases l with
    | enq m => rw [hstep] at ih; exact .enq _ _ m ls ih
    | deq m => rw [hstep]; exact .deq _ _ m ls ih
    | tau => rw [hstep] at ih; exact .tau _ _ ls ih

/-- Pillar 2 Theorem 2: every value ever placed in `directSlot` is an immediate
    word (never a heap pointer requiring GC root scanning). -/
theorem direct_slot_gc_safe {cap : Nat} {s : State} (hr : Reachable cap s)
    {m : Msg} (hm : s.directSlot = some m) : m.isImmediate = true :=
  (reachable_inv hr).gcSafe m hm

/-- Pillar 2 Theorem 3: accounting for an occupied data `directSlot` maintains the
    exact `dataCount (toList s) <= cap` bound across all transitions (never `cap + 1`),
    even when arbitrarily many cap-exempt lifecycle signals are queued alongside data. -/
theorem direct_slot_exact_mbox_bound {cap : Nat} {s : State} (hr : Reachable cap s) :
    dataCount (toList s) ≤ cap :=
  (reachable_inv hr).bounded

/-- Pillar 2 Theorem 4 (GH #7, abstract transition model): in this queue model
    (below the runtime `2^31 - 1` `sig_cnt` ceiling and excluding host OOM),
    runtime lifecycle signals (`EXIT`/`DOWN`) are admitted even when the ordinary
    data mailbox is 100% saturated at `cap`; enqueue wakes any parked receiver,
    preserves `dataCount <= cap`, and increments `sigCount` by 1. -/
theorem direct_slot_signal_never_dropped_at_cap {cap : Nat} {s : State}
    (hr : Reachable cap s) (m : Msg) (hsig : m.isSignal = true) :
    ∃ s', Step s (.enq m) s' ∧
      s'.parkedUntimed = false ∧
      dataCount (toList s') = dataCount (toList s) ∧
      dataCount (toList s') ≤ cap ∧
      sigCount (toList s') = sigCount (toList s) + 1 := by
  let s' : State := { s with queue := s.queue ++ [m], parkedUntimed := false }
  have hst : Step s (.enq m) s' := Step.deliverQueue s m (Or.inl hsig)
  have hfifo := direct_slot_fifo_equivalence hst
  have hb := (reachable_inv hr).bounded
  refine ⟨s', hst, rfl, ?_, ?_, ?_⟩
  · rw [hfifo, dataCount_append, dataCount_singleton, hsig]; simp
  · rw [hfifo, dataCount_append, dataCount_singleton, hsig]; simpa using hb
  · rw [hfifo, sigCount_append, sigCount_singleton, hsig]; simp

/-- Pillar 2 Theorem 5 (GH #7): when ordinary data occupancy reaches `cap`,
    `runtimeHasRoom s = false` so no ordinary data message (`isSignal = false`)
    can enter via `deliverDirect` or `deliverQueue`. -/
theorem direct_slot_data_rejected_at_cap {s : State} (hfull : dataCount (toList s) ≥ s.cap) :
    runtimeHasRoom s = false := by
  exact Bool.eq_false_iff.mpr fun hr => by have := (runtimeHasRoom_iff_exact s).mp hr; omega

/-- Pillar 2 Theorem 6 (GH #7): total mailbox occupancy is the exact sum of ordinary
    data count and lifecycle signal count, so empty iff both counts are zero
    (justifying the single-word `act+168 == 0` empty check). -/
theorem direct_slot_packed_len_conservation (s : State) :
    (toList s).length = dataCount (toList s) + sigCount (toList s) ∧
    (toList s = [] ↔ dataCount (toList s) = 0 ∧ sigCount (toList s) = 0) := by
  have hlen := length_eq_data_plus_sig (toList s)
  refine .intro hlen (.intro (fun heq => by simp [heq, dataCount, sigCount]) fun h => ?_)
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- Pillar 2 Theorem 7 (GH #7, tag-2 / bit-56 recv classification and mode-5 guard):
    every message with a valid runtime encoding is classified identically by the
    receiver (`recvIsSignal`) and delivery (`isSignal`), and `deliverModeValid` admits
    an immediate signal iff `mode % 4 = 1` (mode 5) and `wordTag % 8 = 2`. -/
theorem direct_slot_recv_classify_and_mode5_sound :
    (∀ m : Msg, m.validRuntimeEncoding = true → m.recvIsSignal = m.isSignal) ∧
    (∀ mode wordTag : Nat, (mode / 4) % 2 ≠ 0 → mode % 4 ≠ 0 →
      (deliverModeValid mode wordTag = true ↔ mode % 4 = 1 ∧ wordTag % 8 = 2)) := by
  refine .intro (fun m hv => ?_) fun mode wordTag hsig himm => by simp [deliverModeValid, hsig, himm]
  cases m <;> simp only [Msg.validRuntimeEncoding, decide_eq_true_eq] at hv <;>
    simp [Msg.recvIsSignal, Msg.isSignal, hv]

end DirectSlot

/-! =========================================================================
    Pillar 3: Kill-Under-`mlk` Liveness & Destination Cache Refcount Safety
    ========================================================================= -/
namespace KillAndDestCache

/-! ### Part 3A: Kill-Under-`mlk` Liveness (`rt_acr_recv` vs `rt_acr_otp_force_exit`) -/

inductive LockOwner where
  | receiver
  | killer
  deriving DecidableEq, Repr

inductive ActState where
  | running
  | parked
  | wokenForKill
  | recvSlow
  deriving DecidableEq, Repr

inductive RecvPC where
  | start
  | holdingMlk
  | parkedHoldingMlk
  | parkedReleasedMlk
  | abortedToSlow
  deriving DecidableEq, Repr

inductive KillPC where
  | start
  | holdingMlk
  | done
  deriving DecidableEq, Repr

structure KillState where
  actState : ActState
  killFlag : Nat
  mlk : Option LockOwner
  recvPC : RecvPC
  killPC : KillPC
  deriving DecidableEq, Repr

def KillInit (s : KillState) : Prop :=
  s.actState = .running ∧ s.killFlag = 0 ∧ s.mlk = none ∧
  s.recvPC = .start ∧ s.killPC = .start

inductive KillStep : KillState → KillState → Prop where
  | recvAcquireMlk (s : KillState) (hmlk : s.mlk = none) (hr : s.recvPC = .start) :
      KillStep s { s with mlk := some .receiver, recvPC := .holdingMlk }
  | recvCheckKillAbort (s : KillState) (hmlk : s.mlk = some .receiver)
      (hr : s.recvPC = .holdingMlk) (hk : s.killFlag = 2) :
      KillStep s { s with mlk := none, actState := .recvSlow, recvPC := .abortedToSlow }
  | recvCommitPark (s : KillState) (hmlk : s.mlk = some .receiver)
      (hr : s.recvPC = .holdingMlk) (hk : s.killFlag ≠ 2) :
      KillStep s { s with actState := .parked, recvPC := .parkedHoldingMlk }
  | recvFinishHandoff (s : KillState) (hmlk : s.mlk = some .receiver)
      (hr : s.recvPC = .parkedHoldingMlk) :
      KillStep s { s with mlk := none, recvPC := .parkedReleasedMlk }
  | killAcquireMlk (s : KillState) (hmlk : s.mlk = none) (hk : s.killPC = .start) :
      KillStep s { s with mlk := some .killer, killPC := .holdingMlk }
  | killMarkAndWake (s : KillState) (hmlk : s.mlk = some .killer) (hk : s.killPC = .holdingMlk) :
      KillStep s { s with
        mlk := none
        killFlag := 2
        actState := if s.actState = .parked then .wokenForKill else s.actState
        killPC := .done }

inductive KillReachable : KillState → Prop where
  | init (s : KillState) (h : KillInit s) : KillReachable s
  | step (s t : KillState) (hr : KillReachable s) (hst : KillStep s t) : KillReachable t

structure KillInv (s : KillState) : Prop where
  recvMlk : (s.recvPC = .holdingMlk ∨ s.recvPC = .parkedHoldingMlk) ↔ s.mlk = some .receiver
  killMlk : s.killPC = .holdingMlk ↔ s.mlk = some .killer
  doneImpliesFlag : s.killPC = .done → s.killFlag = 2
  doneNotParked : s.killPC = .done → s.actState ≠ .parked

theorem kill_init_inv {s : KillState} (h : KillInit s) : KillInv s := by
  have hm := h.2.2.1; have hr := h.2.2.2.1; have hk := h.2.2.2.2
  refine .mk (.intro (fun h1 => ?_) fun h1 => ?_) (.intro (fun h1 => ?_) fun h1 => ?_) (fun h1 => ?_) fun h1 => ?_
  all_goals first
    | (rw [hm] at h1; cases h1)
    | (rw [hk] at h1; cases h1)
    | (rcases h1 with h1 | h1 <;> rw [hr] at h1 <;> cases h1)

private theorem mlk_ne {s : KillState} {a b : Option LockOwner} (ha : s.mlk = a) (hb : s.mlk = b)
    (hne : Not (a = b)) : False :=
  hne (ha.symm.trans hb)

theorem kill_step_inv {s s' : KillState} (hi : KillInv s) (hst : KillStep s s') : KillInv s' := by
  have r1 := hi.recvMlk; have k1 := hi.killMlk; have d1 := hi.doneImpliesFlag; have d2 := hi.doneNotParked
  have no2 : forall pc : RecvPC, Not (pc = .holdingMlk) -> Not (pc = .parkedHoldingMlk) ->
      Not (pc = .holdingMlk \/ pc = .parkedHoldingMlk) := fun _ h1 h2 h => h.elim h1 h2
  cases hst with
  | recvAcquireMlk hmlk hr =>
    exact .mk (iff_of_true (Or.inl rfl) rfl) (iff_of_false (fun h => mlk_ne (k1.mp h) hmlk nofun) nofun) d1 d2
  | recvCheckKillAbort hmlk hr hk =>
    exact .mk (iff_of_false (no2 _ nofun nofun) nofun) (iff_of_false (fun h => mlk_ne (k1.mp h) hmlk nofun) nofun) d1
      fun _ => nofun
  | recvCommitPark hmlk hr hk => exact .mk (iff_of_true (Or.inr rfl) hmlk) k1 d1 fun h => absurd (d1 h) hk
  | recvFinishHandoff hmlk hr =>
    exact .mk (iff_of_false (no2 _ nofun nofun) nofun) (iff_of_false (fun h => mlk_ne (k1.mp h) hmlk nofun) nofun) d1 d2
  | killAcquireMlk hmlk hk =>
    exact .mk (iff_of_false (fun h => mlk_ne (r1.mp h) hmlk nofun) nofun) (iff_of_true rfl rfl) nofun nofun
  | killMarkAndWake hmlk hk =>
    refine .mk (iff_of_false (fun h => mlk_ne (r1.mp h) hmlk nofun) nofun) (iff_of_false nofun nofun) (fun _ => rfl) ?_
    intro _; dsimp only; split
    . nofun
    . assumption

theorem kill_reachable_inv {s : KillState} (hr : KillReachable s) : KillInv s := by
  induction hr with
  | init _ h => exact kill_init_inv h
  | step _ _ _ hst ih => exact kill_step_inv ih hst

/-- Pillar 3A main theorem: once `rt_acr_otp_force_exit` completes on `mlk`,
    the actor can NEVER remain permanently parked with `killFlag = 2`. -/
theorem kill_under_mlk_no_lost_kill {s : KillState} (hr : KillReachable s)
    (hdone : s.killPC = .done) :
    s.actState ≠ .parked ∧ s.killFlag = 2 :=
  ⟨(kill_reachable_inv hr).doneNotParked hdone, (kill_reachable_inv hr).doneImpliesFlag hdone⟩

/-- Non-vacuity witness: both kill-vs-recv interleavings under `mlk` are reachable
    (killer first forces `recvSlow`; receiver first is woken to `wokenForKill`). -/
theorem kill_both_interleavings_reachable :
    (∃ s, KillReachable s ∧ s.killPC = .done ∧ s.actState = .recvSlow) ∧
    (∃ s, KillReachable s ∧ s.killPC = .done ∧ s.actState = .wokenForKill) := by
  have h0 := KillReachable.init (KillState.mk .running 0 none .start .start) (.intro rfl (.intro rfl (.intro rfl
    (.intro rfl rfl))))
  constructor
  . have h := KillReachable.step _ _ h0 (.killAcquireMlk _ rfl rfl)
    have h := KillReachable.step _ _ h (.killMarkAndWake _ rfl rfl)
    have h := KillReachable.step _ _ h (.recvAcquireMlk _ rfl rfl)
    have h := KillReachable.step _ _ h (.recvCheckKillAbort _ rfl rfl rfl)
    exact .intro _ (.intro h (.intro rfl rfl))
  . have h := KillReachable.step _ _ h0 (.recvAcquireMlk _ rfl rfl)
    have h := KillReachable.step _ _ h (.recvCommitPark _ rfl rfl (by decide))
    have h := KillReachable.step _ _ h (.recvFinishHandoff _ rfl rfl)
    have h := KillReachable.step _ _ h (.killAcquireMlk _ rfl rfl)
    have h := KillReachable.step _ _ h (.killMarkAndWake _ rfl rfl)
    exact .intro _ (.intro h (.intro rfl rfl))

/-! ### Part 3B: Per-Actor Destination Cache (`TC+122944`/`+122952`) & Worker Cache (`w+104`) Refcount Conservation -/

/-- Count how many indices `i : Fin m` hold `some t` in `f : Fin m → Option (Fin n)`. -/
def countPins {m n : Nat} (f : Fin m → Option (Fin n)) (t : Fin n) : Nat :=
  let rec go : (k : Nat) → k ≤ m → Nat
    | 0, _ => 0
    | k + 1, hk =>
      let prev := go k (Nat.le_of_succ_le hk)
      if f ⟨k, hk⟩ = some t then prev + 1 else prev
  go m (Nat.le_refl m)

theorem countPins_zero {m n : Nat} (t : Fin n) :
    countPins (fun (_ : Fin m) => (none : Option (Fin n))) t = 0 := by
  suffices h : forall k (hk : k <= m), countPins.go (fun (_ : Fin m) => (none : Option (Fin n))) t k hk = 0 from
    h m (Nat.le_refl m)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => simp [countPins.go, ih (Nat.le_of_succ_le hk)]

theorem countPins_upd_go {m n : Nat} (f : Fin m → Option (Fin n))
    (i : Fin m) (v : Option (Fin n)) (t : Fin n) :
    ∀ k (hk : k ≤ m),
      countPins.go (upd f i v) t k hk + (if i.val < k ∧ f i = some t then 1 else 0) =
      countPins.go f t k hk + (if i.val < k ∧ v = some t then 1 else 0) := by
  intro k hk
  induction k with
  | zero => simp [countPins.go]
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    simp only [countPins.go]
    by_cases heq : (Fin.mk k hk) = i
    . subst heq; simp only [upd_same, Nat.lt_irrefl, false_and, Nat.lt_succ_self, true_and, ite_false] at ihk |-
      split <;> split <;> omega
    . have hne : Not (i.val = k) := fun h => heq (Fin.ext h.symm)
      have hiff : i.val < k + 1 <-> i.val < k := by omega
      simp only [upd_other f v heq, hiff]
      split <;> omega

/-- Exact delta lemma for updating one cache slot from `f i` to `v`. -/
theorem countPins_upd {m n : Nat} (f : Fin m → Option (Fin n))
    (i : Fin m) (v : Option (Fin n)) (t : Fin n) :
    countPins (upd f i v) t + (if f i = some t then 1 else 0) =
    countPins f t + (if v = some t then 1 else 0) := by
  have h := countPins_upd_go f i v t m (Nat.le_refl m)
  simpa [countPins, i.isLt] using h

/-- Positive pin witness: if some slot holds `some t`, `countPins f t >= 1`. -/
theorem countPins_pos_of_eq {m n : Nat} (f : Fin m → Option (Fin n))
    (i : Fin m) (t : Fin n) (h : f i = some t) :
    0 < countPins f t := by
  have hupd := countPins_upd f i none t
  simp [h] at hupd
  omega

/-- State of per-actor (`TC+122944`) and per-worker (`w+104`) destination caches
    for `nA` actors and `nW` workers. -/
structure CacheState (nA nW : Nat) where
  actorCache : Fin nA → Option (Fin nA)
  workerCache : Fin nW → Option (Fin nA)
  refcount : Fin nA → Nat
  alive : Fin nA → Bool

/-- Total active destination-cache pins pointing to actor `t`. -/
def activePins {nA nW : Nat} (s : CacheState nA nW) (t : Fin nA) : Nat :=
  countPins s.actorCache t + countPins s.workerCache t

/-- Atomic increment/decrement helpers on `refcount`. -/
def incRef {nA : Nat} (rc : Fin nA → Nat) (t : Fin nA) : Fin nA → Nat :=
  upd rc t (rc t + 1)

def decRef {nA : Nat} (rc : Fin nA → Nat) (t : Fin nA) : Fin nA → Nat :=
  upd rc t (rc t - 1)

def decOptRef {nA : Nat} (rc : Fin nA → Nat) : Option (Fin nA) → (Fin nA → Nat)
  | none => rc
  | some t => decRef rc t

def CacheInit {nA nW : Nat} (s : CacheState nA nW) : Prop :=
  (∀ a, s.actorCache a = none) ∧
  (∀ w, s.workerCache w = none) ∧
  (∀ t, s.refcount t = 0)

/-- Transitions modeling `rt_acr_send` (`:4680-4711`), `rt_acr_tc_detach` (`:3255-3262`),
    and `rt_acr_reap_actor` (`:2761-2776`). -/
inductive CacheStep {nA nW : Nat} : CacheState nA nW → CacheState nA nW → Prop where
  /-- Per-actor cache hit (`ac_hit`): zero refcount traffic. -/
  | actorCacheHit (s : CacheState nA nW) (sender dst : Fin nA)
      (hhit : s.actorCache sender = some dst) (halive : s.alive dst = true) :
      CacheStep s s
  /-- Worker fallback cache hit (`wc_hit`): zero refcount traffic. -/
  | workerCacheHit (s : CacheState nA nW) (w : Fin nW) (dst : Fin nA)
      (hhit : s.workerCache w = some dst) (halive : s.alive dst = true) :
      CacheStep s s
  /-- Cache miss + swap into `cur_tc+122944` (covers normal send and self-send
      when `dst = sender`): acquires +1 on `dst` via `tbl_lookup`, then releases
      `old_ac` if non-null. -/
  | actorCacheMissSwap (s : CacheState nA nW) (sender dst : Fin nA) :
      CacheStep s { s with
        actorCache := upd s.actorCache sender (some dst)
        refcount := decOptRef (incRef s.refcount dst) (s.actorCache sender) }
  /-- TC detach (`rt_acr_tc_detach:3255-3262`): clears `atc+122944` and releases pin. -/
  | tcDetach (s : CacheState nA nW) (a : Fin nA) :
      CacheStep s { s with
        actorCache := upd s.actorCache a none
        refcount := decOptRef s.refcount (s.actorCache a) }
  /-- Actor reap, release branch (`rt_acr_reap_actor:2771-2772`): when `sc_act` is
      self, already in `w+104`, or dead, clear `atc+122944` and release `sc_act`. -/
  | reapRelease (s : CacheState nA nW) (w : Fin nW) (a sc : Fin nA)
      (hsc : s.actorCache a = some sc)
      (hcond : sc = a ∨ s.workerCache w = some sc ∨ s.alive sc = false) :
      CacheStep s { s with
        alive := upd s.alive a false
        actorCache := upd s.actorCache a none
        refcount := decRef s.refcount sc }
  /-- Actor reap, transfer branch (`rt_acr_reap_actor:2773-2776`): transfers live
      pin from `atc+122944` into `w+104` with zero refcount traffic on `sc`, and
      releases the displaced `old_wc` if non-null. -/
  | reapTransfer (s : CacheState nA nW) (w : Fin nW) (a sc : Fin nA)
      (hsc : s.actorCache a = some sc)
      (hne : sc ≠ a)
      (hdiff : s.workerCache w ≠ some sc)
      (halive : s.alive sc = true) :
      CacheStep s { s with
        alive := upd s.alive a false
        actorCache := upd s.actorCache a none
        workerCache := upd s.workerCache w (some sc)
        refcount := decOptRef s.refcount (s.workerCache w) }
  /-- Worker spawn-warm cache replacement (`w+104`): acquires +1 on `dst`, releases `old_wc`. -/
  | workerCacheUpdate (s : CacheState nA nW) (w : Fin nW) (dst : Fin nA) :
      CacheStep s { s with
        workerCache := upd s.workerCache w (some dst)
        refcount := decOptRef (incRef s.refcount dst) (s.workerCache w) }
  /-- Worker shutdown / cache clear: releases `w+104` if non-null. -/
  | workerCacheClear (s : CacheState nA nW) (w : Fin nW) :
      CacheStep s { s with
        workerCache := upd s.workerCache w none
        refcount := decOptRef s.refcount (s.workerCache w) }

inductive CacheReachable {nA nW : Nat} : CacheState nA nW → Prop where
  | init (s : CacheState nA nW) (h : CacheInit s) : CacheReachable s
  | step (s t : CacheState nA nW) (hr : CacheReachable s) (hst : CacheStep s t) :
      CacheReachable t

private theorem ite_le {m n : Nat} (f : Fin m -> Option (Fin n)) (i : Fin m) (t : Fin n) :
    (if f i = some t then 1 else 0) <= countPins f t := by
  split
  . exact countPins_pos_of_eq f i t (by assumption)
  . exact Nat.zero_le _

private theorem dec_apply {nA : Nat} (rc : Fin nA -> Nat) (o : Option (Fin nA)) (t : Fin nA)
    (hle : (if o = some t then 1 else 0) <= rc t) : decOptRef rc o t + (if o = some t then 1 else 0) = rc t := by
  cases o with
  | none => rfl
  | some x =>
    by_cases h : x = t
    . subst h; simp [decOptRef, decRef] at hle |-; omega
    . simp [decOptRef, decRef, upd, Ne.symm h, h]

private theorem slot_clear {m nA : Nat} (f : Fin m -> Option (Fin nA)) (i : Fin m) (rc : Fin nA -> Nat)
    (t : Fin nA) (hle : countPins f t <= rc t) :
    decOptRef rc (f i) t + countPins f t = rc t + countPins (upd f i none) t := by
  have : countPins (upd f i none) t + (if f i = some t then 1 else 0) = countPins f t := countPins_upd f i none t
  have := ite_le f i t
  have := dec_apply rc (f i) t (by omega)
  omega

private theorem slot_swap {m nA : Nat} (f : Fin m -> Option (Fin nA)) (i : Fin m) (d : Fin nA)
    (rc : Fin nA -> Nat) (t : Fin nA) (hle : countPins f t <= rc t) :
    decOptRef (incRef rc d) (f i) t + countPins f t = rc t + countPins (upd f i (some d)) t := by
  have := countPins_upd f i (some d) t
  have hinc : incRef rc d t = rc t + (if some d = some t then 1 else 0) := by
    by_cases h : d = t
    . subst h; simp [incRef]
    . simp [incRef, upd, h, Ne.symm h]
  have := ite_le f i t
  have := dec_apply (incRef rc d) (f i) t (by omega)
  omega

theorem cache_init_inv {nA nW : Nat} {s : CacheState nA nW} (h : CacheInit s) :
    ∀ t, s.refcount t = activePins s t := by
  intro t
  have ha : s.actorCache = fun _ => none := funext h.1
  have hw : s.workerCache = fun _ => none := funext h.2.1
  simp [h.2.2 t, activePins, ha, hw, countPins_zero]

theorem cache_step_inv {nA nW : Nat} {s s' : CacheState nA nW}
    (hi : ∀ t, s.refcount t = activePins s t) (hst : CacheStep s s') :
    ∀ t, s'.refcount t = activePins s' t := by
  intro t
  have h0 := hi t
  unfold activePins at h0
  cases hst with
  | actorCacheHit _ _ _ _ | workerCacheHit _ _ _ _ => exact hi t
  | actorCacheMissSwap sender dst =>
    have := slot_swap s.actorCache sender dst s.refcount t (by omega)
    dsimp only [activePins]; omega
  | workerCacheUpdate w dst =>
    have := slot_swap s.workerCache w dst s.refcount t (by omega)
    dsimp only [activePins]; omega
  | tcDetach a =>
    have := slot_clear s.actorCache a s.refcount t (by omega)
    dsimp only [activePins]; omega
  | workerCacheClear w =>
    have := slot_clear s.workerCache w s.refcount t (by omega)
    dsimp only [activePins]; omega
  | reapRelease w a sc hsc _ =>
    have := slot_clear s.actorCache a s.refcount t (by omega)
    simp only [hsc, decOptRef] at this; dsimp only [activePins]; omega
  | reapTransfer w a sc hsc _ _ _ =>
    have h1 : countPins (upd s.actorCache a none) t + (if s.actorCache a = some t then 1 else 0) =
      countPins s.actorCache t := countPins_upd s.actorCache a none t
    have h2 := countPins_upd s.workerCache w (some sc) t
    have := ite_le s.workerCache w t
    have := dec_apply s.refcount (s.workerCache w) t (by omega)
    rw [hsc] at h1; dsimp only [activePins]; omega

/-- Pillar 3B main theorem: in every reachable state, each target actor's
    refcount equals the exact sum of active per-actor and per-worker cache pins
    (0 leaks, 0 double-releases / UAF). -/
theorem dest_cache_refcount_conservation {nA nW : Nat} {s : CacheState nA nW}
    (hr : CacheReachable s) (t : Fin nA) :
    s.refcount t = activePins s t := by
  induction hr generalizing t with
  | init _ h => exact cache_init_inv h t
  | step _ _ _ hst ih => exact cache_step_inv ih hst t

/-- Corollary (no UAF): any target held in an actor or worker cache has strictly
    positive refcount. -/
theorem dest_cache_pinned_pos {nA nW : Nat} {s : CacheState nA nW}
    (hr : CacheReachable s) {t : Fin nA}
    (hpin : (∃ a, s.actorCache a = some t) ∨ (∃ w, s.workerCache w = some t)) :
    0 < s.refcount t := by
  rw [dest_cache_refcount_conservation hr t]
  unfold activePins
  rcases hpin with h | h <;> cases h <;> rename_i x hx
  . have := countPins_pos_of_eq s.actorCache x t hx; omega
  . have := countPins_pos_of_eq s.workerCache x t hx; omega

end KillAndDestCache

/-! =========================================================================
    Pillar 4: Multishot `io_uring` 43-Bit Per-Ring Generation, Owner Check,
              Closing Bit & Live `io_uring -> epoll` Migration
    ========================================================================= -/
namespace ReactorUring

/-- Reactor ring / shard identifier (`sb+64` owner id). -/
abbrev RingId := Nat

/-- 43-bit generation ceiling (`2^43 = 8796093022208`, Wave 11C): `rt_acr_uring_watch_locked`
    rejects `gen >= 8796093022208` (`src/xa_acr_reactor_uring.aln:701`), exactly like the op
    token allocator `rt_acr_upb_token_locked` (`src/xa_acr_uring_pbuf.aln:1264`) that shares the
    ring `+128` counter, so every stored generation stays `< 2^43` and `gen << 17 < 2^60`:
    bits 60..62 of a readiness token stay clear for the completion kind tags `4..7`. -/
def MAX_GEN : Nat := 8796093022208

theorem MAX_GEN_eq : MAX_GEN = 2 ^ 43 := by decide

/-- Numeric FD table bound (`65536 < 2^17 - 1 < 2^18`; the harvest decode
    `(u< fd 65536)` at `src/xa_acr_reactor_uring.aln:833`). -/
def MAX_FD : Nat := 65536

/-- Closing bit in the packed TCP handle word (`1 << 21 = 2097152`, `src/xa_acr_reactor_net.aln`). -/
def CLOSING_BIT : Nat := 2097152

/-- 64-bit unsigned ceiling (`2^64`). Positive signed `i64` tokens stay `< 2^63 < 2^64`. -/
def U64_LIMIT : Nat := 18446744073709551616

/-- Floor of the completion kind-tag namespace (`4 << 60 = 2^62` is the smallest tag; every
    readiness token must stay below `2^60` so bits 60..62 are clear, `src/xa_acr_uring_pbuf.aln:1266`). -/
def KIND_TAG_FLOOR : Nat := 1152921504606846976

theorem KIND_TAG_FLOOR_eq : KIND_TAG_FLOOR = 2 ^ 60 := by decide

/-- Pack `(gen, fd)` into the 64-bit `io_uring` `user_data` token:
    `(gen << 17) | (fd + 1)` (`src/xa_acr_reactor_uring.aln:699`).
    With `gen < 2^43` and `fd + 1 < 2^17` (covering all `fd < 65536 < 2^18`),
    the packed token is strictly below `2^60` (never colliding with the kind-tagged
    op tokens `(4 + kind) << 60` nor with negative `ASYNC_CANCEL` tokens `~id`)
    and injective on `(gen, fd)`. -/
def mkToken (gen fd : Nat) : Nat :=
  gen * 131072 + (fd + 1)

/-- Explicit 64-bit bound and injectivity of `mkToken` on bounded `(gen, fd)` pairs. -/
theorem mkToken_bounded_inj {g1 g2 fd1 fd2 : Nat}
    (hg1 : g1 < MAX_GEN) (_hg2 : g2 < MAX_GEN)
    (h1 : fd1 < 131071) (h2 : fd2 < 131071) :
    mkToken g1 fd1 < U64_LIMIT ∧
    (mkToken g1 fd1 = mkToken g2 fd2 → g1 = g2 ∧ fd1 = fd2) := by
  unfold MAX_GEN at hg1
  unfold mkToken U64_LIMIT
  exact .intro (by omega) fun _ => by omega

/-- Wave 11C bit 60..62 headroom: for every `gen < 2^43` and `fd < 2^17 - 1` the readiness token
    stays strictly below `2^60` (hence below `2^61` and `2^64`), so `rt_acr_uring_harvest_locked`'s
    `(and id 4611686018427387904)` test (`src/xa_acr_reactor_uring.aln:829`) never routes it to
    the op-completion path, and the sign bit 63 stays clear for `~id` cancel tokens. -/
theorem mkToken_lt_2pow60 {gen fd : Nat} (hg : gen < MAX_GEN) (hfd : fd < 131071) :
    mkToken gen fd < 2 ^ 60 ∧ mkToken gen fd < 2 ^ 61 ∧ mkToken gen fd < 2 ^ 64 := by
  unfold MAX_GEN at hg
  unfold mkToken
  refine .intro ?_ (.intro ?_ ?_) <;> omega

/-- The bound is tight: the largest accepted generation `2^43 - 1` with `fd = 2^17 - 2` lands
    exactly at `2^60 - 1`, while the first rejected generation `2^43` would already set bit 60
    (the UDP RECVMSG kind bit), which is why `rt_acr_uring_watch_locked` poisons the ring instead. -/
theorem mkToken_cap_tight :
    mkToken (MAX_GEN - 1) 131070 = 2 ^ 60 - 1 ∧ mkToken MAX_GEN 0 = 2 ^ 60 + 1 := by
  decide

/-- Outcome of `rt_acr_tcp_read` (`src/xa_acr_reactor.aln:3870-3880`). -/
inductive ReadOutcome where
  | data (n : Nat)
  | eof
  | closed
  deriving DecidableEq, Repr

/-- Bit 21 (`2097152`) predicate on the packed handle status word. -/
def isClosingBit (word : Nat) : Bool :=
  decide ((word / CLOSING_BIT) % 2 = 1)

/-- Set bit 21 (`CLOSING_BIT = 2097152`) in the packed handle status word. -/
def setClosingBit (word : Nat) : Nat :=
  if isClosingBit word then word else word + CLOSING_BIT

theorem isClosingBit_setClosingBit (word : Nat) :
    isClosingBit (setClosingBit word) = true := by
  unfold setClosingBit isClosingBit CLOSING_BIT
  split
  · assumption
  · rename_i h
    simp only [decide_eq_true_eq] at h ⊢
    omega

/-- Pure model of `rt_acr_tcp_read`'s closing-bit check after `recv`/`read` returns `rc`. -/
def classifyRead (rc : Int) (slotWord : Nat) : ReadOutcome :=
  let rc' : Int := if rc == 0 && isClosingBit slotWord then -1 else rc
  if rc' > 0 then .data rc'.toNat
  else if rc' == 0 then .eof
  else .closed

/-- Backend owning a parked waiter (`waiter+112`: `0` = epoll, `2` = multishot uring). -/
inductive Backend where
  | epoll
  | uring
  deriving DecidableEq, Repr

/-- A waiter parked in a reactor shard with its fd, backend, and optional deadline. -/
structure Waiter where
  actor : Nat
  fd : Nat
  backend : Backend
  deadline : Option Nat
  deriving DecidableEq, Repr

/-- An entry in the shard's timer heap (`rt_acr_reactor_heap_push`/`heap_remove`). -/
structure TimerEntry where
  actor : Nat
  deadline : Nat
  deriving DecidableEq, Repr

/-- Multiplicity of an element in a list. -/
def countList {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countList x ys

theorem countList_append {α : Type} [DecidableEq α] (x : α) (l1 l2 : List α) :
    countList x (l1 ++ l2) = countList x l1 + countList x l2 := by
  induction l1 with
  | nil => simp [countList]
  | cons y ys ih => simp [countList, ih]; omega

theorem countList_reverse {α : Type} [DecidableEq α] (x : α) (l : List α) :
    countList x l.reverse = countList x l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [List.reverse_cons, countList_append, countList, ih]; omega

theorem mem_of_countList_pos {α : Type} [DecidableEq α] {x : α} {l : List α}
    (h : 0 < countList x l) : x ∈ l := by
  induction l with
  | nil => simp [countList] at h
  | cons y ys ih =>
    by_cases heq : y = x
    . subst heq; exact List.Mem.head _
    . simp [countList, heq] at h; exact List.Mem.tail _ (ih h)

theorem countList_pos_of_mem {α : Type} [DecidableEq α] {x : α} {l : List α}
    (h : x ∈ l) : 0 < countList x l := by
  induction h with
  | head _ => simp [countList]; omega
  | tail _ _ ih => simp only [countList]; omega

/-- Remove one matching timer entry from the shard timer heap (`rt_acr_reactor_heap_remove`). -/
def heapRemove (e : TimerEntry) : List TimerEntry → List TimerEntry
  | [] => []
  | x :: xs => if x = e then xs else x :: heapRemove e xs

/-- Insert one timer entry into the shard timer heap (`rt_acr_reactor_heap_push`). -/
def heapPush (e : TimerEntry) (h : List TimerEntry) : List TimerEntry :=
  e :: h

theorem countList_heapRemove_same (e : TimerEntry) (h : List TimerEntry) :
    countList e (heapRemove e h) = countList e h - 1 := by
  induction h with
  | nil => rfl
  | cons x xs ih => by_cases hx : x = e <;> simp [heapRemove, hx, countList, ih]

theorem countList_heapRemove_other {e e' : TimerEntry} (hne : e' ≠ e) (h : List TimerEntry) :
    countList e' (heapRemove e h) = countList e' h := by
  induction h with
  | nil => rfl
  | cons x xs ih => by_cases hx : x = e <;> simp [heapRemove, hx, countList, ih, Ne.symm hne]

theorem countList_heapPush_same (e : TimerEntry) (h : List TimerEntry) :
    countList e (heapPush e h) = countList e h + 1 := by
  simp [heapPush, countList]; omega

theorem countList_heapPush_other {e e' : TimerEntry} (hne : e' ≠ e) (h : List TimerEntry) :
    countList e' (heapPush e h) = countList e' h := by
  simp [heapPush, countList, Ne.symm hne]

private theorem count_heapRemove (x e : TimerEntry) (h : List TimerEntry) :
    countList e (heapRemove x h) = countList e h - (if x = e then 1 else 0) := by
  by_cases hx : x = e
  . subst hx; simp [countList_heapRemove_same]
  . simp [countList_heapRemove_other (Ne.symm hx), hx]

/-- Extract all timed `(actor, deadline)` entries from a waiter list. -/
def timedEntries : List Waiter → List TimerEntry
  | [] => []
  | w :: ws =>
    match w.deadline with
    | some dl => ⟨w.actor, dl⟩ :: timedEntries ws
    | none => timedEntries ws

theorem timedEntries_append (l1 l2 : List Waiter) :
    timedEntries (l1 ++ l2) = timedEntries l1 ++ timedEntries l2 := by
  induction l1 with
  | nil => rfl
  | cons w ws ih =>
    cases hd : w.deadline <;> simp [timedEntries, hd, ih]

theorem countList_timedEntries_reverse (e : TimerEntry) (l : List Waiter) :
    countList e (timedEntries l.reverse) = countList e (timedEntries l) := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    rw [List.reverse_cons, timedEntries_append, countList_append, ih]
    cases hd : w.deadline <;> simp [timedEntries, hd, countList] <;> omega

theorem mem_timedEntries_of_mem {w : Waiter} {ws : List Waiter} {dl : Nat}
    (hw : w ∈ ws) (hdl : w.deadline = some dl) :
    ⟨w.actor, dl⟩ ∈ timedEntries ws := by
  induction hw with
  | head _ => simp [timedEntries, hdl]
  | tail w' _ ih => cases h' : w'.deadline <;> simp [timedEntries, h', ih]

/-- Shard timer-heap invariant: the timer heap contains the exact multiset of
    `(w.actor, dl)` entries for all timed waiters currently in `ws`. -/
def HeapSynced (ws : List Waiter) (h : List TimerEntry) : Prop :=
  ∀ e, countList e h = countList e (timedEntries ws)

/-- Result of running the per-waiter `io_uring -> epoll` migration loop. -/
structure MigrationAcc where
  waiters : List Waiter
  timerHeap : List TimerEntry
  wokenWithErr : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Per-waiter migration loop matching `rt_acr_uring_migrate_locked`
    (`src/xa_acr_reactor.aln:838-853`):
    - `.epoll` waiters stay unchanged in the shard list and timer heap.
    - `.uring` waiters are unlinked (removing any timer entry from `timerHeap`)
      and re-linked into epoll via `epollLink w`:
      - `rc = 0`: waiter moves to `.epoll` and re-pushes its exact `deadline`
        into `timerHeap` (if `deadline.isSome`).
      - `rc ≠ 0`: waiter is removed from list and heap and `(w.actor, rc)` is
        appended to `wokenWithErr`. -/
def migrateLoop (epollLink : Waiter → Nat) :
    List Waiter → List Waiter → List TimerEntry → List (Nat × Nat) → MigrationAcc
  | [], kept, heap, errs => ⟨kept.reverse, heap, errs⟩
  | w :: rest, kept, heap, errs =>
    match w.backend with
    | .epoll =>
      migrateLoop epollLink rest (w :: kept) heap errs
    | .uring =>
      let h1 := match w.deadline with
        | some dl => heapRemove ⟨w.actor, dl⟩ heap
        | none => heap
      let rc := epollLink w
      if rc = 0 then
        let h2 := match w.deadline with
          | some dl => heapPush ⟨w.actor, dl⟩ h1
          | none => h1
        migrateLoop epollLink rest ({ w with backend := .epoll } :: kept) h2 errs
      else
        migrateLoop epollLink rest kept h1 (errs ++ [(w.actor, rc)])

/-- Entrypoint for per-waiter `io_uring -> epoll` migration. -/
def migrateWaiters (epollLink : Waiter → Nat) (ws : List Waiter)
    (heap : List TimerEntry) (err0 : List (Nat × Nat)) : MigrationAcc :=
  migrateLoop epollLink ws [] heap err0

theorem migrateLoop_clears_uring (epollLink : Waiter → Nat)
    (rem kept : List Waiter) (heap : List TimerEntry) (errs : List (Nat × Nat))
    (hkept : ∀ w ∈ kept, w.backend = .epoll) :
    ∀ w ∈ (migrateLoop epollLink rem kept heap errs).waiters, w.backend = .epoll := by
  induction rem generalizing kept heap errs with
  | nil => intro w hw; simp [migrateLoop] at hw; exact hkept w hw
  | cons w rest ih =>
    cases hb : w.backend <;> simp only [migrateLoop, hb] <;> try split
    all_goals first
      | exact ih _ _ _ hkept
      | exact ih _ _ _ (List.forall_mem_cons.mpr (.intro hb hkept))
      | exact ih _ _ _ (List.forall_mem_cons.mpr (.intro rfl hkept))

/-- Pillar 4 Theorem (H1.1): after `migrateWaiters`, ZERO waiters remain with
    `backend == .uring` (every retained waiter is in `.epoll`). -/
theorem migration_clears_uring_waiters (epollLink : Waiter → Nat)
    (ws : List Waiter) (heap : List TimerEntry) (err0 : List (Nat × Nat)) :
    ∀ w ∈ (migrateWaiters epollLink ws heap err0).waiters, w.backend = .epoll :=
  migrateLoop_clears_uring epollLink ws [] heap err0 (by intro w hw; cases hw)

theorem migrateLoop_heapSynced (epollLink : Waiter → Nat)
    (rem kept : List Waiter) (heap : List TimerEntry) (errs : List (Nat × Nat))
    (hsync : HeapSynced (rem ++ kept) heap) :
    HeapSynced (migrateLoop epollLink rem kept heap errs).waiters
      (migrateLoop epollLink rem kept heap errs).timerHeap := by
  induction rem generalizing kept heap errs with
  | nil =>
    intro e
    simp only [migrateLoop]
    rw [countList_timedEntries_reverse]
    simpa using hsync e
  | cons w rest ih =>
    cases hb : w.backend <;> simp only [migrateLoop, hb] <;> try split
    all_goals
      refine ih _ _ _ fun e => ?_
      have h0 := hsync e
      cases hdl : w.deadline <;> simp only [hdl, List.cons_append, timedEntries_append, timedEntries,
        countList_append, countList, count_heapRemove, heapPush] at h0 |- <;> omega

/-- `migrateWaiters` preserves exact timer-heap synchronization. -/
theorem migration_heap_synced (epollLink : Waiter → Nat)
    (ws : List Waiter) (heap : List TimerEntry) (err0 : List (Nat × Nat))
    (hsync : HeapSynced ws heap) :
    HeapSynced (migrateWaiters epollLink ws heap err0).waiters
      (migrateWaiters epollLink ws heap err0).timerHeap :=
  migrateLoop_heapSynced epollLink ws [] heap err0 (by simpa using hsync)

/-- Pillar 4 Theorem (H1.2): every retained timed waiter keeps its exact original
    deadline in the timer heap after migration. -/
theorem migration_deadline_preservation (epollLink : Waiter → Nat)
    (ws : List Waiter) (heap : List TimerEntry) (err0 : List (Nat × Nat))
    (hsync : HeapSynced ws heap)
    {w : Waiter} {dl : Nat}
    (hw : w ∈ (migrateWaiters epollLink ws heap err0).waiters)
    (hdl : w.deadline = some dl) :
    ⟨w.actor, dl⟩ ∈ (migrateWaiters epollLink ws heap err0).timerHeap := by
  have hpos := countList_pos_of_mem (mem_timedEntries_of_mem hw hdl)
  rw [<- migration_heap_synced epollLink ws heap err0 hsync] at hpos
  exact mem_of_countList_pos hpos

theorem migrateLoop_preserves_kept (epollLink : Waiter → Nat)
    (rem kept : List Waiter) (heap : List TimerEntry) (errs : List (Nat × Nat))
    {w : Waiter} (hw : w ∈ kept) :
    w ∈ (migrateLoop epollLink rem kept heap errs).waiters := by
  induction rem generalizing kept heap errs with
  | nil => simp [migrateLoop, hw]
  | cons x rest ih =>
    cases hb : x.backend <;> simp only [migrateLoop, hb] <;> try split
    all_goals first | exact ih _ _ _ hw | exact ih _ _ _ (List.Mem.tail _ hw)

theorem migrateLoop_preserves_errs (epollLink : Waiter → Nat)
    (rem kept : List Waiter) (heap : List TimerEntry) (errs : List (Nat × Nat))
    {p : Nat × Nat} (hp : p ∈ errs) :
    p ∈ (migrateLoop epollLink rem kept heap errs).wokenWithErr := by
  induction rem generalizing kept heap errs with
  | nil => simpa [migrateLoop] using hp
  | cons x rest ih =>
    cases hb : x.backend <;> simp only [migrateLoop, hb] <;> try split
    all_goals first | exact ih _ _ _ hp | exact ih _ _ _ (List.mem_append_left _ hp)

theorem migrateLoop_no_dropped (epollLink : Waiter → Nat)
    (rem kept : List Waiter) (heap : List TimerEntry) (errs : List (Nat × Nat))
    {w : Waiter} (hw : w ∈ rem) :
    { w with backend := .epoll } ∈ (migrateLoop epollLink rem kept heap errs).waiters ∨
    (w.backend = .uring ∧ epollLink w ≠ 0 ∧
      (w.actor, epollLink w) ∈ (migrateLoop epollLink rem kept heap errs).wokenWithErr) := by
  induction rem generalizing kept heap errs with
  | nil => cases hw
  | cons x rest ih =>
    cases hw with
    | head _ =>
      cases hb : w.backend <;> simp only [migrateLoop, hb] <;> try split
      . refine Or.inl ?_
        rw [show ({ w with backend := .epoll } : Waiter) = w by rw [<- hb]]
        exact migrateLoop_preserves_kept epollLink rest (w :: kept) heap errs (List.Mem.head _)
      . exact Or.inl (migrateLoop_preserves_kept _ _ _ _ _ (List.Mem.head _))
      . exact Or.inr (.intro trivial (.intro (by assumption) (migrateLoop_preserves_errs _ _ _ _ _
          (List.mem_append_right _ (List.Mem.head _)))))
    | tail _ htail =>
      cases hb : x.backend <;> simp only [migrateLoop, hb] <;> try split
      all_goals exact ih _ _ _ htail

/-- Pillar 4 Theorem (H1.3): EVERY original waiter is either still parked in
    epoll (with its exact original deadline preserved in both the waiter entry
    and the timer heap) OR woken with its non-zero error code in `wokenWithErr`
    (zero silently dropped waiters). -/
theorem migration_no_dropped_waiters (epollLink : Waiter → Nat)
    (ws : List Waiter) (heap : List TimerEntry) (err0 : List (Nat × Nat))
    (hsync : HeapSynced ws heap) {w : Waiter} (hw : w ∈ ws) :
    ({ w with backend := .epoll } ∈ (migrateWaiters epollLink ws heap err0).waiters ∧
      ∀ dl, w.deadline = some dl →
        ⟨w.actor, dl⟩ ∈ (migrateWaiters epollLink ws heap err0).timerHeap) ∨
    (w.backend = .uring ∧ epollLink w ≠ 0 ∧
      (w.actor, epollLink w) ∈ (migrateWaiters epollLink ws heap err0).wokenWithErr) := by
  exact (migrateLoop_no_dropped epollLink ws [] heap err0 hw).imp_left fun hkept => .intro hkept fun dl hdl =>
    migration_deadline_preservation (w := { w with backend := .epoll }) epollLink ws heap err0 hsync hkept hdl

/-- Per-FD reactor slot state (`acr_reactor_fdst[fd]` + TCP handle `+8` word). -/
structure FdSlot where
  owner : Option RingId
  gen : Nat
  slotWord : Nat
  watchToken : Option Nat
  deriving DecidableEq, Repr

/-- Full reactor state across rings, FD slots, shard waiter list, and timer heap. -/
structure ReactorState where
  ringGen : RingId → Nat
  slots : Nat → FdSlot
  waiters : List Waiter
  timerHeap : List TimerEntry
  woken : List (Nat × Nat)
  wokenWithErr : List (Nat × Nat)

def ReactorInit (s : ReactorState) : Prop :=
  (∀ r, s.ringGen r = 0) ∧
  (∀ fd, s.slots fd = ⟨none, 0, 0, none⟩) ∧
  s.waiters = [] ∧
  s.timerHeap = [] ∧
  s.woken = [] ∧
  s.wokenWithErr = []

/-- CQE validation predicate from `rt_acr_uring_harvest_locked` (`src/xa_acr_reactor.aln:895-896`):
    requires BOTH the FD slot's home ring (`owner`) AND its `watchToken` to match. -/
def cqeMatches (s : ReactorState) (r : RingId) (fd tok : Nat) : Prop :=
  (s.slots fd).owner = some r ∧ (s.slots fd).watchToken = some tok

/-- Remove every timer entry corresponding to a list of removed waiters. -/
def removeWaitersFromHeap (removed : List Waiter) (h : List TimerEntry) : List TimerEntry :=
  match removed with
  | [] => h
  | w :: ws =>
    let h1 := match w.deadline with
      | some dl => heapRemove ⟨w.actor, dl⟩ h
      | none => h
    removeWaitersFromHeap ws h1

theorem countList_removeWaitersFromHeap (removed : List Waiter) (h : List TimerEntry) (e : TimerEntry) :
    countList e (removeWaitersFromHeap removed h) = countList e h - countList e (timedEntries removed) := by
  induction removed generalizing h with
  | nil => simp [removeWaitersFromHeap, timedEntries, countList]
  | cons w ws ih =>
    cases hdl : w.deadline <;>
      simp only [removeWaitersFromHeap, timedEntries, hdl, countList, ih, count_heapRemove] <;> omega

theorem countList_timedEntries_filter_partition (p : Waiter → Bool) (ws : List Waiter) (e : TimerEntry) :
    countList e (timedEntries (ws.filter p)) + countList e (timedEntries (ws.filter (fun w => !p w))) =
    countList e (timedEntries ws) := by
  induction ws with
  | nil => simp [timedEntries, countList]
  | cons w ws ih =>
    cases hp : p w <;> cases hdl : w.deadline <;> simp [List.filter, hp, timedEntries, hdl, countList] <;> omega

theorem heapSynced_after_drain (p : Waiter → Bool) {ws : List Waiter} {h : List TimerEntry}
    (hsync : HeapSynced ws h) :
    HeapSynced (ws.filter (fun w => !p w)) (removeWaitersFromHeap (ws.filter p) h) := by
  intro e
  rw [countList_removeWaitersFromHeap, hsync e]
  have hpart := countList_timedEntries_filter_partition p ws e
  omega

/-- Wake list produced from drained waiters. -/
def wakeWaiters (ws : List Waiter) : List (Nat × Nat) :=
  ws.map (fun w => (w.actor, w.fd))

/-- Predicates for draining waiters on `delFd` and `harvestCqeMatch`. -/
def isFdWaiter (fd : Nat) (w : Waiter) : Bool := decide (w.fd = fd)
def isUringFdWaiter (fd : Nat) (w : Waiter) : Bool := decide (w.fd = fd ∧ w.backend = .uring)

/-- Multishot `io_uring`, `delFd`, closing-bit, and live `io_uring -> epoll` migration transitions. -/
inductive ReactorStep : ReactorState → ReactorState → Prop where
  /-- Arm a multishot poll watch on `fd` on ring `r` (`rt_acr_uring_watch_locked:763-795`).
      Generation advances per-ring (`ringGen r + 1 < MAX_GEN`), setting `owner := some r`. -/
  | armWatch (s : ReactorState) (r : RingId) (fd : Nat)
      (hfd : fd < MAX_FD)
      (hgen : s.ringGen r + 1 < MAX_GEN) :
      ReactorStep s { s with
        ringGen := upd s.ringGen r (s.ringGen r + 1)
        slots := upd s.slots fd {
          owner := some r
          gen := s.ringGen r + 1
          slotWord := 0
          watchToken := some (mkToken (s.ringGen r + 1) fd) } }
  /-- Register a waiter `(actor, fd, backend, deadline)` in the shard waiter list
      and (if timed) push `(actor, deadline)` into `timerHeap`. -/
  | addWaiter (s : ReactorState) (w : Waiter) (hfd : w.fd < MAX_FD) :
      ReactorStep s { s with
        waiters := w :: s.waiters
        timerHeap := match w.deadline with
          | some dl => heapPush ⟨w.actor, dl⟩ s.timerHeap
          | none => s.timerHeap }
  /-- Mark TCP handle closing (`CLOSING_BIT = 2097152`) after `shutdown(fd, SHUT_RDWR)`
      (`src/xa_acr_reactor_net.aln`). -/
  | markClosing (s : ReactorState) (fd : Nat) :
      ReactorStep s { s with
        slots := upd s.slots fd {
          (s.slots fd) with slotWord := setClosingBit (s.slots fd).slotWord } }
  /-- `rt_acr_reactor_del_fd` (`src/xa_acr_reactor.aln:2029-2066`):
      keeps the slot's `gen` UNCHANGED (`:2041-2045`), clears `owner` (`:2061-2062`)
      and `watchToken` (`rt_acr_uring_forget_locked` at `:2037-2039`), does NOT advance
      `ringGen`, and drains waiters on `fd`. -/
  | delFd (s : ReactorState) (fd : Nat) (hfd : fd < MAX_FD) :
      ReactorStep s { s with
        slots := upd s.slots fd {
          (s.slots fd) with owner := none, slotWord := 0, watchToken := none }
        waiters := s.waiters.filter (fun w => !isFdWaiter fd w)
        timerHeap := removeWaitersFromHeap (s.waiters.filter (isFdWaiter fd)) s.timerHeap
        woken := s.woken ++ wakeWaiters (s.waiters.filter (isFdWaiter fd)) }
  /-- Harvest a matching CQE `(r, fd, tok, hasMore)` (`rt_acr_uring_harvest_locked:893-915`):
      requires BOTH `slot.owner == some r` AND `slot.watchToken == some tok`. -/
  | harvestCqeMatch (s : ReactorState) (r : RingId) (fd tok : Nat) (hasMore : Bool)
      (hfd : fd < MAX_FD)
      (hmatch : cqeMatches s r fd tok) :
      ReactorStep s { s with
        slots := upd s.slots fd {
          (s.slots fd) with
          watchToken := if hasMore then (s.slots fd).watchToken else none }
        waiters := s.waiters.filter (fun w => !isUringFdWaiter fd w)
        timerHeap := removeWaitersFromHeap (s.waiters.filter (isUringFdWaiter fd)) s.timerHeap
        woken := s.woken ++ wakeWaiters (s.waiters.filter (isUringFdWaiter fd)) }
  /-- Reject a stale CQE whose `(ring, token)` fails `cqeMatches`: no waiter is woken. -/
  | harvestCqeStale (s : ReactorState) (r : RingId) (fd tok : Nat)
      (hfd : fd < MAX_FD)
      (hmismatch : ¬ cqeMatches s r fd tok) :
      ReactorStep s s
  /-- Live `io_uring -> epoll` migration (`rt_acr_uring_migrate_locked:828-857`):
      disposes ring `r` (clearing `watchToken` on all slots owned by `r`) and
      executes the per-waiter `migrateWaiters` loop over `s.waiters` and `s.timerHeap`. -/
  | migrateToEpoll (s : ReactorState) (r : RingId) (epollLink : Waiter → Nat) :
      ReactorStep s { s with
        slots := fun fd =>
          if (s.slots fd).owner = some r then { (s.slots fd) with watchToken := none }
          else s.slots fd
        waiters := (migrateWaiters epollLink s.waiters s.timerHeap s.wokenWithErr).waiters
        timerHeap := (migrateWaiters epollLink s.waiters s.timerHeap s.wokenWithErr).timerHeap
        wokenWithErr := (migrateWaiters epollLink s.waiters s.timerHeap s.wokenWithErr).wokenWithErr }

inductive ReactorReachable : ReactorState → Prop where
  | init (s : ReactorState) (h : ReactorInit s) : ReactorReachable s
  | step (s t : ReactorState) (hr : ReactorReachable s) (hst : ReactorStep s t) :
      ReactorReachable t

structure ReactorInv (s : ReactorState) : Prop where
  ringGenBound : ∀ r, s.ringGen r < MAX_GEN
  slotGenLeRing : ∀ fd r, (s.slots fd).owner = some r → (s.slots fd).gen ≤ s.ringGen r
  tokenMatchesSlot : ∀ fd tok, (s.slots fd).watchToken = some tok →
    fd < MAX_FD ∧ ∃ r, (s.slots fd).owner = some r ∧
      tok = mkToken (s.slots fd).gen fd ∧ (s.slots fd).gen ≤ s.ringGen r
  heapSynced : HeapSynced s.waiters s.timerHeap

private def SlotOk (rg : RingId -> Nat) (x : Nat) (sl : FdSlot) : Prop :=
  (forall r, sl.owner = some r -> sl.gen <= rg r) /\ (forall tok, sl.watchToken = some tok ->
    x < MAX_FD /\ exists r, sl.owner = some r /\ tok = mkToken sl.gen x /\ sl.gen <= rg r)

private theorem slotOk_mono {rg rg' : RingId -> Nat} {x : Nat} {sl : FdSlot} (h : SlotOk rg x sl)
    (hle : forall r, rg r <= rg' r) : SlotOk rg' x sl :=
  .intro (fun r ho => Nat.le_trans (h.1 r ho) (hle r)) fun tok ht => (h.2 tok ht).imp_right fun h =>
    h.imp fun r h => .intro h.1 (.intro h.2.1 (Nat.le_trans h.2.2 (hle r)))

private theorem inv_of {s : ReactorState} (hb : forall r, s.ringGen r < MAX_GEN)
    (hs : forall x, SlotOk s.ringGen x (s.slots x)) (hh : HeapSynced s.waiters s.timerHeap) : ReactorInv s :=
  .mk hb (fun x => (hs x).1) (fun x => (hs x).2) hh

theorem reactor_init_inv {s : ReactorState} (h : ReactorInit s) : ReactorInv s := by
  refine .mk (fun r => by rw [h.1 r]; decide) (fun fd r ho => by simp [h.2.1 fd] at ho)
    (fun fd tok ht => by simp [h.2.1 fd] at ht) fun e => by simp [h.2.2.1, h.2.2.2.1, timedEntries, countList]

theorem reactor_step_inv {s s' : ReactorState} (hi : ReactorInv s) (hst : ReactorStep s s') :
    ReactorInv s' := by
  have ok : forall x, SlotOk s.ringGen x (s.slots x) := fun x => .intro (hi.slotGenLeRing x) (hi.tokenMatchesSlot x)
  have none_ok : forall rg x (sl : FdSlot), sl.watchToken = none -> (forall r, sl.owner = some r -> sl.gen <= rg r) ->
      SlotOk rg x sl := fun _ _ _ ht ho => .intro ho fun _ h => by rw [ht] at h; cases h
  cases hst with
  | armWatch r fd hfd hgen =>
    have hle : forall r', s.ringGen r' <= upd s.ringGen r (s.ringGen r + 1) r' := fun r' =>
      upd_cases (P := fun v => s.ringGen r' <= v) r' (fun h => by rw [h]; omega) fun _ => Nat.le_refl _
    refine inv_of (fun r' => upd_cases (P := fun v => v < MAX_GEN) r' (fun _ => hgen) fun _ => hi.ringGenBound r')
      (fun x => upd_cases (P := SlotOk _ x) x (fun h => ?_) fun _ => slotOk_mono (ok x) hle) hi.heapSynced
    rw [h]
    refine .intro (fun r' ho => ?_) fun tok ht => ?_
    . cases ho; simp
    . cases ht; exact .intro hfd (.intro r (.intro rfl (.intro rfl (by simp))))
  | addWaiter w hfd =>
    refine .mk hi.ringGenBound hi.slotGenLeRing hi.tokenMatchesSlot fun e => ?_
    have := hi.heapSynced e
    cases hdl : w.deadline <;> simp [hdl, timedEntries, countList, heapPush, this]
  | markClosing fd =>
    exact inv_of hi.ringGenBound (fun x => upd_cases (P := SlotOk _ x) x (fun h => by rw [h]; exact ok fd)
      fun _ => ok x) hi.heapSynced
  | delFd fd hfd =>
    exact inv_of hi.ringGenBound (fun x => upd_cases (P := SlotOk _ x) x
      (fun _ => none_ok _ _ _ rfl fun _ h => by cases h) fun _ => ok x) (heapSynced_after_drain _ hi.heapSynced)
  | harvestCqeMatch r fd tok hasMore hfd hmatch =>
    refine inv_of hi.ringGenBound (fun x => upd_cases (P := SlotOk _ x) x (fun h => ?_) fun _ => ok x)
      (heapSynced_after_drain _ hi.heapSynced)
    rw [h]; cases hasMore
    . exact none_ok _ _ _ rfl (ok fd).1
    . exact ok fd
  | harvestCqeStale r fd tok hfd hmismatch => exact hi
  | migrateToEpoll r epollLink =>
    refine inv_of hi.ringGenBound (fun x => ?_)
      (migration_heap_synced epollLink s.waiters s.timerHeap s.wokenWithErr hi.heapSynced)
    dsimp only
    split
    . exact none_ok _ _ _ rfl (ok x).1
    . exact ok x

theorem reactor_reachable_inv {s : ReactorState} (hr : ReactorReachable s) : ReactorInv s := by
  induction hr with
  | init _ h => exact reactor_init_inv h
  | step _ _ _ hst ih => exact reactor_step_inv ih hst

private theorem tok_facts {s : ReactorState} (hr : ReactorReachable s) {fd tok : Nat}
    (htok : (s.slots fd).watchToken = some tok) :
    (s.slots fd).gen < MAX_GEN /\ fd < 131071 /\ tok = mkToken (s.slots fd).gen fd := by
  have hi := reactor_reachable_inv hr
  have h := hi.tokenMatchesSlot fd tok htok
  cases h.2; rename_i r hr'
  have := h.1; unfold MAX_FD at this
  exact .intro (Nat.lt_of_le_of_lt hr'.2.2 (hi.ringGenBound r)) (.intro (by omega) hr'.2.1)

/-- Pillar 4 Theorem (M3): every reachable `watchToken` stays strictly below `2^64`. -/
theorem reachable_tokens_bounded {s : ReactorState} (hr : ReactorReachable s)
    {fd tok : Nat} (htok : (s.slots fd).watchToken = some tok) :
    tok < U64_LIMIT := by
  have h := tok_facts hr htok
  rw [h.2.2]; exact (mkToken_bounded_inj h.1 h.1 h.2.1 h.2.1).1

/-- Wave 11C (review finding L1): every reachable `watchToken` stays strictly below `2^60`, so it
    never carries a completion kind tag in bits 60..62 nor the bit-63 cancel sign. -/
theorem reachable_tokens_below_kind_tags {s : ReactorState} (hr : ReactorReachable s)
    {fd tok : Nat} (htok : (s.slots fd).watchToken = some tok) :
    tok < KIND_TAG_FLOOR := by
  have h := tok_facts hr htok
  rw [h.2.2, KIND_TAG_FLOOR_eq]; exact (mkToken_lt_2pow60 h.1 h.2.1).1

/-- Pillar 4 Theorem (M2): a stale CQE from an old ring (rehomed or unowned FD)
    OR from an old generation on the same ring (`oldGen < slot.gen`) can NEVER
    match `cqeMatches` and can NEVER wake a waiter on a rehomed or reused FD. -/
theorem stale_cqe_rejected_on_rehome_or_reuse {s : ReactorState} (hr : ReactorReachable s)
    {r : RingId} {fd : Nat} :
    (∀ tok, (s.slots fd).owner ≠ some r → ¬ cqeMatches s r fd tok) ∧
    (∀ oldGen, oldGen < (s.slots fd).gen → ¬ cqeMatches s r fd (mkToken oldGen fd)) := by
  refine .intro (fun tok hne h => hne h.1) fun oldGen hlt h => ?_
  have h2 := tok_facts hr h.2
  have := ((mkToken_bounded_inj (Nat.lt_trans hlt h2.1) h2.1 h2.2.1 h2.2.1).2 h2.2.2).1
  omega

/-- End-to-end reuse & cross-ring rehome witness:
    after `armWatch` on `r1` at `g1 = ringGen r1 + 1`, `delFd` keeps `slot.gen = g1`
    unchanged and clears `owner`/`watchToken`; then:
    1. Re-arming on the SAME ring `r1` advances `ringGen r1` to `g1 + 1`, rejecting
       stale CQE `(r1, mkToken g1 fd)`.
    2. Re-arming on a DIFFERENT ring `r2 ≠ r1` rejects stale CQE `(r1, mkToken g1 fd)`
       via the `owner` check even if `r2` happens to issue the exact same generation `g1`. -/
theorem delFd_then_rehome_or_reuse_rejects_stale_cqe {s0 : ReactorState}
    (hr0 : ReactorReachable s0) {r1 r2 : RingId} {fd : Nat}
    (hne : r2 ≠ r1) (hfd : fd < MAX_FD)
    (hgen1 : s0.ringGen r1 + 2 < MAX_GEN) (hgen2 : s0.ringGen r2 + 1 < MAX_GEN) :
    ∃ s1 s2 sSame sRehome,
      ReactorStep s0 s1 ∧ ReactorStep s1 s2 ∧
      ReactorStep s2 sSame ∧ ReactorStep s2 sRehome ∧
      (s2.slots fd).gen = s0.ringGen r1 + 1 ∧
      cqeMatches s1 r1 fd (mkToken (s0.ringGen r1 + 1) fd) ∧
      ¬ cqeMatches sSame r1 fd (mkToken (s0.ringGen r1 + 1) fd) ∧
      ¬ cqeMatches sRehome r1 fd (mkToken (s0.ringGen r1 + 1) fd) := by
  have _ := hr0
  refine .intro _ (.intro _ (.intro _ (.intro _ (.intro (.armWatch s0 r1 fd hfd (by omega)) (.intro (.delFd _ fd hfd)
    (.intro (.armWatch _ r1 fd hfd ?_) (.intro (.armWatch _ r2 fd hfd ?_) ?_)))))))
  all_goals simp [cqeMatches, mkToken, hne]
  all_goals omega

/-- Pillar 4 Theorem (L1): state-transition connection between `ReactorStep.markClosing`
    and `classifyRead`. Setting bit `2097152` via `markClosing` forces a 0-byte read
    to return `ReadOutcome.closed`, while a fresh open watch (`armWatch`) maps a
    0-byte read to `ReadOutcome.eof`. -/
theorem close_then_zero_read_is_closed (s : ReactorState) (fd : Nat) :
    (∀ s', s' = { s with slots := upd s.slots fd { (s.slots fd) with slotWord := setClosingBit (s.slots fd).slotWord } } →
      ReactorStep s s' ∧ classifyRead 0 (s'.slots fd).slotWord = .closed) ∧
    (∀ r s', fd < MAX_FD → s.ringGen r + 1 < MAX_GEN →
      s' = { s with
        ringGen := upd s.ringGen r (s.ringGen r + 1)
        slots := upd s.slots fd {
          owner := some r, gen := s.ringGen r + 1, slotWord := 0,
          watchToken := some (mkToken (s.ringGen r + 1) fd) } } →
      ReactorStep s s' ∧ classifyRead 0 (s'.slots fd).slotWord = .eof) := by
  refine .intro (fun s' hs' => ?_) fun r s' hfd hgen hs' => ?_ <;> subst hs'
  . exact .intro (.markClosing s fd) (by simp [classifyRead, isClosingBit_setClosingBit])
  . exact .intro (.armWatch s r fd hfd hgen) (by simp [classifyRead, isClosingBit, CLOSING_BIT])

/-- Pillar 4 Theorem (H1.4): state-transition theorem connecting `ReactorStep.migrateToEpoll`
    to `migration_no_dropped_waiters`, `migration_clears_uring_waiters`, and
    `migration_deadline_preservation` on any reachable `ReactorState`. -/
theorem migrateToEpoll_sound {s : ReactorState} (hr : ReactorReachable s)
    (r : RingId) (epollLink : Waiter → Nat) :
    let res := migrateWaiters epollLink s.waiters s.timerHeap s.wokenWithErr
    let s' : ReactorState := { s with
      slots := fun fd =>
        if (s.slots fd).owner = some r then { (s.slots fd) with watchToken := none }
        else s.slots fd
      waiters := res.waiters
      timerHeap := res.timerHeap
      wokenWithErr := res.wokenWithErr }
    ReactorStep s s' ∧
    (∀ w ∈ s'.waiters, w.backend = .epoll) ∧
    HeapSynced s'.waiters s'.timerHeap ∧
    (∀ w ∈ s.waiters,
      ({ w with backend := .epoll } ∈ s'.waiters ∧
        ∀ dl, w.deadline = some dl → ⟨w.actor, dl⟩ ∈ s'.timerHeap) ∨
      (w.backend = .uring ∧ epollLink w ≠ 0 ∧ (w.actor, epollLink w) ∈ s'.wokenWithErr)) := by
  have hsync := (reactor_reachable_inv hr).heapSynced
  refine ⟨.migrateToEpoll s r epollLink,
    migration_clears_uring_waiters epollLink s.waiters s.timerHeap s.wokenWithErr,
    migration_heap_synced epollLink s.waiters s.timerHeap s.wokenWithErr hsync,
    fun w hw => migration_no_dropped_waiters epollLink s.waiters s.timerHeap s.wokenWithErr hsync hw⟩

end ReactorUring

/-! =========================================================================
    Axiom Audit (only standard Lean core axioms: propext, Quot.sound, Classical.choice)
    ========================================================================= -/
#print axioms DekkerRunnext.reachable_inv
#print axioms DekkerRunnext.dekker_no_stranded_actor
#print axioms DekkerRunnext.dekker_zero_nappers_must_signal
#print axioms DekkerRunnext.dekker_both_outcomes_reachable
#print axioms DekkerRunnext.broken_no_fence_counterexample
#print axioms DirectSlot.runtimeHasRoom_iff_exact
#print axioms DirectSlot.reachable_inv
#print axioms DirectSlot.direct_slot_fifo_equivalence
#print axioms DirectSlot.direct_slot_trace_fifo
#print axioms DirectSlot.direct_slot_gc_safe
#print axioms DirectSlot.direct_slot_exact_mbox_bound
#print axioms DirectSlot.direct_slot_signal_never_dropped_at_cap
#print axioms DirectSlot.direct_slot_data_rejected_at_cap
#print axioms DirectSlot.direct_slot_packed_len_conservation
#print axioms DirectSlot.direct_slot_recv_classify_and_mode5_sound
#print axioms KillAndDestCache.kill_reachable_inv
#print axioms KillAndDestCache.kill_under_mlk_no_lost_kill
#print axioms KillAndDestCache.kill_both_interleavings_reachable
#print axioms KillAndDestCache.dest_cache_refcount_conservation
#print axioms KillAndDestCache.dest_cache_pinned_pos
#print axioms ReactorUring.mkToken_bounded_inj
#print axioms ReactorUring.MAX_GEN_eq
#print axioms ReactorUring.KIND_TAG_FLOOR_eq
#print axioms ReactorUring.mkToken_lt_2pow60
#print axioms ReactorUring.mkToken_cap_tight
#print axioms ReactorUring.reachable_tokens_below_kind_tags
#print axioms ReactorUring.migration_clears_uring_waiters
#print axioms ReactorUring.migration_heap_synced
#print axioms ReactorUring.migration_deadline_preservation
#print axioms ReactorUring.migration_no_dropped_waiters
#print axioms ReactorUring.reactor_reachable_inv
#print axioms ReactorUring.reachable_tokens_bounded
#print axioms ReactorUring.stale_cqe_rejected_on_rehome_or_reuse
#print axioms ReactorUring.delFd_then_rehome_or_reuse_rejects_stale_cqe
#print axioms ReactorUring.close_then_zero_read_is_closed
#print axioms ReactorUring.migrateToEpoll_sound
#print axioms upd_same
#print axioms upd_other
#print axioms DekkerRunnext.init_inv
#print axioms DekkerRunnext.step_inv
#print axioms DirectSlot.init_inv
#print axioms DirectSlot.step_inv
#print axioms KillAndDestCache.kill_init_inv
#print axioms KillAndDestCache.kill_step_inv
#print axioms KillAndDestCache.countPins_zero
#print axioms KillAndDestCache.countPins_upd_go
#print axioms KillAndDestCache.countPins_upd
#print axioms KillAndDestCache.countPins_pos_of_eq
#print axioms KillAndDestCache.cache_init_inv
#print axioms KillAndDestCache.cache_step_inv
#print axioms ReactorUring.isClosingBit_setClosingBit
#print axioms ReactorUring.countList_append
#print axioms ReactorUring.countList_reverse
#print axioms ReactorUring.mem_of_countList_pos
#print axioms ReactorUring.countList_pos_of_mem
#print axioms ReactorUring.countList_heapRemove_same
#print axioms ReactorUring.countList_heapRemove_other
#print axioms ReactorUring.countList_heapPush_same
#print axioms ReactorUring.countList_heapPush_other
#print axioms ReactorUring.timedEntries_append
#print axioms ReactorUring.countList_timedEntries_reverse
#print axioms ReactorUring.mem_timedEntries_of_mem
#print axioms ReactorUring.migrateLoop_clears_uring
#print axioms ReactorUring.migrateLoop_heapSynced
#print axioms ReactorUring.migrateLoop_preserves_kept
#print axioms ReactorUring.migrateLoop_preserves_errs
#print axioms ReactorUring.migrateLoop_no_dropped
#print axioms ReactorUring.countList_removeWaitersFromHeap
#print axioms ReactorUring.countList_timedEntries_filter_partition
#print axioms ReactorUring.heapSynced_after_drain
#print axioms ReactorUring.reactor_init_inv
#print axioms ReactorUring.reactor_step_inv

end DirectHandoff
