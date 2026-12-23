/- Wave 12F ACR dirty I/O offload formal verification (Proof #13): stack-pinned job lifetime and
   off-heap detachment, the `fd-flock` fast path and `(st_dev, st_ino)` fd-reuse guard, and the
   Wave 12A exclusive deferred-retry scheduler of the slow dirty lane.
   Dependency-free Lean 4 (core Init only, no imports, no Lake, no Mathlib). 0 sorry, 0 axiom,
   0 admit, 0 native_decide, 0 partial, 0 unsafe.

   Sources modeled (`origin/main` after Wave 12A/12B/12C, `ac3869c3b`). Bare `:line` citations
   refer to this snapshot; fully qualified body citations refer to the current source:
   - `src/xa_acr_dirty_io.aln`: job layout (:249-273), `acr_dio_retry_owner` word (:81-83),
     `rt_acr_io_read_file` (:314, detach/free pattern), `rt_acr_dio_fd_job` (:1079),
     `rt_acr_io_fd_flock` (:1100), `rt_acr_io_fd_fsync_dir` (:1126).
   - `src/xa_acr_dirty_io_pool.aln`: `rt_acr_dio_detach_cstr` (:19), `rt_acr_dio_detach_bytes` (:41),
     `rt_acr_dio_free_buf` (:55), `rt_acr_dio_publish_child` (:959), `rt_acr_dio_cancelled` (:972),
     `rt_acr_dio_unpublish_child` (:979), `rt_acr_dio_flock_identity` (:1930),
     `rt_acr_dio_flock_wait` (:1949), `rt_acr_dio_exec_fd` (:1976), `rt_acr_dio_op_is_fast` (:2010),
     `rt_acr_dio_maybe_grow` (:2067), `rt_acr_dio_blocked_maybe_grow` (:2092),
     `rt_acr_dio_job_blocking` (:2138), `rt_acr_dio_cancel_job` (:2148),
     `rt_acr_dio_append_locked` (:2189), `rt_acr_dio_unlink_locked` (:2199),
     `rt_acr_dio_retry_head_locked` (:2207), `rt_acr_dio_defer_flock` (:2221),
     `rt_acr_dio_worker_loop` (:2251; ownership at :2281-2291, ready scan at :2292-2302, handoff at
     :2303-2313, retry pick and timer at :2314-2333, `FUTEX_WAKE` at :2340, stop exit at :2344,
     job+120 `-1` at :2353, defer at :2359-2363, done at :2366-2369), `rt_acr_dio_enqueue` (:2439),
     `rt_acr_dio_submit_and_wait` (:2455).
   - `src/xa_acr_links.aln`: `rt_acr_otp_force_exit` (:115; `act+192 = 2` at :129, TC+122984
     child kill at :135-141).
   - `src/xa_acr_runtime_sched.aln`: `rt_acr_park_wait_io` (:1206), `rt_acr_wake_from_io` (:1225).
   - `src/xa_acr_compile.aln`: `rt_acr_lib_bump_wake` (:606), `rt_acr_lib_wake_all` (:621),
     `rt_acr_lib_stop_threads` (:670).

   What is proved:
   1. `OffHeapJobLifecycle`: one stack-pinned `AcrDioJob` between its green actor and the dirty
      workers. Zero UAF: while the job is queued, executing or deferred, its frame is live, the actor
      is in its `job+120 != 1` loop or parked in `ST_WAITING_IO`, and `TC+122984` names it
      (`zero_uaf`, `waiting_frame_live`); a forced exit marks the actor but never reclaims a parked
      one (`killed_waiting_keeps_frame`); the actor leaves `ST_WAITING_IO` only through the wake that
      follows `job+120 = 1` (`leave_waiting_only_deliver`); no worker step is enabled once
      `job+120 = 1` or after a defer (`done_disables_worker`, `defer_releases_worker`); the `-1`
      requeue/running sentinel is disjoint from completion and from the child-PID kill test
      (`sentinels_disjoint`, `requeued_never_killed`, `kill_only_child`); detached buffers are
      off-heap, and every mapped copy is unmapped on return (`no_heap_args`, `returned_no_leak`,
      `free_pairs_detach`). Mutation: reclaiming a parked actor on kill breaks `ZeroUafInv`
      (`reclaimWaiting_breaks_zero_uaf`), while the faithful runtime keeps the frame.
   2. `FlockGuardAndParity`: `rt_acr_io_fd_flock` sends native main, `LOCK_UN`, explicit
      `LOCK_NB`, non-fixnum and invalid ops to stock `rt_b_fd_flock` unchanged (`bypass_exact`),
      and a green `LOCK_SH`/`LOCK_EX` offloads iff its `op | LOCK_NB` probe returns `-EWOULDBLOCK`
      (`offload_iff_ewouldblock`) with a nonblocking op (`offload_args`). Every `flock` call of
      `rt_acr_dio_flock_wait` targets the post-probe `(st_dev, st_ino)` snapshot
      (`flockWait_calls_snapshot`, `retries_all_snapshot`), a reused or closed fd seen by the
      re-check returns `-EBADF` without a call (`flockWait_reuse_ebadf`), cancellation returns `-ECANCELED` and no call is ever
      `LOCK_UN` (`flockWait_cancel`, `flockWait_never_unlock`). Mutation: skipping the identity check
      locks an unrelated inode (`noIdentity_locks_unrelated`).
   3. `ExclusiveRetryScheduler`: `n` slow-lane workers running the locked section of
      `rt_acr_dio_worker_loop` atomically, with the ready FIFO, the 5 ms and 25 ms deferred FIFOs,
      `acr_dio_retry_owner`, `acr_dio_queued`, `acr_dio_deferred`, the `acr_dio_q_futex` value and
      wait queue, blocking jobs and `acr_lib_stopping`. One inductive invariant (`reachable_inv`):
      at most one worker drains or arms the retry timer (`retry_exclusive`), the timer is at most
      5 ms (`retry_timer_bounded`), a non-owner never reads or pops the FIFOs
      (`nonowner_ignores_fifos`, `nonowner_never_pops`), deferred work is never stranded
      (`no_lost_ownership`, `never_stranded`), both FIFOs stay deadline-sorted and the counters are
      exact (`fifos_sorted`, `retry_head_earliest`, `deferred_conserved`, `queued_ready_only`), and a
      stopped pool exits only with no deferred job and no token (`all_exited_clean`). Mutations:
      without `retry_owner` two workers drain or arm timers at once (`wit_noOwner_two_drainers`,
      `wit_noOwner_two_timers`); clearing the owner on a ready-job handoff without the wake strands
      a deferred flock (`wit_noWake_strands`).
   4. Concrete kernel-reduced traces (`decide`) from the initial states, lifted to reachable states
      where it matters (`trace_*`, `wit_*` in Section 4).

   Modeling boundaries (see `bench/verify/acr/README.md`):
   - Atomic steps. Each locked section (one pass of the worker loop under `acr_dio_q_lock`, a defer
     under it, an enqueue under it) is one step; the unlock-to-`FUTEX_WAIT` gap is modeled
     (`preWait`), interleavings inside other routines and weak-memory effects are not.
   - Futex semantics: `FUTEX_WAIT` returns at once on a stale snapshot, otherwise the worker sleeps
     in the kernel until a `FUTEX_WAKE` picks it or its timeout fires; spurious wakeups are not
     modeled (they only help progress). `FUTEX_WAKE(1)` wakes one waiter if any.
   - One job per actor trace in Section 1; job contents, syscall results and the actual file data
     are abstract. Section 2 abstracts `rt_b_fd_flock` as a function on tagged words and the kernel
     as an environment of `fstat`/`flock` results per retry.
   - The `(st_dev, st_ino)` guard is modeled per loop iteration: the `fstat` re-check and the
     `flock` of one iteration see the same open file, and the capture sees the file the probe saw.
     A close-and-reuse inside either window, or a reopen of the same inode, is outside the model
     (the runtime cannot detect it either; see `docs/ACR.md`).
   - Section 3 fixes the worker count `n` (growth is the pure `blockedGrow`/`readyGrow` model),
     ignores the blocking-class cap skip and the cancelled-job fast path of the ready scan, and
     takes the clock as a monotone natural (the `rt_acr_now_ns` error path is not modeled). -/

/-- Point update on a function (shared by the state machines). -/
def upd {α : Type} {β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- Reading the updated point returns the new value. -/
theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

/-- Reading any other point returns the old value. -/
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by
  simp [upd, h]

/-! ============================================================================
    Section 1: Stack-pinned job lifetime, off-heap detachment and kill cancellation
    (`OffHeapJobLifecycle`)
    ============================================================================ -/

namespace OffHeapJobLifecycle

/-- Actor phase around one dirty job: user code before submission, the `job+120 != 1` caller loop of
    `rt_acr_dio_submit_and_wait` (`src/xa_acr_dirty_io_pool.aln:2417`), parked in `ST_WAITING_IO`
    (`rt_acr_park_wait_io` state 5), returned from the wrapper, or (mutation only) torn down. -/
inductive APh where
  | user
  | loop
  | waiting
  | returned
  | exited
  deriving DecidableEq, Repr

/-- Owner of the job bytes: not yet submitted, the ready FIFO, a dirty worker `w`, a deferred-flock FIFO,
    or handed back to the actor by `job+120 = 1`. -/
inductive JLoc where
  | none
  | ready
  | worker (w : Nat)
  | deferred
  | handed
  deriving DecidableEq, Repr

/-- Detached path or data copy of the wrapper: none, the caller-pinned stack scratch, a live `mmap`, or a
    mapping already released by `rt_acr_dio_free_buf`. -/
inductive Buf where
  | none
  | stack
  | mmap
  | freed
  deriving DecidableEq, Repr

/-- Kind of pointer a job argument carries: a scalar, a detached off-heap copy, or a per-actor heap
    pointer (which no wrapper passes). -/
inductive Arg where
  | scalar
  | detached
  | heap
  deriving DecidableEq, Repr

/-- Lifecycle state: actor phase, the `job+120` word, the job owner, the `TC+122984` slot, `act+192 = 2`,
    the `act+216` token, frame liveness, the detached buffer, the job arguments, the ghost child PID, the
    owed `rt_acr_wake_from_io`, the `SIGKILL` log and the `rt_acr_dio_cancel_job` flag. -/
structure St where
  act : APh
  done : Int
  loc : JLoc
  tcSlot : Bool
  killed : Bool
  token : Bool
  frame : Bool
  buf : Buf
  args : List Arg
  child : Option Int
  wakeOwed : Bool
  killLog : List Int
  cancelled : Bool
  deriving DecidableEq, Repr

/-- Initial state: running user code in a live frame, no job submitted. -/
def St.init : St := ⟨.user, 0, .none, false, false, false, true, .none, [.scalar], none, false, [], false⟩

/-- The faithful runtime and the mutation that lets a forced exit reclaim a parked actor. -/
inductive Mut where
  | faithful
  | reclaimWaiting
  deriving DecidableEq, Repr

/-- Every actor, worker and killer transition of one job. -/
inductive Act where
  | detach (big : Bool)
  | submit
  | consume
  | park
  | pick (w : Nat)
  | pickCancel (w : Nat)
  | defer (w : Nat)
  | pickDeferred (w : Nat)
  | pubChild (w : Nat) (pid : Int)
  | unpubChild (w : Nat)
  | complete (w : Nat)
  | deliver
  | forceExit
  | ret
  deriving DecidableEq, Repr

/-- `target+88 != 0`: the actor is live (force exit is a no-op otherwise). -/
def live (a : APh) : Bool :=
  match a with
  | .user => true
  | .loop => true
  | .waiting => true
  | _ => false

/-- Executable transition function (`none`: not enabled). `submit` is the prologue of
    `rt_acr_dio_submit_and_wait` (`:2455-2476`), `pick`/`pickDeferred` the `store-rel job+120 -1` of the
    worker loop (`:2353`), `pubChild`/`unpubChild` `rt_acr_dio_publish_child` and
    `rt_acr_dio_unpublish_child` (`:959`, `:979`), `complete` the `store-rel job+120 1` (`:2367`),
    `deliver` `rt_acr_wake_from_io`, `forceExit` `rt_acr_otp_force_exit`, and `ret` the TC unpublish,
    `rt_acr_dio_free_buf` and frame pop. -/
def exec (m : Mut) (s : St) : Act → Option St
  | .detach big =>
    if s.act = .user ∧ s.loc = .none ∧ s.buf = .none then
      some { s with buf := if big then .mmap else .stack, args := [.detached] }
    else none
  | .submit =>
    if s.act = .user ∧ s.loc = .none then
      some { s with done := 0, token := false, tcSlot := true, loc := .ready, act := .loop }
    else none
  | .consume => if s.act = .loop ∧ s.token = true then some { s with token := false } else none
  | .park =>
    if s.act = .loop ∧ s.done ≠ 1 ∧ s.token = false then some { s with act := .waiting } else none
  | .pick w => if s.loc = .ready then some { s with loc := .worker w, done := -1 } else none
  | .pickCancel w =>
    if s.loc = .ready ∧ s.killed = true then some { s with loc := .worker w, done := -1, cancelled := true }
    else none
  | .defer w =>
    if s.loc = .worker w ∧ s.done = -1 ∧ s.cancelled = false then some { s with loc := .deferred } else none
  | .pickDeferred w => if s.loc = .deferred then some { s with loc := .worker w, done := -1 } else none
  | .pubChild w pid =>
    if s.loc = .worker w ∧ 1 < pid ∧ s.child = none ∧ s.cancelled = false then
      some { s with done := pid, child := some pid,
                    killLog := if s.killed = true then pid :: s.killLog else s.killLog }
    else none
  | .unpubChild w =>
    if s.loc = .worker w ∧ 1 < s.done then some { s with done := -1, child := none } else none
  | .complete w =>
    if s.loc = .worker w ∧ s.done = -1 then some { s with done := 1, loc := .handed, wakeOwed := true }
    else none
  | .deliver =>
    if s.wakeOwed = true then
      some { s with token := true, wakeOwed := false, act := if s.act = .waiting then .loop else s.act }
    else none
  | .forceExit =>
    if live s.act = true then
      let s1 := { s with killed := true,
                         killLog := if s.tcSlot = true ∧ 1 < s.done then s.done :: s.killLog else s.killLog }
      if m = .reclaimWaiting ∧ s.act = .waiting then
        some { s1 with act := .exited, frame := false, tcSlot := false }
      else some s1
    else none
  | .ret =>
    if s.act = .loop ∧ s.done = 1 then
      some { s with act := .returned, tcSlot := false, frame := false,
                    buf := if s.buf = .mmap then .freed else s.buf }
    else none

/-- One enabled step. -/
def Step (m : Mut) (s s' : St) : Prop := ∃ a, exec m s a = some s'

/-- States reachable from `St.init`. -/
inductive Reachable (m : Mut) : St → Prop where
  | init : Reachable m St.init
  | step {s s' : St} : Reachable m s → Step m s s' → Reachable m s'

/-- Run a list of actions, failing if any is not enabled. -/
def run (m : Mut) : St → List Act → Option St
  | s, [] => some s
  | s, a :: as => match exec m s a with
    | some s' => run m s' as
    | none => none

/-- The job is still owned by the dirty pool (queued, executing or deferred). -/
def InFlight : JLoc → Prop
  | .ready => True
  | .worker _ => True
  | .deferred => True
  | _ => False

/-- Zero UAF: every in-flight job lives in a live stack frame. -/
def ZeroUafInv (s : St) : Prop := InFlight s.loc → s.frame = true

/-- Inductive invariant of the faithful lifecycle. -/
structure Inv (s : St) : Prop where
  inflight : InFlight s.loc → s.frame = true ∧ s.done ≠ 1 ∧ (s.act = .loop ∨ s.act = .waiting) ∧ s.tcSlot = true
  handed : s.loc = .handed ↔ s.done = 1
  none0 : s.loc = .none → s.done = 0 ∧ s.tcSlot = false ∧ s.wakeOwed = false ∧ s.act = .user
  user : s.act = .user → s.loc = .none
  child : 1 < s.done → (∃ w, s.loc = .worker w) ∧ s.child = some s.done
  waiting : s.act = .waiting → s.loc ≠ .none ∧ s.frame = true ∧ s.tcSlot = true
  loop : s.act = .loop → s.frame = true ∧ s.tcSlot = true ∧ s.loc ≠ .none
  returned : s.act = .returned → s.frame = false ∧ s.tcSlot = false ∧ s.buf ≠ .mmap ∧ s.loc = .handed
  notExited : s.act ≠ .exited
  tc : s.tcSlot = true → s.frame = true
  mmap : s.buf = .mmap → s.frame = true
  args : ∀ a ∈ s.args, a ≠ .heap
  kills : ∀ p ∈ s.killLog, 1 < p
  owed : s.wakeOwed = true → s.done = 1
  cancel : s.cancelled = true → s.killed = true
  frame : s.frame = false → s.act = .returned

/-- The initial state satisfies `Inv`. -/
theorem inv_init : Inv St.init := by
  constructor <;> simp [St.init, InFlight]

/-- Every faithful step preserves `Inv`. -/
theorem inv_step {s s' : St} {a : Act} (hi : Inv s) (h : exec .faithful s a = some s') : Inv s' := by
  cases a
  case consume => simp only [exec] at h; split at h <;> cases h; exact { hi with }
  case forceExit =>
    simp only [exec] at h; split at h <;> simp at h; subst h
    refine { hi with kills := fun p hp => ?_, cancel := fun _ => rfl }
    split at hp <;> rename_i hc
    . exact (List.mem_cons.mp hp).elim (fun e => by rw [e]; exact hc.2) (hi.kills p)
    . exact hi.kills p hp
  case pubChild w pid =>
    cases hi; simp only [exec] at h; split at h <;> (try cases h)
    have : Not (pid = 1) := by omega
    cases hk : s.killed <;> simp_all [InFlight] <;> constructor <;> simp_all [InFlight]
  all_goals cases hi; simp only [exec] at h; split at h <;> (try cases h)
  case deliver => cases ha : s.act <;> simp_all [InFlight] <;> constructor <;> simp_all [InFlight]
  case ret => by_cases hb : s.buf = .mmap <;> simp_all [InFlight] <;> constructor <;> simp_all [InFlight]
  all_goals simp_all [InFlight] <;> constructor <;> simp_all [InFlight]

/-- Every reachable faithful state satisfies `Inv`. -/
theorem reachable_inv {s : St} (h : Reachable .faithful s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hst ih => obtain ⟨a, ha⟩ := hst; exact inv_step ih ha

/-- A successful `run` from a reachable state ends in a reachable state. -/
theorem run_reachable {m : Mut} {s : St} (hs : Reachable m s) :
    ∀ (acts : List Act) {s' : St}, run m s acts = some s' → Reachable m s' := by
  intro acts
  induction acts generalizing s with
  | nil => intro s' h; cases h; exact hs
  | cons a as ih =>
    intro s' h; simp only [run] at h; split at h <;>
      first | exact ih (Reachable.step hs (Exists.intro a (by assumption))) h | cases h

/-- Zero UAF: an in-flight job's frame is live in every reachable state. -/
theorem zero_uaf {s : St} (h : Reachable .faithful s) : ZeroUafInv s :=
  fun hf => ((reachable_inv h).inflight hf).1

/-- An in-flight job never shows `job+120 = 1`, so the caller loop cannot exit under a worker. -/
theorem inflight_not_done {s : St} (h : Reachable .faithful s) (hf : InFlight s.loc) : s.done ≠ 1 :=
  ((reachable_inv h).inflight hf).2.1

/-- An actor parked in `ST_WAITING_IO` keeps its frame and its `TC+122984` publication. -/
theorem waiting_frame_live {s : St} (h : Reachable .faithful s) (hw : s.act = .waiting) :
    s.frame = true ∧ s.tcSlot = true :=
  ((reachable_inv h).waiting hw).2

/-- `rt_acr_otp_force_exit` on a parked actor only marks `act+192 = 2`: the actor stays parked and keeps
    its frame (the dirty job still finishes first). -/
theorem killed_waiting_keeps_frame {s s' : St} (h : exec .faithful s .forceExit = some s')
    (hw : s.act = .waiting) : s'.act = .waiting ∧ s'.frame = s.frame ∧ s'.killed = true := by
  simp [exec, live, hw] at h; subst h; simp

/-- The only way out of `ST_WAITING_IO` is the wake that follows `job+120 = 1`. -/
theorem leave_waiting_only_deliver {s s' : St} {a : Act} (hr : Reachable .faithful s)
    (h : exec .faithful s a = some s') (hw : s.act = .waiting) (hw' : s'.act ≠ .waiting) :
    a = .deliver ∧ s.done = 1 := by
  have h14 := (reachable_inv hr).owed
  cases a <;> simp only [exec] at h <;> (try split at h) <;> (try cases h) <;> simp_all

/-- The wrapper returns (and pops the frame) only from the caller loop with `job+120 = 1`. -/
theorem ret_requires_done {m : Mut} {s s' : St} (h : exec m s .ret = some s') : s.done = 1 ∧ s.act = .loop := by
  simp only [exec] at h; split at h <;> simp_all

/-- After `job+120 = 1` no worker step that touches the job is enabled. -/
theorem done_disables_worker {s : St} (hr : Reachable .faithful s) (hd : s.done = 1) (w : Nat) (pid : Int) :
    exec .faithful s (.pick w) = none ∧ exec .faithful s (.pickCancel w) = none ∧
    exec .faithful s (.defer w) = none ∧ exec .faithful s (.pickDeferred w) = none ∧
    exec .faithful s (.pubChild w pid) = none ∧ exec .faithful s (.unpubChild w) = none ∧
    exec .faithful s (.complete w) = none := by
  have hl := (reachable_inv hr).handed.mpr hd
  simp [exec, hl, hd]

/-- After a successful defer the deferring worker can no longer complete, defer, publish or unpublish the
    job, and `job+120` stays `-1`. -/
theorem defer_releases_worker {m : Mut} {s s' : St} {w : Nat} (h : exec m s (.defer w) = some s') (v : Nat)
    (pid : Int) :
    exec m s' (.complete v) = none ∧ exec m s' (.defer v) = none ∧ exec m s' (.pubChild v pid) = none ∧
    exec m s' (.unpubChild v) = none ∧ s'.done = -1 := by
  simp only [exec] at h; split at h <;> cases h; rename_i hc; simp [exec, hc.2.1]

/-- The `job+120` sentinels are pairwise disjoint: `-1` (running or requeued), `0` (queued) and `1`
    (done) never pass the `child_pid > 1` kill test, and only `1` ends the caller loop. -/
theorem sentinels_disjoint :
    (-1 : Int) ≠ 1 ∧ ¬ (1 < (-1 : Int)) ∧ ¬ (1 < (1 : Int)) ∧ ¬ (1 < (0 : Int)) ∧ (0 : Int) ≠ 1 := by
  decide

/-- A forced exit adds at most the published `job+120` value, and only when it is a PID `> 1` read
    through the live `TC+122984` slot. -/
theorem forceExit_kill_target {m : Mut} {s s' : St} (h : exec m s .forceExit = some s') :
    ∀ p ∈ s'.killLog, p ∈ s.killLog ∨ (p = s.done ∧ 1 < s.done ∧ s.tcSlot = true) := by
  simp only [exec] at h; split at h
  · split at h <;> (simp at h; subst h) <;> intro p hp <;> simp at hp <;>
      (split at hp <;> simp_all <;> exact Or.symm hp)
  · cases h

/-- A job word `<= 1` (queued, running, requeued or done) is never sent `SIGKILL`. -/
theorem requeued_never_killed {m : Mut} {s s' : St} (hd : s.done ≤ 1) (h : exec m s .forceExit = some s') :
    s'.killLog = s.killLog := by
  simp only [exec] at h; split at h
  · have : ¬ (s.tcSlot = true ∧ 1 < s.done) := fun hc => by omega
    split at h <;> (simp at h; subst h) <;> simp
  · cases h

/-- Whenever a forced exit kills, the target is the job's published child PID. -/
theorem kill_only_child {s s' : St} (hr : Reachable .faithful s) (h : exec .faithful s .forceExit = some s')
    (hk : s'.killLog ≠ s.killLog) : s.child = some s.done ∧ 1 < s.done := by
  by_cases hd : 1 < s.done
  · exact ⟨((reachable_inv hr).child hd).2, hd⟩
  · exact absurd (requeued_never_killed (by omega) h) hk

/-- Every `SIGKILL` target is a PID `> 1`. -/
theorem kills_are_pids {s : St} (hr : Reachable .faithful s) : ∀ p ∈ s.killLog, 1 < p :=
  (reachable_inv hr).kills

/-- After the wrapper returns, no mapped copy remains, `TC+122984` is cleared and the job is handed back. -/
theorem returned_no_leak {s : St} (hr : Reachable .faithful s) (h : s.act = .returned) :
    s.buf ≠ .mmap ∧ s.tcSlot = false ∧ s.frame = false ∧ s.loc = .handed := by
  have := (reachable_inv hr).returned h; exact ⟨this.2.2.1, this.2.1, this.1, this.2.2.2⟩

/-- The return path unmaps a mapped detached copy (`rt_acr_dio_free_buf`) and clears the TC slot. -/
theorem mmap_freed_on_return {m : Mut} {s s' : St} (h : exec m s .ret = some s') (hb : s.buf = .mmap) :
    s'.buf = .freed ∧ s'.tcSlot = false := by
  simp only [exec] at h; split at h <;> cases h; simp

/-- No job argument is a per-actor heap pointer: workers only dereference detached copies. -/
theorem no_heap_args {s : St} (hr : Reachable .faithful s) : ∀ a ∈ s.args, a ≠ .heap :=
  (reachable_inv hr).args

/-- `rt_acr_dio_cancel_job` runs only for an actor with a pending forced exit. -/
theorem cancel_requires_kill {s : St} (hr : Reachable .faithful s) (h : s.cancelled = true) : s.killed = true :=
  (reachable_inv hr).cancel h

/-- `TC+122984` names a job only while its frame is live, so `rt_acr_otp_force_exit` reads a live job. -/
theorem tc_slot_pins_frame {s : St} (hr : Reachable .faithful s) (h : s.tcSlot = true) : s.frame = true :=
  (reachable_inv hr).tc h

/-- The frame dies only when the wrapper has returned. -/
theorem frame_dead_only_returned {s : St} (hr : Reachable .faithful s) (h : s.frame = false) :
    s.act = .returned :=
  (reachable_inv hr).frame h

/-- The faithful runtime never tears an actor down while it is inside the dirty wrapper. -/
theorem never_exits_in_io {s : St} (hr : Reachable .faithful s) : s.act ≠ .exited :=
  (reachable_inv hr).notExited

/-- Off-heap copies of `rt_acr_dio_detach_cstr` / `rt_acr_dio_detach_bytes`: the caller-pinned stack
    scratch (`cap = 0`), a fresh anonymous mapping, or the `(0, 0)` failure. -/
inductive Ptr where
  | null
  | scratch
  | mapped
  deriving DecidableEq, Repr

/-- `(and (+ x 4095) -4096)`: round up to a 4 KiB page. -/
def roundPage (x : Nat) : Nat := (x + 4095) / 4096 * 4096

/-- `rt_acr_dio_detach_cstr` (`src/xa_acr_dirty_io_pool.aln:19`): reject an embedded NUL, copy a short
    string into the caller's 4 KiB stack scratch (`cap = 0`), else into a fresh `mmap` of
    `roundPage (slen + 1)` bytes, else fail with `(0, 0)`. -/
def detachCstr (slen : Nat) (hasNul mmapOk : Bool) : Ptr × Nat :=
  if hasNul then (.null, 0)
  else if slen < 4096 then (.scratch, 0)
  else if mmapOk then (.mapped, roundPage (slen + 1)) else (.null, 0)

/-- `rt_acr_dio_detach_bytes` (`:41`): stack scratch for `dlen <= 4096`, else a fresh `mmap`. -/
def detachBytes (dlen : Nat) (mmapOk : Bool) : Ptr × Nat :=
  if dlen ≤ 4096 then (.scratch, 0)
  else if mmapOk then (.mapped, roundPage dlen) else (.null, 0)

/-- `rt_acr_dio_free_buf` (`:55`): unmap iff `buf != 0` and `cap > 0`. -/
def freeBuf (b : Ptr × Nat) : Bool := b.1 != .null && decide (0 < b.2)

/-- A path with an embedded NUL is rejected before any copy. -/
theorem detachCstr_nul (slen : Nat) (ok : Bool) : detachCstr slen true ok = (.null, 0) := by
  simp [detachCstr]

/-- A path shorter than 4096 bytes goes to the stack scratch with `cap = 0`. -/
theorem detachCstr_small {slen : Nat} (ok : Bool) (h : slen < 4096) : detachCstr slen false ok = (.scratch, 0) := by
  simp [detachCstr, h]

/-- `roundPage` rounds up to a page multiple. -/
private theorem roundPage_ge (x : Nat) : x ≤ roundPage x ∧ roundPage x % 4096 = 0 := by
  unfold roundPage; constructor
  · have := Nat.div_add_mod (x + 4095) 4096; have := Nat.mod_lt (x + 4095) (by decide : 0 < 4096); omega
  · simp

/-- A mapped path copy holds the string and its NUL terminator in whole pages. -/
theorem detachCstr_cap {slen cap : Nat} {nul ok : Bool} (h : detachCstr slen nul ok = (.mapped, cap)) :
    slen + 1 ≤ cap ∧ cap % 4096 = 0 ∧ 4096 ≤ slen := by
  unfold detachCstr at h; repeat' split at h
  all_goals cases h
  have := roundPage_ge (slen + 1); exact And.intro this.1 (And.intro this.2 (by omega))

/-- A mapped data copy holds the payload in whole pages. -/
theorem detachBytes_cap {dlen cap : Nat} {ok : Bool} (h : detachBytes dlen ok = (.mapped, cap)) :
    dlen ≤ cap ∧ cap % 4096 = 0 ∧ 4096 < dlen := by
  unfold detachBytes at h; repeat' split at h
  all_goals cases h
  have := roundPage_ge dlen; exact And.intro this.1 (And.intro this.2 (by omega))

/-- `rt_acr_dio_free_buf` unmaps exactly the mapped copies of `rt_acr_dio_detach_cstr`: never the stack
    scratch, never a failed copy, never a mapping twice per detach. -/
theorem free_pairs_detach (slen : Nat) (nul ok : Bool) :
    freeBuf (detachCstr slen nul ok) = true ↔ (detachCstr slen nul ok).1 = .mapped := by
  have := roundPage_ge (slen + 1)
  unfold detachCstr freeBuf; (repeat' split) <;> simp <;> omega

/-- The same pairing for `rt_acr_dio_detach_bytes`. -/
theorem free_pairs_detach_bytes (dlen : Nat) (ok : Bool) :
    freeBuf (detachBytes dlen ok) = true ↔ (detachBytes dlen ok).1 = .mapped := by
  have := roundPage_ge dlen
  unfold detachBytes freeBuf; (repeat' split) <;> simp <;> omega

/-- A concrete successful `run` from `St.init` yields a reachable state with the projected observation. -/
private theorem run_obs {α : Type} {m : Mut} (acts : List Act) (f : St → α) {a : α}
    (h : (run m St.init acts).map f = some a) : ∃ s, Reachable m s ∧ f s = a := by
  cases hr : run m St.init acts with
  | none => rw [hr] at h; cases h
  | some s =>
    rw [hr] at h
    exact ⟨s, run_reachable Reachable.init acts hr, by simpa using h⟩

/-- Observation of the job word, its location, the TC slot, the frame and buffer, and the kill state. -/
structure Obs where
  act : APh
  done : Int
  loc : JLoc
  tcSlot : Bool
  frame : Bool
  buf : Buf
  killed : Bool
  cancelled : Bool
  killLog : List Int
  deriving DecidableEq, Repr

/-- Project a lifecycle state onto `Obs`. -/
def obs (s : St) : Obs := ⟨s.act, s.done, s.loc, s.tcSlot, s.frame, s.buf, s.killed, s.cancelled, s.killLog⟩

/-- Detach a mapped path, submit, park in `ST_WAITING_IO`, let a worker pick the job, then kill. -/
def killWhileWaiting : List Act := [.detach true, .submit, .park, .pick 0, .forceExit]

/-- Mutation counterexample: if `rt_acr_otp_force_exit` reclaimed a parked actor, a reachable state has a
    worker executing a job whose frame is gone, with its mapped copy never unmapped. -/
theorem reclaimWaiting_breaks_zero_uaf : ∃ s, Reachable .reclaimWaiting s ∧ ¬ ZeroUafInv s ∧ s.buf = .mmap := by
  obtain ⟨s, hr, hs⟩ := run_obs (m := .reclaimWaiting) killWhileWaiting obs
    (a := ⟨.exited, -1, .worker 0, false, false, .mmap, true, false, []⟩) (by decide)
  simp only [obs, Obs.mk.injEq] at hs
  refine ⟨s, hr, fun hz => ?_, hs.2.2.2.2.2.1⟩
  have := hz (by rw [hs.2.2.1]; trivial)
  rw [hs.2.2.2.2.1] at this; cases this

/-- Faithful control on the same trace: the killed actor stays parked with a live frame, and the job
    completes, wakes the actor and frees the copy. -/
theorem faithful_kill_keeps_frame :
    (run .faithful St.init killWhileWaiting).map obs =
      some ⟨.waiting, -1, .worker 0, true, true, .mmap, true, false, []⟩ ∧
    (run .faithful St.init (killWhileWaiting ++ [.complete 0, .deliver, .ret])).map obs =
      some ⟨.returned, 1, .handed, false, false, .freed, true, false, []⟩ := by
  decide

end OffHeapJobLifecycle

/-! ============================================================================
    Section 2: `fd-flock` dispatch, op validation and the `(st_dev, st_ino)` guard
    (`FlockGuardAndParity`)
    ============================================================================ -/

namespace FlockGuardAndParity

/-- `LOCK_SH`. -/
def LOCK_SH : Int := 1
/-- `LOCK_EX`. -/
def LOCK_EX : Int := 2
/-- `LOCK_NB`. -/
def LOCK_NB : Int := 4
/-- `LOCK_UN`. -/
def LOCK_UN : Int := 8
/-- `-EWOULDBLOCK` (`-EAGAIN`). -/
def EWOULDBLOCK : Int := -11
/-- `-EBADF`. -/
def EBADF : Int := -9
/-- `-ECANCELED`. -/
def ECANCELED : Int := -125
/-- `-EINTR`. -/
def EINTR : Int := -4

/-- Tagged fixnum word `v << 3`. -/
def fix (v : Int) : Int := v * 8

/-- `(sar w 3)`. -/
def untag (w : Int) : Int := w >>> 3

/-- Outcome of `rt_acr_io_fd_flock`: a returned word, or a scalar OP 23 job `(fd, op)`. -/
inductive FOut where
  | ret (v : Int)
  | offload (fd op : Int)
  deriving DecidableEq, Repr

/-- The only case that may park: a green actor (`TC+122888 != 0`) with fixnum `LOCK_SH` or `LOCK_EX`. -/
def Offloadable (act : Nat) (opw : Int) : Prop := act ≠ 0 ∧ (opw = fix LOCK_SH ∨ opw = fix LOCK_EX)

/-- `rt_acr_io_fd_flock` (`src/xa_acr_dirty_io.aln:1048-1057`) over stock `rt_b_fd_flock` on tagged
    words: bypass unless offloadable, probe with `opw | 32` (`op | LOCK_NB`, `nb_word_is_or`), return the
    probe unless it is `-EWOULDBLOCK`, else submit OP 23 with the untagged fd and op. -/
def ioFdFlock (stock : Int → Int → Int) (act : Nat) (fdv opw : Int) : FOut :=
  if act = 0 ∨ (opw ≠ 8 ∧ opw ≠ 16) then .ret (stock fdv opw)
  else
    let nb := opw + 32
    let probe := stock fdv nb
    if probe ≠ fix EWOULDBLOCK then .ret probe else .offload (untag fdv) (untag nb)

/-- Result of the OP 23 submission: a returned word, or a parked job carrying its `(st_dev, st_ino)`. -/
inductive Entry where
  | ret (v : Int)
  | park (fd op : Int) (dev ino : Nat)
  deriving DecidableEq, Repr

/-- `rt_acr_dio_flock_identity` (`src/xa_acr_dirty_io_pool.aln:1870`): `fstat` failure is `-EBADF`;
    capture mode records `(st_dev, st_ino)` in `job+40/+48`; compare mode returns `-EBADF` on any change. -/
def identity (fstat : Option (Nat × Nat)) (capture : Bool) (dev ino : Nat) : Int × Nat × Nat :=
  match fstat with
  | none => (EBADF, dev, ino)
  | some (d, i) =>
    if capture then (0, d, i)
    else if d ≠ dev ∨ i ≠ ino then (EBADF, dev, ino) else (0, dev, ino)

/-- `rt_acr_io_fd_flock` followed by the capture in `rt_acr_dio_fd_job` (`src/xa_acr_dirty_io.aln:1034`),
    which runs after the probe returned `-EWOULDBLOCK`. -/
def flockEntry (stock : Int → Int → Int) (act : Nat) (fdv opw : Int) (fstat : Option (Nat × Nat)) : Entry :=
  match ioFdFlock stock act fdv opw with
  | .ret v => .ret v
  | .offload fd op =>
    match identity fstat true 0 0 with
    | (0, d, i) => .park fd op d i
    | (rc, _, _) => .ret (fix rc)

/-- One loop iteration's environment: the actor's kill mark, `acr_lib_stopping`, the open file the fd
    currently names (`none`: closed), and the kernel's `flock` result. -/
structure Env where
  cancelled : Bool
  stopping : Bool
  cur : Option (Nat × Nat)
  rc : Int
  deriving DecidableEq, Repr

/-- One issued `flock(fd, op)` call and the inode it locks. -/
structure Call where
  dev : Nat
  ino : Nat
  op : Int
  deriving DecidableEq, Repr

/-- `rt_acr_dio_flock_wait` (`src/xa_acr_dirty_io_pool.aln:1889-1898`): while `rc = -EINTR`, return
    `-ECANCELED` on a kill or (in `--acr --lib` builds) a stop, `-EBADF` on an identity change, else
    issue `flock`. `check = false` is the mutation without the identity check. An empty environment means
    the loop is still running. The re-check and the `flock` of one iteration see the same open file. -/
def flockWait (check lib : Bool) (dev ino : Nat) (op : Int) : List Env → Int × List Call
  | [] => (EINTR, [])
  | e :: es =>
    if e.cancelled = true then (ECANCELED, [])
    else if lib = true ∧ e.stopping = true then (ECANCELED, [])
    else
      match e.cur with
      | none => (EBADF, [])
      | some (d, i) =>
        if check = true ∧ (d ≠ dev ∨ i ≠ ino) then (EBADF, [])
        else if e.rc = EINTR then
          let r := flockWait check lib dev ino op es
          (r.1, ⟨d, i, op⟩ :: r.2)
        else (e.rc, [⟨d, i, op⟩])

/-- Worker decision after executing a job. -/
inductive After where
  | defer
  | complete
  deriving DecidableEq, Repr

/-- Worker loop tail (`:2359-2363`): only a slow-lane OP 23 that returned `-EWOULDBLOCK` is deferred. -/
def afterExec (lane : Nat) (op : Nat) (res : Int) : After :=
  if lane = 0 ∧ op = 23 ∧ res = EWOULDBLOCK then .defer else .complete

/-- `rt_acr_dio_op_is_fast` (`:2010`). -/
def opIsFast (op : Nat) : Bool := (1 ≤ op ∧ op ≤ 8) || (10 ≤ op ∧ op ≤ 13) || op == 20

/-- `rt_acr_dio_job_blocking` (`:2138`). -/
def jobBlocking (op : Nat) : Bool := op == 14 || (18 ≤ op ∧ op ≤ 21)

/-- Tagged words of the ops and errnos used by the fast path. -/
theorem words :
    fix LOCK_SH = 8 ∧ fix LOCK_EX = 16 ∧ fix LOCK_UN = 64 ∧ fix EWOULDBLOCK = -88 ∧ fix EBADF = -72 ∧
    untag (fix EWOULDBLOCK) = EWOULDBLOCK := by
  decide

/-- `(or opw 32)` on `LOCK_SH`/`LOCK_EX` words is `fix (op | LOCK_NB)`, and `(sar nb 3)` is `op | 4`. -/
theorem nb_word_is_or :
    (8 : Nat) ||| 32 = 40 ∧ (16 : Nat) ||| 32 = 48 ∧ (1 : Nat) ||| 4 = 5 ∧ (2 : Nat) ||| 4 = 6 ∧
    (40 : Int) >>> 3 = 5 ∧ (48 : Int) >>> 3 = 6 := by
  decide

/-- Native main (`TC+122888 = 0`) always takes stock `rt_b_fd_flock` with the original arguments. -/
theorem native_main_stock (stock : Int → Int → Int) (fdv opw : Int) :
    ioFdFlock stock 0 fdv opw = .ret (stock fdv opw) := by
  simp [ioFdFlock]

/-- Every non-offloadable call (native main, `LOCK_UN`, explicit `LOCK_NB`, non-fixnum, invalid op) is
    exactly the stock builtin on the original arguments. -/
theorem bypass_exact (stock : Int → Int → Int) {act : Nat} {fdv opw : Int} (h : ¬ Offloadable act opw) :
    ioFdFlock stock act fdv opw = .ret (stock fdv opw) := by
  unfold Offloadable fix LOCK_SH LOCK_EX at h
  unfold ioFdFlock
  have : act = 0 ∨ (opw ≠ 8 ∧ opw ≠ 16) := by omega
  simp [this]

/-- `LOCK_UN` never offloads. -/
theorem unlock_stock (stock : Int → Int → Int) (act : Nat) (fdv : Int) :
    ioFdFlock stock act fdv (fix LOCK_UN) = .ret (stock fdv (fix LOCK_UN)) :=
  bypass_exact stock (by unfold Offloadable fix LOCK_SH LOCK_EX LOCK_UN; omega)

/-- Any op other than `LOCK_SH`/`LOCK_EX` is stock. -/
theorem nonblocking_op_stock (stock : Int → Int → Int) (act : Nat) (fdv op : Int)
    (h : op ≠ LOCK_SH ∧ op ≠ LOCK_EX) : ioFdFlock stock act fdv (fix op) = .ret (stock fdv (fix op)) :=
  bypass_exact stock (by unfold Offloadable fix LOCK_SH LOCK_EX at *; omega)

/-- Explicit `LOCK_SH | LOCK_NB` and `LOCK_EX | LOCK_NB` are stock. -/
theorem explicit_nb_stock (stock : Int → Int → Int) (act : Nat) (fdv : Int) :
    ioFdFlock stock act fdv (fix 5) = .ret (stock fdv (fix 5)) ∧
    ioFdFlock stock act fdv (fix 6) = .ret (stock fdv (fix 6)) :=
  ⟨nonblocking_op_stock stock act fdv 5 (by decide), nonblocking_op_stock stock act fdv 6 (by decide)⟩

/-- A non-fixnum op word is stock (the builtin raises its own type error). -/
theorem nonfix_stock (stock : Int → Int → Int) (act : Nat) {fdv opw : Int} (h : opw % 8 ≠ 0) :
    ioFdFlock stock act fdv opw = .ret (stock fdv opw) :=
  bypass_exact stock (by unfold Offloadable fix LOCK_SH LOCK_EX; omega)

/-- An offloadable call offloads iff its `op | LOCK_NB` probe returns `-EWOULDBLOCK`. -/
theorem offload_iff_ewouldblock (stock : Int → Int → Int) {act : Nat} {fdv opw : Int}
    (h : Offloadable act opw) :
    (∃ fd op, ioFdFlock stock act fdv opw = .offload fd op) ↔ stock fdv (opw + 32) = fix EWOULDBLOCK := by
  unfold Offloadable fix LOCK_SH LOCK_EX at h
  have : Not (act = 0 \/ (Not (opw = 8) /\ Not (opw = 16))) := by omega
  unfold ioFdFlock; by_cases hp : stock fdv (opw + 32) = fix EWOULDBLOCK <;> simp [this, hp]

/-- Any other probe result (success, `-EBADF`, a capability error) is returned as the stock result. -/
theorem probe_passthrough (stock : Int → Int → Int) {act : Nat} {fdv opw : Int} (h : Offloadable act opw)
    (hp : stock fdv (opw + 32) ≠ fix EWOULDBLOCK) :
    ioFdFlock stock act fdv opw = .ret (stock fdv (opw + 32)) := by
  unfold Offloadable fix LOCK_SH LOCK_EX at h
  have : ¬ (act = 0 ∨ (opw ≠ 8 ∧ opw ≠ 16)) := by omega
  unfold ioFdFlock
  simp only [this, ↓reduceIte, ne_eq, hp, not_false_eq_true]

/-- An offloaded job carries the untagged fd and `LOCK_SH | LOCK_NB` or `LOCK_EX | LOCK_NB`, never
    `LOCK_UN`, and only from a green actor. -/
theorem offload_args (stock : Int → Int → Int) {act : Nat} {fdv opw fd op : Int}
    (h : ioFdFlock stock act fdv opw = .offload fd op) :
    act ≠ 0 ∧ fd = untag fdv ∧ (op = LOCK_SH + LOCK_NB ∨ op = LOCK_EX + LOCK_NB) ∧ op ≠ LOCK_UN := by
  unfold ioFdFlock at h; split at h; cases h
  simp only at h; split at h <;> cases h
  rename_i hc _; have hw : opw = 8 \/ opw = 16 := by omega
  refine And.intro (by omega) (And.intro rfl ?_); rcases hw with rfl | rfl <;> decide

/-- The untagged fd re-tags to the original fixnum word. -/
theorem fd_untag {fdv : Int} (h : fdv % 8 = 0) : fix (untag fdv) = fdv := by
  unfold fix untag
  rw [Int.shiftRight_eq_div_pow]
  have : ((2 ^ 3 : Nat) : Int) = 8 := by decide
  rw [this]; omega

/-- A one-OFD kernel lock model for stock `rt_b_fd_flock`: `held` means another OFD holds a conflicting
    lock; a blocking request on a held lock is reported as the token `1` (it would block the thread). -/
def kstock (held : Bool) (opw : Int) : Int :=
  if opw = 40 ∨ opw = 48 then (if held then fix EWOULDBLOCK else 0)
  else if opw = 8 ∨ opw = 16 then (if held then 1 else 0)
  else 0

/-- Parity: on an uncontended lock the green path returns exactly the stock blocking result (`0`). -/
theorem parity_uncontended (act : Nat) (fdv opw : Int) (h : opw = 8 ∨ opw = 16) :
    ioFdFlock (fun _ w => kstock false w) act fdv opw = .ret (kstock false opw) := by
  unfold ioFdFlock kstock; rcases h with rfl | rfl <;> by_cases ha : act = 0 <;> simp [ha] <;> decide

/-- On a contended lock a green actor parks instead of blocking its scheduler thread. -/
theorem contended_offloads {act : Nat} (fdv opw : Int) (ha : act ≠ 0) (h : opw = 8 ∨ opw = 16) :
    ioFdFlock (fun _ w => kstock true w) act fdv opw = .offload (untag fdv) (untag (opw + 32)) := by
  unfold ioFdFlock kstock; rcases h with rfl | rfl <;> simp [ha] <;> decide

/-- Capture mode records the `fstat` identity. -/
theorem identity_capture (d i dev ino : Nat) : identity (some (d, i)) true dev ino = (0, d, i) := by
  simp [identity]

/-- Compare mode succeeds iff `(st_dev, st_ino)` is unchanged. -/
theorem identity_compare_iff (d i dev ino : Nat) :
    (identity (some (d, i)) false dev ino).1 = 0 ↔ d = dev ∧ i = ino := by
  unfold identity EBADF
  by_cases h1 : d = dev <;> by_cases h2 : i = ino <;> simp [h1, h2]

/-- A failing `fstat` is `-EBADF` in both modes. -/
theorem identity_closed (c : Bool) (dev ino : Nat) : identity none c dev ino = (EBADF, dev, ino) := rfl

/-- If the fd fails `fstat` after the probe, the call returns `-EBADF` without submitting a job. -/
theorem entry_capture_fail (stock : Int → Int → Int) {act : Nat} {fdv opw fd op : Int}
    (h : ioFdFlock stock act fdv opw = .offload fd op) :
    flockEntry stock act fdv opw none = .ret (fix EBADF) := by
  simp [flockEntry, h, identity, EBADF]

/-- A contended call parks with the post-probe snapshot. -/
theorem entry_parks_with_snapshot (stock : Int → Int → Int) {act : Nat} {fdv opw fd op : Int} (d i : Nat)
    (h : ioFdFlock stock act fdv opw = .offload fd op) :
    flockEntry stock act fdv opw (some (d, i)) = .park fd op d i := by
  simp [flockEntry, h, identity]

/-- Stock and probe results pass through the submission unchanged. -/
theorem entry_bypass_ret (stock : Int → Int → Int) {act : Nat} {fdv opw : Int} {v : Int}
    (h : ioFdFlock stock act fdv opw = .ret v) (fs : Option (Nat × Nat)) :
    flockEntry stock act fdv opw fs = .ret v := by
  simp [flockEntry, h]

/-- fd-reuse safety: every `flock` call targets the snapshot inode with the job's nonblocking op. -/
theorem flockWait_calls_snapshot (lib : Bool) (dev ino : Nat) (op : Int) :
    ∀ (envs : List Env), ∀ c ∈ (flockWait true lib dev ino op envs).2, c.dev = dev ∧ c.ino = ino ∧ c.op = op := by
  intro envs
  induction envs with
  | nil => simp [flockWait]
  | cons e es ih =>
    intro c hc; simp only [flockWait] at hc
    (repeat' split at hc) <;> simp at hc <;> rename_i hn _ <;> simp at hn
    . rcases hc with hc | hc
      . subst hc; simp_all
      . exact ih c hc
    . subst hc; simp_all

/-- A closed or reused fd naming another inode returns `-EBADF` without calling `flock`. -/
theorem flockWait_reuse_ebadf (lib : Bool) {dev ino : Nat} (op : Int) {e : Env} (es : List Env)
    (hc : e.cancelled = false) (hs : ¬ (lib = true ∧ e.stopping = true)) (hcur : e.cur ≠ some (dev, ino)) :
    flockWait true lib dev ino op (e :: es) = (EBADF, []) := by
  simp only [flockWait, hc, Bool.false_eq_true, ↓reduceIte, hs]
  split
  . rfl
  . rename_i d i hcur'; rw [hcur'] at hcur; by_cases h1 : d = dev <;> simp_all

/-- A killed waiter stops with `-ECANCELED` and issues no call (in particular no `LOCK_UN`). -/
theorem flockWait_cancel (check lib : Bool) (dev ino : Nat) (op : Int) {e : Env} (es : List Env)
    (hc : e.cancelled = true) : flockWait check lib dev ino op (e :: es) = (ECANCELED, []) := by
  simp [flockWait, hc]

/-- Under `--acr --lib` shutdown the waiter stops with `-ECANCELED`. -/
theorem flockWait_stop (check : Bool) (dev ino : Nat) (op : Int) {e : Env} (es : List Env)
    (hs : e.stopping = true) : flockWait check true dev ino op (e :: es) = (ECANCELED, []) := by
  simp [flockWait, hs]

/-- At most one `flock` call per loop iteration. -/
theorem flockWait_calls_le (check lib : Bool) (dev ino : Nat) (op : Int) :
    ∀ (envs : List Env), (flockWait check lib dev ino op envs).2.length ≤ envs.length := by
  intro envs
  induction envs with
  | nil => simp [flockWait]
  | cons e es ih => simp only [flockWait]; (repeat' split) <;> simp [ih]

/-- `-EINTR` is never returned: it only describes a loop still running, every iteration a retried call. -/
theorem flockWait_eintr_only_fuel (check lib : Bool) (dev ino : Nat) (op : Int) :
    ∀ (envs : List Env), (flockWait check lib dev ino op envs).1 = EINTR →
      (flockWait check lib dev ino op envs).2.length = envs.length := by
  intro envs
  induction envs with
  | nil => intro _; simp [flockWait]
  | cons e es ih => simp only [flockWait]; (repeat' split) <;> simp_all [ECANCELED, EBADF, EINTR]

/-- A job is deferred iff it is a slow-lane OP 23 that returned `-EWOULDBLOCK`. -/
theorem afterExec_defer_iff (lane op : Nat) (res : Int) :
    afterExec lane op res = .defer ↔ lane = 0 ∧ op = 23 ∧ res = EWOULDBLOCK := by
  unfold afterExec; split <;> simp_all

/-- OP 23, 24 and 25 run on the slow lane, and OP 23 is not blocking-class (no cap slot). -/
theorem fd_ops_slow_lane : opIsFast 23 = false ∧ opIsFast 24 = false ∧ opIsFast 25 = false ∧
    jobBlocking 23 = false := by
  decide

/-- No call issued by the waiter is `LOCK_UN` or a blocking `LOCK_SH`/`LOCK_EX`. -/
theorem flockWait_never_unlock (lib : Bool) (dev ino : Nat) {op : Int} (envs : List Env)
    (hop : op = LOCK_SH + LOCK_NB ∨ op = LOCK_EX + LOCK_NB) :
    ∀ c ∈ (flockWait true lib dev ino op envs).2, c.op ≠ LOCK_UN ∧ c.op ≠ LOCK_SH ∧ c.op ≠ LOCK_EX := by
  intro c hc
  rw [(flockWait_calls_snapshot lib dev ino op envs c hc).2.2]
  unfold LOCK_UN LOCK_SH LOCK_EX LOCK_NB at *; omega

/-- Across any number of deferred retries every call still targets the original snapshot. -/
theorem retries_all_snapshot (lib : Bool) (dev ino : Nat) (op : Int) (attempts : List (List Env)) :
    ∀ c ∈ attempts.flatMap (fun envs => (flockWait true lib dev ino op envs).2),
      c.dev = dev ∧ c.ino = ino ∧ c.op = op := by
  intro c hc
  obtain ⟨envs, _, hc'⟩ := List.mem_flatMap.mp hc
  exact flockWait_calls_snapshot lib dev ino op envs c hc'

/-- Mutation counterexample: without the identity check a reused fd naming inode `(7, 99)` is locked for
    a job whose snapshot is `(7, 42)`; the faithful waiter returns `-EBADF` with no call. -/
theorem noIdentity_locks_unrelated :
    flockWait false false 7 42 5 [⟨false, false, some (7, 99), 0⟩] = (0, [⟨7, 99, 5⟩]) ∧
    flockWait true false 7 42 5 [⟨false, false, some (7, 99), 0⟩] = (EBADF, []) := by
  decide

end FlockGuardAndParity

/-! ============================================================================
    Section 3: Exclusive retry owner, two-tier deferred FIFOs and shutdown drain
    (`ExclusiveRetryScheduler`)
    ============================================================================ -/

namespace ExclusiveRetryScheduler

/-- Job class: OP 23 flock, a blocking-class job (`rt_acr_dio_job_blocking`), or a plain job. -/
inductive Kind where
  | flock
  | blocking
  | plain
  deriving DecidableEq, Repr

/-- A slow-lane job: identity, class and the `job+104` short-retry count. -/
structure Job where
  jid : Nat
  kind : Kind
  step : Nat
  deriving DecidableEq, Repr

/-- The two fixed-delay deferred FIFOs: `acr_dio_d_head` (5 ms) and `acr_dio_d_backoff_head` (25 ms). -/
inductive Tier where
  | short
  | long
  deriving DecidableEq, Repr

/-- `FUTEX_WAIT` timeout: none, or the bounded retry timer in nanoseconds. -/
inductive Timer where
  | untimed
  | retry (ns : Nat)
  deriving DecidableEq, Repr

/-- A job being executed by a worker: whether it came from a deferred FIFO, whether `acr_lib_stopping`
    was set when it was picked, an owed `FUTEX_WAKE` (`wake_retry`) and whether it is blocked. -/
structure Run where
  job : Job
  fromDef : Bool
  stopAtPick : Bool
  owed : Bool
  blocked : Bool
  deriving DecidableEq, Repr

/-- Worker phase: at the loop head, between unlock and `FUTEX_WAIT` with its `seq` snapshot, asleep in
    the kernel, running a job, or exited. -/
inductive Ph where
  | idle
  | preWait (seq : Nat) (t : Timer)
  | waiting (t : Timer)
  | running (r : Run)
  | exited
  deriving DecidableEq, Repr

/-- Slow-lane state: worker phases and `last_ready`, the ready FIFO, both deferred FIFOs (job and
    deadline), `acr_dio_retry_owner`, `acr_dio_queued`, `acr_dio_deferred`, `acr_dio_q_futex`, the clock,
    `acr_lib_stopping`, and the completion log. -/
structure St where
  ph : Nat → Ph
  lastReady : Nat → Bool
  ready : List Job
  short : List (Job × Nat)
  long : List (Job × Nat)
  owner : Int
  queued : Nat
  deferred : Nat
  qft : Nat
  now : Nat
  stopping : Bool
  doneLog : List (Nat × Int)

/-- Initial state: every worker at its loop head, all FIFOs empty, no owner. -/
def St.init : St := ⟨fun _ => .idle, fun _ => false, [], [], [], 0, 0, 0, 0, 0, false, []⟩

/-- The faithful worker loop and two mutations: no `retry_owner` token (`noOwner`, the pre-12A herd), and
    a ready-job handoff that clears the owner without the wake (`noWake`). -/
inductive Mut where
  | faithful
  | noOwner
  | noWake
  deriving DecidableEq, Repr

/-- Worker token `wid + 1`. -/
def tok (w : Nat) : Int := (w : Int) + 1

/-- A worker may inspect the deferred FIFOs iff the owner word is `0`, `wid + 1` or `-(wid + 1)`
    (`:2283`); `noOwner` lets every worker in. -/
def elig (m : Mut) (who : Int) (w : Nat) : Prop :=
  m = .noOwner ∨ who = 0 ∨ who = tok w ∨ who = -tok w

/-- `elig` is decidable. -/
instance (m : Mut) (who : Int) (w : Nat) : Decidable (elig m who w) := by
  unfold elig; exact inferInstance

/-- `rt_acr_dio_retry_head_locked` (`:2207`): the short head unless the long FIFO is empty or the long
    head is strictly earlier. -/
def retryHead (sh lg : List (Job × Nat)) : Option (Job × Nat × Tier) :=
  match sh, lg with
  | [], [] => none
  | a :: _, [] => some (a.1, a.2, .short)
  | [], b :: _ => some (b.1, b.2, .long)
  | a :: _, b :: _ => if a.2 ≤ b.2 then some (a.1, a.2, .short) else some (b.1, b.2, .long)

/-- A store to `acr_dio_retry_owner` (dropped by the `noOwner` mutation). -/
def setOwner (m : Mut) (old v : Int) : Int := if m = .noOwner then old else v

/-- The `first` retry candidate of the locked section (`:2281-2291`). -/
def firstOf (m : Mut) (s : St) (w : Nat) : Option (Job × Nat × Tier) :=
  if elig m s.owner w ∧ s.deferred ≠ 0 then retryHead s.short s.long else none

/-- The owner word after the head of the locked section clears an idle token (`:2285`). -/
def own0 (m : Mut) (s : St) (w : Nat) : Int :=
  if elig m s.owner w ∧ s.deferred = 0 ∧ s.owner ≠ 0 then setOwner m s.owner 0 else s.owner

/-- `flock_ns = deadline - now` of the candidate. -/
def fnsOf (s : St) : Option (Job × Nat × Tier) → Int
  | some (_, dl, _) => (dl : Int) - (s.now : Int)
  | none => 0

/-- Whether the ready FIFO is scanned: `last_ready = 0`, no candidate, or the candidate not yet due
    (`:2292`), which alternates ready work and due retries. -/
def scanOf (s : St) (w : Nat) (f : Option (Job × Nat × Tier)) : Bool :=
  !(s.lastReady w) || f.isNone || decide (fnsOf s f > 0)

/-- The ready job taken by the scan (the FIFO head). -/
def readyPick (s : St) (w : Nat) (f : Option (Job × Nat × Tier)) : Option Job :=
  if scanOf s w f = true then s.ready.head? else none

/-- Take a ready job (`:2303-2313`); with a candidate, clear the owner and bump `acr_dio_q_futex` before
    unlocking, owing a `FUTEX_WAKE` (`noWake` omits the bump and the wake). -/
def takeReady (m : Mut) (s : St) (w : Nat) (j : Job) (f : Option (Job × Nat × Tier)) : St :=
  let clr := f.isSome
  let bump := clr && decide (m ≠ .noWake)
  { s with ready := s.ready.tail, queued := s.queued - 1,
           lastReady := upd s.lastReady w true,
           owner := if clr = true then setOwner m (own0 m s w) 0 else own0 m s w,
           qft := if bump = true then s.qft + 1 else s.qft,
           ph := upd s.ph w (.running ⟨j, false, s.stopping, bump, false⟩) }

/-- Unlink the head of one deferred FIFO (`rt_acr_dio_unlink_locked` with `prev = 0`). -/
def popTier (s : St) : Tier → St
  | .short => { s with short := s.short.tail }
  | .long => { s with long := s.long.tail }

/-- Pick the due (or, when stopping, any) retry: owner `wid + 1`, `acr_dio_deferred - 1` (`:2321-2327`). -/
def pickDef (m : Mut) (s : St) (w : Nat) (j : Job) (t : Tier) : St :=
  { popTier s t with
      owner := setOwner m (own0 m s w) (tok w), deferred := s.deferred - 1,
      lastReady := upd s.lastReady w false,
      ph := upd s.ph w (.running ⟨j, true, s.stopping, false, false⟩) }

/-- `wait_ns = min(flock_ns, 5 ms)` (`:2333`). -/
def clampNs (fns : Int) : Nat := if fns > 5000000 then 5000000 else fns.toNat

/-- Arm the single retry timer: owner `-(wid + 1)` and a timed sleep (`:2330-2333`). -/
def armTimer (m : Mut) (s : St) (w : Nat) (fns : Int) : St :=
  { s with
      owner := setOwner m (own0 m s w) (-tok w),
      ph := upd s.ph w (.preWait s.qft (.retry (clampNs fns))) }

/-- Nothing to do: exit when `acr_lib_stopping` is set (`:2344`), else sleep on the `seq` snapshot. -/
def idleOut (m : Mut) (s : St) (w : Nat) : St :=
  { s with
      owner := own0 m s w,
      ph := upd s.ph w (if s.stopping = true then .exited else .preWait s.qft .untimed) }

/-- One locked pass of `rt_acr_dio_worker_loop` on the slow lane. -/
def iterate (m : Mut) (s : St) (w : Nat) : St :=
  match readyPick s w (firstOf m s w) with
  | some j => takeReady m s w j (firstOf m s w)
  | none =>
    match firstOf m s w with
    | none => idleOut m s w
    | some (j, dl, t) =>
      if s.stopping = true ∨ fnsOf s (some (j, dl, t)) ≤ 0 then pickDef m s w j t
      else armTimer m s w (fnsOf s (some (j, dl, t)))

/-- `rt_acr_dio_defer_flock` (`:2221`): the 5 ms FIFO while `job+104 < 4` or nothing else is deferred,
    else the 25 ms FIFO. -/
def deferTier (step n : Nat) : Tier := if step < 4 ∨ n = 0 then .short else .long

/-- Fixed delay of each FIFO in nanoseconds. -/
def delay : Tier → Nat
  | .short => 5000000
  | .long => 25000000

/-- `job+104` saturates at 4. -/
def nextStep (step : Nat) : Nat := if step < 4 then step + 1 else step

/-- Defer a flock that returned `-EWOULDBLOCK`: append at the tail of its FIFO with `now + delay`
    (clock read under `q_lock`), `acr_dio_deferred + 1`, no wake; the worker returns to its loop. -/
def deferJob (s : St) (w : Nat) (j : Job) : St :=
  let t := deferTier j.step s.deferred
  let e : Job × Nat := ({ j with step := nextStep j.step }, s.now + delay t)
  match t with
  | .short => { s with short := s.short ++ [e], deferred := s.deferred + 1, ph := upd s.ph w .idle }
  | .long => { s with long := s.long ++ [e], deferred := s.deferred + 1, ph := upd s.ph w .idle }

/-- Complete a job (`job+120 = 1`, wake the actor) and return to the loop. -/
def complete (s : St) (w : Nat) (jid : Nat) (rc : Int) : St :=
  { s with doneLog := (jid, rc) :: s.doneLog, ph := upd s.ph w .idle }

/-- The worker sleeps in the kernel. -/
def isWaiting : Ph → Bool
  | .waiting _ => true
  | _ => false

/-- `FUTEX_WAKE(1)`: wake one kernel waiter `u`, or none when nobody waits. -/
def wakeOne (n : Nat) (s : St) : Option Nat → Option St
  | some u => if u < n ∧ isWaiting (s.ph u) = true then some { s with ph := upd s.ph u .idle } else none
  | none => if (List.range n).all (fun u => !isWaiting (s.ph u)) = true then some s else none

/-- `FUTEX_WAKE(INT_MAX)` of `rt_acr_lib_bump_wake`. -/
def wakeAll (s : St) : St :=
  { s with ph := fun u => if isWaiting (s.ph u) = true then .idle else s.ph u }

/-- Slow-lane transitions: a worker pass, `FUTEX_WAIT`, a timeout, an enqueue with its wake, the owed
    handoff wake, a job blocking or unblocking, a job finishing (with its result), the clock, the
    `--acr --lib` stop and its 16 ms re-kick. -/
inductive Act where
  | iter (w : Nat)
  | futexWait (w : Nat)
  | timeout (w : Nat)
  | enqueue (j : Job) (v : Option Nat)
  | doWake (w : Nat) (v : Option Nat)
  | block (w : Nat)
  | unblock (w : Nat)
  | finish (w : Nat) (rc : Int)
  | tick (d : Nat)
  | stop
  | kick
  deriving DecidableEq, Repr

/-- Executable transition function (`none`: not enabled). -/
def exec (m : Mut) (n : Nat) (s : St) : Act → Option St
  | .iter w => if w < n ∧ s.ph w = .idle then some (iterate m s w) else none
  | .futexWait w =>
    match s.ph w with
    | .preWait seq t =>
      if w < n then some { s with ph := upd s.ph w (if seq = s.qft then .waiting t else .idle) } else none
    | _ => none
  | .timeout w =>
    match s.ph w with
    | .waiting (.retry _) => if w < n then some { s with ph := upd s.ph w .idle } else none
    | _ => none
  | .enqueue j v =>
    if j.step = 0 then wakeOne n { s with ready := s.ready ++ [j], queued := s.queued + 1, qft := s.qft + 1 } v
    else none
  | .doWake w v =>
    match s.ph w with
    | .running r =>
      if w < n ∧ r.owed = true then wakeOne n { s with ph := upd s.ph w (.running { r with owed := false }) } v
      else none
    | _ => none
  | .block w =>
    match s.ph w with
    | .running r =>
      if w < n ∧ r.owed = false ∧ r.blocked = false ∧ r.job.kind = .blocking then
        some { s with ph := upd s.ph w (.running { r with blocked := true }) }
      else none
    | _ => none
  | .unblock w =>
    match s.ph w with
    | .running r =>
      if w < n ∧ r.blocked = true then some { s with ph := upd s.ph w (.running { r with blocked := false }) }
      else none
    | _ => none
  | .finish w rc =>
    match s.ph w with
    | .running r =>
      if ¬ w < n ∨ r.owed = true ∨ r.blocked = true then none
      else if r.job.kind = .flock ∧ r.stopAtPick = true then some (complete s w r.job.jid (-125))
      else if r.job.kind = .flock ∧ rc = -11 then some (deferJob s w r.job)
      else some (complete s w r.job.jid rc)
    | _ => none
  | .tick d => some { s with now := s.now + d }
  | .stop => some (wakeAll { s with stopping := true, qft := s.qft + 1 })
  | .kick => if s.stopping = true then some (wakeAll { s with qft := s.qft + 1 }) else none

/-- One enabled step. -/
def Step (m : Mut) (n : Nat) (s s' : St) : Prop := ∃ a, exec m n s a = some s'

/-- States reachable from `St.init` with `n` workers. -/
inductive Reachable (m : Mut) (n : Nat) : St → Prop where
  | init : Reachable m n St.init
  | step {s s' : St} : Reachable m n s → Step m n s s' → Reachable m n s'

/-- Run a list of actions, failing if any is not enabled. -/
def run (m : Mut) (n : Nat) : St → List Act → Option St
  | s, [] => some s
  | s, a :: as => match exec m n s a with
    | some s' => run m n s' as
    | none => none

/-! Phase predicates. -/
/-- At the loop head. -/
def Ph.isIdle : Ph → Bool
  | .idle => true
  | _ => false

/-- Owes the handoff `FUTEX_WAKE`. -/
def Ph.owed : Ph → Bool
  | .running r => r.owed
  | _ => false

/-- Executing a job popped from a deferred FIFO. -/
def Ph.drains : Ph → Bool
  | .running r => r.fromDef
  | _ => false

/-- Sleeping (or about to sleep) on the retry timer. -/
def Ph.timer : Ph → Bool
  | .preWait _ (.retry _) => true
  | .waiting (.retry _) => true
  | _ => false

/-- About to enter an untimed `FUTEX_WAIT` whose snapshot still matches the futex word. -/
def Ph.preFresh (q : Nat) : Ph → Bool
  | .preWait seq .untimed => seq == q
  | _ => false

/-- Asleep in the kernel without a timeout. -/
def Ph.waitUntimed : Ph → Bool
  | .waiting .untimed => true
  | _ => false

/-- Exited after `acr_lib_stopping`. -/
def Ph.isExited : Ph → Bool
  | .exited => true
  | _ => false

/-- Running a job that is blocked (for example on an idle pipe). -/
def Ph.isBlocked : Ph → Bool
  | .running r => r.blocked
  | _ => false

/-- The retry timer is in `(0, 5 ms]`. -/
def TimerOk : Ph → Prop
  | .preWait _ (.retry ns) => 0 < ns ∧ ns ≤ 5000000
  | .waiting (.retry ns) => 0 < ns ∧ ns ≤ 5000000
  | _ => True

/-- A futex snapshot never exceeds the futex word. -/
def SeqOk (q : Nat) : Ph → Prop
  | .preWait seq _ => seq ≤ q
  | _ => True

/-- A job picked under stop, and an exited worker, imply `acr_lib_stopping`. -/
def StopOk (stopping : Bool) : Ph → Prop
  | .running r => r.stopAtPick = true → stopping = true
  | .exited => stopping = true
  | _ => True

/-- Non-decreasing deadlines. -/
def SortedDl (l : List (Job × Nat)) : Prop := List.Pairwise (fun a b => a.2 ≤ b.2) l

/-- Inductive invariant of the faithful slow lane: exact counters, sorted and bounded FIFOs, owner token
    discipline (drainer `wid + 1`, timer `-(wid + 1)`, holder idle or active), bounded timers, snapshot
    and stop bookkeeping, the two no-stranding clauses and the exit clause. -/
structure Inv (n : Nat) (s : St) : Prop where
  qcnt : s.queued = s.ready.length
  dcnt : s.deferred = s.short.length + s.long.length
  sortS : SortedDl s.short
  sortL : SortedDl s.long
  boundS : ∀ e ∈ s.short, e.2 ≤ s.now + 5000000
  boundL : ∀ e ∈ s.long, e.2 ≤ s.now + 25000000
  drains : ∀ w, w < n → (s.ph w).drains = true → s.owner = tok w
  timer : ∀ w, w < n → (s.ph w).timer = true → s.owner = -tok w
  pos : 0 < s.owner → ∃ w, w < n ∧ s.owner = tok w ∧ ((s.ph w).isIdle = true ∨ (s.ph w).drains = true)
  neg : s.owner < 0 → ∃ w, w < n ∧ s.owner = -tok w ∧ ((s.ph w).isIdle = true ∨ (s.ph w).timer = true)
  tmr : ∀ w, w < n → TimerOk (s.ph w)
  seq : ∀ w, w < n → SeqOk s.qft (s.ph w)
  stp : ∀ w, w < n → StopOk s.stopping (s.ph w)
  invA : s.owner = 0 → 0 < s.deferred →
    (∃ v, v < n ∧ (s.ph v).isIdle = true) ∨ (∀ w, w < n → (s.ph w).preFresh s.qft = false)
  invB : s.owner = 0 → 0 < s.deferred →
    (∃ v, v < n ∧ ((s.ph v).isIdle = true ∨ (s.ph v).owed = true)) ∨
    (∀ w, w < n → (s.ph w).waitUntimed = false)
  exitAll : (∀ w, w < n → (s.ph w).isExited = true) → s.deferred = 0

/-- Tokens are positive. -/
theorem tok_pos (w : Nat) : 0 < tok w := by unfold tok; omega
/-- Tokens identify workers. -/
theorem tok_inj {v w : Nat} (h : tok v = tok w) : v = w := by unfold tok at h; omega
/-- A drain token never equals a timer token. -/
theorem tok_ne_neg (v w : Nat) : tok v ≠ -tok w := by unfold tok; omega

/-- The faithful runtime performs every owner store. -/
@[simp] private theorem setOwner_f (o v : Int) : setOwner .faithful o v = v := by simp [setOwner]

/-- Faithful eligibility. -/
private theorem elig_f {who : Int} {w : Nat} :
    elig .faithful who w ↔ (who = 0 ∨ who = tok w ∨ who = -tok w) := by
  simp [elig]

/-- No candidate iff both FIFOs are empty. -/
theorem retryHead_none {sh lg : List (Job × Nat)} :
    retryHead sh lg = none ↔ sh = [] ∧ lg = [] := by
  cases sh <;> cases lg <;> simp [retryHead] <;> split <;> simp

/-- The candidate is the head of the FIFO it names. -/
theorem retryHead_some {sh lg : List (Job × Nat)} {j : Job} {dl : Nat} {t : Tier}
    (h : retryHead sh lg = some (j, dl, t)) :
    (t = .short ∧ sh.head? = some (j, dl)) ∨ (t = .long ∧ lg.head? = some (j, dl)) := by
  cases sh <;> cases lg <;> simp only [retryHead] at h <;> (try split at h) <;> simp at h <;>
    (rw [<- h.1, <- h.2.1, <- h.2.2]; simp)

/-- Another worker never drains or arms the retry timer while worker `w` is eligible. -/
theorem elig_no_others {n : Nat} {s : St} {w v : Nat} (hi : Inv n s) (he : elig .faithful s.owner w)
    (hv : v < n) (hvw : v ≠ w) : (s.ph v).drains = false ∧ (s.ph v).timer = false := by
  rw [elig_f] at he; unfold tok at he
  constructor <;> refine Bool.eq_false_iff.mpr fun hd => ?_
  . have := hi.drains v hv hd; unfold tok at this; omega
  . have := hi.timer v hv hd; unfold tok at this; omega

/-- No candidate means the worker is ineligible or nothing is deferred. -/
private theorem firstOf_none_f {n : Nat} {s : St} {w : Nat} (hi : Inv n s)
    (h : firstOf .faithful s w = none) : ¬ elig .faithful s.owner w ∨ s.deferred = 0 := by
  unfold firstOf at h; split at h
  . rw [retryHead_none] at h; have := hi.dcnt; simp [h.1, h.2] at this; exact Or.inr this
  . rename_i hc
    exact if he : elig .faithful s.owner w then
      Or.inr (Decidable.byContradiction fun hd => hc (And.intro he hd)) else Or.inl he

/-- Faithful form of `own0`. -/
private theorem own0_f (s : St) (w : Nat) :
    own0 .faithful s w = if elig .faithful s.owner w ∧ s.deferred = 0 ∧ s.owner ≠ 0 then 0 else s.owner := by
  simp [own0]

/-- Per-worker obligations of a step that changes only worker phases (and the completion log). -/
structure PhOk (q : Nat) (st : Bool) (p p' : Ph) : Prop where
  drains : p'.drains = true → p.drains = true
  timer : p'.timer = true → p.timer = true
  posW : (p.isIdle = true ∨ p.drains = true) → (p'.isIdle = true ∨ p'.drains = true)
  negW : (p.isIdle = true ∨ p.timer = true) → (p'.isIdle = true ∨ p'.timer = true)
  tmr : TimerOk p → TimerOk p'
  seq : SeqOk q p → SeqOk q p'
  stp : StopOk st p → StopOk st p'
  fresh : p'.preFresh q = true → p.preFresh q = true
  idle : p.isIdle = true → p'.isIdle = true
  exit : p'.isExited = true → p.isExited = true

/-- An unchanged phase meets every obligation. -/
private theorem PhOk.refl (q : Nat) (st : Bool) (p : Ph) : PhOk q st p p :=
  ⟨id, id, id, id, id, id, id, id, id, id⟩

/-- A phase-only step that meets `PhOk` for every worker and keeps the second no-stranding clause
    preserves `Inv`. -/
private theorem inv_ph {n : Nat} {s : St} (ph' : Nat → Ph) (dl : List (Nat × Int)) (hi : Inv n s)
    (hok : ∀ w, w < n → PhOk s.qft s.stopping (s.ph w) (ph' w))
    (hB : s.owner = 0 → 0 < s.deferred →
      (∃ v, v < n ∧ ((ph' v).isIdle = true ∨ (ph' v).owed = true)) ∨
      (∀ w, w < n → (ph' w).waitUntimed = false)) :
    Inv n { s with ph := ph', doneLog := dl } := by
  refine { hi with
    drains := fun w hw h => hi.drains w hw ((hok w hw).drains h)
    timer := fun w hw h => hi.timer w hw ((hok w hw).timer h)
    pos := fun h => (hi.pos h).imp fun w hw => And.intro hw.1 (And.intro hw.2.1 ((hok w hw.1).posW hw.2.2))
    neg := fun h => (hi.neg h).imp fun w hw => And.intro hw.1 (And.intro hw.2.1 ((hok w hw.1).negW hw.2.2))
    tmr := fun w hw => (hok w hw).tmr (hi.tmr w hw)
    seq := fun w hw => (hok w hw).seq (hi.seq w hw)
    stp := fun w hw => (hok w hw).stp (hi.stp w hw)
    invA := fun ho hd => (hi.invA ho hd).imp (fun e => e.imp fun v hv => And.intro hv.1 ((hok v hv.1).idle hv.2))
      fun hf w hw => Bool.eq_false_iff.mpr fun h => by have := (hok w hw).fresh h; rw [hf w hw] at this; cases this
    invB := hB
    exitAll := fun hall => hi.exitAll fun w hw => (hok w hw).exit (hall w hw) }

/-- The second no-stranding clause survives a phase-only step that creates in-kernel waiters only from
    fresh snapshots and keeps idle or owing workers. -/
private theorem invB_ph {n : Nat} {s : St} (ph' : Nat → Ph) (hi : Inv n s)
    (hok : ∀ w, w < n → PhOk s.qft s.stopping (s.ph w) (ph' w))
    (hwu : ∀ w, w < n → (ph' w).waitUntimed = true →
      (s.ph w).waitUntimed = true ∨ (s.ph w).preFresh s.qft = true)
    (hio : ∀ w, w < n → ((s.ph w).isIdle = true ∨ (s.ph w).owed = true) →
      ((ph' w).isIdle = true ∨ (ph' w).owed = true)) :
    s.owner = 0 → 0 < s.deferred →
      (∃ v, v < n ∧ ((ph' v).isIdle = true ∨ (ph' v).owed = true)) ∨
      (∀ w, w < n → (ph' w).waitUntimed = false) := by
  intro ho hd
  refine (hi.invB ho hd).elim (fun e => Or.inl (e.imp fun v hv => And.intro hv.1 (hio v hv.1 hv.2))) fun hB => ?_
  refine (hi.invA ho hd).elim (fun e => Or.inl (e.imp fun v hv => And.intro hv.1 (Or.inl ((hok v hv.1).idle hv.2))))
    fun hA => Or.inr fun w hw => Bool.eq_false_iff.mpr fun h => ?_
  rcases hwu w hw h with h1 | h1
  . rw [hB w hw] at h1; cases h1
  . rw [hA w hw] at h1; cases h1

/-- Returning a worker to its loop head meets every obligation. -/
private theorem phok_to_idle (q : Nat) (st : Bool) (p : Ph) : PhOk q st p .idle := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Ph.drains, Ph.timer, Ph.isIdle, Ph.preFresh, Ph.isExited, TimerOk, SeqOk, StopOk]

-- A clause that holds at the updated worker and at every other worker holds after a one-worker update.
private theorem upd_cases {n w : Nat} {ph : Nat -> Ph} {p : Ph} (P : Nat -> Ph -> Prop) (h1 : P w p)
    (h2 : forall v, v < n -> Not (v = w) -> P v (ph v)) : forall v, v < n -> P v (upd ph w p v) := by
  intro v hv; by_cases e : v = w
  . subst e; rw [upd_same]; exact h1
  . rw [upd_other _ _ e]; exact h2 v hv e

/-- A single-worker update meets the obligations of every worker. -/
private theorem phok_upd {n q : Nat} {st : Bool} {ph : Nat → Ph} {w : Nat} {p' : Ph}
    (h : PhOk q st (ph w) p') : ∀ v, v < n → PhOk q st (ph v) (upd ph w p' v) := by
  exact upd_cases (fun v p => PhOk q st (ph v) p) h fun _ _ _ => PhOk.refl _ _ _

/-- Updating `owed` or `blocked` of a running job meets every obligation. -/
private theorem phok_run (q : Nat) (st : Bool) (r : Run) (r' : Run) (hd : r'.fromDef = r.fromDef)
    (hs : r'.stopAtPick = r.stopAtPick) : PhOk q st (.running r) (.running r') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Ph.drains, Ph.timer, Ph.isIdle, Ph.preFresh, Ph.isExited, TimerOk, SeqOk, StopOk, hd, hs]

/-- An update to a phase that is not an untimed kernel wait creates no new one. -/
private theorem waitU_upd {ph : Nat → Ph} {w : Nat} {p' : Ph} (q : Nat) (hp : p'.waitUntimed = false) :
    ∀ v, (upd ph w p' v).waitUntimed = true → (ph v).waitUntimed = true ∨ (ph v).preFresh q = true := by
  intro v h
  by_cases hv : v = w
  · subst hv; rw [upd_same, hp] at h; cases h
  · rw [upd_other _ _ hv] at h; exact Or.inl h

/-- A single-worker update that keeps that worker idle or owing keeps every such witness. -/
private theorem io_upd {ph : Nat → Ph} {w : Nat} {p' : Ph}
    (hp : ((ph w).isIdle = true ∨ (ph w).owed = true) → (p'.isIdle = true ∨ p'.owed = true)) :
    ∀ v, ((ph v).isIdle = true ∨ (ph v).owed = true) →
      ((upd ph w p' v).isIdle = true ∨ (upd ph w p' v).owed = true) := by
  intro v h
  by_cases hv : v = w
  · subst hv; rw [upd_same]; exact hp h
  · rw [upd_other _ _ hv]; exact h

/-- `futexWait`: a stale snapshot returns at once, a fresh one enters the kernel wait queue. -/
theorem inv_futexWait {n : Nat} {s : St} {w seq : Nat} {t : Timer} (hi : Inv n s)
    (hp : s.ph w = .preWait seq t) :
    Inv n { s with ph := upd s.ph w (if seq = s.qft then .waiting t else .idle) } := by
  split
  . rename_i heq; subst heq
    have hok : PhOk s.qft s.stopping (s.ph w) (.waiting t) := by
      rw [hp]; constructor <;> cases t <;>
        simp [Ph.drains, Ph.timer, Ph.isIdle, Ph.preFresh, Ph.isExited, TimerOk, SeqOk, StopOk]
    exact inv_ph _ s.doneLog hi (phok_upd hok) (invB_ph _ hi (phok_upd hok)
      (upd_cases (fun v p => p.waitUntimed = true -> (s.ph v).waitUntimed = true \/ (s.ph v).preFresh s.qft = true)
        (by rw [hp]; cases t <;> simp [Ph.waitUntimed, Ph.preFresh]) fun _ _ _ h => Or.inl h)
      (fun v _ h => io_upd (by rw [hp]; simp [Ph.isIdle, Ph.owed]) v h))
  . have hok := phok_upd (n := n) (ph := s.ph) (w := w) (phok_to_idle s.qft s.stopping (s.ph w))
    exact inv_ph _ s.doneLog hi hok (invB_ph _ hi hok (fun v _ => waitU_upd s.qft (by rfl) v)
      (fun v _ h => io_upd (fun _ => Or.inl rfl) v h))

/-- Moving one worker to `idle` (timeout, completion) preserves the invariant. -/
theorem inv_to_idle {n : Nat} {s : St} {w : Nat} (dl : List (Nat × Int)) (hi : Inv n s) :
    Inv n { s with ph := upd s.ph w .idle, doneLog := dl } := by
  have hok := phok_upd (n := n) (ph := s.ph) (w := w) (phok_to_idle s.qft s.stopping (s.ph w))
  exact inv_ph _ dl hi hok (invB_ph _ hi hok (fun v _ => waitU_upd s.qft (by rfl) v)
    (fun v _ h => io_upd (fun _ => Or.inl rfl) v h))

/-- Toggling `blocked` on a running worker preserves the invariant. -/
theorem inv_run_upd {n : Nat} {s : St} {w : Nat} {r r' : Run} (hi : Inv n s) (hp : s.ph w = .running r)
    (hd : r'.fromDef = r.fromDef) (hs : r'.stopAtPick = r.stopAtPick) (ho : r'.owed = r.owed) :
    Inv n { s with ph := upd s.ph w (.running r') } := by
  have h0 : PhOk s.qft s.stopping (s.ph w) (.running r') := by rw [hp]; exact phok_run _ _ _ _ hd hs
  have hok := phok_upd (n := n) h0
  exact inv_ph _ s.doneLog hi hok (invB_ph _ hi hok (fun v _ => waitU_upd s.qft (by rfl) v)
    (fun v _ h => io_upd (by rw [hp]; simp [Ph.isIdle, Ph.owed, ho]) v h))

/-- Shape of a successful `FUTEX_WAKE(1)`. -/
private theorem wakeOne_some {n : Nat} {s s' : St} {v : Option Nat} (h : wakeOne n s v = some s') :
    (∃ u, u < n ∧ isWaiting (s.ph u) = true ∧ s' = { s with ph := upd s.ph u .idle }) ∨
    (s' = s ∧ ∀ u, u < n → isWaiting (s.ph u) = false) := by
  cases v with
  | some u =>
    simp only [wakeOne] at h; split at h <;> cases h; rename_i hc
    exact Or.inl (Exists.intro u (And.intro hc.1 (And.intro hc.2 rfl)))
  | none =>
    simp only [wakeOne] at h; split at h <;> cases h; rename_i hc
    exact Or.inr (And.intro rfl fun u hu => by simpa using (List.all_eq_true.mp hc) u (List.mem_range.mpr hu))

-- A worker that is not in a kernel wait is not in an untimed one.
private theorem waitU_of {p : Ph} (h : isWaiting p = false) : p.waitUntimed = false := by
  cases p <;> simp_all [isWaiting, Ph.waitUntimed]

/-- `doWake`: the deferred `FUTEX_WAKE` after a handoff clears the owed flag and wakes one waiter. -/
theorem inv_doWake {n : Nat} {s s' : St} {w : Nat} {r : Run} {v : Option Nat} (hi : Inv n s)
    (hw : w < n) (hp : s.ph w = .running r)
    (h : wakeOne n { s with ph := upd s.ph w (.running { r with owed := false }) } v = some s') :
    Inv n s' := by
  have _ := hw
  have hok1 := phok_upd (n := n) (show PhOk s.qft s.stopping (s.ph w) (.running { r with owed := false }) by
    rw [hp]; exact phok_run _ _ _ _ rfl rfl)
  rcases wakeOne_some h with hu | hu
  . cases hu with
    | intro u hu =>
      rw [hu.2.2]
      exact inv_ph (s := s) _ s.doneLog hi
        (upd_cases (fun v p => PhOk s.qft s.stopping (s.ph v) p) (phok_to_idle _ _ _) fun v hv _ => hok1 v hv)
        (fun _ _ => Or.inl (Exists.intro u (And.intro hu.1 (Or.inl (by rw [upd_same]; rfl)))))
  . rw [hu.1]
    exact inv_ph _ s.doneLog hi hok1 (fun _ _ => Or.inr fun x hx => waitU_of (hu.2 x hx))

/-- `FUTEX_WAKE(1)` preserves `Inv`. -/
theorem inv_wakeOne {n : Nat} {s s' : St} {v : Option Nat} (hi : Inv n s) (h : wakeOne n s v = some s') :
    Inv n s' := by
  rcases wakeOne_some h with ⟨u, _, _, rfl⟩ | ⟨rfl, _⟩
  · exact inv_to_idle (w := u) s.doneLog hi
  · exact hi

/-- A futex bump keeps snapshots below the futex word. -/
private theorem seqOk_succ {q : Nat} {p : Ph} (h : SeqOk q p) : SeqOk (q + 1) p := by
  cases p <;> simp_all [SeqOk]; omega

/-- After a futex bump no snapshot is fresh. -/
private theorem preFresh_succ {q : Nat} {p : Ph} (h : SeqOk q p) : p.preFresh (q + 1) = false := by
  cases p with
  | preWait seq t => cases t <;> simp_all [SeqOk, Ph.preFresh]; omega
  | _ => rfl

/-- Bumping `acr_dio_q_futex` (with an optional ready append) preserves the invariant: every
    snapshot taken before the bump becomes stale. -/
theorem inv_bump {n : Nat} {s : St} (js : List Job) (hi : Inv n s) :
    Inv n { s with ready := s.ready ++ js, queued := s.queued + js.length, qft := s.qft + 1 } := by
  refine ⟨?_, hi.dcnt, hi.sortS, hi.sortL, hi.boundS, hi.boundL, hi.drains, hi.timer, hi.pos, hi.neg,
    hi.tmr, ?_, hi.stp, ?_, hi.invB, hi.exitAll⟩
  · simp [hi.qcnt]
  · intro w hw; exact seqOk_succ (hi.seq w hw)
  · intro _ _; right; intro w hw; exact preFresh_succ (hi.seq w hw)

/-- Raising `acr_lib_stopping` preserves `Inv`. -/
theorem inv_stopping {n : Nat} {s : St} (hi : Inv n s) : Inv n { s with stopping := true } := by
  refine ⟨hi.qcnt, hi.dcnt, hi.sortS, hi.sortL, hi.boundS, hi.boundL, hi.drains, hi.timer, hi.pos, hi.neg,
    hi.tmr, hi.seq, ?_, hi.invA, hi.invB, hi.exitAll⟩
  intro w hw; have := hi.stp w hw
  cases h : s.ph w <;> simp [StopOk]

/-- `FUTEX_WAKE(INT_MAX)` preserves `Inv`. -/
theorem inv_wakeAll {n : Nat} {s : St} (hi : Inv n s) : Inv n (wakeAll s) := by
  refine inv_ph _ s.doneLog hi (fun w _ => ?_) (fun _ _ => Or.inr fun w _ => ?_) <;> split
  . exact phok_to_idle _ _ _
  . exact PhOk.refl _ _ _
  . rfl
  . rename_i h; exact waitU_of (Bool.eq_false_iff.mpr h)

/-- Advancing the clock preserves `Inv`. -/
theorem inv_tick {n : Nat} {s : St} (d : Nat) (hi : Inv n s) : Inv n { s with now := s.now + d } := by
  refine ⟨hi.qcnt, hi.dcnt, hi.sortS, hi.sortL, ?_, ?_, hi.drains, hi.timer, hi.pos, hi.neg,
    hi.tmr, hi.seq, hi.stp, hi.invA, hi.invB, hi.exitAll⟩
  · intro e he; have := hi.boundS e he; simp; omega
  · intro e he; have := hi.boundL e he; simp; omega

/-- Appending a deadline no earlier than every queued one keeps a FIFO sorted. -/
private theorem sorted_append {l : List (Job × Nat)} {e : Job × Nat} (hs : SortedDl l)
    (hb : ∀ x ∈ l, x.2 ≤ e.2) : SortedDl (l ++ [e]) := by
  unfold SortedDl at *
  rw [List.pairwise_append]
  refine ⟨hs, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb'; simp at hb'; subst hb'; exact hb a ha

/-- A deferred flock re-enters its fixed-delay FIFO in deadline order; the worker returns to its loop. -/
theorem inv_defer {n : Nat} {s : St} {w : Nat} {r : Run} (hi : Inv n s) (hw : w < n) :
    Inv n (deferJob s w r.job) := by
  have h0 := inv_to_idle (w := w) s.doneLog hi
  have hid : (upd s.ph w .idle w).isIdle = true := by rw [upd_same]; rfl
  have hx : (forall v, v < n -> (upd s.ph w .idle v).isExited = true) -> False := fun hall => by
    have := hall w hw; rw [upd_same] at this; cases this
  cases ht : deferTier r.job.step s.deferred <;> simp only [deferJob, ht]
  . refine { h0 with
      dcnt := by simp [hi.dcnt]; omega
      sortS := sorted_append hi.sortS fun x hx => by have := hi.boundS x hx; simp [delay]; omega
      boundS := fun e he => (List.mem_append.mp he).elim (hi.boundS e) fun he => by
        rw [List.mem_singleton.mp he]; simp [delay]
      invA := fun _ _ => Or.inl (Exists.intro w (And.intro hw hid))
      invB := fun _ _ => Or.inl (Exists.intro w (And.intro hw (Or.inl hid)))
      exitAll := fun hall => (hx hall).elim }
  . refine { h0 with
      dcnt := by simp [hi.dcnt]; omega
      sortL := sorted_append hi.sortL fun x hx => by have := hi.boundL x hx; simp [delay]; omega
      boundL := fun e he => (List.mem_append.mp he).elim (hi.boundL e) fun he => by
        rw [List.mem_singleton.mp he]; simp [delay]
      invA := fun _ _ => Or.inl (Exists.intro w (And.intro hw hid))
      invB := fun _ _ => Or.inl (Exists.intro w (And.intro hw (Or.inl hid)))
      exitAll := fun hall => (hx hall).elim }

/-- The loop head either keeps the owner word or clears an eligible token. -/
private theorem own0_eq_or_zero (s : St) (w : Nat) :
    own0 .faithful s w = s.owner ∨ (own0 .faithful s w = 0 ∧ elig .faithful s.owner w) := by
  rw [own0_f]; split
  · rename_i h; exact Or.inr ⟨rfl, h.1⟩
  · exact Or.inl rfl

/-- Without a candidate the loop head clears the owner only when nothing is deferred, and otherwise keeps
    someone else's token. -/
private theorem own0_none {n : Nat} {s : St} {w : Nat} (hi : Inv n s) (hF : firstOf .faithful s w = none) :
    (own0 .faithful s w = 0 → s.deferred = 0) ∧
    (own0 .faithful s w ≠ 0 → own0 .faithful s w = s.owner ∧ ¬ elig .faithful s.owner w) := by
  rw [own0_f]
  rcases firstOf_none_f hi hF with he | hd
  . have hne : Not (s.owner = 0) := fun h => he (elig_f.mpr (Or.inl h))
    simp [he, hne]
  . split
    . exact And.intro (fun _ => hd) fun h => absurd rfl h
    . rename_i hc; exact And.intro (fun _ => hd) fun h => And.intro rfl fun he => hc (And.intro he (And.intro hd h))

/-- A candidate exists only for an eligible worker with deferred work. -/
private theorem firstOf_some_elig {s : St} {w : Nat} {f : Job × Nat × Tier}
    (h : firstOf .faithful s w = some f) : elig .faithful s.owner w ∧ s.deferred ≠ 0 := by
  unfold firstOf at h; split at h
  · rename_i hc; exact hc
  · cases h

/-- A candidate is the retry head. -/
private theorem firstOf_some {s : St} {w : Nat} {f : Job × Nat × Tier}
    (h : firstOf .faithful s w = some f) : retryHead s.short s.long = some f := by
  unfold firstOf at h; split at h
  · exact h
  · cases h

/-- Another worker's drain or timer token is never cleared by the loop head. -/
private theorem own0_frame {n : Nat} {s : St} {w v : Nat} (hi : Inv n s) (hv : v < n) (hvw : v ≠ w)
    (h : (s.ph v).drains = true ∨ (s.ph v).timer = true) : own0 .faithful s w = s.owner := by
  rcases own0_eq_or_zero s w with h1 | ⟨_, he⟩
  · exact h1
  · have := elig_no_others hi he hv hvw
    rcases h with h | h <;> simp_all

/-- Phase update at another worker. -/
private theorem upd_ph_other {ph : Nat → Ph} {w v : Nat} {p : Ph} (h : v ≠ w) : upd ph w p v = ph v :=
  upd_other ph p h

-- The per-worker timer, snapshot and stop clauses survive a one-worker update that meets them at `w`.
private theorem upd_wk {n w q : Nat} {s : St} {p : Ph} (hi : Inv n s) (hq : forall v, v < n -> SeqOk q (s.ph v))
    (h1 : TimerOk p) (h2 : SeqOk q p) (h3 : StopOk s.stopping p) :
    (forall v, v < n -> TimerOk (upd s.ph w p v)) /\ (forall v, v < n -> SeqOk q (upd s.ph w p v)) /\
      (forall v, v < n -> StopOk s.stopping (upd s.ph w p v)) :=
  And.intro (upd_cases (fun _ p => TimerOk p) h1 fun v hv _ => hi.tmr v hv)
    (And.intro (upd_cases (fun _ p => SeqOk q p) h2 fun v hv _ => hq v hv)
      (upd_cases (fun _ p => StopOk s.stopping p) h3 fun v hv _ => hi.stp v hv))

-- An exited worker is neither idle, nor draining, nor on the retry timer.
private theorem exited_flags {p : Ph} (h : p.isExited = true) :
    p.isIdle = false /\ p.drains = false /\ p.timer = false := by
  cases p <;> simp [Ph.isExited, Ph.isIdle, Ph.drains, Ph.timer] at h |-

-- Without a candidate, a pass that puts `w` in a phase that neither drains nor times preserves `Inv`.
private theorem inv_release {n w : Nat} {s : St} {p : Ph} (rd : List Job) (qd : Nat) (lr : Nat -> Bool)
    (hi : Inv n s) (hq : qd = rd.length) (hF : firstOf .faithful s w = none)
    (hd : p.drains = false) (ht : p.timer = false) (h1 : TimerOk p) (h2 : SeqOk s.qft p)
    (h3 : StopOk s.stopping p) :
    Inv n { s with ready := rd, queued := qd, owner := own0 .faithful s w, lastReady := lr, ph := upd s.ph w p } := by
  have k := upd_wk (w := w) hi hi.seq h1 h2 h3
  have hz := (own0_none hi hF).1
  have ne : forall v, Not (elig .faithful s.owner w) -> (s.owner = tok v \/ s.owner = -tok v) -> Not (v = w) :=
    fun v hne ho e => hne (elig_f.mpr (Or.inr (by rw [<- e]; exact ho)))
  have pos : 0 < own0 .faithful s w -> exists v, v < n /\ own0 .faithful s w = tok v /\
      ((upd s.ph w p v).isIdle = true \/ (upd s.ph w p v).drains = true) := fun h => by
    have k2 := (own0_none hi hF).2 (by omega); rw [k2.1] at h |-
    exact (hi.pos h).imp fun v hv => And.intro hv.1 (And.intro hv.2.1
      (by rw [upd_other _ _ (ne v k2.2 (Or.inl hv.2.1))]; exact hv.2.2))
  have neg : own0 .faithful s w < 0 -> exists v, v < n /\ own0 .faithful s w = -tok v /\
      ((upd s.ph w p v).isIdle = true \/ (upd s.ph w p v).timer = true) := fun h => by
    have k2 := (own0_none hi hF).2 (by omega); rw [k2.1] at h |-
    exact (hi.neg h).imp fun v hv => And.intro hv.1 (And.intro hv.2.1
      (by rw [upd_other _ _ (ne v k2.2 (Or.inr hv.2.1))]; exact hv.2.2))
  refine { hi with
    qcnt := hq, tmr := k.1, seq := k.2.1, stp := k.2.2, pos := pos, neg := neg
    drains := upd_cases (fun v q => q.drains = true -> own0 .faithful s w = tok v) (by rw [hd]; intro h; cases h)
      fun v hv e h => by rw [own0_frame hi hv e (Or.inl h)]; exact hi.drains v hv h
    timer := upd_cases (fun v q => q.timer = true -> own0 .faithful s w = -tok v) (by rw [ht]; intro h; cases h)
      fun v hv e h => by rw [own0_frame hi hv e (Or.inr h)]; exact hi.timer v hv h
    invA := fun h hd => by dsimp only at hd; have := hz h; omega
    invB := fun h hd => by dsimp only at hd; have := hz h; omega
    exitAll := fun hall => by
      rcases Int.lt_trichotomy (own0 .faithful s w) 0 with hl | hl | hl
      . cases neg hl with
        | intro v hv => have := exited_flags (hall v hv.1); rcases hv.2.2 with h | h <;> simp [this] at h
      . exact hz hl
      . cases pos hl with
        | intro v hv => have := exited_flags (hall v hv.1); rcases hv.2.2 with h | h <;> simp [this] at h }

-- An eligible worker that takes the nonzero token `o` in a phase that carries it preserves `Inv`.
private theorem inv_claim {n w : Nat} {s : St} {p : Ph} {o : Int} (lr : Nat -> Bool) (hi : Inv n s) (hw : w < n)
    (he : elig .faithful s.owner w) (ho : Not (o = 0)) (hd : p.drains = true -> o = tok w)
    (ht : p.timer = true -> o = -tok w) (hpos : 0 < o -> o = tok w /\ p.drains = true)
    (hneg : o < 0 -> o = -tok w /\ p.timer = true) (h1 : TimerOk p) (h2 : SeqOk s.qft p)
    (h3 : StopOk s.stopping p) (hx : p.isExited = false) :
    Inv n { s with owner := o, lastReady := lr, ph := upd s.ph w p } := by
  have k := upd_wk (w := w) hi hi.seq h1 h2 h3
  have hu : upd s.ph w p w = p := upd_same _ _ _
  refine { hi with
    tmr := k.1, seq := k.2.1, stp := k.2.2, invA := fun h => absurd h ho, invB := fun h => absurd h ho
    drains := upd_cases (fun v q => q.drains = true -> o = tok v) hd fun v hv e h => by
      rw [(elig_no_others hi he hv e).1] at h; cases h
    timer := upd_cases (fun v q => q.timer = true -> o = -tok v) ht fun v hv e h => by
      rw [(elig_no_others hi he hv e).2] at h; cases h
    pos := fun h => Exists.intro w (And.intro hw (And.intro (hpos h).1 (by
      dsimp only; rw [hu]; exact Or.inr (hpos h).2)))
    neg := fun h => Exists.intro w (And.intro hw (And.intro (hneg h).1 (by
      dsimp only; rw [hu]; exact Or.inr (hneg h).2)))
    exitAll := fun hall => by have := hall w hw; dsimp only at this; rw [hu, hx] at this; cases this }

-- Popping the head of a deferred FIFO keeps the counter exact and both FIFOs sorted and bounded.
private theorem inv_pop {n : Nat} {s : St} {t : Tier} {e : Prod Job Nat} (hi : Inv n s)
    (hh : (t = .short /\ s.short.head? = some e) \/ (t = .long /\ s.long.head? = some e)) :
    Inv n { popTier s t with deferred := s.deferred - 1 } := by
  rcases hh with hh | hh <;> cases hh.1 <;> simp only [popTier]
  . have : 0 < s.short.length := by cases hs : s.short <;> simp_all
    refine { hi with
      dcnt := by simp [hi.dcnt]; omega
      sortS := hi.sortS.sublist (List.tail_sublist _), boundS := fun x hx => hi.boundS x (List.mem_of_mem_tail hx)
      invA := fun h1 h2 => hi.invA h1 (by dsimp only at h2; omega)
      invB := fun h1 h2 => hi.invB h1 (by dsimp only at h2; omega)
      exitAll := fun h => by have := hi.exitAll h; dsimp only; omega }
  . have : 0 < s.long.length := by cases hs : s.long <;> simp_all
    refine { hi with
      dcnt := by simp [hi.dcnt]; omega
      sortL := hi.sortL.sublist (List.tail_sublist _), boundL := fun x hx => hi.boundL x (List.mem_of_mem_tail hx)
      invA := fun h1 h2 => hi.invA h1 (by dsimp only at h2; omega)
      invB := fun h1 h2 => hi.invB h1 (by dsimp only at h2; omega)
      exitAll := fun h => by have := hi.exitAll h; dsimp only; omega }

/-- Outcome 1 of the locked section: take a ready job, handing the retry role off with a wake. -/
theorem inv_takeReady {n : Nat} {s : St} {w : Nat} {j : Job} (hi : Inv n s) (hw : w < n)
    (hid : s.ph w = .idle) (hj : s.ready.head? = some j) :
    Inv n (takeReady .faithful s w j (firstOf .faithful s w)) := by
  have _ := And.intro hid hj
  cases hF : firstOf .faithful s w with
  | none =>
    exact inv_release (p := .running (Run.mk j false s.stopping false false)) s.ready.tail (s.queued - 1)
      (upd s.lastReady w true) hi (by simp [hi.qcnt]) hF rfl rfl trivial trivial fun h => h
  | some f =>
    have he := (firstOf_some_elig hF).1
    have k := upd_wk (w := w) (p := .running (Run.mk j false s.stopping true false)) hi
      (fun v hv => seqOk_succ (hi.seq v hv)) trivial trivial fun h => h
    have hu : forall p, upd s.ph w p w = p := fun p => upd_same _ _ _
    simp only [takeReady, Option.isSome_some, Bool.true_and, setOwner_f]
    exact { hi with
      qcnt := by simp [hi.qcnt], tmr := k.1, seq := k.2.1, stp := k.2.2
      drains := upd_cases (fun v q => q.drains = true -> (0 : Int) = tok v) (fun h => by cases h)
        fun v hv e h => by rw [(elig_no_others hi he hv e).1] at h; cases h
      timer := upd_cases (fun v q => q.timer = true -> (0 : Int) = -tok v) (fun h => by cases h)
        fun v hv e h => by rw [(elig_no_others hi he hv e).2] at h; cases h
      pos := fun h => absurd h (Int.lt_irrefl 0), neg := fun h => absurd h (Int.lt_irrefl 0)
      invA := fun _ _ => Or.inr (upd_cases (fun _ p => p.preFresh (s.qft + 1) = false) rfl
        fun v hv _ => preFresh_succ (hi.seq v hv))
      invB := fun _ _ => Or.inl (Exists.intro w (And.intro hw (Or.inr (by dsimp only; rw [hu]; rfl))))
      exitAll := fun hall => by have := hall w hw; dsimp only at this; rw [hu] at this; cases this }

/-- Outcome 2: the retry owner pops the earlier FIFO head and keeps the drain token `wid + 1`. -/
theorem inv_pickDef {n : Nat} {s : St} {w : Nat} {j : Job} {dl : Nat} {t : Tier} (hi : Inv n s)
    (hw : w < n) (hF : firstOf .faithful s w = some (j, dl, t)) :
    Inv n (pickDef .faithful s w j t) := by
  have he := (firstOf_some_elig hF).1
  have hp := tok_pos w
  have h0 := inv_claim (p := .running (Run.mk j true s.stopping false false)) (upd s.lastReady w false) hi hw he
    (by omega) (fun _ => rfl) (fun h => by cases h) (fun _ => And.intro rfl rfl) (fun h => absurd h (by omega))
    trivial trivial (fun h => h) rfl
  rcases retryHead_some (firstOf_some hF) with hh | hh <;> cases hh.1
  . exact inv_pop h0 (Or.inl hh)
  . exact inv_pop h0 (Or.inr hh)

/-- A positive `flock_ns` clamps into `(0, 5 ms]`. -/
private theorem clampNs_ok {fns : Int} (h : 0 < fns) : 0 < clampNs fns ∧ clampNs fns ≤ 5000000 := by
  unfold clampNs; split <;> omega

/-- Outcome 3: no due retry and no ready job; the owner arms one bounded timer (`-(wid + 1)`). -/
theorem inv_armTimer {n : Nat} {s : St} {w : Nat} {f : Job × Nat × Tier} {fns : Int} (hi : Inv n s)
    (hw : w < n) (hF : firstOf .faithful s w = some f) (hpos : 0 < fns) :
    Inv n (armTimer .faithful s w fns) := by
  have he := (firstOf_some_elig hF).1
  have hp := tok_pos w
  simp only [armTimer, setOwner_f]
  exact inv_claim (p := .preWait s.qft (.retry (clampNs fns))) s.lastReady hi hw he (by omega)
    (fun h => by cases h) (fun _ => rfl) (fun h => absurd h (by omega)) (fun _ => And.intro rfl rfl)
    (clampNs_ok hpos) (Nat.le_refl _) trivial rfl

/-- Outcome 4: nothing to do; sleep on the futex snapshot, or exit once `acr_lib_stopping` is set. -/
theorem inv_idleOut {n : Nat} {s : St} {w : Nat} (hi : Inv n s) (hw : w < n)
    (hF : firstOf .faithful s w = none) : Inv n (idleOut .faithful s w) := by
  have _ := hw
  apply inv_release s.ready s.queued s.lastReady hi hi.qcnt hF <;> split <;>
    simp_all [Ph.drains, Ph.timer, TimerOk, SeqOk, StopOk]

/-- Every locked pass of an idle worker preserves `Inv`. -/
theorem inv_iterate {n : Nat} {s : St} {w : Nat} (hi : Inv n s) (hw : w < n) (hid : s.ph w = .idle) :
    Inv n (iterate .faithful s w) := by
  unfold iterate
  split
  . rename_i j hj; unfold readyPick at hj; split at hj
    . exact inv_takeReady hi hw hid hj
    . cases hj
  . split
    . rename_i hF; exact inv_idleOut hi hw hF
    . rename_i j dl t hF; split
      . exact inv_pickDef hi hw hF
      . exact inv_armTimer hi hw hF (by omega)

/-- Bumping the futex word alone preserves `Inv`. -/
private theorem inv_qft {n : Nat} {s : St} (hi : Inv n s) : Inv n { s with qft := s.qft + 1 } := by
  have := inv_bump [] hi
  simpa using this

/-- The initial state satisfies `Inv`. -/
theorem inv_init (n : Nat) : Inv n St.init := by
  refine ⟨rfl, rfl, List.Pairwise.nil, List.Pairwise.nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp_all [St.init, Ph.drains, Ph.timer, TimerOk, SeqOk, StopOk]

/-- Every faithful step preserves `Inv`. -/
theorem inv_step {n : Nat} {s s' : St} {a : Act} (hi : Inv n s) (h : exec .faithful n s a = some s') :
    Inv n s' := by
  cases a with
  | iter w => simp only [exec] at h; split at h <;> cases h; rename_i hc; exact inv_iterate hi hc.1 hc.2
  | futexWait w =>
    simp only [exec] at h; split at h <;> (try split at h) <;> cases h; rename_i hp _; exact inv_futexWait hi hp
  | timeout w =>
    simp only [exec] at h; split at h <;> (try split at h) <;> cases h; exact inv_to_idle s.doneLog hi
  | enqueue j v =>
    simp only [exec] at h; split at h
    . exact inv_wakeOne (inv_bump [j] hi) h
    . cases h
  | doWake w v =>
    simp only [exec] at h; split at h <;> (try split at h) <;> (try cases h)
    rename_i hp hc; exact inv_doWake hi hc.1 hp h
  | block w | unblock w =>
    simp only [exec] at h; split at h <;> (try split at h) <;> cases h; rename_i hp _
    exact inv_run_upd hi hp rfl rfl rfl
  | finish w rc =>
    simp only [exec] at h; (repeat' split at h) <;> cases h
    all_goals first | exact inv_to_idle _ hi | exact inv_defer hi (by omega)
  | tick d => simp only [exec] at h; cases h; exact inv_tick d hi
  | stop => simp only [exec] at h; cases h; exact inv_wakeAll (inv_qft (inv_stopping hi))
  | kick => simp only [exec] at h; split at h <;> cases h; exact inv_wakeAll (inv_qft hi)

/-- Every reachable state of the faithful slow lane satisfies `Inv`. -/
theorem reachable_inv {n : Nat} {s : St} (h : Reachable .faithful n s) : Inv n s := by
  induction h with
  | init => exact inv_init n
  | step _ hst ih => obtain ⟨a, ha⟩ := hst; exact inv_step ih ha

/-- A successful `run` from a reachable state ends in a reachable state. -/
theorem run_reachable {m : Mut} {n : Nat} {s : St} (hs : Reachable m n s) :
    ∀ (acts : List Act) {s' : St}, run m n s acts = some s' → Reachable m n s' := by
  intro acts
  induction acts generalizing s with
  | nil => intro s' h; cases h; exact hs
  | cons a as ih =>
    intro s' h; simp only [run] at h; split at h <;>
      first | exact ih (Reachable.step hs (Exists.intro a (by assumption))) h | cases h

/-- Draining or holding the retry timer. -/
def Ph.retryActive (p : Ph) : Bool := p.drains || p.timer

/-- Mutual exclusion (no thundering herd): at most one worker drains the deferred FIFOs or holds the
    retry timer in any reachable state. -/
theorem retry_exclusive {n : Nat} {s : St} (h : Reachable .faithful n s) {w1 w2 : Nat} (h1 : w1 < n)
    (h2 : w2 < n) (a1 : (s.ph w1).retryActive = true) (a2 : (s.ph w2).retryActive = true) : w1 = w2 := by
  have hi := reachable_inv h
  have k : forall v, v < n -> (s.ph v).retryActive = true -> s.owner = tok v \/ s.owner = -tok v := fun v hv a => by
    simp only [Ph.retryActive, Bool.or_eq_true] at a; exact a.imp (hi.drains v hv) (hi.timer v hv)
  have := k w1 h1 a1; have := k w2 h2 a2; unfold tok at *; omega

/-- At most one worker executes a popped retry. -/
theorem single_drainer {n : Nat} {s : St} (h : Reachable .faithful n s) {w1 w2 : Nat} (h1 : w1 < n)
    (h2 : w2 < n) (a1 : (s.ph w1).drains = true) (a2 : (s.ph w2).drains = true) : w1 = w2 :=
  retry_exclusive h h1 h2 (by simp [Ph.retryActive, a1]) (by simp [Ph.retryActive, a2])

/-- Single-timer discipline: at most one worker sleeps on the retry timer. -/
theorem single_timer {n : Nat} {s : St} (h : Reachable .faithful n s) {w1 w2 : Nat} (h1 : w1 < n)
    (h2 : w2 < n) (a1 : (s.ph w1).timer = true) (a2 : (s.ph w2).timer = true) : w1 = w2 :=
  retry_exclusive h h1 h2 (by simp [Ph.retryActive, a1]) (by simp [Ph.retryActive, a2])

/-- A draining worker holds `acr_dio_retry_owner = wid + 1`. -/
theorem drainer_holds_token {n : Nat} {s : St} (h : Reachable .faithful n s) {w : Nat} (hw : w < n)
    (hd : (s.ph w).drains = true) : s.owner = tok w :=
  (reachable_inv h).drains w hw hd

/-- A timer worker holds `acr_dio_retry_owner = -(wid + 1)`. -/
theorem timer_holds_neg_token {n : Nat} {s : St} (h : Reachable .faithful n s) {w : Nat} (hw : w < n)
    (hd : (s.ph w).timer = true) : s.owner = -tok w :=
  (reachable_inv h).timer w hw hd

/-- The retry timer never exceeds 5 ms and is positive. -/
theorem retry_timer_bounded {n : Nat} {s : St} (h : Reachable .faithful n s) {w seq ns : Nat} (hw : w < n)
    (hp : s.ph w = .preWait seq (.retry ns) ∨ s.ph w = .waiting (.retry ns)) : 0 < ns ∧ ns ≤ 5000000 := by
  have := (reachable_inv h).tmr w hw
  rcases hp with hp | hp <;> rw [hp] at this <;> exact this

/-- A positive owner is idle at its loop head or draining. -/
theorem owner_pos_active {n : Nat} {s : St} (h : Reachable .faithful n s) (hp : 0 < s.owner) :
    ∃ w, w < n ∧ s.owner = tok w ∧ ((s.ph w).isIdle = true ∨ (s.ph w).drains = true) :=
  (reachable_inv h).pos hp

/-- A negative owner is idle at its loop head or on its bounded timer. -/
theorem owner_neg_timer {n : Nat} {s : St} (h : Reachable .faithful n s) (hp : s.owner < 0) :
    ∃ w, w < n ∧ s.owner = -tok w ∧ ((s.ph w).isIdle = true ∨ (s.ph w).timer = true) :=
  (reachable_inv h).neg hp

/-- `acr_dio_retry_owner` is `0`, `wid + 1` or `-(wid + 1)` for a real worker. -/
theorem owner_range {n : Nat} {s : St} (h : Reachable .faithful n s) :
    s.owner = 0 ∨ ∃ w, w < n ∧ (s.owner = tok w ∨ s.owner = -tok w) := by
  rcases Int.lt_trichotomy s.owner 0 with hl | he | hg
  · obtain ⟨w, hw, ho, _⟩ := owner_neg_timer h hl; exact Or.inr ⟨w, hw, Or.inr ho⟩
  · exact Or.inl he
  · obtain ⟨w, hw, ho, _⟩ := owner_pos_active h hg; exact Or.inr ⟨w, hw, Or.inl ho⟩

/-- A worker can still make progress on the deferred FIFOs without waiting for a job to finish. -/
def Ph.rescue (q : Nat) : Ph → Bool
  | .idle => true
  | .preWait seq .untimed => seq != q
  | .preWait _ (.retry _) => true
  | .waiting (.retry _) => true
  | .waiting .untimed => false
  | .running r => r.owed || !r.blocked
  | .exited => false

/-- Deferred work is stranded: no owner, a deferred job, no worker that can rescue it, and not every
    worker blocked or exited (that case is the `blockedGrow` growth exception). -/
def Stranded (n : Nat) (s : St) : Prop :=
  s.owner = 0 ∧ 0 < s.deferred ∧ (∀ w, w < n → (s.ph w).rescue s.qft = false) ∧
  ¬ (∀ w, w < n → ((s.ph w).isBlocked = true ∨ (s.ph w).isExited = true))

/-- `Stranded` is decidable. -/
instance (n : Nat) (s : St) : Decidable (Stranded n s) := by unfold Stranded; exact inferInstance

-- An idle or owing worker can always rescue the deferred FIFOs.
private theorem rescue_of {q : Nat} {p : Ph} (h : p.isIdle = true \/ p.owed = true) : p.rescue q = true := by
  cases p <;> simp_all [Ph.isIdle, Ph.owed, Ph.rescue]

-- A worker that cannot rescue, holds no fresh snapshot and is not in an untimed wait is blocked or exited.
private theorem stuck_cases {q : Nat} {p : Ph} (h1 : p.rescue q = false) (h2 : p.preFresh q = false)
    (h3 : p.waitUntimed = false) : p.isBlocked = true \/ p.isExited = true := by
  cases p with
  | preWait _ t => cases t <;> simp_all [Ph.rescue, Ph.preFresh]
  | waiting t => cases t <;> simp_all [Ph.rescue, Ph.waitUntimed]
  | _ => simp_all [Ph.rescue, Ph.isBlocked, Ph.isExited]

/-- No lost ownership: with no owner and a deferred job, some worker can rescue it, or every worker is
    blocked or exited (when `rt_acr_dio_blocked_maybe_grow` spawns one below the cap). -/
theorem no_lost_ownership {n : Nat} {s : St} (h : Reachable .faithful n s) (ho : s.owner = 0)
    (hd : 0 < s.deferred) :
    (∃ w, w < n ∧ (s.ph w).rescue s.qft = true) ∨
    (∀ w, w < n → ((s.ph w).isBlocked = true ∨ (s.ph w).isExited = true)) := by
  have hi := reachable_inv h
  by_cases hex : exists w, w < n /\ (s.ph w).rescue s.qft = true
  . exact Or.inl hex
  . have hr : forall v, v < n -> (s.ph v).rescue s.qft = false := fun v hv =>
      Bool.eq_false_iff.mpr fun e => hex (Exists.intro v (And.intro hv e))
    have hA := (hi.invA ho hd).resolve_left fun e => e.elim fun v hv => by
      have := rescue_of (q := s.qft) (Or.inl hv.2); rw [hr v hv.1] at this; cases this
    have hB := (hi.invB ho hd).resolve_left fun e => e.elim fun v hv => by
      have := rescue_of (q := s.qft) hv.2; rw [hr v hv.1] at this; cases this
    exact Or.inr fun w hw => stuck_cases (hr w hw) (hA w hw) (hB w hw)

/-- No reachable faithful state is `Stranded`. -/
theorem never_stranded {n : Nat} {s : St} (h : Reachable .faithful n s) : ¬ Stranded n s := by
  rintro ⟨ho, hd, hr, hnb⟩
  rcases no_lost_ownership h ho hd with ⟨w, hw, hq⟩ | hall
  · rw [hr w hw] at hq; cases hq
  · exact hnb hall

/-- Whenever a flock is deferred: a worker holds `wid + 1` and is at its loop head or draining, or holds
    `-(wid + 1)` and is at its loop head or on its bounded timer, or the owner is `0` and some worker can
    rescue the FIFOs (for instance one roused by the handoff bump), or every worker is blocked or exited. -/
theorem deferred_liveness {n : Nat} {s : St} (h : Reachable .faithful n s) (hd : 0 < s.deferred) :
    (∃ w, w < n ∧ s.owner = tok w ∧ ((s.ph w).isIdle = true ∨ (s.ph w).drains = true)) ∨
    (∃ w, w < n ∧ s.owner = -tok w ∧ ((s.ph w).isIdle = true ∨ (s.ph w).timer = true)) ∨
    (s.owner = 0 ∧ ((∃ w, w < n ∧ (s.ph w).rescue s.qft = true) ∨
      (∀ w, w < n → ((s.ph w).isBlocked = true ∨ (s.ph w).isExited = true)))) := by
  rcases Int.lt_trichotomy s.owner 0 with hl | he | hg
  · exact Or.inr (Or.inl (owner_neg_timer h hl))
  · exact Or.inr (Or.inr ⟨he, no_lost_ownership h he hd⟩)
  · exact Or.inl (owner_pos_active h hg)

/-- `acr_dio_deferred` is exactly the total length of both deferred FIFOs. -/
theorem deferred_conserved {n : Nat} {s : St} (h : Reachable .faithful n s) :
    s.deferred = s.short.length + s.long.length :=
  (reachable_inv h).dcnt

/-- `acr_dio_queued` counts only ready jobs: deferred flocks never inflate ready demand. -/
theorem queued_ready_only {n : Nat} {s : St} (h : Reachable .faithful n s) : s.queued = s.ready.length :=
  (reachable_inv h).qcnt

/-- Both fixed-delay FIFOs keep non-decreasing deadlines. -/
theorem fifos_sorted {n : Nat} {s : St} (h : Reachable .faithful n s) : SortedDl s.short ∧ SortedDl s.long :=
  ⟨(reachable_inv h).sortS, (reachable_inv h).sortL⟩

/-- Every deadline is within one fixed delay of the clock. -/
theorem deadlines_bounded {n : Nat} {s : St} (h : Reachable .faithful n s) :
    (∀ e ∈ s.short, e.2 ≤ s.now + 5000000) ∧ (∀ e ∈ s.long, e.2 ≤ s.now + 25000000) :=
  ⟨(reachable_inv h).boundS, (reachable_inv h).boundL⟩

-- The head of a sorted FIFO has its earliest deadline.
private theorem head_min {x y : Prod Job Nat} {l : List (Prod Job Nat)} (hs : SortedDl (x :: l))
    (hy : List.Mem y (x :: l)) : x.2 <= y.2 := by
  cases hy with
  | head => exact Nat.le_refl _
  | tail _ hy => exact (List.pairwise_cons.mp hs).1 y hy

/-- On sorted FIFOs the candidate has the earliest deadline of every deferred job. -/
theorem retryHead_min {sh lg : List (Job × Nat)} {j : Job} {dl : Nat} {t : Tier} (hs : SortedDl sh)
    (hl : SortedDl lg) (h : retryHead sh lg = some (j, dl, t)) :
    ∀ e, e ∈ sh ∨ e ∈ lg → dl ≤ e.2 := by
  intro e he
  cases sh <;> cases lg <;> simp only [retryHead] at h <;> (try split at h) <;> simp at h <;> rw [<- h.2.1] <;>
    rcases he with he | he <;>
    first | exact Nat.le_trans (by omega) (head_min hs he) | exact Nat.le_trans (by omega) (head_min hl he) | cases he

/-- In every reachable state the retry candidate is the earliest deferred deadline. -/
theorem retry_head_earliest {n : Nat} {s : St} (h : Reachable .faithful n s) {j : Job} {dl : Nat} {t : Tier}
    (hh : retryHead s.short s.long = some (j, dl, t)) : ∀ e, e ∈ s.short ∨ e ∈ s.long → dl ≤ e.2 :=
  retryHead_min (fifos_sorted h).1 (fifos_sorted h).2 hh

/-- Bounded shutdown drain: once every worker has exited, no deferred job and no owner token remain, so
    a library reload starts clean. -/
theorem all_exited_clean {n : Nat} {s : St} (h : Reachable .faithful n s)
    (hall : ∀ w, w < n → (s.ph w).isExited = true) : s.deferred = 0 ∧ s.owner = 0 ∧ s.short = [] ∧ s.long = [] := by
  have hi := reachable_inv h
  have hd := hi.exitAll hall
  have hc := hi.dcnt
  refine And.intro hd (And.intro ?_ (And.intro (List.eq_nil_of_length_eq_zero (by omega))
    (List.eq_nil_of_length_eq_zero (by omega))))
  rcases Int.lt_trichotomy s.owner 0 with hl | hl | hl
  . cases hi.neg hl with
    | intro v hv => have := exited_flags (hall v hv.1); rcases hv.2.2 with h | h <;> simp [this] at h
  . exact hl
  . cases hi.pos hl with
    | intro v hv => have := exited_flags (hall v hv.1); rcases hv.2.2 with h | h <;> simp [this] at h

/-- A worker exits only under `acr_lib_stopping`. -/
theorem exit_requires_stopping {n : Nat} {s : St} (h : Reachable .faithful n s) {w : Nat} (hw : w < n)
    (he : s.ph w = .exited) : s.stopping = true := by
  have := (reachable_inv h).stp w hw; rw [he] at this; exact this

/-- A retry popped under stop completes with `-ECANCELED` (`rt_acr_dio_flock_wait` checks
    `acr_lib_stopping` first) and is never deferred again. -/
theorem drain_completes_canceled {m : Mut} {n : Nat} {s : St} {w : Nat} {r : Run} (rc : Int) (hw : w < n)
    (hp : s.ph w = .running r) (ho : r.owed = false) (hb : r.blocked = false) (hk : r.job.kind = .flock)
    (hs : r.stopAtPick = true) :
    exec m n s (.finish w rc) = some (complete s w r.job.jid (-125)) := by
  simp [exec, hp, ho, hb, hk, hs, hw]

/-- A job picked under stop is only picked after `acr_lib_stopping` was set. -/
theorem stop_pick_flag {n : Nat} {s : St} (h : Reachable .faithful n s) {w : Nat} (hw : w < n) {r : Run}
    (hp : s.ph w = .running r) (hs : r.stopAtPick = true) : s.stopping = true := by
  have := (reachable_inv h).stp w hw; rw [hp] at this; exact this hs

/-- Under stop a pass never arms the retry timer (deferred jobs are dequeued before their deadline). -/
theorem stop_never_arms_timer {s : St} {w : Nat} (hs : s.stopping = true) :
    ∀ ns, (iterate .faithful s w).ph w ≠ .preWait s.qft (.retry ns) := by
  intro ns
  unfold iterate
  split
  · simp [takeReady, upd]
  · split
    · simp only [idleOut, upd, ↓reduceIte, hs]; simp
    · simp only [hs, true_or, ↓reduceIte]
      cases ‹Tier› <;> simp [pickDef, popTier, upd]

/-- A non-owner pass does not read the deferred FIFOs or `acr_dio_deferred`: its result is the same for
    any FIFO contents. -/
theorem nonowner_ignores_fifos (s : St) (w : Nat) (h : ¬ elig .faithful s.owner w)
    (sh lg : List (Job × Nat)) (d : Nat) :
    iterate .faithful { s with short := sh, long := lg, deferred := d } w =
      { iterate .faithful s w with short := sh, long := lg, deferred := d } := by
  have hf : ∀ (s' : St), s'.owner = s.owner → firstOf .faithful s' w = none := by
    intro s' ho; unfold firstOf; rw [ho]; simp [h]
  have ho0 : ∀ (s' : St), s'.owner = s.owner → own0 .faithful s' w = s.owner := by
    intro s' ho; unfold own0; rw [ho]; simp [h]
  unfold iterate
  rw [hf s rfl, hf { s with short := sh, long := lg, deferred := d } rfl]
  simp only [readyPick, scanOf, takeReady, idleOut, ho0 s rfl,
    ho0 { s with short := sh, long := lg, deferred := d } rfl]
  split <;> split <;> simp_all

/-- A non-owner pass never pops a deferred FIFO and never writes the owner word. -/
theorem nonowner_never_pops (s : St) (w : Nat) (h : ¬ elig .faithful s.owner w) :
    (iterate .faithful s w).short = s.short ∧ (iterate .faithful s w).long = s.long ∧
    (iterate .faithful s w).deferred = s.deferred ∧ (iterate .faithful s w).owner = s.owner := by
  have hf : firstOf .faithful s w = none := by unfold firstOf; simp [h]
  have ho : own0 .faithful s w = s.owner := by unfold own0; simp [h]
  unfold iterate; rw [hf]
  split <;> simp [takeReady, idleOut, ho]

/-- A ready-job handoff by an eligible worker clears the owner, bumps `acr_dio_q_futex` and owes a wake. -/
theorem handoff_wakes {s : St} {w : Nat} {j : Job} {f : Job × Nat × Tier}
    (hF : firstOf .faithful s w = some f) :
    (takeReady .faithful s w j (firstOf .faithful s w)).owner = 0 ∧
    (takeReady .faithful s w j (firstOf .faithful s w)).qft = s.qft + 1 ∧
    ((takeReady .faithful s w j (firstOf .faithful s w)).ph w).owed = true := by
  simp [takeReady, hF, upd, Ph.owed]

/-- The 5 ms FIFO while fewer than 4 short retries were taken or nothing else is deferred. -/
theorem deferTier_short {step n : Nat} (h : step < 4 ∨ n = 0) : deferTier step n = .short := by
  simp [deferTier, h]

/-- After 4 short retries with other deferred work the flock is promoted to the 25 ms FIFO. -/
theorem deferTier_long {step n : Nat} (h1 : 4 ≤ step) (h2 : n ≠ 0) : deferTier step n = .long := by
  unfold deferTier; split
  · omega
  · rfl

/-- The short-retry count saturates at 4. -/
theorem nextStep_saturates (step : Nat) (h : step ≤ 4) : nextStep step ≤ 4 ∧ (step < 4 → nextStep step = step + 1) := by
  unfold nextStep; split <;> omega

/-- Four retries saturate the count; the fifth defer goes to the 25 ms FIFO unless the deferred count is
    zero. -/
theorem promotion_after_four :
    nextStep (nextStep (nextStep (nextStep 0))) = 4 ∧ nextStep 4 = 4 ∧
    deferTier 0 1 = .short ∧ deferTier 3 1 = .short ∧ deferTier 4 1 = .long ∧ deferTier 4 0 = .short ∧
    delay .short = 5000000 ∧ delay .long = 25000000 := by
  decide

/-- `rt_acr_dio_maybe_grow` (`:2067`): ready-demand growth. -/
def readyGrow (nw q r s b base : Nat) : Bool :=
  let lim := if 56 ≤ b ∧ base + s < 64 then 64 else base + s
  decide (0 < q) && decide (nw < q + r) && decide (nw < lim) && decide (nw < 64)

/-- `rt_acr_dio_blocked_maybe_grow` (`:2092`): the last-worker exception for deferred flocks. -/
def blockedGrow (d s nw : Nat) : Bool := d != 0 && decide (nw ≤ s) && decide (nw < 64)

/-- Ready-demand growth needs a ready job: deferred flocks alone never grow the pool through it. -/
theorem readyGrow_needs_ready (nw r s b base : Nat) : readyGrow nw 0 r s b base = false := by
  simp [readyGrow]

/-- No ready-demand growth at 64 workers. -/
theorem readyGrow_cap (q r s b base : Nat) : readyGrow 64 q r s b base = false := by
  simp [readyGrow]

/-- The last-worker growth fires iff a flock is deferred, every worker is blocked and the cap is not hit. -/
theorem blockedGrow_iff (d s nw : Nat) : blockedGrow d s nw = true ↔ d ≠ 0 ∧ nw ≤ s ∧ nw < 64 := by
  simp [blockedGrow, and_assoc]

/-- When the last worker blocks with a deferred flock below the cap, one worker is spawned. -/
theorem blockedGrow_last_worker {d nw : Nat} (hd : d ≠ 0) (hc : nw < 64) : blockedGrow d nw nw = true := by
  simp [blockedGrow, hd, hc]

/-- No deferred flock, no last-worker growth. -/
theorem blockedGrow_needs_deferred (s nw : Nat) : blockedGrow 0 s nw = false := by
  simp [blockedGrow]

/-- A defer leaves the ready FIFO and `acr_dio_queued` alone and adds one deferred job. -/
theorem defer_keeps_ready_demand {s : St} {w : Nat} {j : Job} :
    (deferJob s w j).queued = s.queued ∧ (deferJob s w j).ready = s.ready ∧
    (deferJob s w j).deferred = s.deferred + 1 := by
  unfold deferJob; cases deferTier j.step s.deferred <;> simp

/-- A concrete successful `run` from `St.init` yields a reachable state with the projected observation. -/
private theorem run_obs {α : Type} {m : Mut} {n : Nat} (acts : List Act) (f : St → α) {a : α}
    (h : (run m n St.init acts).map f = some a) : ∃ s, Reachable m n s ∧ f s = a := by
  cases hr : run m n St.init acts with
  | none => rw [hr] at h; cases h
  | some s =>
    rw [hr] at h
    exact ⟨s, run_reachable Reachable.init acts hr, by simpa using h⟩

/-- A flock job. -/
def J1 : Job := ⟨1, .flock, 0⟩
/-- A blocking-class job (for example `proc-read-line` on an idle pipe). -/
def J2 : Job := ⟨2, .blocking, 0⟩
/-- A second flock job. -/
def J3 : Job := ⟨3, .flock, 0⟩

/-- Observation of a two-worker state: both phases, the owner word, the deferred count, both FIFOs and
    the completion log. -/
structure Obs where
  p0 : Ph
  p1 : Ph
  owner : Int
  deferred : Nat
  short : List (Job × Nat)
  long : List (Job × Nat)
  doneLog : List (Nat × Int)
  deriving DecidableEq, Repr

/-- Project a two-worker state onto `Obs`. -/
def obs (s : St) : Obs := ⟨s.ph 0, s.ph 1, s.owner, s.deferred, s.short, s.long, s.doneLog⟩

/-- Worker 0 defers flock `J1`, worker 1 arms the timer, worker 0 sleeps; the blocking `J2` arrives and
    wakes worker 1, which takes it as a ready-job handoff. -/
def preStrand : List Act :=
  [.iter 1, .futexWait 1, .enqueue J1 (some 1), .iter 0, .finish 0 (-11), .iter 1, .futexWait 1,
   .iter 0, .futexWait 0, .enqueue J2 (some 1), .iter 1]

/-- Mutation counterexample (b): clearing the owner on the handoff without the wake strands the deferred
    flock behind a blocked job while worker 0 sleeps. -/
theorem wit_noWake_strands : ∃ s, Reachable .noWake 2 s ∧ Stranded 2 s := by
  obtain ⟨s, hr, hs⟩ := run_obs (m := .noWake) (n := 2) (preStrand ++ [.block 1])
    (fun s => decide (Stranded 2 s)) (a := true) (by decide)
  exact ⟨s, hr, of_decide_eq_true hs⟩

/-- The stranded state of the `noWake` trace, concretely. -/
theorem wit_noWake_state :
    (run .noWake 2 St.init (preStrand ++ [.block 1])).map obs =
      some ⟨.waiting .untimed, .running ⟨J2, false, false, false, true⟩, 0, 1,
            [(⟨1, .flock, 1⟩, 5000000)], [], []⟩ := by
  decide

/-- Two flocks are deferred and both become due. -/
def herd : List Act :=
  [.enqueue J1 none, .enqueue J3 none, .iter 0, .iter 1, .finish 0 (-11), .finish 1 (-11), .tick 5000000,
   .iter 0, .iter 1]

/-- Mutation counterexample (a): without `retry_owner` two workers drain the deferred FIFOs at once. -/
theorem wit_noOwner_two_drainers :
    ∃ s, Reachable .noOwner 2 s ∧ (s.ph 0).drains = true ∧ (s.ph 1).drains = true := by
  obtain ⟨s, hr, hs⟩ := run_obs (m := .noOwner) (n := 2) herd
    (fun s => ((s.ph 0).drains, (s.ph 1).drains)) (a := (true, true)) (by decide)
  simp at hs; exact ⟨s, hr, hs.1, hs.2⟩

/-- Without `retry_owner` two workers arm retry timers on the same head (the R3 herd). -/
theorem wit_noOwner_two_timers :
    ∃ s, Reachable .noOwner 2 s ∧ (s.ph 0).timer = true ∧ (s.ph 1).timer = true := by
  obtain ⟨s, hr, hs⟩ := run_obs (m := .noOwner) (n := 2)
    [.enqueue J1 none, .enqueue J3 none, .iter 0, .iter 1, .finish 0 (-11), .finish 1 (-11), .iter 0, .iter 1]
    (fun s => ((s.ph 0).timer, (s.ph 1).timer)) (a := (true, true)) (by decide)
  simp at hs; exact ⟨s, hr, hs.1, hs.2⟩

/-- The `retry_exclusive` statement is false for the `noOwner` mutation. -/
theorem noOwner_breaks_exclusion :
    ∃ s, Reachable .noOwner 2 s ∧ ¬ (∀ w1 w2, w1 < 2 → w2 < 2 → (s.ph w1).retryActive = true →
      (s.ph w2).retryActive = true → w1 = w2) := by
  obtain ⟨s, hr, h0, h1⟩ := wit_noOwner_two_drainers
  refine ⟨s, hr, fun hx => ?_⟩
  have := hx 0 1 (by decide) (by decide) (by simp [Ph.retryActive, h0]) (by simp [Ph.retryActive, h1])
  cases this

end ExclusiveRetryScheduler

/-! ============================================================================
    Section 4: Concrete kernel-reduced reachable traces and witnesses
    ============================================================================ -/

namespace OffHeapJobLifecycle

/-- Normal completion with a mapped path: done while parked, woken, returned with the copy unmapped. -/
theorem trace_normal_completion :
    (run .faithful St.init [.detach true, .submit, .park, .pick 0, .complete 0]).map obs =
      some ⟨.waiting, 1, .handed, true, true, .mmap, false, false, []⟩ ∧
    (run .faithful St.init [.detach true, .submit, .park, .pick 0, .complete 0, .deliver, .ret]).map obs =
      some ⟨.returned, 1, .handed, false, false, .freed, false, false, []⟩ := by
  decide

/-- Actor kill cancellation: the queued job of a killed actor is cancelled by a worker and handed back. -/
theorem trace_kill_cancellation :
    (run .faithful St.init [.detach false, .submit, .park, .forceExit, .pickCancel 0, .complete 0, .deliver,
        .ret]).map obs =
      some ⟨.returned, 1, .handed, false, false, .stack, true, true, []⟩ := by
  decide

/-- A published child PID is killed by `rt_acr_otp_force_exit`, or by `rt_acr_dio_publish_child` when
    the mark came first, and the job still hands back cleanly. -/
theorem trace_child_kill :
    (run .faithful St.init [.submit, .park, .pick 0, .pubChild 0 4242, .forceExit]).map obs =
      some ⟨.waiting, 4242, .worker 0, true, true, .none, true, false, [4242]⟩ ∧
    (run .faithful St.init [.submit, .park, .forceExit, .pick 0, .pubChild 0 4242]).map obs =
      some ⟨.waiting, 4242, .worker 0, true, true, .none, true, false, [4242]⟩ ∧
    (run .faithful St.init [.submit, .park, .pick 0, .pubChild 0 4242, .forceExit, .unpubChild 0, .complete 0,
        .deliver, .ret]).map obs =
      some ⟨.returned, 1, .handed, false, false, .none, true, false, [4242]⟩ := by
  decide

/-- A requeued flock (`job+120 = -1`) is never killed and completes after the retry. -/
theorem trace_requeue_not_killed :
    (run .faithful St.init [.submit, .park, .pick 0, .defer 0, .forceExit]).map obs =
      some ⟨.waiting, -1, .deferred, true, true, .none, true, false, []⟩ ∧
    (run .faithful St.init [.submit, .park, .pick 0, .defer 0, .forceExit, .pickDeferred 1, .complete 1,
        .deliver, .ret]).map obs =
      some ⟨.returned, 1, .handed, false, false, .none, true, false, []⟩ := by
  decide

/-- `job+120 = 1` while still parked: the actor cannot return until the wake; after it, it returns. -/
theorem trace_published_but_parked :
    (run .faithful St.init [.submit, .park, .pick 0, .complete 0, .ret]).isSome = false ∧
    (run .faithful St.init [.submit, .park, .pick 0, .complete 0, .deliver, .consume, .ret]).map obs =
      some ⟨.returned, 1, .handed, false, false, .none, false, false, []⟩ := by
  decide

end OffHeapJobLifecycle

namespace FlockGuardAndParity

/-- Explicit `LOCK_NB` returns `-EWOULDBLOCK` like stock, native main blocks in stock, `LOCK_UN` and a
    non-fixnum op are stock. -/
theorem trace_fast_path_bypass :
    ioFdFlock (fun _ w => kstock true w) 1 56 (fix 5) = .ret (fix EWOULDBLOCK) ∧
    ioFdFlock (fun _ w => kstock true w) 0 56 (fix LOCK_EX) = .ret 1 ∧
    ioFdFlock (fun _ w => kstock true w) 1 56 (fix LOCK_UN) = .ret 0 ∧
    ioFdFlock (fun _ w => kstock true w) 1 56 17 = .ret 0 := by
  decide

/-- Contended offload: park with the snapshot, defer on `-EWOULDBLOCK`, retry through `-EINTR`, acquire. -/
theorem trace_contended_retry_acquire :
    flockEntry (fun _ w => kstock true w) 1 56 (fix LOCK_EX) (some (7, 42)) = .park 7 6 7 42 ∧
    flockWait true true 7 42 6 [⟨false, false, some (7, 42), EWOULDBLOCK⟩] = (EWOULDBLOCK, [⟨7, 42, 6⟩]) ∧
    afterExec 0 23 EWOULDBLOCK = .defer ∧
    flockWait true true 7 42 6 [⟨false, false, some (7, 42), EINTR⟩, ⟨false, false, some (7, 42), 0⟩] =
      (0, [⟨7, 42, 6⟩, ⟨7, 42, 6⟩]) ∧
    afterExec 0 23 0 = .complete ∧ fix 0 = 0 := by
  decide

/-- fd reuse and close: the retry returns `-EBADF` (word `-72`) without a `flock` call. -/
theorem trace_fd_reuse_ebadf :
    flockWait true true 7 42 6 [⟨false, false, some (7, 99), 0⟩] = (EBADF, []) ∧
    flockWait true true 7 42 6 [⟨false, false, none, 0⟩] = (EBADF, []) ∧
    afterExec 0 23 EBADF = .complete ∧ fix EBADF = -72 := by
  decide

/-- Kill and stop return `-ECANCELED`; a non-lib build ignores the stop flag; a kill after an `-EINTR`
    retry issues no further call. -/
theorem trace_cancel_and_stop :
    flockWait true true 7 42 6 [⟨true, false, some (7, 42), 0⟩] = (ECANCELED, []) ∧
    flockWait true true 7 42 6 [⟨false, true, some (7, 42), 0⟩] = (ECANCELED, []) ∧
    flockWait true false 7 42 6 [⟨false, true, some (7, 42), 0⟩] = (0, [⟨7, 42, 6⟩]) ∧
    flockWait true true 7 42 6 [⟨false, false, some (7, 42), EINTR⟩, ⟨true, false, some (7, 42), 0⟩] =
      (ECANCELED, [⟨7, 42, 6⟩]) := by
  decide

end FlockGuardAndParity

namespace ExclusiveRetryScheduler

/-- Faithful control of the handoff: the owed wake rouses worker 0, which takes the owner role, arms the
    timer, then drains `J1` when due and releases the token. -/
theorem wit_handoff_control :
    (run .faithful 2 St.init (preStrand ++ [.doWake 1 (some 0), .block 1])).map obs =
      some ⟨.idle, .running ⟨J2, false, false, false, true⟩, 0, 1, [(⟨1, .flock, 1⟩, 5000000)], [], []⟩ ∧
    (run .faithful 2 St.init (preStrand ++ [.doWake 1 (some 0), .block 1, .iter 0])).map obs =
      some ⟨.preWait 3 (.retry 5000000), .running ⟨J2, false, false, false, true⟩, -1, 1,
            [(⟨1, .flock, 1⟩, 5000000)], [], []⟩ ∧
    (run .faithful 2 St.init (preStrand ++ [.doWake 1 (some 0), .block 1, .iter 0, .tick 5000000,
        .futexWait 0, .timeout 0, .iter 0, .finish 0 0, .iter 0])).map obs =
      some ⟨.preWait 3 .untimed, .running ⟨J2, false, false, false, true⟩, 0, 0, [], [], [(1, 0)]⟩ := by
  decide

/-- Faithful control of the herd trace: worker 0 drains, worker 1 sleeps without touching the FIFOs. -/
theorem wit_herd_control :
    (run .faithful 2 St.init herd).map obs =
      some ⟨.running ⟨⟨1, .flock, 1⟩, true, false, false, false⟩, .preWait 2 .untimed, 1, 1,
            [(⟨3, .flock, 1⟩, 5000000)], [], []⟩ := by
  decide

/-- One worker defers `J1` five times while `J3` is also deferred. -/
def promo : List Act :=
  [.enqueue J1 none, .enqueue J3 none, .iter 0, .finish 0 (-11), .iter 0, .doWake 0 none, .finish 0 (-11),
   .tick 5000000, .iter 0, .finish 0 (-11), .iter 0, .finish 0 (-11),
   .tick 5000000, .iter 0, .finish 0 (-11), .iter 0, .finish 0 (-11),
   .tick 5000000, .iter 0, .finish 0 (-11), .iter 0, .finish 0 (-11),
   .tick 5000000, .iter 0, .finish 0 (-11)]

/-- 4-retry promotion: after four 5 ms retries `J1` moves to the 25 ms FIFO with deadline `20 ms + 25 ms`. -/
theorem wit_promotion :
    (run .faithful 1 St.init promo).map (fun s => (s.owner, s.deferred, s.short, s.long)) =
      some (1, 2, [(⟨3, .flock, 4⟩, 20000000)], [(⟨1, .flock, 4⟩, 45000000)]) := by
  decide

/-- A deferred flock with worker 0 on its timer and worker 1 asleep, then `--acr --lib` stop. -/
def shutdown : List Act :=
  [.enqueue J1 none, .iter 0, .finish 0 (-11), .iter 0, .futexWait 0, .iter 1, .futexWait 1, .stop,
   .iter 1, .iter 0, .finish 0 0, .iter 0]

/-- Shutdown drain: worker 1 exits, worker 0 dequeues the not-yet-due flock, completes it with
    `-ECANCELED`, clears the token and exits. -/
theorem wit_shutdown_drain :
    (run .faithful 2 St.init (shutdown.take 7)).map obs =
      some ⟨.waiting (.retry 5000000), .waiting .untimed, -1, 1, [(⟨1, .flock, 1⟩, 5000000)], [], []⟩ ∧
    (run .faithful 2 St.init (shutdown.take 10)).map obs =
      some ⟨.running ⟨⟨1, .flock, 1⟩, true, true, false, false⟩, .exited, 1, 0, [], [], []⟩ ∧
    (run .faithful 2 St.init shutdown).map obs = some ⟨.exited, .exited, 0, 0, [], [], [(1, -125)]⟩ := by
  decide

/-- The drained shutdown state is reachable with every worker exited and no deferred job or token left. -/
theorem wit_shutdown_reachable_clean :
    ∃ s, Reachable .faithful 2 s ∧ (∀ w, w < 2 → (s.ph w).isExited = true) ∧ s.owner = 0 ∧ s.deferred = 0 ∧
      s.doneLog = [(1, -125)] := by
  obtain ⟨s, hr, hs⟩ := run_obs (m := .faithful) (n := 2) shutdown obs
    (a := ⟨.exited, .exited, 0, 0, [], [], [(1, -125)]⟩) wit_shutdown_drain.2.2
  simp only [obs, Obs.mk.injEq] at hs
  refine ⟨s, hr, fun w hw => ?_, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2⟩
  rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl
  · rw [hs.1]; rfl
  · rw [hs.2.1]; rfl

end ExclusiveRetryScheduler
