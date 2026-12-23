/- Wave 8 ACR completion-based io_uring provided-buffer-ring, retirement spill,
   splice handoff, async SEND ordering, and ring disposal formal verification
   models for the Alien Concurrent Runtime (ACR). Dependency-free Lean 4
   (core Init only, no Lake, no Mathlib).

   Model assumptions (documented in full in `bench/verify/acr/README.md`):
   - `PbufRing`: ring capacity `n` is a positive power of two `<= 65536`; on
     `retireRing` (modeling `rt_acr_upb_retire_locked`), stashed buffers of
     `oomLost` (`ep+32 := 1`) or unowned fds may remain unrecycled until
     `disposeRing` (`rt_acr_uring_dispose`) unmaps the entire buffer pool.
   - `SendAndDispose` (SEND): models the ACR owned-handle invariant where a
     single owning actor calls `tcp-write` on `fd` sequentially (at most one
     active write call at a time; no concurrent writer racing `load-acq +40`
     with `sendto` or interleaving partial chunks). Both partial and full
     `IORING_OP_SEND` completions in `rt_acr_upb_send_loop` are modeled.
   - `SendAndDispose` (dispose): `close(ring_fd)` is modeled as synchronously
     detaching kernel references to the provided-buffer ring (`kernelDetached`).
   - `SendAndDispose` (inline poll): models the real `rt_acr_uring_inline_poll`
     pass-0 guards and both `allSubmitted` and `sqFull` outcomes of the second
     `rt_acr_uring_submit_locked`.

   What is proved (0 sorry, 0 axiom, 0 admit, 0 native_decide):
   1. `PbufRing` (`src/xa_acr_uring_pbuf.aln`):
      - Exact 3-way partition of all `N` buffer IDs across `{kernelOwned, fdStash, draining}`,
        pairwise disjointness, completeness, and conservation across every step.
      - Ring capacity bound (`(kernelIds).length <= N`) and non-overwrite safety on
        `returnBuf` for power-of-two `N` (`0 < N <= 65536`): returning a `draining`
        buffer never overwrites any unconsumed kernel-owned ring slot.
      - Multi-step no-double-return after `returnBuf`, partial reads retaining buffers,
        clean teardown (`outCount = 0`), and OOM/unowned-fd bulk pool reclamation on
        `disposeRing`.
   2. `RetireSpill` (`src/xa_acr_uring_pbuf.aln`):
      - Exact FIFO byte-stream preservation (`delivered ++ spill ++ stash ++ kernelBuf`)
        when no OOM occurs.
      - Step-level precedence: when both `spill` and `stash` are non-empty, any read
        step drains `spill` first and leaves `stash` untouched.
      - Zero silent mid-stream byte loss on OOM (`oomLost` sentinel forces `-5` error),
        plus constructive counterexample for round-0 unspilled retirement.
   3. `SpliceHandoff` (`src/xa_acr_uring_pbuf.aln`):
      - Multi-step lifecycle including `rearmRecv` and `exitSplice`: entering `splice(2)`
        guarantees `recvArmed = false`, `spill = []`, `stash = []`, and blocks both
        `lateCqe` and `rearmRecv` while active.
      - Non-empty fast-path buffered relay (`count > 0`) without disarming RECV.
      - Exact byte-stream linearizability and round-0 direct-splice counterexample.
   4. `SendAndDispose` (`src/xa_acr_uring_pbuf.aln`, `src/xa_acr_reactor.aln`):
      - Single-owner sequential TCP write ordering with genuine `slot +40` in-flight
        counter transitions across partial and full `IORING_OP_SEND` completions,
        plus a step-level design-invariant counterexample showing why the `slot +40 == 0`
        guard is required.
      - Readiness waiter cancellation preserving pinned-fd stash.
      - State-machine ring disposal model where `unregRc` (`0` vs `-EEXIST`) affects
        `unregDone` and both paths enforce `munmap` strictly after `close(ring_fd)`.
      - Faithful `rt_acr_uring_inline_poll` pass-0 model with all guards and explicit
        `allSubmitted` vs `sqFull` analysis. -/

namespace UringPbufSafety

/-! ============================================================================
    Shared helper: point update on `Nat -> α`
    ============================================================================ -/

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by
  simp [upd]

theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by
  simp [upd, h]

private theorem take_drop_app (k : Nat) (xs ys : List Nat) : xs.take k ++ (xs.drop k ++ ys) = xs ++ ys := by
  rw [<- List.append_assoc, List.take_append_drop]

private theorem ff {P : Prop} {b : Bool} (h1 : b = false) (h2 : b = true) : P :=
  absurd (h1.symm.trans h2) Bool.false_ne_true

/-! ============================================================================
    STAGE 1: Provided Buffer Ring Conservation, Non-Overwrite & Disposal (`PbufRing`)
    ============================================================================ -/

namespace PbufRing

def isValidRingCap (n : Nat) : Prop :=
  ∃ p : Nat, n = 2 ^ p ∧ 0 < n ∧ n ≤ 65536

inductive BufLoc where
  | kernelOwned
  | fdStash (off len : Nat)
  | draining
  deriving DecidableEq, Repr

def isKernel : BufLoc → Bool
  | .kernelOwned => true
  | _ => false

def isStash : BufLoc → Bool
  | .fdStash _ _ => true
  | _ => false

def isDraining : BufLoc → Bool
  | .draining => true
  | _ => false

def kernelIds (n : Nat) (loc : Nat → BufLoc) : List Nat :=
  (List.range n).filter (fun i => isKernel (loc i))

def stashIds (n : Nat) (loc : Nat → BufLoc) : List Nat :=
  (List.range n).filter (fun i => isStash (loc i))

def drainingIds (n : Nat) (loc : Nat → BufLoc) : List Nat :=
  (List.range n).filter (fun i => isDraining (loc i))

def outCount (n : Nat) (loc : Nat → BufLoc) : Nat :=
  (stashIds n loc).length + (drainingIds n loc).length

structure State where
  n         : Nat
  loc       : Nat → BufLoc
  tail      : Nat
  received  : Nat
  returned  : Nat
  retired   : Bool
  ringFreed : Bool

def init (n : Nat) : State :=
  { n         := n
    loc       := fun _ => .kernelOwned
    tail      := n % 65536
    received  := 0
    returned  := 0
    retired   := false
    ringFreed := false }

def Inv (s : State) : Prop :=
  s.tail = (s.n + s.returned) % 65536 ∧
  s.tail < 65536 ∧
  outCount s.n s.loc + s.returned = s.received ∧
  (∀ b, b < s.n → ∀ off len, s.loc b = .fdStash off len → off < len) ∧
  (s.ringFreed = true → s.retired = true)

inductive Step : State → State → Prop where
  /-- Multishot RECV CQE with `IORING_CQE_F_BUFFER` and `res = len > 0`. -/
  | cqeRecvBuf (s : State) (bid len : Nat)
      (hNotRet : s.retired = false)
      (hBid : bid < s.n)
      (hLen : 0 < len)
      (hOwn : s.loc bid = .kernelOwned) :
      Step s { s with
        loc      := upd s.loc bid (.fdStash 0 len)
        received := s.received + 1 }
  /-- Stale/forgotten or `res <= 0` CQE that still selected a buffer: queued to drain/recycle. -/
  | cqeLateOrZeroBuf (s : State) (bid : Nat)
      (hNotRet : s.retired = false)
      (hBid : bid < s.n)
      (hOwn : s.loc bid = .kernelOwned) :
      Step s { s with
        loc      := upd s.loc bid .draining
        received := s.received + 1 }
  /-- Partial read of `k` bytes from a stashed buffer (`off + k < len`): buffer stays stashed. -/
  | partialRead (s : State) (bid off len k : Nat)
      (hNotRet : s.retired = false)
      (hBid : bid < s.n)
      (hLoc : s.loc bid = .fdStash off len)
      (hPos : 0 < k)
      (hRem : off + k < len) :
      Step s { s with
        loc := upd s.loc bid (.fdStash (off + k) len) }
  /-- Final read exhausting a stashed buffer (`off + k == len`): moves to `draining` for return. -/
  | finishRead (s : State) (bid off len : Nat)
      (hNotRet : s.retired = false)
      (hBid : bid < s.n)
      (hLoc : s.loc bid = .fdStash off len) :
      Step s { s with
        loc := upd s.loc bid .draining }
  /-- `rt_acr_upb_recycle_locked`: return a drained buffer to the ring tail (mod 65536). -/
  | returnBuf (s : State) (bid : Nat)
      (hNotRet : s.retired = false)
      (hBid : bid < s.n)
      (hLoc : s.loc bid = .draining) :
      Step s { s with
        loc      := upd s.loc bid .kernelOwned
        tail     := (s.tail + 1) % 65536
        returned := s.returned + 1 }
  /-- `rt_acr_upb_forget_locked`: detach a stashed buffer from a closing fd for return. -/
  | forgetBuf (s : State) (bid off len : Nat)
      (hNotRet : s.retired = false)
      (hBid : bid < s.n)
      (hLoc : s.loc bid = .fdStash off len) :
      Step s { s with
        loc := upd s.loc bid .draining }
  /-- `rt_acr_upb_retire_locked`: retire the ring. Buffers of live owned fds whose spill
      `mmap` succeeded are recycled beforehand, while `oomLost` (`ep+32 := 1`) or unowned-fd
      stashes may remain unrecycled (`outCount` may be > 0) until `disposeRing` unmaps the pool. -/
  | retireRing (s : State)
      (hNotRet : s.retired = false) :
      Step s { s with retired := true }
  /-- `rt_acr_uring_dispose`: close `ring_fd` and unmap the provided-buffer pool wholesale,
      reclaiming all `N` buffers (including any unrecycled `oomLost`/unowned-fd stashes). -/
  | disposeRing (s : State)
      (hRet : s.retired = true)
      (hNotFreed : s.ringFreed = false) :
      Step s { s with ringFreed := true }

inductive Reachable (n : Nat) : State → Prop where
  | refl : Reachable n (init n)
  | step {s s' : State} : Reachable n s → Step s s' → Reachable n s'

/-! Auxiliary list-counting lemmas for the 3-way partition. -/

private theorem filter_partition_len (xs : List Nat) (loc : Nat → BufLoc) :
    (xs.filter (fun i => isKernel (loc i))).length +
    (xs.filter (fun i => isStash (loc i))).length +
    (xs.filter (fun i => isDraining (loc i))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    cases h : loc x <;> simp only [List.filter_cons, h, isKernel, isStash, isDraining, reduceIte,
      Bool.false_eq_true, List.length_cons] at ih |- <;> omega

private theorem filter_upd_len_of_not_mem (xs : List Nat) (f : Nat → Bool) (k : Nat) (v : Bool)
    (hNot : k ∉ xs) :
    (xs.filter (fun i => if i = k then v else f i)).length = (xs.filter f).length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    have hne : x ≠ k := fun heq => hNot (by simp [heq])
    have htl : k ∉ tl := fun hmem => hNot (List.mem_cons_of_mem x hmem)
    simp only [List.filter_cons, hne, ↓reduceIte]
    cases f x <;> simp [ih htl]

private theorem filter_range_upd_len (n k : Nat) (f : Nat → Bool) (v : Bool) (hk : k < n) :
    ((List.range n).filter (fun i => if i = k then v else f i)).length + (if f k then 1 else 0) =
    ((List.range n).filter f).length + (if v then 1 else 0) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
    by_cases hkm : k < m
    · have hne : m ≠ k := by omega
      have ih' := ih hkm
      simp only [List.filter_cons, List.filter_nil, hne, ↓reduceIte]
      omega
    · have hkeq : k = m := by omega
      subst hkeq
      have hNot : k ∉ List.range k := by simp
      have hsame := filter_upd_len_of_not_mem (List.range k) f k v hNot
      rw [hsame]
      simp only [List.filter_cons, List.filter_nil, ↓reduceIte]
      cases v <;> cases f k <;> simp <;> omega

private theorem outCount_eq_filter_not_kernel (n : Nat) (loc : Nat → BufLoc) :
    outCount n loc = ((List.range n).filter (fun i => !isKernel (loc i))).length := by
  unfold outCount stashIds drainingIds
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    cases h : loc x <;> simp only [List.filter_cons, h, isKernel, isStash, isDraining, Bool.not_true,
      Bool.not_false, reduceIte, Bool.false_eq_true, List.length_cons] at ih |- <;> omega

private theorem outCount_upd (n bid : Nat) (loc : Nat -> BufLoc) (v : BufLoc) (hBid : bid < n) :
    outCount n (upd loc bid v) + (if !isKernel (loc bid) then 1 else 0) =
      outCount n loc + (if !isKernel v then 1 else 0) := by
  rw [outCount_eq_filter_not_kernel, outCount_eq_filter_not_kernel]
  have hfn : (fun i => !isKernel (upd loc bid v i)) =
      (fun i => if i = bid then !isKernel v else !isKernel (loc i)) := by
    funext i
    by_cases hi : i = bid <;> simp [upd, hi]
  rw [hfn]
  exact filter_range_upd_len n bid (fun i => !isKernel (loc i)) (!isKernel v) hBid

private theorem outCount_upd_to_out (n bid : Nat) (loc : Nat -> BufLoc) (v : BufLoc)
    (hBid : bid < n) (hOld : loc bid = .kernelOwned) (hNew : isKernel v = false) :
    outCount n (upd loc bid v) = outCount n loc + 1 := by
  have h := outCount_upd n bid loc v hBid
  rw [hOld, hNew] at h
  simp only [isKernel, Bool.not_true, Bool.not_false, reduceIte, Bool.false_eq_true] at h
  omega

private theorem outCount_upd_keep_out (n bid : Nat) (loc : Nat -> BufLoc) (v : BufLoc)
    (hBid : bid < n) (hOld : isKernel (loc bid) = false) (hNew : isKernel v = false) :
    outCount n (upd loc bid v) = outCount n loc := by
  have h := outCount_upd n bid loc v hBid
  rw [hOld, hNew] at h
  simpa using h

private theorem outCount_upd_to_kernel (n bid : Nat) (loc : Nat -> BufLoc)
    (hBid : bid < n) (hOld : isKernel (loc bid) = false) :
    outCount n (upd loc bid .kernelOwned) + 1 = outCount n loc := by
  have h := outCount_upd n bid loc .kernelOwned hBid
  rw [hOld] at h
  simpa [isKernel] using h

private theorem outCount_init (n : Nat) :
    outCount n (fun _ => .kernelOwned) = 0 := by
  rw [outCount_eq_filter_not_kernel]
  simp [isKernel]

private theorem outCount_pos_of_draining (n bid : Nat) (loc : Nat → BufLoc)
    (hBid : bid < n) (hDrain : loc bid = .draining) :
    0 < outCount n loc := by
  have hMem : bid ∈ drainingIds n loc := by
    unfold drainingIds
    simp [List.mem_filter, List.mem_range, hBid, hDrain, isDraining]
  have hLen : 0 < (drainingIds n loc).length := List.length_pos_of_mem hMem
  unfold outCount
  omega

private theorem mod_ne_of_lt_diff {a b n : Nat} (hLt : a < b) (hDiff : b - a < n) :
    a % n ≠ b % n := by
  intro hEq
  have h := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hEq.symm))
  omega

private theorem pow2_le_65536_dvd (p : Nat) (hLe : 2 ^ p <= 65536) : Dvd.dvd (2 ^ p) 65536 := by
  have hp : p <= 16 := Nat.le_of_not_lt fun h => by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) h
    omega
  exact Nat.pow_dvd_pow 2 hp

private theorem mod_65536_mod_cap {x n : Nat} (hCap : isValidRingCap n) :
    (x % 65536) % n = x % n := by
  rcases hCap with ⟨p, rfl, _, hLe⟩
  exact Nat.mod_mod_of_dvd x (pow2_le_65536_dvd p hLe)

/-! Public theorems for `PbufRing`. -/

theorem partition_count (n : Nat) (loc : Nat → BufLoc) :
    (kernelIds n loc).length + (stashIds n loc).length + (drainingIds n loc).length = n := by
  unfold kernelIds stashIds drainingIds
  rw [filter_partition_len, List.length_range]

theorem partition_disjoint_ks (n : Nat) (loc : Nat → BufLoc) (b : Nat) :
    b ∈ kernelIds n loc → b ∉ stashIds n loc := by
  unfold kernelIds stashIds
  simp only [List.mem_filter]
  intro ⟨_, hk⟩ ⟨_, hs⟩
  cases h : loc b <;> simp [isKernel, isStash, h] at hk hs

theorem partition_disjoint_kd (n : Nat) (loc : Nat → BufLoc) (b : Nat) :
    b ∈ kernelIds n loc → b ∉ drainingIds n loc := by
  unfold kernelIds drainingIds
  simp only [List.mem_filter]
  intro ⟨_, hk⟩ ⟨_, hd⟩
  cases h : loc b <;> simp [isKernel, isDraining, h] at hk hd

theorem partition_disjoint_sd (n : Nat) (loc : Nat → BufLoc) (b : Nat) :
    b ∈ stashIds n loc → b ∉ drainingIds n loc := by
  unfold stashIds drainingIds
  simp only [List.mem_filter]
  intro ⟨_, hs⟩ ⟨_, hd⟩
  cases h : loc b <;> simp [isStash, isDraining, h] at hs hd

theorem partition_complete (n : Nat) (loc : Nat → BufLoc) (b : Nat) (hb : b < n) :
    b ∈ kernelIds n loc ∨ b ∈ stashIds n loc ∨ b ∈ drainingIds n loc := by
  unfold kernelIds stashIds drainingIds
  simp only [List.mem_filter, List.mem_range]
  cases h : loc b <;> simp [hb, isKernel, isStash, isDraining]

theorem init_inv (n : Nat) : Inv (init n) := by
  refine ⟨rfl, Nat.mod_lt _ (by omega), ?_, ?_, ?_⟩
  · simp [init, outCount_init]
  · intro b _ off len h; simp [init] at h
  · intro h; simp [init] at h

private theorem stash_upd {n bid : Nat} {loc : Nat -> BufLoc} {v : BufLoc}
    (h : forall b, b < n -> forall off len, loc b = .fdStash off len -> off < len)
    (hv : forall off len, v = .fdStash off len -> off < len) :
    forall b, b < n -> forall off len, upd loc bid v b = .fdStash off len -> off < len := by
  intro b hb off len hl
  unfold upd at hl
  split at hl
  . exact hv off len hl
  . exact h b hb off len hl

private theorem inv_loc {s : State} {bid r : Nat} {v : BufLoc} (hInv : Inv s)
    (hv : forall off len, v = .fdStash off len -> off < len)
    (hAcc : outCount s.n (upd s.loc bid v) + s.returned = r) :
    Inv { s with loc := upd s.loc bid v, received := r } :=
  And.intro hInv.1 (And.intro hInv.2.1 (And.intro hAcc (And.intro (stash_upd hInv.2.2.2.1 hv) hInv.2.2.2.2)))

theorem step_inv {s s' : State} (hInv : Inv s) (hStep : Step s s') : Inv s' := by
  have hAcc := hInv.2.2.1
  cases hStep with
  | cqeRecvBuf bid len _ hBid hLen hOwn =>
    have h := outCount_upd_to_out s.n bid s.loc (.fdStash 0 len) hBid hOwn rfl
    exact inv_loc hInv (fun _ _ h => by injection h; omega) (by omega)
  | cqeLateOrZeroBuf bid _ hBid hOwn =>
    have h := outCount_upd_to_out s.n bid s.loc .draining hBid hOwn rfl
    exact inv_loc hInv nofun (by omega)
  | partialRead bid off len k _ hBid hLoc _ hRem =>
    have h := outCount_upd_keep_out s.n bid s.loc (.fdStash (off + k) len) hBid (by rw [hLoc]; rfl) rfl
    exact inv_loc hInv (fun _ _ h => by injection h; omega) (by omega)
  | finishRead bid off len _ hBid hLoc | forgetBuf bid off len _ hBid hLoc =>
    have h := outCount_upd_keep_out s.n bid s.loc .draining hBid (by rw [hLoc]; rfl) rfl
    exact inv_loc hInv nofun (by omega)
  | returnBuf bid _ hBid hLoc =>
    have h := outCount_upd_to_kernel s.n bid s.loc hBid (by rw [hLoc]; rfl)
    have hTail := hInv.1
    refine And.intro (by dsimp only; omega) (And.intro (Nat.mod_lt _ (by omega)) (And.intro ?_
      (And.intro (stash_upd hInv.2.2.2.1 nofun) hInv.2.2.2.2)))
    dsimp only
    omega
  | retireRing _ =>
    exact And.intro hInv.1 (And.intro hInv.2.1 (And.intro hAcc (And.intro hInv.2.2.2.1 fun _ => rfl)))
  | disposeRing hRet _ =>
    exact And.intro hInv.1 (And.intro hInv.2.1 (And.intro hAcc (And.intro hInv.2.2.2.1 fun _ => hRet)))

private theorem reachable_n_eq {n : Nat} {s : State} (h : Reachable n s) : s.n = n := by
  induction h with
  | refl => rfl
  | step _ hStep ih => cases hStep <;> exact ih

theorem reachable_inv {n : Nat} {s : State} (h : Reachable n s) : Inv s := by
  induction h with
  | refl => exact init_inv n
  | step _ hStep ih => exact step_inv ih hStep

theorem conservation_all_N {n : Nat} {s : State} (h : Reachable n s) :
    (kernelIds s.n s.loc).length + (stashIds s.n s.loc).length + (drainingIds s.n s.loc).length = n := by
  rw [partition_count, reachable_n_eq h]

/-- Ring capacity invariant: for every reachable state, the number of unconsumed slots
    published to the kernel `(n + returned) - received` equals `(kernelIds).length <= n`,
    and the 16-bit tail matches `(n + returned) % 65536`. -/
theorem ring_capacity_bound {n : Nat} {s : State} (h : Reachable n s) :
    s.received ≤ s.n + s.returned ∧
    (s.n + s.returned) - s.received = (kernelIds s.n s.loc).length ∧
    (kernelIds s.n s.loc).length ≤ n ∧
    s.tail = (s.n + s.returned) % 65536 := by
  have hInv := reachable_inv h
  have hPart := partition_count s.n s.loc
  have hn := reachable_n_eq h
  have hAcc := hInv.2.2.1
  unfold outCount at hAcc
  refine ⟨by omega, by omega, by omega, hInv.1⟩

/-- Ring non-overwrite safety for power-of-two capacity `n` (`0 < n <= 65536`):
    whenever `returnBuf` publishes a drained buffer at producer index `s.n + s.returned`,
    the unconsumed kernel window `[s.received, s.n + s.returned)` has size strictly less
    than `n`, so the written ring slot `(s.n + s.returned) % n` is disjoint from every
    unconsumed kernel slot `j % n`, and after the step `(kernelIds).length <= n` holds. -/
theorem ring_no_overwrite_on_return {n : Nat} {s : State} (bid : Nat)
    (hCap : isValidRingCap n)
    (hReach : Reachable n s)
    (hNotRet : s.retired = false)
    (hBid : bid < s.n)
    (hDrain : s.loc bid = .draining) :
    let s' : State := { s with
      loc      := upd s.loc bid .kernelOwned
      tail     := (s.tail + 1) % 65536
      returned := s.returned + 1 }
    Step s s' ∧
    s.tail % n = (s.n + s.returned) % n ∧
    (s.n + s.returned) - s.received < n ∧
    (∀ j, s.received ≤ j → j < s.n + s.returned → j % n ≠ s.tail % n) ∧
    (kernelIds s'.n s'.loc).length ≤ n ∧
    bid ∈ kernelIds s'.n s'.loc := by
  have hStep := Step.returnBuf s bid hNotRet hBid hDrain
  have hBound := ring_capacity_bound hReach
  have hBound' := ring_capacity_bound (Reachable.step hReach hStep)
  have hOutPos := outCount_pos_of_draining s.n bid s.loc hBid hDrain
  have hPart := partition_count s.n s.loc
  have hn := reachable_n_eq hReach
  unfold outCount at hOutPos
  have hStrict : (s.n + s.returned) - s.received < n := by omega
  have hTailMod : s.tail % n = (s.n + s.returned) % n := by rw [hBound.2.2.2]; exact mod_65536_mod_cap hCap
  refine ⟨hStep, hTailMod, hStrict, ?_, hBound'.2.2.1, ?_⟩
  . intro j hjLo hjHi
    rw [hTailMod]; exact mod_ne_of_lt_diff hjHi (by omega)
  · unfold kernelIds
    simp [List.mem_filter, List.mem_range, hBid, upd_same, isKernel]

theorem partial_read_retains_buf (s : State) (bid off len k : Nat)
    (hNotRet : s.retired = false) (hBid : bid < s.n)
    (hLoc : s.loc bid = .fdStash off len) (hPos : 0 < k) (hRem : off + k < len) :
    let s' : State := { s with loc := upd s.loc bid (.fdStash (off + k) len) }
    Step s s' ∧ bid ∈ stashIds s'.n s'.loc ∧ s'.returned = s.returned ∧ s'.tail = s.tail := by
  refine ⟨Step.partialRead s bid off len k hNotRet hBid hLoc hPos hRem, ?_, rfl, rfl⟩
  unfold stashIds
  simp [List.mem_filter, List.mem_range, hBid, upd_same, isStash]

/-- After `returnBuf` returns `bid` to the kernel, no immediate second `returnBuf` on `bid`
    can occur (any step on `bid` that changes `loc bid` from `kernelOwned` must first be a
    kernel CQE acquiring `bid`). -/
theorem return_blocks_immediate_double_return {n : Nat} {s : State} (bid : Nat)
    (hReach : Reachable n s)
    (hNotRet : s.retired = false)
    (hBid : bid < s.n)
    (hDrain : s.loc bid = .draining) :
    let s' : State := { s with
      loc      := upd s.loc bid .kernelOwned
      tail     := (s.tail + 1) % 65536
      returned := s.returned + 1 }
    Reachable n s' ∧
    bid ∉ drainingIds s'.n s'.loc ∧
    (∀ s'', Step s' s'' → s''.returned = s'.returned + 1 →
      ∃ bid2, bid2 ≠ bid ∧ s'.loc bid2 = .draining) := by
  have hStep := Step.returnBuf s bid hNotRet hBid hDrain
  have hReach' := Reachable.step hReach hStep
  refine ⟨hReach', ?_, ?_⟩
  · unfold drainingIds
    simp [List.mem_filter, upd_same, isDraining]
  . intro s'' hStep2 hRetInc
    cases hStep2 with
    | returnBuf bid2 _ _ hDrain2 =>
      exact Exists.intro bid2 (And.intro (fun hEq => by subst hEq; simp [upd_same] at hDrain2) hDrain2)
    | _ => simp at hRetInc

private theorem step_of_retired {s s' : State} (hRet : s.retired = true) (h : Step s s') :
    s.ringFreed = false /\ s' = { s with ringFreed := true } := by
  cases h <;> first
    | exact And.intro (by assumption) rfl
    | exact ff (by assumption) hRet

/-- Clean teardown: when all stashed and draining buffers are recycled before retirement
    (`outCount = 0`), every buffer ID is back in `kernelIds`, `returned = received`, and
    the only remaining enabled transition is `disposeRing`. -/
theorem clean_teardown_zero_unreturned {n : Nat} {s : State}
    (h : Reachable n s) (hRet : s.retired = true) (hEmpty : outCount s.n s.loc = 0) :
    (kernelIds s.n s.loc).length = n ∧
    stashIds s.n s.loc = [] ∧
    drainingIds s.n s.loc = [] ∧
    s.returned = s.received ∧
    (∀ s', Step s s' → s'.ringFreed = true) := by
  have hAcc := (reachable_inv h).2.2.1
  have hpart := partition_count s.n s.loc
  have hn := reachable_n_eq h
  rw [hEmpty] at hAcc
  unfold outCount at hEmpty
  exact And.intro (by omega) (And.intro (List.eq_nil_of_length_eq_zero (by omega))
    (And.intro (List.eq_nil_of_length_eq_zero (by omega)) (And.intro (by omega)
      fun _ hStep => by rw [(step_of_retired hRet hStep).2])))

/-- General disposal reclamation (including `oomLost` / unowned-fd retirement):
    once `rt_acr_uring_dispose` frees the ring pool (`ringFreed = true`), the ring is
    retired, all `n` buffers in the pool (both kernel-owned and any unrecycled stashed/draining
    buffers from `oomLost` or unowned fds) are accounted for in the unmapped pool, and no
    further buffer-ring step is enabled. -/
theorem dispose_reclaims_all_N_including_oom {n : Nat} {s : State}
    (h : Reachable n s) (hFreed : s.ringFreed = true) :
    s.retired = true ∧
    (kernelIds s.n s.loc).length + outCount s.n s.loc = n ∧
    (∀ s', ¬ Step s s') := by
  have hInv := reachable_inv h
  have hRet : s.retired = true := hInv.2.2.2.2 hFreed
  have hPart := partition_count s.n s.loc
  have hn := reachable_n_eq h
  refine ⟨hRet, by unfold outCount; omega, ?_⟩
  exact fun _ hStep => Bool.false_ne_true ((step_of_retired hRet hStep).1.symm.trans hFreed)

/-- Non-vacuity witness: `retire_locked` can retire a ring while `oomLost` / unowned fds
    still hold unrecycled stashed buffers (`outCount > 0`), and `disposeRing` then unmaps
    the entire pool cleanly. -/
theorem retire_with_oom_unrecycled_reachable :
    ∃ s : State,
      Reachable 4 s ∧ s.retired = true ∧ s.ringFreed = true ∧ outCount s.n s.loc = 1 := by
  have hOut := outCount_upd_to_out 4 0 (fun _ => .kernelOwned) (.fdStash 0 64) (by omega) rfl rfl
  rw [outCount_init] at hOut
  exact Exists.intro _ (And.intro (Reachable.step (Reachable.step (Reachable.step Reachable.refl
    (Step.cqeRecvBuf _ 0 64 rfl (by decide) (by omega) rfl)) (Step.retireRing _ rfl)) (Step.disposeRing _ rfl rfl))
    (And.intro rfl (And.intro rfl hOut)))

end PbufRing

/-! ============================================================================
    STAGE 2: Ring Retirement & Handle Spill Safety (`RetireSpill`)
    ============================================================================ -/

namespace RetireSpill

inductive EndKind where
  | none
  | eof
  | err (code : Nat)
  deriving DecidableEq, Repr

inductive SpillState where
  | empty
  | bytes (buf : List Nat) (endMark : EndKind)
  | oomLost
  deriving DecidableEq, Repr

inductive ReadOutcome where
  | data (bs : List Nat)
  | eof
  | err (code : Nat)
  | retryEpoll
  deriving DecidableEq, Repr

def spillBytes : SpillState → List Nat
  | .empty => []
  | .bytes buf _ => buf
  | .oomLost => []

def spillEnd : SpillState → EndKind
  | .empty => .none
  | .bytes _ em => em
  | .oomLost => .none

def combineEnd (oldEnd newEnd : EndKind) : EndKind :=
  match newEnd with
  | .none => oldEnd
  | _ => newEnd

def endOutcome : EndKind → ReadOutcome
  | .none => .retryEpoll
  | .eof => .eof
  | .err c => .err c

structure State where
  delivered   : List Nat
  spill       : SpillState
  stash       : List Nat
  stashEnd    : EndKind
  kernelBuf   : List Nat
  kernelEnd   : EndKind
  ringLive    : Bool
  lastOutcome : Option ReadOutcome

def init (orig : List Nat) (kEnd : EndKind) : State :=
  { delivered   := []
    spill       := .empty
    stash       := []
    stashEnd    := .none
    kernelBuf   := orig
    kernelEnd   := kEnd
    ringLive    := true
    lastOutcome := Option.none }

def streamOf (s : State) : List Nat :=
  s.delivered ++ spillBytes s.spill ++ s.stash ++ s.kernelBuf

def Inv (orig : List Nat) (s : State) : Prop :=
  (s.spill ≠ .oomLost → streamOf s = orig) ∧
  (s.ringLive = false → s.stash = [] ∧ s.stashEnd = .none)

inductive Step : State → State → Prop where
  /-- Multishot RECV CQE moves `k` bytes from `kernelBuf` to the tail of `stash`. -/
  | recvCqe (s : State) (k : Nat)
      (hLive : s.ringLive = true)
      (hPos : 0 < k)
      (hLe : k ≤ s.kernelBuf.length) :
      Step s { s with
        stash     := s.stash ++ s.kernelBuf.take k
        kernelBuf := s.kernelBuf.drop k }
  /-- Multishot RECV CQE delivers terminal EOF or error after `kernelBuf` is empty. -/
  | recvCqeEnd (s : State)
      (hLive : s.ringLive = true)
      (hEmpty : s.kernelBuf = [])
      (hKEnd : s.kernelEnd ≠ .none)
      (hSEnd : s.stashEnd = .none) :
      Step s { s with
        stashEnd  := s.kernelEnd
        kernelEnd := .none }
  /-- `rt_acr_upb_spill_take`: drain up to `k` bytes from `slot +32` before stash or socket. -/
  | readFromSpill (s : State) (bs : List Nat) (em : EndKind) (k : Nat)
      (hSpill : s.spill = .bytes bs em)
      (hPos : 0 < k)
      (hNonEmpty : bs ≠ []) :
      Step s { s with
        delivered   := s.delivered ++ bs.take k
        spill       := if bs.drop k = [] ∧ em = .none then .empty else .bytes (bs.drop k) em
        lastOutcome := some (.data (bs.take k)) }
  /-- `rt_acr_upb_spill_take`: report spilled EOF/error once spilled bytes are exhausted and detach. -/
  | readSpillEnd (s : State) (em : EndKind)
      (hSpill : s.spill = .bytes [] em)
      (hEm : em ≠ .none) :
      Step s { s with
        spill       := .empty
        lastOutcome := some (endOutcome em) }
  /-- `rt_acr_upb_spill_take`: `slot +32 == 1` (`oomLost`) forces `-5` error, never skipping bytes. -/
  | readSpillOom (s : State)
      (hOom : s.spill = .oomLost) :
      Step s { s with lastOutcome := some (.err 5) }
  /-- `rt_acr_upb_take_locked`: drain up to `k` bytes from `stash` when `spill` is empty. -/
  | readFromStash (s : State) (k : Nat)
      (hSpill : s.spill = .empty)
      (hLive : s.ringLive = true)
      (hPos : 0 < k)
      (hNonEmpty : s.stash ≠ []) :
      Step s { s with
        delivered   := s.delivered ++ s.stash.take k
        stash       := s.stash.drop k
        lastOutcome := some (.data (s.stash.take k)) }
  /-- `rt_acr_upb_recv_locked`: deliver pending stash EOF/error once `spill` and `stash` are empty. -/
  | readStashEnd (s : State)
      (hSpill : s.spill = .empty)
      (hLive : s.ringLive = true)
      (hStash : s.stash = [])
      (hEnd : s.stashEnd ≠ .none) :
      Step s { s with
        stashEnd    := .none
        lastOutcome := some (endOutcome s.stashEnd) }
  /-- `-1000` fallback to epoll `recvfrom` after ring retired and `spill` rechecked empty. -/
  | readFallbackEpoll (s : State) (k : Nat)
      (hSpill : s.spill = .empty)
      (hRet : s.ringLive = false)
      (hStash : s.stash = [])
      (hPos : 0 < k)
      (hNonEmpty : s.kernelBuf ≠ []) :
      Step s { s with
        delivered   := s.delivered ++ s.kernelBuf.take k
        kernelBuf   := s.kernelBuf.drop k
        lastOutcome := some (.data (s.kernelBuf.take k)) }
  /-- `rt_acr_upb_retire_locked` + `rt_acr_upb_spill_all_locked` (`mmap` succeeds). -/
  | retireSpillOk (s : State)
      (hLive : s.ringLive = true)
      (hNotOom : s.spill ≠ .oomLost) :
      Step s { s with
        spill    :=
          if spillBytes s.spill ++ s.stash = [] ∧ combineEnd (spillEnd s.spill) s.stashEnd = .none
          then .empty
          else .bytes (spillBytes s.spill ++ s.stash) (combineEnd (spillEnd s.spill) s.stashEnd)
        stash    := []
        stashEnd := .none
        ringLive := false }
  /-- `rt_acr_upb_retire_locked` + `rt_acr_upb_spill_put_locked` (`mmap` fails -> `oomLost`). -/
  | retireSpillOom (s : State)
      (hLive : s.ringLive = true)
      (hPending : s.stash ≠ [] ∨ s.stashEnd ≠ .none) :
      Step s { s with
        spill    := .oomLost
        stash    := []
        stashEnd := .none
        ringLive := false }

inductive Reachable (orig : List Nat) (kEnd : EndKind) : State → Prop where
  | refl : Reachable orig kEnd (init orig kEnd)
  | step {s s' : State} : Reachable orig kEnd s → Step s s' → Reachable orig kEnd s'

private theorem spillBytes_mk (bs : List Nat) (em : EndKind) :
    spillBytes (if bs = [] ∧ em = .none then .empty else .bytes bs em) = bs := by
  by_cases h : bs = [] ∧ em = .none
  · simp [h, spillBytes]
  · simp [h, spillBytes]

theorem init_inv (orig : List Nat) (kEnd : EndKind) : Inv orig (init orig kEnd) := by
  refine ⟨?_, ?_⟩
  · intro _; simp [init, streamOf, spillBytes]
  · intro h; simp [init] at h

private theorem ne_oom {s : State} {x : SpillState} (h : s.spill = x) (hx : Not (x = .oomLost)) :
    Not (s.spill = .oomLost) := by
  rw [h]; exact hx

theorem step_inv {orig : List Nat} {s s' : State} (hInv : Inv orig s) (hStep : Step s s') :
    Inv orig s' := by
  rcases hInv with ⟨hStream, hRet⟩
  cases hStep with
  | recvCqe k hLive _ _ =>
    refine And.intro (fun hNO => ?_) (fun h => ff h hLive)
    rw [<- hStream hNO]
    simp only [streamOf, List.append_assoc, List.take_append_drop]
  | recvCqeEnd hLive _ _ _ | readStashEnd _ hLive _ _ =>
    exact And.intro hStream (fun h => ff h hLive)
  | readFromSpill _ _ _ hSpill _ _ | readSpillEnd _ hSpill _ =>
    refine And.intro (fun _ => ?_) hRet
    rw [<- hStream (ne_oom hSpill nofun)]
    simp only [streamOf, spillBytes_mk]
    simp only [hSpill, spillBytes, List.append_assoc, take_drop_app]
  | readSpillOom hOom => exact And.intro (fun hNotOom => absurd hOom hNotOom) hRet
  | readFromStash k hSpill hLive _ _ =>
    refine And.intro (fun _ => ?_) (fun h => ff h hLive)
    rw [<- hStream (ne_oom hSpill nofun)]
    simp only [streamOf, hSpill, spillBytes, List.append_nil, List.append_assoc, take_drop_app]
  | readFallbackEpoll k hSpill _ hStash _ _ =>
    refine And.intro (fun _ => ?_) hRet
    rw [<- hStream (ne_oom hSpill nofun)]
    simp only [streamOf, hSpill, hStash, spillBytes, List.append_nil, List.append_assoc, List.take_append_drop]
  | retireSpillOk _ hNotOom =>
    refine And.intro (fun _ => ?_) (fun _ => And.intro rfl rfl)
    rw [<- hStream hNotOom]
    simp only [streamOf, spillBytes_mk, List.append_nil, List.append_assoc]
  | retireSpillOom _ _ => exact And.intro (fun h => absurd rfl h) (fun _ => And.intro rfl rfl)

theorem reachable_inv {orig : List Nat} {kEnd : EndKind} {s : State}
    (h : Reachable orig kEnd s) : Inv orig s := by
  induction h with
  | refl => exact init_inv orig kEnd
  | step _ hStep ih => exact step_inv ih hStep

theorem fifo_stream_preserved_no_oom {orig : List Nat} {kEnd : EndKind} {s : State}
    (h : Reachable orig kEnd s) (hNotOom : s.spill ≠ .oomLost) :
    streamOf s = orig :=
  (reachable_inv h).1 hNotOom

theorem retired_ring_no_stranded_stash {orig : List Nat} {kEnd : EndKind} {s : State}
    (h : Reachable orig kEnd s) (hRet : s.ringLive = false) :
    s.stash = [] ∧ s.stashEnd = .none :=
  (reachable_inv h).2 hRet

/-- Step-level precedence: on any state with both non-empty `spill` (`bs != []`) and
    non-empty `stash`, ANY read step (any step that delivers bytes or produces a new
    `lastOutcome`) MUST drain from `spill` first and leave `stash` and `stashEnd`
    completely untouched. -/
theorem tcp_read_drains_spill_before_stash {s s' : State} {bs : List Nat} {em : EndKind}
    (hSpill : s.spill = .bytes bs em)
    (hBs : bs ≠ [])
    (hStash : s.stash ≠ [])
    (hStep : Step s s')
    (hRead : s'.delivered ≠ s.delivered ∨ s'.lastOutcome ≠ s.lastOutcome) :
    s'.stash = s.stash ∧
    s'.stash ≠ [] ∧
    s'.stashEnd = s.stashEnd ∧
    (∃ k, 0 < k ∧ s'.delivered = s.delivered ++ bs.take k ∧
      s'.lastOutcome = some (.data (bs.take k))) := by
  cases hStep with
  | readFromSpill bs2 em2 k hSpill2 hPos _ =>
    rw [hSpill] at hSpill2
    injection hSpill2 with hBsEq _
    subst hBsEq
    exact ⟨rfl, hStash, rfl, k, hPos, rfl, rfl⟩
  | readSpillEnd _ hSpill2 _ =>
    rw [hSpill] at hSpill2
    injection hSpill2 with hBsEq _
    exact absurd hBsEq hBs
  | recvCqe _ _ _ _ | recvCqeEnd _ _ _ _ | retireSpillOk _ _ | retireSpillOom _ _ => simp at hRead
  | _ => simp_all

theorem oom_blocks_silent_skip_to_stash {s s' : State}
    (hOom : s.spill = .oomLost) (hStep : Step s s') :
    s'.delivered = s.delivered := by
  cases hStep <;> first | rfl | simp_all

theorem oom_next_read_returns_error (s : State) (hOom : s.spill = .oomLost) :
    let s' := { s with lastOutcome := some (.err 5) }
    Step s s' ∧ s'.lastOutcome = some (.err 5) ∧ s'.delivered = s.delivered ∧ s'.spill = .oomLost :=
  ⟨Step.readSpillOom s hOom, rfl, rfl, hOom⟩

theorem oom_sticky_across_steps {s s' : State}
    (hOom : s.spill = .oomLost) (hStep : Step s s') :
    s'.spill = .oomLost := by
  cases hStep <;> first | exact hOom | rfl | simp_all

theorem retire_ok_preserves_exact_stream (s : State)
    (hLive : s.ringLive = true) (hNotOom : s.spill ≠ .oomLost) :
    let s' : State := { s with
      spill    :=
        if spillBytes s.spill ++ s.stash = [] ∧ combineEnd (spillEnd s.spill) s.stashEnd = .none
        then .empty
        else .bytes (spillBytes s.spill ++ s.stash) (combineEnd (spillEnd s.spill) s.stashEnd)
      stash    := []
      stashEnd := .none
      ringLive := false }
    Step s s' ∧ streamOf s' = streamOf s ∧ s'.stash = [] := by
  refine ⟨Step.retireSpillOk s hLive hNotOom, ?_, rfl⟩
  unfold streamOf
  dsimp only
  rw [spillBytes_mk]
  simp only [List.append_nil, List.append_assoc]

theorem fallback_recheck_safe {orig : List Nat} {kEnd : EndKind} {s : State}
    (h : Reachable orig kEnd s) (hRet : s.ringLive = false) (hSpill : s.spill = .empty) :
    s.delivered ++ s.kernelBuf = orig := by
  have hs := (reachable_inv h).1 (ne_oom hSpill nofun)
  simpa [streamOf, hSpill, (reachable_inv h |>.2 hRet).1, spillBytes] using hs

theorem complete_drain_equals_orig {orig : List Nat} {kEnd : EndKind} {s : State}
    (h : Reachable orig kEnd s) (hSpill : s.spill = .empty)
    (hStash : s.stash = []) (hKernel : s.kernelBuf = []) :
    s.delivered = orig := by
  have hs := fifo_stream_preserved_no_oom h (ne_oom hSpill nofun)
  simpa [streamOf, hSpill, hStash, hKernel, spillBytes] using hs

/-- Constructive counterexample: round-0 unspilled retirement (discarding `stash` on ring
    retirement instead of spilling to `slot +32`) silently truncates mid-stream bytes. -/
def brokenUnspilledRetire (s : State) : State :=
  { s with stash := [], stashEnd := .none, ringLive := false }

theorem broken_unspilled_retire_truncates :
    let orig : List Nat := [10, 20, 30]
    let s0 := init orig .eof
    let s1 : State := { s0 with stash := s0.kernelBuf.take 2, kernelBuf := s0.kernelBuf.drop 2 }
    let sBroken := brokenUnspilledRetire s1
    Step s0 s1 ∧ streamOf s1 = orig ∧ streamOf sBroken = [30] ∧ streamOf sBroken ≠ orig := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Step.recvCqe (init [10, 20, 30] .eof) 2 rfl (by omega) (by decide)
  · rfl
  · rfl
  · decide

end RetireSpill

/-! ============================================================================
    STAGE 3: Splice Pre-Relay & Multishot RECV Disarm/Rearm Handoff (`SpliceHandoff`)
    ============================================================================ -/

namespace SpliceHandoff

def budgetOk (rem : Option Nat) (k : Nat) : Prop :=
  match rem with
  | Option.none => True
  | some n => k ≤ n

def subBudget (rem : Option Nat) (k : Nat) : Option Nat :=
  match rem with
  | Option.none => Option.none
  | some n => some (n - k)

structure State where
  dst          : List Nat
  spill        : List Nat
  stash        : List Nat
  kernelBuf    : List Nat
  recvArmed    : Bool
  cancelSent   : Bool
  spliceActive : Bool
  remTarget    : Option Nat

def init (origDst origSpill origStash origKern : List Nat) (armed : Bool) (target : Option Nat) : State :=
  { dst          := origDst
    spill        := origSpill
    stash        := origStash
    kernelBuf    := origKern
    recvArmed    := armed
    cancelSent   := false
    spliceActive := false
    remTarget    := target }

def remStream (s : State) : List Nat :=
  s.spill ++ s.stash ++ s.kernelBuf

def totalStream (s : State) : List Nat :=
  s.dst ++ remStream s

def Inv (origDst origSpill origStash origKern : List Nat) (s : State) : Prop :=
  totalStream s = origDst ++ origSpill ++ origStash ++ origKern ∧
  (s.spliceActive = true → s.recvArmed = false ∧ s.spill = [] ∧ s.stash = [])

inductive Step : State → State → Prop where
  /-- Relay `k > 0` bytes from `spill` to `dst` without disarming multishot RECV. -/
  | relaySpill (s : State) (k : Nat)
      (hNoSplice : s.spliceActive = false)
      (hPos : 0 < k)
      (hLe : k ≤ s.spill.length)
      (hBudget : budgetOk s.remTarget k) :
      Step s { s with
        dst       := s.dst ++ s.spill.take k
        spill     := s.spill.drop k
        remTarget := subBudget s.remTarget k }
  /-- Relay `k > 0` bytes from `stash` to `dst` once `spill` is empty (without disarming). -/
  | relayStash (s : State) (k : Nat)
      (hNoSplice : s.spliceActive = false)
      (hSpill : s.spill = [])
      (hPos : 0 < k)
      (hLe : k ≤ s.stash.length)
      (hBudget : budgetOk s.remTarget k) :
      Step s { s with
        dst       := s.dst ++ s.stash.take k
        stash     := s.stash.drop k
        remTarget := subBudget s.remTarget k }
  /-- Late multishot RECV CQE arriving while RECV is still armed (even after cancel requested). -/
  | lateCqe (s : State) (k : Nat)
      (hNoSplice : s.spliceActive = false)
      (hArmed : s.recvArmed = true)
      (hPos : 0 < k)
      (hLe : k ≤ s.kernelBuf.length) :
      Step s { s with
        stash     := s.stash ++ s.kernelBuf.take k
        kernelBuf := s.kernelBuf.drop k }
  /-- Detaching reader (`+168`) requests cancellation of armed multishot RECV. -/
  | requestCancel (s : State)
      (hNoSplice : s.spliceActive = false)
      (hSpill : s.spill = [])
      (hStash : s.stash = [])
      (hArmed : s.recvArmed = true) :
      Step s { s with cancelSent := true }
  /-- Kernel completes cancellation, disarming multishot RECV (`e+0 = 0`). -/
  | cancelComplete (s : State)
      (hNoSplice : s.spliceActive = false)
      (hArmed : s.recvArmed = true)
      (hSent : s.cancelSent = true) :
      Step s { s with recvArmed := false }
  /-- Re-arm multishot RECV after a splice finishes (allowed only when `spliceActive = false`). -/
  | rearmRecv (s : State)
      (hNoSplice : s.spliceActive = false)
      (hDisarmed : s.recvArmed = false) :
      Step s { s with recvArmed := true, cancelSent := false }
  /-- Ring retirement spills stash to `slot +32` and disarms RECV before splice handoff. -/
  | retireSpill (s : State)
      (hNoSplice : s.spliceActive = false) :
      Step s { s with
        spill     := s.spill ++ s.stash
        stash     := []
        recvArmed := false }
  /-- `rt_acr_upb_splice_pre` returns `(tot, 0)` once disarmed and both `spill` & `stash` empty. -/
  | enterSplice (s : State)
      (hNoSplice : s.spliceActive = false)
      (hDisarmed : s.recvArmed = false)
      (hSpill : s.spill = [])
      (hStash : s.stash = []) :
      Step s { s with spliceActive := true }
  /-- `splice(2)` pipe stage moves `k > 0` bytes directly from `kernelBuf` to `dst`. -/
  | spliceKernel (s : State) (k : Nat)
      (hSplice : s.spliceActive = true)
      (hPos : 0 < k)
      (hLe : k ≤ s.kernelBuf.length)
      (hBudget : budgetOk s.remTarget k) :
      Step s { s with
        dst       := s.dst ++ s.kernelBuf.take k
        kernelBuf := s.kernelBuf.drop k
        remTarget := subBudget s.remTarget k }
  /-- Exit `splice(2)` back to normal socket mode (allowing subsequent `rearmRecv`). -/
  | exitSplice (s : State)
      (hSplice : s.spliceActive = true) :
      Step s { s with spliceActive := false }

inductive Reachable (origDst origSpill origStash origKern : List Nat)
    (armed : Bool) (target : Option Nat) : State → Prop where
  | refl : Reachable origDst origSpill origStash origKern armed target
      (init origDst origSpill origStash origKern armed target)
  | step {s s' : State} :
      Reachable origDst origSpill origStash origKern armed target s →
      Step s s' →
      Reachable origDst origSpill origStash origKern armed target s'

theorem init_inv (origDst origSpill origStash origKern : List Nat)
    (armed : Bool) (target : Option Nat) :
    Inv origDst origSpill origStash origKern
      (init origDst origSpill origStash origKern armed target) := by
  refine ⟨?_, ?_⟩
  · simp [init, totalStream, remStream, List.append_assoc]
  · intro h; simp [init] at h

theorem step_inv {origDst origSpill origStash origKern : List Nat} {s s' : State}
    (hInv : Inv origDst origSpill origStash origKern s) (hStep : Step s s') :
    Inv origDst origSpill origStash origKern s' := by
  rcases hInv with ⟨hLin, hPre⟩
  cases hStep with
  | relaySpill _ hNoSplice _ _ _ | lateCqe _ hNoSplice _ _ _ | retireSpill hNoSplice =>
    refine And.intro ?_ (ff hNoSplice)
    rw [<- hLin]
    simp only [totalStream, remStream, List.append_nil, List.append_assoc, List.take_append_drop, take_drop_app]
  | relayStash k hNoSplice hSpill _ _ _ =>
    refine And.intro ?_ (ff hNoSplice)
    rw [<- hLin]
    simp only [totalStream, remStream, hSpill, List.nil_append, List.append_assoc, take_drop_app]
  | requestCancel hNoSplice _ _ _ | cancelComplete hNoSplice _ _ | rearmRecv hNoSplice _ =>
    exact And.intro hLin (ff hNoSplice)
  | enterSplice _ hDisarmed hSpill hStash =>
    refine ⟨hLin, fun _ => ⟨hDisarmed, hSpill, hStash⟩⟩
  | spliceKernel k hSplice _ _ _ =>
    have ⟨hDisarmed, hSpill, hStash⟩ := hPre hSplice
    refine ⟨?_, fun _ => ⟨hDisarmed, hSpill, hStash⟩⟩
    rw [<- hLin]
    simp only [totalStream, remStream, hSpill, hStash, List.nil_append, List.append_assoc, List.take_append_drop]
  | exitSplice _ =>
    refine ⟨hLin, ?_⟩
    intro h; simp at h

theorem reachable_inv {origDst origSpill origStash origKern : List Nat}
    {armed : Bool} {target : Option Nat} {s : State}
    (h : Reachable origDst origSpill origStash origKern armed target s) :
    Inv origDst origSpill origStash origKern s := by
  induction h with
  | refl => exact init_inv origDst origSpill origStash origKern armed target
  | step _ hStep ih => exact step_inv ih hStep

theorem byte_stream_linearizable {origDst origSpill origStash origKern : List Nat}
    {armed : Bool} {target : Option Nat} {s : State}
    (h : Reachable origDst origSpill origStash origKern armed target s) :
    s.dst ++ remStream s = origDst ++ origSpill ++ origStash ++ origKern :=
  (reachable_inv h).1

theorem splice_precondition_disarmed_and_empty {origDst origSpill origStash origKern : List Nat}
    {armed : Bool} {target : Option Nat} {s : State}
    (h : Reachable origDst origSpill origStash origKern armed target s)
    (hSplice : s.spliceActive = true) :
    s.recvArmed = false ∧ s.spill = [] ∧ s.stash = [] :=
  (reachable_inv h).2 hSplice

/-- While `splice(2)` is active on any reachable state, every enabled transition keeps
    `recvArmed = false`, `spill = []`, and `stash = []` (neither `lateCqe` nor `rearmRecv`
    can fire until `exitSplice` ends the splice). -/
theorem splice_active_preserves_disarmed_and_empty {origDst origSpill origStash origKern : List Nat}
    {armed : Bool} {target : Option Nat} {s s' : State}
    (h : Reachable origDst origSpill origStash origKern armed target s)
    (hSplice : s.spliceActive = true)
    (hStep : Step s s') :
    s'.recvArmed = false ∧ s'.spill = [] ∧ s'.stash = [] := by
  have ⟨hDis, hSp, hSt⟩ := splice_precondition_disarmed_and_empty h hSplice
  cases hStep with
  | spliceKernel _ _ _ _ _ => exact ⟨hDis, hSp, hSt⟩
  | exitSplice _ => exact ⟨hDis, hSp, hSt⟩
  | _ => exact ff (by assumption) hSplice

/-- Fast path: when `0 < count <= spill.length + stash.length`, `rt_acr_upb_splice_pre`
    relays `count` non-empty bytes from `spill` and/or `stash` directly without disarming
    multishot RECV or entering `splice(2)` (using only positive-byte relay steps). -/
theorem buffered_count_relays_without_disarm
    (origDst origSpill origStash origKern : List Nat) (count : Nat)
    (hPos : 0 < count)
    (hFit : count ≤ origSpill.length + origStash.length) :
    ∃ s' : State,
      Reachable origDst origSpill origStash origKern true (some count) s' ∧
      s'.dst.length = origDst.length + count ∧
      s'.recvArmed = true ∧ s'.spliceActive = false ∧ s'.remTarget = some 0 ∧
      s'.dst ++ remStream s' = origDst ++ origSpill ++ origStash ++ origKern := by
  let s0 := init origDst origSpill origStash origKern true (some count)
  by_cases hSpillZero : origSpill.length = 0
  . have hr1 := Reachable.step Reachable.refl (Step.relayStash s0 count rfl
      (List.eq_nil_of_length_eq_zero hSpillZero) hPos (by simp [s0, init]; omega) (by simp [s0, init, budgetOk]))
    refine Exists.intro _ (And.intro hr1 (And.intro ?_ (And.intro rfl (And.intro rfl
      (And.intro ?_ (byte_stream_linearizable hr1))))))
    . simp [s0, init, List.length_append, List.length_take]; omega
    . simp [s0, init, subBudget]
  . by_cases hSpillEnough : count <= origSpill.length
    . have hr1 := Reachable.step Reachable.refl (Step.relaySpill s0 count rfl hPos
        (by simp [s0, init]; omega) (by simp [s0, init, budgetOk]))
      refine Exists.intro _ (And.intro hr1 (And.intro ?_ (And.intro rfl (And.intro rfl
        (And.intro ?_ (byte_stream_linearizable hr1))))))
      . simp [s0, init, List.length_append, List.length_take]; omega
      . simp [s0, init, subBudget]
    . let k1 := origSpill.length
      let k2 := count - k1
      have hr2 := Reachable.step (Reachable.step Reachable.refl (Step.relaySpill s0 k1 rfl (by omega)
        (by simp [s0, init, k1]) (by simp [s0, init, budgetOk, k1]; omega))) (Step.relayStash _ k2 rfl
        (by simp [s0, init, k1]) (by omega) (by simp [s0, init, k2, k1]; omega)
        (by simp [s0, init, subBudget, budgetOk, k2, k1]))
      refine Exists.intro _ (And.intro hr2 (And.intro ?_ (And.intro rfl (And.intro rfl
        (And.intro ?_ (byte_stream_linearizable hr2))))))
      . simp [s0, init, List.length_append, List.length_take, k1, k2]; omega
      . simp [s0, init, subBudget, k1, k2]

theorem splice_step_preserves_linearizability {origDst origSpill origStash origKern : List Nat}
    {armed : Bool} {target : Option Nat} {s s' : State}
    (h : Reachable origDst origSpill origStash origKern armed target s)
    (hStep : Step s s') :
    totalStream s' = origDst ++ origSpill ++ origStash ++ origKern :=
  (step_inv (reachable_inv h) hStep).1

theorem cancel_then_late_cqe_blocks_enter_splice {s : State} (k : Nat)
    (hNoSplice : s.spliceActive = false) (hArmed : s.recvArmed = true)
    (hPos : 0 < k) (hLe : k ≤ s.kernelBuf.length) :
    let s1 : State := { s with stash := s.stash ++ s.kernelBuf.take k, kernelBuf := s.kernelBuf.drop k }
    Step s s1 ∧ s1.stash ≠ [] := by
  refine ⟨Step.lateCqe s k hNoSplice hArmed hPos hLe, ?_⟩
  intro hNil
  have h := congrArg List.length (List.append_eq_nil_iff.mp hNil).2
  simp only [List.length_take, List.length_nil] at h
  omega

theorem full_splice_matches_source {origDst origSpill origStash origKern : List Nat}
    {armed : Bool} {target : Option Nat} {s : State}
    (h : Reachable origDst origSpill origStash origKern armed target s)
    (hSpill : s.spill = []) (hStash : s.stash = []) (hKern : s.kernelBuf = []) :
    s.dst = origDst ++ origSpill ++ origStash ++ origKern := by
  have hLin := byte_stream_linearizable h
  unfold remStream at hLin
  rw [hSpill, hStash, hKern] at hLin
  simpa using hLin

/-- Multi-step witness: disarm RECV -> `enterSplice` -> `spliceKernel` -> `exitSplice` ->
    `rearmRecv` -> `lateCqe`, preserving exact byte-stream linearizability across the full
    splice and re-arm cycle. -/
theorem splice_rearm_cycle_reachable :
    ∃ s : State,
      Reachable [] [] [] [1, 2, 3, 4] true Option.none s ∧
      s.recvArmed = true ∧ s.spliceActive = false ∧
      s.dst = [1, 2] ∧ s.stash = [3] ∧ s.kernelBuf = [4] := by
  exact Exists.intro _ (And.intro (Reachable.step (Reachable.step (Reachable.step (Reachable.step
    (Reachable.step (Reachable.step (Reachable.step Reachable.refl (Step.requestCancel _ rfl rfl rfl rfl))
      (Step.cancelComplete _ rfl rfl rfl)) (Step.enterSplice _ rfl rfl rfl rfl))
      (Step.spliceKernel _ 2 rfl (by omega) (by decide) trivial)) (Step.exitSplice _ rfl))
      (Step.rearmRecv _ rfl rfl)) (Step.lateCqe _ 1 rfl rfl (by omega) (by decide)))
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))

/-- Constructive counterexample: round-0 `splice(2)` bypassing `rt_acr_upb_splice_pre`
    reads `kernelBuf` directly while `stash` still holds earlier bytes, reordering the stream. -/
def brokenDirectSplice (s : State) (k : Nat) : State :=
  { s with
    dst       := s.dst ++ s.kernelBuf.take k
    kernelBuf := s.kernelBuf.drop k }

theorem broken_round0_splice_reorders_stream :
    let s0 := init [] [] [1, 2] [3, 4] true Option.none
    let sBroken := brokenDirectSplice s0 2
    totalStream s0 = [1, 2, 3, 4] ∧
    sBroken.dst = [3, 4] ∧
    sBroken.dst ++ sBroken.stash = [3, 4, 1, 2] ∧
    sBroken.dst ++ sBroken.stash ≠ [1, 2, 3, 4] := by
  refine ⟨rfl, rfl, rfl, by decide⟩

end SpliceHandoff

/-! ============================================================================
    STAGE 4: Async SEND Ordering, Cancel Safety, Disposal & Inline Poll
    (`SendAndDispose`)
    ============================================================================ -/

namespace SendAndDispose

/-! ### 4.1 `slot +40` In-Flight SEND Gate & Single-Owner Sequential TCP Write Ordering

    Model assumption: ACR owned-handle sequential-writer invariant (a single owning actor
    calls `tcp-write` on `fd` sequentially (at most one active write call in `rt_acr_upb_send_loop`
    at a time; no concurrent writer racing `load-acq +40` with `sendto`). Both partial
    (`0 < k < rem.length`) and full `IORING_OP_SEND` completions are modeled. -/

def activeBytes : Option (List Nat) → List Nat
  | Option.none => []
  | some xs => xs

structure SendState where
  wire     : List Nat
  inFlight : Nat               -- slot +40 in-flight SEND counter
  active   : Option (List Nat) -- remaining bytes of the active write in `rt_acr_upb_send_loop`
  pending  : List (List Nat)   -- subsequent sequential write calls from the owning actor

def sendInit (msgs : List (List Nat)) : SendState :=
  { wire := [], inFlight := 0, active := Option.none, pending := msgs }

def sendStream (s : SendState) : List Nat :=
  s.wire ++ activeBytes s.active ++ s.pending.flatten

def SendInv (orig : List (List Nat)) (s : SendState) : Prop :=
  sendStream s = orig.flatten ∧
  (match s.active with
   | Option.none => s.inFlight = 0
   | some rem => s.inFlight = 1 ∧ rem ≠ [])

inductive SendStep : SendState → SendState → Prop where
  /-- Opportunistic `MSG_DONTWAIT sendto` fast path (`rt_acr_upb_write`):
      allowed ONLY when `slot +40 == 0` (`inFlight = 0`) and no active send loop is running.
      If `sendto` is partial (`msg.drop k != []`), tailcalls `rt_acr_upb_write_ops`,
      incrementing `slot +40` (`inFlight + 1`) and entering `send_loop` with the suffix. -/
  | opportunisticSendto (s : SendState) (msg : List Nat) (rest : List (List Nat)) (k : Nat)
      (hGate : s.inFlight = 0)
      (hIdle : s.active = Option.none)
      (hPend : s.pending = msg :: rest)
      (hPos : 0 < k)
      (hLe : k ≤ msg.length) :
      SendStep s {
        wire     := s.wire ++ msg.take k
        inFlight := if msg.drop k = [] then s.inFlight else s.inFlight + 1
        active   := if msg.drop k = [] then Option.none else some (msg.drop k)
        pending  := rest }
  /-- Start an async `IORING_OP_SEND` loop (`rt_acr_upb_write_ops` from offset 0):
      increments `slot +40` (`xadd +40 +1`) and parks the chunk in `rt_acr_upb_send_loop`. -/
  | startAsyncSend (s : SendState) (msg : List Nat) (rest : List (List Nat))
      (hIdle : s.active = Option.none)
      (hPend : s.pending = msg :: rest)
      (hNonEmpty : msg ≠ []) :
      SendStep s {
        wire     := s.wire
        inFlight := s.inFlight + 1
        active   := some msg
        pending  := rest }
  /-- Short/partial `IORING_OP_SEND` CQE (`0 < k < rem.length`) in `rt_acr_upb_send_loop`:
      re-parks the remaining suffix `rem.drop k` while keeping `slot +40` incremented. -/
  | completeSendPartial (s : SendState) (rem : List Nat) (k : Nat)
      (hAct : s.active = some rem)
      (hPos : 0 < k)
      (hLt : k < rem.length) :
      SendStep s {
        wire     := s.wire ++ rem.take k
        inFlight := s.inFlight
        active   := some (rem.drop k)
        pending  := s.pending }
  /-- Final `IORING_OP_SEND` CQE completing the remaining suffix in `rt_acr_upb_send_loop`:
      exits the loop and decrements `slot +40` (`xadd +40 -1`). -/
  | completeSendFull (s : SendState) (rem : List Nat)
      (hAct : s.active = some rem)
      (hNonEmpty : rem ≠ []) :
      SendStep s {
        wire     := s.wire ++ rem
        inFlight := s.inFlight - 1
        active   := Option.none
        pending  := s.pending }

inductive SendReachable (orig : List (List Nat)) : SendState → Prop where
  | refl : SendReachable orig (sendInit orig)
  | step {s s' : SendState} : SendReachable orig s → SendStep s s' → SendReachable orig s'

theorem send_init_inv (orig : List (List Nat)) : SendInv orig (sendInit orig) := by
  refine ⟨?_, rfl⟩
  simp [sendInit, sendStream, activeBytes]

private theorem activeBytes_mk (xs : List Nat) : activeBytes (if xs = [] then Option.none else some xs) = xs := by
  by_cases h : xs = [] <;> simp [h, activeBytes]

theorem send_step_inv {orig : List (List Nat)} {s s' : SendState}
    (hInv : SendInv orig s) (hStep : SendStep s s') : SendInv orig s' := by
  rcases hInv with ⟨hStream, hCnt⟩
  cases hStep with
  | opportunisticSendto msg rest k hGate hIdle hPend hPos hLe =>
    refine And.intro ?_ (by by_cases hDrop : msg.drop k = [] <;> simp [hDrop, hGate])
    rw [<- hStream]
    simp only [sendStream, activeBytes_mk]
    simp only [hIdle, hPend, activeBytes, List.flatten_cons, List.append_nil, List.append_assoc, take_drop_app]
  | startAsyncSend msg rest hIdle hPend hNonEmpty =>
    rw [hIdle] at hCnt
    refine And.intro ?_ (And.intro (by dsimp only; omega) hNonEmpty)
    rw [<- hStream]
    simp only [sendStream, hIdle, hPend, activeBytes, List.flatten_cons, List.append_nil, List.append_assoc]
  | completeSendPartial rem k hAct hPos hLt =>
    rw [hAct] at hCnt
    refine And.intro ?_ (And.intro hCnt.1 fun h => by rw [List.drop_eq_nil_iff] at h; omega)
    rw [<- hStream]
    simp only [sendStream, hAct, activeBytes, List.append_assoc, take_drop_app]
  | completeSendFull rem hAct _ =>
    rw [hAct] at hCnt
    refine And.intro ?_ (by dsimp only; omega)
    rw [<- hStream]
    simp only [sendStream, hAct, activeBytes, List.append_assoc, List.nil_append]

theorem send_reachable_inv {orig : List (List Nat)} {s : SendState}
    (h : SendReachable orig s) : SendInv orig s := by
  induction h with
  | refl => exact send_init_inv orig
  | step _ hStep ih => exact send_step_inv ih hStep

theorem fifo_write_stream_preserved {orig : List (List Nat)} {s : SendState}
    (h : SendReachable orig s) :
    s.wire ++ activeBytes s.active ++ s.pending.flatten = orig.flatten :=
  (send_reachable_inv h).1

/-- Across every reachable state with an active async SEND (including across multi-chunk
    partial completions), `slot +40 > 0` holds, preventing any opportunistic `sendto`
    until all prior async chunks have drained. -/
theorem inflight_pos_across_send_loop {orig : List (List Nat)} {s : SendState} {rem : List Nat}
    (h : SendReachable orig s) (hAct : s.active = some rem) :
    0 < s.inFlight ∧
    (∀ s', SendStep s s' → s'.pending = s.pending) := by
  have hCnt := (send_reachable_inv h).2
  rw [hAct] at hCnt
  refine And.intro (by omega) fun s' hStep => ?_
  cases hStep with
  | opportunisticSendto _ _ _ _ hIdle _ _ _ | startAsyncSend _ _ hIdle _ _ => rw [hAct] at hIdle; contradiction
  | completeSendPartial _ _ _ _ _ | completeSendFull _ _ _ => rfl

/-- Non-vacuity witness: an async SEND with two partial completions keeps `slot +40 = 1`
    throughout the loop, decrements to `0` on final completion, and only then permits
    an opportunistic `sendto` of the next message in strict FIFO order. -/
theorem send_partial_loop_reachable :
    ∃ s1 s2 s3 s4 : SendState,
      let orig : List (List Nat) := [[1, 2, 3], [4]]
      SendStep (sendInit orig) s1 ∧
      SendStep s1 s2 ∧
      SendStep s2 s3 ∧
      SendStep s3 s4 ∧
      s1.inFlight = 1 ∧ s2.inFlight = 1 ∧ s3.inFlight = 0 ∧
      s4.wire = [1, 2, 3, 4] := by
  let orig : List (List Nat) := [[1, 2, 3], [4]]
  let s0 := sendInit orig
  let s1 : SendState := { wire := [], inFlight := 1, active := some [1, 2, 3], pending := [[4]] }
  let s2 : SendState := { wire := [1], inFlight := 1, active := some [2, 3], pending := [[4]] }
  let s3 : SendState := { wire := [1, 2, 3], inFlight := 0, active := Option.none, pending := [[4]] }
  let s4 : SendState := { wire := [1, 2, 3, 4], inFlight := 0, active := Option.none, pending := [] }
  refine ⟨s1, s2, s3, s4, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact SendStep.startAsyncSend s0 [1, 2, 3] [[4]] rfl rfl (by decide)
  · exact SendStep.completeSendPartial s1 [1, 2, 3] 1 rfl (by omega) (by decide)
  · exact SendStep.completeSendFull s2 [2, 3] rfl (by decide)
  · exact SendStep.opportunisticSendto s3 [4] [] 1 rfl rfl rfl (by omega) (by decide)

/-- Design-invariant counterexample (not a historical round-0 bug; round 0 had no `sendto`
    fast path): a broken step that omits the `slot +40 == 0` guard allows `sendto` of `[3]`
    to overtake an in-flight partial `IORING_OP_SEND` of `[1, 2]`, producing out-of-order
    wire bytes `[1, 3, 2] != [1, 2, 3]`. -/
inductive BrokenSendStep : SendState → SendState → Prop where
  | normal {s s' : SendState} : SendStep s s' → BrokenSendStep s s'
  | brokenUngatedSendto (s : SendState) (msg : List Nat) (rest : List (List Nat))
      (hInFlight : 0 < s.inFlight)
      (hPend : s.pending = msg :: rest) :
      BrokenSendStep s { s with wire := s.wire ++ msg, pending := rest }

theorem design_counterexample_ungated_sendto_reorders :
    let orig : List (List Nat) := [[1, 2], [3]]
    let s0 := sendInit orig
    let s1 : SendState := { wire := [], inFlight := 1, active := some [1, 2], pending := [[3]] }
    let s2 : SendState := { wire := [1], inFlight := 1, active := some [2], pending := [[3]] }
    let s3 : SendState := { wire := [1, 3], inFlight := 1, active := some [2], pending := [] }
    let s4 : SendState := { wire := [1, 3, 2], inFlight := 0, active := Option.none, pending := [] }
    BrokenSendStep s0 s1 ∧
    BrokenSendStep s1 s2 ∧
    BrokenSendStep s2 s3 ∧
    BrokenSendStep s3 s4 ∧
    s4.wire = [1, 3, 2] ∧
    s4.wire ≠ orig.flatten := by
  refine ⟨?_, ?_, ?_, ?_, rfl, by decide⟩
  · exact BrokenSendStep.normal (SendStep.startAsyncSend (sendInit [[1, 2], [3]]) [1, 2] [[3]] rfl rfl (by decide))
  · exact BrokenSendStep.normal (SendStep.completeSendPartial
      { wire := [], inFlight := 1, active := some [1, 2], pending := [[3]] } [1, 2] 1 rfl (by omega) (by decide))
  · exact BrokenSendStep.brokenUngatedSendto
      { wire := [1], inFlight := 1, active := some [2], pending := [[3]] } [3] [] (by decide) rfl
  · exact BrokenSendStep.normal (SendStep.completeSendFull
      { wire := [1, 3], inFlight := 1, active := some [2], pending := [] } [2] rfl (by decide))

/-! ### 4.2 Readiness Waiter Cancellation on a Pinned FD (`rt_acr_reactor_cancel_where`) -/

structure CancelState where
  pinned           : Bool
  stash            : List Nat
  readinessWaiters : Nat
  forgotten        : Bool

def cancelReadinessWaiter (s : CancelState) (isActorKill : Bool) (sharedWaiters : Nat) : CancelState :=
  if isActorKill && (sharedWaiters == 0) && !s.pinned then
    { s with stash := [], forgotten := true }
  else
    { s with readinessWaiters := s.readinessWaiters - 1 }

theorem cancel_where_pinned_preserves_stash (s : CancelState)
    (isActorKill : Bool) (sharedWaiters : Nat) (hPin : s.pinned = true) :
    let s' := cancelReadinessWaiter s isActorKill sharedWaiters
    s'.stash = s.stash ∧ s'.forgotten = s.forgotten := by
  simp [cancelReadinessWaiter, hPin]

/-! ### 4.3 Ring Disposal State Machine (`rt_acr_uring_dispose`)

    Model assumption: `close(ring_fd)` detaches kernel references to the provided-buffer
    ring synchronously in this abstract model (`kernelDetached := true`). -/

structure DisposeState where
  ringFdOpen     : Bool
  sqCqMapped     : Bool
  pbufMapped     : Bool
  pbufStateMap   : Bool
  unregAttempted : Bool
  unregDone      : Bool
  kernelDetached : Bool
  ringHdrMapped  : Bool

def disposeInit : DisposeState :=
  { ringFdOpen     := true
    sqCqMapped     := true
    pbufMapped     := true
    pbufStateMap   := true
    unregAttempted := false
    unregDone      := false
    kernelDetached := false
    ringHdrMapped  := true }

def DisposeInv (s : DisposeState) : Prop :=
  (s.ringFdOpen = true → s.pbufMapped = true ∧ s.pbufStateMap = true ∧ s.ringHdrMapped = true) ∧
  (s.pbufMapped = false → s.ringFdOpen = false ∧ s.kernelDetached = true) ∧
  (s.pbufStateMap = false → s.ringFdOpen = false ∧ s.kernelDetached = true)

inductive DisposeStep : DisposeState → DisposeState → Prop where
  /-- `IORING_UNREGISTER_PBUF_RING` (op 23): `rc = 0` marks `unregDone = true`;
      non-zero `rc` (e.g. `-17` `-EEXIST` from a foreign retirer) leaves `unregDone = false`
      and relies on `close(ring_fd)` to release the ring. -/
  | unregPbufRing (s : DisposeState) (rc : Int)
      (hOpen : s.ringFdOpen = true)
      (hUnatt : s.unregAttempted = false) :
      DisposeStep s { s with
        unregAttempted := true
        unregDone      := (rc == 0) }
  | munmapSqCq (s : DisposeState)
      (hSq : s.sqCqMapped = true) :
      DisposeStep s { s with sqCqMapped := false }
  /-- `close(ring_fd)`: closes ring fd and (under the abstract model assumption) detaches
      kernel references to the buffer pool. -/
  | closeRingFd (s : DisposeState)
      (hOpen : s.ringFdOpen = true)
      (hSq : s.sqCqMapped = false) :
      DisposeStep s { s with ringFdOpen := false, kernelDetached := true }
  /-- `munmap(base)`: strictly after `close(ring_fd)`. -/
  | munmapPbufBase (s : DisposeState)
      (hClosed : s.ringFdOpen = false)
      (hDet : s.kernelDetached = true)
      (hMapped : s.pbufMapped = true) :
      DisposeStep s { s with pbufMapped := false }
  /-- `munmap(st)`: strictly after `close(ring_fd)` and `munmap(base)`. -/
  | munmapPbufState (s : DisposeState)
      (hClosed : s.ringFdOpen = false)
      (hDet : s.kernelDetached = true)
      (hBase : s.pbufMapped = false)
      (hMapped : s.pbufStateMap = true) :
      DisposeStep s { s with pbufStateMap := false }
  | munmapRingHeader (s : DisposeState)
      (hClosed : s.ringFdOpen = false)
      (hBase : s.pbufMapped = false)
      (hSt : s.pbufStateMap = false)
      (hHdr : s.ringHdrMapped = true) :
      DisposeStep s { s with ringHdrMapped := false }

inductive DisposeReachable : DisposeState → Prop where
  | refl : DisposeReachable disposeInit
  | step {s s' : DisposeState} : DisposeReachable s → DisposeStep s s' → DisposeReachable s'

theorem dispose_step_inv {s s' : DisposeState} (hInv : DisposeInv s) (hStep : DisposeStep s s') :
    DisposeInv s' := by
  rcases hInv with ⟨hOpenInv, hBaseInv, hStInv⟩
  cases hStep with
  | unregPbufRing _ _ _ | munmapSqCq _ => exact And.intro hOpenInv (And.intro hBaseInv hStInv)
  | closeRingFd _ _ => exact And.intro (ff rfl) (And.intro (fun _ => And.intro rfl rfl) fun _ => And.intro rfl rfl)
  | munmapPbufBase hClosed hDet _ => exact And.intro (ff hClosed) (And.intro (fun _ => And.intro hClosed hDet) hStInv)
  | munmapPbufState hClosed hDet _ _ =>
    exact And.intro (ff hClosed) (And.intro hBaseInv fun _ => And.intro hClosed hDet)
  | munmapRingHeader hClosed _ _ _ => exact And.intro (ff hClosed) (And.intro hBaseInv hStInv)

theorem dispose_reachable_inv {s : DisposeState} (h : DisposeReachable s) : DisposeInv s := by
  induction h with
  | refl =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by simp [disposeInit] at h,
            fun h => by simp [disposeInit] at h⟩
  | step _ hStep ih => exact dispose_step_inv ih hStep

/-- In every reachable disposal state, neither `base` nor `st` can be unmapped while
    `ring_fd` is still open; both require `close(ring_fd)` first. -/
theorem dispose_munmap_requires_closed_fd {s : DisposeState} (h : DisposeReachable s) :
    (s.pbufMapped = false ∨ s.pbufStateMap = false) →
    s.ringFdOpen = false ∧ s.kernelDetached = true := by
  exact fun hUn => hUn.elim (dispose_reachable_inv h).2.1 (dispose_reachable_inv h).2.2

/-- Both the `rc = 0` unreg path (`unregDone = true`) and the foreign-retirer `-EEXIST`
    (`rc = -17`, `unregDone = false`) path cleanly close `ring_fd` and unmap all regions. -/
theorem dispose_both_unreg_outcomes_reachable :
    (∃ s : DisposeState, DisposeReachable s ∧
      s.unregDone = true ∧ s.ringFdOpen = false ∧ s.kernelDetached = true ∧
      s.pbufMapped = false ∧ s.pbufStateMap = false ∧ s.ringHdrMapped = false) ∧
    (∃ s : DisposeState, DisposeReachable s ∧
      s.unregDone = false ∧ s.ringFdOpen = false ∧ s.kernelDetached = true ∧
      s.pbufMapped = false ∧ s.pbufStateMap = false ∧ s.ringHdrMapped = false) := by
  have mkTrace (rc : Int) :=
    DisposeReachable.step (DisposeReachable.step (DisposeReachable.step (DisposeReachable.step
      (DisposeReachable.step (DisposeReachable.step DisposeReachable.refl
        (DisposeStep.unregPbufRing _ rc rfl rfl)) (DisposeStep.munmapSqCq _ rfl)) (DisposeStep.closeRingFd _ rfl rfl))
      (DisposeStep.munmapPbufBase _ rfl rfl rfl)) (DisposeStep.munmapPbufState _ rfl rfl rfl rfl))
      (DisposeStep.munmapRingHeader _ rfl rfl rfl rfl)
  refine ⟨⟨_, mkTrace 0, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨_, mkTrace (-17), rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### 4.4 Inline Poll Pass-0 Inline Harvest (`rt_acr_uring_inline_poll`)

    Faithful model of `rt_acr_uring_inline_poll` (`src/xa_acr_reactor.aln`):
    models the exact pass-0 guards (`own`, `pass == 0`, `r+216 == 0`, `r+160 >= 0`,
    `enable_locked != 0`), pre-harvest and post-harvest `r+176 == 2` bridge nudge checks,
    and both `allSubmitted` and `sqFull` outcomes of the second `rt_acr_uring_submit_locked`. -/

inductive SubmitResult where
  | allSubmitted
  | sqFull (remaining : Nat)
  deriving DecidableEq, Repr

structure PollState where
  own          : Bool          -- own != 0 (shard owner)
  pass         : Nat           -- pass == 0
  retireFlag   : Nat           -- r+216 == 0
  ringFd       : Int           -- r+160 >= 0
  enabled      : Bool          -- rt_acr_uring_enable_locked != 0
  mayWait      : Nat           -- timeout ns (0 forbids blocking in rt_acr_uring_wait)
  bridgeBefore : Nat           -- r+176 before first submit
  queuedBefore : Nat           -- r+392 before first submit
  firstSubOk   : Bool          -- first rt_acr_uring_submit_locked != 0
  cqReadyAfter : Bool          -- rt_acr_uring_cq_ready != 0 after first submit
  bridgeAfter  : Nat           -- r+176 re-read after inline harvest
  queuedAfter  : Nat           -- r+392 re-read after inline harvest
  secondSub    : SubmitResult  -- outcome of second rt_acr_uring_submit_locked

structure PollOut where
  mayWait         : Nat
  queuedRemaining : Nat
  secondSubmitted : Bool
  harvestedInline : Bool
  deriving DecidableEq, Repr

def inlinePollPass0 (s : PollState) : PollOut :=
  if s.own && (s.pass == 0) && (s.retireFlag == 0) && decide (s.ringFd ≥ 0) && s.enabled then
    let mayWait1 := if s.bridgeBefore == 2 then 0 else s.mayWait
    let didFirst := (s.queuedBefore != 0) || (s.bridgeBefore != 1)
    if didFirst && s.firstSubOk && s.cqReadyAfter then
      let mayWait2 := if s.bridgeAfter == 2 then 0 else mayWait1
      if s.queuedAfter != 0 then
        match s.secondSub with
        | .allSubmitted =>
          { mayWait := mayWait2, queuedRemaining := 0, secondSubmitted := true, harvestedInline := true }
        | .sqFull rem =>
          { mayWait := mayWait2, queuedRemaining := rem, secondSubmitted := false, harvestedInline := true }
      else
        { mayWait := mayWait2, queuedRemaining := 0, secondSubmitted := false, harvestedInline := true }
    else
      { mayWait := mayWait1
        queuedRemaining := if didFirst && s.firstSubOk then 0 else s.queuedBefore
        secondSubmitted := false
        harvestedInline := false }
  else
    { mayWait := s.mayWait
      queuedRemaining := s.queuedBefore
      secondSubmitted := false
      harvestedInline := false }

/-- Whenever the pass-0 owner guards hold and inline harvest consumes a bridge nudge
    (`bridgeAfter = 2`), `may_wait` is cleared to `0` regardless of `secondSub`. -/
theorem inline_poll_bridge_nudge_clears_may_wait (s : PollState)
    (hOwn : s.own = true) (hPass : s.pass = 0) (hRet : s.retireFlag = 0)
    (hFd : s.ringFd ≥ 0) (hEn : s.enabled = true)
    (hFirst : ((s.queuedBefore != 0) || (s.bridgeBefore != 1)) = true)
    (hSub1 : s.firstSubOk = true) (hCq : s.cqReadyAfter = true)
    (hBridge : s.bridgeAfter = 2) :
    (inlinePollPass0 s).mayWait = 0 := by
  unfold inlinePollPass0
  simp only [hOwn, hPass, hRet, hFd, hEn, hFirst, hSub1, hCq, hBridge,
             beq_self_eq_true, decide_true, Bool.and_true, ↓reduceIte]
  by_cases hq : (s.queuedAfter != 0) = true
  · simp only [hq, ↓reduceIte]
    cases s.secondSub <;> rfl
  · simp [hq]

/-- Conditional liveness: when the pass-0 owner guards hold, inline harvest queues rearms
    (`queuedAfter != 0`), and the second `submit_locked` has SQ room (`allSubmitted`),
    no rearms remain pending before `rt_acr_uring_wait` (and any bridge nudge clears `may_wait`). -/
theorem inline_poll_rearms_submitted_when_sq_has_room (s : PollState)
    (hOwn : s.own = true) (hPass : s.pass = 0) (hRet : s.retireFlag = 0)
    (hFd : s.ringFd ≥ 0) (hEn : s.enabled = true)
    (hFirst : ((s.queuedBefore != 0) || (s.bridgeBefore != 1)) = true)
    (hSub1 : s.firstSubOk = true) (hCq : s.cqReadyAfter = true)
    (hQueued : s.queuedAfter ≠ 0)
    (hSqRoom : s.secondSub = .allSubmitted) :
    let out := inlinePollPass0 s
    out.queuedRemaining = 0 ∧ out.secondSubmitted = true ∧ out.harvestedInline = true := by
  have hq : (s.queuedAfter != 0) = true := by simp [hQueued]
  unfold inlinePollPass0
  simp [hOwn, hPass, hRet, hFd, hEn, hFirst, hSub1, hCq, hq, hSqRoom]

/-- SQ-full boundary case: because `rt_acr_uring_inline_poll` ignores the return value of
    the second `submit_locked`, an SQ-full second submit (`sqFull rem` with `rem > 0`) leaves
    `rem` rearms pending while preserving `mayWait > 0` when no bridge nudge occurred. -/
theorem inline_poll_sq_full_leaves_rearms_pending (s : PollState) (rem : Nat)
    (hOwn : s.own = true) (hPass : s.pass = 0) (hRet : s.retireFlag = 0)
    (hFd : s.ringFd ≥ 0) (hEn : s.enabled = true)
    (hFirst : ((s.queuedBefore != 0) || (s.bridgeBefore != 1)) = true)
    (hSub1 : s.firstSubOk = true) (hCq : s.cqReadyAfter = true)
    (hQueued : s.queuedAfter ≠ 0)
    (hSqFull : s.secondSub = .sqFull rem)
    (hNoNudge1 : s.bridgeBefore ≠ 2) (hNoNudge2 : s.bridgeAfter ≠ 2) :
    let out := inlinePollPass0 s
    out.queuedRemaining = rem ∧ out.secondSubmitted = false ∧ out.mayWait = s.mayWait := by
  have hq : (s.queuedAfter != 0) = true := by simp [hQueued]
  have hb1 : (s.bridgeBefore == 2) = false := by simp [hNoNudge1]
  have hb2 : (s.bridgeAfter == 2) = false := by simp [hNoNudge2]
  unfold inlinePollPass0
  simp [hOwn, hPass, hRet, hFd, hEn, hFirst, hSub1, hCq, hq, hSqFull, hb1, hb2]

/-- A non-owner peer (`own = false`) skips pass-0 submission and inline harvest. -/
theorem inline_poll_non_owner_skips_submit (s : PollState) (hPeer : s.own = false) :
    let out := inlinePollPass0 s
    out.harvestedInline = false ∧ out.secondSubmitted = false ∧ out.mayWait = s.mayWait := by
  unfold inlinePollPass0
  simp [hPeer]

end SendAndDispose

/-! ============================================================================
    Axiom Audit: Every Public Theorem Checked (Standard Lean 4 Axioms Only)
    ============================================================================ -/

#print axioms upd_same
#print axioms upd_other
#print axioms PbufRing.partition_count
#print axioms PbufRing.partition_disjoint_ks
#print axioms PbufRing.partition_disjoint_kd
#print axioms PbufRing.partition_disjoint_sd
#print axioms PbufRing.partition_complete
#print axioms PbufRing.init_inv
#print axioms PbufRing.step_inv
#print axioms PbufRing.reachable_inv
#print axioms PbufRing.conservation_all_N
#print axioms PbufRing.ring_capacity_bound
#print axioms PbufRing.ring_no_overwrite_on_return
#print axioms PbufRing.partial_read_retains_buf
#print axioms PbufRing.return_blocks_immediate_double_return
#print axioms PbufRing.clean_teardown_zero_unreturned
#print axioms PbufRing.dispose_reclaims_all_N_including_oom
#print axioms PbufRing.retire_with_oom_unrecycled_reachable
#print axioms RetireSpill.init_inv
#print axioms RetireSpill.step_inv
#print axioms RetireSpill.reachable_inv
#print axioms RetireSpill.fifo_stream_preserved_no_oom
#print axioms RetireSpill.retired_ring_no_stranded_stash
#print axioms RetireSpill.tcp_read_drains_spill_before_stash
#print axioms RetireSpill.oom_blocks_silent_skip_to_stash
#print axioms RetireSpill.oom_next_read_returns_error
#print axioms RetireSpill.oom_sticky_across_steps
#print axioms RetireSpill.retire_ok_preserves_exact_stream
#print axioms RetireSpill.fallback_recheck_safe
#print axioms RetireSpill.complete_drain_equals_orig
#print axioms RetireSpill.broken_unspilled_retire_truncates
#print axioms SpliceHandoff.init_inv
#print axioms SpliceHandoff.step_inv
#print axioms SpliceHandoff.reachable_inv
#print axioms SpliceHandoff.byte_stream_linearizable
#print axioms SpliceHandoff.splice_precondition_disarmed_and_empty
#print axioms SpliceHandoff.splice_active_preserves_disarmed_and_empty
#print axioms SpliceHandoff.buffered_count_relays_without_disarm
#print axioms SpliceHandoff.splice_step_preserves_linearizability
#print axioms SpliceHandoff.cancel_then_late_cqe_blocks_enter_splice
#print axioms SpliceHandoff.full_splice_matches_source
#print axioms SpliceHandoff.splice_rearm_cycle_reachable
#print axioms SpliceHandoff.broken_round0_splice_reorders_stream
#print axioms SendAndDispose.send_init_inv
#print axioms SendAndDispose.send_step_inv
#print axioms SendAndDispose.send_reachable_inv
#print axioms SendAndDispose.fifo_write_stream_preserved
#print axioms SendAndDispose.inflight_pos_across_send_loop
#print axioms SendAndDispose.send_partial_loop_reachable
#print axioms SendAndDispose.design_counterexample_ungated_sendto_reorders
#print axioms SendAndDispose.cancel_where_pinned_preserves_stash
#print axioms SendAndDispose.dispose_step_inv
#print axioms SendAndDispose.dispose_reachable_inv
#print axioms SendAndDispose.dispose_munmap_requires_closed_fd
#print axioms SendAndDispose.dispose_both_unreg_outcomes_reachable
#print axioms SendAndDispose.inline_poll_bridge_nudge_clears_may_wait
#print axioms SendAndDispose.inline_poll_rearms_submitted_when_sq_has_room
#print axioms SendAndDispose.inline_poll_sq_full_leaves_rearms_pending
#print axioms SendAndDispose.inline_poll_non_owner_skips_submit

end UringPbufSafety
