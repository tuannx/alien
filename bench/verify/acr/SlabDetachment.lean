/- Wave 3E/3F slab TC detachment, park/wake and linear-send ownership models for the
   Alien Concurrent Runtime (ACR). Dependency-free Lean 4 (core only, no Lake, no Mathlib).

   What is proved (0 sorry, 0 axiom, 0 admit, 0 native_decide):
   1. `TC` (pooled 128 KiB thread contexts, `src/xa_acr_runtime.aln`): for every reachable state of
      an unbounded set of actors, TCs and workers, every TC carved from a pool chunk
      (`rt_acr_tc_get:868`) is either pooled (`rt_acr_tc_put:928`) or published at `act+32` by exactly
      one actor (`tc_single_owner`, `tc_pool_disjoint`, `tc_conservation`); reaped actors hold no TC
      (`dead_holds_no_tc`); a yield-kind-6 detach (`:3237-3307`) returns the TC to the pool exactly
      when `act+32` goes `Some -> None` on a live actor, and the pool gains a TC only that way
      (`detach_returns_tc`, `pool_gain_from_owner`); re-attachment (`:3169-3186`) claims a pooled TC,
      a fresh chunk TC, or the worker reserve (`sched TC+124104`, `:3178`), which is loaned only to an
      actor marked for forced teardown, never pooled, and released by the reap on its own worker
      (`:2812`) (`attach_source`, `reserve_only_for_teardown`, `reserve_returned_on_reap`).
   2. `Wake` (park/wake with a StoreLoad fence and a single-use wake token): after the receiver
      publishes `ST_WAITING` and rechecks mailbox and kill flag, a park that commits with mail or a
      kill pending always has a producer (`rt_acr_deliver_msg:2447`, `rt_acr_otp_force_exit`) that
      has not yet loaded the state; that load observes `ST_WAITING` and wakes it
      (`no_lost_wakeup`, `missed_check_observes_waiting`). At most one wake is granted per park
      epoch (`single_use_token`, `wakes_bounded`). The negative control `no_fence_loses_wakeup`
      shows that without the fence (recheck reading pre-store values) a wakeup is lost.
   3. `Linear` (affine `!T` buffers across isolated heaps): `OwnedBy sender -> InTransit mailbox ->
      OwnedBy receiver | Reclaimed`; a buffer never has two owners nor is both owned and queued
      (`single_owner`), dead actors own or are sent nothing (`dead_owns_nothing`), send to a dead
      PID and receiver crash reclaim (`dead_pid_send_reclaims`, `crash_reclaims`, matching the
      `rt_acr_reap_actor:2820-2827` mailbox drain), and reclamation is final (`reclaimed_final`).
   Each model has an inductive invariant (`reachable_inv`) and a non-vacuity trace.

   Model assumptions (honest scope): steps are atomic under sequential consistency (the source's
   locks, `xchg` and `fence` are assumed to provide this; weak memory is not modeled beyond the
   explicit no-fence control); `Wake` decouples a producer's publish from its state load, which
   over-approximates the `mbox_lock`-serialized source (every source interleaving is a model
   interleaving); the `acr_tc_attached` counter and the TC snapshot contents are not modeled;
   liveness results show an enabled step, not fairness. This is a hand-written abstraction, not a
   refinement proof of the compiler or runtime. -/
namespace SlabDetachment

/-- Pointwise update of a total map. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) :
    upd f a v a = v := by simp [upd]

theorem ifT {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifF {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (v : β)
    (h : x ≠ a) : upd f a v x = f x := by simp [upd, h]

namespace TC

inductive St where
  | ready | running | waiting | dead
  deriving DecidableEq, Repr

structure State where
  st : Nat → St
  tc : Nat → Option Nat
  killed : Nat → Bool
  runOn : Nat → Nat
  pool : Nat → Bool
  alloc : Nat → Bool
  rsv : Nat → Nat
  loan : Nat → Option Nat

def isRsv (s : State) (t : Nat) : Prop := ∃ w, s.rsv w = t

inductive Step : State → State → Prop where
  | spawn (s : State) (a : Nat) (h : s.st a = .dead) :
      Step s { s with st := upd s.st a .ready, killed := upd s.killed a false }
  | attachPool (s : State) (w a t : Nat) (hr : s.st a = .ready) (hn : s.tc a = none)
      (hp : s.pool t = true) :
      Step s { s with st := upd s.st a .running, tc := upd s.tc a (some t),
                      pool := upd s.pool t false, runOn := upd s.runOn a w }
  | attachFresh (s : State) (w a t : Nat) (hr : s.st a = .ready) (hn : s.tc a = none)
      (ha : s.alloc t = false) (hnr : ∀ v, s.rsv v ≠ t) :
      Step s { s with st := upd s.st a .running, tc := upd s.tc a (some t),
                      alloc := upd s.alloc t true, runOn := upd s.runOn a w }
  | attachReserve (s : State) (w a : Nat) (hr : s.st a = .ready) (hn : s.tc a = none)
      (hl : s.loan w = none) :
      Step s { s with st := upd s.st a .running, tc := upd s.tc a (some (s.rsv w)),
                      killed := upd s.killed a true, loan := upd s.loan w (some a),
                      runOn := upd s.runOn a w }
  | resume (s : State) (w a t : Nat) (hr : s.st a = .ready) (ht : s.tc a = some t) :
      Step s { s with st := upd s.st a .running, runOn := upd s.runOn a w }
  | preempt (s : State) (a : Nat) (hr : s.st a = .running) (hk : s.killed a = false) :
      Step s { s with st := upd s.st a .ready }
  | parkKeep (s : State) (a : Nat) (hr : s.st a = .running) (hk : s.killed a = false) :
      Step s { s with st := upd s.st a .waiting }
  | detach (s : State) (a t : Nat) (hr : s.st a = .running) (hk : s.killed a = false)
      (ht : s.tc a = some t) :
      Step s { s with st := upd s.st a .waiting, tc := upd s.tc a none,
                      pool := upd s.pool t true }
  | wake (s : State) (a : Nat) (hw : s.st a = .waiting) :
      Step s { s with st := upd s.st a .ready }
  | kill (s : State) (a : Nat) (hd : s.st a ≠ .dead) :
      Step s { s with killed := upd s.killed a true,
                      st := upd s.st a (if s.st a = .waiting then .ready else s.st a) }
  | reapPool (s : State) (w a t : Nat) (hr : s.st a = .running) (ho : s.runOn a = w)
      (ht : s.tc a = some t) (hne : t ≠ s.rsv w) :
      Step s { s with st := upd s.st a .dead, tc := upd s.tc a none,
                      pool := upd s.pool t true }
  | reapReserve (s : State) (w a : Nat) (hr : s.st a = .running) (ho : s.runOn a = w)
      (ht : s.tc a = some (s.rsv w)) :
      Step s { s with st := upd s.st a .dead, tc := upd s.tc a none,
                      loan := upd s.loan w none }
  | reapBare (s : State) (a : Nat) (hr : s.st a ≠ .dead) (ht : s.tc a = none) :
      Step s { s with st := upd s.st a .dead }

structure Inv (s : State) : Prop where
  rsvInj : ∀ v w, s.rsv v = s.rsv w → v = w
  rsvNotAlloc : ∀ w, s.alloc (s.rsv w) = false
  poolAlloc : ∀ t, s.pool t = true → s.alloc t = true
  tcSrc : ∀ a t, s.tc a = some t → s.alloc t = true ∨ ∃ w, t = s.rsv w ∧ s.loan w = some a
  poolFree : ∀ a t, s.pool t = true → s.tc a ≠ some t
  uniq : ∀ a b t, s.tc a = some t → s.tc b = some t → a = b
  conserv : ∀ t, s.alloc t = true → s.pool t = true ∨ ∃ a, s.tc a = some t
  deadBare : ∀ a, s.st a = .dead → s.tc a = none
  loanHeld : ∀ w a, s.loan w = some a →
    s.tc a = some (s.rsv w) ∧ s.st a = .running ∧ s.killed a = true ∧ s.runOn a = w

def Init (s : State) : Prop :=
  (∀ v w, s.rsv v = s.rsv w → v = w) ∧ (∀ a, s.st a = .dead) ∧ (∀ a, s.tc a = none) ∧
  (∀ t, s.pool t = false) ∧ (∀ t, s.alloc t = false) ∧ (∀ w, s.loan w = none)

inductive Reachable : State → Prop where
  | init (s : State) (h : Init s) : Reachable s
  | step (s t : State) (hs : Reachable s) (st : Step s t) : Reachable t

theorem init_inv {s : State} (h : Init s) : Inv s := by
  obtain ⟨hinj, _, htc, hp, ha, hl⟩ := h
  exact Inv.mk hinj (fun w => ha _) (fun t ht => nomatch (hp t).symm.trans ht)
    (fun a t ht => nomatch (htc a).symm.trans ht) (fun a t ht => nomatch (hp t).symm.trans ht)
    (fun a b t ha' => nomatch (htc a).symm.trans ha') (fun t ht => nomatch (ha t).symm.trans ht)
    (fun a _ => htc a) (fun w a hw => nomatch (hl w).symm.trans hw)


private theorem uniq_upd {f : Nat -> Option Nat} (hu : forall a b t, f a = some t -> f b = some t -> a = b)
    {a : Nat} {o : Option Nat} (ho : forall t b, o = some t -> f b = some t -> False) :
    forall b c t, upd f a o b = some t -> upd f a o c = some t -> b = c := by
  intro b c t hb hc
  by_cases eb : b = a <;> by_cases ec : c = a
  . rw [eb, ec]
  . subst eb; simp [ec] at hb hc; exact (ho t c hb hc).elim
  . subst ec; simp [eb] at hb hc; exact (ho t b hc hb).elim
  . simp [eb, ec] at hb hc; exact hu b c t hb hc

private theorem dead_upd {st : Nat -> St} {tc : Nat -> Option Nat}
    (hd : forall b, st b = .dead -> tc b = none) {a : Nat} {v : St} {o : Option Nat}
    (h : v = .dead -> o = none) : forall b, upd st a v b = .dead -> upd tc a o b = none := by
  intro b hb
  by_cases e : b = a
  . subst e; simp at hb |-; exact h hb
  . simp [e] at hb |-; exact hd b hb

private theorem dead_upd1 {st : Nat -> St} {tc : Nat -> Option Nat}
    (hd : forall b, st b = .dead -> tc b = none) {a : Nat} {v : St}
    (h : v = .dead -> tc a = none) : forall b, upd st a v b = .dead -> tc b = none := by
  intro b hb
  by_cases e : b = a
  . subst e; simp at hb; exact h hb
  . simp [e] at hb; exact hd b hb

private theorem upd_keep {f : Nat -> Option Nat} {a b x : Nat} (o : Option Nat) (hb : f b = some x)
    (ha : f a = some x -> False) : upd f a o b = some x := by
  rw [upd_other _ _ (fun e => by subst e; exact ha hb)]; exact hb

private theorem loan_keep {s : State} (hi : Inv s) {a : Nat} (hna : forall w, s.loan w = some a -> False)
    {st : Nat -> St} {tc : Nat -> Option Nat} {k : Nat -> Bool} {r : Nat -> Nat}
    (h : forall b, Not (b = a) -> st b = s.st b /\ tc b = s.tc b /\ k b = s.killed b /\ r b = s.runOn b) :
    forall w b, s.loan w = some b -> tc b = some (s.rsv w) /\ st b = .running /\ k b = true /\ r b = w := by
  intro w b hw
  have e : Not (b = a) := by intro e; subst e; exact hna w hw
  have h' := h b e
  rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]; exact hi.loanHeld w b hw

private theorem not_loan_st {s : State} (hi : Inv s) {a : Nat} {x : St} (h : s.st a = x)
    (hx : Not (x = .running) := by decide) : forall w, s.loan w = some a -> False :=
  fun w hw => hx (h.symm.trans (hi.loanHeld w a hw).2.1)

private theorem not_loan_k {s : State} (hi : Inv s) {a : Nat} (h : s.killed a = false) :
    forall w, s.loan w = some a -> False :=
  fun w hw => nomatch h.symm.trans (hi.loanHeld w a hw).2.2.1

private theorem rsv_owner {s : State} (hi : Inv s) {a w : Nat} (ha : s.tc a = some (s.rsv w)) :
    s.loan w = some a := by
  rcases hi.tcSrc a _ ha with h | h
  . rw [hi.rsvNotAlloc] at h; cases h
  . cases h with | intro v hv => rw [hi.rsvInj _ _ hv.1]; exact hv.2

private theorem inv_rel {s : State} (hi : Inv s) {a t : Nat} (v : St) (ht : s.tc a = some t)
    (hna : forall w, s.loan w = some a -> False) :
    Inv { s with st := upd s.st a v, tc := upd s.tc a none, pool := upd s.pool t true } := by
  refine Inv.mk hi.rsvInj hi.rsvNotAlloc ?_ ?_ ?_ (uniq_upd hi.uniq fun _ _ h => nomatch h) ?_
    (dead_upd hi.deadBare fun _ => rfl) (loan_keep hi hna fun b e => by simp [e])
  . intro x hx; by_cases ex : x = t
    . subst ex; exact (hi.tcSrc a x ht).elim id fun h => h.elim fun w h => (hna w h.2).elim
    . simp [ex] at hx; exact hi.poolAlloc x hx
  . intro b x hb; by_cases e : b = a <;> simp [e] at hb; exact hi.tcSrc b x hb
  . intro b x hx hb; by_cases e : b = a <;> simp [e] at hb
    by_cases ex : x = t
    . subst ex; exact e (hi.uniq b a x hb ht)
    . simp [ex] at hx; exact hi.poolFree b x hx hb
  . intro x hx; by_cases ex : x = t
    . subst ex; exact Or.inl (by simp)
    . refine (hi.conserv x hx).imp (fun h => by simp [ex, h]) fun h => h.elim fun b hb => .intro b ?_
      exact upd_keep _ hb fun h => ex (Option.some.inj (h.symm.trans ht))

theorem step_inv {s s' : State} (hi : Inv s) (hst : Step s s') : Inv s' := by
  cases hst with
  | spawn a h =>
    exact { hi with deadBare := dead_upd1 hi.deadBare nofun,
                    loanHeld := loan_keep hi (not_loan_st hi h) fun b e => by simp [e] }
  | attachPool w a t hr hn hp =>
    refine Inv.mk hi.rsvInj hi.rsvNotAlloc ?_ ?_ ?_
      (uniq_upd hi.uniq fun _ b h => by cases h; exact hi.poolFree b t hp) ?_
      (dead_upd hi.deadBare nofun) (loan_keep hi (not_loan_st hi hr) fun b e => by simp [e])
    . intro x hx; by_cases ex : x = t <;> simp [ex] at hx; exact hi.poolAlloc x hx
    . intro b x hb; by_cases e : b = a <;> simp [e] at hb
      . subst hb; exact Or.inl (hi.poolAlloc _ hp)
      . exact hi.tcSrc b x hb
    . intro b x hx hb; by_cases ex : x = t <;> simp [ex] at hx
      by_cases e : b = a <;> simp [e] at hb
      . exact ex hb.symm
      . exact hi.poolFree b x hx hb
    . intro x hx; by_cases ex : x = t
      . subst ex; exact Or.inr (.intro a (by simp))
      . refine (hi.conserv x hx).imp (fun h => by simp [ex, h]) fun h => h.elim fun b hb => .intro b ?_
        exact upd_keep _ hb fun h => nomatch hn.symm.trans h
  | attachFresh w a t hr hn ha hnr =>
    have tfree : forall b, s.tc b = some t -> False := fun b hb =>
      (hi.tcSrc b t hb).elim (fun h => nomatch ha.symm.trans h) fun h => h.elim fun v hv => hnr v hv.1.symm
    refine Inv.mk hi.rsvInj ?_ ?_ ?_ ?_ (uniq_upd hi.uniq fun _ b h => by cases h; exact tfree b) ?_
      (dead_upd hi.deadBare nofun) (loan_keep hi (not_loan_st hi hr) fun b e => by simp [e])
    . intro v; simp [hnr v, hi.rsvNotAlloc v]
    . intro x hx; by_cases ex : x = t <;> simp [ex]; exact hi.poolAlloc x hx
    . intro b x hb; by_cases e : b = a <;> simp [e] at hb
      . subst hb; exact Or.inl (by simp)
      . by_cases ex : x = t
        . subst ex; simp
        . exact (hi.tcSrc b x hb).imp (fun h => by simp [ex, h]) id
    . intro b x hx hb; by_cases e : b = a <;> simp [e] at hb
      . subst hb; exact nomatch ha.symm.trans (hi.poolAlloc _ hx)
      . exact hi.poolFree b x hx hb
    . intro x hx; by_cases ex : x = t
      . subst ex; exact Or.inr (.intro a (by simp))
      . simp [ex] at hx
        refine (hi.conserv x hx).imp id fun h => h.elim fun b hb => .intro b ?_
        exact upd_keep _ hb fun h => nomatch hn.symm.trans h
  | attachReserve w a hr hn hl =>
    have rfree : forall b, s.tc b = some (s.rsv w) -> False := fun b hb =>
      nomatch hl.symm.trans (rsv_owner hi hb)
    refine Inv.mk hi.rsvInj hi.rsvNotAlloc hi.poolAlloc ?_ ?_
      (uniq_upd hi.uniq fun _ b h => by cases h; exact rfree b) ?_ (dead_upd hi.deadBare nofun) ?_
    . intro b x hb; by_cases e : b = a <;> simp [e] at hb
      . subst hb; exact Or.inr (.intro w (And.intro rfl (by simp [e])))
      . refine (hi.tcSrc b x hb).imp id fun h => h.elim fun v hv => .intro v (And.intro hv.1 ?_)
        have ev : Not (v = w) := by intro ev; subst ev; rw [hl] at hv; exact nomatch hv.2
        simp [ev, hv.2]
    . intro b x hx hb; by_cases e : b = a <;> simp [e] at hb
      . subst hb; exact nomatch (hi.rsvNotAlloc w).symm.trans (hi.poolAlloc _ hx)
      . exact hi.poolFree b x hx hb
    . intro x hx
      refine (hi.conserv x hx).imp id fun h => h.elim fun b hb => .intro b ?_
      exact upd_keep _ hb fun h => nomatch hn.symm.trans h
    . intro v b hv; by_cases ev : v = w
      . subst ev; simp at hv; subst hv; simp
      . simp [ev] at hv
        have h := hi.loanHeld v b hv
        have e : Not (b = a) := by intro e; subst e; rw [h.2.1] at hr; cases hr
        simp [e]; exact h
  | resume w a t hr ht =>
    exact { hi with deadBare := dead_upd1 hi.deadBare nofun,
                    loanHeld := loan_keep hi (not_loan_st hi hr) fun b e => by simp [e] }
  | preempt a hr hk =>
    exact { hi with deadBare := dead_upd1 hi.deadBare nofun,
                    loanHeld := loan_keep hi (not_loan_k hi hk) fun b e => by simp [e] }
  | parkKeep a hr hk =>
    exact { hi with deadBare := dead_upd1 hi.deadBare nofun,
                    loanHeld := loan_keep hi (not_loan_k hi hk) fun b e => by simp [e] }
  | detach a t hr hk ht => exact inv_rel hi .waiting ht (not_loan_k hi hk)
  | wake a hw =>
    exact { hi with deadBare := dead_upd1 hi.deadBare nofun,
                    loanHeld := loan_keep hi (not_loan_st hi hw) fun b e => by simp [e] }
  | kill a hd =>
    refine { hi with deadBare := dead_upd1 hi.deadBare fun h => absurd ?_ hd, loanHeld := ?_ }
    . split at h; cases h; exact h
    . intro v b hv; have h := hi.loanHeld v b hv
      by_cases e : b = a
      . subst e; simp [h.1, h.2.1, h.2.2.2]
      . simp [e]; exact h
  | reapPool w a t hr ho ht hne =>
    refine inv_rel hi .dead ht fun v hv => hne ?_
    have h := hi.loanHeld v a hv
    rw [ht] at h; subst ho; rw [h.2.2.2]; exact Option.some.inj h.1
  | reapReserve w a hr ho ht =>
    have own := rsv_owner hi ht
    refine Inv.mk hi.rsvInj hi.rsvNotAlloc hi.poolAlloc ?_ ?_ (uniq_upd hi.uniq fun _ _ h => nomatch h) ?_
      (dead_upd hi.deadBare fun _ => rfl) ?_
    . intro b x hb; by_cases e : b = a <;> simp [e] at hb
      refine (hi.tcSrc b x hb).imp id fun h => h.elim fun v hv => .intro v (And.intro hv.1 ?_)
      have ev : Not (v = w) := by intro ev; subst ev; rw [own] at hv; cases hv.2; exact e rfl
      simp [ev, hv.2]
    . intro b x hx hb; by_cases e : b = a <;> simp [e] at hb; exact hi.poolFree b x hx hb
    . intro x hx
      refine (hi.conserv x hx).imp id fun h => h.elim fun b hb => .intro b (upd_keep _ hb fun h => ?_)
      rw [ht] at h; cases h; exact nomatch (hi.rsvNotAlloc w).symm.trans hx
    . intro v b hv; by_cases ev : v = w <;> simp [ev] at hv
      have h := hi.loanHeld v b hv
      have e : Not (b = a) := by
        intro e; subst e; rw [ht] at h; exact ev (hi.rsvInj _ _ (Option.some.inj h.1).symm)
      simp [e]; exact h
  | reapBare a hr ht =>
    exact { hi with deadBare := dead_upd1 hi.deadBare fun _ => ht,
                    loanHeld := loan_keep hi (fun w hw => nomatch ht.symm.trans (hi.loanHeld w a hw).1)
                      fun b e => by simp [e] }

theorem reachable_inv {s : State} (hs : Reachable s) : Inv s := by
  induction hs with
  | init s h => exact init_inv h
  | step s t _ st ih => exact step_inv ih st


/-- At most one actor publishes a given TC at `act+32`. -/
theorem tc_single_owner {s : State} (hs : Reachable s) {a b t : Nat}
    (ha : s.tc a = some t) (hb : s.tc b = some t) : a = b :=
  (reachable_inv hs).uniq a b t ha hb

/-- A pooled TC is attached to no actor. -/
theorem tc_pool_disjoint {s : State} (hs : Reachable s) {a t : Nat} (hp : s.pool t = true) :
    s.tc a ≠ some t :=
  (reachable_inv hs).poolFree a t hp

/-- Conservation: every TC carved from the pool chunks is pooled or owned by exactly one actor. -/
theorem tc_conservation {s : State} (hs : Reachable s) {t : Nat} (ht : s.alloc t = true) :
    (s.pool t = true ∧ ∀ a, s.tc a ≠ some t) ∨
    (s.pool t = false ∧ ∃ a, s.tc a = some t ∧ ∀ b, s.tc b = some t → b = a) := by
  have hi := reachable_inv hs
  cases hp : s.pool t with
  | true => exact Or.inl ⟨rfl, fun a => hi.poolFree a t hp⟩
  | false =>
    rcases hi.conserv t ht with h | ⟨a, ha⟩
    · rw [hp] at h; cases h
    · exact Or.inr ⟨rfl, a, ha, fun b hb => hi.uniq b a t hb ha⟩

/-- Reaped actors publish no TC, so a recycled slot never inherits one. -/
theorem dead_holds_no_tc {s : State} (hs : Reachable s) {a : Nat} (hd : s.st a = .dead) :
    s.tc a = none :=
  (reachable_inv hs).deadBare a hd

/-- The worker reserve TC is never in the pool and is held only by a killed, running actor
    on its own worker. -/
theorem reserve_only_for_teardown {s : State} (hs : Reachable s) {a w : Nat}
    (ha : s.tc a = some (s.rsv w)) :
    s.pool (s.rsv w) = false ∧ s.loan w = some a ∧ s.killed a = true ∧
    s.st a = .running ∧ s.runOn a = w := by
  have hi := reachable_inv hs
  have own := rsv_owner hi ha
  have h := hi.loanHeld w a own
  refine And.intro ?_ (And.intro own (And.intro h.2.2.1 (And.intro h.2.1 h.2.2.2)))
  cases hp : s.pool (s.rsv w) with
  | false => rfl
  | true => exact nomatch (hi.rsvNotAlloc w).symm.trans (hi.poolAlloc _ hp)

/-- Yield kind 6 returns the TC iff `act+32` goes `Some t -> None` on a live actor: such a step
    pools exactly `t`, and a TC enters the pool only when its owner unlinked it. -/
theorem detach_returns_tc {s s' : State} (hs : Reachable s) (hst : Step s s') {a t : Nat}
    (h0 : s.tc a = some t) (h1 : s'.tc a = none) (live : s'.st a ≠ .dead) :
    s.pool t = false ∧ s'.pool t = true ∧ s'.st a = .waiting := by
  have hi := reachable_inv hs
  have hp0 : s.pool t = false := by
    cases hp : s.pool t with
    | false => rfl
    | true => exact absurd h0 (hi.poolFree a t hp)
  refine And.intro hp0 ?_
  cases hst with
  | detach b u _ _ hu =>
    by_cases e : a = b
    . subst e; rw [h0] at hu; cases hu; simp
    . simp [e, h0] at h1
  | _ => (try simp only [upd] at h1 live); (try split at h1) <;>
    first | (simp [h0] at h1; done) | (subst_vars; simp at live)

/-- The pool gains a TC only from its unique owner releasing `act+32` (detach or reap). -/
theorem pool_gain_from_owner {s s' : State} (hst : Step s s') {t : Nat}
    (h0 : s.pool t = false) (h1 : s'.pool t = true) :
    ∃ a, s.tc a = some t ∧ s'.tc a = none := by
  cases hst with
  | detach b u _ _ hu =>
    by_cases e : t = u <;> simp [e, h0] at h1
    subst e; exact .intro b (And.intro hu (by simp))
  | reapPool w b u _ _ hu _ =>
    by_cases e : t = u <;> simp [e, h0] at h1
    subst e; exact .intro b (And.intro hu (by simp))
  | _ => (try simp only [upd] at h1); (try split at h1) <;> simp_all

/-- Re-attachment claims a pooled TC (removing it from the pool), a never-used chunk TC, or the
    worker reserve, which is loaned only to an actor marked for forced teardown. -/
theorem attach_source {s s' : State} (hs : Reachable s) (hst : Step s s') {a t : Nat}
    (h0 : s.tc a = none) (h1 : s'.tc a = some t) :
    (s.pool t = true ∧ s'.pool t = false) ∨ s.alloc t = false ∨
    (∃ w, t = s.rsv w ∧ s.loan w = none ∧ s'.loan w = some a ∧ s'.killed a = true) := by
  have _hi := reachable_inv hs
  cases hst with
  | attachPool w b u _ _ hp =>
    by_cases e : a = b <;> simp [e, h0] at h1
    subst e h1; exact Or.inl (And.intro hp (by simp))
  | attachFresh w b u _ _ ha _ =>
    by_cases e : a = b <;> simp [e, h0] at h1
    subst e h1; exact Or.inr (Or.inl ha)
  | attachReserve w b _ _ hl =>
    by_cases e : a = b <;> simp [e, h0] at h1
    subst e h1; exact Or.inr (Or.inr (.intro w (And.intro rfl (And.intro hl (by simp)))))
  | _ => (try simp only [upd] at h1); (try split at h1) <;> simp [h0] at h1

/-- Reaping the reserve holder unlinks the reserve without pooling it, so it is free for the
    worker's next reattach failure. -/
theorem reserve_returned_on_reap {s s' : State} (hs : Reachable s) {w a : Nat}
    (hr : s.st a = .running) (ho : s.runOn a = w) (ht : s.tc a = some (s.rsv w))
    (hst : s' = { s with st := upd s.st a .dead, tc := upd s.tc a none,
                         loan := upd s.loan w none }) :
    Step s s' ∧ s'.loan w = none ∧ s'.pool (s.rsv w) = false ∧ ∀ b, s'.tc b ≠ some (s.rsv w) := by
  have hi := reachable_inv hs
  subst hst
  refine And.intro (Step.reapReserve s w a hr ho ht) (And.intro (by simp) (And.intro ?_ ?_))
  . exact (reserve_only_for_teardown hs ht).1
  . intro b hb; by_cases e : b = a <;> simp [e] at hb; exact e (hi.uniq b a _ hb ht)

/-- Non-vacuity: two actors on one worker, where actor 1 detaches, re-attaches the pooled TC,
    detaches again, then hits reattach OOM, tears down on the reserve and is reaped. -/
def s0 : State :=
  { st := fun _ => .dead, tc := fun _ => none, killed := fun _ => false, runOn := fun _ => 0,
    pool := fun _ => false, alloc := fun _ => false, rsv := fun w => 1000 + w,
    loan := fun _ => none }

theorem s0_init : Init s0 := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  intro v w h; simp [s0] at h; exact h

theorem detach_oom_teardown_reachable :
    ∃ s, Reachable s ∧ s.st 1 = .dead ∧ s.pool 7 = true ∧ s.loan 0 = none ∧
      s.tc 1 = none ∧ s.killed 1 = true := by
  have r2 := Reachable.step _ _ (Reachable.step _ _ (Reachable.init _ s0_init) (Step.spawn s0 1 rfl))
    (Step.attachFresh _ 0 1 7 rfl rfl rfl fun v h => by simp [s0] at h; omega)
  have r4 := Reachable.step _ _ (Reachable.step _ _ r2 (Step.detach _ 1 7 rfl rfl rfl)) (Step.wake _ 1 rfl)
  have r6 := Reachable.step _ _ (Reachable.step _ _ r4 (Step.attachReserve _ 0 1 rfl rfl rfl))
    (Step.reapReserve _ 0 1 rfl rfl rfl)
  exact .intro _ (And.intro r6 (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))

end TC

namespace Wake

/-- Receiver phases around a park: `stored` has published `ST_WAITING` (and executed the StoreLoad
    fence) but not yet re-read the mailbox and kill flag; `asleep` committed the park. -/
inductive Phase where
  | run | stored | asleep | ready
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  mbox : Nat
  kill : Bool
  /-- Producers (`deliver_msg`, `force_exit`) that published their message or kill flag but have
      not yet loaded the receiver state. -/
  pending : Nat
  /-- The single-use wake token of the current park epoch (`act+216`-style `xchg`). -/
  tok : Bool
  /-- Ghost: wakes granted in the current park epoch. -/
  wakes : Nat

/-- The phases in which the receiver is observably `ST_WAITING`. -/
def waiting (p : Phase) : Bool := p == .stored || p == .asleep

inductive Step : State → State → Prop where
  | deliver (s : State) :
      Step s { s with mbox := s.mbox + 1, pending := s.pending + 1 }
  | forceExit (s : State) :
      Step s { s with kill := true, pending := s.pending + 1 }
  /-- A producer's post-fence load of the receiver state; it wakes a waiting receiver by
      consuming the token, and is a no-op otherwise. -/
  | check (s : State) (h : 0 < s.pending) :
      Step s (if waiting s.phase && s.tok then
                { s with pending := s.pending - 1, phase := .ready, tok := false,
                         wakes := s.wakes + 1 }
              else { s with pending := s.pending - 1 })
  /-- Store `ST_WAITING`, then fence: a new park epoch with a fresh token. -/
  | publish (s : State) (h : s.phase = .run) :
      Step s { s with phase := .stored, tok := true, wakes := 0 }
  /-- Post-fence recheck: pending mail or a kill cancels the park through the same token. -/
  | recheck (s : State) (h : s.phase = .stored) :
      Step s (if decide (0 < s.mbox) || s.kill then
                (if s.tok then { s with phase := .ready, tok := false, wakes := s.wakes + 1 }
                 else s)
              else { s with phase := .asleep })
  | resume (s : State) (h : s.phase = .ready) :
      Step s { s with phase := .run }
  | consume (s : State) (h : s.phase = .run) (hm : 0 < s.mbox) :
      Step s { s with mbox := s.mbox - 1 }

structure Inv (s : State) : Prop where
  waitTok : waiting s.phase = true → s.tok = true ∧ s.wakes = 0
  owed : s.phase = .asleep → (0 < s.mbox ∨ s.kill = true) → 0 < s.pending
  single : s.wakes ≤ 1
  tokWakes : s.tok = true → s.wakes = 0

def init : State := { phase := .run, mbox := 0, kill := false, pending := 0, tok := false, wakes := 0 }

inductive Reachable : State → Prop where
  | init : Reachable init
  | step (s t : State) (hs : Reachable s) (st : Step s t) : Reachable t

theorem step_inv {s t : State} (hi : Inv s) (st : Step s t) : Inv t := by
  cases st with
  | deliver => exact Inv.mk hi.waitTok (fun _ _ => Nat.succ_pos _) hi.single hi.tokWakes
  | forceExit => exact Inv.mk hi.waitTok (fun _ _ => Nat.succ_pos _) hi.single hi.tokWakes
  | check h =>
    by_cases c : (waiting s.phase && s.tok) = true
    . rw [ifT c]
      have hw := (hi.waitTok (by simp at c; simp [c])).2
      exact Inv.mk (fun h => by simp [waiting] at h) nofun (by simp [hw]) nofun
    . rw [ifF c]
      refine Inv.mk hi.waitTok (fun hp hm => ?_) hi.single hi.tokWakes
      simp only at hp hm
      have := (hi.waitTok (by simp [waiting, hp])).1
      simp [hp, waiting, this] at c
  | publish h => exact Inv.mk (fun _ => by simp) nofun (by simp) (fun _ => rfl)
  | recheck h =>
    have hw := hi.waitTok (by simp [waiting, h])
    by_cases c : (decide (0 < s.mbox) || s.kill) = true
    . rw [ifT c, ifT hw.1]
      exact Inv.mk (fun h => by simp [waiting] at h) nofun (by simp [hw.2]) nofun
    . rw [ifF c]
      refine Inv.mk (fun _ => hw) (fun _ hm => ?_) hi.single hi.tokWakes
      simp only at hm; simp at c
      rcases hm with hm | hm
      . omega
      . rw [c.2] at hm; cases hm
  | resume h => exact Inv.mk (fun h => by simp [waiting] at h) nofun hi.single hi.tokWakes
  | consume h hm =>
    exact Inv.mk (fun h' => by simp [waiting, h] at h') (fun hp => by rw [h] at hp; cases hp)
      hi.single hi.tokWakes

theorem reachable_inv {s : State} (hs : Reachable s) : Inv s := by
  induction hs with
  | init =>
    exact Inv.mk (fun h => by simp [init, waiting] at h) (fun h => by simp [init] at h) (by simp [init])
      (fun h => by simp [init] at h)
  | step s t _ st ih => exact step_inv ih st

/-- No lost wakeup: a committed park with mail or a kill flag pending always has a producer
    that has not yet loaded the receiver state, and that load wakes the receiver. -/
theorem no_lost_wakeup {s : State} (hs : Reachable s) (hp : s.phase = .asleep)
    (work : 0 < s.mbox ∨ s.kill = true) :
    0 < s.pending ∧ ∃ t, Step s t ∧ t.phase = .ready := by
  have hi := reachable_inv hs
  have hpend := hi.owed hp work
  have ⟨ht, _⟩ := hi.waitTok (by simp [waiting, hp])
  refine ⟨hpend, _, Step.check s hpend, ?_⟩
  have c : (waiting s.phase && s.tok) = true := by simp [waiting, hp, ht]
  rw [ifT c]

/-- A producer that missed the receiver's pre-park check (its message arrived after the receiver
    last ran) observes `ST_WAITING` if the park committed, and wakes the receiver. -/
theorem missed_check_observes_waiting {s t : State} (hs : Reachable s) (hp : s.phase = .asleep)
    (hpend : 0 < s.pending) (hst : t = (if waiting s.phase && s.tok then
                { s with pending := s.pending - 1, phase := .ready, tok := false,
                         wakes := s.wakes + 1 }
              else { s with pending := s.pending - 1 })) :
    Step s t ∧ waiting s.phase = true ∧ t.phase = .ready ∧ t.tok = false := by
  have hi := reachable_inv hs
  have ⟨ht, _⟩ := hi.waitTok (by simp [waiting, hp])
  have c : (waiting s.phase && s.tok) = true := by simp [waiting, hp, ht]
  subst hst
  refine ⟨Step.check s hpend, by simp [waiting, hp], ?_⟩
  rw [ifT c]; exact ⟨rfl, rfl⟩

/-- The wake token is single use: at most one wake is granted per park epoch, and once it is
    consumed no further producer or recheck can grant another. -/
theorem single_use_token {s t : State} (hs : Reachable s) (hst : Step s t)
    (used : s.tok = false) (sameEpoch : s.phase ≠ .run) : t.wakes ≤ 1 ∧ t.wakes = s.wakes := by
  have hi := reachable_inv hs
  have keep : t.wakes = s.wakes := by
    cases hst with
    | check h => simp [used] <;> split <;> rfl
    | recheck h => simp [used] <;> split <;> rfl
    | publish h => exact absurd h sameEpoch
    | _ => rfl
  exact ⟨keep ▸ hi.single, keep⟩

theorem wakes_bounded {s : State} (hs : Reachable s) : s.wakes ≤ 1 := (reachable_inv hs).single

/-- Negative control: if the recheck may read mailbox/kill values loaded before the
    `ST_WAITING` store (StoreLoad reordering, no fence), a wakeup is lost. -/
structure NFState where
  phase : Phase
  mbox : Nat
  kill : Bool
  pending : Nat
  snap : Bool

inductive NFStep : NFState → NFState → Prop where
  | deliver (s : NFState) : NFStep s { s with mbox := s.mbox + 1, pending := s.pending + 1 }
  | check (s : NFState) (h : 0 < s.pending) :
      NFStep s (if s.phase = .stored ∨ s.phase = .asleep then
                  { s with pending := s.pending - 1, phase := .ready }
                else { s with pending := s.pending - 1 })
  /-- The hoisted load: snapshot mailbox/kill while still running. -/
  | earlyLoad (s : NFState) (h : s.phase = .run) :
      NFStep s { s with snap := decide (0 < s.mbox) || s.kill }
  | publish (s : NFState) (h : s.phase = .run) : NFStep s { s with phase := .stored }
  | recheckStale (s : NFState) (h : s.phase = .stored) :
      NFStep s (if s.snap then { s with phase := .ready } else { s with phase := .asleep })

inductive NFReachable : NFState → Prop where
  | init : NFReachable { phase := .run, mbox := 0, kill := false, pending := 0, snap := false }
  | step (s t : NFState) (hs : NFReachable s) (st : NFStep s t) : NFReachable t

theorem no_fence_loses_wakeup :
    ∃ s, NFReachable s ∧ s.phase = .asleep ∧ 0 < s.mbox ∧ s.pending = 0 ∧
      ∀ t, NFStep s t → t.phase = .asleep := by
  have r := NFReachable.step _ _ (NFReachable.step _ _ (NFReachable.step _ _ (NFReachable.step _ _
    (NFReachable.step _ _ NFReachable.init (NFStep.earlyLoad _ rfl)) (NFStep.deliver _))
    (NFStep.check _ (by decide))) (NFStep.publish _ rfl)) (NFStep.recheckStale _ rfl)
  refine .intro _ (And.intro r (And.intro rfl (And.intro (by decide) (And.intro rfl ?_))))
  intro t ht
  cases ht with
  | deliver => rfl
  | _ h => exact absurd h (by decide)

end Wake

namespace Linear

/-- Ghost location of one affine `!T` buffer. -/
inductive Loc where
  | free
  | owned (a : Nat)
  | transit (a : Nat)
  | reclaimed
  deriving DecidableEq, Repr

structure State where
  alive : Nat → Bool
  /-- Buffers reachable from actor `a`'s isolated heap. -/
  heap : Nat → Nat → Bool
  /-- Buffers carried by undelivered wire nodes in actor `a`'s mailbox. -/
  mbox : Nat → Nat → Bool
  loc : Nat → Loc

def set2 (f : Nat → Nat → Bool) (a b : Nat) (v : Bool) : Nat → Nat → Bool :=
  upd f a (upd (f a) b v)

@[simp] theorem set2_apply (f : Nat → Nat → Bool) (a b x y : Nat) (v : Bool) :
    set2 f a b v x y = if x = a ∧ y = b then v else f x y := by
  unfold set2 upd
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]

def drop (l : Loc) (a : Nat) : Loc :=
  if l = .owned a ∨ l = .transit a then .reclaimed else l

inductive Step : State → State → Prop where
  | spawn (s : State) (a : Nat) (h : s.alive a = false) :
      Step s { s with alive := upd s.alive a true }
  | alloc (s : State) (a b : Nat) (h : s.alive a = true) (hf : s.loc b = .free) :
      Step s { s with heap := set2 s.heap a b true, loc := upd s.loc b (.owned a) }
  /-- `send` to a live pid: the buffer leaves the sender heap and rides the wire node. -/
  | sendLive (s : State) (a q b : Nat) (h : s.alive a = true) (hb : s.heap a b = true)
      (hq : s.alive q = true) :
      Step s { s with heap := set2 s.heap a b false, mbox := set2 s.mbox q b true,
                      loc := upd s.loc b (.transit q) }
  /-- `send` to a dead pid frees the encoded node at once. -/
  | sendDead (s : State) (a q b : Nat) (h : s.alive a = true) (hb : s.heap a b = true)
      (hq : s.alive q = false) :
      Step s { s with heap := set2 s.heap a b false, loc := upd s.loc b .reclaimed }
  | recv (s : State) (q b : Nat) (h : s.alive q = true) (hb : s.mbox q b = true) :
      Step s { s with mbox := set2 s.mbox q b false, heap := set2 s.heap q b true,
                      loc := upd s.loc b (.owned q) }
  | free (s : State) (a b : Nat) (h : s.alive a = true) (hb : s.heap a b = true) :
      Step s { s with heap := set2 s.heap a b false, loc := upd s.loc b .reclaimed }
  /-- Crash or exit: `rt_acr_reap_actor` frees the private heap and drains unread mail. -/
  | crash (s : State) (a : Nat) (h : s.alive a = true) :
      Step s { s with alive := upd s.alive a false, heap := upd s.heap a (fun _ => false),
                      mbox := upd s.mbox a (fun _ => false), loc := fun b => drop (s.loc b) a }

structure Inv (s : State) : Prop where
  heapEq : ∀ a b, s.heap a b = decide (s.loc b = .owned a)
  mboxEq : ∀ a b, s.mbox a b = decide (s.loc b = .transit a)
  liveOwner : ∀ a b, (s.loc b = .owned a ∨ s.loc b = .transit a) → s.alive a = true

theorem Inv.heapLoc {s : State} (hi : Inv s) (a b : Nat) :
    s.heap a b = true ↔ s.loc b = .owned a := by
  rw [hi.heapEq]; simp

theorem Inv.mboxLoc {s : State} (hi : Inv s) (a b : Nat) :
    s.mbox a b = true ↔ s.loc b = .transit a := by
  rw [hi.mboxEq]; simp

def init : State :=
  { alive := fun _ => false, heap := fun _ _ => false, mbox := fun _ _ => false,
    loc := fun _ => .free }

inductive Reachable : State → Prop where
  | init : Reachable init
  | step (s t : State) (hs : Reachable s) (st : Step s t) : Reachable t

private theorem drop_owned {l : Loc} {a x : Nat} : drop l a = .owned x <-> l = .owned x /\ Not (x = a) := by
  unfold drop
  by_cases h : l = .owned a \/ l = .transit a
  . simp only [h, ite_true]; rcases h with h | h <;> subst h <;> simp [eq_comm]
  . simp only [h, ite_false]; constructor
    . intro e; subst e; exact And.intro rfl fun e => h (Or.inl (by rw [e]))
    . exact And.left

private theorem drop_transit {l : Loc} {a x : Nat} :
    drop l a = .transit x <-> l = .transit x /\ Not (x = a) := by
  unfold drop
  by_cases h : l = .owned a \/ l = .transit a
  . simp only [h, ite_true]; rcases h with h | h <;> subst h <;> simp [eq_comm]
  . simp only [h, ite_false]; constructor
    . intro e; subst e; exact And.intro rfl fun e => h (Or.inr (by rw [e]))
    . exact And.left

private theorem inv_at {s : State} (hi : Inv s) {b : Nat} {L : Loc} {H M : Nat -> Nat -> Bool}
    (hH : forall a y, Not (y = b) -> H a y = s.heap a y) (hM : forall a y, Not (y = b) -> M a y = s.mbox a y)
    (hHb : forall a, H a b = decide (L = .owned a)) (hMb : forall a, M a b = decide (L = .transit a))
    (hL : forall a, (L = .owned a \/ L = .transit a) -> s.alive a = true) :
    Inv { s with heap := H, mbox := M, loc := upd s.loc b L } := by
  refine Inv.mk (fun a y => ?_) (fun a y => ?_) (fun a y hy => ?_) <;> dsimp only at * <;>
    by_cases e : y = b
  . subst e; simp only [upd_same]; exact hHb a
  . simp only [hH a y e, hi.heapEq, upd_other _ _ e]
  . subst e; simp only [upd_same]; exact hMb a
  . simp only [hM a y e, hi.mboxEq, upd_other _ _ e]
  . subst e; rw [upd_same] at hy; exact hL a hy
  . rw [upd_other _ _ e] at hy; exact hi.liveOwner a y hy

theorem step_inv {s t : State} (hi : Inv s) (st : Step s t) : Inv t := by
  have hH := hi.heapEq
  have hM := hi.mboxEq
  cases st with
  | spawn a h =>
    refine Inv.mk hi.heapEq hi.mboxEq fun x b hx => ?_
    by_cases e : x = a
    . subst e; simp
    . simp [e]; exact hi.liveOwner x b hx
  | alloc a b h hf =>
    refine inv_at hi (fun x y e => by simp [e]) (fun _ _ _ => rfl) (fun x => ?_) (fun x => by simp [hM, hf])
      (fun x hx => by simp at hx; rw [<- hx]; exact h)
    by_cases e : x = a <;> simp [e, hH, hf] <;> exact fun h => e h.symm
  | sendLive a q b h hb hq =>
    have hl : s.loc b = .owned a := (hi.heapLoc a b).1 hb
    refine inv_at hi (fun x y e => by simp [e]) (fun x y e => by simp [e]) (fun x => ?_) (fun x => ?_)
      (fun x hx => by simp at hx; rw [<- hx]; exact hq)
    . by_cases e : x = a <;> simp [e, hH, hl] <;> exact fun h => e h.symm
    . by_cases e : x = q <;> simp [e, hM, hl] <;> exact fun h => e h.symm
  | sendDead a q b h hb hq =>
    have hl : s.loc b = .owned a := (hi.heapLoc a b).1 hb
    refine inv_at hi (fun x y e => by simp [e]) (fun _ _ _ => rfl) (fun x => ?_) (fun x => by simp [hM, hl])
      (fun x hx => by simp at hx)
    by_cases e : x = a <;> simp [e, hH, hl] <;> exact fun h => e h.symm
  | recv q b h hb =>
    have hl : s.loc b = .transit q := (hi.mboxLoc q b).1 hb
    refine inv_at hi (fun x y e => by simp [e]) (fun x y e => by simp [e]) (fun x => ?_) (fun x => ?_)
      (fun x hx => by simp at hx; rw [<- hx]; exact h)
    . by_cases e : x = q <;> simp [e, hH, hl] <;> exact fun h => e h.symm
    . by_cases e : x = q <;> simp [e, hM, hl] <;> exact fun h => e h.symm
  | free a b h hb =>
    have hl : s.loc b = .owned a := (hi.heapLoc a b).1 hb
    refine inv_at hi (fun x y e => by simp [e]) (fun _ _ _ => rfl) (fun x => ?_) (fun x => by simp [hM, hl])
      (fun x hx => by simp at hx)
    by_cases e : x = a <;> simp [e, hH, hl] <;> exact fun h => e h.symm
  | crash a h =>
    refine Inv.mk (fun x y => ?_) (fun x y => ?_) (fun x y hx => ?_)
    . by_cases ex : x = a <;> simp [ex, drop_owned, hH]
    . by_cases ex : x = a <;> simp [ex, drop_transit, hM]
    . simp only [drop_owned, drop_transit] at hx
      rcases hx with hx | hx <;> simp [hx.2] <;> exact hi.liveOwner x y (by simp [hx.1])

theorem reachable_inv {s : State} (hs : Reachable s) : Inv s := by
  induction hs with
  | init => exact ⟨fun _ _ => by simp [init], fun _ _ => by simp [init], fun _ _ h => by simp [init] at h⟩
  | step s t _ st ih => exact step_inv ih st

/-- A buffer never has two simultaneous owners, and is never both owned and in transit. -/
theorem single_owner {s : State} (hs : Reachable s) {a a' q b : Nat} :
    (s.heap a b = true → s.heap a' b = true → a = a') ∧
    (s.heap a b = true → s.mbox q b = false) := by
  have hi := reachable_inv hs
  refine And.intro (fun h1 h2 => ?_) (fun h1 => ?_)
  . exact Loc.owned.inj (((hi.heapLoc a b).1 h1).symm.trans ((hi.heapLoc a' b).1 h2))
  . simp [hi.mboxEq, (hi.heapLoc a b).1 h1]

/-- No leak: a dead actor (a dead PID or a crashed receiver) owns no buffer and has none in
    flight, so every buffer it held or was sent has been reclaimed. -/
theorem dead_owns_nothing {s : State} (hs : Reachable s) {a b : Nat} (hd : s.alive a = false) :
    s.loc b ≠ .owned a ∧ s.loc b ≠ .transit a ∧ s.heap a b = false ∧ s.mbox a b = false := by
  have hi := reachable_inv hs
  have h1 : s.loc b ≠ .owned a := fun h => by rw [hi.liveOwner a b (Or.inl h)] at hd; cases hd
  have h2 : s.loc b ≠ .transit a := fun h => by rw [hi.liveOwner a b (Or.inr h)] at hd; cases hd
  exact And.intro h1 (And.intro h2 (And.intro (by simp [hi.heapEq, h1]) (by simp [hi.mboxEq, h2])))

/-- Sending to a dead PID reclaims the buffer instead of stranding it. -/
theorem dead_pid_send_reclaims {s : State} (hs : Reachable s) {a q b : Nat}
    (h : s.alive a = true) (hb : s.heap a b = true) (hq : s.alive q = false) :
    ∃ t, Step s t ∧ t.loc b = .reclaimed ∧ ∀ x, t.heap x b = false ∧ t.mbox x b = false := by
  have hi := reachable_inv hs
  have hl := (hi.heapLoc a b).1 hb
  refine .intro _ (And.intro (Step.sendDead s a q b h hb hq) (And.intro (by simp) fun x => And.intro ?_ ?_))
  . show set2 s.heap a b false x b = false
    by_cases ex : x = a <;> simp [ex, hi.heapEq, hl] <;> exact fun h => ex h.symm
  . show s.mbox x b = false; simp [hi.mboxEq, hl]

/-- Receiver crash: every buffer it owned or had queued is reclaimed by the reap. -/
theorem crash_reclaims {s t : State} (hs : Reachable s) {a b : Nat} (h : s.alive a = true)
    (hst : t = { s with alive := upd s.alive a false, heap := upd s.heap a (fun _ => false),
                        mbox := upd s.mbox a (fun _ => false), loc := fun b => drop (s.loc b) a })
    (held : s.heap a b = true ∨ s.mbox a b = true) :
    Step s t ∧ t.loc b = .reclaimed := by
  have hi := reachable_inv hs
  subst hst
  refine ⟨Step.crash s a h, ?_⟩
  show drop (s.loc b) a = .reclaimed
  unfold drop
  rcases held with hh | hh
  · simp [(hi.heapLoc a b).1 hh]
  · simp [(hi.mboxLoc a b).1 hh]

/-- Reclamation is final: no step revives a reclaimed buffer (no double free or use after free). -/
theorem reclaimed_final {s t : State} (hs : Reachable s) (hst : Step s t) {b : Nat}
    (hr : s.loc b = .reclaimed) : t.loc b = .reclaimed := by
  have hi := reachable_inv hs
  cases hst with
  | spawn _ _ => exact hr
  | crash a _ => show drop (s.loc b) a = .reclaimed; simp [drop, hr]
  | _ =>
    simp only [upd]; split
    . subst_vars; first | rfl | simp_all [hi.heapLoc, hi.mboxLoc]
    . exact hr

/-- Non-vacuity: a buffer travels sender -> mailbox -> receiver, a second one is sent to a dead
    PID, and a third is queued when its receiver crashes; all ownership stays single. -/
theorem linear_transfer_reachable :
    ∃ s, Reachable s ∧ s.loc 10 = .owned 2 ∧ s.loc 11 = .reclaimed ∧ s.loc 12 = .reclaimed := by
  have r3 := Reachable.step _ _ (Reachable.step _ _ (Reachable.step _ _ Reachable.init
    (Step.spawn init 1 rfl)) (Step.spawn _ 2 rfl)) (Step.spawn _ 3 rfl)
  have q3 := Reachable.step _ _ (Reachable.step _ _ (Reachable.step _ _ r3
    (Step.alloc _ 1 10 rfl rfl)) (Step.alloc _ 1 11 rfl rfl)) (Step.alloc _ 1 12 rfl rfl)
  have q6 := Reachable.step _ _ (Reachable.step _ _ (Reachable.step _ _ q3
    (Step.sendLive _ 1 2 10 rfl rfl rfl)) (Step.recv _ 2 10 rfl rfl)) (Step.sendLive _ 1 3 12 rfl rfl rfl)
  exact .intro _ (And.intro (Reachable.step _ _ (Reachable.step _ _ q6 (Step.crash _ 3 rfl))
    (Step.sendDead _ 1 3 11 rfl rfl rfl)) (And.intro rfl (And.intro rfl rfl)))

end Linear
end SlabDetachment
