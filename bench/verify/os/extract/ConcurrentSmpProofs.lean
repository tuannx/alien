-- @alien-proof: design-spec
-- Abstract weak-memory SMP concurrency operational semantics (ARMv8 release/acquire and x86-64 TSO) with zero concrete implementation constants.
/-
ConcurrentSmpProofs.lean -- weak-memory SMP proofs for the AlienOS microkernel (Init-only Lean 4.36.0, `0 sorry`,
no `native_decide` / `bv_decide`, no custom axioms; `#print axioms` audited by
`tests/run_os_extract_lean_test.aln`).

Two explicit multi-core memory models:

* **ARMv8 release/acquire** (section 1): promise-free view machine with per-location append-only message
  histories, thread views `cur`/`acq`/`rel`, plain and acquire loads, plain and release stores, `dmb oshld`
  (`fence-acq`) and `dmb osh` / `dsb sy` (`fence-seq`). Every location in both protocols has a single writer, for
  which append-only coherence is exact; the model has no promises (load buffering), which every cross-core access
  below is ordered against by an acquire or release.
* **x86-64 TSO** (section 4): coherent memory plus a per-core FIFO store buffer drained asynchronously, with
  store-to-load forwarding, and `mfence` / locked RMWs enabled only on an empty buffer.

Headline theorems (all interleavings, all stale-but-coherent reads, all store-buffer delays):

* `arm_spsc_ring_linearizable`, `tso_spsc_ring_linearizable`: the lock-free SPSC IPC ring (producer: descriptor
  words then `store-rel tail`; consumer: `load-acq tail`, descriptor words, `store-rel head`) delivers exactly the
  published descriptor stream in FIFO order with zero torn reads and never overwrites an unread slot.
* `arm_tlb_shootdown_safe`, `tso_tlb_shootdown_safe`: the multi-vCPU TLB shootdown (BSP clears the PTE, bumps
  the epoch, publishes `addr` then `seq` behind a release fence; each of `n` APs acquires `seq`, reads `addr`,
  `INVLPG`s, fences and acknowledges; the BSP waits for every ack) leaves no stale translation after the last ack.
* `tlb_no_release_fence_unsafe`, `tlb_no_acquire_fence_unsafe`: concrete executions showing that dropping either
  fence lets an AP refill its TLB from the stale PTE after acknowledging.
* `*_delivery_witness`, `*_done_witness` (section 5): concrete executions of the fenced protocols that deliver a
  descriptor and finish a shootdown, so none of the safety theorems is vacuous.

Trust boundary: page-table walks are modelled as coherent loads bounded by the walking core's view (ARMv8, after
the invalidation sequence) or by coherent memory (x86-64); IPIs are abstracted as AP polling.
-/
namespace AlienOS.Smp

/-! ## 1. ARMv8 release/acquire view machine (promise-free, append-only coherence) -/

/-- A view maps every location to the timestamp of the newest message the thread must observe. -/
abbrev View (L : Type) := L → Nat

/-- Pointwise join of two views. -/
def vjoin {L : Type} (a b : View L) : View L := fun l => max (a l) (b l)

/-- Raise one location of a view to timestamp `t`. -/
def vset {L : Type} [DecidableEq L] (v : View L) (l : L) (t : Nat) : View L :=
  fun l' => if l' = l then t else v l'

/-- A message: the stored value and the view it releases. -/
structure Msg (L : Type) where
  val : Nat
  view : View L

/-- Per-location coherence-ordered message histories (timestamp `t >= 1` is entry `t - 1`). -/
abbrev Hist (L : Type) := L → List (Msg L)

/-- Value of the message at timestamp `t` (timestamp `0` is the initial value `0`). -/
def valAt {L : Type} (h : Hist L) (l : L) : Nat → Nat
  | 0 => 0
  | t + 1 => ((h l)[t]?.map Msg.val).getD 0

/-- View released by the message at timestamp `t` (the initial message releases nothing). -/
def viewAt {L : Type} (h : Hist L) (l : L) : Nat → View L
  | 0 => fun _ => 0
  | t + 1 => ((h l)[t]?.map Msg.view).getD (fun _ => 0)

/-- Append a message to location `l` (it receives timestamp `length + 1`). -/
def happend {L : Type} [DecidableEq L] (h : Hist L) (l : L) (m : Msg L) : Hist L :=
  fun l' => if l' = l then h l ++ [m] else h l'

/-- Per-thread views: `cur` bounds plain reads, `acq` collects released views awaiting an acquire
fence, `rel` is the view published by plain stores after a release fence. -/
structure TView (L : Type) where
  cur : View L
  acq : View L
  rel : View L

/-- The initial thread view. -/
def TView.zero {L : Type} : TView L := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- A thread may read any message of `l` no older than its `cur` view (load-load coherence). -/
def Readable {L : Type} (h : Hist L) (tv : TView L) (l : L) (t : Nat) : Prop :=
  tv.cur l ≤ t ∧ t ≤ (h l).length

/-- Plain load (`ldr`) of timestamp `t`: only `cur l` advances; the released view waits in `acq`. -/
def TView.ldPlain {L : Type} [DecidableEq L] (tv : TView L) (h : Hist L) (l : L) (t : Nat) : TView L :=
  ⟨vset tv.cur l t, vjoin tv.acq (vset (viewAt h l t) l t), tv.rel⟩

/-- Acquire load (`ldar`, `load-acq`) of timestamp `t`: the released view joins `cur` at once. -/
def TView.ldAcq {L : Type} [DecidableEq L] (tv : TView L) (h : Hist L) (l : L) (t : Nat) : TView L :=
  ⟨vjoin (vset tv.cur l t) (viewAt h l t), vjoin tv.acq (vset (viewAt h l t) l t), tv.rel⟩

/-- Thread view after storing timestamp `t` to `l`. -/
def TView.st {L : Type} [DecidableEq L] (tv : TView L) (l : L) (t : Nat) : TView L :=
  ⟨vset tv.cur l t, vset tv.acq l t, tv.rel⟩

/-- View carried by a plain store (`str`): only what an earlier release fence published. -/
def TView.plainMsg {L : Type} [DecidableEq L] (tv : TView L) (l : L) (t : Nat) : View L := vset tv.rel l t

/-- View carried by a release store (`stlr`, `store-rel`): everything the thread has observed. -/
def TView.relMsg {L : Type} [DecidableEq L] (tv : TView L) (l : L) (t : Nat) : View L := vset tv.cur l t

/-- Acquire fence (`dmb oshld`, `fence-acq`): earlier plain loads now order later accesses. -/
def TView.fenceAcq {L : Type} (tv : TView L) : TView L := ⟨vjoin tv.cur tv.acq, tv.acq, tv.rel⟩

/-- Full fence (`dmb osh`, `dsb sy`, `fence-seq`): acquire, then publish everything to later plain stores. -/
def TView.fenceFull {L : Type} (tv : TView L) : TView L :=
  ⟨vjoin tv.cur tv.acq, tv.acq, vjoin tv.cur tv.acq⟩

theorem vset_same {L : Type} [DecidableEq L] (v : View L) (l : L) (t : Nat) : vset v l t l = t := by simp [vset]

theorem vset_other {L : Type} [DecidableEq L] (v : View L) (l l' : L) (t : Nat) (h : Ne l' l) : vset v l t l' = v
    l' := by simp [vset, h]

theorem vjoin_apply {L : Type} (a b : View L) (l : L) : vjoin a b l = max (a l) (b l) := rfl

theorem happend_same {L : Type} [DecidableEq L] (h : Hist L) (l : L) (m : Msg L) : happend h l m l = h l ++
    [m] := by simp [happend]

theorem happend_other {L : Type} [DecidableEq L] (h : Hist L) (l l' : L) (m : Msg L) (hne : Ne l' l) : happend h l m
    l' = h l' := by simp [happend, hne]

theorem happend_len {L : Type} [DecidableEq L] (h : Hist L) (l l' : L) (m : Msg L) : (h l').length <=
    (happend h l m l').length := by
  by_cases e : l' = l; subst e; simp [happend_same]; rw [happend_other _ _ _ _ e]; exact Nat.le_refl _

theorem mod_add_ne (a d m : Nat) (h0 : 0 < d) (hd : d < m) : Ne ((a + d) % m) (a % m) := by
  intro h; have hm : 0 < m := by omega
  (have h1 : (a + d) % m = (a % m + d) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hd]); rw [h1] at h
  have h2 := Nat.mod_lt a hm; by_cases hc : a % m + d < m; rw [Nat.mod_eq_of_lt hc] at h; omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Two indices congruent modulo `N` and less than `N` apart are equal. -/
theorem mod_eq_close (m k N : Nat) (hmk : m <= k) (hc : k < m + N) (he : m % N = k % N) : m = k := by
  apply Classical.byContradiction; intro hne; have := mod_add_ne m (k - m) N (by omega) (by omega)
  rw [show m + (k - m) = k by omega] at this; exact this he.symm

/-! ## 2. Lock-free SPSC IPC ring on ARMv8 release/acquire -/

/-- Shared locations of the ring: published `tail`, consumed `head`, and the two words of each slot. -/
inductive SLoc where
  | tail
  | head
  | slotA (s : Nat)
  | slotB (s : Nat)
  deriving DecidableEq

/-- Producer (core 0) program counter. -/
inductive PPc where
  | check | wA | wB | pub
  deriving DecidableEq

/-- Consumer (core 1) program counter. -/
inductive CPc where
  | poll | rA | rB | ack
  deriving DecidableEq

/-- Whole-system state; `gA`/`gB` are ghost timestamps of each message's two slot words. -/
structure SpscA where
  h : Hist SLoc
  pv : TView SLoc
  cv : TView SLoc
  ppc : PPc
  k : Nat
  hp : Nat
  cpc : CPc
  j : Nat
  tl : Nat
  a : Nat
  out : List (Prod Nat Nat)
  gA : Nat → Nat
  gB : Nat → Nat

/-- Boot state: empty ring, both cores at their loop heads. -/
def SpscA.init : SpscA :=
  ⟨fun _ => [], TView.zero, TView.zero, PPc.check, 0, 0, CPc.poll, 0, 0, 0, [], fun _ => 0, fun _ => 0⟩

/-- Function update. -/
def fupd (f : Nat → Nat) (i v : Nat) : Nat → Nat := fun x => if x = i then v else f x

/-- One step of either core over an infinite descriptor stream `msg` and a ring of `N` slots.
Producer: `load-acq head`; write the descriptor's two words with plain stores; `store-rel tail`.
Consumer: `load-acq tail`; read both words with plain loads; `store-rel head`. -/
inductive SpscStep (msg : Nat → Prod Nat Nat) (N : Nat) : SpscA → SpscA → Prop where
  | pcheck (s : SpscA) (t : Nat) (hpc : s.ppc = PPc.check) (hr : Readable s.h s.pv SLoc.head t) :
      SpscStep msg N s { s with
        pv := s.pv.ldAcq s.h SLoc.head t, hp := valAt s.h SLoc.head t,
        ppc := if s.k < valAt s.h SLoc.head t + N then PPc.wA else PPc.check }
  | pwA (s : SpscA) (hpc : s.ppc = PPc.wA) :
      SpscStep msg N s { s with
        h := happend s.h (SLoc.slotA (s.k % N))
          ⟨(msg s.k).1, s.pv.plainMsg (SLoc.slotA (s.k % N)) ((s.h (SLoc.slotA (s.k % N))).length + 1)⟩,
        pv := s.pv.st (SLoc.slotA (s.k % N)) ((s.h (SLoc.slotA (s.k % N))).length + 1),
        gA := fupd s.gA s.k ((s.h (SLoc.slotA (s.k % N))).length + 1), ppc := PPc.wB }
  | pwB (s : SpscA) (hpc : s.ppc = PPc.wB) :
      SpscStep msg N s { s with
        h := happend s.h (SLoc.slotB (s.k % N))
          ⟨(msg s.k).2, s.pv.plainMsg (SLoc.slotB (s.k % N)) ((s.h (SLoc.slotB (s.k % N))).length + 1)⟩,
        pv := s.pv.st (SLoc.slotB (s.k % N)) ((s.h (SLoc.slotB (s.k % N))).length + 1),
        gB := fupd s.gB s.k ((s.h (SLoc.slotB (s.k % N))).length + 1), ppc := PPc.pub }
  | ppub (s : SpscA) (hpc : s.ppc = PPc.pub) :
      SpscStep msg N s { s with
        h := happend s.h SLoc.tail ⟨s.k + 1, s.pv.relMsg SLoc.tail ((s.h SLoc.tail).length + 1)⟩,
        pv := s.pv.st SLoc.tail ((s.h SLoc.tail).length + 1), k := s.k + 1, ppc := PPc.check }
  | cpoll (s : SpscA) (t : Nat) (hpc : s.cpc = CPc.poll) (hr : Readable s.h s.cv SLoc.tail t) :
      SpscStep msg N s { s with
        cv := s.cv.ldAcq s.h SLoc.tail t, tl := valAt s.h SLoc.tail t,
        cpc := if s.j < valAt s.h SLoc.tail t then CPc.rA else CPc.poll }
  | crA (s : SpscA) (t : Nat) (hpc : s.cpc = CPc.rA) (hr : Readable s.h s.cv (SLoc.slotA (s.j % N)) t) :
      SpscStep msg N s { s with
        cv := s.cv.ldPlain s.h (SLoc.slotA (s.j % N)) t,
        a := valAt s.h (SLoc.slotA (s.j % N)) t, cpc := CPc.rB }
  | crB (s : SpscA) (t : Nat) (hpc : s.cpc = CPc.rB) (hr : Readable s.h s.cv (SLoc.slotB (s.j % N)) t) :
      SpscStep msg N s { s with
        cv := s.cv.ldPlain s.h (SLoc.slotB (s.j % N)) t,
        out := s.out ++ [(s.a, valAt s.h (SLoc.slotB (s.j % N)) t)], cpc := CPc.ack }
  | cack (s : SpscA) (hpc : s.cpc = CPc.ack) :
      SpscStep msg N s { s with
        h := happend s.h SLoc.head ⟨s.j + 1, s.cv.relMsg SLoc.head ((s.h SLoc.head).length + 1)⟩,
        cv := s.cv.st SLoc.head ((s.h SLoc.head).length + 1), j := s.j + 1, cpc := CPc.poll }

/-- States reachable from boot under arbitrary interleavings of the two cores. -/
inductive SpscReach (msg : Nat → Prod Nat Nat) (N : Nat) : SpscA → Prop where
  | init : SpscReach msg N SpscA.init
  | step (s s' : SpscA) : SpscReach msg N s → SpscStep msg N s s' → SpscReach msg N s'

/-- Number of messages whose first word the producer has written. -/
def SpscA.kA (s : SpscA) : Nat := s.k + (if s.ppc = PPc.wB ∨ s.ppc = PPc.pub then 1 else 0)
/-- Number of messages whose second word the producer has written. -/
def SpscA.kB (s : SpscA) : Nat := s.k + (if s.ppc = PPc.pub then 1 else 0)

/-- Every thread and message view is bounded by the current history lengths. -/
def ViewsBounded (s : SpscA) : Prop :=
  ∀ l, s.pv.cur l ≤ (s.h l).length ∧ s.pv.rel l ≤ (s.h l).length ∧ s.cv.cur l ≤ (s.h l).length ∧
    s.cv.rel l ≤ (s.h l).length ∧ ∀ l' (x : Msg SLoc), x ∈ s.h l' → x.view l ≤ (s.h l).length

/-- Inductive invariant of the SPSC protocol on the release/acquire machine. -/
structure SpscInv (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) : Prop where
  tail_len : (s.h SLoc.tail).length = s.k
  tail_val : ∀ m, m < s.k → ∃ V, (s.h SLoc.tail)[m]? = some ⟨m + 1, V⟩ ∧
    ∀ m', m' ≤ m → s.gA m' ≤ V (SLoc.slotA (m' % N)) ∧ s.gB m' ≤ V (SLoc.slotB (m' % N))
  head_len : (s.h SLoc.head).length = s.j
  head_val : ∀ t, t < s.j → ((s.h SLoc.head)[t]?.map Msg.val) = some (t + 1)
  a_ok : ∀ m, m < s.kA → 1 ≤ s.gA m ∧ s.gA m ≤ (s.h (SLoc.slotA (m % N))).length ∧
    ((s.h (SLoc.slotA (m % N)))[s.gA m - 1]?.map Msg.val) = some (msg m).1
  a_last : ∀ m, m < s.kA → s.kA ≤ m + N → (s.h (SLoc.slotA (m % N))).length = s.gA m
  b_ok : ∀ m, m < s.kB → 1 ≤ s.gB m ∧ s.gB m ≤ (s.h (SLoc.slotB (m % N))).length ∧
    ((s.h (SLoc.slotB (m % N)))[s.gB m - 1]?.map Msg.val) = some (msg m).2
  b_last : ∀ m, m < s.kB → s.kB ≤ m + N → (s.h (SLoc.slotB (m % N))).length = s.gB m
  pcurA : ∀ sl, s.pv.cur (SLoc.slotA sl) = (s.h (SLoc.slotA sl)).length
  pcurB : ∀ sl, s.pv.cur (SLoc.slotB sl) = (s.h (SLoc.slotB sl)).length
  vb : ViewsBounded s
  hp_le : s.hp ≤ s.j
  hp_cur : s.hp ≤ s.pv.cur SLoc.head
  flow_chk : s.ppc = PPc.check → s.k ≤ s.hp + N
  flow_w : s.ppc ≠ PPc.check → s.k < s.hp + N
  cons : s.cpc ≠ CPc.poll → s.j < s.tl ∧ s.tl ≤ s.k ∧ s.gA s.j ≤ s.cv.cur (SLoc.slotA (s.j % N)) ∧
    s.gB s.j ≤ s.cv.cur (SLoc.slotB (s.j % N))
  cons_a : s.cpc = CPc.rB → s.a = (msg s.j).1
  out_ok : s.out = (List.range (s.j + (if s.cpc = CPc.ack then 1 else 0))).map msg

theorem len_happend {L : Type} [DecidableEq L] (h : Hist L) (l : L) (m : Msg L) (l' : L) : (happend h l m l').length =
    (h l').length + if l' = l then 1 else 0 := by
  by_cases e : l' = l; subst e; simp [happend_same]; simp [happend_other _ _ _ _ e, e]

theorem get_happend_lt {L : Type} [DecidableEq L] (h : Hist L) (l : L) (m : Msg L) (l' : L) (i : Nat)
    (hi : i < (h l').length) : (happend h l m l')[i]? = (h l')[i]? := by
  by_cases e : l' = l; subst e; rw [happend_same, List.getElem?_append_left hi]; rw [happend_other _ _ _ _ e]

theorem get_happend_new {L : Type} [DecidableEq L] (h : Hist L) (l : L) (m : Msg L) : (happend h l m l)[(h l).length]? =
    some m := by rw [happend_same, List.getElem?_concat_length]

theorem mem_happend {L : Type} [DecidableEq L] (h : Hist L) (l : L) (m : Msg L) (l' : L) (x : Msg L) : Membership.mem
    (happend h l m l') x <-> Membership.mem (h l') x \/ (l' = l /\ x = m) := by
  by_cases e : l' = l; subst e; simp [happend_same]; simp [happend_other _ _ _ _ e, e]

theorem valAt_happend {L : Type} [DecidableEq L] (h : Hist L) (l : L) (m : Msg L) (l' : L) (t : Nat)
    (ht : t <= (h l').length) : valAt (happend h l m) l' t = valAt h l' t := by
  cases t with
  | zero => rfl
  | succ t => simp only [valAt]; rw [get_happend_lt _ _ _ _ _ (by omega)]

theorem viewAt_happend {L : Type} [DecidableEq L] (h : Hist L) (l : L) (m : Msg L) (l' : L) (t : Nat)
    (ht : t <= (h l').length) : viewAt (happend h l m) l' t = viewAt h l' t := by
  cases t with
  | zero => rfl
  | succ t => simp only [viewAt]; rw [get_happend_lt _ _ _ _ _ (by omega)]

theorem spsc_inv_init (msg : Nat -> Prod Nat Nat) (N : Nat) : SpscInv msg N SpscA.init := by
  refine (.mk rfl ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _) (Nat.le_refl _) ?_ ?_ ?_ ?_ ?_)
  all_goals simp [SpscA.init, SpscA.kA, SpscA.kB, ViewsBounded, TView.zero]

theorem spsc_inv_pwA (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s)
    (hpc : s.ppc = PPc.wA) : SpscInv msg N { s with
        h := happend s.h (SLoc.slotA (s.k % N))
          ⟨(msg s.k).1, s.pv.plainMsg (SLoc.slotA (s.k % N)) ((s.h (SLoc.slotA (s.k % N))).length + 1)⟩,
        pv := s.pv.st (SLoc.slotA (s.k % N)) ((s.h (SLoc.slotA (s.k % N))).length + 1),
        gA := fupd s.gA s.k ((s.h (SLoc.slotA (s.k % N))).length + 1), ppc := PPc.wB } := by
  cases hi; rename_i tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB vb hp_le hp_cur flow_chk
      flow_w cons cons_a out_ok
  (have kA0 : s.kA = s.k := by simp [SpscA.kA, hpc]); have kB0 : s.kB = s.k := by simp [SpscA.kB, hpc]
  have fw := flow_w (by rw [hpc]; decide); generalize hA0 : SLoc.slotA (s.k % N) = A0 at *
  generalize ht0 : (s.h A0).length + 1 = t0; generalize hM : (.mk ((msg s.k).1) (s.pv.plainMsg A0 t0) : Msg SLoc) = M
  have lt : forall l, Ne l A0 -> (happend s.h A0 M l).length = (s.h l).length := by
    intro l hl; rw [happend_other _ _ _ _ hl]
  have lA0 : (happend s.h A0 M A0).length = t0 := by rw [len_happend]; simp; omega
  have tA : Ne SLoc.tail A0 := by rw [<- hA0]; exact SLoc.noConfusion
  have hA : Ne SLoc.head A0 := by rw [<- hA0]; exact SLoc.noConfusion
  have bA : forall x, Ne (SLoc.slotB x) A0 := by intro x; rw [<- hA0]; exact SLoc.noConfusion
  have gne : forall m, Ne m s.k -> fupd s.gA s.k t0 m = s.gA m := by intro m hm; simp [fupd, hm]
  have geq : fupd s.gA s.k t0 s.k = t0 := by simp [fupd]
  refine (.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp_le ?_ ?_ ?_ ?_ cons_a out_ok)
  dsimp only; rw [lt _ tA]; exact tail_len; intro m hm; dsimp only at hm |-
  have xq1738 := tail_val m (by omega); cases xq1738; rename_i V xq1739; cases xq1739; rename_i hV hV2
  refine (.intro V (.intro (by rw [happend_other _ _ _ _ tA]; exact hV) (fun m' hm' => ?_))); rw [gne m' (by omega)]
  exact hV2 m' hm'; dsimp only; rw [lt _ hA]; exact head_len
  intro t ht; dsimp only at ht |-; rw [happend_other _ _ _ _ hA]; exact head_val t ht; intro m hm
  (replace hm : m < s.k + 1 := by simpa [SpscA.kA] using hm); dsimp only; by_cases e : m = s.k; subst e
  rw [geq, hA0, lA0, ht0.symm, show (s.h A0).length + 1 - 1 = (s.h A0).length by omega, get_happend_new, <- hM]
  exact (.intro (by omega) (.intro (Nat.le_refl _) rfl)); rw [gne m e]
  have xq1740 := a_ok m (by rw [kA0]; omega); cases xq1740; rename_i g1 xq1741; cases xq1741; rename_i g2 g3
  refine (.intro g1 (.intro (Nat.le_trans g2 (happend_len _ _ _ _)) ?_))
  rw [get_happend_lt _ _ _ _ _ (by omega)]; exact g3; intro m hm hmN
  replace hm : m < s.k + 1 := by simpa [SpscA.kA] using hm
  (replace hmN : s.k + 1 <= m + N := by simpa [SpscA.kA] using hmN); dsimp only; by_cases e : m = s.k
  subst e; rw [geq, hA0, lA0]; rw [gne m e]
  have hne : Ne (SLoc.slotA (m % N)) A0 := by
    rw [<- hA0]; intro he; injection he with he; exact e (mod_eq_close m s.k N (by omega) (by omega) he)
  rw [lt _ hne]; exact a_last m (by omega) (by omega); intro m hm; replace hm : m < s.k := by simpa [SpscA.kB] using hm
  dsimp only; rw [happend_other _ _ _ _ (bA _)]; exact b_ok m (by omega); intro m hm hmN
  (replace hm : m < s.k := by simpa [SpscA.kB] using hm); replace hmN : s.k <= m + N := by simpa [SpscA.kB] using hmN
  dsimp only; rw [happend_other _ _ _ _ (bA _)]; exact b_last m (by omega) (by omega); intro sl; dsimp only [TView.st]
  by_cases e : SLoc.slotA sl = A0; rw [e, vset_same, lA0]; rw [vset_other _ _ _ _ e, lt _ e]; exact pcurA sl; intro sl
  dsimp only [TView.st]; rw [vset_other _ _ _ _ (bA sl), lt _ (bA sl)]; exact pcurB sl; intro l; dsimp only [TView.st]
  have xq1742 := vb l; cases xq1742; rename_i v1 xq1743; cases xq1743; rename_i v2 xq1744; cases xq1744; rename_i v3
      xq1745; cases xq1745; rename_i v4 v5
  have hl := happend_len s.h A0 l M; refine (.intro ?_ (.intro (by omega) (.intro (by omega) (.intro (by omega) ?_))))
  by_cases e : l = A0; subst e; simp only [vset_same, lA0, Nat.le_refl]; rw [vset_other _ _ _ _ e]; omega; intro l' x hx
  refine ((mem_happend _ _ _ _ _).mp hx).elim (fun hx => ?_) (fun xq1746 => xq1746.elim fun _ hxe => ?_)
  have := v5 l' x hx; omega; (have hMv : M.view = vset s.pv.rel A0 t0 := by rw [<- hM]; rfl); rw [hxe, hMv]
  by_cases e : l = A0; subst e; simp only [vset_same, lA0, Nat.le_refl]; rw [vset_other _ _ _ _ e]; omega
  dsimp only [TView.st]; rw [vset_other _ _ _ _ hA]; exact hp_cur; intro h; dsimp only at h; exact absurd h (by decide)
  intro _; exact fw; intro hc; dsimp only at hc |-
  have xq1747 := cons hc; cases xq1747; rename_i c1 xq1748; cases xq1748; rename_i c2 xq1749; cases xq1749; rename_i c3
      c4
  refine (.intro c1 (.intro c2 (.intro ?_ c4))); rw [gne _ (by omega)]; exact c3

theorem spsc_inv_pwB (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s)
    (hpc : s.ppc = PPc.wB) : SpscInv msg N { s with
        h := happend s.h (SLoc.slotB (s.k % N))
          ⟨(msg s.k).2, s.pv.plainMsg (SLoc.slotB (s.k % N)) ((s.h (SLoc.slotB (s.k % N))).length + 1)⟩,
        pv := s.pv.st (SLoc.slotB (s.k % N)) ((s.h (SLoc.slotB (s.k % N))).length + 1),
        gB := fupd s.gB s.k ((s.h (SLoc.slotB (s.k % N))).length + 1), ppc := PPc.pub } := by
  cases hi; rename_i tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB vb hp_le hp_cur flow_chk
      flow_w cons cons_a out_ok
  (have kA0 : s.kA = s.k + 1 := by simp [SpscA.kA, hpc]); have kB0 : s.kB = s.k := by simp [SpscA.kB, hpc]
  have fw := flow_w (by rw [hpc]; decide); generalize hB0 : SLoc.slotB (s.k % N) = B0 at *
  generalize ht0 : (s.h B0).length + 1 = t0; generalize hM : (.mk ((msg s.k).2) (s.pv.plainMsg B0 t0) : Msg SLoc) = M
  have lt : forall l, Ne l B0 -> (happend s.h B0 M l).length = (s.h l).length := by
    intro l hl; rw [happend_other _ _ _ _ hl]
  have lB0 : (happend s.h B0 M B0).length = t0 := by rw [len_happend]; simp; omega
  have tB : Ne SLoc.tail B0 := by rw [<- hB0]; exact SLoc.noConfusion
  have hB : Ne SLoc.head B0 := by rw [<- hB0]; exact SLoc.noConfusion
  have aB : forall x, Ne (SLoc.slotA x) B0 := by intro x; rw [<- hB0]; exact SLoc.noConfusion
  have gne : forall m, Ne m s.k -> fupd s.gB s.k t0 m = s.gB m := by intro m hm; simp [fupd, hm]
  have geq : fupd s.gB s.k t0 s.k = t0 := by simp [fupd]
  refine (.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp_le ?_ ?_ ?_ ?_ cons_a out_ok)
  dsimp only; rw [lt _ tB]; exact tail_len; intro m hm; dsimp only at hm |-
  have xq1750 := tail_val m (by omega); cases xq1750; rename_i V xq1751; cases xq1751; rename_i hV hV2
  refine (.intro V (.intro (by rw [happend_other _ _ _ _ tB]; exact hV) (fun m' hm' => ?_))); rw [gne m' (by omega)]
  exact hV2 m' hm'; dsimp only; rw [lt _ hB]; exact head_len
  intro t ht; dsimp only at ht |-; rw [happend_other _ _ _ _ hB]; exact head_val t ht; intro m hm
  (replace hm : m < s.k + 1 := by simpa [SpscA.kA] using hm); dsimp only; rw [happend_other _ _ _ _ (aB _)]
  exact a_ok m (by omega); intro m hm hmN; replace hm : m < s.k + 1 := by simpa [SpscA.kA] using hm
  (replace hmN : s.k + 1 <= m + N := by simpa [SpscA.kA] using hmN); dsimp only; rw [happend_other _ _ _ _ (aB _)]
  exact a_last m (by omega) (by omega); intro m hm; replace hm : m < s.k + 1 := by simpa [SpscA.kB] using hm
  dsimp only; by_cases e : m = s.k; subst e
  rw [geq, hB0, lB0, ht0.symm, show (s.h B0).length + 1 - 1 = (s.h B0).length by omega, get_happend_new, <- hM]
  exact (.intro (by omega) (.intro (Nat.le_refl _) rfl)); rw [gne m e]
  have xq1752 := b_ok m (by rw [kB0]; omega); cases xq1752; rename_i g1 xq1753; cases xq1753; rename_i g2 g3
  refine (.intro g1 (.intro (Nat.le_trans g2 (happend_len _ _ _ _)) ?_))
  rw [get_happend_lt _ _ _ _ _ (by omega)]; exact g3; intro m hm hmN
  replace hm : m < s.k + 1 := by simpa [SpscA.kB] using hm
  (replace hmN : s.k + 1 <= m + N := by simpa [SpscA.kB] using hmN); dsimp only; by_cases e : m = s.k
  subst e; rw [geq, hB0, lB0]; rw [gne m e]
  have hne : Ne (SLoc.slotB (m % N)) B0 := by
    rw [<- hB0]; intro he; injection he with he; exact e (mod_eq_close m s.k N (by omega) (by omega) he)
  rw [lt _ hne]; exact b_last m (by omega) (by omega); intro sl; dsimp only [TView.st]
  rw [vset_other _ _ _ _ (aB sl), lt _ (aB sl)]; exact pcurA sl; intro sl; dsimp only [TView.st]
  by_cases e : SLoc.slotB sl = B0; rw [e, vset_same, lB0]; rw [vset_other _ _ _ _ e, lt _ e]; exact pcurB sl; intro l
  dsimp only [TView.st]
  have xq1754 := vb l; cases xq1754; rename_i v1 xq1755; cases xq1755; rename_i v2 xq1756; cases xq1756; rename_i v3
      xq1757; cases xq1757; rename_i v4 v5
  have hl := happend_len s.h B0 l M; refine (.intro ?_ (.intro (by omega) (.intro (by omega) (.intro (by omega) ?_))))
  by_cases e : l = B0; subst e; simp only [vset_same, lB0, Nat.le_refl]; rw [vset_other _ _ _ _ e]; omega; intro l' x hx
  refine ((mem_happend _ _ _ _ _).mp hx).elim (fun hx => ?_) (fun xq1758 => xq1758.elim fun _ hxe => ?_)
  have := v5 l' x hx; omega; (have hMv : M.view = vset s.pv.rel B0 t0 := by rw [<- hM]; rfl); rw [hxe, hMv]
  by_cases e : l = B0; subst e; simp only [vset_same, lB0, Nat.le_refl]; rw [vset_other _ _ _ _ e]; omega
  dsimp only [TView.st]; rw [vset_other _ _ _ _ hB]; exact hp_cur; intro h; dsimp only at h; exact absurd h (by decide)
  intro _; exact fw; intro hc; dsimp only at hc |-
  have xq1759 := cons hc; cases xq1759; rename_i c1 xq1760; cases xq1760; rename_i c2 xq1761; cases xq1761; rename_i c3
      c4
  refine (.intro c1 (.intro c2 (.intro c3 ?_))); rw [gne _ (by omega)]; exact c4

theorem viewAt_le (s : SpscA) (vb : ViewsBounded s) (l' : SLoc) (t : Nat) (l : SLoc) : viewAt s.h l' t l <=
    (s.h l).length := by
  cases t with
  | zero => simp [viewAt]
  | succ t =>
    simp only [viewAt]; cases e : (s.h l')[t]? with
    | none => simp
    | some x => simp only [Option.map_some, Option.getD_some]; exact (vb l).2.2.2.2 l' x (List.mem_of_getElem? e)

theorem head_valAt (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s) (t : Nat)
    (ht : t <= (s.h SLoc.head).length) : valAt s.h SLoc.head t = t := by
  cases t with
  | zero => rfl
  | succ t => simp only [valAt]; rw [hi.head_val t (by rw [<- hi.head_len]; omega)]; rfl

theorem tail_valAt (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s) (t : Nat)
    (ht : t <= (s.h SLoc.tail).length) : valAt s.h SLoc.tail t = t := by
  cases t with
  | zero => rfl
  | succ t =>
    (have xq1762 := hi.tail_val t (by rw [<- hi.tail_len]; omega); cases xq1762; rename_i V xq1763; cases xq1763;
        rename_i hV _); simp only [valAt, hV]; rfl

theorem kA_le (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s) : s.kA <= s.hp + N /\ s.kB <=
    s.hp + N /\ s.k <= s.kB /\ s.kB <= s.kA := by
  unfold SpscA.kA SpscA.kB; (cases e : s.ppc); have := hi.flow_chk e; simp; omega
  all_goals (have := hi.flow_w (by rw [e]; decide); simp; omega)

theorem spsc_inv_ppub (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s)
    (hpc : s.ppc = PPc.pub) : SpscInv msg N { s with
        h := happend s.h SLoc.tail ⟨s.k + 1, s.pv.relMsg SLoc.tail ((s.h SLoc.tail).length + 1)⟩,
        pv := s.pv.st SLoc.tail ((s.h SLoc.tail).length + 1), k := s.k + 1, ppc := PPc.check } := by
  (have kA0 : s.kA = s.k + 1 := by simp [SpscA.kA, hpc]); have kB0 : s.kB = s.k + 1 := by simp [SpscA.kB, hpc]
  cases hi; rename_i tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB vb hp_le hp_cur flow_chk
      flow_w cons cons_a out_ok
  have fw := flow_w (by rw [hpc]; decide); generalize ht0 : (s.h SLoc.tail).length + 1 = t0
  generalize hM : (.mk (s.k + 1) (s.pv.relMsg SLoc.tail t0) : Msg SLoc) = M
  have lt : forall l, Ne l SLoc.tail -> (happend s.h SLoc.tail M l).length = (s.h l).length := by
    intro l hl; rw [happend_other _ _ _ _ hl]
  have lT : (happend s.h SLoc.tail M SLoc.tail).length = t0 := by rw [len_happend]; simp; omega
  have hT : Ne SLoc.head SLoc.tail := SLoc.noConfusion
  have aT : forall x, Ne (SLoc.slotA x) SLoc.tail := fun x => SLoc.noConfusion
  have bT : forall x, Ne (SLoc.slotB x) SLoc.tail := fun x => SLoc.noConfusion
  refine (.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp_le ?_ ?_ ?_ ?_ cons_a out_ok); dsimp only; rw [lT]; omega; intro m hm
  dsimp only at hm |-; by_cases e : m = s.k; subst e; refine (.intro M.view (.intro ?_ (fun m' hm' => ?_)))
  have e2 : (happend s.h SLoc.tail M SLoc.tail)[s.k]? = some M := by rw [<- tail_len]; exact get_happend_new _ _ _
  rw [e2, <- hM]; have hMv : M.view = vset s.pv.cur SLoc.tail t0 := by rw [<- hM]; rfl
  rw [hMv, vset_other _ _ _ _ (aT _), vset_other _ _ _ _ (bT _), pcurA, pcurB]
  exact (.intro ((a_ok m' (by omega)).2.1) ((b_ok m' (by omega)).2.1))
  have xq1764 := tail_val m (by omega); cases xq1764; rename_i V xq1765; cases xq1765; rename_i hV hV2
  exact (.intro V (.intro (by rw [get_happend_lt _ _ _ _ _ (by omega)]; exact hV) hV2))
  dsimp only; rw [lt _ hT]; exact head_len
  intro t ht; dsimp only at ht |-; rw [happend_other _ _ _ _ hT]; exact head_val t ht; intro m hm
  replace hm : m < s.k + 1 := by simpa [SpscA.kA] using hm
  dsimp only; rw [happend_other _ _ _ _ (aT _)]; exact a_ok m (by omega); intro m hm hmN
  replace hm : m < s.k + 1 := by simpa [SpscA.kA] using hm
  replace hmN : s.k + 1 <= m + N := by simpa [SpscA.kA] using hmN
  dsimp only; rw [happend_other _ _ _ _ (aT _)]; exact a_last m (by omega) (by omega); intro m hm
  replace hm : m < s.k + 1 := by simpa [SpscA.kB] using hm
  dsimp only; rw [happend_other _ _ _ _ (bT _)]; exact b_ok m (by omega); intro m hm hmN
  replace hm : m < s.k + 1 := by simpa [SpscA.kB] using hm
  replace hmN : s.k + 1 <= m + N := by simpa [SpscA.kB] using hmN
  dsimp only; rw [happend_other _ _ _ _ (bT _)]; exact b_last m (by omega) (by omega)
  intro sl; dsimp only [TView.st]; rw [vset_other _ _ _ _ (aT sl), lt _ (aT sl)]; exact pcurA sl
  intro sl; dsimp only [TView.st]; rw [vset_other _ _ _ _ (bT sl), lt _ (bT sl)]; exact pcurB sl; intro l
  dsimp only [TView.st]
  have xq1766 := vb l; cases xq1766; rename_i v1 xq1767; cases xq1767; rename_i v2 xq1768; cases xq1768; rename_i v3
      xq1769; cases xq1769; rename_i v4 v5
  have hl := happend_len s.h SLoc.tail l M
  refine (.intro ?_ (.intro (by omega) (.intro (by omega) (.intro (by omega) ?_)))); by_cases e : l = SLoc.tail
  subst e; simp only [vset_same, lT, Nat.le_refl]; rw [vset_other _ _ _ _ e]; omega; intro l' x hx
  refine ((mem_happend _ _ _ _ _).mp hx).elim (fun hx => ?_) (fun xq1770 => xq1770.elim fun _ hxe => ?_)
  have := v5 l' x hx; omega; (have hMv : M.view = vset s.pv.cur SLoc.tail t0 := by rw [<- hM]; rfl); rw [hxe, hMv]
  by_cases e : l = SLoc.tail; subst e; simp only [vset_same, lT, Nat.le_refl]; rw [vset_other _ _ _ _ e]; omega
  dsimp only [TView.st]; rw [vset_other _ _ _ _ hT]; exact hp_cur; intro _; dsimp only; omega
  intro h; dsimp only at h; exact absurd rfl h; intro hc; dsimp only at hc |-
  have xq1771 := cons hc; cases xq1771; rename_i c1 xq1772; cases xq1772; rename_i c2 xq1773; cases xq1773; rename_i c3
      c4
  exact (.intro c1 (.intro (by omega) (.intro c3 c4)))

theorem spsc_inv_pcheck (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s) (t : Nat)
    (hpc : s.ppc = PPc.check) (hr : Readable s.h s.pv SLoc.head t) : SpscInv msg N { s with
        pv := s.pv.ldAcq s.h SLoc.head t, hp := valAt s.h SLoc.head t,
        ppc := if s.k < valAt s.h SLoc.head t + N then PPc.wA else PPc.check } := by
  have hv := head_valAt msg N s hi t hr.2; have hfc := hi.flow_chk hpc; have kA0 : s.kA = s.k := by simp [SpscA.kA, hpc]
  have kB0 : s.kB = s.k := by simp [SpscA.kB, hpc]
  cases hi; rename_i tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB vb hp_le hp_cur flow_chk
      flow_w cons cons_a out_ok
  rw [hv]; have hr2 := hr.2; have hr1 := hr.1
  have curA : forall sl, (s.pv.ldAcq s.h SLoc.head t).cur (SLoc.slotA sl) = (s.h (SLoc.slotA sl)).length := by
    intro sl
    simp only [TView.ldAcq, vjoin_apply, vset_other _ _ _ _ (show Ne (SLoc.slotA sl) SLoc.head from SLoc.noConfusion)]
    have := viewAt_le s vb SLoc.head t (SLoc.slotA sl); rw [pcurA]; omega
  have curB : forall sl, (s.pv.ldAcq s.h SLoc.head t).cur (SLoc.slotB sl) = (s.h (SLoc.slotB sl)).length := by
    intro sl
    simp only [TView.ldAcq, vjoin_apply, vset_other _ _ _ _ (show Ne (SLoc.slotB sl) SLoc.head from SLoc.noConfusion)]
    have := viewAt_le s vb SLoc.head t (SLoc.slotB sl); rw [pcurB]; omega
  have vb' : ViewsBounded { s with pv := s.pv.ldAcq s.h SLoc.head t } := by
    intro l
    have xq1774 := vb l; cases xq1774; rename_i v1 xq1775; cases xq1775; rename_i v2 xq1776; cases xq1776; rename_i v3
        xq1777; cases xq1777; rename_i v4 v5
    refine (.intro ?_ (.intro v2 (.intro v3 (.intro v4 v5)))); simp only [TView.ldAcq, vjoin_apply]
    have := viewAt_le s vb SLoc.head t l; by_cases e : l = SLoc.head; subst e; rw [vset_same]; omega
    rw [vset_other _ _ _ _ e]; omega
  have hcur : t <= (s.pv.ldAcq s.h SLoc.head t).cur SLoc.head := by
    simp only [TView.ldAcq, vjoin_apply, vset_same]; omega
  by_cases hc : s.k < t + N; simp only [hc, reduceIte]
  refine (.mk tail_len tail_val head_len head_val ?_ ?_ ?_ ?_ curA curB vb' (by dsimp only; omega) hcur ?_ ?_ cons
      cons_a out_ok)
  (intro m hm; replace hm : m < s.k := by simpa [SpscA.kA] using hm); exact a_ok m (by omega)
  intro m hm hmN; replace hm : m < s.k := by simpa [SpscA.kA] using hm
  (replace hmN : s.k <= m + N := by simpa [SpscA.kA] using hmN); exact a_last m (by omega) (by omega)
  (intro m hm; replace hm : m < s.k := by simpa [SpscA.kB] using hm); exact b_ok m (by omega)
  intro m hm hmN; replace hm : m < s.k := by simpa [SpscA.kB] using hm
  (replace hmN : s.k <= m + N := by simpa [SpscA.kB] using hmN); exact b_last m (by omega) (by omega)
  intro h; dsimp only at h; exact absurd h (by decide); intro _; dsimp only; exact hc; simp only [hc, reduceIte]
  refine (.mk tail_len tail_val head_len head_val ?_ ?_ ?_ ?_ curA curB vb' (by dsimp only; omega) hcur ?_ ?_ cons
      cons_a out_ok)
  (intro m hm; replace hm : m < s.k := by simpa [SpscA.kA] using hm); exact a_ok m (by omega)
  intro m hm hmN; replace hm : m < s.k := by simpa [SpscA.kA] using hm
  (replace hmN : s.k <= m + N := by simpa [SpscA.kA] using hmN); exact a_last m (by omega) (by omega)
  (intro m hm; replace hm : m < s.k := by simpa [SpscA.kB] using hm); exact b_ok m (by omega)
  intro m hm hmN; replace hm : m < s.k := by simpa [SpscA.kB] using hm
  (replace hmN : s.k <= m + N := by simpa [SpscA.kB] using hmN); exact b_last m (by omega) (by omega)
  intro _; dsimp only; have := hr.1; omega; intro h; exact absurd rfl h

theorem spsc_inv_cpoll (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s) (t : Nat)
    (hpc : s.cpc = CPc.poll) (hr : Readable s.h s.cv SLoc.tail t) : SpscInv msg N { s with
        cv := s.cv.ldAcq s.h SLoc.tail t, tl := valAt s.h SLoc.tail t,
        cpc := if s.j < valAt s.h SLoc.tail t then CPc.rA else CPc.poll } := by
  have hv := tail_valAt msg N s hi t hr.2
  cases hi; rename_i tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB vb hp_le hp_cur flow_chk
      flow_w cons cons_a out_ok
  rw [hv]; have hr2 := hr.2
  refine (.mk tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB ?_ hp_le hp_cur flow_chk flow_w ?_
      ?_ ?_)
  intro l
  have xq1778 := vb l; cases xq1778; rename_i v1 xq1779; cases xq1779; rename_i v2 xq1780; cases xq1780; rename_i v3
      xq1781; cases xq1781; rename_i v4 v5
  refine (.intro v1 (.intro v2 (.intro ?_ (.intro v4 v5)))); simp only [TView.ldAcq, vjoin_apply]
  have := viewAt_le s vb SLoc.tail t l; by_cases e : l = SLoc.tail; subst e; rw [vset_same]; omega
  rw [vset_other _ _ _ _ e]; omega; intro hc; dsimp only at hc |-; split at hc; rename_i hjt; cases t with
  | zero => omega
  | succ t =>
    have xq1782 := tail_val t (by omega); cases xq1782; rename_i V xq1783; cases xq1783; rename_i hV hV2
    have hvw : viewAt s.h SLoc.tail (t + 1) = V := by simp only [viewAt, hV]; rfl
    refine (.intro hjt (.intro (by omega) (.intro ?_ ?_)))
    simp only [TView.ldAcq, vjoin_apply, hvw, vset_other _ _ _ _ (show Ne (SLoc.slotA (s.j % N)) SLoc.tail from
        SLoc.noConfusion)]
    have := (hV2 s.j (by omega)).1; omega
    simp only [TView.ldAcq, vjoin_apply, hvw, vset_other _ _ _ _ (show Ne (SLoc.slotB (s.j % N)) SLoc.tail from
        SLoc.noConfusion)]
    have := (hV2 s.j (by omega)).2; omega
  exact absurd rfl hc; intro h; dsimp only at h; split at h <;> exact absurd h (by decide); dsimp only; rw [out_ok, hpc]
  (have e : (if (if s.j < t then CPc.rA else CPc.poll) = CPc.ack then 1 else 0) = 0 := by split <;> rfl); rw [e]; rfl

theorem spsc_inv_crA (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s) (t : Nat)
    (hpc : s.cpc = CPc.rA) (hr : Readable s.h s.cv (SLoc.slotA (s.j % N)) t) : SpscInv msg N { s with
        cv := s.cv.ldPlain s.h (SLoc.slotA (s.j % N)) t,
        a := valAt s.h (SLoc.slotA (s.j % N)) t, cpc := CPc.rB } := by
  have hk := kA_le msg N s hi
  cases hi; rename_i tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB vb hp_le hp_cur flow_chk
      flow_w cons cons_a out_ok
  have xq1784 := cons (by rw [hpc]; decide); cases xq1784; rename_i c1 xq1785; cases xq1785; rename_i c2 xq1786; cases
      xq1786; rename_i c3 c4
  have hr1 := hr.1; have hr2 := hr.2; have hlast := a_last s.j (by omega) (by omega)
  have xq1787 := a_ok s.j (by omega); cases xq1787; rename_i g1 xq1788; cases xq1788; rename_i g2 g3
  have ht : t = s.gA s.j := by omega
  refine (.mk tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB ?_ hp_le hp_cur flow_chk flow_w ?_
      ?_ ?_)
  intro l
  have xq1789 := vb l; cases xq1789; rename_i v1 xq1790; cases xq1790; rename_i v2 xq1791; cases xq1791; rename_i v3
      xq1792; cases xq1792; rename_i v4 v5
  refine (.intro v1 (.intro v2 (.intro ?_ (.intro v4 v5)))); simp only [TView.ldPlain]
  by_cases e : l = SLoc.slotA (s.j % N); subst e; rw [vset_same]; omega; rw [vset_other _ _ _ _ e]; exact v3; intro _
  dsimp only; refine (.intro c1 (.intro c2 (.intro ?_ ?_))); simp only [TView.ldPlain, vset_same]; omega
  simp only [TView.ldPlain]
  rw [vset_other _ _ _ _ (show Ne (SLoc.slotB (s.j % N)) (SLoc.slotA (s.j % N)) from SLoc.noConfusion)]; exact c4
  intro _; dsimp only; rw [ht]; cases hgj : s.gA s.j with
  | zero => omega
  | succ g =>
    rw [hgj] at g3; simp only [valAt]; simp only [Nat.add_sub_cancel] at g3
    cases e : (s.h (SLoc.slotA (s.j % N)))[g]? with
    | none => rw [e] at g3; simp at g3
    | some x => rw [e] at g3; simp only [Option.map_some, Option.some.injEq] at g3; simp [g3]
  dsimp only; rw [out_ok, hpc]; rfl

theorem spsc_inv_crB (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s) (t : Nat)
    (hpc : s.cpc = CPc.rB) (hr : Readable s.h s.cv (SLoc.slotB (s.j % N)) t) : SpscInv msg N { s with
        cv := s.cv.ldPlain s.h (SLoc.slotB (s.j % N)) t,
        out := s.out ++ [(s.a, valAt s.h (SLoc.slotB (s.j % N)) t)], cpc := CPc.ack } := by
  have hk := kA_le msg N s hi
  cases hi; rename_i tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB vb hp_le hp_cur flow_chk
      flow_w cons cons_a out_ok
  have xq1793 := cons (by rw [hpc]; decide); cases xq1793; rename_i c1 xq1794; cases xq1794; rename_i c2 xq1795; cases
      xq1795; rename_i c3 c4
  have hr1 := hr.1; have hr2 := hr.2; have hlast := b_last s.j (by omega) (by omega)
  have xq1796 := b_ok s.j (by omega); cases xq1796; rename_i g1 xq1797; cases xq1797; rename_i g2 g3
  have ht : t = s.gB s.j := by omega
  have hb : valAt s.h (SLoc.slotB (s.j % N)) t = (msg s.j).2 := by
    rw [ht]; cases hgj : s.gB s.j with
    | zero => omega
    | succ g =>
      rw [hgj] at g3; simp only [valAt]; simp only [Nat.add_sub_cancel] at g3
      cases e : (s.h (SLoc.slotB (s.j % N)))[g]? with
      | none => rw [e] at g3; simp at g3
      | some x => rw [e] at g3; simp only [Option.map_some, Option.some.injEq] at g3; simp [g3]
  refine (.mk tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB ?_ hp_le hp_cur flow_chk flow_w ?_
      ?_ ?_)
  intro l
  have xq1798 := vb l; cases xq1798; rename_i v1 xq1799; cases xq1799; rename_i v2 xq1800; cases xq1800; rename_i v3
      xq1801; cases xq1801; rename_i v4 v5
  refine (.intro v1 (.intro v2 (.intro ?_ (.intro v4 v5)))); simp only [TView.ldPlain]
  by_cases e : l = SLoc.slotB (s.j % N); subst e; rw [vset_same]; omega; rw [vset_other _ _ _ _ e]; exact v3; intro _
  dsimp only; refine (.intro c1 (.intro c2 (.intro ?_ ?_))); simp only [TView.ldPlain]
  rw [vset_other _ _ _ _ (show Ne (SLoc.slotA (s.j % N)) (SLoc.slotB (s.j % N)) from SLoc.noConfusion)]; exact c3
  simp only [TView.ldPlain, vset_same]; omega; intro h; dsimp only at h; exact absurd h (by decide); dsimp only
  rw [out_ok, hpc, hb, cons_a hpc]
  simp only [show (CPc.rB = CPc.ack) = False from
      by simp, ite_false, ite_true, Nat.add_zero, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem spsc_inv_cack (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscA) (hi : SpscInv msg N s)
    (hpc : s.cpc = CPc.ack) : SpscInv msg N { s with
        h := happend s.h SLoc.head ⟨s.j + 1, s.cv.relMsg SLoc.head ((s.h SLoc.head).length + 1)⟩,
        cv := s.cv.st SLoc.head ((s.h SLoc.head).length + 1), j := s.j + 1, cpc := CPc.poll } := by
  cases hi; rename_i tail_len tail_val head_len head_val a_ok a_last b_ok b_last pcurA pcurB vb hp_le hp_cur flow_chk
      flow_w cons cons_a out_ok
  generalize ht0 : (s.h SLoc.head).length + 1 = t0
  generalize hM : (.mk (s.j + 1) (s.cv.relMsg SLoc.head t0) : Msg SLoc) = M
  have lt : forall l, Ne l SLoc.head -> (happend s.h SLoc.head M l).length = (s.h l).length := by
    intro l hl; rw [happend_other _ _ _ _ hl]
  have lH : (happend s.h SLoc.head M SLoc.head).length = t0 := by rw [len_happend]; simp; omega
  have tH : Ne SLoc.tail SLoc.head := SLoc.noConfusion
  have aH : forall x, Ne (SLoc.slotA x) SLoc.head := fun x => SLoc.noConfusion
  have bH : forall x, Ne (SLoc.slotB x) SLoc.head := fun x => SLoc.noConfusion
  refine (.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp_cur flow_chk flow_w ?_ ?_ ?_)
  dsimp only; rw [lt _ tH]; exact tail_len; intro m hm; dsimp only at hm |-
  have xq1802 := tail_val m hm; cases xq1802; rename_i V xq1803; cases xq1803; rename_i hV hV2
  exact (.intro V (.intro (by rw [happend_other _ _ _ _ tH]; exact hV) hV2)); dsimp only; rw [lH]; omega; intro t ht
  dsimp only at ht |-; by_cases e : t = s.j; rw [e]
  have e2 : (happend s.h SLoc.head M SLoc.head)[s.j]? = some M := by rw [<- head_len]; exact get_happend_new _ _ _
  rw [e2, <- hM]; rfl; rw [get_happend_lt _ _ _ _ _ (by omega)]; exact head_val t (by omega)
  intro m hm; dsimp only; rw [happend_other _ _ _ _ (aH _)]; exact a_ok m hm
  intro m hm hmN; dsimp only; rw [happend_other _ _ _ _ (aH _)]; exact a_last m hm hmN
  intro m hm; dsimp only; rw [happend_other _ _ _ _ (bH _)]; exact b_ok m hm
  intro m hm hmN; dsimp only; rw [happend_other _ _ _ _ (bH _)]; exact b_last m hm hmN
  intro sl; dsimp only; rw [lt _ (aH sl)]; exact pcurA sl; intro sl; dsimp only; rw [lt _ (bH sl)]; exact pcurB sl
  intro l; dsimp only [TView.st]
  have xq1804 := vb l; cases xq1804; rename_i v1 xq1805; cases xq1805; rename_i v2 xq1806; cases xq1806; rename_i v3
      xq1807; cases xq1807; rename_i v4 v5
  have hl := happend_len s.h SLoc.head l M
  refine (.intro (by omega) (.intro (by omega) (.intro ?_ (.intro (by omega) ?_)))); by_cases e : l = SLoc.head
  subst e; simp only [vset_same, lH, Nat.le_refl]; rw [vset_other _ _ _ _ e]; omega; intro l' x hx
  refine ((mem_happend _ _ _ _ _).mp hx).elim (fun hx => ?_) (fun xq1808 => xq1808.elim fun _ hxe => ?_)
  have := v5 l' x hx; omega; (have hMv : M.view = vset s.cv.cur SLoc.head t0 := by rw [<- hM]; rfl); rw [hxe, hMv]
  by_cases e : l = SLoc.head; subst e; simp only [vset_same, lH, Nat.le_refl]; rw [vset_other _ _ _ _ e]; omega
  dsimp only; omega; intro h; exact absurd rfl h; intro h; dsimp only at h; exact absurd h (by decide)
  dsimp only; rw [out_ok, hpc]; rfl

theorem spsc_inv_step (msg : Nat -> Prod Nat Nat) (N : Nat) (s s' : SpscA) (hi : SpscInv msg N s)
    (hs : SpscStep msg N s s') : SpscInv msg N s' := by
  cases hs with
  | pcheck t hpc hr => exact spsc_inv_pcheck msg N s hi t hpc hr
  | pwA hpc => exact spsc_inv_pwA msg N s hi hpc
  | pwB hpc => exact spsc_inv_pwB msg N s hi hpc
  | ppub hpc => exact spsc_inv_ppub msg N s hi hpc
  | cpoll t hpc hr => exact spsc_inv_cpoll msg N s hi t hpc hr
  | crA t hpc hr => exact spsc_inv_crA msg N s hi t hpc hr
  | crB t hpc hr => exact spsc_inv_crB msg N s hi t hpc hr
  | cack hpc => exact spsc_inv_cack msg N s hi hpc

theorem spsc_reach_inv (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscA) (h : SpscReach msg N s) : SpscInv msg N s := by
  induction h with
  | init => exact spsc_inv_init msg N
  | step s s' _ hs ih => exact spsc_inv_step msg N s s' ih hs

/-- **Lock-free SPSC IPC ring linearizability on ARMv8 release/acquire.** Under every interleaving of the
producer (core 0) and consumer (core 1) and every choice of stale-but-coherent read, the consumer delivers
exactly the published descriptor stream in order with both words of each descriptor from the same message
(zero torn reads), and the producer only writes a slot once the descriptor `N` positions earlier has been
fully consumed (zero overwrite of unread slots). -/
theorem arm_spsc_ring_linearizable (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscA) (h : SpscReach msg N s) : s.out =
    (List.range s.out.length).map msg /\ ((s.ppc = PPc.wA \/ s.ppc = PPc.wB) -> s.k < s.j + N) /\
    (s.cpc = CPc.rA \/ s.cpc = CPc.rB -> s.j < s.k) := by
  have hi := spsc_reach_inv msg N s h; refine (.intro ?_ (.intro ?_ ?_)); rw [hi.out_ok]; simp; intro hw
  have := hi.flow_w (by rcases hw with hw | hw <;> rw [hw] <;> decide); have := hi.hp_le; omega; intro hc
  have xq1809 := hi.cons (by rcases hc with hc | hc <;> rw [hc] <;> decide); cases xq1809; rename_i c1 xq1810; cases
      xq1810; rename_i c2 _
  omega

/-! ## 3. Multi-vCPU TLB shootdown on ARMv8 release/acquire -/

/-- Shootdown locations. `pte` holds the invalidation flag of the victim mapping (`0` = present, pointing at the
old frame; `1` = cleared), `addr` the published virtual page (`1` = the victim page), `seq` the shootdown
sequence number, and `ack i` the acknowledgement of AP `i`. -/
inductive TLoc where
  | pte
  | epoch
  | addr
  | seq
  | ack (i : Nat)
  deriving DecidableEq

/-- BSP (core 0) program counter. -/
inductive BPc where
  | spte | sep | saddr | fence | sseq | wait (i : Nat) | done
  deriving DecidableEq

/-- AP program counter. -/
inductive APc where
  | poll | fence | raddr | inv | fence2 | sack | done
  deriving DecidableEq

/-- Shootdown state over `n` remote APs; `tlb i` means AP `i` still caches the old translation. -/
structure TlbA where
  h : Hist TLoc
  bv : TView TLoc
  bpc : BPc
  apc : Nat → APc
  av : Nat → TView TLoc
  va : Nat → Nat
  tlb : Nat → Bool

/-- Boot: the victim mapping is present and every AP may already cache it. -/
def TlbA.init : TlbA := ⟨fun _ => [], TView.zero, BPc.spte, fun _ => APc.poll, fun _ => TView.zero, fun _ => 0,
  fun _ => true⟩

/-- Point update of a per-AP field. -/
def pupd {A : Type} (f : Nat → A) (i : Nat) (v : A) : Nat → A := fun x => if x = i then v else f x

/-- BSP plain store of value `1` to `l`. -/
def TlbA.bstore (s : TlbA) (l : TLoc) (pc : BPc) : TlbA :=
  { s with
    h := happend s.h l ⟨1, s.bv.plainMsg l ((s.h l).length + 1)⟩
    bv := s.bv.st l ((s.h l).length + 1)
    bpc := pc }

/-- One step of the BSP, one AP, or one AP's hardware page-table walker. `bspFence` is the BSP's
`dmb osh` (release) before publishing `seq`; `apFence` is the AP's `dmb oshld` (acquire) after reading it. -/
inductive TlbStep (bspFence apFence : Bool) (n : Nat) : TlbA → TlbA → Prop where
  | bpte (s : TlbA) (h : s.bpc = BPc.spte) : TlbStep bspFence apFence n s (s.bstore TLoc.pte BPc.sep)
  | bep (s : TlbA) (h : s.bpc = BPc.sep) : TlbStep bspFence apFence n s (s.bstore TLoc.epoch BPc.saddr)
  | baddr (s : TlbA) (h : s.bpc = BPc.saddr) : TlbStep bspFence apFence n s (s.bstore TLoc.addr BPc.fence)
  | bfence (s : TlbA) (h : s.bpc = BPc.fence) :
      TlbStep bspFence apFence n s { s with bv := if bspFence then s.bv.fenceFull else s.bv, bpc := BPc.sseq }
  | bseq (s : TlbA) (h : s.bpc = BPc.sseq) : TlbStep bspFence apFence n s (s.bstore TLoc.seq (BPc.wait 0))
  | bwait (s : TlbA) (i t : Nat) (h : s.bpc = BPc.wait i) (hi : i < n) (hr : Readable s.h s.bv (TLoc.ack i) t) :
      TlbStep bspFence apFence n s { s with
        bv := s.bv.ldAcq s.h (TLoc.ack i) t,
        bpc := if valAt s.h (TLoc.ack i) t = 1 then BPc.wait (i + 1) else BPc.wait i }
  | bdone (s : TlbA) (h : s.bpc = BPc.wait n) : TlbStep bspFence apFence n s { s with bpc := BPc.done }
  | apoll (s : TlbA) (i t : Nat) (hi : i < n) (h : s.apc i = APc.poll) (hr : Readable s.h (s.av i) TLoc.seq t) :
      TlbStep bspFence apFence n s { s with
        av := pupd s.av i ((s.av i).ldPlain s.h TLoc.seq t),
        apc := pupd s.apc i (if valAt s.h TLoc.seq t = 1 then APc.fence else APc.poll) }
  | afence (s : TlbA) (i : Nat) (hi : i < n) (h : s.apc i = APc.fence) :
      TlbStep bspFence apFence n s { s with
        av := pupd s.av i (if apFence then (s.av i).fenceAcq else s.av i), apc := pupd s.apc i APc.raddr }
  | araddr (s : TlbA) (i t : Nat) (hi : i < n) (h : s.apc i = APc.raddr) (hr : Readable s.h (s.av i) TLoc.addr t) :
      TlbStep bspFence apFence n s { s with
        av := pupd s.av i ((s.av i).ldPlain s.h TLoc.addr t),
        va := pupd s.va i (valAt s.h TLoc.addr t), apc := pupd s.apc i APc.inv }
  | ainv (s : TlbA) (i : Nat) (hi : i < n) (h : s.apc i = APc.inv) :
      TlbStep bspFence apFence n s { s with
        tlb := pupd s.tlb i (if s.va i = 1 then false else s.tlb i), apc := pupd s.apc i APc.fence2 }
  | afence2 (s : TlbA) (i : Nat) (hi : i < n) (h : s.apc i = APc.fence2) :
      TlbStep bspFence apFence n s { s with av := pupd s.av i (s.av i).fenceFull, apc := pupd s.apc i APc.sack }
  | asack (s : TlbA) (i : Nat) (hi : i < n) (h : s.apc i = APc.sack) :
      TlbStep bspFence apFence n s { s with
        h := happend s.h (TLoc.ack i) ⟨1, (s.av i).plainMsg (TLoc.ack i) ((s.h (TLoc.ack i)).length + 1)⟩,
        av := pupd s.av i ((s.av i).st (TLoc.ack i) ((s.h (TLoc.ack i)).length + 1)),
        apc := pupd s.apc i APc.done }
  | walk (s : TlbA) (i t : Nat) (hi : i < n) (hr : Readable s.h (s.av i) TLoc.pte t) :
      TlbStep bspFence apFence n s { s with
        av := pupd s.av i ((s.av i).ldPlain s.h TLoc.pte t),
        tlb := pupd s.tlb i (if valAt s.h TLoc.pte t = 0 then true else s.tlb i) }

/-- States reachable under arbitrary interleavings of the BSP, the `n` APs, and their page-table walkers. -/
inductive TlbReach (bspFence apFence : Bool) (n : Nat) : TlbA → Prop where
  | init : TlbReach bspFence apFence n TlbA.init
  | step (s s' : TlbA) : TlbReach bspFence apFence n s → TlbStep bspFence apFence n s s' →
      TlbReach bspFence apFence n s'

/-- **Counterexample (missing BSP release fence).** Without the `dmb osh` before publishing `seq`, AP 0 can
acquire `seq = 1`, invalidate the right page, refill its TLB from the stale PTE, acknowledge, and let the BSP
finish while the old translation is still cached. -/
theorem tlb_no_release_fence_unsafe : exists s, TlbReach false true 1 s /\ s.bpc = BPc.done /\ s.tlb 0 = true := by
  have r1 := TlbReach.step _ _ TlbReach.init (TlbStep.bpte (bspFence := false) (apFence := true) (n := 1) _ rfl); have
      r2 := TlbReach.step _ _ r1 (TlbStep.bep _ rfl); have r3 := TlbReach.step _ _ r2 (TlbStep.baddr _ rfl); have
      r4 := TlbReach.step _ _ r3 (TlbStep.bfence _ rfl); have r5 := TlbReach.step _ _ r4 (TlbStep.bseq _ rfl); have
      r6 := TlbReach.step _ _ r5 (TlbStep.apoll _ 0 1 (by decide) rfl (.intro (by decide) (by decide))); have
      r7 := TlbReach.step _ _ r6 (TlbStep.afence _ 0 (by decide) (by decide)); have r8 := TlbReach.step _ _ r7
      (TlbStep.araddr _ 0 1 (by decide) (by decide) (.intro (by decide) (by decide))); have r9 := TlbReach.step _ _ r8
      (TlbStep.ainv _ 0 (by decide) (by decide)); have r10 := TlbReach.step _ _ r9
      (TlbStep.walk _ 0 0 (by decide) (.intro (by decide) (by decide))); have r11 := TlbReach.step _ _ r10
      (TlbStep.afence2 _ 0 (by decide) (by decide)); have r12 := TlbReach.step _ _ r11
      (TlbStep.asack _ 0 (by decide) (by decide)); have r13 := TlbReach.step _ _ r12
      (TlbStep.bwait _ 0 1 (by decide) (by decide) (.intro (by decide) (by decide))); have r14 := TlbReach.step _ _ r13
      (TlbStep.bdone _ (by decide)); exact (.intro _ (.intro r14 (.intro rfl (by decide))))

/-- **Counterexample (missing AP acquire fence).** With the BSP fence but without the AP's `dmb oshld` after
reading `seq`, the AP's later page walk may still read the stale PTE. -/
theorem tlb_no_acquire_fence_unsafe : exists s, TlbReach true false 1 s /\ s.bpc = BPc.done /\ s.tlb 0 = true := by
  have r1 := TlbReach.step _ _ TlbReach.init (TlbStep.bpte (bspFence := true) (apFence := false) (n := 1) _ rfl); have
      r2 := TlbReach.step _ _ r1 (TlbStep.bep _ rfl); have r3 := TlbReach.step _ _ r2 (TlbStep.baddr _ rfl); have
      r4 := TlbReach.step _ _ r3 (TlbStep.bfence _ rfl); have r5 := TlbReach.step _ _ r4 (TlbStep.bseq _ rfl); have
      r6 := TlbReach.step _ _ r5 (TlbStep.apoll _ 0 1 (by decide) rfl (.intro (by decide) (by decide))); have
      r7 := TlbReach.step _ _ r6 (TlbStep.afence _ 0 (by decide) (by decide)); have r8 := TlbReach.step _ _ r7
      (TlbStep.araddr _ 0 1 (by decide) (by decide) (.intro (by decide) (by decide))); have r9 := TlbReach.step _ _ r8
      (TlbStep.ainv _ 0 (by decide) (by decide)); have r10 := TlbReach.step _ _ r9
      (TlbStep.walk _ 0 0 (by decide) (.intro (by decide) (by decide))); have r11 := TlbReach.step _ _ r10
      (TlbStep.afence2 _ 0 (by decide) (by decide)); have r12 := TlbReach.step _ _ r11
      (TlbStep.asack _ 0 (by decide) (by decide)); have r13 := TlbReach.step _ _ r12
      (TlbStep.bwait _ 0 1 (by decide) (by decide) (.intro (by decide) (by decide))); have r14 := TlbReach.step _ _ r13
      (TlbStep.bdone _ (by decide)); exact (.intro _ (.intro r14 (.intro rfl (by decide))))

/-- Progress rank of the BSP program counter. -/
def BPc.rank : BPc → Nat
  | BPc.spte => 0 | BPc.sep => 1 | BPc.saddr => 2 | BPc.fence => 3 | BPc.sseq => 4 | BPc.wait _ => 5
  | BPc.done => 6

/-- Progress rank of an AP program counter. -/
def APc.rank : APc → Nat
  | APc.poll => 0 | APc.fence => 1 | APc.raddr => 2 | APc.inv => 3 | APc.fence2 => 4 | APc.sack => 5
  | APc.done => 6

theorem pupd_same {A : Type} (f : Nat -> A) (i : Nat) (v : A) : pupd f i v i = v := by simp [pupd]

theorem pupd_other {A : Type} (f : Nat -> A) (i j : Nat) (v : A) (h : Ne j i) : pupd f i v j = f j := by simp [pupd, h]

/-- Inductive invariant of the fenced shootdown protocol. -/
structure TlbInv (n : Nat) (s : TlbA) : Prop where
  vals : ∀ l x, x ∈ s.h l → x.val = 1
  bpte : 1 ≤ s.bpc.rank → 1 ≤ s.bv.cur TLoc.pte
  baddr : 3 ≤ s.bpc.rank → 1 ≤ s.bv.cur TLoc.addr
  brel : 4 ≤ s.bpc.rank → 1 ≤ s.bv.rel TLoc.pte ∧ 1 ≤ s.bv.rel TLoc.addr
  seqv : ∀ x, x ∈ s.h TLoc.seq → 1 ≤ x.view TLoc.pte ∧ 1 ≤ x.view TLoc.addr
  aacq : ∀ i, 1 ≤ (s.apc i).rank → 1 ≤ (s.av i).acq TLoc.pte ∧ 1 ≤ (s.av i).acq TLoc.addr
  acur : ∀ i, 2 ≤ (s.apc i).rank → 1 ≤ (s.av i).cur TLoc.pte ∧ 1 ≤ (s.av i).cur TLoc.addr
  ava : ∀ i, 3 ≤ (s.apc i).rank → s.va i = 1
  atlb : ∀ i, 4 ≤ (s.apc i).rank → s.tlb i = false
  ack : ∀ i, 1 ≤ (s.h (TLoc.ack i)).length → s.apc i = APc.done
  wait : ∀ w, s.bpc = BPc.wait w → w ≤ n ∧ ∀ i, i < w → s.apc i = APc.done
  done : s.bpc = BPc.done → ∀ i, i < n → s.apc i = APc.done

theorem valAt_one (s : TlbA) (hv : forall l x, Membership.mem (s.h l) x -> x.val = 1) (l : TLoc) (t : Nat) (h1 : 1 <= t)
    (h2 : t <= (s.h l).length) : valAt s.h l t = 1 := by
  cases t with
  | zero => omega
  | succ t =>
    simp only [valAt]; have hx : (s.h l)[t]? = some ((s.h l)[t]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [hx]; exact hv l _ (List.getElem_mem _)

theorem valAt_zero (h : Hist TLoc) (l : TLoc) : valAt h l 0 = 0 := rfl

theorem tlb_inv_init (n : Nat) : TlbInv n TlbA.init := by
  refine (.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [TlbA.init, BPc.rank, APc.rank]

theorem tlb_bstore_vals (s : TlbA) (hv : forall l x, Membership.mem (s.h l) x -> x.val = 1) (l0 : TLoc)
    (pc : BPc) : forall l x, Membership.mem ((s.bstore l0 pc).h l) x -> x.val = 1 := by
  intro l x hx
  rcases (mem_happend _ _ _ _ _).mp hx with hx | ⟨_, rfl⟩
  exact hv l x hx; rfl

theorem tlb_inv_bstore (n : Nat) (s : TlbA) (hi : TlbInv n s) (l : TLoc) (pc : BPc) (hack : forall i, Ne l (TLoc.ack i))
    (hnw : forall w, Ne pc (BPc.wait w) \/ (w = 0 /\ l = TLoc.seq)) (hnd : Ne pc BPc.done)
    (hpte : 1 <= pc.rank -> l = TLoc.pte \/ 1 <= s.bpc.rank) (haddr : 3 <= pc.rank -> l = TLoc.addr \/ 3 <= s.bpc.rank)
    (hrel : 4 <= pc.rank -> 4 <= s.bpc.rank) (hseq : l = TLoc.seq -> 4 <= s.bpc.rank) : TlbInv n (s.bstore l pc) := by
  cases hi; rename_i vals bpte baddr brel seqv aacq acur ava atlb ack wait done
  refine (.mk (tlb_bstore_vals s vals l pc) ?_ ?_ ?_ ?_ aacq acur ava atlb ?_ ?_ ?_); intro hr
  simp only [TlbA.bstore, TView.st]; rcases hpte hr with e | e; subst e; rw [vset_same]; omega
  by_cases e2 : TLoc.pte = l; subst e2; rw [vset_same]; omega; rw [vset_other _ _ _ _ e2]; exact bpte e; intro hr
  simp only [TlbA.bstore, TView.st]; rcases haddr hr with e | e; subst e; rw [vset_same]; omega
  by_cases e2 : TLoc.addr = l; subst e2; rw [vset_same]; omega; rw [vset_other _ _ _ _ e2]; exact baddr e
  intro hr; simp only [TlbA.bstore, TView.st]; exact brel (hrel hr)
  . intro x hx; simp only [TlbA.bstore] at hx
    rcases (mem_happend _ _ _ _ _).mp hx with hx | ⟨e, rfl⟩
    exact seqv x hx; have := brel (hseq e.symm); simp only [TView.plainMsg]
    rw [vset_other _ _ _ _ (by rw [<- e]; exact TLoc.noConfusion), vset_other _ _ _ _
        (by rw [<- e]; exact TLoc.noConfusion)]
    exact this
  intro i hlen; simp only [TlbA.bstore] at hlen |-; rw [happend_other _ _ _ _ (fun h => hack i h.symm)] at hlen
  exact ack i hlen; intro w hw; simp only [TlbA.bstore] at hw |-
  refine (hnw w).elim (fun h1 => ?_) (fun xq1815 => xq1815.elim fun h1 _ => ?_); exact absurd hw h1
  subst h1; exact (.intro (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _))); intro hd; exact absurd hd hnd

theorem tlb_inv_ap_local (n : Nat) (s s' : TlbA) (hi : TlbInv n s) (i : Nat) (hh : s'.h = s.h) (hbv : s'.bv = s.bv)
    (hbpc : s'.bpc = s.bpc) (hj : forall j, Ne j i -> s'.apc j = s.apc j /\ s'.av j = s.av j /\ s'.va j = s.va j /\
    s'.tlb j = s.tlb j) (hdone : s.apc i = APc.done -> s'.apc i = APc.done) (hacq : 1 <= (s'.apc i).rank -> 1 <=
    (s'.av i).acq TLoc.pte /\ 1 <= (s'.av i).acq TLoc.addr) (hcur : 2 <= (s'.apc i).rank -> 1 <= (s'.av i).cur
    TLoc.pte /\ 1 <= (s'.av i).cur TLoc.addr) (hva : 3 <= (s'.apc i).rank -> s'.va i = 1)
    (htlb : 4 <= (s'.apc i).rank -> s'.tlb i = false) : TlbInv n s' := by
  obtain ⟨vals, bpte, baddr, brel, seqv, aacq, acur, ava, atlb, ack, wait, done⟩ := hi
  have keep : ∀ j, s.apc j = APc.done → s'.apc j = APc.done := by
    intro j hj'
    by_cases e : j = i
    · subst e; exact hdone hj'
    · rw [(hj j e).1]; exact hj'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]; exact vals
  · rw [hbpc, hbv]; exact bpte
  · rw [hbpc, hbv]; exact baddr
  · rw [hbpc, hbv]; exact brel
  · rw [hh]; exact seqv
  · intro j hj'
    by_cases e : j = i
    · subst e; exact hacq hj'
    · obtain ⟨e1, e2, _, _⟩ := hj j e; rw [e1] at hj'; rw [e2]; exact aacq j hj'
  · intro j hj'
    by_cases e : j = i
    · subst e; exact hcur hj'
    · obtain ⟨e1, e2, _, _⟩ := hj j e; rw [e1] at hj'; rw [e2]; exact acur j hj'
  · intro j hj'
    by_cases e : j = i
    · subst e; exact hva hj'
    · obtain ⟨e1, _, e3, _⟩ := hj j e; rw [e1] at hj'; rw [e3]; exact ava j hj'
  · intro j hj'
    by_cases e : j = i
    · subst e; exact htlb hj'
    · obtain ⟨e1, _, _, e4⟩ := hj j e; rw [e1] at hj'; rw [e4]; exact atlb j hj'
  · intro j hl; rw [hh] at hl; exact keep j (ack j hl)
  · intro w hw; rw [hbpc] at hw; obtain ⟨w1, w2⟩ := wait w hw; exact ⟨w1, fun j hj' => keep j (w2 j hj')⟩
  · intro hd j hj'; rw [hbpc] at hd; exact keep j (done hd j hj')

theorem tlb_inv_step (n : Nat) (s s' : TlbA) (hi : TlbInv n s) (hs : TlbStep true true n s s') : TlbInv n s' := by
  have hz : forall l, (TView.zero : TView TLoc).cur l = 0 := fun _ => rfl; cases hs with
  | bpte h =>
    exact tlb_inv_bstore n s hi TLoc.pte BPc.sep (fun i => TLoc.noConfusion) (fun w => Or.inl BPc.noConfusion)
        BPc.noConfusion (fun _ => Or.inl rfl) (fun h => by simp [BPc.rank] at h) (fun h => by simp [BPc.rank] at h)
        (fun h => TLoc.noConfusion h)
  | bep h =>
    exact tlb_inv_bstore n s hi TLoc.epoch BPc.saddr (fun i => TLoc.noConfusion) (fun w => Or.inl BPc.noConfusion)
        BPc.noConfusion (fun _ => Or.inr (by rw [h]; decide)) (fun h => by simp [BPc.rank] at h)
        (fun h => by simp [BPc.rank] at h) (fun h => TLoc.noConfusion h)
  | baddr h =>
    exact tlb_inv_bstore n s hi TLoc.addr BPc.fence (fun i => TLoc.noConfusion) (fun w => Or.inl BPc.noConfusion)
        BPc.noConfusion (fun _ => Or.inr (by rw [h]; decide)) (fun _ => Or.inl rfl) (fun h => by simp [BPc.rank] at h)
        (fun h => TLoc.noConfusion h)
  | bseq h =>
    exact tlb_inv_bstore n s hi TLoc.seq (BPc.wait 0) (fun i => TLoc.noConfusion)
      (fun w => by by_cases e : w = 0; exact Or.inr ⟨e, rfl⟩; exact Or.inl (fun h' => e (by injection h' with h'; omega)))
      BPc.noConfusion (fun _ => Or.inr (by rw [h]; decide)) (fun _ => Or.inr (by rw [h]; decide))
      (fun _ => by rw [h]; decide) (fun _ => by rw [h]; decide)
  | bfence h =>
    obtain ⟨vals, bpte, baddr, brel, seqv, aacq, acur, ava, atlb, ack, wait, done⟩ := hi
    refine ⟨vals, ?_, ?_, ?_, seqv, aacq, acur, ava, atlb, ack, ?_, ?_⟩
    intro _; simp only [reduceIte, TView.fenceFull, vjoin_apply]; have := bpte (by rw [h]; decide); omega
    intro _; simp only [reduceIte, TView.fenceFull, vjoin_apply]; have := baddr (by rw [h]; decide); omega
    intro _; simp only [reduceIte, TView.fenceFull, vjoin_apply]
    have := bpte (by rw [h]; decide); have := baddr (by rw [h]; decide); omega
    intro w hw; exact absurd hw BPc.noConfusion; intro hd; exact absurd hd BPc.noConfusion
  | bwait i t h hin hr =>
    obtain ⟨vals, bpte, baddr, brel, seqv, aacq, acur, ava, atlb, ack, wait, done⟩ := hi
    have hw := wait i h
    refine ⟨vals, ?_, ?_, ?_, seqv, aacq, acur, ava, atlb, ack, ?_, ?_⟩
    intro _; simp only [TView.ldAcq, vjoin_apply]
    rw [vset_other _ _ _ _ TLoc.noConfusion]; have := bpte (by rw [h]; simp [BPc.rank]); omega
    intro _; simp only [TView.ldAcq, vjoin_apply]
    rw [vset_other _ _ _ _ TLoc.noConfusion]; have := baddr (by rw [h]; simp [BPc.rank]); omega
    intro _; exact brel (by rw [h]; simp [BPc.rank])
    . intro w hw'; dsimp only at hw'; split at hw'
      . rename_i hv; injection hw' with hw'; subst hw'
        have ht : 1 <= t := by
          apply Classical.byContradiction; intro h0
          rw [show t = 0 by omega, valAt_zero] at hv; exact absurd hv (by decide)
        refine ⟨hin, fun i' hi' => ?_⟩
        by_cases e : i' = i; subst e; exact ack i' (by have := hr.2; omega); exact hw.2 i' (by omega)
      injection hw' with hw'; subst hw'; exact hw
    intro hd; dsimp only at hd; split at hd <;> exact absurd hd BPc.noConfusion
  | bdone h =>
    obtain ⟨vals, bpte, baddr, brel, seqv, aacq, acur, ava, atlb, ack, wait, done⟩ := hi
    refine ⟨vals, ?_, ?_, ?_, seqv, aacq, acur, ava, atlb, ack, ?_, ?_⟩
    intro _; exact bpte (by rw [h]; simp [BPc.rank]); intro _; exact baddr (by rw [h]; simp [BPc.rank])
    intro _; exact brel (by rw [h]; simp [BPc.rank]); intro w hw; exact absurd hw BPc.noConfusion
    intro _; exact (wait n h).2
  | apoll i t hin h hr =>
    obtain ⟨vals, bpte, baddr, brel, seqv, aacq, acur, ava, atlb, ack, wait, done⟩ := hi
    refine ⟨vals, bpte, baddr, brel, seqv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    intro j hj; dsimp only at hj |-; by_cases e : j = i; subst e; rw [pupd_same] at hj |-; split at hj; rename_i hv
    have ht : 1 <= t := by
      apply Classical.byContradiction; intro h0; rw [show t = 0 by omega, valAt_zero] at hv; exact absurd hv (by decide)
    cases t with
    | zero => omega
    | succ t =>
      have hlt : t < (s.h TLoc.seq).length := by have := hr.2; omega
      have hx : (s.h TLoc.seq)[t]? = some ((s.h TLoc.seq)[t]'hlt) := List.getElem?_eq_getElem hlt
      have hm := seqv _ (List.getElem_mem hlt)
      simp only [TView.ldPlain, vjoin_apply, viewAt, hx, Option.map_some, Option.getD_some]
      rw [vset_other _ _ _ _ TLoc.noConfusion, vset_other _ _ _ _ TLoc.noConfusion]; omega
    simp [APc.rank] at hj; rw [pupd_other _ _ _ _ e] at hj |-; exact aacq j hj; intro j hj; dsimp only at hj |-
    by_cases e : j = i; subst e; rw [pupd_same] at hj; split at hj <;> simp [APc.rank] at hj
    rw [pupd_other _ _ _ _ e] at hj |-; exact acur j hj; intro j hj; dsimp only at hj |-; by_cases e : j = i
    subst e; rw [pupd_same] at hj; split at hj <;> simp [APc.rank] at hj
    rw [pupd_other _ _ _ _ e] at hj; exact ava j hj; intro j hj; dsimp only at hj |-; by_cases e : j = i
    subst e; rw [pupd_same] at hj; split at hj <;> simp [APc.rank] at hj
    rw [pupd_other _ _ _ _ e] at hj; exact atlb j hj; intro j hj; dsimp only at hj |-; have := ack j hj
    by_cases e : j = i; subst e; rw [h] at this; exact absurd this APc.noConfusion
    rw [pupd_other _ _ _ _ e]; exact this
    · intro w hw
      obtain ⟨w1, w2⟩ := wait w hw
      refine ⟨w1, fun j hj => ?_⟩
      have := w2 j hj; dsimp only; by_cases e : j = i; subst e; rw [h] at this; exact absurd this APc.noConfusion
      rw [pupd_other _ _ _ _ e]; exact this
    intro hd j hj; have := done hd j hj; dsimp only; by_cases e : j = i
    subst e; rw [h] at this; exact absurd this APc.noConfusion; rw [pupd_other _ _ _ _ e]; exact this
  | afence i hin h =>
    have ha := hi.aacq i (by rw [h]; decide); refine tlb_inv_ap_local n s _ hi i ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (iterate 3 rfl)
    · exact (fun j e => ⟨pupd_other _ _ _ _ e, pupd_other _ _ _ _ e, rfl, rfl⟩)
    exact (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion)
    intro _; dsimp only; rw [pupd_same]; simp only [reduceIte, TView.fenceAcq]; exact ha
    intro _; dsimp only; rw [pupd_same]; simp only [reduceIte, TView.fenceAcq, vjoin_apply]; omega
    (iterate 2 intro hr; dsimp only at hr; rw [pupd_same] at hr; simp [APc.rank] at hr)
  | araddr i t hin h hr =>
    have ha := hi.aacq i (by rw [h]; decide); have hc := hi.acur i (by rw [h]; decide)
    refine tlb_inv_ap_local n s _ hi i ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; (iterate 3 rfl)
    · exact (fun j e => ⟨pupd_other _ _ _ _ e, pupd_other _ _ _ _ e, pupd_other _ _ _ _ e, rfl⟩)
    exact (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion)
    intro _; dsimp only; rw [pupd_same]; simp only [TView.ldPlain, vjoin_apply]; omega
    intro _; dsimp only; rw [pupd_same]; simp only [TView.ldPlain]
    rw [vset_other _ _ _ _ TLoc.noConfusion, vset_same]; have := hr.1; omega; intro _; dsimp only; rw [pupd_same]
    exact valAt_one s hi.vals TLoc.addr t (by have := hr.1; omega) hr.2
    intro hr'; dsimp only at hr'; rw [pupd_same] at hr'; simp [APc.rank] at hr'
  | ainv i hin h =>
    have ha := hi.aacq i (by rw [h]; decide); have hc := hi.acur i (by rw [h]; decide)
    have hv := hi.ava i (by rw [h]; decide); refine tlb_inv_ap_local n s _ hi i ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (iterate 3 rfl)
    · exact (fun j e => ⟨pupd_other _ _ _ _ e, rfl, rfl, pupd_other _ _ _ _ e⟩)
    exact (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion); intro _; exact ha; intro _; exact hc
    intro _; exact hv; intro _; dsimp only; rw [pupd_same, hv]; rfl
  | afence2 i hin h =>
    have ha := hi.aacq i (by rw [h]; decide); have hc := hi.acur i (by rw [h]; decide)
    have hv := hi.ava i (by rw [h]; decide); have ht := hi.atlb i (by rw [h]; decide)
    refine tlb_inv_ap_local n s _ hi i ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; (iterate 3 rfl)
    · exact (fun j e => ⟨pupd_other _ _ _ _ e, pupd_other _ _ _ _ e, rfl, rfl⟩)
    exact (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion); intro _; dsimp only; rw [pupd_same]; exact ha
    intro _; dsimp only; rw [pupd_same]; simp only [TView.fenceFull, vjoin_apply]; omega; intro _; exact hv
    intro _; exact ht
  | walk i t hin hr =>
    by_cases hk : 2 <= (s.apc i).rank
    · have hc := hi.acur i hk
      have hval : valAt s.h TLoc.pte t = 1 := valAt_one s hi.vals TLoc.pte t (by have := hr.1; omega) hr.2
      refine tlb_inv_ap_local n s _ hi i ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; (iterate 3 rfl)
      · exact (fun j e => ⟨rfl, pupd_other _ _ _ _ e, rfl, pupd_other _ _ _ _ e⟩)
      exact (fun hd => hd); intro hr'; have ha := hi.aacq i hr'; dsimp only; rw [pupd_same]
      simp only [TView.ldPlain, vjoin_apply]; omega; intro _; dsimp only; rw [pupd_same]; simp only [TView.ldPlain]
      rw [vset_same, vset_other _ _ _ _ TLoc.noConfusion]; have := hr.1; omega; intro hr'; exact hi.ava i hr'
      intro hr'; dsimp only; rw [pupd_same, hval]; exact hi.atlb i hr'
    . refine tlb_inv_ap_local n s _ hi i ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; (iterate 3 rfl)
      · exact (fun j e => ⟨rfl, pupd_other _ _ _ _ e, rfl, pupd_other _ _ _ _ e⟩)
      exact (fun hd => hd); intro hr'; have ha := hi.aacq i hr'; dsimp only; rw [pupd_same]
      simp only [TView.ldPlain, vjoin_apply]; omega; intro hr'; exact absurd hr' hk
      (iterate 2 intro hr'; dsimp only at hr'; omega)
  | asack i hin h =>
    obtain ⟨vals, bpte, baddr, brel, seqv, aacq, acur, ava, atlb, ack, wait, done⟩ := hi
    have keep : forall j, s.apc j = APc.done -> pupd s.apc i APc.done j = APc.done := by
      intro j hj'; by_cases e : j = i; subst e; rw [pupd_same]; rw [pupd_other _ _ _ _ e]; exact hj'
    refine ⟨?_, bpte, baddr, brel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    . intro l x hx; dsimp only at hx
      rcases (mem_happend _ _ _ _ _).mp hx with hx | ⟨_, rfl⟩
      exact vals l x hx; rfl
    intro x hx; dsimp only at hx; rw [happend_other _ _ _ _ TLoc.noConfusion] at hx; exact seqv x hx; intro j hj'
    dsimp only at hj' |-; by_cases e : j = i; subst e; rw [pupd_same]; have := aacq j (by rw [h]; decide)
    simp only [TView.st]; rw [vset_other _ _ _ _ TLoc.noConfusion, vset_other _ _ _ _ TLoc.noConfusion]; exact this
    rw [pupd_other _ _ _ _ e] at hj' |-; exact aacq j hj'; intro j hj'; dsimp only at hj' |-; by_cases e : j = i
    subst e; rw [pupd_same]; have := acur j (by rw [h]; decide); simp only [TView.st]
    rw [vset_other _ _ _ _ TLoc.noConfusion, vset_other _ _ _ _ TLoc.noConfusion]; exact this
    rw [pupd_other _ _ _ _ e] at hj' |-; exact acur j hj'; intro j hj'; dsimp only at hj' |-; by_cases e : j = i
    subst e; exact ava j (by rw [h]; decide); rw [pupd_other _ _ _ _ e] at hj'; exact ava j hj'; intro j hj'
    dsimp only at hj' |-; by_cases e : j = i; subst e; exact atlb j (by rw [h]; decide)
    rw [pupd_other _ _ _ _ e] at hj'; exact atlb j hj'; intro j hl; dsimp only at hl |-; by_cases e : j = i
    subst e; rw [pupd_same]; rw [happend_other _ _ _ _ (fun h' => e (by injection h'))] at hl
    rw [pupd_other _ _ _ _ e]; exact ack j hl
    · intro w hw; obtain ⟨w1, w2⟩ := wait w hw; exact ⟨w1, fun j hj' => keep j (w2 j hj')⟩
    intro hd j hj'; exact keep j (done hd j hj')

theorem tlb_reach_inv (n : Nat) (s : TlbA) (h : TlbReach true true n s) : TlbInv n s := by
  induction h with
  | init => exact tlb_inv_init n
  | step s s' _ hs ih => exact tlb_inv_step n s s' ih hs

/-- **Multi-vCPU SMP TLB shootdown safety on ARMv8 release/acquire.** For every number `n` of remote APs and
every interleaving of the BSP, the APs and their page-table walkers: once the BSP has observed every
acknowledgement, no AP caches the old translation and every walk any AP can still perform reads the cleared
PTE, so no post-acknowledgement access can use the stale frame (the BSP never leaves `done`). -/
theorem arm_tlb_shootdown_safe (n : Nat) (s : TlbA) (h : TlbReach true true n s) (hd : s.bpc = BPc.done) : forall i, i <
    n -> s.tlb i = false /\ s.va i = 1 /\ forall t, Readable s.h (s.av i) TLoc.pte t -> valAt s.h TLoc.pte t = 1 := by
  have hi := tlb_reach_inv n s h; intro i hin; have hdn := hi.done hd i hin
  have r6 : 6 <= (s.apc i).rank := by rw [hdn]; decide
  refine (.intro (hi.atlb i (by omega)) (.intro (hi.ava i (by omega)) (fun t hr => ?_)))
  have hc := hi.acur i (by omega); exact valAt_one s hi.vals TLoc.pte t (by have := hr.1; omega) hr.2

/-! ## 4. x86-64 TSO: per-core FIFO store buffers over coherent memory -/

/-- x86-TSO memory: coherent shared memory plus one FIFO store buffer per core (oldest entry first). -/
structure Tso (L : Type) where
  mem : L → Nat
  sb : Nat → List (Prod L Nat)

/-- Newest value core-local buffer `b` holds for `l` (store-to-load forwarding), if any. -/
def bufLast {L : Type} [DecidableEq L] : List (Prod L Nat) → L → Option Nat
  | [], _ => none
  | e :: rest, l =>
    match bufLast rest l with
    | some v => some v
    | none => if e.1 = l then some e.2 else none

/-- TSO load by core `c`: its own newest buffered store to `l`, else coherent memory. -/
def Tso.load {L : Type} [DecidableEq L] (m : Tso L) (c : Nat) (l : L) : Nat := (bufLast (m.sb c) l).getD (m.mem l)

/-- TSO store by core `c`: appended to its store buffer, invisible to other cores until drained. -/
def Tso.store {L : Type} [DecidableEq L] (m : Tso L) (c : Nat) (l : L) (v : Nat) : Tso L :=
  ⟨m.mem, pupd m.sb c (m.sb c ++ [(l, v)])⟩

/-- Memory after the oldest buffered store `(l, v)` of a core drains. -/
def memWrite {L : Type} [DecidableEq L] (mem : L → Nat) (l : L) (v : Nat) : L → Nat :=
  fun l' => if l' = l then v else mem l'

/-- Asynchronous drain of core `c`'s oldest buffered store to memory (a no-op on an empty buffer). -/
def Tso.drain {L : Type} [DecidableEq L] (m : Tso L) (c : Nat) : Tso L :=
  match m.sb c with
  | [] => m
  | (l, v) :: rest => ⟨memWrite m.mem l v, pupd m.sb c rest⟩

/-- `mfence` (`fence-seq`) and locked read-modify-writes may only execute once the core's buffer is empty. -/
def Tso.Fenced {L : Type} (m : Tso L) (c : Nat) : Prop := m.sb c = []

theorem bufLast_none {L : Type} [DecidableEq L] (b : List (Prod L Nat)) (l : L) (h : forall e, Membership.mem b e -> Ne
    e.1 l) : bufLast b l = none := by
  induction b with
  | nil => rfl
  | cons e rest ih =>
    simp only [bufLast]; rw [ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]; simp [h e (List.mem_cons_self)]

theorem load_mem {L : Type} [DecidableEq L] (m : Tso L) (c : Nat) (l : L) (h : forall e, Membership.mem (m.sb c) e -> Ne
    e.1 l) : m.load c l = m.mem l := by simp [Tso.load, bufLast_none _ _ h]

/-! ### TLB shootdown on x86-64 TSO (BSP = core 0, AP `i` = core `i + 1`) -/

/-- Shootdown state on TSO. -/
structure TlbT where
  m : Tso TLoc
  bpc : BPc
  apc : Nat → APc
  va : Nat → Nat
  tlb : Nat → Bool

/-- Boot: empty buffers, the victim mapping present, every AP possibly caching it. -/
def TlbT.init : TlbT := ⟨⟨fun _ => 0, fun _ => []⟩, BPc.spte, fun _ => APc.poll, fun _ => 0, fun _ => true⟩

/-- One TSO step: BSP or AP instruction, store-buffer drain of any core, or a page walk. The BSP's release
fence and the AP's acquire fence are no-ops on TSO; the AP's `mfence` before acknowledging waits for its buffer. -/
inductive TlbTStep (n : Nat) : TlbT → TlbT → Prop where
  | bpte (s : TlbT) (h : s.bpc = BPc.spte) : TlbTStep n s { s with m := s.m.store 0 TLoc.pte 1, bpc := BPc.sep }
  | bep (s : TlbT) (h : s.bpc = BPc.sep) : TlbTStep n s { s with m := s.m.store 0 TLoc.epoch 1, bpc := BPc.saddr }
  | baddr (s : TlbT) (h : s.bpc = BPc.saddr) : TlbTStep n s { s with m := s.m.store 0 TLoc.addr 1, bpc := BPc.fence }
  | bfence (s : TlbT) (h : s.bpc = BPc.fence) : TlbTStep n s { s with bpc := BPc.sseq }
  | bseq (s : TlbT) (h : s.bpc = BPc.sseq) : TlbTStep n s { s with m := s.m.store 0 TLoc.seq 1, bpc := BPc.wait 0 }
  | bwait (s : TlbT) (i : Nat) (h : s.bpc = BPc.wait i) (hi : i < n) :
      TlbTStep n s { s with bpc := if s.m.load 0 (TLoc.ack i) = 1 then BPc.wait (i + 1) else BPc.wait i }
  | bdone (s : TlbT) (h : s.bpc = BPc.wait n) : TlbTStep n s { s with bpc := BPc.done }
  | apoll (s : TlbT) (i : Nat) (hi : i < n) (h : s.apc i = APc.poll) :
      TlbTStep n s { s with apc := pupd s.apc i (if s.m.load (i + 1) TLoc.seq = 1 then APc.fence else APc.poll) }
  | afence (s : TlbT) (i : Nat) (hi : i < n) (h : s.apc i = APc.fence) :
      TlbTStep n s { s with apc := pupd s.apc i APc.raddr }
  | araddr (s : TlbT) (i : Nat) (hi : i < n) (h : s.apc i = APc.raddr) :
      TlbTStep n s { s with va := pupd s.va i (s.m.load (i + 1) TLoc.addr), apc := pupd s.apc i APc.inv }
  | ainv (s : TlbT) (i : Nat) (hi : i < n) (h : s.apc i = APc.inv) :
      TlbTStep n s { s with
        tlb := pupd s.tlb i (if s.va i = 1 then false else s.tlb i), apc := pupd s.apc i APc.fence2 }
  | afence2 (s : TlbT) (i : Nat) (hi : i < n) (h : s.apc i = APc.fence2) (hf : s.m.Fenced (i + 1)) :
      TlbTStep n s { s with apc := pupd s.apc i APc.sack }
  | asack (s : TlbT) (i : Nat) (hi : i < n) (h : s.apc i = APc.sack) :
      TlbTStep n s { s with m := s.m.store (i + 1) (TLoc.ack i) 1, apc := pupd s.apc i APc.done }
  | drain (s : TlbT) (c : Nat) : TlbTStep n s { s with m := s.m.drain c }
  | walk (s : TlbT) (i : Nat) (hi : i < n) :
      TlbTStep n s { s with tlb := pupd s.tlb i (if s.m.mem TLoc.pte = 0 then true else s.tlb i) }

/-- States reachable on TSO under arbitrary interleavings and store-buffer delays. -/
inductive TlbTReach (n : Nat) : TlbT → Prop where
  | init : TlbTReach n TlbT.init
  | step (s s' : TlbT) : TlbTReach n s → TlbTStep n s s' → TlbTReach n s'

/-- The BSP's program-order store sequence (every store writes `1`). -/
def bspSeq : List TLoc := [TLoc.pte, TLoc.epoch, TLoc.addr, TLoc.seq]

/-- Number of BSP stores issued at each program point. -/
def BPc.issued : BPc → Nat
  | BPc.spte => 0 | BPc.sep => 1 | BPc.saddr => 2 | BPc.fence => 3 | BPc.sseq => 3 | BPc.wait _ => 4
  | BPc.done => 4

/-- Memory contents determined by the number `d` of drained BSP stores. -/
def bspMem (mem : TLoc → Nat) (d : Nat) : Prop :=
  mem TLoc.pte = (if 1 ≤ d then 1 else 0) ∧ mem TLoc.addr = (if 3 ≤ d then 1 else 0) ∧
    mem TLoc.seq = (if 4 ≤ d then 1 else 0)

/-- Inductive invariant of the shootdown on TSO. -/
structure TlbTInv (n : Nat) (s : TlbT) : Prop where
  bsb : ∃ d, d ≤ s.bpc.issued ∧
    s.m.sb 0 = ((bspSeq.take s.bpc.issued).drop d).map (fun l => (l, 1)) ∧ bspMem s.m.mem d
  asb : ∀ i, s.m.sb (i + 1) = [] ∨ (s.apc i = APc.done ∧ s.m.sb (i + 1) = [(TLoc.ack i, 1)])
  ackm : ∀ i, s.m.mem (TLoc.ack i) ≠ 0 → s.apc i = APc.done
  aseq : ∀ i, 1 ≤ (s.apc i).rank → s.m.mem TLoc.seq = 1
  ava : ∀ i, 3 ≤ (s.apc i).rank → s.va i = 1
  atlb : ∀ i, 4 ≤ (s.apc i).rank → s.tlb i = false
  wait : ∀ w, s.bpc = BPc.wait w → w ≤ n ∧ ∀ i, i < w → s.apc i = APc.done
  done : s.bpc = BPc.done → ∀ i, i < n → s.apc i = APc.done

theorem seq_pte_addr (mem : TLoc -> Nat) (d : Nat) (h : bspMem mem d) (hs : mem TLoc.seq = 1) : mem TLoc.pte = 1 /\ mem
    TLoc.addr = 1 := by
  (cases h; rename_i h1 xq1839; cases xq1839; rename_i h2 h3); rw [hs] at h3
  have : 4 <= d := by apply Classical.byContradiction; intro hn; simp [hn] at h3
  simp only [show 1 <= d by omega, show 3 <= d by omega, ite_true] at h1 h2; exact (.intro h1 h2)

theorem ap_load (s : TlbT) (hi : TlbTInv n s) (i : Nat) (l : TLoc) (hl : forall j, Ne l (TLoc.ack j)) : s.m.load (i + 1)
    l = s.m.mem l := by
  apply load_mem; intro e he; refine (hi.asb i).elim (fun h => ?_) (fun xq1840 => xq1840.elim fun _ h => ?_)
  rw [h] at he; simp at he; rw [h] at he; simp at he; rw [he]; exact fun h' => hl i h'.symm

theorem bsp_load_ack (s : TlbT) (hi : TlbTInv n s) (i : Nat) : s.m.load 0 (TLoc.ack i) = s.m.mem (TLoc.ack i) := by
  apply load_mem
  have xq1841 := hi.bsb; cases xq1841; rename_i d xq1842; cases xq1842; rename_i _ xq1843; cases xq1843; rename_i hb _
  intro e he; rw [hb] at he; simp only [List.mem_map] at he
  cases he; rename_i l xq1844; cases xq1844; rename_i hl xq1845; subst xq1845
  have hl2 : Membership.mem bspSeq l := List.mem_of_mem_take (List.mem_of_mem_drop hl)
  simp only [bspSeq, List.mem_cons, List.mem_nil_iff, or_false] at hl2
  rcases hl2 with rfl | rfl | rfl | rfl <;> exact TLoc.noConfusion

theorem tlbT_inv_init (n : Nat) : TlbTInv n TlbT.init := by
  refine (.mk (.intro 0 (.intro (Nat.le_refl _) (.intro rfl (by simp [bspMem, TlbT.init])))) (fun i => Or.inl rfl) ?_ ?_
      ?_ ?_ ?_ ?_) <;> simp [TlbT.init, APc.rank]

theorem store_sb {L : Type} [DecidableEq L] (m : Tso L) (c c' : Nat) (l : L) (v : Nat) : (m.store c l v).sb c' = if c' =
    c then m.sb c ++ [(l, v)] else m.sb c' := by simp only [Tso.store, pupd]

theorem store_sb_same {L : Type} [DecidableEq L] (m : Tso L) (c : Nat) (l : L) (v : Nat) : (m.store c l v).sb c = m.sb
    c ++ [(l, v)] := by simp [Tso.store, pupd]

theorem store_sb_other {L : Type} [DecidableEq L] (m : Tso L) (c c' : Nat) (l : L) (v : Nat)
    (h : Ne c' c) : (m.store c l v).sb c' = m.sb c' := by simp [Tso.store, pupd, h]

theorem tlbT_ap_local (n : Nat) (s s' : TlbT) (hi : TlbTInv n s) (i : Nat) (hm : s'.m = s.m) (hbpc : s'.bpc = s.bpc)
    (hj : forall j, Ne j i -> s'.apc j = s.apc j /\ s'.va j = s.va j /\ s'.tlb j = s.tlb j)
    (hdone : s.apc i = APc.done -> s'.apc i = APc.done) (hseq : 1 <= (s'.apc i).rank -> s.m.mem TLoc.seq = 1)
    (hva : 3 <= (s'.apc i).rank -> s'.va i = 1) (htlb : 4 <= (s'.apc i).rank -> s'.tlb i = false) : TlbTInv n s' := by
  obtain ⟨bsb, asb, ackm, aseq, ava, atlb, wait, done⟩ := hi
  have keep : ∀ j, s.apc j = APc.done → s'.apc j = APc.done := by
    intro j hj'
    by_cases e : j = i
    · subst e; exact hdone hj'
    · rw [(hj j e).1]; exact hj'
  refine ⟨by rw [hm, hbpc]; exact bsb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hm]
    rcases asb j with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨keep j h1, h2⟩
  · intro j hj'; rw [hm] at hj'; exact keep j (ackm j hj')
  · intro j hj'; rw [hm]
    by_cases e : j = i
    · subst e; exact hseq hj'
    · rw [(hj j e).1] at hj'; exact aseq j hj'
  · intro j hj'
    by_cases e : j = i
    · subst e; exact hva hj'
    · obtain ⟨e1, e2, _⟩ := hj j e; rw [e1] at hj'; rw [e2]; exact ava j hj'
  · intro j hj'
    by_cases e : j = i
    · subst e; exact htlb hj'
    · obtain ⟨e1, _, e3⟩ := hj j e; rw [e1] at hj'; rw [e3]; exact atlb j hj'
  · intro w hw; rw [hbpc] at hw; obtain ⟨w1, w2⟩ := wait w hw; exact ⟨w1, fun j hj' => keep j (w2 j hj')⟩
  · intro hd j hj'; rw [hbpc] at hd; exact keep j (done hd j hj')

theorem bsp_take_succ (k d : Nat) (hk : k < 4) (hd : d <= k) : ((bspSeq.take (k + 1)).drop d).map (fun l => (l, 1)) =
    ((bspSeq.take k).drop d).map (fun l => (l, 1)) ++ [((bspSeq[k]'(by simp [bspSeq]; omega)), 1)] := by
  have : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    (have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
     rcases this with rfl | rfl | rfl | rfl <;> first | omega | rfl)

theorem tlbT_bstore (n : Nat) (s : TlbT) (hi : TlbTInv n s) (pc : BPc) (l : TLoc) (hk : s.bpc.issued < 4)
    (hl : bspSeq[s.bpc.issued]? = some l) (hpc : pc.issued = s.bpc.issued + 1) (hw : forall w, pc = BPc.wait w -> w = 0)
    (hnd : Ne pc BPc.done) : TlbTInv n { s with m := s.m.store 0 l 1, bpc := pc } := by
  have el : (bspSeq[s.bpc.issued]'(by simp [bspSeq]; omega)) = l := by
    rw [List.getElem?_eq_getElem (by simp [bspSeq]; omega)] at hl; exact Option.some.inj hl
  rw [<- el]
  obtain ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩ := hi
  refine ⟨⟨d, by dsimp only; omega, ?_, hd3⟩, ?_, ackm, aseq, ava, atlb, ?_, ?_⟩
  dsimp only; rw [store_sb_same, hd2, hpc, bsp_take_succ _ _ hk hd1]
  intro i; dsimp only; rw [store_sb_other _ _ _ _ _ (by omega)]; exact asb i
  · intro w hw'; dsimp only at hw'; have := hw w hw'; subst this
    exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  intro hd; exact absurd hd hnd

theorem drain_nil {L : Type} [DecidableEq L] (m : Tso L) (c : Nat) (h : m.sb c = []) : m.drain c = m := by
  simp [Tso.drain, h]

theorem drain_cons {L : Type} [DecidableEq L] (m : Tso L) (c : Nat) (l : L) (v : Nat) (rest : List (Prod L Nat))
    (h : m.sb c = (l, v) :: rest) : m.drain c = (.mk (memWrite m.mem l v) (pupd m.sb c rest)) := by simp [Tso.drain, h]

theorem memWrite_other {L : Type} [DecidableEq L] (mem : L -> Nat) (l l' : L) (v : Nat) (h : Ne l' l) : memWrite mem l v
    l' = mem l' := by simp [memWrite, h]

theorem memWrite_same {L : Type} [DecidableEq L] (mem : L -> Nat) (l : L) (v : Nat) : memWrite mem l v l = v := by
  simp [memWrite]

theorem bsp_drop_cons (k d : Nat) (hk : k <= 4) (hlt : d < k) : ((bspSeq.take k).drop d).map (fun l => (l, 1)) =
    (bspSeq[d]'(by simp [bspSeq]; omega), 1) :: ((bspSeq.take k).drop (d + 1)).map (fun l => (l, 1)) := by
  have : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    (have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
     rcases this with rfl | rfl | rfl | rfl <;> first | omega | rfl)

theorem tlbT_drain_bsp (n : Nat) (s : TlbT) (hi : TlbTInv n s) : TlbTInv n { s with m := s.m.drain 0 } := by
  obtain ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩ := hi
  by_cases hdk : d = s.bpc.issued
  . (have hnil : s.m.sb 0 = [] := by rw [hd2, hdk]; simp); rw [drain_nil _ _ hnil]
    exact ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩
  (have hk4 : s.bpc.issued <= 4 := by cases s.bpc <;> simp [BPc.issued]); have hlt : d < s.bpc.issued := by omega
  have hcons : s.m.sb 0 = (bspSeq[d]'(by simp [bspSeq]; omega), 1) :: ((bspSeq.take s.bpc.issued).drop (d + 1)).map
      (fun l => (l, 1)) := by
    rw [hd2]; exact bsp_drop_cons _ _ hk4 hlt
  rw [drain_cons _ _ _ _ _ hcons]; have hd4 : d < 4 := by omega
  have hna : forall i, Ne (TLoc.ack i) (bspSeq[d]'(by simp [bspSeq]; omega)) := by
    intro i; have : d = 0 \/ d = 1 \/ d = 2 \/ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact TLoc.noConfusion
  have hmem : bspMem (memWrite s.m.mem (bspSeq[d]'(by simp [bspSeq]; omega)) 1) (d + 1) := by
    obtain ⟨m1, m2, m3⟩ := hd3
    have : d = 0 \/ d = 1 \/ d = 2 \/ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp_all [bspMem, memWrite, bspSeq]
  refine ⟨⟨d + 1, by dsimp only; omega, ?_, hmem⟩, ?_, ?_, ?_, ava, atlb, wait, done⟩
  dsimp only; rw [pupd_same]; intro i; dsimp only; rw [pupd_other _ _ _ _ (by omega)]; exact asb i
  intro i hi; dsimp only at hi; rw [memWrite_other _ _ _ _ (hna i)] at hi; exact ackm i hi
  . intro i hi; dsimp only; have h1 := aseq i hi; have hs := hmem.2.2
    obtain ⟨_, _, m3⟩ := hd3
    rw [hs]; rw [h1] at m3; have : 4 <= d := by apply Classical.byContradiction; intro hn; simp [hn] at m3
    simp [show 4 <= d + 1 by omega]

theorem tlbT_drain_ap (n : Nat) (s : TlbT) (hi : TlbTInv n s) (i : Nat) : TlbTInv n { s with m := s.m.drain (i + 1) } :=
    by
  obtain ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩ := hi
  rcases asb i with hnil | ⟨hdn, hone⟩
  · rw [drain_nil _ _ hnil]
    exact ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩
  rw [drain_cons _ _ _ _ _ hone]
  obtain ⟨m1, m2, m3⟩ := hd3
  refine ⟨⟨d, hd1, ?_, ?_⟩, ?_, ?_, ?_, ava, atlb, wait, done⟩
  dsimp only; rw [pupd_other _ _ _ _ (by omega)]; exact hd2
  · exact ⟨by dsimp only; rw [memWrite_other _ _ _ _ TLoc.noConfusion]; exact m1,
      by dsimp only; rw [memWrite_other _ _ _ _ TLoc.noConfusion]; exact m2,
      by dsimp only; rw [memWrite_other _ _ _ _ TLoc.noConfusion]; exact m3⟩
  intro j; dsimp only; by_cases e : j = i; subst e; rw [pupd_same]; exact Or.inl rfl
  rw [pupd_other _ _ _ _ (by omega)]; exact asb j; intro j hj; dsimp only at hj; by_cases e : j = i; subst e; exact hdn
  rw [memWrite_other _ _ _ _ (fun h => e (by injection h))] at hj; exact ackm j hj; intro j hj; dsimp only
  rw [memWrite_other _ _ _ _ TLoc.noConfusion]; exact aseq j hj

theorem tlbT_inv_step (n : Nat) (s s' : TlbT) (hi : TlbTInv n s) (hs : TlbTStep n s s') : TlbTInv n s' := by
  cases hs with
  | bpte h =>
    exact tlbT_bstore n s hi BPc.sep TLoc.pte (by rw [h]; decide) (by rw [h]; rfl) (by rw [h]; rfl)
        (fun w hw => BPc.noConfusion hw) BPc.noConfusion
  | bep h =>
    exact tlbT_bstore n s hi BPc.saddr TLoc.epoch (by rw [h]; decide) (by rw [h]; rfl) (by rw [h]; rfl)
        (fun w hw => BPc.noConfusion hw) BPc.noConfusion
  | baddr h =>
    exact tlbT_bstore n s hi BPc.fence TLoc.addr (by rw [h]; decide) (by rw [h]; rfl) (by rw [h]; rfl)
        (fun w hw => BPc.noConfusion hw) BPc.noConfusion
  | bseq h =>
    exact tlbT_bstore n s hi (BPc.wait 0) TLoc.seq (by rw [h]; decide) (by rw [h]; rfl) (by rw [h]; rfl)
        (fun w hw => by injection hw with hw; omega) BPc.noConfusion
  | bfence h =>
    obtain ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩ := hi
    refine ⟨⟨d, ?_, ?_, hd3⟩, asb, ackm, aseq, ava, atlb, ?_, ?_⟩
    dsimp only; rw [h] at hd1; exact hd1; dsimp only; rw [h] at hd2; exact hd2
    intro w hw; exact absurd hw BPc.noConfusion; intro hd; exact absurd hd BPc.noConfusion
  | bwait i h hin =>
    obtain ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩ := hi
    have hl := bsp_load_ack s ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩ i
    have hw := wait i h
    have hiss : forall i', (if s.m.load 0 (TLoc.ack i) = 1 then BPc.wait (i + 1) else BPc.wait i) = BPc.wait i' ->
        (BPc.wait i').issued = s.bpc.issued := by
      intro i' _; rw [h]; rfl
    refine ⟨⟨d, ?_, ?_, hd3⟩, asb, ackm, aseq, ava, atlb, ?_, ?_⟩
    dsimp only; split <;> (rw [h] at hd1; exact hd1); dsimp only; split <;> (rw [h] at hd2; exact hd2)
    . intro w hw'; dsimp only at hw'; split at hw'
      . rename_i hv; injection hw' with hw'; subst hw'
        refine ⟨hin, fun i' hi' => ?_⟩
        by_cases e : i' = i; subst e; exact ackm i' (by rw [<- hl, hv]; decide); exact hw.2 i' (by omega)
      injection hw' with hw'; subst hw'; exact hw
    intro hd; dsimp only at hd; split at hd <;> exact absurd hd BPc.noConfusion
  | bdone h =>
    obtain ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩ := hi
    refine ⟨⟨d, ?_, ?_, hd3⟩, asb, ackm, aseq, ava, atlb, ?_, ?_⟩
    dsimp only; rw [h] at hd1; exact hd1; dsimp only; rw [h] at hd2; exact hd2
    intro w hw; exact absurd hw BPc.noConfusion; intro _; exact (wait n h).2
  | apoll i hin h =>
    have hl := ap_load s hi i TLoc.seq (fun j => TLoc.noConfusion)
    refine tlbT_ap_local n s _ hi i rfl rfl (fun j e => ⟨pupd_other _ _ _ _ e, rfl, rfl⟩)
      (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion) ?_ ?_ ?_
    intro hr; dsimp only at hr; rw [pupd_same] at hr; split at hr; rename_i hv; rw [<- hl]; exact hv
    simp [APc.rank] at hr
    (iterate 2 intro hr; dsimp only at hr; rw [pupd_same] at hr; split at hr <;> simp [APc.rank] at hr)
  | afence i hin h =>
    have hq := hi.aseq i (by rw [h]; decide)
    refine tlbT_ap_local n s _ hi i rfl rfl (fun j e => ⟨pupd_other _ _ _ _ e, rfl, rfl⟩)
      (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion) (fun _ => hq) ?_ ?_
    (iterate 2 intro hr; dsimp only at hr; rw [pupd_same] at hr; simp [APc.rank] at hr)
  | araddr i hin h =>
    have hq := hi.aseq i (by rw [h]; decide); have hl := ap_load s hi i TLoc.addr (fun j => TLoc.noConfusion)
    obtain ⟨d, _, _, hd3⟩ := hi.bsb
    have hpa := seq_pte_addr _ d hd3 hq
    refine tlbT_ap_local n s _ hi i rfl rfl (fun j e => ⟨pupd_other _ _ _ _ e, pupd_other _ _ _ _ e, rfl⟩)
      (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion) (fun _ => hq) ?_ ?_
    intro _; dsimp only; rw [pupd_same, hl]; exact hpa.2
    intro hr; dsimp only at hr; rw [pupd_same] at hr; simp [APc.rank] at hr
  | ainv i hin h =>
    have hq := hi.aseq i (by rw [h]; decide); have hv := hi.ava i (by rw [h]; decide)
    refine tlbT_ap_local n s _ hi i rfl rfl (fun j e => ⟨pupd_other _ _ _ _ e, rfl, pupd_other _ _ _ _ e⟩)
      (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion) (fun _ => hq) (fun _ => hv) ?_
    intro _; dsimp only; rw [pupd_same, hv]; rfl
  | afence2 i hin h hf =>
    have hq := hi.aseq i (by rw [h]; decide); have hv := hi.ava i (by rw [h]; decide)
    have ht := hi.atlb i (by rw [h]; decide)
    exact tlbT_ap_local n s _ hi i rfl rfl (fun j e => ⟨pupd_other _ _ _ _ e, rfl, rfl⟩)
      (fun hd => by rw [h] at hd; exact absurd hd APc.noConfusion) (fun _ => hq) (fun _ => hv) (fun _ => ht)
  | asack i hin h =>
    obtain ⟨⟨d, hd1, hd2, hd3⟩, asb, ackm, aseq, ava, atlb, wait, done⟩ := hi
    have hnil : s.m.sb (i + 1) = [] := by
      rcases asb i with h' | ⟨h', _⟩
      exact h'; rw [h] at h'; exact absurd h' APc.noConfusion
    have keep : forall j, s.apc j = APc.done -> pupd s.apc i APc.done j = APc.done := by
      intro j hj'; by_cases e : j = i; subst e; rw [pupd_same]; rw [pupd_other _ _ _ _ e]; exact hj'
    refine ⟨⟨d, hd1, ?_, hd3⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    dsimp only; rw [store_sb_other _ _ _ _ _ (by omega)]; exact hd2
    . intro j; dsimp only; by_cases e : j = i
      · subst e; rw [store_sb_same, hnil, pupd_same]; exact Or.inr ⟨rfl, rfl⟩
      rw [store_sb_other _ _ _ _ _ (by omega), pupd_other _ _ _ _ e]; exact asb j
    intro j hj'; dsimp only at hj'; exact keep j (ackm j hj'); intro j hj'; dsimp only at hj' |-; by_cases e : j = i
    subst e; exact aseq j (by rw [h]; decide); rw [pupd_other _ _ _ _ e] at hj'; exact aseq j hj'; intro j hj'
    dsimp only at hj' |-; by_cases e : j = i; subst e; exact ava j (by rw [h]; decide)
    rw [pupd_other _ _ _ _ e] at hj'; exact ava j hj'; intro j hj'; dsimp only at hj' |-; by_cases e : j = i
    subst e; exact atlb j (by rw [h]; decide); rw [pupd_other _ _ _ _ e] at hj'; exact atlb j hj'
    · intro w hw; obtain ⟨w1, w2⟩ := wait w hw; exact ⟨w1, fun j hj' => keep j (w2 j hj')⟩
    intro hd j hj'; exact keep j (done hd j hj')
  | drain c =>
    cases c with
    | zero => exact tlbT_drain_bsp n s hi
    | succ i => exact tlbT_drain_ap n s hi i
  | walk i hin =>
    by_cases hk : 4 <= (s.apc i).rank
    · have hq := hi.aseq i (by omega)
      obtain ⟨d, _, _, hd3⟩ := hi.bsb
      have hpa := seq_pte_addr _ d hd3 hq
      exact tlbT_ap_local n s _ hi i rfl rfl (fun j e => ⟨rfl, rfl, pupd_other _ _ _ _ e⟩) (fun hd => hd)
        (fun hr => hi.aseq i hr) (fun hr => hi.ava i hr)
        (fun hr => by dsimp only; rw [pupd_same, hpa.1]; exact hi.atlb i hr)
    · exact tlbT_ap_local n s _ hi i rfl rfl (fun j e => ⟨rfl, rfl, pupd_other _ _ _ _ e⟩) (fun hd => hd)
        (fun hr => hi.aseq i hr) (fun hr => hi.ava i hr) (fun hr => absurd hr hk)

theorem tlbT_reach_inv (n : Nat) (s : TlbT) (h : TlbTReach n s) : TlbTInv n s := by
  induction h with
  | init => exact tlbT_inv_init n
  | step s s' _ hs ih => exact tlbT_inv_step n s s' ih hs

/-- **Multi-vCPU SMP TLB shootdown safety on x86-64 TSO.** Under every interleaving and every store-buffer
delay, once the BSP has seen all `n` acknowledgements no AP caches the old translation, every AP invalidated
the published page, and coherent memory holds the cleared PTE, so no post-acknowledgement walk can refill the
stale entry. The release ordering of `pte -> addr -> seq` is free on TSO (FIFO store buffer). -/
theorem tso_tlb_shootdown_safe (n : Nat) (s : TlbT) (h : TlbTReach n s) (hd : s.bpc = BPc.done) : (forall i, i < n ->
    s.tlb i = false /\ s.va i = 1) /\ (0 < n -> s.m.mem TLoc.pte = 1) := by
  have hi := tlbT_reach_inv n s h; refine (.intro (fun i hin => ?_) (fun hn => ?_)); have hdn := hi.done hd i hin
  (have r6 : 6 <= (s.apc i).rank := by rw [hdn]; decide); exact (.intro (hi.atlb i (by omega)) (hi.ava i (by omega)))
  have hdn := hi.done hd 0 hn; have hq := hi.aseq 0 (by rw [hdn]; decide)
  have xq1858 := hi.bsb; cases xq1858; rename_i d xq1859; cases xq1859; rename_i _ xq1860; cases xq1860; rename_i _ hd3
  exact (seq_pte_addr _ d hd3 hq).1

/-! ### Lock-free SPSC IPC ring on x86-64 TSO (producer = core 0, consumer = core 1) -/

/-- Ring state on TSO. -/
structure SpscT where
  m : Tso SLoc
  ppc : PPc
  k : Nat
  hp : Nat
  cpc : CPc
  j : Nat
  tl : Nat
  a : Nat
  out : List (Prod Nat Nat)

/-- Boot state. -/
def SpscT.init : SpscT := ⟨⟨fun _ => 0, fun _ => []⟩, PPc.check, 0, 0, CPc.poll, 0, 0, 0, []⟩

/-- One TSO step of either core, or an asynchronous drain of either store buffer. On TSO the release store of
`tail`/`head` and the acquire loads are plain `mov` instructions. -/
inductive SpscTStep (msg : Nat → Prod Nat Nat) (N : Nat) : SpscT → SpscT → Prop where
  | pcheck (s : SpscT) (hpc : s.ppc = PPc.check) :
      SpscTStep msg N s { s with
        hp := s.m.load 0 SLoc.head,
        ppc := if s.k < s.m.load 0 SLoc.head + N then PPc.wA else PPc.check }
  | pwA (s : SpscT) (hpc : s.ppc = PPc.wA) :
      SpscTStep msg N s { s with m := s.m.store 0 (SLoc.slotA (s.k % N)) (msg s.k).1, ppc := PPc.wB }
  | pwB (s : SpscT) (hpc : s.ppc = PPc.wB) :
      SpscTStep msg N s { s with m := s.m.store 0 (SLoc.slotB (s.k % N)) (msg s.k).2, ppc := PPc.pub }
  | ppub (s : SpscT) (hpc : s.ppc = PPc.pub) :
      SpscTStep msg N s { s with m := s.m.store 0 SLoc.tail (s.k + 1), k := s.k + 1, ppc := PPc.check }
  | cpoll (s : SpscT) (hpc : s.cpc = CPc.poll) :
      SpscTStep msg N s { s with
        tl := s.m.load 1 SLoc.tail,
        cpc := if s.j < s.m.load 1 SLoc.tail then CPc.rA else CPc.poll }
  | crA (s : SpscT) (hpc : s.cpc = CPc.rA) :
      SpscTStep msg N s { s with a := s.m.load 1 (SLoc.slotA (s.j % N)), cpc := CPc.rB }
  | crB (s : SpscT) (hpc : s.cpc = CPc.rB) :
      SpscTStep msg N s { s with
        out := s.out ++ [(s.a, s.m.load 1 (SLoc.slotB (s.j % N)))], cpc := CPc.ack }
  | cack (s : SpscT) (hpc : s.cpc = CPc.ack) :
      SpscTStep msg N s { s with m := s.m.store 1 SLoc.head (s.j + 1), j := s.j + 1, cpc := CPc.poll }
  | drain (s : SpscT) (c : Nat) : SpscTStep msg N s { s with m := s.m.drain c }

/-- States reachable on TSO under every interleaving and store-buffer delay. -/
inductive SpscTReach (msg : Nat → Prod Nat Nat) (N : Nat) : SpscT → Prop where
  | init : SpscTReach msg N SpscT.init
  | step (s s' : SpscT) : SpscTReach msg N s → SpscTStep msg N s s' → SpscTReach msg N s'

/-- The producer's `p`-th store in program order (`3m`: word A of message `m`, `3m+1`: word B, `3m+2`: tail). -/
def pstore (msg : Nat → Prod Nat Nat) (N p : Nat) : Prod SLoc Nat :=
  if p % 3 = 0 then (SLoc.slotA ((p / 3) % N), (msg (p / 3)).1)
  else if p % 3 = 1 then (SLoc.slotB ((p / 3) % N), (msg (p / 3)).2)
  else (SLoc.tail, p / 3 + 1)

/-- Producer stores issued so far. -/
def SpscT.issued (s : SpscT) : Nat :=
  3 * s.k + (if s.ppc = PPc.wB then 1 else if s.ppc = PPc.pub then 2 else 0)

/-- Coherent memory after the first `d` producer stores drained (slot facts hold until the slot is reused). -/
def PMem (msg : Nat → Prod Nat Nat) (N : Nat) (mem : SLoc → Nat) (d : Nat) : Prop :=
  mem SLoc.tail = d / 3 ∧
    (∀ m, 3 * m < d → d ≤ 3 * (m + N) → mem (SLoc.slotA (m % N)) = (msg m).1) ∧
    (∀ m, 3 * m + 1 < d → d ≤ 3 * (m + N) + 1 → mem (SLoc.slotB (m % N)) = (msg m).2)

/-- Inductive invariant of the SPSC ring on TSO. -/
structure SpscTInv (msg : Nat → Prod Nat Nat) (N : Nat) (s : SpscT) : Prop where
  psb : ∃ d, d ≤ s.issued ∧ s.m.sb 0 = (List.range' d (s.issued - d)).map (pstore msg N) ∧ PMem msg N s.m.mem d
  csb : s.m.mem SLoc.head ≤ s.j ∧
    s.m.sb 1 = (List.range' (s.m.mem SLoc.head + 1) (s.j - s.m.mem SLoc.head)).map (fun v => (SLoc.head, v))
  others : ∀ c, 2 ≤ c → s.m.sb c = []
  hp_le : s.hp ≤ s.m.mem SLoc.head
  flow_chk : s.ppc = PPc.check → s.k ≤ s.hp + N
  flow_w : s.ppc ≠ PPc.check → s.k < s.hp + N
  cons : s.cpc ≠ CPc.poll → s.j < s.tl ∧ s.tl ≤ s.m.mem SLoc.tail
  cons_a : s.cpc = CPc.rB → s.a = (msg s.j).1
  out_ok : s.out = (List.range (s.j + (if s.cpc = CPc.ack then 1 else 0))).map msg

theorem range'_snoc (d n : Nat) : List.range' d n ++ [d + n] = List.range' d (n + 1) := by
  have := @List.range'_append d n 1 1; simp only [Nat.one_mul, List.range'_succ, List.range'_zero] at this; exact this

theorem pstore_loc (msg : Nat -> Prod Nat Nat) (N p : Nat) : Ne ((pstore msg N p).1) SLoc.head := by
  unfold pstore; split; exact SLoc.noConfusion; split; (iterate 2 exact SLoc.noConfusion)

theorem spscT_issued_le (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscT) (hi : SpscTInv msg N s) : s.issued <= 3 *
    (s.hp + N) := by
  unfold SpscT.issued; (cases e : s.ppc); have := hi.flow_chk e; simp; omega
  all_goals (have := hi.flow_w (by rw [e]; decide); simp; omega)

theorem spscT_pload_head (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscT) (hi : SpscTInv msg N s) : s.m.load 0
    SLoc.head = s.m.mem SLoc.head := by
  apply load_mem
  have xq1861 := hi.psb; cases xq1861; rename_i d xq1862; cases xq1862; rename_i _ xq1863; cases xq1863; rename_i hd _
  intro e he; rw [hd] at he; simp only [List.mem_map] at he
  (cases he; rename_i p xq1864; cases xq1864; rename_i _ xq1865; subst xq1865); exact pstore_loc msg N p

theorem spscT_cload (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscT) (hi : SpscTInv msg N s) (l : SLoc)
    (hl : Ne l SLoc.head) : s.m.load 1 l = s.m.mem l := by
  apply load_mem; intro e he; rw [hi.csb.2] at he; simp only [List.mem_map] at he
  (cases he; rename_i p xq1866; cases xq1866; rename_i _ xq1867; subst xq1867); exact fun h => hl h.symm

/-- A producer store of its next program-order store keeps the producer buffer invariant. -/
theorem spscT_psb_store (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscT) (hi : SpscTInv msg N s) (l : SLoc) (v : Nat)
    (hl : pstore msg N s.issued = (l, v)) (iss' : Nat) (hiss : iss' = s.issued + 1) : exists d, d <= iss' /\
    (s.m.store 0 l v).sb 0 = (List.range' d (iss' - d)).map (pstore msg N) /\ PMem msg N (s.m.store 0 l v).mem d := by
  (have xq1868 := hi.psb; cases xq1868; rename_i d xq1869; cases xq1869; rename_i hd1 xq1870; cases xq1870; rename_i hd2
      hd3); refine (.intro d (.intro (by omega) (.intro ?_ hd3)))
  rw [store_sb_same, hd2, <- hl, hiss, show s.issued + 1 - d = (s.issued - d) + 1
      by omega, <- range'_snoc, List.map_append, show d + (s.issued - d) = s.issued by omega]
  rfl

theorem pmem_drain (msg : Nat -> Prod Nat Nat) (N : Nat) (mem : SLoc -> Nat) (d : Nat) (h : PMem msg N mem d) : PMem msg
    N (memWrite mem (pstore msg N d).1 (pstore msg N d).2) (d + 1) := by
  (cases h; rename_i ht xq1871; cases xq1871; rename_i hA hB); unfold pstore; by_cases r0 : d % 3 = 0
  simp only [r0, reduceIte]; refine (.intro ?_ (.intro (fun m h1 h2 => ?_) (fun m h1 h2 => ?_)))
  rw [memWrite_other _ _ _ _ SLoc.noConfusion, ht]; omega; by_cases e : m = d / 3; subst e; rw [memWrite_same]
  have hne : Ne (SLoc.slotA (m % N)) (SLoc.slotA (d / 3 % N)) := by
    intro he; injection he with he; exact e (mod_eq_close m (d / 3) N (by omega) (by omega) he)
  rw [memWrite_other _ _ _ _ hne]; exact hA m (by omega) (by omega); rw [memWrite_other _ _ _ _ SLoc.noConfusion]; exact
      hB m (by omega) (by omega); by_cases r1 : d % 3 = 1; simp only [r1, reduceIte, Nat.succ_ne_self]; refine
      (.intro ?_ (.intro (fun m h1 h2 => ?_) (fun m h1 h2 => ?_))); rw [memWrite_other _ _ _ _ SLoc.noConfusion, ht];
      omega; rw [memWrite_other _ _ _ _ SLoc.noConfusion]; exact hA m (by omega) (by omega); by_cases e : m = d / 3;
      subst e; rw [memWrite_same]; have hne : Ne (SLoc.slotB (m % N)) (SLoc.slotB (d / 3 % N)) := by
    intro he; injection he with he; exact e (mod_eq_close m (d / 3) N (by omega) (by omega) he)
  rw [memWrite_other _ _ _ _ hne]; exact hB m (by omega) (by omega); simp only [r0, r1, reduceIte]
  refine (.intro ?_ (.intro (fun m h1 h2 => ?_) (fun m h1 h2 => ?_))); rw [memWrite_same]; omega
  rw [memWrite_other _ _ _ _ SLoc.noConfusion]; exact hA m (by omega) (by omega)
  rw [memWrite_other _ _ _ _ SLoc.noConfusion]; exact hB m (by omega) (by omega)

theorem spscT_inv_init (msg : Nat -> Prod Nat Nat) (N : Nat) : SpscTInv msg N SpscT.init := by
  refine (.mk (.intro 0 (.intro (Nat.zero_le _) (.intro rfl ?_))) (.intro (Nat.le_refl _) rfl) (fun c _ => rfl)
      (Nat.le_refl _) ?_ ?_ ?_ ?_ ?_); refine (.intro rfl (.intro (fun m h _ => absurd h (by omega))
      (fun m h _ => absurd h (by omega)))); all_goals simp [SpscT.init]

theorem spscT_inv_step (msg : Nat -> Prod Nat Nat) (N : Nat) (s s' : SpscT) (hi : SpscTInv msg N s)
    (hs : SpscTStep msg N s s') : SpscTInv msg N s' := by
  have hiss := spscT_issued_le msg N s hi; cases hs with
  | pcheck hpc =>
    have hl := spscT_pload_head msg N s hi
    obtain ⟨⟨d, hd1, hd2, hd3⟩, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    have hfc := flow_chk hpc; (have e0 : s.issued = 3 * s.k := by simp [SpscT.issued, hpc]); rw [hl]
    by_cases hc : s.k < s.m.mem SLoc.head + N
    . simp only [hc, reduceIte]
      refine ⟨⟨d, ?_, ?_, hd3⟩, csb, others, by dsimp only; omega, ?_, ?_, cons, cons_a, out_ok⟩
      simp only [SpscT.issued]; simp; omega; simp only [SpscT.issued]; simp only [e0] at hd2; simpa using hd2
      intro h; dsimp only at h; exact absurd h (by decide); intro _; exact hc
    . simp only [hc, reduceIte]
      refine ⟨⟨d, ?_, ?_, hd3⟩, csb, others, by dsimp only; omega, ?_, ?_, cons, cons_a, out_ok⟩
      simp only [SpscT.issued]; simp; omega; simp only [SpscT.issued]; simp only [e0] at hd2; simpa using hd2
      intro _; dsimp only; omega; intro h; exact absurd rfl h
  | pwA hpc =>
    obtain ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    have fw := flow_w (by rw [hpc]; decide); have hiss0 : s.issued = 3 * s.k := by simp [SpscT.issued, hpc]
    have hl : pstore msg N s.issued = (SLoc.slotA (s.k % N), (msg s.k).1) := by
      rw [hiss0]; unfold pstore; simp only [show 3 * s.k % 3 = 0 by omega, show 3 * s.k / 3 = s.k by omega, reduceIte]
    refine ⟨spscT_psb_store msg N s ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ _ _ hl _
      (by simp [SpscT.issued, hpc]), ?_, ?_, hp_le, ?_, ?_, cons, cons_a, out_ok⟩
    dsimp only; rw [store_sb_other _ _ _ _ _ (by decide)]; exact csb
    intro c hc; dsimp only; rw [store_sb_other _ _ _ _ _ (by omega)]; exact others c hc
    intro h; dsimp only at h; exact absurd h (by decide); intro _; exact fw
  | pwB hpc =>
    obtain ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    have fw := flow_w (by rw [hpc]; decide); have hiss0 : s.issued = 3 * s.k + 1 := by simp [SpscT.issued, hpc]
    have hl : pstore msg N s.issued = (SLoc.slotB (s.k % N), (msg s.k).2) := by
      rw [hiss0]; unfold pstore
      simp only
          [show (3 * s.k + 1) % 3 = 1 by omega, show (3 * s.k + 1) / 3 = s.k by omega, reduceIte, Nat.succ_ne_self]
    refine ⟨spscT_psb_store msg N s ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ _ _ hl _
      (by simp [SpscT.issued, hpc]), ?_, ?_, hp_le, ?_, ?_, cons, cons_a, out_ok⟩
    dsimp only; rw [store_sb_other _ _ _ _ _ (by decide)]; exact csb
    intro c hc; dsimp only; rw [store_sb_other _ _ _ _ _ (by omega)]; exact others c hc
    intro h; dsimp only at h; exact absurd h (by decide); intro _; exact fw
  | ppub hpc =>
    obtain ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    have fw := flow_w (by rw [hpc]; decide); have hiss0 : s.issued = 3 * s.k + 2 := by simp [SpscT.issued, hpc]
    have hl : pstore msg N s.issued = (SLoc.tail, s.k + 1) := by
      rw [hiss0]; unfold pstore
      simp only [show (3 * s.k + 2) % 3 = 2 by omega, show (3 * s.k + 2) / 3 = s.k by omega, ↓reduceIte,
        Nat.add_one_ne_zero, show (2 : Nat) ≠ 1 by decide]
    refine ⟨spscT_psb_store msg N s ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ _ _ hl _
      (by simp [SpscT.issued, hpc]; omega), ?_, ?_, hp_le, ?_, ?_, ?_, cons_a, out_ok⟩
    dsimp only; rw [store_sb_other _ _ _ _ _ (by decide)]; exact csb
    intro c hc; dsimp only; rw [store_sb_other _ _ _ _ _ (by omega)]; exact others c hc; intro _; dsimp only; omega
    intro h; exact absurd rfl h; intro hc; exact cons hc
  | cpoll hpc =>
    have hl := spscT_cload msg N s hi SLoc.tail SLoc.noConfusion
    obtain ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    rw [hl]
    refine ⟨psb, csb, others, hp_le, flow_chk, flow_w, ?_, ?_, ?_⟩
    . intro hc; dsimp only at hc |-; split at hc
      · rename_i hy; exact ⟨hy, Nat.le_refl _⟩
      exact absurd rfl hc
    intro h; dsimp only at h; split at h <;> exact absurd h (by decide); dsimp only; rw [out_ok, hpc]
    have e : (if (if s.j < s.m.mem SLoc.tail then CPc.rA else CPc.poll) = CPc.ack then 1 else 0) = 0 := by split <;> rfl
    rw [e]; rfl
  | crA hpc =>
    have hl := spscT_cload msg N s hi (SLoc.slotA (s.j % N)) SLoc.noConfusion
    obtain ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    obtain ⟨c1, c2⟩ := cons (by rw [hpc]; decide)
    obtain ⟨d, hd1, _, ht, hA, _⟩ := psb
    have hv : s.m.mem (SLoc.slotA (s.j % N)) = (msg s.j).1 := hA s.j (by omega) (by omega)
    refine ⟨⟨d, hd1, by assumption, ht, hA, by assumption⟩, csb, others, hp_le, flow_chk, flow_w,
      fun _ => ⟨c1, c2⟩, ?_, ?_⟩
    intro _; dsimp only; rw [hl, hv]; dsimp only; rw [out_ok, hpc]; rfl
  | crB hpc =>
    have hl := spscT_cload msg N s hi (SLoc.slotB (s.j % N)) SLoc.noConfusion
    obtain ⟨psb, csb, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    obtain ⟨c1, c2⟩ := cons (by rw [hpc]; decide)
    obtain ⟨d, hd1, hd2, ht, hA, hB⟩ := psb
    have hv : s.m.mem (SLoc.slotB (s.j % N)) = (msg s.j).2 := hB s.j (by omega) (by omega)
    refine ⟨⟨d, hd1, hd2, ht, hA, hB⟩, csb, others, hp_le, flow_chk, flow_w, fun _ => ⟨c1, c2⟩, ?_, ?_⟩
    intro h; dsimp only at h; exact absurd h (by decide); dsimp only; rw [out_ok, hpc, hl, hv, cons_a hpc]
    simp only [show (CPc.rB = CPc.ack) = False from
        by simp, ite_false, ite_true, Nat.add_zero, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  | cack hpc =>
    obtain ⟨psb, ⟨cs1, cs2⟩, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    have em : (s.m.store 1 SLoc.head (s.j + 1)).mem = s.m.mem := rfl
    refine ⟨?_, ⟨?_, ?_⟩, ?_, by dsimp only; rw [em]; exact hp_le, flow_chk, flow_w, ?_, ?_, ?_⟩
    · obtain ⟨d, hd1, hd2, hd3⟩ := psb
      exact ⟨d, hd1, by dsimp only; rw [store_sb_other _ _ _ _ _ (by decide)]; exact hd2, by dsimp only; rw [em]; exact hd3⟩
    dsimp only; rw [em]; omega
    · dsimp only
      rw [em, store_sb_same, cs2, show s.j + 1 - s.m.mem SLoc.head = (s.j - s.m.mem SLoc.head) + 1 by omega,
        ← range'_snoc, List.map_append, show s.m.mem SLoc.head + 1 + (s.j - s.m.mem SLoc.head) = s.j + 1 by omega]
      rfl
    intro c hc; dsimp only; rw [store_sb_other _ _ _ _ _ (by omega)]; exact others c hc; intro h; exact absurd rfl h
    intro h; dsimp only at h; exact absurd h (by decide); dsimp only; rw [out_ok, hpc]; rfl
  | drain c =>
    obtain ⟨⟨d, hd1, hd2, hd3⟩, ⟨cs1, cs2⟩, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩ := hi
    rcases c with _ | _ | c
    · by_cases hdi : d = s.issued
      · rw [drain_nil _ _ (by rw [hd2, hdi]; simp)]
        exact ⟨⟨d, hd1, hd2, hd3⟩, ⟨cs1, cs2⟩, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩
      . have hcons : s.m.sb 0 = ((pstore msg N d).1, (pstore msg N d).2) :: (List.range' (d + 1)
            (s.issued - (d + 1))).map (pstore msg N) := by
          rw [hd2, show s.issued - d = (s.issued - (d + 1)) + 1 by omega, List.range'_succ]; rfl
        rw [drain_cons _ _ _ _ _ hcons]; have hmd := pmem_drain msg N _ d hd3
        have hh : memWrite s.m.mem (pstore msg N d).1 (pstore msg N d).2 SLoc.head = s.m.mem SLoc.head := memWrite_other
            _ _ _ _ (fun h => pstore_loc msg N d h.symm)
        refine ⟨⟨d + 1, (show d + 1 ≤ s.issued by omega), (by dsimp only; rw [pupd_same]; rfl), hmd⟩, ⟨?_, ?_⟩, ?_, ?_,
          flow_chk,
          flow_w, ?_, cons_a, out_ok⟩
        dsimp only; rw [hh]; exact cs1; dsimp only; rw [hh, pupd_other _ _ _ _ (by decide)]; exact cs2
        intro c hc; dsimp only; rw [pupd_other _ _ _ _ (by omega)]; exact others c hc; dsimp only; rw [hh]; exact hp_le
        · intro hc; dsimp only
          obtain ⟨c1, c2⟩ := cons hc
          rw [hmd.1]; rw [hd3.1] at c2; exact ⟨c1, by omega⟩
    · by_cases hj : s.j = s.m.mem SLoc.head
      . rw [drain_nil _ _ (by rw [cs2, <- hj]; simp)]
        exact ⟨⟨d, hd1, hd2, hd3⟩, ⟨cs1, cs2⟩, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩
      . have hcons : s.m.sb 1 = (SLoc.head, s.m.mem SLoc.head + 1) :: (List.range' (s.m.mem SLoc.head + 2)
            (s.j - (s.m.mem SLoc.head + 1))).map (fun v => (SLoc.head, v)) := by
          rw [cs2, show s.j - s.m.mem SLoc.head = (s.j - (s.m.mem SLoc.head + 1)) + 1 by omega, List.range'_succ]; rfl
        rw [drain_cons _ _ _ _ _ hcons]
        have nh : forall l, Ne l SLoc.head -> memWrite s.m.mem SLoc.head (s.m.mem SLoc.head + 1) l = s.m.mem
            l := fun l hl => memWrite_other _ _ _ _ hl
        refine ⟨⟨d, hd1, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, flow_chk, flow_w, ?_, cons_a, out_ok⟩
        dsimp only; rw [pupd_other _ _ _ _ (by decide)]; exact hd2
        · obtain ⟨t1, t2, t3⟩ := hd3
          refine ⟨?_, fun m h1 h2 => ?_, fun m h1 h2 => ?_⟩
          dsimp only; rw [nh _ SLoc.noConfusion]; exact t1; dsimp only; rw [nh _ SLoc.noConfusion]; exact t2 m h1 h2
          dsimp only; rw [nh _ SLoc.noConfusion]; exact t3 m h1 h2
        dsimp only; rw [memWrite_same]; omega; dsimp only; rw [memWrite_same, pupd_same]
        intro c hc; dsimp only; rw [pupd_other _ _ _ _ (by omega)]; exact others c hc
        dsimp only; rw [memWrite_same]; omega; intro hc; dsimp only; rw [nh _ SLoc.noConfusion]; exact cons hc
    · rw [drain_nil _ _ (others (c + 2) (by omega))]
      exact ⟨⟨d, hd1, hd2, hd3⟩, ⟨cs1, cs2⟩, others, hp_le, flow_chk, flow_w, cons, cons_a, out_ok⟩

theorem spscT_reach_inv (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscT) (h : SpscTReach msg N s) : SpscTInv msg N
    s := by
  induction h with
  | init => exact spscT_inv_init msg N
  | step s s' _ hs ih => exact spscT_inv_step msg N s s' ih hs

/-- **Lock-free SPSC IPC ring linearizability on x86-64 TSO.** Under every interleaving of the two cores and
every delay of either FIFO store buffer, the consumer delivers exactly the published descriptor stream in order
(zero torn reads) and the producer only rewrites a slot after the descriptor `N` positions earlier was consumed. -/
theorem tso_spsc_ring_linearizable (msg : Nat -> Prod Nat Nat) (N : Nat) (s : SpscT) (h : SpscTReach msg N s) : s.out =
    (List.range s.out.length).map msg /\ ((s.ppc = PPc.wA \/ s.ppc = PPc.wB) -> s.k < s.j + N) := by
  have hi := spscT_reach_inv msg N s h; refine (.intro ?_ (fun hw => ?_)); rw [hi.out_ok]; simp
  have := hi.flow_w (by rcases hw with hw | hw <;> rw [hw] <;> decide); have := hi.hp_le; have := hi.csb.1; omega

/-! ## 5. Non-vacuity witnesses: the proved protocols really run -/

/-- A concrete descriptor stream for the witnesses. -/
def demoMsg (i : Nat) : Prod Nat Nat := (100 + i, 200 + i)

/-- On ARMv8 the consumer receives the first descriptor through a 2-slot ring. -/
theorem arm_spsc_delivery_witness : exists s, SpscReach demoMsg 2 s /\ s.out = [demoMsg 0] := by
  have r1 := SpscReach.step _ _ SpscReach.init (SpscStep.pcheck (msg := demoMsg) (N := 2) _ 0 rfl
      (.intro (by decide) (by decide))); have r2 := SpscReach.step _ _ r1 (SpscStep.pwA _ (by decide)); have
      r3 := SpscReach.step _ _ r2 (SpscStep.pwB _ (by decide)); have r4 := SpscReach.step _ _ r3
      (SpscStep.ppub _ (by decide)); have r5 := SpscReach.step _ _ r4 (SpscStep.cpoll _ 1 (by decide)
      (.intro (by decide) (by decide))); have r6 := SpscReach.step _ _ r5 (SpscStep.crA _ 1 (by decide)
      (.intro (by decide) (by decide))); have r7 := SpscReach.step _ _ r6 (SpscStep.crB _ 1 (by decide)
      (.intro (by decide) (by decide))); exact (.intro _ (.intro r7 (by decide)))

/-- On x86-64 TSO the same delivery happens once the producer's buffer drains. -/
theorem tso_spsc_delivery_witness : exists s, SpscTReach demoMsg 2 s /\ s.out = [demoMsg 0] := by
  have r1 := SpscTReach.step _ _ SpscTReach.init (SpscTStep.pcheck (msg := demoMsg) (N := 2) _ rfl); have
      r2 := SpscTReach.step _ _ r1 (SpscTStep.pwA _ (by decide)); have r3 := SpscTReach.step _ _ r2
      (SpscTStep.pwB _ (by decide)); have r4 := SpscTReach.step _ _ r3 (SpscTStep.ppub _ (by decide)); have
      r5 := SpscTReach.step _ _ r4 (SpscTStep.drain _ 0); have r6 := SpscTReach.step _ _ r5 (SpscTStep.drain _ 0); have
      r7 := SpscTReach.step _ _ r6 (SpscTStep.drain _ 0); have r8 := SpscTReach.step _ _ r7
      (SpscTStep.cpoll _ (by decide)); have r9 := SpscTReach.step _ _ r8 (SpscTStep.crA _ (by decide)); have
      r10 := SpscTReach.step _ _ r9 (SpscTStep.crB _ (by decide)); exact (.intro _ (.intro r10 (by decide)))

/-- The fenced ARMv8 shootdown completes (so `arm_tlb_shootdown_safe` is not vacuous). -/
theorem arm_tlb_fenced_done_witness : exists s, TlbReach true true 1 s /\ s.bpc = BPc.done /\ s.tlb 0 = false := by
  have r1 := TlbReach.step _ _ TlbReach.init (TlbStep.bpte (bspFence := true) (apFence := true) (n := 1) _ rfl); have
      r2 := TlbReach.step _ _ r1 (TlbStep.bep _ rfl); have r3 := TlbReach.step _ _ r2 (TlbStep.baddr _ rfl); have
      r4 := TlbReach.step _ _ r3 (TlbStep.bfence _ rfl); have r5 := TlbReach.step _ _ r4 (TlbStep.bseq _ rfl); have
      r6 := TlbReach.step _ _ r5 (TlbStep.apoll _ 0 1 (by decide) rfl (.intro (by decide) (by decide))); have
      r7 := TlbReach.step _ _ r6 (TlbStep.afence _ 0 (by decide) (by decide)); have r8 := TlbReach.step _ _ r7
      (TlbStep.araddr _ 0 1 (by decide) (by decide) (.intro (by decide) (by decide))); have r9 := TlbReach.step _ _ r8
      (TlbStep.ainv _ 0 (by decide) (by decide)); have r10 := TlbReach.step _ _ r9
      (TlbStep.afence2 _ 0 (by decide) (by decide)); have r11 := TlbReach.step _ _ r10
      (TlbStep.asack _ 0 (by decide) (by decide)); have r12 := TlbReach.step _ _ r11
      (TlbStep.bwait _ 0 1 (by decide) (by decide) (.intro (by decide) (by decide))); have r13 := TlbReach.step _ _ r12
      (TlbStep.bdone _ (by decide)); exact (.intro _ (.intro r13 (.intro rfl (by decide))))

/-- The TSO shootdown completes after the AP's acknowledgement drains. -/
theorem tso_tlb_done_witness : exists s, TlbTReach 1 s /\ s.bpc = BPc.done /\ s.tlb 0 = false := by
  have r1 := TlbTReach.step _ _ TlbTReach.init (TlbTStep.bpte (n := 1) _ rfl); have r2 := TlbTReach.step _ _ r1
      (TlbTStep.bep _ rfl); have r3 := TlbTReach.step _ _ r2 (TlbTStep.baddr _ rfl); have r4 := TlbTReach.step _ _ r3
      (TlbTStep.bfence _ rfl); have r5 := TlbTReach.step _ _ r4 (TlbTStep.bseq _ rfl); have r6 := TlbTReach.step _ _ r5
      (TlbTStep.drain _ 0); have r7 := TlbTReach.step _ _ r6 (TlbTStep.drain _ 0); have r8 := TlbTReach.step _ _ r7
      (TlbTStep.drain _ 0); have r9 := TlbTReach.step _ _ r8 (TlbTStep.drain _ 0); have r10 := TlbTReach.step _ _ r9
      (TlbTStep.apoll _ 0 (by decide) rfl); have r11 := TlbTReach.step _ _ r10
      (TlbTStep.afence _ 0 (by decide) (by decide)); have r12 := TlbTReach.step _ _ r11
      (TlbTStep.araddr _ 0 (by decide) (by decide)); have r13 := TlbTReach.step _ _ r12
      (TlbTStep.ainv _ 0 (by decide) (by decide)); have r14 := TlbTReach.step _ _ r13
      (TlbTStep.afence2 _ 0 (by decide) (by decide) (by unfold Tso.Fenced; decide)); have r15 := TlbTReach.step _ _ r14
      (TlbTStep.asack _ 0 (by decide) (by decide)); have r16 := TlbTReach.step _ _ r15 (TlbTStep.drain _ 1); have
      r17 := TlbTReach.step _ _ r16 (TlbTStep.bwait _ 0 (by decide) (by decide)); have r18 := TlbTReach.step _ _ r17
      (TlbTStep.bdone _ (by decide)); exact (.intro _ (.intro r18 (.intro rfl (by decide))))

end AlienOS.Smp
