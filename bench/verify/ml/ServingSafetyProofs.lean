/- Serving-safety model of the Alien-ML TP4 OpenAI-compatible server and engine:
   the continuous-batching scheduler of `lib/ml/tp4_oai_server.aln`
   (`aged-pf-key`, `insert-aged-pf`, `sort-aged-pf`, `'fcfs`, `collect-pf-rids`,
   `plan-prefills`, `try-admit-one`, `ensure-decode-block`, `apply-prefill-adv`,
   `release-seq`, `tp4-sched-abort`, `tp4-sched-leak-check`) over the refcounted
   radix KV cache of `lib/ml/llama3_scheduler.aln` (`rx-acquire`, `rx-release`,
   `rx-alloc`, `rx-insert`, `rx-mark-ready`, `rx-drop`, `rx-evict-all`), and the
   bucket and DMA helpers of `lib/ml/tp4_awq_engine.aln` (`tp4-ceil-bucket`,
   `tp4-bucket-of`, `tp4-buckets`, `tp4-batch-dma-ar-add`).

   Pure Lean 4 `Init` only (no Mathlib). What is proved (0 sorry, 0 axiom, 0 admit):
   1. Aged-SRPF.  The credit `if wait >= 10^12 / rate then 10^12 else wait * rate`
      is monotone in the wait, strictly increasing at every unsaturated wait, and
      capped at `10^12`, so the key `rem - credit` improves strictly while waiting
      and stays in `[rem - 10^12, rem]`.  Alien `fx+`/`fx-`/`fx*` wrap modulo
      `2^61`; for ANY wait, including waits beyond `2^61`, every materialized value
      is a 61-bit fixnum, so the wrapped machine key equals the exact key (no
      sign flip), while the unclamped key `rem - wait * rate` provably wraps at a
      representable wait and would starve the oldest request.  The stable
      insertion sort yields an ascending, complete order, and an admitted request
      strictly precedes every competitor submitted `rem / rate + 1` or more steps
      after it, so its post-admission wait is bounded by the remaining work of the
      finitely many earlier requests, whatever is admitted later
      (`aged_srpf_bounded_wait`).
   2. FCFS.  Admissions append to `'running` and every other change filters, so
      the set of requests ahead of `R` only shrinks: ranks never grow and stay
      below `max-seqs`, relative admission order is preserved, `plan-prefills`
      never exceeds the step budget, the prompt or the per-request cap, the head
      always progresses, and the post-admission wait is bounded by the remaining
      prompt ahead of `R` when it was admitted (`fcfs_bounded_wait`).
   3. KV block conservation.  For every transition (submit, ready-prefix acquire,
      pending-block insert, private and decode allocation, mark-ready, unref,
      pending-block drop, private free, retire, eviction of an unreferenced ready
      node), the invariant `free + Σ private + #radix nodes = total`, exact
      refcounts, no dangling reference, unique node ids and "a pending node is
      held once, by its owner" is preserved (`pstep_inv`, `kv_zero_leak` from the
      empty pool), and from ANY invariant state, dropping pending blocks,
      finishing or aborting every sequence (mid-prefill included) and evicting the
      cache restores `free = total` with zero nodes (`kv_drain_restores_all`).
   4. Padded `SHM_DMA_AR_ASYNC`.  `np = if cap >= 131072 then max n 131072 else n`
      satisfies `n ≤ cap → np ≤ cap`, `cap ≥ 131072 → np ≥ 131072`, is the least
      such length, and every tail index `j ∈ [n, np)` is in bounds and never a
      reader index `i < n`: the reduced prefix equals the unpadded reduction
      regardless of stale tail data (`ar_tail_noninterference`).
   5. `tp4-ceil-bucket`.  For EVERY `tmax ∈ [1, 2048]` the result is the smallest
      member `b` of the canonical 24-bucket list with `tmax ≤ b ≤ 2048`, even
      whenever `tmax ≥ 2` (hence for `tmax ≥ 12`), so the mb=2 halves `b / 2`
      lose zero tokens; out-of-range `tmax` fails closed and `tp4-buckets` covers
      every step size up to `tmax`.
   6. LIFO KV-pressure preemption (`preempt-seq`, `relieve-kv`, `plan-decodes`).
      The victim's `release-seq` (drop its pending nodes, release its ready
      references, free its private blocks) leaves it live with zero blocks and zero
      references, touches no other sequence and always exists (`release_seq`,
      `preempt_exists`: at least its private blocks return to the free list), so
      every interleaving of transitions and preemptions from the empty pool keeps
      `PoolInv` and drains to `free = total` (`kv_zero_leak_preempt`,
      `kv_drain_after_preempts`).  The allocation-retry loop is total for ANY
      allocator outcome, including victims that free zero blocks: every `'retry`
      shortens `running` by one, so at most `running.length` victims are
      preempted before the block is allocated, `rid` itself is requeued (`'self`)
      or finished with "length" (`'fail`), and `rid` is never a retry victim
      (`relieve_retries_le`, `relieve_accounting`, `relieve_rid`).  Folding the
      `gen - gbase` outstanding tokens of the newest-first `'out` into the prompt
      makes it exactly `prompt ++ generated` (zero lost or duplicated tokens),
      with `new_plen + (max_new - gen) = orig_plen + max_new` and an unchanged next
      decode position `plen + (gen - gbase) - 1` (`preempt_toks_exact`,
      `preempt_budget`, `preempt_decode_pos`, `tok_conserved`), and within one
      `plan-decodes` pass the LIFO victim never already holds a decode segment
      (`lifo_victim_not_scheduled`, `lifo_retry_shape`).

   Abstraction boundary (what the model does not cover):
   - Admission.  `admit-waiting` / `try-admit-one` may admit a later request before
     an earlier one (KV out of memory, or `rx-match` returning `'wait` on another
     owner's in-flight prefix block); the starvation bounds start at admission.
   - Radix tree shape.  Parent links, `nchild`, child keys, LRU clocks and the
     `owner` check of `rx-match` are not modelled.  `evict` removes any
     unreferenced ready node, a superset of `rx-evict-all` / `rx-alloc`, which
     only evict unreferenced ready LEAVES, so conservation holds a fortiori.
   - Pending blocks.  `drop` models `rx-drop` of a pending node by its owner.  The
     code drops without checking the refcount; the invariant proves the refcount
     is 1 there, relying on `try-admit-one` never acquiring another owner's
     pending node (it stops at the first pending block and inserts only fresh
     nodes after it).  `acquire` and `unref` are restricted to ready nodes
     accordingly.
   - Dedup.  The duplicate path of `insert-pend-blocks` (alloc a block, find an
     equal node, free the block, acquire the node) is the net `acquire`.
   - Fixnum bounds.  `rem`, `rate` and the step counters are assumed to be
     non-negative fixnums, as they are in the scheduler.
   - Preemption.  `Preempt` abstracts `release-seq` by its effect on the pool (a
     run of drops, releases and the private free for one sequence); the queue
     moves (`'running` to the head of `'waiting`) and the re-admission are the
     scheduler bookkeeping above.  A sequence's `'blocks` are laid out as
     `radix ++ pend ++ private` (`'nodes` blocks, then `'pend-nodes` blocks, then
     private blocks), so `release-seq` frees exactly
     `drop (|nodes| + |pend-nodes|) blocks` as private blocks, after `rx-drop` of
     the pending nodes and `rx-release` of the radix nodes; `Req.priv` counts that
     private suffix and `Req.refs` the two node lists.  `relieveLoop` abstracts `ensure-decode-block`
     as an arbitrary oracle on the running list and assumes unique running ids
     for `relieve_rid`.  The token model assumes `'out` holds every generated
     token newest-first (`'gen = |out|`).
-/

namespace AlienML.ServingSafety

/-! ## 1. Aged-SRPF priority key (`aged-pf-key`, `insert-aged-pf`, `sort-aged-pf`) -/

/-- The aging credit cap `1000000000000` of `aged-pf-key`. -/
def CAP : Int := 1000000000000

/-- Alien `i64` values are 61-bit fixnums: `fx+`, `fx-` and `fx*` wrap modulo `2^61`
    (they never trap and never promote to a BigInt). -/
def FIX_MIN : Int := -1152921504606846976
def FIX_MAX : Int := 1152921504606846975

/-- `x` is representable as an Alien 61-bit fixnum. -/
def InFix (x : Int) : Prop := FIX_MIN ≤ x ∧ x ≤ FIX_MAX

/-- The value an unchecked 61-bit fixnum operation stores for an exact result `x`. -/
def wrap61 (x : Int) : Int := (x + 1152921504606846976) % 2305843009213693952 - 1152921504606846976

/-- `rate = imax 1 age-rate`. -/
def rateOf (ageRate : Int) : Int := max 1 ageRate

/-- `wait = imax 0 (steps - submit-step)`. -/
def waitOf (steps submit : Int) : Int := max 0 (steps - submit)

/-- `max-w = 1000000000000 / rate`. -/
def maxW (rate : Int) : Int := CAP / rate

/-- `credit = if wait >= max-w then 1000000000000 else wait * rate`. -/
def credit (wait rate : Int) : Int := if maxW rate ≤ wait then CAP else wait * rate

/-- `aged-pf-key = rem - credit`: smaller keys are prefilled first. -/
def agedKey (rem wait rate : Int) : Int := rem - credit wait rate

theorem credit_saturated (w rate : Int) (hw : maxW rate ≤ w) : credit w rate = CAP := by
  unfold credit; split <;> first | rfl | omega

theorem credit_unsat (w rate : Int) (hw : w < maxW rate) : credit w rate = w * rate := by
  unfold credit; split <;> first | rfl | omega

theorem rateOf_ge_one (a : Int) : 1 ≤ rateOf a := by
  unfold rateOf; omega

theorem rateOf_eq (a : Int) (h : 1 ≤ a) : rateOf a = a := by
  unfold rateOf; omega

theorem waitOf_nonneg (s u : Int) : 0 ≤ waitOf s u := by
  unfold waitOf; omega

theorem waitOf_eq (s u : Int) (h : u ≤ s) : waitOf s u = s - u := by
  unfold waitOf; omega

/-- Below saturation the product `wait * rate` leaves at least one full `rate` of
    headroom under the cap, so the multiplication can never overflow. -/
theorem unsat_mul_headroom (w rate : Int) (hr : 1 ≤ rate) (hw : w < maxW rate) :
    w * rate + rate ≤ CAP := by
  have h2 := Int.mul_le_mul_of_nonneg_right (show w + 1 <= maxW rate by omega) (show (0 : Int) <= rate by omega)
  rw [maxW, Int.add_mul, Int.one_mul] at h2; have := Int.ediv_mul_le CAP (show Not (rate = 0) by omega); omega

theorem credit_nonneg (w rate : Int) (hw : 0 ≤ w) (hr : 1 ≤ rate) : 0 ≤ credit w rate := by
  unfold credit CAP; split; omega; exact Int.mul_nonneg hw (by omega)

/-- The credit never exceeds the cap, however large the wait. -/
theorem credit_le_cap (w rate : Int) (hr : 1 ≤ rate) : credit w rate ≤ CAP := by
  unfold credit; split; omega; have := unsat_mul_headroom w rate hr (by omega); omega

theorem credit_lt_cap_of_unsat (w rate : Int) (hr : 1 ≤ rate) (hw : w < maxW rate) :
    credit w rate < CAP := by rw [credit_unsat w rate hw]; have := unsat_mul_headroom w rate hr hw; omega

/-- One more step of waiting strictly raises the credit while unsaturated. -/
theorem credit_step_strict (w rate : Int) (hr : 1 ≤ rate) (hw : w < maxW rate) :
    credit w rate < credit (w + 1) rate := by
  have hh := unsat_mul_headroom w rate hr hw
  rw [credit_unsat w rate hw, credit]; split; omega; rw [Int.add_mul, Int.one_mul]; omega

/-- The credit is monotone in the wait. -/
theorem credit_mono (w w' rate : Int) (hr : 1 ≤ rate) (h : w ≤ w') :
    credit w rate ≤ credit w' rate := by
  rw [credit.eq_1 w']; split; exact credit_le_cap w rate hr
  rw [credit_unsat w rate (by omega)]; exact Int.mul_le_mul_of_nonneg_right h (by omega)

/-- Strict monotonicity: from any unsaturated wait, every longer wait earns strictly
    more credit. -/
theorem credit_strict_mono (w w' rate : Int) (hr : 1 ≤ rate) (h : w < w') (hu : w < maxW rate) :
    credit w rate < credit w' rate := by
  rw [credit.eq_1 w']; split; exact credit_lt_cap_of_unsat w rate hr hu
  rw [credit_unsat w rate (by omega)]; exact Int.mul_lt_mul_of_pos_right h (by omega)

/-- Strict priority improvement: a request that keeps waiting gets a strictly
    smaller (better) key until its credit saturates. -/
theorem agedKey_strict_anti (rem w w' rate : Int) (hr : 1 ≤ rate) (h : w < w') (hu : w < maxW rate) :
    agedKey rem w' rate < agedKey rem w rate := by unfold agedKey; have := credit_strict_mono w w' rate hr h hu; omega

theorem agedKey_anti (rem w w' rate : Int) (hr : 1 ≤ rate) (h : w ≤ w') :
    agedKey rem w' rate ≤ agedKey rem w rate := by
  unfold agedKey; have := credit_mono w w' rate hr h; omega

/-- Aging is bounded: the key never drops below `rem - CAP` and never rises above `rem`. -/
theorem agedKey_bounds (rem w rate : Int) (hw : 0 ≤ w) (hr : 1 ≤ rate) :
    rem - CAP ≤ agedKey rem w rate ∧ agedKey rem w rate ≤ rem := by
  unfold agedKey; have := credit_le_cap w rate hr; have := credit_nonneg w rate hw hr; omega

theorem agedKey_saturated (rem w rate : Int) (hw : maxW rate ≤ w) :
    agedKey rem w rate = rem - CAP := by unfold agedKey; rw [credit_saturated w rate hw]

/-- No wrap: for ANY non-negative wait and any fixnum `rem` and `rate`, every value
    `aged-pf-key` materializes (the quotient, the product when it is computed, the
    credit and the key) is a 61-bit fixnum, so no `fx*` / `fx-` ever wraps. -/
theorem agedKey_no_fixnum_wrap (rem w rate : Int) (h0 : 0 ≤ rem) (h1 : rem ≤ FIX_MAX)
    (hw : 0 ≤ w) (hr : 1 ≤ rate) (hr2 : rate ≤ FIX_MAX) :
    InFix (maxW rate) ∧ (w < maxW rate → InFix (w * rate)) ∧
      InFix (credit w rate) ∧ InFix (agedKey rem w rate) := by
  have hq : maxW rate <= CAP := Int.ediv_le_self rate (by decide)
  have hq0 : 0 <= maxW rate := Int.ediv_nonneg (by decide) (by omega)
  have hc := credit_le_cap w rate hr; have hc0 := credit_nonneg w rate hw hr; have hb := agedKey_bounds rem w rate hw hr
  have hm := fun hu => unsat_mul_headroom w rate hr hu; have hn := Int.mul_nonneg hw (show (0 : Int) <= rate by omega)
  unfold InFix FIX_MIN FIX_MAX CAP at *
  exact And.intro (by omega) (And.intro (fun hu => have := hm hu; And.intro (by omega) (by omega))
    (And.intro (by omega) (by omega)))

/-- The wait is a fixnum (no wrap in `fx-`) whenever the step counters are. -/
theorem waitOf_no_fixnum_wrap (s u : Int) (hs : 0 ≤ s ∧ s ≤ FIX_MAX) (hu : 0 ≤ u ∧ u ≤ FIX_MAX) :
    wrap61 (s - u) = s - u ∧ InFix (waitOf s u) := by
  unfold wrap61 InFix waitOf FIX_MIN; unfold FIX_MAX at hs hu ⊢; omega

theorem wrap61_id (x : Int) (h : InFix x) : wrap61 x = x := by unfold InFix FIX_MIN FIX_MAX at h; unfold wrap61; omega

/-- No sign flip: the machine key computed with wrapping `fx*` and `fx-` equals the
    exact key and never exceeds `rem`, so no extreme wait can push the oldest
    request behind fresh ones. -/
theorem agedKey_no_sign_flip (rem w rate : Int) (h0 : 0 ≤ rem) (h1 : rem ≤ FIX_MAX)
    (hw : 0 ≤ w) (hr : 1 ≤ rate) (hr2 : rate ≤ FIX_MAX) :
    wrap61 (rem - wrap61 (credit w rate)) = agedKey rem w rate ∧ agedKey rem w rate ≤ rem := by
  have H := agedKey_no_fixnum_wrap rem w rate h0 h1 hw hr hr2
  rw [wrap61_id _ H.2.2.1]; exact And.intro (wrap61_id _ H.2.2.2) (agedKey_bounds rem w rate hw hr).2

/-- Non-vacuity: the unclamped key `rem - wait * rate` really wraps. At the fixnum
    wait `3 * 2^53` with `rate = 64` the product `3 * 2^59` wraps to `-2^59`, so the
    oldest request would get the key `1 + 2^59`, WORSE than every fresh request
    (it would starve), while the clamped key is `1 - CAP`. -/
theorem unclamped_key_wraps :
    InFix 27021597764222976 ∧ wrap61 (27021597764222976 * 64) = -576460752303423488 ∧
      wrap61 (1 - wrap61 (27021597764222976 * 64)) = 576460752303423489 ∧
      agedKey 1 27021597764222976 64 = 1 - CAP := by
  refine ⟨by unfold InFix FIX_MIN FIX_MAX; decide, by decide, by decide, ?_⟩
  exact agedKey_saturated 1 _ 64 (by unfold maxW CAP; decide)

/-- A request `R` (remaining `r`, submitted at step `s`) strictly precedes every
    competitor with at least one remaining token that was submitted `D` or more
    steps later, `D * rate ≥ r`, for as long as `R` is unsaturated. -/
theorem aged_beats_late (r r' s a t rate : Int) (hr' : 1 ≤ r')
    (hsa : s ≤ a) (hD : r ≤ (a - s) * rate) (hu : t - s < maxW rate) :
    agedKey r (t - s) rate < agedKey r' (t - a) rate := by
  unfold agedKey; rw [credit_unsat _ rate hu, credit_unsat _ rate (by omega)]
  have e : (t - s) * rate = (t - a) * rate + (a - s) * rate := by rw [<- Int.add_mul]; congr 1; omega
  omega

/-- `D = r / rate + 1` is always a sufficient submission window. -/
theorem window_sufficient (r rate : Int) (hr : 1 ≤ rate) : r < (r / rate + 1) * rate :=
  Int.lt_ediv_add_one_mul_self r (by omega)

/-- Stable insertion of `insert-aged-pf`: `x` goes before the first element with a
    strictly larger key, so equal keys keep FIFO order. -/
def insertKey (key : Nat → Int) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if key x < key y then x :: y :: ys else y :: insertKey key x ys

/-- `sort-aged-pf`: fold `insert-aged-pf` over the prefill ids. -/
def sortAged (key : Nat → Int) : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => sortAged key xs (insertKey key x acc)

theorem mem_insertKey (key : Nat → Int) (x y : Nat) (l : List Nat) :
    y ∈ insertKey key x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertKey]
  | cons z zs ih => simp only [insertKey]; split <;> simp only [List.mem_cons, ih, or_left_comm]

theorem insertKey_sorted (key : Nat → Int) (x : Nat) (l : List Nat)
    (h : l.Pairwise (fun a b => key a ≤ key b)) :
    (insertKey key x l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with | nil => simp [insertKey] | cons z zs ih =>
    rw [List.pairwise_cons] at h; simp only [insertKey]; split <;> rename_i hlt <;> rw [List.pairwise_cons]
    . refine And.intro (fun b hb => ?_) (List.pairwise_cons.mpr h)
      rcases List.mem_cons.mp hb with rfl | hb; omega; have := h.1 b hb; omega
    . refine And.intro (fun b hb => ?_) (ih h.2)
      rcases (mem_insertKey key x b zs).mp hb with rfl | hb; omega; exact h.1 b hb

theorem sortAged_sorted (key : Nat → Int) (xs acc : List Nat)
    (h : acc.Pairwise (fun a b => key a ≤ key b)) :
    (sortAged key xs acc).Pairwise (fun a b => key a ≤ key b) := by
  induction xs generalizing acc with | nil => exact h | cons x xs ih => exact ih _ (insertKey_sorted key x acc h)

theorem mem_sortAged (key : Nat → Int) (xs acc : List Nat) (y : Nat) :
    y ∈ sortAged key xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [sortAged]
  | cons x xs ih => simp only [sortAged, ih, mem_insertKey, List.mem_cons]; exact or_left_comm.trans or_assoc.symm

/-- The prefill order is a permutation-complete list of the candidates, ascending in key. -/
theorem sortAged_spec (key : Nat → Int) (xs : List Nat) :
    (sortAged key xs []).Pairwise (fun a b => key a ≤ key b) ∧
      ∀ y, y ∈ sortAged key xs [] ↔ y ∈ xs :=
  ⟨sortAged_sorted key xs [] List.Pairwise.nil,
   fun y => by rw [mem_sortAged]; simp⟩

/-- Anything ordered ahead of `R` has a key no larger than `R`'s. -/
theorem precedes_key_le (key : Nat → Int) (xs l1 l2 : List Nat) (r c : Nat)
    (h : sortAged key xs [] = l1 ++ r :: l2) (hc : c ∈ l1) : key c ≤ key r := by
  have hs := (sortAged_spec key xs).1; rw [h, List.pairwise_append] at hs; exact hs.2.2 c hc r List.mem_cons_self

/-- Remaining-work potential of a finite competitor set. -/
def potential (rem : Nat → Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => rem c + potential rem cs

theorem potential_mono (rem rem' : Nat → Nat) (W : List Nat) (h : ∀ x, rem' x ≤ rem x) :
    potential rem' W ≤ potential rem W := by
  induction W with | nil => simp [potential] | cons c cs ih => simp only [potential]; have := h c; omega

theorem potential_strict (rem rem' : Nat → Nat) (W : List Nat) (c : Nat)
    (h : ∀ x, rem' x ≤ rem x) (hc : c ∈ W) (hlt : rem' c < rem c) :
    potential rem' W < potential rem W := by
  induction W with | nil => simp at hc | cons d ds ih =>
    simp only [potential]; have := potential_mono rem rem' ds h; have := h d
    rcases List.mem_cons.mp hc with rfl | hc; omega; have := ih hc; omega

/-- Generic bounded-wait lemma: if every step strictly serves some member of the
    finite set `W` and no remaining count grows, at most `potential (st 0) W` steps
    can pass. -/
theorem steps_le_potential (st : Nat → Nat → Nat) (W : List Nat) (k : Nat)
    (hstep : ∀ i, i < k → (∀ x, st (i + 1) x ≤ st i x) ∧ ∃ c, c ∈ W ∧ st (i + 1) c < st i c) :
    k ≤ potential (st 0) W := by
  have key : forall i, i <= k -> potential (st i) W + i <= potential (st 0) W := by
    intro i; induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      obtain ⟨hmono, c, hc, hlt⟩ := hstep i (by omega)
      have := potential_strict (st i) (st (i + 1)) W c hmono hc hlt; have := ih (by omega); omega
  have := key k (Nat.le_refl k); omega

/-- Aged-SRPF prefill key of request `c` at step `t0 + i`. -/
def keyAt (st : Nat → Nat → Nat) (arr : Nat → Int) (t0 : Int) (rate : Int) (i c : Nat) : Int :=
  agedKey (st i c : Int) (t0 + i - arr c) rate

/-- Aged-SRPF starvation freedom after admission, with an explicit bound. The
    candidates `ids i` are the admitted, still-prefilling sequences (`collect-pf-rids`
    over `'running`) and `arr c` is their `'submit-step`. Request `R`, already
    admitted at step `t0` with `r = st 0 R` remaining tokens, is behind some other
    request at every one of `k` consecutive steps, and each such step serves
    (strictly shrinks) a request ordered ahead of `R`. If the finite set `W` holds
    every request submitted fewer than `D = r / rate + 1` steps after `R`, then
    `k ≤ Σ_{c ∈ W} st 0 c`, for ANY sequence of later admissions: however many
    shorter prompts are admitted later, they can never delay `R`. Admission itself
    (`admit-waiting` may admit a later request first when the head lacks KV blocks or
    waits on an in-flight prefix) is outside this theorem. -/
theorem aged_srpf_bounded_wait (st : Nat → Nat → Nat) (arr : Nat → Int) (ids : Nat → List Nat)
    (t0 rate : Int) (R k : Nat) (W : List Nat) (hr : 1 ≤ rate)
    (hW : ∀ c, arr c < arr R + ((st 0 R : Int) / rate + 1) → c ∈ W)
    (harr : ∀ i c, c ∈ ids i → arr c ≤ t0 + i)
    (hu : t0 + k - arr R < maxW rate)
    (hRdec : ∀ i, st i R ≤ st 0 R)
    (hserve : ∀ i, i < k → ∃ l1 l2 h, sortAged (keyAt st arr t0 rate i) (ids i) [] = l1 ++ R :: l2 ∧
      h ∈ l1 ∧ 1 ≤ st i h ∧ st (i + 1) h < st i h ∧ ∀ x, st (i + 1) x ≤ st i x) :
    k ≤ potential (st 0) W := by
  apply steps_le_potential st W k; intro i hi
  obtain ⟨l1, l2, h, hsort, hh, hpos, hlt, hmono⟩ := hserve i hi
  refine And.intro hmono (Exists.intro h (And.intro (hW h (Int.not_le.mp fun hlate => ?_)) hlt))
  have hle := precedes_key_le _ _ l1 l2 R h hsort hh
  have hht := harr i h ((mem_sortAged (keyAt st arr t0 rate i) (ids i) [] h).mp
    (by rw [hsort]; exact List.mem_append_left _ hh) |>.resolve_right List.not_mem_nil)
  have hwin := window_sufficient (st 0 R : Int) rate hr
  have hq0 : 0 ≤ (st 0 R : Int) / rate := Int.ediv_nonneg (by omega) (by omega)
  have hRi : (st i R : Int) <= st 0 R := by exact_mod_cast hRdec i
  have := Int.mul_le_mul_of_nonneg_right (show (st 0 R : Int) / rate + 1 <= arr h - arr R by omega)
    (show (0 : Int) <= rate by omega)
  have := aged_beats_late (st i R) (st i h) (arr R) (arr h) (t0 + i) rate
    (by exact_mod_cast hpos) (by omega) (by omega) (by omega)
  unfold keyAt at hle; omega

/-! ## 2. FCFS prefill ordering (`'fcfs` over `'running`, `collect-pf-rids`, `plan-prefills`) -/

/-- Zero-based position of `r` in the order (its waiting rank). -/
def rank (r : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = r then 0 else rank r xs + 1

/-- `a` is strictly ahead of `b` in `l`. -/
def Before (l : List Nat) (a b : Nat) : Prop := ∃ l1 l2, l = l1 ++ a :: l2 ∧ b ∈ l2

theorem rank_lt_length (r : Nat) (l : List Nat) (h : r ∈ l) : rank r l < l.length := by
  induction l with | nil => simp at h | cons x xs ih =>
    simp only [rank, List.length_cons]; split; omega
    rcases List.mem_cons.mp h with rfl | h; contradiction; have := ih h; omega

/-- Later admissions are appended (`running ++ (list rid)`), so they never change the
    rank of an already admitted request. -/
theorem rank_append (r : Nat) (l m : List Nat) (h : r ∈ l) : rank r (l ++ m) = rank r l := by
  induction l with | nil => simp at h | cons x xs ih =>
    simp only [List.cons_append, rank]; split; rfl
    rcases List.mem_cons.mp h with rfl | h; contradiction; rw [ih h]

/-- Filtering (`collect-pf-rids`, `remove-item` on finish or abort) never raises the
    rank of a request it keeps. -/
theorem rank_filter_le (r : Nat) (p : Nat → Bool) (l : List Nat) (hp : p r = true) :
    rank r (l.filter p) ≤ rank r l := by
  induction l with | nil => simp [rank] | cons x xs ih =>
    rw [List.filter_cons]; by_cases hx : x = r
    . subst hx; simp [hp, rank]
    . cases p x <;> simp [rank, hx] <;> omega

/-- When the request ahead finishes its prompt and leaves, the rank drops by one. -/
theorem rank_head_leaves (r x : Nat) (xs : List Nat) (hx : x ≠ r) :
    rank r (x :: xs) = rank r xs + 1 := by simp [rank, hx]

theorem before_mem_left (l : List Nat) (a b : Nat) (h : Before l a b) : a ∈ l := by
  obtain ⟨l1, l2, rfl, _⟩ := h; simp

theorem before_mem_right (l : List Nat) (a b : Nat) (h : Before l a b) : b ∈ l := by
  obtain ⟨l1, l2, rfl, hb⟩ := h; simp [hb]

/-- FCFS keeps admission order: filtering preserves the relative order of kept requests. -/
theorem before_filter (l : List Nat) (p : Nat → Bool) (a b : Nat) (h : Before l a b)
    (ha : p a = true) (hb : p b = true) : Before (l.filter p) a b := by
  obtain ⟨l1, l2, rfl, hb2⟩ := h
  exact Exists.intro (l1.filter p) (Exists.intro (l2.filter p)
    (And.intro (by simp [List.filter_append, ha]) (List.mem_filter.mpr (And.intro hb2 hb))))

theorem before_append (l m : List Nat) (a b : Nat) (h : Before l a b) : Before (l ++ m) a b := by
  obtain ⟨l1, l2, rfl, hb⟩ := h
  exact ⟨l1, l2 ++ m, by simp, List.mem_append_left _ hb⟩

/-- A newly admitted request is strictly behind every request already admitted. -/
theorem before_new_admission (l : List Nat) (a b : Nat) (ha : a ∈ l) : Before (l ++ [b]) a b := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  exact ⟨l1, l2 ++ [b], by simp, by simp⟩

/-- The requests strictly ahead of `r` in the order. -/
def ahead (r : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = r then [] else x :: ahead r xs

theorem rank_eq_length_ahead (r : Nat) (l : List Nat) : rank r l = (ahead r l).length := by
  induction l with | nil => rfl | cons x xs ih => simp only [rank, ahead]; split <;> simp [ih]

theorem ahead_append (r : Nat) (l m : List Nat) (h : r ∈ l) : ahead r (l ++ m) = ahead r l := by
  induction l with | nil => simp at h | cons x xs ih =>
    simp only [List.cons_append, ahead]; split; rfl
    rcases List.mem_cons.mp h with rfl | h; contradiction; rw [ih h]

theorem mem_ahead_filter (r : Nat) (p : Nat → Bool) (l : List Nat) (hp : p r = true) (c : Nat)
    (h : c ∈ ahead r (l.filter p)) : c ∈ ahead r l := by
  induction l with | nil => simp [ahead] at h | cons x xs ih =>
    rw [List.filter_cons] at h; by_cases hx : x = r
    . subst hx; simp [hp, ahead] at h
    simp only [ahead, hx, ite_false, List.mem_cons]
    cases hpx : p x <;> simp [hpx, ahead, hx] at h
    . exact Or.inr (ih h)
    . exact h.imp_right ih

/-- The FCFS head that is not `r` is ahead of `r`. -/
theorem head_mem_ahead (r h : Nat) (t : List Nat) (hh : h ≠ r) : h ∈ ahead r (h :: t) := by
  simp [ahead, hh]

/-- Admission appends, `collect-pf-rids` and `remove-item` filter: the only two ways
    the running order changes. -/
inductive OrderStep (r : Nat) : List Nat → List Nat → Prop where
  | enqueue (l m : List Nat) : OrderStep r l (l ++ m)
  | filt (l : List Nat) (p : Nat → Bool) : p r = true → OrderStep r l (l.filter p)

theorem orderStep_mem (r : Nat) (l l' : List Nat) (hs : OrderStep r l l') (h : r ∈ l) : r ∈ l' := by
  cases hs with | enqueue m => exact List.mem_append_left _ h | filt p hp => exact List.mem_filter.mpr (And.intro h hp)

theorem orderStep_ahead (r : Nat) (l l' : List Nat) (hs : OrderStep r l l') (h : r ∈ l) (c : Nat)
    (hc : c ∈ ahead r l') : c ∈ ahead r l := by
  cases hs with | enqueue m => rwa [ahead_append r l m h] at hc | filt p hp => exact mem_ahead_filter r p l hp c hc

/-- One scheduler step composes several order steps (admissions, then the
    `collect-pf-rids` filter, then finishes and aborts). -/
inductive OrderSteps (r : Nat) : List Nat → List Nat → Prop where
  | refl (l : List Nat) : OrderSteps r l l
  | tail (l m n : List Nat) : OrderSteps r l m → OrderStep r m n → OrderSteps r l n

theorem orderSteps_mem_ahead (r : Nat) (l l' : List Nat) (hs : OrderSteps r l l') (h : r ∈ l) :
    r ∈ l' ∧ ∀ c, c ∈ ahead r l' → c ∈ ahead r l := by
  induction hs with
  | refl => exact ⟨h, fun _ hc => hc⟩
  | tail m n _ hmn ih =>
    exact And.intro (orderStep_mem r m n hmn ih.1) fun c hc => ih.2 c (orderStep_ahead r m n hmn ih.1 c hc)

/-- FCFS bounded waiting rank: through ANY sequence of admissions, finishes and
    aborts, every request ever ahead of `R` was already ahead of it when it was
    admitted, so its rank never exceeds its admission rank (itself `< max-seqs`). -/
theorem fcfs_ahead_stable (R : Nat) (run : Nat → List Nat)
    (hstep : ∀ i, OrderSteps R (run i) (run (i + 1))) (h0 : R ∈ run 0) :
    ∀ i, R ∈ run i ∧ ∀ c, c ∈ ahead R (run i) → c ∈ ahead R (run 0) := by
  intro i; induction i with
  | zero => exact ⟨h0, fun _ hc => hc⟩
  | succ i ih =>
    have := orderSteps_mem_ahead R _ _ (hstep i) ih.1; exact And.intro this.1 fun c hc => ih.2 c (this.2 c hc)

theorem length_le_of_subset_nodup (l1 l2 : List Nat) (hnd : l1.Nodup) (hs : ∀ x, x ∈ l1 → x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with | nil => simp | cons x xs ih =>
    rw [List.nodup_cons] at hnd; have hx := hs x List.mem_cons_self; have := List.length_pos_of_mem hx
    have := ih (l2.erase x) hnd.2 fun y hy =>
      (List.mem_erase_of_ne fun h => hnd.1 (by rw [<- h]; exact hy)).mpr (hs y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this; simp only [List.length_cons]; omega

theorem fcfs_rank_bound (R maxSeqs : Nat) (run : Nat → List Nat)
    (hstep : ∀ i, OrderSteps R (run i) (run (i + 1))) (h0 : R ∈ run 0)
    (hcap : (run 0).length ≤ maxSeqs) (i : Nat) (hndi : (ahead R (run i)).Nodup) :
    rank R (run i) ≤ rank R (run 0) ∧ rank R (run 0) < maxSeqs := by
  refine And.intro ?_ (by have := rank_lt_length R _ h0; omega)
  rw [rank_eq_length_ahead, rank_eq_length_ahead]
  exact length_le_of_subset_nodup _ _ hndi (fcfs_ahead_stable R run hstep h0 i).2

/-- FCFS starvation freedom after admission, with an explicit bound: if at each of
    `k` steps the served head (which is not `R`) shrinks, then `k` is at most the
    total remaining prompt of the requests that were ahead of `R` when it was
    admitted. The FCFS order is the admission order of `'running`, not submission
    order: `admit-waiting` may admit a later request before an earlier one that
    lacks KV blocks, and that admission step is outside this theorem. -/
theorem fcfs_bounded_wait (R k : Nat) (run : Nat → List Nat) (st : Nat → Nat → Nat)
    (hstep : ∀ i, OrderSteps R (run i) (run (i + 1))) (h0 : R ∈ run 0)
    (hserve : ∀ i, i < k → ∃ h t, run i = h :: t ∧ h ≠ R ∧ st (i + 1) h < st i h ∧
      ∀ x, st (i + 1) x ≤ st i x) :
    k ≤ potential (st 0) (ahead R (run 0)) := by
  apply steps_le_potential st _ k; intro i hi
  obtain ⟨h, t, he, hne, hlt, hmono⟩ := hserve i hi
  refine ⟨hmono, h, ?_, hlt⟩
  have := (fcfs_ahead_stable R run hstep h0 i).2 h; rw [he] at this; exact this (head_mem_ahead R h t hne)

/-- `plan-prefills`: each request in order takes `min avail (min rem cap)` tokens
    from the remaining step budget (a request with `avail = 0` takes nothing). -/
def planPf : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | a :: as, rem, cap => min a (min rem cap) :: planPf as (rem - min a (min rem cap)) cap

def sumL : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumL xs

/-- The step budget is never exceeded. -/
theorem planPf_budget (as : List Nat) (rem cap : Nat) : sumL (planPf as rem cap) ≤ rem := by
  induction as generalizing rem with
  | nil => simp [planPf, sumL]
  | cons a as ih => simp only [planPf, sumL]; have := ih (rem - min a (min rem cap)); omega

/-- No request is prefilled past its prompt or beyond the per-request cap. -/
theorem planPf_le (as : List Nat) (rem cap : Nat) (i : Nat) (hi : i < as.length) :
    ∃ t, (planPf as rem cap)[i]? = some t ∧ t ≤ as[i]! ∧ t ≤ cap := by
  induction as generalizing rem i with | nil => simp at hi | cons a as ih =>
    cases i with
    | zero => exact ⟨min a (min rem cap), by simp [planPf], by simp; omega, by omega⟩
    | succ i =>
      obtain ⟨t, ht, h1, h2⟩ := ih (rem - min a (min rem cap)) i (by simp at hi; omega)
      exact ⟨t, by simp [planPf, ht], by simpa using h1, h2⟩

/-- The head of the order always makes progress when it has prompt left and the
    step has prefill budget: it receives `min avail (min rem cap) ≥ 1` tokens. -/
theorem planPf_head (a : Nat) (as : List Nat) (rem cap : Nat) (ha : 1 ≤ a) (hr : 1 ≤ rem) (hc : 1 ≤ cap) :
    ∃ t ts, planPf (a :: as) rem cap = t :: ts ∧ 1 ≤ t ∧ t = min a (min rem cap) :=
  ⟨_, _, rfl, by omega, rfl⟩

/-! ## 3. Radix KV block conservation (`tp4-sched-*`, `release-seq`, `sv/rx-*`) -/

/-- A live sequence: its private KV block count and the radix node ids it holds a
    reference on (`'nodes` plus `'pend-nodes`, duplicates allowed). -/
structure Req where
  rid : Nat
  priv : Nat
  refs : List Nat

/-- A radix node: one physical KV block shared by `rc` references, either computed
    (`ready`) or still pending on the sequence `owner` that inserted it. -/
structure RNode where
  nid : Nat
  rc : Nat
  ready : Bool
  owner : Nat

/-- The KV block pool of `sv/rx-new nblocks` plus the scheduler's live sequences. -/
structure Pool where
  total : Nat
  free : Nat
  reqs : List Req
  nodes : List RNode

def privSum : List Req → Nat
  | [] => 0
  | r :: rs => r.priv + privSum rs

/-- Number of references the live sequences hold on node id `n`. -/
def refCount (n : Nat) : List Req → Nat
  | [] => 0
  | r :: rs => r.refs.count n + refCount n rs

/-- Pool invariant: (1) block conservation `free + Σ private + #nodes = total`
    (every radix node owns exactly one block); (2) every refcount equals the
    number of live references; (3) every held reference names a live node (no
    use after free); (4) node ids are unique (the `'next` counter of `rx-insert`);
    (5) a pending node is held exactly once, by its owner. -/
def PoolInv (p : Pool) : Prop :=
  p.free + privSum p.reqs + p.nodes.length = p.total ∧
  (∀ nd, nd ∈ p.nodes → nd.rc = refCount nd.nid p.reqs) ∧
  (∀ r, r ∈ p.reqs → ∀ n, n ∈ r.refs → ∃ nd, nd ∈ p.nodes ∧ nd.nid = n) ∧
  (p.nodes.map RNode.nid).Nodup ∧
  (∀ nd, nd ∈ p.nodes → nd.ready = false →
    nd.rc = 1 ∧ ∃ r, r ∈ p.reqs ∧ r.rid = nd.owner ∧ nd.nid ∈ r.refs)

/-- Refcount `+1` / `-1` on the node named `n` (`rx-acquire` / `rx-release`). -/
def bumpRc (n : Nat) (up : Bool) (ns : List RNode) : List RNode :=
  ns.map fun nd => if nd.nid = n then ⟨nd.nid, if up then nd.rc + 1 else nd.rc - 1, nd.ready, nd.owner⟩ else nd

/-- `rx-mark-ready`: the node named `n` becomes computed. -/
def markRdy (n : Nat) (ns : List RNode) : List RNode :=
  ns.map fun nd => if nd.nid = n then ⟨nd.nid, nd.rc, true, nd.owner⟩ else nd

/-- Transitions of the scheduler on the pool. Composite operations are sequences:
    `try-admit-one` = `submit` + `acquire` per ready prefix hit (`rx-match` stops at
    the first pending block) + `insertNode` per pending prompt block + `allocPriv`;
    `ensure-decode-block` = `allocPriv`; `apply-prefill-adv` = `markReady` per
    computed block; `release-seq` (finish and mid-prefill abort) = `drop` per
    pending node (`rx-drop`) + `unref` per held ready node (`rx-release`) +
    `freePriv` + `retire`; LRU eviction in `rx-alloc` and `rx-evict-all` = `evict`
    of an unreferenced ready node. -/
inductive PStep : Pool → Pool → Prop where
  | submit (p : Pool) (rid : Nat) :
      PStep p ⟨p.total, p.free, p.reqs ++ [⟨rid, 0, []⟩], p.nodes⟩
  | markReady (p : Pool) (n : Nat) :
      PStep p ⟨p.total, p.free, p.reqs, markRdy n p.nodes⟩
  | allocPriv (p : Pool) (l1 l2 : List Req) (r : Req) (k : Nat) :
      p.reqs = l1 ++ r :: l2 → k ≤ p.free →
      PStep p ⟨p.total, p.free - k, l1 ++ ⟨r.rid, r.priv + k, r.refs⟩ :: l2, p.nodes⟩
  | acquire (p : Pool) (l1 l2 : List Req) (r : Req) (n : Nat) :
      p.reqs = l1 ++ r :: l2 → (∃ nd, nd ∈ p.nodes ∧ nd.nid = n ∧ nd.ready = true) →
      PStep p ⟨p.total, p.free, l1 ++ ⟨r.rid, r.priv, n :: r.refs⟩ :: l2, bumpRc n true p.nodes⟩
  | insertNode (p : Pool) (l1 l2 : List Req) (r : Req) (n : Nat) :
      p.reqs = l1 ++ r :: l2 → 1 ≤ p.free → (∀ nd, nd ∈ p.nodes → nd.nid ≠ n) →
      PStep p ⟨p.total, p.free - 1, l1 ++ ⟨r.rid, r.priv, n :: r.refs⟩ :: l2,
        ⟨n, 1, false, r.rid⟩ :: p.nodes⟩
  | unref (p : Pool) (l1 l2 : List Req) (r : Req) (n : Nat) :
      p.reqs = l1 ++ r :: l2 → n ∈ r.refs → (∃ nd, nd ∈ p.nodes ∧ nd.nid = n ∧ nd.ready = true) →
      PStep p ⟨p.total, p.free, l1 ++ ⟨r.rid, r.priv, r.refs.erase n⟩ :: l2, bumpRc n false p.nodes⟩
  | drop (p : Pool) (l1 l2 : List Req) (r : Req) (m1 m2 : List RNode) (nd : RNode) :
      p.reqs = l1 ++ r :: l2 → p.nodes = m1 ++ nd :: m2 → nd.ready = false →
      nd.owner = r.rid → nd.nid ∈ r.refs →
      PStep p ⟨p.total, p.free + 1, l1 ++ ⟨r.rid, r.priv, r.refs.erase nd.nid⟩ :: l2, m1 ++ m2⟩
  | freePriv (p : Pool) (l1 l2 : List Req) (r : Req) :
      p.reqs = l1 ++ r :: l2 →
      PStep p ⟨p.total, p.free + r.priv, l1 ++ ⟨r.rid, 0, r.refs⟩ :: l2, p.nodes⟩
  | retire (p : Pool) (l1 l2 : List Req) (r : Req) :
      p.reqs = l1 ++ r :: l2 → r.priv = 0 → r.refs = [] →
      PStep p ⟨p.total, p.free, l1 ++ l2, p.nodes⟩
  | evict (p : Pool) (m1 m2 : List RNode) (nd : RNode) :
      p.nodes = m1 ++ nd :: m2 → nd.rc = 0 → nd.ready = true →
      PStep p ⟨p.total, p.free + 1, p.reqs, m1 ++ m2⟩

/-- Reflexive-transitive closure of `PStep`. -/
inductive PSteps : Pool → Pool → Prop where
  | refl (p : Pool) : PSteps p p
  | tail (p q s : Pool) : PSteps p q → PStep q s → PSteps p s

/-! ### List and refcount lemmas -/

theorem privSum_append (a b : List Req) : privSum (a ++ b) = privSum a + privSum b := by
  induction a with | nil => simp [privSum] | cons x xs ih => simp only [List.cons_append, privSum, ih]; omega

theorem refCount_append (n : Nat) (a b : List Req) :
    refCount n (a ++ b) = refCount n a + refCount n b := by
  induction a with | nil => simp [refCount] | cons x xs ih => simp only [List.cons_append, refCount, ih]; omega

theorem length_bumpRc (n : Nat) (up : Bool) (ns : List RNode) : (bumpRc n up ns).length = ns.length := by simp [bumpRc]

theorem nids_bumpRc (n : Nat) (up : Bool) (ns : List RNode) :
    (bumpRc n up ns).map RNode.nid = ns.map RNode.nid := by
  induction ns with | nil => rfl | cons x xs ih => simp only [bumpRc, List.map_cons] at ih |-; rw [ih]; split <;> rfl

theorem nids_markRdy (n : Nat) (ns : List RNode) :
    (markRdy n ns).map RNode.nid = ns.map RNode.nid := by
  induction ns with | nil => rfl | cons x xs ih => simp only [markRdy, List.map_cons] at ih |-; rw [ih]; split <;> rfl

theorem mem_bumpRc (n : Nat) (up : Bool) (ns : List RNode) (nd : RNode) (h : nd ∈ bumpRc n up ns) :
    ∃ o, o ∈ ns ∧ o.nid = nd.nid ∧ o.ready = nd.ready ∧ o.owner = nd.owner ∧
      nd.rc = (if o.nid = n then (if up then o.rc + 1 else o.rc - 1) else o.rc) := by
  simp only [bumpRc, List.mem_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  refine ⟨o, ho, ?_, ?_, ?_, ?_⟩ <;> by_cases hc : o.nid = n <;> simp [hc]

theorem nid_mem_bumpRc (n : Nat) (up : Bool) (ns : List RNode) (o : RNode) (h : o ∈ ns) :
    ∃ nd, nd ∈ bumpRc n up ns ∧ nd.nid = o.nid ∧ nd.ready = o.ready := by
  refine ⟨if o.nid = n then ⟨o.nid, if up then o.rc + 1 else o.rc - 1, o.ready, o.owner⟩ else o, ?_, ?_, ?_⟩
  . exact List.mem_map_of_mem h
  all_goals by_cases hc : o.nid = n <;> simp [hc]

theorem mem_markRdy (n : Nat) (ns : List RNode) (nd : RNode) (h : nd ∈ markRdy n ns) :
    ∃ o, o ∈ ns ∧ o.nid = nd.nid ∧ o.rc = nd.rc ∧ o.owner = nd.owner ∧
      (nd.ready = false → o.ready = false) := by
  simp only [markRdy, List.mem_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  refine ⟨o, ho, ?_, ?_, ?_, ?_⟩ <;> by_cases hc : o.nid = n <;> simp [hc]

theorem nid_mem_markRdy (n : Nat) (ns : List RNode) (o : RNode) (h : o ∈ ns) :
    ∃ nd, nd ∈ markRdy n ns ∧ nd.nid = o.nid := by
  refine ⟨if o.nid = n then ⟨o.nid, o.rc, true, o.owner⟩ else o, ?_, ?_⟩
  . exact List.mem_map_of_mem h
  . by_cases hc : o.nid = n <;> simp [hc]

/-- With unique node ids, a node is determined by its id. -/
theorem node_unique (ns : List RNode) (h : (ns.map RNode.nid).Nodup) (a b : RNode)
    (ha : a ∈ ns) (hb : b ∈ ns) (he : a.nid = b.nid) : a = b := by
  induction ns with | nil => simp at ha | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    . rfl
    . exact absurd (Exists.intro b (And.intro hb' he.symm)) h.1
    . exact absurd (Exists.intro a (And.intro ha' he)) h.1
    . exact ih h.2 ha' hb'

/-- Removing one node keeps ids unique, and no remaining node shares its id. -/
theorem nodup_remove (m1 m2 : List RNode) (nd : RNode) (h : ((m1 ++ nd :: m2).map RNode.nid).Nodup) :
    ((m1 ++ m2).map RNode.nid).Nodup ∧ ∀ o, o ∈ m1 ++ m2 → o.nid ≠ nd.nid := by
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  refine And.intro ?_ fun o ho he => ?_
  . rw [List.map_append, List.nodup_append]
    exact And.intro h1 (And.intro h3 fun a ha b hb => h4 a ha b (List.mem_cons_of_mem _ hb))
  rcases List.mem_append.mp ho with ho | ho
  . exact h4 o.nid (List.mem_map_of_mem ho) nd.nid List.mem_cons_self he
  . exact h2 (by rw [<- he]; exact List.mem_map_of_mem ho)

theorem refCount_zero_not_mem (n : Nat) (rs : List Req) (h : refCount n rs = 0) :
    ∀ r, r ∈ rs → n ∉ r.refs := by
  induction rs with | nil => simp | cons x xs ih =>
    simp only [refCount] at h; intro r hr hn
    rcases List.mem_cons.mp hr with rfl | hr; have := List.count_pos_iff.mpr hn; omega; exact ih (by omega) r hr hn

theorem refCount_pos_mem (n : Nat) (rs : List Req) (h : 0 < refCount n rs) :
    ∃ r, r ∈ rs ∧ n ∈ r.refs := by
  induction rs with | nil => simp [refCount] at h | cons x xs ih =>
    simp only [refCount] at h; by_cases hx : 0 < x.refs.count n
    · exact ⟨x, List.mem_cons_self, List.count_pos_iff.mp hx⟩
    . exact (ih (by omega)).elim fun r hr => Exists.intro r (And.intro (List.mem_cons_of_mem _ hr.1) hr.2)

/-- Replacing one sequence's reference list shifts every refcount by the count change. -/
theorem refCount_replace (m : Nat) (l1 l2 : List Req) (r r' : Req) :
    refCount m (l1 ++ r' :: l2) + r.refs.count m = refCount m (l1 ++ r :: l2) + r'.refs.count m := by
  simp only [refCount_append, refCount]; omega

theorem mem_split {α : Type} (x r' : α) (l1 l2 : List α) (h : x ∈ l1 ++ r' :: l2) :
    x = r' ∨ x ∈ l1 ++ l2 := by
  simp only [List.mem_append, List.mem_cons] at h |-; exact or_left_comm.mp h

theorem mem_of_split {α : Type} (x r : α) (l1 l2 : List α) (h : x ∈ l1 ++ l2) : x ∈ l1 ++ r :: l2 := by
  simp only [List.mem_append, List.mem_cons] at h |-; exact h.imp_right Or.inr

theorem count_cons_nat (m n : Nat) (l : List Nat) :
    (n :: l).count m = l.count m + (if n = m then 1 else 0) := by rw [List.count_cons]; by_cases h : n = m <;> simp [h]

theorem count_erase_nat (m n : Nat) (l : List Nat) :
    (l.erase n).count m = l.count m - (if n = m then 1 else 0) := by
  by_cases h : n = m
  · subst h; simp [List.count_erase_self]
  · simp [h, List.count_erase_of_ne (Ne.symm h)]

/-- A sequence replaced by one with the same id whose references keep `keep` keeps
    witnessing every pending node it witnessed. -/
theorem witness_transfer {P : Nat → Prop} (l1 l2 : List Req) (r r' : Req) (hid : r'.rid = r.rid)
    (keep : ∀ n, n ∈ r.refs → P n → n ∈ r'.refs) (x : Req) (hx : x ∈ l1 ++ r :: l2) (o : Nat) (w : Nat)
    (hxo : x.rid = o) (hxw : w ∈ x.refs) (hp : P w) :
    ∃ y, y ∈ l1 ++ r' :: l2 ∧ y.rid = o ∧ w ∈ y.refs := by
  rcases mem_split x r l1 l2 hx with rfl | hx
  · exact ⟨r', by simp, hid.trans hxo, keep w hxw hp⟩
  · exact ⟨x, mem_of_split x r' l1 l2 hx, hxo, hxw⟩

/-! ### Preservation of the pool invariant -/

/-- Conservation is preserved by every transition. -/
theorem pstep_conserves (p q : Pool) (h : PStep p q) (hi : PoolInv p) :
    q.free + privSum q.reqs + q.nodes.length = q.total := by
  have h1 := hi.1; clear hi
  cases h <;> simp only [*, privSum_append, privSum, markRdy, length_bumpRc, List.length_map, List.length_append,
    List.length_cons] at h1 |- <;> omega

/-- Node ids stay unique across every transition. -/
theorem pstep_nodup (p q : Pool) (h : PStep p q) (hi : PoolInv p) : (q.nodes.map RNode.nid).Nodup := by
  have h4 := hi.2.2.2.1
  cases h with
  | insertNode l1 l2 r n _ _ hfresh =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨o, ho, he⟩ => hfresh o ho he, h4⟩
  | drop l1 l2 r m1 m2 nd _ hn | evict m1 m2 nd hn => rw [hn] at h4; exact (nodup_remove m1 m2 nd h4).1
  | _ => simp only [nids_markRdy, nids_bumpRc]; exact h4

/-- Refcounts stay exact across every transition. -/
theorem pstep_refcounts (p q : Pool) (h : PStep p q) (hi : PoolInv p) :
    ∀ nd, nd ∈ q.nodes → nd.rc = refCount nd.nid q.reqs := by
  obtain ⟨_, h2, h3, h4, h5⟩ := hi
  intro nd hnd
  cases h with
  | submit rid => simp only [refCount_append, refCount, List.count_nil] at *; have := h2 nd hnd; omega
  | markReady n =>
    obtain ⟨o, ho, hid, hrc, _, _⟩ := mem_markRdy n p.nodes nd hnd
    have := h2 o ho; rw [hid] at this; simp only; omega
  | allocPriv l1 l2 r _ he _ | freePriv l1 l2 r he =>
    have := h2 nd hnd; rw [he] at this; simp only [refCount_append, refCount] at this |-; omega
  | retire l1 l2 r he _ hr =>
    have := h2 nd hnd; rw [he, refCount_append, refCount, hr] at this; rw [refCount_append]; simp at this; omega
  | acquire l1 l2 r n he hx | unref l1 l2 r n he hx _ =>
    refine (mem_bumpRc n _ p.nodes nd hnd).elim fun o H => ?_
    have := h2 o H.1; rw [he, H.2.1] at this; rw [H.2.2.2.2, H.2.1]; try have hc := List.count_pos_iff.mpr hx
    simp only [refCount_append, refCount, count_cons_nat, count_erase_nat] at this |-
    by_cases hn : nd.nid = n
    . subst hn; simp at this |-; omega
    . simp [hn, Ne.symm hn] at this |-; omega
  | insertNode l1 l2 r n he _ hfresh =>
    have e := refCount_replace nd.nid l1 l2 r ⟨r.rid, r.priv, n :: r.refs⟩
    rw [<- he] at e; simp only [count_cons_nat] at e
    rcases List.mem_cons.mp hnd with rfl | hnd
    · have h0 : refCount n p.reqs = 0 := by
        refine Nat.eq_zero_of_not_pos fun hpos => (refCount_pos_mem n p.reqs hpos).elim fun x hx => ?_
        exact (h3 x hx.1 n hx.2).elim fun nd' hnd' => hfresh nd' hnd'.1 hnd'.2
      simp only at e ⊢; simp at e; omega
    . have := h2 nd hnd; have hne : Not (n = nd.nid) := fun hh => hfresh nd hnd hh.symm
      simp [hne] at e; simp only; omega

  | drop l1 l2 r m1 m2 dnd he hn _ _ _ =>
    have hne := (nodup_remove m1 m2 dnd (hn ▸ h4)).2 nd hnd
    have e := refCount_replace nd.nid l1 l2 r ⟨r.rid, r.priv, r.refs.erase dnd.nid⟩
    rw [<- he] at e; simp only [count_erase_nat] at e
    have := h2 nd (by rw [hn]; exact mem_of_split nd dnd m1 m2 hnd)
    simp [Ne.symm hne] at e; simp only; omega
  | evict m1 m2 nd0 he _ _ => exact h2 nd (by rw [he]; exact mem_of_split nd nd0 m1 m2 hnd)

/-- Every held reference still names a live node after every transition (no
    use after free, no dangling `'nodes` entry). -/
theorem pstep_live (p q : Pool) (h : PStep p q) (hi : PoolInv p) :
    ∀ r, r ∈ q.reqs → ∀ n, n ∈ r.refs → ∃ nd, nd ∈ q.nodes ∧ nd.nid = n := by
  obtain ⟨_, h2, h3, h4, h5⟩ := hi
  have liftB : forall n0 up m, (exists nd, Membership.mem p.nodes nd /\ nd.nid = m) ->
      exists nd, Membership.mem (bumpRc n0 up p.nodes) nd /\ nd.nid = m := fun n0 up m H => H.elim fun o ho =>
    (nid_mem_bumpRc n0 up p.nodes o ho.1).elim fun nd h => Exists.intro nd (And.intro h.1 (h.2.1.trans ho.2))
  intro x hx n hn
  cases h with
  | submit rid =>
    rcases List.mem_append.mp hx with hx | hx; exact h3 x hx n hn; cases List.mem_singleton.mp hx; cases hn
  | markReady n0 =>
    obtain ⟨o, ho, hm⟩ := h3 x hx n hn
    obtain ⟨nd, hnd, hid⟩ := nid_mem_markRdy n0 p.nodes o ho
    exact ⟨nd, hnd, hid.trans hm⟩
  | allocPriv l1 l2 r _ he _ | freePriv l1 l2 r he =>
    rcases mem_split x _ l1 l2 hx with rfl | hx
    . exact h3 r (by rw [he]; simp) n hn
    . exact h3 x (by rw [he]; exact mem_of_split x r l1 l2 hx) n hn
  | retire l1 l2 r he _ _ => exact h3 x (by rw [he]; exact mem_of_split x r l1 l2 hx) n hn
  | acquire l1 l2 r n0 he hex | unref l1 l2 r n0 he _ hex =>
    refine liftB n0 _ n ?_; rcases mem_split x _ l1 l2 hx with rfl | hx
    . have hn' : n = n0 \/ Membership.mem r.refs n := by
        first | exact Or.inr (List.mem_of_mem_erase hn) | exact List.mem_cons.mp hn
      rcases hn' with rfl | hn; exact hex.elim fun a ha => Exists.intro a (And.intro ha.1 ha.2.1)
      exact h3 r (by rw [he]; simp) n hn
    . exact h3 x (by rw [he]; exact mem_of_split x r l1 l2 hx) n hn
  | insertNode l1 l2 r n0 he _ _ =>
    have liftC : forall m, (exists nd, Membership.mem p.nodes nd /\ nd.nid = m) ->
        exists nd, Membership.mem (RNode.mk n0 1 false r.rid :: p.nodes) nd /\ nd.nid = m :=
      fun m H => H.elim fun o ho => Exists.intro o (And.intro (List.mem_cons_of_mem _ ho.1) ho.2)
    rcases mem_split x _ l1 l2 hx with rfl | hx
    . rcases List.mem_cons.mp hn with rfl | hn
      . exact Exists.intro _ (And.intro List.mem_cons_self rfl)
      . exact liftC n (h3 r (by rw [he]; simp) n hn)
    . exact liftC n (h3 x (by rw [he]; exact mem_of_split x r l1 l2 hx) n hn)

  | drop l1 l2 r m1 m2 dnd he hN hpend _ hheld =>
    have hz : refCount dnd.nid (l1 ++ ⟨r.rid, r.priv, r.refs.erase dnd.nid⟩ :: l2) = 0 := by
      have e := refCount_replace dnd.nid l1 l2 r ⟨r.rid, r.priv, r.refs.erase dnd.nid⟩
      have := (h5 dnd (by rw [hN]; simp) hpend).1; have := h2 dnd (by rw [hN]; simp)
      have := List.count_pos_iff.mpr hheld; rw [<- he] at e; simp only [count_erase_nat] at e; simp at e; omega
    obtain ⟨o, ho, hon⟩ : ∃ o, o ∈ p.nodes ∧ o.nid = n := by
      rcases mem_split x _ l1 l2 hx with rfl | hx'
      . exact h3 r (by rw [he]; simp) n (List.mem_of_mem_erase hn)
      . exact h3 x (by rw [he]; exact mem_of_split x r l1 l2 hx') n hn
    rw [hN] at ho; rcases mem_split o dnd m1 m2 ho with rfl | ho'
    . exact absurd (by rw [hon]; exact hn) (refCount_zero_not_mem _ _ hz x hx)
    · exact ⟨o, ho', hon⟩
  | evict m1 m2 nd0 he h0 _ =>
    obtain ⟨o, ho, hm⟩ := h3 x hx n hn
    rw [he] at ho; rcases mem_split o nd0 m1 m2 ho with rfl | ho'
    . have := h2 o (by rw [he]; simp)
      exact absurd (by rw [hm]; exact hn) (refCount_zero_not_mem o.nid p.reqs (by omega) x hx)
    · exact ⟨o, ho', hm⟩

/-- A pending node stays held exactly once, by its owner, across every transition. -/
theorem pstep_pending (p q : Pool) (h : PStep p q) (hi : PoolInv p) :
    ∀ nd, nd ∈ q.nodes → nd.ready = false →
      nd.rc = 1 ∧ ∃ r, r ∈ q.reqs ∧ r.rid = nd.owner ∧ nd.nid ∈ r.refs := by
  obtain ⟨_, h2, h3, h4, h5⟩ := hi
  intro nd hnd hp
  cases h with
  | submit rid =>
    obtain ⟨hrc, x, hx, hxo, hxn⟩ := h5 nd hnd hp
    exact ⟨hrc, x, List.mem_append_left _ hx, hxo, hxn⟩
  | markReady n =>
    obtain ⟨o, ho, hid, hrc, how, hop⟩ := mem_markRdy n p.nodes nd hnd
    obtain ⟨hrc', x, hx, hxo, hxn⟩ := h5 o ho (hop hp)
    exact ⟨hrc ▸ hrc', x, hx, how ▸ hxo, hid ▸ hxn⟩
  | allocPriv l1 l2 r _ he _ | freePriv l1 l2 r he =>
    obtain ⟨hrc, x, hx, hxo, hxn⟩ := h5 nd hnd hp
    rw [he] at hx
    exact And.intro hrc (witness_transfer (P := fun _ => True) l1 l2 r _ (by rfl) (by exact fun n hn _ => hn) x hx
      _ _ hxo hxn trivial)
  | retire l1 l2 r he _ hr =>
    obtain ⟨hrc, x, hx, hxo, hxn⟩ := h5 nd hnd hp
    rw [he] at hx
    rcases mem_split x r l1 l2 hx with rfl | hx'
    · rw [hr] at hxn; simp at hxn
    · exact ⟨hrc, x, hx', hxo, hxn⟩
  | acquire l1 l2 r n he hex | unref l1 l2 r n he _ hex =>
    refine (mem_bumpRc n _ p.nodes nd hnd).elim fun o H => ?_; have h5o := h5 o H.1 (by rw [H.2.2.1]; exact hp)
    have hne : Not (nd.nid = n) := fun he' => hex.elim fun a ha => by
      rw [node_unique p.nodes h4 o a H.1 ha.1 (H.2.1.trans (he'.trans ha.2.1.symm)), ha.2.2] at H
      rw [<- H.2.2.1] at hp; cases hp
    refine And.intro (by rw [H.2.2.2.2, H.2.1]; simp [hne, h5o.1]) (h5o.2.elim fun x X => ?_)
    exact witness_transfer (P := fun k => Not (k = n)) l1 l2 r _ (by rfl) (by first
      | exact fun k hk _ => List.mem_cons_of_mem _ hk | exact fun k hk hkn => (List.mem_erase_of_ne hkn).mpr hk)
      x (by rw [<- he]; exact X.1) _ _ (X.2.1.trans H.2.2.2.1) (by rw [<- H.2.1]; exact X.2.2) hne
  | insertNode l1 l2 r n he _ hfresh =>
    rcases List.mem_cons.mp hnd with rfl | hnd
    · exact ⟨rfl, ⟨r.rid, r.priv, n :: r.refs⟩, by simp, rfl, List.mem_cons_self⟩
    · obtain ⟨hrc, x, hx, hxo, hxn⟩ := h5 nd hnd hp
      rw [he] at hx
      exact ⟨hrc, witness_transfer (P := fun _ => True) l1 l2 r ⟨r.rid, r.priv, n :: r.refs⟩ rfl
        (fun k hk _ => List.mem_cons_of_mem _ hk) x hx _ _ hxo hxn trivial⟩
  | drop l1 l2 r m1 m2 dnd he hn _ _ _ =>
    have hne := (nodup_remove m1 m2 dnd (hn ▸ h4)).2 nd hnd
    obtain ⟨hrc, x, hx, hxo, hxn⟩ := h5 nd (by rw [hn]; exact mem_of_split nd dnd m1 m2 hnd) hp
    rw [he] at hx
    exact ⟨hrc, witness_transfer (P := fun k => k ≠ dnd.nid) l1 l2 r ⟨r.rid, r.priv, r.refs.erase dnd.nid⟩ rfl
      (fun k hk hkn => (List.mem_erase_of_ne hkn).mpr hk) x hx _ _ hxo hxn hne⟩
  | evict m1 m2 nd0 he _ _ => exact h5 nd (by rw [he]; exact mem_of_split nd nd0 m1 m2 hnd) hp

/-- The full pool invariant is preserved by every transition. -/
theorem pstep_inv (p q : Pool) (h : PStep p q) (hi : PoolInv p) : PoolInv q :=
  ⟨pstep_conserves p q h hi, pstep_refcounts p q h hi, pstep_live p q h hi,
   pstep_nodup p q h hi, pstep_pending p q h hi⟩

/-- ... and by every finite run of transitions. -/
theorem psteps_inv (p q : Pool) (h : PSteps p q) (hi : PoolInv p) : PoolInv q := by
  induction h with | refl => exact hi | tail q s _ hqs ih => exact pstep_inv q s hqs ih

/-- The empty pool of `rx-new` satisfies the invariant, so every reachable state does. -/
theorem kv_zero_leak (N : Nat) (q : Pool) (h : PSteps ⟨N, N, [], []⟩ q) :
    PoolInv q ∧ q.free + privSum q.reqs + q.nodes.length = N := by
  have h0 : PoolInv (Pool.mk N N [] []) := by unfold PoolInv; simp [privSum]
  have ht : q.total = N := by induction h with | refl => rfl | tail q s _ hqs ih => cases hqs <;> exact ih
  have hq := psteps_inv _ q h h0; exact And.intro hq (by rw [<- ht]; exact hq.1)

theorem pstep_total (p q : Pool) (h : PStep p q) : q.total = p.total := by cases h <;> rfl

theorem psteps_total (p q : Pool) (h : PSteps p q) : q.total = p.total := by
  induction h with | refl => rfl | tail q s _ hqs ih => rw [pstep_total q s hqs, ih]

theorem psteps_trans (p q s : Pool) (h1 : PSteps p q) (h2 : PSteps q s) : PSteps p s := by
  induction h2 with | refl => exact h1 | tail s' t _ hst ih => exact PSteps.tail p s' t ih hst

theorem psteps_one (p q : Pool) (h : PStep p q) : PSteps p q := PSteps.tail p p q (PSteps.refl p) h

/-- `rx-drop` of every pending node (each is held once, by its owner). -/
theorem drop_all_pending (k : Nat) (p : Pool) (hk : (p.nodes.filter (fun nd => !nd.ready)).length = k)
    (hi : PoolInv p) : ∃ q, PSteps p q ∧ q.total = p.total ∧ ∀ nd, nd ∈ q.nodes → nd.ready = true := by
  induction k generalizing p with
  | zero =>
    refine ⟨p, PSteps.refl p, rfl, fun nd hnd => ?_⟩
    simpa using List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hk) nd hnd
  | succ k ih =>
    obtain ⟨nd, hnd, hp⟩ : ∃ nd, nd ∈ p.nodes ∧ nd.ready = false := by
      exact (List.exists_mem_of_length_pos (show 0 < (p.nodes.filter (fun nd => !nd.ready)).length by omega)).elim
        fun nd hnd => Exists.intro nd (And.intro (List.mem_filter.mp hnd).1 (by simpa using (List.mem_filter.mp hnd).2))
    obtain ⟨_, x, hx, hxo, hxn⟩ := hi.2.2.2.2 nd hnd hp
    obtain ⟨m1, m2, hm⟩ := List.append_of_mem hnd
    obtain ⟨l1, l2, hl⟩ := List.append_of_mem hx
    have s1 := PStep.drop p l1 l2 x m1 m2 nd hl hm hp hxo.symm hxn
    exact (ih _ (by rw [hm] at hk; simp [List.filter_append, hp] at hk |-; omega) (pstep_inv _ _ s1 hi)).elim
      fun q hq => Exists.intro q (And.intro (psteps_trans _ _ _ (psteps_one _ _ s1) hq.1) hq.2)

/-- Releasing every reference of one sequence (the `rx-release` loop of
    `release-seq`) once no node is pending. -/
theorem release_refs (p : Pool) (l1 l2 : List Req) (r : Req) (he : p.reqs = l1 ++ r :: l2)
    (hi : PoolInv p) (hr : ∀ nd, nd ∈ p.nodes → nd.ready = true) :
    ∃ q, PSteps p q ∧ q.reqs = l1 ++ ⟨r.rid, r.priv, []⟩ :: l2 ∧ q.total = p.total ∧
      PoolInv q ∧ ∀ nd, nd ∈ q.nodes → nd.ready = true := by
  induction hrf : r.refs generalizing p r with
  | nil =>
    refine ⟨p, PSteps.refl p, ?_, rfl, hi, hr⟩
    rw [he]; cases r; simp only at hrf; rw [hrf]
  | cons n rest ih =>
    have hn : n ∈ r.refs := by rw [hrf]; simp
    obtain ⟨o, ho, hon⟩ := hi.2.2.1 r (by rw [he]; simp) n hn
    have s1 := PStep.unref p l1 l2 r n he hn ⟨o, ho, hon, hr o ho⟩
    have hr1 : forall nd, Membership.mem (bumpRc n false p.nodes) nd -> nd.ready = true := fun nd hnd =>
      (mem_bumpRc n false p.nodes nd hnd).elim fun o' h => by rw [<- h.2.2.1]; exact hr o' h.1
    exact (ih _ (Req.mk r.rid r.priv (r.refs.erase n)) rfl (pstep_inv _ _ s1 hi) hr1 (by rw [hrf]; simp)).elim
      fun q hq => Exists.intro q (And.intro (psteps_trans _ _ _ (psteps_one _ _ s1) hq.1) hq.2)

/-- Drain: from ANY invariant state, finishing or aborting every live sequence
    (including sequences stopped mid-prefill, whose pending blocks are dropped) and
    evicting the unreferenced cache reaches a state with no sequences, no radix
    nodes, and `free = total`: zero leaked KV blocks. -/
theorem kv_drain_restores_all (p : Pool) (hi : PoolInv p) :
    ∃ q, PSteps p q ∧ q.reqs = [] ∧ q.nodes = [] ∧ q.free = p.total := by
  obtain ⟨pa, hpa, hpat, hpar⟩ := drop_all_pending _ p rfl hi
  have hia := psteps_inv p pa hpa hi
  have phaseB : forall (rs : List Req) (p : Pool), p.reqs = rs -> PoolInv p ->
      (forall nd, Membership.mem p.nodes nd -> nd.ready = true) -> exists q, PSteps p q /\ q.reqs = [] /\
        q.total = p.total /\ (forall nd, Membership.mem q.nodes nd -> nd.ready = true) := by
    intro rs; induction rs with
    | nil => intro p hl _ hr; exact Exists.intro p (And.intro (PSteps.refl p) (And.intro hl (And.intro rfl hr)))
    | cons r rs ih =>
      intro p hp hip hr; refine (release_refs p [] rs r hp hip hr).elim fun q1 H => ?_
      have s2 := PStep.freePriv q1 [] rs (Req.mk r.rid r.priv []) H.2.1
      have s3 := PStep.retire (Pool.mk q1.total (q1.free + r.priv) ([] ++ Req.mk r.rid 0 [] :: rs) q1.nodes) [] rs
        (Req.mk r.rid 0 []) rfl rfl rfl
      exact (ih _ (by rfl) (pstep_inv _ _ s3 (pstep_inv _ _ s2 H.2.2.2.1)) H.2.2.2.2).elim fun q hq => Exists.intro q
        (And.intro (psteps_trans _ _ _ (PSteps.tail _ _ _ (PSteps.tail _ _ _ H.1 s2) s3) hq.1)
          (And.intro hq.2.1 (And.intro (hq.2.2.1.trans H.2.2.1) hq.2.2.2)))
  obtain ⟨pb, hpb, hpbr, hpbt, hpbrd⟩ := phaseB _ pa rfl hia hpar
  have hib := psteps_inv pa pb hpb hia
  -- Phase C: with no live sequence every refcount is zero, so every node is evictable.
  have phaseC : forall (ns : List RNode) (p : Pool), p.nodes = ns -> p.reqs = [] -> PoolInv p ->
      (forall nd, Membership.mem p.nodes nd -> nd.ready = true) ->
      exists q, PSteps p q /\ q.reqs = [] /\ q.nodes = [] /\ q.total = p.total := by
    intro ns; induction ns with
    | nil => intro p hl hr _ _; exact Exists.intro p (And.intro (PSteps.refl p) (And.intro hr (And.intro hl rfl)))
    | cons nd ns ih =>
      intro p hp hr hip hrd
      have hrc : nd.rc = 0 := by have := hip.2.1 nd (by rw [hp]; simp); rw [this, hr]; rfl
      have s1 := PStep.evict p [] ns nd hp hrc (hrd nd (by rw [hp]; simp))
      exact (ih (Pool.mk p.total (p.free + 1) p.reqs ([] ++ ns)) (by rfl) hr (pstep_inv _ _ s1 hip)
        fun x hx => hrd x (by rw [hp]; exact List.mem_cons_of_mem _ hx)).elim
        fun q hq => Exists.intro q (And.intro (psteps_trans _ _ _ (psteps_one _ _ s1) hq.1) hq.2)
  obtain ⟨q, hq, hqr, hqn, hqt⟩ := phaseC _ pb rfl hpbr hib hpbrd
  have hall := psteps_trans _ _ _ hpa (psteps_trans _ _ _ hpb hq)
  have hc := (psteps_inv p q hall hi).1
  rw [hqr, hqn, psteps_total p q hall] at hc; simp only [privSum, List.length_nil] at hc
  exact Exists.intro q (And.intro hall (And.intro hqr (And.intro hqn (by omega))))

/-- Non-vacuity: a release that forgets the private blocks, skips a refcount drop,
    or leaves a pending block without its owner breaks the invariant, so it
    detects real leaks. -/
theorem leaky_release_detected :
    ¬ PoolInv ⟨4, 2, [], []⟩ ∧ PoolInv ⟨4, 2, [⟨7, 2, []⟩], []⟩ ∧
      ¬ PoolInv ⟨4, 3, [], [⟨1, 1, true, 0⟩]⟩ ∧ ¬ PoolInv ⟨4, 3, [⟨7, 0, []⟩], [⟨1, 0, false, 7⟩]⟩ := by
  unfold PoolInv; simp [privSum, refCount]
/-! ## 4. Padded `SHM_DMA_AR_ASYNC` slices (`tp4-batch-dma-ar-add`) -/

/-- 131072 bf16 elements = 256 KiB, the full-duplex DMA threshold. -/
def DMA_MIN : Nat := 131072

/-- `np = (if (fx>= cap 131072) (imax n 131072) n)`. -/
def padN (n cap : Nat) : Nat := if DMA_MIN ≤ cap then max n DMA_MIN else n

/-- Zero out-of-bounds DMA: for every shape with `n ≤ cap` the padded length stays
    within the projection buffer capacity. -/
theorem pad_le_cap (n cap : Nat) (h : n ≤ cap) : padN n cap ≤ cap := by
  unfold padN DMA_MIN; split <;> omega

/-- Whenever the buffer can hold it, the slice always meets the DMA threshold. -/
theorem pad_ge_min (n cap : Nat) (h : DMA_MIN ≤ cap) : DMA_MIN ≤ padN n cap := by
  unfold padN; split <;> omega

/-- Padding never shrinks a slice. -/
theorem pad_ge_n (n cap : Nat) : n ≤ padN n cap := by
  unfold padN; split <;> omega

/-- Small buffers are never padded; large slices are never padded. -/
theorem pad_id_small_cap (n cap : Nat) (h : cap < DMA_MIN) : padN n cap = n := by unfold padN; split <;> omega

theorem pad_id_large_n (n cap : Nat) (h : DMA_MIN ≤ n) : padN n cap = n := by
  unfold padN; split <;> omega

/-- The padded length is the least length that is at least `n` and meets the
    threshold (when the buffer allows it): no gratuitous over-read. -/
theorem pad_minimal (n cap m : Nat) (hc : DMA_MIN ≤ cap) (h1 : n ≤ m) (h2 : DMA_MIN ≤ m) :
    padN n cap ≤ m := by
  unfold padN; split <;> omega

/-- Tail isolation: every padded-tail index `j ∈ [n, np)` is in bounds of the buffer and
    is never a downstream reader index (readers touch only `i < n`). -/
theorem tail_in_bounds (n cap j : Nat) (h : n ≤ cap) (hj : j < padN n cap) :
    j < cap ∧ (n ≤ j → ∀ i, i < n → i ≠ j) := by
  have := pad_le_cap n cap h; exact And.intro (by omega) fun hn i hi => by omega

/-- Exact tail length. -/
theorem tail_len (n cap : Nat) :
    padN n cap - n = (if DMA_MIN ≤ cap then DMA_MIN - n else 0) := by
  unfold padN; split <;> omega

/-- Elementwise all-reduce `sum` over the first `len` elements of every rank's
    buffer; elements at or past `len` keep rank 0's value. -/
def arSum (bufs : List (Nat → Int)) (len : Nat) (i : Nat) : Int :=
  if i < len then (bufs.map fun b => b i).foldr (· + ·) 0 else (bufs.headD fun _ => 0) i

/-- Semantic tail isolation: the reader-visible prefix `[0, n)` of the padded
    all-reduce equals the unpadded all-reduce. -/
theorem ar_pad_prefix_eq (bufs : List (Nat → Int)) (n cap i : Nat) (hi : i < n) :
    arSum bufs (padN n cap) i = arSum bufs n i := by
  have := pad_ge_n n cap; unfold arSum; simp [show i < padN n cap by omega, hi]

/-- Non-interference: whatever stale data sits in the padded tail of any rank,
    the reader-visible prefix is identical. -/
theorem ar_tail_noninterference (bufs bufs' : List (Nat → Int)) (n cap : Nat)
    (hlen : bufs.length = bufs'.length)
    (hagree : ∀ k i, k < bufs.length → i < n → (bufs.getD k fun _ => 0) i = (bufs'.getD k fun _ => 0) i) :
    ∀ i, i < n → arSum bufs (padN n cap) i = arSum bufs' (padN n cap) i := by
  intro i hi
  rw [ar_pad_prefix_eq bufs n cap i hi, ar_pad_prefix_eq bufs' n cap i hi]; unfold arSum; simp only [hi, ite_true]
  induction bufs generalizing bufs' with
  | nil => cases bufs' with | nil => rfl | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases bufs' with | nil => simp at hlen | cons b' bs' =>
      have h0 := hagree 0 i (by simp) hi; simp only [List.getD_cons_zero] at h0; simp only [List.map_cons,
        List.foldr_cons]
      rw [h0, ih bs' (by simpa using hlen) (fun k j hk hj => by simpa using hagree (k + 1) j (by simp; omega) hj)]

/-! ## 5. `tp4-ceil-bucket` coverage and mb=2 half-split evenness -/

/-- `all-buckets` of `lib/ml/tp4_awq_engine.aln`, in order. -/
def BUCKETS : List Nat :=
  [1, 2, 4, 8, 16, 32, 48, 64, 80, 96, 112, 128, 160, 192, 256, 384, 512, 544, 576, 640, 768,
   1024, 1536, 2048]

/-- `tp4-bucket-of`: the first bucket `>= n` (`none` models the `-1` sentinel). -/
def bucketOf : List Nat → Nat → Option Nat
  | [], _ => none
  | b :: bs, n => if n ≤ b then some b else bucketOf bs n

/-- `tp4-ceil-bucket`: fails closed (`error`) outside `[1, 2048]`. -/
def ceilBucket (t : Int) : Option Nat :=
  if t ≤ 0 ∨ 2048 < t then none else bucketOf BUCKETS t.toNat

/-- Certificate of the canonical table: 24 strictly increasing buckets in `[1, 2048]`
    containing `2048`, every bucket `≥ 2` even. -/
theorem buckets_canonical :
    BUCKETS.length = 24 ∧ BUCKETS.Pairwise (· < ·) ∧ (∀ b, b ∈ BUCKETS → 1 ≤ b ∧ b ≤ 2048) ∧
      2048 ∈ BUCKETS ∧ (∀ b, b ∈ BUCKETS → 2 ≤ b → b % 2 = 0) := by
  decide

theorem bucketOf_spec (l : List Nat) (n b : Nat) (h : bucketOf l n = some b) : b ∈ l ∧ n ≤ b := by
  induction l with | nil => simp [bucketOf] at h | cons x xs ih =>
    simp only [bucketOf] at h; split at h
    · cases h; exact ⟨List.mem_cons_self, by omega⟩
    · have := ih h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem bucketOf_isSome (l : List Nat) (n b : Nat) (hb : b ∈ l) (hn : n ≤ b) :
    ∃ c, bucketOf l n = some c := by
  induction l with | nil => simp at hb | cons x xs ih =>
    simp only [bucketOf]; split; exact Exists.intro x rfl
    rcases List.mem_cons.mp hb with rfl | hb; contradiction; exact ih hb

/-- In a sorted list the first bucket `>= n` is the smallest such bucket. -/
theorem bucketOf_min (l : List Nat) (n b : Nat) (hs : l.Pairwise (· < ·)) (h : bucketOf l n = some b) :
    ∀ b', b' ∈ l → n ≤ b' → b ≤ b' := by
  induction l with | nil => simp [bucketOf] at h | cons x xs ih =>
    rw [List.pairwise_cons] at hs; simp only [bucketOf] at h; intro b' hb' hn; split at h
    . cases h; rcases List.mem_cons.mp hb' with rfl | hb'; omega; have := hs.1 b' hb'; omega
    . rcases List.mem_cons.mp hb' with rfl | hb'; omega; exact ih hs.2 h b' hb' hn

/-- Exact coverage: for EVERY `tmax ∈ [1, 2048]`, `tp4-ceil-bucket` succeeds with a
    canonical bucket `b` such that `tmax ≤ b ≤ 2048`, `b` is the smallest canonical
    bucket covering `tmax`, and `b` is even whenever `tmax ≥ 2` (so in particular
    whenever `tmax ≥ 12`). -/
theorem ceil_bucket_exact (t : Int) (h1 : 1 ≤ t) (h2 : t ≤ 2048) :
    ∃ b, ceilBucket t = some b ∧ b ∈ BUCKETS ∧ t ≤ b ∧ b ≤ 2048 ∧
      (∀ b', b' ∈ BUCKETS → t ≤ b' → b ≤ b') ∧ (2 ≤ t → b % 2 = 0) := by
  have hn : t.toNat ≤ 2048 := by omega
  obtain ⟨b, hb⟩ := bucketOf_isSome BUCKETS t.toNat 2048 buckets_canonical.2.2.2.1 hn
  have hsp := bucketOf_spec BUCKETS t.toNat b hb; have hmin := bucketOf_min BUCKETS t.toNat b buckets_canonical.2.1 hb
  refine Exists.intro b (And.intro ?_ (And.intro hsp.1 (And.intro (by omega) (And.intro
    (buckets_canonical.2.2.1 b hsp.1).2 (And.intro (fun b' hb' ht => hmin b' hb' (by omega))
      fun ht => buckets_canonical.2.2.2.2 b hsp.1 (by omega))))))
  unfold ceilBucket; simp only [show Not (t <= 0 \/ 2048 < t) by omega, ite_false]; exact hb

/-- The task's statement: even whenever `tmax ≥ 12`. -/
theorem ceil_bucket_even_ge_12 (t : Int) (h1 : 12 ≤ t) (h2 : t ≤ 2048) (b : Nat)
    (h : ceilBucket t = some b) : b % 2 = 0 := by
  obtain ⟨c, hc, _, _, _, _, he⟩ := ceil_bucket_exact t (by omega) h2
  rw [h] at hc; cases hc; exact he (by omega)

/-- Fail closed outside the supported range. -/
theorem ceil_bucket_rejects (t : Int) (h : t ≤ 0 ∨ 2048 < t) : ceilBucket t = none := by
  unfold ceilBucket; simp only [h, ite_true]

/-- Every canonical bucket maps to itself (so `tp4-validate-tmax!` and
    `tp4-ceil-bucket` agree on the canonical set). -/
theorem ceil_bucket_idem (b : Nat) (hb : b ∈ BUCKETS) : ceilBucket b = some b := by
  have h1 := buckets_canonical.2.2.1 b hb; refine (ceil_bucket_exact b (by omega) (by omega)).elim fun c H => ?_
  have := H.2.2.2.2.1 b hb (by omega); have := H.2.2.1; rw [H.1]; congr 1; omega

/-- Monotone: a larger `tmax` never selects a smaller bucket. -/
theorem ceil_bucket_mono (t t' : Int) (h1 : 1 ≤ t) (h : t ≤ t') (h2 : t' ≤ 2048) (b b' : Nat)
    (hb : ceilBucket t = some b) (hb' : ceilBucket t' = some b') : b ≤ b' := by
  obtain ⟨c, hc, _, _, _, hmin, _⟩ := ceil_bucket_exact t h1 (by omega)
  obtain ⟨c', hc', hm', ht', _, _, _⟩ := ceil_bucket_exact t' (by omega) h2
  rw [hb] at hc; rw [hb'] at hc'; cases hc; cases hc'; exact hmin b' hm' (by omega)

/-- Full step coverage of `tp4-buckets`: every step size `1 ≤ t' ≤ tmax` has a
    captured bucket, namely its own ceiling bucket, inside
    `filter (· ≤ ceil tmax) all-buckets`. -/
theorem tp4_buckets_cover (t t' : Int) (h1 : 1 ≤ t') (h : t' ≤ t) (h2 : t ≤ 2048) (b : Nat)
    (hb : ceilBucket t = some b) :
    ∃ b', ceilBucket t' = some b' ∧ b' ∈ BUCKETS.filter (fun x => decide (x ≤ b)) ∧ t' ≤ b' := by
  obtain ⟨c', hc', hm', ht', _, _, _⟩ := ceil_bucket_exact t' h1 (by omega)
  have := ceil_bucket_mono t' t h1 h h2 c' b hc' hb
  exact ⟨c', hc', List.mem_filter.mpr ⟨hm', by simp [this]⟩, ht'⟩

/-- Every bucket chosen for `tmax ≥ 12` splits exactly into two non-empty halves. -/
theorem ceil_bucket_half_split (t : Int) (h1 : 12 ≤ t) (h2 : t ≤ 2048) :
    ∃ b, ceilBucket t = some b ∧ b / 2 + b / 2 = b ∧ 6 ≤ b / 2 ∧ b / 2 ≤ 1024 := by
  obtain ⟨b, hb, _, htb, hb2, _, he⟩ := ceil_bucket_exact t (by omega) h2
  have := he (by omega); exact Exists.intro b (And.intro hb (And.intro (by omega) (And.intro (by omega) (by omega))))

/-- Non-vacuity: the odd bucket `1` exists and is exactly what `tmax = 1` selects,
    so the `tmax ≥ 2` evenness bound is tight. -/
theorem ceil_bucket_one : ceilBucket 1 = some 1 := by decide
/-! ## 6. LIFO KV-pressure preemption (`preempt-seq`, `relieve-kv`, `plan-decodes`) -/

/-! ### Pool: the victim's `release-seq` without retiring it -/

/-- A sequence's references on node `n` are part of its refcount. -/
theorem count_le_refCount (n : Nat) (rs : List Req) (x : Req) (hx : x ∈ rs) :
    x.refs.count n ≤ refCount n rs := by
  induction rs with
  | nil => simp at hx
  | cons y ys ih => simp only [refCount]; rcases List.mem_cons.mp hx with rfl | hx; omega; have := ih hx; omega

/-- A pending node held by `r` is owned by `r`: its refcount is 1, so no other sequence holds it and the
    invariant's owner witness is `r` itself. -/
theorem pending_owner (p : Pool) (l1 l2 : List Req) (r : Req) (he : p.reqs = l1 ++ r :: l2)
    (hi : PoolInv p) (nd : RNode) (hnd : nd ∈ p.nodes) (hp : nd.ready = false) (hn : nd.nid ∈ r.refs) :
    nd.owner = r.rid := by
  obtain ⟨h1, x, hx, hxo, hxn⟩ := hi.2.2.2.2 nd hnd hp
  have hrc := hi.2.1 nd hnd; rw [he] at hrc hx
  rcases mem_split x r l1 l2 hx with rfl | hx'
  · exact hxo.symm
  have := List.count_pos_iff.mpr hn; have := List.count_pos_iff.mpr hxn
  have hle := count_le_refCount nd.nid (l1 ++ l2) x hx'; simp only [refCount_append, refCount] at hrc hle; omega

/-- `release-seq` of one sequence (a preemption victim, or a finished or aborted sequence): every held reference
    is given back one at a time (`rx-drop` of a pending node it owns, `rx-release` of a ready node), then its
    private blocks are freed. It ends live with zero blocks and zero references, every other sequence is
    untouched, no radix node is added, and the invariant holds throughout. -/
theorem release_seq (p : Pool) (l1 l2 : List Req) (r : Req) (he : p.reqs = l1 ++ r :: l2) (hi : PoolInv p) :
    ∃ q, PSteps p q ∧ q.reqs = l1 ++ ⟨r.rid, 0, []⟩ :: l2 ∧ q.total = p.total ∧ PoolInv q ∧
      q.nodes.length ≤ p.nodes.length := by
  have h1 : ∃ q, PSteps p q ∧ q.reqs = l1 ++ ⟨r.rid, r.priv, []⟩ :: l2 ∧ q.total = p.total ∧ PoolInv q ∧
      q.nodes.length ≤ p.nodes.length := by
    induction hrf : r.refs generalizing p r with
    | nil =>
      refine ⟨p, PSteps.refl p, ?_, rfl, hi, Nat.le_refl _⟩
      rw [he]; cases r; simp only at hrf; rw [hrf]
    | cons n rest ih =>
      have hn : n ∈ r.refs := by rw [hrf]; simp
      obtain ⟨o, ho, hon⟩ := hi.2.2.1 r (by rw [he]; simp) n hn
      have key : exists q', PStep p q' /\ q'.reqs = l1 ++ Req.mk r.rid r.priv (r.refs.erase n) :: l2 /\
          q'.nodes.length <= p.nodes.length := by
        cases hrd : o.ready
        . subst hon; refine (List.append_of_mem ho).elim fun m1 h => h.elim fun m2 hm => Exists.intro _ (And.intro
            (PStep.drop p l1 l2 r m1 m2 o he hm hrd (pending_owner p l1 l2 r he hi o ho hrd hn) hn) (And.intro rfl ?_))
          rw [hm]; simp only [List.length_append, List.length_cons]; omega
        . exact Exists.intro _ (And.intro (PStep.unref p l1 l2 r n he hn (Exists.intro o (And.intro ho
            (And.intro hon hrd)))) (And.intro rfl (Nat.le_of_eq (length_bumpRc _ _ _))))
      refine key.elim fun q' K => (ih _ _ K.2.1 (pstep_inv _ _ K.1 hi) (by rw [hrf]; simp)).elim fun q hq => ?_
      exact Exists.intro q (And.intro (psteps_trans _ _ _ (psteps_one _ _ K.1) hq.1) (And.intro hq.2.1 (And.intro
        (hq.2.2.1.trans (pstep_total _ _ K.1)) (And.intro hq.2.2.2.1 (Nat.le_trans hq.2.2.2.2 K.2.2)))))
  obtain ⟨q1, hq1, hq1r, hq1t, hq1i, hq1l⟩ := h1
  have s2 := PStep.freePriv q1 l1 l2 ⟨r.rid, r.priv, []⟩ hq1r
  exact ⟨_, PSteps.tail _ _ _ hq1 s2, rfl, hq1t, pstep_inv _ _ s2 hq1i, hq1l⟩

/-- `preempt-seq` on the pool: the victim's `release-seq` (pending nodes dropped, ready references released,
    private blocks freed), after which it stays a live sequence with zero blocks and zero references, requeued at
    the head of the waiting queue for recompute (`try-admit-one` re-admits it like a fresh submission). -/
def Preempt (p q : Pool) : Prop :=
  ∃ l1 l2 r, p.reqs = l1 ++ r :: l2 ∧ PSteps p q ∧ q.reqs = l1 ++ ⟨r.rid, 0, []⟩ :: l2

/-- Preemption is always possible: from every invariant state, any live sequence can be preempted, the
    invariant holds afterwards, and at least the victim's private blocks are back on the free list. -/
theorem preempt_exists (p : Pool) (l1 l2 : List Req) (r : Req) (he : p.reqs = l1 ++ r :: l2) (hi : PoolInv p) :
    ∃ q, Preempt p q ∧ q.reqs = l1 ++ ⟨r.rid, 0, []⟩ :: l2 ∧ PoolInv q ∧ q.total = p.total ∧
      p.free + r.priv ≤ q.free := by
  obtain ⟨q, hq, hqr, hqt, hqi, hql⟩ := release_seq p l1 l2 r he hi
  refine ⟨q, ⟨l1, l2, r, he, hq, hqr⟩, hqr, hqi, hqt, ?_⟩
  have cp := hi.1; have cq := hqi.1; rw [he, privSum_append] at cp; rw [hqr, privSum_append] at cq
  simp only [privSum] at cp cq; omega

/-- `PoolInv` is preserved by every preemption. -/
theorem preempt_inv (p q : Pool) (h : Preempt p q) (hi : PoolInv p) : PoolInv q := by
  obtain ⟨_, _, _, _, hs, _⟩ := h
  exact psteps_inv p q hs hi

/-- Scheduler steps with KV-pressure preemption: every pool transition, or a preemption. -/
inductive SStep : Pool → Pool → Prop where
  | step (p q : Pool) : PStep p q → SStep p q
  | preempt (p q : Pool) : Preempt p q → SStep p q

/-- Reflexive-transitive closure of `SStep`: arbitrary interleavings of admissions, prefill, decode,
    finishing, aborts, eviction and preemptions. -/
inductive SSteps : Pool → Pool → Prop where
  | refl (p : Pool) : SSteps p p
  | tail (p q s : Pool) : SSteps p q → SStep q s → SSteps p s

/-- Every interleaving with preemptions is itself a run of pool transitions. -/
theorem ssteps_psteps (p q : Pool) (h : SSteps p q) : PSteps p q := by
  induction h with | refl => exact PSteps.refl _ | tail q s _ hqs ih =>
    cases hqs with | step hs => exact PSteps.tail _ _ _ ih hs | preempt hp =>
      obtain ⟨_, _, _, _, hs, _⟩ := hp
      exact psteps_trans _ _ _ ih hs

/-- Zero KV block leaks across arbitrary preemption interleavings: every state reachable from the empty pool
    satisfies the invariant (exact conservation `free + Σ private + #nodes = total`, exact refcounts, no
    dangling reference, unique ids, pending nodes held once by their owner)... -/
theorem kv_zero_leak_preempt (N : Nat) (q : Pool) (h : SSteps ⟨N, N, [], []⟩ q) :
    PoolInv q ∧ q.free + privSum q.reqs + q.nodes.length = N :=
  kv_zero_leak N q (ssteps_psteps _ q h)

/-- ... and draining after any such interleaving (preempted sequences included) returns every block. -/
theorem kv_drain_after_preempts (N : Nat) (q : Pool) (h : SSteps ⟨N, N, [], []⟩ q) :
    ∃ s, PSteps q s ∧ s.reqs = [] ∧ s.nodes = [] ∧ s.free = N := by
  have ht : q.total = N := psteps_total _ q (ssteps_psteps _ q h)
  rw [<- ht]; exact kv_drain_restores_all q (kv_zero_leak_preempt N q h).1

/-! ### Retry loop termination (`relieve-kv` inside `plan-decodes`) -/

/-- Outcome of `plan-decodes` for one sequence `rid` whose decode block allocation failed: `ok` (the block was
    allocated after preempting newer sequences), `self` (`rid` was the newest running sequence and was preempted
    itself), `fail` (`rid` was the sole running sequence: `force-finish`, finish reason "length"). -/
inductive Relief where
  | ok
  | self
  | fail
  deriving DecidableEq

/-- The allocation-retry loop of `plan-decodes` / `relieve-kv`, returning (outcome, running list, number of
    `'retry` preemptions). `canAlloc run` is an arbitrary oracle for "`ensure-decode-block` succeeds with the
    running set `run`": nothing is assumed about how many blocks a victim frees (possibly zero, when all its
    blocks are radix nodes still shared with other sequences). The victim is the newest running sequence (LIFO). -/
def relieveLoop (canAlloc : List Nat → Bool) (rid : Nat) (run : List Nat) : Relief × List Nat × Nat :=
  if canAlloc run then (Relief.ok, run, 0) else
  match h : run.getLast? with
  | none => (Relief.fail, run, 0)
  | some v =>
    if v = rid then
      (if run.length = 1 then (Relief.fail, run.erase rid, 0) else (Relief.self, run.erase rid, 0))
    else
      let r := relieveLoop canAlloc rid (run.erase v)
      (r.1, r.2.1, r.2.2 + 1)
termination_by run.length
decreasing_by
  have hv := List.mem_of_getLast? h
  rw [List.length_erase_of_mem hv]
  have : 0 < run.length := List.length_pos_of_mem hv
  omega

/-- Every `'retry` strictly shortens the running list. -/
theorem retry_decreases (run : List Nat) (v : Nat) (h : run.getLast? = some v) :
    (run.erase v).length < run.length := by
  have hv := List.mem_of_getLast? h; rw [List.length_erase_of_mem hv]; have := List.length_pos_of_mem hv; omega

/-- The loop preempts at most `running.length` victims: no infinite preemption loop, whatever the allocator
    does (`relieveLoop` itself is a total function, accepted by Lean's termination checker). -/
theorem relieve_retries_le (c : List Nat → Bool) (rid : Nat) (run : List Nat) :
    (relieveLoop c rid run).2.2 ≤ run.length := by
  fun_induction relieveLoop c rid run with
  | case5 run hc v h hne r ih => have := retry_decreases run v h; simp only [r]; omega
  | _ => simp

/-- Each preemption removes exactly one running sequence: the final running list plus the preempted victims
    (and `rid` itself on `self` / `fail`) account for the whole running list. -/
theorem relieve_accounting (c : List Nat → Bool) (rid : Nat) (run : List Nat) (hr : rid ∈ run) :
    (relieveLoop c rid run).2.1.length + (relieveLoop c rid run).2.2 +
      (if (relieveLoop c rid run).1 = Relief.ok then 0 else 1) = run.length := by
  fun_induction relieveLoop c rid run with
  | case1 => simp
  | case2 run hc h => simp [List.getLast?_eq_none_iff] at h; subst h; simp at hr
  | case3 run hc hl h | case4 run hc hl h =>
    have hm := List.mem_of_getLast? h; have := List.length_pos_of_mem hm; simp [List.length_erase_of_mem hm]; omega
  | case5 run hc v h hne r ih =>
    have hm := List.mem_of_getLast? h; have := List.length_pos_of_mem hm
    have hih := ih ((List.mem_erase_of_ne (Ne.symm hne)).mpr hr); rw [List.length_erase_of_mem hm] at hih
    simp only [r]; split <;> rename_i hk <;> simp only [hk, ite_true, ite_false] at hih <;> omega

/-- `rid` is never a `'retry` victim: on `ok` it is still running (and holds its decode block); on `self` and
    `fail` it leaves the running list (requeued, or finished with "length"), given unique running ids. -/
theorem relieve_rid (c : List Nat → Bool) (rid : Nat) (run : List Nat) (hr : rid ∈ run) (hnd : run.Nodup) :
    ((relieveLoop c rid run).1 = Relief.ok → rid ∈ (relieveLoop c rid run).2.1) ∧
    ((relieveLoop c rid run).1 ≠ Relief.ok → rid ∉ (relieveLoop c rid run).2.1) := by
  fun_induction relieveLoop c rid run with
  | case1 => simp [hr]
  | case2 run hc h => simp [List.getLast?_eq_none_iff] at h; subst h; simp at hr
  | case3 run hc hl h | case4 run hc hl h => simp [List.Nodup.mem_erase_iff hnd]
  | case5 run hc v h hne r ih => exact ih ((List.mem_erase_of_ne (Ne.symm hne)).mpr hr) (hnd.erase v)

/-- The loop never runs out of victims: with `rid` running, the newest running sequence always exists. -/
theorem relieve_victim_exists (run : List Nat) (rid : Nat) (hr : rid ∈ run) : ∃ v, run.getLast? = some v := by
  cases h : run.getLast? with
  | none => simp [List.getLast?_eq_none_iff] at h; subst h; simp at hr
  | some v => exact ⟨v, rfl⟩

/-- Within one `plan-decodes` pass over `rids = running`, the running list has the shape `done ++ rest`: `done`
    are the already-visited sequences still running (each got its decode segment), `rest` starts at the sequence
    `rid` being placed. Admissions never happen inside the pass and preemption only removes, so the order of
    `rids` is kept. The LIFO victim (newest running sequence) then lies in `rest`: a sequence that already
    received a decode segment in this pass is never preempted by it. -/
theorem lifo_victim_not_scheduled (done rest : List Nat) (rid v : Nat) (hnd : (done ++ rest).Nodup)
    (hr : rid ∈ rest) (hv : (done ++ rest).getLast? = some v) : v ∈ rest ∧ v ∉ done := by
  have hl : (done ++ rest).getLast? = rest.getLast? := by
    rw [List.getLast?_append]; cases hb : rest.getLast? with
    | none => simp [List.getLast?_eq_none_iff] at hb; exact absurd hb (List.ne_nil_of_mem hr)
    | some x => simp
  rw [hl] at hv; rw [List.nodup_append] at hnd
  exact And.intro (List.mem_of_getLast? hv) fun hvd => hnd.2.2 v hvd v (List.mem_of_getLast? hv) rfl

/-- The pass shape survives a `'retry`: removing the victim `v ≠ rid` from `rest` keeps `done` intact, keeps `rid`
    in `rest` and keeps ids unique, so `lifo_victim_not_scheduled` applies to every retry of the pass. -/
theorem lifo_retry_shape (done rest : List Nat) (rid v : Nat) (hnd : (done ++ rest).Nodup) (hr : rid ∈ rest)
    (hv : (done ++ rest).getLast? = some v) (hne : v ≠ rid) :
    (done ++ rest).erase v = done ++ rest.erase v ∧ rid ∈ rest.erase v ∧ (done ++ rest.erase v).Nodup := by
  have hvd := (lifo_victim_not_scheduled done rest rid v hnd hr hv).2
  refine ⟨List.erase_append_right _ hvd, (List.mem_erase_of_ne (Ne.symm hne)).mpr hr, ?_⟩
  rw [List.nodup_append] at hnd ⊢
  exact ⟨hnd.1, hnd.2.1.erase v, fun a ha b hb => hnd.2.2 a ha b (List.mem_of_mem_erase hb)⟩

/-! ### Victim token and position conservation (`preempt-seq` recompute-on-requeue) -/

/-- Token state of one sequence: the original prompt `p0` (`'plen0` tokens), the generated tokens `G` in order
    (the code keeps them newest-first in `'out`, `'gen = |G|`), the number `gbase` already folded into the prompt
    `toks` (`'toks`, `'plen = |toks|`), and `max_new`. -/
structure SeqTok where
  p0 : List Nat
  G : List Nat
  gbase : Nat
  toks : List Nat
  maxNew : Nat

/-- Token invariant: `toks = p0 ++ take gbase G` and `gbase ≤ gen ≤ max_new`. -/
def TokInv (s : SeqTok) : Prop :=
  s.toks = s.p0 ++ s.G.take s.gbase ∧ s.gbase ≤ s.G.length ∧ s.G.length ≤ s.maxNew

/-- Position of the next decode token in `plan-decodes`: `pos = plen + (gen - gbase) - 1`. -/
def decodePos (s : SeqTok) : Nat := s.toks.length + (s.G.length - s.gbase) - 1

/-- `preempt-seq`: `fresh = reverse (take (gen - gbase) out)` with `out = reverse G`, `toks := toks ++ fresh`,
    `plen := plen + |fresh|`, `gbase := gen`. -/
def preemptTok (s : SeqTok) : SeqTok :=
  ⟨s.p0, s.G, s.G.length, s.toks ++ (s.G.reverse.take (s.G.length - s.gbase)).reverse, s.maxNew⟩

/-- One decoded token `t` (`'gen + 1`, `'out := t :: out`). -/
def decodeTok (s : SeqTok) (t : Nat) : SeqTok := ⟨s.p0, s.G ++ [t], s.gbase, s.toks, s.maxNew⟩

/-- A fresh submission: nothing generated, nothing folded. -/
def freshTok (p0 : List Nat) (maxNew : Nat) : SeqTok := ⟨p0, [], 0, p0, maxNew⟩

/-- The folded tokens are exactly the generated tokens not yet in the prompt, oldest first. -/
theorem fresh_eq_drop (s : SeqTok) : (s.G.reverse.take (s.G.length - s.gbase)).reverse = s.G.drop s.gbase := by
  rw [List.reverse_take]; simp only [List.length_reverse, List.reverse_reverse]
  by_cases h : s.gbase ≤ s.G.length
  · congr 1; omega
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

/-- After a preemption the prompt is the original prompt followed by EVERY generated token, in order: zero lost
    and zero duplicated tokens. -/
theorem preempt_toks_exact (s : SeqTok) (h : TokInv s) : (preemptTok s).toks = s.p0 ++ s.G := by
  simp only [preemptTok, fresh_eq_drop, h.1, List.append_assoc, List.take_append_drop]

theorem plen_eq (s : SeqTok) (h : TokInv s) : s.toks.length = s.p0.length + s.gbase := by
  rw [h.1, List.length_append, List.length_take]; have := h.2.1; omega

/-- A preemption preserves the token invariant. -/
theorem preempt_tokinv (s : SeqTok) (h : TokInv s) : TokInv (preemptTok s) := by
  refine ⟨?_, Nat.le_refl _, h.2.2⟩
  rw [preempt_toks_exact s h]; simp [preemptTok]

/-- The token budget is conserved: `new_plen + (max_new - gen) = orig_plen + max_new`. -/
theorem preempt_budget (s : SeqTok) (h : TokInv s) :
    (preemptTok s).toks.length + (s.maxNew - s.G.length) = s.p0.length + s.maxNew := by
  rw [preempt_toks_exact s h, List.length_append]; have := h.2.2; omega

/-- The decode position is conserved: after the recompute prefill the next token goes to the same position,
    `decode_pos = plen + (gen - gbase) - 1 = orig_plen + gen - 1`, with no truncated subtraction (a scheduled
    sequence has a non-empty prompt, `plen > 0`). -/
theorem preempt_decode_pos (s : SeqTok) (h : TokInv s) (hp0 : 0 < s.toks.length) :
    decodePos (preemptTok s) = decodePos s ∧ decodePos s = s.p0.length + s.G.length - 1 ∧
      decodePos s + 1 = s.toks.length + (s.G.length - s.gbase) := by
  have hp := plen_eq s h; have hq := plen_eq (preemptTok s) (preempt_tokinv s h); have := h.2.1
  simp only [decodePos, preemptTok] at hq |-; exact And.intro (by omega) (And.intro (by omega) (by omega))

/-- Preempting again before any new token folds nothing. -/
theorem preempt_idem (s : SeqTok) : preemptTok (preemptTok s) = preemptTok s := by simp [preemptTok]

/-- Decoding a token below `max_new` preserves the token invariant. -/
theorem decode_tokinv (s : SeqTok) (t : Nat) (h : TokInv s) (hlt : s.G.length < s.maxNew) :
    TokInv (decodeTok s t) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [decodeTok, h.1, List.take_append_of_le_length h.2.1]
  all_goals (simp only [decodeTok, List.length_append, List.length_singleton]; have := h.2.1; omega)

/-- Arbitrary interleavings of decodes (below `max_new`) and preemptions of one sequence. -/
inductive TokSteps : SeqTok → SeqTok → Prop where
  | refl (s : SeqTok) : TokSteps s s
  | decode (s u : SeqTok) (t : Nat) : TokSteps s u → u.G.length < u.maxNew → TokSteps s (decodeTok u t)
  | preempt (s u : SeqTok) : TokSteps s u → TokSteps s (preemptTok u)

/-- From a fresh submission, after ANY interleaving of decodes and preemptions, the prompt is the original prompt
    followed by the first `gbase` generated tokens, the budget and the decode position are exact, and the next
    preemption folds every outstanding token. -/
theorem tok_conserved (p0 : List Nat) (maxNew : Nat) (u : SeqTok) (h : TokSteps (freshTok p0 maxNew) u) :
    TokInv u ∧ u.p0 = p0 ∧ u.maxNew = maxNew ∧ (preemptTok u).toks = p0 ++ u.G ∧
      (preemptTok u).toks.length + (maxNew - u.G.length) = p0.length + maxNew := by
  have hi : TokInv u ∧ u.p0 = p0 ∧ u.maxNew = maxNew := by
    induction h with
    | refl => exact And.intro (by simp [freshTok, TokInv]) (And.intro rfl rfl)
    | decode u t _ hlt ih => exact ⟨decode_tokinv u t ih.1 hlt, ih.2.1, ih.2.2⟩
    | preempt u _ ih => exact ⟨preempt_tokinv u ih.1, ih.2.1, ih.2.2⟩
  obtain ⟨hinv, hp0, hmx⟩ := hi
  exact And.intro hinv (And.intro hp0 (And.intro hmx (And.intro (by rw [preempt_toks_exact u hinv, hp0])
    (by rw [<- hp0, <- hmx]; exact preempt_budget u hinv))))

/-- Non-vacuity: folding `'out` without reversing it (newest-first) would scramble the recomputed prompt, so the
    `reverse` in `preempt-seq` is necessary. -/
theorem unreversed_fold_detected :
    let s : SeqTok := ⟨[9], [1, 2], 0, [9], 4⟩
    TokInv s ∧ s.toks ++ s.G.reverse.take (s.G.length - s.gbase) ≠ s.p0 ++ s.G := by
  refine ⟨⟨rfl, by decide, by decide⟩, by decide⟩

end AlienML.ServingSafety
