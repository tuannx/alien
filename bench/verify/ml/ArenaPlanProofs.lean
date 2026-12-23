/- Memory safety of the Alien-ML compiled-plan CPU scratch arena and of the
   plan-run failure rollback in `ext/ml/rt_plan.h`
   (`rt_plan_arena_build`, `RtArenaCand`, `RtArenaPlaced`, the `plan_exec`
   loop and the `plan_failed` cleanup of `handle_plan_run`).

   Pure Lean 4 `Init` only (no Mathlib). What is proved (0 sorry, 0 axiom, 0 admit):
   1. Aligned block sizes.  `aligned = max(64, (n + 63) & ~63) + RT_ARENA_REDZONE`
      is a multiple of 64, at least `n + redzone` (the raw bytes plus the
      trailing redzone fit), below `n + 64 + redzone`, monotone in `n`, and the
      bit mask `& ~63` equals rounding down to a multiple of 64.
   2. Gap scan.  For `placed[]` sorted by offset, the best-fit gap scan over
      the time-overlapping blocks returns an offset whose `[off, off + sz)` is
      disjoint from every placed block whose live interval
      `[op_idx, last_use]` overlaps the candidate's
      (`chosen_disjoint`), never below the leading redzone, and 64-aligned when
      all sizes and the redzone are.
   3. Whole build.  Inserting each block into `placed[]` by offset keeps it
      sorted and, by induction over every candidate, any two distinct ops
      whose live intervals overlap get non-aliasing byte ranges
      (`build_disjoint`), separated by at least one redzone
      (`build_redzone_separation`); all blocks are 64-aligned and end within
      `arena_bytes ≤ RT_PLAN_ARENA_MAX_BYTES`.  In particular an op's output
      block never aliases an input it reads, nor any intermediate live at the
      op's execution time.
   4. Failure rollback.  Over every reachable `plan_exec` state (fresh
      allocations, ops that release their own result, eager expiry), the
      `plan_failed` loop frees each still-held register handle exactly once,
      never frees a caller handle, and restores the live-handle set exactly:
      `live_handles_after_error = live_handles_before` (`rollback_restores_live`).
-/

namespace AlienML.Arena

/-! ## 1. Aligned block sizes -/

/-- `(n + 63) & ~63` as arithmetic: round up to a multiple of 64. -/
def alignUp64 (n : Nat) : Nat := (n + 63) / 64 * 64

/-- `RtArenaCand.aligned_bytes`: `max(64, alignUp64 n) + rz`. -/
def blockBytes (rz n : Nat) : Nat :=
  let a := alignUp64 n
  (if a < 64 then 64 else a) + rz

theorem alignUp64_mod (n : Nat) : alignUp64 n % 64 = 0 := by
  unfold alignUp64; exact Nat.mul_mod_left _ _

theorem alignUp64_ge (n : Nat) : n ≤ alignUp64 n := by
  unfold alignUp64; omega

theorem alignUp64_lt (n : Nat) : alignUp64 n < n + 64 := by
  unfold alignUp64; omega

theorem alignUp64_mono (a b : Nat) (h : a ≤ b) : alignUp64 a ≤ alignUp64 b := by
  unfold alignUp64; exact Nat.mul_le_mul_right 64 (Nat.div_le_div_right (by omega))

theorem alignUp64_of_aligned (n : Nat) (h : n % 64 = 0) : alignUp64 n = n := by
  unfold alignUp64; omega

theorem alignUp64_idem (n : Nat) : alignUp64 (alignUp64 n) = alignUp64 n :=
  alignUp64_of_aligned _ (alignUp64_mod n)

/-- The C mask `x & ~(size_t)63` on a 64-bit value rounds down to a multiple of 64. -/
theorem mask_eq_round_down (x : Nat) (hx : x < 2 ^ 64) :
    x &&& (2 ^ 64 - 64) = x / 64 * 64 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show 2 ^ 64 - 64 = 2 ^ 6 * (2 ^ 58 - 1) by decide,
    show x / 64 * 64 = 2 ^ 6 * (x / 2 ^ 6) by rw [Nat.mul_comm], Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases hi : 6 <= i
  . by_cases h2 : i < 64
    . simp [hi, Nat.sub_add_cancel hi, show i - 6 < 58 by omega]
    . simp [hi, Nat.sub_add_cancel hi, show Not (i - 6 < 58) by omega, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h2)))]
  . simp [hi]

/-- With a 64-multiple redzone (`0` or ASan's `64`), block sizes are 64-multiples. -/
theorem blockBytes_mod (rz n : Nat) (hrz : rz % 64 = 0) : blockBytes rz n % 64 = 0 := by
  simp only [blockBytes]; have := alignUp64_mod n; split <;> omega

/-- The raw `rec_nbytes` plus the trailing redzone fit inside the block. -/
theorem blockBytes_fits (rz n : Nat) : n + rz ≤ blockBytes rz n := by
  simp only [blockBytes]; have := alignUp64_ge n; split <;> omega

/-- Every block is at least one cache line plus the redzone. -/
theorem blockBytes_min (rz n : Nat) : 64 + rz ≤ blockBytes rz n := by
  simp only [blockBytes]; split <;> omega

/-- Padding waste is below one cache line for non-empty buffers. -/
theorem blockBytes_tight (rz n : Nat) (hn : 1 ≤ n) : blockBytes rz n < n + 64 + rz := by
  simp only [blockBytes]; have := alignUp64_lt n; split <;> omega

theorem blockBytes_mono (rz a b : Nat) (h : a ≤ b) : blockBytes rz a ≤ blockBytes rz b := by
  simp only [blockBytes]; have := alignUp64_mono a b h; split <;> split <;> omega

/-! ## 2. The best-fit gap scan of `rt_plan_arena_build` -/

/-- One `RtArenaPlaced` entry: byte range `[off, off + size)`, live over ops `[s, e]`. -/
structure Blk where
  off : Nat
  size : Nat
  s : Nat
  e : Nat
  deriving DecidableEq

/-- `placed[pi].start_idx <= e && s <= placed[pi].end_idx`. -/
def overlapT (b : Blk) (s e : Nat) : Prop := b.s ≤ e ∧ s ≤ b.e

instance (b : Blk) (s e : Nat) : Decidable (overlapT b s e) := by
  unfold overlapT; infer_instance

/-- Two blocks' byte ranges do not alias. -/
def bytesDisjoint (o1 z1 o2 z2 : Nat) : Prop := o1 + z1 ≤ o2 ∨ o2 + z2 ≤ o1

/-- Whether the gap `[pe, b.off)` improves the current best fit. -/
def better (sz pe : Nat) (b : Blk) (best : Option (Nat × Nat)) : Bool :=
  decide (pe ≤ b.off) && decide (sz ≤ b.off - pe) &&
    (match best with
     | none => true
     | some (g, _) => decide (b.off - pe < g))

/-- The inner `for (pi ...)` loop: `pe` is `prev_end`, `best` is
    `(best_gap, best_off)`; non-overlapping blocks are skipped. -/
def scanL (sz s e : Nat) : List Blk → Nat → Option (Nat × Nat) → Nat × Option (Nat × Nat)
  | [], pe, best => (pe, best)
  | b :: bs, pe, best =>
    if overlapT b s e then
      let best' := if better sz pe b best then some (b.off - pe, pe) else best
      let pe' := if b.off + b.size > pe then b.off + b.size else pe
      scanL sz s e bs pe' best'
    else scanL sz s e bs pe best

/-- `chosen = (best_off != SIZE_MAX) ? best_off : prev_end`, starting at `prev_end = RT_ARENA_REDZONE`. -/
def chosen (rz sz s e : Nat) (placed : List Blk) : Nat :=
  match (scanL sz s e placed rz none).2 with
  | some (_, o) => o
  | none => (scanL sz s e placed rz none).1

/-- `placed[]` is kept sorted by offset. -/
def SortedOff (l : List Blk) : Prop := l.Pairwise (fun a b => a.off ≤ b.off)

/-- Scan invariant over `processed ++ l` (with `Q` the processed blocks). -/
theorem scanL_spec (sz s e : Nat) :
    ∀ (l : List Blk) (pe : Nat) (best : Option (Nat × Nat)) (Q : Blk → Prop),
      SortedOff l →
      (∀ b, Q b → overlapT b s e → b.off + b.size ≤ pe) →
      (∀ g o, best = some (g, o) →
        (∀ b, Q b → overlapT b s e → bytesDisjoint o sz b.off b.size) ∧
        (∀ b ∈ l, o + sz ≤ b.off)) →
      (∀ b, (Q b ∨ b ∈ l) → overlapT b s e → b.off + b.size ≤ (scanL sz s e l pe best).1) ∧
      (∀ g o, (scanL sz s e l pe best).2 = some (g, o) →
        ∀ b, (Q b ∨ b ∈ l) → overlapT b s e → bytesDisjoint o sz b.off b.size) := by
  intro l; induction l with
  | nil =>
    intro pe best Q _ h1 h2; simp only [scanL, List.not_mem_nil, or_false]
    exact .intro h1 fun g o hb => (h2 g o hb).1
  | cons x xs ih =>
    intro pe best Q hs h1 h2
    have hsx := (List.pairwise_cons.mp hs).1
    simp only [scanL, List.mem_cons, <- or_assoc]
    by_cases hov : overlapT x s e <;> simp only [hov, ite_true, ite_false] <;>
      refine ih _ _ (fun b => Q b \/ b = x) (List.pairwise_cons.mp hs).2 (fun b hb hob => ?_)
        (fun g o hbo => ?_) <;> try split at hbo
    all_goals first
      | rcases hb with hb | rfl <;> (try have := h1 b hb hob) <;> (try split) <;>
          first | omega | exact absurd hob hov
      | have h2' := h2 g o hbo
        refine And.intro (fun b hb hob => ?_) (fun b hb => h2'.2 b (List.mem_cons_of_mem _ hb))
        rcases hb with hb | rfl; exact h2'.1 b hb hob; exact Or.inl (h2'.2 _ List.mem_cons_self)
      | rename_i hbt
        simp only [Option.some.injEq, Prod.mk.injEq] at hbo
        simp only [better, Bool.and_eq_true, decide_eq_true_eq] at hbt
        refine And.intro (fun b hb hob => ?_) (fun b hb => by have := hsx b hb; omega)
        rcases hb with hb | rfl; exact Or.inr (by have := h1 b hb hob; omega); exact Or.inl (by omega)

/-- Core non-aliasing: the chosen offset is byte-disjoint from every placed
    block whose live interval overlaps the candidate's `[s, e]`. -/
theorem chosen_disjoint (rz sz s e : Nat) (placed : List Blk) (hs : SortedOff placed) :
    ∀ b ∈ placed, overlapT b s e → bytesDisjoint (chosen rz sz s e placed) sz b.off b.size := by
  have r := scanL_spec sz s e placed rz none (fun _ => False) hs
    (fun b hb _ => absurd hb id) (fun g o h => by cases h)
  intro b hb hob; unfold chosen; split
  . rename_i heq; exact r.2 _ _ heq b (Or.inr hb) hob
  . exact Or.inr (r.1 b (Or.inr hb) hob)

/-- `prev_end` never drops below its start and every best offset is a past `prev_end`. -/
theorem scanL_lower (sz s e lo : Nat) :
    ∀ (l : List Blk) (pe : Nat) (best : Option (Nat × Nat)),
      lo ≤ pe → (∀ g o, best = some (g, o) → lo ≤ o) →
      lo ≤ (scanL sz s e l pe best).1 ∧
      (∀ g o, (scanL sz s e l pe best).2 = some (g, o) → lo ≤ o) := by
  intro l; induction l with
  | nil => exact fun _ _ h1 h2 => And.intro h1 h2
  | cons x xs ih =>
    intro pe best h1 h2; simp only [scanL]; split
    . refine ih _ _ (by split <;> omega) (fun g o hb => ?_)
      split at hb; (simp only [Option.some.injEq, Prod.mk.injEq] at hb; omega); exact h2 g o hb
    . exact ih pe best h1 h2

/-- Leading redzone: no block starts below `RT_ARENA_REDZONE`. -/
theorem chosen_ge_rz (rz sz s e : Nat) (placed : List Blk) : rz ≤ chosen rz sz s e placed := by
  have r := scanL_lower sz s e rz placed rz none (Nat.le_refl _) (fun g o h => by cases h)
  unfold chosen; split; (rename_i heq; exact r.2 _ _ heq); exact r.1

/-- Alignment is preserved by the scan when all offsets and sizes are aligned. -/
theorem scanL_aligned (sz s e : Nat) :
    ∀ (l : List Blk) (pe : Nat) (best : Option (Nat × Nat)),
      (∀ b ∈ l, b.off % 64 = 0 ∧ b.size % 64 = 0) → pe % 64 = 0 →
      (∀ g o, best = some (g, o) → o % 64 = 0) →
      (scanL sz s e l pe best).1 % 64 = 0 ∧
      (∀ g o, (scanL sz s e l pe best).2 = some (g, o) → o % 64 = 0) := by
  intro l; induction l with
  | nil => exact fun _ _ _ h1 h2 => And.intro h1 h2
  | cons x xs ih =>
    intro pe best ha h1 h2
    have hx := ha x List.mem_cons_self
    have ha' := fun b hb => ha b (List.mem_cons_of_mem x hb)
    simp only [scanL]; split
    . refine ih _ _ ha' (by split <;> omega) (fun g o hb => ?_)
      split at hb; (simp only [Option.some.injEq, Prod.mk.injEq] at hb; omega); exact h2 g o hb
    . exact ih pe best ha' h1 h2

theorem chosen_aligned (rz sz s e : Nat) (placed : List Blk)
    (ha : ∀ b ∈ placed, b.off % 64 = 0 ∧ b.size % 64 = 0) (hrz : rz % 64 = 0) :
    chosen rz sz s e placed % 64 = 0 := by
  have r := scanL_aligned sz s e placed rz none ha hrz (fun g o h => by cases h)
  unfold chosen; split; (rename_i heq; exact r.2 _ _ heq); exact r.1

/-! ## 3. The whole build: insertion, non-aliasing, alignment and bounds -/

/-- Insert into `placed[]` after every entry with `offset ≤ chosen`
    (the `while (placed[ins - 1].offset > chosen)` shift). -/
def insertOff (b : Blk) : List Blk → List Blk
  | [] => [b]
  | x :: xs => if x.off > b.off then b :: x :: xs else x :: insertOff b xs

theorem mem_insertOff (b x : Blk) (l : List Blk) : x ∈ insertOff b l ↔ x = b ∨ x ∈ l := by
  induction l with
  | nil => simp [insertOff]
  | cons y ys ih => simp only [insertOff]; split <;> simp [ih, or_left_comm]

theorem insertOff_sorted (b : Blk) (l : List Blk) (hs : SortedOff l) : SortedOff (insertOff b l) := by
  induction l with
  | nil => simp [insertOff, SortedOff]
  | cons y ys ih =>
    have hy := (List.pairwise_cons.mp hs).1
    simp only [insertOff]; split
    . refine List.Pairwise.cons (fun z hz => ?_) hs
      rcases List.mem_cons.mp hz with rfl | hz; omega; have := hy z hz; omega
    . refine List.Pairwise.cons (fun z hz => ?_) (ih (List.pairwise_cons.mp hs).2)
      rcases (mem_insertOff b z ys).mp hz with rfl | hz; omega; exact hy z hz

/-- A plan intermediate to place: `op_idx`, `last_use[op_idx]`, aligned bytes. -/
structure Cand where
  s : Nat
  e : Nat
  sz : Nat

/-- The placement loop with the `block_end > RT_PLAN_ARENA_MAX_BYTES` bailout;
    returns `(placed, total)` or `none` (arena disabled). -/
def build (rz maxB : Nat) : List Cand → List Blk → Nat → Option (List Blk × Nat)
  | [], placed, total => some (placed, total)
  | c :: cs, placed, total =>
    let off := chosen rz c.sz c.s c.e placed
    if off + c.sz > maxB then none
    else build rz maxB cs (insertOff ⟨off, c.sz, c.s, c.e⟩ placed)
      (if off + c.sz > total then off + c.sz else total)

/-- Symmetric live-interval overlap of two placed blocks. -/
def liveOverlap (a b : Blk) : Prop := a.s ≤ b.e ∧ b.s ≤ a.e

/-- Build invariant: sorted, pairwise non-aliasing for distinct ops with
    overlapping lifetimes, every block at or above the redzone and inside
    `total ≤ maxB`. -/
def BuildInv (rz maxB : Nat) (placed : List Blk) (total : Nat) : Prop :=
  SortedOff placed ∧
  (∀ a ∈ placed, ∀ b ∈ placed, a.s ≠ b.s → liveOverlap a b →
    bytesDisjoint a.off a.size b.off b.size) ∧
  (∀ a ∈ placed, rz ≤ a.off ∧ a.off + a.size ≤ total) ∧ total ≤ maxB

theorem bytesDisjoint_symm (o1 z1 o2 z2 : Nat) :
    bytesDisjoint o1 z1 o2 z2 → bytesDisjoint o2 z2 o1 z1 := by
  unfold bytesDisjoint; omega

theorem build_inv (rz maxB : Nat) :
    ∀ (cs : List Cand) (placed : List Blk) (total : Nat) (res : List Blk × Nat),
      BuildInv rz maxB placed total → build rz maxB cs placed total = some res →
      BuildInv rz maxB res.1 res.2 := by
  intro cs; induction cs with
  | nil => intro placed total res h hb; simp [build] at hb; subst hb; exact h
  | cons c cs ih =>
    intro placed total res h hb; simp only [build] at hb; split at hb; cases hb
    have ht := h.2.2.2
    refine ih _ _ res (And.intro (insertOff_sorted _ _ h.1) (And.intro ?_ (And.intro ?_ (by split <;> omega)))) hb
    . intro a ha b hb' hne hov
      have hnew := chosen_disjoint rz c.sz c.s c.e placed h.1
      rcases (mem_insertOff _ _ _).mp ha with rfl | ha <;> rcases (mem_insertOff _ _ _).mp hb' with rfl | hb' <;>
        first | exact absurd rfl hne | exact hnew b hb' (And.intro hov.2 hov.1)
              | exact bytesDisjoint_symm _ _ _ _ (hnew a ha hov) | exact h.2.1 a ha b hb' hne hov
    . intro a ha
      rcases (mem_insertOff _ a placed).mp ha with rfl | ha
      . exact And.intro (chosen_ge_rz rz c.sz c.s c.e placed) (by simp only; split <;> omega)
      . exact And.intro (h.2.2.1 a ha).1 (by have := (h.2.2.1 a ha).2; split <;> omega)

/-- Every successfully built arena satisfies the invariant. -/
theorem build_sound (rz maxB : Nat) (cs : List Cand) (res : List Blk × Nat)
    (hb : build rz maxB cs [] 0 = some res) : BuildInv rz maxB res.1 res.2 := by
  apply build_inv rz maxB cs [] 0 res _ hb
  refine ⟨List.Pairwise.nil, ?_, ?_, Nat.zero_le _⟩ <;> intro a ha <;> cases ha

/-- Non-aliasing: distinct ops whose live intervals overlap get disjoint bytes. -/
theorem build_disjoint (rz maxB : Nat) (cs : List Cand) (res : List Blk × Nat)
    (hb : build rz maxB cs [] 0 = some res) :
    ∀ a ∈ res.1, ∀ b ∈ res.1, a.s ≠ b.s → liveOverlap a b →
      bytesDisjoint a.off a.size b.off b.size :=
  (build_sound rz maxB cs res hb).2.1

/-- Contrapositive: two ops may share bytes only when their lifetimes are disjoint. -/
theorem build_sharing_needs_disjoint_lifetimes (rz maxB : Nat) (cs : List Cand)
    (res : List Blk × Nat) (hb : build rz maxB cs [] 0 = some res)
    (a b : Blk) (ha : a ∈ res.1) (hb' : b ∈ res.1) (hne : a.s ≠ b.s)
    (hshare : ¬ bytesDisjoint a.off a.size b.off b.size) : a.e < b.s ∨ b.e < a.s := by
  have := build_disjoint rz maxB cs res hb a ha b hb' hne
  by_cases h1 : a.s <= b.e <;> by_cases h2 : b.s <= a.e <;>
    first | omega | exact absurd (this (And.intro h1 h2)) hshare

/-- Blocks live at the same op `t` never alias (the arena is safe while op `t` runs). -/
theorem build_live_at_same_op (rz maxB : Nat) (cs : List Cand) (res : List Blk × Nat)
    (hb : build rz maxB cs [] 0 = some res) (a b : Blk) (ha : a ∈ res.1) (hb' : b ∈ res.1)
    (hne : a.s ≠ b.s) (t : Nat) (hta : a.s ≤ t ∧ t ≤ a.e) (htb : b.s ≤ t ∧ t ≤ b.e) :
    bytesDisjoint a.off a.size b.off b.size :=
  build_disjoint rz maxB cs res hb a ha b hb' hne ⟨by omega, by omega⟩

/-- An op's output block never aliases an input it reads: input `j < i` is
    read by op `i`, so `i ≤ last_use[j]` and the lifetimes overlap. -/
theorem output_never_aliases_input (rz maxB : Nat) (cs : List Cand) (res : List Blk × Nat)
    (hb : build rz maxB cs [] 0 = some res) (inp out : Blk) (hi : inp ∈ res.1) (ho : out ∈ res.1)
    (hlt : inp.s < out.s) (hread : out.s ≤ inp.e) (hown : out.s ≤ out.e) :
    bytesDisjoint inp.off inp.size out.off out.size :=
  build_disjoint rz maxB cs res hb inp hi out ho (by omega) ⟨by omega, hread⟩

/-- Bounds: every block lies in `[RT_ARENA_REDZONE, arena_bytes)` and
    `arena_bytes ≤ RT_PLAN_ARENA_MAX_BYTES`, so `arena_buf + arena_off[i]` and
    the whole block stay inside the `posix_memalign` allocation. -/
theorem build_bounds (rz maxB : Nat) (cs : List Cand) (res : List Blk × Nat)
    (hb : build rz maxB cs [] 0 = some res) :
    (∀ a ∈ res.1, rz ≤ a.off ∧ a.off + a.size ≤ res.2) ∧ res.2 ≤ maxB :=
  (build_sound rz maxB cs res hb).2.2

/-- Placed blocks and the candidates' aligned sizes. -/
theorem build_sizes (rz maxB : Nat) :
    ∀ (cs : List Cand) (placed : List Blk) (total : Nat) (res : List Blk × Nat),
      build rz maxB cs placed total = some res →
      ∀ a ∈ res.1, a ∈ placed ∨ ∃ c ∈ cs, a.size = c.sz ∧ a.s = c.s ∧ a.e = c.e := by
  intro cs; induction cs with
  | nil => intro placed total res hb a ha; simp [build] at hb; subst hb; exact Or.inl ha
  | cons c cs ih =>
    intro placed total res hb a ha; simp only [build] at hb; split at hb; cases hb
    rcases ih _ _ res hb a ha with h | h
    . rcases (mem_insertOff _ a placed).mp h with rfl | h
      . exact Or.inr (.intro c (.intro List.mem_cons_self (.intro rfl (.intro rfl rfl))))
      . exact Or.inl h
    . exact h.elim fun c' h => Or.inr (.intro c' (.intro (List.mem_cons_of_mem _ h.1) h.2))

/-- Alignment: with 64-multiple sizes and redzone, every offset is 64-aligned. -/
theorem build_aligned (rz maxB : Nat) (hrz : rz % 64 = 0) :
    ∀ (cs : List Cand) (placed : List Blk) (total : Nat) (res : List Blk × Nat),
      (∀ c ∈ cs, c.sz % 64 = 0) →
      (∀ b ∈ placed, b.off % 64 = 0 ∧ b.size % 64 = 0) →
      build rz maxB cs placed total = some res →
      ∀ a ∈ res.1, a.off % 64 = 0 ∧ a.size % 64 = 0 := by
  intro cs; induction cs with
  | nil => intro placed total res _ hp hb; simp [build] at hb; subst hb; exact hp
  | cons c cs ih =>
    intro placed total res hc hp hb; simp only [build] at hb; split at hb; cases hb
    refine ih _ _ res (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) (fun b hb' => ?_) hb
    rcases (mem_insertOff _ b placed).mp hb' with rfl | h
    . exact And.intro (chosen_aligned rz c.sz c.s c.e placed hp hrz) (hc c List.mem_cons_self)
    . exact hp b h

/-- Redzone separation: if each block holds `raw` data bytes with
    `raw + rz ≤ size` (`blockBytes_fits`), the data of two simultaneously live
    distinct ops is separated by at least `rz` poisoned bytes. -/
theorem build_redzone_separation (rz maxB : Nat) (cs : List Cand) (res : List Blk × Nat)
    (hb : build rz maxB cs [] 0 = some res) (a b : Blk) (ha : a ∈ res.1) (hb' : b ∈ res.1)
    (hne : a.s ≠ b.s) (hov : liveOverlap a b) (rawA rawB : Nat)
    (hfa : rawA + rz ≤ a.size) (hfb : rawB + rz ≤ b.size) :
    a.off + rawA + rz ≤ b.off ∨ b.off + rawB + rz ≤ a.off := by
  have := build_disjoint rz maxB cs res hb a ha b hb' hne hov
  unfold bytesDisjoint at this; omega

/-! ## 4. Failure rollback: handle conservation -/

/-- Point update of a finite map modelled as a function. -/
def upd {α : Type} (f : Nat → α) (a : Nat) (v : α) : Nat → α := fun x => if x = a then v else f x

/-- Plan-run state: the live-handle set, `reg_h[]` (`0` = empty) and `n_written`. -/
structure RS where
  live : Nat → Bool
  reg : Nat → Nat
  written : Nat

/-- Op `i = written` allocates its fresh result `h` and records it in `reg_h[i]`. -/
def allocS (st : RS) (h : Nat) : RS :=
  ⟨upd st.live h true, upd st.reg st.written h, st.written + 1⟩

/-- Op `i` failed after releasing its own result: `reg_h[i] = 0`, `n_written = i + 1`. -/
def noResultS (st : RS) : RS := ⟨st.live, st.reg, st.written + 1⟩

/-- CPU eager expiry of `reg_h[j]`: free it and zero the register. -/
def expireS (st : RS) (j : Nat) : RS :=
  if st.reg j ≠ 0 then ⟨upd st.live (st.reg j) false, upd st.reg j 0, st.written⟩ else st

/-- Every state reachable by `plan_exec` from the caller's live set `before`. -/
inductive Reach (before : Nat → Bool) : RS → Prop where
  | init : Reach before ⟨before, fun _ => 0, 0⟩
  | alloc (st : RS) (h : Nat) : Reach before st → h ≠ 0 → st.live h = false →
      Reach before (allocS st h)
  | noResult (st : RS) : Reach before st → Reach before (noResultS st)
  | expire (st : RS) (j : Nat) : Reach before st → Reach before (expireS st j)

/-- Invariant: live = before ⊎ held registers; registers are fresh and distinct. -/
def RInv (before : Nat → Bool) (st : RS) : Prop :=
  (∀ h, st.live h = true ↔ (before h = true ∨ ∃ j, j < st.written ∧ st.reg j = h ∧ h ≠ 0)) ∧
  (∀ j, st.reg j ≠ 0 → before (st.reg j) = false) ∧
  (∀ j k, st.reg j ≠ 0 → st.reg j = st.reg k → j = k) ∧
  (∀ j, st.written ≤ j → st.reg j = 0)

theorem rinv_init (before : Nat → Bool) : RInv before ⟨before, fun _ => 0, 0⟩ := by
  exact And.intro (fun _ => by simp) (And.intro (fun _ hj => absurd rfl hj)
    (And.intro (fun _ _ hj => absurd rfl hj) (fun _ _ => rfl)))

theorem rinv_alloc (before : Nat → Bool) (st : RS) (h : Nat) (hi : RInv before st)
    (h0 : h ≠ 0) (hf : st.live h = false) : RInv before (allocS st h) := by
  obtain ⟨hl, hb, hu, hw⟩ := hi
  have hn : Not (before h = true \/ exists j, j < st.written /\ st.reg j = h /\ Not (h = 0)) :=
    fun p => by have := (hl h).mpr p; rw [hf] at this; cases this
  have hnr : forall j, Not (st.reg j = h) := fun j hj => if hjw : st.written <= j then
    h0 (hj.symm.trans (hw j hjw)) else hn (Or.inr (.intro j (.intro (by omega) (.intro hj h0))))
  refine And.intro (fun x => ?_) (And.intro (fun j hj => ?_) (And.intro (fun j k hj hjk => ?_) (fun j hj => ?_)))
  . simp only [allocS, upd]
    by_cases hx : x = h
    . subst hx; simp only [ite_true, true_iff]
      exact Or.inr (.intro st.written (.intro (by omega) (.intro (ite_eq_left rfl) h0)))
    . simp only [hx, ite_false]; rw [hl x]
      refine Iff.intro (Or.imp_right fun p => ?_) (Or.imp_right fun p => ?_) <;> cases p <;> rename_i j p <;>
        by_cases hjw : j = st.written
      . subst hjw; exact absurd (p.2.1.symm.trans (hw _ (Nat.le_refl _))) p.2.2
      . exact .intro j (.intro (by omega) (.intro (by rw [ite_eq_right hjw]; exact p.2.1) p.2.2))
      . subst hjw; rw [ite_eq_left rfl] at p; exact absurd p.2.1.symm hx
      . rw [ite_eq_right hjw] at p; exact .intro j (.intro (by omega) p.2)
  . simp only [allocS, upd] at hj |-
    split <;> rename_i hjw; exact Bool.eq_false_iff.mpr fun e => hn (Or.inl e)
    rw [ite_eq_right hjw] at hj; exact hb j hj
  . simp only [allocS, upd] at hj hjk
    by_cases hjw : j = st.written <;> by_cases hkw : k = st.written <;>
      simp only [hjw, hkw, ite_true, ite_false] at hj hjk <;>
      first | exact hu j k hj hjk | exact absurd hjk.symm (hnr k) | exact absurd hjk (hnr j) | omega
  . simp only [allocS] at hj
    simp only [allocS, upd, show Not (j = st.written) by omega, ite_false]; exact hw j (by omega)

theorem rinv_noResult (before : Nat → Bool) (st : RS) (hi : RInv before st) :
    RInv before (noResultS st) := by
  obtain ⟨hl, hb, hu, hw⟩ := hi
  refine And.intro (fun x => ?_) (And.intro hb (And.intro hu fun j hj => hw j (by simp only [noResultS] at hj; omega)))
  simp only [noResultS]; rw [hl x]
  refine Iff.intro (Or.imp_right fun p => ?_) (Or.imp_right fun p => ?_) <;> cases p <;> rename_i j p <;>
    refine .intro j (.intro ?_ p.2)
  . omega
  . have : Not (j = st.written) := fun e => p.2.2 (by subst e; exact p.2.1.symm.trans (hw _ (Nat.le_refl _)))
    omega

theorem rinv_expire (before : Nat → Bool) (st : RS) (j : Nat) (hi : RInv before st) :
    RInv before (expireS st j) := by
  unfold expireS
  split
  . rename_i hj0
    obtain ⟨hl, hb, hu, hw⟩ := hi
    refine And.intro (fun x => ?_) (And.intro (fun k hk => ?_) (And.intro (fun a b ha hab => ?_) (fun k hk => ?_)))
    . simp only [upd]
      by_cases hx : x = st.reg j
      . subst hx; simp only [ite_true, Bool.false_eq_true, false_iff]
        refine fun p => p.elim (fun h => by rw [hb j hj0] at h; cases h) fun p => ?_
        cases p; rename_i k p; by_cases hkj : k = j
        . subst hkj; rw [ite_eq_left rfl] at p; exact p.2.2 p.2.1.symm
        . rw [ite_eq_right hkj] at p; exact hkj (hu j k hj0 p.2.1.symm).symm
      . simp only [hx, ite_false]; rw [hl x]
        refine Iff.intro (Or.imp_right fun p => ?_) (Or.imp_right fun p => ?_) <;> cases p <;> rename_i k p <;>
          refine .intro k (.intro p.1 (.intro ?_ p.2.2)) <;> by_cases hkj : k = j
        . subst hkj; exact absurd p.2.1.symm hx
        . rw [ite_eq_right hkj]; exact p.2.1
        . subst hkj; rw [ite_eq_left rfl] at p; exact absurd p.2.1.symm p.2.2
        . rw [ite_eq_right hkj] at p; exact p.2.1
    . simp only [upd] at hk |-
      split at hk <;> rename_i hkj; exact absurd rfl hk; rw [ite_eq_right hkj]; exact hb k hk
    . simp only [upd] at ha hab
      by_cases haj : a = j <;> by_cases hbj : b = j <;> simp only [haj, hbj, ite_true, ite_false] at ha hab <;>
        first | exact hu a b ha hab | exact absurd hab ha | exact absurd rfl ha | omega
    . simp only [upd]; split; rfl; exact hw k hk
  . exact hi

/-- Every reachable `plan_exec` state satisfies the invariant. -/
theorem reach_inv (before : Nat → Bool) (st : RS) (h : Reach before st) : RInv before st := by
  induction h with
  | init => exact rinv_init before
  | alloc st h _ h0 hf ih => exact rinv_alloc before st h ih h0 hf
  | noResult st _ ih => exact rinv_noResult before st ih
  | expire st j _ ih => exact rinv_expire before st j ih

/-- The `plan_failed` loop: `for (j = 0; j < n_written; ++j) if (reg_h[j]) free(reg_h[j]);`. -/
def cleanup (live : Nat → Bool) (reg : Nat → Nat) : Nat → (Nat → Bool)
  | 0 => live
  | n + 1 => let l := cleanup live reg n; if reg n ≠ 0 then upd l (reg n) false else l

theorem cleanup_spec (live : Nat → Bool) (reg : Nat → Nat) (n h : Nat) :
    cleanup live reg n h = true ↔ (live h = true ∧ ¬ ∃ j, j < n ∧ reg j = h ∧ h ≠ 0) := by
  induction n with
  | zero => simp [cleanup]
  | succ n ih =>
    simp only [cleanup, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, not_or]
    rw [<- and_assoc, <- ih]
    split <;> rename_i hn
    . simp only [upd]; split <;> rename_i hx
      . subst hx; simp only [Bool.false_eq_true, false_iff]; exact fun p => p.2 (.intro trivial hn)
      . exact (and_iff_left fun p => hx p.1.symm).symm
    . exact (and_iff_left fun p => hn (by rw [p.1]; exact p.2)).symm

/-- Rollback conservation: after any failure, the live-handle set is exactly
    the caller's: `live_handles_after_error = live_handles_before`. -/
theorem rollback_restores_live (before : Nat → Bool) (st : RS) (h : Reach before st) :
    cleanup st.live st.reg st.written = before := by
  have hi := reach_inv before st h
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [cleanup_spec, hi.1 x]
  refine Iff.intro (fun p => p.1.resolve_right p.2) fun h1 => .intro (Or.inl h1) fun p => ?_
  cases p; rename_i j p; have := hi.2.1 j (by rw [p.2.1]; exact p.2.2); rw [p.2.1, h1] at this; cases this

/-- Count form over any handle universe `[0, N)`. -/
def liveCount (live : Nat → Bool) (N : Nat) : Nat := ((List.range N).filter live).length

theorem rollback_count (before : Nat → Bool) (st : RS) (h : Reach before st) (N : Nat) :
    liveCount (cleanup st.live st.reg st.written) N = liveCount before N := by
  rw [rollback_restores_live before st h]

/-- Caller handles are never freed by the rollback. -/
theorem rollback_never_frees_caller (before : Nat → Bool) (st : RS) (h : Reach before st)
    (j : Nat) (hj : st.reg j ≠ 0) : before (st.reg j) = false :=
  (reach_inv before st h).2.1 j hj

/-- No double free: when the rollback reaches `reg_h[j]`, that handle is still live. -/
theorem rollback_no_double_free (before : Nat → Bool) (st : RS) (h : Reach before st)
    (j : Nat) (hj : j < st.written) (h0 : st.reg j ≠ 0) :
    cleanup st.live st.reg j (st.reg j) = true := by
  have hi := reach_inv before st h
  rw [cleanup_spec]
  refine And.intro ((hi.1 _).mpr (Or.inr (.intro j (.intro hj (.intro rfl h0))))) fun p => ?_
  cases p; rename_i k p; have := hi.2.2.1 j k h0 p.2.1.symm; omega

/-- Every handle a reachable state holds in a register is live, so the
    rollback frees only live slots. -/
theorem held_handles_live (before : Nat → Bool) (st : RS) (h : Reach before st)
    (j : Nat) (hj : j < st.written) (h0 : st.reg j ≠ 0) : st.live (st.reg j) = true :=
  ((reach_inv before st h).1 _).mpr (Or.inr ⟨j, hj, rfl, h0⟩)

end AlienML.Arena
