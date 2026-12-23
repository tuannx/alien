/- AlienServe-Scale Formal Safety Proofs, Part 1:
   Tensor-Parallel Sharding Partitions, Exact Row-Parallel Matmul Sum,
   Arbitrary-TP 16-Aligned Vocab Slice Partition & Argmax Equivalence,
   and Contiguous Collective Staging Slab Disjointness + 64-Bit Overflow Freedom.

   Pure Lean 4 `Init` only (no Mathlib). Zero `sorry`, zero custom `axiom`.
   Models the sharding, vocab-partition, and staging-slab invariants of
   `docs/ALIEN-SERVE-SCALE-DESIGN.md`.
-/

namespace AlienServeScale.ShardArena

/-! ## 1. Valid TP Sizes and Exact Column/Row Partition Bijection -/

/-- Supported tensor-parallel world sizes. -/
def ValidTp (tp : Nat) : Prop := tp = 1 ∨ tp = 2 ∨ tp = 4 ∨ tp = 8

theorem validTp_pos {tp : Nat} (h : ValidTp tp) : 0 < tp := by
  rcases h with rfl | rfl | rfl | rfl <;> omega

/-- Start offset of rank `r`'s uniform shard when `tp` divides `total`. -/
def shardOff (total tp r : Nat) : Nat := r * (total / tp)

/-- Length of rank `r`'s uniform shard. -/
def shardLen (total tp : Nat) : Nat := total / tp

/-- Global index reconstructed from `(rank, localIdx)`. -/
def toGlobal (total tp r localIdx : Nat) : Nat := shardOff total tp r + localIdx

/-- Owner rank of global index `idx`. -/
def ownerRank (total tp idx : Nat) : Nat := idx / shardLen total tp

/-- Local index within owner rank. -/
def ownerLocal (total tp idx : Nat) : Nat := idx % shardLen total tp

/-- Every valid `(r, localIdx)` maps strictly inside `[0, total)`. -/
theorem toGlobal_lt {total tp r localIdx : Nat}
    (_htp : 0 < tp) (hdiv : total % tp = 0)
    (hr : r < tp) (hl : localIdx < shardLen total tp) :
    toGlobal total tp r localIdx < total := by
  unfold toGlobal shardOff shardLen at *
  have hmul : tp * (total / tp) = total := by
    have := Nat.div_add_mod total tp
    omega
  have h1 : (r + 1) * (total / tp) ≤ tp * (total / tp) :=
    Nat.mul_le_mul_right (total / tp) hr
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Distinct `(r, localIdx)` pairs never collide: sharded partitions are pairwise disjoint. -/
theorem toGlobal_injective {total tp r1 l1 r2 l2 : Nat}
    (hl1 : l1 < shardLen total tp) (hl2 : l2 < shardLen total tp)
    (heq : toGlobal total tp r1 l1 = toGlobal total tp r2 l2) :
    r1 = r2 ∧ l1 = l2 := by
  unfold toGlobal shardOff shardLen at *
  have hr : r1 = r2 := by
    rcases Nat.lt_trichotomy r1 r2 with hlt | heqr | hgt
    · have h1 : (r1 + 1) * (total / tp) ≤ r2 * (total / tp) :=
        Nat.mul_le_mul_right (total / tp) hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · exact heqr
    · have h1 : (r2 + 1) * (total / tp) ≤ r1 * (total / tp) :=
        Nat.mul_le_mul_right (total / tp) hgt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  subst hr
  exact ⟨rfl, by omega⟩

/-- Surjectivity: every global index `idx < total` belongs to a unique valid `(r, localIdx)`. -/
theorem owner_roundtrip {total tp idx : Nat}
    (_htp : 0 < tp) (hdiv : total % tp = 0) (htot : 0 < total) (hidx : idx < total) :
    ownerRank total tp idx < tp ∧
    ownerLocal total tp idx < shardLen total tp ∧
    toGlobal total tp (ownerRank total tp idx) (ownerLocal total tp idx) = idx := by
  unfold ownerRank ownerLocal toGlobal shardOff shardLen
  have hmul : tp * (total / tp) = total := by
    have := Nat.div_add_mod total tp
    omega
  have hd : 0 < total / tp := by
    cases h : total / tp with
    | zero => rw [h, Nat.mul_zero] at hmul; omega
    | succ k => omega
  refine ⟨?_, Nat.mod_lt idx hd, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hd).2 (by rw [hmul]; exact hidx)
  · have h := Nat.div_add_mod idx (total / tp)
    rw [Nat.mul_comm] at h
    exact h

/-- Combined bijection theorem cited in `docs/ALIEN-SERVE-SCALE-DESIGN.md` Section 7. -/
theorem tp_col_partition_bijection {total tp : Nat}
    (htp : ValidTp tp) (hdiv : total % tp = 0) (htot : 0 < total) :
    (∀ r l, r < tp → l < shardLen total tp → toGlobal total tp r l < total) ∧
    (∀ r1 l1 r2 l2, l1 < shardLen total tp → l2 < shardLen total tp →
      toGlobal total tp r1 l1 = toGlobal total tp r2 l2 → r1 = r2 ∧ l1 = l2) ∧
    (∀ idx, idx < total →
      ownerRank total tp idx < tp ∧
      ownerLocal total tp idx < shardLen total tp ∧
      toGlobal total tp (ownerRank total tp idx) (ownerLocal total tp idx) = idx) := by
  have hp := validTp_pos htp
  exact ⟨fun _ _ hr hl => toGlobal_lt hp hdiv hr hl,
         fun _ _ _ _ hl1 hl2 heq => toGlobal_injective hl1 hl2 heq,
         fun _ hidx => owner_roundtrip hp hdiv htot hidx⟩

/-! ## 2. Exact Row-Parallel Dot-Product Decomposition (Over Exact Integers) -/

/-- Sum of `f` over `[start, start + len)`. -/
def sumRange (f : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f start n + f (start + n)

theorem sumRange_add (f : Nat → Int) (start a b : Nat) :
    sumRange f start (a + b) = sumRange f start a + sumRange f (start + a) b := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have hstep : a + (k + 1) = (a + k) + 1 := by omega
    have hidx : start + (a + k) = (start + a) + k := by omega
    rw [hstep, sumRange, sumRange, ih, hidx]
    omega

/-- Exact decomposition of a dot product of length `tp * d` across `tp` ranks of width `d`. -/
def sumShards (f : Nat → Int) (d : Nat) : Nat → Int
  | 0 => 0
  | r + 1 => sumShards f d r + sumRange f (r * d) d

theorem sumShards_eq_sumRange (f : Nat → Int) (d tp : Nat) :
    sumShards f d tp = sumRange f 0 (tp * d) := by
  induction tp with
  | zero => simp [sumShards, sumRange]
  | succ r ih =>
    have hmul : (r + 1) * d = r * d + d := by rw [Nat.add_mul, Nat.one_mul]
    rw [sumShards, ih, hmul, sumRange_add]
    simp

/-- Exact row-parallel matmul reduction theorem (over exact arithmetic; finite BF16 rounding
    is qualified separately in Gate A). -/
theorem tp_row_matmul_sum_exact (f : Nat → Int) {K tp : Nat}
    (htp : ValidTp tp) (hdiv : K % tp = 0) :
    sumShards f (K / tp) tp = sumRange f 0 K := by
  have _hp := validTp_pos htp
  rw [sumShards_eq_sumRange]
  have hmul : tp * (K / tp) = K := by
    have := Nat.div_add_mod K tp
    omega
  rw [hmul]

/-! ## 3. 16-Aligned Non-Uniform Vocab Sharding and Arbitrary-TP Argmax Equivalence -/

/-- Base shard size aligned up to 16 rows: `((V / tp + 15) / 16) * 16`. -/
def vocabBase (V tp : Nat) : Nat := (((V / tp) + 15) / 16) * 16

/-- Start offset of rank `r`'s vocab slice. -/
def vocabOff (V tp r : Nat) : Nat := r * vocabBase V tp

/-- Length of rank `r`'s vocab slice (last rank takes remainder `V - vocabOff V tp (tp - 1)`). -/
def vocabLen (V tp r : Nat) : Nat :=
  if r + 1 < tp then vocabBase V tp else V - vocabOff V tp r

/-- Admissible vocab sharding contract checked fail-closed at engine creation:
    `tp > 0`, `vocabBase V tp > 0`, and last rank's start offset `< V` (so every rank has `vocabLen > 0`). -/
def VocabShardValid (V tp : Nat) : Prop :=
  0 < tp ∧ 0 < vocabBase V tp ∧ vocabOff V tp (tp - 1) < V ∧
  (tp - 1) * vocabBase V tp + (V - vocabOff V tp (tp - 1)) = V

/-- Every accepted vocab geometry partitions `[0, V)` pairwise disjointly with every slice positive. -/
theorem tp_vocab_slice_partition {V tp : Nat} (hv : VocabShardValid V tp) :
    (∀ r, r < tp → 0 < vocabLen V tp r ∧ vocabOff V tp r + vocabLen V tp r ≤ V) ∧
    (∀ r1 l1 r2 l2, r1 < tp → r2 < tp → l1 < vocabLen V tp r1 → l2 < vocabLen V tp r2 →
      vocabOff V tp r1 + l1 = vocabOff V tp r2 + l2 → r1 = r2 ∧ l1 = l2) ∧
    (∀ idx, idx < V → ∃ r l, r < tp ∧ l < vocabLen V tp r ∧ vocabOff V tp r + l = idx) := by
  rcases hv with ⟨htp, hbase, hlast, _⟩
  have hbound : ∀ r, r + 1 < tp → (r + 1) * vocabBase V tp ≤ (tp - 1) * vocabBase V tp := by
    intro r hr
    exact Nat.mul_le_mul_right (vocabBase V tp) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    unfold vocabLen vocabOff
    split
    · next hlt =>
      have h1 := hbound r hlt
      have h2 : (r + 1) * vocabBase V tp = r * vocabBase V tp + vocabBase V tp := by
        rw [Nat.add_mul, Nat.one_mul]
      unfold vocabOff at hlast
      omega
    · next hge =>
      have heq : r = tp - 1 := by omega
      subst heq
      unfold vocabOff at hlast
      omega
  · intro r1 l1 r2 l2 hr1 hr2 hl1 hl2 heq
    have hstep : ∀ r l, r < tp → l < vocabLen V tp r → r + 1 < tp → l < vocabBase V tp := by
      intro r l _ hl hlt
      unfold vocabLen at hl
      simp [hlt] at hl
      exact hl
    have hr : r1 = r2 := by
      rcases Nat.lt_trichotomy r1 r2 with hlt | heqr | hgt
      · have hl1' : l1 < vocabBase V tp := hstep r1 l1 hr1 hl1 (by omega)
        have h1 : (r1 + 1) * vocabBase V tp ≤ r2 * vocabBase V tp := Nat.mul_le_mul_right (vocabBase V tp) hlt
        rw [Nat.add_mul, Nat.one_mul] at h1
        unfold vocabOff at heq
        omega
      · exact heqr
      · have hl2' : l2 < vocabBase V tp := hstep r2 l2 hr2 hl2 (by omega)
        have h1 : (r2 + 1) * vocabBase V tp ≤ r1 * vocabBase V tp := Nat.mul_le_mul_right (vocabBase V tp) hgt
        rw [Nat.add_mul, Nat.one_mul] at h1
        unfold vocabOff at heq
        omega
    subst hr
    exact ⟨rfl, by omega⟩
  · intro idx hidx
    by_cases hlt : idx < (tp - 1) * vocabBase V tp
    · refine ⟨idx / vocabBase V tp, idx % vocabBase V tp, ?_, ?_, ?_⟩
      · have : idx / vocabBase V tp < tp - 1 :=
          (Nat.div_lt_iff_lt_mul hbase).2 hlt
        omega
      · have hrlt : idx / vocabBase V tp + 1 < tp := by
          have : idx / vocabBase V tp < tp - 1 :=
            (Nat.div_lt_iff_lt_mul hbase).2 hlt
          omega
        unfold vocabLen
        simp [hrlt]
        exact Nat.mod_lt idx hbase
      · unfold vocabOff
        have h := Nat.div_add_mod idx (vocabBase V tp)
        rw [Nat.mul_comm] at h
        exact h
    · refine ⟨tp - 1, idx - (tp - 1) * vocabBase V tp, by omega, ?_, ?_⟩
      · unfold vocabLen vocabOff
        have hnot : ¬ (tp - 1 + 1 < tp) := by omega
        simp [hnot]
        omega
      · unfold vocabOff
        omega

/-- Finite ordered logit candidate `(ordKey, globalTokenId)` modeling finite BF16 order keys
    (NaN values are rejected fail-closed before comparison). Higher `val` wins; ties go to smaller `tokId`. -/
structure Cand where
  val   : Int
  tokId : Nat
deriving DecidableEq, Repr

/-- Total order: `a` beats or ties `b` iff `a.val > b.val` or `(a.val = b.val ∧ a.tokId ≤ b.tokId)`. -/
def candGe (a b : Cand) : Bool :=
  decide (a.val > b.val ∨ (a.val = b.val ∧ a.tokId ≤ b.tokId))

def pickBest (a b : Cand) : Cand :=
  if candGe a b then a else b

theorem pickBest_comm (a b : Cand) : pickBest a b = pickBest b a := by
  cases a with | mk av ai =>
  cases b with | mk bv bi =>
  unfold pickBest candGe
  by_cases h1 : av > bv
  · have h2 : ¬ (bv > av ∨ (bv = av ∧ bi ≤ ai)) := by omega
    simp [h1, h2]
  · by_cases h2 : bv > av
    · have h3 : ¬ (av > bv ∨ (av = bv ∧ ai ≤ bi)) := by omega
      simp [h2, h3]
    · have heq : av = bv := by omega
      subst heq
      by_cases hi : ai ≤ bi
      · by_cases hj : bi ≤ ai
        · have hid : ai = bi := by omega
          subst hid; rfl
        · simp [hi, hj]
      · have hj : bi ≤ ai := by omega
        simp [hi, hj]

theorem pickBest_assoc (a b c : Cand) :
    pickBest (pickBest a b) c = pickBest a (pickBest b c) := by
  grind [candGe, pickBest]

/-- Fold `pickBest` over a non-empty list of candidates. -/
def bestOfList (init : Cand) : List Cand → Cand
  | [] => init
  | x :: xs => bestOfList (pickBest init x) xs

theorem bestOfList_pickBest (acc x : Cand) (xs : List Cand) :
    bestOfList (pickBest acc x) xs = pickBest acc (bestOfList x xs) := by
  induction xs generalizing acc x with
  | nil => rfl
  | cons y ys ih =>
    simp only [bestOfList]
    rw [pickBest_assoc, ih]

theorem bestOfList_append (a b : Cand) (xs ys : List Cand) :
    bestOfList a (xs ++ (b :: ys)) = pickBest (bestOfList a xs) (bestOfList b ys) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append, bestOfList]
    exact bestOfList_pickBest a b ys
  | cons x xs ih =>
    simp only [List.cons_append, bestOfList]
    exact ih (pickBest a x)

/-- Flatten a list of non-empty shards `(head, tail)` into one global list. -/
def flattenShards : List (Cand × List Cand) → List Cand
  | [] => []
  | (h, t) :: rest => (h :: t) ++ flattenShards rest

/-- Reduce each non-empty shard independently, then combine their per-rank winners via `pickBest`. -/
def reduceShards (acc : Cand) : List (Cand × List Cand) → Cand
  | [] => acc
  | (h, t) :: rest => reduceShards (pickBest acc (bestOfList h t)) rest

/-- Arbitrary-TP vocab-sharded argmax equivalence (works for ALL `tp >= 1`, including `tp in {1, 2, 4, 8}`,
    over finite non-NaN ordered candidates): reducing every rank's non-empty vocab shard locally
    and folding the rank winners produces the exact same `(val, id)` as unsharded global argmax. -/
theorem tp_vocab_argmax_equiv (firstHead : Cand) (firstTail : List Cand)
    (otherShards : List (Cand × List Cand)) :
    bestOfList firstHead (firstTail ++ flattenShards otherShards) =
    reduceShards (bestOfList firstHead firstTail) otherShards := by
  induction otherShards generalizing firstHead firstTail with
  | nil =>
    simp [flattenShards, reduceShards]
  | cons s rest ih =>
    rcases s with ⟨sh, st⟩
    simp only [flattenShards, reduceShards]
    have h1 : firstTail ++ ((sh :: st) ++ flattenShards rest) =
              (firstTail ++ (sh :: st)) ++ flattenShards rest := by
      rw [List.append_assoc]
    rw [h1]
    have h2 : bestOfList firstHead ((firstTail ++ (sh :: st)) ++ flattenShards rest) =
              reduceShards (bestOfList firstHead (firstTail ++ (sh :: st))) rest :=
      ih firstHead (firstTail ++ (sh :: st))
    rw [h2, bestOfList_append]

/-! ## 4. Contiguous Per-Rank Collective Staging Slab Disjointness & UInt64 Overflow Freedom -/

def ALIGN : Nat := 256
def U64_LIMIT : Nat := 18446744073709551616  -- 2^64

def alignUp256 (x : Nat) : Nat := ((x + ALIGN - 1) / ALIGN) * ALIGN

theorem alignUp256_ge (x : Nat) : x ≤ alignUp256 x := by
  unfold alignUp256 ALIGN
  omega

theorem alignUp256_aligned (x : Nat) : alignUp256 x % ALIGN = 0 := by
  simp [ALIGN, alignUp256]

theorem alignUp256_u64_safe (x : Nat) (hx : x + ALIGN - 1 < U64_LIMIT) :
    alignUp256 x < U64_LIMIT := by
  unfold alignUp256 ALIGN U64_LIMIT at *
  omega

/-- A placed sub-region `[base, base + size)` inside the contiguous per-rank collective staging slab
    (which packs `p2p_stage[2][tp]`, remote-only `dma_recv_o[tp - 1]`, remote-only `dma_recv_d[tp - 1]`,
    `d_proj_o`, `d_proj_d`, and `flags[2][tp]` via `alignUp256`; each rank reads its own partial
    directly from `d_proj_o` / `d_proj_d`). -/
structure Region where
  base : Nat
  size : Nat
deriving DecidableEq, Repr

def Region.endOff (r : Region) : Nat := r.base + r.size

def Disjoint (a b : Region) : Prop := a.endOff ≤ b.base ∨ b.endOff ≤ a.base

/-- Bump planner placing each buffer at a 256-byte aligned offset inside one contiguous slab. -/
def packSlab (cursor : Nat) : List Nat → List Region × Nat
  | [] => ([], cursor)
  | sz :: rest =>
    let base := alignUp256 cursor
    let nextCur := base + sz
    let (tail, finalCur) := packSlab nextCur rest
    ({ base := base, size := sz } :: tail, finalCur)

theorem packSlab_bounds (cursor : Nat) (sizes : List Nat) :
    cursor ≤ (packSlab cursor sizes).2 ∧
    (∀ r ∈ (packSlab cursor sizes).1,
      cursor ≤ r.base ∧ r.endOff ≤ (packSlab cursor sizes).2 ∧ r.base % ALIGN = 0) := by
  induction sizes generalizing cursor with
  | nil => simp [packSlab]
  | cons sz rest ih =>
    simp only [packSlab]
    have hge : cursor ≤ alignUp256 cursor := alignUp256_ge cursor
    have hal : alignUp256 cursor % ALIGN = 0 := alignUp256_aligned cursor
    have hrec := ih (alignUp256 cursor + sz)
    rcases hrec with ⟨hcur_le, hmem⟩
    refine ⟨by omega, ?_⟩
    intro r hr
    rcases List.mem_cons.1 hr with rfl | htail
    · refine ⟨hge, ?_, hal⟩
      unfold Region.endOff
      omega
    · have ⟨hb, he, ha⟩ := hmem r htail
      exact ⟨by omega, he, ha⟩

def PairwiseDisjoint : List Region → Prop
  | [] => True
  | r :: rs => (∀ q ∈ rs, Disjoint r q) ∧ PairwiseDisjoint rs

theorem packSlab_disjoint (cursor : Nat) (sizes : List Nat) :
    PairwiseDisjoint (packSlab cursor sizes).1 := by
  induction sizes generalizing cursor with
  | nil => trivial
  | cons sz rest ih =>
    simp only [packSlab]
    have hrec := packSlab_bounds (alignUp256 cursor + sz) rest
    constructor
    · intro q hq
      have ⟨hb, _, _⟩ := hrec.2 q hq
      left
      unfold Region.endOff
      exact hb
    · exact ih (alignUp256 cursor + sz)

/-- Combined contiguous collective staging slab theorem cited in Section 7:
    if total slab size fits within `cap` and `cap + 255 < 2^64`, then every sub-buffer is
    pairwise disjoint, 256-byte aligned, within `[0, cap]`, and strictly overflow-free in `uint64_t`. -/
theorem tp_staging_arena_disjoint_u64 (sizes : List Nat) (cap : Nat)
    (hfit : (packSlab 0 sizes).2 ≤ cap)
    (hu64 : cap + ALIGN - 1 < U64_LIMIT) :
    PairwiseDisjoint (packSlab 0 sizes).1 ∧
    (∀ r ∈ (packSlab 0 sizes).1,
      r.base ≤ r.endOff ∧ r.endOff ≤ cap ∧ r.endOff < U64_LIMIT ∧
      r.base % ALIGN = 0 ∧ r.base + ALIGN - 1 < U64_LIMIT) := by
  have hb := packSlab_bounds 0 sizes
  refine ⟨packSlab_disjoint 0 sizes, ?_⟩
  intro r hr
  have ⟨_, he, ha⟩ := hb.2 r hr
  have hle : r.base ≤ r.endOff := Nat.le_add_right r.base r.size
  have hend_cap : r.endOff ≤ cap := Nat.le_trans he hfit
  unfold ALIGN U64_LIMIT at *
  refine ⟨hle, hend_cap, by omega, ha, by omega⟩

end AlienServeScale.ShardArena
