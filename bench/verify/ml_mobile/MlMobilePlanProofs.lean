-- @alien-proof: pinned-model
-- @alien-pins: bench/verify/ml_mobile/MlMobilePlanProofs.pins
/-
  bench/verify/ml_mobile/MlMobilePlanProofs.lean -- Wave 1 Init-only Lean 4 proofs for
  PLAN/MEMPLAN validation, buffer non-aliasing, latest-writer initialization coverage,
  view and tensor layout bounds, attention tiling, role write completeness and STEP
  prefill/append row equivalence (docs/ALIEN-ML-MOBILE-DESIGN.md, Section 6.3 and Appendix B:
  B21, B22, B23, B24, B25, B26, B30, B32, B33).
-/

namespace MlMobilePlanProofs

-- =============================================================================
-- B21 [M] W1: Byte-range disjointness predicate
-- =============================================================================

/-- Byte-range half-open membership: byte `p` lies in `[off, off + sz)`. -/
def inRange (off sz p : Nat) : Prop :=
  off <= p /\ p < off + sz

/-- Validator disjointness check for two byte ranges `[o1, o1 + s1)` and `[o2, o2 + s2)`. -/
def rangesDisjoint (o1 s1 o2 s2 : Nat) : Prop :=
  s1 = 0 \/ s2 = 0 \/ o1 + s1 <= o2 \/ o2 + s2 <= o1

private theorem mla {a n b m : Nat} (ha : a < n) (hb : b < m) : a * m + b < n * m := by
  have := Nat.mul_le_mul_right m ha; rw [Nat.succ_mul] at this; omega

/-- B21 [M] W1: `rangesDisjoint` is symmetric and holds iff the two half-open byte ranges
    share no byte. -/
theorem range_disjoint_correct (o1 s1 o2 s2 : Nat) :
    (rangesDisjoint o1 s1 o2 s2 <-> rangesDisjoint o2 s2 o1 s1) /\
    (rangesDisjoint o1 s1 o2 s2 <-> forall p, Not (inRange o1 s1 p /\ inRange o2 s2 p)) := by
  unfold rangesDisjoint inRange
  exact .intro (by omega) (.intro (fun h p hp => by omega) fun h => by have := h (max o1 o2); omega)

-- =============================================================================
-- B22 [M] W1: Derived live interval of a buffer (non-persistent and persistent)
-- =============================================================================

/-- Minimum op index in a non-empty list of op references. -/
def minRef : List Nat -> Nat
  | [] => 0
  | [x] => x
  | x :: xs => min x (minRef xs)

/-- Maximum op index in a non-empty list of op references. -/
def maxRef : List Nat -> Nat
  | [] => 0
  | [x] => x
  | x :: xs => max x (maxRef xs)

/-- Derived live interval for a buffer: persistent-role buffers are live across the whole
    program `[0, numOps - 1]`; non-persistent buffers span `[minRef refs, maxRef refs]`. -/
def derivedInterval (persistent : Bool) (numOps : Nat) (refs : List Nat) : Nat × Nat :=
  if persistent then (0, numOps - 1) else (minRef refs, maxRef refs)

/-- Containment in a closed op-index interval `[lo, hi]`. -/
def inInterval (lo hi op : Nat) : Prop :=
  lo <= op /\ op <= hi

private theorem ref_bounds (a : Nat) (tl : List Nat) :
    List.Mem (minRef (a :: tl)) (a :: tl) /\ List.Mem (maxRef (a :: tl)) (a :: tl) /\
      forall x, List.Mem x (a :: tl) -> minRef (a :: tl) <= x /\ x <= maxRef (a :: tl) := by
  induction tl generalizing a with
  | nil => exact .intro (.head _) (.intro (.head _) fun x h => by
      cases h with | head => exact .intro (Nat.le_refl _) (Nat.le_refl _) | tail _ h => cases h)
  | cons b tl ih =>
    have h := ih b
    simp only [minRef, maxRef]
    refine .intro (by rw [Nat.min_def]; split <;> first | exact .head _ | exact .tail _ h.1)
      (.intro (by rw [Nat.max_def]; split <;> first | exact .head _ | exact .tail _ h.2.1) fun x hx => ?_)
    cases hx with
    | head => omega
    | tail _ hx => have := h.2.2 x hx; omega

/-- B22 [M] W1: For a non-persistent buffer with non-empty references, `derivedInterval false`
    contains `op` iff `op` lies between some pair of references `(r1, r2)` (and covers every
    reference); for a persistent-role buffer (`persistent = true`, `numOps >= 1`),
    `derivedInterval true` contains `op` iff `op < numOps`. -/
theorem derived_interval_correct (persistent : Bool) (numOps : Nat) (refs : List Nat)
    (hNum : 1 <= numOps) (op : Nat) :
    let (lo, hi) := derivedInterval persistent numOps refs
    (persistent = false -> refs ≠ [] ->
      (inInterval lo hi op <-> exists r1 r2, r1 ∈ refs /\ r2 ∈ refs /\ r1 <= op /\ op <= r2)) /\
    (persistent = true ->
      (inInterval lo hi op <-> op < numOps)) := by
  cases persistent with
  | false =>
    simp only [derivedInterval]
    refine .intro (fun _ hne => ?_) fun h => nomatch h
    cases refs with
    | nil => exact absurd rfl hne
    | cons a tl =>
      have h := ref_bounds a tl
      exact .intro (fun hi => .intro _ (.intro _ (.intro h.1 (.intro h.2.1 hi)))) fun hx => hx.elim fun r1 hx =>
        hx.elim fun r2 hx => .intro (Nat.le_trans (h.2.2 r1 hx.1).1 hx.2.2.1)
          (Nat.le_trans hx.2.2.2 (h.2.2 r2 hx.2.1).2)
  | true =>
    simp only [derivedInterval, ite_true, inInterval]
    exact .intro (fun h => nomatch h) fun _ => by omega

-- =============================================================================
-- B23 [M] W1: All-pairs live-interval / byte-range non-overlap soundness
-- =============================================================================

/-- Buffer descriptor with slab byte span `[off, off + sz)` and live op interval `[lo, hi]`. -/
structure LiveBuf where
  off : Nat
  sz : Nat
  lo : Nat
  hi : Nat

/-- Two closed op intervals overlap at some op. -/
def intervalsOverlap (a b : LiveBuf) : Prop :=
  a.lo <= b.hi /\ b.lo <= a.hi

/-- Validator all-pairs check over a buffer table `bs`: every distinct pair `(i, j)` with
    overlapping live intervals has disjoint slab byte ranges. -/
def allPairsOk (n : Nat) (bs : Nat -> LiveBuf) : Prop :=
  forall i j, i < n -> j < n -> i ≠ j ->
    intervalsOverlap (bs i) (bs j) ->
    rangesDisjoint (bs i).off (bs i).sz (bs j).off (bs j).sz

/-- B23 [M] W1: If the all-pairs check accepts, any two distinct buffers live at a common
    op `op` have disjoint byte ranges (sharing no byte in the slab). -/
theorem check_pairs_sound (n : Nat) (bs : Nat -> LiveBuf) (hOk : allPairsOk n bs)
    (i j op : Nat) (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (hLiveI : inInterval (bs i).lo (bs i).hi op)
    (hLiveJ : inInterval (bs j).lo (bs j).hi op) :
    rangesDisjoint (bs i).off (bs i).sz (bs j).off (bs j).sz /\
    forall p, Not (inRange (bs i).off (bs i).sz p /\ inRange (bs j).off (bs j).sz p) := by
  have hDisj := hOk i j hi hj hne (by unfold intervalsOverlap; unfold inInterval at hLiveI hLiveJ; omega)
  exact .intro hDisj ((range_disjoint_correct _ _ _ _).2.mp hDisj)

-- =============================================================================
-- B24 [M] W1: Endpoint monotonicity for affine row counts
-- =============================================================================

/-- An affine row-count function `f(n) = a * n + b` over `Int` (covers constant `a = 0`,
    token-count `a = 1, b = 0`, and general `a * n + b`). -/
def affineFn (a b : Int) (n : Nat) : Int :=
  a * (n : Int) + b

/-- B24 [M] W1: If one affine function is `>=` another at `n = 1` and at `n = P`, it is `>=`
    for every `n` with `1 <= n <= P`. -/
theorem affine_rows_endpoints (a1 b1 a2 b2 : Int) (P n : Nat)
    (h1 : 1 <= n) (h2 : n <= P)
    (hAt1 : affineFn a2 b2 1 <= affineFn a1 b1 1)
    (hAtP : affineFn a2 b2 P <= affineFn a1 b1 P) :
    affineFn a2 b2 n <= affineFn a1 b1 n := by
  unfold affineFn at *
  rcases Int.le_total 0 (a1 - a2) with hd | hd
  . have := Int.mul_le_mul_of_nonneg_left (show ((1 : Nat) : Int) <= n by omega) hd
    rw [Int.sub_mul, Int.sub_mul] at this; omega
  . have := Int.mul_le_mul_of_nonpos_left hd (show (n : Int) <= P by omega)
    rw [Int.sub_mul, Int.sub_mul] at this; omega

-- =============================================================================
-- B25 [M] W1: Latest-writer initialization coverage soundness
-- =============================================================================

/-- A 2D strided buffer view (Section 6.2): byte offset `off`, row stride `stride`, row byte
    width `rb`, row mode (`0 = const`, `1 = n`, `2 = 1`), constant rows `constRows`,
    representation tag `rep`, and unit alignment `unit`. -/
structure BufView where
  off : Nat
  stride : Nat
  rb : Nat
  mode : Nat
  constRows : Nat
  rep : Nat
  unit : Nat

/-- Row count of view `v` at token count `n`. -/
def viewRowsAt (v : BufView) (n : Nat) : Nat :=
  if v.mode = 1 then n else if v.mode = 2 then 1 else v.constRows

/-- Byte `p` lies in row `row` of view `v` at token count `n`. -/
def viewContainsRowByte (v : BufView) (n row p : Nat) : Prop :=
  row < viewRowsAt v n /\ inRange (v.off + row * v.stride) v.rb p

/-- Byte `p` is addressed by some row of view `v` at token count `n`. -/
def viewContainsByte (v : BufView) (n p : Nat) : Prop :=
  exists row, viewContainsRowByte v n row p

/-- Exact validator coverage predicate for write `w` covering read `r` (Section 6.3, Predicate 3):
    same representation, same stride, same alignment unit, aligned offset shift, byte span within
    each row, and `viewRowsAt w >= viewRowsAt r` at both endpoints `n = 1` and `n = P`. -/
def writeCoversRead (w r : BufView) (P : Nat) : Prop :=
  w.rep = r.rep /\
  w.stride = r.stride /\
  w.unit = r.unit /\
  w.off <= r.off /\
  r.off + r.rb <= w.off + w.rb /\
  (r.off - w.off) % r.unit = 0 /\
  viewRowsAt r 1 <= viewRowsAt w 1 /\
  viewRowsAt r P <= viewRowsAt w P

/-- Disjointness of a newer write `w` from read `r` across all `n in [1, P]`. -/
def writeDisjointFromRead (w r : BufView) (P : Nat) : Prop :=
  forall n p, 1 <= n -> n <= P -> Not (viewContainsByte w n p /\ viewContainsByte r n p)

/-- Latest-writer scan over the up-to-16 prior writes in newest-first order `ws`:
    accepted iff the first write in `ws` not disjoint from `r` covers `r`. -/
def latestWriterAccepted : List BufView -> BufView -> Nat -> Prop
  | [], _, _ => False
  | w :: rest, r, P =>
      writeCoversRead w r P \/ (writeDisjointFromRead w r P /\ latestWriterAccepted rest r P)

private theorem viewRowsAt_mono (w r : BufView) (P n : Nat) (h1 : 1 <= n) (h2 : n <= P)
    (hr1 : viewRowsAt r 1 <= viewRowsAt w 1) (hrP : viewRowsAt r P <= viewRowsAt w P) :
    viewRowsAt r n <= viewRowsAt w n := by
  by_cases hw : w.mode = 1 <;> by_cases hr : r.mode = 1 <;> simp only [viewRowsAt, hw, hr, reduceIte] at * <;> omega

/-- B25 [M] W1: Latest-writer initialization coverage soundness: if the latest-writer scan
    accepts `ws` (newest-first) for read `r`, then `ws` splits as `pre ++ w :: suf` where:
    (1) every newer write `w0 ∈ pre` is completely disjoint from `r` for all `n in [1, P]`, so
        `w` is the exact latest writer touching any byte of `r`;
    (2) `w` satisfies `writeCoversRead w r P`; and
    (3) for every `n in [1, P]`, every read row `row` and every byte `p` in row `row` of `r`,
        `p` lies inside the matching written row `row` of `w` with identical representation,
        stride, alignment unit, and block-grid offset alignment. -/
theorem init_coverage_sound (ws : List BufView) (r : BufView) (P : Nat)
    (hAcc : latestWriterAccepted ws r P) :
    exists pre w suf,
      ws = pre ++ w :: suf /\
      (forall w0, w0 ∈ pre -> writeDisjointFromRead w0 r P) /\
      writeCoversRead w r P /\
      forall n row p, 1 <= n -> n <= P -> viewContainsRowByte r n row p ->
        viewContainsRowByte w n row p /\
        w.rep = r.rep /\ w.stride = r.stride /\ w.unit = r.unit /\
        (r.off - w.off) % r.unit = 0 := by
  induction ws with
  | nil => exact False.elim hAcc
  | cons w rest ih =>
    cases hAcc with
    | inl hCov =>
      refine .intro [] (.intro w (.intro rest (.intro rfl (.intro (fun _ h => nomatch h) (.intro hCov
        fun n row p hn1 hnP hp => ?_)))))
      have hRows := viewRowsAt_mono w r P n hn1 hnP hCov.2.2.2.2.2.2.1 hCov.2.2.2.2.2.2.2
      unfold writeCoversRead at hCov; unfold viewContainsRowByte inRange at *; rw [hCov.2.1]; omega
    | inr hLater =>
      cases ih hLater.2; rename_i pre h; cases h; rename_i w' h; cases h; rename_i suf h
      exact .intro (w :: pre) (.intro w' (.intro suf (.intro (by rw [h.1]; rfl) (.intro (fun w0 hw0 => by
        cases hw0 with | head => exact hLater.1 | tail _ hMem => exact h.2.1 w0 hMem) h.2.2))))

-- =============================================================================
-- B26 [M] W1: Buffer view and tensor view bounds (all row modes & layouts 0..3)
-- =============================================================================

/-- Section 4.3 interleaved quant byte index for `(r, b, i)` with `R in {4, 8}`, `C | Bq`. -/
def layoutInterleaveByte (r b i nb Bq R C : Nat) : Nat :=
  let rg := r / R
  let lane := r % R
  let cg := i / C
  let ci := i % C
  let ncg := Bq / C
  ((((rg * nb + b) * ncg + cg) * R + lane) * C + ci)

/-- Section 4.3 interleaved FP16 scale index for `(r, b)`. -/
def layoutScaleIdx (r b nb R : Nat) : Nat :=
  let rg := r / R
  let lane := r % R
  (rg * nb + b) * R + lane

/-- Number of row groups `ceil(rows / R)`. -/
def rowGroupCount (rows R : Nat) : Nat :=
  (rows + R - 1) / R

/-- B26 [M] W1: View bounds soundness covering:
    (1) Buffer views in ALL three row modes (`0 = const`, `1 = n`, `2 = 1`): if accepted at
        `n = 1` and `n = P`, every byte of every row lies inside `[0, bufSize)` for every `n in [1, P]`;
    (2) Tensor row and column slice bounds: accepted `(rowOff, rows, colOff, cols)` lies strictly
        inside `[0, tRows) x [0, tCols)`;
    (3) Layout 0 (contiguous row-major), Layouts 1/2 (interleaved quant array and FP16 scale array
        of Section 4.3), and Layout 3 (quantized payload + per-superblock header/scale array):
        every addressed byte lies inside its respective tensor array. -/
theorem view_in_bounds
    (v : BufView) (bufSize P n row byteInRow : Nat)
    (hnP : n <= P)
    (hBufMode : v.mode = 0 \/ v.mode = 1 \/ v.mode = 2)
    (hRowFit1 : viewRowsAt v 1 = 0 \/ v.off + (viewRowsAt v 1 - 1) * v.stride + v.rb <= bufSize)
    (hRowFitP : viewRowsAt v P = 0 \/ v.off + (viewRowsAt v P - 1) * v.stride + v.rb <= bufSize)
    (hRow : row < viewRowsAt v n) (hByte : byteInRow < v.rb)
    -- Tensor row/col slice
    (tRows tCols rowOff rows colOff cols rLocal cLocal : Nat)
    (hRowSlice : rowOff + rows <= tRows) (hColSlice : colOff + cols <= tCols)
    (hrL : rLocal < rows) (hcL : cLocal < cols)
    -- Layout 0 contiguous row-major
    (rowSize l0Byte : Nat) (hl0 : l0Byte < rowSize)
    -- Layouts 1 & 2 interleaved quant + scale arrays
    (nb Bq R C b i : Nat) (hR : R = 4 \/ R = 8) (hCpos : 0 < C) (hCdiv : Bq % C = 0)
    (hb : b < nb) (hi : i < Bq)
    -- Layout 3 quant + header/scale arrays
    (qBlockBytes hBlockBytes qb hbByte : Nat) (hqb : qb < qBlockBytes) (hhb : hbByte < hBlockBytes) :
    -- (1) Buffer view byte in bounds
    v.off + row * v.stride + byteInRow < bufSize /\
    -- (2) Tensor row & column indices in bounds
    rowOff + rLocal < tRows /\ colOff + cLocal < tCols /\
    -- (3a) Layout 0 contiguous byte in bounds
    (rowOff + rLocal) * rowSize + l0Byte < tRows * rowSize /\
    -- (3b) Layouts 1 & 2 interleaved quant byte and FP16 scale byte in bounds
    layoutInterleaveByte (rowOff + rLocal) b i nb Bq R C < rowGroupCount tRows R * R * nb * Bq /\
    2 * layoutScaleIdx (rowOff + rLocal) b nb R + 2 <= 2 * (rowGroupCount tRows R * R * nb) /\
    -- (3c) Layout 3 quant byte and header/scale byte in bounds
    ((rowOff + rLocal) * nb + b) * qBlockBytes + qb < tRows * nb * qBlockBytes /\
    ((rowOff + rLocal) * nb + b) * hBlockBytes + hbByte < tRows * nb * hBlockBytes := by
  have hrAbs : rowOff + rLocal < tRows := by omega
  have hRpos : 0 < R := by omega
  have hBuf : v.off + row * v.stride + byteInRow < bufSize := by
    have hrow : row < viewRowsAt v 1 \/ row < viewRowsAt v P := by
      unfold viewRowsAt at *
      rcases hBufMode with hm | hm | hm <;> simp only [hm, Nat.reduceEqDiff, reduceIte] at * <;> omega
    rcases hrow with h | h <;> have := Nat.mul_le_mul_right v.stride (Nat.le_sub_one_of_lt h) <;> omega
  have hRg := Nat.div_le_div_right (c := R) (show rowOff + rLocal + R <= tRows + R - 1 by omega)
  rw [Nat.add_div_right _ hRpos] at hRg
  have hRb := mla hRg hb; have hLane := Nat.mod_lt (rowOff + rLocal) hRpos; have hBlk := mla hrAbs hb
  have hS := mla hRb hLane; rw [Nat.mul_right_comm] at hS
  have hdm := Nat.div_add_mod Bq C
  have hCg : i / C < Bq / C := Nat.lt_of_not_le fun hk => by
    have := Nat.mul_le_mul_left C hk; have := Nat.mul_div_le i C; omega
  have hI := mla (mla (mla hRb hCg) hLane) (Nat.mod_lt i hCpos)
  refine .intro hBuf (.intro hrAbs (.intro (by omega) (.intro (mla hrAbs hl0) (.intro ?_
    (.intro (by simp only [layoutScaleIdx, rowGroupCount]; omega) (.intro (mla hBlk hqb) (mla hBlk hhb)))))))
  simp only [layoutInterleaveByte, rowGroupCount] at hI |-
  generalize Bq / C = q at *; rw [hCdiv, Nat.add_zero] at hdm; subst hdm
  simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] at hI |-; exact hI

-- =============================================================================
-- B30 [M] W1: Attention tile cover (exact bijection with [0, L), ascending)
-- =============================================================================

/-- Number of 64-key tiles covering `L` visible keys. -/
def tileCount (L : Nat) : Nat :=
  (L + 63) / 64

/-- Number of valid keys in tile `t` out of `L` visible keys. -/
def tileLen (L t : Nat) : Nat :=
  min 64 (L - 64 * t)

/-- B30 [M] W1: Every visible key `j < L` is visited by a unique pair `(t, k)` with
    `t < tileCount L` and `k < tileLen L t`, conversely EVERY visited pair `(t, k)` stays
    strictly in bounds `64 * t + k < L`, and lexicographic `(t, k)` order is strictly ascending. -/
theorem tile_cover (L : Nat) :
    (forall j, j < L ->
      exists t k, t < tileCount L /\ k < tileLen L t /\ 64 * t + k = j /\
        forall t' k', t' < tileCount L -> k' < tileLen L t' -> 64 * t' + k' = j ->
          t' = t /\ k' = k) /\
    (forall t k, t < tileCount L -> k < tileLen L t -> 64 * t + k < L) /\
    (forall t1 k1 t2 k2, k1 < 64 -> k2 < 64 ->
      (t1 < t2 \/ (t1 = t2 /\ k1 < k2)) -> 64 * t1 + k1 < 64 * t2 + k2) := by
  unfold tileCount tileLen
  exact .intro (fun j _ => .intro (j / 64) (.intro (j % 64) (.intro (by omega) (.intro (by omega)
    (.intro (by omega) fun _ _ _ _ _ => by omega))))) (.intro (fun _ _ _ _ => by omega) fun _ _ _ _ _ _ _ => by omega)

-- =============================================================================
-- B32 [M] W1: Role writes completeness (1D spans, 2D strided cover, and publication)
-- =============================================================================

/-- A half-open 1D byte span `[lo, hi)`. -/
structure ByteSpan where
  lo : Nat
  hi : Nat

/-- Validator sorted-span sweep (`spans_cover_all` in `ampk_plan_ops.c`). -/
def spansCoverFrom (reach target : Nat) : List ByteSpan -> Prop
  | [] => target <= reach
  | sp :: rest =>
      if target <= reach then True
      else sp.lo <= reach /\ spansCoverFrom (max reach sp.hi) target rest

/-- Validator 1D cover check on `[0, size)`. -/
def spansCoverAll (size : Nat) (sps : List ByteSpan) : Prop :=
  spansCoverFrom 0 size sps

private theorem spansCoverFrom_sound (sps : List ByteSpan) (reach target : Nat)
    (h : spansCoverFrom reach target sps) :
    forall p, reach <= p -> p < target ->
      exists sp, sp ∈ sps /\ sp.lo <= p /\ p < sp.hi := by
  induction sps generalizing reach with
  | nil => intro p hp1 hp2; simp only [spansCoverFrom] at h; omega
  | cons sp rest ih =>
    intro p hp1 hp2
    simp only [spansCoverFrom, show Not (target <= reach) by omega, reduceIte] at h
    by_cases hpHi : p < sp.hi
    . exact .intro sp (.intro (.head _) (.intro (Nat.le_trans h.1 hp1) hpHi))
    . cases ih _ h.2 p (by omega) hp2; rename_i sp' h'
      exact .intro sp' (.intro (.tail _ h'.1) h'.2)

/-- A 2D strided role write slice covering rows `[rowLo, rowHi)` and row bytes `[colLo, colHi)`. -/
structure StridedSpan where
  rowLo : Nat
  rowHi : Nat
  colLo : Nat
  colHi : Nat

/-- Validator 2D strided cover check (`check_strided_cover` in `ampk_plan_ops.c`): for every
    row `r < totalRows`, the column spans of writes covering row `r` cover `[0, rowBytes)`. -/
def stridedCoverAll (totalRows rowBytes : Nat) (ws : List StridedSpan) : Prop :=
  forall r, r < totalRows ->
    spansCoverAll rowBytes
      (ws.filterMap (fun w => if w.rowLo <= r && r < w.rowHi then some ⟨w.colLo, w.colHi⟩ else none))

private theorem mem_filterMap_strided (ws : List StridedSpan) (r : Nat) (sp : ByteSpan)
    (hMem : sp ∈ ws.filterMap (fun w => if w.rowLo <= r && r < w.rowHi then some ⟨w.colLo, w.colHi⟩ else none)) :
    exists w, w ∈ ws /\ w.rowLo <= r /\ r < w.rowHi /\ sp = ⟨w.colLo, w.colHi⟩ := by
  cases List.mem_filterMap.1 hMem; rename_i w h
  have h2 := h.2; split at h2
  . cases h2; rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .intro w (.intro h.1 (.intro hc.1 (.intro hc.2 rfl)))
  . cases h2

/-- An op-indexed 1D role write event `(opIdx, span)` in a program. -/
structure OpByteWrite where
  opIdx : Nat
  span : ByteSpan

/-- An op-indexed 2D strided role write event `(opIdx, slice)` in a program. -/
structure OpStridedWrite where
  opIdx : Nat
  slice : StridedSpan

/-- Validator write-before-read schedule check: every role write op completes before every
    dependent read op index in `readOps`. -/
def writesBeforeReads (writeOps readOps : List Nat) : Prop :=
  forall w r, w ∈ writeOps -> r ∈ readOps -> w < r

/-- B32 [M] W1: Role writes completeness covering both 1D span cover (`spansCoverAll`) and 2D
    strided cover (`stridedCoverAll`), derived over op-indexed program write events:
    (1) for every byte `p < size` and every dependent read op `rd ∈ readOps1`, there exists a
        1D write event `ew ∈ ws1` covering `p` that executed strictly before `rd` (`ew.opIdx < rd`);
    (2) for every `(r, c)` with `r < totalRows, c < rowBytes` and every dependent read op
        `rd ∈ readOps2`, there exists a 2D strided write event `ew ∈ ws2` covering `(r, c)` that
        executed strictly before `rd` (`ew.opIdx < rd`).
    (As stated in Appendix B32, executor-level failure and non-final-chunk publication suppression
    are executor assumptions rather than static checker predicates.) -/
theorem role_writes_complete
    (size : Nat) (ws1 : List OpByteWrite) (readOps1 : List Nat)
    (h1D : spansCoverAll size (ws1.map OpByteWrite.span))
    (hOrd1 : writesBeforeReads (ws1.map OpByteWrite.opIdx) readOps1)
    (totalRows rowBytes : Nat) (ws2 : List OpStridedWrite) (readOps2 : List Nat)
    (h2D : stridedCoverAll totalRows rowBytes (ws2.map OpStridedWrite.slice))
    (hOrd2 : writesBeforeReads (ws2.map OpStridedWrite.opIdx) readOps2) :
    (forall p, p < size ->
      exists ew, ew ∈ ws1 /\ ew.span.lo <= p /\ p < ew.span.hi /\
        forall rd, rd ∈ readOps1 -> ew.opIdx < rd) /\
    (forall r c, r < totalRows -> c < rowBytes ->
      exists ew, ew ∈ ws2 /\ ew.slice.rowLo <= r /\ r < ew.slice.rowHi /\
        ew.slice.colLo <= c /\ c < ew.slice.colHi /\
        forall rd, rd ∈ readOps2 -> ew.opIdx < rd) := by
  constructor
  . intro p hp
    cases spansCoverFrom_sound _ 0 size h1D p (Nat.zero_le p) hp; rename_i sp h
    cases List.mem_map.1 h.1; rename_i ew he
    have e := he.2; subst e
    exact .intro ew (.intro he.1 (.intro h.2.1 (.intro h.2.2 fun rd hRd => hOrd1 _ rd (List.mem_map_of_mem he.1) hRd)))
  . intro r c hr hc
    cases spansCoverFrom_sound _ 0 rowBytes (h2D r hr) c (Nat.zero_le c) hc; rename_i sp h
    cases mem_filterMap_strided _ r sp h.1; rename_i sl hs
    cases List.mem_map.1 hs.1; rename_i ew he
    have e := hs.2.2.2; subst e; have e := he.2; subst e
    exact .intro ew (.intro he.1 (.intro hs.2.1 (.intro hs.2.2.1 (.intro h.2.1 (.intro h.2.2
      fun rd hRd => hOrd2 _ rd (List.mem_map_of_mem he.1) hRd)))))

-- =============================================================================
-- B33 [M] W1: STEP prefill vs sequential append row equivalence (NON-VACUOUS!)
-- =============================================================================

/-- Abstract row payload and mask values for logical STEP execution. -/
abbrev RowVal := Nat
abbrev MaskVal := Nat

/-- KV cache state indexed by `(layer, pos)`. -/
abbrev KVCache := Nat -> Nat -> RowVal

/-- Read-only encoder KV (Whisper cross-attention). -/
abbrev EncKV := Nat -> RowVal

/-- Logical activation buffer state indexed by `(bufId, row)`. -/
abbrev BufState := Nat -> Nat -> RowVal

/-- Predicate 7 row-band layout descriptor: each activation view in `STEP` has `off + rb <= stride`
    (so distinct rows `0..n-1` occupy disjoint row bands). -/
structure RowBand where
  off : Nat
  rb : Nat
  stride : Nat
  hBand : off + rb <= stride

/-- A non-terminal STEP op satisfying Predicate 7 (Section 6.3):
    - `rowLocal`: row-wise op (`EMBED`, `RMS_NORM`, `ROPE`, `MATMUL`, `SWIGLU`, `ADD`, etc.) whose
      output on row `i` depends only on input buffer rows `i`, token `toks i`, position `pos + i`,
      and read-only `enc`; writes row band `band`;
    - `kvWrite`: writes `src` row `i` into KV cache `(layer, pos + i)` (one per layer);
    - `causalAttn`: causal attention for `layer` (at most one per layer, after its `kvWrite`),
      whose row `i` output depends only on `src` row `i` and KV cache positions `<= pos + i`. -/
inductive StepOp where
  | rowLocal (dst : Nat) (band : RowBand)
      (fn : (Nat -> RowVal) -> Nat -> Nat -> EncKV -> RowVal) : StepOp
  | kvWrite (layer : Nat) (src : Nat) : StepOp
  | causalAttn (layer : Nat) (src : Nat) (dst : Nat) (band : RowBand)
      (fn : RowVal -> (Nat -> RowVal) -> Nat -> RowVal) : StepOp

/-- Causal dependence property on a `causalAttn` kernel: output at position `qPos` depends
    only on query `q` and KV cache entries at positions `p <= qPos`. -/
def isCausalFn (fn : RowVal -> (Nat -> RowVal) -> Nat -> RowVal) : Prop :=
  forall q kv1 kv2 qPos, (forall p, p <= qPos -> kv1 p = kv2 p) -> fn q kv1 qPos = fn q kv2 qPos

/-- Prefix dependence property on `LOGIT_RULES`: mask depends only on logits and committed
    token history positions `p < histLen` (Section 7.2 / Appendix B33). -/
def isHistoryPrefixFn (rulesFn : RowVal -> (Nat -> Nat) -> Nat -> MaskVal) : Prop :=
  forall lg h1 h2 len, (forall p, p < len -> h1 p = h2 p) -> rulesFn lg h1 len = rulesFn lg h2 len

/-- Predicate 7 static dataflow validity on a `STEP` op list:
    - each layer has at most one `kvWrite` (before its `causalAttn`);
    - each layer has at most one `causalAttn`, which must follow that layer's `kvWrite` and be causal. -/
def opsDataflowValid (written attnDone : Nat -> Prop) : List StepOp -> Prop
  | [] => True
  | StepOp.rowLocal _ _ _ :: rest => opsDataflowValid written attnDone rest
  | StepOp.kvWrite layer _ :: rest =>
      Not (written layer) /\ opsDataflowValid (fun l => l = layer \/ written l) attnDone rest
  | StepOp.causalAttn layer _ _ _ fn :: rest =>
      written layer /\ Not (attnDone layer) /\ isCausalFn fn /\
      opsDataflowValid written (fun l => l = layer \/ attnDone l) rest

/-- Execution state during one `STEP` invocation. -/
structure StepState where
  buf : BufState
  kv : KVCache

/-- Execute one `StepOp` over rows `0 .. n-1` starting at position `pos`. -/
def execOp (op : StepOp) (enc : EncKV) (toks : Nat -> Nat) (pos n : Nat) (st : StepState) : StepState :=
  match op with
  | StepOp.rowLocal dst _ fn =>
      { buf := fun b i => if b = dst /\ i < n then fn (fun k => st.buf k i) (toks i) (pos + i) enc else st.buf b i
        kv := st.kv }
  | StepOp.kvWrite layer src =>
      { buf := st.buf
        kv := fun l p => if l = layer /\ pos <= p /\ p < pos + n then st.buf src (p - pos) else st.kv l p }
  | StepOp.causalAttn layer src dst _ fn =>
      { buf := fun b i => if b = dst /\ i < n then fn (st.buf src i) (fun p => st.kv layer p) (pos + i) else st.buf b i
        kv := st.kv }

/-- Execute a list of `StepOp`s sequentially. -/
def execOps (ops : List StepOp) (enc : EncKV) (toks : Nat -> Nat) (pos n : Nat) (st : StepState) : StepState :=
  match ops with
  | [] => st
  | op :: rest => execOps rest enc toks pos n (execOp op enc toks pos n st)

/-- Full `prefill(n)` run of `STEP`: runs `ops` over rows `0 .. n-1`, then terminal `LOGITS`
    on row `n - 1` and `LOGIT_RULES` on logits + history of length `pos + n`. -/
def runStep (ops : List StepOp) (enc : EncKV) (logitsBuf : Nat)
    (logitsFn : RowVal -> RowVal) (rulesFn : RowVal -> (Nat -> Nat) -> Nat -> MaskVal)
    (hist : Nat -> Nat) (pos n : Nat) (kv0 : KVCache) : KVCache × RowVal × MaskVal :=
  let st := execOps ops enc (fun i => hist (pos + i)) pos n { buf := fun _ _ => 0, kv := kv0 }
  let lg := logitsFn (st.buf logitsBuf (n - 1))
  let msk := rulesFn lg hist (pos + n)
  (st.kv, lg, msk)

/-- Sequential `append` schedule: KV cache after `k` single-token appends starting at `pos`. -/
def appendsKV (ops : List StepOp) (enc : EncKV) (hist : Nat -> Nat) (pos : Nat) : Nat -> KVCache -> KVCache
  | 0, kv0 => kv0
  | k + 1, kv0 =>
      let prev := appendsKV ops enc hist pos k kv0
      (execOps ops enc (fun i => hist (pos + k + i)) (pos + k) 1 { buf := fun _ _ => 0, kv := prev }).kv

/-- Full result of `n` (`n >= 1`) sequential `append` calls starting at `pos`. -/
def runAppends (ops : List StepOp) (enc : EncKV) (logitsBuf : Nat)
    (logitsFn : RowVal -> RowVal) (rulesFn : RowVal -> (Nat -> Nat) -> Nat -> MaskVal)
    (hist : Nat -> Nat) (pos n : Nat) (kv0 : KVCache) : KVCache × RowVal × MaskVal :=
  match n with
  | 0 => (kv0, 0, 0)
  | k + 1 =>
      let prev := appendsKV ops enc hist pos k kv0
      let st := execOps ops enc (fun i => hist (pos + k + i)) (pos + k) 1 { buf := fun _ _ => 0, kv := prev }
      let lg := logitsFn (st.buf logitsBuf 0)
      let msk := rulesFn lg hist (pos + k + 1)
      (st.kv, lg, msk)

private theorem execOp_kv_outside (op : StepOp) (enc : EncKV) (toks : Nat -> Nat) (pos n : Nat)
    (st : StepState) (l p : Nat) (hOut : p < pos \/ pos + n <= p) :
    (execOp op enc toks pos n st).kv l p = st.kv l p := by
  cases op <;> first | rfl | exact ite_eq_right (by omega)

private theorem execOps_kv_outside (ops : List StepOp) (enc : EncKV) (toks : Nat -> Nat) (pos n : Nat)
    (st : StepState) (l p : Nat) (hOut : p < pos \/ pos + n <= p) :
    (execOps ops enc toks pos n st).kv l p = st.kv l p := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih => exact (ih _).trans (execOp_kv_outside op enc toks pos n st l p hOut)

private theorem appendsKV_outside (ops : List StepOp) (enc : EncKV) (hist : Nat -> Nat) (pos k : Nat)
    (kv0 : KVCache) (l p : Nat) (hOut : p < pos \/ pos + k <= p) :
    appendsKV ops enc hist pos k kv0 l p = kv0 l p := by
  induction k with
  | zero => rfl
  | succ k ih => exact (execOps_kv_outside ops enc _ (pos + k) 1 _ l p (by omega)).trans (ih (by omega))

private theorem appendsKV_stable (ops : List StepOp) (enc : EncKV) (hist : Nat -> Nat) (pos j k : Nat)
    (hjk : j <= k) (kv0 : KVCache) (l p : Nat) (hp : p < pos + j) :
    appendsKV ops enc hist pos k kv0 l p = appendsKV ops enc hist pos j kv0 l p := by
  induction k with
  | zero => have := Nat.le_zero.1 hjk; subst this; rfl
  | succ m ih =>
    by_cases hjm : j = m + 1
    . subst hjm; rfl
    . exact (execOps_kv_outside ops enc _ (pos + m) 1 _ l p (by omega)).trans (ih (by omega))

private theorem execOps_preserves_written (ops : List StepOp) (written attnDone : Nat -> Prop)
    (hValid : opsDataflowValid written attnDone ops) (enc : EncKV) (toks : Nat -> Nat) (pos n : Nat)
    (st : StepState) (l p : Nat) (hW : written l) :
    (execOps ops enc toks pos n st).kv l p = st.kv l p := by
  induction ops generalizing written attnDone st with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | rowLocal _ _ _ => exact ih written attnDone hValid _ hW
    | causalAttn _ _ _ _ _ => exact ih written _ hValid.2.2.2 _ hW
    | kvWrite layer src =>
      exact (ih _ attnDone hValid.2 _ (.inr hW)).trans (ite_eq_right fun h => hValid.1 (by rw [<- h.1]; exact hW))

private theorem execOps_preserves_unwritten (ops : List StepOp) (enc : EncKV) (toks : Nat -> Nat)
    (pos n : Nat) (st : StepState) (l p : Nat)
    (hNoW : forall op, op ∈ ops -> match op with | StepOp.kvWrite ly _ => ly ≠ l | _ => True) :
    (execOps ops enc toks pos n st).kv l p = st.kv l p := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    refine (ih _ fun op' hm => hNoW op' (.tail _ hm)).trans ?_
    have h := hNoW op (.head _)
    cases op <;> first | rfl | exact ite_eq_right fun hc => h hc.1.symm

private theorem appendsKV_unwritten (ops : List StepOp) (enc : EncKV) (hist : Nat -> Nat)
    (pos k : Nat) (kv0 : KVCache) (l p : Nat)
    (hNoW : forall op, op ∈ ops -> match op with | StepOp.kvWrite ly _ => ly ≠ l | _ => True) :
    appendsKV ops enc hist pos k kv0 l p = kv0 l p := by
  induction k with
  | zero => rfl
  | succ m ih => exact (execOps_preserves_unwritten ops enc _ (pos + m) 1 _ l p hNoW).trans ih

/-- Main lockstep induction invariant comparing `prefill(n)` against `n` single-token appends
    over ALL layers `l : Nat` (both layers written by `ops` and unwritten layers). -/
private theorem execOps_prefill_eq_appends
    (fullOps ops : List StepOp) (written attnDone : Nat -> Prop)
    (hValid : opsDataflowValid written attnDone ops)
    (enc : EncKV) (hist : Nat -> Nat) (pos n : Nat) (kv0 : KVCache)
    (stN : StepState) (st1 : Nat -> StepState)
    (hBuf : forall j b, j < n -> stN.buf b j = (st1 j).buf b 0)
    (hKVBase : forall l p, (p < pos \/ pos + n <= p) -> stN.kv l p = kv0 l p)
    (hKV1Out : forall j l p, j < n -> p < pos + j -> (st1 j).kv l p = appendsKV fullOps enc hist pos j kv0 l p)
    (hKVSync : forall l, written l ->
      (forall j p, j < n -> p <= pos + j -> stN.kv l p = (st1 j).kv l p) /\
      (forall j, j < n -> stN.kv l (pos + j) = appendsKV fullOps enc hist pos n kv0 l (pos + j)))
    (hKVUnw : forall l, Not (written l) ->
      forall p, stN.kv l p = kv0 l p)
    (hFinal : forall j l, j < n ->
      (execOps ops enc (fun r => hist (pos + j + r)) (pos + j) 1 (st1 j)).kv l (pos + j) =
      appendsKV fullOps enc hist pos (j + 1) kv0 l (pos + j))
    (hUnwFull : forall l, Not (written l) ->
      (forall op, op ∈ ops -> match op with | StepOp.kvWrite ly _ => ly ≠ l | _ => True) ->
      forall p, appendsKV fullOps enc hist pos n kv0 l p = kv0 l p) :
    (forall j b, j < n ->
      (execOps ops enc (fun r => hist (pos + r)) pos n stN).buf b j =
      (execOps ops enc (fun r => hist (pos + j + r)) (pos + j) 1 (st1 j)).buf b 0) /\
    (forall l p,
      (execOps ops enc (fun r => hist (pos + r)) pos n stN).kv l p =
      appendsKV fullOps enc hist pos n kv0 l p) /\
    (forall l p, (p < pos \/ pos + n <= p) ->
      (execOps ops enc (fun r => hist (pos + r)) pos n stN).kv l p = kv0 l p) := by
  induction ops generalizing written attnDone stN st1 with
  | nil =>
    refine .intro hBuf (.intro (fun l p => ?_) hKVBase)
    by_cases hWl : written l
    . by_cases hOut : p < pos \/ pos + n <= p
      . exact (hKVBase l p hOut).trans (appendsKV_outside fullOps enc hist pos n kv0 l p hOut).symm
      . have h := (hKVSync l hWl).2 (p - pos) (by omega)
        rwa [Nat.add_sub_cancel' (by omega)] at h
    . exact (hKVUnw l hWl p).trans (hUnwFull l hWl (fun _ hm => nomatch hm) p).symm
  | cons op rest ih =>
    have key := fun w a hv => ih w a hv (execOp op enc (fun r => hist (pos + r)) pos n stN)
      (fun j => execOp op enc (fun r => hist (pos + j + r)) (pos + j) 1 (st1 j))
    have hKB := fun l p hout =>
      (execOp_kv_outside op enc (fun r => hist (pos + r)) pos n stN l p hout).trans (hKVBase l p hout)
    have hK1 := fun j l p hj hp => (execOp_kv_outside op enc (fun r => hist (pos + j + r)) (pos + j) 1 (st1 j) l p
      (.inl hp)).trans (hKV1Out j l p hj hp)
    have hU : forall w' : Nat -> Prop, (forall l, Not (w' l) -> Not (written l) /\
        match (generalizing := false) op with | StepOp.kvWrite ly _ => Ne ly l | _ => True) -> forall l, Not (w' l) ->
        (forall op', List.Mem op' rest -> match op' with | StepOp.kvWrite ly _ => Ne ly l | _ => True) ->
        forall p, appendsKV fullOps enc hist pos n kv0 l p = kv0 l p := fun w' hw l hnw hno =>
      hUnwFull l (hw l hnw).1 fun op' hm => by cases hm with | head => exact (hw l hnw).2 | tail _ h => exact hno op' h
    cases op with
    | rowLocal dst band fn =>
      exact key written attnDone hValid (fun j b hj => by simp [execOp, fun b => hBuf j b hj, hj]) hKB hK1 hKVSync
        hKVUnw hFinal (hU written fun _ h => .intro h trivial)
    | causalAttn layer src dst band fn =>
      exact key written _ hValid.2.2.2 (fun j b hj => by simp [execOp, fun b => hBuf j b hj, hj,
        hValid.2.2.1 ((st1 j).buf src 0) (fun p => stN.kv layer p) (fun p => (st1 j).kv layer p) (pos + j)
          fun p hp => (hKVSync layer hValid.1).1 j p hj hp]) hKB hK1 hKVSync hKVUnw hFinal
        (hU written fun _ h => .intro h trivial)
    | kvWrite layer src =>
      have hne : forall l, written l -> Ne l layer := fun l hW e => hValid.1 (by rw [<- e]; exact hW)
      have hLV : forall j, j < n -> (execOp (.kvWrite layer src) enc (fun r => hist (pos + r)) pos n stN).kv layer
          (pos + j) = appendsKV fullOps enc hist pos n kv0 layer (pos + j) := fun j hj => by
        rw [appendsKV_stable fullOps enc hist pos (j + 1) n hj kv0 layer (pos + j) (by omega), <- hFinal j layer hj,
          execOps, execOps_preserves_written rest _ attnDone hValid.2 enc _ (pos + j) 1 _ layer (pos + j) (.inl rfl)]
        simp [execOp, hj, hBuf j src hj]
      refine key _ attnDone hValid.2 hBuf hKB hK1 (fun l hl => ?_) (fun l hl p => ?_) hFinal
        (hU _ fun l h => .intro (fun hw => h (.inr hw)) fun e => h (.inl e.symm))
      . cases hl with
        | inl e =>
          subst e
          refine .intro (fun j p hj hp => ?_) hLV
          by_cases hlt : p < pos
          . exact (hKB l p (.inl hlt)).trans ((appendsKV_outside fullOps enc hist pos j kv0 l p (.inl hlt)).symm.trans
              (hK1 j l p hj (by omega)).symm)
          . by_cases hpEq : p = pos + j
            . subst hpEq; simp [execOp, hj, hBuf j src hj]
            . have h := hLV (p - pos) (by omega); rw [Nat.add_sub_cancel' (by omega)] at h
              exact h.trans ((appendsKV_stable fullOps enc hist pos j n (by omega) kv0 l p (by omega)).trans
                (hK1 j l p hj (by omega)).symm)
        | inr hOld =>
          have e := hne l hOld
          exact .intro (fun j p hj hp => by
            simp only [execOp, e, false_and, reduceIte]; exact (hKVSync l hOld).1 j p hj hp)
            fun j hj => by simp only [execOp, e, false_and, reduceIte]; exact (hKVSync l hOld).2 j hj
      . exact (ite_eq_right fun h => hl (.inl h.1)).trans (hKVUnw l (fun h => hl (.inr h)) p)

/-- B33 [M] W1: STEP prefill / sequential-append row equivalence (non-vacuous over any finite
    valid `STEP` program, with NO impossible `hAllLayers` hypothesis): under Predicate 7 (each
    written layer has one `KV_WRITE` before at most one causal `ATTN`, row-preserving buffer
    views with disjoint row bands `off + rb <= stride`, terminal `LOGITS` on row `n - 1`, and
    prefix-only `LOGIT_RULES`), running `STEP` as one `prefill(n)` call produces the exact same
    KV cache on EVERY layer `l : Nat` (written and unwritten alike), identical logits, and
    identical `LOGIT_MASK` (even under any history agreeing on `< pos + n`) as `n` sequential
    `append` calls, and never modifies committed positions `< pos`. -/
theorem step_row_equivalence
    (ops : List StepOp) (enc : EncKV) (logitsBuf : Nat)
    (logitsFn : RowVal -> RowVal) (rulesFn : RowVal -> (Nat -> Nat) -> Nat -> MaskVal)
    (hRules : isHistoryPrefixFn rulesFn)
    (pos n : Nat) (hn : 1 <= n)
    (hist hist' : Nat -> Nat) (hHistEq : forall p, p < pos + n -> hist p = hist' p)
    (kv0 : KVCache)
    (hValid : opsDataflowValid (fun _ => False) (fun _ => False) ops) :
    let (kvPre, lgPre, mskPre) := runStep ops enc logitsBuf logitsFn rulesFn hist pos n kv0
    let (kvApp, lgApp, mskApp) := runAppends ops enc logitsBuf logitsFn rulesFn hist pos n kv0
    (forall l p, kvPre l p = kvApp l p) /\
    lgPre = lgApp /\
    mskPre = mskApp /\
    mskPre = rulesFn lgApp hist' (pos + n) /\
    (forall l p, p < pos -> kvPre l p = kv0 l p) := by
  have hMain := execOps_prefill_eq_appends ops ops (fun _ => False) (fun _ => False) hValid enc hist pos n kv0
    { buf := fun _ _ => 0, kv := kv0 } (fun j => { buf := fun _ _ => 0, kv := appendsKV ops enc hist pos j kv0 })
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ h => False.elim h) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun l _ hNoW p => appendsKV_unwritten ops enc hist pos n kv0 l p hNoW)
  cases n with
  | zero => omega
  | succ k =>
    simp only [runStep, runAppends, Nat.add_sub_cancel, hMain.1 k logitsBuf (Nat.lt_succ_self k),
      show pos + k + 1 = pos + (k + 1) by omega, true_and]
    exact .intro hMain.2.1 (.intro (hRules _ hist hist' (pos + (k + 1)) hHistEq) fun l p hp => hMain.2.2 l p (.inl hp))

/-- Non-vacuity witness for B33 (`step_row_equivalence`): instantiates `step_row_equivalence`
    on a concrete finite 1-layer `STEP` program (`EMBED -> KV_WRITE 0 -> CAUSAL_ATTN 0`),
    proving the hypotheses are satisfiable by real finite programs. -/
private theorem step_row_equivalence_witness (hist : Nat -> Nat) (pos n : Nat) (hn : 1 <= n) (kv0 : KVCache) :
    let band : RowBand := ⟨0, 4, 4, Nat.le_refl 4⟩
    let ops : List StepOp :=
      [ StepOp.rowLocal 0 band (fun _ tok p _ => tok + p),
        StepOp.kvWrite 0 0,
        StepOp.causalAttn 0 0 1 band (fun q kv qPos => q + kv qPos) ]
    let rulesFn : RowVal -> (Nat -> Nat) -> Nat -> MaskVal := fun lg h len => if len = 0 then lg else lg + h (len - 1)
    let (kvPre, lgPre, mskPre) := runStep ops (fun _ => 0) 1 id rulesFn hist pos n kv0
    let (kvApp, lgApp, mskApp) := runAppends ops (fun _ => 0) 1 id rulesFn hist pos n kv0
    (forall l p, kvPre l p = kvApp l p) /\ lgPre = lgApp /\ mskPre = mskApp := by
  have h := step_row_equivalence
    [ StepOp.rowLocal 0 (RowBand.mk 0 4 4 (Nat.le_refl 4)) (fun _ tok p _ => tok + p),
      StepOp.kvWrite 0 0,
      StepOp.causalAttn 0 0 1 (RowBand.mk 0 4 4 (Nat.le_refl 4)) (fun q kv qPos => q + kv qPos) ]
    (fun _ => 0) 1 id (fun lg h len => if len = 0 then lg else lg + h (len - 1))
    (fun _ _ _ len hEq => by dsimp only; split; rfl; rw [hEq _ (by omega)]) pos n hn hist hist (fun _ _ => rfl) kv0
    (by simp only [opsDataflowValid]
        exact .intro id (.intro (.inl trivial) (.intro id (.intro (fun q _ _ qPos hEq => congrArg (fun x => q + x)
          (hEq qPos (Nat.le_refl qPos))) trivial))))
  exact .intro h.1 (.intro h.2.1 h.2.2.1)

/-- CONV1D channel-cap lift (`cIn, cOut <= 2048`, `kw <= 1024`, supporting Whisper large-v3-turbo
    `n_audio_state = 1280`): proves `cIn * kw` and scratch demand `4 * cIn * kw` stay strictly
    below `2^32` (<= 8 MiB) without overflow, and for Whisper's `kw = 3` convolutions fit within
    `12 * max emb melBins` per-thread scratch. -/
theorem conv1d_2048_scratch_no_overflow
    (cIn cOut kw emb melBins : Nat)
    (hIn : 1 <= cIn /\ cIn <= 2048) (hOut : 1 <= cOut /\ cOut <= 2048) (hKw : 1 <= kw /\ kw <= 1024)
    (hWh : cIn <= max emb melBins) :
    cIn * kw <= 2097152 /\ cOut <= 2048 /\ 4 * (cIn * kw) <= 8388608 /\ 4 * (cIn * kw) < 4294967296 /\
    (kw = 3 -> 4 * (cIn * kw) <= 12 * max emb melBins) := by
  have h1 : cIn * kw <= 2048 * 1024 := Nat.mul_le_mul hIn.2 hKw.2
  exact .intro (by omega) (.intro hOut.2 (.intro (by omega) (.intro (by omega) fun h3 => by subst h3; omega)))

/-- Exact static work-range partition `slice_for` of `ext/ml_mobile/ampk_pool.c`. -/
def poolSliceBegin (tid nt total : Nat) : Nat :=
  tid * (total / nt) + (if tid < total % nt then tid else total % nt)

def poolSliceEnd (tid nt total : Nat) : Nat :=
  poolSliceBegin tid nt total + (total / nt) + (if tid < total % nt then 1 else 0)

/-- Threadpool static partition completeness & disjointness: `slice_for` partitions `[0, total)`
    across `tid = 0 .. nt - 1` with `beg(0) = 0`, `end(nt - 1) = total`, contiguous boundaries
    `end(tid) = beg(tid + 1)`, and `beg(tid) <= end(tid) <= total` for every thread. -/
theorem pool_slice_partition_disjoint_complete (nt total : Nat) (hNt : 1 <= nt) :
    poolSliceBegin 0 nt total = 0 /\
    poolSliceEnd (nt - 1) nt total = total /\
    (forall tid, tid < nt ->
      poolSliceBegin tid nt total <= poolSliceEnd tid nt total /\
      poolSliceEnd tid nt total <= total) /\
    (forall tid, tid + 1 < nt ->
      poolSliceEnd tid nt total = poolSliceBegin (tid + 1) nt total) := by
  have := Nat.div_add_mod total nt; have := Nat.mod_lt total (show 0 < nt by omega)
  have hM := Nat.add_one_mul (nt - 1) (total / nt); rw [Nat.sub_add_cancel hNt] at hM
  unfold poolSliceEnd poolSliceBegin
  refine .intro (by split <;> omega) (.intro (by split <;> omega) (.intro (fun tid hT => ?_) fun tid _ => ?_))
  . have := Nat.mul_le_mul_right (total / nt) (show tid + 1 <= nt from hT); rw [Nat.add_one_mul] at this
    generalize total / nt = q at *
    exact .intro (by split <;> omega) (by split <;> omega)
  . rw [Nat.add_one_mul]; split <;> split <;> omega

/-- 4-token multi-token prefill tiling (`dot_q4_k_mt`, `dot_q6_k_mt`, `dot_q8_0_l1_mt`, `ampk_dot_f16_f32_mt`):
    every tile access `t0 + tk` stays strictly in-bounds `< m` with `1 <= mt <= 4`. -/
theorem qk_mt_tile_index_bound (m t0 tk : Nat) (ht0 : t0 < m)
    (htk : tk < min 4 (m - t0)) :
    1 <= min 4 (m - t0) /\ min 4 (m - t0) <= 4 /\ t0 + tk < m := by
  omega

/-- Call-graph tier classification for `ext/ml_mobile/ampk_tier_i8mm.c` including external DotProd
    fallbacks (`ampk_dot_*_dotprod` called from wrappers and `i8mm_dot_q8_0_l2_single` at
    `ampk_tier_i8mm.c:193,508,603`, mutually exclusive with `*_core` frames). -/
inductive I8mmTier where
  | wrapper -- Level 1: entry points (`ampk_dot_*_i8mm` except `q4_0`)
  | single  -- Level 2: `i8mm_dot_q8_0_l2_single`
  | core    -- Level 3: `*_core` and `ampk_dot_q4_0_l2_a8_32_i8mm` (large static frames)
  | dotprod -- External DotProd fallback (`ampk_dot_*_dotprod`; audited `<= 4,096 B` total)
  | helper  -- Level 0: in-file pack/term/store helpers
  | leaf    -- 0-byte runtime primitives (`ampk_load_u32`, `__stack_chk_fail`, `OUTLINED_FUNCTION_*`)
  deriving DecidableEq

/-- Strict topological rank decreasing along every allowed call edge in the I8MM DAG. -/
def i8mmTierRank : I8mmTier -> Nat
  | .wrapper => 5
  | .single  => 4
  | .core    => 3
  | .dotprod => 2
  | .helper  => 1
  | .leaf    => 0

/-- Legal direct call edge in the I8MM call DAG (matching `count-asm-stack-bad` in
    `tests/ml_mobile/test_kernel_builds.aln`): wrappers/single may call cores, dotprod fallbacks,
    helpers, or leaves; cores call only helpers or leaves (never dotprod); dotprod fallbacks call
    only leaves (never I8MM cores/helpers); helpers call only leaves. -/
def i8mmEdgeOk : I8mmTier -> I8mmTier -> Prop
  | .wrapper, .single  => True
  | .wrapper, .core    => True
  | .wrapper, .dotprod => True
  | .wrapper, .helper  => True
  | .wrapper, .leaf    => True
  | .single,  .core    => True
  | .single,  .dotprod => True
  | .single,  .helper  => True
  | .single,  .leaf    => True
  | .core,    .helper  => True
  | .core,    .leaf    => True
  | .dotprod, .leaf    => True
  | .helper,  .leaf    => True
  | _,        _        => False

private theorem i8mmEdgeOk_rank_lt {u v : I8mmTier} (h : i8mmEdgeOk u v) :
    i8mmTierRank v < i8mmTierRank u := by
  cases u <;> cases v <;> first | decide | exact False.elim h

/-- A valid call path `p` where every adjacent pair `(u, v)` satisfies `i8mmEdgeOk`. -/
def i8mmValidPath : List I8mmTier -> Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => i8mmEdgeOk u v /\ i8mmValidPath (v :: rest)

/-- Number of `core` frames active along a call path. -/
def i8mmCountCores : List I8mmTier -> Nat
  | [] => 0
  | .core :: rest => 1 + i8mmCountCores rest
  | _ :: rest => i8mmCountCores rest

/-- Total static stack frame bytes active along a call path under frame-size assignment `frame`. -/
def i8mmPathStack (frame : I8mmTier -> Nat) : List I8mmTier -> Nat
  | [] => 0
  | u :: rest => frame u + i8mmPathStack frame rest

private theorem i8mm_path_head_gt_all (u : I8mmTier) (rest : List I8mmTier)
    (hv : i8mmValidPath (u :: rest)) :
    forall w, w ∈ rest -> i8mmTierRank w < i8mmTierRank u := by
  induction rest generalizing u with
  | nil => exact fun w hw => nomatch hw
  | cons v rs ih =>
    intro w hw
    cases hw with
    | head => exact i8mmEdgeOk_rank_lt hv.1
    | tail _ hmem => exact Nat.lt_trans (ih v hv.2 w hmem) (i8mmEdgeOk_rank_lt hv.1)

/-- R1-P1 [M]: Strict acyclicity of the I8MM call DAG (including external DotProd fallbacks):
    every valid call edge strictly decreases rank, so no function can reach itself or repeat a
    tier (zero direct or mutual recursion, sealing `rg_core -> single -> rg_core`). -/
theorem i8mm_dag_acyclic_no_self_or_cycle (u : I8mmTier) (rest : List I8mmTier)
    (hv : i8mmValidPath (u :: rest)) :
    ¬ (u ∈ rest) /\ rest.length <= i8mmTierRank u := by
  refine .intro (fun hmem => Nat.lt_irrefl _ (i8mm_path_head_gt_all u rest hv u hmem)) ?_
  induction rest generalizing u with
  | nil => exact Nat.zero_le _
  | cons v rs ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih v hv.2) (i8mmEdgeOk_rank_lt hv.1))

/-- R1-P2 [M]: Core-frame mutual exclusion in the I8MM call DAG: every valid call path activates
    at most ONE `core` frame (`i8mmCountCores p <= 1`), proving the 6.7 KiB batched `*_core`
    frames can never stack on top of one another. -/
theorem i8mm_dag_at_most_one_core (p : List I8mmTier) (hv : i8mmValidPath p) :
    i8mmCountCores p <= 1 := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons u rest ih =>
    cases u with
    | core =>
      have hz : forall l : List I8mmTier, (forall w, List.Mem w l -> i8mmTierRank w < 3) -> i8mmCountCores l = 0 := by
        intro l; induction l with
        | nil => exact fun _ => rfl
        | cons x xs ihx => intro h; cases x <;> first
          | exact absurd (h _ (.head _)) (by decide) | exact ihx fun w hw => h w (.tail _ hw)
      have := hz rest fun w hw => i8mm_path_head_gt_all .core rest hv w hw
      rw [i8mmCountCores.eq_def]; dsimp only; omega
    | _ => cases rest with | nil => exact Nat.zero_le _ | cons v rs => exact ih hv.2

private theorem i8mm_core_no_dotprod (rest : List I8mmTier) (hv : i8mmValidPath (.core :: rest)) :
    ¬ (.dotprod ∈ rest) := by
  cases rest with
  | nil => exact fun h => nomatch h
  | cons v rs =>
    have hr : i8mmTierRank v <= 1 := by cases v <;> first | decide | exact False.elim hv.1
    intro hm; cases hm with
    | head => exact absurd hr (by decide)
    | tail _ h2 => exact absurd (Nat.lt_of_lt_of_le (i8mm_path_head_gt_all v rs hv.2 .dotprod h2) hr) (by decide)

/-- R1-P4 [M]: Mutual exclusion between batched I8MM `core` frames and external `dotprod` fallback
    frames: NO valid call path in the I8MM DAG can simultaneously activate both `.core` and
    `.dotprod` (even when `i8mm_dot_q8_0_l2_single` calls `core` on `m=4` chunks and then calls
    `dotprod` sequentially on the remainder token `m=1`, their stack frames never overlap). -/
theorem i8mm_dag_core_and_dotprod_exclusive (p : List I8mmTier) (hv : i8mmValidPath p) :
    ¬ (.core ∈ p /\ .dotprod ∈ p) := by
  induction p with
  | nil => exact fun h => nomatch h.1
  | cons u rest ih =>
    intro h; have hd := h.2
    cases h.1 with
    | head => cases hd with | tail _ h2 => exact i8mm_core_no_dotprod rest hv h2
    | tail _ hc2 =>
      cases hd with
      | head => exact absurd (i8mm_path_head_gt_all .dotprod rest hv .core hc2) (by decide)
      | tail _ hd2 => cases rest with | nil => cases hc2 | cons v rs => exact ih hv.2 (.intro hc2 hd2)

private theorem i8mm_path_stack_bound_core_or_dp (frame : I8mmTier -> Nat) (p : List I8mmTier)
    (hv : i8mmValidPath p) (hleaf : frame .leaf = 0) :
    i8mmPathStack frame p <=
      frame .wrapper + frame .single + max (frame .core + frame .helper) (frame .dotprod) := by
  let B : I8mmTier -> Nat := fun u => match u with
    | .leaf => 0 | .helper => frame .helper | .dotprod => frame .dotprod | .core => frame .core + frame .helper
    | .single => frame .single + max (frame .core + frame .helper) (frame .dotprod)
    | .wrapper => frame .wrapper + frame .single + max (frame .core + frame .helper) (frame .dotprod)
  have key : forall u rest, i8mmValidPath (u :: rest) -> i8mmPathStack frame (u :: rest) <= B u := by
    intro u rest; induction rest generalizing u with
    | nil => intro _; cases u <;> simp only [i8mmPathStack, B] <;> omega
    | cons v rs ih =>
      intro h; have := ih v h.2
      cases u <;> cases v <;> first | exact False.elim h.1 | (simp only [i8mmPathStack, B] at this |-; omega)
  cases p with
  | nil => exact Nat.zero_le _
  | cons u rest => have := key u rest hv; cases u <;> simp only [B] at this <;> omega

/-- R1-P3 [M]: Complete call-chain stack ceiling theorem matching `check-su-file` + `count-asm-stack-bad`
    in `tests/ml_mobile/test_kernel_builds.aln` across BOTH I8MM core paths AND external DotProd
    fallback paths: `check-su-file` directly enforces `maxCore + nonCore <= 8,192` AND `nonCore <= 4,096`
    on `ampk_tier_i8mm.su`, plus `dotprod <= 4,096` on `ampk_tier_dotprod.su`, so `wrap + single + dotprod
    <= 4,096 + 4,096 = 8,192` holds unconditionally and EVERY valid call path `p` uses `<= 8,192 B`. -/
theorem i8mm_dag_call_chain_stack_bound (frame : I8mmTier -> Nat) (maxCore : Nat)
    (hleaf : frame .leaf = 0)
    (hcore : frame .core <= maxCore)
    (hcoreChain : maxCore + frame .wrapper + frame .single + frame .helper <= 8192)
    (hdpChain : frame .dotprod + frame .wrapper + frame .single <= 8192)
    (p : List I8mmTier) (hv : i8mmValidPath p) :
    i8mmPathStack frame p <= 8192 := by
  have := i8mm_path_stack_bound_core_or_dp frame p hv hleaf; omega

/-- Saturating stack-probe subtraction matching `matmul_probe_sp` in `ext/ml_mobile/ampk_ops_text.c`. -/
def matmulProbeSp (sp reserve : Nat) : Nat :=
  if reserve < sp then sp - reserve else 0

/-- R1-P5 [M]: Underflow-free soundness and monotonicity of `matmul_probe_sp` with
    `reserve = AMPK_BATCH_KERNEL_STACK_BOUND = 8,192`: `matmulProbeSp` never wraps around 0,
    satisfies `probeSp(lo) <= lo`, and guarantees reported depth `hi - probeSp(lo)` covers the
    caller depth `hi - lo` plus `min(lo, 8192)` bytes of batched leaf stack. -/
theorem matmul_probe_sp_saturating_sound (hi lo : Nat) (hle : lo <= hi) :
    matmulProbeSp lo 8192 <= lo /\
    matmulProbeSp lo 8192 <= hi /\
    hi - matmulProbeSp lo 8192 = (hi - lo) + min lo 8192 := by
  unfold matmulProbeSp
  split <;> omega

/-- Strict earliest-index argmax step on two candidate indices. -/
def pickBest (logits : Nat -> Int) (b i : Nat) : Nat :=
  if logits b < logits i then i else b

/-- Pure recursive model of masked single-pass greedy argmax (`sample_greedy` in
    `ext/ml_mobile/ampk_sample.c:46-105`, temperature == 0.0) over finite post-penalty effective
    scores `logits : Nat -> Int` (equal to raw logits when `repetition_penalty == 1.0`, or adjusted
    scores after line 90) with optional mask `allow : Nat -> Bool` and strict earliest-index
    tie-breaking. Returns `none` iff no token `< n` is allowed. -/
def maskedArgmaxLoop (logits : Nat -> Int) (allow : Nat -> Bool) (n i : Nat) (best : Option Nat) : Option Nat :=
  if i >= n then best
  else
    let best' :=
      if allow i then
        match best with
        | none => some i
        | some b => some (pickBest logits b i)
      else best
    maskedArgmaxLoop logits allow n (i + 1) best'
termination_by n - i

def maskedArgmax (logits : Nat -> Int) (allow : Nat -> Bool) (n : Nat) : Option Nat :=
  maskedArgmaxLoop logits allow n 0 none

private theorem upto_succ {P : Nat -> Prop} {i : Nat} (h1 : forall j, j < i -> P j) (h2 : P i) :
    forall j, j < i + 1 -> P j := fun j hj =>
  (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (h1 j) fun e => by subst e; exact h2

private theorem maskedArgmaxLoop_spec (logits : Nat -> Int) (allow : Nat -> Bool) (n i : Nat)
    (best : Option Nat) (hi : i <= n)
    (hinv : match best with
      | none => forall j, j < i -> allow j = false
      | some b => b < i /\ allow b = true /\
          (forall j, j < i -> allow j = true -> logits j <= logits b) /\
          (forall j, j < i -> allow j = true -> logits j = logits b -> b <= j)) :
    match maskedArgmaxLoop logits allow n i best with
    | none => forall j, j < n -> allow j = false
    | some r => r < n /\ allow r = true /\
        (forall j, j < n -> allow j = true -> logits j <= logits r) /\
        (forall j, j < n -> allow j = true -> logits j = logits r -> r <= j) := by
  by_cases hge : i >= n
  . have hin : i = n := by omega
    subst hin; rw [maskedArgmaxLoop.eq_def]; simp only [hge, reduceIte]; exact hinv
  . rw [maskedArgmaxLoop.eq_def]; simp only [hge, reduceIte]
    apply maskedArgmaxLoop_spec logits allow n (i + 1) _ (by omega)
    cases hal : allow i
    . simp only [Bool.false_eq_true, reduceIte]
      cases best with
      | none => exact upto_succ hinv hal
      | some b =>
        exact .intro (by have := hinv.1; omega) (.intro hinv.2.1 (.intro (upto_succ hinv.2.2.1 fun haj => by
          rw [hal] at haj; cases haj) (upto_succ hinv.2.2.2 fun haj => by rw [hal] at haj; cases haj)))
    . simp only [reduceIte]
      cases best with
      | none =>
        exact .intro (by omega) (.intro hal (.intro (upto_succ (fun j h haj => by rw [hinv j h] at haj; cases haj)
          fun _ => Int.le_refl _) (upto_succ (fun j h haj => by rw [hinv j h] at haj; cases haj)
          fun _ _ => Nat.le_refl _)))
      | some b =>
        unfold pickBest
        by_cases hgt : logits b < logits i <;> simp only [hgt, reduceIte]
        . exact .intro (by omega) (.intro hal (.intro (upto_succ (fun j h haj => by have := hinv.2.2.1 j h haj; omega)
            fun _ => Int.le_refl _) (upto_succ (fun j h haj _ => by have := hinv.2.2.1 j h haj; omega)
            fun _ _ => Nat.le_refl _)))
        . exact .intro (by have := hinv.1; omega) (.intro hinv.2.1 (.intro (upto_succ hinv.2.2.1 fun _ => by omega)
            (upto_succ hinv.2.2.2 fun _ _ => by have := hinv.1; omega)))
termination_by n - i

/-- R1-P6 [M]: Masked single-pass `sample_greedy` optimality and earliest-index
    tie-breaking (`ext/ml_mobile/ampk_sample.c:46-105`) over finite post-penalty effective scores
    `logits` (raw logits when `repetition_penalty == 1.0`, or post-penalty adjusted scores): skips
    all disallowed tokens (`allow j = false`), and whenever any token `k < n` is allowed returns
    `some r` with `r < n`, `allow r = true`, `forall j < n, allow j = true -> logits j <= logits r`,
    and earliest-index tiebreak. -/
theorem greedy_masked_argmax_optimal_and_tiebreak (logits : Nat -> Int) (allow : Nat -> Bool)
    (n k : Nat) (hk : k < n) (hak : allow k = true) :
    exists r, maskedArgmax logits allow n = some r /\
      r < n /\ allow r = true /\
      (forall j, j < n -> allow j = true -> logits j <= logits r) /\
      (forall j, j < n -> allow j = true -> logits j = logits r -> r <= j) := by

  have hspec := maskedArgmaxLoop_spec logits allow n 0 none (by omega) (fun j hj => by omega)
  unfold maskedArgmax
  cases hm : maskedArgmaxLoop logits allow n 0 none <;> rw [hm] at hspec
  . rw [hspec k hk] at hak; cases hak
  . exact .intro _ (.intro rfl hspec)

/-- Unmasked 4-wide block + scalar tail argmax model matching the NEON 4-wide `vmaxvq_f32` fast
    path structure in `ext/ml_mobile/ampk_sample.c:49-75` (used when `!mask && rp == 1.0` on finite
    logits): selects the earliest max within each 4-lane block and updates the running `best` across
    blocks, then finishes `< 4` tail elements. -/
def block4Best (logits : Nat -> Int) (i : Nat) : Nat :=
  pickBest logits (pickBest logits (pickBest logits i (i + 1)) (i + 2)) (i + 3)

def greedyChunk4Blocks (logits : Nat -> Int) (n i best : Nat) : Nat :=
  if i + 4 <= n then
    let blkBest := block4Best logits i
    greedyChunk4Blocks logits n (i + 4) (pickBest logits best blkBest)
  else
    (maskedArgmaxLoop logits (fun _ => true) n i (some best)).getD best
termination_by n - i

def greedyChunk4 (logits : Nat -> Int) (n : Nat) : Nat :=
  if n <= 1 then 0 else greedyChunk4Blocks logits n 0 0

private theorem pickBest_assoc (logits : Nat -> Int) (a b c : Nat) :
    pickBest logits (pickBest logits a b) c = pickBest logits a (pickBest logits b c) := by
  unfold pickBest
  by_cases h1 : logits a < logits b <;> by_cases h2 : logits b < logits c <;> by_cases h3 : logits a < logits c <;>
    simp only [h1, h2, h3, reduceIte] <;> omega

private theorem maskedLoop_all_step (logits : Nat -> Int) (n i best : Nat) (hlt : i < n) :
    maskedArgmaxLoop logits (fun _ => true) n i (some best) =
      maskedArgmaxLoop logits (fun _ => true) n (i + 1) (some (pickBest logits best i)) := by
  rw [maskedArgmaxLoop]; simp only [show Not (i >= n) by omega, reduceIte]

private theorem maskedLoop_all_isSome (logits : Nat -> Int) (n i best : Nat) :
    exists r, maskedArgmaxLoop logits (fun _ => true) n i (some best) = some r := by
  by_cases hge : i >= n
  . rw [maskedArgmaxLoop]; simp only [hge, reduceIte]; exact .intro best rfl
  . rw [maskedLoop_all_step logits n i best (by omega)]
    exact maskedLoop_all_isSome logits n (i + 1) (pickBest logits best i)
termination_by n - i

private theorem greedyChunk4Blocks_eq_scalar (logits : Nat -> Int) (n i best : Nat) :
    some (greedyChunk4Blocks logits n i best) =
      maskedArgmaxLoop logits (fun _ => true) n i (some best) := by
  by_cases h4 : i + 4 <= n
  . rw [greedyChunk4Blocks]; simp only [h4, reduceIte]
    rw [greedyChunk4Blocks_eq_scalar logits n (i + 4) _, maskedLoop_all_step logits n i best (by omega),
      maskedLoop_all_step logits n (i + 1) _ (by omega), maskedLoop_all_step logits n (i + 1 + 1) _ (by omega),
      maskedLoop_all_step logits n (i + 1 + 1 + 1) _ (by omega)]
    simp only [block4Best, pickBest_assoc, Nat.add_assoc, Nat.reduceAdd]
  . rw [greedyChunk4Blocks]; simp only [h4, reduceIte]
    cases maskedLoop_all_isSome logits n i best; rename_i r hr; rw [hr]; rfl
termination_by n - i

/-- R1-P7 [M]: Structural equivalence between 4-wide block + scalar tail argmax (`greedyChunk4`,
    modeling the NEON 4-wide scan structure in `ampk_sample.c:49-75` when `!mask && rp == 1.0`) and
    1-by-1 scalar argmax (`maskedArgmax` with all tokens allowed) on finite effective scores: for
    EVERY `n >= 1` and EVERY `logits : Nat -> Int`,
    `some (greedyChunk4 logits n) = maskedArgmax logits (fun _ => true) n`. -/
theorem greedy_chunk4_equiv_scalar (logits : Nat -> Int) (n : Nat) (hn : 1 <= n) :
    some (greedyChunk4 logits n) = maskedArgmax logits (fun _ => true) n := by
  unfold greedyChunk4 maskedArgmax
  by_cases h1 : n <= 1
  . have hn1 : n = 1 := by omega
    subst hn1; rw [maskedArgmaxLoop]; simp only [show Not (0 >= 1) by decide, reduceIte]; rw [maskedArgmaxLoop]; simp
  . simp only [h1, reduceIte]
    rw [greedyChunk4Blocks_eq_scalar, maskedLoop_all_step logits n 0 0 (by omega),
      show pickBest logits 0 0 = 0 by simp only [pickBest, ite_self], maskedArgmaxLoop]
    simp only [show Not (0 >= n) by omega, reduceIte]

/-- Model of masked finiteness scanning (`ampk_sample.c:87-90`): skips disallowed tokens (`allow k = false`)
    and requires every allowed token (`allow k = true`) to be finite (`finite k = true`). -/
def allAllowedFinite (allow finite : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | k + 1 => allAllowedFinite allow finite k && (if allow k then finite k else true)

/-- R1-P8 [M]: Soundness and completeness of masked finiteness rejection in `sample_greedy`:
    `allAllowedFinite` accepts (`true`) if and only if every **allowed** logit (`i < n` with
    `allow i = true`) is finite, accurately matching `ampk_sample.c:87-90` which skips masked-out tokens. -/
theorem greedy_masked_nan_rejects (allow finite : Nat -> Bool) (n : Nat) :
    allAllowedFinite allow finite n = true <-> (forall i, i < n -> allow i = true -> finite i = true) := by
  induction n with
  | zero => exact .intro (fun _ i h => absurd h (Nat.not_lt_zero i)) fun _ => rfl
  | succ k ih =>
    simp only [allAllowedFinite, Bool.and_eq_true, ih]
    refine .intro (fun h => upto_succ h.1 fun hai => by simp only [hai, reduceIte] at h; exact h.2)
      fun h => .intro (fun i hi hai => h i (by omega) hai) ?_
    cases hak : allow k <;> simp only [Bool.false_eq_true, reduceIte]; exact h k (by omega) hak

end MlMobilePlanProofs
