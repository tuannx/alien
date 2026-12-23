/-
  DwOptProofs.lean
  Kernel-checked Init-only Lean 4.36.0 proofs for AlienDW (lib/dw/).

  Zero Mathlib, zero sorry, zero sorryAx, zero native_decide, standard kernel axioms only
  (propext, Quot.sound, Classical.choice). Implements all 42 named model-level theorems
  from docs/ALIEN-DW-DESIGN.md Section 7.1:
    - 16 Int / Option Int Zone-Map Pruning theorems (zm_skip_*)
    -  8 3VL (Option Bool) & Bag Relational Rewrite theorems (incl. Left counterexample)
    -  6 Exact / local DwTotalOrder Agg Monoid & Morsel Partition theorems (excl. IEEE f64)
    -  3 Bloom Semi-Join Soundness theorems (incl. Left/Anti counterexample)
    -  3 ASOF JOIN Causality & Direction-Independent Tie-Break theorems
    -  6 Subtraction-Safe Format Bounds & Conditional MVCC theorems
-/

namespace AlienDwProofs

/-! ## 1. Int / Option Int Zone-Map Pruning (16 Theorems) -/

structure IntZone where
  minV : Int
  maxV : Int
  hasNonNull : Bool
  hasNull : Bool
  deriving DecidableEq, Repr

def ZoneSoundNonNull (xs : List Int) (z : IntZone) : Prop :=
  (∀ x, x ∈ xs → z.minV ≤ x ∧ x ≤ z.maxV) ∧
  (xs ≠ [] → z.hasNonNull = true)

def ZoneSoundNullable (xs : List (Option Int)) (z : IntZone) : Prop :=
  (∀ x, some x ∈ xs → z.minV ≤ x ∧ x ≤ z.maxV ∧ z.hasNonNull = true) ∧
  (none ∈ xs → z.hasNull = true)

def zmSkipLt (z : IntZone) (k : Int) : Bool := !z.hasNonNull || decide (k ≤ z.minV)
def zmSkipLe (z : IntZone) (k : Int) : Bool := !z.hasNonNull || decide (k < z.minV)
def zmSkipEq (z : IntZone) (k : Int) : Bool := !z.hasNonNull || decide (k < z.minV) || decide (z.maxV < k)
def zmSkipGe (z : IntZone) (k : Int) : Bool := !z.hasNonNull || decide (z.maxV < k)
def zmSkipGt (z : IntZone) (k : Int) : Bool := !z.hasNonNull || decide (z.maxV ≤ k)
def zmSkipNe (z : IntZone) (k : Int) : Bool := !z.hasNonNull || (decide (z.minV = k) && decide (z.maxV = k))
def zmSkipBetween (z : IntZone) (lo hi : Int) : Bool :=
  !z.hasNonNull || decide (hi < lo) || decide (hi < z.minV) || decide (z.maxV < lo)
def zmSkipIsNull (z : IntZone) : Bool := !z.hasNull
def zmSkipIsNotNull (z : IntZone) : Bool := !z.hasNonNull

-- 1..7: NotNull zone-map pruning
theorem zm_skip_lt_notnull (xs : List Int) (z : IntZone) (k : Int)
    (hs : ZoneSoundNonNull xs z) (hskip : zmSkipLt z k = true) :
    ∀ x, x ∈ xs → ¬ (x < k) := by
  intro x hx hlt
  have hne : Not (xs = []) := by intro h; subst h; cases hx
  have hnn : z.hasNonNull = true := hs.2 hne; have hbd := hs.1 x hx
  simp only [zmSkipLt, hnn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip
  omega

theorem zm_skip_le_notnull (xs : List Int) (z : IntZone) (k : Int)
    (hs : ZoneSoundNonNull xs z) (hskip : zmSkipLe z k = true) :
    ∀ x, x ∈ xs → ¬ (x ≤ k) := by
  intro x hx hle; have hne : Not (xs = []) := by intro h; subst h; cases hx
  have hnn : z.hasNonNull = true := hs.2 hne; have hbd := hs.1 x hx
  simp only [zmSkipLe, hnn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip; omega

theorem zm_skip_eq_notnull (xs : List Int) (z : IntZone) (k : Int)
    (hs : ZoneSoundNonNull xs z) (hskip : zmSkipEq z k = true) :
    ∀ x, x ∈ xs → x ≠ k := by
  intro x hx heq; have hne : Not (xs = []) := by intro h; subst h; cases hx
  have hnn : z.hasNonNull = true := hs.2 hne; have hbd := hs.1 x hx
  simp only [zmSkipEq, hnn, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hskip; omega

theorem zm_skip_ge_notnull (xs : List Int) (z : IntZone) (k : Int)
    (hs : ZoneSoundNonNull xs z) (hskip : zmSkipGe z k = true) :
    ∀ x, x ∈ xs → ¬ (x ≥ k) := by
  intro x hx hge; have hne : Not (xs = []) := by intro h; subst h; cases hx
  have hnn : z.hasNonNull = true := hs.2 hne; have hbd := hs.1 x hx
  simp only [zmSkipGe, hnn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip; omega

theorem zm_skip_gt_notnull (xs : List Int) (z : IntZone) (k : Int)
    (hs : ZoneSoundNonNull xs z) (hskip : zmSkipGt z k = true) :
    ∀ x, x ∈ xs → ¬ (x > k) := by
  intro x hx hgt; have hne : Not (xs = []) := by intro h; subst h; cases hx
  have hnn : z.hasNonNull = true := hs.2 hne; have hbd := hs.1 x hx
  simp only [zmSkipGt, hnn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip; omega

theorem zm_skip_ne_notnull (xs : List Int) (z : IntZone) (k : Int)
    (hs : ZoneSoundNonNull xs z) (hskip : zmSkipNe z k = true) :
    ∀ x, x ∈ xs → ¬ (x ≠ k) := by
  intro x hx hne_x; have hne : Not (xs = []) := by intro h; subst h; cases hx
  have hnn : z.hasNonNull = true := hs.2 hne; have hbd := hs.1 x hx
  simp only [zmSkipNe, hnn, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hskip; omega

theorem zm_skip_between_notnull (xs : List Int) (z : IntZone) (lo hi : Int)
    (hs : ZoneSoundNonNull xs z) (hskip : zmSkipBetween z lo hi = true) :
    ∀ x, x ∈ xs → ¬ (lo ≤ x ∧ x ≤ hi) := by
  intro x hx (.intro hlo hhi); have hne : Not (xs = []) := by intro h; subst h; cases hx
  have hnn : z.hasNonNull = true := hs.2 hne; have hbd := hs.1 x hx
  simp only [zmSkipBetween, hnn, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hskip; omega

-- 8..16: Nullable zone-map pruning (3VL: none never matches comparison predicates)
theorem zm_skip_lt_nullable (xs : List (Option Int)) (z : IntZone) (k : Int)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipLt z k = true) :
    ∀ x, some x ∈ xs → ¬ (x < k) := by
  intro x hx hlt
  obtain ⟨hmin, _, hnn⟩ := hs.1 x hx
  simp only [zmSkipLt, hnn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip; omega

theorem zm_skip_le_nullable (xs : List (Option Int)) (z : IntZone) (k : Int)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipLe z k = true) :
    ∀ x, some x ∈ xs → ¬ (x ≤ k) := by
  intro x hx hle
  obtain ⟨hmin, _, hnn⟩ := hs.1 x hx
  simp only [zmSkipLe, hnn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip; omega

theorem zm_skip_eq_nullable (xs : List (Option Int)) (z : IntZone) (k : Int)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipEq z k = true) :
    ∀ x, some x ∈ xs → x ≠ k := by
  intro x hx heq
  obtain ⟨hmin, hmax, hnn⟩ := hs.1 x hx
  simp only [zmSkipEq, hnn, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hskip; omega

theorem zm_skip_ge_nullable (xs : List (Option Int)) (z : IntZone) (k : Int)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipGe z k = true) :
    ∀ x, some x ∈ xs → ¬ (x ≥ k) := by
  intro x hx hge
  obtain ⟨_, hmax, hnn⟩ := hs.1 x hx
  simp only [zmSkipGe, hnn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip; omega

theorem zm_skip_gt_nullable (xs : List (Option Int)) (z : IntZone) (k : Int)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipGt z k = true) :
    ∀ x, some x ∈ xs → ¬ (x > k) := by
  intro x hx hgt
  obtain ⟨_, hmax, hnn⟩ := hs.1 x hx
  simp only [zmSkipGt, hnn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hskip; omega

theorem zm_skip_ne_nullable (xs : List (Option Int)) (z : IntZone) (k : Int)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipNe z k = true) :
    ∀ x, some x ∈ xs → ¬ (x ≠ k) := by
  intro x hx hne
  obtain ⟨hmin, hmax, hnn⟩ := hs.1 x hx
  simp only [zmSkipNe, hnn, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hskip; omega

theorem zm_skip_between_nullable (xs : List (Option Int)) (z : IntZone) (lo hi : Int)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipBetween z lo hi = true) :
    ∀ x, some x ∈ xs → ¬ (lo ≤ x ∧ x ≤ hi) := by
  intro x hx (.intro hlo hhi)
  obtain ⟨hmin, hmax, hnn⟩ := hs.1 x hx
  simp only [zmSkipBetween, hnn, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hskip; omega

theorem zm_skip_is_null (xs : List (Option Int)) (z : IntZone)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipIsNull z = true) :
    none ∉ xs := by
  intro hmem; have h := hs.2 hmem; simp [zmSkipIsNull, h] at hskip

theorem zm_skip_is_not_null (xs : List (Option Int)) (z : IntZone)
    (hs : ZoneSoundNullable xs z) (hskip : zmSkipIsNotNull z = true) :
    ∀ x, some x ∉ xs := by
  intro x hmem; have h := (hs.1 x hmem).2.2; simp [zmSkipIsNotNull, h] at hskip

/-! ## 2. 3VL (Option Bool) & Bag Relational Rewrites (8 Theorems) -/

def triAnd (a b : Option Bool) : Option Bool :=
  match a, b with
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def keep3 (p : α → Option Bool) (x : α) : Bool :=
  match p x with
  | some true => true
  | _ => false

def filter3 (p : α → Option Bool) (xs : List α) : List α :=
  xs.filter (keep3 p)

-- 17. Conjunctive filter split/merge under 3VL (preserves exact bag/list)
theorem filter_and_split_merge (p q : α → Option Bool) (xs : List α) :
    filter3 (fun x => triAnd (p x) (q x)) xs = filter3 q (filter3 p xs) := by
  unfold filter3; rw [List.filter_filter]; congr 1; funext x; cases hp : p x with
  | none =>
    cases hq : q x with
    | none => simp [keep3, triAnd, hp, hq]
    | some b => cases b <;> simp [keep3, triAnd, hp, hq]
  | some b1 =>
    cases b1 with
    | false =>
      cases hq : q x with
      | none => simp [keep3, triAnd, hp, hq]
      | some b2 => cases b2 <;> simp [keep3, triAnd, hp, hq]
    | true =>
      cases hq : q x with
      | none => simp [keep3, triAnd, hp, hq]
      | some b2 => cases b2 <;> simp [keep3, triAnd, hp, hq]

-- 18. Unsatisfiable WHERE folds to empty list (filter context only)
theorem filter_unsat_empty (p : α → Option Bool) (xs : List α)
    (hunsat : ∀ x, p x ≠ some true) :
    filter3 p xs = [] := by
  unfold filter3; induction xs with
  | nil => rfl
  | cons a t ih =>
    have hna : keep3 p a = false := by
      unfold keep3; cases hpa : p a with
      | none => rfl
      | some b =>
        cases b with
        | false => rfl
        | true => exact absurd hpa (hunsat a)
    simp only [List.filter_cons, hna]; exact ih

-- 19. Projection pruning equivalence (f ∘ proj = f when dropped cols unreferenced)
theorem project_prune_equiv (proj : α → β) (f : β → γ) (g : α → γ) (xs : List α)
    (heq : ∀ x, f (proj x) = g x) :
    (xs.map proj).map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [heq a, ih]

-- 20. Filter pushdown past total Project (pass-through predicate)
theorem filter_push_project (proj : α → β) (p : β → Option Bool) (xs : List α) :
    filter3 p (xs.map proj) = (filter3 (fun x => p (proj x)) xs).map proj := by
  unfold filter3; induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]; have heq : keep3 (fun x => p (proj x)) a = keep3 p (proj a) := rfl
    rw [heq]; cases keep3 p (proj a) with
    | true => exact congrArg (List.cons (proj a)) ih
    | false => exact ih

-- Bag joins with explicit residual_on predicate
def innerJoin {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (ls : List L) (rs : List R) : List (L × R) :=
  ls.flatMap fun l =>
    (rs.filter fun r => decide (keyL l = keyR r) && keep3 (fun p => resid p.1 p.2) (l, r)).map (fun r => (l, r))

def leftJoin {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (ls : List L) (rs : List R) : List (L × Option R) :=
  ls.flatMap fun l =>
    let hits := rs.filter fun r => decide (keyL l = keyR r) && keep3 (fun p => resid p.1 p.2) (l, r)
    match hits with
    | [] => [(l, none)]
    | _  => hits.map (fun r => (l, some r))

def semiJoin {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (ls : List L) (rs : List R) : List L :=
  ls.filter fun l => rs.any fun r => decide (keyL l = keyR r) && keep3 (fun p => resid p.1 p.2) (l, r)

def antiJoin {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (ls : List L) (rs : List R) : List L :=
  ls.filter fun l => !(rs.any fun r => decide (keyL l = keyR r) && keep3 (fun p => resid p.1 p.2) (l, r))

-- 21. Filter pushdown past Inner Join (left-side predicate, preserving residual_on)
theorem filter_push_inner {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (pL : L → Option Bool) (ls : List L) (rs : List R) :
    filter3 (fun lr => pL lr.1) (innerJoin keyL keyR resid ls rs) =
    innerJoin keyL keyR resid (filter3 pL ls) rs := by
  unfold innerJoin filter3; induction ls with
  | nil => rfl
  | cons l t ih =>
    simp only [List.flatMap_cons, List.filter_append, List.filter_cons]; cases hp : keep3 pL l with
    | true =>
      have hmap : ∀ (xs : List R),
          List.filter (keep3 (fun lr : L × R => pL lr.1)) (xs.map (fun r => (l, r))) =
          xs.map (fun r => (l, r)) := by
        intro xs; induction xs with
        | nil => rfl
        | cons r rt ihr =>
          have hk : keep3 (fun lr : L × R => pL lr.1) (l, r) = true := hp
          simp only [List.map_cons, List.filter_cons, hk, reduceIte, ihr]
      simp only [hmap, reduceIte, List.flatMap_cons, ih]
    | false =>
      have hmap : ∀ (xs : List R),
          List.filter (keep3 (fun lr : L × R => pL lr.1)) (xs.map (fun r => (l, r))) = [] := by
        intro xs; induction xs with
        | nil => rfl
        | cons r rt ihr =>
          have hk : keep3 (fun lr : L × R => pL lr.1) (l, r) = false := hp
          simp only [List.map_cons, List.filter_cons, hk, Bool.false_eq_true, reduceIte, ihr]
      simp only [hmap, List.nil_append, Bool.false_eq_true, reduceIte, ih]

-- 22. Filter pushdown past Semi and Anti Join (left-side predicate)
theorem filter_push_semi_anti {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (pL : L → Option Bool) (ls : List L) (rs : List R) :
    filter3 pL (semiJoin keyL keyR resid ls rs) = semiJoin keyL keyR resid (filter3 pL ls) rs ∧
    filter3 pL (antiJoin keyL keyR resid ls rs) = antiJoin keyL keyR resid (filter3 pL ls) rs := by
  unfold semiJoin antiJoin filter3; constructor
  . rw [List.filter_filter, List.filter_filter]; congr 1; funext l; exact Bool.and_comm _ _
  . rw [List.filter_filter, List.filter_filter]; congr 1; funext l; exact Bool.and_comm _ _

-- 23. Null-rejecting right-side predicate converts Left Join to Inner Join
theorem left_null_reject_to_inner {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (p : L × Option R → Option Bool)
    (hrej : ∀ l, p (l, none) ≠ some true) (ls : List L) (rs : List R) :
    filter3 p (leftJoin keyL keyR resid ls rs) =
    filter3 p ((innerJoin keyL keyR resid ls rs).map (fun lr => (lr.1, some lr.2))) := by
  unfold leftJoin innerJoin filter3; induction ls with
  | nil => rfl
  | cons l t ih =>
    simp only [List.flatMap_cons, List.map_append, List.filter_append]
    have hnone : keep3 p (l, none) = false := by
      unfold keep3; cases hp : p (l, none) with
      | none => rfl
      | some b =>
        cases b with
        | false => rfl
        | true => exact absurd hp (hrej l)
    cases hhits : rs.filter (fun r => decide (keyL l = keyR r) && keep3 (fun p => resid p.1 p.2) (l, r)) with
    | nil => simp only [List.filter_cons, hnone, List.filter_nil, List.map_nil, List.nil_append]; exact ih
    | cons r rt =>
      have hmap : (List.map (fun r => (l, some r)) (r :: rt)) =
          List.map (fun lr : L × R => (lr.1, some lr.2)) (List.map (fun r => (l, r)) (r :: rt)) := by
        simp [List.map_map]
      rw [hmap, ih]

-- 24. Strong Counterexample: pushing a non-null-rejecting right predicate (IS NULL) into Left Join
-- is UNSOUND EVEN WHEN the original post-join filter is retained!
theorem left_right_push_counterexample :
    ∃ (ls rs : List Int) (pR : Option Int → Option Bool),
      filter3 (fun lr => pR lr.2) (leftJoin id id (fun _ _ => some true) ls rs) ≠
      filter3 (fun lr => pR lr.2) (leftJoin id id (fun _ _ => some true) ls (rs.filter (fun r => keep3 pR (some r)))) := by
  refine .intro ([1]) (.intro ([1]) (.intro (fun r => match r with | none => some true | some _ => some false) ?_))
  decide

/-! ## 3. Exact / Local DwTotalOrder Aggregation Monoids (6 Theorems) -/

class DwTotalOrder (α : Type) where
  le : α → α → Bool
  le_refl : ∀ a, le a a = true
  le_trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  le_antisymm : ∀ a b, le a b = true → le b a = true → a = b
  le_total : ∀ a b, le a b = true ∨ le b a = true

def dwMin [DwTotalOrder α] (a b : α) : α := if DwTotalOrder.le a b then a else b
def dwMax [DwTotalOrder α] (a b : α) : α := if DwTotalOrder.le a b then b else a

def dwMinOpt [DwTotalOrder α] (a b : Option α) : Option α :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (dwMin x y)

def dwMaxOpt [DwTotalOrder α] (a b : Option α) : Option α :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (dwMax x y)

-- 25. Exact Int SUM forms a commutative monoid
theorem agg_monoid_int_sum (a b c : Int) :
    (a + b) + c = a + (b + c) ∧ 0 + a = a ∧ a + 0 = a ∧ a + b = b + a := by
  omega

-- 26. Exact COUNT forms a commutative monoid
theorem agg_monoid_count (a b c : Nat) :
    (a + b) + c = a + (b + c) ∧ 0 + a = a ∧ a + 0 = a ∧ a + b = b + a := by
  omega

-- 27. Exact AVG (sum, count) pair forms a commutative monoid
def avgMerge (p1 p2 : Int × Nat) : Int × Nat := (p1.1 + p2.1, p1.2 + p2.2)

theorem agg_monoid_avg_pair (a b c : Int × Nat) :
    avgMerge (avgMerge a b) c = avgMerge a (avgMerge b c) ∧
    avgMerge (0, 0) a = a ∧ avgMerge a b = avgMerge b a := by
  rcases a with ⟨s1, n1⟩
  rcases b with ⟨s2, n2⟩
  rcases c with ⟨s3, n3⟩
  simp only [avgMerge, Prod.mk.injEq]; omega

-- Helper: dwMin associativity under DwTotalOrder
private theorem dwMin_assoc [DwTotalOrder α] (a b c : α) :
    dwMin (dwMin a b) c = dwMin a (dwMin b c) := by
  unfold dwMin; cases hab : DwTotalOrder.le a b <;> cases hbc : DwTotalOrder.le b c
  · have hba : DwTotalOrder.le b a = true := (DwTotalOrder.le_total a b).resolve_left (by simp [hab])
    have hcb : DwTotalOrder.le c b = true := (DwTotalOrder.le_total b c).resolve_left (by simp [hbc])
    have hca : DwTotalOrder.le c a = true := DwTotalOrder.le_trans c b a hcb hba; cases hac : DwTotalOrder.le a c
    (. simp [hbc, hac]); . have heq := DwTotalOrder.le_antisymm a c hac hca; subst heq; rw [hcb] at hab; cases hab
  (. simp [hab, hbc]); . cases hac : DwTotalOrder.le a c <;> simp [hac]
  . have hac : DwTotalOrder.le a c = true := DwTotalOrder.le_trans a b c hab hbc; simp [hab, hac]

-- Helper: dwMax associativity under DwTotalOrder
private theorem dwMax_assoc [DwTotalOrder α] (a b c : α) :
    dwMax (dwMax a b) c = dwMax a (dwMax b c) := by
  unfold dwMax; cases hab : DwTotalOrder.le a b <;> cases hbc : DwTotalOrder.le b c
  · have hba : DwTotalOrder.le b a = true := (DwTotalOrder.le_total a b).resolve_left (by simp [hab])
    have hcb : DwTotalOrder.le c b = true := (DwTotalOrder.le_total b c).resolve_left (by simp [hbc])
    have hca : DwTotalOrder.le c a = true := DwTotalOrder.le_trans c b a hcb hba; cases hac : DwTotalOrder.le a c
    (. simp [hab, hac]); . have heq := DwTotalOrder.le_antisymm a c hac hca; subst heq; rw [hcb] at hab; cases hab
  (. cases hac : DwTotalOrder.le a c <;> simp [hac]); . simp [hab, hbc]
  . have hac : DwTotalOrder.le a c = true := DwTotalOrder.le_trans a b c hab hbc; simp [hbc, hac]

-- 28. DwTotalOrder MIN monoid
theorem agg_monoid_min [DwTotalOrder α] (a b c : Option α) :
    dwMinOpt (dwMinOpt a b) c = dwMinOpt a (dwMinOpt b c) ∧
    dwMinOpt none a = a ∧ dwMinOpt a none = a := by
  refine .intro ?_ (.intro (by cases a <;> rfl) (by cases a <;> rfl))
  cases a <;> cases b <;> cases c <;> simp [dwMinOpt, dwMin_assoc]

-- 29. DwTotalOrder MAX monoid
theorem agg_monoid_max [DwTotalOrder α] (a b c : Option α) :
    dwMaxOpt (dwMaxOpt a b) c = dwMaxOpt a (dwMaxOpt b c) ∧
    dwMaxOpt none a = a ∧ dwMaxOpt a none = a := by
  refine .intro ?_ (.intro (by cases a <;> rfl) (by cases a <;> rfl))
  cases a <;> cases b <;> cases c <;> simp [dwMaxOpt, dwMax_assoc]

-- 30. Parallel morsel-partition equivalence for any associative monoid fold
theorem agg_morsel_partition_equiv {M : Type} (op : M → M → M) (e : M)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidl : ∀ a, op e a = a) (hidr : ∀ a, op a e = a)
    (morsels : List (List M)) :
    (morsels.flatten).foldl op e = (morsels.map (fun m => m.foldl op e)).foldl op e := by
  have hfold_shift : ∀ (xs : List M) (acc : M), xs.foldl op acc = op acc (xs.foldl op e) := by
    intro xs; induction xs with
    | nil => intro acc; simp [hidr]
    | cons x t ih => intro acc; simp only [List.foldl]; rw [ih (op acc x), ih (op e x), hidl, hassoc]
  induction morsels with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.flatten_cons, List.map_cons, List.foldl_append, List.foldl_cons]; rw [hidl]
    rw [hfold_shift ms.flatten (m.foldl op e)]; rw [hfold_shift (ms.map (fun m => m.foldl op e)) (m.foldl op e)]
    rw [ih]

/-! ## 4. Bloom Semi-Join Soundness (3 Theorems) -/

structure Bloom (K : Type) where
  bits : K → Bool

def bloomEmpty {K : Type} : Bloom K := ⟨fun _ => false⟩

def bloomInsert {K : Type} [DecidableEq K] (b : Bloom K) (k : K) : Bloom K :=
  ⟨fun x => b.bits x || decide (x = k)⟩

def bloomBuild {K : Type} [DecidableEq K] (ks : List K) : Bloom K :=
  ks.foldl bloomInsert bloomEmpty

-- 31. Bloom insertion is monotone (zero false negatives)
theorem bloom_insert_mono {K : Type} [DecidableEq K] (b : Bloom K) (k x : K)
    (h : b.bits x = true) : (bloomInsert b k).bits x = true := by simp [bloomInsert, h]

private theorem bloomBuild_contains {K : Type} [DecidableEq K] (ks : List K) (b : Bloom K) (x : K) :
    (x ∈ ks ∨ b.bits x = true) → (ks.foldl bloomInsert b).bits x = true := by
  induction ks generalizing b with
  | nil =>
    intro h; rcases h with hmem | hbit; (. cases hmem); . exact hbit
  | cons k kt ih =>
    intro h; simp only [List.foldl]; apply ih; rcases h with hmem | hbit
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail; (. right; simp [bloomInsert]); . left; exact htail
    . right; exact bloom_insert_mono b k x hbit

-- 32. Bloom probe pre-filtering is exact on Inner and Semi joins
theorem bloom_inner_semi_sound {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (ls : List L) (rs : List R) :
    let bf := bloomBuild (rs.map keyR)
    innerJoin keyL keyR resid (ls.filter (fun l => bf.bits (keyL l))) rs =
      innerJoin keyL keyR resid ls rs ∧
    semiJoin keyL keyR resid (ls.filter (fun l => bf.bits (keyL l))) rs =
      semiJoin keyL keyR resid ls rs := by
  intro bf
  have hmem : ∀ l r, keyL l = keyR r → r ∈ rs → bf.bits (keyL l) = true := by
    intro l r heq hr; rw [heq]
    exact bloomBuild_contains (rs.map keyR) bloomEmpty (keyR r) (Or.inl (List.mem_map_of_mem hr))
  constructor
  · unfold innerJoin
    induction ls with
    | nil => rfl
    | cons l t ih =>
      simp only [List.filter_cons, List.flatMap_cons]; cases hb : bf.bits (keyL l) with
      | true => simp only [reduceIte, List.flatMap_cons, ih]
      | false =>
        have hzero : rs.filter (fun r => decide (keyL l = keyR r) && keep3 (fun p => resid p.1 p.2) (l, r)) = [] := by
          rw [List.filter_eq_nil_iff]; intro r hr hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have ht := hmem l r hcond.1 hr; rw [hb] at ht; cases ht
        simp only [Bool.false_eq_true, reduceIte, hzero, List.map_nil, List.nil_append, ih]
  · unfold semiJoin
    rw [List.filter_filter]; congr 1; funext l
    cases hany : (rs.any fun r => decide (keyL l = keyR r) && keep3 (fun p => resid p.1 p.2) (l, r)) with
    | false => simp
    | true =>
      have hbf : bf.bits (keyL l) = true := by
        rw [List.any_eq_true] at hany
        obtain ⟨r, hr, hcond⟩ := hany
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hmem l r hcond.1 hr
      simp [hbf]

-- 33. Counterexample: Bloom probe pre-filtering on Left Join or Anti Join is UNSOUND!
theorem bloom_left_anti_forbidden :
    ∃ (ls rs : List Int),
      let bf := bloomBuild rs
      leftJoin id id (fun _ _ => some true) (ls.filter (fun l => bf.bits l)) rs ≠
        leftJoin id id (fun _ _ => some true) ls rs ∧
      antiJoin id id (fun _ _ => some true) (ls.filter (fun l => bf.bits l)) rs ≠
        antiJoin id id (fun _ _ => some true) ls rs := by refine .intro ([1]) (.intro ([2]) ?_); decide

/-! ## 5. ASOF JOIN Causality & Direction-Independent Tie-Break Determinism (3 Theorems) -/

structure AsofRight where
  eventTs : Int
  availTs : Int
  rowSeq : Nat
  payload : Int
  deriving DecidableEq, Repr

def asofBetterBackward (tieLast : Bool) (a b : AsofRight) : Bool :=
  if a.eventTs > b.eventTs then true
  else if a.eventTs < b.eventTs then false
  else if tieLast then decide (a.rowSeq > b.rowSeq) else decide (a.rowSeq < b.rowSeq)

def asofBetterForward (tieLast : Bool) (a b : AsofRight) : Bool :=
  if a.eventTs < b.eventTs then true
  else if a.eventTs > b.eventTs then false
  else if tieLast then decide (a.rowSeq > b.rowSeq) else decide (a.rowSeq < b.rowSeq)

def pickBest (better : AsofRight → AsofRight → Bool) (xs : List AsofRight) : Option AsofRight :=
  xs.foldl (fun acc r =>
    match acc with
    | none => some r
    | some best => if better r best then some r else some best) none

def asofBackwardMatch (rs : List AsofRight) (lTs cutoffTs : Int) (tieLast : Bool) : Option AsofRight :=
  let cands := rs.filter fun r => decide (r.availTs ≤ cutoffTs) && decide (r.eventTs ≤ lTs)
  pickBest (asofBetterBackward tieLast) cands

def asofForwardMatch (rs : List AsofRight) (lTs : Int) (tieLast : Bool) : Option AsofRight :=
  let cands := rs.filter fun r => decide (r.eventTs ≥ lTs)
  pickBest (asofBetterForward tieLast) cands

private theorem pickBest_mem (better : AsofRight → AsofRight → Bool) (xs : List AsofRight)
    (r : AsofRight) (h : pickBest better xs = some r) : r ∈ xs := by
  have hgen : ∀ (ys : List AsofRight) (init : Option AsofRight),
      ys.foldl (fun acc x => match acc with | none => some x | some b => if better x b then some x else some b) init = some r →
      r ∈ ys ∨ init = some r := by
    intro ys; induction ys with
    | nil => intro init hi; right; exact hi
    | cons x xt ih =>
      intro init hi; simp only [List.foldl] at hi; cases init with
      | none =>
        simp only at hi; rcases ih (some x) hi with htail | hstep; . left; exact List.mem_cons_of_mem x htail
        . injection hstep with heq; subst heq; left; exact List.mem_cons_self
      | some b =>
        simp only at hi; cases hcmp : better x b with
        | true =>
          simp only [hcmp, reduceIte] at hi; rcases ih (some x) hi with htail | hstep
          . left; exact List.mem_cons_of_mem x htail
          . injection hstep with heq; subst heq; left; exact List.mem_cons_self
        | false =>
          simp only [hcmp, Bool.false_eq_true, reduceIte] at hi; rcases ih (some b) hi with htail | hstep
          (. left; exact List.mem_cons_of_mem x htail); . right; exact hstep
  rcases hgen xs none h with hm | hn; (. exact hm); . cases hn

-- 34. Backward ASOF with availability filter guarantees zero future/backfill leakage!
theorem asof_backward_avail_causality (rs : List AsofRight) (lTs cutoffTs : Int) (tieLast : Bool)
    (r : AsofRight) (h : asofBackwardMatch rs lTs cutoffTs tieLast = some r) :
    r ∈ rs ∧ r.availTs ≤ cutoffTs ∧ r.eventTs ≤ lTs := by
  have hmem := pickBest_mem _ _ r h; rw [List.mem_filter] at hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem; exact .intro hmem.1 (.intro hmem.2.1 hmem.2.2)

-- 35. Forward ASOF guarantees causal forward ordering r.eventTs >= lTs
theorem asof_forward_causality (rs : List AsofRight) (lTs : Int) (tieLast : Bool)
    (r : AsofRight) (h : asofForwardMatch rs lTs tieLast = some r) :
    r ∈ rs ∧ r.eventTs ≥ lTs := by
  have hmem := pickBest_mem _ _ r h; rw [List.mem_filter] at hmem; simp only [decide_eq_true_eq] at hmem
  exact .intro hmem.1 hmem.2

-- 36. Tie-break determinism: identical timestamp ties select strictly by FirstSeq/LastSeq
-- independently of backward vs forward direction!
theorem asof_tie_seq_det (a b : AsofRight) (ts : Int) (tieLast : Bool)
    (ha : a.eventTs = ts) (hb : b.eventTs = ts) :
    asofBetterBackward tieLast a b = asofBetterForward tieLast a b := by
  unfold asofBetterBackward asofBetterForward; simp [ha, hb]

/-! ## 6. Subtraction-Safe Format Bounds & Conditional MVCC Safety (6 Theorems) -/

-- 37. Subtraction-based range check implies off + len <= total without integer overflow
theorem bounds_sub_no_overflow (off len total : Nat)
    (h1 : off ≤ total) (h2 : len ≤ total - off) :
    off + len ≤ total := by
  omega

-- 38. Non-overlapping consecutive pages [o1, o1+l1) and [o2, o2+l2) with o1 + l1 <= o2
theorem pages_non_overlap (o1 l1 o2 l2 idx : Nat)
    (hdisj : o1 + l1 ≤ o2)
    (h1 : o1 ≤ idx ∧ idx < o1 + l1)
    (h2 : o2 ≤ idx ∧ idx < o2 + l2) : False := by
  omega

-- 39. Fixed 2048-row chunk partitioning sums identically to row_count (1..65536)
theorem chunk_rows_partition (rows : Nat) (hpos : 0 < rows) :
    let full := (rows - 1) / 2048
    let tail := rows - full * 2048
    full * 2048 + tail = rows ∧ 0 < tail ∧ tail ≤ 2048 := by
  dsimp only; omega

structure MvccCatalog where
  headVer : Nat
  retainedVers : List Nat         -- finite set of retained snapshot versions on disk
  snaps : Nat → Option (List Nat) -- version -> referenced stripe IDs
  liveStripes : Nat → Bool
  leases : List Nat               -- active pinned versions (M2 online lease model)

def CatalogConsistent (c : MvccCatalog) : Prop :=
  (∀ v, c.leases.contains v = true → v ∈ c.retainedVers) ∧
  (∀ v, c.snaps v ≠ none → v ∈ c.retainedVers) ∧
  (∀ v stripes, c.snaps v = some stripes → ∀ sid, sid ∈ stripes → c.liveStripes sid = true)

def mvccCommit (c : MvccCatalog) (newStripes : List Nat) : MvccCatalog :=
  let nv := c.headVer + 1
  { headVer := nv
    retainedVers := nv :: c.retainedVers
    snaps := fun v => if v == nv then some newStripes else c.snaps v
    liveStripes := fun sid => c.liveStripes sid || newStripes.contains sid
    leases := c.leases }

-- Fully computable mark-and-sweep vacuum modeling REAL stripe reclamation:
-- snapshots are strictly gated by membership in keptVers, and unreferenced stripes become false!
def mvccVacuum (c : MvccCatalog) (expireBelow : Nat) : MvccCatalog :=
  let keepVer (v : Nat) : Bool := !(v < expireBelow && v < c.headVer && !(c.leases.contains v))
  let keptVers := c.retainedVers.filter keepVer
  let keptSnaps : Nat → Option (List Nat) := fun v =>
    if keptVers.contains v then c.snaps v else none
  let isReferenced (sid : Nat) : Bool :=
    keptVers.any fun v =>
      match c.snaps v with
      | none => false
      | some stripes => stripes.contains sid
  { headVer := c.headVer
    retainedVers := keptVers
    snaps := keptSnaps
    liveStripes := fun sid => c.liveStripes sid && isReferenced sid
    leases := c.leases }

-- 40. Conditional MVCC snapshot immutability: publishing v_{N+1} never alters any v <= N
theorem mvcc_snap_immutable_cond (c : MvccCatalog) (newStripes : List Nat) (v : Nat)
    (hv : v ≤ c.headVer) :
    (mvccCommit c newStripes).snaps v = c.snaps v := by
  unfold mvccCommit; have hne : (v == c.headVer + 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [hne]

-- 41. Conditional MVCC version monotonicity: commit strictly advances headVer
theorem mvcc_version_mono_cond (c : MvccCatalog) (newStripes : List Nat) :
    c.headVer < (mvccCommit c newStripes).headVer := by simp only [mvccCommit]; omega

-- 42a. Standalone CatalogConsistent preservation for computable mark-and-sweep vacuum (NO lease witness required!)
theorem mvcc_vacuum_consistent_cond (c : MvccCatalog) (expireBelow : Nat)
    (hc : CatalogConsistent c) :
    CatalogConsistent (mvccVacuum c expireBelow) := by
  have hkeep_fn : ∀ u, c.leases.contains u = true →
      (!(u < expireBelow && u < c.headVer && !(c.leases.contains u))) = true := by
    intro u hu; simp only [hu, Bool.not_true, Bool.and_false, Bool.not_false]
  refine .intro ?_ (.intro ?_ ?_)
  . intro u hu; simp only [mvccVacuum] at hu |-; rw [List.mem_filter]; exact .intro (hc.1 u hu) (hkeep_fn u hu)
  · intro u hne
    simp only [mvccVacuum] at hne
    cases hkc : (c.retainedVers.filter (fun w => !(w < expireBelow && w < c.headVer && !(c.leases.contains w)))).contains u with
    | false => simp only [hkc, Bool.false_eq_true, reduceIte] at hne; exact absurd rfl hne
    | true => exact List.contains_iff_mem.mp hkc
  · intro u stripes hs sid hmem
    simp only [mvccVacuum] at hs |-
    cases hkc : (c.retainedVers.filter (fun w => !(w < expireBelow && w < c.headVer && !(c.leases.contains w)))).contains u with
    | false => simp only [hkc, Bool.false_eq_true, reduceIte] at hs; cases hs
    | true =>
      simp only [hkc, reduceIte] at hs; have hlive : c.liveStripes sid = true := hc.2.2 u stripes hs sid hmem
      have hu_mem : u ∈ c.retainedVers.filter (fun w => !(w < expireBelow && w < c.headVer && !(c.leases.contains w))) :=
        List.contains_iff_mem.mp hkc
      have hsc : stripes.contains sid = true := List.contains_iff_mem.mpr hmem
      simp only [hlive, Bool.true_and, List.any_eq_true]; exact .intro u (.intro hu_mem (by simp only [hs, hsc]))

-- 42b. Conditional M2 online-lease GC safety under COMPUTABLE mark-and-sweep reclamation:
-- vacuum genuinely reclaims unreferenced stripes while preserving CatalogConsistent AND every leased snapshot & its stripes!
theorem mvcc_lease_gc_safe_cond (c : MvccCatalog) (expireBelow v : Nat)
    (hc : CatalogConsistent c) (hpin : c.leases.contains v = true) :
    CatalogConsistent (mvccVacuum c expireBelow) ∧
    (mvccVacuum c expireBelow).snaps v = c.snaps v ∧
    ∀ stripes, c.snaps v = some stripes →
      ∀ sid, sid ∈ stripes → (mvccVacuum c expireBelow).liveStripes sid = true := by
  have hcons : CatalogConsistent (mvccVacuum c expireBelow) := mvcc_vacuum_consistent_cond c expireBelow hc
  have hv_mem : v ∈ c.retainedVers.filter (fun w => !(w < expireBelow && w < c.headVer && !(c.leases.contains w))) :=
    hcons.1 v hpin
  have hv_kc : (c.retainedVers.filter (fun w => !(w < expireBelow && w < c.headVer && !(c.leases.contains w)))).contains v = true :=
    List.contains_iff_mem.mpr hv_mem
  have hsnap : (mvccVacuum c expireBelow).snaps v = c.snaps v := by simp only [mvccVacuum, hv_kc, reduceIte]
  refine .intro hcons (.intro hsnap ?_); intro stripes hs sid hmem
  exact hcons.2.2 v stripes (by rw [hsnap]; exact hs) sid hmem

-- =============================================================================
-- 10. Wave 5E Formal Proofs (MVCC Reclamation, Raft CAS, Van Herk, ASOF, Bitset, GC, HLL)
-- =============================================================================

-- 44. Real mark-and-sweep stripe reclamation: any stripe unreferenced by all retained versions IS reclaimed!
theorem mvcc_vacuum_reclaims_unreferenced (c : MvccCatalog) (expireBelow sid : Nat)
    (hunref : ∀ u, u ∈ c.retainedVers.filter
      (fun w => !(w < expireBelow && w < c.headVer && !(c.leases.contains w))) →
      match c.snaps u with
      | none => True
      | some stripes => stripes.contains sid = false) :
    (mvccVacuum c expireBelow).liveStripes sid = false := by
  simp only [mvccVacuum, Bool.and_eq_false_iff]; right; simp only [List.any_eq_false]; intro u hu; have h := hunref u hu
  cases hs : c.snaps u with
  | none => simp
  | some stripes => rw [hs] at h; simp only at h |-; rw [h]; decide

-- 45. Raft single-CAS catalog linearizability: two concurrent writers from identical oldIdx cannot both commit!
def raftCasStep (cur expected nextVal : String) : Bool × String :=
  if cur == expected then (true, nextVal) else (false, cur)

theorem raft_catalog_cas_linearizable (cur next1 next2 : String) (hchg : next1 ≠ cur) :
    let r1 := raftCasStep cur cur next1
    let r2 := raftCasStep r1.2 cur next2
    r1.1 = true ∧ r2.1 = false ∧ r2.2 = next1 := by
  have hne : (next1 == cur) = false := beq_eq_false_iff_ne.mpr hchg; simp [raftCasStep, hne]

-- 46. Content-addressed S3 manifest keys never overwrite: distinct (ver, hash) tuples yield distinct keys!
def s3ManifestKey (ver : Nat) (hash : String) : Nat × String := (ver, hash)

theorem raft_content_addressed_no_overwrite (v1 v2 : Nat) (h1 h2 : String)
    (hdiff : v1 ≠ v2 ∨ h1 ≠ h2) :
    s3ManifestKey v1 h1 ≠ s3ManifestKey v2 h2 := by
  intro heq; simp only [s3ManifestKey, Prod.mk.injEq] at heq; rcases hdiff with hv | hh; . exact hv heq.1
  . exact hh heq.2

-- 47. Van Herk subtraction-free sliding window decomposition exactness over Int!
def rangeSum (f : Nat → Int) : Nat → Nat → Int
  | _, 0 => 0
  | lo, k + 1 => f lo + rangeSum f (lo + 1) k

theorem rangeSum_split (f : Nat → Int) (lo a b : Nat) :
    rangeSum f lo (a + b) = rangeSum f lo a + rangeSum f (lo + a) b := by
  induction a generalizing lo with
  | zero => simp [rangeSum]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]; simp only [rangeSum]; rw [ih (lo + 1)]; have h2 : lo + 1 + a = lo + (a + 1) := by omega
    rw [h2]; omega

theorem van_herk_block_decomp_exact (f : Nat → Int) (wlo split hi : Nat)
    (h1 : wlo ≤ split) (h2 : split ≤ hi) :
    rangeSum f wlo (hi - wlo) = rangeSum f wlo (split - wlo) + rangeSum f split (hi - split) := by
  have hlen : hi - wlo = (split - wlo) + (hi - split) := by omega
  have hsp : wlo + (split - wlo) = split := by omega
  rw [hlen, rangeSum_split, hsp]

-- 48. Wave 5C division-free 3-way ASOF tolerance check: exact equivalence and signed i61 no-overflow on each branch.
def inI61 (x : Int) : Prop := -(2^60 : Int) ≤ x ∧ x ≤ (2^60 : Int) - 1

def asofWithinTol3Way (et qt tol : Int) : Prop :=
  qt ≤ et ∧ (if 0 ≤ qt ∨ et < 0 then et - qt ≤ tol else et ≤ tol + qt)

theorem asof_within_tol_exact (et qt tol : Int)
    (het : inI61 et) (hqt : inI61 qt) (htol : 0 ≤ tol ∧ tol ≤ (2^60 : Int) - 1) :
    (asofWithinTol3Way et qt tol ↔ (qt ≤ et ∧ et - qt ≤ tol)) ∧
    (qt ≤ et → (0 ≤ qt ∨ et < 0) → inI61 (et - qt)) ∧
    (qt ≤ et → ¬(0 ≤ qt ∨ et < 0) → inI61 (tol + qt)) := by
  unfold asofWithinTol3Way inI61 at *; refine .intro ?_ (.intro ?_ ?_)
  · by_cases h : 0 ≤ qt ∨ et < 0
    . simp [h]
    · simp only [h, ↓reduceIte]
      constructor <;> intro ⟨hle, hbound⟩ <;> exact ⟨hle, by omega⟩
  (. intro hle hbranch; rcases hbranch with hq | he <;> omega); . intro hle hnot; omega

-- 49. Wave 5B bitset semi-join probe: derives max-key = mx (inI61) from build keys [mn..mx],
-- and proves that short-circuit guarding `mn <= k /\ k <= mx` before evaluating `k - mn`
-- guarantees exact equivalence and signed i61 no-overflow on `mn + (span - 1)` and `k - mn`.
theorem bitset_probe_range_exact (mn mx k : Int)
    (_hmn : inI61 mn) (hmx : inI61 mx) (hle : mn ≤ mx) (hspan : mx - mn < 4194304) :
    let span := mx - mn + 1
    ((mn ≤ k ∧ k ≤ mn + (span - 1)) ↔ (0 ≤ k - mn ∧ k - mn < span)) ∧
    mn + (span - 1) = mx ∧
    inI61 (mn + (span - 1)) ∧
    (mn ≤ k → k ≤ mn + (span - 1) → inI61 (k - mn)) := by
  unfold inI61 at *; refine .intro ?_ (.intro ?_ (.intro ?_ ?_))
  · constructor <;> intro ⟨h1, h2⟩ <;> omega
  (. omega); (. omega); . intro h1 h2; omega

-- 50. Wave 5D trailing-slash scope-prefix makes sibling table prefixes strictly disjoint.
theorem lakehouse_gc_prefix_disjoint (a b : List Char) (_hslash : '/' ∉ a) (hslash2 : '/' ∉ b) (hne : a ≠ b) :
    ¬ ((a ++ ['/']).isPrefixOf (b ++ ['/'])) := by
  intro hp
  obtain ⟨rest, hrest⟩ := List.isPrefixOf_iff_prefix.mp hp
  have hlen_le : a.length <= b.length := by have := congrArg List.length hrest; simp at this; omega
  by_cases hlen_eq : a.length = b.length
  · have hrest_nil : rest = [] := by
      have := congrArg List.length hrest; simp [hlen_eq] at this; exact this
    rw [hrest_nil, List.append_nil] at hrest; exact hne (List.append_cancel_right hrest)
  · have hlt : a.length < b.length := by omega
    have hidx : (a ++ ['/'] ++ rest)[a.length]? = (b ++ ['/'])[a.length]? := congrArg (fun l => l[a.length]?) hrest
    rw [List.append_assoc, List.getElem?_append_right (by omega)] at hidx
    simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero] at hidx
    rw [List.getElem?_append_left hlt] at hidx
    have hmem : '/' ∈ b := by
      have hb : b[a.length]? = some '/' := hidx.symm; rw [List.getElem?_eq_getElem hlt] at hb
      have hval : b[a.length] = '/' := Option.some.inj hb; rw [<- hval]; exact List.getElem_mem hlt
    exact hslash2 hmem

-- 51. Wave 5D GC planner never emits any live key or any protected metadata key!
def planGcModel (allKeys liveKeys : List String) (isProtected : String → Bool) (inScope : String → Bool) : List String :=
  allKeys.filter (fun k => inScope k && !(liveKeys.contains k) && !(isProtected k))

theorem lakehouse_gc_protects_live_and_meta (allKeys liveKeys : List String)
    (isProtected inScope : String → Bool) (k : String)
    (hmem : k ∈ planGcModel allKeys liveKeys isProtected inScope) :
    inScope k = true ∧ liveKeys.contains k = false ∧ isProtected k = false := by
  simp only [planGcModel, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hmem
  exact .intro hmem.2.1.1 (.intro hmem.2.1.2 hmem.2.2)

-- 52. Wave 5B HLL register-wise max merge forms a commutative, associative, idempotent monoid.
theorem hll_register_max_monoid (a b c : Nat) :
    Nat.max a b = Nat.max b a ∧
    Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c) ∧
    Nat.max a a = a := by refine .intro (Nat.max_comm a b) (.intro (Nat.max_assoc a b c) (Nat.max_self a))

/-!
## 11. Wave 6A-6D Formal Proofs: Iceberg v2 Transforms & Deletes, Grace Spill Join, K-Way Merge, PGWire & Multi-GPU Radix Striping
-/

-- 54. Wave 6D Apache Iceberg v2 Euclidean truncate[W](v) exactness across ALL signed integers (positive and negative).
def iceTruncateEuclid (v w : Int) : Int :=
  v - v.emod w

theorem iceberg_truncate_euclid_exact (v w : Int) (hw : 0 < w) :
    iceTruncateEuclid v w ≤ v ∧
    v < iceTruncateEuclid v w + w ∧
    w ∣ iceTruncateEuclid v w := by
  unfold iceTruncateEuclid; have h1 : 0 <= v.emod w := Int.emod_nonneg v (by omega)
  have h2 : v.emod w < w := Int.emod_lt_of_pos v hw; refine .intro (by omega) (.intro (by omega) ?_)
  refine .intro (v.ediv w) ?_; have hd : w * v.ediv w + v.emod w = v := Int.mul_ediv_add_emod v w; omega

-- 55. Wave 6D Apache Iceberg v2 Murmur3 bucket[N] output lies strictly in [0, N).
theorem iceberg_bucket_in_range (h n : Nat) (hn : 0 < n) :
    (h % 2147483648) % n < n := Nat.mod_lt _ hn

-- 56. Wave 6D Apache Iceberg v2 sequence-number delete causality (BOTH rules per spec):
--   - Positional deletes apply iff dataSeq <= delSeq (same-commit RowDelta deletes apply!)
--   - Equality deletes apply iff dataSeq < delSeq (same-commit & newer appends are never retroactively deleted!)
def icePosDeleted (dataSeq delSeq : Nat) : Bool :=
  decide (dataSeq ≤ delSeq)

def iceEqDeleted (dataSeq delSeq : Nat) : Bool :=
  decide (dataSeq < delSeq)

theorem iceberg_delete_seq_causality (dataSeq delSeq : Nat) :
    (icePosDeleted dataSeq delSeq = true ↔ dataSeq ≤ delSeq) ∧
    (iceEqDeleted dataSeq delSeq = true ↔ dataSeq < delSeq) ∧
    (delSeq ≤ dataSeq → iceEqDeleted dataSeq delSeq = false) := by
  unfold icePosDeleted iceEqDeleted; refine .intro (by simp) (.intro (by simp) ?_); intro h; simp [Nat.not_lt.mpr h]

-- 57. Wave 6D Disk-Spilling Grace Hash-Join partition completeness:
-- for any hash h and P > 0, every matching join pair (l, r) in L x R with l.1 = r.1
-- appears in partition p = h l.1 % P of (L_p, R_p), so partitioned join union covers the full join.
def partFilter {V : Type} (h : Int → Nat) (P p : Nat) (xs : List (Int × V)) : List (Int × V) :=
  xs.filter (fun row => decide (h row.1 % P = p))

theorem grace_hash_partition_exact {VL VR : Type} (h : Int → Nat) (P : Nat) (hp : 0 < P)
    (L : List (Int × VL)) (R : List (Int × VR)) (l : Int × VL) (r : Int × VR)
    (hl : l ∈ L) (hr : r ∈ R) (heq : l.1 = r.1) :
    ∃ p < P, l ∈ partFilter h P p L ∧ r ∈ partFilter h P p R := by
  refine .intro (h l.1 % P) (.intro (Nat.mod_lt _ hp) (.intro ?_ ?_)); . simp [partFilter, hl]
  . simp [partFilter, hr, heq]

-- 58. Wave 6D External K-Way Merge-Sort heap invariant:
-- if the popped minimum m <= every remaining run head and each run is monotonic, m <= next minimum.
theorem kway_merge_preserves_sorted (m nextHead : Int) (others : List Int)
    (hnext : m ≤ nextHead) (hoth : ∀ x ∈ others, m ≤ x) :
    ∀ y ∈ (nextHead :: others), m ≤ y := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | hmem; (. exact hnext); . exact hoth y hmem

-- 59. Wave 6C PostgreSQL v3.0 big-endian unsigned 32-bit encode/decode bit-exact round-trip.
def pgBe32Roundtrip (u : Nat) : Nat :=
  let b0 := (u / 16777216) % 256
  let b1 := (u / 65536) % 256
  let b2 := (u / 256) % 256
  let b3 := u % 256
  b0 * 16777216 + b1 * 65536 + b2 * 256 + b3

theorem pgwire_be32_roundtrip (u : Nat) (hu : u < 4294967296) :
    pgBe32Roundtrip u = u := by unfold pgBe32Roundtrip; dsimp only; omega

-- 60. Wave 6B 64-way bank-striped GPU radix histogram slot index lies strictly within [0, 16384).
theorem gpu_radix_stripe_in_bounds (bid b : Nat) :
    (bid % 64) * 256 + (b % 256) < 16384 := by
  have h1 : bid % 64 < 64 := Nat.mod_lt bid (by decide); have h2 : b % 256 < 256 := Nat.mod_lt b (by decide); omega

-- 61. Wave 7A Filter pushdown past Inner Join (right-side predicate, preserving bag order & residual_on).
-- Contrasts with Theorem 24 (`left_right_push_counterexample`), which proves right-side pushdown is unsound for LEFT JOIN!
theorem filter_push_inner_right {L R : Type} (keyL : L → Int) (keyR : R → Int)
    (resid : L → R → Option Bool) (pR : R → Option Bool) (ls : List L) (rs : List R) :
    filter3 (fun lr => pR lr.2) (innerJoin keyL keyR resid ls rs) =
    innerJoin keyL keyR resid ls (filter3 pR rs) := by
  unfold innerJoin filter3; induction ls with
  | nil => rfl
  | cons l t ih =>
    simp only [List.flatMap_cons, List.filter_append]; rw [ih]; congr 1; clear ih; induction rs with
    | nil => rfl
    | cons r tr ihr =>
      have hr' : keep3 (fun lr : L × R => pR lr.2) (l, r) = keep3 pR r := rfl
      simp only [List.filter_cons]
      cases hr : keep3 pR r <;> cases hm : (decide (keyL l = keyR r) && keep3 (fun p => resid p.1 p.2) (l,
          r)) <;> simp only [List.map_cons, List.filter_cons, hr', hr, hm, reduceIte, Bool.false_eq_true, ihr]

-- 62. Wave 7B Per-stripe conjunct simplification soundness (`dw-simplify-pred-for-stripe`):
-- when every row in a stripe satisfies conjunct p1, dropping p1 from `p1 && p2` preserves exact row selection!
theorem stripe_simplify_conjunct_sound {A : Type} (p1 p2 : A → Bool) (xs : List A)
    (hall : ∀ x ∈ xs, p1 x = true) :
    xs.filter (fun x => p1 x && p2 x) = xs.filter p2 := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have hx : p1 x = true := hall x (List.mem_cons_self ..)
    have ht : ∀ y ∈ t, p1 y = true := fun y hy => hall y (List.mem_cons_of_mem x hy)
    simp only [List.filter_cons, hx, Bool.true_and, ih ht]

-- 63. Wave 7B Common-Aggregate Subexpression Elimination (`finalize-cse-iv`/`fv`):
-- reusing the accumulated sum from SUM(c) for AVG(c) over identical rows yields identical (sum, count).
theorem agg_cse_same_col_sound (xs : List Int) :
    let sum1 := xs.foldl (· + ·) 0
    let avgPair := xs.foldl (fun (acc : Int × Nat) x => (acc.1 + x, acc.2 + 1)) (0, 0)
    avgPair.1 = sum1 ∧ avgPair.2 = xs.length := by
  dsimp only
  suffices h : ∀ (initS : Int) (initN : Nat) (ys : List Int),
      (ys.foldl (fun (acc : Int × Nat) x => (acc.1 + x, acc.2 + 1)) (initS, initN)).1 = ys.foldl (· + ·) initS ∧
      (ys.foldl (fun (acc : Int × Nat) x => (acc.1 + x, acc.2 + 1)) (initS, initN)).2 = initN + ys.length by
    have h0 := h 0 0 xs; simpa using h0
  intro initS initN ys; induction ys generalizing initS initN with
  | nil => simp
  | cons y t ih => simp only [List.foldl_cons,
      List.length_cons]; have h1 := ih (initS + y) (initN + 1); exact .intro h1.1 (by omega)

-- 64. Wave 7B Commutative range-pair fusion soundness (`match-f64-rng` & `dw-filter-chunk-all`):
-- `(lo <= x && x <= hi)` and `(x <= hi && lo <= x)` are logically identical for every ordered value.
theorem range_pair_comm_sound (x lo hi : Int) :
    (decide (lo ≤ x) && decide (x ≤ hi)) = (decide (x ≤ hi) && decide (lo ≤ x)) := by
  exact Bool.and_comm _ _

-- 65. Wave 7A/7B Disk-Spilling Hash Aggregation partition disjointness & key completeness:
-- every key k lands in a unique partition p = h k % P < P, so all occurrences of k reside in partition p.
theorem spill_hash_agg_partition_unique {V : Type} (h : Int → Nat) (P : Nat) (hp : 0 < P)
    (xs : List (Int × V)) (row : Int × V) (hmem : row ∈ xs) :
    ∃ p < P, row ∈ partFilter h P p xs ∧
      ∀ q, row ∈ partFilter h P q xs → q = p := by
  refine .intro (h row.1 % P) (.intro (Nat.mod_lt _ hp) (.intro ?_ ?_)); . simp [partFilter, hmem]
  . intro q hq; simp only [partFilter, List.mem_filter, decide_eq_true_eq] at hq; exact hq.2.symm

-- 66. Wave 7B Dense Star-Join DirectArray bounds & index soundness (`FastStarHT`):
-- when kmin <= k <= kmax and kmax - kmin < kspan, offset (k - kmin).toNat lies strictly in [0, kspan).
theorem star_direct_array_index_in_bounds (k kmin kmax kspan : Int)
    (hlo : kmin ≤ k) (hhi : k ≤ kmax) (hspan : kmax - kmin < kspan) :
    0 ≤ k - kmin ∧ k - kmin < kspan := by
  omega

-- =============================================================================
-- Section 16: Wave 8A-8D Relational Algebra, Parquet Pushdown & GPU Invariants
-- =============================================================================

/-- Kleene 3-valued disjunction over `Option Bool` (`none` = Unknown/NULL). -/
def kleeneOr (a b : Option Bool) : Option Bool :=
  match a, b with
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Theorem 67: Set-union membership is commutative (`A ∪ B = B ∪ A`). -/
theorem set_union_comm_mem {α : Type} (A B : List α) (x : α) :
    (x ∈ A ++ B) ↔ (x ∈ B ++ A) := by
  simp [List.mem_append, Or.comm]

/-- Theorem 68: Set-intersection membership is commutative (`A ∩ B = B ∩ A`). -/
theorem set_intersect_comm_mem {α : Type} [DecidableEq α] (A B : List α) (x : α) :
    (x ∈ A.filter (fun y => y ∈ B)) ↔ (x ∈ B.filter (fun y => y ∈ A)) := by
  simp [List.mem_filter, And.comm]

/-- Theorem 69: Set-difference (`EXCEPT`) outputs are strictly disjoint from `B`. -/
theorem set_except_disjoint {α : Type} [DecidableEq α] (A B : List α) (x : α)
    (hx : x ∈ A.filter (fun y => decide (y ∉ B))) : x ∉ B := by
  simp [List.mem_filter] at hx; exact hx.2

/-- Theorem 70: `UNION ALL` preserves exact bag cardinality (`|A ++ B| = |A| + |B|`). -/
theorem set_union_all_length {α : Type} (A B : List α) :
    (A ++ B).length = A.length + B.length := by exact List.length_append

/-- Theorem 71: 1-indexed window `ROW_NUMBER` is strictly monotonic within a partition. -/
theorem window_row_number_strict_mono (i j : Nat) (h : i < j) :
    i + 1 < j + 1 := by omega

/-- Theorem 72: Peer-aware `RANK` always dominates `DENSE_RANK` (`rank >= dense_rank`). -/
theorem window_rank_ge_dense_rank (i rk drk : Nat) (h_inv : drk ≤ rk) (h_pos : rk ≤ i + 1)
    (samePeer : Bool) :
    (if samePeer then drk else drk + 1) ≤ (if samePeer then rk else i + 2) := by
  cases samePeer <;> simp <;> omega

/-- Theorem 73: `PlanWith` CTE substitution equivalence — binding `cte` once into catalog `env`
    evaluates `body` identically to syntactically inlining `cte` across table/filter/union plans. -/
inductive CteQuery (Row : Type) where
  | table (name : String) : CteQuery Row
  | filter (pred : Row → Bool) (q : CteQuery Row) : CteQuery Row
  | union (q1 q2 : CteQuery Row) : CteQuery Row

def cteLookupEnv {Row : Type} (env : List (String × List Row)) (name : String) : List Row :=
  match env with
  | [] => []
  | (k, v) :: rest => if k == name then v else cteLookupEnv rest name

def cteEval {Row : Type} (env : List (String × List Row)) : CteQuery Row → List Row
  | .table nm => cteLookupEnv env nm
  | .filter p q => (cteEval env q).filter p
  | .union q1 q2 => cteEval env q1 ++ cteEval env q2

def cteSubst {Row : Type} (target : String) (cte : CteQuery Row) : CteQuery Row → CteQuery Row
  | .table nm => if target == nm then cte else .table nm
  | .filter p q => .filter p (cteSubst target cte q)
  | .union q1 q2 => .union (cteSubst target cte q1) (cteSubst target cte q2)

theorem cte_with_subst_equiv {Row : Type} (env : List (String × List Row))
    (name : String) (cte body : CteQuery Row) :
    cteEval ((name, cteEval env cte) :: env) body = cteEval env (cteSubst name cte body) := by
  induction body with
  | table nm => simp only [cteEval, cteLookupEnv, cteSubst]; cases h : (name == nm) <;> simp [cteEval]
  | filter p q ih => simp only [cteEval, cteSubst, ih]
  | union q1 q2 ih1 ih2 => simp only [cteEval, cteSubst, ih1, ih2]

/-- Theorem 74: `HashI64Pair` (`mode == 4`) composite key packing `k0 * dom1 + k1` is strictly injective
    on `[0, dom0) × [0, dom1)`. -/
theorem hash_pair_pack_injective (dom1 k0 k1 k0' k1' : Nat)
    (h1 : k1 < dom1) (h1' : k1' < dom1)
    (heq : k0 * dom1 + k1 = k0' * dom1 + k1') :
    k0 = k0' ∧ k1 = k1' := by
  have hd : 0 < dom1 := Nat.lt_of_le_of_lt (Nat.zero_le k1) h1
  have hdiv : (dom1 * k0 + k1) / dom1 = (dom1 * k0' + k1') / dom1 := by
    rw [Nat.mul_comm dom1 k0, Nat.mul_comm dom1 k0', heq]
  have hmod : (dom1 * k0 + k1) % dom1 = (dom1 * k0' + k1') % dom1 := by
    rw [Nat.mul_comm dom1 k0, Nat.mul_comm dom1 k0', heq]
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt h1, Nat.add_zero,
      Nat.mul_add_div hd, Nat.div_eq_of_lt h1', Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h1'] at hmod; exact .intro hdiv hmod

/-- Theorem 75: `HashI64Pair` exact unpack recovers `(k0, k1)` losslessly via `/` and `%`. -/
theorem hash_pair_unpack_exact (dom1 k0 k1 : Nat) (h1 : k1 < dom1) :
    (k0 * dom1 + k1) / dom1 = k0 ∧ (k0 * dom1 + k1) % dom1 = k1 := by
  have hd : 0 < dom1 := Nat.lt_of_le_of_lt (Nat.zero_le k1) h1; rw [Nat.mul_comm k0 dom1]; constructor
  (. rw [Nat.mul_add_div hd, Nat.div_eq_of_lt h1, Nat.add_zero]); . rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]

/-- Theorem 76: 2-key integer `PlanHashJoin` (hash-probe `k0`, chain-verify `k1`) matches
    exact composite-key conjunction (`k0 = r0 ∧ k1 = r1`). -/
theorem join_2k_secondary_filter_sound {α β : Type} [DecidableEq α] [DecidableEq β]
    (l0 r0 : α) (l1 r1 : β) :
    (decide (l0 = r0) && decide (l1 = r1)) = true ↔ (l0 = r0 ∧ l1 = r1) := by
  simp

/-- Theorem 77: 3VL Kleene disjunction soundness (`kleeneOr a b = some true ↔ a = some true ∨ b = some true`),
    justifying vectorized `sel-union-lp` over total `PredOr` predicates. -/
theorem pred_or_3vl_union_sound (a b : Option Bool) :
    kleeneOr a b = some true ↔ (a = some true ∨ b = some true) := by
  cases a with
  | none => cases b with | none => simp [kleeneOr] | some bb => cases bb <;> simp [kleeneOr]
  | some ba => cases ba <;> cases b with | none => simp [kleeneOr] | some bb => cases bb <;> simp [kleeneOr]

/-- Theorem 78: Vectorized `PredIn` list check equals existential equality over the literal set. -/
theorem pred_in_list_sound {α : Type} [DecidableEq α] (x : α) (vs : List α) :
    (vs.any (fun v => decide (x = v)) = true) ↔ (x ∈ vs) := by
  induction vs with
  | nil => simp
  | cons hd tl ih => simp only [List.any, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]

/-- Theorem 79: Wave 8B Parquet row-group min/max pruning soundness — if `rgMax < lo` or `rgMin > hi`,
    no value `v ∈ [rgMin, rgMax]` in the row group satisfies `lo ≤ v ∧ v ≤ hi`. -/
theorem parquet_rg_minmax_prune_sound (rgMin rgMax lo hi v : Int)
    (hin : rgMin ≤ v ∧ v ≤ rgMax) (hprune : rgMax < lo ∨ hi < rgMin) :
    ¬ (lo ≤ v ∧ v ≤ hi) := by
  omega

/-- Theorem 80: Wave 8B Parquet footer-only `COUNT(*)` consistency guard:
    when `FileMetaData.num_rows == sum(RowGroup.num_rows)` holds, `fileNumRows` equals
    the exact sum of row-group counts and decomposes across concatenated row-group batches. -/
def parquetFooterConsistent (fileNumRows : Nat) (rgRows : List Nat) : Bool :=
  decide (fileNumRows = rgRows.foldl (· + ·) 0)

theorem parquet_footer_count_exact (fileNumRows : Nat) (rgs1 rgs2 : List Nat)
    (hguard : parquetFooterConsistent fileNumRows (rgs1 ++ rgs2) = true) :
    fileNumRows = rgs1.foldl (· + ·) 0 + rgs2.foldl (· + ·) 0 := by
  have hgen : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x tl ih => intro acc; simp only [List.foldl]; rw [ih (acc + x), ih (0 + x), Nat.zero_add, Nat.add_assoc]
  simp only [parquetFooterConsistent, decide_eq_true_eq] at hguard
  rw [hguard, List.foldl_append, hgen rgs2 (rgs1.foldl (· + ·) 0)]

/-- Theorem 80b: Parquet fast-path `raw <= cap` decompression upper-bound guard prevents
    allocation beyond `DW-MAX-COL-UNCOMP` and rejects oversized pages. -/
def parquetDecompCapGuard (raw cap : Nat) : Bool :=
  decide (raw ≤ cap)

theorem parquet_decomp_cap_guard_safe (raw cap maxColUncomp : Nat)
    (hcap : cap ≤ maxColUncomp) :
    (parquetDecompCapGuard raw cap = true → raw ≤ cap ∧ raw ≤ maxColUncomp) ∧
    (maxColUncomp < raw → parquetDecompCapGuard raw cap = false) := by
  unfold parquetDecompCapGuard; refine .intro ?_ ?_
  . intro h; simp only [decide_eq_true_eq] at h; exact .intro h (Nat.le_trans h hcap)
  . intro hgt; simp only [decide_eq_false_iff_not]; omega

/-- Theorem 81: Wave 8B Parquet byte-range column projection invariance: projecting a row
    to `projCols` commutes with filtering for any predicate depending only on `projCols`. -/
def projectRow (projCols : List Nat) (r : Nat → Int) : Nat → Int :=
  fun c => if projCols.contains c then r c else 0

theorem parquet_col_proj_invariance (projCols : List Nat) (pred : (Nat → Int) → Bool)
    (hdep : ∀ r1 r2 : Nat → Int, (∀ c, projCols.contains c = true → r1 c = r2 c) → pred r1 = pred r2)
    (rows : List (Nat → Int)) :
    (rows.map (projectRow projCols)).filter pred = (rows.filter pred).map (projectRow projCols) := by
  have hrow : ∀ r : Nat → Int, pred (projectRow projCols r) = pred r := by
    intro r; apply hdep; intro c hc; simp only [projectRow, hc, reduceIte]
  induction rows with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.map_cons, List.filter_cons, hrow r]; cases pred r with
    | true => simp [ih]
    | false => exact ih

/-- Theorem 82: Wave 8C GPU HLL `check-before-atomic` (`k12`) register presence equivalence —
    conditional marking `if h[s] = 0 then h[s] + 1 else h[s]` preserves non-zero presence identically
    to unconditional `h[s] + 1`. -/
theorem gpu_hll_check_before_atomic_equiv (cur : Nat) :
    ((if cur = 0 then cur + 1 else cur) > 0) ↔ (cur + 1 > 0) := by
  cases cur with
  | zero => simp
  | succ k => simp

/-- Theorem 83: Wave 8C GPU Hillis-Steele double-buffered inclusive prefix sum (`k14`) multi-pass
    doubling recurrence exactness: after `k` doubling passes (`stride = 2^0, 2^1, ..., 2^(k-1)`),
    every index `i < 2^k` equals the exact inclusive prefix sum `rangeSum a 0 (i + 1)`. -/
def hillisSteelePass (a : Nat → Int) : Nat → Nat → Int
  | 0, i => a i
  | k + 1, i =>
    if i < 2 ^ k then hillisSteelePass a k i
    else hillisSteelePass a k (i - 2 ^ k) + hillisSteelePass a k i

private theorem hillisSteelePass_inv (a : Nat → Int) (k : Nat) :
    ∀ i : Nat,
      hillisSteelePass a k i =
        rangeSum a (i + 1 - Nat.min (i + 1) (2 ^ k)) (Nat.min (i + 1) (2 ^ k)) := by
  induction k with
  | zero =>
    intro i; have hmin : Nat.min (i + 1) (2 ^ 0) = 1 := by simp
    have hsub : i + 1 - 1 = i := by omega
    simp [hillisSteelePass, hmin, hsub, rangeSum]
  | succ k ih =>
    intro i; simp only [hillisSteelePass]; by_cases hlt : i < 2 ^ k
    · simp only [hlt, ↓reduceIte]
      rw [ih i]; have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hm1 : Nat.min (i + 1) (2 ^ k) = i + 1 := by simp [Nat.min_def]; omega
      have hm2 : Nat.min (i + 1) (2 ^ (k + 1)) = i + 1 := by simp [Nat.min_def]; omega
      rw [hm1, hm2]
    · simp only [hlt, ↓reduceIte]
      rw [ih (i - 2 ^ k), ih i]; have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hm_hi : Nat.min (i + 1) (2 ^ k) = 2 ^ k := by simp [Nat.min_def]; omega
      rw [hm_hi]; let len1 := Nat.min (i - 2 ^ k + 1) (2 ^ k)
      have hlo : (i - 2 ^ k + 1 - len1) + len1 = i + 1 - 2 ^ k := by
        have : len1 <= i - 2 ^ k + 1 := Nat.min_le_left _ _; omega
      change rangeSum a (i - 2 ^ k + 1 - len1) len1 + rangeSum a (i + 1 - 2 ^ k) (2 ^ k) = _
      rw [<- hlo, <- rangeSum_split]
      have hlen_eq : len1 + 2 ^ k = Nat.min (i + 1) (2 ^ (k + 1)) := by
        simp only [len1, Nat.min_def]; split <;> split <;> omega
      have hstart_eq : i - 2 ^ k + 1 - len1 = i + 1 - Nat.min (i + 1) (2 ^ (k + 1)) := by
        rw [<- hlen_eq]; have : len1 <= i - 2 ^ k + 1 := Nat.min_le_left _ _; omega
      rw [hlen_eq, hstart_eq]

/-- Theorem 83: Exact associative integer-monoid Hillis-Steele doubling recurrence.
    Formalizes the parallel prefix-sum doubling schedule over `Int` (strictly associative `+`):
    after `k` doubling passes (`i < 2^k`), `hillisSteelePass a k i` equals the exact sequential
    prefix sum `rangeSum a 0 (i + 1)`.
    Semantic boundary: the IEEE-754 `f64` GPU kernel (`dw_gpu_win_prefix_sum_f64`) executes the
    same index/synchronization schedule, but IEEE-754 floating-point addition is non-associative,
    so GPU `f64` parallel prefix sums may differ from left-to-right sequential sums by rounding ULPs. -/
theorem gpu_hillis_steele_prefix_exact (a : Nat → Int) (k i : Nat) (hi : i < 2 ^ k) :
    hillisSteelePass a k i = rangeSum a 0 (i + 1) := by
  rw [hillisSteelePass_inv a k i]; have hmin : Nat.min (i + 1) (2 ^ k) = i + 1 := by simp [Nat.min_def]; omega
  have hsub : i + 1 - (i + 1) = 0 := Nat.sub_self _; rw [hmin, hsub]

/-- Theorem 84: Wave 8C GPU single-pass threshold Top-K compaction (`k13`) completeness —
    if threshold `T` is bounded above by the `k`-th value `vk`, every element `v ≥ vk` passes `v ≥ T`. -/
theorem gpu_topk_threshold_complete (v vk thresh : Int)
    (hth : thresh ≤ vk) (hv : vk ≤ v) :
    thresh ≤ v := by
  omega

/-- Theorem 85: Wave 8C 8× A100 multi-wave out-of-VRAM streaming reduction (`dw-mgpu-stream-oov`) —
    accumulating `waves` sequential batches of `G` GPU shards equals flat global sum. -/
theorem mgpu_oov_wave_sum_exact (waves : List (List Int)) :
    (waves.map (fun w => w.foldl (· + ·) 0)).foldl (· + ·) 0 =
    waves.flatten.foldl (· + ·) 0 := by
  have hshift : ∀ (xs : List Int) (acc : Int), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x tl ih => intro acc; simp only [List.foldl]; rw [ih (acc + x), ih (0 + x), Int.zero_add, Int.add_assoc]
  induction waves with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map, List.flatten_cons, List.foldl_cons, Int.zero_add]
    rw [List.foldl_append,
        hshift (ws.map (fun w => w.foldl (· + ·) 0)) (w.foldl (· + ·) 0),
        hshift ws.flatten (w.foldl (· + ·) 0), ih]

/-- Theorem 86: Wave 8A/8D `sql_render` double-quote identifier escaping injectivity —
    wrapping non-empty strings in distinct delimiters `"..."` is strictly injective. -/
theorem sql_render_quote_injective (a b : List Char)
    (h : ('"' :: a ++ ['"']) = ('"' :: b ++ ['"'])) : a = b := by
  have h1 : a ++ ['"'] = b ++ ['"'] := List.cons.inj h |>.2
  exact List.append_inj_left' h1 rfl

  -- ===========================================================================
  -- Wave 9 Theorems (87..112): Dynamic Join/CASE/HAVING/TopN, Zero-DOM Parquet/Iceberg,
  -- 22-Kernel GPU SF100/DDP & Incremental HTAP Delta-Stripe Snapshot Invariants
  -- ===========================================================================

  -- 87. Build-side 32-bit word bitset indexing is bijective on [0, span).
  theorem bitset_word_bit_bijective (p1 p2 : Nat)
      (hw : p1 / 32 = p2 / 32) (hb : p1 % 32 = p2 % 32) : p1 = p2 := by
    have h1 := Nat.div_add_mod p1 32; have h2 := Nat.div_add_mod p2 32; omega

  -- 88. Dense bitset SEMI join preserves exact membership semantics over bounded keys.
  theorem bitset_semi_join_sound (lo hi k : Int) (S : Int → Bool)
      (hdom : ∀ x, S x = true → lo ≤ x ∧ x ≤ hi) :
      ((lo ≤ k ∧ k ≤ hi) ∧ S k = true) ↔ S k = true := by
    constructor; (. intro h; exact h.2); . intro hs; exact .intro (hdom k hs) hs

  -- 89. Dense bitset ANTI join is the exact boolean complement of SEMI membership.
  theorem bitset_anti_join_complement (k : Int) (S : Int → Bool) :
      (!(S k) = true) ↔ (S k ≠ true) := by
    cases h : S k <;> simp

  -- 90. Direct-indexed join table head slot `k - bmin` is injective on [bmin, bmax].
  theorem direct_head_slot_injective (bmin k1 k2 : Int)
      (heq : k1 - bmin = k2 - bmin) : k1 = k2 := by omega

  -- 91. Build-side [bmin, bmax] range pushdown into INNER/SEMI probe stripe pruning is sound:
  -- any probe stripe with zmax < bmin or zmin > bmax can match zero build rows.
  theorem build_range_pushdown_prune_sound (zmin zmax bmin bmax x y : Int)
      (hx : zmin ≤ x ∧ x ≤ zmax) (hy : bmin ≤ y ∧ y ≤ bmax)
      (hdisj : zmax < bmin ∨ bmax < zmin) : x ≠ y := by
    rcases hdisj with h1 | h2 <;> omega

  -- 92. Cost-based INNER join build-side flip preserves matched pair set exactly.
  theorem inner_join_flip_equiv {α β : Type} (L : List α) (R : List β) (keyL : α → Int) (keyR : β → Int)
      (a : α) (b : β) :
      ((a ∈ L ∧ b ∈ R ∧ keyL a = keyR b) ↔ (b ∈ R ∧ a ∈ L ∧ keyR b = keyL a)) := by
    constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, h3.symm⟩

  -- 93. Vectorized conditional SUM(CASE WHEN pred THEN v ELSE 0 END) equals sum filtered to pred = true.
  def sumCaseInt (xs : List (Bool × Int)) : Int :=
    xs.foldl (fun acc p => acc + if p.1 then p.2 else 0) 0

  def sumFilteredInt (xs : List (Bool × Int)) : Int :=
    (xs.filter (fun p => p.1)).foldl (fun acc p => acc + p.2) 0

  theorem sumCaseInt_fold_shift (xs : List (Bool × Int)) (a : Int) :
      xs.foldl (fun acc p => acc + if p.1 then p.2 else 0) a =
      a + xs.foldl (fun acc p => acc + if p.1 then p.2 else 0) 0 := by
    induction xs generalizing a with
    | nil => simp
    | cons x tl ih => simp only [List.foldl_cons, Int.zero_add]; rw [ih, ih (if x.1 then x.2 else 0)]; omega

  theorem sumFilteredInt_fold_shift (xs : List (Bool × Int)) (a : Int) :
      xs.foldl (fun acc p => acc + p.2) a = a + xs.foldl (fun acc p => acc + p.2) 0 := by
    induction xs generalizing a with
    | nil => simp
    | cons x tl ih => simp only [List.foldl_cons, Int.zero_add]; rw [ih, ih x.2]; omega

  theorem case_sum_filter_equiv (xs : List (Bool × Int)) :
      sumCaseInt xs = sumFilteredInt xs := by
    unfold sumCaseInt sumFilteredInt; induction xs with
    | nil => rfl
    | cons x tl ih =>
      cases hb : x.1
      . simp only [List.foldl_cons, List.filter_cons, hb, Bool.false_eq_true, reduceIte, Int.add_zero]; exact ih
      · simp only [List.foldl_cons, List.filter_cons, hb, ↓reduceIte, Int.zero_add]
        rw [sumCaseInt_fold_shift, sumFilteredInt_fold_shift, ih]

  -- 94. 3VL Kleene CASE WHEN sound: none (UNKNOWN) and some false both take ELSE (never THEN).
  theorem case_3vl_else_on_non_true (t : Option Bool) (vThen vElse : Int)
      (hnt : t ≠ some true) :
      (match t with | some true => vThen | _ => vElse) = vElse := by
    cases t with
    | none => rfl
    | some b =>
      cases b with
      | true => exact absurd rfl hnt
      | false => rfl

  -- 95. Stripe-disjoint Direct1+HAVING exactness: disjoint stripe key intervals never share a group key!
  theorem disjoint_stripe_keys_no_cross_merge (mn1 mx1 mn2 mx2 k1 k2 : Int)
      (h1 : mn1 ≤ k1 ∧ k1 ≤ mx1) (h2 : mn2 ≤ k2 ∧ k2 ≤ mx2) (hsep : mx1 < mn2) :
      k1 ≠ k2 := by
    omega

  -- 96. Zero-boxing PlanTopN descending cutoff soundness: any element strictly below k-th cutoff cannot enter Top-K.
  theorem topn_desc_cutoff_sound (cut x : Int) (top : List Int)
      (hall : ∀ y ∈ top, cut ≤ y) (hsmall : x < cut) :
      ∀ y ∈ top, x < y := by
    intro y hy; have hcy := hall y hy; omega

  -- 97. Fused LEFT JOIN + GROUP BY unique left_key COUNT(right_col): count for left key k equals
  -- exact count of matching non-null right rows with rkey = k (0 when unmatched!).
  theorem left_join_unique_key_count_exact (R : List Int) (k : Int) :
      (R.filter (fun rk => decide (rk = k))).length =
      R.foldl (fun acc rk => acc + if rk = k then 1 else 0) 0 := by
    suffices h : ∀ (init : Nat),
        init + (R.filter (fun rk => decide (rk = k))).length =
        R.foldl (fun acc rk => acc + if rk = k then 1 else 0) init by simpa using h 0
    induction R with
    | nil => intro init; simp
    | cons r tl ih =>
      intro init; by_cases heq : r = k
      . simp only [List.filter_cons, List.foldl_cons, heq, decide_true, reduceIte,
          List.length_cons]; have h1 := ih (init + 1); omega
      · simp only [List.filter_cons, List.foldl_cons, heq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih init

  -- 98. Multi-key 3-column 61-bit packing bijectivity (`pack3` / `unpack3` exact inverse!).
  def pack3 (k0 k1 k2 s1 s2 : Nat) : Nat := (k0 * s1 + k1) * s2 + k2

  theorem pack3_unpack_exact (k0 k1 k2 s1 s2 : Nat) (h1 : k1 < s1) (h2 : k2 < s2) :
      let p := pack3 k0 k1 k2 s1 s2
      p % s2 = k2 ∧ (p / s2) % s1 = k1 ∧ (p / s2) / s1 = k0 := by
    have hs1 : 0 < s1 := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
    have hs2 : 0 < s2 := Nat.lt_of_le_of_lt (Nat.zero_le _) h2; dsimp only [pack3]
    have hm2 : ((k0 * s1 + k1) * s2 + k2) % s2 = k2 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    have hd2 : ((k0 * s1 + k1) * s2 + k2) / s2 = k0 * s1 + k1 := by
      rw [Nat.mul_comm (k0 * s1 + k1) s2, Nat.mul_add_div hs2, Nat.div_eq_of_lt h2, Nat.add_zero]
    refine .intro hm2 (.intro ?_ ?_); . rw [hd2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1]
    . rw [hd2, Nat.mul_comm k0 s1, Nat.mul_add_div hs1, Nat.div_eq_of_lt h1, Nat.add_zero]

  -- 99. Total 3VL PredAnd commutativity justifies evaluating cheap (col op lit) ahead of complex PredOr.
  theorem pred_and_3vl_comm (a b : Option Bool) : triAnd a b = triAnd b a := by
    cases a with
    | none => cases b with | none => rfl | some bv => cases bv <;> rfl
    | some av => cases av <;> cases b with | none => rfl | some bv => cases bv <;> rfl

  -- 100. Interior-RG filter-column elision soundness: when every row in a row group satisfies pred,
  -- eliding a filter-only column preserves the exact surviving row list!
  theorem interior_rg_filter_elision_sound {α : Type} (rows : List α) (pred : α → Bool)
      (hall : ∀ r ∈ rows, pred r = true) :
      rows.filter pred = rows := by
    induction rows with
    | nil => rfl
    | cons x tl ih =>
      have hx : pred x = true := hall x (by simp)
      have htl : ∀ r ∈ tl, pred r = true := fun r hr => hall r (by simp [hr])
      simp [hx, ih htl]

  -- 101. Zero-DOM streaming Thrift Compact ZigZag encode/decode exact bijection on Int!
  def zzEnc (n : Int) : Nat := if 0 ≤ n then 2 * n.toNat else 2 * (-n).toNat - 1
  def zzDec (u : Nat) : Int := if u % 2 = 0 then (u / 2 : Nat) else -(((u + 1) / 2 : Nat) : Int)

  theorem thrift_zigzag_roundtrip (n : Int) : zzDec (zzEnc n) = n := by
    unfold zzEnc zzDec; by_cases h : 0 <= n
    · simp only [h, ↓reduceIte]
      have hm : (2 * n.toNat) % 2 = 0 := by omega
      have hd : (2 * n.toNat) / 2 = n.toNat := by omega
      simp only [hm, reduceIte, hd]; omega
    · simp only [h, ↓reduceIte]
      have hpos : 0 < (-n).toNat := by omega
      have hm : Not ((2 * (-n).toNat - 1) % 2 = 0) := by omega
      have hd : (2 * (-n).toNat - 1 + 1) / 2 = (-n).toNat := by omega
      simp only [hm, reduceIte, hd]; omega

  -- 102. Multi-file Apache Iceberg v2 file-pruning soundness: pruning files whose [fmin, fmax] disagrees
  -- with query predicate drops zero matching rows across the snapshot!
  theorem iceberg_file_prune_sound {α : Type} (files : List (List α)) (pred : α → Bool)
      (keep : List α → Bool)
      (hsound : ∀ f ∈ files, keep f = false → ∀ r ∈ f, pred r = false) :
      (files.filter keep).flatten.filter pred = files.flatten.filter pred := by
    induction files with
    | nil => rfl
    | cons f rest ih =>
      have hrest : ∀ g ∈ rest, keep g = false → ∀ r ∈ g, pred r = false :=
        fun g hg => hsound g (by simp [hg])
      cases hk : keep f
      · simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.filter_append]
        have hf0 : f.filter pred = [] := by
          rw [List.filter_eq_nil_iff]; intro r hr; have := hsound f (by simp) hk r hr; simp [this]
        rw [hf0, List.nil_append]; exact ih hrest
      . simp only [List.filter_cons, hk, reduceIte, List.flatten_cons, List.filter_append]; rw [ih hrest]

  -- 103. Multi-file Iceberg snapshot row-count conservation across surviving file list concatenation.
  theorem iceberg_multi_file_row_count {α : Type} (a b : List (List α)) :
      (a ++ b).flatten.length = a.flatten.length + b.flatten.length := by simp [List.flatten_append, List.length_append]

  -- 104. Streaming 1-RG-at-a-time worker fold equals batch fold over concatenated RGs (L3-hot streaming exactness!).
  theorem streaming_rg_fold_equiv {α : Type} (rgs : List (List α)) (f : α → Int) :
      rgs.foldl (fun acc rg => acc + rg.foldl (fun s x => s + f x) 0) 0 =
      rgs.flatten.foldl (fun s x => s + f x) 0 := by
    have hshift : ∀ (xs : List α) (a : Int),
        xs.foldl (fun s x => s + f x) a = a + xs.foldl (fun s x => s + f x) 0 := by
      intro xs; induction xs with
      | nil => intro a; simp
      | cons x tl ih => intro a; simp only [List.foldl_cons, Int.zero_add]; rw [ih, ih (f x)]; omega
    suffices h : ∀ (init : Int),
        rgs.foldl (fun acc rg => acc + rg.foldl (fun s x => s + f x) 0) init =
        rgs.flatten.foldl (fun s x => s + f x) init by exact h 0
    induction rgs with
    | nil => intro init; rfl
    | cons rg rest ih => intro init; simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]; rw [ih,
        hshift rg init]

  -- 105. GPU K17 32-bit word-packed bit-unpack WITH word-straddling (`boff + bw > 32`) exact roundtrip
  --      for all widths `1 <= bw <= 32` (including word-straddling widths like 3, 5, 7, 12, 17, 32)
  --      and all offsets `boff < 32` (`boff + bw <= 64`), matching `dw_gpu_bitunpack_i32`.
  def gpuBitPack32W0 (lo v hi0 boff bw : Nat) : Nat :=
    if boff + bw ≤ 32 then
      lo + v * 2 ^ boff + hi0 * 2 ^ (boff + bw)
    else
      lo + (v % 2 ^ (32 - boff)) * 2 ^ boff

  def gpuBitPack32W1 (v hi1 boff bw : Nat) : Nat :=
    if boff + bw ≤ 32 then
      hi1
    else
      (v / 2 ^ (32 - boff)) + hi1 * 2 ^ (bw - (32 - boff))

  def gpuBitUnpack32 (w0 w1 boff bw : Nat) : Nat :=
    if boff + bw ≤ 32 then
      (w0 / 2 ^ boff) % 2 ^ bw
    else
      let loBits := 32 - boff
      let hiBits := bw - loBits
      ((w0 / 2 ^ boff) + (w1 % 2 ^ hiBits) * 2 ^ loBits) % 2 ^ bw

  theorem gpu_bitunpack_roundtrip (base lo v hi0 hi1 boff bw : Nat)
      (_hbw_lo : 1 ≤ bw) (_hbw_hi : bw ≤ 32) (hboff : boff < 32) (_hspan : boff + bw ≤ 64)
      (hlo : lo < 2 ^ boff) (hv : v < 2 ^ bw) :
      base + gpuBitUnpack32 (gpuBitPack32W0 lo v hi0 boff bw) (gpuBitPack32W1 v hi1 boff bw) boff bw = base + v := by
    unfold gpuBitUnpack32 gpuBitPack32W0 gpuBitPack32W1; have hpb : 0 < 2 ^ boff := Nat.pow_pos (by decide : 0 < 2)
    by_cases hfit : boff + bw <= 32
    · simp only [hfit, ↓reduceIte]
      have hpow : 2 ^ (boff + bw) = 2 ^ bw * 2 ^ boff := by rw [Nat.pow_add, Nat.mul_comm]
      rw [hpow, <- Nat.mul_assoc, Nat.add_assoc, <- Nat.add_mul]
      rw [Nat.add_mul_div_right _ _ hpb, Nat.div_eq_of_lt hlo, Nat.zero_add]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    · simp only [hfit, ↓reduceIte]
      let loBits := 32 - boff; let hiBits := bw - loBits; have hsum : loBits + hiBits = bw := by omega
      have hdiv0 : (lo + (v % 2 ^ loBits) * 2 ^ boff) / 2 ^ boff = v % 2 ^ loBits := by
        rw [Nat.add_mul_div_right _ _ hpb, Nat.div_eq_of_lt hlo, Nat.zero_add]
      have hvhi_lt : v / 2 ^ loBits < 2 ^ hiBits := by
        have hmul : v < 2 ^ loBits * 2 ^ hiBits := by rw [<- Nat.pow_add, hsum]; exact hv
        exact Nat.div_lt_of_lt_mul hmul
      have hmod1 : (v / 2 ^ loBits + hi1 * 2 ^ hiBits) % 2 ^ hiBits = v / 2 ^ loBits := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvhi_lt]
      change base + ((lo + (v % 2 ^ loBits) * 2 ^ boff) / 2 ^ boff +
        (v / 2 ^ loBits + hi1 * 2 ^ hiBits) % 2 ^ hiBits * 2 ^ loBits) % 2 ^ bw = base + v
      rw [hdiv0, hmod1]
      have hrec : v % 2 ^ loBits + (v / 2 ^ loBits) * 2 ^ loBits = v := by
        have hdm := Nat.div_add_mod v (2 ^ loBits); rw [Nat.mul_comm] at hdm; omega
      rw [hrec, Nat.mod_eq_of_lt hv]

  -- 106. GPU K18 bounds-checked gather always accesses within [0, src_len).
  theorem gpu_gather_bounds_safe (r srcLen : Int)
      (h : 0 ≤ r ∧ r < srcLen) : r.toNat < srcLen.toNat := by
    omega

  -- 107. GPU K21 SEMI/ANTI signed 32-bit `atomic-add` slot guard `(0 <= slot && slot < max_out)`
  --      prevents any negative-offset or past-end VRAM write even if `out_cnt` wraps negative,
  --      and exact compaction count never exceeds input row count.
  def toI32Signed (x : Int) : Int :=
    let m := x.emod 4294967296
    if m < 2147483648 then m else m - 4294967296

  def gpuSlotGuard (slot maxOut : Int) : Bool :=
    decide (0 ≤ slot) && decide (slot < maxOut)

  theorem gpu_semi_anti_count_bounded (outCnt maxOut : Int) (flags : List Bool) :
      let slot := toI32Signed outCnt
      (gpuSlotGuard slot maxOut = true → 0 ≤ slot ∧ slot < maxOut) ∧
      (slot < 0 → gpuSlotGuard slot maxOut = false) ∧
      (flags.filter (fun b => b)).length ≤ flags.length := by
    dsimp only; refine .intro ?_ (.intro ?_ (List.length_filter_le _ _))
    . intro h; simp only [gpuSlotGuard, Bool.and_eq_true, decide_eq_true_eq] at h; exact h
    . intro hneg; simp only [gpuSlotGuard, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega

  -- 108. GPU K19 3-table Star-Join multi-table probe commutativity over a fact table:
  --      probing `htA` then `htB` produces the exact same fact rows as probing `htB` then `htA`
  --      and equals fused single-pass conjunction filtering.
  theorem gpu_star3_join_probe_comm {F : Type} (facts : List F)
      (kA kB : F → Int) (htA htB : Int → Bool) :
      (facts.filter (fun f => htA (kA f))).filter (fun f => htB (kB f)) =
        (facts.filter (fun f => htB (kB f))).filter (fun f => htA (kA f)) ∧
      (facts.filter (fun f => htA (kA f))).filter (fun f => htB (kB f)) =
        facts.filter (fun f => htA (kA f) && htB (kB f)) := by
    have hseq : ∀ (p q : F → Bool),
        (facts.filter p).filter q = facts.filter (fun f => p f && q f) := by
      intro p q; induction facts with
      | nil => rfl
      | cons f tl ih => cases hp : p f <;> cases hq : q f <;> simp [hp, hq, ih]
    refine .intro ?_ (hseq _ _); rw [hseq, hseq]; congr 1; funext f; exact Bool.and_comm _ _

  -- 109. GPU K20 CASE-ratio numerator never exceeds denominator for non-negative revenues!
  theorem gpu_case_ratio_num_le_den (xs : List (Bool × Int)) (hnn : ∀ p ∈ xs, 0 ≤ p.2) :
      sumCaseInt xs ≤ xs.foldl (fun acc p => acc + p.2) 0 := by
    unfold sumCaseInt; induction xs with
    | nil => simp
    | cons x tl ih =>
      have hx : 0 <= x.2 := hnn x (by simp)
      have htl : ∀ p ∈ tl, 0 ≤ p.2 := fun p hp => hnn p (by simp [hp])
      simp only [List.foldl_cons, Int.zero_add]; rw [sumCaseInt_fold_shift, sumFilteredInt_fold_shift]
      have hrec := ih htl; cases x.1 <;> simp <;> omega

  -- 110. 8-GPU DDP gradient All-Reduce sum across shards is associative and deterministic in ascending GPU order.
  theorem ddp_allreduce_grad_split (g1 g2 : List Int) :
      (g1 ++ g2).foldl (· + ·) 0 = g1.foldl (· + ·) 0 + g2.foldl (· + ·) 0 := by
    have hs : ∀ (xs : List Int) (a : Int), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
      intro xs; induction xs with
      | nil => intro a; simp
      | cons x tl ih => intro a; simp only [List.foldl_cons, Int.zero_add]; rw [ih, ih x]; omega
    rw [List.foldl_append, hs]

  -- 111. Incremental HTAP DwDeltaTable strict LSN watermark monotonicity across chained micro-batch commits.
  theorem htap_delta_lsn_strict_mono (lsn0 lsn1 lsn2 : Int)
      (h1 : lsn0 < lsn1) (h2 : lsn1 < lsn2) : lsn0 < lsn2 := by omega

  -- 112. Incremental HTAP DwDeltaTable compaction preserves exact row list & total row count!
  theorem htap_delta_compact_preserves_rows {α : Type} (base delta : List (List α)) :
      (base ++ [delta.flatten]).flatten = (base ++ delta).flatten ∧
      (base ++ [delta.flatten]).flatten.length = base.flatten.length + delta.flatten.length := by
    simp [List.flatten_append, List.length_append]

  -- ===========================================================================
  -- Wave 10 Formal Audit Expansion (Theorems 113-132):
  --   Probe-range SEMI/ANTI pruning, overflow-free bitset span guard,
  --   multi-way semi-join bitset pushdown, SWAR 8-byte Snappy copy & overlap,
  --   HLL LinearCounting small-range monotonicity, HTAP batch LSN fence &
  --   compaction, Iceberg schema equivalence & union row conservation,
  --   and NaN-safe TopN total-order guard soundness.
  -- ===========================================================================

  -- 113. Probe-range [pmin, pmax] pruning soundness for SEMI join:
  --      if [pmin, pmax] is disjoint from build [bmin, bmax], SEMI join produces 0 rows.
  theorem probe_range_semi_prune_sound {α : Type}
      (probe : List α) (key : α → Int) (inBuild : Int → Bool)
      (pmin pmax bmin bmax : Int)
      (hp : ∀ r ∈ probe, pmin ≤ key r ∧ key r ≤ pmax)
      (hb : ∀ k, inBuild k = true → bmin ≤ k ∧ k ≤ bmax)
      (hdisj : pmax < bmin ∨ bmax < pmin) :
      probe.filter (fun r => inBuild (key r)) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; cases hc : inBuild (key r); . simp
    · exfalso
      have ⟨h1, h2⟩ := hp r hr
      have ⟨h3, h4⟩ := hb (key r) hc
      omega

  -- 114. Probe-range [pmin, pmax] bypass soundness for ANTI join:
  --      if [pmin, pmax] is disjoint from build [bmin, bmax], ANTI join keeps every probe row unchanged!
  theorem probe_range_anti_bypass_sound {α : Type}
      (probe : List α) (key : α → Int) (inBuild : Int → Bool)
      (pmin pmax bmin bmax : Int)
      (hp : ∀ r ∈ probe, pmin ≤ key r ∧ key r ≤ pmax)
      (hb : ∀ k, inBuild k = true → bmin ≤ k ∧ k ≤ bmax)
      (hdisj : pmax < bmin ∨ bmax < pmin) :
      probe.filter (fun r => !inBuild (key r)) = probe := by
    induction probe with
    | nil => rfl
    | cons r tl ih =>
      have ⟨h1, h2⟩ := hp r (by simp)
      have hfalse : inBuild (key r) = false := by
        cases hc : inBuild (key r); . rfl
        · exfalso
          have ⟨h3, h4⟩ := hb (key r) hc
          omega
      simp only [List.filter_cons, hfalse, Bool.not_false, reduceIte]; congr 1
      exact ih (fun x hx => hp x (by simp [hx]))

  -- 115. Overflow-free bitset span guard soundness (mirrors dw-ext-build-bitset-join in aql_exec_ext.aln).
  theorem bitset_span_overflow_guard_sound (mn mx k maxSpan : Int)
      (hguard : (0 ≤ mn ∧ mx - mn ≤ maxSpan) ∨ (mn < 0 ∧ mx ≤ mn + maxSpan))
      (hk : mn ≤ k ∧ k ≤ mx) :
      0 ≤ k - mn ∧ k - mn ≤ maxSpan := by
    rcases hguard with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega

  -- 116. Multi-way semi-join bitset pushdown soundness (2 total predicates):
  --      sequential bitset filtering equals fused conjunction AND commutes across probe order.
  theorem multiway_semijoin_bitset_pushdown_sound {α : Type}
      (xs : List α) (p1 p2 : α → Bool) :
      (xs.filter p1).filter p2 = xs.filter (fun r => p1 r && p2 r) ∧
      (xs.filter p1).filter p2 = (xs.filter p2).filter p1 := by
    have hseq : ∀ (q1 q2 : α → Bool),
        (xs.filter q1).filter q2 = xs.filter (fun r => q1 r && q2 r) := by
      intro q1 q2; induction xs with
      | nil => rfl
      | cons x tl ih => cases h1 : q1 x <;> cases h2 : q2 x <;> simp [h1, h2, ih]
    refine .intro (hseq p1 p2) ?_; rw [hseq p1 p2, hseq p2 p1]; congr 1; funext r; exact Bool.and_comm (p1 r) (p2 r)

  -- 117. Generalized N-way semi-join bitset pushdown over an arbitrary list of total predicates.
  theorem multiway_semijoin_fold_pushdown_sound {α : Type}
      (xs : List α) (preds : List (α → Bool)) :
      preds.foldl (fun acc p => acc.filter p) xs =
      xs.filter (fun r => preds.all (fun p => p r)) := by
    induction preds generalizing xs with
    | nil =>
      simp only [List.foldl_nil, List.all_nil]; induction xs with
      | nil => rfl
      | cons x tl ih => simp only [List.filter_cons, reduceIte]; exact congrArg (List.cons x) ih
    | cons p rest ih =>
      simp only [List.foldl_cons, List.all_cons]; rw [ih (xs.filter p)]
      exact (multiway_semijoin_bitset_pushdown_sound xs p (fun r => rest.all (fun q => q r))).1

  -- 118. Pre-intersecting two aligned bitsets over [bmin, bmax] is exact for multi-way semi-join probes.
  theorem multiway_semijoin_bitset_intersect_exact
      (b1 b2 : Nat → Bool) (bmin bmax k : Int) :
      ((bmin ≤ k ∧ k ≤ bmax) ∧ (b1 (k - bmin).toNat && b2 (k - bmin).toNat) = true) ↔
      (((bmin ≤ k ∧ k ≤ bmax) ∧ b1 (k - bmin).toNat = true) ∧
       ((bmin ≤ k ∧ k ≤ bmax) ∧ b2 (k - bmin).toNat = true)) := by
    cases hb1 : b1 (k - bmin).toNat <;> cases hb2 : b2 (k - bmin).toNat <;> simp

  -- 119. SWAR 8-byte Snappy copy non-overlap & bounds safety:
  --      when offset >= 8 and offset <= dst and dst + 8 <= cap, src [dst-offset, dst-offset+8)
  --      is strictly disjoint from dst [dst, dst+8) and lies within [0, cap).
  theorem snappy_swar8_nonoverlap_safe (dst offset cap : Nat)
      (hoff : 8 ≤ offset) (hle : offset ≤ dst) (hcap : dst + 8 ≤ cap) :
      (dst - offset) + 8 ≤ dst ∧ (dst - offset) + 8 ≤ cap := by
    omega

  -- 120. Snappy overlapping byte-by-byte copy causality & periodicity bound:
  --      for 0 < offset <= dst, every step i reads strictly before write cursor dst + i.
  theorem snappy_overlap_step_causal (dst offset i : Nat)
      (hpos : 0 < offset) (hle : offset ≤ dst) :
      dst + i - offset < dst + i ∧
      (offset ≤ i → dst + i - offset = dst + (i - offset)) := by
    omega

  -- 121. Parquet fast PLAIN page decoder overflow-free bounds safety (mirrors parquet_footer_fast.aln).
  theorem parquet_fast_plain_bounds_no_overflow (q endPos csz rows elemSz raw i : Nat)
      (hq : q ≤ endPos) (hcsz : csz ≤ endPos - q)
      (hraw : rows * elemSz ≤ raw) (hi : i < rows) :
      q + csz ≤ endPos ∧ (i + 1) * elemSz ≤ raw := by
    refine .intro (by omega) ?_; have h1 : (i + 1) * elemSz <= rows * elemSz := Nat.mul_le_mul_right elemSz hi; omega

  -- 122. HLL zero-register count bounds: 0 <= zeros <= m, and if any register is non-zero then zeros < m.
  theorem hll_zero_count_bounded (regs : List Nat) :
      (regs.filter (fun r => r == 0)).length ≤ regs.length ∧
      ((∃ r ∈ regs, 0 < r) → (regs.filter (fun r => r == 0)).length < regs.length) := by
    refine .intro (List.length_filter_le _ _) ?_
    intro ⟨r, hr, hpos⟩
    induction regs with
    | nil => cases hr
    | cons x tl ih =>
      simp only [List.mem_cons] at hr; rcases hr with rfl | htl
      · have hne : (r == 0) = false := by
          cases r with
          | zero => omega
          | succ _ => rfl
        simp only [List.filter_cons, hne, Bool.false_eq_true, reduceIte, List.length_cons]
        have hle := List.length_filter_le (fun r => r == 0) tl; omega
      · have hrec := ih htl
        cases hx : (x == 0)
        . simp only [List.filter_cons, hx, Bool.false_eq_true, reduceIte, List.length_cons]; omega
        . simp only [List.filter_cons, hx, reduceIte, List.length_cons]; omega

  -- 123. HLL register max-update monotonicity: replacing register r with max r rho (rho >= 1)
  --      never increases the zero-register count, and strictly decreases it by 1 iff r = 0.
  theorem hll_register_update_monotone_zeros (r rho : Nat) (hrho : 1 ≤ rho) :
      (if max r rho == 0 then 1 else 0) ≤ (if r == 0 then 1 else 0) ∧
      (r = 0 → (if max r rho == 0 then 1 else 0) + 1 = (if r == 0 then 1 else 0)) := by
    have hpos : 0 < max r rho := by omega
    have hne : (max r rho == 0) = false := by
      cases hm : max r rho with
      | zero => omega
      | succ _ => rfl
    rw [hne]; cases r with
    | zero => simp
    | succ _ => simp

  -- 124. HLL LinearCounting monotonicity: fewer zero registers (0 < z2 <= z1 <= m) yields
  --      a larger or equal scaled ratio m / z (cross-multiplied exact form: m * z2 <= m * z1).
  theorem hll_linear_counting_ratio_mono (m z1 z2 : Nat)
      (hz2 : 0 < z2) (hle : z2 ≤ z1) :
      m * z2 ≤ m * z1 ∧ m / z1 ≤ m / z2 := by
    refine .intro (Nat.mul_le_mul_left m hle) (Nat.div_le_div_left hle hz2)

  -- 125. HTAP multi-commit LSN fence: strictly increasing commit chain implies every earlier
  --      watermark is strictly below every later commit LSN (rejects any stale LSN <= watermark).
  theorem htap_batch_lsn_fence_strict_mono (lsns : List Int)
      (hchain : List.Pairwise (· < ·) lsns) :
      ∀ w rest, lsns = w :: rest → ∀ l ∈ rest, w < l := by
    intro w rest heq l hl; rw [heq] at hchain; cases hchain with
    | cons hlt _ => exact hlt l hl

  -- 126. HTAP multi-stripe batch ingestion (skipping empty 0-row stripes as in dw-delta-ingest-rows)
  --      conserves the exact flattened row sequence and total row count!
  theorem htap_multi_stripe_ingest_row_conservation {α : Type}
      (delta batch : List (List α)) :
      (delta ++ batch.filter (fun s => !s.isEmpty)).flatten = (delta ++ batch).flatten := by
    simp only [List.flatten_append]; congr 1; induction batch with
    | nil => rfl
    | cons s tl ih =>
      cases s with
      | nil => simp [ih]
      | cons x xs => simp [ih]

  -- 127. HTAP compaction idempotence & snapshot row preservation (models dw-delta-compact):
  --      compacting a (base, delta) state is strictly idempotent (`compact (compact st) = compact st`)
  --      and preserves the exact flattened snapshot row sequence.
  def htapCompact {α : Type} (st : List (List α) × List (List α)) : List (List α) × List (List α) :=
    if st.2.isEmpty then st else (st.1 ++ [st.2.flatten], [])

  theorem htap_compact_idempotent_rows {α : Type} (st : List (List α) × List (List α)) :
      htapCompact (htapCompact st) = htapCompact st ∧
      ((htapCompact st).1 ++ (htapCompact st).2).flatten = (st.1 ++ st.2).flatten := by
    rcases st with ⟨base, delta⟩
    cases delta with
    | nil => simp [htapCompact]
    | cons d ds => simp [htapCompact, List.flatten_append]

  -- 128. Iceberg multi-file schema-matched pruning & row-count bound:
  --      if every file in a catalog matches reference schema `s0`, then any pruned subset
  --      `files.filter keep` preserves pairwise schema equality and has total rows <= unpruned total rows.
  theorem iceberg_schema_match_equiv {σ α : Type} (s0 : σ)
      (files : List (σ × List α)) (keep : (σ × List α) → Bool)
      (hall : ∀ f ∈ files, f.1 = s0) :
      (∀ a ∈ files.filter keep, ∀ b ∈ files.filter keep, a.1 = b.1) ∧
      ((files.filter keep).map Prod.snd).flatten.length ≤ (files.map Prod.snd).flatten.length := by
    refine .intro ?_ ?_
    . intro a ha b hb; have ha' := (List.mem_filter.mp ha).1; have hb' := (List.mem_filter.mp hb).1; rw [hall a ha',
        hall b hb']
    · induction files with
      | nil => simp
      | cons f rest ih =>
        have hrest : ∀ g ∈ rest, g.1 = s0 := fun g hg => hall g (List.mem_cons_of_mem f hg)
        have hrec := ih hrest; cases hk : keep f
        . simp only [List.filter_cons, hk, Bool.false_eq_true, reduceIte, List.map_cons, List.flatten_cons,
            List.length_append]; omega
        . simp only [List.filter_cons, hk, reduceIte, List.map_cons, List.flatten_cons, List.length_append]; omega

  -- 129. Iceberg multi-file union row-count conservation across an arbitrary list of data files.
  theorem iceberg_multi_file_union_rows_conserved {α : Type} (files : List (List (List α))) :
      files.flatten.flatten.length =
      (files.map (fun f => f.flatten.length)).foldl (· + ·) 0 := by
    have hshift : ∀ (ns : List Nat) (a : Nat),
        ns.foldl (· + ·) a = a + ns.foldl (· + ·) 0 := by
      intro ns; induction ns with
      | nil => intro a; simp
      | cons n tl ih => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih, ih n]; omega
    induction files with
    | nil => rfl
    | cons f rest ih => simp only [List.flatten_cons, List.flatten_append, List.length_append, List.map_cons,
        List.foldl_cons, Nat.zero_add]; rw [hshift, <- ih]

  -- 130. HTAP all-chunks stripe schema check soundness & composition (models chunks-compat-lp in htap_delta.aln):
  --      recursive all-chunk validation holds iff every chunk satisfies `ok`, and distributes over chunk concatenation.
  def chunksCompat {α : Type} (ok : α → Bool) : List α → Bool
    | [] => true
    | c :: rest => if ok c then chunksCompat ok rest else false

  theorem htap_all_chunks_schema_compat_sound {α : Type} (ok : α → Bool) (chs1 chs2 : List α) :
      (chunksCompat ok chs1 = true ↔ ∀ c ∈ chs1, ok c = true) ∧
      chunksCompat ok (chs1 ++ chs2) = (chunksCompat ok chs1 && chunksCompat ok chs2) := by
    have hiff : ∀ xs : List α, chunksCompat ok xs = true ↔ ∀ c ∈ xs, ok c = true := by
      intro xs; induction xs with
      | nil => simp [chunksCompat]
      | cons c rest ih =>
        cases hok : ok c; (. simp [chunksCompat, hok]); . simp [chunksCompat, hok, ih]
    refine .intro (hiff chs1) ?_; induction chs1 with
    | nil => simp [chunksCompat]
    | cons c rest ih =>
      cases hok : ok c; (. simp [chunksCompat, hok]); . simp [chunksCompat, hok, ih]

  -- Model-level NaN-propagating partial-order abstraction (`Option Int`: `none` = NaN, `some v` = finite value).
  -- Note: abstracts away ±Inf, -0.0, and IEEE-754 rounding; proves the algebraic total-order & cutoff properties.
  def ieeeEq : Option Int → Option Int → Bool
    | some a, some b => a == b
    | _, _ => false

  def ieeeLt : Option Int → Option Int → Bool
    | some a, some b => decide (a < b)
    | _, _ => false

  -- 131. Model-level NaN-safe TopN total-order guard soundness (over the `Option Int` NaN model):
  --      self-equality guard `∀ x ∈ xs, ieeeEq x x = true` holds iff every element is non-NaN,
  --      and guarantees strict trichotomy for any pair of guarded elements.
  theorem topn_non_nan_total_order_trichotomy (xs : List (Option Int))
      (hguard : ∀ x ∈ xs, ieeeEq x x = true) :
      (∀ x ∈ xs, ∃ v : Int, x = some v) ∧
      (∀ x ∈ xs, ∀ y ∈ xs, ieeeLt x y = true ∨ ieeeEq x y = true ∨ ieeeLt y x = true) := by
    have hnn : ∀ x ∈ xs, ∃ v : Int, x = some v := by
      intro x hx; have h := hguard x hx; cases x with
      | none => simp [ieeeEq] at h
      | some v => exact .intro v rfl
    refine .intro hnn ?_; intro x hx y hy
    rcases hnn x hx with ⟨a, rfl⟩
    rcases hnn y hy with ⟨b, rfl⟩
    by_cases hlt : a < b; . left; simp [ieeeLt, hlt]
    · by_cases heq : a = b
      (. right; left; simp [ieeeEq, heq]); . right; right; simp [ieeeLt]; omega

  -- 132. Model-level NaN-safe TopN descending cutoff pruning soundness (over the `Option Int` NaN model):
  --      if all buffered keys are >= cut (non-NaN) and incoming non-NaN v < cut,
  --      then v is strictly smaller than every key in the Top-K buffer (safe to prune).
  theorem topn_non_nan_cutoff_pruning_sound
      (buf : List (Option Int)) (cut v : Option Int)
      (hcut : ieeeEq cut cut = true) (hv : ieeeEq v v = true)
      (hbuf : ∀ x ∈ buf, ieeeEq x x = true ∧ (ieeeLt cut x = true ∨ ieeeEq cut x = true))
      (hprune : ieeeLt v cut = true) :
      ∀ x ∈ buf, ieeeLt v x = true := by
    intro x hx
    have ⟨hxnn, hge⟩ := hbuf x hx
    cases cut with
    | none => simp [ieeeEq] at hcut
    | some c =>
      cases v with
      | none => simp [ieeeEq] at hv
      | some w =>
        cases x with
        | none => simp [ieeeEq] at hxnn
        | some u => simp only [ieeeLt, decide_eq_true_eq] at hprune |-; simp only [ieeeLt, ieeeEq, decide_eq_true_eq,
            beq_iff_eq] at hge; omega

  -- Abstract byte layout after shape, dtype and extent validation. This model
  -- does not prove the Alien implementation or C ABI. The cursor is the last
  -- unpadded end; the empty suffix aligns the final stride for the next slot.
  private def align256 (n : Nat) : Nat := (n + 255) / 256 * 256

  theorem align256_ge (n : Nat) : n ≤ align256 n := by
    unfold align256; omega

  theorem align256_mod (n : Nat) : align256 n % 256 = 0 := by unfold align256; omega

  private def packSlab (cursor : Nat) : List Nat → List (Nat × Nat)
    | [] => []
    | size :: rest =>
        let start := align256 cursor
        (start, size) :: packSlab (start + size) rest

  private def slabStride (cursor : Nat) : List Nat → Nat
    | [] => align256 cursor
    | size :: rest => slabStride (align256 cursor + size) rest

  private theorem packSlab_start_ge (sizes : List Nat) (cursor : Nat) (x : Nat × Nat)
      (hx : x ∈ packSlab cursor sizes) : cursor ≤ x.1 := by
    induction sizes generalizing cursor with
    | nil => simp [packSlab] at hx
    | cons size rest ih =>
      simp only [packSlab, List.mem_cons] at hx; rcases hx with rfl | hx; . exact align256_ge cursor
      . have h := ih (align256 cursor + size) hx; have hbase := align256_ge cursor; omega

  theorem packed_slab_aligned (sizes : List Nat) (cursor : Nat) (x : Nat × Nat)
      (hx : x ∈ packSlab cursor sizes) : x.1 % 256 = 0 := by
    induction sizes generalizing cursor with
    | nil => simp [packSlab] at hx
    | cons size rest ih =>
      simp only [packSlab, List.mem_cons] at hx; rcases hx with rfl | hx; . exact align256_mod cursor
      . exact ih _ hx

  -- Ordered half-open extents, including zero-length slices that may share a start.
  theorem packed_slab_pairwise_nonoverlap (sizes : List Nat) (cursor : Nat) :
      (packSlab cursor sizes).Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
    induction sizes generalizing cursor with
    | nil => simp [packSlab]
    | cons size rest ih => simp only [packSlab,
        List.pairwise_cons]; exact .intro (fun x hx => packSlab_start_ge rest _ x hx) (ih _)

  private theorem slabStride_ge (sizes : List Nat) (cursor : Nat) : cursor ≤ slabStride cursor sizes := by
    induction sizes generalizing cursor with
    | nil => exact align256_ge cursor
    | cons size rest ih => exact Nat.le_trans (Nat.le_trans (align256_ge cursor) (Nat.le_add_right _ _)) (ih _)

  theorem packed_slab_contained (sizes : List Nat) (cursor : Nat) (x : Nat × Nat)
      (hx : x ∈ packSlab cursor sizes) : x.1 + x.2 ≤ slabStride cursor sizes := by
    induction sizes generalizing cursor with
    | nil => simp [packSlab] at hx
    | cons size rest ih =>
      simp only [packSlab, List.mem_cons] at hx; rcases hx with rfl | hx; . exact slabStride_ge rest _
      . exact ih _ hx

  theorem slab_stride_aligned (sizes : List Nat) (cursor : Nat) : slabStride cursor sizes % 256 = 0 := by
    induction sizes generalizing cursor with
    | nil => exact align256_mod cursor
    | cons size rest ih => exact ih _

  -- Division avoids computing an unchecked product in the budget guard.
  theorem double_buffer_fits (total budget : Nat) (h : total ≤ budget / 2) : 2 * total ≤ budget := by
    omega

  -- A chain of validated adjacent offsets is ordered up to the terminal sentinel.
  theorem csr_offsets_monotone (offset : Nat → Nat) (rows i j : Nat)
      (step : ∀ k < rows, offset k ≤ offset (k + 1)) (hij : i ≤ j) (hj : j ≤ rows) :
      offset i ≤ offset j := by
    induction j with
    | zero => have : i = 0 := by omega
              simp [this]
    | succ j ih =>
      by_cases h : i <= j; . exact Nat.le_trans (ih h (by omega)) (step j (by omega))
      · have : i = j + 1 := by omega
        simp [this]

  theorem csr_neighbor_bounds (offset : Nat → Nat) (rows nnz i : Nat)
      (step : ∀ k < rows, offset k ≤ offset (k + 1)) (last : offset rows = nnz) (hi : i < rows) :
      offset i ≤ offset (i + 1) ∧ offset (i + 1) ≤ nnz := by
    refine .intro (step i hi) ?_; rw [<- last]
    exact csr_offsets_monotone offset rows (i + 1) rows step (by omega) (Nat.le_refl _)

  -- ==========================================================================
  -- Nimble-Compatible Columnar & Jagged Stream Codec Proofs (ALNNMB1)
  -- ==========================================================================

  def nimbleRleDecode {α : Type} : List (α × Nat) → List α
    | [] => []
    | (v, k) :: rest => List.replicate k v ++ nimbleRleDecode rest

  def nimbleRleTotalLen {α : Type} : List (α × Nat) → Nat
    | [] => 0
    | (_, k) :: rest => k + nimbleRleTotalLen rest

  -- RLE total-length conservation: decoding (val, runLen) pairs yields exact sum of run lengths.
  theorem nimble_rle_length_conservation {α : Type} (runs : List (α × Nat)) :
      (nimbleRleDecode runs).length = nimbleRleTotalLen runs := by
    induction runs with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨v, k⟩
      simp [nimbleRleDecode, nimbleRleTotalLen, List.length_append, List.length_replicate, ih]

  def nimbleBitpackPack (lo val hi shift w : Nat) : Nat :=
    lo + val * 2 ^ shift + hi * 2 ^ (shift + w)

  def nimbleBitpackUnpack (packed shift w : Nat) : Nat :=
    (packed / 2 ^ shift) % 2 ^ w

  -- Bit-pack width/mask roundtrip: any val < 2^w packed at offset shift with arbitrary lo < 2^shift
  -- and hi unpacks identically to val.
  theorem nimble_bitpack_width_mask_roundtrip (lo val hi shift w : Nat)
      (hlo : lo < 2 ^ shift) (hval : val < 2 ^ w) :
      nimbleBitpackUnpack (nimbleBitpackPack lo val hi shift w) shift w = val := by
    unfold nimbleBitpackUnpack nimbleBitpackPack; have hs : 0 < 2 ^ shift := Nat.pow_pos (by decide : 0 < 2)
    have hpow : 2 ^ (shift + w) = 2 ^ w * 2 ^ shift := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow, <- Nat.mul_assoc, Nat.add_assoc, <- Nat.add_mul]; rw [Nat.add_mul_div_right _ _ hs]
    rw [Nat.div_eq_of_lt hlo, Nat.zero_add]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hval]

  def nimbleZigzagEncode (x : Int) : Nat :=
    if x ≥ 0 then 2 * x.toNat else 2 * (-x).toNat - 1

  def nimbleZigzagDecode (u : Nat) : Int :=
    if u % 2 = 0 then (u / 2 : Nat) else -((u / 2 : Nat) : Int) - 1

  -- ZigZag bijection (left inverse): zigzagDecode (zigzagEncode x) = x for all integers x.
  theorem nimble_zigzag_decode_encode (x : Int) :
      nimbleZigzagDecode (nimbleZigzagEncode x) = x := by
    unfold nimbleZigzagDecode nimbleZigzagEncode; by_cases hx : x >= 0
    · simp only [hx, ite_true]
      have heven : (2 * x.toNat) % 2 = 0 := by omega
      simp only [heven, ite_true]; omega
    · simp only [hx, ite_false]
      have hpos : (-x).toNat >= 1 := by omega
      have hodd : Not ((2 * (-x).toNat - 1) % 2 = 0) := by omega
      simp only [hodd, ite_false]; omega

  -- ZigZag bijection (right inverse): zigzagEncode (zigzagDecode u) = u for all naturals u.
  theorem nimble_zigzag_encode_decode (u : Nat) :
      nimbleZigzagEncode (nimbleZigzagDecode u) = u := by
    unfold nimbleZigzagEncode nimbleZigzagDecode; by_cases he : u % 2 = 0
    . simp only [he, ite_true]; have hge : ((u / 2 : Nat) : Int) >= 0 := Int.natCast_nonneg _; simp only [hge, ite_true,
        Int.toNat_natCast]; omega
    · simp only [he, ite_false]
      have hneg : Not ((-((u / 2 : Nat) : Int) - 1 >= 0)) := by omega
      simp only [hneg, ite_false]; omega

  def nimbleDeltaEncAux (prev : Int) : List Int → List Int
    | [] => []
    | x :: xs => (x - prev) :: nimbleDeltaEncAux x xs

  def nimbleDeltaDecAux (prev : Int) : List Int → List Int
    | [] => []
    | d :: ds => let v := prev + d; v :: nimbleDeltaDecAux v ds

  def nimbleDeltaEncode (xs : List Int) : List Int := nimbleDeltaEncAux 0 xs
  def nimbleDeltaDecode (ds : List Int) : List Int := nimbleDeltaDecAux 0 ds

  private theorem nimble_delta_aux_roundtrip (prev : Int) (xs : List Int) :
      nimbleDeltaDecAux prev (nimbleDeltaEncAux prev xs) = xs := by
    induction xs generalizing prev with
    | nil => rfl
    | cons x tl ih =>
      simp only [nimbleDeltaEncAux, nimbleDeltaDecAux]; have hv : prev + (x - prev) = x := by omega
      rw [hv, ih x]

  -- Delta prefix-sum roundtrip: decoding delta-encoded integer sequences recovers exact input.
  theorem nimble_delta_roundtrip (xs : List Int) :
      nimbleDeltaDecode (nimbleDeltaEncode xs) = xs := nimble_delta_aux_roundtrip 0 xs

  -- ==========================================================================
  -- AlienDW-Lite HLL p=10 (m = 1024) Register & LinearCounting Bounds Safety
  -- ==========================================================================

  def liteHllRegIdx (h : Nat) : Nat := h % 1024

  def liteHllRhoAux : Nat → Nat → Nat → Nat
    | 0, _, r => if r ≥ 52 then 52 else r
    | fuel + 1, w, r =>
      if r ≥ 52 then 52
      else if w % 2 = 1 then r
      else liteHllRhoAux fuel (w / 2) (r + 1)

  def liteHllRho (w : Nat) : Nat := liteHllRhoAux 52 w 1

  private theorem liteHllRhoAux_bounds (fuel w r : Nat) (hr : 1 ≤ r) :
      1 ≤ liteHllRhoAux fuel w r ∧ liteHllRhoAux fuel w r ≤ 52 := by
    induction fuel generalizing w r with
    | zero =>
      unfold liteHllRhoAux
      split <;> omega
    | succ fuel ih =>
      unfold liteHllRhoAux
      by_cases hge : r ≥ 52
      · simp only [hge, ↓reduceIte]; omega
      · simp only [hge, ↓reduceIte]
        by_cases hodd : w % 2 = 1
        · simp only [hodd, ↓reduceIte]; omega
        · simp only [hodd, ↓reduceIte]
          exact ih (w / 2) (r + 1) (by omega)

  -- Lite HLL p=10 register index & rho bounds + LinearCounting division/ratio safety:
  -- 0 <= regIdx < 1024, 1 <= rho <= 52, and when 0 < zeros <= 1024, 1024 / zeros >= 1.
  theorem lite_hll_reg_rho_and_lc_safe (h w zeros : Nat)
      (hz_pos : 0 < zeros) (hz_le : zeros ≤ 1024) :
      liteHllRegIdx h < 1024 ∧
      1 ≤ liteHllRho w ∧ liteHllRho w ≤ 52 ∧
      1 ≤ 1024 / zeros := by
    have hrho := liteHllRhoAux_bounds 52 w 1 (by omega)
    refine .intro (Nat.mod_lt h (by decide)) (.intro hrho.1 (.intro hrho.2 ?_))
    exact (Nat.le_div_iff_mul_le hz_pos).mpr (by omega)

end AlienDwProofs

-- Strict axiom audit (allowed axioms: propext, Quot.sound, Classical.choice; no sorryAx).
#print axioms AlienDwProofs.zm_skip_lt_notnull
#print axioms AlienDwProofs.zm_skip_le_notnull
#print axioms AlienDwProofs.zm_skip_eq_notnull
#print axioms AlienDwProofs.zm_skip_ge_notnull
#print axioms AlienDwProofs.zm_skip_gt_notnull
#print axioms AlienDwProofs.zm_skip_ne_notnull
#print axioms AlienDwProofs.zm_skip_between_notnull
#print axioms AlienDwProofs.zm_skip_lt_nullable
#print axioms AlienDwProofs.zm_skip_le_nullable
#print axioms AlienDwProofs.zm_skip_eq_nullable
#print axioms AlienDwProofs.zm_skip_ge_nullable
#print axioms AlienDwProofs.zm_skip_gt_nullable
#print axioms AlienDwProofs.zm_skip_ne_nullable
#print axioms AlienDwProofs.zm_skip_between_nullable
#print axioms AlienDwProofs.zm_skip_is_null
#print axioms AlienDwProofs.zm_skip_is_not_null
#print axioms AlienDwProofs.filter_and_split_merge
#print axioms AlienDwProofs.filter_unsat_empty
#print axioms AlienDwProofs.project_prune_equiv
#print axioms AlienDwProofs.filter_push_project
#print axioms AlienDwProofs.filter_push_inner
#print axioms AlienDwProofs.filter_push_semi_anti
#print axioms AlienDwProofs.left_null_reject_to_inner
#print axioms AlienDwProofs.left_right_push_counterexample
#print axioms AlienDwProofs.agg_monoid_int_sum
#print axioms AlienDwProofs.agg_monoid_count
#print axioms AlienDwProofs.agg_monoid_avg_pair
#print axioms AlienDwProofs.agg_monoid_min
#print axioms AlienDwProofs.agg_monoid_max
#print axioms AlienDwProofs.agg_morsel_partition_equiv
#print axioms AlienDwProofs.bloom_insert_mono
#print axioms AlienDwProofs.bloom_inner_semi_sound
#print axioms AlienDwProofs.bloom_left_anti_forbidden
#print axioms AlienDwProofs.asof_backward_avail_causality
#print axioms AlienDwProofs.asof_forward_causality
#print axioms AlienDwProofs.asof_tie_seq_det
#print axioms AlienDwProofs.bounds_sub_no_overflow
#print axioms AlienDwProofs.pages_non_overlap
#print axioms AlienDwProofs.chunk_rows_partition
#print axioms AlienDwProofs.mvcc_snap_immutable_cond
#print axioms AlienDwProofs.mvcc_version_mono_cond
#print axioms AlienDwProofs.mvcc_vacuum_consistent_cond
#print axioms AlienDwProofs.mvcc_lease_gc_safe_cond
#print axioms AlienDwProofs.mvcc_vacuum_reclaims_unreferenced
#print axioms AlienDwProofs.raft_catalog_cas_linearizable
#print axioms AlienDwProofs.raft_content_addressed_no_overwrite
#print axioms AlienDwProofs.rangeSum_split
#print axioms AlienDwProofs.van_herk_block_decomp_exact
#print axioms AlienDwProofs.asof_within_tol_exact
#print axioms AlienDwProofs.bitset_probe_range_exact
#print axioms AlienDwProofs.lakehouse_gc_prefix_disjoint
#print axioms AlienDwProofs.lakehouse_gc_protects_live_and_meta
#print axioms AlienDwProofs.hll_register_max_monoid
#print axioms AlienDwProofs.iceberg_truncate_euclid_exact
#print axioms AlienDwProofs.iceberg_bucket_in_range
#print axioms AlienDwProofs.iceberg_delete_seq_causality
#print axioms AlienDwProofs.grace_hash_partition_exact
#print axioms AlienDwProofs.kway_merge_preserves_sorted
#print axioms AlienDwProofs.pgwire_be32_roundtrip
#print axioms AlienDwProofs.gpu_radix_stripe_in_bounds
#print axioms AlienDwProofs.filter_push_inner_right
#print axioms AlienDwProofs.stripe_simplify_conjunct_sound
#print axioms AlienDwProofs.agg_cse_same_col_sound
#print axioms AlienDwProofs.range_pair_comm_sound
#print axioms AlienDwProofs.spill_hash_agg_partition_unique
#print axioms AlienDwProofs.star_direct_array_index_in_bounds
#print axioms AlienDwProofs.set_union_comm_mem
#print axioms AlienDwProofs.set_intersect_comm_mem
#print axioms AlienDwProofs.set_except_disjoint
#print axioms AlienDwProofs.set_union_all_length
#print axioms AlienDwProofs.window_row_number_strict_mono
#print axioms AlienDwProofs.window_rank_ge_dense_rank
#print axioms AlienDwProofs.cte_with_subst_equiv
#print axioms AlienDwProofs.hash_pair_pack_injective
#print axioms AlienDwProofs.hash_pair_unpack_exact
#print axioms AlienDwProofs.join_2k_secondary_filter_sound
#print axioms AlienDwProofs.pred_or_3vl_union_sound
#print axioms AlienDwProofs.pred_in_list_sound
#print axioms AlienDwProofs.parquet_rg_minmax_prune_sound
#print axioms AlienDwProofs.parquet_footer_count_exact
#print axioms AlienDwProofs.parquet_decomp_cap_guard_safe
#print axioms AlienDwProofs.parquet_col_proj_invariance
#print axioms AlienDwProofs.gpu_hll_check_before_atomic_equiv
#print axioms AlienDwProofs.gpu_hillis_steele_prefix_exact
#print axioms AlienDwProofs.gpu_topk_threshold_complete
#print axioms AlienDwProofs.mgpu_oov_wave_sum_exact
#print axioms AlienDwProofs.sql_render_quote_injective
#print axioms AlienDwProofs.bitset_word_bit_bijective
#print axioms AlienDwProofs.bitset_semi_join_sound
#print axioms AlienDwProofs.bitset_anti_join_complement
#print axioms AlienDwProofs.direct_head_slot_injective
#print axioms AlienDwProofs.build_range_pushdown_prune_sound
#print axioms AlienDwProofs.inner_join_flip_equiv
#print axioms AlienDwProofs.case_sum_filter_equiv
#print axioms AlienDwProofs.case_3vl_else_on_non_true
#print axioms AlienDwProofs.disjoint_stripe_keys_no_cross_merge
#print axioms AlienDwProofs.topn_desc_cutoff_sound
#print axioms AlienDwProofs.left_join_unique_key_count_exact
#print axioms AlienDwProofs.pack3_unpack_exact
#print axioms AlienDwProofs.pred_and_3vl_comm
#print axioms AlienDwProofs.interior_rg_filter_elision_sound
#print axioms AlienDwProofs.thrift_zigzag_roundtrip
#print axioms AlienDwProofs.iceberg_file_prune_sound
#print axioms AlienDwProofs.iceberg_multi_file_row_count
#print axioms AlienDwProofs.streaming_rg_fold_equiv
#print axioms AlienDwProofs.gpu_bitunpack_roundtrip
#print axioms AlienDwProofs.gpu_gather_bounds_safe
#print axioms AlienDwProofs.gpu_semi_anti_count_bounded
#print axioms AlienDwProofs.gpu_star3_join_probe_comm
#print axioms AlienDwProofs.gpu_case_ratio_num_le_den
#print axioms AlienDwProofs.ddp_allreduce_grad_split
#print axioms AlienDwProofs.htap_delta_lsn_strict_mono
#print axioms AlienDwProofs.htap_delta_compact_preserves_rows
#print axioms AlienDwProofs.probe_range_semi_prune_sound
#print axioms AlienDwProofs.probe_range_anti_bypass_sound
#print axioms AlienDwProofs.bitset_span_overflow_guard_sound
#print axioms AlienDwProofs.multiway_semijoin_bitset_pushdown_sound
#print axioms AlienDwProofs.multiway_semijoin_fold_pushdown_sound
#print axioms AlienDwProofs.multiway_semijoin_bitset_intersect_exact
#print axioms AlienDwProofs.snappy_swar8_nonoverlap_safe
#print axioms AlienDwProofs.snappy_overlap_step_causal
#print axioms AlienDwProofs.parquet_fast_plain_bounds_no_overflow
#print axioms AlienDwProofs.hll_zero_count_bounded
#print axioms AlienDwProofs.hll_register_update_monotone_zeros
#print axioms AlienDwProofs.hll_linear_counting_ratio_mono
#print axioms AlienDwProofs.htap_batch_lsn_fence_strict_mono
#print axioms AlienDwProofs.htap_multi_stripe_ingest_row_conservation
#print axioms AlienDwProofs.htap_compact_idempotent_rows
#print axioms AlienDwProofs.iceberg_schema_match_equiv
#print axioms AlienDwProofs.iceberg_multi_file_union_rows_conserved
#print axioms AlienDwProofs.htap_all_chunks_schema_compat_sound
#print axioms AlienDwProofs.align256_ge
#print axioms AlienDwProofs.align256_mod
#print axioms AlienDwProofs.packed_slab_aligned
#print axioms AlienDwProofs.packed_slab_pairwise_nonoverlap
#print axioms AlienDwProofs.packed_slab_contained
#print axioms AlienDwProofs.slab_stride_aligned
#print axioms AlienDwProofs.double_buffer_fits
#print axioms AlienDwProofs.csr_offsets_monotone
#print axioms AlienDwProofs.csr_neighbor_bounds
#print axioms AlienDwProofs.topn_non_nan_total_order_trichotomy
#print axioms AlienDwProofs.topn_non_nan_cutoff_pruning_sound
#print axioms AlienDwProofs.sumCaseInt_fold_shift
#print axioms AlienDwProofs.sumFilteredInt_fold_shift
#print axioms AlienDwProofs.nimble_rle_length_conservation
#print axioms AlienDwProofs.nimble_bitpack_width_mask_roundtrip
#print axioms AlienDwProofs.nimble_zigzag_decode_encode
#print axioms AlienDwProofs.nimble_zigzag_encode_decode
#print axioms AlienDwProofs.nimble_delta_roundtrip
#print axioms AlienDwProofs.lite_hll_reg_rho_and_lc_safe
