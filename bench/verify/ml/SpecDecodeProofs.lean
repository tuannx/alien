/- Exact correctness model for lossless speculative decoding in
   `lib/ml/spec_decode.aln` (`spec-decode-generate`, `spec-round-loop`,
   `draft-propose-loop`, `verify-draft-loop`, `spec-sample-residual`).

   Pure Lean 4 `Init` only (no Mathlib). What is proved (0 sorry, 0 axiom, 0 admit):
   1. Acceptance test.  `verify-draft-loop` accepts drafted token `x` iff
      `p(x) > 0 ∧ q(x) > 0 ∧ (p(x) ≥ q(x) ∨ u < p(x)/q(x))`.  Discretising the
      Philox variate as an exact uniform integer `u ∈ [0, q(x))`, exactly
      `min(p(x), q(x))` of the `q(x)` outcomes accept (`accept_count`).
   2. Residual mass.  The rejection mass `Σ (q - p)⁺` equals the residual
      normaliser `Z = Σ (p - q)⁺` whenever `Σ p = Σ q` (`reject_mass_eq_residual_mass`),
      `Z = 0` forces `p = q` pointwise (so the code's `p` fallback is exact).
   3. Target distribution preservation.  With integer weights over a common
      denominator `D`, the joint numerator of emitting `x`
      (`accept ∧ x` plus `reject ∧ residual draws x`) is exactly `Z · p(x)`
      over `D · Z` (`out_numerator_eq`), and the rational output probability
      is exactly `p(x) / D` for every token, including `Z = 0`
      (`spec_preserves_target_distribution`).
   4. Residual draw.  The inverse-CDF walk of `draw-residual-loop` maps exactly
      `w_i` of the `Σ w` integer variates to index `i` (`select_count`),
      never selects a zero-weight (non-residual) token, and stays in range.
   5. Greedy (temperature 0) exactness.  For ANY draft model, the multi-round
      speculative loop with `max_new` and history-dependent stopping (EOS ids,
      grammar acceptance, stop strings) emits exactly the sequential greedy
      decode (`spec_loop_eq_seq_decode`).
   6. KV cache conservation.  Draft and target caches modelled as token lists
      with position-checked appends: every step writes at exactly the current
      cache length (no gaps, no overwrite), every truncation keeps the
      committed prefix (eviction-free rollback), and after every round,
      including mid-draft stop, rejection, all-accept bonus, EOS and
      `max_new` boundaries, both caches equal `(prompt ++ emitted).dropLast`,
      so `kv_len = prompt + emitted - 1` (`round_kv_invariant`, `kv_len_conservation`).
   7. Fixnum budget.  The `max_new ≤ FIXMAX - |prompt|` admission guard bounds
      every KV position written by a round strictly below `FIXMAX`.
-/

namespace AlienML.SpecDecode

/-! ## 1. Exact discrete uniform counting -/

/-- Number of integer variates `u < n` satisfying `f`: the exact mass of an event
    under a uniform draw from `[0, n)`. -/
def countBelow (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBelow f n + (if f n then 1 else 0)

theorem countBelow_le (f : Nat → Bool) (n : Nat) : countBelow f n ≤ n := by
  induction n with | zero => exact Nat.le_refl 0 | succ n ih => simp only [countBelow]; split <;> omega

theorem countBelow_congr (f g : Nat → Bool) (n : Nat)
    (h : ∀ u, u < n → f u = g u) : countBelow f n = countBelow g n := by
  induction n with | zero => rfl | succ n ih => simp only [countBelow, ih (fun u hu => h u (by omega)), h n (by omega)]

theorem countBelow_true (n : Nat) : countBelow (fun _ => true) n = n := by induction n <;> simp [countBelow, *]

theorem countBelow_false (n : Nat) : countBelow (fun _ => false) n = 0 := by induction n <;> simp [countBelow, *]

/-- Exactly `min p n` of the variates `u < n` satisfy `u < p`. -/
theorem countBelow_lt (p n : Nat) : countBelow (fun u => decide (u < p)) n = min p n := by
  induction n <;> simp only [countBelow, decide_eq_true_eq, Nat.min_zero, *] <;> split <;> omega

/-- Splitting a uniform range: `[0, a + b)` is `[0, a)` followed by a shifted `[0, b)`. -/
theorem countBelow_add (f : Nat → Bool) (a b : Nat) :
    countBelow f (a + b) = countBelow f a + countBelow (fun u => f (a + u)) b := by
  induction b with | zero => rfl | succ b ih => rw [<- Nat.add_assoc]; simp only [countBelow, ih]; omega

/-! ## 2. The acceptance test of `verify-draft-loop` -/

/-- Integer model of the non-greedy accept test: `u ∈ [0, q)` stands for the
    Philox variate scaled by `q(x)`, so `u / q < p / q ↔ u < p`. -/
def acceptP (px qx u : Nat) : Bool :=
  decide (0 < px) && decide (0 < qx) && (decide (qx ≤ px) || decide (u < px))

/-- Exactly `min(p(x), q(x))` of the `q(x)` equally likely variates accept `x`. -/
theorem accept_count (px qx : Nat) : countBelow (acceptP px qx) qx = min px qx := by
  by_cases hp : px = 0
  . subst hp; rw [countBelow_congr _ (fun _ => false) qx (fun u _ => by simp [acceptP]), countBelow_false]; simp
  by_cases hle : qx <= px
  . rw [countBelow_congr _ (fun _ => true) qx (fun u _ => by simp [acceptP, hle]; omega), countBelow_true]; omega
  . rw [countBelow_congr _ (fun u => decide (u < px)) qx (fun u _ => by simp [acceptP, hle]; omega)]
    exact countBelow_lt px qx

/-- Rejections at `x` are the complementary `q(x) - min(p(x), q(x)) = (q(x) - p(x))⁺`. -/
theorem reject_count (px qx : Nat) :
    qx - countBelow (acceptP px qx) qx = qx - px := by rw [accept_count]; omega

/-- A token the target gives zero mass is never accepted. -/
theorem accept_zero_target (qx u : Nat) : acceptP 0 qx u = false := by simp [acceptP]

/-- When the target dominates the draft the drafted token is always accepted. -/
theorem accept_when_target_dominates (px qx u : Nat) (h0 : 0 < qx) (h : qx ≤ px) :
    acceptP px qx u = true := by simp [acceptP, h0, h]; omega

/-! ## 3. Residual mass and exact target distribution preservation -/

/-- Per-token `(p, q)` integer weights over one vocabulary row. -/
abbrev Row := List (Nat × Nat)

/-- Sum of a weight function over a row. -/
def sumBy (f : Nat × Nat → Nat) : Row → Nat
  | [] => 0
  | e :: es => f e + sumBy f es

def sumP (r : Row) : Nat := sumBy (fun e => e.1) r
def sumQ (r : Row) : Nat := sumBy (fun e => e.2) r
/-- Total accept weight `Σ min(p, q)`. -/
def sumMin (r : Row) : Nat := sumBy (fun e => min e.1 e.2) r
/-- Residual normaliser `Z = Σ max(0, p - q)` computed by `residual-mass`. -/
def resMass (r : Row) : Nat := sumBy (fun e => e.1 - e.2) r
/-- Total rejection weight `Σ (q - min(p, q)) = Σ max(0, q - p)`. -/
def rejMass (r : Row) : Nat := sumBy (fun e => e.2 - e.1) r

theorem sumBy_mem_le (f : Nat × Nat → Nat) (r : Row) (e : Nat × Nat) (h : e ∈ r) :
    f e ≤ sumBy f r := by
  induction r with
  | nil => cases h
  | cons a as ih => simp only [sumBy]; cases h with | head => omega | tail _ h' => have := ih h'; omega

theorem sumBy_eq_zero (f : Nat × Nat → Nat) (r : Row) (h : sumBy f r = 0) :
    ∀ e ∈ r, f e = 0 := by
  intro e he; have := sumBy_mem_le f r e he; omega

/-- `Σ p = Σ min(p, q) + Z`. -/
theorem sumP_split (r : Row) : sumP r = sumMin r + resMass r := by
  induction r with | nil => rfl | cons e es ih => simp only [sumP, sumMin, resMass, sumBy] at *; omega

/-- `Σ q = Σ min(p, q) + Σ (q - p)⁺`. -/
theorem sumQ_split (r : Row) : sumQ r = sumMin r + rejMass r := by
  induction r with | nil => rfl | cons e es ih => simp only [sumQ, sumMin, rejMass, sumBy] at *; omega

/-- When both rows carry the same total mass, the probability of rejecting
    equals the residual normaliser: `Σ (q - p)⁺ = Σ (p - q)⁺`. -/
theorem reject_mass_eq_residual_mass (r : Row) (h : sumP r = sumQ r) :
    rejMass r = resMass r := by have h1 := sumP_split r; have h2 := sumQ_split r; omega

/-- Zero residual mass (the `spec-sample-residual` fallback branch) forces
    `p = q` pointwise, so falling back to `p` is exact. -/
theorem zero_residual_forces_equal (r : Row) (h : sumP r = sumQ r) (hz : resMass r = 0) :
    ∀ e ∈ r, e.1 = e.2 := by
  intro e he; have a : e.1 - e.2 = 0 := sumBy_eq_zero (fun e => e.1 - e.2) r hz e he
  have b : e.2 - e.1 = 0 := sumBy_eq_zero (fun e => e.2 - e.1) r ((reject_mass_eq_residual_mass r h).trans hz) e he
  omega

/-- Zero residual mass also means rejection is impossible. -/
theorem zero_residual_no_reject (r : Row) (h : sumP r = sumQ r) (hz : resMass r = 0) :
    rejMass r = 0 := (reject_mass_eq_residual_mass r h).trans hz

/-- Joint numerator (over `D · Z`) of emitting the token with weights `e`:
    accept-and-`x` (weight `min(p, q)` out of `D`, scaled by `Z`) plus
    reject (weight `Σ (q - p)⁺` out of `D`) times residual `(p - q)⁺` out of `Z`. -/
def outNumerator (r : Row) (e : Nat × Nat) : Nat :=
  min e.1 e.2 * resMass r + rejMass r * (e.1 - e.2)

/-- Core identity: the numerator is exactly `Z · p(x)`. -/
theorem out_numerator_eq (r : Row) (h : sumP r = sumQ r) (e : Nat × Nat) :
    outNumerator r e = resMass r * e.1 := by
  rw [outNumerator, reject_mass_eq_residual_mass r h, Nat.mul_comm (min e.1 e.2), <- Nat.mul_add]; congr 1; omega

/-- Exact rational output probability of the token `e` from one verification
    step: `min(p,q)/D + (R/D) · residual(x)`, where the residual falls back to
    `p/D` exactly when `Z = 0` (as `spec-sample-residual` does). -/
def outProb (r : Row) (e : Nat × Nat) : Rat :=
  let D : Rat := (sumP r : Rat)
  let Z : Rat := (resMass r : Rat)
  (min e.1 e.2 : Nat) / D +
    ((rejMass r : Nat) / D) * (if resMass r = 0 then (e.1 : Rat) / D else ((e.1 - e.2 : Nat) : Rat) / Z)

/-- Lossless speculative decoding: for every token in the vocabulary the output
    probability is exactly the target probability `p(x) / D`. -/
theorem spec_preserves_target_distribution (r : Row) (h : sumP r = sumQ r)
    (e : Nat × Nat) (he : e ∈ r) :
    outProb r e = (e.1 : Rat) / (sumP r : Rat) := by
  unfold outProb
  by_cases hz : resMass r = 0
  . have heq := zero_residual_forces_equal r h hz e he
    have hm : min e.1 e.2 = e.1 := by omega
    simp [hz, zero_residual_no_reject r h hz, hm, Rat.div_def, Rat.add_zero]
  . simp only [hz, ite_false]
    rw [reject_mass_eq_residual_mass r h]
    have hZq : (resMass r : Rat) ≠ 0 := fun h0 => hz (Rat.natCast_inj.mp (by simpa using h0))
    have key' : ((min e.1 e.2 : Nat) : Rat) + ((e.1 - e.2 : Nat) : Rat) = (e.1 : Rat) := by
      rw [← Rat.natCast_add]; congr 1; omega
    grind

/-! ## 4. Inverse-CDF residual draw (`draw-residual-loop`) -/

/-- Integer inverse-CDF walk: the first index whose cumulative weight exceeds
    `u`; zero weights are skipped exactly as `(f64> r 0.0)` skips them. -/
def select : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, u => if u < w then 0 else select ws (u - w) + 1

def total : List Nat → Nat
  | [] => 0
  | w :: ws => w + total ws

/-- Index-safe weight lookup (`0` past the end). -/
def wAt : List Nat → Nat → Nat
  | [], _ => 0
  | w :: _, 0 => w
  | _ :: ws, i + 1 => wAt ws i

theorem select_lt_length (ws : List Nat) (u : Nat) (h : u < total ws) :
    select ws u < ws.length := by
  induction ws generalizing u with | nil => simp [total] at h | cons w ws ih =>
    simp only [select, total, List.length_cons] at *; split; omega; have := ih (u - w) (by omega); omega

/-- The residual draw never emits a token with zero residual weight. -/
theorem select_positive (ws : List Nat) (u : Nat) (h : u < total ws) :
    0 < wAt ws (select ws u) := by
  induction ws generalizing u with | nil => simp [total] at h | cons w ws ih =>
    simp only [select, total] at *; split <;> simp only [wAt] <;> first | omega | exact ih (u - w) (by omega)

/-- Exactness of the inverse-CDF draw: exactly `w_i` of the `Σ w` equally
    likely variates select index `i`. -/
theorem select_count (ws : List Nat) (i : Nat) :
    countBelow (fun u => decide (select ws u = i)) (total ws) = wAt ws i := by
  induction ws generalizing i with | nil => simp [total, countBelow, wAt] | cons w ws ih =>
    rw [total, countBelow_add]
    cases i with
    | zero =>
      rw [countBelow_congr _ (fun _ => true) w (fun u hu => by simp [select, hu]),
        countBelow_congr _ (fun _ => false) (total ws) (fun u _ => by simp [select])]
      simp [countBelow_true, countBelow_false, wAt]
    | succ i =>
      rw [countBelow_congr _ (fun _ => false) w (fun u hu => by simp [select, hu]),
        countBelow_congr _ (fun u => decide (select ws u = i)) (total ws)
          (fun u _ => by simp [select, show Not (w + u < w) by omega])]
      simp [countBelow_false, ih, wAt]

/-! ## 5. Greedy (temperature 0) exact equivalence to sequential decode -/

/-- Sequential greedy decode: `next ctx` is the target argmax after context
    `ctx` (penalties and grammar masks are functions of `ctx`); generation stops
    after `n` tokens or after a token `y` with `eos ctx y`, which covers EOS ids,
    grammar acceptance and stop strings (all deterministic in the history). -/
def seqDecode (next : List Nat → Nat) (eos : List Nat → Nat → Bool) (ctx : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let y := next ctx
    if eos ctx y then [y] else y :: seqDecode next eos (ctx ++ [y]) n

/-- One greedy `verify-draft-loop` round over drafted tokens `xs` with `rem`
    tokens of budget left.  Returns the emitted tokens and whether EOS stopped
    generation.  Accept iff `x = argmax`; a rejection emits the argmax; an
    all-accept round emits the bonus argmax. -/
def verifyRound (next : List Nat → Nat) (eos : List Nat → Nat → Bool) :
    List Nat → List Nat → Nat → List Nat × Bool
  | ctx, [], _ => let y := next ctx; ([y], eos ctx y)
  | ctx, x :: xs, rem =>
    let y := next ctx
    if eos ctx y then ([y], true)
    else if rem ≤ 1 then ([y], false)
    else if x = y then
      let r := verifyRound next eos (ctx ++ [y]) xs (rem - 1)
      (y :: r.1, r.2)
    else ([y], false)

/-- One round emits at least one and at most `rem` tokens, and the emitted
    tokens followed by sequential decoding of the rest is sequential decoding. -/
theorem verifyRound_spec (next : List Nat → Nat) (eos : List Nat → Nat → Bool) (xs ctx : List Nat)
    (rem : Nat) (hrem : 1 ≤ rem) :
    let r := verifyRound next eos ctx xs rem
    1 ≤ r.1.length ∧ r.1.length ≤ rem ∧
    seqDecode next eos ctx rem =
      r.1 ++ (if r.2 then [] else seqDecode next eos (ctx ++ r.1) (rem - r.1.length)) := by
  induction xs generalizing ctx rem with
  | nil => rcases rem with _ | k; omega; cases he : eos ctx (next ctx) <;> simp [verifyRound, seqDecode, he]
  | cons x xs ih =>
    rcases rem with _ | _ | k; omega
    . cases he : eos ctx (next ctx) <;> simp [verifyRound, seqDecode, he]
    cases he : eos ctx (next ctx)
    . by_cases hx : x = next ctx
      . have h := ih (ctx ++ [next ctx]) (k + 1) (by omega)
        simp only [verifyRound, he, hx, ite_true, Bool.false_eq_true, ite_false, Nat.reduceLeDiff] at h |-
        refine And.intro (by simp) (And.intro (by simp; omega) ?_)
        rw [seqDecode]; simp only [he, Bool.false_eq_true, ite_false, List.cons_append]; rw [h.2.2]
        simp [List.append_assoc]
      . simp [verifyRound, hx, seqDecode, he]
    . simp [verifyRound, he, seqDecode]

/-- Multi-round greedy speculative loop (`spec-round-loop`): `draft` is an
    arbitrary draft model proposing `min k rem` tokens from the context. -/
def specLoop (next : List Nat → Nat) (eos : List Nat → Nat → Bool)
    (draft : List Nat → Nat → List Nat) (k : Nat) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, ctx, rem =>
    if rem = 0 then []
    else
      let r := verifyRound next eos ctx (draft ctx (min k rem)) rem
      if r.2 then r.1 else r.1 ++ specLoop next eos draft k fuel (ctx ++ r.1) (rem - r.1.length)

/-- Greedy speculative decoding emits exactly the sequential greedy decode for
    every draft model, prompt, EOS predicate and `max_new` budget. -/
theorem spec_loop_eq_seq_decode (next : List Nat → Nat) (eos : List Nat → Nat → Bool)
    (draft : List Nat → Nat → List Nat) (k fuel : Nat) (ctx : List Nat) (rem : Nat)
    (hfuel : rem ≤ fuel) :
    specLoop next eos draft k fuel ctx rem = seqDecode next eos ctx rem := by
  induction fuel generalizing ctx rem with
  | zero => cases Nat.le_zero.mp hfuel; simp [specLoop, seqDecode]
  | succ fuel ih =>
    by_cases h0 : rem = 0
    . subst h0; simp [specLoop, seqDecode]
    have hs := verifyRound_spec next eos (draft ctx (min k rem)) ctx rem (by omega)
    simp only at hs
    simp only [specLoop, h0, ite_false, hs.2.2]
    cases (verifyRound next eos ctx (draft ctx (min k rem)) rem).2 <;>
      simp only [ite_true, ite_false, List.append_nil, Bool.false_eq_true]
    rw [ih _ _ (by omega)]

/-- Greedy speculative decoding never exceeds the `max_new` budget. -/
theorem seqDecode_length_le (next : List Nat → Nat) (eos : List Nat → Nat → Bool) (ctx : List Nat)
    (n : Nat) : (seqDecode next eos ctx n).length ≤ n := by
  induction n generalizing ctx with | zero => simp [seqDecode] | succ n ih =>
    simp only [seqDecode]; split <;> simp only [List.length_cons, List.length_nil] <;>
      have := ih (ctx ++ [next ctx]) <;> omega

/-- A token that stops in every context (an EOS id) can only be the final
    emitted token (EOS boundary). -/
theorem seqDecode_eos_last (next : List Nat → Nat) (eos : List Nat → Nat → Bool) (ctx : List Nat)
    (n : Nat) (pre post : List Nat) (y : Nat)
    (h : seqDecode next eos ctx n = pre ++ y :: post) (hy : ∀ c, eos c y = true) : post = [] := by
  induction n generalizing ctx pre with | zero => simp [seqDecode] at h | succ n ih =>
    simp only [seqDecode] at h
    cases he : eos ctx (next ctx) <;> simp [he] at h <;> cases pre <;> simp at h
    . have := hy ctx; rw [<- h.1, he] at this; cases this
    . exact ih _ _ h.2
    . exact h.2

/-! ## 6. KV cache length and content conservation -/

/-- A model KV cache: the token at each written position. -/
abbrev Cache := List Nat

/-- Position-checked `step-fn`: writes `toks` at positions `pos, pos+1, ...`,
    failing unless `pos` is exactly the current cache length (no gap, no
    overwrite of committed entries). -/
def stepAt (c : Cache) (pos : Nat) (toks : List Nat) : Option Cache :=
  if pos = c.length then some (c ++ toks) else none

/-- `trunc-fn`: roll back to `n` entries; only shrinking is allowed. -/
def truncTo (c : Cache) (n : Nat) : Option Cache :=
  if n ≤ c.length then some (c.take n) else none

/-- Outcome of one `verify-draft-loop` round over `d ≥ 1` drafted tokens. -/
inductive Outcome where
  /-- Rejected at 1-based index `i`, replacement token `r`. -/
  | reject (i r : Nat)
  /-- Accepted `x_1..x_i` and stopped (EOS / grammar / stop string / `max_new`). -/
  | acceptStop (i : Nat)
  /-- All `d` accepted, bonus token `b` emitted. -/
  | bonus (b : Nat)

/-- Emitted tokens of a round. -/
def emittedOf (xs : List Nat) : Outcome → List Nat
  | .reject i r => xs.take (i - 1) ++ [r]
  | .acceptStop i => xs.take i
  | .bonus b => xs ++ [b]

/-- Draft cache after `draft-propose-loop`: it feeds `cur, x_1, ..., x_{d-1}`
    one position at a time starting at `kv`. -/
def draftAfterPropose (c : Cache) (cur : Nat) (xs : List Nat) : Option Cache :=
  (cur :: xs.dropLast).foldl
    (fun oc t => oc.bind (fun c' => stepAt c' c'.length [t])) (some c)

/-- Target scoring step: `cur :: xs` with the bonus row, else `cur :: dropLast xs`. -/
def targetAfterScore (c : Cache) (cur : Nat) (xs : List Nat) (withBonus : Bool) : Option Cache :=
  stepAt c c.length (cur :: (if withBonus then xs else xs.dropLast))

/-- Caches after one round, as `verify-draft-loop` returns them; `wb` is the
    `bonus` flag of `spec-round-loop` (whether the target also scored `x_d`).
    A rejection or accepted stop can happen with either flag; the all-accept
    bonus branch is only reachable with `wb = true`. -/
def roundCaches (cD cT : Cache) (cur : Nat) (xs : List Nat) (wb : Bool) (o : Outcome) :
    Option (Cache × Cache) :=
  let kv := cT.length
  match o with
  | .reject i _ => do
      let d ← draftAfterPropose cD cur xs
      let t ← targetAfterScore cT cur xs wb
      let d' ← truncTo d (kv + i)
      let t' ← truncTo t (kv + i)
      pure (d', t')
  | .acceptStop i => do
      let d ← draftAfterPropose cD cur xs
      let t ← targetAfterScore cT cur xs wb
      let d' ← truncTo d (kv + i)
      let t' ← truncTo t (kv + i)
      pure (d', t')
  | .bonus _ => do
      let d ← draftAfterPropose cD cur xs
      let t ← targetAfterScore cT cur xs true
      -- Sync step: the draft writes `x_d` at `sync-pos = kv + d`.
      let d' ← stepAt d (kv + xs.length) [xs.getLast?.getD 0]
      pure (d', t)

theorem foldl_step_some (c : Cache) (ts : List Nat) :
    ts.foldl (fun oc t => oc.bind (fun c' => stepAt c' c'.length [t])) (some c) =
      some (c ++ ts) := by
  induction ts generalizing c with | nil => simp | cons t ts ih =>
    rw [List.foldl_cons, Option.bind_some, show stepAt c c.length [t] = some (c ++ [t]) by simp [stepAt], ih]; simp

/-- Every draft proposal step writes exactly at the current cache length. -/
theorem draftAfterPropose_eq (c : Cache) (cur : Nat) (xs : List Nat) :
    draftAfterPropose c cur xs = some (c ++ cur :: xs.dropLast) := foldl_step_some c _

/-- Rolling back to `kv + (j + 1)` keeps the committed prefix, the pending
    token, and the first `j` tentative entries. -/
theorem truncTo_prefix (H ys : List Nat) (cur j : Nat) (hj : j ≤ ys.length) :
    truncTo (H ++ cur :: ys) (H.length + (j + 1)) = some (H ++ cur :: ys.take j) := by
  rw [truncTo, ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)), List.take_append,
    List.take_of_length_le (by omega)]; simp

theorem dropLast_take (xs : List Nat) (j : Nat) (hj : j + 1 ≤ xs.length) :
    (xs.dropLast).take j = xs.take j := by rw [List.dropLast_eq_take, List.take_take]; congr 1; omega

/-- The target's scored tail agrees with the drafts on the first `j < d` entries
    whether or not the bonus row was scored. -/
theorem take_scored (xs : List Nat) (wb : Bool) (j : Nat) (hj : j + 1 ≤ xs.length) :
    (if wb then xs else xs.dropLast).take j = xs.take j := by cases wb; exact dropLast_take xs j hj; rfl

theorem take_succ_dropLast (xs : List Nat) (j : Nat) (hj : j + 1 ≤ xs.length) :
    (xs.take (j + 1)).dropLast = xs.take j := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]; congr 1; omega

theorem cons_dropLast_concat (a r : Nat) (l : List Nat) : (a :: (l ++ [r])).dropLast = a :: l := by
  rw [← List.cons_append, List.dropLast_concat]

/-- Committed-history invariant: both caches hold `(prompt ++ emitted).dropLast`
    and the pending token is the last element of `prompt ++ emitted`. -/
def KvInv (hist : List Nat) (cD cT : Cache) (cur : Nat) : Prop :=
  hist ≠ [] ∧ cD = hist.dropLast ∧ cT = hist.dropLast ∧ hist.getLast? = some cur

theorem dropLast_append_last (hist : List Nat) (cur : Nat) (h : hist.getLast? = some cur) :
    hist = hist.dropLast ++ [cur] := by
  have hne : Not (hist = []) := fun h0 => by subst h0; simp at h
  rw [<- Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h), List.dropLast_concat_getLast]

/-- Prompt prefill (`spec-decode-generate`): stepping the prefix at positions
    `0..plen-1` (or skipping it when `plen = 0`) establishes the invariant. -/
theorem prefill_establishes (prompt : List Nat) (hne : prompt ≠ []) :
    stepAt [] 0 prompt.dropLast = some prompt.dropLast ∧
    KvInv prompt prompt.dropLast prompt.dropLast (prompt.getLast hne) := by
  exact And.intro (by simp [stepAt]) (And.intro hne (And.intro rfl (And.intro rfl (List.getLast?_eq_some_getLast _))))

/-- Round invariant: for every outcome of a round over `1 ≤ d ≤ rem` drafted
    tokens, the position-checked steps and eviction-free truncations all
    succeed, and both returned caches equal the new committed history minus the
    new pending token. -/
theorem round_kv_invariant (hist : List Nat) (cD cT : Cache) (cur : Nat) (xs : List Nat)
    (wb : Bool) (o : Outcome) (hinv : KvInv hist cD cT cur) (hd : 1 ≤ xs.length)
    (hvalid : match o with
      | .reject i _ => 1 ≤ i ∧ i ≤ xs.length
      | .acceptStop i => 1 ≤ i ∧ i ≤ xs.length
      | .bonus _ => True) :
    ∃ cD' cT', roundCaches cD cT cur xs wb o = some (cD', cT') ∧
      cD' = (hist ++ emittedOf xs o).dropLast ∧ cT' = (hist ++ emittedOf xs o).dropLast := by
  have hD := hinv.2.1; have hT := hinv.2.2.1; subst hD hT
  have e := dropLast_append_last hist cur hinv.2.2.2
  generalize hist.dropLast = H at e |-; subst e
  refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro rfl rfl)))
  have hxs : Not (xs = []) := fun h0 => by subst h0; simp at hd
  cases o with
  | reject i r | acceptStop i =>
    rcases i with _ | j; simp at hvalid
    have ht := truncTo_prefix H xs.dropLast cur j (by have := hvalid.2; simp; omega)
    have ht' := truncTo_prefix H (if wb then xs else xs.dropLast) cur j (by have := hvalid.2; split <;> simp <;> omega)
    simp only [roundCaches, draftAfterPropose_eq, targetAfterScore, stepAt, ite_true, Option.bind_eq_bind,
      Option.bind_some, ht, ht', emittedOf, take_scored xs wb j hvalid.2, dropLast_take xs j hvalid.2]
    simp [List.dropLast_cons_of_ne_nil, take_succ_dropLast xs j hvalid.2, hxs]
  | bonus b =>
    simp only [roundCaches, draftAfterPropose_eq, targetAfterScore, stepAt, ite_true, Option.bind_eq_bind,
      Option.bind_some, ite_eq_left_of_eq_true _ _
        (eq_true (show H.length + xs.length = (H ++ cur :: xs.dropLast).length by simp; omega)),
      emittedOf, List.getLast?_eq_some_getLast hxs, Option.getD_some]
    simp [List.dropLast_concat_getLast hxs, cons_dropLast_concat]

/-- Exact KV length conservation `kv_len = prompt + emitted - 1`, as an
    immediate consequence of the content invariant. -/
theorem kv_len_conservation (prompt emitted : List Nat) (cD cT : Cache)
    (hD : cD = (prompt ++ emitted).dropLast) (hT : cT = (prompt ++ emitted).dropLast) :
    cD.length = prompt.length + emitted.length - 1 ∧
    cT.length = prompt.length + emitted.length - 1 := by subst hD hT; simp

/-- The new pending token after a round is the last emitted token, so the
    invariant carries into the next `spec-round-loop` iteration. -/
theorem round_next_pending (xs : List Nat) (o : Outcome) (hd : 1 ≤ xs.length)
    (hvalid : match o with
      | .reject i _ => 1 ≤ i ∧ i ≤ xs.length
      | .acceptStop i => 1 ≤ i ∧ i ≤ xs.length
      | .bonus _ => True) :
    emittedOf xs o ≠ [] := by
  cases o with
  | acceptStop i =>
    cases xs with | nil => simp at hd | cons a as => rcases i with _ | j; simp at hvalid; simp [emittedOf]
  | _ => simp [emittedOf]

/-- Every round makes progress and respects the budget: it emits between 1 and
    `d ≤ rem` (+1 for the bonus) tokens. -/
theorem round_emits_bounds (xs : List Nat) (o : Outcome)
    (hvalid : match o with
      | .reject i _ => 1 ≤ i ∧ i ≤ xs.length
      | .acceptStop i => 1 ≤ i ∧ i ≤ xs.length
      | .bonus _ => True) :
    1 ≤ (emittedOf xs o).length ∧ (emittedOf xs o).length ≤ xs.length + 1 := by
  cases o <;> simp [emittedOf] at hvalid |- <;> omega

/-- Eviction-free rollback: truncation never removes committed entries, it only
    discards tentative positions written during the round. -/
theorem trunc_keeps_committed (c : Cache) (n : Nat) (c' : Cache)
    (h : truncTo c n = some c') (m : Nat) (hm : m ≤ n) :
    c'.take m = c.take m := by
  unfold truncTo at h; split at h <;> simp at h; subst h; rw [List.take_take]; congr 1; omega

/-- The truncation target `kv + i` never exceeds what the round wrote. -/
theorem trunc_target_within_written (kv i d : Nat) (hi : i ≤ d) (bonus : Bool) :
    kv + i ≤ kv + (if bonus then d + 1 else d) := by
  split <;> omega

/-! ## 7. Fixnum budget for KV positions -/

/-- `1152921504606846975 = 2^60 - 1`, the fixnum bound used by the guards. -/
def FIXMAX : Nat := 1152921504606846975

/-- Draft size per round is `d-max = min(k-draft, rem)`. -/
def dMax (k rem : Nat) : Nat := if k < rem then k else rem

theorem dMax_le_rem (k rem : Nat) : dMax k rem ≤ rem := by unfold dMax; split <;> omega
theorem dMax_pos (k rem : Nat) (hk : 1 ≤ k) (hr : 1 ≤ rem) : 1 ≤ dMax k rem := by
  unfold dMax; split <;> omega

/-- With the admission guard `max_new ≤ FIXMAX - |prompt|`, every KV position a
    round writes (`kv .. kv + d`, plus the draft sync position) stays below
    `FIXMAX`, so no position arithmetic in `spec-round-loop` overflows. -/
theorem kv_positions_fit (plen maxNew emitted d pos : Nat)
    (hp : 1 ≤ plen) (hguard : maxNew ≤ FIXMAX - plen) (hplen : plen ≤ FIXMAX)
    (he : emitted < maxNew) (hd : d ≤ maxNew - emitted)
    (hpos : pos ≤ (plen - 1 + emitted) + d) : pos < FIXMAX := by
  unfold FIXMAX at *; omega

/-- `spec-round-loop` scores a bonus row iff the proposal neither stopped nor
    used the whole remaining budget: `bonus = not (stop or d = rem)`. -/
def bonusFlag (stop : Bool) (d rem : Nat) : Bool := !(stop || d == rem)

/-- A bonus row is only requested when strictly fewer than `rem` tokens were
    drafted, so the bonus token itself stays within budget. -/
theorem bonus_within_budget (stop : Bool) (d rem : Nat) (hd : d ≤ rem)
    (hb : bonusFlag stop d rem = true) : d + 1 ≤ rem := by
  cases stop <;> simp [bonusFlag] at hb; omega

/-- Every round keeps the emitted count within `max_new`, including the
    all-accept bonus token. -/
theorem round_budget (emitted maxNew k : Nat) (xs : List Nat) (o : Outcome)
    (hd : xs.length ≤ dMax k (maxNew - emitted))
    (hvalid : match o with
      | .reject i _ => 1 ≤ i ∧ i ≤ xs.length
      | .acceptStop i => 1 ≤ i ∧ i ≤ xs.length
      | .bonus _ => bonusFlag false xs.length (maxNew - emitted) = true) :
    emitted + (emittedOf xs o).length ≤ maxNew := by
  have hr := dMax_le_rem k (maxNew - emitted)
  cases o with
  | bonus b =>
    have := bonus_within_budget false xs.length (maxNew - emitted) (by omega) hvalid; simp [emittedOf]; omega
  | _ => simp [emittedOf] at hvalid |-; omega

end AlienML.SpecDecode
